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

public import Papers.arxiv_2503_02627.GaussianDimTwoL2
public import Papers.arxiv_2503_02627.GaussianRegVar
public import Papers.arxiv_2503_02627.NonGaussianAlphaOne
public import Papers.arxiv_2503_02627.StationarySlutsky

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Stationary Limit Theorems and Unified Synthesis (Theorems 5.1 and 1.1)

Formalizes Theorem 5.1, Remark 8, and
the unified synthesis Theorem 1.1 for both non-stationary ($i = 0$) and
stationary ($i = 1$) independently perturbed lattices from Gabriel Mastrilli, *Asymptotic
fluctuations of smooth linear statistics of independently perturbed lattices*,
`arXiv:2503.02627v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_02627.variance_statLinearStat_div_nonStatLinearStat_tendsto_one`:
  asymptotic equivalence $\mathrm{Var}[T_r^1] / \mathrm{Var}[T_r^0] \to 1$ as $r \to \infty$.
- `Papers.arxiv_2503_02627.tendstoInDistribution_stat_of_stat_var_norm`: Slutsky transfer from
  $\mathrm{Var}[T_r^0]^{-1/2}(T_r^0 - b_r)$ to $\mathrm{Var}[T_r^1]^{-1/2}(T_r^1 - b_r)$.
- `Papers.arxiv_2503_02627.thm_cv_stat_dim_ge_three`, `thm_cv_stat_dim_two_L2`,
  `thm_cv_stat_dim_two_heavy_tail`, `thm_cv_stat_regVar_gen`, `thm_cv_stat_regVar`,
  `thm_cv_stat_no_clt_alpha_1`, `thm_cv_stat_no_clt_alpha_1_dim_one`,
  `thm_cv_stat_alpha_stable`, `thm_cv_stat_alpha_stable_dim_one`: stationary counterparts of
  Theorems 3.1, 3.2, 3.3, 3.4, 4.1, and 4.2 for any square-integrable
  independent shift $U$.
- `Papers.arxiv_2503_02627.thm_tcl_var_unbounded_2_non_centered`,
  `Papers.arxiv_2503_02627.thm_cv_alpha_stable_non_centered`: non-zero mean perturbation
  extensions.
- `Papers.arxiv_2503_02627.thm_synthese_1`, `thm_synthese_2`, `thm_synthese_3`,
  `thm_synthese_4`, `thm_synthese_5`, `thm_synthese_6`: the six parts of Theorem 1.1 for unified
  $T_r^i$ ($i \in \{0, 1\}$).

## Source correspondence

- `main.tex`:
  - Theorem 5.1: `thm_cv_stat_dim_ge_three`, `thm_cv_stat_dim_two_L2`,
    `thm_cv_stat_dim_two_heavy_tail`, `thm_cv_stat_regVar_gen`, `thm_cv_stat_regVar`,
    `thm_cv_stat_no_clt_alpha_1`, `thm_cv_stat_no_clt_alpha_1_dim_one`,
    `thm_cv_stat_alpha_stable`, `thm_cv_stat_alpha_stable_dim_one`.
  - Remark 8: `thm_tcl_var_unbounded_2_non_centered`,
    `thm_cv_alpha_stable_non_centered`.
  - Theorem 1.1: `thm_synthese_1` through `thm_synthese_6`.
-/

public section

namespace Papers.arxiv_2503_02627

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Variance Ratio Asymptotics and Studentized Stationary Slutsky Transfer -/

private lemma abs_variance_add_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X D : Ω → ℝ} (hX : MemLp X 2 P) (hD : MemLp D 2 P) :
    |variance (fun ω ↦ X ω + D ω) P - variance X P| ≤
      2 * Real.sqrt (variance X P * ∫ ω, D ω ^ 2 ∂P) + ∫ ω, D ω ^ 2 ∂P := by
  let Xc : Ω → ℝ := fun ω ↦ X ω - ∫ ω', X ω' ∂P
  let Dc : Ω → ℝ := fun ω ↦ D ω - ∫ ω', D ω' ∂P
  have hXc : MemLp Xc 2 P := hX.sub (memLp_const _)
  have hDc : MemLp Dc 2 P := hD.sub (memLp_const _)
  have hX_int : Integrable X P := hX.integrable one_le_two
  have hD_int : Integrable D P := hD.integrable one_le_two
  have hXc2 : Integrable (fun ω ↦ Xc ω ^ 2) P := hXc.integrable_sq
  have hDc2 : Integrable (fun ω ↦ Dc ω ^ 2) P := hDc.integrable_sq
  have hXD_int : Integrable (fun ω ↦ Xc ω * Dc ω) P := hXc.integrable_mul hDc
  have hvX : variance X P = ∫ ω, Xc ω ^ 2 ∂P := variance_eq_integral hX.aemeasurable
  have hvD : variance D P = ∫ ω, Dc ω ^ 2 ∂P := variance_eq_integral hD.aemeasurable
  have hvXD : variance (fun ω ↦ X ω + D ω) P =
      variance X P + 2 * (∫ ω, Xc ω * Dc ω ∂P) + variance D P := by
    have hadd_m : AEMeasurable (fun ω ↦ X ω + D ω) P := hX.aemeasurable.add hD.aemeasurable
    rw [variance_eq_integral hadd_m, hvX, hvD, integral_add hX_int hD_int]
    have hexp : (fun ω ↦ (X ω + D ω - ((∫ ω', X ω' ∂P) + ∫ ω', D ω' ∂P)) ^ 2) =
        fun ω ↦ Xc ω ^ 2 + (2 * (Xc ω * Dc ω) + Dc ω ^ 2) := funext fun ω ↦ by
      dsimp only [Xc, Dc]; ring
    have hsum_int : Integrable (fun ω ↦ 2 * (Xc ω * Dc ω) + Dc ω ^ 2) P :=
      (hXD_int.const_mul 2).add hDc2
    rw [hexp, integral_add hXc2 hsum_int, integral_add (hXD_int.const_mul 2) hDc2,
      integral_const_mul]
    ring
  have hvD_le : variance D P ≤ ∫ ω, D ω ^ 2 ∂P := by
    rw [variance_eq_sub hD]
    simp only [Pi.pow_apply]
    linarith [sq_nonneg (∫ ω, D ω ∂P)]
  have hcs : |∫ ω, Xc ω * Dc ω ∂P| ≤ Real.sqrt (variance X P * variance D P) := by
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * variance X P + 2 * t * (∫ ω, Xc ω * Dc ω ∂P) +
        variance D P := fun t ↦ by
      rw [hvX, hvD]
      have hnn : 0 ≤ ∫ ω, (t * Xc ω + Dc ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun ω ↦ (t * Xc ω + Dc ω) ^ 2) =
          fun ω ↦ t ^ 2 * Xc ω ^ 2 + (2 * t * (Xc ω * Dc ω) + Dc ω ^ 2) := funext fun ω ↦ by ring
      have h1_int : Integrable (fun ω ↦ t ^ 2 * Xc ω ^ 2) P := hXc2.const_mul (t ^ 2)
      have h2_int : Integrable (fun ω ↦ 2 * t * (Xc ω * Dc ω)) P := hXD_int.const_mul (2 * t)
      have h3_int : Integrable (fun ω ↦ 2 * t * (Xc ω * Dc ω) + Dc ω ^ 2) P := h2_int.add hDc2
      rw [hexp, integral_add h1_int h3_int, integral_add h2_int hDc2,
        integral_const_mul, integral_const_mul] at hnn
      linarith
    have hdisc : (∫ ω, Xc ω * Dc ω ∂P) ^ 2 ≤ variance X P * variance D P := by
      rcases eq_or_lt_of_le (variance_nonneg X P) with h0 | hpos
      · have h0' : variance X P = 0 := h0.symm
        rw [h0', zero_mul]
        have hb0 : ∫ ω, Xc ω * Dc ω ∂P = 0 := by
          by_contra hne
          have h := hquad (-(variance D P + 1) / (2 * ∫ ω, Xc ω * Dc ω ∂P))
          rw [h0', mul_zero, zero_add] at h
          have h2 : 2 * (-(variance D P + 1) / (2 * ∫ ω, Xc ω * Dc ω ∂P)) *
              (∫ ω, Xc ω * Dc ω ∂P) = -(variance D P + 1) := by
            field_simp [hne]
          linarith
        simp [hb0]
      · have h := hquad (-(∫ ω, Xc ω * Dc ω ∂P) / variance X P)
        have h1 : (-(∫ ω, Xc ω * Dc ω ∂P) / variance X P) ^ 2 * variance X P +
            2 * (-(∫ ω, Xc ω * Dc ω ∂P) / variance X P) * (∫ ω, Xc ω * Dc ω ∂P) + variance D P =
            (variance X P * variance D P - (∫ ω, Xc ω * Dc ω ∂P) ^ 2) / variance X P := by
          field_simp [hpos.ne']; ring
        rw [h1, div_nonneg_iff] at h
        rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
        · linarith
        · linarith
    calc |∫ ω, Xc ω * Dc ω ∂P| = Real.sqrt ((∫ ω, Xc ω * Dc ω ∂P) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (variance X P * variance D P) := Real.sqrt_le_sqrt hdisc
  have hsqrt_le : Real.sqrt (variance X P * variance D P) ≤
      Real.sqrt (variance X P * ∫ ω, D ω ^ 2 ∂P) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvD_le (variance_nonneg X P))
  rw [hvXD, show variance X P + 2 * (∫ ω, Xc ω * Dc ω ∂P) + variance D P - variance X P =
      2 * (∫ ω, Xc ω * Dc ω ∂P) + variance D P by ring]
  calc |2 * (∫ ω, Xc ω * Dc ω ∂P) + variance D P|
      ≤ |2 * (∫ ω, Xc ω * Dc ω ∂P)| + |variance D P| := abs_add_le _ _
    _ = 2 * |∫ ω, Xc ω * Dc ω ∂P| + variance D P := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (variance_nonneg D P)]
    _ ≤ 2 * Real.sqrt (variance X P * ∫ ω, D ω ^ 2 ∂P) + ∫ ω, D ω ^ 2 ∂P := by
        linarith [hcs.trans hsqrt_le]

private lemma eventually_variance_nonStatLinearStat_pos {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hf : ∃ x₀, f x₀ ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    (hξ_nonconst : ¬ ∃ c : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, ξ 0 ω = c) :
    ∀ᶠ r : ℝ in atTop, 0 < variance (nonStatLinearStat f ξ r) P := by
  obtain ⟨C, hC_pos, r₀, _, hlb⟩ := lemma_var_d3 hd f hf hξ_indep hξ_id hξ_nonconst
    (fun r hr ↦ inv_pos.mpr hr) tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (max r₀ 0)] with r hr
  have hr_pos : 0 < r := (le_max_right r₀ 0).trans_lt hr
  exact (mul_pos (mul_pos hC_pos (Real.rpow_pos_of_pos hr_pos _))
    (inv_pos.mpr hr_pos)).trans_le (hlb r ((le_max_left r₀ 0).trans_lt hr))

/-- Asymptotic variance equivalence $\mathrm{Var}[T_r^1] / \mathrm{Var}[T_r^0] \to 1$ as
$r \to \infty$ for any square-integrable shift $U$ independent of $\xi$. -/
theorem variance_statLinearStat_div_nonStatLinearStat_tendsto_one {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hf : ∃ x₀, f x₀ ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    (hξ_nonconst : ¬ ∃ c : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, ξ 0 ω = c)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU_meas : AEMeasurable U P) (hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P) :
    Tendsto (fun r : ℝ ↦
        variance (statLinearStat f ξ U r) P / variance (nonStatLinearStat f ξ r) P)
      atTop (𝓝 1) := by
  have hratio := lemma_diff_non_stat_stat hd f hf hξ_indep hξ_id hξ_nonconst
    hU_meas hU_int hU_indep
  rcases integral_sq_sub_nonStat_stat_le f hξ_indep hξ_id zero_lt_one with ⟨_, _, hsq_ub⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hupper : Tendsto (fun r : ℝ ↦
      2 * Real.sqrt ((∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P) /
        variance (nonStatLinearStat f ξ r) P) +
      (∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P) /
        variance (nonStatLinearStat f ξ r) P) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun r : ℝ ↦
        Real.sqrt ((∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P) /
          variance (nonStatLinearStat f ξ r) P)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hratio
    simpa using (hsqrt.const_mul 2).add hratio
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_variance_nonStatLinearStat_pos hd f hf hξ_indep hξ_id hξ_nonconst] with r hr1 hvp
  have hr : 0 < r := zero_lt_one.trans_le hr1
  let X := nonStatLinearStat f ξ r
  let D : Ω → ℝ := fun ω ↦ statLinearStat f ξ U r ω - nonStatLinearStat f ξ r ω
  have hX_meas : AEMeasurable X P := aemeasurable_nonStatLinearStat hd f hξ_indep hξ_id r
  have hY_meas : AEMeasurable (statLinearStat f ξ U r) P :=
    aemeasurable_statLinearStat f hξ_id hU_meas hU_indep r
  have hX_mem : MemLp X 2 P :=
    (memLp_two_iff_integrable_sq hX_meas.aestronglyMeasurable).mpr
      (integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr 2)
  have hD_sq_eq : (fun ω ↦ D ω ^ 2) =
      fun ω ↦ (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 :=
    funext fun ω ↦ by dsimp only [D]; ring
  have hD_mem : MemLp D 2 P :=
    (memLp_two_iff_integrable_sq (hY_meas.sub hX_meas).aestronglyMeasurable).mpr
      (hD_sq_eq ▸ (hsq_ub hU_meas hU_int hU_indep hr1).1)
  have hadd := abs_variance_add_sub_le hX_mem hD_mem
  have hsum : (fun ω ↦ X ω + D ω) = statLinearStat f ξ U r :=
    funext fun ω ↦ by dsimp only [X, D]; ring
  rw [hsum, hD_sq_eq] at hadd
  rw [Real.norm_eq_abs, show variance (statLinearStat f ξ U r) P / variance X P - 1 =
      (variance (statLinearStat f ξ U r) P - variance X P) / variance X P by
      rw [sub_div, div_self hvp.ne'],
    abs_div, abs_of_pos hvp]
  have hdiv := div_le_div_of_nonneg_right hadd hvp.le
  refine hdiv.trans_eq ?_
  rw [add_div, mul_div_assoc]
  congr 1; congr 1
  have hI_nn : 0 ≤ ∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.sqrt_mul hvp.le, Real.sqrt_div hI_nn]
  have hsq : Real.sqrt (variance X P) ≠ 0 := (Real.sqrt_pos.mpr hvp).ne'
  calc Real.sqrt (variance X P) *
        Real.sqrt (∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P) /
        variance X P
      = Real.sqrt (variance X P) *
        Real.sqrt (∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P) /
        (Real.sqrt (variance X P) * Real.sqrt (variance X P)) := by
          rw [Real.mul_self_sqrt hvp.le]
    _ = Real.sqrt (∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P) /
        Real.sqrt (variance X P) := by field_simp [hsq]

/-- Studentized Slutsky transfer from $\mathrm{Var}[T_r^0]^{-1/2}(T_r^0 - b_r)$ to
$\mathrm{Var}[T_r^1]^{-1/2}(T_r^1 - b_r)$ for any square-integrable independent shift $U$. -/
theorem tendstoInDistribution_stat_of_stat_var_norm {d : ℕ} (hd : 1 ≤ d) {ι Ω Ω' : Type*}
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
      (fun i ω ↦ (variance (nonStatLinearStat f ξ (r i)) P) ^ (-(1 / 2 : ℝ)) *
        (nonStatLinearStat f ξ (r i) ω - b i))
      l Z (fun _ ↦ P) P') :
    TendstoInDistribution
      (fun i ω ↦ (variance (statLinearStat f ξ U (r i)) P) ^ (-(1 / 2 : ℝ)) *
        (statLinearStat f ξ U (r i) ω - b i))
      l Z (fun _ ↦ P) P' := by
  have hsqrt_eq : ∀ v : ℝ, 0 ≤ v → v ^ (-(1 / 2 : ℝ)) = (Real.sqrt v)⁻¹ := fun v hv ↦ by
    rw [Real.rpow_neg hv, Real.sqrt_eq_rpow]
  have h_dist_sqrt : TendstoInDistribution
      (fun i ω ↦ (Real.sqrt (variance (nonStatLinearStat f ξ (r i)) P))⁻¹ *
        (nonStatLinearStat f ξ (r i) ω - b i))
      l Z (fun _ ↦ P) P' :=
    h_dist.congr (fun i ↦ Eventually.of_forall fun ω ↦ by
      dsimp only; rw [hsqrt_eq _ (variance_nonneg _ _)]) (Eventually.of_forall fun _ ↦ rfl)
  have h_stat0 := tendstoInDistribution_stat_of_var_norm hd f hf hξ_indep hξ_id hξ_nonconst
    hU_meas hU_int hU_indep hr_top h_dist_sqrt
  let s : ι → Ω → ℝ := fun i _ ↦
    Real.sqrt (variance (statLinearStat f ξ U (r i)) P /
      variance (nonStatLinearStat f ξ (r i)) P)
  have hrat_lim : Tendsto (fun i ↦
      variance (statLinearStat f ξ U (r i)) P / variance (nonStatLinearStat f ξ (r i)) P)
      l (𝓝 1) :=
    (variance_statLinearStat_div_nonStatLinearStat_tendsto_one hd f hf hξ_indep hξ_id
      hξ_nonconst hU_meas hU_int hU_indep).comp hr_top
  have hs_lim : Tendsto (fun i ↦
      Real.sqrt (variance (statLinearStat f ξ U (r i)) P /
        variance (nonStatLinearStat f ξ (r i)) P)) l (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hrat_lim
  have hdiv : TendstoInDistribution
      (fun i ω ↦ (Real.sqrt (variance (nonStatLinearStat f ξ (r i)) P))⁻¹ *
        (statLinearStat f ξ U (r i) ω - b i) / s i ω) l Z (fun _ ↦ P) P' :=
    (h_stat0.div_of_tendsto_measure_abs_sub_ge (s := s) (c := 1) one_ne_zero
      (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(Metric.tendsto_nhds.mp hs_lim) ε hε] with i hi
        rw [Real.dist_eq] at hi
        have hempty : {ω : Ω | ε ≤ |s i ω - 1|} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact hi
        simp [hempty]).congr (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun ω' ↦ div_one (Z ω'))
  have h_ev_pos0 : ∀ᶠ i in l, 0 < variance (nonStatLinearStat f ξ (r i)) P :=
    hr_top.eventually
      (eventually_variance_nonStatLinearStat_pos hd f hf hξ_indep hξ_id hξ_nonconst)
  have h_ev_pos1 : ∀ᶠ i in l, 0 < variance (statLinearStat f ξ U (r i)) P := by
    filter_upwards [h_ev_pos0, hrat_lim.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))]
      with i hp0 hgt
    exact (div_pos_iff_of_pos_right hp0).mp hgt
  let X : ι → Ω → ℝ := fun i ω ↦
    (Real.sqrt (variance (nonStatLinearStat f ξ (r i)) P))⁻¹ *
      (statLinearStat f ξ U (r i) ω - b i) / s i ω
  let Y : ι → Ω → ℝ := fun i ω ↦
    (variance (statLinearStat f ξ U (r i)) P) ^ (-(1 / 2 : ℝ)) *
      (statLinearStat f ξ U (r i) ω - b i)
  have hY_meas : ∀ i, AEMeasurable (Y i) P := fun i ↦
    ((aemeasurable_statLinearStat f hξ_id hU_meas hU_indep (r i)).sub_const (b i)).const_mul _
  have hYX_meas : TendstoInMeasure P (Y - X) l 0 := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h_ev_pos0, h_ev_pos1] with i hp0 hp1
    have hempty : {ω : Ω | ε ≤ edist ((Y - X) i ω) ((0 : Ω → ℝ) ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hxy : Y i ω = X i ω := by
        dsimp only [X, Y, s]
        rw [hsqrt_eq _ hp1.le, Real.sqrt_div hp1.le]
        have hs0 : Real.sqrt (variance (nonStatLinearStat f ξ (r i)) P) ≠ 0 :=
          (Real.sqrt_pos.mpr hp0).ne'
        have hs1 : Real.sqrt (variance (statLinearStat f ξ U (r i)) P) ≠ 0 :=
          (Real.sqrt_pos.mpr hp1).ne'
        field_simp [hs0, hs1]
      change edist (Y i ω - X i ω) 0 < ε
      rw [hxy, sub_self, edist_self]
      exact hε
    rw [hempty, measure_empty]
  exact tendstoInDistribution_of_tendstoInMeasure_sub Y Z hdiv hYX_meas hY_meas

private lemma not_ae_const_of_not_integrable_norm_rpow {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)} {ν : ℝ}
    (h_inf : ¬ Integrable (fun ω ↦ ‖X ω‖ ^ ν) P) :
    ¬ ∃ c : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, X ω = c := by
  rintro ⟨c, hc⟩
  exact h_inf ((integrable_const (‖c‖ ^ ν)).congr (hc.mono fun ω hω ↦ by dsimp only; rw [hω]))

/-! ### 2. Stationary Generalizations (Theorem 5.1) -/

/-- Stationary counterpart of Theorem 3.1:
for $d \ge 3$, non-null $f \in \mathcal{S}(\mathbb{R}^d)$, i.i.d. non-constant perturbations $\xi$,
and any square-integrable shift $U$ independent of $\xi$,
$\mathrm{Var}[T_r^1]^{-1/2}(T_r^1 - r^d \int f) \Rightarrow \mathcal{N}(0, 1)$. -/
theorem thm_cv_stat_dim_ge_three {d : ℕ} (hd : 3 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hf : ∃ x₀, f x₀ ≠ 0)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    (hξ_nonconst : ¬ ∃ c : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, ξ 0 ω = c)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU_meas : AEMeasurable U P) (hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun r ω ↦ (variance (statLinearStat f ξ U r) P) ^ (-(1 / 2 : ℝ)) *
        (statLinearStat f ξ U r ω - r ^ d * ∫ x, f x))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_stat_of_stat_var_norm (by omega) f hf hξ_indep hξ_id hξ_nonconst
    hU_meas hU_int hU_indep tendsto_id (thm_tcl_var_unbouded hd f hf hξ_indep hξ_id hξ_nonconst hZ)

/-- Stationary counterpart of Theorem 3.2:
for $d = 2$, square-integrable i.i.d. perturbations $\xi$, and any square-integrable shift $U$
independent of $\xi$, $T_r^1 - r^2 \int f$ converges in distribution to the same Gaussian limit
with verified variance factor $2\pi^2$ (`README.md` `## Formalization Notes`). -/
theorem thm_cv_stat_dim_two_L2 (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
    {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    (hξ_L2 : Integrable (fun ω ↦ ‖ξ 0 ω‖ ^ 2) P)
    {U : Ω → EuclideanSpace ℝ (Fin 2)}
    (hU_meas : AEMeasurable U P) (hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
    {ξ₁ ξ₂ : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hξ₁ : IdentDistrib ξ₁ (ξ 0) P' P) (hξ₂ : IdentDistrib ξ₂ (ξ 0) P' P)
    (hindep₁₂ : ξ₁ ⟂ᵢ[P'] ξ₂) {Z : Ω'' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨2 * Real.pi ^ 2 *
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖fourierPaperReal f x‖ ^ 2 *
        ∫ ω', ⟪ξ₁ ω' - ξ₂ ω', x⟫ ^ 2 ∂P', by positivity⟩) P'') :
    TendstoInDistribution (fun r ω ↦ statLinearStat f ξ U r ω - r ^ 2 * ∫ x, f x)
      atTop Z (fun _ ↦ P) P'' := by
  rcases integral_sq_sub_nonStat_stat_le f hξ_indep hξ_id zero_lt_one with ⟨_, _, hsq_ub⟩
  have h_int : ∀ᶠ r : ℝ in atTop,
      Integrable (fun ω ↦ (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2) P :=
    (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ (hsq_ub hU_meas hU_int hU_indep hr).1
  have h_L2 : Tendsto (fun r : ℝ ↦ (1 : ℝ) ^ 2 *
      ∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P) atTop (𝓝 0) := by
    simpa only [one_pow, one_mul] using
      tendsto_integral_sq_sub_nonStat_stat_zero_of_dim_le_two le_rfl f hξ_indep hξ_id
        hU_meas hU_int hU_indep
  have h_nonstat : TendstoInDistribution
      (fun r ω ↦ (1 : ℝ) * (nonStatLinearStat f ξ r ω - r ^ 2 * ∫ x, f x))
      atTop Z (fun _ ↦ P) P'' := by
    simpa only [one_mul] using thm_tcl_var_bouded f hξ_indep hξ_id hξ_L2 hξ₁ hξ₂ hindep₁₂ hZ
  simpa only [one_mul] using
    tendstoInDistribution_stat_of_L2_diff_zero f hξ_id hU_meas hU_indep h_int h_L2 h_nonstat

/-- Stationary counterpart of Theorem 3.3: for $d = 2$, non-null $f$, heavy-tailed i.i.d.
perturbations with $\mathbb{E}[\|\xi_0\|^\nu] = \infty$ ($\nu \in (0, 2)$), and any
square-integrable shift $U$ independent of $\xi$, there exists a diverging positive sequence
$(r_n)$ with $\mathrm{Var}[T_{r_n}^1]^{-1/2}(T_{r_n}^1 - r_n^2 \int f) \Rightarrow
\mathcal{N}(0, 1)$. -/
theorem thm_cv_stat_dim_two_heavy_tail (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
    (hf : ∃ x₀, f x₀ ≠ 0) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {ν : ℝ} (hν : ν ∈ Ioo 0 2) (h_inf : ¬ Integrable (fun ω ↦ ‖ξ 0 ω‖ ^ ν) P)
    {U : Ω → EuclideanSpace ℝ (Fin 2)}
    (hU_meas : AEMeasurable U P) (hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      TendstoInDistribution
        (fun n ω ↦ (variance (statLinearStat f ξ U (r n)) P) ^ (-(1 / 2 : ℝ)) *
          (statLinearStat f ξ U (r n) ω - (r n) ^ 2 * ∫ x, f x))
        atTop Z (fun _ ↦ P) P' := by
  obtain ⟨r, hr_pos, hr_top, hdist⟩ :=
    thm_tcl_var_unbounded_2_ss f hf hξ_indep hξ_id hν h_inf hZ
  exact ⟨r, hr_pos, hr_top, tendstoInDistribution_stat_of_stat_var_norm (by decide) f hf hξ_indep
    hξ_id (not_ae_const_of_not_integrable_norm_rpow h_inf) hU_meas hU_int hU_indep hr_top hdist⟩

/-- Stationary counterpart of the unified regularly varying CLT
(`thm_tcl_var_unbounded_2_gen`) for any square-integrable shift $U$ independent of $\xi$. -/
theorem thm_cv_stat_regVar_gen {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α : ℝ} (hα : α ∈ Ioc 0 2)
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α L)
    (h_case : α < (d : ℝ) ∨ (α = (d : ℝ) ∧ Tendsto L (𝓝[>] 0) atTop) ∨
      (d = 2 ∧ α = 2 ∧ ∃ c : ℝ, Tendsto L (𝓝[>] 0) (𝓝 c)))
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU_meas : AEMeasurable U P) (hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨2 * ∫ x : EuclideanSpace ℝ (Fin d),
      ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α, mul_nonneg zero_le_two (integral_nonneg fun _ ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))⟩) P') :
    TendstoInDistribution
      (fun r ω ↦ L r⁻¹ ^ (-(1 / 2 : ℝ)) * r ^ ((α - (d : ℝ)) / 2) *
        (statLinearStat f ξ U r ω - r ^ d * ∫ x, f x))
      atTop Z (fun _ ↦ P) P' := by
  by_cases hf : ∃ x₀, f x₀ ≠ 0
  · rcases integral_sq_sub_nonStat_stat_le f hξ_indep hξ_id zero_lt_one with ⟨_, _, hsq_ub⟩
    have h_int : ∀ᶠ r : ℝ in atTop,
        Integrable (fun ω ↦ (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2) P :=
      (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ (hsq_ub hU_meas hU_int hU_indep hr).1
    have hξ_nonconst := hasCharFunRadialAsymptotic_nonconst hd hL hφ
    have hdiff := lemma_diff_non_stat_stat hd f hf hξ_indep hξ_id hξ_nonconst
      hU_meas hU_int hU_indep
    have hvar := prop_var_of_hasCharFunRadialAsymptotic hd f hξ_indep hξ_id hα hL hφ
    have h_L2 : Tendsto (fun r : ℝ ↦ (L r⁻¹ ^ (-(1 / 2 : ℝ)) * r ^ ((α - (d : ℝ)) / 2)) ^ 2 *
        ∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have hprod : Tendsto (fun r : ℝ ↦
          ((∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P) /
            variance (nonStatLinearStat f ξ r) P) *
          (2 * ((r ^ (α - (d : ℝ)) / (2 * L r⁻¹)) * variance (nonStatLinearStat f ξ r) P)))
          atTop (𝓝 0) := by
        simpa using hdiff.mul (hvar.const_mul 2)
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        tendsto_inv_atTop_nhdsGT_zero.eventually hL.eventually_pos,
        eventually_variance_nonStatLinearStat_pos hd f hf hξ_indep hξ_id hξ_nonconst]
        with r hr hLr hvp
      rw [mul_pow, ← Real.rpow_natCast (L r⁻¹ ^ _), ← Real.rpow_mul hLr.le,
        ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr.le]
      have he1 : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
      have he2 : (α - (d : ℝ)) / 2 * (2 : ℕ) = α - (d : ℝ) := by push_cast; ring
      rw [he1, he2, Real.rpow_neg_one]
      field_simp [hLr.ne', hvp.ne']
    exact tendstoInDistribution_stat_of_L2_diff_zero f hξ_id hU_meas hU_indep h_int h_L2
      (thm_tcl_var_unbounded_2_gen hd f hξ_indep hξ_id hα hL hφ h_case hZ)
  · push Not at hf
    have hf0 : f = 0 := by ext x; exact hf x
    have h_nonstat := thm_tcl_var_unbounded_2_gen hd f hξ_indep hξ_id hα hL hφ h_case hZ
    refine h_nonstat.congr (fun r ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; simp [hf0, nonStatLinearStat_def, statLinearStat_def]

/-- Stationary counterpart of Theorem 3.4 in dimension $d = 2$ for any square-integrable shift $U$
independent of $\xi$. -/
theorem thm_cv_stat_regVar (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α : ℝ} (hα : α ∈ Ioc 0 2)
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hL_lim : Tendsto L (𝓝[>] 0) atTop ∨ ∃ c : ℝ, Tendsto L (𝓝[>] 0) (𝓝 c))
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α L)
    {U : Ω → EuclideanSpace ℝ (Fin 2)}
    (hU_meas : AEMeasurable U P) (hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨2 * ∫ x : EuclideanSpace ℝ (Fin 2),
      ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α, mul_nonneg zero_le_two (integral_nonneg fun _ ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))⟩) P') :
    TendstoInDistribution
      (fun r ω ↦ L r⁻¹ ^ (-(1 / 2 : ℝ)) * r ^ ((α - 2) / 2) *
        (statLinearStat f ξ U r ω - r ^ 2 * ∫ x, f x))
      atTop Z (fun _ ↦ P) P' :=
  thm_cv_stat_regVar_gen (by decide : 1 ≤ 2) f hξ_indep hξ_id hα hL hφ (by
    rcases lt_or_eq_of_le hα.2 with hlt | rfl
    · exact Or.inl (by norm_num; exact hlt)
    · rcases hL_lim with htop | hfin
      · exact Or.inr (Or.inl ⟨by norm_num, htop⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, hfin⟩)) hU_meas hU_int hU_indep hZ

/-- Stationary counterpart of Theorem 4.1
on `EuclideanSpace ℝ (Fin 1)` for any square-integrable shift $U$ independent of $\xi$. -/
theorem thm_cv_stat_no_clt_alpha_1_dim_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x : Fin 1 → ℤ, IdentDistrib (ξ x) (ξ 0) P P)
    {c : ℝ} (hc : 0 < c)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) 1 (fun _ ↦ c))
    {U : Ω → EuclideanSpace ℝ (Fin 1)}
    (hU_meas : AEMeasurable U P) (hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P) :
    (∀ f : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ), ∃! μ : ProbabilityMeasure ℝ, IsMomentDeterminate μ ∧
      TendstoInDistribution
        (fun r ω ↦ statLinearStat f ξ U r ω - r * ∫ x : EuclideanSpace ℝ (Fin 1), f x)
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (μ : Measure ℝ)) ∧
    (∀ μ : ProbabilityMeasure ℝ, TendstoInDistribution
      (fun r ω ↦ statLinearStat (schwartzOneEquiv.symm gaussianSchwartz1D) ξ U r ω -
        r * ∫ x : EuclideanSpace ℝ (Fin 1), schwartzOneEquiv.symm gaussianSchwartz1D x)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (μ : Measure ℝ) →
      ∀ (m : ℝ) (v : ℝ≥0), (μ : Measure ℝ) ≠ gaussianReal m v) := by
  have htransfer : ∀ (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ)) (μ : ProbabilityMeasure ℝ),
      TendstoInDistribution
        (fun r ω ↦ nonStatLinearStat f ξ r ω - r * ∫ x : EuclideanSpace ℝ (Fin 1), f x)
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (μ : Measure ℝ) →
      TendstoInDistribution
        (fun r ω ↦ statLinearStat f ξ U r ω - r * ∫ x : EuclideanSpace ℝ (Fin 1), f x)
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (μ : Measure ℝ) := fun f μ hdist ↦ by
    rcases integral_sq_sub_nonStat_stat_le f hξ_indep hξ_id zero_lt_one with ⟨_, _, hsq_ub⟩
    have h_int : ∀ᶠ r : ℝ in atTop,
        Integrable (fun ω ↦ (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2) P :=
      (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ (hsq_ub hU_meas hU_int hU_indep hr).1
    have h_L2 : Tendsto (fun r : ℝ ↦ (1 : ℝ) ^ 2 *
        ∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P) atTop (𝓝 0) := by
      simpa only [one_pow, one_mul] using
        tendsto_integral_sq_sub_nonStat_stat_zero_of_dim_le_two (by decide) f hξ_indep hξ_id
          hU_meas hU_int hU_indep
    have hdist' : TendstoInDistribution
        (fun r ω ↦ (1 : ℝ) * (nonStatLinearStat f ξ r ω - r * ∫ x, f x))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (μ : Measure ℝ) := by
      simpa only [one_mul] using hdist
    simpa only [one_mul] using
      tendstoInDistribution_stat_of_L2_diff_zero f hξ_id hU_meas hU_indep h_int h_L2 hdist'
  obtain ⟨hpart1, hpart2⟩ := thm_no_clt_alpha_1_dim_one hξ_indep hξ_id hc hφ
  refine ⟨fun f ↦ ?_, fun μ hμ ↦ ?_⟩
  · obtain ⟨μ, ⟨hdet, hdist⟩, huniq⟩ := hpart1 f
    refine ⟨μ, ⟨hdet, htransfer f μ hdist⟩, fun ν ⟨_, hν_dist⟩ ↦ ?_⟩
    exact Subtype.ext (by
      have huniq_eq := tendstoInDistribution_unique _ hν_dist (htransfer f μ hdist)
      simpa [Measure.map_id] using huniq_eq)
  · obtain ⟨μ₀, ⟨_, hdist₀⟩, _⟩ := hpart1 (schwartzOneEquiv.symm gaussianSchwartz1D)
    have heq : μ = μ₀ := Subtype.ext (by
      have huniq_eq := tendstoInDistribution_unique _ hμ
        (htransfer (schwartzOneEquiv.symm gaussianSchwartz1D) μ₀ hdist₀)
      simpa [Measure.map_id] using huniq_eq)
    exact heq ▸ hpart2 μ₀ hdist₀

/-- One-dimensional stationary counterpart of Theorem 4.1 on `ℝ` for any square-integrable shift
$U$ independent of $\xi$. -/
theorem thm_cv_stat_no_clt_alpha_1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℤ → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_id : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P)
    {c : ℝ} (hc : 0 < c)
    (hφ : HasCharFun1DAsymptotic (perturbationCharFun1D (ξ 0) P) 1 c)
    {U : Ω → ℝ} (hU_meas : AEMeasurable U P) (hU_int : Integrable (fun ω ↦ U ω ^ 2) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P) :
    (∀ f : 𝓢(ℝ, ℝ), ∃! μ : ProbabilityMeasure ℝ, IsMomentDeterminate μ ∧
      TendstoInDistribution (fun r ω ↦ statLinearStat1D f ξ U r ω - r * ∫ x : ℝ, f x)
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (μ : Measure ℝ)) ∧
    (∀ μ : ProbabilityMeasure ℝ, TendstoInDistribution
      (fun r ω ↦ statLinearStat1D gaussianSchwartz1D ξ U r ω -
        r * ∫ x : ℝ, gaussianSchwartz1D x)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (μ : Measure ℝ) →
      ∀ (m : ℝ) (v : ℝ≥0), (μ : Measure ℝ) ≠ gaussianReal m v) := by
  let ξ₁ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun x ω ↦ euclideanOneEquiv.symm (ξ (x 0) ω)
  let U₁ : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ euclideanOneEquiv.symm (U ω)
  have hξ₁_indep : iIndepFun ξ₁ P :=
    (hξ_indep.precomp (g := fun x : Fin 1 → ℤ ↦ x 0) (fun x y (h : x 0 = y 0) ↦ funext fun i ↦ by
      have hi : i = 0 := Subsingleton.elim i 0; rw [hi, h])).comp
      (fun _ t ↦ euclideanOneEquiv.symm t) fun _ ↦ euclideanOneEquiv.symm.continuous.measurable
  have hξ₁_id : ∀ x, IdentDistrib (ξ₁ x) (ξ₁ 0) P P := fun x ↦
    (hξ_id (x 0)).comp euclideanOneEquiv.symm.continuous.measurable
  have hφ₁ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ₁ 0) P) 1 (fun _ ↦ c) := by
    have hcoord : (fun ω ↦ ξ₁ 0 ω 0) = ξ 0 := funext fun ω ↦ by
      dsimp only [ξ₁]; rw [euclideanOneEquiv_symm_apply]; rfl
    exact hasCharFun1DAsymptotic_coord_iff_radial.mp (by rwa [hcoord])
  have hU₁_meas : AEMeasurable U₁ P :=
    euclideanOneEquiv.symm.continuous.measurable.comp_aemeasurable hU_meas
  have hU₁_int : Integrable (fun ω ↦ ‖U₁ ω‖ ^ 2) P :=
    hU_int.congr (Eventually.of_forall fun ω ↦ by
      dsimp only [U₁]; rw [euclideanOneEquiv.symm.norm_map, Real.norm_eq_abs, sq_abs])
  have hU₁_indep : IndepFun U₁ (fun ω x ↦ ξ₁ x ω) P := by
    let ψ : (ℤ → ℝ) → ((Fin 1 → ℤ) → EuclideanSpace ℝ (Fin 1)) :=
      fun η x ↦ euclideanOneEquiv.symm (η (x 0))
    have hψ_m : Measurable ψ := Measurable.of_eval fun x ↦
      euclideanOneEquiv.symm.continuous.measurable.comp (measurable_pi_apply (x 0))
    exact hU_indep.comp euclideanOneEquiv.symm.continuous.measurable hψ_m
  have hstat_eq : ∀ (f : 𝓢(ℝ, ℝ)) (r : ℝ) (ω : Ω),
      statLinearStat (schwartzOneEquiv.symm f) ξ₁ U₁ r ω = statLinearStat1D f ξ U r ω :=
    fun f r ω ↦ by
      have h := statLinearStat_dim_one_eq (schwartzOneEquiv.symm f) ξ₁ U₁ r ω
      simpa [ξ₁, U₁, euclideanOneEquiv_symm_apply] using h
  have hint_eq : ∀ f : 𝓢(ℝ, ℝ),
      (∫ x : EuclideanSpace ℝ (Fin 1), schwartzOneEquiv.symm f x) = ∫ x : ℝ, f x := fun f ↦ by
    have hmp : MeasurePreserving euclideanOneEquiv volume volume :=
      euclideanOneEquiv.measurePreserving
    rw [← hmp.integral_comp euclideanOneEquiv.toHomeomorph.measurableEmbedding f]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [schwartzOneEquiv_symm_apply, euclideanOneEquiv_apply]
  obtain ⟨h1, h2⟩ := thm_cv_stat_no_clt_alpha_1_dim_one hξ₁_indep hξ₁_id hc hφ₁
    hU₁_meas hU₁_int hU₁_indep
  refine ⟨fun f ↦ ?_, fun μ hμ ↦ h2 μ (hμ.congr (fun r ↦ Eventually.of_forall fun ω ↦ by
    dsimp only; rw [hstat_eq, hint_eq]) (Eventually.of_forall fun _ ↦ rfl))⟩
  obtain ⟨μ, ⟨hdet, hdist⟩, huniq⟩ := h1 (schwartzOneEquiv.symm f)
  refine ⟨μ, ⟨hdet, hdist.congr (fun r ↦ Eventually.of_forall fun ω ↦ by
      dsimp only; rw [hstat_eq, hint_eq]) (Eventually.of_forall fun _ ↦ rfl)⟩,
    fun ν ⟨hν_det, hν_dist⟩ ↦ huniq ν ⟨hν_det, hν_dist.congr
      (fun r ↦ Eventually.of_forall fun ω ↦ by dsimp only; rw [hstat_eq, hint_eq])
      (Eventually.of_forall fun _ ↦ rfl)⟩⟩

/-- Stationary counterpart of Theorem 4.2
on `EuclideanSpace ℝ (Fin 1)` for any square-integrable shift $U$ independent of $\xi$. -/
theorem thm_cv_stat_alpha_stable_dim_one {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1)}
    (hindep : iIndepFun ξ P) (hξ : ∀ x : Fin 1 → ℤ, IdentDistrib (ξ x) (ξ 0) P P)
    {α c : ℝ} (hα : α ∈ Ioc 1 2) (hc : 0 < c)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α (fun _ ↦ c))
    {U : Ω → EuclideanSpace ℝ (Fin 1)}
    (hU_meas : AEMeasurable U P) (hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ)) {S : Ω' → ℝ}
    (hS : HasLaw S (paperStableMeasure α 1) P') :
    TendstoInDistribution
      (fun r ω ↦ r ^ ((α - 1) / α) *
        (statLinearStat f ξ U r ω - r * ∫ x : EuclideanSpace ℝ (Fin 1), f x))
      atTop (fun ω' ↦ (c * ∫ x : ℝ, |deriv (schwartzOneEquiv f) x| ^ α) ^ (1 / α) * S ω')
      (fun _ ↦ P) P' :=
  tendstoInDistribution_stat_of_rpow_norm f hindep hξ hα hc hφ hU_meas hU_int hU_indep
    (thm_cv_alpha_stable_dim_one hindep hξ hα hc hφ f hS)

/-- One-dimensional stationary counterpart of Theorem 4.2 on `ℝ` for any square-integrable shift
$U$ independent of $\xi$. -/
theorem thm_cv_stat_alpha_stable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : ℤ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P)
    {α c : ℝ} (hα : α ∈ Ioc 1 2) (hc : 0 < c)
    (hφ : HasCharFun1DAsymptotic (perturbationCharFun1D (ξ 0) P) α c)
    {U : Ω → ℝ} (hU_meas : AEMeasurable U P) (hU_int : Integrable (fun ω ↦ U ω ^ 2) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
    (f : 𝓢(ℝ, ℝ)) {S : Ω' → ℝ}
    (hS : HasLaw S (paperStableMeasure α 1) P') :
    TendstoInDistribution
      (fun r ω ↦ r ^ ((α - 1) / α) * (statLinearStat1D f ξ U r ω - r * ∫ x : ℝ, f x))
      atTop (fun ω' ↦ (c * ∫ x : ℝ, |deriv f x| ^ α) ^ (1 / α) * S ω') (fun _ ↦ P) P' :=
  tendstoInDistribution_stat1D_of_rpow_norm f hindep hξ hα hc hφ hU_meas hU_int hU_indep
    (thm_cv_alpha_stable hindep hξ hα hc hφ f hS)

/-! ### 3. Non-Zero Mean Perturbations (Remark 8) -/

/-- Non-zero mean extension of Theorem 3.4: if $(\xi_x - \mu)$ satisfies the regularly varying
characteristic-function hypothesis, then $T_r^0$ for $(\xi_x)$ satisfies the same CLT, proved by
applying `thm_cv_stat_regVar` to $(\xi_x - \mu)$ with constant shift $U \equiv \mu$. -/
theorem thm_tcl_var_unbounded_2_non_centered (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    (μ : EuclideanSpace ℝ (Fin 2))
    {α : ℝ} (hα : α ∈ Ioc 0 2)
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hL_lim : Tendsto L (𝓝[>] 0) atTop ∨ ∃ c : ℝ, Tendsto L (𝓝[>] 0) (𝓝 c))
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (fun ω ↦ ξ 0 ω - μ) P) α L)
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨2 * ∫ x : EuclideanSpace ℝ (Fin 2),
      ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α, mul_nonneg zero_le_two (integral_nonneg fun _ ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))⟩) P') :
    TendstoInDistribution
      (fun r ω ↦ L r⁻¹ ^ (-(1 / 2 : ℝ)) * r ^ ((α - 2) / 2) *
        (nonStatLinearStat f ξ r ω - r ^ 2 * ∫ x, f x))
      atTop Z (fun _ ↦ P) P' := by
  let ξ' : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2) := fun x ω ↦ ξ x ω - μ
  have hsub_m : Measurable fun v : EuclideanSpace ℝ (Fin 2) ↦ v - μ := measurable_id.sub_const μ
  have hξ'_indep : iIndepFun ξ' P := hξ_indep.comp (fun _ v ↦ v - μ) (fun _ ↦ hsub_m)
  have hξ'_id : ∀ x, IdentDistrib (ξ' x) (ξ' 0) P P := fun x ↦ (hξ_id x).comp hsub_m
  have hstat := thm_cv_stat_regVar f hξ'_indep hξ'_id hα hL hL_lim hφ
    (U := fun _ ↦ μ) aemeasurable_const (integrable_const _) (indepFun_const_left _ _) hZ
  refine hstat.congr (fun r ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  congr 2
  rw [statLinearStat_def, nonStatLinearStat_def]
  refine tsum_congr fun x ↦ congrArg f (congrArg (r⁻¹ • ·) ?_)
  dsimp only [ξ']; abel

/-- Non-zero mean extension of Theorem 4.2: if $(\xi_x - \mu)$ satisfies $1 - \varphi_{\xi_0 -
\mu}(t)
\sim c |t|^\alpha$ ($\alpha \in (1, 2]$), then $T_r^0$ for $(\xi_x)$ converges to the same
$\alpha$-stable limit, proved via `thm_cv_stat_alpha_stable` with constant shift $U \equiv \mu$. -/
theorem thm_cv_alpha_stable_non_centered {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : ℤ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P) (μ : ℝ)
    {α c : ℝ} (hα : α ∈ Ioc 1 2) (hc : 0 < c)
    (hφ : HasCharFun1DAsymptotic (perturbationCharFun1D (fun ω ↦ ξ 0 ω - μ) P) α c)
    (f : 𝓢(ℝ, ℝ)) {S : Ω' → ℝ}
    (hS : HasLaw S (paperStableMeasure α 1) P') :
    TendstoInDistribution
      (fun r ω ↦ r ^ ((α - 1) / α) * (nonStatLinearStat1D f ξ r ω - r * ∫ x : ℝ, f x))
      atTop (fun ω' ↦ (c * ∫ x : ℝ, |deriv f x| ^ α) ^ (1 / α) * S ω') (fun _ ↦ P) P' := by
  let ξ' : ℤ → Ω → ℝ := fun x ω ↦ ξ x ω - μ
  have hsub_m : Measurable fun v : ℝ ↦ v - μ := measurable_id.sub_const μ
  have hξ'_indep : iIndepFun ξ' P := hindep.comp (fun _ v ↦ v - μ) (fun _ ↦ hsub_m)
  have hξ'_id : ∀ x, IdentDistrib (ξ' x) (ξ' 0) P P := fun x ↦ (hξ x).comp hsub_m
  have hstat := thm_cv_stat_alpha_stable hξ'_indep hξ'_id hα hc hφ
    (U := fun _ ↦ μ) aemeasurable_const (integrable_const _) (indepFun_const_left _ _) f hS
  refine hstat.congr (fun r ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  congr 2
  rw [statLinearStat1D_def, nonStatLinearStat1D_def]
  refine tsum_congr fun x ↦ congrArg f (congrArg (· / r) ?_)
  dsimp only [ξ']; ring

/-! ### 4. Unified Synthesis Theorem (Theorem 1.1) -/

/-- **Theorem 1.1(1)**: for $d \ge 3$, non-null
$f \in \mathcal{S}(\mathbb{R}^d)$, i.i.d. non-constant perturbations $\xi$, $U \sim
\mathrm{Unif}([-1/2, 1/2]^d)$ independent of $\xi$, and $i \in \{0, 1\}$,
$\mathrm{Var}[T_r^i]^{-1/2}(T_r^i - r^d \int f) \Rightarrow \mathcal{N}(0, 1)$. -/
theorem thm_synthese_1 {d : ℕ} (hd : 3 ≤ d) (i : Fin 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hf : ∃ x₀, f x₀ ≠ 0)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    (hξ_nonconst : ¬ ∃ c : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, ξ 0 ω = c)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : HasLaw U (uniformUnitCubeMeasure d) P) (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun r ω ↦ (variance (linearStat i f ξ U r) P) ^ (-(1 / 2 : ℝ)) *
        (linearStat i f ξ U r ω - r ^ d * ∫ x, f x))
      atTop Z (fun _ ↦ P) P' := by
  fin_cases i
  · simpa only [Fin.zero_eta, linearStat_zero] using
      thm_tcl_var_unbouded hd f hf hξ_indep hξ_id hξ_nonconst hZ
  · simpa only [Fin.mk_one, linearStat_one] using
      thm_cv_stat_dim_ge_three hd f hf hξ_indep hξ_id hξ_nonconst hU.aemeasurable
        (integrable_norm_sq_of_hasLaw_uniformUnitCubeMeasure hU) hU_indep hZ

/-- **Theorem 1.1(2)**: for $d = 2$,
square-integrable i.i.d. perturbations $\xi$, $U \sim \mathrm{Unif}([-1/2, 1/2]^2)$ independent of
$\xi$, and $i \in \{0, 1\}$, $T_r^i - r^2 \int f \Rightarrow \mathcal{N}(0, 2\pi^2 \int
|\mathcal{F}[f](x)|^2 \mathbb{E}[|\langle \xi_0 - \xi_0', x\rangle|^2]\,\mathrm{d}x)$
(verified factor $2\pi^2$, `README.md` `## Formalization Notes`). -/
theorem thm_synthese_2 (i : Fin 2) (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
    {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    (hξ_L2 : Integrable (fun ω ↦ ‖ξ 0 ω‖ ^ 2) P)
    {U : Ω → EuclideanSpace ℝ (Fin 2)}
    (hU : HasLaw U (uniformUnitCubeMeasure 2) P) (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
    {ξ₁ ξ₂ : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hξ₁ : IdentDistrib ξ₁ (ξ 0) P' P) (hξ₂ : IdentDistrib ξ₂ (ξ 0) P' P)
    (hindep₁₂ : ξ₁ ⟂ᵢ[P'] ξ₂) {Z : Ω'' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨2 * Real.pi ^ 2 *
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖fourierPaperReal f x‖ ^ 2 *
        ∫ ω', ⟪ξ₁ ω' - ξ₂ ω', x⟫ ^ 2 ∂P', by positivity⟩) P'') :
    TendstoInDistribution (fun r ω ↦ linearStat i f ξ U r ω - r ^ 2 * ∫ x, f x)
      atTop Z (fun _ ↦ P) P'' := by
  fin_cases i
  · simpa only [Fin.zero_eta, linearStat_zero] using
      thm_tcl_var_bouded f hξ_indep hξ_id hξ_L2 hξ₁ hξ₂ hindep₁₂ hZ
  · simpa only [Fin.mk_one, linearStat_one] using
      thm_cv_stat_dim_two_L2 f hξ_indep hξ_id hξ_L2 hU.aemeasurable
        (integrable_norm_sq_of_hasLaw_uniformUnitCubeMeasure hU) hU_indep hξ₁ hξ₂ hindep₁₂ hZ

/-- **Theorem 1.1(3)**: for $d = 2$,
non-null $f$, heavy-tailed i.i.d. perturbations with $\mathbb{E}[\|\xi_0\|^\nu] = \infty$
($\nu \in (0, 2)$), $U \sim \mathrm{Unif}([-1/2, 1/2]^2)$ independent of $\xi$, and
$i \in \{0, 1\}$, there exists a diverging positive sequence $(r_n)$ with
$\mathrm{Var}[T_{r_n}^i]^{-1/2}(T_{r_n}^i - r_n^2 \int f) \Rightarrow \mathcal{N}(0, 1)$. -/
theorem thm_synthese_3 (i : Fin 2) (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) (hf : ∃ x₀, f x₀ ≠ 0)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {ν : ℝ} (hν : ν ∈ Ioo 0 2) (h_inf : ¬ Integrable (fun ω ↦ ‖ξ 0 ω‖ ^ ν) P)
    {U : Ω → EuclideanSpace ℝ (Fin 2)}
    (hU : HasLaw U (uniformUnitCubeMeasure 2) P) (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      TendstoInDistribution
        (fun n ω ↦ (variance (linearStat i f ξ U (r n)) P) ^ (-(1 / 2 : ℝ)) *
          (linearStat i f ξ U (r n) ω - (r n) ^ 2 * ∫ x, f x))
        atTop Z (fun _ ↦ P) P' := by
  fin_cases i
  · simpa only [Fin.zero_eta, linearStat_zero] using
      thm_tcl_var_unbounded_2_ss f hf hξ_indep hξ_id hν h_inf hZ
  · simpa only [Fin.mk_one, linearStat_one] using
      thm_cv_stat_dim_two_heavy_tail f hf hξ_indep hξ_id hν h_inf hU.aemeasurable
        (integrable_norm_sq_of_hasLaw_uniformUnitCubeMeasure hU) hU_indep hZ

/-- **Theorem 1.1(4)**: under
$1 - \varphi(x) \sim L(|x|)|x|^\alpha$ ($\alpha \in (0, 2]$, $L$ slowly varying at $0$ with a
limit in $[0, \infty]$), if $d \ge 2$ or ($d = 1$ with $\alpha < 1$ or $\alpha = 1$ and
$L \to \infty$), then for $U \sim \mathrm{Unif}([-1/2, 1/2]^d)$ independent of $\xi$ and
$i \in \{0, 1\}$, $L(1/r)^{-1/2} r^{(\alpha - d)/2}(T_r^i - r^d \int f) \Rightarrow
\mathcal{N}(0, 2 \int |\mathcal{F}[f](x)|^2 |x|^\alpha\,\mathrm{d}x)$ (verified factor $2$,
`README.md` `## Formalization Notes`). -/
theorem thm_synthese_4 {d : ℕ} (hd : 1 ≤ d) (i : Fin 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α : ℝ} (hα : α ∈ Ioc 0 2)
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hL_lim : Tendsto L (𝓝[>] 0) atTop ∨ ∃ c : ℝ, Tendsto L (𝓝[>] 0) (𝓝 c))
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α L)
    (h_regime : 2 ≤ d ∨ (d = 1 ∧ (α < 1 ∨ (α = 1 ∧ Tendsto L (𝓝[>] 0) atTop))))
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : HasLaw U (uniformUnitCubeMeasure d) P) (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨2 * ∫ x : EuclideanSpace ℝ (Fin d),
      ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α, mul_nonneg zero_le_two (integral_nonneg fun _ ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))⟩) P') :
    TendstoInDistribution
      (fun r ω ↦ L r⁻¹ ^ (-(1 / 2 : ℝ)) * r ^ ((α - (d : ℝ)) / 2) *
        (linearStat i f ξ U r ω - r ^ d * ∫ x, f x))
      atTop Z (fun _ ↦ P) P' := by
  have h_case : α < (d : ℝ) ∨ (α = (d : ℝ) ∧ Tendsto L (𝓝[>] 0) atTop) ∨
      (d = 2 ∧ α = 2 ∧ ∃ c : ℝ, Tendsto L (𝓝[>] 0) (𝓝 c)) := by
    rcases h_regime with hd2 | ⟨rfl, hα1 | ⟨rfl, htop⟩⟩
    · rcases eq_or_lt_of_le hd2 with rfl | hd3
      · rcases lt_or_eq_of_le hα.2 with hlt | rfl
        · exact Or.inl (by norm_num; exact hlt)
        · rcases hL_lim with htop | hfin
          · exact Or.inr (Or.inl ⟨by norm_num, htop⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl, hfin⟩)
      · have hd3' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
        exact Or.inl (by linarith [hα.2])
    · exact Or.inl (by simpa using hα1)
    · exact Or.inr (Or.inl ⟨by norm_num, htop⟩)
  fin_cases i
  · simpa only [Fin.zero_eta, linearStat_zero] using
      thm_tcl_var_unbounded_2_gen hd f hξ_indep hξ_id hα hL hφ h_case hZ
  · simpa only [Fin.mk_one, linearStat_one] using
      thm_cv_stat_regVar_gen hd f hξ_indep hξ_id hα hL hφ h_case hU.aemeasurable
        (integrable_norm_sq_of_hasLaw_uniformUnitCubeMeasure hU) hU_indep hZ

/-- **Theorem 1.1(5)**: for $d = \alpha = 1$,
$c \in (0, \infty)$, $1 - \varphi(x) \sim c|x|$, $U \sim \mathrm{Unif}([-1/2, 1/2])$ independent
of $\xi$, and $i \in \{0, 1\}$, $T_r^i - r \int_{\mathbb{R}} f$ converges in distribution to a
unique moment-determinate probability law (having finite moments of all orders), which is not
Gaussian for $f(x) = e^{-x^2}$. -/
theorem thm_synthese_5 (i : Fin 2) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x : Fin 1 → ℤ, IdentDistrib (ξ x) (ξ 0) P P)
    {c : ℝ} (hc : 0 < c)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) 1 (fun _ ↦ c))
    {U : Ω → EuclideanSpace ℝ (Fin 1)}
    (hU : HasLaw U (uniformUnitCubeMeasure 1) P) (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P) :
    (∀ f : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ), ∃! μ : ProbabilityMeasure ℝ,
      IsMomentDeterminate μ ∧ (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ)) ∧
      TendstoInDistribution
        (fun r ω ↦ linearStat i f ξ U r ω - r * ∫ x : EuclideanSpace ℝ (Fin 1), f x)
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (μ : Measure ℝ)) ∧
    (∀ μ : ProbabilityMeasure ℝ, TendstoInDistribution
      (fun r ω ↦ linearStat i (schwartzOneEquiv.symm gaussianSchwartz1D) ξ U r ω -
        r * ∫ x : EuclideanSpace ℝ (Fin 1), schwartzOneEquiv.symm gaussianSchwartz1D x)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (μ : Measure ℝ) →
      ∀ (m : ℝ) (v : ℝ≥0), (μ : Measure ℝ) ≠ gaussianReal m v) := by
  fin_cases i
  · obtain ⟨h1, h2⟩ := thm_no_clt_alpha_1_dim_one hξ_indep hξ_id hc hφ
    refine ⟨fun f ↦ ?_, fun μ hμ ↦ h2 μ (by simpa only [Fin.zero_eta, linearStat_zero] using hμ)⟩
    obtain ⟨μ, ⟨hdet, hdist⟩, huniq⟩ := h1 f
    exact ⟨μ, ⟨hdet, hdet.integrable_pow,
        by simpa only [Fin.zero_eta, linearStat_zero] using hdist⟩,
      fun ν ⟨hν_det, _, hν_dist⟩ ↦
        huniq ν ⟨hν_det, by simpa only [Fin.zero_eta, linearStat_zero] using hν_dist⟩⟩
  · obtain ⟨h1, h2⟩ := thm_cv_stat_no_clt_alpha_1_dim_one hξ_indep hξ_id hc hφ hU.aemeasurable
      (integrable_norm_sq_of_hasLaw_uniformUnitCubeMeasure hU) hU_indep
    refine ⟨fun f ↦ ?_, fun μ hμ ↦ h2 μ (by simpa only [Fin.mk_one, linearStat_one] using hμ)⟩
    obtain ⟨μ, ⟨hdet, hdist⟩, huniq⟩ := h1 f
    exact ⟨μ, ⟨hdet, hdet.integrable_pow,
        by simpa only [Fin.mk_one, linearStat_one] using hdist⟩,
      fun ν ⟨hν_det, _, hν_dist⟩ ↦
        huniq ν ⟨hν_det, by simpa only [Fin.mk_one, linearStat_one] using hν_dist⟩⟩

/-- **Theorem 1.1(6)**: for $d = 1$,
$\alpha \in (1, 2]$, $c \in (0, \infty)$, $1 - \varphi(x) \sim c|x|^\alpha$,
$U \sim \mathrm{Unif}([-1/2, 1/2])$ independent of $\xi$, and $i \in \{0, 1\}$,
$r^{(\alpha - 1)/\alpha}(T_r^i - r \int_{\mathbb{R}} f) \Rightarrow
(c \int_{\mathbb{R}} |f'(x)|^\alpha\,\mathrm{d}x)^{1/\alpha} S_\alpha$. -/
theorem thm_synthese_6 (i : Fin 2) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1)}
    (hindep : iIndepFun ξ P) (hξ : ∀ x : Fin 1 → ℤ, IdentDistrib (ξ x) (ξ 0) P P)
    {α c : ℝ} (hα : α ∈ Ioc 1 2) (hc : 0 < c)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α (fun _ ↦ c))
    {U : Ω → EuclideanSpace ℝ (Fin 1)}
    (hU : HasLaw U (uniformUnitCubeMeasure 1) P) (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ)) {S : Ω' → ℝ}
    (hS : HasLaw S (paperStableMeasure α 1) P') :
    TendstoInDistribution
      (fun r ω ↦ r ^ ((α - 1) / α) *
        (linearStat i f ξ U r ω - r * ∫ x : EuclideanSpace ℝ (Fin 1), f x))
      atTop (fun ω' ↦ (c * ∫ x : ℝ, |deriv (schwartzOneEquiv f) x| ^ α) ^ (1 / α) * S ω')
      (fun _ ↦ P) P' := by
  fin_cases i
  · simpa only [Fin.zero_eta, linearStat_zero] using
      thm_cv_alpha_stable_dim_one hindep hξ hα hc hφ f hS
  · simpa only [Fin.mk_one, linearStat_one] using
      thm_cv_stat_alpha_stable_dim_one hindep hξ hα hc hφ hU.aemeasurable
        (integrable_norm_sq_of_hasLaw_uniformUnitCubeMeasure hU) hU_indep f hS

end Papers.arxiv_2503_02627
