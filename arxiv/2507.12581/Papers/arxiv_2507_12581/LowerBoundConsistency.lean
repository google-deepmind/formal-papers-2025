module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juraj Bodik, Yaxuan Huang, Bin Yu,
   "Cross-World Assumption and Refining Prediction Intervals for Individual Treatment Effects",
   arXiv:2507.12581 (v2), https://arxiv.org/abs/2507.12581. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2507_12581.LowerBound

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Plug-In Consistency of Auxiliary-Covariate Correlation Lower Bounds

Formalization of Appendix A.1 (`sections/Appendix_A_rho_estimation.tex:19-30`,
`sections/lemma_rho_consistency.tex:3-81`) of Bodik, Huang, and Yu, *Cross-World Assumption and
Refining Prediction Intervals for Individual Treatment Effects* (`arXiv:2507.12581v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_12581.tendstoInMeasure_integral_of_dominated`: conditional dominated
  convergence in probability on an auxiliary sample space `(Ω', P')` and conditional law `ν`.
* `Papers.arxiv_2507_12581.tendstoInMeasure_cov_of_dominated`,
  `Papers.arxiv_2507_12581.tendstoInMeasure_sqrt_mul_integral_of_dominated`: plug-in consistency
  in probability of the explained conditional covariance estimator $\widehat A_n$ and residual
  Cauchy--Schwarz envelope estimator $\widehat B_{L,n}$.
* `Papers.arxiv_2507_12581.tendstoInMeasure_rhoLowerUnrestricted`,
  `Papers.arxiv_2507_12581.tendstoInMeasure_rhoLowerPosCov`,
  `Papers.arxiv_2507_12581.rhoLowerUnrestricted_consistency`,
  `Papers.arxiv_2507_12581.rhoLowerPosCov_consistency`: Slutsky continuous-mapping and full
  plug-in consistency of $\widehat{\tilde\rho}_{L,n}(x)$ and $\widehat{\rho}_{L,n}(x)$.
* `Papers.arxiv_2507_12581.tendsto_measureReal_sub_le_of_tendstoInMeasure`,
  `Papers.arxiv_2507_12581.ae_tendsto_rhoLowerUnrestricted_crossWorldCorr`,
  `Papers.arxiv_2507_12581.ae_tendsto_rhoLowerPosCov_crossWorldCorr`: end-to-end asymptotic
  lower-bound validity $\lim_{n \to \infty} P'(\widehat\rho_{L,n}(x) - \varepsilon \le \rho(x)) = 1$
  wired directly to `crossWorldCorr P X Y₀ Y₁ x` and `condDistrib Z X P x`.

## Source correspondence

* `first_equation_in_appendix_A`, `eq:rho_lower_asymp_ineq`,
  `lem_appendix_rho_lower_consistency` (`sections/Appendix_A_rho_estimation.tex:19-30`,
  `sections/lemma_rho_consistency.tex:3-81`): `tendstoInMeasure_integral_of_dominated`,
  `tendstoInMeasure_cov_of_dominated`, `tendstoInMeasure_sqrt_mul_integral_of_dominated`,
  `tendstoInMeasure_rhoLowerUnrestricted`, `tendstoInMeasure_rhoLowerPosCov`,
  `rhoLowerUnrestricted_consistency`, `rhoLowerPosCov_consistency`,
  `tendsto_measureReal_sub_le_of_tendstoInMeasure`,
  `ae_tendsto_rhoLowerUnrestricted_crossWorldCorr`, `ae_tendsto_rhoLowerPosCov_crossWorldCorr`,
  `exists_nontrivial_consistency_witness`.

## Formalization notes

In `sections/Appendix_A_rho_estimation.tex:8-9` and `sections/lemma_rho_consistency.tex:22,62-64`,
the denominator of $\tilde\rho_L(x)$ and $\rho_L(x)$ is written as $\sigma_0(x)\sigma_1(x)$
(treating $\sigma_t(x)$ as a conditional standard deviation, cf. line 23 $\sigma_t^2(x)$), whereas
`sections/2.tex:111-120` and `sections/lemma_rho_consistency.tex:14,37` define
$\sigma_t(x) = \mathrm{Var}(Y(t)\mid X=x)$ and divide by $\sqrt{\sigma_0(x)\sigma_1(x)}$. We follow
the canonical variance convention of Eq. `eq:rho_lower` and Eq. `eq_rho_L` throughout via
`rhoLowerUnrestricted` and `rhoLowerPosCov`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2507_12581

section Consistency

private lemma tendstoInMeasure_const_comp_continuousAt {ι Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {l : Filter ι} {X : ι → Ω' → ℝ} {c : ℝ} (Φ : ℝ → ℝ)
    (hΦ : ContinuousAt Φ c) (hX : TendstoInMeasure P' X l (fun _ ↦ c)) :
    TendstoInMeasure P' (fun i ω' ↦ Φ (X i ω')) l (fun _ ↦ Φ c) := by
  rw [tendstoInMeasure_iff_dist] at hX ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hΦ ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX δ hδ_pos)
    (fun _ ↦ bot_le) (fun i ↦ measure_mono fun ω' hω' ↦ ?_)
  by_contra hlt
  exact not_lt_of_ge hω' (hδ (lt_of_not_ge hlt))

private lemma tendstoInMeasure_const_sub {ι Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {l : Filter ι} {X Y : ι → Ω' → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure P' X l (fun _ ↦ a)) (hY : TendstoInMeasure P' Y l (fun _ ↦ b)) :
    TendstoInMeasure P' (fun i ω' ↦ X i ω' - Y i ω') l (fun _ ↦ a - b) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  have hsum : Tendsto
      (fun i ↦ P' {ω' | ε / 2 ≤ ‖X i ω' - a‖} + P' {ω' | ε / 2 ≤ ‖Y i ω' - b‖}) l (𝓝 0) := by
    simpa only [zero_add] using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) (fun i ↦ (measure_mono fun ω' hω' ↦ ?_).trans (measure_union_le _ _))
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot hω'
  have htri : ‖(X i ω' - Y i ω') - (a - b)‖ ≤ ‖X i ω' - a‖ + ‖Y i ω' - b‖ := by
    simpa only [Real.norm_eq_abs] using
      (show |(X i ω' - Y i ω') - (a - b)| ≤ |X i ω' - a| + |Y i ω' - b| by
        rw [show (X i ω' - Y i ω') - (a - b) = (X i ω' - a) - (Y i ω' - b) by ring]
        exact abs_sub _ _)
  linarith [hnot.1, hnot.2]

private lemma tendstoInMeasure_const_mul {ι Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {l : Filter ι} {X Y : ι → Ω' → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure P' X l (fun _ ↦ a)) (hY : TendstoInMeasure P' Y l (fun _ ↦ b)) :
    TendstoInMeasure P' (fun i ω' ↦ X i ω' * Y i ω') l (fun _ ↦ a * b) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  let M : ℝ := |a| + |b| + 1
  have hM_pos : 0 < M := by positivity [abs_nonneg a, abs_nonneg b]
  let δ : ℝ := min 1 (ε / (2 * M))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hsum : Tendsto (fun i ↦ P' {ω' | δ ≤ ‖X i ω' - a‖} + P' {ω' | δ ≤ ‖Y i ω' - b‖})
      l (𝓝 0) := by
    simpa only [zero_add] using (hX δ hδ_pos).add (hY δ hδ_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) (fun i ↦ (measure_mono fun ω' hω' ↦ ?_).trans (measure_union_le _ _))
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hnot hω'
  have hy_le : |Y i ω'| ≤ |b| + 1 := by
    have h1 : |Y i ω'| - |b| ≤ |Y i ω' - b| := abs_sub_abs_le_abs_sub _ _
    have h2 : δ ≤ 1 := min_le_left _ _
    linarith [hnot.2]
  have hδM : δ * M ≤ ε / 2 := by
    have h2 : δ ≤ ε / (2 * M) := min_le_right _ _
    have h3 : (ε / (2 * M)) * M = ε / 2 := by field_simp [hM_pos.ne']
    nlinarith
  have hprod : |X i ω' * Y i ω' - a * b| < ε := by
    calc
      |X i ω' * Y i ω' - a * b| = |(X i ω' - a) * Y i ω' + a * (Y i ω' - b)| := by ring_nf
      _ ≤ |(X i ω' - a) * Y i ω'| + |a * (Y i ω' - b)| := abs_add_le _ _
      _ = |X i ω' - a| * |Y i ω'| + |a| * |Y i ω' - b| := by rw [abs_mul, abs_mul]
      _ ≤ δ * (|b| + 1) + |a| * δ := by
        nlinarith [hnot.1, hnot.2, abs_nonneg (X i ω' - a), abs_nonneg (Y i ω'), abs_nonneg a]
      _ = δ * M := by dsimp only [M]; ring
      _ ≤ ε / 2 := hδM
      _ < ε := half_lt_self hε
  exact not_lt_of_ge hω' hprod

private lemma tendstoInMeasure_const_div {ι Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {l : Filter ι} {X Y : ι → Ω' → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure P' X l (fun _ ↦ a)) (hY : TendstoInMeasure P' Y l (fun _ ↦ b))
    (hb : b ≠ 0) :
    TendstoInMeasure P' (fun i ω' ↦ X i ω' / Y i ω') l (fun _ ↦ a / b) := by
  have hinv := tendstoInMeasure_const_comp_continuousAt Inv.inv (continuousAt_inv₀ hb) hY
  simpa only [div_eq_mul_inv] using tendstoInMeasure_const_mul hX hinv

private lemma tendsto_integral_abs_sub_of_tendstoInMeasure_bdd {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {g : ℕ → Ω' → ℝ} {c M : ℝ}
    (hg_meas : ∀ n, Measurable (g n))
    (hg_tendsto : TendstoInMeasure P' g atTop (fun _ ↦ c))
    (hdom : ∀ n ω', |g n ω'| ≤ M) :
    |c| ≤ M ∧ Tendsto (fun n ↦ ∫ ω', |g n ω' - c| ∂P') atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ ω', g n ω' ∂P') atTop (𝓝 c) := by
  have hc_le : |c| ≤ M := by
    obtain ⟨ns, _, hae⟩ := hg_tendsto.exists_seq_tendsto_ae
    obtain ⟨ω₀, hω₀⟩ := hae.exists
    exact le_of_tendsto' hω₀.abs (fun k ↦ hdom (ns k) ω₀)
  have hl1 : Tendsto (fun n ↦ ∫ ω', |g n ω' - c| ∂P') atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hM_nonneg : 0 ≤ M := (abs_nonneg c).trans hc_le
    let C : ℝ := 2 * M
    have hmeas_tendsto :=
      (tendstoInMeasure_iff_measureReal_norm.mp hg_tendsto) (ε / 2) (half_pos hε)
    have hlin : Tendsto (fun n ↦ ε / 2 + C * P'.real {ω' | ε / 2 ≤ ‖g n ω' - c‖})
        atTop (𝓝 (ε / 2 + C * 0)) := tendsto_const_nhds.add (hmeas_tendsto.const_mul C)
    rw [mul_zero, add_zero] at hlin
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlin) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    let S : Set Ω' := {ω' | ε / 2 ≤ ‖g n ω' - c‖}
    have hS_meas : MeasurableSet S :=
      measurableSet_le measurable_const ((hg_meas n).sub measurable_const).norm
    have hdiff_meas : Measurable (fun ω' ↦ |g n ω' - c|) :=
      continuous_abs.measurable.comp ((hg_meas n).sub measurable_const)
    have hdiff_int : Integrable (fun ω' ↦ |g n ω' - c|) P' :=
      Integrable.of_bound hdiff_meas.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun ω' ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          linarith [abs_sub (g n ω') c, hdom n ω', hc_le])
    have hind_int : Integrable (S.indicator fun _ : Ω' ↦ (1 : ℝ)) P' :=
      (integrable_const (1 : ℝ)).indicator hS_meas
    have hpt : ∀ ω', |g n ω' - c| ≤ ε / 2 + C * S.indicator (fun _ ↦ (1 : ℝ)) ω' := by
      intro ω'
      by_cases hω' : ω' ∈ S
      · rw [Set.indicator_of_mem hω', mul_one]
        linarith [abs_sub (g n ω') c, hdom n ω', hc_le]
      · rw [Set.indicator_of_notMem hω', mul_zero, add_zero]
        have hlt : ‖g n ω' - c‖ < ε / 2 := lt_of_not_ge hω'
        rw [Real.norm_eq_abs] at hlt
        exact hlt.le
    have hint_le : ∫ ω', |g n ω' - c| ∂P' ≤ ε / 2 + C * P'.real S := by
      calc
        ∫ ω', |g n ω' - c| ∂P' ≤ ∫ ω', (ε / 2 + C * S.indicator (fun _ ↦ (1 : ℝ)) ω') ∂P' :=
          integral_mono hdiff_int ((integrable_const _).add (hind_int.const_mul C)) hpt
        _ = (∫ _ : Ω', ε / 2 ∂P') + C * ∫ ω', S.indicator (fun _ ↦ (1 : ℝ)) ω' ∂P' := by
          rw [integral_add (integrable_const _) (hind_int.const_mul C), integral_const_mul]
        _ = ε / 2 + C * P'.real S := by
          rw [integral_const, probReal_univ, one_smul, integral_indicator_const _ hS_meas,
            smul_eq_mul, mul_one]
    have hN_n := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    rw [Real.dist_eq] at hN_n
    linarith [le_abs_self (ε / 2 + C * P'.real S - ε / 2)]
  refine ⟨hc_le, hl1, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hl1) ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hg_int : Integrable (g n) P' :=
    Integrable.of_bound (hg_meas n).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω' ↦ by rw [Real.norm_eq_abs]; exact hdom n ω')
  have hle : |(∫ ω', g n ω' ∂P') - c| ≤ ∫ ω', |g n ω' - c| ∂P' := by
    have hsub : (∫ ω', g n ω' ∂P') - c = ∫ ω', (g n ω' - c) ∂P' := by
      rw [integral_sub hg_int (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [hsub]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω' ↦ g n ω' - c)
  have hNn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hNn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hle hNn

private lemma aesm_and_ae_abs_le_of_dominated {Ω' ζ : Type*} [MeasurableSpace Ω']
    [MeasurableSpace ζ] {P' : Measure Ω'} [IsProbabilityMeasure P'] {ν : Measure ζ}
    {fHat : ℕ → Ω' → ζ → ℝ} {f G : ζ → ℝ}
    (hfHat_meas : ∀ n, Measurable (Function.uncurry (fHat n)))
    (hfHat_tendsto : ∀ᵐ z ∂ν, TendstoInMeasure P' (fun n ω' ↦ fHat n ω' z) atTop (fun _ ↦ f z))
    (hdom : ∀ᵐ z ∂ν, ∀ n ω', |fHat n ω' z| ≤ G z) :
    AEStronglyMeasurable f ν ∧ (∀ᵐ z ∂ν, |f z| ≤ G z ∧
      Tendsto (fun n ↦ ∫ ω', |fHat n ω' z - f z| ∂P') atTop (𝓝 0)) := by
  have hpt : ∀ᵐ z ∂ν, |f z| ≤ G z ∧
      Tendsto (fun n ↦ ∫ ω', |fHat n ω' z - f z| ∂P') atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ ω', fHat n ω' z ∂P') atTop (𝓝 (f z)) := by
    filter_upwards [hfHat_tendsto, hdom] with z htz hdz
    exact tendsto_integral_abs_sub_of_tendstoInMeasure_bdd
      (fun n ↦ (hfHat_meas n).comp (measurable_id.prodMk measurable_const)) htz hdz
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ ((hfHat_meas n).stronglyMeasurable.integral_prod_left).aestronglyMeasurable)
    (hpt.mono fun _ hz ↦ hz.2.2), hpt.mono fun _ hz ↦ ⟨hz.1, hz.2.1⟩⟩

/-- Conditional dominated convergence in probability: if jointly measurable estimators
`fHat n : Ω' → ζ → ℝ` converge in `P'`-measure to `f z` for `ν`-a.e. `z` and are uniformly
dominated `ν`-a.e. by an integrable envelope `G`, then `ω' ↦ ∫ z, fHat n ω' z ∂ν` converges in
`P'`-measure to `∫ z, f z ∂ν`. -/
theorem tendstoInMeasure_integral_of_dominated {Ω' ζ : Type*}
    [MeasurableSpace Ω'] [MeasurableSpace ζ]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ν : Measure ζ} [IsFiniteMeasure ν]
    {fHat : ℕ → Ω' → ζ → ℝ} {f G : ζ → ℝ}
    (hfHat_meas : ∀ n, Measurable (Function.uncurry (fHat n)))
    (hfHat_tendsto : ∀ᵐ z ∂ν, TendstoInMeasure P' (fun n ω' ↦ fHat n ω' z) atTop (fun _ ↦ f z))
    (hG_int : Integrable G ν) (hdom : ∀ᵐ z ∂ν, ∀ n ω', |fHat n ω' z| ≤ G z) :
    TendstoInMeasure P' (fun n ω' ↦ ∫ z, fHat n ω' z ∂ν) atTop (fun _ ↦ ∫ z, f z ∂ν) := by
  obtain ⟨hf_aesm, hpt⟩ := aesm_and_ae_abs_le_of_dominated hfHat_meas hfHat_tendsto hdom
  have hf_int : Integrable f ν :=
    hG_int.mono' hf_aesm (hpt.mono fun z hz ↦ by rw [Real.norm_eq_abs]; exact hz.1)
  have h2G_prod : Integrable (fun p : Ω' × ζ ↦ 2 * G p.2) (P'.prod ν) := by
    simpa [one_mul] using (integrable_const (1 : ℝ)).mul_prod (hG_int.const_mul 2)
  have hD_prod_int : ∀ n,
      Integrable (fun p : Ω' × ζ ↦ |fHat n p.1 p.2 - f p.2|) (P'.prod ν) := fun n ↦ by
    refine h2G_prod.mono' (((hfHat_meas n).aestronglyMeasurable.sub hf_aesm.comp_snd).norm) ?_
    have hae_snd : ∀ᵐ p ∂(P'.prod ν), (∀ m ω', |fHat m ω' p.2| ≤ G p.2) ∧ |f p.2| ≤ G p.2 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (hdom.and (hpt.mono fun _ hz ↦ hz.1))
    filter_upwards [hae_snd] with p ⟨hp1, hp2⟩
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    linarith [abs_sub (fHat n p.1 p.2) (f p.2), hp1 n p.1, hp2]
  have hl1_tendsto :
      Tendsto (fun n ↦ ∫ ω', (∫ z, |fHat n ω' z - f z| ∂ν) ∂P') atTop (𝓝 0) := by
    have hswap : ∀ n, (∫ ω', (∫ z, |fHat n ω' z - f z| ∂ν) ∂P') =
        ∫ z, (∫ ω', |fHat n ω' z - f z| ∂P') ∂ν := fun n ↦ by
      rw [← integral_prod _ (hD_prod_int n), integral_prod_symm _ (hD_prod_int n)]
    simp_rw [hswap]
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun z ↦ 2 * G z)
        (fun n ↦ (hD_prod_int n).integral_prod_right.aestronglyMeasurable)
        (hG_int.const_mul 2)
        (fun n ↦ by
          filter_upwards [hdom, hpt] with z hdz hptz
          have hsl : Measurable (fun ω' ↦ |fHat n ω' z - f z|) :=
            continuous_abs.measurable.comp
              (((hfHat_meas n).comp (measurable_id.prodMk measurable_const)).sub measurable_const)
          have hsl_int : Integrable (fun ω' ↦ |fHat n ω' z - f z|) P' :=
            Integrable.of_bound hsl.aestronglyMeasurable (2 * G z)
              (Filter.Eventually.of_forall fun ω' ↦ by
                rw [Real.norm_of_nonneg (abs_nonneg _)]
                linarith [abs_sub (fHat n ω' z) (f z), hdz n ω', hptz.1])
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
          calc
            ∫ ω', |fHat n ω' z - f z| ∂P' ≤ ∫ _ : Ω', (2 * G z) ∂P' :=
              integral_mono hsl_int (integrable_const _) fun ω' ↦ by
                linarith [abs_sub (fHat n ω' z) (f z), hdz n ω', hptz.1]
            _ = 2 * G z := by rw [integral_const, probReal_univ, one_smul])
        (hpt.mono fun _ hz ↦ hz.2)
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hscale : Tendsto (fun n ↦ ε⁻¹ * ∫ ω', (∫ z, |fHat n ω' z - f z| ∂ν) ∂P') atTop (𝓝 0) := by
    simpa using hl1_tendsto.const_mul ε⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscale
    (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
  let Hn : Ω' → ℝ := fun ω' ↦ ∫ z, |fHat n ω' z - f z| ∂ν
  have hHn_int : Integrable Hn P' := (hD_prod_int n).integral_prod_left
  have hHn_nonneg : ∀ ω', 0 ≤ Hn ω' := fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hpt_bound : ∀ ω', ‖(∫ z, fHat n ω' z ∂ν) - ∫ z, f z ∂ν‖ ≤ Hn ω' := fun ω' ↦ by
    have hfHat_ω_int : Integrable (fun z ↦ fHat n ω' z) ν :=
      hG_int.mono'
        (((hfHat_meas n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (hdom.mono fun z hz ↦ by rw [Real.norm_eq_abs]; exact hz n ω')
    rw [← integral_sub hfHat_ω_int hf_int]
    simpa only [Hn, Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun z ↦ fHat n ω' z - f z)
  let S : Set Ω' := {ω' | ε ≤ ‖(∫ z, fHat n ω' z ∂ν) - ∫ z, f z ∂ν‖}
  let T : Set Ω' := {ω' | ε ≤ Hn ω'}
  have hT_le : ε * P'.real T ≤ ∫ ω', Hn ω' ∂P' := by
    have hmul := mul_meas_ge_le_lintegral₀
      (hHn_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal) (ENNReal.ofReal ε)
    rw [← ofReal_integral_eq_lintegral_ofReal hHn_int (Filter.Eventually.of_forall hHn_nonneg)]
      at hmul
    have hset : {x | ENNReal.ofReal ε ≤ ENNReal.ofReal (Hn x)} = T := by
      ext ω'; simp [T, ENNReal.ofReal_le_ofReal_iff (hHn_nonneg ω')]
    rw [hset] at hmul
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul
    rwa [ENNReal.toReal_ofReal (integral_nonneg hHn_nonneg), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hε.le, ← measureReal_def] at hreal
  calc
    P'.real S ≤ P'.real T := measureReal_mono fun ω' hω' ↦ le_trans hω' (hpt_bound ω')
    _ = ε⁻¹ * (ε * P'.real T) := by rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    _ ≤ ε⁻¹ * ∫ ω', Hn ω' ∂P' := mul_le_mul_of_nonneg_left hT_le (inv_nonneg.mpr hε.le)

/-- Plug-in consistency of the conditional explained covariance estimator
$\widehat A_n(\omega') = \mathrm{Cov}_\nu(\widehat\mu_{0,n}(\omega', \cdot),
\widehat\mu_{1,n}(\omega', \cdot))$ under pointwise-in-`z` convergence in `P'`-measure and a
square-integrable dominating envelope `Mμ`. -/
theorem tendstoInMeasure_cov_of_dominated {Ω' ζ : Type*}
    [MeasurableSpace Ω'] [MeasurableSpace ζ]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ν : Measure ζ} [IsProbabilityMeasure ν]
    {μHat₀ μHat₁ : ℕ → Ω' → ζ → ℝ} {μ₀ μ₁ Mμ : ζ → ℝ}
    (hμHat₀_meas : ∀ n, Measurable (Function.uncurry (μHat₀ n)))
    (hμHat₁_meas : ∀ n, Measurable (Function.uncurry (μHat₁ n)))
    (hμHat₀_tendsto : ∀ᵐ z ∂ν, TendstoInMeasure P' (fun n ω' ↦ μHat₀ n ω' z) atTop (fun _ ↦ μ₀ z))
    (hμHat₁_tendsto : ∀ᵐ z ∂ν, TendstoInMeasure P' (fun n ω' ↦ μHat₁ n ω' z) atTop (fun _ ↦ μ₁ z))
    (hMμ_lp : MemLp Mμ 2 ν)
    (hdom₀ : ∀ᵐ z ∂ν, ∀ n ω', |μHat₀ n ω' z| ≤ Mμ z)
    (hdom₁ : ∀ᵐ z ∂ν, ∀ n ω', |μHat₁ n ω' z| ≤ Mμ z) :
    TendstoInMeasure P' (fun n ω' ↦ cov[μHat₀ n ω', μHat₁ n ω'; ν]) atTop
      (fun _ ↦ cov[μ₀, μ₁; ν]) := by
  have hm₀ := tendstoInMeasure_integral_of_dominated hμHat₀_meas hμHat₀_tendsto
    (hMμ_lp.integrable one_le_two) hdom₀
  have hm₁ := tendstoInMeasure_integral_of_dominated hμHat₁_meas hμHat₁_tendsto
    (hMμ_lp.integrable one_le_two) hdom₁
  have hprod_tendsto : ∀ᵐ z ∂ν,
      TendstoInMeasure P' (fun n ω' ↦ μHat₀ n ω' z * μHat₁ n ω' z) atTop
        (fun _ ↦ μ₀ z * μ₁ z) := by
    filter_upwards [hμHat₀_tendsto, hμHat₁_tendsto] with z hz₀ hz₁
    exact tendstoInMeasure_const_mul hz₀ hz₁
  have hprod_dom : ∀ᵐ z ∂ν, ∀ n ω', |μHat₀ n ω' z * μHat₁ n ω' z| ≤ Mμ z ^ 2 := by
    filter_upwards [hdom₀, hdom₁] with z hz₀ hz₁ n ω'
    rw [abs_mul, sq]
    exact mul_le_mul (hz₀ n ω') (hz₁ n ω') (abs_nonneg _) ((abs_nonneg _).trans (hz₀ n ω'))
  have hm₀₁ := tendstoInMeasure_integral_of_dominated
    (fun n ↦ (hμHat₀_meas n).mul (hμHat₁_meas n)) hprod_tendsto hMμ_lp.integrable_sq hprod_dom
  have hcomb := tendstoInMeasure_const_sub hm₀₁ (tendstoInMeasure_const_mul hm₀ hm₁)
  obtain ⟨haesm₀, hbd₀⟩ := aesm_and_ae_abs_le_of_dominated hμHat₀_meas hμHat₀_tendsto hdom₀
  obtain ⟨haesm₁, hbd₁⟩ := aesm_and_ae_abs_le_of_dominated hμHat₁_meas hμHat₁_tendsto hdom₁
  have hμ₀_lp : MemLp μ₀ 2 ν :=
    hMμ_lp.mono' haesm₀ (hbd₀.mono fun _ hz ↦ by rw [Real.norm_eq_abs]; exact hz.1)
  have hμ₁_lp : MemLp μ₁ 2 ν :=
    hMμ_lp.mono' haesm₁ (hbd₁.mono fun _ hz ↦ by rw [Real.norm_eq_abs]; exact hz.1)
  refine hcomb.congr (fun n ↦ Filter.Eventually.of_forall fun ω' ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ (covariance_eq_sub hμ₀_lp hμ₁_lp).symm)
  have h₀ : MemLp (μHat₀ n ω') 2 ν := hMμ_lp.mono'
    (((hμHat₀_meas n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (hdom₀.mono fun z hz ↦ by rw [Real.norm_eq_abs]; exact hz n ω')
  have h₁ : MemLp (μHat₁ n ω') 2 ν := hMμ_lp.mono'
    (((hμHat₁_meas n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (hdom₁.mono fun z hz ↦ by rw [Real.norm_eq_abs]; exact hz n ω')
  exact (covariance_eq_sub h₀ h₁).symm

/-- Plug-in consistency of the residual Cauchy--Schwarz envelope estimator
$\widehat B_{L,n}(\omega') = \int \sqrt{\widehat\sigma_{0,Z,n}(\omega', z)\,
\widehat\sigma_{1,Z,n}(\omega', z)}\,d\nu(z)$ under pointwise-in-`z` convergence in `P'`-measure
and an integrable dominating envelope `Mσ`. -/
theorem tendstoInMeasure_sqrt_mul_integral_of_dominated {Ω' ζ : Type*}
    [MeasurableSpace Ω'] [MeasurableSpace ζ]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ν : Measure ζ} [IsFiniteMeasure ν]
    {σHat₀Z σHat₁Z : ℕ → Ω' → ζ → ℝ} {σ₀Z σ₁Z Mσ : ζ → ℝ}
    (hσHat₀_meas : ∀ n, Measurable (Function.uncurry (σHat₀Z n)))
    (hσHat₁_meas : ∀ n, Measurable (Function.uncurry (σHat₁Z n)))
    (hσHat₀_tendsto : ∀ᵐ z ∂ν,
      TendstoInMeasure P' (fun n ω' ↦ σHat₀Z n ω' z) atTop (fun _ ↦ σ₀Z z))
    (hσHat₁_tendsto : ∀ᵐ z ∂ν,
      TendstoInMeasure P' (fun n ω' ↦ σHat₁Z n ω' z) atTop (fun _ ↦ σ₁Z z))
    (hMσ_int : Integrable Mσ ν)
    (hdom₀ : ∀ᵐ z ∂ν, ∀ n ω', |σHat₀Z n ω' z| ≤ Mσ z)
    (hdom₁ : ∀ᵐ z ∂ν, ∀ n ω', |σHat₁Z n ω' z| ≤ Mσ z) :
    TendstoInMeasure P' (fun n ω' ↦ ∫ z, √(σHat₀Z n ω' z * σHat₁Z n ω' z) ∂ν) atTop
      (fun _ ↦ ∫ z, √(σ₀Z z * σ₁Z z) ∂ν) := by
  refine tendstoInMeasure_integral_of_dominated
    (fun n ↦ ((hσHat₀_meas n).mul (hσHat₁_meas n)).sqrt) ?_ hMσ_int ?_
  · filter_upwards [hσHat₀_tendsto, hσHat₁_tendsto] with z hz₀ hz₁
    exact tendstoInMeasure_const_comp_continuousAt Real.sqrt Real.continuous_sqrt.continuousAt
      (tendstoInMeasure_const_mul hz₀ hz₁)
  · filter_upwards [hdom₀, hdom₁] with z hz₀ hz₁ n ω'
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hM_nonneg : 0 ≤ Mσ z := (abs_nonneg _).trans (hz₀ n ω')
    rw [← Real.sqrt_sq hM_nonneg]
    refine Real.sqrt_le_sqrt ?_
    calc
      σHat₀Z n ω' z * σHat₁Z n ω' z ≤ |σHat₀Z n ω' z * σHat₁Z n ω' z| := le_abs_self _
      _ = |σHat₀Z n ω' z| * |σHat₁Z n ω' z| := abs_mul _ _
      _ ≤ Mσ z * Mσ z := mul_le_mul (hz₀ n ω') (hz₁ n ω') (abs_nonneg _) hM_nonneg
      _ = Mσ z ^ 2 := (sq _).symm

/-- Slutsky continuous-mapping consistency for `rhoLowerUnrestricted` when `0 < σ₀ * σ₁`. -/
theorem tendstoInMeasure_rhoLowerUnrestricted {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {AHat BLHat σHat₀ σHat₁ : ℕ → Ω' → ℝ} {A B_L σ₀ σ₁ : ℝ}
    (hA : TendstoInMeasure P' AHat atTop (fun _ ↦ A))
    (hBL : TendstoInMeasure P' BLHat atTop (fun _ ↦ B_L))
    (hσ₀ : TendstoInMeasure P' σHat₀ atTop (fun _ ↦ σ₀))
    (hσ₁ : TendstoInMeasure P' σHat₁ atTop (fun _ ↦ σ₁)) (hσ_pos : 0 < σ₀ * σ₁) :
    TendstoInMeasure P'
      (fun n ω' ↦ rhoLowerUnrestricted (AHat n ω') (BLHat n ω') (σHat₀ n ω') (σHat₁ n ω'))
      atTop (fun _ ↦ rhoLowerUnrestricted A B_L σ₀ σ₁) := by
  have hden := tendstoInMeasure_const_comp_continuousAt Real.sqrt
    Real.continuous_sqrt.continuousAt (tendstoInMeasure_const_mul hσ₀ hσ₁)
  have hquot := tendstoInMeasure_const_div (tendstoInMeasure_const_sub hA hBL) hden
    (Real.sqrt_pos.mpr hσ_pos).ne'
  have hmax := tendstoInMeasure_const_comp_continuousAt (fun t : ℝ ↦ max (-1) t)
    (continuous_const.max continuous_id').continuousAt hquot
  simpa only [rhoLowerUnrestricted_eq] using hmax

/-- Slutsky continuous-mapping consistency for `rhoLowerPosCov` when `0 < σ₀ * σ₁`. -/
theorem tendstoInMeasure_rhoLowerPosCov {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {AHat σHat₀ σHat₁ : ℕ → Ω' → ℝ} {A σ₀ σ₁ : ℝ}
    (hA : TendstoInMeasure P' AHat atTop (fun _ ↦ A))
    (hσ₀ : TendstoInMeasure P' σHat₀ atTop (fun _ ↦ σ₀))
    (hσ₁ : TendstoInMeasure P' σHat₁ atTop (fun _ ↦ σ₁)) (hσ_pos : 0 < σ₀ * σ₁) :
    TendstoInMeasure P' (fun n ω' ↦ rhoLowerPosCov (AHat n ω') (σHat₀ n ω') (σHat₁ n ω'))
      atTop (fun _ ↦ rhoLowerPosCov A σ₀ σ₁) := by
  have hden := tendstoInMeasure_const_comp_continuousAt Real.sqrt
    Real.continuous_sqrt.continuousAt (tendstoInMeasure_const_mul hσ₀ hσ₁)
  have hquot := tendstoInMeasure_const_div hA hden (Real.sqrt_pos.mpr hσ_pos).ne'
  simpa only [rhoLowerPosCov_eq] using hquot

/-- If an estimator sequence `rhoHat` converges in `P'`-measure to a deterministic lower bound
`rhoL ≤ ρ`, then for every `ε > 0`, the probability `P'.real {ω' | rhoHat n ω' - ε ≤ ρ}` converges
to `1`. -/
theorem tendsto_measureReal_sub_le_of_tendstoInMeasure {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {rhoHat : ℕ → Ω' → ℝ} {rhoL ρ : ℝ}
    (htendsto : TendstoInMeasure P' rhoHat atTop (fun _ ↦ rhoL)) (hle : rhoL ≤ ρ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P'.real {ω' | rhoHat n ω' - ε ≤ ρ}) atTop (𝓝 1) := by
  have herr := (tendstoInMeasure_iff_measureReal_norm.mp htendsto) ε hε
  have hlow : Tendsto (fun n ↦ 1 - P'.real {ω' | ε ≤ ‖rhoHat n ω' - rhoL‖}) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n ↦ ?_) (fun _ ↦ measureReal_le_one)
  let S : Set Ω' := {ω' | rhoHat n ω' - ε ≤ ρ}
  let E : Set Ω' := {ω' | ε ≤ ‖rhoHat n ω' - rhoL‖}
  have huniv : (Set.univ : Set Ω') ⊆ S ∪ E := fun ω' _ ↦ by
    by_cases hE : ε ≤ ‖rhoHat n ω' - rhoL‖
    · exact Or.inr hE
    · refine Or.inl ?_
      change rhoHat n ω' - ε ≤ ρ
      have hlt : |rhoHat n ω' - rhoL| < ε := by
        simpa only [Real.norm_eq_abs] using lt_of_not_ge hE
      linarith [(abs_lt.mp hlt).2]
  have hmeas_le : (1 : ℝ≥0∞) ≤ P' S + P' E :=
    measure_univ.symm.trans_le ((measure_mono huniv).trans (measure_union_le S E))
  have hreal_le := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top P' S, measure_ne_top P' E⟩) hmeas_le
  rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top P' S) (measure_ne_top P' E),
    ← measureReal_def, ← measureReal_def] at hreal_le
  linarith

/-- Full plug-in consistency of the unrestricted lower-bound estimator on an auxiliary sample
space `(Ω', P')` and conditional law `ν`: under pointwise-in-`z` consistency and uniform
domination of the nuisance regressions and conditional variances, the plug-in estimator converges
in `P'`-measure to `rhoLowerUnrestricted`. -/
theorem rhoLowerUnrestricted_consistency {Ω' ζ : Type*}
    [MeasurableSpace Ω'] [MeasurableSpace ζ]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ν : Measure ζ} [IsProbabilityMeasure ν]
    {μHat₀ μHat₁ σHat₀Z σHat₁Z : ℕ → Ω' → ζ → ℝ} {σHat₀ σHat₁ : ℕ → Ω' → ℝ}
    {μ₀ μ₁ σ₀Z σ₁Z Mμ Mσ : ζ → ℝ} {σ₀ σ₁ : ℝ} (hσ_pos : 0 < σ₀ * σ₁)
    (hμHat₀_meas : ∀ n, Measurable (Function.uncurry (μHat₀ n)))
    (hμHat₁_meas : ∀ n, Measurable (Function.uncurry (μHat₁ n)))
    (hσHat₀Z_meas : ∀ n, Measurable (Function.uncurry (σHat₀Z n)))
    (hσHat₁Z_meas : ∀ n, Measurable (Function.uncurry (σHat₁Z n)))
    (hμHat₀_tendsto : ∀ᵐ z ∂ν, TendstoInMeasure P' (fun n ω' ↦ μHat₀ n ω' z) atTop (fun _ ↦ μ₀ z))
    (hμHat₁_tendsto : ∀ᵐ z ∂ν, TendstoInMeasure P' (fun n ω' ↦ μHat₁ n ω' z) atTop (fun _ ↦ μ₁ z))
    (hσHat₀Z_tendsto : ∀ᵐ z ∂ν,
      TendstoInMeasure P' (fun n ω' ↦ σHat₀Z n ω' z) atTop (fun _ ↦ σ₀Z z))
    (hσHat₁Z_tendsto : ∀ᵐ z ∂ν,
      TendstoInMeasure P' (fun n ω' ↦ σHat₁Z n ω' z) atTop (fun _ ↦ σ₁Z z))
    (hσHat₀_tendsto : TendstoInMeasure P' σHat₀ atTop (fun _ ↦ σ₀))
    (hσHat₁_tendsto : TendstoInMeasure P' σHat₁ atTop (fun _ ↦ σ₁))
    (hMμ_lp : MemLp Mμ 2 ν)
    (hdom_μ₀ : ∀ᵐ z ∂ν, ∀ n ω', |μHat₀ n ω' z| ≤ Mμ z)
    (hdom_μ₁ : ∀ᵐ z ∂ν, ∀ n ω', |μHat₁ n ω' z| ≤ Mμ z)
    (hMσ_int : Integrable Mσ ν)
    (hdom_σ₀ : ∀ᵐ z ∂ν, ∀ n ω', |σHat₀Z n ω' z| ≤ Mσ z)
    (hdom_σ₁ : ∀ᵐ z ∂ν, ∀ n ω', |σHat₁Z n ω' z| ≤ Mσ z) :
    TendstoInMeasure P'
      (fun n ω' ↦ rhoLowerUnrestricted (cov[μHat₀ n ω', μHat₁ n ω'; ν])
        (∫ z, √(σHat₀Z n ω' z * σHat₁Z n ω' z) ∂ν) (σHat₀ n ω') (σHat₁ n ω'))
      atTop (fun _ ↦ rhoLowerUnrestricted (cov[μ₀, μ₁; ν])
        (∫ z, √(σ₀Z z * σ₁Z z) ∂ν) σ₀ σ₁) :=
  tendstoInMeasure_rhoLowerUnrestricted
    (tendstoInMeasure_cov_of_dominated hμHat₀_meas hμHat₁_meas
      hμHat₀_tendsto hμHat₁_tendsto hMμ_lp hdom_μ₀ hdom_μ₁)
    (tendstoInMeasure_sqrt_mul_integral_of_dominated hσHat₀Z_meas hσHat₁Z_meas
      hσHat₀Z_tendsto hσHat₁Z_tendsto hMσ_int hdom_σ₀ hdom_σ₁)
    hσHat₀_tendsto hσHat₁_tendsto hσ_pos

/-- Full plug-in consistency of the tightened lower-bound estimator `rhoLowerPosCov` under
pointwise-in-`z` consistency and square-integrable domination of the nuisance regressions. -/
theorem rhoLowerPosCov_consistency {Ω' ζ : Type*}
    [MeasurableSpace Ω'] [MeasurableSpace ζ]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ν : Measure ζ} [IsProbabilityMeasure ν]
    {μHat₀ μHat₁ : ℕ → Ω' → ζ → ℝ} {σHat₀ σHat₁ : ℕ → Ω' → ℝ}
    {μ₀ μ₁ Mμ : ζ → ℝ} {σ₀ σ₁ : ℝ} (hσ_pos : 0 < σ₀ * σ₁)
    (hμHat₀_meas : ∀ n, Measurable (Function.uncurry (μHat₀ n)))
    (hμHat₁_meas : ∀ n, Measurable (Function.uncurry (μHat₁ n)))
    (hμHat₀_tendsto : ∀ᵐ z ∂ν, TendstoInMeasure P' (fun n ω' ↦ μHat₀ n ω' z) atTop (fun _ ↦ μ₀ z))
    (hμHat₁_tendsto : ∀ᵐ z ∂ν, TendstoInMeasure P' (fun n ω' ↦ μHat₁ n ω' z) atTop (fun _ ↦ μ₁ z))
    (hσHat₀_tendsto : TendstoInMeasure P' σHat₀ atTop (fun _ ↦ σ₀))
    (hσHat₁_tendsto : TendstoInMeasure P' σHat₁ atTop (fun _ ↦ σ₁))
    (hMμ_lp : MemLp Mμ 2 ν)
    (hdom_μ₀ : ∀ᵐ z ∂ν, ∀ n ω', |μHat₀ n ω' z| ≤ Mμ z)
    (hdom_μ₁ : ∀ᵐ z ∂ν, ∀ n ω', |μHat₁ n ω' z| ≤ Mμ z) :
    TendstoInMeasure P'
      (fun n ω' ↦ rhoLowerPosCov (cov[μHat₀ n ω', μHat₁ n ω'; ν]) (σHat₀ n ω') (σHat₁ n ω'))
      atTop (fun _ ↦ rhoLowerPosCov (cov[μ₀, μ₁; ν]) σ₀ σ₁) :=
  tendstoInMeasure_rhoLowerPosCov
    (tendstoInMeasure_cov_of_dominated hμHat₀_meas hμHat₁_meas
      hμHat₀_tendsto hμHat₁_tendsto hMμ_lp hdom_μ₀ hdom_μ₁)
    hσHat₀_tendsto hσHat₁_tendsto hσ_pos

/-- End-to-end asymptotic validity of the unrestricted plug-in lower-bound estimator wired
directly to `crossWorldCorr P X Y₀ Y₁ x` and `condDistrib Z X P x`: for `P.map X`-a.e. `x` with
`0 < margCondVar₀ * margCondVar₁` and consistent dominated nuisance estimators, the plug-in
estimator converges in `P'`-measure to $\tilde\rho_L(x)$ and satisfies
$\lim_{n \to \infty} P'(\widehat{\tilde\rho}_{L,n}(x) - \varepsilon \le \rho(x)) = 1$ for all
$\varepsilon > 0$. -/
theorem ae_tendsto_rhoLowerUnrestricted_crossWorldCorr {Ω Ω' α ζ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace ζ]
    [StandardBorelSpace ζ] [Nonempty ζ] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : Ω → α} {Z : Ω → ζ} {Y₀ Y₁ : Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hY₀_lp : MemLp Y₀ 2 P) (hY₁_lp : MemLp Y₁ 2 P) :
    ∀ᵐ x ∂P.map X,
      ∀ {μHat₀ μHat₁ σHat₀Z σHat₁Z : ℕ → Ω' → ζ → ℝ} {σHat₀ σHat₁ : ℕ → Ω' → ℝ} {Mμ Mσ : ζ → ℝ},
      0 < margCondVar₀ P X Y₀ Y₁ x * margCondVar₁ P X Y₀ Y₁ x →
      (∀ n, Measurable (Function.uncurry (μHat₀ n))) →
      (∀ n, Measurable (Function.uncurry (μHat₁ n))) →
      (∀ n, Measurable (Function.uncurry (σHat₀Z n))) →
      (∀ n, Measurable (Function.uncurry (σHat₁Z n))) →
      (∀ᵐ z ∂condDistrib Z X P x, TendstoInMeasure P' (fun n ω' ↦ μHat₀ n ω' z) atTop
        (fun _ ↦ auxCondMean₀ P X Z Y₀ Y₁ x z)) →
      (∀ᵐ z ∂condDistrib Z X P x, TendstoInMeasure P' (fun n ω' ↦ μHat₁ n ω' z) atTop
        (fun _ ↦ auxCondMean₁ P X Z Y₀ Y₁ x z)) →
      (∀ᵐ z ∂condDistrib Z X P x, TendstoInMeasure P' (fun n ω' ↦ σHat₀Z n ω' z) atTop
        (fun _ ↦ auxCondVar₀ P X Z Y₀ Y₁ x z)) →
      (∀ᵐ z ∂condDistrib Z X P x, TendstoInMeasure P' (fun n ω' ↦ σHat₁Z n ω' z) atTop
        (fun _ ↦ auxCondVar₁ P X Z Y₀ Y₁ x z)) →
      TendstoInMeasure P' σHat₀ atTop (fun _ ↦ margCondVar₀ P X Y₀ Y₁ x) →
      TendstoInMeasure P' σHat₁ atTop (fun _ ↦ margCondVar₁ P X Y₀ Y₁ x) →
      MemLp Mμ 2 (condDistrib Z X P x) →
      (∀ᵐ z ∂condDistrib Z X P x, ∀ n ω', |μHat₀ n ω' z| ≤ Mμ z) →
      (∀ᵐ z ∂condDistrib Z X P x, ∀ n ω', |μHat₁ n ω' z| ≤ Mμ z) →
      Integrable Mσ (condDistrib Z X P x) →
      (∀ᵐ z ∂condDistrib Z X P x, ∀ n ω', |σHat₀Z n ω' z| ≤ Mσ z) →
      (∀ᵐ z ∂condDistrib Z X P x, ∀ n ω', |σHat₁Z n ω' z| ≤ Mσ z) →
      TendstoInMeasure P'
        (fun n ω' ↦ rhoLowerUnrestricted (cov[μHat₀ n ω', μHat₁ n ω'; condDistrib Z X P x])
          (∫ z, √(σHat₀Z n ω' z * σHat₁Z n ω' z) ∂condDistrib Z X P x) (σHat₀ n ω') (σHat₁ n ω'))
        atTop (fun _ ↦ rhoLowerUnrestricted (explainedCondCov P X Z Y₀ Y₁ x)
          (residualCondCovBound P X Z Y₀ Y₁ x)
          (margCondVar₀ P X Y₀ Y₁ x) (margCondVar₁ P X Y₀ Y₁ x)) ∧
      ∀ ε > 0, Tendsto (fun n ↦ P'.real {ω' |
        rhoLowerUnrestricted (cov[μHat₀ n ω', μHat₁ n ω'; condDistrib Z X P x])
          (∫ z, √(σHat₀Z n ω' z * σHat₁Z n ω' z) ∂condDistrib Z X P x) (σHat₀ n ω') (σHat₁ n ω') -
          ε ≤ crossWorldCorr P X Y₀ Y₁ x}) atTop (𝓝 1) := by
  filter_upwards [rhoLowerUnrestricted_le_crossWorldCorr hX hZ hY₀ hY₁ hY₀_lp hY₁_lp] with x hbound
  intro μHat₀ μHat₁ σHat₀Z σHat₁Z σHat₀ σHat₁ Mμ Mσ hσ_pos
    hm₀ hm₁ hs₀ hs₁ htμ₀ htμ₁ htσ₀Z htσ₁Z htσ₀ htσ₁ hMμ hdμ₀ hdμ₁ hMσ hdσ₀ hdσ₁
  have hcons := rhoLowerUnrestricted_consistency hσ_pos hm₀ hm₁ hs₀ hs₁
    htμ₀ htμ₁ htσ₀Z htσ₁Z htσ₀ htσ₁ hMμ hdμ₀ hdμ₁ hMσ hdσ₀ hdσ₁
  rw [← explainedCondCov_apply, ← residualCondCovBound_apply] at hcons
  exact ⟨hcons, fun ε hε ↦ tendsto_measureReal_sub_le_of_tendstoInMeasure hcons hbound hε⟩

/-- End-to-end asymptotic validity of the tightened plug-in lower-bound estimator `rhoLowerPosCov`
under a.e. nonnegative conditional covariance $\mathrm{Cov}(Y(0), Y(1) \mid X, Z) \ge 0$. -/
theorem ae_tendsto_rhoLowerPosCov_crossWorldCorr {Ω Ω' α ζ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace ζ]
    [StandardBorelSpace ζ] [Nonempty ζ] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : Ω → α} {Z : Ω → ζ} {Y₀ Y₁ : Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hY₀_lp : MemLp Y₀ 2 P) (hY₁_lp : MemLp Y₁ 2 P)
    (hpos_cov : ∀ᵐ p ∂P.map (fun ω ↦ (X ω, Z ω)),
      0 ≤ cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ);
        condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) (fun ω ↦ (X ω, Z ω)) P p]) :
    ∀ᵐ x ∂P.map X,
      ∀ {μHat₀ μHat₁ : ℕ → Ω' → ζ → ℝ} {σHat₀ σHat₁ : ℕ → Ω' → ℝ} {Mμ : ζ → ℝ},
      0 < margCondVar₀ P X Y₀ Y₁ x * margCondVar₁ P X Y₀ Y₁ x →
      (∀ n, Measurable (Function.uncurry (μHat₀ n))) →
      (∀ n, Measurable (Function.uncurry (μHat₁ n))) →
      (∀ᵐ z ∂condDistrib Z X P x, TendstoInMeasure P' (fun n ω' ↦ μHat₀ n ω' z) atTop
        (fun _ ↦ auxCondMean₀ P X Z Y₀ Y₁ x z)) →
      (∀ᵐ z ∂condDistrib Z X P x, TendstoInMeasure P' (fun n ω' ↦ μHat₁ n ω' z) atTop
        (fun _ ↦ auxCondMean₁ P X Z Y₀ Y₁ x z)) →
      TendstoInMeasure P' σHat₀ atTop (fun _ ↦ margCondVar₀ P X Y₀ Y₁ x) →
      TendstoInMeasure P' σHat₁ atTop (fun _ ↦ margCondVar₁ P X Y₀ Y₁ x) →
      MemLp Mμ 2 (condDistrib Z X P x) →
      (∀ᵐ z ∂condDistrib Z X P x, ∀ n ω', |μHat₀ n ω' z| ≤ Mμ z) →
      (∀ᵐ z ∂condDistrib Z X P x, ∀ n ω', |μHat₁ n ω' z| ≤ Mμ z) →
      TendstoInMeasure P'
        (fun n ω' ↦ rhoLowerPosCov (cov[μHat₀ n ω', μHat₁ n ω'; condDistrib Z X P x])
          (σHat₀ n ω') (σHat₁ n ω'))
        atTop (fun _ ↦ rhoLowerPosCov (explainedCondCov P X Z Y₀ Y₁ x)
          (margCondVar₀ P X Y₀ Y₁ x) (margCondVar₁ P X Y₀ Y₁ x)) ∧
      ∀ ε > 0, Tendsto (fun n ↦ P'.real {ω' |
        rhoLowerPosCov (cov[μHat₀ n ω', μHat₁ n ω'; condDistrib Z X P x])
          (σHat₀ n ω') (σHat₁ n ω') - ε ≤ crossWorldCorr P X Y₀ Y₁ x}) atTop (𝓝 1) := by
  filter_upwards [rhoLowerPosCov_le_crossWorldCorr hX hZ hY₀ hY₁ hY₀_lp hY₁_lp hpos_cov]
    with x ⟨_, hbound⟩
  intro μHat₀ μHat₁ σHat₀ σHat₁ Mμ hσ_pos hm₀ hm₁ htμ₀ htμ₁ htσ₀ htσ₁ hMμ hdμ₀ hdμ₁
  have hcons := rhoLowerPosCov_consistency hσ_pos hm₀ hm₁ htμ₀ htμ₁ htσ₀ htσ₁ hMμ hdμ₀ hdμ₁
  rw [← explainedCondCov_apply] at hcons
  exact ⟨hcons, fun ε hε ↦ tendsto_measureReal_sub_le_of_tendstoInMeasure hcons hbound hε⟩

/-- Non-vacuity witness instantiating `rhoLowerUnrestricted_consistency` on `fairBoolMeasure` with
sample-dependent estimators `μHat n ω' z = rademacherBool z + rademacherBool ω' / (n + 1)` and
strictly positive limiting variances `0 < σ₀ * σ₁`. -/
theorem exists_nontrivial_consistency_witness :
    ∃ (P' ν : Measure Bool) (_ : IsProbabilityMeasure P') (_ : IsProbabilityMeasure ν)
      (μHat : ℕ → Bool → Bool → ℝ) (σHatZ : ℕ → Bool → Bool → ℝ) (σHat : ℕ → Bool → ℝ),
      0 < Var[rademacherBool; ν] ∧
      TendstoInMeasure P'
        (fun n ω' ↦ rhoLowerUnrestricted (cov[μHat n ω', μHat n ω'; ν])
          (∫ z, √(σHatZ n ω' z * σHatZ n ω' z) ∂ν) (σHat n ω') (σHat n ω'))
        atTop (fun _ ↦ rhoLowerUnrestricted (cov[rademacherBool, rademacherBool; ν]) 0 1 1) := by
  let μHat : ℕ → Bool → Bool → ℝ :=
    fun n ω' z ↦ rademacherBool z + rademacherBool ω' / ((n : ℝ) + 1)
  refine ⟨fairBoolMeasure, fairBoolMeasure, inferInstance, inferInstance,
    μHat, fun _ _ _ ↦ 0, fun _ _ ↦ 1, by rw [variance_rademacherBool]; norm_num, ?_⟩
  have habs : ∀ b : Bool, |rademacherBool b| = 1 := fun b ↦ by cases b <;> simp
  have hμ_tendsto : ∀ᵐ z ∂fairBoolMeasure,
      TendstoInMeasure fairBoolMeasure (fun n ω' ↦ μHat n ω' z) atTop
        (fun _ ↦ rademacherBool z) := Filter.Eventually.of_forall fun z ↦
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ (measurable_of_finite _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω' ↦ by
        have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
          tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
        simpa [μHat] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden))
  have hμ_dom : ∀ᵐ z ∂fairBoolMeasure, ∀ n ω', |μHat n ω' z| ≤ (2 : ℝ) :=
    Filter.Eventually.of_forall fun z n ω' ↦ by
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
      have hdiv : |rademacherBool ω' / ((n : ℝ) + 1)| ≤ 1 := by
        rw [abs_div, habs, abs_of_pos (lt_of_lt_of_le zero_lt_one hn)]
        exact div_le_one_of_le₀ hn (lt_of_lt_of_le zero_lt_one hn).le
      linarith [abs_add_le (rademacherBool z) (rademacherBool ω' / ((n : ℝ) + 1)), habs z]
  have h0_tendsto : ∀ᵐ _z ∂fairBoolMeasure,
      TendstoInMeasure fairBoolMeasure (fun (_ : ℕ) (_ : Bool) ↦ (0 : ℝ)) atTop (fun _ ↦ 0) :=
    Filter.Eventually.of_forall fun _ ↦ tendstoInMeasure_of_tendsto_ae
      (fun _ ↦ aestronglyMeasurable_const) (Filter.Eventually.of_forall fun _ ↦ tendsto_const_nhds)
  have h1_tendsto :
      TendstoInMeasure fairBoolMeasure (fun (_ : ℕ) (_ : Bool) ↦ (1 : ℝ)) atTop (fun _ ↦ 1) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun _ ↦ tendsto_const_nhds)
  simpa using rhoLowerUnrestricted_consistency (σ₀ := 1) (σ₁ := 1) (Mμ := fun _ ↦ 2)
    (Mσ := fun _ ↦ 0) (by norm_num) (fun _ ↦ measurable_of_finite _)
    (fun _ ↦ measurable_of_finite _) (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    hμ_tendsto hμ_tendsto h0_tendsto h0_tendsto h1_tendsto h1_tendsto (memLp_const 2)
    hμ_dom hμ_dom (integrable_const 0) (Filter.Eventually.of_forall fun _ _ _ ↦ by norm_num)
    (Filter.Eventually.of_forall fun _ _ _ ↦ by norm_num)

end Consistency

end Papers.arxiv_2507_12581
