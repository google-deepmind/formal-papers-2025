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

public import Papers.arxiv_2507_12581.BestCaseRhoOne
public import Papers.arxiv_2507_12581.WorstCaseTightness

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Summary Theorem (`theorem_summary`) and $CW^{+CI}(\rho)$ Validity (`theorem_CI`)

Formalization of:
* Theorem 4+5 (`theorem_summary`, `sections/4.tex:40-52`): unified shortest-width
  ($\rho = 1$) and largest-width ($\rho = -1$) marginal coverage synthesis and tightness witness.
* Theorem 3 (`theorem_CI`, `sections/4.tex:81-103`, `sections/Theorem_CI.tex:1-104`): conditional
  and marginal validity of $CW^{+CI}(\tilde\rho)$ prediction intervals at $\rho = 1$ in both the
  equal-variance branch ($\beta$-level confidence guarantee) and the repaired unequal-variance
  branch (with symmetric centered conditional distribution around its mean), together with an
  explicit shifted-exponential counterexample showing symmetry is essential.

## Main declarations

* `Papers.arxiv_2507_12581.theorem_summary`,
  `Papers.arxiv_2507_12581.theorem_summary_tightness`: synthesis of the $\rho = 1$ and $\rho = -1$
  coverage regimes and tightness (`sections/4.tex:40-52`).
* `Papers.arxiv_2507_12581.theorem_CI_equal_var`,
  `Papers.arxiv_2507_12581.theorem_CI_unequal_var`,
  `Papers.arxiv_2507_12581.theorem_CI_marginal`: conditional and marginal validity of
  $CW^{+CI}(\tilde\rho)$ at $\rho = 1$ (`sections/4.tex:81-103`, `sections/Theorem_CI.tex`).
* `Papers.arxiv_2507_12581.theorem_CI_asymmetric_counterexample`: shifted-exponential
  counterexample showing that symmetry around the conditional mean is necessary in the unequal-
  variance branch of Theorem 3 (`theorem_CI`).

## Source correspondence

* Theorem 4+5 / `theorem_summary` (`sections/4.tex:40-52`): `theorem_summary`,
  `theorem_summary_tightness`.
* Theorem 3 / `theorem_CI` (`sections/4.tex:81-103`, `sections/Theorem_CI.tex:1-104`):
  `theorem_CI_equal_var`, `theorem_CI_unequal_var`, `theorem_CI_marginal`,
  `theorem_CI_asymmetric_counterexample`.

## Formalization notes

* In Theorem 3 (`sections/4.tex:90-98`, `sections/Theorem_CI.tex:72-91`), the unequal-variance
  branch implicitly assumes symmetry of the centered conditional outcome around its mean together
  with uniqueness of the `(1 - α)`-quantile (level-set injectivity of the CDF at `1 - α`), and
  writes `-2 * max` in place of `-2 * min`; `theorem_CI_unequal_var` states the repaired theorem
  and `theorem_CI_asymmetric_counterexample` exhibits the failure without symmetry.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2507_12581

/-! ### 1. Unified Summary of Extreme Cross-World Regimes (`sections/4.tex:40-52`) -/

section TheoremSummary

/-- **Theorem 4+5 (`theorem_summary`, `sections/4.tex:40-50`)**: given marginally valid
`9 / 10` arm bounds `μHat₀ - l₀ ≤ Y₀` and `Y₁ ≤ μHat₁ + u₁` (with `l₀, u₁ ≥ 0`), the
$CW(\tilde\rho)$ upper prediction interval achieves `9 / 10` marginal coverage under either:
1. **Shortest-width scenario** (`ρ = 1`): `SmallBiasAt` holds a.e. alongside one of the four
   compatibility regimes (`b_x ≤ 1`, `1 ≤ b_x`, conditional coverage `≥ 9 / 10`, or `φ₀ = φ₁`);
2. **Largest-width scenario** (`ρ = -1`, `ρTilde ≤ -1`): at least one of conditional coverage
   `≥ 9 / 10`, equal conditional coverage `φ₀ = φ₁`, `95 / 100` marginal arm coverage, or convex
   `(-Y₀)` conditional quantile tails with constant SD ratio `b > 0` and floor `δ > 0` holds. -/
theorem theorem_summary {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ : α → ℝ} {ρTilde : ℝ}
    (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hμHat₀ : Measurable μHat₀) (hμHat₁ : Measurable μHat₁)
    (hl₀_m : Measurable l₀) (hu₁_m : Measurable u₁)
    (hl₀_nn : ∀ x, 0 ≤ l₀ x) (hu₁_nn : ∀ x, 0 ≤ u₁ x)
    (hY₀_lp : MemLp Y₀ 2 P) (hY₁_lp : MemLp Y₁ 2 P)
    (hmarg₀ : 9 / 10 ≤ P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω})
    (hmarg₁ : 9 / 10 ≤ P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)})
    (hregime :
      ((∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = 1) ∧
        (∀ᵐ x ∂P.map X, SmallBiasAt ρTilde (condSdRatio P X Y₀ Y₁ x)
          (∫ p, p.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
          (∫ p, p.2 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
          (μHat₀ x) (μHat₁ x) (l₀ x) (u₁ x)) ∧
        ((∀ᵐ x ∂P.map X, condSdRatio P X Y₀ Y₁ x ≤ 1) ∨
         (∀ᵐ x ∂P.map X, 1 ≤ condSdRatio P X Y₀ Y₁ x) ∨
         (∀ᵐ x ∂P.map X,
           9 / 10 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ x - l₀ x ≤ p.1} ∧
           9 / 10 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x}) ∨
         (∀ᵐ x ∂P.map X,
           (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ x - l₀ x ≤ p.1} =
             (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x}))) ∨
      ((∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = -1) ∧ ρTilde ≤ -1 ∧
        ((∀ᵐ x ∂P.map X, 9 / 10 ≤ (condDistrib Y₀ X P x).real {y | μHat₀ x - l₀ x ≤ y}) ∧
          (∀ᵐ x ∂P.map X, 9 / 10 ≤ (condDistrib Y₁ X P x).real {y | y ≤ μHat₁ x + u₁ x}) ∨
         (∀ᵐ x ∂P.map X, (condDistrib Y₀ X P x).real {y | μHat₀ x - l₀ x ≤ y} =
           (condDistrib Y₁ X P x).real {y | y ≤ μHat₁ x + u₁ x}) ∨
         (95 / 100 ≤ P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω} ∧
           95 / 100 ≤ P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)}) ∨
         (∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧
           (∀ᵐ x ∂P.map X,
             √Var[(id : ℝ → ℝ); condDistrib Y₁ X P x] /
               √Var[(id : ℝ → ℝ); condDistrib Y₀ X P x] = b) ∧
           (∀ᵐ x ∂P.map X, δ ≤ (condDistrib Y₀ X P x).real {y | μHat₀ x - l₀ x ≤ y}) ∧
           (∀ᵐ x ∂P.map X, δ ≤ (condDistrib Y₁ X P x).real {y | y ≤ μHat₁ x + u₁ x}) ∧
           (∀ᵐ x ∂P.map X,
             ConvexOn ℝ (Set.Ico δ 1) (condDistrib (-Y₀) X P x).quantile))))) :
    9 / 10 ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper ρTilde (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} := by
  rcases hregime with ⟨hcorr, hbias, hcompat⟩ | ⟨hcorr, hρT, hworst⟩
  · exact rho_1_theorem hX hY₀ hY₁ hμHat₀ hμHat₁ hl₀_m hu₁_m hY₀_lp hY₁_lp hcorr hmarg₀ hmarg₁
      hbias hcompat
  · have hmono :
        P.real {ω | Y₁ ω - Y₀ ω ≤
          cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} ≤
        P.real {ω | Y₁ ω - Y₀ ω ≤
          cwUpper ρTilde (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} :=
      measureReal_mono fun ω hω ↦ by
        change Y₁ ω - Y₀ ω ≤ _ at hω ⊢; rw [cwUpper_eq] at hω ⊢
        linarith [corrAdjEuclidDist_antitone hρT (hl₀_nn (X ω)) (hu₁_nn (X ω))]
    refine le_trans ?_ hmono
    rcases hworst with ⟨hc0, hc1⟩ | hsim | ⟨hn0, hn1⟩ | ⟨b, δ, hb, hδ, hsd, hδ0, hδ1, hconv⟩
    · exact theorem_sum_cond_coverage hX.aemeasurable hY₀.aemeasurable hY₁.aemeasurable hμHat₀
        hμHat₁ hl₀_m hu₁_m hl₀_nn hu₁_nn hcorr hc0 hc1
    · exact theorem_sum_similarity hX.aemeasurable hY₀.aemeasurable hY₁.aemeasurable hμHat₀ hμHat₁
        hl₀_m hu₁_m hl₀_nn hu₁_nn hcorr hmarg₀ hmarg₁ hsim
    · exact theorem_sum_naive hX.aemeasurable hY₀.aemeasurable hl₀_m hμHat₀ hl₀_nn hu₁_nn hn0 hn1
    · exact theorem_sum_convex_quantile hX.aemeasurable hY₀.aemeasurable hY₁.aemeasurable hμHat₀
        hμHat₁ hl₀_m hu₁_m hl₀_nn hu₁_nn hb hδ hcorr hsd hmarg₀ hmarg₁ hδ0 hδ1 hconv

/-- **Theorem 4+5 tightness clause (`theorem_summary`, `sections/4.tex:50`)**:
simultaneous satisfaction of conditional coverage, similarity, naive `95 / 100` calibration, and
quantile convexity achieves `≥ 9 / 10` marginal coverage at `CW(-1)` while admitting zero coverage
under any uniform slack `ε > 0` (and hence strictly `< 9 / 10`). -/
theorem theorem_summary_tightness :
    ∃ (P : Measure (Unit × ℝ)) (_ : IsProbabilityMeasure P)
      (X : Unit × ℝ → Unit) (Y₀ Y₁ : Unit × ℝ → ℝ) (μHat₀ μHat₁ l₀ u₁ : Unit → ℝ),
      Measurable X ∧ Measurable Y₀ ∧ Measurable Y₁ ∧ (∀ x, 0 ≤ l₀ x ∧ 0 ≤ u₁ x) ∧
      (∀ x, crossWorldCorr P X Y₀ Y₁ x = -1) ∧
      (∀ x, √Var[(id : ℝ → ℝ); condDistrib Y₁ X P x] /
        √Var[(id : ℝ → ℝ); condDistrib Y₀ X P x] = 1) ∧
      (∀ x, (condDistrib Y₀ X P x).real {y | μHat₀ x - l₀ x ≤ y} = 95 / 100 ∧
        (condDistrib Y₁ X P x).real {y | y ≤ μHat₁ x + u₁ x} = 95 / 100) ∧
      P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω} = 95 / 100 ∧
      P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)} = 95 / 100 ∧
      (∀ x, ConvexOn ℝ (Set.Ico (95 / 100) 1) (condDistrib (-Y₀) X P x).quantile ∧
        ConvexOn ℝ (Set.Ico (95 / 100) 1) (condDistrib Y₀ X P x).quantile ∧
        ConvexOn ℝ (Set.Ico (95 / 100) 1) (condDistrib Y₁ X P x).quantile) ∧
      9 / 10 ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
        cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} ∧
      (∀ ε > 0, P.real {ω | Y₁ ω - Y₀ ω ≤
        cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω)) - ε} = 0) := by
  obtain ⟨P, _, X, Y₀, Y₁, μHat₀, μHat₁, l₀, u₁, hX, hY₀, hY₁, hnn, hρ, hsd, hcond,
      hm0, hm1, hconv, hzero⟩ := theorem_sum_tightness_all_conditions
  have hbase : 9 / 10 ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} :=
    theorem_sum_cond_coverage hX.aemeasurable hY₀.aemeasurable hY₁.aemeasurable
      (measurable_of_countable _) (measurable_of_countable _) (measurable_of_countable _)
      (measurable_of_countable _) (fun x ↦ (hnn x).1) (fun x ↦ (hnn x).2)
      (Filter.Eventually.of_forall hρ)
      (Filter.Eventually.of_forall fun x ↦ by linarith [(hcond x).1])
      (Filter.Eventually.of_forall fun x ↦ by linarith [(hcond x).2])
  exact ⟨P, inferInstance, X, Y₀, Y₁, μHat₀, μHat₁, l₀, u₁, hX, hY₀, hY₁, hnn, hρ, hsd, hcond,
    hm0, hm1, hconv, hbase, hzero⟩

end TheoremSummary

/-! ### 2. Conditional and Marginal Validity of $CW^{+CI}(\rho)$ at $\rho = 1$ -/

section TheoremCI

private lemma centered_ae_eq_of_pearsonCorr_eq_one {μ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ]
    (h1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 μ) (h2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 μ)
    (hcorr : pearsonCorr Prod.fst Prod.snd μ = 1) :
    let b := √Var[(Prod.snd : ℝ × ℝ → ℝ); μ] / √Var[(Prod.fst : ℝ × ℝ → ℝ); μ]
    0 < Var[(Prod.fst : ℝ × ℝ → ℝ); μ] ∧ 0 < Var[(Prod.snd : ℝ × ℝ → ℝ); μ] ∧
      0 < b ∧ ∀ᵐ p ∂μ, p.2 - (∫ q, q.2 ∂μ) = b * (p.1 - ∫ q, q.1 ∂μ) := by
  have hv1 : 0 < Var[(Prod.fst : ℝ × ℝ → ℝ); μ] := by
    by_contra hle
    have hv0 : Var[(Prod.fst : ℝ × ℝ → ℝ); μ] = 0 :=
      le_antisymm (not_lt.mp hle) (variance_nonneg _ _)
    rw [pearsonCorr_def, hv0, Real.sqrt_zero, zero_mul, div_zero] at hcorr; norm_num at hcorr
  have hv2 : 0 < Var[(Prod.snd : ℝ × ℝ → ℝ); μ] := by
    by_contra hle
    have hv0 : Var[(Prod.snd : ℝ × ℝ → ℝ); μ] = 0 :=
      le_antisymm (not_lt.mp hle) (variance_nonneg _ _)
    rw [pearsonCorr_def, hv0, Real.sqrt_zero, mul_zero, div_zero] at hcorr; norm_num at hcorr
  obtain ⟨a, ha, c, hae⟩ := (pearsonCorr_eq_one_iff h1 h2 hv1 hv2).mp hcorr
  have ha_eq : a = √Var[(Prod.snd : ℝ × ℝ → ℝ); μ] / √Var[(Prod.fst : ℝ × ℝ → ℝ); μ] := by
    have hvar_eq : Var[(Prod.snd : ℝ × ℝ → ℝ); μ] = a ^ 2 * Var[(Prod.fst : ℝ × ℝ → ℝ); μ] := by
      rw [variance_congr hae, variance_add_const (h1.const_mul a).aestronglyMeasurable,
        variance_const_mul]
    rw [hvar_eq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hv1).ne']
  have hint_eq : (∫ q, q.2 ∂μ) = a * (∫ q, q.1 ∂μ) + c := by
    rw [integral_congr_ae hae, integral_add ((h1.integrable one_le_two).const_mul a)
      (integrable_const c), integral_const_mul, integral_const, probReal_univ, one_smul]
  refine ⟨hv1, hv2, ha_eq ▸ ha, ?_⟩
  filter_upwards [hae] with p hp
  rw [← ha_eq, hp, hint_eq]; ring

private lemma condDistrib_unit_eq_map {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → β} (hY : Measurable Y) :
    condDistrib Y (fun _ : Ω ↦ ()) P () = P.map Y := by
  have hprod : P.map (fun ω ↦ ((), Y ω)) =
      (P.map fun _ : Ω ↦ ()) ⊗ₘ Kernel.const Unit (P.map Y) := by
    rw [Measure.compProd_const]
    have hXmap : P.map (fun _ : Ω ↦ ()) = Measure.dirac () := by
      ext s hs; rw [Measure.map_apply measurable_const hs, Measure.dirac_apply' _ hs]
      by_cases h : () ∈ s <;> simp [h]
    rw [hXmap]; ext s hs
    rw [Measure.map_apply (measurable_const.prodMk hY) hs, Measure.prod_apply hs,
      lintegral_dirac' _ (measurable_measure_prodMk_left hs),
      Measure.map_apply hY (measurable_prodMk_left hs)]; rfl
  have hae := condDistrib_ae_eq_of_measure_eq_compProd measurable_const.aemeasurable
    hY.aemeasurable hprod
  have hpos : (P.map fun _ : Ω ↦ ()) {()} ≠ 0 := by
    rw [Measure.map_apply measurable_const (measurableSet_singleton ())]; simp
  by_contra hne
  exact hpos (measure_mono_null (fun x hx ↦ by rcases hx with rfl; exact hne) (ae_iff.mp hae))

/-- **Theorem `theorem_CI` (Case 1: equal conditional variances,
`sections/4.tex:81-89`, `sections/Theorem_CI.tex:51-56`)**: on a product space `P_est.prod μ_x`
modelling independent training-estimator randomness `P_est` and conditional outcome distribution
`μ_x = condDistrib (Y₀, Y₁) X P x`, if $\rho(x) = 1$, $\mathrm{Var}(Y(0)\mid X=x) =
\mathrm{Var}(Y(1)\mid X=x)$, and the CATE confidence upper bound covers $\tau(x)$ with probability
at least $1 - \beta$, then $CW^{+CI}(\tilde\rho)$ (with $c = 1$) achieves conditional coverage at
least $1 - \beta$ for every $\tilde\rho \in [-1, 1]$. -/
theorem theorem_CI_equal_var {Ω_est Ω α : Type*} [MeasurableSpace Ω_est] [MeasurableSpace Ω]
    [MeasurableSpace α] {P_est : Measure Ω_est} [IsProbabilityMeasure P_est]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (Y₀ Y₁ : Ω → ℝ) (x : α)
    {μHat₀ μHat₁ l₀ u₁ r : Ω_est → ℝ} {ρTilde β : ℝ}
    (h1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x))
    (h2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x))
    (hcorr : crossWorldCorr P X Y₀ Y₁ x = 1)
    (hvar_eq : Var[(Prod.fst : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] =
      Var[(Prod.snd : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x])
    (hCI : 1 - β ≤ P_est.real {ω |
      (∫ p, p.2 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x) -
        (∫ p, p.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x) ≤
        (μHat₁ ω - μHat₀ ω) + r ω}) :
    1 - β ≤ (P_est.prod (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)).real
      {q | q.2.2 - q.2.1 ≤
        cwPlusCIUpper ρTilde 1 (μHat₁ q.1 - μHat₀ q.1) (r q.1) (l₀ q.1) (u₁ q.1)} := by
  set μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
  rw [crossWorldCorr_apply] at hcorr
  obtain ⟨hv1, _, _, hae⟩ := centered_ae_eq_of_pearsonCorr_eq_one h1 h2 hcorr
  have hb1 : √Var[(Prod.snd : ℝ × ℝ → ℝ); μ_x] / √Var[(Prod.fst : ℝ × ℝ → ℝ); μ_x] = 1 := by
    rw [hvar_eq, div_self (Real.sqrt_pos.mpr (hvar_eq ▸ hv1)).ne']
  have hdiff_ae : ∀ᵐ p ∂μ_x, p.2 - p.1 = (∫ q, q.2 ∂μ_x) - (∫ q, q.1 ∂μ_x) := by
    filter_upwards [hae] with p hp; rw [hb1, one_mul] at hp; linarith
  let E : Set Ω_est := {ω | (∫ p, p.2 ∂μ_x) - (∫ p, p.1 ∂μ_x) ≤ (μHat₁ ω - μHat₀ ω) + r ω}
  have hprod_ae : ∀ᵐ q ∂(P_est.prod μ_x), q.2.2 - q.2.1 = (∫ p, p.2 ∂μ_x) - (∫ p, p.1 ∂μ_x) := by
    have hq := Measure.quasiMeasurePreserving_snd (μ := P_est) (ν := μ_x)
    exact hq.ae hdiff_ae
  have hsub : ∀ᵐ q ∂(P_est.prod μ_x), q ∈ E ×ˢ (Set.univ : Set (ℝ × ℝ)) →
      q ∈ {q : Ω_est × (ℝ × ℝ) | q.2.2 - q.2.1 ≤
        cwPlusCIUpper ρTilde 1 (μHat₁ q.1 - μHat₀ q.1) (r q.1) (l₀ q.1) (u₁ q.1)} := by
    filter_upwards [hprod_ae] with q hq hmem
    have hE : (∫ p, p.2 ∂μ_x) - (∫ p, p.1 ∂μ_x) ≤ (μHat₁ q.1 - μHat₀ q.1) + r q.1 := hmem.1
    change q.2.2 - q.2.1 ≤ cwPlusCIUpper ρTilde 1 (μHat₁ q.1 - μHat₀ q.1) (r q.1) (l₀ q.1) (u₁ q.1)
    rw [hq, cwPlusCIUpper_eq, one_mul]
    linarith [corrAdjEuclidDist_nonneg ρTilde (l₀ q.1) (u₁ q.1)]
  have hprod_eq : (P_est.prod μ_x).real (E ×ˢ Set.univ) = P_est.real E := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
  have hmono : (P_est.prod μ_x).real (E ×ˢ Set.univ) ≤
      (P_est.prod μ_x).real {q | q.2.2 - q.2.1 ≤
        cwPlusCIUpper ρTilde 1 (μHat₁ q.1 - μHat₀ q.1) (r q.1) (l₀ q.1) (u₁ q.1)} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  exact hCI.trans (hprod_eq ▸ hmono)

private lemma abs_sub_add_le_of_ci_bounds {d₀ d₁ l₀ u₁ r : ℝ}
    (h0 : 0 ≤ d₀ + (1 / 2 : ℝ) * r) (h1 : 0 ≤ d₁ + (1 / 2 : ℝ) * r) :
    |(d₀ + l₀) - (d₁ + u₁)| ≤ d₀ + d₁ + r + |l₀ - u₁| := by
  have htr : |(d₀ + l₀) - (d₁ + u₁)| = |(d₀ - d₁) + (l₀ - u₁)| := by ring_nf
  rw [htr]
  have hd_abs : |d₀ - d₁| ≤ d₀ + d₁ + r := by rw [abs_le]; constructor <;> linarith
  linarith [abs_add_le (d₀ - d₁) (l₀ - u₁)]

/-- **Theorem `theorem_CI` (Case 2: unequal conditional variances, repaired with
symmetry around the conditional mean, `sections/4.tex:90-98`, `sections/Theorem_CI.tex:58-104`)**:
when $\rho(x) = 1$, the centered conditional outcome $Y(0) - \mu_0(x)$ is symmetric around $0$
with unique $(1 - \alpha)$-quantile (level-set injectivity of the CDF at `1 - alpha`), both
conditional-on-estimator arm bounds satisfy exact $(1 - \alpha)$ calibration for `P_est`-a.e.
draw, and the half-width confidence bounds $\hat\mu_0 - \tfrac{1}{2} r \le \mu_0$ and
$\mu_1 \le \hat\mu_1 + \tfrac{1}{2} r$ each hold with probability at least $1 - \beta / 2$, then
for every $\tilde\rho \le 1$ with $l_0, u_1 \ge 0$, $CW^{+CI}(\tilde\rho)$ achieves conditional
coverage at least $(1 - \alpha)(1 - \beta)$. -/
theorem theorem_CI_unequal_var {Ω_est Ω α : Type*} [MeasurableSpace Ω_est] [MeasurableSpace Ω]
    [MeasurableSpace α] {P_est : Measure Ω_est} [IsProbabilityMeasure P_est]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (Y₀ Y₁ : Ω → ℝ) (x : α)
    {μHat₀ μHat₁ l₀ u₁ r : Ω_est → ℝ} {ρTilde alpha β : ℝ}
    (hμHat₀ : Measurable μHat₀) (hμHat₁ : Measurable μHat₁)
    (hl₀_m : Measurable l₀) (hu₁_m : Measurable u₁) (hr_m : Measurable r)
    (h1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x))
    (h2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x))
    (hcorr : crossWorldCorr P X Y₀ Y₁ x = 1)
    (hρTilde : ρTilde ≤ 1) (hα_le : alpha ≤ 1)
    (hl₀_nn : ∀ᵐ ω ∂P_est, 0 ≤ l₀ ω) (hu₁_nn : ∀ᵐ ω ∂P_est, 0 ≤ u₁ ω)
    (hsym : (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).map
        (fun p ↦ p.1 - ∫ q, q.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x) =
      (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).map
        (fun p ↦ -(p.1 - ∫ q, q.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)))
    (huniq : ∀ s t : ℝ,
      (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real
        {p | p.1 - (∫ q, q.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x) ≤ s} = 1 - alpha →
      (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real
        {p | p.1 - (∫ q, q.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x) ≤ t} = 1 - alpha →
      s = t)
    (hcal : ∀ᵐ ω ∂P_est,
      (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ ω - l₀ ω ≤ p.1} = 1 - alpha ∧
      (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ ω + u₁ ω} = 1 - alpha)
    (hCI₀ : 1 - β / 2 ≤ P_est.real {ω | μHat₀ ω - (1 / 2 : ℝ) * r ω ≤
      ∫ p, p.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x})
    (hCI₁ : 1 - β / 2 ≤ P_est.real {ω |
      ∫ p, p.2 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x ≤ μHat₁ ω + (1 / 2 : ℝ) * r ω}) :
    (1 - alpha) * (1 - β) ≤ (P_est.prod (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)).real
      {q | q.2.2 - q.2.1 ≤
        cwPlusCIUpper ρTilde 1 (μHat₁ q.1 - μHat₀ q.1) (r q.1) (l₀ q.1) (u₁ q.1)} := by
  set μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
  set μ₀ := ∫ q, q.1 ∂μ_x
  set μ₁ := ∫ q, q.2 ∂μ_x
  set b := √Var[(Prod.snd : ℝ × ℝ → ℝ); μ_x] / √Var[(Prod.fst : ℝ × ℝ → ℝ); μ_x]
  rw [crossWorldCorr_apply] at hcorr
  obtain ⟨_, _, hb_pos, hae⟩ := centered_ae_eq_of_pearsonCorr_eq_one h1 h2 hcorr
  let S : Set (Ω_est × (ℝ × ℝ)) := {q | q.2.2 - q.2.1 ≤
    cwPlusCIUpper ρTilde 1 (μHat₁ q.1 - μHat₀ q.1) (r q.1) (l₀ q.1) (u₁ q.1)}
  have hS_meas : MeasurableSet S := by
    have hrhs : Measurable (fun q : Ω_est × (ℝ × ℝ) ↦
        cwPlusCIUpper ρTilde 1 (μHat₁ q.1 - μHat₀ q.1) (r q.1) (l₀ q.1) (u₁ q.1)) := by
      simp_rw [cwPlusCIUpper_eq, corrAdjEuclidDist_apply]
      exact (((hμHat₁.sub hμHat₀).comp measurable_fst).add
        (measurable_const.mul (hr_m.comp measurable_fst))).add
        ((((hl₀_m.comp measurable_fst).pow_const 2).add
          ((hu₁_m.comp measurable_fst).pow_const 2)).sub
          ((measurable_const.mul (hl₀_m.comp measurable_fst)).mul
            (hu₁_m.comp measurable_fst))).sqrt
    exact measurableSet_le
      ((measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd)) hrhs
  have hsym_tail : ∀ t : ℝ, μ_x.real {p | -t ≤ p.1 - μ₀} = μ_x.real {p | p.1 - μ₀ ≤ t} := by
    intro t
    have h1m : Measurable (fun p : ℝ × ℝ ↦ p.1 - μ₀) := measurable_fst.sub measurable_const
    have h2m : Measurable (fun p : ℝ × ℝ ↦ -(p.1 - μ₀)) := h1m.neg
    have heq : {p : ℝ × ℝ | -t ≤ p.1 - μ₀} = (fun p : ℝ × ℝ ↦ -(p.1 - μ₀)) ⁻¹' Set.Iic t := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    have heq' : {p : ℝ × ℝ | p.1 - μ₀ ≤ t} = (fun p : ℝ × ℝ ↦ p.1 - μ₀) ⁻¹' Set.Iic t := rfl
    rw [heq, heq', ← map_measureReal_apply h2m measurableSet_Iic,
      ← map_measureReal_apply h1m measurableSet_Iic, hsym]
  let E₀ : Set Ω_est := {ω | μHat₀ ω - (1 / 2 : ℝ) * r ω ≤ μ₀}
  let E₁ : Set Ω_est := {ω | μ₁ ≤ μHat₁ ω + (1 / 2 : ℝ) * r ω}
  have hE₀ : MeasurableSet E₀ :=
    measurableSet_le (hμHat₀.sub (measurable_const.mul hr_m)) measurable_const
  have hE₁ : MeasurableSet E₁ :=
    measurableSet_le measurable_const (hμHat₁.add (measurable_const.mul hr_m))
  have hG_prob : 1 - β ≤ P_est.real (E₀ ∩ E₁) := by
    have hunion := measureReal_union_add_inter (μ := P_est) (s := E₀) (t := E₁) hE₁
    have hle1 : P_est.real (E₀ ∪ E₁) ≤ 1 := measureReal_le_one
    linarith
  have hslice_ge : ∀ᵐ ω ∂P_est, ω ∈ E₀ ∩ E₁ → 1 - alpha ≤ μ_x.real (Prod.mk ω ⁻¹' S) := by
    filter_upwards [hl₀_nn, hu₁_nn, hcal] with ω hl0 hu1 ⟨hcal0, hcal1⟩ ⟨hω0, hω1⟩
    set d₀ := μ₀ - μHat₀ ω
    set d₁ := μHat₁ ω - μ₁
    have hcal0' : μ_x.real {p | p.1 - μ₀ ≤ d₀ + l₀ ω} = 1 - alpha := by
      rw [← hsym_tail (d₀ + l₀ ω)]
      convert hcal0 using 2
      ext p; simp only [Set.mem_ofPred_eq, d₀]; constructor <;> intro h <;> linarith
    have hcal1' : μ_x.real {p | p.1 - μ₀ ≤ (d₁ + u₁ ω) / b} = 1 - alpha := by
      have hae_set : {p : ℝ × ℝ | p.2 ≤ μHat₁ ω + u₁ ω} =ᵐ[μ_x]
          {p : ℝ × ℝ | p.1 - μ₀ ≤ (d₁ + u₁ ω) / b} := by
        filter_upwards [hae] with p hp
        have hp' : p.2 - μ₁ = b * (p.1 - μ₀) := hp
        rw [le_div_iff₀ hb_pos, mul_comm, ← hp']
        dsimp only [d₁]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rwa [← measureReal_congr hae_set]
    have hq_eq : d₀ + l₀ ω = (d₁ + u₁ ω) / b := huniq _ _ hcal0' hcal1'
    have hbm : b * (d₀ + l₀ ω) = d₁ + u₁ ω := by
      have hb_ne : b ≠ 0 := hb_pos.ne'
      rw [hq_eq]; field_simp [hb_ne]
    have hci_ineq : |(d₀ + l₀ ω) - (d₁ + u₁ ω)| ≤
        d₀ + d₁ + r ω + corrAdjEuclidDist ρTilde (l₀ ω) (u₁ ω) := by
      have h1_ci : 0 ≤ d₀ + (1 / 2 : ℝ) * r ω := by
        change μHat₀ ω - (1 / 2 : ℝ) * r ω ≤ μ₀ at hω0
        change 0 ≤ (μ₀ - μHat₀ ω) + (1 / 2 : ℝ) * r ω
        linarith
      have h2_ci : 0 ≤ d₁ + (1 / 2 : ℝ) * r ω := by
        change μ₁ ≤ μHat₁ ω + (1 / 2 : ℝ) * r ω at hω1
        change 0 ≤ (μHat₁ ω - μ₁) + (1 / 2 : ℝ) * r ω
        linarith
      exact (abs_sub_add_le_of_ci_bounds h1_ci h2_ci).trans
        (by linarith [abs_sub_le_corrAdjEuclidDist hρTilde hl0 hu1])
    have hrhs_eq : cwPlusCIUpper ρTilde 1 (μHat₁ ω - μHat₀ ω) (r ω) (l₀ ω) (u₁ ω) - (μ₁ - μ₀) =
        d₀ + d₁ + r ω + corrAdjEuclidDist ρTilde (l₀ ω) (u₁ ω) := by
      rw [cwPlusCIUpper_eq, one_mul]
      change _ = (μ₀ - μHat₀ ω) + (μHat₁ ω - μ₁) + r ω + corrAdjEuclidDist ρTilde (l₀ ω) (u₁ ω)
      ring
    rcases le_or_gt b 1 with hb_le | hb_gt
    · have hsub : ∀ᵐ p ∂μ_x, p ∈ {p : ℝ × ℝ | -(d₀ + l₀ ω) ≤ p.1 - μ₀} →
          p ∈ Prod.mk ω ⁻¹' S := by
        filter_upwards [hae] with p hp hmem
        change -(d₀ + l₀ ω) ≤ p.1 - μ₀ at hmem
        change p.2 - p.1 ≤ cwPlusCIUpper ρTilde 1 (μHat₁ ω - μHat₀ ω) (r ω) (l₀ ω) (u₁ ω)
        have hmul : (1 - b) * (-(p.1 - μ₀)) ≤ (1 - b) * (d₀ + l₀ ω) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have habs : (d₀ + l₀ ω) - (d₁ + u₁ ω) ≤ |(d₀ + l₀ ω) - (d₁ + u₁ ω)| := le_abs_self _
        linarith
      calc 1 - alpha = μ_x.real {p | -(d₀ + l₀ ω) ≤ p.1 - μ₀} := by rw [hsym_tail, hcal0']
        _ ≤ μ_x.real (Prod.mk ω ⁻¹' S) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    · have hsub : ∀ᵐ p ∂μ_x, p ∈ {p : ℝ × ℝ | p.1 - μ₀ ≤ d₀ + l₀ ω} →
          p ∈ Prod.mk ω ⁻¹' S := by
        filter_upwards [hae] with p hp hmem
        change p.1 - μ₀ ≤ d₀ + l₀ ω at hmem
        change p.2 - p.1 ≤ cwPlusCIUpper ρTilde 1 (μHat₁ ω - μHat₀ ω) (r ω) (l₀ ω) (u₁ ω)
        have hmul : (b - 1) * (p.1 - μ₀) ≤ (b - 1) * (d₀ + l₀ ω) :=
          mul_le_mul_of_nonneg_left hmem (by linarith)
        have habs : (d₁ + u₁ ω) - (d₀ + l₀ ω) ≤ |(d₀ + l₀ ω) - (d₁ + u₁ ω)| := by
          rw [← neg_sub]; exact neg_le_abs _
        linarith
      calc 1 - alpha = μ_x.real {p | p.1 - μ₀ ≤ d₀ + l₀ ω} := hcal0'.symm
        _ ≤ μ_x.real (Prod.mk ω ⁻¹' S) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hprod_int : (P_est.prod μ_x).real S = ∫ ω, μ_x.real (Prod.mk ω ⁻¹' S) ∂P_est := by
    rw [measureReal_def, Measure.prod_apply hS_meas,
      ← integral_toReal (measurable_measure_prodMk_left hS_meas).aemeasurable
        (.of_forall fun _ ↦ measure_lt_top _ _)]; rfl
  rw [hprod_int]
  have hint_slice : Integrable (fun ω ↦ μ_x.real (Prod.mk ω ⁻¹' S)) P_est :=
    Integrable.of_bound (measurable_measure_prodMk_left hS_meas).ennreal_toReal.aestronglyMeasurable
      1 (.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hmono : ∫ ω, (E₀ ∩ E₁).indicator (fun _ : Ω_est ↦ 1 - alpha) ω ∂P_est ≤
      ∫ ω, μ_x.real (Prod.mk ω ⁻¹' S) ∂P_est := by
    refine integral_mono_ae ((integrable_const _).indicator (hE₀.inter hE₁)) hint_slice ?_
    filter_upwards [hslice_ge] with ω hω
    by_cases hmem : ω ∈ E₀ ∩ E₁
    · simp only [Set.indicator_of_mem hmem]; exact hω hmem
    · simp only [Set.indicator_of_notMem hmem]; exact measureReal_nonneg
  calc (1 - alpha) * (1 - β)
      ≤ (1 - alpha) * P_est.real (E₀ ∩ E₁) := mul_le_mul_of_nonneg_left hG_prob (by linarith)
    _ = ∫ ω, (E₀ ∩ E₁).indicator (fun _ : Ω_est ↦ 1 - alpha) ω ∂P_est := by
        rw [integral_indicator_const _ (hE₀.inter hE₁), smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, μ_x.real (Prod.mk ω ⁻¹' S) ∂P_est := hmono

/-- **Marginal validity corollary of `theorem_CI` (`sections/4.tex:103`)**:
integrating the conditional coverage guarantee of `theorem_CI` over the covariate distribution
`P.map X` yields marginal coverage of $CW^{+CI}(\tilde\rho)$ on the joint space `P_est.prod P`. -/
theorem theorem_CI_marginal {Ω_est Ω α : Type*} [MeasurableSpace Ω_est] [MeasurableSpace Ω]
    [MeasurableSpace α] {P_est : Measure Ω_est} [IsProbabilityMeasure P_est]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ r : Ω_est → α → ℝ} {ρTilde q : ℝ}
    (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hμHat₀ : Measurable (Function.uncurry μHat₀))
    (hμHat₁ : Measurable (Function.uncurry μHat₁))
    (hl₀ : Measurable (Function.uncurry l₀))
    (hu₁ : Measurable (Function.uncurry u₁))
    (hr : Measurable (Function.uncurry r))
    (hcond : ∀ᵐ x ∂P.map X,
      q ≤ (P_est.prod (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)).real
        {p | p.2.2 - p.2.1 ≤
          cwPlusCIUpper ρTilde 1 (μHat₁ p.1 x - μHat₀ p.1 x) (r p.1 x) (l₀ p.1 x) (u₁ p.1 x)}) :
    q ≤ (P_est.prod P).real {p | Y₁ p.2 - Y₀ p.2 ≤
      cwPlusCIUpper ρTilde 1 (μHat₁ p.1 (X p.2) - μHat₀ p.1 (X p.2))
        (r p.1 (X p.2)) (l₀ p.1 (X p.2)) (u₁ p.1 (X p.2))} := by
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX .univ, Set.preimage_univ, measure_univ]⟩
  let S : Set (Ω_est × (α × (ℝ × ℝ))) :=
    {z | z.2.2.2 - z.2.2.1 ≤
      cwPlusCIUpper ρTilde 1 (μHat₁ z.1 z.2.1 - μHat₀ z.1 z.2.1)
        (r z.1 z.2.1) (l₀ z.1 z.2.1) (u₁ z.1 z.2.1)}
  have hS : MeasurableSet S := by
    have hpair : Measurable (fun z : Ω_est × (α × (ℝ × ℝ)) ↦ (z.1, z.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hrhs : Measurable (fun z : Ω_est × (α × (ℝ × ℝ)) ↦
        cwPlusCIUpper ρTilde 1 (μHat₁ z.1 z.2.1 - μHat₀ z.1 z.2.1)
          (r z.1 z.2.1) (l₀ z.1 z.2.1) (u₁ z.1 z.2.1)) := by
      simp_rw [cwPlusCIUpper_eq, corrAdjEuclidDist_apply]
      exact (((hμHat₁.comp hpair).sub (hμHat₀.comp hpair)).add
        (measurable_const.mul (hr.comp hpair))).add
        ((((hl₀.comp hpair).pow_const 2).add ((hu₁.comp hpair).pow_const 2)).sub
          ((measurable_const.mul (hl₀.comp hpair)).mul (hu₁.comp hpair))).sqrt
    exact measurableSet_le
      ((measurable_snd.comp (measurable_snd.comp measurable_snd)).sub
        (measurable_fst.comp (measurable_snd.comp measurable_snd))) hrhs
  let T : Set (Ω_est × Ω) := (fun p : Ω_est × Ω ↦ (p.1, (X p.2, (Y₀ p.2, Y₁ p.2)))) ⁻¹' S
  have hT_meas : MeasurableSet T :=
    (measurable_fst.prodMk
      ((hX.comp measurable_snd).prodMk
        ((hY₀.comp measurable_snd).prodMk (hY₁.comp measurable_snd)))) hS
  let φ_swap : (Ω_est × α) × (ℝ × ℝ) → Ω_est × (α × (ℝ × ℝ)) := fun u ↦ (u.1.1, (u.1.2, u.2))
  have hφ_swap : Measurable φ_swap :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let κ_lift : Kernel (Ω_est × α) (ℝ × ℝ) :=
    (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P).comap Prod.snd measurable_snd
  have hmeas_2 : Measurable (Function.uncurry fun ω_e x ↦
      condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x (Prod.mk x ⁻¹' (Prod.mk ω_e ⁻¹' S))) := by
    have heq : (Function.uncurry fun ω_e x ↦
        condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x (Prod.mk x ⁻¹' (Prod.mk ω_e ⁻¹' S))) =
        fun u : Ω_est × α ↦ κ_lift u (Prod.mk u ⁻¹' (φ_swap ⁻¹' S)) := by
      ext ⟨ω_e, x⟩; rfl
    rw [heq]; exact Kernel.measurable_kernel_prodMk_left (hφ_swap hS)
  have houter : ∀ x, (∫⁻ ω_e, condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
      (Prod.mk x ⁻¹' (Prod.mk ω_e ⁻¹' S)) ∂P_est) =
      (P_est.prod (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x))
        {p | p.2.2 - p.2.1 ≤
          cwPlusCIUpper ρTilde 1 (μHat₁ p.1 x - μHat₀ p.1 x) (r p.1 x) (l₀ p.1 x) (u₁ p.1 x)} := by
    intro x
    have hSx : MeasurableSet {p : Ω_est × (ℝ × ℝ) | p.2.2 - p.2.1 ≤
        cwPlusCIUpper ρTilde 1 (μHat₁ p.1 x - μHat₀ p.1 x) (r p.1 x) (l₀ p.1 x) (u₁ p.1 x)} :=
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)) hS
    exact (Measure.prod_apply hSx).symm
  have hm_outer : Measurable (fun x ↦
      (P_est.prod (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x))
        {p | p.2.2 - p.2.1 ≤
          cwPlusCIUpper ρTilde 1 (μHat₁ p.1 x - μHat₀ p.1 x) (r p.1 x) (l₀ p.1 x) (u₁ p.1 x)}) := by
    simp_rw [← houter]; exact Measurable.lintegral_prod_left hmeas_2
  have hdis_T : (P_est.prod P).real T =
      ∫ x, (P_est.prod (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)).real
        {p | p.2.2 - p.2.1 ≤
          cwPlusCIUpper ρTilde 1 (μHat₁ p.1 x - μHat₀ p.1 x) (r p.1 x) (l₀ p.1 x) (u₁ p.1 x)}
        ∂(P.map X) := by
    rw [measureReal_def, Measure.prod_apply hT_meas]
    have hinner : ∀ ω_e, P (Prod.mk ω_e ⁻¹' T) =
        ∫⁻ x, condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
          (Prod.mk x ⁻¹' (Prod.mk ω_e ⁻¹' S)) ∂(P.map X) := by
      intro ω_e
      have hsec : MeasurableSet (Prod.mk ω_e ⁻¹' S) := measurable_prodMk_left hS
      have hpre : Prod.mk ω_e ⁻¹' T = (fun ω ↦ (X ω, (Y₀ ω, Y₁ ω))) ⁻¹' (Prod.mk ω_e ⁻¹' S) := rfl
      rw [hpre, ← Measure.map_apply (hX.prodMk (hY₀.prodMk hY₁)) hsec,
        ← compProd_map_condDistrib hX.aemeasurable (hY₀.prodMk hY₁).aemeasurable,
        Measure.compProd_apply hsec]
    simp_rw [hinner]
    rw [lintegral_lintegral_swap hmeas_2.aemeasurable]
    simp_rw [houter]
    rw [← integral_toReal hm_outer.aemeasurable (.of_forall fun _ ↦ measure_lt_top _ _)]; rfl
  change q ≤ (P_est.prod P).real T
  rw [hdis_T]
  have hint_rhs : Integrable (fun x ↦
      (P_est.prod (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)).real
        {p | p.2.2 - p.2.1 ≤
          cwPlusCIUpper ρTilde 1 (μHat₁ p.1 x - μHat₀ p.1 x) (r p.1 x) (l₀ p.1 x) (u₁ p.1 x)})
      (P.map X) :=
    Integrable.of_bound hm_outer.ennreal_toReal.aestronglyMeasurable 1
      (.of_forall fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  calc q = ∫ _ : α, q ∂(P.map X) := by simp
    _ ≤ _ := integral_mono_ae (integrable_const q) hint_rhs hcond

/-- **Counterexample to unpatched `theorem_CI` without symmetry (`sections/4.tex:90-98`,
`sections/Theorem_CI.tex:72-80`)**: with shifted standard exponential $Y(0) = E - 1$ and
$Y(1) = \tfrac{1}{2}(E - 1)$ where $E \sim \mathrm{Exp}(1)$ ($\rho = 1$, $\mathrm{Var}(Y(0)) = 1 \ne
1/4 = \mathrm{Var}(Y(1))$, $\mu_0 = \mu_1 = 0$), deterministic unbiased estimators
$\hat\mu_0 = \hat\mu_1 = 0$, $r = 0$, $\alpha = 1/10$, $\beta = 1/100$, $\tilde\rho = 1$, and exact
$(1 - \alpha)$-calibrated bounds $l_0 = 1 + \log(9/10)$ and $u_1 = \tfrac{1}{2}(\log 10 - 1)$, all
source hypotheses of Case 2 of `theorem_CI` hold, yet $CW^{+CI}(1)$ coverage is strictly
below $(1 - \alpha)(1 - \beta) = 891 / 1000$. -/
theorem theorem_CI_asymmetric_counterexample :
    ∃ (P_est : Measure Unit) (_ : IsProbabilityMeasure P_est)
      (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℝ → Unit) (Y₀ Y₁ : ℝ → ℝ)
      (μHat₀ μHat₁ r l₀ u₁ : Unit → ℝ),
      let μ_x := condDistrib (fun e ↦ (Y₀ e, Y₁ e)) X P ()
      crossWorldCorr P X Y₀ Y₁ () = 1 ∧
        Var[(Prod.fst : ℝ × ℝ → ℝ); μ_x] ≠ Var[(Prod.snd : ℝ × ℝ → ℝ); μ_x] ∧
        0 ≤ l₀ () ∧ 0 ≤ u₁ () ∧
        μ_x.real {p | μHat₀ () - l₀ () ≤ p.1} = 1 - (1 / 10 : ℝ) ∧
        μ_x.real {p | p.2 ≤ μHat₁ () + u₁ ()} = 1 - (1 / 10 : ℝ) ∧
        1 - (1 / 100 : ℝ) / 2 ≤ P_est.real {ω | μHat₀ ω - (1 / 2 : ℝ) * r ω ≤ ∫ p, p.1 ∂μ_x} ∧
        1 - (1 / 100 : ℝ) / 2 ≤ P_est.real {ω | ∫ p, p.2 ∂μ_x ≤ μHat₁ ω + (1 / 2 : ℝ) * r ω} ∧
        (P_est.prod μ_x).real {q | q.2.2 - q.2.1 ≤
          cwPlusCIUpper 1 1 (μHat₁ q.1 - μHat₀ q.1) (r q.1) (l₀ q.1) (u₁ q.1)} <
          (1 - (1 / 10 : ℝ)) * (1 - (1 / 100 : ℝ)) := by
  have hP_prob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  set l₀_val : ℝ := 1 + Real.log (9 / 10 : ℝ)
  set u₁_val : ℝ := (1 / 2 : ℝ) * (Real.log 10 - 1)
  refine ⟨Measure.dirac (), inferInstance, expMeasure 1, hP_prob, fun _ ↦ (),
    fun e ↦ e - 1, fun e ↦ (1 / 2 : ℝ) * (e - 1), fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    fun _ ↦ l₀_val, fun _ ↦ u₁_val, ?_⟩
  dsimp only
  have hY_meas : Measurable (fun e : ℝ ↦ (e - 1, (1 / 2 : ℝ) * (e - 1))) :=
    (measurable_id.sub measurable_const).prodMk
      (measurable_const.mul (measurable_id.sub measurable_const))
  have hcd := condDistrib_unit_eq_map (expMeasure 1) hY_meas
  have hE_lp : MemLp (id : ℝ → ℝ) 2 (expMeasure 1) :=
    TauCeti.Probability.memLp_id_expMeasure one_pos
  have hE_int : ∫ e, e ∂(expMeasure 1) = 1 := by
    rw [TauCeti.Probability.integral_id_expMeasure one_pos, inv_one]
  have hE_var : Var[(id : ℝ → ℝ); expMeasure 1] = 1 := by
    rw [TauCeti.Probability.variance_id_expMeasure one_pos]; norm_num
  have hY₀_lp : MemLp (fun e : ℝ ↦ e - 1) 2 (expMeasure 1) := hE_lp.sub (memLp_const 1)
  have hY₀_var : Var[fun e : ℝ ↦ e - 1; expMeasure 1] = 1 := by
    have : (fun e : ℝ ↦ e - 1) = fun e ↦ id e + (-1 : ℝ) := by ext e; simp; ring
    rw [this, variance_add_const hE_lp.aestronglyMeasurable, hE_var]
  have hY₁_var : Var[fun e : ℝ ↦ (1 / 2 : ℝ) * (e - 1); expMeasure 1] = 1 / 4 := by
    rw [variance_const_mul, hY₀_var]; norm_num
  have hμ₀ : ∫ p, p.1 ∂condDistrib (fun e ↦ (e - 1, (1 / 2 : ℝ) * (e - 1))) (fun _ ↦ ())
      (expMeasure 1) () = 0 := by
    rw [hcd, integral_map hY_meas.aemeasurable measurable_fst.aestronglyMeasurable]
    change ∫ e, (id e - 1) ∂(expMeasure 1) = 0
    rw [integral_sub (hE_lp.integrable one_le_two) (integrable_const 1)]
    change (∫ e, e ∂(expMeasure 1)) - ∫ _, (1 : ℝ) ∂(expMeasure 1) = 0
    rw [hE_int, integral_const, probReal_univ, one_smul, sub_self]
  have hμ₁ : ∫ p, p.2 ∂condDistrib (fun e ↦ (e - 1, (1 / 2 : ℝ) * (e - 1))) (fun _ ↦ ())
      (expMeasure 1) () = 0 := by
    rw [hcd, integral_map hY_meas.aemeasurable measurable_snd.aestronglyMeasurable]
    change ∫ e, (1 / 2 : ℝ) * (id e - 1) ∂(expMeasure 1) = 0
    rw [integral_const_mul, integral_sub (hE_lp.integrable one_le_two) (integrable_const 1)]
    change (1 / 2 : ℝ) * ((∫ e, e ∂(expMeasure 1)) - ∫ _, (1 : ℝ) ∂(expMeasure 1)) = 0
    rw [hE_int, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hcorr : crossWorldCorr (expMeasure 1) (fun _ ↦ ()) (fun e ↦ e - 1)
      (fun e ↦ (1 / 2 : ℝ) * (e - 1)) () = 1 := by
    rw [crossWorldCorr_apply, hcd, pearsonCorr_def,
      covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
        hY_meas.aemeasurable,
      variance_map measurable_fst.aemeasurable hY_meas.aemeasurable,
      variance_map measurable_snd.aemeasurable hY_meas.aemeasurable]
    change cov[fun e : ℝ ↦ e - 1, fun e : ℝ ↦ (1 / 2 : ℝ) * (e - 1); expMeasure 1] /
      (√Var[fun e : ℝ ↦ e - 1; expMeasure 1] *
        √Var[fun e : ℝ ↦ (1 / 2 : ℝ) * (e - 1); expMeasure 1]) = 1
    rw [covariance_const_mul_right, covariance_self hY₀_lp.aestronglyMeasurable.aemeasurable,
      hY₀_var, hY₁_var,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_one]
    norm_num
  have hvar_ne :
      Var[(Prod.fst : ℝ × ℝ → ℝ); condDistrib (fun e ↦ (e - 1, (1 / 2 : ℝ) * (e - 1)))
        (fun _ ↦ ()) (expMeasure 1) ()] ≠
      Var[(Prod.snd : ℝ × ℝ → ℝ); condDistrib (fun e ↦ (e - 1, (1 / 2 : ℝ) * (e - 1)))
        (fun _ ↦ ()) (expMeasure 1) ()] := by
    rw [hcd, variance_map measurable_fst.aemeasurable hY_meas.aemeasurable,
      variance_map measurable_snd.aemeasurable hY_meas.aemeasurable]
    change Var[fun e : ℝ ↦ e - 1; expMeasure 1] ≠
      Var[fun e : ℝ ↦ (1 / 2 : ℝ) * (e - 1); expMeasure 1]
    rw [hY₀_var, hY₁_var]; norm_num
  have hreal_Ici : ∀ c : ℝ, 0 ≤ c → (expMeasure 1).real (Set.Ici c) = Real.exp (-c) := by
    intro c hc
    have hnoatom : (expMeasure 1) {c} = 0 := by
      rw [TauCeti.Probability.expMeasure_eq_withDensity,
        withDensity_apply _ (measurableSet_singleton c)]
      exact setLIntegral_measure_zero {c} _ Real.volume_singleton
    have hdiff : Set.Ici c = Set.Ioi c ∪ {c} := by ext t; simp [le_iff_lt_or_eq]
    rw [measureReal_def, hdiff, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl c))
      (measurableSet_singleton c), hnoatom, add_zero, ← measureReal_def,
      TauCeti.Probability.measureReal_Ioi_expMeasure one_pos c,
      ite_eq_left_iff.mpr (fun h ↦ (h hc).elim), one_mul]
  have hreal_Iic : ∀ c : ℝ, 0 ≤ c → (expMeasure 1).real (Set.Iic c) = 1 - Real.exp (-c) := by
    intro c hc
    have hadd := measureReal_union (μ := expMeasure 1) (s₁ := Set.Iic c) (s₂ := (Set.Iic c)ᶜ)
      disjoint_compl_right measurableSet_Iic.compl
    rw [Set.union_compl_self, probReal_univ, Set.compl_Iic,
      TauCeti.Probability.measureReal_Ioi_expMeasure one_pos c,
      ite_eq_left_iff.mpr (fun h ↦ (h hc).elim), one_mul] at hadd
    linarith
  have hl₀_nn : 0 ≤ l₀_val := by
    dsimp only [l₀_val]
    have hle : Real.exp (-1 : ℝ) ≤ 9 / 10 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog := Real.log_le_log (Real.exp_pos (-1)) hle
    rw [Real.log_exp] at hlog; linarith
  have hu₁_nn : 0 ≤ u₁_val := by
    dsimp only [u₁_val]
    have hlog := Real.log_le_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 10)
    rw [Real.log_exp] at hlog; linarith
  have hcal₀ : (condDistrib (fun e ↦ (e - 1, (1 / 2 : ℝ) * (e - 1))) (fun _ ↦ ())
      (expMeasure 1) ()).real {p | 0 - l₀_val ≤ p.1} = 1 - (1 / 10 : ℝ) := by
    have hS : MeasurableSet {p : ℝ × ℝ | 0 - l₀_val ≤ p.1} :=
      measurableSet_le measurable_const measurable_fst
    rw [hcd, map_measureReal_apply hY_meas hS]
    have hset : (fun e : ℝ ↦ (e - 1, (1 / 2 : ℝ) * (e - 1))) ⁻¹' {p : ℝ × ℝ | 0 - l₀_val ≤ p.1} =
        Set.Ici (-Real.log (9 / 10 : ℝ)) := by
      ext e; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ici, l₀_val]
      constructor <;> intro h <;> linarith
    have hnn : 0 ≤ -Real.log (9 / 10 : ℝ) := by
      linarith [Real.log_nonpos (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num : (9 / 10 : ℝ) ≤ 1)]
    rw [hset, hreal_Ici _ hnn, neg_neg, Real.exp_log (by norm_num)]; norm_num
  have hcal₁ : (condDistrib (fun e ↦ (e - 1, (1 / 2 : ℝ) * (e - 1))) (fun _ ↦ ())
      (expMeasure 1) ()).real {p | p.2 ≤ 0 + u₁_val} = 1 - (1 / 10 : ℝ) := by
    have hS : MeasurableSet {p : ℝ × ℝ | p.2 ≤ 0 + u₁_val} :=
      measurableSet_le measurable_snd measurable_const
    rw [hcd, map_measureReal_apply hY_meas hS]
    have hset : (fun e : ℝ ↦ (e - 1, (1 / 2 : ℝ) * (e - 1))) ⁻¹' {p : ℝ × ℝ | p.2 ≤ 0 + u₁_val} =
        Set.Iic (Real.log 10) := by
      ext e; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iic, u₁_val]
      constructor <;> intro h <;> linarith
    rw [hset, hreal_Iic _ (Real.log_nonneg (by norm_num)), Real.exp_neg,
      Real.exp_log (by norm_num)]; norm_num
  have hcov_lt : ((Measure.dirac ()).prod (condDistrib (fun e ↦ (e - 1, (1 / 2 : ℝ) * (e - 1)))
      (fun _ ↦ ()) (expMeasure 1) ())).real
      {q | q.2.2 - q.2.1 ≤ cwPlusCIUpper 1 1 (0 - 0) 0 l₀_val u₁_val} <
      (1 - (1 / 10 : ℝ)) * (1 - (1 / 100 : ℝ)) := by
    set c_ite := cwPlusCIUpper 1 1 (0 - 0) 0 l₀_val u₁_val
    have hprod_dir : ((Measure.dirac ()).prod (condDistrib (fun e ↦ (e - 1, (1 / 2 : ℝ) * (e - 1)))
        (fun _ ↦ ()) (expMeasure 1) ())).real {q | q.2.2 - q.2.1 ≤ c_ite} =
        (condDistrib (fun e ↦ (e - 1, (1 / 2 : ℝ) * (e - 1))) (fun _ ↦ ())
          (expMeasure 1) ()).real {p | p.2 - p.1 ≤ c_ite} := by
      have hset : {q : Unit × (ℝ × ℝ) | q.2.2 - q.2.1 ≤ c_ite} =
          Set.univ ×ˢ {p : ℝ × ℝ | p.2 - p.1 ≤ c_ite} := by ext ⟨_, p⟩; simp
      rw [hset, measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]
    have hS_ite : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ≤ c_ite} :=
      measurableSet_le (measurable_snd.sub measurable_fst) measurable_const
    rw [hprod_dir, hcd, map_measureReal_apply hY_meas hS_ite]
    have hpre : (fun e : ℝ ↦ (e - 1, (1 / 2 : ℝ) * (e - 1))) ⁻¹' {p : ℝ × ℝ | p.2 - p.1 ≤ c_ite} =
        Set.Ici (1 - 2 * c_ite) := by
      ext e; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ici]
      constructor <;> intro h <;> linarith
    rw [hpre]
    have he2 : Real.exp 2 < 9 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
    have he3 : (1000 / 81 : ℝ) < Real.exp 3 := by
      have hcu : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [hcu]; nlinarith [Real.exp_pos 1, Real.exp_one_gt_d9]
    have hlog_eq : Real.log (1000 / 81 : ℝ) = Real.log 10 - 2 * Real.log (9 / 10 : ℝ) := by
      rw [show (1000 / 81 : ℝ) = 10 / ((9 / 10 : ℝ) ^ 2) by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]; ring
    have hl_ge_u : u₁_val ≤ l₀_val := by
      have hlog_lt : Real.log (1000 / 81 : ℝ) < 3 := by
        rw [← Real.log_exp 3]; exact Real.log_lt_log (by norm_num) he3
      dsimp only [l₀_val, u₁_val]; linarith
    have hc_eq : c_ite = l₀_val - u₁_val := by
      dsimp only [c_ite]
      rw [cwPlusCIUpper_eq, corrAdjEuclidDist_one, abs_of_nonneg (sub_nonneg.mpr hl_ge_u)]; ring
    have harg_eq : 1 - 2 * c_ite = Real.log (1000 / 81 : ℝ) - 2 := by
      rw [hc_eq]; dsimp only [l₀_val, u₁_val]; linarith
    have harg_nn : 0 ≤ 1 - 2 * c_ite := by
      rw [harg_eq]
      have hlog_gt : 2 < Real.log (1000 / 81 : ℝ) := by
        rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) (by linarith)
      linarith
    rw [hreal_Ici _ harg_nn, harg_eq, neg_sub, Real.exp_sub, Real.exp_log (by norm_num)]
    have hdiv : Real.exp 2 / (1000 / 81 : ℝ) = Real.exp 2 * 81 / 1000 := by ring
    rw [hdiv]; linarith
  refine ⟨hcorr, hvar_ne, hl₀_nn, hu₁_nn, hcal₀, hcal₁, ?_, ?_, hcov_lt⟩
  · have hset : {ω : Unit | (0 : ℝ) - (1 / 2 : ℝ) * 0 ≤
        ∫ p, p.1 ∂condDistrib (fun e ↦ (e - 1, (1 / 2 : ℝ) * (e - 1))) (fun _ ↦ ())
          (expMeasure 1) ()} = Set.univ := by
      rw [hμ₀]; ext _; simp
    rw [hset, probReal_univ]; norm_num
  · have hset : {ω : Unit |
        ∫ p, p.2 ∂condDistrib (fun e ↦ (e - 1, (1 / 2 : ℝ) * (e - 1))) (fun _ ↦ ())
          (expMeasure 1) () ≤ (0 : ℝ) + (1 / 2 : ℝ) * 0} = Set.univ := by
      rw [hμ₁]; ext _; simp
    rw [hset, probReal_univ]; norm_num

end TheoremCI

end Papers.arxiv_2507_12581
