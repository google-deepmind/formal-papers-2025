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

public import Papers.arxiv_2507_12581.Basic

/-!
# Best-Case ($\rho = 1$) Conditional and Marginal Validity

Complete formalization of Theorem 5 (`rho_1_theorem`, best-case $\rho = 1$ scenario) and its
conditional-validity companion from Section 4 and Appendix B of Bodik, Huang, and Yu, *Cross-World
Assumption and Refining Prediction Intervals for Individual Treatment Effects*
(`arXiv:2507.12581v2`). Companion counterexamples exhibiting the swapped-index and crossing-$b_x$
obstructions are formalized in `Papers.arxiv_2507_12581.BestCaseCounterexamples`.

## Main declarations

* `Papers.arxiv_2507_12581.condBias₀`, `Papers.arxiv_2507_12581.condBias₁`,
  `Papers.arxiv_2507_12581.condSdRatio`, `Papers.arxiv_2507_12581.SmallBiasAt`: signed
  conditional estimator biases $e_0(x), e_1(x)$, conditional standard-deviation ratio $b_x$, and
  the repaired small-bias condition at $x$.
* `Papers.arxiv_2507_12581.rho_1_cond_validity`: conditional coverage guarantee at $\rho(x) = 1$
  under the repaired small-bias condition (`sections/Appendix_B_theory.tex:71-78`).
* `Papers.arxiv_2507_12581.rho_1_theorem_of_le_one`,
  `Papers.arxiv_2507_12581.rho_1_theorem_of_one_le`,
  `Papers.arxiv_2507_12581.rho_1_theorem_of_cond_coverage`,
  `Papers.arxiv_2507_12581.rho_1_theorem_of_equal_coverage`,
  `Papers.arxiv_2507_12581.rho_1_theorem`: marginal validity at $\rho = 1$ under the repaired
  small-bias condition and any of the four sufficient regime hypotheses
  (`sections/Appendix_B_theory.tex:50-67`, `sections/Theorem_rho_plus_one.tex`).

## Source correspondence

* Theorem 5 / `rho_1_theorem` (`sections/Appendix_B_theory.tex:50-78`,
  `sections/Theorem_rho_plus_one.tex:1-77`): `condBias₀`, `condBias₁`, `condSdRatio`,
  `SmallBiasAt`, `rho_1_cond_validity`, `rho_1_theorem_of_le_one`, `rho_1_theorem_of_one_le`,
  `rho_1_theorem_of_cond_coverage`, `rho_1_theorem_of_equal_coverage`, `rho_1_theorem`.

## Formalization notes

* In Theorem `rho_1_theorem` (`sections/Appendix_B_theory.tex:63`,
  `sections/Theorem_rho_plus_one.tex:24`), the two branches of the small-bias inequality swap the
  arm indices `(e_1, u_1)` and `(e_0, l_0)`, and integrating across covariates requires either a
  uniform variance-ratio regime (`b_x ≤ 1` a.e. or `1 ≤ b_x` a.e.) or a conditional/equal coverage
  hypothesis; both failures are exhibited in `BestCaseCounterexamples.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2507_12581

/-! ### 1. Signed Biases, Variance Ratio, and Affine Coupling at $\rho = 1$ -/

section BestCaseDefs

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Signed control-arm bias $e_0(x) = -\mu_0(x) + \hat\mu_0(x)$ from Theorem 5 (`rho_1_theorem`). -/
def condBias₀ (μ₀ μHat₀ : ℝ) : ℝ := -μ₀ + μHat₀

/-- Pointwise evaluation of `condBias₀`. -/
@[simp, grind =] theorem condBias₀_apply (μ₀ μHat₀ : ℝ) :
    condBias₀ μ₀ μHat₀ = -μ₀ + μHat₀ := by rfl

/-- Signed treated-arm bias $e_1(x) = \mu_1(x) - \hat\mu_1(x)$ from Theorem 5 (`rho_1_theorem`). -/
def condBias₁ (μ₁ μHat₁ : ℝ) : ℝ := μ₁ - μHat₁

/-- Pointwise evaluation of `condBias₁`. -/
@[simp, grind =] theorem condBias₁_apply (μ₁ μHat₁ : ℝ) :
    condBias₁ μ₁ μHat₁ = μ₁ - μHat₁ := by rfl

/-- Conditional standard-deviation ratio
$b_x = \mathrm{sd}(Y(1) \mid X = x) / \mathrm{sd}(Y(0) \mid X = x)$ under `condDistrib`. -/
def condSdRatio (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α)
    (Y₀ Y₁ : Ω → ℝ) (x : α) : ℝ :=
  √Var[(Prod.snd : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] /
    √Var[(Prod.fst : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x]

/-- Definitional unfolding of `condSdRatio`. -/
theorem condSdRatio_def (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α)
    (Y₀ Y₁ : Ω → ℝ) :
    condSdRatio P X Y₀ Y₁ = fun x ↦
      √Var[(Prod.snd : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] /
        √Var[(Prod.fst : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] := by rfl

/-- Pointwise evaluation of `condSdRatio`. -/
@[simp, grind =] theorem condSdRatio_apply (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α)
    (Y₀ Y₁ : Ω → ℝ) (x : α) :
    condSdRatio P X Y₀ Y₁ x =
      √Var[(Prod.snd : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] /
        √Var[(Prod.fst : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] := by rfl

/-- Repaired small-bias condition at covariate `x` for Theorem 5 (`rho_1_theorem`):
- if $b \le 1$: $\tau - \hat\tau \le D_{\tilde\rho}(l_0, u_1) + (1 - b)(e_0 - l_0)$,
- if $1 \le b$: $\tau - \hat\tau \le D_{\tilde\rho}(l_0, u_1) + (1 - 1/b)(e_1 - u_1)$.
At $b = 1$, both branches coincide as $\tau - \hat\tau \le D_{\tilde\rho}(l_0, u_1)$. -/
def SmallBiasAt (ρTilde b μ₀ μ₁ μHat₀ μHat₁ l₀ u₁ : ℝ) : Prop :=
  (b ≤ 1 → (μ₁ - μ₀) - (μHat₁ - μHat₀) ≤
      corrAdjEuclidDist ρTilde l₀ u₁ + (1 - b) * (condBias₀ μ₀ μHat₀ - l₀)) ∧
    (1 ≤ b → (μ₁ - μ₀) - (μHat₁ - μHat₀) ≤
      corrAdjEuclidDist ρTilde l₀ u₁ + (1 - 1 / b) * (condBias₁ μ₁ μHat₁ - u₁))

/-- Characterization of `SmallBiasAt`. -/
@[simp, grind =] theorem smallBiasAt_iff (ρTilde b μ₀ μ₁ μHat₀ μHat₁ l₀ u₁ : ℝ) :
    SmallBiasAt ρTilde b μ₀ μ₁ μHat₀ μHat₁ l₀ u₁ ↔
      (b ≤ 1 → (μ₁ - μ₀) - (μHat₁ - μHat₀) ≤
          corrAdjEuclidDist ρTilde l₀ u₁ + (1 - b) * (condBias₀ μ₀ μHat₀ - l₀)) ∧
        (1 ≤ b → (μ₁ - μ₀) - (μHat₁ - μHat₀) ≤
          corrAdjEuclidDist ρTilde l₀ u₁ + (1 - 1 / b) * (condBias₁ μ₁ μHat₁ - u₁)) := by rfl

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

private lemma cond_cwUpper_ge_arm_of_pearsonCorr_eq_one {μ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ] {ρTilde μHat₀ μHat₁ l₀ u₁ : ℝ}
    (h1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 μ) (h2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 μ)
    (hcorr : pearsonCorr Prod.fst Prod.snd μ = 1)
    (hbias : SmallBiasAt ρTilde
      (√Var[(Prod.snd : ℝ × ℝ → ℝ); μ] / √Var[(Prod.fst : ℝ × ℝ → ℝ); μ])
      (∫ q, q.1 ∂μ) (∫ q, q.2 ∂μ) μHat₀ μHat₁ l₀ u₁) :
    let b := √Var[(Prod.snd : ℝ × ℝ → ℝ); μ] / √Var[(Prod.fst : ℝ × ℝ → ℝ); μ]
    (b ≤ 1 → μ.real {p | μHat₀ - l₀ ≤ p.1} ≤
        μ.real {p | p.2 - p.1 ≤ cwUpper ρTilde (μHat₁ - μHat₀) l₀ u₁}) ∧
      (1 ≤ b → μ.real {p | p.2 ≤ μHat₁ + u₁} ≤
        μ.real {p | p.2 - p.1 ≤ cwUpper ρTilde (μHat₁ - μHat₀) l₀ u₁}) := by
  set μ₀ := ∫ q, q.1 ∂μ
  set μ₁ := ∫ q, q.2 ∂μ
  set b := √Var[(Prod.snd : ℝ × ℝ → ℝ); μ] / √Var[(Prod.fst : ℝ × ℝ → ℝ); μ]
  obtain ⟨_, _, hb_pos, hae⟩ := centered_ae_eq_of_pearsonCorr_eq_one h1 h2 hcorr
  constructor
  · intro hb_le
    have hsb := hbias.1 hb_le; rw [condBias₀_apply] at hsb
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hae] with p hp hmem
    change μHat₀ - l₀ ≤ p.1 at hmem
    show p.2 - p.1 ≤ cwUpper ρTilde (μHat₁ - μHat₀) l₀ u₁
    rw [cwUpper_eq]
    have hterm : (1 - b) * (μHat₀ - l₀ - μ₀) ≤ (1 - b) * (p.1 - μ₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · intro hb_ge
    have hsb := hbias.2 hb_ge; rw [condBias₁_apply] at hsb
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hae] with p hp hmem
    change p.2 ≤ μHat₁ + u₁ at hmem
    show p.2 - p.1 ≤ cwUpper ρTilde (μHat₁ - μHat₀) l₀ u₁
    rw [cwUpper_eq]
    have hp1 : p.1 - μ₀ = (1 / b) * (p.2 - μ₁) := by
      have hb_ne : b ≠ 0 := hb_pos.ne'
      field_simp [hb_ne]; linarith
    have hcoeff : 0 ≤ 1 - 1 / b := by
      have : 1 / b ≤ 1 := (div_le_one hb_pos).mpr hb_ge
      linarith
    have hterm : (1 - 1 / b) * (p.2 - μ₁) ≤ (1 - 1 / b) * (μHat₁ + u₁ - μ₁) :=
      mul_le_mul_of_nonneg_left (by linarith) hcoeff
    linarith

private lemma measurableSet_cwUpper_region {μHat₀ μHat₁ l₀ u₁ : α → ℝ} (ρTilde : ℝ)
    (hμHat₀ : Measurable μHat₀) (hμHat₁ : Measurable μHat₁)
    (hl₀ : Measurable l₀) (hu₁ : Measurable u₁) :
    MeasurableSet {z : α × (ℝ × ℝ) |
      z.2.2 - z.2.1 ≤ cwUpper ρTilde (μHat₁ z.1 - μHat₀ z.1) (l₀ z.1) (u₁ z.1)} := by
  have hrhs : Measurable (fun z : α × (ℝ × ℝ) ↦
      cwUpper ρTilde (μHat₁ z.1 - μHat₀ z.1) (l₀ z.1) (u₁ z.1)) := by
    simp_rw [cwUpper_eq, corrAdjEuclidDist_apply]
    exact ((hμHat₁.sub hμHat₀).comp measurable_fst).add
      ((((hl₀.comp measurable_fst).pow_const 2).add ((hu₁.comp measurable_fst).pow_const 2)).sub
        ((measurable_const.mul (hl₀.comp measurable_fst)).mul (hu₁.comp measurable_fst))).sqrt
  exact measurableSet_le
    ((measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd)) hrhs

end BestCaseDefs

/-! ### 2. Best-Case Theorem ($\rho = 1$) and Conditional Companion -/

section RhoOneTheorem

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- **Conditional validity at $\rho(x) = 1$ (`sections/Appendix_B_theory.tex:71-78`)**:
at any covariate `x` where `crossWorldCorr P X Y₀ Y₁ x = 1`, conditional coverages are at least
`q` (in particular `q = 9 / 10`), and the repaired small-bias condition `SmallBiasAt` holds,
the $CW(\tilde\rho)$ upper bound achieves conditional coverage at least `q` regardless of whether
$b_x \le 1$ or $b_x \ge 1$. -/
theorem rho_1_cond_validity (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α)
    (Y₀ Y₁ : Ω → ℝ) (x : α) {ρTilde μHat₀ μHat₁ l₀ u₁ q : ℝ}
    (h1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x))
    (h2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x))
    (hcorr : crossWorldCorr P X Y₀ Y₁ x = 1)
    (hcov₀ : q ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ - l₀ ≤ p.1})
    (hcov₁ : q ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ + u₁})
    (hbias : SmallBiasAt ρTilde (condSdRatio P X Y₀ Y₁ x)
      (∫ p, p.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
      (∫ p, p.2 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x) μHat₀ μHat₁ l₀ u₁) :
    q ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real
      {p | p.2 - p.1 ≤ cwUpper ρTilde (μHat₁ - μHat₀) l₀ u₁} := by
  rw [crossWorldCorr_apply] at hcorr; rw [condSdRatio_apply] at hbias
  obtain ⟨hle, hge⟩ := cond_cwUpper_ge_arm_of_pearsonCorr_eq_one h1 h2 hcorr hbias
  rcases le_total
      (√Var[(Prod.snd : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] /
        √Var[(Prod.fst : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x]) 1 with
    hb | hb
  · exact hcov₀.trans (hle hb)
  · exact hcov₁.trans (hge hb)

private lemma memLp_condDistrib_fst_snd {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y₀ Y₁ : Ω → ℝ} (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hY₀_lp : MemLp Y₀ 2 P) (hY₁_lp : MemLp Y₁ 2 P) :
    ∀ᵐ x ∂P.map X,
      MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x) ∧
        MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x) := by
  have hY : AEMeasurable (fun ω ↦ (Y₀ ω, Y₁ ω)) P := (hY₀.prodMk hY₁).aemeasurable
  have hsq0 : Integrable (fun z : α × (ℝ × ℝ) ↦ z.2.1 ^ 2)
      (P.map fun ω ↦ (X ω, (Y₀ ω, Y₁ ω))) :=
    (integrable_map_measure
      (((measurable_fst.comp measurable_snd).pow_const 2).aestronglyMeasurable)
      (hX.aemeasurable.prodMk hY)).mpr hY₀_lp.integrable_sq
  have hsq1 : Integrable (fun z : α × (ℝ × ℝ) ↦ z.2.2 ^ 2)
      (P.map fun ω ↦ (X ω, (Y₀ ω, Y₁ ω))) :=
    (integrable_map_measure
      (((measurable_snd.comp measurable_snd).pow_const 2).aestronglyMeasurable)
      (hX.aemeasurable.prodMk hY)).mpr hY₁_lp.integrable_sq
  filter_upwards [hsq0.condDistrib_ae_map hX.aemeasurable hY,
    hsq1.condDistrib_ae_map hX.aemeasurable hY] with x hx0 hx1
  exact ⟨(memLp_two_iff_integrable_sq measurable_fst.aestronglyMeasurable).mpr hx0,
    (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr hx1⟩

/-- **Theorem 5 (`rho_1_theorem`, uniform $b_x \le 1$ regime)**: when $\rho(x) = 1$,
$b_x \le 1$, and `SmallBiasAt` hold a.e., marginal validity of $\hat\mu_0 - l_0$ at level `q`
implies marginal validity of $CW(\tilde\rho)$ at level `q`. -/
theorem rho_1_theorem_of_le_one {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y₀ Y₁ : Ω → ℝ} {μHat₀ μHat₁ l₀ u₁ : α → ℝ} {ρTilde q : ℝ}
    (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hμHat₀ : Measurable μHat₀) (hμHat₁ : Measurable μHat₁)
    (hl₀ : Measurable l₀) (hu₁ : Measurable u₁)
    (hY₀_lp : MemLp Y₀ 2 P) (hY₁_lp : MemLp Y₁ 2 P)
    (hcorr : ∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = 1)
    (hcov₀ : q ≤ P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω})
    (hbias : ∀ᵐ x ∂P.map X, SmallBiasAt ρTilde (condSdRatio P X Y₀ Y₁ x)
      (∫ p, p.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
      (∫ p, p.2 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
      (μHat₀ x) (μHat₁ x) (l₀ x) (u₁ x))
    (hb : ∀ᵐ x ∂P.map X, condSdRatio P X Y₀ Y₁ x ≤ 1) :
    q ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper ρTilde (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} := by
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX .univ, Set.preimage_univ, measure_univ]⟩
  let S₀ : Set (α × (ℝ × ℝ)) := {z | μHat₀ z.1 - l₀ z.1 ≤ z.2.1}
  have hS₀ : MeasurableSet S₀ :=
    measurableSet_le ((hμHat₀.sub hl₀).comp measurable_fst) (measurable_fst.comp measurable_snd)
  have hS_ite := measurableSet_cwUpper_region ρTilde hμHat₀ hμHat₁ hl₀ hu₁
  have hdis₀ := measureReal_eq_integral_condDistrib (P := P) hX.aemeasurable
    (hY₀.prodMk hY₁).aemeasurable hS₀
  have hdis_ite := measureReal_eq_integral_condDistrib (P := P) hX.aemeasurable
    (hY₀.prodMk hY₁).aemeasurable hS_ite
  change q ≤ P.real {ω | (X ω, (Y₀ ω, Y₁ ω)) ∈ S₀} at hcov₀
  rw [hcov₀ |> fun _ ↦ hdis₀] at hcov₀
  refine hcov₀.trans (le_trans (integral_mono_ae
    (integrable_kernel_measureReal (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P) hS₀)
    (integrable_kernel_measureReal (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P) hS_ite) ?_)
    hdis_ite.symm.le)
  filter_upwards [memLp_condDistrib_fst_snd hX hY₀ hY₁ hY₀_lp hY₁_lp, hcorr, hbias, hb]
    with x ⟨h1, h2⟩ hcx hbx hble
  rw [crossWorldCorr_apply] at hcx; rw [condSdRatio_apply] at hbx hble
  exact (cond_cwUpper_ge_arm_of_pearsonCorr_eq_one h1 h2 hcx hbx).1 hble

/-- **Theorem 5 (`rho_1_theorem`, uniform $1 \le b_x$ regime)**: when $\rho(x) = 1$,
$1 \le b_x$, and `SmallBiasAt` hold a.e., marginal validity of $\hat\mu_1 + u_1$ at level `q`
implies marginal validity of $CW(\tilde\rho)$ at level `q`. -/
theorem rho_1_theorem_of_one_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y₀ Y₁ : Ω → ℝ} {μHat₀ μHat₁ l₀ u₁ : α → ℝ} {ρTilde q : ℝ}
    (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hμHat₀ : Measurable μHat₀) (hμHat₁ : Measurable μHat₁)
    (hl₀ : Measurable l₀) (hu₁ : Measurable u₁)
    (hY₀_lp : MemLp Y₀ 2 P) (hY₁_lp : MemLp Y₁ 2 P)
    (hcorr : ∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = 1)
    (hcov₁ : q ≤ P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)})
    (hbias : ∀ᵐ x ∂P.map X, SmallBiasAt ρTilde (condSdRatio P X Y₀ Y₁ x)
      (∫ p, p.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
      (∫ p, p.2 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
      (μHat₀ x) (μHat₁ x) (l₀ x) (u₁ x))
    (hb : ∀ᵐ x ∂P.map X, 1 ≤ condSdRatio P X Y₀ Y₁ x) :
    q ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper ρTilde (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} := by
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX .univ, Set.preimage_univ, measure_univ]⟩
  let S₁ : Set (α × (ℝ × ℝ)) := {z | z.2.2 ≤ μHat₁ z.1 + u₁ z.1}
  have hS₁ : MeasurableSet S₁ :=
    measurableSet_le (measurable_snd.comp measurable_snd) ((hμHat₁.add hu₁).comp measurable_fst)
  have hS_ite := measurableSet_cwUpper_region ρTilde hμHat₀ hμHat₁ hl₀ hu₁
  have hdis₁ := measureReal_eq_integral_condDistrib (P := P) hX.aemeasurable
    (hY₀.prodMk hY₁).aemeasurable hS₁
  have hdis_ite := measureReal_eq_integral_condDistrib (P := P) hX.aemeasurable
    (hY₀.prodMk hY₁).aemeasurable hS_ite
  change q ≤ P.real {ω | (X ω, (Y₀ ω, Y₁ ω)) ∈ S₁} at hcov₁
  rw [hdis₁] at hcov₁
  refine hcov₁.trans (le_trans (integral_mono_ae
    (integrable_kernel_measureReal (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P) hS₁)
    (integrable_kernel_measureReal (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P) hS_ite) ?_)
    hdis_ite.symm.le)
  filter_upwards [memLp_condDistrib_fst_snd hX hY₀ hY₁ hY₀_lp hY₁_lp, hcorr, hbias, hb]
    with x ⟨h1, h2⟩ hcx hbx hbge
  rw [crossWorldCorr_apply] at hcx; rw [condSdRatio_apply] at hbx hbge
  exact (cond_cwUpper_ge_arm_of_pearsonCorr_eq_one h1 h2 hcx hbx).2 hbge

/-- **Theorem 5 (`rho_1_theorem`, conditional-coverage regime)**: if both arm bounds satisfy
conditional coverage at least `q` a.e. alongside $\rho(x) = 1$ and `SmallBiasAt`, then
$CW(\tilde\rho)$ is marginally valid at level `q` even when $b_x$ crosses `1`. -/
theorem rho_1_theorem_of_cond_coverage {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y₀ Y₁ : Ω → ℝ} {μHat₀ μHat₁ l₀ u₁ : α → ℝ} {ρTilde q : ℝ}
    (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hμHat₀ : Measurable μHat₀) (hμHat₁ : Measurable μHat₁)
    (hl₀ : Measurable l₀) (hu₁ : Measurable u₁)
    (hY₀_lp : MemLp Y₀ 2 P) (hY₁_lp : MemLp Y₁ 2 P)
    (hcorr : ∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = 1)
    (hbias : ∀ᵐ x ∂P.map X, SmallBiasAt ρTilde (condSdRatio P X Y₀ Y₁ x)
      (∫ p, p.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
      (∫ p, p.2 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
      (μHat₀ x) (μHat₁ x) (l₀ x) (u₁ x))
    (hcond : ∀ᵐ x ∂P.map X,
      q ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ x - l₀ x ≤ p.1} ∧
        q ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x}) :
    q ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper ρTilde (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} := by
  refine marginal_coverage_of_cond_coverage hX.aemeasurable hY₀.aemeasurable hY₁.aemeasurable
    (measurableSet_cwUpper_region ρTilde hμHat₀ hμHat₁ hl₀ hu₁) ?_
  filter_upwards [memLp_condDistrib_fst_snd hX hY₀ hY₁ hY₀_lp hY₁_lp, hcorr, hbias, hcond]
    with x ⟨h1, h2⟩ hcx hbx ⟨hc₀, hc₁⟩
  exact rho_1_cond_validity P X Y₀ Y₁ x h1 h2 hcx hc₀ hc₁ hbx

/-- **Theorem 5 (`rho_1_theorem`, equal conditional coverage regime)**: if the two arms have
equal conditional coverage a.e. ($\phi_0(x) = \phi_1(x)$), marginal validity of the control arm
together with $\rho(x) = 1$ and `SmallBiasAt` yields marginal validity of $CW(\tilde\rho)$ even
when $b_x$ crosses `1`. -/
theorem rho_1_theorem_of_equal_coverage {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y₀ Y₁ : Ω → ℝ} {μHat₀ μHat₁ l₀ u₁ : α → ℝ} {ρTilde q : ℝ}
    (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hμHat₀ : Measurable μHat₀) (hμHat₁ : Measurable μHat₁)
    (hl₀ : Measurable l₀) (hu₁ : Measurable u₁)
    (hY₀_lp : MemLp Y₀ 2 P) (hY₁_lp : MemLp Y₁ 2 P)
    (hcorr : ∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = 1)
    (hcov₀ : q ≤ P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω})
    (hbias : ∀ᵐ x ∂P.map X, SmallBiasAt ρTilde (condSdRatio P X Y₀ Y₁ x)
      (∫ p, p.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
      (∫ p, p.2 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
      (μHat₀ x) (μHat₁ x) (l₀ x) (u₁ x))
    (heq : ∀ᵐ x ∂P.map X,
      (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ x - l₀ x ≤ p.1} =
        (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x}) :
    q ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper ρTilde (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} := by
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX .univ, Set.preimage_univ, measure_univ]⟩
  let S₀ : Set (α × (ℝ × ℝ)) := {z | μHat₀ z.1 - l₀ z.1 ≤ z.2.1}
  have hS₀ : MeasurableSet S₀ :=
    measurableSet_le ((hμHat₀.sub hl₀).comp measurable_fst) (measurable_fst.comp measurable_snd)
  have hS_ite := measurableSet_cwUpper_region ρTilde hμHat₀ hμHat₁ hl₀ hu₁
  have hdis₀ := measureReal_eq_integral_condDistrib (P := P) hX.aemeasurable
    (hY₀.prodMk hY₁).aemeasurable hS₀
  have hdis_ite := measureReal_eq_integral_condDistrib (P := P) hX.aemeasurable
    (hY₀.prodMk hY₁).aemeasurable hS_ite
  change q ≤ P.real {ω | (X ω, (Y₀ ω, Y₁ ω)) ∈ S₀} at hcov₀
  rw [hdis₀] at hcov₀
  refine hcov₀.trans (le_trans (integral_mono_ae
    (integrable_kernel_measureReal (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P) hS₀)
    (integrable_kernel_measureReal (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P) hS_ite) ?_)
    hdis_ite.symm.le)
  filter_upwards [memLp_condDistrib_fst_snd hX hY₀ hY₁ hY₀_lp hY₁_lp, hcorr, hbias, heq]
    with x ⟨h1, h2⟩ hcx hbx heqx
  rw [crossWorldCorr_apply] at hcx; rw [condSdRatio_apply] at hbx
  obtain ⟨hle, hge⟩ := cond_cwUpper_ge_arm_of_pearsonCorr_eq_one h1 h2 hcx hbx
  rcases le_total
      (√Var[(Prod.snd : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] /
        √Var[(Prod.fst : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x]) 1 with
    hb | hb
  · exact hle hb
  · exact heqx.le.trans (hge hb)

/-- **Unified Theorem 5 (`rho_1_theorem`, `sections/Appendix_B_theory.tex:50-67`)**:
when $\rho(x) = 1$, both arm bounds are marginally valid at level `9 / 10`, `SmallBiasAt` holds
a.e., and at least one of the four compatibility regimes holds ($b_x \le 1$ a.e., $1 \le b_x$ a.e.,
conditional coverage $\ge 9 / 10$ a.e., or equal conditional coverages $\phi_0 = \phi_1$ a.e.), the
$CW(\tilde\rho)$ upper bound achieves marginal coverage at least `9 / 10`. -/
theorem rho_1_theorem {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y₀ Y₁ : Ω → ℝ} {μHat₀ μHat₁ l₀ u₁ : α → ℝ} {ρTilde : ℝ}
    (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hμHat₀ : Measurable μHat₀) (hμHat₁ : Measurable μHat₁)
    (hl₀ : Measurable l₀) (hu₁ : Measurable u₁)
    (hY₀_lp : MemLp Y₀ 2 P) (hY₁_lp : MemLp Y₁ 2 P)
    (hcorr : ∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = 1)
    (hcov₀ : 9 / 10 ≤ P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω})
    (hcov₁ : 9 / 10 ≤ P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)})
    (hbias : ∀ᵐ x ∂P.map X, SmallBiasAt ρTilde (condSdRatio P X Y₀ Y₁ x)
      (∫ p, p.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
      (∫ p, p.2 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
      (μHat₀ x) (μHat₁ x) (l₀ x) (u₁ x))
    (hregime :
      (∀ᵐ x ∂P.map X, condSdRatio P X Y₀ Y₁ x ≤ 1) ∨
      (∀ᵐ x ∂P.map X, 1 ≤ condSdRatio P X Y₀ Y₁ x) ∨
      (∀ᵐ x ∂P.map X,
        9 / 10 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ x - l₀ x ≤ p.1} ∧
        9 / 10 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x}) ∨
      (∀ᵐ x ∂P.map X,
        (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ x - l₀ x ≤ p.1} =
          (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x})) :
    9 / 10 ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper ρTilde (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} := by
  rcases hregime with hle | hge | hcond | heq
  · exact rho_1_theorem_of_le_one hX hY₀ hY₁ hμHat₀ hμHat₁ hl₀ hu₁ hY₀_lp hY₁_lp hcorr
      hcov₀ hbias hle
  · exact rho_1_theorem_of_one_le hX hY₀ hY₁ hμHat₀ hμHat₁ hl₀ hu₁ hY₀_lp hY₁_lp hcorr
      hcov₁ hbias hge
  · exact rho_1_theorem_of_cond_coverage hX hY₀ hY₁ hμHat₀ hμHat₁ hl₀ hu₁ hY₀_lp hY₁_lp hcorr
      hbias hcond
  · exact rho_1_theorem_of_equal_coverage hX hY₀ hY₁ hμHat₀ hμHat₁ hl₀ hu₁ hY₀_lp hY₁_lp hcorr
      hcov₀ hbias heq

end RhoOneTheorem

end Papers.arxiv_2507_12581
