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

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2507_12581.Basic
public import TauCeti.Probability.Quantile

/-!
# Worst-Case Cross-World Correlation ($\rho = -1$) Coverage Guarantees

Formalization of Theorem 4 (`Theorem_sum`) and its supporting affine and quantile-convexity lemmas
(`lemma_about_rho_pm1`, `lemma_number_46`) from Appendix B of Bodik, Huang, and Yu
(`arXiv:2507.12581v2`). Companion counterexamples, tightness constructions, and Example 1
(`example_for_ultra_tighness`) are formalized in `Papers.arxiv_2507_12581.WorstCaseTightness`.

## Main declarations

* `Papers.arxiv_2507_12581.pearsonCorr_eq_one_iff_exists_affine`,
  `Papers.arxiv_2507_12581.crossWorldCorr_eq_neg_one_iff`,
  `Papers.arxiv_2507_12581.crossWorldCorr_eq_one_iff`,
  `Papers.arxiv_2507_12581.crossWorldCorr_eq_neg_one_slope`,
  `Papers.arxiv_2507_12581.crossWorldCorr_eq_one_slope`: affine characterizations and explicit
  conditional standard-deviation ratio slopes at $\rho(x) = \pm 1$.
* `Papers.arxiv_2507_12581.min_le_measureReal_add_le_of_affine_nonneg`,
  `Papers.arxiv_2507_12581.measureReal_add_le_of_affine_neg_cases`,
  `Papers.arxiv_2507_12581.min_le_measureReal_add_le_of_affine`,
  `Papers.arxiv_2507_12581.measureReal_add_le_of_affine`: full-generality affine sum-coverage
  inequalities (`lemma_about_rho_pm1`).
* `Papers.arxiv_2507_12581.quantile_map_affine_pos`,
  `Papers.arxiv_2507_12581.measureReal_add_le_quantile_of_convexOn_set`,
  `Papers.arxiv_2507_12581.measureReal_add_le_quantile_of_convexOn`: positive affine equivariance
  of `Measure.quantile` and Jensen sum-coverage bound (`lemma_number_46`).
* `Papers.arxiv_2507_12581.cond_coverage_cwUpper_neg_one`,
  `Papers.arxiv_2507_12581.theorem_sum_cond_coverage`,
  `Papers.arxiv_2507_12581.theorem_sum_similarity`,
  `Papers.arxiv_2507_12581.theorem_sum_naive`,
  `Papers.arxiv_2507_12581.theorem_sum_convex_quantile`,
  `Papers.arxiv_2507_12581.theorem_sum_pos_one_cond_coverage`,
  `Papers.arxiv_2507_12581.theorem_sum_pos_one_uniform_sd_ratio`: Theorem 4 Conditions 1–5.

## Source correspondence

* `sections/Theorem_sum.tex:66` (`Fact`) & `lemma_about_rho_pm1`
  (`sections/Theorem_sum.tex:120-134`): `pearsonCorr_eq_one_iff_exists_affine`,
  `crossWorldCorr_eq_neg_one_iff`, `crossWorldCorr_eq_one_iff`, `measureReal_add_le_of_affine`.
* `lemma_number_46` (`sections/Theorem_sum.tex:137-153`): `quantile_map_affine_pos`,
  `measureReal_add_le_quantile_of_convexOn`.
* Theorem 4 / `Theorem_sum` (`sections/Appendix_B_theory.tex:7-39, 71-78`,
  `sections/Theorem_sum.tex:1-88`): `cond_coverage_cwUpper_neg_one`, `theorem_sum_cond_coverage`,
  `theorem_sum_similarity`, `theorem_sum_naive`, `theorem_sum_convex_quantile`,
  `theorem_sum_pos_one_cond_coverage`, `theorem_sum_pos_one_uniform_sd_ratio`.

## Formalization notes

* `lemma_number_46` (`sections/Theorem_sum.tex:137-142`): states convexity of $Q_X$ on the open
  interval $(\beta_0, \beta_1)$, which fails for discontinuous quantiles (e.g. a two-point law
  constant on $(\beta_0, \beta_1)$ with a jump at $\beta_0$);
  `measureReal_add_le_quantile_of_convexOn` repairs this to the closed interval $[\beta_0, \beta_1]$
  (`Set.Icc β₀ β₁`).
* Theorem 4, Bullet 4 (`sections/Appendix_B_theory.tex:28-32`, `sections/Theorem_sum.tex:33-37`):
  `theorem_sum_convex_quantile` requires constant conditional SD ratio `b > 0` across `x`,
  strictly positive coverage floor `0 < δ` (since `δ = 0` allows a positive-mass stratum with
  `φ₀ = 0` to drop marginal `CW(-1)` coverage below `9 / 10`), and convexity of the transformed
  quantile `(condDistrib (-Y₀) X P x).quantile` (`Ỹ₀ = -Y(0)` in `Theorem_sum.tex:33`, versus
  `Y(t)` in `Appendix_B_theory.tex:28`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2507_12581

/-! ### 1. Affine Characterization of $\rho = \pm 1$ and `lemma_about_rho_pm1` -/

section AffineCorrelation

private lemma variance_pos_and_memLp_of_pearsonCorr_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hcorr : pearsonCorr X Y μ ≠ 0) :
    0 < Var[X; μ] ∧ 0 < Var[Y; μ] ∧ MemLp X 2 μ ∧ MemLp Y 2 μ := by
  rw [pearsonCorr_def] at hcorr
  have hden : √Var[X; μ] * √Var[Y; μ] ≠ 0 := fun h0 ↦ hcorr (by rw [h0, div_zero])
  have hvX_ne : Var[X; μ] ≠ 0 := fun h0 ↦ by simp [h0] at hden
  have hvY_ne : Var[Y; μ] ≠ 0 := fun h0 ↦ by simp [h0] at hden
  exact ⟨(variance_nonneg X μ).lt_of_ne' hvX_ne, (variance_nonneg Y μ).lt_of_ne' hvY_ne,
    memLp_two_of_variance_ne_zero hX hvX_ne, memLp_two_of_variance_ne_zero hY hvY_ne⟩

/-- **Affine characterization of unit correlation (`sections/Theorem_sum.tex:66`, Fact)**:
for almost-everywhere strongly measurable random variables `X, Y` on a probability space,
`pearsonCorr X Y μ = 1` holds if and only if `X` has strictly positive variance and `Y` is a.s.
`a + b * X` with `b > 0`. -/
theorem pearsonCorr_eq_one_iff_exists_affine {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) :
    pearsonCorr X Y μ = 1 ↔ 0 < Var[X; μ] ∧ ∃ a : ℝ, ∃ b > 0, Y =ᵐ[μ] fun ω ↦ a + b * X ω := by
  constructor
  · intro h1
    obtain ⟨hvX, hvY, hX2, hY2⟩ :=
      variance_pos_and_memLp_of_pearsonCorr_ne_zero hX hY (by linarith)
    obtain ⟨b, hb, a, hae⟩ := (pearsonCorr_eq_one_iff hX2 hY2 hvX hvY).mp h1
    exact ⟨hvX, a, b, hb, hae.mono fun ω hω ↦ by dsimp only at hω ⊢; linarith⟩
  · rintro ⟨hvX, a, b, hb, hae⟩
    have hX2 : MemLp X 2 μ := memLp_two_of_variance_ne_zero hX hvX.ne'
    have hae' : Y =ᵐ[μ] fun ω ↦ b * X ω + a := hae.mono fun ω hω ↦ by dsimp only at hω ⊢; linarith
    have hY2 : MemLp Y 2 μ := ((hX2.const_mul b).add (memLp_const a)).ae_eq hae'.symm
    have hvY : 0 < Var[Y; μ] := by
      rw [variance_congr hae', variance_add_const (hX2.const_mul b).aestronglyMeasurable,
        variance_const_mul]; positivity
    exact (pearsonCorr_eq_one_iff hX2 hY2 hvX hvY).mpr ⟨b, hb, a, hae'⟩

private lemma pearsonCorr_eq_one_slope {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hY : AEStronglyMeasurable Y μ) (h1 : pearsonCorr X Y μ = 1) :
    0 < Var[X; μ] ∧ 0 < Var[Y; μ] ∧ 0 < √Var[Y; μ] / √Var[X; μ] ∧
      ∃ a : ℝ, Y =ᵐ[μ] fun ω ↦ a + (√Var[Y; μ] / √Var[X; μ]) * X ω := by
  obtain ⟨hvX, a, b', hb', hae⟩ := (pearsonCorr_eq_one_iff_exists_affine hX hY).mp h1
  have hX2 : MemLp X 2 μ := memLp_two_of_variance_ne_zero hX hvX.ne'
  have hae' : Y =ᵐ[μ] fun ω ↦ b' * X ω + a := hae.mono fun ω hω ↦ by dsimp only at hω ⊢; linarith
  have hvY_eq : Var[Y; μ] = b' ^ 2 * Var[X; μ] := by
    rw [variance_congr hae', variance_add_const (hX2.const_mul b').aestronglyMeasurable,
      variance_const_mul]
  have hvY : 0 < Var[Y; μ] := by rw [hvY_eq]; positivity
  have hb_eq : √Var[Y; μ] / √Var[X; μ] = b' := by
    rw [hvY_eq, Real.sqrt_mul (sq_nonneg b'), Real.sqrt_sq hb'.le,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hvX).ne']
  exact ⟨hvX, hvY, hb_eq ▸ hb', a, hb_eq ▸ hae⟩

/-- Conditional affine characterization of `crossWorldCorr P X Y₀ Y₁ x = -1`. -/
theorem crossWorldCorr_eq_neg_one_iff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (Y₀ Y₁ : Ω → ℝ) (x : α) :
    crossWorldCorr P X Y₀ Y₁ x = -1 ↔
      0 < Var[(Prod.fst : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] ∧
      ∃ a : ℝ, ∃ b > 0,
        (Prod.snd : ℝ × ℝ → ℝ) =ᵐ[condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x]
          fun p ↦ a + b * (-p.1) := by
  have hneg : crossWorldCorr P X Y₀ Y₁ x = -1 ↔
      pearsonCorr (-(Prod.fst : ℝ × ℝ → ℝ)) Prod.snd
        (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x) = 1 := by
    rw [crossWorldCorr_apply, pearsonCorr_neg_left]; constructor <;> intro h <;> linarith
  rw [hneg, pearsonCorr_eq_one_iff_exists_affine measurable_fst.neg.aestronglyMeasurable
    measurable_snd.aestronglyMeasurable, variance_neg]; rfl

/-- Conditional affine characterization of `crossWorldCorr P X Y₀ Y₁ x = 1`. -/
theorem crossWorldCorr_eq_one_iff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (Y₀ Y₁ : Ω → ℝ) (x : α) :
    crossWorldCorr P X Y₀ Y₁ x = 1 ↔
      0 < Var[(Prod.fst : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] ∧
      ∃ a : ℝ, ∃ b > 0,
        (Prod.snd : ℝ × ℝ → ℝ) =ᵐ[condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x]
          fun p ↦ a + b * p.1 := by
  rw [crossWorldCorr_apply]
  exact pearsonCorr_eq_one_iff_exists_affine measurable_fst.aestronglyMeasurable
    measurable_snd.aestronglyMeasurable

/-- Explicit slope extraction at `crossWorldCorr P X Y₀ Y₁ x = -1` in terms of the conditional
standard-deviation ratio `√Var[Y₁ | X = x] / √Var[Y₀ | X = x]`. -/
theorem crossWorldCorr_eq_neg_one_slope {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ} {x : α}
    (hρ : crossWorldCorr P X Y₀ Y₁ x = -1) :
    let μx := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
    let b := √Var[(Prod.snd : ℝ × ℝ → ℝ); μx] / √Var[(Prod.fst : ℝ × ℝ → ℝ); μx]
    0 < Var[(Prod.fst : ℝ × ℝ → ℝ); μx] ∧ 0 < Var[(Prod.snd : ℝ × ℝ → ℝ); μx] ∧ 0 < b ∧
      ∃ a : ℝ, (Prod.snd : ℝ × ℝ → ℝ) =ᵐ[μx] fun p ↦ a + b * (-p.1) := by
  have h1 : pearsonCorr (-(Prod.fst : ℝ × ℝ → ℝ)) Prod.snd
      (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x) = 1 := by
    rw [crossWorldCorr_apply] at hρ; rw [pearsonCorr_neg_left]; linarith
  simpa only [variance_neg, Pi.neg_apply] using pearsonCorr_eq_one_slope
    measurable_fst.neg.aestronglyMeasurable measurable_snd.aestronglyMeasurable h1

/-- Explicit slope extraction at `crossWorldCorr P X Y₀ Y₁ x = 1` in terms of the conditional
standard-deviation ratio `√Var[Y₁ | X = x] / √Var[Y₀ | X = x]`. -/
theorem crossWorldCorr_eq_one_slope {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ} {x : α}
    (hρ : crossWorldCorr P X Y₀ Y₁ x = 1) :
    let μx := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
    let b := √Var[(Prod.snd : ℝ × ℝ → ℝ); μx] / √Var[(Prod.fst : ℝ × ℝ → ℝ); μx]
    0 < Var[(Prod.fst : ℝ × ℝ → ℝ); μx] ∧ 0 < Var[(Prod.snd : ℝ × ℝ → ℝ); μx] ∧ 0 < b ∧
      ∃ a : ℝ, (Prod.snd : ℝ × ℝ → ℝ) =ᵐ[μx] fun p ↦ a + b * p.1 := by
  rw [crossWorldCorr_apply] at hρ
  exact pearsonCorr_eq_one_slope measurable_fst.aestronglyMeasurable
    measurable_snd.aestronglyMeasurable hρ

private lemma measureReal_mono_ae_imp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t) :
    P.real s ≤ P.real t := by
  have hsub : s ⊆ t ∪ {ω | ¬ (ω ∈ s → ω ∈ t)} := fun ω hω ↦
    by_cases (fun ht : ω ∈ t ↦ Or.inl ht) (fun hnt ↦ Or.inr fun himp ↦ hnt (himp hω))
  refine ENNReal.toReal_mono (measure_ne_top P t) ((measure_mono hsub).trans ?_)
  exact (measure_union_le _ _).trans_eq (by rw [ae_iff.mp h, add_zero])

/-- Arbitrary-level sum coverage bound for nonnegatively affinely related random variables
(`sections/Theorem_sum.tex:52, 120-134`): when `Y =ᵐ[P] fun ω ↦ a + b * X ω` with `0 ≤ b`,
`min (P.real {ω | X ω ≤ qx}) (P.real {ω | Y ω ≤ qy}) ≤ P.real {ω | X ω + Y ω ≤ qx + qy}`. -/
theorem min_le_measureReal_add_le_of_affine_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ} {a b qx qy : ℝ} (hb : 0 ≤ b)
    (hY : Y =ᵐ[P] fun ω ↦ a + b * X ω) :
    min (P.real {ω | X ω ≤ qx}) (P.real {ω | Y ω ≤ qy}) ≤
      P.real {ω | X ω + Y ω ≤ qx + qy} := by
  rcases le_or_gt (a + b * qx) qy with hcmp | hcmp
  · refine (min_le_left _ _).trans (measureReal_mono_ae_imp (hY.mono fun ω hω hx ↦ ?_))
    change X ω ≤ qx at hx; change Y ω = a + b * X ω at hω; change X ω + Y ω ≤ qx + qy
    linarith [mul_le_mul_of_nonneg_left hx hb]
  · refine (min_le_right _ _).trans (measureReal_mono_ae_imp (hY.mono fun ω hω hy ↦ ?_))
    change Y ω ≤ qy at hy; change Y ω = a + b * X ω at hω; change X ω + Y ω ≤ qx + qy
    rcases lt_or_ge (X ω) qx with hlt | hge
    · linarith
    · exfalso; linarith [mul_le_mul_of_nonneg_left hge hb]

private lemma nonempty_inter_of_one_lt_add_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s t e : Set Ω}
    (hs : NullMeasurableSet s P) (he : P eᶜ = 0) (hsum : 1 < P.real s + P.real t) :
    (s ∩ t ∩ e).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsub : s ∩ t ⊆ eᶜ := fun ω ⟨hωs, hωt⟩ hωe ↦
    Set.eq_empty_iff_forall_notMem.mp hemp ω ⟨⟨hωs, hωt⟩, hωe⟩
  have hinter0 : P.real (s ∩ t) = 0 := by
    rw [measureReal_def, measure_mono_null hsub he, ENNReal.toReal_zero]
  linarith [measureReal_union_add_inter₀' (μ := P) hs (t := t),
    measureReal_le_one (μ := P) (s := s ∪ t)]

/-- Directional sum-coverage bounds for negatively affinely related random variables when total
tail coverage exceeds `1`. -/
theorem measureReal_add_le_of_affine_neg_cases {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {a b qx qy : ℝ}
    (hX : AEMeasurable X P) (hb : b < 0) (hY : Y =ᵐ[P] fun ω ↦ a + b * X ω)
    (hsum : 1 < P.real {ω | X ω ≤ qx} + P.real {ω | Y ω ≤ qy}) :
    (-1 ≤ b → P.real {ω | X ω ≤ qx} ≤ P.real {ω | X ω + Y ω ≤ qx + qy}) ∧
    (b ≤ -1 → P.real {ω | Y ω ≤ qy} ≤ P.real {ω | X ω + Y ω ≤ qx + qy}) := by
  obtain ⟨ω₀, ⟨hx₀, hy₀⟩, he₀⟩ := nonempty_inter_of_one_lt_add_measureReal
    (e := {ω | Y ω = a + b * X ω}) (hX.nullMeasurable measurableSet_Iic) (ae_iff.mp hY) hsum
  change X ω₀ ≤ qx at hx₀; change Y ω₀ ≤ qy at hy₀; change Y ω₀ = a + b * X ω₀ at he₀
  constructor
  · intro hb1
    refine measureReal_mono_ae_imp (hY.mono fun ω hω hx ↦ ?_)
    change X ω ≤ qx at hx; change X ω + Y ω ≤ qx + qy
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + b) (by linarith : 0 ≤ qx - X ω),
      mul_nonneg (by linarith : 0 ≤ -b) (by linarith : 0 ≤ qx - X ω₀)]
  · intro hb1
    refine measureReal_mono_ae_imp (hY.mono fun ω hω hy ↦ ?_)
    change Y ω ≤ qy at hy; change X ω + Y ω ≤ qx + qy
    have hpos : 0 ≤ (-b) * ((qx + qy) - (X ω + Y ω)) := calc
      0 ≤ (-(1 + b)) * (qy - (a + b * X ω)) + ((-b) * (qx - X ω₀) + (qy - (a + b * X ω₀))) := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ -(1 + b)) (by linarith : 0 ≤ qy - (a + b * X ω)),
          mul_nonneg (by linarith : 0 ≤ -b) (by linarith : 0 ≤ qx - X ω₀)]
      _ = (-b) * ((qx + qy) - (X ω + Y ω)) := by rw [hω]; ring
    nlinarith

/-- General sum-coverage bound for any affine relationship `Y =ᵐ[P] fun ω ↦ a + b * X ω`
(`a, b : ℝ` arbitrary) whenever `1 < P.real {ω | X ω ≤ qx} + P.real {ω | Y ω ≤ qy}`. -/
theorem min_le_measureReal_add_le_of_affine {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {a b qx qy : ℝ}
    (hX : AEMeasurable X P) (hY : Y =ᵐ[P] fun ω ↦ a + b * X ω)
    (hsum : 1 < P.real {ω | X ω ≤ qx} + P.real {ω | Y ω ≤ qy}) :
    min (P.real {ω | X ω ≤ qx}) (P.real {ω | Y ω ≤ qy}) ≤
      P.real {ω | X ω + Y ω ≤ qx + qy} := by
  rcases le_or_gt 0 b with hb | hb
  · exact min_le_measureReal_add_le_of_affine_nonneg hb hY
  · obtain ⟨h1, h2⟩ := measureReal_add_le_of_affine_neg_cases hX hb hY hsum
    rcases le_total (-1) b with hb1 | hb1
    · exact (min_le_left _ _).trans (h1 hb1)
    · exact (min_le_right _ _).trans (h2 hb1)

/-- **`lemma_about_rho_pm1` (`sections/Theorem_sum.tex:120-122`)**: for any probability measure `P`
and random variables `X, Y` satisfying `Y =ᵐ[P] fun ω ↦ a + b * X ω` for arbitrary `a, b : ℝ`,
if `9 / 10 ≤ P.real {ω | X ω ≤ qx}` and `9 / 10 ≤ P.real {ω | Y ω ≤ qy}`, then
`9 / 10 ≤ P.real {ω | X ω + Y ω ≤ qx + qy}`. -/
theorem measureReal_add_le_of_affine {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {a b qx qy : ℝ}
    (hX : AEMeasurable X P) (hY : Y =ᵐ[P] fun ω ↦ a + b * X ω)
    (hx : 9 / 10 ≤ P.real {ω | X ω ≤ qx}) (hy : 9 / 10 ≤ P.real {ω | Y ω ≤ qy}) :
    9 / 10 ≤ P.real {ω | X ω + Y ω ≤ qx + qy} :=
  (le_min hx hy).trans (min_le_measureReal_add_le_of_affine hX hY (by linarith))

end AffineCorrelation

/-! ### 2. Affine Equivariance of Quantiles and `lemma_number_46` -/

section QuantileConvexity

/-- Positive affine equivariance of `Measure.quantile`: if `Y =ᵐ[P] fun ω ↦ a + b * X ω` with
`0 < b`, then `(P.map Y).quantile u = a + b * (P.map X).quantile u` for all `u ∈ Set.Ioo 0 1`. -/
theorem quantile_map_affine_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {a b u : ℝ} (hX : AEMeasurable X P) (hb : 0 < b)
    (hY : Y =ᵐ[P] fun ω ↦ a + b * X ω) (hu : u ∈ Set.Ioo 0 1) :
    (P.map Y).quantile u = a + b * (P.map X).quantile u := by
  have hYm : AEMeasurable Y P := ((hX.const_mul b).const_add a).congr hY.symm
  have hcdf : ∀ y : ℝ, cdf (P.map Y) y = cdf (P.map X) ((y - a) / b) := fun y ↦ by
    rw [Measure.cdf_map P Y hYm y, Measure.cdf_map P X hX ((y - a) / b)]
    refine le_antisymm
      (measureReal_mono_ae_imp (hY.mono fun ω hω hy ↦ (le_div_iff₀ hb).mpr (by
        change Y ω ≤ y at hy; linarith)))
      (measureReal_mono_ae_imp (hY.mono fun ω hω hx ↦ by
        have hbx := (le_div_iff₀ hb).mp hx; change Y ω ≤ y; linarith))
  have hle_iff : ∀ y : ℝ, (P.map Y).quantile u ≤ y ↔ a + b * (P.map X).quantile u ≤ y := fun y ↦ by
    rw [Measure.quantile_le_iff (P.map Y) hu.1 hu.2, hcdf y,
      ← Measure.quantile_le_iff (P.map X) hu.1 hu.2, le_div_iff₀ hb]
    constructor <;> intro h <;> linarith
  exact le_antisymm ((hle_iff _).mpr le_rfl) ((hle_iff _).mp le_rfl)

/-- Unordered convex-set form of `lemma_number_46`: if `(P.map X).quantile` is convex on a set
`s ⊆ Set.Ioo 0 1` containing `β₀` and `β₁`, and `Y =ᵐ[P] fun ω ↦ a + b * X ω` with `0 < b`, then
`(β₀ + b * β₁) / (1 + b) ≤ P.real {ω | X ω + Y ω ≤ (P.map X).quantile β₀ + (P.map Y).quantile β₁}`.
-/
theorem measureReal_add_le_quantile_of_convexOn_set {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {a b β₀ β₁ : ℝ} {s : Set ℝ}
    (hX : AEMeasurable X P) (hb : 0 < b) (hY : Y =ᵐ[P] fun ω ↦ a + b * X ω)
    (hs : s ⊆ Set.Ioo 0 1) (hβ₀ : β₀ ∈ s) (hβ₁ : β₁ ∈ s)
    (hconv : ConvexOn ℝ s (P.map X).quantile) :
    (β₀ + b * β₁) / (1 + b) ≤
      P.real {ω | X ω + Y ω ≤ (P.map X).quantile β₀ + (P.map Y).quantile β₁} := by
  set w₀ := 1 / (1 + b)
  set w₁ := b / (1 + b)
  have hw₀ : 0 ≤ w₀ := by positivity
  have hw₁ : 0 ≤ w₁ := by positivity
  have hw_sum : w₀ + w₁ = 1 := by dsimp only [w₀, w₁]; field_simp
  set β := w₀ * β₀ + w₁ * β₁
  have hβ_eq : β = (β₀ + b * β₁) / (1 + b) := by dsimp only [β, w₀, w₁]; ring
  have hβ_mem : β ∈ Set.Ioo 0 1 := hs (hconv.1 hβ₀ hβ₁ hw₀ hw₁ hw_sum)
  have hjensen : (P.map X).quantile β ≤
      w₀ * (P.map X).quantile β₀ + w₁ * (P.map X).quantile β₁ :=
    hconv.2 hβ₀ hβ₁ hw₀ hw₁ hw_sum
  have hQY := quantile_map_affine_pos hX hb hY (hs hβ₁)
  have hcdf_le : β ≤ P.real {ω | X ω ≤ (P.map X).quantile β} := by
    have h1 := Measure.le_cdf_quantile (P.map X) hβ_mem.2
    rwa [Measure.cdf_map P X hX] at h1
  rw [← hβ_eq]
  refine hcdf_le.trans (measureReal_mono_ae_imp (hY.mono fun ω hω hx ↦ ?_))
  change X ω ≤ (P.map X).quantile β at hx
  change Y ω = a + b * X ω at hω
  change X ω + Y ω ≤ (P.map X).quantile β₀ + (P.map Y).quantile β₁
  have h1 : (1 + b) * (w₀ * (P.map X).quantile β₀ + w₁ * (P.map X).quantile β₁) =
      (P.map X).quantile β₀ + b * (P.map X).quantile β₁ := by dsimp only [w₀, w₁]; field_simp
  nlinarith [hx, hjensen, h1, hω, hQY]

/-- **`lemma_number_46` (`sections/Theorem_sum.tex:137-153`), repaired**: if
`Y =ᵐ[P] fun ω ↦ a + b * X ω` with `0 < b`, `0 < β₀`, `β₀ ≤ β₁`, `β₁ < 1`, and
`(P.map X).quantile` is convex on the closed interval `Set.Icc β₀ β₁` (repairing the source's
open-interval `(β₀, β₁)` hypothesis, which fails for discontinuous quantiles), then
`(β₀ + b * β₁) / (1 + b) ≤ P.real {ω | X ω + Y ω ≤ (P.map X).quantile β₀ + (P.map Y).quantile β₁}`.
-/
theorem measureReal_add_le_quantile_of_convexOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {a b β₀ β₁ : ℝ}
    (hX : AEMeasurable X P) (hb : 0 < b) (hβ₀ : 0 < β₀) (hβ₀₁ : β₀ ≤ β₁) (hβ₁ : β₁ < 1)
    (hY : Y =ᵐ[P] fun ω ↦ a + b * X ω)
    (hconv : ConvexOn ℝ (Set.Icc β₀ β₁) (P.map X).quantile) :
    (β₀ + b * β₁) / (1 + b) ≤
      P.real {ω | X ω + Y ω ≤ (P.map X).quantile β₀ + (P.map Y).quantile β₁} :=
  measureReal_add_le_quantile_of_convexOn_set (s := Set.Icc β₀ β₁) hX hb hY
    (fun _ hu ↦ ⟨hβ₀.trans_le hu.1, hu.2.trans_lt hβ₁⟩)
    (left_mem_Icc.mpr hβ₀₁) (right_mem_Icc.mpr hβ₀₁) hconv

end QuantileConvexity

/-! ### 3. Theorem 4 (`Theorem_sum`): Worst-Case and Aligned Coverage Guarantees -/

section TheoremSum

private lemma condDistrib_bridge_ae {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    (hX : AEMeasurable X P) (hY₀ : AEMeasurable Y₀ P) (hY₁ : AEMeasurable Y₁ P) :
    ∀ᵐ x ∂P.map X,
      let μx := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
      (∀ c : ℝ, (condDistrib Y₀ X P x).real {y | c ≤ y} = μx.real {p | -p.1 ≤ -c}) ∧
      (∀ d : ℝ, (condDistrib Y₁ X P x).real {y | y ≤ d} = μx.real {p | p.2 ≤ d}) ∧
      Var[(id : ℝ → ℝ); condDistrib Y₀ X P x] = Var[(Prod.fst : ℝ × ℝ → ℝ); μx] ∧
      Var[(id : ℝ → ℝ); condDistrib Y₁ X P x] = Var[(Prod.snd : ℝ × ℝ → ℝ); μx] ∧
      condDistrib (-Y₀) X P x = μx.map (fun p ↦ -p.1) := by
  have h0 : condDistrib Y₀ X P =ᵐ[P.map X]
      (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P).map Prod.fst :=
    condDistrib_comp hX (hY₀.prodMk hY₁) measurable_fst
  have h0n : condDistrib (-Y₀) X P =ᵐ[P.map X]
      (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P).map (fun p : ℝ × ℝ ↦ -p.1) := by
    change condDistrib ((fun p : ℝ × ℝ ↦ -p.1) ∘ fun ω ↦ (Y₀ ω, Y₁ ω)) X P =ᵐ[P.map X] _
    exact condDistrib_comp hX (hY₀.prodMk hY₁) (measurable_neg.comp measurable_fst)
  have h1 : condDistrib Y₁ X P =ᵐ[P.map X]
      (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P).map Prod.snd :=
    condDistrib_comp hX (hY₀.prodMk hY₁) measurable_snd
  filter_upwards [h0, h0n, h1] with x hx0 hx0n hx1
  rw [Kernel.map_apply _ measurable_fst] at hx0
  rw [Kernel.map_apply _ measurable_snd] at hx1
  refine ⟨fun c ↦ ?_, fun d ↦ ?_, ?_, ?_,
    hx0n.trans (Kernel.map_apply _ (f := fun p : ℝ × ℝ ↦ -p.1) measurable_fst.neg x)⟩
  · rw [hx0, measureReal_def, Measure.map_apply measurable_fst (s := {y | c ≤ y}) measurableSet_Ici]
    congr 1; congr 1; ext p; simp only [Set.mem_preimage, Set.mem_ofPred]
    constructor <;> intro h <;> linarith
  · rw [hx1, measureReal_def, Measure.map_apply measurable_snd (s := {y | y ≤ d}) measurableSet_Iic]
    rfl
  · rw [hx0, variance_map aemeasurable_id measurable_fst.aemeasurable]; rfl
  · rw [hx1, variance_map aemeasurable_id measurable_snd.aemeasurable]; rfl

private lemma cwUpper_neg_one_event_eq {μHat₀ μHat₁ l₀ u₁ : ℝ} (hl₀ : 0 ≤ l₀) (hu₁ : 0 ≤ u₁) :
    {p : ℝ × ℝ | p.2 - p.1 ≤ cwUpper (-1) (μHat₁ - μHat₀) l₀ u₁} =
      {p : ℝ × ℝ | (-p.1) + p.2 ≤ -(μHat₀ - l₀) + (μHat₁ + u₁)} := by
  ext p
  simp only [Set.mem_ofPred, cwUpper_eq, corrAdjEuclidDist_neg_one (add_nonneg hl₀ hu₁)]
  constructor <;> intro h <;> linarith

private lemma measurableSet_cwUpper_event {α : Type*} [MeasurableSpace α]
    {μHat₀ μHat₁ l₀ u₁ : α → ℝ} (hμ₀ : Measurable μHat₀) (hμ₁ : Measurable μHat₁)
    (hl₀ : Measurable l₀) (hu₁ : Measurable u₁) :
    MeasurableSet {q : α × (ℝ × ℝ) |
      q.2.2 - q.2.1 ≤ cwUpper (-1) (μHat₁ q.1 - μHat₀ q.1) (l₀ q.1) (u₁ q.1)} := by
  simp_rw [cwUpper_eq, corrAdjEuclidDist_apply]
  exact measurableSet_le ((measurable_snd.comp measurable_snd).sub
    (measurable_fst.comp measurable_snd))
    (((hμ₁.sub hμ₀).comp measurable_fst).add
      ((((hl₀.comp measurable_fst).pow_const 2 |>.add
        ((hu₁.comp measurable_fst).pow_const 2)).sub
        (((measurable_const.mul (hl₀.comp measurable_fst)).mul
          (hu₁.comp measurable_fst)))).sqrt))

private lemma weighted_marginal_cwUpper_bound {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ : α → ℝ} {w₀ w₁ : ℝ}
    (hX : AEMeasurable X P) (hY₀ : AEMeasurable Y₀ P) (hY₁ : AEMeasurable Y₁ P)
    (hμ₀ : Measurable μHat₀) (hμ₁ : Measurable μHat₁) (hl₀_m : Measurable l₀)
    (hu₁_m : Measurable u₁) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw : w₀ + w₁ = 1)
    (hmarg₀ : 9 / 10 ≤ P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω})
    (hmarg₁ : 9 / 10 ≤ P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)})
    (hpt : ∀ᵐ x ∂P.map X,
      w₀ * (condDistrib Y₀ X P x).real {y | μHat₀ x - l₀ x ≤ y} +
        w₁ * (condDistrib Y₁ X P x).real {y | y ≤ μHat₁ x + u₁ x} ≤
      (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real
        {p | p.2 - p.1 ≤ cwUpper (-1) (μHat₁ x - μHat₀ x) (l₀ x) (u₁ x)}) :
    9 / 10 ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} := by
  let S₀ : Set (α × ℝ) := {q | μHat₀ q.1 - l₀ q.1 ≤ q.2}
  let S₁ : Set (α × ℝ) := {q | q.2 ≤ μHat₁ q.1 + u₁ q.1}
  let S : Set (α × (ℝ × ℝ)) :=
    {q | q.2.2 - q.2.1 ≤ cwUpper (-1) (μHat₁ q.1 - μHat₀ q.1) (l₀ q.1) (u₁ q.1)}
  have hS₀ : MeasurableSet S₀ :=
    measurableSet_le ((hμ₀.sub hl₀_m).comp measurable_fst) measurable_snd
  have hS₁ : MeasurableSet S₁ :=
    measurableSet_le measurable_snd ((hμ₁.add hu₁_m).comp measurable_fst)
  have hS : MeasurableSet S := measurableSet_cwUpper_event hμ₀ hμ₁ hl₀_m hu₁_m
  have hd₀ : P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω} =
      ∫ x, (condDistrib Y₀ X P x).real (Prod.mk x ⁻¹' S₀) ∂P.map X :=
    measureReal_eq_integral_condDistrib hX hY₀ hS₀
  have hd₁ : P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)} =
      ∫ x, (condDistrib Y₁ X P x).real (Prod.mk x ⁻¹' S₁) ∂P.map X :=
    measureReal_eq_integral_condDistrib hX hY₁ hS₁
  have hd : P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} =
      ∫ x, (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real (Prod.mk x ⁻¹' S) ∂P.map X :=
    measureReal_eq_integral_condDistrib hX (hY₀.prodMk hY₁) hS
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX .univ, Set.preimage_univ, measure_univ]⟩
  have hint₀ := integrable_kernel_measureReal (μ := P.map X) (condDistrib Y₀ X P) hS₀
  have hint₁ := integrable_kernel_measureReal (μ := P.map X) (condDistrib Y₁ X P) hS₁
  have hint := integrable_kernel_measureReal (μ := P.map X)
    (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P) hS
  have hint_w : Integrable (fun x ↦ w₀ * (condDistrib Y₀ X P x).real (Prod.mk x ⁻¹' S₀) +
      w₁ * (condDistrib Y₁ X P x).real (Prod.mk x ⁻¹' S₁)) (P.map X) :=
    (hint₀.const_mul w₀).add (hint₁.const_mul w₁)
  have hle := integral_mono_ae hint_w hint hpt
  rw [integral_add (hint₀.const_mul w₀) (hint₁.const_mul w₁), integral_const_mul,
    integral_const_mul, ← hd₀, ← hd₁, ← hd] at hle
  nlinarith [mul_le_mul_of_nonneg_left hmarg₀ hw₀, mul_le_mul_of_nonneg_left hmarg₁ hw₁]

/-- **Theorem 4, Condition 1 — Conditional Validity (`sections/Appendix_B_theory.tex:20-22, 71-78`,
`sections/Theorem_sum.tex:25-27, 50`)**: when `crossWorldCorr P X Y₀ Y₁ x = -1` and both marginal
prediction bounds achieve conditional coverage `≥ 9 / 10` for `P.map X`-a.e. `x`, the upper
$CW(-1)$ bound achieves conditional coverage `≥ 9 / 10` for `P.map X`-a.e. `x`. -/
theorem cond_coverage_cwUpper_neg_one {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ : α → ℝ} (hX : AEMeasurable X P) (hY₀ : AEMeasurable Y₀ P)
    (hY₁ : AEMeasurable Y₁ P) (hl₀ : ∀ x, 0 ≤ l₀ x) (hu₁ : ∀ x, 0 ≤ u₁ x)
    (hρ : ∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = -1)
    (hcond₀ : ∀ᵐ x ∂P.map X, 9 / 10 ≤ (condDistrib Y₀ X P x).real {y | μHat₀ x - l₀ x ≤ y})
    (hcond₁ : ∀ᵐ x ∂P.map X, 9 / 10 ≤ (condDistrib Y₁ X P x).real {y | y ≤ μHat₁ x + u₁ x}) :
    ∀ᵐ x ∂P.map X, 9 / 10 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real
      {p | p.2 - p.1 ≤ cwUpper (-1) (μHat₁ x - μHat₀ x) (l₀ x) (u₁ x)} := by
  filter_upwards [condDistrib_bridge_ae hX hY₀ hY₁, hρ, hcond₀, hcond₁]
    with x ⟨he0, he1, _, _, _⟩ hρx hc0 hc1
  obtain ⟨_, a, b, hb, hae⟩ := (crossWorldCorr_eq_neg_one_iff P X Y₀ Y₁ x).mp hρx
  rw [he0] at hc0; rw [he1] at hc1; rw [cwUpper_neg_one_event_eq (hl₀ x) (hu₁ x)]
  exact (le_min hc0 hc1).trans (min_le_measureReal_add_le_of_affine_nonneg hb.le hae)

/-- **Theorem 4, Bullet 1 (`sections/Appendix_B_theory.tex:20-22`,
`sections/Theorem_sum.tex:25-27, 50`)**: conditional validity of the separate bounds under
`crossWorldCorr = -1` a.e. implies marginal `9 / 10` validity of `cwUpper (-1)`. -/
theorem theorem_sum_cond_coverage {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ : α → ℝ} (hX : AEMeasurable X P) (hY₀ : AEMeasurable Y₀ P)
    (hY₁ : AEMeasurable Y₁ P) (hμ₀ : Measurable μHat₀) (hμ₁ : Measurable μHat₁)
    (hl₀_m : Measurable l₀) (hu₁_m : Measurable u₁) (hl₀ : ∀ x, 0 ≤ l₀ x) (hu₁ : ∀ x, 0 ≤ u₁ x)
    (hρ : ∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = -1)
    (hcond₀ : ∀ᵐ x ∂P.map X, 9 / 10 ≤ (condDistrib Y₀ X P x).real {y | μHat₀ x - l₀ x ≤ y})
    (hcond₁ : ∀ᵐ x ∂P.map X, 9 / 10 ≤ (condDistrib Y₁ X P x).real {y | y ≤ μHat₁ x + u₁ x}) :
    9 / 10 ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} :=
  marginal_coverage_of_cond_coverage hX hY₀ hY₁
    (measurableSet_cwUpper_event hμ₀ hμ₁ hl₀_m hu₁_m)
    (cond_coverage_cwUpper_neg_one hX hY₀ hY₁ hl₀ hu₁ hρ hcond₀ hcond₁)

/-- **Theorem 4, Bullet 2 — Similarity (`sections/Appendix_B_theory.tex:23-26`,
`sections/Theorem_sum.tex:28-31, 52-60`)**: under `crossWorldCorr = -1` a.e., marginal `9 / 10`
validity of the individual bounds, and equal conditional coverages `φ₀ x = φ₁ x` a.e.,
`cwUpper (-1)` achieves marginal coverage at least `9 / 10`. -/
theorem theorem_sum_similarity {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ : α → ℝ} (hX : AEMeasurable X P) (hY₀ : AEMeasurable Y₀ P)
    (hY₁ : AEMeasurable Y₁ P) (hμ₀ : Measurable μHat₀) (hμ₁ : Measurable μHat₁)
    (hl₀_m : Measurable l₀) (hu₁_m : Measurable u₁) (hl₀ : ∀ x, 0 ≤ l₀ x) (hu₁ : ∀ x, 0 ≤ u₁ x)
    (hρ : ∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = -1)
    (hmarg₀ : 9 / 10 ≤ P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω})
    (hmarg₁ : 9 / 10 ≤ P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)})
    (hsim : ∀ᵐ x ∂P.map X, (condDistrib Y₀ X P x).real {y | μHat₀ x - l₀ x ≤ y} =
      (condDistrib Y₁ X P x).real {y | y ≤ μHat₁ x + u₁ x}) :
    9 / 10 ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} := by
  refine weighted_marginal_cwUpper_bound hX hY₀ hY₁ hμ₀ hμ₁ hl₀_m hu₁_m
    (w₀ := 1 / 2) (w₁ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hmarg₀ hmarg₁ ?_
  filter_upwards [condDistrib_bridge_ae hX hY₀ hY₁, hρ, hsim] with x ⟨he0, he1, _, _, _⟩ hρx hsx
  obtain ⟨_, a, b, hb, hae⟩ := (crossWorldCorr_eq_neg_one_iff P X Y₀ Y₁ x).mp hρx
  have hmin := min_le_measureReal_add_le_of_affine_nonneg hb.le hae
    (qx := -(μHat₀ x - l₀ x)) (qy := μHat₁ x + u₁ x)
  rw [cwUpper_neg_one_event_eq (hl₀ x) (hu₁ x)]
  rw [← he0, ← he1, ← hsx, min_self] at hmin
  linarith

/-- **Theorem 4, Bullet 3 — Naive / Bonferroni (`sections/Appendix_B_theory.tex:27`,
`sections/Theorem_sum.tex:32, 62`)**: marginal `95 / 100` validity of the separate bounds implies
marginal `9 / 10` validity of `cwUpper (-1)` without any cross-world correlation assumption. -/
theorem theorem_sum_naive {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ : α → ℝ} (hX : AEMeasurable X P) (hY₀ : AEMeasurable Y₀ P)
    (hl₀_m : Measurable l₀) (hμ₀ : Measurable μHat₀) (hl₀ : ∀ x, 0 ≤ l₀ x) (hu₁ : ∀ x, 0 ≤ u₁ x)
    (hmarg₀ : 95 / 100 ≤ P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω})
    (hmarg₁ : 95 / 100 ≤ P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)}) :
    9 / 10 ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} := by
  let A := {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω}
  let B := {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)}
  have hA_nm : NullMeasurableSet A P := by
    have hsub : A = (fun ω ↦ Y₀ ω - (μHat₀ (X ω) - l₀ (X ω))) ⁻¹' Set.Ici 0 := by
      ext ω; simp only [A, Set.mem_ofPred, Set.mem_preimage, Set.mem_Ici]; constructor <;>
        intro h <;> linarith
    rw [hsub]
    exact (hY₀.sub ((hμ₀.sub hl₀_m).comp_aemeasurable hX)).nullMeasurable measurableSet_Ici
  have hinter : 9 / 10 ≤ P.real (A ∩ B) := by
    linarith [measureReal_union_add_inter₀' (μ := P) hA_nm (t := B),
      measureReal_le_one (μ := P) (s := A ∪ B)]
  refine hinter.trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω ⟨h0, h1⟩ ↦ ?_))
  change μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω at h0
  change Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω) at h1
  simp only [Set.mem_ofPred, cwUpper_eq, corrAdjEuclidDist_neg_one (add_nonneg (hl₀ _) (hu₁ _))]
  linarith

private lemma convex_tail_prob_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {a b δ qx qy : ℝ} (hX : AEMeasurable X P)
    (hb : 0 < b) (hδ : 0 < δ) (hY : Y =ᵐ[P] fun ω ↦ a + b * X ω)
    (hqx : δ ≤ P.real {ω | X ω ≤ qx}) (hqy : δ ≤ P.real {ω | Y ω ≤ qy})
    (hconv : ConvexOn ℝ (Set.Ico δ 1) (P.map X).quantile) :
    (P.real {ω | X ω ≤ qx} + b * P.real {ω | Y ω ≤ qy}) / (1 + b) ≤
      P.real {ω | X ω + Y ω ≤ qx + qy} := by
  set φ₀ := P.real {ω | X ω ≤ qx}
  set φ₁ := P.real {ω | Y ω ≤ qy}
  set M := P.real {ω | X ω + Y ω ≤ qx + qy}
  have hφ₀_le : φ₀ ≤ 1 := measureReal_le_one
  have hφ₁_le : φ₁ ≤ 1 := measureReal_le_one
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · have h0 : φ₀ = 1 := le_antisymm hφ₀_le (hδ1.trans hqx)
    have h1 : φ₁ = 1 := le_antisymm hφ₁_le (hδ1.trans hqy)
    have hmin := min_le_measureReal_add_le_of_affine_nonneg hb.le hY (qx := qx) (qy := qy)
    change min φ₀ φ₁ ≤ M at hmin
    rw [h0, h1, min_self] at hmin
    have hdiv : (φ₀ + b * φ₁) / (1 + b) = 1 := by rw [h0, h1]; field_simp
    linarith
  · by_contra hlt
    have hgt : M < (φ₀ + b * φ₁) / (1 + b) := lt_of_not_ge hlt
    set ε := ((φ₀ + b * φ₁) / (1 + b) - M) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    set β₀ := min φ₀ (max δ (1 - ε))
    set β₁ := min φ₁ (max δ (1 - ε))
    have hβ₀_mem : β₀ ∈ Set.Ico δ 1 := ⟨le_min hqx (le_max_left _ _),
      (min_le_right _ _).trans_lt (max_lt hδ1 (by linarith))⟩
    have hβ₁_mem : β₁ ∈ Set.Ico δ 1 := ⟨le_min hqy (le_max_left _ _),
      (min_le_right _ _).trans_lt (max_lt hδ1 (by linarith))⟩
    have hYm : AEMeasurable Y P := ((hX.const_mul b).const_add a).congr hY.symm
    have hQ₀ : (P.map X).quantile β₀ ≤ qx := by
      rw [Measure.quantile_le_iff (P.map X) (hδ.trans_le hβ₀_mem.1) hβ₀_mem.2,
        Measure.cdf_map P X hX qx]
      exact min_le_left _ _
    have hQ₁ : (P.map Y).quantile β₁ ≤ qy := by
      rw [Measure.quantile_le_iff (P.map Y) (hδ.trans_le hβ₁_mem.1) hβ₁_mem.2,
        Measure.cdf_map P Y hYm qy]
      exact min_le_left _ _
    have hj := measureReal_add_le_quantile_of_convexOn_set (s := Set.Ico δ 1) hX hb hY
      (fun _ hu ↦ ⟨hδ.trans_le hu.1, hu.2⟩) hβ₀_mem hβ₁_mem hconv
    have hM_ge : (β₀ + b * β₁) / (1 + b) ≤ M :=
      hj.trans (ENNReal.toReal_mono (measure_ne_top P _)
        (measure_mono fun ω hω ↦ by simp only [Set.mem_ofPred] at hω ⊢; linarith))
    have hβ₀_lb : φ₀ - ε ≤ β₀ := le_min (by linarith) ((by linarith : φ₀ - ε ≤ 1 - ε).trans
      (le_max_right _ _))
    have hβ₁_lb : φ₁ - ε ≤ β₁ := le_min (by linarith) ((by linarith : φ₁ - ε ≤ 1 - ε).trans
      (le_max_right _ _))
    have hcomb : (φ₀ + b * φ₁) / (1 + b) - ε ≤ (β₀ + b * β₁) / (1 + b) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + b)]
      have heq : ((φ₀ + b * φ₁) / (1 + b) - ε) * (1 + b) = (φ₀ - ε) + b * (φ₁ - ε) := by
        field_simp; ring
      rw [heq]
      nlinarith [mul_le_mul_of_nonneg_left hβ₁_lb hb.le]
    dsimp only [ε] at hcomb
    linarith

/-- **Theorem 4, Bullet 4 — Convex Quantile Tails, Repaired
(`sections/Appendix_B_theory.tex:28-32`, `sections/Theorem_sum.tex:33-37, 65-77`)**: under
`crossWorldCorr = -1` a.e., marginal `9 / 10` validity of the separate bounds, constant conditional
standard-deviation ratio `√Var[Y₁ | X = x] / √Var[Y₀ | X = x] = b > 0` a.e., conditional coverages
bounded below by `δ > 0` a.e., and convexity of `(condDistrib (-Y₀) X P x).quantile` on
`Set.Ico δ 1` a.e., `cwUpper (-1)` achieves marginal coverage at least `9 / 10`. -/
theorem theorem_sum_convex_quantile {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ : α → ℝ} {b δ : ℝ}
    (hX : AEMeasurable X P) (hY₀ : AEMeasurable Y₀ P) (hY₁ : AEMeasurable Y₁ P)
    (hμ₀ : Measurable μHat₀) (hμ₁ : Measurable μHat₁) (hl₀_m : Measurable l₀)
    (hu₁_m : Measurable u₁) (hl₀ : ∀ x, 0 ≤ l₀ x) (hu₁ : ∀ x, 0 ≤ u₁ x)
    (hb : 0 < b) (hδ : 0 < δ)
    (hρ : ∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = -1)
    (hsd : ∀ᵐ x ∂P.map X,
      √Var[(id : ℝ → ℝ); condDistrib Y₁ X P x] / √Var[(id : ℝ → ℝ); condDistrib Y₀ X P x] = b)
    (hmarg₀ : 9 / 10 ≤ P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω})
    (hmarg₁ : 9 / 10 ≤ P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)})
    (hδ₀ : ∀ᵐ x ∂P.map X, δ ≤ (condDistrib Y₀ X P x).real {y | μHat₀ x - l₀ x ≤ y})
    (hδ₁ : ∀ᵐ x ∂P.map X, δ ≤ (condDistrib Y₁ X P x).real {y | y ≤ μHat₁ x + u₁ x})
    (hconv : ∀ᵐ x ∂P.map X, ConvexOn ℝ (Set.Ico δ 1) (condDistrib (-Y₀) X P x).quantile) :
    9 / 10 ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} := by
  refine weighted_marginal_cwUpper_bound hX hY₀ hY₁ hμ₀ hμ₁ hl₀_m hu₁_m
    (w₀ := 1 / (1 + b)) (w₁ := b / (1 + b)) (by positivity) (by positivity)
    (by field_simp) hmarg₀ hmarg₁ ?_
  filter_upwards [condDistrib_bridge_ae hX hY₀ hY₁, hρ, hsd, hδ₀, hδ₁, hconv]
    with x ⟨he0, he1, hv0, hv1, hm0n⟩ hρx hsdx h0x h1x hcx
  obtain ⟨_, _, _, a, hae⟩ := crossWorldCorr_eq_neg_one_slope hρx
  rw [hv0, hv1] at hsdx; rw [hsdx] at hae; rw [hm0n] at hcx
  rw [he0] at h0x; rw [he1] at h1x
  have hbound := convex_tail_prob_bound (X := fun p : ℝ × ℝ ↦ -p.1)
    measurable_fst.neg.aemeasurable hb hδ hae h0x h1x hcx
  rw [cwUpper_neg_one_event_eq (hl₀ x) (hu₁ x), he0, he1]
  linarith [show 1 / (1 + b) * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real
      {p | -p.1 ≤ -(μHat₀ x - l₀ x)} +
      b / (1 + b) * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x} =
      ((condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | -p.1 ≤ -(μHat₀ x - l₀ x)} +
        b * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x}) / (1 + b)
      by ring, hbound]

/-- **Theorem 4, Bullet 5(a) — $\rho = +1$ with $D_{-1}$ under Conditional Coverage
(`sections/Theorem_sum.tex:38`, `sections/Appendix_B_theory.tex:71-78`)**: when
`crossWorldCorr P X Y₀ Y₁ x = 1` a.e. and both bounds satisfy `≥ 9 / 10` conditional coverage a.e.,
`cwUpper (-1)` achieves both conditional validity `≥ 9 / 10` a.e. and marginal validity
`≥ 9 / 10`. -/
theorem theorem_sum_pos_one_cond_coverage {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ : α → ℝ} (hX : AEMeasurable X P) (hY₀ : AEMeasurable Y₀ P)
    (hY₁ : AEMeasurable Y₁ P) (hμ₀ : Measurable μHat₀) (hμ₁ : Measurable μHat₁)
    (hl₀_m : Measurable l₀) (hu₁_m : Measurable u₁) (hl₀ : ∀ x, 0 ≤ l₀ x) (hu₁ : ∀ x, 0 ≤ u₁ x)
    (hρ : ∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = 1)
    (hcond₀ : ∀ᵐ x ∂P.map X, 9 / 10 ≤ (condDistrib Y₀ X P x).real {y | μHat₀ x - l₀ x ≤ y})
    (hcond₁ : ∀ᵐ x ∂P.map X, 9 / 10 ≤ (condDistrib Y₁ X P x).real {y | y ≤ μHat₁ x + u₁ x}) :
    (∀ᵐ x ∂P.map X, 9 / 10 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real
      {p | p.2 - p.1 ≤ cwUpper (-1) (μHat₁ x - μHat₀ x) (l₀ x) (u₁ x)}) ∧
    9 / 10 ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} := by
  have hcond : ∀ᵐ x ∂P.map X, 9 / 10 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real
      {p | p.2 - p.1 ≤ cwUpper (-1) (μHat₁ x - μHat₀ x) (l₀ x) (u₁ x)} := by
    filter_upwards [condDistrib_bridge_ae hX hY₀ hY₁, hρ, hcond₀, hcond₁]
      with x ⟨he0, he1, _, _, _⟩ hρx hc0 hc1
    obtain ⟨_, a, b, _, hae⟩ := (crossWorldCorr_eq_one_iff P X Y₀ Y₁ x).mp hρx
    have hae' : (Prod.snd : ℝ × ℝ → ℝ) =ᵐ[condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x]
        fun p ↦ a + (-b) * (-p.1) := hae.mono fun p hp ↦ by dsimp only at hp ⊢; linarith
    rw [he0] at hc0; rw [he1] at hc1; rw [cwUpper_neg_one_event_eq (hl₀ x) (hu₁ x)]
    exact measureReal_add_le_of_affine measurable_fst.neg.aemeasurable hae' hc0 hc1
  exact ⟨hcond, marginal_coverage_of_cond_coverage hX hY₀ hY₁
    (measurableSet_cwUpper_event hμ₀ hμ₁ hl₀_m hu₁_m) hcond⟩

/-- **Theorem 4, Bullet 5(b) — $\rho = +1$ with $D_{-1}$, Repaired Marginal Form
(`sections/Theorem_sum.tex:38, 79-88`)**: under `crossWorldCorr P X Y₀ Y₁ x = 1` a.e., marginal
`9 / 10` validity of the separate bounds, `1 < φ₀ x + φ₁ x` a.e., and uniform comparison of the
conditional standard-deviation ratio `b_x ≤ 1` a.e. or `1 ≤ b_x` a.e., `cwUpper (-1)` achieves
marginal coverage at least `9 / 10`. -/
theorem theorem_sum_pos_one_uniform_sd_ratio {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ : α → ℝ} (hX : AEMeasurable X P) (hY₀ : AEMeasurable Y₀ P)
    (hY₁ : AEMeasurable Y₁ P) (hμ₀ : Measurable μHat₀) (hμ₁ : Measurable μHat₁)
    (hl₀_m : Measurable l₀) (hu₁_m : Measurable u₁) (hl₀ : ∀ x, 0 ≤ l₀ x) (hu₁ : ∀ x, 0 ≤ u₁ x)
    (hρ : ∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = 1)
    (hmarg₀ : 9 / 10 ≤ P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω})
    (hmarg₁ : 9 / 10 ≤ P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)})
    (hsum : ∀ᵐ x ∂P.map X, 1 < (condDistrib Y₀ X P x).real {y | μHat₀ x - l₀ x ≤ y} +
      (condDistrib Y₁ X P x).real {y | y ≤ μHat₁ x + u₁ x})
    (hsd : (∀ᵐ x ∂P.map X,
        √Var[(id : ℝ → ℝ); condDistrib Y₁ X P x] / √Var[(id : ℝ → ℝ); condDistrib Y₀ X P x] ≤ 1) ∨
      (∀ᵐ x ∂P.map X,
        1 ≤ √Var[(id : ℝ → ℝ); condDistrib Y₁ X P x] / √Var[(id : ℝ → ℝ); condDistrib Y₀ X P x])) :
    9 / 10 ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} := by
  rcases hsd with hle1 | hge1
  · refine weighted_marginal_cwUpper_bound hX hY₀ hY₁ hμ₀ hμ₁ hl₀_m hu₁_m
      (w₀ := 1) (w₁ := 0) zero_le_one le_rfl (by norm_num) hmarg₀ hmarg₁ ?_
    filter_upwards [condDistrib_bridge_ae hX hY₀ hY₁, hρ, hsum, hle1]
      with x ⟨he0, he1, hv0, hv1, _⟩ hρx hsumx hbx
    let μx := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
    set bx := √Var[(Prod.snd : ℝ × ℝ → ℝ); μx] / √Var[(Prod.fst : ℝ × ℝ → ℝ); μx]
    obtain ⟨_, _, hb_pos, a, hae⟩ := crossWorldCorr_eq_one_slope hρx
    rw [hv0, hv1] at hbx; rw [he0, he1] at hsumx
    have hae' : (Prod.snd : ℝ × ℝ → ℝ) =ᵐ[μx] fun p ↦ a + (-bx) * (-p.1) :=
      hae.mono fun p hp ↦ by dsimp only at hp ⊢; linarith
    have hc := (measureReal_add_le_of_affine_neg_cases (X := fun p : ℝ × ℝ ↦ -p.1)
      measurable_fst.neg.aemeasurable (neg_lt_zero.mpr hb_pos) hae' hsumx).1 (by linarith)
    rw [cwUpper_neg_one_event_eq (hl₀ x) (hu₁ x), one_mul, zero_mul, add_zero, he0]
    exact hc
  · refine weighted_marginal_cwUpper_bound hX hY₀ hY₁ hμ₀ hμ₁ hl₀_m hu₁_m
      (w₀ := 0) (w₁ := 1) le_rfl zero_le_one (by norm_num) hmarg₀ hmarg₁ ?_
    filter_upwards [condDistrib_bridge_ae hX hY₀ hY₁, hρ, hsum, hge1]
      with x ⟨he0, he1, hv0, hv1, _⟩ hρx hsumx hbx
    let μx := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
    set bx := √Var[(Prod.snd : ℝ × ℝ → ℝ); μx] / √Var[(Prod.fst : ℝ × ℝ → ℝ); μx]
    obtain ⟨_, _, hb_pos, a, hae⟩ := crossWorldCorr_eq_one_slope hρx
    rw [hv0, hv1] at hbx; rw [he0, he1] at hsumx
    have hae' : (Prod.snd : ℝ × ℝ → ℝ) =ᵐ[μx] fun p ↦ a + (-bx) * (-p.1) :=
      hae.mono fun p hp ↦ by dsimp only at hp ⊢; linarith
    have hc := (measureReal_add_le_of_affine_neg_cases (X := fun p : ℝ × ℝ ↦ -p.1)
      measurable_fst.neg.aemeasurable (neg_lt_zero.mpr hb_pos) hae' hsumx).2 (by linarith)
    rw [cwUpper_neg_one_event_eq (hl₀ x) (hu₁ x), zero_mul, one_mul, zero_add, he1]
    exact hc

end TheoremSum

end Papers.arxiv_2507_12581
