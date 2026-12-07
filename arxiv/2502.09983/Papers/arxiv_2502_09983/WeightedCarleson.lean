module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sui Huang, Xin Hu, "Toeplitz Operators on
   Fock Space $F_{\alpha}^{\infty}$", arXiv:2502.09983v1, https://arxiv.org/abs/2502.09983.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09983.ReproducingKernel

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2502_09983.PQFockCarleson

/-!
# Weighted $L_\alpha^p(\mathrm{d}\mu)$ Limit and $(p, \infty)$ Fock-Carleson Measures

This module formalizes Section 3 (Lemma 3.1 and Theorems 3.1–3.2 / 3.2–3.3) of Sui Huang and
Xin Hu, *Toeplitz Operators on Fock Space $F_{\alpha}^{\infty}$* (`arXiv:2502.09983v1`),
alongside a constructive counterexample to the non-uniform single-exponent formulation of
vanishing $(p, \infty)$ Fock-Carleson measures.

## Main declarations

- `Papers.arxiv_2502_09983.tendsto_weightedFockENorm_atTop`,
  `Papers.arxiv_2502_09983.tendsto_weightedFockNorm_atTop`
- `Papers.arxiv_2502_09983.isPInftyFockCarlesonMeasure_of_ne_zero`,
  `Papers.arxiv_2502_09983.isPQFockCarlesonMeasure_of_isPInftyFockCarleson`,
  `Papers.arxiv_2502_09983.isPInftyFockCarleson_iff_isPQFockCarleson`,
  `Papers.arxiv_2502_09983.isPInftyFockCarleson_iff_uniform_isPQFockCarleson`
- `Papers.arxiv_2502_09983.isPQVanishingFockCarlesonMeasure_of_isPInftyVanishing`,
  `Papers.arxiv_2502_09983.isPInftyVanishingFockCarleson_iff_uniform_isPQVanishing`,
  `Papers.arxiv_2502_09983.counterexample_theorem3_3`

## Source correspondence

From `main.tex` (`arXiv:2502.09983v1`):

- Lemma 3.1 (`main.tex:364-395`): `tendsto_weightedFockENorm_atTop`,
  `tendsto_weightedFockNorm_atTop`.
- Theorem 3.1 / 3.2 (`main.tex:396-414`): `isPInftyFockCarlesonMeasure_of_ne_zero`,
  `isPQFockCarlesonMeasure_of_isPInftyFockCarleson`,
  `isPInftyFockCarleson_iff_isPQFockCarleson`,
  `isPInftyFockCarleson_iff_uniform_isPQFockCarleson`.
- Theorem 3.2 / 3.3 (`main.tex:415-422`): `isPQVanishingFockCarlesonMeasure_of_isPInftyVanishing`,
  `isPInftyVanishingFockCarleson_iff_uniform_isPQVanishing`, `counterexample_theorem3_3`.

## Formalization Notes

- Lemma 3.1 (`main.tex:364-395`) states `lim_{p → ∞} ‖f‖_{p, μ} = ‖f‖_{∞, μ}` for all
  `f ∈ ⋃_{p ≥ 1} L_α^p(dμ)`, while its proof assumes `f ∈ L_α^∞(dμ)` (`main.tex:370`). In
  `ℝ≥0∞`, the limit holds for every `f ∈ L_α^{p₀}(dμ)` (`1 ≤ p₀ < ∞`) without assuming
  `‖f‖_{∞, μ} < ∞` (`tendsto_weightedFockENorm_atTop`); for the real-valued norm (`ℝ`-valued
  `.toReal`), `f ∈ L_α^∞(dμ)` is required (`tendsto_weightedFockNorm_atTop`).
- Section 3's two theorems (`main.tex:396-414` and `415-422`) carry numbers 3.1 and 3.2 under
  `main.tex`'s separate `\newtheorem{theorem}` counter (whereas `main.tex:421` writes
  "Theorem 2.8" counting consecutively with definitions and lemmas). For `main.tex:396-414`,
  the literal fixed-exponent equivalence between `(p, ∞)` and `(p, q)` Fock-Carleson holds
  for every `α > 0`, `p > 0`, `q > 0`, and finite positive Borel measure `μ`
  (`isPInftyFockCarleson_iff_isPQFockCarleson`), while
  `isPInftyFockCarleson_iff_uniform_isPQFockCarleson` formalizes the uniform-constant
  characterization across `q ≥ p ≥ 1`.
- The vanishing theorem (`main.tex:415-422`) claims that a positive finite Borel measure `μ` is
  `(p, ∞)` vanishing Fock-Carleson if and only if `μ` is `(p, q)` vanishing Fock-Carleson for
  every `q ≥ p ≥ 1`. While `(p, ∞)` vanishing implies `(p, q)` vanishing for every `q ≥ p`
  (`isPQVanishingFockCarlesonMeasure_of_isPInftyVanishing`), the converse fails for the finite
  atomic measure `μ = ∑_{k ≥ 0} 2⁻ᵏ δ_{k + 1}`, which is `(p, q)` vanishing for every `q ≥ p`
  yet fails `(p, ∞)` vanishing along the normalized reproducing kernels `k_{n + 1}`
  (`counterexample_theorem3_3`). Instead, `(p, ∞)` vanishing is equivalent to convergence
  uniformly in `q ≥ p` (`isPInftyVanishingFockCarleson_iff_uniform_isPQVanishing`).
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology
open scoped Real ENNReal NNReal

namespace Papers.arxiv_2502_09983

/-! ### 1. High-Exponent Limit in Weighted $L_\alpha^p(\mathrm{d}\mu)$ (Lemma 3.1) -/

/-- Lemma 3.1 (`main.tex:364-395`, extended seminorm): for a finite positive Borel measure `μ`
on `ℂ` and `f ∈ L_α^{p₀}(dμ)` (`1 ≤ p₀ < ∞`), `lim_{p → ∞} ‖f‖_{p, μ} = ‖f‖_{∞, μ}` in
`ℝ≥0∞`. -/
theorem tendsto_weightedFockENorm_atTop (α : ℝ) (μ : Measure ℂ) [IsFiniteMeasure μ]
    {p₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₀_top : p₀ ≠ ∞) {f : ℂ → ℂ}
    (hf : IsWeightedFockLp α μ p₀ f) :
    Tendsto (fun p : ℝ ↦ weightedFockENorm α μ (ENNReal.ofReal p) f) atTop
      (𝓝 (weightedFockENorm α μ ∞ f)) := by
  have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp₀).ne' hp₀_top
  refine (Complex.tendsto_weightedFockLpENorm_atTop α μ hf.1).congr' ?_
  filter_upwards [eventually_gt_atTop p₀.toReal] with p _
  exact (weightedFockENorm_apply α μ (ENNReal.ofReal p) f).symm

/-- Lemma 3.1 (`main.tex:364-395`, real-valued norm): for a finite positive Borel measure `μ`
on `ℂ` and `f ∈ L_α^∞(dμ)`, `lim_{p → ∞} ‖f‖_{p, μ} = ‖f‖_{∞, μ}` in `ℝ`. -/
theorem tendsto_weightedFockNorm_atTop (α : ℝ) (μ : Measure ℂ) [IsFiniteMeasure μ]
    {f : ℂ → ℂ} (hf : IsWeightedFockLp α μ ∞ f) :
    Tendsto (fun p : ℝ ↦ weightedFockNorm α μ (ENNReal.ofReal p) f) atTop
      (𝓝 (weightedFockNorm α μ ∞ f)) :=
  Complex.tendsto_weightedFockLpNorm_atTop α μ hf

/-! ### 2. $(p, \infty)$ Fock-Carleson Measures (Theorem 3.1 / 3.2) -/

private lemma aestronglyMeasurable_fockWeightedAlpha_of_aestronglyMeasurable
    (α : ℝ) (μ : Measure ℂ) {f : ℂ → ℂ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (Complex.fockWeightedAlpha α f) μ :=
  hf.mul (Complex.continuous_ofReal.comp
    (Complex.continuous_fockWeightAlpha α)).aestronglyMeasurable

private lemma weightedFockENorm_le_top_mul_measure_univ (α : ℝ) (μ : Measure ℂ)
    {q : ℝ} (hq : 0 < q) {f : ℂ → ℂ} (hf : AEStronglyMeasurable f μ) :
    weightedFockENorm α μ (ENNReal.ofReal q) f ≤
      weightedFockENorm α μ ∞ f * μ Set.univ ^ (1 / q) := by
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hq_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_to : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have hm := aestronglyMeasurable_fockWeightedAlpha_of_aestronglyMeasurable α μ hf
  rw [weightedFockENorm_apply, weightedFockENorm_apply, Complex.weightedFockLpENorm_def,
    Complex.weightedFockLpENorm_def, eLpNorm_eq_eLpNorm' hq_ne hq_top hm, hq_to,
    eLpNorm_exponent_top hm]
  exact eLpNorm'_le_eLpNormEssSup_mul_rpow_measure_univ hq

private lemma weightedFockENorm_le_top_mul_const (α : ℝ) (μ : Measure ℂ) [IsFiniteMeasure μ]
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) {f : ℂ → ℂ} (hf : AEStronglyMeasurable f μ) :
    weightedFockENorm α μ (ENNReal.ofReal q) f ≤
      ENNReal.ofReal (max 1 ((μ Set.univ).toReal ^ (1 / p))) *
        weightedFockENorm α μ ∞ f := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hstep1 := weightedFockENorm_le_top_mul_measure_univ α μ hq_pos hf
  set M : ℝ := (μ Set.univ).toReal
  set K : ℝ := max 1 (M ^ (1 / p))
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hMq_le_K : M ^ (1 / q) ≤ K := by
    rcases le_or_gt M 1 with hM1 | hM1
    · calc M ^ (1 / q) ≤ (1 : ℝ) ^ (1 / q) := Real.rpow_le_rpow hM_nn hM1 (by positivity)
        _ = 1 := Real.one_rpow _
        _ ≤ K := le_max_left 1 _
    · calc M ^ (1 / q) ≤ M ^ (1 / p) :=
            Real.rpow_le_rpow_of_exponent_le hM1.le (one_div_le_one_div_of_le hp_pos hpq)
        _ ≤ K := le_max_right 1 _
  have huniv_le : μ Set.univ ^ (1 / q) ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
    change ENNReal.ofReal M ^ (1 / q) ≤ ENNReal.ofReal K
    rw [ENNReal.ofReal_rpow_of_nonneg hM_nn (by positivity)]
    exact ENNReal.ofReal_le_ofReal hMq_le_K
  calc weightedFockENorm α μ (ENNReal.ofReal q) f
      ≤ weightedFockENorm α μ ∞ f * μ Set.univ ^ (1 / q) := hstep1
    _ ≤ weightedFockENorm α μ ∞ f * ENNReal.ofReal K :=
        mul_le_mul_of_nonneg_left huniv_le bot_le
    _ = ENNReal.ofReal K * weightedFockENorm α μ ∞ f := mul_comm _ _

/-- Every positive Borel measure `μ` on `ℂ` is `(p, ∞)` Fock-Carleson for `0 < α` and `p ≠ 0`. -/
theorem isPInftyFockCarlesonMeasure_of_ne_zero {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (μ : Measure ℂ) : IsPInftyFockCarlesonMeasure α μ p := by
  rw [isPInftyFockCarlesonMeasure_iff, isFockCarlesonMeasure_iff]
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_apply_mul_exp_le_fockAlphaNorm_all hα hp0
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  have hm := aestronglyMeasurable_fockWeightedAlpha_of_aestronglyMeasurable α μ
    hf.1.continuous.aestronglyMeasurable
  rw [weightedFockENorm_apply, Complex.weightedFockLpENorm_def, eLpNorm_exponent_top hm,
    eLpNormEssSup]
  refine essSup_le_of_ae_le _ (.of_forall fun z ↦ ?_)
  have hle : ‖Complex.fockWeightedAlpha α f z‖ ≤ C * Complex.fockAlphaNorm α p f := by
    rw [Complex.norm_fockWeightedAlpha_apply]; exact hC hf z
  calc ‖Complex.fockWeightedAlpha α f z‖ₑ
      = ENNReal.ofReal ‖Complex.fockWeightedAlpha α f z‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (C * Complex.fockAlphaNorm α p f) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal C * ENNReal.ofReal (Complex.fockAlphaNorm α p f) :=
        ENNReal.ofReal_mul hC_pos.le
    _ = ENNReal.ofReal C * Complex.fockAlphaENorm α p f := by
        congr 1; exact ENNReal.ofReal_toReal hf.fockAlphaENorm_lt_top.ne

/-- Single-exponent implication (`main.tex:396-414`): for a finite positive Borel measure `μ` on
`ℂ` and `0 < q`, every `(p, ∞)` Fock-Carleson measure is a `(p, q)` Fock-Carleson measure. -/
theorem isPQFockCarlesonMeasure_of_isPInftyFockCarleson {α p q : ℝ} (μ : Measure ℂ)
    [IsFiniteMeasure μ] (hq : 0 < q)
    (h : IsPInftyFockCarlesonMeasure α μ (ENNReal.ofReal p)) :
    IsFockCarlesonMeasure α μ (ENNReal.ofReal p) (ENNReal.ofReal q) := by
  rw [isPInftyFockCarlesonMeasure_iff, isFockCarlesonMeasure_iff] at h
  rw [isFockCarlesonMeasure_iff]
  obtain ⟨C, hC_pos, hC⟩ := h
  set K : ℝ := max 1 ((μ Set.univ).toReal ^ (1 / q))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨K * C, mul_pos hK_pos hC_pos, fun f hf ↦ ?_⟩
  have hstep1 := weightedFockENorm_le_top_mul_measure_univ α μ hq
    hf.1.continuous.aestronglyMeasurable
  have huniv_le : μ Set.univ ^ (1 / q) ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ),
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_max_right 1 _)
  calc weightedFockENorm α μ (ENNReal.ofReal q) f
      ≤ weightedFockENorm α μ ∞ f * μ Set.univ ^ (1 / q) := hstep1
    _ ≤ weightedFockENorm α μ ∞ f * ENNReal.ofReal K :=
        mul_le_mul_of_nonneg_left huniv_le bot_le
    _ = ENNReal.ofReal K * weightedFockENorm α μ ∞ f := mul_comm _ _
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal C * Complex.fockAlphaENorm α (ENNReal.ofReal p) f) :=
        mul_le_mul_of_nonneg_left (hC f hf) bot_le
    _ = (ENNReal.ofReal K * ENNReal.ofReal C) * Complex.fockAlphaENorm α (ENNReal.ofReal p) f :=
        (mul_assoc _ _ _).symm
    _ = ENNReal.ofReal (K * C) * Complex.fockAlphaENorm α (ENNReal.ofReal p) f := by
        rw [ENNReal.ofReal_mul hK_pos.le]

/-- Literal Theorem 3.1 / 3.2 (`main.tex:396-414`): for `0 < α`, `0 < p`, `0 < q`, and a finite
positive Borel measure `μ` on `ℂ`, `μ` is `(p, ∞)` Fock-Carleson if and only if `μ` is `(p, q)`
Fock-Carleson. -/
theorem isPInftyFockCarleson_iff_isPQFockCarleson {α p q : ℝ} (hα : 0 < α)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hp : 0 < p) (hq : 0 < q) :
    IsPInftyFockCarlesonMeasure α μ (ENNReal.ofReal p) ↔
      IsFockCarlesonMeasure α μ (ENNReal.ofReal p) (ENNReal.ofReal q) :=
  ⟨fun h ↦ isPQFockCarlesonMeasure_of_isPInftyFockCarleson μ hq h,
    fun _ ↦ isPInftyFockCarlesonMeasure_of_ne_zero hα (ENNReal.ofReal_pos.mpr hp).ne' μ⟩

/-- Theorem 3.2 (`main.tex:396-414`): for `0 < α`, a finite positive Borel measure `μ` on `ℂ`,
and `1 ≤ p`, `μ` is a `(p, ∞)` Fock-Carleson measure if and only if the inclusions
`F_α^p → L_α^q(dμ)` are bounded uniformly across all `q ≥ p`. -/
theorem isPInftyFockCarleson_iff_uniform_isPQFockCarleson {α p : ℝ} (hα : 0 < α)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hp : 1 ≤ p) :
    IsPInftyFockCarlesonMeasure α μ (ENNReal.ofReal p) ↔
      ∃ C > 0, ∀ q : ℝ, p ≤ q → ∀ f : ℂ → ℂ, Complex.MemFockLp α (ENNReal.ofReal p) f →
        weightedFockENorm α μ (ENNReal.ofReal q) f ≤
          ENNReal.ofReal C * Complex.fockAlphaENorm α (ENNReal.ofReal p) f := by
  have hp_ennreal : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  constructor
  · intro h
    rw [isPInftyFockCarlesonMeasure_iff, isFockCarlesonMeasure_iff] at h
    obtain ⟨C, hC_pos, hC⟩ := h
    set K : ℝ := max 1 ((μ Set.univ).toReal ^ (1 / p))
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    refine ⟨K * C, mul_pos hK_pos hC_pos, fun q hpq f hf ↦ ?_⟩
    have hf_inf := hf.mono hα hp_ennreal le_top
    have h_le := weightedFockENorm_le_top_mul_const α μ hp hpq
      hf_inf.1.continuous.aestronglyMeasurable
    calc weightedFockENorm α μ (ENNReal.ofReal q) f
        ≤ ENNReal.ofReal K * weightedFockENorm α μ ∞ f := h_le
      _ ≤ ENNReal.ofReal K *
            (ENNReal.ofReal C * Complex.fockAlphaENorm α (ENNReal.ofReal p) f) :=
          mul_le_mul_of_nonneg_left (hC f hf) bot_le
      _ = (ENNReal.ofReal K * ENNReal.ofReal C) *
            Complex.fockAlphaENorm α (ENNReal.ofReal p) f :=
          (mul_assoc _ _ _).symm
      _ = ENNReal.ofReal (K * C) * Complex.fockAlphaENorm α (ENNReal.ofReal p) f := by
          rw [ENNReal.ofReal_mul hK_pos.le]
  · rintro ⟨C, hC_pos, hC⟩
    rw [isPInftyFockCarlesonMeasure_iff, isFockCarlesonMeasure_iff]
    refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
    have hf_inf := hf.mono hα hp_ennreal le_top
    have hlim : Tendsto (fun q : ℝ ↦ weightedFockENorm α μ (ENNReal.ofReal q) f) atTop
        (𝓝 (weightedFockENorm α μ ∞ f)) := by
      simp_rw [weightedFockENorm_apply]
      exact Complex.tendsto_weightedFockLpENorm_atTop α μ
        hf_inf.1.continuous.aestronglyMeasurable
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop p] with q hpq
    exact hC q hpq f hf

/-! ### 3. $(p, \infty)$ Vanishing Fock-Carleson Measures and Counterexample (Theorem 3.3) -/

/-- Single-exponent implication in Theorem 3.3 (`main.tex:415-422`): for a finite positive Borel
measure `μ` on `ℂ` and `1 ≤ p ≤ q`, every `(p, ∞)` vanishing Fock-Carleson measure is a `(p, q)`
vanishing Fock-Carleson measure. -/
theorem isPQVanishingFockCarlesonMeasure_of_isPInftyVanishing {α p q : ℝ} (μ : Measure ℂ)
    [IsFiniteMeasure μ] (hp : 1 ≤ p) (hpq : p ≤ q)
    (h : IsPInftyVanishingFockCarlesonMeasure α μ (ENNReal.ofReal p)) :
    IsPQVanishingFockCarlesonMeasure α μ (ENNReal.ofReal p) (ENNReal.ofReal q) := by
  rw [isPInftyVanishingFockCarlesonMeasure_iff, isPQVanishingFockCarlesonMeasure_iff] at h
  rw [isPQVanishingFockCarlesonMeasure_iff]
  intro f hf
  set K : ℝ := max 1 ((μ Set.univ).toReal ^ (1 / p))
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ENNReal.ofReal K * weightedFockENorm α μ ∞ (f n)) atTop
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (h f hf) (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun _ ↦ bot_le) (fun n ↦ ?_)
  exact weightedFockENorm_le_top_mul_const α μ hp hpq (hf.1 n).1.continuous.aestronglyMeasurable

/-- Theorem 3.3 (`main.tex:415-422`): for `0 < α`, a finite positive Borel measure `μ` on `ℂ`,
and `1 ≤ p`, `μ` is a `(p, ∞)` vanishing Fock-Carleson measure if and only if
`sup_{q ≥ p} ‖f_n‖_{q, μ} → 0` for every sequence `{f_n}` bounded in `F_α^p` and converging to `0`
locally uniformly on `ℂ`. -/
theorem isPInftyVanishingFockCarleson_iff_uniform_isPQVanishing {α p : ℝ} (hα : 0 < α)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hp : 1 ≤ p) :
    IsPInftyVanishingFockCarlesonMeasure α μ (ENNReal.ofReal p) ↔
      ∀ f : ℕ → ℂ → ℂ, BoundedLocallyNull α (ENNReal.ofReal p) f →
        Tendsto (fun n : ℕ ↦ ⨆ (q : ℝ) (_ : p ≤ q),
          weightedFockENorm α μ (ENNReal.ofReal q) (f n)) atTop (𝓝 0) := by
  have hp_ennreal : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  constructor
  · intro h f hf
    rw [isPInftyVanishingFockCarlesonMeasure_iff, isPQVanishingFockCarlesonMeasure_iff] at h
    set K : ℝ := max 1 ((μ Set.univ).toReal ^ (1 / p))
    have hlim_rhs : Tendsto (fun n : ℕ ↦ ENNReal.ofReal K * weightedFockENorm α μ ∞ (f n)) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (h f hf) (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun _ ↦ bot_le) (fun n ↦ ?_)
    have hf_inf := (hf.1 n).mono hα hp_ennreal le_top
    refine iSup₂_le fun q hpq ↦ ?_
    exact weightedFockENorm_le_top_mul_const α μ hp hpq hf_inf.1.continuous.aestronglyMeasurable
  · intro h
    rw [isPInftyVanishingFockCarlesonMeasure_iff, isPQVanishingFockCarlesonMeasure_iff]
    intro f hf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h f hf)
      (fun _ ↦ bot_le) (fun n ↦ ?_)
    have hf_inf := (hf.1 n).mono hα hp_ennreal le_top
    have hlim : Tendsto (fun q : ℝ ↦ weightedFockENorm α μ (ENNReal.ofReal q) (f n)) atTop
        (𝓝 (weightedFockENorm α μ ∞ (f n))) := by
      simp_rw [weightedFockENorm_apply]
      exact Complex.tendsto_weightedFockLpENorm_atTop α μ
        hf_inf.1.continuous.aestronglyMeasurable
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop p] with q hpq
    exact le_iSup₂ (f := fun (q : ℝ) (_ : p ≤ q) ↦
      weightedFockENorm α μ (ENNReal.ofReal q) (f n)) q hpq

private lemma tendsto_ennreal_rpow_zero {a : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) : Tendsto (fun n : ℕ ↦ a n ^ r) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero] at ha ⊢
  intro ε hε
  by_cases hε_top : ε = ∞
  · subst hε_top; exact .of_forall fun _ ↦ le_top
  have hδ : 0 < ε ^ (1 / r) := ENNReal.rpow_pos hε hε_top
  filter_upwards [ha (ε ^ (1 / r)) hδ] with n hn
  calc a n ^ r ≤ (ε ^ (1 / r)) ^ r := ENNReal.rpow_le_rpow hn hr.le
    _ = ε := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]

private lemma tendsto_finset_range_ennreal_zero {u : ℕ → ℕ → ℝ≥0∞}
    (hu : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ u n k) atTop (𝓝 0)) (N : ℕ) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range N, u n k) atTop (𝓝 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
      simp only [Finset.sum_range_succ]
      have hsum := ih.add (hu N)
      rwa [add_zero] at hsum

private lemma tsum_ennreal_le_sum_range_add_tsum_add (u : ℕ → ℝ≥0∞) (N : ℕ) :
    (∑' k : ℕ, u k) ≤ (∑ k ∈ Finset.range N, u k) + ∑' k : ℕ, u (k + N) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hsplit : (∑ k ∈ s, u k) =
      (∑ k ∈ s with k < N, u k) + ∑ k ∈ s with ¬ k < N, u k :=
    (Finset.sum_filter_add_sum_filter_not s (fun k ↦ k < N) u).symm
  rw [hsplit]
  refine add_le_add (Finset.sum_le_sum_of_subset fun k hk ↦
    Finset.mem_range.mpr (Finset.mem_filter.mp hk).2) ?_
  let s₂ : Finset ℕ := (s.filter fun k ↦ ¬ k < N).image (fun k ↦ k - N)
  have hsum₂ : (∑ k ∈ s with ¬ k < N, u k) = ∑ j ∈ s₂, u (j + N) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hge : N ≤ k := not_lt.mp (Finset.mem_filter.mp hk).2
      rw [Nat.sub_add_cancel hge]
    · intro a ha b hb hab
      dsimp only at hab
      have ha' : N ≤ a := not_lt.mp (Finset.mem_filter.mp ha).2
      have hb' : N ≤ b := not_lt.mp (Finset.mem_filter.mp hb).2
      omega
  rw [hsum₂]
  exact sum_le_tsum s₂

private lemma tendsto_tsum_ennreal_of_dominated {g : ℕ → ℕ → ℝ≥0∞} {c : ℕ → ℝ≥0∞}
    (hc : ∑' k : ℕ, c k ≠ ∞)
    (hdom : ∀ n k : ℕ, g n k ≤ c k)
    (hpt : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ g n k) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑' k : ℕ, g n k) atTop (𝓝 0) := by
  have hpart : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k) atTop (𝓝 (∑' k : ℕ, c k)) :=
    (CompleteLattice.summable (f := c)).hasSum.tendsto_sum_nat
  have htail_bound : ∀ N : ℕ, (∑' k : ℕ, c (k + N)) ≤
      (∑' k : ℕ, c k) - ∑ k ∈ Finset.range N, c k := fun N ↦ by
    have hle : (∑ k ∈ Finset.range N, c k) + ∑' k : ℕ, c (k + N) ≤ ∑' k : ℕ, c k := by
      rw [tsum_eq_iSup_sum, ENNReal.add_iSup]
      refine iSup_le fun s ↦ ?_
      have hdisj : Disjoint (Finset.range N) (s.image (· + N)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨j, _, rfl⟩
        linarith [Finset.mem_range.mp hx1]
      have hsum_eq : (∑ k ∈ Finset.range N, c k) + ∑ j ∈ s, c (j + N) =
          ∑ k ∈ Finset.range N ∪ s.image (· + N), c k := by
        rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
      rw [hsum_eq]
      exact sum_le_tsum _
    have hfin_ne : (∑ k ∈ Finset.range N, c k) ≠ ∞ :=
      ((sum_le_tsum (Finset.range N)).trans_lt (lt_top_iff_ne_top.mpr hc)).ne
    exact (ENNReal.le_sub_iff_add_le_left hfin_ne (sum_le_tsum (Finset.range N))).mpr hle
  have htail_lim : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, c (k + N)) atTop (𝓝 0) := by
    have hsub := ENNReal.Tendsto.sub tendsto_const_nhds hpart (Or.inl hc)
    rw [tsub_self] at hsub
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub
      (fun _ ↦ by positivity) htail_bound
  rw [ENNReal.tendsto_nhds_zero] at htail_lim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := (htail_lim (ε / 2) (ENNReal.half_pos hε.ne')).exists
  have hfin_lim := tendsto_finset_range_ennreal_zero hpt N
  filter_upwards
    [ENNReal.tendsto_nhds_zero.mp hfin_lim (ε / 2) (ENNReal.half_pos hε.ne')] with n hn
  have htail_le : (∑' k : ℕ, g n (k + N)) ≤ ∑' k : ℕ, c (k + N) :=
    tsum_le_tsum fun k ↦ hdom n (k + N)
  calc (∑' k : ℕ, g n k)
      ≤ (∑ k ∈ Finset.range N, g n k) + ∑' k : ℕ, g n (k + N) :=
          tsum_ennreal_le_sum_range_add_tsum_add (g n) N
    _ ≤ ε / 2 + ∑' k : ℕ, c (k + N) := add_le_add hn htail_le
    _ ≤ ε / 2 + ε / 2 := add_le_add le_rfl hN
    _ = ε := ENNReal.add_halves ε

/-- Counterexample to the non-uniform formulation of Theorem 3.3 (`main.tex:415-422`): for
`0 < α` and `1 ≤ p`, the finite atomic measure `μ = ∑_{k ≥ 0} 2⁻ᵏ δ_{k + 1}` is a `(p, q)`
vanishing Fock-Carleson measure for every `q ≥ p`, yet fails to be a `(p, ∞)` vanishing
Fock-Carleson measure along the normalized reproducing kernels `k_{n + 1}`. -/
theorem counterexample_theorem3_3 {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) :
    let μ : Measure ℂ :=
      Measure.sum (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) • Measure.dirac ((k + 1 : ℕ) : ℂ))
    IsFiniteMeasure μ ∧
      (∀ q : ℝ, p ≤ q →
        IsPQVanishingFockCarlesonMeasure α μ (ENNReal.ofReal p) (ENNReal.ofReal q)) ∧
      ¬ IsPInftyVanishingFockCarlesonMeasure α μ (ENNReal.ofReal p) := by
  dsimp only
  set μ : Measure ℂ :=
    Measure.sum (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) • Measure.dirac ((k + 1 : ℕ) : ℂ))
  have hp_ennreal : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← one_div]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) summable_geometric_two,
      tsum_geometric_two]
    exact ENNReal.ofReal_lt_top
  refine ⟨hfin, ?_, ?_⟩
  · intro q hpq
    have hq_pos : 0 < q := by linarith
    have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
    have hq_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
    have hq_to : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
    rw [isPQVanishingFockCarlesonMeasure_iff]
    intro f hf
    rw [boundedLocallyNull_iff] at hf
    obtain ⟨hf_mem, ⟨M, hM⟩, hf_loc⟩ := hf
    have hM_nn : 0 ≤ M := by
      have h0 : 0 ≤ ‖Complex.fockWeightedAlpha α (f 0) 0‖ := norm_nonneg _
      rw [Complex.norm_fockWeightedAlpha_apply] at h0
      exact h0.trans ((Complex.norm_apply_mul_exp_le_fockAlphaNorm hα hp_ennreal (hf_mem 0) 0).trans
        (hM 0))
    have h_int_lim : Tendsto
        (fun n : ℕ ↦ ∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ) atTop (𝓝 0) := by
      have hrew : (fun n : ℕ ↦ ∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ) =
          fun n : ℕ ↦ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) *
            ‖Complex.fockWeightedAlpha α (f n) ((k + 1 : ℕ) : ℂ)‖ₑ ^ q := by
        ext n
        have hm_fn : Measurable (fun z : ℂ ↦ ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q) := by
          have hcont : Continuous (Complex.fockWeightedAlpha α (f n)) := by
            have hc := (hf_mem n).1.continuous
            change Continuous fun z : ℂ ↦ f n z * (Complex.fockWeightAlpha α z : ℂ); fun_prop
          exact (continuous_eNorm.comp hcont).measurable.pow_const q
        rw [lintegral_sum_measure]
        refine tsum_congr fun k ↦ ?_
        rw [lintegral_smul_measure, lintegral_dirac' _ hm_fn, smul_eq_mul]
      rw [hrew]
      have hc_ne_top :
          (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) * ENNReal.ofReal (M ^ q)) ≠ ∞ := by
        rw [ENNReal.tsum_mul_right, ← one_div,
          ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) summable_geometric_two,
          tsum_geometric_two]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      refine tendsto_tsum_ennreal_of_dominated hc_ne_top (fun n k ↦ ?_) (fun k ↦ ?_)
      · refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k))
        have hpt : ‖Complex.fockWeightedAlpha α (f n) ((k + 1 : ℕ) : ℂ)‖ ≤ M := by
          rw [Complex.norm_fockWeightedAlpha_apply]
          exact (Complex.norm_apply_mul_exp_le_fockAlphaNorm hα hp_ennreal (hf_mem n) _).trans
            (hM n)
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hpt hq_pos.le)
      · have hpt_f : Tendsto (fun n : ℕ ↦ f n ((k + 1 : ℕ) : ℂ)) atTop (𝓝 0) := by
          have hcomp := tendstoLocallyUniformly_iff_forall_isCompact.mp hf_loc
            {((k + 1 : ℕ) : ℂ)} isCompact_singleton
          rw [Metric.tendstoUniformlyOn_iff] at hcomp
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := eventually_atTop.mp (hcomp ε hε)
          refine ⟨N, fun n hn ↦ ?_⟩
          simpa [dist_eq_norm] using hN n hn ((k + 1 : ℕ) : ℂ) (Set.mem_singleton _)
        have hnorm_lim : Tendsto
            (fun n : ℕ ↦ ‖Complex.fockWeightedAlpha α (f n) ((k + 1 : ℕ) : ℂ)‖ₑ)
            atTop (𝓝 0) := by
          have h1 : Tendsto
              (fun n : ℕ ↦ Complex.fockWeightedAlpha α (f n) ((k + 1 : ℕ) : ℂ))
              atTop (𝓝 0) := by
            have hmul := hpt_f.mul
              (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦
                (Complex.fockWeightAlpha α ((k + 1 : ℕ) : ℂ) : ℂ)) atTop (𝓝 _))
            rw [zero_mul] at hmul
            exact hmul
          simpa using h1.eNorm
        have hpow_lim := tendsto_ennreal_rpow_zero hnorm_lim hq_pos
        have hconst := ENNReal.Tendsto.const_mul hpow_lim
          (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) ≠ ∞))
        rwa [mul_zero] at hconst
    have hrpow_lim := tendsto_ennreal_rpow_zero h_int_lim (by positivity : 0 < 1 / q)
    refine hrpow_lim.congr fun n ↦ ?_
    have hm_fn : AEStronglyMeasurable (Complex.fockWeightedAlpha α (f n)) μ :=
      aestronglyMeasurable_fockWeightedAlpha_of_aestronglyMeasurable α μ
        (hf_mem n).1.continuous.aestronglyMeasurable
    rw [weightedFockENorm_apply, Complex.weightedFockLpENorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne hq_top hm_fn, hq_to]
  · intro h
    rw [isPInftyVanishingFockCarlesonMeasure_iff, isPQVanishingFockCarlesonMeasure_iff] at h
    let f : ℕ → ℂ → ℂ := fun n ↦ Complex.fockNormKernelFun α ((n + 1 : ℕ) : ℂ)
    have hf_bln : BoundedLocallyNull α (ENNReal.ofReal p) f := by
      rw [boundedLocallyNull_iff]
      refine ⟨fun n ↦ Complex.memFockLp_fockNormKernelFun hα hp_ennreal _,
        ⟨1, fun n ↦ le_of_eq (Complex.fockAlphaNorm_fockNormKernelFun hα hp_ennreal _)⟩, ?_⟩
      rw [tendstoLocallyUniformly_iff_forall_isCompact]
      intro K hK
      have h_cocomp : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)) atTop (cocompact ℂ) := by
        rw [tendsto_def]
        intro S hS
        rw [mem_cocompact] at hS
        obtain ⟨C, hC, hCS⟩ := hS
        obtain ⟨R', hCR'⟩ := hC.isBounded.subset_closedBall 0
        change ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℂ) ∈ S
        rw [eventually_atTop]
        refine ⟨⌊max R' 0⌋₊ + 1, fun n hn ↦ hCS ?_⟩
        intro hnC
        have hmem := hCR' hnC
        rw [mem_closedBall_zero_iff] at hmem
        have hnorm_n : ‖((n + 1 : ℕ) : ℂ)‖ = (n : ℝ) + 1 := by
          rw [Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
        have hlt : max R' 0 < (n : ℝ) :=
          (Nat.lt_floor_add_one (max R' 0)).trans_le (by exact_mod_cast hn)
        have hle_max : R' ≤ max R' 0 := le_max_left R' 0
        linarith
      have hK_unif := tendstoLocallyUniformly_iff_forall_isCompact.mp
        (Complex.tendstoLocallyUniformly_fockNormKernelFun hα) K hK
      exact fun u hu ↦ h_cocomp (hK_unif u hu)
    have hlim : Tendsto (fun n : ℕ ↦ weightedFockENorm α μ ∞ (f n)) atTop (𝓝 0) := h f hf_bln
    have hge_one : ∀ n : ℕ, 1 ≤ weightedFockENorm α μ ∞ (f n) := fun n ↦ by
      let z : ℂ := ((n + 1 : ℕ) : ℂ)
      have hz_pos : 0 < μ {z} := by
        have hle : (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) • Measure.dirac z) {z} ≤ μ {z} :=
          Measure.le_sum (fun k ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) • Measure.dirac ((k + 1 : ℕ) : ℂ))
            n {z}
        rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton z),
          Set.indicator_of_mem (Set.mem_singleton z), Pi.one_apply, smul_eq_mul, mul_one] at hle
        exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hle
      have hm_fn : AEStronglyMeasurable (Complex.fockWeightedAlpha α (f n)) μ :=
        aestronglyMeasurable_fockWeightedAlpha_of_aestronglyMeasurable α μ
          (Complex.memFockLp_fockNormKernelFun hα hp_ennreal z).1.continuous.aestronglyMeasurable
      have hae : ∀ᵐ w ∂μ, ‖Complex.fockWeightedAlpha α (f n) w‖ₑ ≤
          weightedFockENorm α μ ∞ (f n) := by
        rw [weightedFockENorm_apply, Complex.weightedFockLpENorm_def, eLpNorm_exponent_top hm_fn]
        exact ae_le_eLpNormEssSup
      have hz_val : ‖Complex.fockWeightedAlpha α (f n) z‖ₑ = 1 := by
        rw [← ofReal_norm, Complex.norm_fockWeightedAlpha_fockNormKernelFun]
        simp [z, Nat.cast_add]
      rw [← hz_val]
      by_contra hnot
      rw [ae_iff] at hae
      have hsub : ({z} : Set ℂ) ⊆ {w : ℂ | ¬ ‖Complex.fockWeightedAlpha α (f n) w‖ₑ ≤
          weightedFockENorm α μ ∞ (f n)} := Set.singleton_subset_iff.mpr hnot
      exact hz_pos.ne' (le_antisymm ((measure_mono hsub).trans_eq hae) bot_le)
    have hcontra : (1 : ℝ≥0∞) ≤ 0 := ge_of_tendsto' hlim hge_one
    exact not_le_of_gt zero_lt_one hcontra

end Papers.arxiv_2502_09983
