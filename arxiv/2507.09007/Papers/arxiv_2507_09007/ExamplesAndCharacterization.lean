module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Possibilistic inferential
   models: a review", arXiv:2507.09007 (v2), https://arxiv.org/abs/2507.09007, DOI:
   https://doi.org/10.1080/01621459.2025.2606127. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2507_09007.Defs
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Parametric Likelihood Examples and Possibilistic Characterization of Frequentist Procedures

Parametric likelihood examples and possibility-theoretic characterization of frequentist tests and
confidence procedures (`imreview.tex`, `arXiv:2507.09007v2`):
- **Normal location-scale** (Section 3.6, `imreview.tex:621-624`):
  `normalLocScaleLikelihood_le_mle`, `relativeLikelihood_normalLocScaleLikelihood`,
  `map_relativeLikelihood_normalLocScaleLikelihood_eq`.
- **Logistic regression** (Appendix E.1, `imreview.tex:1178-1189`): `logisticCdf`,
  `log_odds_logisticCdf`, `log_odds_logisticRegression`, `log_odds_challenger_31`.
- **Multinomial simplex** (Appendix E.2, `imreview.tex:1210-1221`):
  `multinomialLikelihoodKernel_le_empirical`, `relativeLikelihood_multinomialLikelihoodKernel`,
  `stronglyValid_multinomialIMContour`, `isPossibilityContour_multinomialIMContour`.
- **Frequentist characterization** (Appendix G Proposition, `imreview.tex:1346-1379`):
  `testCharContour_valid_and_sandwich`, `not_test_char_iff_without_leftContinuity`,
  `test_char_repaired_iff`, `confCharContour_valid_and_sandwich`,
  `not_conf_char_strict_of_nonempty_core`, `not_conf_char_iff_without_upperClosed`,
  `conf_char_repaired_iff`.

## Formalization Notes

In Appendix G (`imreview.tex:1346-1379`, `arXiv:2507.09007v2`), `testCharContour` and
`confCharContour` satisfy contour normality, `≤ α` strong validity, and conservative sandwich
bounds unconditionally, whereas exact biconditionals across `α ∈ [0, 1]` fail for strict
`α < π_z(θ)` at `α = 1` (`not_conf_char_strict_of_nonempty_core`) and otherwise require
left-continuity of `α ↦ R_α` (`R_0 = ∅` and `R_α = ⋃_{β < α} R_β`) and intersection-closedness
of `α ↦ C_α^f(z)` (`f(Θ) ⊆ C_0^f(z)` and `C_α^f(z) ∩ f(Θ) = (⋂_{β < α} C_β^f(z)) ∩ f(Θ)`);
see `README.md` (`## Formalization Notes`).
-/

public section
noncomputable section
namespace Papers.arxiv_2507_09007
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

private lemma csSup_range_eq_of_forall_le {α : Type*} {f : α → ℝ} (a₀ : α) (h : ∀ a, f a ≤ f a₀) :
    sSup (Set.range f) = f a₀ :=
  le_antisymm (csSup_le ⟨f a₀, a₀, rfl⟩ (by rintro _ ⟨a, rfl⟩; exact h a))
    (le_csSup ⟨f a₀, by rintro _ ⟨a, rfl⟩; exact h a⟩ (mem_range_self a₀))

/-! ### 1. Normal Location-Scale Relative Likelihood and Pivotal Law -/

section NormalLocationScale

/-- Empirical sample mean `n⁻¹ ∑_{i=1}^n z_i` of `z : Fin n → ℝ`. -/
def empiricalMean {n : ℕ} (z : Fin n → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, z i
lemma empiricalMean_def {n : ℕ} (z : Fin n → ℝ) :
    empiricalMean z = (n : ℝ)⁻¹ * ∑ i : Fin n, z i := by rfl

/-- Maximum-likelihood empirical variance `n⁻¹ ∑_{i=1}^n (z_i - z̄)^2` of `z : Fin n → ℝ`. -/
def empiricalVariance {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (z i - empiricalMean z) ^ 2
lemma empiricalVariance_def {n : ℕ} (z : Fin n → ℝ) :
    empiricalVariance z = (n : ℝ)⁻¹ * ∑ i : Fin n, (z i - empiricalMean z) ^ 2 := by rfl

/-- Nonnegativity of `empiricalVariance`. -/
lemma empiricalVariance_nonneg {n : ℕ} (z : Fin n → ℝ) : 0 ≤ empiricalVariance z := by
  rw [empiricalVariance_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Joint Gaussian location-scale likelihood `∏_{i=1}^n φ_{θ_1, θ_2^2}(z_i)`. -/
def normalLocScaleLikelihood {n : ℕ} (θ : ℝ × {s : ℝ // 0 < s}) (z : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, gaussianPDFReal θ.1 (.mk (θ.2.1 ^ 2) (sq_nonneg _)) (z i)
lemma normalLocScaleLikelihood_def {n : ℕ} (θ : ℝ × {s : ℝ // 0 < s}) (z : Fin n → ℝ) :
    normalLocScaleLikelihood θ z =
      ∏ i : Fin n, gaussianPDFReal θ.1 (.mk (θ.2.1 ^ 2) (sq_nonneg _)) (z i) := by rfl

/-- Strict positivity of `normalLocScaleLikelihood`. -/
theorem normalLocScaleLikelihood_pos {n : ℕ} (θ : ℝ × {s : ℝ // 0 < s}) (z : Fin n → ℝ) :
    0 < normalLocScaleLikelihood θ z := by
  rw [normalLocScaleLikelihood_def]; exact Finset.prod_pos fun i _ ↦
    gaussianPDFReal_pos θ.1 _ (z i) (ne_of_apply_ne NNReal.toReal (pow_ne_zero 2 θ.2.2.ne'))

/-- Maximum likelihood estimator `(z̄, √σ̂²)` for the normal location-scale model when `σ̂² > 0`. -/
def normalLocScaleMLE {n : ℕ} (z : Fin n → ℝ) (hvar : 0 < empiricalVariance z) :
    ℝ × {s : ℝ // 0 < s} := (empiricalMean z, ⟨√(empiricalVariance z), Real.sqrt_pos.mpr hvar⟩)
lemma normalLocScaleMLE_def {n : ℕ} (z : Fin n → ℝ) (hvar : 0 < empiricalVariance z) :
    normalLocScaleMLE z hvar =
      (empiricalMean z, ⟨√(empiricalVariance z), Real.sqrt_pos.mpr hvar⟩) := by rfl

private lemma sum_sub_sq_eq_empirical {n : ℕ} [NeZero n] (z : Fin n → ℝ) (μ : ℝ) :
    ∑ i : Fin n, (z i - μ) ^ 2 =
      (n : ℝ) * empiricalVariance z + (n : ℝ) * (empiricalMean z - μ) ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsz : ∑ i : Fin n, z i = (n : ℝ) * empiricalMean z := by rw [empiricalMean_def]; field_simp
  have hsv : ∑ i : Fin n, (z i - empiricalMean z) ^ 2 = (n : ℝ) * empiricalVariance z := by
    rw [empiricalVariance_def]; field_simp
  simp_rw [show ∀ i : Fin n, (z i - μ) ^ 2 =
      ((z i - empiricalMean z) ^ 2 + 2 * (empiricalMean z - μ) * (z i - empiricalMean z)) +
        (empiricalMean z - μ) ^ 2 from fun _ ↦ by ring]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsv, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hsz]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma normalLocScaleLikelihood_closedForm {n : ℕ} [NeZero n]
    (θ : ℝ × {s : ℝ // 0 < s}) (z : Fin n → ℝ) :
    normalLocScaleLikelihood θ z = ((√(2 * Real.pi) * θ.2.1)⁻¹) ^ n *
      Real.exp (-(n : ℝ) * (empiricalMean z - θ.1) ^ 2 / (2 * θ.2.1 ^ 2) -
        (n : ℝ) * empiricalVariance z / (2 * θ.2.1 ^ 2)) := by
  have hsqrt : √(2 * Real.pi * θ.2.1 ^ 2) = √(2 * Real.pi) * θ.2.1 := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq θ.2.2.le]
  rw [normalLocScaleLikelihood_def]; simp_rw [gaussianPDFReal_def]
  change (∏ i : Fin n,
    (√(2 * Real.pi * θ.2.1 ^ 2))⁻¹ * Real.exp (-(z i - θ.1) ^ 2 / (2 * θ.2.1 ^ 2))) = _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsqrt,
    ← Real.exp_sum]; congr 2; simp_rw [neg_div]
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, sum_sub_sq_eq_empirical z θ.1]
  have hs2 : 2 * θ.2.1 ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 θ.2.2.ne')
  field_simp [hs2]; ring

private lemma normalLocScaleLikelihood_div_mle {n : ℕ} [NeZero n] {z : Fin n → ℝ}
    (hvar : 0 < empiricalVariance z) (θ : ℝ × {s : ℝ // 0 < s}) :
    normalLocScaleLikelihood θ z / normalLocScaleLikelihood (normalLocScaleMLE z hvar) z =
      (empiricalVariance z / θ.2.1 ^ 2) ^ ((n : ℝ) / 2) *
        Real.exp (-(n : ℝ) * (empiricalMean z - θ.1) ^ 2 / (2 * θ.2.1 ^ 2) -
          ((n : ℝ) / 2) * (empiricalVariance z / θ.2.1 ^ 2 - 1)) := by
  have hs : 0 < θ.2.1 := θ.2.2
  have hpi : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [normalLocScaleLikelihood_closedForm θ z,
    normalLocScaleLikelihood_closedForm (normalLocScaleMLE z hvar) z]
  have hratio_pow : ((√(2 * Real.pi) * θ.2.1)⁻¹) ^ n /
      ((√(2 * Real.pi) * (normalLocScaleMLE z hvar).2.1)⁻¹) ^ n =
        (empiricalVariance z / θ.2.1 ^ 2) ^ ((n : ℝ) / 2) := by
    rw [normalLocScaleMLE_def, ← div_pow]
    have hbase : (√(2 * Real.pi) * θ.2.1)⁻¹ / (√(2 * Real.pi) * √(empiricalVariance z))⁻¹ =
        (empiricalVariance z / θ.2.1 ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div hvar.le, Real.sqrt_sq hs.le]
      field_simp [hpi, hs.ne', (Real.sqrt_pos.mpr hvar).ne']
    rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hvar.le (sq_nonneg _))]
    congr 1; ring
  rw [mul_div_mul_comm, hratio_pow, ← Real.exp_sub]; congr 2
  simp only [normalLocScaleMLE_def, Real.sq_sqrt hvar.le]
  have hv2 : 2 * empiricalVariance z ≠ 0 := by positivity
  have hs2 : 2 * θ.2.1 ^ 2 ≠ 0 := by positivity
  field_simp [hv2, hs2]; ring

/-- Global maximization of `normalLocScaleLikelihood · z` at `normalLocScaleMLE z hvar`. -/
theorem normalLocScaleLikelihood_le_mle {n : ℕ} [NeZero n] {z : Fin n → ℝ}
    (hvar : 0 < empiricalVariance z) (θ : ℝ × {s : ℝ // 0 < s}) :
    normalLocScaleLikelihood θ z ≤ normalLocScaleLikelihood (normalLocScaleMLE z hvar) z := by
  rw [← div_le_one (normalLocScaleLikelihood_pos (normalLocScaleMLE z hvar) z),
    normalLocScaleLikelihood_div_mle hvar θ]
  set x : ℝ := empiricalVariance z / θ.2.1 ^ 2
  have hrpow : x ^ ((n : ℝ) / 2) ≤ Real.exp (((n : ℝ) / 2) * (x - 1)) :=
    (Real.rpow_le_rpow (div_pos hvar (pow_pos θ.2.2 2)).le
      (by simpa using Real.add_one_le_exp (x - 1)) (by positivity)).trans_eq
      (by rw [← Real.exp_mul, mul_comm])
  have hexp_le : Real.exp (-(n : ℝ) * (empiricalMean z - θ.1) ^ 2 / (2 * θ.2.1 ^ 2) -
      ((n : ℝ) / 2) * (x - 1)) ≤ Real.exp (-(((n : ℝ) / 2) * (x - 1))) := by
    have hsq : -(n : ℝ) * (empiricalMean z - θ.1) ^ 2 / (2 * θ.2.1 ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (sq_nonneg _))
        (by positivity)
    exact Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul hrpow hexp_le (Real.exp_nonneg _) (Real.exp_nonneg _)).trans_eq
    (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

/-- Exact closed-form relative likelihood for the normal location-scale model when `σ̂² > 0`. -/
theorem relativeLikelihood_normalLocScaleLikelihood {n : ℕ} [NeZero n] {z : Fin n → ℝ}
    (hvar : 0 < empiricalVariance z) (θ : ℝ × {s : ℝ // 0 < s}) :
    relativeLikelihood normalLocScaleLikelihood z θ =
      (empiricalVariance z / θ.2.1 ^ 2) ^ ((n : ℝ) / 2) *
        Real.exp (-(n : ℝ) * (empiricalMean z - θ.1) ^ 2 / (2 * θ.2.1 ^ 2) -
          ((n : ℝ) / 2) * (empiricalVariance z / θ.2.1 ^ 2 - 1)) := by
  rw [relativeLikelihood_def, csSup_range_eq_of_forall_le (normalLocScaleMLE z hvar)
    (normalLocScaleLikelihood_le_mle hvar), normalLocScaleLikelihood_div_mle hvar θ]

private lemma not_bddAbove_normalLocScale_of_var_eq_zero {n : ℕ} [NeZero n] {z : Fin n → ℝ}
    (hvar0 : empiricalVariance z = 0) :
    ¬ BddAbove (Set.range fun ϑ : ℝ × {s : ℝ // 0 < s} ↦ normalLocScaleLikelihood ϑ z) := by
  rintro ⟨M, hM⟩; set B : ℝ := max M 1 + 1
  have hB_pos : 1 < B := lt_of_le_of_lt (le_max_right M 1) (by linarith)
  have hpi_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  let ϑ : ℝ × {s : ℝ // 0 < s} := (empiricalMean z, ⟨(√(2 * Real.pi) * B)⁻¹, by positivity⟩)
  have hval : normalLocScaleLikelihood ϑ z = B ^ n := by
    rw [normalLocScaleLikelihood_closedForm ϑ z]
    simp only [ϑ, hvar0, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div,
      Real.exp_zero, mul_one]
    have hbase : (√(2 * Real.pi) * (√(2 * Real.pi) * B)⁻¹)⁻¹ = B := by
      field_simp [hpi_pos.ne', (zero_lt_one.trans hB_pos).ne']
    rw [hbase]
  linarith [hval ▸ hM (mem_range_self ϑ), le_self_pow₀ hB_pos.le (NeZero.ne n), le_max_left M 1]

/-- Pivotal distribution invariance of the normal location-scale relative likelihood. -/
theorem map_relativeLikelihood_normalLocScaleLikelihood_eq {n : ℕ} [NeZero n]
    (θ : ℝ × {s : ℝ // 0 < s}) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal θ.1 (.mk (θ.2.1 ^ 2) (sq_nonneg _))).map
        (fun z ↦ relativeLikelihood normalLocScaleLikelihood z θ) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun u ↦ relativeLikelihood normalLocScaleLikelihood u (0, ⟨1, zero_lt_one⟩)) := by
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun u i ↦ θ.1 + θ.2.1 * u i
  have hT_meas : Measurable T := measurable_pi_iff.mpr fun i ↦
    measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  have h1d : (gaussianReal 0 1).map (fun x : ℝ ↦ θ.1 + θ.2.1 * x) =
      gaussianReal θ.1 (.mk (θ.2.1 ^ 2) (sq_nonneg _)) := by
    calc (gaussianReal 0 1).map (fun x : ℝ ↦ θ.1 + θ.2.1 * x)
        = ((gaussianReal 0 1).map (θ.2.1 * ·)).map (θ.1 + ·) :=
            (Measure.map_map (measurable_const.add measurable_id)
              (measurable_const.mul measurable_id)).symm
      _ = gaussianReal θ.1 (.mk (θ.2.1 ^ 2) (sq_nonneg _)) := by
            rw [gaussianReal_map_const_mul, gaussianReal_map_const_add]; simp
  have hpi_map : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map T =
      Measure.pi fun _ : Fin n ↦ gaussianReal θ.1 (.mk (θ.2.1 ^ 2) (sq_nonneg _)) := by
    have : ∀ _ : Fin n,
        SigmaFinite ((gaussianReal 0 1).map (fun x : ℝ ↦ θ.1 + θ.2.1 * x)) := fun _ ↦ by
      rw [h1d]; infer_instance
    simpa only [T, h1d] using Measure.pi_map_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1)
      (f := fun _ (x : ℝ) ↦ θ.1 + θ.2.1 * x)
      (fun _ ↦ (measurable_const.add (measurable_const.mul measurable_id)).aemeasurable)
  have hmean_T : ∀ u : Fin n → ℝ, empiricalMean (T u) = θ.1 + θ.2.1 * empiricalMean u := fun u ↦ by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    simp only [empiricalMean_def, T, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn]
  have hvar_T : ∀ u : Fin n → ℝ, empiricalVariance (T u) = θ.2.1 ^ 2 * empiricalVariance u :=
    fun u ↦ by
      simp only [empiricalVariance_def, hmean_T u, T]
      simp_rw [show ∀ i : Fin n,
          θ.1 + θ.2.1 * u i - (θ.1 + θ.2.1 * empiricalMean u) = θ.2.1 * (u i - empiricalMean u)
        from fun _ ↦ by ring, mul_pow, ← Finset.mul_sum]; ring
  have hR_comp : (fun z ↦ relativeLikelihood normalLocScaleLikelihood z θ) ∘ T =
      fun u ↦ relativeLikelihood normalLocScaleLikelihood u (0, ⟨1, zero_lt_one⟩) := by
    ext u; simp only [Function.comp_apply]
    rcases (empiricalVariance_nonneg u).eq_or_lt with h0 | hpos
    · rw [relativeLikelihood_def, relativeLikelihood_def, Real.sSup_of_not_bddAbove
        (not_bddAbove_normalLocScale_of_var_eq_zero (by rw [hvar_T u, ← h0, mul_zero])),
        Real.sSup_of_not_bddAbove (not_bddAbove_normalLocScale_of_var_eq_zero h0.symm),
        div_zero, div_zero]
    · rw [relativeLikelihood_normalLocScaleLikelihood
          (by rw [hvar_T u]; exact mul_pos (pow_pos θ.2.2 2) hpos) θ,
        relativeLikelihood_normalLocScaleLikelihood hpos (0, ⟨1, zero_lt_one⟩), hvar_T u, hmean_T u]
      have hs : θ.2.1 ≠ 0 := θ.2.2.ne'
      have hs2 : θ.2.1 ^ 2 ≠ 0 := pow_ne_zero 2 hs
      congr 1; exacts [by rw [mul_div_cancel_left₀ _ hs2, one_pow, div_one],
        by congr 1; field_simp [hs, hs2]; ring]
  have hmeas_R : Measurable fun z : Fin n → ℝ ↦
      relativeLikelihood normalLocScaleLikelihood z θ := by
    have hmean_m : Measurable (empiricalMean (n := n)) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
    have hvar_m : Measurable (empiricalVariance (n := n)) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).sub hmean_m).pow_const 2)
    have hform : (fun z : Fin n → ℝ ↦ relativeLikelihood normalLocScaleLikelihood z θ) =
        fun z ↦ if 0 < empiricalVariance z then (empiricalVariance z / θ.2.1 ^ 2) ^ ((n : ℝ) / 2) *
          Real.exp (-(n : ℝ) * (empiricalMean z - θ.1) ^ 2 / (2 * θ.2.1 ^ 2) -
            ((n : ℝ) / 2) * (empiricalVariance z / θ.2.1 ^ 2 - 1)) else 0 := by
      ext z; split_ifs with hz; exacts [relativeLikelihood_normalLocScaleLikelihood hz θ,
        by rw [relativeLikelihood_def, Real.sSup_of_not_bddAbove
          (not_bddAbove_normalLocScale_of_var_eq_zero
            (le_antisymm (not_lt.mp hz) (empiricalVariance_nonneg z))), div_zero]]
    rw [hform]
    exact Measurable.ite (measurableSet_lt measurable_const hvar_m)
      (((hvar_m.div_const _).pow_const _).mul (Real.measurable_exp.comp
        (((measurable_const.mul ((hmean_m.sub_const _).pow_const 2)).div_const _).sub
          (measurable_const.mul ((hvar_m.div_const _).sub_const 1))))) measurable_const
  rw [← hpi_map, Measure.map_map hmeas_R hT_meas, hR_comp]

end NormalLocationScale

/-! ### 2. Logistic Binomial Regression Log-Odds Identity -/

section LogisticRegression

/-- Standard logistic distribution function `F(u) = (1 + exp(-u))⁻¹`. -/
def logisticCdf (u : ℝ) : ℝ := (1 + Real.exp (-u))⁻¹
lemma logisticCdf_def (u : ℝ) : logisticCdf u = (1 + Real.exp (-u))⁻¹ := by rfl

/-- Every value of `logisticCdf` lies strictly in `(0, 1)`. -/
theorem logisticCdf_mem_Ioo (u : ℝ) : logisticCdf u ∈ Ioo (0 : ℝ) 1 := by
  rw [logisticCdf_def]; have h1 : 1 < 1 + Real.exp (-u) := lt_add_of_pos_right 1 (Real.exp_pos _)
  exact ⟨inv_pos.mpr (zero_lt_one.trans h1), inv_lt_one_of_one_lt₀ h1⟩

/-- Exact log-odds inversion identity `log (F(u) / (1 - F(u))) = u` for `logisticCdf`. -/
theorem log_odds_logisticCdf (u : ℝ) : Real.log (logisticCdf u / (1 - logisticCdf u)) = u := by
  rw [logisticCdf_def]
  have hquot : (1 + Real.exp (-u))⁻¹ / (1 - (1 + Real.exp (-u))⁻¹) = Real.exp u := by
    rw [Real.exp_neg]; have he : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    have h1 : 1 + (Real.exp u)⁻¹ ≠ 0 := by positivity
    field_simp [he, h1]; ring
  rw [hquot, Real.log_exp]

/-- Linear log-odds identity for binomial logistic regression at covariate `x`. -/
theorem log_odds_logisticRegression (θ₁ θ₂ x : ℝ) :
    Real.log (logisticCdf (θ₁ + θ₂ * x) / (1 - logisticCdf (θ₁ + θ₂ * x))) = θ₁ + θ₂ * x :=
  log_odds_logisticCdf (θ₁ + θ₂ * x)

/-- Specialization of the logistic regression log-odds identity at `x = 31` degrees Fahrenheit. -/
theorem log_odds_challenger_31 (θ₁ θ₂ : ℝ) :
    Real.log (logisticCdf (θ₁ + θ₂ * 31) / (1 - logisticCdf (θ₁ + θ₂ * 31))) = θ₁ + θ₂ * 31 :=
  log_odds_logisticCdf (θ₁ + θ₂ * 31)

end LogisticRegression

/-! ### 3. Multinomial Simplex Likelihood, MLE, and Finite-Sample Strong Validity -/

section MultinomialSimplex

/-- Multinomial likelihood kernel `L_z(θ) = ∏_{k=1}^K θ_k^{z_k}` on
`Convexity.StdSimplex ℝ≥0 (Fin K)`. -/
def multinomialLikelihoodKernel {K : ℕ} (θ : Convexity.StdSimplex ℝ≥0 (Fin K))
    (z : Fin K → ℕ) : ℝ := ∏ k : Fin K, (θ.weights k : ℝ) ^ (z k)
lemma multinomialLikelihoodKernel_def {K : ℕ} (θ : Convexity.StdSimplex ℝ≥0 (Fin K))
    (z : Fin K → ℕ) :
    multinomialLikelihoodKernel θ z = ∏ k : Fin K, (θ.weights k : ℝ) ^ (z k) := by rfl

/-- Nonnegativity of `multinomialLikelihoodKernel`. -/
lemma multinomialLikelihoodKernel_nonneg {K : ℕ} (θ : Convexity.StdSimplex ℝ≥0 (Fin K))
    (z : Fin K → ℕ) : 0 ≤ multinomialLikelihoodKernel θ z := by
  rw [multinomialLikelihoodKernel_def]
  exact Finset.prod_nonneg fun _ _ ↦ pow_nonneg (NNReal.coe_nonneg _) _

/-- Empirical relative-frequency simplex point `θ̂_k = z_k / ∑_j z_j` for positive total count. -/
def empiricalMultinomialSimplex {K : ℕ} (z : Fin K → ℕ) (hz : 0 < ∑ k : Fin K, z k) :
    Convexity.StdSimplex ℝ≥0 (Fin K) where
  weights := Finsupp.equivFunOnFinite.symm fun k ↦ (z k : ℝ≥0) / (∑ j : Fin K, (z j : ℝ≥0))
  nonneg := zero_le
  total := by
    have hsum_ne : (∑ j : Fin K, (z j : ℝ≥0)) ≠ 0 := by exact_mod_cast hz.ne'
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.sum_div]; exact div_self hsum_ne
lemma empiricalMultinomialSimplex_def {K : ℕ} (z : Fin K → ℕ) (hz : 0 < ∑ k : Fin K, z k) :
    (empiricalMultinomialSimplex z hz).weights =
      Finsupp.equivFunOnFinite.symm fun k ↦ (z k : ℝ≥0) / (∑ j : Fin K, (z j : ℝ≥0)) := by rfl
@[simp, grind =]
lemma empiricalMultinomialSimplex_weights {K : ℕ} (z : Fin K → ℕ) (hz : 0 < ∑ k : Fin K, z k)
    (k : Fin K) : ((empiricalMultinomialSimplex z hz).weights k : ℝ) =
      (z k : ℝ) / (∑ j : Fin K, (z j : ℝ)) := by simp [empiricalMultinomialSimplex_def]

/-- Strict positivity of `multinomialLikelihoodKernel` at `empiricalMultinomialSimplex z hz`. -/
theorem multinomialLikelihoodKernel_empirical_pos {K : ℕ} (z : Fin K → ℕ)
    (hz : 0 < ∑ k : Fin K, z k) :
    0 < multinomialLikelihoodKernel (empiricalMultinomialSimplex z hz) z := by
  rw [multinomialLikelihoodKernel_def]
  have hn_pos : (0 : ℝ) < ∑ j : Fin K, (z j : ℝ) := by exact_mod_cast hz
  refine Finset.prod_pos fun k _ ↦ ?_; rw [empiricalMultinomialSimplex_weights]
  rcases Nat.eq_zero_or_pos (z k) with h0 | hpos
  · simp [h0]
  · exact pow_pos (div_pos (Nat.cast_pos.mpr hpos) hn_pos) _

/-- Global maximization of `multinomialLikelihoodKernel · z` at `empiricalMultinomialSimplex`. -/
theorem multinomialLikelihoodKernel_le_empirical {K : ℕ} (z : Fin K → ℕ)
    (hz : 0 < ∑ k : Fin K, z k) (θ : Convexity.StdSimplex ℝ≥0 (Fin K)) :
    multinomialLikelihoodKernel θ z ≤
      multinomialLikelihoodKernel (empiricalMultinomialSimplex z hz) z := by
  classical
  set n : ℝ := ∑ j : Fin K, (z j : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast hz
  let S : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ z k ≠ 0
  have hprod_S : ∀ φ : Convexity.StdSimplex ℝ≥0 (Fin K),
      multinomialLikelihoodKernel φ z = ∏ k ∈ S, (φ.weights k : ℝ) ^ (z k) := fun φ ↦ by
    rw [multinomialLikelihoodKernel_def]
    exact (Finset.prod_subset (Finset.filter_subset _ _) fun k _ hkS ↦ by
      simp [show z k = 0 by simpa [S] using hkS]).symm
  rw [hprod_S θ, hprod_S (empiricalMultinomialSimplex z hz)]
  have hemp_pos : 0 < ∏ k ∈ S, ((empiricalMultinomialSimplex z hz).weights k : ℝ) ^ (z k) :=
    hprod_S (empiricalMultinomialSimplex z hz) ▸ multinomialLikelihoodKernel_empirical_pos z hz
  rw [← div_le_one hemp_pos, ← Finset.prod_div_distrib]
  have hterm_le : ∀ k ∈ S,
      ((θ.weights k : ℝ) ^ (z k)) / (((empiricalMultinomialSimplex z hz).weights k : ℝ) ^ (z k)) ≤
        Real.exp (n * (θ.weights k : ℝ) - (z k : ℝ)) := fun k hkS ↦ by
    have hzk_pos : (0 : ℝ) < (z k : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.mem_filter.mp hkS).2)
    rw [empiricalMultinomialSimplex_weights, ← div_pow, show (θ.weights k : ℝ) / ((z k : ℝ) / n) =
      n * (θ.weights k : ℝ) / (z k : ℝ) by field_simp [hn_pos.ne', hzk_pos.ne']]
    set t : ℝ := n * (θ.weights k : ℝ) / (z k : ℝ)
    calc t ^ (z k)
        ≤ (Real.exp (t - 1)) ^ (z k) := pow_le_pow_left₀
            (div_nonneg (mul_nonneg hn_pos.le (NNReal.coe_nonneg _)) hzk_pos.le)
            (by simpa using Real.add_one_le_exp (t - 1)) (z k)
      _ = Real.exp ((z k : ℝ) * (t - 1)) := (Real.exp_nat_mul (t - 1) (z k)).symm
      _ = Real.exp (n * (θ.weights k : ℝ) - (z k : ℝ)) := by
          congr 1; dsimp only [t]; field_simp [hzk_pos.ne']
  refine (Finset.prod_le_prod₀
    (fun k _ ↦ div_nonneg (pow_nonneg (NNReal.coe_nonneg _) _) (pow_nonneg (NNReal.coe_nonneg _) _))
    hterm_le).trans ?_
  rw [← Real.exp_sum, Real.exp_le_one_iff, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_z_S : ∑ k ∈ S, (z k : ℝ) = n := Finset.sum_subset (Finset.filter_subset _ _)
    fun k _ hkS ↦ by simp [show z k = 0 by simpa [S] using hkS]
  have hsum_θ_le : ∑ k ∈ S, (θ.weights k : ℝ) ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ NNReal.coe_nonneg _).trans_eq <| by
      rw [← NNReal.coe_sum, θ.total_of_fintype, NNReal.coe_one]
  rw [hsum_z_S]; nlinarith

/-- Exact closed-form multinomial relative likelihood for positive counts `∀ k, 0 < z k`. -/
theorem relativeLikelihood_multinomialLikelihoodKernel {K : ℕ} [NeZero K] {z : Fin K → ℕ}
    (hz : ∀ k : Fin K, 0 < z k) (θ : Convexity.StdSimplex ℝ≥0 (Fin K)) :
    relativeLikelihood multinomialLikelihoodKernel z θ =
      ∏ k : Fin K, (((∑ j : Fin K, (z j : ℝ)) * (θ.weights k : ℝ)) / (z k : ℝ)) ^ (z k) := by
  have hsum_pos : 0 < ∑ k : Fin K, z k := lt_of_lt_of_le (hz ⟨0, NeZero.pos K⟩)
    (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (z k)) (Finset.mem_univ _))
  rw [relativeLikelihood_def, csSup_range_eq_of_forall_le
    (empiricalMultinomialSimplex z hsum_pos) (multinomialLikelihoodKernel_le_empirical z hsum_pos),
    multinomialLikelihoodKernel_def, multinomialLikelihoodKernel_def, ← Finset.prod_div_distrib]
  have hn_ne : (∑ j : Fin K, (z j : ℝ)) ≠ 0 := by exact_mod_cast hsum_pos.ne'
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hzk_ne : (z k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hz k).ne'
  rw [empiricalMultinomialSimplex_weights, ← div_pow]; congr 1; field_simp [hn_ne, hzk_ne]

/-- Proportionality invariance between `multinomialMeasure` PMF and
`multinomialLikelihoodKernel`. -/
theorem relativeLikelihood_multinomialMeasure_eq_kernel {K n : ℕ} {z : Fin K → ℕ}
    (hz : ∑ k : Fin K, z k = n) (θ : Convexity.StdSimplex ℝ≥0 (Fin K)) :
    relativeLikelihood (fun ϑ w ↦ (TauCeti.Probability.multinomialMeasure n ϑ).real {w}) z θ =
      relativeLikelihood multinomialLikelihoodKernel z θ := by
  let c : ℝ := (n.factorial : ℝ) / ∏ k : Fin K, ((z k).factorial : ℝ)
  have hc : 0 < c := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (Finset.prod_pos fun k _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (z k)))
  have hpmf : (fun ϑ : Convexity.StdSimplex ℝ≥0 (Fin K) ↦
      (TauCeti.Probability.multinomialMeasure n ϑ).real {z}) =
      fun ϑ ↦ c * multinomialLikelihoodKernel ϑ z := by
    ext ϑ; simp only [TauCeti.Probability.multinomialMeasure_real_singleton, hz, ↓reduceIte,
      multinomialLikelihoodKernel_def, c]
  rw [relativeLikelihood_eq_relativeContour, relativeLikelihood_eq_relativeContour, hpmf]
  exact congrFun (relativeContour_const_mul hc) θ

/-- Exact finite-sample strong validity of the multinomial possibilistic IM. -/
theorem stronglyValid_multinomialIMContour (K n : ℕ) :
    IsStronglyValidContour
      (fun θ : Convexity.StdSimplex ℝ≥0 (Fin K) ↦ TauCeti.Probability.multinomialMeasure n θ)
      (possibilisticIMContour
        (fun θ ↦ TauCeti.Probability.multinomialMeasure n θ) multinomialLikelihoodKernel) := by
  have : ∀ θ : Convexity.StdSimplex ℝ≥0 (Fin K),
      IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure n θ) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n
  rw [isStronglyValidContour_iff_forall]; intro α hα θ
  simp_rw [possibilisticIMContour_eq_scoreContour]
  exact measureReal_scoreContour_le _ _ θ (measurable_of_countable _).aemeasurable hα.1

/-- Possibility-contour normality of the multinomial possibilistic IM on `{z | ∑ k, z k = n}`. -/
theorem isPossibilityContour_multinomialIMContour {K n : ℕ} (hn : 0 < n) {z : Fin K → ℕ}
    (hz : ∑ k : Fin K, z k = n) :
    IsPossibilityContour (possibilisticIMContour
      (fun θ : Convexity.StdSimplex ℝ≥0 (Fin K) ↦ TauCeti.Probability.multinomialMeasure n θ)
      multinomialLikelihoodKernel z) := by
  have hz_pos : 0 < ∑ k : Fin K, z k := hz ▸ hn
  let θHat := empiricalMultinomialSimplex z hz_pos
  have hP : ∀ θ : Convexity.StdSimplex ℝ≥0 (Fin K),
      IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure n θ) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n
  have hR_one : relativeLikelihood multinomialLikelihoodKernel z θHat = 1 := by
    rw [relativeLikelihood_def,
      csSup_range_eq_of_forall_le θHat (multinomialLikelihoodKernel_le_empirical z hz_pos),
      div_self (multinomialLikelihoodKernel_empirical_pos z hz_pos).ne']
  have hR_le_one : ∀ w : Fin K → ℕ,
      relativeLikelihood multinomialLikelihoodKernel w θHat ≤ 1 := fun w ↦ by
    rw [relativeLikelihood_def]
    rcases (Real.sSup_nonneg (s := Set.range fun ϑ ↦ multinomialLikelihoodKernel ϑ w)
      (by rintro _ ⟨ϑ, rfl⟩; exact multinomialLikelihoodKernel_nonneg ϑ w)).eq_or_lt with h0 | hp
    · simp [← h0]
    · refine (div_le_one hp).mpr (le_csSup ⟨1, ?_⟩ (mem_range_self _))
      rintro _ ⟨ϑ, rfl⟩; dsimp only; rw [multinomialLikelihoodKernel_def]
      exact Finset.prod_le_one₀ (fun _ _ ↦ pow_nonneg (NNReal.coe_nonneg _) _) fun k _ ↦
        pow_le_one₀ (NNReal.coe_nonneg _) (NNReal.coe_le_one.mpr (ϑ.weights_apply_le_one k))
  rw [funext (possibilisticIMContour_eq_scoreContour _ _ z)]
  exact isPossibilityContour_scoreContour _ _ z hP
    ⟨θHat, Filter.Eventually.of_forall fun w ↦ hR_one ▸ hR_le_one w⟩

end MultinomialSimplex

/-! ### 4. Possibilistic Characterization of Frequentist Tests and Confidence Procedures -/

section FrequentistCharacterization

/-- Equivalence of `< α` and `≤ α` sublevel probability calibration across `α ∈ [0, 1]`. -/
theorem forall_measureReal_lt_le_iff_forall_measureReal_le_le {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (W : Z → ℝ) :
    (∀ α ∈ Icc (0 : ℝ) 1, μ.real {z : Z | W z < α} ≤ α) ↔
      (∀ α ∈ Icc (0 : ℝ) 1, μ.real {z : Z | W z ≤ α} ≤ α) := by
  refine ⟨fun h α hα ↦ ?_, fun h α hα ↦ ?_⟩
  · rcases hα.2.eq_or_lt with rfl | hlt1
    · exact measureReal_le_one
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let β : ℝ := min (α + ε) 1
      have hαβ : α < β := lt_min (lt_add_of_pos_right α hε) hlt1
      have hsub : {z : Z | W z ≤ α} ⊆ {z : Z | W z < β} := fun _ hz ↦
        Set.mem_ofPred_eq.mpr ((Set.mem_ofPred_eq.mp hz).trans_lt hαβ)
      exact (measureReal_mono hsub).trans
        ((h β ⟨hα.1.trans hαβ.le, min_le_right _ _⟩).trans (min_le_left _ _))
  · have hsub : {z : Z | W z < α} ⊆ {z : Z | W z ≤ α} := fun _ hz ↦
      Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hz))
    exact (measureReal_mono hsub).trans (h α hα)

/-- Possibility contour associated with null hypothesis `H₀` and rejection family `R`. -/
def testCharContour {Z TT : Type*} (H₀ : Set TT) (R : ℝ → Set Z) (z : Z) (θ : TT) : ℝ :=
  by classical exact if θ ∈ H₀ then sSup {β ∈ Icc (0 : ℝ) 1 | z ∉ R β} else 1
lemma testCharContour_def {Z TT : Type*} (H₀ : Set TT) (R : ℝ → Set Z) (z : Z) (θ : TT) :
    testCharContour H₀ R z θ =
      (by classical exact if θ ∈ H₀ then sSup {β ∈ Icc (0 : ℝ) 1 | z ∉ R β} else 1) := by rfl

/-- Evaluation of `possibilityMeasure (testCharContour H₀ R z)` on a nonempty null `H₀`. -/
theorem possibilityMeasure_testCharContour_null {Z TT : Type*} {H₀ : Set TT} (hH₀ : H₀.Nonempty)
    (R : ℝ → Set Z) (z : Z) :
    possibilityMeasure (testCharContour H₀ R z) H₀ = sSup {β ∈ Icc (0 : ℝ) 1 | z ∉ R β} := by
  classical
  have himg : testCharContour H₀ R z '' H₀ = {sSup {β ∈ Icc (0 : ℝ) 1 | z ∉ R β}} := by
    ext y; simp only [mem_image, mem_singleton_iff, testCharContour_def]
    exact ⟨by rintro ⟨θ, hθ, rfl⟩; simp [hθ],
      fun hy ↦ let ⟨θ₀, hθ₀⟩ := hH₀; ⟨θ₀, hθ₀, by simp [hθ₀, hy]⟩⟩
  rw [possibilityMeasure_def, himg, csSup_singleton]

/-- Unconditional validity and conservative sandwich bounds for frequentist hypothesis tests. -/
theorem testCharContour_valid_and_sandwich {Z TT : Type*} [MeasurableSpace Z]
    (P : TT → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)] {H₀ : Set TT}
    (hH₀ : H₀.Nonempty) (hH₀c : H₀ᶜ.Nonempty) {R : ℝ → Set Z}
    (hnest : ∀ ⦃α α' : ℝ⦄, α ∈ Icc (0 : ℝ) 1 → α' ∈ Icc (0 : ℝ) 1 → α < α' → R α ⊆ R α')
    (hsize : ∀ α ∈ Icc (0 : ℝ) 1, sSup ((fun θ : TT ↦ (P θ).real (R α)) '' H₀) ≤ α) :
    (∀ z : Z, IsPossibilityContour (testCharContour H₀ R z)) ∧
      IsStronglyValidContour P (testCharContour H₀ R) ∧
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ z : Z,
        (possibilityMeasure (testCharContour H₀ R z) H₀ < α → z ∈ R α) ∧
          (z ∈ R α → possibilityMeasure (testCharContour H₀ R z) H₀ ≤ α) := by
  classical
  have hs_mem : ∀ z : Z, sSup {β ∈ Icc (0 : ℝ) 1 | z ∉ R β} ∈ Icc (0 : ℝ) 1 := fun z ↦
    ⟨Real.sSup_nonneg (by rintro _ ⟨hβ, _⟩; exact hβ.1),
      Real.sSup_le (by rintro _ ⟨hβ, _⟩; exact hβ.2) zero_le_one⟩
  have hlt_imp_mem : ∀ {α : ℝ}, α ∈ Icc (0 : ℝ) 1 → ∀ {z : Z},
      sSup {β ∈ Icc (0 : ℝ) 1 | z ∉ R β} < α → z ∈ R α := by
    intro α hα z hlt; by_contra hz_not
    exact not_lt_of_ge (le_csSup ⟨1, by rintro _ ⟨hβ, _⟩; exact hβ.2⟩
      (show α ∈ {β ∈ Icc (0 : ℝ) 1 | z ∉ R β} from ⟨hα, hz_not⟩)) hlt
  refine ⟨fun z ↦ ?_, ?_, fun α hα z ↦ ?_⟩
  · obtain ⟨θ₁, hθ₁⟩ := hH₀c
    refine isPossibilityContour_of_exists_eq_one (fun θ ↦ ?_)
      ⟨θ₁, by simp [testCharContour_def, show θ₁ ∉ H₀ from hθ₁]⟩
    rw [testCharContour_def]; split_ifs; exacts [hs_mem z, ⟨zero_le_one, le_rfl⟩]
  · rw [isStronglyValidContour_iff_forall]; intro α hα θ
    refine (forall_measureReal_lt_le_iff_forall_measureReal_le_le (P θ)
      (fun z ↦ testCharContour H₀ R z θ)).mp (fun β hβ ↦ ?_) α hα
    by_cases hθ : θ ∈ H₀
    · have hsub : {z : Z | testCharContour H₀ R z θ < β} ⊆ R β := fun z hz ↦ by
        simp only [Set.mem_ofPred_eq, testCharContour_def, hθ, ↓reduceIte] at hz
        exact hlt_imp_mem hβ hz
      have hθ_le : (P θ).real (R β) ≤ sSup ((fun ϑ : TT ↦ (P ϑ).real (R β)) '' H₀) :=
        le_csSup ⟨1, by rintro _ ⟨ϑ, -, rfl⟩; exact measureReal_le_one⟩ ⟨θ, hθ, rfl⟩
      exact (measureReal_mono hsub).trans (hθ_le.trans (hsize β hβ))
    · have hempty : {z : Z | testCharContour H₀ R z θ < β} = ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, testCharContour_def,
          hθ, ↓reduceIte, not_lt]; exact hβ.2
      simp [hempty, hβ.1]
  · rw [possibilityMeasure_testCharContour_null hH₀ R z]
    refine ⟨hlt_imp_mem hα, fun hz ↦ Real.sSup_le (fun β hβ ↦ ?_) hα.1⟩
    by_contra hlt; push Not at hlt; exact hβ.2 (hnest hα hβ.1 hlt hz)

/-- Strictly nested closed rejection regions `R_α = ∅` (`α ≤ 0`) and `R_α = [0, α]` (`α > 0`). -/
def closedUniformRejectionRegion (α : ℝ) : Set ℝ := if α ≤ 0 then ∅ else Icc 0 α
lemma closedUniformRejectionRegion_def (α : ℝ) :
    closedUniformRejectionRegion α = if α ≤ 0 then ∅ else Icc 0 α := by rfl

/-- Boundary counterexample for the unqualified test-characterization biconditional. -/
theorem not_test_char_iff_without_leftContinuity :
    let P : Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure 0 1
    let H₀ : Set (Fin 2) := {0}
    (∀ θ : Fin 2, IsProbabilityMeasure (P θ)) ∧ H₀.Nonempty ∧ H₀ᶜ.Nonempty ∧
      (∀ ⦃α α' : ℝ⦄, α ∈ Icc (0 : ℝ) 1 → α' ∈ Icc (0 : ℝ) 1 → α < α' →
        closedUniformRejectionRegion α ⊂ closedUniformRejectionRegion α') ∧
      (∀ α ∈ Icc (0 : ℝ) 1,
        sSup ((fun θ : Fin 2 ↦ (P θ).real (closedUniformRejectionRegion α)) '' H₀) ≤ α) ∧
      ¬ ∃ π : ℝ → Fin 2 → ℝ, ∀ α ∈ Icc (0 : ℝ) 1, ∀ z : ℝ,
          z ∈ closedUniformRejectionRegion α ↔ possibilityMeasure (π z) H₀ < α := by
  refine ⟨fun _ ↦ inferInstance, ⟨0, rfl⟩, ⟨1, by decide⟩, ?_, ?_, ?_⟩
  · intro α α' hα hα' hlt; have hα'_pos : 0 < α' := hα.1.trans_lt hlt
    simp only [closedUniformRejectionRegion_def, not_le.mpr hα'_pos, ↓reduceIte]
    rcases hα.1.eq_or_lt with rfl | hα_pos
    · simp only [le_refl, ↓reduceIte, ssubset_iff_subset_ne]; refine ⟨empty_subset _, fun h ↦ ?_⟩
      have hmem : α' ∈ (∅ : Set ℝ) := h.symm ▸ ⟨hα'_pos.le, le_rfl⟩; exact hmem
    · simp only [not_le.mpr hα_pos, ↓reduceIte, ssubset_iff_subset_ne]
      refine ⟨Icc_subset_Icc_right hlt.le, fun h ↦ ?_⟩
      have hmem : α' ∈ Icc 0 α := h ▸ ⟨hα'_pos.le, le_rfl⟩; exact not_lt_of_ge hmem.2 hlt
  · intro α hα; simp only [image_singleton, csSup_singleton, closedUniformRejectionRegion_def]
    rcases hα.1.eq_or_lt with rfl | hα_pos
    · simp
    · simp only [not_le.mpr hα_pos, ↓reduceIte]
      refine ((cdf_eq_real (TauCeti.Probability.uniformMeasure 0 1) α ▸
        measureReal_mono Icc_subset_Iic_self)).trans ?_
      rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one α]
      simp only [not_le.mpr hα_pos, ↓reduceIte]
      split_ifs with h1; exacts [le_antisymm hα.2 h1 ▸ le_rfl, by linarith]
  · rintro ⟨π, hiff⟩; set u : ℝ := possibilityMeasure (π (1 / 2)) {(0 : Fin 2)}
    have hu_lt : u < 1 / 2 := (hiff (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2)).mp
      (by rw [closedUniformRejectionRegion_def]; norm_num)
    set β : ℝ := max (1 / 4) ((u + 1 / 2) / 2)
    have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (le_max_left _ _)
    have hβ_lt : β < 1 / 2 := max_lt (by norm_num) (by linarith)
    have hmem_β : (1 / 2 : ℝ) ∈ closedUniformRejectionRegion β :=
      (hiff β ⟨hβ_pos.le, hβ_lt.le.trans (by norm_num)⟩ (1 / 2)).mpr
        ((by linarith : u < (u + 1 / 2) / 2).trans_le (le_max_right _ _))
    simp only [closedUniformRejectionRegion_def, not_le.mpr hβ_pos, ↓reduceIte] at hmem_β
    exact not_lt_of_ge hmem_β.2 hβ_lt

/-- Sharp repaired test characterization under left-continuity on `(0, 1]`. -/
theorem test_char_repaired_iff {Z TT : Type*} [MeasurableSpace Z]
    (P : TT → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)] {H₀ : Set TT}
    (hH₀ : H₀.Nonempty) (hH₀c : H₀ᶜ.Nonempty) {R : ℝ → Set Z}
    (hnest : ∀ ⦃α α' : ℝ⦄, α ∈ Icc (0 : ℝ) 1 → α' ∈ Icc (0 : ℝ) 1 → α < α' → R α ⊆ R α')
    (hsize : ∀ α ∈ Icc (0 : ℝ) 1, sSup ((fun θ : TT ↦ (P θ).real (R α)) '' H₀) ≤ α) :
    (∃ π : Z → TT → ℝ, (∀ z : Z, IsPossibilityContour (π z)) ∧ IsStronglyValidContour P π ∧
        ∀ α ∈ Icc (0 : ℝ) 1, ∀ z : Z, z ∈ R α ↔ possibilityMeasure (π z) H₀ < α) ↔
      (R 0 = ∅ ∧ ∀ α ∈ Ioc (0 : ℝ) 1, R α = ⋃ β ∈ Ico (0 : ℝ) α, R β) := by
  refine ⟨?_, fun ⟨hR0, hleft⟩ ↦ ?_⟩
  · rintro ⟨π, hcont, -, hiff⟩
    have hnn : ∀ z : Z, 0 ≤ possibilityMeasure (π z) H₀ :=
      fun z ↦ possibilityMeasure_nonneg (hcont z).nonneg H₀
    refine ⟨?_, fun α hα ↦ ?_⟩
    · ext z; simp only [mem_empty_iff_false, iff_false]
      exact fun hz ↦ not_lt_of_ge (hnn z) ((hiff 0 ⟨le_rfl, zero_le_one⟩ z).mp hz)
    · ext z; simp only [mem_iUnion, exists_prop]
      refine ⟨fun hz ↦ ?_, fun ⟨β, hβ, hzβ⟩ ↦
        hnest ⟨hβ.1, hβ.2.le.trans hα.2⟩ ⟨hα.1.le, hα.2⟩ hβ.2 hzβ⟩
      have hlt : possibilityMeasure (π z) H₀ < α := (hiff α ⟨hα.1.le, hα.2⟩ z).mp hz
      have hnnz : 0 ≤ possibilityMeasure (π z) H₀ := hnn z
      set β : ℝ := (possibilityMeasure (π z) H₀ + α) / 2 with hβ_def
      have hβ_mem : β ∈ Ico (0 : ℝ) α := ⟨by linarith [hα.1], by linarith⟩
      exact ⟨β, hβ_mem, (hiff β ⟨hβ_mem.1, hβ_mem.2.le.trans hα.2⟩ z).mpr (by linarith)⟩
  · obtain ⟨hcont, hval, hsand⟩ := testCharContour_valid_and_sandwich P hH₀ hH₀c hnest hsize
    refine ⟨testCharContour H₀ R, hcont, hval, fun α hα z ↦ ⟨fun hz ↦ ?_, (hsand α hα z).1⟩⟩
    rcases hα.1.eq_or_lt with rfl | hα_pos
    · rw [hR0] at hz; exact False.elim hz
    · rw [hleft α ⟨hα_pos, hα.2⟩, mem_iUnion₂] at hz; obtain ⟨β, hβ, hzβ⟩ := hz
      exact ((hsand β ⟨hβ.1, hβ.2.le.trans hα.2⟩ z).2 hzβ).trans_lt hβ.2

/-- Possibility contour associated with feature map `f` and confidence family `C`. -/
def confCharContour {Z TT Phi : Type*} (f : TT → Phi) (C : ℝ → Z → Set Phi)
    (z : Z) (θ : TT) : ℝ := sSup {β ∈ Icc (0 : ℝ) 1 | f θ ∈ C β z}
lemma confCharContour_def {Z TT Phi : Type*} (f : TT → Phi) (C : ℝ → Z → Set Phi)
    (z : Z) (θ : TT) : confCharContour f C z θ = sSup {β ∈ Icc (0 : ℝ) 1 | f θ ∈ C β z} := by rfl

/-- Unconditional validity and conservative sandwich bounds for frequentist confidence sets. -/
theorem confCharContour_valid_and_sandwich {Z TT Phi : Type*} [MeasurableSpace Z]
    (P : TT → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)] (f : TT → Phi) {C : ℝ → Z → Set Phi}
    (hnest : ∀ (z : Z) ⦃α α' : ℝ⦄,
      α ∈ Icc (0 : ℝ) 1 → α' ∈ Icc (0 : ℝ) 1 → α < α' → C α' z ⊆ C α z)
    (hcore : ∀ z : Z, ((⋂ α ∈ Icc (0 : ℝ) 1, C α z) ∩ Set.range f).Nonempty)
    (hcov : ∀ α ∈ Icc (0 : ℝ) 1,
      sSup (Set.range fun θ : TT ↦ (P θ).real {z : Z | f θ ∉ C α z}) ≤ α) :
    (∀ z : Z, IsPossibilityContour (confCharContour f C z)) ∧
      IsStronglyValidContour P (confCharContour f C) ∧
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ (z : Z) (θ : TT),
        (f θ ∈ C α z → α ≤ confCharContour f C z θ) ∧
          (α < confCharContour f C z θ → f θ ∈ C α z) := by
  have h01 : ∀ (z : Z) (θ : TT),
      0 ≤ confCharContour f C z θ ∧ confCharContour f C z θ ≤ 1 := fun z θ ↦ by
    rw [confCharContour_def]
    exact ⟨Real.sSup_nonneg (by rintro _ ⟨hβ, _⟩; exact hβ.1),
      Real.sSup_le (by rintro _ ⟨hβ, _⟩; exact hβ.2) zero_le_one⟩
  have hmem_imp_le : ∀ {α : ℝ}, α ∈ Icc (0 : ℝ) 1 → ∀ {z : Z} {θ : TT},
      f θ ∈ C α z → α ≤ confCharContour f C z θ := by
    intro α hα z θ hmem; rw [confCharContour_def]
    exact le_csSup ⟨1, by rintro _ ⟨hβ, _⟩; exact hβ.2⟩ ⟨hα, hmem⟩
  refine ⟨fun z ↦ ?_, ?_, fun α hα z θ ↦ ⟨hmem_imp_le hα, fun hlt ↦ ?_⟩⟩
  · obtain ⟨_, ⟨hmem_inter, ⟨θ₀, rfl⟩⟩⟩ := hcore z
    exact isPossibilityContour_of_exists_eq_one (h01 z) ⟨θ₀, le_antisymm (h01 z θ₀).2
      (hmem_imp_le ⟨zero_le_one, le_rfl⟩ (mem_iInter₂.mp hmem_inter 1 ⟨zero_le_one, le_rfl⟩))⟩
  · rw [isStronglyValidContour_iff_forall]; intro α hα θ
    refine (forall_measureReal_lt_le_iff_forall_measureReal_le_le (P θ)
      (fun z ↦ confCharContour f C z θ)).mp (fun β hβ ↦ ?_) α hα
    have hsub : {z : Z | confCharContour f C z θ < β} ⊆ {z : Z | f θ ∉ C β z} :=
      fun z hz hmem ↦ not_lt_of_ge (hmem_imp_le hβ hmem) hz
    have hθ_le : (P θ).real {z : Z | f θ ∉ C β z} ≤
        sSup (Set.range fun ϑ : TT ↦ (P ϑ).real {z : Z | f ϑ ∉ C β z}) :=
      le_csSup ⟨1, by rintro _ ⟨ϑ, rfl⟩; exact measureReal_le_one⟩ ⟨θ, rfl⟩
    exact (measureReal_mono hsub).trans (hθ_le.trans (hcov β hβ))
  · rw [confCharContour_def] at hlt
    have hne : {β ∈ Icc (0 : ℝ) 1 | f θ ∈ C β z}.Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hlt
      exact not_lt_of_ge hα.1 hlt
    obtain ⟨β, ⟨hβ_mem, hfβ⟩, hαβ⟩ :=
      (lt_csSup_iff ⟨1, by rintro _ ⟨hβ, _⟩; exact hβ.2⟩ hne).mp hlt
    exact hnest z hα hβ_mem hαβ hfβ

/-- Strictly nested open confidence intervals for `Unif(θ - 1/2, θ + 1/2)`. -/
def uniformOpenConfSet (α z : ℝ) : Set ℝ :=
  if α ≤ 0 then univ else insert z (Ioo (z - (1 - α) / 2) (z + (1 - α) / 2))
lemma uniformOpenConfSet_def (α z : ℝ) : uniformOpenConfSet α z =
    if α ≤ 0 then univ else insert z (Ioo (z - (1 - α) / 2) (z + (1 - α) / 2)) := by rfl

/-- Boundary counterexample for the unqualified confidence-set characterization biconditional. -/
theorem not_conf_char_iff_without_upperClosed :
    let P : ℝ → Measure ℝ := fun θ ↦ TauCeti.Probability.uniformMeasure (θ - 1 / 2) (θ + 1 / 2)
    (∀ θ : ℝ, IsProbabilityMeasure (P θ)) ∧
      (∀ (z : ℝ) ⦃α α' : ℝ⦄, α ∈ Icc (0 : ℝ) 1 → α' ∈ Icc (0 : ℝ) 1 → α < α' →
        uniformOpenConfSet α' z ⊂ uniformOpenConfSet α z) ∧
      (∀ z : ℝ, (⋂ α ∈ Icc (0 : ℝ) 1, uniformOpenConfSet α z).Nonempty) ∧
      (∀ α ∈ Icc (0 : ℝ) 1,
        sSup (Set.range fun θ : ℝ ↦ (P θ).real {z : ℝ | id θ ∉ uniformOpenConfSet α z}) ≤ α) ∧
      ¬ ∃ π : ℝ → ℝ → ℝ, ∀ α ∈ Icc (0 : ℝ) 1, ∀ z θ : ℝ,
          id θ ∈ uniformOpenConfSet α z ↔ α ≤ π z θ := by
  refine ⟨fun θ ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith),
    ?_, ?_, ?_, ?_⟩
  · intro z α α' hα hα' hlt; have hα'_pos : 0 < α' := hα.1.trans_lt hlt
    simp only [uniformOpenConfSet_def, not_le.mpr hα'_pos, ↓reduceIte]
    rcases hα.1.eq_or_lt with rfl | hα_pos
    · simp only [le_refl, ↓reduceIte, ssubset_iff_subset_ne]; refine ⟨subset_univ _, fun h ↦ ?_⟩
      rcases mem_insert_iff.mp (h ▸ mem_univ (z + 1)) with heq | hIoo
      exacts [by linarith, by linarith [hIoo.2]]
    · simp only [not_le.mpr hα_pos, ↓reduceIte, ssubset_iff_subset_ne]
      refine ⟨insert_subset_insert (Ioo_subset_Ioo (by linarith) (by linarith)), fun h ↦ ?_⟩
      set y : ℝ := z + ((1 - α) + (1 - α')) / 4 with hy_def
      have hy_α : y ∈ insert z (Ioo (z - (1 - α) / 2) (z + (1 - α) / 2)) :=
        mem_insert_of_mem z (show y ∈ Ioo _ _ from ⟨by linarith [hα'.2], by linarith⟩)
      rcases mem_insert_iff.mp (h ▸ hy_α) with heq | hIoo
      exacts [by linarith [hα'.2], by linarith [hIoo.2]]
  · intro z; refine ⟨z, mem_iInter₂.mpr fun α _ ↦ ?_⟩
    rw [uniformOpenConfSet_def]; split_ifs; exacts [trivial, mem_insert _ _]
  · intro α hα; refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨θ, rfl⟩
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (θ - 1 / 2) (θ + 1 / 2)) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
    rcases hα.1.eq_or_lt with rfl | hα_pos
    · have hempty : {z : ℝ | id θ ∉ uniformOpenConfSet 0 z} = ∅ := by
        ext z; simp [uniformOpenConfSet_def]
      dsimp only; rw [hempty, measureReal_empty]
    · rcases hα.2.eq_or_lt with rfl | hα_lt1
      · exact measureReal_le_one
      · have hab : θ - 1 / 2 < θ + 1 / 2 := by linarith
        have hset : {z : ℝ | id θ ∉ uniformOpenConfSet α z} ⊆
            Iic (θ - (1 - α) / 2) ∪ Ici (θ + (1 - α) / 2) := fun z hz ↦ by
          simp only [Set.mem_ofPred_eq, id_eq, uniformOpenConfSet_def, not_le.mpr hα_pos,
            ↓reduceIte, mem_insert_iff, mem_Ioo, not_or, not_and_or, not_lt] at hz
          rcases hz.2 with hz1 | hz2
          exacts [Or.inr (mem_Ici.mpr (by linarith)), Or.inl (mem_Iic.mpr (by linarith))]
        have hleft : (TauCeti.Probability.uniformMeasure (θ - 1 / 2) (θ + 1 / 2)).real
            (Iic (θ - (1 - α) / 2)) = α / 2 := by
          rw [← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure hab]
          simp only [show ¬ θ - (1 - α) / 2 ≤ θ - 1 / 2 by linarith,
            show ¬ θ + 1 / 2 ≤ θ - (1 - α) / 2 by linarith, ↓reduceIte]; ring
        have hright : (TauCeti.Probability.uniformMeasure (θ - 1 / 2) (θ + 1 / 2)).real
            (Ici (θ + (1 - α) / 2)) = α / 2 := by
          rw [Measure.real, TauCeti.Probability.uniformMeasure_Ici hab (by linarith),
            ENNReal.toReal_ofReal (show 0 ≤ (θ + 1 / 2 - (θ + (1 - α) / 2)) /
              (θ + 1 / 2 - (θ - 1 / 2)) by ring_nf; linarith)]; ring
        dsimp only; exact (measureReal_mono hset).trans
          ((measureReal_union_le _ _).trans (by rw [hleft, hright]; linarith))
  · rintro ⟨π, hiff⟩
    have hu_lt : π 0 (1 / 4) < 1 / 2 := not_le.mp (mt
      (hiff (1 / 2) ⟨by norm_num, by norm_num⟩ 0 (1 / 4)).mpr
      (by rw [uniformOpenConfSet_def]; norm_num [mem_Ioo]))
    set β : ℝ := max (1 / 4) ((π 0 (1 / 4) + 1 / 2) / 2)
    have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (le_max_left _ _)
    have hβ_lt : β < 1 / 2 := max_lt (by norm_num) (by linarith)
    have hmem_β : id (1 / 4 : ℝ) ∈ uniformOpenConfSet β 0 := by
      simp only [uniformOpenConfSet_def, not_le.mpr hβ_pos, ↓reduceIte, id_eq]
      exact mem_insert_of_mem 0 (show (1 / 4 : ℝ) ∈ Ioo _ _ from ⟨by linarith, by linarith⟩)
    exact not_lt_of_ge ((hiff β ⟨hβ_pos.le, hβ_lt.le.trans (by norm_num)⟩ 0 (1 / 4)).mp hmem_β)
      ((by linarith : π 0 (1 / 4) < (π 0 (1 / 4) + 1 / 2) / 2).trans_le (le_max_right _ _))

/-- Sharp repaired confidence-set characterization under intersection-closedness on `(0, 1]`. -/
theorem conf_char_repaired_iff {Z TT Phi : Type*} [MeasurableSpace Z]
    (P : TT → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)] (f : TT → Phi) {C : ℝ → Z → Set Phi}
    (hnest : ∀ (z : Z) ⦃α α' : ℝ⦄,
      α ∈ Icc (0 : ℝ) 1 → α' ∈ Icc (0 : ℝ) 1 → α < α' → C α' z ⊆ C α z)
    (hcore : ∀ z : Z, ((⋂ α ∈ Icc (0 : ℝ) 1, C α z) ∩ Set.range f).Nonempty)
    (hcov : ∀ α ∈ Icc (0 : ℝ) 1,
      sSup (Set.range fun θ : TT ↦ (P θ).real {z : Z | f θ ∉ C α z}) ≤ α) :
    (∃ π : Z → TT → ℝ, (∀ z : Z, IsPossibilityContour (π z)) ∧ IsStronglyValidContour P π ∧
        ∀ α ∈ Icc (0 : ℝ) 1, ∀ (z : Z) (θ : TT), f θ ∈ C α z ↔ α ≤ π z θ) ↔
      ((∀ z : Z, Set.range f ⊆ C 0 z) ∧
        ∀ (z : Z), ∀ α ∈ Ioc (0 : ℝ) 1,
          C α z ∩ Set.range f = (⋂ β ∈ Ico (0 : ℝ) α, C β z) ∩ Set.range f) := by
  refine ⟨?_, fun ⟨hC0, hclosed⟩ ↦ ?_⟩
  · rintro ⟨π, hcont, -, hiff⟩; refine ⟨?_, fun z α hα ↦ ?_⟩
    · rintro z _ ⟨θ, rfl⟩; exact (hiff 0 ⟨le_rfl, zero_le_one⟩ z θ).mpr ((hcont z).nonneg θ)
    · ext φ
      refine ⟨fun ⟨hφC, hφr⟩ ↦ ⟨mem_iInter₂.mpr fun β hβ ↦
        hnest z ⟨hβ.1, hβ.2.le.trans hα.2⟩ ⟨hα.1.le, hα.2⟩ hβ.2 hφC, hφr⟩, ?_⟩
      rintro ⟨hinter, ⟨θ, rfl⟩⟩; refine ⟨(hiff α ⟨hα.1.le, hα.2⟩ z θ).mpr ?_, mem_range_self θ⟩
      by_contra hlt; push Not at hlt
      set β : ℝ := max (α / 2) ((π z θ + α) / 2)
      have hβ_mem : β ∈ Ico (0 : ℝ) α :=
        ⟨(lt_of_lt_of_le (by linarith [hα.1]) (le_max_left _ _)).le,
          max_lt (by linarith [hα.1]) (by linarith)⟩
      have hβ_le : β ≤ π z θ :=
        (hiff β ⟨hβ_mem.1, hβ_mem.2.le.trans hα.2⟩ z θ).mp (mem_iInter₂.mp hinter β hβ_mem)
      exact not_lt_of_ge hβ_le ((by linarith : π z θ < (π z θ + α) / 2).trans_le (le_max_right _ _))
  · obtain ⟨hcont, hval, hsand⟩ := confCharContour_valid_and_sandwich P f hnest hcore hcov
    refine ⟨confCharContour f C, hcont, hval,
      fun α hα z θ ↦ ⟨(hsand α hα z θ).1, fun hle ↦ ?_⟩⟩
    rcases hα.1.eq_or_lt with rfl | hα_pos
    · exact hC0 z (mem_range_self θ)
    · have hmem_inter : f θ ∈ (⋂ β ∈ Ico (0 : ℝ) α, C β z) ∩ Set.range f :=
        ⟨mem_iInter₂.mpr fun β hβ ↦
          (hsand β ⟨hβ.1, hβ.2.le.trans hα.2⟩ z θ).2 (hβ.2.trans_le hle), mem_range_self θ⟩
      rw [← hclosed z α ⟨hα_pos, hα.2⟩] at hmem_inter; exact hmem_inter.1

/-- Direct refutation of the literal strict-inequality characterization
`f θ ∈ C α z ↔ α < π z θ` at `α = 1` (`imreview.tex:1357`) whenever the confidence sets have a
nonempty core inside `Set.range f`: any `[0, 1]`-valued possibility contour satisfies `π z θ ≤ 1`,
so `{θ | 1 < π z θ} = ∅`, contradicting `((⋂ α ∈ Icc 0 1, C α z) ∩ Set.range f).Nonempty`. -/
theorem not_conf_char_strict_of_nonempty_core {Z TT Phi : Type*} (f : TT → Phi)
    {C : ℝ → Z → Set Phi} {z : Z}
    (hcore : ((⋂ α ∈ Icc (0 : ℝ) 1, C α z) ∩ Set.range f).Nonempty) :
    ¬ ∃ π : Z → TT → ℝ, IsPossibilityContour (π z) ∧
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ θ : TT, f θ ∈ C α z ↔ α < π z θ := by
  rintro ⟨π, hcont, hiff⟩
  obtain ⟨_, hmem_inter, θ, rfl⟩ := hcore
  have hmem1 : f θ ∈ C 1 z := mem_iInter₂.mp hmem_inter 1 ⟨zero_le_one, le_rfl⟩
  have hlt : 1 < π z θ := (hiff 1 ⟨zero_le_one, le_rfl⟩ θ).mp hmem1
  exact not_lt_of_ge (hcont.le_one θ) hlt

end FrequentistCharacterization

end Papers.arxiv_2507_09007
