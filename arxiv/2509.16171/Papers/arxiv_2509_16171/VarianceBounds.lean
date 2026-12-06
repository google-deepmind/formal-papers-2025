module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Sorci, "Analyzing and improving a
   classical Betti number estimation algorithm", arXiv:2509.16171v1,
   https://arxiv.org/abs/2509.16171. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2509_16171.MarkovChain

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Moments.SubGaussian

/-!
# Concentration Inequalities, Variance Bounds, and Corollaries

Formalization of Theorems 2, 3, and 5 and Corollaries 6 and 7 of `arXiv:2509.16171v1`:

- `hoeffding_inequality`, `hoeffding_iid_mean`: Theorem 2 (Hoeffding inequality,
  `main.tex:188-194`).
- `chebyshev_inequality`, `chebyshev_strict_lt`, `isEpsEtaEstimate_iid_mean_of_chebyshev`:
  Theorem 3 (Chebyshev inequality, `main.tex:196-202`).
- `secondMoment_ge_lower_bound`, `secondMoment_le_upper_bound`,
  `variance_pathEstimator_le_upper_bound`, `cbne_chebyshev_sample_complexity`:
  Theorem 5 (`main.tex:274-317`).
- `secondMoment_ge_spectral_lower_bound`: symmetrized-matrix spectral lower bound used for
  growing path lengths `\ell \to \infty`.
- `secondMoment_le_general`, `secondMoment_le_cliqueComplex`:
  Corollary 6 (`main.tex:346-366`).
- `secondMoment_bounds_of_dim_eq`, `variance_le_of_dim_eq`,
  `cor_var_bounds_asymp_counterexample`, `cor_var_bounds_asymp`:
  Corollary 7 (`main.tex:370-385`) together with a counterexample
  showing why `\delta(S_k) \in \Omega(n)` is needed for the asymptotic variance lower bound.
-/

public section

namespace Papers.arxiv_2509_16171

open MeasureTheory ProbabilityTheory Finset Filter Asymptotics

/-! ### Theorems 2 & 3: Hoeffding and Chebyshev Inequalities -/

/-- Theorem 2 (Hoeffding inequality, `main.tex:188-194`):
for independent bounded random variables `X_1, ..., X_q` taking values in `[a, b]` a.s.,
`\Pr[|\frac{1}{q}\sum_i X_i - \mu| \ge \epsilon] \le 2 \exp(-2 q \epsilon^2 / (b - a)^2)`. -/
theorem hoeffding_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q : ℕ} (hq : 0 < q) {a b ε : ℝ} (hε : 0 < ε)
    {X : Fin q → Ω → ℝ} (hindep : iIndepFun X μ)
    (hmeas : ∀ i : Fin q, AEMeasurable (X i) μ)
    (hbound : ∀ i : Fin q, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b) :
    μ.real {ω | ε ≤ |(q : ℝ)⁻¹ * (∑ i : Fin q, X i ω) -
        μ[fun ω ↦ (q : ℝ)⁻¹ * ∑ i : Fin q, X i ω]|} ≤
      2 * Real.exp (-2 * (q : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  by_cases hab : b = a
  · subst hab
    simp only [sub_self, sq, mul_zero, div_zero, Real.exp_zero, mul_one]
    calc
      μ.real {ω | ε ≤ |(q : ℝ)⁻¹ * (∑ i : Fin q, X i ω) -
          μ[fun ω ↦ (q : ℝ)⁻¹ * ∑ i : Fin q, X i ω]|}
        ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp
      _ ≤ 2 := by norm_num
  have hsubG : ∀ i : Fin q, HasSubgaussianMGF (fun ω ↦ X i ω - μ[X i]) ((‖b - a‖₊ / 2) ^ 2) μ :=
    fun i ↦ hasSubgaussianMGF_of_mem_Icc (hmeas i) (hbound i)
  have hint : ∀ i : Fin q, Integrable (X i) μ := by
    intro i
    have hsub := (hsubG i).integrable
    have hconst : Integrable (fun _ : Ω ↦ μ[X i]) μ := integrable_const _
    have hfun : X i = fun ω ↦ (X i ω - μ[X i]) + μ[X i] := funext fun ω ↦ by ring
    rw [hfun]
    exact hsub.add hconst
  have hmean :
      μ[fun ω ↦ (q : ℝ)⁻¹ * ∑ i : Fin q, X i ω] = (q : ℝ)⁻¹ * ∑ i : Fin q, μ[X i] := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
  have hindep_c : iIndepFun (fun i ω ↦ X i ω - μ[X i]) μ := by
    simpa [Function.comp_def] using
      hindep.comp (g := fun i x ↦ x - μ[X i]) (fun i ↦ measurable_id.sub_const _)
  have hindep_neg : iIndepFun (fun i ω ↦ -(X i ω - μ[X i])) μ := by
    simpa [Function.comp_def] using
      hindep_c.comp (g := fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hpos_tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_c
    (s := Finset.univ) (fun i _ ↦ hsubG i) (ε := (q : ℝ) * ε) (mul_nonneg hq_pos.le hε.le)
  have hneg_tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_neg
    (s := Finset.univ) (fun i _ ↦ (hsubG i).neg) (ε := (q : ℝ) * ε) (mul_nonneg hq_pos.le hε.le)
  have hexp_eq :
      -((q : ℝ) * ε) ^ 2 / (2 * ((∑ _i : Fin q, (‖b - a‖₊ / 2) ^ 2 : NNReal) : ℝ)) =
        -2 * (q : ℝ) * ε ^ 2 / (b - a) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    simp only [Real.norm_eq_abs, div_pow, sq_abs]
    have hba : (b - a) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hab)
    field_simp [hq_pos.ne', hba]
  rw [hexp_eq] at hpos_tail hneg_tail
  have hsub_set :
      {ω | ε ≤ |(q : ℝ)⁻¹ * (∑ i : Fin q, X i ω) -
          μ[fun ω ↦ (q : ℝ)⁻¹ * ∑ i : Fin q, X i ω]|} ⊆
        {ω | (q : ℝ) * ε ≤ ∑ i : Fin q, (X i ω - μ[X i])} ∪
        {ω | (q : ℝ) * ε ≤ ∑ i : Fin q, -(X i ω - μ[X i])} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rw [hmean, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.mpr hq_pos)] at hω
    have hmul : (q : ℝ) * ε ≤ |∑ i : Fin q, (X i ω - μ[X i])| := by
      have := mul_le_mul_of_nonneg_left hω hq_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul] at this
    rcases le_or_gt 0 (∑ i : Fin q, (X i ω - μ[X i])) with hnn | hneg
    · left; rwa [abs_of_nonneg hnn] at hmul
    · right; rw [Finset.sum_neg_distrib]; rwa [abs_of_neg hneg] at hmul
  calc
    μ.real {ω | ε ≤ |(q : ℝ)⁻¹ * (∑ i : Fin q, X i ω) -
        μ[fun ω ↦ (q : ℝ)⁻¹ * ∑ i : Fin q, X i ω]|}
      ≤ μ.real ({ω | (q : ℝ) * ε ≤ ∑ i : Fin q, (X i ω - μ[X i])} ∪
          {ω | (q : ℝ) * ε ≤ ∑ i : Fin q, -(X i ω - μ[X i])}) :=
        measureReal_mono hsub_set
    _ ≤ μ.real {ω | (q : ℝ) * ε ≤ ∑ i : Fin q, (X i ω - μ[X i])} +
          μ.real {ω | (q : ℝ) * ε ≤ ∑ i : Fin q, -(X i ω - μ[X i])} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (q : ℝ) * ε ^ 2 / (b - a) ^ 2) +
          Real.exp (-2 * (q : ℝ) * ε ^ 2 / (b - a) ^ 2) :=
        add_le_add hpos_tail hneg_tail
    _ = 2 * Real.exp (-2 * (q : ℝ) * ε ^ 2 / (b - a) ^ 2) := by ring

/-- Hoeffding inequality specialized to `q` i.i.d. bounded samples drawn from a product measure
`Measure.pi (fun _ : Fin q ↦ ν)`. -/
theorem hoeffding_iid_mean {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {q : ℕ} (hq : 0 < q) {a b ε : ℝ} (hε : 0 < ε)
    {X : Ω → ℝ} (hmeas : Measurable X) (hbound : ∀ ω, X ω ∈ Set.Icc a b) :
    (Measure.pi fun _ : Fin q ↦ ν).real
        {ω : Fin q → Ω | ε ≤ |(q : ℝ)⁻¹ * (∑ i : Fin q, X (ω i)) - ν[X]|} ≤
      2 * Real.exp (-2 * (q : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  let P := Measure.pi fun _ : Fin q ↦ ν
  have hindep : iIndepFun (fun (i : Fin q) (ω : Fin q → Ω) ↦ X (ω i)) P :=
    (iIndepFun_pi (fun _ ↦ aemeasurable_id)).comp (fun _ ↦ X) (fun _ ↦ hmeas)
  have hmean_i : ∀ i : Fin q, P[fun ω ↦ X (ω i)] = ν[X] := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin q ↦ ν) i
    rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable hmeas.aestronglyMeasurable]
  have hmean_avg : P[fun ω ↦ (q : ℝ)⁻¹ * ∑ i : Fin q, X (ω i)] = ν[X] := by
    have hint : ∀ i : Fin q, Integrable (fun ω : Fin q → Ω ↦ X (ω i)) P := by
      intro i
      refine Integrable.of_bound (hmeas.comp (measurable_pi_apply i)).aestronglyMeasurable
        (max |a| |b|) (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hb := hbound (ω i)
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · exact (neg_le_neg (le_max_left |a| |b|)).trans
          ((neg_abs_le a).trans hb.1)
      · exact hb.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
    simp_rw [hmean_i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    field_simp [hq_ne]
  rw [← hmean_avg]
  exact hoeffding_inequality hq hε hindep
    (fun i ↦ (hmeas.comp (measurable_pi_apply i)).aemeasurable)
    (fun i ↦ Filter.Eventually.of_forall fun ω ↦ hbound (ω i))

/-- Theorem 3 (Chebyshev inequality, `main.tex:196-202`):
for any `L^2` random variable `X` and `ε > 0`,
`\Pr[|X - \mathbb{E}[X]| \ge \epsilon] \le \mathrm{Var}[X] / \epsilon^2`. -/
theorem chebyshev_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |X ω - μ[X]|} ≤ variance X μ / ε ^ 2 := by
  have h := meas_ge_le_variance_div_sq hX hε
  rw [measureReal_def]
  have hfin : ENNReal.ofReal (variance X μ / ε ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hto := ENNReal.toReal_mono hfin h
  rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg X μ) (sq_nonneg ε))] at hto

/-- Strict-inequality Chebyshev criterion: if `\mathrm{Var}[X] / \epsilon^2 \le \eta` with
`\epsilon, \eta > 0`, then `X` is an `(\epsilon, \eta)`-estimate of `\mathbb{E}[X]`
(strictly `\Pr[|X - \mathbb{E}[X]| > \epsilon] < \eta`, `main.tex:125, 210`). -/
theorem chebyshev_strict_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hvar : variance X μ / ε ^ 2 ≤ η) :
    IsEpsEtaEstimate μ X (μ[X]) ε η := by
  rw [isEpsEtaEstimate_iff]
  let A : Set Ω := {ω | ε < |X ω - μ[X]|}
  by_cases hA0 : μ A = 0
  · rw [measureReal_def, hA0, ENNReal.toReal_zero]
    exact hη
  · have hA_pos : 0 < μ.real A :=
      ENNReal.toReal_pos hA0 (measure_ne_top μ A)
    have hA_meas : NullMeasurableSet A μ := by
      have hm : AEMeasurable (fun ω ↦ |X ω - μ[X]|) μ :=
        continuous_abs.measurable.comp_aemeasurable
          (hX.aestronglyMeasurable.sub aestronglyMeasurable_const).aemeasurable
      exact hm.nullMeasurable measurableSet_Ioi
    have hsq_int : Integrable (fun ω ↦ (X ω - μ[X]) ^ 2) μ := by
      have hsub : MemLp (fun ω ↦ X ω - μ[X]) 2 μ := hX.sub (memLp_const _)
      simpa [Real.norm_eq_abs, sq_abs] using hsub.integrable_sq
    have hdiff_int : Integrable (fun ω ↦ (X ω - μ[X]) ^ 2 - ε ^ 2) (μ.restrict A) :=
      (hsq_int.sub (integrable_const _)).integrableOn
    have hdiff_pos_on : ∀ ω ∈ A, 0 < (X ω - μ[X]) ^ 2 - ε ^ 2 := by
      intro ω hω
      have habs : ε < |X ω - μ[X]| := hω
      have hsq : ε ^ 2 < |X ω - μ[X]| ^ 2 := sq_lt_sq' (by linarith) habs
      rw [sq_abs] at hsq
      linarith
    have hpos_int : 0 < ∫ ω in A, ((X ω - μ[X]) ^ 2 - ε ^ 2) ∂μ := by
      have hne : μ.restrict A ≠ 0 := by
        intro h0
        have := Measure.restrict_apply_univ (μ := μ) A
        rw [h0] at this
        exact hA0 this.symm
      have hsupp : ∀ᵐ ω ∂(μ.restrict A), 0 < (X ω - μ[X]) ^ 2 - ε ^ 2 :=
        (ae_restrict_iff'₀ hA_meas).mpr (Filter.Eventually.of_forall hdiff_pos_on)
      exact integral_pos_iff_support_of_nonneg_ae (hsupp.mono fun _ h ↦ h.le) hdiff_int |>.mpr <| by
        have hsub : Function.support (fun ω ↦ (X ω - μ[X]) ^ 2 - ε ^ 2) ⊇ A := by
          intro ω hω
          exact (hdiff_pos_on ω hω).ne'
        have hmu : (μ.restrict A) (Function.support fun ω ↦ (X ω - μ[X]) ^ 2 - ε ^ 2) ≥
            (μ.restrict A) A := measure_mono hsub
        rw [Measure.restrict_apply_self] at hmu
        exact pos_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hA0) hmu)
    have hsplit : ∫ ω in A, ((X ω - μ[X]) ^ 2 - ε ^ 2) ∂μ =
        (∫ ω in A, (X ω - μ[X]) ^ 2 ∂μ) - ε ^ 2 * μ.real A := by
      rw [integral_sub hsq_int.integrableOn (integrable_const _).integrableOn,
        setIntegral_const, smul_eq_mul, mul_comm]
    have hle_var : ∫ ω in A, (X ω - μ[X]) ^ 2 ∂μ ≤ variance X μ := by
      rw [variance_eq_integral hX.aemeasurable]
      exact setIntegral_le_integral hsq_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hlt_var : ε ^ 2 * μ.real A < variance X μ := by linarith
    have hdiv : μ.real A < variance X μ / ε ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hε)]
      linarith
    exact lt_of_lt_of_le hdiv hvar

/-- Sample mean of `N ≥ 1` i.i.d. `L^2` samples achieves an `(\epsilon, \eta)`-estimate whenever
`\mathrm{Var}[X] / (N \epsilon^2) \le \eta` (`main.tex:210-212`). -/
theorem isEpsEtaEstimate_iid_mean_of_chebyshev {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N) {X : Ω → ℝ} (hX : MemLp X 2 ν)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hvar : variance X ν / ((N : ℝ) * ε ^ 2) ≤ η) :
    IsEpsEtaEstimate (Measure.pi fun _ : Fin N ↦ ν)
      (fun ω : Fin N → Ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, X (ω i)) (ν[X]) ε η := by
  let P := Measure.pi fun _ : Fin N ↦ ν
  have hXi_mem : ∀ i : Fin N, MemLp (fun ω : Fin N → Ω ↦ X (ω i)) 2 P :=
    fun i ↦ hX.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N ↦ ν) i)
  have hsum_mem : MemLp (fun ω : Fin N → Ω ↦ ∑ i : Fin N, X (ω i)) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ hXi_mem i
  have havg_mem : MemLp (fun ω : Fin N → Ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, X (ω i)) 2 P :=
    hsum_mem.const_mul _
  have hmean : P[fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, X (ω i)] = ν[X] := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hXi_mem i).integrable one_le_two]
    have hmi : ∀ i : Fin N, P[fun ω ↦ X (ω i)] = ν[X] := by
      intro i
      have hmp := measurePreserving_eval (fun _ : Fin N ↦ ν) i
      have hmap : Measure.map (Function.eval i) P = ν := hmp.map_eq
      rw [← hmap]
      exact (integral_map (measurable_pi_apply i).aemeasurable
        (hmap.symm ▸ hX.aestronglyMeasurable)).symm
    simp_rw [hmi]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hN_ne]
  have hvar_avg : variance (fun ω : Fin N → Ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, X (ω i)) P =
      variance X ν / (N : ℝ) := by
    rw [variance_const_mul]
    have hsum_var : variance (fun ω : Fin N → Ω ↦ ∑ i : Fin N, X (ω i)) P =
        ∑ _i : Fin N, variance X ν := by
      have h := variance_sum_pi (μ := fun _ : Fin N ↦ ν) (X := fun _ ↦ X) (fun _ ↦ hX)
      have hfun : (∑ i : Fin N, fun ω : Fin N → Ω ↦ X (ω i)) =
          fun ω : Fin N → Ω ↦ ∑ i : Fin N, X (ω i) :=
        funext fun ω ↦ Finset.sum_apply ω Finset.univ _
      rw [hfun] at h
      simpa [P] using h
    rw [hsum_var]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hN_ne]
  rw [← hmean]
  refine chebyshev_strict_lt havg_mem hε hη ?_
  rw [hvar_avg, div_div]
  exact hvar

/-! ### Theorem 5: Second Moment and Variance Bounds -/

/-- Matrix powers of the row-stochastic transition matrix `P` remain entrywise nonnegative and
row-stochastic (`\sum_\tau (P^m)_{\sigma\tau} = 1`). -/
private lemma transitionMatrix_pow_nonneg_and_row_sum {n k : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) :
    ∀ m : ℕ,
      (∀ σ τ : KSimplex Γ k, 0 ≤ (transitionMatrix Γ k ^ m) σ τ) ∧
      (∀ σ : KSimplex Γ k, ∑ τ : KSimplex Γ k, (transitionMatrix Γ k ^ m) σ τ = 1) := by
  intro m
  induction m with
  | zero =>
    constructor
    · intro σ τ; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    · intro σ; simp [pow_zero, Matrix.one_apply]
  | succ m ih =>
    constructor
    · intro σ τ
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun ρ _ ↦ mul_nonneg (ih.1 σ ρ) (transitionMatrix_nonneg Γ ρ τ)
    · intro σ
      simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hrow : ∀ ρ : KSimplex Γ k,
          ∑ τ : KSimplex Γ k, (transitionMatrix Γ k ^ m) σ ρ * transitionMatrix Γ k ρ τ =
            (transitionMatrix Γ k ^ m) σ ρ := by
        intro ρ
        rw [← Finset.mul_sum, sum_transitionMatrix_row Γ ρ, mul_one]
      simp_rw [hrow]
      exact ih.2 σ

private lemma transitionMatrix_pow_le_one {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (m : ℕ) (σ τ : KSimplex Γ k) :
    (transitionMatrix Γ k ^ m) σ τ ≤ 1 := by
  have h := transitionMatrix_pow_nonneg_and_row_sum (k := k) Γ m
  calc
    (transitionMatrix Γ k ^ m) σ τ
      ≤ ∑ τ' : KSimplex Γ k, (transitionMatrix Γ k ^ m) σ τ' :=
        Finset.single_le_sum (fun τ' _ ↦ h.1 σ τ') (Finset.mem_univ τ)
    _ = 1 := h.2 σ

/-- Theorem 5, lower bound (`main.tex:278`):
for `k > 0`,
`(1 - \frac{d_{\mathrm{up}} + k + 1}{n})^\ell \frac{1}{|S_k|} \sum_\sigma \|H\ket{\sigma}\|_1^\ell
\le \mathbb{E}[|f_k(\overline{\bm{\sigma}})|^2]`. -/
theorem secondMoment_ge_lower_bound {n k ℓ : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (hk : 0 < k) [Nonempty (KSimplex Γ k)] :
    (1 - ((maxUpDegree Γ k : ℝ) + k + 1) / (n : ℝ)) ^ ℓ *
        ((Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
          ∑ σ : KSimplex Γ k, (colOneNormH Γ k σ) ^ ℓ) ≤
      ∫ ω, (pathEstimator Γ k ℓ ω) ^ 2 ∂(pathMeasure Γ k ℓ) := by
  obtain ⟨σ₀⟩ := ‹Nonempty (KSimplex Γ k)›
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := σ₀.val.card_le_univ
    rw [σ₀.card_eq, Fintype.card_fin] at this
    exact Nat.cast_pos.mpr (by omega)
  rw [integral_pathMeasure]
  let constPath : KSimplex Γ k → (Fin (ℓ + 1) → KSimplex Γ k) := fun σ _ ↦ σ
  have hinj : Function.Injective constPath := fun σ₁ σ₂ h ↦ congrFun h 0
  have hsub : Finset.univ.image constPath ⊆ Finset.univ := Finset.subset_univ _
  have hrestrict :
      ∑ σ : KSimplex Γ k, pathWeight Γ k ℓ (constPath σ) * (pathEstimator Γ k ℓ (constPath σ)) ^ 2 ≤
        ∑ ω : Fin (ℓ + 1) → KSimplex Γ k, pathWeight Γ k ℓ ω * (pathEstimator Γ k ℓ ω) ^ 2 := by
    calc
      ∑ σ : KSimplex Γ k,
          pathWeight Γ k ℓ (constPath σ) * (pathEstimator Γ k ℓ (constPath σ)) ^ 2
        = ∑ ω ∈ Finset.univ.image constPath,
            pathWeight Γ k ℓ ω * (pathEstimator Γ k ℓ ω) ^ 2 := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      _ ≤ ∑ ω : Fin (ℓ + 1) → KSimplex Γ k, pathWeight Γ k ℓ ω * (pathEstimator Γ k ℓ ω) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦
            mul_nonneg (pathWeight_nonneg Γ ω) (sq_nonneg _)
  have hconst_term : ∀ σ : KSimplex Γ k,
      pathWeight Γ k ℓ (constPath σ) * (pathEstimator Γ k ℓ (constPath σ)) ^ 2 =
        (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
          ((colOneNormH Γ k σ) ^ ℓ * (1 - ((upDegree Γ σ.val : ℝ) + k + 1) / (n : ℝ)) ^ ℓ) := by
    intro σ
    rw [pathWeight_eq, pathEstimator_sq]
    simp only [constPath, ↓reduceIte, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hdiag : |matrixH Γ k σ σ| = 1 - ((upDegree Γ σ.val : ℝ) + k + 1) / (n : ℝ) := by
      have hm : matrixH Γ k σ σ = 1 - ((upDegree Γ σ.val : ℝ) + k + 1) / (n : ℝ) := by
        rw [matrixH_apply, laplacianMatrix_apply_diag Γ hk σ]
        simp only [↓reduceIte]
        ring
      rw [hm]
      apply abs_of_nonneg
      have hle : (upDegree Γ σ.val : ℝ) + k + 1 ≤ (n : ℝ) := by
        exact_mod_cast (show upDegree Γ σ.val + k + 1 ≤ n by
          have := upDegree_add_succ_le Γ σ; omega)
      have := (div_le_one hn_pos).mpr hle
      linarith
    have hstep : transitionMatrix Γ k σ σ * (colOneNormH Γ k σ) ^ 2 =
        colOneNormH Γ k σ * (1 - ((upDegree Γ σ.val : ℝ) + k + 1) / (n : ℝ)) := by
      calc
        transitionMatrix Γ k σ σ * (colOneNormH Γ k σ) ^ 2
          = colOneNormH Γ k σ * (colOneNormH Γ k σ * transitionMatrix Γ k σ σ) := by ring
        _ = colOneNormH Γ k σ * |matrixH Γ k σ σ| := by rw [colOneNormH_mul_transitionMatrix]
        _ = colOneNormH Γ k σ * (1 - ((upDegree Γ σ.val : ℝ) + k + 1) / (n : ℝ)) := by rw [hdiag]
    calc
      (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * transitionMatrix Γ k σ σ ^ ℓ *
          ((colOneNormH Γ k σ) ^ 2) ^ ℓ
        = (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
            (transitionMatrix Γ k σ σ * (colOneNormH Γ k σ) ^ 2) ^ ℓ := by
          rw [mul_assoc, ← mul_pow]
      _ = (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
            (colOneNormH Γ k σ * (1 - ((upDegree Γ σ.val : ℝ) + k + 1) / (n : ℝ))) ^ ℓ := by
          rw [hstep]
      _ = (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
            ((colOneNormH Γ k σ) ^ ℓ * (1 - ((upDegree Γ σ.val : ℝ) + k + 1) / (n : ℝ)) ^ ℓ) := by
          rw [mul_pow]
  have hmax_nonneg : 0 ≤ 1 - ((maxUpDegree Γ k : ℝ) + k + 1) / (n : ℝ) := by
    have hle : (maxUpDegree Γ k : ℝ) + k + 1 ≤ (n : ℝ) := by
      exact_mod_cast (show maxUpDegree Γ k + k + 1 ≤ n by
        have := maxUpDegree_add_succ_le Γ (k := k); omega)
    have := (div_le_one hn_pos).mpr hle
    linarith
  have hsum_le :
      (1 - ((maxUpDegree Γ k : ℝ) + k + 1) / (n : ℝ)) ^ ℓ *
          ((Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
            ∑ σ : KSimplex Γ k, (colOneNormH Γ k σ) ^ ℓ) ≤
        ∑ σ : KSimplex Γ k,
          pathWeight Γ k ℓ (constPath σ) * (pathEstimator Γ k ℓ (constPath σ)) ^ 2 := by
    simp_rw [hconst_term, ← Finset.mul_sum]
    rw [mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (colOneNormH_nonneg Γ σ) ℓ)
    refine pow_le_pow_left₀ hmax_nonneg ?_ ℓ
    have hup_le : (upDegree Γ σ.val : ℝ) ≤ (maxUpDegree Γ k : ℝ) :=
      Nat.cast_le.mpr (upDegree_le_maxUpDegree Γ σ)
    have hdiv : ((upDegree Γ σ.val : ℝ) + k + 1) / (n : ℝ) ≤
        ((maxUpDegree Γ k : ℝ) + k + 1) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    linarith
  exact hsum_le.trans hrestrict

/-- Key path-probability marginal lemma in the proof of Theorem 5 (`main.tex:308`):
the total probability of all closed length-`ℓ` paths visiting `σ` at step `i` is
`\frac{1}{|S_k|} (P^\ell)_{\sigma\sigma} \le \frac{1}{|S_k|}`. -/
private lemma sum_closed_paths_at_step_le {n k ℓ : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (i : Fin ℓ) (σ : KSimplex Γ k) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin (ℓ + 1) → KSimplex Γ k ↦
        ω (Fin.last ℓ) = ω 0 ∧ ω i.castSucc = σ),
      pathWeight Γ k ℓ ω ≤ (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ := by
  let P := transitionMatrix Γ k
  have hprod_split : ∀ ω : Fin (ℓ + 1) → KSimplex Γ k,
      ∏ j : Fin ℓ, P (ω j.castSucc) (ω j.succ) =
        (∏ j : Fin i.val,
          P (ω ⟨j.val, by omega⟩) (ω ⟨j.val + 1, by omega⟩)) *
        (∏ j : Fin (ℓ - i.val),
          P (ω ⟨i.val + j.val, by omega⟩) (ω ⟨i.val + j.val + 1, by omega⟩)) := by
    intro ω
    let f : ℕ → ℝ := fun j ↦
      if h : j < ℓ then P (ω ⟨j, by omega⟩) (ω ⟨j + 1, by omega⟩) else 1
    have h1 : ∏ j : Fin ℓ, P (ω j.castSucc) (ω j.succ) = ∏ j ∈ Finset.range ℓ, f j := by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [f, j.isLt, ↓reduceDIte]
      rfl
    rw [h1]
    have hsplit : ℓ = i.val + (ℓ - i.val) := (Nat.add_sub_cancel' i.isLt.le).symm
    conv_lhs => rw [hsplit, Finset.prod_range_add]
    congr 1
    · rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj : j.val < ℓ := lt_trans j.isLt i.isLt
      simp only [f, hj, ↓reduceDIte]
    · rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj : i.val + j.val < ℓ := by omega
      simp only [f, hj, ↓reduceDIte]
  -- Map each closed path visiting `σ` at step `i` to a pair of paths:
  -- prefix of length `i` from `ω 0` to `σ`, and suffix of length `ℓ - i` from `σ` to `ω 0`.
  let prefixOf (ω : Fin (ℓ + 1) → KSimplex Γ k) : Fin (i.val + 1) → KSimplex Γ k :=
    fun j ↦ ω ⟨j.val, by omega⟩
  let suffixOf (ω : Fin (ℓ + 1) → KSimplex Γ k) : Fin (ℓ - i.val + 1) → KSimplex Γ k :=
    fun j ↦ ω ⟨i.val + j.val, by omega⟩
  have hweight_sum :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin (ℓ + 1) → KSimplex Γ k ↦
          ω (Fin.last ℓ) = ω 0 ∧ ω i.castSucc = σ),
        ∏ j : Fin ℓ, P (ω j.castSucc) (ω j.succ) =
      ∑ τ : KSimplex Γ k, (P ^ i.val) τ σ * (P ^ (ℓ - i.val)) σ τ := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun ω : Fin (ℓ + 1) → KSimplex Γ k ↦ ω 0) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hP_pow : ∀ (m : ℕ) (a b : KSimplex Γ k),
        (P ^ m) a b =
          ∑ π : {π : Fin (m + 1) → KSimplex Γ k // π 0 = a ∧ π (Fin.last m) = b},
            ∏ j : Fin m, P (π.1 j.castSucc) (π.1 j.succ) := by
      intro m a b
      have htr := matrix_pow_apply_eq_sum_paths P.transpose m a b
      have hpow_tr : (P.transpose ^ m) b a = (P ^ m) a b := by
        rw [← Matrix.transpose_pow, Matrix.transpose_apply]
      rw [hpow_tr] at htr
      exact htr
    rw [hP_pow i.val τ σ, hP_pow (ℓ - i.val) σ τ, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij
      (fun ω hω ↦
        (⟨prefixOf ω, by
            have h1 := (Finset.mem_filter.mp hω).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).2
            exact ⟨h1, h2.2⟩⟩,
         ⟨suffixOf ω, by
            have h1 := (Finset.mem_filter.mp hω).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).2
            refine ⟨?_, ?_⟩
            · change ω ⟨i.val + 0, _⟩ = σ
              rw [show (⟨i.val + 0, by omega⟩ : Fin (ℓ + 1)) = i.castSucc from Fin.ext (by simp)]
              exact h2.2
            · change ω ⟨i.val + (ℓ - i.val), _⟩ = τ
              rw [show (⟨i.val + (ℓ - i.val), by omega⟩ : Fin (ℓ + 1)) = Fin.last ℓ from
                Fin.ext (by simp)]
              rw [h2.1, h1]⟩))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · intro ω₁ _ ω₂ _ hpair
      have hp : prefixOf ω₁ = prefixOf ω₂ := congrArg (fun p ↦ p.1.1) hpair
      have hs : suffixOf ω₁ = suffixOf ω₂ := congrArg (fun p ↦ p.2.1) hpair
      funext r
      by_cases hr : r.val ≤ i.val
      · exact congrFun hp ⟨r.val, by omega⟩
      · have h := congrFun hs ⟨r.val - i.val, by omega⟩
        have hidx : (⟨i.val + (r.val - i.val), by omega⟩ : Fin (ℓ + 1)) = r := by
          ext; simp; omega
        simpa [suffixOf, hidx] using h
    · rintro ⟨⟨π₁, hπ₁0, hπ₁last⟩, ⟨π₂, hπ₂0, hπ₂last⟩⟩ _
      let ω : Fin (ℓ + 1) → KSimplex Γ k := fun r ↦
        if hr : r.val ≤ i.val then π₁ ⟨r.val, by omega⟩ else π₂ ⟨r.val - i.val, by omega⟩
      have hω0 : ω 0 = τ := by simp [ω, hπ₁0]
      have hωi : ω i.castSucc = σ := by
        simp only [ω, Fin.val_castSucc, le_refl, ↓reduceDIte]
        rwa [show (⟨i.val, by omega⟩ : Fin (i.val + 1)) = Fin.last i.val from Fin.ext rfl]
      have hωlast : ω (Fin.last ℓ) = τ := by
        have hnot : ¬ ℓ ≤ i.val := not_le.mpr i.isLt
        simp only [ω, Fin.val_last, hnot, ↓reduceDIte]
        rwa [show (⟨ℓ - i.val, by omega⟩ : Fin (ℓ - i.val + 1)) = Fin.last (ℓ - i.val) from
          Fin.ext rfl]
      refine ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [hωlast, hω0], hωi⟩, hω0⟩, ?_⟩
      refine Prod.ext (Subtype.ext (funext fun j ↦ ?_)) (Subtype.ext (funext fun j ↦ ?_))
      · have hj : j.val ≤ i.val := Nat.lt_succ_iff.mp j.isLt
        simp [prefixOf, ω, hj]
      · by_cases hj : j.val = 0
        · have hj0 : j = 0 := Fin.ext hj
          subst hj0
          simp only [suffixOf, ω, Fin.val_zero, add_zero, le_refl, ↓reduceDIte]
          rw [show (⟨i.val, by omega⟩ : Fin (i.val + 1)) = Fin.last i.val from Fin.ext rfl,
            hπ₁last, hπ₂0]
        · have hnot : ¬ i.val + j.val ≤ i.val := by omega
          have hsub : i.val + j.val - i.val = j.val := by omega
          simp [suffixOf, ω, hnot, hsub]
    · intro ω _
      exact hprod_split ω
  have htrace :
      ∑ τ : KSimplex Γ k, (P ^ i.val) τ σ * (P ^ (ℓ - i.val)) σ τ = (P ^ ℓ) σ σ := by
    have hmul : (P ^ (ℓ - i.val) * P ^ i.val) σ σ =
        ∑ τ : KSimplex Γ k, (P ^ (ℓ - i.val)) σ τ * (P ^ i.val) τ σ := by
      rw [Matrix.mul_apply]
    have hexp : P ^ (ℓ - i.val) * P ^ i.val = P ^ ℓ := by
      rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
    rw [hexp] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun τ _ ↦ mul_comm _ _
  calc
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin (ℓ + 1) → KSimplex Γ k ↦
          ω (Fin.last ℓ) = ω 0 ∧ ω i.castSucc = σ),
        pathWeight Γ k ℓ ω
      = (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin (ℓ + 1) → KSimplex Γ k ↦
              ω (Fin.last ℓ) = ω 0 ∧ ω i.castSucc = σ),
            ∏ j : Fin ℓ, P (ω j.castSucc) (ω j.succ) := by
        simp_rw [pathWeight_eq, ← Finset.mul_sum]; rfl
    _ = (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * (P ^ ℓ) σ σ := by
        rw [hweight_sum, htrace]
    _ ≤ (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (transitionMatrix_pow_le_one Γ ℓ σ σ)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ := mul_one _

/-- Theorem 5, upper bound (`main.tex:278`):
`\mathbb{E}[|f_k|^2] \le \frac{1}{|S_k|} \sum_\sigma \|H\ket{\sigma}\|_1^{2\ell}`. -/
theorem secondMoment_le_upper_bound {n k ℓ : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    [Nonempty (KSimplex Γ k)] :
    ∫ ω, (pathEstimator Γ k ℓ ω) ^ 2 ∂(pathMeasure Γ k ℓ) ≤
      (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
        ∑ σ : KSimplex Γ k, (colOneNormH Γ k σ) ^ (2 * ℓ) := by
  rw [integral_pathMeasure]
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have hcard_ne : (Fintype.card (KSimplex Γ k) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [pathEstimator_sq, mul_zero, pow_zero, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel₀ hcard_ne]
    have hle : ∑ ω : Fin 1 → KSimplex Γ k,
        pathWeight Γ k 0 ω * (if ω (Fin.last 0) = ω 0 then (1 : ℝ) else 0) = 1 := by
      have h1 : ∀ ω : Fin 1 → KSimplex Γ k,
          pathWeight Γ k 0 ω * (if ω (Fin.last 0) = ω 0 then (1 : ℝ) else 0) =
            pathWeight Γ k 0 ω := by
        intro ω; simp
      simp_rw [h1]
      exact sum_pathWeight Γ
    exact le_of_eq hle
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hℓ)
  -- Step 1: AM-GM on `a_i = \|H|σ_i⟩\|_1^{2ℓ}` with uniform weights `1/ℓ`.
  have hamgm : ∀ ω : Fin (ℓ + 1) → KSimplex Γ k,
      ∏ i : Fin ℓ, (colOneNormH Γ k (ω i.castSucc)) ^ 2 ≤
        (ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, (colOneNormH Γ k (ω i.castSucc)) ^ (2 * ℓ) := by
    intro ω
    have hgm := Real.geom_mean_le_arith_mean_weighted (s := (Finset.univ : Finset (Fin ℓ)))
      (w := fun _ ↦ (ℓ : ℝ)⁻¹)
      (z := fun i ↦ (colOneNormH Γ k (ω i.castSucc)) ^ (2 * ℓ))
      (fun _ _ ↦ inv_nonneg.mpr hℓ_pos.le)
      (by simp [hℓ_pos.ne'])
      (fun i _ ↦ pow_nonneg (colOneNormH_nonneg Γ _) _)
    have hprod_eq :
        ∏ i : Fin ℓ, ((colOneNormH Γ k (ω i.castSucc)) ^ (2 * ℓ)) ^ (ℓ : ℝ)⁻¹ =
          ∏ i : Fin ℓ, (colOneNormH Γ k (ω i.castSucc)) ^ 2 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (colOneNormH_nonneg Γ _)]
      have hexp : ((2 * ℓ : ℕ) : ℝ) * (ℓ : ℝ)⁻¹ = (2 : ℕ) := by
        push_cast; field_simp [hℓ_pos.ne']
      rw [hexp, Real.rpow_natCast]
    rw [hprod_eq, ← Finset.mul_sum] at hgm
    exact hgm
  -- Step 2: Restrict to closed paths and swap sums.
  let Ω' := Finset.univ.filter (fun ω : Fin (ℓ + 1) → KSimplex Γ k ↦ ω (Fin.last ℓ) = ω 0)
  have hstep1 :
      ∑ ω : Fin (ℓ + 1) → KSimplex Γ k, pathWeight Γ k ℓ ω * (pathEstimator Γ k ℓ ω) ^ 2 ≤
        (ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, ∑ ω ∈ Ω',
          pathWeight Γ k ℓ ω * (colOneNormH Γ k (ω i.castSucc)) ^ (2 * ℓ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ω : Fin (ℓ + 1) → KSimplex Γ k ↦ ω (Fin.last ℓ) = ω 0)]
    have hz : ∑ ω ∈ Finset.univ.filter
        (fun ω : Fin (ℓ + 1) → KSimplex Γ k ↦ ω (Fin.last ℓ) ≠ ω 0),
        pathWeight Γ k ℓ ω * (pathEstimator Γ k ℓ ω) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun ω hω ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rw [pathEstimator_of_ne Γ hω]; ring
    rw [hz, add_zero]
    calc
      ∑ ω ∈ Ω', pathWeight Γ k ℓ ω * (pathEstimator Γ k ℓ ω) ^ 2
        ≤ ∑ ω ∈ Ω', pathWeight Γ k ℓ ω *
            ((ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, (colOneNormH Γ k (ω i.castSucc)) ^ (2 * ℓ)) := by
          refine Finset.sum_le_sum fun ω hω ↦ ?_
          have hcl : ω (Fin.last ℓ) = ω 0 := (Finset.mem_filter.mp hω).2
          rw [pathEstimator_sq]
          simp only [hcl, ↓reduceIte, one_mul]
          exact mul_le_mul_of_nonneg_left (hamgm ω) (pathWeight_nonneg Γ ω)
      _ = (ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, ∑ ω ∈ Ω',
            pathWeight Γ k ℓ ω * (colOneNormH Γ k (ω i.castSucc)) ^ (2 * ℓ) := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
  -- Step 3: Bound each step-`i` sum using `sum_closed_paths_at_step_le`.
  have hstep2 : ∀ i : Fin ℓ,
      ∑ ω ∈ Ω', pathWeight Γ k ℓ ω * (colOneNormH Γ k (ω i.castSucc)) ^ (2 * ℓ) ≤
        (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
          ∑ σ : KSimplex Γ k, (colOneNormH Γ k σ) ^ (2 * ℓ) := by
    intro i
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun ω : Fin (ℓ + 1) → KSimplex Γ k ↦ ω i.castSucc) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    have hfilt_eq : Ω'.filter (fun ω ↦ ω i.castSucc = σ) =
        Finset.univ.filter (fun ω : Fin (ℓ + 1) → KSimplex Γ k ↦
          ω (Fin.last ℓ) = ω 0 ∧ ω i.castSucc = σ) := by
      ext ω; simp [Ω']
    have hconst :
        ∑ ω ∈ Ω'.filter (fun ω ↦ ω i.castSucc = σ),
            pathWeight Γ k ℓ ω * (colOneNormH Γ k (ω i.castSucc)) ^ (2 * ℓ) =
          (∑ ω ∈ Finset.univ.filter (fun ω : Fin (ℓ + 1) → KSimplex Γ k ↦
              ω (Fin.last ℓ) = ω 0 ∧ ω i.castSucc = σ), pathWeight Γ k ℓ ω) *
            (colOneNormH Γ k σ) ^ (2 * ℓ) := by
      rw [hfilt_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω hω ↦ ?_
      have hi : ω i.castSucc = σ := (Finset.mem_filter.mp hω).2.2
      rw [hi]
    rw [hconst]
    exact mul_le_mul_of_nonneg_right (sum_closed_paths_at_step_le Γ i σ)
      (pow_nonneg (colOneNormH_nonneg Γ σ) _)
  calc
    ∑ ω : Fin (ℓ + 1) → KSimplex Γ k, pathWeight Γ k ℓ ω * (pathEstimator Γ k ℓ ω) ^ 2
      ≤ (ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, ∑ ω ∈ Ω',
          pathWeight Γ k ℓ ω * (colOneNormH Γ k (ω i.castSucc)) ^ (2 * ℓ) := hstep1
    _ ≤ (ℓ : ℝ)⁻¹ * ∑ _i : Fin ℓ,
          ((Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
            ∑ σ : KSimplex Γ k, (colOneNormH Γ k σ) ^ (2 * ℓ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hstep2 i)
          (inv_nonneg.mpr hℓ_pos.le)
    _ = (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
          ∑ σ : KSimplex Γ k, (colOneNormH Γ k σ) ^ (2 * ℓ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hℓ_pos.ne', one_mul]

/-- Variance upper bound from Theorem 5 (`main.tex:314`):
`\mathrm{Var}[f_k] \le \frac{1}{|S_k|} \sum_\sigma \|H\ket{\sigma}\|_1^{2\ell}`. -/
theorem variance_pathEstimator_le_upper_bound {n k ℓ : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) [Nonempty (KSimplex Γ k)] :
    variance (pathEstimator Γ k ℓ) (pathMeasure Γ k ℓ) ≤
      (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
        ∑ σ : KSimplex Γ k, (colOneNormH Γ k σ) ^ (2 * ℓ) := by
  have hle := variance_le_expectation_sq (μ := pathMeasure Γ k ℓ)
    (X := pathEstimator Γ k ℓ) (Measurable.of_discrete.aestronglyMeasurable)
  exact hle.trans (secondMoment_le_upper_bound Γ)

/-- Theorem 5, sample complexity part (`main.tex:280-284`):
using `N_p \ge \frac{1}{\eta \epsilon^2} \frac{1}{|S_k|} \sum_\sigma \|H\ket{\sigma}\|_1^{2\ell}`
i.i.d. sample paths in Algorithm 1 yields an `(\epsilon, \eta)`-estimate for the normalized trace
`\frac{1}{|S_k|} \tr(H^\ell)`. -/
theorem cbne_chebyshev_sample_complexity {n k ℓ Np : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) [Nonempty (KSimplex Γ k)]
    (hNp : 0 < Np) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hbound : (η * ε ^ 2)⁻¹ *
        ((Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
          ∑ σ : KSimplex Γ k, (colOneNormH Γ k σ) ^ (2 * ℓ)) ≤ (Np : ℝ)) :
    IsEpsEtaEstimate (Measure.pi fun _ : Fin Np ↦ pathMeasure Γ k ℓ)
      (fun ω : Fin Np → (Fin (ℓ + 1) → KSimplex Γ k) ↦
        (Np : ℝ)⁻¹ * ∑ i : Fin Np, pathEstimator Γ k ℓ (ω i))
      ((Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * (matrixH Γ k ^ ℓ).trace) ε η := by
  rw [← expectation_pathEstimator_eq_normalizedTrace Γ]
  refine isEpsEtaEstimate_iid_mean_of_chebyshev (pathMeasure Γ k ℓ) hNp
    (MemLp.of_discrete) hε hη ?_
  have hNp_pos : (0 : ℝ) < (Np : ℝ) := Nat.cast_pos.mpr hNp
  have hvar := variance_pathEstimator_le_upper_bound Γ (k := k) (ℓ := ℓ)
  rw [div_le_iff₀ (mul_pos hNp_pos (sq_pos_of_pos hε))]
  have hmul := mul_le_mul_of_nonneg_left hbound (mul_nonneg hη.le (sq_nonneg ε))
  rw [← mul_assoc, mul_inv_cancel₀ (mul_pos hη (sq_pos_of_pos hε)).ne', one_mul] at hmul
  linarith

/-! ### Spectral Lower Bound for Second Moment (Growing Path Lengths) -/

/-- Exact trace representation of the second moment:
`\mathbb{E}[|f_k(\overline{\bm{\sigma}})|^2] = \frac{1}{|S_k|} \tr(Q^\ell)` where
`Q_{\tau\sigma} = |H_{\tau\sigma}| \|H\ket{\sigma}\|_1`. -/
theorem secondMoment_eq_normalizedTrace_absMul {n k ℓ : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) [Nonempty (KSimplex Γ k)] :
    ∫ ω, (pathEstimator Γ k ℓ ω) ^ 2 ∂(pathMeasure Γ k ℓ) =
      (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
        ((Matrix.of fun τ σ : KSimplex Γ k ↦
          |matrixH Γ k τ σ| * colOneNormH Γ k σ) ^ ℓ).trace := by
  let Q : Matrix (KSimplex Γ k) (KSimplex Γ k) ℝ :=
    Matrix.of fun τ σ ↦ |matrixH Γ k τ σ| * colOneNormH Γ k σ
  rw [integral_pathMeasure]
  have hterm : ∀ ω : Fin (ℓ + 1) → KSimplex Γ k,
      pathWeight Γ k ℓ ω * (pathEstimator Γ k ℓ ω) ^ 2 =
        (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
          ((if ω (Fin.last ℓ) = ω 0 then (1 : ℝ) else 0) *
            ∏ i : Fin ℓ, Q (ω i.succ) (ω i.castSucc)) := by
    intro ω
    rw [pathWeight_eq, pathEstimator_sq]
    have hprod :
        (∏ i : Fin ℓ, transitionMatrix Γ k (ω i.castSucc) (ω i.succ)) *
          (∏ i : Fin ℓ, (colOneNormH Γ k (ω i.castSucc)) ^ 2) =
        ∏ i : Fin ℓ, Q (ω i.succ) (ω i.castSucc) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      calc
        transitionMatrix Γ k (ω i.castSucc) (ω i.succ) * (colOneNormH Γ k (ω i.castSucc)) ^ 2
          = (colOneNormH Γ k (ω i.castSucc) * transitionMatrix Γ k (ω i.castSucc) (ω i.succ)) *
              colOneNormH Γ k (ω i.castSucc) := by ring
        _ = |matrixH Γ k (ω i.succ) (ω i.castSucc)| * colOneNormH Γ k (ω i.castSucc) := by
            rw [colOneNormH_mul_transitionMatrix]
        _ = Q (ω i.succ) (ω i.castSucc) := rfl
    calc
      (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
          (∏ i : Fin ℓ, transitionMatrix Γ k (ω i.castSucc) (ω i.succ)) *
          ((if ω (Fin.last ℓ) = ω 0 then (1 : ℝ) else 0) *
            ∏ i : Fin ℓ, (colOneNormH Γ k (ω i.castSucc)) ^ 2)
        = (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
            ((if ω (Fin.last ℓ) = ω 0 then (1 : ℝ) else 0) *
              ((∏ i : Fin ℓ, transitionMatrix Γ k (ω i.castSucc) (ω i.succ)) *
                ∏ i : Fin ℓ, (colOneNormH Γ k (ω i.castSucc)) ^ 2)) := by ring
      _ = (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
            ((if ω (Fin.last ℓ) = ω 0 then (1 : ℝ) else 0) *
              ∏ i : Fin ℓ, Q (ω i.succ) (ω i.castSucc)) := by rw [hprod]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  congr 1
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  have hQ : ∀ σ : KSimplex Γ k,
      (Q ^ ℓ) σ σ =
        ∑ ω : {ω : Fin (ℓ + 1) → KSimplex Γ k // ω 0 = σ ∧ ω (Fin.last ℓ) = σ},
          ∏ i : Fin ℓ, Q (ω.1 i.succ) (ω.1 i.castSucc) :=
    fun σ ↦ matrix_pow_apply_eq_sum_paths Q ℓ σ σ
  rw [Finset.sum_congr rfl fun σ _ ↦ hQ σ]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ω : Fin (ℓ + 1) → KSimplex Γ k ↦ ω (Fin.last ℓ) = ω 0)]
  have hz : ∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (ℓ + 1) → KSimplex Γ k ↦ ω (Fin.last ℓ) ≠ ω 0),
      (if ω (Fin.last ℓ) = ω 0 then (1 : ℝ) else 0) *
        ∏ i : Fin ℓ, Q (ω i.succ) (ω i.castSucc) = 0 := by
    refine Finset.sum_eq_zero fun ω hω ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    simp [hω]
  rw [hz, add_zero]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun ω : Fin (ℓ + 1) → KSimplex Γ k ↦ ω 0) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine Finset.sum_bij (fun ω hω ↦ ⟨ω, ?_, ?_⟩) ?_ ?_ ?_ ?_
  · exact (Finset.mem_filter.mp hω).2
  · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).2
    have h2 := (Finset.mem_filter.mp hω).2
    rw [h1, h2]
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro ⟨ω, h0, hlast⟩ _
    exact ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [h0, hlast]⟩, h0⟩, rfl⟩
  · intro ω hω
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).2
    simp [h1]

/-- Spectral second-moment lower bound: if every `k`-simplex satisfies `m₁ ≤ \|H\ket{\sigma}\|_1`
with `0 < m₁`, then for every `ℓ ≥ 1`,
`\mathbb{E}[|f_k(\overline{\bm{\sigma}})|^2] \ge
\frac{1}{|S_k|} \min(1, (1 - \frac{d_{\mathrm{up}}+k+1}{n}) / m₁) \cdot m₁^{2\ell}`. -/
theorem secondMoment_ge_spectral_lower_bound {n k ℓ : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) (hk : 0 < k) [Nonempty (KSimplex Γ k)]
    {m₁ : ℝ} (hm₁_pos : 0 < m₁) (hm₁ : ∀ σ : KSimplex Γ k, m₁ ≤ colOneNormH Γ k σ) :
    (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
        min 1 ((1 - ((maxUpDegree Γ k : ℝ) + k + 1) / (n : ℝ)) / m₁) * m₁ ^ (2 * ℓ) ≤
      ∫ ω, (pathEstimator Γ k ℓ ω) ^ 2 ∂(pathMeasure Γ k ℓ) := by
  obtain ⟨σ₀⟩ := ‹Nonempty (KSimplex Γ k)›
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := σ₀.val.card_le_univ
    rw [σ₀.card_eq, Fintype.card_fin] at this
    exact Nat.cast_pos.mpr (by omega)
  let Q : Matrix (KSimplex Γ k) (KSimplex Γ k) ℝ :=
    Matrix.of fun τ σ ↦ |matrixH Γ k τ σ| * colOneNormH Γ k σ
  let A : Matrix (KSimplex Γ k) (KSimplex Γ k) ℝ :=
    Matrix.of fun τ σ ↦ Real.sqrt (colOneNormH Γ k τ) * |matrixH Γ k τ σ| *
      Real.sqrt (colOneNormH Γ k σ)
  let D : Matrix (KSimplex Γ k) (KSimplex Γ k) ℝ :=
    Matrix.diagonal fun σ ↦ Real.sqrt (colOneNormH Γ k σ)
  let Dinv : Matrix (KSimplex Γ k) (KSimplex Γ k) ℝ :=
    Matrix.diagonal fun σ ↦ (Real.sqrt (colOneNormH Γ k σ))⁻¹
  have hsqrt_pos : ∀ σ : KSimplex Γ k, 0 < Real.sqrt (colOneNormH Γ k σ) :=
    fun σ ↦ Real.sqrt_pos.mpr (lt_of_lt_of_le hm₁_pos (hm₁ σ))
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext σ τ
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs
    · exact mul_inv_cancel₀ (hsqrt_pos σ).ne'
    · rfl
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext σ τ
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs
    · exact inv_mul_cancel₀ (hsqrt_pos σ).ne'
    · rfl
  have hQ_sim : Q = Dinv * A * D := by
    ext τ σ
    simp only [Q, A, D, Dinv, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hsq := Real.mul_self_sqrt (colOneNormH_nonneg Γ σ)
    have hne := (hsqrt_pos τ).ne'
    calc
      |matrixH Γ k τ σ| * colOneNormH Γ k σ
        = |matrixH Γ k τ σ| * (Real.sqrt (colOneNormH Γ k σ) * Real.sqrt (colOneNormH Γ k σ)) := by
          rw [hsq]
      _ = ((Real.sqrt (colOneNormH Γ k τ))⁻¹ * Real.sqrt (colOneNormH Γ k τ)) *
            (|matrixH Γ k τ σ| *
              (Real.sqrt (colOneNormH Γ k σ) * Real.sqrt (colOneNormH Γ k σ))) := by
          rw [inv_mul_cancel₀ hne, one_mul]
      _ = (Real.sqrt (colOneNormH Γ k τ))⁻¹ *
            (Real.sqrt (colOneNormH Γ k τ) * |matrixH Γ k τ σ| * Real.sqrt (colOneNormH Γ k σ)) *
            Real.sqrt (colOneNormH Γ k σ) := by ring
  have hQ_pow_sim : ∀ m : ℕ, Q ^ m = Dinv * A ^ m * D := by
    intro m
    induction m with
    | zero => simp [hDinvD]
    | succ m ih =>
      rw [pow_succ, ih, hQ_sim]
      calc
        Dinv * A ^ m * D * (Dinv * A * D)
          = Dinv * A ^ m * (D * Dinv) * A * D := by simp only [Matrix.mul_assoc]
        _ = Dinv * (A ^ m * A) * D := by rw [hDDinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Dinv * A ^ (m + 1) * D := by rw [← pow_succ]
  have htr_eq : ∀ m : ℕ, (Q ^ m).trace = (A ^ m).trace := by
    intro m
    rw [hQ_pow_sim m, Matrix.trace_mul_cycle, hDDinv, Matrix.one_mul]
  have hA_herm : A.IsHermitian := by
    ext τ σ
    simp only [Matrix.conjTranspose_apply, star_trivial, A, Matrix.of_apply]
    have hsym : matrixH Γ k σ τ = matrixH Γ k τ σ :=
      congrFun (congrFun (matrixH_isSymm Γ) τ) σ
    rw [hsym]
    ring
  -- Show max eigenvalue of A is at least `m₁ ^ 2` via the Rayleigh quotient of `1`.
  have hexists_eig : ∃ i₀ : KSimplex Γ k, m₁ ^ 2 ≤ hA_herm.eigenvalues i₀ := by
    by_contra hnot
    push Not at hnot
    have hcard_pos : (0 : ℝ) < (Fintype.card (KSimplex Γ k) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    let ones : EuclideanSpace ℝ (KSimplex Γ k) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have hnorm_ones : ∑ σ : KSimplex Γ k, (1 : ℝ) ^ 2 = (Fintype.card (KSimplex Γ k) : ℝ) := by
      simp
    have hquad_lower :
        (Fintype.card (KSimplex Γ k) : ℝ) * m₁ ^ 2 ≤
          ∑ τ : KSimplex Γ k, ∑ σ : KSimplex Γ k, A τ σ := by
      have h1 : ∀ τ σ : KSimplex Γ k, m₁ * |matrixH Γ k τ σ| ≤ A τ σ := by
        intro τ σ
        simp only [A, Matrix.of_apply]
        have hs1 : Real.sqrt m₁ ≤ Real.sqrt (colOneNormH Γ k τ) := Real.sqrt_le_sqrt (hm₁ τ)
        have hs2 : Real.sqrt m₁ ≤ Real.sqrt (colOneNormH Γ k σ) := Real.sqrt_le_sqrt (hm₁ σ)
        have hmul : m₁ ≤ Real.sqrt (colOneNormH Γ k τ) * Real.sqrt (colOneNormH Γ k σ) := by
          calc
            m₁ = Real.sqrt m₁ * Real.sqrt m₁ := (Real.mul_self_sqrt hm₁_pos.le).symm
            _ ≤ Real.sqrt (colOneNormH Γ k τ) * Real.sqrt (colOneNormH Γ k σ) :=
                mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        calc
          m₁ * |matrixH Γ k τ σ|
            ≤ (Real.sqrt (colOneNormH Γ k τ) * Real.sqrt (colOneNormH Γ k σ)) *
                |matrixH Γ k τ σ| := mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
          _ = Real.sqrt (colOneNormH Γ k τ) * |matrixH Γ k τ σ| *
                Real.sqrt (colOneNormH Γ k σ) := by ring
      calc
        (Fintype.card (KSimplex Γ k) : ℝ) * m₁ ^ 2
          = m₁ * ((Fintype.card (KSimplex Γ k) : ℝ) * m₁) := by ring
        _ ≤ m₁ * ∑ σ : KSimplex Γ k, colOneNormH Γ k σ := by
            refine mul_le_mul_of_nonneg_left ?_ hm₁_pos.le
            calc
              (Fintype.card (KSimplex Γ k) : ℝ) * m₁ = ∑ _σ : KSimplex Γ k, m₁ := by simp
              _ ≤ ∑ σ : KSimplex Γ k, colOneNormH Γ k σ := Finset.sum_le_sum fun σ _ ↦ hm₁ σ
        _ = ∑ σ : KSimplex Γ k, ∑ τ : KSimplex Γ k, m₁ * |matrixH Γ k τ σ| := by
            simp_rw [colOneNormH_eq_sum, Finset.mul_sum]
        _ = ∑ τ : KSimplex Γ k, ∑ σ : KSimplex Γ k, m₁ * |matrixH Γ k τ σ| := Finset.sum_comm
        _ ≤ ∑ τ : KSimplex Γ k, ∑ σ : KSimplex Γ k, A τ σ :=
            Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun σ _ ↦ h1 τ σ
    -- Express `∑ τ, ∑ σ, A τ σ` via spectral decomposition of `A`.
    let U := (hA_herm.eigenvectorUnitary : Matrix (KSimplex Γ k) (KSimplex Γ k) ℝ)
    have hspec : A = U * Matrix.diagonal hA_herm.eigenvalues * star U := by
      have h := hA_herm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      exact h
    let c : KSimplex Γ k → ℝ := (star U).mulVec (fun _ ↦ 1)
    have hc_norm : ∑ i : KSimplex Γ k, (c i) ^ 2 = (Fintype.card (KSimplex Γ k) : ℝ) := by
      have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA_herm.eigenvectorUnitary
      have hstar : star U = U.transpose := rfl
      have hquad : ∑ i, (c i) ^ 2 =
          ∑ τ : KSimplex Γ k, ∑ σ : KSimplex Γ k, (1 : ℝ) * (U * U.transpose) τ σ * (1 : ℝ) := by
        simp only [c, hstar, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          mul_one, one_mul, sq, Finset.sum_mul, Finset.mul_sum]
        calc
          ∑ i : KSimplex Γ k, ∑ σ : KSimplex Γ k, ∑ τ : KSimplex Γ k, U τ i * U σ i
            = ∑ i : KSimplex Γ k, ∑ τ : KSimplex Γ k, ∑ σ : KSimplex Γ k, U τ i * U σ i := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ τ : KSimplex Γ k, ∑ i : KSimplex Γ k, ∑ σ : KSimplex Γ k, U τ i * U σ i :=
              Finset.sum_comm
          _ = ∑ τ : KSimplex Γ k, ∑ σ : KSimplex Γ k, ∑ i : KSimplex Γ k, U τ i * U σ i := by
              refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_comm
      rw [hquad, ← hstar, hUU]
      simp [Matrix.one_apply]
    have hquad_spec :
        ∑ τ : KSimplex Γ k, ∑ σ : KSimplex Γ k, A τ σ =
          ∑ i : KSimplex Γ k, hA_herm.eigenvalues i * (c i) ^ 2 := by
      have hstar : star U = U.transpose := rfl
      conv_lhs => rw [hspec]
      simp only [hstar, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, c, Matrix.mulVec, dotProduct,
        mul_one, sq, Finset.sum_mul, Finset.mul_sum]
      calc
        ∑ τ : KSimplex Γ k, ∑ σ : KSimplex Γ k, ∑ i : KSimplex Γ k,
            U τ i * hA_herm.eigenvalues i * U σ i
          = ∑ τ : KSimplex Γ k, ∑ i : KSimplex Γ k, ∑ σ : KSimplex Γ k,
              U τ i * hA_herm.eigenvalues i * U σ i := by
            refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_comm
        _ = ∑ i : KSimplex Γ k, ∑ τ : KSimplex Γ k, ∑ σ : KSimplex Γ k,
              U τ i * hA_herm.eigenvalues i * U σ i := Finset.sum_comm
        _ = ∑ i : KSimplex Γ k, ∑ σ : KSimplex Γ k, ∑ τ : KSimplex Γ k,
              hA_herm.eigenvalues i * (U τ i * U σ i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
    have hquad_upper :
        ∑ i : KSimplex Γ k, hA_herm.eigenvalues i * (c i) ^ 2 <
          (Fintype.card (KSimplex Γ k) : ℝ) * m₁ ^ 2 := by
      rw [mul_comm, ← hc_norm, Finset.mul_sum]
      have hne_c : ∃ i : KSimplex Γ k, 0 < (c i) ^ 2 := by
        by_contra hall
        push Not at hall
        have hz : ∑ i : KSimplex Γ k, (c i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (sq_nonneg _)
        linarith
      obtain ⟨i₁, hi₁⟩ := hne_c
      exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hnot i).le (sq_nonneg _))
        ⟨i₁, Finset.mem_univ _, mul_lt_mul_of_pos_right (hnot i₁) hi₁⟩
    linarith
  obtain ⟨i₀, hi₀⟩ := hexists_eig
  -- For even powers `2r`, `tr(Q^{2r}) = tr(A^{2r}) = ∑ λ_i^{2r} ≥ λ_{i₀}^{2r} ≥ m₁^{4r}`.
  have htr_even : ∀ r : ℕ, m₁ ^ (4 * r) ≤ (Q ^ (2 * r)).trace := by
    intro r
    rw [htr_eq]
    let U := (hA_herm.eigenvectorUnitary : Matrix (KSimplex Γ k) (KSimplex Γ k) ℝ)
    let D := Matrix.diagonal hA_herm.eigenvalues
    have hspec : A = U * D * star U := by
      have h := hA_herm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      exact h
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA_herm.eigenvectorUnitary
    have hDpow : ∀ m : ℕ, D ^ m = Matrix.diagonal (fun i ↦ (hA_herm.eigenvalues i) ^ m) := by
      intro m
      induction m with
      | zero => ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      | succ m ih => rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]; rfl
    have hApow : ∀ m : ℕ, A ^ m = U * D ^ m * star U := by
      intro m
      induction m with
      | zero => simp only [pow_zero, mul_one]; exact (Unitary.coe_mul_star_self _).symm
      | succ m ih =>
        rw [pow_succ, ih, hspec]
        calc
          U * D ^ m * star U * (U * D * star U)
            = U * D ^ m * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
          _ = U * (D ^ m * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * D ^ (m + 1) * star U := by rw [← pow_succ]
    rw [hApow (2 * r), Matrix.trace_mul_cycle, hUU, Matrix.one_mul, hDpow (2 * r),
      Matrix.trace_diagonal]
    have hsingle : (hA_herm.eigenvalues i₀) ^ (2 * r) ≤
        ∑ i : KSimplex Γ k, (hA_herm.eigenvalues i) ^ (2 * r) := by
      refine Finset.single_le_sum (f := fun i : KSimplex Γ k ↦ (hA_herm.eigenvalues i) ^ (2 * r))
        (fun i _ ↦ ?_) (Finset.mem_univ i₀)
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) r
    have hpow_le : m₁ ^ (4 * r) ≤ (hA_herm.eigenvalues i₀) ^ (2 * r) := by
      have h4 : m₁ ^ (4 * r) = (m₁ ^ 2) ^ (2 * r) := by rw [← pow_mul]; ring_nf
      rw [h4]
      exact pow_le_pow_left₀ (sq_nonneg m₁) hi₀ (2 * r)
    exact hpow_le.trans hsingle
  -- Entrywise nonnegativity of `Q ^ m`
  have hQ_nonneg : ∀ m : ℕ, ∀ σ τ : KSimplex Γ k, 0 ≤ (Q ^ m) σ τ := by
    intro m
    induction m with
    | zero => intro σ τ; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ih =>
      intro σ τ
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun ρ _ ↦
        mul_nonneg (ih σ ρ) (mul_nonneg (abs_nonneg _) (colOneNormH_nonneg Γ τ))
  have hQ_diag : ∀ σ : KSimplex Γ k,
      (1 - ((maxUpDegree Γ k : ℝ) + k + 1) / (n : ℝ)) * m₁ ≤ Q σ σ := by
    intro σ
    simp only [Q, Matrix.of_apply]
    have hdiag : |matrixH Γ k σ σ| = 1 - ((upDegree Γ σ.val : ℝ) + k + 1) / (n : ℝ) := by
      have hm : matrixH Γ k σ σ = 1 - ((upDegree Γ σ.val : ℝ) + k + 1) / (n : ℝ) := by
        rw [matrixH_apply, laplacianMatrix_apply_diag Γ hk σ]
        simp only [↓reduceIte]
        ring
      rw [hm]
      apply abs_of_nonneg
      have hle : (upDegree Γ σ.val : ℝ) + k + 1 ≤ (n : ℝ) := by
        exact_mod_cast (show upDegree Γ σ.val + k + 1 ≤ n by
          have := upDegree_add_succ_le Γ σ; omega)
      linarith [(div_le_one hn_pos).mpr hle]
    rw [hdiag]
    have hmax_nn : 0 ≤ 1 - ((maxUpDegree Γ k : ℝ) + k + 1) / (n : ℝ) := by
      have hle : (maxUpDegree Γ k : ℝ) + k + 1 ≤ (n : ℝ) := by
        exact_mod_cast (show maxUpDegree Γ k + k + 1 ≤ n by
          have := maxUpDegree_add_succ_le Γ (k := k); omega)
      linarith [(div_le_one hn_pos).mpr hle]
    have hup_le : (upDegree Γ σ.val : ℝ) ≤ (maxUpDegree Γ k : ℝ) :=
      Nat.cast_le.mpr (upDegree_le_maxUpDegree Γ σ)
    have h1 : 1 - ((maxUpDegree Γ k : ℝ) + k + 1) / (n : ℝ) ≤
        1 - ((upDegree Γ σ.val : ℝ) + k + 1) / (n : ℝ) := by
      have := div_le_div_of_nonneg_right (by linarith : (upDegree Γ σ.val : ℝ) + k + 1 ≤
        (maxUpDegree Γ k : ℝ) + k + 1) hn_pos.le
      linarith
    exact mul_le_mul h1 (hm₁ σ) hm₁_pos.le (hmax_nn.trans h1)
  rw [secondMoment_eq_normalizedTrace_absMul]
  change (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
      min 1 ((1 - ((maxUpDegree Γ k : ℝ) + k + 1) / (n : ℝ)) / m₁) * m₁ ^ (2 * ℓ) ≤
    (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * (Q ^ ℓ).trace
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rcases Nat.even_or_odd' ℓ with ⟨r, rfl | rfl⟩
  · calc
      min 1 ((1 - ((maxUpDegree Γ k : ℝ) + k + 1) / (n : ℝ)) / m₁) * m₁ ^ (2 * (2 * r))
        ≤ 1 * m₁ ^ (2 * (2 * r)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hm₁_pos.le _)
      _ = m₁ ^ (4 * r) := by rw [one_mul]; ring_nf
      _ ≤ (Q ^ (2 * r)).trace := htr_even r
  · have htr_odd :
        (1 - ((maxUpDegree Γ k : ℝ) + k + 1) / (n : ℝ)) * m₁ * (Q ^ (2 * r)).trace ≤
          (Q ^ (2 * r + 1)).trace := by
      rw [Matrix.trace, Matrix.trace, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      simp only [Matrix.diag_apply, pow_succ, Matrix.mul_apply]
      calc
        (1 - ((maxUpDegree Γ k : ℝ) + k + 1) / (n : ℝ)) * m₁ * (Q ^ (2 * r)) σ σ
          ≤ Q σ σ * (Q ^ (2 * r)) σ σ :=
            mul_le_mul_of_nonneg_right (hQ_diag σ) (hQ_nonneg (2 * r) σ σ)
        _ = (Q ^ (2 * r)) σ σ * Q σ σ := mul_comm _ _
        _ ≤ ∑ τ : KSimplex Γ k, (Q ^ (2 * r)) σ τ * Q τ σ :=
            Finset.single_le_sum (f := fun τ : KSimplex Γ k ↦ (Q ^ (2 * r)) σ τ * Q τ σ)
              (fun τ _ ↦ mul_nonneg (hQ_nonneg (2 * r) σ τ)
                (mul_nonneg (abs_nonneg _) (colOneNormH_nonneg Γ σ)))
              (Finset.mem_univ σ)
    have hmax_nn : 0 ≤ 1 - ((maxUpDegree Γ k : ℝ) + k + 1) / (n : ℝ) := by
      have hle : (maxUpDegree Γ k : ℝ) + k + 1 ≤ (n : ℝ) := by
        exact_mod_cast (show maxUpDegree Γ k + k + 1 ≤ n by
          have := maxUpDegree_add_succ_le Γ (k := k); omega)
      linarith [(div_le_one hn_pos).mpr hle]
    calc
      min 1 ((1 - ((maxUpDegree Γ k : ℝ) + k + 1) / (n : ℝ)) / m₁) * m₁ ^ (2 * (2 * r + 1))
        ≤ ((1 - ((maxUpDegree Γ k : ℝ) + k + 1) / (n : ℝ)) / m₁) * m₁ ^ (2 * (2 * r + 1)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hm₁_pos.le _)
      _ = (1 - ((maxUpDegree Γ k : ℝ) + k + 1) / (n : ℝ)) * m₁ * m₁ ^ (4 * r) := by
          have hexp : m₁ ^ (2 * (2 * r + 1)) = m₁ ^ 2 * m₁ ^ (4 * r) := by
            rw [← pow_add]; congr 1; omega
          rw [hexp]
          field_simp [hm₁_pos.ne']
      _ ≤ (1 - ((maxUpDegree Γ k : ℝ) + k + 1) / (n : ℝ)) * m₁ * (Q ^ (2 * r)).trace :=
          mul_le_mul_of_nonneg_left (htr_even r) (mul_nonneg hmax_nn hm₁_pos.le)
      _ ≤ (Q ^ (2 * r + 1)).trace := htr_odd

/-! ### Corollaries 6 and 7 (`main.tex:346-385`) -/

/-- Corollary 6, general complex (`main.tex:346-350`):
for every dimension `k > 0`, `\mathbb{E}[|f_k(\overline{\bm{\sigma}})|^2] \le (k + 2)^{2\ell}`. -/
theorem secondMoment_le_general {n k ℓ : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (hk : 0 < k) [Nonempty (KSimplex Γ k)] :
    ∫ ω, (pathEstimator Γ k ℓ ω) ^ 2 ∂(pathMeasure Γ k ℓ) ≤ ((k : ℝ) + 2) ^ (2 * ℓ) := by
  have hcard_ne : (Fintype.card (KSimplex Γ k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    ∫ ω, (pathEstimator Γ k ℓ ω) ^ 2 ∂(pathMeasure Γ k ℓ)
      ≤ (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
          ∑ σ : KSimplex Γ k, (colOneNormH Γ k σ) ^ (2 * ℓ) := secondMoment_le_upper_bound Γ
    _ ≤ (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
          ∑ _σ : KSimplex Γ k, ((k : ℝ) + 2) ^ (2 * ℓ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
        exact pow_le_pow_left₀ (colOneNormH_nonneg Γ σ) (colOneNormH_le_k_add_two Γ hk σ) (2 * ℓ)
    _ = ((k : ℝ) + 2) ^ (2 * ℓ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcard_ne, one_mul]

/-- Corollary 6, clique complex (`main.tex:351-355`):
for the clique complex of a graph on `n` vertices and `k > 0`,
`\mathbb{E}[|f_k(\overline{\bm{\sigma}})|^2] \le 2^{2\ell} (1 - \frac{k+1}{n})^{2\ell}`. -/
theorem secondMoment_le_cliqueComplex {n k ℓ : ℕ} (G : SimpleGraph (Fin n))
    (hk : 0 < k) [Nonempty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k)] :
    ∫ ω, (pathEstimator (cliqueComplex G).toPreAbstractSimplicialComplex k ℓ ω) ^ 2
        ∂(pathMeasure (cliqueComplex G).toPreAbstractSimplicialComplex k ℓ) ≤
      (2 : ℝ) ^ (2 * ℓ) * (1 - ((k : ℝ) + 1) / (n : ℝ)) ^ (2 * ℓ) := by
  let Γ := (cliqueComplex G).toPreAbstractSimplicialComplex
  have hcard_ne : (Fintype.card (KSimplex Γ k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    ∫ ω, (pathEstimator Γ k ℓ ω) ^ 2 ∂(pathMeasure Γ k ℓ)
      ≤ (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
          ∑ σ : KSimplex Γ k, (colOneNormH Γ k σ) ^ (2 * ℓ) := secondMoment_le_upper_bound Γ
    _ ≤ (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
          ∑ _σ : KSimplex Γ k, (2 * (1 - ((k : ℝ) + 1) / (n : ℝ))) ^ (2 * ℓ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
        exact pow_le_pow_left₀ (colOneNormH_nonneg Γ σ) (colOneNormH_cliqueComplex_le G hk σ) _
    _ = (2 : ℝ) ^ (2 * ℓ) * (1 - ((k : ℝ) + 1) / (n : ℝ)) ^ (2 * ℓ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcard_ne, one_mul, mul_pow]

/-- Non-asymptotic intermediate bounds in the proof of Corollary 7 (`main.tex:380`):
when `\Gamma` has dimension `k > 0`,
`(1 - \frac{k+1}{n})^\ell (1 + \frac{\delta(S_k) - k - 1}{n})^\ell
\le \mathbb{E}[|f_k(\overline{\bm{\sigma}})|^2]
\le (1 + \frac{\Delta(S_k) - k - 1}{n})^{2\ell}`. -/
theorem secondMoment_bounds_of_dim_eq {n k ℓ : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (hk : 0 < k) (hdim : HasComplexDim Γ k) :
    have : Nonempty (KSimplex Γ k) := hdim.nonempty
    (1 - ((k : ℝ) + 1) / (n : ℝ)) ^ ℓ *
        (1 + ((minSimplexDeg Γ k : ℝ) - k - 1) / (n : ℝ)) ^ ℓ ≤
      ∫ ω, (pathEstimator Γ k ℓ ω) ^ 2 ∂(pathMeasure Γ k ℓ) ∧
    ∫ ω, (pathEstimator Γ k ℓ ω) ^ 2 ∂(pathMeasure Γ k ℓ) ≤
      (1 + ((maxSimplexDeg Γ k : ℝ) - k - 1) / (n : ℝ)) ^ (2 * ℓ) := by
  have : Nonempty (KSimplex Γ k) := hdim.nonempty
  obtain ⟨σ₀⟩ := hdim.nonempty
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := σ₀.val.card_le_univ
    rw [σ₀.card_eq, Fintype.card_fin] at this
    exact Nat.cast_pos.mpr (by omega)
  have hcard_ne : (Fintype.card (KSimplex Γ k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hkn_le : (k : ℝ) + 1 ≤ (n : ℝ) := by
    have := σ₀.val.card_le_univ
    rw [σ₀.card_eq, Fintype.card_fin] at this
    exact_mod_cast this
  have hmin_nn : 0 ≤ 1 + ((minSimplexDeg Γ k : ℝ) - k - 1) / (n : ℝ) := by
    have h0 : (0 : ℝ) ≤ (minSimplexDeg Γ k : ℝ) := Nat.cast_nonneg _
    have hdiv : ((k : ℝ) + 1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hkn_le
    have hdiv2 : ((minSimplexDeg Γ k : ℝ) - k - 1) / (n : ℝ) ≥ -(((k : ℝ) + 1) / (n : ℝ)) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    linarith
  have h1_nn : 0 ≤ 1 - ((k : ℝ) + 1) / (n : ℝ) := by
    linarith [(div_le_one hn_pos).mpr hkn_le]
  constructor
  · have hlo := secondMoment_ge_lower_bound Γ hk (ℓ := ℓ)
    rw [hdim.maxUpDegree_eq_zero, Nat.cast_zero, zero_add] at hlo
    refine le_trans ?_ hlo
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1_nn ℓ)
    calc
      (1 + ((minSimplexDeg Γ k : ℝ) - k - 1) / (n : ℝ)) ^ ℓ
        = (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
            ∑ _σ : KSimplex Γ k, (1 + ((minSimplexDeg Γ k : ℝ) - k - 1) / (n : ℝ)) ^ ℓ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcard_ne, one_mul]
      _ ≤ (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
            ∑ σ : KSimplex Γ k, (colOneNormH Γ k σ) ^ ℓ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
          refine pow_le_pow_left₀ hmin_nn ?_ ℓ
          rw [colOneNormH_eq Γ hk σ, hdim.upDegree_eq_zero σ, Nat.cast_zero, sub_zero]
          have hdeg : (minSimplexDeg Γ k : ℝ) ≤ (simplexDeg Γ k σ : ℝ) :=
            Nat.cast_le.mpr (minSimplexDeg_le_simplexDeg Γ σ)
          have hdiv : ((minSimplexDeg Γ k : ℝ) - k - 1) / (n : ℝ) ≤
              (n : ℝ)⁻¹ * ((simplexDeg Γ k σ : ℝ) - k - 1) := by
            rw [div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hn_pos.le)
          linarith
  · have hhi := secondMoment_le_upper_bound Γ (k := k) (ℓ := ℓ)
    refine hhi.trans ?_
    calc
      (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
          ∑ σ : KSimplex Γ k, (colOneNormH Γ k σ) ^ (2 * ℓ)
        ≤ (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
            ∑ _σ : KSimplex Γ k, (1 + ((maxSimplexDeg Γ k : ℝ) - k - 1) / (n : ℝ)) ^ (2 * ℓ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
          refine pow_le_pow_left₀ (colOneNormH_nonneg Γ σ) ?_ (2 * ℓ)
          rw [colOneNormH_eq Γ hk σ, hdim.upDegree_eq_zero σ, Nat.cast_zero, sub_zero]
          have hdeg : (simplexDeg Γ k σ : ℝ) ≤ (maxSimplexDeg Γ k : ℝ) :=
            Nat.cast_le.mpr (simplexDeg_le_maxSimplexDeg Γ σ)
          have hdiv : (n : ℝ)⁻¹ * ((simplexDeg Γ k σ : ℝ) - k - 1) ≤
              ((maxSimplexDeg Γ k : ℝ) - k - 1) / (n : ℝ) := by
            rw [div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hn_pos.le)
          linarith
      _ = (1 + ((maxSimplexDeg Γ k : ℝ) - k - 1) / (n : ℝ)) ^ (2 * ℓ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcard_ne, one_mul]

/-- Unconditional variance upper bound for `k`-dimensional complexes (`main.tex:373`):
`\mathrm{Var}[f_k(\overline{\bm{\sigma}})] \le (1 + \Delta(S_k) / n)^{2\ell}`. -/
theorem variance_le_of_dim_eq {n k ℓ : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (hk : 0 < k) (hdim : HasComplexDim Γ k) :
    have : Nonempty (KSimplex Γ k) := hdim.nonempty
    variance (pathEstimator Γ k ℓ) (pathMeasure Γ k ℓ) ≤
      (1 + (maxSimplexDeg Γ k : ℝ) / (n : ℝ)) ^ (2 * ℓ) := by
  have : Nonempty (KSimplex Γ k) := hdim.nonempty
  obtain ⟨σ₀⟩ := hdim.nonempty
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := σ₀.val.card_le_univ
    rw [σ₀.card_eq, Fintype.card_fin] at this
    exact Nat.cast_pos.mpr (by omega)
  have hle := variance_le_expectation_sq (μ := pathMeasure Γ k ℓ)
    (X := pathEstimator Γ k ℓ) (Measurable.of_discrete.aestronglyMeasurable)
  have hup := (secondMoment_bounds_of_dim_eq Γ hk hdim (ℓ := ℓ)).2
  have hnn : 0 ≤ 1 + ((maxSimplexDeg Γ k : ℝ) - k - 1) / (n : ℝ) := by
    have hkn : (k : ℝ) + 1 ≤ (n : ℝ) := by
      have := σ₀.val.card_le_univ
      rw [σ₀.card_eq, Fintype.card_fin] at this
      exact_mod_cast this
    have h0 : (0 : ℝ) ≤ (maxSimplexDeg Γ k : ℝ) := Nat.cast_nonneg _
    have hdiv : ((maxSimplexDeg Γ k : ℝ) - k - 1) / (n : ℝ) ≥ -(((k : ℝ) + 1) / (n : ℝ)) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    linarith [(div_le_one hn_pos).mpr hkn]
  have hbase : 1 + ((maxSimplexDeg Γ k : ℝ) - k - 1) / (n : ℝ) ≤
      1 + (maxSimplexDeg Γ k : ℝ) / (n : ℝ) := by
    have := div_le_div_of_nonneg_right (by linarith :
      (maxSimplexDeg Γ k : ℝ) - k - 1 ≤ (maxSimplexDeg Γ k : ℝ)) hn_pos.le
    linarith
  exact (hle.trans hup).trans (pow_le_pow_left₀ hnn hbase (2 * ℓ))

/-- Counterexample to the unguarded asymptotic variance lower bound in Corollary 7
(`main.tex:374`): for every `n ≥ 3`, the `1`-dimensional complex on `Fin n` with a single edge
`{0, 1}` has `HasComplexDim Γ 1` (so `k = 1 ∈ o(n)`), `\delta(S_1) = 0`, and
`(1 + \delta(S_1)/n)^\ell = 1`, yet `f_1` is deterministic and `\mathrm{Var}[f_1] = 0`.
See `README.md` (`## Formalization Notes`). -/
theorem cor_var_bounds_asymp_counterexample (n ℓ : ℕ) (hn : 3 ≤ n) :
    ∃ (Γ : PreAbstractSimplicialComplex (Fin n)) (hdim : HasComplexDim Γ 1),
      have : Nonempty (KSimplex Γ 1) := hdim.nonempty
      minSimplexDeg Γ 1 = 0 ∧
      (1 + (minSimplexDeg Γ 1 : ℝ) / (n : ℝ)) ^ ℓ = 1 ∧
      variance (pathEstimator Γ 1 ℓ) (pathMeasure Γ 1 ℓ) = 0 := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let e : Finset (Fin n) := {v0, v1}
  have hv01 : v0 ≠ v1 := by
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hecard : e.card = 2 := Finset.card_pair hv01
  let Γ : PreAbstractSimplicialComplex (Fin n) :=
    { faces := {s : Finset (Fin n) | s.Nonempty ∧ s ⊆ e}
      isRelLowerSet_faces := fun _ hs ↦ ⟨hs.1, fun _ hts ht ↦ ⟨ht, hts.trans hs.2⟩⟩ }
  let σ₀ : KSimplex Γ 1 := ⟨e, ⟨Finset.insert_nonempty _ _, Finset.Subset.rfl⟩, hecard⟩
  have hdim : HasComplexDim Γ 1 := by
    rw [hasComplexDim_iff]
    refine ⟨KSimplex.nonempty_iff_finset_nonempty.mp ⟨σ₀⟩, fun s hs ↦ ?_⟩
    exact (Finset.card_le_card hs.2).trans (le_of_eq hecard)
  have : Nonempty (KSimplex Γ 1) := hdim.nonempty
  have huniq : ∀ σ : KSimplex Γ 1, σ = σ₀ := by
    intro σ
    exact KSimplex.ext (Finset.eq_of_subset_of_card_le σ.mem_faces.2 (by rw [σ.card_eq, hecard]))
  have hsub : Subsingleton (KSimplex Γ 1) := ⟨fun a b ↦ by rw [huniq a, huniq b]⟩
  have hdeg0 : minSimplexDeg Γ 1 = 0 := by
    have hd : simplexDeg Γ 1 σ₀ = 0 := by
      classical
      rw [simplexDeg_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro τ _ hadj
      exact (SimpleGraph.ne_of_adj _ hadj) (Subsingleton.elim _ _)
    exact Nat.eq_zero_of_le_zero ((minSimplexDeg_le_simplexDeg Γ σ₀).trans (le_of_eq hd))
  have hconst_path : Subsingleton (Fin (ℓ + 1) → KSimplex Γ 1) := inferInstance
  have hvar0 : variance (pathEstimator Γ 1 ℓ) (pathMeasure Γ 1 ℓ) = 0 := by
    have hconst : pathEstimator Γ 1 ℓ = fun _ ↦ pathEstimator Γ 1 ℓ (fun _ ↦ σ₀) := by
      funext ω
      rw [Subsingleton.elim ω (fun _ ↦ σ₀)]
    rw [hconst, variance_eq_integral aemeasurable_const]
    simp
  refine ⟨Γ, hdim, hdeg0, ?_, hvar0⟩
  simp [hdeg0]

/-- Corollary 7 (`main.tex:370-385`, repaired):
for a sequence of `k_j`-dimensional complexes `\Gamma_j` on `n_j \to \infty` vertices with
`0 < k_j`, `k_j \in o(n_j)`, and fixed path length `\ell \ge 1`:
1. `\mathrm{Var}[f_{k_j}] = \mathcal{O}((1 + \Delta(S_{k_j})/n_j)^{2\ell})` unconditionally.
2. `\mathbb{E}[|f_{k_j}|^2] = \Omega((1 + \delta(S_{k_j})/n_j)^\ell)` unconditionally.
3. If `\delta(S_{k_j}) \in \Omega(n_j)` (`main.tex:385`), then
   `\mathrm{Var}[f_{k_j}] = \Omega((1 + \delta(S_{k_j})/n_j)^\ell)`. -/
theorem cor_var_bounds_asymp
    (n k : ℕ → ℕ) (Γ : ∀ j, PreAbstractSimplicialComplex (Fin (n j)))
    (hn : Tendsto n atTop atTop)
    (hk_pos : ∀ j, 0 < k j)
    (hdim : ∀ j, HasComplexDim (Γ j) (k j))
    (hk_o : (fun j : ℕ ↦ (k j : ℝ)) =o[atTop] (fun j : ℕ ↦ (n j : ℝ)))
    {ℓ : ℕ} (hℓ : 0 < ℓ) :
    have : ∀ j, Nonempty (KSimplex (Γ j) (k j)) := fun j ↦ (hdim j).nonempty
    ((fun j ↦ variance (pathEstimator (Γ j) (k j) ℓ) (pathMeasure (Γ j) (k j) ℓ)) =O[atTop]
      (fun j ↦ (1 + (maxSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) ^ (2 * ℓ))) ∧
    ((fun j ↦ (1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) ^ ℓ) =O[atTop]
      (fun j ↦ ∫ ω, (pathEstimator (Γ j) (k j) ℓ ω) ^ 2 ∂(pathMeasure (Γ j) (k j) ℓ))) ∧
    ((∃ c > (0 : ℝ), ∀ᶠ (j : ℕ) in atTop,
        c * (n j : ℝ) ≤ (minSimplexDeg (Γ j) (k j) : ℝ)) →
      (fun j ↦ (1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) ^ ℓ) =O[atTop]
        (fun j ↦ variance (pathEstimator (Γ j) (k j) ℓ) (pathMeasure (Γ j) (k j) ℓ))) := by
  have : ∀ j, Nonempty (KSimplex (Γ j) (k j)) := fun j ↦ (hdim j).nonempty
  have hkn_tendsto : Tendsto (fun j : ℕ ↦ ((k j : ℝ) + 1) / (n j : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ (k j : ℝ) / (n j : ℝ)) atTop (nhds 0) :=
      hk_o.tendsto_div_nhds_zero
    have h2 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / (n j : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hn
    simpa [add_div] using h1.add h2
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Upper bound `O` with constant 1
    rw [isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun j ↦ ?_⟩
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (variance_nonneg _ _),
      abs_of_nonneg (pow_nonneg (by positivity) _)]
    exact variance_le_of_dim_eq (Γ j) (hk_pos j) (hdim j)
  · -- (2) Lower bound on second moment
    have hratio : Tendsto (fun j : ℕ ↦ (1 - ((k j : ℝ) + 1) / (n j : ℝ)) ^ (2 * ℓ))
        atTop (nhds 1) := by
      have hsub : Tendsto (fun j : ℕ ↦ 1 - ((k j : ℝ) + 1) / (n j : ℝ)) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub hkn_tendsto
      simpa using hsub.pow (2 * ℓ)
    have hev : ∀ᶠ j : ℕ in atTop,
        (1 / 2 : ℝ) ≤ (1 - ((k j : ℝ) + 1) / (n j : ℝ)) ^ (2 * ℓ) ∧ 1 ≤ n j ∧
          ((k j : ℝ) + 1) / (n j : ℝ) ≤ 1 := by
      have h1 : ∀ᶠ j : ℕ in atTop, (1 / 2 : ℝ) ≤ (1 - ((k j : ℝ) + 1) / (n j : ℝ)) ^ (2 * ℓ) :=
        hratio.eventually (Ici_mem_nhds (by norm_num))
      have h2 : ∀ᶠ j : ℕ in atTop, 1 ≤ n j := hn.eventually (eventually_ge_atTop 1)
      have h3 : ∀ᶠ j : ℕ in atTop, ((k j : ℝ) + 1) / (n j : ℝ) ≤ 1 :=
        hkn_tendsto.eventually (Iic_mem_nhds (by norm_num))
      exact h1.and (h2.and h3)
    rw [isBigO_iff]
    refine ⟨2, hev.mono fun j ⟨hhalf, hn1, hkn1⟩ ↦ ?_⟩
    have hlo := (secondMoment_bounds_of_dim_eq (Γ j) (hk_pos j) (hdim j) (ℓ := ℓ)).1
    have hstep :
        (1 - ((k j : ℝ) + 1) / (n j : ℝ)) * (1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) ≤
          1 + ((minSimplexDeg (Γ j) (k j) : ℝ) - k j - 1) / (n j : ℝ) := by
      have hnn : 0 ≤ ((k j : ℝ) + 1) / (n j : ℝ) *
          ((minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) := by positivity
      have heq : 1 + ((minSimplexDeg (Γ j) (k j) : ℝ) - k j - 1) / (n j : ℝ) =
          1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ) - ((k j : ℝ) + 1) / (n j : ℝ) := by
        have hn_ne : (n j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn_ne]; ring
      rw [heq]; linarith
    have hprod_ge :
        (1 - ((k j : ℝ) + 1) / (n j : ℝ)) ^ (2 * ℓ) *
            (1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) ^ ℓ ≤
          ∫ ω, (pathEstimator (Γ j) (k j) ℓ ω) ^ 2 ∂(pathMeasure (Γ j) (k j) ℓ) := by
      have h1nn : 0 ≤ 1 - ((k j : ℝ) + 1) / (n j : ℝ) := by linarith
      calc
        (1 - ((k j : ℝ) + 1) / (n j : ℝ)) ^ (2 * ℓ) *
            (1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) ^ ℓ
          = (1 - ((k j : ℝ) + 1) / (n j : ℝ)) ^ ℓ *
              ((1 - ((k j : ℝ) + 1) / (n j : ℝ)) *
                (1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ))) ^ ℓ := by
            rw [two_mul, pow_add, mul_pow]; ring
        _ ≤ (1 - ((k j : ℝ) + 1) / (n j : ℝ)) ^ ℓ *
              (1 + ((minSimplexDeg (Γ j) (k j) : ℝ) - k j - 1) / (n j : ℝ)) ^ ℓ :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (mul_nonneg h1nn (by positivity)) hstep ℓ) (pow_nonneg h1nn ℓ)
        _ ≤ ∫ ω, (pathEstimator (Γ j) (k j) ℓ ω) ^ 2 ∂(pathMeasure (Γ j) (k j) ℓ) := hlo
    have h2nd_nn : 0 ≤ ∫ ω, (pathEstimator (Γ j) (k j) ℓ ω) ^ 2 ∂(pathMeasure (Γ j) (k j) ℓ) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by positivity) _), abs_of_nonneg h2nd_nn]
    have hmul := mul_le_mul_of_nonneg_right hhalf
      (pow_nonneg (by positivity : 0 ≤ 1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) ℓ)
    linarith
  · -- (3) Lower bound on variance under `\delta(S_{k_j}) \ge c n_j`
    rintro ⟨c, hc, hdeg_ev⟩
    have hc1_gt : (1 : ℝ) < (1 + c) ^ ℓ := one_lt_pow₀ (by linarith) hℓ.ne'
    let θ : ℝ := (1 + (1 + c) ^ ℓ) / (2 * (1 + c) ^ ℓ)
    have hθ_lt : θ < 1 := by
      have hpos : (0 : ℝ) < 2 * (1 + c) ^ ℓ := by positivity
      rw [div_lt_one hpos]; linarith
    have hratio : Tendsto (fun j : ℕ ↦ (1 - ((k j : ℝ) + 1) / (n j : ℝ)) ^ (2 * ℓ))
        atTop (nhds 1) := by
      have hsub : Tendsto (fun j : ℕ ↦ 1 - ((k j : ℝ) + 1) / (n j : ℝ)) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub hkn_tendsto
      simpa using hsub.pow (2 * ℓ)
    have hev : ∀ᶠ j : ℕ in atTop,
        θ ≤ (1 - ((k j : ℝ) + 1) / (n j : ℝ)) ^ (2 * ℓ) ∧ 1 ≤ n j ∧
          ((k j : ℝ) + 1) / (n j : ℝ) ≤ 1 ∧ c * (n j : ℝ) ≤ (minSimplexDeg (Γ j) (k j) : ℝ) := by
      exact (hratio.eventually (Ici_mem_nhds hθ_lt)).and
        ((hn.eventually (eventually_ge_atTop 1)).and
          ((hkn_tendsto.eventually (Iic_mem_nhds (by norm_num))).and hdeg_ev))
    have hgap_pos : 0 < ((1 + c) ^ ℓ - 1) / (2 * (1 + c) ^ ℓ) :=
      div_pos (by linarith) (by positivity)
    rw [isBigO_iff]
    refine ⟨(((1 + c) ^ ℓ - 1) / (2 * (1 + c) ^ ℓ))⁻¹,
      hev.mono fun j ⟨hθ_le, hn1, hkn1, hdeg_c⟩ ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlo := (secondMoment_bounds_of_dim_eq (Γ j) (hk_pos j) (hdim j) (ℓ := ℓ)).1
    have hstep :
        (1 - ((k j : ℝ) + 1) / (n j : ℝ)) * (1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) ≤
          1 + ((minSimplexDeg (Γ j) (k j) : ℝ) - k j - 1) / (n j : ℝ) := by
      have hnn : 0 ≤ ((k j : ℝ) + 1) / (n j : ℝ) *
          ((minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) := by positivity
      have heq : 1 + ((minSimplexDeg (Γ j) (k j) : ℝ) - k j - 1) / (n j : ℝ) =
          1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ) - ((k j : ℝ) + 1) / (n j : ℝ) := by
        field_simp [hn_pos.ne']; ring
      rw [heq]; linarith
    have h1nn : 0 ≤ 1 - ((k j : ℝ) + 1) / (n j : ℝ) := by linarith
    have h2nd_ge :
        θ * (1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) ^ ℓ ≤
          ∫ ω, (pathEstimator (Γ j) (k j) ℓ ω) ^ 2 ∂(pathMeasure (Γ j) (k j) ℓ) := by
      calc
        θ * (1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) ^ ℓ
          ≤ (1 - ((k j : ℝ) + 1) / (n j : ℝ)) ^ (2 * ℓ) *
              (1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) ^ ℓ :=
            mul_le_mul_of_nonneg_right hθ_le (pow_nonneg (by positivity) ℓ)
        _ = (1 - ((k j : ℝ) + 1) / (n j : ℝ)) ^ ℓ *
              ((1 - ((k j : ℝ) + 1) / (n j : ℝ)) *
                (1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ))) ^ ℓ := by
            rw [two_mul, pow_add, mul_pow]; ring
        _ ≤ (1 - ((k j : ℝ) + 1) / (n j : ℝ)) ^ ℓ *
              (1 + ((minSimplexDeg (Γ j) (k j) : ℝ) - k j - 1) / (n j : ℝ)) ^ ℓ :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (mul_nonneg h1nn (by positivity)) hstep ℓ) (pow_nonneg h1nn ℓ)
        _ ≤ ∫ ω, (pathEstimator (Γ j) (k j) ℓ ω) ^ 2 ∂(pathMeasure (Γ j) (k j) ℓ) := hlo
    have hbase_ge : (1 + c) ^ ℓ ≤ (1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) ^ ℓ := by
      refine pow_le_pow_left₀ (by linarith) ?_ ℓ
      have : c ≤ (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ) := by
        rw [le_div_iff₀ hn_pos]; exact hdeg_c
      linarith
    have hmean_sq : (∫ ω, pathEstimator (Γ j) (k j) ℓ ω ∂(pathMeasure (Γ j) (k j) ℓ)) ^ 2 ≤ 1 := by
      have hm := expectation_pathEstimator_mem_Icc (Γ j) (hk_pos j) (ℓ := ℓ)
      nlinarith [hm.1, hm.2]
    have hvar_eq :
        variance (pathEstimator (Γ j) (k j) ℓ) (pathMeasure (Γ j) (k j) ℓ) =
          (∫ ω, (pathEstimator (Γ j) (k j) ℓ ω) ^ 2 ∂(pathMeasure (Γ j) (k j) ℓ)) -
            (∫ ω, pathEstimator (Γ j) (k j) ℓ ω ∂(pathMeasure (Γ j) (k j) ℓ)) ^ 2 :=
      variance_eq_sub (MemLp.of_discrete)
    have hvar_ge :
        ((1 + c) ^ ℓ - 1) / (2 * (1 + c) ^ ℓ) *
            (1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) ^ ℓ ≤
          variance (pathEstimator (Γ j) (k j) ℓ) (pathMeasure (Γ j) (k j) ℓ) := by
      rw [hvar_eq]
      have h1_le : (1 : ℝ) ≤ (1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) ^ ℓ /
          (1 + c) ^ ℓ := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have halg : θ * (1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) ^ ℓ -
          (1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) ^ ℓ / (1 + c) ^ ℓ =
          ((1 + c) ^ ℓ - 1) / (2 * (1 + c) ^ ℓ) *
            (1 + (minSimplexDeg (Γ j) (k j) : ℝ) / (n j : ℝ)) ^ ℓ := by
        dsimp only [θ]
        have hpos : (1 + c) ^ ℓ ≠ 0 := by positivity
        field_simp [hpos]
        ring
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by positivity) _), abs_of_nonneg (variance_nonneg _ _)]
    have hmul := mul_le_mul_of_nonneg_left hvar_ge (inv_nonneg.mpr hgap_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hgap_pos.ne', one_mul] at hmul

end Papers.arxiv_2509_16171
