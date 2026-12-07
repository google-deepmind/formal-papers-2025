module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmohammad Farzaneh, Matteo Zecchin,
   Osvaldo Simeone, "Synthetic Counterfactual Labels for Efficient Conformal Counterfactual
   Inference", arXiv:2509.04112 (v3), https://arxiv.org/abs/2509.04112. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04112.Unbiasedness

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Moments.SubGaussian

/-!
# SP-CCI++ E-Process Coverage and Asymptotic Efficiency Guarantees

This module formalizes Appendix E (Efficiency Guarantees and Width Scaling) of Farzaneh,
Zecchin, and Simeone (`arXiv:2509.04112v3`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_04112.calibrationGroup`,
  `Papers.arxiv_2509_04112.calibrationGroupFiltration`: calibration group tuples and their
  prefix filtration.
- `Papers.arxiv_2509_04112.isTestSupermartingale_spcciExpProcess`,
  `Papers.arxiv_2509_04112.isEProcess_spcciExpProcess`,
  `Papers.arxiv_2509_04112.isTestSupermartingale_spcciMixtureProcess`,
  `Papers.arxiv_2509_04112.isEProcess_spcciMixtureProcess`: validity of the exponential and
  mixture e-processes under $H_{0,\eta} : \alpha \le L_\eta$.
- `Papers.arxiv_2509_04112.nonempty_spcciPPWidening_set_iff`,
  `Papers.arxiv_2509_04112.measurable_spcciPPWidening`,
  `Papers.arxiv_2509_04112.spcciPP_high_prob_coverage`: feasibility, measurability, and
  Theorem E.1 high-probability marginal coverage for $\hat{\eta}^{++}$.
- `Papers.arxiv_2509_04112.spcciSingleWidening_zero_eq_rcps`,
  `Papers.arxiv_2509_04112.spcciPPWidening_le_of_forall_ge`,
  `Papers.arxiv_2509_04112.spcciPPWidening_le_of_zero_threshold`: exact $\lambda = 0$
  equivalence to real-data-only Hoeffding RCPS and finite-sample portfolio domination.
- `Papers.arxiv_2509_04112.spcciOracleThreshold`,
  `Papers.arxiv_2509_04112.tendsto_prob_spcciPPWidening_le_single_zero_add`,
  `Papers.arxiv_2509_04112.tendsto_prob_spcciPPWidening_le_single_zero_of_jump`: Theorem E.1
  asymptotic width non-inferiority of $\hat{\eta}^{++}$ relative to $\hat{\eta}(0)$ (for every
  $\varepsilon > 0$ in general, and at $\varepsilon = 0$ when $L_{\eta_1^\star} < \alpha$).

## Source correspondence

Compiled source `neurips_2026.tex` (`arXiv:2509.04112v3`):
- Appendix E, Eqs. (30)–(31) (lines 820–832): e-process validity, mixture thresholding, and
  exact $\lambda = 0$ RCPS equivalence.
- Appendix E, Theorem E.1 and Eq. (32) (lines 833–865): `spcciPP_high_prob_coverage`,
  `tendsto_prob_spcciPPWidening_le_single_zero_add`, and
  `tendsto_prob_spcciPPWidening_le_single_zero_of_jump`.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_04112

public section

/-! ### 1. Calibration group filtration, measurability, and supermartingale mixture helper -/

section CalibrationFiltration

/-- The `i`-th calibration group tuple combining `(X₁ i, Y₁s i, Yhat₁s i)` with its `r`
disjoint synthetic control samples `(X₀ (groupMember hr i k), Yhat₀s (groupMember hr i k))`. -/
@[expose] def calibrationGroup {Ω' α : Type*} {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → Ω' → α) (Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ)
    (X₀ : Fin n₀ → Ω' → α) (Yhat₀s : Fin n₀ → Ω' → ℝ)
    (i : Fin n₁) (ω' : Ω') : (α × ℝ × ℝ) × (Fin r → α × ℝ) :=
  ((X₁ i ω', Y₁s i ω', Yhat₁s i ω'),
    fun k : Fin r ↦ (X₀ (groupMember hr i k) ω', Yhat₀s (groupMember hr i k) ω'))

/-- Definitional expansion of `calibrationGroup`. -/
lemma calibrationGroup_def {Ω' α : Type*} {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → Ω' → α) (Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ)
    (X₀ : Fin n₀ → Ω' → α) (Yhat₀s : Fin n₀ → Ω' → ℝ) (i : Fin n₁) (ω' : Ω') :
    calibrationGroup hr X₁ Y₁s Yhat₁s X₀ Yhat₀s i ω' =
      ((X₁ i ω', Y₁s i ω', Yhat₁s i ω'),
        fun k : Fin r ↦ (X₀ (groupMember hr i k) ω', Yhat₀s (groupMember hr i k) ω')) := rfl

/-- Measurability of each `calibrationGroup` tuple map. -/
lemma measurable_calibrationGroup {Ω' α : Type*} [MeasurableSpace Ω'] [MeasurableSpace α]
    {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    {X₁ : Fin n₁ → Ω' → α} {Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ}
    {X₀ : Fin n₀ → Ω' → α} {Yhat₀s : Fin n₀ → Ω' → ℝ}
    (hX₁ : ∀ i, Measurable (X₁ i)) (hY₁s : ∀ i, Measurable (Y₁s i))
    (hYhat₁s : ∀ i, Measurable (Yhat₁s i))
    (hX₀ : ∀ j, Measurable (X₀ j)) (hYhat₀s : ∀ j, Measurable (Yhat₀s j)) (i : Fin n₁) :
    Measurable (calibrationGroup hr X₁ Y₁s Yhat₁s X₀ Yhat₀s i) :=
  ((hX₁ i).prodMk ((hY₁s i).prodMk (hYhat₁s i))).prodMk
    (measurable_pi_iff.mpr fun k ↦
      (hX₀ (groupMember hr i k)).prodMk (hYhat₀s (groupMember hr i k)))

/-- Prefix filtration generated by the first `k` calibration groups `calibrationGroup ... i`. -/
@[expose] noncomputable def calibrationGroupFiltration {Ω' α : Type*}
    {mΩ' : MeasurableSpace Ω'} [MeasurableSpace α] {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → Ω' → α) (Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ)
    (X₀ : Fin n₀ → Ω' → α) (Yhat₀s : Fin n₀ → Ω' → ℝ)
    (hX₁ : ∀ i, Measurable (X₁ i)) (hY₁s : ∀ i, Measurable (Y₁s i))
    (hYhat₁s : ∀ i, Measurable (Yhat₁s i))
    (hX₀ : ∀ j, Measurable (X₀ j)) (hYhat₀s : ∀ j, Measurable (Yhat₀s j)) :
    Filtration ℕ mΩ' where
  seq k := ⨆ (i : Fin n₁) (_ : i.1 < k),
    MeasurableSpace.comap (calibrationGroup hr X₁ Y₁s Yhat₁s X₀ Yhat₀s i) inferInstance
  mono' _ _ hk := iSup₂_mono' fun i hi ↦ ⟨i, lt_of_lt_of_le hi hk, le_rfl⟩
  le' _ := iSup₂_le fun i _ ↦
    (measurable_calibrationGroup hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s i).comap_le

/-- Coordinate σ-algebra formula for `calibrationGroupFiltration`. -/
lemma calibrationGroupFiltration_apply {Ω' α : Type*} {mΩ' : MeasurableSpace Ω'}
    [MeasurableSpace α] {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → Ω' → α) (Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ)
    (X₀ : Fin n₀ → Ω' → α) (Yhat₀s : Fin n₀ → Ω' → ℝ)
    (hX₁ : ∀ i, Measurable (X₁ i)) (hY₁s : ∀ i, Measurable (Y₁s i))
    (hYhat₁s : ∀ i, Measurable (Yhat₁s i))
    (hX₀ : ∀ j, Measurable (X₀ j)) (hYhat₀s : ∀ j, Measurable (Yhat₀s j)) (k : ℕ) :
    calibrationGroupFiltration hr X₁ Y₁s Yhat₁s X₀ Yhat₀s
        hX₁ hY₁s hYhat₁s hX₀ hYhat₀s k =
      ⨆ (i : Fin n₁) (_ : i.1 < k),
        MeasurableSpace.comap (calibrationGroup hr X₁ Y₁s Yhat₁s X₀ Yhat₀s i) inferInstance := rfl

private noncomputable def groupLossOfTuple {α : Type*} (r : ℕ) (qLo qHi e : α → ℝ)
    (p₁ p₀ lam η : ℝ) (u : (α × ℝ × ℝ) × (Fin r → α × ℝ)) : ℝ :=
  ((r : ℝ)⁻¹ * ∑ k : Fin r,
      lam * controlWeight p₀ e (u.2 k).1 *
        miscoverageLoss qLo qHi η (u.2 k).1 (u.2 k).2) -
    treatedWeight p₁ e u.1.1 * (lam * miscoverageLoss qLo qHi η u.1.1 u.1.2.2 -
      miscoverageLoss qLo qHi η u.1.1 u.1.2.1)

private lemma measurable_groupLossOfTuple {α : Type*} [MeasurableSpace α] (r : ℕ)
    {qLo qHi e : α → ℝ} (hqLo : Measurable qLo) (hqHi : Measurable qHi) (he : Measurable e)
    (p₁ p₀ lam η : ℝ) : Measurable (groupLossOfTuple r qLo qHi e p₁ p₀ lam η) := by
  have hm := measurable_miscoverageLoss hqLo hqHi η
  have hu₁ : Measurable (fun u : (α × ℝ × ℝ) × (Fin r → α × ℝ) ↦ u.1.1) :=
    measurable_fst.comp measurable_fst
  have hu_y : Measurable (fun u : (α × ℝ × ℝ) × (Fin r → α × ℝ) ↦ u.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hu_yh : Measurable (fun u : (α × ℝ × ℝ) × (Fin r → α × ℝ) ↦ u.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hk : ∀ k : Fin r, Measurable (fun u : (α × ℝ × ℝ) × (Fin r → α × ℝ) ↦ u.2 k) :=
    fun k ↦ (measurable_pi_apply (X := fun _ : Fin r ↦ α × ℝ) k).comp measurable_snd
  have hsum : Measurable (fun u : (α × ℝ × ℝ) × (Fin r → α × ℝ) ↦
      ∑ k : Fin r, lam * controlWeight p₀ e (u.2 k).1 *
        miscoverageLoss qLo qHi η (u.2 k).1 (u.2 k).2) :=
    Finset.measurable_fun_sum Finset.univ fun k _ ↦
      ((measurable_const.mul
        (measurable_const.div (measurable_const.sub (he.comp (measurable_fst.comp (hk k)))))).mul
        (hm.comp ((measurable_fst.comp (hk k)).prodMk (measurable_snd.comp (hk k)))))
  exact (measurable_const.mul hsum).sub
    ((measurable_const.div (he.comp hu₁)).mul
      ((measurable_const.mul (hm.comp (hu₁.prodMk hu_yh))).sub (hm.comp (hu₁.prodMk hu_y))))

private lemma weightedGroupDebiasedLoss_eq_groupLossOfTuple {Ω' α : Type*} {n₀ n₁ r : ℕ}
    (hr : r = groupSize n₀ n₁) (X₁ : Fin n₁ → Ω' → α) (Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ)
    (X₀ : Fin n₀ → Ω' → α) (Yhat₀s : Fin n₀ → Ω' → ℝ) (qLo qHi e : α → ℝ)
    (p₁ p₀ lam η : ℝ) (i : Fin n₁) (ω' : Ω') :
    weightedGroupDebiasedLoss hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
        lam η i =
      groupLossOfTuple r qLo qHi e p₁ p₀ lam η
        (calibrationGroup hr X₁ Y₁s Yhat₁s X₀ Yhat₀s i ω') := rfl

private lemma measurable_spcciExpProcess {Ω' α : Type*} [MeasurableSpace Ω'] [MeasurableSpace α]
    {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    {X₁ : Fin n₁ → Ω' → α} {Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ}
    {X₀ : Fin n₀ → Ω' → α} {Yhat₀s : Fin n₀ → Ω' → ℝ}
    (hX₁ : ∀ i, Measurable (X₁ i)) (hY₁s : ∀ i, Measurable (Y₁s i))
    (hYhat₁s : ∀ i, Measurable (Yhat₁s i))
    (hX₀ : ∀ j, Measurable (X₀ j)) (hYhat₀s : ∀ j, Measurable (Yhat₀s j))
    {qLo qHi e : α → ℝ} (hqLo : Measurable qLo) (hqHi : Measurable qHi) (he : Measurable e)
    (p₁ p₀ C δ αLevel lam η : ℝ) (k : ℕ) :
    Measurable (fun ω' ↦ spcciExpProcess hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
      (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
      (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
      C δ αLevel lam η k) := by
  simp only [spcciExpProcess_def]
  refine Real.continuous_exp.measurable.comp ((measurable_const.mul ?_).sub measurable_const)
  refine Finset.measurable_sum (Finset.range k) fun t _ ↦ ?_
  split_ifs with ht
  · refine measurable_const.sub ?_
    simp_rw [weightedGroupDebiasedLoss_eq_groupLossOfTuple]
    exact (measurable_groupLossOfTuple r hqLo hqHi he p₁ p₀ lam η).comp
      (measurable_calibrationGroup hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s ⟨t, ht⟩)
  · exact measurable_const

private lemma isTestSupermartingale_sum_mul {Ω' ι : Type*} {mΩ' : MeasurableSpace Ω'}
    {ℱ : Filtration ℕ mΩ'} {P : Measure Ω'} [IsProbabilityMeasure P]
    {s : Finset ι} {w : ι → ℝ} {M : ι → ℕ → Ω' → ℝ}
    (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j ≤ 1)
    (hM : ∀ j ∈ s, IsTestSupermartingale (M j) ℱ P) :
    IsTestSupermartingale (fun k ω' ↦ ∑ j ∈ s, w j * M j k ω') ℱ P := by
  classical
  have haux : ∀ t : Finset ι, (∀ j ∈ t, 0 ≤ w j) → (∀ j ∈ t, IsTestSupermartingale (M j) ℱ P) →
      StronglyAdapted ℱ (fun k ω' ↦ ∑ j ∈ t, w j * M j k ω') ∧
        (∀ k, Integrable (fun ω' ↦ ∑ j ∈ t, w j * M j k ω') P) ∧
        (∀ k, P[fun ω' ↦ ∑ j ∈ t, w j * M j (k + 1) ω' | ℱ k] ≤ᵐ[P]
          fun ω' ↦ ∑ j ∈ t, w j * M j k ω') ∧
        (∀ k, 0 ≤ᵐ[P] fun ω' ↦ ∑ j ∈ t, w j * M j k ω') ∧
        ∫ ω', (∑ j ∈ t, w j * M j 0 ω') ∂P ≤ ∑ j ∈ t, w j := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => exact fun _ _ ↦ ⟨fun _ ↦ stronglyMeasurable_zero, fun _ ↦ integrable_zero _ _ _,
        fun k ↦ by
          simp only [Finset.sum_empty]
          change P[(0 : Ω' → ℝ) | ℱ k] ≤ᵐ[P] (0 : Ω' → ℝ)
          rw [condExp_zero],
        fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl, by simp⟩
    | insert a t ha ih =>
      intro hwn hMt
      have hwa := hwn a (Finset.mem_insert_self a t)
      have hMa := hMt a (Finset.mem_insert_self a t)
      obtain ⟨hadp, hint, hcond, hnn, hint0⟩ := ih (fun j hj ↦ hwn j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hMt j (Finset.mem_insert_of_mem hj))
      simp_rw [Finset.sum_insert ha]
      refine ⟨fun k ↦ ((hMa.stronglyAdapted k).const_mul (w a)).add (hadp k),
        fun k ↦ ((hMa.integrable k).const_mul (w a)).add (hint k), fun k ↦ ?_, fun k ↦ ?_, ?_⟩
      · have hsmul := condExp_smul (μ := P) (w a) (M a (k + 1)) (ℱ k)
        filter_upwards [condExp_add ((hMa.integrable (k + 1)).const_mul (w a)) (hint (k + 1)) (ℱ k),
          hsmul, hMa.supermartingale.condExp_ae_le k.le_succ, hcond k] with ω' h0 h1 h2 h3
        rw [Pi.add_apply] at h0
        have h1' : P[fun x ↦ w a * M a (k + 1) x | ℱ k] ω' ≤ w a * M a k ω' := by
          have heq : (fun x ↦ w a * M a (k + 1) x) = w a • M a (k + 1) := rfl
          rw [heq, h1, Pi.smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left h2 hwa
        exact h0.trans_le (add_le_add h1' h3)
      · filter_upwards [hMa.ae_nonneg k, hnn k] with ω' h1 h2 using
          add_nonneg (mul_nonneg hwa h1) h2
      · rw [integral_add ((hMa.integrable 0).const_mul (w a)) (hint 0), integral_const_mul]
        exact add_le_add (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hMa.integral_zero_le_one hwa) hint0
  obtain ⟨hadp, hint, hcond, hnn, hint0⟩ := haux s hw_nn hM
  exact ⟨supermartingale_nat hadp hint hcond, hnn, hint0.trans hw_sum⟩

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end CalibrationFiltration

/-! ### 2. Right-continuity, feasibility, measurability, and portfolio bounds -/

section ProcessAndPortfolio

private lemma hoeffdingRadius_eq_div_sqrt {n₁ : ℕ} (hn₁ : 0 < n₁) {C δ : ℝ}
    (hC : 0 < C) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    hoeffdingRadius C n₁ δ = (2 * Real.log (1 / δ)) /
      (Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2)) * (n₁ : ℝ)) := by
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  have hL_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ₀).mpr hδ₁)
  have hs_pos : 0 < Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2)) * (n₁ : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hn₁_pos
  have hprod_pos : 0 < C * Real.sqrt ((1 / (2 * (n₁ : ℝ))) * Real.log (1 / δ)) :=
    mul_pos hC (Real.sqrt_pos.mpr (by positivity))
  rw [hoeffdingRadius_def, eq_div_iff hs_pos.ne',
    ← Real.sqrt_sq (mul_nonneg hprod_pos.le hs_pos.le),
    ← Real.sqrt_sq (by linarith : 0 ≤ 2 * Real.log (1 / δ))]
  congr 1
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hC.ne', hn₁_pos.ne']; ring

private lemma sInf_le_iff_mem_of_tendsto_antitone {E : ℝ → ℝ} {c : ℝ}
    (hcont : ∀ η (u : ℕ → ℝ), Antitone u → Tendsto u atTop (𝓝 η) →
      Tendsto (fun m ↦ E (u m)) atTop (𝓝 (E η)))
    (hne : {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η, c ≤ E η'}.Nonempty) (η : ℝ) :
    sInf {η' : ℝ | 0 ≤ η' ∧ ∀ η'' ≥ η', c ≤ E η''} ≤ η ↔
      0 ≤ η ∧ ∀ η' ≥ η, c ≤ E η' := by
  let S := {η' : ℝ | 0 ≤ η' ∧ ∀ η'' ≥ η', c ≤ E η''}
  have hbdd : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
  have hgt : ∀ η' > sInf S, c ≤ E η' := fun η' hη' ↦ by
    obtain ⟨η₁, hη₁S, hη₁lt⟩ := (csInf_lt_iff hbdd hne).mp hη'
    exact hη₁S.2 η' hη₁lt.le
  have hat : c ≤ E (sInf S) := by
    let u : ℕ → ℝ := fun k ↦ sInf S + 1 / ((k : ℝ) + 1)
    have hu_anti : Antitone u := fun _ _ hij ↦ by dsimp [u]; gcongr
    have hu_lim : Tendsto u atTop (𝓝 (sInf S)) := by
      simpa [u] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ge_of_tendsto (hcont (sInf S) u hu_anti hu_lim)
      (Eventually.of_forall fun k ↦ hgt (u k) (lt_add_of_pos_right _ (by positivity)))
  have hmem : sInf S ∈ S :=
    ⟨le_csInf hne fun _ h ↦ h.1, fun η' hη' ↦ (eq_or_lt_of_le hη').elim (fun e ↦ e ▸ hat) (hgt η')⟩
  exact ⟨fun hle ↦ ⟨hmem.1.trans hle, fun η' hη' ↦ hmem.2 η' (hle.trans hη')⟩, csInf_le hbdd⟩

private lemma miscoverageLoss_eq_zero_of_max_le {α : Type*} (qLo qHi : α → ℝ) {x : α} {y η : ℝ}
    (h : max 0 (cqrScore qLo qHi x y) ≤ η) : miscoverageLoss qLo qHi η x y = 0 := by
  rw [miscoverageLoss_eq_zero_iff, spcciInterval_def, ← cqrScore_le_iff_mem_Icc]
  exact (le_max_right 0 _).trans h

variable {α : Type*} {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
  (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
  (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ)

/-- Pointwise right-continuity of `η ↦ spcciExpProcess ... η k` along decreasing sequences. -/
theorem tendsto_spcciExpProcess_of_antitone (C δ αLevel lam : ℝ) (k : ℕ) {u : ℕ → ℝ} {η : ℝ}
    (hu_anti : Antitone u) (hu_lim : Tendsto u atTop (𝓝 η)) :
    Tendsto (fun m ↦ spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀
        C δ αLevel lam (u m) k) atTop
      (𝓝 (spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam η k)) := by
  simp only [spcciExpProcess_def]
  refine (Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.mul ?_).sub tendsto_const_nhds)
  refine tendsto_sum_finset (Finset.range k) fun t _ ↦ ?_
  by_cases ht : t < n₁
  · simp only [ht, ↓reduceDIte, weightedGroupDebiasedLoss_def]
    refine tendsto_const_nhds.sub ((tendsto_const_nhds.mul
      (tendsto_sum_finset Finset.univ fun j _ ↦ tendsto_const_nhds.mul
        (tendsto_miscoverageLoss_of_antitone qLo qHi
          (X₀ (groupMember hr ⟨t, ht⟩ j)) (Yhat₀ (groupMember hr ⟨t, ht⟩ j))
          hu_anti hu_lim))).sub (tendsto_const_nhds.mul ((tendsto_const_nhds.mul
      (tendsto_miscoverageLoss_of_antitone qLo qHi (X₁ ⟨t, ht⟩) (Yhat₁ ⟨t, ht⟩)
        hu_anti hu_lim)).sub (tendsto_miscoverageLoss_of_antitone qLo qHi
          (X₁ ⟨t, ht⟩) (Y₁ ⟨t, ht⟩) hu_anti hu_lim))))
  · simp only [ht, ↓reduceDIte, tendsto_const_nhds]

/-- Pointwise right-continuity of `η ↦ spcciMixtureProcess ... η k` along decreasing sequences. -/
theorem tendsto_spcciMixtureProcess_of_antitone (Λ : Finset ℝ) (prior : ℝ → ℝ)
    (C δ αLevel : ℝ) (k : ℕ) {u : ℕ → ℝ} {η : ℝ}
    (hu_anti : Antitone u) (hu_lim : Tendsto u atTop (𝓝 η)) :
    Tendsto (fun m ↦ spcciMixtureProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀
        Λ prior C δ αLevel (u m) k) atTop
      (𝓝 (spcciMixtureProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ Λ prior C δ αLevel η k)) :=
  tendsto_sum_finset Λ fun lam _ ↦ tendsto_const_nhds.mul
    (tendsto_spcciExpProcess_of_antitone hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀
      C δ αLevel lam k hu_anti hu_lim)

/-- Exact threshold equivalence for `spcciExpProcess ... n₁` when `0 < δ < 1`, `0 < C`, `0 < n₁`. -/
theorem spcciExpProcess_ge_one_div_iff (hn₁ : 0 < n₁) {C δ αLevel lam η : ℝ}
    (hC : 0 < C) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 / δ ≤ spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam η n₁ ↔
      weightedDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ lam η +
        hoeffdingRadius C n₁ δ ≤ αLevel := by
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  have hL_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ₀).mpr hδ₁)
  have hs_pos : 0 < Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2)) * (n₁ : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hn₁_pos
  have h1d : 1 / δ = Real.exp (Real.log (1 / δ)) := (Real.exp_log (one_div_pos.mpr hδ₀)).symm
  rw [spcciExpProcess_horizon hr hn₁.ne']
  conv_lhs => lhs; rw [h1d]
  rw [Real.exp_le_exp]
  constructor
  · intro h
    have h2 : 2 * Real.log (1 / δ) ≤
        (Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2)) * (n₁ : ℝ)) *
          (αLevel - weightedDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ lam η) := by
      linarith
    have h3 := (div_le_iff₀' hs_pos).mpr h2
    rw [← hoeffdingRadius_eq_div_sqrt hn₁ hC hδ₀ hδ₁] at h3
    linarith
  · intro h
    have h1 : (2 * Real.log (1 / δ)) /
        (Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2)) * (n₁ : ℝ)) ≤
        αLevel - weightedDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ lam η := by
      rw [← hoeffdingRadius_eq_div_sqrt hn₁ hC hδ₀ hδ₁]; linarith
    have h2 := (div_le_iff₀' hs_pos).mp h1
    linarith

private lemma exists_large_eta_loss_eq_zero :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ lam η, M ≤ η →
      weightedDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ lam η = 0 := by
  let f₁ : Fin n₁ → ℝ := fun i ↦
    max 0 (cqrScore qLo qHi (X₁ i) (Y₁ i)) + max 0 (cqrScore qLo qHi (X₁ i) (Yhat₁ i))
  let f₀ : Fin n₀ → ℝ := fun j ↦ max 0 (cqrScore qLo qHi (X₀ j) (Yhat₀ j))
  have hs₁ : 0 ≤ ∑ i : Fin n₁, f₁ i :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (le_max_left _ _) (le_max_left _ _)
  have hs₀ : 0 ≤ ∑ j : Fin n₀, f₀ j := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  refine ⟨(∑ i : Fin n₁, f₁ i) + ∑ j : Fin n₀, f₀ j, add_nonneg hs₁ hs₀, fun lam η hη ↦ ?_⟩
  have h1 : ∀ i : Fin n₁, miscoverageLoss qLo qHi η (X₁ i) (Y₁ i) = 0 := fun i ↦
    miscoverageLoss_eq_zero_of_max_le qLo qHi ((le_add_of_nonneg_right (le_max_left _ _)).trans
      ((Finset.single_le_sum (f := f₁) (fun k _ ↦ add_nonneg (le_max_left _ _) (le_max_left _ _))
        (Finset.mem_univ i)).trans ((le_add_of_nonneg_right hs₀).trans hη)))
  have h2 : ∀ i : Fin n₁, miscoverageLoss qLo qHi η (X₁ i) (Yhat₁ i) = 0 := fun i ↦
    miscoverageLoss_eq_zero_of_max_le qLo qHi ((le_add_of_nonneg_left (le_max_left _ _)).trans
      ((Finset.single_le_sum (f := f₁) (fun k _ ↦ add_nonneg (le_max_left _ _) (le_max_left _ _))
        (Finset.mem_univ i)).trans ((le_add_of_nonneg_right hs₀).trans hη)))
  have h0 : ∀ j : Fin n₀, miscoverageLoss qLo qHi η (X₀ j) (Yhat₀ j) = 0 := fun j ↦
    miscoverageLoss_eq_zero_of_max_le qLo qHi
      ((Finset.single_le_sum (f := f₀) (fun k _ ↦ le_max_left _ _) (Finset.mem_univ j)).trans
        ((le_add_of_nonneg_left hs₁).trans hη))
  simp [weightedDebiasedLossEst_def, weightedGroupDebiasedLoss_def, h1, h2, h0]

/-- Feasibility characterization for `spcciSingleWidening`: the upward-closed threshold set is
nonempty iff `hoeffdingRadius C n₁ δ ≤ αLevel`. -/
theorem nonempty_spcciSingleWidening_set_iff (hn₁ : 0 < n₁) {C δ αLevel lam : ℝ}
    (hC : 0 < C) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η,
      1 / δ ≤ spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam η' n₁}.Nonempty
      ↔ hoeffdingRadius C n₁ δ ≤ αLevel := by
  obtain ⟨M, hM_nn, hM_zero⟩ :=
    exists_large_eta_loss_eq_zero hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀
  refine ⟨fun ⟨η, _, hη⟩ ↦ ?_, fun hrad ↦ ⟨M, hM_nn, fun η' hη' ↦ ?_⟩⟩
  · have hge := hη (max η M) (le_max_left _ _)
    rwa [spcciExpProcess_ge_one_div_iff hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ hn₁ hC hδ₀ hδ₁,
      hM_zero lam (max η M) (le_max_right _ _), zero_add] at hge
  · rwa [spcciExpProcess_ge_one_div_iff hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ hn₁ hC hδ₀ hδ₁,
      hM_zero lam η' hη', zero_add]

/-- Feasibility characterization for `spcciPPWidening`: the mixture upward-closed threshold set
is nonempty iff `hoeffdingRadius C n₁ δ ≤ αLevel`. -/
theorem nonempty_spcciPPWidening_set_iff (hn₁ : 0 < n₁) {Λ : Finset ℝ} {prior : ℝ → ℝ}
    (hprior_sum : ∑ lam ∈ Λ, prior lam = 1) {C δ αLevel : ℝ}
    (hC : 0 < C) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η,
      1 / δ ≤ spcciMixtureProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀
        Λ prior C δ αLevel η' n₁}.Nonempty ↔
      hoeffdingRadius C n₁ δ ≤ αLevel := by
  obtain ⟨M, hM_nn, hM_zero⟩ :=
    exists_large_eta_loss_eq_zero hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀
  have hmix_eq : ∀ η' ≥ M,
      spcciMixtureProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ Λ prior C δ αLevel η' n₁ =
        spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel 0 η' n₁ := fun η' hη' ↦ by
    simp only [spcciMixtureProcess_def]
    have hconst : ∀ lam ∈ Λ,
        spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam η' n₁ =
          spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel 0 η' n₁ := fun lam _ ↦ by
      rw [spcciExpProcess_horizon hr hn₁.ne', spcciExpProcess_horizon hr hn₁.ne',
        hM_zero lam η' hη', hM_zero 0 η' hη']
    rw [Finset.sum_congr rfl fun lam hlam ↦ by rw [hconst lam hlam], ← Finset.sum_mul, hprior_sum,
      one_mul]
  refine ⟨fun ⟨η, _, hη⟩ ↦ ?_, fun hrad ↦ ⟨M, hM_nn, fun η' hη' ↦ ?_⟩⟩
  · have hge := hη (max η M) (le_max_left _ _)
    rwa [hmix_eq (max η M) (le_max_right _ _),
      spcciExpProcess_ge_one_div_iff hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ hn₁ hC hδ₀ hδ₁,
      hM_zero 0 (max η M) (le_max_right _ _), zero_add] at hge
  · rwa [hmix_eq η' hη',
      spcciExpProcess_ge_one_div_iff hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ hn₁ hC hδ₀ hδ₁,
      hM_zero 0 η' hη', zero_add]

/-- Attainment and upward-closed characterization of `spcciSingleWidening`. -/
theorem spcciSingleWidening_le_iff (hn₁ : 0 < n₁) {C δ αLevel lam : ℝ}
    (hC : 0 < C) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hrad : hoeffdingRadius C n₁ δ ≤ αLevel) (η : ℝ) :
    spcciSingleWidening hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam ≤ η ↔
      0 ≤ η ∧ ∀ η' ≥ η,
        1 / δ ≤ spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam η' n₁ :=
  sInf_le_iff_mem_of_tendsto_antitone
    (E := fun η' ↦ spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam η' n₁)
    (fun _ _ hu hlim ↦ tendsto_spcciExpProcess_of_antitone hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀
      C δ αLevel lam n₁ hu hlim)
    ((nonempty_spcciSingleWidening_set_iff hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ hn₁
      hC hδ₀ hδ₁).mpr hrad) η

/-- Attainment and upward-closed characterization of `spcciPPWidening`. -/
theorem spcciPPWidening_le_iff (hn₁ : 0 < n₁) {Λ : Finset ℝ} {prior : ℝ → ℝ}
    (hprior_sum : ∑ lam ∈ Λ, prior lam = 1) {C δ αLevel : ℝ}
    (hC : 0 < C) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hrad : hoeffdingRadius C n₁ δ ≤ αLevel) (η : ℝ) :
    spcciPPWidening hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ Λ prior C δ αLevel ≤ η ↔
      0 ≤ η ∧ ∀ η' ≥ η,
        1 / δ ≤ spcciMixtureProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀
          Λ prior C δ αLevel η' n₁ :=
  sInf_le_iff_mem_of_tendsto_antitone
    (E := fun η' ↦ spcciMixtureProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀
      Λ prior C δ αLevel η' n₁)
    (fun _ _ hu hlim ↦ tendsto_spcciMixtureProcess_of_antitone hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀
      Λ prior C δ αLevel n₁ hu hlim)
    ((nonempty_spcciPPWidening_set_iff hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ hn₁ hprior_sum
      hC hδ₀ hδ₁).mpr hrad) η

/-- Exact equivalence between `spcciSingleWidening ... 0` and real-data-only Hoeffding RCPS. -/
theorem spcciSingleWidening_zero_eq_rcps (hn₁ : 0 < n₁) (hw₁ : ∀ i, 0 ≤ w₁ i)
    {C δ αLevel : ℝ} (hC : 0 < C) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    spcciSingleWidening hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel 0 =
      sInf {η : ℝ | 0 ≤ η ∧
        (n₁ : ℝ)⁻¹ * ∑ i : Fin n₁, w₁ i * miscoverageLoss qLo qHi η (X₁ i) (Y₁ i) +
          hoeffdingRadius C n₁ δ ≤ αLevel} := by
  have hset : {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η,
      1 / δ ≤ spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel 0 η' n₁} =
      {η : ℝ | 0 ≤ η ∧
        (n₁ : ℝ)⁻¹ * ∑ i : Fin n₁, w₁ i * miscoverageLoss qLo qHi η (X₁ i) (Y₁ i) +
          hoeffdingRadius C n₁ δ ≤ αLevel} := by
    ext η; simp only [Set.mem_ofPred_eq]; refine ⟨fun ⟨hη₀, hη⟩ ↦ ⟨hη₀, ?_⟩, fun ⟨hη₀, hη⟩ ↦
      ⟨hη₀, fun η' hη' ↦ ?_⟩⟩
    · simpa only [weightedDebiasedLossEst_def, weightedGroupDebiasedLoss_zero] using
        (spcciExpProcess_ge_one_div_iff hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ hn₁
          hC hδ₀ hδ₁).mp (hη η le_rfl)
    · rw [spcciExpProcess_ge_one_div_iff hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ hn₁ hC hδ₀ hδ₁]
      have hanti := weightedDebiasedLossEst_zero_antitone hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi hw₁ w₀ hη'
      have hη'₀ : weightedDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ 0 η +
          hoeffdingRadius C n₁ δ ≤ αLevel := by
        simpa only [weightedDebiasedLossEst_def, weightedGroupDebiasedLoss_zero] using hη
      linarith
  rw [spcciSingleWidening_def, hset]

/-- Universal portfolio domination: if component `lam ∈ Λ` satisfies the inflated threshold
`1 / (prior lam * δ) ≤ spcciExpProcess ... lam η' n₁` for all `η' ≥ η ≥ 0`, then
`spcciPPWidening ≤ η`. -/
theorem spcciPPWidening_le_of_forall_ge {Λ : Finset ℝ} {prior : ℝ → ℝ}
    (hprior_nn : ∀ lam' ∈ Λ, 0 ≤ prior lam') {lam : ℝ} (hlam : lam ∈ Λ)
    (hprior_pos : 0 < prior lam) {C δ αLevel η : ℝ} (hη₀ : 0 ≤ η)
    (hge : ∀ η' ≥ η,
      1 / (prior lam * δ) ≤
        spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam η' n₁) :
    spcciPPWidening hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ Λ prior C δ αLevel ≤ η := by
  refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hη₀, fun η' hη' ↦ ?_⟩
  have hsingle : prior lam *
      spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam η' n₁ ≤
      spcciMixtureProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ Λ prior C δ αLevel η' n₁ := by
    rw [spcciMixtureProcess_def]
    exact Finset.single_le_sum (fun lam' hlam' ↦ mul_nonneg (hprior_nn lam' hlam')
      (spcciExpProcess_pos hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam' η' n₁).le) hlam
  have hmul : 1 / δ ≤ prior lam *
      spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam η' n₁ := by
    have h1 := mul_le_mul_of_nonneg_left (hge η' hη') hprior_pos.le
    rwa [mul_one_div, div_mul_eq_div_div, div_self hprior_pos.ne'] at h1
  exact hmul.trans hsingle

/-- Explicit finite-sample `λ = 0` portfolio bound for `spcciPPWidening` with log-prior slack. -/
theorem spcciPPWidening_le_of_zero_threshold (hn₁ : 0 < n₁) (hw₁ : ∀ i, 0 ≤ w₁ i)
    {Λ : Finset ℝ} {prior : ℝ → ℝ} (hprior_nn : ∀ lam' ∈ Λ, 0 ≤ prior lam')
    (h0_mem : (0 : ℝ) ∈ Λ) (hprior0_pos : 0 < prior 0) {C δ αLevel η : ℝ}
    (hC : 0 < C) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hη₀ : 0 ≤ η)
    (hle : weightedDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ 0 η +
      hoeffdingRadius C n₁ δ +
      C * Real.log (1 / prior 0) / Real.sqrt (8 * (n₁ : ℝ) * Real.log (1 / δ)) ≤ αLevel) :
    spcciPPWidening hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ Λ prior C δ αLevel ≤ η := by
  refine spcciPPWidening_le_of_forall_ge hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ hprior_nn
    h0_mem hprior0_pos hη₀ fun η' hη' ↦ ?_
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  have hL_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ₀).mpr hδ₁)
  have hs_pos : 0 < Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2)) * (n₁ : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hn₁_pos
  have h1pd : 1 / (prior 0 * δ) = Real.exp (Real.log (1 / δ) + Real.log (1 / prior 0)) := by
    rw [Real.exp_add, Real.exp_log (one_div_pos.mpr hδ₀),
      Real.exp_log (one_div_pos.mpr hprior0_pos)]
    ring
  rw [spcciExpProcess_horizon hr hn₁.ne', h1pd, Real.exp_le_exp]
  have hanti := weightedDebiasedLossEst_zero_antitone hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi hw₁ w₀ hη'
  have hpen_eq : C * Real.log (1 / prior 0) / Real.sqrt (8 * (n₁ : ℝ) * Real.log (1 / δ)) =
      Real.log (1 / prior 0) /
        (Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2)) * (n₁ : ℝ)) := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne' hs_pos.ne']
    have hsq_eq : Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2)) * (n₁ : ℝ) * C =
        Real.sqrt (8 * (n₁ : ℝ) * Real.log (1 / δ)) := by
      rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hn₁_pos.le) hC.le)]
      congr 1; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hC.ne', hn₁_pos.ne']
    calc C * Real.log (1 / prior 0) *
          (Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2)) * (n₁ : ℝ))
        = Real.log (1 / prior 0) *
            (Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2)) * (n₁ : ℝ) * C) := by ring
      _ = Real.log (1 / prior 0) * Real.sqrt (8 * (n₁ : ℝ) * Real.log (1 / δ)) := by rw [hsq_eq]
  have hbound : (2 * Real.log (1 / δ) + Real.log (1 / prior 0)) /
        (Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2)) * (n₁ : ℝ)) ≤
      αLevel - weightedDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ 0 η' := by
    rw [add_div, ← hoeffdingRadius_eq_div_sqrt hn₁ hC hδ₀ hδ₁, ← hpen_eq]; linarith
  linarith [(div_le_iff₀' hs_pos).mp hbound]

end ProcessAndPortfolio

section MeasurabilityAndOracle

private lemma exists_antitone_rat_tendsto (η : ℝ) :
    ∃ q : ℕ → ℚ, (∀ k, η ≤ (q k : ℝ)) ∧ Antitone (fun k ↦ (q k : ℝ)) ∧
      Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝 η) := by
  let q : ℕ → ℚ := fun k ↦ (Int.ceil (η * (2 : ℝ) ^ k) : ℚ) / (2 : ℚ) ^ k
  have h2k_pos : ∀ k : ℕ, (0 : ℝ) < (2 : ℝ) ^ k := fun k ↦ pow_pos zero_lt_two k
  have hq_eq : ∀ k, (q k : ℝ) = (Int.ceil (η * (2 : ℝ) ^ k) : ℝ) / (2 : ℝ) ^ k := fun k ↦ by
    simp [q, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow]
  have hle : ∀ k, η ≤ (q k : ℝ) := fun k ↦ hq_eq k ▸ (le_div_iff₀ (h2k_pos k)).mpr (Int.le_ceil _)
  have hanti : Antitone (fun k ↦ (q k : ℝ)) := antitone_nat_of_succ_le fun k ↦ by
    have hmul : η * (2 : ℝ) ^ (k + 1) ≤ ((2 * Int.ceil (η * (2 : ℝ) ^ k) : ℤ) : ℝ) := by
      push_cast; rw [pow_succ]; linarith [Int.le_ceil (η * (2 : ℝ) ^ k)]
    have hcast : (Int.ceil (η * (2 : ℝ) ^ (k + 1)) : ℝ) ≤ 2 * (Int.ceil (η * (2 : ℝ) ^ k) : ℝ) := by
      exact_mod_cast Int.ceil_le.mpr hmul
    rw [hq_eq (k + 1), hq_eq k, div_le_div_iff₀ (h2k_pos (k + 1)) (h2k_pos k)]
    calc (Int.ceil (η * (2 : ℝ) ^ (k + 1)) : ℝ) * (2 : ℝ) ^ k
        ≤ (2 * (Int.ceil (η * (2 : ℝ) ^ k) : ℝ)) * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hcast (h2k_pos k).le
      _ = (Int.ceil (η * (2 : ℝ) ^ k) : ℝ) * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hlt : ∀ k, (q k : ℝ) ≤ η + ((2 : ℝ) ^ k)⁻¹ := fun k ↦ by
    rw [hq_eq k, div_le_iff₀ (h2k_pos k), add_mul, inv_mul_cancel₀ (h2k_pos k).ne']
    exact (Int.ceil_lt_add_one _).le
  have hinv : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact ⟨q, hle, hanti, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using tendsto_const_nhds.add hinv) hle hlt⟩

private lemma measurable_sInf_widening {Ω' : Type*} [MeasurableSpace Ω']
    {E : ℝ → Ω' → ℝ} {c : ℝ} (hE_meas : ∀ q : ℚ, Measurable (E q))
    (hcont : ∀ ω' η (u : ℕ → ℝ), Antitone u → Tendsto u atTop (𝓝 η) →
      Tendsto (fun m ↦ E (u m) ω') atTop (𝓝 (E η ω')))
    (hne : ∀ ω', {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η, c ≤ E η' ω'}.Nonempty) :
    Measurable (fun ω' ↦ sInf {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η, c ≤ E η' ω'}) := by
  refine measurable_of_Iic fun t ↦ ?_
  by_cases ht : t < 0
  · have hemp : (fun ω' ↦ sInf {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η, c ≤ E η' ω'}) ⁻¹' Set.Iic t = ∅ := by
      ext ω'; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le ht (le_csInf (hne ω') fun _ h ↦ h.1)
    exact hemp ▸ MeasurableSet.empty
  · have heq : (fun ω' ↦ sInf {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η, c ≤ E η' ω'}) ⁻¹' Set.Iic t =
        ⋂ (q : ℚ), ⋂ (_ : t ≤ (q : ℝ)), {ω' | c ≤ E q ω'} := by
      ext ω'; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [sInf_le_iff_mem_of_tendsto_antitone (hcont ω') (hne ω') t]
      refine ⟨fun ⟨_, h⟩ q hq ↦ h q hq, fun hq ↦ ⟨not_lt.mp ht, fun η' hη' ↦ ?_⟩⟩
      obtain ⟨q, hle, hanti, hlim⟩ := exists_antitone_rat_tendsto η'
      exact ge_of_tendsto (hcont ω' η' (fun k ↦ (q k : ℝ)) hanti hlim)
        (Eventually.of_forall fun k ↦ hq (q k) (hη'.trans (hle k)))
    exact heq ▸ MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le measurable_const (hE_meas q)

section WideningMeasurability

variable {Ω' α : Type*} [MeasurableSpace Ω'] [MeasurableSpace α]
  {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁) (hn₁ : 0 < n₁)
  {X₁ : Fin n₁ → Ω' → α} {Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ}
  {X₀ : Fin n₀ → Ω' → α} {Yhat₀s : Fin n₀ → Ω' → ℝ}
  (hX₁ : ∀ i, Measurable (X₁ i)) (hY₁s : ∀ i, Measurable (Y₁s i))
  (hYhat₁s : ∀ i, Measurable (Yhat₁s i))
  (hX₀ : ∀ j, Measurable (X₀ j)) (hYhat₀s : ∀ j, Measurable (Yhat₀s j))
  {qLo qHi e : α → ℝ} (hqLo : Measurable qLo) (hqHi : Measurable qHi) (he : Measurable e)
  (p₁ p₀ : ℝ) {C δ αLevel : ℝ} (hC : 0 < C) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
  (hrad : hoeffdingRadius C n₁ δ ≤ αLevel)

include hn₁ hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hqLo hqHi he hC hδ₀ hδ₁ hrad

/-- Measurability of `spcciSingleWidening` when the threshold problem is feasible. -/
theorem measurable_spcciSingleWidening (lam : ℝ) :
    Measurable (fun ω' ↦ spcciSingleWidening hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
      (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
      (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
      C δ αLevel lam) :=
  measurable_sInf_widening
    (fun q ↦ measurable_spcciExpProcess hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hqLo hqHi he
      p₁ p₀ C δ αLevel lam q n₁)
    (fun ω' _ _ hu hlim ↦ tendsto_spcciExpProcess_of_antitone hr (fun i' ↦ X₁ i' ω')
      (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω')
      qLo qHi (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
      C δ αLevel lam n₁ hu hlim)
    (fun ω' ↦ (nonempty_spcciSingleWidening_set_iff hr (fun i' ↦ X₁ i' ω')
      (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω')
      qLo qHi (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
      hn₁ hC hδ₀ hδ₁).mpr hrad)

/-- Measurability of `spcciPPWidening` when the threshold problem is feasible. -/
theorem measurable_spcciPPWidening {Λ : Finset ℝ} {prior : ℝ → ℝ}
    (hprior_sum : ∑ lam ∈ Λ, prior lam = 1) :
    Measurable (fun ω' ↦ spcciPPWidening hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
      (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
      (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
      Λ prior C δ αLevel) :=
  measurable_sInf_widening
    (fun q ↦ by
      simp only [spcciMixtureProcess_def]
      exact Finset.measurable_sum Λ fun lam _ ↦ measurable_const.mul
        (measurable_spcciExpProcess hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hqLo hqHi he
          p₁ p₀ C δ αLevel lam q n₁))
    (fun ω' _ _ hu hlim ↦ tendsto_spcciMixtureProcess_of_antitone hr (fun i' ↦ X₁ i' ω')
      (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω')
      qLo qHi (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
      Λ prior C δ αLevel n₁ hu hlim)
    (fun ω' ↦ (nonempty_spcciPPWidening_set_iff hr (fun i' ↦ X₁ i' ω')
      (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω')
      qLo qHi (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
      hn₁ hprior_sum hC hδ₀ hδ₁).mpr hrad)

end WideningMeasurability

private lemma integrable_miscoverageLoss_all {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α} {Y₁ : Ω → ℝ} {qLo qHi : α → ℝ}
    (hX : Measurable X) (hY₁ : Measurable Y₁) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
    (η : ℝ) : Integrable (fun ω ↦ miscoverageLoss qLo qHi η (X ω) (Y₁ ω)) μ :=
  Integrable.of_bound
    ((measurable_miscoverageLoss hqLo hqHi η).comp (hX.prodMk hY₁)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (miscoverageLoss_nonneg _ _ _ _ _)]
      exact miscoverageLoss_le_one _ _ _ _ _)

private lemma tendsto_expectedMiscoverageLoss_nat_atTop {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α} {Y₁ : Ω → ℝ}
    {qLo qHi : α → ℝ} (hX : Measurable X) (hY₁ : Measurable Y₁) (hqLo : Measurable qLo)
    (hqHi : Measurable qHi) :
    Tendsto (fun k : ℕ ↦ expectedMiscoverageLoss μ X Y₁ qLo qHi (k : ℝ)) atTop (𝓝 0) := by
  have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun k ↦ (integrable_miscoverageLoss_all μ hX hY₁ hqLo hqHi (k : ℝ)).aestronglyMeasurable)
    (integrable_const 1)
    (fun k ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (miscoverageLoss_nonneg _ _ _ _ _)]
      exact miscoverageLoss_le_one _ _ _ _ _)
    (Eventually.of_forall fun ω ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge (cqrScore qLo qHi (X ω) (Y₁ ω))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      symm; rw [miscoverageLoss_eq_zero_iff, spcciInterval_def, ← cqrScore_le_iff_mem_Icc]
      exact hN.trans (Nat.cast_le.mpr hk))
  simpa only [expectedMiscoverageLoss_def, integral_zero] using hlim

private lemma measureReal_widening_lt_le_of_eProcess {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω'} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ'}
    {W : Ω' → ℝ} {E : ℝ → ℕ → Ω' → ℝ} {ηStar δ : ℝ} (hδ₀ : 0 < δ)
    (hW_nn : ∀ ω', 0 ≤ W ω') (hηStar_nn : 0 ≤ ηStar)
    (hE_ep : ∀ η, 0 ≤ η → η < ηStar → IsEProcess (E η) ℱ P)
    (hW_le : ∀ η ω', 0 ≤ η → W ω' ≤ η → ∃ t : ℕ, 1 / δ ≤ E η t ω') :
    P.real {ω' | W ω' < ηStar} ≤ δ := by
  rcases eq_or_lt_of_le hηStar_nn with hzero | hpos
  · have hemp : {ω' | W ω' < ηStar} = ∅ := by
      ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, ← hzero]
      exact hW_nn ω'
    exact hemp ▸ (measureReal_empty.symm ▸ hδ₀.le)
  · let u : ℕ → ℝ := fun k ↦ (1 - 1 / ((k : ℝ) + 2)) * ηStar
    have hu_nn : ∀ k, 0 ≤ u k := fun k ↦
      mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))) hpos.le
    have hu_lt : ∀ k, u k < ηStar := fun k ↦ by
      simpa only [one_mul] using mul_lt_mul_of_pos_right (sub_lt_self 1 (by positivity)) hpos
    have hu_mono : Monotone u := fun _ _ hij ↦
      mul_le_mul_of_nonneg_right (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
        (by gcongr)) 1) hpos.le
    have hu_lim : Tendsto u atTop (𝓝 ηStar) := by
      have h0l : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have hrew : (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) =
            fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) := by ext k; push_cast; ring
        exact hrew ▸ (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto _ _ (𝓝 (0 : ℝ))).comp
          (tendsto_add_atTop_nat 1)
      simpa [u] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0l).mul_const ηStar
    let Aset : ℕ → Set Ω' := fun k ↦ {ω' | W ω' ≤ u k}
    have hUnion : {ω' | W ω' < ηStar} = ⋃ k : ℕ, Aset k := by
      ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Aset]
      exact ⟨fun hlt ↦ (hu_lim.eventually (lt_mem_nhds hlt)).exists.imp fun k hk ↦ hk.le,
        fun ⟨k, hk⟩ ↦ hk.trans_lt (hu_lt k)⟩
    have hA_le : ∀ k : ℕ, P.real (Aset k) ≤ δ := fun k ↦
      (measureReal_mono (fun _ h ↦ hW_le (u k) _ (hu_nn k) h) (measure_ne_top P _)).trans
        ((hE_ep (u k) (hu_nn k) (hu_lt k)).measureReal_exists_one_div_le hδ₀)
    have hlim_P : Tendsto (fun k ↦ P.real (Aset k)) atTop (𝓝 (P.real (⋃ k : ℕ, Aset k))) := by
      simpa only [Function.comp_def, measureReal_def] using
        (ENNReal.tendsto_toReal (measure_ne_top P (⋃ k : ℕ, Aset k))).comp
          (tendsto_measure_iUnion_atTop (fun _ _ hij _ h ↦ h.trans (hu_mono hij)))
    exact hUnion ▸ le_of_tendsto hlim_P (Eventually.of_forall hA_le)

/-- Oracle strict-miscoverage threshold $\eta_1^\star = \inf\{\eta \ge 0 : L_\eta < \alpha\}$. -/
@[expose] noncomputable def spcciOracleThreshold {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → α) (Y₁ : Ω → ℝ) (qLo qHi : α → ℝ) (αLevel : ℝ) : ℝ :=
  sInf {η : ℝ | 0 ≤ η ∧ expectedMiscoverageLoss μ X Y₁ qLo qHi η < αLevel}

/-- Definitional expansion of `spcciOracleThreshold`. -/
lemma spcciOracleThreshold_def {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → α) (Y₁ : Ω → ℝ) (qLo qHi : α → ℝ) (αLevel : ℝ) :
    spcciOracleThreshold μ X Y₁ qLo qHi αLevel =
      sInf {η : ℝ | 0 ≤ η ∧ expectedMiscoverageLoss μ X Y₁ qLo qHi η < αLevel} := rfl

private lemma spcciOracleThreshold_nonneg {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y₁ : Ω → ℝ} {qLo qHi : α → ℝ}
    (hX : Measurable X) (hY₁ : Measurable Y₁) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
    {αLevel : ℝ} (hα₀ : 0 < αLevel) : 0 ≤ spcciOracleThreshold μ X Y₁ qLo qHi αLevel := by
  obtain ⟨k, hk⟩ := ((tendsto_expectedMiscoverageLoss_nat_atTop μ hX hY₁ hqLo hqHi).eventually
    (gt_mem_nhds hα₀)).exists
  exact le_csInf ⟨(k : ℝ), Nat.cast_nonneg k, hk⟩ fun _ h ↦ h.1

private lemma expectedMiscoverageLoss_lt_of_oracle_lt {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y₁ : Ω → ℝ}
    {qLo qHi : α → ℝ} (hX : Measurable X) (hY₁ : Measurable Y₁) (hqLo : Measurable qLo)
    (hqHi : Measurable qHi) {αLevel η : ℝ} (hα₀ : 0 < αLevel)
    (hlt : spcciOracleThreshold μ X Y₁ qLo qHi αLevel < η) :
    expectedMiscoverageLoss μ X Y₁ qLo qHi η < αLevel := by
  have hne : {η' : ℝ | 0 ≤ η' ∧ expectedMiscoverageLoss μ X Y₁ qLo qHi η' < αLevel}.Nonempty := by
    obtain ⟨k, hk⟩ := ((tendsto_expectedMiscoverageLoss_nat_atTop μ hX hY₁ hqLo hqHi).eventually
      (gt_mem_nhds hα₀)).exists
    exact ⟨(k : ℝ), Nat.cast_nonneg k, hk⟩
  have hbdd : BddBelow {η' : ℝ | 0 ≤ η' ∧ expectedMiscoverageLoss μ X Y₁ qLo qHi η' < αLevel} :=
    ⟨0, fun _ h ↦ h.1⟩
  obtain ⟨η₀, hη₀S, hη₀lt⟩ := (csInf_lt_iff hbdd hne).mp hlt
  exact ((expectedMiscoverageLoss_antitone
    (integrable_miscoverageLoss_all μ hX hY₁ hqLo hqHi)) hη₀lt.le).trans_lt hη₀S.2

end MeasurabilityAndOracle

/-! ### 3. E-process validity, SP-CCI++ coverage, and calibration concentration helpers -/

section CalibrationModel

variable {Ω Ω' α : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  {mΩ' : MeasurableSpace Ω'} [MeasurableSpace α]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure Ω'} [IsProbabilityMeasure P]
  {n₀ n₁ r : ℕ} (hn₁ : 0 < n₁) (hle : n₁ ≤ n₀) (hr : r = groupSize n₀ n₁)
  {X : Ω → α} {A : Ω → Bool} {Y₁ Yhat₁ : Ω → ℝ}
  (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable Y₁) (hYhat₁ : Measurable Yhat₁)
  (hCI_Y₁ : CondIndep (MeasurableSpace.comap X inferInstance)
    (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Y₁ inferInstance)
    hX.comap_le μ)
  (hCI_Yhat₁ : CondIndep (MeasurableSpace.comap X inferInstance)
    (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Yhat₁ inferInstance)
    hX.comap_le μ)
  {e qLo qHi : α → ℝ} (he : Measurable e) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
  (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ] propensityScore A (MeasurableSpace.comap X inferInstance) μ)
  {eMin eMax : ℝ} (heMin : 0 < eMin) (heMax : eMax < 1)
  (hoverlap : ∀ᵐ ω ∂μ,
    eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ∧
      propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ≤ eMax)
  {X₁ : Fin n₁ → Ω' → α} {Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ}
  {X₀ : Fin n₀ → Ω' → α} {Yhat₀s : Fin n₀ → Ω' → ℝ}
  (hX₁ : ∀ i, Measurable (X₁ i)) (hY₁s : ∀ i, Measurable (Y₁s i))
  (hYhat₁s : ∀ i, Measurable (Yhat₁s i))
  (hX₀ : ∀ j, Measurable (X₀ j)) (hYhat₀s : ∀ j, Measurable (Yhat₀s j))
  (hlaw₁ : ∀ i : Fin n₁,
    Measure.map (fun ω' ↦ (X₁ i ω', Y₁s i ω', Yhat₁s i ω')) P =
      Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = true}))
  (hlaw₀ : ∀ j : Fin n₀,
    Measure.map (fun ω' ↦ (X₀ j ω', Yhat₀s j ω')) P =
      Measure.map (fun ω ↦ (X ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = false}))
  (hindep : iIndepFun (calibrationGroup hr X₁ Y₁s Yhat₁s X₀ Yhat₀s) P)

include hn₁ hle hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁ he hqLo hqHi he_eq heMin heMax hoverlap
  hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ hindep

/-- Under $H_{0,\eta} : \alpha \le L_\eta$, the canonical exponential process
`spcciExpProcess` is a test supermartingale on the calibration group filtration. -/
theorem isTestSupermartingale_spcciExpProcess {δ αLevel lam η : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hH0 : αLevel ≤ expectedMiscoverageLoss μ X Y₁ qLo qHi η) :
    IsTestSupermartingale
      (fun k ω' ↦ spcciExpProcess hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω'))
        (hoeffdingRangeConst eMin eMax) δ αLevel lam η k)
      (calibrationGroupFiltration hr X₁ Y₁s Yhat₁s X₀ Yhat₀s hX₁ hY₁s hYhat₁s hX₀ hYhat₀s) P := by
  let p₁ := μ.real {ω | A ω = true}
  let p₀ := μ.real {ω | A ω = false}
  let C := hoeffdingRangeConst eMin eMax
  have hC_pos : 0 < C := hoeffdingRangeConst_pos heMin heMax
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ₀).mpr hδ₁)
  let tTilt : ℝ := Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2))
  have htTilt_nn : 0 ≤ tTilt := Real.sqrt_nonneg _
  let Z : ℕ → Ω' → ℝ := fun t ω' ↦ if ht : t < n₁ then
    αLevel - weightedGroupDebiasedLoss hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
      (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
      (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
      lam η ⟨t, ht⟩
    else 0
  let ℱ := calibrationGroupFiltration hr X₁ Y₁s Yhat₁s X₀ Yhat₀s hX₁ hY₁s hYhat₁s hX₀ hYhat₀s
  have hZ_comp : ∀ t (ht : t < n₁),
      Z t = (fun u ↦ αLevel - groupLossOfTuple r qLo qHi e p₁ p₀ lam η u) ∘
        calibrationGroup hr X₁ Y₁s Yhat₁s X₀ Yhat₀s ⟨t, ht⟩ := fun t ht ↦ by
    ext ω'; simp [Z, ht, weightedGroupDebiasedLoss_eq_groupLossOfTuple]
  have h_eq : (fun k ω' ↦ spcciExpProcess hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
      (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
      (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
      C δ αLevel lam η k) = subgaussianExpProcess Z (C ^ 2 / 4) tTilt := by
    ext k ω'
    have htTilt_sq : tTilt ^ 2 = 8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2) :=
      Real.sq_sqrt (by positivity)
    rw [spcciExpProcess_def, subgaussianExpProcess_def]
    have hsum_eq : (∑ t ∈ Finset.range k,
        if ht : t < n₁ then
          αLevel - weightedGroupDebiasedLoss hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
            (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
            (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
            lam η ⟨t, ht⟩
        else 0) = ∑ t ∈ Finset.range k, Z t ω' := rfl
    have htTilt_eq : Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2)) = tTilt := rfl
    rw [hsum_eq, htTilt_eq]
    congr 2
    rw [htTilt_sq]
    field_simp [hC_pos.ne', hn₁_pos.ne']; ring
  have hZ_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Z t) := fun t ↦ by
    by_cases ht : t < n₁
    · rw [hZ_comp t ht]
      exact ((measurable_const.sub (measurable_groupLossOfTuple r hqLo hqHi he p₁ p₀ lam η)).comp
        (comap_measurable _)).stronglyMeasurable.mono
        (le_iSup₂_of_le (⟨t, ht⟩ : Fin n₁) (Nat.lt_succ_self t) le_rfl)
    · exact (by ext ω'; simp [Z, ht] : Z t = 0) ▸ stronglyMeasurable_zero
  let c : ℝ≥0 := ⟨C ^ 2 / 4, by positivity⟩
  have hZ_subG : ∀ t (ht : t < n₁), HasSubgaussianMGF (fun ω' ↦ Z t ω' - P[Z t]) c P := by
    intro t ht
    let i : Fin n₁ := ⟨t, ht⟩
    have hae := ae_weightedGroupDebiasedLoss_mem_Icc hn₁ hle hr hX hY₁ hYhat₁ qLo qHi he he_eq
      heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ hlam η i
    have hmem : ∀ᵐ ω' ∂P,
        Z t ω' ∈ Set.Icc (αLevel - (1 / eMin + 1 / (1 - eMax))) (αLevel - (-(1 / eMin))) := by
      filter_upwards [hae] with ω' hω'
      have hZω : Z t ω' = αLevel - weightedGroupDebiasedLoss hr (fun i' ↦ X₁ i' ω')
          (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω')
          (fun j' ↦ Yhat₀s j' ω') qLo qHi (fun i' ↦ treatedWeight p₁ e (X₁ i' ω'))
          (fun j' ↦ controlWeight p₀ e (X₀ j' ω')) lam η i := by simp [Z, ht, i]
      exact hZω ▸ ⟨sub_le_sub_left hω'.2 _, sub_le_sub_left hω'.1 _⟩
    have hmZ : Measurable (Z t) := (hZ_comp t ht) ▸
      (measurable_const.sub (measurable_groupLossOfTuple r hqLo hqHi he p₁ p₀ lam η)).comp
        (measurable_calibrationGroup hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s i)
    have hc_eq : (‖(αLevel - (-(1 / eMin))) - (αLevel - (1 / eMin + 1 / (1 - eMax)))‖₊ / 2) ^ 2 =
        c := by
      ext; change ((‖(αLevel - (-(1 / eMin))) - (αLevel - (1 / eMin + 1 / (1 - eMax)))‖₊ / 2) ^ 2 :
        ℝ) = C ^ 2 / 4
      simp only [coe_nnNorm]
      rw [show (αLevel - (-(1 / eMin))) - (αLevel - (1 / eMin + 1 / (1 - eMax))) = C from by
        dsimp [C]; rw [hoeffdingRangeConst_def]; ring, Real.norm_of_nonneg hC_pos.le]; ring
    exact hc_eq ▸ hasSubgaussianMGF_of_mem_Icc hmZ.aemeasurable hmem
  have hZ_int : ∀ t, Integrable (fun ω' ↦ Real.exp (tTilt * Z t ω')) P := fun t ↦ by
    by_cases ht : t < n₁
    · have hexp_eq : (fun ω' ↦ Real.exp (tTilt * Z t ω')) =
          fun ω' ↦ Real.exp (tTilt * P[Z t]) * Real.exp (tTilt * (Z t ω' - P[Z t])) := by
        ext ω'; rw [← Real.exp_add]; congr 1; ring
      exact hexp_eq ▸ ((hZ_subG t ht).integrable_exp_mul tTilt).const_mul _
    · exact (by ext ω'; simp [Z, ht] :
        (fun ω' ↦ Real.exp (tTilt * Z t ω')) = fun _ ↦ (1 : ℝ)) ▸ integrable_const 1
  have hZ_mgf : ∀ t, P[fun ω' ↦ Real.exp (tTilt * Z t ω') | ℱ t] ≤ᵐ[P]
      fun _ ↦ Real.exp ((C ^ 2 / 4) * tTilt ^ 2 / 2) := fun t ↦ by
    by_cases ht : t < n₁
    · let i : Fin n₁ := ⟨t, ht⟩
      let m : Fin n₁ → MeasurableSpace Ω' := fun j ↦
        MeasurableSpace.comap (calibrationGroup hr X₁ Y₁s Yhat₁s X₀ Yhat₀s j) inferInstance
      have hm_le : ∀ j, m j ≤ mΩ' := fun j ↦
        (measurable_calibrationGroup hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s j).comap_le
      have hdisj : Disjoint ({i} : Set (Fin n₁)) {j : Fin n₁ | j.1 < t} := by
        rw [Set.disjoint_singleton_left, Set.mem_ofPred_eq]; exact Nat.lt_irrefl t
      have hind_alg : Indep (m i) (ℱ t) P := by
        simpa [m, ℱ, calibrationGroupFiltration_apply, iSup_singleton] using
          indep_iSup_of_disjoint hm_le hindep.iIndep hdisj
      have hsm_exp : StronglyMeasurable[m i] (fun ω' ↦ Real.exp (tTilt * Z t ω')) := by
        have hcexp : (fun ω' ↦ Real.exp (tTilt * Z t ω')) =
            (fun u ↦ Real.exp (tTilt * (αLevel - groupLossOfTuple r qLo qHi e p₁ p₀ lam η u))) ∘
              calibrationGroup hr X₁ Y₁s Yhat₁s X₀ Yhat₀s i := by
          ext ω'; simp [Z, ht, i, weightedGroupDebiasedLoss_eq_groupLossOfTuple]
        exact hcexp ▸ ((Real.continuous_exp.measurable.comp (measurable_const.mul
          (measurable_const.sub (measurable_groupLossOfTuple r hqLo hqHi he p₁ p₀ lam η)))).comp
          (comap_measurable _)).stronglyMeasurable
      have hce := condExp_indep_eq (hm_le i) (ℱ.le t) hsm_exp hind_alg
      have hmean_Z : P[Z t] = αLevel - expectedMiscoverageLoss μ X Y₁ qLo qHi η := by
        have hZ_eq : Z t = fun ω' ↦ αLevel - weightedGroupDebiasedLoss hr (fun i' ↦ X₁ i' ω')
            (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω')
            (fun j' ↦ Yhat₀s j' ω') qLo qHi (fun i' ↦ treatedWeight p₁ e (X₁ i' ω'))
            (fun j' ↦ controlWeight p₀ e (X₀ j' ω')) lam η i := by ext ω'; simp [Z, ht, i]
        rw [hZ_eq, integral_sub (integrable_const αLevel)
          (integrable_weightedGroupDebiasedLoss hr hX hY₁ hYhat₁ he hqLo hqHi he_eq heMin heMax
            hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ lam η i), integral_const,
          probReal_univ, smul_eq_mul, one_mul,
          integral_weightedGroupDebiasedLoss_eq hn₁ hle hr hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁ he
            hqLo hqHi he_eq heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ lam η i]
      have hmgf_le : ∫ ω', Real.exp (tTilt * Z t ω') ∂P ≤
          Real.exp ((C ^ 2 / 4) * tTilt ^ 2 / 2) := by
        have hexp_eq : (fun ω' ↦ Real.exp (tTilt * Z t ω')) =
            fun ω' ↦ Real.exp (tTilt * P[Z t]) * Real.exp (tTilt * (Z t ω' - P[Z t])) := by
          ext ω'; rw [← Real.exp_add]; congr 1; ring
        rw [hexp_eq, integral_const_mul]
        have h1 : Real.exp (tTilt * P[Z t]) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos htTilt_nn (by rw [hmean_Z]; linarith))
        have h2 : ∫ ω', Real.exp (tTilt * (Z t ω' - P[Z t])) ∂P ≤
            Real.exp ((C ^ 2 / 4) * tTilt ^ 2 / 2) := by
          change mgf (fun ω' ↦ Z t ω' - P[Z t]) P tTilt ≤ Real.exp ((c : ℝ) * tTilt ^ 2 / 2)
          exact (hZ_subG t ht).mgf_le tTilt
        calc Real.exp (tTilt * P[Z t]) * ∫ ω', Real.exp (tTilt * (Z t ω' - P[Z t])) ∂P
            ≤ 1 * Real.exp ((C ^ 2 / 4) * tTilt ^ 2 / 2) :=
              mul_le_mul h1 h2 (integral_nonneg fun _ ↦ Real.exp_nonneg _) zero_le_one
          _ = Real.exp ((C ^ 2 / 4) * tTilt ^ 2 / 2) := one_mul _
      filter_upwards [hce] with ω' hω'; exact hω' ▸ hmgf_le
    · rw [show (fun ω' ↦ Real.exp (tTilt * Z t ω')) = fun _ ↦ (1 : ℝ) from by ext ω'; simp [Z, ht],
        condExp_const (ℱ.le t) (1 : ℝ)]
      exact Eventually.of_forall fun _ ↦ Real.one_le_exp (by positivity)
  exact h_eq ▸ isTestSupermartingale_subgaussianExpProcess hZ_meas hZ_int hZ_mgf

/-- Under $H_{0,\eta} : \alpha \le L_\eta$, `spcciExpProcess` is an e-process on the
calibration group filtration. -/
theorem isEProcess_spcciExpProcess {δ αLevel lam η : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hH0 : αLevel ≤ expectedMiscoverageLoss μ X Y₁ qLo qHi η) :
    IsEProcess
      (fun k ω' ↦ spcciExpProcess hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω'))
        (hoeffdingRangeConst eMin eMax) δ αLevel lam η k)
      (calibrationGroupFiltration hr X₁ Y₁s Yhat₁s X₀ Yhat₀s hX₁ hY₁s hYhat₁s hX₀ hYhat₀s) P :=
  (isTestSupermartingale_spcciExpProcess hn₁ hle hr hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁
    he hqLo hqHi he_eq heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀
    hindep hδ₀ hδ₁ hlam hH0).isEProcess

/-- Under $H_{0,\eta} : \alpha \le L_\eta$, the SP-CCI++ mixture `spcciMixtureProcess` over
`Λ ⊆ [0, 1]` with subconvex nonnegative prior weights is a test supermartingale. -/
theorem isTestSupermartingale_spcciMixtureProcess {Λ : Finset ℝ} {prior : ℝ → ℝ}
    (hΛ : ∀ lam ∈ Λ, lam ∈ Set.Icc (0 : ℝ) 1)
    (hprior_nn : ∀ lam ∈ Λ, 0 ≤ prior lam) (hprior_sum : ∑ lam ∈ Λ, prior lam ≤ 1)
    {δ αLevel η : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hH0 : αLevel ≤ expectedMiscoverageLoss μ X Y₁ qLo qHi η) :
    IsTestSupermartingale
      (fun k ω' ↦ spcciMixtureProcess hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω'))
        Λ prior (hoeffdingRangeConst eMin eMax) δ αLevel η k)
      (calibrationGroupFiltration hr X₁ Y₁s Yhat₁s X₀ Yhat₀s hX₁ hY₁s hYhat₁s hX₀ hYhat₀s) P :=
  isTestSupermartingale_sum_mul hprior_nn hprior_sum fun lam hlam ↦
    isTestSupermartingale_spcciExpProcess hn₁ hle hr hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁
      he hqLo hqHi he_eq heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀
      hindep hδ₀ hδ₁ (hΛ lam hlam) hH0

/-- Under $H_{0,\eta} : \alpha \le L_\eta$, the SP-CCI++ mixture `spcciMixtureProcess` is a
valid e-process on the calibration group filtration. -/
theorem isEProcess_spcciMixtureProcess {Λ : Finset ℝ} {prior : ℝ → ℝ}
    (hΛ : ∀ lam ∈ Λ, lam ∈ Set.Icc (0 : ℝ) 1)
    (hprior_nn : ∀ lam ∈ Λ, 0 ≤ prior lam) (hprior_sum : ∑ lam ∈ Λ, prior lam ≤ 1)
    {δ αLevel η : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hH0 : αLevel ≤ expectedMiscoverageLoss μ X Y₁ qLo qHi η) :
    IsEProcess
      (fun k ω' ↦ spcciMixtureProcess hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω'))
        Λ prior (hoeffdingRangeConst eMin eMax) δ αLevel η k)
      (calibrationGroupFiltration hr X₁ Y₁s Yhat₁s X₀ Yhat₀s hX₁ hY₁s hYhat₁s hX₀ hYhat₀s) P :=
  (isTestSupermartingale_spcciMixtureProcess hn₁ hle hr hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁
    he hqLo hqHi he_eq heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀
    hindep hΛ hprior_nn hprior_sum hδ₀ hδ₁ hH0).isEProcess

/-- **Theorem E.1 (Coverage guarantee of SP-CCI++)**: under calibration group independence,
strict overlap, and feasibility `hoeffdingRadius (hoeffdingRangeConst eMin eMax) n₁ δ ≤ αLevel`,
`spcciPPWidening` ($\hat{\eta}^{++}$) satisfies the high-probability coverage guarantee
`1 - δ ≤ P.real {ω' | 1 - αLevel ≤ μ.real {ω | Y₁ ω ∈ Γ^{++}(X ω)}}`. -/
theorem spcciPP_high_prob_coverage {Λ : Finset ℝ} {prior : ℝ → ℝ}
    (hΛ : ∀ lam ∈ Λ, lam ∈ Set.Icc (0 : ℝ) 1)
    (hprior_nn : ∀ lam ∈ Λ, 0 ≤ prior lam) (hprior_sum : ∑ lam ∈ Λ, prior lam = 1)
    {δ αLevel : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hrad : hoeffdingRadius (hoeffdingRangeConst eMin eMax) n₁ δ ≤ αLevel) :
    1 - δ ≤ P.real {ω' | 1 - αLevel ≤
      μ.real {ω | Y₁ ω ∈ spcciInterval qLo qHi
        (spcciPPWidening hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
          (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
          (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
          (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω'))
          Λ prior (hoeffdingRangeConst eMin eMax) δ αLevel) (X ω)}} := by
  let C := hoeffdingRangeConst eMin eMax
  have hC_pos : 0 < C := hoeffdingRangeConst_pos heMin heMax
  have hα₀ : 0 < αLevel := by
    have hL : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ₀).mpr hδ₁)
    have hrp : 0 < hoeffdingRadius C n₁ δ := by rw [hoeffdingRadius_def]; positivity
    exact hrp.trans_le hrad
  let p₁ := μ.real {ω | A ω = true}
  let p₀ := μ.real {ω | A ω = false}
  let W : Ω' → ℝ := fun ω' ↦ spcciPPWidening hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
    (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
    (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
    Λ prior C δ αLevel
  have hW_meas : Measurable W := measurable_spcciPPWidening hr hn₁ hX₁ hY₁s hYhat₁s hX₀
    hYhat₀s hqLo hqHi he p₁ p₀ hC_pos hδ₀ hδ₁ hrad hprior_sum
  have hint_loss := integrable_miscoverageLoss_all μ hX hY₁ hqLo hqHi
  have hL_anti : Antitone (expectedMiscoverageLoss μ X Y₁ qLo qHi) :=
    expectedMiscoverageLoss_antitone hint_loss
  have hS_ne : {η : ℝ | 0 ≤ η ∧ expectedMiscoverageLoss μ X Y₁ qLo qHi η ≤ αLevel}.Nonempty := by
    obtain ⟨k, hk⟩ := ((tendsto_expectedMiscoverageLoss_nat_atTop μ hX hY₁ hqLo hqHi).eventually
      (gt_mem_nhds hα₀)).exists
    exact ⟨(k : ℝ), Nat.cast_nonneg k, hk.le⟩
  have hbdd_S : BddBelow {η : ℝ | 0 ≤ η ∧ expectedMiscoverageLoss μ X Y₁ qLo qHi η ≤ αLevel} :=
    ⟨0, fun _ h ↦ h.1⟩
  let ηStar : ℝ := sInf {η : ℝ | 0 ≤ η ∧ expectedMiscoverageLoss μ X Y₁ qLo qHi η ≤ αLevel}
  have hηStar_le : expectedMiscoverageLoss μ X Y₁ qLo qHi ηStar ≤ αLevel := by
    let u : ℕ → ℝ := fun k ↦ ηStar + 1 / ((k : ℝ) + 1)
    have hu_anti : Antitone u := fun _ _ hij ↦ by dsimp [u]; gcongr
    have hu_lim : Tendsto u atTop (𝓝 ηStar) := by
      simpa [u] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hu_le : ∀ k, expectedMiscoverageLoss μ X Y₁ qLo qHi (u k) ≤ αLevel := fun k ↦ by
      obtain ⟨η, hηS, hηlt⟩ := (csInf_lt_iff hbdd_S hS_ne).mp
        (lt_add_of_pos_right ηStar (by positivity : 0 < 1 / ((k : ℝ) + 1)))
      exact (hL_anti hηlt.le).trans hηS.2
    exact le_of_tendsto (tendsto_expectedMiscoverageLoss_of_antitone
      (fun η ↦ (hint_loss η).aestronglyMeasurable) hu_anti hu_lim) (Eventually.of_forall hu_le)
  have hW_lt_le : P.real {ω' | W ω' < ηStar} ≤ δ :=
    measureReal_widening_lt_le_of_eProcess hδ₀
      (fun ω' ↦ le_csInf ((nonempty_spcciPPWidening_set_iff hr (fun i' ↦ X₁ i' ω')
        (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω')
        qLo qHi (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
        hn₁ hprior_sum hC_pos hδ₀ hδ₁).mpr hrad) fun _ h ↦ h.1)
      (le_csInf hS_ne fun _ h ↦ h.1)
      (fun η hη₀ hηlt ↦ isEProcess_spcciMixtureProcess hn₁ hle hr hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁
        he hqLo hqHi he_eq heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀
        hindep hΛ hprior_nn hprior_sum.le hδ₀ hδ₁.le (by
          by_contra hnot
          exact not_le_of_gt hηlt (csInf_le hbdd_S ⟨hη₀, (not_le.mp hnot).le⟩)))
      (fun η ω' _ hleW ↦ ⟨n₁, ((spcciPPWidening_le_iff hr (fun i' ↦ X₁ i' ω')
        (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω')
        qLo qHi (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
        hn₁ hprior_sum hC_pos hδ₀ hδ₁ hrad η).mp hleW).2 η le_rfl⟩)
  have hsub_lt : {ω' | αLevel < expectedMiscoverageLoss μ X Y₁ qLo qHi (W ω')} ⊆
      {ω' | W ω' < ηStar} := fun ω' hω' ↦ by
    simp only [Set.mem_ofPred_eq] at hω' ⊢; by_contra hnot
    linarith [hL_anti (not_lt.mp hnot), hηStar_le]
  have hGood_eq : {ω' | 1 - αLevel ≤ μ.real {ω | Y₁ ω ∈ spcciInterval qLo qHi (W ω') (X ω)}} =
      {ω' | expectedMiscoverageLoss μ X Y₁ qLo qHi (W ω') ≤ αLevel} := by
    ext ω'
    have hm_int : MeasurableSet {ω | Y₁ ω ∈ spcciInterval qLo qHi (W ω') (X ω)} := by
      simp only [mem_spcciInterval_iff]
      exact (measurableSet_le (hqLo.comp hX |>.sub measurable_const) hY₁).inter
        (measurableSet_le hY₁ (hqHi.comp hX |>.add measurable_const))
    exact (expectedMiscoverageLoss_le_iff_coverage hm_int).symm
  have hc := measureReal_compl
    (measurableSet_le (hL_anti.measurable.comp hW_meas) (measurable_const (a := αLevel))) (μ := P)
  rw [probReal_univ, show {a | (expectedMiscoverageLoss μ X Y₁ qLo qHi ∘ W) a ≤ αLevel}ᶜ =
      {ω' | αLevel < expectedMiscoverageLoss μ X Y₁ qLo qHi (W ω')} by ext ω'; simp] at hc
  change P.real {ω' | αLevel < expectedMiscoverageLoss μ X Y₁ qLo qHi (W ω')} =
    1 - P.real {ω' | expectedMiscoverageLoss μ X Y₁ qLo qHi (W ω') ≤ αLevel} at hc
  change 1 - δ ≤ P.real {ω' | 1 - αLevel ≤ μ.real {ω | Y₁ ω ∈ spcciInterval qLo qHi (W ω') (X ω)}}
  rw [hGood_eq]; linarith [(measureReal_mono hsub_lt (measure_ne_top P _)).trans hW_lt_le]

omit [StandardBorelSpace Ω] [IsProbabilityMeasure μ] [IsProbabilityMeasure P] hn₁ hle hr hA
  hCI_Y₁ hCI_Yhat₁ hqLo hqHi heMin heMax hX₀ hYhat₀s hlaw₀ hindep in
private lemma measureReal_not_forall_eMin_le_eq_zero :
    P.real {ω' | ¬ ∀ i' : Fin n₁, eMin ≤ e (X₁ i' ω')} = 0 := by
  have hae₁_μ : ∀ᵐ ω ∂μ, eMin ≤ e (X ω) := by
    filter_upwards [he_eq, hoverlap] with ω h1 h2; linarith [h2.1]
  have hae₁_P : ∀ i : Fin n₁, ∀ᵐ ω' ∂P, eMin ≤ e (X₁ i ω') := fun i ↦ by
    have hmS : MeasurableSet {p : α × ℝ × ℝ | eMin ≤ e p.1} :=
      measurableSet_le measurable_const (he.comp measurable_fst)
    rw [← ae_map_iff (hX₁ i |>.prodMk (hY₁s i |>.prodMk (hYhat₁s i))).aemeasurable hmS,
      hlaw₁ i, ae_map_iff (hX.prodMk (hY₁.prodMk hYhat₁)).aemeasurable hmS]
    exact cond_absolutelyContinuous hae₁_μ
  rw [measureReal_def, ae_iff.mp (eventually_all.mpr hae₁_P), ENNReal.toReal_zero]

private lemma measureReal_spcciSingleWidening_zero_lt_oracle_le {δ αLevel : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hrad : hoeffdingRadius (hoeffdingRangeConst eMin eMax) n₁ δ ≤ αLevel) :
    P.real {ω' | spcciSingleWidening hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω'))
        (hoeffdingRangeConst eMin eMax) δ αLevel 0 <
      spcciOracleThreshold μ X Y₁ qLo qHi αLevel} ≤ δ := by
  let C := hoeffdingRangeConst eMin eMax
  have hC_pos : 0 < C := hoeffdingRangeConst_pos heMin heMax
  have hα₀ : 0 < αLevel := by
    have hL : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ₀).mpr hδ₁)
    have hrp : 0 < hoeffdingRadius C n₁ δ := by rw [hoeffdingRadius_def]; positivity
    exact hrp.trans_le hrad
  refine measureReal_widening_lt_le_of_eProcess hδ₀
    (fun ω' ↦ le_csInf ((nonempty_spcciSingleWidening_set_iff hr (fun i' ↦ X₁ i' ω')
      (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω')
      qLo qHi (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
      (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω'))
      hn₁ hC_pos hδ₀ hδ₁).mpr hrad) fun _ h ↦ h.1)
    (spcciOracleThreshold_nonneg hX hY₁ hqLo hqHi hα₀)
    (fun η hη₀ hηlt ↦ isEProcess_spcciExpProcess hn₁ hle hr hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁
      he hqLo hqHi he_eq heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀
      hindep hδ₀ hδ₁.le ⟨le_rfl, zero_le_one⟩ (by
        by_contra hnot
        exact not_le_of_gt hηlt
          (csInf_le ⟨(0 : ℝ), fun (_ : ℝ) h ↦ h.1⟩ ⟨hη₀, not_le.mp hnot⟩)))
    (fun η ω' _ hleW ↦ ⟨n₁, ((spcciSingleWidening_le_iff hr (fun i' ↦ X₁ i' ω')
      (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω')
      qLo qHi (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
      (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω'))
      hn₁ hC_pos hδ₀ hδ₁ hrad η).mp hleW).2 η le_rfl⟩)

private lemma measureReal_weightedDebiasedLossEst_zero_gt_le {γ : ℝ} (hγ : 0 < γ) (η : ℝ) :
    P.real {ω' | expectedMiscoverageLoss μ X Y₁ qLo qHi η + γ / 2 <
        weightedDebiasedLossEst hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
          (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
          (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
          (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω')) 0 η} ≤
      Real.exp (-((n₁ : ℝ) * γ ^ 2 / (2 * (hoeffdingRangeConst eMin eMax) ^ 2))) := by
  let C := hoeffdingRangeConst eMin eMax
  have hC_pos : 0 < C := hoeffdingRangeConst_pos heMin heMax
  let p₁ := μ.real {ω | A ω = true}
  let p₀ := μ.real {ω | A ω = false}
  let Lη := expectedMiscoverageLoss μ X Y₁ qLo qHi η
  let Z : Fin n₁ → Ω' → ℝ := fun i ω' ↦ weightedGroupDebiasedLoss hr (fun i' ↦ X₁ i' ω')
    (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω')
    qLo qHi (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
    0 η i
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ by
    have hZeq : Z i = groupLossOfTuple r qLo qHi e p₁ p₀ 0 η ∘
        calibrationGroup hr X₁ Y₁s Yhat₁s X₀ Yhat₀s i := by
      ext ω'; dsimp [Z]; rw [weightedGroupDebiasedLoss_eq_groupLossOfTuple]
    exact hZeq ▸ (measurable_groupLossOfTuple r hqLo hqHi he p₁ p₀ 0 η).comp
      (measurable_calibrationGroup hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s i)
  have h_ind : iIndepFun (fun i ω' ↦ Z i ω' - Lη) P :=
    hindep.comp (fun (_ : Fin n₁) u ↦ groupLossOfTuple r qLo qHi e p₁ p₀ 0 η u - Lη)
      (fun _ ↦ (measurable_groupLossOfTuple r hqLo hqHi he p₁ p₀ 0 η).sub measurable_const)
  let c : ℝ≥0 := ⟨C ^ 2 / 4, by positivity⟩
  have hsg : ∀ i : Fin n₁, HasSubgaussianMGF (fun ω' ↦ Z i ω' - Lη) c P := fun i ↦ by
    have hmem := ae_weightedGroupDebiasedLoss_mem_Icc hn₁ hle hr hX hY₁ hYhat₁ qLo qHi he he_eq
      heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ ⟨le_rfl, zero_le_one⟩ η i
    have hint := integral_weightedGroupDebiasedLoss_eq hn₁ hle hr hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁
      he hqLo hqHi he_eq heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ 0 η i
    have hc_eq : (‖(1 / eMin + 1 / (1 - eMax)) - (-(1 / eMin))‖₊ / 2) ^ 2 = c := by
      ext; change ((‖(1 / eMin + 1 / (1 - eMax)) - (-(1 / eMin))‖₊ / 2) ^ 2 : ℝ) = C ^ 2 / 4
      simp only [coe_nnNorm, show (1 / eMin + 1 / (1 - eMax)) - (-(1 / eMin)) = C from by
        dsimp [C]; rw [hoeffdingRangeConst_def]; ring, Real.norm_of_nonneg hC_pos.le]; ring
    have heq : (fun ω' ↦ Z i ω' - P[Z i]) = fun ω' ↦ Z i ω' - Lη := by
      ext ω'; change Z i ω' - (∫ ω'', Z i ω'' ∂P) = Z i ω' - Lη; rw [hint]
    exact heq ▸ hc_eq ▸ hasSubgaussianMGF_of_mem_Icc (hZ_meas i).aemeasurable hmem
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_ind (c := fun _ ↦ c)
    (s := Finset.univ) (fun i _ ↦ hsg i) (by positivity : 0 ≤ (n₁ : ℝ) * (γ / 2))
  have hsub : {ω' | Lη + γ / 2 < weightedDebiasedLossEst hr (fun i' ↦ X₁ i' ω')
        (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω')
        qLo qHi (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
        0 η} ⊆ {ω' | (n₁ : ℝ) * (γ / 2) ≤ ∑ i : Fin n₁, (Z i ω' - Lη)} := fun ω' hω' ↦ by
    have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
    have hlt : Lη + γ / 2 < (n₁ : ℝ)⁻¹ * ∑ i : Fin n₁, Z i ω' := by
      simpa [weightedDebiasedLossEst_def, Z] using hω'
    have hmul := mul_lt_mul_of_pos_left hlt hn₁_pos
    rw [mul_add, mul_inv_cancel_left₀ hn₁_pos.ne'] at hmul
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hexp : Real.exp (-((n₁ : ℝ) * (γ / 2)) ^ 2 / (2 * ↑(∑ _ : Fin n₁, c))) =
      Real.exp (-((n₁ : ℝ) * γ ^ 2 / (2 * C ^ 2))) := by
    have hn₁_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
    have hsum_c : (↑(∑ _ : Fin n₁, c) : ℝ) = (n₁ : ℝ) * C ^ 2 / 4 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
        NNReal.coe_natCast]
      change (n₁ : ℝ) * (C ^ 2 / 4) = (n₁ : ℝ) * C ^ 2 / 4; ring
    rw [hsum_c]; congr 1; field_simp [hn₁_ne, hC_pos.ne']; ring
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (hhoeff.trans_eq hexp)

end CalibrationModel

/-! ### 4. Theorem E.1 asymptotic width non-inferiority of SP-CCI++ -/

section Asymptotics

variable {ι Ω α : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] [MeasurableSpace α]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {l : Filter ι}
  {n₀ n₁ r : ι → ℕ} (hr : ∀ m, r m = groupSize (n₀ m) (n₁ m))
  (hn₁ : ∀ᶠ m in l, 0 < n₁ m) (hle : ∀ᶠ m in l, n₁ m ≤ n₀ m)
  {δ : ι → ℝ} (hδ₀ : ∀ᶠ m in l, 0 < δ m) (hδ₁ : ∀ᶠ m in l, δ m < 1)
  (hδ_lim : Tendsto δ l (𝓝 0))
  (hlog_lim : Tendsto (fun m ↦ Real.log (1 / δ m) / (n₁ m : ℝ)) l (𝓝 0))
  {X : Ω → α} {A : Ω → Bool} {Y₁ Yhat₁ : Ω → ℝ}
  (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable Y₁) (hYhat₁ : Measurable Yhat₁)
  (hCI_Y₁ : CondIndep (MeasurableSpace.comap X inferInstance)
    (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Y₁ inferInstance)
    hX.comap_le μ)
  (hCI_Yhat₁ : CondIndep (MeasurableSpace.comap X inferInstance)
    (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Yhat₁ inferInstance)
    hX.comap_le μ)
  {e qLo qHi : α → ℝ} (he : Measurable e) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
  (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ] propensityScore A (MeasurableSpace.comap X inferInstance) μ)
  {eMin eMax : ℝ} (heMin : 0 < eMin) (heMax : eMax < 1)
  (hoverlap : ∀ᵐ ω ∂μ,
    eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ∧
      propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ≤ eMax)
  {Ω' : ι → Type*} [∀ m, MeasurableSpace (Ω' m)] (P : ∀ m, Measure (Ω' m))
  [∀ m, IsProbabilityMeasure (P m)]
  (X₁ : ∀ m, Fin (n₁ m) → Ω' m → α) (Y₁s Yhat₁s : ∀ m, Fin (n₁ m) → Ω' m → ℝ)
  (X₀ : ∀ m, Fin (n₀ m) → Ω' m → α) (Yhat₀s : ∀ m, Fin (n₀ m) → Ω' m → ℝ)
  (hX₁ : ∀ m i, Measurable (X₁ m i)) (hY₁s : ∀ m i, Measurable (Y₁s m i))
  (hYhat₁s : ∀ m i, Measurable (Yhat₁s m i))
  (hX₀ : ∀ m j, Measurable (X₀ m j)) (hYhat₀s : ∀ m j, Measurable (Yhat₀s m j))
  (hlaw₁ : ∀ m (i : Fin (n₁ m)),
    Measure.map (fun ω' ↦ (X₁ m i ω', Y₁s m i ω', Yhat₁s m i ω')) (P m) =
      Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = true}))
  (hlaw₀ : ∀ m (j : Fin (n₀ m)),
    Measure.map (fun ω' ↦ (X₀ m j ω', Yhat₀s m j ω')) (P m) =
      Measure.map (fun ω ↦ (X ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = false}))
  (hindep : ∀ᶠ m in l,
    iIndepFun (calibrationGroup (hr m) (X₁ m) (Y₁s m) (Yhat₁s m) (X₀ m) (Yhat₀s m)) (P m))
  {Λ : Finset ℝ} {prior : ℝ → ℝ}
  (hprior_nn : ∀ lam ∈ Λ, 0 ≤ prior lam) (h0_mem : (0 : ℝ) ∈ Λ) (hprior0_pos : 0 < prior 0)
  (hprior_sum : ∑ lam ∈ Λ, prior lam = 1)

include hr hn₁ hle hδ₀ hδ₁ hδ_lim hlog_lim hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁ he hqLo hqHi
  he_eq heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ hindep hprior_nn h0_mem
  hprior0_pos hprior_sum

private lemma tendsto_prob_spcciPPWidening_le_single_zero_of_slack {αLevel ε : ℝ} (hα₀ : 0 < αLevel)
    (hε_nn : 0 ≤ ε)
    (hlt : expectedMiscoverageLoss μ X Y₁ qLo qHi
      (spcciOracleThreshold μ X Y₁ qLo qHi αLevel + ε) < αLevel) :
    Tendsto (fun m ↦ (P m).real {ω' |
      spcciPPWidening (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
        (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ m i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ m j' ω'))
        Λ prior (hoeffdingRangeConst eMin eMax) (δ m) αLevel ≤
      spcciSingleWidening (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
        (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ m i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ m j' ω'))
        (hoeffdingRangeConst eMin eMax) (δ m) αLevel 0 + ε}) l (𝓝 1) := by
  let C := hoeffdingRangeConst eMin eMax
  have hC_pos : 0 < C := hoeffdingRangeConst_pos heMin heMax
  let p₁ := μ.real {ω | A ω = true}
  let p₀ := μ.real {ω | A ω = false}
  let ηStar := spcciOracleThreshold μ X Y₁ qLo qHi αLevel
  let ηTarget := ηStar + ε
  have hηTarget_nn : 0 ≤ ηTarget :=
    add_nonneg (spcciOracleThreshold_nonneg hX hY₁ hqLo hqHi hα₀) hε_nn
  let γ : ℝ := αLevel - expectedMiscoverageLoss μ X Y₁ qLo qHi ηTarget
  have hγ_pos : 0 < γ := sub_pos.mpr hlt
  have hinv_atTop : Tendsto (fun m ↦ (δ m)⁻¹) l atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_lim hδ₀)
  have hlog_atTop : Tendsto (fun m ↦ Real.log (1 / δ m)) l atTop :=
    (Real.tendsto_log_atTop.comp hinv_atTop).congr fun m ↦ by simp [one_div]
  have hn₁_atTop : Tendsto (fun m ↦ (n₁ m : ℝ)) l atTop := by
    rw [tendsto_atTop]; intro b
    filter_upwards [hlog_atTop.eventually_ge_atTop (max b 1),
      hlog_lim.eventually (gt_mem_nhds one_pos), hn₁] with m hm1 hm2 hm3
    exact (le_max_left b 1).trans (hm1.trans ((div_le_one (Nat.cast_pos.mpr hm3)).mp hm2.le))
  have hrad_lim : Tendsto (fun m ↦ hoeffdingRadius C (n₁ m) (δ m)) l (𝓝 0) := by
    have hrew : (fun m ↦ hoeffdingRadius C (n₁ m) (δ m)) =
        fun m ↦ C * Real.sqrt ((1 / 2 : ℝ) * (Real.log (1 / δ m) / (n₁ m : ℝ))) := by
      ext m; rw [hoeffdingRadius_def]; congr 2; ring
    have harg : Tendsto (fun m ↦ (1 / 2 : ℝ) * (Real.log (1 / δ m) / (n₁ m : ℝ))) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hlog_lim
    rw [hrew]
    simpa using (tendsto_const_nhds (x := C)).mul ((Real.continuous_sqrt.tendsto 0).comp harg)
  have hpen_lim : Tendsto (fun m ↦ C * Real.log (1 / prior 0) /
      Real.sqrt (8 * (n₁ m : ℝ) * Real.log (1 / δ m))) l (𝓝 0) := by
    have hprod_atTop : Tendsto (fun m ↦ 8 * (n₁ m : ℝ) * Real.log (1 / δ m)) l atTop :=
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8) hn₁_atTop).atTop_mul_atTop₀
        hlog_atTop
    have hsqrt_atTop : Tendsto (fun m ↦ Real.sqrt (8 * (n₁ m : ℝ) * Real.log (1 / δ m))) l atTop :=
      tendsto_atTop.mpr fun b ↦ (hprod_atTop.eventually_ge_atTop ((max b 0) ^ 2)).mono fun _ hm ↦
        (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hm)
    simpa using tendsto_const_nhds.div_atTop hsqrt_atTop
  have hsum_lim : Tendsto (fun m ↦ hoeffdingRadius C (n₁ m) (δ m) +
      C * Real.log (1 / prior 0) / Real.sqrt (8 * (n₁ m : ℝ) * Real.log (1 / δ m))) l (𝓝 0) := by
    simpa only [add_zero] using hrad_lim.add hpen_lim
  have htail_lim : Tendsto (fun m ↦ Real.exp (-((n₁ m : ℝ) * γ ^ 2 / (2 * C ^ 2)))) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((hn₁_atTop.atTop_mul_const (by positivity : 0 < γ ^ 2 / (2 * C ^ 2))).congr
        fun m ↦ by ring))
  have hgood_lb : ∀ᶠ m in l, 1 - Real.exp (-((n₁ m : ℝ) * γ ^ 2 / (2 * C ^ 2))) - δ m ≤
      (P m).real {ω' |
        spcciPPWidening (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
          (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
          (fun i' ↦ treatedWeight p₁ e (X₁ m i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ m j' ω'))
          Λ prior C (δ m) αLevel ≤
        spcciSingleWidening (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
          (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
          (fun i' ↦ treatedWeight p₁ e (X₁ m i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ m j' ω'))
          C (δ m) αLevel 0 + ε} := by
    filter_upwards [hn₁, hle, hδ₀, hδ₁, hindep, hrad_lim.eventually (gt_mem_nhds hα₀),
      hsum_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < γ / 2))]
      with m hm_n₁ hm_le hm_δ₀ hm_δ₁ hm_ind hm_rad hm_slack
    let Wpp : Ω' m → ℝ := fun ω' ↦ spcciPPWidening (hr m) (fun i' ↦ X₁ m i' ω')
      (fun i' ↦ Y₁s m i' ω') (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω')
      (fun j' ↦ Yhat₀s m j' ω') qLo qHi (fun i' ↦ treatedWeight p₁ e (X₁ m i' ω'))
      (fun j' ↦ controlWeight p₀ e (X₀ m j' ω')) Λ prior C (δ m) αLevel
    let W₀ : Ω' m → ℝ := fun ω' ↦ spcciSingleWidening (hr m) (fun i' ↦ X₁ m i' ω')
      (fun i' ↦ Y₁s m i' ω') (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω')
      (fun j' ↦ Yhat₀s m j' ω') qLo qHi (fun i' ↦ treatedWeight p₁ e (X₁ m i' ω'))
      (fun j' ↦ controlWeight p₀ e (X₀ m j' ω')) C (δ m) αLevel 0
    have hWpp_meas : Measurable Wpp := measurable_spcciPPWidening (hr m) hm_n₁ (hX₁ m) (hY₁s m)
      (hYhat₁s m) (hX₀ m) (hYhat₀s m) hqLo hqHi he p₁ p₀ hC_pos hm_δ₀ hm_δ₁ hm_rad.le
      hprior_sum
    have hW₀_meas : Measurable W₀ := measurable_spcciSingleWidening (hr m) hm_n₁ (hX₁ m) (hY₁s m)
      (hYhat₁s m) (hX₀ m) (hYhat₀s m) hqLo hqHi he p₁ p₀ hC_pos hm_δ₀ hm_δ₁ hm_rad.le 0
    have hBad₁ := measureReal_not_forall_eMin_le_eq_zero hX hY₁ hYhat₁ he he_eq hoverlap
      (hX₁ m) (hY₁s m) (hYhat₁s m) (hlaw₁ m)
    have hBad₂ := measureReal_weightedDebiasedLossEst_zero_gt_le hm_n₁ hm_le (hr m) hX hA hY₁
      hYhat₁ hCI_Y₁ hCI_Yhat₁ he hqLo hqHi he_eq heMin heMax hoverlap (hX₁ m) (hY₁s m) (hYhat₁s m)
      (hX₀ m) (hYhat₀s m) (hlaw₁ m) (hlaw₀ m) hm_ind hγ_pos ηTarget
    have hBad₃ := measureReal_spcciSingleWidening_zero_lt_oracle_le hm_n₁ hm_le (hr m) hX hA hY₁
      hYhat₁ hCI_Y₁ hCI_Yhat₁ he hqLo hqHi he_eq heMin heMax hoverlap (hX₁ m) (hY₁s m) (hYhat₁s m)
      (hX₀ m) (hYhat₀s m) (hlaw₁ m) (hlaw₀ m) hm_ind hm_δ₀ hm_δ₁ hm_rad.le
    have hsub : {ω' | Wpp ω' ≤ W₀ ω' + ε}ᶜ ⊆
        {ω' | ¬ ∀ i' : Fin (n₁ m), eMin ≤ e (X₁ m i' ω')} ∪
        ({ω' | expectedMiscoverageLoss μ X Y₁ qLo qHi ηTarget + γ / 2 <
          weightedDebiasedLossEst (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
            (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
            (fun i' ↦ treatedWeight p₁ e (X₁ m i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ m j' ω'))
            0 ηTarget} ∪
          {ω' | W₀ ω' < ηStar}) := fun ω' hnot ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_union] at hnot ⊢
      by_contra hnone; push Not at hnone; rcases hnone with ⟨h1, h2, h3⟩
      have hw₁_nn : ∀ i', 0 ≤ treatedWeight p₁ e (X₁ m i' ω') := fun i' ↦
        div_nonneg measureReal_nonneg (heMin.trans_le (h1 i')).le
      have hle_α : weightedDebiasedLossEst (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
          (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
          (fun i' ↦ treatedWeight p₁ e (X₁ m i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ m j' ω'))
          0 ηTarget + hoeffdingRadius C (n₁ m) (δ m) +
          C * Real.log (1 / prior 0) / Real.sqrt (8 * (n₁ m : ℝ) * Real.log (1 / δ m)) ≤
          αLevel := by dsimp [γ] at h2 hm_slack; linarith
      have hWpp_le := spcciPPWidening_le_of_zero_threshold (hr m) (fun i' ↦ X₁ m i' ω')
        (fun i' ↦ Y₁s m i' ω') (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω')
        (fun j' ↦ Yhat₀s m j' ω') qLo qHi (fun i' ↦ treatedWeight p₁ e (X₁ m i' ω'))
        (fun j' ↦ controlWeight p₀ e (X₀ m j' ω')) hm_n₁ hw₁_nn hprior_nn h0_mem hprior0_pos
        hC_pos hm_δ₀ hm_δ₁ hηTarget_nn hle_α
      linarith
    have hcomp := measureReal_compl
      (measurableSet_le hWpp_meas (hW₀_meas.add (measurable_const (a := ε)))) (μ := P m)
    simp only [Pi.add_apply] at hcomp
    have hunion := (measureReal_mono hsub (measure_ne_top (P m) _)).trans
      ((measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _))
    rw [probReal_univ] at hcomp; linarith
  have h1lim : Tendsto (fun m ↦ 1 - Real.exp (-((n₁ m : ℝ) * γ ^ 2 / (2 * C ^ 2))) - δ m) l
      (𝓝 1) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub htail_lim).sub hδ_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1lim tendsto_const_nhds hgood_lb
    (Eventually.of_forall fun m ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top (P m) _)).trans_eq probReal_univ)

/-- **Theorem E.1 (Asymptotic width non-inferiority of SP-CCI++ with slack $\varepsilon > 0$)**:
for every $\varepsilon > 0$, as $\delta \to 0$ and $n_1 \to \infty$ with $\log(1/\delta)/n_1 \to 0$,
$\Pr(\hat{\eta}^{++} \le \hat{\eta}(0) + \varepsilon) \to 1$. -/
theorem tendsto_prob_spcciPPWidening_le_single_zero_add {αLevel ε : ℝ}
    (hα₀ : 0 < αLevel) (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real {ω' |
      spcciPPWidening (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
        (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ m i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ m j' ω'))
        Λ prior (hoeffdingRangeConst eMin eMax) (δ m) αLevel ≤
      spcciSingleWidening (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
        (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ m i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ m j' ω'))
        (hoeffdingRangeConst eMin eMax) (δ m) αLevel 0 + ε}) l (𝓝 1) :=
  tendsto_prob_spcciPPWidening_le_single_zero_of_slack hr hn₁ hle hδ₀ hδ₁ hδ_lim hlog_lim
    hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁ he hqLo hqHi he_eq heMin heMax hoverlap P X₁ Y₁s Yhat₁s
    X₀ Yhat₀s hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ hindep hprior_nn h0_mem hprior0_pos
    hprior_sum hα₀ hε.le (expectedMiscoverageLoss_lt_of_oracle_lt hX hY₁ hqLo hqHi hα₀
      (lt_add_of_pos_right _ hε))

/-- **Theorem E.1 (Exact $\varepsilon = 0$ width non-inferiority under threshold jump)**: when
$L_{\eta_1^\star} < \alpha$ at $\eta_1^\star = \inf\{\eta \ge 0 : L_\eta < \alpha\}$,
$\Pr(\hat{\eta}^{++} \le \hat{\eta}(0)) \to 1$ as $\delta \to 0$ and $n_1 \to \infty$ with
$\log(1/\delta)/n_1 \to 0$. -/
theorem tendsto_prob_spcciPPWidening_le_single_zero_of_jump {αLevel : ℝ} (hα₀ : 0 < αLevel)
    (hjump : expectedMiscoverageLoss μ X Y₁ qLo qHi
      (spcciOracleThreshold μ X Y₁ qLo qHi αLevel) < αLevel) :
    Tendsto (fun m ↦ (P m).real {ω' |
      spcciPPWidening (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
        (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ m i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ m j' ω'))
        Λ prior (hoeffdingRangeConst eMin eMax) (δ m) αLevel ≤
      spcciSingleWidening (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
        (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ m i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ m j' ω'))
        (hoeffdingRangeConst eMin eMax) (δ m) αLevel 0}) l (𝓝 1) := by
  simpa only [add_zero] using tendsto_prob_spcciPPWidening_le_single_zero_of_slack hr hn₁ hle
    hδ₀ hδ₁ hδ_lim hlog_lim hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁ he hqLo hqHi he_eq heMin heMax
    hoverlap P X₁ Y₁s Yhat₁s X₀ Yhat₀s hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ hindep
    hprior_nn h0_mem hprior0_pos hprior_sum hα₀ le_rfl (by simpa only [add_zero] using hjump)

end Asymptotics

end

end Papers.arxiv_2509_04112
