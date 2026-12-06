module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Lager, Gilles Mordant, Amit Moscovich,
   "Quantifying the noise sensitivity of the Wasserstein metric for images", arXiv:2510.01015
   (v3), https://arxiv.org/abs/2510.01015. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.ZeroSumGaussian
public import Papers.arxiv_2510_01015.Defs
public import Papers.arxiv_2510_01015.TorusGrid
public import Papers.arxiv_2510_01015.DyadicPartition

import TauCeti.MeasureTheory.OptimalTransport.Duality.Compact

/-!
# Zero-Sum Gaussian Noise Model and Multiscale Wasserstein Bounds

Formalizes Section 3.2's zero-sum correlated Gaussian pixel-noise model on the cyclic $n \times n$
2-torus grid `Papers.arxiv_2510_01015.TorusGrid n`, together with Wasserstein and signed
Wasserstein measurability, integrability, and multiscale dyadic expectation bounds for Lager,
Mordant, and Moscovich (`arXiv:2510.01015v3`, `ICML_camera_ready_for_arxiv.tex`).

## Main declarations

- **Zero-sum grid Gaussian noise model**:
  `Papers.arxiv_2510_01015.card_torusGrid_gt_one`,
  `Papers.arxiv_2510_01015.zeroSumCovMatrix_torusGrid_apply`,
  `Papers.arxiv_2510_01015.prop_noise_model_properties_marginal`,
  `Papers.arxiv_2510_01015.prop_noise_model_properties_sum_zero`, and
  `Papers.arxiv_2510_01015.prop_noise_model_properties`.
- **Grid measure additivity, measurability, and integrability**:
  `Papers.arxiv_2510_01015.gridMeasure_add_posParts`,
  `Papers.arxiv_2510_01015.measurable_wassersteinDist_gridMeasure`,
  `Papers.arxiv_2510_01015.measurable_wassersteinDist_noise`,
  `Papers.arxiv_2510_01015.measurable_signedWassersteinDist_noise`,
  `Papers.arxiv_2510_01015.integrable_sum_abs_hasLaw`, and
  `Papers.arxiv_2510_01015.integrable_wassersteinDist_noise_rpow`.
- **Multiscale noise Wasserstein bounds**:
  `Papers.arxiv_2510_01015.wassersteinDist_rpow_noise_le_multiscale` and
  `Papers.arxiv_2510_01015.integral_wassersteinDist_rpow_noise_le_multiscale`.

## Source correspondence

- `ICML_camera_ready_for_arxiv.tex` (`arXiv:2510.01015v3`):
  - Section 3.2 (Assumption 3.2, `ICML_camera_ready_for_arxiv.tex:299-309`; Proposition 3.3,
    `ICML_camera_ready_for_arxiv.tex:312-319`): `card_torusGrid_gt_one`,
    `zeroSumCovMatrix_torusGrid_apply`, `prop_noise_model_properties_marginal`,
    `prop_noise_model_properties_sum_zero`, and `prop_noise_model_properties`.
  - Section 3.3 and Appendix A (`ICML_camera_ready_for_arxiv.tex:591-1386`):
    `measurable_wassersteinDist_gridMeasure`, `measurable_wassersteinDist_noise`,
    `measurable_signedWassersteinDist_noise`, `integrable_sum_abs_hasLaw`,
    `integrable_wassersteinDist_noise_rpow`, `wassersteinDist_rpow_noise_le_multiscale`, and
    `integral_wassersteinDist_rpow_noise_le_multiscale`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_01015

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Zero-sum Gaussian noise on `TorusGrid` -/

section NoiseModel

/-- For `2 ≤ n`, the cyclic `n × n` pixel grid `Papers.arxiv_2510_01015.TorusGrid n` has strictly
more than one pixel. -/
theorem card_torusGrid_gt_one {n : ℕ} (hn : 2 ≤ n) : 1 < Fintype.card (TorusGrid n) := by
  rw [fintype_card_torusGrid]
  nlinarith

/-- Entrywise formula for the zero-sum Gaussian covariance matrix on
`Papers.arxiv_2510_01015.TorusGrid n`. -/
theorem zeroSumCovMatrix_torusGrid_apply (n : ℕ) (σ : ℝ) (x y : TorusGrid n) :
    ProbabilityTheory.zeroSumCovMatrix (TorusGrid n) σ x y =
      if x = y then σ ^ 2 else -(σ ^ 2) / ((n : ℝ) ^ 2 - 1) := by
  rw [ProbabilityTheory.zeroSumCovMatrix_apply, fintype_card_torusGrid, Nat.cast_pow]

/-- Every pixel coordinate of a random image with law
`ProbabilityTheory.zeroSumGaussian (Papers.arxiv_2510_01015.TorusGrid n) σ` has marginal law
`ProbabilityTheory.gaussianReal 0 (σ ^ 2).toNNReal`. -/
theorem prop_noise_model_properties_marginal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ε : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ}
    (hε : ProbabilityTheory.HasLaw ε (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P)
    (x : TorusGrid n) :
    ProbabilityTheory.HasLaw (fun ω ↦ ε ω x)
      (ProbabilityTheory.gaussianReal 0 (σ ^ 2).toNNReal) P :=
  hε.eval_zeroSumGaussian x

/-- For `2 ≤ n`, the pixel coordinates of a random image with law
`ProbabilityTheory.zeroSumGaussian (Papers.arxiv_2510_01015.TorusGrid n) σ` sum to `0` almost
surely. -/
theorem prop_noise_model_properties_sum_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) {ε : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ}
    (hε : ProbabilityTheory.HasLaw ε (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P) :
    ∀ᵐ ω ∂P, ∑ x : TorusGrid n, ε ω x = 0 :=
  hε.ae_sum_eq_zero (card_torusGrid_gt_one hn)

/-- Combined noise-model properties for
`ProbabilityTheory.zeroSumGaussian (Papers.arxiv_2510_01015.TorusGrid n) σ` (`2 ≤ n`): centered
`σ ^ 2`-variance Gaussian marginals at every pixel and almost-sure zero total mass. -/
theorem prop_noise_model_properties {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) {ε : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ}
    (hε : ProbabilityTheory.HasLaw ε (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P) :
    (∀ x : TorusGrid n, ProbabilityTheory.HasLaw (fun ω ↦ ε ω x)
      (ProbabilityTheory.gaussianReal 0 (σ ^ 2).toNNReal) P) ∧
      (∀ᵐ ω ∂P, ∑ x : TorusGrid n, ε ω x = 0) :=
  ⟨prop_noise_model_properties_marginal hε, prop_noise_model_properties_sum_zero hn hε⟩

end NoiseModel

/-! ### 2. Measurability, integrability, and multiscale noise bounds -/

section Helpers

private lemma gridMeasure_zero {n : ℕ} : gridMeasure (0 : TorusGrid n → ℝ) = 0 := by
  ext s _
  simp

private lemma splitPosPartMeasure_zero_right {n : ℕ} (v : TorusGrid n → ℝ) :
    splitPosPartMeasure v 0 = gridMeasure v := by
  rw [splitPosPartMeasure_def, neg_zero, gridMeasure_zero, add_zero]

private lemma splitNegPartMeasure_zero_right {n : ℕ} (v : TorusGrid n → ℝ) :
    splitNegPartMeasure v 0 = gridMeasure (-v) := by
  rw [splitNegPartMeasure_def, gridMeasure_zero, zero_add]

private lemma gridMeasure_univ_eq_gridMeasure_neg_iff {n : ℕ} (v : TorusGrid n → ℝ) :
    gridMeasure v Set.univ = gridMeasure (-v) Set.univ ↔ ∑ x : TorusGrid n, v x = 0 := by
  rw [← splitPosPartMeasure_zero_right, ← splitNegPartMeasure_zero_right,
    splitPosPartMeasure_univ_eq_splitNegPartMeasure_univ_iff]
  simp

private lemma gridMeasure_toReal_sub_neg_cell {n k : ℕ} (v : TorusGrid n → ℝ)
    (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    (gridMeasure v (torusDyadicCell n k p)).toReal -
        (gridMeasure (-v) (torusDyadicCell n k p)).toReal =
      ∑ x ∈ torusDyadicCellFinset n k p, v x := by
  classical
  rw [← splitPosPartMeasure_zero_right, ← splitNegPartMeasure_zero_right,
    splitPosPartMeasure_toReal_sub_splitNegPartMeasure_toReal, sub_zero,
    ← coe_torusDyadicCellFinset]
  simp only [Set.indicator_apply, Finset.mem_coe, Finset.sum_ite_mem, Finset.univ_inter]

/-- Additivity of `Papers.arxiv_2510_01015.gridMeasure` across sums of nonnegative parts
`max (f x) 0 + max (g x) 0`. -/
theorem gridMeasure_add_posParts {n : ℕ} (f g : TorusGrid n → ℝ) :
    gridMeasure (fun x ↦ max (f x) 0 + max (g x) 0) = gridMeasure f + gridMeasure g := by
  ext s _
  rw [add_apply, gridMeasure_apply, gridMeasure_apply, gridMeasure_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx]
    rw [ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    rcases le_total (f x) 0 with hf | hf <;> rcases le_total (g x) 0 with hg | hg <;>
      simp [ENNReal.ofReal_of_nonpos, hf, hg]
  · simp [hx]

private lemma integral_gridMeasure_eq_sum {n : ℕ} {a : TorusGrid n → ℝ}
    (ha : ∀ x, 0 ≤ a x) (φ : TorusGrid n → ℝ) :
    ∫ x, φ x ∂gridMeasure a = ∑ x : TorusGrid n, a x * φ x := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [measureReal_def, gridMeasure_apply, smul_eq_mul]
  have hind : ∑ y : TorusGrid n, ({x} : Set (TorusGrid n)).indicator
      (fun z ↦ ENNReal.ofReal (a z)) y = ENNReal.ofReal (a x) := by
    classical
    simp [Set.indicator_apply]
  rw [hind, ENNReal.toReal_ofReal (ha x)]

/-- Measurability of the `q`-Wasserstein distance (`0 < q`) between parameterized grid measures on
`Papers.arxiv_2510_01015.TorusGrid n` whose nonnegative pixel weights depend continuously on a
topological parameter space `E`. -/
theorem measurable_wassersteinDist_gridMeasure {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {n : ℕ} {q : ℝ} (hq : 0 < q)
    {a b : E → TorusGrid n → ℝ}
    (ha_cont : ∀ x, Continuous (fun v ↦ a v x))
    (hb_cont : ∀ y, Continuous (fun v ↦ b v y))
    (ha_nonneg : ∀ v x, 0 ≤ a v x)
    (hb_nonneg : ∀ v y, 0 ≤ b v y) :
    Measurable fun v : E ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal q)
        (gridMeasure (a v)) (gridMeasure (b v))).toReal := by
  let H : Set E := {v | ∑ x, a v x = ∑ y, b v y}
  have hH_closed : IsClosed H := isClosed_eq (by fun_prop) (by fun_prop)
  have hH_meas : MeasurableSet H := hH_closed.measurableSet
  let c : TorusGrid n × TorusGrid n → ℝ := fun z ↦ dist z.1 z.2 ^ q
  have hc_cont : Continuous c := continuous_dist.rpow_const fun _ ↦ Or.inr hq.le
  have hc_nonneg : ∀ z, 0 ≤ c z := fun z ↦ Real.rpow_nonneg dist_nonneg q
  let G : E → ℝ≥0∞ := fun v ↦
    ⨆ (φ : TorusGrid n → ℝ) (ψ : TorusGrid n → ℝ) (_ : ∀ x y, φ x + ψ y ≤ c (x, y)),
      ENNReal.ofReal (∑ x, a v x * φ x + ∑ y, b v y * ψ y)
  have hG_lsc : LowerSemicontinuous G := by
    refine lowerSemicontinuous_iSup fun φ ↦ lowerSemicontinuous_iSup fun ψ ↦
      lowerSemicontinuous_iSup fun _ ↦ Continuous.lowerSemicontinuous ?_
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  have h_eq : (fun v : E ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal q)
        (gridMeasure (a v)) (gridMeasure (b v))).toReal) =
      H.indicator (fun v ↦ (G v).toReal ^ (1 / q)) := by
    funext v
    by_cases hv : v ∈ H
    · rw [Set.indicator_of_mem hv]
      have hsum : ∑ x : TorusGrid n, a v x = ∑ y : TorusGrid n, b v y := hv
      set m : ℝ := ∑ x : TorusGrid n, a v x
      have hm_nonneg : 0 ≤ m := Finset.sum_nonneg fun x _ ↦ ha_nonneg v x
      have hW_rpow : TauCeti.wassersteinEDist (ENNReal.ofReal q)
          (gridMeasure (a v)) (gridMeasure (b v)) ^ q = G v := by
        rcases eq_or_lt_of_le hm_nonneg with hm0 | hm_pos
        · have ha0 : ∀ x, a v x = 0 := fun x ↦
            (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ ha_nonneg v z).1 hm0.symm x
              (Finset.mem_univ x)
          have hb0 : ∀ y, b v y = 0 := fun y ↦
            (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hb_nonneg v z).1
              (hsum.symm.trans hm0.symm) y (Finset.mem_univ y)
          have hma : gridMeasure (a v) = 0 := by ext s _; simp [gridMeasure_apply, ha0]
          have hmb : gridMeasure (b v) = 0 := by ext s _; simp [gridMeasure_apply, hb0]
          have hG0 : G v = 0 := by
            refine le_antisymm (iSup₂_le fun φ ψ ↦ iSup_le fun _ ↦ ?_) (bot_le)
            simp [ha0, hb0]
          rw [hma, hmb, TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist,
            ENNReal.zero_rpow_of_pos hq, hG0]
        · have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
          have hm_enn0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm_pos).ne'
          have hm_enn_top : ENNReal.ofReal m ≠ ∞ := ENNReal.ofReal_ne_top
          let α : Measure (TorusGrid n) := (ENNReal.ofReal m)⁻¹ • gridMeasure (a v)
          let β : Measure (TorusGrid n) := (ENNReal.ofReal m)⁻¹ • gridMeasure (b v)
          have hα_univ : α Set.univ = 1 := by
            simp only [α, smul_apply, smul_eq_mul, gridMeasure_univ_of_nonneg (ha_nonneg v)]
            exact ENNReal.inv_mul_cancel hm_enn0 hm_enn_top
          have hβ_univ : β Set.univ = 1 := by
            simp only [β, smul_apply, smul_eq_mul, gridMeasure_univ_of_nonneg (hb_nonneg v),
              ← hsum]
            exact ENNReal.inv_mul_cancel hm_enn0 hm_enn_top
          have hα_prob : IsProbabilityMeasure α := ⟨hα_univ⟩
          have hβ_prob : IsProbabilityMeasure β := ⟨hβ_univ⟩
          have hα_eq : ENNReal.ofReal m • α = gridMeasure (a v) := by
            simp [α, smul_smul, ENNReal.mul_inv_cancel hm_enn0 hm_enn_top]
          have hβ_eq : ENNReal.ofReal m • β = gridMeasure (b v) := by
            simp [β, smul_smul, ENNReal.mul_inv_cancel hm_enn0 hm_enn_top]
          have hcost_eq : (fun z : TorusGrid n × TorusGrid n ↦ edist z.1 z.2 ^ q) =
              fun z ↦ ENNReal.ofReal (c z) := by
            funext z
            rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq.le]
          have hW_smul : TauCeti.wassersteinEDist (ENNReal.ofReal q)
              (gridMeasure (a v)) (gridMeasure (b v)) ^ q =
              ENNReal.ofReal m * TauCeti.wassersteinEDist (ENNReal.ofReal q) α β ^ q := by
            conv_lhs => rw [← hα_eq, ← hβ_eq]
            rw [TauCeti.wassersteinEDist_smul hm_enn0 hm_enn_top,
              ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul,
              ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hq.le,
              one_div_mul_cancel hq.ne', ENNReal.rpow_one]
          have hW_tc := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hq0
            ENNReal.ofReal_ne_top α β
          rw [ENNReal.toReal_ofReal hq.le] at hW_tc
          rw [hW_smul, hW_tc, hcost_eq,
            TauCeti.transportCost_eq_ofReal_sSup hc_cont hc_nonneg]
          let S : Set ℝ := {r | ∃ φ ψ, Continuous φ ∧ Continuous ψ ∧
            (∀ x y, φ x + ψ y ≤ c (x, y)) ∧ TauCeti.kantorovichDualValue α β φ ψ = r}
          have hS_ne : S.Nonempty := ⟨0, fun _ ↦ 0, fun _ ↦ 0, continuous_const, continuous_const,
            fun x y ↦ by simpa using hc_nonneg (x, y), by simp⟩
          have hS_bdd : BddAbove S := by
            have hne := TauCeti.transportCost_ne_top_of_continuous
              (μ := α) (ν := β) ⟨_, TauCeti.isCoupling_prod α β⟩ hc_cont
            refine ⟨(TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) α β).toReal, ?_⟩
            rintro r ⟨φ, ψ, hφc, hψc, hfeas, rfl⟩
            exact ((TauCeti.dualFeasible_ofReal_iff hc_nonneg φ ψ).2 hfeas
              ).kantorovichDualValue_le_toReal_transportCost hne
              (hφc.integrable_of_hasCompactSupport (.of_compactSpace _))
              (hψc.integrable_of_hasCompactSupport (.of_compactSpace _))
          have hdual_mul (φ ψ : TorusGrid n → ℝ) :
              m * TauCeti.kantorovichDualValue α β φ ψ =
                ∑ x : TorusGrid n, a v x * φ x + ∑ y : TorusGrid n, b v y * ψ y := by
            rw [TauCeti.kantorovichDualValue_def, mul_add, ← smul_eq_mul (a := m),
              ← smul_eq_mul (a := m)]
            have hm_real : m = (ENNReal.ofReal m).toReal := (ENNReal.toReal_ofReal hm_pos.le).symm
            rw [hm_real, ← integral_smul_measure _ (ENNReal.ofReal m), hα_eq,
              ← integral_smul_measure _ (ENNReal.ofReal m), hβ_eq,
              integral_gridMeasure_eq_sum (ha_nonneg v),
              integral_gridMeasure_eq_sum (hb_nonneg v)]
          refine le_antisymm ?_ ?_
          · change ENNReal.ofReal m * ENNReal.ofReal (sSup S) ≤ G v
            rw [← ENNReal.ofReal_mul hm_pos.le]
            refine le_of_not_gt fun hgt ↦ ?_
            obtain ⟨r₀, hr₀_nonneg, hr₀G, hr₀lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hgt
            have hS_nn : 0 ≤ sSup S := le_csSup hS_bdd ⟨fun _ ↦ 0, fun _ ↦ 0,
              continuous_const, continuous_const,
              fun x y ↦ by simpa using hc_nonneg (x, y), by simp⟩
            have hr₀_real : r₀ < m * sSup S := by
              have hlt :=
                (ENNReal.ofReal_lt_iff_lt_toReal hr₀_nonneg ENNReal.ofReal_ne_top).1 hr₀lt
              rwa [ENNReal.toReal_ofReal (mul_nonneg hm_pos.le hS_nn)] at hlt
            obtain ⟨r, hrS, hrr⟩ := exists_lt_of_lt_csSup hS_ne ((div_lt_iff₀' hm_pos).2 hr₀_real)
            rcases hrS with ⟨φ, ψ, _, _, hfeas, rfl⟩
            have hr_mul : r₀ < ∑ x, a v x * φ x + ∑ y, b v y * ψ y := by
              rw [← hdual_mul]
              exact (div_lt_iff₀' hm_pos).1 hrr
            have hleG : ENNReal.ofReal r₀ ≤ G v :=
              (ENNReal.ofReal_le_ofReal hr_mul.le).trans (le_iSup₂_of_le φ ψ (le_iSup_of_le hfeas
                le_rfl))
            exact absurd (hr₀G.trans_le hleG) (lt_irrefl _)
          · refine iSup₂_le fun φ ψ ↦ iSup_le fun hfeas ↦ ?_
            have hmem : TauCeti.kantorovichDualValue α β φ ψ ∈ S :=
              ⟨φ, ψ, continuous_of_discreteTopology, continuous_of_discreteTopology, hfeas, rfl⟩
            rw [← ENNReal.ofReal_mul hm_pos.le]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← hdual_mul]
            exact mul_le_mul_of_nonneg_left (le_csSup hS_bdd hmem) hm_pos.le
      calc (TauCeti.wassersteinEDist (ENNReal.ofReal q)
              (gridMeasure (a v)) (gridMeasure (b v))).toReal
          = ((TauCeti.wassersteinEDist (ENNReal.ofReal q)
              (gridMeasure (a v)) (gridMeasure (b v))).toReal ^ q) ^ (1 / q) := by
              rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hq.ne', Real.rpow_one]
        _ = (G v).toReal ^ (1 / q) := by rw [ENNReal.toReal_rpow, hW_rpow]
    · rw [Set.indicator_of_notMem hv]
      have hne_univ : gridMeasure (a v) Set.univ ≠ gridMeasure (b v) Set.univ := by
        rw [gridMeasure_univ_of_nonneg (ha_nonneg v), gridMeasure_univ_of_nonneg (hb_nonneg v),
          ne_eq, ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun x _ ↦ ha_nonneg v x)
            (Finset.sum_nonneg fun y _ ↦ hb_nonneg v y)]
        exact hv
      have hno : ¬ ∃ π, TauCeti.IsCoupling π (gridMeasure (a v)) (gridMeasure (b v)) := by
        rwa [TauCeti.exists_isCoupling_iff]
      rw [TauCeti.wassersteinEDist_eq_top_of_not_exists_isCoupling hno, ENNReal.toReal_top]
  rw [h_eq]
  exact (hG_lsc.measurable.ennreal_toReal.pow_const (1 / q)).indicator hH_meas

/-- Measurability of `v ↦ W_q(v_+, v_-)` (`0 < q`) on
`EuclideanSpace ℝ (Papers.arxiv_2510_01015.TorusGrid n)`. -/
theorem measurable_wassersteinDist_noise {n : ℕ} {q : ℝ} (hq : 0 < q) :
    Measurable fun v : EuclideanSpace ℝ (TorusGrid n) ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal q)
        (gridMeasure v.ofLp) (gridMeasure (-v.ofLp))).toReal := by
  have hcont (s : ℝ) (x : TorusGrid n) :
      Continuous (fun v : EuclideanSpace ℝ (TorusGrid n) ↦ max (s * v x) 0) :=
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) x)).max continuous_const
  have hm := measurable_wassersteinDist_gridMeasure (E := EuclideanSpace ℝ (TorusGrid n)) hq
    (a := fun v x ↦ max (v x) 0) (b := fun v y ↦ max (-v y) 0)
    (fun x ↦ by simpa using hcont 1 x) (fun y ↦ by simpa using hcont (-1) y)
    (fun _ _ ↦ le_max_right _ _) (fun _ _ ↦ le_max_right _ _)
  have heq : (fun v : EuclideanSpace ℝ (TorusGrid n) ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal q)
        (gridMeasure fun x ↦ max (v x) 0) (gridMeasure fun y ↦ max (-v y) 0)).toReal) =
      fun v : EuclideanSpace ℝ (TorusGrid n) ↦
        (TauCeti.wassersteinEDist (ENNReal.ofReal q)
          (gridMeasure v.ofLp) (gridMeasure (-v.ofLp))).toReal := by
    funext v
    have ha : gridMeasure (fun x ↦ max (v x) 0) = gridMeasure v.ofLp := by
      ext s _
      rw [gridMeasure_apply, gridMeasure_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ s
      · simp only [Set.indicator_of_mem hx]
        rcases le_total (v x) 0 with h | h <;> simp [ENNReal.ofReal_of_nonpos, h]
      · simp [hx]
    have hb : gridMeasure (fun y ↦ max (-v y) 0) = gridMeasure (-v.ofLp) := by
      ext s _
      rw [gridMeasure_apply, gridMeasure_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ s
      · simp only [Set.indicator_of_mem hx, Pi.neg_apply]
        rcases le_total (-v x) 0 with h | h <;> simp [ENNReal.ofReal_of_nonpos, h]
      · simp [hx]
    rw [ha, hb]
  rwa [heq] at hm

/-- Measurability of `v ↦ W_q^±(μ, μ + v)` (`0 < q`) on
`EuclideanSpace ℝ (Papers.arxiv_2510_01015.TorusGrid n)`. -/
theorem measurable_signedWassersteinDist_noise {n : ℕ} {q : ℝ} (hq : 0 < q)
    (μ : TorusGrid n → ℝ) :
    Measurable fun v : EuclideanSpace ℝ (TorusGrid n) ↦
      signedWassersteinDist (ENNReal.ofReal q)
        (discreteSignedMeasure μ) (discreteSignedMeasure (fun x ↦ μ x + v x)) := by
  have ha_cont (x : TorusGrid n) : Continuous (fun v : EuclideanSpace ℝ (TorusGrid n) ↦
      max (μ x) 0 + max (-(μ x + v x)) 0) :=
    continuous_const.add
      ((continuous_const.add (PiLp.continuous_apply 2 (fun _ ↦ ℝ) x)).neg.max continuous_const)
  have hb_cont (y : TorusGrid n) : Continuous (fun v : EuclideanSpace ℝ (TorusGrid n) ↦
      max (μ y + v y) 0 + max (-μ y) 0) :=
    ((continuous_const.add (PiLp.continuous_apply 2 (fun _ ↦ ℝ) y)).max continuous_const).add
      continuous_const
  have hm := measurable_wassersteinDist_gridMeasure (E := EuclideanSpace ℝ (TorusGrid n)) hq
    (a := fun v x ↦ max (μ x) 0 + max (-(μ x + v x)) 0)
    (b := fun v y ↦ max (μ y + v y) 0 + max (-μ y) 0)
    ha_cont hb_cont
    (fun _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _))
    (fun _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _))
  have heq : (fun v : EuclideanSpace ℝ (TorusGrid n) ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal q)
        (gridMeasure fun x ↦ max (μ x) 0 + max (-(μ x + v x)) 0)
        (gridMeasure fun y ↦ max (μ y + v y) 0 + max (-μ y) 0)).toReal) =
      fun v : EuclideanSpace ℝ (TorusGrid n) ↦
        signedWassersteinDist (ENNReal.ofReal q)
          (discreteSignedMeasure μ) (discreteSignedMeasure (fun x ↦ μ x + v x)) := by
    funext v
    rw [signedWassersteinDist_discreteSignedMeasure, splitPosPartMeasure_def,
      splitNegPartMeasure_def, gridMeasure_add_posParts, gridMeasure_add_posParts]
    rfl
  rwa [heq] at hm

private lemma integrable_eval_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ε : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ}
    (hε : ProbabilityTheory.HasLaw ε (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P)
    (x : TorusGrid n) :
    Integrable (fun ω ↦ ε ω x) P := by
  have _ : IsProbabilityMeasure P := hε.isProbabilityMeasure
  exact ((hε.eval_zeroSumGaussian x).memLp
    (ProbabilityTheory.memLp_id_gaussianReal' 1 (by simp))).integrable le_rfl

/-- Integrability of `∑ x, |ε ω x|` for a random image with zero-sum Gaussian law. -/
theorem integrable_sum_abs_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ε : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ}
    (hε : ProbabilityTheory.HasLaw ε (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P) :
    Integrable (fun ω ↦ ∑ x : TorusGrid n, |ε ω x|) P :=
  integrable_finsetSum Finset.univ fun x _ ↦ (integrable_eval_hasLaw hε x).abs

private lemma wassersteinDist_rpow_noise_le_trivial {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 0 < q)
    (v : EuclideanSpace ℝ (TorusGrid n)) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal q)
      (gridMeasure v.ofLp) (gridMeasure (-v.ofLp))).toReal ^ q ≤
      (√2 / 2) ^ q * ∑ x : TorusGrid n, |v x| := by
  by_cases hsum : ∑ x : TorusGrid n, v x = 0
  · have hmass : gridMeasure v.ofLp Set.univ = gridMeasure (-v.ofLp) Set.univ :=
      (gridMeasure_univ_eq_gridMeasure_neg_iff v.ofLp).2 hsum
    have hP0 := (isMultiscalePartition_torusDyadicCell hn).of_le (Nat.zero_le _)
    have hbound := MeasureTheory.wassersteinDist_rpow_le_of_isMultiscalePartition
      measurable_edist hq hmass hP0
    simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, mul_zero, add_zero,
      torusDyadicRadius_zero] at hbound
    have hmass_le : (gridMeasure v.ofLp Set.univ).toReal ≤ ∑ x : TorusGrid n, |v x| := by
      rw [gridMeasure_univ, ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rcases le_total (v x) 0 with hx | hx
      · simp [ENNReal.ofReal_of_nonpos hx, abs_nonneg]
      · rw [ENNReal.toReal_ofReal hx, abs_of_nonneg hx]
    exact hbound.trans (mul_le_mul_of_nonneg_left hmass_le (Real.rpow_nonneg (by positivity) q))
  · have hne : gridMeasure v.ofLp Set.univ ≠ gridMeasure (-v.ofLp) Set.univ := by
      rw [ne_eq, gridMeasure_univ_eq_gridMeasure_neg_iff]
      exact hsum
    have hno : ¬ ∃ π, TauCeti.IsCoupling π (gridMeasure v.ofLp) (gridMeasure (-v.ofLp)) := by
      rwa [TauCeti.exists_isCoupling_iff]
    rw [TauCeti.wassersteinEDist_eq_top_of_not_exists_isCoupling hno, ENNReal.toReal_top,
      Real.zero_rpow hq.ne']
    exact mul_nonneg (Real.rpow_nonneg (by positivity) q)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Integrability of `W_q(ε_+, ε_-) ^ q` (`0 < q`, `2 ≤ n`) under zero-sum Gaussian noise. -/
theorem integrable_wassersteinDist_noise_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 0 < q)
    {ε : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ}
    (hε : ProbabilityTheory.HasLaw ε (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P) :
    Integrable (fun ω ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal q)
      (gridMeasure (ε ω)) (gridMeasure (-ε ω))).toReal ^ q) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal q)
      (gridMeasure (ε ω)) (gridMeasure (-ε ω))).toReal ^ q) P :=
    (((measurable_wassersteinDist_noise hq).pow_const q).comp_aemeasurable
      hε.aemeasurable).aestronglyMeasurable
  refine ((integrable_sum_abs_hasLaw hε).const_mul ((√2 / 2) ^ q)).mono' hmeas
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  exact wassersteinDist_rpow_noise_le_trivial hn hq (ε ω)

/-- Multiscale dyadic partition upper bound on `W_q(v_+, v_-) ^ q` (`0 < q`, `2 ≤ n`) for any
zero-sum vector `v : EuclideanSpace ℝ (Papers.arxiv_2510_01015.TorusGrid n)`. -/
theorem wassersteinDist_rpow_noise_le_multiscale {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 0 < q)
    {v : EuclideanSpace ℝ (TorusGrid n)} (hv : ∑ x : TorusGrid n, v x = 0) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal q) (gridMeasure v) (gridMeasure (-v))).toReal ^ q ≤
      2⁻¹ * ∑ k ∈ Finset.Icc 1 (Nat.clog 2 n),
        torusDyadicRadius n (k - 1) ^ q *
          ∑ p : Fin (2 ^ k) × Fin (2 ^ k), |∑ x ∈ torusDyadicCellFinset n k p, v x| := by
  have hneg : (-v).ofLp = -v.ofLp := rfl
  have hmass : gridMeasure v Set.univ = gridMeasure (-v) Set.univ := by
    rw [hneg]
    exact (gridMeasure_univ_eq_gridMeasure_neg_iff v).2 hv
  have hbase := MeasureTheory.wassersteinDist_rpow_le_of_isMultiscalePartition
    measurable_edist hq hmass (isMultiscalePartition_torusDyadicCell hn)
  rw [torusDyadicRadius_clog_eq_zero hn, Real.zero_rpow hq.ne', zero_mul, zero_add] at hbase
  refine hbase.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [hneg]
    exact congrArg abs (gridMeasure_toReal_sub_neg_cell v p)

/-- Expected multiscale dyadic partition upper bound on `W_q(ε_+, ε_-) ^ q` (`0 < q`, `2 ≤ n`)
for a random image `ε` with zero-sum Gaussian law
`ProbabilityTheory.zeroSumGaussian (Papers.arxiv_2510_01015.TorusGrid n) σ` (`0 ≤ σ`). -/
theorem integral_wassersteinDist_rpow_noise_le_multiscale
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 0 < q)
    {ε : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (hε : ProbabilityTheory.HasLaw ε (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P) :
    ∫ ω, (TauCeti.wassersteinEDist (ENNReal.ofReal q)
        (gridMeasure (ε ω)) (gridMeasure (-ε ω))).toReal ^ q ∂P ≤
      2⁻¹ * ∑ k ∈ Finset.Icc 1 (Nat.clog 2 n),
        torusDyadicRadius n (k - 1) ^ q *
          (√(2 / Real.pi) * σ * (min ((2 ^ k : ℕ) : ℝ) (n : ℝ) * (n : ℝ))) := by
  have hint_cell (k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
      Integrable (fun ω ↦ |∑ x ∈ torusDyadicCellFinset n k p, ε ω x|) P :=
    (integrable_finsetSum _ fun x _ ↦ integrable_eval_hasLaw hε x).abs
  have hint_sum (k : ℕ) :
      Integrable (fun ω ↦ ∑ p : Fin (2 ^ k) × Fin (2 ^ k),
        |∑ x ∈ torusDyadicCellFinset n k p, ε ω x|) P :=
    integrable_finsetSum Finset.univ fun p _ ↦ hint_cell k p
  have hint_rhs : Integrable (fun ω ↦ 2⁻¹ * ∑ k ∈ Finset.Icc 1 (Nat.clog 2 n),
      torusDyadicRadius n (k - 1) ^ q *
        ∑ p : Fin (2 ^ k) × Fin (2 ^ k), |∑ x ∈ torusDyadicCellFinset n k p, ε ω x|) P :=
    (integrable_finsetSum _ fun k _ ↦ (hint_sum k).const_mul _).const_mul _
  have hae : ∀ᵐ ω ∂P,
      (TauCeti.wassersteinEDist (ENNReal.ofReal q)
          (gridMeasure (ε ω)) (gridMeasure (-ε ω))).toReal ^ q ≤
        2⁻¹ * ∑ k ∈ Finset.Icc 1 (Nat.clog 2 n),
          torusDyadicRadius n (k - 1) ^ q *
            ∑ p : Fin (2 ^ k) × Fin (2 ^ k), |∑ x ∈ torusDyadicCellFinset n k p, ε ω x| := by
    filter_upwards [prop_noise_model_properties_sum_zero hn hε] with ω hω
    exact wassersteinDist_rpow_noise_le_multiscale hn hq hω
  calc ∫ ω, (TauCeti.wassersteinEDist (ENNReal.ofReal q)
          (gridMeasure (ε ω)) (gridMeasure (-ε ω))).toReal ^ q ∂P
      ≤ ∫ ω, 2⁻¹ * ∑ k ∈ Finset.Icc 1 (Nat.clog 2 n),
          torusDyadicRadius n (k - 1) ^ q *
            ∑ p : Fin (2 ^ k) × Fin (2 ^ k),
              |∑ x ∈ torusDyadicCellFinset n k p, ε ω x| ∂P :=
        integral_mono_ae (integrable_wassersteinDist_noise_rpow hn hq hε) hint_rhs hae
    _ = 2⁻¹ * ∑ k ∈ Finset.Icc 1 (Nat.clog 2 n),
          torusDyadicRadius n (k - 1) ^ q *
            ∑ p : Fin (2 ^ k) × Fin (2 ^ k),
              ∫ ω, |∑ x ∈ torusDyadicCellFinset n k p, ε ω x| ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hint_sum k).const_mul _]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ hint_cell k p]
    _ ≤ 2⁻¹ * ∑ k ∈ Finset.Icc 1 (Nat.clog 2 n),
          torusDyadicRadius n (k - 1) ^ q *
            (√(2 / Real.pi) * σ * (min ((2 ^ k : ℕ) : ℝ) (n : ℝ) * (n : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by norm_num)
        refine mul_le_mul_of_nonneg_left ?_
          (Real.rpow_nonneg (torusDyadicRadius_nonneg n (k - 1)) q)
        calc ∑ p : Fin (2 ^ k) × Fin (2 ^ k),
              ∫ ω, |∑ x ∈ torusDyadicCellFinset n k p, ε ω x| ∂P
            ≤ ∑ p : Fin (2 ^ k) × Fin (2 ^ k),
                √(2 / Real.pi) * σ * √((torusDyadicCellFinset n k p).card : ℝ) :=
              Finset.sum_le_sum fun p _ ↦
                hε.integral_abs_sum_finset_le (card_torusGrid_gt_one hn) hσ _
          _ = √(2 / Real.pi) * σ *
                ∑ p : Fin (2 ^ k) × Fin (2 ^ k), √((torusDyadicCellFinset n k p).card : ℝ) := by
              rw [Finset.mul_sum]
          _ ≤ √(2 / Real.pi) * σ * (min ((2 ^ k : ℕ) : ℝ) (n : ℝ) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_sqrt_card_torusDyadicCellFinset_le n k)
                (mul_nonneg (Real.sqrt_nonneg _) hσ)

end Helpers

end Papers.arxiv_2510_01015
