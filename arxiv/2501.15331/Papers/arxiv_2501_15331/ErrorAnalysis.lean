module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexin Pan, Peter Kritzer, Takashi Goda,
   "$L_2$-approximation using median lattice algorithms", arXiv:2501.15331,
   https://arxiv.org/abs/2501.15331, DOI: https://doi.org/10.1007/s00365-026-09763-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15331.Algorithm

/-!
# Probabilistic Error Analysis of Median Lattice `L_2`-Approximation

Probabilistic error analysis of the median rank-1 lattice `L_2`-approximation algorithm on weighted
Korobov spaces (`arXiv:2501.15331v3`): frequencywise Fourier error tolerances `ε(h)`, single-trial
dual-lattice concentration, median-trick probability amplification, individual-function
high-probability `L_2` error bounds in `N_*`, parameter selection criteria for `(N, R)`, and
near-optimal `O(M^{-α + ε})` high-probability and `(ε, δ)`-approximation error bounds in `M = R N`.

## Main declarations
- `fourierErrorTolSq`, `fourierErrorTol`, `singleLatticeMeasure_fourierEstimator_error_gt_le`,
  `medianLatticeMeasure_trial_error_gt_le`,
  `medianLatticeMeasure_medianFourierEstimator_error_gt_le`: tolerances `ε(h)`, single-trial
  concentration, and median probability amplification.
- `sum_tsum_inScaledIntLattice_le`, `medianLatticeAlg_error_sq_gt_prob_le`,
  `medianLatticeAlg_error_sq_prob_ge`, `exists_odd_repetitions_of_lt_one`: high-probability `L_2`
  error bounds in `N_*`.
- `less_than_c_of_exp_bound`, `korobovNStar_lt_half`, `choose_R_first_of_choose_R_c`,
  `exists_odd_repetitions_coro`: sufficient conditions on `N` and odd `R`.
- `korobovRateConst`, `cor_error_bound_of_params`, `exists_prime_odd_medianLatticeAlg_error_bound`,
  `exists_prime_odd_isEpsDeltaApprox`: rate bounds in `M = R N` and `IsEpsDeltaApprox`.

## Source correspondence
- `L2_approximation_median_lattice_v2.tex`:
  `\label{lem:concentration}`,
  `\label{eq:choose_R_coro}`.
-/

public section

open scoped BigOperators ENNReal Topology Papers.arxiv_2501_15331
open MeasureTheory ProbabilityTheory Set Filter QMC
namespace Papers.arxiv_2501_15331

/-! ### 1. Fourier estimation error tolerance `ε(h)` -/
/-- Squared Fourier coefficient estimation error tolerance `ε(h)^2` at frequency `h ∈ ℤ^d`. -/
@[expose] noncomputable def fourierErrorTolSq {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (N : ℕ) (τ : ℝ)
    (f : KorobovSpace d α γ) (h : Fin d → ℤ) : ℝ :=
  (τ⁻¹ + Real.log (korobovNStar N τ α γ)) *
    (‖f‖ ^ 2 / ((korobovNStar N τ α γ) ^ (2 * α) * ((N : ℝ) - 1)) +
      ∑' l : {l : Fin d → ℤ // inScaledIntLattice N l ∧ l ≠ 0},
        ‖fourierCoeffCube (f : (Fin d → ℝ) → ℂ) (l.1 + h)‖ ^ 2)
lemma fourierErrorTolSq_def {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (N : ℕ) (τ : ℝ)
    (f : KorobovSpace d α γ) (h : Fin d → ℤ) :
    fourierErrorTolSq N τ f h = (τ⁻¹ + Real.log (korobovNStar N τ α γ)) *
      (‖f‖ ^ 2 / ((korobovNStar N τ α γ) ^ (2 * α) * ((N : ℝ) - 1)) +
        ∑' l : {l : Fin d → ℤ // inScaledIntLattice N l ∧ l ≠ 0},
          ‖fourierCoeffCube (f : (Fin d → ℝ) → ℂ) (l.1 + h)‖ ^ 2) := rfl
/-- Frequencywise Fourier coefficient estimation error tolerance `ε(h) = √(fourierErrorTolSq)`. -/
@[expose] noncomputable def fourierErrorTol {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (N : ℕ) (τ : ℝ)
    (f : KorobovSpace d α γ) (h : Fin d → ℤ) : ℝ := Real.sqrt (fourierErrorTolSq N τ f h)
lemma fourierErrorTol_def {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (N : ℕ) (τ : ℝ)
    (f : KorobovSpace d α γ) (h : Fin d → ℤ) :
    fourierErrorTol N τ f h = Real.sqrt (fourierErrorTolSq N τ f h) := rfl
/-- Nonnegativity of `fourierErrorTol N τ f h`. -/
theorem fourierErrorTol_nonneg {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (N : ℕ) (τ : ℝ)
    (f : KorobovSpace d α γ) (h : Fin d → ℤ) : 0 ≤ fourierErrorTol N τ f h := Real.sqrt_nonneg _
/-- Nonnegativity of `fourierErrorTolSq N τ f h` when `1 ≤ N`, `0 < τ`, and `1 ≤ N_*`. -/
theorem fourierErrorTolSq_nonneg {d N : ℕ} {α τ : ℝ} {γ : Fin d → ℝ} (hN : 1 ≤ N) (hτ : 0 < τ)
    (hNstar : 1 ≤ korobovNStar N τ α γ) (f : KorobovSpace d α γ) (h : Fin d → ℤ) :
    0 ≤ fourierErrorTolSq N τ f h := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hN)
  exact mul_nonneg (add_nonneg (inv_nonneg.mpr hτ.le) (Real.log_nonneg hNstar))
    (add_nonneg (div_nonneg (sq_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hNstar) _) hN1))
      (tsum_nonneg fun _ ↦ sq_nonneg _))
/-- Identity `(fourierErrorTol N τ f h)^2 = fourierErrorTolSq N τ f h` for `1 ≤ N`, `0 < τ`,
`1 ≤ korobovNStar N τ α γ`. -/
theorem sq_fourierErrorTol {d N : ℕ} {α τ : ℝ} {γ : Fin d → ℝ} (hN : 1 ≤ N) (hτ : 0 < τ)
    (hNstar : 1 ≤ korobovNStar N τ α γ) (f : KorobovSpace d α γ) (h : Fin d → ℤ) :
    (fourierErrorTol N τ f h) ^ 2 = fourierErrorTolSq N τ f h :=
  Real.sq_sqrt (fourierErrorTolSq_nonneg hN hτ hNstar f h)

/-! ### 2. Single-trial rank-1 lattice concentration -/

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (E : ι → Set Ω) :
    μ.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ.real (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, Finset.sum_insert hat]
    exact (measureReal_union_le (E a) (⋃ i ∈ t, E i)).trans (add_le_add_right ih _)
private lemma measureReal_add_compl_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S) :
    μ.real S + μ.real Sᶜ = 1 := by
  rw [← measureReal_union disjoint_compl_right hS.compl, union_compl_self]; simp [Measure.real]
private lemma measureReal_ge_le_integral_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {G : Ω → ℝ} (hG_meas : Measurable G)
    (hG_nn : ∀ ω, 0 ≤ G ω) (hG_int : Integrable G μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ G ω} ≤ (∫ ω, G ω ∂μ) / ε := by
  let A : Set Ω := {ω | ε ≤ G ω}
  have h1 : μ.real A * ε = ∫ _ω in A, ε ∂μ := by simp [smul_eq_mul]
  have h2 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ A))
    hG_int.integrableOn (measurableSet_le measurable_const hG_meas) fun _ hp ↦ hp
  have h3 := setIntegral_le_integral (s := A) hG_int (ae_of_all _ hG_nn)
  exact (le_div_iff₀ hε).mpr (by linarith)
private noncomputable def badAliasFinset {d : ℕ} (N : ℕ) (τ α : ℝ) (γ : Fin d → ℝ)
    (h : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (((korobovHyperbolicCross α γ (korobovNStar N τ α γ)).erase h).map
    ⟨fun k ↦ k - h, sub_left_injective⟩).filter (fun l ↦ ¬ inScaledIntLattice N l)
private lemma mem_badAliasFinset {d N : ℕ} {τ α : ℝ} {γ : Fin d → ℝ} {h l : Fin d → ℤ} :
    l ∈ badAliasFinset N τ α γ h ↔ ¬ inScaledIntLattice N l ∧
      l + h ∈ korobovHyperbolicCross α γ (korobovNStar N τ α γ) := by
  unfold badAliasFinset
  simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨⟨k, ⟨_, hkA⟩, hkl⟩, hnl⟩ ↦ ⟨hnl, by rwa [← hkl, sub_add_cancel]⟩,
    fun ⟨hnl, hlA⟩ ↦ ⟨⟨l + h, ⟨fun heq ↦ hnl ?_, hlA⟩, add_sub_cancel_right l h⟩, hnl⟩⟩
  have hl0 : l = 0 := by rw [← add_sub_cancel_right l h, heq, sub_self]
  subst hl0; exact zero_inScaledIntLattice N
private lemma singleLatticeMeasure_exists_badAliasFinset_le {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {N : ℕ} (hN : Nat.Prime N) {τ : ℝ}
    (hτ : 0 < τ) (hNstar : 1 ≤ korobovNStar N τ α γ) {h : Fin d → ℤ}
    (hh : h ∈ korobovHyperbolicCross α γ (korobovNStar N τ α γ)) :
    (singleLatticeMeasure N d).real {p | ∃ l ∈ badAliasFinset N τ α γ h, inDualLattice N p.1 l} ≤
      1 / (1 + τ * Real.log (korobovNStar N τ α γ)) := by
  let _ : Fact (Nat.Prime N) := ⟨hN⟩
  set Nstar := korobovNStar N τ α γ; set Bh := badAliasFinset N τ α γ h
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN.one_lt)
  have hdenom_pos : 0 < 1 + τ * Real.log Nstar := by
    linarith [mul_nonneg hτ.le (Real.log_nonneg hNstar)]
  have hBh_card : (Bh.card : ℝ) ≤ ((N : ℝ) - 1) / (1 + τ * Real.log Nstar) := by
    have h1 : Bh.card ≤ ((korobovHyperbolicCross α γ Nstar).erase h).card :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_map _)
    have h2 : (Bh.card : ℝ) + 1 ≤ ((korobovHyperbolicCross α γ Nstar).card : ℝ) := by
      exact_mod_cast Nat.add_le_add_right h1 1 |>.trans_eq (Finset.card_erase_add_one hh)
    linarith [card_korobovHyperbolicCross_korobovNStar_le hα hγ hτ hNstar]
  rw [show ({p : (Fin d → ℕ) × (Fin d → ℝ) | ∃ l ∈ Bh, inDualLattice N p.1 l}) =
      ⋃ l ∈ Bh, {p | inDualLattice N p.1 l} by ext p; simp]
  refine (measureReal_biUnion_finset_le Bh _).trans <| (Finset.sum_le_sum fun l hl ↦ by
    simpa using singleLatticeMeasure_real_inDualLattice_le hN (mem_badAliasFinset.mp hl).1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hBh_card (by positivity)).trans_eq
    (by field_simp [hN1_pos.ne', hdenom_pos.ne'])
private noncomputable def goodGenIndicator {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (N : ℕ) (τ : ℝ)
    (f : KorobovSpace d α γ) (h : Fin d → ℤ) : ((Fin d → ℕ) × (Fin d → ℝ)) → ℝ :=
  indicator (Prod.fst ⁻¹' {z | ∀ l ∈ badAliasFinset N τ α γ h, ¬ inDualLattice N z l})
    (fun p ↦ ‖latticeFourierEstimator N p.1 p.2 f h - fourierCoeffCube f h‖ ^ 2)
private lemma integral_goodGenIndicator_le {d : ℕ} {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) {N : ℕ} (hN : Nat.Prime N) {τ : ℝ}
    (hNstar : 1 ≤ korobovNStar N τ α γ) (f : KorobovSpace d α γ) (h : Fin d → ℤ) :
    Measurable (goodGenIndicator N τ f h) ∧
      Integrable (goodGenIndicator N τ f h) (singleLatticeMeasure N d) ∧
      ∫ p, goodGenIndicator N τ f h p ∂singleLatticeMeasure N d ≤
        ‖f‖ ^ 2 / ((korobovNStar N τ α γ) ^ (2 * α) * ((N : ℝ) - 1)) +
          ∑' l : {l : Fin d → ℤ // inScaledIntLattice N l ∧ l ≠ 0},
            ‖fourierCoeffCube (f : (Fin d → ℝ) → ℂ) (l.1 + h)‖ ^ 2 := by
  let _ : Fact (Nat.Prime N) := ⟨hN⟩; have hα0 : 0 < α := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN.one_lt)
  have hNs_pos := Real.rpow_pos_of_pos (zero_lt_one.trans_le hNstar) (2 * α)
  have hG_meas : Measurable (goodGenIndicator N τ f h) :=
    ((((measurable_latticeFourierEstimator_of_continuous N
      (KorobovSpace.continuous_coeFn hα hγ f) h).sub measurable_const).norm).pow_const 2).indicator
      (measurable_fst MeasurableSet.of_discrete)
  have hG_nn : ∀ p, 0 ≤ goodGenIndicator N τ f h p :=
    fun p ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) p
  have hf_series : ∀ x : Fin d → ℝ, (f : (Fin d → ℝ) → ℂ) x = ∑' l : Fin d → ℤ,
      f.coeff l * Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (l j : ℂ) * (x j : ℂ)) :=
    fun x ↦ by simp_rw [KorobovSpace.apply_eq_tsum, fourierBasisFun_def]
  have hG_int : Integrable (goodGenIndicator N τ f h) (singleLatticeMeasure N d) := by
    refine Integrable.of_bound hG_meas.aestronglyMeasurable
      (2 * ((∑' l : Fin d → ℤ, ‖f.coeff l‖ ^ 2 * korobovProdWeight α γ l) *
        (∑' l : Fin d → ℤ, (korobovProdWeight α γ l)⁻¹)) +
        2 * ‖fourierCoeffCube (f : (Fin d → ℝ) → ℂ) h‖ ^ 2) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hG_nn p)]; unfold goodGenIndicator
    refine (indicator_le_self' (fun _ _ ↦ sq_nonneg _) p).trans ?_
    have hest_le := norm_latticeFourierEstimator_sq_le N hf_series (korobovProdWeight_pos α γ)
      (KorobovSpace.summable_norm_coeff_sq_mul_korobovProdWeight f)
      (summable_inv_korobovProdWeight hα hγ) p.1 p.2 h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le
      (latticeFourierEstimator N p.1 p.2 f h) (fourierCoeffCube (f : (Fin d → ℝ) → ℂ) h)) 2
    nlinarith [sq_nonneg (‖latticeFourierEstimator N p.1 p.2 f h‖ -
      ‖fourierCoeffCube (f : (Fin d → ℝ) → ℂ) h‖)]
  refine ⟨hG_meas, hG_int, ?_⟩
  have hcoeff_eq := KorobovSpace.fourierCoeffCube_eq_coeff hα hγ f
  let wTerm := fun l ↦ ‖f.coeff (l + h)‖ ^ 2 * korobovProdWeight α γ (l + h) /
    (korobovNStar N τ α γ) ^ (2 * α)
  have hw_nn : ∀ l, 0 ≤ wTerm l := fun l ↦
    div_nonneg (mul_nonneg (sq_nonneg _) (korobovProdWeight_pos α γ _).le) hNs_pos.le
  have hsum_w : Summable wTerm := (((KorobovSpace.summable_norm_coeff_sq_mul_korobovProdWeight
    f).comp_injective (Equiv.addRight h).injective).congr fun _ ↦ rfl).div_const _
  have hsum_z : ∀ z : Fin d → ℕ, Summable (fun l : Fin d → ℤ ↦
      if ¬ inScaledIntLattice N l ∧ inDualLattice N z l then wTerm l else 0) :=
    fun z ↦ Summable.of_nonneg_of_le (fun l ↦ by split_ifs; exacts [hw_nn l, le_rfl])
      (fun l ↦ by split_ifs; exacts [le_rfl, hw_nn l]) hsum_w
  have hslice : ∀ z ∈ latticeGenSet N d,
      ∫ Δ in halfOpenUnitCube d, goodGenIndicator N τ f h (z, Δ) ≤
      (∑' l : Fin d → ℤ, if ¬ inScaledIntLattice N l ∧ inDualLattice N z l then wTerm l else 0) +
      ∑' l : {l : Fin d → ℤ // inScaledIntLattice N l ∧ l ≠ 0}, ‖f.coeff (l.1 + h)‖ ^ 2 :=
    fun z _ ↦ by
      have hsum_c : Summable (fun l : Fin d → ℤ ↦ ‖f.coeff (l + h)‖ ^ 2) :=
        ((((KorobovSpace.memℓp_coeff f).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)).congr
          fun _ ↦ by norm_cast).comp_injective (Equiv.addRight h).injective).congr fun _ ↦ rfl
      by_cases hz : z ∈ {z | ∀ l ∈ badAliasFinset N τ α γ h, ¬ inDualLattice N z l}
      · simp_rw [show ∀ Δ, goodGenIndicator N τ f h (z, Δ) =
            ‖latticeFourierEstimator N z Δ f h - f.coeff h‖ ^ 2 from fun Δ ↦ by
          rw [goodGenIndicator, indicator_of_mem (mem_preimage.mpr hz), hcoeff_eq h]]
        rw [integral_halfOpenUnitCube_norm_latticeFourierEstimator_sub_sq hN.pos
          (KorobovSpace.summable_norm_coeff hα hγ f) hf_series z h]
        erw [tsum_subtype {l : Fin d → ℤ | inDualLattice N z l ∧ l ≠ 0}
            (fun l ↦ ‖f.coeff (l + h)‖ ^ 2),
          tsum_subtype {l : Fin d → ℤ | inScaledIntLattice N l ∧ l ≠ 0}
            (fun l ↦ ‖f.coeff (l + h)‖ ^ 2)]
        rw [← (hsum_z z).tsum_add (hsum_c.indicator _)]
        refine (hsum_c.indicator _).tsum_le_tsum (fun l ↦ ?_) ((hsum_z z).add (hsum_c.indicator _))
        by_cases hs : inScaledIntLattice N l
        · by_cases hl0 : l = 0
          · subst hl0; simp [indicator]
          · simp [indicator, hs, hl0, inScaledIntLattice_imp_inDualLattice z hs]
        · by_cases hd : inDualLattice N z l
          · have hl0 : l ≠ 0 := fun h0 ↦ hs (h0 ▸ zero_inScaledIntLattice N)
            have hmem1 : l ∈ {l : Fin d → ℤ | inDualLattice N z l ∧ l ≠ 0} := ⟨hd, hl0⟩
            have hnmem2 : l ∉ {l : Fin d → ℤ | inScaledIntLattice N l ∧ l ≠ 0} := fun hm ↦ hs hm.1
            rw [indicator_of_mem hmem1, indicator_of_notMem hnmem2, add_zero]
            simp only [hs, hd, not_false_eq_true, and_self, ↓reduceIte, wTerm, mul_div_assoc]
            have hw_gt : (korobovNStar N τ α γ) ^ (2 * α) < korobovProdWeight α γ (l + h) := by
              by_contra hle; push Not at hle
              exact hz l (mem_badAliasFinset.mpr ⟨hs,
                (mem_korobovHyperbolicCross hα0 hγ).mpr hle⟩) hd
            exact le_mul_of_one_le_right (sq_nonneg _) ((one_le_div hNs_pos).mpr hw_gt.le)
          · simp [indicator, hs, hd]
      · simp_rw [show ∀ Δ, goodGenIndicator N τ f h (z, Δ) = 0 from fun Δ ↦ by
          rw [goodGenIndicator]
          exact indicator_of_notMem
            (s := Prod.fst ⁻¹' {z | ∀ l ∈ badAliasFinset N τ α γ h, ¬ inDualLattice N z l})
            hz (fun p ↦ ‖latticeFourierEstimator N p.1 p.2 f h - fourierCoeffCube f h‖ ^ 2)]
        rw [integral_zero]
        exact add_nonneg (tsum_nonneg fun l ↦ by split_ifs; exacts [hw_nn l, le_rfl])
          (tsum_nonneg fun _ ↦ sq_nonneg _)
  rw [integral_singleLatticeMeasure hN.two_le hG_int]
  have hpow_pos : (0 : ℝ) < (N - 1 : ℝ) ^ d := pow_pos hN1_pos d
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hslice) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, card_latticeGenSet, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_sub hN.one_le, Nat.cast_one, ← mul_assoc,
    inv_mul_cancel₀ hpow_pos.ne', one_mul]
  simp_rw [hcoeff_eq]; refine add_le_add_left ?_ _
  rw [← Summable.tsum_finsetSum (fun z _ ↦ hsum_z z), ← tsum_mul_left]
  have hterm_le : ∀ l : Fin d → ℤ, ((N - 1 : ℝ) ^ d)⁻¹ * (∑ z ∈ latticeGenSet N d,
        if ¬ inScaledIntLattice N l ∧ inDualLattice N z l then wTerm l else 0) ≤
      wTerm l / ((N : ℝ) - 1) := fun l ↦ by
    classical
    by_cases hs : inScaledIntLattice N l
    · simp only [hs, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      exact div_nonneg (hw_nn l) hN1_pos.le
    · simp only [hs, not_false_eq_true, true_and]
      rw [show ((N - 1 : ℝ) ^ d)⁻¹ * ∑ z ∈ latticeGenSet N d,
          (if inDualLattice N z l then wTerm l else 0) =
          (latticeGenMeasure N d).real {z | inDualLattice N z l} * wTerm l by
        rw [← integral_latticeGenMeasure hN.two_le]
        simpa [indicator, smul_eq_mul] using
          integral_indicator_const (wTerm l) (s := {z : Fin d → ℕ | inDualLattice N z l})
            MeasurableSet.of_discrete]
      exact (mul_le_mul_of_nonneg_right (latticeGenMeasure_real_inDualLattice_le hN hs)
        (hw_nn l)).trans_eq (by ring)
  refine (((summable_sum fun z _ ↦ hsum_z z).mul_left _).tsum_le_tsum hterm_le
    (hsum_w.div_const _)).trans_eq ?_
  dsimp only [wTerm]; simp_rw [div_div]; rw [tsum_div_const]
  erw [(Equiv.addRight h).tsum_eq (fun k ↦ ‖f.coeff k‖ ^ 2 * korobovProdWeight α γ k)]
  rw [← KorobovSpace.norm_sq_eq_tsum_coeff]
/-- Single-trial concentration of `latticeFourierEstimator` on `korobovHyperbolicCross`. -/
theorem singleLatticeMeasure_fourierEstimator_error_gt_le {d : ℕ} {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {N : ℕ} (hN : Nat.Prime N) {τ : ℝ} (hτ : 0 < τ)
    (hNstar : 1 ≤ korobovNStar N τ α γ) (f : KorobovSpace d α γ)
    {h : Fin d → ℤ} (hh : h ∈ korobovHyperbolicCross α γ (korobovNStar N τ α γ)) :
    (singleLatticeMeasure N d).real {p | (fourierErrorTol N τ f h) ^ 2 <
        ‖latticeFourierEstimator N p.1 p.2 f h - fourierCoeffCube f h‖ ^ 2} ≤
      (1 + τ) / (1 + τ * Real.log (korobovNStar N τ α γ)) := by
  let _ : Fact (Nat.Prime N) := ⟨hN⟩
  have hdenom_pos : 0 < 1 + τ * Real.log (korobovNStar N τ α γ) := by
    linarith [mul_nonneg hτ.le (Real.log_nonneg hNstar)]
  by_cases hf0 : f = 0
  · subst hf0
    have hz_fn : (((0 : KorobovSpace d α γ) : (Fin d → ℝ) → ℂ)) = 0 := by
      ext x; simp [KorobovSpace.apply_eq_tsum]
    refine (measureReal_mono (s₂ := ∅) (fun p hp ↦ ?_) (measure_ne_top _ _)).trans
      (by rw [measureReal_empty]; exact div_nonneg (by linarith) hdenom_pos.le)
    simp [hz_fn, not_lt_of_ge (sq_nonneg _)] at hp
  · rw [sq_fourierErrorTol hN.one_le hτ hNstar f h]
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN.one_lt)
    have hNs_pos := Real.rpow_pos_of_pos (zero_lt_one.trans_le hNstar) (2 * α)
    have hlog_pos := add_pos_of_pos_of_nonneg (inv_pos.mpr hτ) (Real.log_nonneg hNstar)
    let M_err : ℝ := ‖f‖ ^ 2 / ((korobovNStar N τ α γ) ^ (2 * α) * ((N : ℝ) - 1)) +
      ∑' l : {l : Fin d → ℤ // inScaledIntLattice N l ∧ l ≠ 0},
        ‖fourierCoeffCube (f : (Fin d → ℝ) → ℂ) (l.1 + h)‖ ^ 2
    have hM_pos : 0 < M_err := add_pos_of_pos_of_nonneg
      (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hf0)) (mul_pos hNs_pos hN1_pos))
      (tsum_nonneg fun _ ↦ sq_nonneg _)
    have hε2_pos : 0 < fourierErrorTolSq N τ f h := mul_pos hlog_pos hM_pos
    obtain ⟨hG_meas, hG_int, hint_le⟩ :=
      integral_goodGenIndicator_le hα (fun j ↦ (hγ j).1) hN hNstar f h
    have hsub : {p : (Fin d → ℕ) × (Fin d → ℝ) | fourierErrorTolSq N τ f h <
          ‖latticeFourierEstimator N p.1 p.2 f h - fourierCoeffCube f h‖ ^ 2} ⊆
        {p | ∃ l ∈ badAliasFinset N τ α γ h, inDualLattice N p.1 l} ∪
          {p | fourierErrorTolSq N τ f h ≤ goodGenIndicator N τ f h p} := fun p hp ↦ by
      by_cases hB : ∃ l ∈ badAliasFinset N τ α γ h, inDualLattice N p.1 l
      · exact Or.inl hB
      · refine Or.inr ?_
        have hg : p.1 ∈ {z | ∀ l ∈ badAliasFinset N τ α γ h, ¬ inDualLattice N z l} :=
          fun l hl hd ↦ hB ⟨l, hl, hd⟩
        change fourierErrorTolSq N τ f h ≤ goodGenIndicator N τ f h p
        unfold goodGenIndicator; rw [indicator_of_mem (mem_preimage.mpr hg)]; exact hp.le
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans <| (measureReal_union_le _ _).trans <|
      (add_le_add (singleLatticeMeasure_exists_badAliasFinset_le (by linarith) hγ hN hτ hNstar hh)
        (measureReal_ge_le_integral_div hG_meas
          (fun p ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) p) hG_int hε2_pos)).trans ?_
    rw [fourierErrorTolSq_def] at hε2_pos ⊢
    refine (add_le_add_right (div_le_div_of_nonneg_right hint_le hε2_pos.le) _).trans_eq ?_
    rw [div_mul_cancel_right₀ hM_pos.ne']; field_simp [hτ.ne', hdenom_pos.ne', hlog_pos.ne']
/-- Marginal concentration of the `r`-th lattice Fourier trial under `medianLatticeMeasure`. -/
theorem medianLatticeMeasure_trial_error_gt_le {R d : ℕ} {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {N : ℕ} (hN : Nat.Prime N) {τ : ℝ}
    (hτ : 0 < τ) (hNstar : 1 ≤ korobovNStar N τ α γ) (f : KorobovSpace d α γ)
    {h : Fin d → ℤ} (hh : h ∈ korobovHyperbolicCross α γ (korobovNStar N τ α γ)) (r : Fin R) :
    (medianLatticeMeasure R N d).real {ω | (fourierErrorTol N τ f h) ^ 2 <
        ‖latticeFourierEstimator N (ω r).1 (ω r).2 f h - fourierCoeffCube f h‖ ^ 2} ≤
      (1 + τ) / (1 + τ * Real.log (korobovNStar N τ α γ)) := by
  let E : Set ((Fin d → ℕ) × (Fin d → ℝ)) := {p | (fourierErrorTol N τ f h) ^ 2 <
    ‖latticeFourierEstimator N p.1 p.2 f h - fourierCoeffCube f h‖ ^ 2}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    ((((measurable_latticeFourierEstimator_of_continuous N
      (KorobovSpace.continuous_coeFn hα (fun j ↦ (hγ j).1) f) h).sub
      measurable_const).norm).pow_const 2)
  exact (medianLatticeMeasure_real_eval_preimage hN.two_le r hE).trans_le
    (singleLatticeMeasure_fourierEstimator_error_gt_le hα hγ hN hτ hNstar f hh)

/-! ### 3. Median-trick probability amplification -/

private lemma medianLatticeMeasure_real_proj_error_gt_le {R d N : ℕ} (hN : Nat.Prime N)
    (hR : Odd R) (X : ((Fin d → ℕ) × (Fin d → ℝ)) → ℝ) (c ε q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (htrial : (singleLatticeMeasure N d).real {p | ε ^ 2 < |X p - c| ^ 2} ≤ q) :
    (medianLatticeMeasure R N d).real {ω | ε ^ 2 < |realSampleMedian (fun r ↦ X (ω r)) - c| ^ 2} ≤
      (1 / 2 : ℝ) * (4 * q) ^ ⌈(R : ℝ) / 2⌉₊ := by
  classical
  let _ : Fact (Nat.Prime N) := ⟨hN⟩; let k : ℕ := ⌈(R : ℝ) / 2⌉₊
  let E : Set ((Fin d → ℕ) × (Fin d → ℝ)) := {p | ε ^ 2 < |X p - c| ^ 2}
  let F := (Finset.univ : Finset (Fin R)).powerset.filter (fun S ↦ k ≤ S.card)
  have hsub : {ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ) |
      ε ^ 2 < |realSampleMedian (fun r ↦ X (ω r)) - c| ^ 2} ⊆
      ⋃ S ∈ F, {ω | ∀ r ∈ S, ω r ∈ E} := fun ω hω ↦
    mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      card_sq_lt_sq_sub_of_lt_sq_realSampleMedian_sub hR hω⟩) fun _ hr ↦ (Finset.mem_filter.mp hr).2
  have hF_card : (F.card : ℝ) ≤ (2 : ℝ) ^ R := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp : _ = 2 ^ R)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans <|
    (measureReal_biUnion_finset_le F _).trans ?_
  rw [Finset.sum_congr rfl fun S _ ↦ medianLatticeMeasure_real_forall_mem_eq_pow hN.two_le S E]
  refine (Finset.sum_le_sum fun S hS ↦ (pow_le_pow_left₀ measureReal_nonneg htrial S.card).trans
    (pow_le_pow_of_le_one hq0 hq1 (Finset.mem_filter.mp hS).2)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hF_card (pow_nonneg hq0 k)).trans_eq
    (by dsimp only [k]; rw [two_pow_eq_half_mul_four_pow_ceil_div_two hR, mul_assoc, ← mul_pow])
/-- Exponential tail bound for `medianFourierEstimator` over `Odd R` independent trials. -/
theorem medianLatticeMeasure_medianFourierEstimator_error_gt_le {d : ℕ} {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {N R : ℕ} (hN : Nat.Prime N) (hR : Odd R)
    {τ : ℝ} (hτ : 0 < τ) (hNstar : 1 ≤ korobovNStar N τ α γ) (f : KorobovSpace d α γ)
    {h : Fin d → ℤ} (hh : h ∈ korobovHyperbolicCross α γ (korobovNStar N τ α γ)) :
    (medianLatticeMeasure R N d).real {ω | 2 * (fourierErrorTol N τ f h) ^ 2 <
        ‖medianFourierEstimator N ω f h - fourierCoeffCube f h‖ ^ 2} ≤
      (4 * (1 + τ) / (1 + τ * Real.log (korobovNStar N τ α γ))) ^ ⌈(R : ℝ) / 2⌉₊ := by
  let _ : Fact (Nat.Prime N) := ⟨hN⟩
  set q : ℝ := (1 + τ) / (1 + τ * Real.log (korobovNStar N τ α γ))
  have hq0 : 0 ≤ q := div_nonneg (by linarith)
    (by linarith [mul_nonneg hτ.le (Real.log_nonneg hNstar)])
  rw [show 4 * (1 + τ) / (1 + τ * Real.log (korobovNStar N τ α γ)) = 4 * q by dsimp only [q]; ring]
  rcases le_or_gt q 1 with hq1 | hq_gt1
  · have hsingle := singleLatticeMeasure_fourierEstimator_error_gt_le hα hγ hN hτ hNstar f hh
    set ε := fourierErrorTol N τ f h; set c := fourierCoeffCube (f : (Fin d → ℝ) → ℂ) h
    let Xre : ((Fin d → ℕ) × (Fin d → ℝ)) → ℝ := fun p ↦ (latticeFourierEstimator N p.1 p.2 f h).re
    let Xim : ((Fin d → ℕ) × (Fin d → ℝ)) → ℝ := fun p ↦ (latticeFourierEstimator N p.1 p.2 f h).im
    have hre_trial : (singleLatticeMeasure N d).real {p | ε ^ 2 < |Xre p - c.re| ^ 2} ≤ q := by
      refine (measureReal_mono (fun p hp ↦ ?_) (measure_ne_top _ _)).trans hsingle
      simp only [mem_ofPred_eq, Xre] at hp ⊢; rw [← Complex.sub_re] at hp
      exact hp.trans_le (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
    have him_trial : (singleLatticeMeasure N d).real {p | ε ^ 2 < |Xim p - c.im| ^ 2} ≤ q := by
      refine (measureReal_mono (fun p hp ↦ ?_) (measure_ne_top _ _)).trans hsingle
      simp only [mem_ofPred_eq, Xim] at hp ⊢; rw [← Complex.sub_im] at hp
      exact hp.trans_le (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2)
    have hsub : {ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ) |
        2 * ε ^ 2 < ‖medianFourierEstimator N ω f h - c‖ ^ 2} ⊆
        {ω | ε ^ 2 < |realSampleMedian (fun r ↦ Xre (ω r)) - c.re| ^ 2} ∪
          {ω | ε ^ 2 < |realSampleMedian (fun r ↦ Xim (ω r)) - c.im| ^ 2} := fun ω hω ↦ by
      simp only [mem_ofPred_eq, medianFourierEstimator_def, norm_complexSampleMedian_sub_sq] at hω
      by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_lt, Xre, Xim] at hnot
      linarith
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans <| (measureReal_union_le _ _).trans <|
      (add_le_add (medianLatticeMeasure_real_proj_error_gt_le hN hR Xre c.re ε q hq0 hq1 hre_trial)
        (medianLatticeMeasure_real_proj_error_gt_le hN hR Xim c.im ε q hq0 hq1 him_trial)
        ).trans_eq (by ring)
  · exact measureReal_le_one.trans (one_le_pow₀ (by linarith))

/-! ### 4. Main `L_2`-approximation error rate with explicit constants -/

/-- Weighted Korobov Fourier-tail bound `∑_{h ∉ 𝒜_d(L)} |f̂(h)|^2 ≤ ‖f‖^2 / L^{2α}`. -/
theorem tsum_norm_coeff_sq_compl_le {d : ℕ} {α : ℝ} (hα : 0 < α) {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j) {L : ℝ} (hL : 0 < L) (f : KorobovSpace d α γ) :
    (∑' h : {h : Fin d → ℤ // h ∉ korobovHyperbolicCross α γ L}, ‖f.coeff h.1‖ ^ 2) ≤
      ‖f‖ ^ 2 / L ^ (2 * α) := by
  have hLs : 0 < L ^ (2 * α) := Real.rpow_pos_of_pos hL _
  have hs_c : Summable (fun h : Fin d → ℤ ↦ ‖f.coeff h‖ ^ 2) :=
    ((KorobovSpace.memℓp_coeff f).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)).congr
      fun _ ↦ by norm_cast
  have hs_w :=
    (KorobovSpace.summable_norm_coeff_sq_mul_korobovProdWeight f).div_const (L ^ (2 * α))
  erw [tsum_subtype {h : Fin d → ℤ | h ∉ korobovHyperbolicCross α γ L} (fun h ↦ ‖f.coeff h‖ ^ 2)]
  refine ((hs_c.indicator _).tsum_le_tsum (fun h ↦ ?_) hs_w).trans_eq ?_
  · by_cases hh : h ∈ korobovHyperbolicCross α γ L
    · simp only [indicator, mem_ofPred_eq, hh, not_true_eq_false, ↓reduceIte]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (korobovProdWeight_pos α γ h).le) hLs.le
    · simp only [indicator, mem_ofPred_eq, hh, not_false_eq_true, ↓reduceIte, mul_div_assoc]
      have hw_gt : L ^ (2 * α) < korobovProdWeight α γ h := by
        by_contra hle; push Not at hle; exact hh ((mem_korobovHyperbolicCross hα hγ).mpr hle)
      exact le_mul_of_one_le_right (sq_nonneg _) ((one_le_div hLs).mpr hw_gt.le)
  · rw [tsum_div_const, ← KorobovSpace.norm_sq_eq_tsum_coeff]
private lemma sum_tsum_inScaledIntLattice_le_of_coord_lt {d N : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (A : Finset (Fin d → ℤ)) (hcoord_lt : ∀ h ∈ A, ∀ j : Fin d, |(h j : ℝ)| < (N : ℝ) / 2)
    (f : KorobovSpace d α γ) :
    (∑ h ∈ A, ∑' l : {l : Fin d → ℤ // inScaledIntLattice N l ∧ l ≠ 0},
      ‖f.coeff (l.1 + h)‖ ^ 2) ≤ ∑' k : {k : Fin d → ℤ // k ∉ A}, ‖f.coeff k.1‖ ^ 2 := by
  let S := {l : Fin d → ℤ // inScaledIntLattice N l ∧ l ≠ 0}
  have hs_base : Summable (fun k : Fin d → ℤ ↦ ‖f.coeff k‖ ^ 2) :=
    ((KorobovSpace.memℓp_coeff f).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)).congr
      fun _ ↦ by norm_cast
  have hs_ind := hs_base.indicator {k : Fin d → ℤ | k ∉ A}
  erw [tsum_subtype {k : Fin d → ℤ | k ∉ A} (fun k ↦ ‖f.coeff k‖ ^ 2)]
  have hfin_prod : ∀ T : Finset S, (∑ h ∈ A, ∑ l ∈ T, ‖f.coeff (l.1 + h)‖ ^ 2) ≤
      ∑' k : Fin d → ℤ, indicator {k | k ∉ A} (fun k ↦ ‖f.coeff k‖ ^ 2) k := fun T ↦ by
    let P := A.attach ×ˢ T; let ψ : (↥A) × S → Fin d → ℤ := fun p ↦ p.2.1 + p.1.1
    have hψ_inj : Function.Injective ψ := fun p₁ p₂ heq ↦ by
      obtain ⟨hh_eq, hl_eq⟩ := eq_and_eq_of_inScaledIntLattice_add_eq p₁.2.2.1 p₂.2.2.1
        (hcoord_lt p₁.1.1 p₁.1.2) (hcoord_lt p₂.1.1 p₂.1.2) heq
      exact Prod.ext (Subtype.ext hh_eq) (Subtype.ext hl_eq)
    have hψ_notMem : ∀ p ∈ P, ψ p ∉ A := fun p _ hmem ↦ by
      obtain ⟨j, hj⟩ := exists_half_lt_abs_add_of_inScaledIntLattice
        (hcoord_lt p.1.1 p.1.2) p.2.2.1 p.2.2.2
      linarith [hcoord_lt (ψ p) hmem j]
    rw [← Finset.sum_attach A (fun h ↦ ∑ l ∈ T, ‖f.coeff (l.1 + h)‖ ^ 2),
      ← Finset.sum_product A.attach T (fun p ↦ ‖f.coeff (ψ p)‖ ^ 2),
      show (∑ p ∈ P, ‖f.coeff (ψ p)‖ ^ 2) =
        ∑ k ∈ P.map ⟨ψ, hψ_inj⟩, indicator {k | k ∉ A} (fun k ↦ ‖f.coeff k‖ ^ 2) k by
        rw [Finset.sum_map]; refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp only [Function.Embedding.coeFn_mk]
        exact (indicator_of_mem (s := {k : Fin d → ℤ | k ∉ A}) (hψ_notMem p hp)
          (fun k : Fin d → ℤ ↦ ‖f.coeff k‖ ^ 2)).symm]
    exact hs_ind.sum_le_tsum (P.map ⟨ψ, hψ_inj⟩)
      fun k _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) k
  have hs_S : ∀ h : Fin d → ℤ, Summable (fun l : S ↦ ‖f.coeff (l.1 + h)‖ ^ 2) := fun h ↦
    ((hs_base.comp_injective (Equiv.addRight h).injective).congr fun _ ↦ rfl).subtype _
  rw [← Summable.tsum_finsetSum (fun h _ ↦ hs_S h)]
  exact (summable_sum fun h _ ↦ hs_S h).tsum_le_of_sum_le fun T ↦ by
    rw [Finset.sum_comm]; exact hfin_prod T
/-- Disjoint `N · ℤ^d`-coset tail bound over `korobovHyperbolicCross α γ L` when `0 < L < N / 2`. -/
theorem sum_tsum_inScaledIntLattice_le {d N : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {L : ℝ} (hL : 0 < L)
    (hLN : L < (N : ℝ) / 2) (f : KorobovSpace d α γ) :
    (∑ h ∈ korobovHyperbolicCross α γ L,
        ∑' l : {l : Fin d → ℤ // inScaledIntLattice N l ∧ l ≠ 0}, ‖f.coeff (l.1 + h)‖ ^ 2) ≤
      (∑' k : {k : Fin d → ℤ // k ∉ korobovHyperbolicCross α γ L}, ‖f.coeff k.1‖ ^ 2) ∧
    (∑ h ∈ korobovHyperbolicCross α γ L,
        ∑' l : {l : Fin d → ℤ // inScaledIntLattice N l ∧ l ≠ 0}, ‖f.coeff (l.1 + h)‖ ^ 2) ≤
      ‖f‖ ^ 2 / L ^ (2 * α) := by
  have hle1 := sum_tsum_inScaledIntLattice_le_of_coord_lt (korobovHyperbolicCross α γ L)
    (fun h hh j ↦ abs_coord_lt_of_mem_korobovHyperbolicCross hα hγ hL.le hLN hh j) f
  exact ⟨hle1, hle1.trans (tsum_norm_coeff_sq_compl_le hα (fun j ↦ (hγ j).1) hL f)⟩
/-- Deterministic Parseval assembly bounding `‖toL2 f - medianLatticeAlg N τ α γ ω f‖^2` whenever
all hyperbolic-cross Fourier coefficient estimates satisfy the `2 ε(h)^2` tolerance bound. -/
theorem norm_toL2_sub_medianLatticeAlg_sq_le_of_forall_le {R d N : ℕ} {α τ : ℝ}
    (hα : 1 / 2 < α) {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) (hτ : 0 < τ)
    (hNstar₁ : 1 ≤ korobovNStar N τ α γ) (hNstar₂ : korobovNStar N τ α γ < (N : ℝ) / 2)
    {ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ)} {f : KorobovSpace d α γ}
    (hgood : ∀ h ∈ korobovHyperbolicCross α γ (korobovNStar N τ α γ),
      ‖medianFourierEstimator N ω f h - fourierCoeffCube (f : (Fin d → ℝ) → ℂ) h‖ ^ 2 ≤
        2 * (fourierErrorTol N τ f h) ^ 2) :
    ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2 ≤
      ‖f‖ ^ 2 / (korobovNStar N τ α γ) ^ (2 * α) *
        (2 * τ⁻¹ + 1 + 2 * (N : ℝ) / ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1)) := by
  have hα0 : 0 < α := by linarith
  have hγ_pos : ∀ j, 0 < γ j := fun j ↦ (hγ j).1; have hγ_nn : ∀ j, 0 ≤ γ j := fun j ↦ (hγ j).1.le
  have hN3 : 3 ≤ N := three_le_of_one_le_korobovNStar hτ hγ_nn hNstar₁
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  set Nstar := korobovNStar N τ α γ; set A := korobovHyperbolicCross α γ Nstar
  have hNs_pos : 0 < Nstar := zero_lt_one.trans_le hNstar₁
  have hNs_pow_pos := Real.rpow_pos_of_pos hNs_pos (2 * α)
  have hlog_nn := add_nonneg (inv_nonneg.mpr hτ.le) (Real.log_nonneg hNstar₁)
  have hlog_le := inv_add_log_korobovNStar_le (N := N) (α := α) (by omega) hτ hγ_nn
  have hdenom_pos : 0 < 1 + τ * Real.log Nstar := by
    linarith [mul_nonneg hτ.le (Real.log_nonneg hNstar₁)]
  have hcoeff_eq := KorobovSpace.fourierCoeffCube_eq_coeff hα hγ_pos f
  rw [norm_toL2_sub_medianLatticeAlg_sq_eq_fourierCoeffCube N τ hα hγ_pos ω f]
  have htail := tsum_norm_coeff_sq_compl_le hα0 hγ_pos hNs_pos f; simp_rw [← hcoeff_eq] at htail
  have hshift := (sum_tsum_inScaledIntLattice_le hα0 hγ hNs_pos hNstar₂ f).2
  simp_rw [← hcoeff_eq] at hshift
  set F := ‖f‖ ^ 2 / Nstar ^ (2 * α)
  have hsum_good : (∑ h ∈ A,
        ‖medianFourierEstimator N ω f h - fourierCoeffCube (f : (Fin d → ℝ) → ℂ) h‖ ^ 2) ≤
      2 * (A.card : ℝ) * ((τ⁻¹ + Real.log Nstar) / ((N : ℝ) - 1)) * F +
      2 * (τ⁻¹ + Real.log Nstar) * ∑ h ∈ A,
        ∑' l : {l : Fin d → ℤ // inScaledIntLattice N l ∧ l ≠ 0},
          ‖fourierCoeffCube (f : (Fin d → ℝ) → ℂ) (l.1 + h)‖ ^ 2 := by
    refine (Finset.sum_le_sum hgood).trans_eq ?_
    simp_rw [sq_fourierErrorTol (by omega) hτ hNstar₁ f, fourierErrorTolSq_def, ← mul_assoc,
      mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    dsimp only [Nstar, A, F]; field_simp [hN1_pos.ne', hNs_pow_pos.ne']
  have hcard_mul : (A.card : ℝ) * ((τ⁻¹ + Real.log Nstar) / ((N : ℝ) - 1)) ≤
      Real.log ((N : ℝ) - 1) / ((N : ℝ) - 1) + τ⁻¹ :=
    ((mul_le_mul_of_nonneg_right (card_korobovHyperbolicCross_korobovNStar_le hα0 hγ hτ hNstar₁)
      (div_nonneg hlog_nn hN1_pos.le)).trans_eq (by
        dsimp only [Nstar] at hdenom_pos ⊢; field_simp [hN1_pos.ne', hdenom_pos.ne', hτ.ne'])).trans
      (add_le_add_left (div_le_div_of_nonneg_right hlog_le hN1_pos.le) _)
  have hterm1 : 2 * (A.card : ℝ) * ((τ⁻¹ + Real.log Nstar) / ((N : ℝ) - 1)) * F ≤
      2 * (Real.log ((N : ℝ) - 1) / ((N : ℝ) - 1) + τ⁻¹) * F := by
    nlinarith [div_nonneg (sq_nonneg ‖f‖) hNs_pow_pos.le]
  have hterm2 := mul_le_mul (mul_le_mul_of_nonneg_left hlog_le zero_le_two) hshift
    (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg zero_le_two (hlog_nn.trans hlog_le))
  have halg : F + 2 * (Real.log ((N : ℝ) - 1) / ((N : ℝ) - 1) + τ⁻¹) * F +
      2 * Real.log ((N : ℝ) - 1) * F =
      F * (2 * τ⁻¹ + 1 + 2 * (N : ℝ) / ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1)) := by
    field_simp [hN1_pos.ne']; ring
  linarith
/-- Union-bound upper estimate on the squared-`L_2` failure probability of `medianLatticeAlg`. -/
theorem medianLatticeAlg_error_sq_gt_prob_le {d : ℕ} {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {N R : ℕ} (hN : Nat.Prime N) (hR : Odd R)
    {τ : ℝ} (hτ : 0 < τ) (hNstar₁ : 1 ≤ korobovNStar N τ α γ)
    (hNstar₂ : korobovNStar N τ α γ < (N : ℝ) / 2) (f : KorobovSpace d α γ) :
    (medianLatticeMeasure R N d).real {ω | ‖f‖ ^ 2 / (korobovNStar N τ α γ) ^ (2 * α) *
        (2 * τ⁻¹ + 1 + 2 * (N : ℝ) / ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1)) <
          ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2} ≤
      (1 + ((N : ℝ) - 1) / (1 + τ * Real.log (korobovNStar N τ α γ))) *
        (4 * (1 + τ) / (1 + τ * Real.log (korobovNStar N τ α γ))) ^ ⌈(R : ℝ) / 2⌉₊ := by
  let _ : Fact (Nat.Prime N) := ⟨hN⟩
  set Nstar := korobovNStar N τ α γ; set A := korobovHyperbolicCross α γ Nstar
  have hsub : {ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ) | ‖f‖ ^ 2 / Nstar ^ (2 * α) *
        (2 * τ⁻¹ + 1 + 2 * (N : ℝ) / ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1)) <
          ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2} ⊆
      ⋃ h ∈ A, {ω | 2 * (fourierErrorTol N τ f h) ^ 2 <
        ‖medianFourierEstimator N ω f h - fourierCoeffCube f h‖ ^ 2} := fun ω hω ↦ by
    by_contra hnot; simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hnot
    exact hω.not_ge (norm_toL2_sub_medianLatticeAlg_sq_le_of_forall_le hα hγ hτ hNstar₁ hNstar₂
      hnot)
  have hpow_nn : 0 ≤ (4 * (1 + τ) / (1 + τ * Real.log Nstar)) ^ ⌈(R : ℝ) / 2⌉₊ :=
    pow_nonneg (div_nonneg (by linarith)
      (by linarith [mul_nonneg hτ.le (Real.log_nonneg hNstar₁)])) _
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans <|
    (measureReal_biUnion_finset_le A _).trans <| (Finset.sum_le_sum fun h hh ↦
      medianLatticeMeasure_medianFourierEstimator_error_gt_le hα hγ hN hR hτ hNstar₁ f hh).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (card_korobovHyperbolicCross_korobovNStar_le (by linarith) hγ hτ hNstar₁) hpow_nn
/-- High-probability individual-function `L_2` error bound in terms of `korobovNStar`. -/
theorem medianLatticeAlg_error_sq_prob_ge {d : ℕ} {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {N R : ℕ} (hN : Nat.Prime N) (hR : Odd R)
    {τ δ : ℝ} (hτ : 0 < τ) (hNstar₁ : 1 ≤ korobovNStar N τ α γ)
    (hNstar₂ : korobovNStar N τ α γ < (N : ℝ) / 2)
    (hR_bound : (1 + ((N : ℝ) - 1) / (1 + τ * Real.log (korobovNStar N τ α γ))) *
      (4 * (1 + τ) / (1 + τ * Real.log (korobovNStar N τ α γ))) ^ ⌈(R : ℝ) / 2⌉₊ ≤ δ)
    (f : KorobovSpace d α γ) :
    1 - δ ≤ (medianLatticeMeasure R N d).real
        {ω | ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2 ≤
          ‖f‖ ^ 2 / (korobovNStar N τ α γ) ^ (2 * α) *
            (2 * τ⁻¹ + 1 + 2 * (N : ℝ) / ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1))} := by
  let _ : Fact (Nat.Prime N) := ⟨hN⟩
  set B := ‖f‖ ^ 2 / (korobovNStar N τ α γ) ^ (2 * α) *
    (2 * τ⁻¹ + 1 + 2 * (N : ℝ) / ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1))
  let S : Set (Fin R → (Fin d → ℕ) × (Fin d → ℝ)) :=
    {ω | ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2 ≤ B}
  have hS_meas : MeasurableSet S := measurableSet_le
    (measurable_norm_toL2_sub_medianLatticeAlg_sq N τ hα (fun j ↦ (hγ j).1) f) measurable_const
  have hcompl : (medianLatticeMeasure R N d).real Sᶜ ≤ δ := by
    rw [show Sᶜ = {ω | B < ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2} by
      ext ω; simp [S]]
    exact (medianLatticeAlg_error_sq_gt_prob_le hα hγ hN hR hτ hNstar₁ hNstar₂ f).trans hR_bound
  linarith [measureReal_add_compl_eq_one (μ := medianLatticeMeasure R N d) hS_meas]
/-- Existence of an odd repetition count `R` making the union-bound failure estimate at most `δ`
whenever `4 * (1 + τ) / (1 + τ * Real.log (korobovNStar N τ α γ)) < 1` and `0 < δ`. -/
theorem exists_odd_repetitions_of_lt_one {d N : ℕ} {α τ δ : ℝ} {γ : Fin d → ℝ}
    (hτ : 0 < τ) (hNstar : 1 ≤ korobovNStar N τ α γ)
    (hlt1 : 4 * (1 + τ) / (1 + τ * Real.log (korobovNStar N τ α γ)) < 1) (hδ : 0 < δ) :
    ∃ R : ℕ, Odd R ∧ (1 + ((N : ℝ) - 1) / (1 + τ * Real.log (korobovNStar N τ α γ))) *
        (4 * (1 + τ) / (1 + τ * Real.log (korobovNStar N τ α γ))) ^ ⌈(R : ℝ) / 2⌉₊ ≤ δ := by
  set q := 4 * (1 + τ) / (1 + τ * Real.log (korobovNStar N τ α γ))
  set C := 1 + ((N : ℝ) - 1) / (1 + τ * Real.log (korobovNStar N τ α γ))
  have hq0 : 0 ≤ q := div_nonneg (by linarith)
    (by linarith [mul_nonneg hτ.le (Real.log_nonneg hNstar)])
  have htend : Tendsto (fun m : ℕ ↦ C * q ^ (m + 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hlt1).comp (tendsto_add_atTop_nat 1))
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hδ)).exists
  refine ⟨2 * m + 1, ⟨m, rfl⟩, ?_⟩
  rw [nat_ceil_div_two_of_odd ⟨m, rfl⟩, show (2 * m + 1 + 1) / 2 = m + 1 by omega]; exact hm.le

/-! ### 5. Parameter selection sufficient conditions -/

/-- Exact identity `τ log (N - 1) - τ log P_N(τ, d, γ) = 1 + τ log N_*` for `2 ≤ N`, `0 < τ`. -/
theorem tau_mul_log_sub_eq_one_add_tau_mul_log_korobovNStar {d N : ℕ} {τ α : ℝ} {γ : Fin d → ℝ}
    (hN : 2 ≤ N) (hτ : 0 < τ) (hγ : ∀ j, 0 ≤ γ j) :
    τ * Real.log ((N : ℝ) - 1) - τ * Real.log (korobovProdFactor τ α γ (N : ℝ)) =
      1 + τ * Real.log (korobovNStar N τ α γ) := by
  rw [show τ * Real.log ((N : ℝ) - 1) - τ * Real.log (korobovProdFactor τ α γ (N : ℝ)) =
      τ * (Real.log ((N : ℝ) - 1) - Real.log (korobovProdFactor τ α γ (N : ℝ))) by ring,
    ← inv_add_log_korobovNStar (α := α) hN hτ hγ, mul_add, mul_inv_cancel₀ hτ.ne']
/-- Sufficient lower bound on `N` giving `1 ≤ korobovNStar N τ α γ` and contraction `≤ c < 1`. -/
theorem less_than_c_of_exp_bound {d N : ℕ} {τ α c : ℝ} {γ : Fin d → ℝ}
    (hτ : 0 < τ) (hγ : ∀ j, 0 ≤ γ j) (hc : c ∈ Ioo 0 1)
    (hcond : korobovProdFactor τ α γ (N : ℝ) * Real.exp ((4 * τ⁻¹ + 4) / c) + 1 ≤ (N : ℝ)) :
    1 ≤ korobovNStar N τ α γ ∧
      0 < τ * Real.log ((N : ℝ) - 1) - τ * Real.log (korobovProdFactor τ α γ (N : ℝ)) ∧
      4 * (1 + τ) / (τ * Real.log ((N : ℝ) - 1) -
        τ * Real.log (korobovProdFactor τ α γ (N : ℝ))) ≤ c ∧
      4 * (1 + τ) / (1 + τ * Real.log (korobovNStar N τ α γ)) ≤ c ∧
      4 * (1 + τ) / (1 + τ * Real.log (korobovNStar N τ α γ)) < 1 := by
  have hN1 : 1 ≤ N := by
    by_contra hlt; obtain rfl : N = 0 := by omega
    have hP0 : 0 < korobovProdFactor τ α γ (0 : ℝ) := by
      rw [korobovProdFactor_def, Real.log_zero, mul_zero, add_zero]
      exact Finset.prod_pos fun j _ ↦ by linarith [Real.rpow_nonneg (hγ j) (1 / (2 * α))]
    linarith [mul_pos hP0 (Real.exp_pos ((4 * τ⁻¹ + 4) / c))]
  have hexp_le : Real.exp (τ⁻¹) ≤ Real.exp ((4 * τ⁻¹ + 4) / c) :=
    Real.exp_le_exp.mpr ((by linarith [inv_pos.mpr hτ] : τ⁻¹ ≤ 4 * τ⁻¹ + 4).trans
      ((le_div_iff₀ hc.1).mpr (by nlinarith [hc.2, inv_pos.mpr hτ])))
  have hP_pos := korobovProdFactor_pos (α := α) hτ.le hγ (L := (N : ℝ)) (by exact_mod_cast hN1)
  have hNstar : 1 ≤ korobovNStar N τ α γ := (one_le_korobovNStar_iff hN1 hτ hγ).mpr <|
    (add_le_add_left (mul_le_mul_of_nonneg_left hexp_le hP_pos.le) 1).trans hcond
  have hN3 : 3 ≤ N := three_le_of_one_le_korobovNStar hτ hγ hNstar
  have hlog_ineq := Real.log_le_log (mul_pos hP_pos (Real.exp_pos _))
    (by linarith : korobovProdFactor τ α γ (N : ℝ) * Real.exp ((4 * τ⁻¹ + 4) / c) ≤ (N : ℝ) - 1)
  rw [Real.log_mul hP_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_ineq
  set D := τ * Real.log ((N : ℝ) - 1) - τ * Real.log (korobovProdFactor τ α γ (N : ℝ))
  have htau_diff : 4 * (1 + τ) / c ≤ D := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith : (4 * τ⁻¹ + 4) / c ≤
      Real.log ((N : ℝ) - 1) - Real.log (korobovProdFactor τ α γ (N : ℝ))) hτ.le
    dsimp only [D]
    linarith [show τ * ((4 * τ⁻¹ + 4) / c) = 4 * (1 + τ) / c by field_simp [hτ.ne', hc.1.ne']]
  have hD_pos : 0 < D := (div_pos (by positivity) hc.1).trans_le htau_diff
  have hle_c : 4 * (1 + τ) / D ≤ c :=
    (div_le_iff₀ hD_pos).mpr (((div_le_iff₀ hc.1).mp htau_diff).trans_eq (mul_comm D c))
  have hD_eq := tau_mul_log_sub_eq_one_add_tau_mul_log_korobovNStar (N := N) (α := α)
    (by omega) hτ hγ
  refine ⟨hNstar, hD_pos, hle_c, ?_, ?_⟩
  · rwa [← hD_eq]
  · rw [← hD_eq]; exact hle_c.trans_lt hc.2
/-- Sufficient condition `2 ≤ exp(τ⁻¹) P_N(τ, d, γ) → N_* < N / 2` for `1 ≤ N`. -/
theorem korobovNStar_lt_half_of_two_le_mul {d N : ℕ} {τ α : ℝ} {γ : Fin d → ℝ}
    (hN : 1 ≤ N) (h2 : 2 ≤ Real.exp (τ⁻¹) * korobovProdFactor τ α γ (N : ℝ)) :
    korobovNStar N τ α γ < (N : ℝ) / 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [korobovNStar_def]; exact (div_le_div_of_nonneg_left (by linarith) two_pos h2).trans_lt
    (by linarith)
/-- Whenever `Real.log 2 ≤ τ⁻¹` or `1 / 2 ≤ ∑_j γ_j^{1/(2α)}`, `korobovNStar N τ α γ < N / 2`. -/
theorem korobovNStar_lt_half {d N : ℕ} {τ α : ℝ} {γ : Fin d → ℝ} (hN : 2 ≤ N) (hτ : 0 < τ)
    (hγ : ∀ j, 0 ≤ γ j)
    (hcond : Real.log 2 ≤ τ⁻¹ ∨ (1 / 2 : ℝ) ≤ ∑ j : Fin d, (γ j) ^ (1 / (2 * α))) :
    korobovNStar N τ α γ < (N : ℝ) / 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  refine korobovNStar_lt_half_of_two_le_mul (by omega) ?_
  rcases hcond with hlog2 | hsum
  · nlinarith [(Real.exp_log two_pos).symm.trans_le (Real.exp_le_exp.mpr hlog2),
      one_le_korobovProdFactor (α := α) hτ.le hγ hN1]
  · have h1_log : 1 ≤ 1 + τ * Real.log (N : ℝ) := by
      linarith [mul_nonneg hτ.le (Real.log_nonneg hN1)]
    have hsum2 : (1 : ℝ) ≤ ∑ j : Fin d, 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log (N : ℝ)) :=
      (by linarith : (1 : ℝ) ≤ 2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α))).trans <|
        (by rw [Finset.mul_sum]; simp : 2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α)) =
          ∑ j : Fin d, 2 * (γ j) ^ (1 / (2 * α)) * 1).trans_le <|
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left h1_log
            (mul_nonneg zero_le_two (Real.rpow_nonneg (hγ j) _))
    nlinarith [Real.one_le_exp (inv_nonneg.mpr hτ.le),
      one_add_sum_le_korobovProdFactor (α := α) hτ.le hγ hN1]
/-- Logarithmic lower bound on odd `R` implying the union-bound failure threshold `≤ δ`. -/
theorem choose_R_first_of_choose_R_c {d N R : ℕ} {τ α c δ : ℝ} {γ : Fin d → ℝ}
    (hτ : 0 < τ) (hγ : ∀ j, 0 ≤ γ j) (hc : c ∈ Ioo 0 1) (hδ : 0 < δ) (hR : Odd R)
    (hN_cond : korobovProdFactor τ α γ (N : ℝ) * Real.exp ((4 * τ⁻¹ + 4) / c) + 1 ≤ (N : ℝ))
    (hR_cond : Real.log (1 + c * ((N : ℝ) - 1) / 4) + Real.log (δ⁻¹) ≤
      ((R : ℝ) + 1) / 2 * Real.log (c⁻¹)) :
    (1 + ((N : ℝ) - 1) / (1 + τ * Real.log (korobovNStar N τ α γ))) *
      (4 * (1 + τ) / (1 + τ * Real.log (korobovNStar N τ α γ))) ^ ⌈(R : ℝ) / 2⌉₊ ≤ δ := by
  obtain ⟨hNstar, -, -, hq_le_c, -⟩ := less_than_c_of_exp_bound hτ hγ hc hN_cond
  have hN3 : 3 ≤ N := three_le_of_one_le_korobovNStar hτ hγ hNstar
  have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ N))
  set D := 1 + τ * Real.log (korobovNStar N τ α γ)
  have hD_pos : 0 < D := by linarith [mul_nonneg hτ.le (Real.log_nonneg hNstar)]
  have hpref : 1 + ((N : ℝ) - 1) / D ≤ 1 + c * ((N : ℝ) - 1) / 4 := by
    have h4 : 4 / D ≤ c := (div_le_div_of_nonneg_right (by linarith : (4 : ℝ) ≤ 4 * (1 + τ))
      hD_pos.le).trans hq_le_c
    rw [div_eq_mul_inv] at h4 ⊢; nlinarith
  have hq0 : 0 ≤ 4 * (1 + τ) / D := div_nonneg (by linarith) hD_pos.le
  have hpow_c : c ^ ⌈(R : ℝ) / 2⌉₊ = Real.exp (((R : ℝ) + 1) / 2 * Real.log c) := by
    rw [← Real.rpow_natCast c, Real.rpow_def_of_pos hc.1, nat_ceil_div_two_of_odd hR]
    obtain ⟨m, rfl⟩ := hR; rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]; push_cast; ring_nf
  have hA_pos : 0 < 1 + c * ((N : ℝ) - 1) / 4 := by have := hc.1; positivity
  rw [Real.log_inv, Real.log_inv] at hR_cond
  refine (mul_le_mul hpref (pow_le_pow_left₀ hq0 hq_le_c _) (pow_nonneg hq0 _) hA_pos.le).trans ?_
  rw [hpow_c, ← Real.exp_log hA_pos, ← Real.exp_add, ← Real.exp_log hδ]
  exact Real.exp_le_exp.mpr (by linarith)
/-- Sufficiency of the explicit logarithmic lower bound on `R` for the `c = exp(-1)` repetition
inequality. -/
theorem choose_R_c_of_coro_lower {N R : ℕ} {δ : ℝ}
    (hR_lo : 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) - 1 ≤
      (R : ℝ)) :
    Real.log (1 + Real.exp (-1) * ((N : ℝ) - 1) / 4) + Real.log (δ⁻¹) ≤
      ((R : ℝ) + 1) / 2 * Real.log ((Real.exp (-1))⁻¹) := by
  rw [show (Real.exp (-1))⁻¹ = Real.exp 1 by rw [← Real.exp_neg, neg_neg], Real.log_exp, mul_one,
    show Real.exp (-1) * ((N : ℝ) - 1) / 4 = ((N : ℝ) - 1) / (4 * Real.exp 1) by
      rw [Real.exp_neg]; ring]; linarith
/-- Existence of an odd integer `R` in the width-`2` logarithmic repetition interval around
`2 log(1 + (N - 1) / (4 e)) + 2 log(δ⁻¹)` when `2 ≤ N` and `δ ∈ (0, 1)`. -/
theorem exists_odd_repetitions_coro {N : ℕ} {δ : ℝ} (hN : 2 ≤ N) (hδ : δ ∈ Ioo 0 1) :
    ∃ R : ℕ, Odd R ∧
      2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) - 1 ≤ (R : ℝ) ∧
      (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1 ∧
      Real.log (1 + Real.exp (-1) * ((N : ℝ) - 1) / 4) + Real.log (δ⁻¹) ≤
        ((R : ℝ) + 1) / 2 * Real.log ((Real.exp (-1))⁻¹) := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog1 : 0 ≤ Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) :=
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hN1 (by positivity)))
  have hlog2 : 0 < Real.log (δ⁻¹) := Real.log_pos ((one_lt_inv₀ hδ.1).mpr hδ.2)
  let B := 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹)
  let m : ℕ := ⌊B / 2⌋₊; have hm_le : (m : ℝ) ≤ B / 2 := Nat.floor_le (by dsimp only [B]; linarith)
  have hm_gt : B / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (B / 2)
  exact ⟨2 * m + 1, ⟨m, rfl⟩, by push_cast; linarith, by push_cast; linarith,
    choose_R_c_of_coro_lower (by push_cast; linarith)⟩

/-! ### 6. Near-optimal `L_2` convergence rate in `M = R N` -/

/-- Explicit logarithmic rate factor `C_N(τ, δ, α)` for `medianLatticeAlg` at `c = exp(-1)`. -/
@[expose] noncomputable def korobovRateConst (N : ℕ) (τ δ α : ℝ) : ℝ :=
  ((N : ℝ) / ((N : ℝ) - 1)) ^ (2 * α) *
  (2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1) ^ (2 * α) *
  (2 * τ⁻¹ + 1 + 2 * (N : ℝ) / ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1))
lemma korobovRateConst_def (N : ℕ) (τ δ α : ℝ) :
    korobovRateConst N τ δ α = ((N : ℝ) / ((N : ℝ) - 1)) ^ (2 * α) *
      (2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1) ^ (2 * α) *
      (2 * τ⁻¹ + 1 + 2 * (N : ℝ) / ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1)) := rfl
private lemma korobovRateConst_pref_nonneg {N : ℕ} {δ α : ℝ} (hN : 2 ≤ N) (hδ : δ ∈ Ioc 0 1) :
    0 ≤ ((N : ℝ) / ((N : ℝ) - 1)) ^ (2 * α) *
      (2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1) ^ (2 * α) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlog1 : 0 ≤ Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) :=
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hN1_pos.le (by positivity)))
  have hlogδ : 0 ≤ Real.log (δ⁻¹) := Real.log_nonneg ((one_le_inv₀ hδ.1).mpr hδ.2)
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) hN1_pos.le) _)
    (Real.rpow_nonneg (by linarith) _)
/-- Nonnegativity of `korobovRateConst N τ δ α` for `2 ≤ N`, `0 ≤ τ`, and `δ ∈ (0, 1]`. -/
theorem korobovRateConst_nonneg {N : ℕ} {τ δ α : ℝ} (hN : 2 ≤ N) (hτ : 0 ≤ τ)
    (hδ : δ ∈ Ioc 0 1) : 0 ≤ korobovRateConst N τ δ α := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact mul_nonneg (korobovRateConst_pref_nonneg hN hδ)
    (add_nonneg (add_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr hτ)) zero_le_one)
      (mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.log_nonneg (by linarith))))
/-- Antitonicity of `korobovRateConst N τ δ α` in `τ > 0` (`τ₁ ≤ τ₂ → C_N(τ₂) ≤ C_N(τ₁)`). -/
theorem korobovRateConst_anti_tau {N : ℕ} {τ₁ τ₂ δ α : ℝ} (hN : 2 ≤ N) (hτ₁ : 0 < τ₁)
    (hτ : τ₁ ≤ τ₂) (hδ : δ ∈ Ioc 0 1) :
    korobovRateConst N τ₂ δ α ≤ korobovRateConst N τ₁ δ α :=
  mul_le_mul_of_nonneg_left (by linarith [inv_anti₀ hτ₁ hτ]) (korobovRateConst_pref_nonneg hN hδ)
/-- Rewrite of the `korobovNStar` error bound via `M = R * N` and `korobovRateConst`. -/
theorem rate_bound_le_korobovRateConst {d N R : ℕ} {α τ δ : ℝ} {γ : Fin d → ℝ}
    (hα : 0 < α) (hγ : ∀ j, 0 ≤ γ j) (hN : 2 ≤ N) (hR : 1 ≤ R) (hτ : 0 < τ)
    (hR_hi : (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1)
    (f : KorobovSpace d α γ) :
    ‖f‖ ^ 2 / (korobovNStar N τ α γ) ^ (2 * α) *
        (2 * τ⁻¹ + 1 + 2 * (N : ℝ) / ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1)) ≤
      korobovRateConst N τ δ α * (‖f‖ ^ 2 / ((R * N : ℕ) : ℝ) ^ (2 * α)) *
        Real.exp (2 * α * τ⁻¹) * (korobovProdFactor τ α γ (N : ℝ)) ^ (2 * α) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hP_pos := korobovProdFactor_pos (α := α) hτ.le hγ (L := (N : ℝ)) (by linarith)
  have hNs_pow : (korobovNStar N τ α γ) ^ (2 * α) = ((N : ℝ) - 1) ^ (2 * α) /
      (Real.exp (2 * α * τ⁻¹) * (korobovProdFactor τ α γ (N : ℝ)) ^ (2 * α)) := by
    rw [korobovNStar_def, Real.div_rpow hN1_pos.le (mul_pos (Real.exp_pos _) hP_pos).le,
      Real.mul_rpow (Real.exp_pos _).le hP_pos.le, ← Real.exp_mul, mul_comm (τ⁻¹) (2 * α)]
  have hR_pow_le := Real.rpow_le_rpow hR_pos.le hR_hi (by positivity : 0 ≤ 2 * α)
  set Z := 2 * τ⁻¹ + 1 + 2 * (N : ℝ) / ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1)
  have hfac_nn : 0 ≤ Z := add_nonneg (add_nonneg (by positivity) zero_le_one)
    (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
  rw [korobovRateConst_def, show ‖f‖ ^ 2 / (korobovNStar N τ α γ) ^ (2 * α) * Z =
      ((N : ℝ) / ((N : ℝ) - 1)) ^ (2 * α) * (R : ℝ) ^ (2 * α) * Z *
        (‖f‖ ^ 2 / ((R * N : ℕ) : ℝ) ^ (2 * α)) *
        Real.exp (2 * α * τ⁻¹) * (korobovProdFactor τ α γ (N : ℝ)) ^ (2 * α) by
    rw [hNs_pow, Nat.cast_mul, Real.mul_rpow hR_pos.le hN_pos.le,
      Real.div_rpow hN_pos.le hN1_pos.le]
    field_simp [(Real.rpow_pos_of_pos hR_pos (2 * α)).ne',
      (Real.rpow_pos_of_pos hN_pos (2 * α)).ne', (Real.rpow_pos_of_pos hN1_pos (2 * α)).ne',
      (Real.rpow_pos_of_pos hP_pos (2 * α)).ne', (Real.exp_pos (2 * α * τ⁻¹)).ne']]
  have hrest_nn : 0 ≤ Z * (‖f‖ ^ 2 / ((R * N : ℕ) : ℝ) ^ (2 * α)) *
      Real.exp (2 * α * τ⁻¹) * (korobovProdFactor τ α γ (N : ℝ)) ^ (2 * α) :=
    mul_nonneg (mul_nonneg (mul_nonneg hfac_nn (div_nonneg (sq_nonneg _) (by positivity)))
      (Real.exp_pos _).le) (Real.rpow_nonneg hP_pos.le _)
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_pow_le
    (Real.rpow_nonneg (div_nonneg hN_pos.le hN1_pos.le) (2 * α))) hrest_nn]
/-- Parametric high-probability `L_2` error bound in `M = R * N` for given prime `N` and odd `R`. -/
theorem cor_error_bound_of_params {d : ℕ} {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {N R : ℕ} (hN : Nat.Prime N) (hR : Odd R)
    {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hNstar₂ : korobovNStar N τ α γ < (N : ℝ) / 2)
    (hN_cond : korobovProdFactor τ α γ (N : ℝ) *
      Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-1)) + 1 ≤ (N : ℝ))
    (hR_lo : 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) - 1 ≤ (R : ℝ))
    (hR_hi : (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1)
    (f : KorobovSpace d α γ) :
    1 - δ ≤ (medianLatticeMeasure R N d).real
      {ω | ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2 ≤
        korobovRateConst N τ δ α * (‖f‖ ^ 2 / ((R * N : ℕ) : ℝ) ^ (2 * α)) *
          Real.exp (2 * α * τ⁻¹) * (korobovProdFactor τ α γ (N : ℝ)) ^ (2 * α)} := by
  let _ : Fact (Nat.Prime N) := ⟨hN⟩; have hγ_nn : ∀ j, 0 ≤ γ j := fun j ↦ (hγ j).1.le
  have hc_mem : Real.exp (-1) ∈ Ioo 0 1 :=
    ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hNstar₁ := (less_than_c_of_exp_bound hτ hγ_nn hc_mem hN_cond).1
  have hR_bound := choose_R_first_of_choose_R_c hτ hγ_nn hc_mem hδ hR hN_cond
    (choose_R_c_of_coro_lower hR_lo)
  have hrate := rate_bound_le_korobovRateConst (by linarith) hγ_nn hN.two_le
    (Nat.succ_le_of_lt hR.pos) hτ hR_hi f
  exact (medianLatticeAlg_error_sq_prob_ge hα hγ hN hR hτ hNstar₁ hNstar₂ hR_bound f).trans
    (measureReal_mono (fun _ hω ↦ hω.trans hrate) (measure_ne_top _ _))
/-- Exact zero-error recovery in dimension `d = 0` for `1 ≤ N`, `0 < R`, `0 < α`, `1 ≤ N_*`. -/
theorem medianLatticeAlg_eq_toL2_of_dim_zero {N R : ℕ} {α τ : ℝ} {γ : Fin 0 → ℝ}
    (hα : 0 < α) (hN : 1 ≤ N) (hR : 0 < R) (hNstar : 1 ≤ korobovNStar N τ α γ)
    (ω : Fin R → (Fin 0 → ℕ) × (Fin 0 → ℝ)) (f : KorobovSpace 0 α γ) :
    medianLatticeAlg N τ α γ ω f = KorobovSpace.toL2 f := by
  have hsq0 : ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2 = 0 := by
    rw [norm_toL2_sub_medianLatticeAlg_sq]
    have h0A := zero_mem_korobovHyperbolicCross (γ := γ) hα (fun j ↦ Fin.elim0 j) hNstar
    have hA_eq : korobovHyperbolicCross α γ (korobovNStar N τ α γ) = {0} := by
      ext k; simp only [Finset.mem_singleton, Subsingleton.elim k 0, h0A]
    have : IsEmpty {h : Fin 0 → ℤ // h ∉ korobovHyperbolicCross α γ (korobovNStar N τ α γ)} :=
      ⟨fun u ↦ u.2 (Subsingleton.elim u.1 0 ▸ h0A)⟩
    have hf_const : ∀ x : Fin 0 → ℝ, (f : (Fin 0 → ℝ) → ℂ) x = f.coeff 0 := fun x ↦ by
      rw [KorobovSpace.apply_eq_tsum, tsum_fintype, show (Finset.univ : Finset (Fin 0 → ℤ)) = {0} by
        ext k; simp only [Finset.mem_univ, Finset.mem_singleton, Subsingleton.elim k 0],
        Finset.sum_singleton, fourierBasisFun_zero, mul_one]
    have hest : ∀ r : Fin R, latticeFourierEstimator N (ω r).1 (ω r).2 f 0 = f.coeff 0 := fun r ↦ by
      rw [latticeFourierEstimator_def]; simp_rw [hf_const]
      simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]
    rw [tsum_empty, zero_add, hA_eq, Finset.sum_singleton, medianFourierEstimator_def]
    simp_rw [hest]; rw [complexSampleMedian_const hR (f.coeff 0), sub_self, norm_zero,
      zero_pow two_ne_zero]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm
private lemma exists_prime_satisfying_less_than_c {d : ℕ} {α τ : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) (hτ : 0 < τ) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ Nat.Prime N ∧
      korobovProdFactor τ α γ (N : ℝ) * Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-1)) + 1 ≤ (N : ℝ) ∧
      (1 ≤ d → 2 ≤ korobovProdFactor τ α γ (N : ℝ)) := by
  let ε : ℝ := 1 / (2 * ((d : ℝ) + 1)); have hε : 0 < ε := by dsimp only [ε]; positivity
  let K : ℝ := (3 + 2 * τ * ε⁻¹) ^ d; let E : ℝ := Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-1))
  have hE_pos : 0 < E := Real.exp_pos _; let A : ℝ := K * E + 1
  have hA_ge1 : 1 ≤ A := le_add_of_nonneg_left (by dsimp only [K]; positivity)
  let B_dim : ℝ := if hd : 1 ≤ d then Real.exp (1 / (2 * (γ ⟨0, hd⟩) ^ (1 / (2 * α)) * τ)) else 1
  obtain ⟨N, hNM₀, hN_prime⟩ :=
    Nat.exists_infinite_primes (max N₀ (⌈max ((2 * A) ^ 2) B_dim⌉₊ + 2))
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hNM₀
  have hN_ge_max : max ((2 * A) ^ 2) B_dim ≤ (N : ℝ) := by
    have hcast : ((⌈max ((2 * A) ^ 2) B_dim⌉₊ + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_max_right N₀ _).trans hNM₀
    push_cast at hcast; linarith [Nat.le_ceil (max ((2 * A) ^ 2) B_dim)]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_prime.one_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
  refine ⟨N, hN0, hN_prime, ?_, fun hd ↦ ?_⟩
  · have hlog_pow : Real.log (N : ℝ) ≤ ε⁻¹ * (N : ℝ) ^ ε := by
      have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos ε)
      rw [Real.log_rpow hN_pos] at hlog; rw [← div_eq_inv_mul, le_div_iff₀ hε, mul_comm]; linarith
    have hone_pow : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN1 hε.le
    have hP_le : korobovProdFactor τ α γ (N : ℝ) ≤ K * Real.sqrt (N : ℝ) := by
      rw [korobovProdFactor_def, Real.sqrt_eq_rpow]
      refine ((Finset.prod_le_prod₀ (g := fun _ ↦ (3 + 2 * τ * ε⁻¹) * (N : ℝ) ^ ε)
          (fun j _ ↦ ?_) fun j _ ↦ ?_).trans_eq (c := K * (N : ℝ) ^ ((d : ℝ) * ε)) ?_).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
          (by dsimp only [K]; positivity))
      · have := Real.rpow_nonneg (hγ j).1.le (1 / (2 * α)); have := Real.log_nonneg hN1; positivity
      · have hγ1 := Real.rpow_le_one (hγ j).1.le (hγ j).2 (by positivity : 0 ≤ 1 / (2 * α))
        have h1log : 0 ≤ 1 + τ * Real.log (N : ℝ) := by
          linarith [mul_nonneg hτ.le (Real.log_nonneg hN1)]
        linarith [mul_le_of_le_one_left h1log hγ1,
          show τ * Real.log (N : ℝ) ≤ τ * ε⁻¹ * (N : ℝ) ^ ε by nlinarith [hlog_pow, hτ.le]]
      · dsimp only [K]; rw [Finset.prod_const, Finset.card_fin, mul_pow,
          ← Real.rpow_natCast ((N : ℝ) ^ ε), ← Real.rpow_mul hN_pos.le, mul_comm ε (d : ℝ)]
      · dsimp only [ε]; rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; linarith
    have hPE_le : korobovProdFactor τ α γ (N : ℝ) * E ≤ (A - 1) * Real.sqrt (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hP_le hE_pos.le; dsimp only [A]; linarith
    nlinarith [Real.le_sqrt_of_sq_le ((le_max_left _ _).trans hN_ge_max),
      Real.mul_self_sqrt hN_pos.le]
  · have hlog_ge : 1 / (2 * (γ ⟨0, hd⟩) ^ (1 / (2 * α)) * τ) ≤ Real.log (N : ℝ) := by
      simpa using Real.log_le_log (Real.exp_pos _) (by
        simpa [B_dim, hd] using (le_max_right ((2 * A) ^ 2) B_dim).trans hN_ge_max)
    set b : ℝ := 2 * (γ ⟨0, hd⟩) ^ (1 / (2 * α))
    have hb_pos : 0 < b := mul_pos two_pos (Real.rpow_pos_of_pos (hγ ⟨0, hd⟩).1 _)
    have hsingle := Finset.single_le_sum
      (f := fun j : Fin d ↦ 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log (N : ℝ)))
      (fun j _ ↦ mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (hγ j).1.le _))
        (by linarith [mul_nonneg hτ.le (Real.log_nonneg hN1)])) (Finset.mem_univ ⟨0, hd⟩)
    linarith [(div_le_iff₀ (mul_pos hb_pos hτ)).mp hlog_ge,
      one_add_sum_le_korobovProdFactor (α := α) hτ.le (fun j ↦ (hγ j).1.le) hN1]
/-- Existence of arbitrarily large prime `N` and odd `R` achieving the `O((R * N)^{-2α})` squared
`L_2` error bound. -/
theorem exists_prime_odd_medianLatticeAlg_error_bound {d : ℕ} {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {τ δ : ℝ} (hτ : 0 < τ) (hδ : δ ∈ Ioo 0 1) :
    ∀ N₀ : ℕ, ∃ N R : ℕ, N₀ ≤ N ∧ Nat.Prime N ∧ Odd R ∧ 1 ≤ korobovNStar N τ α γ ∧
      (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1 ∧
      ∀ f : KorobovSpace d α γ,
        1 - δ ≤ (medianLatticeMeasure R N d).real
          {ω | ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2 ≤
            korobovRateConst N τ δ α * (‖f‖ ^ 2 / ((R * N : ℕ) : ℝ) ^ (2 * α)) *
              Real.exp (2 * α * τ⁻¹) * (korobovProdFactor τ α γ (N : ℝ)) ^ (2 * α)} := by
  intro N₀
  have hα0 : 0 < α := by linarith
  obtain ⟨N, hN0, hN_prime, hN_cond, hN_dim⟩ :=
    exists_prime_satisfying_less_than_c hα0 hγ hτ N₀
  obtain ⟨R, hR_odd, hR_lo, hR_hi, _⟩ := exists_odd_repetitions_coro hN_prime.two_le hδ
  have hc_mem : Real.exp (-1) ∈ Ioo 0 1 :=
    ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hNstar₁ : 1 ≤ korobovNStar N τ α γ :=
    (less_than_c_of_exp_bound hτ (fun j ↦ (hγ j).1.le) hc_mem hN_cond).1
  refine ⟨N, R, hN0, hN_prime, hR_odd, hNstar₁, hR_hi, fun f ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let _ : Fact (Nat.Prime N) := ⟨hN_prime⟩
    have hrhs_nn := mul_nonneg (mul_nonneg (mul_nonneg
      (korobovRateConst_nonneg (α := α) hN_prime.two_le hτ.le ⟨hδ.1, hδ.2.le⟩)
      (div_nonneg (sq_nonneg ‖f‖) (by positivity : (0 : ℝ) ≤ ((R * N : ℕ) : ℝ) ^ (2 * α))))
      (Real.exp_pos (2 * α * τ⁻¹)).le)
      (Real.rpow_nonneg (korobovProdFactor_pos (α := α) hτ.le (fun j ↦ (hγ j).1.le)
        (L := (N : ℝ)) (by exact_mod_cast hN_prime.one_le)).le (2 * α))
    refine (by simp [Measure.real]; linarith [hδ.1] :
        1 - δ ≤ (medianLatticeMeasure R N 0).real univ).trans
      (measureReal_mono (fun ω _ ↦ ?_) (measure_ne_top _ _))
    simp only [mem_ofPred_eq]
    rw [medianLatticeAlg_eq_toL2_of_dim_zero hα0 hN_prime.one_le hR_odd.pos hNstar₁ ω f,
      sub_self, norm_zero, zero_pow two_ne_zero]; exact hrhs_nn
  · exact cor_error_bound_of_params hα hγ hN_prime hR_odd hτ hδ.1
      (korobovNStar_lt_half_of_two_le_mul hN_prime.one_le
        (by nlinarith [hN_dim hd, Real.one_le_exp (inv_nonneg.mpr hτ.le)])) hN_cond hR_lo hR_hi f
/-- Deduction of `IsEpsDeltaApprox` on the unit ball from an individual-function `L_2` bound. -/
theorem isEpsDeltaApprox_of_medianLatticeAlg_error_bound {d N R : ℕ} {α τ δ : ℝ}
    (hα : 1 / 2 < α) {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) (hN : Nat.Prime N)
    (hR : Odd R) (hτ : 0 < τ) (hδ : δ ∈ Ioo 0 1)
    (herr : ∀ f : KorobovSpace d α γ, 1 - δ ≤ (medianLatticeMeasure R N d).real
      {ω | ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2 ≤
        korobovRateConst N τ δ α * (‖f‖ ^ 2 / ((R * N : ℕ) : ℝ) ^ (2 * α)) *
          Real.exp (2 * α * τ⁻¹) * (korobovProdFactor τ α γ (N : ℝ)) ^ (2 * α)}) :
    IsEpsDeltaApprox α γ (medianLatticeMeasure R N d) (medianLatticeAlg N τ α γ)
      (Real.sqrt (korobovRateConst N τ δ α) * Real.exp (α * τ⁻¹) *
        (korobovProdFactor τ α γ (N : ℝ)) ^ α / ((R * N : ℕ) : ℝ) ^ α) δ := by
  let _ : Fact (Nat.Prime N) := ⟨hN⟩
  set ε : ℝ := Real.sqrt (korobovRateConst N τ δ α) * Real.exp (α * τ⁻¹) *
    (korobovProdFactor τ α γ (N : ℝ)) ^ α / ((R * N : ℕ) : ℝ) ^ α
  have hC_nn := korobovRateConst_nonneg (α := α) hN.two_le hτ.le ⟨hδ.1, hδ.2.le⟩
  have hP_pos := korobovProdFactor_pos (α := α) hτ.le (fun j ↦ (hγ j).1.le) (L := (N : ℝ))
    (by exact_mod_cast hN.one_le)
  have hM_pos : (0 : ℝ) < ((R * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hR.pos hN.pos
  have hrpow_sq : ∀ x : ℝ, 0 ≤ x → (x ^ α) ^ 2 = x ^ (2 * α) := fun x hx ↦ by
    rw [← Real.rpow_natCast (x ^ α), ← Real.rpow_mul hx]; congr 1; push_cast; ring
  have hε_nn : 0 ≤ ε := div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.exp_pos _).le) (Real.rpow_nonneg hP_pos.le _)) (Real.rpow_nonneg hM_pos.le _)
  have hε_sq : ε ^ 2 = korobovRateConst N τ δ α * (1 / ((R * N : ℕ) : ℝ) ^ (2 * α)) *
      Real.exp (2 * α * τ⁻¹) * (korobovProdFactor τ α γ (N : ℝ)) ^ (2 * α) := by
    dsimp only [ε]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hC_nn, hrpow_sq _ hP_pos.le,
      hrpow_sq _ hM_pos.le, show (Real.exp (α * τ⁻¹)) ^ 2 = Real.exp (2 * α * τ⁻¹) by
        rw [sq, ← Real.exp_add]; congr 1; ring]; ring
  refine isEpsDeltaApprox_of_forall_sq hε_nn fun f hf ↦ ?_
  set B := korobovRateConst N τ δ α * (‖f‖ ^ 2 / ((R * N : ℕ) : ℝ) ^ (2 * α)) *
    Real.exp (2 * α * τ⁻¹) * (korobovProdFactor τ α γ (N : ℝ)) ^ (2 * α)
  have hbound_le : B ≤ ε ^ 2 := by
    rw [hε_sq]; dsimp only [B]
    have hrest_nn := mul_nonneg (mul_nonneg hC_nn (Real.exp_pos (2 * α * τ⁻¹)).le)
      (Real.rpow_nonneg hP_pos.le (2 * α))
    linarith [mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by nlinarith [norm_nonneg f] : ‖f‖ ^ 2 ≤ 1)
        (Real.rpow_nonneg hM_pos.le (2 * α))) hrest_nn]
  let S : Set (Fin R → (Fin d → ℕ) × (Fin d → ℝ)) :=
    {ω | ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2 ≤ B}
  have hS_meas : MeasurableSet S := measurableSet_le
    (measurable_norm_toL2_sub_medianLatticeAlg_sq N τ hα (fun j ↦ (hγ j).1) f) measurable_const
  refine (measureReal_mono (s₂ := Sᶜ) (fun ω hω ↦ not_le.mpr (hbound_le.trans_lt hω))
    (measure_ne_top _ _)).trans ?_
  linarith [herr f, measureReal_add_compl_eq_one (μ := medianLatticeMeasure R N d) hS_meas]
/-- Existence of arbitrarily large prime `N` and odd `R` satisfying `IsEpsDeltaApprox` at rate
`O((R * N)^{-α})`. -/
theorem exists_prime_odd_isEpsDeltaApprox {d : ℕ} {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {τ δ : ℝ} (hτ : 0 < τ) (hδ : δ ∈ Ioo 0 1) :
    ∀ N₀ : ℕ, ∃ N R : ℕ, N₀ ≤ N ∧ Nat.Prime N ∧ Odd R ∧ 1 ≤ korobovNStar N τ α γ ∧
      (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1 ∧
      IsEpsDeltaApprox α γ (medianLatticeMeasure R N d) (medianLatticeAlg N τ α γ)
        (Real.sqrt (korobovRateConst N τ δ α) * Real.exp (α * τ⁻¹) *
          (korobovProdFactor τ α γ (N : ℝ)) ^ α / ((R * N : ℕ) : ℝ) ^ α) δ := by
  intro N₀
  obtain ⟨N, R, hN0, hN, hR, hNstar₁, hR_hi, herr⟩ :=
    exists_prime_odd_medianLatticeAlg_error_bound hα hγ hτ hδ N₀
  exact ⟨N, R, hN0, hN, hR, hNstar₁, hR_hi,
    isEpsDeltaApprox_of_medianLatticeAlg_error_bound hα hγ hN hR hτ hδ herr⟩
end Papers.arxiv_2501_15331
