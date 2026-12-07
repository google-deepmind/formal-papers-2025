module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Askin Altinoklu, Leila Musavian,
"Lorentzian-Constrained Holographic Beamforming Optimization in Multi-user Networks with
Dynamic Metasurface Antennas", arXiv:2505.08356 (v2), https://arxiv.org/abs/2505.08356
(DOI: 10.1109/TWC.2026.3651852; IEEE Trans. Wireless Communication., vol. 25,
pp. 10225-10240, 2026). Original paper copyright (c) 2025 Askin Altinoklu, Leila Musavian,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2505_08356.AlternatingOptimization

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Algorithm 1 Step 11 Counterexample and Strict Power Reduction Witness

This module formalizes the compiling execution-trace counterexample to Algorithm 1 Step 11
(`\label{alg:proposed_algorithm}`, `main.tex:324`) and a strict transmit-power reduction witness
for `aoRun` from `Papers/arxiv_2505_08356/AlternatingOptimization.lean`:

* `Papers.arxiv_2505_08356.aoStepPaper_incumbent_counterexample`: concrete `2 × 2`, `1`-user
  DMA trace (`6/7 → 1/2 → 6/7 → 3/4`) where the verbatim consecutive-iterate check
  $P_{\mathrm{Tx}}^{(t)} \le P_{\mathrm{Tx}}^{(t-1)}$ in `aoRunPaper` overwrites the strictly
  better incumbent `1/2` with `3/4`, whereas the repaired incumbent check
  $P_{\mathrm{Tx}}^{(t)} \le P_{\mathrm{Tx}}^{(f)}$ in `aoRun` preserves `1/2`.
* `Papers.arxiv_2505_08356.exists_ao_strict_power_reduction_fin_two`: concrete `2 × 2` DMA
  witness where `aoRun` achieves strict incumbent power reduction `0 < pBest(1) < pBest(0)` while
  preserving joint SINR and Lorentzian feasibility at every step.
-/

public section

open scoped BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2505_08356

private lemma ao_ce_substage1_analysis
    (γ : Fin 1 → Fin 2 × Fin 2 → ℂ) (σ δ : Fin 1 → ℝ)
    (hγ : γ = fun _ p ↦ if p.2 = 0 then (1 : ℂ) else 0)
    (hσ_eq : σ = fun _ ↦ 1) (hδ_eq : δ = fun _ ↦ 1)
    (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (q : Fin 2 → Fin 2 → ℂ) (hq00 : q 0 0 = Complex.I) (hq10 : q 1 0 = Complex.I) :
    ∃ (hFeas₁ : ∃ W₀, IsSubstage1SdpFeasible γ 1 (dmaWeightMatrix q) W₀ σ δ),
      let w := substage1Precoder γ 1 (dmaWeightMatrix q) σ δ hσ hδ hFeas₁
      let a₀ := 1 + Complex.normSq (q 0 1)
      let a₁ := 1 + Complex.normSq (q 1 1)
      totalTransmitPower 1 (dmaWeightMatrix q) w = a₀ * a₁ / (a₀ + a₁) ∧
      w 0 0 ≠ 0 ∧ w 0 1 ≠ 0 ∧
      a₀ ^ 2 * Complex.normSq (w 0 0) = a₁ ^ 2 * Complex.normSq (w 0 1) := by
  let a₀ : ℝ := 1 + Complex.normSq (q 0 1)
  let a₁ : ℝ := 1 + Complex.normSq (q 1 1)
  have ha₀ : 1 ≤ a₀ := le_add_of_nonneg_right (Complex.normSq_nonneg _)
  have ha₁ : 1 ≤ a₁ := le_add_of_nonneg_right (Complex.normSq_nonneg _)
  let S : ℝ := 1 / a₀ + 1 / a₁
  have hS_pos : 0 < S := by positivity
  have hS_eq : S = (a₀ + a₁) / (a₀ * a₁) := by dsimp [S]; field_simp; ring
  let wCand : Fin 1 → Fin 2 → ℂ :=
    fun _ i ↦ -Complex.I * (((if i = 0 then 1 / (a₀ * S) else 1 / (a₁ * S) : ℝ) : ℂ))
  have herase : (Finset.univ.erase (0 : Fin 1) : Finset (Fin 1)) = ∅ := by decide
  have hinner_w : ∀ w' : Fin 1 → Fin 2 → ℂ,
      channelInner (γ 0) (apertureVec 1 (dmaWeightMatrix q) (w' 0)) =
        Complex.I * w' 0 0 + Complex.I * w' 0 1 := fun w' ↦ by
    rw [apertureVec_def, Matrix.one_mul, channelInner_def]
    simp only [hγ, mulVec_dmaWeightMatrix, Fintype.sum_prod_type, Fin.sum_univ_two,
      ↓reduceIte, one_ne_zero, star_one, one_mul, star_zero, zero_mul, add_zero, hq00, hq10]
  have hpow_w : ∀ w' : Fin 1 → Fin 2 → ℂ,
      totalTransmitPower 1 (dmaWeightMatrix q) w' =
        a₀ * Complex.normSq (w' 0 0) + a₁ * Complex.normSq (w' 0 1) := fun w' ↦ by
    rw [totalTransmitPower_def, Fin.sum_univ_one, vecNormSq_def, apertureVec_def, Matrix.one_mul]
    simp only [mulVec_dmaWeightMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, hq00, hq10,
      Complex.normSq_mul, Complex.normSq_I, one_mul]
    dsimp [a₀, a₁]; ring
  have hSinr_cand : SatisfiesSinrConstraint γ 1 (dmaWeightMatrix q) wCand σ δ := by
    rw [satisfiesSinrConstraint_iff]; intro k; fin_cases k
    change δ 0 ≤ userSinr (γ 0) 1 (dmaWeightMatrix q) wCand (σ 0) 0
    rw [userSinr_def, interferencePower_def, herase, Finset.sum_empty, zero_add, hσ_eq, hδ_eq,
      one_pow, div_one, receivedBeamPower_def, hinner_w]
    have hc_eq : Complex.I * wCand 0 0 + Complex.I * wCand 0 1 = 1 := by
      simp only [wCand, ↓reduceIte, one_ne_zero]
      have h1 : Complex.I * (-Complex.I * (((1 / (a₀ * S) : ℝ) : ℂ))) +
          Complex.I * (-Complex.I * (((1 / (a₁ * S) : ℝ) : ℂ))) =
          (Complex.I * (-Complex.I)) *
            (((1 / (a₀ * S) + 1 / (a₁ * S) : ℝ) : ℂ)) := by push_cast; ring
      rw [h1, show Complex.I * (-Complex.I) = 1 by simp, one_mul]
      have hr : 1 / (a₀ * S) + 1 / (a₁ * S) = 1 := by
        dsimp [S]; field_simp [show a₀ ≠ 0 by linarith, show a₁ ≠ 0 by linarith, hS_pos.ne']
      rw [hr, Complex.ofReal_one]
    rw [hc_eq, Complex.normSq_one]
  have hP_cand : totalTransmitPower 1 (dmaWeightMatrix q) wCand = 1 / S := by
    rw [hpow_w]
    simp only [wCand, ↓reduceIte, one_ne_zero, Complex.normSq_mul, Complex.normSq_neg,
      Complex.normSq_I, one_mul, Complex.normSq_ofReal]
    field_simp [show a₀ ≠ 0 by linarith, show a₁ ≠ 0 by linarith, hS_pos.ne']
    dsimp [S]; field_simp [show a₀ ≠ 0 by linarith, show a₁ ≠ 0 by linarith]
  have hFeas₁ : ∃ W₀, IsSubstage1SdpFeasible γ 1 (dmaWeightMatrix q) W₀ σ δ :=
    ⟨fun m ↦ vecOuter (wCand m),
      (isSubstage1SdpFeasible_vecOuter_iff γ 1 (dmaWeightMatrix q) wCand hσ δ).mpr hSinr_cand⟩
  refine ⟨hFeas₁, ?_⟩
  let w := substage1Precoder γ 1 (dmaWeightMatrix q) σ δ hσ hδ hFeas₁
  obtain ⟨hw_sinr, _, hw_min⟩ := substage1Precoder_spec γ 1 (dmaWeightMatrix q) σ δ hσ hδ hFeas₁
  have hw_le : totalTransmitPower 1 (dmaWeightMatrix q) w ≤ 1 / S :=
    (hw_min wCand hSinr_cand).trans_eq hP_cand
  let c : ℂ := Complex.I * w 0 0 + Complex.I * w 0 1
  have hc_ge : 1 ≤ Complex.normSq c := by
    have hk := (satisfiesSinrConstraint_iff ..).mp hw_sinr 0
    rw [userSinr_def, interferencePower_def, herase, Finset.sum_empty, zero_add,
      receivedBeamPower_def, hinner_w] at hk
    have hσ0 : σ 0 = 1 := congrFun hσ_eq 0
    have hδ0 : δ 0 = 1 := congrFun hδ_eq 0
    rw [hσ0, hδ0, one_pow, div_one] at hk
    exact hk
  let d₀ : ℂ := w 0 0 + Complex.I * (c / ((S * a₀ : ℝ) : ℂ))
  let d₁ : ℂ := w 0 1 + Complex.I * (c / ((S * a₁ : ℝ) : ℂ))
  have hproj : a₀ * Complex.normSq d₀ + a₁ * Complex.normSq d₁ =
      totalTransmitPower 1 (dmaWeightMatrix q) w - Complex.normSq c / S := by
    have ha₀0 : a₀ ≠ 0 := by linarith
    have ha₁0 : a₁ ≠ 0 := by linarith
    have hS0 : S ≠ 0 := hS_pos.ne'
    have hd_expand : ∀ (z : ℂ) (a : ℝ), a ≠ 0 →
        a * Complex.normSq (z + Complex.I * (c / ((S * a : ℝ) : ℂ))) =
          a * Complex.normSq z -
            2 * (Complex.I * z * star c).re / S + Complex.normSq c / (S ^ 2 * a) := fun z a ha ↦ by
      have haS : (S * a : ℝ) ≠ 0 := mul_ne_zero hS0 ha
      have hdiv : Complex.I * (c / ((S * a : ℝ) : ℂ)) =
          (((1 / (S * a) : ℝ) : ℂ)) * (Complex.I * c) := by push_cast; ring
      rw [hdiv]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      field_simp [ha, hS0, haS]; ring
    rw [hd_expand (w 0 0) a₀ ha₀0, hd_expand (w 0 1) a₁ ha₁0, hpow_w]
    have hcre : (Complex.I * w 0 0 * star c).re + (Complex.I * w 0 1 * star c).re =
        Complex.normSq c := by
      rw [← Complex.add_re, ← add_mul]
      change (c * star c).re = Complex.normSq c
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hS_id : 1 / (S ^ 2 * a₀) + 1 / (S ^ 2 * a₁) = 1 / S := by
      dsimp [S]; field_simp [ha₀0, ha₁0, hS0]
    have hdiv_s : 2 * (Complex.I * w 0 0 * star c).re / S +
        2 * (Complex.I * w 0 1 * star c).re / S = 2 * Complex.normSq c / S := by
      rw [← add_div, ← mul_add, hcre]
    have hdiv_s2 : Complex.normSq c / (S ^ 2 * a₀) + Complex.normSq c / (S ^ 2 * a₁) =
        Complex.normSq c / S := by
      rw [← mul_one_div (Complex.normSq c), ← mul_one_div (Complex.normSq c), ← mul_add,
        hS_id, mul_one_div]
    linarith [show 2 * Complex.normSq c / S = 2 * (Complex.normSq c / S) by ring]
  have hd₀_nonneg : 0 ≤ a₀ * Complex.normSq d₀ := mul_nonneg (by linarith) (Complex.normSq_nonneg _)
  have hd₁_nonneg : 0 ≤ a₁ * Complex.normSq d₁ := mul_nonneg (by linarith) (Complex.normSq_nonneg _)
  have hc_div : 1 / S ≤ Complex.normSq c / S := div_le_div_of_nonneg_right hc_ge hS_pos.le
  have hP_eq : totalTransmitPower 1 (dmaWeightMatrix q) w = a₀ * a₁ / (a₀ + a₁) := by
    have hinv : 1 / S = a₀ * a₁ / (a₀ + a₁) := by rw [hS_eq, one_div_div]
    linarith
  have hd₀0 : d₀ = 0 := Complex.normSq_eq_zero.mp <|
    le_antisymm (by nlinarith) (Complex.normSq_nonneg _)
  have hd₁0 : d₁ = 0 := Complex.normSq_eq_zero.mp <|
    le_antisymm (by nlinarith) (Complex.normSq_nonneg _)
  have hc_eq1 : Complex.normSq c = 1 := by
    have : Complex.normSq c / S = 1 / S := by linarith
    exact (div_left_inj₀ hS_pos.ne').mp this
  have hw0_eq : w 0 0 = -Complex.I * (c / ((S * a₀ : ℝ) : ℂ)) := by
    rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hd₀0
  have hw1_eq : w 0 1 = -Complex.I * (c / ((S * a₁ : ℝ) : ℂ)) := by
    rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hd₁0
  have hnsq0 : Complex.normSq (w 0 0) = 1 / (S * a₀) ^ 2 := by
    rw [hw0_eq, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, one_mul,
      Complex.normSq_div, Complex.normSq_ofReal, ← sq, hc_eq1]
  have hnsq1 : Complex.normSq (w 0 1) = 1 / (S * a₁) ^ 2 := by
    rw [hw1_eq, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, one_mul,
      Complex.normSq_div, Complex.normSq_ofReal, ← sq, hc_eq1]
  have hw0_ne : w 0 0 ≠ 0 := fun hz ↦ by
    rw [hz, Complex.normSq_zero] at hnsq0
    linarith [show (0 : ℝ) < 1 / (S * a₀) ^ 2 by positivity]
  have hw1_ne : w 0 1 ≠ 0 := fun hz ↦ by
    rw [hz, Complex.normSq_zero] at hnsq1
    linarith [show (0 : ℝ) < 1 / (S * a₁) ^ 2 by positivity]
  have hratio : a₀ ^ 2 * Complex.normSq (w 0 0) = a₁ ^ 2 * Complex.normSq (w 0 1) := by
    rw [hnsq0, hnsq1]
    field_simp [show a₀ ≠ 0 by linarith, show a₁ ≠ 0 by linarith, hS_pos.ne']
  exact ⟨hP_eq, hw0_ne, hw1_ne, hratio⟩

private lemma ao_ce_substage2_analysis
    (γ : Fin 1 → Fin 2 × Fin 2 → ℂ) (w : Fin 1 → Fin 2 → ℂ) (σ δ : Fin 1 → ℝ)
    (hγ : γ = fun _ p ↦ if p.2 = 0 then (1 : ℂ) else 0)
    (hσ_eq : σ = fun _ ↦ 1) (hδ_eq : δ = fun _ ↦ 1)
    (hw0 : w 0 0 ≠ 0) (hw1 : w 0 1 ≠ 0) :
    ∃ (hFeas₂ : ∃ QTilde₀, IsSubstage2SdpFeasible γ 1 w QTilde₀ σ δ),
      let qStar := substage2IdealDmaWeights γ 1 w σ δ hFeas₂
      0 < Complex.normSq (qStar (0, 0)) ∧ 0 < Complex.normSq (qStar (1, 0)) ∧
      Complex.normSq (w 0 0) * Complex.normSq (qStar (0, 0)) =
        Complex.normSq (w 0 1) * Complex.normSq (qStar (1, 0)) := by
  let qCand : Fin 2 × Fin 2 → ℂ := fun p ↦
    match p with
    | (0, 0) => (1 / 2 : ℂ) * (w 0 0)⁻¹
    | (1, 0) => (1 / 2 : ℂ) * (w 0 1)⁻¹
    | _ => 0
  have herase : (Finset.univ.erase (0 : Fin 1) : Finset (Fin 1)) = ∅ := by decide
  have hFeas_cand : IsSubstage2SdpFeasible γ 1 w (vecOuter qCand) σ δ := by
    rw [isSubstage2SdpFeasible_iff]
    refine ⟨fun k ↦ ?_, posSemidef_vecOuter qCand⟩
    fin_cases k
    change 0 ≤ substage2SinrMargin (γ 0) 1 w (vecOuter qCand) (σ 0) (δ 0) 0
    have hvec : vecOuter qCand = vecOuter (activeDmaVec (unflattenDmaVec qCand)) := by
      rw [activeDmaVec_unflatten]
    rw [hvec, substage2SinrMargin_vecOuter, interferencePower_def, herase, Finset.sum_empty,
      hσ_eq, hδ_eq, one_pow, mul_zero, sub_zero, mul_one, receivedBeamPower_def]
    have hinner : channelInner (γ 0) (apertureVec 1 (dmaWeightMatrix (unflattenDmaVec qCand))
        (w 0)) = 1 := by
      rw [apertureVec_def, Matrix.one_mul, channelInner_def]
      simp only [hγ, mulVec_dmaWeightMatrix, unflattenDmaVec_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, ↓reduceIte, one_ne_zero, star_one, one_mul, star_zero, zero_mul,
        add_zero, qCand]
      have h1 : (1 / 2 : ℂ) * (w 0 0)⁻¹ * w 0 0 = 1 / 2 := by field_simp [hw0]
      have h2 : (1 / 2 : ℂ) * (w 0 1)⁻¹ * w 0 1 = 1 / 2 := by field_simp [hw1]
      rw [h1, h2]; norm_num
    rw [hinner, Complex.normSq_one]; norm_num
  have hObj_cand : substage2SdpObjective 1 w (vecOuter qCand) = 1 / 2 := by
    rw [show vecOuter qCand = vecOuter (activeDmaVec (unflattenDmaVec qCand)) by
        rw [activeDmaVec_unflatten],
      substage2SdpObjective_vecOuter, totalTransmitPower_def, Fin.sum_univ_one, vecNormSq_def,
      apertureVec_def, Matrix.one_mul]
    simp only [mulVec_dmaWeightMatrix, unflattenDmaVec_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, qCand, zero_mul, Complex.normSq_zero, add_zero, Complex.normSq_mul,
      Complex.normSq_inv]
    have hns0 : Complex.normSq (w 0 0) ≠ 0 := (Complex.normSq_pos.mpr hw0).ne'
    have hns1 : Complex.normSq (w 0 1) ≠ 0 := (Complex.normSq_pos.mpr hw1).ne'
    have hhalf : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by norm_num [Complex.normSq_apply]
    rw [hhalf]
    field_simp [hns0, hns1]; norm_num
  have hFeas₂ : ∃ QTilde₀, IsSubstage2SdpFeasible γ 1 w QTilde₀ σ δ :=
    ⟨vecOuter qCand, hFeas_cand⟩
  refine ⟨hFeas₂, ?_⟩
  let hOpt := exists_substage2_sdp_optimal γ 1 w hFeas₂.choose σ δ hFeas₂.choose_spec
  let QTilde := hOpt.choose
  have hFeasStar : IsSubstage2SdpFeasible γ 1 w QTilde σ δ := hOpt.choose_spec.1
  have hMinStar : substage2SdpObjective 1 w QTilde ≤ 1 / 2 :=
    (hOpt.choose_spec.2 (vecOuter qCand) hFeas_cand).trans_eq hObj_cand
  have hPSD : QTilde.PosSemidef := ((isSubstage2SdpFeasible_iff ..).mp hFeasStar).2
  rw [substage2IdealDmaWeights_def]; dsimp only
  change 0 < Complex.normSq (dominantEigenVec hPSD (0, 0)) ∧
    0 < Complex.normSq (dominantEigenVec hPSD (1, 0)) ∧
    Complex.normSq (w 0 0) * Complex.normSq (dominantEigenVec hPSD (0, 0)) =
      Complex.normSq (w 0 1) * Complex.normSq (dominantEigenVec hPSD (1, 0))
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := hPSD.1.eigenvectorUnitary
  let v : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℂ := fun k p ↦
    ((Real.sqrt (hPSD.1.eigenvalues k) : ℝ) : ℂ) * U p k
  have hQ_eig : ∀ p q : Fin 2 × Fin 2, QTilde p q = ∑ k, v k p * star (v k q) := fun p q ↦ by
    rw [hPSD.1.apply_eq_sum_eigenvalues p q]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq : ((Real.sqrt (hPSD.1.eigenvalues k) : ℝ) : ℂ) *
        ((Real.sqrt (hPSD.1.eigenvalues k) : ℝ) : ℂ) = (hPSD.1.eigenvalues k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hPSD.eigenvalues_nonneg k)]
    simp only [v, U, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hmul :
        ((Real.sqrt (hPSD.1.eigenvalues k) : ℝ) : ℂ) *
            ((Real.sqrt (hPSD.1.eigenvalues k) : ℝ) : ℂ) *
            (hPSD.1.eigenvectorUnitary : Matrix _ _ ℂ) p k *
            (starRingEnd ℂ) ((hPSD.1.eigenvectorUnitary : Matrix _ _ ℂ) q k) =
          ((Real.sqrt (hPSD.1.eigenvalues k) : ℝ) : ℂ) *
            (hPSD.1.eigenvectorUnitary : Matrix _ _ ℂ) p k *
            (((Real.sqrt (hPSD.1.eigenvalues k) : ℝ) : ℂ) *
              (starRingEnd ℂ) ((hPSD.1.eigenvectorUnitary : Matrix _ _ ℂ) q k)) := by
      ring
    refine Eq.trans ?_ hmul
    rw [hsq]
    rfl
  have hB_diag : ∀ r₁ r₂ : Fin 2 × Fin 2,
      reducedWeightMatrixB 1 (w 0) r₁ r₂ =
        if r₁ = r₂ then ((Complex.normSq (w 0 r₁.1) : ℝ) : ℂ) else 0 := fun r₁ r₂ ↦ by
    rw [reducedWeightMatrixB_def, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, reducedWeightMatrixA_apply, star_star]
    by_cases hrr : r₁ = r₂
    · subst hrr
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single r₁]
      · simp only [Matrix.one_apply_eq, mul_one, Complex.star_def]
        rw [mul_comm, Complex.mul_conj]
      · intro c _ hcr; simp [Matrix.one_apply_ne hcr]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ r₁))
    · simp only [hrr, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc1 : c = r₁
      · subst hc1; simp [Matrix.one_apply_ne hrr]
      · simp [Matrix.one_apply_ne hc1]
  have hObj_eq : substage2SdpObjective 1 w QTilde =
      ∑ k : Fin 2 × Fin 2,
        (Complex.normSq (w 0 0) * (Complex.normSq (v k (0, 0)) + Complex.normSq (v k (0, 1))) +
         Complex.normSq (w 0 1) * (Complex.normSq (v k (1, 0)) + Complex.normSq (v k (1, 1)))) := by
    rw [substage2SdpObjective_def, Fin.sum_univ_one]
    have htr : (Matrix.trace (reducedWeightMatrixB 1 (w 0) * QTilde)).re =
        ∑ p : Fin 2 × Fin 2, Complex.normSq (w 0 p.1) * (QTilde p p).re := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single p]
      · simp only [hB_diag p p, ↓reduceIte, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      · intro q _ hqp
        simp only [hB_diag p q, hqp.symm, ↓reduceIte, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ p))
    rw [htr]
    have hdiag_re : ∀ p : Fin 2 × Fin 2, (QTilde p p).re = ∑ k, Complex.normSq (v k p) := fun p ↦ by
      rw [hQ_eig p p, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hdiag_re, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  let ce : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.2 = 0 then w 0 p.1 else 0
  have hC_vec : reducedChannelVecC (γ 0) 1 (w 0) = star ce := by
    ext r
    rw [reducedChannelVecC_def, Matrix.mulVec, dotProduct, Finset.sum_eq_single r]
    · by_cases hr : r.2 = 0 <;> simp [hγ, ce, hr]
    · intro c _ hcr; simp [reducedWeightMatrixA_apply, Matrix.one_apply_ne hcr]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ r))
  have hSinr_eq : (Matrix.trace (reducedChannelMatrixC (γ 0) 1 (w 0) * QTilde)).re =
      ∑ k : Fin 2 × Fin 2, Complex.normSq (w 0 0 * v k (0, 0) + w 0 1 * v k (1, 0)) := by
    rw [reducedChannelMatrixC_def, hC_vec, Matrix.trace]
    have hsum_pq : (∑ p : Fin 2 × Fin 2, (vecOuter (star ce) * QTilde).diag p) =
        ∑ k : Fin 2 × Fin 2,
          (∑ q : Fin 2 × Fin 2, ce q * v k q) * star (∑ p : Fin 2 × Fin 2, ce p * v k p) := by
      calc
        (∑ p : Fin 2 × Fin 2, (vecOuter (star ce) * QTilde).diag p)
            = ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
                (star (ce p) * ce q) * (∑ k, v k q * star (v k p)) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Matrix.diag_apply, Matrix.mul_apply]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [vecOuter_apply, Pi.star_apply, Pi.star_apply, star_star, hQ_eig q p]
        _ = ∑ k : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, ∑ p : Fin 2 × Fin 2,
                (ce q * v k q) * star (ce p * v k p) := by
              have hinner : ∀ p q : Fin 2 × Fin 2,
                  (star (ce p) * ce q) * (∑ k, v k q * star (v k p)) =
                    ∑ k : Fin 2 × Fin 2, (ce q * v k q) * star (ce p * v k p) := fun p q ↦ by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                simp only [v, star_mul']; ring
              simp_rw [hinner]
              refine (Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm).trans ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
        _ = ∑ k : Fin 2 × Fin 2,
                (∑ q : Fin 2 × Fin 2, ce q * v k q) *
                  star (∑ p : Fin 2 × Fin 2, ce p * v k p) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_mul, star_sum]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Finset.mul_sum]
    rw [hsum_pq, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    congr 1
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ce, ↓reduceIte, one_ne_zero, zero_mul,
      add_zero]
  have hSinr_ge : 1 ≤ ∑ k : Fin 2 × Fin 2,
      Complex.normSq (w 0 0 * v k (0, 0) + w 0 1 * v k (1, 0)) := by
    have hk := ((isSubstage2SdpFeasible_iff ..).mp hFeasStar).1 0
    rw [substage2SinrMargin_def, herase, Finset.sum_empty, hσ_eq, hδ_eq, one_pow, mul_zero,
      sub_zero, mul_one, hSinr_eq] at hk
    linarith
  have hid : ∀ k : Fin 2 × Fin 2,
      2 * (Complex.normSq (w 0 0) * Complex.normSq (v k (0, 0)) +
          Complex.normSq (w 0 1) * Complex.normSq (v k (1, 0))) =
        Complex.normSq (w 0 0 * v k (0, 0) + w 0 1 * v k (1, 0)) +
          Complex.normSq (w 0 0 * v k (0, 0) - w 0 1 * v k (1, 0)) := fun k ↦ by
    rw [← Complex.normSq_mul, ← Complex.normSq_mul]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im]
    ring
  have hsum_id :
      2 * substage2SdpObjective 1 w QTilde =
        (∑ k, Complex.normSq (w 0 0 * v k (0, 0) + w 0 1 * v k (1, 0))) +
        (∑ k, Complex.normSq (w 0 0 * v k (0, 0) - w 0 1 * v k (1, 0))) +
        2 * (∑ k, (Complex.normSq (w 0 0) * Complex.normSq (v k (0, 1)) +
          Complex.normSq (w 0 1) * Complex.normSq (v k (1, 1)))) := by
    rw [hObj_eq, Finset.mul_sum]
    have h1 : ∀ k, 2 * (Complex.normSq (w 0 0) * (Complex.normSq (v k (0, 0)) +
          Complex.normSq (v k (0, 1))) + Complex.normSq (w 0 1) *
          (Complex.normSq (v k (1, 0)) + Complex.normSq (v k (1, 1)))) =
        Complex.normSq (w 0 0 * v k (0, 0) + w 0 1 * v k (1, 0)) +
          Complex.normSq (w 0 0 * v k (0, 0) - w 0 1 * v k (1, 0)) +
          2 * (Complex.normSq (w 0 0) * Complex.normSq (v k (0, 1)) +
            Complex.normSq (w 0 1) * Complex.normSq (v k (1, 1))) := fun k ↦ by
      linarith [hid k]
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hdiff_s : 0 ≤ ∑ j : Fin 2 × Fin 2,
      Complex.normSq (w 0 0 * v j (0, 0) - w 0 1 * v j (1, 0)) :=
    Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
  have hcol_s : 0 ≤ ∑ j : Fin 2 × Fin 2, (Complex.normSq (w 0 0) * Complex.normSq (v j (0, 1)) +
      Complex.normSq (w 0 1) * Complex.normSq (v j (1, 1))) :=
    Finset.sum_nonneg fun j _ ↦ add_nonneg
      (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  have hdiff_zero : ∀ k : Fin 2 × Fin 2,
      Complex.normSq (w 0 0 * v k (0, 0) - w 0 1 * v k (1, 0)) = 0 := fun k ↦ by
    have hle : Complex.normSq (w 0 0 * v k (0, 0) - w 0 1 * v k (1, 0)) ≤
        ∑ j, Complex.normSq (w 0 0 * v j (0, 0) - w 0 1 * v j (1, 0)) :=
      Finset.single_le_sum
        (f := fun j ↦ Complex.normSq (w 0 0 * v j (0, 0) - w 0 1 * v j (1, 0)))
        (fun j _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ k)
    exact le_antisymm (by linarith) (Complex.normSq_nonneg _)
  have hcol_zero : ∀ k : Fin 2 × Fin 2, v k (0, 1) = 0 ∧ v k (1, 1) = 0 := fun k ↦ by
    have hle : Complex.normSq (w 0 0) * Complex.normSq (v k (0, 1)) +
        Complex.normSq (w 0 1) * Complex.normSq (v k (1, 1)) ≤
        ∑ j, (Complex.normSq (w 0 0) * Complex.normSq (v j (0, 1)) +
          Complex.normSq (w 0 1) * Complex.normSq (v j (1, 1))) :=
      Finset.single_le_sum
        (f := fun j ↦ Complex.normSq (w 0 0) * Complex.normSq (v j (0, 1)) +
          Complex.normSq (w 0 1) * Complex.normSq (v j (1, 1)))
        (fun j _ ↦ add_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
          (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))
        (Finset.mem_univ k)
    have h01 : Complex.normSq (w 0 0) * Complex.normSq (v k (0, 1)) = 0 :=
      le_antisymm (by nlinarith [Complex.normSq_nonneg (w 0 1), Complex.normSq_nonneg (v k (1, 1))])
        (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    have h11 : Complex.normSq (w 0 1) * Complex.normSq (v k (1, 1)) = 0 :=
      le_antisymm (by nlinarith [Complex.normSq_nonneg (w 0 0), Complex.normSq_nonneg (v k (0, 1))])
        (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    exact ⟨Complex.normSq_eq_zero.mp
        ((mul_eq_zero.mp h01).resolve_left (Complex.normSq_pos.mpr hw0).ne'),
      Complex.normSq_eq_zero.mp
        ((mul_eq_zero.mp h11).resolve_left (Complex.normSq_pos.mpr hw1).ne')⟩
  have hQTilde_ne : QTilde ≠ 0 := fun hQ0 ↦ by
    have hObj0 : substage2SdpObjective 1 w QTilde = 0 := by simp [substage2SdpObjective_def, hQ0]
    linarith
  have hdom_ne : dominantEigenVec hPSD ≠ 0 := mt (dominantEigenVec_eq_zero_iff hPSD).mp hQTilde_ne
  let k₀ := dominantEigenIndex hPSD
  have hdom_eq : ∀ p : Fin 2 × Fin 2, dominantEigenVec hPSD p = v k₀ p := fun p ↦ by
    rw [dominantEigenVec_of_nonempty hPSD p, dominantEigenVal_def, dominantEigenUnitVec_def]
  have hrel : w 0 0 * dominantEigenVec hPSD (0, 0) = w 0 1 * dominantEigenVec hPSD (1, 0) := by
    rw [hdom_eq, hdom_eq]
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (hdiff_zero k₀))
  have hnormSq_eq : Complex.normSq (w 0 0) * Complex.normSq (dominantEigenVec hPSD (0, 0)) =
      Complex.normSq (w 0 1) * Complex.normSq (dominantEigenVec hPSD (1, 0)) := by
    have := congrArg Complex.normSq hrel
    rwa [Complex.normSq_mul, Complex.normSq_mul] at this
  have hdom01 : dominantEigenVec hPSD (0, 1) = 0 := by rw [hdom_eq]; exact (hcol_zero k₀).1
  have hdom11 : dominantEigenVec hPSD (1, 1) = 0 := by rw [hdom_eq]; exact (hcol_zero k₀).2
  have h00_ne : dominantEigenVec hPSD (0, 0) ≠ 0 := fun hz00 ↦ by
    have hz10 : dominantEigenVec hPSD (1, 0) = 0 :=
      (mul_eq_zero.mp (by rw [← hrel, hz00, mul_zero])).resolve_left hw1
    apply hdom_ne; ext ⟨i, l⟩; fin_cases i <;> fin_cases l <;> assumption
  have h10_ne : dominantEigenVec hPSD (1, 0) ≠ 0 := fun hz10 ↦ by
    have hz00 : dominantEigenVec hPSD (0, 0) = 0 :=
      (mul_eq_zero.mp (by rw [hrel, hz10, mul_zero])).resolve_left hw0
    apply hdom_ne; ext ⟨i, l⟩; fin_cases i <;> fin_cases l <;> assumption
  exact ⟨Complex.normSq_pos.mpr h00_ne, Complex.normSq_pos.mpr h10_ne, hnormSq_eq⟩

private lemma ao_ce_nextDmaWeights_branch
    (γ : Fin 1 → Fin 2 × Fin 2 → ℂ) (σ δ : Fin 1 → ℝ)
    (hγ : γ = fun _ p ↦ if p.2 = 0 then (1 : ℂ) else 0)
    (hσ_eq : σ = fun _ ↦ 1) (hδ_eq : δ = fun _ ↦ 1)
    (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (q : Fin 2 → Fin 2 → ℂ) (hq00 : q 0 0 = Complex.I) (hq10 : q 1 0 = Complex.I)
    (hFeas₁ : ∃ W₀, IsSubstage1SdpFeasible γ 1 (dmaWeightMatrix q) W₀ σ δ) :
    let w := substage1Precoder γ 1 (dmaWeightMatrix q) σ δ hσ hδ hFeas₁
    ∃ (hFeas₂ : ∃ QTilde₀, IsSubstage2SdpFeasible γ 1 w QTilde₀ σ δ),
      let qStar := substage2IdealDmaWeights γ 1 w σ δ hFeas₂
      let a₀ := 1 + Complex.normSq (q 0 1)
      let a₁ := 1 + Complex.normSq (q 1 1)
      (a₁ < a₀ → ‖qStar (1, 0)‖ < ‖qStar (0, 0)‖) ∧
      (a₀ = a₁ → ‖qStar (0, 0)‖ = ‖qStar (1, 0)‖) ∧
      (a₀ < a₁ → ‖qStar (0, 0)‖ < ‖qStar (1, 0)‖) := by
  obtain ⟨hFeas₁', hP_eq, hw0, hw1, hratio1⟩ :=
    ao_ce_substage1_analysis γ σ δ hγ hσ_eq hδ_eq hσ hδ q hq00 hq10
  have heq_f : hFeas₁ = hFeas₁' := Subsingleton.elim _ _
  subst heq_f
  let w := substage1Precoder γ 1 (dmaWeightMatrix q) σ δ hσ hδ hFeas₁
  obtain ⟨hFeas₂, hqs0_pos, hqs1_pos, hratio2⟩ :=
    ao_ce_substage2_analysis γ w σ δ hγ hσ_eq hδ_eq hw0 hw1
  refine ⟨hFeas₂, ?_⟩
  let qStar := substage2IdealDmaWeights γ 1 w σ δ hFeas₂
  let a₀ := 1 + Complex.normSq (q 0 1)
  let a₁ := 1 + Complex.normSq (q 1 1)
  have hw1_pos : 0 < Complex.normSq (w 0 1) := Complex.normSq_pos.mpr hw1
  have hsq_eq : a₀ ^ 2 * Complex.normSq (qStar (1, 0)) =
      a₁ ^ 2 * Complex.normSq (qStar (0, 0)) := by
    have hmul : a₀ ^ 2 * Complex.normSq (w 0 0) * Complex.normSq (qStar (0, 0)) =
        a₁ ^ 2 * Complex.normSq (w 0 1) * Complex.normSq (qStar (0, 0)) :=
      congrArg (· * Complex.normSq (qStar (0, 0))) hratio1
    have hmul' : Complex.normSq (w 0 1) * (a₀ ^ 2 * Complex.normSq (qStar (1, 0))) =
        Complex.normSq (w 0 1) * (a₁ ^ 2 * Complex.normSq (qStar (0, 0))) := by
      calc
        Complex.normSq (w 0 1) * (a₀ ^ 2 * Complex.normSq (qStar (1, 0)))
            = a₀ ^ 2 * (Complex.normSq (w 0 1) * Complex.normSq (qStar (1, 0))) := by ring
        _ = a₀ ^ 2 * (Complex.normSq (w 0 0) * Complex.normSq (qStar (0, 0))) := by rw [← hratio2]
        _ = a₀ ^ 2 * Complex.normSq (w 0 0) * Complex.normSq (qStar (0, 0)) := by ring
        _ = a₁ ^ 2 * Complex.normSq (w 0 1) * Complex.normSq (qStar (0, 0)) := hmul
        _ = Complex.normSq (w 0 1) * (a₁ ^ 2 * Complex.normSq (qStar (0, 0))) := by ring
    exact mul_left_cancel₀ hw1_pos.ne' hmul'
  have ha₀_pos : 0 < a₀ := by dsimp [a₀]; linarith [Complex.normSq_nonneg (q 0 1)]
  have ha₁_pos : 0 < a₁ := by dsimp [a₁]; linarith [Complex.normSq_nonneg (q 1 1)]
  have hnorm_eq : a₀ * ‖qStar (1, 0)‖ = a₁ * ‖qStar (0, 0)‖ := by
    refine (sq_eq_sq₀ (mul_nonneg ha₀_pos.le (norm_nonneg _))
      (mul_nonneg ha₁_pos.le (norm_nonneg _))).mp ?_
    rw [mul_pow, mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    exact hsq_eq
  have hqn0_pos : 0 < ‖qStar (0, 0)‖ :=
    norm_pos_iff.mpr (mt Complex.normSq_eq_zero.mpr hqs0_pos.ne')
  have hqn1_pos : 0 < ‖qStar (1, 0)‖ :=
    norm_pos_iff.mpr (mt Complex.normSq_eq_zero.mpr hqs1_pos.ne')
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hlt ↦ ?_⟩
  · nlinarith
  · dsimp [a₀, a₁] at hnorm_eq; rw [heq] at hnorm_eq
    exact (mul_left_cancel₀ ha₁_pos.ne' hnorm_eq).symm
  · nlinarith

private lemma aoStepPaper_eq_of_feasible {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (s : AoIterate Nr Nc M)
    (h2 : ∃ QTilde₀, IsSubstage2SdpFeasible γ H s.wCurr QTilde₀ σ δ)
    (qNext : Fin Nr → Fin Nc → ℂ)
    (hq : aoNextDmaWeights γ H mapOp s.wCurr σ δ h2 = qNext)
    (h1 : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix qNext) W₀ σ δ) :
    let wNext := substage1Precoder γ H (dmaWeightMatrix qNext) σ δ hσ hδ h1
    let pNext := totalTransmitPower H (dmaWeightMatrix qNext) wNext
    aoStepPaper γ H mapOp σ δ hσ hδ s =
      if pNext ≤ s.pCurr then
        { qCurr := qNext, wCurr := wNext, pCurr := pNext,
          qBest := qNext, wBest := wNext, pBest := pNext }
      else
        { qCurr := qNext, wCurr := wNext, pCurr := pNext,
          qBest := s.qBest, wBest := s.wBest, pBest := s.pBest } := by
  subst hq
  exact aoStepPaper_of_feasible γ H mapOp σ δ hσ hδ s h2 h1

private lemma aoStep_eq_of_feasible {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (s : AoIterate Nr Nc M)
    (h2 : ∃ QTilde₀, IsSubstage2SdpFeasible γ H s.wCurr QTilde₀ σ δ)
    (qNext : Fin Nr → Fin Nc → ℂ)
    (hq : aoNextDmaWeights γ H mapOp s.wCurr σ δ h2 = qNext)
    (h1 : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix qNext) W₀ σ δ) :
    let wNext := substage1Precoder γ H (dmaWeightMatrix qNext) σ δ hσ hδ h1
    let pNext := totalTransmitPower H (dmaWeightMatrix qNext) wNext
    aoStep γ H mapOp σ δ hσ hδ s =
      if pNext ≤ s.pBest then
        { qCurr := qNext, wCurr := wNext, pCurr := pNext,
          qBest := qNext, wBest := wNext, pBest := pNext }
      else
        { qCurr := qNext, wCurr := wNext, pCurr := pNext,
          qBest := s.qBest, wBest := s.wBest, pBest := s.pBest } := by
  subst hq
  exact aoStep_of_feasible γ H mapOp σ δ hσ hδ s h2 h1

private lemma aoStepPaper_ce_aux
    (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hH : H = 1) :
    ∃ (γ : Fin 1 → Fin 2 × Fin 2 → ℂ)
      (mapOp : (Fin 2 × Fin 2 → ℂ) → (Fin 2 → Fin 2 → ℂ))
      (_hLor : ∀ qStar, IsLorentzianDmaWeights (mapOp qStar))
      (q₀ : Fin 2 → Fin 2 → ℂ) (_hq₀ : IsLorentzianDmaWeights q₀)
      (σ δ : Fin 1 → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
      (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ),
      let trajPaper := aoRunPaper γ H mapOp q₀ σ δ hσ hδ hFeas₀
      let trajFixed := aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀
      (trajPaper 0).pBest = 6 / 7 ∧
      (trajPaper 1).pBest = 1 / 2 ∧
      (trajPaper 2).pCurr = 6 / 7 ∧
      (trajPaper 2).pBest = 1 / 2 ∧
      (trajPaper 3).pCurr = 3 / 4 ∧
      (trajPaper 3).pBest = 3 / 4 ∧
      (trajFixed 0).pBest = 6 / 7 ∧
      (trajFixed 1).pBest = 1 / 2 ∧
      (trajFixed 3).pBest = 1 / 2 ∧
      (trajPaper 1).pBest < (trajPaper 3).pBest ∧
      (trajFixed 3).pBest < (trajPaper 3).pBest := by
  classical
  subst hH
  let γ : Fin 1 → Fin 2 × Fin 2 → ℂ := fun _ p ↦ if p.2 = 0 then 1 else 0
  let σ : Fin 1 → ℝ := fun _ ↦ 1
  let δ : Fin 1 → ℝ := fun _ ↦ 1
  have hσ : ∀ k : Fin 1, σ k ≠ 0 := fun _ ↦ one_ne_zero
  have hδ : ∀ k : Fin 1, 0 ≤ δ k := fun _ ↦ zero_le_one
  let qA : Fin 2 → Fin 2 → ℂ
    | 0, 0 => Complex.I | 0, 1 => Complex.I
    | 1, 0 => Complex.I | 1, 1 => (1 + Complex.I) / 2
  let qB : Fin 2 → Fin 2 → ℂ
    | 0, 0 => Complex.I | 0, 1 => 0
    | 1, 0 => Complex.I | 1, 1 => 0
  let qC : Fin 2 → Fin 2 → ℂ
    | 0, 0 => Complex.I | 0, 1 => (1 + Complex.I) / 2
    | 1, 0 => Complex.I | 1, 1 => Complex.I
  let qD : Fin 2 → Fin 2 → ℂ
    | 0, 0 => Complex.I | 0, 1 => Complex.I
    | 1, 0 => Complex.I | 1, 1 => (2 + Complex.I) / 5
  have hrat_mem : ((2 + Complex.I) / 5 : ℂ) ∈ lorentzianCircle := by
    rw [mem_lorentzianCircle_iff_norm_sub_center]
    have hsq : ‖((2 + Complex.I) / 5 : ℂ) - Complex.I / 2‖ ^ 2 = (1 / 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg (((2 + Complex.I) / 5 : ℂ) - Complex.I / 2)]
  have hhalf_mem : ((1 + Complex.I) / 2 : ℂ) ∈ lorentzianCircle := by
    rw [← lorentzianMap_zero]; exact lorentzianMap_mem_lorentzianCircle 0
  have hLorA : IsLorentzianDmaWeights qA := (isLorentzianDmaWeights_iff _).mpr fun i l ↦ by
    fin_cases i <;> fin_cases l <;>
      first | exact I_mem_lorentzianCircle | exact hhalf_mem
  have hLorB : IsLorentzianDmaWeights qB := (isLorentzianDmaWeights_iff _).mpr fun i l ↦ by
    fin_cases i <;> fin_cases l <;>
      first | exact I_mem_lorentzianCircle | exact zero_mem_lorentzianCircle
  have hLorC : IsLorentzianDmaWeights qC := (isLorentzianDmaWeights_iff _).mpr fun i l ↦ by
    fin_cases i <;> fin_cases l <;>
      first | exact I_mem_lorentzianCircle | exact hhalf_mem
  have hLorD : IsLorentzianDmaWeights qD := (isLorentzianDmaWeights_iff _).mpr fun i l ↦ by
    fin_cases i <;> fin_cases l <;>
      first | exact I_mem_lorentzianCircle | exact hrat_mem
  let mapOp : (Fin 2 × Fin 2 → ℂ) → (Fin 2 → Fin 2 → ℂ) := fun qStar ↦
    if ‖qStar (1, 0)‖ < ‖qStar (0, 0)‖ then qB
    else if ‖qStar (0, 0)‖ = ‖qStar (1, 0)‖ then qC
    else qD
  have hLor : ∀ qStar, IsLorentzianDmaWeights (mapOp qStar) := fun qStar ↦ by
    dsimp [mapOp]; split_ifs <;> assumption
  have ha_qA : 1 + Complex.normSq (qA 0 1) = 2 ∧ 1 + Complex.normSq (qA 1 1) = 3 / 2 := by
    simp only [qA, Complex.normSq_apply]; norm_num
  have ha_qB : 1 + Complex.normSq (qB 0 1) = 1 ∧ 1 + Complex.normSq (qB 1 1) = 1 := by
    simp [qB]
  have ha_qC : 1 + Complex.normSq (qC 0 1) = 3 / 2 ∧ 1 + Complex.normSq (qC 1 1) = 2 := by
    simp only [qC, Complex.normSq_apply]; norm_num
  have ha_qD : 1 + Complex.normSq (qD 0 1) = 2 ∧ 1 + Complex.normSq (qD 1 1) = 6 / 5 := by
    simp only [qD, Complex.normSq_apply]; norm_num
  obtain ⟨hFA, hPA, _, _, _⟩ :=
    ao_ce_substage1_analysis γ σ δ rfl rfl rfl hσ hδ qA rfl rfl
  obtain ⟨hFB, hPB, _, _, _⟩ :=
    ao_ce_substage1_analysis γ σ δ rfl rfl rfl hσ hδ qB rfl rfl
  obtain ⟨hFC, hPC, _, _, _⟩ :=
    ao_ce_substage1_analysis γ σ δ rfl rfl rfl hσ hδ qC rfl rfl
  obtain ⟨hFD, hPD, _, _, _⟩ :=
    ao_ce_substage1_analysis γ σ δ rfl rfl rfl hσ hδ qD rfl rfl
  let wA := substage1Precoder γ 1 (dmaWeightMatrix qA) σ δ hσ hδ hFA
  let wB := substage1Precoder γ 1 (dmaWeightMatrix qB) σ δ hσ hδ hFB
  let wC := substage1Precoder γ 1 (dmaWeightMatrix qC) σ δ hσ hδ hFC
  let wD := substage1Precoder γ 1 (dmaWeightMatrix qD) σ δ hσ hδ hFD
  have hPA' : totalTransmitPower 1 (dmaWeightMatrix qA) wA = 6 / 7 := by
    dsimp [wA]; rw [hPA, ha_qA.1, ha_qA.2]; norm_num
  have hPB' : totalTransmitPower 1 (dmaWeightMatrix qB) wB = 1 / 2 := by
    dsimp [wB]; rw [hPB, ha_qB.1]; norm_num
  have hPC' : totalTransmitPower 1 (dmaWeightMatrix qC) wC = 6 / 7 := by
    dsimp [wC]; rw [hPC, ha_qC.1, ha_qC.2]; norm_num
  have hPD' : totalTransmitPower 1 (dmaWeightMatrix qD) wD = 3 / 4 := by
    dsimp [wD]; rw [hPD, ha_qD.1, ha_qD.2]; norm_num
  obtain ⟨hF2A, hbrA⟩ := ao_ce_nextDmaWeights_branch γ σ δ rfl rfl rfl hσ hδ qA rfl rfl hFA
  obtain ⟨hF2B, hbrB⟩ := ao_ce_nextDmaWeights_branch γ σ δ rfl rfl rfl hσ hδ qB rfl rfl hFB
  obtain ⟨hF2C, hbrC⟩ := ao_ce_nextDmaWeights_branch γ σ δ rfl rfl rfl hσ hδ qC rfl rfl hFC
  have hNextA : aoNextDmaWeights γ 1 mapOp wA σ δ hF2A = qB := by
    have hlt : ‖substage2IdealDmaWeights γ 1 wA σ δ hF2A (1, 0)‖ <
        ‖substage2IdealDmaWeights γ 1 wA σ δ hF2A (0, 0)‖ :=
      hbrA.1 (by rw [ha_qA.1, ha_qA.2]; norm_num)
    rw [aoNextDmaWeights_def]; dsimp only [mapOp]
    simp only [hlt, ↓reduceIte]
  have hNextB : aoNextDmaWeights γ 1 mapOp wB σ δ hF2B = qC := by
    have heq : ‖substage2IdealDmaWeights γ 1 wB σ δ hF2B (0, 0)‖ =
        ‖substage2IdealDmaWeights γ 1 wB σ δ hF2B (1, 0)‖ :=
      hbrB.2.1 (by rw [ha_qB.1])
    rw [aoNextDmaWeights_def]; dsimp only [mapOp]
    simp only [heq, lt_irrefl, ↓reduceIte]
  have hNextC : aoNextDmaWeights γ 1 mapOp wC σ δ hF2C = qD := by
    have hlt := hbrC.2.2 (by rw [ha_qC.1, ha_qC.2]; norm_num)
    have hne1 : ¬ ‖substage2IdealDmaWeights γ 1 wC σ δ hF2C (1, 0)‖ <
        ‖substage2IdealDmaWeights γ 1 wC σ δ hF2C (0, 0)‖ := not_lt_of_gt hlt
    have hne2 : ‖substage2IdealDmaWeights γ 1 wC σ δ hF2C (0, 0)‖ ≠
        ‖substage2IdealDmaWeights γ 1 wC σ δ hF2C (1, 0)‖ := hlt.ne
    rw [aoNextDmaWeights_def]; dsimp only [mapOp]
    simp only [hne1, hne2, ↓reduceIte]
  have htP0 : aoRunPaper γ 1 mapOp qA σ δ hσ hδ hFA 0 =
      AoIterate.mk qA wA (6 / 7) qA wA (6 / 7) := by
    rw [aoRunPaper_zero, aoInit_def]; dsimp only; rw [hPA']
  have htP1 : aoRunPaper γ 1 mapOp qA σ δ hσ hδ hFA 1 =
      AoIterate.mk qB wB (1 / 2) qB wB (1 / 2) := by
    rw [aoRunPaper_succ, htP0,
      aoStepPaper_eq_of_feasible γ 1 mapOp σ δ hσ hδ _ hF2A qB hNextA hFB]
    dsimp only; rw [hPB']; split_ifs <;> first | rfl | linarith
  have htP2 : aoRunPaper γ 1 mapOp qA σ δ hσ hδ hFA 2 =
      AoIterate.mk qC wC (6 / 7) qB wB (1 / 2) := by
    rw [aoRunPaper_succ, htP1,
      aoStepPaper_eq_of_feasible γ 1 mapOp σ δ hσ hδ _ hF2B qC hNextB hFC]
    dsimp only; rw [hPC']; split_ifs <;> first | rfl | linarith
  have htP3 : aoRunPaper γ 1 mapOp qA σ δ hσ hδ hFA 3 =
      AoIterate.mk qD wD (3 / 4) qD wD (3 / 4) := by
    rw [aoRunPaper_succ, htP2,
      aoStepPaper_eq_of_feasible γ 1 mapOp σ δ hσ hδ _ hF2C qD hNextC hFD]
    dsimp only; rw [hPD']; split_ifs <;> first | rfl | linarith
  have htF0 : aoRun γ 1 mapOp qA σ δ hσ hδ hFA 0 =
      AoIterate.mk qA wA (6 / 7) qA wA (6 / 7) := by
    rw [aoRun_zero, aoInit_def]; dsimp only; rw [hPA']
  have htF1 : aoRun γ 1 mapOp qA σ δ hσ hδ hFA 1 =
      AoIterate.mk qB wB (1 / 2) qB wB (1 / 2) := by
    rw [aoRun_succ, htF0,
      aoStep_eq_of_feasible γ 1 mapOp σ δ hσ hδ _ hF2A qB hNextA hFB]
    dsimp only; rw [hPB']; split_ifs <;> first | rfl | linarith
  have htF2 : aoRun γ 1 mapOp qA σ δ hσ hδ hFA 2 =
      AoIterate.mk qC wC (6 / 7) qB wB (1 / 2) := by
    rw [aoRun_succ, htF1,
      aoStep_eq_of_feasible γ 1 mapOp σ δ hσ hδ _ hF2B qC hNextB hFC]
    dsimp only; rw [hPC']; split_ifs <;> first | rfl | linarith
  have htF3 : aoRun γ 1 mapOp qA σ δ hσ hδ hFA 3 =
      AoIterate.mk qD wD (3 / 4) qB wB (1 / 2) := by
    rw [aoRun_succ, htF2,
      aoStep_eq_of_feasible γ 1 mapOp σ δ hσ hδ _ hF2C qD hNextC hFD]
    dsimp only; rw [hPD']; split_ifs <;> first | rfl | linarith
  refine ⟨γ, mapOp, hLor, qA, hLorA, σ, δ, hσ, hδ, hFA, ?_⟩
  dsimp only
  rw [htP0, htP1, htP2, htP3, htF0, htF1, htF3]
  norm_num

/-- **Genuine `aoRunPaper` counterexample for Algorithm 1 Step 11 (`\label{alg:proposed_algorithm}`,
`main.tex:324`)**: on a concrete `2 × 2`, `1`-user DMA system (`H = microstripMatrix _ 0 0 = 1`,
`σ = 1`, `δ = 1`) and a concrete valid Lorentzian mapping `mapOp` (`IsLorentzianDmaWeights`),
executing `aoRunPaper` (`pNext ≤ s.pCurr`) produces power sequence `6/7 (t=0) → 1/2 (t=1) →
6/7 (t=2) → 3/4 (t=3)`, causing `aoRunPaper` to overwrite the better incumbent `1/2` with `3/4`,
whereas `aoRun` (`pNext ≤ s.pBest`) preserves `1/2`. -/
theorem aoStepPaper_incumbent_counterexample :
    ∃ (γ : Fin 1 → Fin 2 × Fin 2 → ℂ)
      (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (mapOp : (Fin 2 × Fin 2 → ℂ) → (Fin 2 → Fin 2 → ℂ))
      (_hLor : ∀ qStar, IsLorentzianDmaWeights (mapOp qStar))
      (q₀ : Fin 2 → Fin 2 → ℂ) (_hq₀ : IsLorentzianDmaWeights q₀)
      (σ δ : Fin 1 → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
      (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ),
      let trajPaper := aoRunPaper γ H mapOp q₀ σ δ hσ hδ hFeas₀
      let trajFixed := aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀
      (trajPaper 0).pBest = 6 / 7 ∧
      (trajPaper 1).pBest = 1 / 2 ∧
      (trajPaper 2).pCurr = 6 / 7 ∧
      (trajPaper 2).pBest = 1 / 2 ∧
      (trajPaper 3).pCurr = 3 / 4 ∧
      (trajPaper 3).pBest = 3 / 4 ∧
      (trajFixed 3).pBest = 1 / 2 ∧
      (trajPaper 1).pBest < (trajPaper 3).pBest ∧
      (trajFixed 3).pBest < (trajPaper 3).pBest := by
  let H₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    microstripMatrix (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
  obtain ⟨γ, mapOp, hLor, q₀, hq₀, σ, δ, hσ, hδ, hFeas₀, h0, h1, h2c, h2b, h3c, h3b, _, _, hf3,
      hlt1, hlt2⟩ := aoStepPaper_ce_aux H₀ (microstripMatrix_zero_atten_prop _)
  exact ⟨γ, H₀, mapOp, hLor, q₀, hq₀, σ, δ, hσ, hδ, hFeas₀,
    h0, h1, h2c, h2b, h3c, h3b, hf3, hlt1, hlt2⟩

/-- Non-trivial strict descent witness on a `2 × 2` DMA system: `aoRun` achieves a strictly lower
incumbent transmit power at iteration `t = 1` than at initialization `t = 0` (`0 < pBest(1) <
pBest(0)`), while maintaining joint SINR and Lorentzian feasibility throughout. -/
theorem exists_ao_strict_power_reduction_fin_two :
    ∃ (γ : Fin 1 → Fin 2 × Fin 2 → ℂ)
      (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (mapOp : (Fin 2 × Fin 2 → ℂ) → (Fin 2 → Fin 2 → ℂ))
      (_hLor : ∀ qStar, IsLorentzianDmaWeights (mapOp qStar))
      (q₀ : Fin 2 → Fin 2 → ℂ) (_hq₀ : IsLorentzianDmaWeights q₀)
      (σ δ : Fin 1 → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
      (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ),
      let traj := aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀
      (∀ t : ℕ, IsFeasibleDmaBeamformer γ H (traj t).qBest (traj t).wBest σ δ) ∧
      0 < (traj 1).pBest ∧
      (traj 1).pBest < (traj 0).pBest := by
  let H₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    microstripMatrix (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
  obtain ⟨γ, mapOp, hLor, q₀, hq₀, σ, δ, hσ, hδ, hFeas₀, _, _, _, _, _, _, h0, h1, _, _, _⟩ :=
    aoStepPaper_ce_aux H₀ (microstripMatrix_zero_atten_prop _)
  refine ⟨γ, H₀, mapOp, hLor, q₀, hq₀, σ, δ, hσ, hδ, hFeas₀, ?_, ?_, ?_⟩
  · intro t; exact isFeasibleDmaBeamformer_aoRun_best γ H₀ mapOp hLor hq₀ σ δ hσ hδ hFeas₀ t
  · rw [h1]; norm_num
  · rw [h1, h0]; norm_num

end Papers.arxiv_2505_08356

end
