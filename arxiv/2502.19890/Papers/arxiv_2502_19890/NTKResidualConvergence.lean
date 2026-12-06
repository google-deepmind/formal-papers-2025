module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minseok Kim, Yeongjong Kim, Yeoneung Kim,
   "Physics-Informed Neural Networks for Optimal Vaccination Plan in SIR Epidemic Models",
   arXiv:2502.19890 (v1), https://arxiv.org/abs/2502.19890, DOI:
   https://doi.org/10.3934/mbe.2025059. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19890.NeuralTangentKernel

import TauCeti.Probability.Independence.InfinitePi

/-!
# Residual NTK Non-Convergence Counterexample (Erratum 3) and Sharp Polynomial Scaling Repairs

This module completes Section 3.3 (`main.tex:456-735`) of Kim, Kim, and Kim,
*Physics-Informed Neural Networks for Optimal Vaccination Plan in SIR Epidemic Models*
(`arXiv:2502.19890v1`), establishing:

1. **Erratum 3 Counterexample (`not_tendstoInMeasure_const_ntkResidualTrace`,
   `ntkResidualTrace_standing_nonvacuous`)**:
   disproof of convergence in probability to any deterministic constant for the empirical residual
   NTK trace $\mathrm{Tr}(K_{rr}(0)) / N_r$ of the nonlinear HJB operator $\mathcal{D}$ with
   $(\partial_x u)^+$ (`main.tex:458, 554-574`) at the paper's exact experimental parameter regime.
2. **Sharp Repair A (`tendstoInMeasure_ntkLinearResidualTraceAvg`)**:
   exact convergence in probability of $\mathrm{Tr}(K_{rr}^0(0)) / N_r$ for the linear
   immediate-vaccination operator $\mathcal{D}^0$ (`\eqref{eq:u0}`).
3. **Sharp Repair B (`ntkResidualTraceAvg_le_upperEnvelope`,
   `tendstoInMeasure_ntkResidualUpperEnvelope`, `ntkResidualUpperDeterministic_le_homogPoly`,
   `tendsto_prob_ntkResidualTraceAvg_gt_zero`, `ntkTotalUpperDeterministic_isBigO_pow_six`)**:
   pointwise power-mean upper envelope, its convergence in probability to a deterministic limit
   bounded by $C_r P(N_x, N_y)$ where $P(N_x, N_y) = N_x^6 + N_x^4 N_y^2 + N_x^2 N_y^4 + N_y^6$,
   asymptotic high-probability tail bounds, and isotropic $O(N^6)$ scaling (`main.tex:461-462`).
-/

namespace Papers.arxiv_2502_19890

open Asymptotics Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped Gradient Nat NNReal

public section

/-! ### 5. Erratum 3 Disproof: Non-Convergence of Nonlinear $\mathrm{Tr}(K_{rr}(0))/N_r$
(`main.tex:456-463, 554-574`) -/

/-- Collective ReLU switching indicator $\delta_{d_1}(z; \omega) \in \{0, 1\}$ (`main.tex:570-573`):
$\delta = 1$ if $\sum_{k=1}^{d_1} W_2^k W_1^{1k} \sigma'(S_k(z)) \ge 0$, and $0$ otherwise. -/
noncomputable def ntkGateIndicator (d₁ : ℕ) (z : EuclideanSpace ℝ (Fin 2))
    (ω : PINNInitSample) : ℝ :=
  if 0 ≤ ∑ k ∈ Finset.range d₁,
      (ω.2 k).2.2 * (ω.2 k).1.1 * cubicReLUDeriv (neuronPreact (ω.2 k) z)
    then 1 else 0

/-- Empirical residual NTK diagonal entry at a single interior point $z$ and width $d_1$ for the
scaled nonlinear HJB operator $\mathcal{D}$ (`\eqref{eq:kernel-decomposition2}`,
`main.tex:531-574, 620-625, 653-657, 693-697, 720-722`). -/
noncomputable def ntkResidualDiag (β γ N_x N_y : ℝ) (d₁ : ℕ)
    (z : EuclideanSpace ℝ (Fin 2)) (ω : PINNInitSample) : ℝ :=
  let δ := ntkGateIndicator d₁ z ω
  ((d₁ : ℝ)⁻¹ * ∑ k ∈ Finset.range d₁,
    (β * z 0 * z 1 / N_y * (ω.2 k).2.2 *
        ((ω.2 k).1.1 * cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) * z 0 +
          cubicReLUDeriv (neuronPreact (ω.2 k) z)) +
      δ * z 0 * (ω.2 k).2.2 *
        ((ω.2 k).1.1 * cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) * z 0 +
          cubicReLUDeriv (neuronPreact (ω.2 k) z)) +
      (γ - β * z 0 / N_x) * z 1 * (ω.2 k).2.2 * (ω.2 k).1.2 *
        cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) * z 0) ^ 2) +
  ((d₁ : ℝ)⁻¹ * ∑ k ∈ Finset.range d₁,
    (β * z 0 * z 1 / N_y * (ω.2 k).2.2 * (ω.2 k).1.1 *
        cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) * z 1 +
      δ * z 0 * (ω.2 k).2.2 * (ω.2 k).1.1 *
        cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) * z 1 +
      (γ - β * z 0 / N_x) * z 1 * (ω.2 k).2.2 *
        ((ω.2 k).1.2 * cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) * z 1 +
          cubicReLUDeriv (neuronPreact (ω.2 k) z))) ^ 2) +
  ((d₁ : ℝ)⁻¹ * ∑ k ∈ Finset.range d₁,
    (β * z 0 * z 1 / N_y * (ω.2 k).1.1 * cubicReLUDeriv (neuronPreact (ω.2 k) z) +
      δ * z 0 * (ω.2 k).1.1 * cubicReLUDeriv (neuronPreact (ω.2 k) z) +
      (γ - β * z 0 / N_x) * z 1 * (ω.2 k).1.2 *
        cubicReLUDeriv (neuronPreact (ω.2 k) z)) ^ 2) +
  ((d₁ : ℝ)⁻¹ * ∑ k ∈ Finset.range d₁,
    (β * z 0 * z 1 / N_y * (ω.2 k).2.2 * (ω.2 k).1.1 *
        cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) +
      δ * z 0 * (ω.2 k).2.2 * (ω.2 k).1.1 *
        cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) +
      (γ - β * z 0 / N_x) * z 1 * (ω.2 k).2.2 * (ω.2 k).1.2 *
        cubicReLUSecondDeriv (neuronPreact (ω.2 k) z)) ^ 2) + 0

/-- Empirical average nonlinear HJB residual NTK trace $\frac{\mathrm{Tr}(K_{rr}(0))}{N_r}$
(`main.tex:529`). -/
noncomputable def ntkResidualTraceAvg (β γ N_x N_y : ℝ) (d₁ : ℕ) {N_r : ℕ}
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2)) (ω : PINNInitSample) : ℝ :=
  (N_r : ℝ)⁻¹ * ∑ i : Fin N_r, ntkResidualDiag β γ N_x N_y d₁ (x_r i) ω

private def negNeuronW2 (p : NeuronParam) : NeuronParam :=
  (p.1, (p.2.1, -p.2.2))

private def negSampleW2 (ω : PINNInitSample) : PINNInitSample :=
  (ω.1, fun k ↦ negNeuronW2 (ω.2 k))

private lemma measurePreserving_negNeuronW2 :
    MeasurePreserving negNeuronW2 neuronGaussianLaw neuronGaussianLaw := by
  have hneg : MeasurePreserving (fun x : ℝ ↦ -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  unfold negNeuronW2
  rw [neuronGaussianLaw_def]
  exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod hneg)

private lemma measurePreserving_negSampleW2 :
    MeasurePreserving negSampleW2 pinnInitLaw pinnInitLaw := by
  have hseq : MeasurePreserving (fun s : ℕ → NeuronParam ↦ fun k ↦ negNeuronW2 (s k))
      (Measure.infinitePi fun _ : ℕ ↦ neuronGaussianLaw)
      (Measure.infinitePi fun _ : ℕ ↦ neuronGaussianLaw) := by
    refine ⟨Measurable.of_eval fun k ↦
      measurePreserving_negNeuronW2.measurable.comp (measurable_pi_apply k), ?_⟩
    rw [Measure.infinitePi_map_pi _ fun _ ↦ measurePreserving_negNeuronW2.measurable]
    simp only [measurePreserving_negNeuronW2.map_eq]
  unfold negSampleW2
  rw [pinnInitLaw_def]
  exact (MeasurePreserving.id _).prod hseq

private noncomputable def critPoint : EuclideanSpace ℝ (Fin 2) := stateVec 5 (1 / 2)

private noncomputable def critQSummand (p : NeuronParam) : ℝ :=
  (p.2.2 * (p.1.1 * cubicReLUSecondDeriv (neuronPreact p critPoint) * 5 +
      cubicReLUDeriv (neuronPreact p critPoint))) ^ 2 +
  (p.2.2 * p.1.1 * cubicReLUSecondDeriv (neuronPreact p critPoint) * (1 / 2)) ^ 2 +
  (p.1.1 * cubicReLUDeriv (neuronPreact p critPoint)) ^ 2 +
  (p.2.2 * p.1.1 * cubicReLUSecondDeriv (neuronPreact p critPoint)) ^ 2

private lemma critQSummand_negNeuronW2 (p : NeuronParam) :
    critQSummand (negNeuronW2 p) = critQSummand p := by
  have hpre : neuronPreact (negNeuronW2 p) critPoint = neuronPreact p critPoint := by
    simp [negNeuronW2, neuronPreact_def]
  unfold critQSummand
  rw [hpre]
  dsimp only [negNeuronW2]
  ring

private lemma ntkResidualTraceAvg_critPoint_factor (d₁ : ℕ) (ω : PINNInitSample) :
    ntkResidualTraceAvg 2 10 1 1 d₁ (fun _ : Fin 1 ↦ critPoint) ω =
      (5 + 5 * ntkGateIndicator d₁ critPoint ω) ^ 2 *
        ((d₁ : ℝ)⁻¹ * ∑ k ∈ Finset.range d₁, critQSummand (ω.2 k)) := by
  unfold ntkResidualTraceAvg ntkResidualDiag
  rw [Fin.sum_univ_one]
  simp only [Nat.cast_one, inv_one, one_mul, critPoint, stateVec_zero, stateVec_one, add_zero]
  set δ := ntkGateIndicator d₁ (stateVec 5 (1 / 2)) ω
  rw [← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, mul_left_comm ((5 + 5 * δ) ^ 2)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold critQSummand critPoint
  ring

private lemma gaussianReal_Ioi_pos (a : ℝ) : 0 < gaussianReal 0 1 (Ioi a) := by
  by_contra h0
  have heq0 : gaussianReal 0 1 (Ioi a) = 0 := le_antisymm (not_lt.mp h0) zero_le
  have hvol0 : volume (Ioi a) = 0 :=
    gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero heq0
  simp at hvol0

private def critPosBox : Set NeuronParam :=
  (Ioi (1 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ) ×ˢ univ)

private lemma critPosBox_meas_and_pos :
    MeasurableSet critPosBox ∧ 0 < neuronGaussianLaw critPosBox := by
  have hm : MeasurableSet critPosBox :=
    (measurableSet_Ioi.prod measurableSet_Ioi).prod (measurableSet_Ioi.prod MeasurableSet.univ)
  refine ⟨hm, ?_⟩
  unfold critPosBox
  rw [neuronGaussianLaw_def]
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
  have h1 := (gaussianReal_Ioi_pos 1).ne'
  have h0 := (gaussianReal_Ioi_pos 0).ne'
  exact pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1 h0) h0)

private lemma critGateCoeff_pos_on_posBox {p : NeuronParam} (hp : p ∈ critPosBox) :
    75 < p.1.1 * cubicReLUDeriv (neuronPreact p critPoint) ∧ 5625 ≤ critQSummand p := by
  obtain ⟨⟨hp11 : 1 < p.1.1, hp12 : 0 < p.1.2⟩, ⟨hp21 : 0 < p.2.1, _⟩⟩ := hp
  have hpre : 5 < neuronPreact p critPoint := by
    rw [neuronPreact_def]
    unfold critPoint
    simp only [stateVec_zero, stateVec_one]
    linarith
  have hd : 75 < cubicReLUDeriv (neuronPreact p critPoint) := by
    rw [cubicReLUDeriv_def, max_eq_right (by linarith : 0 ≤ neuronPreact p critPoint)]
    nlinarith
  have hprod : 75 < p.1.1 * cubicReLUDeriv (neuronPreact p critPoint) := by nlinarith
  refine ⟨hprod, ?_⟩
  unfold critQSummand
  have hsq : 5625 ≤ (p.1.1 * cubicReLUDeriv (neuronPreact p critPoint)) ^ 2 := by nlinarith
  linarith [sq_nonneg (p.2.2 * (p.1.1 * cubicReLUSecondDeriv (neuronPreact p critPoint) * 5 +
      cubicReLUDeriv (neuronPreact p critPoint))),
    sq_nonneg (p.2.2 * p.1.1 * cubicReLUSecondDeriv (neuronPreact p critPoint) * (1 / 2)),
    sq_nonneg (p.2.2 * p.1.1 * cubicReLUSecondDeriv (neuronPreact p critPoint))]

private lemma continuous_neuronPreact_at (z : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun p : NeuronParam ↦ neuronPreact p z) := by
  have hc : Continuous (fun p : NeuronParam ↦ p.1.1 * z 0 + p.1.2 * z 1 + p.2.1) := by
    fun_prop
  exact hc.congr fun p ↦ (neuronPreact_def p z).symm

private lemma critQSummand_integrable_and_pos :
    Integrable critQSummand neuronGaussianLaw ∧
      0 < ∫ p, critQSummand p ∂neuronGaussianLaw := by
  have hc_pre := continuous_neuronPreact_at critPoint
  have hc_d1 : Continuous (fun p : NeuronParam ↦ cubicReLUDeriv (neuronPreact p critPoint)) :=
    continuous_cubicReLU_and_derivs.2.1.comp hc_pre
  have hc_d2 : Continuous
      (fun p : NeuronParam ↦ cubicReLUSecondDeriv (neuronPreact p critPoint)) :=
    continuous_cubicReLU_and_derivs.2.2.comp hc_pre
  have hc_w11 : Continuous (fun p : NeuronParam ↦ p.1.1) := continuous_fst.comp continuous_fst
  have hc_w2 : Continuous (fun p : NeuronParam ↦ p.2.2) := continuous_snd.comp continuous_snd
  have hcont : Continuous critQSummand :=
    (((((hc_w2.mul (((hc_w11.mul hc_d2).mul continuous_const).add hc_d1)).pow 2).add
      ((((hc_w2.mul hc_w11).mul hc_d2).mul continuous_const).pow 2)).add
      ((hc_w11.mul hc_d1).pow 2)).add
      (((hc_w2.mul hc_w11).mul hc_d2).pow 2))
  have hdom : ∀ p : NeuronParam, |critQSummand p| ≤ 20000000 * neuronDomEnv p := fun p ↦ by
    have hnn : 0 ≤ critQSummand p := by unfold critQSummand; positivity
    rw [abs_of_nonneg hnn]
    obtain ⟨hw11, _, _, hw2⟩ := abs_coords_le_neuronMaxCoord p
    have hR_ge1 := one_le_neuronMaxCoord p
    have hpre_le : |neuronPreact p critPoint| ≤ 7 * neuronMaxCoord p := by
      have h := abs_neuronPreact_le p critPoint
      have h7 : |critPoint 0| + |critPoint 1| + 1 ≤ 7 := by
        unfold critPoint
        simp only [stateVec_zero, stateVec_one]
        norm_num
      nlinarith [zero_le_one.trans hR_ge1]
    obtain ⟨_, hd1_b, hd2_b⟩ := cubicReLU_sq_bounds (neuronPreact p critPoint)
    have hS2 : neuronPreact p critPoint ^ 2 ≤ 49 * neuronMaxCoord p ^ 2 := by
      rw [← sq_abs (neuronPreact p critPoint)]
      calc |neuronPreact p critPoint| ^ 2 ≤ (7 * neuronMaxCoord p) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hpre_le 2
        _ = 49 * neuronMaxCoord p ^ 2 := by ring
    have hS4 : neuronPreact p critPoint ^ 4 ≤ 2401 * neuronMaxCoord p ^ 4 := by
      calc neuronPreact p critPoint ^ 4 = (neuronPreact p critPoint ^ 2) ^ 2 := by ring
        _ ≤ (49 * neuronMaxCoord p ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hS2 2
        _ = 2401 * neuronMaxCoord p ^ 4 := by ring
    have hw11_2 : p.1.1 ^ 2 ≤ neuronMaxCoord p ^ 2 := by
      rw [← sq_abs p.1.1]; exact pow_le_pow_left₀ (abs_nonneg _) hw11 2
    have hw2_2 : p.2.2 ^ 2 ≤ neuronMaxCoord p ^ 2 := by
      rw [← sq_abs p.2.2]; exact pow_le_pow_left₀ (abs_nonneg _) hw2 2
    have hd1_le : cubicReLUDeriv (neuronPreact p critPoint) ^ 2 ≤ 21609 * neuronMaxCoord p ^ 4 :=
      hd1_b.trans (by nlinarith)
    have hd2_le : cubicReLUSecondDeriv (neuronPreact p critPoint) ^ 2 ≤
        1764 * neuronMaxCoord p ^ 2 :=
      hd2_b.trans (by nlinarith)
    have hR24 : neuronMaxCoord p ^ 2 ≤ neuronMaxCoord p ^ 4 :=
      pow_le_pow_right₀ hR_ge1 (by omega)
    have hsum_ab : (p.1.1 * cubicReLUSecondDeriv (neuronPreact p critPoint) * 5 +
        cubicReLUDeriv (neuronPreact p critPoint)) ^ 2 ≤ 131418 * neuronMaxCoord p ^ 4 := by
      have h2ab : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
        nlinarith [sq_nonneg (a - b)]
      refine (h2ab _ _).trans ?_
      have ha2 : (p.1.1 * cubicReLUSecondDeriv (neuronPreact p critPoint) * 5) ^ 2 ≤
          44100 * neuronMaxCoord p ^ 4 := by
        calc (p.1.1 * cubicReLUSecondDeriv (neuronPreact p critPoint) * 5) ^ 2
            = 25 * (p.1.1 ^ 2 * cubicReLUSecondDeriv (neuronPreact p critPoint) ^ 2) := by ring
          _ ≤ 25 * (neuronMaxCoord p ^ 2 * (1764 * neuronMaxCoord p ^ 2)) := by
              gcongr
          _ = 44100 * neuronMaxCoord p ^ 4 := by ring
      linarith
    have ht1 : (p.2.2 * (p.1.1 * cubicReLUSecondDeriv (neuronPreact p critPoint) * 5 +
        cubicReLUDeriv (neuronPreact p critPoint))) ^ 2 ≤ 131418 * neuronMaxCoord p ^ 6 := by
      calc (p.2.2 * _) ^ 2 = p.2.2 ^ 2 * _ ^ 2 := by ring
        _ ≤ neuronMaxCoord p ^ 2 * (131418 * neuronMaxCoord p ^ 4) :=
            mul_le_mul hw2_2 hsum_ab (sq_nonneg _) (by positivity)
        _ = 131418 * neuronMaxCoord p ^ 6 := by ring
    have ht24 : (p.2.2 * p.1.1 * cubicReLUSecondDeriv (neuronPreact p critPoint)) ^ 2 ≤
        1764 * neuronMaxCoord p ^ 6 := by
      calc (p.2.2 * p.1.1 * cubicReLUSecondDeriv (neuronPreact p critPoint)) ^ 2
          = p.2.2 ^ 2 * (p.1.1 ^ 2 * cubicReLUSecondDeriv (neuronPreact p critPoint) ^ 2) := by ring
        _ ≤ neuronMaxCoord p ^ 2 * (neuronMaxCoord p ^ 2 * (1764 * neuronMaxCoord p ^ 2)) :=
            mul_le_mul hw2_2 (mul_le_mul hw11_2 hd2_le (sq_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = 1764 * neuronMaxCoord p ^ 6 := by ring
    have ht3 : (p.1.1 * cubicReLUDeriv (neuronPreact p critPoint)) ^ 2 ≤
        21609 * neuronMaxCoord p ^ 6 := by
      calc (p.1.1 * cubicReLUDeriv (neuronPreact p critPoint)) ^ 2
          = p.1.1 ^ 2 * cubicReLUDeriv (neuronPreact p critPoint) ^ 2 := by ring
        _ ≤ neuronMaxCoord p ^ 2 * (21609 * neuronMaxCoord p ^ 4) :=
            mul_le_mul hw11_2 hd1_le (sq_nonneg _) (by positivity)
        _ = 21609 * neuronMaxCoord p ^ 6 := by ring
    have htot_R : critQSummand p ≤ 20000000 * neuronMaxCoord p ^ 6 := by
      unfold critQSummand
      have ht2 : (p.2.2 * p.1.1 * cubicReLUSecondDeriv (neuronPreact p critPoint) * (1 / 2)) ^ 2 =
          (1 / 4) * (p.2.2 * p.1.1 * cubicReLUSecondDeriv (neuronPreact p critPoint)) ^ 2 := by
        ring
      rw [ht2]
      linarith [pow_nonneg (zero_le_one.trans hR_ge1) 6]
    exact htot_R.trans (mul_le_mul_of_nonneg_left
      (neuronMaxCoord_pow_le_domEnv (by omega) p) (by norm_num))
  have hint := (integrable_of_le_domEnv hcont hdom).1
  refine ⟨hint, ?_⟩
  obtain ⟨hm_box, hpos_box⟩ := critPosBox_meas_and_pos
  have hind_int : Integrable (critPosBox.indicator fun _ : NeuronParam ↦ (5625 : ℝ))
      neuronGaussianLaw := (integrable_const 5625).indicator hm_box
  have hind_le : ∀ p : NeuronParam,
      critPosBox.indicator (fun _ ↦ (5625 : ℝ)) p ≤ critQSummand p := fun p ↦ by
    by_cases hp : p ∈ critPosBox
    · rw [Set.indicator_of_mem hp]
      exact (critGateCoeff_pos_on_posBox hp).2
    · rw [Set.indicator_of_notMem hp]
      unfold critQSummand; positivity
  have hpos_val : 0 < ∫ p, critPosBox.indicator (fun _ ↦ (5625 : ℝ)) p ∂neuronGaussianLaw := by
    rw [integral_indicator hm_box, setIntegral_const, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos hpos_box.ne' (measure_ne_top _ _)) (by norm_num)
  exact hpos_val.trans_le (integral_mono hind_int hint hind_le)

private lemma gateSum_zero_on_posBox_null (n : ℕ) :
    pinnInitLaw {ω : PINNInitSample | ω.2 0 ∈ critPosBox ∧
      (∑ k ∈ Finset.range (n + 1),
        (ω.2 k).2.2 * (ω.2 k).1.1 * cubicReLUDeriv (neuronPreact (ω.2 k) critPoint)) = 0} = 0 := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  set P_seq := Measure.infinitePi fun _ : ℕ ↦ neuronGaussianLaw
  let a0 : (ℝ × ℝ) → ℝ → ℝ := fun u b1 ↦
    u.1 * cubicReLUDeriv (u.1 * critPoint 0 + u.2 * critPoint 1 + b1)
  let tailFn : (ℕ → NeuronParam) → ℝ := fun tail ↦
    ∑ k ∈ Finset.range n,
      (tail k).2.2 * (tail k).1.1 * cubicReLUDeriv (neuronPreact (tail k) critPoint)
  have ha0_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ a0 q.1 q.2) := by
    have hc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ a0 q.1 q.2) :=
      (continuous_fst.comp continuous_fst).mul (continuous_cubicReLU_and_derivs.2.1.comp
        ((((continuous_fst.comp continuous_fst).mul continuous_const).add
          ((continuous_snd.comp continuous_fst).mul continuous_const)).add continuous_snd))
    exact hc.measurable
  have htail_meas : Measurable tailFn := by
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    have hk := measurable_pi_apply (a := k) (X := fun _ : ℕ ↦ NeuronParam)
    have hpre : Measurable (fun tail : ℕ → NeuronParam ↦ neuronPreact (tail k) critPoint) :=
      (continuous_neuronPreact_at critPoint).measurable.comp hk
    exact ((((measurable_snd.comp measurable_snd).comp hk).mul
      ((measurable_fst.comp measurable_fst).comp hk)).mul
      (continuous_cubicReLU_and_derivs.2.1.measurable.comp hpre))
  let splitSeq : (ℕ → NeuronParam) → NeuronParam × (ℕ → NeuronParam) :=
    fun seq ↦ (seq 0, fun k ↦ seq (k + 1))
  have hsplit_meas : Measurable splitSeq :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1))
  have hsplit_law : P_seq.map splitSeq = neuronGaussianLaw.prod P_seq := by
    have hpair := TauCeti.Probability.infinitePi_map_pair_comp
      (P := fun _ : ℕ ↦ neuronGaussianLaw) (e := fun _ : Unit ↦ 0) (g := Nat.succ)
      Nat.succ_injective (by simp)
    let unUnit : (Unit → NeuronParam) × (ℕ → NeuronParam) → NeuronParam × (ℕ → NeuronParam) :=
      fun q ↦ (q.1 (), q.2)
    have hun_meas : Measurable unUnit :=
      ((measurable_pi_apply ()).comp measurable_fst).prodMk measurable_snd
    have hcomp : splitSeq = unUnit ∘
        fun seq : ℕ → NeuronParam ↦ (fun _ : Unit ↦ seq 0, fun k : ℕ ↦ seq (k + 1)) := rfl
    rw [hcomp, ← Measure.map_map hun_meas (by fun_prop), hpair]
    have heval0 : ((P_seq.map fun x (_ : Unit) ↦ x 0).map fun f : Unit → NeuronParam ↦ f ()) =
        neuronGaussianLaw := by
      rw [Measure.map_map (measurable_pi_apply ()) (by fun_prop)]
      exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ neuronGaussianLaw) 0
    have hpmap : unUnit = Prod.map (fun f : Unit → NeuronParam ↦ f ()) id := rfl
    rw [hpmap, ← Measure.map_prod_map _ _ (measurable_pi_apply ()) measurable_id, heval0,
      Measure.map_id]
  let S_prod : Set (NeuronParam × (ℕ → NeuronParam)) :=
    {q | q.1 ∈ critPosBox ∧ q.1.2.2 * a0 q.1.1 q.1.2.1 + tailFn q.2 = 0}
  have hS_meas : MeasurableSet S_prod := by
    change MeasurableSet ((Prod.fst ⁻¹' critPosBox) ∩
      {q : NeuronParam × (ℕ → NeuronParam) | q.1.2.2 * a0 q.1.1 q.1.2.1 + tailFn q.2 = 0})
    refine (critPosBox_meas_and_pos.1.preimage measurable_fst).inter ?_
    refine measurableSet_eq_fun ?_ measurable_const
    exact (((measurable_snd.comp measurable_snd).comp measurable_fst).mul
      (ha0_meas.comp (((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_snd).comp measurable_fst))))).add
      (htail_meas.comp measurable_snd)
  have hprod_zero : (neuronGaussianLaw.prod P_seq) S_prod = 0 := by
    rw [neuronGaussianLaw_def, ← Measure.prod_swap, Measure.map_apply measurable_swap hS_meas]
    rw [Measure.prod_apply (hS_meas.preimage measurable_swap)]
    refine (lintegral_eq_zero_iff
      (measurable_measure_prodMk_left (hS_meas.preimage measurable_swap))).mpr
      (ae_of_all _ fun tail ↦ ?_)
    dsimp only [Pi.zero_apply]
    set T_tail : Set NeuronParam :=
      {p | p ∈ critPosBox ∧ p.2.2 * a0 p.1 p.2.1 + tailFn tail = 0}
    have hT_eq : (Prod.mk tail ⁻¹' (Prod.swap ⁻¹' S_prod)) = T_tail := rfl
    have hT_meas : MeasurableSet T_tail := by
      rw [← hT_eq]
      exact (hS_meas.preimage measurable_swap).preimage measurable_prodMk_left
    rw [hT_eq, Measure.prod_apply hT_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hT_meas)).mpr
      (ae_of_all _ fun u ↦ ?_)
    dsimp only [Pi.zero_apply]
    have hu_meas : MeasurableSet (Prod.mk u ⁻¹' T_tail) :=
      hT_meas.preimage measurable_prodMk_left
    rw [Measure.prod_apply hu_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hu_meas)).mpr
      (ae_of_all _ fun b1 ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hub : u.1 ∈ Ioi (1 : ℝ) ∧ u.2 ∈ Ioi (0 : ℝ) ∧ b1 ∈ Ioi (0 : ℝ)
    · have hp_dummy : (u, (b1, (0 : ℝ))) ∈ critPosBox := ⟨⟨hub.1, hub.2.1⟩, ⟨hub.2.2, trivial⟩⟩
      have ha0_pos : 75 < a0 u b1 := by
        simpa only [a0, neuronPreact_def] using (critGateCoeff_pos_on_posBox hp_dummy).1
      have ha0_ne : a0 u b1 ≠ 0 := by linarith
      have hsub_sing : Prod.mk b1 ⁻¹' (Prod.mk u ⁻¹' T_tail) ⊆ {-tailFn tail / a0 u b1} := by
        intro w2 hw2
        have heq : w2 * a0 u b1 + tailFn tail = 0 := hw2.2
        rw [Set.mem_singleton_iff, eq_div_iff ha0_ne]
        linarith
      exact measure_mono_null hsub_sing (measure_singleton _)
    · have hempty : Prod.mk b1 ⁻¹' (Prod.mk u ⁻¹' T_tail) = ∅ := by
        ext w2
        simp only [Set.mem_preimage, T_tail, critPosBox, Set.mem_ofPred_eq, Set.mem_prod,
          Set.mem_univ, and_true, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨⟨hu1, hu2⟩, hb1⟩, _⟩
        exact hub ⟨hu1, hu2, hb1⟩
      rw [hempty, measure_empty]
  have hseq_zero : P_seq (splitSeq ⁻¹' S_prod) = 0 := by
    rw [← Measure.map_apply hsplit_meas hS_meas, hsplit_law]
    exact hprod_zero
  have htarget_sub : {ω : PINNInitSample | ω.2 0 ∈ critPosBox ∧
      (∑ k ∈ Finset.range (n + 1),
        (ω.2 k).2.2 * (ω.2 k).1.1 * cubicReLUDeriv (neuronPreact (ω.2 k) critPoint)) = 0} ⊆
      Prod.snd ⁻¹' (splitSeq ⁻¹' S_prod) := by
    intro ω ⟨h0, hsum⟩
    rw [Finset.sum_range_succ'] at hsum
    rw [neuronPreact_def] at hsum
    exact ⟨h0, by dsimp only [a0, tailFn]; linarith⟩
  have hsnd_mp : MeasurePreserving Prod.snd pinnInitLaw P_seq := by
    rw [pinnInitLaw_def]
    exact measurePreserving_snd
  have hsnd_null : pinnInitLaw (Prod.snd ⁻¹' (splitSeq ⁻¹' S_prod)) = 0 :=
    hsnd_mp.quasiMeasurePreserving.preimage_null hseq_zero
  exact measure_mono_null htarget_sub hsnd_null

/-- **Erratum 3 Counterexample (`main.tex:456-463`, Theorem 3 `\label{thm:ntk}`)**:
at the paper's exact experimental parameter regime
$(\beta, \gamma, \mu, \ell_x, \ell_y, N_x, N_y) = (2, 10, 1/100, 20, 99/100, 1, 1)$ and interior
residual point $z_* = (5, 1/2) \in [0, N_x \ell_x] \times [N_y \mu, N_y(\mu + \ell_y)]$, there
does **not** exist any deterministic constant $c \in \mathbb{R}$ to which
$\mathrm{Tr}(K_{rr}(0)) / N_r$ converges in probability (`TendstoInMeasure pinnInitLaw`) as the
hidden width $d_1 \to \infty$. -/
theorem not_tendstoInMeasure_const_ntkResidualTrace :
    stateVec 5 (1 / 2) ∈ scaledRestrictedDomain (1 / 100) 20 (99 / 100) 1 1 ∧
      ¬ ∃ c : ℝ, TendstoInMeasure pinnInitLaw
        (fun d₁ ω ↦
          ntkResidualTraceAvg 2 10 1 1 (d₁ + 1) (fun _ : Fin 1 ↦ stateVec 5 (1 / 2)) ω)
        atTop (fun _ ↦ c) := by
  change critPoint ∈ scaledRestrictedDomain (1 / 100) 20 (99 / 100) 1 1 ∧
    ¬ ∃ c : ℝ, TendstoInMeasure pinnInitLaw
      (fun d₁ ω ↦ ntkResidualTraceAvg 2 10 1 1 (d₁ + 1) (fun _ : Fin 1 ↦ critPoint) ω)
      atTop (fun _ ↦ c)
  have hmem : critPoint ∈ scaledRestrictedDomain (1 / 100) 20 (99 / 100) 1 1 := by
    rw [mem_scaledRestrictedDomain_iff]
    unfold critPoint
    simp only [stateVec_zero, stateVec_one, Set.mem_Icc]
    norm_num
  refine ⟨hmem, ?_⟩
  rintro ⟨c, hconv⟩
  obtain ⟨ns, hns_mono, hae_c⟩ := hconv.exists_seq_tendsto_ae
  have hae_neg_c : ∀ᵐ ω ∂pinnInitLaw,
      Tendsto (fun i : ℕ ↦ ntkResidualTraceAvg 2 10 1 1 (ns i + 1) (fun _ : Fin 1 ↦ critPoint)
        (negSampleW2 ω)) atTop (𝓝 c) :=
    measurePreserving_negSampleW2.quasiMeasurePreserving.ae hae_c
  obtain ⟨hq_int, hq_pos⟩ := critQSummand_integrable_and_pos
  have hq_meas : Measurable critQSummand := by
    have hc_pre := continuous_neuronPreact_at critPoint
    have hc_d1 := continuous_cubicReLU_and_derivs.2.1.comp hc_pre
    have hc_d2 := continuous_cubicReLU_and_derivs.2.2.comp hc_pre
    have hc_w11 : Continuous (fun p : NeuronParam ↦ p.1.1) := continuous_fst.comp continuous_fst
    have hc_w2 : Continuous (fun p : NeuronParam ↦ p.2.2) := continuous_snd.comp continuous_snd
    exact (((((hc_w2.mul (((hc_w11.mul hc_d2).mul continuous_const).add hc_d1)).pow 2).add
      ((((hc_w2.mul hc_w11).mul hc_d2).mul continuous_const).pow 2)).add
      ((hc_w11.mul hc_d1).pow 2)).add
      (((hc_w2.mul hc_w11).mul hc_d2).pow 2)).measurable
  obtain ⟨hae_q, _⟩ := ae_and_tendstoInMeasure_empAvg hq_meas hq_int
  have hae_nz : ∀ᵐ ω ∂pinnInitLaw, ∀ n : ℕ, ω.2 0 ∈ critPosBox →
      (∑ k ∈ Finset.range (n + 1),
        (ω.2 k).2.2 * (ω.2 k).1.1 * cubicReLUDeriv (neuronPreact (ω.2 k) critPoint)) ≠ 0 := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    convert gateSum_zero_on_posBox_null n using 2
    ext ω; simp [not_imp]
  have hE0_pos : 0 < pinnInitLaw {ω : PINNInitSample | ω.2 0 ∈ critPosBox} := by
    have hm0 : Measurable fun ω : PINNInitSample ↦ ω.2 0 :=
      (measurable_pi_apply 0).comp measurable_snd
    have hsnd_mp : MeasurePreserving Prod.snd pinnInitLaw
        (Measure.infinitePi fun _ : ℕ ↦ neuronGaussianLaw) := by
      rw [pinnInitLaw_def]
      exact measurePreserving_snd
    have hmp0 : MeasurePreserving (fun ω : PINNInitSample ↦ ω.2 0)
        pinnInitLaw neuronGaussianLaw :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ neuronGaussianLaw) 0).comp hsnd_mp
    have heq : pinnInitLaw {ω : PINNInitSample | ω.2 0 ∈ critPosBox} =
        neuronGaussianLaw critPosBox := by
      rw [← hmp0.map_eq, Measure.map_apply hm0 critPosBox_meas_and_pos.1]
      rfl
    rw [heq]
    exact critPosBox_meas_and_pos.2
  have hae_all := hae_c.and (hae_neg_c.and (hae_q.and hae_nz))
  set Good : Set PINNInitSample :=
    {ω | Tendsto (fun i ↦ ntkResidualTraceAvg 2 10 1 1 (ns i + 1) (fun _ : Fin 1 ↦ critPoint) ω)
          atTop (𝓝 c) ∧
      Tendsto (fun i ↦ ntkResidualTraceAvg 2 10 1 1 (ns i + 1) (fun _ : Fin 1 ↦ critPoint)
          (negSampleW2 ω)) atTop (𝓝 c) ∧
      Tendsto (fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), critQSummand (ω.2 k))
          atTop (𝓝 (∫ p, critQSummand p ∂neuronGaussianLaw)) ∧
      ∀ n : ℕ, ω.2 0 ∈ critPosBox →
        (∑ k ∈ Finset.range (n + 1),
          (ω.2 k).2.2 * (ω.2 k).1.1 * cubicReLUDeriv (neuronPreact (ω.2 k) critPoint)) ≠ 0}
  have hinter_pos : 0 < pinnInitLaw ({ω | ω.2 0 ∈ critPosBox} ∩ Good) := by
    have hnull_compl : pinnInitLaw Goodᶜ = 0 := ae_iff.mp hae_all
    by_contra hzero
    have heq0 : pinnInitLaw ({ω | ω.2 0 ∈ critPosBox} ∩ Good) = 0 :=
      le_antisymm (not_lt.mp hzero) zero_le
    have hle : pinnInitLaw {ω | ω.2 0 ∈ critPosBox} ≤ 0 := by
      calc pinnInitLaw {ω | ω.2 0 ∈ critPosBox}
          ≤ pinnInitLaw (({ω | ω.2 0 ∈ critPosBox} ∩ Good) ∪ Goodᶜ) :=
            measure_mono fun ω hω ↦ by
              by_cases hG : ω ∈ Good
              · exact Or.inl ⟨hω, hG⟩
              · exact Or.inr hG
        _ ≤ pinnInitLaw ({ω | ω.2 0 ∈ critPosBox} ∩ Good) + pinnInitLaw Goodᶜ :=
            measure_union_le _ _
        _ ≤ 0 + 0 := add_le_add (le_of_eq heq0) (le_of_eq hnull_compl)
        _ = 0 := add_zero 0
    exact (not_le_of_gt hE0_pos) hle
  obtain ⟨ω₀, hω₀_box, hlim1, hlim2, hlim_q, hnz_gate⟩ := nonempty_of_measure_ne_zero hinter_pos.ne'
  have hdiff_zero : Tendsto (fun i : ℕ ↦
      |ntkResidualTraceAvg 2 10 1 1 (ns i + 1) (fun _ : Fin 1 ↦ critPoint) ω₀ -
        ntkResidualTraceAvg 2 10 1 1 (ns i + 1) (fun _ : Fin 1 ↦ critPoint) (negSampleW2 ω₀)|)
      atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hlim1.sub hlim2).abs
  have hdiff_eq : ∀ i : ℕ,
      |ntkResidualTraceAvg 2 10 1 1 (ns i + 1) (fun _ : Fin 1 ↦ critPoint) ω₀ -
        ntkResidualTraceAvg 2 10 1 1 (ns i + 1) (fun _ : Fin 1 ↦ critPoint) (negSampleW2 ω₀)| =
      75 * (((ns i + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (ns i + 1), critQSummand (ω₀.2 k)) := by
    intro i
    rw [ntkResidualTraceAvg_critPoint_factor, ntkResidualTraceAvg_critPoint_factor]
    have hq_inv : (∑ k ∈ Finset.range (ns i + 1), critQSummand ((negSampleW2 ω₀).2 k)) =
        ∑ k ∈ Finset.range (ns i + 1), critQSummand (ω₀.2 k) :=
      Finset.sum_congr rfl fun k _ ↦ critQSummand_negNeuronW2 (ω₀.2 k)
    rw [hq_inv]
    set Q_val := ((ns i + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (ns i + 1), critQSummand (ω₀.2 k)
    have hQ_nn : 0 ≤ Q_val :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by unfold critQSummand; positivity)
    let G_sum := ∑ k ∈ Finset.range (ns i + 1),
      (ω₀.2 k).2.2 * (ω₀.2 k).1.1 * cubicReLUDeriv (neuronPreact (ω₀.2 k) critPoint)
    have hG1 : ntkGateIndicator (ns i + 1) critPoint ω₀ = if 0 ≤ G_sum then 1 else 0 := rfl
    have hG_neg : (∑ k ∈ Finset.range (ns i + 1),
        ((negSampleW2 ω₀).2 k).2.2 * ((negSampleW2 ω₀).2 k).1.1 *
          cubicReLUDeriv (neuronPreact ((negSampleW2 ω₀).2 k) critPoint)) = -G_sum := by
      dsimp only [G_sum, negSampleW2, negNeuronW2]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hp : neuronPreact ((ω₀.2 k).1, ((ω₀.2 k).2.1, -(ω₀.2 k).2.2)) critPoint =
          neuronPreact (ω₀.2 k) critPoint := by simp [neuronPreact_def]
      rw [hp]; ring
    have hG2 : ntkGateIndicator (ns i + 1) critPoint (negSampleW2 ω₀) =
        if 0 ≤ -G_sum then 1 else 0 := by
      unfold ntkGateIndicator; rw [hG_neg]
    have hG_nz : G_sum ≠ 0 := hnz_gate (ns i) hω₀_box
    rw [hG1, hG2]
    rcases lt_or_gt_of_ne hG_nz with hlt | hgt
    · split_ifs
      · linarith
      · linarith
      · rw [show (5 + 5 * (0 : ℝ)) ^ 2 * Q_val - (5 + 5 * 1) ^ 2 * Q_val = -(75 * Q_val) by ring,
          abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hQ_nn)]
      · linarith
    · split_ifs
      · linarith
      · rw [show (5 + 5 * (1 : ℝ)) ^ 2 * Q_val - (5 + 5 * 0) ^ 2 * Q_val = 75 * Q_val by ring,
          abs_of_nonneg (mul_nonneg (by norm_num) hQ_nn)]
      · linarith
      · linarith
  have hdiff_pos_lim : Tendsto (fun i : ℕ ↦
      |ntkResidualTraceAvg 2 10 1 1 (ns i + 1) (fun _ : Fin 1 ↦ critPoint) ω₀ -
        ntkResidualTraceAvg 2 10 1 1 (ns i + 1) (fun _ : Fin 1 ↦ critPoint) (negSampleW2 ω₀)|)
      atTop (𝓝 (75 * ∫ p, critQSummand p ∂neuronGaussianLaw)) :=
    ((hlim_q.comp hns_mono.tendsto_atTop).const_mul 75).congr fun i ↦ (hdiff_eq i).symm
  have heq_zero := tendsto_nhds_unique hdiff_pos_lim hdiff_zero
  linarith

/-- Standing-hypothesis witness for Erratum 3 (`not_tendstoInMeasure_const_ntkResidualTrace`):
confirms simultaneous satisfiability of $\beta, \gamma, \mu, \ell_x, \ell_y, N_x, N_y > 0$ and
interior domain membership in `scaledRestrictedDomain`. -/
theorem ntkResidualTrace_standing_nonvacuous :
    ∃ (β γ μ ℓ_x ℓ_y N_x N_y : ℝ) (x_r : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 < ℓ_x ∧ 0 < ℓ_y ∧ 0 < N_x ∧ 0 < N_y ∧
      (∀ i, x_r i ∈ scaledRestrictedDomain μ ℓ_x ℓ_y N_x N_y) ∧
      ¬ ∃ c : ℝ, TendstoInMeasure pinnInitLaw
        (fun d₁ ω ↦ ntkResidualTraceAvg β γ N_x N_y (d₁ + 1) x_r ω) atTop (fun _ ↦ c) :=
  ⟨2, 10, 1 / 100, 20, 99 / 100, 1, 1, fun _ ↦ stateVec 5 (1 / 2),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ not_tendstoInMeasure_const_ntkResidualTrace.1,
    not_tendstoInMeasure_const_ntkResidualTrace.2⟩

/-! ### 6. Both Sharp Repairs of Theorem 3 (`\mathcal{D}^0` Convergence & `\mathcal{D}` Upper
Envelope) -/

/-- Single-neuron residual NTK summand for the **linear** immediate-vaccination operator
$\mathcal{D}^0 = \beta \frac{xy}{N_y}\partial_x + x\partial_x + (\gamma - \beta \frac{x}{N_x}) y
\partial_y$ (`\eqref{eq:u0}`, equivalent to fixed $\delta \equiv 1$). -/
noncomputable def ntkLinearResidualNeuronSummand (β γ N_x N_y : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (p : NeuronParam) : ℝ :=
  ((β * z 0 * z 1 / N_y + z 0) * p.2.2 *
      (p.1.1 * cubicReLUSecondDeriv (neuronPreact p z) * z 0 +
        cubicReLUDeriv (neuronPreact p z)) +
    (γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 *
      cubicReLUSecondDeriv (neuronPreact p z) * z 0) ^ 2 +
  ((β * z 0 * z 1 / N_y + z 0) * p.2.2 * p.1.1 *
      cubicReLUSecondDeriv (neuronPreact p z) * z 1 +
    (γ - β * z 0 / N_x) * z 1 * p.2.2 *
      (p.1.2 * cubicReLUSecondDeriv (neuronPreact p z) * z 1 +
        cubicReLUDeriv (neuronPreact p z))) ^ 2 +
  ((β * z 0 * z 1 / N_y + z 0) * p.1.1 * cubicReLUDeriv (neuronPreact p z) +
    (γ - β * z 0 / N_x) * z 1 * p.1.2 * cubicReLUDeriv (neuronPreact p z)) ^ 2 +
  ((β * z 0 * z 1 / N_y + z 0) * p.2.2 * p.1.1 *
      cubicReLUSecondDeriv (neuronPreact p z) +
    (γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 *
      cubicReLUSecondDeriv (neuronPreact p z)) ^ 2

/-- Empirical residual NTK trace $\frac{\mathrm{Tr}(K_{rr}^0(0))}{N_r}$ for the linear operator
$\mathcal{D}^0$. -/
noncomputable def ntkLinearResidualTraceAvg (β γ N_x N_y : ℝ) (d₁ : ℕ) {N_r : ℕ}
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2)) (ω : PINNInitSample) : ℝ :=
  (N_r : ℝ)⁻¹ * ∑ i : Fin N_r,
    (d₁ : ℝ)⁻¹ * ∑ k ∈ Finset.range d₁,
      ntkLinearResidualNeuronSummand β γ N_x N_y (x_r i) (ω.2 k)

/-- Infinite-width deterministic residual NTK limit for the linear operator $\mathcal{D}^0$. -/
noncomputable def ntkLinearResidualDeterministicLimit (β γ N_x N_y : ℝ) {N_r : ℕ}
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (N_r : ℝ)⁻¹ * ∑ i : Fin N_r,
    ∫ p, ntkLinearResidualNeuronSummand β γ N_x N_y (x_r i) p ∂neuronGaussianLaw

/-- Single-neuron power-mean upper-envelope summand from the proof of Theorem 3
(`main.tex:584, 634, 665, 705`): bounds both the nonlinear HJB residual kernel ($\delta \in
\{0, 1\}$) and the linear $\mathcal{D}^0$ residual kernel ($\delta = 1$) pointwise! -/
noncomputable def ntkResidualUpperNeuronSummand (β γ N_x N_y : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (p : NeuronParam) : ℝ :=
  let s := neuronPreact p z
  5 * ((β * z 0 * z 1 / N_y * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 0) ^ 2 +
      (β * z 0 * z 1 / N_y * p.2.2 * cubicReLUDeriv s) ^ 2 +
      (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 0) ^ 2 +
      (z 0 * p.2.2 * cubicReLUDeriv s) ^ 2 +
      ((γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 * cubicReLUSecondDeriv s * z 0) ^ 2) +
  4 * ((β * z 0 * z 1 / N_y * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 1) ^ 2 +
      (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 1) ^ 2 +
      ((γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 * cubicReLUSecondDeriv s * z 1) ^ 2 +
      ((γ - β * z 0 / N_x) * z 1 * p.2.2 * cubicReLUDeriv s) ^ 2) +
  3 * ((β * z 0 * z 1 / N_y * p.1.1 * cubicReLUDeriv s) ^ 2 +
      (z 0 * p.1.1 * cubicReLUDeriv s) ^ 2 +
      ((γ - β * z 0 / N_x) * z 1 * p.1.2 * cubicReLUDeriv s) ^ 2) +
  3 * ((β * z 0 * z 1 / N_y * p.2.2 * p.1.1 * cubicReLUSecondDeriv s) ^ 2 +
      (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s) ^ 2 +
      ((γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 * cubicReLUSecondDeriv s) ^ 2)

/-- Empirical power-mean upper envelope for $\frac{\mathrm{Tr}(K_{rr}(0))}{N_r}$
(`main.tex:584, 634, 665, 705`). -/
noncomputable def ntkResidualUpperEnvelope (β γ N_x N_y : ℝ) (d₁ : ℕ) {N_r : ℕ}
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2)) (ω : PINNInitSample) : ℝ :=
  (N_r : ℝ)⁻¹ * ∑ i : Fin N_r,
    (d₁ : ℝ)⁻¹ * ∑ k ∈ Finset.range d₁,
      ntkResidualUpperNeuronSummand β γ N_x N_y (x_r i) (ω.2 k)

/-- Deterministic infinite-width limit of `ntkResidualUpperEnvelope` (`main.tex:586-728`). -/
noncomputable def ntkResidualUpperDeterministic (β γ N_x N_y : ℝ) {N_r : ℕ}
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (N_r : ℝ)⁻¹ * ∑ i : Fin N_r,
    ∫ p, ntkResidualUpperNeuronSummand β γ N_x N_y (x_r i) p ∂neuronGaussianLaw

/-- Explicit degree-3 homogeneous polynomial $P(N_x, N_y) = N_x^6 + N_x^4 N_y^2 + N_x^2 N_y^4 +
N_y^6$ in $(N_x^2, N_y^2)$ with positive coefficients (`main.tex:460, 728`). -/
def ntkHomogPoly (N_x N_y : ℝ) : ℝ :=
  N_x ^ 6 + N_x ^ 4 * N_y ^ 2 + N_x ^ 2 * N_y ^ 4 + N_y ^ 6

/-- Definitional expansion of `ntkHomogPoly`. -/
lemma ntkHomogPoly_def (N_x N_y : ℝ) :
    ntkHomogPoly N_x N_y = N_x ^ 6 + N_x ^ 4 * N_y ^ 2 + N_x ^ 2 * N_y ^ 4 + N_y ^ 6 := by rfl

/-- `ntkHomogPoly` is degree-6 homogeneous (degree-3 homogeneous in $(N_x^2, N_y^2)$):
$P(t N_x, t N_y) = t^6 P(N_x, N_y)$. -/
theorem ntkHomogPoly_smul (t N_x N_y : ℝ) :
    ntkHomogPoly (t * N_x) (t * N_y) = t ^ 6 * ntkHomogPoly N_x N_y := by
  unfold ntkHomogPoly; ring

private lemma sq_sum_five_le (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e),
    sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (d - e)]

private lemma sq_sum_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma sq_sum_three_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

/-- Pointwise power-mean domination (`main.tex:584, 634, 665, 705`):
for every width $d_1 \in \mathbb{N}$ and initialization sample $\omega$, both
`ntkResidualTraceAvg` and `ntkLinearResidualTraceAvg` are nonnegative and bounded above by
`ntkResidualUpperEnvelope`. -/
theorem ntkResidualTraceAvg_le_upperEnvelope (β γ N_x N_y : ℝ) (d₁ : ℕ) {N_r : ℕ}
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2)) (ω : PINNInitSample) :
    0 ≤ ntkResidualTraceAvg β γ N_x N_y d₁ x_r ω ∧
      ntkResidualTraceAvg β γ N_x N_y d₁ x_r ω ≤
        ntkResidualUpperEnvelope β γ N_x N_y d₁ x_r ω ∧
      (∀ p : NeuronParam, ∀ z : EuclideanSpace ℝ (Fin 2),
        0 ≤ ntkLinearResidualNeuronSummand β γ N_x N_y z p ∧
          ntkLinearResidualNeuronSummand β γ N_x N_y z p ≤
            ntkResidualUpperNeuronSummand β γ N_x N_y z p) := by
  have hdelta_bound : ∀ δ : ℝ, δ ^ 2 ≤ 1 → ∀ z : EuclideanSpace ℝ (Fin 2), ∀ p : NeuronParam,
      ((β * z 0 * z 1 / N_y * p.2.2 *
          (p.1.1 * cubicReLUSecondDeriv (neuronPreact p z) * z 0 +
            cubicReLUDeriv (neuronPreact p z)) +
        δ * z 0 * p.2.2 *
          (p.1.1 * cubicReLUSecondDeriv (neuronPreact p z) * z 0 +
            cubicReLUDeriv (neuronPreact p z)) +
        (γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 *
          cubicReLUSecondDeriv (neuronPreact p z) * z 0) ^ 2 +
      (β * z 0 * z 1 / N_y * p.2.2 * p.1.1 *
          cubicReLUSecondDeriv (neuronPreact p z) * z 1 +
        δ * z 0 * p.2.2 * p.1.1 *
          cubicReLUSecondDeriv (neuronPreact p z) * z 1 +
        (γ - β * z 0 / N_x) * z 1 * p.2.2 *
          (p.1.2 * cubicReLUSecondDeriv (neuronPreact p z) * z 1 +
            cubicReLUDeriv (neuronPreact p z))) ^ 2 +
      (β * z 0 * z 1 / N_y * p.1.1 * cubicReLUDeriv (neuronPreact p z) +
        δ * z 0 * p.1.1 * cubicReLUDeriv (neuronPreact p z) +
        (γ - β * z 0 / N_x) * z 1 * p.1.2 * cubicReLUDeriv (neuronPreact p z)) ^ 2 +
      (β * z 0 * z 1 / N_y * p.2.2 * p.1.1 * cubicReLUSecondDeriv (neuronPreact p z) +
        δ * z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv (neuronPreact p z) +
        (γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 *
          cubicReLUSecondDeriv (neuronPreact p z)) ^ 2) ≤
      ntkResidualUpperNeuronSummand β γ N_x N_y z p := by
    intro δ hδ z p
    set s := neuronPreact p z
    have hb1 : (β * z 0 * z 1 / N_y * p.2.2 * (p.1.1 * cubicReLUSecondDeriv s * z 0 +
          cubicReLUDeriv s) +
        δ * z 0 * p.2.2 * (p.1.1 * cubicReLUSecondDeriv s * z 0 + cubicReLUDeriv s) +
        (γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 * cubicReLUSecondDeriv s * z 0) ^ 2 ≤
        5 * ((β * z 0 * z 1 / N_y * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 0) ^ 2 +
          (β * z 0 * z 1 / N_y * p.2.2 * cubicReLUDeriv s) ^ 2 +
          (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 0) ^ 2 +
          (z 0 * p.2.2 * cubicReLUDeriv s) ^ 2 +
          ((γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 * cubicReLUSecondDeriv s * z 0) ^ 2) := by
      have h5 := sq_sum_five_le
        (β * z 0 * z 1 / N_y * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 0)
        (β * z 0 * z 1 / N_y * p.2.2 * cubicReLUDeriv s)
        (δ * (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 0))
        (δ * (z 0 * p.2.2 * cubicReLUDeriv s))
        ((γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 * cubicReLUSecondDeriv s * z 0)
      have heq : (β * z 0 * z 1 / N_y * p.2.2 * (p.1.1 * cubicReLUSecondDeriv s * z 0 +
            cubicReLUDeriv s) +
          δ * z 0 * p.2.2 * (p.1.1 * cubicReLUSecondDeriv s * z 0 + cubicReLUDeriv s) +
          (γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 * cubicReLUSecondDeriv s * z 0) =
          (β * z 0 * z 1 / N_y * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 0 +
            β * z 0 * z 1 / N_y * p.2.2 * cubicReLUDeriv s +
            δ * (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 0) +
            δ * (z 0 * p.2.2 * cubicReLUDeriv s) +
            (γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 * cubicReLUSecondDeriv s * z 0) := by ring
      rw [heq]
      refine h5.trans ?_
      have hd_a : (δ * (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 0)) ^ 2 ≤
          (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 0) ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hδ
      have hd_b : (δ * (z 0 * p.2.2 * cubicReLUDeriv s)) ^ 2 ≤
          (z 0 * p.2.2 * cubicReLUDeriv s) ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hδ
      linarith
    have hb2 : (β * z 0 * z 1 / N_y * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 1 +
        δ * z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 1 +
        (γ - β * z 0 / N_x) * z 1 * p.2.2 * (p.1.2 * cubicReLUSecondDeriv s * z 1 +
          cubicReLUDeriv s)) ^ 2 ≤
        4 * ((β * z 0 * z 1 / N_y * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 1) ^ 2 +
          (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 1) ^ 2 +
          ((γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 * cubicReLUSecondDeriv s * z 1) ^ 2 +
          ((γ - β * z 0 / N_x) * z 1 * p.2.2 * cubicReLUDeriv s) ^ 2) := by
      have h4 := sq_sum_four_le
        (β * z 0 * z 1 / N_y * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 1)
        (δ * (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 1))
        ((γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 * cubicReLUSecondDeriv s * z 1)
        ((γ - β * z 0 / N_x) * z 1 * p.2.2 * cubicReLUDeriv s)
      have heq : (β * z 0 * z 1 / N_y * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 1 +
          δ * z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 1 +
          (γ - β * z 0 / N_x) * z 1 * p.2.2 * (p.1.2 * cubicReLUSecondDeriv s * z 1 +
            cubicReLUDeriv s)) =
          (β * z 0 * z 1 / N_y * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 1 +
            δ * (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 1) +
            (γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 * cubicReLUSecondDeriv s * z 1 +
            (γ - β * z 0 / N_x) * z 1 * p.2.2 * cubicReLUDeriv s) := by ring
      rw [heq]
      refine h4.trans ?_
      have hd_a : (δ * (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 1)) ^ 2 ≤
          (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s * z 1) ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hδ
      linarith
    have hb3 : (β * z 0 * z 1 / N_y * p.1.1 * cubicReLUDeriv s +
        δ * z 0 * p.1.1 * cubicReLUDeriv s +
        (γ - β * z 0 / N_x) * z 1 * p.1.2 * cubicReLUDeriv s) ^ 2 ≤
        3 * ((β * z 0 * z 1 / N_y * p.1.1 * cubicReLUDeriv s) ^ 2 +
          (z 0 * p.1.1 * cubicReLUDeriv s) ^ 2 +
          ((γ - β * z 0 / N_x) * z 1 * p.1.2 * cubicReLUDeriv s) ^ 2) := by
      refine (sq_sum_three_le _ _ _).trans ?_
      have hd_a : (δ * z 0 * p.1.1 * cubicReLUDeriv s) ^ 2 ≤
          (z 0 * p.1.1 * cubicReLUDeriv s) ^ 2 := by
        have hm : (δ * z 0 * p.1.1 * cubicReLUDeriv s) ^ 2 =
            δ ^ 2 * (z 0 * p.1.1 * cubicReLUDeriv s) ^ 2 := by ring
        rw [hm]; exact mul_le_of_le_one_left (sq_nonneg _) hδ
      linarith
    have hb4 : (β * z 0 * z 1 / N_y * p.2.2 * p.1.1 * cubicReLUSecondDeriv s +
        δ * z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s +
        (γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 * cubicReLUSecondDeriv s) ^ 2 ≤
        3 * ((β * z 0 * z 1 / N_y * p.2.2 * p.1.1 * cubicReLUSecondDeriv s) ^ 2 +
          (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s) ^ 2 +
          ((γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 * cubicReLUSecondDeriv s) ^ 2) := by
      refine (sq_sum_three_le _ _ _).trans ?_
      have hd_a : (δ * z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s) ^ 2 ≤
          (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s) ^ 2 := by
        have hm : (δ * z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s) ^ 2 =
            δ ^ 2 * (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv s) ^ 2 := by ring
        rw [hm]; exact mul_le_of_le_one_left (sq_nonneg _) hδ
      linarith
    unfold ntkResidualUpperNeuronSummand
    dsimp only [s] at hb1 hb2 hb3 hb4 ⊢
    linarith
  have hlin_pt : ∀ p : NeuronParam, ∀ z : EuclideanSpace ℝ (Fin 2),
      0 ≤ ntkLinearResidualNeuronSummand β γ N_x N_y z p ∧
        ntkLinearResidualNeuronSummand β γ N_x N_y z p ≤
          ntkResidualUpperNeuronSummand β γ N_x N_y z p := fun p z ↦ by
    refine ⟨by unfold ntkLinearResidualNeuronSummand; positivity, ?_⟩
    have h1 := hdelta_bound 1 (by norm_num) z p
    refine (le_of_eq ?_).trans h1
    unfold ntkLinearResidualNeuronSummand
    ring
  refine ⟨?_, ?_, hlin_pt⟩
  · unfold ntkResidualTraceAvg ntkResidualDiag
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by positivity)
  · unfold ntkResidualTraceAvg ntkResidualUpperEnvelope
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg N_r))
    unfold ntkResidualDiag
    rw [add_zero, ← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg d₁))
    have hδ_sq : ntkGateIndicator d₁ (x_r i) ω ^ 2 ≤ 1 := by
      unfold ntkGateIndicator; split_ifs <;> norm_num
    exact hdelta_bound (ntkGateIndicator d₁ (x_r i) ω) hδ_sq (x_r i) (ω.2 k)

private lemma ntkResidualUpperNeuronSummand_cont_and_bound (β γ N_x N_y : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    let Kz : ℝ := max 1 (max (|β * z 0 * z 1 / N_y|) (max (|z 0|) (|(γ - β * z 0 / N_x) * z 1|)))
    let Sz : ℝ := |z 0| + |z 1| + 1
    Continuous (ntkResidualUpperNeuronSummand β γ N_x N_y z) ∧
      ∀ p : NeuronParam, |ntkResidualUpperNeuronSummand β γ N_x N_y z p| ≤
        (500000 * Kz ^ 2 * Sz ^ 4) * neuronDomEnv p := by
  intro Kz Sz
  have hc_pre := continuous_neuronPreact_at z
  have hc_d1 := continuous_cubicReLU_and_derivs.2.1.comp hc_pre
  have hc_d2 := continuous_cubicReLU_and_derivs.2.2.comp hc_pre
  have hc_w11 : Continuous (fun p : NeuronParam ↦ p.1.1) := continuous_fst.comp continuous_fst
  have hc_w12 : Continuous (fun p : NeuronParam ↦ p.1.2) := continuous_snd.comp continuous_fst
  have hc_w2 : Continuous (fun p : NeuronParam ↦ p.2.2) := continuous_snd.comp continuous_snd
  have hcont : Continuous (ntkResidualUpperNeuronSummand β γ N_x N_y z) := by
    have hb1 : Continuous (fun p : NeuronParam ↦
        5 * ((β * z 0 * z 1 / N_y * p.2.2 * p.1.1 *
              cubicReLUSecondDeriv (neuronPreact p z) * z 0) ^ 2 +
            (β * z 0 * z 1 / N_y * p.2.2 * cubicReLUDeriv (neuronPreact p z)) ^ 2 +
            (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv (neuronPreact p z) * z 0) ^ 2 +
            (z 0 * p.2.2 * cubicReLUDeriv (neuronPreact p z)) ^ 2 +
            ((γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 *
              cubicReLUSecondDeriv (neuronPreact p z) * z 0) ^ 2)) :=
      continuous_const.mul
        (((((((((continuous_const.mul hc_w2).mul hc_w11).mul hc_d2).mul continuous_const).pow 2).add
          (((continuous_const.mul hc_w2).mul hc_d1).pow 2)).add
          (((((continuous_const.mul hc_w2).mul hc_w11).mul hc_d2).mul continuous_const).pow 2)).add
          (((continuous_const.mul hc_w2).mul hc_d1).pow 2)).add
          (((((continuous_const.mul hc_w2).mul hc_w12).mul hc_d2).mul continuous_const).pow 2))
    have hb2 : Continuous (fun p : NeuronParam ↦
        4 * ((β * z 0 * z 1 / N_y * p.2.2 * p.1.1 *
              cubicReLUSecondDeriv (neuronPreact p z) * z 1) ^ 2 +
            (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv (neuronPreact p z) * z 1) ^ 2 +
            ((γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 *
              cubicReLUSecondDeriv (neuronPreact p z) * z 1) ^ 2 +
            ((γ - β * z 0 / N_x) * z 1 * p.2.2 * cubicReLUDeriv (neuronPreact p z)) ^ 2)) :=
      continuous_const.mul
        ((((((((continuous_const.mul hc_w2).mul hc_w11).mul hc_d2).mul continuous_const).pow 2).add
          (((((continuous_const.mul hc_w2).mul hc_w11).mul hc_d2).mul continuous_const).pow 2)).add
          (((((continuous_const.mul hc_w2).mul hc_w12).mul hc_d2).mul continuous_const).pow 2)).add
          (((continuous_const.mul hc_w2).mul hc_d1).pow 2))
    have hb3 : Continuous (fun p : NeuronParam ↦
        3 * ((β * z 0 * z 1 / N_y * p.1.1 * cubicReLUDeriv (neuronPreact p z)) ^ 2 +
            (z 0 * p.1.1 * cubicReLUDeriv (neuronPreact p z)) ^ 2 +
            ((γ - β * z 0 / N_x) * z 1 * p.1.2 * cubicReLUDeriv (neuronPreact p z)) ^ 2)) :=
      continuous_const.mul
        (((((continuous_const.mul hc_w11).mul hc_d1).pow 2).add
          (((continuous_const.mul hc_w11).mul hc_d1).pow 2)).add
          (((continuous_const.mul hc_w12).mul hc_d1).pow 2))
    have hb4 : Continuous (fun p : NeuronParam ↦
        3 * ((β * z 0 * z 1 / N_y * p.2.2 * p.1.1 *
              cubicReLUSecondDeriv (neuronPreact p z)) ^ 2 +
            (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv (neuronPreact p z)) ^ 2 +
            ((γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 *
              cubicReLUSecondDeriv (neuronPreact p z)) ^ 2)) :=
      continuous_const.mul
        ((((((continuous_const.mul hc_w2).mul hc_w11).mul hc_d2).pow 2).add
          ((((continuous_const.mul hc_w2).mul hc_w11).mul hc_d2).pow 2)).add
          ((((continuous_const.mul hc_w2).mul hc_w12).mul hc_d2).pow 2))
    exact ((hb1.add hb2).add hb3).add hb4
  refine ⟨hcont, fun p ↦ ?_⟩
  have hnn : 0 ≤ ntkResidualUpperNeuronSummand β γ N_x N_y z p := by
    unfold ntkResidualUpperNeuronSummand; positivity
  rw [abs_of_nonneg hnn]
  have hKz_ge1 : 1 ≤ Kz := le_max_left _ _
  have hc1_le : |β * z 0 * z 1 / N_y| ≤ Kz := (le_max_left _ _).trans (le_max_right _ _)
  have hc2_le : |z 0| ≤ Kz := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hc3_le : |(γ - β * z 0 / N_x) * z 1| ≤ Kz :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hSz_ge1 : 1 ≤ Sz := by dsimp only [Sz]; linarith [abs_nonneg (z 0), abs_nonneg (z 1)]
  have hz0_Sz : z 0 ^ 2 ≤ Sz ^ 2 := by
    rw [← sq_abs (z 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by dsimp only [Sz]; linarith [abs_nonneg (z 1)]) 2
  have hz1_Sz : z 1 ^ 2 ≤ Sz ^ 2 := by
    rw [← sq_abs (z 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by dsimp only [Sz]; linarith [abs_nonneg (z 0)]) 2
  have hc1_sq : (β * z 0 * z 1 / N_y) ^ 2 ≤ Kz ^ 2 := by
    rw [← sq_abs (β * z 0 * z 1 / N_y)]
    exact pow_le_pow_left₀ (abs_nonneg _) hc1_le 2
  have hc2_sq : z 0 ^ 2 ≤ Kz ^ 2 := by
    rw [← sq_abs (z 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hc2_le 2
  have hc3_sq : ((γ - β * z 0 / N_x) * z 1) ^ 2 ≤ Kz ^ 2 := by
    rw [← sq_abs ((γ - β * z 0 / N_x) * z 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hc3_le 2
  obtain ⟨hw11, hw12, _, hw2⟩ := abs_coords_le_neuronMaxCoord p
  have hR_ge1 := one_le_neuronMaxCoord p
  have hw11_sq : p.1.1 ^ 2 ≤ neuronMaxCoord p ^ 2 := by
    rw [← sq_abs p.1.1]; exact pow_le_pow_left₀ (abs_nonneg _) hw11 2
  have hw12_sq : p.1.2 ^ 2 ≤ neuronMaxCoord p ^ 2 := by
    rw [← sq_abs p.1.2]; exact pow_le_pow_left₀ (abs_nonneg _) hw12 2
  have hw2_sq : p.2.2 ^ 2 ≤ neuronMaxCoord p ^ 2 := by
    rw [← sq_abs p.2.2]; exact pow_le_pow_left₀ (abs_nonneg _) hw2 2
  obtain ⟨_, hd1_b, hd2_b⟩ := cubicReLU_sq_bounds (neuronPreact p z)
  have hpre_Sz := abs_neuronPreact_le p z
  have hS2 : neuronPreact p z ^ 2 ≤ Sz ^ 2 * neuronMaxCoord p ^ 2 := by
    rw [← sq_abs (neuronPreact p z)]
    calc |neuronPreact p z| ^ 2 ≤ (Sz * neuronMaxCoord p) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hpre_Sz 2
      _ = Sz ^ 2 * neuronMaxCoord p ^ 2 := by ring
  have hS4 : neuronPreact p z ^ 4 ≤ Sz ^ 4 * neuronMaxCoord p ^ 4 := by
    calc neuronPreact p z ^ 4 = (neuronPreact p z ^ 2) ^ 2 := by ring
      _ ≤ (Sz ^ 2 * neuronMaxCoord p ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hS2 2
      _ = Sz ^ 4 * neuronMaxCoord p ^ 4 := by ring
  have hd1_ub : cubicReLUDeriv (neuronPreact p z) ^ 2 ≤ 9 * Sz ^ 4 * neuronMaxCoord p ^ 4 :=
    hd1_b.trans (by linarith [mul_le_mul_of_nonneg_left hS4 (by norm_num : (0 : ℝ) ≤ 9)])
  have hd2_ub : cubicReLUSecondDeriv (neuronPreact p z) ^ 2 ≤ 36 * Sz ^ 2 * neuronMaxCoord p ^ 2 :=
    hd2_b.trans (by linarith [mul_le_mul_of_nonneg_left hS2 (by norm_num : (0 : ℝ) ≤ 36)])
  have hSz2_le4 : Sz ^ 2 ≤ Sz ^ 4 := pow_le_pow_right₀ hSz_ge1 (by omega)
  have h1_le_Sz2 : 1 ≤ Sz ^ 2 := one_le_pow₀ hSz_ge1
  -- Uniform bound on every `(coeff * w2 * w1i * d2 * coord)^2` and `(coeff * w * d1)^2` term:
  have htype_d2_coord : ∀ c w_a coord : ℝ, c ^ 2 ≤ Kz ^ 2 → w_a ^ 2 ≤ neuronMaxCoord p ^ 2 →
      coord ^ 2 ≤ Sz ^ 2 →
      (c * p.2.2 * w_a * cubicReLUSecondDeriv (neuronPreact p z) * coord) ^ 2 ≤
        36 * Kz ^ 2 * Sz ^ 4 * neuronDomEnv p := by
    intro c w_a coord hc hwa hco
    have h1 : (c * p.2.2 * w_a * cubicReLUSecondDeriv (neuronPreact p z) * coord) ^ 2 =
        c ^ 2 * (p.2.2 ^ 2 * (w_a ^ 2 *
          (cubicReLUSecondDeriv (neuronPreact p z) ^ 2 * coord ^ 2))) := by ring
    rw [h1]
    have hp1 : cubicReLUSecondDeriv (neuronPreact p z) ^ 2 * coord ^ 2 ≤
        36 * Sz ^ 4 * neuronMaxCoord p ^ 2 := by
      calc cubicReLUSecondDeriv (neuronPreact p z) ^ 2 * coord ^ 2
          ≤ (36 * Sz ^ 2 * neuronMaxCoord p ^ 2) * Sz ^ 2 :=
            mul_le_mul hd2_ub hco (sq_nonneg _) (by positivity)
        _ = 36 * Sz ^ 4 * neuronMaxCoord p ^ 2 := by ring
    have hp2 : w_a ^ 2 * (cubicReLUSecondDeriv (neuronPreact p z) ^ 2 * coord ^ 2) ≤
        36 * Sz ^ 4 * neuronMaxCoord p ^ 4 := by
      calc w_a ^ 2 * _ ≤ neuronMaxCoord p ^ 2 * (36 * Sz ^ 4 * neuronMaxCoord p ^ 2) :=
            mul_le_mul hwa hp1 (by positivity) (by positivity)
        _ = 36 * Sz ^ 4 * neuronMaxCoord p ^ 4 := by ring
    have hp3 : p.2.2 ^ 2 * (w_a ^ 2 * (cubicReLUSecondDeriv (neuronPreact p z) ^ 2 * coord ^ 2)) ≤
        36 * Sz ^ 4 * neuronMaxCoord p ^ 6 := by
      calc p.2.2 ^ 2 * _ ≤ neuronMaxCoord p ^ 2 * (36 * Sz ^ 4 * neuronMaxCoord p ^ 4) :=
            mul_le_mul hw2_sq hp2 (by positivity) (by positivity)
        _ = 36 * Sz ^ 4 * neuronMaxCoord p ^ 6 := by ring
    calc c ^ 2 * _ ≤ Kz ^ 2 * (36 * Sz ^ 4 * neuronMaxCoord p ^ 6) :=
          mul_le_mul hc hp3 (by positivity) (sq_nonneg _)
      _ = 36 * Kz ^ 2 * Sz ^ 4 * neuronMaxCoord p ^ 6 := by ring
      _ ≤ 36 * Kz ^ 2 * Sz ^ 4 * neuronDomEnv p :=
          mul_le_mul_of_nonneg_left (neuronMaxCoord_pow_le_domEnv (by omega) p) (by positivity)
  have htype_d1 : ∀ c w_a : ℝ, c ^ 2 ≤ Kz ^ 2 → w_a ^ 2 ≤ neuronMaxCoord p ^ 2 →
      (c * w_a * cubicReLUDeriv (neuronPreact p z)) ^ 2 ≤
        9 * Kz ^ 2 * Sz ^ 4 * neuronDomEnv p := by
    intro c w_a hc hwa
    have h1 : (c * w_a * cubicReLUDeriv (neuronPreact p z)) ^ 2 =
        c ^ 2 * (w_a ^ 2 * cubicReLUDeriv (neuronPreact p z) ^ 2) := by ring
    rw [h1]
    have hp1 : w_a ^ 2 * cubicReLUDeriv (neuronPreact p z) ^ 2 ≤
        9 * Sz ^ 4 * neuronMaxCoord p ^ 6 := by
      calc w_a ^ 2 * _ ≤ neuronMaxCoord p ^ 2 * (9 * Sz ^ 4 * neuronMaxCoord p ^ 4) :=
            mul_le_mul hwa hd1_ub (sq_nonneg _) (by positivity)
        _ = 9 * Sz ^ 4 * neuronMaxCoord p ^ 6 := by ring
    calc c ^ 2 * _ ≤ Kz ^ 2 * (9 * Sz ^ 4 * neuronMaxCoord p ^ 6) :=
          mul_le_mul hc hp1 (by positivity) (sq_nonneg _)
      _ = 9 * Kz ^ 2 * Sz ^ 4 * neuronMaxCoord p ^ 6 := by ring
      _ ≤ 9 * Kz ^ 2 * Sz ^ 4 * neuronDomEnv p :=
          mul_le_mul_of_nonneg_left (neuronMaxCoord_pow_le_domEnv (by omega) p) (by positivity)
  have h1_1 := htype_d2_coord (β * z 0 * z 1 / N_y) p.1.1 (z 0) hc1_sq hw11_sq hz0_Sz
  have h1_2 := htype_d1 (β * z 0 * z 1 / N_y) p.2.2 hc1_sq hw2_sq
  have h1_3 := htype_d2_coord (z 0) p.1.1 (z 0) hc2_sq hw11_sq hz0_Sz
  have h1_4 := htype_d1 (z 0) p.2.2 hc2_sq hw2_sq
  have h1_5 := htype_d2_coord ((γ - β * z 0 / N_x) * z 1) p.1.2 (z 0) hc3_sq hw12_sq hz0_Sz
  have h2_1 := htype_d2_coord (β * z 0 * z 1 / N_y) p.1.1 (z 1) hc1_sq hw11_sq hz1_Sz
  have h2_2 := htype_d2_coord (z 0) p.1.1 (z 1) hc2_sq hw11_sq hz1_Sz
  have h2_3 := htype_d2_coord ((γ - β * z 0 / N_x) * z 1) p.1.2 (z 1) hc3_sq hw12_sq hz1_Sz
  have h2_4 := htype_d1 ((γ - β * z 0 / N_x) * z 1) p.2.2 hc3_sq hw2_sq
  have h3_1 := htype_d1 (β * z 0 * z 1 / N_y) p.1.1 hc1_sq hw11_sq
  have h3_2 := htype_d1 (z 0) p.1.1 hc2_sq hw11_sq
  have h3_3 := htype_d1 ((γ - β * z 0 / N_x) * z 1) p.1.2 hc3_sq hw12_sq
  have h4_1 : (β * z 0 * z 1 / N_y * p.2.2 * p.1.1 *
      cubicReLUSecondDeriv (neuronPreact p z)) ^ 2 ≤ 36 * Kz ^ 2 * Sz ^ 4 * neuronDomEnv p := by
    simpa only [mul_one] using
      htype_d2_coord (β * z 0 * z 1 / N_y) p.1.1 1 hc1_sq hw11_sq (by simpa using h1_le_Sz2)
  have h4_2 : (z 0 * p.2.2 * p.1.1 * cubicReLUSecondDeriv (neuronPreact p z)) ^ 2 ≤
      36 * Kz ^ 2 * Sz ^ 4 * neuronDomEnv p := by
    simpa only [mul_one] using
      htype_d2_coord (z 0) p.1.1 1 hc2_sq hw11_sq (by simpa using h1_le_Sz2)
  have h4_3 : ((γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 *
      cubicReLUSecondDeriv (neuronPreact p z)) ^ 2 ≤ 36 * Kz ^ 2 * Sz ^ 4 * neuronDomEnv p := by
    simpa only [mul_one] using htype_d2_coord ((γ - β * z 0 / N_x) * z 1) p.1.2 1
      hc3_sq hw12_sq (by simpa using h1_le_Sz2)
  have hdom_nn : 0 ≤ Kz ^ 2 * Sz ^ 4 * neuronDomEnv p :=
    mul_nonneg (by positivity)
      ((one_le_pow₀ hR_ge1).trans (neuronMaxCoord_pow_eight_le_domEnv p) |> zero_le_one.trans)
  unfold ntkResidualUpperNeuronSummand
  dsimp only
  linarith

/-- **Sharp Repair A of Theorem 3 (`\eqref{eq:u0}`)**:
for the linear immediate-vaccination operator $\mathcal{D}^0$, the empirical residual NTK trace
`ntkLinearResidualTraceAvg` converges both almost surely and in probability
(`TendstoInMeasure pinnInitLaw`) to `ntkLinearResidualDeterministicLimit`, which is bounded above
by `ntkResidualUpperDeterministic`. -/
theorem tendstoInMeasure_ntkLinearResidualTraceAvg (β γ N_x N_y : ℝ)
    {N_r : ℕ} (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2)) :
    (∀ᵐ ω ∂pinnInitLaw,
      Tendsto (fun d₁ : ℕ ↦ ntkLinearResidualTraceAvg β γ N_x N_y (d₁ + 1) x_r ω) atTop
        (𝓝 (ntkLinearResidualDeterministicLimit β γ N_x N_y x_r))) ∧
    TendstoInMeasure pinnInitLaw
      (fun d₁ ω ↦ ntkLinearResidualTraceAvg β γ N_x N_y (d₁ + 1) x_r ω) atTop
      (fun _ ↦ ntkLinearResidualDeterministicLimit β γ N_x N_y x_r) ∧
    ntkLinearResidualDeterministicLimit β γ N_x N_y x_r ≤
      ntkResidualUpperDeterministic β γ N_x N_y x_r := by
  have hlin_cont : ∀ z : EuclideanSpace ℝ (Fin 2),
      Continuous (ntkLinearResidualNeuronSummand β γ N_x N_y z) := fun z ↦ by
    have hc_pre := continuous_neuronPreact_at z
    have hc_d1 := continuous_cubicReLU_and_derivs.2.1.comp hc_pre
    have hc_d2 := continuous_cubicReLU_and_derivs.2.2.comp hc_pre
    have hc_w11 : Continuous (fun p : NeuronParam ↦ p.1.1) := continuous_fst.comp continuous_fst
    have hc_w12 : Continuous (fun p : NeuronParam ↦ p.1.2) := continuous_snd.comp continuous_fst
    have hc_w2 : Continuous (fun p : NeuronParam ↦ p.2.2) := continuous_snd.comp continuous_snd
    have ht1 : Continuous (fun p : NeuronParam ↦
        ((β * z 0 * z 1 / N_y + z 0) * p.2.2 *
            (p.1.1 * cubicReLUSecondDeriv (neuronPreact p z) * z 0 +
              cubicReLUDeriv (neuronPreact p z)) +
          (γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 *
            cubicReLUSecondDeriv (neuronPreact p z) * z 0) ^ 2) :=
      ((((continuous_const.mul hc_w2).mul
          (((hc_w11.mul hc_d2).mul continuous_const).add hc_d1)).add
        (((((continuous_const.mul hc_w2).mul hc_w12).mul hc_d2).mul continuous_const))).pow 2)
    have ht2 : Continuous (fun p : NeuronParam ↦
        ((β * z 0 * z 1 / N_y + z 0) * p.2.2 * p.1.1 *
            cubicReLUSecondDeriv (neuronPreact p z) * z 1 +
          (γ - β * z 0 / N_x) * z 1 * p.2.2 *
            (p.1.2 * cubicReLUSecondDeriv (neuronPreact p z) * z 1 +
              cubicReLUDeriv (neuronPreact p z))) ^ 2) :=
      (((((((continuous_const.mul hc_w2).mul hc_w11).mul hc_d2).mul continuous_const)).add
        ((continuous_const.mul hc_w2).mul
          (((hc_w12.mul hc_d2).mul continuous_const).add hc_d1))).pow 2)
    have ht3 : Continuous (fun p : NeuronParam ↦
        ((β * z 0 * z 1 / N_y + z 0) * p.1.1 * cubicReLUDeriv (neuronPreact p z) +
          (γ - β * z 0 / N_x) * z 1 * p.1.2 * cubicReLUDeriv (neuronPreact p z)) ^ 2) :=
      ((((continuous_const.mul hc_w11).mul hc_d1).add
        ((continuous_const.mul hc_w12).mul hc_d1)).pow 2)
    have ht4 : Continuous (fun p : NeuronParam ↦
        ((β * z 0 * z 1 / N_y + z 0) * p.2.2 * p.1.1 *
            cubicReLUSecondDeriv (neuronPreact p z) +
          (γ - β * z 0 / N_x) * z 1 * p.2.2 * p.1.2 *
            cubicReLUSecondDeriv (neuronPreact p z)) ^ 2) :=
      (((((continuous_const.mul hc_w2).mul hc_w11).mul hc_d2).add
        (((continuous_const.mul hc_w2).mul hc_w12).mul hc_d2)).pow 2)
    exact ((ht1.add ht2).add ht3).add ht4
  have hlin_int : ∀ i : Fin N_r,
      Integrable (ntkLinearResidualNeuronSummand β γ N_x N_y (x_r i)) neuronGaussianLaw :=
    fun i ↦ by
      obtain ⟨hcu, hbu⟩ := ntkResidualUpperNeuronSummand_cont_and_bound β γ N_x N_y (x_r i)
      exact (integrable_of_le_domEnv hcu hbu).1.mono'
        (hlin_cont (x_r i)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          obtain ⟨h0, hle⟩ := (ntkResidualTraceAvg_le_upperEnvelope β γ N_x N_y 1 x_r
            (0, fun _ ↦ p)).2.2 p (x_r i)
          rw [Real.norm_eq_abs, abs_of_nonneg h0]
          exact hle)
  obtain ⟨hsum_cont, hsum_int, hsum_eq⟩ := continuous_integrable_integral_sum
    neuronGaussianLaw Finset.univ (fun i ↦ ntkLinearResidualNeuronSummand β γ N_x N_y (x_r i))
    (fun i _ ↦ hlin_cont (x_r i)) (fun i _ ↦ hlin_int i)
  let g_lin : NeuronParam → ℝ :=
    fun p ↦ (N_r : ℝ)⁻¹ * ∑ i : Fin N_r, ntkLinearResidualNeuronSummand β γ N_x N_y (x_r i) p
  have hg_cont : Continuous g_lin := continuous_const.mul hsum_cont
  have hg_int : Integrable g_lin neuronGaussianLaw := hsum_int.const_mul _
  obtain ⟨hae, hprob⟩ := ae_and_tendstoInMeasure_empAvg hg_cont.measurable hg_int
  have hint_eq : ∫ p, g_lin p ∂neuronGaussianLaw =
      ntkLinearResidualDeterministicLimit β γ N_x N_y x_r := by
    dsimp only [g_lin, ntkLinearResidualDeterministicLimit]
    rw [integral_const_mul, hsum_eq]
  have hfn_eq : ∀ d₁ : ℕ, ∀ ω : PINNInitSample,
      ((d₁ + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (d₁ + 1), g_lin (ω.2 k)) =
        ntkLinearResidualTraceAvg β γ N_x N_y (d₁ + 1) x_r ω := fun d₁ ω ↦ by
    dsimp only [g_lin, ntkLinearResidualTraceAvg]
    rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
  rw [hint_eq] at hae hprob
  have hle_det : ntkLinearResidualDeterministicLimit β γ N_x N_y x_r ≤
      ntkResidualUpperDeterministic β γ N_x N_y x_r := by
    unfold ntkLinearResidualDeterministicLimit ntkResidualUpperDeterministic
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    obtain ⟨hcu, hbu⟩ := ntkResidualUpperNeuronSummand_cont_and_bound β γ N_x N_y (x_r i)
    exact integral_mono (hlin_int i) (integrable_of_le_domEnv hcu hbu).1 fun p ↦
      ((ntkResidualTraceAvg_le_upperEnvelope β γ N_x N_y 1 x_r (0, fun _ ↦ p)).2.2 p (x_r i)).2
  exact ⟨hae.mono fun ω hω ↦ hω.congr fun d₁ ↦ hfn_eq d₁ ω,
    hprob.congr_left fun d₁ ↦ ae_of_all _ fun ω ↦ hfn_eq d₁ ω, hle_det⟩

/-- **Sharp Repair B1 of Theorem 3 (`main.tex:584-728`)**:
the power-mean upper envelope `ntkResidualUpperEnvelope` converges both almost surely and in
probability (`TendstoInMeasure pinnInitLaw`) to `ntkResidualUpperDeterministic` as $d_1 \to
\infty$. -/
theorem tendstoInMeasure_ntkResidualUpperEnvelope (β γ N_x N_y : ℝ)
    {N_r : ℕ} (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2)) :
    (∀ᵐ ω ∂pinnInitLaw,
      Tendsto (fun d₁ : ℕ ↦ ntkResidualUpperEnvelope β γ N_x N_y (d₁ + 1) x_r ω) atTop
        (𝓝 (ntkResidualUpperDeterministic β γ N_x N_y x_r))) ∧
    TendstoInMeasure pinnInitLaw
      (fun d₁ ω ↦ ntkResidualUpperEnvelope β γ N_x N_y (d₁ + 1) x_r ω) atTop
      (fun _ ↦ ntkResidualUpperDeterministic β γ N_x N_y x_r) := by
  have hup_int : ∀ i : Fin N_r,
      Integrable (ntkResidualUpperNeuronSummand β γ N_x N_y (x_r i)) neuronGaussianLaw :=
    fun i ↦ by
      obtain ⟨hcu, hbu⟩ := ntkResidualUpperNeuronSummand_cont_and_bound β γ N_x N_y (x_r i)
      exact (integrable_of_le_domEnv hcu hbu).1
  obtain ⟨hsum_cont, hsum_int, hsum_eq⟩ := continuous_integrable_integral_sum
    neuronGaussianLaw Finset.univ (fun i ↦ ntkResidualUpperNeuronSummand β γ N_x N_y (x_r i))
    (fun i _ ↦ (ntkResidualUpperNeuronSummand_cont_and_bound β γ N_x N_y (x_r i)).1)
    (fun i _ ↦ hup_int i)
  let g_up : NeuronParam → ℝ :=
    fun p ↦ (N_r : ℝ)⁻¹ * ∑ i : Fin N_r, ntkResidualUpperNeuronSummand β γ N_x N_y (x_r i) p
  have hg_cont : Continuous g_up := continuous_const.mul hsum_cont
  have hg_int : Integrable g_up neuronGaussianLaw := hsum_int.const_mul _
  obtain ⟨hae, hprob⟩ := ae_and_tendstoInMeasure_empAvg hg_cont.measurable hg_int
  have hint_eq : ∫ p, g_up p ∂neuronGaussianLaw =
      ntkResidualUpperDeterministic β γ N_x N_y x_r := by
    dsimp only [g_up, ntkResidualUpperDeterministic]
    rw [integral_const_mul, hsum_eq]
  have hfn_eq : ∀ d₁ : ℕ, ∀ ω : PINNInitSample,
      ((d₁ + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (d₁ + 1), g_up (ω.2 k)) =
        ntkResidualUpperEnvelope β γ N_x N_y (d₁ + 1) x_r ω := fun d₁ ω ↦ by
    dsimp only [g_up, ntkResidualUpperEnvelope]
    rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
  rw [hint_eq] at hae hprob
  exact ⟨hae.mono fun ω hω ↦ hω.congr fun d₁ ↦ hfn_eq d₁ ω,
    hprob.congr_left fun d₁ ↦ ae_of_all _ fun ω ↦ hfn_eq d₁ ω⟩

/-- **Sharp Repair B2 of Theorem 3 (`\eqref{eq:2}`, `main.tex:458-460, 725-728`)**:
for $N_x \ge 1, N_y \ge 1$ and residual points $x_r^i \in [0, N_x \ell_x] \times [N_y \mu,
N_y(\mu + \ell_y)]$, `ntkResidualUpperDeterministic` is bounded above by an explicit positive
multiple of the degree-3 homogeneous polynomial $P(N_x, N_y) = N_x^6 + N_x^4 N_y^2 + N_x^2 N_y^4 +
N_y^6$. -/
theorem ntkResidualUpperDeterministic_le_homogPoly {β γ μ ℓ_x ℓ_y N_x N_y : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    (hNx : 1 ≤ N_x) (hNy : 1 ≤ N_y)
    {N_r : ℕ} (hNr : 0 < N_r)
    {x_r : Fin N_r → EuclideanSpace ℝ (Fin 2)}
    (hxr : ∀ i, x_r i ∈ scaledRestrictedDomain μ ℓ_x ℓ_y N_x N_y) :
    let M := max 1 (max ℓ_x (μ + ℓ_y))
    let C_coeff := max M (max (β * M ^ 2) ((γ + β * M) * M))
    ntkResidualUpperDeterministic β γ N_x N_y x_r ≤
      (163684800000 * C_coeff ^ 2 * (2 * M + 1) ^ 4) * ntkHomogPoly N_x N_y := by
  intro M C_coeff
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_lx : ℓ_x ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_ly : μ + ℓ_y ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hC_M : M ≤ C_coeff := le_max_left _ _
  have hC_ge1 : 1 ≤ C_coeff := hM_ge1.trans hC_M
  have hC_bM2 : β * M ^ 2 ≤ C_coeff := (le_max_left _ _).trans (le_max_right _ _)
  have hC_gM : (γ + β * M) * M ≤ C_coeff := (le_max_right _ _).trans (le_max_right _ _)
  set Q := N_x ^ 2 + N_y ^ 2
  have hQ_ge2 : 2 ≤ Q := by dsimp only [Q]; nlinarith
  have hNr_pos : (0 : ℝ) < N_r := Nat.cast_pos.mpr hNr
  have hper_i : ∀ i : Fin N_r,
      ∫ p, ntkResidualUpperNeuronSummand β γ N_x N_y (x_r i) p ∂neuronGaussianLaw ≤
        (163684800000 * C_coeff ^ 2 * (2 * M + 1) ^ 4) * ntkHomogPoly N_x N_y := fun i ↦ by
    obtain ⟨hx_mem, hy_mem⟩ := mem_scaledRestrictedDomain_iff.mp (hxr i)
    have hx_nn : 0 ≤ (x_r i) 0 := hx_mem.1
    have hy_nn : 0 ≤ (x_r i) 1 := (mul_nonneg (zero_le_one.trans hNy) hμ.le).trans hy_mem.1
    have hx_le : (x_r i) 0 ≤ M * N_x := hx_mem.2.trans (by nlinarith)
    have hy_le : (x_r i) 1 ≤ M * N_y := hy_mem.2.trans (by nlinarith)
    have hNx_pos : 0 < N_x := zero_lt_one.trans_le hNx
    have hNy_pos : 0 < N_y := zero_lt_one.trans_le hNy
    obtain ⟨hcu, hbu⟩ := ntkResidualUpperNeuronSummand_cont_and_bound β γ N_x N_y (x_r i)
    have hint_le := (integrable_of_le_domEnv hcu hbu).2
    set Kz : ℝ := max 1 (max (|β * (x_r i) 0 * (x_r i) 1 / N_y|)
      (max (|(x_r i) 0|) (|(γ - β * (x_r i) 0 / N_x) * (x_r i) 1|)))
    set Sz : ℝ := |(x_r i) 0| + |(x_r i) 1| + 1
    have hKz_sq : Kz ^ 2 ≤ C_coeff ^ 2 * Q := by
      have h1_le : 1 ≤ C_coeff * Real.sqrt Q := by
        have hsq1 : 1 ≤ Real.sqrt Q := Real.one_le_sqrt.mpr (by linarith)
        nlinarith
      have hNx_sqQ : N_x ≤ Real.sqrt Q := by
        rw [← Real.sqrt_sq hNx_pos.le]
        exact Real.sqrt_le_sqrt (by dsimp only [Q]; nlinarith [sq_nonneg N_y])
      have hNy_sqQ : N_y ≤ Real.sqrt Q := by
        rw [← Real.sqrt_sq hNy_pos.le]
        exact Real.sqrt_le_sqrt (by dsimp only [Q]; nlinarith [sq_nonneg N_x])
      have hb1 : |β * (x_r i) 0 * (x_r i) 1 / N_y| ≤ C_coeff * Real.sqrt Q := by
        rw [abs_of_nonneg (by positivity), div_le_iff₀ hNy_pos]
        calc β * (x_r i) 0 * (x_r i) 1
            ≤ β * (M * N_x) * (M * N_y) := by gcongr
          _ = (β * M ^ 2) * N_x * N_y := by ring
          _ ≤ C_coeff * Real.sqrt Q * N_y :=
              mul_le_mul_of_nonneg_right (mul_le_mul hC_bM2 hNx_sqQ hNx_pos.le (by positivity))
                hNy_pos.le
      have hb2 : |(x_r i) 0| ≤ C_coeff * Real.sqrt Q := by
        rw [abs_of_nonneg hx_nn]
        exact hx_le.trans (mul_le_mul hC_M hNx_sqQ hNx_pos.le (by positivity))
      have hb3 : |(γ - β * (x_r i) 0 / N_x) * (x_r i) 1| ≤ C_coeff * Real.sqrt Q := by
        rw [abs_mul, abs_of_nonneg hy_nn]
        have hxN_le : (x_r i) 0 / N_x ≤ M := (div_le_iff₀ hNx_pos).mpr (by linarith)
        have hxN_nn : 0 ≤ (x_r i) 0 / N_x := div_nonneg hx_nn hNx_pos.le
        have hβx_le : β * (x_r i) 0 / N_x ≤ β * M := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hxN_le hβ.le
        have hβx_nn : 0 ≤ β * (x_r i) 0 / N_x := div_nonneg (mul_nonneg hβ.le hx_nn) hNx_pos.le
        have hgb : |γ - β * (x_r i) 0 / N_x| ≤ γ + β * M :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        calc |γ - β * (x_r i) 0 / N_x| * (x_r i) 1
            ≤ (γ + β * M) * (M * N_y) :=
              mul_le_mul hgb hy_le hy_nn (by positivity)
          _ = ((γ + β * M) * M) * N_y := by ring
          _ ≤ C_coeff * Real.sqrt Q :=
              mul_le_mul hC_gM hNy_sqQ hNy_pos.le (by positivity)
      have hKz_le : Kz ≤ C_coeff * Real.sqrt Q :=
        max_le h1_le (max_le hb1 (max_le hb2 hb3))
      calc Kz ^ 2 ≤ (C_coeff * Real.sqrt Q) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hKz_le 2
        _ = C_coeff ^ 2 * Q := by rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hSz_4 : Sz ^ 4 ≤ 4 * (2 * M + 1) ^ 4 * Q ^ 2 := by
      have hSz_le : Sz ≤ (2 * M + 1) * (N_x + N_y) := by
        dsimp only [Sz]
        rw [abs_of_nonneg hx_nn, abs_of_nonneg hy_nn]
        nlinarith [hM_ge1, hNx, hNy]
      have hsum_Q : (N_x + N_y) ^ 2 ≤ 2 * Q := by
        dsimp only [Q]; nlinarith [sq_nonneg (N_x - N_y)]
      have hsum_Q4 : (N_x + N_y) ^ 4 ≤ 4 * Q ^ 2 := by
        calc (N_x + N_y) ^ 4 = ((N_x + N_y) ^ 2) ^ 2 := by ring
          _ ≤ (2 * Q) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsum_Q 2
          _ = 4 * Q ^ 2 := by ring
      calc Sz ^ 4 ≤ ((2 * M + 1) * (N_x + N_y)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hSz_le 4
        _ = (2 * M + 1) ^ 4 * (N_x + N_y) ^ 4 := by ring
        _ ≤ (2 * M + 1) ^ 4 * (4 * Q ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_Q4 (by positivity)
        _ = 4 * (2 * M + 1) ^ 4 * Q ^ 2 := by ring
    have hQ3_poly : Q ^ 3 ≤ 3 * ntkHomogPoly N_x N_y := by
      have hid : 3 * ntkHomogPoly N_x N_y - Q ^ 3 = 2 * N_x ^ 6 + 2 * N_y ^ 6 := by
        dsimp only [Q]; unfold ntkHomogPoly; ring
      have hnn_6 : 0 ≤ 2 * N_x ^ 6 + 2 * N_y ^ 6 := by positivity
      linarith
    calc ∫ p, ntkResidualUpperNeuronSummand β γ N_x N_y (x_r i) p ∂neuronGaussianLaw
        ≤ 421 * (500000 * Kz ^ 2 * Sz ^ 4) := hint_le
      _ ≤ 421 * (500000 * (C_coeff ^ 2 * Q) * (4 * (2 * M + 1) ^ 4 * Q ^ 2)) := by
          have hmul := mul_le_mul hKz_sq hSz_4 (by positivity) (by positivity)
          linarith [mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 421 * 500000)]
      _ = (842000000 * C_coeff ^ 2 * (2 * M + 1) ^ 4) * Q ^ 3 := by ring
      _ ≤ (842000000 * C_coeff ^ 2 * (2 * M + 1) ^ 4) * (3 * ntkHomogPoly N_x N_y) :=
          mul_le_mul_of_nonneg_left hQ3_poly (by positivity)
      _ = (2526000000 * C_coeff ^ 2 * (2 * M + 1) ^ 4) * ntkHomogPoly N_x N_y := by ring
      _ ≤ (163684800000 * C_coeff ^ 2 * (2 * M + 1) ^ 4) * ntkHomogPoly N_x N_y := by
          refine mul_le_mul_of_nonneg_right ?_ (by unfold ntkHomogPoly; positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg C_coeff)
  unfold ntkResidualUpperDeterministic
  rw [inv_mul_eq_div, div_le_iff₀ hNr_pos]
  calc ∑ i : Fin N_r, ∫ p, ntkResidualUpperNeuronSummand β γ N_x N_y (x_r i) p ∂neuronGaussianLaw
      ≤ ∑ _ : Fin N_r, (163684800000 * C_coeff ^ 2 * (2 * M + 1) ^ 4) * ntkHomogPoly N_x N_y :=
        Finset.sum_le_sum fun i _ ↦ hper_i i
    _ = ((163684800000 * C_coeff ^ 2 * (2 * M + 1) ^ 4) * ntkHomogPoly N_x N_y) * N_r := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Sharp Repair B3 — Asymptotic High-Probability Scaling Bound for Nonlinear $K_{rr}(0)$**:
for every $\varepsilon > 0$, the probability that the nonlinear HJB residual NTK trace
$\mathrm{Tr}(K_{rr}(0)) / N_r$ exceeds `ntkResidualUpperDeterministic + ε` tends to $0$ as the
hidden width $d_1 \to \infty$. -/
theorem tendsto_prob_ntkResidualTraceAvg_gt_zero (β γ N_x N_y : ℝ)
    {N_r : ℕ} (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun d₁ : ℕ ↦ pinnInitLaw
      {ω : PINNInitSample | ntkResidualUpperDeterministic β γ N_x N_y x_r + ε ≤
        ntkResidualTraceAvg β γ N_x N_y (d₁ + 1) x_r ω}) atTop (𝓝 0) := by
  have hup_conv := (tendstoInMeasure_ntkResidualUpperEnvelope β γ N_x N_y x_r).2
  rw [tendstoInMeasure_iff_dist] at hup_conv
  have htail := hup_conv ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
    (fun _ ↦ zero_le) fun d₁ ↦ measure_mono fun ω hω ↦ ?_
  have hle_up := (ntkResidualTraceAvg_le_upperEnvelope β γ N_x N_y (d₁ + 1) x_r ω).2.1
  have hω_le : ntkResidualUpperDeterministic β γ N_x N_y x_r + ε ≤
      ntkResidualTraceAvg β γ N_x N_y (d₁ + 1) x_r ω := hω
  rw [Set.mem_ofPred_eq, Real.dist_eq]
  exact le_trans (by linarith) (le_abs_self _)

/-- **Isotropic $O(N^6)$ Asymptotic Bound (`main.tex:461-462`)**:
for any fixed unscaled boundary points $\bar{x}_b^j \in [0, \ell_x] \times [\mu, \mu + \ell_y]$
and unscaled interior residual points $\bar{x}_r^i \in [0, \ell_x] \times [\mu, \mu + \ell_y]$,
under isotropic scaling $N_x = N_y = N$ (`scaleState N N 0 0`), the combined deterministic upper
NTK trace satisfies `=O[atTop] (fun N : ℝ ↦ N ^ 6)`. -/
theorem ntkTotalUpperDeterministic_isBigO_pow_six {β γ μ ℓ_x ℓ_y : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hℓx : 0 < ℓ_x) (hℓy : 0 < ℓ_y)
    {N_b N_r : ℕ} (hNb : 0 < N_b) (hNr : 0 < N_r)
    (x_b_unscaled : Fin N_b → EuclideanSpace ℝ (Fin 2))
    (x_r_unscaled : Fin N_r → EuclideanSpace ℝ (Fin 2))
    (hxb : ∀ j, x_b_unscaled j ∈ scaledAugmentedBoundary μ ℓ_x ℓ_y 1 1)
    (hxr : ∀ i, x_r_unscaled i ∈ scaledRestrictedDomain μ ℓ_x ℓ_y 1 1) :
    (fun N : ℝ ↦
      ((N_b : ℝ) / ((N_r : ℝ) + (N_b : ℝ))) *
        ntkBoundaryDeterministicLimit (fun j ↦ scaleState N N 0 0 (x_b_unscaled j)) +
      ((N_r : ℝ) / ((N_r : ℝ) + (N_b : ℝ))) *
        ntkResidualUpperDeterministic β γ N N (fun i ↦ scaleState N N 0 0 (x_r_unscaled i)))
      =O[atTop] (fun N : ℝ ↦ N ^ 6) := by
  let M := max 1 (max ℓ_x (μ + ℓ_y))
  let C_coeff := max M (max (β * M ^ 2) ((γ + β * M) * M))
  set C_tot : ℝ := (287964 * M ^ 6) * 27 +
    (163684800000 * C_coeff ^ 2 * (2 * M + 1) ^ 4) * 4
  refine IsBigO.of_bound C_tot ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
  have hxb_N : ∀ j, scaleState N N 0 0 (x_b_unscaled j) ∈
      scaledAugmentedBoundary μ ℓ_x ℓ_y N N := fun j ↦ by
    have hj := mem_scaledAugmentedBoundary_iff.mp (hxb j)
    rw [mem_scaledAugmentedBoundary_iff, scaleState_zero, scaleState_one]
    simp only [one_mul, add_zero] at hj ⊢
    rcases hj with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨⟨mul_nonneg (zero_le_one.trans hN) hx.1,
        mul_le_mul_of_nonneg_left hx.2 (zero_le_one.trans hN)⟩, by rw [hy]⟩
    · exact Or.inr (Or.inl ⟨by rw [hx, mul_zero],
        ⟨mul_le_mul_of_nonneg_left hy.1 (zero_le_one.trans hN),
          mul_le_mul_of_nonneg_left hy.2 (zero_le_one.trans hN)⟩⟩)
    · exact Or.inr (Or.inr ⟨⟨mul_nonneg (zero_le_one.trans hN) hx.1,
        mul_le_mul_of_nonneg_left hx.2 (zero_le_one.trans hN)⟩, by rw [hy]⟩)
  have hxr_N : ∀ i, scaleState N N 0 0 (x_r_unscaled i) ∈
      scaledRestrictedDomain μ ℓ_x ℓ_y N N := fun i ↦ by
    obtain ⟨hx, hy⟩ := mem_scaledRestrictedDomain_iff.mp (hxr i)
    rw [mem_scaledRestrictedDomain_iff, scaleState_zero, scaleState_one]
    simp only [one_mul, add_zero] at hx hy ⊢
    exact ⟨⟨mul_nonneg (zero_le_one.trans hN) hx.1,
        mul_le_mul_of_nonneg_left hx.2 (zero_le_one.trans hN)⟩,
      ⟨mul_le_mul_of_nonneg_left hy.1 (zero_le_one.trans hN),
        mul_le_mul_of_nonneg_left hy.2 (zero_le_one.trans hN)⟩⟩
  have hb_le := ntkBoundaryDeterministicLimit_le_scaled hμ.le hℓx.le hℓy.le
    (zero_le_one.trans hN) (zero_le_one.trans hN) hNb hxb_N
  have hr_le := ntkResidualUpperDeterministic_le_homogPoly hβ hγ hμ hN hN hNr hxr_N
  have hb_nn : 0 ≤ ntkBoundaryDeterministicLimit
      (fun j ↦ scaleState N N 0 0 (x_b_unscaled j)) :=
    zero_le_one.trans (tendstoInMeasure_ntkBoundaryTraceAvg hNb _).2.2
  have hr_nn : 0 ≤ ntkResidualUpperDeterministic β γ N N
      (fun i ↦ scaleState N N 0 0 (x_r_unscaled i)) := by
    unfold ntkResidualUpperDeterministic
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      integral_nonneg fun p ↦ by unfold ntkResidualUpperNeuronSummand; positivity)
  have hw1_le : (N_b : ℝ) / ((N_r : ℝ) + (N_b : ℝ)) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg N_r : (0 : ℝ) ≤ N_r)]) (by positivity)
  have hw2_le : (N_r : ℝ) / ((N_r : ℝ) + (N_b : ℝ)) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg N_b : (0 : ℝ) ≤ N_b)]) (by positivity)
  have hN2_3 : (N ^ 2 + N ^ 2 + 1) ^ 3 ≤ 27 * N ^ 6 := by
    have hle : N ^ 2 + N ^ 2 + 1 ≤ 3 * N ^ 2 := by nlinarith [one_le_pow₀ hN (n := 2)]
    calc (N ^ 2 + N ^ 2 + 1) ^ 3 ≤ (3 * N ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hle 3
      _ = 27 * N ^ 6 := by ring
  have hhom_eq : ntkHomogPoly N N = 4 * N ^ 6 := by unfold ntkHomogPoly; ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc ((N_b : ℝ) / ((N_r : ℝ) + (N_b : ℝ))) *
          ntkBoundaryDeterministicLimit (fun j ↦ scaleState N N 0 0 (x_b_unscaled j)) +
        ((N_r : ℝ) / ((N_r : ℝ) + (N_b : ℝ))) *
          ntkResidualUpperDeterministic β γ N N (fun i ↦ scaleState N N 0 0 (x_r_unscaled i))
      ≤ 1 * ((287964 * M ^ 6) * (N ^ 2 + N ^ 2 + 1) ^ 3) +
          1 * ((163684800000 * C_coeff ^ 2 * (2 * M + 1) ^ 4) * ntkHomogPoly N N) :=
        add_le_add (mul_le_mul hw1_le hb_le hb_nn zero_le_one)
          (mul_le_mul hw2_le hr_le hr_nn zero_le_one)
    _ ≤ (287964 * M ^ 6) * (27 * N ^ 6) +
          (163684800000 * C_coeff ^ 2 * (2 * M + 1) ^ 4) * (4 * N ^ 6) := by
        rw [hhom_eq]
        linarith [mul_le_mul_of_nonneg_left hN2_3 (by positivity : 0 ≤ 287964 * M ^ 6)]
    _ = C_tot * N ^ 6 := by dsimp only [C_tot]; ring

private lemma ntkBlockRR_diag_eq {P N_r : ℕ}
    (r_eval : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin P) → ℝ)
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin P)) (i : Fin N_r) :
    ntkBlockRR r_eval x_r θ i i = ⟪∇ (r_eval (x_r i)) θ, ∇ (r_eval (x_r i)) θ⟫_ℝ := rfl

/-- Exact linkage between `ntkBlockRR` of `scaledLinearOperator` on `oneLayerPINN` and
`ntkLinearResidualNeuronSummand` (`main.tex:540-582`). -/
theorem ntkBlockRR_scaledLinearOperator_eq (β γ N_x N_y : ℝ) (d₁ N_r : ℕ)
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2)) (ω : PINNInitSample) (i : Fin N_r) :
    ntkBlockRR (fun z θ ↦ scaledLinearOperator β γ N_x N_y 0 0
        (oneLayerPINN d₁ (pinnOfParam d₁ θ)) z) x_r (pinnParamVec d₁ ω) i i =
      (d₁ : ℝ)⁻¹ * ∑ k ∈ Finset.range d₁,
        ntkLinearResidualNeuronSummand β γ N_x N_y (x_r i) (ω.2 k) := by
  rw [ntkBlockRR_diag_eq]
  set z := x_r i
  have hf : (fun θ ↦ scaledLinearOperator β γ N_x N_y 0 0
      (oneLayerPINN d₁ (pinnOfParam d₁ θ)) z) =
      fun θ ↦ (β * z 0 * z 1 / N_y + z 0) * (∇ (oneLayerPINN d₁ (pinnOfParam d₁ θ)) z 0) +
        ((γ - β * z 0 / N_x) * z 1) * (∇ (oneLayerPINN d₁ (pinnOfParam d₁ θ)) z 1) := by
    ext θ; rw [scaledLinearOperator_def, scaledLinearHamiltonian_def]; simp only [sub_zero]; ring
  rw [hf, inner_gradient_oneLayerPINN_linearPDE]
  rfl

/-- Exact linkage between `ntkBlockRR` of `scaledHJBOperator` on `oneLayerPINN` and
`ntkResidualDiag` whenever $\partial_x u(x_r^i; \omega) \ne 0$ (`main.tex:531-574`). -/
theorem ntkBlockRR_scaledHJBOperator_eq_ntkResidualDiag (β γ N_x N_y : ℝ) (d₁ N_r : ℕ)
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2)) (ω : PINNInitSample) (i : Fin N_r)
    (hgrad_ne : ∇ (oneLayerPINN d₁ ω) (x_r i) 0 ≠ 0) :
    ntkBlockRR (fun z θ ↦ scaledHJBOperator β γ N_x N_y 0 0
        (oneLayerPINN d₁ (pinnOfParam d₁ θ)) z) x_r (pinnParamVec d₁ ω) i i =
      ntkResidualDiag β γ N_x N_y d₁ (x_r i) ω := by
  rw [ntkBlockRR_diag_eq]
  set z := x_r i
  set θ₀ := pinnParamVec d₁ ω
  set δ := ntkGateIndicator d₁ z ω
  have hθ₀ : ∇ (oneLayerPINN d₁ (pinnOfParam d₁ θ₀)) z 0 = ∇ (oneLayerPINN d₁ ω) z 0 := by
    rw [show oneLayerPINN d₁ (pinnOfParam d₁ θ₀) = oneLayerPINN d₁ ω from
      funext (oneLayerPINN_pinnOfParam_pinnParamVec d₁ ω)]
  have hd1_pos : (0 : ℝ) < Real.sqrt d₁ := by
    rcases Nat.eq_zero_or_pos d₁ with rfl | hd
    · exfalso; apply hgrad_ne; rw [gradient_oneLayerPINN_zero]; simp
    · exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hfeq : (fun θ ↦ scaledHJBOperator β γ N_x N_y 0 0
      (oneLayerPINN d₁ (pinnOfParam d₁ θ)) z) =ᶠ[𝓝 θ₀]
      (fun θ ↦ (β * z 0 * z 1 / N_y + δ * z 0) * (∇ (oneLayerPINN d₁ (pinnOfParam d₁ θ)) z 0) +
        ((γ - β * z 0 / N_x) * z 1) * (∇ (oneLayerPINN d₁ (pinnOfParam d₁ θ)) z 1)) := by
    rcases lt_or_gt_of_ne hgrad_ne with hlt | hgt
    · have hδ : δ = 0 := by
        dsimp only [δ, ntkGateIndicator]; rw [gradient_oneLayerPINN_zero] at hlt
        exact ite_eq_right_iff.mpr fun h ↦ by nlinarith [inv_pos.mpr hd1_pos]
      have hev : ∀ᶠ θ in 𝓝 θ₀, ∇ (oneLayerPINN d₁ (pinnOfParam d₁ θ)) z 0 < 0 :=
        (continuous_oneLayerPINN_grad_zero d₁ z).continuousAt.eventually
          (isOpen_Iio.mem_nhds (by dsimp only; rwa [hθ₀]))
      filter_upwards [hev] with θ hθ
      rw [scaledHJBOperator_def, scaledHJBHamiltonian_def, max_eq_right hθ.le, hδ]
      simp only [sub_zero, zero_mul, mul_zero]; ring
    · have hδ : δ = 1 := by
        dsimp only [δ, ntkGateIndicator]; rw [gradient_oneLayerPINN_zero] at hgt
        exact ite_eq_left_iff.mpr fun h ↦ by
          have := not_le.mp h; nlinarith [inv_pos.mpr hd1_pos]
      have hev : ∀ᶠ θ in 𝓝 θ₀, 0 < ∇ (oneLayerPINN d₁ (pinnOfParam d₁ θ)) z 0 :=
        (continuous_oneLayerPINN_grad_zero d₁ z).continuousAt.eventually
          (isOpen_Ioi.mem_nhds (by dsimp only; rwa [hθ₀]))
      filter_upwards [hev] with θ hθ
      rw [scaledHJBOperator_def, scaledHJBHamiltonian_def, max_eq_left hθ.le, hδ]
      simp only [sub_zero]; ring
  have hgrad_eq : ∇ (fun θ ↦ scaledHJBOperator β γ N_x N_y 0 0
      (oneLayerPINN d₁ (pinnOfParam d₁ θ)) z) θ₀ =
      ∇ (fun θ ↦ (β * z 0 * z 1 / N_y + δ * z 0) * (∇ (oneLayerPINN d₁ (pinnOfParam d₁ θ)) z 0) +
        ((γ - β * z 0 / N_x) * z 1) * (∇ (oneLayerPINN d₁ (pinnOfParam d₁ θ)) z 1)) θ₀ := by
    simp only [gradient, hfeq.fderiv_eq]
  rw [hgrad_eq, inner_gradient_oneLayerPINN_linearPDE]
  unfold ntkResidualDiag
  simp only [add_zero, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [δ]; ring

end

end Papers.arxiv_2502_19890
