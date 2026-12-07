module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. E. M. Janssen, "Analysis of
   quantities determining the critical inverse temperature in the annealed Potts model with
   Pareto vertex weights", arXiv:2508.21409 (v3), https://arxiv.org/abs/2508.21409. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21409.ParetoRoots
public import Papers.arxiv_2508_21409.SmallQIntegrals

/-!
# Small-$(q - 2)$ Asymptotics of $t_c''$

Formalization of the four small-$(q - 2)$ asymptotic regimes of $t_c''$ (`\ref{e122}`, `\ref{e124}`,
`\ref{e127}`, `\ref{e134}`) in Section 7 of A. J. E. M. Janssen, *Analysis of quantities determining
the critical inverse temperature in the annealed Potts model with Pareto vertex weights*
(`arXiv:2508.21409v3`).
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2508_21409

/-! ### The Four Asymptotic Regimes (`\ref{e122}`, `\ref{e124}`, `\ref{e127}`, `\ref{e134}`) -/

private lemma intervalIntegrable_rpow_of_pos {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ r) volume a b := by
  refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
  rw [uIcc_of_le hab] at hx
  exact (Real.continuousAt_rpow_const x r (Or.inl (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt

private lemma tildeT1_tau_four {q t : ℝ} (ht0 : 0 < t) (htb : t < Real.log (q - 1)) :
    tildeT1 4 q t = (1 / 8) * (Real.log (q - 1) * Real.log (Real.log (q - 1) / t) -
      (Real.log (q - 1) - t)) := by
  set b : ℝ := Real.log (q - 1); rw [tildeT1_def]; congr 1
  have hcongr : ∀ x ∈ uIcc t b, x ^ (-(4 : ℝ) + 3) * (b - x) = b * x⁻¹ - 1 := by
    intro x hx; rw [uIcc_of_le htb.le] at hx; have hx0 : 0 < x := lt_of_lt_of_le ht0 hx.1
    rw [show -(4 : ℝ) + 3 = -1 by norm_num, Real.rpow_neg_one]; have hx_ne : x ≠ 0 := hx0.ne'
    field_simp
  have hinv_int : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume t b :=
    intervalIntegral.intervalIntegrable_inv
      (fun x hx ↦ ne_of_gt (lt_of_lt_of_le ht0 (uIcc_of_le htb.le ▸ hx).1)) continuousOn_id
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub (hinv_int.const_mul b) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_inv_of_pos ht0 (lt_trans ht0 htb),
    intervalIntegral.integral_const, smul_eq_mul, mul_one,
    Real.log_div (lt_trans ht0 htb).ne' ht0.ne']

/-- Case (i), $\tau = 4$ (`\ref{e122}`):
$-\ln(q - 1) \ln(t_c'' / \ln(q - 1)) \to 8 C(4)$ as $q \downarrow 2$. -/
theorem tendsto_paretoTcDoublePrime_tau_four :
    Tendsto (fun q : ℝ ↦
      -Real.log (q - 1) * Real.log (paretoTcDoublePrime 4 q / Real.log (q - 1)))
      (𝓝[>] 2) (𝓝 (8 * smallQConst 4)) := by
  have hC_pos : 0 < smallQConst 4 := smallQConst_pos le_rfl (by norm_num)
  have hb_tendsto := tendsto_log_sub_one_nhdsGT_two
  have hb0 : Tendsto (fun q : ℝ ↦ Real.log (q - 1)) (𝓝[>] 2) (𝓝 0) :=
    hb_tendsto.mono_right nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]; intro ε hε
  set δ : ℝ := min (1 / 2) (ε / (16 * smallQConst 4))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  let c_lo : ℝ := 8 * smallQConst 4 * (1 + δ); let c_hi : ℝ := 8 * smallQConst 4 * (1 - δ)
  have hc_hi_pos : 0 < c_hi := by have : δ ≤ 1 / 2 := min_le_left _ _; dsimp [c_hi]; nlinarith
  have hlim_side : ∀ c > 0, Tendsto (fun q : ℝ ↦
      tildeT1 4 q (Real.log (q - 1) * Real.exp (-c / Real.log (q - 1))))
      (𝓝[>] 2) (𝓝 ((1 / 8) * c)) := by
    intro c hc
    have h_ev : ∀ᶠ q in 𝓝[>] (2 : ℝ),
        tildeT1 4 q (Real.log (q - 1) * Real.exp (-c / Real.log (q - 1))) =
        (1 / 8) * (c - Real.log (q - 1) * (1 - Real.exp (-c / Real.log (q - 1)))) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      set b : ℝ := Real.log (q - 1); have hb : 0 < b := Real.log_pos (by linarith [mem_Ioi.mp hq])
      have hb_ne : b ≠ 0 := hb.ne'
      have htb : b * Real.exp (-c / b) < b := by
        have h1 : Real.exp (-c / b) < 1 :=
          Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hb)
        nlinarith
      have hdiv : b / (b * Real.exp (-c / b)) = (Real.exp (-c / b))⁻¹ := by field_simp
      rw [tildeT1_tau_four (mul_pos hb (Real.exp_pos _)) htb, hdiv, Real.log_inv, Real.log_exp]
      have h1 : b * -(-c / b) = c := by field_simp
      rw [h1]; ring
    rw [tendsto_congr' h_ev]
    have h_exp0 : Tendsto (fun q : ℝ ↦ Real.exp (-c / Real.log (q - 1))) (𝓝[>] 2) (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact ((tendsto_inv_nhdsGT_zero.comp hb_tendsto).const_mul_atTop_of_neg
        (neg_neg_of_pos hc)).congr (fun q ↦ by simp [div_eq_mul_inv])
    convert ((tendsto_const_nhds (x := c)).sub
      (hb0.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h_exp0))).const_mul (1 / 8) using 2
    norm_num
  have hsand := eventually_paretoTcDoublePrime_sandwich (τ := 4) le_rfl (W := fun _ ↦ (1 : ℝ))
    (t_lo := fun q ↦ Real.log (q - 1) * Real.exp (-c_lo / Real.log (q - 1)))
    (t_hi := fun q ↦ Real.log (q - 1) * Real.exp (-c_hi / Real.log (q - 1)))
    (by nlinarith : smallQConst 4 < smallQConst 4 * (1 + δ))
    (by nlinarith : smallQConst 4 * (1 - δ) < smallQConst 4)
    (Eventually.of_forall fun _ ↦ zero_lt_one)
    (by filter_upwards [self_mem_nhdsWithin] with q hq
        exact mul_pos (Real.log_pos (by linarith [mem_Ioi.mp hq])) (Real.exp_pos _))
    (by filter_upwards [self_mem_nhdsWithin] with q hq
        have hb : 0 < Real.log (q - 1) := Real.log_pos (by linarith [mem_Ioi.mp hq])
        dsimp [c_lo, c_hi]; gcongr; nlinarith)
    (by filter_upwards [self_mem_nhdsWithin] with q hq
        have hb : 0 < Real.log (q - 1) := Real.log_pos (by linarith [mem_Ioi.mp hq])
        have h1 : Real.exp (-c_hi / Real.log (q - 1)) < 1 :=
          Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hb)
        nlinarith)
    (by have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hb0.const_mul 24)).mul
          (hlim_side c_lo (by dsimp [c_lo]; positivity))
        have h' : (1 - 24 * (0 : ℝ)) * ((1 / 8) * c_lo) = smallQConst 4 * (1 + δ) := by
          dsimp [c_lo]; ring
        rw [h'] at h; exact h.congr fun _ ↦ (div_one _).symm)
    (by simpa using tendsto_T2_smallQConst (τ := 4) le_rfl (by norm_num))
    (by have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (hb0.const_mul 24)).mul
          (hlim_side c_hi hc_hi_pos)
        have h' : (1 + 24 * (0 : ℝ)) * ((1 / 8) * c_hi) = smallQConst 4 * (1 - δ) := by
          dsimp [c_hi]; ring
        rw [h'] at h; exact h.congr fun _ ↦ (div_one _).symm)
  filter_upwards [self_mem_nhdsWithin, hsand] with q hq ⟨hlow, hhigh⟩
  set b : ℝ := Real.log (q - 1); have hb : 0 < b := Real.log_pos (by linarith [mem_Ioi.mp hq])
  have htc_pos : 0 < paretoTcDoublePrime 4 q := lt_trans (mul_pos hb (Real.exp_pos _)) hlow
  have hlt1 : Real.exp (-c_lo / b) < paretoTcDoublePrime 4 q / b :=
    (lt_div_iff₀ hb).mpr (by linarith [mul_comm b (Real.exp (-c_lo / b))])
  have hlt2 : paretoTcDoublePrime 4 q / b < Real.exp (-c_hi / b) :=
    (div_lt_iff₀ hb).mpr (by linarith [mul_comm b (Real.exp (-c_hi / b))])
  have hlog1 : -c_lo / b < Real.log (paretoTcDoublePrime 4 q / b) := by
    simpa using Real.log_lt_log (Real.exp_pos _) hlt1
  have hlog2 : Real.log (paretoTcDoublePrime 4 q / b) < -c_hi / b := by
    simpa using Real.log_lt_log (div_pos htc_pos hb) hlt2
  have hb_ne : b ≠ 0 := hb.ne'
  have hprod1 : c_hi < -b * Real.log (paretoTcDoublePrime 4 q / b) := by
    have := mul_lt_mul_of_pos_left hlog2 hb
    have : b * (-c_hi / b) = -c_hi := by field_simp
    linarith
  have hprod2 : -b * Real.log (paretoTcDoublePrime 4 q / b) < c_lo := by
    have := mul_lt_mul_of_pos_left hlog1 hb
    have : b * (-c_lo / b) = -c_lo := by field_simp
    linarith
  rw [Real.dist_eq, abs_lt]
  have hδ_le : δ ≤ ε / (16 * smallQConst 4) := min_le_right _ _
  have hδ_mul : 8 * smallQConst 4 * δ < ε := by
    have : 8 * smallQConst 4 * δ ≤ 8 * smallQConst 4 * (ε / (16 * smallQConst 4)) := by gcongr
    have hC_ne : smallQConst 4 ≠ 0 := hC_pos.ne'
    have : 8 * smallQConst 4 * (ε / (16 * smallQConst 4)) = ε / 2 := by field_simp; ring
    linarith
  dsimp [c_lo, c_hi] at hprod1 hprod2; constructor <;> linarith

private lemma tildeT1_between_four_five {τ q t : ℝ} (hτ1 : 4 < τ) (hτ2 : τ < 5)
    (hq : 2 < q) (ht0 : 0 < t) (htb : t < Real.log (q - 1)) :
    tildeT1 τ q t = (1 / 8) *
      ((Real.log (q - 1) * t ^ (-(τ - 4)) - Real.log (q - 1) ^ (-(τ - 4) + 1)) / (τ - 4) -
        (Real.log (q - 1) ^ (-τ + 5) - t ^ (-τ + 5)) / (-τ + 5)) := by
  set b : ℝ := Real.log (q - 1); have hb : 0 < b := Real.log_pos (by linarith)
  rw [tildeT1_def]; congr 1
  have hcongr : ∀ x ∈ uIcc t b, x ^ (-τ + 3) * (b - x) = b * x ^ (-τ + 3) - x ^ (-τ + 4) := by
    intro x hx; rw [uIcc_of_le htb.le] at hx; have hx0 : 0 < x := lt_of_lt_of_le ht0 hx.1
    calc
      x ^ (-τ + 3) * (b - x) = x ^ (-τ + 3) * b - x ^ (-τ + 3) * x := mul_sub _ _ _
      _ = b * x ^ (-τ + 3) - x ^ (-τ + 4) := by
          rw [mul_comm (x ^ _), show (-τ + 4 : ℝ) = (-τ + 3) + 1 by ring, Real.rpow_add_one hx0.ne']
  have hne1 : (-τ + 3 : ℝ) ≠ -1 := by linarith
  have hne2 : (-τ + 4 : ℝ) ≠ -1 := by linarith
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub ((intervalIntegrable_rpow_of_pos ht0 htb.le).const_mul b)
      (intervalIntegrable_rpow_of_pos ht0 htb.le),
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inr ⟨hne1, notMem_uIcc_of_lt ht0 (lt_trans ht0 htb)⟩),
    integral_rpow (Or.inr ⟨hne2, notMem_uIcc_of_lt ht0 (lt_trans ht0 htb)⟩),
    show -τ + 3 + 1 = -(τ - 4) by ring, show -τ + 4 + 1 = -τ + 5 by ring]
  have hb_mul : b * b ^ (-(τ - 4)) = b ^ (-(τ - 4) + 1) := by
    rw [mul_comm, Real.rpow_add_one hb.ne']
  have hτ4 : τ - 4 ≠ 0 := by linarith
  have hτ4' : -(τ - 4) ≠ 0 := by linarith
  calc
    b * ((b ^ (-(τ - 4)) - t ^ (-(τ - 4))) / (-(τ - 4))) -
        (b ^ (-τ + 5) - t ^ (-τ + 5)) / (-τ + 5)
      = (b * b ^ (-(τ - 4)) - b * t ^ (-(τ - 4))) / (-(τ - 4)) -
          (b ^ (-τ + 5) - t ^ (-τ + 5)) / (-τ + 5) := by ring
    _ = (b ^ (-(τ - 4) + 1) - b * t ^ (-(τ - 4))) / (-(τ - 4)) -
          (b ^ (-τ + 5) - t ^ (-τ + 5)) / (-τ + 5) := by rw [hb_mul]
    _ = (b * t ^ (-(τ - 4)) - b ^ (-(τ - 4) + 1)) / (τ - 4) -
          (b ^ (-τ + 5) - t ^ (-τ + 5)) / (-τ + 5) := by field_simp; ring

/-- Case (ii), $4 < \tau < 5$ (`\ref{e124}`):
$t_c'' / (\ln(q - 1) / (8 (\tau - 4) C(\tau)))^{1 / (\tau - 4)} \to 1$ as $q \downarrow 2$. -/
theorem tendsto_paretoTcDoublePrime_tau_between_four_five {τ : ℝ} (hτ1 : 4 < τ) (hτ2 : τ < 5) :
    Tendsto (fun q : ℝ ↦
      paretoTcDoublePrime τ q /
        (Real.log (q - 1) / (8 * (τ - 4) * smallQConst τ)) ^ (1 / (τ - 4)))
      (𝓝[>] 2) (𝓝 1) := by
  have hC_pos : 0 < smallQConst τ := smallQConst_pos hτ1.le hτ2
  have hb_tendsto := tendsto_log_sub_one_nhdsGT_two
  have hb0 : Tendsto (fun q : ℝ ↦ Real.log (q - 1)) (𝓝[>] 2) (𝓝 0) :=
    hb_tendsto.mono_right nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]; intro ε hε
  have hp_pos : 0 < τ - 4 := by linarith
  have hcont_rpow : ContinuousAt (fun x : ℝ ↦ x ^ (-(1 / (τ - 4)))) 1 :=
    Real.continuousAt_rpow_const 1 (-(1 / (τ - 4))) (Or.inl one_ne_zero)
  rw [Metric.continuousAt_iff] at hcont_rpow
  obtain ⟨η, hη_pos, hη_spec⟩ := hcont_rpow ε hε
  set δ : ℝ := min (1 / 2) (η / 2); have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hη_pos)
  let K_lo : ℝ := 8 * (τ - 4) * smallQConst τ * (1 + δ)
  let K_hi : ℝ := 8 * (τ - 4) * smallQConst τ * (1 - δ)
  have hK_lo_pos : 0 < K_lo := by dsimp [K_lo]; positivity
  have hK_hi_pos : 0 < K_hi := by have : δ ≤ 1 / 2 := min_le_left _ _; dsimp [K_hi]; nlinarith
  have ht_ratio_tendsto : ∀ K > 0,
      Tendsto (fun q : ℝ ↦ (Real.log (q - 1) / K) ^ (1 / (τ - 4)) / Real.log (q - 1))
        (𝓝[>] 2) (𝓝 0) := by
    intro K hK
    have h_eq : ∀ᶠ q in 𝓝[>] (2 : ℝ),
        (Real.log (q - 1) / K) ^ (1 / (τ - 4)) / Real.log (q - 1) =
        K ^ (-(1 / (τ - 4))) * (Real.log (q - 1)) ^ ((5 - τ) / (τ - 4)) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hb : 0 < Real.log (q - 1) := Real.log_pos (by linarith [mem_Ioi.mp hq])
      rw [Real.div_rpow hb.le hK.le, div_eq_mul_inv, div_eq_mul_inv,
        ← Real.rpow_neg_one (K ^ (1 / (τ - 4))), ← Real.rpow_mul hK.le, mul_neg_one]
      have hsub : (Real.log (q - 1)) ^ (1 / (τ - 4)) * (Real.log (q - 1))⁻¹ =
          (Real.log (q - 1)) ^ ((5 - τ) / (τ - 4)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hb]; congr 1
        have : τ - 4 ≠ 0 := hp_pos.ne'; field_simp; ring
      rw [mul_assoc, mul_comm (K ^ _), ← mul_assoc, hsub, mul_comm]
    rw [tendsto_congr' h_eq]
    have hz : (0 : ℝ) ^ ((5 - τ) / (τ - 4)) = 0 :=
      Real.zero_rpow (div_pos (sub_pos.mpr hτ2) hp_pos).ne'
    have h0 : Tendsto (fun q : ℝ ↦ (Real.log (q - 1)) ^ ((5 - τ) / (τ - 4))) (𝓝[>] 2) (𝓝 0) := by
      rw [← hz]; exact (Real.continuousAt_rpow_const 0 ((5 - τ) / (τ - 4))
        (Or.inr (div_pos (sub_pos.mpr hτ2) hp_pos).le)).tendsto.comp hb0
    simpa using h0.const_mul (K ^ (-(1 / (τ - 4))))
  have hlim_T1 : ∀ K > 0, Tendsto (fun q : ℝ ↦
      tildeT1 τ q ((Real.log (q - 1) / K) ^ (1 / (τ - 4))))
      (𝓝[>] 2) (𝓝 (K / (8 * (τ - 4)))) := by
    intro K hK
    have hev_lt : ∀ᶠ q in 𝓝[>] (2 : ℝ),
        (Real.log (q - 1) / K) ^ (1 / (τ - 4)) < Real.log (q - 1) := by
      filter_upwards [self_mem_nhdsWithin,
        (ht_ratio_tendsto K hK).eventually (Iio_mem_nhds zero_lt_one)] with q hq hrat
      exact (div_lt_one (Real.log_pos (by linarith [mem_Ioi.mp hq]))).mp hrat
    have h_eq : ∀ᶠ q in 𝓝[>] (2 : ℝ),
        tildeT1 τ q ((Real.log (q - 1) / K) ^ (1 / (τ - 4))) =
        (1 / 8) * ((K - Real.log (q - 1) ^ (-τ + 5)) / (τ - 4) -
          (Real.log (q - 1) ^ (-τ + 5) -
            ((Real.log (q - 1) / K) ^ (1 / (τ - 4))) ^ (-τ + 5)) / (-τ + 5)) := by
      filter_upwards [self_mem_nhdsWithin, hev_lt] with q hq hlt
      set b : ℝ := Real.log (q - 1); have hb : 0 < b := Real.log_pos (by linarith [mem_Ioi.mp hq])
      rw [tildeT1_between_four_five hτ1 hτ2 (mem_Ioi.mp hq)
        (Real.rpow_pos_of_pos (div_pos hb hK) _) hlt]
      have hpow_cancel : ((b / K) ^ (1 / (τ - 4))) ^ (-(τ - 4)) = K / b := by
        rw [← Real.rpow_mul (div_pos hb hK).le]
        have hexp : (1 / (τ - 4)) * (-(τ - 4)) = -1 := by
          have : τ - 4 ≠ 0 := hp_pos.ne'; field_simp
        rw [hexp, Real.rpow_neg_one, inv_div]
      rw [hpow_cancel, show -(τ - 4) + 1 = -τ + 5 by ring, mul_div_cancel₀ _ hb.ne']
    rw [tendsto_congr' h_eq]
    have hz5 : (0 : ℝ) ^ (-τ + 5) = 0 := Real.zero_rpow (by linarith)
    have hpow_b : Tendsto (fun q : ℝ ↦ Real.log (q - 1) ^ (-τ + 5)) (𝓝[>] 2) (𝓝 0) := by
      rw [← hz5]; exact (Real.continuousAt_rpow_const 0 (-τ + 5)
        (Or.inr (by linarith : 0 ≤ -τ + 5))).tendsto.comp hb0
    have hpow_t : Tendsto (fun q : ℝ ↦ ((Real.log (q - 1) / K) ^ (1 / (τ - 4))) ^ (-τ + 5))
        (𝓝[>] 2) (𝓝 0) := by
      have ht0 : Tendsto (fun q : ℝ ↦ (Real.log (q - 1) / K) ^ (1 / (τ - 4))) (𝓝[>] 2) (𝓝 0) := by
        have hbK : Tendsto (fun q : ℝ ↦ Real.log (q - 1) / K) (𝓝[>] 2) (𝓝 0) := by
          simpa using hb0.div_const K
        have hz : (0 : ℝ) ^ (1 / (τ - 4)) = 0 := Real.zero_rpow (by positivity)
        rw [← hz]; exact (Real.continuousAt_rpow_const 0 (1 / (τ - 4))
          (Or.inr (by positivity))).tendsto.comp hbK
      rw [← hz5]; exact (Real.continuousAt_rpow_const 0 (-τ + 5)
        (Or.inr (by linarith : 0 ≤ -τ + 5))).tendsto.comp ht0
    have hlim := ((((tendsto_const_nhds (x := K)).sub hpow_b).div_const (τ - 4)).sub
      ((hpow_b.sub hpow_t).div_const (-τ + 5))).const_mul (1 / 8)
    convert hlim using 2; have : τ - 4 ≠ 0 := hp_pos.ne'; field_simp; ring
  have hsand := eventually_paretoTcDoublePrime_sandwich (τ := τ) hτ1.le (W := fun _ ↦ (1 : ℝ))
    (t_lo := fun q ↦ (Real.log (q - 1) / K_lo) ^ (1 / (τ - 4)))
    (t_hi := fun q ↦ (Real.log (q - 1) / K_hi) ^ (1 / (τ - 4)))
    (by nlinarith : smallQConst τ < smallQConst τ * (1 + δ))
    (by nlinarith : smallQConst τ * (1 - δ) < smallQConst τ)
    (Eventually.of_forall fun _ ↦ zero_lt_one)
    (by filter_upwards [self_mem_nhdsWithin] with q hq
        exact Real.rpow_pos_of_pos
          (div_pos (Real.log_pos (by linarith [mem_Ioi.mp hq])) hK_lo_pos) _)
    (by filter_upwards [self_mem_nhdsWithin] with q hq
        have hb : 0 < Real.log (q - 1) := Real.log_pos (by linarith [mem_Ioi.mp hq])
        exact Real.rpow_lt_rpow (div_pos hb hK_lo_pos).le
          (div_lt_div_of_pos_left hb hK_hi_pos (by dsimp [K_hi, K_lo]; nlinarith)) (by positivity))
    (by filter_upwards [self_mem_nhdsWithin,
          (ht_ratio_tendsto K_hi hK_hi_pos).eventually (Iio_mem_nhds zero_lt_one)] with q hq hrat
        exact (div_lt_one (Real.log_pos (by linarith [mem_Ioi.mp hq]))).mp hrat)
    (by have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hb0.const_mul 24)).mul
          (hlim_T1 K_lo hK_lo_pos)
        have h' : (1 - 24 * (0 : ℝ)) * (K_lo / (8 * (τ - 4))) = smallQConst τ * (1 + δ) := by
          dsimp [K_lo]; have : τ - 4 ≠ 0 := hp_pos.ne'; field_simp; ring
        rw [h'] at h; exact h.congr fun _ ↦ (div_one _).symm)
    (by simpa using tendsto_T2_smallQConst hτ1.le hτ2)
    (by have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (hb0.const_mul 24)).mul
          (hlim_T1 K_hi hK_hi_pos)
        have h' : (1 + 24 * (0 : ℝ)) * (K_hi / (8 * (τ - 4))) = smallQConst τ * (1 - δ) := by
          dsimp [K_hi]; have : τ - 4 ≠ 0 := hp_pos.ne'; field_simp; ring
        rw [h'] at h; exact h.congr fun _ ↦ (div_one _).symm)
  filter_upwards [self_mem_nhdsWithin, hsand] with q hq ⟨hlow, hhigh⟩
  set b : ℝ := Real.log (q - 1); have hb : 0 < b := Real.log_pos (by linarith [mem_Ioi.mp hq])
  set scale : ℝ := (b / (8 * (τ - 4) * smallQConst τ)) ^ (1 / (τ - 4))
  have hscale_pos : 0 < scale := Real.rpow_pos_of_pos (by positivity [hb]) _
  have h1δ : 0 < 1 - δ := by have : δ ≤ 1 / 2 := min_le_left _ _; linarith
  have hratio_lo : (1 + δ) ^ (-(1 / (τ - 4))) < paretoTcDoublePrime τ q / scale := by
    have h_eq : (b / K_lo) ^ (1 / (τ - 4)) / scale = (1 + δ) ^ (-(1 / (τ - 4))) := by
      dsimp [scale, K_lo]; rw [← div_div, Real.div_rpow (by positivity [hb]) (by positivity),
        div_div_cancel_left₀ hscale_pos.ne', one_div, Real.rpow_neg (by positivity)]
    rw [← h_eq]; exact div_lt_div_of_pos_right hlow hscale_pos
  have hratio_hi : paretoTcDoublePrime τ q / scale < (1 - δ) ^ (-(1 / (τ - 4))) := by
    have h_eq : (b / K_hi) ^ (1 / (τ - 4)) / scale = (1 - δ) ^ (-(1 / (τ - 4))) := by
      dsimp [scale, K_hi]; rw [← div_div, Real.div_rpow (by positivity [hb]) h1δ.le,
        div_div_cancel_left₀ hscale_pos.ne', one_div, Real.rpow_neg h1δ.le]
    rw [← h_eq]; exact div_lt_div_of_pos_right hhigh hscale_pos
  have h_err1 := hη_spec (x := 1 + δ) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
    linarith [min_le_right (1 / 2 : ℝ) (η / 2)])
  have h_err2 := hη_spec (x := 1 - δ) (by
    rw [Real.dist_eq, show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    linarith [min_le_right (1 / 2 : ℝ) (η / 2)])
  rw [Real.one_rpow, Real.dist_eq, abs_lt] at h_err1 h_err2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma tildeT1_tau_five {q t : ℝ} (ht0 : 0 < t) (htb : t < Real.log (q - 1)) :
    tildeT1 5 q t = (1 / 8) *
      (Real.log (q - 1) / t - 1 - Real.log (Real.log (q - 1) / t)) := by
  set b : ℝ := Real.log (q - 1); have hb : 0 < b := lt_trans ht0 htb
  rw [tildeT1_def]; congr 1
  have hcongr : ∀ x ∈ uIcc t b, x ^ (-(5 : ℝ) + 3) * (b - x) = b * x ^ (-2 : ℝ) - x⁻¹ := by
    intro x hx; rw [uIcc_of_le htb.le] at hx; have hx0 : 0 < x := lt_of_lt_of_le ht0 hx.1
    rw [show -(5 : ℝ) + 3 = -2 by norm_num, Real.rpow_neg hx0.le,
      show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hx_ne : x ≠ 0 := hx0.ne'; field_simp
  have hinv_int : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume t b :=
    intervalIntegral.intervalIntegrable_inv
      (fun x hx ↦ ne_of_gt (lt_of_lt_of_le ht0 (uIcc_of_le htb.le ▸ hx).1)) continuousOn_id
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub ((intervalIntegrable_rpow_of_pos ht0 htb.le).const_mul b)
      hinv_int, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inr ⟨by norm_num, notMem_uIcc_of_lt ht0 (lt_trans ht0 htb)⟩),
    integral_inv_of_pos ht0 (lt_trans ht0 htb),
    Real.log_div (lt_trans ht0 htb).ne' ht0.ne',
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
  have hb_ne : b ≠ 0 := hb.ne'; have ht_ne : t ≠ 0 := ht0.ne'; field_simp; ring

/-- Case (iii), $\tau = 5$ (`\ref{e127}`):
$t_c'' / (\ln(q - 1) / (-\ln \ln(q - 1))) \to 1$ as $q \downarrow 2$. -/
theorem tendsto_paretoTcDoublePrime_tau_five :
    Tendsto (fun q : ℝ ↦
      paretoTcDoublePrime 5 q / (Real.log (q - 1) / (-Real.log (Real.log (q - 1)))))
      (𝓝[>] 2) (𝓝 1) := by
  have hb_tendsto := tendsto_log_sub_one_nhdsGT_two
  have hb0 : Tendsto (fun q : ℝ ↦ Real.log (q - 1)) (𝓝[>] 2) (𝓝 0) :=
    hb_tendsto.mono_right nhdsWithin_le_nhds
  have hL_atTop : Tendsto (fun q : ℝ ↦ Real.log (1 / Real.log (q - 1))) (𝓝[>] 2) atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_inv_nhdsGT_zero.comp hb_tendsto).congr fun q ↦ (one_div _).symm)
  have hT2_lim : Tendsto (fun q : ℝ ↦
      (∫ v in Ioi (0 : ℝ), v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-(5 : ℝ) + 3)) /
        Real.log (1 / Real.log (q - 1))) (𝓝[>] 2) (𝓝 (1 / 8)) := by
    have hdiff0 : Tendsto (fun q : ℝ ↦
        ((∫ v in Ioi (0 : ℝ),
          v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-(5 : ℝ) + 3)) -
          (1 / 8) * Real.log (1 / Real.log (q - 1))) / Real.log (1 / Real.log (q - 1)))
        (𝓝[>] 2) (𝓝 0) := by
      have hcond : ∀ᶠ q in 𝓝[>] (2 : ℝ),
          |((∫ v in Ioi (0 : ℝ),
            v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-(5 : ℝ) + 3)) -
            (1 / 8) * Real.log (1 / Real.log (q - 1)))| ≤ 106 ∧
          0 < Real.log (1 / Real.log (q - 1)) := by
        filter_upwards [self_mem_nhdsWithin,
          hb0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
          hL_atTop.eventually_gt_atTop 0] with q hq hb hL
        exact ⟨T2_tau_five_bound (mem_Ioi.mp hq) hb.le, hL⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        ((tendsto_const_nhds (x := (-106 : ℝ))).div_atTop hL_atTop)
        ((tendsto_const_nhds (x := (106 : ℝ))).div_atTop hL_atTop)
        (hcond.mono fun q ⟨hb, hL⟩ ↦ div_le_div_of_nonneg_right (abs_le.mp hb).1 hL.le)
        (hcond.mono fun q ⟨hb, hL⟩ ↦ div_le_div_of_nonneg_right (abs_le.mp hb).2 hL.le)
    have h_add := hdiff0.add_const (1 / 8); simp only [zero_add] at h_add
    refine h_add.congr' (hL_atTop.eventually_gt_atTop 0 |>.mono fun q hL ↦ ?_)
    have hL_ne : Real.log (1 / Real.log (q - 1)) ≠ 0 := hL.ne'; field_simp; ring
  rw [Metric.tendsto_nhds]; intro ε hε
  set δ : ℝ := min (1 / 2) (ε / (2 * (1 + ε)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  let c_lo : ℝ := 1 + δ; let c_hi : ℝ := 1 - δ
  have hc_hi_pos : 0 < c_hi := by have : δ ≤ 1 / 2 := min_le_left _ _; dsimp [c_hi]; linarith
  have hlog_self : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop Real.tendsto_sqrt_atTop) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact div_nonneg (Real.log_nonneg hx) (by linarith)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
      have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
        have := Real.log_pow (Real.sqrt x) 2; rw [Real.sq_sqrt hx_pos.le] at this; exact this
      have hlog_le : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
        linarith [Real.log_le_sub_one_of_pos hs_pos]
      rw [div_le_div_iff₀ hx_pos hs_pos, hlog_sq]; nlinarith [Real.sq_sqrt hx_pos.le]
  have hlim_T1 : ∀ c > 0, Tendsto (fun q : ℝ ↦
      tildeT1 5 q (Real.log (q - 1) / (c * Real.log (1 / Real.log (q - 1)))) /
        Real.log (1 / Real.log (q - 1))) (𝓝[>] 2) (𝓝 ((1 / 8) * c)) := by
    intro c hc
    have h_eq : ∀ᶠ q in 𝓝[>] (2 : ℝ),
        tildeT1 5 q (Real.log (q - 1) / (c * Real.log (1 / Real.log (q - 1)))) /
          Real.log (1 / Real.log (q - 1)) =
        (1 / 8) * (c - (1 + Real.log (c * Real.log (1 / Real.log (q - 1)))) /
          Real.log (1 / Real.log (q - 1))) := by
      filter_upwards [self_mem_nhdsWithin, hL_atTop.eventually_gt_atTop (1 / c)] with q hq hL
      set b : ℝ := Real.log (q - 1); set L : ℝ := Real.log (1 / b)
      have hb : 0 < b := Real.log_pos (by linarith [mem_Ioi.mp hq])
      have hcL : 1 < c * L := (div_lt_iff₀' hc).mp hL
      have hL_pos : 0 < L := by nlinarith
      have hdiv : b / (b / (c * L)) = c * L := by have hb_ne : b ≠ 0 := hb.ne'; field_simp
      rw [tildeT1_tau_five (div_pos hb (by positivity)) (div_lt_self hb hcL), hdiv]
      have hL_ne : L ≠ 0 := hL_pos.ne'; field_simp; ring
    rw [tendsto_congr' h_eq]
    have hlog_div0 : Tendsto (fun q : ℝ ↦
        (1 + Real.log (c * Real.log (1 / Real.log (q - 1)))) / Real.log (1 / Real.log (q - 1)))
        (𝓝[>] 2) (𝓝 0) := by
      have h2 : Tendsto (fun q : ℝ ↦
          Real.log (c * Real.log (1 / Real.log (q - 1))) / Real.log (1 / Real.log (q - 1)))
          (𝓝[>] 2) (𝓝 0) := by
        have h_eq' : ∀ᶠ q in 𝓝[>] (2 : ℝ),
            Real.log (c * Real.log (1 / Real.log (q - 1))) / Real.log (1 / Real.log (q - 1)) =
            Real.log c / Real.log (1 / Real.log (q - 1)) +
              Real.log (Real.log (1 / Real.log (q - 1))) / Real.log (1 / Real.log (q - 1)) := by
          filter_upwards [hL_atTop.eventually_gt_atTop 0] with q hL
          rw [Real.log_mul hc.ne' hL.ne', add_div]
        rw [tendsto_congr' h_eq']
        simpa using ((tendsto_const_nhds (x := Real.log c)).div_atTop hL_atTop).add
          (hlog_self.comp hL_atTop)
      have h3 := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hL_atTop).add h2
      convert h3 using 1; · ext q; rw [add_div]
      · norm_num
    convert ((tendsto_const_nhds (x := c)).sub hlog_div0).const_mul (1 / 8) using 1; norm_num
  have hb_ev : ∀ᶠ q in 𝓝[>] (2 : ℝ), 0 < Real.log (q - 1) := by
    filter_upwards [self_mem_nhdsWithin] with q hq; exact Real.log_pos (by linarith [mem_Ioi.mp hq])
  have hsand := eventually_paretoTcDoublePrime_sandwich (τ := 5) (by norm_num)
    (W := fun q ↦ Real.log (1 / Real.log (q - 1)))
    (t_lo := fun q ↦ Real.log (q - 1) / (c_lo * Real.log (1 / Real.log (q - 1))))
    (t_hi := fun q ↦ Real.log (q - 1) / (c_hi * Real.log (1 / Real.log (q - 1))))
    (by linarith : (1 / 8 : ℝ) < (1 / 8) * (1 + δ))
    (by linarith : (1 / 8 : ℝ) * (1 - δ) < 1 / 8) (hL_atTop.eventually_gt_atTop 0)
    (by filter_upwards [hb_ev, hL_atTop.eventually_gt_atTop 0] with q hb hL
        exact div_pos hb (mul_pos (by dsimp [c_lo]; linarith) hL))
    (by filter_upwards [hb_ev, hL_atTop.eventually_gt_atTop 0] with q hb hL
        exact div_lt_div_of_pos_left hb (mul_pos hc_hi_pos hL)
          (mul_lt_mul_of_pos_right (by dsimp [c_hi, c_lo]; linarith) hL))
    (by filter_upwards [hb_ev, hL_atTop.eventually_gt_atTop (1 / c_hi)] with q hb hL
        exact div_lt_self hb ((div_lt_iff₀' hc_hi_pos).mp hL))
    (by simpa [c_lo] using (((tendsto_const_nhds (x := (1 : ℝ))).sub (hb0.const_mul 24)).mul
          (hlim_T1 c_lo (by dsimp [c_lo]; linarith))).congr fun _ ↦ (mul_div_assoc _ _ _).symm)
    hT2_lim
    (by simpa [c_hi] using (((tendsto_const_nhds (x := (1 : ℝ))).add (hb0.const_mul 24)).mul
          (hlim_T1 c_hi hc_hi_pos)).congr fun _ ↦ (mul_div_assoc _ _ _).symm)
  filter_upwards [self_mem_nhdsWithin, hL_atTop.eventually_gt_atTop 0, hsand] with
    q hq hL ⟨hlow, hhigh⟩
  set b : ℝ := Real.log (q - 1); set L : ℝ := Real.log (1 / b)
  have hb : 0 < b := Real.log_pos (by linarith [mem_Ioi.mp hq])
  have hL_eq : -Real.log b = L := by dsimp [L]; rw [one_div, Real.log_inv]
  set scale : ℝ := b / (-Real.log b)
  have hscale_pos : 0 < scale := by dsimp [scale]; rw [hL_eq]; exact div_pos hb hL
  have hb_ne : b ≠ 0 := hb.ne'; have hL_ne : L ≠ 0 := hL.ne'
  have hratio_lo : 1 / (1 + δ) < paretoTcDoublePrime 5 q / scale := by
    have h_eq : (b / (c_lo * L)) / scale = 1 / (1 + δ) := by
      dsimp [scale, c_lo]; rw [hL_eq]; field_simp
    rw [← h_eq]; exact div_lt_div_of_pos_right hlow hscale_pos
  have hratio_hi : paretoTcDoublePrime 5 q / scale < 1 / (1 - δ) := by
    have h_eq : (b / (c_hi * L)) / scale = 1 / (1 - δ) := by
      dsimp [scale, c_hi]; rw [hL_eq]; field_simp
    rw [← h_eq]; exact div_lt_div_of_pos_right hhigh hscale_pos
  have hδ_le : δ ≤ ε / (2 * (1 + ε)) := min_le_right _ _; have h1e : 1 + ε ≠ 0 := by linarith
  have hδ_mul : δ * (1 + ε) < ε := by
    have h1 : δ * (1 + ε) ≤ (ε / (2 * (1 + ε))) * (1 + ε) := by gcongr
    have h2 : (ε / (2 * (1 + ε))) * (1 + ε) = ε / 2 := by field_simp
    linarith
  have h_b1 : 1 - ε < 1 / (1 + δ) := by rw [lt_div_iff₀ (by linarith)]; nlinarith
  have h_b2 : 1 / (1 - δ) < 1 + ε := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma tildeT1_tau_gt_five {τ q α : ℝ} (hτ : 5 < τ) (hα0 : 0 < α) (hα1 : α < 1)
    (hb : 0 < Real.log (q - 1)) :
    tildeT1 τ q (α * Real.log (q - 1)) = (1 / 8) * Real.log (q - 1) ^ (-τ + 5) *
      (1 / ((τ - 4) * (τ - 5)) + α ^ (-τ + 4) / (τ - 4) - α ^ (-τ + 5) / (τ - 5)) := by
  set b : ℝ := Real.log (q - 1)
  have ht0 : 0 < α * b := mul_pos hα0 hb; have htb : α * b < b := mul_lt_of_lt_one_left hb hα1
  have ⟨hne1, hne2, hτ4, hτ5⟩ :
      (-τ + 3 : ℝ) ≠ -1 ∧ (-τ + 4 : ℝ) ≠ -1 ∧ τ - 4 ≠ 0 ∧ τ - 5 ≠ 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [tildeT1_def]
  have hcongr : ∀ x ∈ uIcc (α * b) b, x ^ (-τ + 3) * (b - x) = b * x ^ (-τ + 3) - x ^ (-τ + 4) := by
    intro x hx; rw [uIcc_of_le htb.le] at hx; have hx0 : 0 < x := lt_of_lt_of_le ht0 hx.1
    rw [mul_sub, mul_comm (x ^ _), show (-τ + 4 : ℝ) = (-τ + 3) + 1 by ring,
      Real.rpow_add_one hx0.ne']
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub ((intervalIntegrable_rpow_of_pos ht0 htb.le).const_mul b)
      (intervalIntegrable_rpow_of_pos ht0 htb.le), intervalIntegral.integral_const_mul,
    integral_rpow (Or.inr ⟨hne1, notMem_uIcc_of_lt ht0 (lt_trans ht0 htb)⟩),
    integral_rpow (Or.inr ⟨hne2, notMem_uIcc_of_lt ht0 (lt_trans ht0 htb)⟩),
    show -τ + 3 + 1 = -τ + 4 by ring, show -τ + 4 + 1 = -τ + 5 by ring,
    Real.mul_rpow hα0.le hb.le, Real.mul_rpow hα0.le hb.le]
  have hb_mul : b * b ^ (-τ + 4) = b ^ (-τ + 5) := by
    rw [mul_comm, show (-τ + 5 : ℝ) = (-τ + 4) + 1 by ring, Real.rpow_add_one hb.ne']
  have hinv4 : (-τ + 4 : ℝ)⁻¹ = -(τ - 4)⁻¹ := by rw [show (-τ + 4 : ℝ) = -(τ - 4) by ring, inv_neg]
  have hinv5 : (-τ + 5 : ℝ)⁻¹ = -(τ - 5)⁻¹ := by rw [show (-τ + 5 : ℝ) = -(τ - 5) by ring, inv_neg]
  have hden : 1 / ((τ - 4) * (τ - 5)) = (τ - 5)⁻¹ - (τ - 4)⁻¹ := by field_simp; ring
  rw [mul_sub (b := b * _), show b * ((b ^ (-τ + 4) - α ^ (-τ + 4) * b ^ (-τ + 4)) / (-τ + 4)) =
      (b * b ^ (-τ + 4) - α ^ (-τ + 4) * (b * b ^ (-τ + 4))) / (-τ + 4) by ring, hb_mul,
    div_eq_mul_inv _ (-τ + 4), div_eq_mul_inv _ (-τ + 5), hinv4, hinv5,
    div_eq_mul_inv _ (τ - 4), div_eq_mul_inv _ (τ - 5), hden]; ring

/-- Case (iv), $\tau > 5$ (`\ref{e134}`):
$t_c'' / \ln(q - 1) \to (\tau - 5) / (\tau - 4)$ as $q \downarrow 2$. -/
theorem tendsto_paretoTcDoublePrime_tau_gt_five {τ : ℝ} (hτ : 5 < τ) :
    Tendsto (fun q : ℝ ↦ paretoTcDoublePrime τ q / Real.log (q - 1))
      (𝓝[>] 2) (𝓝 ((τ - 5) / (τ - 4))) := by
  have hb0 : Tendsto (fun q : ℝ ↦ Real.log (q - 1)) (𝓝[>] 2) (𝓝 0) :=
    tendsto_log_sub_one_nhdsGT_two.mono_right nhdsWithin_le_nhds
  set α₀ : ℝ := (τ - 5) / (τ - 4)
  have hα₀_pos : 0 < α₀ := div_pos (by linarith) (by linarith)
  have hα₀_lt1 : α₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have ⟨hτ4, hτ5⟩ : τ - 4 ≠ 0 ∧ τ - 5 ≠ 0 := ⟨by linarith, by linarith⟩
  let g : ℝ → ℝ := fun α ↦ α ^ (-τ + 4) / (τ - 4) - α ^ (-τ + 5) / (τ - 5)
  have hg_zero : g α₀ = 0 := by
    dsimp [g]; have hpow : α₀ ^ (-τ + 5) = α₀ ^ (-τ + 4) * α₀ := by
      rw [show (-τ + 5 : ℝ) = (-τ + 4) + 1 by ring, Real.rpow_add_one hα₀_pos.ne']
    have hmul : α₀ / (τ - 5) = 1 / (τ - 4) := by dsimp [α₀]; field_simp
    rw [hpow, show α₀ ^ (-τ + 4) * α₀ / (τ - 5) = α₀ ^ (-τ + 4) * (α₀ / (τ - 5)) by ring, hmul]
    ring
  have hg_anti : StrictAntiOn g (Ioo 0 1) := by
    have hd : ∀ α ∈ Ioo (0 : ℝ) 1, HasDerivAt g ((-τ + 4) * α ^ (-τ + 4 - 1) / (τ - 4) -
        (-τ + 5) * α ^ (-τ + 5 - 1) / (τ - 5)) α := fun α hα ↦
      ((Real.hasDerivAt_rpow_const (p := -τ + 4) (Or.inl hα.1.ne')).div_const (τ - 4)).sub
        ((Real.hasDerivAt_rpow_const (p := -τ + 5) (Or.inl hα.1.ne')).div_const (τ - 5))
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
      (fun α hα ↦ (hd α hα).continuousAt.continuousWithinAt) fun α hα ↦ ?_
    rw [interior_Ioo] at hα; rw [(hd α hα).deriv]
    have hpow : α ^ (-τ + 5 - 1) = α ^ (-τ + 4 - 1) * α := by
      rw [show (-τ + 5 - 1 : ℝ) = (-τ + 4 - 1) + 1 by ring, Real.rpow_add_one hα.1.ne']
    have h1 : (-τ + 4) / (τ - 4) = -1 := by field_simp; ring
    have h2 : (-τ + 5) / (τ - 5) = -1 := by field_simp; ring
    have halg : (-τ + 4) * α ^ (-τ + 4 - 1) / (τ - 4) -
        (-τ + 5) * α ^ (-τ + 5 - 1) / (τ - 5) = α ^ (-τ + 4 - 1) * (α - 1) := by
      calc (-τ + 4) * α ^ (-τ + 4 - 1) / (τ - 4) - (-τ + 5) * α ^ (-τ + 5 - 1) / (τ - 5)
          = ((-τ + 4) / (τ - 4)) * α ^ (-τ + 4 - 1) -
              ((-τ + 5) / (τ - 5)) * (α ^ (-τ + 4 - 1) * α) := by rw [hpow]; ring
        _ = α ^ (-τ + 4 - 1) * (α - 1) := by rw [h1, h2]; ring
    rw [halg]; exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hα.1 _) (sub_neg.mpr hα.2)
  rw [Metric.tendsto_nhds]; intro ε hε
  set δ : ℝ := min (ε / 2) (min (α₀ / 2) ((1 - α₀) / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos hα₀_pos) (half_pos (by linarith)))
  set α_lo : ℝ := α₀ - δ; set α_hi : ℝ := α₀ + δ
  have hα_lo_pos : 0 < α_lo := by
    have : δ ≤ α₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _); dsimp [α_lo]; linarith
  have hα_hi_lt1 : α_hi < 1 := by
    have : δ ≤ (1 - α₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    dsimp [α_hi]; linarith
  have hg_lo_pos : 0 < g α_lo := by
    rw [← hg_zero]
    exact hg_anti ⟨hα_lo_pos, by linarith⟩ ⟨hα₀_pos, hα₀_lt1⟩ (by dsimp [α_lo]; linarith)
  have hg_hi_neg : g α_hi < 0 := by
    rw [← hg_zero]
    exact hg_anti ⟨hα₀_pos, hα₀_lt1⟩ ⟨by linarith, hα_hi_lt1⟩ (by dsimp [α_hi]; linarith)
  let K0 : ℝ := 1 / (8 * (τ - 4) * (τ - 5))
  have hlim_side : ∀ α : ℝ, 0 < α → α < 1 →
      Tendsto (fun q : ℝ ↦ tildeT1 τ q (α * Real.log (q - 1)) / Real.log (q - 1) ^ (-τ + 5))
        (𝓝[>] 2) (𝓝 (K0 + (1 / 8) * g α)) := by
    intro α hα0 hα1
    have h_eq : ∀ᶠ q in 𝓝[>] (2 : ℝ),
        tildeT1 τ q (α * Real.log (q - 1)) / Real.log (q - 1) ^ (-τ + 5) = K0 + (1 / 8) * g α := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hb : 0 < Real.log (q - 1) := Real.log_pos (by linarith [mem_Ioi.mp hq])
      have hpow_ne : Real.log (q - 1) ^ (-τ + 5) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
      rw [tildeT1_tau_gt_five hτ hα0 hα1 hb]; dsimp [K0, g]; field_simp; ring
    exact tendsto_const_nhds.congr' (h_eq.mono fun _ h ↦ h.symm)
  have hb_ev : ∀ᶠ q in 𝓝[>] (2 : ℝ), 0 < Real.log (q - 1) := by
    filter_upwards [self_mem_nhdsWithin] with q hq; exact Real.log_pos (by linarith [mem_Ioi.mp hq])
  have hsand := eventually_paretoTcDoublePrime_sandwich (τ := τ) (by linarith : 4 ≤ τ)
    (W := fun q ↦ Real.log (q - 1) ^ (-τ + 5)) (t_lo := fun q ↦ α_lo * Real.log (q - 1))
    (t_hi := fun q ↦ α_hi * Real.log (q - 1)) (by linarith : K0 < K0 + (1 / 8) * g α_lo)
    (by linarith : K0 + (1 / 8) * g α_hi < K0) (hb_ev.mono fun _ hb ↦ Real.rpow_pos_of_pos hb _)
    (hb_ev.mono fun _ hb ↦ mul_pos hα_lo_pos hb)
    (hb_ev.mono fun _ hb ↦ mul_lt_mul_of_pos_right (by dsimp [α_lo, α_hi]; linarith) hb)
    (hb_ev.mono fun _ hb ↦ mul_lt_of_lt_one_left hb hα_hi_lt1)
    (by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (hb0.const_mul 24)).mul
          (hlim_side α_lo hα_lo_pos (by linarith))).congr fun _ ↦ (mul_div_assoc _ _ _).symm)
    (tendsto_T2_tau_gt_five hτ)
    (by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add (hb0.const_mul 24)).mul
          (hlim_side α_hi (by linarith) hα_hi_lt1)).congr fun _ ↦ (mul_div_assoc _ _ _).symm)
  filter_upwards [hb_ev, hsand] with q hb ⟨hlow, hhigh⟩
  have hratio_lo : α_lo < paretoTcDoublePrime τ q / Real.log (q - 1) := (lt_div_iff₀ hb).mpr hlow
  have hratio_hi : paretoTcDoublePrime τ q / Real.log (q - 1) < α_hi := (div_lt_iff₀ hb).mpr hhigh
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  rw [Real.dist_eq, abs_lt]; dsimp [α_lo, α_hi] at hratio_lo hratio_hi; constructor <;> linarith
end Papers.arxiv_2508_21409
