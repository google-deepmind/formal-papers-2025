module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Venugopal V. Veeravalli,
   "Sequential Change Detection for Learning in Piecewise Stationary Bandit Environments",
   arXiv:2501.10974 (v3), https://arxiv.org/abs/2501.10974v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10974.Concentration
public import Papers.arxiv_2501_10974.LikelihoodAlgebra

/-!
# Theorem 1: GLR and GSR Change Detectors with Unknown Post-Change Distribution

This module proves Theorem 1 of Yu-Han Huang and Venugopal V.
Veeravalli, *Sequential Change Detection for Learning in Piecewise Stationary Bandit
Environments* (`arXiv:2501.10974v3`), together with the resulting finite-horizon QCD
feasibility, high-probability latency upper bounds (`\eqref{eq:latency}`), and Property 1
logarithmic order-optimality under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_10974.glrUnknownPost_false_alarm_le`,
  `Papers.arxiv_2501_10974.gsrUnknownPost_false_alarm_le`: false-alarm probability bounds
  `ℙ_∞(τ ≤ T) ≤ δF` for the unknown post-change GLR and GSR tests.
- `Papers.arxiv_2501_10974.glrUnknownPost_delay_le`,
  `Papers.arxiv_2501_10974.gsrUnknownPost_delay_le`: late-detection probability bounds
  `ℙ_ν(τ ≥ ν + d) ≤ δD` for all `ν ∈ {1, ..., T - d}`.
- `Papers.arxiv_2501_10974.thm_unknown_post`: full statement of Theorem 1 combining false-alarm
  and latency guarantees for both GLR and GSR.
- `Papers.arxiv_2501_10974.qcdLatency_glrUnknownPost_le`,
  `Papers.arxiv_2501_10974.qcdLatency_gsrUnknownPost_le`: explicit `qcdLatency` upper bounds
  (`\eqref{eq:latency}`, `\eqref{eq:latency-unknown-post}`) for both detectors.
- `Papers.arxiv_2501_10974.glrUnknownPost_hasLogarithmicLatency`,
  `Papers.arxiv_2501_10974.gsrUnknownPost_hasLogarithmicLatency`: verification of Property 1 for
  both detectors.

## Source correspondence

From `arxiv.tex` (`arXiv:2501.10974v3`):

- Section 3: Theorem 1 (`\label{thm:unknown-post}`,
  `\eqref{eq:latency-unknown-post}`, `thm_unknown_post`, `qcdLatency_glrUnknownPost_le`,
  `qcdLatency_gsrUnknownPost_le`) and Property 1 (`\label{proper:good_CD}`,
  `glrUnknownPost_hasLogarithmicLatency`, `gsrUnknownPost_hasLogarithmicLatency`).
- Appendix A: `\eqref{eq:FA_GLR_post_unknown}`
  (`glrUnknownPost_false_alarm_le`),
  `\eqref{eq:proof_Latency_GLR_post_unknown_1}`–`\eqref{eq:proof_Latency_GLR_post_unknown_2}`
  (`glrUnknownPost_delay_le`), `\eqref{eq:proof_FA_GSR_post_unknown}`
  (`gsrUnknownPost_false_alarm_le`), `\eqref{eq:proof_Latency_GSR_post_unknown}`
  (`gsrUnknownPost_delay_le`).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_10974

/-! ### False alarm bounds for unknown post-change GLR and GSR tests -/

section FalseAlarmUnknownPost

/-- Under the pre-change sub-Gaussian model `IsPreChangeSeq P0 X μ₀ σ` with `δF ∈ (0, 1)`, the
false-alarm probability of `glrUnknownPostStoppingTime` up to horizon `T` is at most `δF`. -/
theorem glrUnknownPost_false_alarm_le {Ω : Type*} [MeasurableSpace Ω] {P0 : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ₀ σ δF : ℝ} (hseq : IsPreChangeSeq P0 X μ₀ σ)
    (hδF0 : 0 < δF) (hδF1 : δF < 1) (T : ℕ) :
    P0.real {ω | glrUnknownPostStoppingTime X μ₀ σ δF ω ≤ (T : WithTop ℕ)} ≤ δF := by
  rcases isPreChangeSeq_iff.mp hseq with ⟨hP, hσ, -⟩
  let E : ℕ → Set Ω := fun k ↦
    {ω | ∃ r : ℕ, 1 ≤ r ∧
      (r : ℝ) * gaussianKL σ (empMean X (k + 1) ((k + 1) + r - 1) ω) μ₀ -
        3 * Real.log (1 + Real.log (r : ℝ)) ≥
        (5 / 4 : ℝ) * Real.log (1 / (δF / (3 * ((k + 1 : ℝ)) ^ (3 / 2 : ℝ)))) + (11 / 2 : ℝ)}
  have hsub : {ω | glrUnknownPostStoppingTime X μ₀ σ δF ω ≤ (T : WithTop ℕ)} ⊆
      ⋃ k : ℕ, E k := by
    intro ω hω
    rw [Set.mem_ofPred_eq, glrUnknownPostStoppingTime_def, thresholdStoppingTime_le_nat_iff] at hω
    rcases hω with ⟨n, hn, hGn⟩
    rw [Finset.mem_Icc] at hn
    rw [glrUnknownPostStat_eq X μ₀ hσ hn.1 ω] at hGn
    rcases (Finset.le_sup'_iff _).mp hGn with ⟨k, hk, hkl⟩
    rw [Finset.mem_Icc] at hk
    refine Set.mem_iUnion.mpr ⟨k - 1, n - k + 1, by omega, ?_⟩
    have hk_eq : k - 1 + 1 = k := by omega
    have hn_eq : k + (n - k + 1) - 1 = n := by omega
    have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub hk.1, Nat.cast_one]
      ring
    rw [hk_eq, hn_eq, hk_cast]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkn_ge_k : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk.2
    have hkn_ge_r : ((n - k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    have hlog1 : Real.log (1 + Real.log ((n - k + 1 : ℕ) : ℝ)) ≤
        Real.log (1 + Real.log (n : ℝ)) := by
      have hr1 : (1 : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
      refine Real.log_le_log (by linarith [Real.log_nonneg hr1]) ?_
      linarith [Real.log_le_log hr_pos hkn_ge_r]
    have hpow : (k : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hk_pos.le hkn_ge_k (by norm_num)
    have hlog2 : Real.log (1 / (δF / (3 * (k : ℝ) ^ (3 / 2 : ℝ)))) ≤
        Real.log (3 * (n : ℝ) ^ (3 / 2 : ℝ) / δF) := by
      rw [one_div_div]
      refine Real.log_le_log (by positivity) ?_
      gcongr
    rw [betaGLRUnknownPost_def] at hkl
    linarith
  have hterm : ∀ k : ℕ, P0 (E k) ≤ ENNReal.ofReal (δF / (3 * ((k + 1 : ℝ)) ^ (3 / 2 : ℝ))) := by
    intro k
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℝ)) := by positivity
    have hpow_ge1 : (1 : ℝ) ≤ ((k + 1 : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    set δk : ℝ := δF / (3 * ((k + 1 : ℝ)) ^ (3 / 2 : ℝ))
    have hδk0 : 0 < δk := by positivity
    have hδk1 : δk < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    have hbound := mix_martin_bound_shift hseq (k := k + 1) (by omega) hδk0 hδk1
    rw [measureReal_def] at hbound
    rw [← ENNReal.ofReal_toReal (measure_ne_top P0 (E k))]
    exact ENNReal.ofReal_le_ofReal hbound
  have hsum : Summable (fun k : ℕ ↦ δF / (3 * ((k + 1 : ℝ)) ^ (3 / 2 : ℝ))) := by
    have h1 := summable_nat_add_one_rpow_neg_three_halves.mul_left (δF / 3)
    convert h1 using 1
    ext k
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℝ)) := by positivity
    rw [Real.rpow_neg hk1_pos.le]
    ring
  have hunion_le : P0 (⋃ k : ℕ, E k) ≤
      ∑' k : ℕ, ENNReal.ofReal (δF / (3 * ((k + 1 : ℝ)) ^ (3 / 2 : ℝ))) :=
    (measure_iUnion_le E).trans (tsum_le_tsum hterm)
  have htsum_eq : (∑' k : ℕ, ENNReal.ofReal (δF / (3 * ((k + 1 : ℝ)) ^ (3 / 2 : ℝ)))) =
      ENNReal.ofReal (∑' k : ℕ, δF / (3 * ((k + 1 : ℝ)) ^ (3 / 2 : ℝ))) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum).symm
  have hreal_sum : (∑' k : ℕ, δF / (3 * ((k + 1 : ℝ)) ^ (3 / 2 : ℝ))) ≤ δF := by
    have hrewrite : (fun k : ℕ ↦ δF / (3 * ((k + 1 : ℝ)) ^ (3 / 2 : ℝ))) =
        fun k : ℕ ↦ (δF / 3) * ((k + 1 : ℝ)) ^ (-(3 / 2 : ℝ)) := by
      ext k
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℝ)) := by positivity
      rw [Real.rpow_neg hk1_pos.le]
      ring
    rw [hrewrite, tsum_mul_left]
    nlinarith [tsum_nat_add_one_rpow_neg_three_halves_le_three]
  have hP_le : P0 {ω | glrUnknownPostStoppingTime X μ₀ σ δF ω ≤ (T : WithTop ℕ)} ≤
      ENNReal.ofReal δF :=
    (measure_mono hsub).trans (hunion_le.trans (htsum_eq ▸ ENNReal.ofReal_le_ofReal hreal_sum))
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le).trans_eq (ENNReal.toReal_ofReal hδF0.le)

/-- Under the pre-change sub-Gaussian model `IsPreChangeSeq P0 X μ₀ σ` with `δF ∈ (0, 1)`, the
false-alarm probability of `gsrUnknownPostStoppingTime` up to horizon `T` is at most `δF`. -/
theorem gsrUnknownPost_false_alarm_le {Ω : Type*} [MeasurableSpace Ω] {P0 : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ₀ σ δF : ℝ} (hseq : IsPreChangeSeq P0 X μ₀ σ)
    (hδF0 : 0 < δF) (hδF1 : δF < 1) (T : ℕ) :
    P0.real {ω | gsrUnknownPostStoppingTime X μ₀ σ δF ω ≤ (T : WithTop ℕ)} ≤ δF := by
  rcases isPreChangeSeq_iff.mp hseq with ⟨hP, hσ, -⟩
  have hsub : {ω | gsrUnknownPostStoppingTime X μ₀ σ δF ω ≤ (T : WithTop ℕ)} ⊆
      {ω | glrUnknownPostStoppingTime X μ₀ σ δF ω ≤ (T : WithTop ℕ)} :=
    fun ω hω ↦ (glrUnknownPostStoppingTime_le_gsr X μ₀ hσ δF ω).trans hω
  exact (measureReal_mono hsub (measure_ne_top P0 _)).trans
    (glrUnknownPost_false_alarm_le hseq hδF0 hδF1 T)

end FalseAlarmUnknownPost

/-! ### Detection delay bounds for unknown post-change GLR and GSR tests -/

section DelayUnknownPost

/-- Positivity `1 ≤ delayBoundUnknownPost σ Δ β T δF δD` when `0 < σ`, `0 < Δ`, `0 < β T δF`,
and `δD ∈ (0, 1)`. -/
private lemma one_le_delayBoundUnknownPost {σ Δ δF δD : ℝ} {β : ℕ → ℝ → ℝ} {T : ℕ}
    (hσ : 0 < σ) (hΔ : 0 < Δ) (hβ : 0 < β T δF) (hδD0 : 0 < δD) (hδD1 : δD < 1) :
    1 ≤ delayBoundUnknownPost σ Δ β T δF δD := by
  have hlogD : 0 < Real.log (2 / δD) := Real.log_pos ((one_lt_div hδD0).mpr (by linarith))
  have hpos : (0 : ℝ) < (2 * σ ^ 2 / Δ ^ 2) *
      (Real.sqrt (β T δF) + Real.sqrt (Real.log (2 / δD))) ^ 2 := by positivity
  rw [delayBoundUnknownPost_def]
  exact Nat.succ_le_of_lt (Nat.cast_pos.mp (hpos.trans_le (Nat.le_ceil _)))

/-- Shared late-detection probability bound for any stopping time `τ` whose non-stopping by
`ν + d` implies that the post-change block Gaussian KL score at `n = ν + d - 1` is at most
`β (ν + d - 1) δF`. -/
private lemma unknownPost_delay_of_kl_le {Ω : Type*} [MeasurableSpace Ω] {Pν : Measure Ω}
    {X : ℕ → Ω → ℝ} {ν T : ℕ} {μ₀ μ₁ σ δF δD : ℝ} {β : ℕ → ℝ → ℝ}
    (hseq : IsChangePointSeq Pν X ν μ₀ μ₁ σ) (hne : μ₀ ≠ μ₁)
    (hδD0 : 0 < δD) (hδD1 : δD < 1)
    (hβ_pos : 0 < β T δF)
    (hβ_mono : ∀ m n, 1 ≤ m → m ≤ n → β m δF ≤ β n δF)
    {τ : Ω → WithTop ℕ}
    (hν : ν ∈ Finset.Icc 1 (T - delayBoundUnknownPost σ (changeGap μ₀ μ₁) β T δF δD))
    (hkl_imp : ∀ ω,
      ((ν + delayBoundUnknownPost σ (changeGap μ₀ μ₁) β T δF δD : ℕ) : WithTop ℕ) ≤ τ ω →
      (delayBoundUnknownPost σ (changeGap μ₀ μ₁) β T δF δD : ℝ) *
        gaussianKL σ
          (empMean X ν (ν + delayBoundUnknownPost σ (changeGap μ₀ μ₁) β T δF δD - 1) ω) μ₀ ≤
        β (ν + delayBoundUnknownPost σ (changeGap μ₀ μ₁) β T δF δD - 1) δF) :
    Pν.real {ω |
      ((ν + delayBoundUnknownPost σ (changeGap μ₀ μ₁) β T δF δD : ℕ) : WithTop ℕ) ≤
        τ ω} ≤ δD := by
  rcases isChangePointSeq_iff.mp hseq with ⟨hP, hσ, hν1, _, hindep, _, hsubG1⟩
  set Δ : ℝ := changeGap μ₀ μ₁ with hΔ_def
  have hΔ : 0 < Δ := changeGap_pos hne
  set d : ℕ := delayBoundUnknownPost σ Δ β T δF δD with hd_def
  have hlogD_pos : 0 < Real.log (2 / δD) := by
    refine Real.log_pos ?_
    rw [one_lt_div hδD0]
    linarith
  have hd_real_ge : (2 * σ ^ 2 / Δ ^ 2) *
      (Real.sqrt (β T δF) + Real.sqrt (Real.log (2 / δD))) ^ 2 ≤ (d : ℝ) := by
    rw [hd_def, delayBoundUnknownPost_def]
    exact Nat.le_ceil _
  have hd_pos_real : 0 < (d : ℝ) := by
    have hnum_pos : 0 < (2 * σ ^ 2 / Δ ^ 2) *
        (Real.sqrt (β T δF) + Real.sqrt (Real.log (2 / δD))) ^ 2 := by positivity
    linarith
  have hd1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.cast_pos.mp hd_pos_real)
  rw [Finset.mem_Icc] at hν
  have hn_ge1 : 1 ≤ ν + d - 1 := by omega
  have hn_le_T : ν + d - 1 ≤ T := by omega
  set ε : ℝ := Real.sqrt (2 * σ ^ 2 / (d : ℝ) * Real.log (2 / δD))
  have hε_nn : 0 ≤ ε := Real.sqrt_nonneg _
  have hsqrt_ineq : Real.sqrt (2 * σ ^ 2 / (d : ℝ) * β T δF) + ε ≤ Δ := by
    have hmul : (Real.sqrt (β T δF) + Real.sqrt (Real.log (2 / δD))) ^ 2 ≤
        (d : ℝ) * Δ ^ 2 / (2 * σ ^ 2) := by
      have h1 : (Real.sqrt (β T δF) + Real.sqrt (Real.log (2 / δD))) ^ 2 * (2 * σ ^ 2) ≤
          (d : ℝ) * Δ ^ 2 := by
        have h2 : (2 * σ ^ 2) *
            (Real.sqrt (β T δF) + Real.sqrt (Real.log (2 / δD))) ^ 2 / Δ ^ 2 ≤ (d : ℝ) := by
          simpa only [div_mul_eq_mul_div] using hd_real_ge
        rw [div_le_iff₀ (sq_pos_of_pos hΔ)] at h2
        linarith
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hsum_le : Real.sqrt (β T δF) + Real.sqrt (Real.log (2 / δD)) ≤
        Δ * Real.sqrt ((d : ℝ) / (2 * σ ^ 2)) := by
      have hsq_rhs : (Δ * Real.sqrt ((d : ℝ) / (2 * σ ^ 2))) ^ 2 =
          (d : ℝ) * Δ ^ 2 / (2 * σ ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      calc Real.sqrt (β T δF) + Real.sqrt (Real.log (2 / δD))
          = Real.sqrt ((Real.sqrt (β T δF) + Real.sqrt (Real.log (2 / δD))) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((d : ℝ) * Δ ^ 2 / (2 * σ ^ 2)) := Real.sqrt_le_sqrt hmul
        _ = Δ * Real.sqrt ((d : ℝ) / (2 * σ ^ 2)) := by
            rw [← hsq_rhs, Real.sqrt_sq (by positivity)]
    have hfac : Real.sqrt (2 * σ ^ 2 / (d : ℝ)) * Real.sqrt ((d : ℝ) / (2 * σ ^ 2)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have h1 : (2 * σ ^ 2 / (d : ℝ)) * ((d : ℝ) / (2 * σ ^ 2)) = 1 := by
        field_simp [hσ.ne', hd_pos_real.ne']
      rw [h1, Real.sqrt_one]
    calc Real.sqrt (2 * σ ^ 2 / (d : ℝ) * β T δF) + ε
        = Real.sqrt (2 * σ ^ 2 / (d : ℝ)) *
            (Real.sqrt (β T δF) + Real.sqrt (Real.log (2 / δD))) := by
          dsimp only [ε]
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
          ring
      _ ≤ Real.sqrt (2 * σ ^ 2 / (d : ℝ)) * (Δ * Real.sqrt ((d : ℝ) / (2 * σ ^ 2))) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _)
      _ = Δ * (Real.sqrt (2 * σ ^ 2 / (d : ℝ)) * Real.sqrt ((d : ℝ) / (2 * σ ^ 2))) := by ring
      _ = Δ := by rw [hfac, mul_one]
  have hsub : {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ τ ω} ⊆
      {ω | ε ≤ |empMean X ν (ν + d - 1) ω - μ₁|} := by
    intro ω hω
    have h1 : (d : ℝ) * gaussianKL σ (empMean X ν (ν + d - 1) ω) μ₀ ≤ β T δF :=
      (hkl_imp ω hω).trans (hβ_mono _ _ hn_ge1 hn_le_T)
    have h2 : |empMean X ν (ν + d - 1) ω - μ₀| ≤
        Real.sqrt (2 * σ ^ 2 / (d : ℝ) * β T δF) :=
      abs_sub_le_of_mul_gaussianKL_le hσ hd_pos_real h1
    have htri : Δ ≤ |empMean X ν (ν + d - 1) ω - μ₀| + |empMean X ν (ν + d - 1) ω - μ₁| := by
      have hsub_eq : μ₀ - μ₁ =
          (μ₀ - empMean X ν (ν + d - 1) ω) + (empMean X ν (ν + d - 1) ω - μ₁) := by ring
      calc Δ = |μ₀ - μ₁| := by rw [hΔ_def, changeGap_def]
        _ ≤ |μ₀ - empMean X ν (ν + d - 1) ω| + |empMean X ν (ν + d - 1) ω - μ₁| := by
            rw [hsub_eq]; exact abs_add_le _ _
        _ = |empMean X ν (ν + d - 1) ω - μ₀| + |empMean X ν (ν + d - 1) ω - μ₁| := by
            rw [abs_sub_comm]
    rw [Set.mem_ofPred_eq]
    linarith
  have hhoeff := subgaussian_empMean_abs_ge_le hindep hν.1 hd1 hσ
    (fun i hi ↦ hsubG1 i (Finset.mem_Icc.mp hi).1) hε_nn
  have hexp_eq : 2 * Real.exp (-(d : ℝ) * ε ^ 2 / (2 * σ ^ 2)) = δD := by
    have hε_sq : ε ^ 2 = 2 * σ ^ 2 / (d : ℝ) * Real.log (2 / δD) :=
      Real.sq_sqrt (by positivity)
    rw [hε_sq]
    have harg : -(d : ℝ) * (2 * σ ^ 2 / (d : ℝ) * Real.log (2 / δD)) / (2 * σ ^ 2) =
        -Real.log (2 / δD) := by
      field_simp [hd_pos_real.ne', hσ.ne']
    rw [harg, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδD0), inv_div]
    ring
  exact (measureReal_mono hsub (measure_ne_top Pν _)).trans (hhoeff.trans_eq hexp_eq)

/-- Under the change-point model `IsChangePointSeq Pν X ν μ₀ μ₁ σ` with `μ₀ ≠ μ₁`, `T ≥ 1`, and
`δF, δD ∈ (0, 1)`, the late-detection probability of `glrUnknownPostStoppingTime` beyond
`ν + delayBoundUnknownPost σ (changeGap μ₀ μ₁) betaGLRUnknownPost T δF δD` is at most `δD` for
every `ν ∈ {1, ..., T - d}`. -/
theorem glrUnknownPost_delay_le {Ω : Type*} [MeasurableSpace Ω] {Pν : Measure Ω}
    {X : ℕ → Ω → ℝ} {ν T : ℕ} {μ₀ μ₁ σ δF δD : ℝ}
    (hseq : IsChangePointSeq Pν X ν μ₀ μ₁ σ) (hne : μ₀ ≠ μ₁)
    (hδF0 : 0 < δF) (hδF1 : δF < 1) (hδD0 : 0 < δD) (hδD1 : δD < 1)
    (hT : 1 ≤ T)
    (hν : ν ∈ Finset.Icc 1
      (T - delayBoundUnknownPost σ (changeGap μ₀ μ₁) betaGLRUnknownPost T δF δD)) :
    Pν.real {ω |
      ((ν + delayBoundUnknownPost σ (changeGap μ₀ μ₁) betaGLRUnknownPost T δF δD : ℕ) :
        WithTop ℕ) ≤ glrUnknownPostStoppingTime X μ₀ σ δF ω} ≤ δD := by
  refine unknownPost_delay_of_kl_le hseq hne hδD0 hδD1
    (betaGLRUnknownPost_pos hT hδF0 hδF1)
    (fun _ _ hm hmn ↦ betaGLRUnknownPost_mono hm hmn hδF0) hν fun ω hω ↦ ?_
  set d := delayBoundUnknownPost σ (changeGap μ₀ μ₁) betaGLRUnknownPost T δF δD
  have hσ : 0 < σ := (isChangePointSeq_iff.mp hseq).2.1
  have hν_mem := Finset.mem_Icc.mp hν
  have hd_pos : 1 ≤ d :=
    one_le_delayBoundUnknownPost hσ (changeGap_pos hne)
      (betaGLRUnknownPost_pos hT hδF0 hδF1) hδD0 hδD1
  rw [glrUnknownPostStoppingTime_def, nat_le_thresholdStoppingTime_iff] at hω
  have hn_mem : ν + d - 1 ∈ Finset.Icc 1 (ν + d - 1) :=
    Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hlt := hω (ν + d - 1) hn_mem
  rw [glrUnknownPostStat_eq X μ₀ hσ (by omega) ω] at hlt
  have hk_mem : ν ∈ Finset.Icc 1 (ν + d - 1) := Finset.mem_Icc.mpr ⟨hν_mem.1, by omega⟩
  have hle_sup := Finset.le_sup'
    (fun k ↦ (((ν + d - 1) - k + 1 : ℕ) : ℝ) * gaussianKL σ (empMean X k (ν + d - 1) ω) μ₀)
    hk_mem
  have hcard : ((ν + d - 1 - ν + 1 : ℕ) : ℝ) = (d : ℝ) := by congr 1; omega
  rw [hcard] at hle_sup
  linarith

/-- Under the change-point model `IsChangePointSeq Pν X ν μ₀ μ₁ σ` with `μ₀ ≠ μ₁`, `T ≥ 1`, and
`δF, δD ∈ (0, 1)`, the late-detection probability of `gsrUnknownPostStoppingTime` beyond
`ν + delayBoundUnknownPost σ (changeGap μ₀ μ₁) betaGSRUnknownPost T δF δD` is at most `δD` for
every `ν ∈ {1, ..., T - d}`. -/
theorem gsrUnknownPost_delay_le {Ω : Type*} [MeasurableSpace Ω] {Pν : Measure Ω}
    {X : ℕ → Ω → ℝ} {ν T : ℕ} {μ₀ μ₁ σ δF δD : ℝ}
    (hseq : IsChangePointSeq Pν X ν μ₀ μ₁ σ) (hne : μ₀ ≠ μ₁)
    (hδF0 : 0 < δF) (hδF1 : δF < 1) (hδD0 : 0 < δD) (hδD1 : δD < 1)
    (hT : 1 ≤ T)
    (hν : ν ∈ Finset.Icc 1
      (T - delayBoundUnknownPost σ (changeGap μ₀ μ₁) betaGSRUnknownPost T δF δD)) :
    Pν.real {ω |
      ((ν + delayBoundUnknownPost σ (changeGap μ₀ μ₁) betaGSRUnknownPost T δF δD : ℕ) :
        WithTop ℕ) ≤ gsrUnknownPostStoppingTime X μ₀ σ δF ω} ≤ δD := by
  refine unknownPost_delay_of_kl_le hseq hne hδD0 hδD1
    (betaGSRUnknownPost_pos hT hδF0 hδF1)
    (fun _ _ hm hmn ↦ betaGSRUnknownPost_mono hm hmn hδF0) hν fun ω hω ↦ ?_
  set d := delayBoundUnknownPost σ (changeGap μ₀ μ₁) betaGSRUnknownPost T δF δD
  have hσ : 0 < σ := (isChangePointSeq_iff.mp hseq).2.1
  have hν_mem := Finset.mem_Icc.mp hν
  have hd_pos : 1 ≤ d :=
    one_le_delayBoundUnknownPost hσ (changeGap_pos hne)
      (betaGSRUnknownPost_pos hT hδF0 hδF1) hδD0 hδD1
  rw [gsrUnknownPostStoppingTime_def, nat_le_thresholdStoppingTime_iff] at hω
  have hn_mem : ν + d - 1 ∈ Finset.Icc 1 (ν + d - 1) :=
    Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hlt := hω (ν + d - 1) hn_mem
  have hW_pos :=
    (glrUnknownPostStat_le_log_gsrUnknownPostStat_and_le_add_log X μ₀ hσ
      (by omega : 1 ≤ ν + d - 1) ω).1
  rw [Real.log_lt_iff_lt_exp hW_pos, gsrUnknownPostStat_eq X μ₀ hσ (ν + d - 1) ω] at hlt
  have hk_mem : ν ∈ Finset.Icc 1 (ν + d - 1) := Finset.mem_Icc.mpr ⟨hν_mem.1, by omega⟩
  have hterm_le :
      Real.exp ((((ν + d - 1) - ν + 1 : ℕ) : ℝ) *
        gaussianKL σ (empMean X ν (ν + d - 1) ω) μ₀) ≤
      ∑ k ∈ Finset.Icc 1 (ν + d - 1),
        Real.exp ((((ν + d - 1) - k + 1 : ℕ) : ℝ) *
          gaussianKL σ (empMean X k (ν + d - 1) ω) μ₀) :=
    Finset.single_le_sum
      (f := fun k ↦ Real.exp ((((ν + d - 1) - k + 1 : ℕ) : ℝ) *
        gaussianKL σ (empMean X k (ν + d - 1) ω) μ₀))
      (fun _ _ ↦ Real.exp_nonneg _) hk_mem
  have hexp_lt : Real.exp ((((ν + d - 1) - ν + 1 : ℕ) : ℝ) *
      gaussianKL σ (empMean X ν (ν + d - 1) ω) μ₀) <
      Real.exp (betaGSRUnknownPost (ν + d - 1) δF) := hterm_le.trans_lt hlt
  rw [Real.exp_lt_exp] at hexp_lt
  have hcard : ((ν + d - 1 - ν + 1 : ℕ) : ℝ) = (d : ℝ) := by congr 1; omega
  rw [hcard] at hexp_lt
  linarith

end DelayUnknownPost

/-! ### Finite-horizon QCD feasibility, latency bounds, and logarithmic order -/

section Theorem1Main

/-- Finite-horizon QCD feasibility of both the unknown post-change GLR detector
`glrUnknownPostStoppingTime` and GSR detector `gsrUnknownPostStoppingTime` for any horizon
`T ≥ 1`, error tolerances `δF, δD ∈ (0, 1)`, and distinct means `μ₀ ≠ μ₁`. -/
theorem thm_unknown_post {Ω : Type*} [MeasurableSpace Ω] {P0 : Measure Ω}
    {Pν : ℕ → Measure Ω} {X : ℕ → Ω → ℝ} {μ₀ μ₁ σ δF δD : ℝ} {T : ℕ}
    (hpre : IsPreChangeSeq P0 X μ₀ σ)
    (hpost : ∀ ν ∈ Finset.Icc 1 T, IsChangePointSeq (Pν ν) X ν μ₀ μ₁ σ)
    (hne : μ₀ ≠ μ₁) (hδF0 : 0 < δF) (hδF1 : δF < 1) (hδD0 : 0 < δD) (hδD1 : δD < 1)
    (hT : 1 ≤ T) :
    IsFeasibleQCD P0 Pν 0 T δF δD
      (delayBoundUnknownPost σ (changeGap μ₀ μ₁) betaGLRUnknownPost T δF δD)
      (glrUnknownPostStoppingTime X μ₀ σ δF) ∧
    IsFeasibleQCD P0 Pν 0 T δF δD
      (delayBoundUnknownPost σ (changeGap μ₀ μ₁) betaGSRUnknownPost T δF δD)
      (gsrUnknownPostStoppingTime X μ₀ σ δF) := by
  refine ⟨isFeasibleQCD_iff.mpr ⟨glrUnknownPost_false_alarm_le hpre hδF0 hδF1 T, fun ν hν ↦ ?_⟩,
    isFeasibleQCD_iff.mpr ⟨gsrUnknownPost_false_alarm_le hpre hδF0 hδF1 T, fun ν hν ↦ ?_⟩⟩
  · rw [zero_add] at hν
    have hνT : ν ∈ Finset.Icc 1 T := by
      rw [Finset.mem_Icc] at hν ⊢
      omega
    exact glrUnknownPost_delay_le (hpost ν hνT) hne hδF0 hδF1 hδD0 hδD1 hT hν
  · rw [zero_add] at hν
    have hνT : ν ∈ Finset.Icc 1 T := by
      rw [Finset.mem_Icc] at hν ⊢
      omega
    exact gsrUnknownPost_delay_le (hpost ν hνT) hne hδF0 hδF1 hδD0 hδD1 hT hν

/-- High-probability latency upper bound for `glrUnknownPostStoppingTime`: for any horizon
`T ≥ 1`, `δF, δD ∈ (0, 1)`, and `μ₀ ≠ μ₁`, `qcdLatency` is at most
`delayBoundUnknownPost σ (changeGap μ₀ μ₁) betaGLRUnknownPost T δF δD`. -/
theorem qcdLatency_glrUnknownPost_le {Ω : Type*} [MeasurableSpace Ω]
    {Pν : ℕ → Measure Ω} {X : ℕ → Ω → ℝ} {μ₀ μ₁ σ δF δD : ℝ} {T : ℕ}
    (hpost : ∀ ν ∈ Finset.Icc 1 T, IsChangePointSeq (Pν ν) X ν μ₀ μ₁ σ)
    (hne : μ₀ ≠ μ₁) (hδF0 : 0 < δF) (hδF1 : δF < 1) (hδD0 : 0 < δD) (hδD1 : δD < 1)
    (hT : 1 ≤ T) :
    qcdLatency Pν 0 T δD (glrUnknownPostStoppingTime X μ₀ σ δF) ≤
      (delayBoundUnknownPost σ (changeGap μ₀ μ₁) betaGLRUnknownPost T δF δD : WithTop ℕ) := by
  have hσ : 0 < σ := (isChangePointSeq_iff.mp (hpost 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩))).2.1
  have hd1 : 1 ≤ delayBoundUnknownPost σ (changeGap μ₀ μ₁) betaGLRUnknownPost T δF δD :=
    one_le_delayBoundUnknownPost hσ (changeGap_pos hne)
      (betaGLRUnknownPost_pos hT hδF0 hδF1) hδD0 hδD1
  refine qcdLatency_le_of_feasible_any hT hd1 fun ν hν ↦ ?_
  rw [zero_add] at hν
  have hνT : ν ∈ Finset.Icc 1 T := by rw [Finset.mem_Icc] at hν ⊢; omega
  exact glrUnknownPost_delay_le (hpost ν hνT) hne hδF0 hδF1 hδD0 hδD1 hT hν

/-- High-probability latency upper bound for `gsrUnknownPostStoppingTime`: for any horizon
`T ≥ 1`, `δF, δD ∈ (0, 1)`, and `μ₀ ≠ μ₁`, `qcdLatency` is at most
`delayBoundUnknownPost σ (changeGap μ₀ μ₁) betaGSRUnknownPost T δF δD`. -/
theorem qcdLatency_gsrUnknownPost_le {Ω : Type*} [MeasurableSpace Ω]
    {Pν : ℕ → Measure Ω} {X : ℕ → Ω → ℝ} {μ₀ μ₁ σ δF δD : ℝ} {T : ℕ}
    (hpost : ∀ ν ∈ Finset.Icc 1 T, IsChangePointSeq (Pν ν) X ν μ₀ μ₁ σ)
    (hne : μ₀ ≠ μ₁) (hδF0 : 0 < δF) (hδF1 : δF < 1) (hδD0 : 0 < δD) (hδD1 : δD < 1)
    (hT : 1 ≤ T) :
    qcdLatency Pν 0 T δD (gsrUnknownPostStoppingTime X μ₀ σ δF) ≤
      (delayBoundUnknownPost σ (changeGap μ₀ μ₁) betaGSRUnknownPost T δF δD : WithTop ℕ) := by
  have hσ : 0 < σ := (isChangePointSeq_iff.mp (hpost 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩))).2.1
  have hd1 : 1 ≤ delayBoundUnknownPost σ (changeGap μ₀ μ₁) betaGSRUnknownPost T δF δD :=
    one_le_delayBoundUnknownPost hσ (changeGap_pos hne)
      (betaGSRUnknownPost_pos hT hδF0 hδF1) hδD0 hδD1
  refine qcdLatency_le_of_feasible_any hT hd1 fun ν hν ↦ ?_
  rw [zero_add] at hν
  have hνT : ν ∈ Finset.Icc 1 T := by rw [Finset.mem_Icc] at hν ⊢; omega
  exact gsrUnknownPost_delay_le (hpost ν hνT) hne hδF0 hδF1 hδD0 hδD1 hT hν

/-- Shared logarithmic upper bound for `delayBoundUnknownPost`. -/
private lemma delayBoundUnknownPost_le_log {σ Δ c : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hc : 1 ≤ c)
    {β : ℕ → ℝ → ℝ} (hβ_nn : ∀ T δF, 2 ≤ T → 0 < δF → δF ≤ 1 / 2 → 0 ≤ β T δF)
    (hβ_log : ∀ T δF, 2 ≤ T → 0 < δF → δF ≤ 1 / 2 →
      β T δF ≤ c * (Real.log T + Real.log (1 / δF)))
    {T : ℕ} (hT : 2 ≤ T) {δF δD : ℝ} (hδF0 : 0 < δF) (hδF1 : δF ≤ 1 / 2)
    (hδD0 : 0 < δD) (hδD1 : δD ≤ 1 / 2) :
    (delayBoundUnknownPost σ Δ β T δF δD : ℝ) ≤
      (4 * σ ^ 2 / Δ ^ 2 * (c + 2) + 2) *
        (Real.log T + Real.log (1 / δF) + Real.log (1 / δD)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT
  have hlogT_ge : 1 / 2 ≤ Real.log T := by
    have h1 := Real.one_sub_inv_le_log_of_pos hT_pos
    have hinv : (T : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hT2
    linarith
  have hlogF_ge : 1 / 2 ≤ Real.log (1 / δF) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr hδF0)
    rw [inv_div, div_one] at h1
    linarith
  have hlogD_ge : 1 / 2 ≤ Real.log (1 / δD) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr hδD0)
    rw [inv_div, div_one] at h1
    linarith
  have hsum_ge : 3 / 2 ≤ Real.log T + Real.log (1 / δF) + Real.log (1 / δD) := by linarith
  have hlog2D : Real.log (2 / δD) ≤ 2 * Real.log (1 / δD) := by
    have h2_le : Real.log 2 ≤ Real.log (1 / δD) :=
      Real.log_le_log (by norm_num) ((le_div_iff₀ hδD0).mpr (by linarith))
    have hmul : 2 / δD = 2 * (1 / δD) := by ring
    rw [hmul, Real.log_mul (by norm_num) (one_div_pos.mpr hδD0).ne']
    linarith
  have hsq_le : (Real.sqrt (β T δF) + Real.sqrt (Real.log (2 / δD))) ^ 2 ≤
      2 * (β T δF + Real.log (2 / δD)) := by
    have h1 := sq_nonneg (Real.sqrt (β T δF) - Real.sqrt (Real.log (2 / δD)))
    have h2 : (Real.sqrt (β T δF)) ^ 2 = β T δF :=
      Real.sq_sqrt (hβ_nn T δF hT hδF0 hδF1)
    have h3 : (Real.sqrt (Real.log (2 / δD))) ^ 2 = Real.log (2 / δD) :=
      Real.sq_sqrt (Real.log_nonneg ((one_le_div hδD0).mpr (by linarith)))
    nlinarith
  have hinner : (2 * σ ^ 2 / Δ ^ 2) *
      (Real.sqrt (β T δF) + Real.sqrt (Real.log (2 / δD))) ^ 2 ≤
      (4 * σ ^ 2 / Δ ^ 2 * (c + 2)) *
        (Real.log T + Real.log (1 / δF) + Real.log (1 / δD)) := by
    have hβ := hβ_log T δF hT hδF0 hδF1
    have hcomb : 2 * (β T δF + Real.log (2 / δD)) ≤
        2 * (c + 2) * (Real.log T + Real.log (1 / δF) + Real.log (1 / δD)) := by
      have hlogT_nn : 0 ≤ Real.log T := by linarith
      have hlogF_nn : 0 ≤ Real.log (1 / δF) := by linarith
      have hlogD_nn : 0 ≤ Real.log (1 / δD) := by linarith
      nlinarith
    calc (2 * σ ^ 2 / Δ ^ 2) * (Real.sqrt (β T δF) + Real.sqrt (Real.log (2 / δD))) ^ 2
        ≤ (2 * σ ^ 2 / Δ ^ 2) * (2 * (β T δF + Real.log (2 / δD))) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ ≤ (2 * σ ^ 2 / Δ ^ 2) *
            (2 * (c + 2) * (Real.log T + Real.log (1 / δF) + Real.log (1 / δD))) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = (4 * σ ^ 2 / Δ ^ 2 * (c + 2)) *
            (Real.log T + Real.log (1 / δF) + Real.log (1 / δD)) := by ring
  rw [delayBoundUnknownPost_def]
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (2 * σ ^ 2 / Δ ^ 2) *
      (Real.sqrt (β T δF) + Real.sqrt (Real.log (2 / δD))) ^ 2 by positivity)
  linarith

/-- Logarithmic latency growth `HasLogarithmicLatency` in `T`, `1 / δF`, and `1 / δD` for the
unknown post-change GLR latency bound `delayBoundUnknownPost σ Δ betaGLRUnknownPost`. -/
theorem glrUnknownPost_hasLogarithmicLatency {σ Δ : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) :
    HasLogarithmicLatency (delayBoundUnknownPost σ Δ betaGLRUnknownPost)
      (4 * σ ^ 2 / Δ ^ 2 * 18 + 2) := by
  refine hasLogarithmicLatency_iff.mpr ⟨by positivity, fun T δF δD hT hδF0 hδF1 hδD0 hδD1 ↦ ?_⟩
  exact (delayBoundUnknownPost_le_log hσ hΔ (by norm_num : (1 : ℝ) ≤ 16)
    (fun T' δF' hT' h0 h1 ↦ (betaGLRUnknownPost_pos (by omega) h0 (by linarith)).le)
    (fun T' δF' hT' h0 h1 ↦ betaGLRUnknownPost_le_log hT' h0 h1)
    hT hδF0 hδF1 hδD0 hδD1).trans_eq (by ring)

/-- Logarithmic latency growth `HasLogarithmicLatency` in `T`, `1 / δF`, and `1 / δD` for the
unknown post-change GSR latency bound `delayBoundUnknownPost σ Δ betaGSRUnknownPost`. -/
theorem gsrUnknownPost_hasLogarithmicLatency {σ Δ : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) :
    HasLogarithmicLatency (delayBoundUnknownPost σ Δ betaGSRUnknownPost)
      (4 * σ ^ 2 / Δ ^ 2 * 19 + 2) := by
  refine hasLogarithmicLatency_iff.mpr ⟨by positivity, fun T δF δD hT hδF0 hδF1 hδD0 hδD1 ↦ ?_⟩
  exact (delayBoundUnknownPost_le_log hσ hΔ (by norm_num : (1 : ℝ) ≤ 17)
    (fun T' δF' hT' h0 h1 ↦ (betaGSRUnknownPost_pos (by omega) h0 (by linarith)).le)
    (fun T' δF' hT' h0 h1 ↦ betaGSRUnknownPost_le_log hT' h0 h1)
    hT hδF0 hδF1 hδD0 hδD1).trans_eq (by ring)

end Theorem1Main

end Papers.arxiv_2501_10974
