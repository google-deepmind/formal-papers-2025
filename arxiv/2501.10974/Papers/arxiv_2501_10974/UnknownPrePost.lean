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

import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Unknown Pre- and Post-Change GLR and GSR Detection Guarantees and Non-Vacuity Witnesses

This module proves the false-alarm, detection-delay, high-probability latency, and logarithmic
latency guarantees for the Generalized Likelihood Ratio (GLR) and Generalized Shiryaev–Roberts
(GSR) change detectors when both pre- and post-change sub-Gaussian distributions are unknown in
Yu-Han Huang and Venugopal V. Veeravalli, *Sequential Change Detection for Learning in Piecewise
Stationary Bandit Environments* (`arXiv:2501.10974v3`) under standard Lean axioms, together with
a genuine-carrier equality-boundary counterexample on `ℕ → ℝ` and infinite- and finite-horizon
Rademacher/Bernoulli witnesses on `ℕ → Bool`.

## Main declarations

- `Papers.arxiv_2501_10974.glrUnknownPrePost_false_alarm_le`,
  `Papers.arxiv_2501_10974.gsrUnknownPrePost_false_alarm_le`: false-alarm bounds
  `ℙ_∞(τ̃ ≤ T) ≤ δF`.
- `Papers.arxiv_2501_10974.glrUnknownPrePost_delay_le`,
  `Papers.arxiv_2501_10974.gsrUnknownPrePost_delay_le`: late-detection bounds
  `ℙ_ν(τ̃ ≥ ν + d) ≤ δD`.
- `Papers.arxiv_2501_10974.thm_pre_post_unknown`,
  `Papers.arxiv_2501_10974.qcdLatency_glrUnknownPrePost_le`,
  `Papers.arxiv_2501_10974.qcdLatency_gsrUnknownPrePost_le`: QCD feasibility and `qcdLatency`
  upper bounds for both unknown pre- and post-change detectors.
- `Papers.arxiv_2501_10974.delayBoundUnknownPrePost_le_windowBound`,
  `Papers.arxiv_2501_10974.cor_m_d`,
  `Papers.arxiv_2501_10974.unknownPrePost_hasLogarithmicLatency`: `d ≤ m`, QCD feasibility, and
  `HasLogarithmicLatencyOfLe` when `δF ≤ δD`.
- `Papers.arxiv_2501_10974.exists_nontrivial_qcd_witness`,
  `Papers.arxiv_2501_10974.exists_nontrivial_qcd_horizon_witness`: Rademacher/Bernoulli witnesses
  on `ℕ → Bool` establishing joint satisfiability and simultaneous nonemptiness of all four
  admissible change-point intervals at `T ≥ 2`.
- `Papers.arxiv_2501_10974.errata_thm_pre_post_unknown_equality_boundary`: genuine-carrier
  counterexample on `ℕ → ℝ` where equality `Δ ^ 2 * m = 8 * σ ^ 2 * betaGLRUnknownPrePost T δF`
  holds, the delay denominator vanishes, the Appendix B separation bound fails for all `d' ≥ 1`,
  `d = 0` with `(Finset.Icc (m + 1) (T - d)).Nonempty`, and `IsFeasibleQCD` fails.

## Source correspondence

From `arxiv.tex` (`arXiv:2501.10974v3`): Section 4, Theorem 2 (`\label{thm:pre-post-unknown}`,
`\eqref{eq:m}`–`\eqref{eq:d}`), Corollary 1 (`\label{cor:m.d}`, `\eqref{eq:d_upp_glr}`), and
Appendix B (`\label{sec:thm2}`, `\eqref{eq:Prop_2_proof}`, `\eqref{eq:glr-ld-1}`,
`\eqref{eq:implication_delay}`, `\eqref{eq:gsr-fa-1}`, `\eqref{eq:gsr-ld-1}`).

## Formalization Notes

In `arxiv.tex` (`arXiv:2501.10974v3`), Theorem 2
(`\label{thm:pre-post-unknown}`, `\eqref{eq:m}`, line 281) writes
`m ≥ (8 σ ^ 2 / Δ ^ 2) β(T, δF)`, at whose equality boundary the denominator
`Δ ^ 2 m - 8 σ ^ 2 β(T, δF)` in `\eqref{eq:d}` (line 285) vanishes, the proof inequality
`\eqref{eq:Prop_2_proof}`–`\eqref{eq:glr-ld-1}` (lines 653–656) fails for every `d' ≥ 1`, and
`IsFeasibleQCD` fails on a nonempty change-point interval at `T = 2`, `m = 1`, `δF = δD = 1 / 2`
(`errata_thm_pre_post_unknown_equality_boundary`). Matching Appendix B (lines 623 and 696),
`glrUnknownPrePost_delay_le`, `gsrUnknownPrePost_delay_le`, and `thm_pre_post_unknown` use the
strict inequality `8 * σ ^ 2 * β T δF < Δ ^ 2 * m`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_10974

/-! ### False alarm bounds for unknown pre- and post-change GLR and GSR tests -/

section FalseAlarmUnknownPrePost

/-- False-alarm probability bound `ℙ_∞(τ̃_GLR ≤ T) ≤ δF` for the unknown pre- and post-change GLR
detector under an independent `σ ^ 2`-sub-Gaussian pre-change observation sequence. -/
theorem glrUnknownPrePost_false_alarm_le {Ω : Type*} [MeasurableSpace Ω] {P0 : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ₀ σ δF : ℝ} (hseq : IsPreChangeSeq P0 X μ₀ σ)
    (hδF0 : 0 < δF) (hδF1 : δF < 1) (T : ℕ) :
    P0.real {ω | glrUnknownPrePostStoppingTime X σ δF ω ≤ (T : WithTop ℕ)} ≤ δF := by
  rcases isPreChangeSeq_iff.mp hseq with ⟨hP, hσ, _, _, _⟩
  let E0 : Set Ω :=
    {ω | ∃ k : ℕ, 1 ≤ k ∧
      (k : ℝ) * gaussianKL σ (empMean X 1 k ω) μ₀ - 3 * Real.log (1 + Real.log k) ≥
        (5 / 4 : ℝ) * Real.log (1 / (δF / 4)) + (11 / 2 : ℝ)}
  let E1 : ℕ → Set Ω := fun m ↦
    {ω | ∃ r : ℕ, 1 ≤ r ∧
      (r : ℝ) * gaussianKL σ (empMean X (m + 1) ((m + 1) + r - 1) ω) μ₀ -
        3 * Real.log (1 + Real.log r) ≥
        (5 / 4 : ℝ) * Real.log (1 / (δF / (4 * ((m + 1 : ℝ)) ^ (3 / 2 : ℝ)))) + (11 / 2 : ℝ)}
  have hsub : {ω | glrUnknownPrePostStoppingTime X σ δF ω ≤ (T : WithTop ℕ)} ⊆
      E0 ∪ ⋃ m : ℕ, E1 m := by
    intro ω hω
    rw [Set.mem_ofPred_eq, glrUnknownPrePostStoppingTime_def, thresholdStoppingTime_le_nat_iff]
      at hω
    rcases hω with ⟨n, hn, hGn⟩
    rw [Finset.mem_Icc] at hn
    rw [glrUnknownPrePostStat_eq X hσ hn.1 ω] at hGn
    rcases (Finset.le_sup'_iff _).mp hGn with ⟨k, hk, hkl⟩
    rw [Finset.mem_Icc] at hk
    have hkn_lt : k < n := by
      by_contra! hge
      have hkeq : k = n := le_antisymm hk.2 hge
      subst hkeq
      simp only [Nat.sub_self, CharP.cast_eq_zero, gaussianKL_self, mul_zero, zero_mul,
        add_zero] at hkl
      exact not_lt_of_ge hkl (betaGLRUnknownPrePost_pos hk.1 hδF0 hδF1)
    have hsum_ge : betaGLRUnknownPrePost n δF ≤
        (k : ℝ) * gaussianKL σ (empMean X 1 k ω) μ₀ +
          ((n - k : ℕ) : ℝ) * gaussianKL σ (empMean X (k + 1) n ω) μ₀ :=
      hkl.trans (weighted_gaussianKL_le_of_split X hσ hk.1 hk.2 μ₀ ω)
    set half : ℝ :=
      3 * Real.log (1 + Real.log (n : ℝ)) +
        (5 / 4 : ℝ) * Real.log (4 * (n : ℝ) ^ (3 / 2 : ℝ) / δF) + (11 / 2 : ℝ)
    have hbeta_eq : betaGLRUnknownPrePost n δF = half + half := by
      rw [betaGLRUnknownPrePost_def]; dsimp only [half]; ring
    rw [hbeta_eq] at hsum_ge
    have hor : half ≤ (k : ℝ) * gaussianKL σ (empMean X 1 k ω) μ₀ ∨
        half ≤ ((n - k : ℕ) : ℝ) * gaussianKL σ (empMean X (k + 1) n ω) μ₀ := by
      by_contra! hboth; linarith
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn.1
    rcases hor with hleft | hright
    · refine Or.inl ⟨k, hk.1, ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkn_real : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk.2
      have hlog1 : Real.log (1 + Real.log (k : ℝ)) ≤ Real.log (1 + Real.log (n : ℝ)) := by
        refine Real.log_le_log (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hk.1)]) ?_
        linarith [Real.log_le_log hk_pos hkn_real]
      have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
      have hlog2 : Real.log (1 / (δF / 4)) ≤ Real.log (4 * (n : ℝ) ^ (3 / 2 : ℝ) / δF) := by
        rw [one_div_div]
        refine Real.log_le_log (by positivity) ?_
        gcongr; linarith
      dsimp only [half] at hleft; linarith
    · refine Or.inr (Set.mem_iUnion.mpr ⟨k, n - k, by omega, ?_⟩)
      rw [show k + 1 + (n - k) - 1 = n by omega]
      have hk1_pos : (0 : ℝ) < ((k : ℝ) + 1) := by positivity
      have hr_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_le_n : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkn_lt
      have hkn_ge_r : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      have hlog1 : Real.log (1 + Real.log ((n - k : ℕ) : ℝ)) ≤
          Real.log (1 + Real.log (n : ℝ)) := by
        refine Real.log_le_log
          (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ n - k))]) ?_
        linarith [Real.log_le_log hr_pos hkn_ge_r]
      have hpow : ((k : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hk1_pos.le hk1_le_n (by norm_num)
      have hlog2 : Real.log (1 / (δF / (4 * ((k : ℝ) + 1) ^ (3 / 2 : ℝ)))) ≤
          Real.log (4 * (n : ℝ) ^ (3 / 2 : ℝ) / δF) := by
        rw [one_div_div]; refine Real.log_le_log (by positivity) ?_; gcongr
      dsimp only [half] at hright; linarith
  have hE0_le : P0.real E0 ≤ δF / 4 :=
    mix_martin_bound (δ := δF / 4) hseq (by positivity) (by linarith)
  have hterm : ∀ m : ℕ, P0 (E1 m) ≤ ENNReal.ofReal (δF / (4 * ((m + 1 : ℝ)) ^ (3 / 2 : ℝ))) := by
    intro m
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℝ)) := by positivity
    have hpow_ge1 : (1 : ℝ) ≤ ((m + 1 : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    set δm : ℝ := δF / (4 * ((m + 1 : ℝ)) ^ (3 / 2 : ℝ))
    have hδm1 : δm < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    have hbound := mix_martin_bound_shift (δ := δm) hseq (k := m + 1) (by omega)
      (by positivity) hδm1
    rw [measureReal_def] at hbound
    rw [← ENNReal.ofReal_toReal (measure_ne_top P0 (E1 m))]
    exact ENNReal.ofReal_le_ofReal hbound
  have hsum : Summable (fun m : ℕ ↦ δF / (4 * ((m + 1 : ℝ)) ^ (3 / 2 : ℝ))) := by
    convert summable_nat_add_one_rpow_neg_three_halves.mul_left (δF / 4) using 1
    ext m
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (m + 1 : ℝ))]; ring
  have hE1_le : P0.real (⋃ m : ℕ, E1 m) ≤ 3 * δF / 4 := by
    have hunion_le : P0 (⋃ m : ℕ, E1 m) ≤
        ∑' m : ℕ, ENNReal.ofReal (δF / (4 * ((m + 1 : ℝ)) ^ (3 / 2 : ℝ))) :=
      (measure_iUnion_le E1).trans (tsum_le_tsum hterm)
    have htsum_eq : (∑' m : ℕ, ENNReal.ofReal (δF / (4 * ((m + 1 : ℝ)) ^ (3 / 2 : ℝ)))) =
        ENNReal.ofReal (∑' m : ℕ, δF / (4 * ((m + 1 : ℝ)) ^ (3 / 2 : ℝ))) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
    have hreal_sum : (∑' m : ℕ, δF / (4 * ((m + 1 : ℝ)) ^ (3 / 2 : ℝ))) ≤ 3 * δF / 4 := by
      have hrewrite : (fun m : ℕ ↦ δF / (4 * ((m + 1 : ℝ)) ^ (3 / 2 : ℝ))) =
          fun m : ℕ ↦ (δF / 4) * ((m + 1 : ℝ)) ^ (-(3 / 2 : ℝ)) := by
        ext m; rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (m + 1 : ℝ))]; ring
      rw [hrewrite, tsum_mul_left]
      nlinarith [tsum_nat_add_one_rpow_neg_three_halves_le_three]
    have hP_le : P0 (⋃ m : ℕ, E1 m) ≤ ENNReal.ofReal (3 * δF / 4) :=
      hunion_le.trans (htsum_eq ▸ ENNReal.ofReal_le_ofReal hreal_sum)
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  calc P0.real {ω | glrUnknownPrePostStoppingTime X σ δF ω ≤ (T : WithTop ℕ)}
      ≤ P0.real (E0 ∪ ⋃ m : ℕ, E1 m) := measureReal_mono hsub (measure_ne_top P0 _)
    _ ≤ P0.real E0 + P0.real (⋃ m : ℕ, E1 m) := measureReal_union_le _ _
    _ ≤ δF / 4 + 3 * δF / 4 := add_le_add hE0_le hE1_le
    _ = δF := by ring

/-- False-alarm probability bound `ℙ_∞(τ̃_GSR ≤ T) ≤ δF` for the unknown pre- and post-change GSR
detector under an independent `σ ^ 2`-sub-Gaussian pre-change observation sequence. -/
theorem gsrUnknownPrePost_false_alarm_le {Ω : Type*} [MeasurableSpace Ω] {P0 : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ₀ σ δF : ℝ} (hseq : IsPreChangeSeq P0 X μ₀ σ)
    (hδF0 : 0 < δF) (hδF1 : δF < 1) (T : ℕ) :
    P0.real {ω | gsrUnknownPrePostStoppingTime X σ δF ω ≤ (T : WithTop ℕ)} ≤ δF := by
  rcases isPreChangeSeq_iff.mp hseq with ⟨hP, hσ, _, _, _⟩
  have hsub : {ω | gsrUnknownPrePostStoppingTime X σ δF ω ≤ (T : WithTop ℕ)} ⊆
      {ω | glrUnknownPrePostStoppingTime X σ δF ω ≤ (T : WithTop ℕ)} :=
    fun ω hω ↦ (glrUnknownPrePostStoppingTime_le_gsr X hσ δF ω).trans hω
  exact (measureReal_mono hsub (measure_ne_top P0 _)).trans
    (glrUnknownPrePost_false_alarm_le hseq hδF0 hδF1 T)

end FalseAlarmUnknownPrePost

/-! ### Detection delay bounds for unknown pre- and post-change GLR and GSR tests -/

section DelayUnknownPrePost

/-- Shared late-detection probability bound for any stopping time `τ` whose non-stopping event at
`ν + d` implies a quadratic two-sample mean-difference bound below a monotone threshold `β`
satisfying `(5 / 2) * log (4 * n ^ (3 / 2) / δF) ≤ β n δF`. -/
private lemma unknownPrePost_delay_of_kl_le {Ω : Type*} [MeasurableSpace Ω] {Pν : Measure Ω}
    {X : ℕ → Ω → ℝ} {ν m T : ℕ} {μ₀ μ₁ σ δF δD : ℝ} {β : ℕ → ℝ → ℝ}
    (hseq : IsChangePointSeq Pν X ν μ₀ μ₁ σ) (hne : μ₀ ≠ μ₁)
    (hδF0 : 0 < δF) (hδF1 : δF < 1) (hδD0 : 0 < δD)
    (hβ_pos : 0 < β T δF)
    (hβ_mono : ∀ n₁ n₂ : ℕ, 1 ≤ n₁ → n₁ ≤ n₂ → β n₁ δF ≤ β n₂ δF)
    (hβ_lb : ∀ n : ℕ, 1 ≤ n →
      (5 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ (3 / 2 : ℝ) / δF) ≤ β n δF)
    (hm : 8 * σ ^ 2 * β T δF < (changeGap μ₀ μ₁) ^ 2 * (m : ℝ))
    {τ : Ω → WithTop ℕ}
    (hν : ν ∈ Finset.Icc (m + 1)
      (T - delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) β m T δF δD))
    (hkl_imp : ∀ ω,
      ((ν + delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) β m T δF δD : ℕ) : WithTop ℕ) ≤ τ ω →
      (((ν - 1 : ℕ) : ℝ) * (delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) β m T δF δD : ℝ) /
        (2 * σ ^ 2 *
          ((ν + delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) β m T δF δD - 1 : ℕ) : ℝ))) *
        (empMean X 1 (ν - 1) ω -
          empMean X ν (ν + delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) β m T δF δD - 1) ω) ^ 2 <
        β (ν + delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) β m T δF δD - 1) δF) :
    Pν.real {ω |
      ((ν + delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) β m T δF δD : ℕ) : WithTop ℕ) ≤ τ ω} ≤
      δD := by
  rcases isChangePointSeq_iff.mp hseq with ⟨hP, hσ, _, _, _, _, _⟩
  set Δ : ℝ := changeGap μ₀ μ₁
  have hΔ : 0 < Δ := changeGap_pos hne
  set d : ℕ := delayBoundUnknownPrePost σ Δ β m T δF δD
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := by
    nlinarith [sq_pos_of_pos hΔ, show 0 < 8 * σ ^ 2 * β T δF by positivity]
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos_real)
  have hden_m_pos : 0 < Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * β T δF := by linarith
  have hfirst_pos : 0 < (8 * σ ^ 2 * (m : ℝ) * β T δF) /
      (Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * β T δF) := by positivity
  have hd_ge_first : (8 * σ ^ 2 * (m : ℝ) * β T δF) /
      (Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * β T δF) ≤ (d : ℝ) := by
    rw [show d = _ from delayBoundUnknownPrePost_def σ Δ β m T δF δD]
    exact (le_max_left _ _).trans (Nat.le_ceil _)
  have hd_ge_second : δF ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (16 / 15 : ℝ) * δD ^ (4 / 15 : ℝ)) -
      (m : ℝ) ≤ (d : ℝ) := by
    rw [show d = _ from delayBoundUnknownPrePost_def σ Δ β m T δF δD]
    exact (le_max_right _ _).trans (Nat.le_ceil _)
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hfirst_pos hd_ge_first
  have hd1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.cast_pos.mp hd_pos_real)
  rw [Finset.mem_Icc] at hν
  have hs1 : 1 ≤ ν - 1 := by omega
  have hsν : ν - 1 < ν := by omega
  have hmd_le : m + d ≤ ν + d - 1 := by omega
  have hn_le_T : ν + d - 1 ≤ T := by omega
  have hsub_quad : {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ τ ω} ⊆
      {ω | β (ν + d - 1) δF ≤
        (((ν - 1 : ℕ) : ℝ) * (d : ℝ) / (2 * σ ^ 2 * ((ν + d - 1 : ℕ) : ℝ))) *
          ((empMean X 1 (ν - 1) ω - empMean X ν (ν + d - 1) ω) - (μ₀ - μ₁)) ^ 2} := by
    intro ω hω
    rw [Set.mem_ofPred_eq]
    by_contra! hlt_diff
    have hlt_stat := hkl_imp ω hω
    set s_r : ℝ := ((ν - 1 : ℕ) : ℝ)
    set n_r : ℝ := ((ν + d - 1 : ℕ) : ℝ)
    have hs_pos : 0 < s_r := Nat.cast_pos.mpr (by omega)
    have hn_pos : 0 < n_r := Nat.cast_pos.mpr (by omega)
    have hβn_pos : 0 < β (ν + d - 1) δF := lt_of_le_of_lt (by positivity) hlt_stat
    set R : ℝ := Real.sqrt (2 * σ ^ 2 * n_r / (s_r * (d : ℝ)) * β (ν + d - 1) δF)
    have hR_sq : R ^ 2 = 2 * σ ^ 2 * n_r / (s_r * (d : ℝ)) * β (ν + d - 1) δF :=
      Real.sq_sqrt (by positivity)
    have habs_lt : ∀ w : ℝ,
        (s_r * (d : ℝ) / (2 * σ ^ 2 * n_r)) * w ^ 2 < β (ν + d - 1) δF → |w| < R := by
      intro w hw
      have hsq : w ^ 2 < R ^ 2 := by
        rw [hR_sq]
        have h1 : (s_r * (d : ℝ)) * w ^ 2 < β (ν + d - 1) δF * (2 * σ ^ 2 * n_r) := by
          refine (div_lt_iff₀ (by positivity)).mp ?_
          convert hw using 1; ring
        calc w ^ 2 = ((s_r * (d : ℝ)) * w ^ 2) / (s_r * (d : ℝ)) := by
              field_simp [hs_pos.ne', hd_pos_real.ne']
          _ < (β (ν + d - 1) δF * (2 * σ ^ 2 * n_r)) / (s_r * (d : ℝ)) :=
              div_lt_div_of_pos_right h1 (by positivity)
          _ = 2 * σ ^ 2 * n_r / (s_r * (d : ℝ)) * β (ν + d - 1) δF := by ring
      calc |w| = Real.sqrt (w ^ 2) := (Real.sqrt_sq_eq_abs w).symm
        _ < Real.sqrt (R ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg w) hsq
        _ = R := Real.sqrt_sq (Real.sqrt_nonneg _)
    set Z1 : ℝ := empMean X 1 (ν - 1) ω - empMean X ν (ν + d - 1) ω
    have hZ1_lt : |Z1| < R := habs_lt Z1 hlt_stat
    have hZ2_lt : |Z1 - (μ₀ - μ₁)| < R := habs_lt (Z1 - (μ₀ - μ₁)) hlt_diff
    have hΔ_lt : Δ < 2 * R := by
      have htri : Δ ≤ |Z1| + |Z1 - (μ₀ - μ₁)| := by
        calc Δ = |μ₀ - μ₁| := changeGap_def μ₀ μ₁
          _ = |Z1 - (Z1 - (μ₀ - μ₁))| := by congr 1; ring
          _ ≤ |Z1| + |Z1 - (μ₀ - μ₁)| := abs_sub _ _
      linarith
    have hΔ_sq : Δ ^ 2 < 8 * σ ^ 2 * (1 / (m : ℝ) + 1 / (d : ℝ)) * β T δF := by
      have hn_eq : n_r = s_r + (d : ℝ) := by
        dsimp only [n_r, s_r]
        rw [show ν + d - 1 = (ν - 1) + d by omega, Nat.cast_add]
      have hinv_le : 1 / s_r ≤ 1 / (m : ℝ) :=
        one_div_le_one_div_of_le hm_pos_real (Nat.cast_le.mpr (by omega))
      have hβ_le_T : β (ν + d - 1) δF ≤ β T δF := hβ_mono _ _ (by omega) hn_le_T
      calc Δ ^ 2 < (2 * R) ^ 2 := sq_lt_sq' (by linarith) hΔ_lt
        _ = 4 * R ^ 2 := by ring
        _ = 8 * σ ^ 2 * (n_r / (s_r * (d : ℝ))) * β (ν + d - 1) δF := by rw [hR_sq]; ring
        _ = 8 * σ ^ 2 * (1 / s_r + 1 / (d : ℝ)) * β (ν + d - 1) δF := by
              rw [hn_eq]; field_simp [hs_pos.ne', hd_pos_real.ne']; ring
        _ ≤ 8 * σ ^ 2 * (1 / (m : ℝ) + 1 / (d : ℝ)) * β T δF := by gcongr
    have hcontra : 8 * σ ^ 2 * (1 / (m : ℝ) + 1 / (d : ℝ)) * β T δF ≤ Δ ^ 2 := by
      have h1 : 8 * σ ^ 2 * (m : ℝ) * β T δF ≤
          (d : ℝ) * (Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * β T δF) :=
        (div_le_iff₀ hden_m_pos).mp hd_ge_first
      rw [one_div_add_one_div hm_pos_real.ne' hd_pos_real.ne']
      have h3 : 8 * σ ^ 2 * (((m : ℝ) + (d : ℝ)) / ((m : ℝ) * (d : ℝ))) * β T δF =
          (8 * σ ^ 2 * ((m : ℝ) + (d : ℝ)) * β T δF) / ((m : ℝ) * (d : ℝ)) := by ring
      rw [h3, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hmd_pos : (0 : ℝ) < ((m + d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmd_ge1 : (1 : ℝ) ≤ ((m + d : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  set u : ℝ := 2 * σ ^ 2 *
    Real.log (32 * ((m + d : ℕ) : ℝ) ^ (15 / 4 : ℝ) / δF ^ (5 / 2 : ℝ))
  have hu_pos : 0 < u := by
    have hpow1 : (1 : ℝ) ≤ ((m + d : ℕ) : ℝ) ^ (15 / 4 : ℝ) :=
      Real.one_le_rpow hmd_ge1 (by norm_num)
    have hpow2 : δF ^ (5 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hδF0.le hδF1.le (by norm_num)
    have hpow2_pos : 0 < δF ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hδF0 _
    exact mul_pos (by positivity) (Real.log_pos (by rw [one_lt_div hpow2_pos]; nlinarith))
  have hsub_u :
      {ω | β (ν + d - 1) δF ≤
        (((ν - 1 : ℕ) : ℝ) * (d : ℝ) / (2 * σ ^ 2 * ((ν + d - 1 : ℕ) : ℝ))) *
          ((empMean X 1 (ν - 1) ω - empMean X ν (ν + d - 1) ω) - (μ₀ - μ₁)) ^ 2} ⊆
      {ω | u ≤ (((ν - 1 : ℕ) : ℝ) * (d : ℝ) / (((ν - 1 : ℕ) : ℝ) + (d : ℝ))) *
        ((empMean X 1 (ν - 1) ω - empMean X ν (ν + d - 1) ω) - (μ₀ - μ₁)) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hβ_ge : u / (2 * σ ^ 2) ≤ β (ν + d - 1) δF := by
      have h1 : (5 / 2 : ℝ) * Real.log (4 * ((m + d : ℕ) : ℝ) ^ (3 / 2 : ℝ) / δF) ≤
          β (ν + d - 1) δF :=
        (hβ_lb (m + d) (by omega)).trans (hβ_mono _ _ (by omega) hmd_le)
      have hlog_eq : u / (2 * σ ^ 2) =
          (5 / 2 : ℝ) * Real.log (4 * ((m + d : ℕ) : ℝ) ^ (3 / 2 : ℝ) / δF) := by
        dsimp only [u]
        rw [mul_div_cancel_left₀ _ (by positivity : 2 * σ ^ 2 ≠ 0),
          ← Real.log_rpow (by positivity : 0 < 4 * ((m + d : ℕ) : ℝ) ^ (3 / 2 : ℝ) / δF)]
        congr 1
        rw [Real.div_rpow (by positivity) hδF0.le, Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_mul hmd_pos.le]
        have h4 : (4 : ℝ) ^ (5 / 2 : ℝ) = 32 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [h4, show (3 / 2 : ℝ) * (5 / 2 : ℝ) = 15 / 4 by norm_num]
      linarith
    have hn_eq : ((ν + d - 1 : ℕ) : ℝ) = ((ν - 1 : ℕ) : ℝ) + (d : ℝ) := by
      rw [show ν + d - 1 = (ν - 1) + d by omega, Nat.cast_add]
    have hmul := mul_le_mul_of_nonneg_left (hβ_ge.trans hω) (by positivity : (0 : ℝ) ≤ 2 * σ ^ 2)
    have hcancel : 2 * σ ^ 2 * (u / (2 * σ ^ 2)) = u := by field_simp [hσ.ne']
    have hrhs_eq :
        2 * σ ^ 2 * ((((ν - 1 : ℕ) : ℝ) * (d : ℝ) / (2 * σ ^ 2 * ((ν + d - 1 : ℕ) : ℝ))) *
          ((empMean X 1 (ν - 1) ω - empMean X ν (ν + d - 1) ω) - (μ₀ - μ₁)) ^ 2) =
        (((ν - 1 : ℕ) : ℝ) * (d : ℝ) / (((ν - 1 : ℕ) : ℝ) + (d : ℝ))) *
          ((empMean X 1 (ν - 1) ω - empMean X ν (ν + d - 1) ω) - (μ₀ - μ₁)) ^ 2 := by
      rw [hn_eq]
      field_simp [hσ.ne', (show ((ν - 1 : ℕ) : ℝ) + (d : ℝ) ≠ 0 by positivity)]
    linarith
  have hlem5 := subgaussian_two_sample_diff_le (u := u) hseq hs1 hsν hd1
  have hexp_bound : 2 * Real.exp (-u / (2 * σ ^ 2)) ≤ δD := by
    have hpow1_pos : 0 < ((m + d : ℕ) : ℝ) ^ (15 / 4 : ℝ) := Real.rpow_pos_of_pos hmd_pos _
    have hpow2_pos : 0 < δF ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hδF0 _
    have hexp_eq : 2 * Real.exp (-u / (2 * σ ^ 2)) =
        δF ^ (5 / 2 : ℝ) / (16 * ((m + d : ℕ) : ℝ) ^ (15 / 4 : ℝ)) := by
      have harg : -u / (2 * σ ^ 2) =
          -Real.log (32 * ((m + d : ℕ) : ℝ) ^ (15 / 4 : ℝ) / δF ^ (5 / 2 : ℝ)) := by
        dsimp only [u]; field_simp [hσ.ne']
      rw [harg, Real.exp_neg, Real.exp_log (by positivity), inv_div]; ring
    have hmd_lower : δF ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (16 / 15 : ℝ) * δD ^ (4 / 15 : ℝ)) ≤
        ((m + d : ℕ) : ℝ) := by rw [Nat.cast_add]; linarith
    have hpow_lower : δF ^ (5 / 2 : ℝ) / (16 * δD) ≤ ((m + d : ℕ) : ℝ) ^ (15 / 4 : ℝ) := by
      calc δF ^ (5 / 2 : ℝ) / (16 * δD)
          = (δF ^ (2 / 3 : ℝ) /
              ((2 : ℝ) ^ (16 / 15 : ℝ) * δD ^ (4 / 15 : ℝ))) ^ (15 / 4 : ℝ) := by
            rw [Real.div_rpow (Real.rpow_nonneg hδF0.le _) (by positivity),
              Real.mul_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
                (Real.rpow_nonneg hδD0.le _),
              ← Real.rpow_mul hδF0.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_mul hδD0.le,
              show (2 / 3 : ℝ) * (15 / 4 : ℝ) = 5 / 2 by norm_num,
              show (16 / 15 : ℝ) * (15 / 4 : ℝ) = 4 by norm_num,
              show (4 / 15 : ℝ) * (15 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
            norm_num
        _ ≤ ((m + d : ℕ) : ℝ) ^ (15 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hmd_lower (by norm_num)
    rw [hexp_eq, div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 16 * δD)).mp hpow_lower]
  exact (measureReal_mono (hsub_quad.trans hsub_u) (measure_ne_top Pν _)).trans
    (hlem5.trans hexp_bound)

/-- Lower bound `betaGLRUnknownPrePost n δF ≥ (5 / 2) * log (4 * n ^ (3 / 2) / δF)` for `1 ≤ n`. -/
private lemma betaGLRUnknownPrePost_ge_five_halves_log {n : ℕ} (hn : 1 ≤ n) (δF : ℝ) :
    (5 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ (3 / 2 : ℝ) / δF) ≤ betaGLRUnknownPrePost n δF := by
  rw [betaGLRUnknownPrePost_def]; linarith [log_one_add_log_nonneg hn]

/-- Lower bound `betaGSRUnknownPrePost n δF ≥ (5 / 2) * log (4 * n ^ (3 / 2) / δF)` for `1 ≤ n`. -/
private lemma betaGSRUnknownPrePost_ge_five_halves_log {n : ℕ} (hn : 1 ≤ n) (δF : ℝ) :
    (5 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ (3 / 2 : ℝ) / δF) ≤ betaGSRUnknownPrePost n δF := by
  rw [betaGSRUnknownPrePost_def]
  linarith [betaGLRUnknownPrePost_ge_five_halves_log hn δF,
    Real.log_nonneg (Nat.one_le_cast.mpr hn)]

/-- Positivity `1 ≤ m` and `1 ≤ delayBoundUnknownPrePost σ Δ β m T δF δD` whenever `0 < σ`,
`0 < β T δF`, and `8 * σ ^ 2 * β T δF < Δ ^ 2 * m`. -/
private lemma one_le_window_and_delayBoundUnknownPrePost {σ Δ : ℝ} {β : ℕ → ℝ → ℝ} {m T : ℕ}
    {δF δD : ℝ} (hσ : 0 < σ) (hβ : 0 < β T δF) (hm : 8 * σ ^ 2 * β T δF < Δ ^ 2 * (m : ℝ)) :
    1 ≤ m ∧ 1 ≤ delayBoundUnknownPrePost σ Δ β m T δF δD := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have hnum : 0 < 8 * σ ^ 2 * β T δF := by positivity
    by_contra! hm0
    have hm_eq : (m : ℝ) = 0 := le_antisymm hm0 (Nat.cast_nonneg m)
    rw [hm_eq, mul_zero] at hm; linarith
  have hden : 0 < Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * β T δF := by linarith
  have hpos : 0 < (8 * σ ^ 2 * (m : ℝ) * β T δF) / (Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * β T δF) := by
    positivity
  refine ⟨Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos), ?_⟩
  rw [delayBoundUnknownPrePost_def]
  exact Nat.succ_le_of_lt (Nat.cast_pos.mp
    (lt_of_lt_of_le (hpos.trans_le (le_max_left _ _)) (Nat.le_ceil _)))

/-- Late-detection probability bound `ℙ_ν(τ̃_GLR ≥ ν + d) ≤ δD` for the unknown pre- and
post-change GLR detector when `8 * σ ^ 2 * betaGLRUnknownPrePost T δF < Δ ^ 2 * m`. -/
theorem glrUnknownPrePost_delay_le {Ω : Type*} [MeasurableSpace Ω] {Pν : Measure Ω}
    {X : ℕ → Ω → ℝ} {ν m T : ℕ} {μ₀ μ₁ σ δF δD : ℝ}
    (hseq : IsChangePointSeq Pν X ν μ₀ μ₁ σ) (hne : μ₀ ≠ μ₁)
    (hδF0 : 0 < δF) (hδF1 : δF < 1) (hδD0 : 0 < δD) (hT : 1 ≤ T)
    (hm : 8 * σ ^ 2 * betaGLRUnknownPrePost T δF < (changeGap μ₀ μ₁) ^ 2 * (m : ℝ))
    (hν : ν ∈ Finset.Icc (m + 1)
      (T - delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) betaGLRUnknownPrePost m T δF δD)) :
    Pν.real {ω |
      ((ν + delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) betaGLRUnknownPrePost m T δF δD : ℕ) :
        WithTop ℕ) ≤ glrUnknownPrePostStoppingTime X σ δF ω} ≤ δD := by
  have hσ : 0 < σ := (isChangePointSeq_iff.mp hseq).2.1
  have hβ := betaGLRUnknownPrePost_pos hT hδF0 hδF1
  refine unknownPrePost_delay_of_kl_le hseq hne hδF0 hδF1 hδD0 hβ
    (fun _ _ hn₁ hn₂ ↦ betaGLRUnknownPrePost_mono hn₁ hn₂ hδF0)
    (fun _ hn ↦ betaGLRUnknownPrePost_ge_five_halves_log hn δF) hm hν fun ω hω ↦ ?_
  set d := delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) betaGLRUnknownPrePost m T δF δD
  have hν_mem := Finset.mem_Icc.mp hν
  obtain ⟨hm1, hd1⟩ := one_le_window_and_delayBoundUnknownPrePost (δD := δD) hσ hβ hm
  rw [glrUnknownPrePostStoppingTime_def, nat_le_thresholdStoppingTime_iff] at hω
  have hlt := hω (ν + d - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rw [glrUnknownPrePostStat_eq X hσ (by omega) ω] at hlt
  have hk_mem : ν - 1 ∈ Finset.Icc 1 (ν + d - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle_sup := Finset.le_sup'
    (fun k : ℕ ↦ (k : ℝ) * gaussianKL σ (empMean X 1 k ω) (empMean X 1 (ν + d - 1) ω) +
      (((ν + d - 1) - k : ℕ) : ℝ) *
        gaussianKL σ (empMean X (k + 1) (ν + d - 1) ω) (empMean X 1 (ν + d - 1) ω))
    hk_mem
  have htwo := weighted_gaussianKL_eq_two_sample X hσ (by omega : 1 ≤ ν - 1)
    (by omega : ν - 1 < ν + d - 1) ω
  rw [show (ν + d - 1) - (ν - 1) = d by omega, show (ν - 1) + 1 = ν by omega] at htwo hle_sup
  linarith

/-- Late-detection probability bound `ℙ_ν(τ̃_GSR ≥ ν + d) ≤ δD` for the unknown pre- and
post-change GSR detector when `8 * σ ^ 2 * betaGSRUnknownPrePost T δF < Δ ^ 2 * m`. -/
theorem gsrUnknownPrePost_delay_le {Ω : Type*} [MeasurableSpace Ω] {Pν : Measure Ω}
    {X : ℕ → Ω → ℝ} {ν m T : ℕ} {μ₀ μ₁ σ δF δD : ℝ}
    (hseq : IsChangePointSeq Pν X ν μ₀ μ₁ σ) (hne : μ₀ ≠ μ₁)
    (hδF0 : 0 < δF) (hδF1 : δF < 1) (hδD0 : 0 < δD) (hT : 1 ≤ T)
    (hm : 8 * σ ^ 2 * betaGSRUnknownPrePost T δF < (changeGap μ₀ μ₁) ^ 2 * (m : ℝ))
    (hν : ν ∈ Finset.Icc (m + 1)
      (T - delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) betaGSRUnknownPrePost m T δF δD)) :
    Pν.real {ω |
      ((ν + delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) betaGSRUnknownPrePost m T δF δD : ℕ) :
        WithTop ℕ) ≤ gsrUnknownPrePostStoppingTime X σ δF ω} ≤ δD := by
  have hσ : 0 < σ := (isChangePointSeq_iff.mp hseq).2.1
  have hβ := betaGSRUnknownPrePost_pos hT hδF0 hδF1
  refine unknownPrePost_delay_of_kl_le hseq hne hδF0 hδF1 hδD0 hβ
    (fun _ _ hn₁ hn₂ ↦ betaGSRUnknownPrePost_mono hn₁ hn₂ hδF0)
    (fun _ hn ↦ betaGSRUnknownPrePost_ge_five_halves_log hn δF) hm hν fun ω hω ↦ ?_
  set d := delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) betaGSRUnknownPrePost m T δF δD
  have hν_mem := Finset.mem_Icc.mp hν
  obtain ⟨hm1, hd1⟩ := one_le_window_and_delayBoundUnknownPrePost (δD := δD) hσ hβ hm
  rw [gsrUnknownPrePostStoppingTime_def, nat_le_thresholdStoppingTime_iff] at hω
  have hlt := hω (ν + d - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hW_pos :=
    (glrUnknownPrePostStat_le_log_gsrUnknownPrePostStat_and_le_add_log X hσ
      (by omega : 1 ≤ ν + d - 1) ω).1
  rw [Real.log_lt_iff_lt_exp hW_pos, gsrUnknownPrePostStat_eq X hσ (ν + d - 1) ω] at hlt
  have hk_mem : ν - 1 ∈ Finset.Icc 1 (ν + d - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hterm_le := Finset.single_le_sum
    (f := fun k : ℕ ↦
      Real.exp ((k : ℝ) * gaussianKL σ (empMean X 1 k ω) (empMean X 1 (ν + d - 1) ω) +
        (((ν + d - 1) - k : ℕ) : ℝ) *
          gaussianKL σ (empMean X (k + 1) (ν + d - 1) ω) (empMean X 1 (ν + d - 1) ω)))
    (fun _ _ ↦ Real.exp_nonneg _) hk_mem
  have hexp_lt := Real.exp_lt_exp.mp (hterm_le.trans_lt hlt)
  have htwo := weighted_gaussianKL_eq_two_sample X hσ (by omega : 1 ≤ ν - 1)
    (by omega : ν - 1 < ν + d - 1) ω
  rw [show (ν + d - 1) - (ν - 1) = d by omega, show (ν - 1) + 1 = ν by omega] at htwo hexp_lt
  linarith

end DelayUnknownPrePost

/-! ### QCD feasibility, latency bounds, and logarithmic growth -/

section Theorem2AndCorollary1

/-- For any horizon `T ≥ 1`, false-alarm tolerance `δF ∈ (0, 1)`, detection-delay tolerance
`δD > 0`, distinct means `μ₀ ≠ μ₁`, and pre-change windows `mGLR`, `mGSR` satisfying
`8 * σ ^ 2 * β(T, δF) < Δ ^ 2 * m`, both the unknown pre- and post-change GLR and GSR detectors
satisfy the finite-horizon QCD false-alarm and late-detection constraints on `{m + 1, ..., T - d}`
with `d = delayBoundUnknownPrePost`. -/
theorem thm_pre_post_unknown {Ω : Type*} [MeasurableSpace Ω] {P0 : Measure Ω}
    {Pν : ℕ → Measure Ω} {X : ℕ → Ω → ℝ} {μ₀ μ₁ σ δF δD : ℝ} {mGLR mGSR T : ℕ}
    (hpre : IsPreChangeSeq P0 X μ₀ σ)
    (hpost : ∀ ν ∈ Finset.Icc 1 T, IsChangePointSeq (Pν ν) X ν μ₀ μ₁ σ)
    (hne : μ₀ ≠ μ₁) (hδF0 : 0 < δF) (hδF1 : δF < 1) (hδD0 : 0 < δD) (hT : 1 ≤ T)
    (hmGLR : 8 * σ ^ 2 * betaGLRUnknownPrePost T δF < (changeGap μ₀ μ₁) ^ 2 * (mGLR : ℝ))
    (hmGSR : 8 * σ ^ 2 * betaGSRUnknownPrePost T δF < (changeGap μ₀ μ₁) ^ 2 * (mGSR : ℝ)) :
    IsFeasibleQCD P0 Pν mGLR T δF δD
      (delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) betaGLRUnknownPrePost mGLR T δF δD)
      (glrUnknownPrePostStoppingTime X σ δF) ∧
    IsFeasibleQCD P0 Pν mGSR T δF δD
      (delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) betaGSRUnknownPrePost mGSR T δF δD)
      (gsrUnknownPrePostStoppingTime X σ δF) := by
  refine ⟨isFeasibleQCD_iff.mpr ⟨glrUnknownPrePost_false_alarm_le hpre hδF0 hδF1 T,
      fun ν hν ↦ ?_⟩,
    isFeasibleQCD_iff.mpr ⟨gsrUnknownPrePost_false_alarm_le hpre hδF0 hδF1 T,
      fun ν hν ↦ ?_⟩⟩
  · exact glrUnknownPrePost_delay_le
      (hpost ν (by rw [Finset.mem_Icc] at hν ⊢; omega)) hne hδF0 hδF1 hδD0 hT hmGLR hν
  · exact gsrUnknownPrePost_delay_le
      (hpost ν (by rw [Finset.mem_Icc] at hν ⊢; omega)) hne hδF0 hδF1 hδD0 hT hmGSR hν

/-- High-probability latency `qcdLatency` upper bound for the unknown pre- and post-change GLR
detector under `8 * σ ^ 2 * betaGLRUnknownPrePost T δF < Δ ^ 2 * m`. -/
theorem qcdLatency_glrUnknownPrePost_le {Ω : Type*} [MeasurableSpace Ω]
    {Pν : ℕ → Measure Ω} {X : ℕ → Ω → ℝ} {μ₀ μ₁ σ δF δD : ℝ} {m T : ℕ}
    (hpost : ∀ ν ∈ Finset.Icc 1 T, IsChangePointSeq (Pν ν) X ν μ₀ μ₁ σ)
    (hne : μ₀ ≠ μ₁) (hδF0 : 0 < δF) (hδF1 : δF < 1) (hδD0 : 0 < δD) (hT : 1 ≤ T)
    (hm : 8 * σ ^ 2 * betaGLRUnknownPrePost T δF < (changeGap μ₀ μ₁) ^ 2 * (m : ℝ)) :
    qcdLatency Pν m T δD (glrUnknownPrePostStoppingTime X σ δF) ≤
      (delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) betaGLRUnknownPrePost m T δF δD :
        WithTop ℕ) := by
  have hσ : 0 < σ := (isChangePointSeq_iff.mp (hpost 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩))).2.1
  have hd := (one_le_window_and_delayBoundUnknownPrePost (δD := δD) hσ
    (betaGLRUnknownPrePost_pos hT hδF0 hδF1) hm).2
  exact qcdLatency_le_of_feasible_any hT hd fun ν hν ↦ glrUnknownPrePost_delay_le
    (hpost ν (by rw [Finset.mem_Icc] at hν ⊢; omega)) hne hδF0 hδF1 hδD0 hT hm hν

/-- High-probability latency `qcdLatency` upper bound for the unknown pre- and post-change GSR
detector under `8 * σ ^ 2 * betaGSRUnknownPrePost T δF < Δ ^ 2 * m`. -/
theorem qcdLatency_gsrUnknownPrePost_le {Ω : Type*} [MeasurableSpace Ω]
    {Pν : ℕ → Measure Ω} {X : ℕ → Ω → ℝ} {μ₀ μ₁ σ δF δD : ℝ} {m T : ℕ}
    (hpost : ∀ ν ∈ Finset.Icc 1 T, IsChangePointSeq (Pν ν) X ν μ₀ μ₁ σ)
    (hne : μ₀ ≠ μ₁) (hδF0 : 0 < δF) (hδF1 : δF < 1) (hδD0 : 0 < δD) (hT : 1 ≤ T)
    (hm : 8 * σ ^ 2 * betaGSRUnknownPrePost T δF < (changeGap μ₀ μ₁) ^ 2 * (m : ℝ)) :
    qcdLatency Pν m T δD (gsrUnknownPrePostStoppingTime X σ δF) ≤
      (delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) betaGSRUnknownPrePost m T δF δD :
        WithTop ℕ) := by
  have hσ : 0 < σ := (isChangePointSeq_iff.mp (hpost 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩))).2.1
  have hd := (one_le_window_and_delayBoundUnknownPrePost (δD := δD) hσ
    (betaGSRUnknownPrePost_pos hT hδF0 hδF1) hm).2
  exact qcdLatency_le_of_feasible_any hT hd fun ν hν ↦ gsrUnknownPrePost_delay_le
    (hpost ν (by rw [Finset.mem_Icc] at hν ⊢; omega)) hne hδF0 hδF1 hδD0 hT hm hν

/-- When `0 < δF ≤ δD < 1`, setting `m = windowBoundUnknownPrePost σ Δ β T δF δD` ensures both
`8 * σ ^ 2 * β T δF < Δ ^ 2 * m` and `delayBoundUnknownPrePost σ Δ β m T δF δD ≤ m`. -/
lemma delayBoundUnknownPrePost_le_windowBound {σ Δ : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ)
    {β : ℕ → ℝ → ℝ} {T : ℕ} {δF δD : ℝ} (hβ_pos : 0 < β T δF)
    (hδF0 : 0 < δF) (hδFD : δF ≤ δD) (hδD1 : δD < 1) :
    8 * σ ^ 2 * β T δF < Δ ^ 2 * (windowBoundUnknownPrePost σ Δ β T δF δD : ℝ) ∧
      delayBoundUnknownPrePost σ Δ β
        (windowBoundUnknownPrePost σ Δ β T δF δD) T δF δD ≤
        windowBoundUnknownPrePost σ Δ β T δF δD := by
  set m : ℕ := windowBoundUnknownPrePost σ Δ β T δF δD
  have hlogD_pos : 0 < Real.log (1 / δD) :=
    Real.log_pos ((one_lt_div (hδF0.trans_le hδFD)).mpr hδD1)
  have hm_ge : (16 * σ ^ 2 / Δ ^ 2) * β T δF + Real.log (1 / δD) ≤ (m : ℝ) := by
    rw [show m = _ from windowBoundUnknownPrePost_def σ Δ β T δF δD]; exact Nat.le_ceil _
  have hm_gt16 : (16 * σ ^ 2 / Δ ^ 2) * β T δF < (m : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hm_gt16
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos)
  have h16_mul : 16 * σ ^ 2 * β T δF < Δ ^ 2 * (m : ℝ) := by
    linarith [(div_lt_iff₀ (sq_pos_of_pos hΔ)).mp (by simpa [div_mul_eq_mul_div] using hm_gt16)]
  have hm_gt8 : 8 * σ ^ 2 * β T δF < Δ ^ 2 * (m : ℝ) := by
    linarith [show 0 < 8 * σ ^ 2 * β T δF by positivity]
  refine ⟨hm_gt8, ?_⟩
  have hterm1 : (8 * σ ^ 2 * (m : ℝ) * β T δF) /
      (Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * β T δF) ≤ (m : ℝ) := by
    rw [div_le_iff₀ (by linarith [show 0 < 8 * σ ^ 2 * β T δF by positivity])]; nlinarith
  have hδD0 : 0 < δD := hδF0.trans_le hδFD
  have hterm2 : δF ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (16 / 15 : ℝ) * δD ^ (4 / 15 : ℝ)) - (m : ℝ) ≤
      (m : ℝ) := by
    have hnum_le : δF ^ (2 / 3 : ℝ) ≤ δD ^ (4 / 15 : ℝ) :=
      (Real.rpow_le_rpow hδF0.le hδFD (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_ge hδD0 hδD1.le (by norm_num))
    have htwo_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (16 / 15 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have hpowD_pos : 0 < δD ^ (4 / 15 : ℝ) := Real.rpow_pos_of_pos hδD0 _
    have hfrac_le1 : δF ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (16 / 15 : ℝ) * δD ^ (4 / 15 : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
    linarith
  rw [delayBoundUnknownPrePost_def]
  exact Nat.ceil_le.mpr (max_le hterm1 hterm2)

/-- When `0 < δF ≤ δD < 1`, choosing `m = ⌈(16 σ ^ 2 / Δ ^ 2) β(T, δF) + log (1 / δD)⌉` yields
`d ≤ m` and finite-horizon QCD feasibility (`IsFeasibleQCD`) for both unknown pre- and post-change
GLR and GSR detectors. -/
theorem cor_m_d {Ω : Type*} [MeasurableSpace Ω] {P0 : Measure Ω}
    {Pν : ℕ → Measure Ω} {X : ℕ → Ω → ℝ} {μ₀ μ₁ σ δF δD : ℝ} {T : ℕ}
    (hpre : IsPreChangeSeq P0 X μ₀ σ)
    (hpost : ∀ ν ∈ Finset.Icc 1 T, IsChangePointSeq (Pν ν) X ν μ₀ μ₁ σ)
    (hne : μ₀ ≠ μ₁) (hδF0 : 0 < δF) (hδFD : δF ≤ δD) (hδD1 : δD < 1)
    (hT : 1 ≤ T) :
    let mGLR := windowBoundUnknownPrePost σ (changeGap μ₀ μ₁) betaGLRUnknownPrePost T δF δD
    let mGSR := windowBoundUnknownPrePost σ (changeGap μ₀ μ₁) betaGSRUnknownPrePost T δF δD
    let dGLR := delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) betaGLRUnknownPrePost mGLR T δF δD
    let dGSR := delayBoundUnknownPrePost σ (changeGap μ₀ μ₁) betaGSRUnknownPrePost mGSR T δF δD
    dGLR ≤ mGLR ∧ dGSR ≤ mGSR ∧
      IsFeasibleQCD P0 Pν mGLR T δF δD dGLR (glrUnknownPrePostStoppingTime X σ δF) ∧
      IsFeasibleQCD P0 Pν mGSR T δF δD dGSR (gsrUnknownPrePostStoppingTime X σ δF) := by
  have hσ : 0 < σ := (isPreChangeSeq_iff.mp hpre).2.1
  have hΔ := changeGap_pos hne
  have hδF1 : δF < 1 := hδFD.trans_lt hδD1
  have hδD0 : 0 < δD := hδF0.trans_le hδFD
  obtain ⟨hmGLR_gt, hdGLR_le⟩ := delayBoundUnknownPrePost_le_windowBound hσ hΔ
    (betaGLRUnknownPrePost_pos hT hδF0 hδF1) hδF0 hδFD hδD1
  obtain ⟨hmGSR_gt, hdGSR_le⟩ := delayBoundUnknownPrePost_le_windowBound hσ hΔ
    (betaGSRUnknownPrePost_pos hT hδF0 hδF1) hδF0 hδFD hδD1
  obtain ⟨hfeasGLR, hfeasGSR⟩ :=
    thm_pre_post_unknown hpre hpost hne hδF0 hδF1 hδD0 hT hmGLR_gt hmGSR_gt
  exact ⟨hdGLR_le, hdGSR_le, hfeasGLR, hfeasGSR⟩

/-- Shared `HasLogarithmicLatencyOfLe` derivation for any positive threshold `β` satisfying
`β T δF ≤ c * (log T + log (1 / δF))` for `2 ≤ T` and `0 < δF ≤ 1 / 2`. -/
private lemma hasLogarithmicLatencyOfLe_windowBound {σ Δ c : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ)
    (hc : 0 ≤ c) {β : ℕ → ℝ → ℝ}
    (hβ_pos : ∀ (T : ℕ) (δF : ℝ), 1 ≤ T → 0 < δF → δF < 1 → 0 < β T δF)
    (hβ_log : ∀ (T : ℕ) (δF : ℝ), 2 ≤ T → 0 < δF → δF ≤ 1 / 2 →
      β T δF ≤ c * (Real.log T + Real.log (1 / δF))) :
    HasLogarithmicLatencyOfLe
      (fun T δF δD ↦
        delayBoundUnknownPrePost σ Δ β (windowBoundUnknownPrePost σ Δ β T δF δD) T δF δD)
      (16 * σ ^ 2 / Δ ^ 2 * c + 3) := by
  refine hasLogarithmicLatencyOfLe_iff.mpr
    ⟨by positivity, fun T δF δD hT hδF0 hδFD hδD_half ↦ ?_⟩
  have hT1 : 1 ≤ T := by omega
  have hδF_half : δF ≤ 1 / 2 := hδFD.trans hδD_half
  have hδD1 : δD < 1 := by linarith
  have hδF1 : δF < 1 := by linarith
  have hδD0 : 0 < δD := hδF0.trans_le hδFD
  have hβp := hβ_pos T δF hT1 hδF0 hδF1
  have hd_le_m : (delayBoundUnknownPrePost σ Δ β
      (windowBoundUnknownPrePost σ Δ β T δF δD) T δF δD : ℝ) ≤
      (windowBoundUnknownPrePost σ Δ β T δF δD : ℝ) :=
    Nat.cast_le.mpr (delayBoundUnknownPrePost_le_windowBound hσ hΔ hβp hδF0 hδFD hδD1).2
  have hlogD_nn : 0 ≤ Real.log (1 / δD) :=
    Real.log_nonneg ((one_le_div hδD0).mpr (by linarith))
  have hm_lt : (windowBoundUnknownPrePost σ Δ β T δF δD : ℝ) <
      (16 * σ ^ 2 / Δ ^ 2) * β T δF + Real.log (1 / δD) + 1 := by
    rw [windowBoundUnknownPrePost_def]; exact Nat.ceil_lt_add_one (by positivity)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogT_ge : 1 / 2 ≤ Real.log T := by
    have h1 := Real.one_sub_inv_le_log_of_pos hT_pos
    have hinv : (T : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (Nat.cast_le.mpr hT)
    linarith
  have hlogF_ge : 1 / 2 ≤ Real.log (1 / δF) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr hδF0)
    rw [one_div, inv_inv] at h1; linarith [show 1 - δF ≤ Real.log (1 / δF) by simpa using h1]
  have hlogD_ge : 1 / 2 ≤ Real.log (1 / δD) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr hδD0)
    rw [one_div, inv_inv] at h1; linarith [show 1 - δD ≤ Real.log (1 / δD) by simpa using h1]
  have hβ := hβ_log T δF hT hδF0 hδF_half
  set A : ℝ := 16 * σ ^ 2 / Δ ^ 2 * c
  have hA : 0 ≤ A := by positivity
  have hmul_β : (16 * σ ^ 2 / Δ ^ 2) * β T δF ≤
      A * (Real.log T + Real.log (1 / δF) + Real.log (1 / δD)) := by
    calc (16 * σ ^ 2 / Δ ^ 2) * β T δF
        ≤ (16 * σ ^ 2 / Δ ^ 2) * (c * (Real.log T + Real.log (1 / δF))) := by gcongr
      _ = A * (Real.log T + Real.log (1 / δF)) := by dsimp only [A]; ring
      _ ≤ A * (Real.log T + Real.log (1 / δF) + Real.log (1 / δD)) :=
          mul_le_mul_of_nonneg_left (by linarith) hA
  calc (delayBoundUnknownPrePost σ Δ β
          (windowBoundUnknownPrePost σ Δ β T δF δD) T δF δD : ℝ)
      ≤ (16 * σ ^ 2 / Δ ^ 2) * β T δF + Real.log (1 / δD) + 1 := by linarith
    _ ≤ A * (Real.log T + Real.log (1 / δF) + Real.log (1 / δD)) + Real.log (1 / δD) + 1 := by
        linarith
    _ ≤ (A + 3) * (Real.log T + Real.log (1 / δF) + Real.log (1 / δD)) := by linarith

/-- Logarithmic latency growth `O(log T + log (1 / δF) + log (1 / δD))` in the regime
`0 < δF ≤ δD ≤ 1 / 2` and `2 ≤ T` for the window-bounded unknown pre- and post-change GLR and GSR
delay bounds. -/
theorem unknownPrePost_hasLogarithmicLatency {σ Δ : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) :
    HasLogarithmicLatencyOfLe
      (fun T δF δD ↦
        delayBoundUnknownPrePost σ Δ betaGLRUnknownPrePost
          (windowBoundUnknownPrePost σ Δ betaGLRUnknownPrePost T δF δD) T δF δD)
      (16 * σ ^ 2 / Δ ^ 2 * 32 + 3) ∧
    HasLogarithmicLatencyOfLe
      (fun T δF δD ↦
        delayBoundUnknownPrePost σ Δ betaGSRUnknownPrePost
          (windowBoundUnknownPrePost σ Δ betaGSRUnknownPrePost T δF δD) T δF δD)
      (16 * σ ^ 2 / Δ ^ 2 * 33 + 3) :=
  ⟨hasLogarithmicLatencyOfLe_windowBound hσ hΔ (by norm_num)
      (fun _ _ hT1 h0 h1 ↦ betaGLRUnknownPrePost_pos hT1 h0 h1)
      (fun _ _ hT2 h0 hhalf ↦ betaGLRUnknownPrePost_le_log hT2 h0 hhalf),
    hasLogarithmicLatencyOfLe_windowBound hσ hΔ (by norm_num)
      (fun _ _ hT1 h0 h1 ↦ betaGSRUnknownPrePost_pos hT1 h0 h1)
      (fun _ _ hT2 h0 hhalf ↦ betaGSRUnknownPrePost_le_log hT2 h0 hhalf)⟩

end Theorem2AndCorollary1

/-! ### Joint intended-domain witnesses and equality-boundary counterexample -/

section NonVacuityWitness

/-- Coordinate Rademacher random variable `X i ω = if ω i then 1 else -1` on `Ω = ℕ → Bool`. -/
private def rademacherCoord (i : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω i then 1 else -1

/-- Bernoulli product measure on `ℕ → Bool` with success probability `1 / 2` before `ν` and
`3 / 4` from `ν` onward (`ν = 0` gives the stationary pre-change measure `P0`). -/
private noncomputable def bernoulliChangeMeasure (ν : ℕ) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun i ↦
    if ν = 0 ∨ i < ν then
      bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    else
      bernoulliMeasure true false ⟨3 / 4, by norm_num⟩

/-- Centered sub-Gaussian MGF bound with variance proxy `1` for `b ↦ (if b then 1 else -1) - μ`
under `bernoulliMeasure true false p` when `μ = 2 * p - 1`. -/
private lemma rademacherCoord_subgaussian (p : unitInterval) {μ : ℝ}
    (hμ : μ = 2 * (p : ℝ) - 1) :
    HasSubgaussianMGF (fun b : Bool ↦ (if b then (1 : ℝ) else -1) - μ) (gaussianVariance 1)
      (bernoulliMeasure true false p) := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hmem : ∀ᵐ b ∂(bernoulliMeasure true false p),
      ((if b then (1 : ℝ) else -1) - μ) ∈ Set.Icc (-1 - μ) (1 - μ) := by
    refine Filter.Eventually.of_forall fun b ↦ ?_
    cases b <;> simp [Set.mem_Icc]
  have hint :
      (bernoulliMeasure true false p)[fun b : Bool ↦ (if b then (1 : ℝ) else -1) - μ] = 0 := by
    rw [integral_bernoulliMeasure]; simp [smul_eq_mul, hμ]; ring
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (Measurable.aemeasurable (by fun_prop)) hmem hint
  have hvar : ((‖(1 - μ) - (-1 - μ)‖₊ / 2) ^ 2 : ℝ≥0) = gaussianVariance 1 := by
    rw [← NNReal.coe_inj, coe_gaussianVariance]
    push_cast
    rw [show (1 - μ) - (-1 - μ) = 2 by ring]
    norm_num
  rwa [hvar] at hsub

/-- There exists a nontrivial probability space `Ω = ℕ → Bool`, an observation process
`X : ℕ → Ω → ℝ`, a pre-change measure `P0`, and a family of change-point measures
`Pν : ℕ → Measure Ω` with `σ = 1`, `μ₀ = 0`, and `μ₁ = 1 / 2` jointly satisfying
`IsPreChangeSeq P0 X 0 1` and `IsChangePointSeq (Pν ν) X ν 0 (1 / 2) 1` for every `ν ≥ 1`. -/
theorem exists_nontrivial_qcd_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P0 : Measure Ω)
      (Pν : ℕ → Measure Ω) (X : ℕ → Ω → ℝ),
      IsPreChangeSeq P0 X 0 1 ∧ ∀ ν ≥ 1, IsChangePointSeq (Pν ν) X ν 0 (1 / 2) 1 := by
  have hmeas : ∀ i, Measurable (rademacherCoord i) := fun i ↦ by
    unfold rademacherCoord
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const
  have hindep_of : ∀ ν, iIndepFun rademacherCoord (bernoulliChangeMeasure ν) := fun ν ↦ by
    unfold bernoulliChangeMeasure
    exact (iIndepFun_infinitePi (fun _ ↦ measurable_id)).comp
      (fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1) (fun _ ↦ by fun_prop)
  refine ⟨ℕ → Bool, inferInstance, inferInstance,
    bernoulliChangeMeasure 0, bernoulliChangeMeasure, rademacherCoord, ?_, fun ν hν ↦ ?_⟩
  · have : IsProbabilityMeasure (bernoulliChangeMeasure 0) := by
      unfold bernoulliChangeMeasure; infer_instance
    refine isPreChangeSeq_iff.mpr ⟨inferInstance, zero_lt_one, hmeas, hindep_of 0, fun n _ ↦ ?_⟩
    have hmap : (bernoulliChangeMeasure 0).map (fun ω : ℕ → Bool ↦ ω n) =
        bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ := by
      unfold bernoulliChangeMeasure; rw [Measure.infinitePi_map_eval]; simp
    have hsub1 := rademacherCoord_subgaussian ⟨1 / 2, by norm_num⟩ (μ := 0) (by norm_num)
    rw [← hmap] at hsub1
    exact HasSubgaussianMGF.of_map (μ := bernoulliChangeMeasure 0)
      (X := fun b : Bool ↦ (if b then (1 : ℝ) else -1) - 0)
      (measurable_pi_apply n).aemeasurable hsub1
  · have : IsProbabilityMeasure (bernoulliChangeMeasure ν) := by
      unfold bernoulliChangeMeasure; infer_instance
    refine isChangePointSeq_iff.mpr
      ⟨inferInstance, zero_lt_one, hν, hmeas, hindep_of ν, fun n _ hnν ↦ ?_, fun n hnν ↦ ?_⟩
    · have hmap : (bernoulliChangeMeasure ν).map (fun ω : ℕ → Bool ↦ ω n) =
          bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ := by
        unfold bernoulliChangeMeasure; rw [Measure.infinitePi_map_eval]; simp [hnν]
      have hsub1 := rademacherCoord_subgaussian ⟨1 / 2, by norm_num⟩ (μ := 0) (by norm_num)
      rw [← hmap] at hsub1
      exact HasSubgaussianMGF.of_map (μ := bernoulliChangeMeasure ν)
        (X := fun b : Bool ↦ (if b then (1 : ℝ) else -1) - 0)
        (measurable_pi_apply n).aemeasurable hsub1
    · have hmap : (bernoulliChangeMeasure ν).map (fun ω : ℕ → Bool ↦ ω n) =
          bernoulliMeasure true false ⟨3 / 4, by norm_num⟩ := by
        unfold bernoulliChangeMeasure; rw [Measure.infinitePi_map_eval]
        simp [show ¬ (ν = 0 ∨ n < ν) by omega]
      have hsub1 := rademacherCoord_subgaussian ⟨3 / 4, by norm_num⟩ (μ := 1 / 2) (by norm_num)
      rw [← hmap] at hsub1
      exact HasSubgaussianMGF.of_map (μ := bernoulliChangeMeasure ν)
        (X := fun b : Bool ↦ (if b then (1 : ℝ) else -1) - 1 / 2)
        (measurable_pi_apply n).aemeasurable hsub1

/-- Concrete finite-horizon witness on `Ω = ℕ → Bool` with `T ≥ 2`, `μ₀ = 0`, `μ₁ = 1 / 2`,
`σ = 1`, and `δF = δD = 1 / 4` jointly satisfying `IsPreChangeSeq`, `IsChangePointSeq` across
`{1, ..., T}`, and simultaneous nonemptiness of all four admissible change-point intervals
`Finset.Icc 1 (T - d1GLR)`, `Finset.Icc 1 (T - d1GSR)`, `Finset.Icc (m2GLR + 1) (T - d2GLR)`,
and `Finset.Icc (m2GSR + 1) (T - d2GSR)`. -/
theorem exists_nontrivial_qcd_horizon_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P0 : Measure Ω)
      (Pν : ℕ → Measure Ω) (X : ℕ → Ω → ℝ) (T : ℕ),
      let μ₀ : ℝ := 0; let μ₁ : ℝ := 1 / 2; let σ : ℝ := 1; let Δ : ℝ := changeGap μ₀ μ₁
      let δF : ℝ := 1 / 4; let δD : ℝ := 1 / 4
      let d1GLR := delayBoundUnknownPost σ Δ betaGLRUnknownPost T δF δD
      let d1GSR := delayBoundUnknownPost σ Δ betaGSRUnknownPost T δF δD
      let m2GLR := windowBoundUnknownPrePost σ Δ betaGLRUnknownPrePost T δF δD
      let m2GSR := windowBoundUnknownPrePost σ Δ betaGSRUnknownPrePost T δF δD
      let d2GLR := delayBoundUnknownPrePost σ Δ betaGLRUnknownPrePost m2GLR T δF δD
      let d2GSR := delayBoundUnknownPrePost σ Δ betaGSRUnknownPrePost m2GSR T δF δD
      2 ≤ T ∧ IsPreChangeSeq P0 X μ₀ σ ∧
        (∀ ν ∈ Finset.Icc 1 T, IsChangePointSeq (Pν ν) X ν μ₀ μ₁ σ) ∧
        (Finset.Icc 1 (T - d1GLR)).Nonempty ∧ (Finset.Icc 1 (T - d1GSR)).Nonempty ∧
        (Finset.Icc (m2GLR + 1) (T - d2GLR)).Nonempty ∧
        (Finset.Icc (m2GSR + 1) (T - d2GSR)).Nonempty := by
  obtain ⟨Ω, hMeas, hNontriv, P0, Pν, X, hpre, hpost_all⟩ := exists_nontrivial_qcd_witness
  have hT_witness : ∃ T : ℕ, 2 ≤ T ∧ Real.log (T : ℝ) ≤ 54 ∧ (1000000 : ℝ) ≤ (T : ℝ) := by
    refine ⟨2 ^ 20, by norm_num, ?_, by norm_num⟩
    rw [show ((2 ^ 20 : ℕ) : ℝ) = (2 : ℝ) ^ 20 by norm_num, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨T, hT2, hlogT, hT_large⟩ := hT_witness
  have hT1 : 1 ≤ T := by omega
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hT1)
  have hΔ_eq : changeGap 0 (1 / 2) = 1 / 2 := by rw [changeGap_def]; norm_num
  have hlog4_nn : 0 ≤ Real.log (1 / (1 / 4 : ℝ)) := Real.log_nonneg (by norm_num)
  have hlog4 : Real.log (1 / (1 / 4 : ℝ)) ≤ 3 := by
    rw [show (1 / (1 / 4 : ℝ)) = 4 by norm_num]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hlog8_nn : 0 ≤ Real.log (2 / (1 / 4 : ℝ)) := Real.log_nonneg (by norm_num)
  have hlog8 : Real.log (2 / (1 / 4 : ℝ)) ≤ 7 := by
    rw [show (2 / (1 / 4 : ℝ)) = 8 by norm_num]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
  have hd1_nonempty : ∀ β : ℕ → ℝ → ℝ, 0 < β T (1 / 4) →
      β T (1 / 4) ≤ 17 * (Real.log T + Real.log (1 / (1 / 4 : ℝ))) →
      (Finset.Icc 1
        (T - delayBoundUnknownPost 1 (changeGap 0 (1 / 2)) β T (1 / 4) (1 / 4))).Nonempty := by
    intro β hβ_pos hβ_le
    set d1 := delayBoundUnknownPost 1 (changeGap 0 (1 / 2)) β T (1 / 4) (1 / 4)
    set x := Real.sqrt (β T (1 / 4))
    set y := Real.sqrt (Real.log (2 / (1 / 4 : ℝ)))
    have hxy_sq : (x + y) ^ 2 ≤ 2 * β T (1 / 4) + 2 * Real.log (2 / (1 / 4 : ℝ)) := by
      have hx_sq : x ^ 2 = β T (1 / 4) := Real.sq_sqrt hβ_pos.le
      have hy_sq : y ^ 2 = Real.log (2 / (1 / 4 : ℝ)) := Real.sq_sqrt hlog8_nn
      nlinarith [sq_nonneg (x - y)]
    have hcoef : 2 * (1 : ℝ) ^ 2 / (changeGap 0 (1 / 2)) ^ 2 = 8 := by rw [hΔ_eq]; norm_num
    have hd1_lt : (d1 : ℝ) <
        (2 * (1 : ℝ) ^ 2 / (changeGap 0 (1 / 2)) ^ 2) * (x + y) ^ 2 + 1 := by
      rw [show d1 = _ from delayBoundUnknownPost_def 1 (changeGap 0 (1 / 2)) β T (1 / 4) (1 / 4)]
      exact Nat.ceil_lt_add_one (by positivity)
    have hsum_le_T : ((1 + d1 : ℕ) : ℝ) ≤ (T : ℝ) := by push_cast; rw [hcoef] at hd1_lt; linarith
    have hnat_le : 1 + d1 ≤ T := Nat.cast_le.mp hsum_le_T
    exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hd2_nonempty : ∀ β : ℕ → ℝ → ℝ, 0 < β T (1 / 4) →
      β T (1 / 4) ≤ 33 * (Real.log T + Real.log (1 / (1 / 4 : ℝ))) →
      let m2 := windowBoundUnknownPrePost 1 (changeGap 0 (1 / 2)) β T (1 / 4) (1 / 4)
      let d2 := delayBoundUnknownPrePost 1 (changeGap 0 (1 / 2)) β m2 T (1 / 4) (1 / 4)
      (Finset.Icc (m2 + 1) (T - d2)).Nonempty := by
    intro β hβ_pos hβ_le; dsimp only
    set m2 := windowBoundUnknownPrePost 1 (changeGap 0 (1 / 2)) β T (1 / 4) (1 / 4)
    set d2 := delayBoundUnknownPrePost 1 (changeGap 0 (1 / 2)) β m2 T (1 / 4) (1 / 4)
    have hΔ_pos : 0 < changeGap 0 (1 / 2) := by rw [hΔ_eq]; norm_num
    have hd2_le_m2 : (d2 : ℝ) ≤ (m2 : ℝ) := Nat.cast_le.mpr
      (delayBoundUnknownPrePost_le_windowBound zero_lt_one hΔ_pos hβ_pos
        (by norm_num) le_rfl (by norm_num)).2
    have hcoef : 16 * (1 : ℝ) ^ 2 / (changeGap 0 (1 / 2)) ^ 2 = 64 := by rw [hΔ_eq]; norm_num
    have hm2_lt : (m2 : ℝ) <
        (16 * (1 : ℝ) ^ 2 / (changeGap 0 (1 / 2)) ^ 2) * β T (1 / 4) +
          Real.log (1 / (1 / 4 : ℝ)) + 1 := by
      rw [show m2 = _ from
        windowBoundUnknownPrePost_def 1 (changeGap 0 (1 / 2)) β T (1 / 4) (1 / 4)]
      exact Nat.ceil_lt_add_one (by positivity)
    have hsum_le_T : ((m2 + 1 + d2 : ℕ) : ℝ) ≤ (T : ℝ) := by
      push_cast; rw [hcoef] at hm2_lt; linarith
    have hnat_le : m2 + 1 + d2 ≤ T := Nat.cast_le.mp hsum_le_T
    exact ⟨m2 + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  refine ⟨Ω, hMeas, hNontriv, P0, Pν, X, T, hT2, hpre,
    fun ν hν ↦ hpost_all ν (Finset.mem_Icc.mp hν).1,
    hd1_nonempty betaGLRUnknownPost
      (betaGLRUnknownPost_pos hT1 (by norm_num) (by norm_num))
      ((betaGLRUnknownPost_le_log hT2 (by norm_num) (by norm_num)).trans (by linarith)),
    hd1_nonempty betaGSRUnknownPost
      (betaGSRUnknownPost_pos hT1 (by norm_num) (by norm_num))
      (betaGSRUnknownPost_le_log hT2 (by norm_num) (by norm_num)),
    hd2_nonempty betaGLRUnknownPrePost
      (betaGLRUnknownPrePost_pos hT1 (by norm_num) (by norm_num))
      ((betaGLRUnknownPrePost_le_log hT2 (by norm_num) (by norm_num)).trans (by linarith)),
    hd2_nonempty betaGSRUnknownPrePost
      (betaGSRUnknownPrePost_pos hT1 (by norm_num) (by norm_num))
      (betaGSRUnknownPrePost_le_log hT2 (by norm_num) (by norm_num))⟩

/-- Shifted Rademacher distribution on `ℝ` taking values `μ ± 1` with equal probability `1 / 2`. -/
private noncomputable def shiftedRadLaw (μ : ℝ) : Measure ℝ :=
  (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).map
    (fun b : Bool ↦ μ + if b then (1 : ℝ) else -1)

/-- Centered `1`-sub-Gaussian MGF bound for `x ↦ x - μ` under `shiftedRadLaw μ`. -/
private lemma shiftedRadLaw_subgaussian (μ : ℝ) :
    HasSubgaussianMGF (fun x : ℝ ↦ x - μ) (gaussianVariance 1) (shiftedRadLaw μ) := by
  let f : Bool → ℝ := fun b ↦ μ + if b then (1 : ℝ) else -1
  have hf : Measurable f := by fun_prop
  have hcomp : ((fun x : ℝ ↦ x - μ) ∘ f) = fun b : Bool ↦ (if b then (1 : ℝ) else -1) - 0 := by
    ext b; simp [f]
  have h0 := rademacherCoord_subgaussian ⟨1 / 2, by norm_num⟩ (μ := 0) (by norm_num)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [shiftedRadLaw, integrable_map_measure (by fun_prop) hf.aemeasurable]; simp [f]
  · rw [shiftedRadLaw, mgf_map hf.aemeasurable (by fun_prop), hcomp]; exact h0.mgf_le t

/-- Genuine-carrier counterexample on `Ω = ℕ → ℝ` (shifted Rademacher product measures) at the
equality boundary `Δ ^ 2 * m = 8 * σ ^ 2 * betaGLRUnknownPrePost T δF` with `T = 2`, `m = 1`,
`δF = δD = 1 / 2`, `σ = 1`, `μ₀ = 0`, and `μ₁ = √(8 * betaGLRUnknownPrePost 2 (1 / 2))`: the delay
denominator vanishes, the quadratic separation bound fails for every `d' ≥ 1`, `d = 0` with
`(Finset.Icc (m + 1) (T - d)).Nonempty`, and `IsFeasibleQCD` fails for the GLR detector. -/
theorem errata_thm_pre_post_unknown_equality_boundary :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P0 : Measure Ω)
      (Pν : ℕ → Measure Ω) (X : ℕ → Ω → ℝ),
      let T : ℕ := 2; let m : ℕ := 1; let δF : ℝ := 1 / 2; let δD : ℝ := 1 / 2
      let σ : ℝ := 1; let μ₀ : ℝ := 0
      let μ₁ : ℝ := Real.sqrt (8 * betaGLRUnknownPrePost T δF)
      let Δ : ℝ := changeGap μ₀ μ₁
      let d : ℕ := delayBoundUnknownPrePost σ Δ betaGLRUnknownPrePost m T δF δD
      2 ≤ T ∧ 1 ≤ m ∧ m < T ∧ 0 < δF ∧ δF < 1 ∧ 0 < δD ∧ δD < 1 ∧ 0 < σ ∧ μ₀ ≠ μ₁ ∧ 0 < Δ ∧
        IsPreChangeSeq P0 X μ₀ σ ∧ (∀ ν ∈ Finset.Icc 1 T, IsChangePointSeq (Pν ν) X ν μ₀ μ₁ σ) ∧
        (8 * σ ^ 2 / Δ ^ 2) * betaGLRUnknownPrePost T δF ≤ (m : ℝ) ∧
        Δ ^ 2 * (m : ℝ) = 8 * σ ^ 2 * betaGLRUnknownPrePost T δF ∧
        0 < 8 * σ ^ 2 * (m : ℝ) * betaGLRUnknownPrePost T δF ∧
        Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * betaGLRUnknownPrePost T δF = 0 ∧
        (∀ d' : ℕ, 1 ≤ d' →
          Δ ^ 2 < 8 * σ ^ 2 * (1 / (m : ℝ) + 1 / (d' : ℝ)) * betaGLRUnknownPrePost T δF) ∧
        (Finset.Icc (m + 1) (T - d)).Nonempty ∧
        ¬ IsFeasibleQCD P0 Pν m T δF δD d (glrUnknownPrePostStoppingTime X σ δF) := by
  set β : ℝ := betaGLRUnknownPrePost 2 (1 / 2)
  have hβ : 0 < β := betaGLRUnknownPrePost_pos (by omega) (by norm_num) (by norm_num)
  set μ₁ : ℝ := Real.sqrt (8 * β)
  have hne : (0 : ℝ) ≠ μ₁ := (Real.sqrt_pos.mpr (by positivity)).ne
  have hΔ_sq : (changeGap 0 μ₁) ^ 2 = 8 * β := by
    rw [changeGap_def, zero_sub, sq_abs, neg_sq, Real.sq_sqrt (by positivity)]
  have hden_zero : (changeGap 0 μ₁) ^ 2 * (1 : ℝ) - 8 * (1 : ℝ) ^ 2 * β = 0 := by
    rw [hΔ_sq]; ring
  have hd_zero : delayBoundUnknownPrePost 1 (changeGap 0 μ₁) betaGLRUnknownPrePost 1 2
      (1 / 2) (1 / 2) = 0 := by
    rw [delayBoundUnknownPrePost_def]; push_cast; rw [hden_zero, div_zero]
    have hnum_le : (1 / 2 : ℝ) ^ (2 / 3 : ℝ) ≤ (1 / 2 : ℝ) ^ (4 / 15 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have htwo_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (16 / 15 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (4 / 15 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hfrac_le1 : (1 / 2 : ℝ) ^ (2 / 3 : ℝ) /
        ((2 : ℝ) ^ (16 / 15 : ℝ) * (1 / 2 : ℝ) ^ (4 / 15 : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    rw [max_eq_left (by linarith : _ - (1 : ℝ) ≤ 0)]; exact Nat.ceil_zero
  have : ∀ μ : ℝ, IsProbabilityMeasure (shiftedRadLaw μ) := fun μ ↦
    (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).mpr
      inferInstance
  let Pν : ℕ → Measure (ℕ → ℝ) := fun ν ↦
    Measure.infinitePi fun i ↦ if ν = 0 ∨ i < ν then shiftedRadLaw 0 else shiftedRadLaw μ₁
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hmeas : ∀ i, Measurable (X i) := measurable_pi_apply
  have hindep : ∀ ν, iIndepFun X (Pν ν) := fun ν ↦ iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hsub_of : ∀ {ν n : ℕ} {μ : ℝ}, (Pν ν).map (X n) = shiftedRadLaw μ →
      HasSubgaussianMGF (fun ω ↦ X n ω - μ) (gaussianVariance 1) (Pν ν) := fun {ν n μ} hmap ↦ by
    have hsub := shiftedRadLaw_subgaussian μ; rw [← hmap] at hsub
    exact HasSubgaussianMGF.of_map (hmeas n).aemeasurable hsub
  have hpre : IsPreChangeSeq (Pν 0) X 0 1 := isPreChangeSeq_iff.mpr
    ⟨inferInstance, zero_lt_one, hmeas, hindep 0, fun n _ ↦
      hsub_of (by dsimp [Pν]; rw [Measure.infinitePi_map_eval])⟩
  have hpost : ∀ ν ∈ Finset.Icc 1 2, IsChangePointSeq (Pν ν) X ν 0 μ₁ 1 := fun ν hν ↦
    isChangePointSeq_iff.mpr ⟨inferInstance, zero_lt_one, (Finset.mem_Icc.mp hν).1, hmeas,
      hindep ν,
      fun n _ hnν ↦ hsub_of (by dsimp [Pν]; rw [Measure.infinitePi_map_eval]; simp [hnν]),
      fun n hnν ↦ hsub_of (by
        dsimp [Pν]; rw [Measure.infinitePi_map_eval]
        simp [show ¬ (ν = 0 ∨ n < ν) by have := (Finset.mem_Icc.mp hν).1; omega])⟩
  refine ⟨ℕ → ℝ, inferInstance, inferInstance, Pν 0, Pν, X,
    le_rfl, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, zero_lt_one,
    hne, changeGap_pos hne, hpre, hpost, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hΔ_sq]; push_cast; field_simp [hβ.ne']; linarith
  · rw [hΔ_sq]; push_cast; ring
  · push_cast; positivity
  · push_cast; exact hden_zero
  · intro d' hd'
    have hd'_pos : (0 : ℝ) < (d' : ℝ) := Nat.cast_pos.mpr (by omega)
    have hextra : 0 < 8 * (1 : ℝ) ^ 2 * (1 / (d' : ℝ)) * β := by positivity
    rw [hΔ_sq]; push_cast
    rw [show 8 * (1 : ℝ) ^ 2 * (1 / (1 : ℝ) + 1 / (d' : ℝ)) * β =
        8 * β + 8 * (1 : ℝ) ^ 2 * (1 / (d' : ℝ)) * β by ring]
    linarith
  · rw [hd_zero]; exact ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
  · intro hfeas
    have hdelay := (isFeasibleQCD_iff.mp hfeas).2 2
      (by rw [hd_zero]; exact Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    rw [hd_zero, add_zero] at hdelay
    have hset : {ω : ℕ → ℝ | ((2 : ℕ) : WithTop ℕ) ≤
        glrUnknownPrePostStoppingTime X 1 (1 / 2) ω} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [glrUnknownPrePostStoppingTime_def, nat_le_thresholdStoppingTime_iff]
      intro n hn; rw [Finset.mem_Icc] at hn
      have hn1 : n = 1 := by omega
      subst hn1
      rw [glrUnknownPrePostStat_eq X zero_lt_one le_rfl ω]
      refine lt_of_le_of_lt (Finset.sup'_le _ _ fun k hk ↦ ?_)
        (betaGLRUnknownPrePost_pos le_rfl (by norm_num) (by norm_num))
      rw [Finset.mem_Icc] at hk
      have hk1 : k = 1 := by omega
      subst hk1
      simp
    have hprob2 : IsProbabilityMeasure (Pν 2) :=
      (isChangePointSeq_iff.mp (hpost 2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))).1
    rw [hset, measureReal_def, measure_univ, ENNReal.toReal_one] at hdelay
    norm_num at hdelay

end NonVacuityWitness

end Papers.arxiv_2501_10974
