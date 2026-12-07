module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Narayan Ravi, Ilan Shomorony,
   "Fundamental Limits of Non-Adaptive Group Testing with Markovian Correlation",
   arXiv:2501.12588 (v3), https://arxiv.org/abs/2501.12588. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12588.FalsePositiveBound

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Limits and Rate Optimization (`arXiv:2501.12588v3`)

Formalization of the binary Kullback--Leibler quadratic lower bound, the asymptotic parameter
limits of Lemma 2, the `1/k` threshold divergence witness, and the
optimization of `\nu \mapsto -\nu \log (1 - e^{-\nu})` at `\nu = \ln 2` from Aditya Narayan Ravi
and Ilan Shomorony, *"Fundamental Limits of Non-Adaptive Group Testing with Markovian Correlation"*
(`arXiv:2501.12588v3`, Section IV-B and Appendix B).

## Main declarations

- **Binary KL quadratic lower bound**: `binaryKLDiv_sub_mul_ge`.
- **Lemma 2 parameter definitions and asymptotic limits**: `lemma2P1`, `lemma2P1_def`,
  `lemma2P2`, `lemma2P2_def`, `lemma2R`, `lemma2R_def`, `paperErrorUpperBound`,
  `paperErrorUpperBound_def`, `tendsto_lemma2P1_pos_and_lt_one`,
  `tendsto_inv_mul_lemma2P1_lemma2P2_logb`, `tendsto_lemma2R`, `tendsto_paperErrorUpperBound`,
  `exists_eps_tendsto_paperErrorUpperBound`, `tendsto_atTop_paperErrorUpperBound_of_lt`,
  `lemma2_threshold_omits_inv_k_counterexample`.
- **Rate optimization at `\nu = \ln 2`**: `neg_mul_log_one_sub_exp_neg_le`,
  `neg_mul_log_one_sub_exp_neg_log_two`.

## Source correspondence

- **Appendix B (`Appendix/testlowerbound.tex`)**:
  - Quadratic binary-KL lower bound `D(p(1 - \varepsilon) \| p) \ge p \varepsilon^2 / 2`:
    `binaryKLDiv_sub_mul_ge`.
  - Parameter definitions `p_1 = \nu C / (n \tilde{q})`, `p_2 = 1 - 1/n`, `r_n`, and the
    union-bound error expression: `lemma2P1`, `lemma2P2`, `lemma2R`,
    `paperErrorUpperBound`.
  - First asymptotic limit `(p \log_2 n)^{-1} \to (k' + (k - k') / C) / \nu`:
    `tendsto_inv_mul_lemma2P1_lemma2P2_logb`.
  - Second asymptotic limit `r_n \to 1 - e^{-\nu}` and `\log r_n \to \log(1 - e^{-\nu})`:
    `tendsto_lemma2R`.
  - Vanishing of the error upper bound:
    `tendsto_paperErrorUpperBound`, `exists_eps_tendsto_paperErrorUpperBound`.
  - Divergence below the `testlowerbound.tex:77` threshold and counterexample to the literal
    `proof.tex:325` / `testlowerbound.tex:150` formulas missing the `1/k` factor when `k < 1`:
    `tendsto_atTop_paperErrorUpperBound_of_lt`, `lemma2_threshold_omits_inv_k_counterexample`.
- **Section IV-B (`Proof_of_thm_1/proof.tex`)**:
  - Maximization of `-\nu \log(1 - e^{-\nu})` at `\nu = \ln 2`:
    `neg_mul_log_one_sub_exp_neg_le`, `neg_mul_log_one_sub_exp_neg_log_two`.

## Formalization notes

- **Lemma 2 rate threshold (`Proof_of_thm_1/proof.tex:325` and `Appendix/testlowerbound.tex:150`)**:
  `Appendix/testlowerbound.tex:77` derives the asymptotic threshold
  `(k' + (k - k') / C) / (k (-\nu \log(1 - e^{-\nu})))`, which equals
  `(\beta + (1 - \beta) / C) / (-\nu \log(1 - e^{-\nu}))` since `k' = \beta k`. However,
  second term (`+(k' - k) / (C \nu \log(1 - e^{-\nu}))`), and `Appendix/testlowerbound.tex:150`
  both omits `1/k` and reverses the numerator sign (`+(k - k') / (...)`). Whenever `k < 1`
  (e.g., `k' = 1/4, \beta = 1/2, C = 2, \nu = \ln 2, \tau = (11 / 16) / \ln 2`), rates satisfying
  the literal `proof.tex:325` and `testlowerbound.tex:150` inequalities violate the true threshold
  and make `paperErrorUpperBound` diverge to `+\infty` for every `\varepsilon \in (0, 1)`
  (`lemma2_threshold_omits_inv_k_counterexample`). `tendsto_paperErrorUpperBound` and
  `exists_eps_tendsto_paperErrorUpperBound` therefore formalize the repaired threshold from
  `Appendix/testlowerbound.tex:77`. (See `SinglePhaseCounterexample.lean` for the single-phase
  `p_2 = 1 - 1/n` asymptotic disproof of `\label{lem:finaltestbound}`.)
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2501_12588

/-! ### Binary KL quadratic lower bound -/

section BinaryKLQuadraticBound

private lemma hasDerivAt_binaryKLDiv_mul_one_sub {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s : ℝ ↦ InformationTheory.binaryKLDiv (p * (1 - s)) p)
      (p * (-Real.log (1 - t) + Real.log ((1 - p * (1 - t)) / (1 - p)))) t := by
  have hu : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
  have hlog1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((1 - t)⁻¹ * (-1)) t :=
    (Real.hasDerivAt_log h1t).comp t hu
  have hterm1 :
      HasDerivAt (fun s : ℝ ↦ p * (1 - s) * Real.log (1 - s))
        ((p * (-1)) * Real.log (1 - t) + p * (1 - t) * ((1 - t)⁻¹ * (-1))) t :=
    (hu.const_mul p).mul hlog1
  have hv : HasDerivAt (fun s : ℝ ↦ 1 - p * (1 - s)) p t := by
    convert (hu.const_mul p).const_sub (1 : ℝ) using 1
    ring
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hw : HasDerivAt (fun s : ℝ ↦ (1 - p * (1 - s)) / (1 - p)) (p / (1 - p)) t :=
    hv.div_const (1 - p)
  have hw0 : (1 - p * (1 - t)) / (1 - p) ≠ 0 := by
    have hnum : 0 < 1 - p * (1 - t) := by nlinarith
    exact (div_pos hnum (sub_pos.mpr hp1)).ne'
  have hlog2 :
      HasDerivAt (fun s : ℝ ↦ Real.log ((1 - p * (1 - s)) / (1 - p)))
        (((1 - p * (1 - t)) / (1 - p))⁻¹ * (p / (1 - p))) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_log hw0).comp t hw
  have hterm2 :
      HasDerivAt (fun s : ℝ ↦ (1 - p * (1 - s)) * Real.log ((1 - p * (1 - s)) / (1 - p)))
        (p * Real.log ((1 - p * (1 - t)) / (1 - p)) +
          (1 - p * (1 - t)) * (((1 - p * (1 - t)) / (1 - p))⁻¹ * (p / (1 - p)))) t :=
    hv.mul hlog2
  have hsum := hterm1.add hterm2
  have hderiv_eq :
      ((p * (-1)) * Real.log (1 - t) + p * (1 - t) * ((1 - t)⁻¹ * (-1))) +
        (p * Real.log ((1 - p * (1 - t)) / (1 - p)) +
          (1 - p * (1 - t)) * (((1 - p * (1 - t)) / (1 - p))⁻¹ * (p / (1 - p)))) =
      p * (-Real.log (1 - t) + Real.log ((1 - p * (1 - t)) / (1 - p))) := by
    have h1t_cancel : (1 - t) * (1 - t)⁻¹ = 1 := mul_inv_cancel₀ h1t
    have hw_cancel :
        (1 - p * (1 - t)) * (((1 - p * (1 - t)) / (1 - p))⁻¹ * (p / (1 - p))) = p := by
      have hnum_ne : 1 - p * (1 - t) ≠ 0 := by nlinarith
      field_simp [hnum_ne, h1p]
    linear_combination -p * h1t_cancel + hw_cancel
  rw [hderiv_eq] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht0 ht1] with s _
  dsimp only [Pi.add_apply]
  rw [InformationTheory.binaryKLDiv_def, mul_div_cancel_left₀ _ hp0.ne']

/-- **Binary KL quadratic lower bound (`\label{eq:KLinequalityxy}`, Appendix B)**: for all
`p ∈ (0, 1)` and `ε ∈ [0, 1]`, `p * ε ^ 2 / 2 ≤ binaryKLDiv (p * (1 - ε)) p`. -/
theorem binaryKLDiv_sub_mul_ge {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    p * ε ^ 2 / 2 ≤ InformationTheory.binaryKLDiv (p * (1 - ε)) p := by
  let g : ℝ → ℝ := fun t ↦ InformationTheory.binaryKLDiv (p * (1 - t)) p - p * t ^ 2 / 2
  have hcont_kl :
      ContinuousOn (fun t : ℝ ↦ InformationTheory.binaryKLDiv (p * (1 - t)) p) (Set.Icc 0 1) :=
    InformationTheory.continuousOn_binaryKLDiv_prod.comp
      ((continuous_const.mul (continuous_const.sub continuous_id)).prodMk
        continuous_const).continuousOn
      fun _ _ ↦ ⟨Set.mem_univ _, hp0, hp1⟩
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    hcont_kl.sub (((continuous_const.mul (continuous_pow 2)).div_const 2).continuousOn)
  have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivAt g (p * (-Real.log (1 - t) + Real.log ((1 - p * (1 - t)) / (1 - p)) - t)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hsq : HasDerivAt (fun s : ℝ ↦ p * s ^ 2 / 2) (p * t) t := by
      have h1 := ((hasDerivAt_pow 2 t).const_mul p).div_const 2
      convert h1 using 1
      ring
    convert (hasDerivAt_binaryKLDiv_mul_one_sub hp0 hp1 ht.1 ht.2).sub hsq using 1
    ring
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hderiv t ht).deriv]
    rw [interior_Icc] at ht
    have hlog1 : t ≤ -Real.log (1 - t) := by
      have hle : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      have hlog := Real.log_le_log (sub_pos.mpr ht.2) hle
      rw [Real.log_exp] at hlog
      linarith
    have hlog2 : 0 ≤ Real.log ((1 - p * (1 - t)) / (1 - p)) := by
      refine Real.log_nonneg ((one_le_div (sub_pos.mpr hp1)).mpr ?_)
      nlinarith [ht.1]
    exact mul_nonneg hp0.le (by linarith)
  have hge := hmono ⟨le_rfl, zero_le_one⟩ ⟨hε0, hε1⟩ hε0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hge
  dsimp only [g] at hge
  linarith

end BinaryKLQuadraticBound

/-! ### Lemma 2 parameter definitions and asymptotic limits -/

section Lemma2Asymptotics

/-- Coarse block selection probability `p_1(n) = \nu C / (n \tilde{q}_n)` from Lemma 2. -/
def lemma2P1 (k' : ℝ) (β : unitInterval) (C : ℕ) (ν : ℝ) (n : ℕ) : ℝ :=
  ν * (C : ℝ) /
    ((n : ℝ) *
      blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C)

/-- Definitional unfolding of `lemma2P1`. -/
lemma lemma2P1_def (k' : ℝ) (β : unitInterval) (C : ℕ) (ν : ℝ) (n : ℕ) :
    lemma2P1 k' β C ν n =
      ν * (C : ℝ) /
        ((n : ℝ) *
          blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C) := by
  rfl

/-- Fine item selection probability `p_2(n) = 1 - 1 / n` from Lemma 2. -/
def lemma2P2 (n : ℕ) : ℝ := 1 - 1 / (n : ℝ)

/-- Definitional unfolding of `lemma2P2`. -/
lemma lemma2P2_def (n : ℕ) : lemma2P2 n = 1 - 1 / (n : ℝ) := by rfl

/-- Nonnegativity of `lemma2P2 n` for all `n : ℕ`. -/
lemma lemma2P2_nonneg (n : ℕ) : 0 ≤ lemma2P2 n := by
  rw [lemma2P2_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdiv : 1 / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hn1
    linarith

/-- Upper bound `lemma2P2 n ≤ 1` for all `n : ℕ`. -/
lemma lemma2P2_le_one (n : ℕ) : lemma2P2 n ≤ 1 := by
  rw [lemma2P2_def]
  have hnonneg : 0 ≤ 1 / (n : ℝ) := by positivity
  linarith

/-- Strict positivity `0 < lemma2P2 n` when `1 < n`. -/
lemma lemma2P2_pos_of_lt {n : ℕ} (hn : 1 < n) : 0 < lemma2P2 n := by
  rw [lemma2P2_def]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiv : 1 / (n : ℝ) < 1 := (div_lt_one (by linarith)).mpr hn1
  linarith

/-- Strict upper bound `lemma2P2 n < 1` when `0 < n`. -/
lemma lemma2P2_lt_one_of_pos {n : ℕ} (hn : 0 < n) : lemma2P2 n < 1 := by
  rw [lemma2P2_def]
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiv : 0 < 1 / (n : ℝ) := div_pos one_pos hn0
  linarith

/-- Asymptotic convergence `lemma2P2 n → 1` as `n → ∞`. -/
theorem tendsto_lemma2P2_atTop : Tendsto lemma2P2 atTop (nhds 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hinv
  rw [sub_zero] at hsub
  have hP2_eq : lemma2P2 = fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ) := funext lemma2P2_def
  rwa [hP2_eq]

/-- Single-test conditional COMP false-positive base `r_n` from Section IV-B and Appendix B
(`testlowerbound.tex`). -/
def lemma2R (k' : ℝ) (β : unitInterval) (C : ℕ) (ν : ℝ) (n : ℕ) : ℝ :=
  (1 - (1 - lemma2P1 k' β C ν n) ^
      (blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C *
        ((n : ℝ) / (C : ℝ) - 1)) *
    (1 - lemma2P2 n) ^ (markovStationaryQ (markovAlpha k' n) β * ((C : ℝ) - 1))) /
  (1 - markovStationaryQ (markovAlpha k' n) β)

/-- Definitional unfolding of `lemma2R`. -/
lemma lemma2R_def (k' : ℝ) (β : unitInterval) (C : ℕ) (ν : ℝ) (n : ℕ) :
    lemma2R k' β C ν n =
      (1 - (1 - lemma2P1 k' β C ν n) ^
          (blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C *
            ((n : ℝ) / (C : ℝ) - 1)) *
        (1 - lemma2P2 n) ^ (markovStationaryQ (markovAlpha k' n) β * ((C : ℝ) - 1))) /
      (1 - markovStationaryQ (markovAlpha k' n) β) := by rfl

/-- Union-bound error upper bound expression
`(k \log_2 n) e^{-T D(p(1-\varepsilon) \| p)} + n r_n^{p(1-\varepsilon) T}` from Lemma 2. -/
def paperErrorUpperBound (k' : ℝ) (β : unitInterval) (C : ℕ) (ν ε τ : ℝ) (n : ℕ) : ℝ :=
  let p := lemma2P1 k' β C ν n * lemma2P2 n
  let T := τ * ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n)
  ((k' / (β : ℝ)) * Real.logb 2 n) *
      Real.exp (-T * InformationTheory.binaryKLDiv (p * (1 - ε)) p) +
    (n : ℝ) * (lemma2R k' β C ν n) ^ (p * (1 - ε) * T)

/-- Definitional unfolding of `paperErrorUpperBound`. -/
lemma paperErrorUpperBound_def (k' : ℝ) (β : unitInterval) (C : ℕ) (ν ε τ : ℝ) (n : ℕ) :
    paperErrorUpperBound k' β C ν ε τ n =
      let p := lemma2P1 k' β C ν n * lemma2P2 n
      let T := τ * ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n)
      ((k' / (β : ℝ)) * Real.logb 2 n) *
          Real.exp (-T * InformationTheory.binaryKLDiv (p * (1 - ε)) p) +
        (n : ℝ) * (lemma2R k' β C ν n) ^ (p * (1 - ε) * T) := by rfl

private lemma one_sub_pow_eq (x : ℝ) (n : ℕ) :
    1 - x ^ n = (1 - x) * ∑ i ∈ Finset.range n, x ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ']
    ring

private lemma tendsto_mul_blockInfectionProb_div_logb {k' : ℝ} (hk' : 0 < k')
    {β : unitInterval} (hβ : 0 < (β : ℝ)) {C : ℕ} (hC : 0 < C) :
    Tendsto
      (fun n : ℕ ↦
        ((n : ℝ) *
          blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C) /
        ((C : ℝ) * Real.logb 2 n))
      atTop (nhds (k' + (k' / (β : ℝ) - k') / (C : ℝ))) := by
  have hC0 : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have hα0 : Tendsto (markovAlpha k') atTop (nhds 0) := tendsto_markovAlpha_atTop k'
  have h1α : Tendsto (fun n : ℕ ↦ 1 - markovAlpha k' n) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hα0
  have hsum_lim :
      Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (C - 1), (1 - markovAlpha k' n) ^ i)
        atTop (nhds ((C - 1 : ℕ) : ℝ)) := by
    induction (C - 1) with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      rw [Nat.cast_succ]
      exact ih.add (by simpa using h1α.pow m)
  have hterm1 :
      Tendsto
        (fun n : ℕ ↦ (k' / (C : ℝ)) * ∑ i ∈ Finset.range (C - 1), (1 - markovAlpha k' n) ^ i)
        atTop (nhds ((k' / (C : ℝ)) * ((C - 1 : ℕ) : ℝ))) :=
    hsum_lim.const_mul (k' / (C : ℝ))
  have hden : Tendsto (fun n : ℕ ↦ markovAlpha k' n + (β : ℝ)) atTop (nhds (β : ℝ)) := by
    simpa using hα0.add tendsto_const_nhds
  have hterm2 :
      Tendsto
        (fun n : ℕ ↦ ((k' / (C : ℝ)) / (markovAlpha k' n + (β : ℝ))) *
          (1 - markovAlpha k' n) ^ (C - 1))
        atTop (nhds (((k' / (C : ℝ)) / (β : ℝ)) * 1)) :=
    (tendsto_const_nhds.div hden hβ.ne').mul (by simpa using h1α.pow (C - 1))
  have htot := hterm1.add hterm2
  have hlim_eq :
      (k' / (C : ℝ)) * ((C - 1 : ℕ) : ℝ) + ((k' / (C : ℝ)) / (β : ℝ)) * 1 =
        k' + (k' / (β : ℝ) - k') / (C : ℝ) := by
    rw [Nat.cast_sub hC, Nat.cast_one]
    field_simp [hC0, hβ.ne']
    ring
  rw [hlim_eq] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog : Real.logb 2 (n : ℝ) ≠ 0 :=
    (Real.logb_pos (by norm_num) (by exact_mod_cast hn)).ne'
  have hpow_expand :
      blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C =
        markovAlpha k' n * (∑ i ∈ Finset.range (C - 1), (1 - markovAlpha k' n) ^ i) +
          markovStationaryQ (markovAlpha k' n) β * (1 - markovAlpha k' n) ^ (C - 1) := by
    rw [blockInfectionProb_def]
    have h1sub :
        1 - (1 - markovAlpha k' n) ^ (C - 1) =
          markovAlpha k' n * ∑ i ∈ Finset.range (C - 1), (1 - markovAlpha k' n) ^ i := by
      simpa using one_sub_pow_eq (1 - markovAlpha k' n) (C - 1)
    linear_combination h1sub
  rw [hpow_expand, markovStationaryQ_def, markovAlpha_def]
  have hα_pos := markovAlpha_pos_of_lt hk' hn
  have hden_ne : k' * Real.logb 2 (n : ℝ) / (n : ℝ) + (β : ℝ) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (by simpa [markovAlpha_def] using hα_pos) hβ.le).ne'
  field_simp [hn0, hlog, hC0, hden_ne]

/-- **Asymptotic validity and vanishing of `p_1(n)`**: for
`0 < k'`, `0 < \beta`, `0 < C`, and `0 < \nu`, eventually `0 < lemma2P1 k' β C ν n < 1` and
`lemma2P1 k' β C ν n → 0` as `n → ∞`. -/
theorem tendsto_lemma2P1_pos_and_lt_one {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) {C : ℕ} (hC : 0 < C) {ν : ℝ} (hν : 0 < ν) :
    (∀ᶠ n : ℕ in atTop, 0 < lemma2P1 k' β C ν n ∧ lemma2P1 k' β C ν n < 1) ∧
      Tendsto (lemma2P1 k' β C ν) atTop (nhds 0) := by
  have hC0 : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hlim_pos : 0 < k' + (k' / (β : ℝ) - k') / (C : ℝ) := by
    have hk_ge : k' ≤ k' / (β : ℝ) := (le_div_iff₀ hβ).mpr (mul_le_of_le_one_right hk'.le β.2.2)
    have h2 : 0 ≤ (k' / (β : ℝ) - k') / (C : ℝ) := div_nonneg (sub_nonneg.mpr hk_ge) hC_pos.le
    linarith
  have hlogb_atTop : Tendsto (fun n : ℕ ↦ (C : ℝ) * Real.logb 2 (n : ℝ)) atTop atTop := by
    have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ ↦ ((C : ℝ) / Real.log 2) * Real.log (n : ℝ)) atTop atTop :=
      hlog_atTop.const_mul_atTop (div_pos hC_pos (Real.log_pos (by norm_num)))
    refine h1.congr fun n ↦ ?_
    rw [Real.logb]; ring
  have hden_atTop :
      Tendsto
        (fun n : ℕ ↦
          (n : ℝ) *
            blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C)
        atTop atTop := by
    have hprod :=
      (tendsto_mul_blockInfectionProb_div_logb hk' hβ hC).pos_mul_atTop hlim_pos hlogb_atTop
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hlog_ne : Real.logb 2 (n : ℝ) ≠ 0 :=
      (Real.logb_pos (by norm_num) (by exact_mod_cast hn)).ne'
    field_simp [hC0, hlog_ne]
  have hp1_tendsto : Tendsto (lemma2P1 k' β C ν) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden_atTop
  refine ⟨?_, hp1_tendsto⟩
  filter_upwards [hp1_tendsto (Iio_mem_nhds zero_lt_one),
    eventually_gt_atTop 1, markovAlpha_lt_one_eventually k'] with n hlt1 hn hα1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα0 : 0 ≤ markovAlpha k' n := markovAlpha_nonneg hk'.le n
  have hq0 : 0 < markovStationaryQ (markovAlpha k' n) β :=
    markovStationaryQ_pos (markovAlpha_pos_of_lt hk' hn) hβ.le
  have hq1 : markovStationaryQ (markovAlpha k' n) β < 1 := markovStationaryQ_lt_one hα0 hβ
  have hqc_pos :
      0 < blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C :=
    blockInfectionProb_pos hq0.le hq1 hα0 hα1.le (Or.inl hq0)
  refine ⟨?_, hlt1⟩
  rw [lemma2P1_def]
  exact div_pos (mul_pos hν hC_pos) (mul_pos hn_pos hqc_pos)

/-- **First asymptotic limit (`\label{eq:first}`, Appendix B)**: for `0 < k'`, `0 < \beta`,
`0 < C`, and `0 < \nu`, `(p_n \log_2 n)^{-1} \to (k' + (k'/\beta - k') / C) / \nu` as
`n → ∞`. -/
theorem tendsto_inv_mul_lemma2P1_lemma2P2_logb {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) {C : ℕ} (hC : 0 < C) {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun n : ℕ ↦ 1 / (lemma2P1 k' β C ν n * lemma2P2 n * Real.logb 2 n))
      atTop (nhds ((k' + (k' / (β : ℝ) - k') / (C : ℝ)) / ν)) := by
  have hC0 : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have hpref : Tendsto (fun n : ℕ ↦ 1 / (ν * lemma2P2 n)) atTop (nhds (1 / ν)) := by
    have hden : Tendsto (fun n : ℕ ↦ ν * lemma2P2 n) atTop (nhds ν) := by
      simpa using tendsto_lemma2P2_atTop.const_mul ν
    exact tendsto_const_nhds.div hden hν.ne'
  have hprod := hpref.mul (tendsto_mul_blockInfectionProb_div_logb hk' hβ hC)
  rw [one_div_mul_eq_div] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_lemma2P1_pos_and_lt_one hk' hβ hC hν).1] with n hn hp1
  have hp2_ne : lemma2P2 n ≠ 0 := (lemma2P2_pos_of_lt hn).ne'
  have hlog_ne : Real.logb 2 (n : ℝ) ≠ 0 :=
    (Real.logb_pos (by norm_num) (by exact_mod_cast hn)).ne'
  have hp1_ne : lemma2P1 k' β C ν n ≠ 0 := hp1.1.ne'
  rw [lemma2P1_def] at hp1_ne ⊢
  have hqc_ne :
      blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C ≠ 0 := by
    intro h0; simp [h0] at hp1_ne
  field_simp [hν.ne', hp2_ne, hlog_ne, hC0, hqc_ne]

private lemma tendsto_log_one_sub_div_neg :
    Tendsto (fun x : ℝ ↦ Real.log (1 - x) / (-x)) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1) 0 := by
    have hu : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
    have hc : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((1 - (0 : ℝ))⁻¹ * (-1)) 0 :=
      (Real.hasDerivAt_log (by norm_num : (1 - (0 : ℝ)) ≠ 0)).comp 0 hu
    convert hc using 1
    norm_num
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).neg
  simp only [neg_neg] at hsl
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  rw [slope_def_field]
  simp only [sub_zero, Real.log_one]
  field_simp [hx0]

private lemma tendsto_log_sq_div_atTop :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (nhds 0) := by
  have hbase : Tendsto (fun y : ℝ ↦ 4 * (Real.log y / y) ^ 2) atTop (nhds 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.pow 2).const_mul (4 : ℝ)
  have hcomp := hbase.comp Real.tendsto_sqrt_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_def]
  have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]
    ring
  rw [hlog_sq, div_pow, Real.sq_sqrt hx.le]
  ring

/-- **Second asymptotic limit (`\label{eq:secondlimit}`, Appendix B)**: for `0 < k'`, `0 < \beta`,
`0 < C`, and `0 < \nu`, `r_n \to 1 - e^{-\nu}` and `\log r_n \to \log(1 - e^{-\nu})` as
`n → ∞`. -/
theorem tendsto_lemma2R {k' : ℝ} (hk' : 0 < k') {β : unitInterval} (hβ : 0 < (β : ℝ))
    {C : ℕ} (hC : 0 < C) {ν : ℝ} (hν : 0 < ν) :
    Tendsto (lemma2R k' β C ν) atTop (nhds (1 - Real.exp (-ν))) ∧
      Tendsto (fun n : ℕ ↦ Real.log (lemma2R k' β C ν n)) atTop
        (nhds (Real.log (1 - Real.exp (-ν)))) := by
  have hC0 : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  obtain ⟨hp1_bounds, hp1_lim⟩ := tendsto_lemma2P1_pos_and_lt_one hk' hβ hC hν
  have hp1_nhdsWithin : Tendsto (lemma2P1 k' β C ν) atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp1_lim, hp1_bounds.mono fun _ h ↦ h.1.ne'⟩
  have hlog_ratio :
      Tendsto (fun n : ℕ ↦ Real.log (1 - lemma2P1 k' β C ν n) / (-lemma2P1 k' β C ν n))
        atTop (nhds 1) :=
    tendsto_log_one_sub_div_neg.comp hp1_nhdsWithin
  have hexp1_coeff :
      Tendsto
        (fun n : ℕ ↦
          blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C *
            ((n : ℝ) / (C : ℝ) - 1) * lemma2P1 k' β C ν n)
        atTop (nhds ν) := by
    have h1 : Tendsto (fun n : ℕ ↦ ν * (1 - (C : ℝ) / (n : ℝ))) atTop (nhds (ν * (1 - 0))) := by
      have hdiv0 : Tendsto (fun n : ℕ ↦ (C : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact (tendsto_const_nhds.sub hdiv0).const_mul ν
    rw [sub_zero, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 1, hp1_bounds] with n hn hp1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp1_ne : lemma2P1 k' β C ν n ≠ 0 := hp1.1.ne'
    rw [lemma2P1_def] at hp1_ne ⊢
    have hqc_ne :
        blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C ≠ 0 := by
      intro h0; simp [h0] at hp1_ne
    field_simp [hn0, hC0, hqc_ne]
  have hpow1_lim :
      Tendsto
        (fun n : ℕ ↦
          (1 - lemma2P1 k' β C ν n) ^
            (blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C *
              ((n : ℝ) / (C : ℝ) - 1)))
        atTop (nhds (Real.exp (-ν))) := by
    have hexp_lim :
        Tendsto
          (fun n : ℕ ↦
            Real.exp
              (-(blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C *
                  ((n : ℝ) / (C : ℝ) - 1) * lemma2P1 k' β C ν n) *
                (Real.log (1 - lemma2P1 k' β C ν n) / (-lemma2P1 k' β C ν n))))
          atTop (nhds (Real.exp (-ν * 1))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (hexp1_coeff.neg.mul hlog_ratio)
    rw [neg_mul, mul_one] at hexp_lim
    refine hexp_lim.congr' ?_
    filter_upwards [hp1_bounds] with n hp1
    have h1p1_pos : 0 < 1 - lemma2P1 k' β C ν n := sub_pos.mpr hp1.2
    rw [Real.rpow_def_of_pos h1p1_pos]
    congr 1
    field_simp [hp1.1.ne']
  have hq_log_lim :
      Tendsto (fun n : ℕ ↦ markovStationaryQ (markovAlpha k' n) β * Real.log (n : ℝ))
        atTop (nhds 0) := by
    have hub :
        Tendsto
          (fun n : ℕ ↦ (k' / ((β : ℝ) * Real.log 2)) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)))
          atTop (nhds 0) := by
      simpa using
        (tendsto_log_sq_div_atTop.comp tendsto_natCast_atTop_atTop).const_mul
          (k' / ((β : ℝ) * Real.log 2))
    refine squeeze_zero' ?_ ?_ hub
    · filter_upwards [eventually_gt_atTop 1] with n hn
      exact mul_nonneg (markovStationaryQ_nonneg (markovAlpha_nonneg hk'.le n) hβ.le)
        (Real.log_nonneg (by exact_mod_cast hn.le))
    · filter_upwards [eventually_gt_atTop 1] with n hn
      have hα0 := markovAlpha_nonneg hk'.le n
      have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn.le)
      have hq_le : markovStationaryQ (markovAlpha k' n) β ≤ markovAlpha k' n / (β : ℝ) := by
        rw [markovStationaryQ_def]
        exact div_le_div_of_nonneg_left hα0 hβ (by linarith)
      calc
        markovStationaryQ (markovAlpha k' n) β * Real.log (n : ℝ)
          ≤ (markovAlpha k' n / (β : ℝ)) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right hq_le hlog0
        _ = (k' / ((β : ℝ) * Real.log 2)) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by
            rw [markovAlpha_def, Real.logb]; ring
  have hpow2_lim :
      Tendsto
        (fun n : ℕ ↦
          (1 - lemma2P2 n) ^ (markovStationaryQ (markovAlpha k' n) β * ((C : ℝ) - 1)))
        atTop (nhds 1) := by
    have hexp_lim :
        Tendsto
          (fun n : ℕ ↦
            Real.exp
              (-(((C : ℝ) - 1) *
                (markovStationaryQ (markovAlpha k' n) β * Real.log (n : ℝ)))))
          atTop (nhds (Real.exp (-(((C : ℝ) - 1) * 0)))) :=
      Real.continuous_exp.continuousAt.tendsto.comp
        ((hq_log_lim.const_mul ((C : ℝ) - 1)).neg)
    simp only [mul_zero, neg_zero, Real.exp_zero] at hexp_lim
    refine hexp_lim.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1p2 : 1 - lemma2P2 n = (n : ℝ)⁻¹ := by rw [lemma2P2_def]; ring
    rw [h1p2, Real.rpow_def_of_pos (inv_pos.mpr hn_pos), Real.log_inv]
    congr 1; ring
  have hden_lim :
      Tendsto (fun n : ℕ ↦ 1 - markovStationaryQ (markovAlpha k' n) β) atTop (nhds 1) := by
    have hq0 : Tendsto (fun n : ℕ ↦ markovStationaryQ (markovAlpha k' n) β) atTop (nhds 0) := by
      simp_rw [markovStationaryQ_def]
      have h := (tendsto_markovAlpha_atTop k').div
        ((tendsto_markovAlpha_atTop k').add tendsto_const_nhds)
        (by simp [hβ.ne'] : (0 : ℝ) + (β : ℝ) ≠ 0)
      rwa [zero_div] at h
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hq0
    rwa [sub_zero] at h1
  have hR_lim : Tendsto (lemma2R k' β C ν) atTop (nhds (1 - Real.exp (-ν))) := by
    have hnum := (tendsto_const_nhds (x := (1 : ℝ))).sub (hpow1_lim.mul hpow2_lim)
    have hdiv := hnum.div hden_lim one_ne_zero
    rw [mul_one, div_one] at hdiv
    have hR_eq : lemma2R k' β C ν = _ := funext fun n ↦ lemma2R_def k' β C ν n
    rwa [hR_eq]
  refine ⟨hR_lim, ?_⟩
  have hlim_pos : 0 < 1 - Real.exp (-ν) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hν))
  exact (Real.continuousAt_log hlim_pos.ne').tendsto.comp hR_lim

private lemma lemma2_denom_pos_bounds {β : unitInterval} (hβ : 0 < (β : ℝ))
    {C : ℕ} (hC : 0 < C) {ν : ℝ} (hν : 0 < ν) :
    (0 : ℝ) < (C : ℝ) ∧ 0 < Real.log 2 ∧ 0 < 1 - Real.exp (-ν) ∧
      0 < -ν * Real.log (1 - Real.exp (-ν)) ∧ 0 < (β : ℝ) + (1 - (β : ℝ)) / (C : ℝ) := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1mexp_pos : 0 < 1 - Real.exp (-ν) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hν))
  have hneg_log_pos : 0 < -ν * Real.log (1 - Real.exp (-ν)) :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr hν)
      (Real.log_neg h1mexp_pos (sub_lt_self 1 (Real.exp_pos (-ν))))
  have hβC_pos : 0 < (β : ℝ) + (1 - (β : ℝ)) / (C : ℝ) := by
    have h1β : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr β.2.2; positivity
  exact ⟨hC_pos, hlog2_pos, h1mexp_pos, hneg_log_pos, hβC_pos⟩

/-- **Lemma 2 (`\label{lem:finaltestbound}`, Appendix B)**: for `0 < k'`, `0 < \beta`, `0 < C`,
`0 < \nu`, `\varepsilon \in (0, 1)`, and any testing rate `\tau` above the threshold
`(\ln 2 \cdot (\beta + (1 - \beta)/C)) / ((1 - \varepsilon)(-\nu \ln(1 - e^{-\nu})))`, the
union-bound error expression `paperErrorUpperBound k' β C ν ε τ n` tends to `0` as `n → ∞`. -/
theorem tendsto_paperErrorUpperBound {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) {C : ℕ} (hC : 0 < C) {ν ε τ : ℝ} (hν : 0 < ν)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hτ : (Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ))) /
      ((1 - ε) * (-ν * Real.log (1 - Real.exp (-ν)))) < τ) :
    Tendsto (paperErrorUpperBound k' β C ν ε τ) atTop (nhds 0) := by
  obtain ⟨hC_pos, hlog2_pos, h1mexp_pos, hneg_log_pos, hβC_pos⟩ :=
    lemma2_denom_pos_bounds hβ hC hν
  have hthresh_pos :
      0 < (Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ))) /
        ((1 - ε) * (-ν * Real.log (1 - Real.exp (-ν)))) :=
    div_pos (mul_pos hlog2_pos hβC_pos) (mul_pos (sub_pos.mpr hε1) hneg_log_pos)
  have hτ_pos : 0 < τ := hthresh_pos.trans hτ
  have hL_pos : 0 < k' + (k' / (β : ℝ) - k') / (C : ℝ) := by
    have hk_ge : k' ≤ k' / (β : ℝ) := (le_div_iff₀ hβ).mpr (mul_le_of_le_one_right hk'.le β.2.2)
    have h2 : 0 ≤ (k' / (β : ℝ) - k') / (C : ℝ) := div_nonneg (sub_nonneg.mpr hk_ge) hC_pos.le
    linarith
  have hplogb_lim :
      Tendsto (fun n : ℕ ↦ lemma2P1 k' β C ν n * lemma2P2 n * Real.logb 2 n)
        atTop (nhds (ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ)))) := by
    have hinv := tendsto_inv_mul_lemma2P1_lemma2P2_logb hk' hβ hC hν
    have hinv2 := hinv.inv₀ (div_pos hL_pos hν).ne'
    simpa [one_div, inv_div] using hinv2
  have hplogb_pos : 0 < ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ)) := div_pos hν hL_pos
  -- First term tends to 0 via the quadratic binary KL lower bound
  have hfirst_lim :
      Tendsto
        (fun n : ℕ ↦
          let p := lemma2P1 k' β C ν n * lemma2P2 n
          let T := τ * ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n)
          ((k' / (β : ℝ)) * Real.logb 2 n) *
            Real.exp (-T * InformationTheory.binaryKLDiv (p * (1 - ε)) p))
        atTop (nhds 0) := by
    set c : ℝ :=
      (τ * (k' / (β : ℝ)) * ε ^ 2 / (2 * Real.log 2)) *
        (ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ)))
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have hconst_lim :
        Tendsto
          (fun n : ℕ ↦
            (k' / ((β : ℝ) * Real.log 2)) * (Real.log (n : ℝ) / (n : ℝ) ^ (c / 2)))
          atTop (nhds 0) := by
      simpa using
        ((isLittleO_log_rpow_atTop (by positivity : 0 < c / 2)).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop).const_mul (k' / ((β : ℝ) * Real.log 2))
    refine squeeze_zero' ?_ ?_ hconst_lim
    · filter_upwards [eventually_gt_atTop 1] with n hn
      dsimp only
      exact mul_nonneg (mul_nonneg (div_nonneg hk'.le hβ.le)
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn.le))) (Real.exp_pos _).le
    · filter_upwards [eventually_gt_atTop 1,
        (tendsto_lemma2P1_pos_and_lt_one hk' hβ hC hν).1,
        hplogb_lim (Ioi_mem_nhds (half_lt_self hplogb_pos))] with n hn hp1 hplogb_gt
      dsimp only
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
      have hp2_pos : 0 < lemma2P2 n := lemma2P2_pos_of_lt hn
      have hp2_lt1 : lemma2P2 n < 1 := lemma2P2_lt_one_of_pos (by omega)
      set p : ℝ := lemma2P1 k' β C ν n * lemma2P2 n
      have hp_pos : 0 < p := mul_pos hp1.1 hp2_pos
      have hp_lt1 : p < 1 := by nlinarith [hp1.2, hp2_lt1]
      set T : ℝ := τ * ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n)
      have hT_eq : T = τ * (k' / (β : ℝ)) * (Real.logb 2 (n : ℝ)) ^ 2 := by
        dsimp only [T]; rw [markovAsymptoticQ_def]; field_simp [hn_pos.ne']
      have hT_nn : 0 ≤ T := by rw [hT_eq]; positivity
      have hkl := binaryKLDiv_sub_mul_ge hp_pos hp_lt1 hε0.le hε1.le
      have hTp_eq :
          T * (p * ε ^ 2 / 2) =
            ((τ * (k' / (β : ℝ)) * ε ^ 2 / (2 * Real.log 2)) * (p * Real.logb 2 (n : ℝ))) *
              Real.log (n : ℝ) := by
        rw [hT_eq, Real.logb]; field_simp [hlog2_pos.ne']
      have hcoeff_ge :
          c / 2 ≤ (τ * (k' / (β : ℝ)) * ε ^ 2 / (2 * Real.log 2)) * (p * Real.logb 2 (n : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hplogb_gt.le
          (by positivity : 0 ≤ τ * (k' / (β : ℝ)) * ε ^ 2 / (2 * Real.log 2))
        dsimp only [c, p] at hmul ⊢
        linarith
      have hexp_le :
          Real.exp (-T * InformationTheory.binaryKLDiv (p * (1 - ε)) p) ≤
            (n : ℝ) ^ (-(c / 2)) := by
        rw [Real.rpow_def_of_pos hn_pos]
        refine Real.exp_le_exp.mpr ?_
        have h1 : T * (p * ε ^ 2 / 2) ≤ T * InformationTheory.binaryKLDiv (p * (1 - ε)) p :=
          mul_le_mul_of_nonneg_left hkl hT_nn
        have h2 : (c / 2) * Real.log (n : ℝ) ≤ T * (p * ε ^ 2 / 2) := by
          rw [hTp_eq]
          exact mul_le_mul_of_nonneg_right hcoeff_ge hlog_pos.le
        linarith
      calc
        ((k' / (β : ℝ)) * Real.logb 2 (n : ℝ)) *
            Real.exp (-T * InformationTheory.binaryKLDiv (p * (1 - ε)) p)
          ≤ ((k' / (β : ℝ)) * Real.logb 2 (n : ℝ)) * (n : ℝ) ^ (-(c / 2)) :=
            mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (div_nonneg hk'.le hβ.le)
              (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn.le)))
        _ = (k' / ((β : ℝ) * Real.log 2)) * (Real.log (n : ℝ) / (n : ℝ) ^ (c / 2)) := by
            rw [Real.logb, Real.rpow_neg hn_pos.le, div_eq_mul_inv]; ring
  -- Second term tends to 0 since log n + p(1 - ε) T log r_n → -∞
  have hsecond_lim :
      Tendsto
        (fun n : ℕ ↦
          let p := lemma2P1 k' β C ν n * lemma2P2 n
          let T := τ * ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n)
          (n : ℝ) * (lemma2R k' β C ν n) ^ (p * (1 - ε) * T))
        atTop (nhds 0) := by
    have hlogR_lim := (tendsto_lemma2R hk' hβ hC hν).2
    let B : ℝ :=
      1 + (ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ))) *
        (τ * (k' / (β : ℝ)) * (1 - ε) * Real.log (1 - Real.exp (-ν)) / Real.log 2)
    have hB_neg : B < 0 := by
      dsimp only [B]
      have hL_alg :
          k' + (k' / (β : ℝ) - k') / (C : ℝ) =
            (k' / (β : ℝ)) * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ)) := by
        field_simp [hβ.ne', hC_pos.ne']
      have hB_simp :
          1 + (ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ))) *
              (τ * (k' / (β : ℝ)) * (1 - ε) * Real.log (1 - Real.exp (-ν)) / Real.log 2) =
            1 - τ * ((1 - ε) * (-ν * Real.log (1 - Real.exp (-ν)))) /
              (Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ))) := by
        rw [hL_alg]; field_simp [hk'.ne', hβ.ne', hβC_pos.ne', hlog2_pos.ne']; ring
      rw [hB_simp, sub_lt_zero]
      have hlt := (div_lt_iff₀ (mul_pos (sub_pos.mpr hε1) hneg_log_pos)).mp hτ
      exact (one_lt_div (mul_pos hlog2_pos hβC_pos)).mpr (by linarith)
    have hbracket_lim :
        Tendsto
          (fun n : ℕ ↦
            1 + (lemma2P1 k' β C ν n * lemma2P2 n * Real.logb 2 n) *
              (τ * (k' / (β : ℝ)) * (1 - ε) * Real.log (lemma2R k' β C ν n) / Real.log 2))
          atTop (nhds B) := by
      refine tendsto_const_nhds.add (hplogb_lim.mul ?_)
      exact ((hlogR_lim.const_mul (τ * (k' / (β : ℝ)) * (1 - ε))).div_const (Real.log 2))
    have hlogn_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hexp_atBot :
        Tendsto
          (fun n : ℕ ↦
            let p := lemma2P1 k' β C ν n * lemma2P2 n
            let T := τ * ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n)
            Real.log (n : ℝ) + p * (1 - ε) * T * Real.log (lemma2R k' β C ν n))
          atTop atBot := by
      have hmul := Tendsto.atTop_mul_neg hB_neg hlogn_atTop hbracket_lim
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with n hn
      dsimp only
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [markovAsymptoticQ_def, Real.logb]
      field_simp [hn_pos.ne', hlog2_pos.ne']
    have hexp0 := Real.tendsto_exp_atBot.comp hexp_atBot
    refine hexp0.congr' ?_
    filter_upwards [eventually_gt_atTop 1,
        (tendsto_lemma2R hk' hβ hC hν).1 (Ioi_mem_nhds (half_lt_self h1mexp_pos))] with
        n hn hR_gt
    dsimp only [Function.comp_def]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hR_pos : 0 < lemma2R k' β C ν n := (half_pos h1mexp_pos).trans hR_gt
    rw [Real.exp_add, Real.exp_log hn_pos, Real.rpow_def_of_pos hR_pos]
    congr 2
    ring
  have hsum := hfirst_lim.add hsecond_lim
  rw [add_zero] at hsum
  exact hsum

/-- Corollary of `tendsto_paperErrorUpperBound`: for any testing rate `\tau` strictly above
`(\ln 2 \cdot (\beta + (1 - \beta)/C)) / (-\nu \ln(1 - e^{-\nu}))`, there exists
`\varepsilon \in (0, 1)` such that `paperErrorUpperBound k' β C ν ε τ n → 0` as `n → ∞`. -/
theorem exists_eps_tendsto_paperErrorUpperBound {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) {C : ℕ} (hC : 0 < C) {ν τ : ℝ} (hν : 0 < ν)
    (hτ : (Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ))) /
      (-ν * Real.log (1 - Real.exp (-ν))) < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ Tendsto (paperErrorUpperBound k' β C ν ε τ) atTop (nhds 0) := by
  obtain ⟨_, hlog2_pos, _, hneg_log_pos, hβC_pos⟩ := lemma2_denom_pos_bounds hβ hC hν
  set A : ℝ :=
    (Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ))) / (-ν * Real.log (1 - Real.exp (-ν)))
  have hA_pos : 0 < A := div_pos (mul_pos hlog2_pos hβC_pos) hneg_log_pos
  have hτ_pos : 0 < τ := hA_pos.trans hτ
  let ε : ℝ := (1 - A / τ) / 2
  have hA_lt_τ : A / τ < 1 := (div_lt_one hτ_pos).mpr hτ
  have hA_div_nn : 0 ≤ A / τ := div_nonneg hA_pos.le hτ_pos.le
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  have hε1 : ε < 1 := by dsimp only [ε]; linarith
  have hτ_ε :
      (Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ))) /
        ((1 - ε) * (-ν * Real.log (1 - Real.exp (-ν)))) < τ := by
    rw [div_lt_iff₀ (mul_pos (sub_pos.mpr hε1) hneg_log_pos)]
    have hA_mul : A * (-ν * Real.log (1 - Real.exp (-ν))) =
        Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ)) :=
      div_mul_cancel₀ _ hneg_log_pos.ne'
    have h1ε_gt : A / τ < 1 - ε := by dsimp only [ε]; linarith
    have hA_lt_prod : A < τ * (1 - ε) := (div_lt_iff₀ hτ_pos).mp h1ε_gt |>.trans_eq (mul_comm _ _)
    nlinarith
  exact ⟨ε, hε0, hε1, tendsto_paperErrorUpperBound hk' hβ hC hν hε0 hε1 hτ_ε⟩

/-- **Threshold sharpness for `paperErrorUpperBound`**: for any testing rate `0 ≤ τ` strictly
below `(Real.log 2 * (β + (1 - β) / C)) / (-ν * Real.log (1 - Real.exp (-ν)))`, the error upper
bound diverges to `+∞` as `n → ∞` for every `0 ≤ ε < 1`. -/
theorem tendsto_atTop_paperErrorUpperBound_of_lt {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) {C : ℕ} (hC : 0 < C) {ν ε τ : ℝ} (hν : 0 < ν) (hε0 : 0 ≤ ε)
    (_hε1 : ε < 1) (hτ0 : 0 ≤ τ)
    (hτ : τ < (Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ))) /
      (-ν * Real.log (1 - Real.exp (-ν)))) :
    Tendsto (paperErrorUpperBound k' β C ν ε τ) atTop atTop := by
  obtain ⟨hC_pos, hlog2_pos, h1mexp_pos, hneg_log_pos, hβC_pos⟩ :=
    lemma2_denom_pos_bounds hβ hC hν
  have hL_pos : 0 < k' + (k' / (β : ℝ) - k') / (C : ℝ) := by
    have hk_ge : k' ≤ k' / (β : ℝ) := (le_div_iff₀ hβ).mpr (mul_le_of_le_one_right hk'.le β.2.2)
    have h2 : 0 ≤ (k' / (β : ℝ) - k') / (C : ℝ) := div_nonneg (sub_nonneg.mpr hk_ge) hC_pos.le
    linarith
  have hplogb_lim :
      Tendsto (fun n : ℕ ↦ lemma2P1 k' β C ν n * lemma2P2 n * Real.logb 2 n)
        atTop (nhds (ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ)))) := by
    have hinv := tendsto_inv_mul_lemma2P1_lemma2P2_logb hk' hβ hC hν
    have hinv2 := hinv.inv₀ (div_pos hL_pos hν).ne'
    simpa [one_div, inv_div] using hinv2
  have hlogR_lim := (tendsto_lemma2R hk' hβ hC hν).2
  let B : ℝ :=
    1 + (ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ))) *
      (τ * (k' / (β : ℝ)) * (1 - ε) * Real.log (1 - Real.exp (-ν)) / Real.log 2)
  have hB_pos : 0 < B := by
    dsimp only [B]
    have hL_alg :
        k' + (k' / (β : ℝ) - k') / (C : ℝ) =
          (k' / (β : ℝ)) * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ)) := by
      field_simp [hβ.ne', hC_pos.ne']
    have hB_simp :
        1 + (ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ))) *
            (τ * (k' / (β : ℝ)) * (1 - ε) * Real.log (1 - Real.exp (-ν)) / Real.log 2) =
          1 - τ * ((1 - ε) * (-ν * Real.log (1 - Real.exp (-ν)))) /
            (Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ))) := by
      rw [hL_alg]; field_simp [hk'.ne', hβ.ne', hβC_pos.ne', hlog2_pos.ne']; ring
    rw [hB_simp, sub_pos]
    have hτ_mul :
        τ * (-ν * Real.log (1 - Real.exp (-ν))) <
          Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ)) :=
      (lt_div_iff₀ hneg_log_pos).mp hτ
    have h1ε : 1 - ε ≤ 1 := by linarith
    have hprod :
        (1 - ε) * (-ν * Real.log (1 - Real.exp (-ν))) ≤
          1 * (-ν * Real.log (1 - Real.exp (-ν))) :=
      mul_le_mul_of_nonneg_right h1ε hneg_log_pos.le
    rw [one_mul] at hprod
    have hle_mul :
        τ * ((1 - ε) * (-ν * Real.log (1 - Real.exp (-ν)))) ≤
          τ * (-ν * Real.log (1 - Real.exp (-ν))) :=
      mul_le_mul_of_nonneg_left hprod hτ0
    exact (div_lt_one (mul_pos hlog2_pos hβC_pos)).mpr (hle_mul.trans_lt hτ_mul)
  have hbracket_lim :
      Tendsto
        (fun n : ℕ ↦
          1 + (lemma2P1 k' β C ν n * lemma2P2 n * Real.logb 2 n) *
            (τ * (k' / (β : ℝ)) * (1 - ε) * Real.log (lemma2R k' β C ν n) / Real.log 2))
        atTop (nhds B) :=
    tendsto_const_nhds.add
      (hplogb_lim.mul ((hlogR_lim.const_mul (τ * (k' / (β : ℝ)) * (1 - ε))).div_const
        (Real.log 2)))
  have hlogn_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp_atTop :
      Tendsto
        (fun n : ℕ ↦
          let p := lemma2P1 k' β C ν n * lemma2P2 n
          let T := τ * ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n)
          Real.log (n : ℝ) + p * (1 - ε) * T * Real.log (lemma2R k' β C ν n))
        atTop atTop := by
    have hmul := hlogn_atTop.atTop_mul_pos hB_pos hbracket_lim
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    dsimp only
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [markovAsymptoticQ_def, Real.logb]
    field_simp [hn_pos.ne', hlog2_pos.ne']
  have hsecond_atTop :
      Tendsto
        (fun n : ℕ ↦
          let p := lemma2P1 k' β C ν n * lemma2P2 n
          let T := τ * ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n)
          (n : ℝ) * (lemma2R k' β C ν n) ^ (p * (1 - ε) * T))
        atTop atTop := by
    have hexp_top := Real.tendsto_exp_atTop.comp hexp_atTop
    refine hexp_top.congr' ?_
    filter_upwards [eventually_gt_atTop 1,
        (tendsto_lemma2R hk' hβ hC hν).1 (Ioi_mem_nhds (half_lt_self h1mexp_pos))] with
        n hn hR_gt
    dsimp only [Function.comp_def]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hR_pos : 0 < lemma2R k' β C ν n := (half_pos h1mexp_pos).trans hR_gt
    rw [Real.exp_add, Real.exp_log hn_pos, Real.rpow_def_of_pos hR_pos]
    congr 2
    ring
  refine tendsto_atTop_mono' atTop ?_ hsecond_atTop
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hlogb_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn.le)
  have hfirst_nn :
      0 ≤ ((k' / (β : ℝ)) * Real.logb 2 n) *
        Real.exp
          (-(τ * ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n)) *
            InformationTheory.binaryKLDiv
              (lemma2P1 k' β C ν n * lemma2P2 n * (1 - ε))
              (lemma2P1 k' β C ν n * lemma2P2 n)) :=
    mul_nonneg (mul_nonneg (div_nonneg hk'.le hβ.le) hlogb_nn) (Real.exp_pos _).le
  rw [paperErrorUpperBound_def]
  exact le_add_of_nonneg_left hfirst_nn

/-- **Counterexample to the omitted `1/k` threshold in `proof.tex:325` and `testlowerbound.tex:150`
(`arXiv:2501.12588v3`)**: at `k' = 1/4`, `β = 1/2` (`k = k'/β = 1/2 < 1`), `C = 2`, `ν = ln 2`,
and `τ = (11 / 16) / ln 2`, `τ` strictly exceeds both the base-2 `Proof_of_thm_1/proof.tex:325`
threshold (with `+(k' - k)/...`) and the `Appendix/testlowerbound.tex:150` threshold (with
`+(k - k')/...`, under either `log₂` or `ln`), yet lies strictly below the true
`Appendix/testlowerbound.tex:77` threshold `(β + (1 - β) / C) / ln 2 = (3/4) / ln 2`, so
`paperErrorUpperBound k' β C ν ε τ n → +∞` as `n → ∞` for every `0 ≤ ε < 1`. -/
theorem lemma2_threshold_omits_inv_k_counterexample :
    let k' : ℝ := 1 / 4
    let β : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let k : ℝ := k' / (β : ℝ)
    let C : ℕ := 2
    let ν : ℝ := Real.log 2
    let τ : ℝ := (11 / 16) / Real.log 2
    0 < k' ∧ 0 < (β : ℝ) ∧ 0 < C ∧ 0 < ν ∧ 0 ≤ τ ∧
      -(β : ℝ) / (ν * Real.logb 2 (1 - Real.exp (-ν))) +
        (k' - k) / ((C : ℝ) * ν * Real.logb 2 (1 - Real.exp (-ν))) < τ ∧
      -(β : ℝ) / (ν * Real.logb 2 (1 - Real.exp (-ν))) +
        (k - k') / ((C : ℝ) * ν * Real.logb 2 (1 - Real.exp (-ν))) < τ ∧
      -(β : ℝ) / (ν * Real.log (1 - Real.exp (-ν))) +
        (k - k') / ((C : ℝ) * ν * Real.log (1 - Real.exp (-ν))) < τ ∧
      τ < (Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ))) /
        (-ν * Real.log (1 - Real.exp (-ν))) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε < 1 → Tendsto (paperErrorUpperBound k' β C ν ε τ) atTop atTop := by
  dsimp only
  let k' : ℝ := 1 / 4
  let β : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let k : ℝ := k' / (β : ℝ)
  let C : ℕ := 2
  let ν : ℝ := Real.log 2
  let τ : ℝ := (11 / 16) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1m : Real.log (1 - Real.exp (-ν)) = -Real.log 2 := by
    have hexp : Real.exp (-ν) = (2 : ℝ)⁻¹ := by
      dsimp only [ν]; rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [hexp, show (1 - (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlogb1m : Real.logb 2 (1 - Real.exp (-ν)) = -1 := by
    rw [Real.logb, hlog1m, neg_div, div_self hlog2.ne']
  have hk : k = 1 / 2 := by dsimp only [k, k', β]; norm_num
  have hproof_logb :
      -(β : ℝ) / (ν * Real.logb 2 (1 - Real.exp (-ν))) +
        (k' - k) / ((C : ℝ) * ν * Real.logb 2 (1 - Real.exp (-ν))) =
      (5 / 8) / Real.log 2 := by
    rw [hlogb1m, hk]; dsimp only [k', β, C, ν]; ring
  have htest_logb :
      -(β : ℝ) / (ν * Real.logb 2 (1 - Real.exp (-ν))) +
        (k - k') / ((C : ℝ) * ν * Real.logb 2 (1 - Real.exp (-ν))) =
      (3 / 8) / Real.log 2 := by
    rw [hlogb1m, hk]; dsimp only [k', β, C, ν]; ring
  have htest_log :
      -(β : ℝ) / (ν * Real.log (1 - Real.exp (-ν))) +
        (k - k') / ((C : ℝ) * ν * Real.log (1 - Real.exp (-ν))) =
      (3 / 8) / (Real.log 2) ^ 2 := by
    rw [hlog1m, hk]; dsimp only [k', β, C, ν]; ring
  have htrue :
      (Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ))) /
        (-ν * Real.log (1 - Real.exp (-ν))) =
      (3 / 4) / Real.log 2 := by
    rw [hlog1m]; dsimp only [β, C, ν]; field_simp [hlog2.ne']; ring
  have hlog2_gt : (3 / 8 : ℝ) / (11 / 16 : ℝ) < Real.log 2 := by
    have hgt := Real.log_two_gt_d9
    linarith
  have h38_log2 : (3 / 8 : ℝ) / (Real.log 2) ^ 2 < (11 / 16 : ℝ) / Real.log 2 := by
    have h1 : (3 / 8 : ℝ) < (11 / 16 : ℝ) * Real.log 2 := by
      have hmul := mul_lt_mul_of_pos_right hlog2_gt (by norm_num : (0 : ℝ) < 11 / 16)
      linarith
    rw [div_lt_div_iff₀ (sq_pos_of_pos hlog2) hlog2]
    nlinarith
  have hτ_lt :
      τ < (Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ))) /
        (-ν * Real.log (1 - Real.exp (-ν))) := by
    rw [htrue]
    exact div_lt_div_of_pos_right (by norm_num) hlog2
  refine ⟨by norm_num, by norm_num [β], by decide, hlog2, by positivity, ?_, ?_, ?_, hτ_lt, ?_⟩
  · rw [hproof_logb]; exact div_lt_div_of_pos_right (by norm_num) hlog2
  · rw [htest_logb]; exact div_lt_div_of_pos_right (by norm_num) hlog2
  · rw [htest_log]; exact h38_log2
  · exact fun ε hε0 hε1 ↦ tendsto_atTop_paperErrorUpperBound_of_lt (by norm_num) (by norm_num [β])
      (by decide) hlog2 hε0 hε1 (by positivity) hτ_lt

end Lemma2Asymptotics

/-! ### Optimization of `\nu \mapsto -\nu \log(1 - e^{-\nu})` at `\nu = \ln 2` -/

section RateOptimization

private lemma hasDerivAt_neg_log_one_sub {t : ℝ} (ht1 : 1 - t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) ((1 - t)⁻¹) t := by
  have hu : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hc : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) (-((1 - t)⁻¹ * (-1))) t :=
    ((Real.hasDerivAt_log ht1).comp t hu).neg
  convert hc using 1
  ring

private lemma antitoneOn_Icc_of_hasDerivAt {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hnonpos : ∀ t ∈ Set.Ioo a b, f' t ≤ 0) :
    AntitoneOn f (Set.Icc a b) := by
  have hioo : interior (Set.Icc a b) = Set.Ioo a b := interior_Icc
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hf
    (fun t ht ↦ (hd t (hioo ▸ ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  have ht' : t ∈ Set.Ioo a b := hioo ▸ ht
  rw [(hd t ht').deriv]
  exact hnonpos t ht'

private lemma monotoneOn_Icc_of_hasDerivAt {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hnonneg : ∀ t ∈ Set.Ioo a b, 0 ≤ f' t) :
    MonotoneOn f (Set.Icc a b) := by
  convert (antitoneOn_Icc_of_hasDerivAt hf.neg (fun t ht ↦ (hd t ht).neg)
    (fun t ht ↦ neg_nonpos.mpr (hnonneg t ht))).neg using 1
  ext t
  simp

private lemma log_product_le_log_two_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    (-Real.log x) * (-Real.log (1 - x)) ≤ (Real.log 2) ^ 2 := by
  have hr_anti : AntitoneOn (fun t : ℝ ↦ -Real.log (1 - t) - 2 * t) (Set.Icc 0 (1 / 2)) := by
    refine antitoneOn_Icc_of_hasDerivAt (f' := fun t : ℝ ↦ (1 - t)⁻¹ - 2)
      ((Real.continuousOn_log.comp (f := fun t : ℝ ↦ 1 - t)
          (continuous_const.sub continuous_id).continuousOn
          fun t ht ↦ ne_of_gt (by linarith [(Set.mem_Icc.mp ht).2])).neg.sub
        (continuous_const.mul continuous_id).continuousOn)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · convert (hasDerivAt_neg_log_one_sub (ne_of_gt (by linarith [ht.2]))).sub
        ((hasDerivAt_id t).const_mul 2) using 1 <;> [rfl; rw [mul_one]]
    · have hinv_le : (1 - t)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith [ht.2]) (by norm_num)]
        linarith [ht.2]
      linarith
  have hg_nonneg : ∀ t ∈ Set.Icc x (1 / 2),
      0 ≤ (1 - t) * Real.log (1 - t) - t * Real.log t := by
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hq_anti :
        AntitoneOn (fun s : ℝ ↦ ((1 - s) / s) * Real.log (1 - s) - Real.log s)
          (Set.Icc x (1 / 2)) := by
      refine antitoneOn_Icc_of_hasDerivAt (f' := fun s : ℝ ↦ (-Real.log (1 - s) - 2 * s) / s ^ 2)
        ((((continuous_const.sub continuous_id).continuousOn.div continuousOn_id
            fun s hs ↦ (hx0.trans_le (Set.mem_Icc.mp hs).1).ne').mul
          (Real.continuousOn_log.comp (f := fun s : ℝ ↦ 1 - s)
            (continuous_const.sub continuous_id).continuousOn
            fun s hs ↦ ne_of_gt (by linarith [(Set.mem_Icc.mp hs).2]))).sub
          (Real.continuousOn_log.mono fun s hs ↦ (hx0.trans_le (Set.mem_Icc.mp hs).1).ne'))
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · have hs0 : 0 < s := hx0.trans hs.1
        have hs1 : 0 < 1 - s := by linarith [hs.2]
        have hu : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
        have hd := ((hu.div (hasDerivAt_id s) hs0.ne').mul
          ((Real.hasDerivAt_log hs1.ne').comp s hu)).sub (Real.hasDerivAt_log hs0.ne')
        convert hd using 1 <;> [rfl;
          (dsimp only [Function.comp_def, Pi.div_apply, id_eq]; field_simp [hs0.ne',
            hs1.ne']; ring)]
      · have hr_le : -Real.log (1 - s) - 2 * s ≤ 0 := by
          simpa using hr_anti ⟨le_rfl, by norm_num⟩
            ⟨(hx0.trans hs.1).le, hs.2.le⟩ (hx0.trans hs.1).le
        exact div_nonpos_of_nonpos_of_nonneg hr_le (sq_nonneg s)
    have hq_ge : 0 ≤ ((1 - t) / t) * Real.log (1 - t) - Real.log t := by
      have h := hq_anti ht ⟨hx1, le_rfl⟩ ht.2
      have hhalf :
          ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) * Real.log (1 - 1 / 2) - Real.log (1 / 2) = 0 := by
        norm_num
      linarith
    have hmul := mul_nonneg ht0.le hq_ge
    have hmul_eq :
        t * (((1 - t) / t) * Real.log (1 - t) - Real.log t) =
          (1 - t) * Real.log (1 - t) - t * Real.log t := by
      field_simp [ht0.ne']
    linarith
  have hh_mono :
      MonotoneOn (fun t : ℝ ↦ (-Real.log t) * (-Real.log (1 - t))) (Set.Icc x (1 / 2)) := by
    refine monotoneOn_Icc_of_hasDerivAt
      (f' := fun t : ℝ ↦ ((1 - t) * Real.log (1 - t) - t * Real.log t) / (t * (1 - t)))
      ((Real.continuousOn_log.mono fun t ht ↦ (hx0.trans_le (Set.mem_Icc.mp ht).1).ne').neg.mul
        (Real.continuousOn_log.comp (f := fun t : ℝ ↦ 1 - t)
          (continuous_const.sub continuous_id).continuousOn
          fun t ht ↦ ne_of_gt (by linarith [(Set.mem_Icc.mp ht).2])).neg)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have ht0 : 0 < t := hx0.trans ht.1
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      have hd := ((Real.hasDerivAt_log ht0.ne').neg).mul (hasDerivAt_neg_log_one_sub ht1.ne')
      convert hd using 1
      dsimp only [Pi.neg_apply]
      field_simp [ht0.ne', ht1.ne']
      ring
    · exact div_nonneg (hg_nonneg t ⟨ht.1.le, ht.2.le⟩)
        (mul_pos (hx0.trans ht.1) (by linarith [ht.2])).le
  have hle := hh_mono ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1
  have hhalf : (-Real.log (1 / 2 : ℝ)) * (-Real.log (1 - 1 / 2)) = (Real.log 2) ^ 2 := by
    have h12 : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
    have h12' : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [h12, h12', Real.log_inv]
    ring
  linarith

/-- **Global upper bound on `-\nu \log(1 - e^{-\nu})`** (Section IV-B): for every `\nu > 0`,
`-\nu \log(1 - e^{-\nu}) \le (\ln 2)^2`. -/
theorem neg_mul_log_one_sub_exp_neg_le {ν : ℝ} (hν : 0 < ν) :
    -ν * Real.log (1 - Real.exp (-ν)) ≤ (Real.log 2) ^ 2 := by
  set x : ℝ := Real.exp (-ν)
  have hx0 : 0 < x := Real.exp_pos (-ν)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hν)
  have hprod_eq : -ν * Real.log (1 - Real.exp (-ν)) = (-Real.log x) * (-Real.log (1 - x)) := by
    dsimp only [x]
    rw [Real.log_exp]
    ring
  rw [hprod_eq]
  rcases le_total x (1 / 2) with hle | hge
  · exact log_product_le_log_two_sq hx0 hle
  · have hsym :
        (-Real.log x) * (-Real.log (1 - x)) = (-Real.log (1 - x)) * (-Real.log (1 - (1 - x))) := by
      have h11 : 1 - (1 - x) = x := by ring
      rw [h11, mul_comm]
    rw [hsym]
    exact log_product_le_log_two_sq (sub_pos.mpr hx1) (by linarith)

/-- **Exact value at `\nu = \ln 2`**: `-(\ln 2) \log(1 - e^{-\ln 2}) = (\ln 2)^2`. -/
theorem neg_mul_log_one_sub_exp_neg_log_two :
    -(Real.log 2) * Real.log (1 - Real.exp (-(Real.log 2))) = (Real.log 2) ^ 2 := by
  have hexp : Real.exp (-(Real.log 2)) = (2 : ℝ)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hexp]
  have hsub : 1 - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
  rw [hsub, Real.log_inv]
  ring

end RateOptimization

end Papers.arxiv_2501_12588

end
