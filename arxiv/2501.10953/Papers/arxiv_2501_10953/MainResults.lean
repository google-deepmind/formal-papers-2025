/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, Aaron B. Wagner, "Channel
   Coding for Gaussian Channels With Mean and Variance Constraints", arXiv:2501.10953v2,
   https://arxiv.org/abs/2501.10953v2, DOI: https://doi.org/10.1109/tit.2025.3614670. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2501_10953.Achievability
public import Papers.arxiv_2501_10953.Converse

import Mathlib.Topology.Order.LiminfLimsup

/-!
# Main Results: Optimal First- and Second-Order Coding Rates and Benchmark Witnesses

Lean 4 synthesis under standard Lean axioms of Theorems 1–2 (`\label{Achievability_Theorem}` and
`\label{Converse_Theorem}`), the asymptotic expansion `(\ref{3m})`, the zero-variance maximal-cost
specialization (Remark 5 and line 870), strict second-order rate monotonicity in the variance budget
`V`, and non-degenerate intended-domain benchmark witnesses at `N = 1, Γ = 2, V = 1` (line 870 /
Fig. 3) from `main.tex` (`arXiv:2501.10953`).

## Main declarations

In `namespace Papers.«arxiv-2501.10953»`:
* `sSup_kfun_rate_spec`: characterization `KFun (r* / √V(Γ)) (C'(Γ)² V / V(Γ)) = ε` of the
  threshold second-order coding rate.
* `isBoundedUnder_ge_normRateSeq`: eventual lower boundedness of the normalized rate sequence
  `(log M*(n, ε, Γ, V) - n * C(Γ)) / √n`, derived from Theorem 1.
* `converse_rate_limsup_le`: unconditional second-order coding rate converse
  (`(\ref{upper_bound_V=0})`), discharging the boundedness assumption of
  `converse_rate_limsup_le_of_bounded`.
* `tendsto_normMaxCodeSize`: exact second-order coding rate convergence combining Theorems 1 and 2
  for all `V ≥ 0`.
* `tendsto_infAvgErrorProb`: exact second-order error-probability convergence combining Theorems 1
  and 2 for all `V ≥ 0`.
* `tendsto_firstOrderMaxRate` and `isBigO_maxRate_sub_awgnCapacityCost`: first-order strong
  converse and asymptotic expansion `(\ref{3m})`, `R*(n, ε, Γ, V) = C(Γ) + O(1 / √n)`.
* `sSup_kfun_rate_zero_eq`, `tendsto_normMaxCodeSize_zero`, `tendsto_infAvgErrorProb_zero`, and
  `sSup_kfun_rate_strictMono`: `V = 0` maximal-cost reduction and strict monotonicity of optimal
  second-order coding rates in `V ≥ 0`.
* `benchmark_mvCost_nondegenerate_witness` and `benchmark_joint_mainTheorems_witness`:
  intended-domain non-degenerate two-sphere mixture code witness and joint Theorem 1–2 witness at
  `N = 1, Γ = 2, V = 1`.

## Source correspondence

In `namespace Papers.«arxiv-2501.10953»`:
* Eq. `(\ref{3m})` (Section I): `tendsto_firstOrderMaxRate`, `isBigO_maxRate_sub_awgnCapacityCost`.
* Theorems 1 & 2 (`\label{Achievability_Theorem}`, `\label{Converse_Theorem}`):
  `converse_rate_limsup_le`, `tendsto_normMaxCodeSize`, `tendsto_infAvgErrorProb`.
* Remark 5 and line 870 (`V = 0` reduction & strict improvement for `V > 0`):
  `sSup_kfun_rate_zero_eq`, `tendsto_normMaxCodeSize_zero`, `tendsto_infAvgErrorProb_zero`,
  `sSup_kfun_rate_strictMono`.
* Benchmark `N = 1, Γ = 2, V = 1` (line 870 / Fig. 3): `benchmark_mvCost_nondegenerate_witness`,
  `benchmark_joint_mainTheorems_witness`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_10953

open InformationTheory

/-! ### 1. Unconditional Converse, Combined Limits, and First- and Second-Order Expansions -/

section MainAsymptotics

/-- The optimal second-order coding rate threshold
`r* = sSup { r | KFun (r / √V(Γ)) (C'(Γ)² V / V(Γ)) ≤ ε }` uniquely solves
`KFun (r* / √V(Γ)) (C'(Γ)² V / V(Γ)) = ε`. -/
theorem sSup_kfun_rate_spec {ε N Γ V : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hN : 0 < N) (hΓ : 0 < Γ)
    (hV : 0 ≤ V) :
    KFun (sSup { r : ℝ | KFun (r / √(awgnDispersion N Γ))
        (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ) ≤ ε } /
        √(awgnDispersion N Γ))
      (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ) = ε := by
  have hVΓ : 0 < awgnDispersion N Γ := awgnDispersion_pos hN hΓ
  have hs₀ : 0 < √(awgnDispersion N Γ) := Real.sqrt_pos.mpr hVΓ
  let v₀ : ℝ := awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ
  have hv₀ : 0 ≤ v₀ := by dsimp only [v₀]; positivity
  obtain ⟨uStar, huStar, _⟩ := existsUnique_KFun_eq hv₀ hε
  have hset : { r : ℝ | KFun (r / √(awgnDispersion N Γ)) v₀ ≤ ε } =
      Iic (√(awgnDispersion N Γ) * uStar) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, ← huStar,
      (strictMono_KFun_left hv₀).le_iff_le, div_le_iff₀ hs₀, mul_comm]
  rw [show { r : ℝ | KFun (r / √(awgnDispersion N Γ)) v₀ ≤ ε } =
      Iic (√(awgnDispersion N Γ) * uStar) from hset, csSup_Iic,
    mul_div_cancel_left₀ _ hs₀.ne', huStar]

/-- Eventual lower boundedness of the normalized maximum rate sequence
`(log M*(n, ε, Γ, V) - n * C(Γ)) / √n`, derived from the finite-blocklength error probability
achievability bound. -/
theorem isBoundedUnder_ge_normRateSeq {ε N Γ V : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hN : 0 < N)
    (hΓ : 0 < Γ) (hV : 0 ≤ V) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦
      (Real.log (maxCodeSize n ε Γ V N : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ)) := by
  have hVΓ : 0 < awgnDispersion N Γ := awgnDispersion_pos hN hΓ
  have hs₀ : 0 < √(awgnDispersion N Γ) := Real.sqrt_pos.mpr hVΓ
  let v₀ : ℝ := awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ
  have hv₀ : 0 ≤ v₀ := by dsimp only [v₀]; positivity
  obtain ⟨uStar, huStar, _⟩ := existsUnique_KFun_eq hv₀ hε
  let r : ℝ := (uStar - 1) * √(awgnDispersion N Γ)
  have hK_lt : KFun (r / √(awgnDispersion N Γ)) v₀ < ε := by
    rw [show r / √(awgnDispersion N Γ) = uStar - 1 from mul_div_cancel_right₀ _ hs₀.ne', ← huStar]
    exact strictMono_KFun_left hv₀ (sub_one_lt uStar)
  have hlim := achievability_errorProb_limsup_le hN hΓ hV r
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      infAvgErrorProb n (awgnCapacityCost N Γ + r / √(n : ℝ)) Γ V N) :=
    ⟨1, eventually_map.2 (Eventually.of_forall fun n ↦ infAvgErrorProb_le_one n _ Γ V N)⟩
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      infAvgErrorProb n (awgnCapacityCost N Γ + r / √(n : ℝ)) Γ V N < ε :=
    eventually_lt_of_limsup_lt (hlim.trans_lt hK_lt) hbdd
  refine ⟨r, eventually_map.2 ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hev] with n hn herr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hmsg_le : msgCount n (awgnCapacityCost N Γ + r / √(n : ℝ)) ≤ maxCodeSize n ε Γ V N :=
    msgCount_le_maxCodeSize hn hN hΓ.le hV hε.2 herr.le
  have hlog_M : (n : ℝ) * (awgnCapacityCost N Γ + r / √(n : ℝ)) ≤
      Real.log (maxCodeSize n ε Γ V N : ℝ) :=
    (log_msgCount_ge n _).trans (Real.log_le_log
      (Nat.cast_pos.mpr (msgCount_pos n _)) (Nat.cast_le.mpr hmsg_le))
  have hmul_eq : (n : ℝ) * (awgnCapacityCost N Γ + r / √(n : ℝ)) =
      (n : ℝ) * awgnCapacityCost N Γ + r * √(n : ℝ) := by
    calc (n : ℝ) * (awgnCapacityCost N Γ + r / √(n : ℝ))
        = (n : ℝ) * awgnCapacityCost N Γ + (√(n : ℝ) * √(n : ℝ)) * (r / √(n : ℝ)) := by
            rw [mul_add, Real.mul_self_sqrt hn_pos.le]
      _ = (n : ℝ) * awgnCapacityCost N Γ + r * √(n : ℝ) := by field_simp [hsqn_pos.ne']
  rw [ge_iff_le, le_div_iff₀ hsqn_pos]
  linarith

/-- **Unconditional second-order coding rate converse**: for all `ε ∈ (0, 1)`, `0 < N`, `0 < Γ`,
and `0 ≤ V`,
`Filter.limsup (fun n ↦ (log M*(n, ε, Γ, V) - n * C(Γ)) / √n) atTop ≤`
`sSup { r | KFun (r / √V(Γ)) (C'(Γ)² V / V(Γ)) ≤ ε }`. -/
theorem converse_rate_limsup_le {ε N Γ V : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hN : 0 < N)
    (hΓ : 0 < Γ) (hV : 0 ≤ V) :
    Filter.limsup (fun n : ℕ ↦
        (Real.log (maxCodeSize n ε Γ V N : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ))
      Filter.atTop ≤
      sSup { r : ℝ | KFun (r / √(awgnDispersion N Γ))
        (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ) ≤ ε } :=
  converse_rate_limsup_le_of_bounded hε hN hΓ hV (isBoundedUnder_ge_normRateSeq hε hN hΓ hV)

/-- **Optimal second-order coding rate**: for all `ε ∈ (0, 1)`, `0 < N`, `0 < Γ`, and `0 ≤ V`,
the normalized maximum achievable rate converges to
`sSup { r | KFun (r / √V(Γ)) (C'(Γ)² V / V(Γ)) ≤ ε }`. -/
theorem tendsto_normMaxCodeSize {ε N Γ V : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hN : 0 < N)
    (hΓ : 0 < Γ) (hV : 0 ≤ V) :
    Filter.Tendsto (fun n : ℕ ↦
        (Real.log (maxCodeSize n ε Γ V N : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ))
      Filter.atTop
      (𝓝 (sSup { r : ℝ | KFun (r / √(awgnDispersion N Γ))
        (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ) ≤ ε })) :=
  _root_.tendsto_of_le_liminf_of_limsup_le
    (achievability_rate_liminf_ge hε hN hΓ hV)
    (converse_rate_limsup_le hε hN hΓ hV)
    (isBoundedUnder_normRateSeq hN hΓ hV hε)
    (isBoundedUnder_ge_normRateSeq hε hN hΓ hV)

/-- **Optimal second-order minimum average error probability**: for all `r : ℝ`, `0 < N`, `0 < Γ`,
and `0 ≤ V`, `infAvgErrorProb n (C(Γ) + r / √n) Γ V N` converges to
`KFun (r / √V(Γ)) (C'(Γ)² V / V(Γ))`. -/
theorem tendsto_infAvgErrorProb (r : ℝ) {N Γ V : ℝ} (hN : 0 < N) (hΓ : 0 < Γ) (hV : 0 ≤ V) :
    Filter.Tendsto (fun n : ℕ ↦
        infAvgErrorProb n (awgnCapacityCost N Γ + r / √(n : ℝ)) Γ V N)
      Filter.atTop
      (𝓝 (KFun (r / √(awgnDispersion N Γ))
        (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ))) :=
  _root_.tendsto_of_le_liminf_of_limsup_le
    (converse_errorProb_ge r hN hΓ hV)
    (achievability_errorProb_limsup_le hN hΓ hV r)
    ⟨1, eventually_map.2 (Eventually.of_forall fun n ↦ infAvgErrorProb_le_one n _ Γ V N)⟩
    ⟨0, eventually_map.2 (Eventually.of_forall fun n ↦ infAvgErrorProb_nonneg n _ Γ V N)⟩

/-- **First-order strong converse**: for every `ε ∈ (0, 1)`, `0 < N`, `0 < Γ`, and `0 ≤ V`, the
maximum achievable rate `log M*(n, ε, Γ, V) / n` converges to `C(Γ)`, independently of `ε` and
finite `V`. -/
theorem tendsto_firstOrderMaxRate {ε N Γ V : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hN : 0 < N)
    (hΓ : 0 < Γ) (hV : 0 ≤ V) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (maxCodeSize n ε Γ V N : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 (awgnCapacityCost N Γ)) := by
  have hnorm := tendsto_normMaxCodeSize hε hN hΓ hV
  have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / √(n : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim := (tendsto_const_nhds (x := awgnCapacityCost N Γ)).add (hnorm.mul hinv)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hn_pos.le]
  field_simp [hn_pos.ne']
  ring

/-- **Asymptotic rate expansion**:
`R*(n, ε, Γ, V) - C(Γ) = O(1 / √n)` for every fixed `ε ∈ (0, 1)`, `0 < N`, `0 < Γ`, and
`0 ≤ V`. -/
theorem isBigO_maxRate_sub_awgnCapacityCost {ε N Γ V : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hN : 0 < N)
    (hΓ : 0 < Γ) (hV : 0 ≤ V) :
    (fun n : ℕ ↦ Real.log (maxCodeSize n ε Γ V N : ℝ) / (n : ℝ) - awgnCapacityCost N Γ)
      =O[Filter.atTop] (fun n : ℕ ↦ 1 / √(n : ℝ)) := by
  let rStar : ℝ := sSup { r : ℝ | KFun (r / √(awgnDispersion N Γ))
    (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ) ≤ ε }
  have hnorm := tendsto_normMaxCodeSize hε hN hΓ hV
  have hbd : ∀ᶠ n : ℕ in Filter.atTop,
      |(Real.log (maxCodeSize n ε Γ V N : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ)| ≤
        |rStar| + 1 := by
    refine (hnorm.eventually (Metric.ball_mem_nhds rStar zero_lt_one)).mono fun n hn ↦ ?_
    rw [Real.dist_eq] at hn
    linarith [abs_sub_abs_le_abs_sub
      ((Real.log (maxCodeSize n ε Γ V N : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ))
      rStar]
  refine Asymptotics.isBigO_iff.mpr ⟨|rStar| + 1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hbd] with n hn hbn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have heq : Real.log (maxCodeSize n ε Γ V N : ℝ) / (n : ℝ) - awgnCapacityCost N Γ =
      ((Real.log (maxCodeSize n ε Γ V N : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ)) *
        (1 / √(n : ℝ)) := by
    rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, heq, abs_mul]
  exact mul_le_mul_of_nonneg_right hbn (abs_nonneg _)

end MainAsymptotics

/-! ### 2. Zero-Variance Reduction (`V = 0`) and Strict Rate Gain (`V > 0`) -/

section VarianceSpecialization

/-- At zero variance `V = 0`, the optimal second-order coding rate threshold simplifies to
`√(awgnDispersion N Γ) * u₀` where `Φ(u₀) = ε` (`r(ε, Γ, 0) = √V(Γ) Φ⁻¹(ε)`). -/
theorem sSup_kfun_rate_zero_eq {ε N Γ u₀ : ℝ} (hN : 0 < N) (hΓ : 0 < Γ)
    (hu₀ : cdf (gaussianReal 0 1) u₀ = ε) :
    sSup { r : ℝ | KFun (r / √(awgnDispersion N Γ))
        (awgnCapacityCostDeriv N Γ ^ 2 * 0 / awgnDispersion N Γ) ≤ ε } =
      √(awgnDispersion N Γ) * u₀ := by
  have hs₀ : 0 < √(awgnDispersion N Γ) := Real.sqrt_pos.mpr (awgnDispersion_pos hN hΓ)
  simp only [mul_zero, zero_div, KFun_eq_cdf_at_zero]
  have hset : { r : ℝ | cdf (gaussianReal 0 1) (r / √(awgnDispersion N Γ)) ≤ ε } =
      Iic (√(awgnDispersion N Γ) * u₀) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, ← hu₀,
      (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le,
      div_le_iff₀ hs₀, mul_comm]
  rw [hset, csSup_Iic]

/-- **Maximal-cost rate convergence (`V = 0`)**: for `0 < N`, `0 < Γ`, and `u₀` satisfying
`Φ(u₀) = ε ∈ (0, 1)`, the normalized maximum achievable rate at `V = 0` converges to
`√(awgnDispersion N Γ) * u₀`. -/
theorem tendsto_normMaxCodeSize_zero {ε N Γ u₀ : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hN : 0 < N)
    (hΓ : 0 < Γ) (hu₀ : cdf (gaussianReal 0 1) u₀ = ε) :
    Filter.Tendsto (fun n : ℕ ↦
        (Real.log (maxCodeSize n ε Γ 0 N : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ))
      Filter.atTop (𝓝 (√(awgnDispersion N Γ) * u₀)) := by
  have h := tendsto_normMaxCodeSize hε hN hΓ le_rfl
  rwa [sSup_kfun_rate_zero_eq hN hΓ hu₀] at h

/-- **Maximal-cost error probability convergence (`V = 0`)**:
`infAvgErrorProb n (C(Γ) + r / √n) Γ 0 N` converges to `Φ(r / √V(Γ))`. -/
theorem tendsto_infAvgErrorProb_zero (r : ℝ) {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 < Γ) :
    Filter.Tendsto (fun n : ℕ ↦
        infAvgErrorProb n (awgnCapacityCost N Γ + r / √(n : ℝ)) Γ 0 N)
      Filter.atTop (𝓝 (cdf (gaussianReal 0 1) (r / √(awgnDispersion N Γ)))) := by
  have h := tendsto_infAvgErrorProb r hN hΓ le_rfl
  simpa only [mul_zero, zero_div, KFun_eq_cdf_at_zero] using h

/-- **Strict second-order rate gain under positive variance**: for `0 < N`, `0 < Γ`,
`ε ∈ (0, 1)`, and `0 ≤ V₁ < V₂`, the optimal second-order coding rate at `(Γ, V₁)` is strictly
smaller than at `(Γ, V₂)`; in particular, `r(ε, Γ, 0) < r(ε, Γ, V)` for all `V > 0`. -/
theorem sSup_kfun_rate_strictMono {ε N Γ V₁ V₂ : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hN : 0 < N)
    (hΓ : 0 < Γ) (hV₁ : 0 ≤ V₁) (hV : V₁ < V₂) :
    sSup { r : ℝ | KFun (r / √(awgnDispersion N Γ))
        (awgnCapacityCostDeriv N Γ ^ 2 * V₁ / awgnDispersion N Γ) ≤ ε } <
      sSup { r : ℝ | KFun (r / √(awgnDispersion N Γ))
        (awgnCapacityCostDeriv N Γ ^ 2 * V₂ / awgnDispersion N Γ) ≤ ε } := by
  have hVΓ : 0 < awgnDispersion N Γ := awgnDispersion_pos hN hΓ
  have hs₀ : 0 < √(awgnDispersion N Γ) := Real.sqrt_pos.mpr hVΓ
  have hC' : 0 < awgnCapacityCostDeriv N Γ := awgnCapacityCostDeriv_pos (add_pos hΓ hN)
  let v₁ : ℝ := awgnCapacityCostDeriv N Γ ^ 2 * V₁ / awgnDispersion N Γ
  let v₂ : ℝ := awgnCapacityCostDeriv N Γ ^ 2 * V₂ / awgnDispersion N Γ
  let r₁ : ℝ := sSup { r : ℝ | KFun (r / √(awgnDispersion N Γ)) v₁ ≤ ε }
  let r₂ : ℝ := sSup { r : ℝ | KFun (r / √(awgnDispersion N Γ)) v₂ ≤ ε }
  have hv₁ : 0 ≤ v₁ := by dsimp only [v₁]; positivity
  have hv₂ : 0 ≤ v₂ := div_nonneg (mul_nonneg (sq_nonneg _) (hV₁.trans hV.le)) hVΓ.le
  have hv_lt : v₁ < v₂ := by
    dsimp only [v₁, v₂]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hV (sq_pos_of_pos hC')) hVΓ
  have hk₁ : KFun (r₁ / √(awgnDispersion N Γ)) v₁ = ε := sSup_kfun_rate_spec hε hN hΓ hV₁
  have hk₂ : KFun (r₂ / √(awgnDispersion N Γ)) v₂ = ε :=
    sSup_kfun_rate_spec hε hN hΓ (hV₁.trans hV.le)
  have hk_lt : KFun (r₁ / √(awgnDispersion N Γ)) v₂ < KFun (r₂ / √(awgnDispersion N Γ)) v₂ := by
    calc KFun (r₁ / √(awgnDispersion N Γ)) v₂
        < KFun (r₁ / √(awgnDispersion N Γ)) v₁ := strictAnti_KFun_right _ hv₁ hv₂ hv_lt
      _ = KFun (r₂ / √(awgnDispersion N Γ)) v₂ := hk₁.trans hk₂.symm
  have hdiv_lt : r₁ / √(awgnDispersion N Γ) < r₂ / √(awgnDispersion N Γ) :=
    (strictMono_KFun_left hv₂).lt_iff_lt.mp hk_lt
  exact (div_lt_div_iff_of_pos_right hs₀).mp hdiv_lt

end VarianceSpecialization

/-! ### 3. Joint Intended-Domain Non-Vacuity & Benchmark Witnesses (`N = 1, Γ = 2, V = 1`) -/

section BenchmarkWitness

/-- Exact closed-form benchmark parameters at `N = 1, Γ = 2, V = 1`:
`C(2) = (1/2) log 3`, `C'(2) = 1/6`, `V(2) = 4/9`, and `C'(2)² * 1 / V(2) = 1/16`. -/
theorem benchmark_parameters_eq :
    awgnCapacityCost 1 2 = (1 / 2 : ℝ) * Real.log 3 ∧
      awgnCapacityCostDeriv 1 2 = 1 / 6 ∧
      awgnDispersion 1 2 = 4 / 9 ∧
      awgnCapacityCostDeriv 1 2 ^ 2 * 1 / awgnDispersion 1 2 = 1 / 16 := by
  have hc : awgnCapacityCost 1 2 = (1 / 2 : ℝ) * Real.log 3 := by
    rw [awgnCapacityCost_def]; norm_num
  have hd : awgnCapacityCostDeriv 1 2 = 1 / 6 := by
    rw [awgnCapacityCostDeriv_def]; norm_num
  have hv : awgnDispersion 1 2 = 4 / 9 := by
    rw [awgnDispersion_eq one_pos (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  refine ⟨hc, hd, hv, ?_⟩
  rw [hd, hv]; norm_num

/-- **Finite-blocklength non-degenerate witness (`N = 1, Γ = 2, V = 1`)**: for every blocklength
`n ≥ 1` and rate `R : ℝ`, an explicit symmetric two-sphere mixture of radii `√(n (2 - 1/√(n+1)))`
and `√(n (2 + 1/√(n+1)))` yields a valid `(n, R, 2, 1)` random codebook with exact mean block
cost `2` and strictly positive block-cost variance `1 / (n + 1) < 1 / n`. -/
theorem benchmark_mvCost_nondegenerate_witness {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (c : RandomCode (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) Ω (msgCount n R)),
      IsMVCostCode 2 1 c ∧
        ∫ x, blockCost n x ∂c.inputDist = 2 ∧
        0 < Var[blockCost n; c.inputDist] ∧
        Var[blockCost n; c.inputDist] < 1 / (n : ℝ) ∧
        infAvgErrorProb n R 2 1 1 ≤ c.avgErrorProb (awgnVectorKernel n 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let s : ℝ := 1 / √((n : ℝ) + 1)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hs_lt_one : s < 1 := by
    dsimp only [s]
    rw [div_lt_one (Real.sqrt_pos.mpr (by linarith)), Real.lt_sqrt zero_le_one]
    linarith
  let Γ₀ : ℝ := 2 - s
  let Γ₁ : ℝ := 2 + s
  have hΓ₀_nn : 0 ≤ Γ₀ := by dsimp only [Γ₀]; linarith
  have hΓ₁_nn : 0 ≤ Γ₁ := by dsimp only [Γ₁]; linarith
  let μ₀ := sphereUniformMeasure n (√((n : ℝ) * Γ₀))
  let μ₁ := sphereUniformMeasure n (√((n : ℝ) * Γ₁))
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_sphereUniformMeasure hn _
  have hμ₁_prob : IsProbabilityMeasure μ₁ := isProbabilityMeasure_sphereUniformMeasure hn _
  let P : Measure (EuclideanSpace ℝ (Fin n)) :=
    ENNReal.ofReal (1 / 2) • μ₀ + ENNReal.ofReal (1 / 2) • μ₁
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num⟩
  have hblock_eq : blockCost n = fun x : EuclideanSpace ℝ (Fin n) ↦ (n : ℝ)⁻¹ * ‖x‖ ^ 2 := by
    ext x; rw [blockCost_def, div_eq_inv_mul]
  have hmem₀ : MemLp (blockCost n) 2 μ₀ := by
    rw [hblock_eq]; exact (memLp_norm_sq_sphereUniformMeasure n _ 2).const_mul (n : ℝ)⁻¹
  have hmem₁ : MemLp (blockCost n) 2 μ₁ := by
    rw [hblock_eq]; exact (memLp_norm_sq_sphereUniformMeasure n _ 2).const_mul (n : ℝ)⁻¹
  have hmemP : MemLp (blockCost n) 2 P :=
    (hmem₀.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hmem₁.smul_measure ENNReal.ofReal_ne_top)
  have hint_mix : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Integrable f μ₀ → Integrable f μ₁ →
      ∫ x, f x ∂P = (1 / 2 : ℝ) * ∫ x, f x ∂μ₀ + (1 / 2 : ℝ) * ∫ x, f x ∂μ₁ :=
    fun f hf₀ hf₁ ↦ by
      rw [show P = ENNReal.ofReal (1 / 2) • μ₀ + ENNReal.ofReal (1 / 2) • μ₁ from rfl,
        integral_add_measure (hf₀.smul_measure ENNReal.ofReal_ne_top)
          (hf₁.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal (by positivity)]
  have hae₀ : ∀ᵐ x ∂μ₀, blockCost n x = Γ₀ := by
    filter_upwards [ae_norm_sq_eq_of_sphereUniformMeasure n (√((n : ℝ) * Γ₀))] with x hx
    rw [blockCost_def, hx, Real.sq_sqrt (mul_nonneg hn_pos.le hΓ₀_nn),
      mul_div_cancel_left₀ _ hn_pos.ne']
  have hae₁ : ∀ᵐ x ∂μ₁, blockCost n x = Γ₁ := by
    filter_upwards [ae_norm_sq_eq_of_sphereUniformMeasure n (√((n : ℝ) * Γ₁))] with x hx
    rw [blockCost_def, hx, Real.sq_sqrt (mul_nonneg hn_pos.le hΓ₁_nn),
      mul_div_cancel_left₀ _ hn_pos.ne']
  have hmean : ∫ x, blockCost n x ∂P = 2 := by
    rw [hint_mix _ (hmem₀.integrable one_le_two) (hmem₁.integrable one_le_two),
      integral_congr_ae hae₀, integral_congr_ae hae₁, integral_const, integral_const,
      probReal_univ, probReal_univ, one_smul, one_smul]
    dsimp only [Γ₀, Γ₁]; ring
  have hvar_eq : Var[blockCost n; P] = 1 / ((n : ℝ) + 1) := by
    rw [variance_eq_integral (measurable_blockCost n).aemeasurable, hmean]
    have hint_sq := hint_mix (fun x ↦ (blockCost n x - 2) ^ 2)
      ((hmem₀.sub (memLp_const 2)).integrable_sq)
      ((hmem₁.sub (memLp_const 2)).integrable_sq)
    rw [show ∫ x, (blockCost n x - 2) ^ 2 ∂P =
        (1 / 2 : ℝ) * ∫ x, (blockCost n x - 2) ^ 2 ∂μ₀ +
          (1 / 2 : ℝ) * ∫ x, (blockCost n x - 2) ^ 2 ∂μ₁ from hint_sq]
    have h0 : ∫ x, (blockCost n x - 2) ^ 2 ∂μ₀ = s ^ 2 := by
      rw [integral_congr_ae (hae₀.mono fun x hx ↦ by rw [hx]), integral_const, probReal_univ,
        one_smul]
      dsimp only [Γ₀]; ring
    have h1 : ∫ x, (blockCost n x - 2) ^ 2 ∂μ₁ = s ^ 2 := by
      rw [integral_congr_ae (hae₁.mono fun x hx ↦ by rw [hx]), integral_const, probReal_univ,
        one_smul]
      dsimp only [Γ₁]; ring
    rw [h0, h1]
    have hsq : s ^ 2 = 1 / ((n : ℝ) + 1) := by
      dsimp only [s]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    linarith
  have hvar_pos : 0 < Var[blockCost n; P] := by rw [hvar_eq]; positivity
  have hvar_lt : Var[blockCost n; P] < 1 / (n : ℝ) := by
    rw [hvar_eq]; exact one_div_lt_one_div_of_lt hn_pos (by linarith)
  have hP_mv : IsMVCostInputDist n 2 1 P :=
    ⟨hP_prob, hmemP, hmean.le, hvar_lt.le⟩
  let c := randomCodebook P (awgnChannelPDF n 1) (measurable_awgnChannelPDF n 1) (msgCount_pos n R)
  have hc_mv : IsMVCostCode 2 1 c :=
    isMVCostCode_randomCodebook hP_mv (awgnChannelPDF n 1) (measurable_awgnChannelPDF n 1)
      (msgCount_pos n R)
  refine ⟨Fin (msgCount n R) → EuclideanSpace ℝ (Fin n), inferInstance, c, hc_mv, ?_, ?_, ?_,
    infAvgErrorProb_le_avgErrorProb c hc_mv⟩ <;>
    simpa only [c, inputDist_randomCodebook P (awgnChannelPDF n 1) (measurable_awgnChannelPDF n 1)
      (msgCount_pos n R)]

/-- **Joint intended-domain non-vacuity witness (`N = 1, Γ = 2, V = 1, ε = 1 / 4`)**:
simultaneously verifies the second-order coding rate limit, the `O(1 / √n)` rate expansion,
the error probability limit, and strict second-order rate and error improvements over the
zero-variance (`V = 0`) Gaussian channel at benchmark parameters `(N, Γ, V) = (1, 2, 1)`. -/
theorem benchmark_joint_mainTheorems_witness :
    ∃ r₀ r₁ : ℝ,
      cdf (gaussianReal 0 1) (r₀ / (2 / 3)) = (1 / 4 : ℝ) ∧
      KFun (r₁ / (2 / 3)) (1 / 16) = (1 / 4 : ℝ) ∧
      r₀ < r₁ ∧
      Filter.Tendsto (fun n : ℕ ↦
          (Real.log (maxCodeSize n (1 / 4) 2 1 1 : ℝ) -
            (n : ℝ) * ((1 / 2 : ℝ) * Real.log 3)) / √(n : ℝ))
        Filter.atTop (𝓝 r₁) ∧
      ((fun n : ℕ ↦
          Real.log (maxCodeSize n (1 / 4) 2 1 1 : ℝ) / (n : ℝ) - (1 / 2 : ℝ) * Real.log 3)
        =O[Filter.atTop] (fun n : ℕ ↦ 1 / √(n : ℝ))) ∧
      (∀ r : ℝ,
        Filter.Tendsto (fun n : ℕ ↦
            infAvgErrorProb n ((1 / 2 : ℝ) * Real.log 3 + r / √(n : ℝ)) 2 1 1)
          Filter.atTop (𝓝 (KFun (r / (2 / 3)) (1 / 16))) ∧
          KFun (r / (2 / 3)) (1 / 16) < cdf (gaussianReal 0 1) (r / (2 / 3))) := by
  have hε : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hN : (0 : ℝ) < 1 := one_pos
  have hΓ : (0 : ℝ) < 2 := by norm_num
  have hV : (0 : ℝ) < 1 := one_pos
  obtain ⟨hc, hd, hv, hv0⟩ := benchmark_parameters_eq
  have hsqv : √(awgnDispersion 1 2) = 2 / 3 := by
    rw [hv, show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hv_zero : awgnCapacityCostDeriv 1 2 ^ 2 * 0 / awgnDispersion 1 2 = 0 := by norm_num
  let r₀ : ℝ := sSup { r : ℝ | KFun (r / √(awgnDispersion 1 2))
    (awgnCapacityCostDeriv 1 2 ^ 2 * 0 / awgnDispersion 1 2) ≤ (1 / 4 : ℝ) }
  let r₁ : ℝ := sSup { r : ℝ | KFun (r / √(awgnDispersion 1 2))
    (awgnCapacityCostDeriv 1 2 ^ 2 * 1 / awgnDispersion 1 2) ≤ (1 / 4 : ℝ) }
  refine ⟨r₀, r₁, ?_, ?_, sSup_kfun_rate_strictMono hε hN hΓ le_rfl hV, ?_, ?_, fun r ↦ ⟨?_, ?_⟩⟩
  · have hspec0 := sSup_kfun_rate_spec hε hN hΓ le_rfl
    simpa only [r₀, hsqv, hv_zero, KFun_eq_cdf_at_zero] using hspec0
  · have hspec1 := sSup_kfun_rate_spec hε hN hΓ hV.le
    simpa only [r₁, hsqv, hv0] using hspec1
  · have hlim := tendsto_normMaxCodeSize hε hN hΓ hV.le
    simpa only [hc] using hlim
  · have hbigO := isBigO_maxRate_sub_awgnCapacityCost hε hN hΓ hV.le
    simpa only [hc] using hbigO
  · have herr := tendsto_infAvgErrorProb r hN hΓ hV.le
    simpa only [hc, hsqv, hv0] using herr
  · exact KFun_lt_stdGaussianCdf (r / (2 / 3)) (by norm_num : (0 : ℝ) < 1 / 16)

end BenchmarkWitness

end Papers.arxiv_2501_10953
