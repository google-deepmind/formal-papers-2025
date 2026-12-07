module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Shirin Jalali,
"Bayesian Despeckling of Structured Sources", arXiv:2501.11860 (v2),
https://arxiv.org/abs/2501.11860. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Concentration.GeometricSum
public import Papers.arxiv_2501_11860.BernoulliAsymptotics
public import Papers.arxiv_2501_11860.RenewalMSE

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Papers.arxiv_2501_11860.MarkovSegmentReduction

/-!
# Genie-Aided ML MSE Lower Bounds, Convergence Rate, and Counterexample

This module combines the exact Markov-speckle renewal representation (`RenewalMSE.lean`) with
segment-MSE subadditivity and Chernoff tail asymptotics (`BernoulliAsymptotics.lean`) to prove
Theorem 1 and Corollary 1 of *Bayesian Despeckling of Structured Sources* (`arXiv:2501.11860v2`)
for the Genie-Aided Maximum Likelihood (ML) despeckler, together with a genuine-carrier
counterexample for support-constrained estimators on `[x_m, x_M]^n` when `x_M - x_m` is small.

## Main declarations

* `Papers.arxiv_2501_11860.integrable_robbinsTailTerm_shiftedGeometricMeasure`,
  `integral_robbinsTailTerm_shiftedGeometricMeasure`: integrability and series evaluation of
  `E_{T ~ Geometric(q_0)}[robbinsTailTerm T · 1_{T ≥ 3}]`.
* `Papers.arxiv_2501_11860.thm_MSE_lower_bound`, `thm_MSE_lower_bound_paper_c1`,
  `thm_MSE_lower_bound_sharp`, `thm_MSE_lower_bound_renewal`: finite-sample Genie-Aided ML MSE
  lower bounds with exact `υ_n` (`upsilonTerm`), sharp `c_1 = 3 - √(2 / π) - √π` (plus the
  paper's literal `3 - √(2 / π) - 2 √π` as an immediate corollary), and direct finite-horizon
  Chernoff-renewal truncation.
* `Papers.arxiv_2501_11860.cor_mse_bound_convergence`: asymptotic `O(n^{-1/4})` convergence of
  `υ_n` for `ε_n = (n q_0)^{-1/4}` and resulting Genie-Aided ML MSE lower bounds.
* `Papers.arxiv_2501_11860.thm1_c1_gamma_eval`, `thm1_constrained_counterexample`,
  `thm1_constrained_bdqmap_counterexample`, `nonvacuity_thm_MSE_lower_bound`: exact `T = 1, 2`
  Gamma evaluation, counterexamples showing support-constrained estimators (and explicitly a
  measurable known-`k(n)` BD-QMAP minimizer) on `[x_m, x_M]^n` violate Eq. (9)
  when `x_M - x_m` is small, and explicit joint-hypothesis non-vacuity witness.

## Source correspondence

* Section 3.2, Theorem 1 (`main.tex:346-365`) & Section 4 (`main.tex:577-767`):
  `thm_MSE_lower_bound`, `thm_MSE_lower_bound_renewal`.
* Section 3.2, Corollary 1 (`main.tex:400-408`) & Section 4 (`main.tex:772-811`):
  `cor_mse_bound_convergence`.

## Formalization notes

* Theorem 1 (Eq. (9), `main.tex:346-352`) and Corollary 1 (`main.tex:400-408`) state the
  MSE lower bound for the solution `X̂^n` of the support-constrained BD-QMAP optimization
  Eq. (5) on `[x_m, x_M]^n` (with known jump count `k = k(n)`). Any
  `[x_m, x_M]^n`-valued estimator has MSE at most `(x_M - x_m)^2`, which is strictly smaller than
  the Theorem 1 / Corollary 1 right-hand side when `x_M - x_m` is small relative to `x_m`
  (`thm1_constrained_counterexample`, `thm1_constrained_bdqmap_counterexample`). The proof in
  Section 4 (`main.tex:594-606`, cf. Section 5.2 `main.tex:926-929` and Figure 2 `main.tex:956`)
  bounds the unconstrained Genie-Aided ML estimator `genieMLEstimator`, formalized in
  `thm_MSE_lower_bound` and `cor_mse_bound_convergence`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2501_11860

/-! ### Expectation of the Robbins tail term under `shiftedGeometricMeasure` -/

/-- Integrability of `T ↦ robbinsTailTerm T · 1_{T ≥ 3}` under `shiftedGeometricMeasure q₀` for
`0 < q₀`. -/
theorem integrable_robbinsTailTerm_shiftedGeometricMeasure {q₀ : unitInterval}
    (hq₀ : 0 < (q₀ : ℝ)) :
    Integrable ({m : ℕ | 3 ≤ m}.indicator robbinsTailTerm) (shiftedGeometricMeasure q₀) := by
  have hq_ne : q₀ ≠ 0 := unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp hq₀)
  have h1q : 0 ≤ 1 - (q₀ : ℝ) := sub_nonneg.mpr q₀.2.2
  have hge56 : ∀ m : ℕ, 56 ≤ m → 0 ≤ robbinsTailTerm m := fun m hm ↦ by
    have hm6 : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
    have h56 : (56 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have habs := (abs_sub_le_iff.mp (robbins_asymptotic_quarter.1 (m : ℝ) hm6)).2
    have hdiv : 14 / (m : ℝ) ≤ 1 / 4 :=
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h56).trans_eq (by norm_num)
    change 0 ≤ (m : ℝ) * _
    linarith
  let f₁ : ℕ → ℝ := fun m ↦
    ∑ i ∈ Finset.Ico 3 56, ({i} : Set ℕ).indicator (fun _ ↦ robbinsTailTerm i) m
  have hint₁ : Integrable f₁ (shiftedGeometricMeasure q₀) := by
    suffices h : ∀ s : Finset ℕ, Integrable
        (fun m : ℕ ↦ ∑ i ∈ s, ({i} : Set ℕ).indicator (fun _ ↦ robbinsTailTerm i) m)
        (shiftedGeometricMeasure q₀) from h (Finset.Ico 3 56)
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hcongr : (fun m : ℕ ↦ ∑ i ∈ insert a s,
            ({i} : Set ℕ).indicator (fun _ ↦ robbinsTailTerm i) m) =
          (fun m : ℕ ↦ ({a} : Set ℕ).indicator (fun _ ↦ robbinsTailTerm a) m +
            ∑ i ∈ s, ({i} : Set ℕ).indicator (fun _ ↦ robbinsTailTerm i) m) := by
        ext m; exact Finset.sum_insert ha
      rw [hcongr]
      exact ((integrable_const (robbinsTailTerm a)).indicator (measurableSet_singleton a)).add ih
  let f₂ : ℕ → ℝ := {m : ℕ | 56 ≤ m}.indicator robbinsTailTerm
  have hf₂_nn : ∀ m : ℕ, 0 ≤ f₂ m := fun m ↦ by
    dsimp only [f₂]
    by_cases hm : 56 ≤ m
    · rw [Set.indicator_of_mem (show m ∈ {k : ℕ | 56 ≤ k} from hm)]
      exact hge56 m hm
    · rw [Set.indicator_of_notMem (show m ∉ {k : ℕ | 56 ≤ k} from hm)]
  have hint₂ : Integrable f₂ (shiftedGeometricMeasure q₀) := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf₂_nn),
      lintegral_countable' fun m ↦ ENNReal.ofReal (f₂ m)]
    have hterm : (fun m : ℕ ↦ ENNReal.ofReal (f₂ m) * shiftedGeometricMeasure q₀ {m}) =
        fun m : ℕ ↦ ENNReal.ofReal
          (if 56 ≤ m then robbinsTailTerm m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)) else 0) := by
      ext m
      by_cases hm : 56 ≤ m
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have hfm : f₂ (k + 1) = robbinsTailTerm (k + 1) :=
          Set.indicator_of_mem (show k + 1 ∈ {j : ℕ | 56 ≤ j} from hm) _
        rw [hfm, shiftedGeometricMeasure_singleton hq_ne k]
        simp only [hm, ↓reduceIte, Nat.add_sub_cancel, ← ENNReal.ofReal_mul (hge56 (k + 1) hm)]
      · have hfm : f₂ m = 0 := Set.indicator_of_notMem (show m ∉ {k : ℕ | 56 ≤ k} from hm) _
        simp [hfm, hm]
    have hsumm₂ : Summable fun m : ℕ ↦
        if 56 ≤ m then robbinsTailTerm m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)) else 0 := by
      rw [← summable_nat_add_iff 56]
      refine ((summable_nat_add_iff 56).mpr (summable_robbinsTailTerm_geom hq₀)).congr fun k ↦ ?_
      simp [show 3 ≤ k + 56 by omega, show 56 ≤ k + 56 by omega]
    rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ by
        split_ifs with hm
        · exact mul_nonneg (hge56 m hm) (by positivity)
        · exact le_rfl)
      hsumm₂]
    exact ENNReal.ofReal_lt_top
  refine (hint₁.add hint₂).congr (ae_of_all _ fun m ↦ ?_)
  dsimp only [Pi.add_apply, f₁, f₂]
  by_cases hm3 : 3 ≤ m
  · rw [Set.indicator_of_mem (show m ∈ {k : ℕ | 3 ≤ k} from hm3)]
    by_cases hm56 : 56 ≤ m
    · rw [Set.indicator_of_mem (show m ∈ {k : ℕ | 56 ≤ k} from hm56),
        Finset.sum_eq_zero (fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          exact Set.indicator_of_notMem (by simp; omega) _), zero_add]
    · rw [Set.indicator_of_notMem (show m ∉ {k : ℕ | 56 ≤ k} from hm56), add_zero,
        Finset.sum_eq_single m
          (fun i _ him ↦ Set.indicator_of_notMem (by simp [him.symm]) _)
          (fun hm_not ↦ False.elim (hm_not (Finset.mem_Ico.mpr ⟨hm3, by omega⟩))),
        Set.indicator_of_mem (Set.mem_singleton m)]
  · rw [Set.indicator_of_notMem (show m ∉ {k : ℕ | 3 ≤ k} from hm3),
      Set.indicator_of_notMem (show m ∉ {k : ℕ | 56 ≤ k} by simp; omega), add_zero]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_Ico] at hi
      exact Set.indicator_of_notMem (by simp; omega) _

/-- Series evaluation of `E_{T ~ Geometric(q_0)}[robbinsTailTerm T · 1_{T ≥ 3}]`. -/
theorem integral_robbinsTailTerm_shiftedGeometricMeasure {q₀ : unitInterval}
    (hq₀ : 0 < (q₀ : ℝ)) :
    (∫ T : ℕ, {m : ℕ | 3 ≤ m}.indicator robbinsTailTerm T ∂shiftedGeometricMeasure q₀) =
      ∑' m : ℕ, if 3 ≤ m then robbinsTailTerm m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ))
        else 0 := by
  have hq_ne : q₀ ≠ 0 := unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp hq₀)
  have h1q : 0 ≤ 1 - (q₀ : ℝ) := sub_nonneg.mpr q₀.2.2
  rw [MeasureTheory.integral_countable (integrable_robbinsTailTerm_shiftedGeometricMeasure hq₀)]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : 3 ≤ m
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hind : {j : ℕ | 3 ≤ j}.indicator robbinsTailTerm (k + 1) = robbinsTailTerm (k + 1) :=
      Set.indicator_of_mem hm _
    simp only [hind, hm, ↓reduceIte, smul_eq_mul, Measure.real_def,
      shiftedGeometricMeasure_singleton hq_ne k, Nat.add_sub_cancel,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 - (q₀ : ℝ)) ^ k * (q₀ : ℝ))]
    ring
  · have hind : {k : ℕ | 3 ≤ k}.indicator robbinsTailTerm m = 0 :=
      Set.indicator_of_notMem hm _
    rw [hind]
    simp [hm]

/-- Exact evaluation of the `T = 1, 2` segment-MSE terms in Eq. (22)
(`main.tex:655-656`): since `Γ(1 / 2) = √π` and `Γ(3 / 2) = √π / 2`, the linear coefficient is
`c_1 = 3 - √(2 / π) - √π` (rather than `3 - √(2 / π) - 2 √π`). -/
theorem thm1_c1_gamma_eval (q₀ : unitInterval) :
    2 * (q₀ : ℝ) * (1 - √2 / Real.Gamma (1 / 2)) +
      2 * (q₀ : ℝ) * (1 - (q₀ : ℝ)) * (2 - 2 * Real.Gamma (3 / 2)) =
    2 * ((q₀ : ℝ) * (3 - √(2 / Real.pi) - √Real.pi) + (q₀ : ℝ) ^ 2 * (√Real.pi - 2)) := by
  have hg32 : Real.Gamma (3 / 2 : ℝ) = √Real.pi / 2 := by
    have h1 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [Real.Gamma_one_half_eq, hg32, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-! ### Repaired Theorem 1: Finite-sample Genie-Aided ML MSE lower bounds -/

/-- **Sharp Untruncated Genie-Aided ML MSE Lower Bound**: by subadditivity of `speckleSegmentMSE`
across boundary splits (`bernoulli_segMSE_ge_limit`), the finite-sample Genie-Aided ML MSE is
bounded below by `2 q_0 η^2 (q_0 c_1 + q_0^2 c_2 + E[robbinsTailTerm T · 1_{T ≥ 3}])`
for every sample size `n ≥ 1`. -/
theorem thm_MSE_lower_bound_sharp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {xm xM : ℝ} (hxm : 0 < xm)
    {πc : Measure ℝ} [IsProbabilityMeasure πc] [NullSingletonClass πc]
    (hsupp : πc (Set.Icc xm xM)ᶜ = 0)
    {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    {X W : ℕ → Ω → ℝ}
    (hX : HasLaw (fun ω k ↦ X k ω)
      (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)) P)
    (hW : HasLaw (fun ω k ↦ W k ω) (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ W k ω) P)
    {n : ℕ} (hn : 1 ≤ n) :
    let η_sq : ℝ := ∫ ω, (X 0 ω) ^ 2 ∂P
    let c₁ : ℝ := 3 - √(2 / Real.pi) - √Real.pi
    let c₂ : ℝ := √Real.pi - 2
    2 * (q₀ : ℝ) * η_sq * ((q₀ : ℝ) * c₁ + (q₀ : ℝ) ^ 2 * c₂ +
        ∫ T : ℕ, {m : ℕ | 3 ≤ m}.indicator robbinsTailTerm T ∂shiftedGeometricMeasure q₀) ≤
      ∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n,
        (X i ω - genieMLEstimator (fun j : Fin n ↦ X j ω)
          (fun j : Fin n ↦ X j ω * W j ω) i) ^ 2 ∂P := by
  intro η_sq c₁ c₂
  have heta : η_sq = ∫ x, x ^ 2 ∂πc := integral_sq_stationary_marginal q₀ hX 0
  have heta_nn : 0 ≤ ∫ x, x ^ 2 ∂πc :=
    (sq_nonneg xm).trans (integral_sq_bounds_of_supp hxm.le hsupp).2.1
  rw [genieML_mse_eq_bernoulli hxm hsupp q₀ hX hW hindep hn, heta,
    integral_robbinsTailTerm_shiftedGeometricMeasure hq₀]
  have h1 := bernoulli_segMSE_ge_limit hq₀ hn
  have h2 := tsum_speckleSegmentMSE_geom_ge hq₀
  have hcomb : (q₀ : ℝ) * (2 * ((q₀ : ℝ) * c₁ + (q₀ : ℝ) ^ 2 * c₂ +
      ∑' m : ℕ, if 3 ≤ m then robbinsTailTerm m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ))
        else 0)) ≤
      (1 / (n : ℝ)) * ∑ b : Fin (n - 1) → Bool,
        weightBool q₀ b * ((boolRuns b).map speckleSegmentMSE).sum :=
    (mul_le_mul_of_nonneg_left h2 hq₀.le).trans h1
  have hmul := mul_le_mul_of_nonneg_left hcomb heta_nn
  calc 2 * (q₀ : ℝ) * (∫ x, x ^ 2 ∂πc) * ((q₀ : ℝ) * c₁ + (q₀ : ℝ) ^ 2 * c₂ +
        ∑' m : ℕ, if 3 ≤ m then robbinsTailTerm m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ))
          else 0)
      = (∫ x, x ^ 2 ∂πc) * ((q₀ : ℝ) * (2 * ((q₀ : ℝ) * c₁ + (q₀ : ℝ) ^ 2 * c₂ +
          ∑' m : ℕ, if 3 ≤ m then robbinsTailTerm m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ))
            else 0))) := by ring
    _ ≤ (∫ x, x ^ 2 ∂πc) * ((1 / (n : ℝ)) * ∑ b : Fin (n - 1) → Bool,
          weightBool q₀ b * ((boolRuns b).map speckleSegmentMSE).sum) := hmul
    _ = ((∫ x, x ^ 2 ∂πc) / (n : ℝ)) * ∑ b : Fin (n - 1) → Bool,
          weightBool q₀ b * ((boolRuns b).map speckleSegmentMSE).sum := by ring

/-- **Repaired Theorem 1 (`main.tex:346-365`)**: finite-sample MSE
lower bound for the Genie-Aided ML despeckler under a stationary 1-Markov source with absolutely
continuous jump distribution `π_c` on `[x_m, x_M]` (`x_m > 0`) and independent `N(0, 1)`
multiplicative speckle noise, featuring exact `υ_n` (`upsilonTerm`) and sharp
`c_1 = 3 - √(2 / π) - √π`, `c_2 = √π - 2`. -/
theorem thm_MSE_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {xm xM : ℝ} (hxm : 0 < xm)
    {πc : Measure ℝ} [IsProbabilityMeasure πc] [NullSingletonClass πc]
    (hsupp : πc (Set.Icc xm xM)ᶜ = 0)
    {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    {X W : ℕ → Ω → ℝ}
    (hX : HasLaw (fun ω k ↦ X k ω)
      (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)) P)
    (hW : HasLaw (fun ω k ↦ W k ω) (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ W k ω) P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {n : ℕ} (hM₂ : 1 ≤ (n : ℝ) * (q₀ : ℝ) * (1 - ε))
    (hM₁ : 1 ≤ (n : ℝ) * (q₀ : ℝ) * ε) :
    let η_sq : ℝ := ∫ ω, (X 0 ω) ^ 2 ∂P
    let c₁ : ℝ := 3 - √(2 / Real.pi) - √Real.pi
    let c₂ : ℝ := √Real.pi - 2
    2 * (q₀ : ℝ) * η_sq * ((q₀ : ℝ) * c₁ + (q₀ : ℝ) ^ 2 * c₂ +
        ∫ T : ℕ, {m : ℕ | 3 ≤ m}.indicator robbinsTailTerm T ∂shiftedGeometricMeasure q₀) -
      upsilonTerm q₀ xM ε n ≤
      ∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n,
        (X i ω - genieMLEstimator (fun j : Fin n ↦ X j ω)
          (fun j : Fin n ↦ X j ω * W j ω) i) ^ 2 ∂P := by
  intro η_sq c₁ c₂
  have hn : 1 ≤ n := by
    by_contra! hn0
    obtain rfl : n = 0 := by omega
    simp at hM₂
    linarith
  have hsharp := thm_MSE_lower_bound_sharp hxm hsupp hq₀ hX hW hindep hn
  have hups := (upsilonTerm_guards_and_nonneg hq₀ (xM := xM) hε0 hε1 hM₂ hM₁).2.2.2.2
  linarith

/-- Immediate corollary of `thm_MSE_lower_bound` with the literal constant
`c_1 = 3 - √(2 / π) - 2 √π` printed in `main.tex:353`. -/
theorem thm_MSE_lower_bound_paper_c1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {xm xM : ℝ} (hxm : 0 < xm)
    {πc : Measure ℝ} [IsProbabilityMeasure πc] [NullSingletonClass πc]
    (hsupp : πc (Set.Icc xm xM)ᶜ = 0)
    {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    {X W : ℕ → Ω → ℝ}
    (hX : HasLaw (fun ω k ↦ X k ω)
      (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)) P)
    (hW : HasLaw (fun ω k ↦ W k ω) (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ W k ω) P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {n : ℕ} (hM₂ : 1 ≤ (n : ℝ) * (q₀ : ℝ) * (1 - ε))
    (hM₁ : 1 ≤ (n : ℝ) * (q₀ : ℝ) * ε) :
    let η_sq : ℝ := ∫ ω, (X 0 ω) ^ 2 ∂P
    let c₁_lit : ℝ := 3 - √(2 / Real.pi) - 2 * √Real.pi
    let c₂ : ℝ := √Real.pi - 2
    2 * (q₀ : ℝ) * η_sq * ((q₀ : ℝ) * c₁_lit + (q₀ : ℝ) ^ 2 * c₂ +
        ∫ T : ℕ, {m : ℕ | 3 ≤ m}.indicator robbinsTailTerm T ∂shiftedGeometricMeasure q₀) -
      upsilonTerm q₀ xM ε n ≤
      ∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n,
        (X i ω - genieMLEstimator (fun j : Fin n ↦ X j ω)
          (fun j : Fin n ↦ X j ω * W j ω) i) ^ 2 ∂P := by
  intro η_sq c₁_lit c₂
  have hmain := thm_MSE_lower_bound hxm hsupp hq₀ hX hW hindep hε0 hε1 hM₂ hM₁
  have heta_nn : 0 ≤ η_sq := by
    rw [show η_sq = ∫ x, x ^ 2 ∂πc from integral_sq_stationary_marginal q₀ hX 0]
    exact (sq_nonneg xm).trans (integral_sq_bounds_of_supp hxm.le hsupp).2.1
  have hc1 := c1_paper_lt_sharp.le
  have hfac : 0 ≤ 2 * (q₀ : ℝ) * η_sq * (q₀ : ℝ) := by positivity
  nlinarith

/-- **Direct Finite-Sample Chernoff-Renewal Truncation Lower Bound** (Section 4,
Eq. (17) & Eq. (28)): lower-bounds the finite-horizon Genie-Aided
ML MSE directly from prefix renewal coupling (`bernoulli_segMSE_sum_ge`) and `M`-segment Chernoff
truncation (`truncated_geom_segMSE_sum_ge`) at `M = ⌊n q_0 (1 - ε)⌋₊`. -/
theorem thm_MSE_lower_bound_renewal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {xm xM : ℝ} (hxm : 0 < xm)
    {πc : Measure ℝ} [IsProbabilityMeasure πc] [NullSingletonClass πc]
    (hsupp : πc (Set.Icc xm xM)ᶜ = 0)
    {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    {X W : ℕ → Ω → ℝ}
    (hX : HasLaw (fun ω k ↦ X k ω)
      (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)) P)
    (hW : HasLaw (fun ω k ↦ W k ω) (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ W k ω) P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {n : ℕ} (hM₂ : 1 ≤ (n : ℝ) * (q₀ : ℝ) * (1 - ε)) :
    let η_sq : ℝ := ∫ ω, (X 0 ω) ^ 2 ∂P
    let M : ℕ := ⌊(n : ℝ) * (q₀ : ℝ) * (1 - ε)⌋₊
    let t₂ : ℝ := (n : ℝ) / (M : ℝ) - 1 / (q₀ : ℝ)
    let c₁ : ℝ := 3 - √(2 / Real.pi) - √Real.pi
    let c₂ : ℝ := √Real.pi - 2
    ((M : ℝ) / (n : ℝ)) * (2 * η_sq * ((q₀ : ℝ) * c₁ + (q₀ : ℝ) ^ 2 * c₂ +
        ∫ T : ℕ, {m : ℕ | 3 ≤ m}.indicator robbinsTailTerm T ∂shiftedGeometricMeasure q₀)) -
      (2 * η_sq / (n : ℝ)) * ((n : ℝ) + (1 + (q₀ : ℝ) * t₂) / ((q₀ : ℝ) ^ 2 * t₂)) *
        Real.exp (-(M : ℝ) * ((q₀ : ℝ) * t₂ + Real.log (1 / (1 + (q₀ : ℝ) * t₂)))) ≤
      ∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n,
        (X i ω - genieMLEstimator (fun j : Fin n ↦ X j ω)
          (fun j : Fin n ↦ X j ω * W j ω) i) ^ 2 ∂P := by
  intro η_sq M t₂ c₁ c₂
  have hn : 1 ≤ n := by
    by_contra! hn0
    obtain rfl : n = 0 := by omega
    simp at hM₂
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hM₂).ne'
  have hM_lt : (M : ℝ) < (n : ℝ) * (q₀ : ℝ) := by
    have hle : (M : ℝ) ≤ (n : ℝ) * (q₀ : ℝ) * (1 - ε) :=
      Nat.floor_le (by linarith : 0 ≤ (n : ℝ) * (q₀ : ℝ) * (1 - ε))
    have hpos : 0 < (n : ℝ) * (q₀ : ℝ) * ε := mul_pos (mul_pos hn_pos hq₀) hε0
    linarith
  have heta : η_sq = ∫ x, x ^ 2 ∂πc := integral_sq_stationary_marginal q₀ hX 0
  have heta_nn : 0 ≤ η_sq := by
    rw [heta]
    exact (sq_nonneg xm).trans (integral_sq_bounds_of_supp hxm.le hsupp).2.1
  rw [genieML_mse_eq_bernoulli hxm hsupp q₀ hX hW hindep hn, ← heta,
    integral_robbinsTailTerm_shiftedGeometricMeasure hq₀]
  have htrunc := truncated_geom_segMSE_sum_ge hq₀ hM_pos hn hM_lt
  have hbern :
      ∑ t ∈ Finset.univ.filter (fun t : Fin M → Fin n ↦
          (∀ r, 1 ≤ (t r : ℕ)) ∧ ∑ r, (t r : ℕ) ≤ n - 1),
        (∏ r : Fin M, (1 - (q₀ : ℝ)) ^ ((t r : ℕ) - 1) * (q₀ : ℝ)) *
          ∑ r : Fin M, speckleSegmentMSE (t r : ℕ) ≤
      ∑ b : Fin (n - 1) → Bool, weightBool q₀ b * ((boolRuns b).map speckleSegmentMSE).sum := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    simpa using bernoulli_segMSE_sum_ge q₀ M m
  have htsum := tsum_speckleSegmentMSE_geom_ge hq₀
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hstep1 : (M : ℝ) * (2 * ((q₀ : ℝ) * c₁ + (q₀ : ℝ) ^ 2 * c₂ +
      ∑' m : ℕ, if 3 ≤ m then robbinsTailTerm m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ))
        else 0)) -
      2 * ((n : ℝ) + (1 + (q₀ : ℝ) * t₂) / ((q₀ : ℝ) ^ 2 * t₂)) *
        Real.exp (-(M : ℝ) * ((q₀ : ℝ) * t₂ + Real.log (1 / (1 + (q₀ : ℝ) * t₂)))) ≤
      ∑ b : Fin (n - 1) → Bool, weightBool q₀ b * ((boolRuns b).map speckleSegmentMSE).sum := by
    have hmul := mul_le_mul_of_nonneg_left htsum hM_nn
    linarith
  have hscale := mul_le_mul_of_nonneg_left hstep1 (div_nonneg heta_nn hn_pos.le)
  calc ((M : ℝ) / (n : ℝ)) * (2 * η_sq * ((q₀ : ℝ) * c₁ + (q₀ : ℝ) ^ 2 * c₂ +
        ∑' m : ℕ, if 3 ≤ m then robbinsTailTerm m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ))
          else 0)) -
        (2 * η_sq / (n : ℝ)) * ((n : ℝ) + (1 + (q₀ : ℝ) * t₂) / ((q₀ : ℝ) ^ 2 * t₂)) *
          Real.exp (-(M : ℝ) * ((q₀ : ℝ) * t₂ + Real.log (1 / (1 + (q₀ : ℝ) * t₂))))
      = (η_sq / (n : ℝ)) * ((M : ℝ) * (2 * ((q₀ : ℝ) * c₁ + (q₀ : ℝ) ^ 2 * c₂ +
          ∑' m : ℕ, if 3 ≤ m then robbinsTailTerm m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ))
            else 0)) -
        2 * ((n : ℝ) + (1 + (q₀ : ℝ) * t₂) / ((q₀ : ℝ) ^ 2 * t₂)) *
          Real.exp (-(M : ℝ) * ((q₀ : ℝ) * t₂ + Real.log (1 / (1 + (q₀ : ℝ) * t₂))))) := by
          ring
    _ ≤ (η_sq / (n : ℝ)) * ∑ b : Fin (n - 1) → Bool,
          weightBool q₀ b * ((boolRuns b).map speckleSegmentMSE).sum := hscale

/-! ### Repaired Corollary 1: `O(n^{-1/4})` convergence of `υ_n` -/

/-- **Repaired Corollary 1 (`main.tex:400-408` & `772-811`)**:
setting `ε_n = (n q_0)^{-1/4}`, the error sequence `υ_n = upsilonTerm q₀ xM ε_n n` satisfies
`υ_n = O(n^{-1/4})` as `n → ∞`, and eventually both the sharp `+ q_0^2 c_2`
(`c_1 = 3 - √(2 / π) - √π`) bound and the literal `- q_0^2 c_2` (`c_1 = 3 - √(2 / π) - 2 √π`)
bound hold. -/
theorem cor_mse_bound_convergence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {xm xM : ℝ} (hxm : 0 < xm)
    {πc : Measure ℝ} [IsProbabilityMeasure πc] [NullSingletonClass πc]
    (hsupp : πc (Set.Icc xm xM)ᶜ = 0)
    {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    {X W : ℕ → Ω → ℝ}
    (hX : HasLaw (fun ω k ↦ X k ω)
      (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)) P)
    (hW : HasLaw (fun ω k ↦ W k ω) (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ W k ω) P) :
    let η_sq : ℝ := ∫ ω, (X 0 ω) ^ 2 ∂P
    let υ : ℕ → ℝ := fun n ↦ upsilonTerm q₀ xM (((n : ℝ) * (q₀ : ℝ)) ^ (-(1 / 4 : ℝ))) n
    let c₁ : ℝ := 3 - √(2 / Real.pi) - √Real.pi
    let c₁_lit : ℝ := 3 - √(2 / Real.pi) - 2 * √Real.pi
    let c₂ : ℝ := √Real.pi - 2
    (υ =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) ∧
      (∀ᶠ n : ℕ in atTop,
        2 * (q₀ : ℝ) * η_sq * ((q₀ : ℝ) * c₁ + (q₀ : ℝ) ^ 2 * c₂ +
            ∫ T : ℕ, {m : ℕ | 3 ≤ m}.indicator robbinsTailTerm T ∂shiftedGeometricMeasure q₀) -
          υ n ≤
          ∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n,
            (X i ω - genieMLEstimator (fun j : Fin n ↦ X j ω)
              (fun j : Fin n ↦ X j ω * W j ω) i) ^ 2 ∂P) ∧
      (∀ᶠ n : ℕ in atTop,
        2 * (q₀ : ℝ) * η_sq * ((q₀ : ℝ) * c₁_lit - (q₀ : ℝ) ^ 2 * c₂ +
            ∫ T : ℕ, {m : ℕ | 3 ≤ m}.indicator robbinsTailTerm T ∂shiftedGeometricMeasure q₀) -
          υ n ≤
          ∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n,
            (X i ω - genieMLEstimator (fun j : Fin n ↦ X j ω)
              (fun j : Fin n ↦ X j ω * W j ω) i) ^ 2 ∂P) := by
  intro η_sq υ c₁ c₁_lit c₂
  refine ⟨upsilonTerm_isBigO hq₀ xM, ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (16 / (q₀ : ℝ))
  have hev : ∀ᶠ n : ℕ in atTop,
      let ε : ℝ := ((n : ℝ) * (q₀ : ℝ)) ^ (-(1 / 4 : ℝ))
      0 < ε ∧ ε < 1 ∧ 1 ≤ (n : ℝ) * (q₀ : ℝ) * (1 - ε) ∧ 1 ≤ (n : ℝ) * (q₀ : ℝ) * ε := by
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
    have hnN : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_max_le_left hn)
    have hx16 : 16 ≤ (n : ℝ) * (q₀ : ℝ) := by
      have hlt : 16 < (N₀ : ℝ) * (q₀ : ℝ) := (div_lt_iff₀ hq₀).mp hN₀
      nlinarith
    set x : ℝ := (n : ℝ) * (q₀ : ℝ)
    have hx_pos : 0 < x := by linarith
    let ε : ℝ := x ^ (-(1 / 4 : ℝ))
    have hε0 : 0 < ε := Real.rpow_pos_of_pos hx_pos _
    have h16_rpow : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      have h2 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h2, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2_le : (2 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
      rw [← h16_rpow]
      exact Real.rpow_le_rpow (by norm_num) hx16 (by norm_num)
    have hε_le : ε ≤ 1 / 2 := by
      dsimp only [ε]
      rw [Real.rpow_neg hx_pos.le, show (1 / 2 : ℝ) = 2⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2_le
    have hxε : x * ε = x ^ (3 / 4 : ℝ) := by
      calc x * ε = x ^ (1 : ℝ) * x ^ (-(1 / 4 : ℝ)) := by
            dsimp only [ε]
            rw [Real.rpow_one]
        _ = x ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hx_pos]
            norm_num
    have hxε_ge : 1 ≤ x * ε := by
      rw [hxε]
      exact Real.one_le_rpow (by linarith) (by norm_num)
    exact ⟨hε0, by linarith, by nlinarith, hxε_ge⟩
  have heta_nn : 0 ≤ η_sq := by
    rw [show η_sq = ∫ x, x ^ 2 ∂πc from integral_sq_stationary_marginal q₀ hX 0]
    exact (sq_nonneg xm).trans (integral_sq_bounds_of_supp hxm.le hsupp).2.1
  constructor
  · filter_upwards [hev] with n ⟨hε0, hε1, hM₂, hM₁⟩
    exact thm_MSE_lower_bound hxm hsupp hq₀ hX hW hindep hε0 hε1 hM₂ hM₁
  · filter_upwards [hev] with n ⟨hε0, hε1, hM₂, hM₁⟩
    have hsharp := thm_MSE_lower_bound hxm hsupp hq₀ hX hW hindep hε0 hε1 hM₂ hM₁
    have hcor := (cor1_paper_lt_sharp hq₀).le
    have hfac : 0 ≤ 2 * (q₀ : ℝ) * η_sq := by positivity
    nlinarith

/-! ### Genuine-carrier counterexample & joint-hypothesis non-vacuity -/

/-- **Counterexample to Theorem 1 & Corollary 1 for Support-Constrained Estimators**:
on `[x_m, x_M] = [1, 1001 / 1000]` with absolutely continuous uniform jump distribution
`π_c = TauCeti.Probability.uniformMeasure 1 (1001 / 1000)` and jump probability `q_0 = 1 / 1000`,
there exists a stationary 1-Markov process `X` and independent `N(0, 1)` speckle noise `W`
satisfying all standing hypotheses of Theorem 1 such that, for all sufficiently large `n` (with
`ε_n = (n q_0)^{-1/4}`), **every** measurable `[x_m, x_M]^n`-valued estimator `X̂` (including any
support-constrained BD-QMAP optimizer on `[x_m, x_M]^n` with known jump count `k(n)`) has MSE
strictly smaller than both the literal Theorem 1 bound (`c_1 = 3 - √(2 / π) - 2 √π`) and the
sharp Theorem 1 bound (`c_1 = 3 - √(2 / π) - √π`). -/
theorem thm1_constrained_counterexample :
    let xm : ℝ := 1
    let xM : ℝ := 1001 / 1000
    let q₀ : unitInterval := ⟨1 / 1000, by norm_num⟩
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (πc : Measure ℝ) (_ : IsProbabilityMeasure πc) (_ : NullSingletonClass πc)
      (X W : ℕ → Ω → ℝ),
      πc = TauCeti.Probability.uniformMeasure xm xM ∧
      πc (Set.Icc xm xM)ᶜ = 0 ∧
      HasLaw (fun ω k ↦ X k ω)
        (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)) P ∧
      HasLaw (fun ω k ↦ W k ω) (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) P ∧
      IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ W k ω) P ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ (Xhat : Ω → Fin n → ℝ), Measurable Xhat → (∀ ω i, Xhat ω i ∈ Set.Icc xm xM) →
          let ε_n : ℝ := ((n : ℝ) * (q₀ : ℝ)) ^ (-(1 / 4 : ℝ))
          let η_sq : ℝ := ∫ ω, (X 0 ω) ^ 2 ∂P
          ∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n, (X i ω - Xhat ω i) ^ 2 ∂P <
            2 * (q₀ : ℝ) * η_sq * ((q₀ : ℝ) * (3 - √(2 / Real.pi) - 2 * √Real.pi) +
                (q₀ : ℝ) ^ 2 * (√Real.pi - 2) +
                ∫ T : ℕ, {m : ℕ | 3 ≤ m}.indicator robbinsTailTerm T
                  ∂shiftedGeometricMeasure q₀) -
              upsilonTerm q₀ xM ε_n n := by
  intro xm xM q₀
  have hxm : 0 < xm := by norm_num [xm]
  have hxM : xm < xM := by norm_num [xm, xM]
  have hq₀ : (0 : ℝ) < (q₀ : ℝ) := by norm_num [q₀]
  obtain ⟨Ω, mΩ, P, hP, πc, hπc, hnull, X, W, hπ_eq, hsupp, hX, hW, hindep⟩ :=
    exists_canonicalMarkovSpeckleProcess hxm hxM q₀
  refine ⟨Ω, mΩ, P, hP, πc, hπc, hnull, X, W, hπ_eq, hsupp, hX, hW, hindep, ?_⟩
  have heta_ge : (1 : ℝ) ≤ ∫ ω, (X 0 ω) ^ 2 ∂P := by
    rw [integral_sq_stationary_marginal q₀ hX 0]
    simpa [xm] using (integral_sq_bounds_of_supp hxm.le hsupp).2.1
  have hbrack : (1 / 20 : ℝ) <
      (q₀ : ℝ) * (3 - √(2 / Real.pi) - 2 * √Real.pi) + (q₀ : ℝ) ^ 2 * (√Real.pi - 2) +
        ∫ T : ℕ, {m : ℕ | 3 ≤ m}.indicator robbinsTailTerm T ∂shiftedGeometricMeasure q₀ := by
    rw [integral_robbinsTailTerm_shiftedGeometricMeasure hq₀]
    exact literal_thm1_bracket_pos_at_milli
  have hlim_zero : Tendsto
      (fun n : ℕ ↦ upsilonTerm q₀ xM (((n : ℝ) * (q₀ : ℝ)) ^ (-(1 / 4 : ℝ))) n)
      atTop (nhds 0) :=
    (upsilonTerm_isBigO hq₀ xM).trans_tendsto
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  have hev_ups : ∀ᶠ n : ℕ in atTop,
      upsilonTerm q₀ xM (((n : ℝ) * (q₀ : ℝ)) ^ (-(1 / 4 : ℝ))) n < 1 / 20000 :=
    (tendsto_order.mp hlim_zero).2 (1 / 20000) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, hev_ups] with n hn1 hups Xhat hXhat_meas hXhat_mem
  have hmse_le := constrained_estimator_mse_le hxM.le hsupp q₀ hX hn1 Xhat hXhat_meas hXhat_mem
  have hdiff_sq : (xM - xm) ^ 2 = (1 / 1000000 : ℝ) := by norm_num [xm, xM]
  have hq₀_val : (q₀ : ℝ) = 1 / 1000 := rfl
  intro ε_n η_sq
  have hlhs : ∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n, (X i ω - Xhat ω i) ^ 2 ∂P ≤ 1 / 1000000 :=
    hmse_le.trans_eq hdiff_sq
  have hrhs_lead : (1 / 10000 : ℝ) <
      2 * (q₀ : ℝ) * η_sq * ((q₀ : ℝ) * (3 - √(2 / Real.pi) - 2 * √Real.pi) +
        (q₀ : ℝ) ^ 2 * (√Real.pi - 2) +
        ∫ T : ℕ, {m : ℕ | 3 ≤ m}.indicator robbinsTailTerm T ∂shiftedGeometricMeasure q₀) := by
    rw [hq₀_val]
    nlinarith
  linarith

private noncomputable def listArgmin {α : Type*} (cost : α → ℝ) (d : α) : List α → α
  | [] => d
  | [x] => x
  | x :: xs =>
      let best := listArgmin cost d xs
      if cost x ≤ cost best then x else best

private theorem mem_listArgmin {α : Type*} (cost : α → ℝ) (d : α) :
    ∀ (L : List α), L ≠ [] → listArgmin cost d L ∈ L
  | [], hne => False.elim (hne rfl)
  | [x], _ => by simp [listArgmin]
  | x :: y :: ys, _ => by
      have hmem := mem_listArgmin cost d (y :: ys) (List.cons_ne_nil _ _)
      change (if cost x ≤ cost (listArgmin cost d (y :: ys)) then x
        else listArgmin cost d (y :: ys)) ∈ x :: y :: ys
      split_ifs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x hmem

private theorem cost_listArgmin_le {α : Type*} (cost : α → ℝ) (d : α) :
    ∀ (L : List α), ∀ a ∈ L, cost (listArgmin cost d L) ≤ cost a
  | [], a, ha => by simp at ha
  | [x], a, ha => by simp only [List.mem_singleton] at ha; subst ha; simp [listArgmin]
  | x :: y :: ys, a, ha => by
      have hih := cost_listArgmin_le cost d (y :: ys)
      change cost (if cost x ≤ cost (listArgmin cost d (y :: ys)) then x
        else listArgmin cost d (y :: ys)) ≤ cost a
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha'
      · split_ifs with hle <;> [exact le_rfl; exact (not_le.mp hle).le]
      · split_ifs with hle
        · exact hle.trans (hih a (by simpa using ha'))
        · exact hih a (by simpa using ha')

private theorem measurable_listArgmin_cost {α β : Type*} [MeasurableSpace β]
    (cost : α → β → ℝ) (d : α) :
    ∀ (L : List α), L ≠ [] → (∀ a ∈ L, Measurable (cost a)) →
      Measurable (fun z ↦ cost (listArgmin (fun a ↦ cost a z) d L) z)
  | [], hne, _ => False.elim (hne rfl)
  | [x], _, hcost => hcost x (by simp)
  | x :: y0 :: ys, _, hcost => by
      have hxs : y0 :: ys ≠ [] := List.cons_ne_nil _ _
      have hcost_xs : ∀ a ∈ y0 :: ys, Measurable (cost a) :=
        fun a ha ↦ hcost a (List.mem_cons_of_mem x ha)
      have hm_best := measurable_listArgmin_cost cost d (y0 :: ys) hxs hcost_xs
      have hpred : MeasurableSet
          {z : β | cost x z ≤ cost (listArgmin (fun a ↦ cost a z) d (y0 :: ys)) z} :=
        measurableSet_le (hcost x (by simp)) hm_best
      have heq : (fun z ↦ cost (listArgmin (fun a ↦ cost a z) d (x :: y0 :: ys)) z) =
          fun z ↦ @ite ℝ (cost x z ≤ cost (listArgmin (fun a ↦ cost a z) d (y0 :: ys)) z)
            (Classical.dec _) (cost x z)
            (cost (listArgmin (fun a ↦ cost a z) d (y0 :: ys)) z) := by
        ext z
        change cost (if cost x z ≤ cost (listArgmin (fun a ↦ cost a z) d (y0 :: ys)) z then x
          else listArgmin (fun a ↦ cost a z) d (y0 :: ys)) z = _
        split_ifs <;> rfl
      rw [heq]
      exact @Measurable.ite _ _ _ _ _ _ _ (Classical.decPred _) hpred
        (hcost x (by simp)) hm_best

private theorem measurable_listArgmin_eval {α β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] (cost : α → β → ℝ) (d : α) :
    ∀ (L : List α), L ≠ [] → (∀ a ∈ L, Measurable (cost a)) →
      ∀ (f : α → β → γ), (∀ a ∈ L, Measurable (f a)) →
        Measurable (fun z ↦ f (listArgmin (fun a ↦ cost a z) d L) z)
  | [], hne, _, _, _ => False.elim (hne rfl)
  | [x], _, _, f, hf => hf x (by simp)
  | x :: y0 :: ys, _, hcost, f, hf => by
      have hxs : y0 :: ys ≠ [] := List.cons_ne_nil _ _
      have hcost_xs : ∀ a ∈ y0 :: ys, Measurable (cost a) :=
        fun a ha ↦ hcost a (List.mem_cons_of_mem x ha)
      have hf_xs : ∀ a ∈ y0 :: ys, Measurable (f a) :=
        fun a ha ↦ hf a (List.mem_cons_of_mem x ha)
      have hm_best_cost := measurable_listArgmin_cost cost d (y0 :: ys) hxs hcost_xs
      have hm_best_f := measurable_listArgmin_eval cost d (y0 :: ys) hxs hcost_xs f hf_xs
      have hpred : MeasurableSet
          {z : β | cost x z ≤ cost (listArgmin (fun a ↦ cost a z) d (y0 :: ys)) z} :=
        measurableSet_le (hcost x (by simp)) hm_best_cost
      have heq : (fun z ↦ f (listArgmin (fun a ↦ cost a z) d (x :: y0 :: ys)) z) =
          fun z ↦ @ite γ (cost x z ≤ cost (listArgmin (fun a ↦ cost a z) d (y0 :: ys)) z)
            (Classical.dec _) (f x z)
            (f (listArgmin (fun a ↦ cost a z) d (y0 :: ys)) z) := by
        ext z
        change f (if cost x z ≤ cost (listArgmin (fun a ↦ cost a z) d (y0 :: ys)) z then x
          else listArgmin (fun a ↦ cost a z) d (y0 :: ys)) z = _
        split_ifs <;> rfl
      rw [heq]
      exact @Measurable.ite _ _ _ _ _ _ _ (Classical.decPred _) hpred (hf x (by simp)) hm_best_f

private def defaultComp (n k : ℕ) (hn : 1 ≤ n) :
    Fin (k + 1) → Fin (n + 1) :=
  fun j ↦ if j.1 = 0 then ⟨n - k, by omega⟩ else ⟨1, by omega⟩

private def compFinset (n k : ℕ) : Finset (Fin (k + 1) → Fin (n + 1)) :=
  Finset.univ.filter fun lens : Fin (k + 1) → Fin (n + 1) ↦
    (∀ j, 1 ≤ (lens j).1) ∧ ∑ j, (lens j).1 = n

private theorem defaultComp_mem_compFinset (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    defaultComp n k hn ∈ compFinset n k := by
  rw [compFinset, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun j ↦ ?_, ?_⟩
  · by_cases hj : j.1 = 0 <;> simp [defaultComp, hj]; omega
  · dsimp only [defaultComp]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    omega

private theorem compFinset_toList_ne_nil (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    (compFinset n k).toList ≠ [] := by
  intro hemp
  have hmem : defaultComp n k hn ∈ (compFinset n k).toList :=
    Finset.mem_toList.mpr (defaultComp_mem_compFinset n k hn hk)
  rw [hemp] at hmem
  simp at hmem

private noncomputable def clampedVals (xm xM : ℝ) (n k : ℕ)
    (lens : Fin (k + 1) → Fin (n + 1)) (Y : Fin n → ℝ) (j : Fin (k + 1)) : ℝ :=
  max xm (min xM √((∑ l ∈ segInterval n (fun r ↦ (lens r).1) j, Y l ^ 2) / ((lens j).1 : ℝ)))

private noncomputable def clampedCost (xm xM : ℝ) (n k : ℕ)
    (lens : Fin (k + 1) → Fin (n + 1)) (Y : Fin n → ℝ) : ℝ :=
  ∑ j : Fin (k + 1), (((lens j).1 : ℝ) * Real.log (clampedVals xm xM n k lens Y j ^ 2) +
    (∑ l ∈ segInterval n (fun r ↦ (lens r).1) j, Y l ^ 2) /
      clampedVals xm xM n k lens Y j ^ 2)

private theorem measurable_clampedVals (xm xM : ℝ) (n k : ℕ)
    (lens : Fin (k + 1) → Fin (n + 1)) (j : Fin (k + 1)) :
    Measurable (fun Y : Fin n → ℝ ↦ clampedVals xm xM n k lens Y j) := by
  have hsum : Measurable (fun Y : Fin n → ℝ ↦
      ∑ l ∈ segInterval n (fun r ↦ (lens r).1) j, Y l ^ 2) :=
    Finset.measurable_sum _ fun l _ ↦ (measurable_pi_apply l).pow_const 2
  exact measurable_const.max (measurable_const.min ((hsum.div_const _).sqrt))

private theorem measurable_clampedCost (xm xM : ℝ) (n k : ℕ)
    (lens : Fin (k + 1) → Fin (n + 1)) :
    Measurable (fun Y : Fin n → ℝ ↦ clampedCost xm xM n k lens Y) := by
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hv := measurable_clampedVals xm xM n k lens j
  have hsum : Measurable (fun Y : Fin n → ℝ ↦
      ∑ l ∈ segInterval n (fun r ↦ (lens r).1) j, Y l ^ 2) :=
    Finset.measurable_sum _ fun l _ ↦ (measurable_pi_apply l).pow_const 2
  exact (measurable_const.mul ((hv.pow_const 2).log)).add (hsum.div (hv.pow_const 2))

private noncomputable def constrainedKnownJumpBDQMAP (xm xM : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) (_hk : k ≤ n - 1) (Y : Fin n → ℝ) : Fin n → ℝ :=
  let L := (compFinset n k).toList
  let best := listArgmin (fun lens ↦ clampedCost xm xM n k lens Y) (defaultComp n k hn) L
  piecewiseConstSeq (n := n) (fun j ↦ (best j).1) (clampedVals xm xM n k best Y)

private theorem measurable_constrainedKnownJumpBDQMAP (xm xM : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) (hk : k ≤ n - 1) :
    Measurable (constrainedKnownJumpBDQMAP xm xM hn k hk) := by
  let L := (compFinset n k).toList
  have hL : L ≠ [] := compFinset_toList_ne_nil n k hn hk
  rw [measurable_pi_iff]
  intro i
  refine measurable_listArgmin_eval (fun lens Y ↦ clampedCost xm xM n k lens Y)
    (defaultComp n k hn) L hL (fun lens _ ↦ measurable_clampedCost xm xM n k lens)
    (fun lens Y ↦ piecewiseConstSeq (n := n) (fun j ↦ (lens j).1)
      (clampedVals xm xM n k lens Y) i)
    (fun lens _ ↦ ?_)
  simp only [piecewiseConstSeq_def]
  exact measurable_clampedVals xm xM n k lens _

private theorem constrainedKnownJumpBDQMAP_mem (xm xM : ℝ) (hxmxM : xm ≤ xM) {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ n - 1) (Y : Fin n → ℝ) (i : Fin n) :
    constrainedKnownJumpBDQMAP xm xM hn k hk Y i ∈ Set.Icc xm xM := by
  dsimp only [constrainedKnownJumpBDQMAP]
  rw [piecewiseConstSeq_def]
  exact ⟨le_max_left _ _, max_le hxmxM (min_le_left _ _)⟩

private theorem constrainedKnownJumpBDQMAP_jump_le (xm xM : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) (hk : k ≤ n - 1) (Y : Fin n → ℝ) :
    jumpCount (constrainedKnownJumpBDQMAP xm xM hn k hk Y) ≤ k := by
  let L := (compFinset n k).toList
  have hL : L ≠ [] := compFinset_toList_ne_nil n k hn hk
  let best := listArgmin (fun lens ↦ clampedCost xm xM n k lens Y) (defaultComp n k hn) L
  have hbest_mem : best ∈ compFinset n k :=
    Finset.mem_toList.mp (mem_listArgmin _ _ L hL)
  rw [compFinset, Finset.mem_filter] at hbest_mem
  exact jumpCount_piecewiseConstSeq_le (fun j ↦ (best j).1) hbest_mem.2.1 _

private theorem constrainedKnownJumpBDQMAP_min {xm xM : ℝ} (hxm : 0 < xm) (hxmxM : xm ≤ xM)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ n - 1) (Y : Fin n → ℝ)
    {u : Fin n → ℝ} (hu_mem : ∀ i, u i ∈ Set.Icc xm xM) (hju : jumpCount u = k) :
    ∑ i : Fin n, (Real.log (constrainedKnownJumpBDQMAP xm xM hn k hk Y i ^ 2) +
        Y i ^ 2 / constrainedKnownJumpBDQMAP xm xM hn k hk Y i ^ 2) ≤
      ∑ i : Fin n, (Real.log (u i ^ 2) + Y i ^ 2 / u i ^ 2) := by
  let L := (compFinset n k).toList
  have hL : L ≠ [] := compFinset_toList_ne_nil n k hn hk
  let best := listArgmin (fun lens ↦ clampedCost xm xM n k lens Y) (defaultComp n k hn) L
  have hbest_mem : best ∈ compFinset n k :=
    Finset.mem_toList.mp (mem_listArgmin _ _ L hL)
  rw [compFinset, Finset.mem_filter] at hbest_mem
  obtain ⟨k', lens', vals', hk', hlen', hsum', hu_eq⟩ := exists_runDecomposition hn u
  subst hju
  have hlens_le : ∀ j : Fin (k' + 1), lens' j ≤ n := fun j ↦
    hsum' ▸ Finset.single_le_sum (f := lens') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  let lensFin : Fin (k' + 1) → Fin (n + 1) := fun j ↦ ⟨lens' j, Nat.lt_succ_of_le (hlens_le j)⟩
  let lensFinCast : Fin (jumpCount u + 1) → Fin (n + 1) :=
    fun j ↦ lensFin (j.cast (congrArg (· + 1) hk'.symm))
  have hlensFin_mem : lensFinCast ∈ compFinset n (jumpCount u) := by
    rw [compFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j ↦ hlen' _, ?_⟩
    calc ∑ j : Fin (jumpCount u + 1), (lensFinCast j).1
        = ∑ j : Fin (k' + 1), lens' j := by
          refine Fintype.sum_equiv (finCongr (congrArg (· + 1) hk'.symm)) _ _ fun j ↦ rfl
      _ = n := hsum'
  have hbest_le : clampedCost xm xM n (jumpCount u) best Y ≤
      clampedCost xm xM n (jumpCount u) lensFinCast Y :=
    cost_listArgmin_le (fun lens ↦ clampedCost xm xM n (jumpCount u) lens Y)
      (defaultComp n (jumpCount u) hn) L lensFinCast (Finset.mem_toList.mpr hlensFin_mem)
  have hbest_eq :
      ∑ i : Fin n, (Real.log (constrainedKnownJumpBDQMAP xm xM hn (jumpCount u) hk Y i ^ 2) +
        Y i ^ 2 / constrainedKnownJumpBDQMAP xm xM hn (jumpCount u) hk Y i ^ 2) =
      clampedCost xm xM n (jumpCount u) best Y := by
    have hdef : constrainedKnownJumpBDQMAP xm xM hn (jumpCount u) hk Y =
        piecewiseConstSeq (n := n) (fun j ↦ (best j).1)
          (clampedVals xm xM n (jumpCount u) best Y) := rfl
    rw [hdef, sum_eq_sum_segInterval (fun j ↦ (best j).1) hbest_mem.2.2]
    dsimp only [clampedCost]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hseg : ∑ l ∈ segInterval n (fun r ↦ (best r).1) j,
          (Real.log (piecewiseConstSeq (fun r ↦ (best r).1)
              (clampedVals xm xM n (jumpCount u) best Y) l ^ 2) +
            Y l ^ 2 / piecewiseConstSeq (fun r ↦ (best r).1)
              (clampedVals xm xM n (jumpCount u) best Y) l ^ 2) =
        ∑ l ∈ segInterval n (fun r ↦ (best r).1) j,
          (Real.log (clampedVals xm xM n (jumpCount u) best Y j ^ 2) +
            Y l ^ 2 / clampedVals xm xM n (jumpCount u) best Y j ^ 2) :=
      Finset.sum_congr rfl fun l hl ↦ by
        rw [piecewiseConstSeq_apply_mem (fun r ↦ (best r).1) hbest_mem.2.2 _ hl]
    rw [hseg, Finset.sum_add_distrib, Finset.sum_const,
      card_segInterval (fun r ↦ (best r).1) hbest_mem.2.2 j, nsmul_eq_mul, Finset.sum_div]
  have hu_ge : clampedCost xm xM n (jumpCount u) lensFinCast Y ≤
      ∑ i : Fin n, (Real.log (u i ^ 2) + Y i ^ 2 / u i ^ 2) := by
    have hcast_eq : clampedCost xm xM n (jumpCount u) lensFinCast Y =
        clampedCost xm xM n k' lensFin Y := by
      dsimp only [clampedCost]
      refine Fintype.sum_equiv (finCongr (congrArg (· + 1) hk'.symm)) _ _ fun j ↦ ?_
      have hseg_eq : segInterval n (fun r ↦ (lensFinCast r).1) j =
          segInterval n (fun r ↦ (lensFin r).1) (j.cast (congrArg (· + 1) hk'.symm)) := by
        ext l
        simp only [mem_segInterval, segStart_def]
        have hs : ∑ i : Fin (jumpCount u + 1), (if i < j then (lensFinCast i).1 else 0) =
            ∑ i : Fin (k' + 1),
              (if i < j.cast (congrArg (· + 1) hk'.symm) then (lensFin i).1 else 0) :=
          Fintype.sum_equiv (finCongr (congrArg (· + 1) hk'.symm)) _ _ fun i ↦ by
            simp only [Fin.lt_def, finCongr_apply, Fin.val_cast]; rfl
        rw [hs]
      dsimp only [clampedVals]
      rw [hseg_eq]
      rfl
    rw [hcast_eq, sum_eq_sum_segInterval lens' hsum']
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hseg_u : ∑ l ∈ segInterval n lens' j, (Real.log (u l ^ 2) + Y l ^ 2 / u l ^ 2) =
        (lens' j : ℝ) * Real.log (vals' j ^ 2) +
          (∑ l ∈ segInterval n lens' j, Y l ^ 2) / vals' j ^ 2 := by
      have hcon : ∑ l ∈ segInterval n lens' j, (Real.log (u l ^ 2) + Y l ^ 2 / u l ^ 2) =
          ∑ l ∈ segInterval n lens' j, (Real.log (vals' j ^ 2) + Y l ^ 2 / vals' j ^ 2) :=
        Finset.sum_congr rfl fun l hl ↦ by
          rw [hu_eq, piecewiseConstSeq_apply_mem lens' hsum' vals' hl]
      rw [hcon, Finset.sum_add_distrib, Finset.sum_const,
        card_segInterval lens' hsum' j, nsmul_eq_mul, Finset.sum_div]
    have hvals_mem : vals' j ∈ Set.Icc xm xM := by
      have hne : (segInterval n lens' j).Nonempty := by
        rw [← Finset.card_pos, card_segInterval lens' hsum' j]
        exact hlen' j
      obtain ⟨l, hl⟩ := hne
      have hul := hu_mem l
      rwa [hu_eq, piecewiseConstSeq_apply_mem lens' hsum' vals' hl] at hul
    have hm_pos : (0 : ℝ) < (lens' j : ℝ) := Nat.cast_pos.mpr (hlen' j)
    have hS_nn : 0 ≤ ∑ l ∈ segInterval n lens' j, Y l ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hclamped := (scalar_segObj_ge_clamped hm_pos hS_nn hxm hxmxM hvals_mem).2
    have hseg_eq : segInterval n (fun r ↦ (lensFin r).1) j = segInterval n lens' j := rfl
    dsimp only [clampedVals]
    rw [hseg_eq, hseg_u]
    exact hclamped
  linarith

/-- **Explicit Known-`k(n)` Support-Constrained BD-QMAP Counterexample to Theorem 1 & Corollary 1**:
on `[x_m, x_M] = [1, 1001 / 1000]` with `π_c = Uniform(1, 1001 / 1000)` and `q_0 = 1 / 1000`,
there exists a stationary 1-Markov process `X` and independent `N(0, 1)` speckle noise `W` such
that, for all sufficiently large `n`, there exists a **measurable** `[x_m, x_M]^n`-valued
estimator `Xhat` minimizing the known-`k(n)` BD-QMAP objective (clamped to `[x_m, x_M]^n`) over all
`[x_m, x_M]^n`-valued sequences with `jumpCount u = k(n)`, and yet its MSE is strictly smaller
than the Theorem 1 / Corollary 1 lower bound. -/
theorem thm1_constrained_bdqmap_counterexample :
    let xm : ℝ := 1
    let xM : ℝ := 1001 / 1000
    let q₀ : unitInterval := ⟨1 / 1000, by norm_num⟩
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (πc : Measure ℝ) (_ : IsProbabilityMeasure πc) (_ : NullSingletonClass πc)
      (X W : ℕ → Ω → ℝ),
      πc = TauCeti.Probability.uniformMeasure xm xM ∧
      πc (Set.Icc xm xM)ᶜ = 0 ∧
      HasLaw (fun ω k ↦ X k ω)
        (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)) P ∧
      HasLaw (fun ω k ↦ W k ω) (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) P ∧
      IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ W k ω) P ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ (Xhat : Ω → Fin n → ℝ),
          Measurable Xhat ∧
          (∀ ω i, Xhat ω i ∈ Set.Icc xm xM) ∧
          (∀ ω, jumpCount (Xhat ω) ≤ jumpCount (fun i : Fin n ↦ X i ω)) ∧
          (∀ ω (u : Fin n → ℝ), (∀ i, u i ∈ Set.Icc xm xM) →
            jumpCount u = jumpCount (fun i : Fin n ↦ X i ω) →
            ∑ i : Fin n, (Real.log (Xhat ω i ^ 2) + (X i ω * W i ω) ^ 2 / Xhat ω i ^ 2) ≤
              ∑ i : Fin n, (Real.log (u i ^ 2) + (X i ω * W i ω) ^ 2 / u i ^ 2)) ∧
          let ε_n : ℝ := ((n : ℝ) * (q₀ : ℝ)) ^ (-(1 / 4 : ℝ))
          let η_sq : ℝ := ∫ ω, (X 0 ω) ^ 2 ∂P
          ∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n, (X i ω - Xhat ω i) ^ 2 ∂P <
            2 * (q₀ : ℝ) * η_sq * ((q₀ : ℝ) * (3 - √(2 / Real.pi) - 2 * √Real.pi) +
                (q₀ : ℝ) ^ 2 * (√Real.pi - 2) +
                ∫ T : ℕ, {m : ℕ | 3 ≤ m}.indicator robbinsTailTerm T
                  ∂shiftedGeometricMeasure q₀) -
              upsilonTerm q₀ xM ε_n n := by
  intro xm xM q₀
  have hxm : 0 < xm := by norm_num [xm]
  have hxM : xm < xM := by norm_num [xm, xM]
  have hq₀ : (0 : ℝ) < (q₀ : ℝ) := by norm_num [q₀]
  let πc : Measure ℝ := TauCeti.Probability.uniformMeasure xm xM
  let _ : IsProbabilityMeasure πc := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hxM
  let hnull : NullSingletonClass πc := ⟨fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply,
      measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]⟩
  have hsupp : πc (Set.Icc xm xM)ᶜ = 0 := by
    have hempty : (Set.Icc xm xM)ᶜ ∩ Set.Ioc xm xM = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioc,
        Set.mem_empty_iff_false, iff_false]; rintro ⟨h1, h2, h3⟩; exact h1 ⟨h2.le, h3⟩
    rw [TauCeti.Probability.uniformMeasure_apply, hempty, measure_empty, mul_zero]
  let μX : Measure (ℕ → ℝ) := TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)
  let μW : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let Ω : Type := (ℕ → ℝ) × (ℕ → ℝ)
  let P : Measure Ω := μX.prod μW
  let X : ℕ → Ω → ℝ := fun k ω ↦ if 0 < ω.1 k then ω.1 k else xm
  let W : ℕ → Ω → ℝ := fun k ω ↦ ω.2 k
  have hfst : HasLaw (Prod.fst : Ω → ℕ → ℝ) μX P := ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hsnd : HasLaw (Prod.snd : Ω → ℕ → ℝ) μW P := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hae_pos : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < ω.1 k := by
    refine ae_all_iff.mpr fun k ↦ ?_
    have hk_law := hasLaw_stationary_marginal q₀ hfst k
    have hnull_k : P {ω : Ω | ¬ ω.1 k ∈ Set.Icc xm xM} = 0 :=
      (hk_law.measure_eq isClosed_Icc.measurableSet.compl).trans hsupp
    exact (ae_iff.mpr hnull_k).mono fun ω hω ↦ lt_of_lt_of_le hxm hω.1
  have hX_ae : (fun ω k ↦ X k ω) =ᵐ[P] Prod.fst :=
    hae_pos.mono fun ω hω ↦ funext fun k ↦ ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hω k))
  have hX : HasLaw (fun ω k ↦ X k ω) μX P := hfst.congr hX_ae
  have hW : HasLaw (fun ω k ↦ W k ω) μW P := hsnd
  have hindep : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ W k ω) P :=
    ((indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr HasLaw.id).congr hX_ae.symm
      Filter.EventuallyEq.rfl
  refine ⟨Ω, inferInstance, P, inferInstance, πc, inferInstance, hnull, X, W,
    rfl, hsupp, hX, hW, hindep, ?_⟩
  have hmX : ∀ k, Measurable (X k) := fun k ↦
    ((measurable_pi_apply k).comp measurable_fst).ite
      (measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_fst))
      measurable_const
  have hmW : ∀ k, Measurable (W k) := fun k ↦ (measurable_pi_apply k).comp measurable_snd
  have heta_ge : (1 : ℝ) ≤ ∫ ω, (X 0 ω) ^ 2 ∂P := by
    rw [integral_sq_stationary_marginal q₀ hX 0]
    simpa [xm] using (integral_sq_bounds_of_supp hxm.le hsupp).2.1
  have hbrack : (1 / 20 : ℝ) <
      (q₀ : ℝ) * (3 - √(2 / Real.pi) - 2 * √Real.pi) + (q₀ : ℝ) ^ 2 * (√Real.pi - 2) +
        ∫ T : ℕ, {m : ℕ | 3 ≤ m}.indicator robbinsTailTerm T ∂shiftedGeometricMeasure q₀ := by
    rw [integral_robbinsTailTerm_shiftedGeometricMeasure hq₀]
    exact literal_thm1_bracket_pos_at_milli
  have hlim_zero : Tendsto
      (fun n : ℕ ↦ upsilonTerm q₀ xM (((n : ℝ) * (q₀ : ℝ)) ^ (-(1 / 4 : ℝ))) n)
      atTop (nhds 0) :=
    (upsilonTerm_isBigO hq₀ xM).trans_tendsto
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  have hev_ups : ∀ᶠ n : ℕ in atTop,
      upsilonTerm q₀ xM (((n : ℝ) * (q₀ : ℝ)) ^ (-(1 / 4 : ℝ))) n < 1 / 20000 :=
    (tendsto_order.mp hlim_zero).2 (1 / 20000) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, hev_ups] with n hn1 hups
  let Xvec : Ω → Fin n → ℝ := fun ω i ↦ X i.1 ω
  let Yvec : Ω → Fin n → ℝ := fun ω i ↦ X i.1 ω * W i.1 ω
  have hmXvec : Measurable Xvec := measurable_pi_iff.mpr fun i : Fin n ↦ hmX i.1
  have hmYvec : Measurable Yvec := measurable_pi_iff.mpr fun i : Fin n ↦ (hmX i.1).mul (hmW i.1)
  let Xhat : Ω → Fin n → ℝ := fun ω ↦
    constrainedKnownJumpBDQMAP xm xM hn1 (jumpCount (Xvec ω)) (jumpCount_le _) (Yvec ω)
  have hXhat_meas : Measurable Xhat := by
    intro s hs
    have hpre : Xhat ⁻¹' s =
        ⋃ k : ℕ, if hk : k ≤ n - 1 then
          {ω : Ω | jumpCount (Xvec ω) = k} ∩
            {ω : Ω | constrainedKnownJumpBDQMAP xm xM hn1 k hk (Yvec ω) ∈ s}
        else ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro hmem
        refine ⟨jumpCount (Xvec ω), ?_⟩
        simp only [jumpCount_le (Xvec ω), ↓reduceDIte]
        exact ⟨rfl, hmem⟩
      · rintro ⟨k, hk_eq⟩
        by_cases hk : k ≤ n - 1
        · simp only [hk, ↓reduceDIte] at hk_eq
          obtain ⟨rfl, hmem⟩ := hk_eq
          exact hmem
        · simp only [hk, ↓reduceDIte] at hk_eq
          exact hk_eq.elim
    rw [hpre]
    refine MeasurableSet.iUnion fun k ↦ ?_
    split_ifs with hk
    · have hm_jc_vec : Measurable (jumpCount : (Fin n → ℝ) → ℕ) := by
        classical
        have hfun : (jumpCount : (Fin n → ℝ) → ℕ) = fun u ↦ ∑ i : Fin (n - 1),
            if u ⟨i.1, by omega⟩ ≠ u ⟨i.1 + 1, by omega⟩ then (1 : ℕ) else 0 := by
          ext u; rw [jumpCount_def, Finset.card_filter]
        rw [hfun]
        refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
          (measurableSet_eq_fun (measurable_pi_apply (⟨i.1, by omega⟩ : Fin n))
            (measurable_pi_apply (⟨i.1 + 1, by omega⟩ : Fin n))).compl
          (measurable_const : Measurable fun _ : Fin n → ℝ ↦ (1 : ℕ)) measurable_const
      exact ((hm_jc_vec.comp hmXvec) (measurableSet_singleton k)).inter
        (((measurable_constrainedKnownJumpBDQMAP xm xM hn1 k hk).comp hmYvec) hs)
    · exact MeasurableSet.empty
  have hXhat_mem : ∀ ω i, Xhat ω i ∈ Set.Icc xm xM := fun ω i ↦
    constrainedKnownJumpBDQMAP_mem xm xM hxM.le hn1 _ _ (Yvec ω) i
  have hXhat_jump : ∀ ω, jumpCount (Xhat ω) ≤ jumpCount (fun i : Fin n ↦ X i ω) := fun ω ↦
    constrainedKnownJumpBDQMAP_jump_le xm xM hn1 _ _ (Yvec ω)
  have hXhat_min : ∀ ω (u : Fin n → ℝ), (∀ i, u i ∈ Set.Icc xm xM) →
      jumpCount u = jumpCount (fun i : Fin n ↦ X i ω) →
      ∑ i : Fin n, (Real.log (Xhat ω i ^ 2) + (X i ω * W i ω) ^ 2 / Xhat ω i ^ 2) ≤
        ∑ i : Fin n, (Real.log (u i ^ 2) + (X i ω * W i ω) ^ 2 / u i ^ 2) :=
    fun ω u hu hju ↦ constrainedKnownJumpBDQMAP_min hxm hxM.le hn1 _ _ (Yvec ω) hu hju
  have hmse_le := constrained_estimator_mse_le hxM.le hsupp q₀ hX hn1 Xhat hXhat_meas hXhat_mem
  have hdiff_sq : (xM - xm) ^ 2 = (1 / 1000000 : ℝ) := by norm_num [xm, xM]
  have hq₀_val : (q₀ : ℝ) = 1 / 1000 := rfl
  refine ⟨Xhat, hXhat_meas, hXhat_mem, hXhat_jump, hXhat_min, ?_⟩
  intro ε_n η_sq
  have hlhs : ∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n, (X i ω - Xhat ω i) ^ 2 ∂P ≤ 1 / 1000000 :=
    hmse_le.trans_eq hdiff_sq
  have hrhs_lead : (1 / 10000 : ℝ) <
      2 * (q₀ : ℝ) * η_sq * ((q₀ : ℝ) * (3 - √(2 / Real.pi) - 2 * √Real.pi) +
        (q₀ : ℝ) ^ 2 * (√Real.pi - 2) +
        ∫ T : ℕ, {m : ℕ | 3 ≤ m}.indicator robbinsTailTerm T ∂shiftedGeometricMeasure q₀) := by
    rw [hq₀_val]; nlinarith
  linarith

/-- **Joint Non-Vacuity of `thm_MSE_lower_bound`**: concrete instantiation on `[x_m, x_M] = [1, 2]`,
`π_c = TauCeti.Probability.uniformMeasure 1 2`, `q_0 = 1 / 2`, `ε = 1 / 2`, and `n = 8`
simultaneously satisfying every hypothesis of `thm_MSE_lower_bound`. -/
theorem nonvacuity_thm_MSE_lower_bound :
    let xm : ℝ := 1
    let xM : ℝ := 2
    let q₀ : unitInterval := ⟨1 / 2, by norm_num⟩
    let ε : ℝ := 1 / 2
    let n : ℕ := 8
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (πc : Measure ℝ) (_ : IsProbabilityMeasure πc) (_ : NullSingletonClass πc)
      (X W : ℕ → Ω → ℝ),
      0 < xm ∧ πc (Set.Icc xm xM)ᶜ = 0 ∧ 0 < (q₀ : ℝ) ∧
      HasLaw (fun ω k ↦ X k ω)
        (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)) P ∧
      HasLaw (fun ω k ↦ W k ω) (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) P ∧
      IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ W k ω) P ∧
      0 < ε ∧ ε < 1 ∧ 1 ≤ (n : ℝ) * (q₀ : ℝ) * (1 - ε) ∧ 1 ≤ (n : ℝ) * (q₀ : ℝ) * ε ∧
      2 * (q₀ : ℝ) * (∫ ω, (X 0 ω) ^ 2 ∂P) *
          ((q₀ : ℝ) * (3 - √(2 / Real.pi) - √Real.pi) + (q₀ : ℝ) ^ 2 * (√Real.pi - 2) +
            ∫ T : ℕ, {m : ℕ | 3 ≤ m}.indicator robbinsTailTerm T ∂shiftedGeometricMeasure q₀) -
        upsilonTerm q₀ xM ε n ≤
        ∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n,
          (X i ω - genieMLEstimator (X · ω) (fun j : Fin n ↦ X j ω * W j ω) i) ^ 2 ∂P := by
  intro xm xM q₀ ε n
  have hxm : 0 < xm := by norm_num [xm]
  have hxM : xm < xM := by norm_num [xm, xM]
  have hq₀ : 0 < (q₀ : ℝ) := by norm_num [q₀]
  have hε0 : 0 < ε := by norm_num [ε]
  have hε1 : ε < 1 := by norm_num [ε]
  have hM₂ : 1 ≤ (n : ℝ) * (q₀ : ℝ) * (1 - ε) := by norm_num [n, q₀, ε]
  have hM₁ : 1 ≤ (n : ℝ) * (q₀ : ℝ) * ε := by norm_num [n, q₀, ε]
  obtain ⟨Ω, mΩ, P, hP, πc, hπc, hnull, X, W, _, hsupp, hX, hW, hindep⟩ :=
    exists_canonicalMarkovSpeckleProcess hxm hxM q₀
  exact ⟨Ω, mΩ, P, hP, πc, hπc, hnull, X, W, hxm, hsupp, hq₀, hX, hW, hindep, hε0, hε1, hM₂,
    hM₁, thm_MSE_lower_bound hxm hsupp hq₀ hX hW hindep hε0 hε1 hM₂ hM₁⟩

end Papers.arxiv_2501_11860
