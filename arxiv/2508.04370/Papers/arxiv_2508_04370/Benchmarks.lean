module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Zanetti, Jacek Gondzio, "A
   factorisation-based regularised interior point method using the augmented system",
   arXiv:2508.04370 (v1), https://arxiv.org/abs/2508.04370. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.NormalEquations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-Law Scaling, Shifted Geometric Means, and Parallel Phase Speedup

This module formalizes under standard Lean axioms the complexity-scaling laws, Mittelmann
shifted geometric mean portfolio bounds, and multi-phase Amdahl parallel speedup relations from
Section 5 of Filippo Zanetti and Jacek Gondzio, *"A factorisation-based regularised interior
point method using the augmented system"*, `arXiv:2508.04370v1`:

1. **Log-log power-law scaling and crossover thresholds**: equivalence between log-log linear
   regression `Real.log T = ω * Real.log n + β` and power-law runtime `T = Real.exp β * n ^ ω`
   (`log_eq_linear_log_iff_rpow`, `forall_log_eq_linear_log_iff_rpow`), exact crossover
   threshold `powerLawCrossover c₁ c₂ ω₁ ω₂ = (c₁ / c₂) ^ (1 / (ω₂ - ω₁))`
   (`mul_rpow_eq_at_powerLawCrossover`, `mul_rpow_lt_iff_powerLawCrossover_lt`), and dominance of
   the augmented-system PyPSA exponent `0.97` over normal equations (`1.74`), IPX (`1.85`), and
   simplex (`2.94`).
2. **Mittelmann shifted geometric mean `G^σ` and virtual-best portfolio dominance**: equality of
   the radical definition `shiftedGeomMean` and the logarithmic-exponential formulation
   `shiftedGeomMeanExpLog` (`shiftedGeomMean_eq_shiftedGeomMeanExpLog`), idempotence, monotonicity,
   enclosure, the shifted AM–GM bound (`shiftedGeomMean_le_arithMean`), and strict dominance of
   `Optimization.virtualBestTime` whenever no single solver dominates across all instances
   (`shiftedGeomMean_virtualBestTime_lt_of_no_dominant`,
   `shiftedGeomMean_virtualBestTime_lt_virtualBest_shiftedGeomMean`), witnessed on `Fin 2`.
3. **Multi-phase Amdahl parallel speedup**: serial vs. parallel per-iteration runtimes
   (`serialIterTime`, `parallelIterTime`), overall iteration speedup `iterPhaseSpeedup` and serial
   factorisation fraction `factTimeFraction`, exact Amdahl law identity
   (`iterPhaseSpeedup_eq_amdahl`), strict Amdahl ceiling
   (`iterPhaseSpeedup_lt_inv_one_sub_factTimeFraction`), monotonicity in factorisation speedup
   (`iterPhaseSpeedup_mono_in_factSpeedup`), and thread-overhead slowdown
   (`iterPhaseSpeedup_lt_one_of_overhead`).

## Main declarations

- **Power-law scaling & PyPSA hierarchy**: `log_eq_linear_log_iff_rpow`,
  `forall_log_eq_linear_log_iff_rpow`, `powerLawCrossover`, `powerLawCrossover_pos`,
  `mul_rpow_eq_at_powerLawCrossover`, `mul_rpow_lt_iff_powerLawCrossover_lt`, `pypsaAugSysExp`,
  `pypsaNormEqExp`, `pypsaIpxExp`, `pypsaSimplexExp`, `pypsa_exponents_strict_hierarchy`,
  `pypsa_augSys_dominates_above_crossover`.
- **Shifted geometric mean & virtual-best dominance**: `shiftedGeomMean`,
  `shiftedGeomMeanExpLog`, `shiftedGeomMean_eq_shiftedGeomMeanExpLog`,
  `shiftedGeomMean_eq_shiftedGeomMeanExpLog_of_nonneg`, `shiftedGeomMean_const`,
  `shiftedGeomMean_mono`, `shiftedGeomMean_nonneg`, `shiftedGeomMean_bounds`,
  `shiftedGeomMean_strict_mono_of_exists_lt`, `shiftedGeomMean_le_arithMean`,
  `shiftedGeomMean_virtualBestTime_le`, `shiftedGeomMean_virtualBestTime_lt_of_no_dominant`,
  `shiftedGeomMean_virtualBestTime_lt_virtualBest_shiftedGeomMean`,
  `exists_shiftedGeomMean_virtualBestTime_lt_fin_two`.
- **Parallel phase speedup**: `serialIterTime`, `parallelIterTime`, `iterPhaseSpeedup`,
  `iterPhaseSpeedup_eq_relativeSpeedup`, `factTimeFraction`, `one_lt_iterPhaseSpeedup`,
  `iterPhaseSpeedup_le_speedup`, `iterPhaseSpeedup_lt_speedup`, `iterPhaseSpeedup_eq_amdahl`,
  `iterPhaseSpeedup_lt_inv_one_sub_factTimeFraction`, `iterPhaseSpeedup_mono_in_factSpeedup`,
  `iterPhaseSpeedup_lt_one_of_overhead`, `nonvacuity_benchmarks`.

## Source correspondence

- `main.tex` (`arXiv:2508.04370v1`), Section 5 (Results, lines 605–928).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_04370

/-! ### 1. Power-law scaling and PyPSA complexity crossover thresholds -/

section PowerLawComplexity

/-- Log-log linear equivalence for positive runtime `0 < T` and problem size `0 < n`:
`Real.log T = ω * Real.log n + β ↔ T = Real.exp β * n ^ ω`. -/
theorem log_eq_linear_log_iff_rpow {T n ω β : ℝ} (hT : 0 < T) (hn : 0 < n) :
    Real.log T = ω * Real.log n + β ↔ T = Real.exp β * n ^ ω := by
  refine ⟨fun hlog ↦ ?_, fun hEq ↦ ?_⟩
  · calc T = Real.exp (Real.log T) := (Real.exp_log hT).symm
      _ = Real.exp (ω * Real.log n + β) := by rw [hlog]
      _ = Real.exp β * Real.exp (Real.log n * ω) := by rw [Real.exp_add, mul_comm ω, mul_comm]
      _ = Real.exp β * n ^ ω := by rw [← Real.rpow_def_of_pos hn]
  · rw [hEq, Real.log_mul (ne_of_gt (Real.exp_pos β)) (ne_of_gt (Real.rpow_pos_of_pos hn ω)),
      Real.log_exp, Real.log_rpow hn, add_comm]

/-- Function-level log-log power-law equivalence on `(0, ∞)`. -/
theorem forall_log_eq_linear_log_iff_rpow {T : ℝ → ℝ} (hT : ∀ x > 0, 0 < T x) (ω β : ℝ) :
    (∀ x > 0, Real.log (T x) = ω * Real.log x + β) ↔ ∀ x > 0, T x = Real.exp β * x ^ ω := by
  exact forall₂_congr fun _ hx ↦ log_eq_linear_log_iff_rpow (hT _ hx) hx

/-- Explicit crossover threshold `(c₁ / c₂) ^ (1 / (ω₂ - ω₁))` between two power laws. -/
@[nolint defsWithUnderscore]
noncomputable def powerLawCrossover (c₁ c₂ ω₁ ω₂ : ℝ) : ℝ := (c₁ / c₂) ^ (1 / (ω₂ - ω₁))
theorem powerLawCrossover_def (c₁ c₂ ω₁ ω₂ : ℝ) :
    powerLawCrossover c₁ c₂ ω₁ ω₂ = (c₁ / c₂) ^ (1 / (ω₂ - ω₁)) := by rfl

theorem powerLawCrossover_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (ω₁ ω₂ : ℝ) (hω : ω₁ ≠ ω₂) :
    0 < powerLawCrossover c₁ c₂ ω₁ ω₂ := by
  have hdiff : ω₂ - ω₁ ≠ 0 := sub_ne_zero.mpr hω.symm
  have hnn : 0 ≤ powerLawCrossover c₁ c₂ ω₁ ω₂ := Real.rpow_nonneg (div_pos hc₁ hc₂).le _
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hpow : powerLawCrossover c₁ c₂ ω₁ ω₂ ^ (ω₂ - ω₁) = c₁ / c₂ := by
    rw [powerLawCrossover, ← Real.rpow_mul (div_pos hc₁ hc₂).le, one_div_mul_cancel hdiff,
      Real.rpow_one]
  rw [← h0, Real.zero_rpow hdiff] at hpow
  exact (div_pos hc₁ hc₂).ne hpow

/-- Exact equality `c₁ * x₀ ^ ω₁ = c₂ * x₀ ^ ω₂` at `x₀ = powerLawCrossover c₁ c₂ ω₁ ω₂`. -/
theorem mul_rpow_eq_at_powerLawCrossover {c₁ c₂ ω₁ ω₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hω : ω₁ < ω₂) :
    c₁ * powerLawCrossover c₁ c₂ ω₁ ω₂ ^ ω₁ = c₂ * powerLawCrossover c₁ c₂ ω₁ ω₂ ^ ω₂ := by
  set x₀ := powerLawCrossover c₁ c₂ ω₁ ω₂
  have hx₀ : 0 < x₀ := powerLawCrossover_pos hc₁ hc₂ ω₁ ω₂ (ne_of_lt hω)
  have hdiff : ω₂ - ω₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hω)
  have hpow : x₀ ^ (ω₂ - ω₁) = c₁ / c₂ := by
    dsimp [x₀, powerLawCrossover]
    rw [← Real.rpow_mul (div_pos hc₁ hc₂).le, one_div_mul_cancel hdiff, Real.rpow_one]
  have hdiv : x₀ ^ ω₂ / x₀ ^ ω₁ = c₁ / c₂ := by rw [← Real.rpow_sub hx₀, hpow]
  rw [div_eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos hx₀ ω₁)) (ne_of_gt hc₂)] at hdiv; linarith

/-- **Exact power-law crossover equivalence**: for `0 < c₁`, `0 < c₂`, `ω₁ < ω₂`, and `0 < x`,
`c₁ * x ^ ω₁ < c₂ * x ^ ω₂ ↔ powerLawCrossover c₁ c₂ ω₁ ω₂ < x`. -/
theorem mul_rpow_lt_iff_powerLawCrossover_lt {c₁ c₂ ω₁ ω₂ x : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hω : ω₁ < ω₂) (hx : 0 < x) :
    c₁ * x ^ ω₁ < c₂ * x ^ ω₂ ↔ powerLawCrossover c₁ c₂ ω₁ ω₂ < x := by
  have hdiff_pos : 0 < ω₂ - ω₁ := sub_pos.mpr hω
  have hinv_pos : 0 < 1 / (ω₂ - ω₁) := div_pos zero_lt_one hdiff_pos
  have hratio_pos : 0 < c₁ / c₂ := div_pos hc₁ hc₂
  have hstep1 : c₁ * x ^ ω₁ < c₂ * x ^ ω₂ ↔ c₁ / c₂ < x ^ (ω₂ - ω₁) := by
    rw [Real.rpow_sub hx, div_lt_div_iff₀ hc₂ (Real.rpow_pos_of_pos hx ω₁)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hstep1, powerLawCrossover]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc (c₁ / c₂) ^ (1 / (ω₂ - ω₁)) < (x ^ (ω₂ - ω₁)) ^ (1 / (ω₂ - ω₁)) :=
          Real.rpow_lt_rpow hratio_pos.le h hinv_pos
      _ = x := by
          rw [← Real.rpow_mul hx.le, mul_one_div_cancel (ne_of_gt hdiff_pos), Real.rpow_one]
  · calc c₁ / c₂ = ((c₁ / c₂) ^ (1 / (ω₂ - ω₁))) ^ (ω₂ - ω₁) := by
          rw [← Real.rpow_mul hratio_pos.le, one_div_mul_cancel (ne_of_gt hdiff_pos), Real.rpow_one]
      _ < x ^ (ω₂ - ω₁) :=
          Real.rpow_lt_rpow (Real.rpow_pos_of_pos hratio_pos _).le h hdiff_pos

/-- Measured PyPSA power-law complexity exponent `0.97` for HiPO with the augmented system. -/
@[nolint defsWithUnderscore]
noncomputable def pypsaAugSysExp : ℝ := 97 / 100

/-- Measured PyPSA power-law complexity exponent `1.74` for HiPO with the normal equations. -/
@[nolint defsWithUnderscore]
noncomputable def pypsaNormEqExp : ℝ := 174 / 100

/-- Measured PyPSA power-law complexity exponent `1.85` for IPX. -/
@[nolint defsWithUnderscore]
noncomputable def pypsaIpxExp : ℝ := 185 / 100

/-- Measured PyPSA power-law complexity exponent `2.94` for the HiGHS simplex solver. -/
@[nolint defsWithUnderscore]
noncomputable def pypsaSimplexExp : ℝ := 294 / 100

theorem pypsa_exponents_strict_hierarchy :
    0 < pypsaAugSysExp ∧ pypsaAugSysExp < 1 ∧
      pypsaAugSysExp < pypsaNormEqExp ∧
      pypsaNormEqExp < pypsaIpxExp ∧
      pypsaIpxExp < pypsaSimplexExp := by
  norm_num [pypsaAugSysExp, pypsaNormEqExp, pypsaIpxExp, pypsaSimplexExp]

/-- Asymptotic dominance of the augmented-system PyPSA power law `c₁ * n ^ 0.97` over normal
equations (`1.74`), IPX (`1.85`), and simplex (`2.94`) above their crossover thresholds. -/
theorem pypsa_augSys_dominates_above_crossover {c₁ c₂ n : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn : 0 < n) :
    (powerLawCrossover c₁ c₂ pypsaAugSysExp pypsaNormEqExp < n →
        c₁ * n ^ pypsaAugSysExp < c₂ * n ^ pypsaNormEqExp) ∧
      (powerLawCrossover c₁ c₂ pypsaAugSysExp pypsaIpxExp < n →
        c₁ * n ^ pypsaAugSysExp < c₂ * n ^ pypsaIpxExp) ∧
      (powerLawCrossover c₁ c₂ pypsaAugSysExp pypsaSimplexExp < n →
        c₁ * n ^ pypsaAugSysExp < c₂ * n ^ pypsaSimplexExp) := by
  obtain ⟨_, _, h12, h23, h34⟩ := pypsa_exponents_strict_hierarchy
  exact ⟨(mul_rpow_lt_iff_powerLawCrossover_lt hc₁ hc₂ h12 hn).mpr,
    (mul_rpow_lt_iff_powerLawCrossover_lt hc₁ hc₂ (lt_trans h12 h23) hn).mpr,
    (mul_rpow_lt_iff_powerLawCrossover_lt hc₁ hc₂ (lt_trans (lt_trans h12 h23) h34) hn).mpr⟩

end PowerLawComplexity

/-! ### 2. Mittelmann shifted geometric mean and virtual-best portfolio dominance -/

section ShiftedGeometricMean

variable {σ_sol ι : Type*}

/-- Radical definition `(∏ i ∈ s, (t i + σ)) ^ (s.card : ℝ)⁻¹ - σ` of the Mittelmann shifted
geometric mean `G^σ` on a finite benchmark set `s : Finset ι` with shift `σ`. -/
@[nolint defsWithUnderscore]
noncomputable def shiftedGeomMean (s : Finset ι) (σ : ℝ) (t : ι → ℝ) : ℝ :=
  (∏ i ∈ s, (t i + σ)) ^ ((s.card : ℝ)⁻¹) - σ
theorem shiftedGeomMean_def (s : Finset ι) (σ : ℝ) (t : ι → ℝ) :
    shiftedGeomMean s σ t = (∏ i ∈ s, (t i + σ)) ^ ((s.card : ℝ)⁻¹) - σ := by rfl

/-- Exponential-logarithmic definition `exp ((∑ i ∈ s, log (t i + σ)) / s.card) - σ` of `G^σ`. -/
@[nolint defsWithUnderscore]
noncomputable def shiftedGeomMeanExpLog (s : Finset ι) (σ : ℝ) (t : ι → ℝ) : ℝ :=
  Real.exp ((∑ i ∈ s, Real.log (t i + σ)) / (s.card : ℝ)) - σ
theorem shiftedGeomMeanExpLog_def (s : Finset ι) (σ : ℝ) (t : ι → ℝ) :
    shiftedGeomMeanExpLog s σ t =
      Real.exp ((∑ i ∈ s, Real.log (t i + σ)) / (s.card : ℝ)) - σ := by rfl

/-- **Exact equivalence of the radical and exponential-logarithmic shifted geometric means**
on any nonempty benchmark set `s` whenever `∀ i ∈ s, 0 < t i + σ`. -/
theorem shiftedGeomMean_eq_shiftedGeomMeanExpLog {s : Finset ι} (hs : s.Nonempty)
    (σ : ℝ) {t : ι → ℝ} (ht : ∀ i ∈ s, 0 < t i + σ) :
    shiftedGeomMean s σ t = shiftedGeomMeanExpLog s σ t := by
  have hcard_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have hprod_pos : 0 < ∏ i ∈ s, (t i + σ) := Finset.prod_pos ht
  rw [shiftedGeomMean, shiftedGeomMeanExpLog]
  congr 1
  rw [← @Real.rpow_left_inj _ _ (s.card : ℝ) (Real.rpow_nonneg hprod_pos.le _)
    (Real.exp_pos _).le hcard_ne]
  rw [← Real.rpow_mul hprod_pos.le, inv_mul_cancel₀ hcard_ne, Real.rpow_one,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, div_mul_cancel₀ _ hcard_ne,
    Real.exp_sum]
  exact (Finset.prod_congr rfl fun i hi ↦ Real.exp_log (ht i hi)).symm

theorem shiftedGeomMean_eq_shiftedGeomMeanExpLog_of_nonneg {s : Finset ι} (hs : s.Nonempty)
    {σ : ℝ} (hσ : 0 < σ) {t : ι → ℝ} (ht : ∀ i ∈ s, 0 ≤ t i) :
    shiftedGeomMean s σ t = shiftedGeomMeanExpLog s σ t := by
  exact shiftedGeomMean_eq_shiftedGeomMeanExpLog hs σ
    fun i hi ↦ add_pos_of_nonneg_of_pos (ht i hi) hσ

/-- Idempotence on constant sequences: `shiftedGeomMean s σ (fun _ ↦ c) = c` on nonempty `s`. -/
theorem shiftedGeomMean_const {s : Finset ι} (hs : s.Nonempty) (σ c : ℝ) (hc : 0 ≤ c + σ) :
    shiftedGeomMean s σ (fun _ ↦ c) = c := by
  have hcard_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  rw [shiftedGeomMean, Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hc,
    mul_inv_cancel₀ hcard_ne, Real.rpow_one, add_sub_cancel_right]

@[simp, grind =] theorem shiftedGeomMean_singleton (i : ι) (σ : ℝ) (t : ι → ℝ) :
    shiftedGeomMean {i} σ t = t i := by simp [shiftedGeomMean]

/-- Pointwise monotonicity of `shiftedGeomMean` on any nonempty benchmark set `s`. -/
theorem shiftedGeomMean_mono {s : Finset ι} (hs : s.Nonempty) (σ : ℝ) {t₁ t₂ : ι → ℝ}
    (ht₁ : ∀ i ∈ s, 0 ≤ t₁ i + σ) (hle : ∀ i ∈ s, t₁ i ≤ t₂ i) :
    shiftedGeomMean s σ t₁ ≤ shiftedGeomMean s σ t₂ := by
  rw [shiftedGeomMean, shiftedGeomMean]
  have hprod_le : (∏ i ∈ s, (t₁ i + σ)) ≤ ∏ i ∈ s, (t₂ i + σ) := by
    gcongr with i hi
    · exact ht₁
    · linarith [hle i hi]
  have hprod_nn : 0 ≤ ∏ i ∈ s, (t₁ i + σ) := Finset.prod_nonneg ht₁
  have hexp_pos : 0 < (s.card : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hs.card_pos)
  linarith [Real.rpow_le_rpow hprod_nn hprod_le hexp_pos.le]

/-- Nonnegativity `0 ≤ shiftedGeomMean s σ t` when `s` is nonempty, `0 ≤ σ`, and `0 ≤ t i`. -/
theorem shiftedGeomMean_nonneg {s : Finset ι} (hs : s.Nonempty) {σ : ℝ} (hσ : 0 ≤ σ)
    {t : ι → ℝ} (ht : ∀ i ∈ s, 0 ≤ t i) : 0 ≤ shiftedGeomMean s σ t := by
  rw [← shiftedGeomMean_const hs σ 0 (by linarith)]
  exact shiftedGeomMean_mono hs σ (fun _ _ ↦ by linarith) ht

/-- Enclosure `s.inf' hs t ≤ shiftedGeomMean s σ t ≤ s.sup' hs t` when `∀ i ∈ s, 0 ≤ t i + σ`. -/
theorem shiftedGeomMean_bounds {s : Finset ι} (hs : s.Nonempty) (σ : ℝ) {t : ι → ℝ}
    (ht : ∀ i ∈ s, 0 ≤ t i + σ) :
    s.inf' hs t ≤ shiftedGeomMean s σ t ∧ shiftedGeomMean s σ t ≤ s.sup' hs t := by
  obtain ⟨i₀, hi₀, hinf⟩ := Finset.exists_mem_eq_inf' hs t
  have hinf_nn : 0 ≤ s.inf' hs t + σ := by rw [hinf]; exact ht i₀ hi₀
  have hsup_nn : 0 ≤ s.sup' hs t + σ :=
    le_trans hinf_nn (add_le_add_left ((Finset.inf'_le t hi₀).trans (Finset.le_sup' t hi₀)) σ)
  refine ⟨?_, ?_⟩
  · rw [← shiftedGeomMean_const hs σ (s.inf' hs t) hinf_nn]
    exact shiftedGeomMean_mono hs σ (fun _ _ ↦ hinf_nn) fun _ hi ↦ Finset.inf'_le t hi
  · rw [← shiftedGeomMean_const hs σ (s.sup' hs t) hsup_nn]
    exact shiftedGeomMean_mono hs σ ht fun _ hi ↦ Finset.le_sup' t hi

/-- **Strict monotonicity of `shiftedGeomMean`** when `0 < t₁ i + σ`, `t₁ i ≤ t₂ i` on nonempty
`s`, and `t₁ i₀ < t₂ i₀` at some `i₀ ∈ s`. -/
theorem shiftedGeomMean_strict_mono_of_exists_lt {s : Finset ι} (hs : s.Nonempty) (σ : ℝ)
    {t₁ t₂ : ι → ℝ} (ht₁ : ∀ i ∈ s, 0 < t₁ i + σ) (hle : ∀ i ∈ s, t₁ i ≤ t₂ i)
    (hlt : ∃ i₀ ∈ s, t₁ i₀ < t₂ i₀) :
    shiftedGeomMean s σ t₁ < shiftedGeomMean s σ t₂ := by
  have ht₂ : ∀ i ∈ s, 0 < t₂ i + σ := fun i hi ↦ lt_of_lt_of_le (ht₁ i hi) (by linarith [hle i hi])
  rw [shiftedGeomMean_eq_shiftedGeomMeanExpLog hs σ ht₁,
    shiftedGeomMean_eq_shiftedGeomMeanExpLog hs σ ht₂, shiftedGeomMeanExpLog, shiftedGeomMeanExpLog]
  obtain ⟨i₀, hi₀, hi₀_lt⟩ := hlt
  have hsum_lt : (∑ i ∈ s, Real.log (t₁ i + σ)) < ∑ i ∈ s, Real.log (t₂ i + σ) :=
    Finset.sum_lt_sum (fun i hi ↦ Real.log_le_log (ht₁ i hi) (by linarith [hle i hi]))
      ⟨i₀, hi₀, Real.log_lt_log (ht₁ i₀ hi₀) (by linarith)⟩
  have hcard_pos : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  linarith [Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hsum_lt hcard_pos)]

/-- **Shifted AM–GM inequality**: for any nonempty finite benchmark set `s` with `∀ i ∈ s, 0 ≤ t i
+ σ`, `shiftedGeomMean s σ t ≤ (∑ i ∈ s, t i) / s.card`. -/
theorem shiftedGeomMean_le_arithMean {s : Finset ι} (hs : s.Nonempty) (σ : ℝ) {t : ι → ℝ}
    (ht : ∀ i ∈ s, 0 ≤ t i + σ) :
    shiftedGeomMean s σ t ≤ (∑ i ∈ s, t i) / (s.card : ℝ) := by
  set n : ℝ := (s.card : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  let w : ι → ℝ := fun _ ↦ n⁻¹
  let z : ι → ℝ := fun i ↦ t i + σ
  have hw_nn : ∀ i ∈ s, 0 ≤ w i := fun _ _ ↦ inv_nonneg.mpr hn_pos.le
  have hw_sum : ∑ i ∈ s, w i = 1 := by simp [w, n, mul_inv_cancel₀ hn_ne]
  have hamgm : ∏ i ∈ s, z i ^ w i ≤ ∑ i ∈ s, w i * z i :=
    Real.geom_mean_le_arith_mean_weighted s w z hw_nn hw_sum ht
  have hlhs : (∏ i ∈ s, (t i + σ)) ^ n⁻¹ = ∏ i ∈ s, z i ^ w i :=
    (Real.finsetProd_rpow s z ht n⁻¹).symm
  have hrhs : ∑ i ∈ s, w i * z i = (∑ i ∈ s, t i) / n + σ := by
    simp only [w, z]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    change n⁻¹ * ((∑ i ∈ s, t i) + n * σ) = (∑ i ∈ s, t i) / n + σ
    field_simp [hn_ne]
  rw [shiftedGeomMean, hlhs]; linarith

/-- Non-strict dominance of `Optimization.virtualBestTime` under `shiftedGeomMean` on any nonempty
benchmark set `B`. -/
theorem shiftedGeomMean_virtualBestTime_le {S : Finset σ_sol} (hS : S.Nonempty)
    {B : Finset ι} (hB : B.Nonempty) {σ : ℝ} (hσ : 0 ≤ σ) {t : σ_sol → ι → ℝ}
    (ht : ∀ r ∈ S, ∀ I ∈ B, 0 ≤ t r I) {r : σ_sol} (hr : r ∈ S) :
    shiftedGeomMean B σ (fun I ↦ Optimization.virtualBestTime S hS (fun r' ↦ t r' I)) ≤
      shiftedGeomMean B σ (t r) := by
  refine shiftedGeomMean_mono hB σ ?_ fun I _ ↦
    Optimization.virtualBestTime_le hS (fun r' ↦ t r' I) hr
  intro I hI
  obtain ⟨r₀, hr₀, hEq⟩ := Optimization.exists_mem_eq_virtualBestTime S hS (fun r' ↦ t r' I)
  linarith [ht r₀ hr₀ I hI]

/-- **Strict virtual-best portfolio dominance under `shiftedGeomMean`**: for nonempty `S` and `B`
with `0 < σ` and `0 ≤ t r I`, if no single solver in `S` dominates across `B`, then the
virtual-best portfolio achieves a strictly smaller shifted geometric mean than every `r ∈ S`. -/
theorem shiftedGeomMean_virtualBestTime_lt_of_no_dominant {S : Finset σ_sol} (hS : S.Nonempty)
    {B : Finset ι} (hB : B.Nonempty) {σ : ℝ} (hσ : 0 < σ) {t : σ_sol → ι → ℝ}
    (ht : ∀ r ∈ S, ∀ I ∈ B, 0 ≤ t r I)
    (hnd : ∀ r ∈ S, ∃ I ∈ B, ∃ r' ∈ S, t r' I < t r I) {r : σ_sol} (hr : r ∈ S) :
    shiftedGeomMean B σ (fun I ↦ Optimization.virtualBestTime S hS (fun r' ↦ t r' I)) <
      shiftedGeomMean B σ (t r) := by
  refine shiftedGeomMean_strict_mono_of_exists_lt hB σ ?_
    (fun I _ ↦ Optimization.virtualBestTime_le hS (fun r' ↦ t r' I) hr)
    (Optimization.exists_virtualBestTime_lt_of_no_dominant hS hnd hr)
  intro I hI
  obtain ⟨r₀, hr₀, hEq⟩ := Optimization.exists_mem_eq_virtualBestTime S hS (fun r' ↦ t r' I)
  linarith [ht r₀ hr₀ I hI]

/-- Strict dominance of the virtual-best portfolio over the minimum single-solver shifted geometric
mean across `S` under pointwise non-dominance. -/
theorem shiftedGeomMean_virtualBestTime_lt_virtualBest_shiftedGeomMean
    {S : Finset σ_sol} (hS : S.Nonempty) {B : Finset ι} (hB : B.Nonempty) {σ : ℝ} (hσ : 0 < σ)
    {t : σ_sol → ι → ℝ} (ht : ∀ r ∈ S, ∀ I ∈ B, 0 ≤ t r I)
    (hnd : ∀ r ∈ S, ∃ I ∈ B, ∃ r' ∈ S, t r' I < t r I) :
    shiftedGeomMean B σ (fun I ↦ Optimization.virtualBestTime S hS (fun r' ↦ t r' I)) <
      Optimization.virtualBestTime S hS (fun r ↦ shiftedGeomMean B σ (t r)) := by
  obtain ⟨r, hr, hEq⟩ :=
    Optimization.exists_mem_eq_virtualBestTime S hS (fun r ↦ shiftedGeomMean B σ (t r))
  rw [← hEq]; exact shiftedGeomMean_virtualBestTime_lt_of_no_dominant hS hB hσ ht hnd hr

/-- Non-vacuity witness on `Fin 2` at the Mittelmann shift `σ = 10`. -/
theorem exists_shiftedGeomMean_virtualBestTime_lt_fin_two :
    ∃ t : Fin 2 → Fin 2 → ℝ,
      (∀ r I, 0 ≤ t r I) ∧
        ∀ r : Fin 2,
          shiftedGeomMean Finset.univ 10
              (fun I ↦ Optimization.virtualBestTime Finset.univ Finset.univ_nonempty
                (fun r' ↦ t r' I)) <
            shiftedGeomMean Finset.univ 10 (t r) := by
  let t : Fin 2 → Fin 2 → ℝ := fun r I ↦ if r = I then 10 else 100
  refine ⟨t, fun r I ↦ by dsimp [t]; split_ifs <;> norm_num, fun r ↦ ?_⟩
  refine shiftedGeomMean_virtualBestTime_lt_of_no_dominant Finset.univ_nonempty
    Finset.univ_nonempty (by norm_num) (fun r' _ I _ ↦ by dsimp [t]; split_ifs <;> norm_num)
    ?_ (Finset.mem_univ r)
  intro r' _; fin_cases r'
  · exact ⟨1, Finset.mem_univ 1, 1, Finset.mem_univ 1, by norm_num [t]⟩
  · exact ⟨0, Finset.mem_univ 0, 0, Finset.mem_univ 0, by norm_num [t]⟩

end ShiftedGeometricMean

/-! ### 3. Multi-phase Amdahl parallel speedup across IPM iteration stages -/

section PhaseSpeedup

/-- Serial per-iteration runtime `T_form + T_fact + T_solve`. -/
@[nolint defsWithUnderscore]
def serialIterTime (T_form T_fact T_solve : ℝ) : ℝ := T_form + T_fact + T_solve
theorem serialIterTime_def (T_form T_fact T_solve : ℝ) :
    serialIterTime T_form T_fact T_solve = T_form + T_fact + T_solve := by rfl

/-- Parallel per-iteration runtime `T_form + T_fact / s + T_solve`. -/
@[nolint defsWithUnderscore]
noncomputable def parallelIterTime (T_form T_fact T_solve s : ℝ) : ℝ :=
  T_form + T_fact / s + T_solve
theorem parallelIterTime_def (T_form T_fact T_solve s : ℝ) :
    parallelIterTime T_form T_fact T_solve s = T_form + T_fact / s + T_solve := by rfl

/-- Overall per-iteration speedup `(T_form + T_fact + T_solve) / (T_form + T_fact / s +
T_solve)`. -/
@[nolint defsWithUnderscore]
noncomputable def iterPhaseSpeedup (T_form T_fact T_solve s : ℝ) : ℝ :=
  (T_form + T_fact + T_solve) / (T_form + T_fact / s + T_solve)
theorem iterPhaseSpeedup_def (T_form T_fact T_solve s : ℝ) :
    iterPhaseSpeedup T_form T_fact T_solve s =
      (T_form + T_fact + T_solve) / (T_form + T_fact / s + T_solve) := by rfl

theorem iterPhaseSpeedup_eq_relativeSpeedup (T_form T_fact T_solve s : ℝ) :
    iterPhaseSpeedup T_form T_fact T_solve s =
      Optimization.relativeSpeedup (serialIterTime T_form T_fact T_solve)
        (parallelIterTime T_form T_fact T_solve s) := by rfl

/-- Serial factorisation time fraction `φ_fact = T_fact / (T_form + T_fact + T_solve)`. -/
@[nolint defsWithUnderscore]
noncomputable def factTimeFraction (T_form T_fact T_solve : ℝ) : ℝ :=
  T_fact / (T_form + T_fact + T_solve)
theorem factTimeFraction_def (T_form T_fact T_solve : ℝ) :
    factTimeFraction T_form T_fact T_solve = T_fact / (T_form + T_fact + T_solve) := by rfl

/-- Strict overall iteration speedup `1 < iterPhaseSpeedup T_form T_fact T_solve s` whenever
`0 ≤ T_form`, `0 < T_fact`, `0 ≤ T_solve`, and `1 < s`. -/
theorem one_lt_iterPhaseSpeedup {T_form T_fact T_solve s : ℝ}
    (hform : 0 ≤ T_form) (hfact : 0 < T_fact) (hsolve : 0 ≤ T_solve) (hs : 1 < s) :
    1 < iterPhaseSpeedup T_form T_fact T_solve s := by
  rw [iterPhaseSpeedup]
  have hs_pos : 0 < s := lt_trans zero_lt_one hs
  have hpar_pos : 0 < T_form + T_fact / s + T_solve := by linarith [div_pos hfact hs_pos]
  rw [one_lt_div hpar_pos]; linarith [div_lt_self hfact hs]

/-- Non-strict upper bound `iterPhaseSpeedup T_form T_fact T_solve s ≤ s` (attained when
`T_form = T_solve = 0`). -/
theorem iterPhaseSpeedup_le_speedup {T_form T_fact T_solve s : ℝ}
    (hform : 0 ≤ T_form) (hfact : 0 < T_fact) (hsolve : 0 ≤ T_solve) (hs : 1 ≤ s) :
    iterPhaseSpeedup T_form T_fact T_solve s ≤ s := by
  rw [iterPhaseSpeedup]
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hpar_pos : 0 < T_form + T_fact / s + T_solve := by linarith [div_pos hfact hs_pos]
  rw [div_le_iff₀ hpar_pos]
  have hcancel : s * (T_fact / s) = T_fact := mul_div_cancel₀ T_fact (ne_of_gt hs_pos)
  nlinarith

/-- Strict sub-factorisation speedup `iterPhaseSpeedup T_form T_fact T_solve s < s` whenever
`1 < s` and `0 < T_form + T_solve`. -/
theorem iterPhaseSpeedup_lt_speedup {T_form T_fact T_solve s : ℝ}
    (hfact : 0 < T_fact) (hserial_rem : 0 < T_form + T_solve) (hs : 1 < s) :
    iterPhaseSpeedup T_form T_fact T_solve s < s := by
  rw [iterPhaseSpeedup]
  have hs_pos : 0 < s := lt_trans zero_lt_one hs
  have hpar_pos : 0 < T_form + T_fact / s + T_solve := by linarith [div_pos hfact hs_pos]
  rw [div_lt_iff₀ hpar_pos]
  have hcancel : s * (T_fact / s) = T_fact := mul_div_cancel₀ T_fact (ne_of_gt hs_pos)
  nlinarith

/-- Exact Amdahl law representation `iterPhaseSpeedup = ((1 - φ_fact) + φ_fact / s)⁻¹`. -/
theorem iterPhaseSpeedup_eq_amdahl {T_form T_fact T_solve s : ℝ}
    (hform : 0 ≤ T_form) (hfact : 0 < T_fact) (hsolve : 0 ≤ T_solve) (hs : 0 < s) :
    iterPhaseSpeedup T_form T_fact T_solve s =
      ((1 - factTimeFraction T_form T_fact T_solve) +
        factTimeFraction T_form T_fact T_solve / s)⁻¹ := by
  rw [iterPhaseSpeedup]
  have htot : T_form + T_fact + T_solve ≠ 0 := ne_of_gt (by linarith)
  have hpar : T_form + T_fact / s + T_solve ≠ 0 := ne_of_gt (by linarith [div_pos hfact hs])
  have hs_ne : s ≠ 0 := ne_of_gt hs
  refine eq_inv_of_mul_eq_one_left ?_
  rw [factTimeFraction]; field_simp [htot, hpar, hs_ne]; ring

/-- **Strict Amdahl ceiling**: when `0 < T_fact`, `0 < T_form + T_solve`, and `0 < s`, the overall
per-iteration speedup is strictly bounded above by `(1 - factTimeFraction T_form T_fact T_solve)⁻¹`
regardless of the parallel factorisation speedup `s`. -/
theorem iterPhaseSpeedup_lt_inv_one_sub_factTimeFraction {T_form T_fact T_solve s : ℝ}
    (hfact : 0 < T_fact) (hserial_rem : 0 < T_form + T_solve) (hs : 0 < s) :
    iterPhaseSpeedup T_form T_fact T_solve s <
      (1 - factTimeFraction T_form T_fact T_solve)⁻¹ := by
  rw [iterPhaseSpeedup]
  have htot_pos : 0 < T_form + T_fact + T_solve := by linarith
  have htot_ne : T_form + T_fact + T_solve ≠ 0 := ne_of_gt htot_pos
  have hrem_ne : T_form + T_solve ≠ 0 := ne_of_gt hserial_rem
  have hceil :
      (1 - factTimeFraction T_form T_fact T_solve)⁻¹ =
        (T_form + T_fact + T_solve) / (T_form + T_solve) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [factTimeFraction]; field_simp [htot_ne, hrem_ne]; ring
  rw [hceil]
  exact div_lt_div_of_pos_left htot_pos hserial_rem (by linarith [div_pos hfact hs])

/-- Monotonicity of overall iteration speedup `iterPhaseSpeedup` with respect to the parallel
factorisation speedup `s`. -/
theorem iterPhaseSpeedup_mono_in_factSpeedup {T_form T_fact T_solve s₁ s₂ : ℝ}
    (hform : 0 ≤ T_form) (hfact : 0 < T_fact) (hsolve : 0 ≤ T_solve)
    (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) :
    iterPhaseSpeedup T_form T_fact T_solve s₁ ≤
      iterPhaseSpeedup T_form T_fact T_solve s₂ := by
  rw [iterPhaseSpeedup, iterPhaseSpeedup]
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs
  have htot_pos : 0 < T_form + T_fact + T_solve := by linarith
  have hpar₂_pos : 0 < T_form + T_fact / s₂ + T_solve := by linarith [div_pos hfact hs₂]
  have hdiv_le : T_fact / s₂ ≤ T_fact / s₁ := div_le_div_of_nonneg_left hfact.le hs₁ hs
  exact div_le_div_of_nonneg_left htot_pos.le hpar₂_pos (by linarith)

/-- Parallel overhead slowdown regime: if thread overhead yields `0 < s < 1`, then overall
per-iteration speedup satisfies `iterPhaseSpeedup T_form T_fact T_solve s < 1`. -/
theorem iterPhaseSpeedup_lt_one_of_overhead {T_form T_fact T_solve s : ℝ}
    (hform : 0 ≤ T_form) (hfact : 0 < T_fact) (hsolve : 0 ≤ T_solve)
    (hs0 : 0 < s) (hs1 : s < 1) :
    iterPhaseSpeedup T_form T_fact T_solve s < 1 := by
  rw [iterPhaseSpeedup]
  have hpar_pos : 0 < T_form + T_fact / s + T_solve := by linarith [div_pos hfact hs0]
  have hlt_div : T_fact < T_fact / s := (lt_div_iff₀ hs0).mpr (by nlinarith)
  rw [div_lt_one hpar_pos]; linarith

/-- Non-vacuity witness for PyPSA power-law crossover dominance, Mittelmann shifted geometric mean
virtual-best portfolio dominance, and parallel phase speedup bounds. -/
theorem nonvacuity_benchmarks :
    (0 < powerLawCrossover 1 2 pypsaAugSysExp pypsaNormEqExp ∧
      1 * (10 : ℝ) ^ pypsaAugSysExp < 2 * (10 : ℝ) ^ pypsaNormEqExp) ∧
    (∃ t : Fin 2 → Fin 2 → ℝ,
      (∀ r I, 0 ≤ t r I) ∧
        ∀ r : Fin 2,
          shiftedGeomMean Finset.univ 10
              (fun I ↦ Optimization.virtualBestTime Finset.univ Finset.univ_nonempty
                (fun r' ↦ t r' I)) <
            shiftedGeomMean Finset.univ 10 (t r)) ∧
    (1 < iterPhaseSpeedup 1 6 1 3 ∧ iterPhaseSpeedup 1 6 1 3 < 3 ∧
      iterPhaseSpeedup 1 6 1 3 < (1 - factTimeFraction 1 6 1)⁻¹) := by
  obtain ⟨_, _, h12, _, _⟩ := pypsa_exponents_strict_hierarchy
  have hx_pos : 0 < powerLawCrossover 1 2 pypsaAugSysExp pypsaNormEqExp :=
    powerLawCrossover_pos (by norm_num) (by norm_num) _ _ (ne_of_lt h12)
  have hx_le : powerLawCrossover 1 2 pypsaAugSysExp pypsaNormEqExp ≤ 1 := by
    rw [powerLawCrossover_def]
    exact Real.rpow_le_one (by norm_num) (by norm_num) (one_div_nonneg.mpr (sub_nonneg.mpr h12.le))
  refine ⟨⟨hx_pos, ?_⟩, exists_shiftedGeomMean_virtualBestTime_lt_fin_two, ?_⟩
  · exact (pypsa_augSys_dominates_above_crossover (by norm_num) (by norm_num) (by norm_num)).1
      (lt_of_le_of_lt hx_le (by norm_num))
  · exact ⟨one_lt_iterPhaseSpeedup (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      iterPhaseSpeedup_lt_speedup (by norm_num) (by norm_num) (by norm_num),
      iterPhaseSpeedup_lt_inv_one_sub_factTimeFraction (by norm_num) (by norm_num) (by norm_num)⟩

end PhaseSpeedup

end Papers.arxiv_2508_04370
