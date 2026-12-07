module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu S. Tharakan, Hayssam Dahrouj,
   Nour Kouzayha, Hesham ElSawy, Tareq Y. Al-Naffouri, "Personalized Federated Learning for
   Cellular VR: Online Learning and Dynamic Caching", arXiv:2501.11745 (v2),
   https://arxiv.org/abs/2501.11745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11745.MetricsAndConcentration

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# PAC Generalization Bound for Decentralized Personalized Federated Caching

Formalizes Theorem 1 (`\label{thm:mainresult_cachingvr}`, Eq. (286)) and its full Appendix A
proof (`\label{appendix:proof_main_res_cachingvr}`, Eqs. (706)–(798)) of `arXiv:2501.11745v2`:

1. Deterministic algebraic decomposition across neighboring base stations (steps (a)–(b)),
   intra-BS neighboring users (steps (c)–(d)), and conditioning horizon shifts (step (e)).
2. Martingale-difference Azuma concentration over the `τ`-slot sliding window via
   `MeasureTheory.Supermartingale.measureReal_sub_ge_le_exp_const`.
3. Uniform-weight deviation bound (`∑ |σ_t - 1/τ|`) and comparator regret bound (`2 * Reg / τ`
   or sharp `Reg / τ` under the corrected `1/τ` normalization), both for the sharp bound and
   against the paper's `√(2/τ log(1/δ))` error scale (with `τ ≥ 2` / normalized weights
   accounting for the scaling discrepancy documented in `README.md#formalization-notes`).

## Main declarations

* `Papers.«arxiv-2501.11745».pacAzumaRadius`: Azuma concentration radius
  `C_max * ‖σ‖_2 * √(2 * log (1 / δ))` and the paper's scaled radius
  `C_max * ‖σ‖_2 * √((2 / τ) * log (1 / δ))`.
* `Papers.«arxiv-2501.11745».pacErrorSharp`, `Papers.«arxiv-2501.11745».pacErrorPaper`:
  error terms `E_{ρ, σ, υ}^T` for the PAC lower bound.
* `Papers.«arxiv-2501.11745».pac_deterministic_lower_bound`:
  Appendix A steps (a)–(e), yielding an a.e. lower bound on `E[Q(φ_{b}^{T+1})^{(av)} | ℱ T]`.
* `Papers.«arxiv-2501.11745».pac_martingale_diff_tail`:
  Azuma–Hoeffding concentration tail on the weighted martingale difference
  `∑ k ∈ range τ, σ_{t_k} * (E[q_{t_k} | ℱ (t_k - 1)] - q_{t_k})`.
* `Papers.«arxiv-2501.11745».pac_temporal_comparator_bound`:
  deterministic comparator regret and uniform-deviation comparison
  `∑ σ_t q*_t - ∑ σ_t q_t ≤ C_max * ∑ |σ_t - 1/τ| + Reg / τ`.
* `Papers.«arxiv-2501.11745».pac_lower_bound_prob`:
  full PAC high-probability lower bound (Theorem `\label{thm:mainresult_cachingvr}`) proved
  directly via the Appendix A chain of inequalities.

## Source correspondence

* `single_main.tex` (`arXiv:2501.11745v2`), Theorem
  `\label{thm:mainresult_cachingvr}` (Eqs. (281)–(295)) and Appendix
  `\label{appendix:proof_main_res_cachingvr}` (Eqs. (703)–(801)).

## Formalization notes

See `README.md#formalization-notes` for the `√(2/τ log(1/δ))` vs. `√(2 log(1/δ))`
Azuma scaling discrepancy (and the `T - τ` vs. `T - τ + 1` window length discrepancy) in
Theorem 1.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2501_11745

/-! ### PAC error functionals and deterministic window bounds -/

section PacErrorDefs

/-- L² norm `‖σ‖₂ = √(∑ k ∈ range τ, σ(T + 1 - τ + k) ^ 2)` of the temporal weight vector
over the `τ`-slot window `T + 1 - τ, ..., T`. -/
noncomputable def windowL2Norm (τ T : ℕ) (σ : ℕ → ℝ) : ℝ :=
  Real.sqrt (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) ^ 2)

/-- Defining formula for `windowL2Norm`. -/
theorem windowL2Norm_def (τ T : ℕ) (σ : ℕ → ℝ) :
    windowL2Norm τ T σ = Real.sqrt (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) ^ 2) := rfl

/-- `windowL2Norm` is nonnegative. -/
theorem windowL2Norm_nonneg (τ T : ℕ) (σ : ℕ → ℝ) : 0 ≤ windowL2Norm τ T σ :=
  Real.sqrt_nonneg _

/-- Exact Azuma concentration radius `C_max * ‖σ‖₂ * √(2 * log(1 / δ))` for weighted
bounded differences `|σ_t * M_t| ≤ |σ_t| * C_max` over `t ∈ {T + 1 - τ, ..., T}`. -/
noncomputable def pacAzumaRadius (Cmax : ℝ) (τ T : ℕ) (σ : ℕ → ℝ) (δ : ℝ) : ℝ :=
  Cmax * windowL2Norm τ T σ * Real.sqrt (2 * Real.log (1 / δ))

/-- Defining formula for `pacAzumaRadius`. -/
theorem pacAzumaRadius_def (Cmax : ℝ) (τ T : ℕ) (σ : ℕ → ℝ) (δ : ℝ) :
    pacAzumaRadius Cmax τ T σ δ =
      Cmax * windowL2Norm τ T σ * Real.sqrt (2 * Real.log (1 / δ)) := rfl

/-- Paper's stated Azuma radius `C_max * ‖σ‖₂ * √((2 / τ) * log(1 / δ))` (Eq. (289)). -/
noncomputable def pacAzumaRadiusPaper (Cmax : ℝ) (τ T : ℕ) (σ : ℕ → ℝ) (δ : ℝ) : ℝ :=
  Cmax * windowL2Norm τ T σ * Real.sqrt ((2 / (τ : ℝ)) * Real.log (1 / δ))

/-- Defining formula for `pacAzumaRadiusPaper`. -/
theorem pacAzumaRadiusPaper_def (Cmax : ℝ) (τ T : ℕ) (σ : ℕ → ℝ) (δ : ℝ) :
    pacAzumaRadiusPaper Cmax τ T σ δ =
      Cmax * windowL2Norm τ T σ * Real.sqrt ((2 / (τ : ℝ)) * Real.log (1 / δ)) := rfl

/-- `pacAzumaRadiusPaper` equals `pacAzumaRadius / √τ` when `0 < τ`. -/
theorem pacAzumaRadiusPaper_eq_div_sqrt (Cmax : ℝ) {τ : ℕ} (hτ : 0 < τ) (T : ℕ)
    (σ : ℕ → ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    pacAzumaRadiusPaper Cmax τ T σ δ =
      pacAzumaRadius Cmax τ T σ δ / Real.sqrt τ := by
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ0 hδ1)
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  rw [pacAzumaRadiusPaper_def, pacAzumaRadius_def]
  have hsqrt : Real.sqrt ((2 / (τ : ℝ)) * Real.log (1 / δ)) =
      Real.sqrt (2 * Real.log (1 / δ)) / Real.sqrt τ := by
    rw [show (2 / (τ : ℝ)) * Real.log (1 / δ) = (2 * Real.log (1 / δ)) / (τ : ℝ) by ring,
      Real.sqrt_div (by positivity)]
  rw [hsqrt]
  ring

/-- L¹ deviation `∑ k ∈ range τ, |σ(T + 1 - τ + k) - 1 / τ|` of temporal weights from uniform
`1 / τ`. -/
noncomputable def weightUniformDev (τ T : ℕ) (σ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range τ, |σ (T + 1 - τ + k) - 1 / (τ : ℝ)|

/-- Defining formula for `weightUniformDev`. -/
theorem weightUniformDev_def (τ T : ℕ) (σ : ℕ → ℝ) :
    weightUniformDev τ T σ = ∑ k ∈ Finset.range τ, |σ (T + 1 - τ + k) - 1 / (τ : ℝ)| := rfl

/-- Total PAC error term `E_{ρ, σ, υ}^T` using the sound Azuma concentration radius
`pacAzumaRadius`. -/
noncomputable def pacErrorSharp (Cmax : ℝ) (τ T : ℕ) (σ : ℕ → ℝ) (δ : ℝ)
    (S H V Reg : ℝ) : ℝ :=
  pacAzumaRadius Cmax τ T σ δ + S + V + H + Cmax * weightUniformDev τ T σ + 2 * Reg / τ

/-- Defining formula for `pacErrorSharp`. -/
theorem pacErrorSharp_def (Cmax : ℝ) (τ T : ℕ) (σ : ℕ → ℝ) (δ S H V Reg : ℝ) :
    pacErrorSharp Cmax τ T σ δ S H V Reg =
      pacAzumaRadius Cmax τ T σ δ + S + V + H + Cmax * weightUniformDev τ T σ + 2 * Reg / τ :=
  rfl

/-- Total PAC error term matching Eq. (289) literally with `pacAzumaRadiusPaper`. -/
noncomputable def pacErrorPaper (Cmax : ℝ) (τ T : ℕ) (σ : ℕ → ℝ) (δ : ℝ)
    (S H V Reg : ℝ) : ℝ :=
  pacAzumaRadiusPaper Cmax τ T σ δ + S + V + H + Cmax * weightUniformDev τ T σ + 2 * Reg / τ

/-- Defining formula for `pacErrorPaper`. -/
theorem pacErrorPaper_def (Cmax : ℝ) (τ T : ℕ) (σ : ℕ → ℝ) (δ S H V Reg : ℝ) :
    pacErrorPaper Cmax τ T σ δ S H V Reg =
      pacAzumaRadiusPaper Cmax τ T σ δ + S + V + H + Cmax * weightUniformDev τ T σ +
        2 * Reg / τ := rfl

end PacErrorDefs

/-! ### Appendix A Steps (a)–(e): Deterministic Decomposition and Comparator Bound -/

section AppendixADeterministic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma condExp_finset_sum_const_mul_pac (P : Measure Ω)
    (m : MeasurableSpace Ω) {α : Type*} (S : Finset α) (w : α → ℝ) (X : α → Ω → ℝ)
    (hX : ∀ a ∈ S, Integrable (X a) P) :
    P[fun ω ↦ ∑ a ∈ S, w a * X a ω | m] =ᵐ[P] fun ω ↦ ∑ a ∈ S, w a * (P[X a | m] ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : P[(0 : Ω → ℝ) | m] =ᵐ[P] (0 : Ω → ℝ) := EventuallyEq.of_eq condExp_zero
    have hcon := (condExp_congr_ae (ae_of_all P fun ω ↦ by simp :
      (fun ω ↦ ∑ a ∈ (∅ : Finset α), w a * X a ω) =ᵐ[P] (0 : Ω → ℝ))).trans h0
    refine hcon.mono fun ω hω ↦ ?_
    simpa only [Finset.sum_empty, Pi.zero_apply] using hω
  | @insert a S ha ih =>
    have ha_int : Integrable (X a) P := hX a (Finset.mem_insert_self a S)
    have hS_int : ∀ x ∈ S, Integrable (X x) P := fun x hx ↦
      hX x (Finset.mem_insert_of_mem hx)
    have hsum_int : Integrable (fun ω ↦ ∑ x ∈ S, w x * X x ω) P := by
      have h := integrable_finsetSum' S fun x hx ↦ (hS_int x hx).const_mul (w x)
      convert h using 1
      ext ω
      simp only [Finset.sum_apply]
    have hadd := condExp_add (ha_int.const_mul (w a)) hsum_int m
    have hmul : P[fun ω ↦ w a * X a ω | m] =ᵐ[P] fun ω ↦ w a * (P[X a | m] ω) := by
      have hsm : P[w a • X a | m] =ᵐ[P] w a • P[X a | m] := condExp_smul (w a) (X a) m
      have heq : (fun ω ↦ w a * X a ω) = w a • X a := by
        ext ω; simp only [Pi.smul_apply, smul_eq_mul]
      rw [heq]
      refine hsm.mono fun ω hω ↦ ?_
      simpa only [Pi.smul_apply, smul_eq_mul] using hω
    have hinsert : (fun ω ↦ ∑ x ∈ insert a S, w x * X x ω) =
        (fun ω ↦ w a * X a ω) + fun ω ↦ ∑ x ∈ S, w x * X x ω := by
      ext ω
      simp [Finset.sum_insert ha]
    rw [hinsert]
    filter_upwards [hadd, hmul, ih hS_int] with ω h1 h2 h3
    simp only [Finset.sum_insert ha, Pi.add_apply] at h1 ⊢
    rw [h1, h2, h3]

/-- **Appendix A, Steps (a)–(e) (Eq. (710)–(713))**: Under hierarchical simplex weights `ρ` over
`N : Finset β`, `υ` over `U : Finset ι`, and `σ` over the `τ`-slot window `T + 1 - τ, ..., T`,
the conditional expectation of the inter-BS strategy `qAv = ∑ b' ∈ N, ρ b' * qBar b'` satisfies
almost surely: `E[qAv | ℱ T] ≥ ∑ σ_{t_k} * E[q_{t_k} | ℱ (t_k - 1)] - S - H - V`. -/
theorem pac_deterministic_lower_bound {β ι : Type*} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (τ T : ℕ)
    (N : Finset β) (ρ : β → ℝ) (hρ : IsSimplexWeights N ρ) (b : β)
    (U : Finset ι) (υ : ι → ℝ) (hυ : IsSimplexWeights U υ) (i : ι)
    (σ : ℕ → ℝ)
    (qAv : Ω → ℝ) (qBar : β → Ω → ℝ) (qTilde : ι → Ω → ℝ) (qSeq : ℕ → Ω → ℝ)
    (hqAv : qAv = fun ω ↦ ∑ b' ∈ N, ρ b' * qBar b' ω)
    (hqBar : qBar b = fun ω ↦ ∑ i' ∈ U, υ i' * qTilde i' ω)
    (hqTilde : qTilde i = fun ω ↦ ∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * qSeq (T + 1 - τ + k) ω)
    (hqBar_int : ∀ b' ∈ N, Integrable (qBar b') P)
    (hqTilde_int : ∀ i' ∈ U, Integrable (qTilde i') P)
    (hqSeq_int : ∀ k < τ, Integrable (qSeq (T + 1 - τ + k)) P) :
    ∀ᵐ ω ∂P,
      (P[qAv | ℱ T] ω) ≥
        (∑ k ∈ Finset.range τ,
          σ (T + 1 - τ + k) * (P[qSeq (T + 1 - τ + k) | ℱ (T - τ + k)] ω)) -
          bsDisparity P ℱ T N ρ b qBar ω -
          userDivergence P ℱ T U υ i qTilde ω -
          historyShiftVariance P ℱ τ T σ qSeq ω := by
  have hstep_b := condExp_bsStrategy_sub_bsDisparity P ℱ T N ρ hρ b qBar hqBar_int
  have hstep_d := condExp_userStrategy_sub_userDivergence P ℱ T U υ hυ i qTilde hqTilde_int
  have hstep_t : P[qTilde i | ℱ T] =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range τ,
        σ (T + 1 - τ + k) * (P[qSeq (T + 1 - τ + k) | ℱ T] ω) := by
    rw [hqTilde]
    exact condExp_finset_sum_const_mul_pac P (ℱ T) (Finset.range τ)
      (fun k ↦ σ (T + 1 - τ + k)) (fun k ↦ qSeq (T + 1 - τ + k))
      (fun k hk ↦ hqSeq_int k (Finset.mem_range.mp hk))
  filter_upwards [hstep_b, hstep_d, hstep_t] with ω hb hd ht
  rw [hqAv, hb]
  have hqBar_rw : P[qBar b | ℱ T] ω = P[fun ω' ↦ ∑ i' ∈ U, υ i' * qTilde i' ω' | ℱ T] ω := by
    rw [hqBar]
  rw [hqBar_rw, hd, ht]
  have hv := sum_condExp_sub_ge_sub_historyShiftVariance P ℱ τ T σ qSeq ω
  linarith

/-- **Appendix A, Eq. (785) (Comparator & Uniform-Deviation Bound)**:
If `|qStar (t_k) - qOnline (t_k)| ≤ C_max` for all `k < τ` (`0 ≤ C_max`), and `0 < τ`, then
`∑ k ∈ range τ, σ_{t_k} * qStar_{t_k} - ∑ k ∈ range τ, σ_{t_k} * qOnline_{t_k} ≤
  C_max * ∑ k ∈ range τ, |σ_{t_k} - 1 / τ| + (∑ qStar - ∑ qOnline) / τ`. -/
theorem pac_temporal_comparator_bound {τ T : ℕ} (hτ : 0 < τ) (Cmax : ℝ)
    (σ qStar qOnline : ℕ → ℝ)
    (hq_diff : ∀ k < τ, |qStar (T + 1 - τ + k) - qOnline (T + 1 - τ + k)| ≤ Cmax) :
    (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * qStar (T + 1 - τ + k)) -
      (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * qOnline (T + 1 - τ + k)) ≤
        Cmax * weightUniformDev τ T σ +
          ((∑ k ∈ Finset.range τ, qStar (T + 1 - τ + k)) -
            (∑ k ∈ Finset.range τ, qOnline (T + 1 - τ + k))) / (τ : ℝ) := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hid :
      (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * qStar (T + 1 - τ + k)) -
        (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * qOnline (T + 1 - τ + k)) =
      (∑ k ∈ Finset.range τ,
        (σ (T + 1 - τ + k) - 1 / (τ : ℝ)) *
          (qStar (T + 1 - τ + k) - qOnline (T + 1 - τ + k))) +
      ((∑ k ∈ Finset.range τ, qStar (T + 1 - τ + k)) -
        (∑ k ∈ Finset.range τ, qOnline (T + 1 - τ + k))) / (τ : ℝ) := by
    simp only [← Finset.sum_sub_distrib, sub_mul, mul_sub, one_div, Finset.sum_div]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hid]
  have hterm : ∑ k ∈ Finset.range τ,
      (σ (T + 1 - τ + k) - 1 / (τ : ℝ)) *
        (qStar (T + 1 - τ + k) - qOnline (T + 1 - τ + k)) ≤
      Cmax * weightUniformDev τ T σ := by
    rw [weightUniformDev_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : k < τ := Finset.mem_range.mp hk
    calc (σ (T + 1 - τ + k) - 1 / (τ : ℝ)) * (qStar (T + 1 - τ + k) - qOnline (T + 1 - τ + k))
        ≤ |(σ (T + 1 - τ + k) - 1 / (τ : ℝ)) *
            (qStar (T + 1 - τ + k) - qOnline (T + 1 - τ + k))| := le_abs_self _
      _ = |σ (T + 1 - τ + k) - 1 / (τ : ℝ)| *
            |qStar (T + 1 - τ + k) - qOnline (T + 1 - τ + k)| := abs_mul _ _
      _ ≤ |σ (T + 1 - τ + k) - 1 / (τ : ℝ)| * Cmax :=
            mul_le_mul_of_nonneg_left (hq_diff k hk_lt) (abs_nonneg _)
      _ = Cmax * |σ (T + 1 - τ + k) - 1 / (τ : ℝ)| := mul_comm _ _
  linarith

end AppendixADeterministic

/-! ### Appendix A Azuma Concentration and Theorem 1 (`thm:mainresult_cachingvr`) -/

section PacTheorem

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Martingale difference Azuma tail over the `τ`-slot sliding window:
if `0 ≤ qSeq t_k ≤ C_max` a.e. (so `|E[q_{t_k} | ℱ (t_k - 1)] - q_{t_k}| ≤ C_max`), and `ℱ`
is a filtration such that `qSeq t_k` is `ℱ t_k`-measurable (`t_k = T + 1 - τ + k`, so
`t_k - 1 = T - τ + k` when `τ ≤ T`), then for `0 < δ ≤ 1`,
`P.real {ω | pacAzumaRadius Cmax τ T σ δ <
    ∑ k ∈ range τ, σ t_k * (qSeq t_k ω - E[qSeq t_k | ℱ (t_k - 1)] ω)} ≤ δ`. -/
theorem pac_martingale_diff_tail (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (τ T : ℕ) (hτT : τ ≤ T)
    (σ : ℕ → ℝ) (qSeq : ℕ → Ω → ℝ) {Cmax δ : ℝ} (hCmax : 0 ≤ Cmax)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hq_meas : ∀ k < τ, StronglyMeasurable[ℱ (T + 1 - τ + k)] (qSeq (T + 1 - τ + k)))
    (hq_int : ∀ k < τ, Integrable (qSeq (T + 1 - τ + k)) P)
    (hq_mem : ∀ k < τ, ∀ᵐ ω ∂P, qSeq (T + 1 - τ + k) ω ∈ Set.Icc 0 Cmax) :
    P.real {ω | pacAzumaRadius Cmax τ T σ δ <
      ∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) *
        (qSeq (T + 1 - τ + k) ω - P[qSeq (T + 1 - τ + k) | ℱ (T - τ + k)] ω)} ≤ δ := by
  let t : ℕ → ℕ := fun k ↦ T + 1 - τ + k
  let D : ℕ → Ω → ℝ := fun k ω ↦
    σ (t k) * (qSeq (t k) ω - P[qSeq (t k) | ℱ (T - τ + k)] ω)
  let c : ℕ → ℝ := fun k ↦ |σ (t k)| * Cmax
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun n ↦ ℱ (T - τ + n)
      mono' := fun i j hij ↦ ℱ.mono (Nat.add_le_add_left hij (T - τ))
      le' := fun n ↦ ℱ.le (T - τ + n) }
  have htk_eq : ∀ k, T - τ + (k + 1) = t k := fun k ↦ by
    dsimp [t]; omega
  have hD_meas : ∀ k < τ, StronglyMeasurable[𝒢 (k + 1)] (D k) := fun k hk ↦ by
    change StronglyMeasurable[ℱ (T - τ + (k + 1))] (D k)
    rw [htk_eq k]
    have hq_m : StronglyMeasurable[ℱ (t k)] (qSeq (t k)) := hq_meas k hk
    have hce_m : StronglyMeasurable[ℱ (t k)] (P[qSeq (t k) | ℱ (T - τ + k)]) :=
      stronglyMeasurable_condExp.mono (ℱ.mono (by dsimp [t]; omega))
    exact (hq_m.sub hce_m).const_mul (σ (t k))
  have hD_int : ∀ k < τ, Integrable (D k) P := fun k hk ↦
    ((hq_int k hk).sub integrable_condExp).const_mul (σ (t k))
  have hD_bound : ∀ k < τ, ∀ᵐ ω ∂P, |D k ω| ≤ c k := fun k hk ↦ by
    have hce_mem : ∀ᵐ ω ∂P, P[qSeq (t k) | ℱ (T - τ + k)] ω ∈ Set.Icc 0 Cmax := by
      have h0 := condExp_mono (m := ℱ (T - τ + k)) (integrable_const (0 : ℝ)) (hq_int k hk)
        ((hq_mem k hk).mono fun _ hω ↦ hω.1)
      have h1 := condExp_mono (m := ℱ (T - τ + k)) (hq_int k hk) (integrable_const Cmax)
        ((hq_mem k hk).mono fun _ hω ↦ hω.2)
      rw [condExp_const (ℱ.le (T - τ + k)) (0 : ℝ)] at h0
      rw [condExp_const (ℱ.le (T - τ + k)) Cmax] at h1
      filter_upwards [h0, h1] with ω hω0 hω1
      exact ⟨hω0, hω1⟩
    filter_upwards [hq_mem k hk, hce_mem] with ω hqω hceω
    dsimp only [D, c]
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [hqω.1, hqω.2, hceω.1, hceω.2]
  have hD_mart : ∀ k < τ, P[D k | 𝒢 k] =ᵐ[P] 0 := fun k hk ↦ by
    change P[fun ω ↦ σ (t k) * (qSeq (t k) ω - P[qSeq (t k) | ℱ (T - τ + k)] ω) |
      ℱ (T - τ + k)] =ᵐ[P] 0
    have hsm : P[fun ω ↦ σ (t k) * (qSeq (t k) ω - P[qSeq (t k) | ℱ (T - τ + k)] ω) |
        ℱ (T - τ + k)] =ᵐ[P]
        fun ω ↦ σ (t k) * P[fun ω' ↦ qSeq (t k) ω' - P[qSeq (t k) | ℱ (T - τ + k)] ω' |
          ℱ (T - τ + k)] ω := by
      have hcs : P[σ (t k) • (fun ω' ↦ qSeq (t k) ω' - P[qSeq (t k) | ℱ (T - τ + k)] ω') |
          ℱ (T - τ + k)] =ᵐ[P]
          σ (t k) • P[fun ω' ↦ qSeq (t k) ω' - P[qSeq (t k) | ℱ (T - τ + k)] ω' |
            ℱ (T - τ + k)] :=
        condExp_smul (σ (t k))
          (fun ω' ↦ qSeq (t k) ω' - P[qSeq (t k) | ℱ (T - τ + k)] ω') (ℱ (T - τ + k))
      exact hcs
    have hsub : P[fun ω' ↦ qSeq (t k) ω' - P[qSeq (t k) | ℱ (T - τ + k)] ω' |
        ℱ (T - τ + k)] =ᵐ[P]
        P[qSeq (t k) | ℱ (T - τ + k)] - P[P[qSeq (t k) | ℱ (T - τ + k)] | ℱ (T - τ + k)] :=
      condExp_sub (hq_int k hk) integrable_condExp (ℱ (T - τ + k))
    have hidemp : P[P[qSeq (t k) | ℱ (T - τ + k)] | ℱ (T - τ + k)] =ᵐ[P]
        P[qSeq (t k) | ℱ (T - τ + k)] :=
      condExp_condExp_of_le (le_refl _) (ℱ.le (T - τ + k))
    filter_upwards [hsm, hsub, hidemp] with ω h1 h2 h3
    rw [h1, h2, Pi.sub_apply, h3, sub_self, mul_zero]
    rfl
  let D_tr : ℕ → Ω → ℝ := fun k ω ↦ if k < τ then D k ω else 0
  let c_tr : ℕ → ℝ≥0 := fun k ↦ if hk : k < τ then ⟨c k, mul_nonneg (abs_nonneg _) hCmax⟩ else 0
  let X_tr : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, D_tr k ω
  have hX_mart : Martingale X_tr 𝒢 P := by
    have hX_adp : StronglyAdapted 𝒢 X_tr := fun n ↦ by
      have hfn : X_tr n = ∑ k ∈ Finset.range n, D_tr k := by
        ext ω; simp only [X_tr, Finset.sum_apply]
      rw [hfn]
      refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      by_cases hkt : k < τ
      · have heq : D_tr k = D k := by ext ω; simp [D_tr, hkt]
        rw [heq]
        exact (hD_meas k hkt).mono (𝒢.mono hk_lt)
      · have heq : D_tr k = 0 := by ext ω; simp [D_tr, hkt]
        rw [heq]
        exact stronglyMeasurable_const
    have hX_int : ∀ n, Integrable (X_tr n) P := fun n ↦ by
      have hfn : X_tr n = ∑ k ∈ Finset.range n, D_tr k := by
        ext ω; simp only [X_tr, Finset.sum_apply]
      rw [hfn]
      refine integrable_finsetSum' _ fun k _ ↦ ?_
      by_cases hkt : k < τ
      · have heq : D_tr k = D k := by ext ω; simp [D_tr, hkt]
        rw [heq]; exact hD_int k hkt
      · have heq : D_tr k = 0 := by ext ω; simp [D_tr, hkt]
        rw [heq]; exact integrable_zero _ _ _
    refine martingale_of_condExp_sub_eq_zero_nat hX_adp hX_int fun k ↦ ?_
    have hstep : X_tr (k + 1) - X_tr k = D_tr k := by
      ext ω; simp [X_tr, Finset.sum_range_succ]
    rw [hstep]
    by_cases hkt : k < τ
    · have heq : D_tr k = D k := by ext ω; simp [D_tr, hkt]
      rw [heq]
      exact hD_mart k hkt
    · have heq : D_tr k = 0 := by ext ω; simp [D_tr, hkt]
      rw [heq]
      exact EventuallyEq.of_eq condExp_zero
  have hX_sup : Supermartingale X_tr 𝒢 P := hX_mart.supermartingale
  have hX_bound : ∀ k < τ, ∀ᵐ ω ∂P, |X_tr (k + 1) ω - X_tr k ω| ≤ (c_tr k : ℝ) := fun k hk ↦ by
    filter_upwards [hD_bound k hk] with ω hω
    have hdiff : X_tr (k + 1) ω - X_tr k ω = D k ω := by
      simp only [X_tr, Finset.sum_range_succ, D_tr, hk, ↓reduceIte]
      ring
    have hcoe : (c_tr k : ℝ) = c k := by
      simp only [c_tr, hk, ↓reduceDIte]
      rfl
    rw [hdiff, hcoe]
    exact hω
  have heps_nonneg : 0 ≤ pacAzumaRadius Cmax τ T σ δ := by
    rw [pacAzumaRadius_def]
    exact mul_nonneg (mul_nonneg hCmax (windowL2Norm_nonneg τ T σ)) (Real.sqrt_nonneg _)
  have haz := hX_sup.measureReal_sub_ge_le_exp (b := c_tr) τ hX_bound heps_nonneg
  have hset_eq :
      {ω | pacAzumaRadius Cmax τ T σ δ <
        ∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) *
          (qSeq (T + 1 - τ + k) ω - P[qSeq (T + 1 - τ + k) | ℱ (T - τ + k)] ω)} =
      {ω | pacAzumaRadius Cmax τ T σ δ < X_tr τ ω - X_tr 0 ω} := by
    ext ω
    have hsum_eq : X_tr τ ω - X_tr 0 ω = ∑ k ∈ Finset.range τ, D k ω := by
      simp only [X_tr, Finset.range_zero, Finset.sum_empty, sub_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [D_tr, Finset.mem_range.mp hk]
    change (pacAzumaRadius Cmax τ T σ δ < ∑ k ∈ Finset.range τ, D k ω) ↔
      (pacAzumaRadius Cmax τ T σ δ < X_tr τ ω - X_tr 0 ω)
    rw [hsum_eq]
  rw [hset_eq]
  set S2 : ℝ := ∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) ^ 2
  have hS2_nonneg : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hCS : Cmax ^ 2 * S2 = 0
  · have hzero : pacAzumaRadius Cmax τ T σ δ = 0 := by
      rw [pacAzumaRadius_def, windowL2Norm_def]
      rcases mul_eq_zero.mp hCS with hC0 | hS0
      · have hC : Cmax = 0 := sq_eq_zero_iff.mp hC0
        simp [hC]
      · have hS0' : ∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) ^ 2 = 0 := hS0
        simp [hS0']
    have hdiff_ae : ∀ᵐ ω ∂P, X_tr τ ω - X_tr 0 ω = 0 := by
      have hD_ae : ∀ᵐ ω ∂P, ∀ k < τ, |D k ω| ≤ c k :=
        (ae_ball_iff (Set.to_countable {k | k < τ})).mpr fun k hk ↦ hD_bound k hk
      filter_upwards [hD_ae] with ω hω
      have hsum0 : ∑ k ∈ Finset.range τ, D k ω = 0 := by
        rcases mul_eq_zero.mp hCS with hC0 | hS0
        · have hC : Cmax = 0 := sq_eq_zero_iff.mp hC0
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hle := hω k (Finset.mem_range.mp hk)
          have hc0 : c k = 0 := by simp [c, hC]
          rw [hc0] at hle
          exact abs_nonpos_iff.mp hle
        · have hσ0 : ∀ k ∈ Finset.range τ, σ (T + 1 - τ + k) = 0 := by
            intro k hk
            have hsq := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (σ (T + 1 - τ + j)))
              |>.mp hS0 k hk
            exact sq_eq_zero_iff.mp hsq
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hle := hω k (Finset.mem_range.mp hk)
          have hc0 : c k = 0 := by simp [c, t, hσ0 k hk]
          rw [hc0] at hle
          exact abs_nonpos_iff.mp hle
      simpa only [X_tr, Finset.range_zero, Finset.sum_empty, sub_zero] using by
        calc ∑ k ∈ Finset.range τ, D_tr k ω
            = ∑ k ∈ Finset.range τ, D k ω := Finset.sum_congr rfl fun k hk ↦ by
                simp [D_tr, Finset.mem_range.mp hk]
          _ = 0 := hsum0
    have hnull : P {ω | pacAzumaRadius Cmax τ T σ δ < X_tr τ ω - X_tr 0 ω} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hdiff_ae)
      intro ω hω
      change pacAzumaRadius Cmax τ T σ δ < X_tr τ ω - X_tr 0 ω at hω
      change X_tr τ ω - X_tr 0 ω ≠ 0
      rw [hzero] at hω
      exact hω.ne'
    have hreal0 : P.real {ω | pacAzumaRadius Cmax τ T σ δ < X_tr τ ω - X_tr 0 ω} = 0 := by
      simp [Measure.real, hnull]
    rw [hreal0]
    exact hδ0.le
  · have hlt_le : P.real {ω | pacAzumaRadius Cmax τ T σ δ < X_tr τ ω - X_tr 0 ω} ≤
        P.real {ω | pacAzumaRadius Cmax τ T σ δ ≤ X_tr τ ω - X_tr 0 ω} :=
      measureReal_mono fun _ (hω : pacAzumaRadius Cmax τ T σ δ < X_tr τ _ - X_tr 0 _) ↦
        le_of_lt hω
    refine (hlt_le.trans haz).trans ?_
    have hV_eq : ∑ k ∈ Finset.range τ, (c_tr k : ℝ) ^ 2 =
        Cmax ^ 2 * S2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < τ := Finset.mem_range.mp hk
      have hcoe : (c_tr k : ℝ) = |σ (T + 1 - τ + k)| * Cmax := by
        simp only [c_tr, hk_lt, ↓reduceDIte, c, t]
        rfl
      rw [hcoe, mul_pow, sq_abs]
      ring
    rw [hV_eq]
    have hnum : -(pacAzumaRadius Cmax τ T σ δ) ^ 2 =
        -(2 * (Cmax ^ 2 * S2) * Real.log (1 / δ)) := by
      rw [pacAzumaRadius_def, windowL2Norm_def]
      have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ0 hδ1)
      calc -(Cmax * Real.sqrt S2 * Real.sqrt (2 * Real.log (1 / δ))) ^ 2
          = -(Cmax ^ 2 * (Real.sqrt S2) ^ 2 * (Real.sqrt (2 * Real.log (1 / δ))) ^ 2) := by
            ring
        _ = -(Cmax ^ 2 * S2 * (2 * Real.log (1 / δ))) := by
            rw [Real.sq_sqrt hS2_nonneg, Real.sq_sqrt (by positivity)]
        _ = -(2 * (Cmax ^ 2 * S2) * Real.log (1 / δ)) := by ring
    rw [hnum]
    have hCS_pos : 0 < Cmax ^ 2 * S2 := lt_of_le_of_ne (mul_nonneg (sq_nonneg Cmax) hS2_nonneg)
      (Ne.symm hCS)
    have hdiv : -(2 * (Cmax ^ 2 * S2) * Real.log (1 / δ)) / (2 * (Cmax ^ 2 * S2)) =
        Real.log δ := by
      rw [one_div, Real.log_inv]
      have hC_ne : Cmax ≠ 0 := by
        intro h0; apply hCS; simp [h0]
      have hS_ne : S2 ≠ 0 := by
        intro h0; apply hCS; simp [h0]
      field_simp
    rw [hdiv, Real.exp_log hδ0]

/-- **Theorem 1 (`\label{thm:mainresult_cachingvr}`, PAC Lower Bound, sharp Azuma scaling)**:
Under hierarchical simplex weights `(ρ, υ, σ)` and bounded per-slot cache-hit utilities
`0 ≤ qSeq t_k, qStar t_k ≤ C_max` adapted to filtration `ℱ` over the `τ`-slot window
`T + 1 - τ, ..., T` (`1 ≤ τ ≤ T`), for any `0 < δ ≤ 1` and any nonnegative upper bound
`Reg ≥ windowCacheHit τ T qStar - windowCacheHit τ T qSeq`, the conditional expectation lower bound
`E[qAv | ℱ T] ≥ ∑ k ∈ range τ, σ_{t_k} * q*_{t_k} - pacErrorSharp Cmax τ T σ δ S H V Reg`
holds with probability at least `1 - δ` (its failure event has measure at most `δ`). -/
theorem pac_lower_bound_failure_prob {β ι : Type*} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (τ T : ℕ) (hτ : 1 ≤ τ) (hτT : τ ≤ T)
    (N : Finset β) (ρ : β → ℝ) (hρ : IsSimplexWeights N ρ) (b : β)
    (U : Finset ι) (υ : ι → ℝ) (hυ : IsSimplexWeights U υ) (i : ι)
    (σ : ℕ → ℝ)
    (qAv : Ω → ℝ) (qBar : β → Ω → ℝ) (qTilde : ι → Ω → ℝ)
    (qSeq qStar : ℕ → Ω → ℝ) {Cmax δ : ℝ} (hCmax : 0 ≤ Cmax) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hqAv : qAv = fun ω ↦ ∑ b' ∈ N, ρ b' * qBar b' ω)
    (hqBar : qBar b = fun ω ↦ ∑ i' ∈ U, υ i' * qTilde i' ω)
    (hqTilde : qTilde i = fun ω ↦ ∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * qSeq (T + 1 - τ + k) ω)
    (hqBar_int : ∀ b' ∈ N, Integrable (qBar b') P)
    (hqTilde_int : ∀ i' ∈ U, Integrable (qTilde i') P)
    (hq_meas : ∀ k < τ, StronglyMeasurable[ℱ (T + 1 - τ + k)] (qSeq (T + 1 - τ + k)))
    (hq_int : ∀ k < τ, Integrable (qSeq (T + 1 - τ + k)) P)
    (hq_mem : ∀ k < τ, ∀ᵐ ω ∂P, qSeq (T + 1 - τ + k) ω ∈ Set.Icc 0 Cmax)
    (hqStar_mem : ∀ k < τ, ∀ᵐ ω ∂P, qStar (T + 1 - τ + k) ω ∈ Set.Icc 0 Cmax)
    (Reg : Ω → ℝ)
    (hReg : ∀ᵐ ω ∂P, regretAgainstComparator τ T qStar qSeq ω ≤ Reg ω)
    (hReg_nonneg : ∀ᵐ ω ∂P, 0 ≤ Reg ω) :
    P.real {ω |
      (P[qAv | ℱ T] ω) <
        (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * qStar (T + 1 - τ + k) ω) -
          pacErrorSharp Cmax τ T σ δ
            (bsDisparity P ℱ T N ρ b qBar ω)
            (userDivergence P ℱ T U υ i qTilde ω)
            (historyShiftVariance P ℱ τ T σ qSeq ω)
            (Reg ω)} ≤ δ := by
  have hdet := pac_deterministic_lower_bound P ℱ τ T N ρ hρ b U υ hυ i σ qAv qBar
    qTilde qSeq hqAv hqBar hqTilde hqBar_int hqTilde_int hq_int
  have htail := pac_martingale_diff_tail P ℱ τ T hτT σ qSeq hCmax hδ0 hδ1 hq_meas hq_int hq_mem
  have hq_ae : ∀ᵐ ω ∂P, ∀ k < τ, qSeq (T + 1 - τ + k) ω ∈ Set.Icc 0 Cmax :=
    (ae_ball_iff (Set.to_countable {k | k < τ})).mpr fun k hk ↦ hq_mem k hk
  have hqStar_ae : ∀ᵐ ω ∂P, ∀ k < τ, qStar (T + 1 - τ + k) ω ∈ Set.Icc 0 Cmax :=
    (ae_ball_iff (Set.to_countable {k | k < τ})).mpr fun k hk ↦ hqStar_mem k hk
  have hsubset_ae : ∀ᵐ ω ∂P,
      ((P[qAv | ℱ T] ω) <
        (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * qStar (T + 1 - τ + k) ω) -
          pacErrorSharp Cmax τ T σ δ
            (bsDisparity P ℱ T N ρ b qBar ω)
            (userDivergence P ℱ T U υ i qTilde ω)
            (historyShiftVariance P ℱ τ T σ qSeq ω)
            (Reg ω)) →
      pacAzumaRadius Cmax τ T σ δ <
        ∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) *
          (qSeq (T + 1 - τ + k) ω - P[qSeq (T + 1 - τ + k) | ℱ (T - τ + k)] ω) := by
    filter_upwards [hdet, hq_ae, hqStar_ae, hReg, hReg_nonneg] with
      ω hω_det hω_q hω_qStar hω_Reg hω_Reg0 hfail
    have hcomp := pac_temporal_comparator_bound (T := T) hτ Cmax σ
      (fun t ↦ qStar t ω) (fun t ↦ qSeq t ω) fun k hk ↦ by
        rw [abs_le]
        have h1 := hω_q k hk
        have h2 := hω_qStar k hk
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hreg_le : ((∑ k ∈ Finset.range τ, qStar (T + 1 - τ + k) ω) -
        (∑ k ∈ Finset.range τ, qSeq (T + 1 - τ + k) ω)) / (τ : ℝ) ≤ 2 * Reg ω / (τ : ℝ) := by
      have hreg' : (∑ k ∈ Finset.range τ, qStar (T + 1 - τ + k) ω) -
          (∑ k ∈ Finset.range τ, qSeq (T + 1 - τ + k) ω) ≤ Reg ω := by
        simpa [regretAgainstComparator_def, windowCacheHit_def] using hω_Reg
      have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
      exact div_le_div_of_nonneg_right (by linarith) hτ_pos.le
    have hdiff_sum :
        (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) *
          (qSeq (T + 1 - τ + k) ω - P[qSeq (T + 1 - τ + k) | ℱ (T - τ + k)] ω)) =
        (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * qSeq (T + 1 - τ + k) ω) -
        (∑ k ∈ Finset.range τ,
          σ (T + 1 - τ + k) * P[qSeq (T + 1 - τ + k) | ℱ (T - τ + k)] ω) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hdiff_sum]
    rw [pacErrorSharp_def] at hfail
    linarith
  have hmeas_le : P.real {ω |
      (P[qAv | ℱ T] ω) <
        (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * qStar (T + 1 - τ + k) ω) -
          pacErrorSharp Cmax τ T σ δ
            (bsDisparity P ℱ T N ρ b qBar ω)
            (userDivergence P ℱ T U υ i qTilde ω)
            (historyShiftVariance P ℱ τ T σ qSeq ω)
            (Reg ω)} ≤
      P.real {ω | pacAzumaRadius Cmax τ T σ δ <
        ∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) *
          (qSeq (T + 1 - τ + k) ω - P[qSeq (T + 1 - τ + k) | ℱ (T - τ + k)] ω)} := by
    have hm_en : P {ω |
        (P[qAv | ℱ T] ω) <
          (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * qStar (T + 1 - τ + k) ω) -
            pacErrorSharp Cmax τ T σ δ
              (bsDisparity P ℱ T N ρ b qBar ω)
              (userDivergence P ℱ T U υ i qTilde ω)
              (historyShiftVariance P ℱ τ T σ qSeq ω)
              (Reg ω)} ≤
        P {ω | pacAzumaRadius Cmax τ T σ δ <
          ∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) *
            (qSeq (T + 1 - τ + k) ω - P[qSeq (T + 1 - τ + k) | ℱ (T - τ + k)] ω)} :=
      measure_mono_ae hsubset_ae
    exact ENNReal.toReal_mono (measure_ne_top P _) hm_en
  exact hmeas_le.trans htail

/-- High-probability (`≥ 1 - δ`) form of Theorem `\label{thm:mainresult_cachingvr}` with the
sharp Azuma radius `pacErrorSharp`. -/
theorem pac_lower_bound_prob {β ι : Type*} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (τ T : ℕ) (hτ : 1 ≤ τ) (hτT : τ ≤ T)
    (N : Finset β) (ρ : β → ℝ) (hρ : IsSimplexWeights N ρ) (b : β)
    (U : Finset ι) (υ : ι → ℝ) (hυ : IsSimplexWeights U υ) (i : ι)
    (σ : ℕ → ℝ)
    (qAv : Ω → ℝ) (qBar : β → Ω → ℝ) (qTilde : ι → Ω → ℝ)
    (qSeq qStar : ℕ → Ω → ℝ) {Cmax δ : ℝ} (hCmax : 0 ≤ Cmax) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hqAv : qAv = fun ω ↦ ∑ b' ∈ N, ρ b' * qBar b' ω)
    (hqBar : qBar b = fun ω ↦ ∑ i' ∈ U, υ i' * qTilde i' ω)
    (hqTilde : qTilde i = fun ω ↦ ∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * qSeq (T + 1 - τ + k) ω)
    (hqBar_int : ∀ b' ∈ N, Integrable (qBar b') P)
    (hqTilde_int : ∀ i' ∈ U, Integrable (qTilde i') P)
    (hq_meas : ∀ k < τ, StronglyMeasurable[ℱ (T + 1 - τ + k)] (qSeq (T + 1 - τ + k)))
    (hq_int : ∀ k < τ, Integrable (qSeq (T + 1 - τ + k)) P)
    (hq_mem : ∀ k < τ, ∀ᵐ ω ∂P, qSeq (T + 1 - τ + k) ω ∈ Set.Icc 0 Cmax)
    (hqStar_mem : ∀ k < τ, ∀ᵐ ω ∂P, qStar (T + 1 - τ + k) ω ∈ Set.Icc 0 Cmax)
    (Reg : Ω → ℝ)
    (hReg : ∀ᵐ ω ∂P, regretAgainstComparator τ T qStar qSeq ω ≤ Reg ω)
    (hReg_nonneg : ∀ᵐ ω ∂P, 0 ≤ Reg ω)
    (hmeas : MeasurableSet {ω |
      (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * qStar (T + 1 - τ + k) ω) -
        pacErrorSharp Cmax τ T σ δ
          (bsDisparity P ℱ T N ρ b qBar ω)
          (userDivergence P ℱ T U υ i qTilde ω)
          (historyShiftVariance P ℱ τ T σ qSeq ω)
          (Reg ω) ≤
      (P[qAv | ℱ T] ω)}) :
    1 - δ ≤ P.real {ω |
      (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * qStar (T + 1 - τ + k) ω) -
        pacErrorSharp Cmax τ T σ δ
          (bsDisparity P ℱ T N ρ b qBar ω)
          (userDivergence P ℱ T U υ i qTilde ω)
          (historyShiftVariance P ℱ τ T σ qSeq ω)
          (Reg ω) ≤
      (P[qAv | ℱ T] ω)} := by
  have hfail := pac_lower_bound_failure_prob P ℱ τ T hτ hτT N ρ hρ b U υ hυ i σ qAv qBar qTilde
    qSeq qStar hCmax hδ0 hδ1 hqAv hqBar hqTilde hqBar_int hqTilde_int hq_meas hq_int hq_mem
    hqStar_mem Reg hReg hReg_nonneg
  have hcompl : {ω |
      (P[qAv | ℱ T] ω) <
        (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * qStar (T + 1 - τ + k) ω) -
          pacErrorSharp Cmax τ T σ δ
            (bsDisparity P ℱ T N ρ b qBar ω)
            (userDivergence P ℱ T U υ i qTilde ω)
            (historyShiftVariance P ℱ τ T σ qSeq ω)
            (Reg ω)} =
      ({ω |
        (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * qStar (T + 1 - τ + k) ω) -
          pacErrorSharp Cmax τ T σ δ
            (bsDisparity P ℱ T N ρ b qBar ω)
            (userDivergence P ℱ T U υ i qTilde ω)
            (historyShiftVariance P ℱ τ T σ qSeq ω)
            (Reg ω) ≤
        (P[qAv | ℱ T] ω)})ᶜ := by
    ext ω
    change (P[qAv | ℱ T] ω < _) ↔ ¬ (_ ≤ P[qAv | ℱ T] ω)
    exact not_le.symm
  rw [hcompl, measureReal_compl hmeas, probReal_univ] at hfail
  linarith

/-- **Theorem 1 (`\label{thm:mainresult_cachingvr}`, End-to-End Caching Strategy Instantiation)**:
Instantiates `pac_lower_bound_prob` directly on the hierarchical `SystemModel` strategies
(`temporalStrategy`, `userStrategy`, `bsStrategy`) evaluated via `logCacheHit` against a bounded
comparator family `Φ` and its `MetricsAndConcentration.regret` functional. -/
theorem pac_lower_bound_caching {α β ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    (τ T : ℕ) (hτ : 1 ≤ τ) (hτT : τ ≤ T)
    (N : Finset β) (ρ : β → ℝ) (hρ : IsSimplexWeights N ρ) (b : β)
    (U : Finset ι) (υ : ι → ℝ) (hυ : IsSimplexWeights U υ) (i : ι)
    (σ : ℕ → ℝ) (c d : Ω → ι → κ → ℝ)
    (φBar : β → Ω → ι → κ → ℝ) (φTilde : ι → Ω → ι → κ → ℝ)
    (φSeq : ℕ → Ω → ι → κ → ℝ) (Φ : Set α)
    (φStarFamily : α → ℕ → Ω → ι → κ → ℝ) {φStar : α} (hφStar : φStar ∈ Φ)
    (hφBar_eq : ∀ ω, φBar b ω = userStrategy U υ (fun i' ↦ φTilde i' ω))
    (hφTilde_eq : ∀ ω, φTilde i ω = temporalStrategy τ σ (fun t ↦ φSeq t ω) T)
    {Cmax δ : ℝ} (hCmax : 0 ≤ Cmax) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hqBar_int : ∀ b' ∈ N, Integrable (fun ω ↦ logCacheHit (φBar b' ω) (c ω) (d ω)) P)
    (hqTilde_int : ∀ i' ∈ U, Integrable (fun ω ↦ logCacheHit (φTilde i' ω) (c ω) (d ω)) P)
    (hq_meas : ∀ k < τ,
      StronglyMeasurable[ℱ (T + 1 - τ + k)]
        (fun ω ↦ logCacheHit (φSeq (T + 1 - τ + k) ω) (c ω) (d ω)))
    (hq_int : ∀ k < τ,
      Integrable (fun ω ↦ logCacheHit (φSeq (T + 1 - τ + k) ω) (c ω) (d ω)) P)
    (hq_mem : ∀ k < τ, ∀ᵐ ω ∂P,
      logCacheHit (φSeq (T + 1 - τ + k) ω) (c ω) (d ω) ∈ Set.Icc 0 Cmax)
    (hqStar_mem : ∀ k < τ, ∀ᵐ ω ∂P,
      logCacheHit (φStarFamily φStar (T + 1 - τ + k) ω) (c ω) (d ω) ∈ Set.Icc 0 Cmax)
    (hbdd : ∀ᵐ ω ∂P, BddAbove ((fun ψ ↦
      windowCacheHit τ T (fun t ω' ↦ logCacheHit (φStarFamily ψ t ω') (c ω') (d ω')) ω) '' Φ))
    (hreg_nonneg : ∀ᵐ ω ∂P,
      0 ≤ regret τ T Φ
        (fun ψ t ω' ↦ logCacheHit (φStarFamily ψ t ω') (c ω') (d ω'))
        (fun t ω' ↦ logCacheHit (φSeq t ω') (c ω') (d ω')) ω)
    (hmeas : MeasurableSet {ω |
      (∑ k ∈ Finset.range τ,
        σ (T + 1 - τ + k) *
          logCacheHit (φStarFamily φStar (T + 1 - τ + k) ω) (c ω) (d ω)) -
        pacErrorSharp Cmax τ T σ δ
          (bsDisparity P ℱ T N ρ b (fun b' ω' ↦ logCacheHit (φBar b' ω') (c ω') (d ω')) ω)
          (userDivergence P ℱ T U υ i
            (fun i' ω' ↦ logCacheHit (φTilde i' ω') (c ω') (d ω')) ω)
          (historyShiftVariance P ℱ τ T σ
            (fun t ω' ↦ logCacheHit (φSeq t ω') (c ω') (d ω')) ω)
          (regret τ T Φ
            (fun ψ t ω' ↦ logCacheHit (φStarFamily ψ t ω') (c ω') (d ω'))
            (fun t ω' ↦ logCacheHit (φSeq t ω') (c ω') (d ω')) ω) ≤
      (P[fun ω' ↦ logCacheHit (bsStrategy N ρ (fun b' ↦ φBar b' ω')) (c ω') (d ω') | ℱ T] ω)}) :
    1 - δ ≤ P.real {ω |
      (∑ k ∈ Finset.range τ,
        σ (T + 1 - τ + k) *
          logCacheHit (φStarFamily φStar (T + 1 - τ + k) ω) (c ω) (d ω)) -
        pacErrorSharp Cmax τ T σ δ
          (bsDisparity P ℱ T N ρ b (fun b' ω' ↦ logCacheHit (φBar b' ω') (c ω') (d ω')) ω)
          (userDivergence P ℱ T U υ i
            (fun i' ω' ↦ logCacheHit (φTilde i' ω') (c ω') (d ω')) ω)
          (historyShiftVariance P ℱ τ T σ
            (fun t ω' ↦ logCacheHit (φSeq t ω') (c ω') (d ω')) ω)
          (regret τ T Φ
            (fun ψ t ω' ↦ logCacheHit (φStarFamily ψ t ω') (c ω') (d ω'))
            (fun t ω' ↦ logCacheHit (φSeq t ω') (c ω') (d ω')) ω) ≤
      (P[fun ω' ↦ logCacheHit (bsStrategy N ρ (fun b' ↦ φBar b' ω')) (c ω') (d ω') |
        ℱ T] ω)} := by
  let qAv : Ω → ℝ := fun ω ↦ logCacheHit (bsStrategy N ρ (fun b' ↦ φBar b' ω)) (c ω) (d ω)
  let qBar : β → Ω → ℝ := fun b' ω ↦ logCacheHit (φBar b' ω) (c ω) (d ω)
  let qTilde : ι → Ω → ℝ := fun i' ω ↦ logCacheHit (φTilde i' ω) (c ω) (d ω)
  let qSeq : ℕ → Ω → ℝ := fun t ω ↦ logCacheHit (φSeq t ω) (c ω) (d ω)
  let qStarFam : α → ℕ → Ω → ℝ := fun ψ t ω ↦ logCacheHit (φStarFamily ψ t ω) (c ω) (d ω)
  have hqAv : qAv = fun ω ↦ ∑ b' ∈ N, ρ b' * qBar b' ω := by
    ext ω
    exact logCacheHit_bsStrategy N ρ (fun b' ↦ φBar b' ω) (c ω) (d ω)
  have hqBar : qBar b = fun ω ↦ ∑ i' ∈ U, υ i' * qTilde i' ω := by
    ext ω
    dsimp [qBar]
    rw [hφBar_eq ω]
    exact logCacheHit_userStrategy U υ (fun i' ↦ φTilde i' ω) (c ω) (d ω)
  have hqTilde : qTilde i = fun ω ↦ ∑ k ∈ Finset.range τ,
      σ (T + 1 - τ + k) * qSeq (T + 1 - τ + k) ω := by
    ext ω
    dsimp [qTilde]
    rw [hφTilde_eq ω]
    exact logCacheHit_temporalStrategy τ σ (fun t ↦ φSeq t ω) T (c ω) (d ω)
  have hReg : ∀ᵐ ω ∂P,
      regretAgainstComparator τ T (qStarFam φStar) qSeq ω ≤ regret τ T Φ qStarFam qSeq ω := by
    filter_upwards [hbdd] with ω hω
    exact regretAgainstComparator_le_regret τ T Φ qStarFam qSeq ω hω hφStar
  exact pac_lower_bound_prob P ℱ τ T hτ hτT N ρ hρ b U υ hυ i σ qAv qBar qTilde
    qSeq (qStarFam φStar) hCmax hδ0 hδ1 hqAv hqBar hqTilde hqBar_int hqTilde_int
    hq_meas hq_int hq_mem hqStar_mem (fun ω ↦ regret τ T Φ qStarFam qSeq ω) hReg
    hreg_nonneg hmeas

end PacTheorem

end Papers.arxiv_2501_11745
