module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rina Foygel Barber, Ashwin Pananjady,
   "Predictive inference for time series: why is split conformal effective despite temporal
   dependence?", arXiv:2510.02471 (v2), https://arxiv.org/abs/2510.02471. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02471.SwitchCoeff
public import Papers.arxiv_2510_02471.Quantile

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Coverage Guarantees for Pretrained Conformal Prediction on Time Series

This module formalizes the pretrained conformal prediction set (both memoryless and with memory
`L \ge 0`), the general quantile-switch lower and upper bounds, the finite-sample coverage
guarantees in terms of switch coefficients and `\beta`-mixing coefficients, and the upper bound
against over-coverage from Barber and Pananjady (`arXiv:2510.02471v2`, Section 1.1, Section 1.3,
Section 3.1, Section 3.3, and Appendix A.1, A.3).

## Main declarations

* `Papers.«arxiv-2510.02471».pretrainedConformalSet`: pretrained conformal prediction set
  `\widehat{C}_n(X_{n+1}; Z_n, \dots, Z_{n-L+1})` with memory `L \ge 0`.
* `Papers.«arxiv-2510.02471».memorylessConformalSet`: memoryless (`L = 0`) specialization.
* `Papers.«arxiv-2510.02471».prob_last_le_finQuantile_ge`,
  `Papers.«arxiv-2510.02471».prob_last_le_finQuantile_le`: master quantile-switch lower and
  upper bounds for arbitrary random vectors.
* `Papers.«arxiv-2510.02471».pretrainedConformal_coverage_lower`: coverage lower bound in terms
  of the averaged switch coefficients of the score sequence.
* `Papers.«arxiv-2510.02471».pretrainedConformal_coverage_lower_switchCoeff_Z`,
  `Papers.«arxiv-2510.02471».pretrainedConformal_coverage_lower_betaMixing`: coverage lower
  bounds in terms of the switch and `\beta`-mixing coefficients of the underlying time series.
* `Papers.«arxiv-2510.02471».memorylessConformal_coverage_lower_exchangeable`: exchangeable
  memoryless specialization recovering the classical `1 - \alpha` coverage guarantee.
* `Papers.«arxiv-2510.02471».pretrainedConformal_coverage_upper`: coverage upper bound against
  over-coverage when the scores are distinct almost surely.

## Source correspondence

* Equation (1) (`main1.tex` line 120): `memorylessConformalSet`.
* Equations (3a)–(3b) (`main1.tex` lines 158–161): `pretrainedConformalSet`.
* Theorem 1 (`\label{thm:coverage}`, `main1.tex` line 311): `pretrainedConformal_coverage_lower`.
* Corollary 1 (`\label{cor:coverage}`, `main1.tex` line 322):
  `pretrainedConformal_coverage_lower_switchCoeff_Z`,
  `pretrainedConformal_coverage_lower_betaMixing`.
* Section 3.1 exchangeable specialization (`main1.tex` line 338):
  `memorylessConformal_coverage_lower_exchangeable`.
* Theorem 3 (`\label{thm:coverage_upperbd}`, `main1.tex` line 368):
  `pretrainedConformal_coverage_upper`.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2510_02471

section Definitions

/-- Pretrained conformal prediction set `\widehat{C}_n(X_{n+1}; Z_n, \dots, Z_{n-L+1})` with
memory `L \le n` and score function `s : (\mathcal{X} \times \mathcal{Y}) \times
(\mathrm{Fin}\, L \to \mathcal{X} \times \mathcal{Y}) \to \mathbb{R}`. -/
noncomputable def pretrainedConformalSet {n L : ℕ} {X Y : Type*} (hL : L ≤ n)
    (s : (X × Y) × (Fin L → X × Y) → ℝ) (z : Fin n → X × Y) (α : ℝ) (x : X) : Set Y :=
  {y : Y |
    ((s ((x, y), fun j : Fin L ↦ z ⟨n - 1 - j.1, by omega⟩) : ℝ) : EReal) ≤
      finQuantile
        (fun i : Fin (n - L) ↦
          s (z ⟨i.1 + L, by omega⟩, fun j : Fin L ↦ z ⟨i.1 + L - 1 - j.1, by omega⟩))
        ((1 - α) * (1 + 1 / ((n - L : ℕ) : ℝ)))}

/-- Memoryless (`L = 0`) pretrained conformal prediction set `\widehat{C}_n(X_{n+1})`. -/
noncomputable def memorylessConformalSet {n : ℕ} {X Y : Type*} (s₀ : X × Y → ℝ)
    (z : Fin n → X × Y) (α : ℝ) (x : X) : Set Y :=
  {y : Y |
    ((s₀ (x, y) : ℝ) : EReal) ≤
      finQuantile (fun i : Fin n ↦ s₀ (z i)) ((1 - α) * (1 + 1 / (n : ℝ)))}

/-- For `L = 0`, `pretrainedConformalSet` coincides with `memorylessConformalSet`. -/
theorem memorylessConformalSet_eq_pretrainedConformalSet {n : ℕ} {X Y : Type*}
    (s₀ : X × Y → ℝ) (z : Fin n → X × Y) (α : ℝ) (x : X) :
    memorylessConformalSet s₀ z α x =
      pretrainedConformalSet (Nat.zero_le n) (fun p ↦ s₀ p.1) z α x := by
  ext y
  simp only [memorylessConformalSet, pretrainedConformalSet, Set.mem_ofPred_eq, Nat.sub_zero,
    add_zero]

@[simp]
theorem mem_pretrainedConformalSet_iff {n L : ℕ} {X Y : Type*} (hL : L ≤ n)
    (s : (X × Y) × (Fin L → X × Y) → ℝ) (z : Fin n → X × Y) (α : ℝ) (x : X) (y : Y) :
    y ∈ pretrainedConformalSet hL s z α x ↔
      ((s ((x, y), fun j : Fin L ↦ z ⟨n - 1 - j.1, by omega⟩) : ℝ) : EReal) ≤
        finQuantile
          (fun i : Fin (n - L) ↦
            s (z ⟨i.1 + L, by omega⟩, fun j : Fin L ↦ z ⟨i.1 + L - 1 - j.1, by omega⟩))
          ((1 - α) * (1 + 1 / ((n - L : ℕ) : ℝ))) :=
  Iff.rfl

@[simp]
theorem mem_memorylessConformalSet_iff {n : ℕ} {X Y : Type*} (s₀ : X × Y → ℝ)
    (z : Fin n → X × Y) (α : ℝ) (x : X) (y : Y) :
    y ∈ memorylessConformalSet s₀ z α x ↔
      ((s₀ (x, y) : ℝ) : EReal) ≤
        finQuantile (fun i : Fin n ↦ s₀ (z i)) ((1 - α) * (1 + 1 / (n : ℝ))) :=
  Iff.rfl

end Definitions

section QuantileSwitchCore

/-- Master quantile-switch lower bound: for any measurable random vector `W : \Omega \to
\mathrm{Fin}\, m \to \mathbb{R}` (`m \ge 1`) on a probability space, any `c \ge 0`, and any
`\tau < m`,
`\mathbb{P}\{W_m \le \mathrm{finQuantile}\, W\, (1 - c)\} \ge 1 - c - \frac{\tau}{m} -
\bar{\Psi}_\tau(W)`. -/
theorem prob_last_le_finQuantile_ge {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → Fin m → ℝ) (hW : Measurable W)
    {c : ℝ} (hc : 0 ≤ c) (τ : ℕ) (hτ : τ < m) :
    1 - c - (τ : ℝ) / (m : ℝ) - avgSwitchCoeff μ W τ hτ ≤
      μ.real {ω : Ω | (W ω ⟨m - 1, by omega⟩ : EReal) ≤ finQuantile (W ω) (1 - c)} := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let r := m - τ
  have hr : 1 ≤ r := by omega
  have hrm : r ≤ m := Nat.sub_le m τ
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let c' := c * ((m : ℝ) / (r : ℝ))
  let E_last : Set Ω := {ω : Ω | (W ω ⟨m - 1, by omega⟩ : EReal) ≤ finQuantile (W ω) (1 - c)}
  let A_ev : Set (Fin (m - τ) → ℝ) :=
    {u : Fin (m - τ) → ℝ | (u ⟨m - τ - 1, by omega⟩ : EReal) ≤ finQuantile u (1 - c')}
  have hA_meas : MeasurableSet A_ev :=
    measurableSet_le_finQuantile hr (measurable_pi_apply ⟨m - τ - 1, by omega⟩) measurable_id
      (1 - c')
  have h_pt (k : Fin m) :
      μ.real {ω : Ω | (W ω k : EReal) ≤ finQuantile (W ω) (1 - c - (τ : ℝ) / (m : ℝ))} -
        switchCoeff μ W (k.1 + 1) τ (Nat.succ_pos k.1) k.2 hτ ≤
      μ.real E_last := by
    have hk1 : 1 ≤ k.1 + 1 := Nat.succ_pos k.1
    have hkm : k.1 + 1 ≤ m := k.2
    let W₀ : Ω → Fin (m - τ) → ℝ := fun ω ↦ delZero (k.1 + 1) τ hk1 hkm hτ (W ω)
    let W₁ : Ω → Fin (m - τ) → ℝ := fun ω ↦ delOne (k.1 + 1) τ hk1 hkm hτ (W ω)
    have hW₀ : Measurable W₀ := (measurable_delZero (k.1 + 1) τ hk1 hkm hτ).comp hW
    have hW₁ : Measurable W₁ := (measurable_delOne (k.1 + 1) τ hk1 hkm hτ).comp hW
    have h_sub₀ : W₀ ⁻¹' A_ev ⊆ E_last := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, A_ev, E_last, W₀] at hω ⊢
      have hlast := delZero_last (k.1 + 1) τ hk1 hkm hτ (W ω)
      rw [hlast] at hω
      have hq := finQuantile_subvec_le hr hrm (v := W ω) (w := W₀ ω)
        (delZeroIdx m (k.1 + 1) τ hk1 hkm hτ)
        (delZeroIdx_injective m (k.1 + 1) τ hk1 hkm hτ) (fun _ ↦ rfl) c'
      have hc'_mul : c' * ((r : ℝ) / (m : ℝ)) = c := by
        dsimp only [c']
        field_simp [hm_pos.ne', hr_pos.ne']
      rw [hc'_mul] at hq
      exact hω.trans hq
    have h_sub₁ :
        {ω : Ω | (W ω k : EReal) ≤ finQuantile (W ω) (1 - c - (τ : ℝ) / (m : ℝ))} ⊆
          W₁ ⁻¹' A_ev := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, A_ev, W₁] at hω ⊢
      have hlast := delOne_last (k.1 + 1) τ hk1 hkm hτ (W ω)
      have hk_eq : (⟨(k.1 + 1) - 1, by omega⟩ : Fin m) = k := by ext; simp
      rw [hk_eq] at hlast
      rw [hlast]
      have hq := finQuantile_subvec_ge hr hrm (v := W ω) (w := W₁ ω)
        (delOneIdx m (k.1 + 1) τ hk1 hkm hτ)
        (delOneIdx_injective m (k.1 + 1) τ hk1 hkm hτ) (fun _ ↦ rfl) c'
      have hc'_alg : (1 - c') * ((r : ℝ) / (m : ℝ)) = 1 - c - (τ : ℝ) / (m : ℝ) := by
        dsimp only [c']
        field_simp [hm_pos.ne', hr_pos.ne']
        dsimp only [r]
        rw [Nat.cast_sub hτ.le]
        ring
      rw [hc'_alg] at hq
      exact hω.trans hq
    have h_tv : (μ.map W₁).real A_ev - switchCoeff μ W (k.1 + 1) τ hk1 hkm hτ ≤
        (μ.map W₀).real A_ev := by
      rw [switchCoeff_def]
      change (μ.map W₁).real A_ev - probTvDist (μ.map W₀) (μ.map W₁) ≤ (μ.map W₀).real A_ev
      rw [probTvDist_comm]
      exact measureReal_sub_probTvDist_le hA_meas
    rw [map_measureReal_apply hW₁ hA_meas,
      map_measureReal_apply hW₀ hA_meas] at h_tv
    have hm₀ : μ.real (W₀ ⁻¹' A_ev) ≤ μ.real E_last := measureReal_mono h_sub₀
    have hm₁ :
        μ.real {ω : Ω | (W ω k : EReal) ≤ finQuantile (W ω) (1 - c - (τ : ℝ) / (m : ℝ))} ≤
          μ.real (W₁ ⁻¹' A_ev) :=
      measureReal_mono h_sub₁
    linarith
  let E_k : Fin m → Set Ω :=
    fun k ↦ {ω : Ω | (W ω k : EReal) ≤ finQuantile (W ω) (1 - c - (τ : ℝ) / (m : ℝ))}
  have hE_k_meas : ∀ k : Fin m, MeasurableSet (E_k k) := fun k ↦
    measurableSet_le_finQuantile hm ((measurable_pi_apply k).comp hW) hW
      (1 - c - (τ : ℝ) / (m : ℝ))
  have h_avg_meas :
      (1 / (m : ℝ)) * ∑ k : Fin m, μ.real (E_k k) =
        ∫ ω, ((1 / (m : ℝ)) * ∑ k : Fin m, (E_k k).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
    have hint : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        Integrable ((E_k k).indicator (fun _ ↦ (1 : ℝ))) μ :=
      fun k _ ↦ (integrable_const (1 : ℝ)).indicator (hE_k_meas k)
    rw [integral_const_mul, integral_finsetSum _ hint]
    refine congrArg ((1 / (m : ℝ)) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    exact (integral_indicator_one (hE_k_meas k)).symm
  have h_int_ge :
      1 - c - (τ : ℝ) / (m : ℝ) ≤
        ∫ ω, ((1 / (m : ℝ)) * ∑ k : Fin m, (E_k k).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
    have h_const_int :
        (∫ _ : Ω, (1 - c - (τ : ℝ) / (m : ℝ)) ∂μ) = 1 - c - (τ : ℝ) / (m : ℝ) := by
      simp
    rw [← h_const_int]
    refine integral_mono (integrable_const _) ?_ fun ω ↦ ?_
    · refine Integrable.const_mul ?_ _
      exact integrable_finsetSum _ fun k _ ↦
        (integrable_const (1 : ℝ)).indicator (hE_k_meas k)
    · have hcdf := empCdf_finQuantile_ge hm (W ω) (a := c + (τ : ℝ) / (m : ℝ)) (by positivity)
      have h_lvl : 1 - (c + (τ : ℝ) / (m : ℝ)) = 1 - c - (τ : ℝ) / (m : ℝ) := by ring
      rw [h_lvl] at hcdf
      refine hcdf.trans_eq (congrArg ((1 / (m : ℝ)) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_))
      rw [Set.indicator_apply]
      rfl
  have h_sum_pt :
      (1 / (m : ℝ)) * ∑ k : Fin m, μ.real (E_k k) - avgSwitchCoeff μ W τ hτ ≤ μ.real E_last := by
    rw [avgSwitchCoeff_def, ← mul_sub]
    have hsum_le :
        ∑ k : Fin m, (μ.real (E_k k) - switchCoeff μ W (k.1 + 1) τ (Nat.succ_pos k.1) k.2 hτ) ≤
          ∑ _ : Fin m, μ.real E_last :=
      Finset.sum_le_sum fun k _ ↦ h_pt k
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_le
    calc (1 / (m : ℝ)) *
          ((∑ k : Fin m, μ.real (E_k k)) -
            ∑ k : Fin m, switchCoeff μ W (k.1 + 1) τ (Nat.succ_pos k.1) k.2 hτ)
      _ ≤ (1 / (m : ℝ)) * ((m : ℝ) * μ.real E_last) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = μ.real E_last := by field_simp [hm_pos.ne']
  linarith

/-- Master quantile-switch upper bound: for any measurable random vector `W : \Omega \to
\mathrm{Fin}\, m \to \mathbb{R}` (`m \ge 1`) on a probability space whose entries are distinct
almost surely, any `c \le 1`, and any `\tau < m`,
`\mathbb{P}\{W_m \le \mathrm{finQuantile}\, W\, (1 - c)\} \le
\frac{\lceil (1 - c) m \rceil_+}{m} + \frac{\tau}{m} + \bar{\Psi}_\tau(W)`. -/
theorem prob_last_le_finQuantile_le {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → Fin m → ℝ) (hW : Measurable W)
    (h_distinct : ∀ᵐ ω ∂μ, Function.Injective (W ω))
    {c : ℝ} (hc : c ≤ 1) (τ : ℕ) (hτ : τ < m) :
    μ.real {ω : Ω | (W ω ⟨m - 1, by omega⟩ : EReal) ≤ finQuantile (W ω) (1 - c)} ≤
      (Nat.ceil ((1 - c) * (m : ℝ)) : ℝ) / (m : ℝ) +
        (τ : ℝ) / (m : ℝ) + avgSwitchCoeff μ W τ hτ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let r := m - τ
  have hr : 1 ≤ r := by omega
  have hrm : r ≤ m := Nat.sub_le m τ
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let a := 1 - (1 - c) * ((m : ℝ) / (r : ℝ))
  let E_last : Set Ω := {ω : Ω | (W ω ⟨m - 1, by omega⟩ : EReal) ≤ finQuantile (W ω) (1 - c)}
  let A_ev : Set (Fin (m - τ) → ℝ) :=
    {u : Fin (m - τ) → ℝ | (u ⟨m - τ - 1, by omega⟩ : EReal) ≤ finQuantile u (1 - a)}
  have hA_meas : MeasurableSet A_ev :=
    measurableSet_le_finQuantile hr (measurable_pi_apply ⟨m - τ - 1, by omega⟩) measurable_id
      (1 - a)
  have h_pt (k : Fin m) :
      μ.real E_last ≤
        μ.real {ω : Ω | (W ω k : EReal) ≤ finQuantile (W ω) (1 - c + (τ : ℝ) / (m : ℝ))} +
          switchCoeff μ W (k.1 + 1) τ (Nat.succ_pos k.1) k.2 hτ := by
    have hk1 : 1 ≤ k.1 + 1 := Nat.succ_pos k.1
    have hkm : k.1 + 1 ≤ m := k.2
    let W₀ : Ω → Fin (m - τ) → ℝ := fun ω ↦ delZero (k.1 + 1) τ hk1 hkm hτ (W ω)
    let W₁ : Ω → Fin (m - τ) → ℝ := fun ω ↦ delOne (k.1 + 1) τ hk1 hkm hτ (W ω)
    have hW₀ : Measurable W₀ := (measurable_delZero (k.1 + 1) τ hk1 hkm hτ).comp hW
    have hW₁ : Measurable W₁ := (measurable_delOne (k.1 + 1) τ hk1 hkm hτ).comp hW
    have h_sub₀ : E_last ⊆ W₀ ⁻¹' A_ev := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, A_ev, E_last, W₀] at hω ⊢
      have hlast := delZero_last (k.1 + 1) τ hk1 hkm hτ (W ω)
      rw [hlast]
      have hq := finQuantile_subvec_ge hr hrm (v := W ω) (w := W₀ ω)
        (delZeroIdx m (k.1 + 1) τ hk1 hkm hτ)
        (delZeroIdx_injective m (k.1 + 1) τ hk1 hkm hτ) (fun _ ↦ rfl) a
      have ha_mul : (1 - a) * ((r : ℝ) / (m : ℝ)) = 1 - c := by
        dsimp only [a]
        field_simp [hm_pos.ne', hr_pos.ne']
        ring
      rw [ha_mul] at hq
      exact hω.trans hq
    have h_sub₁ :
        W₁ ⁻¹' A_ev ⊆
          {ω : Ω | (W ω k : EReal) ≤ finQuantile (W ω) (1 - c + (τ : ℝ) / (m : ℝ))} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, A_ev, W₁] at hω ⊢
      have hlast := delOne_last (k.1 + 1) τ hk1 hkm hτ (W ω)
      have hk_eq : (⟨(k.1 + 1) - 1, by omega⟩ : Fin m) = k := by ext; simp
      rw [hk_eq] at hlast
      rw [hlast] at hω
      have hq := finQuantile_subvec_le hr hrm (v := W ω) (w := W₁ ω)
        (delOneIdx m (k.1 + 1) τ hk1 hkm hτ)
        (delOneIdx_injective m (k.1 + 1) τ hk1 hkm hτ) (fun _ ↦ rfl) a
      have ha_alg : 1 - a * ((r : ℝ) / (m : ℝ)) = 1 - c + (τ : ℝ) / (m : ℝ) := by
        dsimp only [a]
        field_simp [hm_pos.ne', hr_pos.ne']
        dsimp only [r]
        rw [Nat.cast_sub hτ.le]
        ring
      rw [ha_alg] at hq
      exact hω.trans hq
    have h_tv : (μ.map W₀).real A_ev ≤
        (μ.map W₁).real A_ev + switchCoeff μ W (k.1 + 1) τ hk1 hkm hτ := by
      rw [switchCoeff_def]
      exact measureReal_le_add_probTvDist hA_meas
    rw [map_measureReal_apply hW₀ hA_meas,
      map_measureReal_apply hW₁ hA_meas] at h_tv
    have hm₀ : μ.real E_last ≤ μ.real (W₀ ⁻¹' A_ev) := measureReal_mono h_sub₀
    have hm₁ :
        μ.real (W₁ ⁻¹' A_ev) ≤
          μ.real {ω : Ω | (W ω k : EReal) ≤ finQuantile (W ω) (1 - c + (τ : ℝ) / (m : ℝ))} :=
      measureReal_mono h_sub₁
    linarith
  let E_k : Fin m → Set Ω :=
    fun k ↦ {ω : Ω | (W ω k : EReal) ≤ finQuantile (W ω) (1 - c + (τ : ℝ) / (m : ℝ))}
  have hE_k_meas : ∀ k : Fin m, MeasurableSet (E_k k) := fun k ↦
    measurableSet_le_finQuantile hm ((measurable_pi_apply k).comp hW) hW
      (1 - c + (τ : ℝ) / (m : ℝ))
  have h_avg_meas :
      (1 / (m : ℝ)) * ∑ k : Fin m, μ.real (E_k k) =
        ∫ ω, ((1 / (m : ℝ)) * ∑ k : Fin m, (E_k k).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
    have hint : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        Integrable ((E_k k).indicator (fun _ ↦ (1 : ℝ))) μ :=
      fun k _ ↦ (integrable_const (1 : ℝ)).indicator (hE_k_meas k)
    rw [integral_const_mul, integral_finsetSum _ hint]
    refine congrArg ((1 / (m : ℝ)) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    exact (integral_indicator_one (hE_k_meas k)).symm
  have h_ceil_eq :
      (Nat.ceil ((1 - (c - (τ : ℝ) / (m : ℝ))) * (m : ℝ)) : ℝ) / (m : ℝ) =
        (Nat.ceil ((1 - c) * (m : ℝ)) : ℝ) / (m : ℝ) + (τ : ℝ) / (m : ℝ) := by
    have h_alg : (1 - (c - (τ : ℝ) / (m : ℝ))) * (m : ℝ) = (1 - c) * (m : ℝ) + (τ : ℝ) := by
      field_simp [hm_pos.ne']
      ring
    have h_nonneg : 0 ≤ (1 - c) * (m : ℝ) := mul_nonneg (by linarith) hm_pos.le
    rw [h_alg, Nat.ceil_add_natCast h_nonneg τ, Nat.cast_add, add_div]
  have h_int_le :
      ∫ ω, ((1 / (m : ℝ)) * ∑ k : Fin m, (E_k k).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ ≤
        (Nat.ceil ((1 - c) * (m : ℝ)) : ℝ) / (m : ℝ) + (τ : ℝ) / (m : ℝ) := by
    rw [← h_ceil_eq]
    have h_const_int :
        (∫ _ : Ω, ((Nat.ceil ((1 - (c - (τ : ℝ) / (m : ℝ))) * (m : ℝ)) : ℝ) / (m : ℝ)) ∂μ) =
          (Nat.ceil ((1 - (c - (τ : ℝ) / (m : ℝ))) * (m : ℝ)) : ℝ) / (m : ℝ) := by
      simp
    rw [← h_const_int]
    refine integral_mono_ae ?_ (integrable_const _) ?_
    · refine Integrable.const_mul ?_ _
      exact integrable_finsetSum _ fun k _ ↦
        (integrable_const (1 : ℝ)).indicator (hE_k_meas k)
    · filter_upwards [h_distinct] with ω hω_inj
      have h_sub_le : c - (τ : ℝ) / (m : ℝ) ≤ 1 :=
        (sub_le_self c (by positivity)).trans hc
      have hcdf := empCdf_finQuantile_le_of_injective hm (W ω) hω_inj h_sub_le
      have h_lvl : 1 - (c - (τ : ℝ) / (m : ℝ)) = 1 - c + (τ : ℝ) / (m : ℝ) := by ring
      have h_alg' :
          (1 - (c - (τ : ℝ) / (m : ℝ))) * (m : ℝ) = (1 - c + (τ : ℝ) / (m : ℝ)) * (m : ℝ) := by
        ring
      rw [h_lvl] at hcdf
      rw [h_alg']
      refine le_trans (le_of_eq (congrArg ((1 / (m : ℝ)) * ·)
        (Finset.sum_congr rfl fun k _ ↦ ?_))) hcdf
      rw [Set.indicator_apply]
      rfl
  have h_sum_pt :
      μ.real E_last ≤ (1 / (m : ℝ)) * ∑ k : Fin m, μ.real (E_k k) + avgSwitchCoeff μ W τ hτ := by
    rw [avgSwitchCoeff_def, ← mul_add]
    have hsum_le :
        ∑ _ : Fin m, μ.real E_last ≤
          ∑ k : Fin m, (μ.real (E_k k) + switchCoeff μ W (k.1 + 1) τ (Nat.succ_pos k.1) k.2 hτ) :=
      Finset.sum_le_sum fun k _ ↦ h_pt k
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_le
    calc μ.real E_last
      _ = (1 / (m : ℝ)) * ((m : ℝ) * μ.real E_last) := by field_simp [hm_pos.ne']
      _ ≤ (1 / (m : ℝ)) *
            ((∑ k : Fin m, μ.real (E_k k)) +
              ∑ k : Fin m, switchCoeff μ W (k.1 + 1) τ (Nat.succ_pos k.1) k.2 hτ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
  linarith

end QuantileSwitchCore

section PretrainedConformal

/-- Coverage lower bound for pretrained conformal prediction: for any time series
`Z : \Omega \to \mathrm{Fin}(n + 1) \to \mathcal{X} \times \mathcal{Y}` on a probability space,
any measurable score function `s` with memory `L \le n`, and any `\alpha \ge 0`,
`\mathbb{P}\{Y_{n+1} \in \widehat{C}_n(X_{n+1}; Z_n, \dots, Z_{n-L+1})\} \ge
1 - \alpha - \min_{\tau \in \{0, \dots, n - L\}}
\{\frac{\tau}{n - L + 1} + \bar{\Psi}_\tau(\mathbf{S})\}`,
where `S_i = s(Z_i; Z_{i-1}, \dots, Z_{i-L})` for `i = L + 1, \dots, n + 1`. -/
theorem pretrainedConformal_coverage_lower {n L : ℕ} {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin (n + 1) → X × Y) (hZ : Measurable Z)
    (s : (X × Y) × (Fin L → X × Y) → ℝ) (hs : Measurable s)
    (hL : L ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    let S : Ω → Fin (n - L + 1) → ℝ := fun ω ↦ lagScores s (Z ω ∘ Fin.cast (by omega))
    1 - α -
      ((Finset.univ : Finset (Fin (n - L + 1))).inf' Finset.univ_nonempty fun τ ↦
        (τ.1 : ℝ) / ((n - L + 1 : ℕ) : ℝ) + avgSwitchCoeff μ S τ.1 (by omega)) ≤
    μ.real {ω : Ω |
      (Z ω ⟨n, by omega⟩).2 ∈
        pretrainedConformalSet hL s (fun i : Fin n ↦ Z ω ⟨i.1, by omega⟩) α
          (Z ω ⟨n, by omega⟩).1} := by
  intro S
  have hS : Measurable S :=
    (measurable_lagScores hs).comp
      (Measurable.of_eval fun i ↦ (measurable_pi_apply (Fin.cast (by omega) i)).comp hZ)
  have h_cov_eq :
      {ω : Ω |
        (Z ω ⟨n, by omega⟩).2 ∈
          pretrainedConformalSet hL s (fun i : Fin n ↦ Z ω ⟨i.1, by omega⟩) α
            (Z ω ⟨n, by omega⟩).1} =
      {ω : Ω | (S ω ⟨(n - L + 1) - 1, by omega⟩ : EReal) ≤ finQuantile (S ω) (1 - α)} := by
    ext ω
    simp only [pretrainedConformalSet, Set.mem_ofPred_eq]
    have h_init :
        ∀ i : Fin (n - L),
          S ω ⟨i.1, by omega⟩ =
            s (Z ω ⟨i.1 + L, by omega⟩, fun j : Fin L ↦ Z ω ⟨i.1 + L - 1 - j.1, by omega⟩) := by
      intro i
      simp only [S, lagScores_apply, Function.comp_apply, Fin.cast_mk]
      congr 1
    have h_last :
        S ω ⟨n - L, by omega⟩ =
          s (Z ω ⟨n, by omega⟩, fun j : Fin L ↦ Z ω ⟨n - 1 - j.1, by omega⟩) := by
      simp only [S, lagScores_apply, Function.comp_apply, Fin.cast_mk]
      congr 1
      refine Prod.ext (congrArg (Z ω) (Fin.ext (by dsimp; omega))) (funext fun j ↦ ?_)
      dsimp only
      rw [lagHistory_apply]
      simp only [Function.comp_apply, Fin.cast_mk]
      exact congrArg (Z ω) (Fin.ext (by dsimp; omega))
    have hcal := le_finQuantile_cal_iff
      (fun i : Fin (n - L) ↦
        s (Z ω ⟨i.1 + L, by omega⟩, fun j : Fin L ↦ Z ω ⟨i.1 + L - 1 - j.1, by omega⟩))
      (S ω)
      (s (Z ω ⟨n, by omega⟩, fun j : Fin L ↦ Z ω ⟨n - 1 - j.1, by omega⟩))
      α h_init h_last
    simp only [Prod.mk.eta]
    have h_idx : (⟨(n - L + 1) - 1, by omega⟩ : Fin (n - L + 1)) = ⟨n - L, by omega⟩ := by
      ext; simp
    rw [h_idx, h_last]
    exact hcal
  rw [h_cov_eq]
  have h_pt :
      ∀ τ ∈ (Finset.univ : Finset (Fin (n - L + 1))),
        1 - α -
            μ.real {ω : Ω |
              (S ω ⟨(n - L + 1) - 1, by omega⟩ : EReal) ≤ finQuantile (S ω) (1 - α)} ≤
          (τ.1 : ℝ) / ((n - L + 1 : ℕ) : ℝ) + avgSwitchCoeff μ S τ.1 (by omega) := by
    intro τ _
    have h := prob_last_le_finQuantile_ge (by omega) μ S hS hα τ.1 (by omega)
    linarith
  have h_inf := Finset.le_inf' Finset.univ_nonempty _ h_pt
  linarith

/-- Coverage lower bound for pretrained conformal prediction in terms of the averaged switch
coefficients of the data sequence `Z` when `2L \le n`. -/
theorem pretrainedConformal_coverage_lower_switchCoeff_Z {n L : ℕ} {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin (n + 1) → X × Y) (hZ : Measurable Z)
    (s : (X × Y) × (Fin L → X × Y) → ℝ) (hs : Measurable s)
    (h2L : 2 * L ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    1 - α -
      ((Finset.univ : Finset (Fin (n - 2 * L + 1))).inf' Finset.univ_nonempty fun τ ↦
        ((τ.1 + L : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) +
          ((n + 1 : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) *
            avgSwitchCoeff μ Z τ.1 (by omega)) ≤
    μ.real {ω : Ω |
      (Z ω ⟨n, by omega⟩).2 ∈
        pretrainedConformalSet (by omega : L ≤ n) s (fun i : Fin n ↦ Z ω ⟨i.1, by omega⟩) α
          (Z ω ⟨n, by omega⟩).1} := by
  have hL : L ≤ n := by omega
  have h1 := pretrainedConformal_coverage_lower μ Z hZ s hs hL hα
  dsimp only at h1
  set S : Ω → Fin (n - L + 1) → ℝ := fun ω ↦ lagScores s (Z ω ∘ Fin.cast (by omega))
  have h_pt :
      ∀ τ ∈ (Finset.univ : Finset (Fin (n - 2 * L + 1))),
        1 - α -
            μ.real {ω : Ω |
              (Z ω ⟨n, by omega⟩).2 ∈
                pretrainedConformalSet hL s (fun i : Fin n ↦ Z ω ⟨i.1, by omega⟩) α
                  (Z ω ⟨n, by omega⟩).1} ≤
          ((τ.1 + L : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) +
            ((n + 1 : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) *
              avgSwitchCoeff μ Z τ.1 (by omega) := by
    intro τ _
    let τ' : Fin (n - L + 1) := ⟨τ.1 + L, by omega⟩
    have h_inf_le :
        ((Finset.univ : Finset (Fin (n - L + 1))).inf' Finset.univ_nonempty fun t ↦
          (t.1 : ℝ) / ((n - L + 1 : ℕ) : ℝ) + avgSwitchCoeff μ S t.1 (by omega)) ≤
        ((τ.1 + L : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) +
          avgSwitchCoeff μ S (τ.1 + L) (by omega) :=
      Finset.inf'_le (f := fun t : Fin (n - L + 1) ↦
        (t.1 : ℝ) / ((n - L + 1 : ℕ) : ℝ) + avgSwitchCoeff μ S t.1 (by omega))
        (Finset.mem_univ τ')
    have h_lag := avgSwitchCoeff_lagScores_le μ Z hZ s hs hL (τ.1 + L)
      (by omega) (by omega)
    have h_sub : (τ.1 + L) - L = τ.1 := Nat.add_sub_cancel τ.1 L
    have h_lag' :
        avgSwitchCoeff μ S (τ.1 + L) (by omega) ≤
          ((n + 1 : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) * avgSwitchCoeff μ Z τ.1 (by omega) := by
      simpa only [S, h_sub] using h_lag
    linarith
  have h_inf := Finset.le_inf' Finset.univ_nonempty _ h_pt
  linarith

/-- Coverage lower bound for pretrained conformal prediction under stationarity and `\beta`-mixing:
for a stationary time series `Z` with `\beta`-mixing coefficients `\beta(\tau)` and `2L \le n`,
`\mathbb{P}\{Y_{n+1} \in \widehat{C}_n(X_{n+1}; Z_n, \dots, Z_{n-L+1})\} \ge
1 - \alpha - \min_{\tau \in \{0, \dots, n - 2L\}} \{\frac{\tau + L}{n - L + 1} + 2\beta(\tau)\}`. -/
theorem pretrainedConformal_coverage_lower_betaMixing {n L : ℕ} {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin (n + 1) → X × Y) (hstat : IsStationaryTimeSeries μ Z)
    (s : (X × Y) × (Fin L → X × Y) → ℝ) (hs : Measurable s)
    (h2L : 2 * L ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    1 - α -
      ((Finset.univ : Finset (Fin (n - 2 * L + 1))).inf' Finset.univ_nonempty fun τ ↦
        ((τ.1 + L : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) + 2 * betaMixingCoeff μ Z τ.1) ≤
    μ.real {ω : Ω |
      (Z ω ⟨n, by omega⟩).2 ∈
        pretrainedConformalSet (by omega : L ≤ n) s (fun i : Fin n ↦ Z ω ⟨i.1, by omega⟩) α
          (Z ω ⟨n, by omega⟩).1} := by
  have hL : L ≤ n := by omega
  have h1 := pretrainedConformal_coverage_lower μ Z hstat.1 s hs hL hα
  dsimp only at h1
  set S : Ω → Fin (n - L + 1) → ℝ := fun ω ↦ lagScores s (Z ω ∘ Fin.cast (by omega))
  have h_nL_eq : (n - L) + L = n := Nat.sub_add_cancel hL
  have h_n2L_eq : (n - 2 * L) + 2 * L = n := Nat.sub_add_cancel h2L
  have h_pt :
      ∀ τ ∈ (Finset.univ : Finset (Fin (n - 2 * L + 1))),
        1 - α -
            μ.real {ω : Ω |
              (Z ω ⟨n, by omega⟩).2 ∈
                pretrainedConformalSet hL s (fun i : Fin n ↦ Z ω ⟨i.1, by omega⟩) α
                  (Z ω ⟨n, by omega⟩).1} ≤
          ((τ.1 + L : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) + 2 * betaMixingCoeff μ Z τ.1 := by
    intro τ _
    let τ' : Fin (n - L + 1) := ⟨τ.1 + L, by omega⟩
    have h_inf_le :
        ((Finset.univ : Finset (Fin (n - L + 1))).inf' Finset.univ_nonempty fun t ↦
          (t.1 : ℝ) / ((n - L + 1 : ℕ) : ℝ) + avgSwitchCoeff μ S t.1 (by omega)) ≤
        ((τ.1 + L : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) +
          avgSwitchCoeff μ S (τ.1 + L) (by omega) :=
      Finset.inf'_le (f := fun t : Fin (n - L + 1) ↦
        (t.1 : ℝ) / ((n - L + 1 : ℕ) : ℝ) + avgSwitchCoeff μ S t.1 (by omega))
        (Finset.mem_univ τ')
    have h_avg_le : avgSwitchCoeff μ S (τ.1 + L) (by omega) ≤ 2 * betaMixingCoeff μ Z τ.1 := by
      rw [avgSwitchCoeff_def]
      let m := n - L + 1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have h_sum_le :
          ∑ k : Fin m, switchCoeff μ S (k.1 + 1) (τ.1 + L) (Nat.succ_pos k.1) k.2 (by omega) ≤
            (m : ℝ) * (2 * betaMixingCoeff μ Z τ.1) := by
        calc ∑ k : Fin m, switchCoeff μ S (k.1 + 1) (τ.1 + L) (Nat.succ_pos k.1) k.2 (by omega)
          _ ≤ ∑ _ : Fin m, (2 * betaMixingCoeff μ Z τ.1) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have h_lag := switchCoeff_lagScores_le μ Z hstat.1 s hs hL
                (k.1 + 1) (τ.1 + L) (Nat.succ_pos k.1) k.2 (by omega) (by omega)
              have h_sub : (τ.1 + L) - L = τ.1 := Nat.add_sub_cancel τ.1 L
              refine h_lag.trans ?_
              by_cases hk_le : (k.1 + 1) + L ≤ n - ((τ.1 + L) - L)
              · have h_bm := switchCoeff_le_two_mul_betaMixing μ Z hstat
                  ((k.1 + 1) + L) ((τ.1 + L) - L) (by omega) hk_le (by omega)
                exact h_bm.trans_eq (by rw [h_sub])
              · have h_gt : n - ((τ.1 + L) - L) < (k.1 + 1) + L := by omega
                have h_zero := switchCoeff_eq_zero_of_gt_sub μ Z hstat
                  ((k.1 + 1) + L) ((τ.1 + L) - L) (by omega) (by omega) (by omega) h_gt
                rw [h_zero]
                exact mul_nonneg (by norm_num) (betaMixingCoeff_nonneg μ Z τ.1)
          _ = (m : ℝ) * (2 * betaMixingCoeff μ Z τ.1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (1 / (m : ℝ)) *
            ∑ k : Fin m, switchCoeff μ S (k.1 + 1) (τ.1 + L) (Nat.succ_pos k.1) k.2 (by omega)
        _ ≤ (1 / (m : ℝ)) * ((m : ℝ) * (2 * betaMixingCoeff μ Z τ.1)) :=
            mul_le_mul_of_nonneg_left h_sum_le (by positivity)
        _ = 2 * betaMixingCoeff μ Z τ.1 := by field_simp [hm_pos.ne']
    linarith
  have h_inf := Finset.le_inf' Finset.univ_nonempty _ h_pt
  linarith

/-- Exchangeable memoryless (`L = 0`) specialization: when `Z` is permutation-invariant and `s₀`
is memoryless, `memorylessConformalSet` achieves coverage at least `1 - \alpha`. -/
theorem memorylessConformal_coverage_lower_exchangeable {n : ℕ} {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin (n + 1) → X × Y) (hZ : Measurable Z)
    (hexch : ∀ σ : Equiv.Perm (Fin (n + 1)), μ.map (fun ω i ↦ Z ω (σ i)) = μ.map Z)
    (s₀ : X × Y → ℝ) (hs₀ : Measurable s₀) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤
      μ.real {ω : Ω |
        (Z ω ⟨n, by omega⟩).2 ∈
          memorylessConformalSet s₀ (fun i : Fin n ↦ Z ω ⟨i.1, by omega⟩) α
            (Z ω ⟨n, by omega⟩).1} := by
  have h_eq :
      {ω : Ω |
        (Z ω ⟨n, by omega⟩).2 ∈
          memorylessConformalSet s₀ (fun i : Fin n ↦ Z ω ⟨i.1, by omega⟩) α
            (Z ω ⟨n, by omega⟩).1} =
      {ω : Ω |
        (Z ω ⟨n, by omega⟩).2 ∈
          pretrainedConformalSet (Nat.zero_le n) (fun p ↦ s₀ p.1)
            (fun i : Fin n ↦ Z ω ⟨i.1, by omega⟩) α (Z ω ⟨n, by omega⟩).1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, memorylessConformalSet_eq_pretrainedConformalSet]
  rw [h_eq]
  have hs : Measurable (fun p : (X × Y) × (Fin 0 → X × Y) ↦ s₀ p.1) := hs₀.comp measurable_fst
  have h1 := pretrainedConformal_coverage_lower μ Z hZ (fun p ↦ s₀ p.1) hs (Nat.zero_le n) hα
  dsimp only at h1
  set S : Ω → Fin (n - 0 + 1) → ℝ :=
    fun ω ↦ lagScores (fun p : (X × Y) × (Fin 0 → X × Y) ↦ s₀ p.1) (Z ω ∘ Fin.cast (by omega))
  have hS : Measurable S :=
    (measurable_lagScores hs).comp
      (Measurable.of_eval fun i ↦ (measurable_pi_apply (Fin.cast (by omega) i)).comp hZ)
  let τ₀ : Fin (n - 0 + 1) := ⟨0, by omega⟩
  have h_inf_le :
      ((Finset.univ : Finset (Fin (n - 0 + 1))).inf' Finset.univ_nonempty fun τ ↦
        (τ.1 : ℝ) / ((n - 0 + 1 : ℕ) : ℝ) + avgSwitchCoeff μ S τ.1 (by omega)) ≤
      (0 : ℝ) / ((n - 0 + 1 : ℕ) : ℝ) + avgSwitchCoeff μ S 0 (by omega) := by
    have hle := Finset.inf'_le (f := fun τ : Fin (n - 0 + 1) ↦
      (τ.1 : ℝ) / ((n - 0 + 1 : ℕ) : ℝ) + avgSwitchCoeff μ S τ.1 (by omega))
      (Finset.mem_univ τ₀)
    have hτ₀_val : ((τ₀ : Fin (n - 0 + 1)).1 : ℝ) = 0 := by simp [τ₀]
    rw [hτ₀_val] at hle
    exact hle
  have hexch_S : ∀ σ : Equiv.Perm (Fin (n - 0 + 1)), μ.map (fun ω i ↦ S ω (σ i)) = μ.map S := by
    intro σ
    let σ' : Equiv.Perm (Fin (n + 1)) :=
      (finCongr (by omega : n - 0 + 1 = n + 1)).symm.trans
        (σ.trans (finCongr (by omega : n - 0 + 1 = n + 1)))
    let mapS : (Fin (n + 1) → X × Y) → (Fin (n - 0 + 1) → ℝ) :=
      fun z i ↦ s₀ (z ⟨i.1, by have := i.2; omega⟩)
    have hmapS : Measurable mapS :=
      Measurable.of_eval fun i ↦
        hs₀.comp (measurable_pi_apply (⟨i.1, by have := i.2; omega⟩ : Fin (n + 1)))
    have hS_eq : S = mapS ∘ Z := by
      funext ω i
      simp [S, mapS, lagScores_apply]
    have hS_perm : (fun ω i ↦ S ω (σ i)) = mapS ∘ (fun ω j ↦ Z ω (σ' j)) := by
      funext ω i
      simp only [Function.comp_apply, S, mapS, lagScores_apply, σ', Equiv.trans_apply,
        finCongr_apply, Fin.cast_mk]
      congr 1
    rw [hS_perm, hS_eq, ← Measure.map_map hmapS (by fun_prop),
      ← Measure.map_map hmapS hZ, hexch σ']
  have h_avg_zero : avgSwitchCoeff μ S 0 (by omega) = 0 := by
    rw [avgSwitchCoeff_def]
    have hsum0 :
        ∑ k : Fin (n - 0 + 1),
          switchCoeff μ S (k.1 + 1) 0 (Nat.succ_pos k.1) k.2 (by omega) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      exact switchCoeff_eq_zero_of_perm_invariant μ S hS hexch_S (k.1 + 1) 0 (Nat.succ_pos k.1) k.2
        (by omega)
    rw [hsum0, mul_zero]
  rw [zero_div, zero_add, h_avg_zero] at h_inf_le
  linarith

/-- Coverage upper bound against over-coverage: when the scores `S_{L+1}, \dots, S_{n+1}` are
distinct almost surely and `\alpha \le 1`,
`\mathbb{P}\{Y_{n+1} \in \widehat{C}_n(X_{n+1}; Z_n, \dots, Z_{n-L+1})\} \le
\frac{\lceil (1 - \alpha)(n - L + 1) \rceil_+}{n - L + 1} +
\min_{\tau \in \{0, \dots, n - L\}} \{\frac{\tau}{n - L + 1} + \bar{\Psi}_\tau(\mathbf{S})\}`. -/
theorem pretrainedConformal_coverage_upper {n L : ℕ} {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin (n + 1) → X × Y) (hZ : Measurable Z)
    (s : (X × Y) × (Fin L → X × Y) → ℝ) (hs : Measurable s)
    (hL : L ≤ n) {α : ℝ} (hα : α ≤ 1)
    (h_distinct :
      ∀ᵐ ω ∂μ,
        Function.Injective
          (lagScores s (Z ω ∘ Fin.cast (by omega : (n - L + 1) + L = n + 1)))) :
    let S : Ω → Fin (n - L + 1) → ℝ := fun ω ↦ lagScores s (Z ω ∘ Fin.cast (by omega))
    μ.real {ω : Ω |
      (Z ω ⟨n, by omega⟩).2 ∈
        pretrainedConformalSet hL s (fun i : Fin n ↦ Z ω ⟨i.1, by omega⟩) α
          (Z ω ⟨n, by omega⟩).1} ≤
    (Nat.ceil ((1 - α) * ((n - L + 1 : ℕ) : ℝ)) : ℝ) / ((n - L + 1 : ℕ) : ℝ) +
      ((Finset.univ : Finset (Fin (n - L + 1))).inf' Finset.univ_nonempty fun τ ↦
        (τ.1 : ℝ) / ((n - L + 1 : ℕ) : ℝ) + avgSwitchCoeff μ S τ.1 (by omega)) := by
  intro S
  have hS : Measurable S :=
    (measurable_lagScores hs).comp
      (Measurable.of_eval fun i ↦ (measurable_pi_apply (Fin.cast (by omega) i)).comp hZ)
  have h_cov_eq :
      {ω : Ω |
        (Z ω ⟨n, by omega⟩).2 ∈
          pretrainedConformalSet hL s (fun i : Fin n ↦ Z ω ⟨i.1, by omega⟩) α
            (Z ω ⟨n, by omega⟩).1} =
      {ω : Ω | (S ω ⟨(n - L + 1) - 1, by omega⟩ : EReal) ≤ finQuantile (S ω) (1 - α)} := by
    ext ω
    simp only [pretrainedConformalSet, Set.mem_ofPred_eq]
    have h_init :
        ∀ i : Fin (n - L),
          S ω ⟨i.1, by omega⟩ =
            s (Z ω ⟨i.1 + L, by omega⟩, fun j : Fin L ↦ Z ω ⟨i.1 + L - 1 - j.1, by omega⟩) := by
      intro i
      simp only [S, lagScores_apply, Function.comp_apply, Fin.cast_mk]
      congr 1
    have h_last :
        S ω ⟨n - L, by omega⟩ =
          s (Z ω ⟨n, by omega⟩, fun j : Fin L ↦ Z ω ⟨n - 1 - j.1, by omega⟩) := by
      simp only [S, lagScores_apply, Function.comp_apply, Fin.cast_mk]
      congr 1
      refine Prod.ext (congrArg (Z ω) (Fin.ext (by dsimp; omega))) (funext fun j ↦ ?_)
      dsimp only
      rw [lagHistory_apply]
      simp only [Function.comp_apply, Fin.cast_mk]
      exact congrArg (Z ω) (Fin.ext (by dsimp; omega))
    have hcal := le_finQuantile_cal_iff
      (fun i : Fin (n - L) ↦
        s (Z ω ⟨i.1 + L, by omega⟩, fun j : Fin L ↦ Z ω ⟨i.1 + L - 1 - j.1, by omega⟩))
      (S ω)
      (s (Z ω ⟨n, by omega⟩, fun j : Fin L ↦ Z ω ⟨n - 1 - j.1, by omega⟩))
      α h_init h_last
    simp only [Prod.mk.eta]
    have h_idx : (⟨(n - L + 1) - 1, by omega⟩ : Fin (n - L + 1)) = ⟨n - L, by omega⟩ := by
      ext; simp
    rw [h_idx, h_last]
    exact hcal
  rw [h_cov_eq]
  have h_pt :
      ∀ τ ∈ (Finset.univ : Finset (Fin (n - L + 1))),
        μ.real {ω : Ω |
            (S ω ⟨(n - L + 1) - 1, by omega⟩ : EReal) ≤ finQuantile (S ω) (1 - α)} -
          (Nat.ceil ((1 - α) * ((n - L + 1 : ℕ) : ℝ)) : ℝ) / ((n - L + 1 : ℕ) : ℝ) ≤
        (τ.1 : ℝ) / ((n - L + 1 : ℕ) : ℝ) + avgSwitchCoeff μ S τ.1 (by omega) := by
    intro τ _
    have h := prob_last_le_finQuantile_le (by omega) μ S hS h_distinct hα τ.1 (by omega)
    linarith
  have h_inf := Finset.le_inf' Finset.univ_nonempty _ h_pt
  linarith

end PretrainedConformal

end Papers.arxiv_2510_02471
