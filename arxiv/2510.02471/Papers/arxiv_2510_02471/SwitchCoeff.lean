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

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Probability.Process.PathLaw.ProcessShift

import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Data.Finset.Fold

/-!
# Block Deletion Operators, Switch Coefficients, and Mixing Bounds

This module formalizes the dependence quantification framework for conformal prediction on time
series from Barber and Pananjady (`arXiv:2510.02471v2`, Section 2 and Appendix A.5).

## Main declarations

* `Papers.«arxiv-2510.02471».probTvDist`: probability-scale total variation distance
  `\mathrm{d}_{\mathrm{TV}}(\mu, \nu) = \mathrm{tvDist}(\mu, \nu) / 2`, together with eventwise
  bounds, data processing, product stability, and mixture bounds.
* `Papers.«arxiv-2510.02471».delZeroIdx`, `Papers.«arxiv-2510.02471».delOneIdx`,
  `Papers.«arxiv-2510.02471».delZero`, `Papers.«arxiv-2510.02471».delOne`: the block deletion
  operators `\Delta^0_{k,\tau}` and `\Delta^1_{k,\tau}` removing `\tau` entries from a vector of
  length `m`.
* `Papers.«arxiv-2510.02471».switchCoeff`, `Papers.«arxiv-2510.02471».avgSwitchCoeff`: the
  individual switch coefficients `\Psi_{k,\tau}(W)` and their average `\bar{\Psi}_\tau(W)`.
* `Papers.«arxiv-2510.02471».IsStationaryTimeSeries`,
  `Papers.«arxiv-2510.02471».isStationaryTimeSeries_of_shift_invariant`: finite-block stationarity
  of a time series and its bridge from shift invariance of the path law.
* `Papers.«arxiv-2510.02471».betaMixingCoeff`: the `\beta`-mixing coefficient `\beta(\tau)` over
  lags `1 \le k \le n - \tau`.
* `Papers.«arxiv-2510.02471».switchCoeff_le_two_mul_betaMixing`,
  `Papers.«arxiv-2510.02471».switchCoeff_eq_zero_of_gt_sub`: upper bounds on the switch
  coefficients of a stationary time series in terms of `\beta(\tau)`.
* `Papers.«arxiv-2510.02471».lagHistory`, `Papers.«arxiv-2510.02471».lagScores`,
  `Papers.«arxiv-2510.02471».switchCoeff_lagScores_le`,
  `Papers.«arxiv-2510.02471».avgSwitchCoeff_lagScores_le`: lag-`L` conformity scores and the
  comparison between score switch coefficients and data switch coefficients.

## Source correspondence

* `Definition 1` (`\label{def:deletion}`, `main1.tex` lines 201-210): `delZeroIdx`, `delOneIdx`,
  `delZero`, `delOne`, `delZero_last`, `delOne_last`.
* `Figure 1` (`\label{fig:illustrate_subvectors_1}`, `main1.tex` lines 213-235):
  `delZero_ten_three_five`, `delOne_ten_three_five`.
* `Figure 2` (`\label{fig:illustrate_subvectors_2}`, `main1.tex` lines 213-235):
  `delZero_ten_eight_five`, `delOne_ten_eight_five`.
* `Definition 2` (`\label{def:Delta}`, `main1.tex` lines 249-254): `switchCoeff`,
  `avgSwitchCoeff`, `switchCoeff_eq_zero_of_perm_invariant`.
* `Proposition 1` (`\label{prop:beta_mixing}`, `main1.tex` lines 268-276 and Appendix A.5,
  lines 557-572): `switchCoeff_le_two_mul_betaMixing` and `switchCoeff_eq_zero_of_gt_sub`.
* `Proposition 2` (`\label{prop:Z_vs_S}`, `main1.tex` lines 291-296 and Appendix A.5,
  lines 575-596): `switchCoeff_lagScores_le`, `switchCoeff_memoryless_le`,
  `avgSwitchCoeff_lagScores_le_sum`, and `avgSwitchCoeff_lagScores_le`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2510_02471

/-! ### 1. Probability-scale total variation distance -/

section ProbTvDist

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Probability-scale total variation distance between two measures, normalized to lie in `[0, 1]`
on probability measures: `\mathrm{probTvDist}(\mu, \nu) = \mathrm{tvDist}(\mu, \nu) / 2`. -/
noncomputable def probTvDist (μ ν : Measure α) : ℝ :=
  tvDist μ ν / 2

/-- Unfolding lemma for `probTvDist`. -/
theorem probTvDist_def (μ ν : Measure α) :
    probTvDist μ ν = tvDist μ ν / 2 :=
  rfl

/-- Probability-scale total variation distance is nonnegative. -/
theorem probTvDist_nonneg (μ ν : Measure α) :
    0 ≤ probTvDist μ ν :=
  div_nonneg tvDist_nonneg (by norm_num)

/-- Probability-scale total variation distance from a measure to itself is zero. -/
@[simp]
theorem probTvDist_self (μ : Measure α) :
    probTvDist μ μ = 0 := by
  simp [probTvDist_def]

/-- Probability-scale total variation distance is symmetric. -/
theorem probTvDist_comm (μ ν : Measure α) :
    probTvDist μ ν = probTvDist ν μ := by
  simp [probTvDist_def, tvDist_comm]

/-- Triangle inequality for probability-scale total variation distance. -/
theorem probTvDist_triangle (μ ν ξ : Measure α) [IsFiniteMeasure ν] :
    probTvDist μ ξ ≤ probTvDist μ ν + probTvDist ν ξ := by
  simp only [probTvDist_def]
  linarith [tvDist_triangle μ ν ξ]

/-- Probability-scale total variation distance between probability measures is at most `1`. -/
theorem probTvDist_le_one (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist μ ν ≤ 1 := by
  rw [probTvDist_def]
  have h1 : etvDist μ ν ≤ 2 := by
    calc etvDist μ ν ≤ μ Set.univ + ν Set.univ := etvDist_le_add
      _ = 1 + 1 := by simp
      _ = 2 := by norm_num
  have h2 : tvDist μ ν ≤ 2 := by
    have := ENNReal.toReal_mono (by simp) h1
    simpa [tvDist] using this
  linarith

/-- For probability measures, the difference of real masses of any measurable event is bounded
by `probTvDist`. -/
theorem abs_measureReal_sub_le_probTvDist {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ probTvDist μ ν := by
  have h_le (μ₁ ν₁ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁] :
      μ₁.real s - ν₁.real s ≤ probTvDist μ₁ ν₁ := by
    have h_etv : etvDist μ₁ ν₁ ≤ 2 * ENNReal.ofReal (probTvDist μ₁ ν₁) := by
      rw [probTvDist_def, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num), mul_div_cancel₀ _ (by norm_num), ofReal_tvDist]
    have h_univ : μ₁ Set.univ = ν₁ Set.univ := by rw [measure_univ, measure_univ]
    have h_ev := (etvDist_le_two_mul_iff h_univ).mp h_etv s hs
    have h_real := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν₁ s, ENNReal.ofReal_ne_top⟩) h_ev
    rw [ENNReal.toReal_add (measure_ne_top ν₁ s) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (probTvDist_nonneg μ₁ ν₁)] at h_real
    linarith [show μ₁.real s = (μ₁ s).toReal from rfl, show ν₁.real s = (ν₁ s).toReal from rfl]
  rw [abs_sub_le_iff]
  refine ⟨h_le μ ν, ?_⟩
  rw [probTvDist_comm]
  exact h_le ν μ

/-- Upper bound on the real mass of a measurable event in terms of another probability measure and
`probTvDist`. -/
theorem measureReal_le_add_probTvDist {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    μ.real s ≤ ν.real s + probTvDist μ ν := by
  linarith [(abs_sub_le_iff.mp (abs_measureReal_sub_le_probTvDist (μ := μ) (ν := ν) hs)).1]

/-- Lower-bound rearrangement of `measureReal_le_add_probTvDist`. -/
theorem measureReal_sub_probTvDist_le {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    μ.real s - probTvDist μ ν ≤ ν.real s := by
  linarith [measureReal_le_add_probTvDist (μ := μ) (ν := ν) hs]

private lemma etvDist_map_le {f : α → β} (hf : Measurable f) (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    etvDist (μ.map f) (ν.map f) ≤ etvDist μ ν := by
  rw [etvDist_eq_iSup_sub_add_iSup_sub, etvDist_eq_iSup_sub_add_iSup_sub]
  refine add_le_add ?_ ?_
  · refine iSup₂_le fun B hB ↦ ?_
    rw [Measure.map_apply hf hB, Measure.map_apply hf hB]
    exact le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) ↦ μ A - ν A) (f ⁻¹' B) (hf hB)
  · refine iSup₂_le fun B hB ↦ ?_
    rw [Measure.map_apply hf hB, Measure.map_apply hf hB]
    exact le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) ↦ ν A - μ A) (f ⁻¹' B) (hf hB)

/-- Data processing inequality for probability-scale total variation distance under measurable
maps. -/
theorem probTvDist_map_le {f : α → β} (hf : Measurable f) (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    probTvDist (μ.map f) (ν.map f) ≤ probTvDist μ ν := by
  simp only [probTvDist_def, tvDist]
  have h := ENNReal.toReal_mono (etvDist_ne_top μ ν) (etvDist_map_le hf μ ν)
  linarith

/-- Pushforward along a measurable equivalence preserves `probTvDist`. -/
theorem probTvDist_map_eq_of_measurableEquiv (e : α ≃ᵐ β) (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    probTvDist (μ.map e) (ν.map e) = probTvDist μ ν := by
  refine le_antisymm (probTvDist_map_le e.measurable μ ν) ?_
  have h := probTvDist_map_le e.symm.measurable (μ.map e) (ν.map e)
  simpa [Measure.map_map e.symm.measurable e.measurable] using h

private lemma etvDist_prod_right_le (μ ν : Measure α) (ρ : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsProbabilityMeasure ρ] :
    etvDist (μ.prod ρ) (ν.prod ρ) ≤ etvDist μ ν := by
  set c := ⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A
  set d := ⨆ (A : Set α) (_ : MeasurableSet A), ν A - μ A
  have h_step (μ₁ ν₁ : Measure α) [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁]
      (S : Set (α × β)) (hS : MeasurableSet S) :
      (μ₁.prod ρ) S ≤ (ν₁.prod ρ) S + ⨆ (A : Set α) (_ : MeasurableSet A), μ₁ A - ν₁ A := by
    rw [Measure.prod_apply_symm hS, Measure.prod_apply_symm hS]
    set bound := ⨆ (A : Set α) (_ : MeasurableSet A), μ₁ A - ν₁ A
    have hconst : AEMeasurable (fun _ : β ↦ bound) ρ :=
      (measurable_const : Measurable fun _ : β ↦ bound).aemeasurable
    calc ∫⁻ y, μ₁ ((fun x ↦ (x, y)) ⁻¹' S) ∂ρ
      _ ≤ ∫⁻ y, (ν₁ ((fun x ↦ (x, y)) ⁻¹' S) + bound) ∂ρ := by
          refine lintegral_mono fun y ↦ ?_
          have hAy : MeasurableSet ((fun x ↦ (x, y)) ⁻¹' S) := measurable_prodMk_right hS
          have hle : μ₁ ((fun x ↦ (x, y)) ⁻¹' S) - ν₁ ((fun x ↦ (x, y)) ⁻¹' S) ≤ bound :=
            le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) ↦ μ₁ A - ν₁ A) _ hAy
          calc μ₁ ((fun x ↦ (x, y)) ⁻¹' S)
            _ ≤ ν₁ ((fun x ↦ (x, y)) ⁻¹' S) +
                  (μ₁ ((fun x ↦ (x, y)) ⁻¹' S) - ν₁ ((fun x ↦ (x, y)) ⁻¹' S)) := le_add_tsub
            _ ≤ ν₁ ((fun x ↦ (x, y)) ⁻¹' S) + bound := by gcongr
      _ = (∫⁻ y, ν₁ ((fun x ↦ (x, y)) ⁻¹' S) ∂ρ) + ∫⁻ _, bound ∂ρ :=
          lintegral_add_right' _ hconst
      _ = (∫⁻ y, ν₁ ((fun x ↦ (x, y)) ⁻¹' S) ∂ρ) + bound := by simp
  calc etvDist (μ.prod ρ) (ν.prod ρ)
    _ ≤ c + d := etvDist_le_of_forall_le_add (h_step μ ν) (h_step ν μ)
    _ = etvDist μ ν := etvDist_eq_iSup_sub_add_iSup_sub.symm

/-- Taking the product on the right with a fixed probability measure preserves `probTvDist`. -/
@[simp]
theorem probTvDist_prod_right (μ ν : Measure α) (ρ : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsProbabilityMeasure ρ] :
    probTvDist (μ.prod ρ) (ν.prod ρ) = probTvDist μ ν := by
  refine le_antisymm ?_ ?_
  · simp only [probTvDist_def, tvDist]
    have h := ENNReal.toReal_mono (etvDist_ne_top μ ν) (etvDist_prod_right_le μ ν ρ)
    linarith
  · have h := probTvDist_map_le measurable_fst (μ.prod ρ) (ν.prod ρ)
    simpa [Measure.map_fst_prod] using h

/-- Taking the product on the left with a fixed probability measure preserves `probTvDist`. -/
@[simp]
theorem probTvDist_prod_left (ρ : Measure α) (μ ν : Measure β)
    [IsProbabilityMeasure ρ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    probTvDist (ρ.prod μ) (ρ.prod ν) = probTvDist μ ν := by
  let e : α × β ≃ᵐ β × α := MeasurableEquiv.prodComm
  have h1 : (ρ.prod μ).map e = μ.prod ρ := Measure.prod_swap
  have h2 : (ρ.prod ν).map e = ν.prod ρ := Measure.prod_swap
  rw [← probTvDist_map_eq_of_measurableEquiv e (ρ.prod μ) (ρ.prod ν), h1, h2,
    probTvDist_prod_right]

/-- Total variation bound between two mixtures sharing a common `(1 - p)` vs `(1 - q)` component
`Q` with `0 ≤ p ≤ q ≤ 1`. -/
theorem probTvDist_mixture_le {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    (P₀ P₁ Q : Measure α) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure Q] :
    probTvDist (ENNReal.ofReal p • P₀ + ENNReal.ofReal (1 - p) • Q)
      (ENNReal.ofReal q • P₁ + ENNReal.ofReal (1 - q) • Q) ≤ q := by
  set μ := ENNReal.ofReal p • P₀ + ENNReal.ofReal (1 - p) • Q
  set ν := ENNReal.ofReal q • P₁ + ENNReal.ofReal (1 - q) • Q
  have hq0 : 0 ≤ q := hp0.trans hpq
  have h1p : 0 ≤ 1 - p := by linarith
  have h1q : 0 ≤ 1 - q := by linarith
  have hqp : 0 ≤ q - p := by linarith
  have hμ_univ : μ Set.univ = 1 := by
    simp [μ, ← ENNReal.ofReal_add hp0 h1p]
  have hν_univ : ν Set.univ = 1 := by
    simp [ν, ← ENNReal.ofReal_add hq0 h1q]
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [hμ_univ]⟩
  have h_etv : etvDist μ ν ≤ 2 * ENNReal.ofReal q := by
    rw [etvDist_le_two_mul_iff (hμ_univ.trans hν_univ.symm)]
    intro A _
    have hsplit : ENNReal.ofReal (1 - p) = ENNReal.ofReal (q - p) + ENNReal.ofReal (1 - q) := by
      rw [← ENNReal.ofReal_add hqp h1q]
      ring_nf
    have hP₀ : P₀ A ≤ 1 := by simpa using measure_mono (Set.subset_univ A) (μ := P₀)
    have hQ : Q A ≤ 1 := by simpa using measure_mono (Set.subset_univ A) (μ := Q)
    calc μ A
      _ = ENNReal.ofReal p * P₀ A + (ENNReal.ofReal (q - p) + ENNReal.ofReal (1 - q)) * Q A := by
          simp [μ, hsplit]
      _ = ENNReal.ofReal p * P₀ A + ENNReal.ofReal (q - p) * Q A +
            ENNReal.ofReal (1 - q) * Q A := by
          ring
      _ ≤ ENNReal.ofReal p * 1 + ENNReal.ofReal (q - p) * 1 + ENNReal.ofReal (1 - q) * Q A := by
          gcongr
      _ = ENNReal.ofReal q + ENNReal.ofReal (1 - q) * Q A := by
          simp only [mul_one, ← ENNReal.ofReal_add hp0 hqp, add_sub_cancel]
      _ ≤ (ENNReal.ofReal q + ENNReal.ofReal q * P₁ A) + ENNReal.ofReal (1 - q) * Q A := by
          gcongr
          exact le_self_add
      _ = ν A + ENNReal.ofReal q := by
          simp only [ν, add_apply, smul_apply, smul_eq_mul]
          ac_rfl
  rw [probTvDist_def, tvDist]
  have h_real := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
    h_etv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hq0] at h_real
  linarith

end ProbTvDist

/-! ### 2. Block deletion operators -/

section Deletion

/-- Index map for the first block-deletion operator `\Delta^0_{k,\tau}` on vectors of length
`m`. -/
def delZeroIdx (m k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m) (i : Fin (m - τ)) : Fin m :=
  if h1 : k ≤ m - 1 - τ then
    if h2 : i.1 < m - τ - k then
      ⟨i.1, Nat.lt_trans (by omega : i.1 < m - k)
        (Nat.sub_lt (Nat.lt_of_lt_of_le hk hkm) hk)⟩
    else
      ⟨i.1 + τ, by have := i.2; omega⟩
  else
    ⟨i.1 + τ, by have := i.2; omega⟩

/-- Index map for the second block-deletion operator `\Delta^1_{k,\tau}` on vectors of length
`m`. -/
def delOneIdx (m k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m) (i : Fin (m - τ)) : Fin m :=
  if h1 : k ≤ m - 1 - τ then
    if h2 : i.1 < m - τ - k then
      ⟨k + τ + i.1, Nat.lt_of_lt_of_le
        (by have := i.2; omega : k + τ + i.1 < m - 1 + 1)
        (Nat.sub_add_cancel (Nat.le_trans hk hkm)).le⟩
    else
      ⟨i.1 - (m - τ - k), Nat.lt_of_lt_of_le
        (by have := i.2; omega : i.1 - (m - τ - k) < k) hkm⟩
  else
    ⟨k + τ - m + i.1, Nat.lt_of_lt_of_le
      (by have := i.2; omega : k + τ - m + i.1 < k) hkm⟩

/-- The index map `delZeroIdx` is injective. -/
theorem delZeroIdx_injective (m k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m) :
    Function.Injective (delZeroIdx m k τ hk hkm hτ) := by
  intro i j hij
  have hi := i.2
  have hj := j.2
  unfold delZeroIdx at hij
  split_ifs at hij <;> simp only [Fin.mk.injEq] at hij <;> ext <;> omega

/-- The index map `delOneIdx` is injective. -/
theorem delOneIdx_injective (m k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m) :
    Function.Injective (delOneIdx m k τ hk hkm hτ) := by
  intro i j hij
  have hi := i.2
  have hj := j.2
  unfold delOneIdx at hij
  split_ifs at hij <;> simp only [Fin.mk.injEq] at hij <;> ext <;> omega

/-- First block-deletion operator `\Delta^0_{k,\tau}` removing `\tau` entries from a vector of
length `m`. -/
def delZero {m : ℕ} {α : Type*} (k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m)
    (w : Fin m → α) : Fin (m - τ) → α :=
  fun i ↦ w (delZeroIdx m k τ hk hkm hτ i)

/-- Second block-deletion operator `\Delta^1_{k,\tau}` removing `\tau` entries from a vector of
length `m`. -/
def delOne {m : ℕ} {α : Type*} (k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m)
    (w : Fin m → α) : Fin (m - τ) → α :=
  fun i ↦ w (delOneIdx m k τ hk hkm hτ i)

/-- Evaluation lemma for `delZero`. -/
theorem delZero_apply {m : ℕ} {α : Type*} (k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m)
    (w : Fin m → α) (i : Fin (m - τ)) :
    delZero k τ hk hkm hτ w i = w (delZeroIdx m k τ hk hkm hτ i) :=
  rfl

/-- Evaluation lemma for `delOne`. -/
theorem delOne_apply {m : ℕ} {α : Type*} (k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m)
    (w : Fin m → α) (i : Fin (m - τ)) :
    delOne k τ hk hkm hτ w i = w (delOneIdx m k τ hk hkm hτ i) :=
  rfl

/-- The last entry of `delZero k τ ... w` is always the last entry `w ⟨m - 1, _⟩` of `w`. -/
@[simp]
theorem delZero_last {m : ℕ} {α : Type*} (k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m)
    (w : Fin m → α) :
    delZero k τ hk hkm hτ w ⟨m - τ - 1, by omega⟩ = w ⟨m - 1, by omega⟩ := by
  simp only [delZero_apply, delZeroIdx]
  split_ifs with h1 h2
  · omega
  · congr 1; ext; dsimp; omega
  · congr 1; ext; dsimp; omega

/-- The last entry of `delOne k τ ... w` is always the `k`-th entry `w ⟨k - 1, _⟩` of `w`. -/
@[simp]
theorem delOne_last {m : ℕ} {α : Type*} (k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m)
    (w : Fin m → α) :
    delOne k τ hk hkm hτ w ⟨m - τ - 1, by omega⟩ = w ⟨k - 1, by omega⟩ := by
  simp only [delOne_apply, delOneIdx]
  split_ifs with h1 h2
  · omega
  · congr 1; ext; dsimp; omega
  · congr 1; ext; dsimp; omega

/-- When `k = m`, the two block-deletion operators `delOne` and `delZero` coincide. -/
theorem delOne_eq_delZero_of_eq {m : ℕ} {α : Type*} (k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hτ : τ < m) (h : k = m) (w : Fin m → α) :
    delOne k τ hk hkm hτ w = delZero k τ hk hkm hτ w := by
  funext i
  simp only [delOne_apply, delZero_apply, delOneIdx, delZeroIdx]
  split_ifs with h1 h2
  · omega
  · omega
  · congr 1; ext; dsimp; omega

/-- `delZero` is measurable with respect to the product `\sigma`-algebras. -/
@[fun_prop]
theorem measurable_delZero {m : ℕ} {α : Type*} [MeasurableSpace α] (k τ : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m) :
    Measurable (delZero (α := α) k τ hk hkm hτ) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (delZeroIdx m k τ hk hkm hτ i)

/-- `delOne` is measurable with respect to the product `\sigma`-algebras. -/
@[fun_prop]
theorem measurable_delOne {m : ℕ} {α : Type*} [MeasurableSpace α] (k τ : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m) :
    Measurable (delOne (α := α) k τ hk hkm hτ) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (delOneIdx m k τ hk hkm hτ i)

/-- Example verification for `m = 10`, `k = 3`, `τ = 5`: `delZero` selects indices
`(0, 1, 7, 8, 9)`. -/
theorem delZero_ten_three_five {α : Type*} (w : Fin 10 → α) :
    delZero 3 5 (by omega) (by omega) (by omega) w = ![w 0, w 1, w 7, w 8, w 9] := by
  funext i
  fin_cases i <;> rfl

/-- Example verification for `m = 10`, `k = 3`, `τ = 5`: `delOne` selects indices
`(8, 9, 0, 1, 2)`. -/
theorem delOne_ten_three_five {α : Type*} (w : Fin 10 → α) :
    delOne 3 5 (by omega) (by omega) (by omega) w = ![w 8, w 9, w 0, w 1, w 2] := by
  funext i
  fin_cases i <;> rfl

/-- Example verification for `m = 10`, `k = 8`, `τ = 5`: `delZero` selects indices
`(5, 6, 7, 8, 9)`. -/
theorem delZero_ten_eight_five {α : Type*} (w : Fin 10 → α) :
    delZero 8 5 (by omega) (by omega) (by omega) w = ![w 5, w 6, w 7, w 8, w 9] := by
  funext i
  fin_cases i <;> rfl

/-- Example verification for `m = 10`, `k = 8`, `τ = 5`: `delOne` selects indices
`(3, 4, 5, 6, 7)`. -/
theorem delOne_ten_eight_five {α : Type*} (w : Fin 10 → α) :
    delOne 8 5 (by omega) (by omega) (by omega) w = ![w 3, w 4, w 5, w 6, w 7] := by
  funext i
  fin_cases i <;> rfl

end Deletion

/-! ### 3. Switch coefficients -/

section SwitchCoeff

/-- The `k`-th switch coefficient `\Psi_{k,\tau}(W)` at lag `\tau`, defined as the probability-scale
total variation distance between the laws of `\Delta^0_{k,\tau}(W)` and `\Delta^1_{k,\tau}(W)`. -/
noncomputable def switchCoeff {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (W : Ω → Fin m → α) (k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m) :
    ℝ :=
  probTvDist (μ.map (fun ω ↦ delZero k τ hk hkm hτ (W ω)))
    (μ.map (fun ω ↦ delOne k τ hk hkm hτ (W ω)))

/-- The averaged switch coefficient `\bar{\Psi}_\tau(W)` over all `k \in \{1, \dots, m\}`. -/
noncomputable def avgSwitchCoeff {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (W : Ω → Fin m → α) (τ : ℕ) (hτ : τ < m) : ℝ :=
  (1 / (m : ℝ)) * ∑ k : Fin m, switchCoeff μ W (k.1 + 1) τ (Nat.succ_pos k.1) k.2 hτ

/-- Unfolding lemma for `switchCoeff`. -/
theorem switchCoeff_def {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (W : Ω → Fin m → α) (k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m) :
    switchCoeff μ W k τ hk hkm hτ =
      probTvDist (μ.map (fun ω ↦ delZero k τ hk hkm hτ (W ω)))
        (μ.map (fun ω ↦ delOne k τ hk hkm hτ (W ω))) :=
  rfl

/-- Unfolding lemma for `avgSwitchCoeff`. -/
theorem avgSwitchCoeff_def {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (W : Ω → Fin m → α) (τ : ℕ) (hτ : τ < m) :
    avgSwitchCoeff μ W τ hτ =
      (1 / (m : ℝ)) * ∑ k : Fin m, switchCoeff μ W (k.1 + 1) τ (Nat.succ_pos k.1) k.2 hτ :=
  rfl

/-- Every switch coefficient is nonnegative. -/
theorem switchCoeff_nonneg {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (W : Ω → Fin m → α) (k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m) :
    0 ≤ switchCoeff μ W k τ hk hkm hτ :=
  probTvDist_nonneg _ _

/-- For a probability measure, every switch coefficient is at most `1`. -/
theorem switchCoeff_le_one {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → Fin m → α)
    (k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m) :
    switchCoeff μ W k τ hk hkm hτ ≤ 1 :=
  probTvDist_le_one _ _

/-- The averaged switch coefficient is nonnegative. -/
theorem avgSwitchCoeff_nonneg {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (W : Ω → Fin m → α) (τ : ℕ) (hτ : τ < m) :
    0 ≤ avgSwitchCoeff μ W τ hτ := by
  rw [avgSwitchCoeff_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ switchCoeff_nonneg _ _ _ _ _ _ _)

/-- For a probability measure, the averaged switch coefficient is at most `1`. -/
theorem avgSwitchCoeff_le_one {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → Fin m → α)
    (τ : ℕ) (hτ : τ < m) :
    avgSwitchCoeff μ W τ hτ ≤ 1 := by
  rw [avgSwitchCoeff_def]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsum :
      ∑ k : Fin m, switchCoeff μ W (k.1 + 1) τ (Nat.succ_pos k.1) k.2 hτ ≤ (m : ℝ) := by
    calc ∑ k : Fin m, switchCoeff μ W (k.1 + 1) τ (Nat.succ_pos k.1) k.2 hτ
      _ ≤ ∑ _k : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ switchCoeff_le_one μ W _ _ _ _ _
      _ = (m : ℝ) := by simp
  calc (1 / (m : ℝ)) * ∑ k : Fin m, switchCoeff μ W (k.1 + 1) τ (Nat.succ_pos k.1) k.2 hτ
    _ ≤ (1 / (m : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := one_div_mul_cancel hm_pos.ne'

/-- When `k = m`, the `k`-th switch coefficient vanishes identically. -/
theorem switchCoeff_eq_zero_of_eq {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (W : Ω → Fin m → α) (k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m)
    (h : k = m) :
    switchCoeff μ W k τ hk hkm hτ = 0 := by
  rw [switchCoeff_def]
  have heq : (fun ω ↦ delOne k τ hk hkm hτ (W ω)) = (fun ω ↦ delZero k τ hk hkm hτ (W ω)) :=
    funext fun ω ↦ delOne_eq_delZero_of_eq k τ hk hkm hτ h (W ω)
  rw [heq, probTvDist_self]

/-- The last switch coefficient `k = m` is always zero. -/
@[simp]
theorem switchCoeff_last_eq_zero {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (W : Ω → Fin m → α) (τ : ℕ) (hm : 1 ≤ m) (hτ : τ < m) :
    switchCoeff μ W m τ hm le_rfl hτ = 0 :=
  switchCoeff_eq_zero_of_eq μ W m τ hm le_rfl hτ rfl

private lemma exists_perm_comp_eq_of_injective {r m : ℕ} (f g : Fin r → Fin m)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin r, σ (f i) = g i := by
  classical
  let ef : Fin r ≃ Set.range f := Equiv.ofInjective f hf
  let eg : Fin r ≃ Set.range g := Equiv.ofInjective g hg
  have hcard_f : Fintype.card ↥(Set.range f)ᶜ = m - r := by
    rw [Fintype.card_compl_set, Fintype.card_fin, ← Fintype.card_congr ef, Fintype.card_fin]
  have hcard_g : Fintype.card ↥(Set.range g)ᶜ = m - r := by
    rw [Fintype.card_compl_set, Fintype.card_fin, ← Fintype.card_congr eg, Fintype.card_fin]
  let e_compl : ↥(Set.range f)ᶜ ≃ ↥(Set.range g)ᶜ :=
    Fintype.equivOfCardEq (hcard_f.trans hcard_g.symm)
  let σ : Equiv.Perm (Fin m) :=
    (Equiv.Set.sumCompl (Set.range f)).symm.trans
      (((ef.symm.trans eg).sumCongr e_compl).trans (Equiv.Set.sumCompl (Set.range g)))
  refine ⟨σ, fun i ↦ ?_⟩
  have hmem : f i ∈ Set.range f := ⟨i, rfl⟩
  have h_in : (Equiv.Set.sumCompl (Set.range f)).symm (f i) = Sum.inl ⟨f i, hmem⟩ := by
    apply (Equiv.Set.sumCompl (Set.range f)).injective
    simp
  simp only [σ, Equiv.trans_apply, h_in, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.Set.sumCompl_apply_inl]
  change (eg (ef.symm ⟨f i, hmem⟩)).1 = g i
  have hef : ef.symm ⟨f i, hmem⟩ = i := ef.symm_apply_apply i
  rw [hef]
  rfl

/-- If the distribution of `W` is invariant under permutations of `Fin m`, then every switch
coefficient of `W` is zero. -/
theorem switchCoeff_eq_zero_of_perm_invariant {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) (W : Ω → Fin m → α) (hW : Measurable W)
    (hperm : ∀ σ : Equiv.Perm (Fin m), μ.map (fun ω i ↦ W ω (σ i)) = μ.map W)
    (k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m) :
    switchCoeff μ W k τ hk hkm hτ = 0 := by
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_injective
    (delZeroIdx m k τ hk hkm hτ) (delOneIdx m k τ hk hkm hτ)
    (delZeroIdx_injective m k τ hk hkm hτ) (delOneIdx_injective m k τ hk hkm hτ)
  have h_one_eq :
      (fun ω ↦ delOne k τ hk hkm hτ (W ω)) =
        (delZero k τ hk hkm hτ) ∘ (fun ω i ↦ W ω (σ i)) := by
    funext ω i
    simp [delOne_apply, delZero_apply, hσ i]
  have h_zero_eq :
      (fun ω ↦ delZero k τ hk hkm hτ (W ω)) = (delZero k τ hk hkm hτ) ∘ W :=
    rfl
  have hW_perm : Measurable (fun ω i ↦ W ω (σ i)) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply (σ i)).comp hW
  rw [switchCoeff_def, h_zero_eq, h_one_eq,
    ← Measure.map_map (measurable_delZero k τ hk hkm hτ) hW,
    ← Measure.map_map (measurable_delZero k τ hk hkm hτ) hW_perm,
    hperm σ, probTvDist_self]

/-- If the distribution of `W` is invariant under permutations of `Fin m`, then the averaged switch
coefficient of `W` is zero. -/
theorem avgSwitchCoeff_eq_zero_of_perm_invariant {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) (W : Ω → Fin m → α) (hW : Measurable W)
    (hperm : ∀ σ : Equiv.Perm (Fin m), μ.map (fun ω i ↦ W ω (σ i)) = μ.map W)
    (τ : ℕ) (hτ : τ < m) :
    avgSwitchCoeff μ W τ hτ = 0 := by
  rw [avgSwitchCoeff_def]
  simp [switchCoeff_eq_zero_of_perm_invariant μ W hW hperm _ τ _ _ hτ]

end SwitchCoeff

/-! ### 4. Stationarity, `\beta`-mixing, and mixing bounds -/

section BetaMixing

/-- A finite-length random sequence `W : \Omega \to \mathrm{Fin}\, m \to \alpha` is a stationary
time series if it is measurable and all contiguous subblocks of equal length have the same joint
distribution. -/
def IsStationaryTimeSeries {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (W : Ω → Fin m → α) : Prop :=
  Measurable W ∧ ∀ (len a b : ℕ) (ha : a + len ≤ m) (hb : b + len ≤ m),
    μ.map (fun ω (i : Fin len) ↦ W ω ⟨a + i.1, by omega⟩) =
      μ.map (fun ω (i : Fin len) ↦ W ω ⟨b + i.1, by omega⟩)

/-- Unfolding characterization of `IsStationaryTimeSeries`. -/
theorem isStationaryTimeSeries_def {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (W : Ω → Fin m → α) :
    IsStationaryTimeSeries μ W ↔
      Measurable W ∧ ∀ (len a b : ℕ) (ha : a + len ≤ m) (hb : b + len ≤ m),
        μ.map (fun ω (i : Fin len) ↦ W ω ⟨a + i.1, by omega⟩) =
          μ.map (fun ω (i : Fin len) ↦ W ω ⟨b + i.1, by omega⟩) :=
  Iff.rfl

/-- Any discrete-time process `X : \mathbb{N} \to \Omega \to \alpha` whose path law is invariant
under the one-sided shift induces a stationary finite time series on every prefix `Fin m`. -/
theorem isStationaryTimeSeries_of_shift_invariant {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) (X : ℕ → Ω → α) (hX : ∀ t, Measurable (X t))
    (hshift : MeasurePreserving (TauCeti.Probability.shift α)
      (TauCeti.Probability.pathLaw μ X) (TauCeti.Probability.pathLaw μ X)) :
    IsStationaryTimeSeries μ (fun ω (i : Fin m) ↦ X i.1 ω) := by
  refine ⟨Measurable.of_eval fun i ↦ hX i.1, fun len a b _ _ ↦ ?_⟩
  have h_block (offset : ℕ) :
      μ.map (fun ω (i : Fin len) ↦ X (offset + i.1) ω) =
        (TauCeti.Probability.pathLaw μ X).map (TauCeti.Probability.prefixProj α len) := by
    have h_it := (hshift.iterate offset).map_eq
    have h_proj := TauCeti.Probability.map_prefixProj_shift_iterate_pathLaw μ
      (fun t ↦ (hX t).aemeasurable) offset len
    rw [h_it, TauCeti.Probability.blockLaw_def] at h_proj
    simpa only [Nat.add_comm] using h_proj.symm
  exact (h_block a).trans (h_block b).symm

/-- The prefix block `(Z_0, \dots, Z_{k-1})` of length `k` from a time series `Z` of length
`n + 1`. -/
def prefixBlock {n : ℕ} {Ω α : Type*} (Z : Ω → Fin (n + 1) → α) (k : ℕ) (hk : k ≤ n + 1)
    (ω : Ω) : Fin k → α :=
  fun i ↦ Z ω ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩

/-- The suffix block `(Z_{k+\tau}, \dots, Z_n)` of length `n + 1 - (k + \tau)` from a time series
`Z` of length `n + 1`. -/
def suffixBlock {n : ℕ} {Ω α : Type*} (Z : Ω → Fin (n + 1) → α) (k τ : ℕ)
    (hkτ : k + τ ≤ n + 1) (ω : Ω) : Fin (n + 1 - (k + τ)) → α :=
  fun i ↦ Z ω ⟨k + τ + i.1, by have := i.2; omega⟩

/-- Evaluation lemma for `prefixBlock`. -/
@[simp]
theorem prefixBlock_apply {n : ℕ} {Ω α : Type*} (Z : Ω → Fin (n + 1) → α) (k : ℕ)
    (hk : k ≤ n + 1) (ω : Ω) (i : Fin k) :
    prefixBlock Z k hk ω i = Z ω ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ :=
  rfl

/-- Evaluation lemma for `suffixBlock`. -/
@[simp]
theorem suffixBlock_apply {n : ℕ} {Ω α : Type*} (Z : Ω → Fin (n + 1) → α) (k τ : ℕ)
    (hkτ : k + τ ≤ n + 1) (ω : Ω) (i : Fin (n + 1 - (k + τ))) :
    suffixBlock Z k τ hkτ ω i = Z ω ⟨k + τ + i.1, by have := i.2; omega⟩ :=
  rfl

/-- Measurability of `prefixBlock Z k hk` when `Z` is measurable. -/
theorem measurable_prefixBlock {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {Z : Ω → Fin (n + 1) → α} (hZ : Measurable Z) (k : ℕ) (hk : k ≤ n + 1) :
    Measurable (prefixBlock Z k hk) :=
  Measurable.of_eval fun i ↦
    (measurable_pi_apply (⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ : Fin (n + 1))).comp hZ

/-- Measurability of `suffixBlock Z k τ hkτ` when `Z` is measurable. -/
theorem measurable_suffixBlock {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {Z : Ω → Fin (n + 1) → α} (hZ : Measurable Z) (k τ : ℕ)
    (hkτ : k + τ ≤ n + 1) :
    Measurable (suffixBlock Z k τ hkτ) :=
  Measurable.of_eval fun i ↦
    (measurable_pi_apply (⟨k + τ + i.1, by have := i.2; omega⟩ : Fin (n + 1))).comp hZ

/-- The `\beta`-mixing coefficient `\beta(\tau)` at lag `\tau` of a time series `Z` of length
`n + 1`, defined as the maximum over `1 \le k \le n - \tau` of the probability-scale total
variation distance between the joint law of `(Z_0, \dots, Z_{k-1})` and `(Z_{k+\tau}, \dots, Z_n)`
and the product of their marginals. -/
noncomputable def betaMixingCoeff {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (Z : Ω → Fin (n + 1) → α) (τ : ℕ) : ℝ :=
  (Finset.Icc 1 (n - τ)).fold max 0 fun k ↦
    if hk : 1 ≤ k ∧ k ≤ n - τ then
      probTvDist
        (μ.map (fun ω ↦ (prefixBlock Z k (by omega) ω, suffixBlock Z k τ (by omega) ω)))
        ((μ.map (prefixBlock Z k (by omega))).prod (μ.map (suffixBlock Z k τ (by omega))))
    else 0

/-- Unfolding lemma for `betaMixingCoeff`. -/
theorem betaMixingCoeff_def {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (Z : Ω → Fin (n + 1) → α) (τ : ℕ) :
    betaMixingCoeff μ Z τ =
      (Finset.Icc 1 (n - τ)).fold max 0 fun k ↦
        if hk : 1 ≤ k ∧ k ≤ n - τ then
          probTvDist
            (μ.map (fun ω ↦ (prefixBlock Z k (by omega) ω, suffixBlock Z k τ (by omega) ω)))
            ((μ.map (prefixBlock Z k (by omega))).prod (μ.map (suffixBlock Z k τ (by omega))))
        else 0 :=
  rfl

/-- The `\beta`-mixing coefficient is always nonnegative. -/
theorem betaMixingCoeff_nonneg {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (Z : Ω → Fin (n + 1) → α) (τ : ℕ) :
    0 ≤ betaMixingCoeff μ Z τ := by
  rw [betaMixingCoeff_def, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- For a probability measure, the `\beta`-mixing coefficient is at most `1`. -/
theorem betaMixingCoeff_le_one {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → Fin (n + 1) → α) (τ : ℕ) :
    betaMixingCoeff μ Z τ ≤ 1 := by
  rw [betaMixingCoeff_def, Finset.fold_max_le]
  refine ⟨by norm_num, fun k hk ↦ ?_⟩
  rw [Finset.mem_Icc] at hk
  rw [dite_eq_left hk]
  exact probTvDist_le_one _ _

/-- Each split point `1 \le k \le n - \tau` has block-independence discrepancy bounded by
`betaMixingCoeff \mu Z \tau`. -/
theorem le_betaMixingCoeff {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (Z : Ω → Fin (n + 1) → α) (τ k : ℕ) (hk : 1 ≤ k) (hkτ : k ≤ n - τ) :
    probTvDist
      (μ.map (fun ω ↦ (prefixBlock Z k (by omega) ω, suffixBlock Z k τ (by omega) ω)))
      ((μ.map (prefixBlock Z k (by omega))).prod (μ.map (suffixBlock Z k τ (by omega)))) ≤
      betaMixingCoeff μ Z τ := by
  rw [betaMixingCoeff_def, Finset.le_fold_max]
  refine Or.inr ⟨k, Finset.mem_Icc.mpr ⟨hk, hkτ⟩, ?_⟩
  rw [dite_eq_left ⟨hk, hkτ⟩]

/-- Characterization of `betaMixingCoeff` in terms of an independent identically distributed copy
`Z'` of `Z`. -/
theorem betaMixingCoeff_eq_of_indepCopy {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z Z' : Ω → Fin (n + 1) → α) (hZ : Measurable Z) (hZ' : Measurable Z')
    (hindep : ProbabilityTheory.IndepFun Z Z' μ) (hident : μ.map Z' = μ.map Z) (τ : ℕ) :
    betaMixingCoeff μ Z τ =
      (Finset.Icc 1 (n - τ)).fold max 0 fun k ↦
        if hk : 1 ≤ k ∧ k ≤ n - τ then
          probTvDist
            (μ.map (fun ω ↦ (prefixBlock Z k (by omega) ω, suffixBlock Z k τ (by omega) ω)))
            (μ.map (fun ω ↦ (prefixBlock Z k (by omega) ω, suffixBlock Z' k τ (by omega) ω)))
        else 0 := by
  rw [betaMixingCoeff_def]
  refine Finset.fold_congr fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [dite_eq_left hk, dite_eq_left hk]
  congr 1
  let proj₁ : (Fin (n + 1) → α) → (Fin k → α) := fun w i ↦ w ⟨i.1, by omega⟩
  let proj₂ : (Fin (n + 1) → α) → (Fin (n + 1 - (k + τ)) → α) :=
    fun w i ↦ w ⟨k + τ + i.1, by have := i.2; omega⟩
  have hproj₁ : Measurable proj₁ :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (⟨i.1, by omega⟩ : Fin (n + 1))
  have hproj₂ : Measurable proj₂ :=
    Measurable.of_eval fun i ↦
      measurable_pi_apply (⟨k + τ + i.1, by have := i.2; omega⟩ : Fin (n + 1))
  have hind_blocks :
      ProbabilityTheory.IndepFun (prefixBlock Z k (by omega)) (suffixBlock Z' k τ (by omega)) μ :=
    hindep.comp hproj₁ hproj₂
  have hmap_prod := hind_blocks.map_prod_eq_prod_map_map
    (measurable_prefixBlock hZ k (by omega)).aemeasurable
    (measurable_suffixBlock hZ' k τ (by omega)).aemeasurable
  have hsuf_eq : μ.map (suffixBlock Z' k τ (by omega)) = μ.map (suffixBlock Z k τ (by omega)) := by
    have h1 : suffixBlock Z' k τ (by omega) = proj₂ ∘ Z' := rfl
    have h2 : suffixBlock Z k τ (by omega) = proj₂ ∘ Z := rfl
    rw [h1, h2, ← Measure.map_map hproj₂ hZ', hident, Measure.map_map hproj₂ hZ]
  rw [hmap_prod, hsuf_eq]

/-- Any pair of measurable functions of the prefix block `0 .. k - 1` and suffix block
`k + \tau .. n` has joint-to-product distance bounded by `betaMixingCoeff \mu Z \tau`. -/
theorem probTvDist_comp_blocks_le_betaMixingCoeff {n : ℕ} {Ω α β₁ β₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → Fin (n + 1) → α) (hZ : Measurable Z)
    (τ k : ℕ) (hk : 1 ≤ k) (hkτ : k ≤ n - τ)
    (f₁ : (Fin k → α) → β₁) (hf₁ : Measurable f₁)
    (f₂ : (Fin (n + 1 - (k + τ)) → α) → β₂) (hf₂ : Measurable f₂) :
    probTvDist
      (μ.map (fun ω ↦ (f₁ (prefixBlock Z k (by omega) ω), f₂ (suffixBlock Z k τ (by omega) ω))))
      ((μ.map (f₁ ∘ prefixBlock Z k (by omega))).prod
        (μ.map (f₂ ∘ suffixBlock Z k τ (by omega)))) ≤
      betaMixingCoeff μ Z τ := by
  let pB := prefixBlock Z k (by omega)
  let sB := suffixBlock Z k τ (by omega)
  have hp_meas : Measurable pB := measurable_prefixBlock hZ k (by omega)
  have hs_meas : Measurable sB := measurable_suffixBlock hZ k τ (by omega)
  have h1 :
      μ.map (fun ω ↦ (f₁ (pB ω), f₂ (sB ω))) =
        (μ.map (fun ω ↦ (pB ω, sB ω))).map (Prod.map f₁ f₂) := by
    rw [Measure.map_map (hf₁.prodMap hf₂) (hp_meas.prodMk hs_meas)]
    rfl
  have h2 :
      ((μ.map pB).prod (μ.map sB)).map (Prod.map f₁ f₂) =
        (μ.map (f₁ ∘ pB)).prod (μ.map (f₂ ∘ sB)) := by
    rw [← Measure.map_prod_map (μ.map pB) (μ.map sB) hf₁ hf₂,
      ← Measure.map_map hf₁ hp_meas, ← Measure.map_map hf₂ hs_meas]
  rw [h1, ← h2]
  exact (probTvDist_map_le (hf₁.prodMap hf₂) _ _).trans (le_betaMixingCoeff μ Z τ k hk hkτ)

/-- Any subblocks indexed within `{0, \dots, k - 1}` and `{k + \tau, \dots, n}` have
joint-to-product distance bounded by `betaMixingCoeff \mu Z \tau`. -/
theorem probTvDist_subblock_le_betaMixingCoeff {n r₁ r₂ : ℕ} {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin (n + 1) → α) (hZ : Measurable Z) (τ k : ℕ) (hk : 1 ≤ k) (hkτ : k ≤ n - τ)
    (idx₁ : Fin r₁ → Fin (n + 1)) (h₁ : ∀ i, (idx₁ i).1 < k)
    (idx₂ : Fin r₂ → Fin (n + 1)) (h₂ : ∀ j, k + τ ≤ (idx₂ j).1) :
    probTvDist
      (μ.map (fun ω ↦ (fun i ↦ Z ω (idx₁ i), fun j ↦ Z ω (idx₂ j))))
      ((μ.map (fun ω i ↦ Z ω (idx₁ i))).prod (μ.map (fun ω j ↦ Z ω (idx₂ j)))) ≤
      betaMixingCoeff μ Z τ := by
  let f₁ : (Fin k → α) → (Fin r₁ → α) := fun u i ↦ u ⟨(idx₁ i).1, h₁ i⟩
  let f₂ : (Fin (n + 1 - (k + τ)) → α) → (Fin r₂ → α) :=
    fun v j ↦ v ⟨(idx₂ j).1 - (k + τ), Nat.sub_lt_sub_right (h₂ j) (idx₂ j).2⟩
  have hf₁ : Measurable f₁ := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hf₂ : Measurable f₂ := Measurable.of_eval fun j ↦ measurable_pi_apply _
  have heq₁ : (fun ω i ↦ Z ω (idx₁ i)) = f₁ ∘ prefixBlock Z k (by omega) := by
    funext ω i; rfl
  have heq₂ : (fun ω j ↦ Z ω (idx₂ j)) = f₂ ∘ suffixBlock Z k τ (by omega) := by
    funext ω j
    simp only [Function.comp_apply, f₂, suffixBlock]
    congr 1
    exact Fin.ext (Nat.add_sub_of_le (h₂ j)).symm
  have hpair :
      (fun ω ↦ (fun i ↦ Z ω (idx₁ i), fun j ↦ Z ω (idx₂ j))) =
        (fun ω ↦ (f₁ (prefixBlock Z k (by omega) ω), f₂ (suffixBlock Z k τ (by omega) ω))) := by
    funext ω
    exact Prod.ext (congrFun heq₁ ω) (congrFun heq₂ ω)
  rw [hpair, heq₁, heq₂]
  exact probTvDist_comp_blocks_le_betaMixingCoeff μ Z hZ τ k hk hkτ f₁ hf₁ f₂ hf₂

/-- For a stationary time series `Z` of length `n + 1` and `1 \le k \le n - \tau`, the `k`-th
switch coefficient is at most `2 \beta(\tau)`. -/
theorem switchCoeff_le_two_mul_betaMixing {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → Fin (n + 1) → α)
    (hstat : IsStationaryTimeSeries μ Z) (k τ : ℕ) (hk : 1 ≤ k) (hkτ : k ≤ n - τ)
    (hτ : τ ≤ n) :
    switchCoeff μ Z k τ hk (by omega) (by omega) ≤ 2 * betaMixingCoeff μ Z τ := by
  have hZ : Measurable Z := hstat.1
  let p := n + 1 - τ - k
  have hp1 : 1 ≤ p := by omega
  have hpτ : p ≤ n - τ := by omega
  let pP := prefixBlock Z p (by omega)
  let sP := suffixBlock Z p τ (by omega)
  let pK := prefixBlock Z k (by omega)
  let sK := suffixBlock Z k τ (by omega)
  let glue : (Fin p → α) × (Fin k → α) → (Fin (n + 1 - τ) → α) :=
    fun uv i ↦ if hi : i.1 < p then uv.1 ⟨i.1, hi⟩ else uv.2 ⟨i.1 - p, by have := i.2; omega⟩
  have hglue : Measurable glue := by
    refine Measurable.of_eval fun i ↦ ?_
    dsimp only [glue]
    split_ifs with hi
    · exact (measurable_pi_apply (⟨i.1, hi⟩ : Fin p)).comp measurable_fst
    · exact (measurable_pi_apply (⟨i.1 - p, by have := i.2; omega⟩ : Fin k)).comp measurable_snd
  let e₁ : (Fin (n + 1 - (k + τ)) → α) ≃ᵐ (Fin p → α) :=
    MeasurableEquiv.arrowCongr' (finCongr (by omega)) (MeasurableEquiv.refl α)
  let e₂ : (Fin (n + 1 - (p + τ)) → α) ≃ᵐ (Fin k → α) :=
    MeasurableEquiv.arrowCongr' (finCongr (by omega)) (MeasurableEquiv.refl α)
  have hk_branch : k ≤ (n + 1) - 1 - τ := by omega
  have h0_eq :
      (fun ω ↦ delZero k τ hk (by omega) (by omega) (Z ω)) =
        (glue ∘ Prod.map id e₂) ∘ (fun ω ↦ (pP ω, sP ω)) := by
    funext ω i
    simp only [Function.comp_apply, delZero_apply, delZeroIdx, dite_eq_left hk_branch,
      Prod.map_apply, id_eq, glue, pP, sP]
    split_ifs with hi
    · rfl
    · change Z ω ⟨i.1 + τ, _⟩ = Z ω ⟨p + τ + (i.1 - p), _⟩
      congr 1; ext; dsimp; omega
  have h1_eq :
      (fun ω ↦ delOne k τ hk (by omega) (by omega) (Z ω)) =
        (glue ∘ Prod.map e₁ id ∘ Prod.swap) ∘ (fun ω ↦ (pK ω, sK ω)) := by
    funext ω i
    simp only [Function.comp_apply, delOne_apply, delOneIdx, dite_eq_left hk_branch,
      Prod.swap_prod_mk, Prod.map_apply, id_eq, glue, pK, sK]
    split_ifs with hi
    · rfl
    · rfl
  let Q_mid : Measure (Fin (n + 1 - τ) → α) :=
    ((μ.map pP).prod (μ.map pK)).map glue
  have h_stat_1 : (μ.map sK).map e₁ = μ.map pP := by
    rw [Measure.map_map e₁.measurable (measurable_suffixBlock hZ k τ (by omega))]
    have hcomp : e₁ ∘ sK = fun ω (i : Fin p) ↦ Z ω ⟨(k + τ) + i.1, by omega⟩ := by
      funext ω i; rfl
    have hpre : pP = fun ω (i : Fin p) ↦ Z ω ⟨0 + i.1, by omega⟩ := by
      funext ω i; simp [pP]
    rw [hcomp, hpre]
    exact hstat.2 p (k + τ) 0 (by omega) (by omega)
  have h_stat_2 : (μ.map sP).map e₂ = μ.map pK := by
    rw [Measure.map_map e₂.measurable (measurable_suffixBlock hZ p τ (by omega))]
    have hcomp : e₂ ∘ sP = fun ω (i : Fin k) ↦ Z ω ⟨(p + τ) + i.1, by omega⟩ := by
      funext ω i; rfl
    have hpre : pK = fun ω (i : Fin k) ↦ Z ω ⟨0 + i.1, by omega⟩ := by
      funext ω i; simp [pK]
    rw [hcomp, hpre]
    exact hstat.2 k (p + τ) 0 (by omega) (by omega)
  have hQ₀ : Q_mid = ((μ.map pP).prod (μ.map sP)).map (glue ∘ Prod.map id e₂) := by
    rw [← Measure.map_map hglue (measurable_id.prodMap e₂.measurable),
      ← Measure.map_prod_map (μ.map pP) (μ.map sP) measurable_id e₂.measurable,
      Measure.map_id, h_stat_2]
  have hQ₁ : Q_mid = ((μ.map pK).prod (μ.map sK)).map (glue ∘ Prod.map e₁ id ∘ Prod.swap) := by
    rw [← Measure.map_map hglue ((e₁.measurable.prodMap measurable_id).comp measurable_swap),
      ← Measure.map_map (e₁.measurable.prodMap measurable_id) measurable_swap,
      Measure.prod_swap,
      ← Measure.map_prod_map (μ.map sK) (μ.map pK) e₁.measurable measurable_id,
      Measure.map_id, h_stat_1]
  have h_pair_p : Measurable (fun ω ↦ (pP ω, sP ω)) :=
    (measurable_prefixBlock hZ p (by omega)).prodMk (measurable_suffixBlock hZ p τ (by omega))
  have h_pair_k : Measurable (fun ω ↦ (pK ω, sK ω)) :=
    (measurable_prefixBlock hZ k (by omega)).prodMk (measurable_suffixBlock hZ k τ (by omega))
  have hd0 :
      probTvDist (μ.map (fun ω ↦ delZero k τ hk (by omega) (by omega) (Z ω))) Q_mid ≤
        betaMixingCoeff μ Z τ := by
    rw [h0_eq, hQ₀, ← Measure.map_map (hglue.comp (measurable_id.prodMap e₂.measurable)) h_pair_p]
    exact (probTvDist_map_le (hglue.comp (measurable_id.prodMap e₂.measurable)) _ _).trans
      (le_betaMixingCoeff μ Z τ p hp1 hpτ)
  have hd1 :
      probTvDist Q_mid (μ.map (fun ω ↦ delOne k τ hk (by omega) (by omega) (Z ω))) ≤
        betaMixingCoeff μ Z τ := by
    rw [probTvDist_comm, h1_eq, hQ₁,
      ← Measure.map_map (hglue.comp ((e₁.measurable.prodMap measurable_id).comp measurable_swap))
        h_pair_k]
    exact (probTvDist_map_le
      (hglue.comp ((e₁.measurable.prodMap measurable_id).comp measurable_swap)) _ _).trans
      (le_betaMixingCoeff μ Z τ k hk hkτ)
  rw [switchCoeff_def]
  calc probTvDist (μ.map (fun ω ↦ delZero k τ hk (by omega) (by omega) (Z ω)))
        (μ.map (fun ω ↦ delOne k τ hk (by omega) (by omega) (Z ω)))
    _ ≤ probTvDist (μ.map (fun ω ↦ delZero k τ hk (by omega) (by omega) (Z ω))) Q_mid +
          probTvDist Q_mid (μ.map (fun ω ↦ delOne k τ hk (by omega) (by omega) (Z ω))) :=
        probTvDist_triangle _ Q_mid _
    _ ≤ betaMixingCoeff μ Z τ + betaMixingCoeff μ Z τ := add_le_add hd0 hd1
    _ = 2 * betaMixingCoeff μ Z τ := by ring

/-- For a stationary time series `Z` of length `n + 1` and `n - \tau < k \le n + 1`, the `k`-th
switch coefficient vanishes. -/
theorem switchCoeff_eq_zero_of_gt_sub {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) (Z : Ω → Fin (n + 1) → α)
    (hstat : IsStationaryTimeSeries μ Z) (k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ n + 1)
    (hτ : τ ≤ n) (hkgt : n - τ < k) :
    switchCoeff μ Z k τ hk hkm (by omega) = 0 := by
  have hk_not : ¬ k ≤ (n + 1) - 1 - τ := by omega
  have h0_eq :
      (fun ω ↦ delZero k τ hk hkm (by omega) (Z ω)) =
        (fun ω (i : Fin (n + 1 - τ)) ↦ Z ω ⟨τ + i.1, by have := i.2; omega⟩) := by
    funext ω i
    simp only [delZero_apply, delZeroIdx, dite_eq_right hk_not]
    congr 1; ext; dsimp; omega
  have h1_eq :
      (fun ω ↦ delOne k τ hk hkm (by omega) (Z ω)) =
        (fun ω (i : Fin (n + 1 - τ)) ↦ Z ω ⟨(k + τ - (n + 1)) + i.1, by have := i.2; omega⟩) := by
    funext ω i
    simp only [delOne_apply, delOneIdx, dite_eq_right hk_not]
  rw [switchCoeff_def, h0_eq, h1_eq,
    hstat.2 (n + 1 - τ) τ (k + τ - (n + 1)) (by omega) (by omega), probTvDist_self]

end BetaMixing

/-! ### 5. Lag-`L` scores and score switch-coefficient bounds -/

section LagScores

/-- The length-`L` lagged history `(z_{i+L-1}, z_{i+L-2}, \dots, z_i)` preceding position
`i + L` in a sequence `z` of length `m + L`. -/
def lagHistory (L : ℕ) {m : ℕ} {α : Type*} (z : Fin (m + L) → α) (i : Fin m) : Fin L → α :=
  fun j ↦ z ⟨i.1 + L - 1 - j.1, by omega⟩

/-- The sequence of `m` lag-`L` conformity scores `S_i = s(z_{i+L}; z_{i+L-1}, \dots, z_i)`
computed from a sequence `z` of length `m + L`. -/
def lagScores {L m : ℕ} {α : Type*} (s : α × (Fin L → α) → ℝ) (z : Fin (m + L) → α) :
    Fin m → ℝ :=
  fun i ↦ s (z ⟨i.1 + L, by omega⟩, lagHistory L z i)

/-- Lift a memoryless score function `s_0 : \alpha \to \mathbb{R}` to a lag-`0` score function on
`\alpha \times (\mathrm{Fin}\, 0 \to \alpha)`. -/
def memorylessScore {α : Type*} (s₀ : α → ℝ) : α × (Fin 0 → α) → ℝ :=
  fun p ↦ s₀ p.1

/-- Evaluation lemma for `lagHistory`. -/
theorem lagHistory_apply (L : ℕ) {m : ℕ} {α : Type*} (z : Fin (m + L) → α) (i : Fin m)
    (j : Fin L) :
    lagHistory L z i j = z ⟨i.1 + L - 1 - j.1, by omega⟩ :=
  rfl

/-- Evaluation lemma for `lagScores`. -/
@[simp]
theorem lagScores_apply {L m : ℕ} {α : Type*} (s : α × (Fin L → α) → ℝ) (z : Fin (m + L) → α)
    (i : Fin m) :
    lagScores s z i = s (z ⟨i.1 + L, by omega⟩, lagHistory L z i) :=
  rfl

/-- Evaluation lemma for `memorylessScore`. -/
@[simp]
theorem memorylessScore_apply {α : Type*} (s₀ : α → ℝ) (p : α × (Fin 0 → α)) :
    memorylessScore s₀ p = s₀ p.1 :=
  rfl

/-- Applying `lagScores` with `memorylessScore s₀` agrees with applying `s₀` coordinatewise. -/
theorem lagScores_memorylessScore {m : ℕ} {α : Type*} (s₀ : α → ℝ) (z : Fin (m + 0) → α) :
    lagScores (memorylessScore s₀) z = fun i ↦ s₀ (z i) := by
  funext i
  simp only [lagScores_apply, memorylessScore_apply]
  congr 1

/-- The lag-`L` score map `lagScores s` is measurable whenever `s` is measurable. -/
@[fun_prop]
theorem measurable_lagScores {L m : ℕ} {α : Type*} [MeasurableSpace α]
    {s : α × (Fin L → α) → ℝ} (hs : Measurable s) :
    Measurable (lagScores (m := m) s) := by
  refine Measurable.of_eval fun i ↦ hs.comp ?_
  exact (measurable_pi_apply _).prodMk (Measurable.of_eval fun j ↦ measurable_pi_apply _)

/-- For a score function `s` with memory `L \le n`, the switch coefficient `\Psi_{k,\tau}(S)` of
the score sequence `S \in \mathbb{R}^{n-L+1}` is bounded by `\Psi_{k+L,\tau-L}(Z)` for all
`1 \le k \le n - L + 1` and `L \le \tau \le n - L`. -/
theorem switchCoeff_lagScores_le {n L : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → Fin (n + 1) → α) (hZ : Measurable Z)
    (s : α × (Fin L → α) → ℝ) (hs : Measurable s) (hL : L ≤ n) (k τ : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n - L + 1) (hτ1 : L ≤ τ) (hτ2 : τ ≤ n - L) :
    switchCoeff μ (fun ω ↦ lagScores s (Z ω ∘ Fin.cast (by omega))) k τ
        hk1 hk2 (by omega) ≤
      switchCoeff μ Z (k + L) (τ - L) (by omega) (by omega) (by omega) := by
  let S : Ω → Fin (n - L + 1) → ℝ := fun ω ↦ lagScores s (Z ω ∘ Fin.cast (by omega))
  have hdel0_Z :
      Measurable (fun ω ↦ delZero (k + L) (τ - L) (by omega) (by omega) (by omega) (Z ω)) :=
    (measurable_delZero _ _ _ _ _).comp hZ
  have hdel1_Z :
      Measurable (fun ω ↦ delOne (k + L) (τ - L) (by omega) (by omega) (by omega) (Z ω)) :=
    (measurable_delOne _ _ _ _ _).comp hZ
  have h_nL : (n - L) + L = n := Nat.sub_add_cancel hL
  have h_τL : (τ - L) + L = τ := Nat.sub_add_cancel hτ1
  have h_τnL : τ + L ≤ n := by omega
  by_cases hk_case : k ≤ n - L - τ
  · let p₁ := n - L + 1 - τ - k
    have hp₁_add : p₁ + k + τ = n - L + 1 := by dsimp only [p₁]; omega
    have h_Z_thresh : (n + 1) - (τ - L) - (k + L) = p₁ + L := by omega
    let f : (Fin ((n + 1) - (τ - L)) → α) → (Fin ((n - L + 1) - τ) → ℝ) := fun w i ↦
      if hi : i.1 < p₁ then
        lagScores s (fun q : Fin (p₁ + L) ↦ w ⟨q.1, by have := q.2; omega⟩) ⟨i.1, hi⟩
      else
        lagScores s (fun q : Fin (k + L) ↦ w ⟨(p₁ + L) + q.1, by have := q.2; omega⟩)
          ⟨i.1 - p₁, by have := i.2; omega⟩
    have hf : Measurable f := by
      have hin1 :
          Measurable (fun (w : Fin ((n + 1) - (τ - L)) → α) (q : Fin (p₁ + L)) ↦
            w ⟨q.1, by have := q.2; omega⟩) :=
        Measurable.of_eval fun q ↦
          measurable_pi_apply (⟨q.1, by have := q.2; omega⟩ : Fin ((n + 1) - (τ - L)))
      have hin2 :
          Measurable (fun (w : Fin ((n + 1) - (τ - L)) → α) (q : Fin (k + L)) ↦
            w ⟨(p₁ + L) + q.1, by have := q.2; omega⟩) :=
        Measurable.of_eval fun q ↦
          measurable_pi_apply
            (⟨(p₁ + L) + q.1, by have := q.2; omega⟩ : Fin ((n + 1) - (τ - L)))
      refine Measurable.of_eval fun i ↦ ?_
      dsimp only [f]
      split_ifs with hi
      · exact ((measurable_pi_apply ⟨i.1, hi⟩).comp (measurable_lagScores hs)).comp hin1
      · exact ((measurable_pi_apply ⟨i.1 - p₁, by have := i.2; omega⟩).comp
          (measurable_lagScores hs)).comp hin2
    have hk_S : k ≤ (n - L + 1) - 1 - τ := by omega
    have hk_Z : k + L ≤ (n + 1) - 1 - (τ - L) := by omega
    have h0 :
        (fun ω ↦ delZero k τ hk1 hk2 (by omega) (S ω)) =
          f ∘ (fun ω ↦ delZero (k + L) (τ - L) (by omega) (by omega) (by omega) (Z ω)) := by
      funext ω i
      have hi_S : delZero k τ hk1 hk2 (by omega) (S ω) i =
          S ω (if i.1 < n - L + 1 - τ - k then ⟨i.1, by have := i.2; omega⟩
            else ⟨i.1 + τ, by have := i.2; omega⟩) := by
        simp only [delZero_apply, delZeroIdx, dite_eq_left hk_S]
        split_ifs <;> rfl
      rw [Function.comp_apply, hi_S]
      dsimp only [f, S]
      split_ifs with hi
      · simp only [lagScores_apply, Function.comp_apply, Fin.cast_mk,
          delZero_apply, delZeroIdx, dite_eq_left hk_Z]
        have hq0 : i.1 + L < (n + 1) - (τ - L) - (k + L) := by
          rw [h_Z_thresh]; exact Nat.add_lt_add_right hi L
        rw [dite_eq_left hq0]
        congr 1
        refine Prod.ext rfl (funext fun j ↦ ?_)
        dsimp only
        rw [lagHistory_apply, lagHistory_apply]
        simp only [Function.comp_apply, Fin.cast_mk]
        have hqj : i.1 + L - 1 - j.1 < (n + 1) - (τ - L) - (k + L) :=
          Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hq0
        rw [dite_eq_left hqj]
      · simp only [lagScores_apply, Function.comp_apply, Fin.cast_mk,
          delZero_apply, delZeroIdx, dite_eq_left hk_Z]
        have hq0 : ¬ ((p₁ + L) + ((i.1 - p₁) + L) < (n + 1) - (τ - L) - (k + L)) := by omega
        rw [dite_eq_right hq0]
        congr 1
        refine Prod.ext ?_ (funext fun j ↦ ?_)
        · exact congrArg (Z ω) (Fin.ext (by
            dsimp only
            have hp_sub : p₁ + (i.1 - p₁) = i.1 := Nat.add_sub_of_le (Nat.le_of_not_lt hi)
            linarith [hp_sub, h_τL]))
        · dsimp only
          rw [lagHistory_apply, lagHistory_apply]
          simp only [Function.comp_apply, Fin.cast_mk]
          have hqj : ¬ ((p₁ + L) + ((i.1 - p₁) + L - 1 - j.1) < (n + 1) - (τ - L) - (k + L)) := by
            omega
          rw [dite_eq_right hqj]
          exact congrArg (Z ω) (Fin.ext (by
            dsimp only
            have hp_sub : p₁ + (i.1 - p₁) = i.1 := Nat.add_sub_of_le (Nat.le_of_not_lt hi)
            have hj : j.1 < L := j.2
            omega))
    have h1 :
        (fun ω ↦ delOne k τ hk1 hk2 (by omega) (S ω)) =
          f ∘ (fun ω ↦ delOne (k + L) (τ - L) (by omega) (by omega) (by omega) (Z ω)) := by
      funext ω i
      have hi_S : delOne k τ hk1 hk2 (by omega) (S ω) i =
          S ω (if h : i.1 < n - L + 1 - τ - k then
              ⟨k + τ + i.1, by have := hp₁_add; have := i.2; omega⟩
            else ⟨i.1 - (n - L + 1 - τ - k), by have := i.2; omega⟩) := by
        simp only [delOne_apply, delOneIdx, dite_eq_left hk_S]
      rw [Function.comp_apply, hi_S]
      dsimp only [f, S]
      split_ifs with hi
      · simp only [lagScores_apply, Function.comp_apply, Fin.cast_mk,
          delOne_apply, delOneIdx, dite_eq_left hk_Z]
        have hq0 : i.1 + L < (n + 1) - (τ - L) - (k + L) := by
          rw [h_Z_thresh]; exact Nat.add_lt_add_right hi L
        rw [dite_eq_left hq0]
        congr 1
        refine Prod.ext ?_ (funext fun j ↦ ?_)
        · exact congrArg (Z ω) (Fin.ext (by dsimp only; linarith [h_τL]))
        · dsimp only
          rw [lagHistory_apply, lagHistory_apply]
          simp only [Function.comp_apply, Fin.cast_mk]
          have hqj : i.1 + L - 1 - j.1 < (n + 1) - (τ - L) - (k + L) :=
            Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hq0
          rw [dite_eq_left hqj]
          exact congrArg (Z ω) (Fin.ext (by
            dsimp only
            have hj : j.1 < L := j.2
            have := h_τL
            omega))
      · simp only [lagScores_apply, Function.comp_apply, Fin.cast_mk,
          delOne_apply, delOneIdx, dite_eq_left hk_Z]
        have hq0 : ¬ ((p₁ + L) + ((i.1 - p₁) + L) < (n + 1) - (τ - L) - (k + L)) := by omega
        rw [dite_eq_right hq0]
        congr 1
        refine Prod.ext ?_ (funext fun j ↦ ?_)
        · exact congrArg (Z ω) (Fin.ext (by
            dsimp only
            rw [h_Z_thresh, Nat.add_sub_cancel_left]))
        · dsimp only
          rw [lagHistory_apply, lagHistory_apply]
          simp only [Function.comp_apply, Fin.cast_mk]
          have hqj : ¬ ((p₁ + L) + ((i.1 - p₁) + L - 1 - j.1) < (n + 1) - (τ - L) - (k + L)) := by
            omega
          rw [dite_eq_right hqj]
          exact congrArg (Z ω) (Fin.ext (by
            dsimp only
            rw [h_Z_thresh, Nat.add_sub_cancel_left]))
    rw [switchCoeff_def, switchCoeff_def, h0, h1,
      ← Measure.map_map hf hdel0_Z, ← Measure.map_map hf hdel1_Z]
    exact probTvDist_map_le hf _ _
  · have h_len_add : ((n - L + 1) - τ) + L = n + 1 - τ := by omega
    let f : (Fin ((n + 1) - (τ - L)) → α) → (Fin ((n - L + 1) - τ) → ℝ) := fun w i ↦
      lagScores s (fun q : Fin (((n - L + 1) - τ) + L) ↦
        w ⟨L + q.1, by have hq := q.2; omega⟩)
        ⟨i.1, by have := i.2; omega⟩
    have hf : Measurable f := by
      have hin :
          Measurable (fun (w : Fin ((n + 1) - (τ - L)) → α) (q : Fin (((n - L + 1) - τ) + L)) ↦
            w ⟨L + q.1, by have hq := q.2; omega⟩) :=
        Measurable.of_eval fun q ↦
          measurable_pi_apply
            (⟨L + q.1, by have hq := q.2; omega⟩ : Fin ((n + 1) - (τ - L)))
      refine Measurable.of_eval fun i ↦ ?_
      exact ((measurable_pi_apply ⟨i.1, by have := i.2; omega⟩).comp
        (measurable_lagScores hs)).comp hin
    have hk_S : ¬ k ≤ (n - L + 1) - 1 - τ := by omega
    have h_del0_Z : ∀ (r : ℕ) (hr : r < n + 1 - τ),
        delZeroIdx (n + 1) (k + L) (τ - L) (by omega) (by omega) (by omega)
          ⟨L + r, by omega⟩ = ⟨r + τ, by omega⟩ := by
      intro r hr
      unfold delZeroIdx
      split_ifs with h1 h2
      · exfalso
        dsimp only at h2
        omega
      · ext; dsimp; omega
      · ext; dsimp; omega
    have h_del1_Z : ∀ (r : ℕ) (hr : r < n + 1 - τ),
        delOneIdx (n + 1) (k + L) (τ - L) (by omega) (by omega) (by omega)
          ⟨L + r, by omega⟩ = ⟨k + τ - (n - L + 1) + r, by omega⟩ := by
      intro r hr
      unfold delOneIdx
      split_ifs with h1 h2
      · exfalso
        dsimp only at h2
        omega
      · ext; dsimp; omega
      · ext; dsimp; omega
    have h0 :
        (fun ω ↦ delZero k τ hk1 hk2 (by omega) (S ω)) =
          f ∘ (fun ω ↦ delZero (k + L) (τ - L) (by omega) (by omega) (by omega) (Z ω)) := by
      funext ω i
      have hi : i.1 < (n - L + 1) - τ := i.2
      have hiL : i.1 + L < n + 1 - τ := by omega
      have hi_S : delZero k τ hk1 hk2 (by omega) (S ω) i = S ω ⟨i.1 + τ, by omega⟩ := by
        simp only [delZero_apply, delZeroIdx, dite_eq_right hk_S]
      rw [Function.comp_apply, hi_S]
      simp only [f, S, lagScores_apply, Function.comp_apply, Fin.cast_mk, delZero_apply]
      rw [h_del0_Z (i.1 + L) hiL]
      congr 1
      refine Prod.ext ?_ (funext fun j ↦ ?_)
      · exact congrArg (Z ω) (Fin.ext (Nat.add_right_comm i.1 τ L))
      · dsimp only
        rw [lagHistory_apply, lagHistory_apply]
        simp only [Function.comp_apply, Fin.cast_mk]
        have hjL : i.1 + L - 1 - j.1 < n + 1 - τ :=
          Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hiL
        rw [h_del0_Z (i.1 + L - 1 - j.1) hjL]
        exact congrArg (Z ω) (Fin.ext (by
          dsimp only
          have hj : j.1 < L := j.2
          omega))
    have h1 :
        (fun ω ↦ delOne k τ hk1 hk2 (by omega) (S ω)) =
          f ∘ (fun ω ↦ delOne (k + L) (τ - L) (by omega) (by omega) (by omega) (Z ω)) := by
      funext ω i
      have hi : i.1 < (n - L + 1) - τ := i.2
      have hiL : i.1 + L < n + 1 - τ := by omega
      have hi_S : delOne k τ hk1 hk2 (by omega) (S ω) i =
          S ω ⟨k + τ - (n - L + 1) + i.1, by omega⟩ := by
        simp only [delOne_apply, delOneIdx, dite_eq_right hk_S]
      rw [Function.comp_apply, hi_S]
      simp only [f, S, lagScores_apply, Function.comp_apply, Fin.cast_mk, delOne_apply]
      rw [h_del1_Z (i.1 + L) hiL]
      congr 1
      refine Prod.ext ?_ (funext fun j ↦ ?_)
      · exact congrArg (Z ω) (Fin.ext (Nat.add_assoc _ i.1 L))
      · dsimp only
        rw [lagHistory_apply, lagHistory_apply]
        simp only [Function.comp_apply, Fin.cast_mk]
        have hjL : i.1 + L - 1 - j.1 < n + 1 - τ :=
          Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hiL
        rw [h_del1_Z (i.1 + L - 1 - j.1) hjL]
        exact congrArg (Z ω) (Fin.ext (by
          dsimp only
          have hj : j.1 < L := j.2
          omega))
    rw [switchCoeff_def, switchCoeff_def, h0, h1,
      ← Measure.map_map hf hdel0_Z, ← Measure.map_map hf hdel1_Z]
    exact probTvDist_map_le hf _ _

/-- Memoryless (`L = 0`) specialization: applying a measurable score `s₀ : \alpha \to \mathbb{R}`
coordinatewise does not increase any switch coefficient. -/
theorem switchCoeff_memoryless_le {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → Fin (n + 1) → α) (hZ : Measurable Z)
    (s₀ : α → ℝ) (hs₀ : Measurable s₀) (k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ n + 1)
    (hτ : τ < n + 1) :
    switchCoeff μ (fun ω i ↦ s₀ (Z ω i)) k τ hk hkm hτ ≤ switchCoeff μ Z k τ hk hkm hτ := by
  let mapS : (Fin (n + 1 - τ) → α) → (Fin (n + 1 - τ) → ℝ) := fun w i ↦ s₀ (w i)
  have hmapS : Measurable mapS := Measurable.of_eval fun i ↦ hs₀.comp (measurable_pi_apply i)
  have hdel0 : Measurable (fun ω ↦ delZero k τ hk hkm hτ (Z ω)) :=
    (measurable_delZero k τ hk hkm hτ).comp hZ
  have hdel1 : Measurable (fun ω ↦ delOne k τ hk hkm hτ (Z ω)) :=
    (measurable_delOne k τ hk hkm hτ).comp hZ
  have h0 :
      (fun ω ↦ delZero k τ hk hkm hτ (fun i ↦ s₀ (Z ω i))) =
        mapS ∘ (fun ω ↦ delZero k τ hk hkm hτ (Z ω)) :=
    rfl
  have h1 :
      (fun ω ↦ delOne k τ hk hkm hτ (fun i ↦ s₀ (Z ω i))) =
        mapS ∘ (fun ω ↦ delOne k τ hk hkm hτ (Z ω)) :=
    rfl
  rw [switchCoeff_def, switchCoeff_def, h0, h1,
    ← Measure.map_map hmapS hdel0, ← Measure.map_map hmapS hdel1]
  exact probTvDist_map_le hmapS _ _

/-- Intermediate sum bound for the averaged switch coefficient of lag-`L` scores. -/
theorem avgSwitchCoeff_lagScores_le_sum {n L : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → Fin (n + 1) → α)
    (hZ : Measurable Z) (s : α × (Fin L → α) → ℝ) (hs : Measurable s) (hL : L ≤ n) (τ : ℕ)
    (hτ1 : L ≤ τ) (hτ2 : τ ≤ n - L) :
    avgSwitchCoeff (m := n - L + 1) μ
        (fun ω ↦ lagScores s (Z ω ∘ Fin.cast (by omega))) τ (by omega) ≤
      (1 / ((n - L + 1 : ℕ) : ℝ)) *
        ∑ k : Fin (n - L + 1),
          switchCoeff μ Z (k.1 + 1 + L) (τ - L) (by omega) (by omega) (by omega) := by
  rw [avgSwitchCoeff_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact switchCoeff_lagScores_le μ Z hZ s hs hL (k.1 + 1) τ (Nat.succ_pos k.1) k.2 hτ1 hτ2

private lemma switchCoeff_congr_k {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (W : Ω → Fin m → α) {k₁ k₂ τ : ℕ} (hk : k₁ = k₂)
    (hk1 : 1 ≤ k₁) (hkm1 : k₁ ≤ m) (hk2 : 1 ≤ k₂) (hkm2 : k₂ ≤ m) (hτ : τ < m) :
    switchCoeff μ W k₁ τ hk1 hkm1 hτ = switchCoeff μ W k₂ τ hk2 hkm2 hτ := by
  subst hk
  rfl

/-- For a score function `s` with memory `L \le n` and lag `L \le \tau \le n - L`, the averaged
switch coefficient of the lag-`L` scores is at most `\frac{n+1}{n-L+1} \bar{\Psi}_{\tau-L}(Z)`. -/
theorem avgSwitchCoeff_lagScores_le {n L : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → Fin (n + 1) → α)
    (hZ : Measurable Z) (s : α × (Fin L → α) → ℝ) (hs : Measurable s) (hL : L ≤ n) (τ : ℕ)
    (hτ1 : L ≤ τ) (hτ2 : τ ≤ n - L) :
    avgSwitchCoeff (m := n - L + 1) μ
        (fun ω ↦ lagScores s (Z ω ∘ Fin.cast (by omega))) τ (by omega) ≤
      ((n + 1 : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) * avgSwitchCoeff μ Z (τ - L) (by omega) := by
  have hsum_le :
      ∑ k : Fin (n - L + 1),
        switchCoeff μ Z (k.1 + 1 + L) (τ - L) (by omega) (by omega) (by omega) ≤
      ∑ j : Fin (n + 1),
        switchCoeff μ Z (j.1 + 1) (τ - L) (Nat.succ_pos j.1) j.2 (by omega) := by
    let emb : Fin (n - L + 1) ↪ Fin (n + 1) :=
      ⟨fun k ↦ ⟨k.1 + L, by omega⟩, fun a b h ↦ by
        ext
        exact Nat.add_right_cancel (Fin.mk.inj h)⟩
    let g : Fin (n + 1) → ℝ :=
      fun j ↦ switchCoeff μ Z (j.1 + 1) (τ - L) (Nat.succ_pos j.1) j.2 (by omega)
    have hmap :
        ∑ k : Fin (n - L + 1),
          switchCoeff μ Z (k.1 + 1 + L) (τ - L) (by omega) (by omega) (by omega) =
        ∑ j ∈ Finset.univ.map emb, g j := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact switchCoeff_congr_k μ Z (Nat.add_right_comm k.1 1 L) _ _ _ _ _
    rw [hmap]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ switchCoeff_nonneg _ _ _ _ _ _ _
  calc avgSwitchCoeff (m := n - L + 1) μ
          (fun ω ↦ lagScores s (Z ω ∘ Fin.cast (by omega))) τ (by omega)
    _ ≤ (1 / ((n - L + 1 : ℕ) : ℝ)) *
          ∑ k : Fin (n - L + 1),
            switchCoeff μ Z (k.1 + 1 + L) (τ - L) (by omega) (by omega) (by omega) :=
        avgSwitchCoeff_lagScores_le_sum μ Z hZ s hs hL τ hτ1 hτ2
    _ ≤ (1 / ((n - L + 1 : ℕ) : ℝ)) *
          ∑ j : Fin (n + 1),
            switchCoeff μ Z (j.1 + 1) (τ - L) (Nat.succ_pos j.1) j.2 (by omega) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((n + 1 : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) * avgSwitchCoeff μ Z (τ - L) (by omega) := by
        rw [avgSwitchCoeff_def]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hn1]

end LagScores

end Papers.arxiv_2510_02471
