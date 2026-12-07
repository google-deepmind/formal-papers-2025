module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Anglada Lloveras, M. Aguareles, E.
   Barrabés, "Analysis of travelling wave equations in sorption processes", arXiv:2507.16404
   (v3), https://arxiv.org/abs/2507.16404. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sorption Column Model, Sips Isotherm, and Non-Dimensionalization

Formalization of Section 2 (`\label{sec:model}`) and the sensitivity observables of Sections 4–5
of J. Anglada Lloveras, M. Aguareles, and E. Barrabés,
*Analysis of travelling-wave equations in sorption processes* (`arXiv:2507.16404v3`):

1. **Adsorption-desorption kinetics and Sips isotherm (`\eqref{eq:Cads}`, `\eqref{eq:Sips}`,
   `\eqref{eq:q}`)**: law-of-mass-action rate in dimensional form, conversion to adsorbed fraction
   `q = (1 - φ) * C_ad / ρ_b`, and equivalence between steady-state kinetics at `c = c_in` and
   the Sips isotherm `q_e = q_max * (k_L * c_in ^ m) ^ (1 / n) / (1 + (k_L * c_in ^ m) ^ (1 / n))`.
2. **Non-dimensional scaling (`\eqref{eq:Sist_dim}`, `\eqref{eq:Sist_ND}`)**: characteristic time
   `τ`, length `ℒ`, Damköhler number `Da`, inverse Péclet number `PeInv`, and sorption-desorption
   ratio `α`, with positivity / `(0, 1)` bounds, non-dimensional Sips relation `\eqref{eq:G_inf}`,
   and exact chain-rule equivalence between the dimensional and non-dimensional PDE and Danckwerts
   boundary-value systems.
3. **Experimental toluene benchmark and sensitivity observables (`\eqref{values}`,
   `\eqref{values2}`, `\eqref{eq:ePe}`, `\eqref{eq:ePeBT}`, `\eqref{eq:v_err}`)**: parameter
   bounds for the laboratory toluene dataset and formal definitions of the `L²` profile error,
   breakthrough-time relative error, and percentage front-velocity error.

## Main declarations

* `Papers.«arxiv-2507.16404».sorptionRateCads`, `Papers.«arxiv-2507.16404».sorptionRateQ`,
  `Papers.«arxiv-2507.16404».sipsIsotherm`,
  `Papers.«arxiv-2507.16404».sorptionRateQ_eq_zero_iff_sips`
* `Papers.«arxiv-2507.16404».charTime`, `Papers.«arxiv-2507.16404».charLength`,
  `Papers.«arxiv-2507.16404».damkohler`, `Papers.«arxiv-2507.16404».invPeclet`,
  `Papers.«arxiv-2507.16404».adsorptionRatio`, `Papers.«arxiv-2507.16404».nonDimSipsRelation`
* `Papers.«arxiv-2507.16404».IsDimensionalPDESol`, `Papers.«arxiv-2507.16404».IsNonDimPDESol`,
  `Papers.«arxiv-2507.16404».isDimensionalPDESol_iff_isNonDimPDESol`,
  `Papers.«arxiv-2507.16404».IsDimensionalDanckwertsBC`,
  `Papers.«arxiv-2507.16404».IsNonDimDanckwertsBC`,
  `Papers.«arxiv-2507.16404».isDimensionalDanckwertsBC_iff_isNonDimDanckwertsBC`
* `Papers.«arxiv-2507.16404».profileL2Error`,
  `Papers.«arxiv-2507.16404».breakthroughRelError`,
  `Papers.«arxiv-2507.16404».velocityPctError`

## Source correspondence

- `main.tex` (`arXiv:2507.16404v3`), `\label{sec:model}`,
  `\label{eq:Cads}`, `\label{eq:Sips}`, `\label{eq:q}`, `\label{eq:Sist_dim}`,
  `\label{eq:BC_dim}`, `\label{eq:Sist_ND}`, `\label{eq:Dank}`, `\label{eq:G_inf}`,
  `\label{values}`, `\label{values2}`, `\label{eq:ePe}`, `\label{eq:ePeBT}`, `\label{eq:v_err}`.

## Formalization notes

- In `\eqref{eq:q0}` (`main.tex` line 235), the desorption term is written as `k_de * C ^ m * q ^ n`
  with an extra factor `C ^ m`; at steady state `C = c_in > 0`, `C ^ m` would cancel rather than
  yielding `\eqref{eq:Sips}`. The PDE system (`\eqref{eq:q}`, line 246) uses the intended
  desorption term `k_de * q ^ n` without `c ^ m`.

-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2507_16404

/-! ### 1. Sorption Kinetics and the Sips Isotherm -/

section Kinetics

/-- Dimensional mass-action sorption rate `\eqref{eq:Cads}` for the adsorbed concentration
`C_ad` in terms of fluid concentration `C`, saturation values `C_sat, C_ad_sat`, rate constants
`κ_ad, κ_de`, and reaction orders `m, n`. -/
def sorptionRateCads (κ_ad κ_de C_sat C_ad_sat : ℝ) (m n : ℕ) (C C_ad : ℝ) : ℝ :=
  κ_ad * C ^ m * (C_ad_sat - C_ad) ^ n - κ_de * (C_sat - C) ^ m * C_ad ^ n

/-- Dimensional adsorbed-fraction sorption rate `\eqref{eq:q}` in terms of fluid concentration
`c`, maximum adsorbed fraction `q_max`, effective rate constants `k_ad, k_de`, and reaction
orders `m, n`. -/
def sorptionRateQ (k_ad k_de q_max : ℝ) (m n : ℕ) (c q : ℝ) : ℝ :=
  k_ad * c ^ m * (q_max - q) ^ n - k_de * q ^ n

/-- Conversion of the dimensional rate `\eqref{eq:Cads}` under `q = (1 - φ) * C_ad / ρ_b` and
`q_max = (1 - φ) * C_ad_sat / ρ_b` (`1 - φ ≠ 0`, `ρ_b ≠ 0`, `1 ≤ n`). -/
theorem one_sub_div_mul_sorptionRateCads {κ_ad κ_de C_sat C_ad_sat φ ρ_b : ℝ}
    (hφ : 1 - φ ≠ 0) (hρ : ρ_b ≠ 0) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (C C_ad : ℝ) :
    let q := (1 - φ) * C_ad / ρ_b
    let q_max := (1 - φ) * C_ad_sat / ρ_b
    let k_ad := κ_ad * (ρ_b / (1 - φ)) ^ (n - 1)
    let k_de_full := κ_de * (ρ_b / (1 - φ)) ^ (n - 1)
    (1 - φ) / ρ_b * sorptionRateCads κ_ad κ_de C_sat C_ad_sat m n C C_ad =
      k_ad * C ^ m * (q_max - q) ^ n - k_de_full * (C_sat - C) ^ m * q ^ n := by
  dsimp only [sorptionRateCads]
  have hpow : (ρ_b / (1 - φ)) ^ (n - 1) * ((1 - φ) / ρ_b) ^ n = (1 - φ) / ρ_b := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Nat.succ_sub_one, pow_succ]
    have : (ρ_b / (1 - φ)) ^ k * ((1 - φ) / ρ_b) ^ k = 1 := by
      rw [← mul_pow]; field_simp [hφ, hρ]; simp
    calc (ρ_b / (1 - φ)) ^ k * (((1 - φ) / ρ_b) ^ k * ((1 - φ) / ρ_b))
        = ((ρ_b / (1 - φ)) ^ k * ((1 - φ) / ρ_b) ^ k) * ((1 - φ) / ρ_b) := by ring
      _ = (1 - φ) / ρ_b := by rw [this, one_mul]
  have h1 : (1 - φ) * C_ad_sat / ρ_b - (1 - φ) * C_ad / ρ_b =
      ((1 - φ) / ρ_b) * (C_ad_sat - C_ad) := by ring
  have h2 : (1 - φ) * C_ad / ρ_b = ((1 - φ) / ρ_b) * C_ad := by ring
  rw [h1, h2, mul_pow, mul_pow]
  calc (1 - φ) / ρ_b * (κ_ad * C ^ m * (C_ad_sat - C_ad) ^ n -
          κ_de * (C_sat - C) ^ m * C_ad ^ n)
      = κ_ad * C ^ m * (C_ad_sat - C_ad) ^ n * ((1 - φ) / ρ_b) -
          κ_de * (C_sat - C) ^ m * C_ad ^ n * ((1 - φ) / ρ_b) := by ring
    _ = κ_ad * C ^ m * (C_ad_sat - C_ad) ^ n *
          ((ρ_b / (1 - φ)) ^ (n - 1) * ((1 - φ) / ρ_b) ^ n) -
        κ_de * (C_sat - C) ^ m * C_ad ^ n *
          ((ρ_b / (1 - φ)) ^ (n - 1) * ((1 - φ) / ρ_b) ^ n) := by rw [hpow]
    _ = κ_ad * (ρ_b / (1 - φ)) ^ (n - 1) * C ^ m *
          (((1 - φ) / ρ_b) ^ n * (C_ad_sat - C_ad) ^ n) -
        κ_de * (ρ_b / (1 - φ)) ^ (n - 1) * (C_sat - C) ^ m *
          (((1 - φ) / ρ_b) ^ n * C_ad ^ n) := by ring

/-- Sips adsorption isotherm `\eqref{eq:Sips}` giving the equilibrium adsorbed fraction `q_e`
as a function of inlet concentration `c_in`, affinity constant `k_L`, maximum capacity `q_max`,
and reaction orders `m, n`. -/
noncomputable def sipsIsotherm (q_max k_L : ℝ) (m n : ℕ) (c_in : ℝ) : ℝ :=
  q_max * (k_L * c_in ^ m) ^ ((1 : ℝ) / (n : ℝ)) /
    (1 + (k_L * c_in ^ m) ^ ((1 : ℝ) / (n : ℝ)))

/-- For positive parameters and `1 ≤ n`, the Sips isotherm `\eqref{eq:Sips}` lies strictly
between `0` and `q_max`. -/
theorem sipsIsotherm_mem_Ioo {q_max k_L c_in : ℝ} (hq : 0 < q_max) (hk : 0 < k_L)
    (hc : 0 < c_in) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    sipsIsotherm q_max k_L m n c_in ∈ Ioo 0 q_max := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase : 0 < k_L * c_in ^ m := mul_pos hk (pow_pos hc m)
  have hr : 0 < (k_L * c_in ^ m) ^ ((1 : ℝ) / (n : ℝ)) := rpow_pos_of_pos hbase _
  unfold sipsIsotherm
  refine ⟨div_pos (mul_pos hq hr) (by linarith), ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- Equilibrium characterization `\eqref{eq:Sips}`: for `q_e ∈ (0, q_max)` and positive rate
constants `k_ad, k_de, c_in`, `q_e` is a steady state of `\eqref{eq:q}` at `c = c_in` if and
only if `q_e = sipsIsotherm q_max (k_ad / k_de) m n c_in`. -/
theorem sorptionRateQ_eq_zero_iff_sips {k_ad k_de q_max c_in q_e : ℝ}
    (hk_ad : 0 < k_ad) (hk_de : 0 < k_de) (hc : 0 < c_in)
    (hq0 : 0 < q_e) (hq1 : q_e < q_max) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    sorptionRateQ k_ad k_de q_max m n c_in q_e = 0 ↔
      q_e = sipsIsotherm q_max (k_ad / k_de) m n c_in := by
  have hn_ne : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_pos : 0 < q_max - q_e := sub_pos.mpr hq1
  have hbase_pos : 0 < k_ad / k_de * c_in ^ m :=
    mul_pos (div_pos hk_ad hk_de) (pow_pos hc m)
  set r : ℝ := (k_ad / k_de * c_in ^ m) ^ ((1 : ℝ) / (n : ℝ))
  have hr_pos : 0 < r := rpow_pos_of_pos hbase_pos _
  have hr_pow : r ^ n = k_ad / k_de * c_in ^ m := by
    rw [← rpow_natCast r n, ← rpow_mul hbase_pos.le, one_div_mul_cancel hn_pos.ne', rpow_one]
  have hstep1 : sorptionRateQ k_ad k_de q_max m n c_in q_e = 0 ↔
      (q_e / (q_max - q_e)) ^ n = r ^ n := by
    unfold sorptionRateQ
    rw [hr_pow, div_pow, div_mul_eq_mul_div, sub_eq_zero,
      div_eq_div_iff (pow_ne_zero n hsub_pos.ne') hk_de.ne']
    constructor <;> intro h <;> linarith
  have hstep2 : (q_e / (q_max - q_e)) ^ n = r ^ n ↔ q_e / (q_max - q_e) = r := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    exact (pow_left_inj₀ (div_nonneg hq0.le hsub_pos.le) hr_pos.le hn_ne).mp h
  rw [hstep1, hstep2]
  unfold sipsIsotherm
  change q_e / (q_max - q_e) = r ↔ q_e = q_max * r / (1 + r)
  rw [div_eq_iff hsub_pos.ne', eq_div_iff (by linarith : 1 + r ≠ 0)]
  constructor <;> intro h <;> linarith

/-- Discrepancy check for `\eqref{eq:q0}` (`main.tex` line 235): if the desorption term carried an
extra factor `c_in ^ m` (`k_ad * c_in ^ m * (q_max - q_e) ^ n - k_de * c_in ^ m * q_e ^ n = 0`),
then `c_in ^ m` would cancel for `c_in > 0`, making the steady state independent of `c_in` and
distinct from `\eqref{eq:Sips}` whenever `m ≥ 1` and `c_in ≠ 1` (e.g., on the toluene benchmark
parameters `k_ad = 1.13`, `k_de = 2.614e-4`, `q_max = 0.358`, `c_in = 2.835`, `m = n = 1`). -/
theorem eq_q0_literal_discrepancy :
    let k_ad : ℝ := 1.13
    let k_de : ℝ := 2.614e-4
    let q_max : ℝ := 0.358
    let c_in : ℝ := 2.835
    let q_e := sipsIsotherm q_max (k_ad / k_de) 1 1 c_in
    k_ad * c_in ^ 1 * (q_max - q_e) ^ 1 - k_de * c_in ^ 1 * q_e ^ 1 ≠ 0 := by
  dsimp only [sipsIsotherm]
  norm_num

end Kinetics

/-! ### 2. Dimensionless Groups and Non-Dimensional PDE Equivalence -/

section NonDimensionalization

/-- Characteristic reaction time scale `τ = q_max ^ (1 - n) / (k_ad * c_in ^ m + k_de)`
(line 261). -/
noncomputable def charTime (k_ad k_de q_max c_in : ℝ) (m n : ℕ) : ℝ :=
  q_max ^ ((1 : ℤ) - (n : ℤ)) * (k_ad * c_in ^ m + k_de)⁻¹

/-- Characteristic column length scale `ℒ = φ * τ * u_in * c_in / (ρ_b * q_max)` (line 261). -/
noncomputable def charLength (φ u_in c_in ρ_b q_max k_ad k_de : ℝ) (m n : ℕ) : ℝ :=
  φ * charTime k_ad k_de q_max c_in m n * u_in * c_in / (ρ_b * q_max)

/-- Damköhler number `Da = ℒ / (τ * u_in)` (line 261). -/
noncomputable def damkohler (φ u_in c_in ρ_b q_max k_ad k_de : ℝ) (m n : ℕ) : ℝ :=
  charLength φ u_in c_in ρ_b q_max k_ad k_de m n /
    (charTime k_ad k_de q_max c_in m n * u_in)

/-- Inverse Péclet number `Pe⁻¹ = D / (u_in * ℒ)` (line 261). -/
noncomputable def invPeclet (D φ u_in c_in ρ_b q_max k_ad k_de : ℝ) (m n : ℕ) : ℝ :=
  D / (u_in * charLength φ u_in c_in ρ_b q_max k_ad k_de m n)

/-- Dimensionless adsorption ratio `α = k_ad * c_in ^ m / (k_ad * c_in ^ m + k_de)`
(line 261). -/
noncomputable def adsorptionRatio (k_ad k_de c_in : ℝ) (m : ℕ) : ℝ :=
  k_ad * c_in ^ m / (k_ad * c_in ^ m + k_de)

/-- Non-dimensional isotherm relation `\eqref{eq:G_inf}`:
`α / (1 - α) = (q_e / (1 - q_e)) ^ n`. -/
def nonDimSipsRelation (α q_e : ℝ) (n : ℕ) : Prop :=
  α / (1 - α) = (q_e / (1 - q_e)) ^ n

@[simp]
theorem nonDimSipsRelation_iff (α q_e : ℝ) (n : ℕ) :
    nonDimSipsRelation α q_e n ↔ α / (1 - α) = (q_e / (1 - q_e)) ^ n :=
  Iff.rfl

theorem charTime_pos {k_ad k_de q_max c_in : ℝ} (hk_ad : 0 < k_ad) (hk_de : 0 < k_de)
    (hq : 0 < q_max) (hc : 0 < c_in) (m n : ℕ) :
    0 < charTime k_ad k_de q_max c_in m n := by
  unfold charTime
  exact mul_pos (zpow_pos hq _) (inv_pos.mpr (by positivity))

theorem charLength_pos {φ u_in c_in ρ_b q_max k_ad k_de : ℝ} (hφ : 0 < φ) (hu : 0 < u_in)
    (hc : 0 < c_in) (hρ : 0 < ρ_b) (hq : 0 < q_max) (hk_ad : 0 < k_ad) (hk_de : 0 < k_de)
    (m n : ℕ) :
    0 < charLength φ u_in c_in ρ_b q_max k_ad k_de m n := by
  unfold charLength
  have hτ := charTime_pos hk_ad hk_de hq hc m n
  positivity

/-- Algebraic identity `Da = φ * c_in / (ρ_b * q_max)` and positivity `Da > 0`. -/
theorem damkohler_eq {φ u_in c_in ρ_b q_max k_ad k_de : ℝ} (hu : 0 < u_in)
    (hq : 0 < q_max) (hk_ad : 0 < k_ad) (hk_de : 0 < k_de) (hc : 0 < c_in) (m n : ℕ) :
    damkohler φ u_in c_in ρ_b q_max k_ad k_de m n = φ * c_in / (ρ_b * q_max) := by
  have hτ := charTime_pos hk_ad hk_de hq hc m n
  unfold damkohler charLength
  field_simp [hτ.ne', hu.ne']

theorem damkohler_pos {φ u_in c_in ρ_b q_max k_ad k_de : ℝ} (hφ : 0 < φ) (hu : 0 < u_in)
    (hc : 0 < c_in) (hρ : 0 < ρ_b) (hq : 0 < q_max) (hk_ad : 0 < k_ad) (hk_de : 0 < k_de)
    (m n : ℕ) :
    0 < damkohler φ u_in c_in ρ_b q_max k_ad k_de m n := by
  rw [damkohler_eq hu hq hk_ad hk_de hc m n]
  positivity

theorem invPeclet_pos {D φ u_in c_in ρ_b q_max k_ad k_de : ℝ} (hD : 0 < D) (hφ : 0 < φ)
    (hu : 0 < u_in) (hc : 0 < c_in) (hρ : 0 < ρ_b) (hq : 0 < q_max) (hk_ad : 0 < k_ad)
    (hk_de : 0 < k_de) (m n : ℕ) :
    0 < invPeclet D φ u_in c_in ρ_b q_max k_ad k_de m n := by
  unfold invPeclet
  have hL := charLength_pos hφ hu hc hρ hq hk_ad hk_de m n
  positivity

theorem adsorptionRatio_mem_Ioo {k_ad k_de c_in : ℝ} (hk_ad : 0 < k_ad) (hk_de : 0 < k_de)
    (hc : 0 < c_in) (m : ℕ) :
    adsorptionRatio k_ad k_de c_in m ∈ Ioo 0 1 := by
  unfold adsorptionRatio
  have hnum : 0 < k_ad * c_in ^ m := mul_pos hk_ad (pow_pos hc m)
  refine ⟨div_pos hnum (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

theorem one_sub_adsorptionRatio_eq {k_ad k_de c_in : ℝ} (hk_ad : 0 < k_ad) (hk_de : 0 < k_de)
    (hc : 0 < c_in) (m : ℕ) :
    1 - adsorptionRatio k_ad k_de c_in m = k_de / (k_ad * c_in ^ m + k_de) := by
  unfold adsorptionRatio
  have hden : k_ad * c_in ^ m + k_de ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- The non-dimensional equilibrium adsorbed fraction `q_e_hat = sipsIsotherm q_max (k_ad/k_de)
m n c_in / q_max` satisfies `\eqref{eq:G_inf}` with `α = adsorptionRatio k_ad k_de c_in m`. -/
theorem nonDimSipsRelation_sipsIsotherm {k_ad k_de q_max c_in : ℝ}
    (hk_ad : 0 < k_ad) (hk_de : 0 < k_de) (hq : 0 < q_max) (hc : 0 < c_in)
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    nonDimSipsRelation (adsorptionRatio k_ad k_de c_in m)
      (sipsIsotherm q_max (k_ad / k_de) m n c_in / q_max) n := by
  unfold nonDimSipsRelation
  have hmem := sipsIsotherm_mem_Ioo hq (div_pos hk_ad hk_de) hc m hn
  set q_e := sipsIsotherm q_max (k_ad / k_de) m n c_in
  have hrate : sorptionRateQ k_ad k_de q_max m n c_in q_e = 0 :=
    (sorptionRateQ_eq_zero_iff_sips hk_ad hk_de hc hmem.1 hmem.2 m hn).mpr rfl
  unfold sorptionRateQ at hrate
  have hratio : (q_e / q_max / (1 - q_e / q_max)) ^ n = k_ad / k_de * c_in ^ m := by
    have h1 : q_e / q_max / (1 - q_e / q_max) = q_e / (q_max - q_e) := by
      field_simp [hq.ne']
    rw [h1, div_pow, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero n (sub_ne_zero.mpr hmem.2.ne')) hk_de.ne']
    linarith
  rw [hratio, one_sub_adsorptionRatio_eq hk_ad hk_de hc m]
  unfold adsorptionRatio
  have hden : k_ad * c_in ^ m + k_de ≠ 0 := by positivity
  field_simp [hden, hk_de.ne']

/-- Classical solution predicate for the dimensional column PDE system `\eqref{eq:Sist_dim}`
on `(0, L) × (0, ∞)`. -/
def IsDimensionalPDESol (u_in D ρ_b φ k_ad k_de q_max L : ℝ) (m n : ℕ)
    (c q : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioo 0 L, ∀ t > 0,
    HasDerivAt (fun s ↦ c x s) (deriv (fun s ↦ c x s) t) t ∧
    HasDerivAt (fun y ↦ c y t) (deriv (fun y ↦ c y t) x) x ∧
    HasDerivAt (fun y ↦ deriv (fun z ↦ c z t) y)
      (deriv (fun y ↦ deriv (fun z ↦ c z t) y) x) x ∧
    HasDerivAt (fun s ↦ q x s) (deriv (fun s ↦ q x s) t) t ∧
    deriv (fun s ↦ c x s) t + u_in * deriv (fun y ↦ c y t) x =
      D * deriv (fun y ↦ deriv (fun z ↦ c z t) y) x -
        (ρ_b / φ) * deriv (fun s ↦ q x s) t ∧
    deriv (fun s ↦ q x s) t = sorptionRateQ k_ad k_de q_max m n (c x t) (q x t)

/-- Classical solution predicate for the non-dimensional column PDE system
`\eqref{eq:c_dim}`–`\eqref{eq:q_dim}` on `(0, L_hat) × (0, ∞)`. -/
def IsNonDimPDESol (Da PeInv α L_hat : ℝ) (m n : ℕ) (c_hat q_hat : ℝ → ℝ → ℝ) : Prop :=
  ∀ x_hat ∈ Ioo 0 L_hat, ∀ t_hat > 0,
    HasDerivAt (fun s ↦ c_hat x_hat s) (deriv (fun s ↦ c_hat x_hat s) t_hat) t_hat ∧
    HasDerivAt (fun y ↦ c_hat y t_hat) (deriv (fun y ↦ c_hat y t_hat) x_hat) x_hat ∧
    HasDerivAt (fun y ↦ deriv (fun z ↦ c_hat z t_hat) y)
      (deriv (fun y ↦ deriv (fun z ↦ c_hat z t_hat) y) x_hat) x_hat ∧
    HasDerivAt (fun s ↦ q_hat x_hat s) (deriv (fun s ↦ q_hat x_hat s) t_hat) t_hat ∧
    Da * deriv (fun s ↦ c_hat x_hat s) t_hat + deriv (fun y ↦ c_hat y t_hat) x_hat =
      PeInv * deriv (fun y ↦ deriv (fun z ↦ c_hat z t_hat) y) x_hat -
        deriv (fun s ↦ q_hat x_hat s) t_hat ∧
    deriv (fun s ↦ q_hat x_hat s) t_hat =
      α * (c_hat x_hat t_hat) ^ m * (1 - q_hat x_hat t_hat) ^ n -
        (1 - α) * (q_hat x_hat t_hat) ^ n

/-- Dimensional Danckwerts boundary conditions `\eqref{eq:BC_dim}` at `x = 0` and `x = L`. -/
def IsDimensionalDanckwertsBC (u_in D c_in L : ℝ) (c : ℝ → ℝ → ℝ) : Prop :=
  ∀ t > 0,
    u_in * c 0 t - D * deriv (fun y ↦ c y t) 0 = u_in * c_in ∧
    deriv (fun y ↦ c y t) L = 0

/-- Non-dimensional Danckwerts boundary conditions `\eqref{eq:Dank}` at `x_hat = 0` and
`x_hat = L_hat`. -/
def IsNonDimDanckwertsBC (PeInv L_hat : ℝ) (c_hat : ℝ → ℝ → ℝ) : Prop :=
  ∀ t_hat > 0,
    c_hat 0 t_hat - PeInv * deriv (fun y ↦ c_hat y t_hat) 0 = 1 ∧
    deriv (fun y ↦ c_hat y t_hat) L_hat = 0

/-- Exact non-dimensionalization equivalence (`\eqref{eq:Sist_dim}` $\iff$ `\eqref{eq:Sist_ND}`):
under `c(x, t) = c_in * c_hat(x / ℒ, t / τ)` and `q(x, t) = q_max * q_hat(x / ℒ, t / τ)`,
`(c, q)` solves the dimensional PDE system on `(0, L) × (0, ∞)` if and only if
`(c_hat, q_hat)` solves the non-dimensional PDE system on `(0, L / ℒ) × (0, ∞)`. -/
theorem isDimensionalPDESol_iff_isNonDimPDESol
    {u_in D ρ_b φ k_ad k_de q_max c_in L : ℝ}
    (hu : 0 < u_in) (hρ : 0 < ρ_b) (hφ : 0 < φ)
    (hk_ad : 0 < k_ad) (hk_de : 0 < k_de) (hq : 0 < q_max) (hc : 0 < c_in)
    (m n : ℕ) (c_hat q_hat : ℝ → ℝ → ℝ) :
    let τ := charTime k_ad k_de q_max c_in m n
    let ℒ := charLength φ u_in c_in ρ_b q_max k_ad k_de m n
    let Da := damkohler φ u_in c_in ρ_b q_max k_ad k_de m n
    let PeInv := invPeclet D φ u_in c_in ρ_b q_max k_ad k_de m n
    let α := adsorptionRatio k_ad k_de c_in m
    let c : ℝ → ℝ → ℝ := fun x t ↦ c_in * c_hat (x / ℒ) (t / τ)
    let q : ℝ → ℝ → ℝ := fun x t ↦ q_max * q_hat (x / ℒ) (t / τ)
    IsDimensionalPDESol u_in D ρ_b φ k_ad k_de q_max L m n c q ↔
      IsNonDimPDESol Da PeInv α (L / ℒ) m n c_hat q_hat := by
  intro τ ℒ Da PeInv α c q
  have hτ : 0 < τ := charTime_pos hk_ad hk_de hq hc m n
  have hℒ : 0 < ℒ := charLength_pos hφ hu hc hρ hq hk_ad hk_de m n
  have hden_pos : 0 < k_ad * c_in ^ m + k_de := by positivity
  have hτ_qmax : τ / q_max * q_max ^ n = (k_ad * c_in ^ m + k_de)⁻¹ := by
    dsimp only [τ, charTime]
    rw [div_eq_mul_inv, ← zpow_neg_one (x := q_max), ← zpow_natCast q_max n]
    have hexp : q_max ^ ((1 : ℤ) - (n : ℤ)) * (k_ad * c_in ^ m + k_de)⁻¹ *
        q_max ^ (-1 : ℤ) * q_max ^ (n : ℤ) =
        (q_max ^ ((1 : ℤ) - (n : ℤ)) * q_max ^ (-1 : ℤ) * q_max ^ (n : ℤ)) *
          (k_ad * c_in ^ m + k_de)⁻¹ := by ring
    rw [hexp, ← zpow_add₀ hq.ne', ← zpow_add₀ hq.ne']
    have hz : (1 : ℤ) - (n : ℤ) + (-1) + (n : ℤ) = 0 := by ring
    rw [hz, zpow_zero, one_mul]
  constructor
  · intro hdim x_hat hx_hat t_hat ht_hat
    have hx : x_hat * ℒ ∈ Ioo 0 L :=
      ⟨mul_pos hx_hat.1 hℒ, (lt_div_iff₀ hℒ).mp hx_hat.2⟩
    have ht : t_hat * τ > 0 := mul_pos ht_hat hτ
    obtain ⟨hct, hcx, hcxx, hqt, hpde1, hpde2⟩ := hdim (x_hat * ℒ) hx (t_hat * τ) ht
    have hxr : x_hat * ℒ / ℒ = x_hat := mul_div_cancel_right₀ x_hat hℒ.ne'
    have htr : t_hat * τ / τ = t_hat := mul_div_cancel_right₀ t_hat hτ.ne'
    have hct_nd : HasDerivAt (fun s ↦ c_hat x_hat s)
        (τ / c_in * deriv (fun s ↦ c (x_hat * ℒ) s) (t_hat * τ)) t_hat := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s * τ) τ t_hat := by
        simpa using (hasDerivAt_id t_hat).mul_const τ
      have hc_eq : (fun s ↦ c_hat x_hat s) =
          fun s ↦ c_in⁻¹ * c (x_hat * ℒ) (s * τ) := by
        ext s; dsimp only [c]; rw [hxr, mul_div_cancel_right₀ s hτ.ne', inv_mul_cancel_left₀ hc.ne']
      have hcomp := (hct.comp t_hat hlin).const_mul c_in⁻¹
      simp only [Function.comp_def] at hcomp
      rw [hc_eq]
      convert hcomp using 1
      rw [div_eq_mul_inv]; ring
    have hqt_nd : HasDerivAt (fun s ↦ q_hat x_hat s)
        (τ / q_max * deriv (fun s ↦ q (x_hat * ℒ) s) (t_hat * τ)) t_hat := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s * τ) τ t_hat := by
        simpa using (hasDerivAt_id t_hat).mul_const τ
      have hq_eq : (fun s ↦ q_hat x_hat s) =
          fun s ↦ q_max⁻¹ * q (x_hat * ℒ) (s * τ) := by
        ext s; dsimp only [q]; rw [hxr, mul_div_cancel_right₀ s hτ.ne', inv_mul_cancel_left₀ hq.ne']
      have hcomp := (hqt.comp t_hat hlin).const_mul q_max⁻¹
      simp only [Function.comp_def] at hcomp
      rw [hq_eq]
      convert hcomp using 1
      rw [div_eq_mul_inv]; ring
    have hcx_nd_all : ∀ y ∈ Ioo 0 (L / ℒ), HasDerivAt (fun z ↦ c_hat z t_hat)
        (ℒ / c_in * deriv (fun z ↦ c z (t_hat * τ)) (y * ℒ)) y := by
      intro y hy
      have hyL : y * ℒ ∈ Ioo 0 L := ⟨mul_pos hy.1 hℒ, (lt_div_iff₀ hℒ).mp hy.2⟩
      obtain ⟨_, hcy, _, _, _, _⟩ := hdim (y * ℒ) hyL (t_hat * τ) ht
      have hlin : HasDerivAt (fun z : ℝ ↦ z * ℒ) ℒ y := by
        simpa using (hasDerivAt_id y).mul_const ℒ
      have hc_eq : (fun z ↦ c_hat z t_hat) =
          fun z ↦ c_in⁻¹ * c (z * ℒ) (t_hat * τ) := by
        ext z; dsimp only [c]; rw [mul_div_cancel_right₀ z hℒ.ne', htr, inv_mul_cancel_left₀ hc.ne']
      have hcomp := (hcy.comp y hlin).const_mul c_in⁻¹
      simp only [Function.comp_def] at hcomp
      rw [hc_eq]
      convert hcomp using 1
      rw [div_eq_mul_inv]; ring
    have hcx_nd := hcx_nd_all x_hat hx_hat
    have hcxx_nd : HasDerivAt (fun y ↦ deriv (fun z ↦ c_hat z t_hat) y)
        (ℒ ^ 2 / c_in * deriv (fun y ↦ deriv (fun z ↦ c z (t_hat * τ)) y) (x_hat * ℒ))
        x_hat := by
      have hev : (fun y ↦ deriv (fun z ↦ c_hat z t_hat) y) =ᶠ[𝓝 x_hat]
          fun y ↦ ℒ / c_in * deriv (fun z ↦ c z (t_hat * τ)) (y * ℒ) := by
        filter_upwards [Ioo_mem_nhds hx_hat.1 hx_hat.2] with y hy
        exact (hcx_nd_all y hy).deriv
      have hlin : HasDerivAt (fun y : ℝ ↦ y * ℒ) ℒ x_hat := by
        simpa using (hasDerivAt_id x_hat).mul_const ℒ
      have hcomp := (hcxx.comp x_hat hlin).const_mul (ℒ / c_in)
      simp only [Function.comp_def] at hcomp
      have hd_comp : HasDerivAt
          (fun y ↦ ℒ / c_in * deriv (fun z ↦ c z (t_hat * τ)) (y * ℒ))
          (ℒ ^ 2 / c_in * deriv (fun y ↦ deriv (fun z ↦ c z (t_hat * τ)) y) (x_hat * ℒ))
          x_hat := by
        convert hcomp using 1
        rw [sq, div_eq_mul_inv]; ring
      exact hd_comp.congr_of_eventuallyEq hev
    refine ⟨hct_nd.deriv ▸ hct_nd, hcx_nd.deriv ▸ hcx_nd, hcxx_nd.deriv ▸ hcxx_nd,
      hqt_nd.deriv ▸ hqt_nd, ?_, ?_⟩
    · rw [hct_nd.deriv, hcx_nd.deriv, hcxx_nd.deriv, hqt_nd.deriv]
      have hDa_def : Da = ℒ / (τ * u_in) := rfl
      have hPe_def : PeInv = D / (u_in * ℒ) := rfl
      have hℒ_def : ℒ = φ * τ * u_in * c_in / (ρ_b * q_max) := rfl
      rw [hDa_def, hPe_def]
      set dct := deriv (fun s ↦ c (x_hat * ℒ) s) (t_hat * τ)
      set dcx := deriv (fun y ↦ c y (t_hat * τ)) (x_hat * ℒ)
      set dcxx := deriv (fun y ↦ deriv (fun z ↦ c z (t_hat * τ)) y) (x_hat * ℒ)
      set dqt := deriv (fun s ↦ q (x_hat * ℒ) s) (t_hat * τ)
      calc (ℒ / (τ * u_in)) * (τ / c_in * dct) + ℒ / c_in * dcx
          = (ℒ / (u_in * c_in)) * (dct + u_in * dcx) := by
            field_simp [hτ.ne', hu.ne', hc.ne']
        _ = (ℒ / (u_in * c_in)) * (D * dcxx - (ρ_b / φ) * dqt) := by
            rw [hpde1]
        _ = D / (u_in * ℒ) * (ℒ ^ 2 / c_in * dcxx) - τ / q_max * dqt := by
            rw [hℒ_def]
            field_simp [hτ.ne', hu.ne', hc.ne', hρ.ne', hq.ne', hφ.ne']
    · rw [hqt_nd.deriv, hpde2]
      unfold sorptionRateQ
      rw [show 1 - α = k_de / (k_ad * c_in ^ m + k_de) from
        one_sub_adsorptionRatio_eq hk_ad hk_de hc m]
      dsimp only [c, q, α, adsorptionRatio]
      rw [hxr, htr, mul_pow,
        show q_max - q_max * q_hat x_hat t_hat = q_max * (1 - q_hat x_hat t_hat) by ring,
        mul_pow, mul_pow]
      calc τ / q_max *
            (k_ad * (c_in ^ m * c_hat x_hat t_hat ^ m) *
              (q_max ^ n * (1 - q_hat x_hat t_hat) ^ n) -
              k_de * (q_max ^ n * q_hat x_hat t_hat ^ n))
          = (τ / q_max * q_max ^ n) *
              (k_ad * c_in ^ m * c_hat x_hat t_hat ^ m * (1 - q_hat x_hat t_hat) ^ n -
                k_de * q_hat x_hat t_hat ^ n) := by ring
        _ = (k_ad * c_in ^ m + k_de)⁻¹ *
              (k_ad * c_in ^ m * c_hat x_hat t_hat ^ m * (1 - q_hat x_hat t_hat) ^ n -
                k_de * q_hat x_hat t_hat ^ n) := by rw [hτ_qmax]
        _ = k_ad * c_in ^ m / (k_ad * c_in ^ m + k_de) * c_hat x_hat t_hat ^ m *
              (1 - q_hat x_hat t_hat) ^ n -
            k_de / (k_ad * c_in ^ m + k_de) * q_hat x_hat t_hat ^ n := by
            field_simp [hden_pos.ne']
  · intro hnd x hx t ht
    have hx_hat : x / ℒ ∈ Ioo 0 (L / ℒ) :=
      ⟨div_pos hx.1 hℒ, div_lt_div_of_pos_right hx.2 hℒ⟩
    have ht_hat : t / τ > 0 := div_pos ht hτ
    obtain ⟨hct, hcx, hcxx, hqt, hpde1, hpde2⟩ := hnd (x / ℒ) hx_hat (t / τ) ht_hat
    have hct_dim : HasDerivAt (fun s ↦ c x s)
        (c_in / τ * deriv (fun s ↦ c_hat (x / ℒ) s) (t / τ)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s / τ) τ⁻¹ t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const τ⁻¹
      have hcomp := (hct.comp t hlin).const_mul c_in
      simp only [Function.comp_def] at hcomp
      convert hcomp using 1
      rw [div_eq_mul_inv]; ring
    have hqt_dim : HasDerivAt (fun s ↦ q x s)
        (q_max / τ * deriv (fun s ↦ q_hat (x / ℒ) s) (t / τ)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s / τ) τ⁻¹ t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const τ⁻¹
      have hcomp := (hqt.comp t hlin).const_mul q_max
      simp only [Function.comp_def] at hcomp
      convert hcomp using 1
      rw [div_eq_mul_inv]; ring
    have hcx_dim_all : ∀ y ∈ Ioo 0 L, HasDerivAt (fun z ↦ c z t)
        (c_in / ℒ * deriv (fun z ↦ c_hat z (t / τ)) (y / ℒ)) y := by
      intro y hy
      have hy_hat : y / ℒ ∈ Ioo 0 (L / ℒ) :=
        ⟨div_pos hy.1 hℒ, div_lt_div_of_pos_right hy.2 hℒ⟩
      obtain ⟨_, hcy, _, _, _, _⟩ := hnd (y / ℒ) hy_hat (t / τ) ht_hat
      have hlin : HasDerivAt (fun z : ℝ ↦ z / ℒ) ℒ⁻¹ y := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id y).mul_const ℒ⁻¹
      have hcomp := (hcy.comp y hlin).const_mul c_in
      simp only [Function.comp_def] at hcomp
      convert hcomp using 1
      rw [div_eq_mul_inv]; ring
    have hcx_dim := hcx_dim_all x hx
    have hcxx_dim : HasDerivAt (fun y ↦ deriv (fun z ↦ c z t) y)
        (c_in / ℒ ^ 2 * deriv (fun y ↦ deriv (fun z ↦ c_hat z (t / τ)) y) (x / ℒ)) x := by
      have hev : (fun y ↦ deriv (fun z ↦ c z t) y) =ᶠ[𝓝 x]
          fun y ↦ c_in / ℒ * deriv (fun z ↦ c_hat z (t / τ)) (y / ℒ) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact (hcx_dim_all y hy).deriv
      have hlin : HasDerivAt (fun y : ℝ ↦ y / ℒ) ℒ⁻¹ x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const ℒ⁻¹
      have hd_comp := (hcxx.comp x hlin).const_mul (c_in / ℒ)
      simp only [Function.comp_def] at hd_comp
      have hd_comp' : HasDerivAt
          (fun y ↦ c_in / ℒ * deriv (fun z ↦ c_hat z (t / τ)) (y / ℒ))
          (c_in / ℒ ^ 2 * deriv (fun y ↦ deriv (fun z ↦ c_hat z (t / τ)) y) (x / ℒ)) x := by
        convert hd_comp using 1
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      exact hd_comp'.congr_of_eventuallyEq hev
    refine ⟨hct_dim.deriv ▸ hct_dim, hcx_dim.deriv ▸ hcx_dim, hcxx_dim.deriv ▸ hcxx_dim,
      hqt_dim.deriv ▸ hqt_dim, ?_, ?_⟩
    · rw [hct_dim.deriv, hcx_dim.deriv, hcxx_dim.deriv, hqt_dim.deriv]
      have hDa_def : Da = ℒ / (τ * u_in) := rfl
      have hPe_def : PeInv = D / (u_in * ℒ) := rfl
      have hℒ_def : ℒ = φ * τ * u_in * c_in / (ρ_b * q_max) := rfl
      rw [hDa_def, hPe_def] at hpde1
      have hscaled := congr_arg (fun z ↦ (u_in * c_in / ℒ) * z) hpde1
      set dct := deriv (fun s ↦ c_hat (x / ℒ) s) (t / τ)
      set dcx := deriv (fun z ↦ c_hat z (t / τ)) (x / ℒ)
      set dcxx := deriv (fun y ↦ deriv (fun z ↦ c_hat z (t / τ)) y) (x / ℒ)
      set dqt := deriv (fun s ↦ q_hat (x / ℒ) s) (t / τ)
      calc c_in / τ * dct + u_in * (c_in / ℒ * dcx)
          = (u_in * c_in / ℒ) * (ℒ / (τ * u_in) * dct + dcx) := by
            field_simp [hτ.ne', hu.ne', hc.ne', hℒ.ne']
        _ = (u_in * c_in / ℒ) * (D / (u_in * ℒ) * dcxx - dqt) := hscaled
        _ = D * (c_in / ℒ ^ 2 * dcxx) - ρ_b / φ * (q_max / τ * dqt) := by
            rw [hℒ_def]
            field_simp [hτ.ne', hu.ne', hc.ne', hρ.ne', hq.ne', hφ.ne']
    · rw [hqt_dim.deriv, hpde2]
      unfold sorptionRateQ
      rw [show 1 - α = k_de / (k_ad * c_in ^ m + k_de) from
        one_sub_adsorptionRatio_eq hk_ad hk_de hc m]
      dsimp only [c, q, α, adsorptionRatio]
      rw [mul_pow,
        show q_max - q_max * q_hat (x / ℒ) (t / τ) =
          q_max * (1 - q_hat (x / ℒ) (t / τ)) by ring,
        mul_pow, mul_pow]
      have hq_tau : q_max / τ = q_max ^ n * (k_ad * c_in ^ m + k_de) := by
        rw [div_eq_mul_inv, mul_inv_eq_iff_eq_mul₀ hτ.ne']
        calc q_max
            = (τ / q_max * q_max ^ n) * (k_ad * c_in ^ m + k_de) * q_max := by
              rw [hτ_qmax, inv_mul_cancel₀ hden_pos.ne', one_mul]
          _ = q_max ^ n * (k_ad * c_in ^ m + k_de) * τ := by
              field_simp [hq.ne']
      rw [hq_tau]
      field_simp [hden_pos.ne']

/-- Exact equivalence of dimensional (`\eqref{eq:BC_dim}`) and non-dimensional
(`\eqref{eq:Dank}`) Danckwerts boundary conditions for `C¹` spatial profiles. -/
theorem isDimensionalDanckwertsBC_iff_isNonDimDanckwertsBC
    {u_in D ρ_b φ k_ad k_de q_max c_in L : ℝ}
    (hu : 0 < u_in) (hρ : 0 < ρ_b) (hφ : 0 < φ)
    (hk_ad : 0 < k_ad) (hk_de : 0 < k_de) (hq : 0 < q_max) (hc : 0 < c_in)
    (m n : ℕ) (c_hat : ℝ → ℝ → ℝ)
    (hdiff : ∀ t_hat > 0, DifferentiableAt ℝ (fun y ↦ c_hat y t_hat) 0 ∧
      DifferentiableAt ℝ (fun y ↦ c_hat y t_hat)
        (L / charLength φ u_in c_in ρ_b q_max k_ad k_de m n)) :
    let τ := charTime k_ad k_de q_max c_in m n
    let ℒ := charLength φ u_in c_in ρ_b q_max k_ad k_de m n
    let PeInv := invPeclet D φ u_in c_in ρ_b q_max k_ad k_de m n
    let c : ℝ → ℝ → ℝ := fun x t ↦ c_in * c_hat (x / ℒ) (t / τ)
    IsDimensionalDanckwertsBC u_in D c_in L c ↔
      IsNonDimDanckwertsBC PeInv (L / ℒ) c_hat := by
  intro τ ℒ PeInv c
  have hτ : 0 < τ := charTime_pos hk_ad hk_de hq hc m n
  have hℒ : 0 < ℒ := charLength_pos hφ hu hc hρ hq hk_ad hk_de m n
  have hderiv_at : ∀ (x t_hat : ℝ), DifferentiableAt ℝ (fun y ↦ c_hat y t_hat) (x / ℒ) →
      deriv (fun y ↦ c y (t_hat * τ)) x =
        c_in / ℒ * deriv (fun y ↦ c_hat y t_hat) (x / ℒ) := by
    intro x t_hat hd
    have hlin : HasDerivAt (fun y : ℝ ↦ y / ℒ) ℒ⁻¹ x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const ℒ⁻¹
    have hfn : (fun y ↦ c y (t_hat * τ)) = fun y ↦ c_in * c_hat (y / ℒ) t_hat := by
      ext y; dsimp only [c]; rw [mul_div_cancel_right₀ t_hat hτ.ne']
    have hcomp := (hd.hasDerivAt.comp x hlin).const_mul c_in
    simp only [Function.comp_def] at hcomp
    rw [hfn, hcomp.deriv]
    ring
  constructor
  · intro hdim t_hat ht_hat
    obtain ⟨hd0, hdL⟩ := hdiff t_hat ht_hat
    obtain ⟨hbc0, hbcL⟩ := hdim (t_hat * τ) (mul_pos ht_hat hτ)
    have hd0' := hderiv_at 0 t_hat (by simpa using hd0)
    rw [zero_div] at hd0'
    have hdL' := hderiv_at L t_hat hdL
    have hc0 : c 0 (t_hat * τ) = c_in * c_hat 0 t_hat := by
      dsimp only [c]; rw [zero_div, mul_div_cancel_right₀ t_hat hτ.ne']
    rw [hc0, hd0'] at hbc0
    rw [hdL'] at hbcL
    refine ⟨?_, ?_⟩
    · have hPe_def : PeInv = D / (u_in * ℒ) := rfl
      rw [hPe_def]
      have hscale : u_in * c_in * (c_hat 0 t_hat -
          D / (u_in * ℒ) * deriv (fun y ↦ c_hat y t_hat) 0) = u_in * c_in := by
        calc u_in * c_in * (c_hat 0 t_hat -
              D / (u_in * ℒ) * deriv (fun y ↦ c_hat y t_hat) 0)
            = u_in * (c_in * c_hat 0 t_hat) -
                D * (c_in / ℒ * deriv (fun y ↦ c_hat y t_hat) 0) := by
              field_simp [hu.ne', hℒ.ne']
          _ = u_in * c_in := hbc0
      exact mul_left_cancel₀ (mul_ne_zero hu.ne' hc.ne') (hscale.trans (mul_one _).symm)
    · exact mul_left_cancel₀ (div_ne_zero hc.ne' hℒ.ne') (hbcL.trans (mul_zero _).symm)
  · intro hnd t ht
    have ht_hat : t / τ > 0 := div_pos ht hτ
    obtain ⟨hd0, hdL⟩ := hdiff (t / τ) ht_hat
    obtain ⟨hbc0, hbcL⟩ := hnd (t / τ) ht_hat
    have htr : t / τ * τ = t := div_mul_cancel₀ t hτ.ne'
    have hd0' : deriv (fun y ↦ c y t) 0 = c_in / ℒ * deriv (fun y ↦ c_hat y (t / τ)) 0 := by
      simpa [htr] using hderiv_at 0 (t / τ) (by simpa using hd0)
    have hdL' : deriv (fun y ↦ c y t) L =
        c_in / ℒ * deriv (fun y ↦ c_hat y (t / τ)) (L / ℒ) := by
      simpa [htr] using hderiv_at L (t / τ) hdL
    refine ⟨?_, ?_⟩
    · have hc0 : c 0 t = c_in * c_hat 0 (t / τ) := by
        dsimp only [c]; rw [zero_div]
      rw [hc0, hd0']
      have hPe_def : PeInv = D / (u_in * ℒ) := rfl
      rw [hPe_def] at hbc0
      calc u_in * (c_in * c_hat 0 (t / τ)) -
            D * (c_in / ℒ * deriv (fun y ↦ c_hat y (t / τ)) 0)
          = u_in * c_in * (c_hat 0 (t / τ) -
              D / (u_in * ℒ) * deriv (fun y ↦ c_hat y (t / τ)) 0) := by
            field_simp [hu.ne', hℒ.ne']
        _ = u_in * c_in * 1 := by rw [hbc0]
        _ = u_in * c_in := mul_one _
    · rw [hdL', hbcL, mul_zero]

end NonDimensionalization

/-! ### 3. Laboratory Toluene Benchmark and Sensitivity Observables -/

section Observables

/-- Toluene laboratory experiment parameters from `\eqref{values}` and `\eqref{values2}`
(lines 279–285): `Da > 0`, `α ∈ (0, 1)`, and non-dimensional column length
`L / ℒ ∈ (18.8, 18.9)`. -/
theorem toluene_benchmark_nonDim_bounds :
    let φ : ℝ := 0.3357
    let u_in : ℝ := 0.13
    let c_in : ℝ := 2.835
    let ρ_b : ℝ := 377.25
    let L : ℝ := 5.4e-3
    let k_ad : ℝ := 1.13
    let k_de : ℝ := 2.614e-4
    let q_max : ℝ := 0.358
    0 < damkohler φ u_in c_in ρ_b q_max k_ad k_de 1 1 ∧
    adsorptionRatio k_ad k_de c_in 1 ∈ Ioo 0 1 ∧
    L / charLength φ u_in c_in ρ_b q_max k_ad k_de 1 1 ∈ Ioo (18.8 : ℝ) 18.9 := by
  dsimp only
  refine ⟨damkohler_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) 1 1,
    adsorptionRatio_mem_Ioo (by norm_num) (by norm_num) (by norm_num) 1, ?_⟩
  unfold charLength charTime
  norm_num

/-- Truncated `L²([-η_star, η_star])` profile discrepancy `\eqref{eq:ePe}` between a
travelling-wave concentration profile `F_Pe` and the leading-order profile `F_0`. -/
noncomputable def profileL2Error (η_star : ℝ) (F_Pe F_0 : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ η in (-η_star)..η_star, (F_Pe η - F_0 η) ^ 2)

theorem profileL2Error_def (η_star : ℝ) (F_Pe F_0 : ℝ → ℝ) :
    profileL2Error η_star F_Pe F_0 =
      Real.sqrt (∫ η in (-η_star)..η_star, (F_Pe η - F_0 η) ^ 2) :=
  rfl

theorem profileL2Error_nonneg (η_star : ℝ) (F_Pe F_0 : ℝ → ℝ) :
    0 ≤ profileL2Error η_star F_Pe F_0 :=
  Real.sqrt_nonneg _

theorem profileL2Error_self (η_star : ℝ) (F_0 : ℝ → ℝ) :
    profileL2Error η_star F_0 F_0 = 0 := by
  unfold profileL2Error
  simp

/-- Breakthrough-time relative error `\eqref{eq:ePeBT}`: `e_BT = (t_bPe - t_b0) / t_b0`. -/
noncomputable def breakthroughRelError (t_bPe t_b0 : ℝ) : ℝ :=
  (t_bPe - t_b0) / t_b0

theorem breakthroughRelError_self (t_b0 : ℝ) :
    breakthroughRelError t_b0 t_b0 = 0 := by
  unfold breakthroughRelError
  simp

/-- Percentage front-velocity discrepancy `\eqref{eq:v_err}`: `|v - v_star| / v * 100`. -/
noncomputable def velocityPctError (v v_star : ℝ) : ℝ :=
  |v - v_star| / v * 100

theorem velocityPctError_nonneg {v : ℝ} (hv : 0 < v) (v_star : ℝ) :
    0 ≤ velocityPctError v v_star := by
  unfold velocityPctError
  positivity

theorem velocityPctError_self (v : ℝ) :
    velocityPctError v v = 0 := by
  unfold velocityPctError
  simp

end Observables

end Papers.arxiv_2507_16404
