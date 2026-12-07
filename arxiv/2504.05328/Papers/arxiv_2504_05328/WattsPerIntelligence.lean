module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elija Perrier, "Watts-Per-Intelligence:
   Part I (Energy Efficiency)", arXiv:2504.05328 (v2), https://arxiv.org/abs/2504.05328.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Watts-Per-Intelligence: Thermodynamic Lower Bounds and Substrate Comparisons

Formalization under standard Lean axioms of the thermodynamic watts-per-intelligence framework,
relating Landauer bit-erasure energy cost, hardware overhead factors, algorithmic yield, the
watts-per-intelligence ratio, its thermodynamic lower bound, the reversible computing limit, and
cross-substrate efficiency orderings.

## Main declarations

* `Papers.arxiv_2504_05328.landauerConst`,
  `Papers.arxiv_2504_05328.landauerConst_pos`,
  `Papers.arxiv_2504_05328.landauerConst_strictMono_temp`: Landauer bit-erasure energy constant
  `kB * T * log 2`, positivity, and strict temperature monotonicity.
* `Papers.arxiv_2504_05328.powerOfEnergy`,
  `Papers.arxiv_2504_05328.overheadEnergy`,
  `Papers.arxiv_2504_05328.landauerBound_of_overhead`,
  `Papers.arxiv_2504_05328.effectiveIrreversibleOps`,
  `Papers.arxiv_2504_05328.factoredOverhead`: average power, overhead-scaled energy dissipation,
  Landauer lower bound, effective irreversible operation count, and factored memory/control
  overhead.
* `Papers.arxiv_2504_05328.wattsPerIntelligence`,
  `Papers.arxiv_2504_05328.wattsPerIntelligence_powerOfEnergy`,
  `Papers.arxiv_2504_05328.wattsPerIntelligence_eq_div_mul`: watts-per-intelligence ratio
  `P / I` and its energy-time decompositions.
* `Papers.arxiv_2504_05328.thermodynamic_lower_bound`,
  `Papers.arxiv_2504_05328.thermodynamic_lower_bound_of_landauer`,
  `Papers.arxiv_2504_05328.thermodynamic_lower_bound_ge_floor`,
  `Papers.arxiv_2504_05328.thermodynamic_lower_bound_eq_of_eq`,
  `Papers.arxiv_2504_05328.intelligence_per_watt_upper_bound`: thermodynamic lower bound on
  watts-per-intelligence, direct Landauer bound, floor comparison, sharpness at maximal
  algorithmic yield, and reciprocal intelligence-per-watt upper bound.
* `Papers.arxiv_2504_05328.minimalWPI`,
  `Papers.arxiv_2504_05328.tendsto_lowerBound_reversible`,
  `Papers.arxiv_2504_05328.tendsto_minimalWPI_atTop_tau`,
  `Papers.arxiv_2504_05328.tendsto_lowerBound_sub_minimalWPI_joint`: minimal reversible
  watts-per-intelligence floor and convergence limits as `F → 1` and `τ → ∞`.
* `Papers.arxiv_2504_05328.factoredOverhead_lt_of_lt`,
  `Papers.arxiv_2504_05328.substrate_energy_ordering`,
  `Papers.arxiv_2504_05328.substrate_wpi_ordering`,
  `Papers.arxiv_2504_05328.concrete_substrate_benchmark`: hardware-substrate overhead, energy,
  and watts-per-intelligence orderings for CPU, GPU, and neuromorphic architectures, plus a
  concrete numerical benchmark.

## Source correspondence

Formalizes Section 3 of `main.tex`
(`arXiv:2504.05328v2`):
* `\label{eq:landauerBound}`,
  `\label{eqn:intellirreversible}`: `landauerConst`, `powerOfEnergy`, `overheadEnergy`,
  `landauerBound_of_overhead`, `effectiveIrreversibleOps`.
* `\label{def:watts-intel}`: `wattsPerIntelligence`,
  `wattsPerIntelligence_powerOfEnergy`, `wattsPerIntelligence_eq_div_mul`.
* `\label{th:lowerbound}`: `thermodynamic_lower_bound`,
  `thermodynamic_lower_bound_of_landauer`, `thermodynamic_lower_bound_ge_floor`,
  `thermodynamic_lower_bound_eq_of_eq`, `intelligence_per_watt_upper_bound`.
* Reversible-computing corollary: `minimalWPI`, `minimalWPI_eq`,
  `tendsto_lowerBound_reversible`, `tendsto_minimalWPI_atTop_tau`,
  `tendsto_lowerBound_sub_minimalWPI_joint`.
* Substrate comparison example: `factoredOverhead`,
  `factoredOverhead_lt_of_lt`, `substrate_energy_ordering`, `substrate_wpi_ordering`,
  `concrete_substrate_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2504_05328

section EnergyAndOverhead

/-- Landauer energy constant `kB * T * log 2` for erasing one bit at temperature `T`. -/
noncomputable def landauerConst (kB T : ℝ) : ℝ :=
  kB * T * Real.log 2

/-- Definitional formula for `landauerConst`. -/
theorem landauerConst_def (kB T : ℝ) :
    landauerConst kB T = kB * T * Real.log 2 := rfl

/-- Positivity of the Landauer constant for positive Boltzmann constant and temperature. -/
theorem landauerConst_pos {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) :
    0 < landauerConst kB T := by
  rw [landauerConst_def]
  exact mul_pos (mul_pos hkB hT) (Real.log_pos one_lt_two)

/-- Nonnegativity of the Landauer constant for nonnegative parameters. -/
theorem landauerConst_nonneg {kB T : ℝ} (hkB : 0 ≤ kB) (hT : 0 ≤ T) :
    0 ≤ landauerConst kB T := by
  rw [landauerConst_def]
  exact mul_nonneg (mul_nonneg hkB hT) (Real.log_nonneg one_le_two)

/-- For a positive Boltzmann constant, the Landauer constant is strictly monotone in temperature. -/
theorem landauerConst_strictMono_temp {kB : ℝ} (hkB : 0 < kB) :
    StrictMono (landauerConst kB) := by
  intro T₁ T₂ hT
  rw [landauerConst_def, landauerConst_def]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hT hkB) (Real.log_pos one_lt_two)

/-- Average power consumption `E / τ` over a computation interval of duration `τ`. -/
def powerOfEnergy (E τ : ℝ) : ℝ :=
  E / τ

/-- Definitional formula for `powerOfEnergy`. -/
theorem powerOfEnergy_def (E τ : ℝ) :
    powerOfEnergy E τ = E / τ := rfl

/-- Positivity of power for positive energy and duration. -/
theorem powerOfEnergy_pos {E τ : ℝ} (hE : 0 < E) (hτ : 0 < τ) :
    0 < powerOfEnergy E τ :=
  div_pos hE hτ

/-- Total dissipated energy `F * N * c` with overhead factor `F`, minimal irreversible operation
count `N`, and per-bit energy scale `c`. -/
def overheadEnergy (F N c : ℝ) : ℝ :=
  F * N * c

/-- Definitional formula for `overheadEnergy`. -/
theorem overheadEnergy_def (F N c : ℝ) :
    overheadEnergy F N c = F * N * c := rfl

/-- Positivity of overhead energy when all factors are positive. -/
theorem overheadEnergy_pos {F N c : ℝ} (hF : 0 < F) (hN : 0 < N) (hc : 0 < c) :
    0 < overheadEnergy F N c :=
  mul_pos (mul_pos hF hN) hc

/-- Landauer lower bound `c * N ≤ F * N * c` whenever the overhead factor satisfies `1 ≤ F`. -/
theorem landauerBound_of_overhead {F N c : ℝ} (hF : 1 ≤ F) (hN : 0 ≤ N) (hc : 0 ≤ c) :
    c * N ≤ overheadEnergy F N c := by
  rw [overheadEnergy_def, mul_comm c N]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hN hF) hc

/-- Effective number of irreversible bit operations `F * N`. -/
def effectiveIrreversibleOps (F N : ℝ) : ℝ :=
  F * N

/-- Definitional formula for `effectiveIrreversibleOps`. -/
theorem effectiveIrreversibleOps_def (F N : ℝ) :
    effectiveIrreversibleOps F N = F * N := rfl

/-- Overhead energy expressed in terms of effective irreversible bit operations. -/
theorem overheadEnergy_eq_effectiveIrreversibleOps (F N c : ℝ) :
    overheadEnergy F N c = effectiveIrreversibleOps F N * c := rfl

/-- Factored hardware overhead `Fmem * Fctrl` combining memory-transfer and control-flow
factors. -/
def factoredOverhead (Fmem Fctrl : ℝ) : ℝ :=
  Fmem * Fctrl

/-- Definitional formula for `factoredOverhead`. -/
theorem factoredOverhead_def (Fmem Fctrl : ℝ) :
    factoredOverhead Fmem Fctrl = Fmem * Fctrl := rfl

/-- Positivity of factored overhead for positive memory and control factors. -/
theorem factoredOverhead_pos {Fmem Fctrl : ℝ} (hm : 0 < Fmem) (hc : 0 < Fctrl) :
    0 < factoredOverhead Fmem Fctrl :=
  mul_pos hm hc

end EnergyAndOverhead

section WattsPerIntelligenceMetric

/-- Watts-per-intelligence metric `P / I` measuring power expended per unit of intelligence. -/
def wattsPerIntelligence (P I : ℝ) : ℝ :=
  P / I

/-- Definitional formula for `wattsPerIntelligence`. -/
theorem wattsPerIntelligence_def (P I : ℝ) :
    wattsPerIntelligence P I = P / I := rfl

/-- Positivity of watts-per-intelligence for positive power and intelligence. -/
theorem wattsPerIntelligence_pos {P I : ℝ} (hP : 0 < P) (hI : 0 < I) :
    0 < wattsPerIntelligence P I :=
  div_pos hP hI

/-- Energy-and-duration form `(E / τ) / I` of watts-per-intelligence. -/
theorem wattsPerIntelligence_powerOfEnergy (E τ I : ℝ) :
    wattsPerIntelligence (powerOfEnergy E τ) I = (E / τ) / I := rfl

/-- Combined denominator form `E / (τ * I)` of watts-per-intelligence. -/
theorem wattsPerIntelligence_eq_div_mul (E τ I : ℝ) :
    wattsPerIntelligence (powerOfEnergy E τ) I = E / (τ * I) :=
  div_div E τ I

end WattsPerIntelligenceMetric

section ThermodynamicBounds

private lemma pos_of_pos_le_mul_left {α N I : ℝ} (hα : 0 < α) (hI : 0 < I)
    (hI_le : I ≤ α * N) : 0 < N :=
  (mul_pos_iff_of_pos_left hα).mp (lt_of_lt_of_le hI hI_le)

/-- Thermodynamic lower bound on watts-per-intelligence from Landauer bit-erasure cost, hardware
overhead `F`, duration `τ`, and algorithmic yield `α`. -/
theorem thermodynamic_lower_bound {kB T τ α F N E P I : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hτ : 0 < τ) (hα : 0 < α)
    (hF : 0 ≤ F) (hN : 0 ≤ N)
    (hE : E = overheadEnergy F N (landauerConst kB T))
    (hP : P = powerOfEnergy E τ)
    (hI_pos : 0 < I) (hI_le : I ≤ α * N) :
    landauerConst kB T * F / (α * τ) ≤ wattsPerIntelligence P I := by
  have hN_pos : 0 < N := pos_of_pos_le_mul_left hα hI_pos hI_le
  have hc_pos : 0 < landauerConst kB T := landauerConst_pos hkB hT
  have hE_nonneg : 0 ≤ F * N * landauerConst kB T :=
    mul_nonneg (mul_nonneg hF hN) hc_pos.le
  have hden_pos : 0 < τ * I := mul_pos hτ hI_pos
  have hden_le : τ * I ≤ τ * (α * N) := mul_le_mul_of_nonneg_left hI_le hτ.le
  have hdiv :
      (F * N * landauerConst kB T) / (τ * (α * N)) ≤
        (F * N * landauerConst kB T) / (τ * I) :=
    div_le_div_of_nonneg_left hE_nonneg hden_pos hden_le
  have hEq :
      (F * N * landauerConst kB T) / (τ * (α * N)) =
        landauerConst kB T * F / (α * τ) := by
    have hN_ne : N ≠ 0 := hN_pos.ne'
    have hα_ne : α ≠ 0 := hα.ne'
    have hτ_ne : τ ≠ 0 := hτ.ne'
    field_simp
  rw [hP, wattsPerIntelligence_eq_div_mul, hE, overheadEnergy_def]
  linarith [hdiv, hEq]

/-- Direct Landauer lower bound on watts-per-intelligence from `landauerConst kB T * N ≤ E`
without factoring out an explicit overhead factor. -/
theorem thermodynamic_lower_bound_of_landauer {kB T τ α N E P I : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hτ : 0 < τ) (hα : 0 < α)
    (hLandauer : landauerConst kB T * N ≤ E)
    (hP : P = powerOfEnergy E τ)
    (hI_pos : 0 < I) (hI_le : I ≤ α * N) :
    landauerConst kB T / (α * τ) ≤ wattsPerIntelligence P I := by
  have hN_pos : 0 < N := pos_of_pos_le_mul_left hα hI_pos hI_le
  have hc_pos : 0 < landauerConst kB T := landauerConst_pos hkB hT
  have hcN_nonneg : 0 ≤ landauerConst kB T * N := mul_nonneg hc_pos.le hN_pos.le
  have hden_pos : 0 < τ * I := mul_pos hτ hI_pos
  have hden_le : τ * I ≤ τ * (α * N) := mul_le_mul_of_nonneg_left hI_le hτ.le
  have hstep1 :
      (landauerConst kB T * N) / (τ * (α * N)) ≤
        (landauerConst kB T * N) / (τ * I) :=
    div_le_div_of_nonneg_left hcN_nonneg hden_pos hden_le
  have hstep2 : (landauerConst kB T * N) / (τ * I) ≤ E / (τ * I) :=
    div_le_div_of_nonneg_right hLandauer hden_pos.le
  have hEq :
      (landauerConst kB T * N) / (τ * (α * N)) = landauerConst kB T / (α * τ) := by
    have hN_ne : N ≠ 0 := hN_pos.ne'
    have hα_ne : α ≠ 0 := hα.ne'
    have hτ_ne : τ ≠ 0 := hτ.ne'
    field_simp
  rw [hP, wattsPerIntelligence_eq_div_mul]
  linarith [hstep1, hstep2, hEq]

/-- When the overhead factor satisfies `1 ≤ F`, the overhead-scaled bound exceeds the reversible
Landauer floor and both bound watts-per-intelligence from below. -/
theorem thermodynamic_lower_bound_ge_floor {kB T τ α F N E P I : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hτ : 0 < τ) (hα : 0 < α) (hF : 1 ≤ F)
    (hE : E = overheadEnergy F N (landauerConst kB T))
    (hP : P = powerOfEnergy E τ)
    (hI_pos : 0 < I) (hI_le : I ≤ α * N) :
    landauerConst kB T / (α * τ) ≤ landauerConst kB T * F / (α * τ) ∧
      landauerConst kB T / (α * τ) ≤ wattsPerIntelligence P I := by
  have hc_pos : 0 < landauerConst kB T := landauerConst_pos hkB hT
  have hN_pos : 0 < N := pos_of_pos_le_mul_left hα hI_pos hI_le
  have hfloor :
      landauerConst kB T / (α * τ) ≤ landauerConst kB T * F / (α * τ) :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hc_pos.le hF) (mul_pos hα hτ).le
  have hbound :
      landauerConst kB T * F / (α * τ) ≤ wattsPerIntelligence P I :=
    thermodynamic_lower_bound hkB hT hτ hα (zero_le_one.trans hF) hN_pos.le hE hP hI_pos
      hI_le
  exact ⟨hfloor, hfloor.trans hbound⟩

/-- Sharpness of the thermodynamic lower bound: when `I = α * N` with `0 < N`, equality holds. -/
theorem thermodynamic_lower_bound_eq_of_eq {kB T τ α F N E P I : ℝ}
    (hτ : 0 < τ) (hα : 0 < α) (hN : 0 < N)
    (hE : E = overheadEnergy F N (landauerConst kB T))
    (hP : P = powerOfEnergy E τ)
    (hI : I = α * N) :
    wattsPerIntelligence P I = landauerConst kB T * F / (α * τ) := by
  have hN_ne : N ≠ 0 := hN.ne'
  have hα_ne : α ≠ 0 := hα.ne'
  have hτ_ne : τ ≠ 0 := hτ.ne'
  rw [hP, wattsPerIntelligence_eq_div_mul, hE, overheadEnergy_def, hI]
  field_simp

/-- Reciprocal intelligence-per-watt upper bound `I / P ≤ α * τ / (landauerConst kB T * F)` for
positive overhead `F`. -/
theorem intelligence_per_watt_upper_bound {kB T τ α F N E P I : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hτ : 0 < τ) (hα : 0 < α) (hF : 0 < F)
    (hE : E = overheadEnergy F N (landauerConst kB T))
    (hP : P = powerOfEnergy E τ)
    (hI_pos : 0 < I) (hI_le : I ≤ α * N) :
    I / P ≤ α * τ / (landauerConst kB T * F) := by
  have hN_pos : 0 < N := pos_of_pos_le_mul_left hα hI_pos hI_le
  have hlb := thermodynamic_lower_bound hkB hT hτ hα hF.le hN_pos.le hE hP hI_pos hI_le
  have hlb_pos : 0 < landauerConst kB T * F / (α * τ) :=
    div_pos (mul_pos (landauerConst_pos hkB hT) hF) (mul_pos hα hτ)
  have hinv :
      (wattsPerIntelligence P I)⁻¹ ≤ (landauerConst kB T * F / (α * τ))⁻¹ :=
    (inv_le_inv₀ (hlb_pos.trans_le hlb) hlb_pos).mpr hlb
  rw [wattsPerIntelligence_def, inv_div, inv_div] at hinv
  exact hinv

end ThermodynamicBounds

section ReversibleLimit

/-- Minimal Landauer-limited watts-per-intelligence floor `landauerConst kB T / (α * τ)`. -/
noncomputable def minimalWPI (kB T α τ : ℝ) : ℝ :=
  landauerConst kB T / (α * τ)

/-- Definitional formula for `minimalWPI`. -/
theorem minimalWPI_def (kB T α τ : ℝ) :
    minimalWPI kB T α τ = landauerConst kB T / (α * τ) := rfl

/-- Expanded formula `kB * T * log 2 / (α * τ)` for `minimalWPI`. -/
theorem minimalWPI_eq (kB T α τ : ℝ) :
    minimalWPI kB T α τ = kB * T * Real.log 2 / (α * τ) := rfl

/-- In the reversible limit `F → 1`, the thermodynamic lower bound converges to `minimalWPI`. -/
theorem tendsto_lowerBound_reversible (kB T α τ : ℝ) (hα : α ≠ 0) (hτ : τ ≠ 0) :
    Filter.Tendsto (fun F : ℝ ↦ landauerConst kB T * F / (α * τ))
      (nhds 1) (nhds (minimalWPI kB T α τ)) := by
  have hcont : ContinuousAt (fun F : ℝ ↦ landauerConst kB T * F / (α * τ)) 1 :=
    (continuousAt_const.mul continuousAt_id).div continuousAt_const (mul_ne_zero hα hτ)
  simpa [minimalWPI_def] using hcont.tendsto

/-- For fixed positive `kB`, `T`, and `α`, `minimalWPI` vanishes as the duration `τ → ∞`. -/
theorem tendsto_minimalWPI_atTop_tau {kB T α : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hα : 0 < α) :
    Filter.Tendsto (fun τ : ℝ ↦ minimalWPI kB T α τ) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨landauerConst kB T / (α * ε) + 1, fun τ hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := by
    have hpos : 0 < landauerConst kB T / (α * ε) :=
      div_pos (landauerConst_pos hkB hT) (mul_pos hα hε)
    linarith
  have hWPI_pos : 0 < minimalWPI kB T α τ :=
    div_pos (landauerConst_pos hkB hT) (mul_pos hα hτ_pos)
  rw [Real.dist_eq, sub_zero, abs_of_pos hWPI_pos, minimalWPI_def]
  have h1 : landauerConst kB T / (α * ε) < τ := by linarith
  have h2 : landauerConst kB T < τ * (α * ε) := (div_lt_iff₀ (mul_pos hα hε)).mp h1
  rw [div_lt_iff₀ (mul_pos hα hτ_pos)]
  linarith

/-- Jointly along `F → 1` and `τ → ∞`, the gap between the overhead-scaled lower bound and the
reversible floor `minimalWPI` tends to `0`. -/
theorem tendsto_lowerBound_sub_minimalWPI_joint (kB T α : ℝ) (hα : α ≠ 0) :
    Filter.Tendsto
      (fun p : ℝ × ℝ ↦ landauerConst kB T * p.1 / (α * p.2) - minimalWPI kB T α p.2)
      (nhds 1 ×ˢ Filter.atTop) (nhds 0) := by
  have hF : Filter.Tendsto (fun p : ℝ × ℝ ↦ p.1 - 1) (nhds 1 ×ˢ Filter.atTop) (nhds 0) := by
    simpa only [sub_self] using
      (Filter.tendsto_fst (f := nhds (1 : ℝ)) (g := Filter.atTop)).sub_const 1
  have hτ : Filter.Tendsto (fun p : ℝ × ℝ ↦ p.2⁻¹) (nhds 1 ×ˢ Filter.atTop) (nhds 0) :=
    tendsto_inv_atTop_zero.comp Filter.tendsto_snd
  have hlim :
      Filter.Tendsto (fun p : ℝ × ℝ ↦ (landauerConst kB T / α) * ((p.1 - 1) * p.2⁻¹))
        (nhds 1 ×ˢ Filter.atTop) (nhds 0) := by
    simpa only [mul_zero] using (hF.mul hτ).const_mul (landauerConst kB T / α)
  have hev :
      (fun p : ℝ × ℝ ↦ (landauerConst kB T / α) * ((p.1 - 1) * p.2⁻¹)) =ᶠ[nhds 1 ×ˢ Filter.atTop]
        (fun p : ℝ × ℝ ↦ landauerConst kB T * p.1 / (α * p.2) - minimalWPI kB T α p.2) := by
    have hge : ∀ᶠ p : ℝ × ℝ in nhds 1 ×ˢ Filter.atTop, (1 : ℝ) ≤ p.2 :=
      Filter.tendsto_snd (Filter.eventually_ge_atTop (1 : ℝ))
    filter_upwards [hge] with p hp
    have hp_ne : p.2 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
    rw [minimalWPI_def]
    field_simp [hα, hp_ne]
  exact hlim.congr' hev

end ReversibleLimit

section SubstrateComparison

/-- Strict monotonicity of factored overhead `Fmem * Fctrl` when both positive factors strictly
increase. -/
theorem factoredOverhead_lt_of_lt {Fmem₁ Fctrl₁ Fmem₂ Fctrl₂ : ℝ}
    (hm₁ : 0 < Fmem₁) (hc₁ : 0 < Fctrl₁)
    (hmem : Fmem₁ < Fmem₂) (hctrl : Fctrl₁ < Fctrl₂) :
    factoredOverhead Fmem₁ Fctrl₁ < factoredOverhead Fmem₂ Fctrl₂ := by
  rw [factoredOverhead_def, factoredOverhead_def]
  exact (mul_lt_mul_of_pos_right hmem hc₁).trans (mul_lt_mul_of_pos_left hctrl (hm₁.trans hmem))

/-- Energy consumption ordering `E_neuro < E_gpu < E_cpu` across neuromorphic, GPU, and CPU
substrates executing the same algorithm with `F_neuro < F_gpu < F_cpu`. -/
theorem substrate_energy_ordering {kB T N F_neuro F_gpu F_cpu E_neuro E_gpu E_cpu : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hN : 0 < N)
    (hF_ng : F_neuro < F_gpu) (hF_gc : F_gpu < F_cpu)
    (hE_neuro : E_neuro = overheadEnergy F_neuro N (landauerConst kB T))
    (hE_gpu : E_gpu = overheadEnergy F_gpu N (landauerConst kB T))
    (hE_cpu : E_cpu = overheadEnergy F_cpu N (landauerConst kB T)) :
    E_neuro < E_gpu ∧ E_gpu < E_cpu := by
  have hNc_pos : 0 < N * landauerConst kB T := mul_pos hN (landauerConst_pos hkB hT)
  rw [hE_neuro, hE_gpu, hE_cpu, overheadEnergy_def, overheadEnergy_def, overheadEnergy_def]
  have h1 : F_neuro * N * landauerConst kB T < F_gpu * N * landauerConst kB T := by
    rw [mul_assoc, mul_assoc]
    exact mul_lt_mul_of_pos_right hF_ng hNc_pos
  have h2 : F_gpu * N * landauerConst kB T < F_cpu * N * landauerConst kB T := by
    rw [mul_assoc, mul_assoc]
    exact mul_lt_mul_of_pos_right hF_gc hNc_pos
  exact ⟨h1, h2⟩

/-- Watts-per-intelligence ordering `Φ_neuro < Φ_gpu < Φ_cpu` across neuromorphic, GPU, and CPU
substrates with identical task intelligence `I > 0`, duration `τ > 0`, and
`F_neuro < F_gpu < F_cpu`. -/
theorem substrate_wpi_ordering
    {kB T τ N I F_neuro F_gpu F_cpu E_neuro E_gpu E_cpu P_neuro P_gpu P_cpu : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hτ : 0 < τ) (hN : 0 < N) (hI : 0 < I)
    (hF_ng : F_neuro < F_gpu) (hF_gc : F_gpu < F_cpu)
    (hE_neuro : E_neuro = overheadEnergy F_neuro N (landauerConst kB T))
    (hE_gpu : E_gpu = overheadEnergy F_gpu N (landauerConst kB T))
    (hE_cpu : E_cpu = overheadEnergy F_cpu N (landauerConst kB T))
    (hP_neuro : P_neuro = powerOfEnergy E_neuro τ)
    (hP_gpu : P_gpu = powerOfEnergy E_gpu τ)
    (hP_cpu : P_cpu = powerOfEnergy E_cpu τ) :
    wattsPerIntelligence P_neuro I < wattsPerIntelligence P_gpu I ∧
      wattsPerIntelligence P_gpu I < wattsPerIntelligence P_cpu I := by
  obtain ⟨hE_ng, hE_gc⟩ :=
    substrate_energy_ordering hkB hT hN hF_ng hF_gc hE_neuro hE_gpu hE_cpu
  have hτI_pos : 0 < τ * I := mul_pos hτ hI
  rw [hP_neuro, hP_gpu, hP_cpu,
    wattsPerIntelligence_eq_div_mul,
    wattsPerIntelligence_eq_div_mul,
    wattsPerIntelligence_eq_div_mul]
  exact ⟨div_lt_div_of_pos_right hE_ng hτI_pos, div_lt_div_of_pos_right hE_gc hτI_pos⟩

/-- Concrete physical benchmark instantiating positive parameters and factored CPU, GPU, and
neuromorphic overheads, verifying Landauer, energy, watts-per-intelligence, lower-bound, and
reciprocal inequalities. -/
theorem concrete_substrate_benchmark :
    let kB : ℝ := 1380649 / 10 ^ 29
    let T : ℝ := 300
    let τ : ℝ := 1
    let α : ℝ := 1
    let N : ℝ := 10 ^ 9
    let I : ℝ := 10 ^ 8
    let F_neuro : ℝ := factoredOverhead 2 3
    let F_gpu : ℝ := factoredOverhead 10 5
    let F_cpu : ℝ := factoredOverhead 100 20
    let c : ℝ := landauerConst kB T
    let E_neuro : ℝ := overheadEnergy F_neuro N c
    let E_gpu : ℝ := overheadEnergy F_gpu N c
    let E_cpu : ℝ := overheadEnergy F_cpu N c
    let P_neuro : ℝ := powerOfEnergy E_neuro τ
    let P_gpu : ℝ := powerOfEnergy E_gpu τ
    let P_cpu : ℝ := powerOfEnergy E_cpu τ
    0 < c ∧
      c * N ≤ E_neuro ∧
      E_neuro < E_gpu ∧
      E_gpu < E_cpu ∧
      wattsPerIntelligence P_neuro I < wattsPerIntelligence P_gpu I ∧
      wattsPerIntelligence P_gpu I < wattsPerIntelligence P_cpu I ∧
      minimalWPI kB T α τ ≤ c * F_neuro / (α * τ) ∧
      c * F_neuro / (α * τ) ≤ wattsPerIntelligence P_neuro I ∧
      I / P_neuro ≤ α * τ / (c * F_neuro) := by
  intro kB T τ α N I F_neuro F_gpu F_cpu c E_neuro E_gpu E_cpu P_neuro P_gpu P_cpu
  have hkB : 0 < kB := by norm_num [kB]
  have hT : 0 < T := by norm_num [T]
  have hτ : 0 < τ := by norm_num [τ]
  have hα : 0 < α := by norm_num [α]
  have hN : 0 < N := by norm_num [N]
  have hI : 0 < I := by norm_num [I]
  have hI_le : I ≤ α * N := by norm_num [I, α, N]
  have hF_neuro_pos : 0 < F_neuro := factoredOverhead_pos (by norm_num) (by norm_num)
  have hF_neuro_ge_one : 1 ≤ F_neuro := by norm_num [F_neuro, factoredOverhead_def]
  have hF_ng : F_neuro < F_gpu :=
    factoredOverhead_lt_of_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF_gc : F_gpu < F_cpu :=
    factoredOverhead_lt_of_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc_pos : 0 < c := landauerConst_pos hkB hT
  have hLandauer : c * N ≤ E_neuro :=
    landauerBound_of_overhead hF_neuro_ge_one hN.le hc_pos.le
  obtain ⟨hE_ng, hE_gc⟩ :=
    substrate_energy_ordering hkB hT hN hF_ng hF_gc rfl rfl rfl
  obtain ⟨hW_ng, hW_gc⟩ :=
    substrate_wpi_ordering hkB hT hτ hN hI hF_ng hF_gc rfl rfl rfl rfl rfl rfl
  have hLB : c * F_neuro / (α * τ) ≤ wattsPerIntelligence P_neuro I :=
    thermodynamic_lower_bound hkB hT hτ hα hF_neuro_pos.le hN.le rfl rfl hI hI_le
  obtain ⟨hFloor, _⟩ :=
    thermodynamic_lower_bound_ge_floor hkB hT hτ hα hF_neuro_ge_one rfl rfl hI hI_le
  have hIPW : I / P_neuro ≤ α * τ / (c * F_neuro) :=
    intelligence_per_watt_upper_bound hkB hT hτ hα hF_neuro_pos rfl rfl hI hI_le
  exact ⟨hc_pos, hLandauer, hE_ng, hE_gc, hW_ng, hW_gc, hFloor, hLB, hIPW⟩

end SubstrateComparison

end Papers.arxiv_2504_05328
