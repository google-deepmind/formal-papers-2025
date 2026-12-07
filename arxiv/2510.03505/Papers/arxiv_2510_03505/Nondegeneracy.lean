module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamsahel Noureddine, Carole Rosier, "A
   Direct Approach for Detection of Bottom Topography in Shallow Water", arXiv:2510.03505 (v1),
   https://arxiv.org/abs/2510.03505, DOI: https://doi.org/10.1111/sapm.70290. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2510_03505.BedVariation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sufficient Conditions for Discharge Nondegeneracy in Subcritical and Transcritical Flows

This module formalizes the discharge nondegeneracy sufficient conditions of Section 3.1 of Lamsahel
Noureddine and Carole Rosier, *"A Direct Approach for Detection of Bottom Topography in Shallow
Water"*, `arXiv:2510.03505v1`, under standard Lean axioms.

Combining the Riemann-invariant balance laws of `Papers.«arxiv-2510.03505».Characteristics` with
the Jacobian bed-slope integral bounds and countable open-interval decomposition of
`Papers.«arxiv-2510.03505».BedVariation`, we establish shifted-horizon and `ts = 0` discharge lower
bounds for strongly subcritical flows (Remark 3.2 and Theorem 3.1), open-time persistence of
positive discharge on compact spatial closures (Remark 3.1), upstream-only discharge lower bounds
for transcritical flows with positive right-going characteristic speed (Corollary 3.1 and its
shifted extension), and genuine smooth shallow-water counterexamples for unconstrained consecutive
critical-point indexing `(γ i, γ (i + 1))`.

## Main declarations

* `Papers.«arxiv-2510.03505».subcritical_discharge_lower_bound_shifted_variation`,
  `Papers.«arxiv-2510.03505».subcritical_discharge_lower_bound_shifted`,
  `Papers.«arxiv-2510.03505».subcritical_discharge_lower_bound`,
  `Papers.«arxiv-2510.03505».hasDischargeNondegeneracy_of_subcritical`: velocity and discharge
  lower bounds and discharge nondegeneracy for strongly subcritical flows.
* `Papers.«arxiv-2510.03505».exists_open_time_neighborhood_positive_discharge`: persistence of
  positive discharge `q(t, x) ≥ β / 2` across an open time neighborhood of `tBar ∈ (0, tf)`.
* `Papers.«arxiv-2510.03505».transcritical_discharge_lower_bound_shifted`,
  `Papers.«arxiv-2510.03505».transcritical_discharge_lower_bound`,
  `Papers.«arxiv-2510.03505».hasDischargeNondegeneracy_of_transcritical`: upstream-only velocity
  and discharge lower bounds under `λ₁ ≥ c₁ > 0` and induced discharge nondegeneracy.
* `Papers.«arxiv-2510.03505».impossibility_critical_partition_tilted_bed`,
  `Papers.«arxiv-2510.03505».counterexample_subcritical_unconstrained_consecutive_gamma`:
  counterexamples for literal consecutive critical-point indexing `(γ i, γ (i + 1))`.

## Source correspondence

* `Inverse_p_SW.tex`, `arXiv:2510.03505v1`:
  - Theorem 3.1 (Equations (12)–(13), L287–384): `subcritical_discharge_lower_bound`,
    `hasDischargeNondegeneracy_of_subcritical`.
  - Remark 3.1 (L386–389): `exists_open_time_neighborhood_positive_discharge`.
  - Remark 3.2 (L391–393): `subcritical_discharge_lower_bound_shifted`,
    `subcritical_discharge_lower_bound_shifted_variation`.
  - Corollary 3.1 & shifted extension (Equations (23)–(25), L407–434):
    `transcritical_discharge_lower_bound_shifted`,
    `transcritical_discharge_lower_bound`, `hasDischargeNondegeneracy_of_transcritical`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_03505

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### Strongly subcritical velocity and discharge lower bounds -/

/-- Shifted-horizon velocity and discharge lower bounds for a strongly subcritical Saint-Venant
flow on `(ts, tf) × (a₁, a₂)` formulated directly in terms of `posBottomVariation a₁ a₂ b`. -/
theorem subcritical_discharge_lower_bound_shifted_variation
    {g ts tf a₁ a₂ c₁ c₂ ε ρ t : ℝ} {b : ℝ → ℝ} {ζ u h q : ℝ → ℝ → ℝ}
    (hab : a₁ < a₂) (hg : 0 < g) (hε : 0 < ε) (hρ : 0 < ρ)
    (hsol : IsVelocitySurfaceSolutionOn g ts tf a₁ a₂ b ζ u)
    (hζ : ∀ s y, ζ s y = h s y + b y) (hq : ∀ s y, q s y = h s y * u s y)
    (hh_ge : ∀ s ∈ Set.Ioo ts tf, ∀ y ∈ Set.Ioo a₁ a₂, ε ≤ h s y)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂))
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂))
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Ioo ts tf ×ˢ Set.Icc a₁ a₂))
    (hh_cont : ContinuousOn (Function.uncurry h) (Set.Ioo ts tf ×ˢ Set.Icc a₁ a₂))
    (hdb_cont : ContinuousOn (deriv b) (Set.Icc a₁ a₂))
    (hsub : IsStronglySubcriticalOn g ts tf a₁ a₂ c₁ c₂ u h)
    (ht : t ∈ Set.Ioo (ts + (a₂ - a₁) / min c₁ c₂) tf)
    (hcond : ∀ s ∈ Set.Ioo ts t, ∀ τ ∈ Set.Ioo ts t,
      ρ - 2 * Real.sqrt g * (Real.sqrt (h s a₁) - Real.sqrt (h τ a₂)) +
        g * (1 / c₁ + 1 / c₂) * posBottomVariation a₁ a₂ b ≤ u s a₁ + u τ a₂) :
    ∀ x ∈ Set.Ioo a₁ a₂, ρ / 2 ≤ u t x ∧ ε * (ρ / 2) ≤ q t x := by
  obtain ⟨hc₁, hc₂, hspeeds⟩ := isStronglySubcriticalOn_iff.mp hsub
  have hc₀ : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hlen : 0 < a₂ - a₁ := sub_pos.mpr hab
  have ht₁ : t ∈ Set.Ioo (ts + (a₂ - a₁) / c₁) tf :=
    ⟨lt_of_le_of_lt (add_le_add_right
      (div_le_div_of_nonneg_left hlen.le hc₀ (min_le_left c₁ c₂)) ts) ht.1, ht.2⟩
  have ht₂ : t ∈ Set.Ioo (ts + (a₂ - a₁) / c₂) tf :=
    ⟨lt_of_le_of_lt (add_le_add_right
      (div_le_div_of_nonneg_left hlen.le hc₀ (min_le_right c₁ c₂)) ts) ht.1, ht.2⟩
  have ht_in : t ∈ Set.Ioo ts tf :=
    ⟨lt_of_lt_of_le (lt_add_of_pos_right ts (div_pos hlen hc₀)) ht.1.le, ht.2⟩
  have hpos : ∀ s ∈ Set.Ioo ts tf, ∀ y ∈ Set.Ioo a₁ a₂, 0 < h s y :=
    fun s hs y hy ↦ lt_of_lt_of_le hε (hh_ge s hs y hy)
  intro x hx
  obtain ⟨τ₁, hτ₁, hR₁⟩ := riemannInvRight_lower_bound hab hg hsol hζ hpos hu_c1 hh_c1
    hu_cont hh_cont hdb_cont hsub.hasRightCharSpeedLowerBoundOn ht₁ hx
  obtain ⟨τ₂, hτ₂, hR₂⟩ := riemannInvLeft_lower_bound hab hg hc₂ hsol hζ hpos hu_c1 hh_c1
    hu_cont hh_cont hdb_cont (fun s hs y hy ↦ (hspeeds s hs y hy).2) ht₂ hx
  rw [Real.sqrt_mul hg.le] at hR₁ hR₂
  have hsum := riemannInvRight_add_riemannInvLeft g u h t x
  have hc := hcond τ₁ hτ₁ τ₂ hτ₂
  have halg : (g / c₁) * posBottomVariation a₁ a₂ b + (g / c₂) * posBottomVariation a₁ a₂ b =
      g * (1 / c₁ + 1 / c₂) * posBottomVariation a₁ a₂ b := by ring
  have hu_ge : ρ / 2 ≤ u t x := by linarith
  have hh_tx : ε ≤ h t x := hh_ge t ht_in x hx
  exact ⟨hu_ge, hq t x ▸ mul_le_mul hh_tx hu_ge (by positivity) (hε.le.trans hh_tx)⟩

/-- Shifted-horizon velocity and discharge lower bounds for a strongly subcritical Saint-Venant
flow on `(ts, tf) × (a₁, a₂)` expressed via any countable pairwise-disjoint open-interval partition
`(α i, β i)` of `posSlopeSet a₁ a₂ b`. -/
theorem subcritical_discharge_lower_bound_shifted {ι : Type*} [Countable ι]
    {g ts tf a₁ a₂ c₁ c₂ ε ρ t : ℝ} {b : ℝ → ℝ} {ζ u h q : ℝ → ℝ → ℝ} {α β : ι → ℝ}
    (hab : a₁ < a₂) (hg : 0 < g) (hε : 0 < ε) (hρ : 0 < ρ)
    (hsol : IsVelocitySurfaceSolutionOn g ts tf a₁ a₂ b ζ u)
    (hζ : ∀ s y, ζ s y = h s y + b y) (hq : ∀ s y, q s y = h s y * u s y)
    (hh_ge : ∀ s ∈ Set.Ioo ts tf, ∀ y ∈ Set.Ioo a₁ a₂, ε ≤ h s y)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂))
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂))
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Ioo ts tf ×ˢ Set.Icc a₁ a₂))
    (hh_cont : ContinuousOn (Function.uncurry h) (Set.Ioo ts tf ×ˢ Set.Icc a₁ a₂))
    (hb_cont : ContinuousOn b (Set.Icc a₁ a₂)) (hdb_cont : ContinuousOn (deriv b) (Set.Icc a₁ a₂))
    (hsub : IsStronglySubcriticalOn g ts tf a₁ a₂ c₁ c₂ u h)
    (hbounds : ∀ i, a₁ ≤ α i ∧ α i ≤ β i ∧ β i ≤ a₂)
    (hdisj : Pairwise (Disjoint on fun i ↦ Set.Ioo (α i) (β i)))
    (hunion : (⋃ i, Set.Ioo (α i) (β i)) = posSlopeSet a₁ a₂ b)
    (ht : t ∈ Set.Ioo (ts + (a₂ - a₁) / min c₁ c₂) tf)
    (hcond : ∀ s ∈ Set.Ioo ts t, ∀ τ ∈ Set.Ioo ts t,
      ρ - 2 * Real.sqrt g * (Real.sqrt (h s a₁) - Real.sqrt (h τ a₂)) +
        g * (1 / c₁ + 1 / c₂) * (∑' i, (b (β i) - b (α i))) ≤ u s a₁ + u τ a₂) :
    ∀ x ∈ Set.Ioo a₁ a₂, ρ / 2 ≤ u t x ∧ ε * (ρ / 2) ≤ q t x := by
  have htsum := (posBottomVariation_eq_tsum_of_openInterval_partition hb_cont
    (isVelocitySurfaceSolutionOn_iff.mp hsol).1
    (integrableOn_deriv_posSlopeSet_of_continuousOn hdb_cont) hbounds hdisj hunion).2
  exact subcritical_discharge_lower_bound_shifted_variation hab hg hε hρ hsol hζ hq hh_ge
    hu_c1 hh_c1 hu_cont hh_cont hdb_cont hsub ht (by rwa [htsum])

/-- Pointwise discharge lower bound `q(t, x) ≥ ε (ρ / 2)` for a strongly subcritical Saint-Venant
flow on `(0, tf) × (a₁, a₂)` expressed via any countable pairwise-disjoint open-interval partition
`(α i, β i)` of `posSlopeSet a₁ a₂ b`. -/
theorem subcritical_discharge_lower_bound {ι : Type*} [Countable ι]
    {g a₁ a₂ tf c₁ c₂ ε ρ t : ℝ} {b : ℝ → ℝ} {ζ u h q : ℝ → ℝ → ℝ} {α β : ι → ℝ}
    (hab : a₁ < a₂) (hg : 0 < g) (hε : 0 < ε) (hρ : 0 < ρ)
    (hsol : IsVelocitySurfaceSolution g a₁ a₂ tf b ζ u)
    (hζ : ∀ s y, ζ s y = h s y + b y) (hq : ∀ s y, q s y = h s y * u s y)
    (hh_ge : ∀ s ∈ Set.Ioo 0 tf, ∀ y ∈ Set.Ioo a₁ a₂, ε ≤ h s y)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioo 0 tf ×ˢ Set.Ioo a₁ a₂))
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) (Set.Ioo 0 tf ×ˢ Set.Ioo a₁ a₂))
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Ioo 0 tf ×ˢ Set.Icc a₁ a₂))
    (hh_cont : ContinuousOn (Function.uncurry h) (Set.Ioo 0 tf ×ˢ Set.Icc a₁ a₂))
    (hb_cont : ContinuousOn b (Set.Icc a₁ a₂)) (hdb_cont : ContinuousOn (deriv b) (Set.Icc a₁ a₂))
    (hsub : IsStronglySubcritical g a₁ a₂ tf c₁ c₂ u h)
    (hbounds : ∀ i, a₁ ≤ α i ∧ α i ≤ β i ∧ β i ≤ a₂)
    (hdisj : Pairwise (Disjoint on fun i ↦ Set.Ioo (α i) (β i)))
    (hunion : (⋃ i, Set.Ioo (α i) (β i)) = posSlopeSet a₁ a₂ b)
    (ht : t ∈ Set.Ioo ((a₂ - a₁) / min c₁ c₂) tf)
    (hcond : ∀ s ∈ Set.Ioo 0 t, ∀ τ ∈ Set.Ioo 0 t,
      ρ - 2 * Real.sqrt g * (Real.sqrt (h s a₁) - Real.sqrt (h τ a₂)) +
        g * (1 / c₁ + 1 / c₂) * (∑' i, (b (β i) - b (α i))) ≤ u s a₁ + u τ a₂) :
    ∀ x ∈ Set.Ioo a₁ a₂, ε * (ρ / 2) ≤ q t x := by
  have ht' : t ∈ Set.Ioo (0 + (a₂ - a₁) / min c₁ c₂) tf := by simpa only [zero_add] using ht
  have hsub' : IsStronglySubcriticalOn g 0 tf a₁ a₂ c₁ c₂ u h :=
    isStronglySubcriticalOn_iff.mpr (isStronglySubcritical_iff.mp hsub)
  exact fun x hx ↦ (subcritical_discharge_lower_bound_shifted hab hg hε hρ
    (isVelocitySurfaceSolutionOn_zero_iff.mpr hsol) hζ hq hh_ge hu_c1 hh_c1 hu_cont hh_cont
    hb_cont hdb_cont hsub' hbounds hdisj hunion ht' hcond x hx).2

/-- Sufficient condition for `HasDischargeNondegeneracy a₁ a₂ tf q` in a strongly subcritical
Saint-Venant flow when `(a₂ - a₁) / min c₁ c₂ < tf`. -/
theorem hasDischargeNondegeneracy_of_subcritical {ι : Type*} [Countable ι]
    {g a₁ a₂ tf c₁ c₂ ε ρ : ℝ} {b : ℝ → ℝ} {ζ u h q : ℝ → ℝ → ℝ} {α β : ι → ℝ}
    (hab : a₁ < a₂) (hg : 0 < g) (hε : 0 < ε) (hρ : 0 < ρ)
    (hsol : IsVelocitySurfaceSolution g a₁ a₂ tf b ζ u)
    (hζ : ∀ s y, ζ s y = h s y + b y) (hq : ∀ s y, q s y = h s y * u s y)
    (hh_ge : ∀ s ∈ Set.Ioo 0 tf, ∀ y ∈ Set.Ioo a₁ a₂, ε ≤ h s y)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioo 0 tf ×ˢ Set.Ioo a₁ a₂))
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) (Set.Ioo 0 tf ×ˢ Set.Ioo a₁ a₂))
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Ioo 0 tf ×ˢ Set.Icc a₁ a₂))
    (hh_cont : ContinuousOn (Function.uncurry h) (Set.Ioo 0 tf ×ˢ Set.Icc a₁ a₂))
    (hb_cont : ContinuousOn b (Set.Icc a₁ a₂)) (hdb_cont : ContinuousOn (deriv b) (Set.Icc a₁ a₂))
    (hsub : IsStronglySubcritical g a₁ a₂ tf c₁ c₂ u h)
    (hbounds : ∀ i, a₁ ≤ α i ∧ α i ≤ β i ∧ β i ≤ a₂)
    (hdisj : Pairwise (Disjoint on fun i ↦ Set.Ioo (α i) (β i)))
    (hunion : (⋃ i, Set.Ioo (α i) (β i)) = posSlopeSet a₁ a₂ b)
    (htf : (a₂ - a₁) / min c₁ c₂ < tf)
    (hcond : ∀ t ∈ Set.Ioo ((a₂ - a₁) / min c₁ c₂) tf, ∀ s ∈ Set.Ioo 0 t, ∀ τ ∈ Set.Ioo 0 t,
      ρ - 2 * Real.sqrt g * (Real.sqrt (h s a₁) - Real.sqrt (h τ a₂)) +
        g * (1 / c₁ + 1 / c₂) * (∑' i, (b (β i) - b (α i))) ≤ u s a₁ + u τ a₂) :
    HasDischargeNondegeneracy a₁ a₂ tf q := by
  obtain ⟨hc₁, hc₂, _⟩ := isStronglySubcritical_iff.mp hsub
  have hc₀_pos : 0 < (a₂ - a₁) / min c₁ c₂ := div_pos (sub_pos.mpr hab) (lt_min hc₁ hc₂)
  have htStar : ((a₂ - a₁) / min c₁ c₂ + tf) / 2 ∈ Set.Ioo ((a₂ - a₁) / min c₁ c₂) tf :=
    ⟨by linarith, by linarith⟩
  rw [hasDischargeNondegeneracy_iff]
  refine ⟨ε * (ρ / 2), by positivity, _, ⟨hc₀_pos.trans htStar.1, htStar.2⟩, ?_⟩
  exact subcritical_discharge_lower_bound hab hg hε hρ hsol hζ hq hh_ge hu_c1 hh_c1
    hu_cont hh_cont hb_cont hdb_cont hsub hbounds hdisj hunion htStar (hcond _ htStar)

/-! ### Open-time persistence of uniform positive discharge -/

/-- If a space-time discharge `q` is continuous on `(0, tf) × [a₁, a₂]` and satisfies
`q(tBar, x) ≥ β > 0` across `(a₁, a₂)` at some `tBar ∈ (0, tf)`, then there exists an open time
neighborhood `V ⊆ (0, tf)` of `tBar` on which `q(t, x) ≥ β / 2` holds uniformly across `[a₁, a₂]`
and `(a₁, a₂)`. -/
theorem exists_open_time_neighborhood_positive_discharge
    {a₁ a₂ tf tBar β : ℝ} {q : ℝ → ℝ → ℝ} (hab : a₁ < a₂)
    (hq_cont : ContinuousOn (Function.uncurry q) (Set.Ioo 0 tf ×ˢ Set.Icc a₁ a₂))
    (htBar : tBar ∈ Set.Ioo 0 tf) (hβ : 0 < β) (hq_ge : ∀ x ∈ Set.Ioo a₁ a₂, β ≤ q tBar x) :
    ∃ V : Set ℝ, IsOpen V ∧ tBar ∈ V ∧ V ⊆ Set.Ioo 0 tf ∧
      (∀ t ∈ V, ∀ x ∈ Set.Icc a₁ a₂, β / 2 ≤ q t x) ∧
      (∀ t ∈ V, ∀ x ∈ Set.Ioo a₁ a₂, β / 2 ≤ q t x) := by
  classical
  have hx_cont : ContinuousOn (q tBar) (Set.Icc a₁ a₂) :=
    hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨htBar, hx⟩
  have hq_Icc : ∀ x ∈ Set.Icc a₁ a₂, β ≤ q tBar x := fun x hx ↦ by
    have : (𝓝[Set.Ioo a₁ a₂] x).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hab.ne])
    exact ge_of_tendsto
      ((hx_cont x hx).tendsto.mono_left (nhdsWithin_mono x Set.Ioo_subset_Icc_self))
      (eventually_nhdsWithin_of_forall hq_ge)
  have hloc : ∀ x ∈ Set.Icc a₁ a₂, ∃ U O : Set ℝ, IsOpen U ∧ IsOpen O ∧ tBar ∈ U ∧ x ∈ O ∧
      ∀ t ∈ U ∩ Set.Ioo 0 tf, ∀ y ∈ O ∩ Set.Icc a₁ a₂, β / 2 ≤ q t y := by
    intro x hx
    have hgt : β / 2 < Function.uncurry q (tBar, x) := by
      change β / 2 < q tBar x; linarith [hq_Icc x hx]
    obtain ⟨W, hW_open, hW_mem, hW_sub⟩ := mem_nhdsWithin.mp
      ((hq_cont (tBar, x) ⟨htBar, hx⟩).eventually (Ioi_mem_nhds hgt))
    obtain ⟨U, O, hU_open, hO_open, htU, hxO, hUO_sub⟩ := isOpen_prod_iff.mp hW_open tBar x hW_mem
    refine ⟨U, O, hU_open, hO_open, htU, hxO, fun t ht y hy ↦ ?_⟩
    have hmem : (t, y) ∈ {z : ℝ × ℝ | β / 2 < Function.uncurry q z} :=
      hW_sub ⟨hUO_sub ⟨ht.1, hy.1⟩, ⟨ht.2, hy.2⟩⟩
    exact (show β / 2 < q t y from hmem).le
  let U : ℝ → Set ℝ := fun x ↦ if hx : x ∈ Set.Icc a₁ a₂ then (hloc x hx).choose else Set.univ
  let O : ℝ → Set ℝ := fun x ↦
    if hx : x ∈ Set.Icc a₁ a₂ then (hloc x hx).choose_spec.choose else Set.univ
  have hO_nhds : ∀ x ∈ Set.Icc a₁ a₂, O x ∈ 𝓝 x := fun x hx ↦ by
    simp only [O, dite_eq_left hx]
    exact (hloc x hx).choose_spec.choose_spec.2.1.mem_nhds
      (hloc x hx).choose_spec.choose_spec.2.2.2.1
  obtain ⟨F, hF_sub, hF_cov⟩ := isCompact_Icc.elim_nhds_subcover O hO_nhds
  let V : Set ℝ := Set.Ioo 0 tf ∩ ⋂ x ∈ F, U x
  have hV_open : IsOpen V := isOpen_Ioo.inter (isOpen_biInter_finset fun x hxF ↦ by
    have hx := hF_sub x hxF; simp only [U, dite_eq_left hx]
    exact (hloc x hx).choose_spec.choose_spec.1)
  have htV : tBar ∈ V := ⟨htBar, Set.mem_iInter₂.mpr fun x hxF ↦ by
    have hx := hF_sub x hxF; simp only [U, dite_eq_left hx]
    exact (hloc x hx).choose_spec.choose_spec.2.2.1⟩
  have hV_Icc : ∀ t ∈ V, ∀ y ∈ Set.Icc a₁ a₂, β / 2 ≤ q t y := fun t ht y hy ↦ by
    obtain ⟨x, hxF, hyO⟩ := Set.mem_iUnion₂.mp (hF_cov hy)
    have hx := hF_sub x hxF
    have htU : t ∈ U x := Set.mem_iInter₂.mp ht.2 x hxF
    simp only [U, dite_eq_left hx] at htU; simp only [O, dite_eq_left hx] at hyO
    exact (hloc x hx).choose_spec.choose_spec.2.2.2.2 t ⟨htU, ht.1⟩ y ⟨hyO, hy⟩
  exact ⟨V, hV_open, htV, Set.inter_subset_left, hV_Icc,
    fun t ht y hy ↦ hV_Icc t ht y (Set.Ioo_subset_Icc_self hy)⟩

/-! ### Transcritical upstream-only velocity and discharge lower bounds -/

/-- Shifted-horizon velocity and discharge lower bounds on `(ts, tf) × (a₁, a₂)` under uniform
positivity of the right-going characteristic speed `λ₁ ≥ c₁ > 0` and bounded water depth, expressed
via any countable pairwise-disjoint open-interval partition `(α i, β i)` of
`posSlopeSet a₁ a₂ b`. -/
theorem transcritical_discharge_lower_bound_shifted {ι : Type*} [Countable ι]
    {g ts tf a₁ a₂ c₁ ε ρ t : ℝ} {b : ℝ → ℝ} {ζ u h q : ℝ → ℝ → ℝ} {α β : ι → ℝ}
    (hab : a₁ < a₂) (hg : 0 < g) (hε : 0 < ε) (hρ : 0 < ρ)
    (hsol : IsVelocitySurfaceSolutionOn g ts tf a₁ a₂ b ζ u)
    (hζ : ∀ s y, ζ s y = h s y + b y) (hq : ∀ s y, q s y = h s y * u s y)
    (hh_ge : ∀ s ∈ Set.Ioo ts tf, ∀ y ∈ Set.Ioo a₁ a₂, ε ≤ h s y)
    (hbdd_h : BddAbove ((Function.uncurry h) '' (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂)))
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂))
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂))
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Ioo ts tf ×ˢ Set.Icc a₁ a₂))
    (hh_cont : ContinuousOn (Function.uncurry h) (Set.Ioo ts tf ×ˢ Set.Icc a₁ a₂))
    (hb_cont : ContinuousOn b (Set.Icc a₁ a₂)) (hdb_cont : ContinuousOn (deriv b) (Set.Icc a₁ a₂))
    (hspd : HasRightCharSpeedLowerBoundOn g ts tf a₁ a₂ c₁ u h)
    (hbounds : ∀ i, a₁ ≤ α i ∧ α i ≤ β i ∧ β i ≤ a₂)
    (hdisj : Pairwise (Disjoint on fun i ↦ Set.Ioo (α i) (β i)))
    (hunion : (⋃ i, Set.Ioo (α i) (β i)) = posSlopeSet a₁ a₂ b)
    (ht : t ∈ Set.Ioo (ts + (a₂ - a₁) / c₁) tf)
    (hcond : ∀ s ∈ Set.Ioo ts t,
      ρ - 2 * Real.sqrt g *
        (Real.sqrt (h s a₁) -
          Real.sqrt (sSup ((Function.uncurry h) '' (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂)))) +
        (g / c₁) * (∑' i, (b (β i) - b (α i))) ≤ u s a₁) :
    ∀ x ∈ Set.Ioo a₁ a₂, ρ ≤ u t x ∧ ε * ρ ≤ q t x := by
  have htsum := (posBottomVariation_eq_tsum_of_openInterval_partition hb_cont
    (isVelocitySurfaceSolutionOn_iff.mp hsol).1
    (integrableOn_deriv_posSlopeSet_of_continuousOn hdb_cont) hbounds hdisj hunion).2
  obtain ⟨hc₁, _⟩ := hasRightCharSpeedLowerBoundOn_iff.mp hspd
  have ht_in : t ∈ Set.Ioo ts tf :=
    ⟨lt_of_lt_of_le (lt_add_of_pos_right ts (div_pos (sub_pos.mpr hab) hc₁)) ht.1.le, ht.2⟩
  have hpos : ∀ s ∈ Set.Ioo ts tf, ∀ y ∈ Set.Ioo a₁ a₂, 0 < h s y :=
    fun s hs y hy ↦ lt_of_lt_of_le hε (hh_ge s hs y hy)
  intro x hx
  obtain ⟨τ₁, hτ₁, hR₁⟩ := riemannInvRight_lower_bound hab hg hsol hζ hpos hu_c1 hh_c1
    hu_cont hh_cont hdb_cont hspd ht hx
  rw [riemannInvRight_apply, Real.sqrt_mul hg.le, Real.sqrt_mul hg.le, htsum] at hR₁
  have hsqrt_le : Real.sqrt (h t x) ≤
      Real.sqrt (sSup ((Function.uncurry h) '' (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂))) :=
    Real.sqrt_le_sqrt (le_csSup hbdd_h ⟨(t, x), ⟨ht_in, hx⟩, rfl⟩)
  have hmul_le := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 2 * Real.sqrt g)
  have hc := hcond τ₁ hτ₁
  have hu_ge : ρ ≤ u t x := by linarith
  have hh_tx : ε ≤ h t x := hh_ge t ht_in x hx
  exact ⟨hu_ge, hq t x ▸ mul_le_mul hh_tx hu_ge hρ.le (hε.le.trans hh_tx)⟩

/-- Pointwise discharge lower bound `q(t, x) ≥ ε ρ` on `(0, tf) × (a₁, a₂)` under `λ₁ ≥ c₁ > 0`
and bounded water depth, expressed via any countable pairwise-disjoint open-interval partition
`(α i, β i)` of `posSlopeSet a₁ a₂ b`. -/
theorem transcritical_discharge_lower_bound {ι : Type*} [Countable ι]
    {g a₁ a₂ tf c₁ ε ρ t : ℝ} {b : ℝ → ℝ} {ζ u h q : ℝ → ℝ → ℝ} {α β : ι → ℝ}
    (hab : a₁ < a₂) (hg : 0 < g) (hε : 0 < ε) (hρ : 0 < ρ)
    (hsol : IsVelocitySurfaceSolution g a₁ a₂ tf b ζ u)
    (hζ : ∀ s y, ζ s y = h s y + b y) (hq : ∀ s y, q s y = h s y * u s y)
    (hh_ge : ∀ s ∈ Set.Ioo 0 tf, ∀ y ∈ Set.Ioo a₁ a₂, ε ≤ h s y)
    (hbdd_h : BddAbove ((Function.uncurry h) '' (Set.Ioo 0 tf ×ˢ Set.Ioo a₁ a₂)))
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioo 0 tf ×ˢ Set.Ioo a₁ a₂))
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) (Set.Ioo 0 tf ×ˢ Set.Ioo a₁ a₂))
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Ioo 0 tf ×ˢ Set.Icc a₁ a₂))
    (hh_cont : ContinuousOn (Function.uncurry h) (Set.Ioo 0 tf ×ˢ Set.Icc a₁ a₂))
    (hb_cont : ContinuousOn b (Set.Icc a₁ a₂)) (hdb_cont : ContinuousOn (deriv b) (Set.Icc a₁ a₂))
    (hspd : HasRightCharSpeedLowerBound g a₁ a₂ tf c₁ u h)
    (hbounds : ∀ i, a₁ ≤ α i ∧ α i ≤ β i ∧ β i ≤ a₂)
    (hdisj : Pairwise (Disjoint on fun i ↦ Set.Ioo (α i) (β i)))
    (hunion : (⋃ i, Set.Ioo (α i) (β i)) = posSlopeSet a₁ a₂ b)
    (ht : t ∈ Set.Ioo ((a₂ - a₁) / c₁) tf)
    (hcond : ∀ s ∈ Set.Ioo 0 t,
      ρ - 2 * Real.sqrt g *
        (Real.sqrt (h s a₁) -
          Real.sqrt (sSup ((Function.uncurry h) '' (Set.Ioo 0 tf ×ˢ Set.Ioo a₁ a₂)))) +
        (g / c₁) * (∑' i, (b (β i) - b (α i))) ≤ u s a₁) :
    ∀ x ∈ Set.Ioo a₁ a₂, ε * ρ ≤ q t x := by
  have ht' : t ∈ Set.Ioo (0 + (a₂ - a₁) / c₁) tf := by simpa only [zero_add] using ht
  have hspd' : HasRightCharSpeedLowerBoundOn g 0 tf a₁ a₂ c₁ u h :=
    hasRightCharSpeedLowerBoundOn_iff.mpr (hasRightCharSpeedLowerBound_iff.mp hspd)
  exact fun x hx ↦ (transcritical_discharge_lower_bound_shifted hab hg hε hρ
    (isVelocitySurfaceSolutionOn_zero_iff.mpr hsol) hζ hq hh_ge hbdd_h hu_c1 hh_c1 hu_cont hh_cont
    hb_cont hdb_cont hspd' hbounds hdisj hunion ht' hcond x hx).2

/-- Upstream-only sufficient condition for `HasDischargeNondegeneracy a₁ a₂ tf q` in a
transcritical or subcritical Saint-Venant flow satisfying `λ₁ ≥ c₁ > 0` and
`(a₂ - a₁) / c₁ < tf`. -/
theorem hasDischargeNondegeneracy_of_transcritical {ι : Type*} [Countable ι]
    {g a₁ a₂ tf c₁ ε ρ : ℝ} {b : ℝ → ℝ} {ζ u h q : ℝ → ℝ → ℝ} {α β : ι → ℝ}
    (hab : a₁ < a₂) (hg : 0 < g) (hε : 0 < ε) (hρ : 0 < ρ)
    (hsol : IsVelocitySurfaceSolution g a₁ a₂ tf b ζ u)
    (hζ : ∀ s y, ζ s y = h s y + b y) (hq : ∀ s y, q s y = h s y * u s y)
    (hh_ge : ∀ s ∈ Set.Ioo 0 tf, ∀ y ∈ Set.Ioo a₁ a₂, ε ≤ h s y)
    (hbdd_h : BddAbove ((Function.uncurry h) '' (Set.Ioo 0 tf ×ˢ Set.Ioo a₁ a₂)))
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioo 0 tf ×ˢ Set.Ioo a₁ a₂))
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) (Set.Ioo 0 tf ×ˢ Set.Ioo a₁ a₂))
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Ioo 0 tf ×ˢ Set.Icc a₁ a₂))
    (hh_cont : ContinuousOn (Function.uncurry h) (Set.Ioo 0 tf ×ˢ Set.Icc a₁ a₂))
    (hb_cont : ContinuousOn b (Set.Icc a₁ a₂)) (hdb_cont : ContinuousOn (deriv b) (Set.Icc a₁ a₂))
    (hspd : HasRightCharSpeedLowerBound g a₁ a₂ tf c₁ u h)
    (hbounds : ∀ i, a₁ ≤ α i ∧ α i ≤ β i ∧ β i ≤ a₂)
    (hdisj : Pairwise (Disjoint on fun i ↦ Set.Ioo (α i) (β i)))
    (hunion : (⋃ i, Set.Ioo (α i) (β i)) = posSlopeSet a₁ a₂ b)
    (htf : (a₂ - a₁) / c₁ < tf)
    (hcond : ∀ t ∈ Set.Ioo ((a₂ - a₁) / c₁) tf, ∀ s ∈ Set.Ioo 0 t,
      ρ - 2 * Real.sqrt g *
        (Real.sqrt (h s a₁) -
          Real.sqrt (sSup ((Function.uncurry h) '' (Set.Ioo 0 tf ×ˢ Set.Ioo a₁ a₂)))) +
        (g / c₁) * (∑' i, (b (β i) - b (α i))) ≤ u s a₁) :
    HasDischargeNondegeneracy a₁ a₂ tf q := by
  obtain ⟨hc₁, _⟩ := hasRightCharSpeedLowerBound_iff.mp hspd
  have hc₁_pos : 0 < (a₂ - a₁) / c₁ := div_pos (sub_pos.mpr hab) hc₁
  have htStar : ((a₂ - a₁) / c₁ + tf) / 2 ∈ Set.Ioo ((a₂ - a₁) / c₁) tf :=
    ⟨by linarith, by linarith⟩
  rw [hasDischargeNondegeneracy_iff]
  refine ⟨ε * ρ, by positivity, _, ⟨hc₁_pos.trans htStar.1, htStar.2⟩, ?_⟩
  exact transcritical_discharge_lower_bound hab hg hε hρ hsol hζ hq hh_ge hbdd_h hu_c1 hh_c1
    hu_cont hh_cont hb_cont hdb_cont hspd hbounds hdisj hunion htStar (hcond _ htStar)

/-! ### Counterexamples for unconstrained consecutive critical-point indexing -/

/-- On `I = (0, 1)`, the smooth tilted bed `b(x) = x` has `posSlopeSet 0 1 b = (0, 1)`, yet admits
no sequence `γ : ℕ → ℝ` of critical points `b'(γ i) = 0` partitioning `posSlopeSet 0 1 b`. -/
theorem impossibility_critical_partition_tilted_bed :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ x) ∧
      posSlopeSet 0 1 (fun x : ℝ ↦ x) = Set.Ioo 0 1 ∧
      ¬ ∃ γ : ℕ → ℝ, (∀ i, deriv (fun x : ℝ ↦ x) (γ i) = 0) ∧
        (⋃ i, Set.Ioo (γ i) (γ (i + 1))) = posSlopeSet 0 1 (fun x : ℝ ↦ x) := by
  refine ⟨contDiff_id, by ext x; simp [mem_posSlopeSet_iff], ?_⟩
  rintro ⟨γ, hγ, _⟩
  have h1 : deriv (fun x : ℝ ↦ x) (γ 0) = 1 := (hasDerivAt_id (γ 0)).deriv
  linarith [hγ 0]

private def cePsi (x : ℝ) : ℝ :=
  if x ≤ 1 then 0 else if x < 3 then (1 - Real.cos (Real.pi * (x - 1) / 2)) / 2 else 1

private def cePsiDeriv (x : ℝ) : ℝ :=
  if x ≤ 1 then 0 else if x < 3 then (Real.pi / 4) * Real.sin (Real.pi * (x - 1) / 2) else 0

private lemma hasDerivAt_cePsi_mid (x : ℝ) :
    HasDerivAt (fun y ↦ (1 - Real.cos (Real.pi * (y - 1) / 2)) / 2)
      ((Real.pi / 4) * Real.sin (Real.pi * (x - 1) / 2)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * (y - 1) / 2) (Real.pi / 2) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    simpa only [mul_one] using (h1.const_mul Real.pi).div_const 2
  have hsub : HasDerivAt (fun y ↦ 1 - Real.cos (Real.pi * (y - 1) / 2))
      (0 - (-Real.sin (Real.pi * (x - 1) / 2) * (Real.pi / 2))) x :=
    (hasDerivAt_const x (1 : ℝ)).sub hlin.cos
  convert hsub.div_const 2 using 1; ring

private lemma hasDerivAt_cePsi (x : ℝ) : HasDerivAt cePsi (cePsiDeriv x) x := by
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · rw [show cePsiDeriv x = 0 by simp [cePsiDeriv, hx1.le]]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx1] with y hy; simp [cePsi, hy.le]
  · rw [show cePsiDeriv 1 = 0 by simp [cePsiDeriv], ← hasDerivWithinAt_univ,
      ← Set.Iic_union_Ici (a := (1 : ℝ))]
    refine HasDerivWithinAt.union
      ((hasDerivWithinAt_const 1 (Set.Iic 1) (0 : ℝ)).congr
        (fun y (hy : y ≤ 1) ↦ by simp [cePsi, hy]) (by simp [cePsi])) ?_
    have hmid : HasDerivWithinAt (fun y ↦ (1 - Real.cos (Real.pi * (y - 1) / 2)) / 2)
        0 (Set.Ici 1) 1 := by
      simpa [sub_self, Real.sin_zero] using (hasDerivAt_cePsi_mid 1).hasDerivWithinAt
    refine hmid.congr_of_eventuallyEq ?_ (by simp [cePsi])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 3)),
      self_mem_nhdsWithin] with y (hy3 : y < 3) (hy1 : 1 ≤ y)
    rcases eq_or_lt_of_le hy1 with rfl | hgt
    · simp [cePsi]
    · simp [cePsi, not_le.mpr hgt, hy3]
  · rcases lt_trichotomy x 3 with hx3 | rfl | hx3
    · rw [show cePsiDeriv x = (Real.pi / 4) * Real.sin (Real.pi * (x - 1) / 2) by
        simp [cePsiDeriv, not_le.mpr hx1, hx3]]
      refine (hasDerivAt_cePsi_mid x).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx1 hx3] with y hy; simp [cePsi, not_le.mpr hy.1, hy.2]
    · rw [show cePsiDeriv 3 = 0 by simp [cePsiDeriv], ← hasDerivWithinAt_univ,
        ← Set.Iic_union_Ici (a := (3 : ℝ))]
      have harg : Real.pi * ((3 : ℝ) - 1) / 2 = Real.pi := by ring
      have h3 : cePsi 3 = (1 - Real.cos (Real.pi * ((3 : ℝ) - 1) / 2)) / 2 := by
        simp [cePsi, harg, Real.cos_pi]
      refine HasDerivWithinAt.union ?_ ?_
      · have hmid : HasDerivWithinAt (fun y ↦ (1 - Real.cos (Real.pi * (y - 1) / 2)) / 2)
            0 (Set.Iic 3) 3 := by
          simpa [harg, Real.sin_pi] using (hasDerivAt_cePsi_mid 3).hasDerivWithinAt
        refine hmid.congr_of_eventuallyEq ?_ h3
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 3)),
          self_mem_nhdsWithin] with y (hy1 : 1 < y) (hy3 : y ≤ 3)
        rcases eq_or_lt_of_le hy3 with rfl | hlt
        · exact h3
        · simp [cePsi, not_le.mpr hy1, hlt]
      · refine (hasDerivWithinAt_const 3 (Set.Ici 3) (1 : ℝ)).congr
          (fun y (hy : 3 ≤ y) ↦ ?_) (by simp [cePsi])
        simp [cePsi, not_le.mpr (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hy), not_lt.mpr hy]
    · rw [show cePsiDeriv x = 0 by
        simp [cePsiDeriv, not_le.mpr (lt_trans (by norm_num : (1 : ℝ) < 3) hx3), not_lt.mpr hx3.le]]
      refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx3] with y (hy : 3 < y)
      simp [cePsi, not_le.mpr (lt_trans (by norm_num : (1 : ℝ) < 3) hy), not_lt.mpr hy.le]

private lemma continuous_cePsiDeriv : Continuous cePsiDeriv := by
  have heq : cePsiDeriv = fun x ↦ if x ≤ 1 then 0 else
      if x ≤ 3 then (Real.pi / 4) * Real.sin (Real.pi * (x - 1) / 2) else 0 := by
    ext x; by_cases hx1 : x ≤ 1
    · simp [cePsiDeriv, hx1]
    · rcases lt_trichotomy x 3 with hx3 | rfl | hx3
      · simp [cePsiDeriv, hx1, hx3, hx3.le]
      · have harg : Real.pi * ((3 : ℝ) - 1) / 2 = Real.pi := by ring
        simp [cePsiDeriv, hx1, harg, Real.sin_pi]
      · simp [cePsiDeriv, hx1, not_lt.mpr hx3.le, not_le.mpr hx3]
  rw [heq]
  have hinner : Continuous (fun x : ℝ ↦
      if x ≤ 3 then (Real.pi / 4) * Real.sin (Real.pi * (x - 1) / 2) else 0) := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
    rintro x rfl
    have harg : Real.pi * ((3 : ℝ) - 1) / 2 = Real.pi := by ring
    simp [harg, Real.sin_pi]
  refine Continuous.if_le continuous_const hinner continuous_id continuous_const ?_
  rintro x rfl; simp

private lemma contDiff_cePsi : ContDiff ℝ 1 cePsi := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_cePsi x).differentiableAt, ?_⟩
  rw [show deriv cePsi = cePsiDeriv from funext fun x ↦ (hasDerivAt_cePsi x).deriv]
  exact continuous_cePsiDeriv

private lemma cePsi_bounds (x : ℝ) : 0 ≤ cePsi x ∧ cePsi x ≤ 1 := by
  unfold cePsi; split_ifs with hx1 hx3
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨by linarith [Real.cos_le_one (Real.pi * (x - 1) / 2)],
      by linarith [Real.neg_one_le_cos (Real.pi * (x - 1) / 2)]⟩
  · exact ⟨zero_le_one, le_rfl⟩

private lemma cePsiDeriv_pos_iff (x : ℝ) : 0 < cePsiDeriv x ↔ x ∈ Set.Ioo 1 3 := by
  refine ⟨fun hpos ↦ ?_, fun hx ↦ ?_⟩
  · unfold cePsiDeriv at hpos; split_ifs at hpos with hx1 hx3
    · exact False.elim (lt_irrefl 0 hpos)
    · exact ⟨not_le.mp hx1, hx3⟩
    · exact False.elim (lt_irrefl 0 hpos)
  · have hpos_arg : 0 < Real.pi * (x - 1) / 2 := by
      have : 0 < x - 1 := sub_pos.mpr hx.1; positivity
    have hlt_pi : Real.pi * (x - 1) / 2 < Real.pi := by
      have h1 : x - 1 < 2 := by linarith [hx.2]
      calc Real.pi * (x - 1) / 2 < Real.pi * 2 / 2 :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1 Real.pi_pos) zero_lt_two
        _ = Real.pi := by ring
    simp only [cePsiDeriv, not_le.mpr hx.1, hx.2, ↓reduceIte]
    exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi hpos_arg hlt_pi)

private def ceDepth0 (x : ℝ) : ℝ := 4 - 3 * cePsi x
private def ceVel0 (x : ℝ) : ℝ := (1 / 2) / ceDepth0 x
private def ceSurface0 (x : ℝ) : ℝ := 5 - 1 / (8 * ceDepth0 x ^ 2)
private def ceBed (x : ℝ) : ℝ := ceSurface0 x - ceDepth0 x

private lemma ceDepth0_bounds (x : ℝ) : 1 ≤ ceDepth0 x ∧ ceDepth0 x ≤ 4 := by
  obtain ⟨h0, h1⟩ := cePsi_bounds x; unfold ceDepth0; exact ⟨by linarith, by linarith⟩

private lemma ceDepth0_pos (x : ℝ) : 0 < ceDepth0 x :=
  lt_of_lt_of_le zero_lt_one (ceDepth0_bounds x).1

private lemma hasDerivAt_ceDepth0 (x : ℝ) : HasDerivAt ceDepth0 (-3 * cePsiDeriv x) x := by
  unfold ceDepth0
  convert (hasDerivAt_const x (4 : ℝ)).sub ((hasDerivAt_cePsi x).const_mul 3) using 1; ring

private lemma hasDerivAt_ceVel0 (x : ℝ) :
    HasDerivAt ceVel0 (-(-3 * cePsiDeriv x) / (2 * ceDepth0 x ^ 2)) x := by
  unfold ceVel0; have hne : ceDepth0 x ≠ 0 := (ceDepth0_pos x).ne'
  convert (hasDerivAt_const x (1 / 2 : ℝ)).div (hasDerivAt_ceDepth0 x) hne using 1
  field_simp; ring

private lemma hasDerivAt_ceSurface0 (x : ℝ) :
    HasDerivAt ceSurface0 ((-3 * cePsiDeriv x) / (4 * ceDepth0 x ^ 3)) x := by
  unfold ceSurface0; have hne : ceDepth0 x ≠ 0 := (ceDepth0_pos x).ne'
  have hsq : HasDerivAt (fun y ↦ ceDepth0 y ^ 2)
      ((2 : ℕ) * ceDepth0 x ^ (2 - 1) * (-3 * cePsiDeriv x)) x := (hasDerivAt_ceDepth0 x).pow 2
  have h8sq : HasDerivAt (fun y ↦ 8 * ceDepth0 y ^ 2)
      (8 * ((2 : ℕ) * ceDepth0 x ^ (2 - 1) * (-3 * cePsiDeriv x))) x := hsq.const_mul 8
  have hdiv : HasDerivAt (fun y ↦ 1 / (8 * ceDepth0 y ^ 2))
      ((0 * (8 * ceDepth0 x ^ 2) -
        1 * (8 * ((2 : ℕ) * ceDepth0 x ^ (2 - 1) * (-3 * cePsiDeriv x)))) /
        (8 * ceDepth0 x ^ 2) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div h8sq (by positivity)
  convert (hasDerivAt_const x (5 : ℝ)).sub hdiv using 1; push_cast; field_simp; ring

private lemma hasDerivAt_ceBed (x : ℝ) :
    HasDerivAt ceBed (3 * cePsiDeriv x * (1 - 1 / (4 * ceDepth0 x ^ 3))) x := by
  unfold ceBed; have hne : ceDepth0 x ≠ 0 := (ceDepth0_pos x).ne'
  convert (hasDerivAt_ceSurface0 x).sub (hasDerivAt_ceDepth0 x) using 1; field_simp; ring

private def ceGamma : ℕ → ℝ | 0 => 1 | 1 => 3 | _ + 2 => 1

/-- Genuine `C¹` steady strongly subcritical Saint-Venant flow on `I = (0, 4)`, `tf = 10`, `g = 1`
demonstrating that if the bed-variation series is indexed by an unconstrained sequence `γ : ℕ → ℝ`
of interior critical points `b'(γ i) = 0` with `⋃ i, (γ i, γ (i + 1)) = posSlopeSet 0 4 b`, the
telescoping sum `∑' i, (b (γ (i + 1)) - b (γ i))` can vanish even when `b` increases strictly on
`(1, 3)`, causing the subcritical lower bound `q(t, x) ≥ ε (ρ / 2)` to fail. -/
theorem counterexample_subcritical_unconstrained_consecutive_gamma :
    ∃ (b : ℝ → ℝ) (ζ u h q : ℝ → ℝ → ℝ) (γ : ℕ → ℝ),
      ContDiff ℝ 1 b ∧
      (∀ t x, ζ t x = h t x + b x) ∧ (∀ t x, q t x = h t x * u t x) ∧
      ContDiff ℝ 1 (Function.uncurry u) ∧ ContDiff ℝ 1 (Function.uncurry h) ∧
      IsVelocitySurfaceSolution 1 0 4 10 b ζ u ∧
      (∀ t ∈ Set.Ioo 0 10, ∀ x ∈ Set.Ioo 0 4, 1 ≤ h t x) ∧
      IsStronglySubcritical 1 0 4 10 1 (1 / 2) u h ∧
      posSlopeSet 0 4 b = Set.Ioo 1 3 ∧
      (∀ i, γ i ∈ Set.Ioo 0 4 ∧ deriv b (γ i) = 0) ∧
      (⋃ i, Set.Ioo (γ i) (γ (i + 1))) = posSlopeSet 0 4 b ∧
      Summable (fun i ↦ b (γ (i + 1)) - b (γ i)) ∧
      (∑' i, (b (γ (i + 1)) - b (γ i))) = 0 ∧
      (∀ t ∈ Set.Ioo ((4 - 0) / min 1 (1 / 2)) 10, ∀ s ∈ Set.Ioo 0 t, ∀ τ ∈ Set.Ioo 0 t,
        2 - 2 * Real.sqrt 1 * (Real.sqrt (h s 0) - Real.sqrt (h τ 4)) +
          1 * (1 / 1 + 1 / (1 / 2)) * (∑' i, (b (γ (i + 1)) - b (γ i))) ≤ u s 0 + u τ 4) ∧
      (9 : ℝ) ∈ Set.Ioo ((4 - 0) / min 1 (1 / 2)) 10 ∧
      (2 : ℝ) ∈ Set.Ioo 0 4 ∧
      q 9 2 < 1 * (2 / 2) := by
  let h : ℝ → ℝ → ℝ := fun _ x ↦ ceDepth0 x
  let u : ℝ → ℝ → ℝ := fun _ x ↦ ceVel0 x
  let ζ : ℝ → ℝ → ℝ := fun _ x ↦ ceSurface0 x
  let q : ℝ → ℝ → ℝ := fun t x ↦ h t x * u t x
  have hdepth_c1 : ContDiff ℝ 1 ceDepth0 := contDiff_const.sub (contDiff_const.mul contDiff_cePsi)
  have hvel_c1 : ContDiff ℝ 1 ceVel0 := contDiff_const.div hdepth_c1 fun x ↦ (ceDepth0_pos x).ne'
  have hbed_c1 : ContDiff ℝ 1 ceBed := (contDiff_const.sub
    (contDiff_const.div (contDiff_const.mul (hdepth_c1.pow 2)) fun x ↦ by
      have := ceDepth0_pos x; positivity)).sub hdepth_c1
  have hu_c1 : ContDiff ℝ 1 (Function.uncurry u) := hvel_c1.comp contDiff_snd
  have hh_c1 : ContDiff ℝ 1 (Function.uncurry h) := hdepth_c1.comp contDiff_snd
  have hsol : IsVelocitySurfaceSolution 1 0 4 10 ceBed ζ u := by
    rw [isVelocitySurfaceSolution_iff]
    refine ⟨fun x _ ↦ (hasDerivAt_ceBed x).differentiableAt, fun _ _ x _ ↦
      ⟨differentiableAt_const _, (hasDerivAt_ceSurface0 x).differentiableAt,
        differentiableAt_const _, (hasDerivAt_ceVel0 x).differentiableAt⟩, ?_, ?_⟩
    · intro t _ x _
      have hflux : (fun y ↦ (ζ t y - ceBed y) * u t y) = fun _ ↦ (1 / 2 : ℝ) := by
        ext y; simp only [ζ, u, ceBed, ceVel0]
        have hne : ceDepth0 y ≠ 0 := (ceDepth0_pos y).ne'; field_simp; ring
      rw [partialT_apply, hflux, deriv_const, deriv_const, add_zero]
    · intro t _ x _
      rw [partialT_apply, partialX_apply, partialX_apply, deriv_const,
        (hasDerivAt_ceVel0 x).deriv, (hasDerivAt_ceSurface0 x).deriv]
      simp only [u, ceVel0]
      have hne : ceDepth0 x ≠ 0 := (ceDepth0_pos x).ne'; field_simp; ring
  have hsub : IsStronglySubcritical 1 0 4 10 1 (1 / 2) u h := by
    rw [isStronglySubcritical_iff]
    refine ⟨zero_lt_one, by norm_num, fun t _ x _ ↦ ?_⟩
    have hh1 : 1 ≤ ceDepth0 x := (ceDepth0_bounds x).1
    have hsqrt1 : 1 ≤ Real.sqrt (ceDepth0 x) := by simpa using Real.sqrt_le_sqrt hh1
    refine ⟨?_, ?_⟩
    · rw [charSpeedRight_apply]; simp only [u, h, ceVel0, one_mul]
      have : 0 ≤ (1 / 2 : ℝ) / ceDepth0 x := div_nonneg (by norm_num) (by linarith)
      linarith
    · rw [charSpeedLeft_apply]; simp only [u, h, ceVel0, one_mul]
      have : (1 / 2 : ℝ) / ceDepth0 x ≤ 1 / 2 := div_le_self (by norm_num) hh1
      linarith
  have hfactor_pos : ∀ x, 0 < 1 - 1 / (4 * ceDepth0 x ^ 3) := fun x ↦ by
    have hpow : 1 ≤ ceDepth0 x ^ 3 := one_le_pow₀ (ceDepth0_bounds x).1
    have hdiv : 1 / (4 * ceDepth0 x ^ 3) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    linarith
  have hpos_slope : posSlopeSet 0 4 ceBed = Set.Ioo 1 3 := by
    ext x; rw [mem_posSlopeSet_iff, (hasDerivAt_ceBed x).deriv]
    refine ⟨fun ⟨_, hbpos⟩ ↦ ?_, fun hx ↦ ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩⟩
    · have hpsi_pos : 0 < 3 * cePsiDeriv x := pos_of_mul_pos_left hbpos (hfactor_pos x).le
      exact (cePsiDeriv_pos_iff x).mp (by linarith)
    · have hpsi_pos : 0 < cePsiDeriv x := (cePsiDeriv_pos_iff x).mpr hx
      exact mul_pos (by linarith) (hfactor_pos x)
  have hgamma_crit : ∀ i, ceGamma i ∈ Set.Ioo 0 4 ∧ deriv ceBed (ceGamma i) = 0 := fun i ↦ by
    have hval : ceGamma i = 1 ∨ ceGamma i = 3 := by rcases i with _ | _ | _ <;> simp [ceGamma]
    rcases hval with heq | heq
    · rw [heq, (hasDerivAt_ceBed 1).deriv]; exact ⟨by norm_num, by simp [cePsiDeriv]⟩
    · rw [heq, (hasDerivAt_ceBed 3).deriv]; exact ⟨by norm_num, by simp [cePsiDeriv]⟩
  have hgamma_union : (⋃ i, Set.Ioo (ceGamma i) (ceGamma (i + 1))) = posSlopeSet 0 4 ceBed := by
    rw [hpos_slope]; ext x; rw [Set.mem_iUnion]
    refine ⟨?_, fun hx ↦ ⟨0, by simpa [ceGamma] using hx⟩⟩
    rintro ⟨i, hxi⟩; rcases i with _ | _ | _
    · simpa [ceGamma] using hxi
    · simp only [ceGamma] at hxi; linarith [hxi.1, hxi.2]
    · simp only [ceGamma, Set.Ioo_self] at hxi; exact False.elim hxi
  have htail : ∀ i ∉ ({0, 1} : Finset ℕ), ceBed (ceGamma (i + 1)) - ceBed (ceGamma i) = 0 := by
    intro i hi; rcases i with _ | _ | _ <;> simp [ceGamma] at hi ⊢
  have hsumm : Summable (fun i ↦ ceBed (ceGamma (i + 1)) - ceBed (ceGamma i)) :=
    summable_of_ne_finset_zero htail
  have htsum : (∑' i, (ceBed (ceGamma (i + 1)) - ceBed (ceGamma i))) = 0 := by
    rw [tsum_eq_sum htail]; simp [ceGamma]; ring
  have hcond : ∀ t ∈ Set.Ioo ((4 - 0) / min 1 (1 / 2 : ℝ)) 10, ∀ s ∈ Set.Ioo 0 t,
      ∀ τ ∈ Set.Ioo 0 t,
      2 - 2 * Real.sqrt 1 * (Real.sqrt (h s 0) - Real.sqrt (h τ 4)) +
        1 * (1 / 1 + 1 / (1 / 2)) * (∑' i, (ceBed (ceGamma (i + 1)) - ceBed (ceGamma i))) ≤
        u s 0 + u τ 4 := by
    intro _ _ s _ τ _
    have hh0 : h s 0 = 4 := by norm_num [h, ceDepth0, cePsi]
    have hh4 : h τ 4 = 1 := by norm_num [h, ceDepth0, cePsi]
    have hu0 : u s 0 = 1 / 8 := by norm_num [u, ceVel0, ceDepth0, cePsi]
    have hu4 : u τ 4 = 1 / 2 := by norm_num [u, ceVel0, ceDepth0, cePsi]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [htsum, hh0, hh4, hu0, hu4, hsqrt4, Real.sqrt_one]; norm_num
  have hq92 : q 9 2 < 1 * (2 / 2) := by
    have hne : ceDepth0 2 ≠ 0 := (ceDepth0_pos 2).ne'
    have hq_val : q 9 2 = 1 / 2 := by simp only [q, h, u, ceVel0]; field_simp
    rw [hq_val]; norm_num
  refine ⟨ceBed, ζ, u, h, q, ceGamma, hbed_c1, fun _ _ ↦ by simp [ζ, h, ceBed],
    fun _ _ ↦ rfl, hu_c1, hh_c1, hsol, fun _ _ x _ ↦ (ceDepth0_bounds x).1, hsub, hpos_slope,
    hgamma_crit, hgamma_union, hsumm, htsum, hcond, ?_, by norm_num, hq92⟩
  rw [min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)]; norm_num

end Papers.arxiv_2510_03505
