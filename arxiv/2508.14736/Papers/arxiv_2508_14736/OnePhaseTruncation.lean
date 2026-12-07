module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damião J. Araújo, Aelson Sobral, Eduardo V.
   Teixeira, José Miguel Urbano, "Borderline regularity in singular free boundary problems",
   arXiv:2508.14736, https://arxiv.org/abs/2508.14736, DOI:
   https://doi.org/10.1080/03605302.2026.2704981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Sobolev.W1p.ChainRule
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
public import Papers.arxiv_2508_14736.EnergySetup

import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2508_14736.AffineTranslation
import Papers.arxiv_2508_14736.TwoPhaseHolder

/-!
# One-Phase Stampacchia Truncation, Potential Clamping, and Free-Boundary Setup

This module develops the variational truncation and pointwise free-boundary infrastructure for the
one-phase regularity theory (Sections 4 and 5, including Remark 4.2) of *Borderline regularity in
singular free boundary problems* (`arXiv:2508.14736v1`, `ASTU4-FINAL.tex`), under standard Lean
axioms.

1. **Potential shift invariance**: subtracting any measurable bounded spatial offset `c(x)` (and
   in particular any constant `c₀`) from `σ(x, t)` shifts `dirichletPotentialEnergy` by an
   independent constant on finite-measure open sets and preserves global and local energy
   minimizers (`isEnergyMinimizer_sub_const_iff`, `isLocalEnergyMinimizer_sub_const_iff`).
2. **Unit-interval Stampacchia truncation (`clampUnitW1p`)**: for any `w ∈ W^{1,2}(Ω)`, clamping
   to `[0, 1]` via `w⁺ - (w - 1)⁺` gives `max 0 (min 1 w)` almost everywhere, does not increase
   `‖∇w‖²`, preserves the `W^{1,2}_0(Ω)` boundary class of any datum `u` with `0 ≤ u ≤ 1` a.e.,
   and shows that any normalized minimizer `0 ≤ u ≤ 1` of `σ(x, t)` also minimizes the clamped
   zero-shifted potential `σ(x, max 0 (min 1 t)) - σ(x, 0)`
   (`isLocalEnergyMinimizer_clampUnit_autonomous`).
3. **Pointwise representative bounds and Remark 4.2**: interior continuity transfers a.e. bounds
   on `u` to everywhere bounds on `preciseRepresentative volume (W1p.value u)` over `Ω`, forces
   `uRep(x₀) = 0` along `Ω ∩ ∂{uRep > 0}`, identifies `∂[uRep⁻¹(ℝ \ {0})] ∩ Ω = ∂{uRep > 0} ∩ Ω`
   when `uRep ≥ 0` on `Ω`, and exhibits an explicit nonnegative affine harmonic minimizer with
   singular set `𝒮 = {0, 1 / 2}` where `∂[uRep⁻¹(ℝ \ 𝒮)] ∩ B_1(0) ≠ ∂{uRep > 0} ∩ B_1(0)`.

## Main declarations

* `Papers.«arxiv-2508.14736».dirichletPotentialEnergy_sub_spatial`,
  `Papers.«arxiv-2508.14736».isEnergyMinimizer_sub_spatial_iff`,
  `Papers.«arxiv-2508.14736».isLocalEnergyMinimizer_sub_spatial_iff`,
  `Papers.«arxiv-2508.14736».isEnergyMinimizer_sub_const_iff`,
  `Papers.«arxiv-2508.14736».isLocalEnergyMinimizer_sub_const_iff`: invariance of global and local
  energy minimizers under measurable bounded spatial shifts and constant potential shifts.
* `Papers.«arxiv-2508.14736».clampUnitW1p`,
  `Papers.«arxiv-2508.14736».clampUnitW1p_def`,
  `Papers.«arxiv-2508.14736».value_clampUnitW1p_ae`,
  `Papers.«arxiv-2508.14736».norm_gradient_clampUnitW1p_sq_le_ae`,
  `Papers.«arxiv-2508.14736».clampUnitW1p_sub_mem_w1p0Submodule_of_ae_mem_Icc`: unit-interval
  Stampacchia truncation in `W^{1,2}(Ω)` and `W^{1,2}_0(Ω)` trace preservation.
* `Papers.«arxiv-2508.14736».isEnergyMinimizer_clampUnit_of_ae_mem_Icc`,
  `Papers.«arxiv-2508.14736».isLocalEnergyMinimizer_clampUnit_of_ae_mem_Icc`,
  `Papers.«arxiv-2508.14736».isLocalEnergyMinimizer_clampUnit_autonomous`: variational reduction
  to the clamped potential `σ(x, max 0 (min 1 t)) - σ(x, 0)` for `0 ≤ u ≤ 1` minimizers.
* `Papers.«arxiv-2508.14736».preciseRepresentative_nonneg_of_ae_nonneg`,
  `Papers.«arxiv-2508.14736».preciseRepresentative_le_of_ae_le`,
  `Papers.«arxiv-2508.14736».preciseRepresentative_abs_le_of_ae_abs_le`,
  `Papers.«arxiv-2508.14736».preciseRepresentative_eq_zero_of_mem_frontier_pos`,
  `Papers.«arxiv-2508.14736».preciseRepresentative_eq_zero_of_mem_frontier_inter_pos`: pointwise
  bounds and vanishing along the one-phase free boundary `Ω ∩ ∂{uRep > 0}`.
* `Papers.«arxiv-2508.14736».freeBoundary_eq_frontier_pos_of_nonneg`,
  `Papers.«arxiv-2508.14736».exists_nonneg_minimizer_freeBoundary_ne_frontier_pos`: Remark 4.2
  identification for `𝒮 = {0}` and non-coincidence witness for `𝒮 = {0, 1 / 2}`.

## Source correspondence

* `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`), Section 4
  (`lines 516–577`) and Section 5 (`lines 595–719`): normalized one-phase potential clamping and
  pointwise vanishing `u(x₀) = 0` at `x₀ ∈ ∂{u > 0} ∩ Ω`.
* `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`), Section 4, Remark 4.2
  (`lines 583–589`): `freeBoundary_eq_frontier_pos_of_nonneg` and
  `exists_nonneg_minimizer_freeBoundary_ne_frontier_pos`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.MeasureTheory
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Potential Spatial-Shift and Constant-Shift Invariance -/

section PotentialShift

variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

/-- Subtracting a measurable bounded spatial function `c(x)` from a jointly measurable bounded
potential shifts `dirichletPotentialEnergy` on a finite-measure open set `Ω` by `- ∫_Ω c`. -/
theorem dirichletPotentialEnergy_sub_spatial {Omega : Opens Euc}
    (hΩ : volume (Omega : Set Euc) ≠ ⊤)
    {σ : Euc → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    {c : Euc → ℝ} {M_c : ℝ} (hc_meas : Measurable c) (hc_bdd : ∀ x, |c x| ≤ M_c)
    (v : W1p volume Omega 2) :
    dirichletPotentialEnergy (fun x t ↦ σ x t - c x) v =
      dirichletPotentialEnergy σ v - ∫ x in (Omega : Set Euc), c x := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set Euc)) := isFiniteMeasure_restrict.2 hΩ
  have hpot : IntegrableOn (fun x ↦ σ x (W1p.value v x)) (Omega : Set Euc) volume :=
    integrableOn_potential_of_bound hσ_meas hσ_bdd hΩ v
  have hc_int : IntegrableOn c (Omega : Set Euc) volume := by
    refine (integrable_const M_c).mono' hc_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hc_bdd x
  rw [dirichletPotentialEnergy_eq_add (hpot.sub hc_int), dirichletPotentialEnergy_eq_add hpot,
    integral_sub hpot hc_int, add_sub_assoc]

/-- Subtracting a measurable bounded spatial offset `c(x)` from the potential preserves global
energy minimizers on any open set of finite Lebesgue measure. -/
theorem isEnergyMinimizer_sub_spatial_iff {Omega : Opens Euc}
    (hΩ : volume (Omega : Set Euc) ≠ ⊤)
    {σ : Euc → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    {c : Euc → ℝ} {M_c : ℝ} (hc_meas : Measurable c) (hc_bdd : ∀ x, |c x| ≤ M_c)
    (u : W1p volume Omega 2) :
    IsEnergyMinimizer (fun x t ↦ σ x t - c x) u ↔ IsEnergyMinimizer σ u := by
  rw [isEnergyMinimizer_iff, isEnergyMinimizer_iff]
  refine forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  rw [dirichletPotentialEnergy_sub_spatial hΩ hσ_meas hσ_bdd hc_meas hc_bdd u,
    dirichletPotentialEnergy_sub_spatial hΩ hσ_meas hσ_bdd hc_meas hc_bdd v,
    sub_le_sub_iff_right]

/-- Subtracting a measurable bounded spatial offset `c(x)` from the potential preserves local
energy minimizers on any open set of finite Lebesgue measure. -/
theorem isLocalEnergyMinimizer_sub_spatial_iff {Omega : Opens Euc}
    (hΩ : volume (Omega : Set Euc) ≠ ⊤)
    {σ : Euc → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    {c : Euc → ℝ} {M_c : ℝ} (hc_meas : Measurable c) (hc_bdd : ∀ x, |c x| ≤ M_c)
    (u : W1p volume Omega 2) :
    IsLocalEnergyMinimizer (fun x t ↦ σ x t - c x) u ↔ IsLocalEnergyMinimizer σ u := by
  rw [isLocalEnergyMinimizer_iff, isLocalEnergyMinimizer_iff]
  refine forall₂_congr fun U hU ↦ ?_
  have hU_vol : volume (U : Set Euc) ≠ ⊤ :=
    ne_top_of_le_ne_top hΩ (measure_mono (SetLike.coe_subset_coe.2 hU))
  exact isEnergyMinimizer_sub_spatial_iff hU_vol hσ_meas hσ_bdd hc_meas hc_bdd
    (W1p.restrictL hU u)

/-- Subtracting a constant `c₀` from a jointly measurable bounded potential preserves global
energy minimizers on any open set of finite Lebesgue measure. -/
theorem isEnergyMinimizer_sub_const_iff {Omega : Opens Euc}
    (hΩ : volume (Omega : Set Euc) ≠ ⊤)
    {σ : Euc → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    (c₀ : ℝ) (u : W1p volume Omega 2) :
    IsEnergyMinimizer (fun x t ↦ σ x t - c₀) u ↔ IsEnergyMinimizer σ u :=
  isEnergyMinimizer_sub_spatial_iff hΩ hσ_meas hσ_bdd measurable_const (fun _ ↦ le_rfl) u

/-- Subtracting a constant `c₀` from a jointly measurable bounded potential preserves local
energy minimizers on any open set of finite Lebesgue measure. -/
theorem isLocalEnergyMinimizer_sub_const_iff {Omega : Opens Euc}
    (hΩ : volume (Omega : Set Euc) ≠ ⊤)
    {σ : Euc → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    (c₀ : ℝ) (u : W1p volume Omega 2) :
    IsLocalEnergyMinimizer (fun x t ↦ σ x t - c₀) u ↔ IsLocalEnergyMinimizer σ u :=
  isLocalEnergyMinimizer_sub_spatial_iff hΩ hσ_meas hσ_bdd measurable_const (fun _ ↦ le_rfl) u

end PotentialShift

/-! ### 2. Unit-Interval Stampacchia Truncation `clampUnitW1p` and Variational Reduction -/

section ClampUnit

variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

private theorem max_zero_sub_max_sub_one (t : ℝ) :
    max t 0 - max (t - 1) 0 = max 0 (min 1 t) := by
  rcases le_total t 0 with ht0 | ht0
  · rw [max_eq_right ht0, max_eq_right (by linarith), sub_zero,
      min_eq_right (ht0.trans zero_le_one), max_eq_left ht0]
  · rcases le_total t 1 with ht1 | ht1
    · rw [max_eq_left ht0, max_eq_right (sub_nonpos.2 ht1), sub_zero, min_eq_right ht1,
        max_eq_right ht0]
    · rw [max_eq_left ht0, max_eq_left (sub_nonneg.2 ht1), min_eq_left ht1,
        max_eq_right zero_le_one]
      ring

private theorem clampUnit_eq_self {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    max 0 (min 1 t) = t := by
  rw [min_eq_right ht1, max_eq_right ht0]

/-- Unit-interval Stampacchia truncation `max 0 (min 1 w) = w⁺ - (w - 1)⁺` in `W^{1,2}(Ω)`. -/
def clampUnitW1p {Omega : Opens Euc} (w : W1p volume Omega 2) : W1p volume Omega 2 :=
  W1p.posPart (by norm_num) w -
    W1p.posPartAbove (by norm_num) (zero_le_one : (0 : ℝ) ≤ 1) w

/-- Defining formula of `clampUnitW1p`. -/
theorem clampUnitW1p_def {Omega : Opens Euc} (w : W1p volume Omega 2) :
    clampUnitW1p w =
      W1p.posPart (by norm_num) w -
        W1p.posPartAbove (by norm_num) (zero_le_one : (0 : ℝ) ≤ 1) w := by
  rfl

/-- `clampUnitW1p` is continuous on `W^{1,2}(Ω)`. -/
theorem continuous_clampUnitW1p {Omega : Opens Euc} :
    Continuous (clampUnitW1p (n := n) (Omega := Omega)) := by
  have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  exact (W1p.continuous_posPart hp).sub (W1p.continuous_posPartAbove hp zero_le_one)

/-- Almost everywhere on `Ω`, `clampUnitW1p w` evaluates to `max 0 (min 1 (W1p.value w x))`. -/
theorem value_clampUnitW1p_ae {Omega : Opens Euc} (w : W1p volume Omega 2) :
    W1p.value (clampUnitW1p w) =ᵐ[volume.restrict Omega]
      fun x ↦ max 0 (min 1 (W1p.value w x)) := by
  have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hpos : W1p.value (W1p.posPart hp w) =ᵐ[volume.restrict Omega]
      fun x ↦ max (W1p.value w x) 0 := by
    rw [← W1p.posPartAbove_zero hp w]
    filter_upwards [W1p.value_posPartAbove_ae hp (le_refl 0) w] with x hx
    rwa [sub_zero] at hx
  filter_upwards [W1p.value_sub_ae (W1p.posPart hp w) (W1p.posPartAbove hp zero_le_one w),
    hpos, W1p.value_posPartAbove_ae hp zero_le_one w] with x hsub h1 h2
  rw [clampUnitW1p_def, hsub, Pi.sub_apply, h1, h2, max_zero_sub_max_sub_one]

/-- If `0 ≤ u ≤ 1` almost everywhere on `Ω`, then `clampUnitW1p u = u`. -/
theorem clampUnitW1p_eq_self_of_ae_mem_Icc {Omega : Opens Euc} {u : W1p volume Omega 2}
    (hu : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1) :
    clampUnitW1p u = u := by
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_clampUnitW1p_ae u, hu] with x hcl hx
  rw [hcl, clampUnit_eq_self hx.1 hx.2]

/-- Pointwise a.e. Dirichlet energy contraction under unit-interval truncation:
`‖∇(clampUnitW1p w)(x)‖² ≤ ‖∇w(x)‖²` almost everywhere on `Ω`. -/
theorem norm_gradient_clampUnitW1p_sq_le_ae {Omega : Opens Euc} (w : W1p volume Omega 2) :
    ∀ᵐ x ∂volume.restrict Omega,
      ‖W1p.gradient (clampUnitW1p w) x‖ ^ 2 ≤ ‖W1p.gradient w x‖ ^ 2 := by
  have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hsub : W1p.gradient (clampUnitW1p w) =
      W1p.gradient (W1p.posPart hp w) -
        W1p.gradient (W1p.posPartAbove hp zero_le_one w) := by
    rw [clampUnitW1p_def, W1p.gradient_sub]
  filter_upwards [Lp.coeFn_sub (W1p.gradient (W1p.posPart hp w))
      (W1p.gradient (W1p.posPartAbove hp zero_le_one w)),
    W1p.gradient_posPart_ae hp w,
    W1p.gradient_posPartAbove_ae hp zero_le_one w] with x hx_sub hg0 hg1
  rw [hsub, hx_sub, Pi.sub_apply, hg0, hg1]
  rcases le_or_gt (W1p.value w x) 0 with h0 | h0
  · rw [Set.indicator_of_notMem (not_lt.2 h0),
      Set.indicator_of_notMem (not_lt.2 (h0.trans zero_le_one)), sub_zero, norm_zero,
      zero_pow two_ne_zero]
    exact sq_nonneg _
  · rcases le_or_gt (W1p.value w x) 1 with h1 | h1
    · rw [Set.indicator_of_mem h0, Set.indicator_of_notMem (not_lt.2 h1), sub_zero]
    · rw [Set.indicator_of_mem h0, Set.indicator_of_mem h1, sub_self, norm_zero,
        zero_pow two_ne_zero]
      exact sq_nonneg _

/-- Clamping a competitor `w` with `w - u ∈ W^{1,2}_0(Ω)` to `[0, 1]` preserves the boundary
datum `u` whenever `0 ≤ u ≤ 1` almost everywhere on `Ω`. -/
theorem clampUnitW1p_sub_mem_w1p0Submodule_of_ae_mem_Icc {Omega : Opens Euc}
    {w u : W1p volume Omega 2}
    (hwu : w - u ∈ w1p0Submodule volume Omega 2)
    (hu_Icc : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1) :
    clampUnitW1p w - u ∈ w1p0Submodule volume Omega 2 := by
  have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hcl : w - u ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Omega 2)) := by
    rwa [← coe_w1p0Submodule]
  obtain ⟨a, ha_mem, ha_lim⟩ := mem_closure_iff_seq_limit.mp hcl
  have ha_plus : Filter.Tendsto (fun k ↦ a k + u) Filter.atTop (nhds w) := by
    simpa only [sub_add_cancel] using ha_lim.add_const u
  have ha_trunc : Filter.Tendsto (fun k ↦ clampUnitW1p (a k + u) - u) Filter.atTop
      (nhds (clampUnitW1p w - u)) :=
    ((continuous_clampUnitW1p.tendsto w).comp ha_plus).sub_const u
  have ha_w1p0 : ∀ k, clampUnitW1p (a k + u) - u ∈ w1p0Submodule volume Omega 2 := by
    intro k
    obtain ⟨φ, hφ⟩ := ha_mem k
    rw [← hφ]
    apply W1p.mem_w1p0Submodule_of_isCompact hp φ.hasCompactSupport φ.tsupport_subset
    filter_upwards [W1p.value_sub_ae (clampUnitW1p (W1p.ofTestFunctionₗ volume Omega 2 φ + u)) u,
      value_clampUnitW1p_ae (W1p.ofTestFunctionₗ volume Omega 2 φ + u),
      W1p.value_add_ae (W1p.ofTestFunctionₗ volume Omega 2 φ) u,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ, hu_Icc]
      with x hx1 hx2 hx3 hx4 hx5 hxK
    rw [hx1, Pi.sub_apply, hx2, hx3, Pi.add_apply, hx4,
      image_eq_zero_of_notMem_tsupport hxK, zero_add, clampUnit_eq_self hx5.1 hx5.2, sub_self]
  exact (w1p0Submodule volume Omega 2).isClosed.mem_of_tendsto ha_trunc
    (Filter.Eventually.of_forall ha_w1p0)

private theorem measurable_uncurry_clampUnit {σ : Euc → ℝ → ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) :
    Measurable (Function.uncurry fun x t ↦ σ x (max 0 (min 1 t))) :=
  hσ_meas.comp
    (measurable_fst.prodMk (measurable_const.max (measurable_const.min measurable_snd)))

/-- Any global energy minimizer `u` on a finite-measure open set `Ω` satisfying `0 ≤ u ≤ 1` a.e.
is also a global energy minimizer for the clamped zero-shifted potential
`(x, t) ↦ σ(x, max 0 (min 1 t)) - σ(x, 0)`. -/
theorem isEnergyMinimizer_clampUnit_of_ae_mem_Icc {Omega : Opens Euc}
    (hΩ : volume (Omega : Set Euc) ≠ ⊤)
    {σ : Euc → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    {u : W1p volume Omega 2}
    (hu_Icc : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1)
    (hu : IsEnergyMinimizer σ u) :
    IsEnergyMinimizer (fun x t ↦ σ x (max 0 (min 1 t)) - σ x 0) u := by
  let σc : Euc → ℝ → ℝ := fun x t ↦ σ x (max 0 (min 1 t))
  have hσc_meas : Measurable (Function.uncurry σc) := measurable_uncurry_clampUnit hσ_meas
  have hσc_bdd : ∀ x t, |σc x t| ≤ M := fun x t ↦ hσ_bdd x _
  have hc0_meas : Measurable (fun x : Euc ↦ σ x 0) :=
    hσ_meas.comp (measurable_id.prodMk measurable_const)
  refine (isEnergyMinimizer_sub_spatial_iff hΩ hσc_meas hσc_bdd hc0_meas
    (fun x ↦ hσ_bdd x 0) u).2 ?_
  rw [isEnergyMinimizer_iff]
  intro w hw
  have hu_eq : dirichletPotentialEnergy σc u = dirichletPotentialEnergy σ u := by
    rw [dirichletPotentialEnergy_def, dirichletPotentialEnergy_def]
    refine integral_congr_ae ?_
    filter_upwards [hu_Icc] with x hx
    dsimp only [σc]
    rw [clampUnit_eq_self hx.1 hx.2]
  have hw_clamp_mem : clampUnitW1p w - u ∈ w1p0Submodule volume Omega 2 :=
    clampUnitW1p_sub_mem_w1p0Submodule_of_ae_mem_Icc hw hu_Icc
  have hmin : dirichletPotentialEnergy σ u ≤ dirichletPotentialEnergy σ (clampUnitW1p w) :=
    ((isEnergyMinimizer_iff σ u).1 hu) (clampUnitW1p w) hw_clamp_mem
  have hpot_eq :
      (∫ x in (Omega : Set Euc), σ x (W1p.value (clampUnitW1p w) x)) =
        ∫ x in (Omega : Set Euc), σc x (W1p.value w x) := by
    refine integral_congr_ae ?_
    filter_upwards [value_clampUnitW1p_ae w] with x hx
    rw [hx]
  have hgrad_le :
      (∫ x in (Omega : Set Euc), ‖W1p.gradient (clampUnitW1p w) x‖ ^ 2) ≤
        ∫ x in (Omega : Set Euc), ‖W1p.gradient w x‖ ^ 2 :=
    integral_mono_ae (integrable_norm_gradient_sq (clampUnitW1p w))
      (integrable_norm_gradient_sq w) (norm_gradient_clampUnitW1p_sq_le_ae w)
  have hclamp_le :
      dirichletPotentialEnergy σ (clampUnitW1p w) ≤ dirichletPotentialEnergy σc w := by
    rw [dirichletPotentialEnergy_eq_add
        (integrableOn_potential_of_bound hσ_meas hσ_bdd hΩ (clampUnitW1p w)),
      dirichletPotentialEnergy_eq_add
        (integrableOn_potential_of_bound hσc_meas hσc_bdd hΩ w), hpot_eq]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hgrad_le (by positivity)) _
  exact hu_eq.le.trans (hmin.trans hclamp_le)

/-- Any local energy minimizer `u` on a finite-measure open set `Ω` satisfying `0 ≤ u ≤ 1` a.e.
is also a local energy minimizer for `(x, t) ↦ σ(x, max 0 (min 1 t)) - σ(x, 0)`. -/
theorem isLocalEnergyMinimizer_clampUnit_of_ae_mem_Icc {Omega : Opens Euc}
    (hΩ : volume (Omega : Set Euc) ≠ ⊤)
    {σ : Euc → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    {u : W1p volume Omega 2}
    (hu_Icc : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1)
    (hu : IsLocalEnergyMinimizer σ u) :
    IsLocalEnergyMinimizer (fun x t ↦ σ x (max 0 (min 1 t)) - σ x 0) u := by
  rw [isLocalEnergyMinimizer_iff] at hu ⊢
  intro U hU
  have hU_vol : volume (U : Set Euc) ≠ ⊤ :=
    ne_top_of_le_ne_top hΩ (measure_mono (SetLike.coe_subset_coe.2 hU))
  have huU_Icc : ∀ᵐ x ∂volume.restrict U,
      0 ≤ W1p.value (W1p.restrictL hU u) x ∧ W1p.value (W1p.restrictL hU u) x ≤ 1 := by
    filter_upwards [W1p.value_restrictL_ae hU u,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU) hu_Icc] with x hres hx
    rwa [hres]
  exact isEnergyMinimizer_clampUnit_of_ae_mem_Icc hU_vol hσ_meas hσ_bdd huU_Icc (hu U hU)

/-- Uniform bound on `[0, 1]` extends globally to `ℝ` after clamping `t ↦ max 0 (min 1 t)`. -/
theorem abs_clampUnit_sub_le_of_mem_Icc {σ : ℝ → ℝ} {δ : ℝ}
    (hδ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |σ t - σ 0| ≤ δ) (t : ℝ) :
    |σ (max 0 (min 1 t)) - σ 0| ≤ δ :=
  hδ _ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

/-- Autonomous ball corollary: if `u ∈ W^{1,2}(B_R(x₀))` satisfies `0 ≤ u ≤ 1` a.e. and locally
minimizes a measurable bounded autonomous potential `σ : ℝ → ℝ`, then `u` locally minimizes the
measurable clamped zero-shifted potential `t ↦ σ(max 0 (min 1 t)) - σ(0)`, and any oscillation
bound `|σ(t) - σ(0)| ≤ δ` on `[0, 1]` holds for all `t ∈ ℝ` on the clamped potential. -/
theorem isLocalEnergyMinimizer_clampUnit_autonomous {x₀ : Euc} {R : ℝ}
    {σ : ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable σ) (hσ_bdd : ∀ t, |σ t| ≤ M)
    {u : W1p volume (ballOpen x₀ R) 2}
    (hu_Icc : ∀ᵐ x ∂volume.restrict (ballOpen x₀ R), 0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1)
    (hu : IsLocalEnergyMinimizer (fun _ ↦ σ) u) :
    IsLocalEnergyMinimizer (fun _ t ↦ σ (max 0 (min 1 t)) - σ 0) u ∧
      Measurable (fun t ↦ σ (max 0 (min 1 t)) - σ 0) ∧
      ∀ {δ : ℝ}, (∀ t ∈ Set.Icc (0 : ℝ) 1, |σ t - σ 0| ≤ δ) →
        ∀ t : ℝ, |σ (max 0 (min 1 t)) - σ 0| ≤ δ := by
  refine ⟨isLocalEnergyMinimizer_clampUnit_of_ae_mem_Icc (σ := fun _ ↦ σ)
      (volume_ballOpen_ne_top x₀ R) (hσ_meas.comp measurable_snd) (fun _ t ↦ hσ_bdd t) hu_Icc hu,
    (hσ_meas.comp (measurable_const.max (measurable_const.min measurable_id))).sub
      measurable_const,
    fun hδ t ↦ abs_clampUnit_sub_le_of_mem_Icc hδ t⟩

end ClampUnit

/-! ### 3. Pointwise Representative Bounds and One-Phase Free Boundary (Remark 4.2) -/

section FreeBoundary

variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

private theorem le_on_open_of_continuousOn_of_ae_le {U : Set Euc} (hU : IsOpen U)
    {f g : Euc → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hle : ∀ᵐ x ∂volume.restrict U, f x ≤ g x) :
    ∀ x ∈ U, f x ≤ g x := by
  let V : Set Euc := U ∩ (fun y ↦ f y - g y) ⁻¹' Set.Ioi 0
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcont : ContinuousAt (fun y ↦ f y - g y) x :=
      (hf.sub hg).continuousAt (hU.mem_nhds hx.1)
    exact Filter.inter_mem (hU.mem_nhds hx.1)
      (hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx.2))
  have hV_null : volume V = 0 := by
    have hres : volume.restrict U V = volume V := by
      rw [Measure.restrict_apply hV_open.measurableSet,
        Set.inter_eq_self_of_subset_left Set.inter_subset_left]
    rw [← hres]
    exact measure_mono_null (fun _ (hx : _ ∈ V) ↦ not_le.2 (sub_pos.1 hx.2)) (ae_iff.1 hle)
  have hV_empty : V = ∅ := (hV_open.measure_eq_zero_iff volume).1 hV_null
  intro x hx
  by_contra hlt
  have hxV : x ∈ V := ⟨hx, sub_pos.2 (not_le.1 hlt)⟩
  rw [hV_empty] at hxV
  exact hxV

/-- If a local energy minimizer `u` of a jointly measurable bounded potential is nonnegative a.e.
on `Ω`, then its precise representative is nonnegative at every point of `Ω`. -/
theorem preciseRepresentative_nonneg_of_ae_nonneg {Omega : Opens Euc}
    {σ : Euc → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    {u : W1p volume Omega 2} (hu : IsLocalEnergyMinimizer σ u)
    (hu_nn : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ W1p.value u x) :
    ∀ x ∈ (Omega : Set Euc), 0 ≤ preciseRepresentative volume (W1p.value u) x := by
  refine le_on_open_of_continuousOn_of_ae_le Omega.isOpen continuousOn_const
    (continuousOn_preciseRepresentative_of_isLocalEnergyMinimizer hσ_meas hσ_bdd hu) ?_
  filter_upwards [W1p.ae_eq_preciseRepresentative u, hu_nn] with x heq hnn
  rwa [← heq]

/-- If a local energy minimizer `u` of a jointly measurable bounded potential satisfies `u ≤ B`
a.e. on `Ω`, then its precise representative satisfies `uRep x ≤ B` at every `x ∈ Ω`. -/
theorem preciseRepresentative_le_of_ae_le {Omega : Opens Euc}
    {σ : Euc → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    {u : W1p volume Omega 2} (hu : IsLocalEnergyMinimizer σ u) {B : ℝ}
    (hu_le : ∀ᵐ x ∂volume.restrict Omega, W1p.value u x ≤ B) :
    ∀ x ∈ (Omega : Set Euc), preciseRepresentative volume (W1p.value u) x ≤ B := by
  refine le_on_open_of_continuousOn_of_ae_le Omega.isOpen
    (continuousOn_preciseRepresentative_of_isLocalEnergyMinimizer hσ_meas hσ_bdd hu)
    continuousOn_const ?_
  filter_upwards [W1p.ae_eq_preciseRepresentative u, hu_le] with x heq hle
  rwa [← heq]

/-- If a local energy minimizer `u` of a jointly measurable bounded potential satisfies `|u| ≤ B`
a.e. on `Ω`, then its precise representative satisfies `|uRep x| ≤ B` at every `x ∈ Ω`. -/
theorem preciseRepresentative_abs_le_of_ae_abs_le {Omega : Opens Euc}
    {σ : Euc → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    {u : W1p volume Omega 2} (hu : IsLocalEnergyMinimizer σ u) {B : ℝ}
    (hu_abs : ∀ᵐ x ∂volume.restrict Omega, |W1p.value u x| ≤ B) :
    ∀ x ∈ (Omega : Set Euc), |preciseRepresentative volume (W1p.value u) x| ≤ B := by
  refine le_on_open_of_continuousOn_of_ae_le Omega.isOpen
    (continuousOn_preciseRepresentative_of_isLocalEnergyMinimizer hσ_meas hσ_bdd hu).abs
    continuousOn_const ?_
  filter_upwards [W1p.ae_eq_preciseRepresentative u, hu_abs] with x heq habs
  rwa [← heq]

/-- On an open set `Ω`, the interior trace of `∂{v > 0}` agrees with `∂{x ∈ Ω | v x > 0}`. -/
theorem frontier_pos_inter_eq_frontier_inter_pos (v : Euc → ℝ) {Ω : Set Euc} (hΩ : IsOpen Ω) :
    frontier {x : Euc | 0 < v x} ∩ Ω = frontier {x ∈ Ω | 0 < v x} ∩ Ω := by
  have heq : {x ∈ Ω | 0 < v x} = {x : Euc | 0 < v x} ∩ Ω := by
    ext x
    exact ⟨fun ⟨hx, hp⟩ ↦ ⟨hp, hx⟩, fun ⟨hp, hx⟩ ↦ ⟨hx, hp⟩⟩
  rw [heq, frontier_inter_open_inter hΩ]

/-- For a nonnegative local energy minimizer `u` on `Ω`, its precise representative vanishes at
every interior boundary point `x₀ ∈ Ω ∩ ∂{x ∈ Ω | 0 < uRep x}`. -/
theorem preciseRepresentative_eq_zero_of_mem_frontier_inter_pos {Omega : Opens Euc}
    {σ : Euc → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    {u : W1p volume Omega 2} (hu : IsLocalEnergyMinimizer σ u)
    (hu_nn : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ W1p.value u x)
    {x₀ : Euc} (hx₀ : x₀ ∈ (Omega : Set Euc))
    (hfb : x₀ ∈ frontier {x ∈ (Omega : Set Euc) |
      0 < preciseRepresentative volume (W1p.value u) x}) :
    preciseRepresentative volume (W1p.value u) x₀ = 0 := by
  let uRep := preciseRepresentative volume (W1p.value u)
  let P : Set Euc := {x ∈ (Omega : Set Euc) | 0 < uRep x}
  have hP_open : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcont : ContinuousAt uRep x :=
      (continuousOn_preciseRepresentative_of_isLocalEnergyMinimizer hσ_meas hσ_bdd hu).continuousAt
        (Omega.isOpen.mem_nhds hx.1)
    exact Filter.inter_mem (Omega.isOpen.mem_nhds hx.1)
      (hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx.2))
  have hnot_pos : ¬ 0 < uRep x₀ := by
    intro hpos
    have hxP : x₀ ∈ P ∩ frontier P := ⟨⟨hx₀, hpos⟩, hfb⟩
    rw [hP_open.inter_frontier_eq] at hxP
    exact hxP
  exact le_antisymm (not_lt.1 hnot_pos)
    (preciseRepresentative_nonneg_of_ae_nonneg hσ_meas hσ_bdd hu hu_nn x₀ hx₀)

/-- For a nonnegative local energy minimizer `u` on `Ω`, its precise representative vanishes at
every one-phase free-boundary point `x₀ ∈ Ω ∩ ∂{x | 0 < uRep x}`. -/
theorem preciseRepresentative_eq_zero_of_mem_frontier_pos {Omega : Opens Euc}
    {σ : Euc → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    {u : W1p volume Omega 2} (hu : IsLocalEnergyMinimizer σ u)
    (hu_nn : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ W1p.value u x)
    {x₀ : Euc} (hx₀ : x₀ ∈ (Omega : Set Euc))
    (hfb : x₀ ∈ frontier {x : Euc | 0 < preciseRepresentative volume (W1p.value u) x}) :
    preciseRepresentative volume (W1p.value u) x₀ = 0 := by
  have hmem : x₀ ∈ frontier {x ∈ (Omega : Set Euc) |
      0 < preciseRepresentative volume (W1p.value u) x} ∩ (Omega : Set Euc) := by
    rw [← frontier_pos_inter_eq_frontier_inter_pos _ Omega.isOpen]
    exact ⟨hfb, hx₀⟩
  exact preciseRepresentative_eq_zero_of_mem_frontier_inter_pos hσ_meas hσ_bdd hu hu_nn hx₀ hmem.1

/-- When `v ≥ 0` on an open set `Ω` and the singular set of `σ` is `𝒮 = {0}`, the general free
boundary `∂[v⁻¹(ℝ \ {0})] ∩ Ω` coincides with `∂{v > 0} ∩ Ω`. -/
theorem freeBoundary_eq_frontier_pos_of_nonneg {v : Euc → ℝ} {Ω : Set Euc} (hΩ : IsOpen Ω)
    (hv : ∀ x ∈ Ω, 0 ≤ v x) :
    frontier (v ⁻¹' (Set.univ \ ({0} : Set ℝ))) ∩ Ω = frontier {x : Euc | 0 < v x} ∩ Ω := by
  have hloc : v ⁻¹' (Set.univ \ ({0} : Set ℝ)) ∩ Ω = {x : Euc | 0 < v x} ∩ Ω := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and, mem_ofPred_eq]
    exact ⟨fun ⟨hne, hx⟩ ↦ ⟨(hv x hx).lt_of_ne' hne, hx⟩, fun ⟨hpos, hx⟩ ↦ ⟨hpos.ne', hx⟩⟩
  rw [← frontier_inter_open_inter hΩ, hloc, frontier_inter_open_inter hΩ]

/-- Explicit witness for the general free-boundary non-identification: on `B_1(0)` with zero
potential and singular set `𝒮 = {0, 1 / 2}`, the nonnegative affine harmonic minimizer
`u(x) = 1 / 2 + (1 / 4) x₀` satisfies `0 ≤ u` a.e. and `∂{uRep > 0} ∩ B_1(0) = ∅`, whereas
`0 ∈ ∂[uRep⁻¹(ℝ \ {0, 1 / 2})] ∩ B_1(0)`. -/
theorem exists_nonneg_minimizer_freeBoundary_ne_frontier_pos :
    ∃ u : W1p volume (ballOpen (0 : Euc) 1) 2,
      (∀ᵐ x ∂volume.restrict (ballOpen (0 : Euc) 1), 0 ≤ W1p.value u x) ∧
      IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u ∧
      let uRep := preciseRepresentative volume (W1p.value u)
      frontier {x : Euc | 0 < uRep x} ∩ Metric.ball (0 : Euc) 1 = ∅ ∧
      (0 : Euc) ∈
        frontier (uRep ⁻¹' (Set.univ \ ({0, 1 / 2} : Set ℝ))) ∩ Metric.ball (0 : Euc) 1 ∧
      frontier (uRep ⁻¹' (Set.univ \ ({0, 1 / 2} : Set ℝ))) ∩ Metric.ball (0 : Euc) 1 ≠
        frontier {x : Euc | 0 < uRep x} ∩ Metric.ball (0 : Euc) 1 := by
  let B₁ : Opens Euc := ballOpen (0 : Euc) 1
  let p : Euc := EuclideanSpace.single 0 (1 / 4 : ℝ)
  let u : W1p volume B₁ 2 := affineW1p B₁ (isBounded_ballOpen 0 1) (1 / 2) p
  let uRep : Euc → ℝ := preciseRepresentative volume (W1p.value u)
  have hp_norm : ‖p‖ = 1 / 4 := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
  have hu_min : IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u := by
    refine (isLocalEnergyMinimizer_sub_affineW1p_iff (isBounded_ballOpen (0 : Euc) 1) (M := 0)
      measurable_const (fun _ _ ↦ by simp) (1 / 2) p u).2 ?_
    rw [sub_self]
    exact isLocalEnergyMinimizer_zero_zero
  have huRep_ball : EqOn uRep (fun x ↦ (1 / 2 : ℝ) + ⟪p, x⟫_ℝ) (Metric.ball (0 : Euc) 1) :=
    eqOn_preciseRepresentative_of_continuousOn Metric.isOpen_ball
      (W1p.hasWeakFDerivOn u).locallyIntegrableOn
      (value_affineW1p_ae B₁ (isBounded_ballOpen 0 1) (1 / 2) p)
      (continuous_const.add (innerSL ℝ p).continuous).continuousOn
  have hquarter_le : ∀ x ∈ Metric.ball (0 : Euc) 1, (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) + ⟪p, x⟫_ℝ := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hinner : |⟪p, x⟫_ℝ| ≤ 1 / 4 := by
      calc |⟪p, x⟫_ℝ| ≤ ‖p‖ * ‖x‖ := abs_real_inner_le_norm p x
        _ ≤ (1 / 4) * 1 := by rw [hp_norm]; exact mul_le_mul_of_nonneg_left hx.le (by norm_num)
        _ = 1 / 4 := mul_one _
    linarith [(abs_le.1 hinner).1]
  have hu_nn : ∀ᵐ x ∂volume.restrict B₁, 0 ≤ W1p.value u x := by
    filter_upwards [value_affineW1p_ae B₁ (isBounded_ballOpen 0 1) (1 / 2) p,
      self_mem_ae_restrict measurableSet_ball] with x hval hx
    rw [hval]
    linarith [hquarter_le x hx]
  have hfb_pos_empty : frontier {x : Euc | 0 < uRep x} ∩ Metric.ball (0 : Euc) 1 = ∅ := by
    have hpos_inter : {x : Euc | 0 < uRep x} ∩ Metric.ball (0 : Euc) 1 =
        Metric.ball (0 : Euc) 1 := by
      refine Set.inter_eq_right.2 fun x hx ↦ ?_
      change 0 < uRep x
      rw [huRep_ball hx]
      linarith [hquarter_le x hx]
    rw [← frontier_inter_open_inter Metric.isOpen_ball, hpos_inter, Set.inter_comm]
    exact Metric.isOpen_ball.inter_frontier_eq
  let A : Set Euc := uRep ⁻¹' (Set.univ \ ({0, 1 / 2} : Set ℝ))
  have h0_mem_ball : (0 : Euc) ∈ Metric.ball (0 : Euc) 1 := Metric.mem_ball_self zero_lt_one
  have h0_notMem_A : (0 : Euc) ∉ A := by
    simp only [A, Set.mem_preimage, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_and, not_not]
    right
    rw [huRep_ball h0_mem_ball]
    dsimp only
    rw [inner_zero_right, add_zero]
  have h0_closure_A : (0 : Euc) ∈ closure A := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (ε / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
    have ht_half : t ≤ 1 / 2 := min_le_right _ _
    have ht_eps : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    let e₀ : Euc := EuclideanSpace.single 0 (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by rw [PiLp.norm_single, norm_one]
    have hxt_norm : ‖t • e₀‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he₀_norm, mul_one]
    have hxt_ball : t • e₀ ∈ Metric.ball (0 : Euc) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hxt_norm]
      linarith
    have hxt_val : uRep (t • e₀) = 1 / 2 + t / 4 := by
      rw [huRep_ball hxt_ball]
      dsimp only
      rw [inner_smul_right, EuclideanSpace.inner_single_left]
      simp [e₀]
      ring
    have hxt_A : t • e₀ ∈ A := by
      simp only [A, Set.mem_preimage, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_and, hxt_val]
      push Not
      exact ⟨by linarith, by linarith⟩
    refine ⟨t • e₀, hxt_A, ?_⟩
    rw [dist_zero_left, hxt_norm]
    exact ht_eps
  have h0_fb : (0 : Euc) ∈ frontier A ∩ Metric.ball (0 : Euc) 1 :=
    ⟨⟨h0_closure_A, fun hint ↦ h0_notMem_A (interior_subset hint)⟩, h0_mem_ball⟩
  refine ⟨u, hu_nn, hu_min, hfb_pos_empty, h0_fb, ?_⟩
  intro heq
  rw [heq, hfb_pos_empty] at h0_fb
  exact h0_fb

end FreeBoundary

end Papers.arxiv_2508_14736

end
