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

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Papers.arxiv_2510_03505.GoverningEquations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Direct Inverse Shallow-Water Model, Supercritical Nondegeneracy, and Steady Reconstruction

This module formalizes Section 2.2 (and the Froude-number supercriticality criterion of
Section 4.3) of Lamsahel Noureddine and Carole Rosier, *"A Direct Approach for Detection of Bottom
Topography in Shallow Water"*, `arXiv:2510.03505v1`, under standard Lean axioms.

Building on `Papers.«arxiv-2510.03505».GoverningEquations`, we establish:

1. Derivation of the single-instant direct inverse model for `φ = q² / h` under strict discharge
   positivity `q(t★, x) ≥ β > 0`, exact bathymetry recovery
   `b(x) = ζ(t★, x) - q(t★, x)² / φ(t★, x)`, time-interval discharge uniqueness (Remark 2.1), and
   Grönwall ODE uniqueness of `φ` and `b`.
2. Equivalence between the Froude-number criterion `Fr > 1` and `u > √(g h)`, and automatic
   satisfaction of discharge nondegeneracy in globally supercritical flows.
3. Exact steady-state analytic bathymetry reconstruction and two-point bed-elevation elimination
   of the steady discharge `q₀`.

## Main declarations

* `Papers.«arxiv-2510.03505».HasPositiveDischargeAt`,
  `Papers.«arxiv-2510.03505».HasDischargeNondegeneracy`,
  `Papers.«arxiv-2510.03505».IsInverseModelAt`: discharge nondegeneracy and single-instant direct
  inverse system.
* `Papers.«arxiv-2510.03505».isInverseModelAt_of_isDischargeDepthSolution`,
  `Papers.«arxiv-2510.03505».reconstructedBottom_eq`,
  `Papers.«arxiv-2510.03505».eqOn_phi_and_bottom_of_isInverseModelAt`,
  `Papers.«arxiv-2510.03505».eqOn_phi_and_bottom_of_surfaceMeasurement`: derivation, exact bed
  recovery, and ODE uniqueness of the inverse reconstruction from `surfaceMeasurement`.
* `Papers.«arxiv-2510.03505».froudeNumber`, `Papers.«arxiv-2510.03505».IsSupercriticalFlow`,
  `Papers.«arxiv-2510.03505».hasDischargeNondegeneracy_of_isSupercriticalFlow`: Froude number and
  supercritical nondegeneracy.
* `Papers.«arxiv-2510.03505».steady_inverse_depth_sq_inv`,
  `Papers.«arxiv-2510.03505».steady_inverse_depth_sq_inv_of_isInverseModelAt`,
  `Papers.«arxiv-2510.03505».steady_discharge_sq_of_two_point_bed`,
  `Papers.«arxiv-2510.03505».steady_bottom_eq_of_two_point_bed`: exact analytic steady-state
  bathymetry reconstruction and two-point discharge elimination.

## Source correspondence

* `Inverse_p_SW.tex`, `arXiv:2510.03505v1`:
  - Equation (5) (L223–225), Equation (6) (L228–236), Equation (7) (L238–240),
    Remark 2.1 (L241–243): `HasPositiveDischargeAt`,
    `HasDischargeNondegeneracy`, `IsInverseModelAt`,
    `isInverseModelAt_of_isDischargeDepthSolution`, `reconstructedBottom_eq`,
    `eqOn_discharge_of_integrated_continuity`, `eqOn_phi_and_bottom_of_isInverseModelAt`,
    `eqOn_phi_and_bottom_of_surfaceMeasurement`.
  - Equation (8) (L245–248), Equation (53) (L773–775), Equation (54)
    (L777–779): `froudeNumber`, `IsSupercriticalFlow`, `froudeNumber_gt_one_iff`,
    `hasPositiveDischargeAt_of_isSupercriticalFlow`,
    `hasDischargeNondegeneracy_of_isSupercriticalFlow`.
  - Equation (9) (L262–266), Equation (10) (L270–272):
    `steady_discharge_eq_upstream`, `steady_inverse_depth_sq_inv`,
    `steady_inverse_depth_sq_inv_of_isInverseModelAt`,
    `steady_discharge_sq_of_two_point_bed`, `steady_bottom_eq_of_two_point_bed`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_03505

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

/-! ### Discharge nondegeneracy and single-instant direct inverse model -/

/-- Strict positivity of the discharge `q(t★, x) ≥ β > 0` across `(a₁, a₂)` at a chosen
measurement time `t★`. -/
def HasPositiveDischargeAt (a₁ a₂ β tStar : ℝ) (q : ℝ → ℝ → ℝ) : Prop :=
  0 < β ∧ ∀ x ∈ Set.Ioo a₁ a₂, β ≤ q tStar x

theorem hasPositiveDischargeAt_def (a₁ a₂ β tStar : ℝ) (q : ℝ → ℝ → ℝ) :
    HasPositiveDischargeAt a₁ a₂ β tStar q =
      (0 < β ∧ ∀ x ∈ Set.Ioo a₁ a₂, β ≤ q tStar x) := by rfl

@[simp, grind =]
theorem hasPositiveDischargeAt_iff {a₁ a₂ β tStar : ℝ} {q : ℝ → ℝ → ℝ} :
    HasPositiveDischargeAt a₁ a₂ β tStar q ↔
      0 < β ∧ ∀ x ∈ Set.Ioo a₁ a₂, β ≤ q tStar x := by rfl

/-- Discharge nondegeneracy condition across `(0, tf) × (a₁, a₂)`: there exist `β > 0` and
`t★ ∈ (0, tf)` such that `q(t★, x) ≥ β` for all `x ∈ (a₁, a₂)`. -/
def HasDischargeNondegeneracy (a₁ a₂ tf : ℝ) (q : ℝ → ℝ → ℝ) : Prop :=
  ∃ β > 0, ∃ tStar ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂, β ≤ q tStar x

theorem hasDischargeNondegeneracy_def (a₁ a₂ tf : ℝ) (q : ℝ → ℝ → ℝ) :
    HasDischargeNondegeneracy a₁ a₂ tf q =
      (∃ β > 0, ∃ tStar ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂, β ≤ q tStar x) := by rfl

@[simp, grind =]
theorem hasDischargeNondegeneracy_iff {a₁ a₂ tf : ℝ} {q : ℝ → ℝ → ℝ} :
    HasDischargeNondegeneracy a₁ a₂ tf q ↔
      ∃ β > 0, ∃ tStar ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂, β ≤ q tStar x := by rfl

/-- Single-instant direct inverse shallow-water system at measurement time `t★` on `(a₁, a₂)` for
`φ(t★, x) = q(t★, x)² / h(t★, x)`. -/
def IsInverseModelAt (g a₁ a₂ tStar : ℝ) (ζ q φ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (q tStar) (Set.Icc a₁ a₂) ∧
  ContinuousOn (partialT q tStar) (Set.Icc a₁ a₂) ∧
  IntervalIntegrable (partialT ζ tStar) volume a₁ a₂ ∧
  IntervalIntegrable (partialTT ζ tStar) volume a₁ a₂ ∧
  (∀ x ∈ Set.Ioo a₁ a₂,
    DifferentiableAt ℝ (ζ tStar) x ∧ DifferentiableAt ℝ (φ tStar) x ∧ φ tStar x ≠ 0) ∧
  (∀ x ∈ Set.Ioo a₁ a₂,
    q tStar x = q tStar a₁ - ∫ y in a₁..x, partialT ζ tStar y) ∧
  (∀ x ∈ Set.Ioo a₁ a₂,
    partialT q tStar x = partialT q tStar a₁ - ∫ y in a₁..x, partialTT ζ tStar y) ∧
  (∀ x ∈ Set.Ioo a₁ a₂,
    partialX φ tStar x =
      -g * (partialX ζ tStar x * (q tStar x) ^ 2) * (1 / φ tStar x) - partialT q tStar x)

theorem isInverseModelAt_def (g a₁ a₂ tStar : ℝ) (ζ q φ : ℝ → ℝ → ℝ) :
    IsInverseModelAt g a₁ a₂ tStar ζ q φ =
      (ContinuousOn (q tStar) (Set.Icc a₁ a₂) ∧
      ContinuousOn (partialT q tStar) (Set.Icc a₁ a₂) ∧
      IntervalIntegrable (partialT ζ tStar) volume a₁ a₂ ∧
      IntervalIntegrable (partialTT ζ tStar) volume a₁ a₂ ∧
      (∀ x ∈ Set.Ioo a₁ a₂,
        DifferentiableAt ℝ (ζ tStar) x ∧ DifferentiableAt ℝ (φ tStar) x ∧ φ tStar x ≠ 0) ∧
      (∀ x ∈ Set.Ioo a₁ a₂,
        q tStar x = q tStar a₁ - ∫ y in a₁..x, partialT ζ tStar y) ∧
      (∀ x ∈ Set.Ioo a₁ a₂,
        partialT q tStar x = partialT q tStar a₁ - ∫ y in a₁..x, partialTT ζ tStar y) ∧
      (∀ x ∈ Set.Ioo a₁ a₂,
        partialX φ tStar x =
          -g * (partialX ζ tStar x * (q tStar x) ^ 2) * (1 / φ tStar x) -
            partialT q tStar x)) := by rfl

@[simp, grind =]
theorem isInverseModelAt_iff {g a₁ a₂ tStar : ℝ} {ζ q φ : ℝ → ℝ → ℝ} :
    IsInverseModelAt g a₁ a₂ tStar ζ q φ ↔
      ContinuousOn (q tStar) (Set.Icc a₁ a₂) ∧
      ContinuousOn (partialT q tStar) (Set.Icc a₁ a₂) ∧
      IntervalIntegrable (partialT ζ tStar) volume a₁ a₂ ∧
      IntervalIntegrable (partialTT ζ tStar) volume a₁ a₂ ∧
      (∀ x ∈ Set.Ioo a₁ a₂,
        DifferentiableAt ℝ (ζ tStar) x ∧ DifferentiableAt ℝ (φ tStar) x ∧ φ tStar x ≠ 0) ∧
      (∀ x ∈ Set.Ioo a₁ a₂,
        q tStar x = q tStar a₁ - ∫ y in a₁..x, partialT ζ tStar y) ∧
      (∀ x ∈ Set.Ioo a₁ a₂,
        partialT q tStar x = partialT q tStar a₁ - ∫ y in a₁..x, partialTT ζ tStar y) ∧
      (∀ x ∈ Set.Ioo a₁ a₂,
        partialX φ tStar x =
          -g * (partialX ζ tStar x * (q tStar x) ^ 2) * (1 / φ tStar x) -
            partialT q tStar x) := by rfl

private lemma schwarz_partialX_partialT_eq
    {q : ℝ → ℝ → ℝ} {a₁ a₂ tf t x : ℝ}
    (hq_c2 : ContDiffOn ℝ 2 (Function.uncurry q) (Set.Ioo 0 tf ×ˢ Set.Ioo a₁ a₂))
    (ht : t ∈ Set.Ioo 0 tf) (hx : x ∈ Set.Ioo a₁ a₂) :
    HasDerivAt (partialT q t) (deriv (fun s ↦ partialX q s x) t) x := by
  have hmem : (t, x) ∈ Set.Ioo 0 tf ×ˢ Set.Ioo a₁ a₂ := ⟨ht, hx⟩
  have hopen : IsOpen (Set.Ioo 0 tf ×ˢ Set.Ioo a₁ a₂) := isOpen_Ioo.prod isOpen_Ioo
  have hc2 : ContDiffAt ℝ 2 (Function.uncurry q) (t, x) :=
    hq_c2.contDiffAt (hopen.mem_nhds hmem)
  have hsymm : IsSymmSndFDerivAt ℝ (Function.uncurry q) (t, x) :=
    hc2.isSymmSndFDerivAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry q)) (t, x) :=
    (hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hev_t : ∀ᶠ z in 𝓝 (t, x),
      partialT q z.1 z.2 = fderiv ℝ (Function.uncurry q) z (1, 0) := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    have hdz : DifferentiableAt ℝ (Function.uncurry q) z :=
      (hq_c2.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
    have hinj : HasDerivAt (fun s : ℝ ↦ (s, z.2)) (1, 0) z.1 :=
      HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2)
    have hcomp : HasDerivAt (Function.uncurry q ∘ fun s ↦ (s, z.2))
        (fderiv ℝ (Function.uncurry q) z (1, 0)) z.1 :=
      hdz.hasFDerivAt.comp_hasDerivAt z.1 hinj
    rw [partialT_apply]
    exact hcomp.deriv
  have hev_x : ∀ᶠ z in 𝓝 (t, x),
      partialX q z.1 z.2 = fderiv ℝ (Function.uncurry q) z (0, 1) := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    have hdz : DifferentiableAt ℝ (Function.uncurry q) z :=
      (hq_c2.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
    have hinj : HasDerivAt (fun y : ℝ ↦ (z.1, y)) (0, 1) z.2 :=
      HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id z.2)
    have hcomp : HasDerivAt (Function.uncurry q ∘ fun y ↦ (z.1, y))
        (fderiv ℝ (Function.uncurry q) z (0, 1)) z.2 :=
      hdz.hasFDerivAt.comp_hasDerivAt z.2 hinj
    rw [partialX_apply]
    exact hcomp.deriv
  have hpt_x : HasDerivAt (partialT q t)
      (fderiv ℝ (fderiv ℝ (Function.uncurry q)) (t, x) (0, 1) (1, 0)) x := by
    have hslice : (partialT q t) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (Function.uncurry q) (t, y) (1, 0) :=
      ((continuous_const.prodMk continuous_id).continuousAt.eventually hev_t)
    have hinj : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
      HasDerivAt.prodMk (hasDerivAt_const x t) (hasDerivAt_id x)
    have hclm : HasDerivAt (fun y ↦ fderiv ℝ (Function.uncurry q) (t, y))
        (fderiv ℝ (fderiv ℝ (Function.uncurry q)) (t, x) (0, 1)) x :=
      hd2.hasFDerivAt.comp_hasDerivAt x hinj
    exact ((hclm.clm_apply (hasDerivAt_const x (1, 0))).congr_of_eventuallyEq hslice).congr_deriv
      (by simp)
  have hpx_t : deriv (fun s ↦ partialX q s x) t =
      fderiv ℝ (fderiv ℝ (Function.uncurry q)) (t, x) (1, 0) (0, 1) := by
    have hslice : (fun s ↦ partialX q s x) =ᶠ[𝓝 t]
        fun s ↦ fderiv ℝ (Function.uncurry q) (s, x) (0, 1) :=
      ((continuous_id.prodMk continuous_const).continuousAt.eventually hev_x)
    have hinj : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
      HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
    have hclm : HasDerivAt (fun s ↦ fderiv ℝ (Function.uncurry q) (s, x))
        (fderiv ℝ (fderiv ℝ (Function.uncurry q)) (t, x) (1, 0)) t :=
      hd2.hasFDerivAt.comp_hasDerivAt t hinj
    exact ((hclm.clm_apply (hasDerivAt_const t (0, 1))).congr_of_eventuallyEq hslice).deriv.trans
      (by simp)
  rw [hpx_t, hsymm.eq (1, 0) (0, 1)]
  exact hpt_x

/-- Under strict discharge positivity `q(t★, x) ≥ β > 0` and positive water depth `h > 0`, any
sufficiently smooth solution `(h, q)` of the forward Saint-Venant system satisfies the direct
inverse model at `t★` with `φ = q² / h` and `ζ = h + b`. -/
theorem isInverseModelAt_of_isDischargeDepthSolution
    {g a₁ a₂ tf β tStar : ℝ} {b : ℝ → ℝ} {h ζ q : ℝ → ℝ → ℝ} (hab : a₁ < a₂)
    (hsol : IsDischargeDepthSolution g a₁ a₂ tf b h q)
    (hζ : ∀ t x, ζ t x = h t x + b x)
    (htStar : tStar ∈ Set.Ioo 0 tf)
    (hpos : ∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂, 0 < h t x)
    (hqpos : HasPositiveDischargeAt a₁ a₂ β tStar q)
    (hq_c2 : ContDiffOn ℝ 2 (Function.uncurry q) (Set.Ioo 0 tf ×ˢ Set.Ioo a₁ a₂))
    (hq_cont : ContinuousOn (q tStar) (Set.Icc a₁ a₂))
    (hqt_cont : ContinuousOn (partialT q tStar) (Set.Icc a₁ a₂))
    (hζt_int : IntervalIntegrable (partialT ζ tStar) volume a₁ a₂)
    (hζtt_int : IntervalIntegrable (partialTT ζ tStar) volume a₁ a₂) :
    IsInverseModelAt g a₁ a₂ tStar ζ q (momentumFlux q h) := by
  obtain ⟨hb, hdiff, hmass, hmom⟩ := isDischargeDepthSolution_iff.mp hsol
  obtain ⟨hβ, hqβ⟩ := hqpos
  refine ⟨hq_cont, hqt_cont, hζt_int, hζtt_int, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨_, hhx, _, hqx⟩ := hdiff tStar htStar x hx
    have hζx : DifferentiableAt ℝ (ζ tStar) x := by
      have heq : ζ tStar = fun y ↦ h tStar y + b y := funext (hζ tStar)
      rw [heq]
      exact hhx.add (hb x hx)
    have hhne : h tStar x ≠ 0 := (hpos tStar htStar x hx).ne'
    have hφx : DifferentiableAt ℝ (momentumFlux q h tStar) x := by
      rw [momentumFlux_def]
      exact DifferentiableAt.div (hqx.pow 2) hhx hhne
    have hqne : q tStar x ≠ 0 := (lt_of_lt_of_le hβ (hqβ x hx)).ne'
    have hφne : momentumFlux q h tStar x ≠ 0 := by
      rw [momentumFlux_apply]
      exact div_ne_zero (pow_ne_zero 2 hqne) hhne
    exact ⟨hζx, hφx, hφne⟩
  · intro x hx
    have hsub : Set.uIcc a₁ x ⊆ Set.uIcc a₁ a₂ :=
      Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hab.le]; exact ⟨hx.1.le, hx.2.le⟩)
    have hint : IntervalIntegrable (fun y ↦ -partialT ζ tStar y) volume a₁ x :=
      (hζt_int.mono_set hsub).neg
    have hderiv : ∀ y ∈ Set.Ioo a₁ x, HasDerivAt (q tStar) (-partialT ζ tStar y) y := by
      intro y hy
      have hyI : y ∈ Set.Ioo a₁ a₂ := ⟨hy.1, hy.2.trans hx.2⟩
      obtain ⟨hht, _, _, hqx⟩ := hdiff tStar htStar y hyI
      have hζt_eq : partialT ζ tStar y = partialT h tStar y := by
        simp only [partialT_apply, hζ]
        exact (hht.hasDerivAt.add_const (b y)).deriv
      have hqy : deriv (q tStar) y = -partialT ζ tStar y := by
        have hm := hmass tStar htStar y hyI
        simp only [partialX_apply] at hm
        linarith [hζt_eq]
      exact hqy ▸ hqx.hasDerivAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le
      (hq_cont.mono (Set.Icc_subset_Icc_right hx.2.le)) hderiv hint
    rw [intervalIntegral.integral_neg] at hftc
    linarith
  · intro x hx
    have hsub : Set.uIcc a₁ x ⊆ Set.uIcc a₁ a₂ :=
      Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hab.le]; exact ⟨hx.1.le, hx.2.le⟩)
    have hint : IntervalIntegrable (fun y ↦ -partialTT ζ tStar y) volume a₁ x :=
      (hζtt_int.mono_set hsub).neg
    have hderiv : ∀ y ∈ Set.Ioo a₁ x, HasDerivAt (partialT q tStar) (-partialTT ζ tStar y) y := by
      intro y hy
      have hyI : y ∈ Set.Ioo a₁ a₂ := ⟨hy.1, hy.2.trans hx.2⟩
      have hschwarz := schwarz_partialX_partialT_eq hq_c2 htStar hyI
      have hev : (fun s ↦ deriv (fun τ ↦ ζ τ y) s) =ᶠ[𝓝 tStar] fun s ↦ -partialX q s y := by
        filter_upwards [Ioo_mem_nhds htStar.1 htStar.2] with s hs
        obtain ⟨hhs, _, _, _⟩ := hdiff s hs y hyI
        have hζs : deriv (fun τ ↦ ζ τ y) s = partialT h s y := by
          simp only [partialT_apply, hζ]
          exact (hhs.hasDerivAt.add_const (b y)).deriv
        have hm := hmass s hs y hyI
        linarith [hζs]
      have htt : partialTT ζ tStar y = -deriv (fun s ↦ partialX q s y) tStar := by
        rw [partialTT_apply, hev.deriv_eq]
        change deriv (-(fun s ↦ partialX q s y)) tStar = -deriv (fun s ↦ partialX q s y) tStar
        exact deriv.neg
      have hd : deriv (fun s ↦ partialX q s y) tStar = -partialTT ζ tStar y := by linarith
      exact hd ▸ hschwarz
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le
      (hqt_cont.mono (Set.Icc_subset_Icc_right hx.2.le)) hderiv hint
    rw [intervalIntegral.integral_neg] at hftc
    linarith
  · intro x hx
    have hmo := hmom tStar htStar x hx
    have hζ_eq : (fun y ↦ h tStar y + b y) = ζ tStar := funext fun y ↦ (hζ tStar y).symm
    rw [hζ_eq] at hmo
    have hhne : h tStar x ≠ 0 := (hpos tStar htStar x hx).ne'
    have hqne : q tStar x ≠ 0 := (lt_of_lt_of_le hβ (hqβ x hx)).ne'
    have hident : h tStar x = (q tStar x) ^ 2 * (1 / momentumFlux q h tStar x) := by
      rw [momentumFlux_apply]
      field_simp [hhne, hqne]
    have hlhs : partialX (momentumFlux q h) tStar x =
        deriv (fun y ↦ (q tStar y) ^ 2 / h tStar y) x := by
      rw [partialX_apply, momentumFlux_def]
    have hmo' : deriv (fun y ↦ (q tStar y) ^ 2 / h tStar y) x =
        -g * h tStar x * deriv (ζ tStar) x - partialT q tStar x := by linarith
    rw [hlhs, hmo', hident, partialX_apply]
    ring

/-- Exact bottom-topography recovery formula `b(x) = ζ(t★, x) - q(t★, x)² / φ(t★, x)` when
`φ = q² / h`, `ζ = h + b`, and `q(t★, x) ≠ 0`. -/
theorem reconstructedBottom_eq {b : ℝ → ℝ} {h ζ q φ : ℝ → ℝ → ℝ} {tStar x : ℝ}
    (hζ : ζ tStar x = h tStar x + b x)
    (hφ : φ tStar x = momentumFlux q h tStar x)
    (hq : q tStar x ≠ 0) :
    reconstructedBottom ζ q φ tStar x = b x := by
  rw [reconstructedBottom_apply, hφ, momentumFlux_apply, hζ, div_div_cancel₀ (pow_ne_zero 2 hq)]
  ring

/-- Time-interval extension remark: if `q` satisfies the spatially integrated continuity equation
over `(0, tf) × (a₁, a₂)`, then two discharge fields sharing the same upstream boundary data
`q(·, a₁)` and free surface elevation `ζ` coincide everywhere on `(0, tf) × (a₁, a₂)`. -/
theorem eqOn_discharge_of_integrated_continuity
    {a₁ a₂ tf : ℝ} {ζ q₁ q₂ : ℝ → ℝ → ℝ}
    (hq₁ : ∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
      q₁ t x = q₁ t a₁ - ∫ y in a₁..x, partialT ζ t y)
    (hq₂ : ∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
      q₂ t x = q₂ t a₁ - ∫ y in a₁..x, partialT ζ t y)
    (hinlet : ∀ t ∈ Set.Ioo 0 tf, q₁ t a₁ = q₂ t a₁) :
    ∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂, q₁ t x = q₂ t x := by
  intro t ht x hx
  rw [hq₁ t ht x hx, hq₂ t ht x hx, hinlet t ht]

/-- Uniqueness of the direct inverse reconstruction: for fixed single-instant surface and upstream
data at `t★`, any two positive continuous auxiliary profiles `φ₁(t★, ·), φ₂(t★, ·)` on `[a₁, a₂]`
solving the inverse ODE with the same upstream value `φ₁(t★, a₁) = φ₂(t★, a₁)` coincide on
`[a₁, a₂]` and yield the exact same reconstructed bottom topography on `(a₁, a₂)`. -/
theorem eqOn_phi_and_bottom_of_isInverseModelAt
    {g a₁ a₂ tStar : ℝ} {ζ q φ₁ φ₂ : ℝ → ℝ → ℝ} (hab : a₁ < a₂) (hg : 0 ≤ g)
    (hinv₁ : IsInverseModelAt g a₁ a₂ tStar ζ q φ₁)
    (hinv₂ : IsInverseModelAt g a₁ a₂ tStar ζ q φ₂)
    (hcont₁ : ContinuousOn (φ₁ tStar) (Set.Icc a₁ a₂))
    (hcont₂ : ContinuousOn (φ₂ tStar) (Set.Icc a₁ a₂))
    (hpos₁ : ∀ x ∈ Set.Icc a₁ a₂, 0 < φ₁ tStar x)
    (hpos₂ : ∀ x ∈ Set.Icc a₁ a₂, 0 < φ₂ tStar x)
    (hbdd : BddAbove ((fun x ↦ |partialX ζ tStar x|) '' Set.Ioo a₁ a₂))
    (hinit : φ₁ tStar a₁ = φ₂ tStar a₁) :
    Set.EqOn (φ₁ tStar) (φ₂ tStar) (Set.Icc a₁ a₂) ∧
      Set.EqOn (reconstructedBottom ζ q φ₁ tStar) (reconstructedBottom ζ q φ₂ tStar)
        (Set.Ioo a₁ a₂) := by
  obtain ⟨hq_cont, _, _, _, hdiff₁, _, _, hode₁⟩ := hinv₁
  obtain ⟨_, _, _, _, hdiff₂, _, _, hode₂⟩ := hinv₂
  have hne_Icc : (Set.Icc a₁ a₂).Nonempty := Set.nonempty_Icc.mpr hab.le
  obtain ⟨x₁, hx₁, hmin₁⟩ := isCompact_Icc.exists_isMinOn hne_Icc hcont₁
  obtain ⟨x₂, hx₂, hmin₂⟩ := isCompact_Icc.exists_isMinOn hne_Icc hcont₂
  obtain ⟨xq, hxq, hmaxq⟩ := isCompact_Icc.exists_isMaxOn hne_Icc (hq_cont.pow 2)
  obtain ⟨Mζ, hMζ⟩ := hbdd
  set Mζ' : ℝ := max Mζ 0
  set m₁ : ℝ := φ₁ tStar x₁
  set m₂ : ℝ := φ₂ tStar x₂
  set Q : ℝ := (q tStar xq) ^ 2
  have hm₁ : 0 < m₁ := hpos₁ x₁ hx₁
  have hm₂ : 0 < m₂ := hpos₂ x₂ hx₂
  have hQ : 0 ≤ Q := sq_nonneg _
  have hMζ' : 0 ≤ Mζ' := le_max_right _ _
  set K : ℝ := g * Mζ' * Q / (m₁ * m₂)
  have heq_Ioo : ∀ x ∈ Set.Ioo a₁ a₂, φ₁ tStar x = φ₂ tStar x := by
    intro x hx
    let f : ℝ → ℝ := fun y ↦ φ₁ tStar y - φ₂ tStar y
    have hf_cont : ContinuousOn f (Set.Icc a₁ a₂) := hcont₁.sub hcont₂
    have hf_a₁ : f a₁ = 0 := sub_eq_zero.mpr hinit
    have hbound_δ : ∀ δ ∈ Set.Ioo a₁ x,
        ‖f x‖ ≤ ‖f δ‖ * Real.exp (K * (x - δ)) := by
      intro δ hδ
      have hf_sub : ContinuousOn f (Set.Icc δ x) :=
        hf_cont.mono (Set.Icc_subset_Icc hδ.1.le hx.2.le)
      have hf_deriv : ∀ y ∈ Set.Ico δ x,
          HasDerivWithinAt f
            (g * partialX ζ tStar y * (q tStar y) ^ 2 * f y /
              (φ₁ tStar y * φ₂ tStar y)) (Set.Ici y) y := by
        intro y hy
        have hyI : y ∈ Set.Ioo a₁ a₂ := ⟨lt_of_lt_of_le hδ.1 hy.1, hy.2.trans hx.2⟩
        have hd₁ := (hdiff₁ y hyI).2.1.hasDerivAt
        have hd₂ := (hdiff₂ y hyI).2.1.hasDerivAt
        have hd : HasDerivAt f (partialX φ₁ tStar y - partialX φ₂ tStar y) y := by
          rw [partialX_apply, partialX_apply]
          exact hd₁.sub hd₂
        have h1ne : φ₁ tStar y ≠ 0 := (hpos₁ y ⟨hyI.1.le, hyI.2.le⟩).ne'
        have h2ne : φ₂ tStar y ≠ 0 := (hpos₂ y ⟨hyI.1.le, hyI.2.le⟩).ne'
        have hdiff_rhs : partialX φ₁ tStar y - partialX φ₂ tStar y =
            g * partialX ζ tStar y * (q tStar y) ^ 2 * f y /
              (φ₁ tStar y * φ₂ tStar y) := by
          rw [hode₁ y hyI, hode₂ y hyI]
          dsimp only [f]
          field_simp [h1ne, h2ne]
          ring
        exact (hdiff_rhs ▸ hd).hasDerivWithinAt
      have hlip : ∀ y ∈ Set.Ico δ x,
          ‖g * partialX ζ tStar y * (q tStar y) ^ 2 * f y /
            (φ₁ tStar y * φ₂ tStar y)‖ ≤ K * ‖f y‖ + 0 := by
        intro y hy
        have hyI : y ∈ Set.Ioo a₁ a₂ := ⟨lt_of_lt_of_le hδ.1 hy.1, hy.2.trans hx.2⟩
        have hyIcc : y ∈ Set.Icc a₁ a₂ := ⟨hyI.1.le, hyI.2.le⟩
        have hζ_le : |partialX ζ tStar y| ≤ Mζ' :=
          (hMζ ⟨y, hyI, rfl⟩).trans (le_max_left _ _)
        have hq_le : (q tStar y) ^ 2 ≤ Q := hmaxq hyIcc
        have h1_ge : m₁ ≤ φ₁ tStar y := hmin₁ hyIcc
        have h2_ge : m₂ ≤ φ₂ tStar y := hmin₂ hyIcc
        have h1_pos : 0 < φ₁ tStar y := lt_of_lt_of_le hm₁ h1_ge
        have h2_pos : 0 < φ₂ tStar y := lt_of_lt_of_le hm₂ h2_ge
        rw [add_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg hg, abs_of_nonneg (sq_nonneg (q tStar y)),
          abs_of_pos (mul_pos h1_pos h2_pos)]
        have hnum : g * |partialX ζ tStar y| * (q tStar y) ^ 2 ≤ g * Mζ' * Q :=
          mul_le_mul (mul_le_mul_of_nonneg_left hζ_le hg) hq_le (sq_nonneg _)
            (mul_nonneg hg hMζ')
        have hden : m₁ * m₂ ≤ φ₁ tStar y * φ₂ tStar y :=
          mul_le_mul h1_ge h2_ge hm₂.le h1_pos.le
        calc
          g * |partialX ζ tStar y| * (q tStar y) ^ 2 * |f y| / (φ₁ tStar y * φ₂ tStar y)
              = (g * |partialX ζ tStar y| * (q tStar y) ^ 2 / (φ₁ tStar y * φ₂ tStar y)) *
                  |f y| := mul_div_right_comm _ _ _
          _ ≤ (g * Mζ' * Q / (m₁ * m₂)) * |f y| := by
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              exact div_le_div₀ (mul_nonneg (mul_nonneg hg hMζ') hQ) hnum (mul_pos hm₁ hm₂) hden
          _ = K * |f y| := rfl
      have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hf_sub hf_deriv le_rfl hlip x
        ⟨hδ.2.le, le_rfl⟩
      simpa only [gronwallBound_ε0] using hgr
    have hne_bot : (𝓝[Set.Ioo a₁ x] a₁).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hx.1.ne]; exact left_mem_Icc.mpr hx.1.le)
    have htend : Tendsto (fun δ ↦ ‖f δ‖ * Real.exp (K * (x - δ)))
        (𝓝[Set.Ioo a₁ x] a₁) (𝓝 0) := by
      have hf_within : ContinuousWithinAt f (Set.Ioo a₁ x) a₁ :=
        (hf_cont a₁ ⟨le_rfl, hab.le⟩).mono
          (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right hx.2.le))
      have hf_zero : Tendsto (fun δ ↦ ‖f δ‖) (𝓝[Set.Ioo a₁ x] a₁) (𝓝 0) := by
        have hnorm : ContinuousWithinAt (fun δ ↦ ‖f δ‖) (Set.Ioo a₁ x) a₁ := hf_within.norm
        simpa only [ContinuousWithinAt, hf_a₁, norm_zero] using hnorm
      have hexp : Tendsto (fun δ ↦ Real.exp (K * (x - δ)))
          (𝓝[Set.Ioo a₁ x] a₁) (𝓝 (Real.exp (K * (x - a₁)))) := by
        have hcont : Continuous fun δ ↦ Real.exp (K * (x - δ)) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [zero_mul] using hf_zero.mul hexp
    have hle : ‖f x‖ ≤ 0 :=
      ge_of_tendsto htend
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ hδ ↦ hbound_δ δ hδ))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have heq_Icc : Set.EqOn (φ₁ tStar) (φ₂ tStar) (Set.Icc a₁ a₂) :=
    Set.EqOn.of_subset_closure heq_Ioo hcont₁ hcont₂ Set.Ioo_subset_Icc_self
      (closure_Ioo hab.ne).ge
  refine ⟨heq_Icc, fun x hx ↦ ?_⟩
  simp only [reconstructedBottom_apply, heq_Ioo x hx]

/-- Uniqueness from single-instant surface measurements `S_m(t★)`: any two positive continuous
solutions `(ζ₁, q₁, φ₁)` and `(ζ₂, q₂, φ₂)` of `IsInverseModelAt` at `t★` sharing the free
surface triple `surfaceMeasurement`, upstream discharge `(q(t★, a₁), ∂_t q(t★, a₁))`, and
upstream momentum flux `φ(t★, a₁)` coincide in `q`, `∂_t q`, `φ`, and `reconstructedBottom`. -/
theorem eqOn_phi_and_bottom_of_surfaceMeasurement
    {g a₁ a₂ tStar : ℝ} {ζ₁ ζ₂ q₁ q₂ φ₁ φ₂ : ℝ → ℝ → ℝ} (hab : a₁ < a₂) (hg : 0 ≤ g)
    (hinv₁ : IsInverseModelAt g a₁ a₂ tStar ζ₁ q₁ φ₁)
    (hinv₂ : IsInverseModelAt g a₁ a₂ tStar ζ₂ q₂ φ₂)
    (hcont₁ : ContinuousOn (φ₁ tStar) (Set.Icc a₁ a₂))
    (hcont₂ : ContinuousOn (φ₂ tStar) (Set.Icc a₁ a₂))
    (hpos₁ : ∀ x ∈ Set.Icc a₁ a₂, 0 < φ₁ tStar x)
    (hpos₂ : ∀ x ∈ Set.Icc a₁ a₂, 0 < φ₂ tStar x)
    (hbdd : BddAbove ((fun x ↦ |partialX ζ₁ tStar x|) '' Set.Ioo a₁ a₂))
    (hmeas : ∀ x ∈ Set.Ioo a₁ a₂,
      surfaceMeasurement ζ₁ tStar x = surfaceMeasurement ζ₂ tStar x)
    (hq_inlet : q₁ tStar a₁ = q₂ tStar a₁)
    (hqt_inlet : partialT q₁ tStar a₁ = partialT q₂ tStar a₁)
    (hφ_inlet : φ₁ tStar a₁ = φ₂ tStar a₁) :
    Set.EqOn (q₁ tStar) (q₂ tStar) (Set.Icc a₁ a₂) ∧
      Set.EqOn (partialT q₁ tStar) (partialT q₂ tStar) (Set.Icc a₁ a₂) ∧
      Set.EqOn (φ₁ tStar) (φ₂ tStar) (Set.Icc a₁ a₂) ∧
      Set.EqOn (reconstructedBottom ζ₁ q₁ φ₁ tStar)
        (reconstructedBottom ζ₂ q₂ φ₂ tStar) (Set.Ioo a₁ a₂) := by
  have hζ_eq : ∀ x ∈ Set.Ioo a₁ a₂, ζ₁ tStar x = ζ₂ tStar x := fun x hx ↦ by
    have h := hmeas x hx
    simp only [surfaceMeasurement_apply, Prod.mk.injEq] at h
    exact h.1
  have hζt_eq : ∀ x ∈ Set.Ioo a₁ a₂, partialT ζ₁ tStar x = partialT ζ₂ tStar x := fun x hx ↦ by
    have h := hmeas x hx
    simp only [surfaceMeasurement_apply, Prod.mk.injEq] at h
    exact h.2.1
  have hζtt_eq : ∀ x ∈ Set.Ioo a₁ a₂, partialTT ζ₁ tStar x = partialTT ζ₂ tStar x := fun x hx ↦ by
    have h := hmeas x hx
    simp only [surfaceMeasurement_apply, Prod.mk.injEq] at h
    exact h.2.2
  have hζx_eq : ∀ x ∈ Set.Ioo a₁ a₂, partialX ζ₁ tStar x = partialX ζ₂ tStar x := fun x hx ↦ by
    rw [partialX_apply, partialX_apply]
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hζ_eq)
  obtain ⟨hq₁_cont, hqt₁_cont, hζt₁_int, hζtt₁_int, hdiff₁, hq₁_eq, hqt₁_eq, _⟩ :=
    isInverseModelAt_iff.mp hinv₁
  obtain ⟨hq₂_cont, hqt₂_cont, _, _, hdiff₂, hq₂_eq, hqt₂_eq, hode₂⟩ :=
    isInverseModelAt_iff.mp hinv₂
  have hq_Ioo : Set.EqOn (q₁ tStar) (q₂ tStar) (Set.Ioo a₁ a₂) := fun x hx ↦ by
    rw [hq₁_eq x hx, hq₂_eq x hx, hq_inlet]
    have hint_eq : ∫ y in a₁..x, partialT ζ₁ tStar y = ∫ y in a₁..x, partialT ζ₂ tStar y := by
      rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hx.1.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      exact hζt_eq y ⟨hy.1, hy.2.trans hx.2⟩
    rw [hint_eq]
  have hqt_Ioo : Set.EqOn (partialT q₁ tStar) (partialT q₂ tStar) (Set.Ioo a₁ a₂) := fun x hx ↦ by
    rw [hqt₁_eq x hx, hqt₂_eq x hx, hqt_inlet]
    have hint_eq : ∫ y in a₁..x, partialTT ζ₁ tStar y = ∫ y in a₁..x, partialTT ζ₂ tStar y := by
      rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hx.1.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      exact hζtt_eq y ⟨hy.1, hy.2.trans hx.2⟩
    rw [hint_eq]
  have hq_Icc : Set.EqOn (q₁ tStar) (q₂ tStar) (Set.Icc a₁ a₂) :=
    Set.EqOn.of_subset_closure hq_Ioo hq₁_cont hq₂_cont Set.Ioo_subset_Icc_self
      (closure_Ioo hab.ne).ge
  have hqt_Icc : Set.EqOn (partialT q₁ tStar) (partialT q₂ tStar) (Set.Icc a₁ a₂) :=
    Set.EqOn.of_subset_closure hqt_Ioo hqt₁_cont hqt₂_cont Set.Ioo_subset_Icc_self
      (closure_Ioo hab.ne).ge
  have hinv₂' : IsInverseModelAt g a₁ a₂ tStar ζ₁ q₁ φ₂ := by
    rw [isInverseModelAt_iff]
    refine ⟨hq₁_cont, hqt₁_cont, hζt₁_int, hζtt₁_int, ?_, hq₁_eq, hqt₁_eq, fun x hx ↦ ?_⟩
    · intro x hx
      exact ⟨(hdiff₁ x hx).1, (hdiff₂ x hx).2.1, (hdiff₂ x hx).2.2⟩
    · rw [hode₂ x hx, ← hζx_eq x hx, ← hq_Ioo hx, ← hqt_Ioo hx]
  obtain ⟨hφ_eq, hb_eq⟩ :=
    eqOn_phi_and_bottom_of_isInverseModelAt hab hg hinv₁ hinv₂' hcont₁ hcont₂ hpos₁ hpos₂ hbdd
      hφ_inlet
  refine ⟨hq_Icc, hqt_Icc, hφ_eq, fun x hx ↦ ?_⟩
  have h1 := hb_eq hx
  simp only [reconstructedBottom_apply] at h1 ⊢
  rw [h1, hζ_eq x hx, hq_Ioo hx]

/-! ### Froude number and supercritical nondegeneracy -/

/-- Dimensionless Froude number `Fr(t, x) = u(t, x) / √(g h(t, x))`. -/
def froudeNumber (g : ℝ) (u h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  u t x / Real.sqrt (g * h t x)

theorem froudeNumber_def (g : ℝ) (u h : ℝ → ℝ → ℝ) :
    froudeNumber g u h = fun t x ↦ u t x / Real.sqrt (g * h t x) := by rfl

@[simp, grind =]
theorem froudeNumber_apply (g : ℝ) (u h : ℝ → ℝ → ℝ) (t x : ℝ) :
    froudeNumber g u h t x = u t x / Real.sqrt (g * h t x) := by rfl

/-- Global supercritical flow condition `u(t, x) > √(g h(t, x))` on `(0, tf) × (a₁, a₂)`. -/
def IsSupercriticalFlow (g a₁ a₂ tf : ℝ) (u h : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂, Real.sqrt (g * h t x) < u t x

theorem isSupercriticalFlow_def (g a₁ a₂ tf : ℝ) (u h : ℝ → ℝ → ℝ) :
    IsSupercriticalFlow g a₁ a₂ tf u h =
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂, Real.sqrt (g * h t x) < u t x) := by rfl

@[simp, grind =]
theorem isSupercriticalFlow_iff {g a₁ a₂ tf : ℝ} {u h : ℝ → ℝ → ℝ} :
    IsSupercriticalFlow g a₁ a₂ tf u h ↔
      ∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂, Real.sqrt (g * h t x) < u t x := by rfl

/-- For `g > 0` and `h(t, x) > 0`, the Froude-number criterion `Fr(t, x) > 1` is equivalent to
`u(t, x) > √(g h(t, x))`. -/
theorem froudeNumber_gt_one_iff {g : ℝ} {u h : ℝ → ℝ → ℝ} {t x : ℝ}
    (hg : 0 < g) (hh : 0 < h t x) :
    1 < froudeNumber g u h t x ↔ Real.sqrt (g * h t x) < u t x := by
  have hsqrt : 0 < Real.sqrt (g * h t x) := Real.sqrt_pos.mpr (mul_pos hg hh)
  rw [froudeNumber_apply, one_lt_div hsqrt]

/-- In any globally supercritical flow with uniform depth lower bound `h ≥ ε > 0`, the discharge
`q = h u` satisfies `q(t★, x) ≥ ε √(g ε) > 0` at every instant `t★ ∈ (0, tf)`. -/
theorem hasPositiveDischargeAt_of_isSupercriticalFlow
    {g a₁ a₂ tf ε tStar : ℝ} {u h q : ℝ → ℝ → ℝ}
    (hg : 0 < g) (hε : 0 < ε) (htStar : tStar ∈ Set.Ioo 0 tf)
    (hh : ∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂, ε ≤ h t x)
    (hq : ∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂, q t x = h t x * u t x)
    (hsup : IsSupercriticalFlow g a₁ a₂ tf u h) :
    HasPositiveDischargeAt a₁ a₂ (ε * Real.sqrt (g * ε)) tStar q := by
  refine ⟨mul_pos hε (Real.sqrt_pos.mpr (mul_pos hg hε)), fun x hx ↦ ?_⟩
  have hhx : ε ≤ h tStar x := hh tStar htStar x hx
  have hsqrt : Real.sqrt (g * ε) ≤ Real.sqrt (g * h tStar x) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hhx hg.le)
  have hu : Real.sqrt (g * ε) ≤ u tStar x := hsqrt.trans (hsup tStar htStar x hx).le
  rw [hq tStar htStar x hx]
  exact mul_le_mul hhx hu (Real.sqrt_nonneg _) (hε.le.trans hhx)

/-- Globally supercritical flow on `(0, tf) × (a₁, a₂)` with `tf > 0`, `g > 0`, and `h ≥ ε > 0`
automatically satisfies the discharge nondegeneracy assumption. -/
theorem hasDischargeNondegeneracy_of_isSupercriticalFlow
    {g a₁ a₂ tf ε : ℝ} {u h q : ℝ → ℝ → ℝ}
    (hg : 0 < g) (htf : 0 < tf) (hε : 0 < ε)
    (hh : ∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂, ε ≤ h t x)
    (hq : ∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂, q t x = h t x * u t x)
    (hsup : IsSupercriticalFlow g a₁ a₂ tf u h) :
    HasDischargeNondegeneracy a₁ a₂ tf q := by
  have htStar : tf / 2 ∈ Set.Ioo 0 tf := ⟨half_pos htf, half_lt_self htf⟩
  obtain ⟨hβ, hqβ⟩ := hasPositiveDischargeAt_of_isSupercriticalFlow hg hε htStar hh hq hsup
  exact ⟨ε * Real.sqrt (g * ε), hβ, tf / 2, htStar, hqβ⟩

/-! ### Steady-state analytic bathymetry reconstruction and discharge elimination -/

/-- In steady state (`∂_t ζ = 0`), the spatially integrated continuity equation implies that the
discharge is spatially constant equal to the upstream inlet discharge `q(a₁)`. -/
theorem steady_discharge_eq_upstream
    {a₁ a₂ tStar : ℝ} {ζ q : ℝ → ℝ → ℝ}
    (hcont_eq : ∀ x ∈ Set.Ioo a₁ a₂,
      q tStar x = q tStar a₁ - ∫ y in a₁..x, partialT ζ tStar y)
    (hsteady_ζ : ∀ y ∈ Set.Icc a₁ a₂, partialT ζ tStar y = 0) :
    ∀ x ∈ Set.Ioo a₁ a₂, q tStar x = q tStar a₁ := by
  intro x hx
  rw [hcont_eq x hx, intervalIntegral.integral_of_le hx.1.le]
  have hzero : ∫ y in Set.Ioc a₁ x, partialT ζ tStar y = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
      hsteady_ζ y ⟨hy.1.le, hy.2.trans hx.2.le⟩
  linarith

/-- Exact steady-state analytic bathymetry reconstruction: when the discharge `q₀ ≠ 0` is
spatially constant, `h > 0` and `ζ` are continuous on `[a₁, a₂]` and differentiable on `(a₁, a₂)`,
and `φ(x) = q₀² / h(x)` satisfies the steady inverse ODE `φ(x) φ'(x) = -g ζ'(x) q₀²` on
`(a₁, a₂)`, the water depth and bed profile `b = ζ - h` satisfy
`1 / h(x)² = 1 / h(a₁)² - (2 g / q₀²) (ζ(x) - ζ(a₁))` for every `x ∈ [a₁, a₂]`. -/
theorem steady_inverse_depth_sq_inv
    {g a₁ a₂ q₀ : ℝ} {b h ζ φ : ℝ → ℝ} (hab : a₁ < a₂) (hq₀ : q₀ ≠ 0)
    (hh_cont : ContinuousOn h (Set.Icc a₁ a₂))
    (hζ_cont : ContinuousOn ζ (Set.Icc a₁ a₂))
    (hφ_diff : ∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ φ x)
    (hζ_diff : ∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ ζ x)
    (hh_pos : ∀ x ∈ Set.Icc a₁ a₂, 0 < h x)
    (hφ_def : ∀ x ∈ Set.Icc a₁ a₂, φ x = q₀ ^ 2 / h x)
    (hb_def : ∀ x ∈ Set.Icc a₁ a₂, ζ x = h x + b x)
    (hode : ∀ x ∈ Set.Ioo a₁ a₂, φ x * deriv φ x = -g * (deriv ζ x * q₀ ^ 2)) :
    ∀ x ∈ Set.Icc a₁ a₂,
      1 / (h x) ^ 2 = 1 / (h a₁) ^ 2 - (2 * g / q₀ ^ 2) * (ζ x - ζ a₁) ∧
      b x = ζ x - h x := by
  let E : ℝ → ℝ := fun y ↦ (φ y) ^ 2 / 2 + g * q₀ ^ 2 * ζ y
  have hφ_cont : ContinuousOn φ (Set.Icc a₁ a₂) :=
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ q₀ ^ 2) (Set.Icc a₁ a₂)).div hh_cont
      fun y hy ↦ (hh_pos y hy).ne').congr fun y hy ↦ hφ_def y hy
  have hE_cont : ContinuousOn E (Set.Icc a₁ a₂) :=
    ((hφ_cont.pow 2).div_const 2).add (continuousOn_const.mul hζ_cont)
  have hE_deriv : ∀ y ∈ Set.Ioo a₁ a₂, HasDerivAt E 0 y := by
    intro y hy
    have hφ2 : HasDerivAt (fun z ↦ (φ z) ^ 2 / 2) (φ y * deriv φ y) y := by
      have hsq : HasDerivAt (fun z ↦ (φ z) ^ 2) (2 * φ y * deriv φ y) y := by
        convert (hφ_diff y hy).hasDerivAt.pow 2 using 1
        ring
      convert hsq.div_const 2 using 1
      ring
    have hζd : HasDerivAt (fun z ↦ g * q₀ ^ 2 * ζ z) (g * q₀ ^ 2 * deriv ζ y) y :=
      (hζ_diff y hy).hasDerivAt.const_mul (g * q₀ ^ 2)
    convert hφ2.add hζd using 1
    rw [hode y hy]
    ring
  have hE_const : ∀ x ∈ Set.Icc a₁ a₂, E x = E a₁ := by
    intro x hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hE_cont.mono (Set.Icc_subset_Icc_right hx.2))
      (fun y hy ↦ hE_deriv y ⟨hy.1, hy.2.trans_le hx.2⟩)
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  intro x hx
  have ha₁ : a₁ ∈ Set.Icc a₁ a₂ := left_mem_Icc.mpr hab.le
  have hEx := hE_const x hx
  dsimp only [E] at hEx
  rw [hφ_def x hx, hφ_def a₁ ha₁] at hEx
  have hhx : h x ≠ 0 := (hh_pos x hx).ne'
  have hha₁ : h a₁ ≠ 0 := (hh_pos a₁ ha₁).ne'
  refine ⟨?_, by linarith [hb_def x hx]⟩
  have hdiv : ((q₀ ^ 2 / h x) ^ 2 / 2 + g * q₀ ^ 2 * ζ x -
      ((q₀ ^ 2 / h a₁) ^ 2 / 2 + g * q₀ ^ 2 * ζ a₁)) * (2 / q₀ ^ 4) = 0 := by
    rw [sub_eq_zero.mpr hEx, zero_mul]
  have hsimp : ((q₀ ^ 2 / h x) ^ 2 / 2 + g * q₀ ^ 2 * ζ x -
      ((q₀ ^ 2 / h a₁) ^ 2 / 2 + g * q₀ ^ 2 * ζ a₁)) * (2 / q₀ ^ 4) =
      1 / (h x) ^ 2 - (1 / (h a₁) ^ 2 - (2 * g / q₀ ^ 2) * (ζ x - ζ a₁)) := by
    field_simp [hhx, hha₁, hq₀]
    ring
  linarith [hdiv, hsimp]

/-- Direct steady-state reduction of the inverse model (Equations (6) to (9)): if
`(ζ, q, φ)` solves `IsInverseModelAt` at `t★` with steady free surface `∂_t ζ(t★, ·) = 0`,
steady discharge `∂_t q(t★, ·) = 0`, nonzero inlet discharge `q₀ = q(t★, a₁) ≠ 0`, and
`φ(t★, ·) = q(t★, ·)² / h` for positive continuous depth `h`, then `q(t★, x) = q₀` and
`1 / h(x)² = 1 / h(a₁)² - (2 g / q₀²) (ζ(t★, x) - ζ(t★, a₁))` on `[a₁, a₂]`. -/
theorem steady_inverse_depth_sq_inv_of_isInverseModelAt
    {g a₁ a₂ tStar : ℝ} {b h : ℝ → ℝ} {ζ q φ : ℝ → ℝ → ℝ}
    (hab : a₁ < a₂) (hq₀ : q tStar a₁ ≠ 0)
    (hinv : IsInverseModelAt g a₁ a₂ tStar ζ q φ)
    (hh_cont : ContinuousOn h (Set.Icc a₁ a₂))
    (hζ_cont : ContinuousOn (ζ tStar) (Set.Icc a₁ a₂))
    (hh_pos : ∀ x ∈ Set.Icc a₁ a₂, 0 < h x)
    (hφ_def : ∀ x ∈ Set.Icc a₁ a₂, φ tStar x = (q tStar x) ^ 2 / h x)
    (hb_def : ∀ x ∈ Set.Icc a₁ a₂, ζ tStar x = h x + b x)
    (hsteady_ζ : ∀ y ∈ Set.Icc a₁ a₂, partialT ζ tStar y = 0)
    (hsteady_q : ∀ x ∈ Set.Ioo a₁ a₂, partialT q tStar x = 0) :
    (∀ x ∈ Set.Icc a₁ a₂, q tStar x = q tStar a₁) ∧
      ∀ x ∈ Set.Icc a₁ a₂,
        1 / (h x) ^ 2 =
          1 / (h a₁) ^ 2 - (2 * g / (q tStar a₁) ^ 2) * (ζ tStar x - ζ tStar a₁) ∧
          b x = ζ tStar x - h x := by
  obtain ⟨hq_cont, _, _, _, hdiff, hq_eq, _, hode⟩ := isInverseModelAt_iff.mp hinv
  have hq_Ioo : Set.EqOn (q tStar) (fun _ ↦ q tStar a₁) (Set.Ioo a₁ a₂) :=
    fun x hx ↦ steady_discharge_eq_upstream hq_eq hsteady_ζ x hx
  have hq_Icc : Set.EqOn (q tStar) (fun _ ↦ q tStar a₁) (Set.Icc a₁ a₂) :=
    Set.EqOn.of_subset_closure hq_Ioo hq_cont continuousOn_const Set.Ioo_subset_Icc_self
      (closure_Ioo hab.ne).ge
  have hsteady_ode : ∀ x ∈ Set.Ioo a₁ a₂,
      φ tStar x * deriv (φ tStar) x = -g * (deriv (ζ tStar) x * (q tStar a₁) ^ 2) := by
    intro x hx
    have hφne : φ tStar x ≠ 0 := (hdiff x hx).2.2
    have heq := hode x hx
    rw [partialX_apply, partialX_apply, hsteady_q x hx, sub_zero, hq_Ioo hx] at heq
    rw [heq]
    field_simp [hφne]
  exact ⟨hq_Icc, steady_inverse_depth_sq_inv hab hq₀ hh_cont hζ_cont
    (fun x hx ↦ (hdiff x hx).2.1) (fun x hx ↦ (hdiff x hx).1) hh_pos
    (fun x hx ↦ by rw [hφ_def x hx, hq_Icc hx]) hb_def hsteady_ode⟩

/-- Two-point steady discharge elimination: if the steady inverse relation holds at a second
location `x★` with `ζ(x★) ≠ ζ(a₁)` (and `g > 0`, `q₀ ≠ 0`, `h(a₁) > 0`, `h(x★) > 0`), then
`h(a₁)² ≠ h(x★)²` and
`q₀² = -2 g ((ζ(x★) - ζ(a₁)) h(a₁)² h(x★)²) / (h(a₁)² - h(x★)²)`. -/
theorem steady_discharge_sq_of_two_point_bed
    {g a₁ xStar q₀ : ℝ} {h ζ : ℝ → ℝ}
    (hg : 0 < g) (hq₀ : q₀ ≠ 0)
    (hha₁ : 0 < h a₁) (hhxStar : 0 < h xStar)
    (hζ_ne : ζ xStar ≠ ζ a₁)
    (hrel : 1 / (h xStar) ^ 2 = 1 / (h a₁) ^ 2 - (2 * g / q₀ ^ 2) * (ζ xStar - ζ a₁)) :
    (h a₁) ^ 2 ≠ (h xStar) ^ 2 ∧
      q₀ ^ 2 =
        -2 * g * ((ζ xStar - ζ a₁) * (h a₁) ^ 2 * (h xStar) ^ 2) /
          ((h a₁) ^ 2 - (h xStar) ^ 2) := by
  have hsub_ne : ζ xStar - ζ a₁ ≠ 0 := sub_ne_zero.mpr hζ_ne
  have hha₁_ne : h a₁ ≠ 0 := hha₁.ne'
  have hhxStar_ne : h xStar ≠ 0 := hhxStar.ne'
  have hhsq_ne : (h a₁) ^ 2 ≠ (h xStar) ^ 2 := by
    intro heq
    rw [heq] at hrel
    have h0 : (2 * g / q₀ ^ 2) * (ζ xStar - ζ a₁) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with hleft | hright
    · have h2g : 0 < 2 * g := by positivity
      have hpos_div : 0 < 2 * g / q₀ ^ 2 := div_pos h2g (sq_pos_of_ne_zero hq₀)
      exact hpos_div.ne' hleft
    · exact hsub_ne hright
  refine ⟨hhsq_ne, ?_⟩
  have hdiff_ne : (h a₁) ^ 2 - (h xStar) ^ 2 ≠ 0 := sub_ne_zero.mpr hhsq_ne
  have hmul : ((h a₁) ^ 2 - (h xStar) ^ 2) * q₀ ^ 2 =
      -2 * g * ((ζ xStar - ζ a₁) * (h a₁) ^ 2 * (h xStar) ^ 2) := by
    have hrel' : 1 / (h xStar) ^ 2 - 1 / (h a₁) ^ 2 =
        -(2 * g / q₀ ^ 2) * (ζ xStar - ζ a₁) := by linarith
    have hclear := congrArg (fun z ↦ z * ((h a₁) ^ 2 * (h xStar) ^ 2 * q₀ ^ 2)) hrel'
    field_simp [hha₁_ne, hhxStar_ne, hq₀] at hclear
    linarith
  rw [eq_div_iff hdiff_ne, mul_comm]
  exact hmul

/-- Discharge-free steady-state bathymetry reconstruction: knowing `b(a₁)` and `b(x★)` at a
second point `x★ ∈ [a₁, a₂]` where `ζ(x★) ≠ ζ(a₁)` determines `b(x)` across `[a₁, a₂]` without
using the inlet discharge `q₀`. -/
theorem steady_bottom_eq_of_two_point_bed
    {g a₁ a₂ xStar q₀ : ℝ} {b h ζ φ : ℝ → ℝ}
    (hab : a₁ < a₂) (hg : 0 < g) (hq₀ : q₀ ≠ 0)
    (hxStar : xStar ∈ Set.Icc a₁ a₂)
    (hh_cont : ContinuousOn h (Set.Icc a₁ a₂))
    (hζ_cont : ContinuousOn ζ (Set.Icc a₁ a₂))
    (hφ_diff : ∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ φ x)
    (hζ_diff : ∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ ζ x)
    (hh_pos : ∀ x ∈ Set.Icc a₁ a₂, 0 < h x)
    (hφ_def : ∀ x ∈ Set.Icc a₁ a₂, φ x = q₀ ^ 2 / h x)
    (hb_def : ∀ x ∈ Set.Icc a₁ a₂, ζ x = h x + b x)
    (hode : ∀ x ∈ Set.Ioo a₁ a₂, φ x * deriv φ x = -g * (deriv ζ x * q₀ ^ 2))
    (hζ_ne : ζ xStar ≠ ζ a₁) :
    let qSq :=
      -2 * g * ((ζ xStar - ζ a₁) * (h a₁) ^ 2 * (h xStar) ^ 2) /
        ((h a₁) ^ 2 - (h xStar) ^ 2)
    ∀ x ∈ Set.Icc a₁ a₂,
      b x = ζ x - (1 / (h a₁) ^ 2 - (2 * g / qSq) * (ζ x - ζ a₁)) ^ (-(1 / 2 : ℝ)) := by
  have hmain := steady_inverse_depth_sq_inv hab hq₀ hh_cont hζ_cont hφ_diff hζ_diff hh_pos
    hφ_def hb_def hode
  have ha₁ : a₁ ∈ Set.Icc a₁ a₂ := left_mem_Icc.mpr hab.le
  obtain ⟨_, hqSq⟩ := steady_discharge_sq_of_two_point_bed hg hq₀ (hh_pos a₁ ha₁)
    (hh_pos xStar hxStar) hζ_ne (hmain xStar hxStar).1
  intro qSq x hx
  obtain ⟨hinv_sq, hb_eq⟩ := hmain x hx
  have hqSq_eq : qSq = q₀ ^ 2 := hqSq.symm
  rw [hqSq_eq, ← hinv_sq]
  have hhx : 0 < h x := hh_pos x hx
  have hrpow : (1 / (h x) ^ 2) ^ (-(1 / 2 : ℝ)) = h x := by
    have h1 : (1 / (h x) ^ 2 : ℝ) = (h x) ^ (-2 : ℝ) := by
      rw [one_div, ← Real.rpow_natCast (h x) 2, ← Real.rpow_neg hhx.le]
      norm_num
    rw [h1, ← Real.rpow_mul hhx.le]
    norm_num
  rw [hrpow, hb_eq]

end Papers.arxiv_2510_03505
