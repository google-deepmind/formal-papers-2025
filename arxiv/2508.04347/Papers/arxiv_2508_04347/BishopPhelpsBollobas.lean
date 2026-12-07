module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Kołaczek, Vladimir Müller, "Real
   linear operators and numerical ranges", arXiv:2508.04347 (v1),
   https://arxiv.org/abs/2508.04347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04347.OrthogonalityAndSpectrum
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Analysis.Complex.ContinuousLog.AddCircle
import TauCeti.Analysis.Normed.Module.Dual.BishopPhelps
import TauCeti.Analysis.Normed.Module.Dual.Goldstine

/-!
# Spatial Numerical Range, Bishop--Phelps--Bollobás Theorem, and Spectral Inclusion

This module formalizes the first half of Section 5 of Damian Kołaczek and Vladimir Müller, *Real
linear operators and numerical ranges* (`arXiv:2508.04347v1`), together with the topological
loop-homotopy winding-number obstruction used in the disk-inclusion proofs of Sections 5 and 6.

## Main declarations

* `Papers.«arxiv-2508.04347».spatialPairSet`: the spatial numerical range index set
  `Π(X) = {(x, x^*) ∈ X × X^* | ‖x‖ = ‖x^*‖ = x^*(x) = 1}`.
* `Papers.«arxiv-2508.04347».banachNumericalRange` (**Definition 5.1**): the numerical range
  `W(Φ) = {x^*(Φ x) | (x, x^*) ∈ Π(X)}` of a real-linear operator `Φ : X →L[ℝ] X`.
* `Papers.«arxiv-2508.04347».bishop_phelps_bollobas` (**Theorem 5.2**, citing Bonsall--Duncan
  Theorem 16.1): if `‖x‖ ≤ 1`, `‖x^*‖ = 1`, and `|x^*(x) - 1| < ε² / 4`, then there exists
  `(y, y^*) ∈ Π(X)` with `‖y - x‖ < ε` and `‖y^* - x^*‖ < ε`.
* `Papers.«arxiv-2508.04347».banachNumericalRange_subset_realDual`,
  `Papers.«arxiv-2508.04347».banachNumericalRange_realDual_subset_closure`,
  `Papers.«arxiv-2508.04347».banachNumericalRange_realDual_eq_of_surjective_doubleDual`
  (**Theorem 5.3**): `W(Φ) ⊆ W(Φ^*) ⊆ closure W(Φ)`, with equality when `X` is reflexive.
* `Papers.«arxiv-2508.04347».realPointSpectrum_subset_banachNumericalRange`,
  `Papers.«arxiv-2508.04347».realApproxPointSpectrum_subset_closure_banachNumericalRange`,
  `Papers.«arxiv-2508.04347».realSpectrum_subset_closure_banachNumericalRange` (**Theorem 5.4**):
  `σ_p(Φ) ⊆ W(Φ)` and `σ(Φ) ⊆ closure W(Φ)`.
* `Papers.«arxiv-2508.04347».sphere_subset_banachNumericalRange_add` (**Lemma 5.5**):
  `{z ∈ ℂ | |z - x^*(T x)| = |x^*(A x)|} ⊆ W(T + A)` for `(x, x^*) ∈ Π(X)`.
* `Papers.«arxiv-2508.04347».not_zero_free_periodic_homotopy_neg_two_to_const`: topological
  winding-number obstruction showing no zero-free continuous `2π`-periodic homotopy connects
  `θ ↦ c * e^{-2iθ}` (`c ≠ 0`) to a constant loop.

## Source correspondence

* `main.tex` (`arXiv:2508.04347v1`, Section 5):
  - Definition 5.1: `spatialPairSet`, `banachNumericalRange`.
  - Theorem 5.2 (`main.tex:466-472`): `bishop_phelps_bollobas`.
  - Theorem 5.3: `banachNumericalRange_subset_realDual`,
    `banachNumericalRange_realDual_subset_closure`,
    `banachNumericalRange_realDual_eq_of_surjective_doubleDual`.
  - Theorem 5.4: `realPointSpectrum_subset_banachNumericalRange`,
    `realApproxPointSpectrum_subset_closure_banachNumericalRange`,
    `realSpectrum_subset_closure_banachNumericalRange`.
  - Lemma 5.5 (`main.tex:575-580`): `sphere_subset_banachNumericalRange_add`.
-/

public section

namespace Papers.arxiv_2508_04347

open Filter Function Metric Set Topology
open scoped ComplexConjugate Real

/-! ### Definition 5.1: Spatial pairs and Banach numerical range -/

section BanachNumericalRangeDefs

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The set `Π(X) = {(x, x^*) ∈ X × X^* | ‖x‖ = ‖x^*‖ = x^*(x) = 1}` of normalized dual pairs
on a complex normed space `X` (Section 5). -/
@[expose] def spatialPairSet : Set (X × StrongDual ℂ X) :=
  {p : X × StrongDual ℂ X | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ p.2 p.1 = 1}

variable {X}

@[simp]
theorem mem_spatialPairSet_iff {p : X × StrongDual ℂ X} :
    p ∈ spatialPairSet X ↔ ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ p.2 p.1 = 1 := by
  exact Iff.rfl

/-- **Definition 5.1**: The spatial numerical range `W(Φ) = {x^*(Φ x) | (x, x^*) ∈ Π(X)}` of a
continuous real-linear operator `Φ : X →L[ℝ] X`. -/
@[expose] def banachNumericalRange (Φ : X →L[ℝ] X) : Set ℂ :=
  {z : ℂ | ∃ x : X, ∃ x' : StrongDual ℂ X, (x, x') ∈ spatialPairSet X ∧ x' (Φ x) = z}

@[simp]
theorem mem_banachNumericalRange_iff (Φ : X →L[ℝ] X) (z : ℂ) :
    z ∈ banachNumericalRange Φ ↔
      ∃ x : X, ∃ x' : StrongDual ℂ X, (x, x') ∈ spatialPairSet X ∧ x' (Φ x) = z := by
  exact Iff.rfl

theorem exp_smul_mem_spatialPairSet {x : X} {x' : StrongDual ℂ X}
    (hp : (x, x') ∈ spatialPairSet X) (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I) • x,
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • x') ∈ spatialPairSet X := by
  rcases hp with ⟨hx, hx', hxx'⟩
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let v : ℂ := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hv_norm : ‖v‖ = 1 := Complex.norm_exp_ofReal_mul_I (-θ)
  have hvu : v * u = 1 := by
    dsimp only [u, v]
    rw [← Complex.exp_add]
    have hzero : ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [hzero, Complex.exp_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, hu_norm, hx, mul_one]
  · rw [norm_smul, hv_norm, hx', mul_one]
  · simp only [smul_apply, map_smul, smul_eq_mul, hxx', mul_one]
    rw [mul_comm]
    exact hvu

/-- Circular symmetry of `W(A)` for a continuous antilinear operator `A : X →L⋆[ℂ] X`
(Section 5, p. 11). -/
theorem exp_mul_mem_banachNumericalRange_antilinear (A : X →L⋆[ℂ] X) {z : ℂ}
    (hz : z ∈ banachNumericalRange (antilinearToReal A)) (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * z ∈ banachNumericalRange (antilinearToReal A) := by
  obtain ⟨x, x', hp, rfl⟩ := hz
  let v : ℂ := Complex.exp (((-(θ / 2)) : ℝ) * Complex.I)
  let v' : ℂ := Complex.exp (((-(-(θ / 2))) : ℝ) * Complex.I)
  refine ⟨v • x, v' • x', exp_smul_mem_spatialPairSet hp (-(θ / 2)), ?_⟩
  have hprod : v' * conj v = Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp only [v, v']
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp only [smul_apply, antilinearToReal_apply, map_smulₛₗ, RingHom.id_apply, smul_eq_mul]
  calc conj v * (v' * x' (A x)) = (v' * conj v) * x' (A x) := by ring
    _ = Complex.exp ((θ : ℂ) * Complex.I) * x' (A x) := by rw [hprod]

end BanachNumericalRangeDefs

/-! ### Theorem 5.2: Bishop--Phelps--Bollobás theorem -/

section BishopPhelpsBollobas

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Theorem 5.2** (`main.tex:466-472`, Bishop--Phelps--Bollobás theorem; Bonsall--Duncan
Theorem 16.1): if `‖x‖ ≤ 1`, `‖x^*‖ = 1`, and `|x^*(x) - 1| < ε² / 4`, then there exists
`(y, y^*) ∈ Π(X)` with `‖y - x‖ < ε` and `‖y^* - x^*‖ < ε`. -/
theorem bishop_phelps_bollobas {ε : ℝ} (hε : 0 < ε) {x : X} {x' : StrongDual ℂ X}
    (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ = 1) (hnear : ‖x' x - 1‖ < ε ^ 2 / 4) :
    ∃ y : X, ∃ y' : StrongDual ℂ X,
      (y, y') ∈ spatialPairSet X ∧ ‖y - x‖ < ε ∧ ‖y' - x'‖ < ε := by
  have hx'_ne : x' ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx'
    linarith
  by_cases hε_gt : 2 < ε
  · obtain ⟨w, hw⟩ := x'.exists_ne_zero hx'_ne
    have hw_ne : w ≠ 0 := by
      intro h0
      simp [h0] at hw
    let y : X := (‖w‖ : ℂ)⁻¹ • w
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    obtain ⟨y', hy'_norm, hy'_apply⟩ := exists_dual_vector ℂ y (norm_ne_zero_iff.mpr (by
      intro h0; rw [h0, norm_zero] at hy_norm; linarith))
    have hy'y : y' y = 1 := by
      rw [hy'_apply, hy_norm]
      simp
    refine ⟨y, y', ⟨hy_norm, hy'_norm, hy'y⟩, ?_, ?_⟩
    · calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hy_norm.le hx
        _ < ε := by linarith
    · calc ‖y' - x'‖ ≤ ‖y'‖ + ‖x'‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [hy'_norm, hx']
        _ < ε := by linarith
  · push Not at hε_gt
    set r : ℝ := ‖x' x - 1‖
    have hr_lt_one : r < 1 := by nlinarith
    rcases eq_or_lt_of_le (norm_nonneg (x' x - 1)) with hr0 | hr_pos
    · have hx'x : x' x = 1 := sub_eq_zero.mp (norm_eq_zero.mp hr0.symm)
      have hx_one : ‖x‖ = 1 := by
        have h1 : (1 : ℝ) ≤ ‖x‖ := by
          calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
            _ = ‖x' x‖ := by rw [hx'x]
            _ ≤ ‖x'‖ * ‖x‖ := x'.le_opNorm x
            _ = ‖x‖ := by rw [hx', one_mul]
        exact le_antisymm hx h1
      exact ⟨x, x', ⟨hx_one, hx', hx'x⟩, by simpa using hε, by simpa using hε⟩
    · let k : ℝ := Real.sqrt r
      have hk₀ : 0 < k := Real.sqrt_pos.mpr hr_pos
      have hk_sq : k ^ 2 = r := Real.sq_sqrt hr_pos.le
      have hk₁ : k < 1 := by nlinarith
      have h2k_lt : 2 * k < ε := by nlinarith
      let C : Set X := Metric.closedBall 0 1
      have hconv : Convex ℝ C := convex_closedBall 0 1
      have hC : IsComplete C := isClosed_closedBall.isComplete
      have hbdd : BddAbove ((fun z ↦ Complex.re (x' z)) '' C) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        calc Complex.re (x' z) ≤ ‖x' z‖ := Complex.re_le_norm _
          _ ≤ ‖x'‖ * ‖z‖ := x'.le_opNorm z
          _ ≤ 1 * 1 := mul_le_mul hx'.le hz (norm_nonneg z) zero_le_one
          _ = 1 := mul_one 1
      have hxC : x ∈ C := by simpa [C, Metric.mem_closedBall, dist_zero_right] using hx
      obtain ⟨y, hyC, hy_gain, h, hh_ne, hh_max, hcone⟩ :=
        hconv.exists_isMaxOn_re_of_bddAbove hC hx'_ne hbdd hk₀ hk₁ hxC
      have hy_le_one : ‖y‖ ≤ 1 := by
        simpa [C, Metric.mem_closedBall, dist_zero_right] using hyC
      have hre_x'x : 1 - r ≤ Complex.re (x' x) := by
        have habs : Complex.re (1 - x' x) ≤ r := by
          calc Complex.re (1 - x' x) ≤ ‖1 - x' x‖ := Complex.re_le_norm _
            _ = ‖x' x - 1‖ := norm_sub_rev _ _
        simp only [Complex.sub_re, Complex.one_re] at habs
        linarith
      have hre_x'y : Complex.re (x' y) ≤ 1 := by
        calc Complex.re (x' y) ≤ ‖x' y‖ := Complex.re_le_norm _
          _ ≤ ‖x'‖ * ‖y‖ := x'.le_opNorm y
          _ ≤ 1 := by nlinarith
      have hyx_le : ‖y - x‖ ≤ k := by
        simp only [hx', mul_one, RCLike.re_to_complex, map_sub] at hy_gain
        have hmul : k * ‖y - x‖ ≤ k * k := by nlinarith [hk_sq]
        exact le_of_mul_le_mul_left hmul hk₀
      have hh_norm_le : ‖h‖ ≤ Complex.re (h y) := by
        refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun z ↦ ?_
        · have h0 := hh_max (by simp [C] : (0 : X) ∈ C)
          simpa using h0
        · by_cases hz0 : z = 0
          · simp [hz0]
          · let u : ℂ := if h z = 0 then 1 else (‖h z‖ : ℂ) / h z
            have hu_norm : ‖u‖ = 1 := by
              dsimp only [u]
              split_ifs with h0
              · exact norm_one
              · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
                  div_self (norm_ne_zero_iff.mpr h0)]
            let w : X := (‖z‖⁻¹ : ℝ) • (u • z)
            have hwC : w ∈ C := by
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
                (inv_nonneg.mpr (norm_nonneg z)), norm_smul, hu_norm, one_mul,
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
            have hw_max : Complex.re (h w) ≤ Complex.re (h y) := hh_max hwC
            have hhw : h w = (‖z‖⁻¹ : ℝ) • (‖h z‖ : ℂ) := by
              dsimp only [w, u]
              rw [h.map_smul_of_tower, map_smul, smul_eq_mul]
              split_ifs with h0
              · simp [h0]
              · rw [div_mul_cancel₀ _ h0, Complex.real_smul]
            have hre_hw : Complex.re (h w) = ‖z‖⁻¹ * ‖h z‖ := by
              rw [hhw, Complex.real_smul, Complex.re_ofReal_mul, Complex.ofReal_re]
            rw [hre_hw] at hw_max
            have hmul := mul_le_mul_of_nonneg_left hw_max (norm_nonneg z)
            rwa [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0), one_mul,
              mul_comm] at hmul
      have hy_one : ‖y‖ = 1 := by
        have h1 : ‖h‖ ≤ ‖h‖ * ‖y‖ := by
          calc ‖h‖ ≤ Complex.re (h y) := hh_norm_le
            _ ≤ ‖h y‖ := Complex.re_le_norm _
            _ ≤ ‖h‖ * ‖y‖ := h.le_opNorm y
        have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
        have hle1 : 1 ≤ ‖y‖ := by nlinarith
        exact le_antisymm hy_le_one hle1
      have hhy_re_eq : Complex.re (h y) = ‖h‖ :=
        le_antisymm
          ((Complex.re_le_norm _).trans ((h.le_opNorm y).trans (by rw [hy_one, mul_one])))
          hh_norm_le
      have hhy_norm_eq : ‖h y‖ = ‖h‖ :=
        le_antisymm ((h.le_opNorm y).trans (by rw [hy_one, mul_one]))
          (hhy_re_eq ▸ Complex.re_le_norm (h y))
      have hhy_im : (h y).im = 0 := by
        have hsq : Complex.normSq (h y) = ‖h‖ ^ 2 := by
          rw [Complex.normSq_eq_norm_sq, hhy_norm_eq]
        rw [Complex.normSq_apply, hhy_re_eq] at hsq
        nlinarith [sq_nonneg (h y).im]
      have hhy_eq : h y = (‖h‖ : ℂ) := Complex.ext hhy_re_eq hhy_im
      let y' : StrongDual ℂ X := ((‖h‖ : ℂ)⁻¹) • h
      have hh_norm_ne : (‖h‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hh_ne)
      have hy'_norm : ‖y'‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg h),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh_ne)]
      have hy'y : y' y = 1 := by
        simp only [y', smul_apply, hhy_eq, smul_eq_mul, inv_mul_cancel₀ hh_norm_ne]
      obtain ⟨c, hc_pos, hc_le⟩ :=
        StrongDual.exists_pos_norm_sub_ofReal_smul_le x' h hk₀.le hk₁ hx'_ne hcone
      change ‖x' - (c : ℂ) • h‖ ≤ k * ‖x'‖ at hc_le
      rw [hx', mul_one] at hc_le
      let s : ℝ := c * ‖h‖
      have hs_eq : (c : ℂ) • h = (s : ℂ) • y' := by
        ext v
        simp only [y', s, smul_apply, smul_eq_mul, Complex.ofReal_mul]
        rw [← mul_assoc, mul_assoc (c : ℂ) (‖h‖ : ℂ), mul_inv_cancel₀ hh_norm_ne, mul_one]
      rw [hs_eq] at hc_le
      have hs_diff : |1 - s| ≤ k := by
        have h1 : |‖x'‖ - ‖(s : ℂ) • y'‖| ≤ ‖x' - (s : ℂ) • y'‖ := abs_norm_sub_norm_le _ _
        rw [hx', norm_smul, hy'_norm, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)] at h1
        exact h1.trans hc_le
      have hy'_diff : ‖y' - x'‖ < ε := by
        have h1 : ‖y' - (s : ℂ) • y'‖ ≤ k := by
          have heq : y' - (s : ℂ) • y' = ((1 - s : ℝ) : ℂ) • y' := by
            ext v
            simp only [sub_apply, smul_apply, smul_eq_mul, Complex.ofReal_sub,
              Complex.ofReal_one]
            ring
          rw [heq, norm_smul, hy'_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact hs_diff
        calc ‖y' - x'‖ ≤ ‖y' - (s : ℂ) • y'‖ + ‖(s : ℂ) • y' - x'‖ :=
              norm_sub_le_norm_sub_add_norm_sub y' ((s : ℂ) • y') x'
          _ = ‖y' - (s : ℂ) • y'‖ + ‖x' - (s : ℂ) • y'‖ := by
              rw [norm_sub_rev ((s : ℂ) • y') x']
          _ ≤ k + k := add_le_add h1 hc_le
          _ = 2 * k := by ring
          _ < ε := h2k_lt
      exact ⟨y, y', ⟨hy_one, hy'_norm, hy'y⟩, hyx_le.trans_lt (by linarith), hy'_diff⟩

end BishopPhelpsBollobas

/-! ### Theorems 5.3, 5.4, and Lemma 5.5 -/

section BanachNumericalRangeProperties

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma exists_unit_mul_mul_conj_eq (w : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u * (u * conj w) = w := by
  let u : ℂ := if w = 0 then 1 else w / (‖w‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    split_ifs with h
    · exact norm_one
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  refine ⟨u, hu_norm, ?_⟩
  dsimp only [u]
  split_ifs with h
  · simp [h]
  · have hn_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
    have hconj_n : conj (‖w‖ : ℂ) = (‖w‖ : ℂ) := Complex.conj_ofReal _
    calc (w / (‖w‖ : ℂ)) * ((w / (‖w‖ : ℂ)) * conj w)
        = (w / (‖w‖ : ℂ)) * ((w * conj w) / conj (‖w‖ : ℂ)) := by
          rw [hconj_n]; ring
      _ = (w / (‖w‖ : ℂ)) * ((‖w‖ : ℂ) ^ 2 / (‖w‖ : ℂ)) := by
          rw [Complex.mul_conj', hconj_n]
      _ = w := by field_simp [hn_ne]

private lemma exists_unit_sq_eq {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u * u = w := by
  have hw_normSq : Complex.normSq w = 1 := by
    rw [Complex.normSq_eq_norm_sq, hw, one_pow]
  have hw_re_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using hw_normSq
  have hw_re_le : |w.re| ≤ 1 := by
    nlinarith [sq_nonneg w.im, abs_le.mpr ⟨(by nlinarith : -1 ≤ w.re), (by nlinarith : w.re ≤ 1)⟩]
  let a : ℝ := Real.sqrt ((1 + w.re) / 2)
  let b : ℝ := if 0 ≤ w.im then Real.sqrt ((1 - w.re) / 2) else -Real.sqrt ((1 - w.re) / 2)
  have ha_sq : a ^ 2 = (1 + w.re) / 2 := Real.sq_sqrt (by linarith [abs_le.mp hw_re_le])
  have hb_sq : b ^ 2 = (1 - w.re) / 2 := by
    dsimp only [b]
    split_ifs
    · exact Real.sq_sqrt (by linarith [abs_le.mp hw_re_le])
    · rw [neg_sq]
      exact Real.sq_sqrt (by linarith [abs_le.mp hw_re_le])
  have hab_sq : (2 * a * b) ^ 2 = w.im ^ 2 := by
    calc (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
      _ = 4 * ((1 + w.re) / 2) * ((1 - w.re) / 2) := by rw [ha_sq, hb_sq]
      _ = 1 - w.re ^ 2 := by ring
      _ = w.im ^ 2 := by linarith
  have hab : 2 * a * b = w.im := by
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    by_cases him : 0 ≤ w.im
    · have hb_nn : 0 ≤ b := by
        dsimp only [b]
        split_ifs
        exact Real.sqrt_nonneg _
      have hprod_nn : 0 ≤ 2 * a * b := by positivity
      nlinarith
    · push Not at him
      have hb_np : b ≤ 0 := by
        dsimp only [b]
        split_ifs
        · linarith
        · exact neg_nonpos.mpr (Real.sqrt_nonneg _)
      have hprod_np : 2 * a * b ≤ 0 := by nlinarith
      nlinarith
  let u : ℂ := ⟨a, b⟩
  have hu_sq : u * u = w := by
    apply Complex.ext
    · simp only [u, Complex.mul_re]
      linarith [ha_sq, hb_sq]
    · simp only [u, Complex.mul_im]
      linarith [hab]
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      calc ‖u‖ ^ 2 = ‖u * u‖ := by rw [sq, norm_mul]
        _ = ‖w‖ := by rw [hu_sq]
        _ = 1 := hw
    nlinarith [norm_nonneg u]
  exact ⟨u, hu_norm, hu_sq⟩

/-- **Theorem 5.3 (part 1)**: `W(Φ) ⊆ W(Φ^*)` for any continuous real-linear operator
`Φ : X →L[ℝ] X`. -/
theorem banachNumericalRange_subset_realDual (Φ : X →L[ℝ] X) :
    banachNumericalRange Φ ⊆ banachNumericalRange (realDual Φ) := by
  rintro _ ⟨x, x', hp, rfl⟩
  let T : X →L[ℂ] X := Φ.complexLinearPart
  let A : X →L⋆[ℂ] X := Φ.complexAntilinearPart
  have hΦ : Φ = T.restrictScalars ℝ + antilinearToReal A :=
    eq_complexLinearPart_add_complexAntilinearPart Φ
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_mul_mul_conj_eq (conj (x' (A x)))
  let v : ℂ := conj u
  have hv_norm : ‖v‖ = 1 := by rw [RCLike.norm_conj, hu_norm]
  let y : X := v • x
  let y' : StrongDual ℂ X := u • x'
  have hy_pair : (y, y') ∈ spatialPairSet X := by
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_smul, hv_norm, hp.1, mul_one]
    · rw [norm_smul, hu_norm, hp.2.1, mul_one]
    · simp only [y, y', smul_apply, map_smul, smul_eq_mul, hp.2.2, mul_one]
      dsimp only [v]
      rw [mul_comm, Complex.mul_conj', hu_norm]
      norm_num
  let J := NormedSpace.inclusionInDoubleDual ℂ X
  have hJy_norm : ‖J y‖ = ‖y‖ := by
    refine le_antisymm (NormedSpace.double_dual_bound ℂ X y) ?_
    calc ‖y‖ = ‖(‖y‖ : ℂ)‖ := by simp
      _ = ‖y' y‖ := by rw [hy_pair.2.2, hy_pair.1]; simp
      _ = ‖J y y'‖ := rfl
      _ ≤ ‖J y‖ * ‖y'‖ := (J y).le_opNorm y'
      _ = ‖J y‖ := by rw [hy_pair.2.1, mul_one]
  refine ⟨y', J y, ⟨hy_pair.2.1, hJy_norm.trans hy_pair.1, hy_pair.2.2⟩, ?_⟩
  change realDual Φ y' y = x' (Φ x)
  rw [hΦ, realDual_add, realDual_linear, realDual_antilinear]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars',
    antilinearToReal_apply, map_add, map_smul, map_smulₛₗ, smul_eq_mul, y, y']
  have hT : v * (u * linearDual T x' x) = x' (T x) := by
    rw [linearDual_apply]
    calc v * (u * x' (T x)) = (u * conj u) * x' (T x) := by dsimp only [v]; ring
      _ = x' (T x) := by rw [Complex.mul_conj', hu_norm]; norm_num
  have hA : v * (conj u * antilinearDual A x' x) = x' (A x) := by
    rw [antilinearDual_apply]
    have h1 : u * (u * x' (A x)) = conj (x' (A x)) := by
      simpa only [starRingEnd_self_apply] using hu_eq
    have hconj := congrArg (starRingEnd ℂ) h1
    simp only [map_mul, starRingEnd_self_apply] at hconj
    calc v * (conj u * conj (x' (A x))) = conj u * (conj u * conj (x' (A x))) := rfl
      _ = x' (A x) := hconj
  calc v * (u * linearDual T x' x + conj u * antilinearDual A x' x)
      = v * (u * linearDual T x' x) + v * (conj u * antilinearDual A x' x) := by ring
    _ = x' (T x) + x' (A x) := by rw [hT, hA]

/-- **Theorem 5.3 (part 2)**: `W(Φ^*) ⊆ closure W(Φ)` for any continuous real-linear operator
`Φ : X →L[ℝ] X` on a complex Banach space `X`. -/
theorem banachNumericalRange_realDual_subset_closure [CompleteSpace X] (Φ : X →L[ℝ] X) :
    banachNumericalRange (realDual Φ) ⊆ closure (banachNumericalRange Φ) := by
  rintro lam ⟨x', x'', ⟨hx', hx'', hx''x'⟩, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := ε / (2 * ‖realDual Φ‖ + 2)
  have hδ_pos : 0 < δ := by positivity
  let φ₀ : WeakDual ℂ (StrongDual ℂ X) := (WeakDual.toStrongDual (𝕜 := ℂ)).symm x''
  have hφ₀_ball : φ₀ ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := by
    simp [φ₀, Metric.mem_closedBall, hx'']
  rw [← NormedSpace.closure_image_inclusionInDoubleDualWeak_closedBall_zero_one ℂ X,
    _root_.mem_closure_iff] at hφ₀_ball
  let f₁ : WeakDual ℂ (StrongDual ℂ X) → ℂ := fun ψ ↦ ψ x' - 1
  let f₂ : WeakDual ℂ (StrongDual ℂ X) → ℂ :=
    fun ψ ↦ ψ (realDual Φ x') - x'' (realDual Φ x')
  have hf₁ : Continuous f₁ :=
    (WeakBilin.eval_continuous (topDualPairing ℂ (StrongDual ℂ X)) x').sub continuous_const
  have hf₂ : Continuous f₂ :=
    (WeakBilin.eval_continuous (topDualPairing ℂ (StrongDual ℂ X))
      (realDual Φ x')).sub continuous_const
  let U : Set (WeakDual ℂ (StrongDual ℂ X)) :=
    {ψ | ‖f₁ ψ‖ < δ ^ 2 / 4 ∧ ‖f₂ ψ‖ < δ}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_norm.comp hf₁) continuous_const).inter
      (isOpen_lt (continuous_norm.comp hf₂) continuous_const)
  have hφ₀_U : φ₀ ∈ U := by
    simp [U, f₁, f₂, φ₀, hx''x', hδ_pos]
  obtain ⟨_, hU_mem, ⟨_, ⟨x, hx_ball, rfl⟩, rfl⟩⟩ := hφ₀_ball U hU_open hφ₀_U
  rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
  obtain ⟨hnear1, hnear2⟩ := hU_mem
  have hnear1' : ‖x' x - 1‖ < δ ^ 2 / 4 := hnear1
  have hnear2' : ‖realDual Φ x' x - x'' (realDual Φ x')‖ < δ := hnear2
  obtain ⟨y, y', hy_pair, hyx, hy'x'⟩ := bishop_phelps_bollobas hδ_pos hx_ball hx' hnear1'
  let T : X →L[ℂ] X := Φ.complexLinearPart
  let A : X →L⋆[ℂ] X := Φ.complexAntilinearPart
  have hΦ : Φ = T.restrictScalars ℝ + antilinearToReal A :=
    eq_complexLinearPart_add_complexAntilinearPart Φ
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_mul_mul_conj_eq (y' (A y))
  let v : ℂ := conj u
  have hv_norm : ‖v‖ = 1 := by rw [RCLike.norm_conj, hu_norm]
  let z : X := u • y
  let z' : StrongDual ℂ X := v • y'
  have hz_pair : (z, z') ∈ spatialPairSet X := by
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_smul, hu_norm, hy_pair.1, mul_one]
    · rw [norm_smul, hv_norm, hy_pair.2.1, mul_one]
    · simp only [z, z', smul_apply, map_smul, smul_eq_mul, hy_pair.2.2, mul_one]
      calc u * v = u * conj u := rfl
        _ = 1 := by rw [Complex.mul_conj', hu_norm]; norm_num
  have hz_eq_dual : z' (Φ z) = realDual Φ y' y := by
    rw [hΦ, realDual_add, realDual_linear, realDual_antilinear]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars',
      antilinearToReal_apply, map_add, map_smul, map_smulₛₗ, smul_eq_mul, z, z', v]
    have hT : u * (conj u * y' (T y)) = y' (T y) := by
      calc u * (conj u * y' (T y)) = (u * conj u) * y' (T y) := by ring
        _ = y' (T y) := by rw [Complex.mul_conj', hu_norm]; norm_num
    have hA : conj u * (conj u * y' (A y)) = conj (y' (A y)) := by
      have hconj := congrArg (starRingEnd ℂ) hu_eq
      simpa only [map_mul, starRingEnd_self_apply] using hconj
    rw [hT, hA, linearDual_apply, antilinearDual_apply]
  refine ⟨z' (Φ z), ⟨z, z', hz_pair, rfl⟩, ?_⟩
  rw [dist_eq_norm, norm_sub_rev, hz_eq_dual]
  have hdecomp : realDual Φ y' y - x'' (realDual Φ x') =
      realDual Φ y' (y - x) + realDual Φ (y' - x') x +
        (realDual Φ x' x - x'' (realDual Φ x')) := by
    simp only [map_sub, sub_apply]
    abel
  have h1 : ‖realDual Φ y' (y - x)‖ ≤ ‖realDual Φ‖ * δ := by
    calc ‖realDual Φ y' (y - x)‖ ≤ ‖realDual Φ y'‖ * ‖y - x‖ := (realDual Φ y').le_opNorm _
      _ ≤ (‖realDual Φ‖ * ‖y'‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right ((realDual Φ).le_opNorm y') (norm_nonneg _)
      _ = ‖realDual Φ‖ * ‖y - x‖ := by rw [hy_pair.2.1, mul_one]
      _ ≤ ‖realDual Φ‖ * δ := mul_le_mul_of_nonneg_left hyx.le (norm_nonneg _)
  have h2 : ‖realDual Φ (y' - x') x‖ ≤ ‖realDual Φ‖ * δ := by
    calc ‖realDual Φ (y' - x') x‖ ≤ ‖realDual Φ (y' - x')‖ * ‖x‖ :=
          (realDual Φ (y' - x')).le_opNorm x
      _ ≤ (‖realDual Φ‖ * ‖y' - x'‖) * 1 :=
          mul_le_mul ((realDual Φ).le_opNorm _) hx_ball (norm_nonneg _) (by positivity)
      _ = ‖realDual Φ‖ * ‖y' - x'‖ := mul_one _
      _ ≤ ‖realDual Φ‖ * δ := mul_le_mul_of_nonneg_left hy'x'.le (norm_nonneg _)
  have hbound : ‖realDual Φ y' y - x'' (realDual Φ x')‖ <
      ‖realDual Φ‖ * δ + ‖realDual Φ‖ * δ + δ := by
    calc ‖realDual Φ y' y - x'' (realDual Φ x')‖
        ≤ ‖realDual Φ y' (y - x) + realDual Φ (y' - x') x‖ +
            ‖realDual Φ x' x - x'' (realDual Φ x')‖ := by
          rw [hdecomp]
          exact norm_add_le _ _
      _ ≤ (‖realDual Φ y' (y - x)‖ + ‖realDual Φ (y' - x') x‖) +
            ‖realDual Φ x' x - x'' (realDual Φ x')‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ < ‖realDual Φ‖ * δ + ‖realDual Φ‖ * δ + δ := by linarith
  have hδ_eps : ‖realDual Φ‖ * δ + ‖realDual Φ‖ * δ + δ < ε := by
    have heq : ‖realDual Φ‖ * δ + ‖realDual Φ‖ * δ + δ =
        ε * ((2 * ‖realDual Φ‖ + 1) / (2 * ‖realDual Φ‖ + 2)) := by
      dsimp only [δ]
      ring
    rw [heq]
    have hfrac : (2 * ‖realDual Φ‖ + 1) / (2 * ‖realDual Φ‖ + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    nlinarith
  exact hbound.trans hδ_eps

/-- **Theorem 5.3 (part 3)**: If `X` is reflexive (`Surjective (inclusionInDoubleDual ℂ X)`), then
`W(Φ^*) = W(Φ)`. -/
theorem banachNumericalRange_realDual_eq_of_surjective_doubleDual (Φ : X →L[ℝ] X)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    banachNumericalRange (realDual Φ) = banachNumericalRange Φ := by
  refine subset_antisymm ?_ (banachNumericalRange_subset_realDual Φ)
  rintro _ ⟨x', x'', ⟨hx', hx'', hx''x'⟩, rfl⟩
  obtain ⟨x, rfl⟩ := hrefl x''
  let J := NormedSpace.inclusionInDoubleDual ℂ X
  have hx_ne : x ≠ 0 := by
    intro h0
    simp [h0] at hx''
  have hJx_norm : ‖J x‖ = ‖x‖ := by
    refine le_antisymm (NormedSpace.double_dual_bound ℂ X x) ?_
    obtain ⟨f, hf_norm, hf_apply⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx_ne)
    calc ‖x‖ = ‖(‖x‖ : ℂ)‖ := by simp
      _ = ‖f x‖ := (congrArg norm hf_apply).symm
      _ = ‖J x f‖ := rfl
      _ ≤ ‖J x‖ * ‖f‖ := (J x).le_opNorm f
      _ = ‖J x‖ := by rw [hf_norm, mul_one]
  have hx_norm : ‖x‖ = 1 := hJx_norm.symm.trans hx''
  have hx'x : x' x = 1 := hx''x'
  let T : X →L[ℂ] X := Φ.complexLinearPart
  let A : X →L⋆[ℂ] X := Φ.complexAntilinearPart
  have hΦ : Φ = T.restrictScalars ℝ + antilinearToReal A :=
    eq_complexLinearPart_add_complexAntilinearPart Φ
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_mul_mul_conj_eq (x' (A x))
  let v : ℂ := conj u
  have hv_norm : ‖v‖ = 1 := by rw [RCLike.norm_conj, hu_norm]
  let z : X := u • x
  let z' : StrongDual ℂ X := v • x'
  have hz_pair : (z, z') ∈ spatialPairSet X := by
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_smul, hu_norm, hx_norm, mul_one]
    · rw [norm_smul, hv_norm, hx', mul_one]
    · simp only [z, z', smul_apply, map_smul, smul_eq_mul, hx'x, mul_one]
      calc u * v = u * conj u := rfl
        _ = 1 := by rw [Complex.mul_conj', hu_norm]; norm_num
  refine ⟨z, z', hz_pair, ?_⟩
  change (v • x') (Φ (u • x)) = realDual Φ x' x
  rw [hΦ, realDual_add, realDual_linear, realDual_antilinear]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars',
    antilinearToReal_apply, map_add, map_smul, map_smulₛₗ, smul_eq_mul, v]
  have hT : u * (conj u * x' (T x)) = x' (T x) := by
    calc u * (conj u * x' (T x)) = (u * conj u) * x' (T x) := by ring
      _ = x' (T x) := by rw [Complex.mul_conj', hu_norm]; norm_num
  have hA : conj u * (conj u * x' (A x)) = conj (x' (A x)) := by
    have hconj := congrArg (starRingEnd ℂ) hu_eq
    simpa only [map_mul, starRingEnd_self_apply] using hconj
  rw [hT, hA, linearDual_apply, antilinearDual_apply]

/-- **Theorem 5.4 (i)**: `σ_p(Φ) ⊆ W(Φ)` for any continuous real-linear operator
`Φ : X →L[ℝ] X`. -/
theorem realPointSpectrum_subset_banachNumericalRange (Φ : X →L[ℝ] X) :
    realPointSpectrum Φ ⊆ banachNumericalRange Φ := by
  rintro lam hlam
  rw [mem_realPointSpectrum_iff, injective_iff_map_eq_zero] at hlam
  push Not at hlam
  obtain ⟨v, hv_eq, hv_ne⟩ := hlam
  have hv_Phi : Φ v = lam • v := by
    have hsub : Φ v - lam • v = 0 := hv_eq
    exact sub_eq_zero.mp hsub
  let x : X := (‖v‖ : ℂ)⁻¹ • v
  have hv_norm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ hv_norm_ne]
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx_norm
    linarith
  obtain ⟨x', hx'_norm, hx'x_apply⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx_ne)
  have hx'x : x' x = 1 := by
    rw [hx'x_apply, hx_norm]
    simp
  refine ⟨x, x', ⟨hx_norm, hx'_norm, hx'x⟩, ?_⟩
  have hx_real : x = (‖v‖⁻¹ : ℝ) • v := by
    change (‖v‖ : ℂ)⁻¹ • v = ((‖v‖⁻¹ : ℝ) : ℂ) • v
    rw [Complex.ofReal_inv]
  have hΦx : Φ x = lam • x := by
    calc Φ x = Φ ((‖v‖⁻¹ : ℝ) • v) := by rw [hx_real]
      _ = (‖v‖⁻¹ : ℝ) • Φ v := Φ.map_smul _ _
      _ = ((‖v‖⁻¹ : ℝ) : ℂ) • (lam • v) := by rw [hv_Phi]; rfl
      _ = lam • (((‖v‖⁻¹ : ℝ) : ℂ) • v) := smul_comm _ _ _
      _ = lam • ((‖v‖⁻¹ : ℝ) • v) := rfl
      _ = lam • x := by rw [← hx_real]
  rw [hΦx, map_smul, hx'x, smul_eq_mul, mul_one]

/-- **Theorem 5.4 (ii, part 1)**: `σ_{ap}(Φ) ⊆ closure W(Φ)`. -/
theorem realApproxPointSpectrum_subset_closure_banachNumericalRange (Φ : X →L[ℝ] X) :
    realApproxPointSpectrum Φ ⊆ closure (banachNumericalRange Φ) := by
  rintro lam hlam
  rw [Metric.mem_closure_iff]
  intro ε hε
  rw [mem_realApproxPointSpectrum_iff] at hlam
  push Not at hlam
  obtain ⟨w, hw⟩ := hlam (ε / 2) (by positivity)
  have hw_ne : w ≠ 0 := by
    intro h0
    simp [h0] at hw
  have hw_norm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  let x : X := (‖w‖ : ℂ)⁻¹ • w
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
      inv_mul_cancel₀ hw_norm_ne]
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx_norm
    linarith
  obtain ⟨x', hx'_norm, hx'x_apply⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx_ne)
  have hx'x : x' x = 1 := by
    rw [hx'x_apply, hx_norm]
    simp
  let Ψ := Φ - lam • ContinuousLinearMap.id ℝ X
  have hx_real : x = (‖w‖⁻¹ : ℝ) • w := by
    change (‖w‖ : ℂ)⁻¹ • w = ((‖w‖⁻¹ : ℝ) : ℂ) • w
    rw [Complex.ofReal_inv]
  have hΨx : ‖Ψ x‖ < ε / 2 := by
    have hscale : Ψ x = (‖w‖⁻¹ : ℝ) • Ψ w := by
      rw [hx_real, Ψ.map_smul]
    rw [hscale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w))]
    calc ‖w‖⁻¹ * ‖Ψ w‖ < ‖w‖⁻¹ * (ε / 2 * ‖w‖) :=
          mul_lt_mul_of_pos_left hw (inv_pos.mpr (norm_pos_iff.mpr hw_ne))
      _ = ε / 2 := by field_simp [hw_norm_ne]
  refine ⟨x' (Φ x), ⟨x, x', ⟨hx_norm, hx'_norm, hx'x⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hdiff : x' (Φ x) - lam = x' (Ψ x) := by
    simp [Ψ, map_sub, map_smul, hx'x]
  rw [hdiff]
  calc ‖x' (Ψ x)‖ ≤ ‖x'‖ * ‖Ψ x‖ := x'.le_opNorm _
    _ = ‖Ψ x‖ := by rw [hx'_norm, one_mul]
    _ < ε / 2 := hΨx
    _ < ε := half_lt_self hε

/-- **Theorem 5.4 (ii, part 2)**: `σ_{sur}(Φ) ⊆ closure W(Φ)` on a complex Banach space `X`. -/
theorem realSurjectiveSpectrum_subset_closure_banachNumericalRange [CompleteSpace X]
    (Φ : X →L[ℝ] X) :
    realSurjectiveSpectrum Φ ⊆ closure (banachNumericalRange Φ) := by
  rw [← realApproxPointSpectrum_realDual]
  exact (realApproxPointSpectrum_subset_closure_banachNumericalRange (realDual Φ)).trans
    (closure_minimal (banachNumericalRange_realDual_subset_closure Φ) isClosed_closure)

/-- **Theorem 5.4 (ii)**: `σ(Φ) ⊆ closure W(Φ)` for any continuous real-linear operator
`Φ : X →L[ℝ] X` on a complex Banach space `X`. -/
theorem realSpectrum_subset_closure_banachNumericalRange [CompleteSpace X] (Φ : X →L[ℝ] X) :
    realSpectrum Φ ⊆ closure (banachNumericalRange Φ) := by
  rw [realSpectrum_eq_approx_union_surjective]
  exact union_subset (realApproxPointSpectrum_subset_closure_banachNumericalRange Φ)
    (realSurjectiveSpectrum_subset_closure_banachNumericalRange Φ)

/-- **Lemma 5.5** (`main.tex:575-580`): For any `T : X →L[ℂ] X`, `A : X →L⋆[ℂ] X`, and
`(x, x^*) ∈ Π(X)`, the circle `{z ∈ ℂ | ‖z - x^*(T x)‖ = ‖x^*(A x)‖}` is contained in
`W(T + A)`. -/
theorem sphere_subset_banachNumericalRange_add (T : X →L[ℂ] X) (A : X →L⋆[ℂ] X)
    {x : X} {x' : StrongDual ℂ X} (hp : (x, x') ∈ spatialPairSet X) :
    Metric.sphere (x' (T x)) ‖x' (A x)‖ ⊆
      banachNumericalRange (T.restrictScalars ℝ + antilinearToReal A) := by
  intro z hz
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  by_cases hA0 : x' (A x) = 0
  · rw [hA0, norm_zero, norm_eq_zero, sub_eq_zero] at hz
    subst hz
    refine ⟨x, x', hp, ?_⟩
    simp [hA0]
  · let w : ℂ := (z - x' (T x)) / x' (A x)
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_div, hz, div_self (norm_ne_zero_iff.mpr hA0)]
    obtain ⟨u, hu_norm, hu_sq⟩ := exists_unit_sq_eq hw_norm
    let v : ℂ := conj u
    have hv_norm : ‖v‖ = 1 := by rw [RCLike.norm_conj, hu_norm]
    let y : X := v • x
    let y' : StrongDual ℂ X := u • x'
    have hy_pair : (y, y') ∈ spatialPairSet X := by
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_smul, hv_norm, hp.1, mul_one]
      · rw [norm_smul, hu_norm, hp.2.1, mul_one]
      · simp only [y, y', smul_apply, map_smul, smul_eq_mul, hp.2.2, mul_one]
        dsimp only [v]
        rw [mul_comm, Complex.mul_conj', hu_norm]
        norm_num
    refine ⟨y, y', hy_pair, ?_⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars',
      antilinearToReal_apply, map_add, map_smul, map_smulₛₗ, smul_eq_mul, y, y']
    have hT : v * (u * x' (T x)) = x' (T x) := by
      calc v * (u * x' (T x)) = (u * conj u) * x' (T x) := by dsimp only [v]; ring
        _ = x' (T x) := by rw [Complex.mul_conj', hu_norm]; norm_num
    have hA : conj v * (u * x' (A x)) = z - x' (T x) := by
      have hconj_v : conj v = u := starRingEnd_self_apply u
      calc conj v * (u * x' (A x)) = (u * u) * x' (A x) := by rw [hconj_v]; ring
        _ = w * x' (A x) := by rw [hu_sq]
        _ = z - x' (T x) := div_mul_cancel₀ _ hA0
    calc v * (u * x' (T x)) + conj v * (u * x' (A x))
        = x' (T x) + (z - x' (T x)) := by rw [hT, hA]
      _ = z := by ring

end BanachNumericalRangeProperties

/-! ### Topological loop-homotopy winding-number obstruction -/

section HomotopyWindingNumber

/-- Two continuous `2π`-periodic loops `f, g : ℝ → ℂ` with `‖g θ - f θ‖ < ‖g θ‖` for all `θ` are
connected by the zero-free straight-line homotopy `H t θ = (1 - t) * g θ + t * f θ`. -/
theorem zero_free_straight_line_homotopy {f g : ℝ → ℂ} (hfg : ∀ θ : ℝ, ‖g θ - f θ‖ < ‖g θ‖) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ,
      ((1 - t : ℝ) : ℂ) * g θ + (t : ℂ) * f θ ≠ 0 := by
  intro t ht θ h0
  rcases ht with ⟨ht0, ht1⟩
  have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hdiff : g θ = (t : ℂ) * (g θ - f θ) := by
    have h1 : ((1 - t : ℝ) : ℂ) * g θ + (t : ℂ) * f θ =
        g θ - (t : ℂ) * (g θ - f θ) := by
      push_cast
      ring
    rw [h1] at h0
    exact sub_eq_zero.mp h0
  have hnorm : ‖g θ‖ ≤ t * ‖g θ - f θ‖ := by
    calc ‖g θ‖ = ‖(t : ℂ) * (g θ - f θ)‖ := congrArg norm hdiff
      _ = t * ‖g θ - f θ‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      _ ≤ t * ‖g θ - f θ‖ := le_rfl
  have hlt := hfg θ
  nlinarith [norm_nonneg (g θ - f θ)]

/-- **Winding-number homotopy obstruction**: There is no zero-free continuous homotopy
`H : ℝ → ℝ → ℂ` on `[0, 1] × ℝ`, `2π`-periodic in the second argument, connecting
`θ ↦ c * exp (-2 i θ)` (`c ≠ 0`) at `t = 0` to a constant loop at `t = 1`. -/
theorem not_zero_free_periodic_homotopy_neg_two_to_const {H : ℝ → ℝ → ℂ}
    (hH_cont : Continuous (Function.uncurry H))
    (hH_per : ∀ t θ : ℝ, H t (θ + 2 * Real.pi) = H t θ)
    (hH_nz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, H t θ ≠ 0)
    {c c' : ℂ} (hc : c ≠ 0)
    (hH0 : ∀ θ : ℝ, H 0 θ = c * Complex.exp (-2 * (θ : ℂ) * Complex.I))
    (hH1 : ∀ θ : ℝ, H 1 θ = c') : False := by
  have hT_pos : 0 < 2 * Real.pi := by positivity
  have hT_ne : (2 * Real.pi : ℝ) ≠ 0 := hT_pos.ne'
  have : Fact (0 < 2 * Real.pi) := ⟨hT_pos⟩
  have hper : ∀ t : ℝ, Function.Periodic (H t) (2 * Real.pi) := fun t θ ↦ hH_per t θ
  let g : ℝ → AddCircle (2 * Real.pi) → ℂ := fun t ↦ (hper t).lift
  have hg_cont : ∀ t : ℝ, Continuous (g t) := by
    intro t
    refine (QuotientAddGroup.isQuotientMap_mk
      (AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff.mpr ?_
    have hcomp : g t ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)) = H t :=
      funext fun θ ↦ (hper t).lift_coe θ
    rw [hcomp]
    exact hH_cont.comp (continuous_const.prodMk continuous_id)
  have hg_nz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : AddCircle (2 * Real.pi), g t x ≠ 0 := by
    intro t ht x
    induction x using QuotientAddGroup.induction_on with | H θ =>
    dsimp only [g]
    rw [Function.Periodic.lift_coe]
    exact hH_nz t ht θ
  have hdeg_exists : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ d : ℤ, TauCeti.HasContinuousLogOn
        (fun x : AddCircle (2 * Real.pi) ↦ g t x / fourier d x) Set.univ :=
    fun t ht ↦ TauCeti.exists_hasContinuousLogOn_div_fourier (hg_cont t) (hg_nz t ht)
  let deg : Set.Icc (0 : ℝ) 1 → ℤ := fun t ↦ (hdeg_exists t.1 t.2).choose
  have hdeg_spec : ∀ t : Set.Icc (0 : ℝ) 1,
      TauCeti.HasContinuousLogOn
        (fun x : AddCircle (2 * Real.pi) ↦ g t.1 x / fourier (deg t) x) Set.univ :=
    fun t ↦ (hdeg_exists t.1 t.2).choose_spec
  have hdeg_loc : IsLocallyConstant deg := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨t₀, ht₀⟩
    have hK_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, Set.left_mem_Icc.mpr hT_pos.le⟩
    have hnorm_cont : ContinuousOn (fun θ : ℝ ↦ ‖H t₀ θ‖) (Set.Icc 0 (2 * Real.pi)) :=
      (continuous_norm.comp (hH_cont.comp (continuous_const.prodMk continuous_id))).continuousOn
    obtain ⟨θ_min, _, hθ_min⟩ := isCompact_Icc.exists_isMinOn hK_ne hnorm_cont
    let δ₀ : ℝ := ‖H t₀ θ_min‖
    have hδ₀_pos : 0 < δ₀ := norm_pos_iff.mpr (hH_nz t₀ ht₀ θ_min)
    have hlow_Icc : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), δ₀ ≤ ‖H t₀ θ‖ :=
      fun θ hθ ↦ hθ_min hθ
    have hmod_spec : ∀ θ : ℝ, ∃ θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        (θ' : AddCircle (2 * Real.pi)) = (θ : AddCircle (2 * Real.pi)) := by
      intro θ
      let k : ℤ := ⌊θ / (2 * Real.pi)⌋
      refine ⟨θ - (k : ℝ) * (2 * Real.pi), ?_, ?_⟩
      · have hfl : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
        have hlt : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        rw [le_div_iff₀ hT_pos] at hfl
        rw [div_lt_iff₀ hT_pos] at hlt
        exact ⟨by linarith, by linarith⟩
      · rw [QuotientAddGroup.eq_iff_sub_mem]
        refine ⟨-k, ?_⟩
        simp only [zsmul_eq_mul, Int.cast_neg]
        ring
    have hlow_all : ∀ θ : ℝ, δ₀ ≤ ‖H t₀ θ‖ := by
      intro θ
      obtain ⟨θ', hθ'_mem, hcoe⟩ := hmod_spec θ
      have hper_eq : H t₀ θ' = H t₀ θ := by
        have h1 : g t₀ (θ' : AddCircle (2 * Real.pi)) = g t₀ (θ : AddCircle (2 * Real.pi)) :=
          congrArg (g t₀) hcoe
        simpa only [g, Function.Periodic.lift_coe] using h1
      rw [← hper_eq]
      exact hlow_Icc θ' hθ'_mem
    let box : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 (2 * Real.pi)
    have hunif : UniformContinuousOn (Function.uncurry H) box :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨η, hη_pos, hη⟩ := hunif δ₀ hδ₀_pos
    rw [Metric.eventually_nhds_iff]
    refine ⟨η, hη_pos, ?_⟩
    rintro ⟨t, ht⟩ hdist
    rw [Subtype.dist_eq, Real.dist_eq] at hdist
    have hclose_all : ∀ θ : ℝ, ‖H t θ - H t₀ θ‖ < δ₀ := by
      intro θ
      obtain ⟨θ', hθ'_mem, hcoe⟩ := hmod_spec θ
      have hper_t : H t θ' = H t θ := by
        simpa only [g, Function.Periodic.lift_coe] using congrArg (g t) hcoe
      have hper_t₀ : H t₀ θ' = H t₀ θ := by
        simpa only [g, Function.Periodic.lift_coe] using congrArg (g t₀) hcoe
      rw [← hper_t, ← hper_t₀, ← dist_eq_norm]
      refine hη (t, θ') ⟨ht, hθ'_mem⟩ (t₀, θ') ⟨ht₀, hθ'_mem⟩ ?_
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · simpa [Real.dist_eq] using hdist
      · simpa [Real.dist_eq] using hη_pos
    have hslit : Set.MapsTo (fun x : AddCircle (2 * Real.pi) ↦ g t x / g t₀ x)
        Set.univ Complex.slitPlane := by
      intro x _
      induction x using QuotientAddGroup.induction_on with | H θ =>
      simp only [g, Function.Periodic.lift_coe]
      have hgt₀_ne : H t₀ θ ≠ 0 := hH_nz t₀ ht₀ θ
      have hdiv_lt : ‖H t θ / H t₀ θ - 1‖ < 1 := by
        have heq : H t θ / H t₀ θ - 1 = (H t θ - H t₀ θ) / H t₀ θ := by
          field_simp [hgt₀_ne]
        rw [heq, norm_div, div_lt_one (norm_pos_iff.mpr hgt₀_ne)]
        exact (hclose_all θ).trans_le (hlow_all θ)
      rw [Complex.mem_slitPlane_iff]
      left
      have hre_diff : (1 : ℝ) - (H t θ / H t₀ θ).re ≤ ‖H t θ / H t₀ θ - 1‖ := by
        calc (1 : ℝ) - (H t θ / H t₀ θ).re = (1 - H t θ / H t₀ θ).re := by simp
          _ ≤ ‖1 - H t θ / H t₀ θ‖ := Complex.re_le_norm _
          _ = ‖H t θ / H t₀ θ - 1‖ := norm_sub_rev _ _
      linarith
    have hratio_log : TauCeti.HasContinuousLogOn
        (fun x : AddCircle (2 * Real.pi) ↦ g t x / g t₀ x) Set.univ :=
      TauCeti.hasContinuousLogOn_of_mapsTo_slitPlane
        ((hg_cont t).div (hg_cont t₀) (hg_nz t₀ ht₀)).continuousOn hslit
    have hprod_log : TauCeti.HasContinuousLogOn
        (fun x : AddCircle (2 * Real.pi) ↦ g t x / fourier (deg ⟨t₀, ht₀⟩) x) Set.univ := by
      refine (hratio_log.mul (hdeg_spec ⟨t₀, ht₀⟩)).congr fun x _ ↦ ?_
      have hgt₀ : g t₀ x ≠ 0 := hg_nz t₀ ht₀ x
      field_simp [hgt₀]
    exact TauCeti.eq_of_hasContinuousLogOn_div_fourier hT_ne (hdeg_spec ⟨t, ht⟩) hprod_log
  let p0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let p1 : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have hdeg_eq : deg p0 = deg p1 :=
    hdeg_loc.apply_eq_of_isPreconnected isPreconnected_Icc
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hdeg0 : deg p0 = (-2 : ℤ) := by
    refine TauCeti.eq_of_hasContinuousLogOn_div_fourier hT_ne (hdeg_spec p0) ?_
    refine TauCeti.hasContinuousLogOn_iff.mpr ⟨fun _ ↦ Complex.log c, continuousOn_const, ?_⟩
    intro x _
    induction x using QuotientAddGroup.induction_on with | H θ =>
    dsimp only [p0, g]
    rw [Function.Periodic.lift_coe, hH0, fourier_coe_apply]
    have hT_c : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_ne
    have hexp_eq : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-2 : ℤ) * ↑θ / ↑(2 * Real.pi)) =
        Complex.exp (-2 * ↑θ * Complex.I) := by
      congr 1
      push_cast
      field_simp [hT_c]
    rw [hexp_eq, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _), Complex.exp_log hc]
  have hc'_ne : c' ≠ 0 := by
    have h1 := hH_nz 1 (Set.right_mem_Icc.mpr zero_le_one) 0
    rwa [hH1] at h1
  have hdeg1 : deg p1 = (0 : ℤ) := by
    refine TauCeti.eq_of_hasContinuousLogOn_div_fourier hT_ne (hdeg_spec p1) ?_
    refine TauCeti.hasContinuousLogOn_iff.mpr ⟨fun _ ↦ Complex.log c', continuousOn_const, ?_⟩
    intro x _
    induction x using QuotientAddGroup.induction_on with | H θ =>
    simp [p1, g, Function.Periodic.lift_coe, hH1, Complex.exp_log hc'_ne]
  omega

end HomotopyWindingNumber

end Papers.arxiv_2508_04347
