module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2509_08072.DensityEstimates

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transverse Force-Field Counterexample for the Non-Decaying $L^1$ Gradient Bound

Construction and characteristic properties of a smooth compactly supported transverse decaying
force field $E(s, x) = c_* \eta_0 \varphi(s)\chi(x_0) e_1$ satisfying
`IsDecayingForceField (3 / 2) η₀` for arbitrarily small $\eta_0 > 0$, together with decoupled
characteristic coordinates and translation invariance orthogonal to $e_0$.

## Main declarations

- `transverseTemporalProfile`, `transverseSpatialProfile`, `transverseWaveField`: smooth compactly
  supported transverse force field $E(s, x) = c_* \eta_0 \varphi(s)\chi(x_0) e_1$ satisfying
  `IsDecayingForceField (3 / 2) η₀`.
- `charP_transverse_coord_eq`, `charFlow_transverse_add_perp`, `norm_charX_sub_le`: conservation
  of transverse momentum components $p_0, p_2$, spatial translation invariance in $e_0^\perp$, and
  unit-speed characteristic displacement bound.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
Proposition 3.10 eq. `(3.15)`.

## Formalization notes

Part of the finite-$c$ active-field counterexample family supporting `DensityErrata.lean`
(`not_prop310_nondecay_literal_unit_constant`), showing that literal unit constant `1` in `(3.15)`
fails for finite $1 \le c < \infty$ with active decaying force fields $E \ne 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Orthogonally Balanced Temporal Profile and Transverse Decaying Force Field -/

section TransverseForceField

/-- Polynomial core of the temporal modulation profile on `[0, 1]`. -/
@[expose, nolint defsWithUnderscore] def phiPoly (s : ℝ) : ℝ :=
  s ^ 2 * (1 - s) ^ 2 * (3 - 16 * s + 18 * s ^ 2)

private lemma phiPoly_expand (s : ℝ) :
    phiPoly s = 3 * s ^ 2 - 22 * s ^ 3 + 53 * s ^ 4 - 52 * s ^ 5 + 18 * s ^ 6 := by
  unfold phiPoly; ring

private def phiPolyDeriv (s : ℝ) : ℝ :=
  6 * s - 66 * s ^ 2 + 212 * s ^ 3 - 260 * s ^ 4 + 108 * s ^ 5

/-- Compactly supported $C^1$ temporal modulation $\varphi(s)$ on $[0, 1]$ with zero first moments
for both $\int_0^s \varphi$ and $\int_0^s \tau \varphi(\tau)\,d\tau$. -/
@[expose, nolint defsWithUnderscore] def transverseTemporalProfile (s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s ≤ 1 then phiPoly s else 0

private lemma transverseTemporalProfile_def :
    transverseTemporalProfile = fun s ↦ if 0 ≤ s ∧ s ≤ 1 then phiPoly s else 0 := rfl

private def phiProfileDeriv (s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s ≤ 1 then phiPolyDeriv s else 0

private lemma abs_phiPoly_le_of_mem_Icc {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |phiPoly s| ≤ 37 := by
  unfold phiPoly
  have h1 : |s ^ 2 * (1 - s) ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    have ha : s ^ 2 ≤ 1 := by nlinarith
    have hb : (1 - s) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h2 : |3 - 16 * s + 18 * s ^ 2| ≤ 37 := by
    have h3 : |3 - 16 * s| ≤ 19 := by
      rw [abs_le]; constructor <;> linarith
    have h4 : |18 * s ^ 2| ≤ 18 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    exact (abs_add_le (3 - 16 * s) (18 * s ^ 2)).trans (by linarith)
  rw [abs_mul]
  exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Uniform bound on the temporal modulation profile `transverseTemporalProfile`. -/
lemma abs_transverseTemporalProfile_le (s : ℝ) :
    |transverseTemporalProfile s| ≤ 37 := by
  unfold transverseTemporalProfile
  split_ifs with h
  · exact abs_phiPoly_le_of_mem_Icc h.1 h.2
  · norm_num

private lemma transverseTemporalProfile_eq_zero_of_not_mem {s : ℝ} (hs : ¬(0 ≤ s ∧ s ≤ 1)) :
    transverseTemporalProfile s = 0 := by
  unfold transverseTemporalProfile; exact ite_eq_right_iff.mpr fun h ↦ absurd h hs

private lemma hasDerivAt_phiPoly (s : ℝ) : HasDerivAt phiPoly (phiPolyDeriv s) s := by
  have hfun : phiPoly =
      fun t : ℝ ↦ 3 * t ^ 2 - 22 * t ^ 3 + 53 * t ^ 4 - 52 * t ^ 5 + 18 * t ^ 6 :=
    funext phiPoly_expand
  rw [hfun]
  have hd := (((((hasDerivAt_pow 2 s).const_mul 3).sub ((hasDerivAt_pow 3 s).const_mul 22)).add
    ((hasDerivAt_pow 4 s).const_mul 53)).sub ((hasDerivAt_pow 5 s).const_mul 52)).add
    ((hasDerivAt_pow 6 s).const_mul 18)
  exact hd.congr_deriv (by unfold phiPolyDeriv; ring)

private lemma phiPolyDeriv_zero : phiPolyDeriv 0 = 0 := by unfold phiPolyDeriv; norm_num

private lemma phiPolyDeriv_one : phiPolyDeriv 1 = 0 := by unfold phiPolyDeriv; norm_num

private lemma hasDerivAt_transverseTemporalProfile (s : ℝ) :
    HasDerivAt transverseTemporalProfile (phiProfileDeriv s) s := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · have hEq : transverseTemporalProfile =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hs0) fun t ht ↦
        transverseTemporalProfile_eq_zero_of_not_mem fun h' ↦ by linarith [Set.mem_Iio.mp ht, h'.1]
    have hp : phiProfileDeriv s = 0 := by
      unfold phiProfileDeriv; split_ifs with h <;> [linarith [h.1]; rfl]
    rw [hp]; exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hEq
  · have hp0 : phiProfileDeriv 0 = 0 := by simp [phiProfileDeriv, phiPolyDeriv_zero]
    rw [hp0, hasDerivAt_iff_tendsto_slope]
    have hbd : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        ‖slope transverseTemporalProfile 0 t‖ ≤ 37 * ‖t‖ := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
        self_mem_nhdsWithin] with t ht hne
      rw [slope_def_field]
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      have ht0 : transverseTemporalProfile 0 = 0 := by simp [transverseTemporalProfile, phiPoly]
      rw [ht0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_div]
      by_cases hmem : 0 ≤ t ∧ t ≤ 1
      · have heq : transverseTemporalProfile t = phiPoly t := by
          unfold transverseTemporalProfile; exact ite_eq_left_iff.mpr fun h ↦ absurd hmem h
        rw [heq]
        have hpoly : |phiPoly t| ≤ 37 * t ^ 2 := by
          unfold phiPoly
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_nonneg (sq_nonneg (1 - t))]
          have h1 : (1 - t) ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
          have h2 : |3 - 16 * t + 18 * t ^ 2| ≤ 37 := by
            have h3 : |3 - 16 * t| ≤ 19 := by rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
            have h4 : |18 * t ^ 2| ≤ 18 := by
              rw [abs_of_nonneg (by positivity)]; nlinarith [hmem.1, hmem.2]
            exact (abs_add_le _ _).trans (by linarith)
          calc t ^ 2 * (1 - t) ^ 2 * |3 - 16 * t + 18 * t ^ 2|
              ≤ t ^ 2 * 1 * 37 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) h2
                (abs_nonneg _) (by positivity)
            _ = 37 * t ^ 2 := by ring
        rw [div_le_iff₀ (abs_pos.mpr hne)]
        calc |phiPoly t| ≤ 37 * t ^ 2 := hpoly
          _ = 37 * |t| * |t| := by rw [← sq_abs]; ring
      · rw [transverseTemporalProfile_eq_zero_of_not_mem hmem, abs_zero, zero_div]
        positivity
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd ?_)
    have ht0 : Tendsto (fun t : ℝ ↦ 37 * ‖t‖) (𝓝[≠] 0) (𝓝 (37 * ‖(0 : ℝ)‖)) :=
      ((continuous_const.mul continuous_norm).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    simpa using ht0
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have hEq : transverseTemporalProfile =ᶠ[𝓝 s] phiPoly :=
        Filter.eventually_of_mem (Ioo_mem_nhds hs0 hs1) fun t ht ↦ by
          unfold transverseTemporalProfile
          split_ifs with h <;> [rfl; exact absurd ⟨ht.1.le, ht.2.le⟩ h]
      have hp : phiProfileDeriv s = phiPolyDeriv s := by
        unfold phiProfileDeriv; split_ifs with h <;> [rfl; exact absurd ⟨hs0.le, hs1.le⟩ h]
      rw [hp]; exact (hasDerivAt_phiPoly s).congr_of_eventuallyEq hEq
    · have hp1 : phiProfileDeriv 1 = 0 := by simp [phiProfileDeriv, phiPolyDeriv_one]
      rw [hp1, hasDerivAt_iff_tendsto_slope]
      have hbd : ∀ᶠ t in 𝓝[≠] (1 : ℝ),
          ‖slope transverseTemporalProfile 1 t‖ ≤ 37 * ‖t - 1‖ := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℝ) zero_lt_one),
          self_mem_nhdsWithin] with t ht hne
        rw [slope_def_field]
        rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at ht
        have ht1 : transverseTemporalProfile 1 = 0 := by simp [transverseTemporalProfile, phiPoly]
        rw [ht1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_div]
        by_cases hmem : 0 ≤ t ∧ t ≤ 1
        · have heq : transverseTemporalProfile t = phiPoly t := by
            unfold transverseTemporalProfile; exact ite_eq_left_iff.mpr fun h ↦ absurd hmem h
          rw [heq]
          have hpoly : |phiPoly t| ≤ 37 * (t - 1) ^ 2 := by
            unfold phiPoly
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_nonneg (sq_nonneg (1 - t))]
            have h1 : t ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
            have h2 : |3 - 16 * t + 18 * t ^ 2| ≤ 37 := by
              have h3 : |3 - 16 * t| ≤ 19 := by
                rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
              have h4 : |18 * t ^ 2| ≤ 18 := by
                rw [abs_of_nonneg (by positivity)]; nlinarith [hmem.1, hmem.2]
              exact (abs_add_le _ _).trans (by linarith)
            calc t ^ 2 * (1 - t) ^ 2 * |3 - 16 * t + 18 * t ^ 2|
                ≤ 1 * (t - 1) ^ 2 * 37 := by
                  have hsq : (1 - t) ^ 2 = (t - 1) ^ 2 := by ring
                  rw [hsq]
                  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) h2
                    (abs_nonneg _) (by positivity)
              _ = 37 * (t - 1) ^ 2 := by ring
          rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
          calc |phiPoly t| ≤ 37 * (t - 1) ^ 2 := hpoly
            _ = 37 * |t - 1| * |t - 1| := by rw [← sq_abs]; ring
        · rw [transverseTemporalProfile_eq_zero_of_not_mem hmem, abs_zero, zero_div]
          positivity
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd ?_)
      have ht1 : Tendsto (fun t : ℝ ↦ 37 * ‖t - 1‖) (𝓝[≠] 1) (𝓝 (37 * ‖(1 : ℝ) - 1‖)) :=
        ((continuous_const.mul
          (continuous_id.sub continuous_const).norm).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      simpa using ht1
    · have hEq : transverseTemporalProfile =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hs1) fun t ht ↦
          transverseTemporalProfile_eq_zero_of_not_mem fun h' ↦
            by linarith [Set.mem_Ioi.mp ht, h'.2]
      have hp : phiProfileDeriv s = 0 := by
        unfold phiProfileDeriv; split_ifs with h <;> [linarith [h.2]; rfl]
      rw [hp]; exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hEq

private lemma continuous_phiProfileDeriv : Continuous phiProfileDeriv := by
  have hpoly_cont : Continuous phiPolyDeriv := by unfold phiPolyDeriv; fun_prop
  have hc1 : ContinuousOn phiProfileDeriv (Set.Iic 0) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun t ht ↦ by
      rcases eq_or_lt_of_le (Set.mem_Iic.mp ht) with rfl | ht0
      · simp [phiProfileDeriv, phiPolyDeriv_zero]
      · unfold phiProfileDeriv; split_ifs with h <;> [linarith [h.1]; rfl]
  have hc2 : ContinuousOn phiProfileDeriv (Set.Icc 0 1) :=
    hpoly_cont.continuousOn.congr fun t ht ↦ by simp [phiProfileDeriv, ht.1, ht.2]
  have hc3 : ContinuousOn phiProfileDeriv (Set.Ici 1) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun t ht ↦ by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht1
      · simp [phiProfileDeriv, phiPolyDeriv_one]
      · unfold phiProfileDeriv; split_ifs with h <;> [linarith [h.2]; rfl]
  have h12 : ContinuousOn phiProfileDeriv (Set.Iic 0 ∪ Set.Icc 0 1) :=
    hc1.union_of_isClosed hc2 isClosed_Iic isClosed_Icc
  have h123 : ContinuousOn phiProfileDeriv ((Set.Iic 0 ∪ Set.Icc 0 1) ∪ Set.Ici 1) :=
    h12.union_of_isClosed hc3 (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  have huniv : (Set.Iic (0 : ℝ) ∪ Set.Icc 0 1) ∪ Set.Ici 1 = Set.univ := by
    ext t; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    rcases le_or_gt t 0 with h0 | h0
    · exact Or.inl (Or.inl h0)
    · rcases le_or_gt t 1 with h1 | h1
      · exact Or.inl (Or.inr ⟨h0.le, h1⟩)
      · exact Or.inr h1.le
  rw [huniv] at h123
  exact continuousOn_univ.mp h123

/-- Continuous differentiability (`ContDiff ℝ 1`) of `transverseTemporalProfile`. -/
lemma contDiff_transverseTemporalProfile : ContDiff ℝ 1 transverseTemporalProfile :=
  contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hasDerivAt_transverseTemporalProfile s).differentiableAt,
      by simpa only [funext fun s ↦ (hasDerivAt_transverseTemporalProfile s).deriv] using
        continuous_phiProfileDeriv⟩

/-- First antiderivative $\int_0^s \varphi(\tau)\,d\tau$ of `transverseTemporalProfile`. -/
@[expose, nolint defsWithUnderscore]
def phiInt1 (s : ℝ) : ℝ := ∫ τ in (0 : ℝ)..s, transverseTemporalProfile τ

/-- Unapplied definitional equality for `phiInt1`. -/
lemma phiInt1_def :
    phiInt1 = fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, transverseTemporalProfile τ := rfl

/-- Pointwise evaluation formula for `phiInt1`. -/
@[simp, grind =] lemma phiInt1_apply (s : ℝ) :
    phiInt1 s = ∫ τ in (0 : ℝ)..s, transverseTemporalProfile τ := rfl

/-- First moment antiderivative $\int_0^s \tau\varphi(\tau)\,d\tau$ of
`transverseTemporalProfile`. -/
@[expose, nolint defsWithUnderscore]
def phiInt2 (s : ℝ) : ℝ := ∫ τ in (0 : ℝ)..s, τ * transverseTemporalProfile τ

/-- Unapplied definitional equality for `phiInt2`. -/
lemma phiInt2_def :
    phiInt2 = fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, τ * transverseTemporalProfile τ := rfl

/-- Pointwise evaluation formula for `phiInt2`. -/
@[simp, grind =] lemma phiInt2_apply (s : ℝ) :
    phiInt2 s = ∫ τ in (0 : ℝ)..s, τ * transverseTemporalProfile τ := rfl

private def phiInt1Poly (s : ℝ) : ℝ :=
  s ^ 3 - 11 / 2 * s ^ 4 + 53 / 5 * s ^ 5 - 26 / 3 * s ^ 6 + 18 / 7 * s ^ 7

private def phiInt2Poly (s : ℝ) : ℝ :=
  3 / 4 * s ^ 4 - 22 / 5 * s ^ 5 + 53 / 6 * s ^ 6 - 52 / 7 * s ^ 7 + 9 / 4 * s ^ 8

private lemma phiInt1_eq_poly {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    phiInt1 s = phiInt1Poly s := by
  have hd : ∀ τ ∈ Set.uIcc 0 s, HasDerivAt phiInt1Poly (phiPoly τ) τ := fun τ _ ↦ by
    unfold phiInt1Poly
    have h := (((((hasDerivAt_pow 3 τ).sub ((hasDerivAt_pow 4 τ).const_mul (11 / 2))).add
      ((hasDerivAt_pow 5 τ).const_mul (53 / 5))).sub
      ((hasDerivAt_pow 6 τ).const_mul (26 / 3))).add
      ((hasDerivAt_pow 7 τ).const_mul (18 / 7)))
    exact h.congr_deriv (by rw [phiPoly_expand]; ring)
  have heq : ∫ τ in (0 : ℝ)..s, transverseTemporalProfile τ = ∫ τ in (0 : ℝ)..s, phiPoly τ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hs0] at hτ
    unfold transverseTemporalProfile
    split_ifs with h <;> [rfl; exact absurd ⟨hτ.1, hτ.2.trans hs1⟩ h]
  rw [phiInt1, heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by unfold phiPoly; fun_prop : Continuous phiPoly).intervalIntegrable 0 s)]
  simp [phiInt1Poly]

private lemma phiInt2_eq_poly {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    phiInt2 s = phiInt2Poly s := by
  have hd : ∀ τ ∈ Set.uIcc 0 s, HasDerivAt phiInt2Poly (τ * phiPoly τ) τ := fun τ _ ↦ by
    unfold phiInt2Poly
    have h := (((((hasDerivAt_pow 4 τ).const_mul (3 / 4)).sub
      ((hasDerivAt_pow 5 τ).const_mul (22 / 5))).add
      ((hasDerivAt_pow 6 τ).const_mul (53 / 6))).sub
      ((hasDerivAt_pow 7 τ).const_mul (52 / 7))).add
      ((hasDerivAt_pow 8 τ).const_mul (9 / 4))
    exact h.congr_deriv (by rw [phiPoly_expand]; ring)
  have heq : ∫ τ in (0 : ℝ)..s, τ * transverseTemporalProfile τ =
      ∫ τ in (0 : ℝ)..s, τ * phiPoly τ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hs0] at hτ
    unfold transverseTemporalProfile
    split_ifs with h <;> [rfl; exact absurd ⟨hτ.1, hτ.2.trans hs1⟩ h]
  rw [phiInt2, heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by unfold phiPoly; fun_prop : Continuous fun τ : ℝ ↦ τ * phiPoly τ).intervalIntegrable 0 s)]
  simp [phiInt2Poly]

/-- The antiderivative `phiInt1` has zero integral over `[0, 1]`. -/
lemma integral_phiInt1_eq_zero : ∫ s in (0 : ℝ)..1, phiInt1 s = 0 := by
  let F : ℝ → ℝ := fun s ↦
    1 / 4 * s ^ 4 - 11 / 10 * s ^ 5 + 53 / 30 * s ^ 6 - 26 / 21 * s ^ 7 + 9 / 28 * s ^ 8
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (phiInt1Poly s) s := fun s _ ↦ by
    dsimp only [F]
    have h := (((((hasDerivAt_pow 4 s).const_mul (1 / 4)).sub
      ((hasDerivAt_pow 5 s).const_mul (11 / 10))).add
      ((hasDerivAt_pow 6 s).const_mul (53 / 30))).sub
      ((hasDerivAt_pow 7 s).const_mul (26 / 21))).add
      ((hasDerivAt_pow 8 s).const_mul (9 / 28))
    exact h.congr_deriv (by unfold phiInt1Poly; ring)
  have hcongr : ∫ s in (0 : ℝ)..1, phiInt1 s = ∫ s in (0 : ℝ)..1, phiInt1Poly s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs; exact phiInt1_eq_poly hs.1 hs.2
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by unfold phiInt1Poly; fun_prop : Continuous phiInt1Poly).intervalIntegrable 0 1)]
  dsimp only [F]; norm_num

/-- The moment antiderivative `phiInt2` has zero integral over `[0, 1]`. -/
lemma integral_phiInt2_eq_zero : ∫ s in (0 : ℝ)..1, phiInt2 s = 0 := by
  let F : ℝ → ℝ := fun s ↦
    3 / 20 * s ^ 5 - 11 / 15 * s ^ 6 + 53 / 42 * s ^ 7 - 13 / 14 * s ^ 8 + 1 / 4 * s ^ 9
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (phiInt2Poly s) s := fun s _ ↦ by
    dsimp only [F]
    have h := (((((hasDerivAt_pow 5 s).const_mul (3 / 20)).sub
      ((hasDerivAt_pow 6 s).const_mul (11 / 15))).add
      ((hasDerivAt_pow 7 s).const_mul (53 / 42))).sub
      ((hasDerivAt_pow 8 s).const_mul (13 / 14))).add
      ((hasDerivAt_pow 9 s).const_mul (1 / 4))
    exact h.congr_deriv (by unfold phiInt2Poly; ring)
  have hcongr : ∫ s in (0 : ℝ)..1, phiInt2 s = ∫ s in (0 : ℝ)..1, phiInt2Poly s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs; exact phiInt2_eq_poly hs.1 hs.2
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by unfold phiInt2Poly; fun_prop : Continuous phiInt2Poly).intervalIntegrable 0 1)]
  dsimp only [F]; norm_num

private lemma phiProfile_nonneg_of_le_quarter {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 4) :
    0 ≤ transverseTemporalProfile s := by
  have heq : transverseTemporalProfile s = phiPoly s := by
    unfold transverseTemporalProfile; split_ifs with h <;> [rfl; exact absurd ⟨hs0, by linarith⟩ h]
  rw [heq]; unfold phiPoly
  have hq : 0 ≤ 3 - 16 * s + 18 * s ^ 2 := by
    have : 3 - 16 * s + 18 * s ^ 2 = 1 / 8 + 7 * (1 / 4 - s) + 18 * (1 / 4 - s) ^ 2 := by ring
    linarith [sq_nonneg (1 / 4 - s)]
  positivity

/-- Nonzero coupling integral $\int_0^1 \Phi_1(s)\Phi_2(s)\,ds$ governing quadratic compression. -/
@[expose, nolint defsWithUnderscore] def cPhiStar : ℝ := ∫ s in (0 : ℝ)..1, phiInt1 s * phiInt2 s

/-- Strict positivity of the coupling constant `cPhiStar`. -/
lemma cPhiStar_pos : 0 < cPhiStar := by
  unfold cPhiStar
  have hcont_phi : Continuous transverseTemporalProfile :=
    contDiff_transverseTemporalProfile.continuous
  have hcont_phi1 : Continuous phiInt1 :=
    continuous_iff_continuousAt.mpr fun s ↦
      (intervalIntegral.integral_hasDerivAt_right (hcont_phi.intervalIntegrable 0 s)
        (hcont_phi.stronglyMeasurableAtFilter volume (𝓝 s)) hcont_phi.continuousAt).continuousAt
  let A1 : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, phiInt1 τ
  have hA1_deriv : ∀ s : ℝ, HasDerivAt A1 (phiInt1 s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hcont_phi1.intervalIntegrable 0 s)
      (hcont_phi1.stronglyMeasurableAtFilter volume (𝓝 s)) hcont_phi1.continuousAt
  have hA1_cont : Continuous A1 :=
    continuous_iff_continuousAt.mpr fun s ↦ (hA1_deriv s).continuousAt
  have hphiInt2_eq : ∀ s : ℝ, phiInt2 s = s * phiInt1 s - A1 s := fun s ↦ by
    have hdiff : ∀ r ∈ Set.uIcc 0 s,
        HasDerivAt (fun t : ℝ ↦ phiInt2 t - (t * phiInt1 t - A1 t)) 0 r := fun r _ ↦ by
      have hm : Continuous (fun t : ℝ ↦ t * transverseTemporalProfile t) :=
        continuous_id.mul hcont_phi
      have hd_r : HasDerivAt phiInt2 (r * transverseTemporalProfile r) r :=
        intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable 0 r)
          (hm.stronglyMeasurableAtFilter volume (𝓝 r)) hm.continuousAt
      have hd_p : HasDerivAt phiInt1 (transverseTemporalProfile r) r :=
        intervalIntegral.integral_hasDerivAt_right (hcont_phi.intervalIntegrable 0 r)
          (hcont_phi.stronglyMeasurableAtFilter volume (𝓝 r)) hcont_phi.continuousAt
      have hd2_r : HasDerivAt (fun t ↦ t * phiInt1 t - A1 t) (r * transverseTemporalProfile r) r :=
        (((hasDerivAt_id r).mul hd_p).sub (hA1_deriv r)).congr_deriv (by simp)
      exact (hd_r.fun_sub hd2_r).congr_deriv (sub_self _)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hint
    have h0 : phiInt2 0 - (0 * phiInt1 0 - A1 0) = 0 := by simp [phiInt2, A1]
    linarith
  have hsq_cont : Continuous (fun s : ℝ ↦ s * phiInt1 s ^ 2) :=
    continuous_id.mul (hcont_phi1.pow 2)
  have heq_ibp : ∫ s in (0 : ℝ)..1, phiInt1 s * phiInt2 s =
      ∫ s in (0 : ℝ)..1, s * (phiInt1 s) ^ 2 := by
    have hsub : ∫ s in (0 : ℝ)..1, (s * phiInt1 s ^ 2 - phiInt1 s * A1 s) =
        (∫ s in (0 : ℝ)..1, s * phiInt1 s ^ 2) - ∫ s in (0 : ℝ)..1, phiInt1 s * A1 s :=
      intervalIntegral.integral_sub
        (hsq_cont.intervalIntegrable 0 1) ((hcont_phi1.mul hA1_cont).intervalIntegrable 0 1)
    have hA1_sq : ∫ s in (0 : ℝ)..1, phiInt1 s * A1 s = 0 := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun r ↦ (A1 r) ^ 2 / 2) (phiInt1 s * A1 s) s := fun s _ ↦
        (((hA1_deriv s).pow 2).div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hcont_phi1.mul hA1_cont).intervalIntegrable 0 1)]
      have hA1_0 : A1 0 = 0 := by simp [A1]
      have hA1_1 : A1 1 = 0 := integral_phiInt1_eq_zero
      rw [hA1_0, hA1_1]; norm_num
    calc ∫ s in (0 : ℝ)..1, phiInt1 s * phiInt2 s
        = ∫ s in (0 : ℝ)..1, (s * (phiInt1 s) ^ 2 - phiInt1 s * A1 s) :=
          intervalIntegral.integral_congr fun s _ ↦ by rw [hphiInt2_eq s]; ring
      _ = ∫ s in (0 : ℝ)..1, s * (phiInt1 s) ^ 2 := by rw [hsub, hA1_sq, sub_zero]
  rw [heq_ibp]
  have hval_eighth : 0 < phiInt1 (1 / 8) := by
    rw [phiInt1_eq_poly (by norm_num) (by norm_num)]
    unfold phiInt1Poly; norm_num
  have hmono : ∀ s ∈ Set.Icc (1 / 8 : ℝ) (1 / 4), phiInt1 (1 / 8) ≤ phiInt1 s := fun s hs ↦ by
    have hdiff_s : phiInt1 s - phiInt1 (1 / 8) =
        ∫ τ in (1 / 8 : ℝ)..s, transverseTemporalProfile τ := by
      unfold phiInt1
      have hadj : (∫ τ in (0 : ℝ)..(1 / 8), transverseTemporalProfile τ) +
          (∫ τ in (1 / 8 : ℝ)..s, transverseTemporalProfile τ) =
          ∫ τ in (0 : ℝ)..s, transverseTemporalProfile τ :=
        intervalIntegral.integral_add_adjacent_intervals
          (hcont_phi.intervalIntegrable 0 (1 / 8)) (hcont_phi.intervalIntegrable (1 / 8) s)
      linarith
    have hint_nn : 0 ≤ ∫ τ in (1 / 8 : ℝ)..s, transverseTemporalProfile τ :=
      intervalIntegral.integral_nonneg hs.1 fun τ hτ ↦
        phiProfile_nonneg_of_le_quarter (by linarith [hs.1, hτ.1]) (hτ.2.trans hs.2)
    linarith
  have hpos_sub : 0 < ∫ s in (1 / 8 : ℝ)..(1 / 4), s * (phiInt1 s) ^ 2 := by
    have hlo : (1 / 8 : ℝ) * (phiInt1 (1 / 8)) ^ 2 * (1 / 4 - 1 / 8) ≤
        ∫ s in (1 / 8 : ℝ)..(1 / 4), s * (phiInt1 s) ^ 2 := by
      rw [show (1 / 8 : ℝ) * (phiInt1 (1 / 8)) ^ 2 * (1 / 4 - 1 / 8) =
          ∫ _ in (1 / 8 : ℝ)..(1 / 4), (1 / 8 : ℝ) * (phiInt1 (1 / 8)) ^ 2 by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
      refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (hsq_cont.intervalIntegrable _ _) fun s hs ↦
        mul_le_mul hs.1 (pow_le_pow_left₀ hval_eighth.le (hmono s hs) 2) (by positivity)
          (by linarith [hs.1])
    have : 0 < (1 / 8 : ℝ) * (phiInt1 (1 / 8)) ^ 2 * (1 / 4 - 1 / 8) := by positivity
    linarith
  have h01_a : (∫ s in (0 : ℝ)..(1 / 8), s * phiInt1 s ^ 2) +
      (∫ s in (1 / 8 : ℝ)..(1 / 4), s * phiInt1 s ^ 2) =
      ∫ s in (0 : ℝ)..(1 / 4), s * phiInt1 s ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hsq_cont.intervalIntegrable 0 (1 / 8)) (hsq_cont.intervalIntegrable (1 / 8) (1 / 4))
  have h01_b : (∫ s in (0 : ℝ)..(1 / 4), s * phiInt1 s ^ 2) +
      (∫ s in (1 / 4 : ℝ)..1, s * phiInt1 s ^ 2) =
      ∫ s in (0 : ℝ)..1, s * phiInt1 s ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hsq_cont.intervalIntegrable 0 (1 / 4)) (hsq_cont.intervalIntegrable (1 / 4) 1)
  have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..(1 / 8), s * (phiInt1 s) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦ mul_nonneg hs.1 (sq_nonneg _)
  have hnn3 : 0 ≤ ∫ s in (1 / 4 : ℝ)..1, s * (phiInt1 s) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦
      mul_nonneg (by linarith [hs.1]) (sq_nonneg _)
  calc (0 : ℝ) < ∫ s in (1 / 8 : ℝ)..(1 / 4), s * phiInt1 s ^ 2 := hpos_sub
    _ ≤ (∫ s in (0 : ℝ)..(1 / 8), s * phiInt1 s ^ 2) +
        (∫ s in (1 / 8 : ℝ)..(1 / 4), s * phiInt1 s ^ 2) := le_add_of_nonneg_left hnn1
    _ = ∫ s in (0 : ℝ)..(1 / 4), s * phiInt1 s ^ 2 := h01_a
    _ ≤ (∫ s in (0 : ℝ)..(1 / 4), s * phiInt1 s ^ 2) +
        (∫ s in (1 / 4 : ℝ)..1, s * phiInt1 s ^ 2) := le_add_of_nonneg_right hnn3
    _ = ∫ s in (0 : ℝ)..1, s * phiInt1 s ^ 2 := h01_b

/-- Smooth compactly supported spatial modulation equal to `u` on `[-1, 2]` and vanishing
outside `(-2, 3)`. -/
@[expose, nolint defsWithUnderscore] def transverseSpatialProfile (u : ℝ) : ℝ :=
  u * Real.smoothTransition (u + 2) * Real.smoothTransition (3 - u)

/-- Smoothness (`ContDiff ℝ ∞`) of the spatial modulation `transverseSpatialProfile`. -/
lemma contDiff_transverseSpatialProfile :
    ContDiff ℝ ∞ transverseSpatialProfile := by
  unfold transverseSpatialProfile
  exact (contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- Identity property `transverseSpatialProfile u = u` on `[-1, 2]`. -/
lemma transverseSpatialProfile_eq_self {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 2) :
    transverseSpatialProfile u = u := by
  unfold transverseSpatialProfile
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one, mul_one]

private lemma transverseSpatialProfile_eq_zero_of_not_mem {u : ℝ} (hu : ¬(-2 < u ∧ u < 3)) :
    transverseSpatialProfile u = 0 := by
  unfold transverseSpatialProfile
  rcases le_or_gt u (-2) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, zero_mul]
  · have h3 : 3 - u ≤ 0 := by
      have : 3 ≤ u := not_lt.mp fun hlt ↦ hu ⟨h, hlt⟩
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h3, mul_zero]

/-- Global bound `|transverseSpatialProfile u| ≤ 3`. -/
lemma abs_transverseSpatialProfile_le (u : ℝ) : |transverseSpatialProfile u| ≤ 3 := by
  by_cases hu : -2 < u ∧ u < 3
  · unfold transverseSpatialProfile
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    have hub : |u| ≤ 3 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.smoothTransition.nonneg _))
      (Real.smoothTransition.le_one _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans hub)
  · rw [transverseSpatialProfile_eq_zero_of_not_mem hu, abs_zero]; norm_num

/-- Unit derivative `deriv transverseSpatialProfile u = 1` on `(-1, 2)`. -/
lemma deriv_transverseSpatialProfile_eq_one {u : ℝ} (hu1 : -1 < u) (hu2 : u < 2) :
    deriv transverseSpatialProfile u = 1 := by
  have hEq : transverseSpatialProfile =ᶠ[𝓝 u] id :=
    Filter.eventually_of_mem (Ioo_mem_nhds hu1 hu2) fun t ht ↦
      transverseSpatialProfile_eq_self ht.1.le ht.2.le
  simp [hEq.deriv_eq]

/-- Existence of a uniform bound `M ≥ 1` on `|deriv transverseSpatialProfile u|`. -/
lemma exists_deriv_transverseSpatialProfile_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ u : ℝ, |deriv transverseSpatialProfile u| ≤ M := by
  have hcd : Continuous (deriv transverseSpatialProfile) :=
    contDiff_transverseSpatialProfile.continuous_deriv (by simp)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    hcd.continuousOn
  refine ⟨max M₀ 1, le_max_right _ _, fun u ↦ ?_⟩
  by_cases hu : u ∈ Set.Icc (-2 : ℝ) 3
  · exact (hM₀ u hu).trans (le_max_left _ _)
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    have hEq : transverseSpatialProfile =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      rcases hu with h | h
      · exact Filter.eventually_of_mem (Iio_mem_nhds h) fun t ht ↦
          transverseSpatialProfile_eq_zero_of_not_mem fun h' ↦ by linarith [Set.mem_Iio.mp ht, h'.1]
      · exact Filter.eventually_of_mem (Ioi_mem_nhds h) fun t ht ↦
          transverseSpatialProfile_eq_zero_of_not_mem fun h' ↦ by linarith [Set.mem_Ioi.mp ht, h'.2]
    rw [hEq.deriv_eq, deriv_const', abs_zero]; positivity

/-- Global upper bound on `|deriv transverseSpatialProfile u|`. -/
@[expose, nolint defsWithUnderscore]
def chiDerivBound : ℝ := Classical.choose exists_deriv_transverseSpatialProfile_bound

/-- Lower bound `1 ≤ chiDerivBound`. -/
lemma one_le_chiDerivBound : 1 ≤ chiDerivBound :=
  (Classical.choose_spec exists_deriv_transverseSpatialProfile_bound).1

/-- Global derivative bound `|deriv transverseSpatialProfile u| ≤ chiDerivBound`. -/
lemma abs_deriv_transverseSpatialProfile_le (u : ℝ) :
    |deriv transverseSpatialProfile u| ≤ chiDerivBound :=
  (Classical.choose_spec exists_deriv_transverseSpatialProfile_bound).2 u

/-- Normalization constant $c_*$ ensuring `IsDecayingForceField (3 / 2) η₀`. -/
@[expose, nolint defsWithUnderscore]
def transverseFieldScale : ℝ := 1 / (16 * 37 * (3 + chiDerivBound))

/-- Strict positivity of `transverseFieldScale`. -/
lemma transverseFieldScale_pos : 0 < transverseFieldScale := by
  have := one_le_chiDerivBound; unfold transverseFieldScale; positivity

private lemma transverseFieldScale_le_one : transverseFieldScale ≤ 1 := by
  have := one_le_chiDerivBound; unfold transverseFieldScale
  rw [div_le_one (by positivity)]; linarith

/-- Transverse decaying force field
$E(s, x) = c_* \eta_0 \varphi(s) \chi(x_0) e_1$ supported on $s \in [0, 1]$, $x_0 \in [-2, 3]$. -/
@[expose, nolint defsWithUnderscore] def transverseWaveField (η₀ : ℝ) (s : ℝ) (x : E3) : E3 :=
  (transverseFieldScale * η₀ * transverseTemporalProfile s * transverseSpatialProfile (x 0)) •
    EuclideanSpace.single 1 1

private lemma transverseWaveField_def : transverseWaveField = fun η₀ s x ↦
    (transverseFieldScale * η₀ * transverseTemporalProfile s * transverseSpatialProfile (x 0)) •
      EuclideanSpace.single 1 1 := rfl

/-- Pointwise evaluation formula for `transverseWaveField`. -/
lemma transverseWaveField_apply (η₀ s : ℝ) (x : E3) :
    transverseWaveField η₀ s x =
      (transverseFieldScale * η₀ * transverseTemporalProfile s * transverseSpatialProfile (x 0)) •
        EuclideanSpace.single 1 1 := rfl

/-- Spatial Fréchet derivative formula for `transverseWaveField`. -/
lemma hasFDerivAt_transverseWaveField (η₀ s : ℝ) (x : E3) :
    HasFDerivAt (transverseWaveField η₀ s)
      ((transverseFieldScale * η₀ * transverseTemporalProfile s *
          deriv transverseSpatialProfile (x 0)) •
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).smulRight
          (EuclideanSpace.single 1 1))) x := by
  have hproj : HasFDerivAt (fun y : E3 ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt
  have hchi : HasDerivAt transverseSpatialProfile (deriv transverseSpatialProfile (x 0)) (x 0) :=
    (contDiff_transverseSpatialProfile.differentiable (by simp) (x 0)).hasDerivAt
  have hscal : HasFDerivAt
      (fun y : E3 ↦ transverseFieldScale * η₀ * transverseTemporalProfile s *
        transverseSpatialProfile (y 0))
      ((transverseFieldScale * η₀ * transverseTemporalProfile s *
        deriv transverseSpatialProfile (x 0)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0)) x := by
    simpa [smul_smul, mul_assoc] using (hchi.comp_hasFDerivAt x hproj).const_mul
      (transverseFieldScale * η₀ * transverseTemporalProfile s)
  exact (hscal.smul_const (EuclideanSpace.single 1 1)).congr_fderiv (by
    ext v; simp [ContinuousLinearMap.smulRight_apply, smul_smul])

/-- The compactly supported field `transverseWaveField η₀` satisfies `IsDecayingForceField` at
decay rate `3 / 2` for every nonnegative amplitude `η₀`. -/
lemma isDecayingForceField_transverseWaveField {η₀ : ℝ} (hη₀ : 0 ≤ η₀) :
    IsDecayingForceField (3 / 2) η₀ (transverseWaveField η₀) := by
  have hcont_phi : Continuous transverseTemporalProfile :=
    contDiff_transverseTemporalProfile.continuous
  have hcont_chi : Continuous transverseSpatialProfile :=
    contDiff_transverseSpatialProfile.continuous
  have hcont_dchi : Continuous (deriv transverseSpatialProfile) :=
    contDiff_transverseSpatialProfile.continuous_deriv (by simp)
  have hcont_coord : Continuous (fun x : E3 ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous
  refine ⟨?_, fun s ↦ ?_, ?_, fun s hs x y ↦ ?_⟩
  · change Continuous (fun q : ℝ × E3 ↦ transverseWaveField η₀ q.1 q.2)
    simp_rw [transverseWaveField_apply]
    exact (((continuous_const.mul (hcont_phi.comp continuous_fst)).mul
      (hcont_chi.comp (hcont_coord.comp continuous_snd))).smul continuous_const)
  · have hcd : ContDiff ℝ 1 (fun y : E3 ↦
        transverseFieldScale * η₀ * transverseTemporalProfile s * transverseSpatialProfile (y 0)) :=
      contDiff_const.mul ((contDiff_transverseSpatialProfile.of_le (by simp)).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff)
    change ContDiff ℝ 1 (fun y : E3 ↦
      (transverseFieldScale * η₀ * transverseTemporalProfile s *
        transverseSpatialProfile (y 0)) • (EuclideanSpace.single 1 (1 : ℝ) : E3))
    exact hcd.smul contDiff_const
  · have hfd : (fun q : ℝ × E3 ↦ fderiv ℝ (transverseWaveField η₀ q.1) q.2) =
        fun q ↦ (transverseFieldScale * η₀ * transverseTemporalProfile q.1 *
          deriv transverseSpatialProfile (q.2 0)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).smulRight
            (EuclideanSpace.single 1 1)) := by
      ext1 q; exact (hasFDerivAt_transverseWaveField η₀ q.1 q.2).fderiv
    rw [hfd]
    exact (((continuous_const.mul (hcont_phi.comp continuous_fst)).mul
      (hcont_dchi.comp (hcont_coord.comp continuous_snd))).smul continuous_const)
  · by_cases hs1 : s ≤ 1
    · have h1s : 1 + s ≤ 2 := by linarith
      have hp1 : (1 + s) ^ (3 / 2 + 1 : ℝ) ≤ 16 := by
        calc (1 + s) ^ (3 / 2 + 1 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 + 1 : ℝ) :=
              Real.rpow_le_rpow (by linarith) h1s (by norm_num)
          _ ≤ (2 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 16 := by norm_num
      have hp2 : (1 + s) ^ (3 / 2 + 2 : ℝ) ≤ 16 := by
        calc (1 + s) ^ (3 / 2 + 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 + 2 : ℝ) :=
              Real.rpow_le_rpow (by linarith) h1s (by norm_num)
          _ ≤ (2 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 16 := by norm_num
      have he1 : ‖(EuclideanSpace.single 1 (1 : ℝ) : E3)‖ = 1 := by simp
      have hproj_norm : ‖((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).smulRight
          (EuclideanSpace.single 1 (1 : ℝ) : E3))‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        rw [ContinuousLinearMap.smulRight_apply, norm_smul, he1, mul_one, one_mul,
          Real.norm_eq_abs]
        change |v 0| ≤ ‖v‖
        exact PiLp.norm_apply_le v 0
      have hE_norm : ‖transverseWaveField η₀ s x‖ ≤
          transverseFieldScale * η₀ * 37 * 3 := by
        rw [transverseWaveField_apply, norm_smul, he1, mul_one, Real.norm_eq_abs,
          abs_mul, abs_mul, abs_of_nonneg (mul_nonneg transverseFieldScale_pos.le hη₀)]
        calc transverseFieldScale * η₀ * |transverseTemporalProfile s| *
                |transverseSpatialProfile (x 0)|
            ≤ transverseFieldScale * η₀ * 37 * |transverseSpatialProfile (x 0)| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (abs_transverseTemporalProfile_le s)
                (mul_nonneg transverseFieldScale_pos.le hη₀)) (abs_nonneg _)
          _ ≤ transverseFieldScale * η₀ * 37 * 3 :=
              mul_le_mul_of_nonneg_left (abs_transverseSpatialProfile_le _)
                (mul_nonneg (mul_nonneg transverseFieldScale_pos.le hη₀) (by norm_num))
      have hdE_norm : ‖fderiv ℝ (transverseWaveField η₀ s) y‖ ≤
          transverseFieldScale * η₀ * 37 * chiDerivBound := by
        rw [(hasFDerivAt_transverseWaveField η₀ s y).fderiv, norm_smul]
        refine (mul_le_mul_of_nonneg_left hproj_norm (norm_nonneg _)).trans ?_
        rw [mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (mul_nonneg transverseFieldScale_pos.le hη₀)]
        calc transverseFieldScale * η₀ * |transverseTemporalProfile s| *
                |deriv transverseSpatialProfile (y 0)|
            ≤ transverseFieldScale * η₀ * 37 * |deriv transverseSpatialProfile (y 0)| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (abs_transverseTemporalProfile_le s)
                (mul_nonneg transverseFieldScale_pos.le hη₀)) (abs_nonneg _)
          _ ≤ transverseFieldScale * η₀ * 37 * chiDerivBound :=
              mul_le_mul_of_nonneg_left (abs_deriv_transverseSpatialProfile_le _)
                (mul_nonneg (mul_nonneg transverseFieldScale_pos.le hη₀) (by norm_num))
      have hsum : (1 + s) ^ (3 / 2 + 1 : ℝ) * ‖transverseWaveField η₀ s x‖ +
          (1 + s) ^ (3 / 2 + 2 : ℝ) * ‖fderiv ℝ (transverseWaveField η₀ s) y‖ ≤
          16 * (transverseFieldScale * η₀ * 37 * (3 + chiDerivBound)) := by
        have hpos_sc := transverseFieldScale_pos
        have hpos_chi := one_le_chiDerivBound
        have hA : (1 + s) ^ (3 / 2 + 1 : ℝ) * ‖transverseWaveField η₀ s x‖ ≤
            16 * (transverseFieldScale * η₀ * 37 * 3) :=
          mul_le_mul hp1 hE_norm (norm_nonneg _) (by positivity)
        have hB : (1 + s) ^ (3 / 2 + 2 : ℝ) * ‖fderiv ℝ (transverseWaveField η₀ s) y‖ ≤
            16 * (transverseFieldScale * η₀ * 37 * chiDerivBound) :=
          mul_le_mul hp2 hdE_norm (norm_nonneg _) (by positivity)
        linarith
      refine hsum.trans_eq ?_
      have hne2 : (3 + chiDerivBound : ℝ) ≠ 0 := by have := one_le_chiDerivBound; linarith
      have hne : (16 * 37 * (3 + chiDerivBound) : ℝ) ≠ 0 := by
        have := one_le_chiDerivBound; positivity
      unfold transverseFieldScale; field_simp [hne, hne2]
    · have hphi0 : transverseTemporalProfile s = 0 :=
        transverseTemporalProfile_eq_zero_of_not_mem fun h' ↦ hs1 h'.2
      rw [transverseWaveField_apply, hphi0,
        (hasFDerivAt_transverseWaveField η₀ s y).fderiv, hphi0]
      simp [hη₀]

end TransverseForceField

/-! ### 2. Decoupled Characteristic Coordinates and 2D Variational ODE Bounds -/

section TransverseCharacteristics

/-- Zeroth standard basis vector in $\mathbb{R}^3$. -/
@[expose, nolint defsWithUnderscore] def e0 : E3 := EuclideanSpace.single 0 1
/-- Definitional equality for `e0`. -/
lemma e0_def : e0 = (EuclideanSpace.single 0 1 : E3) := rfl
/-- First standard basis vector in $\mathbb{R}^3$. -/
@[expose, nolint defsWithUnderscore] def e1 : E3 := EuclideanSpace.single 1 1
/-- Definitional equality for `e1`. -/
lemma e1_def : e1 = (EuclideanSpace.single 1 1 : E3) := rfl
/-- Second standard basis vector in $\mathbb{R}^3$. -/
@[expose, nolint defsWithUnderscore] def e2 : E3 := EuclideanSpace.single 2 1
/-- Definitional equality for `e2`. -/
lemma e2_def : e2 = (EuclideanSpace.single 2 1 : E3) := rfl

/-- Coordinate evaluation of `e0`. -/
lemma e0_apply : (e0 0 = 1) ∧ (e0 1 = 0) ∧ (e0 2 = 0) := by simp [e0]
/-- Coordinate evaluation of `e1`. -/
lemma e1_apply : (e1 0 = 0) ∧ (e1 1 = 1) ∧ (e1 2 = 0) := by simp [e1]
/-- Coordinate evaluation of `e2`. -/
lemma e2_apply : (e2 0 = 0) ∧ (e2 1 = 0) ∧ (e2 2 = 1) := by simp [e2]

/-- Basis expansion of any vector in $\mathbb{R}^3$ along `e0`, `e1`, `e2`. -/
lemma eq_fin_three (x : E3) : x = x 0 • e0 + x 1 • e1 + x 2 • e2 := by
  ext i; fin_cases i <;> simp [e0, e1, e2]

/-- Triangle bound comparing Euclidean norm to the $\ell^1$ coordinate sum. -/
lemma norm_E3_le_sum_abs (x : E3) : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
  conv_lhs => rw [eq_fin_three x]
  have h0 : ‖e0‖ = 1 := by simp [e0]
  have h1 : ‖e1‖ = 1 := by simp [e1]
  have h2 : ‖e2‖ = 1 := by simp [e2]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans <| by
    simp only [norm_smul, Real.norm_eq_abs, h0, h1, h2, mul_one]; linarith

private lemma transverseWaveField_coords {η₀ s : ℝ} (x : E3) :
    transverseWaveField η₀ s x 0 = 0 ∧ transverseWaveField η₀ s x 2 = 0 := by
  simp [transverseWaveField_apply]

private lemma transverseWaveField_add_perp {η₀ s : ℝ} (x u : E3) (hu0 : u 0 = 0) :
    transverseWaveField η₀ s (x + u) = transverseWaveField η₀ s x := by
  simp [transverseWaveField_apply, hu0]

/-- Transverse force field preserves the zeroth and second momentum components along
characteristics. -/
lemma charP_transverse_coord_eq {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (s t : ℝ) (y q : E3) :
    charP 1 (transverseWaveField η₀) s t y q 0 = q 0 ∧
      charP 1 (transverseWaveField η₀) s t y q 2 = q 2 := by
  have hE := (isDecayingForceField_transverseWaveField hη₀).isCompactBoundedForceField
  have h0 : ∀ r : ℝ, HasDerivAt (fun τ ↦ charP 1 (transverseWaveField η₀) τ t y q 0) 0 r :=
    fun r ↦ by
      have hd := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_charP hE 1 r t y q)
      change HasDerivAt (fun τ ↦ charP 1 (transverseWaveField η₀) τ t y q 0) _ r at hd
      exact hd.congr_deriv (by simp [transverseWaveField_apply])
  have h2 : ∀ r : ℝ, HasDerivAt (fun τ ↦ charP 1 (transverseWaveField η₀) τ t y q 2) 0 r :=
    fun r ↦ by
      have hd := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_charP hE 1 r t y q)
      change HasDerivAt (fun τ ↦ charP 1 (transverseWaveField η₀) τ t y q 2) _ r at hd
      exact hd.congr_deriv (by simp [transverseWaveField_apply])
  have hc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ h0 r)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume t s)
  have hc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ h2 r)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume t s)
  rw [intervalIntegral.integral_zero, charP_init] at hc0 hc2
  exact ⟨by linarith, by linarith⟩

/-- Characteristic flow of `transverseWaveField` commutes with spatial translations whose zeroth
coordinate vanishes. -/
lemma charFlow_transverse_add_perp {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (s t : ℝ) (y u q : E3)
    (hu0 : u 0 = 0) :
    charFlow 1 (transverseWaveField η₀) s t (y + u) q =
      (charX 1 (transverseWaveField η₀) s t y q + u,
        charP 1 (transverseWaveField η₀) s t y q) := by
  have hEd := isDecayingForceField_transverseWaveField hη₀
  have hE := hEd.isCompactBoundedForceField
  have hcont : Continuous (Function.uncurry (charVecField 1 (transverseWaveField η₀))) :=
    continuous_uncurry_charVecField 1 hE.continuousOn
  have hlipw := hEd.lipschitzWith_charVecField 1 (by norm_num : (-2 : ℝ) ≤ 3 / 2)
  have hlip : ∀ τ : ℝ, ∀ z₁ z₂ : E3 × E3,
      ‖charVecField 1 (transverseWaveField η₀) τ z₁ -
        charVecField 1 (transverseWaveField η₀) τ z₂‖ ≤
        ((max 1 η₀.toNNReal : ℝ≥0) : ℝ) * ‖z₁ - z₂‖ := fun τ z₁ z₂ ↦ by
    simpa only [dist_eq_norm] using (hlipw τ).dist_le_mul z₁ z₂
  let γ : ℝ → E3 × E3 := fun r ↦
    (charX 1 (transverseWaveField η₀) r t y q + u, charP 1 (transverseWaveField η₀) r t y q)
  have hγ_init : γ t = (y + u, q) := by simp [γ]
  have hγ_deriv : ∀ r : ℝ, HasDerivAt γ (charVecField 1 (transverseWaveField η₀) r (γ r)) r :=
    fun r ↦ by
      have hd : HasDerivAt γ
          (KineticTransport.relativisticVelocity 1 (charP 1 (transverseWaveField η₀) r t y q),
            transverseWaveField η₀ (max r 0) (charX 1 (transverseWaveField η₀) r t y q)) r :=
        _root_.HasDerivAt.prodMk ((hasDerivAt_charX hE 1 r t y q).add_const u)
          (hasDerivAt_charP hE 1 r t y q)
      exact hd.congr_deriv (by
        rw [charVecField_apply]
        ext1 <;> simp [γ, transverseWaveField_add_perp _ u hu0])
  exact (ODE.eq_nonautFlowGlobal_of_hasDerivAt hcont hlip hγ_init hγ_deriv s).symm

private lemma norm_relativisticVelocity_one_le (p : E3) :
    ‖KineticTransport.relativisticVelocity (1 : WithTop ℝ) p‖ ≤ 1 := by
  have hmem :=
    KineticTransport.relativisticVelocity_mem_velocityRange (E := E3) (c := (1 : WithTop ℝ))
      le_rfl p
  rw [← WithTop.coe_one, KineticTransport.velocityRange_coe, Metric.mem_ball,
    dist_zero_right] at hmem
  exact hmem.le

/-- Spatial characteristic displacement for `transverseWaveField` at unit speed of light is
bounded by elapsed time `|s - t|`. -/
lemma norm_charX_sub_le {η₀ : ℝ} (hη₀ : 0 ≤ η₀) {s t : ℝ} (x p : E3) :
    ‖charX 1 (transverseWaveField η₀) s t x p - x‖ ≤ |s - t| := by
  have hE := (isDecayingForceField_transverseWaveField hη₀).isCompactBoundedForceField
  rw [charX_eq_integral hE 1 x p, sub_sub_cancel_left, norm_neg]
  let f : ℝ → E3 := fun τ ↦
    KineticTransport.relativisticVelocity 1 (charP 1 (transverseWaveField η₀) τ t x p)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) (a := s) (b := t)
    (f := f) fun τ _ ↦ norm_relativisticVelocity_one_le _
  simpa [f, abs_sub_comm] using hle


/-- Algebraic scaling bounds satisfied by `transverseFieldScale`. -/
lemma transverseScale_bounds {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (hη₀_le : η₀ ≤ 3 / 2) :
    transverseFieldScale * η₀ * 37 ≤ 3 / 128 ∧
      transverseFieldScale * η₀ * 37 * 3 ≤ η₀ / 16 ∧
      transverseFieldScale * η₀ * 37 * chiDerivBound ≤ η₀ / 16 ∧
      η₀ / 16 ≤ 3 / 32 := by
  have hchi := one_le_chiDerivBound
  have hden : (0 : ℝ) < 16 * 37 * (3 + chiDerivBound) := by positivity
  refine ⟨?_, ?_, ?_, by linarith⟩
  · unfold transverseFieldScale
    rw [show 1 / (16 * 37 * (3 + chiDerivBound)) * η₀ * 37 =
        η₀ / (16 * (3 + chiDerivBound)) by field_simp]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · unfold transverseFieldScale
    rw [show 1 / (16 * 37 * (3 + chiDerivBound)) * η₀ * 37 * 3 =
        η₀ / 16 * (3 / (3 + chiDerivBound)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  · unfold transverseFieldScale
    rw [show 1 / (16 * 37 * (3 + chiDerivBound)) * η₀ * 37 * chiDerivBound =
        η₀ / 16 * (chiDerivBound / (3 + chiDerivBound)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))


end TransverseCharacteristics

end Papers.arxiv_2509_08072
