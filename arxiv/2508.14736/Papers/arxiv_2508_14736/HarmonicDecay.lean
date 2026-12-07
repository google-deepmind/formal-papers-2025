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

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import Papers.arxiv_2508_14736.HarmonicReplacement

import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.PDE.Regularity.ConstantCoefficientDecay
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Harmonic decay, ball Poincaré inequality, and harmonic Taylor bounds

This file formalizes Section 2.3 ("Useful estimates") of `arXiv:2508.14736v1`
(`ASTU4-FINAL.tex`, lines 289–296) covering Lemma 2.3
(`\label{decay in terms of harmonic replac}`, Campanato gradient oscillation decay in terms of
harmonic replacement), together with the ball Poincaré `L²` inequality and interior harmonic
Taylor / `L²` oscillation bounds on `ball 0 1` used in Section 3. All declarations are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2508.14736».harmonicReplacement_gradient_oscillation_decay_sq`,
  `Papers.«arxiv-2508.14736».harmonicReplacement_gradient_oscillation_decay`: Campanato gradient
  mean oscillation decay in terms of harmonic replacement on balls (Lemma 2.3).
* `Papers.«arxiv-2508.14736».setIntegral_value_sub_sq_le_of_sub_mem_w1p0`: Poincaré `L²`
  inequality on balls for functions agreeing on the boundary in `W^{1,2}_0(B_R(x₀))`.
* `Papers.«arxiv-2508.14736».exists_harmonic_sub_zero_sq_le`,
  `Papers.«arxiv-2508.14736».exists_harmonic_taylor_first_order`,
  `Papers.«arxiv-2508.14736».exists_harmonic_sub_affine_sq_le`: interior `L²` oscillation and
  first-order Taylor bounds for bounded harmonic functions on the unit ball.

## Source correspondence

Coverage of `arXiv:2508.14736v1` (`ASTU4-FINAL.tex`):
* Section 2.3, Lemma 2.3 (`\label{decay in terms of harmonic replac}`, `lines 289–296`):
  `Papers.«arxiv-2508.14736».harmonicReplacement_gradient_oscillation_decay_sq`,
  `Papers.«arxiv-2508.14736».harmonicReplacement_gradient_oscillation_decay`.
* Ball Poincaré `L²` inequality (used in Section 3):
  `Papers.«arxiv-2508.14736».setIntegral_value_sub_sq_le_of_sub_mem_w1p0`.
* Interior harmonic `L²` oscillation and first-order Taylor estimates (used in Section 3):
  `Papers.«arxiv-2508.14736».exists_harmonic_sub_zero_sq_le`,
  `Papers.«arxiv-2508.14736».exists_harmonic_taylor_first_order`,
  `Papers.«arxiv-2508.14736».exists_harmonic_sub_affine_sq_le`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Gradient InnerProductSpace

/-! ### Gradient oscillation decay in terms of harmonic replacement (Lemma 2.3) -/

section Decay

/-- Gradient mean oscillation decay with the sharp exponent `n + 1 + 2` in terms of harmonic
replacement on balls. -/
theorem harmonicReplacement_gradient_oscillation_decay_sq {n : ℕ} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r R : ℝ}
        {ψ h : W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2},
        IsHarmonicReplacement ψ h → 0 < r → r ≤ R →
        ∫ x in Metric.ball x₀ r,
            ‖W1p.gradient ψ x - ⨍ y in Metric.ball x₀ r, W1p.gradient ψ y‖ ^ 2 ≤
          C * (r / R) ^ (n + 1 + 2) *
              (∫ x in Metric.ball x₀ R,
                ‖W1p.gradient ψ x - ⨍ y in Metric.ball x₀ R, W1p.gradient ψ y‖ ^ 2) +
            C * ∫ x in Metric.ball x₀ R, ‖W1p.gradient ψ x - W1p.gradient h x‖ ^ 2 := by
  let D : ℝ := 2 ^ (3 * (n + 1) + 10) * ((n + 1 : ℕ) + 1) ^ 2
  refine ⟨4 * D + 2, by positivity, fun {x₀ r R ψ h} hh hr hrR ↦ ?_⟩
  have h1 := uniformlyEllipticOn_const_one_one (n := Fin (n + 1)) (Metric.ball x₀ R)
  have hdec := setIntegral_norm_gradient_sub_setAverage_sq_le_add_of_frozen (n := n)
    (Omega := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩) (x₀ := x₀) (ρ := r) (r := R)
    (u := ψ) (w := h) h1.pos
    (fun ξ ↦ h1.lower_bound (Metric.mem_ball_self (hr.trans_le hrR)) ξ)
    (fun ξ ↦ h1.toQuadraticForm'_le (Metric.mem_ball_self (hr.trans_le hrR)) ξ)
    hh.energyFormH1_eq_zero subset_rfl hr hrR
  have hsqrt : √((1 : ℝ) / 1) = 1 := by simp
  rw [hsqrt, one_pow, mul_one] at hdec
  change _ ≤ 4 * D * (r / R) ^ (n + 1 + 2) * _ + (4 * D + 2) * _ at hdec
  refine hdec.trans ?_
  have hD_le : 4 * D ≤ 4 * D + 2 := le_add_of_nonneg_right (by norm_num)
  have hosc_nonneg : 0 ≤ ∫ x in Metric.ball x₀ R,
      ‖W1p.gradient ψ x - ⨍ y in Metric.ball x₀ R, W1p.gradient ψ y‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hpow_nonneg : 0 ≤ (r / R) ^ (n + 1 + 2) :=
    pow_nonneg (div_nonneg hr.le (hr.trans_le hrR).le) _
  have hterm : 4 * D * (r / R) ^ (n + 1 + 2) *
      (∫ x in Metric.ball x₀ R,
        ‖W1p.gradient ψ x - ⨍ y in Metric.ball x₀ R, W1p.gradient ψ y‖ ^ 2) ≤
      (4 * D + 2) * (r / R) ^ (n + 1 + 2) *
        (∫ x in Metric.ball x₀ R,
          ‖W1p.gradient ψ x - ⨍ y in Metric.ball x₀ R, W1p.gradient ψ y‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD_le hpow_nonneg) hosc_nonneg
  exact add_le_add_left hterm _

/-- Gradient mean oscillation decay for any exponent `β ≤ 1` (in particular `β ∈ (0, 1)`) in
terms of harmonic replacement on balls. -/
theorem harmonicReplacement_gradient_oscillation_decay {n : ℕ} (β : ℝ) (hβ : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r R : ℝ}
        {ψ h : W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2},
        IsHarmonicReplacement ψ h → 0 < r → r ≤ R →
        ∫ x in Metric.ball x₀ r,
            ‖W1p.gradient ψ x - ⨍ y in Metric.ball x₀ r, W1p.gradient ψ y‖ ^ 2 ≤
          C * (r / R) ^ ((n + 1 : ℝ) + 2 * β) *
              (∫ x in Metric.ball x₀ R,
                ‖W1p.gradient ψ x - ⨍ y in Metric.ball x₀ R, W1p.gradient ψ y‖ ^ 2) +
            C * ∫ x in Metric.ball x₀ R, ‖W1p.gradient ψ x - W1p.gradient h x‖ ^ 2 := by
  obtain ⟨C, hC, hdec⟩ := harmonicReplacement_gradient_oscillation_decay_sq (n := n)
  refine ⟨C, hC, fun {x₀ r R ψ h} hh hr hrR ↦ ?_⟩
  have hR : 0 < R := hr.trans_le hrR
  have hq_pos : 0 < r / R := div_pos hr hR
  have hq_le : r / R ≤ 1 := (div_le_one hR).mpr hrR
  have hexp : (n + 1 : ℝ) + 2 * β ≤ ((n + 1 + 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hrpow : (r / R) ^ (n + 1 + 2) ≤ (r / R) ^ ((n + 1 : ℝ) + 2 * β) := by
    rw [← Real.rpow_natCast (r / R) (n + 1 + 2)]
    exact Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le hexp
  have hosc_nonneg : 0 ≤ ∫ x in Metric.ball x₀ R,
      ‖W1p.gradient ψ x - ⨍ y in Metric.ball x₀ R, W1p.gradient ψ y‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  refine (hdec hh hr hrR).trans ?_
  gcongr

end Decay

/-! ### Ball Poincaré `L²` inequality -/

section Poincare

/-- **Poincaré `L²` inequality on a ball** for functions agreeing on the boundary in
`W^{1,2}_0(B_R(x₀))`:
`∫_{B_R(x₀)} (u - h)² ≤ (2R)² ∫_{B_R(x₀)} ‖∇u - ∇h‖²`. -/
theorem setIntegral_value_sub_sq_le_of_sub_mem_w1p0 {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    {u h : W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2}
    (huh : u - h ∈ w1p0Submodule volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2) :
    ∫ x in Metric.ball x₀ R, (W1p.value u x - W1p.value h x) ^ 2 ≤
      (2 * R) ^ 2 * ∫ x in Metric.ball x₀ R, ‖W1p.gradient u x - W1p.gradient h x‖ ^ 2 := by
  by_cases hR : 0 ≤ R
  · have hpoin := W1p.norm_value_le_mul_norm_gradient_of_subset_ball (c := x₀) (R := R)
      subset_rfl huh
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hpoin 2
    rw [mul_pow, ← W1p.integral_value_sq_eq_norm_value_sq,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq] at hsq
    simp only [Opens.coe_mk] at hsq
    have hval_ae : ∫ x in Metric.ball x₀ R, (W1p.value u x - W1p.value h x) ^ 2 =
        ∫ x in Metric.ball x₀ R, (W1p.value (u - h) x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_sub_ae u h] with x hx
      rw [hx, Pi.sub_apply]
    have hgrad_ae : ∫ x in Metric.ball x₀ R, ‖W1p.gradient u x - W1p.gradient h x‖ ^ 2 =
        ∫ x in Metric.ball x₀ R, ‖W1p.gradient (u - h) x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W1p.gradient u) (W1p.gradient h)] with x hx
      rw [W1p.gradient_sub, hx, Pi.sub_apply]
    simpa only [hval_ae, hgrad_ae] using hsq
  · have hempty : Metric.ball x₀ R = ∅ := Metric.ball_eq_empty.mpr (le_of_not_ge hR)
    simp [hempty]

end Poincare

/-! ### Harmonic interior Taylor and `L²` oscillation bounds on `ball 0 1` -/

section HarmonicTaylor

/-- Integrating a uniform pointwise bound `f x ^ 2 ≤ K ^ 2 * r ^ (2 * k)` over
`Metric.ball 0 r` yields `∫_{B_r} f² ≤ ω_{n+1} * K² * r^(n + 1 + 2 * k)`. -/
private lemma setIntegral_ball_sq_le_of_bound {n : ℕ} {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {K r : ℝ} (k : ℕ) (hr : 0 < r)
    (hf_int : IntegrableOn (fun x ↦ f x ^ 2) (Metric.ball 0 r))
    (hf_bound : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r, |f x| ≤ K * r ^ k) :
    ∫ x in Metric.ball 0 r, f x ^ 2 ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * K ^ 2 *
        r ^ (n + 1 + 2 * k) := by
  have hmono : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r, f x ^ 2 ≤
      ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r, (K * r ^ k) ^ 2 := by
    refine setIntegral_mono_on hf_int (integrableOn_const measure_ball_lt_top.ne)
      measurableSet_ball fun x hx ↦ ?_
    rw [← sq_abs (f x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf_bound x hx) 2
  refine hmono.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul,
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).addHaar_real_ball_of_pos 0 hr,
    finrank_euclideanSpace, Fintype.card_fin]
  have hpow : (r ^ k) ^ 2 = r ^ (2 * k) := by rw [← pow_mul, mul_comm]
  rw [mul_pow, hpow, pow_add]
  ring

/-- Interior `L²` oscillation bound for bounded harmonic functions on `ball 0 1`:
`∫_{B_r} (h x - h 0)² ≤ C M² r^{n + 3}` for `0 < r ≤ 1 / 2`. -/
theorem exists_harmonic_sub_zero_sq_le {n : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {M r : ℝ},
      HarmonicOnNhd h (Metric.ball 0 1) → 0 ≤ M →
      (∀ x ∈ Metric.ball 0 1, |h x| ≤ M) → 0 < r → r ≤ 1 / 2 →
      ∫ x in Metric.ball 0 r, (h x - h 0) ^ 2 ≤ C * M ^ 2 * r ^ (n + 1 + 2) := by
  let K : ℝ := 2 ^ (n + 2) * (n + 1 : ℝ)
  have hω : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    Metric.measureReal_ball_pos volume 0 one_pos
  refine ⟨volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * K ^ 2,
    by positivity, fun {h M r} hh hM hbound hr hrhalf ↦ ?_⟩
  have hsub_r : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by linarith)
  have hint : IntegrableOn (fun x ↦ (h x - h 0) ^ 2) (Metric.ball 0 r) :=
    (((hh.continuousOn.mono hsub_r).sub continuousOn_const).pow 2).integrableOn_compact
      (isCompact_closedBall _ _) |>.mono_set Metric.ball_subset_closedBall
  have hpt : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
      |h x - h 0| ≤ K * M * r ^ 1 :=
    fun x hx ↦ by
      have hx_half : dist x 0 < 1 / 2 := (Metric.mem_ball.mp hx).trans_le hrhalf
      have hcb_x : Metric.closedBall x (1 / 2) ⊆ Metric.ball 0 1 := fun z hz ↦ by
        rw [Metric.mem_ball]
        linarith [Metric.mem_closedBall.mp hz, dist_triangle z x 0]
      have hcb_0 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) ⊆
          Metric.ball 0 1 :=
        Metric.closedBall_subset_ball (by norm_num)
      have hlip := (hh.mono hcb_x).norm_sub_le_of_norm_le (hh.mono hcb_0)
        (fun z hz ↦ by
          have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
            hz.elim (fun hzx ↦ hcb_x (Metric.ball_subset_closedBall hzx))
              (fun hz0 ↦ hcb_0 (Metric.ball_subset_closedBall hz0))
          simpa [Real.norm_eq_abs] using hbound z hz1)
        (by norm_num : (0 : ℝ) < 1 / 2)
      rw [finrank_euclideanSpace, Fintype.card_fin, Real.norm_eq_abs] at hlip
      have hxr : dist x 0 ≤ r := (Metric.mem_ball.mp hx).le
      refine hlip.trans ?_
      calc (2 : ℝ) ^ (n + 1) * ↑(n + 1) * M * dist x 0 / (1 / 2)
          ≤ (2 : ℝ) ^ (n + 1) * ↑(n + 1) * M * r / (1 / 2) := by gcongr
        _ = K * M * r ^ 1 := by
          simp only [K, pow_add, pow_one, Nat.cast_add, Nat.cast_one]
          ring
  have hres := setIntegral_ball_sq_le_of_bound (n := n) (f := fun x ↦ h x - h 0) 1 hr hint hpt
  have hres' : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r, (h x - h 0) ^ 2 ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * K ^ 2 *
        M ^ 2 * r ^ (n + 1 + 2) := by
    have hKM : (K * M) ^ 2 = K ^ 2 * M ^ 2 := mul_pow K M 2
    have hmul : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
        (K * M) ^ 2 * r ^ (n + 1 + 2 * 1) =
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * K ^ 2 *
          M ^ 2 * r ^ (n + 1 + 2) := by
      rw [hKM, show n + 1 + 2 * 1 = n + 1 + 2 by ring]
      ring
    linarith [hres]
  exact hres'

/-- **Interior gradient bound and first-order Taylor estimate** for bounded harmonic functions on
`ball 0 1`. -/
theorem exists_harmonic_taylor_first_order {n : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {M : ℝ},
      HarmonicOnNhd h (Metric.ball 0 1) → 0 ≤ M →
      (∀ x ∈ Metric.ball 0 1, |h x| ≤ M) →
      ‖∇ h 0‖ ≤ C * M ∧
        ∀ x ∈ Metric.ball 0 (1 / 2), |h x - (h 0 + ⟪∇ h 0, x⟫_ℝ)| ≤ C * M * ‖x‖ ^ 2 := by
  let C₁ : ℝ := 2 ^ (n + 4) * (n + 1 : ℝ)
  let C₂ : ℝ := 2 ^ (2 * n + 7) * (n + 1 : ℝ) ^ 2
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  have hC₁_le_C₂ : C₁ ≤ C₂ := by
    have hpow : (2 : ℝ) ^ (n + 4) ≤ 2 ^ (2 * n + 7) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdim : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    calc C₁ = 2 ^ (n + 4) * (n + 1 : ℝ) * 1 := by ring
      _ ≤ 2 ^ (2 * n + 7) * (n + 1 : ℝ) * (n + 1 : ℝ) := by gcongr
      _ = C₂ := by ring
  refine ⟨C₂, hC₂, fun {h M} hh hM hbound ↦ ?_⟩
  -- Step 1: bound `‖∇ h y‖` on `ball 0 (3 / 4)` using `norm_fderiv_le_of_norm_le`.
  have hgrad_bound : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 4),
      ‖∇ h y‖ ≤ C₁ * M := by
    intro y hy
    have hsub : Metric.ball y (2 * (1 / 8 : ℝ)) ⊆ Metric.ball 0 1 := fun z hz ↦ by
      rw [Metric.mem_ball] at hy hz ⊢
      linarith [dist_triangle z y 0]
    have hfd := (hh.mono hsub).norm_fderiv_le_of_norm_le
      (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hbound z (hsub hz))
      (by norm_num : (0 : ℝ) < 1 / 8)
    rw [norm_gradient_eq_norm_fderiv]
    rw [finrank_euclideanSpace, Fintype.card_fin] at hfd
    refine hfd.trans_eq ?_
    simp only [C₁, Nat.cast_add, Nat.cast_one]
    ring
  have hgrad0 : ‖∇ h 0‖ ≤ C₂ * M :=
    (hgrad_bound 0 (Metric.mem_ball_self (by norm_num))).trans
      (mul_le_mul_of_nonneg_right hC₁_le_C₂ hM)
  refine ⟨hgrad0, fun x hx ↦ ?_⟩
  -- Step 2: Lipschitz bound for the harmonic vector field `∇ h` on `ball 0 (1 / 2)`.
  have hgrad_lip : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2),
      ‖∇ h y - ∇ h 0‖ ≤ C₂ * M * ‖y‖ := by
    intro y hy
    have hh_grad : HarmonicOnNhd (∇ h) (Metric.ball 0 1) := hh.gradient
    have hcb_y : Metric.closedBall y (1 / 4) ⊆ Metric.ball 0 1 := fun z hz ↦ by
      rw [Metric.mem_ball] at hy ⊢
      linarith [Metric.mem_closedBall.mp hz, dist_triangle z y 0]
    have hcb_0 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4) ⊆
        Metric.ball 0 1 :=
      Metric.closedBall_subset_ball (by norm_num)
    have hclip := (hh_grad.mono hcb_y).norm_sub_le_of_norm_le (hh_grad.mono hcb_0)
      (fun z hz ↦ by
        have hz34 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 4) := by
          rcases hz with hzy | hz0
          · rw [Metric.mem_ball] at hy hzy ⊢
            linarith [dist_triangle z y 0]
          · exact Metric.ball_subset_ball (by norm_num) hz0
        exact hgrad_bound z hz34)
      (by norm_num : (0 : ℝ) < 1 / 4)
    rw [finrank_euclideanSpace, Fintype.card_fin, dist_zero_right] at hclip
    refine hclip.trans_eq ?_
    simp only [C₁, C₂, Nat.cast_add, Nat.cast_one]
    ring
  -- Step 3: apply the convex mean value theorem with fixed linear map `fderiv ℝ h 0`.
  have hsub_x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ‖x‖ ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by
      rw [Metric.mem_ball, dist_zero_right] at hx
      linarith)
  have hdiff : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ‖x‖,
      DifferentiableAt ℝ h y := fun y hy ↦
    (hh.contDiffOn.differentiableOn (by norm_num)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hsub_x hy))
  have hbound_fderiv : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ‖x‖,
      ‖fderiv ℝ h y - fderiv ℝ h 0‖ ≤ C₂ * M * ‖x‖ := fun y hy ↦ by
    rw [← toDual_gradient (f := h) (x := y), ← toDual_gradient (f := h) (x := 0), ← map_sub,
      LinearIsometryEquiv.norm_map]
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hy_half : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hy.trans_lt hx
    refine (hgrad_lip y hy_half).trans ?_
    exact mul_le_mul_of_nonneg_left hy (mul_nonneg hC₂.le hM)
  have hx_cb : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ‖x‖ := by
    rw [Metric.mem_closedBall, dist_zero_right]
  have hconv : Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ‖x‖) :=
    convex_closedBall 0 ‖x‖
  have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le'
    hdiff hbound_fderiv (Metric.mem_closedBall_self (norm_nonneg x)) hx_cb
  rw [sub_zero, ← inner_gradient_left, Real.norm_eq_abs, show h x - h 0 - ⟪∇ h 0, x⟫_ℝ =
      h x - (h 0 + ⟪∇ h 0, x⟫_ℝ) by ring] at hmv
  exact hmv.trans_eq (by ring)

/-- Interior `L²` affine approximation error for bounded harmonic functions on `ball 0 1`:
`∫_{B_r} (h x - (h 0 + ⟪∇ h 0, x⟫))² ≤ C M² r^{n + 5}` for `0 < r ≤ 1 / 2`. -/
theorem exists_harmonic_sub_affine_sq_le {n : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {M r : ℝ},
      HarmonicOnNhd h (Metric.ball 0 1) → 0 ≤ M →
      (∀ x ∈ Metric.ball 0 1, |h x| ≤ M) → 0 < r → r ≤ 1 / 2 →
      ∫ x in Metric.ball 0 r, (h x - (h 0 + ⟪∇ h 0, x⟫_ℝ)) ^ 2 ≤
        C * M ^ 2 * r ^ (n + 1 + 4) := by
  obtain ⟨C₀, hC₀, htaylor⟩ := exists_harmonic_taylor_first_order (n := n)
  have hω : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    Metric.measureReal_ball_pos volume 0 one_pos
  refine ⟨volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * C₀ ^ 2,
    by positivity, fun {h M r} hh hM hbound hr hrhalf ↦ ?_⟩
  have hsub_r : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by linarith)
  have hint : IntegrableOn (fun x ↦ (h x - (h 0 + ⟪∇ h 0, x⟫_ℝ)) ^ 2) (Metric.ball 0 r) := by
    have hcont : ContinuousOn (fun x ↦ (h x - (h 0 + ⟪∇ h 0, x⟫_ℝ)) ^ 2)
        (Metric.closedBall 0 r) :=
      (((hh.continuousOn.mono hsub_r).sub
        (continuousOn_const.add (continuous_const.inner continuous_id).continuousOn)).pow 2)
    exact (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have hpt : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
      |h x - (h 0 + ⟪∇ h 0, x⟫_ℝ)| ≤ C₀ * M * r ^ 2 := fun x hx ↦ by
    have hx_half : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) :=
      Metric.ball_subset_ball hrhalf hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    refine (htaylor hh hM hbound).2 x hx_half |>.trans ?_
    gcongr
  have hres := setIntegral_ball_sq_le_of_bound (n := n)
    (f := fun x ↦ h x - (h 0 + ⟪∇ h 0, x⟫_ℝ)) 2 hr hint hpt
  simpa only [mul_pow, mul_assoc, show n + 1 + 2 * 2 = n + 1 + 4 by ring] using hres

end HarmonicTaylor

end Papers.arxiv_2508_14736
