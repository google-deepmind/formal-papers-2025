module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young-Pil Choi, Dong-ha Kim, Dowan Koo,
   Eitan Tadmor, "Large-time behavior of pressureless Euler--Poisson equations with background
   states", arXiv:2506.07812, https://arxiv.org/abs/2506.07812, DOI:
   https://doi.org/10.1016/j.physd.2025.134979. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.MaxwellBoltzmannPotential
public import Papers.arxiv_2506_07812.System

import PaperLib.Analysis.Sobolev.VerticalAverageOscillation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Free Energy Dissipation and Hypocoercivity for Cold-Ion Euler–Poisson Systems

This module develops the cold-ion free energy dissipation identity (`coldIonFreeEnergy` and
`coldIonCross` from `Papers.arxiv_2506_07812.Defs`) on `UnitAddCircle = ℝ / ℤ`, establishes
uniform potential and Maxwell–Boltzmann entropy estimates, derives exponential decay of the free
energy via a closed hypocoercive Lyapunov inequality, and instantiates it on an active damped
constant-density profile.

Formalization note for `\label{prop:1}` in `arXiv:2506.07812v1`: in the differential inequality for
`ℰ(t) + λ 𝒞(t)`, the electric-energy coefficient is `λ / 2`, which is strictly smaller than
`λ exp (-3 A)` whenever `A < (log 2) / 3`. Defining `Papers.arxiv_2506_07812.coldIonKappa` as
`(λ / 2) * exp (-3 * A)` instead of `min ν (λ * exp (-3 * A))` gives
`(λ / 2) * exp (-3 * A) ≤ min ν (min (λ / 2) (λ * exp (-3 * A)))` unconditionally for `A ≥ 0`,
since `ρMin ≤ 1 ≤ ρMax` gives `Λ ≥ 2` and `λ ≤ ν / 2`
(`Papers.arxiv_2506_07812.coldIonKappa_le_min_coeffs`).

## Main declarations

* `Papers.arxiv_2506_07812.coldIonFreeEnergy_nonneg`,
  `Papers.arxiv_2506_07812.continuousOn_coldIonFreeEnergy`,
  `Papers.arxiv_2506_07812.hasDerivAt_coldIonFreeEnergy`,
  `Papers.arxiv_2506_07812.coldIonFreeEnergy_antitoneOn`,
  `Papers.arxiv_2506_07812.coldIonFreeEnergy_le_initial`: nonnegativity, continuity on `[0, ∞)`,
  dissipation law, and monotonicity of `Papers.arxiv_2506_07812.coldIonFreeEnergy`.
* `Papers.arxiv_2506_07812.continuousOn_coldIonCross`,
  `Papers.arxiv_2506_07812.hasDerivAt_coldIonCross`,
  `Papers.arxiv_2506_07812.abs_coldIonCross_le`: continuity, derivative identity, and energy
  comparison for `Papers.arxiv_2506_07812.coldIonCross`.
* `Papers.arxiv_2506_07812.abs_phi_le_sqrt_two_energy`, `Papers.arxiv_2506_07812.coldIonAmp`,
  `Papers.arxiv_2506_07812.coldIonAmp_nonneg`, `Papers.arxiv_2506_07812.abs_phi_le_coldIonAmp`,
  `Papers.arxiv_2506_07812.maxwellBoltzmannU_le_half_exp_mul_exp_sub_one_sq`,
  `Papers.arxiv_2506_07812.integral_maxwellBoltzmannU_phi_le`: `L^∞` potential and
  Poincaré–entropy bounds.
* `Papers.arxiv_2506_07812.coldIonLambda`, `Papers.arxiv_2506_07812.coldIonLambda_pos`,
  `Papers.arxiv_2506_07812.coldIonKappa`, `Papers.arxiv_2506_07812.coldIonKappa_pos`,
  `Papers.arxiv_2506_07812.coldIonKappa_le_min_coeffs`,
  `Papers.arxiv_2506_07812.coldIonEnergyRate`, `Papers.arxiv_2506_07812.coldIonEnergyRate_pos`,
  `Papers.arxiv_2506_07812.coldIon_lyapunov_equiv`,
  `Papers.arxiv_2506_07812.hasDerivAt_coldIonLyapunov_le`,
  `Papers.arxiv_2506_07812.coldIon_energy_exponential_decay_explicit`,
  `Papers.arxiv_2506_07812.coldIon_energy_exponential_decay`: hypocoercivity constants and
  exponential decay.
* `Papers.arxiv_2506_07812.coldIonFreeEnergy_dampedConst_eq`,
  `Papers.arxiv_2506_07812.coldIonFreeEnergy_dampedConst_zero`,
  `Papers.arxiv_2506_07812.exists_coldIon_dampedConst_decay_witness`: damped constant-density
  witness.

## Source correspondence

* Section 3.1 of `arXiv:2506.07812v1`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open UnitAddCircle (spaceTimeLift spaceDeriv timeDeriv torusLInfNorm)
open scoped ContDiff

namespace Papers.arxiv_2506_07812

/-! ### Private integration, continuity, and calculus helpers -/

private lemma integrable_circle {g : UnitAddCircle → ℝ} (hg : Continuous g) : Integrable g :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma integral_const_unitAddCircle (a : ℝ) : ∫ _x : UnitAddCircle, a = a := by
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

private def circleLift (g : UnitAddCircle → ℝ) (x : ℝ) : ℝ := g (x : UnitAddCircle)

private lemma circleLift_def (g : UnitAddCircle → ℝ) :
    circleLift g = fun x : ℝ ↦ g (x : UnitAddCircle) := rfl

private lemma circleDeriv_const (c : ℝ) (x : UnitAddCircle) :
    VerticalOscillation.circleDeriv 1 (fun _ : UnitAddCircle ↦ c) x = 0 := by
  rw [VerticalOscillation.circleDeriv_apply]
  exact deriv_const 0 c

private lemma differentiableAt_circleShift_of_contDiff {g : UnitAddCircle → ℝ}
    (hg : ContDiff ℝ 1 (circleLift g)) (x : UnitAddCircle) :
    DifferentiableAt ℝ (fun s : ℝ ↦ g (x + (s : UnitAddCircle))) 0 :=
  (VerticalOscillation.hasDerivAt_circle_add hg x 0).differentiableAt

private lemma circleDeriv_mul {f g : UnitAddCircle → ℝ} {x : UnitAddCircle}
    (hf : DifferentiableAt ℝ (fun s : ℝ ↦ f (x + (s : UnitAddCircle))) 0)
    (hg : DifferentiableAt ℝ (fun s : ℝ ↦ g (x + (s : UnitAddCircle))) 0) :
    VerticalOscillation.circleDeriv 1 (fun z ↦ f z * g z) x =
      VerticalOscillation.circleDeriv 1 f x * g x +
        f x * VerticalOscillation.circleDeriv 1 g x := by
  have h0 : x + ((0 : ℝ) : UnitAddCircle) = x := by simp
  simpa only [VerticalOscillation.circleDeriv_apply, h0] using deriv_fun_mul hf hg

private lemma circleDeriv_comp_exp {g : UnitAddCircle → ℝ} {x : UnitAddCircle}
    (hg : DifferentiableAt ℝ (fun s : ℝ ↦ g (x + (s : UnitAddCircle))) 0) :
    VerticalOscillation.circleDeriv 1 (fun z ↦ Real.exp (g z)) x =
      Real.exp (g x) * VerticalOscillation.circleDeriv 1 g x := by
  have h0 : x + ((0 : ℝ) : UnitAddCircle) = x := by simp
  have hcomp : HasDerivAt (fun s : ℝ ↦ Real.exp (g (x + (s : UnitAddCircle))))
      (Real.exp (g (x + ((0 : ℝ) : UnitAddCircle))) *
        deriv (fun s : ℝ ↦ g (x + (s : UnitAddCircle))) 0) 0 :=
    (Real.hasDerivAt_exp _).comp 0 hg.hasDerivAt
  simpa only [VerticalOscillation.circleDeriv_apply, h0] using hcomp.deriv

private lemma continuous_slice {F : ℝ → UnitAddCircle → ℝ} {s : Set ℝ} {t : ℝ}
    (hF : ContinuousOn (spaceTimeLift F) (s ×ˢ univ)) (ht : t ∈ s) : Continuous (F t) :=
  (UnitAddCircle.continuousOn_of_continuousOn_spaceTimeLift hF).comp_continuous
    (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩

private lemma continuousOn_Ioi_of_Ici {F : ℝ → UnitAddCircle → ℝ}
    (hF : ContinuousOn (spaceTimeLift F) (Ici 0 ×ˢ univ)) :
    ContinuousOn (spaceTimeLift F) (Ioi 0 ×ˢ univ) :=
  hF.mono fun _ hp ↦ ⟨mem_Ici.2 (mem_Ioi.1 (mem_prod.1 hp).1).le, mem_univ _⟩

private lemma continuous_freeEnergy_parts {ν : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (ρ t) ∧ Continuous (u t) ∧ Continuous (φ t) ∧ Continuous (spaceDeriv φ t) :=
  ⟨continuous_slice h.isClassicalEulerPoisson.continuousOn_rho (mem_Ici.2 ht),
    continuous_slice h.isClassicalEulerPoisson.continuousOn_u (mem_Ici.2 ht),
    continuous_slice h.continuousOn_phi (mem_Ici.2 ht),
    continuous_slice h.isClassicalEulerPoisson.continuousOn_spaceDeriv_phi (mem_Ici.2 ht)⟩

private lemma continuousOn_spaceTimeLift_freeEnergy {ν : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) :
    ContinuousOn (spaceTimeLift fun t x ↦ (1 / 2 : ℝ) * ρ t x * u t x ^ 2 +
      (1 / 2 : ℝ) * spaceDeriv φ t x ^ 2 + TauCeti.PDE.maxwellBoltzmannU (φ t x))
      (Ici 0 ×ˢ univ) := by
  have hρ := h.isClassicalEulerPoisson.continuousOn_rho
  have hu := h.isClassicalEulerPoisson.continuousOn_u
  have hφx := h.isClassicalEulerPoisson.continuousOn_spaceDeriv_phi
  have hU : ContinuousOn (fun p : ℝ × ℝ ↦ TauCeti.PDE.maxwellBoltzmannU (spaceTimeLift φ p))
      (Ici 0 ×ˢ univ) :=
    TauCeti.PDE.continuous_maxwellBoltzmannU.comp_continuousOn h.continuousOn_phi
  have hsum : ContinuousOn (fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * spaceTimeLift ρ p * spaceTimeLift u p ^ 2 +
        (1 / 2 : ℝ) * spaceTimeLift (spaceDeriv φ) p ^ 2 +
        TauCeti.PDE.maxwellBoltzmannU (spaceTimeLift φ p)) (Ici 0 ×ˢ univ) := by fun_prop
  simpa only [UnitAddCircle.spaceTimeLift_def, UnitAddCircle.spaceTimeLift_apply] using hsum

private lemma hasDerivAt_time_of_contDiffOn {F : ℝ → UnitAddCircle → ℝ} {τ y : ℝ}
    (hF : ContDiffOn ℝ 1 (spaceTimeLift F) (Ioi 0 ×ˢ univ)) (hτ : 0 < τ) :
    HasDerivAt (fun s : ℝ ↦ F s (y : UnitAddCircle)) (timeDeriv F τ (y : UnitAddCircle)) τ :=
  UnitAddCircle.hasDerivAt_spaceTimeLift_time
    (UnitAddCircle.differentiableAt_spaceTimeLift_of_contDiffOn hF hτ)

private lemma contDiff_spaceDeriv_timeDeriv_phi {ν : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 1 (circleLift (spaceDeriv (timeDeriv φ) t)) := by
  rw [show circleLift (spaceDeriv (timeDeriv φ) t) = deriv (circleLift (timeDeriv φ t)) from
    funext fun y ↦ by
      rw [circleLift, UnitAddCircle.spaceDeriv_apply, VerticalOscillation.circleDeriv_coe]
      rfl]
  exact (h.contDiff_timeDeriv_phi ht).deriv'

private lemma spaceDeriv_timeDeriv_phi_eq {ν : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) {t : ℝ} (ht : 0 < t) (x : UnitAddCircle) :
    spaceDeriv (timeDeriv φ) t x = timeDeriv (spaceDeriv φ) t x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact UnitAddCircle.spaceDeriv_timeDeriv_eq_timeDeriv_spaceDeriv
    h.contDiffOn_phi h.contDiffOn_spaceDeriv_phi ht

private lemma integral_mul_timeDeriv_rho {ν : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) {t : ℝ} (ht : 0 < t) {g : UnitAddCircle → ℝ}
    (hg : ContDiff ℝ 1 (circleLift g)) :
    ∫ x : UnitAddCircle, g x * timeDeriv ρ t x =
      ∫ x : UnitAddCircle, ρ t x * u t x * VerticalOscillation.circleDeriv 1 g x := by
  have hcd_ρu : ContDiff ℝ 1 (circleLift fun y ↦ ρ t y * u t y) := by
    have h1 := UnitAddCircle.contDiff_circleLift_of_contDiffOn_spaceTimeLift
      h.isClassicalEulerPoisson.contDiffOn_rho ht
    have h2 := UnitAddCircle.contDiff_circleLift_of_contDiffOn_spaceTimeLift
      h.isClassicalEulerPoisson.contDiffOn_u ht
    simpa only [circleLift_def] using h1.mul h2
  have h1 : (fun x : UnitAddCircle ↦ g x * timeDeriv ρ t x) =
      fun x ↦ -(g x * VerticalOscillation.circleDeriv 1 (fun y ↦ ρ t y * u t y) x) :=
    funext fun x ↦ by
      have hρt : timeDeriv ρ t x = -spaceDeriv (fun τ y ↦ ρ τ y * u τ y) t x := by
        linarith [h.isClassicalEulerPoisson.continuity_eq ht x]
      rw [hρt, ← UnitAddCircle.spaceDeriv_apply (fun τ y ↦ ρ τ y * u τ y) t x]; ring
  rw [h1, integral_neg, UnitAddCircle.integral_mul_circleDeriv hg hcd_ρu, neg_neg]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)

private lemma integral_mul_le_half_sq_add_half_sq {f g : UnitAddCircle → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ x : UnitAddCircle, f x * g x ≤ (1 / 2 : ℝ) * (∫ x : UnitAddCircle, f x ^ 2) +
      (1 / 2 : ℝ) * ∫ x : UnitAddCircle, g x ^ 2 := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (f := fun x ↦ (1 / 2 : ℝ) * f x ^ 2) (g := fun x ↦ (1 / 2 : ℝ) * g x ^ 2)
      (integrable_circle (by fun_prop)) (integrable_circle (by fun_prop))]
  exact integral_mono (integrable_circle (by fun_prop)) (integrable_circle (by fun_prop))
    fun x ↦ by nlinarith [sq_nonneg (f x - g x)]

private lemma half_coeff_sq_le_div_mul_half_rho_sq {c r ρMin a : ℝ}
    (hρMin : 0 < ρMin) (hr : ρMin ≤ r) :
    (1 / 2 : ℝ) * c ^ 2 * a ^ 2 ≤ (c ^ 2 / ρMin) * ((1 / 2 : ℝ) * r * a ^ 2) := by
  have hmul := mul_le_mul_of_nonneg_right ((one_le_div hρMin).2 hr)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg c)) (sq_nonneg a))
  convert hmul using 1 <;> ring

private lemma hasDerivAt_integral_of_timeDeriv_eq {F G : ℝ → UnitAddCircle → ℝ} {t : ℝ}
    (ht : 0 < t) (hF_cont : ContinuousOn (spaceTimeLift F) (Ici 0 ×ˢ univ))
    (hG_cont : ContinuousOn (spaceTimeLift G) (Ioi 0 ×ˢ univ))
    (hFG_deriv : ∀ τ : ℝ, 0 < τ → ∀ x : UnitAddCircle,
      HasDerivAt (fun s : ℝ ↦ F s x) (G τ x) τ) :
    HasDerivAt (fun τ : ℝ ↦ ∫ x : UnitAddCircle, F τ x) (∫ x : UnitAddCircle, G t x) t := by
  have hGt_eq : ∀ τ : ℝ, 0 < τ → ∀ x : UnitAddCircle, timeDeriv F τ x = G τ x :=
    fun τ hτ x ↦ (UnitAddCircle.timeDeriv_apply F τ x).trans (hFG_deriv τ hτ x).deriv
  have hFt_cont : ContinuousOn (spaceTimeLift (timeDeriv F)) (Ioo 0 (t + 1) ×ˢ univ) := by
    refine (hG_cont.mono fun p hp ↦
      ⟨mem_Ioi.2 (mem_Ioo.1 (mem_prod.1 hp).1).1, mem_univ _⟩).congr fun p hp ↦ ?_
    rw [UnitAddCircle.spaceTimeLift_apply, UnitAddCircle.spaceTimeLift_apply]
    exact hGt_eq p.1 (mem_Ioo.1 (mem_prod.1 hp).1).1 (p.2 : UnitAddCircle)
  have hderiv := UnitAddCircle.hasDerivAt_integral (a := 0) (b := t + 1) ⟨ht, by linarith⟩
    (hF_cont.mono fun p hp ↦ ⟨mem_Ici.2 (mem_Ioo.1 (mem_prod.1 hp).1).1.le, mem_univ _⟩)
    hFt_cont fun τ hτ x ↦ by
      rw [hGt_eq τ (mem_Ioo.1 hτ).1 (x : UnitAddCircle)]
      exact hFG_deriv τ (mem_Ioo.1 hτ).1 (x : UnitAddCircle)
  simpa only [hGt_eq t ht] using hderiv

private lemma antitone_decay_of_hasDerivAt_le {L L' : ℝ → ℝ} {r : ℝ}
    (hL_cont : ContinuousOn L (Ici 0)) (hL_deriv : ∀ t : ℝ, 0 < t → HasDerivAt L (L' t) t)
    (hL_ineq : ∀ t : ℝ, 0 < t → L' t ≤ -r * L t) {t : ℝ} (ht : 0 ≤ t) :
    L t ≤ L 0 * Real.exp (-r * t) := by
  let g : ℝ → ℝ := fun τ ↦ L τ * Real.exp (r * τ)
  have hg_deriv : ∀ τ ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt g ((L' τ + r * L τ) * Real.exp (r * τ)) (interior (Ici (0 : ℝ))) τ := by
    intro τ hτ; rw [interior_Ici] at hτ
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (Real.exp (r * τ) * r) τ := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp (r * τ)).comp τ
        (by simpa using (hasDerivAt_const τ r).fun_mul (hasDerivAt_id' τ) :
          HasDerivAt (fun s : ℝ ↦ r * s) r τ)
    exact (((hL_deriv τ hτ).mul hexp).congr_deriv (by ring)).hasDerivWithinAt
  have hg_anti : AntitoneOn g (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (hL_cont.mul ((continuous_const.mul continuous_id).rexp.continuousOn)) hg_deriv fun τ hτ ↦ by
      rw [interior_Ici] at hτ
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hL_ineq τ hτ]) (Real.exp_pos _).le
  have hle : g t ≤ g 0 := hg_anti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have hmul := mul_le_mul_of_nonneg_right
    (by simpa only [g, mul_zero, Real.exp_zero, mul_one] using hle) (Real.exp_pos (-r * t)).le
  change (L t * Real.exp (r * t)) * Real.exp (-r * t) ≤ L 0 * Real.exp (-r * t) at hmul
  rw [mul_assoc, ← Real.exp_add, show r * t + -r * t = 0 by ring, Real.exp_zero, mul_one] at hmul
  exact hmul

/-! ### Cold-ion free energy and crossing functional -/

section FreeEnergyAndCross

/-- Nonnegativity `0 ≤ coldIonFreeEnergy ρ u φ t` whenever `ρ t x ≥ 0` on `UnitAddCircle`. -/
theorem coldIonFreeEnergy_nonneg {ρ u φ : ℝ → UnitAddCircle → ℝ} {t : ℝ}
    (hρ : ∀ x : UnitAddCircle, 0 ≤ ρ t x) : 0 ≤ coldIonFreeEnergy ρ u φ t := by
  rw [coldIonFreeEnergy_def]
  refine integral_nonneg fun x ↦ show (0 : ℝ) ≤ _ from ?_
  linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hρ x)) (sq_nonneg (u t x)),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (spaceDeriv φ t x)),
    TauCeti.PDE.maxwellBoltzmannU_nonneg (φ t x)]

private lemma coldIonFreeEnergy_eq_sum_integrals {ν : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) {t : ℝ} (ht : 0 ≤ t) :
    coldIonFreeEnergy ρ u φ t = (∫ x : UnitAddCircle, (1 / 2 : ℝ) * ρ t x * u t x ^ 2) +
      (∫ x : UnitAddCircle, (1 / 2 : ℝ) * spaceDeriv φ t x ^ 2) +
      ∫ x : UnitAddCircle, TauCeti.PDE.maxwellBoltzmannU (φ t x) := by
  obtain ⟨hρ_c, hu_c, hφ_c, hφx_c⟩ := continuous_freeEnergy_parts h ht
  rw [coldIonFreeEnergy_def,
    integral_add (f := fun x ↦ (1 / 2 : ℝ) * ρ t x * u t x ^ 2 + (1 / 2 : ℝ) * spaceDeriv φ t x ^ 2)
      (g := fun x ↦ TauCeti.PDE.maxwellBoltzmannU (φ t x)) (integrable_circle (by fun_prop))
      (integrable_circle (TauCeti.PDE.continuous_maxwellBoltzmannU.comp hφ_c)),
    integral_add (f := fun x ↦ (1 / 2 : ℝ) * ρ t x * u t x ^ 2)
      (g := fun x ↦ (1 / 2 : ℝ) * spaceDeriv φ t x ^ 2)
      (integrable_circle (by fun_prop)) (integrable_circle (by fun_prop))]

/-- Continuity of `t ↦ coldIonFreeEnergy ρ u φ t` on `[0, ∞)` for classical cold-ion
solutions. -/
theorem continuousOn_coldIonFreeEnergy {ν : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) :
    ContinuousOn (coldIonFreeEnergy ρ u φ) (Ici 0) := by
  rw [show coldIonFreeEnergy ρ u φ = fun t ↦ ∫ x : UnitAddCircle, (1 / 2 : ℝ) * ρ t x * u t x ^ 2 +
      (1 / 2 : ℝ) * spaceDeriv φ t x ^ 2 + TauCeti.PDE.maxwellBoltzmannU (φ t x) from
    funext (coldIonFreeEnergy_def ρ u φ)]
  exact UnitAddCircle.continuousOn_integral (continuousOn_spaceTimeLift_freeEnergy h)

private lemma hasDerivAt_freeEnergyIntegrand {ν : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) {τ : ℝ} (hτ : 0 < τ) (x : UnitAddCircle) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ρ s x * u s x ^ 2 +
        (1 / 2 : ℝ) * spaceDeriv φ s x ^ 2 + TauCeti.PDE.maxwellBoltzmannU (φ s x))
      ((1 / 2 : ℝ) * timeDeriv ρ τ x * u τ x ^ 2 + ρ τ x * u τ x * timeDeriv u τ x +
        spaceDeriv φ τ x * timeDeriv (spaceDeriv φ) τ x +
        φ τ x * Real.exp (φ τ x) * timeDeriv φ τ x) τ := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h1 : HasDerivAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) * ρ s (y : UnitAddCircle) * u s (y : UnitAddCircle) ^ 2)
      ((1 / 2 : ℝ) * timeDeriv ρ τ (y : UnitAddCircle) * u τ (y : UnitAddCircle) ^ 2 +
        ρ τ (y : UnitAddCircle) * u τ (y : UnitAddCircle) * timeDeriv u τ (y : UnitAddCircle)) τ :=
    (((hasDerivAt_time_of_contDiffOn (y := y) h.isClassicalEulerPoisson.contDiffOn_rho hτ).const_mul
      (1 / 2 : ℝ)).mul ((hasDerivAt_time_of_contDiffOn (y := y)
      h.isClassicalEulerPoisson.contDiffOn_u hτ).pow 2)).congr_deriv (by dsimp [Pi.pow_apply]; ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * spaceDeriv φ s (y : UnitAddCircle) ^ 2)
      (spaceDeriv φ τ (y : UnitAddCircle) * timeDeriv (spaceDeriv φ) τ (y : UnitAddCircle)) τ :=
    (((hasDerivAt_time_of_contDiffOn (y := y) h.contDiffOn_spaceDeriv_phi hτ).pow 2).const_mul
      (1 / 2 : ℝ)).congr_deriv (by ring)
  have h3 := (TauCeti.PDE.hasDerivAt_maxwellBoltzmannU (φ τ (y : UnitAddCircle))).comp τ
    (hasDerivAt_time_of_contDiffOn (y := y) h.contDiffOn_phi hτ)
  exact ((h1.add h2).add h3).congr_deriv (by ring)

private lemma integral_freeEnergy_kin {ν : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) {t : ℝ} (ht : 0 < t) :
    ∫ x : UnitAddCircle, ((1 / 2 : ℝ) * timeDeriv ρ t x * u t x ^ 2 +
        ρ t x * u t x * timeDeriv u t x) = -ν * (∫ x : UnitAddCircle, ρ t x * u t x ^ 2) -
      ∫ x : UnitAddCircle, ρ t x * u t x * spaceDeriv φ t x := by
  have hcd_ρ := UnitAddCircle.contDiff_circleLift_of_contDiffOn_spaceTimeLift
    h.isClassicalEulerPoisson.contDiffOn_rho ht
  have hcd_u := UnitAddCircle.contDiff_circleLift_of_contDiffOn_spaceTimeLift
    h.isClassicalEulerPoisson.contDiffOn_u ht
  have hcd_ρu3 :
      ContDiff ℝ 1 fun s : ℝ ↦ ρ t (s : UnitAddCircle) * u t (s : UnitAddCircle) ^ 3 :=
    hcd_ρ.mul (hcd_u.pow 3)
  obtain ⟨hρ_c, hu_c, _, hφx_c⟩ := continuous_freeEnergy_parts h ht.le
  have hρu3_x_c := VerticalOscillation.continuous_circleDeriv
    (f := fun y ↦ ρ t y * u t y ^ 3) hcd_ρu3
  have hkin_pt : ∀ x : UnitAddCircle, (1 / 2 : ℝ) * timeDeriv ρ t x * u t x ^ 2 +
        ρ t x * u t x * timeDeriv u t x = (-(1 / 2 : ℝ) * VerticalOscillation.circleDeriv 1
        (fun y ↦ ρ t y * u t y ^ 3) x - ν * (ρ t x * u t x ^ 2)) -
        ρ t x * u t x * spaceDeriv φ t x := fun x ↦ by
    have hdx_ρ := differentiableAt_circleShift_of_contDiff hcd_ρ x
    have hdx_u := differentiableAt_circleShift_of_contDiff hcd_u x
    have h_ρu3 : VerticalOscillation.circleDeriv 1 (fun y ↦ ρ t y * u t y ^ 3) x =
        spaceDeriv (fun τ y ↦ ρ τ y * u τ y) t x * (u t x * u t x) +
        (ρ t x * u t x) * (2 * u t x * spaceDeriv u t x) := by
      rw [show (fun y : UnitAddCircle ↦ ρ t y * u t y ^ 3) = fun y ↦
            (ρ t y * u t y) * (u t y * u t y) from funext fun _ ↦ by ring,
        circleDeriv_mul (f := fun z ↦ ρ t z * u t z) (g := fun z ↦ u t z * u t z)
          (hdx_ρ.mul hdx_u) (hdx_u.mul hdx_u), circleDeriv_mul (f := u t) (g := u t) hdx_u hdx_u]
      simp only [UnitAddCircle.spaceDeriv_apply]; ring
    rw [h_ρu3, show timeDeriv ρ t x = -spaceDeriv (fun τ y ↦ ρ τ y * u τ y) t x from by
        linarith [h.isClassicalEulerPoisson.continuity_eq ht x],
      show timeDeriv u t x = -u t x * spaceDeriv u t x - ν * u t x - spaceDeriv φ t x from by
        linarith [h.isClassicalEulerPoisson.momentum_eq ht x]]; ring
  rw [integral_congr_ae (Eventually.of_forall hkin_pt),
    integral_sub (f := fun x ↦ -(1 / 2 : ℝ) * VerticalOscillation.circleDeriv 1
        (fun y ↦ ρ t y * u t y ^ 3) x - ν * (ρ t x * u t x ^ 2))
      (g := fun x ↦ ρ t x * u t x * spaceDeriv φ t x)
      (integrable_circle (by fun_prop)) (integrable_circle (by fun_prop)),
    integral_sub (f := fun x ↦ -(1 / 2 : ℝ) * VerticalOscillation.circleDeriv 1
        (fun y ↦ ρ t y * u t y ^ 3) x)
      (g := fun x ↦ ν * (ρ t x * u t x ^ 2)) (integrable_circle (by fun_prop))
      (integrable_circle (by fun_prop)), integral_const_mul,
    VerticalOscillation.integral_circleDeriv_eq_zero hcd_ρu3,
    mul_zero, zero_sub, integral_const_mul]; ring

private lemma integral_freeEnergy_pot_ent {ν : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) {t : ℝ} (ht : 0 < t) :
    ∫ x : UnitAddCircle, (spaceDeriv φ t x * timeDeriv (spaceDeriv φ) t x +
        φ t x * Real.exp (φ t x) * timeDeriv φ t x) =
      ∫ x : UnitAddCircle, ρ t x * u t x * spaceDeriv φ t x := by
  have hcd_φ : ContDiff ℝ 1 (circleLift (φ t)) :=
    (h.isClassicalEulerPoisson.contDiff_phi ht.le).of_le (by norm_num)
  have hcd_φtx := contDiff_spaceDeriv_timeDeriv_phi h ht
  obtain ⟨_, _, hφ_c, hφx_c⟩ := continuous_freeEnergy_parts h ht.le
  have hφt_c := VerticalOscillation.continuous_of_continuous_lift
    (h.contDiff_timeDeriv_phi ht).continuous
  have hφtx_c := VerticalOscillation.continuous_of_continuous_lift hcd_φtx.continuous
  have hφtxx_c : Continuous (spaceDeriv (spaceDeriv (timeDeriv φ)) t) := by
    rw [UnitAddCircle.spaceDeriv_def]
    exact VerticalOscillation.continuous_circleDeriv hcd_φtx
  have h_ibp1 : ∫ x : UnitAddCircle, spaceDeriv φ t x * spaceDeriv (timeDeriv φ) t x =
      -∫ x : UnitAddCircle, φ t x * spaceDeriv (spaceDeriv (timeDeriv φ)) t x := by
    rw [← neg_inj, neg_neg, UnitAddCircle.spaceDeriv_def φ,
      UnitAddCircle.spaceDeriv_def (spaceDeriv (timeDeriv φ))]
    exact (UnitAddCircle.integral_mul_circleDeriv hcd_φ hcd_φtx).symm
  rw [show (fun x : UnitAddCircle ↦ spaceDeriv φ t x * timeDeriv (spaceDeriv φ) t x +
        φ t x * Real.exp (φ t x) * timeDeriv φ t x) = fun x ↦ spaceDeriv φ t x *
        spaceDeriv (timeDeriv φ) t x + φ t x * (Real.exp (φ t x) * timeDeriv φ t x) from
      funext fun x ↦ by rw [spaceDeriv_timeDeriv_phi_eq h ht x]; ring,
    integral_add (f := fun x ↦ spaceDeriv φ t x * spaceDeriv (timeDeriv φ) t x)
      (g := fun x ↦ φ t x * (Real.exp (φ t x) * timeDeriv φ t x))
      (integrable_circle (by fun_prop)) (integrable_circle (by fun_prop)), h_ibp1, ← integral_neg,
    ← integral_add (f := fun x ↦ -(φ t x * spaceDeriv (spaceDeriv (timeDeriv φ)) t x))
      (g := fun x ↦ φ t x * (Real.exp (φ t x) * timeDeriv φ t x))
      (integrable_circle (by fun_prop)) (integrable_circle (by fun_prop)),
    show (fun x : UnitAddCircle ↦ -(φ t x * spaceDeriv (spaceDeriv (timeDeriv φ)) t x) +
        φ t x * (Real.exp (φ t x) * timeDeriv φ t x)) = fun x ↦ φ t x *
        (-(spaceDeriv (spaceDeriv (timeDeriv φ)) t x) + Real.exp (φ t x) * timeDeriv φ t x) from
      funext fun _ ↦ by ring,
    integral_congr_ae (Eventually.of_forall fun x ↦
      congrArg (φ t x * ·) (h.timeDeriv_poisson ht x)), integral_mul_timeDeriv_rho h ht hcd_φ]
  exact integral_congr_ae
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [← UnitAddCircle.spaceDeriv_apply])

/-- Energy dissipation law (3.1): for any classical cold-ion Euler–Poisson solution and `t > 0`,
`(d/dt) coldIonFreeEnergy ρ u φ t = -ν ∫ ρ(t, x) u(t, x)² dx`. -/
theorem hasDerivAt_coldIonFreeEnergy {ν : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (coldIonFreeEnergy ρ u φ) (-ν * ∫ x : UnitAddCircle, ρ t x * u t x ^ 2) t := by
  let Et : ℝ → UnitAddCircle → ℝ := fun τ x ↦ (1 / 2 : ℝ) * timeDeriv ρ τ x * u τ x ^ 2 +
    ρ τ x * u τ x * timeDeriv u τ x + spaceDeriv φ τ x * timeDeriv (spaceDeriv φ) τ x +
    φ τ x * Real.exp (φ τ x) * timeDeriv φ τ x
  have hEt_cont : ContinuousOn (spaceTimeLift Et) (Ioi 0 ×ˢ univ) := by
    have h1 := continuousOn_Ioi_of_Ici h.isClassicalEulerPoisson.continuousOn_rho
    have h2 := UnitAddCircle.continuousOn_spaceTimeLift_timeDeriv
      h.isClassicalEulerPoisson.contDiffOn_rho
    have h3 := continuousOn_Ioi_of_Ici h.isClassicalEulerPoisson.continuousOn_u
    have h4 := UnitAddCircle.continuousOn_spaceTimeLift_timeDeriv
      h.isClassicalEulerPoisson.contDiffOn_u
    have h5 := continuousOn_Ioi_of_Ici h.isClassicalEulerPoisson.continuousOn_spaceDeriv_phi
    have h6 := UnitAddCircle.continuousOn_spaceTimeLift_timeDeriv h.contDiffOn_spaceDeriv_phi
    have h7 := continuousOn_Ioi_of_Ici h.continuousOn_phi
    have h8 := UnitAddCircle.continuousOn_spaceTimeLift_timeDeriv h.contDiffOn_phi
    simpa only [UnitAddCircle.spaceTimeLift_def, UnitAddCircle.spaceTimeLift_apply, Et] using
      (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * spaceTimeLift (timeDeriv ρ) p *
        spaceTimeLift u p ^ 2 + spaceTimeLift ρ p * spaceTimeLift u p *
        spaceTimeLift (timeDeriv u) p + spaceTimeLift (spaceDeriv φ) p *
        spaceTimeLift (timeDeriv (spaceDeriv φ)) p + spaceTimeLift φ p *
        Real.exp (spaceTimeLift φ p) * spaceTimeLift (timeDeriv φ) p) (Ioi 0 ×ˢ univ))
  have hderiv := hasDerivAt_integral_of_timeDeriv_eq ht (continuousOn_spaceTimeLift_freeEnergy h)
    hEt_cont fun τ hτ x ↦ hasDerivAt_freeEnergyIntegrand h hτ x
  obtain ⟨hρ_c, hu_c, hφ_c, hφx_c⟩ := continuous_freeEnergy_parts h ht.le
  have hρt_c := UnitAddCircle.continuous_timeDeriv_of_contDiffOn
    h.isClassicalEulerPoisson.contDiffOn_rho ht
  have hut_c := UnitAddCircle.continuous_timeDeriv_of_contDiffOn
    h.isClassicalEulerPoisson.contDiffOn_u ht
  have hφt_c := UnitAddCircle.continuous_timeDeriv_of_contDiffOn h.contDiffOn_phi ht
  have hφxt_c := UnitAddCircle.continuous_timeDeriv_of_contDiffOn h.contDiffOn_spaceDeriv_phi ht
  rw [show ∫ x : UnitAddCircle, Et t x = -ν * ∫ x : UnitAddCircle, ρ t x * u t x ^ 2 by
      rw [show (fun x : UnitAddCircle ↦ Et t x) = fun x ↦ ((1 / 2 : ℝ) * timeDeriv ρ t x *
            u t x ^ 2 + ρ t x * u t x * timeDeriv u t x) + (spaceDeriv φ t x *
            timeDeriv (spaceDeriv φ) t x + φ t x * Real.exp (φ t x) * timeDeriv φ t x) from
          funext fun _ ↦ by dsimp [Et]; ring,
        integral_add (f := fun x ↦ (1 / 2 : ℝ) * timeDeriv ρ t x * u t x ^ 2 + ρ t x * u t x *
          timeDeriv u t x) (g := fun x ↦ spaceDeriv φ t x * timeDeriv (spaceDeriv φ) t x +
          φ t x * Real.exp (φ t x) * timeDeriv φ t x) (integrable_circle (by fun_prop))
          (integrable_circle (by fun_prop)),
        integral_freeEnergy_kin h ht, integral_freeEnergy_pot_ent h ht]; ring] at hderiv
  simpa only [show coldIonFreeEnergy ρ u φ = fun τ ↦ ∫ x : UnitAddCircle, (1 / 2 : ℝ) *
      ρ τ x * u τ x ^ 2 + (1 / 2 : ℝ) * spaceDeriv φ τ x ^ 2 +
      TauCeti.PDE.maxwellBoltzmannU (φ τ x) from funext (coldIonFreeEnergy_def ρ u φ)] using hderiv

/-- Monotonicity of `coldIonFreeEnergy`: for any classical cold-ion solution with uniform density
bounds, `t ↦ coldIonFreeEnergy ρ u φ t` is antitone on `[0, ∞)`. -/
theorem coldIonFreeEnergy_antitoneOn {ν ρMin ρMax M : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) :
    AntitoneOn (coldIonFreeEnergy ρ u φ) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (continuousOn_coldIonFreeEnergy h)
    (f' := fun t ↦ -ν * ∫ x : UnitAddCircle, ρ t x * u t x ^ 2)
    (fun t ht ↦ by
      rw [interior_Ici] at ht; exact (hasDerivAt_coldIonFreeEnergy h ht).hasDerivWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ici] at ht
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h.isClassicalEulerPoisson.nu_pos.le)
    (integral_nonneg fun x ↦ mul_nonneg (hb.rho_pos ht.le x).le (sq_nonneg _))

/-- Energy bounded by initial energy: `coldIonFreeEnergy ρ u φ t ≤ coldIonFreeEnergy ρ u φ 0`
for all `t ≥ 0`. -/
theorem coldIonFreeEnergy_le_initial {ν ρMin ρMax M : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) {t : ℝ} (ht : 0 ≤ t) :
    coldIonFreeEnergy ρ u φ t ≤ coldIonFreeEnergy ρ u φ 0 :=
  coldIonFreeEnergy_antitoneOn h hb (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht

/-- Continuity of `t ↦ coldIonCross u φ t` on `[0, ∞)` when `spaceTimeLift u` and
`spaceTimeLift (spaceDeriv φ)` are continuous on `[0, ∞) × ℝ`. -/
theorem continuousOn_coldIonCross {u φ : ℝ → UnitAddCircle → ℝ}
    (hu : ContinuousOn (spaceTimeLift u) (Ici 0 ×ˢ univ))
    (hφx : ContinuousOn (spaceTimeLift (spaceDeriv φ)) (Ici 0 ×ˢ univ)) :
    ContinuousOn (coldIonCross u φ) (Ici 0) := by
  rw [show coldIonCross u φ = fun t ↦ ∫ x : UnitAddCircle, u t x * spaceDeriv φ t x from
    funext (coldIonCross_def u φ)]
  exact UnitAddCircle.continuousOn_integral (by
    simpa only [UnitAddCircle.spaceTimeLift_def, UnitAddCircle.spaceTimeLift_apply] using
      hu.fun_mul hφx)

end FreeEnergyAndCross

/-! ### Potential bounds and Maxwell–Boltzmann entropy estimates -/

section PotentialAndEntropy

/-- Pointwise `L^∞` potential bound `|φ(t, x)| ≤ √(2 ℰ(t))` for `t ≥ 0` when `ρ(t, ·) ≥ 0`. -/
theorem abs_phi_le_sqrt_two_energy {ν : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) {t : ℝ}
    (hρ : ∀ y : UnitAddCircle, 0 ≤ ρ t y) (ht : 0 ≤ t) (x : UnitAddCircle) :
    |φ t x| ≤ √(2 * coldIonFreeEnergy ρ u φ t) := by
  obtain ⟨x₀, hx₀⟩ := h.exists_phi_eq_zero ht
  have hφ1 : ContDiff ℝ 1 (circleLift (φ t)) :=
    (h.isClassicalEulerPoisson.contDiff_phi ht).of_le (by norm_num)
  have h_sobolev : |φ t x| ≤ √(∫ y : UnitAddCircle, spaceDeriv φ t y ^ 2) := by
    simpa only [UnitAddCircle.spaceDeriv_apply] using
      UnitAddCircle.abs_le_sqrt_integral_sq_circleDeriv_of_exists_zero hφ1 hx₀ x
  have hK : 0 ≤ ∫ y : UnitAddCircle, (1 / 2 : ℝ) * ρ t y * u t y ^ 2 :=
    integral_nonneg fun y ↦ mul_nonneg (mul_nonneg (by norm_num) (hρ y)) (sq_nonneg _)
  have hU : 0 ≤ ∫ y : UnitAddCircle, TauCeti.PDE.maxwellBoltzmannU (φ t y) :=
    integral_nonneg fun y ↦ TauCeti.PDE.maxwellBoltzmannU_nonneg (φ t y)
  have h_int_le : ∫ y : UnitAddCircle, spaceDeriv φ t y ^ 2 ≤ 2 * coldIonFreeEnergy ρ u φ t := by
    rw [coldIonFreeEnergy_eq_sum_integrals h ht,
      show ∫ y : UnitAddCircle, (1 / 2 : ℝ) * spaceDeriv φ t y ^ 2 =
        (1 / 2 : ℝ) * ∫ y : UnitAddCircle, spaceDeriv φ t y ^ 2 from integral_const_mul _ _]
    linarith
  exact h_sobolev.trans (Real.sqrt_le_sqrt h_int_le)

/-- Initial potential amplitude `A = √(2 ℰ(0))`. -/
def coldIonAmp (ρ u φ : ℝ → UnitAddCircle → ℝ) : ℝ := √(2 * coldIonFreeEnergy ρ u φ 0)

theorem coldIonAmp_def (ρ u φ : ℝ → UnitAddCircle → ℝ) :
    coldIonAmp ρ u φ = √(2 * coldIonFreeEnergy ρ u φ 0) := by rfl

/-- Nonnegativity `0 ≤ coldIonAmp ρ u φ`. -/
theorem coldIonAmp_nonneg (ρ u φ : ℝ → UnitAddCircle → ℝ) : 0 ≤ coldIonAmp ρ u φ :=
  Real.sqrt_nonneg _

/-- Uniform-in-time potential bound `|φ(t, x)| ≤ coldIonAmp ρ u φ` for `t ≥ 0`. -/
theorem abs_phi_le_coldIonAmp {ν ρMin ρMax M : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) {t : ℝ} (ht : 0 ≤ t) (x : UnitAddCircle) :
    |φ t x| ≤ coldIonAmp ρ u φ := by
  rw [coldIonAmp_def]
  exact (abs_phi_le_sqrt_two_energy h (fun y ↦ (hb.rho_pos ht y).le) ht x).trans
    (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (coldIonFreeEnergy_le_initial h hb ht) (by norm_num)))

/-- Pointwise quadratic comparison `U(r) ≤ (1 / 2) * exp A * (exp r - 1)²` for `0 ≤ A` and
`-A ≤ r`. -/
theorem maxwellBoltzmannU_le_half_exp_mul_exp_sub_one_sq {A r : ℝ} (hA : 0 ≤ A) (hr : -A ≤ r) :
    TauCeti.PDE.maxwellBoltzmannU r ≤ (1 / 2 : ℝ) * Real.exp A * (Real.exp r - 1) ^ 2 := by
  let h : ℝ → ℝ := fun s ↦ Real.exp A * (Real.exp s - 1) - s
  have hh_deriv : ∀ s : ℝ, HasDerivAt h (Real.exp A * Real.exp s - 1) s := fun s ↦
    (((Real.hasDerivAt_exp s).sub_const 1).const_mul (Real.exp A)).sub
      (hasDerivAt_id s) |>.congr_deriv (by ring)
  have hh_mono : MonotoneOn h (Ici (-A)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (-A)) (by fun_prop)
      (fun s _ ↦ (hh_deriv s).hasDerivWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    linarith [Real.one_le_exp (by linarith [mem_Ioi.1 hs] : 0 ≤ A + s), Real.exp_add A s]
  have hh0 : h 0 = 0 := by simp [h]
  have h0_mem : (0 : ℝ) ∈ Ici (-A) := mem_Ici.2 (by linarith)
  let g : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * Real.exp A * (Real.exp s - 1) ^ 2 - TauCeti.PDE.maxwellBoltzmannU s
  have hg_cont : Continuous g := by have h_u := TauCeti.PDE.continuous_maxwellBoltzmannU; fun_prop
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (Real.exp s * h s) s := fun s ↦
    ((((Real.hasDerivAt_exp s).sub_const 1).pow 2).const_mul ((1 / 2 : ℝ) * Real.exp A)).sub
      (TauCeti.PDE.hasDerivAt_maxwellBoltzmannU s) |>.congr_deriv (by dsimp [h]; ring)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_nonneg : 0 ≤ g r := by
    rcases le_or_gt 0 r with hr_ge | hr_lt
    · have hg_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont.continuousOn
        (fun s _ ↦ (hg_deriv s).hasDerivWithinAt) fun s hs ↦ by
          rw [interior_Ici] at hs
          have hhs : 0 ≤ h s := by
            simpa only [hh0] using hh_mono h0_mem
              (mem_Ici.2 (by linarith [mem_Ioi.1 hs])) (mem_Ioi.1 hs).le
          exact mul_nonneg (Real.exp_pos _).le hhs
      simpa only [hg0] using hg_mono (mem_Ici.2 le_rfl) (mem_Ici.2 hr_ge) hr_ge
    · have hg_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (-A) 0)
        hg_cont.continuousOn (fun s _ ↦ (hg_deriv s).hasDerivWithinAt) fun s hs ↦ by
          rw [interior_Icc] at hs
          have hhs : h s ≤ 0 := by
            simpa only [hh0] using hh_mono
              (mem_Ici.2 (mem_Ioo.1 hs).1.le) h0_mem (mem_Ioo.1 hs).2.le
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hhs
      simpa only [hg0] using hg_anti (mem_Icc.2 ⟨hr, hr_lt.le⟩) (mem_Icc.2 ⟨by linarith, le_rfl⟩)
        hr_lt.le
  dsimp only [g] at hg_nonneg; linarith

/-- Entropy-to-electric-energy control:
`∫ U(φ(t, x)) dx ≤ (exp (3 * coldIonAmp ρ u φ) / 4) * ∫ (∂_x φ(t, x))² dx` for `t ≥ 0`. -/
theorem integral_maxwellBoltzmannU_phi_le {ν ρMin ρMax M : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : UnitAddCircle, TauCeti.PDE.maxwellBoltzmannU (φ t x) ≤
      (Real.exp (3 * coldIonAmp ρ u φ) / 4) * ∫ x : UnitAddCircle, spaceDeriv φ t x ^ 2 := by
  let A := coldIonAmp ρ u φ
  have hφ1 : ContDiff ℝ 1 (circleLift (φ t)) :=
    (h.isClassicalEulerPoisson.contDiff_phi ht).of_le (by norm_num)
  have hφ_c := VerticalOscillation.continuous_of_continuous_lift hφ1.continuous
  have hφx_c : Continuous (spaceDeriv φ t) := by
    rw [UnitAddCircle.spaceDeriv_def]
    exact VerticalOscillation.continuous_circleDeriv hφ1
  have hcd_exp : ContDiff ℝ 1 fun s : ℝ ↦ Real.exp (φ t (s : UnitAddCircle)) := hφ1.exp
  have h_int1 : ∫ x : UnitAddCircle, TauCeti.PDE.maxwellBoltzmannU (φ t x) ≤
      (1 / 2 : ℝ) * Real.exp A * ∫ x : UnitAddCircle, (Real.exp (φ t x) - 1) ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_circle (TauCeti.PDE.continuous_maxwellBoltzmannU.comp hφ_c))
      (integrable_circle (by fun_prop)) fun x ↦ maxwellBoltzmannU_le_half_exp_mul_exp_sub_one_sq
        (coldIonAmp_nonneg ρ u φ) (abs_le.1 (abs_phi_le_coldIonAmp h hb ht x)).1
  have hmean_one : ∫ x : UnitAddCircle, Real.exp (φ t x) = 1 := by
    have hneu := h.exp_phi_neutrality ht
    rw [integral_sub (integrable_circle hφ_c.rexp) (integrable_const 1),
      integral_const_unitAddCircle, sub_eq_zero] at hneu; exact hneu
  have h_poin : ∫ x : UnitAddCircle, (Real.exp (φ t x) - 1) ^ 2 ≤
      (1 / 4 : ℝ) *
        ∫ x : UnitAddCircle,
          VerticalOscillation.circleDeriv 1 (fun y ↦ Real.exp (φ t y)) x ^ 2 := by
    simpa only [hmean_one] using
      UnitAddCircle.integral_sub_integral_sq_le_quarter_integral_sq_circleDeriv
        (g := fun y ↦ Real.exp (φ t y)) hcd_exp
  have h_int2 :
      ∫ x : UnitAddCircle, VerticalOscillation.circleDeriv 1 (fun y ↦ Real.exp (φ t y)) x ^ 2 ≤
        Real.exp (2 * A) * ∫ x : UnitAddCircle, spaceDeriv φ t x ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono
      (integrable_circle ((VerticalOscillation.continuous_circleDeriv hcd_exp).pow 2))
      (integrable_circle (by fun_prop)) fun x ↦ by
        rw [circleDeriv_comp_exp (differentiableAt_circleShift_of_contDiff hφ1 x), mul_pow,
          ← UnitAddCircle.spaceDeriv_apply, ← Real.exp_nat_mul]
        have hexp_le := Real.exp_le_exp.2 (show 2 * φ t x ≤ 2 * A by
          linarith [(abs_le.1 (abs_phi_le_coldIonAmp h hb ht x)).2])
        exact mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_ofNat, mul_comm] using hexp_le)
          (sq_nonneg _)
  have h_comb : (1 / 2 : ℝ) * Real.exp A * ((1 / 4 : ℝ) * (Real.exp (2 * A) *
      ∫ x : UnitAddCircle, spaceDeriv φ t x ^ 2)) ≤
      (Real.exp (3 * A) / 4) * ∫ x : UnitAddCircle, spaceDeriv φ t x ^ 2 := by
    rw [show (1 / 2 : ℝ) * Real.exp A * ((1 / 4 : ℝ) * (Real.exp (2 * A) * ∫ x : UnitAddCircle,
        spaceDeriv φ t x ^ 2)) = (Real.exp (3 * A) / 8) * ∫ x : UnitAddCircle, spaceDeriv φ t x ^ 2
        by rw [show Real.exp (3 * A) = Real.exp A * Real.exp (2 * A) by
          rw [← Real.exp_add, show A + 2 * A = 3 * A by ring]]; ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num)
      (by norm_num)) (integral_nonneg fun _ ↦ sq_nonneg _)
  exact h_int1.trans ((mul_le_mul_of_nonneg_left (h_poin.trans (mul_le_mul_of_nonneg_left
    h_int2 (by norm_num))) (mul_nonneg (by norm_num) (Real.exp_pos _).le)).trans h_comb)

end PotentialAndEntropy

/-! ### Hypocoercivity estimates and exponential decay -/

section Hypocoercivity

/-- Lyapunov coupling parameter `λ = min (ν / ((M + ν)² / ρMin + (1 / ρMin + ρMax))) (ρMin / 2)`. -/
def coldIonLambda (ν ρMin ρMax M : ℝ) : ℝ :=
  min (ν / ((M + ν) ^ 2 / ρMin + (1 / ρMin + ρMax))) (ρMin / 2)

theorem coldIonLambda_def (ν ρMin ρMax M : ℝ) : coldIonLambda ν ρMin ρMax M =
    min (ν / ((M + ν) ^ 2 / ρMin + (1 / ρMin + ρMax))) (ρMin / 2) := by rfl

/-- Positivity `0 < coldIonLambda ν ρMin ρMax M` when `ν, ρMin, ρMax > 0`. -/
theorem coldIonLambda_pos {ν ρMin ρMax M : ℝ}
    (hν : 0 < ν) (hρMin : 0 < ρMin) (hρMax : 0 < ρMax) : 0 < coldIonLambda ν ρMin ρMax M := by
  rw [coldIonLambda_def]
  exact lt_min (div_pos hν (add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg (M + ν)) hρMin.le)
    (add_pos (one_div_pos.2 hρMin) hρMax))) (half_pos hρMin)

/-- Hypocoercivity energy dissipation rate `κ = (λ / 2) * exp (-3 √(2 E₀))`. -/
def coldIonKappa (ν ρMin ρMax M E₀ : ℝ) : ℝ :=
  (coldIonLambda ν ρMin ρMax M / 2) * Real.exp (-3 * √(2 * E₀))

theorem coldIonKappa_def (ν ρMin ρMax M E₀ : ℝ) : coldIonKappa ν ρMin ρMax M E₀ =
    (coldIonLambda ν ρMin ρMax M / 2) * Real.exp (-3 * √(2 * E₀)) := by rfl

/-- Positivity `0 < coldIonKappa ν ρMin ρMax M E₀` when `ν, ρMin, ρMax > 0`. -/
theorem coldIonKappa_pos {ν ρMin ρMax M E₀ : ℝ}
    (hν : 0 < ν) (hρMin : 0 < ρMin) (hρMax : 0 < ρMax) :
    0 < coldIonKappa ν ρMin ρMax M E₀ :=
  mul_pos (half_pos (coldIonLambda_pos hν hρMin hρMax)) (Real.exp_pos _)

/-- Comparison showing why `coldIonKappa` uses `(λ / 2) * exp (-3 √(2 E₀))`: when
`0 < ρMin ≤ 1 ≤ ρMax`, `Λ ≥ 2` gives `λ ≤ ν / 2`, so `(λ / 2) * exp (-3 √(2 E₀))`
unconditionally bounds `min ν (min (λ / 2) (λ * exp (-3 √(2 E₀))))` from below. -/
theorem coldIonKappa_le_min_coeffs {ν ρMin ρMax M E₀ : ℝ}
    (hν : 0 < ν) (hρMin : 0 < ρMin) (hρMin1 : ρMin ≤ 1) (hρMax1 : 1 ≤ ρMax) :
    coldIonKappa ν ρMin ρMax M E₀ ≤ min ν (min (coldIonLambda ν ρMin ρMax M / 2)
      (coldIonLambda ν ρMin ρMax M * Real.exp (-3 * √(2 * E₀)))) := by
  let lam := coldIonLambda ν ρMin ρMax M
  have hCap2 : 2 ≤ (M + ν) ^ 2 / ρMin + (1 / ρMin + ρMax) := by
    linarith [div_nonneg (sq_nonneg (M + ν)) hρMin.le, (one_le_div hρMin).2 hρMin1]
  have hlam_pos : 0 < lam := coldIonLambda_pos hν hρMin (by linarith)
  have hlam_nu : lam ≤ ν / 2 :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_left hν.le (by norm_num) hCap2)
  have hkap_half : coldIonKappa ν ρMin ρMax M E₀ ≤ lam / 2 :=
    (coldIonKappa_def _ _ _ _ _).symm ▸ mul_le_of_le_one_right (half_pos hlam_pos).le
      (Real.exp_le_one_iff.2 (by linarith [Real.sqrt_nonneg (2 * E₀)]))
  refine le_min (hkap_half.trans (by linarith)) (le_min hkap_half ?_)
  rw [coldIonKappa_def]; nlinarith [(Real.exp_pos (-3 * √(2 * E₀))).le, hlam_pos.le]

/-- Exponential decay rate `r = (2 / 3) * coldIonKappa ν ρMin ρMax M E₀`. -/
def coldIonEnergyRate (ν ρMin ρMax M E₀ : ℝ) : ℝ :=
  (2 / 3 : ℝ) * coldIonKappa ν ρMin ρMax M E₀

theorem coldIonEnergyRate_def (ν ρMin ρMax M E₀ : ℝ) :
    coldIonEnergyRate ν ρMin ρMax M E₀ = (2 / 3 : ℝ) * coldIonKappa ν ρMin ρMax M E₀ := by rfl

/-- Positivity `0 < coldIonEnergyRate ν ρMin ρMax M E₀` when `ν, ρMin, ρMax > 0`. -/
theorem coldIonEnergyRate_pos {ν ρMin ρMax M E₀ : ℝ}
    (hν : 0 < ν) (hρMin : 0 < ρMin) (hρMax : 0 < ρMax) :
    0 < coldIonEnergyRate ν ρMin ρMax M E₀ :=
  mul_pos (by norm_num) (coldIonKappa_pos hν hρMin hρMax)

/-- Derivative identity for the crossing functional `𝒞(t) = ∫ u(t, x) ∂_x φ(t, x) dx` at `t > 0`. -/
theorem hasDerivAt_coldIonCross {ν : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (coldIonCross u φ)
      (-(∫ x : UnitAddCircle, (u t x * spaceDeriv u t x + ν * u t x) * spaceDeriv φ t x) -
        (∫ x : UnitAddCircle, spaceDeriv φ t x ^ 2) +
        ∫ x : UnitAddCircle, u t x * spaceDeriv (timeDeriv φ) t x) t := by
  let C : ℝ → UnitAddCircle → ℝ := fun τ x ↦ u τ x * spaceDeriv φ τ x
  let Ct : ℝ → UnitAddCircle → ℝ := fun τ x ↦
    timeDeriv u τ x * spaceDeriv φ τ x + u τ x * timeDeriv (spaceDeriv φ) τ x
  have hC_cont : ContinuousOn (spaceTimeLift C) (Ici 0 ×ˢ univ) := by
    simpa only [UnitAddCircle.spaceTimeLift_def, UnitAddCircle.spaceTimeLift_apply, C] using
      h.isClassicalEulerPoisson.continuousOn_u.fun_mul
        h.isClassicalEulerPoisson.continuousOn_spaceDeriv_phi
  have hCt_cont : ContinuousOn (spaceTimeLift Ct) (Ioi 0 ×ˢ univ) := by
    have hu_c := continuousOn_Ioi_of_Ici h.isClassicalEulerPoisson.continuousOn_u
    have hut_c := UnitAddCircle.continuousOn_spaceTimeLift_timeDeriv
      h.isClassicalEulerPoisson.contDiffOn_u
    have hφx_c := continuousOn_Ioi_of_Ici h.isClassicalEulerPoisson.continuousOn_spaceDeriv_phi
    have hφxt_c := UnitAddCircle.continuousOn_spaceTimeLift_timeDeriv h.contDiffOn_spaceDeriv_phi
    simpa only [UnitAddCircle.spaceTimeLift_def, UnitAddCircle.spaceTimeLift_apply, Ct] using
      (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ spaceTimeLift (timeDeriv u) p *
        spaceTimeLift (spaceDeriv φ) p + spaceTimeLift u p *
        spaceTimeLift (timeDeriv (spaceDeriv φ)) p) (Ioi 0 ×ˢ univ))
  have hderiv := hasDerivAt_integral_of_timeDeriv_eq ht hC_cont hCt_cont fun τ hτ x ↦ by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (hasDerivAt_time_of_contDiffOn h.isClassicalEulerPoisson.contDiffOn_u hτ).mul
      (hasDerivAt_time_of_contDiffOn h.contDiffOn_spaceDeriv_phi hτ)
  obtain ⟨_, hu_c, _, hφx_c⟩ := continuous_freeEnergy_parts h ht.le
  have hux_c := UnitAddCircle.continuous_spaceDeriv_of_contDiffOn
    h.isClassicalEulerPoisson.contDiffOn_u ht
  have hφtx_c :=
    VerticalOscillation.continuous_of_continuous_lift
      (contDiff_spaceDeriv_timeDeriv_phi h ht).continuous
  have h_pt : ∀ x : UnitAddCircle, Ct t x = (-((u t x * spaceDeriv u t x + ν * u t x) *
      spaceDeriv φ t x) - spaceDeriv φ t x ^ 2) + u t x * spaceDeriv (timeDeriv φ) t x :=
    fun x ↦ by
      have hut : timeDeriv u t x = -u t x * spaceDeriv u t x - ν * u t x - spaceDeriv φ t x := by
        linarith [h.isClassicalEulerPoisson.momentum_eq ht x]
      dsimp only [Ct]; rw [hut, spaceDeriv_timeDeriv_phi_eq h ht x]; ring
  rw [integral_congr_ae (Eventually.of_forall h_pt),
    integral_add (f := fun x ↦ -((u t x * spaceDeriv u t x + ν * u t x) * spaceDeriv φ t x) -
      spaceDeriv φ t x ^ 2) (g := fun x ↦ u t x * spaceDeriv (timeDeriv φ) t x)
      (integrable_circle (by fun_prop)) (integrable_circle (by fun_prop)),
    integral_sub (f := fun x ↦ -((u t x * spaceDeriv u t x + ν * u t x) * spaceDeriv φ t x))
      (g := fun x ↦ spaceDeriv φ t x ^ 2) (integrable_circle (by fun_prop))
      (integrable_circle (by fun_prop)), integral_neg] at hderiv
  simpa only [show coldIonCross u φ = fun τ ↦ ∫ x : UnitAddCircle, C τ x from
    funext (coldIonCross_def u φ)] using hderiv

/-- Crossing functional bound `|𝒞(t)| ≤ (1 / ρMin) * ℰ(t)` for `t ≥ 0`. -/
theorem abs_coldIonCross_le {ν ρMin ρMax M : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) {t : ℝ} (ht : 0 ≤ t) :
    |coldIonCross u φ t| ≤ (1 / ρMin) * coldIonFreeEnergy ρ u φ t := by
  obtain ⟨hρ_c, hu_c, hφ_c, hφx_c⟩ := continuous_freeEnergy_parts h ht
  have h_ent_c := TauCeti.PDE.continuous_maxwellBoltzmannU.comp hφ_c
  have h_one_le_inv : 1 ≤ 1 / ρMin := (one_le_div hb.rhoMin_pos).2 (h.rhoMin_le_one hb)
  have hpt : ∀ x : UnitAddCircle, |u t x * spaceDeriv φ t x| ≤ (1 / ρMin) * ((1 / 2 : ℝ) *
      ρ t x * u t x ^ 2 + (1 / 2 : ℝ) * spaceDeriv φ t x ^ 2 +
      TauCeti.PDE.maxwellBoltzmannU (φ t x)) := fun x ↦ by
    have hyoung : |u t x * spaceDeriv φ t x| ≤ (1 / 2 : ℝ) * u t x ^ 2 +
        (1 / 2 : ℝ) * spaceDeriv φ t x ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|u t x| - |spaceDeriv φ t x|), sq_abs (u t x),
        sq_abs (spaceDeriv φ t x)]
    have h1 := half_coeff_sq_le_div_mul_half_rho_sq hb.rhoMin_pos (hb.le_rho ht x)
      (c := 1) (a := u t x)
    have h2 : (1 / 2 : ℝ) * spaceDeriv φ t x ^ 2 ≤ (1 / ρMin) *
        ((1 / 2 : ℝ) * spaceDeriv φ t x ^ 2) :=
      le_mul_of_one_le_left (mul_nonneg (by norm_num) (sq_nonneg _)) h_one_le_inv
    linarith [mul_nonneg (one_div_nonneg.2 hb.rhoMin_pos.le)
      (TauCeti.PDE.maxwellBoltzmannU_nonneg (φ t x))]
  rw [coldIonCross_def, coldIonFreeEnergy_def, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (integrable_circle (by fun_prop)) (integrable_circle (by fun_prop)) hpt)

/-- Lyapunov norm equivalence `(1/2) ℰ(t) ≤ ℰ(t) + λ 𝒞(t) ≤ (3/2) ℰ(t)` for `t ≥ 0`. -/
theorem coldIon_lyapunov_equiv {ν ρMin ρMax M : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * coldIonFreeEnergy ρ u φ t ≤ coldIonFreeEnergy ρ u φ t +
        coldIonLambda ν ρMin ρMax M * coldIonCross u φ t ∧
      coldIonFreeEnergy ρ u φ t + coldIonLambda ν ρMin ρMax M * coldIonCross u φ t ≤
        (3 / 2 : ℝ) * coldIonFreeEnergy ρ u φ t := by
  let lam := coldIonLambda ν ρMin ρMax M
  have hlam_pos : 0 < lam :=
    coldIonLambda_pos h.isClassicalEulerPoisson.nu_pos hb.rhoMin_pos hb.rhoMax_pos
  have h_div : lam * (1 / ρMin) ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (one_div_nonneg.2 hb.rhoMin_pos.le)).trans_eq (by field_simp [hb.rhoMin_pos.ne'])
  have hE_nonneg := coldIonFreeEnergy_nonneg (u := u) (φ := φ) fun x ↦ (hb.rho_pos ht x).le
  have h_abs : |lam * coldIonCross u φ t| ≤ (1 / 2 : ℝ) * coldIonFreeEnergy ρ u φ t := by
    rw [abs_mul, abs_of_pos hlam_pos]
    exact (mul_le_mul_of_nonneg_left (abs_coldIonCross_le h hb ht) hlam_pos.le).trans <| by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_div hE_nonneg
  exact ⟨by linarith [(abs_le.1 h_abs).1], by linarith [(abs_le.1 h_abs).2]⟩

private lemma coldIonCross_term_I_le {ν ρMin ρMax M : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) {t : ℝ} (ht : 0 < t) :
    -(∫ x : UnitAddCircle, (u t x * spaceDeriv u t x + ν * u t x) * spaceDeriv φ t x) ≤
      ((M + ν) ^ 2 / ρMin) * (∫ x : UnitAddCircle, (1 / 2 : ℝ) * ρ t x * u t x ^ 2) +
        ∫ x : UnitAddCircle, (1 / 2 : ℝ) * spaceDeriv φ t x ^ 2 := by
  obtain ⟨hρ_c, hu_c, _, hφx_c⟩ := continuous_freeEnergy_parts h ht.le
  have hux_c := UnitAddCircle.continuous_spaceDeriv_of_contDiffOn
    h.isClassicalEulerPoisson.contDiffOn_u ht
  have hpt : ∀ x : UnitAddCircle, -((u t x * spaceDeriv u t x + ν * u t x) * spaceDeriv φ t x) ≤
      ((M + ν) ^ 2 / ρMin) * ((1 / 2 : ℝ) * ρ t x * u t x ^ 2) +
        (1 / 2 : ℝ) * spaceDeriv φ t x ^ 2 := fun x ↦ by
    have h_coeff : |spaceDeriv u t x + ν| ≤ M + ν := (abs_add_le _ _).trans <| by
      rw [abs_of_pos h.isClassicalEulerPoisson.nu_pos]
      exact add_le_add (hb.spaceDeriv_u_abs_le ht.le x) le_rfl
    have h_abs_I : -((u t x * spaceDeriv u t x + ν * u t x) * spaceDeriv φ t x) ≤
        (M + ν) * |u t x| * |spaceDeriv φ t x| := by
      rw [show (u t x * spaceDeriv u t x + ν * u t x) * spaceDeriv φ t x =
          u t x * (spaceDeriv u t x + ν) * spaceDeriv φ t x by ring]
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_coeff (abs_nonneg (u t x)))
        (abs_nonneg (spaceDeriv φ t x))]
    have hyoung : (M + ν) * |u t x| * |spaceDeriv φ t x| ≤ (1 / 2 : ℝ) * (M + ν) ^ 2 * u t x ^ 2 +
        (1 / 2 : ℝ) * spaceDeriv φ t x ^ 2 := by
      nlinarith [sq_nonneg ((M + ν) * |u t x| - |spaceDeriv φ t x|), sq_abs (u t x),
        sq_abs (spaceDeriv φ t x)]
    linarith [half_coeff_sq_le_div_mul_half_rho_sq hb.rhoMin_pos (hb.le_rho ht.le x)
      (c := M + ν) (a := u t x)]
  rw [← integral_neg, ← integral_const_mul, ← integral_add (f := fun x ↦ ((M + ν) ^ 2 / ρMin) *
      ((1 / 2 : ℝ) * ρ t x * u t x ^ 2)) (g := fun x ↦ (1 / 2 : ℝ) * spaceDeriv φ t x ^ 2)
      (integrable_circle (by fun_prop)) (integrable_circle (by fun_prop))]
  exact integral_mono (integrable_circle (by fun_prop)) (integrable_circle (by fun_prop)) hpt

private lemma integral_sq_spaceDeriv_timeDeriv_phi_le {ν : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) {t : ℝ} (ht : 0 < t) :
    ∫ x : UnitAddCircle, spaceDeriv (timeDeriv φ) t x ^ 2 ≤
      ∫ x : UnitAddCircle, (ρ t x * u t x) ^ 2 := by
  have hcd_φt : ContDiff ℝ 1 (circleLift (timeDeriv φ t)) :=
    (h.contDiff_timeDeriv_phi ht).of_le (by norm_num)
  have hcd_φtx := contDiff_spaceDeriv_timeDeriv_phi h ht
  obtain ⟨hρ_c, hu_c, hφ_c, _⟩ := continuous_freeEnergy_parts h ht.le
  have hφt_c := VerticalOscillation.continuous_of_continuous_lift hcd_φt.continuous
  have hφtx_c := VerticalOscillation.continuous_of_continuous_lift hcd_φtx.continuous
  have hφtxx_c : Continuous (spaceDeriv (spaceDeriv (timeDeriv φ)) t) := by
    rw [UnitAddCircle.spaceDeriv_def]
    exact VerticalOscillation.continuous_circleDeriv hcd_φtx
  have h_ibp_lhs : ∫ x : UnitAddCircle, -(spaceDeriv (spaceDeriv (timeDeriv φ)) t x) *
      timeDeriv φ t x = ∫ x : UnitAddCircle, spaceDeriv (timeDeriv φ) t x ^ 2 := by
    rw [show (fun x : UnitAddCircle ↦ -(spaceDeriv (spaceDeriv (timeDeriv φ)) t x) *
          timeDeriv φ t x) = fun x ↦ -(timeDeriv φ t x *
          VerticalOscillation.circleDeriv 1 (spaceDeriv (timeDeriv φ) t) x) from
        funext fun _ ↦ by rw [← UnitAddCircle.spaceDeriv_apply]; ring,
      integral_neg, UnitAddCircle.integral_mul_circleDeriv hcd_φt hcd_φtx, neg_neg]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [← UnitAddCircle.spaceDeriv_apply (timeDeriv φ) t _]; ring)
  have h_pde_int : ∫ x : UnitAddCircle, (-(spaceDeriv (spaceDeriv (timeDeriv φ)) t x) +
        Real.exp (φ t x) * timeDeriv φ t x) * timeDeriv φ t x =
      ∫ x : UnitAddCircle, timeDeriv φ t x * timeDeriv ρ t x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [h.timeDeriv_poisson ht x, mul_comm])
  rw [show (fun x : UnitAddCircle ↦ (-(spaceDeriv (spaceDeriv (timeDeriv φ)) t x) +
          Real.exp (φ t x) * timeDeriv φ t x) * timeDeriv φ t x) =
      fun x ↦ -(spaceDeriv (spaceDeriv (timeDeriv φ)) t x) * timeDeriv φ t x +
        Real.exp (φ t x) * timeDeriv φ t x * timeDeriv φ t x from funext fun _ ↦ by ring,
    integral_add (f := fun x ↦ -(spaceDeriv (spaceDeriv (timeDeriv φ)) t x) * timeDeriv φ t x)
      (g := fun x ↦ Real.exp (φ t x) * timeDeriv φ t x * timeDeriv φ t x)
      (integrable_circle (by fun_prop)) (integrable_circle (by fun_prop)),
    h_ibp_lhs, integral_mul_timeDeriv_rho h ht hcd_φt,
    show (fun x : UnitAddCircle ↦ ρ t x * u t x * VerticalOscillation.circleDeriv 1
        (timeDeriv φ t) x) = fun x ↦ (ρ t x * u t x) * spaceDeriv (timeDeriv φ) t x from
      funext fun _ ↦ by rw [← UnitAddCircle.spaceDeriv_apply]] at h_pde_int
  have h_exp_nonneg : 0 ≤ ∫ x : UnitAddCircle,
      Real.exp (φ t x) * timeDeriv φ t x * timeDeriv φ t x := integral_nonneg fun _ ↦ by
    rw [mul_assoc, ← sq]; exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  linarith [integral_mul_le_half_sq_add_half_sq
    (show Continuous fun x ↦ ρ t x * u t x from by fun_prop) hφtx_c]

private lemma coldIonCross_term_III_le {ν ρMin ρMax M : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) {t : ℝ} (ht : 0 < t) :
    ∫ x : UnitAddCircle, u t x * spaceDeriv (timeDeriv φ) t x ≤
      (1 / ρMin + ρMax) * ∫ x : UnitAddCircle, (1 / 2 : ℝ) * ρ t x * u t x ^ 2 := by
  obtain ⟨hρ_c, hu_c, _, _⟩ := continuous_freeEnergy_parts h ht.le
  have hφtx_c :=
    VerticalOscillation.continuous_of_continuous_lift
      (contDiff_spaceDeriv_timeDeriv_phi h ht).continuous
  have h_step2 : (1 / 2 : ℝ) * (∫ x : UnitAddCircle, u t x ^ 2) +
      (1 / 2 : ℝ) * ∫ x : UnitAddCircle, (ρ t x * u t x) ^ 2 ≤
      (1 / ρMin + ρMax) * ∫ x : UnitAddCircle, (1 / 2 : ℝ) * ρ t x * u t x ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (f := fun x ↦ (1 / 2 : ℝ) * u t x ^ 2)
        (g := fun x ↦ (1 / 2 : ℝ) * (ρ t x * u t x) ^ 2)
        (integrable_circle (by fun_prop)) (integrable_circle (by fun_prop)), ← integral_const_mul]
    refine integral_mono (integrable_circle (by fun_prop)) (integrable_circle (by fun_prop))
      fun x ↦ ?_
    have h_u_bd := half_coeff_sq_le_div_mul_half_rho_sq hb.rhoMin_pos (hb.le_rho ht.le x)
      (c := 1) (a := u t x)
    have h_ru_bd : (1 / 2 : ℝ) * (ρ t x * u t x) ^ 2 ≤ ρMax * ((1 / 2 : ℝ) * ρ t x * u t x ^ 2) :=
      by nlinarith [mul_le_mul_of_nonneg_right (hb.rho_le ht.le x) (mul_nonneg (mul_nonneg
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (hb.rho_pos ht.le x).le) (sq_nonneg (u t x)))]
    linarith
  linarith [integral_mul_le_half_sq_add_half_sq hu_c hφtx_c,
    integral_sq_spaceDeriv_timeDeriv_phi_le h ht]

/-- Closed hypocoercive differential inequality for `L(t) = ℰ(t) + λ 𝒞(t)` at `t > 0`:
`L'(t) ≤ -coldIonEnergyRate ν ρMin ρMax M (coldIonFreeEnergy ρ u φ 0) * L(t)`. -/
theorem hasDerivAt_coldIonLyapunov_le {ν ρMin ρMax M : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) {t : ℝ} (ht : 0 < t) :
    ∃ L' : ℝ,
      HasDerivAt (fun τ : ℝ ↦
        coldIonFreeEnergy ρ u φ τ + coldIonLambda ν ρMin ρMax M * coldIonCross u φ τ) L' t ∧
      L' ≤ -coldIonEnergyRate ν ρMin ρMax M (coldIonFreeEnergy ρ u φ 0) *
        (coldIonFreeEnergy ρ u φ t + coldIonLambda ν ρMin ρMax M * coldIonCross u φ t) := by
  let lam := coldIonLambda ν ρMin ρMax M; let CapLambda := (M + ν) ^ 2 / ρMin + (1 / ρMin + ρMax)
  let A := coldIonAmp ρ u φ; let E0 := coldIonFreeEnergy ρ u φ 0
  let kap := coldIonKappa ν ρMin ρMax M E0
  let L' := -ν * (∫ x : UnitAddCircle, ρ t x * u t x ^ 2) + lam * (-(∫ x : UnitAddCircle,
      (u t x * spaceDeriv u t x + ν * u t x) * spaceDeriv φ t x) -
    (∫ x : UnitAddCircle, spaceDeriv φ t x ^ 2) +
    ∫ x : UnitAddCircle, u t x * spaceDeriv (timeDeriv φ) t x)
  refine ⟨L',
    (hasDerivAt_coldIonFreeEnergy h ht).add ((hasDerivAt_coldIonCross h ht).const_mul lam), ?_⟩
  have hν := h.isClassicalEulerPoisson.nu_pos; have hρMin_pos := hb.rhoMin_pos
  have hlam_pos : 0 < lam := coldIonLambda_pos hν hρMin_pos hb.rhoMax_pos
  have hCap_pos : 0 < CapLambda := add_pos_of_nonneg_of_pos
    (div_nonneg (sq_nonneg _) hρMin_pos.le) (add_pos (one_div_pos.2 hρMin_pos) hb.rhoMax_pos)
  have hlam_mul : CapLambda * lam ≤ ν := (mul_le_mul_of_nonneg_left (min_le_left _ _)
    hCap_pos.le).trans (mul_div_cancel₀ ν hCap_pos.ne').le
  have hkap_bounds := coldIonKappa_le_min_coeffs (M := M) (E₀ := E0) hν hρMin_pos
    (h.rhoMin_le_one hb) (h.one_le_rhoMax hb)
  have hc1 : kap ≤ 2 * ν - CapLambda * lam := by linarith [hkap_bounds.trans (min_le_left _ _)]
  have hc2 : kap ≤ lam / 2 := hkap_bounds.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc3 : kap ≤ lam * Real.exp (-3 * A) :=
    hkap_bounds.trans ((min_le_right _ _).trans (min_le_right _ _))
  let K_int := ∫ x : UnitAddCircle, (1 / 2 : ℝ) * ρ t x * u t x ^ 2
  let E_int := ∫ x : UnitAddCircle, (1 / 2 : ℝ) * spaceDeriv φ t x ^ 2
  let U_int := ∫ x : UnitAddCircle, TauCeti.PDE.maxwellBoltzmannU (φ t x)
  have h_kin_eq : -ν * (∫ x : UnitAddCircle, ρ t x * u t x ^ 2) = -(2 * ν) * K_int := by
    dsimp only [K_int]; rw [show (fun x : UnitAddCircle ↦ (1 / 2 : ℝ) * ρ t x * u t x ^ 2) =
      fun x ↦ (1 / 2 : ℝ) * (ρ t x * u t x ^ 2) from funext fun _ ↦ by ring,
      integral_const_mul]; ring
  have h_II : ∫ x : UnitAddCircle, spaceDeriv φ t x ^ 2 = 2 * E_int := by
    dsimp only [E_int]; rw [integral_const_mul]; ring
  have h_cross_le : lam * (-(∫ x : UnitAddCircle, (u t x * spaceDeriv u t x + ν * u t x) *
        spaceDeriv φ t x) - (∫ x : UnitAddCircle, spaceDeriv φ t x ^ 2) +
        ∫ x : UnitAddCircle, u t x * spaceDeriv (timeDeriv φ) t x) ≤
      lam * (CapLambda * K_int - E_int) := mul_le_mul_of_nonneg_left (by
    dsimp only [CapLambda, K_int, E_int] at *
    linarith [coldIonCross_term_I_le h hb ht, coldIonCross_term_III_le h hb ht]) hlam_pos.le
  have h_U_bd : lam * Real.exp (-3 * A) * U_int ≤ (lam / 2) * E_int := by
    have hmul := mul_le_mul_of_nonneg_left (integral_maxwellBoltzmannU_phi_le h hb ht.le)
      (mul_nonneg hlam_pos.le (Real.exp_pos (-3 * A)).le)
    have h_exp : Real.exp (-3 * A) * Real.exp (3 * A) = 1 := by
      rw [← Real.exp_add, show -3 * A + 3 * A = 0 by ring, Real.exp_zero]
    have h_E : (1 / 2 : ℝ) * ∫ x : UnitAddCircle, spaceDeriv φ t x ^ 2 = E_int := by
      dsimp only [E_int]; rw [integral_const_mul]
    calc lam * Real.exp (-3 * A) * U_int ≤ lam * Real.exp (-3 * A) *
          ((Real.exp (3 * A) / 4) * ∫ x : UnitAddCircle, spaceDeriv φ t x ^ 2) := hmul
      _ = (lam / 2) * E_int := by
          rw [← h_E]
          linear_combination (lam / 4 * ∫ x : UnitAddCircle, spaceDeriv φ t x ^ 2) * h_exp
  have hL'_le_kap : L' ≤ -kap * coldIonFreeEnergy ρ u φ t := by
    have hK_nonneg : 0 ≤ K_int := integral_nonneg fun x ↦
      mul_nonneg (mul_nonneg (by norm_num) (hb.rho_pos ht.le x).le) (sq_nonneg _)
    have hE_nonneg : 0 ≤ E_int := integral_nonneg fun _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)
    have hU_nonneg : 0 ≤ U_int :=
      integral_nonneg fun x ↦ TauCeti.PDE.maxwellBoltzmannU_nonneg (φ t x)
    dsimp only [L', K_int, E_int, U_int] at *
    rw [coldIonFreeEnergy_eq_sum_integrals h ht.le, h_kin_eq]
    linarith [mul_le_mul_of_nonneg_right hc1 hK_nonneg, mul_le_mul_of_nonneg_right hc2 hE_nonneg,
      mul_le_mul_of_nonneg_right hc3 hU_nonneg]
  change L' ≤ -((2 / 3 : ℝ) * kap) * _
  nlinarith [(coldIon_lyapunov_equiv h hb ht.le).2,
    (coldIonKappa_pos (M := M) (E₀ := E0) hν hρMin_pos hb.rhoMax_pos).le]

/-- Explicit global exponential decay of the cold-ion free energy:
`ℰ(t) ≤ 3 ℰ(0) exp (-coldIonEnergyRate ν ρMin ρMax M (ℰ(0)) * t)` for all `t ≥ 0`. -/
theorem coldIon_energy_exponential_decay_explicit
    {ν ρMin ρMax M : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) {t : ℝ} (ht : 0 ≤ t) :
    coldIonFreeEnergy ρ u φ t ≤ 3 * coldIonFreeEnergy ρ u φ 0 *
      Real.exp (-coldIonEnergyRate ν ρMin ρMax M (coldIonFreeEnergy ρ u φ 0) * t) := by
  classical
  let lam := coldIonLambda ν ρMin ρMax M
  let r := coldIonEnergyRate ν ρMin ρMax M (coldIonFreeEnergy ρ u φ 0)
  let L : ℝ → ℝ := fun τ ↦ coldIonFreeEnergy ρ u φ τ + lam * coldIonCross u φ τ
  have hL_cont : ContinuousOn L (Ici 0) := (continuousOn_coldIonFreeEnergy h).add
    (continuousOn_const.mul (continuousOn_coldIonCross h.isClassicalEulerPoisson.continuousOn_u
      h.isClassicalEulerPoisson.continuousOn_spaceDeriv_phi))
  have h_ex : ∀ τ : ℝ, ∃ L' : ℝ, 0 < τ → HasDerivAt L L' τ ∧ L' ≤ -r * L τ := fun τ ↦ by
    by_cases hτ : 0 < τ
    · obtain ⟨v, hv1, hv2⟩ := hasDerivAt_coldIonLyapunov_le h hb hτ; exact ⟨v, fun _ ↦ ⟨hv1, hv2⟩⟩
    · exact ⟨0, fun hbad ↦ absurd hbad hτ⟩
  choose L' hL_spec using h_ex
  have h_decay := antitone_decay_of_hasDerivAt_le hL_cont (fun τ hτ ↦ (hL_spec τ hτ).1)
    (fun τ hτ ↦ (hL_spec τ hτ).2) ht
  have h_le : L 0 * Real.exp (-r * t) ≤
      (3 / 2 : ℝ) * coldIonFreeEnergy ρ u φ 0 * Real.exp (-r * t) :=
    mul_le_mul_of_nonneg_right (coldIon_lyapunov_equiv h hb le_rfl).2 (Real.exp_pos _).le
  dsimp only [L] at h_decay h_le; linarith [(coldIon_lyapunov_equiv h hb ht).1]

/-- Global exponential decay of the cold-ion free energy (Proposition `\label{prop:1}`):
for fixed `ν > 0` and `0 < ρMin ≤ ρMax` (and any velocity-gradient bound `M` and initial free
energy `E₀`), there exists `r > 0` depending only on `ν`, `ρMin`, `ρMax`, `M`, and `E₀` such
that every classical cold-ion Euler–Poisson solution satisfying
`HasDensityVelBounds ρ u ρMin ρMax M` and `coldIonFreeEnergy ρ u φ 0 = E₀` satisfies
`coldIonFreeEnergy ρ u φ t ≤ 3 E₀ exp (-r t)` for all `t ≥ 0`. -/
theorem coldIon_energy_exponential_decay
    (ν ρMin ρMax M E₀ : ℝ) (hν : 0 < ν) (hρMin : 0 < ρMin) (hρMax : ρMin ≤ ρMax) :
    ∃ r > 0, ∀ ρ u φ, IsClassicalColdIonEulerPoisson ν ρ u φ →
      HasDensityVelBounds ρ u ρMin ρMax M → coldIonFreeEnergy ρ u φ 0 = E₀ →
      ∀ t ≥ 0, coldIonFreeEnergy ρ u φ t ≤ 3 * E₀ * Real.exp (-r * t) :=
  ⟨coldIonEnergyRate ν ρMin ρMax M E₀, coldIonEnergyRate_pos hν hρMin (lt_of_lt_of_le hρMin hρMax),
    fun _ _ _ h hb hE₀ _ ht ↦ by simpa only [hE₀] using
      coldIon_energy_exponential_decay_explicit h hb ht⟩

end Hypocoercivity

/-! ### Active non-vacuity witness -/

section Witness

/-- Free energy of the spatially homogeneous damped profile `(ρ = 1, u = exp (-t), φ = 0)` equals
`(1 / 2) * exp (-2 * t)`. -/
theorem coldIonFreeEnergy_dampedConst_eq (t : ℝ) :
    coldIonFreeEnergy (fun _ _ ↦ 1) (fun τ _ ↦ Real.exp (-τ)) (fun _ _ ↦ 0) t =
      (1 / 2 : ℝ) * Real.exp (-2 * t) := by
  rw [coldIonFreeEnergy_def, show (fun x : UnitAddCircle ↦ (1 / 2 : ℝ) * (1 : ℝ) * Real.exp (-t) ^ 2
      + (1 / 2 : ℝ) * spaceDeriv (fun _ _ ↦ (0 : ℝ)) t x ^ 2 + TauCeti.PDE.maxwellBoltzmannU 0) =
      fun _ ↦ (1 / 2 : ℝ) * Real.exp (-2 * t) from funext fun _ ↦ by
    rw [UnitAddCircle.spaceDeriv_apply, circleDeriv_const, TauCeti.PDE.maxwellBoltzmannU_zero,
      show Real.exp (-t) ^ 2 = Real.exp (-2 * t) by rw [← Real.exp_nat_mul]; ring_nf]; ring,
    integral_const_unitAddCircle]

/-- Initial free energy of the spatially homogeneous damped profile `(ρ = 1, u = exp (-t), φ = 0)`
equals `1 / 2`. -/
theorem coldIonFreeEnergy_dampedConst_zero :
    coldIonFreeEnergy (fun _ _ ↦ 1) (fun τ _ ↦ Real.exp (-τ)) (fun _ _ ↦ 0) 0 = 1 / 2 := by
  rw [coldIonFreeEnergy_dampedConst_eq, mul_zero, Real.exp_zero, mul_one]

/-- Active non-vacuity witness: the damped constant-density cold-ion profile `(1, exp (-t), 0)`
inhabits `IsClassicalColdIonEulerPoisson 1` and `HasDensityVelBounds ... 1 1 1` with strictly
positive initial free energy `1 / 2 > 0` and satisfies the exponential decay conclusion. -/
theorem exists_coldIon_dampedConst_decay_witness :
    ∃ (ν ρMin ρMax M : ℝ) (ρ u φ : ℝ → UnitAddCircle → ℝ),
      0 < ν ∧ 0 < ρMin ∧ ρMin ≤ ρMax ∧ 0 < M ∧
        IsClassicalColdIonEulerPoisson ν ρ u φ ∧ HasDensityVelBounds ρ u ρMin ρMax M ∧
        coldIonFreeEnergy ρ u φ 0 = 1 / 2 ∧ 0 < coldIonFreeEnergy ρ u φ 0 ∧
        ∀ t ≥ 0, coldIonFreeEnergy ρ u φ t ≤ 3 * coldIonFreeEnergy ρ u φ 0 *
          Real.exp (-coldIonEnergyRate ν ρMin ρMax M (coldIonFreeEnergy ρ u φ 0) * t) := by
  have hsol_raw := isClassicalColdIonEulerPoisson_dampedConst (by norm_num : (0 : ℝ) < 1)
  rw [show (fun t (_ : UnitAddCircle) ↦ Real.exp (-1 * t)) =
      fun t (_ : UnitAddCircle) ↦ Real.exp (-t) from funext fun _ ↦ by simp] at hsol_raw
  have hb : HasDensityVelBounds (fun _ _ ↦ (1 : ℝ)) (fun t _ ↦ Real.exp (-t)) 1 1 1 :=
    hasDensityVelBounds_iff.2 ⟨by norm_num, le_rfl, by norm_num, fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩,
      fun _ _ x ↦ by rw [UnitAddCircle.spaceDeriv_apply, circleDeriv_const, abs_zero]; norm_num⟩
  refine ⟨1, 1, 1, 1, fun _ _ ↦ 1, fun t _ ↦ Real.exp (-t), fun _ _ ↦ 0, by norm_num,
    by norm_num, le_rfl, by norm_num, hsol_raw, hb, coldIonFreeEnergy_dampedConst_zero,
    by rw [coldIonFreeEnergy_dampedConst_zero]; norm_num,
    fun t ht ↦ coldIon_energy_exponential_decay_explicit hsol_raw hb ht⟩

end Witness

end Papers.arxiv_2506_07812

end
