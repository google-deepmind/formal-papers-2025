/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaihui Gan, Renjin Jiang, Fanghua Lin,
   "Improved Berezin-Li-Yau inequality and Kröger inequality and consequences", arXiv:2507.20330
   (v2), https://arxiv.org/abs/2507.20330. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Papers.arxiv_2507_20330.Defs
public import TauCeti.Analysis.PDE.Spectrum.Basic

import PaperLib.Analysis.Spectral.DirichletMaxMin.Geometry
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Geometric Bounds, Unitary Fourier Identities, and Faber–Krahn Inequality

Formalization of the geometric moment-of-inertia bounds, unitary Euclidean Fourier transform
identities for `H^1_0(\Omega)` functions and Dirichlet eigenbases, and the Faber–Krahn lower
bound for the first Dirichlet eigenvalue in Zaihui Gan, Renjin Jiang, and Fanghua Lin,
*Improved Berezin-Li-Yau inequality and Kröger inequality and consequences* (`arXiv:2507.20330`).

## Main declarations

* `Papers.«arxiv-2507.20330».momentOfInertia_le_half_diam_sq`: upper bound
  `I(\Omega) \le \frac{1}{2} \mathrm{diam}(\Omega)^2 |\Omega|` via the center of mass.
* `Papers.«arxiv-2507.20330».momentOfInertia_ge_ball`: symmetrization lower bound
  `I(\Omega) \ge \frac{n}{n+2} R_\Omega^2 |\Omega|`.
* `Papers.«arxiv-2507.20330».inertiaRatioJ1_le_ball`: upper bound
  `J_1(\Omega) \le \sqrt{\frac{n+2}{n}} \frac{1}{2 R_\Omega}`.
* `Papers.«arxiv-2507.20330».unitaryFourier_plancherel`: Plancherel identity
  `\int_{\mathbb{R}^n} |\hat{f}(\xi)|^2\,d\xi = \int_{\mathbb{R}^n} |f(x)|^2\,dx`.
* `Papers.«arxiv-2507.20330».integral_norm_sq_mul_norm_unitaryFourier_sq_of_w1p0`: gradient
  Plancherel identity `\int_{\mathbb{R}^n} |\xi|^2 |\hat{u}(\xi)|^2\,d\xi = \int_\Omega
  |\nabla u|^2` for `u \in W^{1,2}_0(\Omega)`.

## Source correspondence

Corresponds to `BLYK_2025_.tex`:
* Eq. (1.12), Eqs. (2.4), (2.8):
  `momentOfInertia_le_half_diam_sq`, `momentOfInertia_ge_ball`, `inertiaRatioJ1_le_ball`,
  `inertiaRatioJ1_ge_inv_sqrt_two_diam`.
* Section 2 Plancherel identities: `unitaryFourier_eq_fourier`, `memLp_unitaryFourier_two`,
  `unitaryFourier_plancherel`, `integrable_norm_sq_mul_norm_unitaryFourier_sq_of_w1p0`,
  `integral_norm_sq_mul_norm_unitaryFourier_sq_of_w1p0`.

See `README.md#formalization-notes` for Eq. (1.12), where
`I(\Omega) \le \frac{1}{4}\mathrm{diam}(\Omega)^2 |\Omega|` is false for `n \ge 2`; this file
establishes the dimension-free center-of-mass bound
`I(\Omega) \le \frac{1}{2}\mathrm{diam}(\Omega)^2 |\Omega|` (`momentOfInertia_le_half_diam_sq`),
and `SpectralPreliminaries.lean` proves the sharp Jung bound `\frac{n}{2(n+1)}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_20330

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal FourierTransform InnerProductSpace Real Topology

/-! ### Section 1: Moment of Inertia and Geometric Ratio Bounds -/

private lemma volume_real_pos_of_isBounded_nonempty {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne

private lemma integrableOn_id_of_isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ x)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
  (continuous_id.continuousOn.integrableOn_compact hΩ_bd.isCompact_closure).mono_set
    subset_closure

private lemma integrableOn_norm_sub_sq_of_isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (a : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - a‖ ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
  (((continuous_id.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
    hΩ_bd.isCompact_closure).mono_set subset_closure

private lemma setIntegral_norm_sub_centerOfMass_sq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    let V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
    let a : EuclideanSpace ℝ (Fin n) :=
      V⁻¹ • ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), x
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2 =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x‖ ^ 2) - V * ‖a‖ ^ 2 := by
  intro V a
  have hV_pos : 0 < V := volume_real_pos_of_isBounded_nonempty hΩ_bd hΩ_ne
  have hint_id := integrableOn_id_of_isBounded hΩ_bd
  have hint_sq : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
    simpa using integrableOn_norm_sub_sq_of_isBounded hΩ_bd 0
  have hint_inn : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ 2 * ⟪x, a⟫_ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
    (hint_id.inner_const a).const_mul 2
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ ‖a‖ ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
    integrableOn_const hΩ_bd.measure_lt_top.ne
  have hsub : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 - 2 * ⟪x, a⟫_ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := hint_sq.sub hint_inn
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - a‖ ^ 2) =
      fun x ↦ (‖x‖ ^ 2 - 2 * ⟪x, a⟫_ℝ) + ‖a‖ ^ 2 := by
    ext x
    exact norm_sub_sq_real x a
  have hswap : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪x, a⟫_ℝ) =
      ⟪a, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), x⟫_ℝ := by
    have hcomm : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, a⟫_ℝ) = fun x ↦ ⟪a, x⟫_ℝ :=
      funext fun x ↦ real_inner_comm a x
    rw [hcomm, integral_inner hint_id a]
  rw [hfun,
    integral_add (f := fun x ↦ ‖x‖ ^ 2 - 2 * ⟪x, a⟫_ℝ) (g := fun _ ↦ ‖a‖ ^ 2) hsub hint_const,
    integral_sub (f := fun x ↦ ‖x‖ ^ 2) (g := fun x ↦ 2 * ⟪x, a⟫_ℝ) hint_sq hint_inn,
    integral_const_mul, hswap, setIntegral_const, smul_eq_mul]
  have hVa : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), x = V • a := by
    dsimp only [a]
    rw [smul_smul, mul_inv_cancel₀ hV_pos.ne', one_smul]
  rw [hVa, real_inner_smul_right, real_inner_self_eq_norm_sq]
  change (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x‖ ^ 2) - 2 * (V * ‖a‖ ^ 2) +
      V * ‖a‖ ^ 2 =
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x‖ ^ 2) - V * ‖a‖ ^ 2
  ring

/-- Upper bound `I(\Omega) \le \frac{1}{2} \mathrm{diam}(\Omega)^2 |\Omega|` on the moment of
inertia of a bounded nonempty open domain `\Omega \subseteq \mathbb{R}^n` via its center of mass.
-/
theorem momentOfInertia_le_half_diam_sq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    momentOfInertia Ω ≤
      (1 / 2 : ℝ) * Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let V : ℝ := volume.real S
  let a : EuclideanSpace ℝ (Fin n) := V⁻¹ • ∫ x in S, x
  have hV_pos : 0 < V := volume_real_pos_of_isBounded_nonempty hΩ_bd hΩ_ne
  have hint_id := integrableOn_id_of_isBounded hΩ_bd
  have hint_sq : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) S volume := by
    simpa using integrableOn_norm_sub_sq_of_isBounded hΩ_bd 0
  have hint_prod : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖p.1 - p.2‖ ^ 2)
      (S ×ˢ S) (volume.prod volume) := by
    have hcomp : IsCompact (closure S ×ˢ closure S) :=
      hΩ_bd.isCompact_closure.prod hΩ_bd.isCompact_closure
    exact (((continuous_fst.sub continuous_snd).norm.pow 2).continuousOn.integrableOn_compact
      hcomp).mono_set (Set.prod_mono subset_closure subset_closure)
  have hprod_eval :
      ∫ p in S ×ˢ S, ‖p.1 - p.2‖ ^ 2 ∂(volume.prod volume) =
        2 * V * ∫ x in S, ‖x - a‖ ^ 2 := by
    rw [setIntegral_prod _ hint_prod]
    have hinner_x (x : EuclideanSpace ℝ (Fin n)) :
        ∫ y in S, ‖x - y‖ ^ 2 =
          (V * ‖x‖ ^ 2 - 2 * ⟪x, ∫ y in S, y⟫_ℝ) + ∫ y in S, ‖y‖ ^ 2 := by
      have h1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) S volume :=
        integrableOn_const hΩ_bd.measure_lt_top.ne
      have h2 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 * ⟪x, y⟫_ℝ) S volume :=
        (hint_id.const_inner x).const_mul 2
      have hsub : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ)
          S volume := h1.sub h2
      have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ 2) =
          fun y ↦ (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ) + ‖y‖ ^ 2 := by
        ext y; exact norm_sub_sq_real x y
      rw [hfun,
        integral_add (f := fun y ↦ ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ) (g := fun y ↦ ‖y‖ ^ 2)
          hsub hint_sq,
        integral_sub (f := fun _ ↦ ‖x‖ ^ 2) (g := fun y ↦ 2 * ⟪x, y⟫_ℝ) h1 h2,
        setIntegral_const, smul_eq_mul, integral_const_mul, integral_inner hint_id x]
    simp_rw [hinner_x]
    have h1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ V * ‖x‖ ^ 2) S volume :=
      hint_sq.const_mul V
    have h2 : IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin n) ↦ 2 * ⟪x, ∫ y in S, y⟫_ℝ) S volume :=
      (hint_id.inner_const _).const_mul 2
    have hsub : IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin n) ↦ V * ‖x‖ ^ 2 - 2 * ⟪x, ∫ y in S, y⟫_ℝ) S volume :=
      h1.sub h2
    have h3 : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin n) ↦ ∫ y in S, ‖y‖ ^ 2) S volume :=
      integrableOn_const hΩ_bd.measure_lt_top.ne
    have hswap2 : (∫ x in S, ⟪x, ∫ y in S, y⟫_ℝ) = ⟪∫ y in S, y, ∫ x in S, x⟫_ℝ := by
      have hcomm : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, ∫ y in S, y⟫_ℝ) =
          fun x ↦ ⟪∫ y in S, y, x⟫_ℝ := funext fun x ↦ real_inner_comm _ x
      rw [hcomm, integral_inner hint_id _]
    rw [integral_add (f := fun x ↦ V * ‖x‖ ^ 2 - 2 * ⟪x, ∫ y in S, y⟫_ℝ)
        (g := fun _ ↦ ∫ y in S, ‖y‖ ^ 2) hsub h3,
      integral_sub (f := fun x ↦ V * ‖x‖ ^ 2)
        (g := fun x ↦ 2 * ⟪x, ∫ y in S, y⟫_ℝ) h1 h2,
      integral_const_mul, integral_const_mul,
      hswap2, setIntegral_const, smul_eq_mul]
    have hVa : ∫ x in S, x = V • a := by
      dsimp only [a]; rw [smul_smul, mul_inv_cancel₀ hV_pos.ne', one_smul]
    rw [hVa, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      setIntegral_norm_sub_centerOfMass_sq hΩ_bd hΩ_ne]
    dsimp only [V, S]
    ring
  have hprod_le :
      ∫ p in S ×ˢ S, ‖p.1 - p.2‖ ^ 2 ∂(volume.prod volume) ≤
        Metric.diam S ^ 2 * (V * V) := by
    have hfin_prod : (volume.prod volume) (S ×ˢ S) ≠ ∞ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top hΩ_bd.measure_lt_top.ne hΩ_bd.measure_lt_top.ne
    have hconst : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ Metric.diam S ^ 2)
        (S ×ˢ S) (volume.prod volume) :=
      integrableOn_const hfin_prod
    refine (setIntegral_mono_on hint_prod hconst
      (Ω.isOpen.measurableSet.prod Ω.isOpen.measurableSet) fun p hp ↦ ?_).trans ?_
    · rw [← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg (Metric.dist_le_diam_of_mem hΩ_bd hp.1 hp.2) 2
    · rw [setIntegral_const, smul_eq_mul, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
      dsimp only [V]
      rw [Measure.real_def]
      ring_nf; exact le_rfl
  refine (momentOfInertia_le_setIntegral Ω a).trans ?_
  have h2V : 0 < 2 * V := by positivity
  rw [← mul_le_mul_iff_right₀ h2V]
  linarith [hprod_eval, hprod_le]

/-- Exact radial moment of inertia of the Euclidean ball `B(0, R) \subseteq \mathbb{R}^n`
(`n \ge 1`, `R \ge 0`): `\int_{B(0, R)} \|x\|^2\,dx = \frac{n}{n+2} R^2 |B(0, R)|`. -/
theorem setIntegral_ball_norm_sq {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖x‖ ^ 2 =
      ((n : ℝ) / ((n : ℝ) + 2)) * R ^ 2 *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp
  · have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    have hint_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
        (Metric.ball 0 R) volume :=
      ((continuous_id.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball, hfin]
    have hsphere (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) R) :
        s ^ (n - 1) • ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂volume.toSphere =
          (volume.toSphere.real (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))) *
            s ^ (n + 1) := by
      have hcongr : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ ^ 2) = fun _ ↦ s ^ 2 := by
        ext θ
        rw [norm_smul, Real.norm_of_nonneg hs.1.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
      rw [hcongr, integral_const, smul_eq_mul, smul_eq_mul]
      have hpow : s ^ (n - 1) * s ^ 2 = s ^ (n + 1) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        s ^ (n - 1) * (volume.toSphere.real univ * s ^ 2)
            = volume.toSphere.real univ * (s ^ (n - 1) * s ^ 2) := by ring
        _ = volume.toSphere.real univ * s ^ (n + 1) := by rw [hpow]
    rw [setIntegral_congr_fun measurableSet_Ioo hsphere, integral_const_mul]
    have hint_pow (m : ℕ) :
        ∫ s in Ioo (0 : ℝ) R, s ^ m = R ^ (m + 1) / ((m : ℝ) + 1) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hRpos.le,
        integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
    have hvol := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (R := R)
    rw [hfin, hint_pow (n - 1)] at hvol
    have hsub1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : n - 1 + 1 = n := Nat.sub_add_cancel hn
      exact_mod_cast this
    have hsub1_nat : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [hsub1_nat, hsub1] at hvol
    rw [hint_pow (n + 1)]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hadd2 : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [hadd2, ← hvol]
    have hpow2 : R ^ (n + 2) = R ^ 2 * R ^ n := by rw [← pow_add]; congr 1; omega
    rw [hpow2]
    field_simp

/-- Symmetrization lower bound `I(\Omega) \ge \frac{n}{n+2} R_\Omega^2 |\Omega|` on the moment of
inertia (`BLYK_2025_.tex` lines 283 & 448–450, Eq. (2.4)). -/
theorem momentOfInertia_ge_ball {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ((n : ℝ) / ((n : ℝ) + 2)) *
      (TauCeti.symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ 2 *
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) ≤ momentOfInertia Ω := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let R : ℝ := TauCeti.symmetrizedRadius volume S
  by_cases hn0 : n = 0
  · subst hn0; simp [momentOfInertia_nonneg]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_cases hvol0 : volume S = 0
  · have hVr : volume.real S = 0 := by simp [Measure.real_def, hvol0]
    simp [S, hVr, momentOfInertia_nonneg]
  have hRpos : 0 < R :=
    TauCeti.symmetrizedRadius_pos volume (pos_iff_ne_zero.mpr hvol0) hΩ_bd.measure_lt_top.ne
  refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨a, rfl⟩
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball a R
  have hvolB : volume B = volume S := by
    dsimp only [B, R]
    rw [Measure.addHaar_ball_center,
      TauCeti.addHaar_ball_symmetrizedRadius volume hΩ_bd.measure_lt_top.ne]
  have hBfin : volume B ≠ ∞ := hvolB ▸ hΩ_bd.measure_lt_top.ne
  have hS_meas : MeasurableSet S := Ω.isOpen.measurableSet
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hdiff_vol : volume (S \ B) = volume (B \ S) := by
    have h1 : volume (S \ B) + volume (S ∩ B) = volume S :=
      measure_sdiff_add_inter S hB_meas
    have h2 : volume (B \ S) + volume (B ∩ S) = volume B :=
      measure_sdiff_add_inter B hS_meas
    rw [Set.inter_comm B S, hvolB] at h2
    exact (ENNReal.add_left_inj
      ((measure_mono Set.inter_subset_left).trans_lt hΩ_bd.measure_lt_top).ne).mp
      (h1.trans h2.symm)
  have hdiff_real : volume.real (S \ B) = volume.real (B \ S) := by
    simp only [Measure.real_def, hdiff_vol]
  have hint_SB : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - a‖ ^ 2) S volume :=
    integrableOn_norm_sub_sq_of_isBounded hΩ_bd a
  have hint_B : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - a‖ ^ 2) B volume :=
    (((continuous_id.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall a R)).mono_set Metric.ball_subset_closedBall
  have h_out : R ^ 2 * volume.real (S \ B) ≤ ∫ x in S \ B, ‖x - a‖ ^ 2 := by
    have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ R ^ 2) (S \ B) volume :=
      integrableOn_const ((measure_mono Set.sdiff_subset).trans_lt hΩ_bd.measure_lt_top).ne
    have h_eq : R ^ 2 * volume.real (S \ B) = ∫ _ in S \ B, R ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [h_eq]
    refine setIntegral_mono_on hconst (hint_SB.mono_set Set.sdiff_subset) (hS_meas.diff hB_meas)
      fun x hx ↦ ?_
    have hge : R ≤ ‖x - a‖ := by
      rw [← dist_eq_norm]
      exact not_lt.mp (by simpa [B, Metric.mem_ball] using hx.2)
    exact pow_le_pow_left₀ hRpos.le hge 2
  have h_in : ∫ x in B \ S, ‖x - a‖ ^ 2 ≤ R ^ 2 * volume.real (B \ S) := by
    have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ R ^ 2) (B \ S) volume :=
      integrableOn_const ((measure_mono Set.sdiff_subset).trans_lt hBfin.lt_top).ne
    refine (setIntegral_mono_on (hint_B.mono_set Set.sdiff_subset) hconst (hB_meas.diff hS_meas)
      fun x hx ↦ ?_).trans (by rw [setIntegral_const, smul_eq_mul, mul_comm])
    have hle : ‖x - a‖ ≤ R := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hx.1).le
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hsplitS : ∫ x in S, ‖x - a‖ ^ 2 =
      (∫ x in S ∩ B, ‖x - a‖ ^ 2) + ∫ x in S \ B, ‖x - a‖ ^ 2 := by
    rw [← setIntegral_union disjoint_inf_sdiff (hS_meas.diff hB_meas)
      (hint_SB.mono_set Set.inter_subset_left) (hint_SB.mono_set Set.sdiff_subset),
      Set.inter_union_sdiff]
  have hsplitB : ∫ x in B, ‖x - a‖ ^ 2 =
      (∫ x in B ∩ S, ‖x - a‖ ^ 2) + ∫ x in B \ S, ‖x - a‖ ^ 2 := by
    rw [← setIntegral_union disjoint_inf_sdiff (hB_meas.diff hS_meas)
      (hint_B.mono_set Set.inter_subset_left) (hint_B.mono_set Set.sdiff_subset),
      Set.inter_union_sdiff]
  have hB_eq_B0 : ∫ x in B, ‖x - a‖ ^ 2 =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖x‖ ^ 2 := by
    have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) a
    have hemb := (MeasurableEquiv.addRight a).measurableEmbedding
    have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦ x + a) ⁻¹' B = Metric.ball 0 R := by
      ext x
      simp [B, Metric.mem_ball, dist_eq_norm]
    have h := hmp.setIntegral_preimage_emb hemb (fun x ↦ ‖x - a‖ ^ 2) B
    change (∫ x in (fun x : EuclideanSpace ℝ (Fin n) ↦ x + a) ⁻¹' B, ‖x + a - a‖ ^ 2) =
      ∫ y in B, ‖y - a‖ ^ 2 at h
    rw [hpre] at h
    simpa [add_sub_cancel_right] using h.symm
  rw [Set.inter_comm B S] at hsplitB
  rw [hdiff_real] at h_out
  have hB_le_S : ∫ x in B, ‖x - a‖ ^ 2 ≤ ∫ x in S, ‖x - a‖ ^ 2 := by
    rw [hsplitB, hsplitS]
    linarith [h_in, h_out]
  rw [hB_eq_B0, setIntegral_ball_norm_sq hn hRpos.le] at hB_le_S
  have hvolB0 : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) = volume.real S := by
    have h0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) = volume S := by
      rw [← Measure.addHaar_ball_center volume a R]; exact hvolB
    simp only [Measure.real_def, h0]
  rwa [hvolB0] at hB_le_S

/-- Strict positivity `0 < I(\Omega)` of the moment of inertia on any bounded nonempty open domain
`\Omega \subseteq \mathbb{R}^n` (`n \ge 1`). -/
theorem momentOfInertia_pos {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    0 < momentOfInertia Ω := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hV_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    volume_real_pos_of_isBounded_nonempty hΩ_bd hΩ_ne
  have hR_pos : 0 < TauCeti.symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    TauCeti.symmetrizedRadius_pos volume (Ω.isOpen.measure_pos volume hΩ_ne)
      hΩ_bd.measure_lt_top.ne
  have hlow := momentOfInertia_ge_ball hΩ_bd
  have hpos : 0 < ((n : ℝ) / ((n : ℝ) + 2)) *
      (TauCeti.symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ 2 *
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by positivity
  linarith

/-- Upper bound `J_1(\Omega) \le \sqrt{\frac{n+2}{n}} \frac{1}{2 R_\Omega}` on the geometric
ratio (`BLYK_2025_.tex` Eq. (1.12)). -/
theorem inertiaRatioJ1_le_ball {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    inertiaRatioJ1 Ω ≤
      Real.sqrt (((n : ℝ) + 2) / (n : ℝ)) /
        (2 * TauCeti.symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  set R : ℝ := TauCeti.symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hV_pos : 0 < V := volume_real_pos_of_isBounded_nonempty hΩ_bd hΩ_ne
  have hR_pos : 0 < R :=
    TauCeti.symmetrizedRadius_pos volume (Ω.isOpen.measure_pos volume hΩ_ne)
      hΩ_bd.measure_lt_top.ne
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hI_ge := momentOfInertia_ge_ball hΩ_bd
  have hsqrt_ge : Real.sqrt (((n : ℝ) / ((n : ℝ) + 2)) * R ^ 2 * V) ≤
      Real.sqrt (momentOfInertia Ω) := Real.sqrt_le_sqrt hI_ge
  have hsqrt_eq : Real.sqrt (((n : ℝ) / ((n : ℝ) + 2)) * R ^ 2 * V) =
      Real.sqrt ((n : ℝ) / ((n : ℝ) + 2)) * R * Real.sqrt V := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hR_pos.le]
  rw [hsqrt_eq] at hsqrt_ge
  rw [inertiaRatioJ1_def]
  have hden_pos : 0 < 2 * (Real.sqrt ((n : ℝ) / ((n : ℝ) + 2)) * R * Real.sqrt V) := by
    positivity
  refine (div_le_div_of_nonneg_left (Real.sqrt_nonneg V) hden_pos
    (mul_le_mul_of_nonneg_left hsqrt_ge (by norm_num))).trans_eq ?_
  have hsqrtV_ne : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
  have hinv : (Real.sqrt ((n : ℝ) / ((n : ℝ) + 2)))⁻¹ =
      Real.sqrt (((n : ℝ) + 2) / (n : ℝ)) := by
    rw [← Real.sqrt_inv, inv_div]
  calc
    Real.sqrt V / (2 * (Real.sqrt ((n : ℝ) / ((n : ℝ) + 2)) * R * Real.sqrt V))
        = (Real.sqrt ((n : ℝ) / ((n : ℝ) + 2)))⁻¹ / (2 * R) := by
          field_simp
    _ = Real.sqrt (((n : ℝ) + 2) / (n : ℝ)) / (2 * R) := by rw [hinv]

/-- Diameter lower bound `J_1(\Omega) \ge \frac{1}{\sqrt{2}\,\mathrm{diam}(\Omega)}`
(`BLYK_2025_.tex` Eq. (1.12)). -/
theorem inertiaRatioJ1_ge_inv_sqrt_two_diam {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    1 / (Real.sqrt 2 * Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤
      inertiaRatioJ1 Ω := by
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  set D : ℝ := Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hV_pos : 0 < V := volume_real_pos_of_isBounded_nonempty hΩ_bd hΩ_ne
  have hI_pos : 0 < momentOfInertia Ω := momentOfInertia_pos hn hΩ_bd hΩ_ne
  have hI_le := momentOfInertia_le_half_diam_sq hΩ_bd hΩ_ne
  have hD_pos : 0 < D := by
    by_contra hD
    have hD0 : D = 0 := le_antisymm (not_lt.mp hD) Metric.diam_nonneg
    have hI_le0 : momentOfInertia Ω ≤ (1 / 2 : ℝ) * D ^ 2 * V := hI_le
    rw [hD0] at hI_le0
    linarith
  have hsqrt_le : Real.sqrt (momentOfInertia Ω) ≤
      Real.sqrt ((1 / 2 : ℝ) * D ^ 2 * V) := Real.sqrt_le_sqrt hI_le
  have hsqrt_eq : Real.sqrt ((1 / 2 : ℝ) * D ^ 2 * V) =
      (1 / Real.sqrt 2) * D * Real.sqrt V := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hD_pos.le,
      Real.sqrt_div (by norm_num), Real.sqrt_one]
  rw [hsqrt_eq] at hsqrt_le
  rw [inertiaRatioJ1_def]
  have hden_pos : 0 < 2 * Real.sqrt (momentOfInertia Ω) := by positivity
  have hdiv := div_le_div_of_nonneg_left (Real.sqrt_nonneg V) hden_pos
    (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num))
  have hsqrtV_ne : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
  calc
    1 / (Real.sqrt 2 * D)
        = Real.sqrt V / (Real.sqrt 2 * D * Real.sqrt V) := by field_simp
    _ = Real.sqrt V / (2 * ((1 / Real.sqrt 2) * D * Real.sqrt V)) := by
          congr 1
          calc
            Real.sqrt 2 * D * Real.sqrt V
                = (Real.sqrt 2 * Real.sqrt 2) * ((1 / Real.sqrt 2) * D * Real.sqrt V) := by
                    field_simp
            _ = 2 * ((1 / Real.sqrt 2) * D * Real.sqrt V) := by rw [← h2]
    _ ≤ Real.sqrt V / (2 * Real.sqrt (momentOfInertia Ω)) := hdiv

/-! ### Section 2: Unitary Fourier Transform and `W^{1,2}_0` Plancherel Identities -/

/-- Relation between the unitary Euclidean Fourier transform `unitaryFourier n f \xi` and
Mathlib's Fourier integral `\mathcal{F} f ((2\pi)^{-1} \xi)`. -/
theorem unitaryFourier_eq_fourier (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    unitaryFourier n f ξ =
      (((2 * Real.pi : ℝ) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
        𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by
  rw [unitaryFourier_apply, ← TauCeti.integral_exp_smul_eq_fourier]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 1
  congr 1
  ring

private lemma eLpNorm_comp_smul_eq_fourier {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g (r • ξ)) 2 volume =
      ENNReal.ofReal (r ^ (-(n : ℝ) / 2)) * eLpNorm g 2 volume := by
  have hemb : MeasurableEmbedding (fun ξ : EuclideanSpace ℝ (Fin n) ↦ r • ξ) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding
  have hmap : Measure.map (fun ξ : EuclideanSpace ℝ (Fin n) ↦ r • ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal (r ^ (-(n : ℝ))) • (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) hr.ne',
      finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hr _)),
      ← Real.rpow_natCast r, ← Real.rpow_neg hr.le]
  have h1 := hemb.eLpNorm_map_measure (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (p := 2) (g := g)
  change eLpNorm g 2
      (Measure.map (fun ξ : EuclideanSpace ℝ (Fin n) ↦ r • ξ)
        (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
    eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g (r • ξ)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n))) at h1
  rw [← h1, hmap, eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num),
    smul_eq_mul, one_div]
  have h2inv : (2⁻¹ : ℝ≥0∞).toReal = (2⁻¹ : ℝ) := by simp
  rw [h2inv, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _),
    ← Real.rpow_mul hr.le, div_eq_mul_inv]

/-- `L^2(\mathbb{R}^n)` membership of `unitaryFourier n f` when `f \in L^1 \cap L^2`. -/
theorem memLp_unitaryFourier_two {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    MemLp (unitaryFourier n f) 2 volume := by
  have hF : MemLp (𝓕 f) 2 volume := hf.memLp_fourier_two hf₂
  have hc_pos : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (by positivity)
  have hlt : eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      𝓕 f ((2 * Real.pi)⁻¹ • ξ)) 2 volume < ∞ := by
    rw [eLpNorm_comp_smul_eq_fourier hc_pos]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.eLpNorm_lt_top
  have hcomp : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ 𝓕 f ((2 * Real.pi)⁻¹ • ξ)) 2 volume :=
    memLp_iff.mpr hlt
  have hfun : unitaryFourier n f =
      fun ξ ↦ (((2 * Real.pi : ℝ) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
        𝓕 f ((2 * Real.pi)⁻¹ • ξ) := funext (unitaryFourier_eq_fourier n f)
  rw [hfun]
  exact hcomp.const_mul _

/-- Plancherel isometry `\int_{\mathbb{R}^n} |\hat{f}(\xi)|^2\,d\xi = \int_{\mathbb{R}^n}
|f(x)|^2\,dx` for the unitary Fourier transform (`BLYK_2025_.tex` Eq. (2.1)). -/
theorem unitaryFourier_plancherel {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), ‖unitaryFourier n f ξ‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin n), ‖f x‖ ^ 2 := by
  have hF_mem : MemLp (𝓕 f) 2 volume := hf.memLp_fourier_two hf₂
  have hF_norm := hf.eLpNorm_fourier_two_eq hf₂
  have hF_sq : ∫ η : EuclideanSpace ℝ (Fin n), ‖𝓕 f η‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin n), ‖f x‖ ^ 2 := by
    have h1 := hF_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    have h2 := hf₂.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    rw [hF_norm, h2] at h1
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
    have hinj := (ENNReal.ofReal_eq_ofReal_iff
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)).mp h1
    have hpow := congrArg (fun t : ℝ ↦ t ^ (2 : ℝ)) hinj
    dsimp only at hpow
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
      inv_mul_cancel₀ (by norm_num), Real.rpow_one, Real.rpow_one] at hpow
    exact hpow.symm
  have hfun : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖unitaryFourier n f ξ‖ ^ 2) =
      fun ξ ↦ (2 * Real.pi) ^ (-(n : ℝ)) * ‖𝓕 f ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2 := by
    ext ξ
    rw [unitaryFourier_eq_fourier, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) (-((n : ℝ) / 2))), mul_pow,
      ← Real.rpow_natCast ((2 * Real.pi) ^ (-((n : ℝ) / 2))) 2,
      ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  rw [hfun, integral_const_mul]
  have hscale := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (fun η : EuclideanSpace ℝ (Fin n) ↦ ‖𝓕 f η‖ ^ 2) ((2 * Real.pi)⁻¹ : ℝ)
  have hpow_pos : (0 : ℝ) < (2 * Real.pi) ^ n := pow_pos (by positivity) n
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos hpow_pos, smul_eq_mul] at hscale
  change (2 * Real.pi) ^ (-(n : ℝ)) *
      (∫ x : EuclideanSpace ℝ (Fin n), ‖𝓕 f ((2 * Real.pi)⁻¹ • x)‖ ^ 2) =
    ∫ x : EuclideanSpace ℝ (Fin n), ‖f x‖ ^ 2
  rw [hscale, hF_sq, ← mul_assoc, ← Real.rpow_natCast (2 * Real.pi) n,
    ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, one_mul]

/-- Zero-extension of `u \in W^{1,2}_0(\Omega)` to `\mathbb{R}^n` as a complex-valued function. -/
@[expose, nolint defsWithUnderscore]
def w1p0ExtendByZero {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : TauCeti.W1p0 volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℂ :=
  fun x ↦ ((TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL (Omega := Ω) (Omega' := ⊤)
    le_top u).1 x : ℝ) : ℂ)

theorem w1p0ExtendByZero_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : TauCeti.W1p0 volume Ω 2) :
    w1p0ExtendByZero Ω u =
      fun x ↦ ((TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL (Omega := Ω) (Omega' := ⊤)
        le_top u).1 x : ℝ) : ℂ) := rfl

@[simp]
theorem w1p0ExtendByZero_apply {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : TauCeti.W1p0 volume Ω 2) (x : EuclideanSpace ℝ (Fin n)) :
    w1p0ExtendByZero Ω u x =
      ((TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL (Omega := Ω) (Omega' := ⊤)
        le_top u).1 x : ℝ) : ℂ) := rfl

theorem memLp_w1p0ExtendByZero_two {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : TauCeti.W1p0 volume Ω 2) :
    MemLp (w1p0ExtendByZero Ω u) 2 volume := by
  let uTop : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2 :=
    (TauCeti.W1p0.extendByZeroL (Omega := Ω) (Omega' := ⊤) le_top u).1
  have hreal : MemLp (TauCeti.W1p.value uTop : EuclideanSpace ℝ (Fin n) → ℝ) 2 volume :=
    TauCeti.W1p.memLp_value uTop
  exact hreal.ofReal

theorem integrable_w1p0ExtendByZero_of_isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : TauCeti.W1p0 volume Ω 2) :
    Integrable (w1p0ExtendByZero Ω u) volume := by
  have hmem2 := memLp_w1p0ExtendByZero_two Ω u
  have hae0 := TauCeti.W1p0.value_extendByZeroL_ae_eq_zero_compl u
  have hsupp : w1p0ExtendByZero Ω u =ᵐ[volume]
      (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (w1p0ExtendByZero Ω u) := by
    filter_upwards [hae0] with x hx
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · simp [hxΩ]
    · simp [hxΩ, w1p0ExtendByZero_apply, hx hxΩ]
  rw [integrable_congr hsupp]
  have hmem_on : MemLp (w1p0ExtendByZero Ω u) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := hmem2.restrict _
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by simpa using hΩ_bd.measure_lt_top⟩
  have hint_on : IntegrableOn (w1p0ExtendByZero Ω u)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
    hmem_on.integrable one_le_two
  exact hint_on.integrable_indicator Ω.isOpen.measurableSet

theorem integral_norm_w1p0ExtendByZero_sq {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : TauCeti.W1p0 volume Ω 2) :
    ∫ x : EuclideanSpace ℝ (Fin n), ‖w1p0ExtendByZero Ω u x‖ ^ 2 =
      TauCeti.PDE.dirichletL2NormSq u := by
  let uTop : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2 :=
    (TauCeti.W1p0.extendByZeroL (Omega := Ω) (Omega' := ⊤) le_top u).1
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖w1p0ExtendByZero Ω u x‖ ^ 2) =
      fun x ↦ (TauCeti.W1p.value uTop x) ^ 2 := by
    ext x
    rw [w1p0ExtendByZero_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have htop : ∫ x : EuclideanSpace ℝ (Fin n), (TauCeti.W1p.value uTop x) ^ 2 =
      ‖TauCeti.W1p.value uTop‖ ^ 2 := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      TauCeti.W1p.integral_value_sq_eq_norm_value_sq uTop
  rw [hfun, htop, TauCeti.W1p0.norm_value_extendByZeroL, TauCeti.PDE.dirichletL2NormSq_def]

theorem norm_unitaryFourier_w1p0ExtendByZero_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : TauCeti.W1p0 volume Ω 2) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ≤
      (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
        Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
        Real.sqrt (TauCeti.PDE.dirichletL2NormSq u) := by
  let uTop : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2 :=
    (TauCeti.W1p0.extendByZeroL (Omega := Ω) (Omega' := ⊤) le_top u).1
  have h1 := norm_unitaryFourier_le n (w1p0ExtendByZero Ω u) ξ
  have hae0 := TauCeti.W1p0.value_extendByZeroL_ae_eq_zero_compl u
  have hcongr : ∫ x : EuclideanSpace ℝ (Fin n), ‖w1p0ExtendByZero Ω u x‖ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |TauCeti.W1p.value uTop x| := by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hae0] with x hx
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · simp [hxΩ, w1p0ExtendByZero_apply, uTop, Complex.norm_real]
    · simp [hxΩ, w1p0ExtendByZero_apply, hx hxΩ]
  have hcs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |TauCeti.W1p.value uTop x| ≤
      Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
        Real.sqrt (TauCeti.PDE.dirichletL2NormSq u) := by
    have hmem_on : MemLp (fun x ↦ |TauCeti.W1p.value uTop x|) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      (TauCeti.W1p.memLp_value uTop).norm.restrict _
    have hmem1_on : MemLp (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
        ⟨by simpa using hΩ_bd.measure_lt_top⟩
      memLp_const (1 : ℝ)
    have hsq_le := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem1_on hmem_on
    have hcs_sq := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (integral_nonneg fun x ↦ mul_nonneg zero_le_one (abs_nonneg _)),
      Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs_sq
    simp only [one_mul] at hcs_sq
    refine hcs_sq.trans ?_
    have hleft : Real.sqrt (∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin n))), (1 : ℝ) ^ 2) =
        Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
      simp
    have hright : Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |TauCeti.W1p.value uTop x| ^ 2) ≤
        Real.sqrt (TauCeti.PDE.dirichletL2NormSq u) := by
      refine Real.sqrt_le_sqrt ?_
      have hsub_int : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          |TauCeti.W1p.value uTop x| ^ 2) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖w1p0ExtendByZero Ω u x‖ ^ 2 := by
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
        rw [w1p0ExtendByZero_apply, Complex.norm_real, Real.norm_eq_abs]
      rw [hsub_int, ← integral_norm_w1p0ExtendByZero_sq Ω u]
      have hmem2 := memLp_w1p0ExtendByZero_two Ω u
      have hint2 : Integrable (fun x ↦ ‖w1p0ExtendByZero Ω u x‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).mp hmem2
      exact setIntegral_le_integral hint2 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    rw [hleft]
    exact mul_le_mul_of_nonneg_left hright (Real.sqrt_nonneg _)
  refine h1.trans ?_
  rw [hcongr, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg (by positivity) _)

private lemma integral_norm_sq_mul_norm_unitaryFourier_sq_ofTestFunction {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (φ : 𝓓(Ω, ℝ)) :
    let uφ : TauCeti.W1p0 volume Ω 2 :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω uφ) ξ‖ ^ 2) volume ∧
    ∫ ξ : EuclideanSpace ℝ (Fin n),
      ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω uφ) ξ‖ ^ 2 =
      TauCeti.PDE.dirichletEnergy uφ := by
  intro uφ
  let φC : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun x ↦ ((φ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)
  have hφC_smooth : ContDiff ℝ (⊤ : ℕ∞) φC := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hφC_supp : HasCompactSupport φC :=
    φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hφC_int : Integrable φC volume :=
    hφC_smooth.continuous.integrable_of_hasCompactSupport hφC_supp
  have hφC_diff : Differentiable ℝ φC := hφC_smooth.differentiable (by simp)
  have hφC_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φC) :=
    hφC_smooth.fderiv_right (by simp)
  have hφC_fderiv_supp : HasCompactSupport (fderiv ℝ φC) :=
    hφC_supp.fderiv ℝ
  have hφC_fderiv_int : Integrable (fderiv ℝ φC) volume :=
    hφC_fderiv_smooth.continuous.integrable_of_hasCompactSupport hφC_fderiv_supp
  have hae_ext : w1p0ExtendByZero Ω uφ =ᵐ[volume] φC := by
    have hmono : (TauCeti.W1p0.extendByZeroL (Omega := Ω) (Omega' := ⊤) le_top uφ).1 =
        TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (TestFunction.monoCLM ℝ φ) := by
      apply Subtype.ext
      rw [TauCeti.W1p0.coe_extendByZeroL]
      exact TauCeti.Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ le_top φ
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2)
      (TestFunction.monoCLM ℝ φ)] with x hx
    have hle : Ω ≤ (⊤ : Opens (EuclideanSpace ℝ (Fin n))) := le_top
    rw [w1p0ExtendByZero_apply, hmono, hx, TestFunction.monoCLM_apply]
    simp [hle, φC]
  have hfourier_eq : unitaryFourier n (w1p0ExtendByZero Ω uφ) = unitaryFourier n φC := by
    ext ξ
    simp only [unitaryFourier_apply]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae_ext] with x hx
    rw [hx]
  let dφ : Fin n → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun i x ↦ fderiv ℝ φC x (EuclideanSpace.single i 1)
  have hdφ_int (i : Fin n) : Integrable (dφ i) volume := by
    have hcont : Continuous (dφ i) :=
      hφC_fderiv_smooth.continuous.clm_apply continuous_const
    have hsupp : HasCompactSupport (dφ i) :=
      HasCompactSupport.comp_left (g := fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ ↦
        T (EuclideanSpace.single i 1)) hφC_fderiv_supp (by simp)
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hdφ_mem2 (i : Fin n) : MemLp (dφ i) 2 volume := by
    have hcont : Continuous (dφ i) :=
      hφC_fderiv_smooth.continuous.clm_apply continuous_const
    have hsupp : HasCompactSupport (dφ i) :=
      HasCompactSupport.comp_left (g := fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ ↦
        T (EuclideanSpace.single i 1)) hφC_fderiv_supp (by simp)
    exact hcont.memLp_of_hasCompactSupport hsupp
  have hdφ_fourier (i : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) :
      unitaryFourier n (dφ i) ξ =
        Complex.I * (ξ i : ℂ) * unitaryFourier n φC ξ := by
    rw [unitaryFourier_eq_fourier, unitaryFourier_eq_fourier]
    have hf := TauCeti.fourier_fderiv_apply hφC_int hφC_diff hφC_fderiv_int
      (EuclideanSpace.single i 1) ((2 * Real.pi)⁻¹ • ξ)
    dsimp only [dφ] at hf ⊢
    rw [hf, smul_eq_mul]
    have hinn : ⟪(2 * Real.pi)⁻¹ • ξ, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
        (2 * Real.pi)⁻¹ * ξ i := by
      rw [real_inner_smul_left, EuclideanSpace.inner_single_right]
      simp
    rw [hinn]
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast
    field_simp
  have hpointwise (ξ : EuclideanSpace ℝ (Fin n)) :
      ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω uφ) ξ‖ ^ 2 =
        ∑ i : Fin n, ‖unitaryFourier n (dφ i) ξ‖ ^ 2 := by
    rw [hfourier_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdφ_fourier, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      mul_pow, Real.norm_eq_abs, sq_abs]
  have hdφ_sq_int (i : Fin n) :
      Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖unitaryFourier n (dφ i) ξ‖ ^ 2) volume :=
    let h := memLp_unitaryFourier_two (hdφ_int i) (hdφ_mem2 i)
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hint_lhs : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω uφ) ξ‖ ^ 2) volume := by
    have hfun : (fun ξ ↦ ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω uφ) ξ‖ ^ 2) =
        fun ξ ↦ ∑ i : Fin n, ‖unitaryFourier n (dφ i) ξ‖ ^ 2 := funext hpointwise
    rw [hfun]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hdφ_sq_int i
  refine ⟨hint_lhs, ?_⟩
  simp_rw [hpointwise]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hdφ_sq_int i]
  have hterm (i : Fin n) :
      ∫ ξ : EuclideanSpace ℝ (Fin n), ‖unitaryFourier n (dφ i) ξ‖ ^ 2 =
        ∫ x : EuclideanSpace ℝ (Fin n),
          (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single i 1)) ^ 2 := by
    rw [unitaryFourier_plancherel (hdφ_int i) (hdφ_mem2 i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hfd : fderiv ℝ φC x =
        Complex.ofRealCLM.comp (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) :=
      (Complex.ofRealCLM.hasFDerivAt.comp x
        (φ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
    simp [dφ, hfd, Complex.norm_real]
  simp_rw [hterm]
  have hint_x (i : Fin n) : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single i 1)) ^ 2) volume := by
    have hcd1 : ContDiff ℝ (1 : ℕ∞) (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
      φ.contDiff.fderiv_right (by simp)
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single i 1)) ^ 2) :=
      (hcd1.continuous.clm_apply continuous_const).pow 2
    have hsupp1 : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single i 1)) :=
      HasCompactSupport.comp_left (g := fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
        T (EuclideanSpace.single i 1)) (φ.hasCompactSupport.fderiv ℝ) (by simp)
    have hsupp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦
        (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single i 1)) ^ 2) :=
      HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) hsupp1 (by simp)
    exact hcont.integrable_of_hasCompactSupport hsupp
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_x i]
  have hx_norm (x : EuclideanSpace ℝ (Fin n)) :
      ∑ i : Fin n, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single i 1)) ^ 2 =
        ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 := by
    let g := (EuclideanSpace.equiv (Fin n) ℝ).symm
      (fun i : Fin n ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single i 1))
    have hinner : ∀ y : EuclideanSpace ℝ (Fin n),
        ⟪g, y⟫_ℝ = fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x y := by
      intro y
      have hy : y = ∑ i : Fin n, y i • EuclideanSpace.single i 1 := by
        ext j
        simp [EuclideanSpace.single, Pi.single_apply]
      conv_rhs => rw [hy]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [g]
    have hnorm : ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ = ‖g‖ := by
      have heq : fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = innerSL ℝ g := by
        ext y; exact (hinner y).symm
      rw [heq, innerSL_apply_norm]
    rw [hnorm, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [g, Real.norm_eq_abs, sq_abs]
  simp_rw [hx_norm]
  have hmono_en : TauCeti.PDE.dirichletEnergy uφ =
      ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2
        (TestFunction.monoCLM ℝ φ))‖ ^ 2 := by
    rw [TauCeti.PDE.dirichletEnergy_def,
      ← TauCeti.W1p0.norm_gradient_extendByZeroL (Omega := Ω) (Omega' := ⊤) le_top uφ]
    have htop1 : (TauCeti.W1p0.extendByZeroL (Omega := Ω) (Omega' := ⊤) le_top uφ :
        TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2) =
        TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (TestFunction.monoCLM ℝ φ) := by
      apply Subtype.ext
      rw [TauCeti.W1p0.coe_extendByZeroL]
      exact TauCeti.Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ le_top φ
    rw [htop1]
  rw [hmono_en, TauCeti.W1p.norm_gradient_ofTestFunctionₗ_top_sq]
  have hfd : (⇑(TestFunction.monoCLM ℝ φ :
      𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))) = ⇑φ := funext fun y ↦ by
    have hle : Ω ≤ (⊤ : Opens (EuclideanSpace ℝ (Fin n))) := le_top
    rw [TestFunction.monoCLM_apply]
    simp [hle]
  rw [hfd]

theorem continuous_dirichletEnergy {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    Continuous (fun v : TauCeti.W1p0 volume Ω 2 ↦ TauCeti.PDE.dirichletEnergy v) := by
  have hrew : (fun v : TauCeti.W1p0 volume Ω 2 ↦ TauCeti.PDE.dirichletEnergy v) =
      fun v ↦ ‖TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2) v.1‖ ^ 2 := by
    ext v
    rw [TauCeti.PDE.dirichletEnergy_def, TauCeti.W1p.gradientL_apply]
  rw [hrew]
  exact ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp
    continuous_subtype_val).norm.pow 2

theorem continuous_dirichletL2NormSq {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    Continuous (fun v : TauCeti.W1p0 volume Ω 2 ↦ TauCeti.PDE.dirichletL2NormSq v) := by
  have hrew : (fun v : TauCeti.W1p0 volume Ω 2 ↦ TauCeti.PDE.dirichletL2NormSq v) =
      fun v ↦ ‖TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) v‖ ^ 2 := by
    ext v
    rw [TauCeti.PDE.dirichletL2NormSq_def, TauCeti.W1p0.valueL_apply]
  rw [hrew]
  exact (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.norm.pow 2

private lemma lp_coeFn_clm_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (L : V →L[ℝ] Lp ℝ 2 μ) (u v : V) :
    ⇑(L (u - v)) =ᵐ[μ] fun x ↦ L u x - L v x := by
  rw [map_sub]
  exact (Lp.coeFn_sub (L u) (L v)).mono fun _ hx ↦ hx

private lemma ae_restrict_top_iff {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} {p : α → Prop} :
    (∀ᵐ x ∂μ.restrict ((⊤ : Opens α) : Set α), p x) ↔ ∀ᵐ x ∂μ, p x := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma ae_value_extendByZeroL_sub {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u v : TauCeti.W1p0 volume Ω 2) :
    ⇑(TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL (Omega := Ω) (Omega' := ⊤)
        le_top (u - v)).1) =ᵐ[volume]
      fun x ↦ TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL (Omega := Ω) (Omega' := ⊤)
          le_top u).1 x -
        TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL (Omega := Ω) (Omega' := ⊤)
          le_top v).1 x := by
  let extTop : TauCeti.W1p0 volume Ω 2 →L[ℝ]
      Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) :=
    (TauCeti.W1p0.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) (p := 2)).comp
      (TauCeti.W1p0.extendByZeroL (mu := volume) (Omega := Ω)
        (Omega' := (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) (p := 2) le_top)
  have hsub := lp_coeFn_clm_sub extTop u v
  have hsub' : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))),
      TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL (Omega := Ω) (Omega' := ⊤)
        le_top (u - v)).1 x =
      TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL (Omega := Ω) (Omega' := ⊤)
        le_top u).1 x -
      TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL (Omega := Ω) (Omega' := ⊤)
        le_top v).1 x := by
    filter_upwards [hsub] with x hx
    simpa only [extTop, ContinuousLinearMap.comp_apply, TauCeti.W1p0.valueL_apply] using hx
  exact ae_restrict_top_iff.mp hsub'

theorem unitaryFourier_w1p0ExtendByZero_sub {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u v : TauCeti.W1p0 volume Ω 2) (ξ : EuclideanSpace ℝ (Fin n)) :
    unitaryFourier n (w1p0ExtendByZero Ω (u - v)) ξ =
      unitaryFourier n (w1p0ExtendByZero Ω u) ξ -
        unitaryFourier n (w1p0ExtendByZero Ω v) ξ := by
  simp only [unitaryFourier_apply]
  rw [← mul_sub]
  congr 1
  have hsub_fn : w1p0ExtendByZero Ω (u - v) =ᵐ[volume]
      fun x ↦ w1p0ExtendByZero Ω u x - w1p0ExtendByZero Ω v x := by
    filter_upwards [ae_value_extendByZeroL_sub Ω u v] with x hx
    simp only [w1p0ExtendByZero_apply, hx, Complex.ofReal_sub]
  have hint_exp (w : TauCeti.W1p0 volume Ω 2) : Integrable (fun x ↦
      Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * w1p0ExtendByZero Ω w x) volume := by
    refine (integrable_w1p0ExtendByZero_of_isBounded hΩ_bd w).norm.mono' ?_
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · have hexp_c : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) :=
        Complex.continuous_exp.comp
          (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
      exact hexp_c.aestronglyMeasurable.mul
        (integrable_w1p0ExtendByZero_of_isBounded hΩ_bd w).aestronglyMeasurable
    · rw [norm_mul]
      have harg : (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← integral_sub (hint_exp u) (hint_exp v)]
  refine integral_congr_ae ?_
  filter_upwards [hsub_fn] with x hx
  rw [hx, mul_sub]

private lemma tendsto_norm_sq_mul_norm_unitaryFourier_sq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u_seq : ℕ → TauCeti.W1p0 volume Ω 2} {u : TauCeti.W1p0 volume Ω 2}
    (hu_tend : Tendsto u_seq atTop (𝓝 u)) (ξ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun m ↦ ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω (u_seq m)) ξ‖ ^ 2)
      atTop (𝓝 (‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2)) := by
  have hL2_tend :
      Tendsto (fun m ↦ TauCeti.PDE.dirichletL2NormSq (u - u_seq m)) atTop (𝓝 0) := by
    have h0 : TauCeti.PDE.dirichletL2NormSq (0 : TauCeti.W1p0 volume Ω 2) = 0 := by
      rw [TauCeti.PDE.dirichletL2NormSq_def, ← TauCeti.W1p0.valueL_apply, map_zero]; simp
    have hsub_tend : Tendsto (fun m ↦ u - u_seq m) atTop (𝓝 (0 : TauCeti.W1p0 volume Ω 2)) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := u) (f := (atTop : Filter ℕ))).sub hu_tend
    change Tendsto ((fun v ↦ TauCeti.PDE.dirichletL2NormSq v) ∘ fun m ↦ u - u_seq m) atTop (𝓝 0)
    rw [← h0]
    exact ((continuous_dirichletL2NormSq Ω).tendsto 0).comp hsub_tend
  have hdiff_tend : Tendsto (fun m ↦
      ‖unitaryFourier n (w1p0ExtendByZero Ω (u - u_seq m)) ξ‖) atTop (𝓝 0) := by
    have hbound : Tendsto (fun m ↦ (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
        Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
        Real.sqrt (TauCeti.PDE.dirichletL2NormSq (u - u_seq m))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 0).comp hL2_tend))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ ↦ norm_nonneg _)
      (fun m ↦ norm_unitaryFourier_w1p0ExtendByZero_le hΩ_bd (u - u_seq m) ξ)
  have hnorm_tend : Tendsto (fun m ↦ ‖unitaryFourier n (w1p0ExtendByZero Ω (u_seq m)) ξ‖)
      atTop (𝓝 ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_tend
      (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
    rw [Real.dist_eq, abs_sub_comm]
    exact (abs_norm_sub_norm_le _ _).trans_eq
      (by rw [unitaryFourier_w1p0ExtendByZero_sub hΩ_bd u (u_seq m) ξ])
  exact tendsto_const_nhds.mul (hnorm_tend.pow 2)

private lemma integrable_and_integral_norm_sq_mul_norm_unitaryFourier_sq_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : TauCeti.W1p0 volume Ω 2) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2) volume ∧
    ∫ ξ : EuclideanSpace ℝ (Fin n),
      ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2 ≤
      TauCeti.PDE.dirichletEnergy u := by
  have hmem_cl : u.1 ∈ closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Ω 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]
    exact u.2
  obtain ⟨w_seq, hw_mem, hw_tend⟩ := mem_closure_iff_seq_limit.mp hmem_cl
  choose φ hφ using hw_mem
  let u_seq : ℕ → TauCeti.W1p0 volume Ω 2 := fun m ↦
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (φ m),
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ m)⟩
  have hu_tend : Tendsto u_seq atTop (𝓝 u) := by
    rw [tendsto_subtype_rng]
    exact hw_tend.congr fun m ↦ (hφ m).symm
  have hEn_tend : Tendsto (fun m ↦ TauCeti.PDE.dirichletEnergy (u_seq m)) atTop
      (𝓝 (TauCeti.PDE.dirichletEnergy u)) :=
    ((continuous_dirichletEnergy Ω).tendsto u).comp hu_tend
  have hpt_tend := tendsto_norm_sq_mul_norm_unitaryFourier_sq hΩ_bd hu_tend
  have haes_fn : ∀ w : TauCeti.W1p0 volume Ω 2,
      AEMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω w) ξ‖ ^ 2)) volume := by
    intro w
    have hm : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω w) ξ‖ ^ 2) volume :=
      (continuous_norm.pow 2).aestronglyMeasurable.mul
        ((memLp_unitaryFourier_two (integrable_w1p0ExtendByZero_of_isBounded hΩ_bd w)
          (memLp_w1p0ExtendByZero_two Ω w)).aestronglyMeasurable.norm.pow 2)
    exact hm.aemeasurable.ennreal_ofReal
  have hfatou := lintegral_liminf_le' (μ := volume) (u := atTop)
    (f := fun (m : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) ↦ ENNReal.ofReal
      (‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω (u_seq m)) ξ‖ ^ 2))
    (fun m ↦ haes_fn (u_seq m))
  have hliminf_eq : (fun ξ ↦ liminf (fun m ↦ ENNReal.ofReal
      (‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω (u_seq m)) ξ‖ ^ 2)) atTop) =
      fun ξ ↦ ENNReal.ofReal
        (‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2) := by
    ext ξ
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (hpt_tend ξ)).liminf_eq
  rw [hliminf_eq] at hfatou
  have hlint_m (m : ℕ) : ∫⁻ ξ, ENNReal.ofReal
      (‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω (u_seq m)) ξ‖ ^ 2) =
      ENNReal.ofReal (TauCeti.PDE.dirichletEnergy (u_seq m)) := by
    obtain ⟨hint_m, heq_m⟩ :=
      integral_norm_sq_mul_norm_unitaryFourier_sq_ofTestFunction Ω (φ m)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_m
      (Filter.Eventually.of_forall fun _ ↦ by positivity), heq_m]
  simp_rw [hlint_m] at hfatou
  have hliminf_rhs :
      liminf (fun m ↦ ENNReal.ofReal (TauCeti.PDE.dirichletEnergy (u_seq m))) atTop =
      ENNReal.ofReal (TauCeti.PDE.dirichletEnergy u) :=
    ((ENNReal.continuous_ofReal.tendsto _).comp hEn_tend).liminf_eq
  rw [hliminf_rhs] at hfatou
  have hint_u : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2) volume := by
    have haes : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2) volume :=
      (continuous_norm.pow 2).aestronglyMeasurable.mul
        ((memLp_unitaryFourier_two (integrable_w1p0ExtendByZero_of_isBounded hΩ_bd u)
          (memLp_w1p0ExtendByZero_two Ω u)).aestronglyMeasurable.norm.pow 2)
    refine ⟨haes, ?_⟩
    have hconv :
        (fun ξ ↦ (‖‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2‖ₑ)) =
        fun ξ ↦ ENNReal.ofReal (‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2) := by
      ext ξ
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    rw [HasFiniteIntegral, hconv]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_u, ?_⟩
  have hlint_u : ∫⁻ ξ, ENNReal.ofReal
      (‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2) =
      ENNReal.ofReal (∫ ξ, ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hint_u
      (Filter.Eventually.of_forall fun _ ↦ by positivity)).symm
  rw [hlint_u] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff (TauCeti.PDE.dirichletEnergy_nonneg u)).mp hfatou

/-- Integrability of `|\xi|^2 |\hat{u}(\xi)|^2` for `u \in W^{1,2}_0(\Omega)` on a bounded open
set `\Omega \subseteq \mathbb{R}^n`. -/
theorem integrable_norm_sq_mul_norm_unitaryFourier_sq_of_w1p0 {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : TauCeti.W1p0 volume Ω 2) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2) volume :=
  (integrable_and_integral_norm_sq_mul_norm_unitaryFourier_sq_le hΩ_bd u).1

private lemma memLp_norm_mul_norm_unitaryFourier {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : TauCeti.W1p0 volume Ω 2) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖ξ‖ * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖) 2 volume := by
  have haes : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖ξ‖ * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖) volume :=
    continuous_norm.aestronglyMeasurable.mul ((memLp_unitaryFourier_two
      (integrable_w1p0ExtendByZero_of_isBounded hΩ_bd u)
      (memLp_w1p0ExtendByZero_two Ω u)).aestronglyMeasurable.norm)
  have hint_u := integrable_norm_sq_mul_norm_unitaryFourier_sq_of_w1p0 hΩ_bd u
  rw [memLp_two_iff_integrable_sq_norm haes]
  refine hint_u.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (by positivity), mul_pow]

private lemma dist_integral_norm_sq_mul_norm_unitaryFourier_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u v : TauCeti.W1p0 volume Ω 2) :
    dist (∫ ξ, ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω v) ξ‖ ^ 2)
      (∫ ξ, ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2) ≤
      2 * (Real.sqrt (TauCeti.PDE.dirichletEnergy u) +
        Real.sqrt (TauCeti.PDE.dirichletEnergy v)) *
        Real.sqrt (TauCeti.PDE.dirichletEnergy (u - v)) := by
  have hint_u := integrable_norm_sq_mul_norm_unitaryFourier_sq_of_w1p0 hΩ_bd u
  have hint_v := integrable_norm_sq_mul_norm_unitaryFourier_sq_of_w1p0 hΩ_bd v
  rw [Real.dist_eq, ← integral_sub hint_v hint_u, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  let A : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    ‖ξ‖ * (‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ +
      ‖unitaryFourier n (w1p0ExtendByZero Ω v) ξ‖)
  let B : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    ‖ξ‖ * ‖unitaryFourier n (w1p0ExtendByZero Ω (u - v)) ξ‖
  have hA_mem : MemLp A 2 volume := by
    have hsum : A = fun ξ ↦ ‖ξ‖ * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ +
        ‖ξ‖ * ‖unitaryFourier n (w1p0ExtendByZero Ω v) ξ‖ := by
      ext ξ; dsimp only [A]; ring
    rw [hsum]
    exact (memLp_norm_mul_norm_unitaryFourier hΩ_bd u).add
      (memLp_norm_mul_norm_unitaryFourier hΩ_bd v)
  have hB_mem : MemLp B 2 volume := memLp_norm_mul_norm_unitaryFourier hΩ_bd (u - v)
  have hpt_le (ξ : EuclideanSpace ℝ (Fin n)) :
      ‖‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω v) ξ‖ ^ 2 -
        ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2‖ ≤ A ξ * B ξ := by
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), sq_sub_sq, abs_mul,
      abs_of_nonneg (by positivity)]
    have habs : |‖unitaryFourier n (w1p0ExtendByZero Ω v) ξ‖ -
        ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖| ≤
        ‖unitaryFourier n (w1p0ExtendByZero Ω (u - v)) ξ‖ := by
      rw [abs_sub_comm]
      exact (abs_norm_sub_norm_le _ _).trans_eq
        (by rw [unitaryFourier_w1p0ExtendByZero_sub hΩ_bd u v ξ])
    have hsq_eq : ‖ξ‖ ^ 2 * ((‖unitaryFourier n (w1p0ExtendByZero Ω v) ξ‖ +
        ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖) *
        |‖unitaryFourier n (w1p0ExtendByZero Ω v) ξ‖ -
          ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖|) =
        A ξ * (‖ξ‖ * |‖unitaryFourier n (w1p0ExtendByZero Ω v) ξ‖ -
          ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖|) := by
      dsimp only [A]; ring
    rw [hsq_eq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (by positivity))
  change ∫ ξ, ‖‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω v) ξ‖ ^ 2 -
      ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2‖ ≤ _
  refine (integral_mono (hint_v.sub hint_u).norm (hA_mem.integrable_mul hB_mem) hpt_le).trans ?_
  have hcs := Real.sqrt_le_sqrt
    (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hA_mem hB_mem)
  have hAB_nonneg : 0 ≤ ∫ ξ, A ξ * B ξ :=
    integral_nonneg fun ξ ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [Real.sqrt_sq hAB_nonneg, Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs
  refine hcs.trans ?_
  have hA_sq_int : Integrable (fun ξ ↦ A ξ ^ 2) volume := hA_mem.integrable_sq
  have hA_le : Real.sqrt (∫ ξ, A ξ ^ 2) ≤
      2 * (Real.sqrt (TauCeti.PDE.dirichletEnergy u) +
        Real.sqrt (TauCeti.PDE.dirichletEnergy v)) := by
    have hsq_le : ∫ ξ, A ξ ^ 2 ≤
        2 * (∫ ξ, ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2) +
          2 * (∫ ξ, ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω v) ξ‖ ^ 2) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint_u.const_mul 2) (hint_v.const_mul 2)]
      refine integral_mono hA_sq_int ((hint_u.const_mul 2).add (hint_v.const_mul 2)) fun ξ ↦ ?_
      dsimp only [A]
      nlinarith [sq_nonneg (‖ξ‖ * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ -
        ‖ξ‖ * ‖unitaryFourier n (w1p0ExtendByZero Ω v) ξ‖)]
    have h1 := (integrable_and_integral_norm_sq_mul_norm_unitaryFourier_sq_le hΩ_bd u).2
    have h2 := (integrable_and_integral_norm_sq_mul_norm_unitaryFourier_sq_le hΩ_bd v).2
    have htot : ∫ ξ, A ξ ^ 2 ≤ (2 * (Real.sqrt (TauCeti.PDE.dirichletEnergy u) +
        Real.sqrt (TauCeti.PDE.dirichletEnergy v))) ^ 2 := by
      have ha := Real.sq_sqrt (TauCeti.PDE.dirichletEnergy_nonneg u)
      have hb := Real.sq_sqrt (TauCeti.PDE.dirichletEnergy_nonneg v)
      nlinarith [Real.sqrt_nonneg (TauCeti.PDE.dirichletEnergy u),
        Real.sqrt_nonneg (TauCeti.PDE.dirichletEnergy v)]
    exact (Real.sqrt_le_sqrt htot).trans_eq (Real.sqrt_sq (by positivity))
  have hB_le : Real.sqrt (∫ ξ, B ξ ^ 2) ≤
      Real.sqrt (TauCeti.PDE.dirichletEnergy (u - v)) := by
    refine Real.sqrt_le_sqrt ?_
    have hbeq : ∫ ξ, B ξ ^ 2 =
        ∫ ξ, ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω (u - v)) ξ‖ ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [B]; ring
    rw [hbeq]
    exact (integrable_and_integral_norm_sq_mul_norm_unitaryFourier_sq_le hΩ_bd (u - v)).2
  exact mul_le_mul hA_le hB_le (Real.sqrt_nonneg _) (by positivity)

/-- Gradient Plancherel identity `\int_{\mathbb{R}^n} |\xi|^2 |\hat{u}(\xi)|^2\,d\xi =
\int_\Omega |\nabla u(x)|^2\,dx` for `u \in W^{1,2}_0(\Omega)` (`BLYK_2025_.tex` Section 2). -/
theorem integral_norm_sq_mul_norm_unitaryFourier_sq_of_w1p0 {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : TauCeti.W1p0 volume Ω 2) :
    ∫ ξ : EuclideanSpace ℝ (Fin n),
      ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖TauCeti.W1p.gradient u.1 x‖ ^ 2 := by
  rw [← TauCeti.PDE.dirichletEnergy_eq_setIntegral]
  apply le_antisymm
    (integrable_and_integral_norm_sq_mul_norm_unitaryFourier_sq_le hΩ_bd u).2
  have hmem_cl : u.1 ∈ closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Ω 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]; exact u.2
  obtain ⟨w_seq, hw_mem, hw_tend⟩ := mem_closure_iff_seq_limit.mp hmem_cl
  choose φ hφ using hw_mem
  let u_seq : ℕ → TauCeti.W1p0 volume Ω 2 := fun m ↦
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (φ m),
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ m)⟩
  have hu_tend : Tendsto u_seq atTop (𝓝 u) := by
    rw [tendsto_subtype_rng]; exact hw_tend.congr fun m ↦ (hφ m).symm
  have hEn_tend : Tendsto (fun m ↦ TauCeti.PDE.dirichletEnergy (u_seq m)) atTop
      (𝓝 (TauCeti.PDE.dirichletEnergy u)) :=
    ((continuous_dirichletEnergy Ω).tendsto u).comp hu_tend
  have hEn_diff_tend :
      Tendsto (fun m ↦ TauCeti.PDE.dirichletEnergy (u - u_seq m)) atTop (𝓝 0) := by
    have h0 : TauCeti.PDE.dirichletEnergy (0 : TauCeti.W1p0 volume Ω 2) = 0 := by
      rw [TauCeti.PDE.dirichletEnergy_def, ← TauCeti.W1p.gradientL_apply,
        Submodule.coe_zero, map_zero]; simp
    have hsub_tend : Tendsto (fun m ↦ u - u_seq m) atTop (𝓝 (0 : TauCeti.W1p0 volume Ω 2)) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := u) (f := (atTop : Filter ℕ))).sub hu_tend
    change Tendsto ((fun v ↦ TauCeti.PDE.dirichletEnergy v) ∘ fun m ↦ u - u_seq m) atTop (𝓝 0)
    rw [← h0]
    exact ((continuous_dirichletEnergy Ω).tendsto 0).comp hsub_tend
  have hfour_tend : Tendsto (fun m ↦ ∫ ξ : EuclideanSpace ℝ (Fin n),
      ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω (u_seq m)) ξ‖ ^ 2) atTop
      (𝓝 (∫ ξ : EuclideanSpace ℝ (Fin n),
        ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun m ↦ 2 * (Real.sqrt (TauCeti.PDE.dirichletEnergy u) +
        Real.sqrt (TauCeti.PDE.dirichletEnergy (u_seq m))) *
        Real.sqrt (TauCeti.PDE.dirichletEnergy (u - u_seq m))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m ↦ 2 * (Real.sqrt (TauCeti.PDE.dirichletEnergy u) +
          Real.sqrt (TauCeti.PDE.dirichletEnergy (u_seq m))) *
          Real.sqrt (TauCeti.PDE.dirichletEnergy (u - u_seq m))) atTop
          (𝓝 (2 * (Real.sqrt (TauCeti.PDE.dirichletEnergy u) +
            Real.sqrt (TauCeti.PDE.dirichletEnergy u)) * Real.sqrt 0)) :=
        ((tendsto_const_nhds.mul (tendsto_const_nhds.add
          ((Real.continuous_sqrt.tendsto _).comp hEn_tend))).mul
          ((Real.continuous_sqrt.tendsto 0).comp hEn_diff_tend))
      simpa using h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ dist_nonneg)
      (fun m ↦ dist_integral_norm_sq_mul_norm_unitaryFourier_le hΩ_bd u (u_seq m))
  have heq_seq : (fun m ↦ ∫ ξ : EuclideanSpace ℝ (Fin n),
      ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω (u_seq m)) ξ‖ ^ 2) =
      fun m ↦ TauCeti.PDE.dirichletEnergy (u_seq m) :=
    funext fun m ↦ (integral_norm_sq_mul_norm_unitaryFourier_sq_ofTestFunction Ω (φ m)).2
  rw [heq_seq] at hfour_tend
  exact le_of_eq (tendsto_nhds_unique hEn_tend hfour_tend)

end Papers.arxiv_2507_20330
