module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Lonardoni, F. Natali, "On the orbital
   stability of periodic snoidal waves for the $\phi^4$-equation", arXiv:2506.05547v4,
   https://arxiv.org/abs/2506.05547v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05547.LameSpectrum
public import Papers.arxiv_2506_05547.PeriodicWaves

import PaperLib.Analysis.Fourier.TorusMultiplier
import PaperLib.Analysis.ODE.Sturm
import Mathlib.Analysis.PSeries
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Schur Complement, Classical Realization, and Lamé Kernel for `arXiv:2506.05547`

This module formalizes the Schur complement identity (`\eqref{matrixop313}`), the classical
$C^1$ realization of $H^2_{\mathrm{per}}([0, L])$, snoidal profile identities, and the
one-dimensional kernel characterization $\ker(\mathcal{L}_1) = \mathrm{span}\{h'\}$ for
Section 3.2 (`\label{spectralKG}`, lines 632–653) of
`klein-gordon-cubic4.tex`.

## Main declarations

* `Papers.«arxiv-2506.05547».lameOpL1_add`, `lameOpL1_smul`: linearity of $\mathcal{L}_1$.
* `Papers.«arxiv-2506.05547».l2Inner_lameOpL_eq_lameOpL1_add_norm_sq`: Schur complement identity
  relating $\langle \mathcal{L}(p, q), (p, q) \rangle_{\mathbb{L}^2_{\mathrm{per}}}$ to
  $\langle \mathcal{L}_1^{(1 - c^2)} p, p \rangle_{L^2_{\mathrm{per}}} +
  \|q - c\partial_x p\|_{L^2_{\mathrm{per}}}^2$ (`\eqref{matrixop313}`).
* `Papers.«arxiv-2506.05547».sobolev1RealFun`, `perToL2_sobolev1RealFun`,
  `hasDerivAt_sobolev2RealFun`: continuous periodic realization of `HPer L 1` and `HPer L 2`.
* `Papers.«arxiv-2506.05547».snoidalOmega_pos`, `lameFun1_eq_snoidalWaveDerivProfile`,
  `snoidalWaveProfile_sq_eq`, `snoidalScale_eq_four_legendreK_div`: snoidal parameter identities.
* `Papers.«arxiv-2506.05547».ker_lameOpL1_eq_span`: $\ker(\mathcal{L}_1) = \mathrm{span}\{h'\}$.

## Source correspondence

* `klein-gordon-cubic4.tex`:
  * Section 3.2 (`\label{spectralKG}`, lines 632–653): `l2Inner_lameOpL_eq_lameOpL1_add_norm_sq`,
    `ker_lameOpL1_eq_span`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TauCeti.Real Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### 1. Operator Linearity and Schur Complement -/

private theorem potentialMulL2Per_add {L : ℝ} [Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) (u v : L2Per L) :
    potentialMulL2Per L h (u + v) = potentialMulL2Per L h u + potentialMulL2Per L h v := by
  apply PeriodicSobolev.ext; apply Lp.ext; rw [PeriodicSobolev.val_add]
  filter_upwards [coeFn_potentialMulL2Per h (u + v), coeFn_potentialMulL2Per h u,
    coeFn_potentialMulL2Per h v, Lp.coeFn_add u.val v.val,
    Lp.coeFn_add (potentialMulL2Per L h u).val (potentialMulL2Per L h v).val] with
    z h1 h2 h3 huv hp
  rw [h1, hp, Pi.add_apply, h2, h3, PeriodicSobolev.val_add, huv, Pi.add_apply]; ring
private theorem potentialMulL2Per_smul {L : ℝ} [Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) (r : ℝ) (u : L2Per L) :
    potentialMulL2Per L h (r • u) = r • potentialMulL2Per L h u := by
  apply PeriodicSobolev.ext; apply Lp.ext; rw [PeriodicSobolev.val_smul]
  filter_upwards [coeFn_potentialMulL2Per h (r • u), coeFn_potentialMulL2Per h u,
    Lp.coeFn_smul r u.val, Lp.coeFn_smul r (potentialMulL2Per L h u).val] with
    z h1 h2 hu hp
  rw [h1, hp, Pi.smul_apply, smul_eq_mul, h2, PeriodicSobolev.val_smul, hu, Pi.smul_apply,
    smul_eq_mul]; ring
/-- Additivity of `lameOpL1 L ω h`. -/
theorem lameOpL1_add {L ω : ℝ} [Fact (0 < L)] (h : C(UnitAddTorus (Fin 1), ℝ))
    (u v : HPer L 2) :
    lameOpL1 L ω h (u + v) = lameOpL1 L ω h u + lameOpL1 L ω h v := by
  have hlow : PeriodicSobolev.toLower (by omega : 0 ≤ 2) (u + v) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 2) u +
        PeriodicSobolev.toLower (by omega : 0 ≤ 2) v := PeriodicSobolev.ext (by simp)
  simp only [lameOpL1_apply, map_add, hlow, potentialMulL2Per_add, smul_add]; abel
/-- Scalar homogeneity of `lameOpL1 L ω h`. -/
theorem lameOpL1_smul {L ω : ℝ} [Fact (0 < L)] (h : C(UnitAddTorus (Fin 1), ℝ))
    (r : ℝ) (u : HPer L 2) :
    lameOpL1 L ω h (r • u) = r • lameOpL1 L ω h u := by
  have hlow : PeriodicSobolev.toLower (by omega : 0 ≤ 2) (r • u) =
      r • PeriodicSobolev.toLower (by omega : 0 ≤ 2) u := PeriodicSobolev.ext (by simp)
  simp only [lameOpL1_apply, map_smul, hlow, potentialMulL2Per_smul, smul_add, smul_sub,
    smul_comm (-ω) r]

/-- Schur complement quadratic-form identity for $\mathcal{L}$ (`\eqref{matrixop313}`):
$$\langle \mathcal{L}(p, q), (p, q) \rangle_{\mathbb{L}^2_{\mathrm{per}}} =
\langle \mathcal{L}_1^{(1 - c^2)} p, p \rangle_{L^2_{\mathrm{per}}} +
\|q - c\partial_x p\|_{L^2_{\mathrm{per}}}^2.$$ -/
theorem l2Inner_lameOpL_eq_lameOpL1_add_norm_sq {L : ℝ} [Fact (0 < L)] (c : ℝ)
    (h : C(UnitAddTorus (Fin 1), ℝ)) (pq : HPer L 2 × HPer L 1) :
    l2Inner L (lameOpL L c h pq).1 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1) +
      l2Inner L (lameOpL L c h pq).2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2) =
      l2Inner L (lameOpL1 L (1 - c ^ 2) h pq.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1) +
      ‖PeriodicSobolev.toL2 pq.2 - c • PeriodicSobolev.toL2 (dxCLM L 1 pq.1)‖ ^ 2 := by
  have hdx_eq : PeriodicSobolev.toL2 (dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1)) =
      PeriodicSobolev.toL2 (dxCLM L 1 pq.1) := by
    simp only [PeriodicSobolev.toL2_apply]
    refine eq_of_torusCoeff_eq_periodic Fact.out (fun n ↦ ?_) (fun n ↦ ?_)
    · simp only [torusCosCoeff_dxCLM, PeriodicSobolev.val_toLower]
    · simp only [torusSinCoeff_dxCLM, PeriodicSobolev.val_toLower]
  have hskew := inner_toL2_dxCLM_skew pq.2 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1)
  rw [PeriodicSobolev.toL2_toLower, hdx_eq] at hskew
  simp only [PeriodicSobolev.toL2_apply] at hdx_eq hskew
  have hfirst : l2Inner L (lameOpL L c h pq).1 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1) =
      l2Inner L (lameOpL1 L 1 h pq.1) (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1) -
        c * ⟪PeriodicSobolev.toL2 pq.2, PeriodicSobolev.toL2 (dxCLM L 1 pq.1)⟫_ℝ := by
    simp only [lameOpL_apply, l2Inner_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.val_add,
      PeriodicSobolev.val_smul, PeriodicSobolev.val_toLower, inner_add_left, inner_smul_left,
      RCLike.conj_to_real]
    rw [hskew]
    ring
  have hsecond : l2Inner L (lameOpL L c h pq).2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2) =
      -c * ⟪PeriodicSobolev.toL2 (dxCLM L 1 pq.1), PeriodicSobolev.toL2 pq.2⟫_ℝ +
        ‖PeriodicSobolev.toL2 pq.2‖ ^ 2 := by
    simp only [lameOpL_apply, l2Inner_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.val_add,
      PeriodicSobolev.val_smul, PeriodicSobolev.val_toLower, inner_add_left, inner_smul_left,
      RCLike.conj_to_real]
    rw [hdx_eq, real_inner_self_eq_norm_sq]
  have hnorm_sq : ‖PeriodicSobolev.toL2 pq.2 - c • PeriodicSobolev.toL2 (dxCLM L 1 pq.1)‖ ^ 2 =
      ‖PeriodicSobolev.toL2 pq.2‖ ^ 2 -
        2 * c * ⟪PeriodicSobolev.toL2 pq.2, PeriodicSobolev.toL2 (dxCLM L 1 pq.1)⟫_ℝ +
        c ^ 2 * ‖PeriodicSobolev.toL2 (dxCLM L 1 pq.1)‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hq1 := l2Inner_lameOpL1_eq_grad_add_potential (1 : ℝ) h pq.1
  have hqω := l2Inner_lameOpL1_eq_grad_add_potential (1 - c ^ 2) h pq.1
  rw [hfirst, hsecond, hq1, hqω, hnorm_sq, real_inner_comm]
  ring

/-! ### 2. Classical $C^1$ Realization of `HPer L 2` and Periodic $L^2$ Helpers -/

/-- Embed a continuous $L$-periodic real function into `L2Per L`. -/
def perToL2 {L : ℝ} [hL : Fact (0 < L)] {f : ℝ → ℝ}
    (hf : Function.Periodic f L) (hfc : Continuous f) : L2Per L :=
  ⟨(memLp_periodicBoxMeasure (L := L) (continuous_periodicLiftTorus hfc hf)).toLp
      (periodicLiftTorus L f),
    memPeriodicSobolev_zero_order hL.out _⟩

/-- $L^2_{\mathrm{per}}([0, L])$ inner product of `perToL2` representatives as an interval
integral over $[a, a + L]$. -/
theorem l2Inner_perToL2_eq_intervalIntegral {L : ℝ} [hL : Fact (0 < L)]
    {f g : ℝ → ℝ} (hf : Function.Periodic f L) (hfc : Continuous f)
    (hg : Function.Periodic g L) (hgc : Continuous g) (a : ℝ) :
    l2Inner L (perToL2 hf hfc) (perToL2 hg hgc) = ∫ x in a..(a + L), f x * g x := by
  rw [l2Inner_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, L2.inner_def]
  have hprod_per : Function.Periodic (fun x ↦ f x * g x) L := fun x ↦ by
    dsimp only; rw [hf x, hg x]
  have hprod_cont : Continuous (fun x ↦ f x * g x) := hfc.mul hgc
  have hae : (fun z : UnitAddTorus (Fin 1) ↦
      ⟪(perToL2 hf hfc).val z, (perToL2 hg hgc).val z⟫_ℝ) =ᵐ[periodicBoxMeasure 1 L]
      periodicLiftTorus L (fun x ↦ f x * g x) := by
    filter_upwards [(memLp_periodicBoxMeasure (L := L)
        (continuous_periodicLiftTorus hfc hf)).coeFn_toLp,
      (memLp_periodicBoxMeasure (L := L)
        (continuous_periodicLiftTorus hgc hg)).coeFn_toLp] with z hz1 hz2
    simp only [RCLike.inner_apply, conj_trivial]
    change ((memLp_periodicBoxMeasure (L := L)
        (continuous_periodicLiftTorus hgc hg)).toLp (periodicLiftTorus L g) :
        UnitAddTorus (Fin 1) → ℝ) z *
      ((memLp_periodicBoxMeasure (L := L)
        (continuous_periodicLiftTorus hfc hf)).toLp (periodicLiftTorus L f) :
        UnitAddTorus (Fin 1) → ℝ) z = _
    rw [hz1, hz2]
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z 0)
    have hz_eq : z = fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle) := by
      ext i; rw [Subsingleton.elim i 0, ← hr]; congr 1; field_simp [hL.out.ne']
    rw [hz_eq, periodicLiftTorus_apply hL.out hf, periodicLiftTorus_apply hL.out hg,
      periodicLiftTorus_apply hL.out hprod_per]
    ring
  rw [integral_congr_ae hae, integral_periodicLiftTorus_eq hL.out hprod_cont]
  have h1 : ∫ x in a..(a + L), f x * g x = ∫ x in L..(L + L), f x * g x :=
    hprod_per.intervalIntegral_add_eq a L
  have h2 : ∫ x in (0 : ℝ)..L, f x * g x = ∫ x in L..(L + L), f x * g x := by
    simpa only [zero_add] using hprod_per.intervalIntegral_add_eq 0 L
  exact h2.trans h1.symm

private theorem continuous_periodic_eq_of_perToL2_eq {L : ℝ} [hL : Fact (0 < L)]
    {f g : ℝ → ℝ} (hf : Function.Periodic f L) (hfc : Continuous f)
    (hg : Function.Periodic g L) (hgc : Continuous g)
    (heq : perToL2 hf hfc = perToL2 hg hgc) (x : ℝ) :
    f x = g x := by
  have hae1 := (ae_periodicBoxMeasure_iff hL.out).1
    (memLp_periodicBoxMeasure (L := L) (continuous_periodicLiftTorus hfc hf)).coeFn_toLp
  have hae2 := (ae_periodicBoxMeasure_iff hL.out).1
    (memLp_periodicBoxMeasure (L := L) (continuous_periodicLiftTorus hgc hg)).coeFn_toLp
  have hval : ((perToL2 hf hfc).val : UnitAddTorus (Fin 1) → ℝ) =
      (perToL2 hg hgc).val :=
    congrArg (fun u : L2Per L ↦ (u.val : UnitAddTorus (Fin 1) → ℝ)) heq
  dsimp only [perToL2] at hval
  have hae_lift : periodicLiftTorus L f =ᵐ[volume] periodicLiftTorus L g := by
    filter_upwards [hae1, hae2] with z hz1 hz2
    rw [← hz1, ← hz2, hval]
  have hlift_eq := (Continuous.ae_eq_iff_eq (μ := volume)
    (continuous_periodicLiftTorus hfc hf) (continuous_periodicLiftTorus hgc hg)).1 hae_lift
  have hpt := congrFun hlift_eq (fun _ : Fin 1 ↦ ((x / L : ℝ) : UnitAddCircle))
  rwa [periodicLiftTorus_apply hL.out hf, periodicLiftTorus_apply hL.out hg] at hpt

private theorem perToL2_eq_of_pointwise {L : ℝ} [hL : Fact (0 < L)]
    {f g : ℝ → ℝ} (hf : Function.Periodic f L) (hfc : Continuous f)
    (hg : Function.Periodic g L) (hgc : Continuous g)
    (hfg : ∀ x : ℝ, f x = g x) :
    perToL2 hf hfc = perToL2 hg hgc := by
  apply PeriodicSobolev.ext; apply Lp.ext
  filter_upwards [(memLp_periodicBoxMeasure (L := L)
      (continuous_periodicLiftTorus hfc hf)).coeFn_toLp,
    (memLp_periodicBoxMeasure (L := L)
      (continuous_periodicLiftTorus hgc hg)).coeFn_toLp] with z hz1 hz2
  change ((memLp_periodicBoxMeasure (L := L)
      (continuous_periodicLiftTorus hfc hf)).toLp (periodicLiftTorus L f) :
      UnitAddTorus (Fin 1) → ℝ) z =
    ((memLp_periodicBoxMeasure (L := L)
      (continuous_periodicLiftTorus hgc hg)).toLp (periodicLiftTorus L g) :
      UnitAddTorus (Fin 1) → ℝ) z
  rw [hz1, hz2]
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z 0)
  have hz_eq : z = fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle) := by
    ext i; rw [Subsingleton.elim i 0, ← hr]; congr 1; field_simp [hL.out.ne']
  rw [hz_eq, periodicLiftTorus_apply hL.out hf, periodicLiftTorus_apply hL.out hg, hfg]

private theorem torusCoeff_perToL2_eq {L : ℝ} [hL : Fact (0 < L)]
    {f : ℝ → ℝ} (hf : Function.Periodic f L) (hfc : Continuous f) (k : Fin 1 → ℤ) :
    torusCosCoeff (perToL2 hf hfc).val k =
      L⁻¹ * ∫ x in (0 : ℝ)..L, f x * Real.cos (2 * Real.pi * (k 0 : ℝ) * (x / L)) ∧
    torusSinCoeff (perToL2 hf hfc).val k =
      L⁻¹ * ∫ x in (0 : ℝ)..L, f x * (-Real.sin (2 * Real.pi * (k 0 : ℝ) * (x / L))) := by
  have hcos_per : Function.Periodic (fun x ↦ Real.cos (2 * Real.pi * (k 0 : ℝ) * (x / L))) L := by
    intro x; dsimp only
    rw [show (x + L) / L = x / L + 1 by field_simp [hL.out.ne'],
      show 2 * Real.pi * (k 0 : ℝ) * (x / L + 1) =
        2 * Real.pi * (k 0 : ℝ) * (x / L) + (k 0 : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  have hsin_per :
      Function.Periodic (fun x ↦ -Real.sin (2 * Real.pi * (k 0 : ℝ) * (x / L))) L := by
    intro x; dsimp only
    rw [show (x + L) / L = x / L + 1 by field_simp [hL.out.ne'],
      show 2 * Real.pi * (k 0 : ℝ) * (x / L + 1) =
        2 * Real.pi * (k 0 : ℝ) * (x / L) + (k 0 : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]
  have hfourier_lift (z : UnitAddTorus (Fin 1)) :
      periodicLiftTorus L (fun x ↦ Real.cos (2 * Real.pi * (k 0 : ℝ) * (x / L))) z =
        (mFourier (-k) z).re ∧
      periodicLiftTorus L (fun x ↦ -Real.sin (2 * Real.pi * (k 0 : ℝ) * (x / L))) z =
        (mFourier (-k) z).im := by
    obtain ⟨t, ht⟩ := Quotient.exists_rep (z 0)
    have hz_eq : z = fun _ : Fin 1 ↦ (t : UnitAddCircle) := by
      ext i; rw [Subsingleton.elim i 0]; exact ht.symm
    have harg1 : (fun _ : Fin 1 ↦ (t : UnitAddCircle)) =
        fun _ : Fin 1 ↦ (((L * t) / L : ℝ) : UnitAddCircle) := by
      ext i; congr 1; field_simp [hL.out.ne']
    have hdiv : L * t / L = t := by field_simp [hL.out.ne']
    rw [hz_eq, harg1, periodicLiftTorus_apply hL.out hcos_per,
      periodicLiftTorus_apply hL.out hsin_per, hdiv, TauCeti.UnitAddTorus.mFourier_coe_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.neg_apply]
    have harg2 : 2 * ↑Real.pi * Complex.I * (↑(-k 0) * ↑t) =
        ↑(-(2 * Real.pi * (k 0 : ℝ) * t)) * Complex.I := by push_cast; ring
    rw [harg2, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Real.cos_neg, Real.sin_neg]
    exact ⟨by ring, by ring⟩
  have hcos_lift : periodicLiftTorus L (fun x ↦ Real.cos (2 * Real.pi * (k 0 : ℝ) * (x / L))) =
      fun z ↦ (mFourier (-k) z).re := funext fun z ↦ (hfourier_lift z).1
  have hsin_lift : periodicLiftTorus L (fun x ↦ -Real.sin (2 * Real.pi * (k 0 : ℝ) * (x / L))) =
      fun z ↦ (mFourier (-k) z).im := funext fun z ↦ (hfourier_lift z).2
  constructor
  · have h1 := l2Inner_perToL2_eq_intervalIntegral hf hfc hcos_per (by fun_prop) 0
    rw [zero_add, l2Inner_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply,
      L2.inner_def, integral_periodicBoxMeasure_real hL.out.le, pow_one] at h1
    have hae_cos : ((perToL2 hcos_per (by fun_prop)).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
        fun z ↦ (mFourier (-k) z).re := by
      rw [← hcos_lift]
      exact (ae_periodicBoxMeasure_iff hL.out).1
        (memLp_periodicBoxMeasure (L := L)
          (continuous_periodicLiftTorus (by fun_prop) hcos_per)).coeFn_toLp
    have hint_eq : (∫ z : UnitAddTorus (Fin 1),
        ⟪(perToL2 hf hfc).val z, (perToL2 hcos_per (by fun_prop)).val z⟫_ℝ) =
        torusCosCoeff (perToL2 hf hfc).val k := by
      rw [torusCosCoeff_def]
      refine integral_congr_ae ?_
      filter_upwards [hae_cos] with z hz
      simp only [RCLike.inner_apply, conj_trivial, hz, smul_eq_mul]
    rw [hint_eq] at h1
    rw [← h1, inv_mul_cancel_left₀ hL.out.ne']
  · have h1 := l2Inner_perToL2_eq_intervalIntegral hf hfc hsin_per (by fun_prop) 0
    rw [zero_add, l2Inner_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply,
      L2.inner_def, integral_periodicBoxMeasure_real hL.out.le, pow_one] at h1
    have hae_sin : ((perToL2 hsin_per (by fun_prop)).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
        fun z ↦ (mFourier (-k) z).im := by
      rw [← hsin_lift]
      exact (ae_periodicBoxMeasure_iff hL.out).1
        (memLp_periodicBoxMeasure (L := L)
          (continuous_periodicLiftTorus (by fun_prop) hsin_per)).coeFn_toLp
    have hint_eq : (∫ z : UnitAddTorus (Fin 1),
        ⟪(perToL2 hf hfc).val z, (perToL2 hsin_per (by fun_prop)).val z⟫_ℝ) =
        torusSinCoeff (perToL2 hf hfc).val k := by
      rw [torusSinCoeff_def]
      refine integral_congr_ae ?_
      filter_upwards [hae_sin] with z hz
      simp only [RCLike.inner_apply, conj_trivial, hz, smul_eq_mul]
    rw [hint_eq] at h1
    rw [← h1, inv_mul_cancel_left₀ hL.out.ne']

private theorem torusCoeff_deriv_perToL2 {L : ℝ} [hL : Fact (0 < L)]
    {f f' : ℝ → ℝ} (hf : Function.Periodic f L) (hfc : Continuous f)
    (hf' : Function.Periodic f' L) (hf'c : Continuous f')
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x) (k : Fin 1 → ℤ) :
    torusCosCoeff (perToL2 hf' hf'c).val k =
      -(2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff (perToL2 hf hfc).val k ∧
    torusSinCoeff (perToL2 hf' hf'c).val k =
      (2 * Real.pi * (k 0 : ℝ) / L) * torusCosCoeff (perToL2 hf hfc).val k := by
  rw [(torusCoeff_perToL2_eq hf' hf'c k).1, (torusCoeff_perToL2_eq hf' hf'c k).2,
    (torusCoeff_perToL2_eq hf hfc k).1, (torusCoeff_perToL2_eq hf hfc k).2]
  set ω_k : ℝ := 2 * Real.pi * (k 0 : ℝ) / L
  have hfL : f L = f 0 := by simpa using hf 0
  have harg_eq : ∀ x : ℝ, 2 * Real.pi * (k 0 : ℝ) * (x / L) = ω_k * x := fun x ↦ by
    dsimp [ω_k]; ring
  simp only [harg_eq]
  constructor
  · have hv : ∀ x ∈ uIcc (0 : ℝ) L,
        HasDerivAt (fun s ↦ Real.cos (ω_k * s)) (-Real.sin (ω_k * x) * ω_k) x := fun x _ ↦
      (Real.hasDerivAt_cos (ω_k * x)).comp x (by simpa using (hasDerivAt_id x).const_mul ω_k)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ hderiv x) hv (hf'c.intervalIntegrable 0 L)
      ((by fun_prop : Continuous fun x ↦ -Real.sin (ω_k * x) * ω_k).intervalIntegrable 0 L)
    have hcosL : Real.cos (ω_k * L) = Real.cos (ω_k * 0) := by
      dsimp [ω_k]; rw [show 2 * Real.pi * (k 0 : ℝ) / L * L = (k 0 : ℝ) * (2 * Real.pi) by
        field_simp [hL.out.ne'], mul_zero, Real.cos_zero, Real.cos_int_mul_two_pi]
    have hcongr3 : (∫ x in (0 : ℝ)..L, f x * (-Real.sin (ω_k * x) * ω_k)) =
        ω_k * ∫ x in (0 : ℝ)..L, f x * (-Real.sin (ω_k * x)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hfL, hcosL, sub_self, hcongr3] at hibp
    have hmul : (∫ x in (0 : ℝ)..L, f' x * Real.cos (ω_k * x)) =
        -ω_k * ∫ x in (0 : ℝ)..L, f x * (-Real.sin (ω_k * x)) := by linarith
    rw [hmul]; ring
  · have hv : ∀ x ∈ uIcc (0 : ℝ) L,
        HasDerivAt (fun s ↦ Real.sin (ω_k * s)) (Real.cos (ω_k * x) * ω_k) x := fun x _ ↦
      (Real.hasDerivAt_sin (ω_k * x)).comp x (by simpa using (hasDerivAt_id x).const_mul ω_k)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ hderiv x) hv (hf'c.intervalIntegrable 0 L)
      ((by fun_prop : Continuous fun x ↦ Real.cos (ω_k * x) * ω_k).intervalIntegrable 0 L)
    have hsinL : Real.sin (ω_k * L) = Real.sin (ω_k * 0) := by
      dsimp [ω_k]; rw [show 2 * Real.pi * (k 0 : ℝ) / L * L = ((2 * k 0 : ℤ) : ℝ) * Real.pi by
        push_cast; field_simp [hL.out.ne'], mul_zero, Real.sin_zero, Real.sin_int_mul_pi]
    have hcongr1 : (∫ x in (0 : ℝ)..L, f' x * (-Real.sin (ω_k * x))) =
        -(∫ x in (0 : ℝ)..L, f' x * Real.sin (ω_k * x)) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun x _ ↦ by ring
    have hcongr3 : (∫ x in (0 : ℝ)..L, f x * (Real.cos (ω_k * x) * ω_k)) =
        ω_k * ∫ x in (0 : ℝ)..L, f x * Real.cos (ω_k * x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hfL, hsinL, sub_self, hcongr3] at hibp
    rw [hcongr1]; have hmul : (∫ x in (0 : ℝ)..L, f' x * Real.sin (ω_k * x)) =
        -ω_k * ∫ x in (0 : ℝ)..L, f x * Real.cos (ω_k * x) := by linarith
    rw [hmul]; ring

private theorem summable_inv_one_add_periodicFreqSq_one {L : ℝ} (hL : 0 < L) :
    Summable fun k : Fin 1 → ℤ ↦ (1 + periodicFreqSq L k)⁻¹ := by
  have hind : Summable fun k : Fin 1 → ℤ ↦ if k = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {(0 : Fin 1 → ℤ)}) fun k hk ↦
      ite_eq_right (Finset.notMem_singleton.1 hk)
  have hdom : Summable fun k : Fin 1 → ℤ ↦
      (if k = 0 then (1 : ℝ) else 0) + ((2 * Real.pi / L) ^ 2)⁻¹ * ‖k‖ ^ (-2 : ℝ) :=
    hind.add ((TauCeti.summable_pi_int_norm_rpow (d := Fin 1) (-2) (by norm_num)).mul_left _)
  refine Summable.of_nonneg_of_le
    (fun k ↦ inv_nonneg.2 (by linarith [periodicFreqSq_nonneg L k]))
    (fun k ↦ ?_) hdom
  by_cases hk : k = 0
  · subst hk
    simp only [periodicFreqSq_zero, add_zero, inv_one, ↓reduceIte, norm_zero]
    rw [Real.zero_rpow (by norm_num), mul_zero, add_zero]
  · have hpos : 0 < (2 * Real.pi / L) ^ 2 * ‖k‖ ^ 2 :=
      mul_pos (sq_pos_of_pos (div_pos (by positivity) hL)) (sq_pos_of_pos (norm_pos_iff.2 hk))
    have hle : (2 * Real.pi / L) ^ 2 * ‖k‖ ^ 2 ≤ 1 + periodicFreqSq L k := by
      linarith [two_pi_div_sq_mul_norm_sq_le_periodicFreqSq (d := 1) L k]
    have hinv := inv_anti₀ hpos hle
    have hrpow : ‖k‖ ^ (-2 : ℝ) = (‖k‖ ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (norm_nonneg k), Real.rpow_natCast]
    simp only [hk, ↓reduceIte, zero_add]
    rw [hrpow, ← mul_inv]
    exact hinv

private theorem summable_abs_coeffs_of_one {L : ℝ} [hL : Fact (0 < L)] (u : HPer L 1) :
    Summable fun k : Fin 1 → ℤ ↦ |torusCosCoeff u.val k| + |torusSinCoeff u.val k| := by
  have hu := (memPeriodicSobolev_iff L 1 u.val).1 u.mem
  have hinv := summable_inv_one_add_periodicFreqSq_one hL.out
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hu.add hinv)
  have hw_pos : 0 < 1 + periodicFreqSq L k := by linarith [periodicFreqSq_nonneg L k]
  set w := 1 + periodicFreqSq L k
  set a := |torusCosCoeff u.val k|
  set b := |torusSinCoeff u.val k|
  have h1 : 2 * a ≤ w * a ^ 2 + w⁻¹ := by
    have hsq : 0 ≤ (Real.sqrt w * a - (Real.sqrt w)⁻¹) ^ 2 := sq_nonneg _
    have hwsq : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw_pos.le
    have hinvsq : ((Real.sqrt w)⁻¹) ^ 2 = w⁻¹ := by rw [inv_pow, hwsq]
    have hcancel : Real.sqrt w * a * (Real.sqrt w)⁻¹ = a := by
      rw [mul_comm (Real.sqrt w) a, mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 hw_pos),
        mul_one]
    nlinarith
  have h2 : 2 * b ≤ w * b ^ 2 + w⁻¹ := by
    have hsq : 0 ≤ (Real.sqrt w * b - (Real.sqrt w)⁻¹) ^ 2 := sq_nonneg _
    have hwsq : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw_pos.le
    have hinvsq : ((Real.sqrt w)⁻¹) ^ 2 = w⁻¹ := by rw [inv_pow, hwsq]
    have hcancel : Real.sqrt w * b * (Real.sqrt w)⁻¹ = b := by
      rw [mul_comm (Real.sqrt w) b, mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 hw_pos),
        mul_one]
    nlinarith
  have ha2 : a ^ 2 = torusCosCoeff u.val k ^ 2 := sq_abs _
  have hb2 : b ^ 2 = torusSinCoeff u.val k ^ 2 := sq_abs _
  simp only [pow_one] at hu
  nlinarith

private theorem torusCoeff_realMode_one (c s : ℝ) (k n : Fin 1 → ℤ) :
    let f : UnitAddTorus (Fin 1) → ℝ := fun x ↦ c * (mFourier k x).re - s * (mFourier k x).im
    torusCosCoeff f n =
      (if n = k then c / 2 + (if k = 0 then c / 2 else 0) else if n = -k then c / 2 else 0) ∧
    torusSinCoeff f n =
      (if n = k then (if k = 0 then 0 else s / 2) else if n = -k then -s / 2 else 0) := by
  intro f
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hsplit (x : UnitAddTorus (Fin 1)) :
      ((f x : ℝ) : ℂ) = (((c : ℂ) + (s : ℂ) * I) * mFourier k x +
        ((c : ℂ) - (s : ℂ) * I) * mFourier (-k) x) / 2 := by
    have hre : (mFourier (-k) x).re = (mFourier k x).re := by rw [mFourier_neg]; simp
    have him : (mFourier (-k) x).im = -(mFourier k x).im := by rw [mFourier_neg]; simp
    apply Complex.ext
    · change c * (mFourier k x).re - s * (mFourier k x).im = _
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re, hre, him]
    · simp [Complex.mul_im, Complex.add_im, Complex.sub_im, hre, him]; ring
  have hint : Integrable (fun x : UnitAddTorus (Fin 1) ↦ mFourier (-n) x * ((f x : ℝ) : ℂ)) :=
    ((mFourier (-n)).continuous.mul
      (Complex.continuous_ofReal.comp hf_cont)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpair : ∫ x : UnitAddTorus (Fin 1), mFourier (-n) x * ((f x : ℝ) : ℂ) =
      (((c : ℂ) + (s : ℂ) * I) * (if n = k then (1 : ℂ) else 0) +
        ((c : ℂ) - (s : ℂ) * I) * (if n = -k then (1 : ℂ) else 0)) / 2 := by
    have hfun : (fun x : UnitAddTorus (Fin 1) ↦ mFourier (-n) x * ((f x : ℝ) : ℂ)) =
        fun x ↦ ((((c : ℂ) + (s : ℂ) * I) * mFourier (-n + k) x) +
          (((c : ℂ) - (s : ℂ) * I) * mFourier (-n + -k) x)) / 2 := by
      funext x; rw [hsplit x, mFourier_add, mFourier_add]; ring
    have h1 : (-n + k = 0) ↔ n = k := ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩
    have h2 : (-n + -k = 0) ↔ n = -k := ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩
    have hint1 : Integrable (fun x : UnitAddTorus (Fin 1) ↦
        ((c : ℂ) + (s : ℂ) * I) * mFourier (-n + k) x) :=
      (continuous_const.mul (mFourier (-n + k)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hint2 : Integrable (fun x : UnitAddTorus (Fin 1) ↦
        ((c : ℂ) - (s : ℂ) * I) * mFourier (-n + -k) x) :=
      (continuous_const.mul (mFourier (-n + -k)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [hfun, integral_div, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
      TauCeti.UnitAddTorus.integral_mFourier, TauCeti.UnitAddTorus.integral_mFourier,
      if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  have hcos_re : torusCosCoeff f n =
      (∫ x : UnitAddTorus (Fin 1), mFourier (-n) x * ((f x : ℝ) : ℂ)).re := by
    rw [torusCosCoeff_def, show (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)).re =
        Complex.reCLM (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.mul_re])
  have hsin_im : torusSinCoeff f n =
      (∫ x : UnitAddTorus (Fin 1), mFourier (-n) x * ((f x : ℝ) : ℂ)).im := by
    rw [torusSinCoeff_def, show (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)).im =
        Complex.imCLM (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)) from rfl,
      ← Complex.imCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.mul_im])
  have hneq (m : Fin 1 → ℤ) (hm : m ≠ 0) : m ≠ -m := by
    intro h; apply hm
    have h0 : m 0 = 0 := by have hc := congrFun h 0; simp only [Pi.neg_apply] at hc; omega
    ext i; rw [Subsingleton.elim i 0]; exact h0
  constructor
  · rw [hcos_re, hpair]
    by_cases hnk : n = k
    · subst hnk; by_cases hk0 : n = 0 <;> [subst hk0; skip] <;> simp [*]
    · by_cases hnnk : n = -k <;> [subst hnnk; skip] <;> simp [*]
  · rw [hsin_im, hpair]
    by_cases hnk : n = k
    · subst hnk; by_cases hk0 : n = 0 <;> [subst hk0; skip] <;> simp [*]
    · by_cases hnnk : n = -k <;> [subst hnnk; skip] <;> simp [*]

private noncomputable def sobolev1CMap {L : ℝ} (u : HPer L 1) :
    C(UnitAddTorus (Fin 1), ℝ) :=
  let term : (Fin 1 → ℤ) → C(UnitAddTorus (Fin 1), ℝ) := fun k ↦
    ⟨fun x ↦ torusCosCoeff u.val k * (mFourier k x).re -
      torusSinCoeff u.val k * (mFourier k x).im, by fun_prop⟩
  ∑' k : Fin 1 → ℤ, term k

private theorem norm_mFourier_pt (k : Fin 1 → ℤ) (x : UnitAddTorus (Fin 1)) :
    ‖mFourier k x‖ = 1 := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x 0)
  have hx : x = fun _ : Fin 1 ↦ (t : UnitAddCircle) := by
    ext i; rw [Subsingleton.elim i 0, ← ht]
  rw [hx, TauCeti.UnitAddTorus.mFourier_coe_apply,
    show 2 * ↑Real.pi * Complex.I * ∑ i : Fin 1, (k i : ℂ) * (t : ℂ) =
      ↑(2 * Real.pi * ∑ i : Fin 1, (k i : ℝ) * t) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem l2Per_sobolev1CMap_eq {L : ℝ} [hL : Fact (0 < L)] (u : HPer L 1) :
    (⟨(memLp_periodicBoxMeasure (L := L) (sobolev1CMap u).continuous).toLp (sobolev1CMap u),
      memPeriodicSobolev_zero_order hL.out _⟩ : L2Per L) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 1) u := by
  let term : (Fin 1 → ℤ) → C(UnitAddTorus (Fin 1), ℝ) := fun k ↦
    ⟨fun x ↦ torusCosCoeff u.val k * (mFourier k x).re -
      torusSinCoeff u.val k * (mFourier k x).im, by fun_prop⟩
  have hterm_norm (k : Fin 1 → ℤ) :
      ‖term k‖ ≤ |torusCosCoeff u.val k| + |torusSinCoeff u.val k| := by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro x
    change |torusCosCoeff u.val k * (mFourier k x).re -
      torusSinCoeff u.val k * (mFourier k x).im| ≤ _
    have hre : |(mFourier k x).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_pt k x)
    have him : |(mFourier k x).im| ≤ 1 :=
      (Complex.abs_im_le_norm _).trans_eq (norm_mFourier_pt k x)
    calc |torusCosCoeff u.val k * (mFourier k x).re - torusSinCoeff u.val k * (mFourier k x).im|
        ≤ |torusCosCoeff u.val k| * |(mFourier k x).re| +
            |torusSinCoeff u.val k| * |(mFourier k x).im| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ |torusCosCoeff u.val k| * 1 + |torusSinCoeff u.val k| * 1 := by gcongr
      _ = _ := by ring
  have hterm_sum : Summable term :=
    Summable.of_norm_bounded (summable_abs_coeffs_of_one u) hterm_norm
  have hcoeff_cont (w : UnitAddTorus (Fin 1) → ℝ) (hw : Continuous w) (hwb : ∀ x, |w x| ≤ 1) :
      Continuous fun f : C(UnitAddTorus (Fin 1), ℝ) ↦
        ∫ x : UnitAddTorus (Fin 1), w x • f x := by
    let φ : C(UnitAddTorus (Fin 1), ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ ∫ x, w x • f x
        map_add' := fun f g ↦ by
          simp only [ContinuousMap.coe_add, Pi.add_apply, smul_add]
          exact integral_add
            ((hw.smul f.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
            ((hw.smul g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
        map_smul' := fun c f ↦ by
          simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_comm _ c, integral_smul,
            RingHom.id_apply] }
    exact (φ.mkContinuous 1 fun f ↦ by
      rw [one_mul]
      calc ‖∫ x, w x • f x‖ ≤ ∫ x, ‖w x • f x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _x : UnitAddTorus (Fin 1), ‖f‖ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun x ↦ by
              change ‖w x • f x‖ ≤ ‖f‖; rw [norm_smul, Real.norm_eq_abs]
              calc |w x| * ‖f x‖ ≤ 1 * ‖f‖ :=
                mul_le_mul (hwb x) (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _) zero_le_one
                _ = ‖f‖ := one_mul _)
        _ = ‖f‖ := by simp).continuous
  apply PeriodicSobolev.ext
  rw [PeriodicSobolev.val_toLower]
  symm
  refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1
      (memLp_periodicBoxMeasure (L := L) (sobolev1CMap u).continuous).coeFn_toLp)]
    let φ : C(UnitAddTorus (Fin 1), ℝ) →+ ℝ :=
      ⟨⟨fun f ↦ torusCosCoeff (f : UnitAddTorus (Fin 1) → ℝ) n, by simp [torusCosCoeff_def]⟩,
        fun f g ↦ torusCosCoeff_add
          (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) n⟩
    have hφ_cont : Continuous φ := by
      convert hcoeff_cont (fun x ↦ (mFourier (-n) x).re) (by fun_prop) fun x ↦
        (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_pt _ x) using 1
      funext f; exact torusCosCoeff_def (f : UnitAddTorus (Fin 1) → ℝ) n
    have hhs : HasSum (fun k ↦ φ (term k))
        (torusCosCoeff ((sobolev1CMap u : C(UnitAddTorus (Fin 1), ℝ)) :
          UnitAddTorus (Fin 1) → ℝ) n) :=
      hterm_sum.hasSum.map φ hφ_cont
    symm; rw [← hhs.tsum_eq, tsum_eq_sum (s := {n, -n}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      change torusCosCoeff (fun x ↦ torusCosCoeff u.val k * (mFourier k x).re -
        torusSinCoeff u.val k * (mFourier k x).im) n = 0
      rw [(torusCoeff_realMode_one (torusCosCoeff u.val k) (torusSinCoeff u.val k) k n).1]
      simp [Ne.symm hk.1, show n ≠ -k from fun h ↦ hk.2 (by rw [h, neg_neg])]]
    by_cases hn0 : n = 0
    · subst hn0; rw [show ({(0 : Fin 1 → ℤ), -0} : Finset (Fin 1 → ℤ)) = {0} by simp,
        Finset.sum_singleton]
      change torusCosCoeff (fun x ↦ torusCosCoeff u.val 0 * (mFourier 0 x).re -
        torusSinCoeff u.val 0 * (mFourier 0 x).im) 0 = _
      rw [(torusCoeff_realMode_one _ _ 0 0).1]; simp
    · have hne : n ≠ -n := fun h ↦ hn0 (by
        have h0 : n 0 = 0 := by have hc := congrFun h 0; simp only [Pi.neg_apply] at hc; omega
        ext i; rw [Subsingleton.elim i 0]; exact h0)
      rw [Finset.sum_pair hne]
      change torusCosCoeff (fun x ↦ torusCosCoeff u.val n * (mFourier n x).re -
          torusSinCoeff u.val n * (mFourier n x).im) n +
        torusCosCoeff (fun x ↦ torusCosCoeff u.val (-n) * (mFourier (-n) x).re -
          torusSinCoeff u.val (-n) * (mFourier (-n) x).im) n = _
      rw [(torusCoeff_realMode_one _ _ n n).1, (torusCoeff_realMode_one _ _ (-n) n).1]
      simp [hn0, hne, torusCosCoeff_neg]
  · rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1
      (memLp_periodicBoxMeasure (L := L) (sobolev1CMap u).continuous).coeFn_toLp)]
    let φ : C(UnitAddTorus (Fin 1), ℝ) →+ ℝ :=
      ⟨⟨fun f ↦ torusSinCoeff (f : UnitAddTorus (Fin 1) → ℝ) n, by simp [torusSinCoeff_def]⟩,
        fun f g ↦ torusSinCoeff_add
          (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) n⟩
    have hφ_cont : Continuous φ := by
      convert hcoeff_cont (fun x ↦ (mFourier (-n) x).im) (by fun_prop) fun x ↦
        (Complex.abs_im_le_norm _).trans_eq (norm_mFourier_pt _ x) using 1
      funext f; exact torusSinCoeff_def (f : UnitAddTorus (Fin 1) → ℝ) n
    have hhs : HasSum (fun k ↦ φ (term k))
        (torusSinCoeff ((sobolev1CMap u : C(UnitAddTorus (Fin 1), ℝ)) :
          UnitAddTorus (Fin 1) → ℝ) n) :=
      hterm_sum.hasSum.map φ hφ_cont
    symm; rw [← hhs.tsum_eq, tsum_eq_sum (s := {n, -n}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      change torusSinCoeff (fun x ↦ torusCosCoeff u.val k * (mFourier k x).re -
        torusSinCoeff u.val k * (mFourier k x).im) n = 0
      rw [(torusCoeff_realMode_one (torusCosCoeff u.val k) (torusSinCoeff u.val k) k n).2]
      simp [Ne.symm hk.1, show n ≠ -k from fun h ↦ hk.2 (by rw [h, neg_neg])]]
    by_cases hn0 : n = 0
    · subst hn0; rw [show ({(0 : Fin 1 → ℤ), -0} : Finset (Fin 1 → ℤ)) = {0} by simp,
        Finset.sum_singleton]
      change torusSinCoeff (fun x ↦ torusCosCoeff u.val 0 * (mFourier 0 x).re -
        torusSinCoeff u.val 0 * (mFourier 0 x).im) 0 = _
      rw [(torusCoeff_realMode_one _ _ 0 0).2]; simp [torusSinCoeff_zero]
    · have hne : n ≠ -n := fun h ↦ hn0 (by
        have h0 : n 0 = 0 := by have hc := congrFun h 0; simp only [Pi.neg_apply] at hc; omega
        ext i; rw [Subsingleton.elim i 0]; exact h0)
      rw [Finset.sum_pair hne]
      change torusSinCoeff (fun x ↦ torusCosCoeff u.val n * (mFourier n x).re -
          torusSinCoeff u.val n * (mFourier n x).im) n +
        torusSinCoeff (fun x ↦ torusCosCoeff u.val (-n) * (mFourier (-n) x).re -
          torusSinCoeff u.val (-n) * (mFourier (-n) x).im) n = _
      rw [(torusCoeff_realMode_one _ _ n n).2, (torusCoeff_realMode_one _ _ (-n) n).2]
      simp [hn0, hne, torusSinCoeff_neg]

/-- Continuous $L$-periodic real-valued representative of `u : HPer L 1`. -/
def sobolev1RealFun {L : ℝ} (u : HPer L 1) (x : ℝ) : ℝ :=
  sobolev1CMap u (fun _ ↦ ((x / L : ℝ) : UnitAddCircle))

/-- $L$-periodicity of `sobolev1RealFun u`. -/
theorem periodic_sobolev1RealFun {L : ℝ} [hL : Fact (0 < L)] (u : HPer L 1) :
    Function.Periodic (sobolev1RealFun u) L := by
  intro x
  simp only [sobolev1RealFun]
  congr 1; ext i
  rw [QuotientAddGroup.eq_iff_sub_mem]
  have hsub : (x + L) / L - x / L = (1 : ℤ) • (1 : ℝ) := by
    rw [zsmul_eq_mul, mul_one]; field_simp [hL.out.ne']; ring
  rw [hsub]
  exact AddSubgroup.zsmul_mem_zmultiples _ _

/-- Continuity of `sobolev1RealFun u`. -/
theorem continuous_sobolev1RealFun {L : ℝ} (u : HPer L 1) :
    Continuous (sobolev1RealFun u) :=
  (sobolev1CMap u).continuous.comp
    (continuous_pi fun _ ↦ (QuotientAddGroup.continuous_mk).comp (continuous_id.div_const L))

/-- Compatibility of `perToL2` on `sobolev1RealFun u` with `PeriodicSobolev.toLower`. -/
theorem perToL2_sobolev1RealFun {L : ℝ} [hL : Fact (0 < L)] (u : HPer L 1) :
    perToL2 (periodic_sobolev1RealFun u) (continuous_sobolev1RealFun u) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 1) u := by
  rw [← l2Per_sobolev1CMap_eq u]
  apply PeriodicSobolev.ext; apply Lp.ext
  have hae1 := (memLp_periodicBoxMeasure (L := L)
    (continuous_periodicLiftTorus (continuous_sobolev1RealFun u)
      (periodic_sobolev1RealFun u))).coeFn_toLp
  have hae2 := (memLp_periodicBoxMeasure (L := L) (sobolev1CMap u).continuous).coeFn_toLp
  filter_upwards [hae1, hae2] with z hz1 hz2
  change ((memLp_periodicBoxMeasure (L := L)
      (continuous_periodicLiftTorus (continuous_sobolev1RealFun u)
        (periodic_sobolev1RealFun u))).toLp
      (periodicLiftTorus L (sobolev1RealFun u)) : UnitAddTorus (Fin 1) → ℝ) z =
    ((memLp_periodicBoxMeasure (L := L) (sobolev1CMap u).continuous).toLp
      (sobolev1CMap u) : UnitAddTorus (Fin 1) → ℝ) z
  rw [hz1, hz2]
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z 0)
  have hz_eq : z = fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle) := by
    ext i; rw [Subsingleton.elim i 0, ← hr]; congr 1; field_simp [hL.out.ne']
  rw [hz_eq, periodicLiftTorus_apply hL.out (periodic_sobolev1RealFun u)]
  rfl

private theorem hasDerivAt_of_dxCLM_eq_perToL2 {L : ℝ} [hL : Fact (0 < L)]
    (u : HPer L 1) {g : ℝ → ℝ} (hg : Function.Periodic g L) (hgc : Continuous g)
    (hdx : dxCLM L 0 u = perToL2 hg hgc) (x : ℝ) :
    HasDerivAt (sobolev1RealFun u) (g x) x := by
  let F : ℝ → ℝ := fun y ↦ sobolev1RealFun u 0 + ∫ t in (0 : ℝ)..y, g t
  have hF_deriv : ∀ y : ℝ, HasDerivAt F (g y) y := fun y ↦
    (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 y)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt).const_add (sobolev1RealFun u 0)
  have hF_cont : Continuous F :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (μ := volume)
        (fun a b ↦ hgc.intervalIntegrable a b) 0)
  have hint_zero : ∫ t in (0 : ℝ)..L, g t = 0 := by
    have h0 : torusCosCoeff (dxCLM L 0 u).val 0 = 0 := by
      rw [torusCosCoeff_dxCLM]; simp
    rw [hdx, (torusCoeff_perToL2_eq hg hgc 0).1] at h0
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero] at h0
    simp at h0
    exact h0.resolve_left hL.out.ne'
  have hF_per : Function.Periodic F L := fun y ↦ by
    dsimp only [F]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hgc.intervalIntegrable 0 y) (hgc.intervalIntegrable y (y + L))).symm
    have h1 : ∫ t in y..(y + L), g t = ∫ t in L..(L + L), g t :=
      hg.intervalIntegral_add_eq y L
    have h2 : ∫ t in (0 : ℝ)..L, g t = ∫ t in L..(L + L), g t := by
      simpa only [zero_add] using hg.intervalIntegral_add_eq 0 L
    have hshift : ∫ t in y..(y + L), g t = ∫ t in (0 : ℝ)..L, g t := h1.trans h2.symm
    rw [hsplit, hshift, hint_zero, add_zero]
  let c₀ : ℝ := torusCosCoeff (perToL2 hF_per hF_cont).val 0 - torusCosCoeff u.val 0
  let G : ℝ → ℝ := fun y ↦ F y - c₀
  have hG_per : Function.Periodic G L := fun y ↦ by dsimp only [G]; rw [hF_per y]
  have hG_cont : Continuous G := hF_cont.sub continuous_const
  have hG_eq_u : perToL2 hG_per hG_cont =
      PeriodicSobolev.toLower (by omega : 0 ≤ 1) u := by
    apply PeriodicSobolev.ext
    rw [PeriodicSobolev.val_toLower]
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [(torusCoeff_perToL2_eq hG_per hG_cont k).1]
      have hsub_int : ∫ t in (0 : ℝ)..L, G t * Real.cos (2 * Real.pi * (k 0 : ℝ) * (t / L)) =
          (∫ t in (0 : ℝ)..L, F t * Real.cos (2 * Real.pi * (k 0 : ℝ) * (t / L))) -
            c₀ * ∫ t in (0 : ℝ)..L, Real.cos (2 * Real.pi * (k 0 : ℝ) * (t / L)) := by
        have h1 : (fun t : ℝ ↦ G t * Real.cos (2 * Real.pi * (k 0 : ℝ) * (t / L))) =
            fun t ↦ F t * Real.cos (2 * Real.pi * (k 0 : ℝ) * (t / L)) -
              c₀ * Real.cos (2 * Real.pi * (k 0 : ℝ) * (t / L)) :=
          funext fun t ↦ by dsimp only [G]; ring
        have hc_cos : Continuous fun t ↦ Real.cos (2 * Real.pi * (k 0 : ℝ) * (t / L)) := by
          fun_prop
        rw [h1,
          intervalIntegral.integral_sub
            (f := fun t ↦ F t * Real.cos (2 * Real.pi * (k 0 : ℝ) * (t / L)))
            (g := fun t ↦ c₀ * Real.cos (2 * Real.pi * (k 0 : ℝ) * (t / L)))
            ((hF_cont.mul hc_cos).intervalIntegrable 0 L)
            ((continuous_const.mul hc_cos).intervalIntegrable 0 L),
          intervalIntegral.integral_const_mul]
      rw [hsub_int, mul_sub, ← (torusCoeff_perToL2_eq hF_per hF_cont k).1]
      by_cases hk : k = 0
      · subst hk
        simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_mul, Real.cos_zero,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
        dsimp only [c₀]; field_simp [hL.out.ne']; ring
      · have hk_int : (k 0 : ℝ) ≠ 0 := by
          intro h; apply hk; ext i; rw [Subsingleton.elim i 0]; exact Int.cast_eq_zero.1 h
        have hk0 : (2 * Real.pi * (k 0 : ℝ) / L) ≠ 0 :=
          div_ne_zero (mul_ne_zero (by positivity) hk_int) hL.out.ne'
        have hcos0 : ∫ t in (0 : ℝ)..L, Real.cos (2 * Real.pi * (k 0 : ℝ) * (t / L)) = 0 := by
          set ω_k := 2 * Real.pi * (k 0 : ℝ) / L
          have hd : ∀ t ∈ uIcc (0 : ℝ) L,
              HasDerivAt (fun s ↦ Real.sin (ω_k * s) / ω_k)
                (Real.cos (2 * Real.pi * (k 0 : ℝ) * (t / L))) t := fun t _ ↦ by
            have h1' := ((Real.hasDerivAt_sin (ω_k * t)).comp t
              (by simpa using (hasDerivAt_id t).const_mul ω_k)).div_const ω_k
            refine h1'.congr_deriv ?_
            have harg : ω_k * t = 2 * Real.pi * (k 0 : ℝ) * (t / L) := by dsimp [ω_k]; ring
            rw [harg]; field_simp [hk0]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous fun t ↦
              Real.cos (2 * Real.pi * (k 0 : ℝ) * (t / L))).intervalIntegrable 0 L)]
          have hL_arg : ω_k * L = ((2 * k 0 : ℤ) : ℝ) * Real.pi := by
            dsimp [ω_k]; push_cast; field_simp [hL.out.ne']
          rw [hL_arg, mul_zero, Real.sin_zero, Real.sin_int_mul_pi]; simp
        rw [hcos0, mul_zero, mul_zero, sub_zero]
        have hderiv_s := (torusCoeff_deriv_perToL2 hF_per hF_cont hg hgc hF_deriv k).2
        rw [← hdx, torusSinCoeff_dxCLM] at hderiv_s
        exact mul_left_cancel₀ hk0 hderiv_s.symm
    · rw [(torusCoeff_perToL2_eq hG_per hG_cont k).2]
      have hsub_int : ∫ t in (0 : ℝ)..L, G t * (-Real.sin (2 * Real.pi * (k 0 : ℝ) * (t / L))) =
          (∫ t in (0 : ℝ)..L, F t * (-Real.sin (2 * Real.pi * (k 0 : ℝ) * (t / L)))) -
            c₀ * ∫ t in (0 : ℝ)..L, (-Real.sin (2 * Real.pi * (k 0 : ℝ) * (t / L))) := by
        have h1 : (fun t : ℝ ↦ G t * (-Real.sin (2 * Real.pi * (k 0 : ℝ) * (t / L)))) =
            fun t ↦ F t * (-Real.sin (2 * Real.pi * (k 0 : ℝ) * (t / L))) -
              c₀ * (-Real.sin (2 * Real.pi * (k 0 : ℝ) * (t / L))) :=
          funext fun t ↦ by dsimp only [G]; ring
        have hc_sin : Continuous fun t ↦ -Real.sin (2 * Real.pi * (k 0 : ℝ) * (t / L)) := by
          fun_prop
        rw [h1,
          intervalIntegral.integral_sub
            (f := fun t ↦ F t * (-Real.sin (2 * Real.pi * (k 0 : ℝ) * (t / L))))
            (g := fun t ↦ c₀ * (-Real.sin (2 * Real.pi * (k 0 : ℝ) * (t / L))))
            ((hF_cont.mul hc_sin).intervalIntegrable 0 L)
            ((continuous_const.mul hc_sin).intervalIntegrable 0 L),
          intervalIntegral.integral_const_mul]
      rw [hsub_int, mul_sub, ← (torusCoeff_perToL2_eq hF_per hF_cont k).2]
      by_cases hk : k = 0
      · subst hk; simp [torusSinCoeff_zero]
      · have hk_int : (k 0 : ℝ) ≠ 0 := by
          intro h; apply hk; ext i; rw [Subsingleton.elim i 0]; exact Int.cast_eq_zero.1 h
        have hk0 : (2 * Real.pi * (k 0 : ℝ) / L) ≠ 0 :=
          div_ne_zero (mul_ne_zero (by positivity) hk_int) hL.out.ne'
        have hsin0 : ∫ t in (0 : ℝ)..L, (-Real.sin (2 * Real.pi * (k 0 : ℝ) * (t / L))) = 0 := by
          set ω_k := 2 * Real.pi * (k 0 : ℝ) / L
          have hd : ∀ t ∈ uIcc (0 : ℝ) L,
              HasDerivAt (fun s ↦ Real.cos (ω_k * s) / ω_k)
                (-Real.sin (2 * Real.pi * (k 0 : ℝ) * (t / L))) t := fun t _ ↦ by
            have h1' := ((Real.hasDerivAt_cos (ω_k * t)).comp t
              (by simpa using (hasDerivAt_id t).const_mul ω_k)).div_const ω_k
            refine h1'.congr_deriv ?_
            have harg : ω_k * t = 2 * Real.pi * (k 0 : ℝ) * (t / L) := by dsimp [ω_k]; ring
            rw [harg]; field_simp [hk0]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous fun t ↦
              -Real.sin (2 * Real.pi * (k 0 : ℝ) * (t / L))).intervalIntegrable 0 L)]
          have hL_arg : ω_k * L = (k 0 : ℝ) * (2 * Real.pi) := by
            dsimp [ω_k]; field_simp [hL.out.ne']
          rw [hL_arg, mul_zero, Real.cos_zero, Real.cos_int_mul_two_pi]; simp
        rw [hsin0, mul_zero, mul_zero, sub_zero]
        have hderiv_c := (torusCoeff_deriv_perToL2 hF_per hF_cont hg hgc hF_deriv k).1
        rw [← hdx, torusCosCoeff_dxCLM] at hderiv_c
        have heq_s : (2 * Real.pi * (k 0 : ℝ) / L) *
            torusSinCoeff (perToL2 hF_per hF_cont).val k =
            (2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff u.val k := by linarith
        exact mul_left_cancel₀ hk0 heq_s
  rw [← perToL2_sobolev1RealFun u] at hG_eq_u
  have hfun_eq : sobolev1RealFun u = G := funext fun y ↦
    continuous_periodic_eq_of_perToL2_eq (periodic_sobolev1RealFun u) (continuous_sobolev1RealFun u)
      hG_per hG_cont hG_eq_u.symm y
  rw [hfun_eq]
  exact (hF_deriv x).sub_const c₀

/-- Classical differentiability of `sobolev1RealFun` on `HPer L 2`. -/
theorem hasDerivAt_sobolev2RealFun {L : ℝ} [Fact (0 < L)] (p : HPer L 2) (x : ℝ) :
    HasDerivAt (sobolev1RealFun (PeriodicSobolev.toLower (by omega : 1 ≤ 2) p))
      (sobolev1RealFun (dxCLM L 1 p) x) x :=
  hasDerivAt_of_dxCLM_eq_perToL2 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) p)
    (periodic_sobolev1RealFun (dxCLM L 1 p)) (continuous_sobolev1RealFun (dxCLM L 1 p))
    (by
      rw [perToL2_sobolev1RealFun]
      apply PeriodicSobolev.ext
      refine eq_of_torusCoeff_eq_periodic Fact.out (fun k ↦ ?_) (fun k ↦ ?_)
      · simp only [torusCosCoeff_dxCLM, PeriodicSobolev.val_toLower]
      · simp only [torusSinCoeff_dxCLM, PeriodicSobolev.val_toLower]) x

/-! ### 2B. Snoidal Profile Identities and Kernel Characterization $\ker(\mathcal{L}_1) =
\mathrm{span}\{h'\}$ -/

/-- Positivity of $\omega = \mathrm{snoidalOmega}\ L\ k$ for $L > 0$ and $k^2 < 1$. -/
theorem snoidalOmega_pos {L k : ℝ} (hL : 0 < L) (hk2 : k ^ 2 < 1) :
    0 < snoidalOmega L k := by
  rw [snoidalOmega_def]
  exact div_pos (sq_pos_of_pos hL)
    (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (legendreK_pos hk2))) (by positivity))

/-- Pointwise equality `lameFun1 L k x = snoidalWaveDerivProfile L k x`. -/
theorem lameFun1_eq_snoidalWaveDerivProfile {L k : ℝ} (_hL : 0 < L) (_hk2 : k ^ 2 < 1)
    (x : ℝ) :
    lameFun1 L k x = snoidalWaveDerivProfile L k x :=
  lameFun1_def L k x

/-- Pointwise square identity $h(x)^2 = \frac{2k^2}{1+k^2}\mathrm{sn}^2(bx; k)$ on $\mathbb{R}$. -/
theorem snoidalWaveProfile_sq_eq {L k : ℝ} (_hL : 0 < L) (_hk0 : 0 < k) (_hk1 : k < 1)
    (x : ℝ) :
    snoidalWaveProfile L k x ^ 2 =
      (2 * k ^ 2 / (1 + k ^ 2)) * jacobiSn k (snoidalScale L k * x) ^ 2 := by
  rw [snoidalWaveProfile_def, mul_pow, div_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by positivity : 0 ≤ 1 + k ^ 2)]

/-- Spatial scaling identity `snoidalScale L k = 4 * legendreK k / L` for $L > 0$ and
$k \in (0, 1)$. -/
theorem snoidalScale_eq_four_legendreK_div {L k : ℝ} (_hL : 0 < L) (_hk0 : 0 < k) (_hk1 : k < 1) :
    snoidalScale L k = 4 * legendreK k / L :=
  snoidalScale_def L k

private theorem lameFun1_isSturmLiouvilleSolOn {L k : ℝ} (hL : 0 < L) (hk2 : k ^ 2 < 1) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ snoidalOmega L k)
      (fun x ↦ 1 - 3 * snoidalWaveProfile L k x ^ 2) (lameFun1 L k)
      (fun x ↦ snoidalOmega L k * snoidalWaveSecondDerivProfile L k x) univ :=
  (ODE.isSturmLiouvilleSolOn_iff).2 fun x _ ↦ by
    refine ⟨snoidalOmega_pos hL hk2, ?_, ?_⟩
    · have hd := (hasDerivAt_snoidalProfiles (L := L) hk2 x).2.1
      rw [show lameFun1 L k = snoidalWaveDerivProfile L k from
        funext (lameFun1_eq_snoidalWaveDerivProfile hL hk2),
        mul_div_cancel_left₀ _ (snoidalOmega_pos hL hk2).ne']
      exact hd.hasDerivWithinAt
    · have hd2 := ((hasDerivAt_snoidalProfiles (L := L) hk2 x).2.2).const_mul (snoidalOmega L k)
      refine hd2.hasDerivWithinAt.congr_deriv ?_
      have hode := lameFun1_ode hL.ne' hk2 x
      linarith

private theorem sturmLiouville_of_lameOpL1_eq_zero {L k : ℝ} [hL : Fact (0 < L)]
    (hk0 : 0 < k) (hk1 : k < 1) (p : HPer L 2)
    (hp0 : lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k (by nlinarith)) p = 0) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ snoidalOmega L k)
      (fun x ↦ 1 - 3 * snoidalWaveProfile L k x ^ 2)
      (sobolev1RealFun (PeriodicSobolev.toLower (by omega : 1 ≤ 2) p))
      (fun x ↦ snoidalOmega L k * sobolev1RealFun (dxCLM L 1 p) x) univ := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  set ω := snoidalOmega L k
  have hω : 0 < ω := snoidalOmega_pos hL.out hk2
  set p₁ := PeriodicSobolev.toLower (by omega : 1 ≤ 2) p
  set u := sobolev1RealFun p₁
  have hper_g : Function.Periodic
      (fun x ↦ ω⁻¹ * ((-1 + 3 * snoidalWaveProfile L k x ^ 2) * sobolev1RealFun p₁ x)) L :=
    fun x ↦ by
      dsimp only
      rw [(periodic_snoidalAndLame hL.out.ne' hk2).1 x, periodic_sobolev1RealFun p₁ x]
  have hcont_g : Continuous
      (fun x ↦ ω⁻¹ * ((-1 + 3 * snoidalWaveProfile L k x ^ 2) * sobolev1RealFun p₁ x)) := by
    have := (continuous_snoidalAndLame L k).1
    have := continuous_sobolev1RealFun p₁
    fun_prop
  have hdx0 : dxCLM L 0 (dxCLM L 1 p) = perToL2 hper_g hcont_g := by
    apply PeriodicSobolev.ext; apply Lp.ext
    have h0 := congrArg PeriodicSobolev.val hp0
    simp only [lameOpL1_apply, PeriodicSobolev.val_add, PeriodicSobolev.val_sub,
      PeriodicSobolev.val_smul, PeriodicSobolev.val_zero, PeriodicSobolev.val_toLower] at h0
    have hlow : p.val =
        (perToL2 (periodic_sobolev1RealFun p₁) (continuous_sobolev1RealFun p₁)).val := by
      rw [perToL2_sobolev1RealFun, PeriodicSobolev.val_toLower, PeriodicSobolev.val_toLower]
    rw [hlow] at h0
    have hae_u := (memLp_periodicBoxMeasure (L := L)
      (continuous_periodicLiftTorus (continuous_sobolev1RealFun p₁)
        (periodic_sobolev1RealFun p₁))).coeFn_toLp
    have hae_g := (memLp_periodicBoxMeasure (L := L)
      (continuous_periodicLiftTorus hcont_g hper_g)).coeFn_toLp
    have hae_pot := coeFn_potentialMulL2Per (snoidalWaveCMap L k hk2)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)
    filter_upwards [Filter.EventuallyEq.of_eq
        (congrArg (fun f : Lp ℝ 2 (periodicBoxMeasure 1 L) ↦ (f : UnitAddTorus (Fin 1) → ℝ)) h0),
      hae_u, hae_g, hae_pot,
      Lp.coeFn_zero ℝ 2 (periodicBoxMeasure 1 L),
      Lp.coeFn_add ((-ω) • (dxCLM L 0 (dxCLM L 1 p)).val -
        (perToL2 (periodic_sobolev1RealFun p₁) (continuous_sobolev1RealFun p₁)).val)
        (potentialMulL2Per L (snoidalWaveCMap L k hk2)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)).val,
      Lp.coeFn_sub ((-ω) • (dxCLM L 0 (dxCLM L 1 p)).val)
        (perToL2 (periodic_sobolev1RealFun p₁) (continuous_sobolev1RealFun p₁)).val,
      Lp.coeFn_smul (-ω) (dxCLM L 0 (dxCLM L 1 p)).val] with
      z hz0 hzu hzg hzpot hzz hadd hsub hsmul
    rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hzpot, hzz]
      at hz0
    change -ω * (dxCLM L 0 (dxCLM L 1 p)).val z - _ + 3 * (snoidalWaveCMap L k hk2 z) ^ 2 * _ = 0
      at hz0
    rw [PeriodicSobolev.val_toLower, hlow] at hz0
    have hmem_u := memLp_periodicBoxMeasure (L := L)
      (continuous_periodicLiftTorus (continuous_sobolev1RealFun p₁) (periodic_sobolev1RealFun p₁))
    have hmem_g := memLp_periodicBoxMeasure (L := L)
      (continuous_periodicLiftTorus hcont_g hper_g)
    change -ω * (dxCLM L 0 (dxCLM L 1 p)).val z -
        ((hmem_u.toLp (periodicLiftTorus L (sobolev1RealFun p₁)) :
          Lp ℝ 2 (periodicBoxMeasure 1 L)) z) +
        3 * (snoidalWaveCMap L k hk2 z) ^ 2 *
          ((hmem_u.toLp (periodicLiftTorus L (sobolev1RealFun p₁)) :
            Lp ℝ 2 (periodicBoxMeasure 1 L)) z) = 0 at hz0
    change _ = (hmem_g.toLp (periodicLiftTorus L
        (fun x ↦ ω⁻¹ * ((-1 + 3 * snoidalWaveProfile L k x ^ 2) * sobolev1RealFun p₁ x))) :
      Lp ℝ 2 (periodicBoxMeasure 1 L)) z
    rw [hzu] at hz0; rw [hzg]
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z 0)
    have hz_eq : z = fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle) := by
      ext i; rw [Subsingleton.elim i 0, ← hr]; congr 1; field_simp [hL.out.ne']
    rw [hz_eq] at hz0 ⊢
    rw [periodicLiftTorus_apply hL.out (periodic_sobolev1RealFun _)] at hz0
    rw [periodicLiftTorus_apply hL.out hper_g]
    have hcmap_sq : (snoidalWaveCMap L k hk2
        (fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle))) ^ 2 =
        snoidalWaveProfile L k (L * r) ^ 2 := by
      have hz_r : (fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle)) =
          fun _ : Fin 1 ↦ (r : UnitAddCircle) := by
        ext i; congr 1; field_simp [hL.out.ne']
      rw [snoidalWaveCMap_apply, hz_r, liftPeriodicTorus_coe]
    rw [hcmap_sq] at hz0
    dsimp only [p₁] at hz0 ⊢
    have hmul : ω * (dxCLM L 0 (dxCLM L 1 p)).val
        (fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle)) =
        (-1 + 3 * snoidalWaveProfile L k (L * r) ^ 2) *
          sobolev1RealFun (PeriodicSobolev.toLower (by omega : 1 ≤ 2) p) (L * r) := by linarith
    exact (eq_inv_mul_iff_mul_eq₀ hω.ne').mpr hmul
  refine (ODE.isSturmLiouvilleSolOn_iff).2 fun x _ ↦ ⟨hω, ?_, ?_⟩
  · rw [mul_div_cancel_left₀ _ hω.ne']; exact (hasDerivAt_sobolev2RealFun p x).hasDerivWithinAt
  · have hd :=
      ((hasDerivAt_of_dxCLM_eq_perToL2 (dxCLM L 1 p) hper_g hcont_g hdx0 x).const_mul ω)
    refine hd.hasDerivWithinAt.congr_deriv ?_
    dsimp only [u, p₁]; rw [mul_inv_cancel_left₀ hω.ne']; ring

/-! ### 3. Kernel of $\mathcal{L}_1$ (`\ker(\mathcal{L}_1) = \mathrm{span}\{h'\}`) -/

private theorem ker_lameOpL1_realFun {L k : ℝ} [hL : Fact (0 < L)] (hk0 : 0 < k) (hk1 : k < 1)
    (p : HPer L 2)
    (hp0 : lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k (by nlinarith)) p = 0) :
    ∃ α : ℝ, ∀ x : ℝ,
      sobolev1RealFun (PeriodicSobolev.toLower (by omega : 1 ≤ 2) p) x = α * lameFun1 L k x := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  set ω := snoidalOmega L k
  set q := fun x : ℝ ↦ 1 - 3 * snoidalWaveProfile L k x ^ 2
  have hsl_u := sturmLiouville_of_lameOpL1_eq_zero hk0 hk1 p hp0
  have hsl_v := lameFun1_isSturmLiouvilleSolOn hL.out hk2
  have hq_even : ∀ x : ℝ, q (-x) = q x := fun x ↦ by
    dsimp only [q]; rw [snoidalWaveProfile_sq_eq hL.out hk0 hk1 (-x),
      snoidalWaveProfile_sq_eq hL.out hk0 hk1 x, mul_neg, jacobiSn_neg]; ring
  have hq_cont : Continuous q := by have := (continuous_snoidalAndLame L k).1; fun_prop
  set p₁ := PeriodicSobolev.toLower (by omega : 1 ≤ 2) p
  set u := sobolev1RealFun p₁
  set u₁ := fun x : ℝ ↦ ω * sobolev1RealFun (dxCLM L 1 p) x
  have hsl_neg : ODE.IsSturmLiouvilleSolOn (fun _ ↦ ω) q (fun x ↦ u (-x)) (fun x ↦ -u₁ (-x))
      univ := (ODE.isSturmLiouvilleSolOn_iff).2 fun x _ ↦ by
    refine ⟨snoidalOmega_pos hL.out hk2, ?_, ?_⟩
    · have hd :=
        (hsl_u.hasDerivWithinAt_left (mem_univ (-x))).hasDerivAt (isOpen_univ.mem_nhds trivial)
      refine (hd.comp x (hasDerivAt_neg x)).hasDerivWithinAt.congr_deriv ?_; ring
    · have hd := ((hsl_u.hasDerivWithinAt_right (mem_univ (-x))).hasDerivAt
        (isOpen_univ.mem_nhds trivial)).neg
      refine (hd.comp x (hasDerivAt_neg x)).hasDerivWithinAt.congr_deriv ?_
      dsimp only [q] at hq_even ⊢; rw [hq_even x]; ring
  set ue := fun x : ℝ ↦ (u x + u (-x)) / 2
  set ue₁ := fun x : ℝ ↦ (u₁ x - u₁ (-x)) / 2
  set uo := fun x : ℝ ↦ (u x - u (-x)) / 2
  set uo₁ := fun x : ℝ ↦ (u₁ x + u₁ (-x)) / 2
  have hsl_e : ODE.IsSturmLiouvilleSolOn (fun _ ↦ ω) q ue ue₁ univ := by
    convert (hsl_u.add hsl_neg).const_mul (1 / 2) using 1
    · ext t; dsimp [ue]; ring
    · ext t; dsimp [ue₁]; ring
  have hsl_o : ODE.IsSturmLiouvilleSolOn (fun _ ↦ ω) q uo uo₁ univ := by
    convert (hsl_u.sub hsl_neg).const_mul (1 / 2) using 1
    · ext t; dsimp [uo]; ring
    · ext t; dsimp [uo₁]; ring
  have hv0 : lameFun1 L k 0 ≠ 0 :=
    ((lameFun1_sign_on_halves hL.out hk0 hk1).1 0
      ⟨by linarith [hL.out], by linarith [hL.out]⟩).ne'
  have hv₁0 : snoidalOmega L k * snoidalWaveSecondDerivProfile L k 0 = 0 := by
    have hh0_sq := snoidalWaveProfile_sq_eq hL.out hk0 hk1 0; rw [mul_zero, jacobiSn_zero] at hh0_sq
    have hh0 : snoidalWaveProfile L k 0 = 0 := sq_eq_zero_iff.1 (by linarith)
    have hode0 := snoidalWaveProfile_ode hL.out.ne' hk2 0; rw [hh0] at hode0; linarith
  set α : ℝ := ue 0 / lameFun1 L k 0
  have hue_eq : ∀ x : ℝ, ue x = α * lameFun1 L k x := fun x ↦
    (ODE.eq_on_Icc_of_isSturmLiouvilleSolOn (a := -(|x| + 1)) (b := |x| + 1) (t₀ := 0)
      continuousOn_const hq_cont.continuousOn
      (ODE.IsSturmLiouvilleSolOn.mono hsl_e (subset_univ _))
      (ODE.IsSturmLiouvilleSolOn.mono (hsl_v.const_mul α) (subset_univ _))
      ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x]⟩
      (by dsimp [α]; exact (div_mul_cancel₀ _ hv0).symm)
      (by dsimp [ue₁]; rw [neg_zero, sub_self, zero_div, hv₁0, mul_zero])
      x ⟨by linarith [le_abs_self x, neg_abs_le x], by linarith [le_abs_self x]⟩).1
  have huo_zero : ∀ x : ℝ, uo x = 0 := by
    have huo0 : uo 0 = 0 := by simp [uo]
    have huo_half : uo (L / 2) = 0 := by
      have h1 := periodic_sobolev1RealFun p₁ (-L / 2)
      rw [show -L / 2 + L = L / 2 by ring] at h1
      change (sobolev1RealFun p₁ (L / 2) - sobolev1RealFun p₁ (-(L / 2))) / 2 = 0
      rw [← neg_div, h1]; simp
    have hb_pos : 0 < snoidalScale L k := snoidalScale_pos hL.out hk1 (by linarith)
    have hb_eq := snoidalScale_eq_four_legendreK_div hL.out hk0 hk1
    have hrel := snoidalOmega_mul_snoidalScale_sq hL.out.ne' hk2
    have h1k : 1 + k ^ 2 ≠ 0 := by positivity
    have hωb2 : ω * snoidalScale L k ^ 2 = 1 / (1 + k ^ 2) := by
      dsimp [ω]; field_simp [h1k] at hrel ⊢; linarith
    let f₂ : ℝ → ℝ := fun x ↦
      jacobiSn k (snoidalScale L k * x) * jacobiDn k (snoidalScale L k * x)
    let f₂' : ℝ → ℝ := fun x ↦ snoidalScale L k * jacobiCn k (snoidalScale L k * x) *
      (1 - 2 * k ^ 2 * jacobiSn k (snoidalScale L k * x) ^ 2)
    let f₂'' : ℝ → ℝ := fun x ↦ -(snoidalScale L k ^ 2) * f₂ x *
      (1 + 4 * k ^ 2 - 6 * k ^ 2 * jacobiSn k (snoidalScale L k * x) ^ 2)
    have hsl_f₂ : ODE.IsSturmLiouvilleSolOn (fun _ ↦ ω)
        (fun x ↦ q x + 3 * k ^ 2 / (1 + k ^ 2)) f₂ (fun x ↦ ω * f₂' x) univ :=
      (ODE.isSturmLiouvilleSolOn_iff).2 fun x _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ snoidalScale L k * t) (snoidalScale L k) x := by
          simpa only [id_eq, mul_one] using
            HasDerivAt.const_mul (snoidalScale L k) (hasDerivAt_id x)
        have hsn := (hasDerivAt_jacobiSn hk2 (snoidalScale L k * x)).comp x hlin
        have hcn := (hasDerivAt_jacobiCn hk2 (snoidalScale L k * x)).comp x hlin
        have hdn := (hasDerivAt_jacobiDn hk2 (snoidalScale L k * x)).comp x hlin
        refine ⟨snoidalOmega_pos hL.out hk2, ?_, ?_⟩
        · rw [mul_div_cancel_left₀ _ (snoidalOmega_pos hL.out hk2).ne']
          refine (hsn.mul hdn).hasDerivWithinAt.congr_deriv ?_
          have hdn2 := jacobiDn_sq hk2.le (snoidalScale L k * x)
          simp only [Function.comp_apply]; dsimp only [f₂']
          linear_combination snoidalScale L k * jacobiCn k (snoidalScale L k * x) * hdn2
        · refine (((hcn.const_mul (snoidalScale L k)).mul
            ((hasDerivAt_const x (1 : ℝ)).sub
              ((hsn.pow 2).const_mul (2 * k ^ 2)))).const_mul ω).hasDerivWithinAt.congr_deriv ?_
          have hcn2 := jacobiSn_sq_add_jacobiCn_sq k (snoidalScale L k * x)
          have hsq := snoidalWaveProfile_sq_eq hL.out hk0 hk1 x
          have halg : ω * f₂'' x =
              -((1 - 3 * snoidalWaveProfile L k x ^ 2 + 3 * k ^ 2 / (1 + k ^ 2)) *
                (jacobiSn k (snoidalScale L k * x) * jacobiDn k (snoidalScale L k * x))) := by
            dsimp only [f₂'', f₂]; rw [hsq]
            have h1' : ω * (-(snoidalScale L k ^ 2) *
                (jacobiSn k (snoidalScale L k * x) * jacobiDn k (snoidalScale L k * x)) *
                (1 + 4 * k ^ 2 - 6 * k ^ 2 * jacobiSn k (snoidalScale L k * x) ^ 2)) =
                -(ω * snoidalScale L k ^ 2) *
                  (jacobiSn k (snoidalScale L k * x) * jacobiDn k (snoidalScale L k * x)) *
                  (1 + 4 * k ^ 2 - 6 * k ^ 2 * jacobiSn k (snoidalScale L k * x) ^ 2) := by ring
            rw [h1', hωb2]; field_simp [h1k]; ring
          simp only [Function.comp_apply, Pi.sub_apply, Pi.pow_apply]
          dsimp only [f₂, q] at halg ⊢; rw [← halg]; dsimp only [f₂'', f₂]
          linear_combination -4 * ω * snoidalScale L k ^ 2 * k ^ 2 *
            jacobiSn k (snoidalScale L k * x) * jacobiDn k (snoidalScale L k * x) * hcn2
    have hf₂_pos : ∀ x ∈ Ioo 0 (L / 2), f₂ x ≠ 0 := fun x hx ↦ by
      have hu_pos : 0 < snoidalScale L k * x := mul_pos hb_pos hx.1
      have hu_lt : snoidalScale L k * x < 2 * legendreK k := by
        rw [hb_eq]
        have h1 : 4 * legendreK k / L * x < 4 * legendreK k / L * (L / 2) :=
          mul_lt_mul_of_pos_left hx.2 (div_pos (mul_pos (by norm_num) (legendreK_pos hk2)) hL.out)
        have h2 : 4 * legendreK k / L * (L / 2) = 2 * legendreK k := by
          field_simp [hL.out.ne']; ring
        linarith
      have hsn_pos : 0 < jacobiSn k (snoidalScale L k * x) := by
        rw [jacobiSn_def]; refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
        · rw [← jacobiAm_zero]; exact strictMono_jacobiAm k hu_pos
        · have h2K := jacobiAm_add_two_mul_legendreK hk2 0
          rw [zero_add, jacobiAm_zero, zero_add] at h2K
          rw [← h2K]; exact strictMono_jacobiAm k hu_lt
      exact mul_ne_zero hsn_pos.ne' (jacobiDn_pos hk2 _).ne'
    have huo_icc : ∀ x ∈ Icc 0 (L / 2), uo x = 0 := by
      by_contra hne; push Not at hne
      have hcomp := ODE.sturm_picone_comparison (a := 0) (b := L / 2)
        (q₂ := fun x ↦ q x + 3 * k ^ 2 / (1 + k ^ 2)) (by linarith [hL.out])
        continuousOn_const hq_cont.continuousOn continuousOn_const
        (hq_cont.add continuous_const).continuousOn (fun _ _ ↦ le_rfl)
        (fun _ _ ↦ by linarith [show 0 ≤ 3 * k ^ 2 / (1 + k ^ 2) by positivity])
        (ODE.IsSturmLiouvilleSolOn.mono hsl_o (subset_univ _))
        (ODE.IsSturmLiouvilleSolOn.mono hsl_f₂ (subset_univ _)) huo0 huo_half hne
      rcases hcomp with ⟨t, ht, hft⟩ | ⟨_, _, _, _, _, hvan⟩
      · exact hf₂_pos t ht hft
      · obtain ⟨t₀, ht₀, huot₀⟩ := hne
        have hq_diff : (q t₀ + 3 * k ^ 2 / (1 + k ^ 2) - q t₀) * uo t₀ ^ 2 = 0 := (hvan t₀ ht₀).1
        have hpos_term : 0 < (3 * k ^ 2 / (1 + k ^ 2)) * uo t₀ ^ 2 :=
          mul_pos (by positivity) (sq_pos_of_ne_zero huot₀)
        linarith
    have huo_neg : ∀ x : ℝ, uo (-x) = -uo x := fun x ↦ by dsimp [uo]; rw [neg_neg]; ring
    have huo_per : Function.Periodic uo L := fun x ↦ by
      dsimp only [uo, u]; have h1 := periodic_sobolev1RealFun p₁ x
      have h2 := periodic_sobolev1RealFun p₁ (-x - L)
      rw [show -x - L + L = -x by ring] at h2; rw [show -(x + L) = -x - L by ring, h1, ← h2]
    intro x
    obtain ⟨m, hm⟩ : ∃ m : ℤ, x - (m : ℝ) * L ∈ Icc (-L / 2) (L / 2) := by
      refine ⟨⌊(x + L / 2) / L⌋, ?_, ?_⟩
      · have hle := Int.floor_le ((x + L / 2) / L); rw [le_div_iff₀ hL.out] at hle; linarith
      · have hlt := Int.lt_floor_add_one ((x + L / 2) / L); rw [div_lt_iff₀ hL.out] at hlt; linarith
    have hsub0 : uo (x - (m : ℝ) * L) = 0 := by
      rcases le_total 0 (x - (m : ℝ) * L) with hge | hle
      · exact huo_icc _ ⟨hge, hm.2⟩
      · have h0 := huo_icc (-(x - (m : ℝ) * L)) ⟨by linarith, by linarith [hm.1]⟩
        rw [huo_neg] at h0; linarith
    have hpm := huo_per.sub_zsmul_eq m (x := x); rw [zsmul_eq_mul] at hpm; rwa [hpm] at hsub0
  exact ⟨α, fun x ↦ by
    have h1 := hue_eq x; have h2 := huo_zero x; dsimp [ue, uo] at h1 h2; linarith⟩

/-- One-dimensional kernel $\ker(\mathcal{L}_1) = \mathrm{span}\{h'\}$ in
$H^2_{\mathrm{per}}([0, L])$ (line 653). -/
theorem ker_lameOpL1_eq_span {L k : ℝ} [hL : Fact (0 < L)] (hk0 : 0 < k) (hk1 : k < 1)
    (p : HPer L 2) :
    lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k (by nlinarith)) p = 0 ↔
      ∃ α : ℝ, p = α • lameFun1HPer2 L k (by nlinarith) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  refine ⟨fun hp0 ↦ ?_, ?_⟩
  · obtain ⟨α, hu_eq⟩ := ker_lameOpL1_realFun hk0 hk1 p hp0
    obtain ⟨β, hv_eq⟩ := ker_lameOpL1_realFun hk0 hk1 (lameFun1HPer2 L k hk2)
      (lameOpL1_lameFun1HPer2 L k hk2)
    have hβ_ne : β ≠ 0 := by
      intro hβ0
      set v₁ := PeriodicSobolev.toLower (by omega : 1 ≤ 2) (lameFun1HPer2 L k hk2)
      have hv0_per : perToL2 (periodic_sobolev1RealFun v₁) (continuous_sobolev1RealFun v₁) =
          perToL2 (L := L) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ rfl) continuous_const :=
        perToL2_eq_of_pointwise _ _ (fun _ ↦ rfl) continuous_const fun x ↦ by
          rw [hv_eq x, hβ0, zero_mul]
      have hv0 : PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun1HPer2 L k hk2) = 0 := by
        apply PeriodicSobolev.ext
        have h1 : PeriodicSobolev.toLower (by omega : 0 ≤ 1) v₁ = 0 := by
          rw [← perToL2_sobolev1RealFun v₁, hv0_per]
          apply PeriodicSobolev.ext; apply Lp.ext; dsimp only [perToL2]
          filter_upwards [(memLp_periodicBoxMeasure (L := L)
              (continuous_periodicLiftTorus continuous_const (fun _ ↦ rfl))).coeFn_toLp,
            Lp.coeFn_zero ℝ 2 (periodicBoxMeasure 1 L)] with z hzv hz0
          obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z 0)
          have hz_eq : z = fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle) := by
            ext i; rw [Subsingleton.elim i 0, ← hr]; congr 1; field_simp [hL.out.ne']
          rw [PeriodicSobolev.val_zero, hz0, hzv, hz_eq,
            periodicLiftTorus_apply hL.out (fun _ ↦ rfl)]; rfl
        have h1' := congrArg PeriodicSobolev.val h1; dsimp only [v₁] at h1'
        simpa only [PeriodicSobolev.val_toLower, PeriodicSobolev.val_zero] using h1'
      have hpos := (l2Inner_lameOpL1_lameFun0_neg L hk0 hk1).2.1
      rw [hv0, map_zero, norm_zero, sq, mul_zero] at hpos; exact lt_irrefl 0 hpos
    refine ⟨α / β, ?_⟩
    set p₁ := PeriodicSobolev.toLower (by omega : 1 ≤ 2) p
    set v₁ := PeriodicSobolev.toLower (by omega : 1 ≤ 2) (lameFun1HPer2 L k hk2)
    have hper_rhs : Function.Periodic (fun x ↦ (α / β) * sobolev1RealFun v₁ x) L := fun x ↦ by
      dsimp only; rw [periodic_sobolev1RealFun v₁ x]
    have hcont_rhs : Continuous (fun x ↦ (α / β) * sobolev1RealFun v₁ x) :=
      continuous_const.mul (continuous_sobolev1RealFun v₁)
    have hperToL2_eq : perToL2 (periodic_sobolev1RealFun p₁) (continuous_sobolev1RealFun p₁) =
        perToL2 hper_rhs hcont_rhs :=
      perToL2_eq_of_pointwise _ _ hper_rhs hcont_rhs fun x ↦ by
        rw [hu_eq x, hv_eq x, ← mul_assoc, div_mul_cancel₀ _ hβ_ne]
    have hperToL2_smul : perToL2 hper_rhs hcont_rhs =
        (α / β) • perToL2 (periodic_sobolev1RealFun v₁) (continuous_sobolev1RealFun v₁) := by
      apply PeriodicSobolev.ext; apply Lp.ext; rw [PeriodicSobolev.val_smul]
      filter_upwards [(memLp_periodicBoxMeasure (L := L)
          (continuous_periodicLiftTorus hcont_rhs hper_rhs)).coeFn_toLp,
        (memLp_periodicBoxMeasure (L := L)
          (continuous_periodicLiftTorus (continuous_sobolev1RealFun v₁)
            (periodic_sobolev1RealFun v₁))).coeFn_toLp,
        Lp.coeFn_smul (α / β)
          (perToL2 (periodic_sobolev1RealFun v₁) (continuous_sobolev1RealFun v₁)).val] with
        z hz1 hz2 hsm
      rw [hsm, Pi.smul_apply, smul_eq_mul]
      change ((memLp_periodicBoxMeasure (L := L)
          (continuous_periodicLiftTorus hcont_rhs hper_rhs)).toLp (periodicLiftTorus L _) :
          UnitAddTorus (Fin 1) → ℝ) z =
        (α / β) * ((memLp_periodicBoxMeasure (L := L)
          (continuous_periodicLiftTorus (continuous_sobolev1RealFun v₁)
            (periodic_sobolev1RealFun v₁))).toLp (periodicLiftTorus L _) :
          UnitAddTorus (Fin 1) → ℝ) z
      rw [hz1, hz2]
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z 0)
      have hz_eq : z = fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle) := by
        ext i; rw [Subsingleton.elim i 0, ← hr]; congr 1; field_simp [hL.out.ne']
      rw [hz_eq, periodicLiftTorus_apply hL.out hper_rhs,
        periodicLiftTorus_apply hL.out (periodic_sobolev1RealFun _)]
    have hlow_eq : PeriodicSobolev.toLower (by omega : 0 ≤ 1) p₁ =
        (α / β) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) v₁ := by
      rw [← perToL2_sobolev1RealFun p₁, ← perToL2_sobolev1RealFun v₁, hperToL2_eq, hperToL2_smul]
    apply PeriodicSobolev.ext
    have hlow_val := congrArg PeriodicSobolev.val hlow_eq; dsimp only [p₁, v₁] at hlow_val
    simpa only [PeriodicSobolev.val_toLower, PeriodicSobolev.val_smul] using hlow_val
  · rintro ⟨α, rfl⟩; rw [lameOpL1_smul, lameOpL1_lameFun1HPer2, smul_zero]

end Papers.arxiv_2506_05547
