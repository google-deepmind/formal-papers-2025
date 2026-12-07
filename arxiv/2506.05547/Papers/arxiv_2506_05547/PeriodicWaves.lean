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

public import PaperLib.Analysis.SpecialFunctions.CompleteElliptic.Basic
public import Papers.arxiv_2506_05547.Defs

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Snoidal Periodic Traveling Waves and ODE Verification for `arXiv:2506.05547`

This module formalizes torus lifting of smooth periodic functions, the explicit snoidal periodic
traveling wave `h(x)` and dispersion speed `\omega(k)` of the cubic Klein–Gordon ($\phi^4$)
equation `-\omega h'' - h + h^3 = 0`, and the pointwise, weak, and operator forms of the
traveling-wave ODE in `klein-gordon-cubic4.tex`
(Sections 1 and 3.1, lines 170–187 and 550–585).

## Main declarations

* `Papers.«arxiv-2506.05547».periodicLiftTorus`, `smoothPeriodicToHPer`,
  `dxCLM_smoothPeriodicToHPer`: torus lifting and Sobolev regularity of $C^\infty$ $L$-periodic
  functions.
* `Papers.«arxiv-2506.05547».snoidalWaveSpeedSq`, `snoidalWaveFun`: explicit snoidal periodic wave
  `h(x) = (\sqrt{2} k / \sqrt{k^2 + 1}) \mathrm{sn}(4 K(k) x / L; k)` and dispersion speed
  `\omega(k) = L^2 / (16 K(k)^2 (1 + k^2))` (`\eqref{Sol2}`, `\eqref{ccn}`, `\eqref{travSG8}`,
  `\eqref{speed1}`).
* `Papers.«arxiv-2506.05547».snoidalWaveFun_periodic`, `snoidalWaveFun_neg`,
  `integral_snoidalWaveFun_eq_zero`, `contDiff_jacobiSn`, `contDiff_snoidalWaveFun`,
  `snoidalWaveCont`, `snoidalWaveHPer`: periodicity, oddness, zero spatial mean, smoothness,
  continuous torus representative, and zero-mean Sobolev element in `H^m_{\mathrm{per}, m}([0, L])`.
* `Papers.«arxiv-2506.05547».snoidalWave_solves_ode`, `snoidalWave_weak_ode`,
  `snoidalWave_linearizedOpL1_eq`, `snoidalWave_linearizedOpL1_deriv_eq_zero`: pointwise, weak,
  and operator forms of the traveling-wave ODE (`\eqref{KF3}`, `\eqref{travSG1}`,
  `\eqref{travSG4}`–`\eqref{travSG7}`).

## Source correspondence

* `klein-gordon-cubic4.tex`:
  * Section 1 (`\eqref{KF3}`, `\eqref{Sol2}`, `\eqref{ccn}`, lines 170–187):
    `snoidalWaveSpeedSq`, `snoidalWaveFun`, `snoidalWaveFun_periodic`, `snoidalWaveFun_neg`,
    `integral_snoidalWaveFun_eq_zero`.
  * Section 3.1 (`\eqref{travSG1}`–`\eqref{speed1}`, lines 550–585):
    `hasDerivAt_snoidalWaveFun`, `second_deriv_snoidalWaveFun`, `snoidalWave_solves_ode`,
    `snoidalWave_linearizedOpL1_eq`, `snoidalWave_linearizedOpL1_deriv_eq_zero`,
    `snoidalWave_weak_ode`.

## Formalization notes

None in this module; see `Papers.«arxiv-2506.05547».Errata` and
`Papers.«arxiv-2506.05547».SnoidalCurve`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### 1. Torus Lifting and Periodic Sobolev Regularity of Smooth Functions -/

section SmoothTorusLift

/-- Lift an $L$-periodic function $f : \mathbb{R} \to \mathbb{R}$ to the unit 1-torus
`UnitAddTorus (Fin 1)` via $z \mapsto f(L \cdot \mathrm{liftIco}(z_0))$. -/
def periodicLiftTorus (L : ℝ) (f : ℝ → ℝ) : UnitAddTorus (Fin 1) → ℝ :=
  fun z ↦ AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ f (L * t)) (z 0)

/-- Evaluation of `periodicLiftTorus L f` at the torus projection of $x / L$ recovers $f(x)$
whenever $f$ is $L$-periodic and $L > 0$. -/
theorem periodicLiftTorus_apply {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : Function.Periodic f L)
    (x : ℝ) :
    periodicLiftTorus L f (fun _ ↦ ((x / L : ℝ) : UnitAddCircle)) = f x := by
  have hfract_mem : Int.fract (x / L) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hquot : ((x / L : ℝ) : UnitAddCircle) = ((Int.fract (x / L) : ℝ) : UnitAddCircle) := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    have hsub : x / L - Int.fract (x / L) = (⌊x / L⌋ : ℤ) • (1 : ℝ) := by
      rw [Int.fract, zsmul_eq_mul, mul_one, sub_sub_cancel]
    rw [hsub]
    exact AddSubgroup.zsmul_mem_zmultiples _ _
  simp only [periodicLiftTorus, hquot, AddCircle.liftIco_coe_apply hfract_mem]
  have harg : L * Int.fract (x / L) = x - (⌊x / L⌋ : ℤ) • L := by
    rw [Int.fract, zsmul_eq_mul]
    field_simp [hL.ne']
  rw [harg]
  exact hf.sub_zsmul_eq ⌊x / L⌋

private theorem exists_torus_eq_div {L : ℝ} (hL : 0 < L) (z : UnitAddTorus (Fin 1)) :
    ∃ r : ℝ, z = fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle) := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z 0)
  refine ⟨r, ?_⟩
  ext i
  rw [Subsingleton.elim i 0, ← hr]
  congr 1
  field_simp [hL.ne']

/-- `periodicLiftTorus L f` is continuous whenever $f$ is continuous and $L$-periodic. -/
theorem continuous_periodicLiftTorus {L : ℝ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f L) :
    Continuous (periodicLiftTorus L f) := by
  have hclosed : (fun t : ℝ ↦ f (L * t)) 0 = (fun t : ℝ ↦ f (L * t)) (0 + 1) := by
    simp only [mul_zero, zero_add, mul_one]
    simpa only [zero_add] using (hf_per 0).symm
  have hcont : ContinuousOn (fun t : ℝ ↦ f (L * t)) (Set.Icc 0 (0 + 1)) :=
    (hf_cont.comp (continuous_const.mul continuous_id)).continuousOn
  exact (AddCircle.liftIco_continuous hclosed hcont).comp (continuous_apply 0)

/-- Bundled continuous function on `UnitAddTorus (Fin 1)` induced by a continuous $L$-periodic
function on $\mathbb{R}$. -/
def periodicLiftTorusCont (L : ℝ) (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f L) :
    C(UnitAddTorus (Fin 1), ℝ) :=
  ⟨periodicLiftTorus L f, continuous_periodicLiftTorus hf_cont hf_per⟩

/-- The integral of `periodicLiftTorus L f` over `UnitAddTorus (Fin 1)` with respect to
`periodicBoxMeasure 1 L` equals $\int_0^L f(x)\,dx$. -/
theorem integral_periodicLiftTorus_eq {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (_hf_cont : Continuous f) :
    ∫ z : UnitAddTorus (Fin 1), periodicLiftTorus L f z ∂(periodicBoxMeasure 1 L) =
      ∫ x in (0 : ℝ)..L, f x := by
  rw [integral_periodicBoxMeasure_real hL.le]
  have hvol : ∫ z : UnitAddTorus (Fin 1), periodicLiftTorus L f z =
      ∫ x in (0 : ℝ)..1, f (L * x) := by
    have huniq := volume_preserving_funUnique (Fin 1) UnitAddCircle
    have h1 : ∫ z : UnitAddTorus (Fin 1),
          AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ f (L * t)) (z 0) =
        ∫ u : UnitAddCircle,
          AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ f (L * t)) u :=
      huniq.integral_comp' (fun u : UnitAddCircle ↦
        AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ f (L * t)) u)
    have h2 : ∫ x in (0 : ℝ)..(0 + 1),
          AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ f (L * t)) (x : UnitAddCircle) =
        ∫ u : UnitAddCircle,
          AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ f (L * t)) u :=
      (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 0 + 1)).trans
        (AddCircle.integral_preimage (1 : ℝ) 0
          (AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ f (L * t))))
    dsimp only [periodicLiftTorus]
    rw [h1, ← h2, zero_add]
    exact intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx ↦
      AddCircle.liftIco_coe_apply (Ioo_subset_Ico_self (by simpa using hx))
  rw [hvol, intervalIntegral.integral_comp_mul_left (fun x ↦ f x) hL.ne', mul_zero, mul_one,
    smul_eq_mul, pow_one, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

/-- The derivative of a $C^\infty$ real function is $C^\infty$. -/
theorem contDiff_deriv_of_top {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv f) := by
  rw [contDiff_infty]
  intro n
  have h1 : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f :=
    hf.of_le (WithTop.coe_le_coe.2 le_top)
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at h1
  exact h1.2.2

/-- The derivative of an $L$-periodic real function is $L$-periodic. -/
theorem periodic_deriv {f : ℝ → ℝ} {L : ℝ} (hf : Function.Periodic f L) :
    Function.Periodic (deriv f) L := by
  intro x
  have hfun : (fun y ↦ f (y + L)) = f := funext hf
  have hderiv := congrFun (congrArg deriv hfun) x
  simpa only [deriv_comp_add_const] using hderiv

/-- Any $n$-th power of an $L$-periodic real function is $L$-periodic. -/
theorem periodic_pow {f : ℝ → ℝ} {L : ℝ} (hf : Function.Periodic f L) (n : ℕ) :
    Function.Periodic (fun x ↦ f x ^ n) L := fun x ↦ by
  dsimp only
  rw [hf x]

/-- Any continuous function on `UnitAddTorus (Fin 1)` belongs to
$L^2(\mathrm{periodicBoxMeasure})$. -/
theorem memLp_periodicBoxMeasure {L : ℝ} {g : UnitAddTorus (Fin 1) → ℝ}
    (hg : Continuous g) :
    MemLp g 2 (periodicBoxMeasure 1 L) :=
  hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private theorem contDiff_periodicLiftTorus_real {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hf_per : Function.Periodic f L) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin 1 → ℝ ↦
      periodicLiftTorus L f fun i ↦ (x i : UnitAddCircle) := by
  have heq : (fun x : Fin 1 → ℝ ↦ periodicLiftTorus L f fun i ↦ (x i : UnitAddCircle)) =
      fun x : Fin 1 → ℝ ↦ f (L * x 0) := by
    ext x
    have hsub : (fun i : Fin 1 ↦ (x i : UnitAddCircle)) =
        fun _ ↦ (((L * x 0) / L : ℝ) : UnitAddCircle) := by
      ext i; rw [Subsingleton.elim i 0]; congr 1; field_simp [hL.ne']
    rw [hsub, periodicLiftTorus_apply hL hf_per]
  rw [heq]
  exact hf_diff.comp (contDiff_const.mul (contDiff_pi.1 contDiff_id 0))

/-- Any $C^\infty$ $L$-periodic function belongs to `PeriodicSobolev 1 L m` for every
$m \in \mathbb{N}$. -/
theorem memPeriodicSobolev_of_contDiff {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hf_per : Function.Periodic f L) (m : ℕ) :
    MemPeriodicSobolev L m
      ((memLp_periodicBoxMeasure (L := L)
        (continuous_periodicLiftTorus hf_diff.continuous hf_per)).toLp
        (periodicLiftTorus L f)) := by
  let g : UnitAddTorus (Fin 1) → ℝ := periodicLiftTorus L f
  let u := (memLp_periodicBoxMeasure (L := L)
    (continuous_periodicLiftTorus hf_diff.continuous hf_per)).toLp g
  have hae : (u : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] g :=
    (ae_periodicBoxMeasure_iff hL).1
      (memLp_periodicBoxMeasure (L := L)
        (continuous_periodicLiftTorus hf_diff.continuous hf_per)).coeFn_toLp
  have hliftC : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) fun x : Fin 1 → ℝ ↦
      ((g fun i ↦ (x i : UnitAddCircle) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      ((contDiff_periodicLiftTorus_real hL hf_diff hf_per).of_le
        (WithTop.coe_le_coe.2 le_top))
  obtain ⟨C, hC⟩ := TauCeti.UnitAddTorus.exists_pow_mul_norm_mFourierCoeff_le
    (f := fun z : UnitAddTorus (Fin 1) ↦ (g z : ℂ)) (k := m + 1) hliftC
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  rw [memPeriodicSobolev_iff]
  let A : ℝ := (1 + (2 * Real.pi / L) ^ 2) ^ m * C ^ 2
  have hsum_dom : Summable fun n : Fin 1 → ℤ ↦ A * ‖n‖ ^ (-2 : ℝ) :=
    (TauCeti.summable_pi_int_norm_rpow (d := Fin 1) (-2) (by norm_num)).mul_left A
  refine Summable.of_norm_bounded_eventually hsum_dom ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : Fin 1 → ℤ)).subset fun n hn ↦ ?_
  rw [Set.mem_ofPred_eq] at hn
  change n = 0
  by_contra hn0
  have hn : ¬‖(1 + periodicFreqSq L n) ^ m *
      (torusCosCoeff u n ^ 2 + torusSinCoeff u n ^ 2)‖ ≤ A * ‖n‖ ^ (-2 : ℝ) := hn
  rw [Real.norm_of_nonneg
    (mul_nonneg (one_add_periodicFreqSq_pow_pos L m n).le (by positivity))] at hn
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.2 hn0
  have hn_ge1 : (1 : ℝ) ≤ ‖n‖ := by
    have h0 : n 0 ≠ 0 := fun h0 ↦ hn0 (by ext i; rw [Subsingleton.elim i 0]; exact h0)
    have habs : (1 : ℝ) ≤ |(n 0 : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have hle : |(n 0 : ℝ)| ≤ ‖n‖ := by
      simpa [Int.norm_eq_abs, Int.cast_abs] using norm_le_pi_norm n 0
    linarith
  have hcoeff_sq : torusCosCoeff u n ^ 2 + torusSinCoeff u n ^ 2 =
      ‖mFourierCoeff (fun z ↦ (g z : ℂ)) n‖ ^ 2 := by
    rw [torusCosCoeff_congr_ae hae n, torusSinCoeff_congr_ae hae n]
    have hint : Integrable (fun z : UnitAddTorus (Fin 1) ↦ mFourier (-n) z • (g z : ℂ)) :=
      ((mFourier (-n)).continuous.smul (Complex.continuous_ofReal.comp
        (continuous_periodicLiftTorus hf_diff.continuous hf_per))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hre : torusCosCoeff g n = (mFourierCoeff (fun z ↦ (g z : ℂ)) n).re := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, torusCosCoeff_def]
      change _ = Complex.reCLM (∫ z, mFourier (-n) z • (g z : ℂ))
      rw [← Complex.reCLM.integral_comp_comm hint]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [smul_eq_mul])
    have him : torusSinCoeff g n = (mFourierCoeff (fun z ↦ (g z : ℂ)) n).im := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, torusSinCoeff_def]
      change _ = Complex.imCLM (∫ z, mFourier (-n) z • (g z : ℂ))
      rw [← Complex.imCLM.integral_comp_comm hint]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [smul_eq_mul])
    rw [hre, him, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hfreq_le : (1 + periodicFreqSq L n) ^ m ≤
      (1 + (2 * Real.pi / L) ^ 2) ^ m * ‖n‖ ^ (2 * m) := by
    have h1 : 1 + periodicFreqSq L n ≤ (1 + (2 * Real.pi / L) ^ 2) * ‖n‖ ^ 2 := by
      rw [periodicFreqSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hle : |(n 0 : ℝ)| ≤ ‖n‖ := by
        simpa [Int.norm_eq_abs, Int.cast_abs] using norm_le_pi_norm n 0
      have hsq : (n 0 : ℝ) ^ 2 ≤ ‖n‖ ^ 2 := by nlinarith [sq_abs (n 0 : ℝ), abs_nonneg (n 0 : ℝ)]
      have hnsq : (2 * Real.pi * (n 0 : ℝ) / L) ^ 2 ≤ (2 * Real.pi / L) ^ 2 * ‖n‖ ^ 2 := by
        calc
          (2 * Real.pi * (n 0 : ℝ) / L) ^ 2 = (2 * Real.pi / L) ^ 2 * (n 0 : ℝ) ^ 2 := by ring
          _ ≤ (2 * Real.pi / L) ^ 2 * ‖n‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      nlinarith [sq_nonneg (2 * Real.pi / L)]
    calc
      (1 + periodicFreqSq L n) ^ m ≤ ((1 + (2 * Real.pi / L) ^ 2) * ‖n‖ ^ 2) ^ m :=
        pow_le_pow_left₀ (by rw [periodicFreqSq_def]; positivity) h1 m
      _ = (1 + (2 * Real.pi / L) ^ 2) ^ m * ‖n‖ ^ (2 * m) := by rw [mul_pow, ← pow_mul]
  have hnorm_decay : ‖n‖ ^ (2 * m) * ‖mFourierCoeff (fun z ↦ (g z : ℂ)) n‖ ^ 2 ≤
      C ^ 2 * ‖n‖ ^ (-2 : ℝ) := by
    have hCn_sq : (‖n‖ ^ (m + 1) * ‖mFourierCoeff (fun z ↦ (g z : ℂ)) n‖) ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hC n) 2
    have hpow_eq : (‖n‖ ^ (m + 1) * ‖mFourierCoeff (fun z ↦ (g z : ℂ)) n‖) ^ 2 =
        (‖n‖ ^ (2 * m) * ‖mFourierCoeff (fun z ↦ (g z : ℂ)) n‖ ^ 2) * ‖n‖ ^ 2 := by
      have hexp : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [mul_pow, ← pow_mul, mul_comm (m + 1) 2, hexp, pow_add]; ring
    rw [hpow_eq] at hCn_sq
    have hrpow : ‖n‖ ^ (-2 : ℝ) = (‖n‖ ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast]
    rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hn_pos)]
    exact hCn_sq
  exact hn (by
    calc
      (1 + periodicFreqSq L n) ^ m * (torusCosCoeff u n ^ 2 + torusSinCoeff u n ^ 2)
        = (1 + periodicFreqSq L n) ^ m * ‖mFourierCoeff (fun z ↦ (g z : ℂ)) n‖ ^ 2 := by
            rw [hcoeff_sq]
      _ ≤ ((1 + (2 * Real.pi / L) ^ 2) ^ m * ‖n‖ ^ (2 * m)) *
            ‖mFourierCoeff (fun z ↦ (g z : ℂ)) n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfreq_le (sq_nonneg _)
      _ = (1 + (2 * Real.pi / L) ^ 2) ^ m *
            (‖n‖ ^ (2 * m) * ‖mFourierCoeff (fun z ↦ (g z : ℂ)) n‖ ^ 2) := by ring
      _ ≤ A * ‖n‖ ^ (-2 : ℝ) := by
          dsimp [A]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hnorm_decay (by positivity))

/-- Embed a $C^\infty$ $L$-periodic function on $\mathbb{R}$ into `HPer L m`. -/
def smoothPeriodicToHPer (L : ℝ) [hL : Fact (0 < L)] (f : ℝ → ℝ)
    (hf_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hf_per : Function.Periodic f L) (m : ℕ) :
    HPer L m :=
  ⟨(memLp_periodicBoxMeasure (L := L)
      (continuous_periodicLiftTorus hf_diff.continuous hf_per)).toLp (periodicLiftTorus L f),
    memPeriodicSobolev_of_contDiff hL.out hf_diff hf_per m⟩

/-- Almost-everywhere evaluation of `smoothPeriodicToHPer`. -/
theorem smoothPeriodicToHPer_val_ae_eq {L : ℝ} [Fact (0 < L)] (f : ℝ → ℝ)
    (hf_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hf_per : Function.Periodic f L) (m : ℕ) :
    ((smoothPeriodicToHPer L f hf_diff hf_per m).val : UnitAddTorus (Fin 1) → ℝ)
      =ᵐ[periodicBoxMeasure 1 L] periodicLiftTorus L f :=
  (memLp_periodicBoxMeasure (L := L)
    (continuous_periodicLiftTorus hf_diff.continuous hf_per)).coeFn_toLp

/-- Spatial derivative `dxCLM L m` commutes with `smoothPeriodicToHPer` and classical `deriv`. -/
theorem dxCLM_smoothPeriodicToHPer {L : ℝ} [hL : Fact (0 < L)] {f : ℝ → ℝ}
    (hf_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hf_per : Function.Periodic f L) (m : ℕ) :
    dxCLM L m (smoothPeriodicToHPer L f hf_diff hf_per (m + 1)) =
      smoothPeriodicToHPer L (deriv f) (contDiff_deriv_of_top hf_diff)
        (periodic_deriv hf_per) m := by
  apply PeriodicSobolev.ext
  let F : UnitAddTorus (Fin 1) → ℂ := fun z ↦ (periodicLiftTorus L f z : ℂ)
  let G : UnitAddTorus (Fin 1) → ℂ := fun z ↦ ((L * periodicLiftTorus L (deriv f) z : ℝ) : ℂ)
  have hFc : Continuous F :=
    Complex.continuous_ofReal.comp (continuous_periodicLiftTorus hf_diff.continuous hf_per)
  have hGc : Continuous G :=
    Complex.continuous_ofReal.comp
      (continuous_const.mul
        (continuous_periodicLiftTorus (contDiff_deriv_of_top hf_diff).continuous
          (periodic_deriv hf_per)))
  have hderiv (z : UnitAddTorus (Fin 1)) :
      HasDerivAt (fun t : ℝ ↦ F (z + fun _ : Fin 1 ↦ ((t * 1 : ℝ) : UnitAddCircle))) (G z) 0 := by
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z 0)
    let x₀ : ℝ := L * r
    have hz0 : z 0 = ((x₀ / L : ℝ) : UnitAddCircle) := by
      rw [← hr]; congr 1; dsimp [x₀]; field_simp [hL.out.ne']
    have hev : (fun t : ℝ ↦ F (z + fun _ : Fin 1 ↦ ((t * 1 : ℝ) : UnitAddCircle))) =
        fun t : ℝ ↦ (f (x₀ + L * t) : ℂ) := by
      ext t
      have harg : (z + fun _ : Fin 1 ↦ ((t * 1 : ℝ) : UnitAddCircle)) =
          fun _ : Fin 1 ↦ (((x₀ + L * t) / L : ℝ) : UnitAddCircle) := by
        ext i; rw [Subsingleton.elim i 0]
        change z 0 + ((t * 1 : ℝ) : UnitAddCircle) = (((x₀ + L * t) / L : ℝ) : UnitAddCircle)
        rw [hz0, mul_one, ← QuotientAddGroup.mk_add]; congr 1; field_simp [hL.out.ne']
      dsimp only [F]; rw [harg, periodicLiftTorus_apply hL.out hf_per]
    rw [hev]
    have hline : HasDerivAt (fun t : ℝ ↦ f (x₀ + L * t)) (deriv f x₀ * L) 0 := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ x₀ + L * t) L 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul L).const_add x₀
      have hd2 : HasDerivAt f (deriv f (x₀ + L * 0)) (x₀ + L * 0) :=
        (hf_diff.differentiable (by simp) (x₀ + L * 0)).hasDerivAt
      have hcomp : HasDerivAt (fun t : ℝ ↦ f (x₀ + L * t)) (deriv f (x₀ + L * 0) * L) 0 :=
        hd2.comp (0 : ℝ) hd1
      simpa only [mul_zero, add_zero] using hcomp
    have hG_eq : G z = Complex.ofRealCLM (deriv f x₀ * L) := by
      have hz_eq : z = fun _ : Fin 1 ↦ ((x₀ / L : ℝ) : UnitAddCircle) := by
        ext i; rw [Subsingleton.elim i 0]; exact hz0
      dsimp only [G]; rw [hz_eq, periodicLiftTorus_apply hL.out (periodic_deriv hf_per)]
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]; ring
    rw [hG_eq]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have hae_f := (ae_periodicBoxMeasure_iff hL.out).1
    (smoothPeriodicToHPer_val_ae_eq f hf_diff hf_per (m + 1))
  have hae_df := (ae_periodicBoxMeasure_iff hL.out).1
    (smoothPeriodicToHPer_val_ae_eq (deriv f) (contDiff_deriv_of_top hf_diff)
      (periodic_deriv hf_per) m)
  refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_)
  · have hre := congrArg Complex.re
      (TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt hFc hGc hderiv n)
    have hmG_re : (mFourierCoeff G n).re =
        L * torusCosCoeff (smoothPeriodicToHPer L (deriv f)
          (contDiff_deriv_of_top hf_diff) (periodic_deriv hf_per) m).val n := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, torusCosCoeff_congr_ae hae_df n,
        torusCosCoeff_def]
      have hint : Integrable (fun z : UnitAddTorus (Fin 1) ↦ mFourier (-n) z • G z) :=
        ((mFourier (-n)).continuous.smul hGc).integrable_of_hasCompactSupport (.of_compactSpace _)
      change Complex.reCLM (∫ z, mFourier (-n) z • G z) = _
      rw [← Complex.reCLM.integral_comp_comm hint, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [G, Complex.reCLM_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]; ring
    have hmF_im : (mFourierCoeff F n).im =
        torusSinCoeff (smoothPeriodicToHPer L f hf_diff hf_per (m + 1)).val n := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, torusSinCoeff_congr_ae hae_f n,
        torusSinCoeff_def]
      have hint : Integrable (fun z : UnitAddTorus (Fin 1) ↦ mFourier (-n) z • F z) :=
        ((mFourier (-n)).continuous.smul hFc).integrable_of_hasCompactSupport (.of_compactSpace _)
      change Complex.imCLM (∫ z, mFourier (-n) z • F z) = _
      rw [← Complex.imCLM.integral_comp_comm hint]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [F, Complex.imCLM_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add]
    have hrhs_re : ((2 * ↑Real.pi * Complex.I * ∑ i : Fin 1, (n i : ℂ) * ((1 : ℝ) : ℂ)) •
        mFourierCoeff F n).re = -(2 * Real.pi * (n 0 : ℝ)) * (mFourierCoeff F n).im := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Complex.ofReal_one,
        mul_one, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
        Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hmG_re, hrhs_re, hmF_im] at hre
    rw [torusCosCoeff_dxCLM]
    have hdiv := congrArg (fun x ↦ x / L) hre
    rw [mul_div_cancel_left₀ _ hL.out.ne'] at hdiv
    rw [hdiv]; ring
  · have him := congrArg Complex.im
      (TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt hFc hGc hderiv n)
    have hmG_im : (mFourierCoeff G n).im =
        L * torusSinCoeff (smoothPeriodicToHPer L (deriv f)
          (contDiff_deriv_of_top hf_diff) (periodic_deriv hf_per) m).val n := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, torusSinCoeff_congr_ae hae_df n,
        torusSinCoeff_def]
      have hint : Integrable (fun z : UnitAddTorus (Fin 1) ↦ mFourier (-n) z • G z) :=
        ((mFourier (-n)).continuous.smul hGc).integrable_of_hasCompactSupport (.of_compactSpace _)
      change Complex.imCLM (∫ z, mFourier (-n) z • G z) = _
      rw [← Complex.imCLM.integral_comp_comm hint, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [G, Complex.imCLM_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add]; ring
    have hmF_re : (mFourierCoeff F n).re =
        torusCosCoeff (smoothPeriodicToHPer L f hf_diff hf_per (m + 1)).val n := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, torusCosCoeff_congr_ae hae_f n,
        torusCosCoeff_def]
      have hint : Integrable (fun z : UnitAddTorus (Fin 1) ↦ mFourier (-n) z • F z) :=
        ((mFourier (-n)).continuous.smul hFc).integrable_of_hasCompactSupport (.of_compactSpace _)
      change Complex.reCLM (∫ z, mFourier (-n) z • F z) = _
      rw [← Complex.reCLM.integral_comp_comm hint]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [F, Complex.reCLM_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    have hrhs_im : ((2 * ↑Real.pi * Complex.I * ∑ i : Fin 1, (n i : ℂ) * ((1 : ℝ) : ℂ)) •
        mFourierCoeff F n).im = (2 * Real.pi * (n 0 : ℝ)) * (mFourierCoeff F n).re := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Complex.ofReal_one,
        mul_one, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
        Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hmG_im, hrhs_im, hmF_re] at him
    rw [torusSinCoeff_dxCLM]
    have hdiv := congrArg (fun x ↦ x / L) him
    rw [mul_div_cancel_left₀ _ hL.out.ne'] at hdiv
    rw [hdiv]; ring

end SmoothTorusLift

/-! ### 2. Snoidal Periodic Traveling Wave (`\eqref{Sol2}`, `\eqref{ccn}`, `\eqref{travSG8}`,
`\eqref{speed1}`) -/

section SnoidalWave

/-- Dispersion relation `\eqref{ccn}` / `\eqref{speed1}` giving $\omega = 1 - c^2$ in terms of
spatial period $L$ and elliptic modulus $k$:
$$\omega(L, k) = \frac{L^2}{16 K(k)^2 (1 + k^2)}.$$ -/
def snoidalWaveSpeedSq (L k : ℝ) : ℝ :=
  L ^ 2 / (16 * TauCeti.Real.legendreK k ^ 2 * (1 + k ^ 2))

/-- Evaluation of `snoidalWaveSpeedSq`. -/
@[simp]
theorem snoidalWaveSpeedSq_apply (L k : ℝ) :
    snoidalWaveSpeedSq L k = L ^ 2 / (16 * TauCeti.Real.legendreK k ^ 2 * (1 + k ^ 2)) := by
  simp only [snoidalWaveSpeedSq]

/-- Snoidal periodic traveling wave profile `\eqref{Sol2}` / `\eqref{travSG8}`:
$$h(x) = \frac{\sqrt{2} k}{\sqrt{k^2 + 1}}
\mathrm{sn}\!\left(\frac{4 K(k)}{L} x; k\right).$$ -/
def snoidalWaveFun (L k : ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt 2 * k / Real.sqrt (k ^ 2 + 1)) *
    TauCeti.Real.jacobiSn k ((4 * TauCeti.Real.legendreK k / L) * x)

/-- Evaluation of `snoidalWaveFun`. -/
theorem snoidalWaveFun_def (L k x : ℝ) :
    snoidalWaveFun L k x =
      (Real.sqrt 2 * k / Real.sqrt (k ^ 2 + 1)) *
        TauCeti.Real.jacobiSn k ((4 * TauCeti.Real.legendreK k / L) * x) := by
  simp only [snoidalWaveFun]

/-- `snoidalWaveFun L k` is $L$-periodic for $L > 0$ and $k^2 < 1$. -/
theorem snoidalWaveFun_periodic {L k : ℝ} (hL : 0 < L) (hk : k ^ 2 < 1) :
    Function.Periodic (snoidalWaveFun L k) L := by
  intro x
  simp only [snoidalWaveFun]
  congr 1
  have harg : (4 * TauCeti.Real.legendreK k / L) * (x + L) =
      (4 * TauCeti.Real.legendreK k / L) * x + 4 * TauCeti.Real.legendreK k := by
    field_simp [hL.ne']
  rw [harg]
  exact TauCeti.Real.jacobiSn_periodic hk _

/-- `snoidalWaveFun L k` is odd in $x$. -/
theorem snoidalWaveFun_neg (L k x : ℝ) :
    snoidalWaveFun L k (-x) = -snoidalWaveFun L k x := by
  simp only [snoidalWaveFun, mul_neg, TauCeti.Real.jacobiSn_neg]

/-- `snoidalWaveFun L k` has zero spatial mean over $[0, L]$. -/
theorem integral_snoidalWaveFun_eq_zero {L k : ℝ} (hL : 0 < L) (hk : k ^ 2 < 1) :
    ∫ x in (0 : ℝ)..L, snoidalWaveFun L k x = 0 := by
  have h1 : ∫ x in (0 : ℝ)..L, snoidalWaveFun L k x =
      ∫ x in (-L)..(0 : ℝ), snoidalWaveFun L k x := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun x ↦ snoidalWaveFun L k x) L (a := -L) (b := 0)
    simp only [neg_add_cancel, zero_add] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun x _ ↦ snoidalWaveFun_periodic hL hk x
  have h2 : ∫ x in (-L)..(0 : ℝ), snoidalWaveFun L k x =
      -(∫ x in (0 : ℝ)..L, snoidalWaveFun L k x) := by
    have hneg := intervalIntegral.integral_comp_neg
      (fun x ↦ snoidalWaveFun L k x) (a := -L) (b := 0)
    simp only [neg_neg, neg_zero, snoidalWaveFun_neg, intervalIntegral.integral_neg] at hneg
    linarith
  linarith

/-- Smoothness (`ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)`) of the Jacobi elliptic sine `sn(·; k)`
for every $k \in \mathbb{R}$. -/
theorem contDiff_jacobiSn (k : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (TauCeti.Real.jacobiSn k) := by
  by_cases hk : k ^ 2 < 1
  · have hnat : ∀ n : ℕ,
        ContDiff ℝ (n : WithTop ℕ∞) (TauCeti.Real.jacobiSn k) ∧
        ContDiff ℝ (n : WithTop ℕ∞) (TauCeti.Real.jacobiCn k) ∧
        ContDiff ℝ (n : WithTop ℕ∞) (TauCeti.Real.jacobiDn k) := by
      intro n
      induction n with
      | zero =>
        rw [Nat.cast_zero, contDiff_zero, contDiff_zero, contDiff_zero]
        exact ⟨TauCeti.Real.continuous_jacobiSn k, TauCeti.Real.continuous_jacobiCn k,
          TauCeti.Real.continuous_jacobiDn k⟩
      | succ n ih =>
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv, contDiff_succ_iff_deriv,
          contDiff_succ_iff_deriv]
        have hdsn : deriv (TauCeti.Real.jacobiSn k) =
            fun u ↦ TauCeti.Real.jacobiCn k u * TauCeti.Real.jacobiDn k u :=
          funext fun u ↦ (TauCeti.Real.hasDerivAt_jacobiSn hk u).deriv
        have hdcn : deriv (TauCeti.Real.jacobiCn k) =
            fun u ↦ -TauCeti.Real.jacobiSn k u * TauCeti.Real.jacobiDn k u :=
          funext fun u ↦ (TauCeti.Real.hasDerivAt_jacobiCn hk u).deriv
        have hddn : deriv (TauCeti.Real.jacobiDn k) =
            fun u ↦ -k ^ 2 * TauCeti.Real.jacobiSn k u * TauCeti.Real.jacobiCn k u :=
          funext fun u ↦ (TauCeti.Real.hasDerivAt_jacobiDn hk u).deriv
        refine ⟨⟨fun u ↦ (TauCeti.Real.hasDerivAt_jacobiSn hk u).differentiableAt,
            fun h ↦ absurd h (by simp), by rw [hdsn]; exact ih.2.1.mul ih.2.2⟩,
          ⟨fun u ↦ (TauCeti.Real.hasDerivAt_jacobiCn hk u).differentiableAt,
            fun h ↦ absurd h (by simp), by rw [hdcn]; exact ih.1.neg.mul ih.2.2⟩,
          ⟨fun u ↦ (TauCeti.Real.hasDerivAt_jacobiDn hk u).differentiableAt,
            fun h ↦ absurd h (by simp), by rw [hddn]; exact (contDiff_const.mul ih.1).mul ih.2.1⟩⟩
    rw [contDiff_infty]
    intro n
    exact (hnat n).1
  · have ham := TauCeti.Real.jacobiAm_of_one_le_sq (le_of_not_gt hk)
    have hsn : TauCeti.Real.jacobiSn k = Real.sin := by
      ext u; rw [TauCeti.Real.jacobiSn_def, ham, id_eq]
    rw [hsn]
    exact Real.contDiff_sin

/-- Smoothness (`ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)`) of `snoidalWaveFun L k` on $\mathbb{R}$. -/
theorem contDiff_snoidalWaveFun (L k : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (snoidalWaveFun L k) :=
  contDiff_const.mul ((contDiff_jacobiSn k).comp (contDiff_const.mul contDiff_id))

/-- Continuous representative of the snoidal traveling wave on `UnitAddTorus (Fin 1)`. -/
def snoidalWaveCont (L k : ℝ) [hL : Fact (0 < L)] (hk : k ∈ Set.Ioo 0 1) :
    C(UnitAddTorus (Fin 1), ℝ) :=
  periodicLiftTorusCont L (snoidalWaveFun L k) (contDiff_snoidalWaveFun L k).continuous
    (snoidalWaveFun_periodic hL.out (by nlinarith [hk.1, hk.2]))

/-- Pointwise evaluation of `snoidalWaveCont` at the torus projection of $x / L$. -/
theorem snoidalWaveCont_apply {L k : ℝ} [hL : Fact (0 < L)] (hk : k ∈ Set.Ioo 0 1) (x : ℝ) :
    snoidalWaveCont L k hk (fun _ ↦ ((x / L : ℝ) : UnitAddCircle)) = snoidalWaveFun L k x :=
  periodicLiftTorus_apply hL.out (snoidalWaveFun_periodic hL.out (by nlinarith [hk.1, hk.2])) x

/-- Zero-mean periodic Sobolev element `snoidalWaveHPer L k hk m : HPerM L m` representing the
snoidal traveling wave in $H^m_{\mathrm{per}, m}([0, L])$. -/
def snoidalWaveHPer (L k : ℝ) [hL : Fact (0 < L)] (hk : k ∈ Set.Ioo 0 1) (m : ℕ) :
    HPerM L m :=
  have hksq : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hper := snoidalWaveFun_periodic hL.out hksq
  let u := smoothPeriodicToHPer L (snoidalWaveFun L k) (contDiff_snoidalWaveFun L k) hper m
  ⟨u, by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply]
    have hae := (ae_periodicBoxMeasure_iff hL.out).1
      (smoothPeriodicToHPer_val_ae_eq (snoidalWaveFun L k) (contDiff_snoidalWaveFun L k) hper m)
    rw [torusCosCoeff_congr_ae hae 0, torusCosCoeff_zero]
    have hint_eq := integral_periodicLiftTorus_eq hL.out (contDiff_snoidalWaveFun L k).continuous
    rw [integral_periodicBoxMeasure_real hL.out.le, integral_snoidalWaveFun_eq_zero hL.out hksq,
      pow_one] at hint_eq
    exact (mul_eq_zero.1 hint_eq).resolve_left hL.out.ne'⟩

/-- Underlying `HPer L m` element of `snoidalWaveHPer`. -/
theorem snoidalWaveHPer_coe {L k : ℝ} [hL : Fact (0 < L)] (hk : k ∈ Set.Ioo 0 1) (m : ℕ) :
    (snoidalWaveHPer L k hk m).1 =
      smoothPeriodicToHPer L (snoidalWaveFun L k) (contDiff_snoidalWaveFun L k)
        (snoidalWaveFun_periodic hL.out (by nlinarith [hk.1, hk.2])) m := by
  simp only [snoidalWaveHPer]

/-- Almost-everywhere evaluation of `snoidalWaveHPer`. -/
theorem snoidalWaveHPer_val_ae_eq {L k : ℝ} [hL : Fact (0 < L)] (hk : k ∈ Set.Ioo 0 1) (m : ℕ) :
    ((snoidalWaveHPer L k hk m).1.val : UnitAddTorus (Fin 1) → ℝ)
      =ᵐ[periodicBoxMeasure 1 L] snoidalWaveCont L k hk :=
  smoothPeriodicToHPer_val_ae_eq (snoidalWaveFun L k) (contDiff_snoidalWaveFun L k)
    (snoidalWaveFun_periodic hL.out (by nlinarith [hk.1, hk.2])) m

end SnoidalWave

/-! ### 3. Traveling-Wave ODE Verification (`\eqref{KF3}`, `\eqref{travSG1}`,
`\eqref{travSG4}`–`\eqref{travSG7}`) -/

section SnoidalODE

/-- First derivative of `snoidalWaveFun L k` for $k^2 < 1$. -/
theorem hasDerivAt_snoidalWaveFun {L k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    HasDerivAt (snoidalWaveFun L k)
      ((Real.sqrt 2 * k / Real.sqrt (k ^ 2 + 1)) * (4 * TauCeti.Real.legendreK k / L) *
        TauCeti.Real.jacobiCn k ((4 * TauCeti.Real.legendreK k / L) * x) *
        TauCeti.Real.jacobiDn k ((4 * TauCeti.Real.legendreK k / L) * x)) x := by
  let a : ℝ := Real.sqrt 2 * k / Real.sqrt (k ^ 2 + 1)
  let b : ℝ := 4 * TauCeti.Real.legendreK k / L
  have hb : HasDerivAt (fun t : ℝ ↦ b * t) b x := by
    simpa using (hasDerivAt_id x).const_mul b
  have hsn : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.jacobiSn k (b * t))
      (TauCeti.Real.jacobiCn k (b * x) * TauCeti.Real.jacobiDn k (b * x) * b) x :=
    (TauCeti.Real.hasDerivAt_jacobiSn hk (b * x)).comp x hb
  have hmul : HasDerivAt (fun t : ℝ ↦ a * TauCeti.Real.jacobiSn k (b * t))
      (a * (TauCeti.Real.jacobiCn k (b * x) * TauCeti.Real.jacobiDn k (b * x) * b)) x :=
    hsn.const_mul a
  have heq : (fun t : ℝ ↦ a * TauCeti.Real.jacobiSn k (b * t)) = snoidalWaveFun L k := rfl
  rw [heq] at hmul
  convert hmul using 1
  dsimp only [a, b]; ring

/-- Second derivative formula `\eqref{travSG4}`–`\eqref{travSG5}` for `snoidalWaveFun L k`. -/
theorem second_deriv_snoidalWaveFun {L k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    deriv (deriv (snoidalWaveFun L k)) x =
      -(Real.sqrt 2 * k / Real.sqrt (k ^ 2 + 1)) * (4 * TauCeti.Real.legendreK k / L) ^ 2 *
        TauCeti.Real.jacobiSn k ((4 * TauCeti.Real.legendreK k / L) * x) *
        (1 + k ^ 2 - 2 * k ^ 2 *
          TauCeti.Real.jacobiSn k ((4 * TauCeti.Real.legendreK k / L) * x) ^ 2) := by
  let a : ℝ := Real.sqrt 2 * k / Real.sqrt (k ^ 2 + 1)
  let b : ℝ := 4 * TauCeti.Real.legendreK k / L
  have hderiv1 : deriv (snoidalWaveFun L k) =
      fun t ↦ (a * b) * (TauCeti.Real.jacobiCn k (b * t) * TauCeti.Real.jacobiDn k (b * t)) :=
    funext fun t ↦ (hasDerivAt_snoidalWaveFun (L := L) hk t).deriv.trans
      (by dsimp only [a, b]; ring)
  rw [hderiv1]
  let u : ℝ := b * x
  have hb : HasDerivAt (fun t : ℝ ↦ b * t) b x := by
    simpa using (hasDerivAt_id x).const_mul b
  have hcn := (TauCeti.Real.hasDerivAt_jacobiCn hk u).comp x hb
  have hdn := (TauCeti.Real.hasDerivAt_jacobiDn hk u).comp x hb
  have hprod : HasDerivAt
      (fun t ↦ (a * b) * (TauCeti.Real.jacobiCn k (b * t) * TauCeti.Real.jacobiDn k (b * t)))
      ((a * b) * ((-TauCeti.Real.jacobiSn k u * TauCeti.Real.jacobiDn k u * b) *
        TauCeti.Real.jacobiDn k u +
        TauCeti.Real.jacobiCn k u *
          (-k ^ 2 * TauCeti.Real.jacobiSn k u * TauCeti.Real.jacobiCn k u * b))) x :=
    (hcn.mul hdn).const_mul (a * b)
  rw [hprod.deriv]
  have hdn_sq := TauCeti.Real.jacobiDn_sq hk.le u
  have hcn_sq : TauCeti.Real.jacobiCn k u ^ 2 = 1 - TauCeti.Real.jacobiSn k u ^ 2 := by
    linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k u]
  dsimp only [a, b, u]
  calc
    (Real.sqrt 2 * k / Real.sqrt (k ^ 2 + 1) * (4 * TauCeti.Real.legendreK k / L)) *
        ((-TauCeti.Real.jacobiSn k (4 * TauCeti.Real.legendreK k / L * x) *
          TauCeti.Real.jacobiDn k (4 * TauCeti.Real.legendreK k / L * x) *
          (4 * TauCeti.Real.legendreK k / L)) *
        TauCeti.Real.jacobiDn k (4 * TauCeti.Real.legendreK k / L * x) +
        TauCeti.Real.jacobiCn k (4 * TauCeti.Real.legendreK k / L * x) *
        (-k ^ 2 * TauCeti.Real.jacobiSn k (4 * TauCeti.Real.legendreK k / L * x) *
          TauCeti.Real.jacobiCn k (4 * TauCeti.Real.legendreK k / L * x) *
          (4 * TauCeti.Real.legendreK k / L)))
      = -(Real.sqrt 2 * k / Real.sqrt (k ^ 2 + 1)) * (4 * TauCeti.Real.legendreK k / L) ^ 2 *
          TauCeti.Real.jacobiSn k (4 * TauCeti.Real.legendreK k / L * x) *
          (TauCeti.Real.jacobiDn k (4 * TauCeti.Real.legendreK k / L * x) ^ 2 +
            k ^ 2 * TauCeti.Real.jacobiCn k (4 * TauCeti.Real.legendreK k / L * x) ^ 2) := by ring
    _ = -(Real.sqrt 2 * k / Real.sqrt (k ^ 2 + 1)) * (4 * TauCeti.Real.legendreK k / L) ^ 2 *
          TauCeti.Real.jacobiSn k (4 * TauCeti.Real.legendreK k / L * x) *
          ((1 - k ^ 2 * TauCeti.Real.jacobiSn k (4 * TauCeti.Real.legendreK k / L * x) ^ 2) +
            k ^ 2 * (1 - TauCeti.Real.jacobiSn k (4 * TauCeti.Real.legendreK k / L * x) ^ 2)) := by
          rw [hdn_sq, hcn_sq]
    _ = -(Real.sqrt 2 * k / Real.sqrt (k ^ 2 + 1)) * (4 * TauCeti.Real.legendreK k / L) ^ 2 *
          TauCeti.Real.jacobiSn k (4 * TauCeti.Real.legendreK k / L * x) *
          (1 + k ^ 2 - 2 * k ^ 2 *
            TauCeti.Real.jacobiSn k (4 * TauCeti.Real.legendreK k / L * x) ^ 2) := by ring

/-- Pointwise traveling-wave ODE (`\eqref{KF3}`, `\eqref{travSG1}`, `\eqref{travSG6}`–
`\eqref{travSG7}`): for $L > 0$, $k \in (0, 1)$, and $\omega = \mathrm{snoidalWaveSpeedSq}\ L\ k$,
$h = \mathrm{snoidalWaveFun}\ L\ k$ satisfies $-\omega h''(x) - h(x) + h(x)^3 = 0$ for all
$x \in \mathbb{R}$. -/
theorem snoidalWave_solves_ode {L k : ℝ} (hL : 0 < L) (hk : k ∈ Set.Ioo 0 1) (x : ℝ) :
    -(snoidalWaveSpeedSq L k) * deriv (deriv (snoidalWaveFun L k)) x -
      snoidalWaveFun L k x + snoidalWaveFun L k x ^ 3 = 0 := by
  have hksq : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hksq
  have hk1 : 0 < k ^ 2 + 1 := by positivity
  rw [second_deriv_snoidalWaveFun hksq x]
  simp only [snoidalWaveFun, snoidalWaveSpeedSq]
  let a : ℝ := Real.sqrt 2 * k / Real.sqrt (k ^ 2 + 1)
  let b : ℝ := 4 * TauCeti.Real.legendreK k / L
  let S : ℝ := TauCeti.Real.jacobiSn k (b * x)
  have ha_sq : a ^ 2 = 2 * k ^ 2 / (k ^ 2 + 1) := by
    dsimp only [a]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hk1.le]
  have hcoeff1 : (L ^ 2 / (16 * TauCeti.Real.legendreK k ^ 2 * (1 + k ^ 2))) *
      b ^ 2 * (1 + k ^ 2) = 1 := by
    dsimp only [b]; field_simp [hL.ne', hK.ne', (show 1 + k ^ 2 ≠ 0 by linarith)]; ring
  have hcoeff3 : a ^ 2 - 2 * k ^ 2 *
      (L ^ 2 / (16 * TauCeti.Real.legendreK k ^ 2 * (1 + k ^ 2))) * b ^ 2 = 0 := by
    rw [ha_sq]; dsimp only [b]
    field_simp [hL.ne', hK.ne', hk1.ne', (show 1 + k ^ 2 ≠ 0 by linarith)]; ring
  change -(L ^ 2 / (16 * TauCeti.Real.legendreK k ^ 2 * (1 + k ^ 2))) *
      (-a * b ^ 2 * S * (1 + k ^ 2 - 2 * k ^ 2 * S ^ 2)) - a * S + (a * S) ^ 3 = 0
  have hfact : -(L ^ 2 / (16 * TauCeti.Real.legendreK k ^ 2 * (1 + k ^ 2))) *
      (-a * b ^ 2 * S * (1 + k ^ 2 - 2 * k ^ 2 * S ^ 2)) - a * S + (a * S) ^ 3 =
      a * S * ((L ^ 2 / (16 * TauCeti.Real.legendreK k ^ 2 * (1 + k ^ 2))) *
        b ^ 2 * (1 + k ^ 2) - 1) +
      a * S ^ 3 * (a ^ 2 - 2 * k ^ 2 *
        (L ^ 2 / (16 * TauCeti.Real.legendreK k ^ 2 * (1 + k ^ 2))) * b ^ 2) := by ring
  rw [hfact, hcoeff1, hcoeff3]; ring

/-- Almost-everywhere evaluation of `linearizedOpL1 L ω h p` on `UnitAddTorus (Fin 1)`. -/
theorem linearizedOpL1_val_ae_eq {L ω : ℝ} [Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) (p : HPer L 2) :
    ((linearizedOpL1 L ω h p).val : UnitAddTorus (Fin 1) → ℝ)
      =ᵐ[periodicBoxMeasure 1 L]
      fun z ↦ (-ω) * (dxCLM L 0 (dxCLM L 1 p)).val z - (p.val : UnitAddTorus (Fin 1) → ℝ) z +
        (3 * h z ^ 2) * (p.val : UnitAddTorus (Fin 1) → ℝ) z := by
  rw [linearizedOpL1_apply, PeriodicSobolev.val_add, PeriodicSobolev.val_sub,
    PeriodicSobolev.val_smul]
  have hpot := MemLp.coeFn_toLp ((((Lp.memLp p.val).norm.const_mul (3 * ‖h‖ ^ 2)).mono'
    ((by fun_prop : Continuous (fun x ↦ 3 * h x ^ 2)).aestronglyMeasurable.mul
      (Lp.memLp p.val).aestronglyMeasurable) (Filter.Eventually.of_forall fun z ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
        have hhz : |h z| ≤ ‖h‖ := ContinuousMap.norm_coe_le_norm h z
        have hsq : h z ^ 2 ≤ ‖h‖ ^ 2 := by
          calc
            h z ^ 2 = |h z| ^ 2 := (sq_abs (h z)).symm
            _ ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hhz 2
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
          (abs_nonneg _))))
  filter_upwards [hpot,
    Lp.coeFn_add ((-ω) • (dxCLM L 0 (dxCLM L 1 p)).val -
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p).val) _,
    Lp.coeFn_sub ((-ω) • (dxCLM L 0 (dxCLM L 1 p)).val)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p).val,
    Lp.coeFn_smul (-ω) (dxCLM L 0 (dxCLM L 1 p)).val] with z hz1 hz2 hz3 hz4
  have hpot' : ((MemLp.toLp ((fun x ↦ 3 * h x ^ 2) * (p.val : UnitAddTorus (Fin 1) → ℝ))
      (((Lp.memLp p.val).norm.const_mul (3 * ‖h‖ ^ 2)).mono'
        ((by fun_prop : Continuous (fun x ↦ 3 * h x ^ 2)).aestronglyMeasurable.mul
          (Lp.memLp p.val).aestronglyMeasurable) (Filter.Eventually.of_forall fun z ↦ by
            rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
            have hhz : |h z| ≤ ‖h‖ := ContinuousMap.norm_coe_le_norm h z
            have hsq : h z ^ 2 ≤ ‖h‖ ^ 2 := by
              calc
                h z ^ 2 = |h z| ^ 2 := (sq_abs (h z)).symm
                _ ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hhz 2
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
              (abs_nonneg _)))) : UnitAddTorus (Fin 1) → ℝ) z =
      3 * h z ^ 2 * (p.val : UnitAddTorus (Fin 1) → ℝ) z :=
    hz1.trans (Pi.mul_apply _ _ z)
  rw [hz2, Pi.add_apply, hz3, Pi.sub_apply, hz4, Pi.smul_apply, smul_eq_mul,
    PeriodicSobolev.val_toLower]
  erw [hpot']

/-- Operator form of the snoidal wave ODE on `UnitAddTorus (Fin 1)`: applying
`linearizedOpL1 L (snoidalWaveSpeedSq L k) (snoidalWaveCont L k hk)` to the snoidal wave equals
$2 h^3$ in `L2Per L`. -/
theorem snoidalWave_linearizedOpL1_eq {L k : ℝ} [hL : Fact (0 < L)] (hk : k ∈ Set.Ioo 0 1) :
    linearizedOpL1 L (snoidalWaveSpeedSq L k) (snoidalWaveCont L k hk)
      (snoidalWaveHPer L k hk 2).1 =
    (2 : ℝ) • smoothPeriodicToHPer L (fun x ↦ snoidalWaveFun L k x ^ 3)
      ((contDiff_snoidalWaveFun L k).pow 3)
      (periodic_pow (snoidalWaveFun_periodic hL.out (by nlinarith [hk.1, hk.2])) 3) 0 := by
  have hksq : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hper := snoidalWaveFun_periodic hL.out hksq
  have hdiff := contDiff_snoidalWaveFun L k
  let hcubed := smoothPeriodicToHPer L (fun x ↦ snoidalWaveFun L k x ^ 3)
    (hdiff.pow 3) (periodic_pow hper 3) 0
  apply PeriodicSobolev.ext
  apply Lp.ext
  have hdx2 : dxCLM L 0 (dxCLM L 1 (snoidalWaveHPer L k hk 2).1) =
      smoothPeriodicToHPer L (deriv (deriv (snoidalWaveFun L k)))
        (contDiff_deriv_of_top (contDiff_deriv_of_top hdiff))
        (periodic_deriv (periodic_deriv hper)) 0 := by
    change dxCLM L 0 (dxCLM L 1 (smoothPeriodicToHPer L (snoidalWaveFun L k) hdiff hper 2)) = _
    rw [dxCLM_smoothPeriodicToHPer hdiff hper 1,
      dxCLM_smoothPeriodicToHPer (contDiff_deriv_of_top hdiff) (periodic_deriv hper) 0]
  have hae1 := smoothPeriodicToHPer_val_ae_eq (deriv (deriv (snoidalWaveFun L k)))
    (contDiff_deriv_of_top (contDiff_deriv_of_top hdiff)) (periodic_deriv (periodic_deriv hper)) 0
  have hae2 := smoothPeriodicToHPer_val_ae_eq (snoidalWaveFun L k) hdiff hper 2
  have hae4 := smoothPeriodicToHPer_val_ae_eq (fun x ↦ snoidalWaveFun L k x ^ 3)
    (hdiff.pow 3) (periodic_pow hper 3) 0
  rw [PeriodicSobolev.val_smul (2 : ℝ) hcubed]
  filter_upwards [linearizedOpL1_val_ae_eq (ω := snoidalWaveSpeedSq L k) (snoidalWaveCont L k hk)
    (snoidalWaveHPer L k hk 2).1, Lp.coeFn_smul (2 : ℝ) hcubed.val, hae1, hae2, hae4] with
    z hL1 hsmul h1 h2 h4
  rw [hdx2] at hL1
  have h2' : ((snoidalWaveHPer L k hk 2).1.val : UnitAddTorus (Fin 1) → ℝ) z =
      periodicLiftTorus L (snoidalWaveFun L k) z := h2
  rw [hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hL1, h1, h2', h4]
  obtain ⟨r, hz_eq⟩ := exists_torus_eq_div hL.out z
  rw [hz_eq, periodicLiftTorus_apply hL.out (periodic_deriv (periodic_deriv hper)),
    periodicLiftTorus_apply hL.out hper, periodicLiftTorus_apply hL.out (periodic_pow hper 3)]
  change -(snoidalWaveSpeedSq L k) * deriv (deriv (snoidalWaveFun L k)) (L * r) -
    snoidalWaveFun L k (L * r) +
    3 * snoidalWaveCont L k hk (fun _ ↦ ((L * r / L : ℝ) : UnitAddCircle)) ^ 2 *
      snoidalWaveFun L k (L * r) = 2 * snoidalWaveFun L k (L * r) ^ 3
  rw [snoidalWaveCont_apply hk (L * r)]
  linarith [snoidalWave_solves_ode hL.out hk (L * r)]

/-- Translation mode $h'$ lies in the kernel of $\mathcal{L}_1$ on `UnitAddTorus (Fin 1)`:
`linearizedOpL1 L (snoidalWaveSpeedSq L k) (snoidalWaveCont L k hk) (dxCLM L 2 h₃) = 0`. -/
theorem snoidalWave_linearizedOpL1_deriv_eq_zero {L k : ℝ} [hL : Fact (0 < L)]
    (hk : k ∈ Set.Ioo 0 1) :
    linearizedOpL1 L (snoidalWaveSpeedSq L k) (snoidalWaveCont L k hk)
      (dxCLM L 2 (snoidalWaveHPer L k hk 3).1) = 0 := by
  have hksq : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hper := snoidalWaveFun_periodic hL.out hksq
  have hdiff := contDiff_snoidalWaveFun L k
  let h1 := deriv (snoidalWaveFun L k)
  let h2 := deriv h1
  let h3 := deriv h2
  have hdiff1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h1 := contDiff_deriv_of_top hdiff
  have hdiff2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h2 := contDiff_deriv_of_top hdiff1
  have hdiff3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h3 := contDiff_deriv_of_top hdiff2
  have hper1 : Function.Periodic h1 L := periodic_deriv hper
  have hper2 : Function.Periodic h2 L := periodic_deriv hper1
  have hper3 : Function.Periodic h3 L := periodic_deriv hper2
  have hode_deriv (x : ℝ) :
      -(snoidalWaveSpeedSq L k) * h3 x - h1 x + 3 * snoidalWaveFun L k x ^ 2 * h1 x = 0 := by
    let φ : ℝ → ℝ := fun t ↦
      -(snoidalWaveSpeedSq L k) * h2 t - snoidalWaveFun L k t + snoidalWaveFun L k t ^ 3
    have hφ0 : φ = 0 := funext fun t ↦ snoidalWave_solves_ode hL.out hk t
    have hd_φ : HasDerivAt φ
        (-(snoidalWaveSpeedSq L k) * h3 x - h1 x + 3 * snoidalWaveFun L k x ^ 2 * h1 x) x := by
      have hd1 : HasDerivAt h2 (h3 x) x := (hdiff2.differentiable (by simp) x).hasDerivAt
      have hd2 : HasDerivAt (snoidalWaveFun L k) (h1 x) x :=
        (hdiff.differentiable (by simp) x).hasDerivAt
      have hcube_d : HasDerivAt
          (fun t ↦ snoidalWaveFun L k t * snoidalWaveFun L k t * snoidalWaveFun L k t)
          ((h1 x * snoidalWaveFun L k x + snoidalWaveFun L k x * h1 x) * snoidalWaveFun L k x +
            (snoidalWaveFun L k * snoidalWaveFun L k) x * h1 x) x :=
        (hd2.mul hd2).mul hd2
      have heq3 : (fun t ↦ snoidalWaveFun L k t * snoidalWaveFun L k t * snoidalWaveFun L k t) =
          (fun t ↦ snoidalWaveFun L k t ^ 3) := funext fun t ↦ (pow_three' _).symm
      rw [heq3] at hcube_d
      have hd3 : HasDerivAt (fun t ↦ snoidalWaveFun L k t ^ 3)
          (3 * snoidalWaveFun L k x ^ 2 * h1 x) x := by
        convert hcube_d using 1
        simp only [Pi.mul_apply]; ring
      exact ((hd1.const_mul (-(snoidalWaveSpeedSq L k))).sub hd2).add hd3
    have h0 := hd_φ.deriv
    rw [hφ0, show (0 : ℝ → ℝ) = fun _ ↦ (0 : ℝ) from rfl, deriv_const] at h0
    exact h0.symm
  apply PeriodicSobolev.ext
  apply Lp.ext
  have hdx1 : dxCLM L 2 (snoidalWaveHPer L k hk 3).1 =
      smoothPeriodicToHPer L h1 hdiff1 hper1 2 :=
    dxCLM_smoothPeriodicToHPer hdiff hper 2
  have hdx3 : dxCLM L 0 (dxCLM L 1 (dxCLM L 2 (snoidalWaveHPer L k hk 3).1)) =
      smoothPeriodicToHPer L h3 hdiff3 hper3 0 := by
    rw [hdx1, dxCLM_smoothPeriodicToHPer hdiff1 hper1 1, dxCLM_smoothPeriodicToHPer hdiff2 hper2 0]
  have hae3 := smoothPeriodicToHPer_val_ae_eq h3 hdiff3 hper3 0
  have hae1 := smoothPeriodicToHPer_val_ae_eq h1 hdiff1 hper1 2
  rw [PeriodicSobolev.val_zero]
  filter_upwards [linearizedOpL1_val_ae_eq (ω := snoidalWaveSpeedSq L k) (snoidalWaveCont L k hk)
    (dxCLM L 2 (snoidalWaveHPer L k hk 3).1),
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := periodicBoxMeasure 1 L), hae3, hae1] with
    z hL1 hzero h3e h1e
  rw [hdx1]
  rw [hdx3, hdx1] at hL1
  rw [hzero]
  simp only [Pi.zero_apply]
  rw [hL1, h3e, h1e]
  obtain ⟨r, hz_eq⟩ := exists_torus_eq_div hL.out z
  rw [hz_eq, periodicLiftTorus_apply hL.out hper3, periodicLiftTorus_apply hL.out hper1]
  change -(snoidalWaveSpeedSq L k) * h3 (L * r) - h1 (L * r) +
    3 * snoidalWaveCont L k hk (fun _ ↦ ((L * r / L : ℝ) : UnitAddCircle)) ^ 2 * h1 (L * r) = 0
  rw [snoidalWaveCont_apply hk (L * r)]
  exact hode_deriv (L * r)

/-- Weak variational form of the snoidal traveling-wave ODE on `UnitAddTorus (Fin 1)`:
$$\omega \langle \partial_x h, \partial_x v \rangle_{L^2} - \langle h, v \rangle_{L^2} +
\int_0^L h^3 v\,dx = 0$$
for every test function $v \in H^1_{\mathrm{per}}([0, L])$. -/
theorem snoidalWave_weak_ode {L k : ℝ} [hL : Fact (0 < L)] (hk : k ∈ Set.Ioo 0 1)
    (v : HPer L 1) :
    snoidalWaveSpeedSq L k *
        l2Inner L (dxCLM L 0 (snoidalWaveHPer L k hk 1).1) (dxCLM L 0 v) -
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (snoidalWaveHPer L k hk 1).1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) +
      ∫ z, (snoidalWaveCont L k hk z) ^ 3 * (v.val : UnitAddTorus (Fin 1) → ℝ) z
        ∂(periodicBoxMeasure 1 L) = 0 := by
  have hksq : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hper := snoidalWaveFun_periodic hL.out hksq
  have hdiff := contDiff_snoidalWaveFun L k
  let h2 := smoothPeriodicToHPer L (snoidalWaveFun L k) hdiff hper 2
  let hcubed := smoothPeriodicToHPer L (fun x ↦ snoidalWaveFun L k x ^ 3)
    (hdiff.pow 3) (periodic_pow hper 3) 0
  have hstrong : (-(snoidalWaveSpeedSq L k)) • dxCLM L 0 (dxCLM L 1 h2) -
      PeriodicSobolev.toLower (by omega : 0 ≤ 2) h2 + hcubed = 0 := by
    have hL1 := snoidalWave_linearizedOpL1_eq (L := L) hk
    apply PeriodicSobolev.ext
    apply Lp.ext
    have hL1_ae : ((linearizedOpL1 L (snoidalWaveSpeedSq L k) (snoidalWaveCont L k hk)
        (snoidalWaveHPer L k hk 2).1).val : UnitAddTorus (Fin 1) → ℝ)
        =ᵐ[periodicBoxMeasure 1 L]
        (((2 : ℝ) • hcubed).val : UnitAddTorus (Fin 1) → ℝ) := by rw [hL1]
    have hae2 := smoothPeriodicToHPer_val_ae_eq (snoidalWaveFun L k) hdiff hper 2
    have hae_cub := smoothPeriodicToHPer_val_ae_eq (fun x ↦ snoidalWaveFun L k x ^ 3)
      (hdiff.pow 3) (periodic_pow hper 3) 0
    rw [PeriodicSobolev.val_add, PeriodicSobolev.val_sub, PeriodicSobolev.val_smul,
      PeriodicSobolev.val_zero]
    rw [PeriodicSobolev.val_smul (2 : ℝ) hcubed] at hL1_ae
    filter_upwards [hL1_ae, linearizedOpL1_val_ae_eq (ω := snoidalWaveSpeedSq L k)
      (snoidalWaveCont L k hk) (snoidalWaveHPer L k hk 2).1,
      Lp.coeFn_add ((-(snoidalWaveSpeedSq L k)) • (dxCLM L 0 (dxCLM L 1 h2)).val -
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h2).val) hcubed.val,
      Lp.coeFn_sub ((-(snoidalWaveSpeedSq L k)) • (dxCLM L 0 (dxCLM L 1 h2)).val)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h2).val,
      Lp.coeFn_smul (-(snoidalWaveSpeedSq L k)) (dxCLM L 0 (dxCLM L 1 h2)).val,
      Lp.coeFn_smul (2 : ℝ) hcubed.val,
      Lp.coeFn_zero (E := ℝ) (p := 2) (μ := periodicBoxMeasure 1 L), hae2, hae_cub] with
      z hz hL1v hadd1 hsub1 hsmul1 hsmul2 hzero h2e hcube
    have h2_same : ((snoidalWaveHPer L k hk 2).1.val : UnitAddTorus (Fin 1) → ℝ) z =
        (h2.val : UnitAddTorus (Fin 1) → ℝ) z := rfl
    rw [hadd1]
    simp only [Pi.add_apply]
    rw [hsub1]
    simp only [Pi.sub_apply]
    rw [hsmul1, hzero]
    rw [hL1v, hsmul2] at hz
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      PeriodicSobolev.val_toLower] at hz ⊢
    rw [h2_same, h2e, hcube] at hz
    rw [h2e, hcube]
    obtain ⟨r, hz_eq⟩ := exists_torus_eq_div hL.out z
    rw [hz_eq] at hz ⊢
    rw [periodicLiftTorus_apply hL.out hper,
      periodicLiftTorus_apply hL.out (periodic_pow hper 3)] at hz ⊢
    rw [snoidalWaveCont_apply hk (L * r)] at hz
    have hcube_eq : 3 * snoidalWaveFun L k (L * r) ^ 2 * snoidalWaveFun L k (L * r) =
        3 * snoidalWaveFun L k (L * r) ^ 3 := by ring
    have hdx_same : ((dxCLM L 0 (dxCLM L 1 (snoidalWaveHPer L k hk 2).1)).val :
        UnitAddTorus (Fin 1) → ℝ) (fun _ ↦ ↑(L * r / L)) =
        ((dxCLM L 0 (dxCLM L 1 h2)).val : UnitAddTorus (Fin 1) → ℝ) (fun _ ↦ ↑(L * r / L)) := rfl
    rw [hcube_eq, hdx_same] at hz
    linarith
  have hinner := congrArg (fun w : L2Per L ↦
    l2Inner L w (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v)) hstrong
  have hzero_inner : l2Inner L 0 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) = 0 := by
    simp [l2Inner_def]
  rw [hzero_inner] at hinner
  have hdx_rel : PeriodicSobolev.toL2 (dxCLM L 1 h2) =
      PeriodicSobolev.toL2 (dxCLM L 0 (snoidalWaveHPer L k hk 1).1) := by
    simp only [PeriodicSobolev.toL2_apply]
    refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_)
    · simp only [torusCosCoeff_dxCLM]; congr 1
    · simp only [torusSinCoeff_dxCLM]; congr 1
  have hterm1 : l2Inner L ((-(snoidalWaveSpeedSq L k)) • dxCLM L 0 (dxCLM L 1 h2))
      (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) =
      snoidalWaveSpeedSq L k *
        l2Inner L (dxCLM L 0 (snoidalWaveHPer L k hk 1).1) (dxCLM L 0 v) := by
    simp only [l2Inner_def, map_neg, map_smul, inner_smul_left, RCLike.conj_to_real,
      PeriodicSobolev.toL2_toLower]
    rw [inner_toL2_dxCLM_skew (dxCLM L 1 h2) v, hdx_rel]; ring
  have hterm2 : l2Inner L (-PeriodicSobolev.toLower (by omega : 0 ≤ 2) h2)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) =
      -l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (snoidalWaveHPer L k hk 1).1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) := by
    simp only [l2Inner_def, map_neg, inner_neg_left, PeriodicSobolev.toL2_toLower]
    congr 2; simp only [PeriodicSobolev.toL2_apply]; rfl
  have hterm3 : l2Inner L hcubed (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) =
      ∫ z, (snoidalWaveCont L k hk z) ^ 3 * (v.val : UnitAddTorus (Fin 1) → ℝ) z
        ∂(periodicBoxMeasure 1 L) := by
    rw [l2Inner_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, L2.inner_def]
    refine integral_congr_ae ?_
    have hae_cub := smoothPeriodicToHPer_val_ae_eq (fun x ↦ snoidalWaveFun L k x ^ 3)
      (hdiff.pow 3) (periodic_pow hper 3) 0
    filter_upwards [hae_cub] with z hz
    simp only [RCLike.inner_apply, conj_trivial, PeriodicSobolev.val_toLower]
    rw [hz]
    obtain ⟨r, hz_eq⟩ := exists_torus_eq_div hL.out z
    rw [hz_eq, periodicLiftTorus_apply hL.out (periodic_pow hper 3)]
    change (v.val : UnitAddTorus (Fin 1) → ℝ) (fun _ ↦ ((L * r / L : ℝ) : UnitAddCircle)) *
      snoidalWaveFun L k (L * r) ^ 3 =
      snoidalWaveCont L k hk (fun _ ↦ ((L * r / L : ℝ) : UnitAddCircle)) ^ 3 *
        (v.val : UnitAddTorus (Fin 1) → ℝ) (fun _ ↦ ((L * r / L : ℝ) : UnitAddCircle))
    rw [snoidalWaveCont_apply hk (L * r)]; ring
  have hlin : l2Inner L ((-(snoidalWaveSpeedSq L k)) • dxCLM L 0 (dxCLM L 1 h2) -
      PeriodicSobolev.toLower (by omega : 0 ≤ 2) h2 + hcubed)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) =
      l2Inner L ((-(snoidalWaveSpeedSq L k)) • dxCLM L 0 (dxCLM L 1 h2))
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) +
      l2Inner L (-PeriodicSobolev.toLower (by omega : 0 ≤ 2) h2)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) +
      l2Inner L hcubed (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) := by
    rw [sub_eq_add_neg]; simp only [l2Inner_def, map_add, inner_add_left]
  rw [hlin, hterm1, hterm2, hterm3] at hinner
  linarith

end SnoidalODE

end Papers.arxiv_2506_05547
