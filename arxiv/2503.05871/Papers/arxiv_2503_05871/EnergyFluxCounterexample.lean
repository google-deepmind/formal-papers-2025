module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Carballo, Christiana Pantelidou,
   Benjamin Withers, "Non-modal effects in black hole perturbation theory: Transient
   Superradiance", arXiv:2503.05871 (v2), https://arxiv.org/abs/2503.05871v2, DOI:
   https://doi.org/10.1007/JHEP08(2025)179. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2503_05871.EnergyFlux

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compactly Supported Smooth Counterexample for Unshifted `scalarEnergy`

This module formalizes the compactly supported $C_c^\infty((1/4, 3/4))$ Cauchy data
`counterexampleBumpProfile` ($\phi \in C_c^\infty((1/4, 3/4))$), proves the universal open-time
$C^2$ PDE refutation `unshifted_energy_flux_counterexample_universal` of Line 2 of
`\label{eq:Epsi_flux}` for unshifted `scalarEnergy` whenever $\mu q \ne 0$, and constructs the
explicit $\tau$-quadratic 2-jet witness `unshifted_energy_flux_counterexample` at
$\mu = \sqrt{7/2}, z_c = 2, q = 1, \vec{k}^2 = 0$, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_05871.counterexampleBumpProfile`: compactly supported $C_c^\infty((1/4, 3/4))$
  real bump profile vanishing identically on $(-\infty, 1/4] \cup [3/4, \infty)$ and equal to $1$
  on $[3/8, 5/8]$.
- `Papers.arxiv_2503_05871.unshifted_energy_flux_counterexample_universal`: universal refutation of
  Line 2 (`\label{eq:Epsi_flux}`) for **every** genuine $C^2(u \times [0, 1])$ solution of
  `\label{eq:Hamiltonian}` on an open time neighborhood $u \in \mathcal{N}(0)$ matching $(\phi,
  i\phi)$ at $\tau = 0$.
- `Papers.arxiv_2503_05871.counterexampleBumpAcc`,
  `Papers.arxiv_2503_05871.unshifted_energy_flux_counterexample`: explicit compactly supported
  $\tau$-quadratic 2-jet witness solving `\label{eq:Hamiltonian}` at $\tau = 0$ across $(0, 1)$
  with $\partial_\tau Q_\psi(0) = 0$, $\partial_\tau \tilde{E}_\psi(0) = 0$, and
  $0 < \partial_\tau E_\psi(0)$.

## Source correspondence

- `paper.tex` (`arXiv:2503.05871v2`), Section 3.2 and Section 4 (`\label{eq:Hamiltonian}`,
  `\label{eq:Epsi_flux}`).

## Formalization Notes

See `README.md#formalization-notes`. Because $\phi$ vanishes identically on
$[0, 1/4] \cup [3/4, 1]$, all AdS conformal boundary compatibility conditions at $z = 0$ and
horizon conditions at $z = 1$ hold to infinite order.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_05871

open MeasureTheory intervalIntegral

private def counterexampleBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- Compactly supported $C_c^\infty((1/4, 3/4))$ real bump profile vanishing identically on
$(-\infty, 1/4] \cup [3/4, \infty)$ and equal to $1$ on $[3/8, 5/8]$, satisfying all AdS
conformal boundary and horizon compatibility conditions to infinite order. -/
def counterexampleBumpProfile (z : ℝ) : ℝ :=
  counterexampleBump z

theorem counterexampleBumpProfile_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) counterexampleBumpProfile :=
  counterexampleBump.contDiff (n := (⊤ : ℕ∞))

theorem counterexampleBumpProfile_nonneg (z : ℝ) :
    0 ≤ counterexampleBumpProfile z :=
  counterexampleBump.nonneg

theorem counterexampleBumpProfile_eq_one {z : ℝ} (hz1 : 3 / 8 ≤ z) (hz2 : z ≤ 5 / 8) :
    counterexampleBumpProfile z = 1 := by
  refine counterexampleBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  dsimp only [counterexampleBump]
  constructor <;> linarith

theorem counterexampleBumpProfile_eq_zero_of_le {z : ℝ} (hz : z ≤ 1 / 4) :
    counterexampleBumpProfile z = 0 := by
  refine counterexampleBump.zero_of_le_dist ?_
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  dsimp only [counterexampleBump]; linarith

theorem counterexampleBumpProfile_eq_zero_of_ge {z : ℝ} (hz : 3 / 4 ≤ z) :
    counterexampleBumpProfile z = 0 := by
  refine counterexampleBump.zero_of_le_dist ?_
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  dsimp only [counterexampleBump]; linarith

private lemma deriv_eq_zero_of_le {f : ℝ → ℝ} {a : ℝ} (hc : Continuous (deriv f))
    (h0 : ∀ x ≤ a, f x = 0) {z : ℝ} (hz : z ≤ a) : deriv f z = 0 := by
  have hsub : Set.Iio a ⊆ {x : ℝ | deriv f x = 0} := fun x hx ↦ by
    have hev : f =ᶠ[nhds x] 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ h0 y hy.le
    simpa using hev.deriv_eq
  exact (isClosed_eq hc continuous_const).closure_subset_iff.mpr hsub
    (by rw [closure_Iio]; exact hz)

private lemma deriv_eq_zero_of_ge {f : ℝ → ℝ} {a : ℝ} (hc : Continuous (deriv f))
    (h0 : ∀ x, a ≤ x → f x = 0) {z : ℝ} (hz : a ≤ z) : deriv f z = 0 := by
  have hsub : Set.Ioi a ⊆ {x : ℝ | deriv f x = 0} := fun x hx ↦ by
    have hev : f =ᶠ[nhds x] 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ h0 y hy.le
    simpa using hev.deriv_eq
  exact (isClosed_eq hc continuous_const).closure_subset_iff.mpr hsub
    (by rw [closure_Ioi]; exact hz)

theorem deriv_counterexampleBumpProfile_eq_zero_of_le {z : ℝ} (hz : z ≤ 1 / 4) :
    deriv counterexampleBumpProfile z = 0 :=
  deriv_eq_zero_of_le (counterexampleBumpProfile_contDiff.continuous_deriv (by simp))
    (fun _ hx ↦ counterexampleBumpProfile_eq_zero_of_le hx) hz

theorem deriv_counterexampleBumpProfile_eq_zero_of_ge {z : ℝ} (hz : 3 / 4 ≤ z) :
    deriv counterexampleBumpProfile z = 0 :=
  deriv_eq_zero_of_ge (counterexampleBumpProfile_contDiff.continuous_deriv (by simp))
    (fun _ hx ↦ counterexampleBumpProfile_eq_zero_of_ge hx) hz

theorem deriv2_counterexampleBumpProfile_eq_zero_of_le {z : ℝ} (hz : z ≤ 1 / 4) :
    deriv (deriv counterexampleBumpProfile) z = 0 := by
  have hc2 : Continuous (deriv (deriv counterexampleBumpProfile)) :=
    (counterexampleBumpProfile_contDiff.iterate_deriv 1).continuous_deriv (by simp)
  exact deriv_eq_zero_of_le hc2 (fun _ hx ↦ deriv_counterexampleBumpProfile_eq_zero_of_le hx) hz

theorem deriv2_counterexampleBumpProfile_eq_zero_of_ge {z : ℝ} (hz : 3 / 4 ≤ z) :
    deriv (deriv counterexampleBumpProfile) z = 0 := by
  have hc2 : Continuous (deriv (deriv counterexampleBumpProfile)) :=
    (counterexampleBumpProfile_contDiff.iterate_deriv 1).continuous_deriv (by simp)
  exact deriv_eq_zero_of_ge hc2 (fun _ hx ↦ deriv_counterexampleBumpProfile_eq_zero_of_ge hx) hz

private lemma hyperboloidalShiftPoly_one_of_counterexample (zc : ℝ) :
    hyperboloidalShiftPoly zc 1 = -1 := by
  rw [hyperboloidalShiftPoly_def]
  have hd1 : 3 * zc ^ 2 + 2 * zc + 1 ≠ 0 := by nlinarith [sq_nonneg (3 * zc + 1)]
  have hd2 : zc ^ 2 + 2 * zc + 3 ≠ 0 := by nlinarith [sq_nonneg (zc + 1)]
  rw [div_eq_iff (mul_ne_zero hd1 hd2)]; ring

private lemma bump_chargeFlux_integral_pos {zc : ℝ} (hzc : 0 < zc) :
    0 < ∫ z in (0 : ℝ)..1,
      -(z ^ 2 * hyperboloidalShiftPoly zc z * (counterexampleBumpProfile z) ^ 2) := by
  have hd_ne : (3 * zc ^ 2 + 2 * zc + 1) * (zc ^ 2 + 2 * zc + 3) ≠ 0 := by positivity
  have hg_c : ContinuousOn (hyperboloidalShiftPoly zc) (Set.Icc 0 1) := by
    rw [funext (hyperboloidalShiftPoly_def zc)]; fun_prop
  have hφ_c : Continuous counterexampleBumpProfile := counterexampleBumpProfile_contDiff.continuous
  have hcont : ContinuousOn (fun z : ℝ ↦
      -(z ^ 2 * hyperboloidalShiftPoly zc z * (counterexampleBumpProfile z) ^ 2))
      (Set.Icc 0 1) :=
    ((continuousOn_pow 2).mul hg_c |>.mul (hφ_c.pow 2).continuousOn).neg
  have hnonneg : ∀ z ∈ Set.Ioc (0 : ℝ) 1,
      0 ≤ -(z ^ 2 * hyperboloidalShiftPoly zc z * (counterexampleBumpProfile z) ^ 2) := by
    intro z hz
    have hgam_le : hyperboloidalShiftPoly zc z ≤ 0 := by
      rcases lt_or_eq_of_le hz.2 with hz1 | rfl
      · exact (hyperboloidalShiftPoly_bounds hzc hz.1.le hz1).2.le
      · rw [hyperboloidalShiftPoly_one_of_counterexample]; norm_num
    have hmul : z ^ 2 * hyperboloidalShiftPoly zc z * (counterexampleBumpProfile z) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) hgam_le)
        (sq_nonneg _)
    linarith
  have hpos_half :
      0 < -((1 / 2 : ℝ) ^ 2 * hyperboloidalShiftPoly zc (1 / 2) *
        (counterexampleBumpProfile (1 / 2)) ^ 2) := by
    have hφ1 : counterexampleBumpProfile (1 / 2) = 1 :=
      counterexampleBumpProfile_eq_one (by norm_num) (by norm_num)
    have hgam_lt : hyperboloidalShiftPoly zc (1 / 2) < 0 :=
      (hyperboloidalShiftPoly_bounds hzc (by norm_num) (by norm_num)).2
    rw [hφ1, one_pow, mul_one]
    nlinarith
  exact intervalIntegral.integral_pos zero_lt_one hcont hnonneg
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hpos_half⟩

/-- **Universal Open-Time $C^2$ PDE Refutation of Line 2 of `\label{eq:Epsi_flux}` for Unshifted
`scalarEnergy`**: for any subextremal RN-$\mathrm{AdS}_4$ background ($\mu^2 < 12$,
`IsCauchyHorizonRoot μ zc`, $\mu q \ne 0$) and **every** genuine $C^2(u \times [0, 1])$ solution
of `\label{eq:Hamiltonian}` on an open time neighborhood $u \in \mathcal{N}(0)$ matching the
compactly supported $C_c^\infty((1/4, 3/4))$ Cauchy data $(\chi_0, \pi_0) = (\phi, i\phi)$
(which satisfies all AdS conformal boundary and horizon compatibility conditions to infinite
order), Line 2 holds for $\tilde{E}_\psi$ ($\partial_\tau \tilde{E}_\psi(0) = 0 =
-2|\partial_\tau \chi(0, 1)|^2 + \mu J_z^{\mathrm{reg}}(1)$ and $\partial_\tau Q_\psi(0) = 0$)
yet fails strictly for unshifted $E_\psi$:
$\partial_\tau E_\psi(0) = -2\mu q \int_0^1 z^2 \gamma(z) \phi(z)^2\, dz \ne 0$
(and $> 0$ whenever $\mu q > 0$). -/
theorem unshifted_energy_flux_counterexample_universal
    {μ q kSq zc : ℝ} (hμ12 : μ ^ 2 < 12) (hroot : IsCauchyHorizonRoot μ zc) (hμq : μ * q ≠ 0)
    {u : Set ℝ} (hu : u ∈ nhds (0 : ℝ))
    {χ χ_z χ_zz χ_t χ_tz χ_tt : ℝ → ℝ → ℂ}
    (hχ_cont : ContinuousOn χ.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχz_cont : ContinuousOn χ_z.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχt_cont : ContinuousOn χ_t.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtz_cont : ContinuousOn χ_tz.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtt_cont : ContinuousOn χ_tt.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχ_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ t z) (χ_t τ z) τ)
    (hχz_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ_z t z) (χ_tz τ z) τ)
    (hχt_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ_t t z) (χ_tt τ z) τ)
    (hχ_dz : ∀ τ ∈ u, ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ τ) (χ_z τ z) z)
    (hχz_dz : ∀ τ ∈ u, ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_z τ) (χ_zz τ z) z)
    (hχt_dz : ∀ τ ∈ u, ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_t τ) (χ_tz τ z) z)
    (hpde : ∀ τ ∈ u, ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      hamiltonianAction μ q kSq z (hyperboloidalBlackening μ z)
          (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
          (hyperboloidalHeightSecondDeriv μ zc z) (χ τ z) (χ_z τ z) (χ_zz τ z)
          (χ_t τ z) (χ_tz τ z) =
        (Complex.I * χ_t τ z, Complex.I * χ_tt τ z))
    (hdata_χ : ∀ z ∈ Set.Icc (0 : ℝ) 1, χ 0 z = ((counterexampleBumpProfile z : ℝ) : ℂ))
    (hdata_χz : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      χ_z 0 z = ((deriv counterexampleBumpProfile z : ℝ) : ℂ))
    (hdata_χt : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      χ_t 0 z = Complex.I * ((counterexampleBumpProfile z : ℝ) : ℂ)) :
    -2 * Complex.normSq (χ_t 0 1) +
        μ * chargeFluxRegular μ q zc (χ 0 1) (χ_z 0 1) (χ_t 0 1) 1 = 0 ∧
      deriv (fun τ ↦ scalarCharge μ q (hyperboloidalHeightDeriv μ zc) ⟨χ τ, χ_z τ, χ_t τ⟩) 0 =
        0 ∧
      deriv (fun τ ↦ canonicalScalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
          ⟨χ τ, χ_z τ, χ_t τ⟩) 0 = 0 ∧
      deriv (fun τ ↦ scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
          ⟨χ τ, χ_z τ, χ_t τ⟩) 0 =
        -2 * μ * q * ∫ z in (0 : ℝ)..1,
          z ^ 2 * hyperboloidalShiftPoly zc z * (counterexampleBumpProfile z) ^ 2 ∧
      0 < ∫ z in (0 : ℝ)..1,
        -(z ^ 2 * hyperboloidalShiftPoly zc z * (counterexampleBumpProfile z) ^ 2) ∧
      deriv (fun τ ↦ scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
          ⟨χ τ, χ_z τ, χ_t τ⟩) 0 ≠ 0 ∧
      (0 < μ * q →
        0 < deriv (fun τ ↦ scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
          ⟨χ τ, χ_z τ, χ_t τ⟩) 0) := by
  have h0u : (0 : ℝ) ∈ u := mem_of_mem_nhds hu
  have hzc : 0 < zc := pos_of_isCauchyHorizonRoot hroot
  have hQ := hasDerivAt_scalarCharge hμ12 hroot hu hχ_cont hχz_cont hχt_cont hχtz_cont hχtt_cont
    hχ_dt hχz_dt hχt_dt (hχ_dz 0 h0u) (hχz_dz 0 h0u) (hχt_dz 0 h0u) (hpde 0 h0u)
  have hE := (hasDerivAt_scalarEnergy hμ12 hroot hu hχ_cont hχz_cont hχt_cont hχtz_cont hχtt_cont
    hχ_dt hχz_dt hχt_dt (hχ_dz 0 h0u) (hχz_dz 0 h0u) (hχt_dz 0 h0u) (hpde 0 h0u)).1
  have hC := hasDerivAt_canonicalScalarEnergy hμ12 hroot hu hχ_cont hχz_cont hχt_cont hχtz_cont
    hχtt_cont hχ_dt hχz_dt hχt_dt (hχ_dz 0 h0u) (hχz_dz 0 h0u) (hχt_dz 0 h0u) (hpde 0 h0u)
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hφ1 : counterexampleBumpProfile 1 = 0 :=
    counterexampleBumpProfile_eq_zero_of_ge (by norm_num)
  have hχt1 : χ_t 0 1 = 0 := by rw [hdata_χt 1 h1_mem, hφ1]; simp
  have hχ1 : χ 0 1 = 0 := by rw [hdata_χ 1 h1_mem, hφ1]; simp
  have hbdry : -2 * Complex.normSq (χ_t 0 1) +
      μ * chargeFluxRegular μ q zc (χ 0 1) (χ_z 0 1) (χ_t 0 1) 1 = 0 := by
    rw [hχt1, hχ1, chargeFluxRegular_one]; simp
  have hQ_zero :
      deriv (fun τ ↦ scalarCharge μ q (hyperboloidalHeightDeriv μ zc) ⟨χ τ, χ_z τ, χ_t τ⟩) 0 =
        0 := by
    rw [hQ.deriv, chargeFluxRegular_one, hχt1, hχ1]; simp
  have hC_zero :
      deriv (fun τ ↦ canonicalScalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
          ⟨χ τ, χ_z τ, χ_t τ⟩) 0 = 0 := by
    rw [hC.deriv, hbdry]
  have hint_J :
      ∫ z in (0 : ℝ)..1, chargeFluxRegular μ q zc (χ 0 z) (χ_z 0 z) (χ_t 0 z) z =
        -2 * q * ∫ z in (0 : ℝ)..1,
          z ^ 2 * hyperboloidalShiftPoly zc z * (counterexampleBumpProfile z) ^ 2 := by
    have hcongr : Set.EqOn
        (fun z ↦ chargeFluxRegular μ q zc (χ 0 z) (χ_z 0 z) (χ_t 0 z) z)
        (fun z ↦ (-2 * q) *
          (z ^ 2 * hyperboloidalShiftPoly zc z * (counterexampleBumpProfile z) ^ 2))
        (Set.Icc 0 1) := by
      intro z hz
      dsimp only
      rw [chargeFluxRegular_def, hdata_χ z hz, hdata_χz z hz, hdata_χt z hz]
      have hre1 : (Complex.I * starRingEnd ℂ ((counterexampleBumpProfile z : ℝ) : ℂ) *
          (Complex.I * ((counterexampleBumpProfile z : ℝ) : ℂ))).re =
          -(counterexampleBumpProfile z) ^ 2 := by
        simp only [Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hre2 : (Complex.I * starRingEnd ℂ ((counterexampleBumpProfile z : ℝ) : ℂ) *
          ((deriv counterexampleBumpProfile z : ℝ) : ℂ)).re = 0 := by
        simp only [Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre1, hre2]; ring
    have hcongr' : Set.EqOn
        (fun z ↦ chargeFluxRegular μ q zc (χ 0 z) (χ_z 0 z) (χ_t 0 z) z)
        (fun z ↦ (-2 * q) *
          (z ^ 2 * hyperboloidalShiftPoly zc z * (counterexampleBumpProfile z) ^ 2))
        (Set.uIcc 0 1) := by
      rwa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_congr hcongr', intervalIntegral.integral_const_mul]
  have hE_eq :
      deriv (fun τ ↦ scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
          ⟨χ τ, χ_z τ, χ_t τ⟩) 0 =
        -2 * μ * q * ∫ z in (0 : ℝ)..1,
          z ^ 2 * hyperboloidalShiftPoly zc z * (counterexampleBumpProfile z) ^ 2 := by
    rw [hE.deriv, hχt1, Complex.normSq_zero, mul_zero, zero_add, hint_J]; ring
  have hint_pos := bump_chargeFlux_integral_pos hzc
  have hint_neg_eq :
      ∫ z in (0 : ℝ)..1,
          -(z ^ 2 * hyperboloidalShiftPoly zc z * (counterexampleBumpProfile z) ^ 2) =
        -(∫ z in (0 : ℝ)..1,
          z ^ 2 * hyperboloidalShiftPoly zc z * (counterexampleBumpProfile z) ^ 2) :=
    intervalIntegral.integral_neg
  have hE_pos_form :
      deriv (fun τ ↦ scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
          ⟨χ τ, χ_z τ, χ_t τ⟩) 0 =
        2 * (μ * q) * ∫ z in (0 : ℝ)..1,
          -(z ^ 2 * hyperboloidalShiftPoly zc z * (counterexampleBumpProfile z) ^ 2) := by
    rw [hE_eq, hint_neg_eq]; ring
  refine ⟨hbdry, hQ_zero, hC_zero, hE_eq, hint_pos, ?_, ?_⟩
  · rw [hE_pos_form]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hμq) hint_pos.ne'
  · intro hpos
    rw [hE_pos_form]
    exact mul_pos (mul_pos two_pos hpos) hint_pos

/-- Smooth acceleration profile $-i (\mathcal{L}_1 \chi_0 + \mathcal{L}_2 \pi_0)$ on $(0, 1)$
for the compactly supported Cauchy data $(\phi, i\phi)$ (`counterexampleBumpProfile`), vanishing
identically on $(-\infty, 1/4] \cup [3/4, \infty)$. -/
def counterexampleBumpAcc (μ q kSq zc z : ℝ) : ℂ :=
  if 1 / 4 < z ∧ z < 3 / 4 then
    -Complex.I *
      (hamiltonianL1Action μ q kSq z (hyperboloidalBlackening μ z)
          (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
          ((counterexampleBumpProfile z : ℝ) : ℂ)
          ((deriv counterexampleBumpProfile z : ℝ) : ℂ)
          ((deriv (deriv counterexampleBumpProfile) z : ℝ) : ℂ) +
        hamiltonianL2Action μ q z (hyperboloidalBlackening μ z)
          (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
          (hyperboloidalHeightSecondDeriv μ zc z)
          (Complex.I * ((counterexampleBumpProfile z : ℝ) : ℂ))
          (Complex.I * ((deriv counterexampleBumpProfile z : ℝ) : ℂ)))
  else 0

private lemma counterexampleBumpAcc_eq_zero {μ q kSq zc z : ℝ}
    (hz : ¬ (1 / 4 < z ∧ z < 3 / 4)) :
    counterexampleBumpAcc μ q kSq zc z = 0 := by
  rw [counterexampleBumpAcc, ite_eq_right_iff]
  intro h
  exact absurd h hz

private lemma continuousOn_counterexampleBumpAcc {μ q kSq zc : ℝ}
    (hμ12 : μ ^ 2 < 12) (hroot : IsCauchyHorizonRoot μ zc) :
    ContinuousOn (counterexampleBumpAcc μ q kSq zc) (Set.Icc 0 1) := by
  have hzc1 : 1 < zc := one_lt_of_isCauchyHorizonRoot hμ12 hroot
  have hκ_pos : 0 < eventSurfaceGravity μ := by
    rw [eventSurfaceGravity_def]; linarith
  have hκc_pos : 0 < cauchySurfaceGravity μ zc :=
    cauchySurfaceGravity_pos_of_isCauchyHorizonRoot hμ12 hroot
  let g : ℝ → ℂ := fun z ↦
    -Complex.I *
      (hamiltonianL1Action μ q kSq z (hyperboloidalBlackening μ z)
          (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
          ((counterexampleBumpProfile z : ℝ) : ℂ)
          ((deriv counterexampleBumpProfile z : ℝ) : ℂ)
          ((deriv (deriv counterexampleBumpProfile) z : ℝ) : ℂ) +
        hamiltonianL2Action μ q z (hyperboloidalBlackening μ z)
          (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
          (hyperboloidalHeightSecondDeriv μ zc z)
          (Complex.I * ((counterexampleBumpProfile z : ℝ) : ℂ))
          (Complex.I * ((deriv counterexampleBumpProfile z : ℝ) : ℂ)))
  have hφ_c : Continuous counterexampleBumpProfile := counterexampleBumpProfile_contDiff.continuous
  have hφ1_c : Continuous (deriv counterexampleBumpProfile) :=
    counterexampleBumpProfile_contDiff.continuous_deriv (by simp)
  have hφ2_c : Continuous (deriv (deriv counterexampleBumpProfile)) :=
    (counterexampleBumpProfile_contDiff.iterate_deriv 1).continuous_deriv (by simp)
  have hg_cont : ContinuousOn g (Set.Ioo (1 / 8 : ℝ) (7 / 8)) := by
    have hz_ne : ∀ z ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8), z ≠ 0 := fun z hz ↦ by linarith [hz.1]
    have h1mz_ne : ∀ z ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8), 1 - z ≠ 0 := fun z hz ↦ by linarith [hz.2]
    have hzcmz_ne : ∀ z ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8), zc - z ≠ 0 :=
      fun z hz ↦ by linarith [hz.2]
    have hft_cont : ContinuousOn (hyperboloidalBlackening μ) (Set.Ioo (1 / 8 : ℝ) (7 / 8)) := by
      have heq : Set.EqOn (hyperboloidalBlackening μ)
          (fun z ↦ (4 - (4 + μ ^ 2) * z ^ 3 + μ ^ 2 * z ^ 4) / (4 * z ^ 2))
          (Set.Ioo (1 / 8 : ℝ) (7 / 8)) :=
        fun z hz ↦ hyperboloidalBlackening_eq_div μ (hz_ne z hz)
      refine ContinuousOn.congr ?_ heq
      fun_prop (disch := intro z hz; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (hz_ne z hz)))
    have hdft_cont : ContinuousOn (hyperboloidalBlackeningDeriv μ)
        (Set.Ioo (1 / 8 : ℝ) (7 / 8)) := by
      rw [funext (hyperboloidalBlackeningDeriv_def μ)]
      fun_prop (disch := intro z hz; exact pow_ne_zero 3 (hz_ne z hz))
    have hhp_cont : ContinuousOn (hyperboloidalHeightDeriv μ zc)
        (Set.Ioo (1 / 8 : ℝ) (7 / 8)) := by
      rw [funext (hyperboloidalHeightDeriv_def μ zc)]
      fun_prop (disch :=
        intro z hz; first
        | exact mul_ne_zero (mul_ne_zero two_ne_zero hκ_pos.ne') (h1mz_ne z hz)
        | exact mul_ne_zero (mul_ne_zero two_ne_zero hκc_pos.ne') (hzcmz_ne z hz))
    have hhpp_cont : ContinuousOn (hyperboloidalHeightSecondDeriv μ zc)
        (Set.Ioo (1 / 8 : ℝ) (7 / 8)) := by
      rw [funext (hyperboloidalHeightSecondDeriv_def μ zc)]
      fun_prop (disch :=
        intro z hz; first
        | exact mul_ne_zero (mul_ne_zero two_ne_zero hκ_pos.ne') (pow_ne_zero 2 (h1mz_ne z hz))
        | exact mul_ne_zero (mul_ne_zero two_ne_zero hκc_pos.ne') (pow_ne_zero 2 (hzcmz_ne z hz)))
    have hden_ne : ∀ z ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8),
        ((-1 + z ^ 4 * (hyperboloidalBlackening μ z) ^ 2 *
          (hyperboloidalHeightDeriv μ zc z) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      intro z hz
      have hsl := hyperboloidal_spacelike_bound hμ12 hroot (z := z)
        (by linarith [hz.1]) (by linarith [hz.2])
      exact_mod_cast (by linarith :
        -1 + z ^ 4 * (hyperboloidalBlackening μ z) ^ 2 *
          (hyperboloidalHeightDeriv μ zc z) ^ 2 ≠ 0)
    dsimp only [g]
    simp_rw [hamiltonianL1Action_def, hamiltonianL2Action_def]
    fun_prop (disch := intro z hz; exact hden_ne z hz)
  have heq_Ioo : Set.EqOn (counterexampleBumpAcc μ q kSq zc) g (Set.Ioo (1 / 8 : ℝ) (7 / 8)) := by
    intro z _
    by_cases hz : 1 / 4 < z ∧ z < 3 / 4
    · rw [counterexampleBumpAcc, ite_eq_left_iff.mpr fun h ↦ absurd hz h]
    · rw [counterexampleBumpAcc_eq_zero hz]
      have h0 : counterexampleBumpProfile z = 0 ∧
          deriv counterexampleBumpProfile z = 0 ∧
          deriv (deriv counterexampleBumpProfile) z = 0 := by
        rcases not_and_or.mp hz with hle | hge
        · have hle' : z ≤ 1 / 4 := le_of_not_gt hle
          exact ⟨counterexampleBumpProfile_eq_zero_of_le hle',
            deriv_counterexampleBumpProfile_eq_zero_of_le hle',
            deriv2_counterexampleBumpProfile_eq_zero_of_le hle'⟩
        · have hge' : 3 / 4 ≤ z := le_of_not_gt hge
          exact ⟨counterexampleBumpProfile_eq_zero_of_ge hge',
            deriv_counterexampleBumpProfile_eq_zero_of_ge hge',
            deriv2_counterexampleBumpProfile_eq_zero_of_ge hge'⟩
      dsimp only [g]
      rw [h0.1, h0.2.1, h0.2.2]
      simp [hamiltonianL1Action_def, hamiltonianL2Action_def]
  intro z _
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_trichotomy z (1 / 4) with hz_lt | rfl | hz_gt
  · have hev : ∀ᶠ x in nhds z, (0 : ℂ) = counterexampleBumpAcc μ q kSq zc x := by
      filter_upwards [Iio_mem_nhds hz_lt] with x hx
      exact (counterexampleBumpAcc_eq_zero fun h ↦ absurd h.1 (not_lt.mpr hx.le)).symm
    exact continuousAt_const.congr hev
  · refine (hg_cont.continuousAt
      (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo (1 / 8) (7 / 8),
        isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩, heq_Ioo⟩)
  · rcases lt_or_ge z (3 / 4) with hz_lt34 | hz_ge34
    · have hmem : z ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8) := ⟨by linarith, by linarith⟩
      exact (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hmem)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Set.Ioo (1 / 8) (7 / 8), isOpen_Ioo.mem_nhds hmem, heq_Ioo⟩)
    · rcases eq_or_lt_of_le hz_ge34 with rfl | hz_gt34
      · have hmem : (3 / 4 : ℝ) ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8) := ⟨by norm_num, by norm_num⟩
        exact (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hmem)).congr_of_eventuallyEq
          (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Set.Ioo (1 / 8) (7 / 8), isOpen_Ioo.mem_nhds hmem, heq_Ioo⟩)
      · have hev : ∀ᶠ x in nhds z, (0 : ℂ) = counterexampleBumpAcc μ q kSq zc x := by
          filter_upwards [Ioi_mem_nhds hz_gt34] with x hx
          exact (counterexampleBumpAcc_eq_zero fun h ↦ absurd h.2 (not_lt.mpr hx.le)).symm
        exact continuousAt_const.congr hev

/-- **Explicit Compactly Supported Smooth Counterexample for Unshifted `scalarEnergy`**:
at $\mu = \sqrt{7/2}, z_c = 2, q = 1, \vec{k}^2 = 0$ ($\mu^2 < 8$, where unshifted $E_\psi$ is
strictly positive-definite), the compactly supported $\tau$-quadratic 2-jet built from
`counterexampleBumpProfile` $\phi \in C_c^\infty((1/4, 3/4))$ and `counterexampleBumpAcc`
vanishes identically on $\mathbb{R} \times ([0, 1/4] \cup [3/4, 1])$ (satisfying all AdS
conformal boundary and horizon compatibility conditions to infinite order), solves
`\label{eq:Hamiltonian}` at $\tau = 0$ across $(0, 1)$, and satisfies
$-2 |\partial_\tau \chi(0, 1)|^2 + \mu J_z^{\mathrm{reg}}(1) = 0$,
$\partial_\tau Q_\psi(0) = 0$, and $\partial_\tau \tilde{E}_\psi(0) = 0$, while
$0 < \frac{d}{d\tau}\big|_{\tau=0} E_\psi$. Any genuine $C^2$ PDE evolution on an open time
neighborhood matching the same compactly supported Cauchy data $(\phi, i\phi)$ satisfies these
same conclusions by `unshifted_energy_flux_counterexample_universal`. -/
theorem unshifted_energy_flux_counterexample :
    let μ : ℝ := Real.sqrt (7 / 2)
    let hp : ℝ → ℝ := hyperboloidalHeightDeriv μ 2
    let φ : ℝ → ℝ := counterexampleBumpProfile
    let φ' : ℝ → ℝ := deriv counterexampleBumpProfile
    let φ'' : ℝ → ℝ := deriv (deriv counterexampleBumpProfile)
    let acc : ℝ → ℂ := counterexampleBumpAcc μ 1 0 2
    let χ : ℝ → ℝ → ℂ := fun τ z ↦
      ((φ z : ℝ) : ℂ) + (τ : ℂ) * (Complex.I * ((φ z : ℝ) : ℂ)) + ((τ ^ 2 / 2 : ℝ) : ℂ) * acc z
    let χ_z : ℝ → ℝ → ℂ := fun τ z ↦
      ((φ' z : ℝ) : ℂ) + (τ : ℂ) * (Complex.I * ((φ' z : ℝ) : ℂ))
    let χ_t : ℝ → ℝ → ℂ := fun τ z ↦
      Complex.I * ((φ z : ℝ) : ℂ) + (τ : ℂ) * acc z
    IsCauchyHorizonRoot μ 2 ∧ μ ^ 2 < 8 ∧
      (∀ τ z : ℝ, (z ≤ 1 / 4 ∨ 3 / 4 ≤ z) → χ τ z = 0 ∧ χ_z τ z = 0 ∧ χ_t τ z = 0) ∧
      (∀ z ∈ Set.Ioo (0 : ℝ) 1,
        hamiltonianAction μ 1 0 z (hyperboloidalBlackening μ z)
          (hyperboloidalBlackeningDeriv μ z) (hp z) (hyperboloidalHeightSecondDeriv μ 2 z)
          (χ 0 z) (χ_z 0 z) ((φ'' z : ℝ) : ℂ) (χ_t 0 z) (Complex.I * ((φ' z : ℝ) : ℂ)) =
          (Complex.I * χ_t 0 z, Complex.I * acc z)) ∧
      0 < deriv (fun τ ↦ scalarEnergy μ 1 0 hp ⟨χ τ, χ_z τ, χ_t τ⟩) 0 ∧
      -2 * Complex.normSq (χ_t 0 1) +
        μ * chargeFluxRegular μ 1 2 (χ 0 1) (χ_z 0 1) (χ_t 0 1) 1 = 0 ∧
      deriv (fun τ ↦ scalarCharge μ 1 (hyperboloidalHeightDeriv μ 2) ⟨χ τ, χ_z τ, χ_t τ⟩) 0 = 0 ∧
      deriv (fun τ ↦ canonicalScalarEnergy μ 1 0 hp ⟨χ τ, χ_z τ, χ_t τ⟩) 0 = 0 := by
  intro μ hp φ φ' φ'' acc χ χ_z χ_t
  have hμ2 : μ ^ 2 = 7 / 2 := Real.sq_sqrt (by norm_num)
  have hμ8 : μ ^ 2 < 8 := by linarith
  have hμ12 : μ ^ 2 < 12 := by linarith
  have hroot : IsCauchyHorizonRoot μ 2 := isCauchyHorizonRoot_two
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (by norm_num)
  have hsupp : ∀ τ z : ℝ, (z ≤ 1 / 4 ∨ 3 / 4 ≤ z) →
      χ τ z = 0 ∧ χ_z τ z = 0 ∧ χ_t τ z = 0 := by
    intro τ z hz
    have hφ0 : φ z = 0 := by
      rcases hz with h | h
      · exact counterexampleBumpProfile_eq_zero_of_le h
      · exact counterexampleBumpProfile_eq_zero_of_ge h
    have hφ'0 : φ' z = 0 := by
      rcases hz with h | h
      · exact deriv_counterexampleBumpProfile_eq_zero_of_le h
      · exact deriv_counterexampleBumpProfile_eq_zero_of_ge h
    have hacc0 : acc z = 0 :=
      counterexampleBumpAcc_eq_zero fun hmem ↦ by rcases hz with h | h <;> linarith
    refine ⟨?_, ?_, ?_⟩ <;> simp [χ, χ_z, χ_t, hφ0, hφ'0, hacc0]
  have hpde : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      hamiltonianAction μ 1 0 z (hyperboloidalBlackening μ z)
          (hyperboloidalBlackeningDeriv μ z) (hp z) (hyperboloidalHeightSecondDeriv μ 2 z)
          (χ 0 z) (χ_z 0 z) ((φ'' z : ℝ) : ℂ) (χ_t 0 z) (Complex.I * ((φ' z : ℝ) : ℂ)) =
        (Complex.I * χ_t 0 z, Complex.I * acc z) := by
    intro z _
    have hχ0z : χ 0 z = ((φ z : ℝ) : ℂ) := by simp [χ]
    have hχz0z : χ_z 0 z = ((φ' z : ℝ) : ℂ) := by simp [χ_z]
    have hχt0z : χ_t 0 z = Complex.I * ((φ z : ℝ) : ℂ) := by simp [χ_t]
    rw [hχ0z, hχz0z, hχt0z]
    by_cases hz : 1 / 4 < z ∧ z < 3 / 4
    · ext
      · simp [hamiltonianAction_def]
      · simp only [hamiltonianAction_def, acc, counterexampleBumpAcc,
          ite_eq_left_iff.mpr fun h ↦ absurd hz h, φ, φ', φ'']
        ring_nf; rw [Complex.I_sq]; ring
    · have hle_or : z ≤ 1 / 4 ∨ 3 / 4 ≤ z := by
        rcases not_and_or.mp hz with h | h
        · exact Or.inl (le_of_not_gt h)
        · exact Or.inr (le_of_not_gt h)
      have h0 : φ z = 0 ∧ φ' z = 0 ∧ φ'' z = 0 := by
        rcases hle_or with h | h
        · exact ⟨counterexampleBumpProfile_eq_zero_of_le h,
            deriv_counterexampleBumpProfile_eq_zero_of_le h,
            deriv2_counterexampleBumpProfile_eq_zero_of_le h⟩
        · exact ⟨counterexampleBumpProfile_eq_zero_of_ge h,
            deriv_counterexampleBumpProfile_eq_zero_of_ge h,
            deriv2_counterexampleBumpProfile_eq_zero_of_ge h⟩
      have hacc0 : acc z = 0 := counterexampleBumpAcc_eq_zero hz
      rw [h0.1, h0.2.1, h0.2.2, hacc0]
      simp [hamiltonianAction_def, hamiltonianL1Action_def, hamiltonianL2Action_def]
  let χ_zz : ℝ → ℝ → ℂ := fun _ z ↦ ((φ'' z : ℝ) : ℂ)
  let χ_tz : ℝ → ℝ → ℂ := fun _ z ↦ Complex.I * ((φ' z : ℝ) : ℂ)
  let χ_tt : ℝ → ℝ → ℂ := fun _ z ↦ acc z
  have hφ_c : Continuous φ := counterexampleBumpProfile_contDiff.continuous
  have hφ'_c : Continuous φ' := counterexampleBumpProfile_contDiff.continuous_deriv (by simp)
  have hφ''_c : Continuous φ'' :=
    (counterexampleBumpProfile_contDiff.iterate_deriv 1).continuous_deriv (by simp)
  have hacc_cont : ContinuousOn acc (Set.Icc 0 1) :=
    continuousOn_counterexampleBumpAcc hμ12 hroot
  have hacc_prod : ContinuousOn (fun p : ℝ × ℝ ↦ acc p.2) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    hacc_cont.comp continuous_snd.continuousOn fun _ h ↦ h.2
  have hφ_prod : Continuous (fun p : ℝ × ℝ ↦ ((φ p.2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hφ_c.comp continuous_snd)
  have hφ'_prod : Continuous (fun p : ℝ × ℝ ↦ ((φ' p.2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hφ'_c.comp continuous_snd)
  have hχ_cont : ContinuousOn χ.uncurry (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    (hφ_prod.continuousOn.add
      ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        (continuousOn_const.mul hφ_prod.continuousOn))).add
      (((Complex.continuous_ofReal.comp ((continuous_fst.pow 2).div_const 2)).continuousOn).mul
        hacc_prod)
  have hχz_cont : ContinuousOn χ_z.uncurry (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    hφ'_prod.continuousOn.add
      ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        (continuousOn_const.mul hφ'_prod.continuousOn))
  have hχt_cont : ContinuousOn χ_t.uncurry (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul hφ_prod.continuousOn).add
      ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul hacc_prod)
  have hχtz_cont : ContinuousOn χ_tz.uncurry (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul hφ'_prod.continuousOn
  have hχtt_cont : ContinuousOn χ_tt.uncurry (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := hacc_prod
  have hofR : ∀ {f : ℝ → ℝ} {f' τ : ℝ}, HasDerivAt f f' τ →
      HasDerivAt (fun t : ℝ ↦ (f t : ℂ)) (f' : ℂ) τ :=
    fun h ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ h
  have hχ_dt : ∀ τ ∈ Set.univ, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ χ t z) (χ_t τ z) τ := fun τ _ z _ ↦ by
    have h1 := ((hofR (hasDerivAt_id' τ)).mul_const
      (Complex.I * ((φ z : ℝ) : ℂ))).const_add ((φ z : ℝ) : ℂ)
    have h2 := (hofR (((hasDerivAt_pow 2 τ).div_const 2).congr_deriv
      (by norm_num; ring))).mul_const (acc z)
    exact (h1.fun_add h2).congr_deriv (by simp [χ_t])
  have hχz_dt : ∀ τ ∈ Set.univ, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ χ_z t z) (χ_tz τ z) τ := fun τ _ z _ ↦
    (((hofR (hasDerivAt_id' τ)).mul_const
      (Complex.I * ((φ' z : ℝ) : ℂ))).const_add ((φ' z : ℝ) : ℂ)).congr_deriv
      (by simp [χ_tz])
  have hχt_dt : ∀ τ ∈ Set.univ, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ χ_t t z) (χ_tt τ z) τ := fun τ _ z _ ↦
    (((hofR (hasDerivAt_id' τ)).mul_const (acc z)).const_add
      (Complex.I * ((φ z : ℝ) : ℂ))).congr_deriv (by simp [χ_tt])
  have hφ_diff : Differentiable ℝ φ := counterexampleBumpProfile_contDiff.differentiable (by simp)
  have hφ'_diff : Differentiable ℝ φ' :=
    (counterexampleBumpProfile_contDiff.iterate_deriv 1).differentiable (by simp)
  have hχ0 : ∀ x, χ 0 x = ((φ x : ℝ) : ℂ) := fun x ↦ by simp [χ]
  have hχz0 : ∀ x, χ_z 0 x = ((φ' x : ℝ) : ℂ) := fun x ↦ by simp [χ_z]
  have hχt0 : ∀ x, χ_t 0 x = Complex.I * ((φ x : ℝ) : ℂ) := fun x ↦ by simp [χ_t]
  have hχ_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ 0) (χ_z 0 z) z := fun z _ ↦ by
    rw [funext hχ0]
    exact (hofR (hφ_diff z).hasDerivAt).congr_deriv (by rw [hχz0])
  have hχz_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_z 0) (χ_zz 0 z) z := fun z _ ↦ by
    rw [funext hχz0]
    exact hofR (hφ'_diff z).hasDerivAt
  have hχt_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_t 0) (χ_tz 0 z) z := fun z _ ↦ by
    rw [funext hχt0]
    exact (hofR (hφ_diff z).hasDerivAt).const_mul Complex.I
  have hpde' : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      hamiltonianAction μ 1 0 z (hyperboloidalBlackening μ z)
          (hyperboloidalBlackeningDeriv μ z) (hp z) (hyperboloidalHeightSecondDeriv μ 2 z)
          (χ 0 z) (χ_z 0 z) (χ_zz 0 z) (χ_t 0 z) (χ_tz 0 z) =
        (Complex.I * χ_t 0 z, Complex.I * χ_tt 0 z) := hpde
  have hQ := hasDerivAt_scalarCharge hμ12 hroot Filter.univ_mem hχ_cont hχz_cont hχt_cont
    hχtz_cont hχtt_cont hχ_dt hχz_dt hχt_dt hχ_dz hχz_dz hχt_dz hpde'
  have hE := (hasDerivAt_scalarEnergy hμ12 hroot Filter.univ_mem hχ_cont hχz_cont hχt_cont
    hχtz_cont hχtt_cont hχ_dt hχz_dt hχt_dt hχ_dz hχz_dz hχt_dz hpde').1
  have hC := hasDerivAt_canonicalScalarEnergy hμ12 hroot Filter.univ_mem hχ_cont hχz_cont hχt_cont
    hχtz_cont hχtt_cont hχ_dt hχz_dt hχt_dt hχ_dz hχz_dz hχt_dz hpde'
  have hs := hsupp 0 1 (Or.inr (by norm_num))
  have hbdry : -2 * Complex.normSq (χ_t 0 1) +
      μ * chargeFluxRegular μ 1 2 (χ 0 1) (χ_z 0 1) (χ_t 0 1) 1 = 0 := by
    rw [hs.2.2, hs.1, chargeFluxRegular_one]; simp
  have hQ_zero :
      deriv (fun τ ↦ scalarCharge μ 1 (hyperboloidalHeightDeriv μ 2) ⟨χ τ, χ_z τ, χ_t τ⟩) 0 =
        0 := by
    rw [hQ.deriv, chargeFluxRegular_one, hs.2.2, hs.1]; simp
  have hC_zero : deriv (fun τ ↦ canonicalScalarEnergy μ 1 0 hp ⟨χ τ, χ_z τ, χ_t τ⟩) 0 = 0 := by
    rw [hC.deriv, hbdry]
  have hint_J :
      ∫ z in (0 : ℝ)..1, chargeFluxRegular μ 1 2 (χ 0 z) (χ_z 0 z) (χ_t 0 z) z =
        ∫ z in (0 : ℝ)..1, -(2 : ℝ) * (z ^ 2 * hyperboloidalShiftPoly 2 z * (φ z) ^ 2) := by
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [chargeFluxRegular_def, hχ0, hχz0, hχt0]
    have hre1 : (Complex.I * starRingEnd ℂ ((φ z : ℝ) : ℂ) *
        (Complex.I * ((φ z : ℝ) : ℂ))).re = -(φ z) ^ 2 := by
      simp only [Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hre2 : (Complex.I * starRingEnd ℂ ((φ z : ℝ) : ℂ) * ((φ' z : ℝ) : ℂ)).re = 0 := by
      simp only [Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre1, hre2]; ring
  have hint_pos := bump_chargeFlux_integral_pos (zc := 2) (by norm_num)
  have hE_pos : 0 < deriv (fun τ ↦ scalarEnergy μ 1 0 hp ⟨χ τ, χ_z τ, χ_t τ⟩) 0 := by
    rw [hE.deriv, hs.2.2, Complex.normSq_zero, mul_zero, zero_add, hint_J]
    have hrew : (fun z : ℝ ↦ -(2 : ℝ) * (z ^ 2 * hyperboloidalShiftPoly 2 z * (φ z) ^ 2)) =
        fun z : ℝ ↦ (2 : ℝ) * (-(z ^ 2 * hyperboloidalShiftPoly 2 z * (φ z) ^ 2)) := by
      ext z; ring
    rw [hrew, intervalIntegral.integral_const_mul]
    exact mul_pos hμ_pos (mul_pos two_pos hint_pos)
  exact ⟨hroot, hμ8, hsupp, hpde, hE_pos, hbdry, hQ_zero, hC_zero⟩

end Papers.arxiv_2503_05871
