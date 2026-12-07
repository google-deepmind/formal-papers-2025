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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2503_05871.EnergyFlux

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasinormal Mode Energy Positivity Theorem and Two-Mode Interference Flux

This module formalizes the QNM eigenvalue condition, derives the single-QNM
energy flux and superradiant disk criterion
directly from the hyperboloidal Hamiltonian PDE (`EnergyFlux`), proves Theorem 1 characterizing
the positive-energy region $S = S_1 \cup S_2$ for the
canonical boundary-gauge energy $\tilde{E}_\psi$ (together with the neutral-scalar RN-AdS$_4$
specialization $q = 0, 0 < \mu^2 < 12$ and the uncharged Schwarzschild-AdS$_4$ specialization
$\mu = 0$ without Cauchy horizon), contrasts it with unconditional positivity of
unshifted $E_\psi$ (for $\mu^2 < 8$ on continuous triples and $\mu^2 \le 11$ on $C^1([0, 1])$
modes), and derives the two-QNM interference flux theorem proving
transient superradiance from pairs of decaying QNMs.

## Main declarations

- `IsQNMEigenmode`, `hamiltonianAction_fst_qnm`: QNM eigenvalue condition.
- `HyperboloidalMode.evolve`, `scalarEnergy_evolve`, `canonicalScalarEnergy_evolve`,
  `hasDerivAt_scalarEnergy_evolve`, `hasDerivAt_canonicalScalarEnergy_evolve`: time-harmonic QNM
  evolution $\xi_\omega(\tau) = e^{-i\omega\tau}\xi_0$ and exponential energy scaling.
- `singleQNMEnergyFlux`, `hasDerivAt_canonicalScalarEnergy_evolve_of_isQNMEigenmode`,
  `singleQNMEnergyFlux_pos_iff_mem_superradiantDisk`,
  `hasDerivAt_canonicalScalarEnergy_qnm_pos_iff`: PDE-derived single-QNM energy flux and
  superradiant disk criterion.
- `qnmPositiveEnergyUpper`, `qnmPositiveEnergyLower`, `qnmPositiveEnergyRegion`,
  `qnm_canonicalScalarEnergy_pos_iff`, `qnm_scalarEnergy_pos_iff_of_mul_eq_zero`,
  `qnm_scalarEnergy_pos_iff_of_q_eq_zero`,
  `schwarzschildHeightDeriv`, `schwarzschildHeightSecondDeriv`,
  `hasDerivAt_scalarEnergy_schwarzschild`, `qnm_scalarEnergy_pos_iff_schwarzschild`,
  `qnm_unshifted_scalarEnergy_pos_of_lt_eight`,
  `qnm_unshifted_scalarEnergy_pos_of_hasDerivAt`: Theorem 1, branch
  non-vacuity, $q = 0$ and Schwarzschild $\mu = 0$ specializations, and unconditional positivity of
  $E_\psi$.
- `twoQNMFlux`, `hamiltonianAction_twoQNM`, `hasDerivAt_canonicalScalarEnergy_twoQNM`,
  `twoQNM_determinant_identity`, `exists_transient_superradiance_two_qnm`,
  `exists_transient_superradiance_two_qnm_solution`: PDE-derived two-QNM flux and existence of
  two-QNM superpositions with
  $\partial_\tau \tilde{E}_\psi(0) > 0$ from distinct decaying modes in $S_2$, proved under
  standard Lean axioms.

## Source correspondence

- `paper.tex` (`arXiv:2503.05871v2`), Sections 3.2 & 4:
  `\label{hamchi}`, and Section 4 two-QNM flux.

## Formalization Notes

See `README.md#formalization-notes` regarding Line 2 of `\label{eq:Epsi_flux}`: the flux law,
Theorem 1, and the two-QNM flux hold for
$\tilde{E}_\psi$ (`canonicalScalarEnergy`, agreeing with $E_\psi$ when $\mu q = 0$), whereas
unshifted $E_\psi$ is unconditionally positive for $\mu^2 < 8$ on unconstrained continuous
triples (`qnm_unshifted_scalarEnergy_pos_of_lt_eight`) and for $\mu^2 \le 11$ on $C^1([0, 1])$
modes (`qnm_unshifted_scalarEnergy_pos_of_hasDerivAt`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_05871

/-! ### QNM Eigenvalue Condition and Time-Harmonic Mode Evolution -/

/-- Pointwise QNM eigenvalue condition $\mathcal{H} (Z, -i\omega Z)^T = \omega (Z, -i\omega
Z)^T$. -/
def IsQNMEigenmode (μ q kSq : ℝ) (ft dft hp hpp : ℝ → ℝ) (ω : ℂ)
    (Z Z_z Z_zz : ℝ → ℂ) : Prop :=
  ∀ z ∈ Set.Ioo (0 : ℝ) 1,
    hamiltonianAction μ q kSq z (ft z) (dft z) (hp z) (hpp z)
      (Z z) (Z_z z) (Z_zz z) (-Complex.I * ω * Z z) (-Complex.I * ω * Z_z z) =
      (ω * Z z, ω * (-Complex.I * ω * Z z))

theorem isQNMEigenmode_iff (μ q kSq : ℝ) (ft dft hp hpp : ℝ → ℝ) (ω : ℂ)
    (Z Z_z Z_zz : ℝ → ℂ) :
    IsQNMEigenmode μ q kSq ft dft hp hpp ω Z Z_z Z_zz ↔
      ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        hamiltonianAction μ q kSq z (ft z) (dft z) (hp z) (hpp z)
          (Z z) (Z_z z) (Z_zz z) (-Complex.I * ω * Z z) (-Complex.I * ω * Z_z z) =
          (ω * Z z, ω * (-Complex.I * ω * Z z)) :=
  Iff.rfl

/-- The first component of $\mathcal{H} (Z, -i\omega Z)^T = \omega (Z, -i\omega Z)^T$ holds
identically since $i (-i \omega Z) = \omega Z$. -/
theorem hamiltonianAction_fst_qnm (μ q kSq z ft dft hp hpp : ℝ) (ω : ℂ) (Z Z_z Z_zz : ℂ) :
    (hamiltonianAction μ q kSq z ft dft hp hpp Z Z_z Z_zz
      (-Complex.I * ω * Z) (-Complex.I * ω * Z_z)).1 = ω * Z := by
  rw [hamiltonianAction_def]
  calc Complex.I * (-Complex.I * ω * Z) = -(Complex.I * Complex.I) * (ω * Z) := by ring
    _ = ω * Z := by simp

/-- Time-harmonic evolution $\xi(\tau, z) = e^{-i \omega \tau} \xi_0(z)$ of a mode state. -/
def HyperboloidalMode.evolve (ω : ℂ) (τ : ℝ) (ξ₀ : HyperboloidalMode) : HyperboloidalMode :=
  Complex.exp (-Complex.I * ω * (τ : ℂ)) • ξ₀

theorem HyperboloidalMode.evolve_def (ω : ℂ) (τ : ℝ) (ξ₀ : HyperboloidalMode) :
    ξ₀.evolve ω τ = Complex.exp (-Complex.I * ω * (τ : ℂ)) • ξ₀ := by
  unfold HyperboloidalMode.evolve; rfl

@[simp]
theorem evolve_apply_χ (ω : ℂ) (τ : ℝ) (ξ₀ : HyperboloidalMode) (z : ℝ) :
    (ξ₀.evolve ω τ).χ z = Complex.exp (-Complex.I * ω * (τ : ℂ)) * ξ₀.χ z := by
  rw [HyperboloidalMode.evolve_def, HyperboloidalMode.smul_χ]

@[simp]
theorem evolve_apply_χ_z (ω : ℂ) (τ : ℝ) (ξ₀ : HyperboloidalMode) (z : ℝ) :
    (ξ₀.evolve ω τ).χ_z z = Complex.exp (-Complex.I * ω * (τ : ℂ)) * ξ₀.χ_z z := by
  rw [HyperboloidalMode.evolve_def, HyperboloidalMode.smul_χ_z]

@[simp]
theorem evolve_apply_χ_t (ω : ℂ) (τ : ℝ) (ξ₀ : HyperboloidalMode) (z : ℝ) :
    (ξ₀.evolve ω τ).χ_t z = Complex.exp (-Complex.I * ω * (τ : ℂ)) * ξ₀.χ_t z := by
  rw [HyperboloidalMode.evolve_def, HyperboloidalMode.smul_χ_t]

/-- Squared modulus of $e^{-i\omega\tau}$ for real $\tau$:
$|e^{-i \omega \tau}|^2 = e^{2 (\mathrm{Im}\, \omega) \tau}$. -/
theorem normSq_exp_neg_I_mul (ω : ℂ) (τ : ℝ) :
    Complex.normSq (Complex.exp (-Complex.I * ω * (τ : ℂ))) = Real.exp (2 * ω.im * τ) := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
  have hre : (-Complex.I * ω * (τ : ℂ)).re = ω.im * τ := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [hre, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- Exponential scaling of unshifted scalar energy:
$E_\psi[e^{-i\omega\tau} \xi_0] = e^{2 (\mathrm{Im}\, \omega) \tau} E_\psi[\xi_0]$. -/
theorem scalarEnergy_evolve (μ q kSq : ℝ) (hp : ℝ → ℝ) (ω : ℂ) (τ : ℝ) (ξ₀ : HyperboloidalMode) :
    scalarEnergy μ q kSq hp (ξ₀.evolve ω τ) =
      Real.exp (2 * ω.im * τ) * scalarEnergy μ q kSq hp ξ₀ := by
  rw [HyperboloidalMode.evolve_def, scalarEnergy_smul, normSq_exp_neg_I_mul]

/-- Exponential scaling of canonical boundary-gauge energy:
$\tilde{E}_\psi[e^{-i\omega\tau} \xi_0] =
e^{2 (\mathrm{Im}\, \omega) \tau} \tilde{E}_\psi[\xi_0]$. -/
theorem canonicalScalarEnergy_evolve (μ q kSq : ℝ) (hp : ℝ → ℝ) (ω : ℂ) (τ : ℝ)
    (ξ₀ : HyperboloidalMode) :
    canonicalScalarEnergy μ q kSq hp (ξ₀.evolve ω τ) =
      Real.exp (2 * ω.im * τ) * canonicalScalarEnergy μ q kSq hp ξ₀ := by
  rw [HyperboloidalMode.evolve_def, canonicalScalarEnergy_smul, normSq_exp_neg_I_mul]

/-- Time derivative of the single-QNM unshifted scalar energy trajectory. -/
theorem hasDerivAt_scalarEnergy_evolve (μ q kSq : ℝ) (hp : ℝ → ℝ) (ω : ℂ)
    (ξ₀ : HyperboloidalMode) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ scalarEnergy μ q kSq hp (ξ₀.evolve ω t))
      (2 * ω.im * Real.exp (2 * ω.im * τ) * scalarEnergy μ q kSq hp ξ₀) τ := by
  rw [funext fun t ↦ scalarEnergy_evolve μ q kSq hp ω t ξ₀]
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * ω.im * t) (2 * ω.im) τ := by
    simpa using (hasDerivAt_id τ).const_mul (2 * ω.im)
  convert (hlin.exp).mul_const (scalarEnergy μ q kSq hp ξ₀) using 1; ring

/-- Time derivative of the single-QNM canonical energy trajectory. -/
theorem hasDerivAt_canonicalScalarEnergy_evolve (μ q kSq : ℝ) (hp : ℝ → ℝ) (ω : ℂ)
    (ξ₀ : HyperboloidalMode) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ canonicalScalarEnergy μ q kSq hp (ξ₀.evolve ω t))
      (2 * ω.im * Real.exp (2 * ω.im * τ) * canonicalScalarEnergy μ q kSq hp ξ₀) τ := by
  rw [funext fun t ↦ canonicalScalarEnergy_evolve μ q kSq hp ω t ξ₀]
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * ω.im * t) (2 * ω.im) τ := by
    simpa using (hasDerivAt_id τ).const_mul (2 * ω.im)
  convert (hlin.exp).mul_const (canonicalScalarEnergy μ q kSq hp ξ₀) using 1; ring

/-! ### Shared Two-Mode PDE Superposition and Flux Helpers -/

private lemma hasDerivAt_coeff_exp_mul (c ω v : ℂ) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * Complex.exp (-Complex.I * ω * (t : ℂ)) * v)
      (c * Complex.exp (-Complex.I * ω * (τ : ℂ)) * (-Complex.I * ω * v)) τ := by
  have hofR : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) τ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_id' τ)
  exact ((((hofR.const_mul (-Complex.I * ω)).cexp).const_mul c).mul_const v).congr_deriv
    (by ring)

private lemma continuous_coeff_exp (c ω : ℂ) :
    Continuous (fun t : ℝ ↦ c * Complex.exp (-Complex.I * ω * (t : ℂ))) :=
  continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private lemma continuousOn_prod_mul {a f : ℝ → ℂ} (ha : Continuous a)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (Function.uncurry fun t z ↦ a t * f z) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
  (ha.comp continuous_fst).continuousOn.mul
    (hf.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)

private lemma mul_conj_exp_neg_I_mul (ω₁ ω₂ : ℂ) (τ : ℝ) :
    Complex.exp (-Complex.I * ω₁ * (τ : ℂ)) *
      starRingEnd ℂ (Complex.exp (-Complex.I * ω₂ * (τ : ℂ))) =
      Complex.exp (-Complex.I * (ω₁ - starRingEnd ℂ ω₂) * (τ : ℂ)) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1; simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring

private lemma twoQNMFlux_eval_identity (μ q : ℝ) (ω₁ ω₂ A₁ A₂ : ℂ) :
    -2 * Complex.normSq (-Complex.I * ω₁ * A₁ + -Complex.I * ω₂ * A₂) +
        μ * (-2 * q * (Complex.I * starRingEnd ℂ (A₁ + A₂) *
          (-Complex.I * ω₁ * A₁ + -Complex.I * ω₂ * A₂)).re) =
      -2 * (Complex.normSq ω₁ + μ * q * ω₁.re) * Complex.normSq A₁ -
        2 * (Complex.normSq ω₂ + μ * q * ω₂.re) * Complex.normSq A₂ -
        2 * (A₁ * starRingEnd ℂ A₂ *
          (2 * ω₁ * starRingEnd ℂ ω₂ + (μ * q : ℝ) * (ω₁ + starRingEnd ℂ ω₂))).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Linearity of `\label{eq:Hamiltonian}` on any two-QNM superposition:
$c_1 e^{-i\omega_1\tau}\xi_1 + c_2 e^{-i\omega_2\tau}\xi_2$ satisfies the hyperboloidal
Hamiltonian equation pointwise on $(0, 1)$. -/
theorem hamiltonianAction_twoQNM {μ q kSq : ℝ} {ft dft hp hpp : ℝ → ℝ}
    (c₁ c₂ : ℂ) {ω₁ ω₂ : ℂ} {Z₁ Z₁_z Z₁_zz Z₂ Z₂_z Z₂_zz : ℝ → ℂ}
    (hmode₁ : IsQNMEigenmode μ q kSq ft dft hp hpp ω₁ Z₁ Z₁_z Z₁_zz)
    (hmode₂ : IsQNMEigenmode μ q kSq ft dft hp hpp ω₂ Z₂ Z₂_z Z₂_zz)
    (τ : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    let a₁ : ℂ := c₁ * Complex.exp (-Complex.I * ω₁ * (τ : ℂ))
    let a₂ : ℂ := c₂ * Complex.exp (-Complex.I * ω₂ * (τ : ℂ))
    let ξ : HyperboloidalMode :=
      c₁ • HyperboloidalMode.evolve ω₁ τ ⟨Z₁, Z₁_z, fun x ↦ -Complex.I * ω₁ * Z₁ x⟩ +
        c₂ • HyperboloidalMode.evolve ω₂ τ ⟨Z₂, Z₂_z, fun x ↦ -Complex.I * ω₂ * Z₂ x⟩
    hamiltonianAction μ q kSq z (ft z) (dft z) (hp z) (hpp z)
      (ξ.χ z) (ξ.χ_z z) (a₁ * Z₁_zz z + a₂ * Z₂_zz z)
      (ξ.χ_t z) (a₁ * (-Complex.I * ω₁ * Z₁_z z) + a₂ * (-Complex.I * ω₂ * Z₂_z z)) =
      (Complex.I * ξ.χ_t z,
        Complex.I * (a₁ * (-Complex.I * ω₁ * (-Complex.I * ω₁ * Z₁ z)) +
          a₂ * (-Complex.I * ω₂ * (-Complex.I * ω₂ * Z₂ z)))) := by
  intro a₁ a₂ ξ
  have hadd := hamiltonianAction_add μ q kSq z (ft z) (dft z) (hp z) (hpp z)
    (a₁ * Z₁ z) (a₂ * Z₂ z) (a₁ * Z₁_z z) (a₂ * Z₂_z z) (a₁ * Z₁_zz z) (a₂ * Z₂_zz z)
    (a₁ * (-Complex.I * ω₁ * Z₁ z)) (a₂ * (-Complex.I * ω₂ * Z₂ z))
    (a₁ * (-Complex.I * ω₁ * Z₁_z z)) (a₂ * (-Complex.I * ω₂ * Z₂_z z))
  have hs1 := hamiltonianAction_smul μ q kSq z (ft z) (dft z) (hp z) (hpp z)
    a₁ (Z₁ z) (Z₁_z z) (Z₁_zz z) (-Complex.I * ω₁ * Z₁ z) (-Complex.I * ω₁ * Z₁_z z)
  have hs2 := hamiltonianAction_smul μ q kSq z (ft z) (dft z) (hp z) (hpp z)
    a₂ (Z₂ z) (Z₂_z z) (Z₂_zz z) (-Complex.I * ω₂ * Z₂ z) (-Complex.I * ω₂ * Z₂_z z)
  have hξ1 : ξ.χ z = a₁ * Z₁ z + a₂ * Z₂ z := by simp [ξ, a₁, a₂, mul_assoc]
  have hξ2 : ξ.χ_z z = a₁ * Z₁_z z + a₂ * Z₂_z z := by simp [ξ, a₁, a₂, mul_assoc]
  have hξ3 : ξ.χ_t z = a₁ * (-Complex.I * ω₁ * Z₁ z) + a₂ * (-Complex.I * ω₂ * Z₂ z) := by
    simp [ξ, a₁, a₂, mul_assoc]
  rw [hξ1, hξ2, hξ3, hadd, hs1, hs2,
    (isQNMEigenmode_iff _ _ _ _ _ _ _ _ _ _ _).mp hmode₁ z hz,
    (isQNMEigenmode_iff _ _ _ _ _ _ _ _ _ _ _).mp hmode₂ z hz]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    calc a₁ * (ω₁ * Z₁ z) + a₂ * (ω₂ * Z₂ z) =
          -(Complex.I * Complex.I) * (a₁ * (ω₁ * Z₁ z) + a₂ * (ω₂ * Z₂ z)) := by simp
      _ = Complex.I * (a₁ * (-Complex.I * ω₁ * Z₁ z) + a₂ * (-Complex.I * ω₂ * Z₂ z)) := by ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    calc a₁ * (ω₁ * (-Complex.I * ω₁ * Z₁ z)) + a₂ * (ω₂ * (-Complex.I * ω₂ * Z₂ z)) =
          -(Complex.I * Complex.I) * (a₁ * (ω₁ * (-Complex.I * ω₁ * Z₁ z)) +
            a₂ * (ω₂ * (-Complex.I * ω₂ * Z₂ z))) := by simp
      _ = Complex.I * (a₁ * (-Complex.I * ω₁ * (-Complex.I * ω₁ * Z₁ z)) +
          a₂ * (-Complex.I * ω₂ * (-Complex.I * ω₂ * Z₂ z))) := by ring

private lemma hasDerivAt_canonicalScalarEnergy_twoQNM_raw
    {μ q kSq zc : ℝ} (hμ12 : μ ^ 2 < 12) (hroot : IsCauchyHorizonRoot μ zc)
    (c₁ c₂ : ℂ) {ω₁ ω₂ : ℂ} {Z₁ Z₁_z Z₁_zz Z₂ Z₂_z Z₂_zz : ℝ → ℂ}
    (hZ₁ : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z₁ (Z₁_z z) z)
    (hZ₁_z : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z₁_z (Z₁_zz z) z)
    (hZ₂ : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z₂ (Z₂_z z) z)
    (hZ₂_z : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z₂_z (Z₂_zz z) z)
    (hmode₁ : IsQNMEigenmode μ q kSq (hyperboloidalBlackening μ)
      (hyperboloidalBlackeningDeriv μ) (hyperboloidalHeightDeriv μ zc)
      (hyperboloidalHeightSecondDeriv μ zc) ω₁ Z₁ Z₁_z Z₁_zz)
    (hmode₂ : IsQNMEigenmode μ q kSq (hyperboloidalBlackening μ)
      (hyperboloidalBlackeningDeriv μ) (hyperboloidalHeightDeriv μ zc)
      (hyperboloidalHeightSecondDeriv μ zc) ω₂ Z₂ Z₂_z Z₂_zz)
    (τ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ canonicalScalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
        (c₁ • HyperboloidalMode.evolve ω₁ t ⟨Z₁, Z₁_z, fun z ↦ -Complex.I * ω₁ * Z₁ z⟩ +
          c₂ • HyperboloidalMode.evolve ω₂ t ⟨Z₂, Z₂_z, fun z ↦ -Complex.I * ω₂ * Z₂ z⟩))
      (-(Complex.normSq c₁) * 2 * Real.exp (2 * ω₁.im * τ) *
          (Complex.normSq ω₁ + μ * q * ω₁.re) * Complex.normSq (Z₁ 1) -
        (Complex.normSq c₂) * 2 * Real.exp (2 * ω₂.im * τ) *
          (Complex.normSq ω₂ + μ * q * ω₂.re) * Complex.normSq (Z₂ 1) -
        2 * (c₁ * starRingEnd ℂ c₂ *
          Complex.exp (-Complex.I * (ω₁ - starRingEnd ℂ ω₂) * (τ : ℂ)) *
          (2 * ω₁ * starRingEnd ℂ ω₂ + (μ * q : ℝ) * (ω₁ + starRingEnd ℂ ω₂)) *
          Z₁ 1 * starRingEnd ℂ (Z₂ 1)).re) τ := by
  let a₁ : ℝ → ℂ := fun t ↦ c₁ * Complex.exp (-Complex.I * ω₁ * (t : ℂ))
  let a₂ : ℝ → ℂ := fun t ↦ c₂ * Complex.exp (-Complex.I * ω₂ * (t : ℂ))
  let χ : ℝ → ℝ → ℂ := fun t z ↦ a₁ t * Z₁ z + a₂ t * Z₂ z
  let χ_z : ℝ → ℝ → ℂ := fun t z ↦ a₁ t * Z₁_z z + a₂ t * Z₂_z z
  let χ_zz : ℝ → ℝ → ℂ := fun t z ↦ a₁ t * Z₁_zz z + a₂ t * Z₂_zz z
  let χ_t : ℝ → ℝ → ℂ := fun t z ↦ a₁ t * (-Complex.I * ω₁ * Z₁ z) +
    a₂ t * (-Complex.I * ω₂ * Z₂ z)
  let χ_tz : ℝ → ℝ → ℂ := fun t z ↦ a₁ t * (-Complex.I * ω₁ * Z₁_z z) +
    a₂ t * (-Complex.I * ω₂ * Z₂_z z)
  let χ_tt : ℝ → ℝ → ℂ := fun t z ↦ a₁ t * (-Complex.I * ω₁ * (-Complex.I * ω₁ * Z₁ z)) +
    a₂ t * (-Complex.I * ω₂ * (-Complex.I * ω₂ * Z₂ z))
  have ha₁_c := continuous_coeff_exp c₁ ω₁
  have ha₂_c := continuous_coeff_exp c₂ ω₂
  have hZ₁_c : ContinuousOn Z₁ (Set.Icc 0 1) :=
    fun z hz ↦ (hZ₁ z hz).continuousAt.continuousWithinAt
  have hZ₁z_c : ContinuousOn Z₁_z (Set.Icc 0 1) :=
    fun z hz ↦ (hZ₁_z z hz).continuousAt.continuousWithinAt
  have hZ₂_c : ContinuousOn Z₂ (Set.Icc 0 1) :=
    fun z hz ↦ (hZ₂ z hz).continuousAt.continuousWithinAt
  have hZ₂z_c : ContinuousOn Z₂_z (Set.Icc 0 1) :=
    fun z hz ↦ (hZ₂_z z hz).continuousAt.continuousWithinAt
  have hcont2 : ∀ {f₁ f₂ : ℝ → ℂ}, ContinuousOn f₁ (Set.Icc 0 1) →
      ContinuousOn f₂ (Set.Icc 0 1) →
      ContinuousOn (Function.uncurry fun t z ↦ a₁ t * f₁ z + a₂ t * f₂ z)
        (Set.univ ×ˢ Set.Icc 0 1) :=
    fun hf₁ hf₂ ↦ (continuousOn_prod_mul ha₁_c hf₁).add (continuousOn_prod_mul ha₂_c hf₂)
  have hstate : (fun t ↦ canonicalScalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
        ⟨χ t, χ_z t, χ_t t⟩) =
      fun t ↦ canonicalScalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
        (c₁ • HyperboloidalMode.evolve ω₁ t ⟨Z₁, Z₁_z, fun z ↦ -Complex.I * ω₁ * Z₁ z⟩ +
          c₂ • HyperboloidalMode.evolve ω₂ t ⟨Z₂, Z₂_z, fun z ↦ -Complex.I * ω₂ * Z₂ z⟩) := by
    ext t; congr 1; ext z <;> simp [χ, χ_z, χ_t, a₁, a₂, mul_assoc]
  have hpde : ∀ z ∈ Set.Ioo (0 : ℝ) 1, hamiltonianAction μ q kSq z (hyperboloidalBlackening μ z)
        (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
        (hyperboloidalHeightSecondDeriv μ zc z) (χ τ z) (χ_z τ z) (χ_zz τ z)
        (χ_t τ z) (χ_tz τ z) = (Complex.I * χ_t τ z, Complex.I * χ_tt τ z) := by
    intro z hz
    have hsol := hamiltonianAction_twoQNM c₁ c₂ hmode₁ hmode₂ τ hz
    simpa [χ, χ_z, χ_zz, χ_t, χ_tz, χ_tt, a₁, a₂, mul_assoc] using hsol
  have hflux := hasDerivAt_canonicalScalarEnergy (kSq := kSq) (χ := χ) (χ_z := χ_z)
    (χ_zz := χ_zz) (χ_t := χ_t) (χ_tz := χ_tz) (χ_tt := χ_tt) hμ12 hroot Filter.univ_mem
    (hcont2 hZ₁_c hZ₂_c) (hcont2 hZ₁z_c hZ₂z_c)
    (hcont2 (continuousOn_const.mul hZ₁_c) (continuousOn_const.mul hZ₂_c))
    (hcont2 (continuousOn_const.mul hZ₁z_c) (continuousOn_const.mul hZ₂z_c))
    (hcont2 (continuousOn_const.mul (continuousOn_const.mul hZ₁_c))
      (continuousOn_const.mul (continuousOn_const.mul hZ₂_c)))
    (fun t _ z _ ↦ (hasDerivAt_coeff_exp_mul c₁ ω₁ (Z₁ z) t).fun_add
      (hasDerivAt_coeff_exp_mul c₂ ω₂ (Z₂ z) t))
    (fun t _ z _ ↦ (hasDerivAt_coeff_exp_mul c₁ ω₁ (Z₁_z z) t).fun_add
      (hasDerivAt_coeff_exp_mul c₂ ω₂ (Z₂_z z) t))
    (fun t _ z _ ↦ (hasDerivAt_coeff_exp_mul c₁ ω₁ (-Complex.I * ω₁ * Z₁ z) t).fun_add
      (hasDerivAt_coeff_exp_mul c₂ ω₂ (-Complex.I * ω₂ * Z₂ z) t))
    (fun z hz ↦ ((hZ₁ z ⟨hz.1.le, hz.2.le⟩).const_mul (a₁ τ)).fun_add
      ((hZ₂ z ⟨hz.1.le, hz.2.le⟩).const_mul (a₂ τ)))
    (fun z hz ↦ ((hZ₁_z z ⟨hz.1.le, hz.2.le⟩).const_mul (a₁ τ)).fun_add
      ((hZ₂_z z ⟨hz.1.le, hz.2.le⟩).const_mul (a₂ τ)))
    (fun z hz ↦ by
      have hrew : χ_t τ = fun x ↦
          (a₁ τ * (-Complex.I * ω₁)) * Z₁ x + (a₂ τ * (-Complex.I * ω₂)) * Z₂ x := by
        ext x; dsimp only [χ_t]; ring
      rw [hrew]
      simpa [χ_tz, mul_assoc] using
        ((hZ₁ z ⟨hz.1.le, hz.2.le⟩).const_mul (a₁ τ * (-Complex.I * ω₁))).fun_add
          ((hZ₂ z ⟨hz.1.le, hz.2.le⟩).const_mul (a₂ τ * (-Complex.I * ω₂))))
    hpde
  rw [hstate] at hflux; refine hflux.congr_deriv ?_; rw [chargeFluxRegular_one]
  let A₁ : ℂ := a₁ τ * Z₁ 1; let A₂ : ℂ := a₂ τ * Z₂ 1
  have hχt1 : χ_t τ 1 = -Complex.I * ω₁ * A₁ + -Complex.I * ω₂ * A₂ := by
    dsimp only [χ_t, A₁, A₂]; ring
  rw [show χ τ 1 = A₁ + A₂ from rfl, hχt1, twoQNMFlux_eval_identity]
  have hN₁ : Complex.normSq A₁ =
      Complex.normSq c₁ * Real.exp (2 * ω₁.im * τ) * Complex.normSq (Z₁ 1) := by
    dsimp only [A₁, a₁]; rw [Complex.normSq_mul, Complex.normSq_mul, normSq_exp_neg_I_mul]
  have hN₂ : Complex.normSq A₂ =
      Complex.normSq c₂ * Real.exp (2 * ω₂.im * τ) * Complex.normSq (Z₂ 1) := by
    dsimp only [A₂, a₂]; rw [Complex.normSq_mul, Complex.normSq_mul, normSq_exp_neg_I_mul]
  have hcross : A₁ * starRingEnd ℂ A₂ = c₁ * starRingEnd ℂ c₂ *
      Complex.exp (-Complex.I * (ω₁ - starRingEnd ℂ ω₂) * (τ : ℂ)) *
      Z₁ 1 * starRingEnd ℂ (Z₂ 1) := by
    dsimp only [A₁, A₂, a₁, a₂]; simp only [map_mul]
    calc c₁ * Complex.exp (-Complex.I * ω₁ * (τ : ℂ)) * Z₁ 1 *
          (starRingEnd ℂ c₂ * starRingEnd ℂ (Complex.exp (-Complex.I * ω₂ * (τ : ℂ))) *
            starRingEnd ℂ (Z₂ 1)) =
          c₁ * starRingEnd ℂ c₂ * (Complex.exp (-Complex.I * ω₁ * (τ : ℂ)) *
            starRingEnd ℂ (Complex.exp (-Complex.I * ω₂ * (τ : ℂ)))) *
            Z₁ 1 * starRingEnd ℂ (Z₂ 1) := by ring
      _ = _ := by rw [mul_conj_exp_neg_I_mul]
  rw [hN₁, hN₂, hcross]; ring_nf

/-! ### Derived Single-QNM Energy Flux and Superradiant Disk Condition -/

/-- The single-QNM energy flux:
$\partial_\tau \tilde{E}_\psi^{\mathrm{QNM}}(\tau) =
-2 e^{2 (\mathrm{Im}\, \omega) \tau} (|\omega|^2 + \mu q\, \mathrm{Re}\, \omega) |Z(1)|^2$. -/
def singleQNMEnergyFlux (μ q : ℝ) (ω Z1 : ℂ) (τ : ℝ) : ℝ :=
  -2 * Real.exp (2 * ω.im * τ) * (Complex.normSq ω + μ * q * ω.re) * Complex.normSq Z1

theorem singleQNMEnergyFlux_def (μ q : ℝ) (ω Z1 : ℂ) (τ : ℝ) :
    singleQNMEnergyFlux μ q ω Z1 τ =
      -2 * Real.exp (2 * ω.im * τ) * (Complex.normSq ω + μ * q * ω.re) * Complex.normSq Z1 := by
  unfold singleQNMEnergyFlux; rfl

/-- **Derived Single-QNM Energy Flux Identity**:
for any $C^2([0, 1])$ QNM eigenmode $(Z, \omega)$ of `\label{hamchi}` with $\mu^2 < 12$,
$\frac{d}{d\tau} \tilde{E}_\psi[e^{-i\omega\tau}\xi_0] =
\mathrm{singleQNMEnergyFlux}\ \mu\ q\ \omega\ (Z\, 1)\ \tau$. -/
theorem hasDerivAt_canonicalScalarEnergy_evolve_of_isQNMEigenmode
    {μ q kSq zc : ℝ} (hμ12 : μ ^ 2 < 12) (hroot : IsCauchyHorizonRoot μ zc)
    {ω : ℂ} {Z Z_z Z_zz : ℝ → ℂ} (hZ : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z (Z_z z) z)
    (hZ_z : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z_z (Z_zz z) z)
    (hmode : IsQNMEigenmode μ q kSq (hyperboloidalBlackening μ)
      (hyperboloidalBlackeningDeriv μ) (hyperboloidalHeightDeriv μ zc)
      (hyperboloidalHeightSecondDeriv μ zc) ω Z Z_z Z_zz) (τ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ canonicalScalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
        (HyperboloidalMode.evolve ω t ⟨Z, Z_z, fun z ↦ -Complex.I * ω * Z z⟩))
      (singleQNMEnergyFlux μ q ω (Z 1) τ) τ := by
  have hraw := hasDerivAt_canonicalScalarEnergy_twoQNM_raw
    hμ12 hroot 1 0 hZ hZ_z hZ hZ_z hmode hmode τ
  simp only [one_smul, zero_smul, add_zero, Complex.normSq_one, map_zero, mul_zero, zero_mul,
    sub_zero, Complex.zero_re] at hraw
  refine hraw.congr_deriv ?_; rw [singleQNMEnergyFlux_def]; ring

/-- Single-QNM superradiant growth equivalence for $Z(1) \ne 0$. -/
theorem singleQNMEnergyFlux_pos_iff_mem_superradiantDisk {μ q : ℝ} {ω Z1 : ℂ} (hZ1 : Z1 ≠ 0) :
    (∀ τ : ℝ, 0 < singleQNMEnergyFlux μ q ω Z1 τ) ↔ ω ∈ superradiantDisk μ q := by
  have hZ1_pos : 0 < Complex.normSq Z1 := Complex.normSq_pos.mpr hZ1
  rw [mem_superradiantDisk_iff]
  constructor
  · intro h; have h0 := h 0; rw [singleQNMEnergyFlux_def] at h0
    simp only [mul_zero, Real.exp_zero, mul_one] at h0; nlinarith
  · intro hdisk τ; rw [singleQNMEnergyFlux_def]
    have hexp : 0 < Real.exp (2 * ω.im * τ) := Real.exp_pos _
    have h1 : 0 < -2 * Real.exp (2 * ω.im * τ) * (Complex.normSq ω + μ * q * ω.re) := by
      nlinarith
    exact mul_pos h1 hZ1_pos

/-- PDE-derived superradiant disk equivalence: for a $C^2([0, 1])$
QNM eigenmode with $Z(1) \ne 0$ and $\mu^2 < 12$,
$\forall \tau \in \mathbb{R},\; \partial_\tau \tilde{E}_\psi[e^{-i\omega\tau}\xi_0] > 0 \iff
\omega \in \mathrm{superradiantDisk}\ \mu\ q$. -/
theorem hasDerivAt_canonicalScalarEnergy_qnm_pos_iff
    {μ q kSq zc : ℝ} (hμ12 : μ ^ 2 < 12) (hroot : IsCauchyHorizonRoot μ zc)
    {ω : ℂ} {Z Z_z Z_zz : ℝ → ℂ} (hZ : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z (Z_z z) z)
    (hZ_z : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z_z (Z_zz z) z) (hZ1 : Z 1 ≠ 0)
    (hmode : IsQNMEigenmode μ q kSq (hyperboloidalBlackening μ)
      (hyperboloidalBlackeningDeriv μ) (hyperboloidalHeightDeriv μ zc)
      (hyperboloidalHeightSecondDeriv μ zc) ω Z Z_z Z_zz) :
    (∀ τ : ℝ, 0 < deriv (fun t : ℝ ↦ canonicalScalarEnergy μ q kSq
        (hyperboloidalHeightDeriv μ zc)
        (HyperboloidalMode.evolve ω t ⟨Z, Z_z, fun z ↦ -Complex.I * ω * Z z⟩)) τ) ↔
      ω ∈ superradiantDisk μ q := by
  have hderiv : ∀ τ : ℝ,
      deriv (fun t : ℝ ↦ canonicalScalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
        (HyperboloidalMode.evolve ω t ⟨Z, Z_z, fun z ↦ -Complex.I * ω * Z z⟩)) τ =
        singleQNMEnergyFlux μ q ω (Z 1) τ :=
    fun τ ↦ (hasDerivAt_canonicalScalarEnergy_evolve_of_isQNMEigenmode
      hμ12 hroot hZ hZ_z hmode τ).deriv
  simp_rw [hderiv]; exact singleQNMEnergyFlux_pos_iff_mem_superradiantDisk hZ1

/-! ### Theorem 1: Positivity Region for QNM Energies -/

/-- The upper half-plane component $S_1$ of the positive-energy QNM region.
-/
def qnmPositiveEnergyUpper (μ q : ℝ) : Set ℂ :=
  {ω : ℂ | 0 < ω.im ∧ (ω.re + μ * q / 2) ^ 2 + ω.im ^ 2 < (μ * q / 2) ^ 2}

theorem qnmPositiveEnergyUpper_def (μ q : ℝ) :
    qnmPositiveEnergyUpper μ q =
      {ω : ℂ | 0 < ω.im ∧ (ω.re + μ * q / 2) ^ 2 + ω.im ^ 2 < (μ * q / 2) ^ 2} := by
  unfold qnmPositiveEnergyUpper; rfl

/-- The lower half-plane component $S_2$ of the positive-energy QNM region.
-/
def qnmPositiveEnergyLower (μ q : ℝ) : Set ℂ :=
  {ω : ℂ | ω.im < 0 ∧ (μ * q / 2) ^ 2 < (ω.re + μ * q / 2) ^ 2 + ω.im ^ 2}

theorem qnmPositiveEnergyLower_def (μ q : ℝ) :
    qnmPositiveEnergyLower μ q =
      {ω : ℂ | ω.im < 0 ∧ (μ * q / 2) ^ 2 < (ω.re + μ * q / 2) ^ 2 + ω.im ^ 2} := by
  unfold qnmPositiveEnergyLower; rfl

/-- The positive-energy QNM region $S = S_1 \cup S_2$. -/
def qnmPositiveEnergyRegion (μ q : ℝ) : Set ℂ :=
  qnmPositiveEnergyUpper μ q ∪ qnmPositiveEnergyLower μ q

theorem qnmPositiveEnergyRegion_def (μ q : ℝ) :
    qnmPositiveEnergyRegion μ q =
      qnmPositiveEnergyUpper μ q ∪ qnmPositiveEnergyLower μ q := by
  unfold qnmPositiveEnergyRegion; rfl

@[simp, grind =]
theorem mem_qnmPositiveEnergyUpper_iff {μ q : ℝ} {ω : ℂ} :
    ω ∈ qnmPositiveEnergyUpper μ q ↔ 0 < ω.im ∧ Complex.normSq ω + μ * q * ω.re < 0 := by
  rw [qnmPositiveEnergyUpper_def, Set.mem_ofPred_eq, Complex.normSq_apply]
  constructor <;> rintro ⟨him, h⟩ <;> refine ⟨him, ?_⟩ <;> nlinarith

@[simp, grind =]
theorem mem_qnmPositiveEnergyLower_iff {μ q : ℝ} {ω : ℂ} :
    ω ∈ qnmPositiveEnergyLower μ q ↔ ω.im < 0 ∧ 0 < Complex.normSq ω + μ * q * ω.re := by
  rw [qnmPositiveEnergyLower_def, Set.mem_ofPred_eq, Complex.normSq_apply]
  constructor <;> rintro ⟨him, h⟩ <;> refine ⟨him, ?_⟩ <;> nlinarith

@[simp, grind =]
theorem mem_qnmPositiveEnergyRegion_iff {μ q : ℝ} {ω : ℂ} :
    ω ∈ qnmPositiveEnergyRegion μ q ↔
      (0 < ω.im ∧ Complex.normSq ω + μ * q * ω.re < 0) ∨
        (ω.im < 0 ∧ 0 < Complex.normSq ω + μ * q * ω.re) := by
  simp [qnmPositiveEnergyRegion_def]

/-- **Theorem 1 (`\label{thm:energy}`, QNM Energy Positivity Theorem)**:
for any $C^2([0, 1])$ scalar QNM solving `\label{hamchi}` with $\mu^2 < 12$,
$\mathrm{Im}\, \omega \ne 0$, and $Z(1) \ne 0$,
$\forall \tau \in \mathbb{R},\; \tilde{E}_\psi[\xi(\tau)] > 0 \iff \omega \in S_1 \cup S_2$. -/
theorem qnm_canonicalScalarEnergy_pos_iff
    {μ q kSq zc : ℝ} (hμ12 : μ ^ 2 < 12) (hroot : IsCauchyHorizonRoot μ zc)
    {ω : ℂ} (him : ω.im ≠ 0) {Z Z_z Z_zz : ℝ → ℂ}
    (hZ : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z (Z_z z) z)
    (hZ_z : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z_z (Z_zz z) z) (hZ1 : Z 1 ≠ 0)
    (hmode : IsQNMEigenmode μ q kSq (hyperboloidalBlackening μ)
      (hyperboloidalBlackeningDeriv μ) (hyperboloidalHeightDeriv μ zc)
      (hyperboloidalHeightSecondDeriv μ zc) ω Z Z_z Z_zz) :
    (∀ τ : ℝ, 0 < canonicalScalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
        (HyperboloidalMode.evolve ω τ ⟨Z, Z_z, fun z ↦ -Complex.I * ω * Z z⟩)) ↔
      ω ∈ qnmPositiveEnergyRegion μ q := by
  let ξ₀ : HyperboloidalMode := ⟨Z, Z_z, fun z ↦ -Complex.I * ω * Z z⟩
  set C : ℝ := canonicalScalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc) ξ₀
  have hC_rel : 2 * ω.im * C =
      -2 * (Complex.normSq ω + μ * q * ω.re) * Complex.normSq (Z 1) := by
    have heq := (hasDerivAt_canonicalScalarEnergy_evolve μ q kSq (hyperboloidalHeightDeriv μ zc)
      ω ξ₀ 0).unique (hasDerivAt_canonicalScalarEnergy_evolve_of_isQNMEigenmode
        hμ12 hroot hZ hZ_z hmode 0)
    rw [singleQNMEnergyFlux_def] at heq; simpa [mul_zero, Real.exp_zero, mul_one] using heq
  have hZ1_pos : 0 < Complex.normSq (Z 1) := Complex.normSq_pos.mpr hZ1
  have hE_pos_iff_C : (∀ τ : ℝ, 0 < canonicalScalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
        (ξ₀.evolve ω τ)) ↔ 0 < C := by
    refine ⟨fun h ↦ by simpa [canonicalScalarEnergy_evolve] using h 0, fun hC τ ↦ ?_⟩
    rw [canonicalScalarEnergy_evolve]; exact mul_pos (Real.exp_pos _) hC
  rw [hE_pos_iff_C, mem_qnmPositiveEnergyRegion_iff]
  rcases lt_trichotomy ω.im 0 with him_neg | him_zero | him_pos
  · constructor
    · intro hC; right; refine ⟨him_neg, ?_⟩
      have hneg : 2 * ω.im * C < 0 := mul_neg_of_neg_of_pos (by linarith) hC; nlinarith
    · rintro (⟨him_pos, _⟩ | ⟨_, hquad⟩)
      · linarith
      · have hneg : 2 * ω.im * C < 0 := by nlinarith
        by_contra hCle; push Not at hCle
        have hge : 0 ≤ 2 * ω.im * C := mul_nonneg_of_nonpos_of_nonpos (by linarith) hCle; linarith
  · exact absurd him_zero him
  · constructor
    · intro hC; left; refine ⟨him_pos, ?_⟩
      have hpos : 0 < 2 * ω.im * C := mul_pos (by linarith) hC; nlinarith
    · rintro (⟨_, hquad⟩ | ⟨him_neg, _⟩)
      · have hpos : 0 < 2 * ω.im * C := by nlinarith
        by_contra hCle; push Not at hCle
        have hle : 2 * ω.im * C ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hCle; linarith
      · linarith

/-- Specialization of Theorem 1 to $\mu q = 0$ (where $\tilde{E}_\psi = E_\psi$ identically) along
a Cauchy horizon root `hroot : IsCauchyHorizonRoot μ zc`. Note that `IsCauchyHorizonRoot μ zc`
is inhabited precisely for neutral scalars on charged $\mathrm{RN\text{-}AdS}_4$
($q = 0, 0 < \mu^2 < 12$, witnessed by `cauchyHorizonZ μ`); the $\mu = 0$ Schwarzschild limit
($z_c \to +\infty$) is handled separately by `qnm_scalarEnergy_pos_iff_schwarzschild`. -/
theorem qnm_scalarEnergy_pos_iff_of_mul_eq_zero
    {μ q kSq zc : ℝ} (hμq : μ * q = 0) (hμ12 : μ ^ 2 < 12) (hroot : IsCauchyHorizonRoot μ zc)
    {ω : ℂ} (him : ω.im ≠ 0) {Z Z_z Z_zz : ℝ → ℂ}
    (hZ : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z (Z_z z) z)
    (hZ_z : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z_z (Z_zz z) z) (hZ1 : Z 1 ≠ 0)
    (hmode : IsQNMEigenmode μ q kSq (hyperboloidalBlackening μ)
      (hyperboloidalBlackeningDeriv μ) (hyperboloidalHeightDeriv μ zc)
      (hyperboloidalHeightSecondDeriv μ zc) ω Z Z_z Z_zz) :
    (∀ τ : ℝ, 0 < scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
        (HyperboloidalMode.evolve ω τ ⟨Z, Z_z, fun z ↦ -Complex.I * ω * Z z⟩)) ↔
      ω ∈ qnmPositiveEnergyRegion μ q := by
  have heq : ∀ τ : ℝ,
      scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
          (HyperboloidalMode.evolve ω τ ⟨Z, Z_z, fun z ↦ -Complex.I * ω * Z z⟩) =
        canonicalScalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
          (HyperboloidalMode.evolve ω τ ⟨Z, Z_z, fun z ↦ -Complex.I * ω * Z z⟩) :=
    fun τ ↦ (canonicalScalarEnergy_eq_scalarEnergy_of_mul_eq_zero hμq _ _).symm
  simp_rw [heq]; exact qnm_canonicalScalarEnergy_pos_iff hμ12 hroot him hZ hZ_z hZ1 hmode

/-- Neutral-scalar ($q = 0$) specialization of Theorem 1 on subextremal charged
$\mathrm{RN\text{-}AdS}_4$ ($0 < \mu^2 < 12$) using the explicit Cardano Cauchy horizon root
`cauchyHorizonZ μ`. -/
theorem qnm_scalarEnergy_pos_iff_of_q_eq_zero
    {μ kSq : ℝ} (hμ0 : μ ≠ 0) (hμ12 : μ ^ 2 < 12)
    {ω : ℂ} (him : ω.im ≠ 0) {Z Z_z Z_zz : ℝ → ℂ}
    (hZ : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z (Z_z z) z)
    (hZ_z : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z_z (Z_zz z) z) (hZ1 : Z 1 ≠ 0)
    (hmode : IsQNMEigenmode μ 0 kSq (hyperboloidalBlackening μ)
      (hyperboloidalBlackeningDeriv μ) (hyperboloidalHeightDeriv μ (cauchyHorizonZ μ))
      (hyperboloidalHeightSecondDeriv μ (cauchyHorizonZ μ)) ω Z Z_z Z_zz) :
    (∀ τ : ℝ, 0 < scalarEnergy μ 0 kSq (hyperboloidalHeightDeriv μ (cauchyHorizonZ μ))
        (HyperboloidalMode.evolve ω τ ⟨Z, Z_z, fun z ↦ -Complex.I * ω * Z z⟩)) ↔
      ω ∈ qnmPositiveEnergyRegion μ 0 :=
  qnm_scalarEnergy_pos_iff_of_mul_eq_zero (mul_zero μ) hμ12
    (isCauchyHorizonRoot_cauchyHorizonZ hμ0) him hZ hZ_z hZ1 hmode

/-! ### Schwarzschild-$\mathrm{AdS}_4$ ($\mu = 0$) Limit Without Cauchy Horizon -/

/-- Schwarzschild-$\mathrm{AdS}_4$ ($\mu = 0$) hyperboloidal height derivative
$h_0'(z) = -\frac{1}{3(1 - z)}$ (`paper.tex:227`, `BulkSpacetime.lean`). -/
def schwarzschildHeightDeriv (z : ℝ) : ℝ :=
  -1 / (3 * (1 - z))

theorem schwarzschildHeightDeriv_def (z : ℝ) :
    schwarzschildHeightDeriv z = -1 / (3 * (1 - z)) := by
  unfold schwarzschildHeightDeriv; rfl

/-- Schwarzschild-$\mathrm{AdS}_4$ ($\mu = 0$) hyperboloidal height second derivative
$h_0''(z) = -\frac{1}{3(1 - z)^2}$. -/
def schwarzschildHeightSecondDeriv (z : ℝ) : ℝ :=
  -1 / (3 * (1 - z) ^ 2)

theorem schwarzschildHeightSecondDeriv_def (z : ℝ) :
    schwarzschildHeightSecondDeriv z = -1 / (3 * (1 - z) ^ 2) := by
  unfold schwarzschildHeightSecondDeriv; rfl

private def wESchwarzschild (z : ℝ) : ℝ :=
  z ^ 2 * (2 + z) * (4 + z + z ^ 2) / (9 * (1 + z + z ^ 2))

private lemma one_add_z_add_z_sq_pos (z : ℝ) : 0 < 1 + z + z ^ 2 := by
  nlinarith [sq_nonneg (z + 1 / 2)]

private lemma wE_schwarzschild_eq {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    wE 0 (schwarzschildHeightDeriv z) z = wESchwarzschild z := by
  rw [wE_def, wETilde_def, schwarzschildHeightDeriv_def, wESchwarzschild]
  have h1mz : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.ne'
  have hq : 1 + z + z ^ 2 ≠ 0 := (one_add_z_add_z_sq_pos z).ne'
  have hden : 4 * z ^ 2 * ((0 : ℝ) ^ 2 * z ^ 4 - (0 ^ 2 + 4) * z ^ 3 + 4) =
      16 * z ^ 2 * (1 - z) * (1 + z + z ^ 2) := by ring
  rw [hden]
  field_simp [hz0.ne', h1mz, hq]
  ring

private def energyInnerRegularIntegrandSchwarzschild (kSq : ℝ) (ξ₁ ξ₂ : HyperboloidalMode)
    (z : ℝ) : ℂ :=
  (wESchwarzschild z : ℂ) * starRingEnd ℂ (ξ₁.χ_t z) * ξ₂.χ_t z +
    (pERegular 0 z : ℂ) * starRingEnd ℂ (ξ₁.χ_z z) * ξ₂.χ_z z +
    ((4 * z ^ 3 + z ^ 2 * kSq : ℝ) : ℂ) * starRingEnd ℂ (ξ₁.χ z) * ξ₂.χ z

private lemma energyInnerIntegrand_schwarzschild_eq (q kSq : ℝ) {z : ℝ} (hz0 : 0 < z)
    (hz1 : z < 1) (ξ₁ ξ₂ : HyperboloidalMode) :
    energyInnerIntegrand 0 q kSq schwarzschildHeightDeriv ξ₁ ξ₂ z =
      energyInnerRegularIntegrandSchwarzschild kSq ξ₁ ξ₂ z := by
  have hQ : blackeningCubicFactor 0 z ≠ 0 := by
    rw [blackeningCubicFactor_def]
    linarith [one_add_z_add_z_sq_pos z]
  have hqE : qE 0 q kSq z = 4 * z ^ 3 + z ^ 2 * kSq := by
    rw [qE_eq_qERegular hz0.ne' hQ, qERegular_def]; ring
  have ha1 : alpha1 0 q (schwarzschildHeightDeriv z) z = 0 := by
    rw [alpha1_eq_mul_wE]; simp
  have ha2 : alpha2 0 q (schwarzschildHeightDeriv z) z = 0 := by
    rw [alpha2_eq_mul_hyperboloidalBlackening hz0.ne']; simp
  rw [energyInnerIntegrand_def, wE_schwarzschild_eq hz0 hz1, pE_eq_pERegular, hqE, ha1, ha2,
    energyInnerRegularIntegrandSchwarzschild]
  simp

private def energyPoyntingFluxSchwarzschild (χ_z π : ℂ) (z : ℝ) : ℝ :=
  -2 / 3 * z ^ 2 * (1 + z + z ^ 2) * Complex.normSq π +
    pERegular 0 z * (π * starRingEnd ℂ χ_z + starRingEnd ℂ π * χ_z).re

private def dtEnergySchwarzschild (kSq : ℝ) (χ χ_z π π_z π_t : ℂ) (z : ℝ) : ℝ :=
  2 * wESchwarzschild z * (starRingEnd ℂ π * π_t).re +
    2 * pERegular 0 z * (starRingEnd ℂ χ_z * π_z).re +
    2 * (4 * z ^ 3 + z ^ 2 * kSq) * (starRingEnd ℂ χ * π).re

private lemma pERegular_zero_eq (z : ℝ) : pERegular 0 z = z ^ 2 - z ^ 5 := by
  rw [pERegular_def, blackeningCubicFactor_def]; ring

private lemma wESchwarzschild_mul_pi_t_eq {q kSq z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    {χ χ_z χ_zz π π_z π_t : ℂ}
    (hpde : hamiltonianAction 0 q kSq z (hyperboloidalBlackening 0 z)
        (hyperboloidalBlackeningDeriv 0 z) (schwarzschildHeightDeriv z)
        (schwarzschildHeightSecondDeriv z) χ χ_z χ_zz π π_z =
      (Complex.I * π, Complex.I * π_t)) :
    (wESchwarzschild z : ℂ) * π_t =
      ((-((4 * z ^ 3 + z ^ 2 * kSq : ℝ) : ℂ)) * χ + ((2 * z - 5 * z ^ 4 : ℝ) : ℂ) * χ_z +
        (pERegular 0 z : ℂ) * χ_zz +
        ((-1 / 3 * (2 * z + 3 * z ^ 2 + 4 * z ^ 3) : ℝ) : ℂ) * π +
        ((-2 / 3 * z ^ 2 * (1 + z + z ^ 2) : ℝ) : ℂ) * π_z) := by
  set ft := hyperboloidalBlackening 0 z
  set dft := hyperboloidalBlackeningDeriv 0 z
  set hp := schwarzschildHeightDeriv z
  set hpp := schwarzschildHeightSecondDeriv z
  have hft : ft = (1 - z) * (1 + z + z ^ 2) / z ^ 2 := by
    dsimp only [ft]; rw [hyperboloidalBlackening_eq_factor 0 hz0.ne', blackeningCubicFactor_def]
    ring
  have hdft : dft = -2 / z ^ 3 - 1 := by
    dsimp only [dft]; rw [hyperboloidalBlackeningDeriv_def]; ring
  have h1mz : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.ne'
  have hq : 1 + z + z ^ 2 ≠ 0 := (one_add_z_add_z_sq_pos z).ne'
  have hf_pos : 0 < ft := by
    rw [hft]
    have h1 : 0 < 1 - z := sub_pos.mpr hz1
    have h2 : 0 < 1 + z + z ^ 2 := one_add_z_add_z_sq_pos z
    positivity
  have hf_neC : (ft : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf_pos.ne'
  have hsl : -1 + z ^ 4 * ft ^ 2 * hp ^ 2 ≠ 0 := by
    rw [hft]; dsimp only [hp]; rw [schwarzschildHeightDeriv_def]
    have hfac : -1 + z ^ 4 * ((1 - z) * (1 + z + z ^ 2) / z ^ 2) ^ 2 *
        (-1 / (3 * (1 - z))) ^ 2 = -((1 - z) * (2 + z) * (4 + z + z ^ 2)) / 9 := by
      field_simp [hz0.ne', h1mz]; ring
    rw [hfac]
    have h1 : 0 < 1 - z := sub_pos.mpr hz1
    have h2 : 0 < 2 + z := by linarith
    have h3 : 0 < 4 + z + z ^ 2 := by nlinarith
    have hpos : 0 < (1 - z) * (2 + z) * (4 + z + z ^ 2) := by positivity
    linarith
  have hdenom_c : ((-1 + z ^ 4 * ft ^ 2 * hp ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsl
  have hw_mul : wESchwarzschild z * ft = 1 - z ^ 4 * ft ^ 2 * hp ^ 2 := by
    rw [wESchwarzschild, hft]; dsimp only [hp]; rw [schwarzschildHeightDeriv_def]
    field_simp [hz0.ne', h1mz, hq]; ring
  have hw_c : (wESchwarzschild z : ℂ) = ((1 - z ^ 4 * ft ^ 2 * hp ^ 2 : ℝ) : ℂ) / (ft : ℂ) :=
    eq_div_of_mul_eq hf_neC (by exact_mod_cast hw_mul)
  have hpde2 := congrArg Prod.snd hpde
  rw [hamiltonianAction_def, hamiltonianL1Action_def, hamiltonianL2Action_def] at hpde2
  dsimp only at hpde2
  have hI_pi : ((1 - z ^ 4 * ft ^ 2 * hp ^ 2 : ℝ) : ℂ) * π_t =
      Complex.I * ((-1 + z ^ 4 * ft ^ 2 * hp ^ 2 : ℝ) : ℂ) * (Complex.I * π_t) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hw_c, div_mul_eq_mul_div, hI_pi, ← hpde2]
  field_simp [hdenom_c, hf_neC]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  rw [hft, hdft]
  dsimp only [hp, hpp]
  rw [schwarzschildHeightDeriv_def, schwarzschildHeightSecondDeriv_def, pERegular_zero_eq]
  have hz_c : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0.ne'
  have h1mz_c' : (1 - (z : ℂ)) ≠ 0 := by exact_mod_cast h1mz
  have hq_c' : (1 + (z : ℂ) + (z : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hq
  push_cast
  field_simp [hz_c, h1mz_c', hq_c']
  ring

private lemma hasDerivAt_energyPoyntingFluxSchwarzschild {q kSq z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) {χ χ_z π : ℝ → ℂ} {χ_zz π_z π_t : ℂ}
    (_hχ : HasDerivAt χ (χ_z z) z) (hχz : HasDerivAt χ_z χ_zz z) (hπ : HasDerivAt π π_z z)
    (hpde : hamiltonianAction 0 q kSq z (hyperboloidalBlackening 0 z)
        (hyperboloidalBlackeningDeriv 0 z) (schwarzschildHeightDeriv z)
        (schwarzschildHeightSecondDeriv z) (χ z) (χ_z z) χ_zz (π z) π_z =
      (Complex.I * π z, Complex.I * π_t)) :
    HasDerivAt (fun x ↦ energyPoyntingFluxSchwarzschild (χ_z x) (π x) x)
      (dtEnergySchwarzschild kSq (χ z) (χ_z z) (π z) π_z π_t z) z := by
  have hnorm_d : HasDerivAt (fun x ↦ Complex.normSq (π x))
      (2 * (starRingEnd ℂ (π z) * π_z).re) z := by
    have hmul : HasDerivAt (fun x ↦ starRingEnd ℂ (π x) * π x)
        (starRingEnd ℂ π_z * π z + starRingEnd ℂ (π z) * π_z) z :=
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt z hπ).mul hπ
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hmul
    refine (hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
        change Complex.normSq (π x) = (starRingEnd ℂ (π x) * π x).re
        rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re])).congr_deriv ?_
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]; ring
  have hcross_eq : (fun x ↦ (π x * starRingEnd ℂ (χ_z x) +
      starRingEnd ℂ (π x) * χ_z x).re) =
      fun x ↦ 2 * (starRingEnd ℂ (π x) * χ_z x).re := by
    ext x
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hcross_d : HasDerivAt (fun x ↦ (π x * starRingEnd ℂ (χ_z x) +
      starRingEnd ℂ (π x) * χ_z x).re)
      (2 * (starRingEnd ℂ π_z * χ_z z + starRingEnd ℂ (π z) * χ_zz).re) z := by
    rw [hcross_eq]
    have hre : HasDerivAt (fun x ↦ (starRingEnd ℂ (π x) * χ_z x).re)
        (starRingEnd ℂ π_z * χ_z z + starRingEnd ℂ (π z) * χ_zz).re z :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt z
        ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt z hπ).fun_mul hχz)
    exact hre.const_mul 2
  have hp1_d : HasDerivAt (fun x : ℝ ↦ -2 / 3 * x ^ 2 * (1 + x + x ^ 2))
      (-2 / 3 * (2 * z + 3 * z ^ 2 + 4 * z ^ 3)) z := by
    have hpoly : (fun x : ℝ ↦ -2 / 3 * x ^ 2 * (1 + x + x ^ 2)) =
        fun x : ℝ ↦ -2 / 3 * x ^ 2 - 2 / 3 * x ^ 3 - 2 / 3 * x ^ 4 := by ext x; ring
    rw [hpoly]
    exact (((((hasDerivAt_pow 2 z).const_mul (-2 / 3 : ℝ)).sub
      ((hasDerivAt_pow 3 z).const_mul (2 / 3 : ℝ))).sub
      ((hasDerivAt_pow 4 z).const_mul (2 / 3 : ℝ))).congr_deriv (by ring))
  have hp2_d : HasDerivAt (pERegular 0) (2 * z - 5 * z ^ 4) z := by
    rw [funext pERegular_zero_eq]
    exact ((hasDerivAt_pow 2 z).sub (hasDerivAt_pow 5 z)).congr_deriv (by ring)
  have hw := congrArg Complex.re (congrArg (fun w : ℂ ↦ starRingEnd ℂ (π z) * w)
    (wESchwarzschild_mul_pi_t_eq hz0 hz1 hpde))
  have hw_lhs : (starRingEnd ℂ (π z) * ((wESchwarzschild z : ℂ) * π_t)).re =
      wESchwarzschild z * (starRingEnd ℂ (π z) * π_t).re := by
    rw [← mul_assoc, mul_comm (starRingEnd ℂ (π z)), mul_assoc, Complex.re_ofReal_mul]
  rw [hw_lhs] at hw
  refine ((hp1_d.mul hnorm_d).add (hp2_d.mul hcross_d)).congr_deriv ?_
  rw [dtEnergySchwarzschild, mul_assoc 2 (wESchwarzschild z), hw]
  simp only [mul_add, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_apply]
  ring

private lemma hasDerivAt_intervalIntegral_schwarzschild
    {f f' : ℝ → ℝ → ℝ} {τ₀ : ℝ} {u : Set ℝ} (hu : u ∈ nhds τ₀)
    (hf_cont : ContinuousOn f.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hf'_cont : ContinuousOn f'.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ f t z) (f' τ z) τ) :
    HasDerivAt (fun τ ↦ ∫ z in (0 : ℝ)..1, f τ z) (∫ z in (0 : ℝ)..1, f' τ₀ z) τ₀ := by
  set v : Set ℝ := interior u
  have hv_nhds : v ∈ nhds τ₀ := interior_mem_nhds.mpr hu
  have hv_sub : v ⊆ u := interior_subset
  have hIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
  have hv_prod : v ×ˢ Set.uIcc (0 : ℝ) 1 ⊆ u ×ˢ Set.Icc (0 : ℝ) 1 := by
    rw [hIcc]; exact Set.prod_mono_left hv_sub
  have hF₂ : ∀ z ∈ Set.uIcc (0 : ℝ) 1, DifferentiableOn ℝ (fun τ ↦ f τ z) v := by
    intro z hz; rw [hIcc] at hz
    exact fun τ hτ ↦ (hderiv τ (hv_sub hτ) z hz).differentiableAt.differentiableWithinAt
  have hfderiv_eq : ∀ τ ∈ v, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      fderiv ℝ (fun y ↦ f y z) τ = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' τ z) :=
    fun τ hτ z hz ↦ (hderiv τ (hv_sub hτ) z hz).hasFDerivAt.fderiv
  have hF₃ : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ f y p.2) p.1)
      (v ×ˢ Set.uIcc (0 : ℝ) 1) := by
    refine ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn
      (hf'_cont.mono hv_prod)).congr fun p hp ↦ ?_
    rw [hIcc] at hp; exact hfderiv_eq p.1 hp.1 p.2 hp.2
  have hderiv_raw := (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := MeasureTheory.volume) hv_nhds (hf_cont.mono hv_prod) hF₂ hF₃).hasDerivAt
  have hint_clm : IntervalIntegrable (fun z ↦ fderiv ℝ (fun x ↦ f x z) τ₀)
      MeasureTheory.volume 0 1 :=
    (hF₃.comp (continuous_const.prodMk continuous_id).continuousOn
      fun z hz ↦ ⟨mem_of_mem_nhds hv_nhds, hz⟩).intervalIntegrable
  have happly : (∫ z in (0 : ℝ)..1, fderiv ℝ (fun x ↦ f x z) τ₀) (1 : ℝ) =
      ∫ z in (0 : ℝ)..1, f' τ₀ z := by
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (∫ z in (0 : ℝ)..1, fderiv ℝ (fun x ↦ f x z) τ₀) = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint_clm]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [hIcc] at hz
    simp [hfderiv_eq τ₀ (mem_of_mem_nhds hv_nhds) z hz]
  rwa [happly] at hderiv_raw

private lemma continuousOn_wESchwarzschild : ContinuousOn wESchwarzschild (Set.Icc 0 1) := by
  have hq_ne : ∀ z ∈ Set.Icc (0 : ℝ) 1, 9 * (1 + z + z ^ 2) ≠ 0 := fun z _ ↦ by
    linarith [one_add_z_add_z_sq_pos z]
  have hc : ContinuousOn (fun z : ℝ ↦
      z ^ 2 * (2 + z) * (4 + z + z ^ 2) / (9 * (1 + z + z ^ 2))) (Set.Icc 0 1) :=
    ((((continuous_pow 2).mul (continuous_const.add continuous_id)).mul
      ((continuous_const.add continuous_id).add (continuous_pow 2))).continuousOn).div
      ((continuous_const.mul ((continuous_const.add continuous_id).add
        (continuous_pow 2))).continuousOn) hq_ne
  exact hc

private lemma continuousOn_pERegular_zero : ContinuousOn (pERegular 0) (Set.Icc 0 1) := by
  rw [funext pERegular_zero_eq]
  exact ((continuous_pow 2).sub (continuous_pow 5)).continuousOn

private lemma continuousOn_dtEnergySchwarzschild {kSq : ℝ} {u : Set ℝ}
    {χ χ_z χ_t χ_tz χ_tt : ℝ → ℝ → ℂ}
    (hχ_cont : ContinuousOn χ.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχz_cont : ContinuousOn χ_z.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχt_cont : ContinuousOn χ_t.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtz_cont : ContinuousOn χ_tz.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtt_cont : ContinuousOn χ_tt.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (Function.uncurry fun τ z ↦
        dtEnergySchwarzschild kSq (χ τ z) (χ_z τ z) (χ_t τ z) (χ_tz τ z) (χ_tt τ z) z)
      (u ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hsnd : ∀ p ∈ u ×ˢ Set.Icc (0 : ℝ) 1, p.2 ∈ Set.Icc (0 : ℝ) 1 := fun _ hp ↦ hp.2
  have hw_u : ContinuousOn (fun p : ℝ × ℝ ↦ wESchwarzschild p.2) (u ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuousOn_wESchwarzschild.comp continuous_snd.continuousOn hsnd
  have hp_u : ContinuousOn (fun p : ℝ × ℝ ↦ pERegular 0 p.2) (u ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuousOn_pERegular_zero.comp continuous_snd.continuousOn hsnd
  have hpoly_u : ContinuousOn (fun p : ℝ × ℝ ↦ 4 * p.2 ^ 3 + p.2 ^ 2 * kSq)
      (u ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((continuous_const.mul (continuous_snd.pow 3)).add
      ((continuous_snd.pow 2).mul continuous_const)).continuousOn
  have hre_u : ∀ g h : ℝ → ℝ → ℂ, ContinuousOn g.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1) →
      ContinuousOn h.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1) →
      ContinuousOn (fun p : ℝ × ℝ ↦ (starRingEnd ℂ (g p.1 p.2) * h p.1 p.2).re)
        (u ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun _ _ hg hh ↦ Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn hg).mul hh)
  have hres : ContinuousOn (fun p : ℝ × ℝ ↦
      2 * wESchwarzschild p.2 * (starRingEnd ℂ (χ_t p.1 p.2) * χ_tt p.1 p.2).re +
        2 * pERegular 0 p.2 * (starRingEnd ℂ (χ_z p.1 p.2) * χ_tz p.1 p.2).re +
        2 * (4 * p.2 ^ 3 + p.2 ^ 2 * kSq) * (starRingEnd ℂ (χ p.1 p.2) * χ_t p.1 p.2).re)
      (u ×ˢ Set.Icc (0 : ℝ) 1) :=
    (((continuousOn_const.mul hw_u).mul (hre_u χ_t χ_tt hχt_cont hχtt_cont)).add
      ((continuousOn_const.mul hp_u).mul (hre_u χ_z χ_tz hχz_cont hχtz_cont))).add
      ((continuousOn_const.mul hpoly_u).mul (hre_u χ χ_t hχ_cont hχt_cont))
  refine hres.congr fun p _ ↦ ?_
  dsimp only [Function.uncurry, dtEnergySchwarzschild]

private lemma hasDerivAt_scalarEnergy_schwarzschild_timeDeriv {q kSq τ₀ : ℝ} {u : Set ℝ}
    (hu : u ∈ nhds τ₀) {χ χ_z χ_t χ_tz χ_tt : ℝ → ℝ → ℂ}
    (hχ_cont : ContinuousOn χ.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχz_cont : ContinuousOn χ_z.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχt_cont : ContinuousOn χ_t.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtz_cont : ContinuousOn χ_tz.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtt_cont : ContinuousOn χ_tt.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχ_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ t z) (χ_t τ z) τ)
    (hχz_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ_z t z) (χ_tz τ z) τ)
    (hχt_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ_t t z) (χ_tt τ z) τ) :
    HasDerivAt
      (fun τ ↦ scalarEnergy 0 q kSq schwarzschildHeightDeriv ⟨χ τ, χ_z τ, χ_t τ⟩)
      (∫ z in (0 : ℝ)..1, dtEnergySchwarzschild kSq
        (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) (χ_tz τ₀ z) (χ_tt τ₀ z) z) τ₀ := by
  have hsnd : ∀ p ∈ u ×ˢ Set.Icc (0 : ℝ) 1, p.2 ∈ Set.Icc (0 : ℝ) 1 := fun _ hp ↦ hp.2
  have hw_u : ContinuousOn (fun p : ℝ × ℝ ↦ wESchwarzschild p.2) (u ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuousOn_wESchwarzschild.comp continuous_snd.continuousOn hsnd
  have hp_u : ContinuousOn (fun p : ℝ × ℝ ↦ pERegular 0 p.2) (u ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuousOn_pERegular_zero.comp continuous_snd.continuousOn hsnd
  have hpoly_u : ContinuousOn (fun p : ℝ × ℝ ↦ 4 * p.2 ^ 3 + p.2 ^ 2 * kSq)
      (u ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((continuous_const.mul (continuous_snd.pow 3)).add
      ((continuous_snd.pow 2).mul continuous_const)).continuousOn
  have hnorm_u : ∀ g : ℝ → ℝ → ℂ, ContinuousOn g.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1) →
      ContinuousOn (fun p : ℝ × ℝ ↦ Complex.normSq (g p.1 p.2))
        (u ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun _ hg ↦ Complex.continuous_normSq.comp_continuousOn hg
  let f : ℝ → ℝ → ℝ := fun τ z ↦
    wESchwarzschild z * Complex.normSq (χ_t τ z) +
      pERegular 0 z * Complex.normSq (χ_z τ z) +
      (4 * z ^ 3 + z ^ 2 * kSq) * Complex.normSq (χ τ z)
  have hf_cont : ContinuousOn f.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((hw_u.mul (hnorm_u χ_t hχt_cont)).add (hp_u.mul (hnorm_u χ_z hχz_cont))).add
      (hpoly_u.mul (hnorm_u χ hχ_cont))
  have hf'_cont := continuousOn_dtEnergySchwarzschild (kSq := kSq)
    hχ_cont hχz_cont hχt_cont hχtz_cont hχtt_cont
  have hnorm_deriv : ∀ {g g' : ℝ → ℝ → ℂ} {τ : ℝ} {z : ℝ},
      HasDerivAt (fun t ↦ g t z) (g' τ z) τ →
      HasDerivAt (fun t ↦ Complex.normSq (g t z))
        (2 * (starRingEnd ℂ (g τ z) * g' τ z).re) τ := fun {g g' τ z} hg ↦ by
    have hmul : HasDerivAt (fun t ↦ starRingEnd ℂ (g t z) * g t z)
        (starRingEnd ℂ (g' τ z) * g τ z + starRingEnd ℂ (g τ z) * g' τ z) τ :=
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt τ hg).mul hg
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hmul
    refine (hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        change Complex.normSq (g t z) = (starRingEnd ℂ (g t z) * g t z).re
        rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re])).congr_deriv ?_
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]; ring
  have hderiv : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ f t z)
      (dtEnergySchwarzschild kSq (χ τ z) (χ_z τ z) (χ_t τ z) (χ_tz τ z) (χ_tt τ z) z) τ := by
    intro τ hτ z hz
    have d1 := (hnorm_deriv (hχt_dt τ hτ z hz)).const_mul (wESchwarzschild z)
    have d2 := (hnorm_deriv (hχz_dt τ hτ z hz)).const_mul (pERegular 0 z)
    have d3 := (hnorm_deriv (hχ_dt τ hτ z hz)).const_mul (4 * z ^ 3 + z ^ 2 * kSq)
    exact ((d1.add d2).add d3).congr_deriv (by rw [dtEnergySchwarzschild]; ring)
  refine (hasDerivAt_intervalIntegral_schwarzschild hu hf_cont hf'_cont hderiv)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hu] with τ hτ
  rw [scalarEnergy_def, energyInner_def]
  have hsl : ∀ g : ℝ → ℝ → ℂ, ContinuousOn g.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1) →
      ContinuousOn (g τ) (Set.Icc (0 : ℝ) 1) :=
    fun g hg ↦ hg.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨hτ, hz⟩
  have c1 := hsl χ hχ_cont; have c2 := hsl χ_z hχz_cont; have c3 := hsl χ_t hχt_cont
  have hreg_cont : ContinuousOn (fun z ↦ energyInnerRegularIntegrandSchwarzschild kSq
      ⟨χ τ, χ_z τ, χ_t τ⟩ ⟨χ τ, χ_z τ, χ_t τ⟩ z) (Set.Icc 0 1) := by
    have hw_c := Complex.continuous_ofReal.comp_continuousOn continuousOn_wESchwarzschild
    have hp_c := Complex.continuous_ofReal.comp_continuousOn continuousOn_pERegular_zero
    have hq_c : ContinuousOn (fun z : ℝ ↦ ((4 * z ^ 3 + z ^ 2 * kSq : ℝ) : ℂ)) (Set.Icc 0 1) :=
      Complex.continuous_ofReal.comp_continuousOn
        (((continuous_const.mul (continuous_pow 3)).add
          ((continuous_pow 2).mul continuous_const)).continuousOn)
    exact (((hw_c.mul (Complex.continuous_conj.comp_continuousOn c3)).mul c3).add
      ((hp_c.mul (Complex.continuous_conj.comp_continuousOn c2)).mul c2)).add
      ((hq_c.mul (Complex.continuous_conj.comp_continuousOn c1)).mul c1)
  have hreg_int : IntervalIntegrable (fun z ↦ energyInnerRegularIntegrandSchwarzschild kSq
      ⟨χ τ, χ_z τ, χ_t τ⟩ ⟨χ τ, χ_z τ, χ_t τ⟩ z) MeasureTheory.volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hreg_cont).intervalIntegrable
  have hcongr_c : ∫ z in (0 : ℝ)..1, energyInnerIntegrand 0 q kSq schwarzschildHeightDeriv
        ⟨χ τ, χ_z τ, χ_t τ⟩ ⟨χ τ, χ_z τ, χ_t τ⟩ z =
      ∫ z in (0 : ℝ)..1, energyInnerRegularIntegrandSchwarzschild kSq
        ⟨χ τ, χ_z τ, χ_t τ⟩ ⟨χ τ, χ_z τ, χ_t τ⟩ z := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr
        ((Set.toFinite ({0, 1} : Set ℝ)).measure_zero MeasureTheory.volume)] with z hz hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    exact energyInnerIntegrand_schwarzschild_eq q kSq hmem.1
      (lt_of_le_of_ne hmem.2 fun h1 ↦ hz (by simp [h1])) _ _
  have hre_comm : (∫ z in (0 : ℝ)..1, energyInnerRegularIntegrandSchwarzschild kSq
        ⟨χ τ, χ_z τ, χ_t τ⟩ ⟨χ τ, χ_z τ, χ_t τ⟩ z).re =
      ∫ z in (0 : ℝ)..1, (energyInnerRegularIntegrandSchwarzschild kSq
        ⟨χ τ, χ_z τ, χ_t τ⟩ ⟨χ τ, χ_z τ, χ_t τ⟩ z).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hreg_int).symm
  rw [hcongr_c, hre_comm]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  rw [energyInnerRegularIntegrandSchwarzschild]
  dsimp only [f]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
  ring

private lemma continuousOn_energyPoyntingFluxSchwarzschild {χ_z χ_t : ℝ → ℂ}
    (hc2 : ContinuousOn χ_z (Set.Icc 0 1)) (hc3 : ContinuousOn χ_t (Set.Icc 0 1)) :
    ContinuousOn (fun z ↦ energyPoyntingFluxSchwarzschild (χ_z z) (χ_t z) z) (Set.Icc 0 1) := by
  have hpoly : ContinuousOn (fun x : ℝ ↦ -2 / 3 * x ^ 2 * (1 + x + x ^ 2)) (Set.Icc 0 1) :=
    (((continuous_const.mul (continuous_pow 2)).mul
      ((continuous_const.add continuous_id).add (continuous_pow 2)))).continuousOn
  have hres : ContinuousOn (fun z : ℝ ↦
      -2 / 3 * z ^ 2 * (1 + z + z ^ 2) * Complex.normSq (χ_t z) +
        pERegular 0 z * (χ_t z * starRingEnd ℂ (χ_z z) +
          starRingEnd ℂ (χ_t z) * χ_z z).re) (Set.Icc 0 1) :=
    (hpoly.mul (Complex.continuous_normSq.comp_continuousOn hc3)).add
      (continuousOn_pERegular_zero.mul (Complex.continuous_re.comp_continuousOn
        ((hc3.mul (Complex.continuous_conj.comp_continuousOn hc2)).add
          ((Complex.continuous_conj.comp_continuousOn hc3).mul hc2))))
  refine hres.congr fun z _ ↦ ?_
  dsimp only [energyPoyntingFluxSchwarzschild]

/-- **Integrated Scalar Energy Flux Theorem in Schwarzschild-$\mathrm{AdS}_4$ ($\mu = 0$)**:
for any smooth solution of `\label{eq:Hamiltonian}` at $\mu = 0$ with
$h_0'(z) = -\frac{1}{3(1 - z)}$, $\partial_\tau E_\psi = -2 |\partial_\tau \chi(1)|^2$
without requiring any Cauchy horizon root. -/
theorem hasDerivAt_scalarEnergy_schwarzschild {q kSq τ₀ : ℝ} {u : Set ℝ} (hu : u ∈ nhds τ₀)
    {χ χ_z χ_zz χ_t χ_tz χ_tt : ℝ → ℝ → ℂ}
    (hχ_cont : ContinuousOn χ.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχz_cont : ContinuousOn χ_z.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχt_cont : ContinuousOn χ_t.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtz_cont : ContinuousOn χ_tz.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtt_cont : ContinuousOn χ_tt.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχ_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ t z) (χ_t τ z) τ)
    (hχz_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ_z t z) (χ_tz τ z) τ)
    (hχt_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ_t t z) (χ_tt τ z) τ)
    (hχ_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ τ₀) (χ_z τ₀ z) z)
    (hχz_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_z τ₀) (χ_zz τ₀ z) z)
    (hχt_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_t τ₀) (χ_tz τ₀ z) z)
    (hpde : ∀ z ∈ Set.Ioo (0 : ℝ) 1, hamiltonianAction 0 q kSq z (hyperboloidalBlackening 0 z)
        (hyperboloidalBlackeningDeriv 0 z) (schwarzschildHeightDeriv z)
        (schwarzschildHeightSecondDeriv z) (χ τ₀ z) (χ_z τ₀ z) (χ_zz τ₀ z)
        (χ_t τ₀ z) (χ_tz τ₀ z) = (Complex.I * χ_t τ₀ z, Complex.I * χ_tt τ₀ z)) :
    HasDerivAt
      (fun τ ↦ scalarEnergy 0 q kSq schwarzschildHeightDeriv ⟨χ τ, χ_z τ, χ_t τ⟩)
      (-2 * Complex.normSq (χ_t τ₀ 1)) τ₀ := by
  have hτ₀ := mem_of_mem_nhds hu
  have hsl : ∀ g : ℝ → ℝ → ℂ, ContinuousOn g.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1) →
      ContinuousOn (g τ₀) (Set.Icc (0 : ℝ) 1) :=
    fun g hg ↦ hg.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨hτ₀, hz⟩
  have c2 := hsl χ_z hχz_cont; have c3 := hsl χ_t hχt_cont
  have ht_deriv := hasDerivAt_scalarEnergy_schwarzschild_timeDeriv (q := q) (kSq := kSq) hu
    hχ_cont hχz_cont hχt_cont hχtz_cont hχtt_cont hχ_dt hχz_dt hχt_dt
  have hS_cont := continuousOn_energyPoyntingFluxSchwarzschild c2 c3
  have hdtE_cont : ContinuousOn (fun z ↦ dtEnergySchwarzschild kSq
      (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) (χ_tz τ₀ z) (χ_tt τ₀ z) z) (Set.Icc 0 1) :=
    ((continuousOn_dtEnergySchwarzschild hχ_cont hχz_cont hχt_cont hχtz_cont hχtt_cont).comp
      (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨hτ₀, hz⟩).congr
      fun _ _ ↦ rfl
  have hftc : (∫ z in (0 : ℝ)..1, dtEnergySchwarzschild kSq
        (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) (χ_tz τ₀ z) (χ_tt τ₀ z) z) =
      energyPoyntingFluxSchwarzschild (χ_z τ₀ 1) (χ_t τ₀ 1) 1 -
        energyPoyntingFluxSchwarzschild (χ_z τ₀ 0) (χ_t τ₀ 0) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hS_cont
      (fun z hz ↦ hasDerivAt_energyPoyntingFluxSchwarzschild hz.1 hz.2
        (hχ_dz z hz) (hχz_dz z hz) (hχt_dz z hz) (hpde z hz))
      (hdtE_cont.intervalIntegrable_of_Icc zero_le_one)
  have hS0 : energyPoyntingFluxSchwarzschild (χ_z τ₀ 0) (χ_t τ₀ 0) 0 = 0 := by
    rw [energyPoyntingFluxSchwarzschild, pERegular_zero_eq]; ring
  have hS1 : energyPoyntingFluxSchwarzschild (χ_z τ₀ 1) (χ_t τ₀ 1) 1 =
      -2 * Complex.normSq (χ_t τ₀ 1) := by
    rw [energyPoyntingFluxSchwarzschild, pERegular_zero_eq]; ring
  rw [hS0, hS1, sub_zero] at hftc
  exact ht_deriv.congr_deriv hftc

/-- Single-QNM energy flux in Schwarzschild-$\mathrm{AdS}_4$ ($\mu = 0$):
$\partial_\tau E_\psi[e^{-i\omega\tau}\xi_0] =
-2 e^{2 (\mathrm{Im}\,\omega) \tau} |\omega|^2 |Z(1)|^2$. -/
theorem hasDerivAt_scalarEnergy_evolve_schwarzschild
    (q kSq : ℝ) {ω : ℂ} {Z Z_z Z_zz : ℝ → ℂ}
    (hZ : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z (Z_z z) z)
    (hZ_z : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z_z (Z_zz z) z)
    (hmode : IsQNMEigenmode 0 q kSq (hyperboloidalBlackening 0)
      (hyperboloidalBlackeningDeriv 0) schwarzschildHeightDeriv
      schwarzschildHeightSecondDeriv ω Z Z_z Z_zz) (τ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ scalarEnergy 0 q kSq schwarzschildHeightDeriv
        (HyperboloidalMode.evolve ω t ⟨Z, Z_z, fun z ↦ -Complex.I * ω * Z z⟩))
      (-2 * Real.exp (2 * ω.im * τ) * Complex.normSq ω * Complex.normSq (Z 1)) τ := by
  let a : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * ω * (t : ℂ))
  let χ : ℝ → ℝ → ℂ := fun t z ↦ a t * Z z
  let χ_z : ℝ → ℝ → ℂ := fun t z ↦ a t * Z_z z
  let χ_zz : ℝ → ℝ → ℂ := fun t z ↦ a t * Z_zz z
  let χ_t : ℝ → ℝ → ℂ := fun t z ↦ a t * (-Complex.I * ω * Z z)
  let χ_tz : ℝ → ℝ → ℂ := fun t z ↦ a t * (-Complex.I * ω * Z_z z)
  let χ_tt : ℝ → ℝ → ℂ := fun t z ↦ a t * (-Complex.I * ω * (-Complex.I * ω * Z z))
  have ha_c := continuous_coeff_exp 1 ω
  have ha_c' : Continuous a := by simpa [a] using ha_c
  have hZ_c : ContinuousOn Z (Set.Icc 0 1) :=
    fun z hz ↦ (hZ z hz).continuousAt.continuousWithinAt
  have hZz_c : ContinuousOn Z_z (Set.Icc 0 1) :=
    fun z hz ↦ (hZ_z z hz).continuousAt.continuousWithinAt
  have hstate : (fun t ↦ scalarEnergy 0 q kSq schwarzschildHeightDeriv ⟨χ t, χ_z t, χ_t t⟩) =
      fun t ↦ scalarEnergy 0 q kSq schwarzschildHeightDeriv
        (HyperboloidalMode.evolve ω t ⟨Z, Z_z, fun z ↦ -Complex.I * ω * Z z⟩) := by
    ext t; congr 1
  have hpde : ∀ z ∈ Set.Ioo (0 : ℝ) 1, hamiltonianAction 0 q kSq z (hyperboloidalBlackening 0 z)
        (hyperboloidalBlackeningDeriv 0 z) (schwarzschildHeightDeriv z)
        (schwarzschildHeightSecondDeriv z) (χ τ z) (χ_z τ z) (χ_zz τ z)
        (χ_t τ z) (χ_tz τ z) = (Complex.I * χ_t τ z, Complex.I * χ_tt τ z) := by
    intro z hz
    have hsm := hamiltonianAction_smul 0 q kSq z (hyperboloidalBlackening 0 z)
      (hyperboloidalBlackeningDeriv 0 z) (schwarzschildHeightDeriv z)
      (schwarzschildHeightSecondDeriv z) (a τ) (Z z) (Z_z z) (Z_zz z)
      (-Complex.I * ω * Z z) (-Complex.I * ω * Z_z z)
    rw [(isQNMEigenmode_iff _ _ _ _ _ _ _ _ _ _ _).mp hmode z hz] at hsm
    dsimp only [χ, χ_z, χ_zz, χ_t, χ_tz, χ_tt]
    rw [hsm]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · calc a τ * (ω * Z z) = -(Complex.I * Complex.I) * (a τ * (ω * Z z)) := by simp
        _ = Complex.I * (a τ * (-Complex.I * ω * Z z)) := by ring
    · calc a τ * (ω * (-Complex.I * ω * Z z)) =
            -(Complex.I * Complex.I) * (a τ * (ω * (-Complex.I * ω * Z z))) := by simp
        _ = Complex.I * (a τ * (-Complex.I * ω * (-Complex.I * ω * Z z))) := by ring
  have hflux := hasDerivAt_scalarEnergy_schwarzschild (q := q) (kSq := kSq)
    (χ := χ) (χ_z := χ_z) (χ_zz := χ_zz) (χ_t := χ_t) (χ_tz := χ_tz) (χ_tt := χ_tt)
    Filter.univ_mem (continuousOn_prod_mul ha_c' hZ_c) (continuousOn_prod_mul ha_c' hZz_c)
    (continuousOn_prod_mul ha_c' (continuousOn_const.mul hZ_c))
    (continuousOn_prod_mul ha_c' (continuousOn_const.mul hZz_c))
    (continuousOn_prod_mul ha_c' (continuousOn_const.mul (continuousOn_const.mul hZ_c)))
    (fun t _ z _ ↦ by simpa [χ, χ_t, a] using hasDerivAt_coeff_exp_mul 1 ω (Z z) t)
    (fun t _ z _ ↦ by simpa [χ_z, χ_tz, a] using hasDerivAt_coeff_exp_mul 1 ω (Z_z z) t)
    (fun t _ z _ ↦ by
      simpa [χ_t, χ_tt, a] using hasDerivAt_coeff_exp_mul 1 ω (-Complex.I * ω * Z z) t)
    (fun z hz ↦ (hZ z ⟨hz.1.le, hz.2.le⟩).const_mul (a τ))
    (fun z hz ↦ (hZ_z z ⟨hz.1.le, hz.2.le⟩).const_mul (a τ))
    (fun z hz ↦ by
      simpa [χ_t, χ_tz, mul_assoc] using (hZ z ⟨hz.1.le, hz.2.le⟩).const_mul
        (a τ * (-Complex.I * ω)))
    hpde
  rw [hstate] at hflux
  refine hflux.congr_deriv ?_
  have hχt1 : Complex.normSq (χ_t τ 1) =
      Real.exp (2 * ω.im * τ) * Complex.normSq ω * Complex.normSq (Z 1) := by
    dsimp only [χ_t, a]
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_neg,
      Complex.normSq_I, one_mul, normSq_exp_neg_I_mul]
    ring
  rw [hχt1]; ring

/-- Specialization of Theorem 1 to Schwarzschild-$\mathrm{AdS}_4$ ($\mu = 0$, $z_c \to \infty$,
arbitrary charge $q$), using the uncharged hyperboloidal height derivative
$h_0'(z) = -\frac{1}{3(1 - z)}$ with no `IsCauchyHorizonRoot` hypothesis. -/
theorem qnm_scalarEnergy_pos_iff_schwarzschild
    (q kSq : ℝ) {ω : ℂ} (him : ω.im ≠ 0) {Z Z_z Z_zz : ℝ → ℂ}
    (hZ : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z (Z_z z) z)
    (hZ_z : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z_z (Z_zz z) z) (hZ1 : Z 1 ≠ 0)
    (hmode : IsQNMEigenmode 0 q kSq (hyperboloidalBlackening 0)
      (hyperboloidalBlackeningDeriv 0) schwarzschildHeightDeriv
      schwarzschildHeightSecondDeriv ω Z Z_z Z_zz) :
    (∀ τ : ℝ, 0 < scalarEnergy 0 q kSq schwarzschildHeightDeriv
        (HyperboloidalMode.evolve ω τ ⟨Z, Z_z, fun z ↦ -Complex.I * ω * Z z⟩)) ↔
      ω ∈ qnmPositiveEnergyRegion 0 q := by
  let ξ₀ : HyperboloidalMode := ⟨Z, Z_z, fun z ↦ -Complex.I * ω * Z z⟩
  set C : ℝ := scalarEnergy 0 q kSq schwarzschildHeightDeriv ξ₀
  have hC_rel : 2 * ω.im * C = -2 * Complex.normSq ω * Complex.normSq (Z 1) := by
    have heq := (hasDerivAt_scalarEnergy_evolve 0 q kSq schwarzschildHeightDeriv ω ξ₀ 0).unique
      (hasDerivAt_scalarEnergy_evolve_schwarzschild q kSq hZ hZ_z hmode 0)
    simpa [mul_zero, Real.exp_zero, mul_one] using heq
  have hZ1_pos : 0 < Complex.normSq (Z 1) := Complex.normSq_pos.mpr hZ1
  have hω_pos : 0 < Complex.normSq ω :=
    Complex.normSq_pos.mpr (fun h0 ↦ him (by simp [h0]))
  have hE_pos_iff_C : (∀ τ : ℝ, 0 < scalarEnergy 0 q kSq schwarzschildHeightDeriv
        (ξ₀.evolve ω τ)) ↔ 0 < C := by
    refine ⟨fun h ↦ by simpa [scalarEnergy_evolve] using h 0, fun hC τ ↦ ?_⟩
    rw [scalarEnergy_evolve]; exact mul_pos (Real.exp_pos _) hC
  rw [hE_pos_iff_C, mem_qnmPositiveEnergyRegion_iff]
  rcases lt_trichotomy ω.im 0 with him_neg | him_zero | him_pos
  · constructor
    · intro hC; right; refine ⟨him_neg, ?_⟩; simpa using hω_pos
    · rintro (⟨him_pos, _⟩ | ⟨_, _⟩)
      · linarith
      · have hneg : 2 * ω.im * C < 0 := by nlinarith
        by_contra hCle; push Not at hCle
        have hge : 0 ≤ 2 * ω.im * C := mul_nonneg_of_nonpos_of_nonpos (by linarith) hCle; linarith
  · exact absurd him_zero him
  · constructor
    · intro hC; left; refine ⟨him_pos, ?_⟩
      have hpos : 0 < 2 * ω.im * C := mul_pos (by linarith) hC
      nlinarith
    · rintro (⟨_, hquad⟩ | ⟨him_neg, _⟩)
      · simp only [zero_mul, add_zero] at hquad; linarith
      · linarith

/-- Boundary-gauge contrast: for $\mu^2 < 8$ and $\vec{k}^2 \ge 0$, the unshifted scalar energy
$E_\psi[e^{-i\omega\tau}\xi_0]$ is strictly positive for all $\tau \in \mathbb{R}$ and all
$\omega \in \mathbb{C}$ for any nonzero continuous mode state $\xi_0$. -/
theorem qnm_unshifted_scalarEnergy_pos_of_lt_eight
    {μ q kSq zc : ℝ} (hμ8 : μ ^ 2 < 8) (hkSq : 0 ≤ kSq)
    (hroot : IsCauchyHorizonRoot μ zc) (ω : ℂ) {ξ₀ : HyperboloidalMode}
    (hχ : ContinuousOn ξ₀.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ₀.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ₀.χ_t (Set.Icc 0 1))
    {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Ioc (0 : ℝ) 1) (hne : ξ₀.χ z₀ ≠ 0 ∨ ξ₀.χ_t z₀ ≠ 0) :
    ∀ τ : ℝ, 0 < scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc) (ξ₀.evolve ω τ) := by
  intro τ; rw [scalarEnergy_evolve]
  exact mul_pos (Real.exp_pos _)
    (scalarEnergy_pos_of_ne_zero hμ8 hkSq hroot hχ hχz hχt hz₀ hne)

/-- $C^1([0, 1])$ boundary-gauge contrast up to $\mu^2 \le 11$ (covering $\mu = 2.9$ and
$\mu = 3.1$): for any nonzero $C^1([0, 1])$ mode state $\xi_0$ with $\partial_z \chi_0 =
\chi_{0,z}$ on $(0, 1)$, the unshifted scalar energy $E_\psi[e^{-i\omega\tau}\xi_0]$ is strictly
positive for all $\tau \in \mathbb{R}$ and all $\omega \in \mathbb{C}$. -/
theorem qnm_unshifted_scalarEnergy_pos_of_hasDerivAt
    {μ q kSq zc : ℝ} (hμ11 : μ ^ 2 ≤ 11) (hkSq : 0 ≤ kSq)
    (hroot : IsCauchyHorizonRoot μ zc) (ω : ℂ) {ξ₀ : HyperboloidalMode}
    (hχ : ContinuousOn ξ₀.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ₀.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ₀.χ_t (Set.Icc 0 1))
    (hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ξ₀.χ (ξ₀.χ_z z) z)
    {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Ioc (0 : ℝ) 1) (hne : ξ₀.χ z₀ ≠ 0 ∨ ξ₀.χ_t z₀ ≠ 0) :
    ∀ τ : ℝ, 0 < scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc) (ξ₀.evolve ω τ) := by
  intro τ; rw [scalarEnergy_evolve]
  exact mul_pos (Real.exp_pos _)
    (scalarEnergy_pos_of_hasDerivAt_ne_zero hμ11 hkSq hroot hχ hχz hχt hderiv hz₀ hne)

/-- Non-vacuity of $S_1(\mu, q)$ whenever $\mu q \ne 0$: $\omega = -\mu q/2 + i |\mu q|/4 \in
S_1(\mu, q)$. -/
theorem qnmPositiveEnergyUpper_nonempty {μ q : ℝ} (hμq : μ * q ≠ 0) :
    (qnmPositiveEnergyUpper μ q).Nonempty := by
  refine ⟨⟨-(μ * q / 2), |μ * q| / 4⟩, ?_⟩
  rw [qnmPositiveEnergyUpper_def, Set.mem_ofPred_eq]
  have habs : 0 < |μ * q| := abs_pos.mpr hμq
  have hsq : |μ * q| ^ 2 = (μ * q) ^ 2 := sq_abs (μ * q)
  refine ⟨by positivity, ?_⟩; nlinarith

/-- Non-vacuity of $S_2(\mu, q)$ for all $(\mu, q)$: $\omega = -i \in S_2(\mu, q)$. -/
theorem qnmPositiveEnergyLower_nonempty (μ q : ℝ) :
    (qnmPositiveEnergyLower μ q).Nonempty := by
  refine ⟨-Complex.I, ?_⟩
  rw [qnmPositiveEnergyLower_def, Set.mem_ofPred_eq]
  simp only [Complex.neg_re, Complex.I_re, neg_zero, zero_add, Complex.neg_im, Complex.I_im]
  refine ⟨by norm_num, ?_⟩; nlinarith

/-! ### Derived Two-QNM Interference Flux and Transient Superradiance -/

/-- Exact energy flux formula for a linear superposition of two QNMs
$\chi(\tau, z) = c_1 e^{-i \omega_1 \tau} Z_1(z) + c_2 e^{-i \omega_2 \tau} Z_2(z)$
(Section 4, two-QNM flux equation). -/
def twoQNMFlux (μ q : ℝ) (c₁ c₂ ω₁ ω₂ Z₁_1 Z₂_1 : ℂ) (τ : ℝ) : ℝ :=
  -(Complex.normSq c₁) * 2 * Real.exp (2 * ω₁.im * τ) *
      (Complex.normSq ω₁ + μ * q * ω₁.re) * Complex.normSq Z₁_1 -
    (Complex.normSq c₂) * 2 * Real.exp (2 * ω₂.im * τ) *
      (Complex.normSq ω₂ + μ * q * ω₂.re) * Complex.normSq Z₂_1 -
    2 * (c₁ * starRingEnd ℂ c₂ *
      Complex.exp (-Complex.I * (ω₁ - starRingEnd ℂ ω₂) * (τ : ℂ)) *
      (2 * ω₁ * starRingEnd ℂ ω₂ + (μ * q : ℝ) * (ω₁ + starRingEnd ℂ ω₂)) *
      Z₁_1 * starRingEnd ℂ Z₂_1).re

theorem twoQNMFlux_def (μ q : ℝ) (c₁ c₂ ω₁ ω₂ Z₁_1 Z₂_1 : ℂ) (τ : ℝ) :
    twoQNMFlux μ q c₁ c₂ ω₁ ω₂ Z₁_1 Z₂_1 τ =
      -(Complex.normSq c₁) * 2 * Real.exp (2 * ω₁.im * τ) *
          (Complex.normSq ω₁ + μ * q * ω₁.re) * Complex.normSq Z₁_1 -
        (Complex.normSq c₂) * 2 * Real.exp (2 * ω₂.im * τ) *
          (Complex.normSq ω₂ + μ * q * ω₂.re) * Complex.normSq Z₂_1 -
        2 * (c₁ * starRingEnd ℂ c₂ *
          Complex.exp (-Complex.I * (ω₁ - starRingEnd ℂ ω₂) * (τ : ℂ)) *
          (2 * ω₁ * starRingEnd ℂ ω₂ + (μ * q : ℝ) * (ω₁ + starRingEnd ℂ ω₂)) *
          Z₁_1 * starRingEnd ℂ Z₂_1).re := by
  unfold twoQNMFlux; rfl

/-- **Derived Two-QNM Interference Energy Flux (`paper.tex:523-525`)**:
for any two $C^2([0, 1])$ QNM eigenmodes $(Z_1, \omega_1)$ and $(Z_2, \omega_2)$ with $\mu^2 < 12$
and $c_1, c_2 \in \mathbb{C}$, their superposition solves `\label{eq:Hamiltonian}` and has
canonical energy derivative `twoQNMFlux μ q c₁ c₂ ω₁ ω₂ (Z₁ 1) (Z₂ 1) τ`. -/
theorem hasDerivAt_canonicalScalarEnergy_twoQNM
    {μ q kSq zc : ℝ} (hμ12 : μ ^ 2 < 12) (hroot : IsCauchyHorizonRoot μ zc)
    (c₁ c₂ : ℂ) {ω₁ ω₂ : ℂ} {Z₁ Z₁_z Z₁_zz Z₂ Z₂_z Z₂_zz : ℝ → ℂ}
    (hZ₁ : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z₁ (Z₁_z z) z)
    (hZ₁_z : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z₁_z (Z₁_zz z) z)
    (hZ₂ : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z₂ (Z₂_z z) z)
    (hZ₂_z : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z₂_z (Z₂_zz z) z)
    (hmode₁ : IsQNMEigenmode μ q kSq (hyperboloidalBlackening μ)
      (hyperboloidalBlackeningDeriv μ) (hyperboloidalHeightDeriv μ zc)
      (hyperboloidalHeightSecondDeriv μ zc) ω₁ Z₁ Z₁_z Z₁_zz)
    (hmode₂ : IsQNMEigenmode μ q kSq (hyperboloidalBlackening μ)
      (hyperboloidalBlackeningDeriv μ) (hyperboloidalHeightDeriv μ zc)
      (hyperboloidalHeightSecondDeriv μ zc) ω₂ Z₂ Z₂_z Z₂_zz) (τ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ canonicalScalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
        (c₁ • HyperboloidalMode.evolve ω₁ t ⟨Z₁, Z₁_z, fun z ↦ -Complex.I * ω₁ * Z₁ z⟩ +
          c₂ • HyperboloidalMode.evolve ω₂ t ⟨Z₂, Z₂_z, fun z ↦ -Complex.I * ω₂ * Z₂ z⟩))
      (twoQNMFlux μ q c₁ c₂ ω₁ ω₂ (Z₁ 1) (Z₂ 1) τ) τ := by
  rw [twoQNMFlux_def]
  exact hasDerivAt_canonicalScalarEnergy_twoQNM_raw
    hμ12 hroot c₁ c₂ hZ₁ hZ₁_z hZ₂ hZ₂_z hmode₁ hmode₂ τ

/-- Exact algebraic determinant identity governing the two-QNM interference flux at $\tau = 0$:
$|2 \omega_1 \overline{\omega_2} + \mu q (\omega_1 + \overline{\omega_2})|^2 - 4 (|\omega_1|^2 +
\mu q\, \mathrm{Re}\, \omega_1)(|\omega_2|^2 + \mu q\, \mathrm{Re}\, \omega_2) = (\mu q)^2
|\omega_1 - \omega_2|^2$. -/
theorem twoQNM_determinant_identity (μ q : ℝ) (ω₁ ω₂ : ℂ) :
    Complex.normSq (2 * ω₁ * starRingEnd ℂ ω₂ + (μ * q : ℝ) * (ω₁ + starRingEnd ℂ ω₂)) -
      4 * (Complex.normSq ω₁ + μ * q * ω₁.re) * (Complex.normSq ω₂ + μ * q * ω₂.re) =
      (μ * q) ^ 2 * Complex.normSq (ω₁ - ω₂) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; ring

/-- **Transient Superradiance from Non-Orthogonal Decaying QNMs (Flux Form)**:
for $\mu q \ne 0$ and distinct $\omega_1, \omega_2 \in S_2(\mu, q)$ with $Z_1(1), Z_2(1) \ne 0$,
there exist $c_1, c_2 \in \mathbb{C}$ with `twoQNMFlux μ q c₁ c₂ ω₁ ω₂ Z₁_1 Z₂_1 0 > 0`. -/
theorem exists_transient_superradiance_two_qnm {μ q : ℝ} (hμq : μ * q ≠ 0)
    {ω₁ ω₂ : ℂ} (hne : ω₁ ≠ ω₂)
    (hω₁ : ω₁ ∈ qnmPositiveEnergyLower μ q) (hω₂ : ω₂ ∈ qnmPositiveEnergyLower μ q)
    {Z₁_1 Z₂_1 : ℂ} (hZ₁ : Z₁_1 ≠ 0) (hZ₂ : Z₂_1 ≠ 0) :
    ∃ c₁ c₂ : ℂ, 0 < twoQNMFlux μ q c₁ c₂ ω₁ ω₂ Z₁_1 Z₂_1 0 := by
  rw [mem_qnmPositiveEnergyLower_iff] at hω₁ hω₂
  set D₁ : ℝ := (Complex.normSq ω₁ + μ * q * ω₁.re) * Complex.normSq Z₁_1
  set D₂ : ℝ := (Complex.normSq ω₂ + μ * q * ω₂.re) * Complex.normSq Z₂_1
  set K : ℂ := (2 * ω₁ * starRingEnd ℂ ω₂ + (μ * q : ℝ) * (ω₁ + starRingEnd ℂ ω₂)) *
    Z₁_1 * starRingEnd ℂ Z₂_1
  have hD₁_pos : 0 < D₁ := mul_pos hω₁.2 (Complex.normSq_pos.mpr hZ₁)
  have hD₂_pos : 0 < D₂ := mul_pos hω₂.2 (Complex.normSq_pos.mpr hZ₂)
  have hK_normSq : Complex.normSq K =
      Complex.normSq (2 * ω₁ * starRingEnd ℂ ω₂ + (μ * q : ℝ) * (ω₁ + starRingEnd ℂ ω₂)) *
        Complex.normSq Z₁_1 * Complex.normSq Z₂_1 := by
    dsimp only [K]; rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj]
  have hdet_pos : 4 * D₁ * D₂ < Complex.normSq K := by
    have hid := twoQNM_determinant_identity μ q ω₁ ω₂
    have hdiff : 0 < (μ * q) ^ 2 * Complex.normSq (ω₁ - ω₂) :=
      mul_pos (sq_pos_of_ne_zero hμq) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne))
    have hZp : 0 < Complex.normSq Z₁_1 * Complex.normSq Z₂_1 :=
      mul_pos (Complex.normSq_pos.mpr hZ₁) (Complex.normSq_pos.mpr hZ₂)
    have h2 := mul_lt_mul_of_pos_right (by linarith :
      4 * (Complex.normSq ω₁ + μ * q * ω₁.re) * (Complex.normSq ω₂ + μ * q * ω₂.re) <
        Complex.normSq (2 * ω₁ * starRingEnd ℂ ω₂ + (μ * q : ℝ) * (ω₁ + starRingEnd ℂ ω₂))) hZp
    rw [hK_normSq]; dsimp only [D₁, D₂]; linarith
  refine ⟨-starRingEnd ℂ K, ((2 * D₁ : ℝ) : ℂ), ?_⟩
  rw [twoQNMFlux_def]
  have hcross : (-starRingEnd ℂ K * starRingEnd ℂ ((2 * D₁ : ℝ) : ℂ) * K).re =
      -(2 * D₁ * Complex.normSq K) := by
    simp only [Complex.conj_ofReal]
    have heq : -starRingEnd ℂ K * ((2 * D₁ : ℝ) : ℂ) * K =
        ((-2 * D₁ * Complex.normSq K : ℝ) : ℂ) := by
      calc -starRingEnd ℂ K * ((2 * D₁ : ℝ) : ℂ) * K =
            -((2 * D₁ : ℝ) : ℂ) * (starRingEnd ℂ K * K) := by ring
        _ = -((2 * D₁ : ℝ) : ℂ) * (Complex.normSq K : ℂ) := by
            rw [← Complex.normSq_eq_conj_mul_self]
        _ = ((-2 * D₁ * Complex.normSq K : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.ofReal_re]; ring
  have hval :
      -(Complex.normSq (-starRingEnd ℂ K)) * 2 * Real.exp (2 * ω₁.im * 0) *
          (Complex.normSq ω₁ + μ * q * ω₁.re) * Complex.normSq Z₁_1 -
        (Complex.normSq ((2 * D₁ : ℝ) : ℂ)) * 2 * Real.exp (2 * ω₂.im * 0) *
          (Complex.normSq ω₂ + μ * q * ω₂.re) * Complex.normSq Z₂_1 -
        2 * (-starRingEnd ℂ K * starRingEnd ℂ ((2 * D₁ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ω₁ - starRingEnd ℂ ω₂) * (0 : ℝ)) *
          (2 * ω₁ * starRingEnd ℂ ω₂ + (μ * q : ℝ) * (ω₁ + starRingEnd ℂ ω₂)) *
          Z₁_1 * starRingEnd ℂ Z₂_1).re =
        2 * D₁ * (Complex.normSq K - 4 * D₁ * D₂) := by
    simp only [mul_zero, Complex.ofReal_zero, Real.exp_zero, mul_one, Complex.exp_zero,
      Complex.normSq_neg, Complex.normSq_conj, Complex.normSq_ofReal]
    have hmul : -starRingEnd ℂ K * starRingEnd ℂ ((2 * D₁ : ℝ) : ℂ) *
          (2 * ω₁ * starRingEnd ℂ ω₂ + (μ * q : ℝ) * (ω₁ + starRingEnd ℂ ω₂)) *
          Z₁_1 * starRingEnd ℂ Z₂_1 =
        -starRingEnd ℂ K * starRingEnd ℂ ((2 * D₁ : ℝ) : ℂ) * K := by dsimp only [K]; ring
    rw [hmul, hcross]; dsimp only [D₁, D₂]; ring
  rw [hval]; exact mul_pos (by linarith) (by linarith)

/-- **Transient Superradiance from Non-Orthogonal Decaying QNMs (PDE Solution Form)**:
for any two distinct $C^2([0, 1])$ QNM eigenmodes $(Z_1, \omega_1)$ and $(Z_2, \omega_2)$ in
$S_2(\mu, q)$ with $\mu q \ne 0$, $\mu^2 < 12$, and $Z_1(1), Z_2(1) \ne 0$, there exist
$c_1, c_2 \in \mathbb{C}$ whose superposition solves `\label{eq:Hamiltonian}` and satisfies
$\frac{d}{d\tau}\big|_{\tau=0} \tilde{E}_\psi > 0$. -/
theorem exists_transient_superradiance_two_qnm_solution
    {μ q kSq zc : ℝ} (hμ12 : μ ^ 2 < 12) (hroot : IsCauchyHorizonRoot μ zc)
    (hμq : μ * q ≠ 0) {ω₁ ω₂ : ℂ} (hne : ω₁ ≠ ω₂)
    (hω₁ : ω₁ ∈ qnmPositiveEnergyLower μ q) (hω₂ : ω₂ ∈ qnmPositiveEnergyLower μ q)
    {Z₁ Z₁_z Z₁_zz Z₂ Z₂_z Z₂_zz : ℝ → ℂ}
    (hZ₁ : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z₁ (Z₁_z z) z)
    (hZ₁_z : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z₁_z (Z₁_zz z) z)
    (hZ₂ : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z₂ (Z₂_z z) z)
    (hZ₂_z : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z₂_z (Z₂_zz z) z)
    (hZ₁_1 : Z₁ 1 ≠ 0) (hZ₂_1 : Z₂ 1 ≠ 0)
    (hmode₁ : IsQNMEigenmode μ q kSq (hyperboloidalBlackening μ)
      (hyperboloidalBlackeningDeriv μ) (hyperboloidalHeightDeriv μ zc)
      (hyperboloidalHeightSecondDeriv μ zc) ω₁ Z₁ Z₁_z Z₁_zz)
    (hmode₂ : IsQNMEigenmode μ q kSq (hyperboloidalBlackening μ)
      (hyperboloidalBlackeningDeriv μ) (hyperboloidalHeightDeriv μ zc)
      (hyperboloidalHeightSecondDeriv μ zc) ω₂ Z₂ Z₂_z Z₂_zz) :
    ∃ c₁ c₂ : ℂ, 0 < deriv (fun t : ℝ ↦ canonicalScalarEnergy μ q kSq
      (hyperboloidalHeightDeriv μ zc)
      (c₁ • HyperboloidalMode.evolve ω₁ t ⟨Z₁, Z₁_z, fun z ↦ -Complex.I * ω₁ * Z₁ z⟩ +
        c₂ • HyperboloidalMode.evolve ω₂ t ⟨Z₂, Z₂_z, fun z ↦ -Complex.I * ω₂ * Z₂ z⟩)) 0 := by
  obtain ⟨c₁, c₂, hflux_pos⟩ :=
    exists_transient_superradiance_two_qnm hμq hne hω₁ hω₂ hZ₁_1 hZ₂_1
  refine ⟨c₁, c₂, ?_⟩
  rw [(hasDerivAt_canonicalScalarEnergy_twoQNM hμ12 hroot c₁ c₂ hZ₁ hZ₁_z hZ₂ hZ₂_z
    hmode₁ hmode₂ 0).deriv]
  exact hflux_pos

end Papers.arxiv_2503_05871
