module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Carballo, Christiana Pantelidou,
   Benjamin Withers, "Non-modal effects in black hole perturbation theory: Transient
   Superradiance", arXiv:2503.05871 (v1), https://arxiv.org/abs/2503.05871v1, DOI:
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasinormal Mode Energy Positivity Theorem and Two-Mode Interference Flux

This module formalizes the QNM eigenvalue condition, derives the single-QNM
energy flux and superradiant disk criterion
directly from the hyperboloidal Hamiltonian PDE (`EnergyFlux`), proves Theorem 1 characterizing
the positive-energy region $S = S_1 \cup S_2$ for the
canonical boundary-gauge energy $\tilde{E}_\psi$, contrasts it with unconditional positivity of
unshifted $E_\psi$ for $\mu^2 < 8$, and derives the two-QNM interference flux theorem proving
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
  `qnm_unshifted_scalarEnergy_pos_of_lt_eight`: Theorem 1, branch
  non-vacuity, $\mu q = 0$ specialization, and unconditional positivity of $E_\psi$ for
  $\mu^2 < 8$.
- `twoQNMFlux`, `hamiltonianAction_twoQNM`, `hasDerivAt_canonicalScalarEnergy_twoQNM`,
  `twoQNM_determinant_identity`, `exists_transient_superradiance_two_qnm`,
  `exists_transient_superradiance_two_qnm_solution`: PDE-derived two-QNM flux and existence of
  two-QNM superpositions with
  $\partial_\tau \tilde{E}_\psi(0) > 0$ from distinct decaying modes in $S_2$, proved under
  standard Lean axioms.

## Source correspondence

- `paper.tex` (`arXiv:2503.05871v1`), Sections 3.2 & 4:
  `\label{hamchi}`, and Section 4 two-QNM flux.

## Formalization Notes

See `README.md#formalization-notes` regarding Line 2 of `\label{eq:Epsi_flux}`: the flux law,
Theorem 1, and the two-QNM flux hold for
$\tilde{E}_\psi$ (`canonicalScalarEnergy`, agreeing with $E_\psi$ when $\mu q = 0$), whereas
unshifted $E_\psi$ is unconditionally positive for $\mu^2 < 8, \vec{k}^2 \ge 0$
(`qnm_unshifted_scalarEnergy_pos_of_lt_eight`).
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

/-- Specialization of Theorem 1 to the uncharged or neutral case $\mu q = 0$
(where $\tilde{E}_\psi = E_\psi$ identically). -/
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
