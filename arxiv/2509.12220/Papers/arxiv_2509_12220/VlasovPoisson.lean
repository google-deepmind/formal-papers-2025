module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardeep Bassi, Yuanran Zhu, Erika Ye, Pu
   Ren, Alec Dektor, Michael W. Mahoney, Harish S. Bhat, Chao Yang, "RELift: Learned
   Coarse-to-Fine Propagators for Time-Dependent PDEs with Applications to Electron Dynamics",
   arXiv:2509.12220, https://arxiv.org/abs/2509.12220. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.VlasovPoisson
public import Papers.arxiv_2509_12220.MetricsAndNTK
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Multi-Species Vlasov–Poisson Transport, Velocity Moments, and Conservation Laws

Formalizes multi-species collisionless Vlasov transport on `KineticTransport.vlasovTransportEval`,
1D Gauss's law and periodic Fourier Poisson $1/|k|$ attenuation, $k$-fold outer-product velocity
moments ($\rho_s$, $\rho$, $\mathbf{J}$, positive-semidefinite $\mathbf{M}_s$), negative-mass
penalty, Boltzmann entropy conservation along classical Vlasov--Poisson solutions, and electric
field relative $L_2$ error for `arXiv:2509.12220` (`2026-03-13` revision) under standard Lean
axioms.

## Source correspondence

- `arXiv:2509.12220` (`2026-03-13` revision): Section VII (`main.tex:2015--2147`, Eq. (19)).
-/

public section

namespace Papers.arxiv_2509_12220

open MeasureTheory
open PaperLib.Analysis
open scoped BigOperators Matrix NNReal ProbabilityTheory

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

private theorem integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun z ↦ ∑ i ∈ s, g i z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    refine ((hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Finset.sum_insert ha])

private theorem integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    (∫ z, (∑ i ∈ s, g i z) ∂μ) = ∑ i ∈ s, ∫ z, g i z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-! ## Multi-Species Vlasov–Poisson Transport, Electrostatic Field, and Velocity Moments -/

/-- Multi-species collisionless Vlasov transport operator evaluated at $(t, x, v)$. -/
@[expose] noncomputable def speciesVlasovEval (d : ℕ) (q_s m_s : ℝ) (E : ℝ → Ed(d) → Ed(d))
    (f_s : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x v : Ed(d)) : ℝ :=
  KineticTransport.vlasovTransportEval d (fun s y ↦ (q_s / m_s) • E s y) f_s t x v
/-- Definitional unfolding of `speciesVlasovEval` via `KineticTransport.vlasovTransportEval`. -/
theorem speciesVlasovEval_def (d : ℕ) (q_s m_s : ℝ) (E : ℝ → Ed(d) → Ed(d))
    (f_s : ℝ → Ed(d) → Ed(d) → ℝ) :
    speciesVlasovEval d q_s m_s E f_s =
      KineticTransport.vlasovTransportEval d (fun s y ↦ (q_s / m_s) • E s y) f_s := by rfl
/-- Directional-derivative expansion $\partial_t f_s + D_x f_s(v) + (q_s/m_s) D_v f_s(E)$. -/
@[simp] theorem speciesVlasovEval_apply (d : ℕ) (q_s m_s : ℝ) (E : ℝ → Ed(d) → Ed(d))
    (f_s : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x v : Ed(d)) :
    speciesVlasovEval d q_s m_s E f_s t x v =
      deriv (fun s ↦ f_s s x v) t + fderiv ℝ (fun y ↦ f_s t y v) x v +
        (q_s / m_s) * fderiv ℝ (fun u ↦ f_s t x u) v (E t x) := by
  rw [speciesVlasovEval_def, KineticTransport.vlasovTransportEval_apply,
    ContinuousLinearMap.map_smul, smul_eq_mul]
/-- Equal nonzero charge and mass reduces `speciesVlasovEval` to `vlasovTransportEval`. -/
theorem speciesVlasovEval_self_charge_mass (d : ℕ) {m_s : ℝ} (hm : m_s ≠ 0)
    (E : ℝ → Ed(d) → Ed(d)) (f_s : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x v : Ed(d)) :
    speciesVlasovEval d m_s m_s E f_s t x v =
      KineticTransport.vlasovTransportEval d E f_s t x v := by
  rw [speciesVlasovEval_apply, KineticTransport.vlasovTransportEval_apply, div_self hm, one_mul]

/-- Normalized 1D net charge density $\rho(x) = 1 - \int_{\mathbb{R}} f_e(x, v)\,dv$. -/
@[expose] noncomputable def electronChargeDensity1D (f_e : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - ∫ v : ℝ, f_e x v
/-- Definitional unfolding of `electronChargeDensity1D`. -/
theorem electronChargeDensity1D_def (f_e : ℝ → ℝ → ℝ) (x : ℝ) :
    electronChargeDensity1D f_e x = 1 - ∫ v : ℝ, f_e x v := by rfl
/-- One-dimensional electrostatic field $E(x) = -\partial_x \phi(x)$ associated to $\phi$. -/
@[expose] noncomputable def electrostaticField1D (φ : ℝ → ℝ) (x : ℝ) : ℝ := -deriv φ x
/-- Definitional unfolding of `electrostaticField1D`. -/
theorem electrostaticField1D_def (φ : ℝ → ℝ) (x : ℝ) :
    electrostaticField1D φ x = -deriv φ x := by rfl
/-- One-dimensional Gauss's law: $\partial_{xx}\phi(x) = \rho(x)$ implies
$\partial_x E(x) = -\rho(x)$ when $\partial_x\phi$ is differentiable at $x$. -/
theorem deriv_electrostaticField1D_of_poisson {φ ρ : ℝ → ℝ} {x : ℝ}
    (hφ : DifferentiableAt ℝ (deriv φ) x) (hpoisson : deriv (deriv φ) x = ρ x) :
    deriv (electrostaticField1D φ) x = -ρ x := by
  have heq : electrostaticField1D φ = -deriv φ := funext (electrostaticField1D_def φ)
  rw [heq, hφ.hasDerivAt.neg.deriv, hpoisson]
/-- Gauss's law with permittivity $\varepsilon_0 > 0$: $\partial_{xx}\phi = -\varepsilon_0^{-1}\rho$
implies $\partial_x E = \rho / \varepsilon_0$. -/
theorem deriv_electrostaticField1D_of_permittivity {φ ρ : ℝ → ℝ} {ε₀ x : ℝ} (hε₀ : 0 < ε₀)
    (hφ : DifferentiableAt ℝ (deriv φ) x) (hpoisson : deriv (deriv φ) x = -(1 / ε₀) * ρ x) :
    deriv (electrostaticField1D φ) x = ρ x / ε₀ := by
  rw [deriv_electrostaticField1D_of_poisson (ρ := fun y ↦ -(1 / ε₀) * ρ y) hφ hpoisson,
    eq_div_iff hε₀.ne']
  linear_combination (ρ x) * one_div_mul_cancel hε₀.ne'

/-- Fourier-mode potential $\widehat{\phi}_k = -\widehat{\rho}_k / (2\pi k / L)^2$ on period $L$. -/
@[expose] noncomputable def fourierPoissonPotentialMode (L : ℝ) (k : ℤ) (ρ_hat : ℂ) : ℂ :=
  -ρ_hat / (((2 * Real.pi * (k : ℝ) / L : ℝ) : ℂ) ^ 2)
/-- Definitional unfolding of `fourierPoissonPotentialMode`. -/
theorem fourierPoissonPotentialMode_def (L : ℝ) (k : ℤ) (ρ_hat : ℂ) :
    fourierPoissonPotentialMode L k ρ_hat =
      -ρ_hat / (((2 * Real.pi * (k : ℝ) / L : ℝ) : ℂ) ^ 2) := by rfl
/-- Fourier-mode electric field $\widehat{E}_k = -i(2\pi k / L)\widehat{\phi}_k$ on period $L$. -/
@[expose] noncomputable def fourierPoissonFieldMode (L : ℝ) (k : ℤ) (ρ_hat : ℂ) : ℂ :=
  -Complex.I * ((2 * Real.pi * (k : ℝ) / L : ℝ) : ℂ) * fourierPoissonPotentialMode L k ρ_hat
/-- Definitional unfolding of `fourierPoissonFieldMode`. -/
theorem fourierPoissonFieldMode_def (L : ℝ) (k : ℤ) (ρ_hat : ℂ) :
    fourierPoissonFieldMode L k ρ_hat =
      -Complex.I * ((2 * Real.pi * (k : ℝ) / L : ℝ) : ℂ) *
        fourierPoissonPotentialMode L k ρ_hat := by rfl

/-- Low-frequency filtering of the 1D periodic Poisson electric field: for $k \ne 0$ and $L > 0$,
$\|\widehat{E}_k\| = (L / (2\pi |k|)) \|\widehat{\rho}_k\|$. -/
theorem norm_fourierPoisson_field_of_mode {L : ℝ} (hL : 0 < L) {k : ℤ} (hk : k ≠ 0)
    {ρ_hat φ_hat E_hat : ℂ}
    (hφ : φ_hat = -ρ_hat / (((2 * Real.pi * (k : ℝ) / L : ℝ) : ℂ) ^ 2))
    (hE : E_hat = -Complex.I * ((2 * Real.pi * (k : ℝ) / L : ℝ) : ℂ) * φ_hat) :
    ‖E_hat‖ = (L / (2 * Real.pi * |(k : ℝ)|)) * ‖ρ_hat‖ := by
  have hk_real : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hω_ne : (2 * Real.pi * (k : ℝ) / L : ℝ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk_real) hL.ne'
  have hω_c : ((2 * Real.pi * (k : ℝ) / L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_ne
  have halg : E_hat = Complex.I * ρ_hat / ((2 * Real.pi * (k : ℝ) / L : ℝ) : ℂ) := by
    rw [hE, hφ]; field_simp [hω_c]
  rw [halg, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos Real.pi_pos, abs_of_pos hL]
  have hden : 2 * Real.pi * |(k : ℝ)| ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (abs_ne_zero.mpr hk_real)
  field_simp [hL.ne', hden]
/-- Norm identity $\|\widehat{E}_k\| = (L / (2\pi |k|)) \|\widehat{\rho}_k\|$ for $k \ne 0$. -/
theorem norm_fourierPoissonFieldMode {L : ℝ} (hL : 0 < L) {k : ℤ} (hk : k ≠ 0) (ρ_hat : ℂ) :
    ‖fourierPoissonFieldMode L k ρ_hat‖ = (L / (2 * Real.pi * |(k : ℝ)|)) * ‖ρ_hat‖ :=
  norm_fourierPoisson_field_of_mode hL hk (fourierPoissonPotentialMode_def L k ρ_hat)
    (fourierPoissonFieldMode_def L k ρ_hat)
/-- High-wavenumber charge-density errors are attenuated inversely with $|k|$ in $\widehat{E}_k$. -/
theorem norm_fourierPoissonFieldMode_antitone_wavenumber {L : ℝ} (hL : 0 < L) {k₁ k₂ : ℤ}
    (hk₁ : k₁ ≠ 0) (hle : |(k₁ : ℝ)| ≤ |(k₂ : ℝ)|) (ρ_hat : ℂ) :
    ‖fourierPoissonFieldMode L k₂ ρ_hat‖ ≤ ‖fourierPoissonFieldMode L k₁ ρ_hat‖ := by
  have hk₁_pos : 0 < |(k₁ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₁)
  have hk₂ : k₂ ≠ 0 := by intro h0; subst h0; simp only [Int.cast_zero, abs_zero] at hle; linarith
  rw [norm_fourierPoissonFieldMode hL hk₁, norm_fourierPoissonFieldMode hL hk₂]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg ρ_hat)
  exact div_le_div_of_nonneg_left hL.le (by positivity)
    (mul_le_mul_of_nonneg_left hle (by positivity))

/-- Component product $(\mathbf{v}^{\otimes k})_\mathrm{idx} = \prod_j v_{\mathrm{idx}(j)}$. -/
@[expose] def velOuterPow {d_v : ℕ} (k : ℕ) (v : Ed(d_v)) (idx : Fin k → Fin d_v) : ℝ :=
  ∏ j : Fin k, v (idx j)
/-- Definitional unfolding of `velOuterPow`. -/
theorem velOuterPow_def {d_v : ℕ} (k : ℕ) :
    velOuterPow (d_v := d_v) k = fun v idx ↦ ∏ j : Fin k, v (idx j) := by rfl
/-- Evaluation of `velOuterPow`. -/
@[simp] theorem velOuterPow_apply {d_v : ℕ} (k : ℕ) (v : Ed(d_v)) (idx : Fin k → Fin d_v) :
    velOuterPow k v idx = ∏ j : Fin k, v (idx j) := by rfl

/-- Order-$k$ velocity moment $M_s^{(k)}(x) = \int \mathbf{v}^{\otimes k} f_s(x, v)\,dv$. -/
@[expose] noncomputable def velocityMoment (d_x d_v k : ℕ) (f_s : Ed(d_x) → Ed(d_v) → ℝ)
    (x : Ed(d_x)) (idx : Fin k → Fin d_v) : ℝ :=
  ∫ v : Ed(d_v), velOuterPow k v idx * f_s x v
/-- Definitional unfolding of `velocityMoment`. -/
theorem velocityMoment_def (d_x d_v k : ℕ) (f_s : Ed(d_x) → Ed(d_v) → ℝ) :
    velocityMoment d_x d_v k f_s =
      fun x idx ↦ ∫ v : Ed(d_v), velOuterPow k v idx * f_s x v := by rfl
/-- Species number density $\rho_s(x) = \int_{\mathbb{R}^{d_v}} f_s(x, v)\,dv$. -/
@[expose] noncomputable def speciesNumberDensity (d_x d_v : ℕ) (f_s : Ed(d_x) → Ed(d_v) → ℝ)
    (x : Ed(d_x)) : ℝ :=
  ∫ v : Ed(d_v), f_s x v
/-- Definitional unfolding of `speciesNumberDensity`. -/
theorem speciesNumberDensity_def (d_x d_v : ℕ) (f_s : Ed(d_x) → Ed(d_v) → ℝ) :
    speciesNumberDensity d_x d_v f_s = fun x ↦ ∫ v : Ed(d_v), f_s x v := by rfl
/-- Zeroth velocity moment $M_s^{(0)}(x)$ equals species number density $\rho_s(x)$. -/
theorem velocityMoment_zero_eq_speciesNumberDensity (d_x d_v : ℕ)
    (f_s : Ed(d_x) → Ed(d_v) → ℝ) (x : Ed(d_x)) (idx : Fin 0 → Fin d_v) :
    velocityMoment d_x d_v 0 f_s x idx = speciesNumberDensity d_x d_v f_s x := by
  simp [velocityMoment_def, speciesNumberDensity_def]
/-- Zeroth velocity moment for $d_x = d_v = d$ matches `vlasovMacroscopicDensity`. -/
theorem velocityMoment_zero_eq_vlasovMacroscopicDensity (d : ℕ)
    (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) (idx : Fin 0 → Fin d) :
    velocityMoment d d 0 (f t) x idx = KineticTransport.vlasovMacroscopicDensity d f t x := by
  simp [velocityMoment_def, KineticTransport.vlasovMacroscopicDensity_apply]

/-- Multi-species total charge density $\rho(x) = \sum_s q_s \rho_s(x)$. -/
@[expose] noncomputable def chargeDensity {S : Type*} [Fintype S] (d_x d_v : ℕ) (q : S → ℝ)
    (f : S → Ed(d_x) → Ed(d_v) → ℝ) (x : Ed(d_x)) : ℝ :=
  ∑ s : S, q s * speciesNumberDensity d_x d_v (f s) x
/-- Definitional unfolding of `chargeDensity`. -/
theorem chargeDensity_def {S : Type*} [Fintype S] (d_x d_v : ℕ) (q : S → ℝ)
    (f : S → Ed(d_x) → Ed(d_v) → ℝ) (x : Ed(d_x)) :
    chargeDensity d_x d_v q f x = ∑ s : S, q s * speciesNumberDensity d_x d_v (f s) x := by rfl
/-- Integral-exchange identity $\rho(x) = \int \sum_s q_s f_s(x, v)\,dv$. -/
theorem chargeDensity_eq_integral_sum {S : Type*} [Fintype S] (d_x d_v : ℕ) (q : S → ℝ)
    (f : S → Ed(d_x) → Ed(d_v) → ℝ) (x : Ed(d_x)) (hint : ∀ s : S, Integrable (f s x) volume) :
    chargeDensity d_x d_v q f x = ∫ v : Ed(d_v), ∑ s : S, q s * f s x v := by
  rw [chargeDensity_def, integral_sum_finset Finset.univ fun s _ ↦ (hint s).const_mul (q s)]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [speciesNumberDensity_def, integral_const_mul]

/-- Multi-species current density $\mathbf{J}(x)_i = \sum_s q_s M_s^{(1)}(x)_i$. -/
@[expose] noncomputable def currentDensity {S : Type*} [Fintype S] (d_x d_v : ℕ) (q : S → ℝ)
    (f : S → Ed(d_x) → Ed(d_v) → ℝ) (x : Ed(d_x)) : Ed(d_v) :=
  WithLp.toLp 2 fun i : Fin d_v ↦ ∑ s : S, q s * velocityMoment d_x d_v 1 (f s) x (fun _ ↦ i)
/-- Definitional unfolding of `currentDensity`. -/
theorem currentDensity_def {S : Type*} [Fintype S] (d_x d_v : ℕ) (q : S → ℝ)
    (f : S → Ed(d_x) → Ed(d_v) → ℝ) (x : Ed(d_x)) :
    currentDensity d_x d_v q f x =
      WithLp.toLp 2 fun i : Fin d_v ↦
        ∑ s : S, q s * velocityMoment d_x d_v 1 (f s) x (fun _ ↦ i) := by rfl
/-- Coordinatewise formula $\mathbf{J}(x)_i = \sum_s q_s \int v_i f_s(x, v)\,dv$. -/
@[simp] theorem currentDensity_apply {S : Type*} [Fintype S] (d_x d_v : ℕ) (q : S → ℝ)
    (f : S → Ed(d_x) → Ed(d_v) → ℝ) (x : Ed(d_x)) (i : Fin d_v) :
    currentDensity d_x d_v q f x i = ∑ s : S, q s * ∫ v : Ed(d_v), v i * f s x v := by
  simp [currentDensity_def, velocityMoment_def]
/-- Additivity of `currentDensity` in species charges. -/
theorem currentDensity_add_charge {S : Type*} [Fintype S] (d_x d_v : ℕ) (q₁ q₂ : S → ℝ)
    (f : S → Ed(d_x) → Ed(d_v) → ℝ) (x : Ed(d_x)) :
    currentDensity d_x d_v (q₁ + q₂) f x =
      currentDensity d_x d_v q₁ f x + currentDensity d_x d_v q₂ f x := by
  ext i
  simp only [currentDensity_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, PiLp.add_apply]
/-- Scalar homogeneity of `currentDensity` in species charges. -/
theorem currentDensity_smul_charge {S : Type*} [Fintype S] (d_x d_v : ℕ) (c : ℝ) (q : S → ℝ)
    (f : S → Ed(d_x) → Ed(d_v) → ℝ) (x : Ed(d_x)) :
    currentDensity d_x d_v (c • q) f x = c • currentDensity d_x d_v q f x := by
  ext i
  simp only [currentDensity_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    PiLp.smul_apply]
/-- Integral-exchange identity $\mathbf{J}(x)_i = \int v_i (\sum_s q_s f_s(x, v))\,dv$. -/
theorem currentDensity_apply_eq_integral_sum {S : Type*} [Fintype S] (d_x d_v : ℕ) (q : S → ℝ)
    (f : S → Ed(d_x) → Ed(d_v) → ℝ) (x : Ed(d_x)) (i : Fin d_v)
    (hint : ∀ s : S, Integrable (fun v : Ed(d_v) ↦ v i * f s x v) volume) :
    currentDensity d_x d_v q f x i = ∫ v : Ed(d_v), v i * ∑ s : S, q s * f s x v := by
  rw [currentDensity_apply]
  have hsum : (fun v : Ed(d_v) ↦ v i * ∑ s : S, q s * f s x v) =
      fun v ↦ ∑ s : S, q s * (v i * f s x v) := by
    ext v; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, integral_sum_finset Finset.univ fun s _ ↦ (hint s).const_mul (q s)]
  exact Finset.sum_congr rfl fun s _ ↦ (integral_const_mul (q s) _).symm

/-- Second velocity moment matrix $\mathbf{M}_s(x)_{ij} = \int v_i v_j f_s(x, v)\,dv$. -/
@[expose] noncomputable def secondMomentMatrix (d_x d_v : ℕ) (f_s : Ed(d_x) → Ed(d_v) → ℝ)
    (x : Ed(d_x)) : Matrix (Fin d_v) (Fin d_v) ℝ :=
  Matrix.of fun i j ↦ ∫ v : Ed(d_v), v i * v j * f_s x v
/-- Definitional unfolding of `secondMomentMatrix`. -/
theorem secondMomentMatrix_def (d_x d_v : ℕ) (f_s : Ed(d_x) → Ed(d_v) → ℝ) (x : Ed(d_x)) :
    secondMomentMatrix d_x d_v f_s x =
      Matrix.of fun i j ↦ ∫ v : Ed(d_v), v i * v j * f_s x v := by rfl
/-- Entrywise evaluation of `secondMomentMatrix`. -/
@[simp] theorem secondMomentMatrix_apply (d_x d_v : ℕ) (f_s : Ed(d_x) → Ed(d_v) → ℝ)
    (x : Ed(d_x)) (i j : Fin d_v) :
    secondMomentMatrix d_x d_v f_s x i j = ∫ v : Ed(d_v), v i * v j * f_s x v := by rfl
/-- Identification $\mathbf{M}_s(x)_{ij} = M_s^{(2)}(x)(![i, j])$. -/
theorem secondMomentMatrix_eq_velocityMoment_two (d_x d_v : ℕ) (f_s : Ed(d_x) → Ed(d_v) → ℝ)
    (x : Ed(d_x)) (i j : Fin d_v) :
    secondMomentMatrix d_x d_v f_s x i j = velocityMoment d_x d_v 2 f_s x ![i, j] := by
  simp [secondMomentMatrix_apply, velocityMoment_def, Fin.prod_univ_two]
/-- Symmetry $\mathbf{M}_s(x)^\top = \mathbf{M}_s(x)$ of the second velocity moment matrix. -/
theorem secondMomentMatrix_isSymm (d_x d_v : ℕ) (f_s : Ed(d_x) → Ed(d_v) → ℝ) (x : Ed(d_x)) :
    (secondMomentMatrix d_x d_v f_s x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, secondMomentMatrix_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
/-- Quadratic form $w^\top \mathbf{M}_s(x) w = \int (\sum_i w_i v_i)^2 f_s(x, v)\,dv$. -/
theorem secondMomentMatrix_quadraticForm (d_x d_v : ℕ) (f_s : Ed(d_x) → Ed(d_v) → ℝ) (x : Ed(d_x))
    (hint : ∀ i j : Fin d_v, Integrable (fun v : Ed(d_v) ↦ v i * v j * f_s x v) volume)
    (w : Fin d_v → ℝ) :
    w ⬝ᵥ (secondMomentMatrix d_x d_v f_s x *ᵥ w) =
      ∫ v : Ed(d_v), (∑ i : Fin d_v, w i * v i) ^ 2 * f_s x v := by
  have hexpand : (fun v : Ed(d_v) ↦ (∑ i : Fin d_v, w i * v i) ^ 2 * f_s x v) =
      fun v ↦ ∑ i : Fin d_v, ∑ j : Fin d_v, w i * w j * (v i * v j * f_s x v) := by
    ext v; rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexpand, integral_sum_finset Finset.univ fun i _ ↦
    integrable_sum_finset Finset.univ fun j _ ↦ (hint i j).const_mul (w i * w j)]
  simp only [dotProduct, Matrix.mulVec, secondMomentMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, integral_sum_finset Finset.univ fun j _ ↦ (hint i j).const_mul (w i * w j)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
/-- Positive semidefiniteness of $\mathbf{M}_s(x)$ for nonnegative $f_s$ with integrable second
moments. -/
theorem secondMomentMatrix_posSemidef (d_x d_v : ℕ) (f_s : Ed(d_x) → Ed(d_v) → ℝ) (x : Ed(d_x))
    (hnonneg : ∀ v : Ed(d_v), 0 ≤ f_s x v)
    (hint : ∀ i j : Fin d_v, Integrable (fun v : Ed(d_v) ↦ v i * v j * f_s x v) volume) :
    (secondMomentMatrix d_x d_v f_s x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact secondMomentMatrix_isSymm d_x d_v f_s x
  · rw [star_trivial, secondMomentMatrix_quadraticForm d_x d_v f_s x hint w]
    exact integral_nonneg fun v ↦ mul_nonneg (sq_nonneg _) (hnonneg v)

/-! ## Physics-Based Diagnostics and Exact Conservation Laws -/

/-- Phase-space negative-mass penalty $\mathcal{P} = \int |\min(\tilde{f}(z), 0)|\,d\mu(z)$. -/
@[expose] noncomputable def negMassPenalty {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f_tilde : α → ℝ) : ℝ := ∫ z, |min (f_tilde z) 0| ∂μ
/-- Definitional unfolding of `negMassPenalty`. -/
theorem negMassPenalty_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (f_tilde : α → ℝ) :
    negMassPenalty μ f_tilde = ∫ z, |min (f_tilde z) 0| ∂μ := by rfl
/-- Nonnegativity of `negMassPenalty`. -/
theorem negMassPenalty_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α) (f_tilde : α → ℝ) :
    0 ≤ negMassPenalty μ f_tilde := by
  rw [negMassPenalty_def]; exact integral_nonneg fun _ ↦ abs_nonneg _
/-- Any $\mu$-a.e. nonnegative distribution incurs zero negative-mass penalty. -/
theorem negMassPenalty_eq_zero_of_ae_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f_tilde : α → ℝ} (hf : 0 ≤ᵐ[μ] f_tilde) : negMassPenalty μ f_tilde = 0 := by
  rw [negMassPenalty_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [hf] with z hz
  rw [min_eq_right (show 0 ≤ f_tilde z from hz), abs_zero]; rfl
/-- Under negative-part integrability, `negMassPenalty` vanishes iff $\tilde{f} \ge 0$ a.e. -/
theorem negMassPenalty_eq_zero_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f_tilde : α → ℝ} (hint : Integrable (fun z ↦ |min (f_tilde z) 0|) μ) :
    negMassPenalty μ f_tilde = 0 ↔ 0 ≤ᵐ[μ] f_tilde := by
  rw [negMassPenalty_def, integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint]
  constructor <;> intro h <;> filter_upwards [h] with z hz
  · exact min_eq_right_iff.mp (abs_eq_zero.mp hz)
  · rw [min_eq_right (show 0 ≤ f_tilde z from hz), abs_zero]; rfl
/-- Classical Vlasov–Poisson solutions incur identically zero negative-mass penalty. -/
theorem negMassPenalty_eq_zero_of_isClassicalVlasovPoissonOn {d : ℕ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {I : Set ℝ}
    (h : KineticTransport.IsClassicalVlasovPoissonOn d f I) {t : ℝ} (ht : t ∈ I) :
    negMassPenalty volume (Function.uncurry (f t)) = 0 :=
  negMassPenalty_eq_zero_of_ae_nonneg (Filter.Eventually.of_forall fun p ↦ h.nonneg ht p.1 p.2)

/-- Phase-space Boltzmann entropy functional $S[f] = \int f(z) \ln f(z)\,d\mu(z)$. -/
@[expose] noncomputable def vlasovEntropy {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) : ℝ :=
  ∫ z, f z * Real.log (f z) ∂μ
/-- Definitional unfolding of `vlasovEntropy`. -/
theorem vlasovEntropy_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    vlasovEntropy μ f = ∫ z, f z * Real.log (f z) ∂μ := by rfl
/-- Relative Boltzmann entropy error $\mathcal{E}_S = |\tilde{S} - S| / |S|$. -/
@[expose] noncomputable def entropyRelError (S_tilde S : ℝ) : ℝ := |S_tilde - S| / |S|
/-- Definitional unfolding of `entropyRelError`. -/
theorem entropyRelError_def (S_tilde S : ℝ) :
    entropyRelError S_tilde S = |S_tilde - S| / |S| := by rfl
/-- Nonnegativity of `entropyRelError`. -/
theorem entropyRelError_nonneg (S_tilde S : ℝ) : 0 ≤ entropyRelError S_tilde S := by
  rw [entropyRelError_def]; exact div_nonneg (abs_nonneg _) (abs_nonneg _)
/-- Self-comparison yields zero relative entropy error. -/
@[simp] theorem entropyRelError_self (S : ℝ) : entropyRelError S S = 0 := by
  simp [entropyRelError_def]
/-- For nonzero reference entropy $S \ne 0$, `entropyRelError` vanishes iff $\tilde{S} = S$. -/
theorem entropyRelError_eq_zero_iff {S_tilde S : ℝ} (hS : S ≠ 0) :
    entropyRelError S_tilde S = 0 ↔ S_tilde = S := by
  rw [entropyRelError_def, div_eq_zero_iff, abs_eq_zero, abs_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hS, Or.inl⟩
/-- Exact Boltzmann entropy conservation $S[f(t)] = S[f(0)]$ along any classical Vlasov–Poisson
solution `KineticTransport.IsClassicalVlasovPoissonOn`. -/
theorem vlasovEntropy_conserved_of_isClassicalVlasovPoissonOn {d : ℕ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {I : Set ℝ}
    (h : KineticTransport.IsClassicalVlasovPoissonOn d f I) {t : ℝ} (ht : t ∈ I) :
    vlasovEntropy volume (Function.uncurry (f t)) =
      vlasovEntropy volume (Function.uncurry (f 0)) := by
  rw [vlasovEntropy_def, vlasovEntropy_def]
  let g₀ : Ed(d) × Ed(d) → ℝ :=
    fun p ↦ Function.uncurry (f 0) p * Real.log (Function.uncurry (f 0) p)
  have hcomp : (fun p : Ed(d) × Ed(d) ↦
        Function.uncurry (f t) p * Real.log (Function.uncurry (f t) p)) =
      g₀ ∘ h.charFlowEquiv ht h.zero_mem := by
    ext ⟨x, v⟩
    simp only [g₀, Function.uncurry_apply_pair, Function.comp_apply, h.charFlowEquiv_apply]
    rw [h.eq_at_charFlow h.zero_mem ht x v]
  rw [hcomp]
  exact (h.measurePreserving_charFlowEquiv ht h.zero_mem).integral_comp
    (h.charFlowEquiv ht h.zero_mem).measurableEmbedding g₀
/-- Relative entropy error between $f(t)$ and $f(0)$ vanishes along classical VP trajectories. -/
theorem entropyRelError_conserved_of_isClassicalVlasovPoissonOn {d : ℕ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {I : Set ℝ}
    (h : KineticTransport.IsClassicalVlasovPoissonOn d f I) {t : ℝ} (ht : t ∈ I) :
    entropyRelError (vlasovEntropy volume (Function.uncurry (f t)))
      (vlasovEntropy volume (Function.uncurry (f 0))) = 0 := by
  rw [vlasovEntropy_conserved_of_isClassicalVlasovPoissonOn h ht, entropyRelError_self]

/-- Electric-field relative $L_2$ error $\mathcal{E}_E = \|\tilde{E} - E\|_2 / \|E\|_2$. -/
@[expose] noncomputable def electricFieldRelError {N : ℕ} (E_tilde E : Ed(N)) : ℝ :=
  relativeL2Error E_tilde E
/-- Definitional unfolding of `electricFieldRelError` via `relativeL2Error`. -/
theorem electricFieldRelError_def {N : ℕ} (E_tilde E : Ed(N)) :
    electricFieldRelError E_tilde E = relativeL2Error E_tilde E := by rfl
/-- Nonnegativity of `electricFieldRelError`. -/
theorem electricFieldRelError_nonneg {N : ℕ} (E_tilde E : Ed(N)) :
    0 ≤ electricFieldRelError E_tilde E := by
  rw [electricFieldRelError_def]; exact relativeL2Error_nonneg E_tilde E
/-- For $E \ne 0$, `electricFieldRelError` vanishes iff $\tilde{E} = E$. -/
theorem electricFieldRelError_eq_zero_iff {N : ℕ} {E_tilde E : Ed(N)} (hE : E ≠ 0) :
    electricFieldRelError E_tilde E = 0 ↔ E_tilde = E := by
  rw [electricFieldRelError_def]; exact relativeL2Error_eq_zero_iff hE

/-! ## Non-Vacuity Witness for 1D1V Velocity Moments -/

/-- Non-vacuity witness for velocity moments: a 1D1V Maxwellian electron distribution
$f_e(x, v) = \exp(-v^2 / 2) / \sqrt{2\pi}$ yields unit number density $\rho_e(x) = 1$ and a
strictly positive-definite $1 \times 1$ second velocity moment matrix $\mathbf{M}_e(x) = [1]$. -/
theorem exists_secondMomentMatrix_posDef_witness :
    ∃ (f_e : Ed(1) → Ed(1) → ℝ) (x : Ed(1)),
      speciesNumberDensity 1 1 f_e x = 1 ∧ (secondMomentMatrix 1 1 f_e x).PosDef := by
  let f_e : Ed(1) → Ed(1) → ℝ := fun _ v ↦ ProbabilityTheory.gaussianPDFReal 0 1 (v 0)
  let e : Ed(1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmeas_e : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have he_apply : ∀ v : Ed(1), e v = v 0 := fun _ ↦ rfl
  have hrho : speciesNumberDensity 1 1 f_e 0 = 1 := by
    rw [speciesNumberDensity_def]
    simp_rw [f_e, ← he_apply]
    rw [hmeas_e.integral_comp' (fun r : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 r)]
    exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hm00 : secondMomentMatrix 1 1 f_e 0 0 0 = 1 := by
    rw [secondMomentMatrix_apply]
    have heq : (fun v : Ed(1) ↦ v 0 * v 0 * f_e 0 v) =
        fun v : Ed(1) ↦ (e v - 0) ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 (e v) := by
      ext v; simp [f_e, he_apply, sq]
    rw [heq, hmeas_e.integral_comp'
      (fun r : ℝ ↦ (r - 0) ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 r)]
    have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
      ProbabilityTheory.integral_id_gaussianReal,
      ProbabilityTheory.integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
      at hvar
    simpa [smul_eq_mul, mul_comm] using hvar
  refine ⟨f_e, 0, hrho, ?_⟩
  have hherm : (secondMomentMatrix 1 1 f_e 0).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact secondMomentMatrix_isSymm 1 1 f_e 0
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun w hw ↦ ?_
  have hw0 : w 0 ≠ 0 := fun h ↦ hw (funext fun i ↦ by fin_cases i; exact h)
  simp only [star_trivial, dotProduct, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_one, Fin.isValue,
    hm00, one_mul]
  exact mul_self_pos.mpr hw0

end Papers.arxiv_2509_12220
