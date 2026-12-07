module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Chen, Giacomo Dimarco, Lorenzo
   Pareschi, "Structure and asymptotic preserving deep neural surrogates for uncertainty
   quantification in multiscale kinetic equations", arXiv:2506.10636 (v2),
   https://arxiv.org/abs/2506.10636. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
public import Papers.arxiv_2506_10636.MixedNorms
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Macroscopic Velocity Moments and Gaussian Moments of Local Maxwellians

Formalizes the macroscopic hydrodynamic velocity moments ($\rho, \rho u, u, E, T, p$), second- and
third-order velocity fluxes, kinetic-thermal energy and pressure identities, and exact 0th, 1st,
2nd, and 3rd Gaussian velocity moment integrals of the local Maxwellian `bgkLocalMaxwellian` from
Section 1 of Wei Chen, Giacomo Dimarco, and Lorenzo Pareschi, *Structure and asymptotic preserving
deep neural surrogates for uncertainty quantification in multiscale kinetic equations*
(`arXiv:2506.10636v2`).

## Main declarations

* `Papers.arxiv_2506_10636.kineticDensity`, `Papers.arxiv_2506_10636.kineticMomentum`,
  `Papers.arxiv_2506_10636.kineticBulkVelocity`, `Papers.arxiv_2506_10636.kineticTotalEnergy`,
  `Papers.arxiv_2506_10636.kineticTemperature`, `Papers.arxiv_2506_10636.kineticPressure`,
  `Papers.arxiv_2506_10636.kineticMomentumFlux`, `Papers.arxiv_2506_10636.kineticEnergyFlux`:
  macroscopic hydrodynamic moments and velocity fluxes of a distribution $f(v)$ on
  $\mathbb{R}^{d_v}$.
* `Papers.arxiv_2506_10636.kineticPressure_eq`, `Papers.arxiv_2506_10636.kineticTotalEnergy_eq`,
  `Papers.arxiv_2506_10636.kineticTemperature_eq_of_totalEnergy`: exact pressure identity
  $p = d_v^{-1} \int \lVert v - u \rVert^2 f \, dv$, kinetic-thermal decomposition
  $E = \rho(\lVert u \rVert^2 + d_v R T) / 2$, and temperature recovery from total energy.
* `Papers.arxiv_2506_10636.integral_bgkLocalMaxwellian`,
  `Papers.arxiv_2506_10636.integral_coord_mul_bgkLocalMaxwellian`,
  `Papers.arxiv_2506_10636.kineticMomentum_bgkLocalMaxwellian`,
  `Papers.arxiv_2506_10636.kineticBulkVelocity_bgkLocalMaxwellian`,
  `Papers.arxiv_2506_10636.integral_coord_coord_mul_bgkLocalMaxwellian`,
  `Papers.arxiv_2506_10636.integral_norm_sq_mul_bgkLocalMaxwellian`,
  `Papers.arxiv_2506_10636.integral_norm_sq_sub_mul_bgkLocalMaxwellian`,
  `Papers.arxiv_2506_10636.kineticTemperature_bgkLocalMaxwellian`,
  `Papers.arxiv_2506_10636.kineticTotalEnergy_bgkLocalMaxwellian`,
  `Papers.arxiv_2506_10636.kineticPressure_bgkLocalMaxwellian`,
  `Papers.arxiv_2506_10636.integral_coord_half_norm_sq_mul_bgkLocalMaxwellian`:
  exact 0th, 1st, 2nd, and 3rd Gaussian velocity moments and Euler fluxes of
  `bgkLocalMaxwellian`.

## Source correspondence

* `ex_article.tex`, eqs. `kinetic`, `eq:BGK`, `Euler` (lines 73–103, 119–130):
  `kineticDensity`, `kineticMomentum`, `kineticBulkVelocity`, `kineticTotalEnergy`,
  `kineticTemperature`, `kineticPressure`, `kineticMomentumFlux`, `kineticEnergyFlux`,
  `kineticPressure_eq`, `kineticTotalEnergy_eq`, `kineticTemperature_eq_of_totalEnergy`,
  `integral_bgkLocalMaxwellian` through `integral_coord_half_norm_sq_mul_bgkLocalMaxwellian`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace Papers.arxiv_2506_10636

section MacroscopicMoments

variable {d : ℕ}

/-- Macroscopic mass density $\rho = \int_{\mathbb{R}^{d_v}} f(v) \, dv$. -/
noncomputable def kineticDensity (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ v, f v

lemma kineticDensity_def :
    kineticDensity (d := d) = fun f ↦ ∫ v, f v := by rfl

@[simp]
lemma kineticDensity_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    kineticDensity f = ∫ v, f v := by rfl

/-- Macroscopic momentum vector $\rho u = \int_{\mathbb{R}^{d_v}} f(v) v \, dv$. -/
noncomputable def kineticMomentum (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ v, f v • v

lemma kineticMomentum_def :
    kineticMomentum (d := d) = fun f ↦ ∫ v, f v • v := by rfl

@[simp]
lemma kineticMomentum_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    kineticMomentum f = ∫ v, f v • v := by rfl

/-- Macroscopic bulk velocity $u = \rho^{-1} \int_{\mathbb{R}^{d_v}} f(v) v \, dv$. -/
noncomputable def kineticBulkVelocity (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (kineticDensity f)⁻¹ • kineticMomentum f

lemma kineticBulkVelocity_def :
    kineticBulkVelocity (d := d) = fun f ↦ (kineticDensity f)⁻¹ • kineticMomentum f := by rfl

@[simp]
lemma kineticBulkVelocity_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    kineticBulkVelocity f = (kineticDensity f)⁻¹ • kineticMomentum f := by rfl

/-- Macroscopic total energy
$E = \frac{1}{2} \int_{\mathbb{R}^{d_v}} \lVert v \rVert^2 f(v) \, dv$. -/
noncomputable def kineticTotalEnergy (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ v, ‖v‖ ^ 2 * f v

lemma kineticTotalEnergy_def :
    kineticTotalEnergy (d := d) = fun f ↦ (1 / 2 : ℝ) * ∫ v, ‖v‖ ^ 2 * f v := by rfl

@[simp]
lemma kineticTotalEnergy_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    kineticTotalEnergy f = (1 / 2 : ℝ) * ∫ v, ‖v‖ ^ 2 * f v := by rfl

/-- Macroscopic kinetic temperature
$T = (d_v R \rho)^{-1} \int_{\mathbb{R}^{d_v}} \lVert v - u \rVert^2 f(v) \, dv$. -/
noncomputable def kineticTemperature (R : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ((d : ℝ) * R * kineticDensity f)⁻¹ * ∫ v, ‖v - kineticBulkVelocity f‖ ^ 2 * f v

lemma kineticTemperature_def (R : ℝ) :
    kineticTemperature (d := d) R =
      fun f ↦ ((d : ℝ) * R * kineticDensity f)⁻¹ *
        ∫ v, ‖v - kineticBulkVelocity f‖ ^ 2 * f v := by rfl

@[simp]
lemma kineticTemperature_apply (R : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    kineticTemperature R f =
      ((d : ℝ) * R * kineticDensity f)⁻¹ *
        ∫ v, ‖v - kineticBulkVelocity f‖ ^ 2 * f v := by rfl

/-- Ideal-gas pressure $p = \rho R T$. -/
noncomputable def kineticPressure (R : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  kineticDensity f * R * kineticTemperature R f

lemma kineticPressure_def (R : ℝ) :
    kineticPressure (d := d) R = fun f ↦ kineticDensity f * R * kineticTemperature R f := by rfl

@[simp]
lemma kineticPressure_apply (R : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    kineticPressure R f = kineticDensity f * R * kineticTemperature R f := by rfl

/-- Second-order velocity momentum flux $\int_{\mathbb{R}^{d_v}} v_i v_j f(v) \, dv$. -/
noncomputable def kineticMomentumFlux (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (i j : Fin d) : ℝ :=
  ∫ v, v i * v j * f v

lemma kineticMomentumFlux_def :
    kineticMomentumFlux (d := d) = fun f i j ↦ ∫ v, v i * v j * f v := by rfl

@[simp]
lemma kineticMomentumFlux_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin d) :
    kineticMomentumFlux f i j = ∫ v, v i * v j * f v := by rfl

/-- Third-order kinetic energy flux
$\int_{\mathbb{R}^{d_v}} v_i \frac{1}{2} \lVert v \rVert^2 f(v) \, dv$. -/
noncomputable def kineticEnergyFlux (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin d) : ℝ :=
  ∫ v, v i * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * f v

lemma kineticEnergyFlux_def :
    kineticEnergyFlux (d := d) = fun f i ↦ ∫ v, v i * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * f v := by rfl

@[simp]
lemma kineticEnergyFlux_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) :
    kineticEnergyFlux f i = ∫ v, v i * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * f v := by rfl

private lemma integrable_finset_sum_fun {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (s : Finset ι) {μ : Measure α} {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_fun {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {μ : Measure α} {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- Vector-valued momentum integrability follows from coordinatewise integrability of
$v \mapsto v_i f(v)$. -/
lemma integrable_smul_of_integrable_coord_mul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hvf : ∀ i : Fin d, Integrable (fun v ↦ v i * f v)) :
    Integrable (fun v ↦ f v • v) := by
  have h_decomp : (fun v : EuclideanSpace ℝ (Fin d) ↦ f v • v) =
      fun v ↦ ∑ i : Fin d, (v i * f v) • EuclideanSpace.single i (1 : ℝ) := by
    ext v j
    rw [PiLp.smul_apply, smul_eq_mul]
    simp [EuclideanSpace.single, Pi.single_apply, mul_comm]
  rw [h_decomp]
  exact integrable_finset_sum_fun univ fun i _ ↦ (hvf i).smul_const _

/-- Coordinate projection of `kineticMomentum`: $(\int f(v) v \, dv)_i = \int v_i f(v) \, dv$. -/
theorem kineticMomentum_coord {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hvf : ∀ i : Fin d, Integrable (fun v ↦ v i * f v)) (i : Fin d) :
    kineticMomentum f i = ∫ v, v i * f v := by
  rw [kineticMomentum_apply]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have h_proj : L (∫ v, f v • v) = ∫ v, L (f v • v) :=
    (L.integral_comp_comm (integrable_smul_of_integrable_coord_mul hvf)).symm
  simpa [L, EuclideanSpace.proj, PiLp.smul_apply, mul_comm] using h_proj

/-- Coordinate projection of `kineticBulkVelocity`. -/
theorem kineticBulkVelocity_coord {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hvf : ∀ i : Fin d, Integrable (fun v ↦ v i * f v)) (i : Fin d) :
    kineticBulkVelocity f i = (kineticDensity f)⁻¹ * ∫ v, v i * f v := by
  rw [kineticBulkVelocity_apply, PiLp.smul_apply, smul_eq_mul, kineticMomentum_coord hvf i]

/-- Thermal kinetic energy integral decomposition around the bulk velocity $u$:
$\int \lVert v - u \rVert^2 f(v) \, dv = \int \lVert v \rVert^2 f(v) \, dv -
\rho \lVert u \rVert^2$. -/
theorem integral_norm_sq_sub_bulkVelocity_mul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f)
    (hvf : ∀ i : Fin d, Integrable (fun v ↦ v i * f v))
    (hv2f : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hρ : kineticDensity f ≠ 0) :
    ∫ v, ‖v - kineticBulkVelocity f‖ ^ 2 * f v =
      (∫ v, ‖v‖ ^ 2 * f v) - kineticDensity f * ‖kineticBulkVelocity f‖ ^ 2 := by
  set u := kineticBulkVelocity f
  have h_pt : (fun v ↦ ‖v - u‖ ^ 2 * f v) =
      fun v ↦ (‖v‖ ^ 2 * f v + ‖u‖ ^ 2 * f v) - ∑ i : Fin d, (2 * u i) * (v i * f v) := by
    ext v
    have h1 : ‖v - u‖ ^ 2 = ∑ i : Fin d, (v i - u i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have h2 : ‖v‖ ^ 2 = ∑ i : Fin d, v i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have h3 : ‖u‖ ^ 2 = ∑ i : Fin d, u i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [h1, h2, h3, sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  have h_sum_int : Integrable (fun v ↦ ∑ i : Fin d, (2 * u i) * (v i * f v)) :=
    integrable_finset_sum_fun univ fun i _ ↦ (hvf i).const_mul (2 * u i)
  have h_add_int : Integrable (fun v ↦ ‖v‖ ^ 2 * f v + ‖u‖ ^ 2 * f v) :=
    hv2f.add (hf.const_mul (‖u‖ ^ 2))
  have h_int1 : ∫ v, (‖v‖ ^ 2 * f v + ‖u‖ ^ 2 * f v) - ∑ i : Fin d, (2 * u i) * (v i * f v) =
      (∫ v, (‖v‖ ^ 2 * f v + ‖u‖ ^ 2 * f v)) -
        ∫ v, ∑ i : Fin d, (2 * u i) * (v i * f v) :=
    integral_sub h_add_int h_sum_int
  have h_int2 : ∫ v, (‖v‖ ^ 2 * f v + ‖u‖ ^ 2 * f v) =
      (∫ v, ‖v‖ ^ 2 * f v) + ∫ v, ‖u‖ ^ 2 * f v :=
    integral_add hv2f (hf.const_mul (‖u‖ ^ 2))
  rw [h_pt, h_int1, h_int2, integral_const_mul,
    integral_finset_sum_fun univ (fun i _ ↦ (hvf i).const_mul (2 * u i))]
  have h_cross : ∑ i : Fin d, (∫ v, (2 * u i) * (v i * f v)) =
      2 * (kineticDensity f * ‖u‖ ^ 2) := by
    have h_u_norm : ‖u‖ ^ 2 = ∑ i : Fin d, u i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [h_u_norm, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
    have hu_i : kineticDensity f * u i = ∫ v, v i * f v := by
      rw [kineticBulkVelocity_coord hvf i, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
    rw [← hu_i]
    ring
  rw [h_cross, kineticDensity_apply f]
  ring

/-- Pressure identity $p = d_v^{-1} \int_{\mathbb{R}^{d_v}} \lVert v - u \rVert^2 f(v) \, dv$
for $d_v \ge 1$, $R > 0$, and $\rho \ne 0$. -/
theorem kineticPressure_eq {R : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hd : 1 ≤ d) (hR : 0 < R) (hρ : kineticDensity f ≠ 0) :
    kineticPressure R f = (d : ℝ)⁻¹ * ∫ v, ‖v - kineticBulkVelocity f‖ ^ 2 * f v := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [kineticPressure_apply, kineticTemperature_apply]
  have hne : (d : ℝ) * R * kineticDensity f ≠ 0 :=
    mul_ne_zero (mul_ne_zero hd_pos.ne' hR.ne') hρ
  field_simp [hne, hd_pos.ne', hR.ne', hρ]

/-- Kinetic-thermal total energy identity
$E = \frac{1}{2} \rho (\lVert u \rVert^2 + d_v R T)$ (`ex_article.tex`, line 130). -/
theorem kineticTotalEnergy_eq {R : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hd : 1 ≤ d) (hR : 0 < R) (hρ : kineticDensity f ≠ 0)
    (hf : Integrable f)
    (hvf : ∀ i : Fin d, Integrable (fun v ↦ v i * f v))
    (hv2f : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) :
    kineticTotalEnergy f =
      (kineticDensity f * (‖kineticBulkVelocity f‖ ^ 2 + (d : ℝ) * R * kineticTemperature R f)) /
        2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hne : (d : ℝ) * R * kineticDensity f ≠ 0 :=
    mul_ne_zero (mul_ne_zero hd_pos.ne' hR.ne') hρ
  rw [kineticTotalEnergy_apply, kineticTemperature_apply,
    integral_norm_sq_sub_bulkVelocity_mul hf hvf hv2f hρ]
  field_simp [hne]
  ring

/-- Recovery of temperature $T$ from density $\rho \ne 0$, bulk velocity $u$, and total energy
$E = \rho(\lVert u \rVert^2 + d_v R T) / 2$. -/
theorem kineticTemperature_eq_of_totalEnergy {R T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hd : 1 ≤ d) (hR : 0 < R) (hρ : kineticDensity f ≠ 0)
    (hf : Integrable f)
    (hvf : ∀ i : Fin d, Integrable (fun v ↦ v i * f v))
    (hv2f : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hE : kineticTotalEnergy f =
      (kineticDensity f * (‖kineticBulkVelocity f‖ ^ 2 + (d : ℝ) * R * T)) / 2) :
    kineticTemperature R f = T := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h_eq := kineticTotalEnergy_eq hd hR hρ hf hvf hv2f
  rw [hE] at h_eq
  have hne : kineticDensity f * ((d : ℝ) * R) ≠ 0 :=
    mul_ne_zero hρ (mul_ne_zero hd_pos.ne' hR.ne')
  have h_lin : kineticDensity f * ((d : ℝ) * R) * kineticTemperature R f =
      kineticDensity f * ((d : ℝ) * R) * T := by linarith
  exact mul_left_cancel₀ hne h_lin

end MacroscopicMoments

section MaxwellianMoments

variable {d : ℕ}

/-- Thermal variance parameter $\langle R T, \dots \rangle \in \mathbb{R}_{\ge 0}$ of a local
Maxwellian with $R > 0$ and $T > 0$. -/
noncomputable def maxwellianVariance (R T : ℝ) (hR : 0 < R) (hT : 0 < T) : ℝ≥0 :=
  ⟨R * T, mul_nonneg hR.le hT.le⟩

lemma maxwellianVariance_def {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    maxwellianVariance R T hR hT = ⟨R * T, mul_nonneg hR.le hT.le⟩ := by rfl

@[simp]
lemma coe_maxwellianVariance {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ((maxwellianVariance R T hR hT : ℝ≥0) : ℝ) = R * T := by rfl

private lemma maxwellianVariance_ne_zero {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    maxwellianVariance R T hR hT ≠ 0 := by
  intro h
  have h0 : ((maxwellianVariance R T hR hT : ℝ≥0) : ℝ) = 0 := congr_arg NNReal.toReal h
  rw [coe_maxwellianVariance] at h0
  exact (mul_pos hR hT).ne' h0

/-- Pointwise factorization of `bgkLocalMaxwellian` into a product of 1D Gaussian densities
`ProbabilityTheory.gaussianPDFReal`. -/
theorem bgkLocalMaxwellian_eq_mul_prod_gaussianPDFReal {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    bgkLocalMaxwellian R ρ u T v =
      ρ * ∏ i : Fin d, ProbabilityTheory.gaussianPDFReal (u i)
        (maxwellianVariance R T hR hT) (v i) := by
  have hσ_pos : 0 < R * T := mul_pos hR hT
  have h2πσ_pos : 0 < 2 * Real.pi * (R * T) := by positivity
  simp only [bgkLocalMaxwellian_apply, ProbabilityTheory.gaussianPDFReal_def,
    coe_maxwellianVariance]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum]
  have h_norm : -‖v - u‖ ^ 2 / (2 * (R * T)) =
      ∑ i : Fin d, -(v i - u i) ^ 2 / (2 * (R * T)) := by
    have hsq : ‖v - u‖ ^ 2 = ∑ i : Fin d, (v i - u i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hsq, neg_div, sum_div, ← Finset.sum_neg_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have h_pref : (2 * Real.pi * (R * T)) ^ (-(d : ℝ) / 2) =
      ((Real.sqrt (2 * Real.pi * (R * T)))⁻¹) ^ d := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2πσ_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul h2πσ_pos.le]
    congr 1
    ring
  rw [h_norm, h_pref, mul_assoc]

private lemma integrable_gaussianPDFReal_mul_pow (μ : ℝ) {v0 : ℝ≥0} (hv0 : v0 ≠ 0) :
    ∀ k ≤ 3, Integrable (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal μ v0 x * x ^ k) volume := by
  have h3 : MemLp id (3 : ℝ≥0) (gaussianReal μ v0) := ProbabilityTheory.memLp_id_gaussianReal 3
  have hint3_g : Integrable (fun x : ℝ ↦ ‖x‖ ^ (3 : ℝ)) (gaussianReal μ v0) := by
    simpa using h3.integrable_norm_rpow (by norm_num) (by norm_num)
  have hint3_abs : Integrable (fun x : ℝ ↦ |x| ^ 3) (gaussianReal μ v0) := by
    simpa [Real.norm_eq_abs, Real.rpow_natCast] using hint3_g
  have hint3_v : Integrable (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal μ v0 x * |x| ^ 3)
      volume := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero μ hv0,
      integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF μ v0)
        (Filter.Eventually.of_forall fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)] at hint3_abs
    refine hint3_abs.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [ProbabilityTheory.toReal_gaussianPDF, mul_comm]
  have hint0_v : Integrable (ProbabilityTheory.gaussianPDFReal μ v0) volume :=
    ProbabilityTheory.integrable_gaussianPDFReal μ v0
  intro k hk
  refine (hint0_v.add hint3_v).mono'
    ((ProbabilityTheory.measurable_gaussianPDFReal μ v0).mul
      (measurable_id.pow_const k)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpdf_nn : 0 ≤ ProbabilityTheory.gaussianPDFReal μ v0 x :=
    ProbabilityTheory.gaussianPDFReal_nonneg μ v0 x
  have hnorm : ‖ProbabilityTheory.gaussianPDFReal μ v0 x * x ^ k‖ =
      ProbabilityTheory.gaussianPDFReal μ v0 x * |x ^ k| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf_nn]
  rw [hnorm]
  have h_pow_bound : |x ^ k| ≤ 1 + |x| ^ 3 := by
    rw [abs_pow]
    rcases le_or_gt |x| 1 with hx1 | hx1
    · have : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
      linarith [pow_nonneg (abs_nonneg x) 3]
    · have : |x| ^ k ≤ |x| ^ 3 := pow_le_pow_right₀ hx1.le hk
      linarith
  calc ProbabilityTheory.gaussianPDFReal μ v0 x * |x ^ k|
      ≤ ProbabilityTheory.gaussianPDFReal μ v0 x * (1 + |x| ^ 3) :=
        mul_le_mul_of_nonneg_left h_pow_bound hpdf_nn
    _ = ProbabilityTheory.gaussianPDFReal μ v0 x +
          ProbabilityTheory.gaussianPDFReal μ v0 x * |x| ^ 3 := by ring

private lemma integral_gaussianPDFReal_mul_id (μ : ℝ) {v0 : ℝ≥0} (hv0 : v0 ≠ 0) :
    ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal μ v0 x * x = μ := by
  have h := ProbabilityTheory.integral_gaussianReal_eq_integral_smul
    (μ := μ) (f := fun x : ℝ ↦ x) hv0
  simpa [smul_eq_mul, ProbabilityTheory.integral_id_gaussianReal] using h.symm

private lemma integral_gaussianPDFReal_mul_sub_sq (μ : ℝ) {v0 : ℝ≥0} (hv0 : v0 ≠ 0) :
    ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal μ v0 x * (x - μ) ^ 2 = (v0 : ℝ) := by
  have h := ProbabilityTheory.integral_gaussianReal_eq_integral_smul
    (μ := μ) (f := fun x : ℝ ↦ (x - μ) ^ 2) hv0
  have hvar : ProbabilityTheory.variance id (ProbabilityTheory.gaussianReal μ v0) = (v0 : ℝ) :=
    ProbabilityTheory.variance_fun_id_gaussianReal (μ := μ) (v := v0)
  rw [ProbabilityTheory.variance_eq_integral aemeasurable_id] at hvar
  simp only [id_eq, ProbabilityTheory.integral_id_gaussianReal] at hvar
  simpa [smul_eq_mul, hvar] using h.symm

private lemma integral_gaussianPDFReal_mul_sq (μ : ℝ) {v0 : ℝ≥0} (hv0 : v0 ≠ 0) :
    ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal μ v0 x * x ^ 2 = μ ^ 2 + (v0 : ℝ) := by
  have hi0 := integrable_gaussianPDFReal_mul_pow μ hv0 0 (by omega)
  have hi1 := integrable_gaussianPDFReal_mul_pow μ hv0 1 (by omega)
  have hi2 := integrable_gaussianPDFReal_mul_pow μ hv0 2 (by omega)
  simp only [pow_zero, mul_one, pow_one] at hi0 hi1
  have h_expand :
      (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal μ v0 x * (x - μ) ^ 2) =
        fun x ↦ (ProbabilityTheory.gaussianPDFReal μ v0 x * x ^ 2 -
          (2 * μ) * (ProbabilityTheory.gaussianPDFReal μ v0 x * x)) +
          (μ ^ 2) * ProbabilityTheory.gaussianPDFReal μ v0 x := by
    ext x; ring
  have h_int : ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal μ v0 x * (x - μ) ^ 2 =
      (∫ x, ProbabilityTheory.gaussianPDFReal μ v0 x * x ^ 2) -
        (2 * μ) * (∫ x, ProbabilityTheory.gaussianPDFReal μ v0 x * x) +
        (μ ^ 2) * (∫ x, ProbabilityTheory.gaussianPDFReal μ v0 x) := by
    have ha := integral_add (hi2.sub (hi1.const_mul (2 * μ))) (hi0.const_mul (μ ^ 2))
    have hb := integral_sub hi2 (hi1.const_mul (2 * μ))
    rw [h_expand]
    exact (ha.trans (congrArg (· + _) hb)).trans (by rw [integral_const_mul, integral_const_mul])
  rw [integral_gaussianPDFReal_mul_sub_sq μ hv0, integral_gaussianPDFReal_mul_id μ hv0,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one μ hv0] at h_int
  linarith

private lemma integral_gaussianPDFReal_mul_cube (μ : ℝ) {v0 : ℝ≥0} (hv0 : v0 ≠ 0) :
    ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal μ v0 x * x ^ 3 =
      μ * (μ ^ 2 + 3 * (v0 : ℝ)) := by
  have hi0 := integrable_gaussianPDFReal_mul_pow μ hv0 0 (by omega)
  have hi1 := integrable_gaussianPDFReal_mul_pow μ hv0 1 (by omega)
  have hi2 := integrable_gaussianPDFReal_mul_pow μ hv0 2 (by omega)
  have hi3 := integrable_gaussianPDFReal_mul_pow μ hv0 3 (by omega)
  simp only [pow_zero, mul_one, pow_one] at hi0 hi1
  have h_symm : ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal μ v0 x * (x - μ) ^ 3 = 0 := by
    have h_eq : (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal μ v0 x * (x - μ) ^ 3) =
        fun x ↦ ProbabilityTheory.gaussianPDFReal 0 v0 (x - μ) * (x - μ) ^ 3 := by
      ext x
      simp [ProbabilityTheory.gaussianPDFReal_def]
    rw [h_eq, integral_sub_right_eq_self
      (fun y : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 v0 y * y ^ 3) μ]
    have h_neg : ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 v0 (-y) * (-y) ^ 3 =
        ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 v0 y * y ^ 3 :=
      integral_neg_eq_self (fun y : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 v0 y * y ^ 3) volume
    have h_odd : (fun y : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 v0 (-y) * (-y) ^ 3) =
        fun y ↦ -(ProbabilityTheory.gaussianPDFReal 0 v0 y * y ^ 3) := by
      ext y
      simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero, neg_sq]
      ring
    rw [h_odd, integral_neg] at h_neg
    linarith
  have h_expand :
      (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal μ v0 x * (x - μ) ^ 3) =
        fun x ↦ ((ProbabilityTheory.gaussianPDFReal μ v0 x * x ^ 3 -
          (3 * μ) * (ProbabilityTheory.gaussianPDFReal μ v0 x * x ^ 2)) +
          (3 * μ ^ 2) * (ProbabilityTheory.gaussianPDFReal μ v0 x * x)) -
          (μ ^ 3) * ProbabilityTheory.gaussianPDFReal μ v0 x := by
    ext x; ring
  have h_int : ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal μ v0 x * (x - μ) ^ 3 =
      ((∫ x, ProbabilityTheory.gaussianPDFReal μ v0 x * x ^ 3) -
        (3 * μ) * (∫ x, ProbabilityTheory.gaussianPDFReal μ v0 x * x ^ 2)) +
        (3 * μ ^ 2) * (∫ x, ProbabilityTheory.gaussianPDFReal μ v0 x * x) -
        (μ ^ 3) * (∫ x, ProbabilityTheory.gaussianPDFReal μ v0 x) := by
    have h1 := integral_sub
      ((hi3.sub (hi2.const_mul (3 * μ))).add (hi1.const_mul (3 * μ ^ 2)))
      (hi0.const_mul (μ ^ 3))
    have h2 := integral_add (hi3.sub (hi2.const_mul (3 * μ))) (hi1.const_mul (3 * μ ^ 2))
    have h3 := integral_sub hi3 (hi2.const_mul (3 * μ))
    rw [h_expand]
    exact ((h1.trans (congrArg (· - _) (h2.trans (congrArg (· + _) h3)))).trans
      (by rw [integral_const_mul, integral_const_mul, integral_const_mul]))
  rw [h_symm, integral_gaussianPDFReal_mul_sq μ hv0, integral_gaussianPDFReal_mul_id μ hv0,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one μ hv0] at h_int
  linarith

private lemma integrable_prod_gaussianPDFReal_mul_deg {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin d)) (deg : Fin d → ℕ) (hdeg : ∀ k, deg k ≤ 3) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ∏ k : Fin d, ProbabilityTheory.gaussianPDFReal (u k)
        (maxwellianVariance R T hR hT) (v k) * (v k) ^ deg k) volume := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin d)
  have h_pi : Integrable (fun x : Fin d → ℝ ↦
      ∏ k : Fin d, ProbabilityTheory.gaussianPDFReal (u k)
        (maxwellianVariance R T hR hT) (x k) * (x k) ^ deg k) volume :=
    Integrable.fintype_prod fun k ↦
      integrable_gaussianPDFReal_mul_pow (u k) (maxwellianVariance_ne_zero hR hT) (deg k) (hdeg k)
  exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr h_pi

private lemma integral_prod_gaussianPDFReal_mul_deg {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin d)) (deg : Fin d → ℕ) :
    (∫ v : EuclideanSpace ℝ (Fin d),
      ∏ k : Fin d, ProbabilityTheory.gaussianPDFReal (u k)
        (maxwellianVariance R T hR hT) (v k) * (v k) ^ deg k) =
      ∏ k : Fin d, ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal (u k)
        (maxwellianVariance R T hR hT) x * x ^ deg k := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin d)
  have hcomp := hmp.integral_comp e.measurableEmbedding
    (fun x : Fin d → ℝ ↦ ∏ k : Fin d, ProbabilityTheory.gaussianPDFReal (u k)
      (maxwellianVariance R T hR hT) (x k) * (x k) ^ deg k)
  have hprod := MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun k (x : ℝ) ↦ ProbabilityTheory.gaussianPDFReal (u k)
      (maxwellianVariance R T hR hT) x * x ^ deg k)
  exact hcomp.trans hprod

private lemma prod_mul_pow_deg_eq {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (u v : EuclideanSpace ℝ (Fin d)) (deg : Fin d → ℕ) :
    (∏ k : Fin d, ProbabilityTheory.gaussianPDFReal (u k)
      (maxwellianVariance R T hR hT) (v k) * (v k) ^ deg k) =
    (∏ k : Fin d, ProbabilityTheory.gaussianPDFReal (u k)
      (maxwellianVariance R T hR hT) (v k)) * ∏ k : Fin d, (v k) ^ deg k :=
  prod_mul_distrib

private lemma integral_coord_pow_mul_bgkLocalMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) (m : ℕ) :
    (∫ v : EuclideanSpace ℝ (Fin d), (v i) ^ m * bgkLocalMaxwellian R ρ u T v) =
      ρ * ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal (u i)
        (maxwellianVariance R T hR hT) x * x ^ m := by
  let deg : Fin d → ℕ := fun k ↦ if k = i then m else 0
  have h_pt : (fun v : EuclideanSpace ℝ (Fin d) ↦ (v i) ^ m * bgkLocalMaxwellian R ρ u T v) =
      fun v ↦ ρ * ∏ k : Fin d, ProbabilityTheory.gaussianPDFReal (u k)
        (maxwellianVariance R T hR hT) (v k) * (v k) ^ deg k := by
    ext v
    rw [bgkLocalMaxwellian_eq_mul_prod_gaussianPDFReal hR hT,
      prod_mul_pow_deg_eq hR hT u v deg]
    have hpow : (∏ k : Fin d, (v k) ^ deg k) = (v i) ^ m := by
      rw [← mul_prod_erase univ _ (mem_univ i)]
      have hrest : ∏ k ∈ univ.erase i, (v k) ^ deg k = 1 :=
        prod_eq_one fun k hk ↦ by simp [deg, (mem_erase.mp hk).1]
      rw [hrest, mul_one]
      simp [deg]
    rw [hpow]
    ring
  rw [h_pt, integral_const_mul, integral_prod_gaussianPDFReal_mul_deg hR hT u deg]
  congr 1
  rw [← mul_prod_erase univ _ (mem_univ i)]
  have h_rest1 : ∏ k ∈ univ.erase i, ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal (u k)
      (maxwellianVariance R T hR hT) x * x ^ deg k = 1 := by
    refine prod_eq_one fun k hk ↦ ?_
    have hki : k ≠ i := (mem_erase.mp hk).1
    simp [deg, hki, ProbabilityTheory.integral_gaussianPDFReal_eq_one (u k)
      (maxwellianVariance_ne_zero hR hT)]
  rw [h_rest1, mul_one]
  simp [deg]

/-- Integrability of `bgkLocalMaxwellian R ρ u T` on $\mathbb{R}^{d_v}$ for $R > 0, T > 0$. -/
theorem integrable_bgkLocalMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (bgkLocalMaxwellian R ρ u T) volume := by
  have h_eq : bgkLocalMaxwellian R ρ u T =
      fun v ↦ ρ * ∏ k : Fin d, ProbabilityTheory.gaussianPDFReal (u k)
        (maxwellianVariance R T hR hT) (v k) * (v k) ^ (0 : ℕ) := by
    ext v
    rw [bgkLocalMaxwellian_eq_mul_prod_gaussianPDFReal hR hT]
    simp
  rw [h_eq]
  exact (integrable_prod_gaussianPDFReal_mul_deg hR hT u
    (fun _ ↦ 0) (fun _ ↦ by omega)).const_mul ρ

/-- Integrability of $v \mapsto v_i M[\rho, u, T](v)$ for $R > 0, T > 0$. -/
theorem integrable_coord_mul_bgkLocalMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    Integrable (fun v ↦ v i * bgkLocalMaxwellian R ρ u T v) volume := by
  let deg : Fin d → ℕ := fun k ↦ if k = i then 1 else 0
  have h_eq : (fun v ↦ v i * bgkLocalMaxwellian R ρ u T v) =
      fun v ↦ ρ * ∏ k : Fin d, ProbabilityTheory.gaussianPDFReal (u k)
        (maxwellianVariance R T hR hT) (v k) * (v k) ^ deg k := by
    ext v
    rw [bgkLocalMaxwellian_eq_mul_prod_gaussianPDFReal hR hT,
      prod_mul_pow_deg_eq hR hT u v deg]
    have hpow : (∏ k : Fin d, (v k) ^ deg k) = v i := by
      rw [← mul_prod_erase univ _ (mem_univ i)]
      have hrest : ∏ k ∈ univ.erase i, (v k) ^ deg k = 1 :=
        prod_eq_one fun k hk ↦ by simp [deg, (mem_erase.mp hk).1]
      rw [hrest, mul_one]
      simp [deg]
    rw [hpow]
    ring
  rw [h_eq]
  refine (integrable_prod_gaussianPDFReal_mul_deg hR hT u deg fun k ↦ ?_).const_mul ρ
  dsimp only [deg]; split_ifs <;> omega

/-- Integrability of $v \mapsto v_i v_j M[\rho, u, T](v)$ for $R > 0, T > 0$. -/
theorem integrable_coord_coord_mul_bgkLocalMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Integrable (fun v ↦ v i * v j * bgkLocalMaxwellian R ρ u T v) volume := by
  let deg : Fin d → ℕ := fun k ↦ (if k = i then 1 else 0) + (if k = j then 1 else 0)
  have h_eq : (fun v ↦ v i * v j * bgkLocalMaxwellian R ρ u T v) =
      fun v ↦ ρ * ∏ k : Fin d, ProbabilityTheory.gaussianPDFReal (u k)
        (maxwellianVariance R T hR hT) (v k) * (v k) ^ deg k := by
    ext v
    rw [bgkLocalMaxwellian_eq_mul_prod_gaussianPDFReal hR hT,
      prod_mul_pow_deg_eq hR hT u v deg]
    have hpow : (∏ k : Fin d, (v k) ^ deg k) = v i * v j := by
      have hsplit : (∏ k : Fin d, (v k) ^ deg k) =
          (∏ k : Fin d, (v k) ^ (if k = i then 1 else 0)) *
            ∏ k : Fin d, (v k) ^ (if k = j then 1 else 0) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun k _ ↦ by simp [deg, pow_add]
      have hi_prod : (∏ k : Fin d, (v k) ^ (if k = i then 1 else 0)) = v i := by
        rw [← mul_prod_erase univ _ (mem_univ i)]
        have hr : ∏ k ∈ univ.erase i, (v k) ^ (if k = i then 1 else 0) = 1 :=
          prod_eq_one fun k hk ↦ by simp [(mem_erase.mp hk).1]
        rw [hr, mul_one]; simp
      have hj_prod : (∏ k : Fin d, (v k) ^ (if k = j then 1 else 0)) = v j := by
        rw [← mul_prod_erase univ _ (mem_univ j)]
        have hr : ∏ k ∈ univ.erase j, (v k) ^ (if k = j then 1 else 0) = 1 :=
          prod_eq_one fun k hk ↦ by simp [(mem_erase.mp hk).1]
        rw [hr, mul_one]; simp
      rw [hsplit, hi_prod, hj_prod]
    rw [hpow]
    ring
  rw [h_eq]
  refine (integrable_prod_gaussianPDFReal_mul_deg hR hT u deg fun k ↦ ?_).const_mul ρ
  dsimp only [deg]; split_ifs <;> omega

/-- Integrability of $v \mapsto \lVert v \rVert^2 M[\rho, u, T](v)$ for $R > 0, T > 0$. -/
theorem integrable_norm_sq_mul_bgkLocalMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v ↦ ‖v‖ ^ 2 * bgkLocalMaxwellian R ρ u T v) volume := by
  have h_eq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2 * bgkLocalMaxwellian R ρ u T v) =
      fun v ↦ ∑ i : Fin d, v i * v i * bgkLocalMaxwellian R ρ u T v := by
    ext v
    have hsq : ‖v‖ ^ 2 = ∑ i : Fin d, v i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hsq, sum_mul]
    refine sum_congr rfl fun i _ ↦ by ring
  rw [h_eq]
  exact integrable_finset_sum_fun univ fun i _ ↦
    integrable_coord_coord_mul_bgkLocalMaxwellian hR hT ρ u i i

/-- Integrability of $v \mapsto v_i \lVert v \rVert^2 M[\rho, u, T](v)$ for $R > 0, T > 0$. -/
theorem integrable_coord_norm_sq_mul_bgkLocalMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    Integrable (fun v ↦ v i * ‖v‖ ^ 2 * bgkLocalMaxwellian R ρ u T v) volume := by
  have h_eq : (fun v : EuclideanSpace ℝ (Fin d) ↦ v i * ‖v‖ ^ 2 * bgkLocalMaxwellian R ρ u T v) =
      fun v ↦ ∑ j : Fin d, ρ * ∏ k : Fin d, ProbabilityTheory.gaussianPDFReal (u k)
        (maxwellianVariance R T hR hT) (v k) *
        (v k) ^ ((if k = i then 1 else 0) + (if k = j then 2 else 0)) := by
    ext v
    have hsq : ‖v‖ ^ 2 = ∑ j : Fin d, v j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hsq, mul_sum, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [bgkLocalMaxwellian_eq_mul_prod_gaussianPDFReal hR hT,
      prod_mul_pow_deg_eq hR hT u v]
    have hpow :
        (∏ k : Fin d, (v k) ^ ((if k = i then 1 else 0) + (if k = j then 2 else 0))) =
          v i * v j ^ 2 := by
      have hsplit :
          (∏ k : Fin d, (v k) ^ ((if k = i then 1 else 0) + (if k = j then 2 else 0))) =
          (∏ k : Fin d, (v k) ^ (if k = i then 1 else 0)) *
            ∏ k : Fin d, (v k) ^ (if k = j then 2 else 0) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun _ _ ↦ by simp [pow_add]
      have hi_prod : (∏ k : Fin d, (v k) ^ (if k = i then 1 else 0)) = v i := by
        rw [← mul_prod_erase univ _ (mem_univ i)]
        have hr : ∏ k ∈ univ.erase i, (v k) ^ (if k = i then 1 else 0) = 1 :=
          prod_eq_one fun k hk ↦ by simp [(mem_erase.mp hk).1]
        rw [hr, mul_one]; simp
      have hj_prod : (∏ k : Fin d, (v k) ^ (if k = j then 2 else 0)) = v j ^ 2 := by
        rw [← mul_prod_erase univ _ (mem_univ j)]
        have hr : ∏ k ∈ univ.erase j, (v k) ^ (if k = j then 2 else 0) = 1 :=
          prod_eq_one fun k hk ↦ by simp [(mem_erase.mp hk).1]
        rw [hr, mul_one]; simp
      rw [hsplit, hi_prod, hj_prod]
    rw [hpow]
    ring
  rw [h_eq]
  refine integrable_finset_sum_fun univ fun j _ ↦ ?_
  refine (integrable_prod_gaussianPDFReal_mul_deg hR hT u
    (fun k ↦ (if k = i then 1 else 0) + (if k = j then 2 else 0)) fun k ↦ ?_).const_mul ρ
  split_ifs <;> omega

/-- Zero-th moment (mass density) of the local Maxwellian:
$\int_{\mathbb{R}^{d_v}} M[\rho, u, T](v) \, dv = \rho$. -/
theorem integral_bgkLocalMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    kineticDensity (bgkLocalMaxwellian R ρ u T) = ρ := by
  rw [kineticDensity_apply]
  have h_eq : (fun v : EuclideanSpace ℝ (Fin d) ↦ bgkLocalMaxwellian R ρ u T v) =
      fun v ↦ ρ * ∏ k : Fin d, ProbabilityTheory.gaussianPDFReal (u k)
        (maxwellianVariance R T hR hT) (v k) * (v k) ^ (0 : ℕ) := by
    ext v
    rw [bgkLocalMaxwellian_eq_mul_prod_gaussianPDFReal hR hT]
    simp
  rw [h_eq, integral_const_mul, integral_prod_gaussianPDFReal_mul_deg hR hT u (fun _ ↦ 0)]
  have h1 : ∏ k : Fin d, ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal (u k)
      (maxwellianVariance R T hR hT) x * x ^ (0 : ℕ) = 1 :=
    prod_eq_one fun k _ ↦ by
      simp [ProbabilityTheory.integral_gaussianPDFReal_eq_one (u k)
        (maxwellianVariance_ne_zero hR hT)]
  rw [h1, mul_one]

/-- First coordinate moment of the local Maxwellian:
$\int_{\mathbb{R}^{d_v}} v_i M[\rho, u, T](v) \, dv = \rho u_i$. -/
theorem integral_coord_mul_bgkLocalMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∫ v : EuclideanSpace ℝ (Fin d), v i * bgkLocalMaxwellian R ρ u T v = ρ * u i := by
  have h1 := integral_coord_pow_mul_bgkLocalMaxwellian hR hT ρ u i 1
  simp only [pow_one] at h1
  rw [h1, integral_gaussianPDFReal_mul_id (u i) (maxwellianVariance_ne_zero hR hT)]

/-- Momentum vector of the local Maxwellian:
`kineticMomentum (bgkLocalMaxwellian R ρ u T) = ρ • u`. -/
theorem kineticMomentum_bgkLocalMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    kineticMomentum (bgkLocalMaxwellian R ρ u T) = ρ • u := by
  ext i
  rw [kineticMomentum_coord (integrable_coord_mul_bgkLocalMaxwellian hR hT ρ u) i,
    integral_coord_mul_bgkLocalMaxwellian hR hT ρ u i, PiLp.smul_apply, smul_eq_mul]

/-- Bulk velocity of the local Maxwellian for $\rho \ne 0$:
`kineticBulkVelocity (bgkLocalMaxwellian R ρ u T) = u`. -/
theorem kineticBulkVelocity_bgkLocalMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {ρ : ℝ} (hρ : ρ ≠ 0) (u : EuclideanSpace ℝ (Fin d)) :
    kineticBulkVelocity (bgkLocalMaxwellian R ρ u T) = u := by
  rw [kineticBulkVelocity_apply, integral_bgkLocalMaxwellian hR hT,
    kineticMomentum_bgkLocalMaxwellian hR hT, inv_smul_smul₀ hρ]

/-- Second-order velocity moment tensor (momentum flux $\rho u \otimes u + p I$) of the local
Maxwellian (`ex_article.tex`, line 125):
$\int_{\mathbb{R}^{d_v}} v_i v_j M[\rho, u, T](v) \, dv = \rho u_i u_j + \delta_{ij} \rho R T$. -/
theorem integral_coord_coord_mul_bgkLocalMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    kineticMomentumFlux (bgkLocalMaxwellian R ρ u T) i j =
      ρ * u i * u j + if i = j then ρ * R * T else 0 := by
  rw [kineticMomentumFlux_apply]
  by_cases hij : i = j
  · subst hij
    have h2 := integral_coord_pow_mul_bgkLocalMaxwellian hR hT ρ u i 2
    have h_sq : (fun v : EuclideanSpace ℝ (Fin d) ↦ v i * v i * bgkLocalMaxwellian R ρ u T v) =
        fun v ↦ (v i) ^ 2 * bgkLocalMaxwellian R ρ u T v := by ext v; ring
    rw [h_sq, h2, integral_gaussianPDFReal_mul_sq (u i) (maxwellianVariance_ne_zero hR hT),
      coe_maxwellianVariance]
    simp only [↓reduceIte]
    ring
  · simp only [hij, ↓reduceIte, add_zero]
    let deg : Fin d → ℕ := fun k ↦ if k = i then 1 else if k = j then 1 else 0
    have hji : j ≠ i := Ne.symm hij
    have h_eq : (fun v : EuclideanSpace ℝ (Fin d) ↦ v i * v j * bgkLocalMaxwellian R ρ u T v) =
        fun v ↦ ρ * ∏ k : Fin d, ProbabilityTheory.gaussianPDFReal (u k)
          (maxwellianVariance R T hR hT) (v k) * (v k) ^ deg k := by
      ext v
      rw [bgkLocalMaxwellian_eq_mul_prod_gaussianPDFReal hR hT,
        prod_mul_pow_deg_eq hR hT u v deg]
      have hpow : (∏ k : Fin d, (v k) ^ deg k) = v i * v j := by
        rw [← mul_prod_erase univ _ (mem_univ i),
          ← mul_prod_erase (univ.erase i) _ (mem_erase.mpr ⟨hji, mem_univ j⟩)]
        have hrest : ∏ k ∈ (univ.erase i).erase j, (v k) ^ deg k = 1 :=
          prod_eq_one fun k hk ↦ by
            have hkj : k ≠ j := (mem_erase.mp hk).1
            have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
            simp [deg, hki, hkj]
        rw [hrest, mul_one]
        simp [deg, hji]
      rw [hpow]
      ring
    rw [h_eq, integral_const_mul, integral_prod_gaussianPDFReal_mul_deg hR hT u deg,
      ← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase (univ.erase i) _ (mem_erase.mpr ⟨hji, mem_univ j⟩)]
    have h_rest1 : ∏ k ∈ (univ.erase i).erase j, ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal (u k)
        (maxwellianVariance R T hR hT) x * x ^ deg k = 1 := by
      refine prod_eq_one fun k hk ↦ ?_
      have hkj : k ≠ j := (mem_erase.mp hk).1
      have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
      simp [deg, hki, hkj, ProbabilityTheory.integral_gaussianPDFReal_eq_one (u k)
        (maxwellianVariance_ne_zero hR hT)]
    rw [h_rest1, mul_one]
    have hdeg_i : deg i = 1 := by simp [deg]
    have hdeg_j : deg j = 1 := by simp [deg, hji]
    rw [hdeg_i, hdeg_j]
    simp only [pow_one, integral_gaussianPDFReal_mul_id _ (maxwellianVariance_ne_zero hR hT)]
    ring

/-- Second radial moment of the local Maxwellian:
$\int_{\mathbb{R}^{d_v}} \lVert v \rVert^2 M[\rho, u, T](v) \, dv =
\rho (\lVert u \rVert^2 + d_v R T)$. -/
theorem integral_norm_sq_mul_bgkLocalMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ 2 * bgkLocalMaxwellian R ρ u T v =
      ρ * (‖u‖ ^ 2 + (d : ℝ) * R * T) := by
  have h_eq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2 * bgkLocalMaxwellian R ρ u T v) =
      fun v ↦ ∑ i : Fin d, v i * v i * bgkLocalMaxwellian R ρ u T v := by
    ext v
    have hsq : ‖v‖ ^ 2 = ∑ i : Fin d, v i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hsq, sum_mul]
    refine sum_congr rfl fun i _ ↦ by ring
  rw [h_eq, integral_finset_sum_fun univ (fun i _ ↦
    integrable_coord_coord_mul_bgkLocalMaxwellian hR hT ρ u i i)]
  have h_sum : ∑ i : Fin d, (∫ v, v i * v i * bgkLocalMaxwellian R ρ u T v) =
      ∑ i : Fin d, (ρ * u i * u i + ρ * R * T) := by
    refine sum_congr rfl fun i _ ↦ ?_
    simpa [kineticMomentumFlux_apply] using
      integral_coord_coord_mul_bgkLocalMaxwellian hR hT ρ u i i
  rw [h_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hu : ∑ i : Fin d, ρ * u i * u i = ρ * ‖u‖ ^ 2 := by
    have hsq : ‖u‖ ^ 2 = ∑ i : Fin d, u i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hsq, mul_sum]
    refine sum_congr rfl fun i _ ↦ by ring
  rw [hu]
  ring

/-- Centered thermal variance of the local Maxwellian:
$\int_{\mathbb{R}^{d_v}} \lVert v - u \rVert^2 M[\rho, u, T](v) \, dv = d_v R \rho T$. -/
theorem integral_norm_sq_sub_mul_bgkLocalMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ v : EuclideanSpace ℝ (Fin d), ‖v - u‖ ^ 2 * bgkLocalMaxwellian R ρ u T v =
      (d : ℝ) * R * ρ * T := by
  by_cases hρ : ρ = 0
  · subst hρ
    simp [bgkLocalMaxwellian_apply]
  · set M := bgkLocalMaxwellian R ρ u T
    have hu : kineticBulkVelocity M = u :=
      kineticBulkVelocity_bgkLocalMaxwellian hR hT hρ u
    have hρ_eq : kineticDensity M = ρ :=
      integral_bgkLocalMaxwellian hR hT ρ u
    have h_lhs :
        (∫ v : EuclideanSpace ℝ (Fin d), ‖v - u‖ ^ 2 * M v) =
          ∫ v : EuclideanSpace ℝ (Fin d), ‖v - kineticBulkVelocity M‖ ^ 2 * M v := by
      rw [hu]
    rw [h_lhs, integral_norm_sq_sub_bulkVelocity_mul
      (integrable_bgkLocalMaxwellian hR hT ρ u)
      (integrable_coord_mul_bgkLocalMaxwellian hR hT ρ u)
      (integrable_norm_sq_mul_bgkLocalMaxwellian hR hT ρ u) (by rw [hρ_eq]; exact hρ),
      hρ_eq, hu, integral_norm_sq_mul_bgkLocalMaxwellian hR hT ρ u]
    ring

/-- Temperature recovery for the local Maxwellian:
`kineticTemperature R (bgkLocalMaxwellian R ρ u T) = T` for $d_v \ge 1$ and $\rho \ne 0$. -/
theorem kineticTemperature_bgkLocalMaxwellian {R T : ℝ} (hd : 1 ≤ d) (hR : 0 < R) (hT : 0 < T)
    {ρ : ℝ} (hρ : ρ ≠ 0) (u : EuclideanSpace ℝ (Fin d)) :
    kineticTemperature R (bgkLocalMaxwellian R ρ u T) = T := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [kineticTemperature_apply, integral_bgkLocalMaxwellian hR hT,
    kineticBulkVelocity_bgkLocalMaxwellian hR hT hρ u,
    integral_norm_sq_sub_mul_bgkLocalMaxwellian hR hT ρ u]
  have hne : (d : ℝ) * R * ρ ≠ 0 := mul_ne_zero (mul_ne_zero hd_pos.ne' hR.ne') hρ
  field_simp [hne]

/-- Total energy of the local Maxwellian:
$E(M[\rho, u, T]) = \rho (\lVert u \rVert^2 + d_v R T) / 2$. -/
theorem kineticTotalEnergy_bgkLocalMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    kineticTotalEnergy (bgkLocalMaxwellian R ρ u T) =
      ρ * (‖u‖ ^ 2 + (d : ℝ) * R * T) / 2 := by
  rw [kineticTotalEnergy_apply, integral_norm_sq_mul_bgkLocalMaxwellian hR hT ρ u]
  ring

/-- Pressure of the local Maxwellian: $p(M[\rho, u, T]) = \rho R T$. -/
theorem kineticPressure_bgkLocalMaxwellian {R T : ℝ} (hd : 1 ≤ d) (hR : 0 < R) (hT : 0 < T)
    {ρ : ℝ} (hρ : ρ ≠ 0) (u : EuclideanSpace ℝ (Fin d)) :
    kineticPressure R (bgkLocalMaxwellian R ρ u T) = ρ * R * T := by
  rw [kineticPressure_apply, integral_bgkLocalMaxwellian hR hT,
    kineticTemperature_bgkLocalMaxwellian hd hR hT hρ u]

/-- Third-order kinetic energy flux $(E + p) u_i$ of the local Maxwellian
(`ex_article.tex`, line 126):
$\int_{\mathbb{R}^{d_v}} v_i \frac{1}{2} \lVert v \rVert^2 M[\rho, u, T](v) \, dv =
(\rho (\lVert u \rVert^2 + d_v R T) / 2 + \rho R T) u_i$. -/
theorem integral_coord_half_norm_sq_mul_bgkLocalMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    kineticEnergyFlux (bgkLocalMaxwellian R ρ u T) i =
      (ρ * (‖u‖ ^ 2 + (d : ℝ) * R * T) / 2 + ρ * R * T) * u i := by
  rw [kineticEnergyFlux_apply]
  have h_half :
      (fun v : EuclideanSpace ℝ (Fin d) ↦ v i * ((1 / 2 : ℝ) * ‖v‖ ^ 2) *
        bgkLocalMaxwellian R ρ u T v) =
      fun v ↦ (1 / 2 : ℝ) * (v i * ‖v‖ ^ 2 * bgkLocalMaxwellian R ρ u T v) := by
    ext v; ring
  rw [h_half, integral_const_mul]
  have h_split :
      (fun v : EuclideanSpace ℝ (Fin d) ↦ v i * ‖v‖ ^ 2 * bgkLocalMaxwellian R ρ u T v) =
      fun v ↦ ∑ j : Fin d, (if j = i then (v i) ^ 3 * bgkLocalMaxwellian R ρ u T v
        else v i * v j ^ 2 * bgkLocalMaxwellian R ρ u T v) := by
    ext v
    have hsq : ‖v‖ ^ 2 = ∑ j : Fin d, v j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hsq, mul_sum, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs with hji
    · subst hji; ring
    · ring
  have h_term_int : ∀ j : Fin d, Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      if j = i then (v i) ^ 3 * bgkLocalMaxwellian R ρ u T v
      else v i * v j ^ 2 * bgkLocalMaxwellian R ρ u T v) volume := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      let deg : Fin d → ℕ := fun k ↦ if k = j then 3 else 0
      have h_eq : (fun v : EuclideanSpace ℝ (Fin d) ↦ (v j) ^ 3 * bgkLocalMaxwellian R ρ u T v) =
          fun v ↦ ρ * ∏ k : Fin d, ProbabilityTheory.gaussianPDFReal (u k)
            (maxwellianVariance R T hR hT) (v k) * (v k) ^ deg k := by
        ext v
        rw [bgkLocalMaxwellian_eq_mul_prod_gaussianPDFReal hR hT,
          prod_mul_pow_deg_eq hR hT u v deg]
        have hpow : (∏ k : Fin d, (v k) ^ deg k) = (v j) ^ 3 := by
          rw [← mul_prod_erase univ _ (mem_univ j)]
          have hr : ∏ k ∈ univ.erase j, (v k) ^ deg k = 1 :=
            prod_eq_one fun k hk ↦ by simp [deg, (mem_erase.mp hk).1]
          rw [hr, mul_one]; simp [deg]
        rw [hpow]; ring
      rw [h_eq]
      refine (integrable_prod_gaussianPDFReal_mul_deg hR hT u deg fun k ↦ ?_).const_mul ρ
      dsimp only [deg]; split_ifs <;> omega
    · simp only [hji, ↓reduceIte]
      let deg : Fin d → ℕ := fun k ↦ if k = i then 1 else if k = j then 2 else 0
      have h_eq : (fun v : EuclideanSpace ℝ (Fin d) ↦
          v i * v j ^ 2 * bgkLocalMaxwellian R ρ u T v) =
          fun v ↦ ρ * ∏ k : Fin d, ProbabilityTheory.gaussianPDFReal (u k)
            (maxwellianVariance R T hR hT) (v k) * (v k) ^ deg k := by
        ext v
        rw [bgkLocalMaxwellian_eq_mul_prod_gaussianPDFReal hR hT,
          prod_mul_pow_deg_eq hR hT u v deg]
        have hpow : (∏ k : Fin d, (v k) ^ deg k) = v i * v j ^ 2 := by
          rw [← mul_prod_erase univ _ (mem_univ i),
            ← mul_prod_erase (univ.erase i) _ (mem_erase.mpr ⟨hji, mem_univ j⟩)]
          have hr : ∏ k ∈ (univ.erase i).erase j, (v k) ^ deg k = 1 :=
            prod_eq_one fun k hk ↦ by
              have hkj : k ≠ j := (mem_erase.mp hk).1
              have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
              simp [deg, hki, hkj]
          rw [hr, mul_one]; simp [deg, hji]
        rw [hpow]; ring
      rw [h_eq]
      refine (integrable_prod_gaussianPDFReal_mul_deg hR hT u deg fun k ↦ ?_).const_mul ρ
      dsimp only [deg]; split_ifs <;> omega
  have h_term_val : ∀ j : Fin d, (∫ v : EuclideanSpace ℝ (Fin d),
      if j = i then (v i) ^ 3 * bgkLocalMaxwellian R ρ u T v
      else v i * v j ^ 2 * bgkLocalMaxwellian R ρ u T v) =
      ρ * u i * (u j ^ 2 + R * T) + if j = i then 2 * ρ * R * T * u i else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      rw [integral_coord_pow_mul_bgkLocalMaxwellian hR hT ρ u j 3,
        integral_gaussianPDFReal_mul_cube (u j) (maxwellianVariance_ne_zero hR hT),
        coe_maxwellianVariance]
      ring
    · simp only [hji, ↓reduceIte, add_zero]
      let deg : Fin d → ℕ := fun k ↦ if k = i then 1 else if k = j then 2 else 0
      have h_eq : (fun v : EuclideanSpace ℝ (Fin d) ↦
          v i * v j ^ 2 * bgkLocalMaxwellian R ρ u T v) =
          fun v ↦ ρ * ∏ k : Fin d, ProbabilityTheory.gaussianPDFReal (u k)
            (maxwellianVariance R T hR hT) (v k) * (v k) ^ deg k := by
        ext v
        rw [bgkLocalMaxwellian_eq_mul_prod_gaussianPDFReal hR hT,
          prod_mul_pow_deg_eq hR hT u v deg]
        have hpow : (∏ k : Fin d, (v k) ^ deg k) = v i * v j ^ 2 := by
          rw [← mul_prod_erase univ _ (mem_univ i),
            ← mul_prod_erase (univ.erase i) _ (mem_erase.mpr ⟨hji, mem_univ j⟩)]
          have hr : ∏ k ∈ (univ.erase i).erase j, (v k) ^ deg k = 1 :=
            prod_eq_one fun k hk ↦ by
              have hkj : k ≠ j := (mem_erase.mp hk).1
              have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
              simp [deg, hki, hkj]
          rw [hr, mul_one]; simp [deg, hji]
        rw [hpow]; ring
      rw [h_eq, integral_const_mul, integral_prod_gaussianPDFReal_mul_deg hR hT u deg,
        ← mul_prod_erase univ _ (mem_univ i),
        ← mul_prod_erase (univ.erase i) _ (mem_erase.mpr ⟨hji, mem_univ j⟩)]
      have h_rest1 : ∏ k ∈ (univ.erase i).erase j, ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal (u k)
          (maxwellianVariance R T hR hT) x * x ^ deg k = 1 := by
        refine prod_eq_one fun k hk ↦ ?_
        have hkj : k ≠ j := (mem_erase.mp hk).1
        have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
        simp [deg, hki, hkj, ProbabilityTheory.integral_gaussianPDFReal_eq_one (u k)
          (maxwellianVariance_ne_zero hR hT)]
      rw [h_rest1, mul_one]
      have hdeg_i : deg i = 1 := by simp [deg]
      have hdeg_j : deg j = 2 := by simp [deg, hji]
      rw [hdeg_i, hdeg_j]
      simp only [pow_one, integral_gaussianPDFReal_mul_id _ (maxwellianVariance_ne_zero hR hT),
        integral_gaussianPDFReal_mul_sq _ (maxwellianVariance_ne_zero hR hT),
        coe_maxwellianVariance]
      ring
  rw [h_split, integral_finset_sum_fun univ (fun j _ ↦ h_term_int j)]
  simp_rw [h_term_val]
  rw [sum_add_distrib, sum_ite_eq' univ i]
  simp only [mem_univ, ↓reduceIte]
  have h_sum_j : ∑ j : Fin d, ρ * u i * (u j ^ 2 + R * T) =
      ρ * u i * (‖u‖ ^ 2 + (d : ℝ) * R * T) := by
    have hsq : ‖u‖ ^ 2 = ∑ j : Fin d, u j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsq]
    ring
  rw [h_sum_j]
  ring

end MaxwellianMoments

end Papers.arxiv_2506_10636
