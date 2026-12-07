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
public import Papers.arxiv_2506_10636.MaxwellianMoments

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Collisional Conservation Laws, Euler Equilibrium Limit, and $H$-Theorem

Formalizes collisional mass, momentum, and energy conservation for the BGK and Boltzmann operators,
time-invariance of $(\rho, u, T)$ and $M[f]$ along spatially homogeneous BGK solutions, the
kinetic moment system Eq. (1.4) (`moment`), its compressible Euler equilibrium closure Eq. (1.6)
(`Euler`), and Boltzmann/BGK $H$-theorem entropy dissipation Eq. (1.5) (`eq:H`) from Sections 1, 4,
and 5 of Wei Chen, Giacomo Dimarco, and Lorenzo Pareschi, *Structure and asymptotic preserving deep
neural surrogates for uncertainty quantification in multiscale kinetic equations*
(`arXiv:2506.10636v2`).

## Main declarations

* `Papers.arxiv_2506_10636.integral_bgkCollisionOperator_eq_zero`,
  `Papers.arxiv_2506_10636.integral_coord_mul_bgkCollisionOperator_eq_zero`,
  `Papers.arxiv_2506_10636.integral_half_norm_sq_mul_bgkCollisionOperator_eq_zero`,
  `Papers.arxiv_2506_10636.homogeneous_bgk_moments_constant`:
  collisional invariants of `bgkCollisionOperator` and time-invariance of $(\rho, u, T)$ and
  $M[f]$ along spatially homogeneous BGK solutions.
* `Papers.arxiv_2506_10636.integral_boltzmannCollisionOp_mass_eq_zero`,
  `Papers.arxiv_2506_10636.integral_coord_mul_boltzmannCollisionOp_eq_zero`,
  `Papers.arxiv_2506_10636.integral_half_norm_sq_mul_boltzmannCollisionOp_eq_zero`:
  mass, momentum, and energy conservation for `MeasureTheory.boltzmannCollisionOp`.
* `Papers.arxiv_2506_10636.kinetic_moment_conservation_law`,
  `Papers.arxiv_2506_10636.euler_of_localMaxwellian_moment_eq`:
  general macroscopic moment conservation equations Eq. (1.4) (`moment`) and exact compressible
  Euler system Eq. (1.6) (`Euler`) at local Maxwellian equilibrium for arbitrary spatial-to-velocity
  embeddings `proj : Fin dx ↪ Fin dv`.
* `Papers.arxiv_2506_10636.integral_bgkCollisionOperator_mul_log_nonpos`,
  `Papers.arxiv_2506_10636.boltzmannEntropyFunctional_bgk_nonincreasing`,
  `Papers.arxiv_2506_10636.boltzmannEntropyFunctional_boltzmann_nonincreasing`:
  BGK and Boltzmann $H$-theorems and monotone entropy dissipation $\partial_t H(f) \le 0$.

## Source correspondence

* `ex_article.tex`, eqs. `kinetic`, `eq:coll`, `eq:BGK`, `moment`, `Euler`
  (lines 73–110, 119–130, 769–773):
  `integral_bgkCollisionOperator_eq_zero` through
  `integral_half_norm_sq_mul_bgkCollisionOperator_eq_zero`,
  `integral_boltzmannCollisionOp_mass_eq_zero` through
  `integral_half_norm_sq_mul_boltzmannCollisionOp_eq_zero`, `kinetic_moment_conservation_law`,
  `euler_of_localMaxwellian_moment_eq`.
* `ex_article.tex`, eq. `eq:H` (lines 111–116) and Section 5.1 (lines 1036–1038):
  `integral_bgkCollisionOperator_mul_log_nonpos`, `hasDerivAt_boltzmannEntropyFunctional`,
  `boltzmannEntropyFunctional_bgk_nonincreasing`,
  `boltzmannEntropyFunctional_boltzmann_nonincreasing`.
* `ex_article.tex`, Section 4.2.1, eq. `hkinetic` (lines 567–574):
  `hasDerivAt_kineticDensity_homogeneous_bgk`,
  `hasDerivAt_kineticMomentum_coord_homogeneous_bgk`,
  `hasDerivAt_kineticTotalEnergy_homogeneous_bgk`, `homogeneous_bgk_moments_constant`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace Papers.arxiv_2506_10636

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

section ConservationLaws

variable {d : ℕ}

/-- Collisional mass conservation for the BGK operator:
$\int_{\mathbb{R}^{d_v}} Q_{\mathrm{BGK}}(f)(v) \, dv = 0$ when $M = M[f]$. -/
theorem integral_bgkCollisionOperator_eq_zero {R μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : 0 < R) (hT : 0 < kineticTemperature R f)
    (hf : Integrable f) :
    ∫ v, bgkCollisionOperator μ
      (bgkLocalMaxwellian R (kineticDensity f) (kineticBulkVelocity f) (kineticTemperature R f))
      f v = 0 := by
  set M := bgkLocalMaxwellian R (kineticDensity f) (kineticBulkVelocity f) (kineticTemperature R f)
  simp_rw [bgkCollisionOperator_apply]
  rw [integral_const_mul, integral_sub (integrable_bgkLocalMaxwellian hR hT _ _) hf,
    ← kineticDensity_apply M, integral_bgkLocalMaxwellian hR hT, ← kineticDensity_apply f,
    sub_self, mul_zero]

/-- Collisional momentum conservation for the BGK operator:
$\int_{\mathbb{R}^{d_v}} v_i Q_{\mathrm{BGK}}(f)(v) \, dv = 0$ when $M = M[f]$. -/
theorem integral_coord_mul_bgkCollisionOperator_eq_zero {R μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : 0 < R) (hρ : kineticDensity f ≠ 0) (hT : 0 < kineticTemperature R f)
    (hvf : ∀ i : Fin d, Integrable (fun v ↦ v i * f v)) (i : Fin d) :
    ∫ v, v i * bgkCollisionOperator μ
      (bgkLocalMaxwellian R (kineticDensity f) (kineticBulkVelocity f) (kineticTemperature R f))
      f v = 0 := by
  set M := bgkLocalMaxwellian R (kineticDensity f) (kineticBulkVelocity f) (kineticTemperature R f)
  have h_eq : (fun v ↦ v i * bgkCollisionOperator μ M f v) =
      fun v ↦ μ * (v i * M v - v i * f v) := by
    ext v; simp only [bgkCollisionOperator_apply]; ring
  rw [h_eq, integral_const_mul,
    integral_sub (integrable_coord_mul_bgkLocalMaxwellian hR hT _ _ i) (hvf i),
    integral_coord_mul_bgkLocalMaxwellian hR hT _ _ i,
    kineticBulkVelocity_coord hvf i, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul,
    sub_self, mul_zero]

/-- Collisional total energy conservation for the BGK operator:
$\int_{\mathbb{R}^{d_v}} \frac{1}{2} \lVert v \rVert^2 Q_{\mathrm{BGK}}(f)(v) \, dv = 0$
when $M = M[f]$. -/
theorem integral_half_norm_sq_mul_bgkCollisionOperator_eq_zero {R μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hd : 1 ≤ d) (hR : 0 < R) (hρ : kineticDensity f ≠ 0) (hT : 0 < kineticTemperature R f)
    (hf : Integrable f)
    (hvf : ∀ i : Fin d, Integrable (fun v ↦ v i * f v))
    (hv2f : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) :
    ∫ v, ((1 / 2 : ℝ) * ‖v‖ ^ 2) * bgkCollisionOperator μ
      (bgkLocalMaxwellian R (kineticDensity f) (kineticBulkVelocity f) (kineticTemperature R f))
      f v = 0 := by
  set M := bgkLocalMaxwellian R (kineticDensity f) (kineticBulkVelocity f) (kineticTemperature R f)
  have h_eq : (fun v ↦ ((1 / 2 : ℝ) * ‖v‖ ^ 2) * bgkCollisionOperator μ M f v) =
      fun v ↦ ((1 / 2 : ℝ) * μ) * (‖v‖ ^ 2 * M v - ‖v‖ ^ 2 * f v) := by
    ext v; simp only [bgkCollisionOperator_apply]; ring
  rw [h_eq, integral_const_mul,
    integral_sub (integrable_norm_sq_mul_bgkLocalMaxwellian hR hT _ _) hv2f,
    integral_norm_sq_mul_bgkLocalMaxwellian hR hT _ _]
  have hE := kineticTotalEnergy_eq hd hR hρ hf hvf hv2f
  rw [kineticTotalEnergy_apply] at hE
  have h_int_v2 : ∫ v, ‖v‖ ^ 2 * f v =
      kineticDensity f * (‖kineticBulkVelocity f‖ ^ 2 + (d : ℝ) * R * kineticTemperature R f) := by
    linarith
  rw [h_int_v2, sub_self, mul_zero]

/-- Time-derivative conservation of mass density along a spatially homogeneous BGK solution
$\partial_t f = (\mu / \varepsilon)(M[f] - f)$ (`ex_article.tex`, eq. `hkinetic`, lines 569–573). -/
theorem hasDerivAt_kineticDensity_homogeneous_bgk {R μ ε t₀ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set ℝ} {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : s ∈ nhds t₀) (hR : 0 < R) (hT : 0 < kineticTemperature R (f t₀))
    (hF_meas : ∀ᶠ t in nhds t₀, AEStronglyMeasurable (f t) volume)
    (hF_int : Integrable (f t₀) volume)
    (hF'_meas : AEStronglyMeasurable
      (fun v ↦ bgkCollisionOperator (μ / ε)
        (bgkLocalMaxwellian R (kineticDensity (f t₀)) (kineticBulkVelocity (f t₀))
          (kineticTemperature R (f t₀)))
        (f t₀) v) volume)
    (h_bound : ∀ᵐ v ∂volume, ∀ t ∈ s,
      ‖bgkCollisionOperator (μ / ε)
        (bgkLocalMaxwellian R (kineticDensity (f t)) (kineticBulkVelocity (f t))
          (kineticTemperature R (f t)))
        (f t) v‖ ≤ bound v)
    (bound_int : Integrable bound volume)
    (h_diff : ∀ᵐ v ∂volume, ∀ t ∈ s,
      HasDerivAt (fun τ ↦ f τ v)
        (bgkCollisionOperator (μ / ε)
          (bgkLocalMaxwellian R (kineticDensity (f t)) (kineticBulkVelocity (f t))
            (kineticTemperature R (f t)))
          (f t) v) t) :
    HasDerivAt (fun τ ↦ kineticDensity (f τ)) 0 t₀ := by
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound bound_int h_diff).2
  rw [integral_bgkCollisionOperator_eq_zero hR hT hF_int] at hd
  simpa [kineticDensity_def] using hd

/-- Time-derivative conservation of each momentum component along a spatially homogeneous BGK
solution $\partial_t f = (\mu / \varepsilon)(M[f] - f)$ (`ex_article.tex`, line 573). -/
theorem hasDerivAt_kineticMomentum_coord_homogeneous_bgk {R μ ε t₀ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set ℝ} {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : s ∈ nhds t₀) (hR : 0 < R) (hρ : kineticDensity (f t₀) ≠ 0)
    (hT : 0 < kineticTemperature R (f t₀))
    (hvf_all : ∀ t, ∀ j : Fin d, Integrable (fun v ↦ v j * f t v) volume)
    (i : Fin d)
    (hF_meas : ∀ᶠ t in nhds t₀, AEStronglyMeasurable (fun v ↦ v i * f t v) volume)
    (hF'_meas : AEStronglyMeasurable
      (fun v ↦ v i * bgkCollisionOperator (μ / ε)
        (bgkLocalMaxwellian R (kineticDensity (f t₀)) (kineticBulkVelocity (f t₀))
          (kineticTemperature R (f t₀)))
        (f t₀) v) volume)
    (h_bound : ∀ᵐ v ∂volume, ∀ t ∈ s,
      ‖v i * bgkCollisionOperator (μ / ε)
        (bgkLocalMaxwellian R (kineticDensity (f t)) (kineticBulkVelocity (f t))
          (kineticTemperature R (f t)))
        (f t) v‖ ≤ bound v)
    (bound_int : Integrable bound volume)
    (h_diff : ∀ᵐ v ∂volume, ∀ t ∈ s,
      HasDerivAt (fun τ ↦ f τ v)
        (bgkCollisionOperator (μ / ε)
          (bgkLocalMaxwellian R (kineticDensity (f t)) (kineticBulkVelocity (f t))
            (kineticTemperature R (f t)))
          (f t) v) t) :
    HasDerivAt (fun τ ↦ kineticMomentum (f τ) i) 0 t₀ := by
  have h_diff_i : ∀ᵐ v ∂volume, ∀ t ∈ s,
      HasDerivAt (fun τ ↦ v i * f τ v)
        (v i * bgkCollisionOperator (μ / ε)
          (bgkLocalMaxwellian R (kineticDensity (f t)) (kineticBulkVelocity (f t))
            (kineticTemperature R (f t)))
          (f t) v) t := by
    filter_upwards [h_diff] with v hv t ht
    exact (hv t ht).const_mul (v i)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas (hvf_all t₀ i) hF'_meas
    h_bound bound_int h_diff_i).2
  rw [integral_coord_mul_bgkCollisionOperator_eq_zero hR hρ hT (hvf_all t₀) i] at hd
  have h_fn : (fun τ ↦ kineticMomentum (f τ) i) = fun τ ↦ ∫ v, v i * f τ v :=
    funext fun τ ↦ kineticMomentum_coord (hvf_all τ) i
  rw [h_fn]
  exact hd

/-- Time-derivative conservation of total energy along a spatially homogeneous BGK solution
$\partial_t f = (\mu / \varepsilon)(M[f] - f)$ (`ex_article.tex`, line 573). -/
theorem hasDerivAt_kineticTotalEnergy_homogeneous_bgk {R μ ε t₀ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set ℝ} {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : s ∈ nhds t₀) (hd_dim : 1 ≤ d) (hR : 0 < R) (hρ : kineticDensity (f t₀) ≠ 0)
    (hT : 0 < kineticTemperature R (f t₀))
    (hf : Integrable (f t₀) volume)
    (hvf : ∀ j : Fin d, Integrable (fun v ↦ v j * f t₀ v) volume)
    (hv2f : Integrable (fun v ↦ ‖v‖ ^ 2 * f t₀ v) volume)
    (hF_meas : ∀ᶠ t in nhds t₀,
      AEStronglyMeasurable (fun v ↦ ((1 / 2 : ℝ) * ‖v‖ ^ 2) * f t v) volume)
    (hF'_meas : AEStronglyMeasurable
      (fun v ↦ ((1 / 2 : ℝ) * ‖v‖ ^ 2) * bgkCollisionOperator (μ / ε)
        (bgkLocalMaxwellian R (kineticDensity (f t₀)) (kineticBulkVelocity (f t₀))
          (kineticTemperature R (f t₀)))
        (f t₀) v) volume)
    (h_bound : ∀ᵐ v ∂volume, ∀ t ∈ s,
      ‖((1 / 2 : ℝ) * ‖v‖ ^ 2) * bgkCollisionOperator (μ / ε)
        (bgkLocalMaxwellian R (kineticDensity (f t)) (kineticBulkVelocity (f t))
          (kineticTemperature R (f t)))
        (f t) v‖ ≤ bound v)
    (bound_int : Integrable bound volume)
    (h_diff : ∀ᵐ v ∂volume, ∀ t ∈ s,
      HasDerivAt (fun τ ↦ f τ v)
        (bgkCollisionOperator (μ / ε)
          (bgkLocalMaxwellian R (kineticDensity (f t)) (kineticBulkVelocity (f t))
            (kineticTemperature R (f t)))
          (f t) v) t) :
    HasDerivAt (fun τ ↦ kineticTotalEnergy (f τ)) 0 t₀ := by
  have h_diff_e : ∀ᵐ v ∂volume, ∀ t ∈ s,
      HasDerivAt (fun τ ↦ ((1 / 2 : ℝ) * ‖v‖ ^ 2) * f τ v)
        (((1 / 2 : ℝ) * ‖v‖ ^ 2) * bgkCollisionOperator (μ / ε)
          (bgkLocalMaxwellian R (kineticDensity (f t)) (kineticBulkVelocity (f t))
            (kineticTemperature R (f t)))
          (f t) v) t := by
    filter_upwards [h_diff] with v hv t ht
    exact (hv t ht).const_mul ((1 / 2 : ℝ) * ‖v‖ ^ 2)
  have hF0_int : Integrable (fun v ↦ ((1 / 2 : ℝ) * ‖v‖ ^ 2) * f t₀ v) volume := by
    simpa [mul_assoc] using hv2f.const_mul (1 / 2 : ℝ)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF0_int hF'_meas
    h_bound bound_int h_diff_e).2
  rw [integral_half_norm_sq_mul_bgkCollisionOperator_eq_zero hd_dim hR hρ hT hf hvf hv2f] at hd
  have h_fn : (fun τ ↦ kineticTotalEnergy (f τ)) =
      fun τ ↦ ∫ v, ((1 / 2 : ℝ) * ‖v‖ ^ 2) * f τ v := by
    ext τ
    simp only [kineticTotalEnergy_apply, ← integral_const_mul, mul_assoc]
  rw [h_fn]
  exact hd

/-- Time-invariance of $(\rho, u, T)$ and the equilibrium Maxwellian $M[f]$ on any open
preconnected time interval $s \subseteq \mathbb{R}$ (`ex_article.tex`, line 573). -/
theorem homogeneous_bgk_moments_constant {R : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hd_dim : 1 ≤ d) (hR : 0 < R)
    (h_int : ∀ t ∈ s, Integrable (f t) volume ∧
      (∀ i : Fin d, Integrable (fun v ↦ v i * f t v) volume) ∧
      Integrable (fun v ↦ ‖v‖ ^ 2 * f t v) volume)
    (hρ_ne : ∀ t ∈ s, kineticDensity (f t) ≠ 0)
    (hd_ρ : ∀ t ∈ s, HasDerivAt (fun τ ↦ kineticDensity (f τ)) 0 t)
    (hd_m : ∀ t ∈ s, ∀ i : Fin d, HasDerivAt (fun τ ↦ kineticMomentum (f τ) i) 0 t)
    (hd_E : ∀ t ∈ s, HasDerivAt (fun τ ↦ kineticTotalEnergy (f τ)) 0 t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    kineticDensity (f t) = kineticDensity (f t₀) ∧
      kineticBulkVelocity (f t) = kineticBulkVelocity (f t₀) ∧
      kineticTemperature R (f t) = kineticTemperature R (f t₀) ∧
      bgkLocalMaxwellian R (kineticDensity (f t)) (kineticBulkVelocity (f t))
        (kineticTemperature R (f t)) =
      bgkLocalMaxwellian R (kineticDensity (f t₀)) (kineticBulkVelocity (f t₀))
        (kineticTemperature R (f t₀)) := by
  have hρ_eq : kineticDensity (f t) = kineticDensity (f t₀) :=
    hs_open.is_const_of_deriv_eq_zero hs_conn
      (fun τ hτ ↦ (hd_ρ τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ (hd_ρ τ hτ).deriv) ht ht₀
  have hm_eq : kineticMomentum (f t) = kineticMomentum (f t₀) := by
    ext i
    exact hs_open.is_const_of_deriv_eq_zero hs_conn
      (fun τ hτ ↦ (hd_m τ hτ i).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ (hd_m τ hτ i).deriv) ht ht₀
  have hu_eq : kineticBulkVelocity (f t) = kineticBulkVelocity (f t₀) := by
    simp only [kineticBulkVelocity_apply, hρ_eq, hm_eq]
  have hE_eq : kineticTotalEnergy (f t) = kineticTotalEnergy (f t₀) :=
    hs_open.is_const_of_deriv_eq_zero hs_conn
      (fun τ hτ ↦ (hd_E τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ (hd_E τ hτ).deriv) ht ht₀
  obtain ⟨hf_t, hvf_t, hv2f_t⟩ := h_int t ht
  obtain ⟨hf_0, hvf_0, hv2f_0⟩ := h_int t₀ ht₀
  have hE_0 := kineticTotalEnergy_eq hd_dim hR (hρ_ne t₀ ht₀) hf_0 hvf_0 hv2f_0
  rw [← hE_eq, ← hρ_eq, ← hu_eq] at hE_0
  have hT_eq : kineticTemperature R (f t) = kineticTemperature R (f t₀) :=
    kineticTemperature_eq_of_totalEnergy hd_dim hR (hρ_ne t ht) hf_t hvf_t hv2f_t hE_0
  refine ⟨hρ_eq, hu_eq, hT_eq, ?_⟩
  rw [hρ_eq, hu_eq, hT_eq]

/-- Collisional mass conservation for the full Boltzmann collision operator
(`ex_article.tex`, eqs. `eq:coll`, `moment`, lines 79–86, 104–110):
$\int_{\mathbb{R}^{d_v}} Q(f, f)(v) \, dv = 0$. -/
theorem integral_boltzmannCollisionOp_mass_eq_zero
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : MeasureTheory.IsBoltzmannCollisionKernel B)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (hGain : Integrable (MeasureTheory.boltzmannGainIntegrand B f (fun _ ↦ (1 : ℝ)))
      ((volume.prod volume).prod (MeasureTheory.sphereSurfaceMeasure d)))
    (hLoss : Integrable (MeasureTheory.boltzmannLossIntegrand B f (fun _ ↦ (1 : ℝ)))
      ((volume.prod volume).prod (MeasureTheory.sphereSurfaceMeasure d))) :
    ∫ v, MeasureTheory.boltzmannCollisionOp B f v = 0 := by
  simpa using MeasureTheory.integral_boltzmannCollisionOp_mul_const hB hf 1 hGain hLoss

/-- Collisional momentum conservation for the full Boltzmann collision operator:
$\int_{\mathbb{R}^{d_v}} v_i Q(f, f)(v) \, dv = 0$. -/
theorem integral_coord_mul_boltzmannCollisionOp_eq_zero
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : MeasureTheory.IsBoltzmannCollisionKernel B)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (i : Fin d)
    (hGain : Integrable (MeasureTheory.boltzmannGainIntegrand B f (fun v ↦ v i))
      ((volume.prod volume).prod (MeasureTheory.sphereSurfaceMeasure d)))
    (hLoss : Integrable (MeasureTheory.boltzmannLossIntegrand B f (fun v ↦ v i))
      ((volume.prod volume).prod (MeasureTheory.sphereSurfaceMeasure d))) :
    ∫ v, v i * MeasureTheory.boltzmannCollisionOp B f v = 0 := by
  have h := MeasureTheory.integral_boltzmannCollisionOp_mul_coord hB hf i hGain hLoss
  simpa [mul_comm] using h

/-- Collisional total energy conservation for the full Boltzmann collision operator:
$\int_{\mathbb{R}^{d_v}} \frac{1}{2} \lVert v \rVert^2 Q(f, f)(v) \, dv = 0$. -/
theorem integral_half_norm_sq_mul_boltzmannCollisionOp_eq_zero
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : MeasureTheory.IsBoltzmannCollisionKernel B)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (hGain : Integrable (MeasureTheory.boltzmannGainIntegrand B f (fun v ↦ ‖v‖ ^ 2))
      ((volume.prod volume).prod (MeasureTheory.sphereSurfaceMeasure d)))
    (hLoss : Integrable (MeasureTheory.boltzmannLossIntegrand B f (fun v ↦ ‖v‖ ^ 2))
      ((volume.prod volume).prod (MeasureTheory.sphereSurfaceMeasure d))) :
    ∫ v, ((1 / 2 : ℝ) * ‖v‖ ^ 2) * MeasureTheory.boltzmannCollisionOp B f v = 0 := by
  have h_eq : (fun v ↦ ((1 / 2 : ℝ) * ‖v‖ ^ 2) * MeasureTheory.boltzmannCollisionOp B f v) =
      fun v ↦ (1 / 2 : ℝ) * (MeasureTheory.boltzmannCollisionOp B f v * ‖v‖ ^ 2) := by
    ext v; ring
  rw [h_eq, integral_const_mul,
    MeasureTheory.integral_boltzmannCollisionOp_mul_norm_sq hB hf hGain hLoss, mul_zero]

/-- Macroscopic moment conservation law Eq. (1.4) (`moment`, `ex_article.tex`, lines 105–108,
769–773): if $f(t, x, v)$ satisfies the kinetic transport-collision equation
$\partial_t f + \sum_{k : \mathrm{Fin}\, d_x} v_{\mathrm{proj}(k)} \partial_{x_k} f =
\varepsilon^{-1} Q(t, x, v)$ along an embedding `proj : Fin dx ↪ Fin dv`, and $Q$ annihilates
a test weight $\varphi(v)$, then
$\partial_t \int f \varphi \, dv + \sum_{k : \mathrm{Fin}\, d_x} \partial_{x_k}
\int v_{\mathrm{proj}(k)} f \varphi \, dv = 0$. -/
theorem kinetic_moment_conservation_law {dx dv : ℕ} (proj : Fin dx ↪ Fin dv)
    {ε t : ℝ} {x : EuclideanSpace ℝ (Fin dx)}
    {f dt_f : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dv) → ℝ}
    {dx_f : Fin dx → ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dv) → ℝ}
    {Q : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dv) → ℝ}
    {φ : EuclideanSpace ℝ (Fin dv) → ℝ}
    {dt_M : ℝ} {dx_F : Fin dx → ℝ}
    (h_pde : ∀ v : EuclideanSpace ℝ (Fin dv),
      dt_f t x v + ∑ k : Fin dx, v (proj k) * dx_f k t x v = ε⁻¹ * Q t x v)
    (h_dt_comm : HasDerivAt (fun τ ↦ ∫ v, φ v * f τ x v)
      (∫ v, φ v * dt_f t x v) t)
    (h_dx_comm : ∀ k : Fin dx,
      HasDerivAt
        (fun h : ℝ ↦
          ∫ v, v (proj k) * φ v * f t (x + h • EuclideanSpace.single k (1 : ℝ)) v)
        (∫ v, v (proj k) * φ v * dx_f k t x v) 0)
    (h_dt_eq : deriv (fun τ ↦ ∫ v, φ v * f τ x v) t = dt_M)
    (h_dx_eq : ∀ k : Fin dx,
      deriv (fun h : ℝ ↦
        ∫ v, v (proj k) * φ v * f t (x + h • EuclideanSpace.single k (1 : ℝ)) v) 0 =
        dx_F k)
    (h_int_dt : Integrable (fun v ↦ φ v * dt_f t x v))
    (h_int_dx : ∀ k : Fin dx, Integrable (fun v ↦ v (proj k) * φ v * dx_f k t x v))
    (h_coll_inv : ∫ v, φ v * Q t x v = 0) :
    dt_M + ∑ k : Fin dx, dx_F k = 0 := by
  have h_sum_int :
      (∑ k : Fin dx, ∫ v, v (proj k) * φ v * dx_f k t x v) =
        ∫ v, ∑ k : Fin dx, v (proj k) * φ v * dx_f k t x v :=
    (integral_finset_sum_fun univ (fun k _ ↦ h_int_dx k)).symm
  have h_combine :
      (∫ v, φ v * dt_f t x v) + ∑ k : Fin dx, ∫ v, v (proj k) * φ v * dx_f k t x v =
        ∫ v, ε⁻¹ * (φ v * Q t x v) := by
    rw [h_sum_int, ← integral_add h_int_dt (integrable_finset_sum_fun univ fun k _ ↦ h_int_dx k)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    have h1 := congr_arg (fun z ↦ φ v * z) (h_pde v)
    dsimp only at h1
    calc φ v * dt_f t x v + ∑ k : Fin dx, v (proj k) * φ v * dx_f k t x v
        = φ v * (dt_f t x v + ∑ k : Fin dx, v (proj k) * dx_f k t x v) := by
          rw [mul_add, mul_sum]
          congr 1
          refine sum_congr rfl fun k _ ↦ by ring
      _ = φ v * (ε⁻¹ * Q t x v) := h1
      _ = ε⁻¹ * (φ v * Q t x v) := by ring
  have h_dx_deriv : ∀ k : Fin dx,
      deriv (fun h : ℝ ↦
        ∫ v, v (proj k) * φ v * f t (x + h • EuclideanSpace.single k (1 : ℝ)) v) 0 =
        ∫ v, v (proj k) * φ v * dx_f k t x v :=
    fun k ↦ (h_dx_comm k).deriv
  rw [← h_dt_eq, (h_dt_comm).deriv]
  simp_rw [← h_dx_eq, h_dx_deriv]
  rw [h_combine, integral_const_mul, h_coll_inv, mul_zero]

/-- Compressible Euler system Eq. (1.6) (`Euler`, `ex_article.tex`, lines 119–130) derived
unconditionally from the kinetic moment system Eq. (1.4) (`moment`) evaluated at the local
Maxwellian equilibrium $f(t, x, v) = M[\rho(t, x), u(t, x), T(t, x)](v)$ with $R > 0$ and
$T(t, x) > 0$, where $p = \rho R T$ and $E = \rho (\lVert u \rVert^2 + d_v R T) / 2$. -/
theorem euler_of_localMaxwellian_moment_eq {dx dv : ℕ} (proj : Fin dx ↪ Fin dv)
    {R t : ℝ} {x : EuclideanSpace ℝ (Fin dx)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dv)}
    {T : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ}
    (hR : 0 < R) (hT : ∀ τ y, 0 < T τ y)
    (h_mass_moment :
      deriv (fun τ ↦ ∫ v, (1 : ℝ) * bgkLocalMaxwellian R (ρ τ x) (u τ x) (T τ x) v) t +
        ∑ k : Fin dx, deriv (fun h : ℝ ↦
          ∫ v, v (proj k) * (1 : ℝ) *
            bgkLocalMaxwellian R (ρ t (x + h • EuclideanSpace.single k (1 : ℝ)))
              (u t (x + h • EuclideanSpace.single k (1 : ℝ)))
              (T t (x + h • EuclideanSpace.single k (1 : ℝ))) v) 0 = 0)
    (h_mom_moment : ∀ j : Fin dv,
      deriv (fun τ ↦ ∫ v, v j * bgkLocalMaxwellian R (ρ τ x) (u τ x) (T τ x) v) t +
        ∑ k : Fin dx, deriv (fun h : ℝ ↦
          ∫ v, v (proj k) * v j *
            bgkLocalMaxwellian R (ρ t (x + h • EuclideanSpace.single k (1 : ℝ)))
              (u t (x + h • EuclideanSpace.single k (1 : ℝ)))
              (T t (x + h • EuclideanSpace.single k (1 : ℝ))) v) 0 = 0)
    (h_energy_moment :
      deriv (fun τ ↦ ∫ v, ((1 / 2 : ℝ) * ‖v‖ ^ 2) *
        bgkLocalMaxwellian R (ρ τ x) (u τ x) (T τ x) v) t +
        ∑ k : Fin dx, deriv (fun h : ℝ ↦
          ∫ v, v (proj k) * ((1 / 2 : ℝ) * ‖v‖ ^ 2) *
            bgkLocalMaxwellian R (ρ t (x + h • EuclideanSpace.single k (1 : ℝ)))
              (u t (x + h • EuclideanSpace.single k (1 : ℝ)))
              (T t (x + h • EuclideanSpace.single k (1 : ℝ))) v) 0 = 0) :
    let p := fun τ y ↦ ρ τ y * R * T τ y
    let E := fun τ y ↦ ρ τ y * (‖u τ y‖ ^ 2 + (dv : ℝ) * R * T τ y) / 2
    (deriv (fun τ ↦ ρ τ x) t +
      ∑ k : Fin dx, deriv (fun h : ℝ ↦ ρ t (x + h • EuclideanSpace.single k (1 : ℝ)) *
        u t (x + h • EuclideanSpace.single k (1 : ℝ)) (proj k)) 0 = 0) ∧
    (∀ j : Fin dv,
      deriv (fun τ ↦ ρ τ x * u τ x j) t +
        ∑ k : Fin dx, deriv (fun h : ℝ ↦
          ρ t (x + h • EuclideanSpace.single k (1 : ℝ)) *
            u t (x + h • EuclideanSpace.single k (1 : ℝ)) (proj k) *
            u t (x + h • EuclideanSpace.single k (1 : ℝ)) j +
            if proj k = j then p t (x + h • EuclideanSpace.single k (1 : ℝ)) else 0) 0 = 0) ∧
    (deriv (fun τ ↦ E τ x) t +
      ∑ k : Fin dx, deriv (fun h : ℝ ↦
        (E t (x + h • EuclideanSpace.single k (1 : ℝ)) +
          p t (x + h • EuclideanSpace.single k (1 : ℝ))) *
          u t (x + h • EuclideanSpace.single k (1 : ℝ)) (proj k)) 0 = 0) := by
  dsimp only
  have h0_id : ∀ τ y,
      (∫ v, (1 : ℝ) * bgkLocalMaxwellian R (ρ τ y) (u τ y) (T τ y) v) = ρ τ y := by
    intro τ y
    simpa [one_mul, kineticDensity_apply] using
      integral_bgkLocalMaxwellian hR (hT τ y) (ρ τ y) (u τ y)
  have h1_id : ∀ τ y (j : Fin dv),
      (∫ v, v j * bgkLocalMaxwellian R (ρ τ y) (u τ y) (T τ y) v) = ρ τ y * u τ y j :=
    fun τ y j ↦ integral_coord_mul_bgkLocalMaxwellian hR (hT τ y) (ρ τ y) (u τ y) j
  have h1_one_id : ∀ τ y (k : Fin dx),
      (∫ v, v (proj k) * (1 : ℝ) * bgkLocalMaxwellian R (ρ τ y) (u τ y) (T τ y) v) =
        ρ τ y * u τ y (proj k) := by
    intro τ y k
    simpa [mul_one] using h1_id τ y (proj k)
  have h2_id : ∀ τ y (k : Fin dx) (j : Fin dv),
      (∫ v, v (proj k) * v j * bgkLocalMaxwellian R (ρ τ y) (u τ y) (T τ y) v) =
        ρ τ y * u τ y (proj k) * u τ y j + if proj k = j then ρ τ y * R * T τ y else 0 := by
    intro τ y k j
    simpa [kineticMomentumFlux_apply] using
      integral_coord_coord_mul_bgkLocalMaxwellian hR (hT τ y) (ρ τ y) (u τ y) (proj k) j
  have hE_id : ∀ τ y,
      (∫ v, ((1 / 2 : ℝ) * ‖v‖ ^ 2) * bgkLocalMaxwellian R (ρ τ y) (u τ y) (T τ y) v) =
        ρ τ y * (‖u τ y‖ ^ 2 + (dv : ℝ) * R * T τ y) / 2 := by
    intro τ y
    have h := kineticTotalEnergy_bgkLocalMaxwellian hR (hT τ y) (ρ τ y) (u τ y)
    rw [kineticTotalEnergy_apply, ← integral_const_mul] at h
    simpa [mul_assoc] using h
  have h3_id : ∀ τ y (k : Fin dx),
      (∫ v, v (proj k) * ((1 / 2 : ℝ) * ‖v‖ ^ 2) *
        bgkLocalMaxwellian R (ρ τ y) (u τ y) (T τ y) v) =
        (ρ τ y * (‖u τ y‖ ^ 2 + (dv : ℝ) * R * T τ y) / 2 + ρ τ y * R * T τ y) *
          u τ y (proj k) := by
    intro τ y k
    simpa [kineticEnergyFlux_apply] using
      integral_coord_half_norm_sq_mul_bgkLocalMaxwellian hR (hT τ y) (ρ τ y) (u τ y) (proj k)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [h0_id, h1_one_id] using h_mass_moment
  · intro j
    simpa only [h1_id, h2_id] using h_mom_moment j
  · simpa only [hE_id, h3_id] using h_energy_moment

end ConservationLaws

section HTheorem

variable {d : ℕ}

/-- Pointwise monotonicity inequality for the logarithm: for $a, b > 0$,
$(b - a)(\log a - \log b) \le 0$. -/
theorem sub_mul_log_sub_nonpos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) * (Real.log a - Real.log b) ≤ 0 := by
  rcases le_or_gt a b with hab | hba
  · have h1 : 0 ≤ b - a := sub_nonneg.mpr hab
    have h2 : Real.log a - Real.log b ≤ 0 := sub_nonpos.mpr (Real.log_le_log ha hab)
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  · have h1 : b - a ≤ 0 := sub_nonpos.mpr hba.le
    have h2 : 0 ≤ Real.log a - Real.log b := sub_nonneg.mpr (Real.log_le_log hb hba.le)
    exact mul_nonpos_of_nonpos_of_nonneg h1 h2

/-- Logarithm of the local Maxwellian as an affine combination of the collision invariants
$(1, v, \lVert v \rVert^2)$:
$\log M[\rho, u, T](v) = \log(\rho (2\pi R T)^{-d_v/2}) - \lVert v - u \rVert^2 / (2 R T)$. -/
theorem log_bgkLocalMaxwellian_eq {R ρ T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (u v : EuclideanSpace ℝ (Fin d)) :
    Real.log (bgkLocalMaxwellian R ρ u T v) =
      Real.log (ρ * (2 * Real.pi * (R * T)) ^ (-(d : ℝ) / 2)) -
        ‖v - u‖ ^ 2 / (2 * (R * T)) := by
  have h2πRT : 0 < 2 * Real.pi * (R * T) := by positivity
  have hpref : 0 < ρ * (2 * Real.pi * (R * T)) ^ (-(d : ℝ) / 2) :=
    mul_pos hρ (Real.rpow_pos_of_pos h2πRT _)
  rw [bgkLocalMaxwellian_apply, Real.log_mul hpref.ne' (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- Orthogonality of $M[f] - f$ to $\log M[f]$ via conservation of mass and thermal energy:
$\int_{\mathbb{R}^{d_v}} (M[f](v) - f(v)) \log M[f](v) \, dv = 0$. -/
theorem integral_sub_mul_log_bgkLocalMaxwellian_eq_zero {R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : 0 < R) (hρ : 0 < kineticDensity f) (hT : 0 < kineticTemperature R f)
    (hf : Integrable f)
    (hvf : ∀ i : Fin d, Integrable (fun v ↦ v i * f v))
    (hv2f : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) :
    let M := bgkLocalMaxwellian R (kineticDensity f) (kineticBulkVelocity f)
      (kineticTemperature R f)
    ∫ v, (M v - f v) * Real.log (M v) = 0 := by
  intro M
  set ρ := kineticDensity f
  set u := kineticBulkVelocity f
  set T := kineticTemperature R f
  set c₀ := Real.log (ρ * (2 * Real.pi * (R * T)) ^ (-(d : ℝ) / 2))
  set α := (2 * (R * T))⁻¹
  have hM_int : Integrable M := integrable_bgkLocalMaxwellian hR hT ρ u
  have h_sub_v2_f : Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v) := by
    have h_eq : (fun v ↦ ‖v - u‖ ^ 2 * f v) =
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
    rw [h_eq]
    exact (hv2f.add (hf.const_mul (‖u‖ ^ 2))).sub
      (integrable_finset_sum_fun univ fun i _ ↦ (hvf i).const_mul (2 * u i))
  have h_sub_v2_M : Integrable (fun v ↦ ‖v - u‖ ^ 2 * M v) := by
    have h_norm : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v - u‖ ^ 2 * M v) =
        fun v ↦ ∑ i : Fin d, (v i - u i) ^ 2 * M v := by
      ext v
      have h1 : ‖v - u‖ ^ 2 = ∑ i : Fin d, (v i - u i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [h1, sum_mul]
    rw [h_norm]
    refine integrable_finset_sum_fun univ fun i _ ↦ ?_
    have h_eq : (fun v : EuclideanSpace ℝ (Fin d) ↦ (v i - u i) ^ 2 * M v) =
        fun v ↦ (v i * v i * M v - (2 * u i) * (v i * M v)) + u i ^ 2 * M v := by
      ext v; ring
    have h_i : Integrable
        (fun v ↦ (v i * v i * M v - (2 * u i) * (v i * M v)) + u i ^ 2 * M v) :=
      ((integrable_coord_coord_mul_bgkLocalMaxwellian hR hT ρ u i i).sub
        ((integrable_coord_mul_bgkLocalMaxwellian hR hT ρ u i).const_mul (2 * u i))).add
        (hM_int.const_mul (u i ^ 2))
    rw [h_eq]
    exact h_i
  have h_pt : (fun v ↦ (M v - f v) * Real.log (M v)) =
      fun v ↦ c₀ * (M v - f v) - α * (‖v - u‖ ^ 2 * M v - ‖v - u‖ ^ 2 * f v) := by
    ext v
    rw [log_bgkLocalMaxwellian_eq hR hρ hT u v]
    dsimp only [c₀, α]
    ring
  have h1_int : Integrable (fun v ↦ c₀ * (M v - f v)) := (hM_int.sub hf).const_mul c₀
  have h2_int : Integrable (fun v ↦ α * (‖v - u‖ ^ 2 * M v - ‖v - u‖ ^ 2 * f v)) :=
    (h_sub_v2_M.sub h_sub_v2_f).const_mul α
  rw [h_pt, integral_sub h1_int h2_int, integral_const_mul, integral_const_mul,
    integral_sub hM_int hf, integral_sub h_sub_v2_M h_sub_v2_f,
    ← kineticDensity_apply M, integral_bgkLocalMaxwellian hR hT ρ u,
    integral_norm_sq_sub_mul_bgkLocalMaxwellian hR hT ρ u]
  have hd_ne : (d : ℝ) ≠ 0 := by
    intro hd0
    have hT0 : T = 0 := by simp [T, kineticTemperature_apply, hd0]
    linarith
  have h_thermal_f : ∫ v, ‖v - u‖ ^ 2 * f v = (d : ℝ) * R * ρ * T := by
    have hT_def : T = ((d : ℝ) * R * ρ)⁻¹ * ∫ v, ‖v - u‖ ^ 2 * f v :=
      kineticTemperature_apply R f
    have hne : (d : ℝ) * R * ρ ≠ 0 := mul_ne_zero (mul_ne_zero hd_ne hR.ne') hρ.ne'
    calc ∫ v, ‖v - u‖ ^ 2 * f v
        = ((d : ℝ) * R * ρ) * (((d : ℝ) * R * ρ)⁻¹ * ∫ v, ‖v - u‖ ^ 2 * f v) := by
          rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      _ = ((d : ℝ) * R * ρ) * T := by rw [← hT_def]
      _ = (d : ℝ) * R * ρ * T := by ring
  rw [h_thermal_f, ← kineticDensity_apply f]
  change c₀ * (ρ - ρ) - α * ((d : ℝ) * R * ρ * T - (d : ℝ) * R * ρ * T) = 0
  ring

/-- BGK $H$-theorem entropy dissipation inequality (`ex_article.tex`, eq. `eq:H`,
lines 111–116): for $\mu \ge 0$ and strictly positive $f > 0$,
$\int_{\mathbb{R}^{d_v}} Q_{\mathrm{BGK}}(f)(v) \log f(v) \, dv \le 0$. -/
theorem integral_bgkCollisionOperator_mul_log_nonpos {R μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : 0 ≤ μ) (hR : 0 < R) (hρ : 0 < kineticDensity f) (hT : 0 < kineticTemperature R f)
    (hf_pos : ∀ v, 0 < f v)
    (hf : Integrable f)
    (hvf : ∀ i : Fin d, Integrable (fun v ↦ v i * f v))
    (hv2f : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (h_int_M_log_f : Integrable (fun v ↦
      bgkLocalMaxwellian R (kineticDensity f) (kineticBulkVelocity f)
        (kineticTemperature R f) v * Real.log (f v)))
    (h_int_f_log_f : Integrable (fun v ↦ f v * Real.log (f v)))
    (h_int_M_log_M : Integrable (fun v ↦
      bgkLocalMaxwellian R (kineticDensity f) (kineticBulkVelocity f)
        (kineticTemperature R f) v *
        Real.log (bgkLocalMaxwellian R (kineticDensity f) (kineticBulkVelocity f)
          (kineticTemperature R f) v)))
    (h_int_f_log_M : Integrable (fun v ↦
      f v * Real.log (bgkLocalMaxwellian R (kineticDensity f) (kineticBulkVelocity f)
        (kineticTemperature R f) v))) :
    ∫ v, bgkCollisionOperator μ
      (bgkLocalMaxwellian R (kineticDensity f) (kineticBulkVelocity f) (kineticTemperature R f))
      f v * Real.log (f v) ≤ 0 := by
  set M := bgkLocalMaxwellian R (kineticDensity f) (kineticBulkVelocity f) (kineticTemperature R f)
  have h1_int : Integrable (fun v ↦ (M v - f v) * (Real.log (f v) - Real.log (M v))) := by
    have h_eq : (fun v ↦ (M v - f v) * (Real.log (f v) - Real.log (M v))) =
        fun v ↦ (M v * Real.log (f v) - f v * Real.log (f v)) -
          (M v * Real.log (M v) - f v * Real.log (M v)) := by
      ext v; ring
    rw [h_eq]
    exact (h_int_M_log_f.sub h_int_f_log_f).sub (h_int_M_log_M.sub h_int_f_log_M)
  have h2_int : Integrable (fun v ↦ (M v - f v) * Real.log (M v)) := by
    have h_eq : (fun v ↦ (M v - f v) * Real.log (M v)) =
        fun v ↦ M v * Real.log (M v) - f v * Real.log (M v) := by
      ext v; ring
    rw [h_eq]
    exact h_int_M_log_M.sub h_int_f_log_M
  have h_decomp : (fun v ↦ bgkCollisionOperator μ M f v * Real.log (f v)) =
      fun v ↦ μ * ((M v - f v) * (Real.log (f v) - Real.log (M v)) +
        (M v - f v) * Real.log (M v)) := by
    ext v
    simp only [bgkCollisionOperator_apply]
    ring
  rw [h_decomp, integral_const_mul, integral_add h1_int h2_int,
    integral_sub_mul_log_bgkLocalMaxwellian_eq_zero hR hρ hT hf hvf hv2f, add_zero]
  refine mul_nonpos_of_nonneg_of_nonpos hμ
    (integral_nonpos_of_ae (Filter.Eventually.of_forall fun v ↦ ?_))
  exact sub_mul_log_sub_nonpos (hf_pos v) (bgkLocalMaxwellian_pos hR hρ hT _ v)

/-- Differentiation of the Boltzmann entropy functional $H(f) = \int f \log f \, dv$:
$\partial_t H(f) = \int \partial_t f(v) (\log f(v) + 1) \, dv$. -/
theorem hasDerivAt_boltzmannEntropyFunctional {t₀ : ℝ}
    {f dt_f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set ℝ} {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : s ∈ nhds t₀)
    (hf_pos : ∀ t ∈ s, ∀ v, 0 < f t v)
    (hF_meas : ∀ᶠ t in nhds t₀, AEStronglyMeasurable (fun v ↦ f t v * Real.log (f t v)) volume)
    (hF_int : Integrable (fun v ↦ f t₀ v * Real.log (f t₀ v)) volume)
    (hF'_meas : AEStronglyMeasurable
      (fun v ↦ dt_f t₀ v * (Real.log (f t₀ v) + 1)) volume)
    (h_bound : ∀ᵐ v ∂volume, ∀ t ∈ s,
      ‖dt_f t v * (Real.log (f t v) + 1)‖ ≤ bound v)
    (bound_int : Integrable bound volume)
    (h_diff : ∀ᵐ v ∂volume, ∀ t ∈ s, HasDerivAt (fun τ ↦ f τ v) (dt_f t v) t) :
    HasDerivAt (fun τ ↦ boltzmannEntropyFunctional (f τ))
      (∫ v, dt_f t₀ v * (Real.log (f t₀ v) + 1)) t₀ := by
  have h_diff_ent : ∀ᵐ v ∂volume, ∀ t ∈ s,
      HasDerivAt (fun τ ↦ f τ v * Real.log (f τ v)) (dt_f t v * (Real.log (f t v) + 1)) t := by
    filter_upwards [h_diff] with v hv t ht
    have hpos := hf_pos t ht v
    have hlog : HasDerivAt Real.log (f t v)⁻¹ (f t v) := Real.hasDerivAt_log hpos.ne'
    have hmul := (hv t ht).mul (hlog.comp t (hv t ht))
    dsimp only [Pi.mul_apply, Function.comp_apply] at hmul
    have hval : dt_f t v * Real.log (f t v) + f t v * ((f t v)⁻¹ * dt_f t v) =
        dt_f t v * (Real.log (f t v) + 1) := by
      have hcancel : f t v * ((f t v)⁻¹ * dt_f t v) = dt_f t v := by
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      linarith
    rwa [hval] at hmul
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound bound_int h_diff_ent).2
  simpa [boltzmannEntropyFunctional_def] using hd

/-- Simplified entropy derivative when mass is conserved ($\int \partial_t f \, dv = 0$):
$\partial_t H(f) = \int \partial_t f(v) \log f(v) \, dv$. -/
theorem hasDerivAt_boltzmannEntropyFunctional_of_mass_conserved {t₀ : ℝ}
    {f dt_f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set ℝ} {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : s ∈ nhds t₀)
    (hf_pos : ∀ t ∈ s, ∀ v, 0 < f t v)
    (hF_meas : ∀ᶠ t in nhds t₀, AEStronglyMeasurable (fun v ↦ f t v * Real.log (f t v)) volume)
    (hF_int : Integrable (fun v ↦ f t₀ v * Real.log (f t₀ v)) volume)
    (hdt_int : Integrable (dt_f t₀) volume)
    (hdt_log_int : Integrable (fun v ↦ dt_f t₀ v * Real.log (f t₀ v)) volume)
    (h_bound : ∀ᵐ v ∂volume, ∀ t ∈ s,
      ‖dt_f t v * (Real.log (f t v) + 1)‖ ≤ bound v)
    (bound_int : Integrable bound volume)
    (h_diff : ∀ᵐ v ∂volume, ∀ t ∈ s, HasDerivAt (fun τ ↦ f τ v) (dt_f t v) t)
    (h_mass : ∫ v, dt_f t₀ v = 0) :
    HasDerivAt (fun τ ↦ boltzmannEntropyFunctional (f τ))
      (∫ v, dt_f t₀ v * Real.log (f t₀ v)) t₀ := by
  have hF'_meas : AEStronglyMeasurable
      (fun v ↦ dt_f t₀ v * (Real.log (f t₀ v) + 1)) volume := by
    have h_eq : (fun v ↦ dt_f t₀ v * (Real.log (f t₀ v) + 1)) =
        fun v ↦ dt_f t₀ v * Real.log (f t₀ v) + dt_f t₀ v := by ext v; ring
    rw [h_eq]
    exact (hdt_log_int.add hdt_int).aestronglyMeasurable
  have hd := hasDerivAt_boltzmannEntropyFunctional hs hf_pos hF_meas hF_int hF'_meas
    h_bound bound_int h_diff
  have h_split : ∫ v, dt_f t₀ v * (Real.log (f t₀ v) + 1) =
      ∫ v, dt_f t₀ v * Real.log (f t₀ v) := by
    have h_eq : (fun v ↦ dt_f t₀ v * (Real.log (f t₀ v) + 1)) =
        fun v ↦ dt_f t₀ v * Real.log (f t₀ v) + dt_f t₀ v := by ext v; ring
    rw [h_eq, integral_add hdt_log_int hdt_int, h_mass, add_zero]
  rwa [h_split] at hd

/-- Entropy dissipation $\partial_t H(f) \le 0$ and monotone decay of $H(f(t))$ for a
spatially homogeneous BGK solution $\partial_t f = (\mu / \varepsilon)(M[f] - f)$ with
$\mu \ge 0, \varepsilon > 0$ (`ex_article.tex`, eq. `eq:H`, lines 111–116, 1037–1038). -/
theorem boltzmannEntropyFunctional_bgk_nonincreasing {R μ ε : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {s : Set ℝ}
    (hs_conv : Convex ℝ s)
    (hμ : 0 ≤ μ) (hε : 0 < ε) (hR : 0 < R)
    (h_ent_deriv : ∀ t ∈ s,
      HasDerivAt (fun τ ↦ boltzmannEntropyFunctional (f τ))
        (∫ v, bgkCollisionOperator (μ / ε)
          (bgkLocalMaxwellian R (kineticDensity (f t)) (kineticBulkVelocity (f t))
            (kineticTemperature R (f t)))
          (f t) v * Real.log (f t v)) t)
    (h_bgk_props : ∀ t ∈ s,
      0 < kineticDensity (f t) ∧ 0 < kineticTemperature R (f t) ∧
      (∀ v, 0 < f t v) ∧ Integrable (f t) ∧
      (∀ i : Fin d, Integrable (fun v ↦ v i * f t v)) ∧
      Integrable (fun v ↦ ‖v‖ ^ 2 * f t v) ∧
      Integrable (fun v ↦
        bgkLocalMaxwellian R (kineticDensity (f t)) (kineticBulkVelocity (f t))
          (kineticTemperature R (f t)) v * Real.log (f t v)) ∧
      Integrable (fun v ↦ f t v * Real.log (f t v)) ∧
      Integrable (fun v ↦
        bgkLocalMaxwellian R (kineticDensity (f t)) (kineticBulkVelocity (f t))
          (kineticTemperature R (f t)) v *
          Real.log (bgkLocalMaxwellian R (kineticDensity (f t)) (kineticBulkVelocity (f t))
            (kineticTemperature R (f t)) v)) ∧
      Integrable (fun v ↦
        f t v * Real.log (bgkLocalMaxwellian R (kineticDensity (f t)) (kineticBulkVelocity (f t))
          (kineticTemperature R (f t)) v))) :
    (∀ t ∈ s, deriv (fun τ ↦ boltzmannEntropyFunctional (f τ)) t ≤ 0) ∧
      AntitoneOn (fun τ ↦ boltzmannEntropyFunctional (f τ)) s := by
  have h_nonpos : ∀ t ∈ s, deriv (fun τ ↦ boltzmannEntropyFunctional (f τ)) t ≤ 0 := by
    intro t ht
    rw [(h_ent_deriv t ht).deriv]
    obtain ⟨hρ, hT, hf_pos, hf, hvf, hv2f, h1, h2, h3, h4⟩ := h_bgk_props t ht
    exact integral_bgkCollisionOperator_mul_log_nonpos (div_nonneg hμ hε.le) hR hρ hT hf_pos
      hf hvf hv2f h1 h2 h3 h4
  refine ⟨h_nonpos, antitoneOn_of_deriv_nonpos hs_conv
    (fun t ht ↦ (h_ent_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (h_ent_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ h_nonpos t (interior_subset ht))⟩

/-- Entropy dissipation $\partial_t H(f) \le 0$ and monotone decay of $H(f(t))$ for a
spatially homogeneous Boltzmann solution $\partial_t f = \varepsilon^{-1} Q(f, f)$ with
$\varepsilon > 0$ (`ex_article.tex`, eq. `eq:H`, lines 111–116, 1037–1038). -/
theorem boltzmannEntropyFunctional_boltzmann_nonincreasing
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : MeasureTheory.IsBoltzmannCollisionKernel B)
    {ε : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {s : Set ℝ}
    (hs_conv : Convex ℝ s) (hε : 0 < ε)
    (h_ent_deriv : ∀ t ∈ s,
      HasDerivAt (fun τ ↦ boltzmannEntropyFunctional (f τ))
        (∫ v, (ε⁻¹ * MeasureTheory.boltzmannCollisionOp B (f t) v) * Real.log (f t v)) t)
    (h_boltz_props : ∀ t ∈ s,
      Measurable (f t) ∧ (∀ v, 0 < f t v) ∧
      Integrable (MeasureTheory.boltzmannGainIntegrand B (f t) (fun v ↦ Real.log (f t v)))
        ((volume.prod volume).prod (MeasureTheory.sphereSurfaceMeasure d)) ∧
      Integrable (MeasureTheory.boltzmannLossIntegrand B (f t) (fun v ↦ Real.log (f t v)))
        ((volume.prod volume).prod (MeasureTheory.sphereSurfaceMeasure d))) :
    (∀ t ∈ s, deriv (fun τ ↦ boltzmannEntropyFunctional (f τ)) t ≤ 0) ∧
      AntitoneOn (fun τ ↦ boltzmannEntropyFunctional (f τ)) s := by
  have h_nonpos : ∀ t ∈ s, deriv (fun τ ↦ boltzmannEntropyFunctional (f τ)) t ≤ 0 := by
    intro t ht
    rw [(h_ent_deriv t ht).deriv]
    obtain ⟨hf_meas, hf_pos, hGain, hLoss⟩ := h_boltz_props t ht
    have h_eq :
        (fun v ↦ (ε⁻¹ * MeasureTheory.boltzmannCollisionOp B (f t) v) * Real.log (f t v)) =
          fun v ↦ ε⁻¹ * (MeasureTheory.boltzmannCollisionOp B (f t) v * Real.log (f t v)) := by
      ext v; ring
    rw [h_eq, integral_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hε.le)
      (MeasureTheory.integral_boltzmannCollisionOp_mul_log_nonpos hB hf_meas hf_pos hGain hLoss)
  refine ⟨h_nonpos, antitoneOn_of_deriv_nonpos hs_conv
    (fun t ht ↦ (h_ent_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (h_ent_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ h_nonpos t (interior_subset ht))⟩

end HTheorem

end Papers.arxiv_2506_10636
