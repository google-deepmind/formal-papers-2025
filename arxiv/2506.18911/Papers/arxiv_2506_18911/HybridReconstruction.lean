module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Anikin,
   "Complexity of Radon transforms", arXiv:2506.18911 (v3),
   https://arxiv.org/abs/2506.18911 (DOI: 10.54546/NaturalSciRev.100501).
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18911.FullCircleRecovery
public import Papers.arxiv_2506_18911.HybridWigner

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# End-to-End 3D Reconstruction via Complex Hybrid Radon Inversion (`arXiv:2506.18911v3`, §5)

This module completes the formalization of Section 5 of I. V. Anikin, *Complexity of Radon
transforms* (`arXiv:2506.18911v3`, *Natural Sci.Rev.* 2 (2025) 5, 100501), connecting the
universal regularized Radon inversion of `RegularizedInversion` and `FullCircleRecovery` with the
continuous and discrete 3D-to-2D hybrid (Wigner-like) transforms $F(x_1, x_2; k)$ and
$\widetilde{F}(x_1, x_2; k)$ of `HybridWigner`:
1. Universal Sokhotski--Plemelj decomposition $F_\varepsilon = F_S + F_A$ and
   $\widetilde{F}_\varepsilon = \widetilde{F}_S + \widetilde{F}_A$
   (`tendsto_radonInvReg_hybridWigner`, `tendsto_radonInvReg_discreteHybridWigner`), full-circle
   vanishing of the antisymmetric term (`radonInvAntiSymm_hybridWigner_fullAngleMeasure`,
   `radonInvAntiSymm_discreteHybridWigner_fullAngleMeasure`), and full-circle recovery of $F$ and
   $\widetilde{F}$ (`radonInvSymm_hybridWigner_fullAngleMeasure`,
   `radonInvSymm_discreteHybridWigner_fullAngleMeasure`).
2. End-to-end 3D reconstruction (`\label{F-1}`):
   $\mathcal{R}[F; \widetilde{F}](\tau, \varphi; k) \stackrel{\mathcal{R}^{-1}}{\longrightarrow}
   \{F(x_1, x_2; k), \widetilde{F}(x_1, x_2; k)\} \Longrightarrow f(x_1, x_2, x_3)$ via continuous
   1D inverse Fourier integration (`eq_inverseFourier_radonInvSymm_hybridWigner`), finite
   uniform-grid DFT synthesis (`eq_sum_radonInvSymm_discreteHybridWigner_uniform`), and Bohr
   ergodic means on arbitrary non-uniform slices
   (`tendsto_bohrMean_radonInvSymm_discreteHybridWigner`).
3. Complex component witnesses for lines 617–619: demonstrating that for genuinely complex hybrid
   Radon images ($\mathrm{Im}\mathcal{R}[F] \neq 0$), `radonInvSymm` carries a non-zero
   imaginary part (`exists_hybridWigner_im_radonInvSymm_ne_zero`,
   `exists_discreteHybridWigner_im_radonInvSymm_ne_zero`) and restricted-angle hybrid inversion
   carries a non-zero antisymmetric boundary contribution $F_A \neq 0$
   (`exists_hybridWigner_restrictedAngle_antiSymm_ne_zero`).

## Main declarations

- `Papers.«arxiv-2506.18911».tendsto_radonInvReg_hybridWigner`,
  `Papers.«arxiv-2506.18911».radonInvAntiSymm_hybridWigner_fullAngleMeasure`,
  `Papers.«arxiv-2506.18911».radonInvSymm_hybridWigner_fullAngleMeasure`: regularized and
  full-circle Radon inversion of the continuous hybrid function $F(x_1, x_2; k)$.
- `Papers.«arxiv-2506.18911».tendsto_radonInvReg_discreteHybridWigner`,
  `Papers.«arxiv-2506.18911».radonInvAntiSymm_discreteHybridWigner_fullAngleMeasure`,
  `Papers.«arxiv-2506.18911».radonInvSymm_discreteHybridWigner_fullAngleMeasure`: regularized and
  full-circle Radon inversion of the discrete-slice hybrid function $\widetilde{F}(x_1, x_2; k)$.
- `Papers.«arxiv-2506.18911».eq_inverseFourier_radonInvSymm_hybridWigner`,
  `Papers.«arxiv-2506.18911».eq_sum_radonInvSymm_discreteHybridWigner_uniform`,
  `Papers.«arxiv-2506.18911».tendsto_bohrMean_radonInvSymm_discreteHybridWigner`: end-to-end 3D
  reconstruction (`\label{F-1}`) from planar Radon data $\mathcal{R}[F; \widetilde{F}]$.
- `Papers.«arxiv-2506.18911».exists_hybridWigner_im_radonInvSymm_ne_zero`,
  `Papers.«arxiv-2506.18911».exists_discreteHybridWigner_im_radonInvSymm_ne_zero`,
  `Papers.«arxiv-2506.18911».exists_hybridWigner_restrictedAngle_antiSymm_ne_zero`: non-triviality
  witnesses for complex and restricted-angle hybrid reconstruction.

## Source correspondence

- Section 5 (`\label{Inv-R-F-1}`, `\label{Inv-F-t-2-4-S2}`, `\label{Inv-F-t-2-4-A2}`, `\label{F-1}`,
  lines 573–620): all declarations in this module.
-/

namespace Papers.arxiv_2506_18911

open MeasureTheory Real InnerProductSpace Filter
open scoped Real ENNReal NNReal FourierTransform SchwartzMap Topology

public section

section ContinuousHybridInversion

/-- Universal Sokhotski--Plemelj decomposition (`\label{Inv-R-F-1}`) for the continuous hybrid
transform $F(x_1, x_2; k)$: for every $f \in \mathcal{S}(\mathbb{R}^3; \mathbb{R})$, $k \in
\mathbb{R}$, finite angular measure $\mu$, and $x_\perp \in \mathbb{R}^2$,
$\lim_{\varepsilon \to 0^+} F_\varepsilon(x_\perp; k) = F_S(x_\perp; k) + F_A(x_\perp; k)$. -/
theorem tendsto_radonInvReg_hybridWigner
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (k : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (xy : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun ε : ℝ ↦ radonInvReg (hybridWignerSchwartz f k) μ ε xy) (𝓝[>] 0)
      (𝓝 (radonInvSymm (hybridWignerSchwartz f k) μ xy +
        radonInvAntiSymm (hybridWignerSchwartz f k) μ xy)) :=
  tendsto_radonInvReg (hybridWignerSchwartz f k) μ xy

/-- Full-circle vanishing of the antisymmetric term $F_A(x_1, x_2; k) = 0$ for the continuous
hybrid transform under `fullAngleMeasure`. -/
theorem radonInvAntiSymm_hybridWigner_fullAngleMeasure
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (k : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    radonInvAntiSymm (hybridWignerSchwartz f k) fullAngleMeasure xy = 0 :=
  radonInvAntiSymm_fullAngleMeasure (hybridWignerSchwartz f k) xy

/-- Exact full-circle Radon inversion of the continuous hybrid transform
(`\label{Inv-F-t-2-4-S2}` on $[0, 2\pi)$): $F_S(x_1, x_2; k) = F(x_1, x_2; k)$. -/
theorem radonInvSymm_hybridWigner_fullAngleMeasure
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (k : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    radonInvSymm (hybridWignerSchwartz f k) fullAngleMeasure xy = hybridWigner f k xy :=
  (radonInvSymm_fullAngleMeasure (hybridWignerSchwartz f k) xy).trans
    (hybridWignerSchwartz_apply f k xy)

/-- End-to-end 3D continuous reconstruction (`\label{F-1}`): recovering $F(x_1, x_2; k)$ via
full-circle regularized inverse Radon transform `radonInvSymm` and applying 1D inverse Fourier
integration reconstructs $f(x_1, x_2, x_3)$ pointwise for every
$f \in \mathcal{S}(\mathbb{R}^3; \mathbb{R})$. -/
theorem eq_inverseFourier_radonInvSymm_hybridWigner
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (xy : EuclideanSpace ℝ (Fin 2)) (x₃ : ℝ) :
    (f (euclid3Mk xy x₃) : ℂ) =
      ((2 * Real.pi : ℂ))⁻¹ *
        ∫ k : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x₃ : ℂ)) *
          radonInvSymm (hybridWignerSchwartz f k) fullAngleMeasure xy := by
  simp_rw [radonInvSymm_hybridWigner_fullAngleMeasure]
  exact eq_inverseFourier_hybridWigner f xy x₃

end ContinuousHybridInversion

section DiscreteHybridInversion

/-- Universal Sokhotski--Plemelj decomposition (`\label{Inv-R-F-1}`) for the discrete-slice hybrid
transform $\widetilde{F}(x_1, x_2; k)$:
$\lim_{\varepsilon \to 0^+} \widetilde{F}_\varepsilon(x_\perp; k) =
\widetilde{F}_S(x_\perp; k) + \widetilde{F}_A(x_\perp; k)$. -/
theorem tendsto_radonInvReg_discreteHybridWigner {N : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (zs : Fin N → ℝ) (k : ℝ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (xy : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun ε : ℝ ↦ radonInvReg (discreteHybridWignerSchwartz f zs k) μ ε xy) (𝓝[>] 0)
      (𝓝 (radonInvSymm (discreteHybridWignerSchwartz f zs k) μ xy +
        radonInvAntiSymm (discreteHybridWignerSchwartz f zs k) μ xy)) :=
  tendsto_radonInvReg (discreteHybridWignerSchwartz f zs k) μ xy

/-- Full-circle vanishing of the antisymmetric term $\widetilde{F}_A(x_1, x_2; k) = 0$ for the
discrete-slice hybrid transform under `fullAngleMeasure`. -/
theorem radonInvAntiSymm_discreteHybridWigner_fullAngleMeasure {N : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (zs : Fin N → ℝ) (k : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    radonInvAntiSymm (discreteHybridWignerSchwartz f zs k) fullAngleMeasure xy = 0 :=
  radonInvAntiSymm_fullAngleMeasure (discreteHybridWignerSchwartz f zs k) xy

/-- Exact full-circle Radon inversion of the discrete-slice hybrid transform:
$\widetilde{F}_S(x_1, x_2; k) = \widetilde{F}(x_1, x_2; k)$. -/
theorem radonInvSymm_discreteHybridWigner_fullAngleMeasure {N : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (zs : Fin N → ℝ) (k : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    radonInvSymm (discreteHybridWignerSchwartz f zs k) fullAngleMeasure xy =
      discreteHybridWigner f zs k xy :=
  (radonInvSymm_fullAngleMeasure (discreteHybridWignerSchwartz f zs k) xy).trans
    (discreteHybridWignerSchwartz_apply f zs k xy)

/-- End-to-end 3D discrete uniform-grid reconstruction (`\label{F-1}`): recovering
$\widetilde{F}_S(x_\perp; k_m)$ via full-circle inverse Radon transform at $N$ Fourier modes
$k_m = \frac{2\pi}{N\Delta} m$ and applying finite inverse DFT reconstructs each slice
$f(x_\perp, z_0 + \Delta n)$ exactly. -/
theorem eq_sum_radonInvSymm_discreteHybridWigner_uniform {N : ℕ} [NeZero N]
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (z₀ : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0)
    (xy : EuclideanSpace ℝ (Fin 2)) (n : Fin N) :
    (f (euclid3Mk xy (z₀ + Δ * (n : ℝ))) : ℂ) =
      ((N : ℂ))⁻¹ * ∑ m : Fin N,
        Complex.exp (Complex.I * (((2 * Real.pi / ((N : ℝ) * Δ)) * (m : ℝ) : ℝ) : ℂ) *
            ((z₀ + Δ * (n : ℝ) : ℝ) : ℂ)) *
          radonInvSymm
            (discreteHybridWignerSchwartz f (fun j : Fin N ↦ z₀ + Δ * (j : ℝ))
              ((2 * Real.pi / ((N : ℝ) * Δ)) * (m : ℝ)))
            fullAngleMeasure xy := by
  simp_rw [radonInvSymm_discreteHybridWigner_fullAngleMeasure]
  exact eq_sum_discreteHybridWigner_uniform f z₀ hΔ xy n

/-- End-to-end 3D discrete arbitrary-grid Bohr ergodic reconstruction (`\label{F-1}`): for any
injective transverse slice grid `zs : Fin N → ℝ`, the symmetric Bohr mean of the full-circle
inverse Radon image $\widetilde{F}_S(x_\perp; k)$ converges to $f(x_\perp, z_n)$. -/
theorem tendsto_bohrMean_radonInvSymm_discreteHybridWigner {N : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) {zs : Fin N → ℝ} (hzs : Function.Injective zs)
    (n : Fin N) (xy : EuclideanSpace ℝ (Fin 2)) :
    Tendsto
      (fun K : ℝ ↦ (2 * K : ℂ)⁻¹ * ∫ k in (-K)..K,
        Complex.exp (Complex.I * (k : ℂ) * (zs n : ℂ)) *
          radonInvSymm (discreteHybridWignerSchwartz f zs k) fullAngleMeasure xy)
      atTop (𝓝 (f (euclid3Mk xy (zs n)) : ℂ)) := by
  simp_rw [radonInvSymm_discreteHybridWigner_fullAngleMeasure]
  exact tendsto_bohrMean_discreteHybridWigner f hzs n xy

end DiscreteHybridInversion

section ComplexHybridComponentAnalysis

/-- Non-trivial imaginary part of `radonInvSymm` for complex hybrid Radon data: there exist
$f \in \mathcal{S}(\mathbb{R}^3; \mathbb{R})$, $k \in \mathbb{R}$, and $x_\perp \in \mathbb{R}^2$
for which $(F_S(x_\perp; k)).\mathrm{im} \neq 0$, reflecting the presence of
$\mathrm{Im}\mathcal{R}[F] \neq 0$ in `im_radonInvSymm_eq`. -/
theorem exists_hybridWigner_im_radonInvSymm_ne_zero :
    ∃ (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (k : ℝ) (xy : EuclideanSpace ℝ (Fin 2)),
      (radonInvSymm (hybridWignerSchwartz f k) fullAngleMeasure xy).im ≠ 0 := by
  obtain ⟨f, k, xy, _, _, him, _⟩ := exists_hybridWigner_nonreal_witness
  refine ⟨f, k, xy, ?_⟩
  rwa [radonInvSymm_hybridWigner_fullAngleMeasure]

/-- Non-trivial imaginary part of `radonInvSymm` for discrete-slice complex hybrid Radon data:
there exist $N \neq 0$, $f \in \mathcal{S}(\mathbb{R}^3; \mathbb{R})$, `zs : Fin N → ℝ`,
$k \in \mathbb{R}$, and $x_\perp \in \mathbb{R}^2$ with
$(\widetilde{F}_S(x_\perp; k)).\mathrm{im} \neq 0$. -/
theorem exists_discreteHybridWigner_im_radonInvSymm_ne_zero :
    ∃ (N : ℕ) (_ : NeZero N) (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (zs : Fin N → ℝ)
      (k : ℝ) (xy : EuclideanSpace ℝ (Fin 2)),
      (radonInvSymm (discreteHybridWignerSchwartz f zs k) fullAngleMeasure xy).im ≠ 0 := by
  obtain ⟨N, hN, f, zs, k, xy, _, _, him, _⟩ := exists_discreteHybridWigner_nonreal_witness
  refine ⟨N, hN, f, zs, k, xy, ?_⟩
  rwa [radonInvSymm_discreteHybridWigner_fullAngleMeasure]

private noncomputable def gaussian3DReal : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM
    (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 3)) (b := (1 : ℂ)) (by simp))

private lemma gaussian3DReal_apply (xy : EuclideanSpace ℝ (Fin 2)) (x₃ : ℝ) :
    gaussian3DReal (euclid3Mk xy x₃) = Real.exp (-‖xy‖ ^ 2) * Real.exp (-x₃ ^ 2) := by
  have hnorm : ‖euclid3Mk xy x₃‖ ^ 2 = ‖xy‖ ^ 2 + x₃ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [gaussian3DReal, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply,
    Complex.reCLM_apply, one_mul, neg_mul]
  rw [← Complex.ofReal_pow, hnorm, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Complex.ofReal_re, neg_add, Real.exp_add]

private lemma hybridWigner_gaussian3DReal_zero (xy : EuclideanSpace ℝ (Fin 2)) :
    hybridWigner gaussian3DReal 0 xy =
      ((Real.sqrt Real.pi * Real.exp (-‖xy‖ ^ 2) : ℝ) : ℂ) := by
  rw [hybridWigner_apply]
  have h0 : ∀ x₃ : ℝ, (gaussian3DReal (euclid3Mk xy x₃) : ℂ) *
      Complex.exp (-Complex.I * ((0 : ℝ) : ℂ) * (x₃ : ℂ)) =
      (((Real.exp (-‖xy‖ ^ 2) * Real.exp (-x₃ ^ 2) : ℝ)) : ℂ) := fun x₃ ↦ by
    rw [gaussian3DReal_apply]
    simp [Complex.ofReal_mul]
  have hint : Integrable (fun x₃ : ℝ ↦ Real.exp (-‖xy‖ ^ 2) * Real.exp (-x₃ ^ 2)) volume := by
    simpa [neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq zero_lt_one).const_mul (Real.exp (-‖xy‖ ^ 2))
  have hg1 : (∫ a : ℝ, Real.exp (-a ^ 2)) = Real.sqrt Real.pi := by
    simpa using integral_gaussian 1
  simp_rw [h0]
  change (∫ x₃ : ℝ, Complex.ofRealCLM (Real.exp (-‖xy‖ ^ 2) * Real.exp (-x₃ ^ 2))) =
    Complex.ofRealCLM (Real.sqrt Real.pi * Real.exp (-‖xy‖ ^ 2))
  rw [Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply, integral_const_mul, hg1]
  push_cast
  simp [mul_comm]

private lemma radonTransform2D_hybridWigner_gaussian3DReal_zero (τ φ : ℝ) :
    radonTransform2D (hybridWignerSchwartz gaussian3DReal 0) τ φ =
      ((Real.pi * Real.exp (-τ ^ 2) : ℝ) : ℂ) := by
  rw [radonTransform2D_eq_integral_coord]
  have heq : (fun s : ℝ ↦
      (hybridWignerSchwartz gaussian3DReal 0) (radonCoordLinearEquiv φ (τ, s))) =
      fun s : ℝ ↦
        ((((Real.sqrt Real.pi * Real.exp (-τ ^ 2)) * Real.exp (-s ^ 2) : ℝ)) : ℂ) := by
    ext s
    rw [hybridWignerSchwartz_apply, hybridWigner_gaussian3DReal_zero, norm_radonCoordLinearEquiv_sq,
      neg_add, Real.exp_add]
    push_cast; ring
  have hint : Integrable
      (fun s : ℝ ↦ (Real.sqrt Real.pi * Real.exp (-τ ^ 2)) * Real.exp (-s ^ 2)) volume := by
    simpa [neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq zero_lt_one).const_mul (Real.sqrt Real.pi * Real.exp (-τ ^ 2))
  have hg1 : (∫ a : ℝ, Real.exp (-a ^ 2)) = Real.sqrt Real.pi := by
    simpa using integral_gaussian 1
  rw [heq]
  change (∫ s : ℝ,
      Complex.ofRealCLM ((Real.sqrt Real.pi * Real.exp (-τ ^ 2)) * Real.exp (-s ^ 2))) =
    Complex.ofRealCLM (Real.pi * Real.exp (-τ ^ 2))
  rw [Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
    integral_const_mul, hg1]
  congr 1
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  calc Real.sqrt Real.pi * Real.exp (-τ ^ 2) * Real.sqrt Real.pi
      = (Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.exp (-τ ^ 2) := by ring
    _ = Real.pi * Real.exp (-τ ^ 2) := by rw [hsq]

/-- Non-trivial antisymmetric boundary term $F_A(x_\perp; k) \neq 0$ for restricted-angle hybrid
inversion: for the 3D Gaussian $f(x_1, x_2, x_3) = e^{-\|\vec{\mathbf{x}}\|^2}$ at $k = 0$ and
$x_\perp = (1, 0)$, the restricted-angle antisymmetric term over $\varphi \in [0, \pi/2]$ is
strictly non-zero. -/
theorem exists_hybridWigner_restrictedAngle_antiSymm_ne_zero :
    ∃ (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (k a b : ℝ) (xy : EuclideanSpace ℝ (Fin 2)),
      a < b ∧ radonInvAntiSymm (hybridWignerSchwartz f k) (restrictedAngleMeasure a b) xy ≠ 0 := by
  let xy : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨gaussian3DReal, 0, 0, Real.pi / 2, xy, Real.pi_div_two_pos, ?_⟩
  rw [radonInvAntiSymm_def, restrictedAngleMeasure_def,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
  have hderiv : ∀ φ τ : ℝ,
      deriv (fun t : ℝ ↦ radonTransform2D (hybridWignerSchwartz gaussian3DReal 0) t φ) τ =
        (((-2 * τ * Real.pi * Real.exp (-τ ^ 2) : ℝ)) : ℂ) := fun φ τ ↦ by
    have hfun : (fun t : ℝ ↦ radonTransform2D (hybridWignerSchwartz gaussian3DReal 0) t φ) =
        Complex.ofRealCLM ∘ fun t : ℝ ↦ Real.pi * Real.exp (-t ^ 2) :=
      funext fun t ↦ radonTransform2D_hybridWigner_gaussian3DReal_zero t φ
    rw [hfun]
    have hd_r : HasDerivAt (fun t : ℝ ↦ Real.pi * Real.exp (-t ^ 2))
        (Real.pi * (Real.exp (-τ ^ 2) * (-2 * τ))) τ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * τ) τ := by
        convert (hasDerivAt_pow 2 τ).neg using 1; ring
      exact ((Real.hasDerivAt_exp (-τ ^ 2)).comp τ h1).const_mul Real.pi
    have hval : Real.pi * (Real.exp (-τ ^ 2) * (-2 * τ)) =
        -2 * τ * Real.pi * Real.exp (-τ ^ 2) := by ring
    rw [hval] at hd_r
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp τ hd_r.hasFDerivAt).hasDerivAt.deriv
  have hinner : ∀ φ : ℝ, ⟪radonDir φ, xy⟫_ℝ = Real.cos φ := fun φ ↦ by
    simp [xy, PiLp.inner_apply, Fin.sum_univ_two]
  simp_rw [hderiv, hinner]
  have hint_pos :
      0 < ∫ φ in (0 : ℝ)..(Real.pi / 2),
        2 * Real.cos φ * Real.pi * Real.exp (-Real.cos φ ^ 2) := by
    have hc : Continuous fun φ : ℝ ↦
        2 * Real.cos φ * Real.pi * Real.exp (-Real.cos φ ^ 2) := by fun_prop
    refine intervalIntegral.integral_pos Real.pi_div_two_pos hc.continuousOn
      (fun φ hφ ↦ ?_) ⟨0, ⟨le_rfl, Real.pi_div_two_pos.le⟩, ?_⟩
    · have hcos : 0 ≤ Real.cos φ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
      positivity
    · simp only [Real.cos_zero, mul_one, one_pow]
      positivity
  have hint_neg :
      (∫ φ in (0 : ℝ)..(Real.pi / 2),
        -2 * Real.cos φ * Real.pi * Real.exp (-Real.cos φ ^ 2)) < 0 := by
    have heq : (fun φ : ℝ ↦ -2 * Real.cos φ * Real.pi * Real.exp (-Real.cos φ ^ 2)) =
        fun φ : ℝ ↦ -(2 * Real.cos φ * Real.pi * Real.exp (-Real.cos φ ^ 2)) :=
      funext fun φ ↦ by ring
    rw [heq, intervalIntegral.integral_neg]
    linarith
  have hint_c :
      (∫ φ in (0 : ℝ)..(Real.pi / 2),
        (((-2 * Real.cos φ * Real.pi * Real.exp (-Real.cos φ ^ 2) : ℝ)) : ℂ)) =
        (((∫ φ in (0 : ℝ)..(Real.pi / 2),
          -2 * Real.cos φ * Real.pi * Real.exp (-Real.cos φ ^ 2)) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
      intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
    have hc : Continuous fun φ : ℝ ↦
        -2 * Real.cos φ * Real.pi * Real.exp (-Real.cos φ ^ 2) := by fun_prop
    exact Complex.ofRealCLM.integral_comp_comm (hc.intervalIntegrable 0 (Real.pi / 2)).1
  rw [hint_c]
  intro hzero
  have him := congrArg Complex.im hzero
  have hpref : -Complex.I * (Real.pi : ℂ) * ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ =
      Complex.I * (((-Real.pi * ((2 * Real.pi) ^ 2)⁻¹ : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hpref, mul_assoc, Complex.I_mul_im, Complex.re_ofReal_mul, Complex.ofReal_re] at him
  simp only [Complex.zero_im, mul_eq_zero, neg_eq_zero, inv_eq_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, false_or, or_self] at him
  rcases him with hpi | hint0
  · exact Real.pi_ne_zero hpi
  · linarith

end ComplexHybridComponentAnalysis

end

end Papers.arxiv_2506_18911
