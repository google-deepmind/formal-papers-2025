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

public import Papers.arxiv_2506_18911.FourierSlice
public import Papers.arxiv_2506_18911.HadamardFinitePart

/-!
# Regularized Planar Radon Inversion (`arXiv:2506.18911v3`)

This module formalizes the $\varepsilon$-regularized inverse Radon transform and its universal
Sokhotski--Plemelj decomposition from Sections 2 and 5 of I. V. Anikin, *Complexity of Radon
transforms* (`arXiv:2506.18911v3`, *Natural Sci.Rev.* 2 (2025) 5, 100501):

1. **Polar axis degeneration at $\lambda = 0$**: `fourier2DPolar_zero_eq`,
   `fourier2DPolar_zero_indep_angle`, and `fourier2DPolar_zero_eq_integral_radonTransform2D`,
   formalizing the degeneration of angular dependence at the polar origin $\lambda = 0$.
2. **$\varepsilon$-Regularized inverse Radon operator (`\label{Inv-F-t-2-3}`)**: `radonInvReg` and
   its Fubini equivalence `radonInvReg_eq_polar_fourier_integral` with the $\varepsilon$-damped
   polar 2D Fourier integral.
3. **Universal Sokhotski--Plemelj decomposition (`\label{Inv-R-F-1}`, `\label{Inv-F-t-2-4-S2}`,
   `\label{Inv-F-t-2-4-A2}`)**: symmetric Hadamard finite-part operator `radonInvSymm` ($F_S$),
   antisymmetric derivative-boundary operator `radonInvAntiSymm` ($F_A$), and the universal
   limiting absorption theorem `tendsto_radonInvReg` proving
   $\lim_{\varepsilon \to 0^+} F_\varepsilon(\vec{\mathbf{x}}) = F_S(\vec{\mathbf{x}}) +
   F_A(\vec{\mathbf{x}})$ for every Schwartz function $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$
   and every finite angular integration measure $\mu$.

## Main declarations

- `Papers.«arxiv-2506.18911».fourier2DPolar_zero_eq`,
  `Papers.«arxiv-2506.18911».fourier2DPolar_zero_indep_angle`,
  `Papers.«arxiv-2506.18911».fourier2DPolar_zero_eq_integral_radonTransform2D`: polar axis
  degeneration at $\lambda = 0$.
- `Papers.«arxiv-2506.18911».radonInvReg`, `Papers.«arxiv-2506.18911».radonInvSymm`,
  `Papers.«arxiv-2506.18911».radonInvAntiSymm`: $\varepsilon$-regularized inverse Radon transform
  and its symmetric/antisymmetric universal components.
- `Papers.«arxiv-2506.18911».radonInvReg_eq_polar_fourier_integral`,
  `Papers.«arxiv-2506.18911».tendsto_radonInvReg`: Fubini factorization and universal
  Sokhotski--Plemelj limit for any finite angular measure $\mu$.

## Source correspondence

- Section 2 (`\label{FsTh}`):
  - Lines 241–246 ($\lambda = 0$ axis degeneration): `fourier2DPolar_zero_eq`,
    `fourier2DPolar_zero_indep_angle`, `fourier2DPolar_zero_eq_integral_radonTransform2D`.
  - `\label{Inv-F-t-2-3}`: `radonInvReg`, `radonInvReg_eq_polar_fourier_integral`.
- Section 5 (`\label{Inv-R-F-1}`, `\label{Inv-F-t-2-4-S2}`, `\label{Inv-F-t-2-4-A2}`):
  `radonInvSymm`, `radonInvAntiSymm`, `tendsto_radonInvReg`.
-/

public section

namespace Papers.arxiv_2506_18911

open Filter MeasureTheory Real InnerProductSpace Set Topology
open scoped Real ENNReal NNReal FourierTransform SchwartzMap

section AxisDegeneration

/-- At the polar origin $\lambda = 0$, $\mathcal{F}[f](0, \varphi) = \mathcal{F}[f](0)$,
exhibiting the degeneration of angular dependence at the polar axis. -/
@[simp]
theorem fourier2DPolar_zero_eq (f : EuclideanSpace ℝ (Fin 2) → ℂ) (φ : ℝ) :
    fourier2DPolar f 0 φ = fourier2D f 0 := by
  rw [fourier2DPolar_def, zero_smul]

/-- Independence of $\mathcal{F}[f](0, \varphi)$ from the angle $\varphi$. -/
theorem fourier2DPolar_zero_indep_angle (f : EuclideanSpace ℝ (Fin 2) → ℂ) (φ₁ φ₂ : ℝ) :
    fourier2DPolar f 0 φ₁ = fourier2DPolar f 0 φ₂ := by
  rw [fourier2DPolar_zero_eq, fourier2DPolar_zero_eq]

/-- For $f \in L^1(\mathbb{R}^2; \mathbb{C})$, evaluating the polar Fourier transform at
$\lambda = 0$ equals the total radial Radon integral $\int_{\mathbb{R}} \mathcal{R}[f](\tau,
\varphi)\,d\tau$ for every angle $\varphi$. -/
theorem fourier2DPolar_zero_eq_integral_radonTransform2D {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f volume) (φ : ℝ) :
    fourier2DPolar f 0 φ = ∫ τ : ℝ, radonTransform2D f τ φ := by
  rw [fourier2DPolar_eq_angularFourier1D hf 0 φ]
  simp

end AxisDegeneration

section RegularizedOperators

/-- $\varepsilon$-Regularized planar inverse Radon transform
$f_\varepsilon(\vec{\mathbf{x}}) = \frac{1}{(2\pi)^2} \int d\mu(\varphi) \int_{\mathbb{R}}
\mathcal{R}[f](\eta + \langle \vec{\mathbf{n}}_\varphi, \vec{\mathbf{x}}\rangle, \varphi)
\left(\int_0^{+\infty} \lambda\,e^{-i\lambda(\eta - i\varepsilon)}\,d\lambda\right) d\eta$. -/
noncomputable def radonInvReg (f : EuclideanSpace ℝ (Fin 2) → ℂ) (μ : Measure ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
    ∫ φ : ℝ,
      (∫ η : ℝ,
        radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ * lambdaPoleRegKernel ε η) ∂μ

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».radonInvReg`. -/
lemma radonInvReg_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) (μ : Measure ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    radonInvReg f μ ε x =
      ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
        ∫ φ : ℝ,
          (∫ η : ℝ,
            radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ * lambdaPoleRegKernel ε η) ∂μ := by rfl

/-- Symmetric (Hadamard finite-part) component $F_S(\vec{\mathbf{x}})$ of the universal inverse
Radon representation:
$F_S(\vec{\mathbf{x}}) = -\frac{1}{(2\pi)^2} \int d\mu(\varphi)\,
\mathrm{Pf}\!\int_{-\infty}^{+\infty} \frac{d\eta}{\eta^2}\,
\mathcal{R}[f](\eta + \langle \vec{\mathbf{n}}_\varphi, \vec{\mathbf{x}}\rangle, \varphi)$. -/
noncomputable def radonInvSymm (f : EuclideanSpace ℝ (Fin 2) → ℂ) (μ : Measure ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  -((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
    ∫ φ : ℝ,
      hadamardFpInvSq (fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ) ∂μ

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».radonInvSymm`. -/
lemma radonInvSymm_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) (μ : Measure ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    radonInvSymm f μ x =
      -((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
        ∫ φ : ℝ,
          hadamardFpInvSq (fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ) ∂μ := by rfl

/-- Antisymmetric (derivative-boundary / imaginary-measure) component $F_A(\vec{\mathbf{x}})$ of
the universal inverse Radon representation:
$F_A(\vec{\mathbf{x}}) = -\frac{i\pi}{(2\pi)^2} \int d\mu(\varphi)\,
\partial_\eta \mathcal{R}[f](\eta + \langle \vec{\mathbf{n}}_\varphi, \vec{\mathbf{x}}\rangle,
\varphi)\big|_{\eta=0}$. -/
noncomputable def radonInvAntiSymm (f : EuclideanSpace ℝ (Fin 2) → ℂ) (μ : Measure ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  -Complex.I * (Real.pi : ℂ) * ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
    ∫ φ : ℝ, deriv (fun t : ℝ ↦ radonTransform2D f t φ) ⟪radonDir φ, x⟫_ℝ ∂μ

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».radonInvAntiSymm`. -/
lemma radonInvAntiSymm_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) (μ : Measure ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    radonInvAntiSymm f μ x =
      -Complex.I * (Real.pi : ℂ) * ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
        ∫ φ : ℝ, deriv (fun t : ℝ ↦ radonTransform2D f t φ) ⟪radonDir φ, x⟫_ℝ ∂μ := by rfl

end RegularizedOperators

section SchwartzInversionAndLimits

/-- Radially shifted 1D Schwartz Radon slice $\eta \mapsto \mathcal{R}[f](\eta + \tau_0, \varphi)$
for $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$. -/
noncomputable def shiftedRadonSlice (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (φ τ₀ : ℝ) : 𝓢(ℝ, ℂ) :=
  (radonTransform2DSchwartz f φ).compSubConstCLM ℝ (-τ₀)

@[simp]
theorem shiftedRadonSlice_apply (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (φ τ₀ η : ℝ) :
    shiftedRadonSlice f φ τ₀ η = radonTransform2D f (η + τ₀) φ := by
  simp [shiftedRadonSlice, sub_neg_eq_add]

private lemma deriv_comp_add_const_eq {g : ℝ → ℂ} (hg : Differentiable ℝ g) (x c : ℝ) :
    deriv (fun t : ℝ ↦ g (t + c)) x = deriv g (x + c) := by
  have hd : HasDerivAt (fun t : ℝ ↦ g (t + c)) ((1 : ℝ) • deriv g (x + c)) x :=
    (hg (x + c)).hasDerivAt.scomp x ((hasDerivAt_id x).add_const c)
  exact hd.deriv.trans (one_smul ℝ _)

private lemma deriv_shiftedRadonSlice_zero (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (φ τ₀ : ℝ) :
    deriv (shiftedRadonSlice f φ τ₀ : ℝ → ℂ) 0 =
      deriv (fun t : ℝ ↦ radonTransform2D f t φ) τ₀ := by
  have hfun : (shiftedRadonSlice f φ τ₀ : ℝ → ℂ) =
      fun η : ℝ ↦ radonTransform2D f (η + τ₀) φ :=
    funext (shiftedRadonSlice_apply f φ τ₀)
  rw [hfun, deriv_comp_add_const_eq
    ((contDiff_radonTransform2D_slice f φ).differentiable (by simp)) 0 τ₀, zero_add]

private lemma norm_shifted_radon_symm_diff_le
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (φ τ₀ : ℝ) {C₂ : ℝ} (hC₂_nn : 0 ≤ C₂)
    (hC₂ : ∀ ψ t : ℝ, ‖iteratedDeriv 2 (fun s : ℝ ↦ radonTransform2D f s ψ) t‖ ≤ C₂ / (1 + t ^ 2))
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    ‖radonTransform2D f (η + τ₀) φ + radonTransform2D f (-η + τ₀) φ -
        2 * radonTransform2D f (0 + τ₀) φ‖ ≤ (2 * C₂) * η ^ 2 := by
  let ψ : ℝ → ℂ := fun t ↦ radonTransform2D f (t + τ₀) φ
  have hslice_c2 : ContDiff ℝ 2 (fun t : ℝ ↦ radonTransform2D f t φ) :=
    (contDiff_radonTransform2D_slice f φ).of_le (by norm_num)
  have hψ_smooth : ContDiff ℝ 2 ψ := hslice_c2.comp (contDiff_id.add contDiff_const)
  have h1 : ContDiff ℝ 1 (deriv ψ) := (contDiff_succ_iff_deriv.mp hψ_smooth).2.2
  have h1' : ContDiff ℝ 1 (deriv (fun t : ℝ ↦ radonTransform2D f t φ)) :=
    (contDiff_succ_iff_deriv.mp hslice_c2).2.2
  have hψ_diff : Differentiable ℝ ψ := hψ_smooth.differentiable (by simp)
  have hψ'_diff : Differentiable ℝ (deriv ψ) := h1.differentiable one_ne_zero
  have hd1 : deriv ψ = fun u : ℝ ↦ deriv (fun t : ℝ ↦ radonTransform2D f t φ) (u + τ₀) :=
    funext fun u ↦ deriv_comp_add_const_eq (hslice_c2.differentiable (by simp)) u τ₀
  have hderiv_shift : ∀ s : ℝ,
      deriv (deriv ψ) s = iteratedDeriv 2 (fun t : ℝ ↦ radonTransform2D f t φ) (s + τ₀) := by
    intro s
    rw [hd1, deriv_comp_add_const_eq (h1'.differentiable one_ne_zero) s τ₀]
    conv_lhs => rw [← iteratedDeriv_one]
    exact congrFun (iteratedDeriv_succ' (n := 1)).symm (s + τ₀)
  let g : ℝ → ℂ := fun t ↦ ψ t + ψ (-t) - 2 * ψ 0
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (deriv ψ t - deriv ψ (-t)) t := fun t ↦ by
    have h_neg : HasDerivAt (fun s : ℝ ↦ ψ (-s)) (-deriv ψ (-t)) t :=
      ((hψ_diff (-t)).hasDerivAt.scomp t (hasDerivAt_neg t)).congr_deriv (neg_one_smul ℝ _)
    simpa [g, sub_eq_add_neg] using ((hψ_diff t).hasDerivAt.add h_neg).sub_const (2 * ψ 0)
  have hg'_deriv : ∀ t : ℝ, HasDerivAt (deriv g) (deriv (deriv ψ) t + deriv (deriv ψ) (-t)) t :=
    fun t ↦ by
      have h_neg : HasDerivAt (fun s : ℝ ↦ deriv ψ (-s)) (-deriv (deriv ψ) (-t)) t :=
        ((hψ'_diff (-t)).hasDerivAt.scomp t (hasDerivAt_neg t)).congr_deriv (neg_one_smul ℝ _)
      have hdiff := (hψ'_diff t).hasDerivAt.sub h_neg
      have heq : deriv g = fun s : ℝ ↦ deriv ψ s - deriv ψ (-s) := funext fun s ↦ (hg_deriv s).deriv
      rw [heq]; convert hdiff using 1; ring
  have hsec_bd : ∀ u : ℝ, ‖deriv (deriv ψ) u‖ ≤ C₂ := fun u ↦ by
    rw [hderiv_shift u]
    exact (hC₂ φ (u + τ₀)).trans (div_le_self hC₂_nn (by linarith [sq_nonneg (u + τ₀)]))
  have hg'_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv g t‖ ≤ (2 * C₂) * t := fun t ht ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (0 : ℝ) 1) (C := 2 * C₂)
      (x := 0) (y := t) (fun s _ ↦ (hg'_deriv s).differentiableAt)
      (fun s _ ↦ by
        rw [(hg'_deriv s).deriv]
        calc ‖deriv (deriv ψ) s + deriv (deriv ψ) (-s)‖
            ≤ ‖deriv (deriv ψ) s‖ + ‖deriv (deriv ψ) (-s)‖ := norm_add_le _ _
          _ ≤ C₂ + C₂ := add_le_add (hsec_bd s) (hsec_bd (-s))
          _ = 2 * C₂ := by ring)
      (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ht
    rw [show deriv g 0 = 0 by rw [(hg_deriv 0).deriv]; simp, sub_zero, sub_zero,
      Real.norm_of_nonneg ht.1] at hmvt
    exact hmvt
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (0 : ℝ) η)
    (C := (2 * C₂) * η)
    (x := 0) (y := η) (fun t _ ↦ (hg_deriv t).differentiableAt)
    (fun t ht ↦ (hg'_bound t ⟨ht.1, ht.2.trans hη.2⟩).trans
      (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
    (convex_Icc (0 : ℝ) η) ⟨le_rfl, hη.1⟩ ⟨hη.1, le_rfl⟩
  rw [show g 0 = 0 by dsimp only [g]; rw [neg_zero]; ring, sub_zero, sub_zero,
    Real.norm_of_nonneg hη.1] at hmvt
  exact hmvt.trans_eq (by ring)

/-- Uniform-in-$(\varphi, \tau_0)$ bound on the Hadamard finite part of shifted Radon slices of
$f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$. -/
theorem exists_uniform_hadamardFpInvSq_radon_bound
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∃ B ≥ 0, ∀ φ τ₀ : ℝ,
      ‖hadamardFpInvSq (fun η : ℝ ↦ radonTransform2D f (η + τ₀) φ)‖ ≤ B := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_uniform_radonTransform2D_div_one_add_sq_bound f
  obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
    exists_uniform_iteratedDeriv_two_radonTransform2D_div_one_add_sq_bound f
  refine ⟨2 * C₂ + 4 * C₀, by positivity, fun φ τ₀ ↦ ?_⟩
  let s : 𝓢(ℝ, ℂ) := shiftedRadonSlice f φ τ₀
  have hs_eq : (s : ℝ → ℂ) = fun η : ℝ ↦ radonTransform2D f (η + τ₀) φ :=
    funext (shiftedRadonSlice_apply f φ τ₀)
  rw [← hs_eq, hadamardFpInvSq_eq_integral_Ioi (s.smooth 2) s.integrable]
  let F : ℝ → ℂ := fun η ↦
    (radonTransform2D f (η + τ₀) φ + radonTransform2D f (-η + τ₀) φ -
      2 * radonTransform2D f (0 + τ₀) φ) / ((η : ℂ) ^ 2)
  have hF_eq : (fun η : ℝ ↦ ((s : ℝ → ℂ) η + (s : ℝ → ℂ) (-η) - 2 * (s : ℝ → ℂ) 0) /
      ((η : ℂ) ^ 2)) = F := funext fun η ↦ by dsimp only [F]; rw [hs_eq]
  have hF_int : IntegrableOn F (Set.Ioi 0) volume := by
    rw [← hF_eq]
    exact integrableOn_Ioi_symm_diff_div_sq (s.smooth 2) s.integrable
  rw [hF_eq, ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hF_int.mono_set Set.Ioc_subset_Ioi_self)
      (hF_int.mono_set (Set.Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1)))]
  have h_near : ‖∫ η in Set.Ioc (0 : ℝ) 1, F η‖ ≤ 2 * C₂ := by
    have hbd : ∀ η ∈ Set.Ioc (0 : ℝ) 1, ‖F η‖ ≤ 2 * C₂ := fun η hη ↦ by
      dsimp only [F]
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη.1,
        div_le_iff₀ (sq_pos_of_pos hη.1)]
      exact norm_shifted_radon_symm_diff_le f φ τ₀ hC₂_nn hC₂ ⟨hη.1.le, hη.2⟩
    calc ‖∫ η in Set.Ioc (0 : ℝ) 1, F η‖
        ≤ (2 * C₂) * volume.real (Set.Ioc (0 : ℝ) 1) :=
          norm_setIntegral_le_of_norm_le_const (by simp) hbd
      _ = 2 * C₂ := by simp [Measure.real, Real.volume_Ioc]
  have h_far : ‖∫ η in Set.Ioi (1 : ℝ), F η‖ ≤ 4 * C₀ := by
    have h0_le : ∀ t : ℝ, ‖radonTransform2D f t φ‖ ≤ C₀ := fun t ↦
      (hC₀ φ t).trans (div_le_self hC₀_nn (by linarith [sq_nonneg t]))
    have hdom : IntegrableOn (fun η : ℝ ↦ (4 * C₀) * η ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).const_mul (4 * C₀)
    have hle : ‖∫ η in Set.Ioi (1 : ℝ), F η‖ ≤
        ∫ η in Set.Ioi (1 : ℝ), (4 * C₀) * η ^ (-2 : ℝ) := by
      refine norm_integral_le_of_norm_le hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with η (hη : 1 < η)
      dsimp only [F]
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans hη),
        show η ^ (-2 : ℝ) = (η ^ 2)⁻¹ by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
            Real.rpow_natCast],
        ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg η)
      calc ‖radonTransform2D f (η + τ₀) φ + radonTransform2D f (-η + τ₀) φ -
              2 * radonTransform2D f (0 + τ₀) φ‖
          ≤ ‖radonTransform2D f (η + τ₀) φ + radonTransform2D f (-η + τ₀) φ‖ +
              ‖2 * radonTransform2D f (0 + τ₀) φ‖ := norm_sub_le _ _
        _ ≤ (‖radonTransform2D f (η + τ₀) φ‖ + ‖radonTransform2D f (-η + τ₀) φ‖) +
              2 * ‖radonTransform2D f (0 + τ₀) φ‖ := by
            rw [norm_mul, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
        _ ≤ (C₀ + C₀) + 2 * C₀ := by
            gcongr
            · exact h0_le (η + τ₀)
            · exact h0_le (-η + τ₀)
            · exact h0_le (0 + τ₀)
        _ = 4 * C₀ := by ring
    have hint_val : ∫ η in Set.Ioi (1 : ℝ), (4 * C₀) * η ^ (-2 : ℝ) = 4 * C₀ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
      norm_num [Real.rpow_neg_one]
    exact hle.trans_eq hint_val
  exact (norm_add_le _ _).trans (add_le_add h_near h_far)

private lemma norm_integral_Icc_inv_sub_I_mul_le {ε : ℝ} (hε : 0 < ε) :
    ‖∫ η in (-1 : ℝ)..(1 : ℝ), ((η : ℂ) - Complex.I * (ε : ℂ))⁻¹‖ ≤ Real.pi := by
  have heq : (fun η : ℝ ↦ ((η : ℂ) - Complex.I * (ε : ℂ))⁻¹) =
      fun η : ℝ ↦ ((η / (η ^ 2 + ε ^ 2) : ℝ) : ℂ) +
        Complex.I * ((ε / (η ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
    ext η
    have hden_r : η ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have hden_c : ((η : ℂ) - Complex.I * (ε : ℂ)) ≠ 0 := by
      intro h; have him := congrArg Complex.im h; simp at him; linarith
    have hden_c2 : ((η : ℂ) ^ 2 + (ε : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden_r
    push_cast
    field_simp [hden_c, hden_c2]
    linear_combination (ε : ℂ) ^ 2 * Complex.I_sq
  have hc_re : Continuous fun η : ℝ ↦ ((η / (η ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
    have : Continuous fun η : ℝ ↦ η / (η ^ 2 + ε ^ 2) :=
      continuous_id.div ((continuous_id.pow 2).add continuous_const) fun η ↦ by positivity
    exact Complex.continuous_ofReal.comp this
  have hc_im : Continuous fun η : ℝ ↦ Complex.I * ((ε / (η ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
    have : Continuous fun η : ℝ ↦ ε / (η ^ 2 + ε ^ 2) :=
      continuous_const.div ((continuous_id.pow 2).add continuous_const) fun η ↦ by positivity
    exact continuous_const.mul (Complex.continuous_ofReal.comp this)
  rw [heq, intervalIntegral.integral_add (hc_re.intervalIntegrable (-1) 1)
    (hc_im.intervalIntegrable (-1) 1)]
  have hodd : ∫ η in (-1 : ℝ)..(1 : ℝ), ((η / (η ^ 2 + ε ^ 2) : ℝ) : ℂ) = 0 := by
    have hodd_r : ∫ η in (-1 : ℝ)..(1 : ℝ), η / (η ^ 2 + ε ^ 2) = 0 := by
      have hf_odd : ∀ η : ℝ, (-η) / ((-η) ^ 2 + ε ^ 2) = -(η / (η ^ 2 + ε ^ 2)) := fun η ↦ by ring
      have h1 : ∫ η in (-1 : ℝ)..(1 : ℝ), (-η) / ((-η) ^ 2 + ε ^ 2) =
          ∫ η in (-1 : ℝ)..(1 : ℝ), η / (η ^ 2 + ε ^ 2) := by
        rw [intervalIntegral.integral_comp_neg (fun η : ℝ ↦ η / (η ^ 2 + ε ^ 2))]; simp
      have h2 : ∫ η in (-1 : ℝ)..(1 : ℝ), (-η) / ((-η) ^ 2 + ε ^ 2) =
          -(∫ η in (-1 : ℝ)..(1 : ℝ), η / (η ^ 2 + ε ^ 2)) := by
        simp_rw [hf_odd]; exact intervalIntegral.integral_neg
      linarith
    rw [intervalIntegral.integral_ofReal, hodd_r, Complex.ofReal_zero]
  rw [hodd, zero_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hpos_int : 0 ≤ ∫ η in (-1 : ℝ)..(1 : ℝ), ε / (η ^ 2 + ε ^ 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun η _ ↦ by positivity
  rw [abs_of_nonneg hpos_int]
  have hsub : ∀ η : ℝ, ε / (η ^ 2 + ε ^ 2) = ε⁻¹ * (1 + (η / ε) ^ 2)⁻¹ := fun η ↦ by
    field_simp [hε.ne']; ring
  simp_rw [hsub]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) hε.ne',
    smul_eq_mul, inv_mul_cancel_left₀ hε.ne', integral_inv_one_add_sq]
  linarith [(Real.arctan_lt_pi_div_two (1 / ε)).le, (Real.neg_pi_div_two_lt_arctan (-1 / ε)).le]

private lemma exists_uniform_pole_pairing_radon_bound
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (R : ℝ) :
    ∃ B ≥ 0, ∀ (ε : ℝ) (φ τ₀ : ℝ), 0 < ε → |τ₀| ≤ R →
      ‖∫ η : ℝ, radonTransform2D f (η + τ₀) φ * lambdaPoleRegKernel ε η‖ ≤ B := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_uniform_deriv_radonTransform2D_div_one_add_sq_bound f
  obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
    exists_uniform_iteratedDeriv_two_radonTransform2D_div_one_add_sq_bound f
  let M₁ : ℝ := 2 * (1 + R ^ 2) * C₁
  refine ⟨2 * C₂ + Real.pi * C₁ + Real.pi * M₁, by positivity, fun ε φ τ₀ hε hτ₀ ↦ ?_⟩
  let s : 𝓢(ℝ, ℂ) := shiftedRadonSlice f φ τ₀
  have hs_eq : (s : ℝ → ℂ) = fun η : ℝ ↦ radonTransform2D f (η + τ₀) φ :=
    funext (shiftedRadonSlice_apply f φ τ₀)
  have hslice_c2 : ContDiff ℝ 2 (fun t : ℝ ↦ radonTransform2D f t φ) :=
    (contDiff_radonTransform2D_slice f φ).of_le (by norm_num)
  have h1 : ContDiff ℝ 1 (deriv (s : ℝ → ℂ)) := (contDiff_succ_iff_deriv.mp (s.smooth 2)).2.2
  have h1' : ContDiff ℝ 1 (deriv (fun t : ℝ ↦ radonTransform2D f t φ)) :=
    (contDiff_succ_iff_deriv.mp hslice_c2).2.2
  have hderiv_eq : deriv (s : ℝ → ℂ) =
      fun η : ℝ ↦ deriv (fun t : ℝ ↦ radonTransform2D f t φ) (η + τ₀) := by
    rw [hs_eq]
    exact funext fun η ↦ deriv_comp_add_const_eq (hslice_c2.differentiable (by simp)) η τ₀
  have hsec_bd : ∀ η : ℝ, ‖deriv (deriv (s : ℝ → ℂ)) η‖ ≤ C₂ := fun η ↦ by
    rw [hderiv_eq, deriv_comp_add_const_eq (h1'.differentiable one_ne_zero) η τ₀,
      ← iteratedDeriv_one]
    have h2 : iteratedDeriv 1 (deriv fun t : ℝ ↦ radonTransform2D f t φ) (η + τ₀) =
        iteratedDeriv 2 (fun t : ℝ ↦ radonTransform2D f t φ) (η + τ₀) :=
      congrFun (iteratedDeriv_succ' (n := 1)).symm (η + τ₀)
    rw [h2]
    exact (hC₂ φ (η + τ₀)).trans (div_le_self hC₂_nn (by linarith [sq_nonneg (η + τ₀)]))
  have hlip : ∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖deriv (s : ℝ → ℂ) η - deriv (s : ℝ → ℂ) 0‖ ≤ C₂ * |η| :=
    fun η hη ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (-1 : ℝ) 1) (C := C₂)
        (x := 0) (y := η) (fun u _ ↦ (h1.differentiable one_ne_zero u).hasDerivAt.differentiableAt)
        (fun u _ ↦ hsec_bd u) (convex_Icc (-1 : ℝ) 1) ⟨by norm_num, by norm_num⟩ hη
      simpa [sub_zero, Real.norm_eq_abs] using hmvt
  have hderiv_le : ∀ η : ℝ, ‖deriv (s : ℝ → ℂ) η‖ ≤ M₁ / (1 + η ^ 2) := fun η ↦ by
    rw [hderiv_eq]
    have hτ_sq : τ₀ ^ 2 ≤ R ^ 2 := by
      have h := sq_le_sq.mpr (hτ₀.trans (le_abs_self R))
      simpa [sq_abs] using h
    have hpoly : 1 + η ^ 2 ≤ 2 * (1 + R ^ 2) * (1 + (η + τ₀) ^ 2) := by
      have h1 : 1 + η ^ 2 ≤ 2 * (1 + τ₀ ^ 2) * (1 + (η + τ₀) ^ 2) := by
        nlinarith [sq_nonneg (η + 2 * τ₀), sq_nonneg (τ₀ * (η + τ₀))]
      have h2 : 2 * (1 + τ₀ ^ 2) * (1 + (η + τ₀) ^ 2) ≤
          2 * (1 + R ^ 2) * (1 + (η + τ₀) ^ 2) := by
        gcongr
      exact h1.trans h2
    calc ‖deriv (fun t : ℝ ↦ radonTransform2D f t φ) (η + τ₀)‖
        ≤ C₁ / (1 + (η + τ₀) ^ 2) := hC₁ φ (η + τ₀)
      _ ≤ M₁ / (1 + η ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          dsimp only [M₁]
          calc C₁ * (1 + η ^ 2)
              ≤ C₁ * (2 * (1 + R ^ 2) * (1 + (η + τ₀) ^ 2)) :=
                mul_le_mul_of_nonneg_left hpoly hC₁_nn
            _ = 2 * (1 + R ^ 2) * C₁ * (1 + (η + τ₀) ^ 2) := by ring
  have hderiv_int : Integrable (deriv (s : ℝ → ℂ)) volume :=
    (integrable_inv_one_add_sq.const_mul M₁).mono' h1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun η ↦ (hderiv_le η).trans_eq (div_eq_mul_inv M₁ _))
  have htop : Tendsto (s : ℝ → ℂ) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := s.decay' 1 0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul C))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    have h := hC η
    rw [pow_one, Real.norm_eq_abs, abs_of_pos hη, norm_iteratedFDeriv_zero] at h
    exact ((le_div_iff₀' hη).mpr h).trans_eq (div_eq_mul_inv C η)
  have hbot : Tendsto (s : ℝ → ℂ) atBot (𝓝 0) := by
    obtain ⟨C, hC⟩ := s.decay' 1 0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using tendsto_inv_atBot_zero.neg.const_mul C))
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with η hη
    have h := hC η
    rw [pow_one, Real.norm_eq_abs, abs_of_neg hη, norm_iteratedFDeriv_zero] at h
    exact ((le_div_iff₀' (neg_pos.mpr hη)).mpr h).trans_eq (by rw [div_eq_mul_inv, inv_neg]; ring)
  have hrew_lhs :
      (fun η : ℝ ↦ radonTransform2D f (η + τ₀) φ * lambdaPoleRegKernel ε η) =
        fun η : ℝ ↦ (s : ℝ → ℂ) η * lambdaPoleRegKernel ε η :=
    funext fun η ↦ by rw [hs_eq]
  rw [hrew_lhs,
    integral_mul_lambdaPoleRegKernel_eq (s.smooth 2) s.integrable hderiv_int htop hbot hε,
    norm_neg]
  have hden_ne : ∀ η : ℝ, ((η : ℂ) - Complex.I * (ε : ℂ)) ≠ 0 := fun η h ↦ by
    have him := congrArg Complex.im h; simp at him; linarith
  have hden_ge_abs : ∀ η : ℝ, |η| ≤ ‖(η : ℂ) - Complex.I * (ε : ℂ)‖ := fun η ↦ by
    have hre : |((η : ℂ) - Complex.I * (ε : ℂ)).re| = |η| := by simp
    calc |η| = |((η : ℂ) - Complex.I * (ε : ℂ)).re| := hre.symm
      _ ≤ ‖(η : ℂ) - Complex.I * (ε : ℂ)‖ := Complex.abs_re_le_norm _
  have hden_ge_eps : ∀ η : ℝ, ε ≤ ‖(η : ℂ) - Complex.I * (ε : ℂ)‖ := fun η ↦ by
    have him : |((η : ℂ) - Complex.I * (ε : ℂ)).im| = ε := by simp [abs_of_pos hε]
    calc ε = |((η : ℂ) - Complex.I * (ε : ℂ)).im| := him.symm
      _ ≤ ‖(η : ℂ) - Complex.I * (ε : ℂ)‖ := Complex.abs_im_le_norm _
  let I : Set ℝ := Set.Icc (-1 : ℝ) 1
  let G : ℝ → ℂ := fun η ↦ deriv (s : ℝ → ℂ) η / ((η : ℂ) - Complex.I * (ε : ℂ))
  have hG_int : Integrable G volume := by
    refine (hderiv_int.norm.const_mul ε⁻¹).mono'
      (h1.continuous.div
        (Complex.continuous_ofReal.sub continuous_const) hden_ne).aestronglyMeasurable
      (Eventually.of_forall fun η ↦ ?_)
    rw [norm_div, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (hden_ge_eps η)) (norm_nonneg _)
  rw [← integral_add_compl (measurableSet_Icc : MeasurableSet I) hG_int]
  have h_near : ‖∫ η in I, G η‖ ≤ 2 * C₂ + Real.pi * C₁ := by
    have hsplit : ∀ η : ℝ, G η =
        (deriv (s : ℝ → ℂ) η - deriv (s : ℝ → ℂ) 0) / ((η : ℂ) - Complex.I * (ε : ℂ)) +
          deriv (s : ℝ → ℂ) 0 * ((η : ℂ) - Complex.I * (ε : ℂ))⁻¹ := fun η ↦ by
      dsimp only [G]; rw [sub_div, div_eq_mul_inv]; ring
    have hc_diff : Continuous fun η : ℝ ↦
        (deriv (s : ℝ → ℂ) η - deriv (s : ℝ → ℂ) 0) / ((η : ℂ) - Complex.I * (ε : ℂ)) :=
      (h1.continuous.sub continuous_const).div
        (Complex.continuous_ofReal.sub continuous_const) hden_ne
    have hc_pole : Continuous fun η : ℝ ↦
        deriv (s : ℝ → ℂ) 0 * ((η : ℂ) - Complex.I * (ε : ℂ))⁻¹ :=
      continuous_const.mul ((Complex.continuous_ofReal.sub continuous_const).inv₀ hden_ne)
    rw [setIntegral_congr_fun measurableSet_Icc fun η _ ↦ hsplit η,
      integral_add hc_diff.continuousOn.integrableOn_Icc hc_pole.continuousOn.integrableOn_Icc]
    have h_lip_bd : ‖∫ η in I,
        (deriv (s : ℝ → ℂ) η - deriv (s : ℝ → ℂ) 0) /
          ((η : ℂ) - Complex.I * (ε : ℂ))‖ ≤ 2 * C₂ := by
      have hbd : ∀ η ∈ I,
          ‖(deriv (s : ℝ → ℂ) η - deriv (s : ℝ → ℂ) 0) /
            ((η : ℂ) - Complex.I * (ε : ℂ))‖ ≤ C₂ :=
        fun η hη ↦ by
          rw [norm_div]
          by_cases hη0 : η = 0
          · subst hη0; simp [hC₂_nn]
          · have habs_pos : 0 < |η| := abs_pos.mpr hη0
            calc ‖deriv (s : ℝ → ℂ) η - deriv (s : ℝ → ℂ) 0‖ /
                  ‖(η : ℂ) - Complex.I * (ε : ℂ)‖
                ≤ ‖deriv (s : ℝ → ℂ) η - deriv (s : ℝ → ℂ) 0‖ / |η| :=
                  div_le_div_of_nonneg_left (norm_nonneg _) habs_pos (hden_ge_abs η)
              _ ≤ (C₂ * |η|) / |η| :=
                  div_le_div_of_nonneg_right (hlip η hη) habs_pos.le
              _ = C₂ := mul_div_cancel_right₀ C₂ habs_pos.ne'
      calc ‖∫ η in I,
            (deriv (s : ℝ → ℂ) η - deriv (s : ℝ → ℂ) 0) / ((η : ℂ) - Complex.I * (ε : ℂ))‖
          ≤ C₂ * volume.real I := norm_setIntegral_le_of_norm_le_const (by simp [I]) hbd
        _ = 2 * C₂ := by
            dsimp only [I]; simp [Measure.real, Real.volume_Icc]; ring
    have h_pole_bd : ‖∫ η in I, deriv (s : ℝ → ℂ) 0 * ((η : ℂ) - Complex.I * (ε : ℂ))⁻¹‖ ≤
        Real.pi * C₁ := by
      dsimp only [I]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_const_mul, norm_mul, mul_comm]
      have hd0 : ‖deriv (s : ℝ → ℂ) 0‖ ≤ C₁ := by
        rw [hderiv_eq]; dsimp only; rw [zero_add]
        exact (hC₁ φ τ₀).trans (div_le_self hC₁_nn (by linarith [sq_nonneg τ₀]))
      exact mul_le_mul (norm_integral_Icc_inv_sub_I_mul_le hε) hd0 (norm_nonneg _) Real.pi_pos.le
    exact (norm_add_le _ _).trans (add_le_add h_lip_bd h_pole_bd)
  have h_far : ‖∫ η in Iᶜ, G η‖ ≤ Real.pi * M₁ := by
    have hdom : IntegrableOn (fun η : ℝ ↦ M₁ * (1 + η ^ 2)⁻¹) Iᶜ volume :=
      (integrable_inv_one_add_sq.const_mul M₁).integrableOn
    have hle : ‖∫ η in Iᶜ, G η‖ ≤ ∫ η in Iᶜ, M₁ * (1 + η ^ 2)⁻¹ := by
      refine norm_integral_le_of_norm_le hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with η (hη : η ∉ I)
      have habs_gt : 1 < |η| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hη
        rcases hη with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      dsimp only [G]
      rw [norm_div, ← div_eq_mul_inv]
      exact (div_le_self (norm_nonneg _) (habs_gt.le.trans (hden_ge_abs η))).trans (hderiv_le η)
    have hpi : ∫ η : ℝ, (1 + η ^ 2)⁻¹ = Real.pi := by
      have h1 := intervalIntegral_tendsto_integral integrable_inv_one_add_sq
        tendsto_neg_atTop_atBot tendsto_id
      have h2 : Tendsto (fun n : ℝ ↦ ∫ x in (-n)..n, (1 + x ^ 2)⁻¹) atTop (𝓝 Real.pi) := by
        simp_rw [integral_inv_one_add_sq]
        simpa [sub_neg_eq_add, add_halves] using
          (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).sub
            ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp tendsto_neg_atTop_atBot)
      exact tendsto_nhds_unique h1 h2
    have hfull : ∫ η in Iᶜ, M₁ * (1 + η ^ 2)⁻¹ ≤ Real.pi * M₁ := by
      calc ∫ η in Iᶜ, M₁ * (1 + η ^ 2)⁻¹
          ≤ ∫ η : ℝ, M₁ * (1 + η ^ 2)⁻¹ :=
            setIntegral_le_integral (integrable_inv_one_add_sq.const_mul M₁)
              (Eventually.of_forall fun _ ↦ by positivity)
        _ = Real.pi * M₁ := by rw [integral_const_mul, hpi]; ring
    exact hle.trans hfull
  calc ‖(∫ η in I, G η) + ∫ η in Iᶜ, G η‖
      ≤ ‖∫ η in I, G η‖ + ‖∫ η in Iᶜ, G η‖ := norm_add_le _ _
    _ ≤ (2 * C₂ + Real.pi * C₁) + Real.pi * M₁ := add_le_add h_near h_far
    _ = 2 * C₂ + Real.pi * C₁ + Real.pi * M₁ := by ring

/-- Continuity in $\varphi$ of the radial derivative evaluated along
$\langle \vec{\mathbf{n}}_\varphi, \vec{\mathbf{x}}\rangle$. -/
theorem continuous_deriv_radon_along_dir (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous fun φ : ℝ ↦ deriv (fun t : ℝ ↦ radonTransform2D f t φ) ⟪radonDir φ, x⟫_ℝ := by
  let F : ℝ × ℝ → ℂ := fun p ↦ deriv (fun t : ℝ ↦ radonTransform2D f t p.2) p.1
  let g : ℝ → ℝ × ℝ := fun ψ ↦ (⟪radonDir ψ, x⟫_ℝ, ψ)
  have hF : Continuous F := continuous_uncurry_deriv_radonTransform2D f
  have hg : Continuous g :=
    (continuous_inner.comp (continuous_radonDir.prodMk continuous_const)).prodMk continuous_id
  exact Continuous.comp (g := F) (f := g) hF hg

private lemma continuous_hadamardFpInvSqTrunc_radon
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (x : EuclideanSpace ℝ (Fin 2))
    {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun φ : ℝ ↦
      hadamardFpInvSqTrunc (fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ) δ := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_uniform_radonTransform2D_div_one_add_sq_bound f
  let S : Set ℝ := {η : ℝ | δ < |η|}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_abs).measurableSet
  let M₀ : ℝ := 2 * (1 + ‖x‖ ^ 2) * C₀ * (δ ^ 2)⁻¹
  have hcont_int : Continuous fun φ : ℝ ↦
      ∫ η in S, radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ / ((η : ℂ) ^ 2) := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun η : ℝ ↦ M₀ * (1 + η ^ 2)⁻¹) ?_ ?_
      (integrable_inv_one_add_sq.const_mul M₀).integrableOn ?_
    · intro φ
      have hmeas_num : Measurable fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ :=
        ((continuous_radonTransform2D_slice f φ).comp
          (continuous_id.add continuous_const)).measurable
      have hmeas_den : Measurable fun η : ℝ ↦ ((η : ℂ) ^ 2)⁻¹ :=
        (Complex.continuous_ofReal.pow 2).measurable.inv
      exact ((hmeas_num.mul hmeas_den).aestronglyMeasurable.restrict).congr
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    · intro φ
      filter_upwards [ae_restrict_mem hS] with η (hη : δ < |η|)
      have hτ_le : |⟪radonDir φ, x⟫_ℝ| ≤ ‖x‖ := by
        simpa [norm_radonDir] using abs_real_inner_le_norm (radonDir φ) x
      have hτ_sq : ⟪radonDir φ, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
        have h := sq_le_sq.mpr (hτ_le.trans (le_abs_self ‖x‖))
        simpa [sq_abs] using h
      have hpoly : 1 + η ^ 2 ≤
          2 * (1 + ‖x‖ ^ 2) * (1 + (η + ⟪radonDir φ, x⟫_ℝ) ^ 2) := by
        have h1 : 1 + η ^ 2 ≤
            2 * (1 + ⟪radonDir φ, x⟫_ℝ ^ 2) * (1 + (η + ⟪radonDir φ, x⟫_ℝ) ^ 2) := by
          nlinarith [sq_nonneg (η + 2 * ⟪radonDir φ, x⟫_ℝ),
            sq_nonneg (⟪radonDir φ, x⟫_ℝ * (η + ⟪radonDir φ, x⟫_ℝ))]
        have h2 : 2 * (1 + ⟪radonDir φ, x⟫_ℝ ^ 2) * (1 + (η + ⟪radonDir φ, x⟫_ℝ) ^ 2) ≤
            2 * (1 + ‖x‖ ^ 2) * (1 + (η + ⟪radonDir φ, x⟫_ℝ) ^ 2) := by
          gcongr
        exact h1.trans h2
      have hnum : ‖radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ‖ ≤
          (2 * (1 + ‖x‖ ^ 2) * C₀) / (1 + η ^ 2) := by
        calc ‖radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ‖
            ≤ C₀ / (1 + (η + ⟪radonDir φ, x⟫_ℝ) ^ 2) := hC₀ φ (η + ⟪radonDir φ, x⟫_ℝ)
          _ ≤ (2 * (1 + ‖x‖ ^ 2) * C₀) / (1 + η ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              calc C₀ * (1 + η ^ 2)
                  ≤ C₀ * (2 * (1 + ‖x‖ ^ 2) * (1 + (η + ⟪radonDir φ, x⟫_ℝ) ^ 2)) :=
                    mul_le_mul_of_nonneg_left hpoly hC₀_nn
                _ = 2 * (1 + ‖x‖ ^ 2) * C₀ * (1 + (η + ⟪radonDir φ, x⟫_ℝ) ^ 2) := by ring
      have hden : ‖((η : ℂ) ^ 2)‖⁻¹ ≤ (δ ^ 2)⁻¹ := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hη.le 2)
      rw [norm_div, div_eq_mul_inv]
      calc ‖radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ‖ * ‖((η : ℂ) ^ 2)‖⁻¹
          ≤ ((2 * (1 + ‖x‖ ^ 2) * C₀) / (1 + η ^ 2)) * (δ ^ 2)⁻¹ :=
            mul_le_mul hnum hden (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
        _ = M₀ * (1 + η ^ 2)⁻¹ := by dsimp only [M₀]; ring
    · filter_upwards [ae_restrict_mem hS] with η _
      have hF : Continuous fun p : ℝ × ℝ ↦ radonTransform2D f p.1 p.2 :=
        continuous_uncurry_radonTransform2D f
      have hg : Continuous fun φ : ℝ ↦ (η + ⟪radonDir φ, x⟫_ℝ, φ) :=
        (continuous_const.add
          (continuous_inner.comp (continuous_radonDir.prodMk continuous_const))).prodMk
          continuous_id
      exact (Continuous.comp hF hg).div_const ((η : ℂ) ^ 2)
  have hcont_sub : Continuous fun φ : ℝ ↦
      (2 : ℂ) * radonTransform2D f (0 + ⟪radonDir φ, x⟫_ℝ) φ / (δ : ℂ) := by
    have hF : Continuous fun p : ℝ × ℝ ↦ radonTransform2D f p.1 p.2 :=
      continuous_uncurry_radonTransform2D f
    have hg : Continuous fun φ : ℝ ↦ (0 + ⟪radonDir φ, x⟫_ℝ, φ) :=
      (continuous_const.add
        (continuous_inner.comp (continuous_radonDir.prodMk continuous_const))).prodMk
        continuous_id
    exact (continuous_const.mul (Continuous.comp hF hg)).div_const _
  simp_rw [hadamardFpInvSqTrunc_def]
  exact hcont_int.sub hcont_sub

/-- Strong measurability in $\varphi$ of the Hadamard finite part of shifted Radon slices. -/
theorem aestronglyMeasurable_hadamardFpInvSq_radon
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (x : EuclideanSpace ℝ (Fin 2)) (μ : Measure ℝ) :
    AEStronglyMeasurable
      (fun φ : ℝ ↦
        hadamardFpInvSq (fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ)) μ := by
  let u : ℕ → ℝ → ℂ := fun n φ ↦
    hadamardFpInvSqTrunc (fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ)
      (1 / ((n : ℝ) + 1))
  have hu_meas : ∀ n : ℕ, AEStronglyMeasurable (u n) μ := fun n ↦
    (continuous_hadamardFpInvSqTrunc_radon f x
      (div_pos one_pos (by positivity))).aestronglyMeasurable
  have hu_lim : ∀ φ : ℝ, Tendsto (fun n : ℕ ↦ u n φ) atTop
      (𝓝 (hadamardFpInvSq (fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ))) := fun φ ↦ by
    let s : 𝓢(ℝ, ℂ) := shiftedRadonSlice f φ ⟪radonDir φ, x⟫_ℝ
    have hs_eq : (s : ℝ → ℂ) = fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ :=
      funext (shiftedRadonSlice_apply f φ ⟪radonDir φ, x⟫_ℝ)
    have hfp : HasHadamardFpInvSq (fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ)
        (hadamardFpInvSq (fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ)) := by
      rw [← hs_eq]
      exact (hasHadamardFpInvSq_of_contDiff (s.smooth 2) s.integrable).hadamardFpInvSq_eq ▸
        hasHadamardFpInvSq_of_contDiff (s.smooth 2) s.integrable
    rw [hasHadamardFpInvSq_def] at hfp
    have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun _ ↦ div_pos one_pos (by positivity))
    exact hfp.comp hseq
  exact aestronglyMeasurable_of_tendsto_ae atTop hu_meas (Eventually.of_forall hu_lim)

/-- Fubini factorization (`\label{Inv-F-t-2-3}`) equating `radonInvReg f μ ε x` with the
$\varepsilon$-damped polar 2D Fourier integral for $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$ and
any angular measure $\mu$. -/
theorem radonInvReg_eq_polar_fourier_integral
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (μ : Measure ℝ)
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin 2)) :
    radonInvReg f μ ε x =
      ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
        ∫ φ : ℝ,
          (∫ lam in Set.Ioi (0 : ℝ),
            (lam : ℂ) *
              Complex.exp (Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ) -
                (ε : ℂ) * (lam : ℂ)) *
              fourier2DPolar f lam φ) ∂μ := by
  obtain ⟨C₀, _, hC₀⟩ := exists_uniform_radonTransform2D_div_one_add_sq_bound f
  rw [radonInvReg_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
  dsimp only
  let τ₀ : ℝ := ⟪radonDir φ, x⟫_ℝ
  let H : ℝ × ℝ → ℂ := fun p ↦
    radonTransform2D f (p.1 + τ₀) φ *
      ((p.2 : ℂ) * Complex.exp (-Complex.I * (p.2 : ℂ) * ((p.1 : ℂ) - Complex.I * (ε : ℂ))))
  have hH_cont : Continuous H := by
    have h1 : Continuous fun p : ℝ × ℝ ↦ radonTransform2D f (p.1 + τ₀) φ :=
      (continuous_radonTransform2D_slice f φ).comp (continuous_fst.add continuous_const)
    exact h1.mul (by fun_prop)
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      (C₀ * (1 + (p.1 + τ₀) ^ 2)⁻¹) * (p.2 * Real.exp (-ε * p.2)))
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have h1 : Integrable (fun η : ℝ ↦ C₀ * (1 + (η + τ₀) ^ 2)⁻¹) volume :=
      (integrable_inv_one_add_sq.comp_add_right τ₀).const_mul C₀
    have h2 : Integrable (fun lam : ℝ ↦ lam * Real.exp (-ε * lam))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hc : Continuous fun lam : ℝ ↦ lam * Real.exp (-ε * lam) := by fun_prop
      refine ((integrableOn_exp_mul_Ioi (by linarith : -(ε / 2) < 0) 0).const_mul (2 / ε)).mono'
        hc.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hlam (Real.exp_pos _))]
      have hmul : (ε / 2) * lam ≤ Real.exp ((ε / 2) * lam) := by
        linarith [Real.add_one_le_exp ((ε / 2) * lam)]
      calc lam * Real.exp (-ε * lam)
          = (2 / ε) * ((ε / 2) * lam) * Real.exp (-ε * lam) := by field_simp [hε.ne']
        _ ≤ (2 / ε) * Real.exp ((ε / 2) * lam) * Real.exp (-ε * lam) := by gcongr
        _ = (2 / ε) * Real.exp (-(ε / 2) * lam) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    exact h1.mul_prod h2
  have hH_int : Integrable (Function.uncurry fun η lam ↦ H (η, lam))
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine hdom.mono' hH_cont.aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume)
      (ν := volume.restrict (Set.Ioi (0 : ℝ)))).ae (ae_restrict_mem measurableSet_Ioi)] with p
      (hp : 0 < p.2)
    change ‖H p‖ ≤ _
    dsimp only [H]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, Complex.norm_exp]
    have hre : (-Complex.I * (p.2 : ℂ) * ((p.1 : ℂ) - Complex.I * (ε : ℂ))).re = -ε * p.2 := by
      simp [Complex.mul_re]; ring
    rw [hre]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hp.le (Real.exp_pos _).le)
    exact (hC₀ φ (p.1 + τ₀)).trans_eq (div_eq_mul_inv C₀ _)
  have h_lhs :
      (∫ η : ℝ, radonTransform2D f (η + τ₀) φ * lambdaPoleRegKernel ε η) =
        ∫ η : ℝ, ∫ lam in Set.Ioi (0 : ℝ), H (η, lam) := by
    congr 1 with η
    rw [lambdaPoleRegKernel_def, ← integral_const_mul]
  rw [h_lhs, integral_integral_swap hH_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
  have h_shift :
      (∫ η : ℝ, H (η, lam)) =
        (lam : ℂ) *
          Complex.exp (Complex.I * (lam : ℂ) * (τ₀ : ℂ) - (ε : ℂ) * (lam : ℂ)) *
          ∫ τ : ℝ, radonTransform2D f τ φ * Complex.exp (-Complex.I * (τ : ℂ) * (lam : ℂ)) := by
    have hrew : (fun η : ℝ ↦ H (η, lam)) =
        fun η : ℝ ↦
          ((lam : ℂ) *
            Complex.exp (Complex.I * (lam : ℂ) * (τ₀ : ℂ) - (ε : ℂ) * (lam : ℂ))) *
            (radonTransform2D f (η + τ₀) φ *
              Complex.exp (-Complex.I * ((η + τ₀ : ℝ) : ℂ) * (lam : ℂ))) := by
      ext η; dsimp only [H]
      have hexp :
          Complex.exp (-Complex.I * (lam : ℂ) * ((η : ℂ) - Complex.I * (ε : ℂ))) =
            Complex.exp (Complex.I * (lam : ℂ) * (τ₀ : ℂ) - (ε : ℂ) * (lam : ℂ)) *
              Complex.exp (-Complex.I * ((η + τ₀ : ℝ) : ℂ) * (lam : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
      rw [hexp]; ring
    rw [hrew, integral_const_mul,
      integral_add_right_eq_self
        (fun τ : ℝ ↦ radonTransform2D f τ φ * Complex.exp (-Complex.I * (τ : ℂ) * (lam : ℂ))) τ₀]
  rw [h_shift, fourier2DPolar_eq_angularFourier1D f.integrable lam φ]

/-- Universal Sokhotski--Plemelj decomposition (`\label{Inv-R-F-1}`, `\label{Inv-F-t-2-4-S2}`,
`\label{Inv-F-t-2-4-A2}`): for every $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$, every finite
angular integration measure $\mu$, and every $x \in \mathbb{R}^2$,
$\lim_{\varepsilon \to 0^+} F_\varepsilon(x) = F_S(x) + F_A(x)$. -/
theorem tendsto_radonInvReg
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun ε : ℝ ↦ radonInvReg f μ ε x) (𝓝[>] 0)
      (𝓝 (radonInvSymm f μ x + radonInvAntiSymm f μ x)) := by
  obtain ⟨B, _, hB⟩ := exists_uniform_pole_pairing_radon_bound f ‖x‖
  let g : ℝ → ℝ → ℂ := fun ε φ ↦
    ∫ η : ℝ, radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ * lambdaPoleRegKernel ε η
  let g₀ : ℝ → ℂ := fun φ ↦
    -hadamardFpInvSq (fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ) -
      Complex.I * (Real.pi : ℂ) * deriv (fun t : ℝ ↦ radonTransform2D f t φ) ⟪radonDir φ, x⟫_ℝ
  have hg_lim : ∀ φ : ℝ, Tendsto (fun ε : ℝ ↦ g ε φ) (𝓝[>] 0) (𝓝 (g₀ φ)) := fun φ ↦ by
    let s : 𝓢(ℝ, ℂ) := shiftedRadonSlice f φ ⟪radonDir φ, x⟫_ℝ
    have hs_eq : (s : ℝ → ℂ) = fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ :=
      funext (shiftedRadonSlice_apply f φ ⟪radonDir φ, x⟫_ℝ)
    have hlim := tendsto_integral_schwartz_mul_lambdaPoleRegKernel s
    rw [deriv_shiftedRadonSlice_zero, hs_eq] at hlim
    exact hlim
  have hg_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (g ε) μ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hcont : Continuous (g ε) := by
      obtain ⟨C₀, _, hC₀⟩ := exists_uniform_radonTransform2D_div_one_add_sq_bound f
      let M₀ : ℝ := 2 * (1 + ‖x‖ ^ 2) * C₀ * (ε ^ 2)⁻¹
      refine MeasureTheory.continuous_of_dominated
        (bound := fun η : ℝ ↦ M₀ * (1 + η ^ 2)⁻¹) ?_ ?_
        (integrable_inv_one_add_sq.const_mul M₀) ?_
      · intro φ
        exact (((continuous_radonTransform2D_slice f φ).comp
          (continuous_id.add continuous_const)).mul
          (continuous_lambdaPoleRegKernel hε)).aestronglyMeasurable
      · intro φ
        refine Eventually.of_forall fun η ↦ ?_
        have hτ_le : |⟪radonDir φ, x⟫_ℝ| ≤ ‖x‖ := by
          simpa [norm_radonDir] using abs_real_inner_le_norm (radonDir φ) x
        have hτ_sq : ⟪radonDir φ, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
          have h := sq_le_sq.mpr (hτ_le.trans (le_abs_self ‖x‖))
          simpa [sq_abs] using h
        have hpoly : 1 + η ^ 2 ≤
            2 * (1 + ‖x‖ ^ 2) * (1 + (η + ⟪radonDir φ, x⟫_ℝ) ^ 2) := by
          have h1 : 1 + η ^ 2 ≤
              2 * (1 + ⟪radonDir φ, x⟫_ℝ ^ 2) * (1 + (η + ⟪radonDir φ, x⟫_ℝ) ^ 2) := by
            nlinarith [sq_nonneg (η + 2 * ⟪radonDir φ, x⟫_ℝ),
              sq_nonneg (⟪radonDir φ, x⟫_ℝ * (η + ⟪radonDir φ, x⟫_ℝ))]
          have h2 : 2 * (1 + ⟪radonDir φ, x⟫_ℝ ^ 2) * (1 + (η + ⟪radonDir φ, x⟫_ℝ) ^ 2) ≤
              2 * (1 + ‖x‖ ^ 2) * (1 + (η + ⟪radonDir φ, x⟫_ℝ) ^ 2) := by
            gcongr
          exact h1.trans h2
        rw [norm_mul]
        have hrad_le : ‖radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ‖ ≤
            C₀ * (1 + (η + ⟪radonDir φ, x⟫_ℝ) ^ 2)⁻¹ :=
          (hC₀ φ _).trans_eq (div_eq_mul_inv C₀ _)
        calc ‖radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ‖ * ‖lambdaPoleRegKernel ε η‖
            ≤ (C₀ * (1 + (η + ⟪radonDir φ, x⟫_ℝ) ^ 2)⁻¹) * (ε ^ 2)⁻¹ :=
              mul_le_mul hrad_le (norm_lambdaPoleRegKernel_le hε η) (norm_nonneg _)
                (by positivity)
          _ ≤ M₀ * (1 + η ^ 2)⁻¹ := by
              rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv,
                div_le_div_iff₀ (by positivity) (by positivity)]
              dsimp only [M₀]
              have hC₀_nn : 0 ≤ C₀ := by
                have h := hC₀ 0 0; norm_num at h; exact le_trans (norm_nonneg _) h
              calc C₀ * (1 + η ^ 2)
                  ≤ C₀ * (2 * (1 + ‖x‖ ^ 2) * (1 + (η + ⟪radonDir φ, x⟫_ℝ) ^ 2)) :=
                    mul_le_mul_of_nonneg_left hpoly hC₀_nn
                _ = 2 * (1 + ‖x‖ ^ 2) * C₀ * (ε ^ 2)⁻¹ *
                      ((1 + (η + ⟪radonDir φ, x⟫_ℝ) ^ 2) * ε ^ 2) := by
                    have hε2 : (ε ^ 2)⁻¹ * ε ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
                    linear_combination
                      (2 * (1 + ‖x‖ ^ 2) * C₀ * (1 + (η + ⟪radonDir φ, x⟫_ℝ) ^ 2)) * hε2.symm
      · refine Eventually.of_forall fun η ↦ ?_
        have hF : Continuous fun p : ℝ × ℝ ↦ radonTransform2D f p.1 p.2 :=
          continuous_uncurry_radonTransform2D f
        have hg' : Continuous fun φ : ℝ ↦ (η + ⟪radonDir φ, x⟫_ℝ, φ) :=
          (continuous_const.add
            (continuous_inner.comp (continuous_radonDir.prodMk continuous_const))).prodMk
            continuous_id
        exact (Continuous.comp hF hg').mul continuous_const
    exact hcont.aestronglyMeasurable
  have hg_bd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ φ : ℝ ∂μ, ‖g ε φ‖ ≤ B := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine Eventually.of_forall fun φ ↦ hB ε φ ⟪radonDir φ, x⟫_ℝ hε ?_
    simpa [norm_radonDir] using abs_real_inner_le_norm (radonDir φ) x
  have hint_dom := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ B)
    hg_meas hg_bd (integrable_const B) (Eventually.of_forall hg_lim)
  have hmeas_fp : Integrable
      (fun φ : ℝ ↦ hadamardFpInvSq (fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ))
      μ := by
    obtain ⟨Bfp, _, hBfp⟩ := exists_uniform_hadamardFpInvSq_radon_bound f
    exact (integrable_const Bfp).mono' (aestronglyMeasurable_hadamardFpInvSq_radon f x μ)
      (Eventually.of_forall fun φ ↦ hBfp φ ⟪radonDir φ, x⟫_ℝ)
  have hmeas_der : Integrable
      (fun φ : ℝ ↦ deriv (fun t : ℝ ↦ radonTransform2D f t φ) ⟪radonDir φ, x⟫_ℝ) μ := by
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_uniform_deriv_radonTransform2D_div_one_add_sq_bound f
    exact (integrable_const C₁).mono'
      (continuous_deriv_radon_along_dir f x).aestronglyMeasurable
      (Eventually.of_forall fun φ ↦
        (hC₁ φ _).trans (div_le_self hC₁_nn (by linarith [sq_nonneg ⟪radonDir φ, x⟫_ℝ])))
  have hlim_eq :
      ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * ∫ φ : ℝ, g₀ φ ∂μ =
        radonInvSymm f μ x + radonInvAntiSymm f μ x := by
    have hsplit : (∫ φ : ℝ, g₀ φ ∂μ) =
        -(∫ φ : ℝ, hadamardFpInvSq (fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ) ∂μ) -
          Complex.I * (Real.pi : ℂ) *
            ∫ φ : ℝ, deriv (fun t : ℝ ↦ radonTransform2D f t φ) ⟪radonDir φ, x⟫_ℝ ∂μ := by
      have h1 : (∫ φ : ℝ, g₀ φ ∂μ) =
          (∫ φ : ℝ,
            -hadamardFpInvSq (fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ) ∂μ) -
            ∫ φ : ℝ,
              Complex.I * (Real.pi : ℂ) *
                deriv (fun t : ℝ ↦ radonTransform2D f t φ) ⟪radonDir φ, x⟫_ℝ ∂μ :=
        integral_sub hmeas_fp.neg (hmeas_der.const_mul _)
      rw [h1, integral_neg, integral_const_mul]
    rw [hsplit, radonInvSymm_def, radonInvAntiSymm_def]
    ring
  rw [← hlim_eq]
  simpa only [radonInvReg_def, g] using hint_dom.const_mul (((2 * (Real.pi : ℂ)) ^ 2)⁻¹)

end SchwartzInversionAndLimits

end Papers.arxiv_2506_18911
