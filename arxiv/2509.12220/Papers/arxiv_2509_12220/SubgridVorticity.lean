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

public import Mathlib.Data.Finsupp.Basic
public import Papers.arxiv_2509_12220.LinearModalPDE
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Bilinear Subgrid Vorticity Advection Expansion and Three-Term Counterexample

Formalizes the abstract four-term bilinear subgrid expansion, planar $[0, 1]^2$-periodic
trigonometric polynomials, Fourier derivatives, $( -\Delta )^{-1}$ Biot--Savart velocity fields,
the repaired four-term high-mode vorticity advection identity
`fourierHighProj_vorticityAdvection_four_term`, and the smooth periodic counterexample
`subgrid_vorticity_three_term_counterexample` to the three-term omission in Appendix A
(`main.tex:2824--2829`) of `arXiv:2509.12220` (`2026-03-13` revision) under standard Lean axioms.

## Source correspondence

- `arXiv:2509.12220` (`2026-03-13` revision): Appendix A (`main.tex:2816--2842`,
  display at `main.tex:2824--2829`).
-/

public section

namespace Papers.arxiv_2509_12220

open scoped BigOperators

/-! ## Bilinear Subgrid Advection Expansion and 2D Periodic Vorticity Counterexample -/

/-- General four-term subgrid evolution identity for a linear generator $L$ commuting with
high-mode projection $P_>$ and any bilinear interaction operator $B$. -/
theorem abstract_subgrid_four_term_expansion {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (P_high L : V →ₗ[R] V) (B : V →ₗ[R] V →ₗ[R] V)
    (hcomm : P_high.comp L = L.comp P_high) {ω_low ω_high : V}
    (hlow : P_high ω_low = 0) (hhigh : P_high ω_high = ω_high) :
    P_high (L (ω_low + ω_high) + B (ω_low + ω_high) (ω_low + ω_high)) =
      L ω_high + P_high (B ω_low ω_low) + P_high (B ω_low ω_high) +
        P_high (B ω_high ω_low) + P_high (B ω_high ω_high) := by
  have hL : P_high (L (ω_low + ω_high)) = L ω_high := by
    have h1 := LinearMap.congr_fun hcomm (ω_low + ω_high)
    simp only [LinearMap.comp_apply, map_add, map_zero, hlow, hhigh, zero_add] at h1
    rw [map_add, map_add]; exact h1
  rw [map_add, hL]; simp only [map_add, LinearMap.add_apply]; abel

/-- Planar $[0, 1]^2$-periodic Fourier basis function $e^{2\pi i (k_1 x + k_2 y)}$. -/
@[expose] noncomputable def fourierBasis2D (k : ℤ × ℤ) (x y : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℝ) * x + (k.2 : ℝ) * y))

private theorem fourierBasis2D_add (k₁ k₂ : ℤ × ℤ) (x y : ℝ) :
    fourierBasis2D (k₁ + k₂) x y = fourierBasis2D k₁ x y * fourierBasis2D k₂ x y := by
  simp only [fourierBasis2D, Prod.fst_add, Prod.snd_add, Int.cast_add, Complex.ofReal_add]
  rw [← Complex.exp_add]; congr 1; ring

/-- Real-space evaluation of a finitely supported two-dimensional Fourier series as a smooth
$[0, 1]^2$-periodic trigonometric polynomial on $\mathbb{R}^2$. -/
@[expose] noncomputable def evalTrigPoly (ω : (ℤ × ℤ) →₀ ℂ) (x y : ℝ) : ℂ :=
  ω.sum fun k c ↦ c * fourierBasis2D k x y

/-- Definitional unfolding of `evalTrigPoly`. -/
theorem evalTrigPoly_def (ω : (ℤ × ℤ) →₀ ℂ) (x y : ℝ) :
    evalTrigPoly ω x y = ω.sum fun k c ↦ c * fourierBasis2D k x y := by rfl

/-- Evaluation of the zero Fourier series. -/
@[simp]
theorem evalTrigPoly_zero (x y : ℝ) : evalTrigPoly 0 x y = 0 := by simp [evalTrigPoly]

/-- Evaluation of a single Fourier mode. -/
@[simp]
theorem evalTrigPoly_single (k : ℤ × ℤ) (c : ℂ) (x y : ℝ) :
    evalTrigPoly (Finsupp.single k c) x y = c * fourierBasis2D k x y := by simp [evalTrigPoly]

/-- Additivity of `evalTrigPoly`. -/
@[simp]
theorem evalTrigPoly_add (ω₁ ω₂ : (ℤ × ℤ) →₀ ℂ) (x y : ℝ) :
    evalTrigPoly (ω₁ + ω₂) x y = evalTrigPoly ω₁ x y + evalTrigPoly ω₂ x y := by
  rw [evalTrigPoly, Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]; rfl

/-- Negation equivariance of `evalTrigPoly`. -/
@[simp]
theorem evalTrigPoly_neg (ω : (ℤ × ℤ) →₀ ℂ) (x y : ℝ) :
    evalTrigPoly (-ω) x y = -evalTrigPoly ω x y := by
  have h := evalTrigPoly_add ω (-ω) x y
  rw [add_neg_cancel, evalTrigPoly_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Subtraction compatibility of `evalTrigPoly`. -/
@[simp]
theorem evalTrigPoly_sub (ω₁ ω₂ : (ℤ × ℤ) →₀ ℂ) (x y : ℝ) :
    evalTrigPoly (ω₁ - ω₂) x y = evalTrigPoly ω₁ x y - evalTrigPoly ω₂ x y := by
  rw [sub_eq_add_neg, evalTrigPoly_add, evalTrigPoly_neg, sub_eq_add_neg]

/-- Horizontal unit periodicity of `evalTrigPoly` on $\mathbb{R}^2$. -/
theorem evalTrigPoly_periodic_x (ω : (ℤ × ℤ) →₀ ℂ) (x y : ℝ) :
    evalTrigPoly ω (x + 1) y = evalTrigPoly ω x y := by
  simp only [evalTrigPoly, Finsupp.sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  simp only [fourierBasis2D, Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_one]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * ((k.1 : ℂ) * ((x : ℂ) + 1) + (k.2 : ℂ) * (y : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ)) +
          (k.1 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Vertical unit periodicity of `evalTrigPoly` on $\mathbb{R}^2$. -/
theorem evalTrigPoly_periodic_y (ω : (ℤ × ℤ) →₀ ℂ) (x y : ℝ) :
    evalTrigPoly ω x (y + 1) = evalTrigPoly ω x y := by
  simp only [evalTrigPoly, Finsupp.sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  simp only [fourierBasis2D, Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_one]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * ((y : ℂ) + 1)) =
        2 * (Real.pi : ℂ) * Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ)) +
          (k.2 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Modewise Fourier multiplier on finitely supported two-dimensional Fourier series. -/
@[expose] noncomputable def fourierMulMode (m : ℤ × ℤ → ℂ) (ω : (ℤ × ℤ) →₀ ℂ) : (ℤ × ℤ) →₀ ℂ :=
  Finsupp.onFinset ω.support (fun k ↦ m k * ω k) fun _ hk ↦
    Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hk)

/-- Coefficient formula for `fourierMulMode`. -/
@[simp]
theorem fourierMulMode_apply (m : ℤ × ℤ → ℂ) (ω : (ℤ × ℤ) →₀ ℂ) (k : ℤ × ℤ) :
    fourierMulMode m ω k = m k * ω k := by rfl

private theorem fourierMulMode_add (m : ℤ × ℤ → ℂ) (ω₁ ω₂ : (ℤ × ℤ) →₀ ℂ) :
    fourierMulMode m (ω₁ + ω₂) = fourierMulMode m ω₁ + fourierMulMode m ω₂ := by
  ext k; simp [mul_add]

private theorem fourierMulMode_single (m : ℤ × ℤ → ℂ) (k : ℤ × ℤ) (c : ℂ) :
    fourierMulMode m (Finsupp.single k c) = Finsupp.single k (m k * c) := by
  classical
  ext k'; rw [fourierMulMode_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp

private theorem evalTrigPoly_fourierMulMode (m : ℤ × ℤ → ℂ) (ω : (ℤ × ℤ) →₀ ℂ) (x y : ℝ) :
    evalTrigPoly (fourierMulMode m ω) x y =
      ∑ k ∈ ω.support, (m k * ω k) * fourierBasis2D k x y := by
  rw [evalTrigPoly, fourierMulMode]
  exact Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ fun _ _ ↦ zero_mul _

/-- Fourier horizontal derivative operator $\widehat{\partial_x \omega}_k = 2\pi i k_1 \omega_k$. -/
@[expose] noncomputable def fourierDx (ω : (ℤ × ℤ) →₀ ℂ) : (ℤ × ℤ) →₀ ℂ :=
  fourierMulMode (fun k ↦ 2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ)) ω

/-- Fourier vertical derivative operator $\widehat{\partial_y \omega}_k = 2\pi i k_2 \omega_k$. -/
@[expose] noncomputable def fourierDy (ω : (ℤ × ℤ) →₀ ℂ) : (ℤ × ℤ) →₀ ℂ :=
  fourierMulMode (fun k ↦ 2 * (Real.pi : ℂ) * Complex.I * (k.2 : ℂ)) ω

/-- Fourier Laplacian operator $\widehat{\Delta \omega}_k = -4\pi^2 (k_1^2 + k_2^2) \omega_k$. -/
@[expose] noncomputable def fourierLaplacian (ω : (ℤ × ℤ) →₀ ℂ) : (ℤ × ℤ) →₀ ℂ :=
  fourierDx (fourierDx ω) + fourierDy (fourierDy ω)

/-- Modewise symbol of the Fourier Laplacian. -/
@[simp]
theorem fourierLaplacian_apply (ω : (ℤ × ℤ) →₀ ℂ) (k : ℤ × ℤ) :
    fourierLaplacian ω k = -(4 * (Real.pi : ℂ) ^ 2 * (modeNormSq k : ℂ)) * ω k := by
  simp only [fourierLaplacian, Finsupp.add_apply, fourierDx, fourierDy, fourierMulMode_apply,
    modeNormSq_apply, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_intCast]
  linear_combination (4 * (Real.pi : ℂ) ^ 2 * ((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2) * ω k) * Complex.I_sq

/-- Exact spatial $x$-derivative of `evalTrigPoly` matches `fourierDx` everywhere on
$\mathbb{R}^2$. -/
theorem hasDerivAt_evalTrigPoly_x (ω : (ℤ × ℤ) →₀ ℂ) (x y : ℝ) :
    HasDerivAt (fun x' ↦ evalTrigPoly ω x' y) (evalTrigPoly (fourierDx ω) x y) x := by
  rw [fourierDx, evalTrigPoly_fourierMulMode]; simp only [evalTrigPoly, Finsupp.sum]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have harg : HasDerivAt
      (fun x' : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (((k.1 : ℝ) * x' + (k.2 : ℝ) * y : ℝ) : ℂ))
      (2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ)) x := by
    have hreal : HasDerivAt (fun x' : ℝ ↦ (k.1 : ℝ) * x' + (k.2 : ℝ) * y) (k.1 : ℝ) x := by
      simpa [mul_one] using ((hasDerivAt_id x).const_mul (k.1 : ℝ)).add_const ((k.2 : ℝ) * y)
    simpa [Complex.ofReal_intCast] using
      hreal.ofReal_comp.const_mul (2 * (Real.pi : ℂ) * Complex.I)
  convert ((Complex.hasDerivAt_exp _).comp x harg).const_mul (ω k) using 1
  · ext x'; simp [fourierBasis2D]
  · simp only [fourierBasis2D]; push_cast; ring

/-- Exact spatial $y$-derivative of `evalTrigPoly` matches `fourierDy` everywhere on
$\mathbb{R}^2$. -/
theorem hasDerivAt_evalTrigPoly_y (ω : (ℤ × ℤ) →₀ ℂ) (x y : ℝ) :
    HasDerivAt (fun y' ↦ evalTrigPoly ω x y') (evalTrigPoly (fourierDy ω) x y) y := by
  rw [fourierDy, evalTrigPoly_fourierMulMode]; simp only [evalTrigPoly, Finsupp.sum]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have harg : HasDerivAt
      (fun y' : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (((k.1 : ℝ) * x + (k.2 : ℝ) * y' : ℝ) : ℂ))
      (2 * (Real.pi : ℂ) * Complex.I * (k.2 : ℂ)) y := by
    have hreal : HasDerivAt (fun y' : ℝ ↦ (k.1 : ℝ) * x + (k.2 : ℝ) * y') (k.2 : ℝ) y := by
      simpa [mul_one] using ((hasDerivAt_id y).const_mul (k.2 : ℝ)).const_add ((k.1 : ℝ) * x)
    simpa [Complex.ofReal_intCast] using
      hreal.ofReal_comp.const_mul (2 * (Real.pi : ℂ) * Complex.I)
  convert ((Complex.hasDerivAt_exp _).comp y harg).const_mul (ω k) using 1
  · ext y'; simp [fourierBasis2D]
  · simp only [fourierBasis2D]; push_cast; ring

/-- Pointwise identity $\partial_x (\mathrm{eval}\,\omega) = \mathrm{eval}(\widehat{\partial_x}
\omega)$. -/
theorem deriv_evalTrigPoly_x (ω : (ℤ × ℤ) →₀ ℂ) (x y : ℝ) :
    deriv (fun x' ↦ evalTrigPoly ω x' y) x = evalTrigPoly (fourierDx ω) x y :=
  (hasDerivAt_evalTrigPoly_x ω x y).deriv

/-- Pointwise identity $\partial_y (\mathrm{eval}\,\omega) = \mathrm{eval}(\widehat{\partial_y}
\omega)$. -/
theorem deriv_evalTrigPoly_y (ω : (ℤ × ℤ) →₀ ℂ) (x y : ℝ) :
    deriv (fun y' ↦ evalTrigPoly ω x y') y = evalTrigPoly (fourierDy ω) x y :=
  (hasDerivAt_evalTrigPoly_y ω x y).deriv

/-- Pointwise Laplacian identity $(\partial_{xx} + \partial_{yy})(\mathrm{eval}\,\omega) =
\mathrm{eval}(\widehat{\Delta}\omega)$ on $\mathbb{R}^2$. -/
theorem evalTrigPoly_fourierLaplacian (ω : (ℤ × ℤ) →₀ ℂ) (x y : ℝ) :
    deriv (fun x' ↦ deriv (fun x'' ↦ evalTrigPoly ω x'' y) x') x +
        deriv (fun y' ↦ deriv (fun y'' ↦ evalTrigPoly ω x y'') y') y =
      evalTrigPoly (fourierLaplacian ω) x y := by
  have hx : (fun x' ↦ deriv (fun x'' ↦ evalTrigPoly ω x'' y) x') =
      fun x' ↦ evalTrigPoly (fourierDx ω) x' y := funext fun x' ↦ deriv_evalTrigPoly_x ω x' y
  have hy : (fun y' ↦ deriv (fun y'' ↦ evalTrigPoly ω x y'') y') =
      fun y' ↦ evalTrigPoly (fourierDy ω) x y' := funext fun y' ↦ deriv_evalTrigPoly_y ω x y'
  rw [hx, hy, deriv_evalTrigPoly_x, deriv_evalTrigPoly_y, fourierLaplacian, evalTrigPoly_add]

/-- Zero-mean inverse negative Laplacian $(-\Delta)^{-1}$ mapping vorticity $\omega$ to its
periodic streamfunction $\psi$. -/
@[expose] noncomputable def invNegLaplacian (ω : (ℤ × ℤ) →₀ ℂ) : (ℤ × ℤ) →₀ ℂ :=
  fourierMulMode
    (fun k ↦ if k = (0, 0) then 0 else (4 * (Real.pi : ℂ) ^ 2 * (modeNormSq k : ℂ))⁻¹) ω

/-- Modewise symbol of `invNegLaplacian`. -/
@[simp]
theorem invNegLaplacian_apply (ω : (ℤ × ℤ) →₀ ℂ) (k : ℤ × ℤ) :
    invNegLaplacian ω k =
      (if k = (0, 0) then 0 else (4 * (Real.pi : ℂ) ^ 2 * (modeNormSq k : ℂ))⁻¹) * ω k := by
  simp [invNegLaplacian]

/-- On every mean-zero periodic vorticity field ($\omega_{(0, 0)} = 0$), the streamfunction
$\psi = (-\Delta)^{-1}\omega$ satisfies $-\Delta \psi = \omega$ pointwise on $\mathbb{R}^2$. -/
theorem neg_laplacian_invNegLaplacian {ω : (ℤ × ℤ) →₀ ℂ} (hmean : ω (0, 0) = 0) (x y : ℝ) :
    -(deriv (fun x' ↦ deriv (fun x'' ↦ evalTrigPoly (invNegLaplacian ω) x'' y) x') x +
        deriv (fun y' ↦ deriv (fun y'' ↦ evalTrigPoly (invNegLaplacian ω) x y'') y') y) =
      evalTrigPoly ω x y := by
  rw [evalTrigPoly_fourierLaplacian, ← evalTrigPoly_neg]; congr 1; ext k
  rw [Finsupp.neg_apply, fourierLaplacian_apply, invNegLaplacian_apply]
  split_ifs with hk
  · subst hk; simp [hmean]
  · have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnormC_ne : (modeNormSq k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mt modeNormSq_eq_zero_iff.mp hk)
    have hden_ne : 4 * (Real.pi : ℂ) ^ 2 * (modeNormSq k : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi_ne)) hnormC_ne
    field_simp [hden_ne]

/-- Horizontal Biot--Savart velocity component $u_x = \partial_y (-\Delta)^{-1} \omega$. -/
@[expose] noncomputable def biotSavartVelX (ω : (ℤ × ℤ) →₀ ℂ) : (ℤ × ℤ) →₀ ℂ :=
  fourierDy (invNegLaplacian ω)

/-- Vertical Biot--Savart velocity component $u_y = -\partial_x (-\Delta)^{-1} \omega$. -/
@[expose] noncomputable def biotSavartVelY (ω : (ℤ × ℤ) →₀ ℂ) : (ℤ × ℤ) →₀ ℂ :=
  -fourierDx (invNegLaplacian ω)

/-- Exact pointwise incompressibility $\partial_x u_x + \partial_y u_y = 0$ on $\mathbb{R}^2$. -/
theorem biotSavart_divergence_free (ω : (ℤ × ℤ) →₀ ℂ) (x y : ℝ) :
    deriv (fun x' ↦ evalTrigPoly (biotSavartVelX ω) x' y) x +
        deriv (fun y' ↦ evalTrigPoly (biotSavartVelY ω) x y') y = 0 := by
  rw [deriv_evalTrigPoly_x, deriv_evalTrigPoly_y, ← evalTrigPoly_add]
  have hzero : fourierDx (biotSavartVelX ω) + fourierDy (biotSavartVelY ω) = 0 := by
    ext k; simp only [Finsupp.add_apply, Finsupp.zero_apply, biotSavartVelX, biotSavartVelY,
      fourierDx, fourierDy, fourierMulMode_apply, Finsupp.neg_apply]; ring
  rw [hzero, evalTrigPoly_zero]

/-- Convolution of finitely supported Fourier series representing pointwise multiplication. -/
@[expose] noncomputable def fourierConv (ω₁ ω₂ : (ℤ × ℤ) →₀ ℂ) : (ℤ × ℤ) →₀ ℂ :=
  ω₁.sum fun k₁ c₁ ↦ ω₂.sum fun k₂ c₂ ↦ Finsupp.single (k₁ + k₂) (c₁ * c₂)

private theorem fourierConv_single_single (k₁ k₂ : ℤ × ℤ) (c₁ c₂ : ℂ) :
    fourierConv (Finsupp.single k₁ c₁) (Finsupp.single k₂ c₂) =
      Finsupp.single (k₁ + k₂) (c₁ * c₂) := by simp [fourierConv]

private theorem fourierConv_add_left (ω₁ ω₂ ω₃ : (ℤ × ℤ) →₀ ℂ) :
    fourierConv (ω₁ + ω₂) ω₃ = fourierConv ω₁ ω₃ + fourierConv ω₂ ω₃ := by
  rw [fourierConv]; refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ ?_
  rw [← Finsupp.sum_add]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only; rw [add_mul, Finsupp.single_add]

private theorem fourierConv_add_right (ω₁ ω₂ ω₃ : (ℤ × ℤ) →₀ ℂ) :
    fourierConv ω₁ (ω₂ + ω₃) = fourierConv ω₁ ω₂ + fourierConv ω₁ ω₃ := by
  rw [fourierConv, fourierConv, fourierConv, ← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ ?_
  rw [mul_add, Finsupp.single_add]

/-- Convolution of Fourier series corresponds to pointwise multiplication on $\mathbb{R}^2$. -/
theorem evalTrigPoly_fourierConv (ω₁ ω₂ : (ℤ × ℤ) →₀ ℂ) (x y : ℝ) :
    evalTrigPoly (fourierConv ω₁ ω₂) x y = evalTrigPoly ω₁ x y * evalTrigPoly ω₂ x y := by
  classical
  have hsingle : ∀ k₁ c₁,
      evalTrigPoly (fourierConv (Finsupp.single k₁ c₁) ω₂) x y =
        evalTrigPoly (Finsupp.single k₁ c₁) x y * evalTrigPoly ω₂ x y := fun k₁ c₁ ↦ by
    induction ω₂ using Finsupp.induction with
    | zero => simp [fourierConv]
    | single_add k₂ c₂ ω₂' _ _ ih₂ =>
      rw [fourierConv_add_right, fourierConv_single_single, evalTrigPoly_add, ih₂]
      simp only [evalTrigPoly_single, evalTrigPoly_add, fourierBasis2D_add]; ring
  induction ω₁ using Finsupp.induction with
  | zero => simp [fourierConv]
  | single_add k₁ c₁ ω₁' _ _ ih₁ =>
    rw [fourierConv_add_left, evalTrigPoly_add, evalTrigPoly_add, hsingle, ih₁, add_mul]

/-- Genuine two-dimensional periodic vorticity advection operator
$B(\omega_1, \omega_2) = -(u_1 \cdot \nabla \omega_2)$ with $u_1 = \nabla^\perp (-\Delta)^{-1}
\omega_1$ on finitely supported Fourier series. -/
@[expose] noncomputable def vorticityAdvection (ω₁ ω₂ : (ℤ × ℤ) →₀ ℂ) : (ℤ × ℤ) →₀ ℂ :=
  -(fourierConv (biotSavartVelX ω₁) (fourierDx ω₂) +
    fourierConv (biotSavartVelY ω₁) (fourierDy ω₂))

/-- Definitional unfolding of `vorticityAdvection`. -/
theorem vorticityAdvection_def (ω₁ ω₂ : (ℤ × ℤ) →₀ ℂ) :
    vorticityAdvection ω₁ ω₂ =
      -(fourierConv (biotSavartVelX ω₁) (fourierDx ω₂) +
        fourierConv (biotSavartVelY ω₁) (fourierDy ω₂)) := by rfl

/-- Pointwise physical-space verification of `vorticityAdvection`: its trigonometric polynomial
evaluation equals $-(u_{1,x} \partial_x \omega_2 + u_{1,y} \partial_y \omega_2)$ on
$\mathbb{R}^2$. -/
theorem evalTrigPoly_vorticityAdvection (ω₁ ω₂ : (ℤ × ℤ) →₀ ℂ) (x y : ℝ) :
    evalTrigPoly (vorticityAdvection ω₁ ω₂) x y =
      -(evalTrigPoly (biotSavartVelX ω₁) x y * deriv (fun x' ↦ evalTrigPoly ω₂ x' y) x +
        evalTrigPoly (biotSavartVelY ω₁) x y * deriv (fun y' ↦ evalTrigPoly ω₂ x y') y) := by
  rw [vorticityAdvection, evalTrigPoly_neg, evalTrigPoly_add, evalTrigPoly_fourierConv,
    evalTrigPoly_fourierConv, deriv_evalTrigPoly_x, deriv_evalTrigPoly_y]

/-- Left additivity of `vorticityAdvection`. -/
theorem vorticityAdvection_add_left (ω₁ ω₂ ω₃ : (ℤ × ℤ) →₀ ℂ) :
    vorticityAdvection (ω₁ + ω₂) ω₃ =
      vorticityAdvection ω₁ ω₃ + vorticityAdvection ω₂ ω₃ := by
  have hvelX : biotSavartVelX (ω₁ + ω₂) = biotSavartVelX ω₁ + biotSavartVelX ω₂ := by
    ext k; simp [biotSavartVelX, fourierDy, invNegLaplacian, mul_add]
  have hvelY : biotSavartVelY (ω₁ + ω₂) = biotSavartVelY ω₁ + biotSavartVelY ω₂ := by
    ext k; simp only [biotSavartVelY, fourierDx, invNegLaplacian, fourierMulMode_apply,
      Finsupp.add_apply, Finsupp.neg_apply]; split_ifs <;> ring
  rw [vorticityAdvection, hvelX, hvelY, fourierConv_add_left, fourierConv_add_left]
  simp only [vorticityAdvection]; abel

/-- Right additivity of `vorticityAdvection`. -/
theorem vorticityAdvection_add_right (ω₁ ω₂ ω₃ : (ℤ × ℤ) →₀ ℂ) :
    vorticityAdvection ω₁ (ω₂ + ω₃) =
      vorticityAdvection ω₁ ω₂ + vorticityAdvection ω₁ ω₃ := by
  have hdx : fourierDx (ω₂ + ω₃) = fourierDx ω₂ + fourierDx ω₃ := by
    ext k; simp [fourierDx, mul_add]
  have hdy : fourierDy (ω₂ + ω₃) = fourierDy ω₂ + fourierDy ω₃ := by
    ext k; simp [fourierDy, mul_add]
  rw [vorticityAdvection, hdx, hdy, fourierConv_add_right, fourierConv_add_right]
  simp only [vorticityAdvection]; abel

/-- Low-mode Fourier projector on finitely supported two-dimensional Fourier series. -/
@[expose] noncomputable def fourierLowProj (k_c : ℝ) (ω : (ℤ × ℤ) →₀ ℂ) : (ℤ × ℤ) →₀ ℂ := by
  classical exact fourierMulMode (fun k ↦ if Real.sqrt (modeNormSq k) ≤ k_c then 1 else 0) ω

private theorem fourierLowProj_add (k_c : ℝ) (ω₁ ω₂ : (ℤ × ℤ) →₀ ℂ) :
    fourierLowProj k_c (ω₁ + ω₂) = fourierLowProj k_c ω₁ + fourierLowProj k_c ω₂ := by
  classical exact fourierMulMode_add _ ω₁ ω₂

private theorem fourierLowProj_single (k_c : ℝ) (k : ℤ × ℤ) (c : ℂ) :
    fourierLowProj k_c (Finsupp.single k c) =
      if Real.sqrt (modeNormSq k) ≤ k_c then Finsupp.single k c else 0 := by
  classical
  rw [fourierLowProj, fourierMulMode_single]
  split_ifs <;> simp

/-- High-mode Fourier projector $\Pi_> := I - \Pi_<$ on finitely supported Fourier series. -/
@[expose] noncomputable def fourierHighProj (k_c : ℝ) (ω : (ℤ × ℤ) →₀ ℂ) : (ℤ × ℤ) →₀ ℂ :=
  ω - fourierLowProj k_c ω

/-- Scalar-multiplication linearity of `fourierHighProj`. -/
theorem fourierHighProj_smul (k_c : ℝ) (c : ℂ) (ω : (ℤ × ℤ) →₀ ℂ) :
    fourierHighProj k_c (c • ω) = c • fourierHighProj k_c ω := by
  classical
  ext k
  simp only [fourierHighProj, Finsupp.sub_apply, Finsupp.smul_apply, fourierLowProj,
    fourierMulMode_apply, smul_eq_mul]
  ring

/-- Commutation of the high-mode Fourier projector $\Pi_>$ with the Fourier Laplacian
$\Delta$: $\Pi_> (\Delta \omega) = \Delta (\Pi_> \omega)$. -/
theorem fourierHighProj_fourierLaplacian_comm (k_c : ℝ) (ω : (ℤ × ℤ) →₀ ℂ) :
    fourierHighProj k_c (fourierLaplacian ω) = fourierLaplacian (fourierHighProj k_c ω) := by
  classical
  ext k
  simp only [fourierHighProj, Finsupp.sub_apply, fourierLaplacian_apply, fourierLowProj,
    fourierMulMode_apply]
  ring

/-- Repaired four-term high-mode vorticity advection identity on finitely supported Fourier
series: $\Pi_> B(\omega, \omega)$ splits into all four cross-scale interactions. -/
theorem fourierHighProj_vorticityAdvection_four_term (k_c : ℝ) (ω : (ℤ × ℤ) →₀ ℂ) :
    fourierHighProj k_c (vorticityAdvection ω ω) =
      fourierHighProj k_c (vorticityAdvection (fourierLowProj k_c ω) (fourierLowProj k_c ω)) +
        fourierHighProj k_c (vorticityAdvection (fourierLowProj k_c ω) (fourierHighProj k_c ω)) +
        fourierHighProj k_c (vorticityAdvection (fourierHighProj k_c ω) (fourierLowProj k_c ω)) +
        fourierHighProj k_c (vorticityAdvection (fourierHighProj k_c ω)
          (fourierHighProj k_c ω)) := by
  have hdecomp : fourierLowProj k_c ω + fourierHighProj k_c ω = ω := add_sub_cancel _ _
  have hadd : ∀ a b : (ℤ × ℤ) →₀ ℂ,
      fourierHighProj k_c (a + b) = fourierHighProj k_c a + fourierHighProj k_c b := by
    intro a b; simp only [fourierHighProj, fourierLowProj_add]; abel
  conv_lhs => rw [← hdecomp]
  rw [vorticityAdvection_add_left, vorticityAdvection_add_right, vorticityAdvection_add_right,
    hadd, hadd, hadd]
  abel

/-- Repaired four-term high-mode viscous vorticity evolution identity matching Appendix A
(`main.tex:2826--2829`): $\Pi_> (\nu \Delta \omega + B(\omega, \omega))$ equals
$\nu \Delta \omega_>$ plus all four cross-scale advection terms. -/
theorem fourierHighProj_viscous_vorticity_four_term (k_c : ℝ) (ν : ℝ)
    (ω : (ℤ × ℤ) →₀ ℂ) :
    fourierHighProj k_c ((ν : ℂ) • fourierLaplacian ω + vorticityAdvection ω ω) =
      (ν : ℂ) • fourierLaplacian (fourierHighProj k_c ω) +
        fourierHighProj k_c (vorticityAdvection (fourierLowProj k_c ω) (fourierLowProj k_c ω)) +
        fourierHighProj k_c (vorticityAdvection (fourierLowProj k_c ω) (fourierHighProj k_c ω)) +
        fourierHighProj k_c (vorticityAdvection (fourierHighProj k_c ω) (fourierLowProj k_c ω)) +
        fourierHighProj k_c (vorticityAdvection (fourierHighProj k_c ω)
          (fourierHighProj k_c ω)) := by
  have hadd : ∀ a b : (ℤ × ℤ) →₀ ℂ,
      fourierHighProj k_c (a + b) = fourierHighProj k_c a + fourierHighProj k_c b := by
    intro a b; simp only [fourierHighProj, fourierLowProj_add]; abel
  rw [hadd, fourierHighProj_smul, fourierHighProj_fourierLaplacian_comm,
    fourierHighProj_vorticityAdvection_four_term]
  abel

/-- Smooth real-valued $[0, 1]^2$-periodic low-mode vorticity field $\omega_<(x, y) = \cos(2\pi x)$
supported on modes $(\pm 1, 0)$ with $|k| = 1 \le k_c = 1$. -/
@[expose] noncomputable def counterexampleLowVorticity : (ℤ × ℤ) →₀ ℂ :=
  Finsupp.single (1, 0) (1 / 2) + Finsupp.single (-1, 0) (1 / 2)

/-- Smooth real-valued $[0, 1]^2$-periodic high-mode vorticity field $\omega_>(x, y) = \cos(4\pi y)$
supported on modes $(0, \pm 2)$ with $|k| = 2 > k_c = 1$. -/
@[expose] noncomputable def counterexampleHighVorticity : (ℤ × ℤ) →₀ ℂ :=
  Finsupp.single (0, 2) (1 / 2) + Finsupp.single (0, -2) (1 / 2)

/-- Real-space evaluation $\omega_<(x, y) = \cos(2\pi x)$. -/
theorem evalTrigPoly_counterexampleLowVorticity (x y : ℝ) :
    evalTrigPoly counterexampleLowVorticity x y = (Real.cos (2 * Real.pi * x) : ℂ) := by
  rw [counterexampleLowVorticity, evalTrigPoly_add, evalTrigPoly_single, evalTrigPoly_single,
    Complex.ofReal_cos, fourierBasis2D, fourierBasis2D]
  push_cast
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (1 * (x : ℂ) + 0 * (y : ℂ)) =
      (2 * (Real.pi : ℂ) * (x : ℂ)) * Complex.I := by ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * (-1 * (x : ℂ) + 0 * (y : ℂ)) =
      (-(2 * (Real.pi : ℂ) * (x : ℂ))) * Complex.I := by ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring

/-- Real-space evaluation $\omega_>(x, y) = \cos(4\pi y)$. -/
theorem evalTrigPoly_counterexampleHighVorticity (x y : ℝ) :
    evalTrigPoly counterexampleHighVorticity x y = (Real.cos (4 * Real.pi * y) : ℂ) := by
  rw [counterexampleHighVorticity, evalTrigPoly_add, evalTrigPoly_single, evalTrigPoly_single,
    Complex.ofReal_cos, fourierBasis2D, fourierBasis2D]
  push_cast
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (0 * (x : ℂ) + 2 * (y : ℂ)) =
      (4 * (Real.pi : ℂ) * (y : ℂ)) * Complex.I := by ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * (0 * (x : ℂ) + -2 * (y : ℂ)) =
      (-(4 * (Real.pi : ℂ) * (y : ℂ))) * Complex.I := by ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring

private theorem omitted_cross_term_eq :
    fourierHighProj 1 (vorticityAdvection counterexampleHighVorticity counterexampleLowVorticity) =
      Finsupp.single (1, 2) (1 / 8) + Finsupp.single (-1, 2) (-1 / 8) +
        Finsupp.single (1, -2) (-1 / 8) + Finsupp.single (-1, -2) (1 / 8) := by
  classical
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hvelX : biotSavartVelX counterexampleHighVorticity =
      Finsupp.single (0, 2) (Complex.I / (8 * Real.pi)) +
        Finsupp.single (0, -2) (-Complex.I / (8 * Real.pi)) := by
    simp only [biotSavartVelX, fourierDy, invNegLaplacian, counterexampleHighVorticity,
      fourierMulMode_add, fourierMulMode_single, modeNormSq_apply]
    have hne1 : ((0 : ℤ), (2 : ℤ)) ≠ (0, 0) := by decide
    have hne2 : ((0 : ℤ), (-2 : ℤ)) ≠ (0, 0) := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1, ite_eq_right_iff.mpr fun h ↦ absurd h hne2]
    congr 1 <;> congr 1 <;> (norm_num; field_simp [hpi]; ring)
  have hvelY : biotSavartVelY counterexampleHighVorticity = 0 := by
    simp [biotSavartVelY, fourierDx, invNegLaplacian, counterexampleHighVorticity,
      fourierMulMode_add, fourierMulMode_single]
  have hdx : fourierDx counterexampleLowVorticity =
      Finsupp.single (1, 0) (Real.pi * Complex.I) +
        Finsupp.single (-1, 0) (-Real.pi * Complex.I) := by
    simp only [fourierDx, counterexampleLowVorticity, fourierMulMode_add, fourierMulMode_single]
    congr 1 <;> congr 1 <;> (norm_num; ring)
  have hadv : vorticityAdvection counterexampleHighVorticity counterexampleLowVorticity =
      Finsupp.single (1, 2) (1 / 8) + Finsupp.single (-1, 2) (-1 / 8) +
        Finsupp.single (1, -2) (-1 / 8) + Finsupp.single (-1, -2) (1 / 8) := by
    rw [vorticityAdvection, hvelX, hvelY, hdx]
    have hzero : fourierConv 0 (fourierDy counterexampleLowVorticity) = 0 := by simp [fourierConv]
    rw [hzero, add_zero, fourierConv_add_left, fourierConv_add_right, fourierConv_add_right,
      fourierConv_single_single, fourierConv_single_single,
      fourierConv_single_single, fourierConv_single_single]
    have hp1 : ((0 : ℤ), (2 : ℤ)) + (1, 0) = (1, 2) := by decide
    have hp2 : ((0 : ℤ), (2 : ℤ)) + (-1, 0) = (-1, 2) := by decide
    have hp3 : ((0 : ℤ), (-2 : ℤ)) + (1, 0) = (1, -2) := by decide
    have hp4 : ((0 : ℤ), (-2 : ℤ)) + (-1, 0) = (-1, -2) := by decide
    have hc1 : Complex.I / (8 * (Real.pi : ℂ)) * ((Real.pi : ℂ) * Complex.I) = -1 / 8 := by
      field_simp [hpi]; linear_combination Complex.I_sq
    have hc2 : Complex.I / (8 * (Real.pi : ℂ)) * (-(Real.pi : ℂ) * Complex.I) = 1 / 8 := by
      field_simp [hpi]; linear_combination -Complex.I_sq
    have hc3 : -Complex.I / (8 * (Real.pi : ℂ)) * ((Real.pi : ℂ) * Complex.I) = 1 / 8 := by
      field_simp [hpi]; linear_combination -Complex.I_sq
    have hc4 : -Complex.I / (8 * (Real.pi : ℂ)) * (-(Real.pi : ℂ) * Complex.I) = -1 / 8 := by
      field_simp [hpi]; linear_combination Complex.I_sq
    rw [hp1, hp2, hp3, hp4, hc1, hc2, hc3, hc4]
    ext k; simp only [Finsupp.neg_apply, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  have hlow0 : fourierLowProj 1
      (vorticityAdvection counterexampleHighVorticity counterexampleLowVorticity) = 0 := by
    rw [hadv, fourierLowProj_add, fourierLowProj_add, fourierLowProj_add,
      fourierLowProj_single, fourierLowProj_single, fourierLowProj_single, fourierLowProj_single]
    simp [modeNormSq_apply]
  rw [fourierHighProj, hlow0, sub_zero, hadv]

/-- Counterexample on genuine smooth $[0, 1]^2$-periodic mean-zero vorticity fields
$\omega_<(x, y) = \cos(2\pi x)$ and $\omega_>(x, y) = \cos(4\pi y)$ at spectral cutoff $k_c = 1$:
the three-term subgrid formula omitting $\Pi_> B(\omega_>, \omega_<)$ fails both in Fourier space
and pointwise in physical space at $(x, y) = (1/8, 1/16)$. -/
theorem subgrid_vorticity_three_term_counterexample :
    counterexampleLowVorticity (0, 0) = 0 ∧
      counterexampleHighVorticity (0, 0) = 0 ∧
      fourierLowProj 1 (counterexampleLowVorticity + counterexampleHighVorticity) =
        counterexampleLowVorticity ∧
      fourierHighProj 1 (counterexampleLowVorticity + counterexampleHighVorticity) =
        counterexampleHighVorticity ∧
      fourierHighProj 1
          (vorticityAdvection
            (counterexampleLowVorticity + counterexampleHighVorticity)
            (counterexampleLowVorticity + counterexampleHighVorticity)) ≠
        fourierHighProj 1
            (vorticityAdvection counterexampleLowVorticity counterexampleLowVorticity) +
          fourierHighProj 1
            (vorticityAdvection counterexampleLowVorticity counterexampleHighVorticity) +
          fourierHighProj 1
            (vorticityAdvection counterexampleHighVorticity counterexampleHighVorticity) ∧
      evalTrigPoly
          (fourierHighProj 1
            (vorticityAdvection
              (counterexampleLowVorticity + counterexampleHighVorticity)
              (counterexampleLowVorticity + counterexampleHighVorticity)))
          (1 / 8) (1 / 16) ≠
        evalTrigPoly
          (fourierHighProj 1
              (vorticityAdvection counterexampleLowVorticity counterexampleLowVorticity) +
            fourierHighProj 1
              (vorticityAdvection counterexampleLowVorticity counterexampleHighVorticity) +
            fourierHighProj 1
              (vorticityAdvection counterexampleHighVorticity counterexampleHighVorticity))
          (1 / 8) (1 / 16) := by
  classical
  let ωL := counterexampleLowVorticity
  let ωH := counterexampleHighVorticity
  have hmL : ωL (0, 0) = 0 := by simp [ωL, counterexampleLowVorticity]
  have hmH : ωH (0, 0) = 0 := by simp [ωH, counterexampleHighVorticity]
  have hprojL : fourierLowProj 1 (ωL + ωH) = ωL := by
    dsimp only [ωL, ωH, counterexampleLowVorticity, counterexampleHighVorticity]
    rw [fourierLowProj_add, fourierLowProj_add, fourierLowProj_add,
      fourierLowProj_single, fourierLowProj_single, fourierLowProj_single, fourierLowProj_single]
    simp [modeNormSq_apply]
  have hprojH : fourierHighProj 1 (ωL + ωH) = ωH := by
    rw [fourierHighProj, hprojL, add_sub_cancel_left]
  have hfour := fourierHighProj_vorticityAdvection_four_term 1 (ωL + ωH)
  rw [hprojL, hprojH] at hfour
  refine ⟨hmL, hmH, hprojL, hprojH, ?_, ?_⟩
  · intro heq; rw [hfour] at heq
    have hzero : fourierHighProj 1 (vorticityAdvection ωH ωL) = 0 := by
      have hsub := congrArg (fun z ↦ z -
        (fourierHighProj 1 (vorticityAdvection ωL ωL) +
          fourierHighProj 1 (vorticityAdvection ωL ωH) +
          fourierHighProj 1 (vorticityAdvection ωH ωH))) heq
      have hlhs :
          fourierHighProj 1 (vorticityAdvection ωL ωL) +
            fourierHighProj 1 (vorticityAdvection ωL ωH) +
            fourierHighProj 1 (vorticityAdvection ωH ωL) +
            fourierHighProj 1 (vorticityAdvection ωH ωH) -
          (fourierHighProj 1 (vorticityAdvection ωL ωL) +
            fourierHighProj 1 (vorticityAdvection ωL ωH) +
            fourierHighProj 1 (vorticityAdvection ωH ωH)) =
          fourierHighProj 1 (vorticityAdvection ωH ωL) := by abel
      change _ = _ - _ at hsub; rw [hlhs, sub_self] at hsub; exact hsub
    have hcoeff := congrArg (fun f : (ℤ × ℤ) →₀ ℂ ↦ f (1, 2)) hzero
    rw [omitted_cross_term_eq] at hcoeff
    simp only [Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_apply] at hcoeff
    norm_num at hcoeff
  · intro heval
    rw [hfour, evalTrigPoly_add, evalTrigPoly_add, evalTrigPoly_add,
      evalTrigPoly_add, evalTrigPoly_add] at heval
    have hval0 : evalTrigPoly (fourierHighProj 1 (vorticityAdvection ωH ωL)) (1 / 8) (1 / 16) = 0 :=
      by linear_combination heval
    rw [omitted_cross_term_eq, evalTrigPoly_add, evalTrigPoly_add, evalTrigPoly_add,
      evalTrigPoly_single, evalTrigPoly_single, evalTrigPoly_single, evalTrigPoly_single] at hval0
    have hexp_fact :
        (1 / 8 : ℂ) * fourierBasis2D (1, 2) (1 / 8) (1 / 16) +
          (-1 / 8 : ℂ) * fourierBasis2D (-1, 2) (1 / 8) (1 / 16) +
          (-1 / 8 : ℂ) * fourierBasis2D (1, -2) (1 / 8) (1 / 16) +
          (1 / 8 : ℂ) * fourierBasis2D (-1, -2) (1 / 8) (1 / 16) = -(1 / 4 : ℂ) := by
      simp only [fourierBasis2D]; push_cast
      set ψ : ℂ := (Real.pi : ℂ) / 2
      have ha1 : 2 * (Real.pi : ℂ) * Complex.I * (1 * (1 / 8 : ℂ) + 2 * (1 / 16 : ℂ)) =
          ψ * Complex.I := by dsimp [ψ]; ring
      have ha2 : 2 * (Real.pi : ℂ) * Complex.I * (-1 * (1 / 8 : ℂ) + 2 * (1 / 16 : ℂ)) = 0 := by
        ring
      have ha3 : 2 * (Real.pi : ℂ) * Complex.I * (1 * (1 / 8 : ℂ) + -2 * (1 / 16 : ℂ)) = 0 := by
        ring
      have ha4 : 2 * (Real.pi : ℂ) * Complex.I * (-1 * (1 / 8 : ℂ) + -2 * (1 / 16 : ℂ)) =
          (-ψ) * Complex.I := by dsimp [ψ]; ring
      rw [ha1, ha2, ha3, ha4, Complex.exp_zero, Complex.exp_mul_I, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg]
      have hψ : ψ = ((Real.pi / 2 : ℝ) : ℂ) := by dsimp [ψ]; push_cast; rfl
      rw [hψ, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
      push_cast; ring
    rw [hexp_fact] at hval0; norm_num at hval0


end Papers.arxiv_2509_12220
