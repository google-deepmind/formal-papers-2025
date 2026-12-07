module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guowei Dai, Yingxin Sun, "Complete spectrum
   of the Robin eigenvalue problem on the ball", arXiv:2510.26331,
   https://arxiv.org/abs/2510.26331. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Definitions for the Robin Eigenvalue Problem on the Interval and the Unit Ball

This module formalizes the core definitions and problem formulations from Guowei Dai and
Yingxin Sun, *"Complete spectrum of the Robin eigenvalue problem on the ball"*
(`arXiv:2510.26331v3`):

1. **Boundary parameter conversion** (Section 1, eqs. (1.1)–(1.3)):
   converting $(1 - \beta)\partial_{\mathrm{n}} u + \beta u = 0$ for $\beta \neq 1$ into
   $\partial_{\mathrm{n}} u + \alpha u = 0$ with $\alpha = \beta / (1 - \beta)$
   (`elasticallySupported_boundary_iff`) and the Dirichlet degeneration at $\beta = 1$
   (`elasticallySupported_boundary_beta_one_iff`).
2. **One-dimensional Robin eigenvalue problem** on $\Omega = (0, 1)$ (Section 2, eq. (2.1)):
   $-u'' = \mu u$ in $(0, 1)$ with $-u'(0) + \alpha u(0) = 0$ and $u'(1) + \alpha u(1) = 0$,
   together with the characteristic branches $\alpha_+$ and $\alpha_-$ for $\mu \ge 0$ and
   $\mu \le 0$ and the explicit eigenfunction generators from Proposition 2.1.
3. **Robin eigenvalue problem on the unit ball $B \subset \mathbb{R}^N$ ($N \ge 2$)**
   (Section 1, eq. (1.3), and Section 3):
   - Dimension parameter $\nu = N / 2 - 1$ and spherical Laplace–Beltrami eigenvalues
     $\kappa_l = l(l + N - 2)$ corresponding to degree-$l$ spherical harmonics
     `MvPolynomial.sphericalHarmonicSubmodule (Fin N) l`.
   - Genuine $N$-dimensional Cartesian Robin eigenpair predicate `IsBallRobinEigenpair` on
     `Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1` (with $u \in C^2(\overline{B})$) and unit
     outer normal derivative $\partial_{\mathrm{n}} u(\xi) = D_{\overline{B}} u(\xi)(\xi)$ on
     `Metric.sphere 0 1`.
   - Separated radial Robin Sturm–Liouville problem `IsRadialRobinSolution` on $(0, 1]$ (using
     `derivWithin` on `(0, 1]` at $r = 1$).
   - Bessel and modified Bessel Robin characteristic functions $\widetilde{h}_{\nu+l}(k)$,
     $\widehat{h}_{\nu+l}(k)$, and $h_{\nu+l}$ from Section 3.
-/

public section

namespace Papers.arxiv_2510_26331

open Set Real MeasureTheory
open scoped Real InnerProductSpace Laplacian

/-! ## Section 1: Boundary Parameter Conversion -/

/-- The Robin boundary parameter $\alpha = \beta / (1 - \beta)$ associated with the elastically
supported membrane boundary condition $(1 - \beta)\partial_{\mathrm{n}} u + \beta u = 0$ for
$\beta \neq 1$ (`Robin_spectral.tex`, line 186). -/
noncomputable def robinAlphaOfBeta (β : ℝ) : ℝ :=
  β / (1 - β)

theorem robinAlphaOfBeta_def (β : ℝ) :
    robinAlphaOfBeta β = β / (1 - β) := by
  rfl

@[simp]
theorem robinAlphaOfBeta_zero :
    robinAlphaOfBeta 0 = 0 := by
  simp [robinAlphaOfBeta]

/-- For $\beta \neq 1$, the elastically supported boundary relation
$(1 - \beta) d_n + \beta u_b = 0$ is equivalent to the normalized Robin boundary condition
$d_n + \alpha u_b = 0$ with $\alpha = \beta / (1 - \beta)$ (`Robin_spectral.tex`, eqs. (1.1) and
(1.3), lines 129–194). -/
theorem elasticallySupported_boundary_iff {β dn ub : ℝ} (hβ : β ≠ 1) :
    (1 - β) * dn + β * ub = 0 ↔ dn + robinAlphaOfBeta β * ub = 0 := by
  have h1 : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  rw [robinAlphaOfBeta]
  constructor
  · intro h
    have hdiv : ((1 - β) * dn + β * ub) / (1 - β) = 0 := by rw [h, zero_div]
    rw [add_div, mul_div_cancel_left₀ dn h1, mul_div_right_comm] at hdiv
    exact hdiv
  · intro h
    have hmul : (1 - β) * (dn + β / (1 - β) * ub) = 0 := by rw [h, mul_zero]
    calc
      (1 - β) * dn + β * ub
          = (1 - β) * dn + (1 - β) * (β / (1 - β) * ub) := by
            rw [← mul_assoc, mul_div_cancel₀ β h1]
      _ = (1 - β) * (dn + β / (1 - β) * ub) := by ring
      _ = 0 := hmul

/-- When $\beta = 1$, the boundary condition $(1 - \beta) d_n + \beta u_b = 0$ degenerates to the
fixed membrane (Dirichlet) boundary condition $u_b = 0$ (`Robin_spectral.tex`, eq. (1.2),
lines 145–153). -/
theorem elasticallySupported_boundary_beta_one_iff (dn ub : ℝ) :
    (1 - (1 : ℝ)) * dn + (1 : ℝ) * ub = 0 ↔ ub = 0 := by
  simp

/-! ## Section 2: One-Dimensional Robin Problem on $(0, 1)$ -/

/-- A function $u : \mathbb{R} \to \mathbb{R}$ and scalar $\mu \in \mathbb{R}$ form a classical
eigenpair of the one-dimensional Robin problem (2.1) on $\Omega = (0, 1)$ with parameter
$\alpha \in \mathbb{R}$ if $u \in C^2([0, 1])$, $u$ does not vanish identically on $(0, 1)$,
$-u''(x) = \mu u(x)$ on $(0, 1)$, $-u'(0) + \alpha u(0) = 0$, and $u'(1) + \alpha u(1) = 0$
(`Robin_spectral.tex`, eq. (2.1), lines 314–322). -/
def IsOneDimRobinEigenpair (α μ : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Icc 0 1) ∧
    (∃ x ∈ Ioo (0 : ℝ) 1, u x ≠ 0) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, -iteratedDeriv 2 u x = μ * u x) ∧
    -derivWithin u (Icc 0 1) 0 + α * u 0 = 0 ∧
    derivWithin u (Icc 0 1) 1 + α * u 1 = 0

theorem isOneDimRobinEigenpair_iff (α μ : ℝ) (u : ℝ → ℝ) :
    IsOneDimRobinEigenpair α μ u ↔
      ContDiffOn ℝ 2 u (Icc 0 1) ∧
        (∃ x ∈ Ioo (0 : ℝ) 1, u x ≠ 0) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, -iteratedDeriv 2 u x = μ * u x) ∧
        -derivWithin u (Icc 0 1) 0 + α * u 0 = 0 ∧
        derivWithin u (Icc 0 1) 1 + α * u 1 = 0 := by
  rfl

/-- A scalar $\mu \in \mathbb{R}$ is a one-dimensional Robin eigenvalue on $(0, 1)$ with parameter
$\alpha$ if it admits a classical eigenfunction (`Robin_spectral.tex`, eq. (2.1)). -/
def IsOneDimRobinEigenvalue (α μ : ℝ) : Prop :=
  ∃ u : ℝ → ℝ, IsOneDimRobinEigenpair α μ u

theorem isOneDimRobinEigenvalue_iff (α μ : ℝ) :
    IsOneDimRobinEigenvalue α μ ↔ ∃ u : ℝ → ℝ, IsOneDimRobinEigenpair α μ u := by
  rfl

@[simp]
theorem not_isOneDimRobinEigenpair_zero (α μ : ℝ) :
    ¬ IsOneDimRobinEigenpair α μ (fun _ ↦ 0) := by
  rintro ⟨_, ⟨x, _, hx⟩, _⟩
  exact hx rfl

/-- The positive characteristic branch
$\alpha_+(k) = -k \frac{\cos k}{\sin k} + \frac{k}{|\sin k|}$ for $k = \sqrt{\mu} > 0$
(`Robin_spectral.tex`, Proposition 2.1(b), lines 330, 350, 378). -/
noncomputable def oneDimAlphaPlusPos (k : ℝ) : ℝ :=
  -k * cos k / sin k + k / |sin k|

theorem oneDimAlphaPlusPos_def (k : ℝ) :
    oneDimAlphaPlusPos k = -k * cos k / sin k + k / |sin k| := by
  rfl

/-- The negative characteristic branch
$\alpha_-(k) = -k \frac{\cos k}{\sin k} - \frac{k}{|\sin k|}$ for $k = \sqrt{\mu} > 0$
(`Robin_spectral.tex`, Proposition 2.1(b), lines 330, 354, 378). -/
noncomputable def oneDimAlphaMinusPos (k : ℝ) : ℝ :=
  -k * cos k / sin k - k / |sin k|

theorem oneDimAlphaMinusPos_def (k : ℝ) :
    oneDimAlphaMinusPos k = -k * cos k / sin k - k / |sin k| := by
  rfl

/-- The upper negative-spectrum characteristic branch
$\alpha_+(\mu) = -\sqrt{-\mu}\tanh(\sqrt{-\mu}/2)$ for $\mu \le 0$
(`Robin_spectral.tex`, Proposition 2.1(b), lines 334, 358, 412). -/
noncomputable def oneDimAlphaPlusNeg (μ : ℝ) : ℝ :=
  -√(-μ) * tanh (√(-μ) / 2)

theorem oneDimAlphaPlusNeg_def (μ : ℝ) :
    oneDimAlphaPlusNeg μ = -√(-μ) * tanh (√(-μ) / 2) := by
  rfl

@[simp]
theorem oneDimAlphaPlusNeg_zero :
    oneDimAlphaPlusNeg 0 = 0 := by
  simp [oneDimAlphaPlusNeg]

/-- The lower negative-spectrum characteristic branch
$\alpha_-(\mu) = -\sqrt{-\mu}\coth(\sqrt{-\mu}/2)$ for $\mu < 0$
(`Robin_spectral.tex`, Proposition 2.1(b), lines 338, 358, 416). -/
noncomputable def oneDimAlphaMinusNeg (μ : ℝ) : ℝ :=
  -√(-μ) * (cosh (√(-μ) / 2) / sinh (√(-μ) / 2))

theorem oneDimAlphaMinusNeg_def (μ : ℝ) :
    oneDimAlphaMinusNeg μ = -√(-μ) * (cosh (√(-μ) / 2) / sinh (√(-μ) / 2)) := by
  rfl

/-- The oscillatory eigenfunction generator
$u_m(x) = \frac{\sqrt{\mu}}{\alpha}\cos(\sqrt{\mu}x) + \sin(\sqrt{\mu}x)$ for $\mu > 0$ and
$\alpha \neq 0$ (`Robin_spectral.tex`, Proposition 2.1(c), line 363). -/
noncomputable def oneDimPosMode (α μ x : ℝ) : ℝ :=
  (√μ / α) * cos (√μ * x) + sin (√μ * x)

@[simp]
theorem oneDimPosMode_apply (α μ x : ℝ) :
    oneDimPosMode α μ x = (√μ / α) * cos (√μ * x) + sin (√μ * x) := by
  rfl

/-- The Neumann ($\alpha = 0$) eigenfunction generator $\cos((m - 1)\pi x)$ for $m \ge 1$
(`Robin_spectral.tex`, Proposition 2.1(c), line 365). -/
noncomputable def oneDimZeroAlphaMode (m : ℕ) (x : ℝ) : ℝ :=
  cos (((m : ℝ) - 1) * π * x)

@[simp]
theorem oneDimZeroAlphaMode_apply (m : ℕ) (x : ℝ) :
    oneDimZeroAlphaMode m x = cos (((m : ℝ) - 1) * π * x) := by
  rfl

/-- The hyperbolic eigenfunction generator
$\widetilde{u}(x) = e^{-\sqrt{-\mu}x} - \frac{\alpha + \sqrt{-\mu}}{\alpha - \sqrt{-\mu}}
e^{\sqrt{-\mu}x}$ for $\mu < 0$ (`Robin_spectral.tex`, Proposition 2.1(c), lines 367, 372). -/
noncomputable def oneDimNegMode (α μ x : ℝ) : ℝ :=
  exp (-√(-μ) * x) - ((α + √(-μ)) / (α - √(-μ))) * exp (√(-μ) * x)

@[simp]
theorem oneDimNegMode_apply (α μ x : ℝ) :
    oneDimNegMode α μ x =
      exp (-√(-μ) * x) - ((α + √(-μ)) / (α - √(-μ))) * exp (√(-μ) * x) := by
  rfl

/-- The affine zero-eigenvalue mode $1 - 2x$ at the critical parameter $\alpha = -2$
(`Robin_spectral.tex`, Proposition 2.1(c), line 370). -/
noncomputable def oneDimCritZeroMode (x : ℝ) : ℝ :=
  1 - 2 * x

@[simp]
theorem oneDimCritZeroMode_apply (x : ℝ) :
    oneDimCritZeroMode x = 1 - 2 * x := by
  rfl

/-! ## Section 3: Robin Problem on the Unit Ball $B \subset \mathbb{R}^N$ ($N \ge 2$) -/

/-- The Bessel order offset $\nu = N / 2 - 1$ for the $N$-dimensional unit ball
(`Robin_spectral.tex`, line 259). -/
noncomputable def ballNu (N : ℕ) : ℝ :=
  (N : ℝ) / 2 - 1

theorem ballNu_def (N : ℕ) :
    ballNu N = (N : ℝ) / 2 - 1 := by
  rfl

@[simp]
theorem ballNu_two :
    ballNu 2 = 0 := by
  norm_num [ballNu]

@[simp]
theorem ballNu_three :
    ballNu 3 = 1 / 2 := by
  norm_num [ballNu]

theorem ballNu_nonneg {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ ballNu N := by
  rw [ballNu]
  have h : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

theorem neg_one_lt_ballNu {N : ℕ} (hN : 2 ≤ N) :
    -1 < ballNu N := by
  linarith [ballNu_nonneg hN]

theorem neg_one_lt_ballNu_add_nat {N : ℕ} (hN : 2 ≤ N) (l : ℕ) :
    -1 < ballNu N + (l : ℝ) := by
  have h0 : 0 ≤ ballNu N := ballNu_nonneg hN
  have hl : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  linarith

theorem ballNu_add_nat_nonneg {N : ℕ} (hN : 2 ≤ N) (l : ℕ) :
    0 ≤ ballNu N + (l : ℝ) := by
  exact add_nonneg (ballNu_nonneg hN) (Nat.cast_nonneg l)

/-- The $l$-th distinct eigenvalue $\kappa_l = l(l + N - 2)$ of the Laplace–Beltrami operator on
the unit sphere $\mathbb{S}^{N-1}$ (`Robin_spectral.tex`, Theorem 1.1(b) and Section 3,
lines 235, 473). -/
noncomputable def sphereEigenvalue (N l : ℕ) : ℝ :=
  (l : ℝ) * ((l : ℝ) + (N : ℝ) - 2)

theorem sphereEigenvalue_def (N l : ℕ) :
    sphereEigenvalue N l = (l : ℝ) * ((l : ℝ) + (N : ℝ) - 2) := by
  rfl

@[simp]
theorem sphereEigenvalue_zero (N : ℕ) :
    sphereEigenvalue N 0 = 0 := by
  simp [sphereEigenvalue]

theorem sphereEigenvalue_nonneg {N : ℕ} (hN : 2 ≤ N) (l : ℕ) :
    0 ≤ sphereEigenvalue N l := by
  rw [sphereEigenvalue]
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hl : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  exact mul_nonneg hl (by linarith)

/-- The identity $(\nu + l)^2 - \nu^2 = l(l + N - 2) = \kappa_l$ relating the Bessel order
$\nu + l$ (with $\nu = N/2 - 1$) to the spherical Laplace–Beltrami eigenvalue $\kappa_l$
(`Robin_spectral.tex`, lines 486–490). -/
theorem sq_ballNu_add_sub_sq_ballNu (N l : ℕ) :
    (ballNu N + (l : ℝ)) ^ 2 - (ballNu N) ^ 2 = sphereEigenvalue N l := by
  rw [ballNu, sphereEigenvalue]
  ring

/-- A function $u : \mathbb{R}^N \to \mathbb{R}$ and scalar $\mu \in \mathbb{R}$ form a classical
eigenpair of the Robin problem (1.3) on the unit ball $B \subset \mathbb{R}^N$ with boundary
parameter $\alpha \in \mathbb{R}$ if $u \in C^2(\overline{B})$, $u$ is not identically zero on
$B$, $-\Delta u(x) = \mu u(x)$ for all $x \in B$, and the outward normal derivative
$\partial_{\mathrm{n}} u(\xi) = D_{\overline{B}} u(\xi)(\xi)$ satisfies
$\partial_{\mathrm{n}} u(\xi) + \alpha u(\xi) = 0$ for all $\xi \in \partial B = \mathbb{S}^{N-1}$
(`Robin_spectral.tex`, eq. (1.3), lines 187–194, 220). -/
def IsBallRobinEigenpair (N : ℕ) (α μ : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) ∧
    (∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x ≠ 0) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, -Δ u x = μ * u x) ∧
    (∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      fderivWithin ℝ u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)
          (ξ : EuclideanSpace ℝ (Fin N)) (ξ : EuclideanSpace ℝ (Fin N)) +
        α * u (ξ : EuclideanSpace ℝ (Fin N)) = 0)

theorem isBallRobinEigenpair_iff (N : ℕ) (α μ : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsBallRobinEigenpair N α μ u ↔
      ContDiffOn ℝ 2 u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) ∧
        (∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x ≠ 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, -Δ u x = μ * u x) ∧
        (∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          fderivWithin ℝ u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)
              (ξ : EuclideanSpace ℝ (Fin N)) (ξ : EuclideanSpace ℝ (Fin N)) +
            α * u (ξ : EuclideanSpace ℝ (Fin N)) = 0) := by
  rfl

@[simp]
theorem not_isBallRobinEigenpair_zero (N : ℕ) (α μ : ℝ) :
    ¬ IsBallRobinEigenpair N α μ (fun _ ↦ 0) := by
  rintro ⟨_, ⟨x, _, hx⟩, _⟩
  exact hx rfl

/-- A radial profile $v : \mathbb{R} \to \mathbb{R}$ and scalar $\mu \in \mathbb{R}$ satisfy the
separated radial Robin Sturm–Liouville boundary value problem of angular degree $l$ in dimension
$N$ if $v$ is $C^2$ on $(0, 1]$, non-trivial on $(0, 1)$, satisfies
$v''(r) + \frac{N-1}{r} v'(r) + (\mu - \frac{\kappa_l}{r^2}) v(r) = 0$ on $(0, 1)$, and satisfies
the Robin boundary condition $v'(1) + \alpha v(1) = 0$ (`Robin_spectral.tex`, lines 480, 498). -/
def IsRadialRobinSolution (N l : ℕ) (α μ : ℝ) (v : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 v (Ioc 0 1) ∧
    (∃ r ∈ Ioo (0 : ℝ) 1, v r ≠ 0) ∧
    (∀ r ∈ Ioo (0 : ℝ) 1,
      deriv (deriv v) r + ((N : ℝ) - 1) / r * deriv v r +
        (μ - sphereEigenvalue N l / r ^ 2) * v r = 0) ∧
    derivWithin v (Ioc 0 1) 1 + α * v 1 = 0

theorem isRadialRobinSolution_iff (N l : ℕ) (α μ : ℝ) (v : ℝ → ℝ) :
    IsRadialRobinSolution N l α μ v ↔
      ContDiffOn ℝ 2 v (Ioc 0 1) ∧
        (∃ r ∈ Ioo (0 : ℝ) 1, v r ≠ 0) ∧
        (∀ r ∈ Ioo (0 : ℝ) 1,
          deriv (deriv v) r + ((N : ℝ) - 1) / r * deriv v r +
            (μ - sphereEigenvalue N l / r ^ 2) * v r = 0) ∧
        derivWithin v (Ioc 0 1) 1 + α * v 1 = 0 := by
  rfl

/-! ## Section 3: Bessel and Modified Bessel Robin Characteristic Functions -/

/-- The positive-spectrum Bessel boundary residual
$k J_{\nu+l+1}(k) - (\alpha + l) J_{\nu+l}(k)$ whose positive zeros define $k_{\nu+l, m}$
(`Robin_spectral.tex`, Abstract, Theorem 1.1(a), and Section 3, lines 100, 227, 500). -/
noncomputable def robinBesselResidual (ν : ℝ) (l : ℕ) (α k : ℝ) : ℝ :=
  k * besselJ (ν + (l : ℝ) + 1) k - (α + (l : ℝ)) * besselJ (ν + (l : ℝ)) k

@[simp]
theorem robinBesselResidual_apply (ν : ℝ) (l : ℕ) (α k : ℝ) :
    robinBesselResidual ν l α k =
      k * besselJ (ν + (l : ℝ) + 1) k - (α + (l : ℝ)) * besselJ (ν + (l : ℝ)) k := by
  rfl

/-- The negative-spectrum modified Bessel boundary residual
$\alpha I_{\nu+l}(k) + l I_{\nu+l}(k) + k I_{\nu+l+1}(k)$ whose unique positive zero (when
$\alpha < -l$) is $\widehat{k}_{\nu+l, 1}$ (`Robin_spectral.tex`, Abstract, Theorem 1.1(a), and
Section 3, lines 100, 227, 532). -/
noncomputable def robinModifiedBesselResidual (ν : ℝ) (l : ℕ) (α k : ℝ) : ℝ :=
  α * besselI (ν + (l : ℝ)) k + (l : ℝ) * besselI (ν + (l : ℝ)) k +
    k * besselI (ν + (l : ℝ) + 1) k

@[simp]
theorem robinModifiedBesselResidual_apply (ν : ℝ) (l : ℕ) (α k : ℝ) :
    robinModifiedBesselResidual ν l α k =
      α * besselI (ν + (l : ℝ)) k + (l : ℝ) * besselI (ν + (l : ℝ)) k +
        k * besselI (ν + (l : ℝ) + 1) k := by
  rfl

theorem robinModifiedBesselResidual_eq_add_mul (ν : ℝ) (l : ℕ) (α k : ℝ) :
    robinModifiedBesselResidual ν l α k =
      (α + (l : ℝ)) * besselI (ν + (l : ℝ)) k + k * besselI (ν + (l : ℝ) + 1) k := by
  simp only [robinModifiedBesselResidual]
  ring

/-- The positive-spectrum characteristic function
$\widetilde{h}_{\nu+l}(k) = k \frac{J_{\nu+l+1}(k)}{J_{\nu+l}(k)} - l$ for $k > 0$, extended by
continuity to $\widetilde{h}_{\nu+l}(0) = -l$ (`Robin_spectral.tex`, lines 511, 514). -/
noncomputable def tildeH (ν : ℝ) (l : ℕ) (k : ℝ) : ℝ :=
  if k = 0 then -(l : ℝ)
  else k * besselJ (ν + (l : ℝ) + 1) k / besselJ (ν + (l : ℝ)) k - (l : ℝ)

theorem tildeH_def (ν : ℝ) (l : ℕ) (k : ℝ) :
    tildeH ν l k =
      if k = 0 then -(l : ℝ)
      else k * besselJ (ν + (l : ℝ) + 1) k / besselJ (ν + (l : ℝ)) k - (l : ℝ) := by
  rfl

@[simp]
theorem tildeH_zero (ν : ℝ) (l : ℕ) :
    tildeH ν l 0 = -(l : ℝ) := by
  simp [tildeH]

theorem tildeH_of_ne_zero (ν : ℝ) (l : ℕ) {k : ℝ} (hk : k ≠ 0) :
    tildeH ν l k = k * besselJ (ν + (l : ℝ) + 1) k / besselJ (ν + (l : ℝ)) k - (l : ℝ) := by
  simp [tildeH, hk]

/-- At any $k \neq 0$ where $J_{\nu+l}(k) \neq 0$, the characteristic equation
$\widetilde{h}_{\nu+l}(k) = \alpha$ is equivalent to the vanishing of the Bessel Robin residual
$k J_{\nu+l+1}(k) - (\alpha + l) J_{\nu+l}(k) = 0$ (`Robin_spectral.tex`, lines 500–511). -/
theorem tildeH_eq_iff_robinBesselResidual_eq_zero {ν : ℝ} {l : ℕ} {α k : ℝ}
    (hk : k ≠ 0) (hJ : besselJ (ν + (l : ℝ)) k ≠ 0) :
    tildeH ν l k = α ↔ robinBesselResidual ν l α k = 0 := by
  rw [tildeH_of_ne_zero ν l hk, robinBesselResidual]
  constructor
  · intro h
    have h1 : k * besselJ (ν + (l : ℝ) + 1) k / besselJ (ν + (l : ℝ)) k = α + (l : ℝ) := by
      linarith
    have h2 : k * besselJ (ν + (l : ℝ) + 1) k = (α + (l : ℝ)) * besselJ (ν + (l : ℝ)) k :=
      (div_eq_iff hJ).mp h1
    linarith
  · intro h
    have h1 : k * besselJ (ν + (l : ℝ) + 1) k = (α + (l : ℝ)) * besselJ (ν + (l : ℝ)) k := by
      linarith
    have h2 : k * besselJ (ν + (l : ℝ) + 1) k / besselJ (ν + (l : ℝ)) k = α + (l : ℝ) :=
      (div_eq_iff hJ).mpr h1
    linarith

/-- The negative-spectrum characteristic function
$\widehat{h}_{\nu+l}(k) = -k \frac{I_{\nu+l+1}(k)}{I_{\nu+l}(k)} - l$ for $k > 0$, extended by
continuity to $\widehat{h}_{\nu+l}(0) = -l$ (`Robin_spectral.tex`, lines 536, 538). -/
noncomputable def hatH (ν : ℝ) (l : ℕ) (k : ℝ) : ℝ :=
  -k * besselIRatio (ν + (l : ℝ)) k - (l : ℝ)

theorem hatH_def (ν : ℝ) (l : ℕ) (k : ℝ) :
    hatH ν l k = -k * besselIRatio (ν + (l : ℝ)) k - (l : ℝ) := by
  rfl

@[simp]
theorem hatH_zero (ν : ℝ) (l : ℕ) :
    hatH ν l 0 = -(l : ℝ) := by
  simp [hatH]

theorem hatH_of_pos (ν : ℝ) (l : ℕ) {k : ℝ} (hk : 0 < k) :
    hatH ν l k = -k * (besselI (ν + (l : ℝ) + 1) k / besselI (ν + (l : ℝ)) k) - (l : ℝ) := by
  rw [hatH, besselIRatio_eq_div (ν + (l : ℝ)) hk]

/-- For $k > 0$ and $\nu + l > -1$, the characteristic equation $\widehat{h}_{\nu+l}(k) = \alpha$
is equivalent to the vanishing of the modified Bessel Robin residual
$\alpha I_{\nu+l}(k) + l I_{\nu+l}(k) + k I_{\nu+l+1}(k) = 0$
(`Robin_spectral.tex`, lines 532–536). -/
theorem hatH_eq_iff_robinModifiedBesselResidual_eq_zero {ν : ℝ} {l : ℕ} {α k : ℝ}
    (hν : -1 < ν + (l : ℝ)) (hk : 0 < k) :
    hatH ν l k = α ↔ robinModifiedBesselResidual ν l α k = 0 := by
  have hI : besselI (ν + (l : ℝ)) k ≠ 0 := ne_of_gt (besselI_pos hν hk)
  rw [hatH_of_pos ν l hk, robinModifiedBesselResidual_eq_add_mul]
  constructor
  · intro h
    have h1 : k * besselI (ν + (l : ℝ) + 1) k / besselI (ν + (l : ℝ)) k = -(α + (l : ℝ)) := by
      rw [mul_div_assoc]
      linarith
    have h2 : k * besselI (ν + (l : ℝ) + 1) k = -(α + (l : ℝ)) * besselI (ν + (l : ℝ)) k :=
      (div_eq_iff hI).mp h1
    linarith
  · intro h
    have h1 : k * besselI (ν + (l : ℝ) + 1) k = -(α + (l : ℝ)) * besselI (ν + (l : ℝ)) k := by
      linarith
    have h2 : k * besselI (ν + (l : ℝ) + 1) k / besselI (ν + (l : ℝ)) k = -(α + (l : ℝ)) :=
      (div_eq_iff hI).mpr h1
    rw [mul_div_assoc] at h2
    linarith

/-- The combined characteristic function $h_{\nu+l}$ defined across positive, zero, and negative
spectral regimes (`Robin_spectral.tex`, lines 553–560): for $k > 0$ (representing $\mu = k^2 > 0$)
it equals $\widetilde{h}_{\nu+l}(k)$, at $k = 0$ (representing $\mu = 0$) it equals $-l$, and for
$k < 0$ (representing $\mu = -k^2 < 0$ with parameter $|k| = -k > 0$) it equals
$\widehat{h}_{\nu+l}(-k)$. -/
noncomputable def combinedH (ν : ℝ) (l : ℕ) (k : ℝ) : ℝ :=
  if 0 < k then tildeH ν l k
  else if k = 0 then -(l : ℝ)
  else hatH ν l (-k)

theorem combinedH_def (ν : ℝ) (l : ℕ) (k : ℝ) :
    combinedH ν l k =
      if 0 < k then tildeH ν l k
      else if k = 0 then -(l : ℝ)
      else hatH ν l (-k) := by
  rfl

@[simp]
theorem combinedH_zero (ν : ℝ) (l : ℕ) :
    combinedH ν l 0 = -(l : ℝ) := by
  simp [combinedH]

theorem combinedH_of_pos (ν : ℝ) (l : ℕ) {k : ℝ} (hk : 0 < k) :
    combinedH ν l k = tildeH ν l k := by
  simp [combinedH, hk]

theorem combinedH_of_neg (ν : ℝ) (l : ℕ) {k : ℝ} (hk : k < 0) :
    combinedH ν l k = hatH ν l (-k) := by
  have h1 : ¬ 0 < k := not_lt.mpr (le_of_lt hk)
  have h2 : k ≠ 0 := ne_of_lt hk
  simp [combinedH, h1, h2]

end Papers.arxiv_2510_26331
