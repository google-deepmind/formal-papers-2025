module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamad Al Sayed Ali, Stéphane Balac,
   Germain Bourcier, Gabriel Caloz, Monique Dauge, Arnaud Fernandez, Olivier Llopis, Fabrice
   Mahé, "Numerical simulation of Lugiato-Lefever equation for Kerr combs generation in
   Fabry-Perot resonators", arXiv:2502.02136 (v2), https://arxiv.org/abs/2502.02136v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2502_02136.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# Numerical Methods for the Fabry-Perot Lugiato-Lefever Equation

This module formalizes the numerical schemes and bifurcation equations for the Fabry-Perot
Lugiato-Lefever equation (FP-LLE): the symmetric split-step integrator, the periodic finite
difference collocation system, the continuation Jacobian and flat-branch bifurcation point
equations in $F$ and $\alpha$, the Gaussian lattice initial profile, and the steady-state
variation indicator.

## Main declarations

- `splitStepNonlinearSol`, `norm_splitStepNonlinearSol`, `energyNormSq_splitStepNonlinearSol`,
  `deriv_splitStepNonlinearSol`: exact exponential integrator for the nonlocal cubic step and
  its pointwise modulus and $L^2$ energy conservation.
- `splitStepLinearRate`, `splitStepLinearMode`, `splitStepForcedZeroMode`,
  `deriv_splitStepLinearMode`, `deriv_splitStepForcedZeroMode`: Fourier-mode and forced zero-mode
  exact solutions of the linear spatial operator.
- `fdCirculantGen`, `fdCirculantMat`, `fdLinearBlockMat`, `fdNonlinearVec`,
  `fdSystemEq_iff_componentwise`: periodic centered finite difference discretization of the
  coupled real steady-state FP-LLE system.
- `fdContinuationMap`, `fdContinuationJacobian`, `hasFDerivAt_fdContinuationMap`: continuation
  residual map and its Fréchet derivative (exact Jacobian matrix).
- `dispersionRelCont`, `bpFDiscriminant`, `bpFRootPlus`, `bpFRootMinus`,
  `bp_F_infinite_of_neg_beta`, `bp_F_finite_of_pos_beta`: bifurcation point criterion along the
  flat branch for continuation in $F$, proving infinitely many wavenumbers for $\beta < 0$ and
  finitely many for $\beta > 0$.
- `bpAlphaQuarticPlus`, `bpAlphaQuarticMinus`, `bpAlphaQuarticPlus_neg_eq_minus`,
  `dispersionRelCont_alpha_iff_quartic`, `bp_alpha_finite`: quartic bifurcation point polynomials
  for continuation in $\alpha$ and finiteness of excited wavenumbers for every $\beta \neq 0$.
- `gaussianLatticeInit`, `steadyStateVariationIndicator`: multi-peak Gaussian initial condition
  and discrete time-step steady-state convergence indicator.

## Source correspondence

- `article_1.tex` (`arXiv:2502.02136v2`), Sections 3.1, 3.2, 3.3,
  and 4: `\ref{sec:S3F4LLE}`, `\eqref{eq:9418k}`, `\eqref{eq:9419k}`, `\eqref{eq:9420k}`,
  `\eqref{eq:0954}`, `\ref{sec:1640}`, `\eqref{eq:2202}`, `\eqref{eq:0858}`, `\eqref{eq:1218}`,
  `\eqref{eq:1010}`, `\eqref{eq:1025}`, `\ref{sec:3.3}`, `\eqref{eq:1540}`, `\eqref{eq:1639}`,
  `\eqref{eq:3717}`, `\eqref{eq:1426}`, `\eqref{eq:1509}`, `\eqref{eq:1657}`, `\eqref{eq:1510}`,
  and `\eqref{eq:1502}`.

## Formalization notes

- In `\eqref{eq:9419k}` (line 664), the forced zero-mode coefficient is printed with
  $\mathrm{e}^{h_k(1+\mathrm{i}\alpha)} - 1$ instead of
  $1 - \mathrm{e}^{-h_k(1+\mathrm{i}\alpha)}$; `splitStepForcedZeroMode` uses the exact ODE
  solution.
- In `\eqref{eq:1657}` (line 924), the cubic term is printed as $\pm 4\beta k^3 X^3$ instead of
  $\pm 4\beta k^2 X^3$; `bpAlphaQuarticPlus` and `bpAlphaQuarticMinus` use $4\beta k^2 X^3$.
- At `article_1.tex:927`, the branch labels $P_+$ and $P_-$ are reversed;
  `dispersionRelCont_alpha_iff_quartic` pairs `+ |r|` with `bpAlphaQuarticMinus` and `- |r|` with
  `bpAlphaQuarticPlus`.
- See `Papers/arxiv_2502_02136/README.md` (`## Formalization Notes`) and
  `Papers/arxiv_2502_02136/Errata.lean` for full details.
-/

public section

namespace Papers.arxiv_2502_02136

open Complex Real Matrix Polynomial

private lemma hasDerivAt_ofReal (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 x :=
  (Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt

/-! ### Symmetric Split-Step Method -/

/-- Exact analytical solution to the nonlinear split-step subproblem
$\partial_t u_k = \mathcal{N}(u_k)$ with initial value $u_k(t_k) = \psi_k$:
$u_k(\theta, t) = \psi_k(\theta) \exp\!\left(i(t - t_k)\left(|\psi_k(\theta)|^2 +
\frac{\sigma}{\pi}\|\psi_k\|^2\right)\right)$. -/
@[expose]
noncomputable def splitStepNonlinearSol (σ : ℝ) (ψ_k : ℝ → ℂ) (t_k θ t : ℝ) : ℂ :=
  ψ_k θ * Complex.exp (Complex.I * ((t - t_k : ℝ) : ℂ) *
    (((‖ψ_k θ‖ ^ 2 : ℝ) : ℂ) + ((σ / Real.pi * energyNormSq ψ_k : ℝ) : ℂ)))

lemma splitStepNonlinearSol_def (σ : ℝ) (ψ_k : ℝ → ℂ) (t_k θ t : ℝ) :
    splitStepNonlinearSol σ ψ_k t_k θ t =
      ψ_k θ * Complex.exp (Complex.I * ((t - t_k : ℝ) : ℂ) *
        (((‖ψ_k θ‖ ^ 2 : ℝ) : ℂ) + ((σ / Real.pi * energyNormSq ψ_k : ℝ) : ℂ))) := rfl

@[simp]
lemma splitStepNonlinearSol_init (σ : ℝ) (ψ_k : ℝ → ℂ) (t_k θ : ℝ) :
    splitStepNonlinearSol σ ψ_k t_k θ t_k = ψ_k θ := by
  simp [splitStepNonlinearSol_def]

@[simp]
lemma norm_splitStepNonlinearSol (σ : ℝ) (ψ_k : ℝ → ℂ) (t_k θ t : ℝ) :
    ‖splitStepNonlinearSol σ ψ_k t_k θ t‖ = ‖ψ_k θ‖ := by
  rw [splitStepNonlinearSol_def, norm_mul]
  have harg : Complex.I * ((t - t_k : ℝ) : ℂ) *
      (((‖ψ_k θ‖ ^ 2 : ℝ) : ℂ) + ((σ / Real.pi * energyNormSq ψ_k : ℝ) : ℂ)) =
      Complex.I * (((t - t_k) * (‖ψ_k θ‖ ^ 2 + σ / Real.pi * energyNormSq ψ_k) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_I_mul_ofReal, mul_one]

@[simp]
lemma energyNormSq_splitStepNonlinearSol (σ : ℝ) (ψ_k : ℝ → ℂ) (t_k t : ℝ) :
    energyNormSq (fun θ ↦ splitStepNonlinearSol σ ψ_k t_k θ t) = energyNormSq ψ_k := by
  simp only [energyNormSq_def, norm_splitStepNonlinearSol]

@[simp]
lemma energyNorm_splitStepNonlinearSol (σ : ℝ) (ψ_k : ℝ → ℂ) (t_k t : ℝ) :
    energyNorm (fun θ ↦ splitStepNonlinearSol σ ψ_k t_k θ t) = energyNorm ψ_k := by
  simp only [energyNorm_def, energyNormSq_splitStepNonlinearSol]

/-- The nonlinear split-step solution `splitStepNonlinearSol` satisfies the nonlinear subproblem
ODE $\partial_t u_k(\theta, t) = \mathcal{N}(u_k(\cdot, t))(\theta)$ everywhere in
$t \in \mathbb{R}$. -/
theorem deriv_splitStepNonlinearSol (σ : ℝ) (ψ_k : ℝ → ℂ) (t_k θ t : ℝ) :
    deriv (fun s ↦ splitStepNonlinearSol σ ψ_k t_k θ s) t =
      lleNonlinearOperator σ (fun ζ ↦ splitStepNonlinearSol σ ψ_k t_k ζ t) θ := by
  let c : ℂ := Complex.I * (((‖ψ_k θ‖ ^ 2 : ℝ) : ℂ) +
    ((σ / Real.pi * energyNormSq ψ_k : ℝ) : ℂ))
  have h1 : HasDerivAt (fun s : ℝ ↦ c * ((s : ℂ) - (t_k : ℂ))) (c * 1) t :=
    ((hasDerivAt_ofReal t).sub_const (t_k : ℂ)).const_mul c
  have h2 : HasDerivAt (fun s : ℝ ↦ ψ_k θ * Complex.exp (c * ((s : ℂ) - (t_k : ℂ))))
      (ψ_k θ * (Complex.exp (c * ((t : ℂ) - (t_k : ℂ))) * (c * 1))) t :=
    (h1.cexp).const_mul (ψ_k θ)
  have hfun : (fun s ↦ splitStepNonlinearSol σ ψ_k t_k θ s) =
      (fun s : ℝ ↦ ψ_k θ * Complex.exp (c * ((s : ℂ) - (t_k : ℂ)))) := by
    ext s
    simp only [splitStepNonlinearSol_def, c, Complex.ofReal_sub]
    ring_nf
  rw [hfun, h2.deriv, lleNonlinearOperator_def, norm_splitStepNonlinearSol,
    energyNormSq_splitStepNonlinearSol, splitStepNonlinearSol_def]
  have hphase : c * ((t : ℂ) - (t_k : ℂ)) = Complex.I * ((t - t_k : ℝ) : ℂ) *
      (((‖ψ_k θ‖ ^ 2 : ℝ) : ℂ) + ((σ / Real.pi * energyNormSq ψ_k : ℝ) : ℂ)) := by
    simp only [c, Complex.ofReal_sub]
    ring
  rw [hphase]
  dsimp only [c]
  ring

/-- The Fourier dispersion decay-oscillation rate $d_n = i\frac{\beta}{2} n^2 - (1 + i\alpha)$
of the linear split-step operator. -/
@[expose]
noncomputable def splitStepLinearRate (β α : ℝ) (n : ℤ) : ℂ :=
  Complex.I * ((β : ℂ) / 2) * ((n : ℂ) ^ 2) - ((1 : ℂ) + Complex.I * (α : ℂ))

lemma splitStepLinearRate_def (β α : ℝ) (n : ℤ) :
    splitStepLinearRate β α n =
      Complex.I * ((β : ℂ) / 2) * ((n : ℂ) ^ 2) - ((1 : ℂ) + Complex.I * (α : ℂ)) := rfl

/-- The $n$-th Fourier mode $\mu_n \mathrm{e}^{d_n (t - t_k)} \mathrm{e}^{i n \theta}$ of the
homogeneous linear split-step subproblem. -/
@[expose]
noncomputable def splitStepLinearMode (β α : ℝ) (μ_n : ℂ) (n : ℤ) (t_k θ t : ℝ) : ℂ :=
  μ_n * Complex.exp (splitStepLinearRate β α n * ((t - t_k : ℝ) : ℂ)) *
    Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))

lemma splitStepLinearMode_def (β α : ℝ) (μ_n : ℂ) (n : ℤ) (t_k θ t : ℝ) :
    splitStepLinearMode β α μ_n n t_k θ t =
      μ_n * Complex.exp (splitStepLinearRate β α n * ((t - t_k : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := rfl

/-- Each Fourier mode `splitStepLinearMode` solves the homogeneous linear operator equation
$\partial_t v = \mathcal{D}_0(v)$ with $F = 0$. -/
theorem deriv_splitStepLinearMode (β α : ℝ) (μ_n : ℂ) (n : ℤ) (t_k θ t : ℝ) :
    deriv (fun s ↦ splitStepLinearMode β α μ_n n t_k θ s) t =
      lleLinearOperator β α 0 (fun ζ ↦ splitStepLinearMode β α μ_n n t_k ζ t) θ := by
  let a_t : ℂ := splitStepLinearRate β α n
  let a_x : ℂ := Complex.I * (n : ℂ)
  let c_x : ℂ := μ_n * Complex.exp (a_x * (θ : ℂ))
  let c_t : ℂ := μ_n * Complex.exp (a_t * ((t - t_k : ℝ) : ℂ))
  have ht1 : HasDerivAt (fun s : ℝ ↦ a_t * ((s : ℂ) - (t_k : ℂ))) (a_t * 1) t :=
    ((hasDerivAt_ofReal t).sub_const (t_k : ℂ)).const_mul a_t
  have ht2 : HasDerivAt
      (fun s : ℝ ↦ c_x * Complex.exp (a_t * ((s : ℂ) - (t_k : ℂ))))
      (c_x * (Complex.exp (a_t * ((t : ℂ) - (t_k : ℂ))) * (a_t * 1))) t :=
    (ht1.cexp).const_mul c_x
  have htfun : (fun s ↦ splitStepLinearMode β α μ_n n t_k θ s) =
      (fun s : ℝ ↦ c_x * Complex.exp (a_t * ((s : ℂ) - (t_k : ℂ)))) := by
    ext s
    simp only [splitStepLinearMode_def, a_t, a_x, c_x, Complex.ofReal_sub]
    ring
  have hx1 : ∀ ζ : ℝ, HasDerivAt (fun y : ℝ ↦ c_t * Complex.exp (a_x * (y : ℂ)))
      (c_t * (Complex.exp (a_x * (ζ : ℂ)) * (a_x * 1))) ζ := fun ζ ↦
    (((hasDerivAt_ofReal ζ).const_mul a_x).cexp).const_mul c_t
  have hxfun : (fun ζ ↦ splitStepLinearMode β α μ_n n t_k ζ t) =
      (fun ζ : ℝ ↦ c_t * Complex.exp (a_x * (ζ : ℂ))) := by
    ext ζ
    simp only [splitStepLinearMode_def, a_t, a_x, c_t]
  have hd1 : deriv (fun ζ ↦ splitStepLinearMode β α μ_n n t_k ζ t) =
      (fun ζ : ℝ ↦ (c_t * a_x) * Complex.exp (a_x * (ζ : ℂ))) := by
    ext ζ
    rw [hxfun, (hx1 ζ).deriv]
    ring
  have hx2 : HasDerivAt (fun ζ : ℝ ↦ (c_t * a_x) * Complex.exp (a_x * (ζ : ℂ)))
      ((c_t * a_x) * (Complex.exp (a_x * (θ : ℂ)) * (a_x * 1))) θ :=
    (((hasDerivAt_ofReal θ).const_mul a_x).cexp).const_mul (c_t * a_x)
  rw [htfun, ht2.deriv, lleLinearOperator_def, hd1, hx2.deriv, splitStepLinearMode_def]
  dsimp only [a_t, a_x, c_x, c_t]
  rw [splitStepLinearRate_def, Complex.ofReal_sub]
  simp only [Complex.ofReal_zero, add_zero]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (μ_n * Complex.exp ((Complex.I * ((β : ℂ) / 2) * (n : ℂ) ^ 2 -
    ((1 : ℂ) + Complex.I * (α : ℂ))) * ((t : ℂ) - (t_k : ℂ))) *
    Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
    Complex.I * ((β : ℂ) / 2) * (n : ℂ) ^ 2) * hI2

/-- The forced zero-mode solution $\mu_0 \mathrm{e}^{-(1+i\alpha)(t-t_k)} +
F \frac{1 - \mathrm{e}^{-(1+i\alpha)(t-t_k)}}{1 + i\alpha}$ of the linear split-step subproblem. -/
@[expose]
noncomputable def splitStepForcedZeroMode (α F : ℝ) (μ₀ : ℂ) (t_k t : ℝ) : ℂ :=
  let z : ℂ := (1 : ℂ) + Complex.I * (α : ℂ)
  μ₀ * Complex.exp (-z * ((t - t_k : ℝ) : ℂ)) +
    (F : ℂ) * ((1 - Complex.exp (-z * ((t - t_k : ℝ) : ℂ))) / z)

lemma splitStepForcedZeroMode_def (α F : ℝ) (μ₀ : ℂ) (t_k t : ℝ) :
    splitStepForcedZeroMode α F μ₀ t_k t =
      let z : ℂ := (1 : ℂ) + Complex.I * (α : ℂ)
      μ₀ * Complex.exp (-z * ((t - t_k : ℝ) : ℂ)) +
        (F : ℂ) * ((1 - Complex.exp (-z * ((t - t_k : ℝ) : ℂ))) / z) := rfl

@[simp]
lemma splitStepForcedZeroMode_init (α F : ℝ) (μ₀ : ℂ) (t_k : ℝ) :
    splitStepForcedZeroMode α F μ₀ t_k t_k = μ₀ := by
  simp [splitStepForcedZeroMode_def]

/-- The forced zero-mode solution `splitStepForcedZeroMode` solves the spatially constant
inhomogeneous linear subproblem $\partial_t v = \mathcal{D}(v)$. -/
theorem deriv_splitStepForcedZeroMode (β α F : ℝ) (μ₀ : ℂ) (t_k θ t : ℝ) :
    deriv (fun s ↦ splitStepForcedZeroMode α F μ₀ t_k s) t =
      lleLinearOperator β α F (fun _ ↦ splitStepForcedZeroMode α F μ₀ t_k t) θ := by
  let z : ℂ := (1 : ℂ) + Complex.I * (α : ℂ)
  have hz : z ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [z] at hre
  have h1 : HasDerivAt (fun s : ℝ ↦ -z * ((s : ℂ) - (t_k : ℂ))) (-z * 1) t :=
    ((hasDerivAt_ofReal t).sub_const (t_k : ℂ)).const_mul (-z)
  have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-z * ((s : ℂ) - (t_k : ℂ))))
      (Complex.exp (-z * ((t : ℂ) - (t_k : ℂ))) * (-z * 1)) t := h1.cexp
  have h3 : HasDerivAt
      (fun s : ℝ ↦ μ₀ * Complex.exp (-z * ((s : ℂ) - (t_k : ℂ))) +
        (F : ℂ) * ((1 - Complex.exp (-z * ((s : ℂ) - (t_k : ℂ)))) / z))
      (μ₀ * (Complex.exp (-z * ((t : ℂ) - (t_k : ℂ))) * (-z * 1)) +
        (F : ℂ) * ((-(Complex.exp (-z * ((t : ℂ) - (t_k : ℂ))) * (-z * 1))) / z)) t :=
    (h2.const_mul μ₀).add (((h2.neg.const_add (1 : ℂ)).div_const z).const_mul (F : ℂ))
  have hfun : (fun s ↦ splitStepForcedZeroMode α F μ₀ t_k s) =
      (fun s : ℝ ↦ μ₀ * Complex.exp (-z * ((s : ℂ) - (t_k : ℂ))) +
        (F : ℂ) * ((1 - Complex.exp (-z * ((s : ℂ) - (t_k : ℂ)))) / z)) := by
    ext s
    simp only [splitStepForcedZeroMode_def, z, Complex.ofReal_sub]
  rw [hfun, h3.deriv, lleLinearOperator_def, deriv_const', deriv_const', mul_zero, zero_sub,
    splitStepForcedZeroMode_def]
  dsimp only [z]
  rw [Complex.ofReal_sub]
  have hz' : (1 : ℂ) + Complex.I * (α : ℂ) ≠ 0 := hz
  field_simp [hz']
  ring

/-! ### Finite Difference Collocation Discretization -/

/-- Generator vector $(2, -1, 0, \dots, 0, -1) \in \mathbb{R}^N$ of the periodic second-difference
circulant matrix $\mathrm{A}$. -/
@[expose]
def fdCirculantGen (N : ℕ) : Fin N → ℝ := fun k ↦
  if k.val = 0 then 2
  else if k.val = 1 ∨ k.val = N - 1 then -1
  else 0

/-- The $N \times N$ periodic centered second-difference circulant matrix $\mathrm{A}$. -/
@[expose]
def fdCirculantMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.circulant (fdCirculantGen N)

lemma fdCirculantMat_def (N : ℕ) :
    fdCirculantMat N = Matrix.circulant (fdCirculantGen N) := rfl

/-- Action of the periodic circulant matrix $\mathrm{A}$ on a grid vector $u \in \mathbb{R}^N$
for $N \ge 3$: $(\mathrm{A} u)_n = 2 u_n - u_{n-1} - u_{n+1}$. -/
lemma fdCirculantMat_mulVec {N : ℕ} (hN : 3 ≤ N) (u : Fin N → ℝ) (n : Fin N) :
    (fdCirculantMat N *ᵥ u) n =
      2 * u n - u (n - ⟨1, by omega⟩) - u (n + ⟨1, by omega⟩) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨M, rfl⟩
  rw [fdCirculantMat_def, Matrix.mulVec, dotProduct]
  have hreindex : ∑ j : Fin (M + 1), Matrix.circulant (fdCirculantGen (M + 1)) n j * u j =
      ∑ k : Fin (M + 1), fdCirculantGen (M + 1) k * u (n - k) := by
    refine Fintype.sum_equiv (Equiv.subLeft n) _ _ fun j ↦ ?_
    simp [Equiv.subLeft_apply]
  rw [hreindex]
  have hv1 : ((1 : Fin (M + 1)) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have hvm1 : ((-1 : Fin (M + 1)) : ℕ) = M := by
    rw [Fin.val_neg, hv1]
    simp
    omega
  have h01 : (0 : Fin (M + 1)) ≠ 1 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [Fin.val_zero, hv1] at hv
    omega
  have h0m1 : (0 : Fin (M + 1)) ≠ -1 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [Fin.val_zero, hvm1] at hv
    omega
  have h1m1 : (1 : Fin (M + 1)) ≠ -1 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [hv1, hvm1] at hv
    omega
  have hzero : ∀ k ∈ ((Finset.univ.erase (0 : Fin (M + 1))).erase (1 : Fin (M + 1))).erase
      (-1 : Fin (M + 1)), fdCirculantGen (M + 1) k * u (n - k) = 0 := by
    intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    obtain ⟨hkm1, hk1, hk0⟩ := hk
    have hk0' : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
    have hk1' : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext (h.trans hv1.symm))
    have hkm1' : k.val ≠ M := fun h ↦ hkm1 (Fin.ext (h.trans hvm1.symm))
    simp [fdCirculantGen, hk0', hk1', hkm1']
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (M + 1)))]
  have hmem1 : (1 : Fin (M + 1)) ∈ Finset.univ.erase (0 : Fin (M + 1)) :=
    Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem1]
  have hmemm1 : (-1 : Fin (M + 1)) ∈
      (Finset.univ.erase (0 : Fin (M + 1))).erase (1 : Fin (M + 1)) :=
    Finset.mem_erase.mpr ⟨h1m1.symm, Finset.mem_erase.mpr ⟨h0m1.symm, Finset.mem_univ _⟩⟩
  rw [← Finset.add_sum_erase _ _ hmemm1, Finset.sum_eq_zero hzero, add_zero]
  have hg0 : fdCirculantGen (M + 1) 0 = 2 := by simp [fdCirculantGen]
  have hg1 : fdCirculantGen (M + 1) 1 = -1 := by
    unfold fdCirculantGen
    rw [hv1]
    simp [show (1 : ℕ) ≠ 0 by omega]
  have hgm1 : fdCirculantGen (M + 1) (-1) = -1 := by
    have hne0 : M ≠ 0 := by omega
    simp [fdCirculantGen, hvm1, hne0]
  have h1eq : (⟨1, by omega⟩ : Fin (M + 1)) = 1 := Fin.ext hv1.symm
  have hsubm1 : n - (-1 : Fin (M + 1)) = n + 1 := sub_neg_eq_add n 1
  rw [hg0, hg1, hgm1, sub_zero, hsubm1, h1eq]
  ring

/-- The $2N \times 2N$ linear block matrix
$\mathrm{M} = \begin{pmatrix} \frac{\beta}{2h^2}\mathrm{A} - \alpha \mathrm{I}_N & -\mathrm{I}_N \\
\mathrm{I}_N & \frac{\beta}{2h^2}\mathrm{A} - \alpha \mathrm{I}_N \end{pmatrix}$
of the finite difference collocation system. -/
@[expose]
noncomputable def fdLinearBlockMat (β α h : ℝ) (N : ℕ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks
    ((β / (2 * h ^ 2)) • fdCirculantMat N - α • 1) (-1)
    1 ((β / (2 * h ^ 2)) • fdCirculantMat N - α • 1)

lemma fdLinearBlockMat_def (β α h : ℝ) (N : ℕ) :
    fdLinearBlockMat β α h N =
      Matrix.fromBlocks
        ((β / (2 * h ^ 2)) • fdCirculantMat N - α • 1) (-1)
        1 ((β / (2 * h ^ 2)) • fdCirculantMat N - α • 1) := rfl

/-- The $2N$-dimensional nonlinear vector $\mathcal{N}(U)$ of the finite difference collocation
system, combining local cubic terms, the trapezoidal $L^2$ nonlocal shift $\frac{\sigma h}{\pi}
\|U\|^2 U$, and the constant driving vector $(0, \dots, 0, F, \dots, F)^\top$. -/
@[expose]
noncomputable def fdNonlinearVec (σ F h : ℝ) (N : ℕ) (U : Fin N ⊕ Fin N → ℝ) :
    Fin N ⊕ Fin N → ℝ
  | Sum.inl n =>
    U (Sum.inl n) * (U (Sum.inl n) ^ 2 + U (Sum.inr n) ^ 2) +
      (σ * h / Real.pi) * (∑ i, U i ^ 2) * U (Sum.inl n)
  | Sum.inr n =>
    U (Sum.inr n) * (U (Sum.inl n) ^ 2 + U (Sum.inr n) ^ 2) +
      (σ * h / Real.pi) * (∑ i, U i ^ 2) * U (Sum.inr n) - F

/-- The matrix-vector system $\mathrm{M} U + \mathcal{N}(U) = 0$ is equivalent to the coupled
componentwise periodic finite-difference equations at all grid nodes $n \in \mathrm{Fin}\, N$. -/
theorem fdSystemEq_iff_componentwise {N : ℕ} (hN : 3 ≤ N) (β α σ F h : ℝ)
    (U : Fin N ⊕ Fin N → ℝ) :
    fdLinearBlockMat β α h N *ᵥ U + fdNonlinearVec σ F h N U = 0 ↔
      (∀ n : Fin N,
        -(1 / 2 : ℝ) * β *
          ((U (Sum.inl (n + ⟨1, by omega⟩)) - 2 * U (Sum.inl n) +
            U (Sum.inl (n - ⟨1, by omega⟩))) / h ^ 2) -
          α * U (Sum.inl n) - U (Sum.inr n) +
          U (Sum.inl n) * (U (Sum.inl n) ^ 2 + U (Sum.inr n) ^ 2) +
          (σ * h / Real.pi) * U (Sum.inl n) *
            ∑ p : Fin N, (U (Sum.inl p) ^ 2 + U (Sum.inr p) ^ 2) = 0) ∧
      (∀ n : Fin N,
        -(1 / 2 : ℝ) * β *
          ((U (Sum.inr (n + ⟨1, by omega⟩)) - 2 * U (Sum.inr n) +
            U (Sum.inr (n - ⟨1, by omega⟩))) / h ^ 2) -
          α * U (Sum.inr n) + U (Sum.inl n) +
          U (Sum.inr n) * (U (Sum.inl n) ^ 2 + U (Sum.inr n) ^ 2) +
          (σ * h / Real.pi) * U (Sum.inr n) *
            ∑ p : Fin N, (U (Sum.inl p) ^ 2 + U (Sum.inr p) ^ 2) = F) := by
  have hsum : (∑ i : Fin N ⊕ Fin N, U i ^ 2) =
      ∑ p : Fin N, (U (Sum.inl p) ^ 2 + U (Sum.inr p) ^ 2) :=
    (Fintype.sum_sum_type fun i : Fin N ⊕ Fin N ↦ U i ^ 2).trans Finset.sum_add_distrib.symm
  rw [funext_iff, Sum.forall]
  refine and_congr (forall_congr' fun n ↦ ?_) (forall_congr' fun n ↦ ?_)
  · simp only [Pi.add_apply, Pi.zero_apply, fdLinearBlockMat_def, fdNonlinearVec,
      Matrix.fromBlocks_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec,
      Matrix.one_mulVec, Sum.elim_inl, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul, Function.comp_def, fdCirculantMat_mulVec hN, hsum]
    rw [← sub_eq_zero, ← sub_eq_zero (b := (0 : ℝ))]
    ring_nf
  · simp only [Pi.add_apply, Pi.zero_apply, fdLinearBlockMat_def, fdNonlinearVec,
      Matrix.fromBlocks_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Function.comp_def, fdCirculantMat_mulVec hN, hsum]
    rw [← sub_eq_zero, ← sub_eq_zero (b := F)]
    ring_nf

/-! ### Pseudo-arclength Continuation and Bifurcation Points -/

/-- The discrete continuation residual map $G_h(U) = \mathrm{M} U + \mathcal{N}(U)$ on
$\mathbb{R}^{2N}$. -/
@[expose]
noncomputable def fdContinuationMap (β α σ F h : ℝ) (N : ℕ) (U : Fin N ⊕ Fin N → ℝ) :
    Fin N ⊕ Fin N → ℝ :=
  fdLinearBlockMat β α h N *ᵥ U + fdNonlinearVec σ F h N U

lemma fdContinuationMap_def (β α σ F h : ℝ) (N : ℕ) (U : Fin N ⊕ Fin N → ℝ) :
    fdContinuationMap β α σ F h N U =
      fdLinearBlockMat β α h N *ᵥ U + fdNonlinearVec σ F h N U := rfl

/-- The symmetric $2 \times 2$ diagonal-block Jacobian $\mathrm{J}(U)$ of the local cubic
terms $(u_1(u_1^2 + u_2^2), u_2(u_1^2 + u_2^2))$. -/
@[expose]
def fdLocalNonlinearJac (N : ℕ) (U : Fin N ⊕ Fin N → ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks
    (Matrix.diagonal fun n ↦ 3 * U (Sum.inl n) ^ 2 + U (Sum.inr n) ^ 2)
    (Matrix.diagonal fun n ↦ 2 * U (Sum.inl n) * U (Sum.inr n))
    (Matrix.diagonal fun n ↦ 2 * U (Sum.inl n) * U (Sum.inr n))
    (Matrix.diagonal fun n ↦ U (Sum.inl n) ^ 2 + 3 * U (Sum.inr n) ^ 2)

lemma fdLocalNonlinearJac_def (N : ℕ) (U : Fin N ⊕ Fin N → ℝ) :
    fdLocalNonlinearJac N U =
      Matrix.fromBlocks
        (Matrix.diagonal fun n ↦ 3 * U (Sum.inl n) ^ 2 + U (Sum.inr n) ^ 2)
        (Matrix.diagonal fun n ↦ 2 * U (Sum.inl n) * U (Sum.inr n))
        (Matrix.diagonal fun n ↦ 2 * U (Sum.inl n) * U (Sum.inr n))
        (Matrix.diagonal fun n ↦ U (Sum.inl n) ^ 2 + 3 * U (Sum.inr n) ^ 2) := rfl

/-- The exact Jacobian matrix $\partial_U G_h(U, \lambda) = \mathrm{M} + \mathrm{J}(U) +
\frac{\sigma h}{\pi}\big((U^\top U)\mathrm{I}_{2N} + 2 U U^\top\big)$ of the discrete
continuation system. -/
@[expose]
noncomputable def fdContinuationJacobian (β α σ h : ℝ) (N : ℕ) (U : Fin N ⊕ Fin N → ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  fdLinearBlockMat β α h N + fdLocalNonlinearJac N U +
    (σ * h / Real.pi) • ((∑ i, U i ^ 2) • 1 + (2 : ℝ) • Matrix.vecMulVec U U)

lemma fdContinuationJacobian_def (β α σ h : ℝ) (N : ℕ) (U : Fin N ⊕ Fin N → ℝ) :
    fdContinuationJacobian β α σ h N U =
      fdLinearBlockMat β α h N + fdLocalNonlinearJac N U +
        (σ * h / Real.pi) • ((∑ i, U i ^ 2) • 1 + (2 : ℝ) • Matrix.vecMulVec U U) := rfl

/-- The discrete continuation map `fdContinuationMap` is Fréchet differentiable everywhere on
$\mathbb{R}^{2N}$ with derivative given by `fdContinuationJacobian`. -/
theorem hasFDerivAt_fdContinuationMap (β α σ F h : ℝ) (N : ℕ) (U : Fin N ⊕ Fin N → ℝ) :
    HasFDerivAt (fdContinuationMap β α σ F h N)
      ((Matrix.toLin' (fdContinuationJacobian β α σ h N U)).toContinuousLinearMap) U := by
  let L_lin : (Fin N ⊕ Fin N → ℝ) →L[ℝ] (Fin N ⊕ Fin N → ℝ) :=
    (Matrix.toLin' (fdLinearBlockMat β α h N)).toContinuousLinearMap
  let L_nonlin : (Fin N ⊕ Fin N → ℝ) →L[ℝ] (Fin N ⊕ Fin N → ℝ) :=
    (Matrix.toLin' (fdLocalNonlinearJac N U +
      (σ * h / Real.pi) • ((∑ j, U j ^ 2) • 1 +
        (2 : ℝ) • Matrix.vecMulVec U U))).toContinuousLinearMap
  let prj (j : Fin N ⊕ Fin N) : (Fin N ⊕ Fin N → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ⊕ Fin N ↦ ℝ) j
  have hlin : HasFDerivAt (fun V : Fin N ⊕ Fin N → ℝ ↦ fdLinearBlockMat β α h N *ᵥ V) L_lin U :=
    L_lin.hasFDerivAt
  have hcoord : ∀ j : Fin N ⊕ Fin N, HasFDerivAt (fun V : Fin N ⊕ Fin N → ℝ ↦ V j) (prj j) U :=
    fun j ↦ (prj j).hasFDerivAt
  have hsq : ∀ j : Fin N ⊕ Fin N,
      HasFDerivAt (fun V : Fin N ⊕ Fin N → ℝ ↦ V j ^ 2) ((2 * U j) • prj j) U := by
    intro j
    have hm := (hcoord j).mul (hcoord j)
    have hfn : (fun V : Fin N ⊕ Fin N → ℝ ↦ V j ^ 2) = fun V ↦ V j * V j := by
      ext V; ring
    have hd : ((2 * U j) • prj j) = U j • prj j + U j • prj j := by
      ext V; simp [prj]; ring
    rw [hfn, hd]
    exact hm
  have hnormSq : HasFDerivAt (fun V : Fin N ⊕ Fin N → ℝ ↦ ∑ j : Fin N ⊕ Fin N, V j ^ 2)
      (∑ j : Fin N ⊕ Fin N, (2 * U j) • prj j) U := by
    have hs := HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hsq j
    have hfn : (∑ j : Fin N ⊕ Fin N, fun V : Fin N ⊕ Fin N → ℝ ↦ V j ^ 2) =
        fun V ↦ ∑ j : Fin N ⊕ Fin N, V j ^ 2 := by
      ext V
      exact Finset.sum_apply V Finset.univ _
    rwa [hfn] at hs
  have hnonlin_pi : ∀ i : Fin N ⊕ Fin N,
      HasFDerivAt (fun V ↦ fdNonlinearVec σ F h N V i) (prj i ∘L L_nonlin) U := by
    intro i
    cases i with
    | inl n =>
      have hc1 := (hcoord (Sum.inl n)).mul ((hsq (Sum.inl n)).add (hsq (Sum.inr n)))
      have hc2 := (hnormSq.mul (hcoord (Sum.inl n))).const_mul (σ * h / Real.pi)
      have hdeq : prj (Sum.inl n) ∘L L_nonlin =
          (U (Sum.inl n) •
            ((2 * U (Sum.inl n)) • prj (Sum.inl n) + (2 * U (Sum.inr n)) • prj (Sum.inr n)) +
           (U (Sum.inl n) ^ 2 + U (Sum.inr n) ^ 2) • prj (Sum.inl n)) +
          (σ * h / Real.pi) •
            ((∑ j : Fin N ⊕ Fin N, U j ^ 2) • prj (Sum.inl n) +
             U (Sum.inl n) • ∑ j : Fin N ⊕ Fin N, (2 * U j) • prj j) := by
        ext V
        change ((fdLocalNonlinearJac N U +
          (σ * h / Real.pi) • ((∑ j, U j ^ 2) • 1 + (2 : ℝ) • Matrix.vecMulVec U U)) *ᵥ V)
          (Sum.inl n) = _
        simp only [prj, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          fdLocalNonlinearJac, Matrix.fromBlocks_mulVec, Sum.elim_inl, Function.comp_def,
          Matrix.mulVec_diagonal, Matrix.vecMulVec_mulVec, dotProduct, op_smul_eq_smul,
          add_apply, smul_apply, ContinuousLinearMap.proj_apply, FunLike.coe_sum,
          Finset.sum_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
        simp only [mul_assoc, ← Finset.mul_sum]
        ring
      rw [hdeq]
      have hc := hc1.add hc2
      simp only [Pi.add_apply] at hc
      have hfn : (fun V : Fin N ⊕ Fin N → ℝ ↦ fdNonlinearVec σ F h N V (Sum.inl n)) =
          ((fun V : Fin N ⊕ Fin N → ℝ ↦ V (Sum.inl n)) *
              ((fun V : Fin N ⊕ Fin N → ℝ ↦ V (Sum.inl n) ^ 2) +
                fun V : Fin N ⊕ Fin N → ℝ ↦ V (Sum.inr n) ^ 2) +
            fun y : Fin N ⊕ Fin N → ℝ ↦
              σ * h / Real.pi * ((fun V : Fin N ⊕ Fin N → ℝ ↦ ∑ j, V j ^ 2) *
                fun V : Fin N ⊕ Fin N → ℝ ↦ V (Sum.inl n)) y) := by
        ext V
        simp only [fdNonlinearVec, Pi.mul_apply, Pi.add_apply]
        ring
      rw [hfn]
      exact hc
    | inr n =>
      have hc1 := (hcoord (Sum.inr n)).mul ((hsq (Sum.inl n)).add (hsq (Sum.inr n)))
      have hc2 := ((hnormSq.mul (hcoord (Sum.inr n))).const_mul (σ * h / Real.pi)).sub_const F
      have hdeq : prj (Sum.inr n) ∘L L_nonlin =
          (U (Sum.inr n) •
            ((2 * U (Sum.inl n)) • prj (Sum.inl n) + (2 * U (Sum.inr n)) • prj (Sum.inr n)) +
           (U (Sum.inl n) ^ 2 + U (Sum.inr n) ^ 2) • prj (Sum.inr n)) +
          (σ * h / Real.pi) •
            ((∑ j : Fin N ⊕ Fin N, U j ^ 2) • prj (Sum.inr n) +
             U (Sum.inr n) • ∑ j : Fin N ⊕ Fin N, (2 * U j) • prj j) := by
        ext V
        change ((fdLocalNonlinearJac N U +
          (σ * h / Real.pi) • ((∑ j, U j ^ 2) • 1 + (2 : ℝ) • Matrix.vecMulVec U U)) *ᵥ V)
          (Sum.inr n) = _
        simp only [prj, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          fdLocalNonlinearJac, Matrix.fromBlocks_mulVec, Sum.elim_inr, Function.comp_def,
          Matrix.mulVec_diagonal, Matrix.vecMulVec_mulVec, dotProduct, op_smul_eq_smul,
          add_apply, smul_apply, ContinuousLinearMap.proj_apply, FunLike.coe_sum,
          Finset.sum_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
        simp only [mul_assoc, ← Finset.mul_sum]
        ring
      rw [hdeq]
      have hc := hc1.add hc2
      simp only [Pi.add_apply] at hc
      have hfn : (fun V : Fin N ⊕ Fin N → ℝ ↦ fdNonlinearVec σ F h N V (Sum.inr n)) =
          ((fun V : Fin N ⊕ Fin N → ℝ ↦ V (Sum.inr n)) *
              ((fun V : Fin N ⊕ Fin N → ℝ ↦ V (Sum.inl n) ^ 2) +
                fun V : Fin N ⊕ Fin N → ℝ ↦ V (Sum.inr n) ^ 2) +
            fun x : Fin N ⊕ Fin N → ℝ ↦
              σ * h / Real.pi * ((fun V : Fin N ⊕ Fin N → ℝ ↦ ∑ j, V j ^ 2) *
                fun V : Fin N ⊕ Fin N → ℝ ↦ V (Sum.inr n)) x - F) := by
        ext V
        simp only [fdNonlinearVec, Pi.mul_apply, Pi.add_apply]
        ring
      rw [hfn]
      exact hc
  have hnonlin : HasFDerivAt (fdNonlinearVec σ F h N) L_nonlin U := hasFDerivAt_pi.mpr hnonlin_pi
  have hjac : L_lin + L_nonlin =
      (Matrix.toLin' (fdContinuationJacobian β α σ h N U)).toContinuousLinearMap := by
    ext V i
    change (fdLinearBlockMat β α h N *ᵥ V) i +
      ((fdLocalNonlinearJac N U +
        (σ * h / Real.pi) • ((∑ j, U j ^ 2) • 1 + (2 : ℝ) • Matrix.vecMulVec U U)) *ᵥ V) i =
      (fdContinuationJacobian β α σ h N U *ᵥ V) i
    simp only [fdContinuationJacobian, Matrix.add_mulVec, Pi.add_apply]
    ring
  rw [← hjac]
  exact hlin.add hnonlin

/-- The continuous-problem dispersion relation along the flat-solution branch
($\rho_\bullet \ge 1$): $\alpha - 2\rho_\bullet(\sigma + 1) \pm \sqrt{\rho_\bullet^2 - 1} =
\frac{1}{2}\beta k^2$ for a positive integer wavenumber $k \ge 1$. -/
@[expose]
def dispersionRelCont (β α σ ρ_bullet : ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ 1 ≤ ρ_bullet ∧
    (α - 2 * ρ_bullet * (σ + 1) + Real.sqrt (ρ_bullet ^ 2 - 1) = β * ((k : ℝ) ^ 2 / 2) ∨
     α - 2 * ρ_bullet * (σ + 1) - Real.sqrt (ρ_bullet ^ 2 - 1) = β * ((k : ℝ) ^ 2 / 2))

lemma dispersionRelCont_iff_div {β α σ ρ_bullet : ℝ} (hβ : β ≠ 0) (k : ℕ) :
    dispersionRelCont β α σ ρ_bullet k ↔
      1 ≤ k ∧ 1 ≤ ρ_bullet ∧
        ((α - 2 * ρ_bullet * (σ + 1) + Real.sqrt (ρ_bullet ^ 2 - 1)) / β = (k : ℝ) ^ 2 / 2 ∨
         (α - 2 * ρ_bullet * (σ + 1) - Real.sqrt (ρ_bullet ^ 2 - 1)) / β = (k : ℝ) ^ 2 / 2) := by
  simp only [dispersionRelCont, div_eq_iff hβ, mul_comm _ β]

/-- The quadratic discriminant $\Delta_{\mathrm{BP}}(k) =
\left(\alpha - \frac{1}{2}\beta k^2\right)^2 - (4(\sigma + 1)^2 - 1)$ governing bifurcation
points along the flat branch when $F$ is the continuation parameter. -/
@[expose]
noncomputable def bpFDiscriminant (β α σ : ℝ) (k : ℕ) : ℝ :=
  (α - (1 / 2) * β * (k : ℝ) ^ 2) ^ 2 - (4 * (σ + 1) ^ 2 - 1)

/-- The upper flat-intensity bifurcation root $\rho_{\bullet,+}(k)$ for fixed $\alpha$. -/
@[expose]
noncomputable def bpFRootPlus (β α σ : ℝ) (k : ℕ) : ℝ :=
  (2 * (σ + 1) * (α - (1 / 2) * β * (k : ℝ) ^ 2) +
    Real.sqrt (bpFDiscriminant β α σ k)) / (4 * (σ + 1) ^ 2 - 1)

/-- The lower flat-intensity bifurcation root $\rho_{\bullet,-}(k)$ for fixed $\alpha$. -/
@[expose]
noncomputable def bpFRootMinus (β α σ : ℝ) (k : ℕ) : ℝ :=
  (2 * (σ + 1) * (α - (1 / 2) * β * (k : ℝ) ^ 2) -
    Real.sqrt (bpFDiscriminant β α σ k)) / (4 * (σ + 1) ^ 2 - 1)

/-- For $\sigma \ge 0$, the dispersion relation at wavenumber $k$ holds if and only if
$\Delta_{\mathrm{BP}}(k) \ge 0$ and $\rho_\bullet \ge 1$ equals one of the two quadratic roots
`bpFRootPlus` or `bpFRootMinus`. -/
theorem dispersionRelCont_iff_bpFRoot {σ : ℝ} (hσ : 0 ≤ σ) (β α ρ_bullet : ℝ) (k : ℕ) :
    dispersionRelCont β α σ ρ_bullet k ↔
      1 ≤ k ∧ 1 ≤ ρ_bullet ∧ 0 ≤ bpFDiscriminant β α σ k ∧
        (ρ_bullet = bpFRootPlus β α σ k ∨ ρ_bullet = bpFRootMinus β α σ k) := by
  have hc : 0 < 4 * (σ + 1) ^ 2 - 1 := by nlinarith
  have hcne : 4 * (σ + 1) ^ 2 - 1 ≠ 0 := ne_of_gt hc
  set A : ℝ := α - (1 / 2) * β * (k : ℝ) ^ 2
  have hquad : ∀ r : ℝ, (A - 2 * (σ + 1) * r) ^ 2 = r ^ 2 - 1 ↔
      ((4 * (σ + 1) ^ 2 - 1) * r - 2 * (σ + 1) * A) ^ 2 = bpFDiscriminant β α σ k := by
    intro r
    simp only [bpFDiscriminant, A]
    constructor
    · intro h
      linear_combination (4 * (σ + 1) ^ 2 - 1) * h
    · intro h
      have hmul : (4 * (σ + 1) ^ 2 - 1) *
          ((α - 1 / 2 * β * (k : ℝ) ^ 2 - 2 * (σ + 1) * r) ^ 2 - (r ^ 2 - 1)) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp hmul with hc0 | hzero
      · exact absurd hc0 hcne
      · exact sub_eq_zero.mp hzero
  constructor
  · rintro ⟨hk, hρ, hdisp⟩
    have hsq : (A - 2 * (σ + 1) * ρ_bullet) ^ 2 = ρ_bullet ^ 2 - 1 := by
      have hnonneg : 0 ≤ ρ_bullet ^ 2 - 1 := by nlinarith
      rcases hdisp with h1 | h2
      · have hdiff : A - 2 * (σ + 1) * ρ_bullet = -Real.sqrt (ρ_bullet ^ 2 - 1) := by
          dsimp only [A]; linarith
        rw [hdiff, neg_sq, Real.sq_sqrt hnonneg]
      · have hdiff : A - 2 * (σ + 1) * ρ_bullet = Real.sqrt (ρ_bullet ^ 2 - 1) := by
          dsimp only [A]; linarith
        rw [hdiff, Real.sq_sqrt hnonneg]
    have hdisc : 0 ≤ bpFDiscriminant β α σ k := by
      rw [← (hquad ρ_bullet).mp hsq]
      exact sq_nonneg _
    have hroot_sq : ((4 * (σ + 1) ^ 2 - 1) * ρ_bullet - 2 * (σ + 1) * A) ^ 2 =
        Real.sqrt (bpFDiscriminant β α σ k) ^ 2 := by
      rw [Real.sq_sqrt hdisc]
      exact (hquad ρ_bullet).mp hsq
    refine ⟨hk, hρ, hdisc, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hroot_sq with hp | hm
    · left
      rw [bpFRootPlus, eq_div_iff hcne]
      dsimp only [A] at hp
      linarith
    · right
      rw [bpFRootMinus, eq_div_iff hcne]
      dsimp only [A] at hm
      linarith
  · rintro ⟨hk, hρ, hdisc, hroot⟩
    have hroot_sq : ((4 * (σ + 1) ^ 2 - 1) * ρ_bullet - 2 * (σ + 1) * A) ^ 2 =
        bpFDiscriminant β α σ k := by
      rcases hroot with hp | hm
      · rw [hp, bpFRootPlus, mul_div_cancel₀ _ hcne]
        have h1 : 2 * (σ + 1) * A + Real.sqrt (bpFDiscriminant β α σ k) - 2 * (σ + 1) * A =
            Real.sqrt (bpFDiscriminant β α σ k) := by ring
        rw [h1, Real.sq_sqrt hdisc]
      · rw [hm, bpFRootMinus, mul_div_cancel₀ _ hcne]
        have h1 : 2 * (σ + 1) * A - Real.sqrt (bpFDiscriminant β α σ k) - 2 * (σ + 1) * A =
            -Real.sqrt (bpFDiscriminant β α σ k) := by ring
        rw [h1, neg_sq, Real.sq_sqrt hdisc]
    have hsq : (A - 2 * (σ + 1) * ρ_bullet) ^ 2 = Real.sqrt (ρ_bullet ^ 2 - 1) ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith)]
      exact (hquad ρ_bullet).mpr hroot_sq
    refine ⟨hk, hρ, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · right; dsimp only [A] at hpos; linarith
    · left; dsimp only [A] at hneg; linarith

/-- When $\beta < 0$ and $\sigma \ge 0$, infinitely many positive integer wavenumbers $k$ satisfy
$\Delta_{\mathrm{BP}}(k) \ge 0$ and produce a bifurcation point $\rho_{\bullet,+}(k) \ge 1$ for
continuation in $F$. -/
theorem bp_F_infinite_of_neg_beta {β α σ : ℝ} (hβ : β < 0) (hσ : 0 ≤ σ) :
    {k : ℕ | 1 ≤ k ∧ 0 ≤ bpFDiscriminant β α σ k ∧ 1 ≤ bpFRootPlus β α σ k}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  have hpos : 0 < -β := neg_pos.mpr hβ
  have hc : 0 < 4 * (σ + 1) ^ 2 - 1 := by nlinarith
  let B : ℝ := max 0 (2 * (2 * (σ + 1) + 1 - α) / (-β))
  let k : ℕ := max (N + 1) (Nat.ceil B + 1)
  have hk_gt : N < k := lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _)
  have hk1 : 1 ≤ k := by omega
  have hkB : B ≤ (k : ℝ) := by
    have hceil : B ≤ (Nat.ceil B + 1 : ℕ) := by
      push_cast
      linarith [Nat.le_ceil B]
    exact hceil.trans (Nat.cast_le.mpr (le_max_right _ _))
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hA : 2 * (σ + 1) + 1 ≤ α - (1 / 2) * β * (k : ℝ) ^ 2 := by
    have h1 : 2 * (2 * (σ + 1) + 1 - α) / (-β) ≤ (k : ℝ) ^ 2 :=
      (le_max_right _ _).trans (hkB.trans hk2)
    rw [div_le_iff₀ hpos] at h1
    linarith
  have hdisc : 0 ≤ bpFDiscriminant β α σ k := by
    rw [bpFDiscriminant]
    nlinarith
  have hroot : 1 ≤ bpFRootPlus β α σ k := by
    rw [bpFRootPlus, le_div_iff₀ hc]
    have hsqrt : 0 ≤ Real.sqrt (bpFDiscriminant β α σ k) := Real.sqrt_nonneg _
    nlinarith
  exact ⟨k, ⟨hk1, hdisc, hroot⟩, hk_gt⟩

/-- When $\beta > 0$ and $\sigma \ge 0$, only finitely many positive integer wavenumbers $k$ can
yield a bifurcation point $\rho_{\bullet,\pm}(k) \ge 1$ along the flat branch for continuation
in $F$. -/
theorem bp_F_finite_of_pos_beta {β α σ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) :
    {k : ℕ | 1 ≤ k ∧ 0 ≤ bpFDiscriminant β α σ k ∧
      (1 ≤ bpFRootPlus β α σ k ∨ 1 ≤ bpFRootMinus β α σ k)}.Finite := by
  have hc : 0 < 4 * (σ + 1) ^ 2 - 1 := by nlinarith
  let M : ℕ := Nat.ceil (max 0 (2 * α / β)) + 1
  refine (Finset.finite_toSet (Finset.Iic M)).subset fun k hk ↦ ?_
  rcases hk with ⟨hk1, hdisc, hroots⟩
  rw [Finset.mem_coe, Finset.mem_Iic]
  have hsqrt : 0 ≤ Real.sqrt (bpFDiscriminant β α σ k) := Real.sqrt_nonneg _
  have hplus : 1 ≤ bpFRootPlus β α σ k := by
    rcases hroots with hp | hm
    · exact hp
    · refine hm.trans ?_
      rw [bpFRootMinus, bpFRootPlus]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hc)
  rw [bpFRootPlus, le_div_iff₀ hc] at hplus
  set A : ℝ := α - (1 / 2) * β * (k : ℝ) ^ 2
  have hApos : 0 < A := by
    by_contra hle
    push Not at hle
    have hsq_le : Real.sqrt (bpFDiscriminant β α σ k) ≤ -A := by
      rw [Real.sqrt_le_left (by linarith), bpFDiscriminant]
      dsimp only [A]
      nlinarith
    nlinarith
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk_bound : (k : ℝ) ≤ max 0 (2 * α / β) := by
    refine le_max_of_le_right ?_
    rw [le_div_iff₀ hβ]
    dsimp only [A] at hApos
    nlinarith
  have hceil : (k : ℝ) ≤ (M : ℝ) := by
    dsimp only [M]
    push_cast
    linarith [Nat.le_ceil (max 0 (2 * α / β))]
  exact Nat.cast_le.mp hceil

/-- The quartic polynomial $P_+(X) = 4 X^4 + 4\beta k^2 X^3 + (\beta^2 k^4 + 8) X^2 +
(4\beta k^2 + 8 F^2) X + (\beta^2 k^4 + 4\beta k^2 F^2 + 4)$ governing bifurcation points along
the flat branch when $\alpha$ is the continuation parameter (note the preprint prints $k^3$ in
the cubic coefficient of `\eqref{eq:1657}`). -/
@[expose]
noncomputable def bpAlphaQuarticPlus (β F : ℝ) (k : ℕ) : Polynomial ℝ :=
  C 4 * X ^ 4 +
    C (4 * β * (k : ℝ) ^ 2) * X ^ 3 +
    C (β ^ 2 * (k : ℝ) ^ 4 + 8) * X ^ 2 +
    C (4 * β * (k : ℝ) ^ 2 + 8 * F ^ 2) * X +
    C (β ^ 2 * (k : ℝ) ^ 4 + 4 * β * (k : ℝ) ^ 2 * F ^ 2 + 4)

/-- The conjugate quartic polynomial $P_-(X) = 4 X^4 - 4\beta k^2 X^3 + (\beta^2 k^4 + 8) X^2 -
(4\beta k^2 + 8 F^2) X + (\beta^2 k^4 + 4\beta k^2 F^2 + 4)$. -/
@[expose]
noncomputable def bpAlphaQuarticMinus (β F : ℝ) (k : ℕ) : Polynomial ℝ :=
  C 4 * X ^ 4 -
    C (4 * β * (k : ℝ) ^ 2) * X ^ 3 +
    C (β ^ 2 * (k : ℝ) ^ 4 + 8) * X ^ 2 -
    C (4 * β * (k : ℝ) ^ 2 + 8 * F ^ 2) * X +
    C (β ^ 2 * (k : ℝ) ^ 4 + 4 * β * (k : ℝ) ^ 2 * F ^ 2 + 4)

/-- Reflection symmetry $P_+(-X) = P_-(X)$ between the two $\alpha$-continuation bifurcation
quartics. -/
theorem bpAlphaQuarticPlus_neg_eq_minus (β F x : ℝ) (k : ℕ) :
    Polynomial.eval (-x) (bpAlphaQuarticPlus β F k) =
      Polynomial.eval x (bpAlphaQuarticMinus β F k) := by
  simp only [bpAlphaQuarticPlus, bpAlphaQuarticMinus, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

private lemma eval_bpAlphaQuarticMinus_factor (β F x : ℝ) (k : ℕ) :
    Polynomial.eval x (bpAlphaQuarticMinus β F k) =
      (1 + x ^ 2) * ((2 * x - β * (k : ℝ) ^ 2) ^ 2 + 4) -
        4 * F ^ 2 * (2 * x - β * (k : ℝ) ^ 2) := by
  simp only [bpAlphaQuarticMinus, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

private lemma dispersionRelCont_alpha_signed_iff {β α σ F r x : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hρ : 1 ≤ F ^ 2 / (1 + r ^ 2)) (hx2 : x ^ 2 = r ^ 2)
    (hα : α = (1 + 2 * σ) * (F ^ 2 / (1 + r ^ 2)) + x) :
    dispersionRelCont β α σ (F ^ 2 / (1 + r ^ 2)) k ↔
      Polynomial.eval x (bpAlphaQuarticMinus β F k) = 0 := by
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have h1rne : 1 + r ^ 2 ≠ 0 := ne_of_gt h1r
  have h1x : 1 + x ^ 2 = 1 + r ^ 2 := by rw [hx2]
  have h1xne : 1 + x ^ 2 ≠ 0 := by rw [h1x]; exact h1rne
  set ρ_bullet : ℝ := F ^ 2 / (1 + r ^ 2)
  have hnonneg : 0 ≤ ρ_bullet ^ 2 - 1 := by nlinarith
  have hiff1 : dispersionRelCont β α σ ρ_bullet k ↔
      (α - 2 * ρ_bullet * (σ + 1) - β * ((k : ℝ) ^ 2 / 2)) ^ 2 =
        Real.sqrt (ρ_bullet ^ 2 - 1) ^ 2 := by
    simp only [dispersionRelCont, hk, hρ, true_and, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h1 | h2)
      · right; linarith
      · left; linarith
    · rintro (h1 | h2)
      · right; linarith
      · left; linarith
  rw [hiff1, Real.sq_sqrt hnonneg, eval_bpAlphaQuarticMinus_factor]
  have hdiff : α - 2 * ρ_bullet * (σ + 1) - β * ((k : ℝ) ^ 2 / 2) =
      ((2 * x - β * (k : ℝ) ^ 2) * (1 + x ^ 2) - 2 * F ^ 2) / (2 * (1 + x ^ 2)) := by
    rw [hα]
    dsimp only [ρ_bullet]
    rw [← h1x]
    field_simp [h1xne]
    ring
  have hrhs : ρ_bullet ^ 2 - 1 = (4 * F ^ 4 - 4 * (1 + x ^ 2) ^ 2) / (4 * (1 + x ^ 2) ^ 2) := by
    dsimp only [ρ_bullet]
    rw [← h1x]
    field_simp [h1xne]
  rw [hdiff, hrhs, div_pow]
  have hden : (2 * (1 + x ^ 2)) ^ 2 = 4 * (1 + x ^ 2) ^ 2 := by ring
  have hden_ne : 4 * (1 + x ^ 2) ^ 2 ≠ 0 := by positivity
  rw [hden, div_eq_div_iff hden_ne hden_ne, mul_eq_mul_right_iff, or_iff_left hden_ne]
  constructor
  · intro h
    rw [← mul_left_inj' h1xne]
    linear_combination h
  · intro h
    have hmul : (1 + x ^ 2) *
        ((1 + x ^ 2) * ((2 * x - β * (k : ℝ) ^ 2) ^ 2 + 4) -
          4 * F ^ 2 * (2 * x - β * (k : ℝ) ^ 2)) = 0 := by
      rw [h, mul_zero]
    linear_combination hmul

/-- Under the change of variables $\rho_\bullet = \frac{F^2}{1 + r^2}$ with $1 \le \rho_\bullet$
and $k \ge 1$, the dispersion relation `\eqref{eq:3717}` coupled with the flat-branch relation
$\alpha = (1 + 2\sigma)\rho_\bullet \pm \sqrt{F^2 / \rho_\bullet - 1}$ is equivalent to $|r|$
being a root of $P_-$ (for the $+$ branch) or $P_+$ (for the $-$ branch). -/
theorem dispersionRelCont_alpha_iff_quartic {β α σ F r : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hρ : 1 ≤ F ^ 2 / (1 + r ^ 2))
    (hα : α = (1 + 2 * σ) * (F ^ 2 / (1 + r ^ 2)) +
        Real.sqrt (F ^ 2 / (F ^ 2 / (1 + r ^ 2)) - 1) ∨
      α = (1 + 2 * σ) * (F ^ 2 / (1 + r ^ 2)) -
        Real.sqrt (F ^ 2 / (F ^ 2 / (1 + r ^ 2)) - 1)) :
    dispersionRelCont β α σ (F ^ 2 / (1 + r ^ 2)) k ↔
      (α = (1 + 2 * σ) * (F ^ 2 / (1 + r ^ 2)) + |r| ∧
        Polynomial.eval |r| (bpAlphaQuarticMinus β F k) = 0) ∨
      (α = (1 + 2 * σ) * (F ^ 2 / (1 + r ^ 2)) - |r| ∧
        Polynomial.eval |r| (bpAlphaQuarticPlus β F k) = 0) := by
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have h1rne : 1 + r ^ 2 ≠ 0 := ne_of_gt h1r
  have hF2 : 0 < F ^ 2 := by
    rw [le_div_iff₀ h1r] at hρ
    linarith
  have hFne : F ≠ 0 := by
    intro h0
    simp [h0] at hF2
  have hsqrt_r : Real.sqrt (F ^ 2 / (F ^ 2 / (1 + r ^ 2)) - 1) = |r| := by
    have hsimp : F ^ 2 / (F ^ 2 / (1 + r ^ 2)) - 1 = r ^ 2 := by
      field_simp [h1rne, hFne]
      ring
    rw [hsimp, Real.sqrt_sq_eq_abs]
  rw [hsqrt_r] at hα
  have hplus_symm : Polynomial.eval |r| (bpAlphaQuarticPlus β F k) =
      Polynomial.eval (-|r|) (bpAlphaQuarticMinus β F k) := by
    simpa [neg_neg] using bpAlphaQuarticPlus_neg_eq_minus β F (-|r|) k
  rcases hα with hp | hm
  · have hiff := dispersionRelCont_alpha_signed_iff (β := β) hk hρ (sq_abs r) hp
    constructor
    · intro hdisp
      exact Or.inl ⟨hp, hiff.mp hdisp⟩
    · rintro (⟨_, hroot⟩ | ⟨hm', hroot⟩)
      · exact hiff.mpr hroot
      · have habs0 : |r| = 0 := by linarith
        rw [hplus_symm, habs0, neg_zero] at hroot
        rw [habs0] at hiff
        exact hiff.mpr hroot
  · have hm_add : α = (1 + 2 * σ) * (F ^ 2 / (1 + r ^ 2)) + (-|r|) := by linarith
    have hiff := dispersionRelCont_alpha_signed_iff (β := β) hk hρ
      (by rw [neg_sq, sq_abs]) hm_add
    constructor
    · intro hdisp
      refine Or.inr ⟨hm, ?_⟩
      rw [hplus_symm]
      exact hiff.mp hdisp
    · rintro (⟨hp', hroot⟩ | ⟨_, hroot⟩)
      · have habs0 : |r| = 0 := by linarith
        rw [habs0] at hroot
        rw [habs0, neg_zero] at hiff
        exact hiff.mpr hroot
      · rw [hplus_symm] at hroot
        exact hiff.mpr hroot

/-- For every $\beta \neq 0$ and $F > 0$, only finitely many positive integer wavenumbers $k$ can
yield a bifurcation point along the flat-solution branch when $\alpha$ is the continuation
parameter. -/
theorem bp_alpha_finite {β F σ : ℝ} (hβ : β ≠ 0) (hF : 0 < F) :
    {k : ℕ | 1 ≤ k ∧ ∃ α ρ_bullet : ℝ, ρ_bullet ≤ F ^ 2 ∧
      dispersionRelCont β α σ ρ_bullet k ∧
      (α = (1 + 2 * σ) * ρ_bullet + Real.sqrt (F ^ 2 / ρ_bullet - 1) ∨
       α = (1 + 2 * σ) * ρ_bullet - Real.sqrt (F ^ 2 / ρ_bullet - 1))}.Finite := by
  have habsβ : 0 < |β| := abs_pos.mpr hβ
  let M : ℕ := Nat.ceil (2 * (2 * F ^ 2 + F) / |β|) + 1
  refine (Finset.finite_toSet (Finset.Iic M)).subset fun k hk ↦ ?_
  rcases hk with ⟨hk1, α, ρ_bullet, hρF, ⟨_, hρ1, hdisp⟩, hα⟩
  rw [Finset.mem_coe, Finset.mem_Iic]
  have hρpos : 0 < ρ_bullet := lt_of_lt_of_le zero_lt_one hρ1
  have hdiv_le : F ^ 2 / ρ_bullet - 1 ≤ F ^ 2 := by
    have : F ^ 2 / ρ_bullet ≤ F ^ 2 := div_le_self (sq_nonneg F) hρ1
    linarith
  have hsqrt1 : Real.sqrt (F ^ 2 / ρ_bullet - 1) ≤ F := by
    rw [Real.sqrt_le_left (le_of_lt hF)]
    exact hdiv_le
  have hsqrt2 : Real.sqrt (ρ_bullet ^ 2 - 1) ≤ F ^ 2 := by
    rw [Real.sqrt_le_left (sq_nonneg F)]
    nlinarith
  have hdiff1 : |α - 2 * ρ_bullet * (σ + 1)| ≤ F ^ 2 + F := by
    rcases hα with hp | hm
    · have h1 : α - 2 * ρ_bullet * (σ + 1) =
          Real.sqrt (F ^ 2 / ρ_bullet - 1) - ρ_bullet := by linarith
      rw [h1, abs_le]
      have hs0 := Real.sqrt_nonneg (F ^ 2 / ρ_bullet - 1)
      constructor <;> linarith
    · have h1 : α - 2 * ρ_bullet * (σ + 1) =
          -(ρ_bullet + Real.sqrt (F ^ 2 / ρ_bullet - 1)) := by linarith
      rw [h1, abs_neg, abs_of_nonneg (by linarith [Real.sqrt_nonneg (F ^ 2 / ρ_bullet - 1)])]
      linarith
  have hk_half_nonneg : 0 ≤ (k : ℝ) ^ 2 / 2 := div_nonneg (sq_nonneg _) zero_le_two
  have hbound : |β| * ((k : ℝ) ^ 2 / 2) ≤ 2 * F ^ 2 + F := by
    have heq : |β * ((k : ℝ) ^ 2 / 2)| = |β| * ((k : ℝ) ^ 2 / 2) := by
      rw [abs_mul, abs_of_nonneg hk_half_nonneg]
    rw [← heq]
    rcases hdisp with hp | hm
    · rw [← hp]
      calc
        |α - 2 * ρ_bullet * (σ + 1) + Real.sqrt (ρ_bullet ^ 2 - 1)|
          ≤ |α - 2 * ρ_bullet * (σ + 1)| + |Real.sqrt (ρ_bullet ^ 2 - 1)| := abs_add_le _ _
        _ = |α - 2 * ρ_bullet * (σ + 1)| + Real.sqrt (ρ_bullet ^ 2 - 1) := by
            rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ (F ^ 2 + F) + F ^ 2 := add_le_add hdiff1 hsqrt2
        _ = 2 * F ^ 2 + F := by ring
    · rw [← hm]
      calc
        |α - 2 * ρ_bullet * (σ + 1) - Real.sqrt (ρ_bullet ^ 2 - 1)|
          ≤ |α - 2 * ρ_bullet * (σ + 1)| + |Real.sqrt (ρ_bullet ^ 2 - 1)| := abs_sub _ _
        _ = |α - 2 * ρ_bullet * (σ + 1)| + Real.sqrt (ρ_bullet ^ 2 - 1) := by
            rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ (F ^ 2 + F) + F ^ 2 := add_le_add hdiff1 hsqrt2
        _ = 2 * F ^ 2 + F := by ring
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk_le : (k : ℝ) ≤ 2 * (2 * F ^ 2 + F) / |β| := by
    rw [le_div_iff₀ habsβ]
    nlinarith
  have hceil : (k : ℝ) ≤ (M : ℝ) := by
    dsimp only [M]
    push_cast
    linarith [Nat.le_ceil (2 * (2 * F ^ 2 + F) / |β|)]
  exact Nat.cast_le.mp hceil

/-! ### Gaussian Lattice Initial Condition and Steady-State Variation Indicator -/

/-- The finite lattice sum of Gaussians
$g_{m,P}(\theta) = \sum_{p=-P}^{P} \sum_{\ell=1}^{m}
\exp\!\left(-\frac{1}{|\beta|}\left(\theta + 2 p \pi + \frac{2\ell - m - 1}{m}\pi\right)^2\right)$
used as initial data to excite $m$-periodic frequency combs. -/
@[expose]
noncomputable def gaussianLatticeInit (β : ℝ) (m P : ℕ) (θ : ℝ) : ℝ :=
  ∑ p ∈ Finset.Icc (-(P : ℤ)) (P : ℤ),
    ∑ ℓ ∈ Finset.Icc 1 m,
      Real.exp (-(1 / |β|) *
        (θ + 2 * (p : ℝ) * Real.pi +
          ((2 * (ℓ : ℝ) - (m : ℝ) - 1) / (m : ℝ)) * Real.pi) ^ 2)

lemma gaussianLatticeInit_def (β : ℝ) (m P : ℕ) (θ : ℝ) :
    gaussianLatticeInit β m P θ =
      ∑ p ∈ Finset.Icc (-(P : ℤ)) (P : ℤ),
        ∑ ℓ ∈ Finset.Icc 1 m,
          Real.exp (-(1 / |β|) *
            (θ + 2 * (p : ℝ) * Real.pi +
              ((2 * (ℓ : ℝ) - (m : ℝ) - 1) / (m : ℝ)) * Real.pi) ^ 2) := rfl

@[simp]
lemma gaussianLatticeInit_nonneg (β : ℝ) (m P : ℕ) (θ : ℝ) :
    0 ≤ gaussianLatticeInit β m P θ := by
  rw [gaussianLatticeInit_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _

lemma gaussianLatticeInit_pos (β : ℝ) {m : ℕ} (hm : 0 < m) (P : ℕ) (θ : ℝ) :
    0 < gaussianLatticeInit β m P θ := by
  rw [gaussianLatticeInit_def]
  refine Finset.sum_pos (fun p _ ↦ Finset.sum_pos (fun ℓ _ ↦ Real.exp_pos _) ?_) ?_
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  · exact ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- The discrete time-step steady-state variation indicator
$\mathcal{V}(\psi, t_n) = \sup_{\theta \in [-\pi, \pi]}
\left\|\frac{\psi(\theta, t_n) - \psi(\theta, t_{n-1})}{t_n - t_{n-1}}\right\|$. -/
@[expose]
noncomputable def steadyStateVariationIndicator (ψ : ℝ → ℝ → ℂ) (t_prev t_curr : ℝ) : ℝ :=
  sSup ((fun θ ↦ ‖(ψ θ t_curr - ψ θ t_prev) / ((t_curr - t_prev : ℝ) : ℂ)‖) ''
    Set.Icc (-Real.pi) Real.pi)

lemma steadyStateVariationIndicator_def (ψ : ℝ → ℝ → ℂ) (t_prev t_curr : ℝ) :
    steadyStateVariationIndicator ψ t_prev t_curr =
      sSup ((fun θ ↦ ‖(ψ θ t_curr - ψ θ t_prev) / ((t_curr - t_prev : ℝ) : ℂ)‖) ''
        Set.Icc (-Real.pi) Real.pi) := rfl

@[simp]
lemma steadyStateVariationIndicator_nonneg (ψ : ℝ → ℝ → ℂ) (t_prev t_curr : ℝ) :
    0 ≤ steadyStateVariationIndicator ψ t_prev t_curr := by
  rw [steadyStateVariationIndicator_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨θ, _, rfl⟩
  exact norm_nonneg _

lemma le_steadyStateVariationIndicator {ψ : ℝ → ℝ → ℂ} {t_prev t_curr θ : ℝ}
    (hcurr : Continuous (fun ζ ↦ ψ ζ t_curr)) (hprev : Continuous (fun ζ ↦ ψ ζ t_prev))
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    ‖(ψ θ t_curr - ψ θ t_prev) / ((t_curr - t_prev : ℝ) : ℂ)‖ ≤
      steadyStateVariationIndicator ψ t_prev t_curr := by
  rw [steadyStateVariationIndicator_def]
  refine le_csSup ?_ ⟨θ, hθ, rfl⟩
  refine isCompact_Icc.bddAbove_image ?_
  exact ((hcurr.sub hprev).div_const _).norm.continuousOn

lemma steadyStateVariationIndicator_eq_zero_of_const_in_time {ψ : ℝ → ℝ → ℂ} {t_prev t_curr : ℝ}
    (hconst : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, ψ θ t_curr = ψ θ t_prev) :
    steadyStateVariationIndicator ψ t_prev t_curr = 0 := by
  rw [steadyStateVariationIndicator_def]
  have himg : ((fun θ ↦ ‖(ψ θ t_curr - ψ θ t_prev) / ((t_curr - t_prev : ℝ) : ℂ)‖) ''
      Set.Icc (-Real.pi) Real.pi) = {0} := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      simp [hconst θ hθ]
    · rintro rfl
      refine ⟨0, ⟨by linarith [Real.pi_pos], le_of_lt Real.pi_pos⟩, ?_⟩
      simp [hconst 0 ⟨by linarith [Real.pi_pos], le_of_lt Real.pi_pos⟩]
  rw [himg, csSup_singleton]

end Papers.arxiv_2502_02136
