module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Pascal Sedlmeier,
   "Stability of N-front and N-back solutions in the Barkley model", arXiv:2502.08349,
   https://arxiv.org/abs/2502.08349. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.TwistedHeteroclinic.Melnikov
public import Papers.arxiv_2502_08349.MatchingSpectrum

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Singular Fast Front/Back Connections, Profile Derivatives, and Planar Adjoints

This module formalizes in Lean with standard axioms the fast-subsystem heteroclinic front and back
profiles, explicit derivative identities, asymptotic Wronskian determinants, and planar fast
adjoint variational solutions for Christian Kuehn and Pascal Sedlmeier, *"Stability of $N$-front
and $N$-back solutions in the Barkley model"*, `arXiv:2502.08349`:

1. **Barkley fast kinetic map and logistic wave profile**: `barkleyFastPhi` and `barkleyPhi`,
   smoothness, positivity, reflection symmetry, first and second derivative identities, and
   asymptotic limits at $\pm\infty$.
2. **Singular fast front and fast back connections**: `barkleyQfProfile`, `barkleyQbProfile`,
   `barkleySfProfile`, `barkleySbProfile`, `barkleyXf`, `barkleyXb`, and corner equilibria
   `barkleyY1`, `barkleyY2`, together with strict monotonicity, exact second-order ODEs at
   $(D_0(r), \mu_0(r))$, and heteroclinic connection proofs in both $\mathbb{R}^3$ and
   $\mathbb{R}^2$.
3. **Closed-form profile derivatives and asymptotic Wronskian determinants**: all four closed-form
   first and second derivative formulas for $q_f$ and $q_b$, directional limits at $+\infty$, and
   strict positivity on $(0, +\infty)$ of `barkleyD0BMinus` and `barkleyD0FMinus`.
4. **Planar fast adjoints and three-dimensional $\varepsilon = 0$ counterexamples**:
   `barkleyPsiFLiteral3D` and `barkleyPsiBLiteral3D`, equivalence of their $(q, s)$ projections
   with `PaperLib.Dynamics.abelFastAdjoint` solving the planar fast adjoint variational equation,
   decay as $\xi \to +\infty$, and concrete witnesses showing why the literal $\varepsilon = 0$
   three-dimensional adjoint and $\varepsilon = 0$ rescaled inner-product limit require slow-layer
   coupling and $\varepsilon > 0$ slow-manifold tracking.

## Main declarations

* `Papers.arxiv_2502_08349.barkleyFastPhi`, `Papers.arxiv_2502_08349.barkleyPhi`,
  `Papers.arxiv_2502_08349.contDiff_barkleyPhi`, `Papers.arxiv_2502_08349.deriv_barkleyPhi`,
  `Papers.arxiv_2502_08349.deriv_deriv_barkleyPhi`.
* `Papers.arxiv_2502_08349.barkleyQfProfile`, `Papers.arxiv_2502_08349.barkleyQbProfile`,
  `Papers.arxiv_2502_08349.barkleySfProfile`, `Papers.arxiv_2502_08349.barkleySbProfile`,
  `Papers.arxiv_2502_08349.barkleyXf`, `Papers.arxiv_2502_08349.barkleyXb`,
  `Papers.arxiv_2502_08349.barkleyY1`, `Papers.arxiv_2502_08349.barkleyY2`.
* `Papers.arxiv_2502_08349.isHeteroclinicConnectionOn_barkleyXf`,
  `Papers.arxiv_2502_08349.isHeteroclinicConnectionOn_barkleyXb`,
  `Papers.arxiv_2502_08349.barkleySfProfile_eq_exp`,
  `Papers.arxiv_2502_08349.deriv_barkleySfProfile_eq_exp`,
  `Papers.arxiv_2502_08349.barkleySbProfile_eq_exp`,
  `Papers.arxiv_2502_08349.deriv_barkleySbProfile_eq_exp`,
  `Papers.arxiv_2502_08349.barkleyD0BMinus`, `Papers.arxiv_2502_08349.barkleyD0FMinus`.
* `Papers.arxiv_2502_08349.barkleyPsiFLiteral3D`,
  `Papers.arxiv_2502_08349.barkleyPsiBLiteral3D`,
  `Papers.arxiv_2502_08349.isAdjointVariationalSol_planar_barkleyPsiF`,
  `Papers.arxiv_2502_08349.isAdjointVariationalSol_planar_barkleyPsiB`,
  `Papers.arxiv_2502_08349.not_isAdjointVariationalSol_barkleyPsiFLiteral3D_seven_tenths`,
  `Papers.arxiv_2502_08349.tendsto_barkleyLiteralEpsZeroBMinus_atTop`.

## Source correspondence

* Section 3.1, `(R5)`–`(R10)`, Eq. `\eqref{defphi}`: `barkleyFastPhi`, `barkleyPhi`,
  `contDiff_barkleyPhi`, `deriv_barkleyPhi`, `deriv_deriv_barkleyPhi`.
* Section 3.8, Eqs. `\eqref{Con1}`, `\eqref{Con2}`, `\eqref{gammafxi}`, `\eqref{la}`:
  `barkleyQfProfile`, `barkleyQbProfile`, `barkleySfProfile`, `barkleySbProfile`, `barkleyXf`,
  `barkleyXb`, `barkleyY1`, `barkleyY2`, `isHeteroclinicConnectionOn_barkleyXf`,
  `isHeteroclinicConnectionOn_barkleyXb`.
* Section 3.8, Lemma 3.12 (`\label{Lemma derivatives}`), Eqs. `\eqref{li0}`, `\eqref{limA1}`,
  `\eqref{lim0}`, and Appendix A, Eqs. `\eqref{li}`, `\eqref{limits194}`, `\eqref{lim100}`:
  `barkleySfProfile_eq_exp`, `deriv_barkleySfProfile_eq_exp`, `barkleySbProfile_eq_exp`,
  `deriv_barkleySbProfile_eq_exp`, `barkleyD0BMinus`, `barkleyD0FMinus`,
  `tendsto_barkleyD0BMinus_atTop`, `tendsto_barkleyD0FMinus_atTop`.
* Section 3.6, Eq. `\eqref{expressionpsifb}` and Theorem 3.11 (planar adjoint convergence):
  `barkleyPsiFLiteral3D`, `barkleyPsiBLiteral3D`, `tendsto_barkleyPsiFLiteral3D_atTop`,
  `tendsto_barkleyPsiBLiteral3D_atTop`.

## Formalization notes

* In Section 3.6, Eq. `\eqref{expressionpsifb}` (line 851 of `main.tex`), $\psi_f(\xi; r)$ is
  written in $\mathbb{R}^3$ with vanishing third coordinate; while its $(q, s)$ components solve
  the two-dimensional planar fast adjoint variational equation, in the full three-dimensional
  $\varepsilon = 0$ system the off-diagonal coupling $\partial_u \Phi = (s - q) / D$ gives a
  nonzero right-hand side for the third adjoint component at $\xi = 0$
  (`not_isAdjointVariationalSol_barkleyPsiFLiteral3D_seven_tenths`).
* In Section 3.8, Eq. `\eqref{li0}` (line 1007 of `main.tex`), the literal $\varepsilon = 0$
  expression $\exp((2 \lambda_3(X_2) - (\mu_0(r) + 2) / D_0(r)) \xi) d^0_{b^-}(\xi)$ converges to
  $0$ as $\xi \to +\infty$ (`tendsto_barkleyLiteralEpsZeroBMinus_atTop`), because $X_f(\xi)$
  approaches $Y_1(r)$ at rate $\lambda_1^0(Y_1) = -\alpha q_{f,+}(r)$ and the net exponent
  $\lambda_3^0(X_2) - \lambda_3^0(Y_1) < 0$ is strictly negative
  (`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2502_08349

open Filter Matrix Polynomial Set
open scoped Topology RealInnerProductSpace

/-! ### 1. Barkley Fast Kinetic Map and Logistic Wave Profile -/

/-- Barkley planar fast kinetic acceleration
$\Phi_r(q, s, u, D, \mu) = ((u + \mu) s - f(q, u; r)) / D$. -/
noncomputable def barkleyFastPhi (r q s u D μ : ℝ) : ℝ :=
  ((u + μ) * s - barkleyF q u r) / D

theorem barkleyFastPhi_def (r q s u D μ : ℝ) :
    barkleyFastPhi r q s u D μ = ((u + μ) * s - barkleyF q u r) / D := rfl

/-- `barkleyFastVecField` expressed via `barkleyFastPhi`. -/
theorem barkleyFastVecField_eq_barkleyFastPhi (D μ r : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    barkleyFastVecField D μ r X = !₂[X 1, barkleyFastPhi r (X 0) (X 1) (X 2) D μ, 0] := rfl

/-- `PaperLib.Dynamics.planarFastVecField` on `barkleyFastPhi r` agrees with
`barkleyFastLayerVecField`. -/
theorem planarFastVecField_barkleyFastPhi_eq (r u D μ : ℝ) :
    PaperLib.Dynamics.planarFastVecField (fun q s ↦ barkleyFastPhi r q s u D μ) =
      barkleyFastLayerVecField D μ r u := rfl

/-- Logistic traveling-wave profile $\phi(\chi) = (1 + \exp(-(\sqrt{2}/2)\chi))^{-1}$. -/
noncomputable def barkleyPhi (χ : ℝ) : ℝ :=
  (1 + Real.exp (-(Real.sqrt 2 / 2) * χ))⁻¹

theorem barkleyPhi_def (χ : ℝ) :
    barkleyPhi χ = (1 + Real.exp (-(Real.sqrt 2 / 2) * χ))⁻¹ := rfl

private lemma barkleyPhi_denom_pos (χ : ℝ) :
    0 < 1 + Real.exp (-(Real.sqrt 2 / 2) * χ) := by
  linarith [Real.exp_pos (-(Real.sqrt 2 / 2) * χ)]

/-- `barkleyPhi` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_barkleyPhi : ContDiff ℝ ⊤ barkleyPhi := by
  unfold barkleyPhi
  exact (contDiff_const.add ((contDiff_const.mul contDiff_id).exp)).inv
    fun χ ↦ (barkleyPhi_denom_pos χ).ne'

/-- `barkleyPhi` is strictly positive everywhere on $\mathbb{R}$. -/
theorem barkleyPhi_pos (χ : ℝ) : 0 < barkleyPhi χ :=
  inv_pos.mpr (barkleyPhi_denom_pos χ)

/-- `barkleyPhi` is strictly bounded above by $1$ everywhere on $\mathbb{R}$. -/
theorem barkleyPhi_lt_one (χ : ℝ) : barkleyPhi χ < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-(Real.sqrt 2 / 2) * χ)])

/-- Complementary identity $1 - \phi(\chi) = \exp(-(\sqrt{2}/2)\chi) \phi(\chi)$. -/
theorem one_sub_barkleyPhi (χ : ℝ) :
    1 - barkleyPhi χ = Real.exp (-(Real.sqrt 2 / 2) * χ) * barkleyPhi χ := by
  rw [barkleyPhi_def]
  have hd : 1 + Real.exp (-(Real.sqrt 2 / 2) * χ) ≠ 0 := (barkleyPhi_denom_pos χ).ne'
  field_simp [hd]; ring

/-- Reflection symmetry $\phi(-\chi) = 1 - \phi(\chi)$. -/
theorem barkleyPhi_neg (χ : ℝ) : barkleyPhi (-χ) = 1 - barkleyPhi χ := by
  rw [barkleyPhi_def, barkleyPhi_def]
  have hneg : -(Real.sqrt 2 / 2) * (-χ) = -(-(Real.sqrt 2 / 2) * χ) := by ring
  rw [hneg, Real.exp_neg]
  set E := Real.exp (-(Real.sqrt 2 / 2) * χ)
  have hE : 0 < E := Real.exp_pos _
  have h1E : 1 + E ≠ 0 := by linarith
  have h1Ei : 1 + E⁻¹ ≠ 0 := by positivity
  field_simp [hE.ne', h1E, h1Ei]; ring

/-- Pointwise derivative of `barkleyPhi`. -/
theorem hasDerivAt_barkleyPhi (χ : ℝ) :
    HasDerivAt barkleyPhi ((Real.sqrt 2 / 2) * barkleyPhi χ * (1 - barkleyPhi χ)) χ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -(Real.sqrt 2 / 2) * x) (-(Real.sqrt 2 / 2)) χ := by
    simpa using (hasDerivAt_id χ).const_mul (-(Real.sqrt 2 / 2))
  have hexp : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-(Real.sqrt 2 / 2) * x))
      (Real.exp (-(Real.sqrt 2 / 2) * χ) * (-(Real.sqrt 2 / 2))) χ := by
    simpa using hlin.exp.const_add (1 : ℝ)
  refine (hexp.inv (barkleyPhi_denom_pos χ).ne').congr_deriv ?_
  rw [one_sub_barkleyPhi, barkleyPhi_def]
  have hd : 1 + Real.exp (-(Real.sqrt 2 / 2) * χ) ≠ 0 := (barkleyPhi_denom_pos χ).ne'
  field_simp [hd]

/-- First-order logistic ODE $\phi'(\chi) = (\sqrt{2}/2) \phi(\chi) (1 - \phi(\chi))$. -/
theorem deriv_barkleyPhi (χ : ℝ) :
    deriv barkleyPhi χ = (Real.sqrt 2 / 2) * barkleyPhi χ * (1 - barkleyPhi χ) :=
  (hasDerivAt_barkleyPhi χ).deriv

/-- Explicit exponential formula for $\phi'(\chi)$. -/
theorem deriv_barkleyPhi_eq_exp (χ : ℝ) :
    deriv barkleyPhi χ =
      (Real.sqrt 2 / 2) * Real.exp (-(Real.sqrt 2 / 2) * χ) /
        (1 + Real.exp (-(Real.sqrt 2 / 2) * χ)) ^ 2 := by
  rw [deriv_barkleyPhi, one_sub_barkleyPhi, barkleyPhi_def]
  have hd : 1 + Real.exp (-(Real.sqrt 2 / 2) * χ) ≠ 0 := (barkleyPhi_denom_pos χ).ne'
  field_simp [hd]

/-- `deriv barkleyPhi` is strictly positive everywhere on $\mathbb{R}$. -/
theorem deriv_barkleyPhi_pos (χ : ℝ) : 0 < deriv barkleyPhi χ := by
  rw [deriv_barkleyPhi]
  have h1 : 0 < barkleyPhi χ := barkleyPhi_pos χ
  have h2 : 0 < 1 - barkleyPhi χ := sub_pos.mpr (barkleyPhi_lt_one χ)
  positivity

/-- Pointwise second derivative of `barkleyPhi`. -/
theorem hasDerivAt_deriv_barkleyPhi (χ : ℝ) :
    HasDerivAt (deriv barkleyPhi)
      ((1 / 2) * barkleyPhi χ * (1 - barkleyPhi χ) * (1 - 2 * barkleyPhi χ)) χ := by
  rw [funext deriv_barkleyPhi]
  have hp := hasDerivAt_barkleyPhi χ
  have hsub := (hasDerivAt_const χ (1 : ℝ)).fun_sub hp
  refine ((hp.const_mul (Real.sqrt 2 / 2)).fun_mul hsub).congr_deriv ?_
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * barkleyPhi χ * (1 - barkleyPhi χ) *
    (1 - 2 * barkleyPhi χ) * hs2

/-- Second-derivative identity
$\phi''(\chi) = \frac{1}{2} \phi(\chi) (1 - \phi(\chi)) (1 - 2 \phi(\chi))$. -/
theorem deriv_deriv_barkleyPhi (χ : ℝ) :
    deriv (deriv barkleyPhi) χ =
      (1 / 2) * barkleyPhi χ * (1 - barkleyPhi χ) * (1 - 2 * barkleyPhi χ) :=
  (hasDerivAt_deriv_barkleyPhi χ).deriv

/-- Explicit exponential formula for $\phi''(\chi)$. -/
theorem deriv_deriv_barkleyPhi_eq_exp (χ : ℝ) :
    deriv (deriv barkleyPhi) χ =
      (1 / 2) * Real.exp (-(Real.sqrt 2 / 2) * χ) *
        (Real.exp (-(Real.sqrt 2 / 2) * χ) - 1) /
        (1 + Real.exp (-(Real.sqrt 2 / 2) * χ)) ^ 3 := by
  rw [deriv_deriv_barkleyPhi, one_sub_barkleyPhi, barkleyPhi_def]
  have hd : 1 + Real.exp (-(Real.sqrt 2 / 2) * χ) ≠ 0 := (barkleyPhi_denom_pos χ).ne'
  field_simp [hd]; ring

/-- Left asymptotic limit $\lim_{\chi \to -\infty} \phi(\chi) = 0$. -/
theorem tendsto_barkleyPhi_atBot : Tendsto barkleyPhi atBot (𝓝 0) := by
  have hpos : 0 < Real.sqrt 2 / 2 := by positivity
  have hlin : Tendsto (fun χ : ℝ ↦ -(Real.sqrt 2 / 2) * χ) atBot atTop :=
    (Tendsto.const_mul_atTop hpos tendsto_neg_atBot_atTop).congr fun χ ↦ by ring
  exact tendsto_inv_atTop_zero.comp
    (tendsto_const_nhds.add_atTop (Real.tendsto_exp_atTop.comp hlin))

/-- Right asymptotic limit $\lim_{\chi \to +\infty} \phi(\chi) = 1$. -/
theorem tendsto_barkleyPhi_atTop : Tendsto barkleyPhi atTop (𝓝 1) := by
  have hcongr : barkleyPhi = fun χ ↦ 1 - barkleyPhi (-χ) := funext fun χ ↦ by
    rw [barkleyPhi_neg, sub_sub_cancel]
  rw [hcongr]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_barkleyPhi_atBot.comp tendsto_neg_atTop_atBot)

/-- Left asymptotic limit $\lim_{\chi \to -\infty} \phi'(\chi) = 0$. -/
theorem tendsto_deriv_barkleyPhi_atBot : Tendsto (deriv barkleyPhi) atBot (𝓝 0) := by
  rw [funext deriv_barkleyPhi]
  simpa using ((tendsto_const_nhds (x := Real.sqrt 2 / 2)).mul tendsto_barkleyPhi_atBot).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_barkleyPhi_atBot)

/-- Right asymptotic limit $\lim_{\chi \to +\infty} \phi'(\chi) = 0$. -/
theorem tendsto_deriv_barkleyPhi_atTop : Tendsto (deriv barkleyPhi) atTop (𝓝 0) := by
  rw [funext deriv_barkleyPhi]
  simpa using ((tendsto_const_nhds (x := Real.sqrt 2 / 2)).mul tendsto_barkleyPhi_atTop).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_barkleyPhi_atTop)

/-! ### 2. Singular Fast Front and Fast Back Profiles and Heteroclinic Connections -/

/-- Singular fast-front $q$-profile
$q_f(\xi; r, D) = q_{f,+}(r) \phi\big(q_{f,+}(r) \sqrt{(r + 1/10) / D}\, \xi\big)$. -/
noncomputable def barkleyQfProfile (r D ξ : ℝ) : ℝ :=
  barkleyQfPlus r * barkleyPhi (barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ)

theorem barkleyQfProfile_def (r D ξ : ℝ) :
    barkleyQfProfile r D ξ =
      barkleyQfPlus r * barkleyPhi (barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ) := rfl

/-- Singular fast-back $q$-profile
$q_b(\xi; r, D) = q_{b,+}(r) \phi\big(-q_{b,+}(r) \sqrt{(r + 1/10) / D}\, \xi\big)$. -/
noncomputable def barkleyQbProfile (r D ξ : ℝ) : ℝ :=
  barkleyQbPlus r * barkleyPhi (-barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ)

theorem barkleyQbProfile_def (r D ξ : ℝ) :
    barkleyQbProfile r D ξ =
      barkleyQbPlus r * barkleyPhi (-barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ) := rfl

/-- Singular fast-front slope profile $s_f(\xi; r, D) = \dot{q}_f(\xi; r, D)$. -/
noncomputable def barkleySfProfile (r D ξ : ℝ) : ℝ :=
  deriv (barkleyQfProfile r D) ξ

theorem barkleySfProfile_def (r D ξ : ℝ) :
    barkleySfProfile r D ξ = deriv (barkleyQfProfile r D) ξ := rfl

/-- Singular fast-back slope profile $s_b(\xi; r, D) = \dot{q}_b(\xi; r, D)$. -/
noncomputable def barkleySbProfile (r D ξ : ℝ) : ℝ :=
  deriv (barkleyQbProfile r D) ξ

theorem barkleySbProfile_def (r D ξ : ℝ) :
    barkleySbProfile r D ξ = deriv (barkleyQbProfile r D) ξ := rfl

/-- Three-dimensional singular fast-front curve $X_f(\xi) = (q_f(\xi), s_f(\xi), 2)$. -/
noncomputable def barkleyXf (r D ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[barkleyQfProfile r D ξ, barkleySfProfile r D ξ, 2]

theorem barkleyXf_def (r D ξ : ℝ) :
    barkleyXf r D ξ = !₂[barkleyQfProfile r D ξ, barkleySfProfile r D ξ, 2] := rfl

@[simp, grind =] theorem barkleyXf_zero (r D ξ : ℝ) :
    barkleyXf r D ξ 0 = barkleyQfProfile r D ξ := rfl
@[simp, grind =] theorem barkleyXf_one (r D ξ : ℝ) :
    barkleyXf r D ξ 1 = barkleySfProfile r D ξ := rfl
@[simp, grind =] theorem barkleyXf_two (r D ξ : ℝ) :
    barkleyXf r D ξ 2 = 2 := rfl

/-- Three-dimensional singular fast-back curve $X_b(\xi) = (q_b(\xi), s_b(\xi), u_b(r))$. -/
noncomputable def barkleyXb (r D ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[barkleyQbProfile r D ξ, barkleySbProfile r D ξ, barkleyUb r]

theorem barkleyXb_def (r D ξ : ℝ) :
    barkleyXb r D ξ = !₂[barkleyQbProfile r D ξ, barkleySbProfile r D ξ, barkleyUb r] := rfl

@[simp, grind =] theorem barkleyXb_zero (r D ξ : ℝ) :
    barkleyXb r D ξ 0 = barkleyQbProfile r D ξ := rfl
@[simp, grind =] theorem barkleyXb_one (r D ξ : ℝ) :
    barkleyXb r D ξ 1 = barkleySbProfile r D ξ := rfl
@[simp, grind =] theorem barkleyXb_two (r D ξ : ℝ) :
    barkleyXb r D ξ 2 = barkleyUb r := rfl

/-- Upper-layer fast corner saddle equilibrium $Y_1(r) = (q_{f,+}(r), 0, 2)$. -/
noncomputable def barkleyY1 (r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[barkleyQfPlus r, 0, 2]

theorem barkleyY1_def (r : ℝ) : barkleyY1 r = !₂[barkleyQfPlus r, 0, 2] := rfl

@[simp, grind =] theorem barkleyY1_zero (r : ℝ) : barkleyY1 r 0 = barkleyQfPlus r := rfl
@[simp, grind =] theorem barkleyY1_one (r : ℝ) : barkleyY1 r 1 = 0 := rfl
@[simp, grind =] theorem barkleyY1_two (r : ℝ) : barkleyY1 r 2 = 2 := rfl

/-- Lower-layer fast corner saddle equilibrium $Y_2(r) = (0, 0, u_b(r))$. -/
noncomputable def barkleyY2 (r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, barkleyUb r]

theorem barkleyY2_def (r : ℝ) : barkleyY2 r = !₂[0, 0, barkleyUb r] := rfl

@[simp, grind =] theorem barkleyY2_zero (r : ℝ) : barkleyY2 r 0 = 0 := rfl
@[simp, grind =] theorem barkleyY2_one (r : ℝ) : barkleyY2 r 1 = 0 := rfl
@[simp, grind =] theorem barkleyY2_two (r : ℝ) : barkleyY2 r 2 = barkleyUb r := rfl

/-- `barkleyQfProfile r D` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_barkleyQfProfile (r D : ℝ) : ContDiff ℝ ⊤ (barkleyQfProfile r D) := by
  unfold barkleyQfProfile
  exact contDiff_const.mul (contDiff_barkleyPhi.comp (contDiff_const.mul contDiff_id))

/-- `barkleyQbProfile r D` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_barkleyQbProfile (r D : ℝ) : ContDiff ℝ ⊤ (barkleyQbProfile r D) := by
  unfold barkleyQbProfile
  exact contDiff_const.mul (contDiff_barkleyPhi.comp (contDiff_const.mul contDiff_id))

/-- `barkleySfProfile r D` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_barkleySfProfile (r D : ℝ) : ContDiff ℝ ⊤ (barkleySfProfile r D) :=
  (contDiff_barkleyQfProfile r D).deriv'

/-- `barkleySbProfile r D` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_barkleySbProfile (r D : ℝ) : ContDiff ℝ ⊤ (barkleySbProfile r D) :=
  (contDiff_barkleyQbProfile r D).deriv'

private lemma hasDerivAt_scaledPhi (A ω ξ : ℝ) :
    HasDerivAt (fun t ↦ A * barkleyPhi (ω * t)) (A * ω * deriv barkleyPhi (ω * ξ)) ξ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω ξ := by
    simpa using (hasDerivAt_id ξ).const_mul ω
  have hcomp : HasDerivAt (fun t : ℝ ↦ barkleyPhi (ω * t)) (deriv barkleyPhi (ω * ξ) * ω) ξ :=
    (hasDerivAt_barkleyPhi (ω * ξ)).scomp ξ hlin |>.congr_deriv (by rw [deriv_barkleyPhi]; ring)
  exact (hcomp.const_mul A).congr_deriv (by ring)

private lemma deriv_deriv_scaledPhi (A ω ξ : ℝ) :
    deriv (deriv fun t ↦ A * barkleyPhi (ω * t)) ξ =
      A * ω ^ 2 * deriv (deriv barkleyPhi) (ω * ξ) := by
  have hd1 : (deriv fun t ↦ A * barkleyPhi (ω * t)) = fun t ↦ A * ω * deriv barkleyPhi (ω * t) :=
    funext fun t ↦ (hasDerivAt_scaledPhi A ω t).deriv
  have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω ξ := by
    simpa using (hasDerivAt_id ξ).const_mul ω
  have hcomp : HasDerivAt (fun t : ℝ ↦ deriv barkleyPhi (ω * t))
      (deriv (deriv barkleyPhi) (ω * ξ) * ω) ξ :=
    (hasDerivAt_deriv_barkleyPhi (ω * ξ)).scomp ξ hlin |>.congr_deriv
      (by rw [deriv_deriv_barkleyPhi]; ring)
  rw [hd1, (hcomp.const_mul (A * ω)).deriv]; ring

/-- First-order logistic ODE satisfied by `barkleyQfProfile`. -/
theorem barkleySfProfile_eq_logistic (r D ξ : ℝ) :
    barkleySfProfile r D ξ =
      (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D) *
        barkleyQfProfile r D ξ * (barkleyQfPlus r - barkleyQfProfile r D ξ) := by
  rw [barkleySfProfile_def, barkleyQfProfile_def]
  change deriv (fun t ↦ barkleyQfPlus r *
      barkleyPhi ((barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D)) * t)) ξ = _
  rw [(hasDerivAt_scaledPhi _ _ ξ).deriv, deriv_barkleyPhi]; ring

/-- First-order logistic ODE satisfied by `barkleyQbProfile`. -/
theorem barkleySbProfile_eq_logistic (r D ξ : ℝ) :
    barkleySbProfile r D ξ =
      -(Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D) *
        barkleyQbProfile r D ξ * (barkleyQbPlus r - barkleyQbProfile r D ξ) := by
  rw [barkleySbProfile_def, barkleyQbProfile_def]
  change deriv (fun t ↦ barkleyQbPlus r *
      barkleyPhi ((-barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D)) * t)) ξ = _
  rw [(hasDerivAt_scaledPhi _ _ ξ).deriv, deriv_barkleyPhi]; ring

/-- Second-order autonomous identity for `barkleyQfProfile`. -/
theorem deriv_barkleySfProfile_eq_poly (r D ξ : ℝ) :
    deriv (barkleySfProfile r D) ξ =
      (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D) *
        barkleySfProfile r D ξ * (barkleyQfPlus r - 2 * barkleyQfProfile r D ξ) := by
  have hqf : HasDerivAt (barkleyQfProfile r D) (barkleySfProfile r D ξ) ξ := by
    rw [barkleySfProfile_def]
    exact ((contDiff_barkleyQfProfile r D).differentiable (by simp) ξ).hasDerivAt
  have hsub := (hasDerivAt_const ξ (barkleyQfPlus r)).fun_sub hqf
  have hmul := (hqf.const_mul ((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D))).fun_mul hsub
  rw [(hmul.congr_of_eventuallyEq (Eventually.of_forall (barkleySfProfile_eq_logistic r D))).deriv]
  ring

/-- Second-order autonomous identity for `barkleyQbProfile`. -/
theorem deriv_barkleySbProfile_eq_poly (r D ξ : ℝ) :
    deriv (barkleySbProfile r D) ξ =
      -(Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D) *
        barkleySbProfile r D ξ * (barkleyQbPlus r - 2 * barkleyQbProfile r D ξ) := by
  have hqb : HasDerivAt (barkleyQbProfile r D) (barkleySbProfile r D ξ) ξ := by
    rw [barkleySbProfile_def]
    exact ((contDiff_barkleyQbProfile r D).differentiable (by simp) ξ).hasDerivAt
  have hsub := (hasDerivAt_const ξ (barkleyQbPlus r)).fun_sub hqb
  have hmul := (hqb.const_mul (-(Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D))).fun_mul hsub
  rw [(hmul.congr_of_eventuallyEq (Eventually.of_forall (barkleySbProfile_eq_logistic r D))).deriv]
  ring

/-- For $r > 2/3$ and $D > 0$, `barkleyQfProfile r D` is strictly increasing ($\dot{q}_f > 0$). -/
theorem deriv_barkleyQfProfile_pos {r D : ℝ} (hr : 2 / 3 < r) (hD : 0 < D) (ξ : ℝ) :
    0 < deriv (barkleyQfProfile r D) ξ := by
  have hd := (hasDerivAt_scaledPhi (barkleyQfPlus r)
    (barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D)) ξ).deriv
  change deriv (barkleyQfProfile r D) ξ = _ at hd; rw [hd]
  have hqf : 0 < barkleyQfPlus r :=
    by linarith [(barkleyQbPlus_bounds hr).1, (barkleyQbPlus_bounds hr).2.1]
  have hrad : 0 < Real.sqrt ((r + 1 / 10) / D) := Real.sqrt_pos.mpr (div_pos (by linarith) hD)
  exact mul_pos (mul_pos hqf (mul_pos hqf hrad)) (deriv_barkleyPhi_pos _)

/-- For $r > 2/3$ and $D > 0$, `barkleyQbProfile r D` is strictly decreasing ($\dot{q}_b < 0$). -/
theorem deriv_barkleyQbProfile_neg {r D : ℝ} (hr : 2 / 3 < r) (hD : 0 < D) (ξ : ℝ) :
    deriv (barkleyQbProfile r D) ξ < 0 := by
  have hd := (hasDerivAt_scaledPhi (barkleyQbPlus r)
    (-barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D)) ξ).deriv
  change deriv (barkleyQbProfile r D) ξ = _ at hd; rw [hd]
  have hqb : 0 < barkleyQbPlus r := by linarith [(barkleyQbPlus_bounds hr).1]
  have hrad : 0 < Real.sqrt ((r + 1 / 10) / D) := Real.sqrt_pos.mpr (div_pos (by linarith) hD)
  have hneg : barkleyQbPlus r * (-barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D)) < 0 := by
    nlinarith [mul_pos (sq_pos_of_pos hqb) hrad]
  exact mul_neg_of_neg_of_pos hneg (deriv_barkleyPhi_pos _)

private lemma barkleyF_two_factored {r : ℝ} (hr : 2 / 3 < r) (q : ℝ) :
    barkleyF q 2 r = (r + 1 / 10) * q * (barkleyQfPlus r - q) * (q - barkleyQfMinus r) := by
  have h1 : barkleyQfPlus r - q = 1 - q + Real.sqrt (r / (r + 1 / 10)) := by
    rw [barkleyQfPlus_def]; ring
  have h2 : q - barkleyQfMinus r = q - 1 + Real.sqrt (r / (r + 1 / 10)) := by
    rw [barkleyQfMinus_def]; ring
  have hprod : (barkleyQfPlus r - q) * (q - barkleyQfMinus r) =
      r / (r + 1 / 10) - (q - 1) ^ 2 := by
    rw [h1, h2]
    calc (1 - q + Real.sqrt (r / (r + 1 / 10))) * (q - 1 + Real.sqrt (r / (r + 1 / 10)))
        = Real.sqrt (r / (r + 1 / 10)) ^ 2 - (q - 1) ^ 2 := by ring
      _ = r / (r + 1 / 10) - (q - 1) ^ 2 := by
          rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
  rw [mul_assoc ((r + 1 / 10) * q), hprod, barkleyF_def]
  have hr10 : r + 1 / 10 ≠ 0 := by linarith
  field_simp [hr10]; ring

private lemma barkleyF_ub_factored {r : ℝ} (hr : 2 / 3 < r) (q : ℝ) :
    barkleyF q (barkleyUb r) r =
      (r + 1 / 10) * q * (barkleyQbPlus r - q) * (q - barkleyQbMinus r) := by
  have hpos := barkleyUb_shift_pos hr
  have h1 : barkleyQbPlus r - q = 1 - q + Real.sqrt ((r + barkleyUb r - 2) / (r + 1 / 10)) := by
    rw [barkleyQbPlus_def]; ring
  have h2 : q - barkleyQbMinus r = q - 1 + Real.sqrt ((r + barkleyUb r - 2) / (r + 1 / 10)) := by
    rw [barkleyQbMinus_def]; ring
  have hprod : (barkleyQbPlus r - q) * (q - barkleyQbMinus r) =
      (r + barkleyUb r - 2) / (r + 1 / 10) - (q - 1) ^ 2 := by
    rw [h1, h2]
    calc (1 - q + Real.sqrt ((r + barkleyUb r - 2) / (r + 1 / 10))) *
          (q - 1 + Real.sqrt ((r + barkleyUb r - 2) / (r + 1 / 10)))
        = Real.sqrt ((r + barkleyUb r - 2) / (r + 1 / 10)) ^ 2 - (q - 1) ^ 2 := by ring
      _ = (r + barkleyUb r - 2) / (r + 1 / 10) - (q - 1) ^ 2 := by
          rw [Real.sq_sqrt (div_nonneg hpos.le (by linarith))]
  rw [mul_assoc ((r + 1 / 10) * q), hprod, barkleyF_def]
  have hr10 : r + 1 / 10 ≠ 0 := by linarith
  field_simp [hr10]

private lemma sqrt_two_mul_D_mul_r10 {r D : ℝ} (hr : 2 / 3 < r) (hD : 0 < D) :
    (1 / 2) * Real.sqrt (2 * D * (r + 1 / 10)) =
      D * ((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D)) := by
  have hr10 : 0 < r + 1 / 10 := by linarith
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2) * Real.sqrt (2 * D * (r + 1 / 10))),
    ← Real.sqrt_sq (by positivity : 0 ≤ D * ((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D)))]
  congr 1
  have h1 : Real.sqrt (2 * D * (r + 1 / 10)) ^ 2 = 2 * D * (r + 1 / 10) :=
    Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt ((r + 1 / 10) / D) ^ 2 = (r + 1 / 10) / D :=
    Real.sq_sqrt (div_nonneg hr10.le hD.le)
  calc ((1 / 2) * Real.sqrt (2 * D * (r + 1 / 10))) ^ 2
      = (1 / 4) * Real.sqrt (2 * D * (r + 1 / 10)) ^ 2 := by ring
    _ = (D ^ 2 / 4) * 2 * ((r + 1 / 10) / D) := by rw [h1]; field_simp [hD.ne']
    _ = (D ^ 2 / 4) * Real.sqrt 2 ^ 2 * Real.sqrt ((r + 1 / 10) / D) ^ 2 := by rw [h2, h3]
    _ = (D * ((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D))) ^ 2 := by ring

private lemma two_mul_D_mul_alpha_sq {r D : ℝ} (hr : 2 / 3 < r) (hD : 0 < D) :
    2 * D * ((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D)) ^ 2 = r + 1 / 10 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrad : Real.sqrt ((r + 1 / 10) / D) ^ 2 = (r + 1 / 10) / D :=
    Real.sq_sqrt (div_nonneg (by linarith) hD.le)
  calc 2 * D * ((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D)) ^ 2
      = (D / 2) * Real.sqrt 2 ^ 2 * Real.sqrt ((r + 1 / 10) / D) ^ 2 := by ring
    _ = D * ((r + 1 / 10) / D) := by rw [h2, hrad]; ring
    _ = r + 1 / 10 := mul_div_cancel₀ _ hD.ne'

/-- Exact second-order fast ODE for `barkleyQfProfile r (barkleyD0 r)` at $(D_0(r), \mu_0(r))$. -/
theorem deriv_deriv_barkleyQfProfile_eq_barkleyFastPhi {r : ℝ} (hr : 2 / 3 < r) (ξ : ℝ) :
    deriv (deriv (barkleyQfProfile r (barkleyD0 r))) ξ =
      barkleyFastPhi r (barkleyQfProfile r (barkleyD0 r) ξ)
        (deriv (barkleyQfProfile r (barkleyD0 r)) ξ) 2 (barkleyD0 r) (barkleyMu0 r) := by
  set D₀ := barkleyD0 r
  have hD₀ : 0 < D₀ := (barkleyD0_pos hr).2
  set α := (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D₀)
  have hα_sq : r + 1 / 10 = 2 * D₀ * α ^ 2 := (two_mul_D_mul_alpha_sq hr hD₀).symm
  have hmatch : 2 + barkleyMu0 r = D₀ * α * (barkleyQfPlus r - 2 * barkleyQfMinus r) := by
    have hm := (barkleyMu0_matching_identities hr).1
    rw [sqrt_two_mul_D_mul_r10 hr hD₀] at hm
    dsimp [D₀, α] at hm ⊢; linarith
  have hsf : barkleySfProfile r D₀ ξ =
      α * barkleyQfProfile r D₀ ξ * (barkleyQfPlus r - barkleyQfProfile r D₀ ξ) :=
    barkleySfProfile_eq_logistic r D₀ ξ
  have hdsf : deriv (barkleySfProfile r D₀) ξ =
      α * barkleySfProfile r D₀ ξ * (barkleyQfPlus r - 2 * barkleyQfProfile r D₀ ξ) :=
    deriv_barkleySfProfile_eq_poly r D₀ ξ
  have hf_eq : barkleyF (barkleyQfProfile r D₀ ξ) 2 r =
      2 * D₀ * α ^ 2 * barkleyQfProfile r D₀ ξ *
        (barkleyQfPlus r - barkleyQfProfile r D₀ ξ) *
        (barkleyQfProfile r D₀ ξ - barkleyQfMinus r) := by
    rw [barkleyF_two_factored hr, hα_sq]
  change deriv (barkleySfProfile r D₀) ξ =
    barkleyFastPhi r (barkleyQfProfile r D₀ ξ) (barkleySfProfile r D₀ ξ) 2 D₀ (barkleyMu0 r)
  rw [hdsf, barkleyFastPhi_def, hmatch, hf_eq, hsf]
  field_simp [hD₀.ne']; ring

/-- Exact second-order fast ODE for `barkleyQbProfile r (barkleyD0 r)` at $(D_0(r), \mu_0(r))$. -/
theorem deriv_deriv_barkleyQbProfile_eq_barkleyFastPhi {r : ℝ} (hr : 2 / 3 < r) (ξ : ℝ) :
    deriv (deriv (barkleyQbProfile r (barkleyD0 r))) ξ =
      barkleyFastPhi r (barkleyQbProfile r (barkleyD0 r) ξ)
        (deriv (barkleyQbProfile r (barkleyD0 r)) ξ)
        (barkleyUb r) (barkleyD0 r) (barkleyMu0 r) := by
  set D₀ := barkleyD0 r
  have hD₀ : 0 < D₀ := (barkleyD0_pos hr).2
  set α := (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D₀)
  have hα_sq : r + 1 / 10 = 2 * D₀ * α ^ 2 := (two_mul_D_mul_alpha_sq hr hD₀).symm
  have hmatch : barkleyUb r + barkleyMu0 r =
      -(D₀ * α) * (barkleyQbPlus r - 2 * barkleyQbMinus r) := by
    have hm := (barkleyMu0_matching_identities hr).2
    have hs := sqrt_two_mul_D_mul_r10 hr hD₀
    dsimp [D₀, α] at hm hs ⊢
    linarith [congrArg (· * (barkleyQbPlus r - 2 * barkleyQbMinus r)) hs]
  have hsb : barkleySbProfile r D₀ ξ =
      -α * barkleyQbProfile r D₀ ξ * (barkleyQbPlus r - barkleyQbProfile r D₀ ξ) := by
    rw [barkleySbProfile_eq_logistic]; dsimp [α]; ring
  have hdsb : deriv (barkleySbProfile r D₀) ξ =
      -α * barkleySbProfile r D₀ ξ * (barkleyQbPlus r - 2 * barkleyQbProfile r D₀ ξ) := by
    rw [deriv_barkleySbProfile_eq_poly]; dsimp [α]; ring
  have hf_eq : barkleyF (barkleyQbProfile r D₀ ξ) (barkleyUb r) r =
      2 * D₀ * α ^ 2 * barkleyQbProfile r D₀ ξ *
        (barkleyQbPlus r - barkleyQbProfile r D₀ ξ) *
        (barkleyQbProfile r D₀ ξ - barkleyQbMinus r) := by
    rw [barkleyF_ub_factored hr, hα_sq]
  change deriv (barkleySbProfile r D₀) ξ =
    barkleyFastPhi r (barkleyQbProfile r D₀ ξ) (barkleySbProfile r D₀ ξ)
      (barkleyUb r) D₀ (barkleyMu0 r)
  rw [hdsb, barkleyFastPhi_def, hmatch, hf_eq, hsb]
  field_simp [hD₀.ne']; ring

/-- Asymptotic endpoint limits of `barkleyQfProfile r D` and `barkleySfProfile r D` for $r > 2/3$
and $D > 0$. -/
theorem tendsto_barkleyQfProfile {r D : ℝ} (hr : 2 / 3 < r) (hD : 0 < D) :
    Tendsto (barkleyQfProfile r D) atBot (𝓝 0) ∧
    Tendsto (barkleySfProfile r D) atBot (𝓝 0) ∧
    Tendsto (barkleyQfProfile r D) atTop (𝓝 (barkleyQfPlus r)) ∧
    Tendsto (barkleySfProfile r D) atTop (𝓝 0) := by
  set ω := barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D)
  have hqf : 1 < barkleyQfPlus r :=
    lt_trans (barkleyQbPlus_bounds hr).1 (barkleyQbPlus_bounds hr).2.1
  have hω : 0 < ω := mul_pos (by linarith) (Real.sqrt_pos.mpr (div_pos (by linarith) hD))
  have hq_bot : Tendsto (barkleyQfProfile r D) atBot (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := barkleyQfPlus r)).mul
      (tendsto_barkleyPhi_atBot.comp (Tendsto.const_mul_atBot hω tendsto_id))
    rw [mul_zero] at ht; exact ht
  have hq_top : Tendsto (barkleyQfProfile r D) atTop (𝓝 (barkleyQfPlus r)) := by
    have ht := (tendsto_const_nhds (x := barkleyQfPlus r)).mul
      (tendsto_barkleyPhi_atTop.comp (Tendsto.const_mul_atTop hω tendsto_id))
    rw [mul_one] at ht; exact ht
  have hs_eq := funext (barkleySfProfile_eq_logistic r D)
  refine ⟨hq_bot, ?_, hq_top, ?_⟩
  · rw [hs_eq]
    simpa using ((tendsto_const_nhds
      (x := (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D))).mul hq_bot).mul
      ((tendsto_const_nhds (x := barkleyQfPlus r)).sub hq_bot)
  · rw [hs_eq]
    simpa using ((tendsto_const_nhds
      (x := (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D))).mul hq_top).mul
      ((tendsto_const_nhds (x := barkleyQfPlus r)).sub hq_top)

/-- Asymptotic endpoint limits of `barkleyQbProfile r D` and `barkleySbProfile r D` for $r > 2/3$
and $D > 0$. -/
theorem tendsto_barkleyQbProfile {r D : ℝ} (hr : 2 / 3 < r) (hD : 0 < D) :
    Tendsto (barkleyQbProfile r D) atBot (𝓝 (barkleyQbPlus r)) ∧
    Tendsto (barkleySbProfile r D) atBot (𝓝 0) ∧
    Tendsto (barkleyQbProfile r D) atTop (𝓝 0) ∧
    Tendsto (barkleySbProfile r D) atTop (𝓝 0) := by
  set ω := barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D)
  have hqb : 1 < barkleyQbPlus r := (barkleyQbPlus_bounds hr).1
  have hω : 0 < ω := mul_pos (by linarith) (Real.sqrt_pos.mpr (div_pos (by linarith) hD))
  have hlin_bot : Tendsto (fun ξ : ℝ ↦ -barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ)
      atBot atTop :=
    (Tendsto.const_mul_atTop hω tendsto_neg_atBot_atTop).congr fun ξ ↦ by dsimp [ω]; ring
  have hlin_top : Tendsto (fun ξ : ℝ ↦ -barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ)
      atTop atBot :=
    (Tendsto.const_mul_atBot hω tendsto_neg_atTop_atBot).congr fun ξ ↦ by dsimp [ω]; ring
  have hq_bot : Tendsto (barkleyQbProfile r D) atBot (𝓝 (barkleyQbPlus r)) := by
    have ht := (tendsto_const_nhds (x := barkleyQbPlus r)).mul
      (tendsto_barkleyPhi_atTop.comp hlin_bot)
    rw [mul_one] at ht; exact ht
  have hq_top : Tendsto (barkleyQbProfile r D) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := barkleyQbPlus r)).mul
      (tendsto_barkleyPhi_atBot.comp hlin_top)
    rw [mul_zero] at ht; exact ht
  have hs_eq := funext (barkleySbProfile_eq_logistic r D)
  refine ⟨hq_bot, ?_, hq_top, ?_⟩
  · rw [hs_eq]
    simpa using ((tendsto_const_nhds
      (x := -(Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D))).mul hq_bot).mul
      ((tendsto_const_nhds (x := barkleyQbPlus r)).sub hq_bot)
  · rw [hs_eq]
    simpa using ((tendsto_const_nhds
      (x := -(Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D))).mul hq_top).mul
      ((tendsto_const_nhds (x := barkleyQbPlus r)).sub hq_top)

private lemma hasDerivAt_toLp {n : ℕ} {g : ℝ → Fin n → ℝ} {g' : Fin n → ℝ} {ξ : ℝ}
    (h : ∀ i, HasDerivAt (fun t ↦ g t i) (g' i) ξ) :
    HasDerivAt (fun t ↦ (WithLp.toLp 2 (g t) : EuclideanSpace ℝ (Fin n)))
      (WithLp.toLp 2 g') ξ := by
  have hpi : HasFDerivAt g
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (g' i)) ξ :=
    hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt
  refine ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp ξ hpi)
    |>.hasDerivAt.congr_deriv ?_
  ext i; simp

private lemma tendsto_toLp {n : ℕ} {l : Filter ℝ} {g : ℝ → Fin n → ℝ} {a : Fin n → ℝ}
    (h : ∀ i, Tendsto (fun ξ ↦ g ξ i) l (𝓝 (a i))) :
    Tendsto (fun ξ ↦ (WithLp.toLp 2 (g ξ) : EuclideanSpace ℝ (Fin n))) l
      (𝓝 (WithLp.toLp 2 a)) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.tendsto a).comp (tendsto_pi_nhds.mpr h)

/-- **Singular fast-front heteroclinic connection in $\mathbb{R}^3$.** For $r > 2/3$,
`barkleyXf r (barkleyD0 r)` is a heteroclinic connection of
`barkleyFastVecField (barkleyD0 r) (barkleyMu0 r) r` from `barkleyX1` to `barkleyY1 r`. -/
theorem isHeteroclinicConnectionOn_barkleyXf {r : ℝ} (hr : 2 / 3 < r) :
    Dynamics.IsHeteroclinicConnectionOn
      (barkleyFastVecField (barkleyD0 r) (barkleyMu0 r) r) Set.univ
      barkleyX1 (barkleyY1 r) (barkleyXf r (barkleyD0 r)) := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  have hqf_gt : 1 < barkleyQfPlus r :=
    lt_trans (barkleyQbPlus_bounds hr).1 (barkleyQbPlus_bounds hr).2.1
  obtain ⟨hq_bot, hs_bot, hq_top, hs_top⟩ := tendsto_barkleyQfProfile hr hD₀
  refine ⟨trivial, trivial, ?_, ⟨fun _ ↦ trivial, fun ξ ↦ ?_⟩,
    tendsto_toLp fun i ↦ by fin_cases i; exacts [hq_bot, hs_bot, tendsto_const_nhds],
    tendsto_toLp fun i ↦ by fin_cases i; exacts [hq_top, hs_top, tendsto_const_nhds]⟩
  · intro heq; have := congrArg (· 0) heq; simp only [barkleyX1_zero, barkleyY1_zero] at this
    linarith
  · refine hasDerivAt_toLp fun i ↦ ?_
    fin_cases i <;> dsimp [barkleyXf]
    · rw [barkleySfProfile_def]
      exact ((contDiff_barkleyQfProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt
    · have hd := ((contDiff_barkleySfProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt
      rwa [show deriv (barkleySfProfile r (barkleyD0 r)) ξ =
        deriv (deriv (barkleyQfProfile r (barkleyD0 r))) ξ from rfl,
        deriv_deriv_barkleyQfProfile_eq_barkleyFastPhi hr ξ, ← barkleySfProfile_def] at hd
    · exact hasDerivAt_const ξ (2 : ℝ)

/-- **Singular fast-back heteroclinic connection in $\mathbb{R}^3$.** For $r > 2/3$,
`barkleyXb r (barkleyD0 r)` is a heteroclinic connection of
`barkleyFastVecField (barkleyD0 r) (barkleyMu0 r) r` from `barkleyX2 r` to `barkleyY2 r`. -/
theorem isHeteroclinicConnectionOn_barkleyXb {r : ℝ} (hr : 2 / 3 < r) :
    Dynamics.IsHeteroclinicConnectionOn
      (barkleyFastVecField (barkleyD0 r) (barkleyMu0 r) r) Set.univ
      (barkleyX2 r) (barkleyY2 r) (barkleyXb r (barkleyD0 r)) := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  have hqb_gt : 1 < barkleyQbPlus r := (barkleyQbPlus_bounds hr).1
  obtain ⟨hq_bot, hs_bot, hq_top, hs_top⟩ := tendsto_barkleyQbProfile hr hD₀
  refine ⟨trivial, trivial, ?_, ⟨fun _ ↦ trivial, fun ξ ↦ ?_⟩,
    tendsto_toLp fun i ↦ by fin_cases i; exacts [hq_bot, hs_bot, tendsto_const_nhds],
    tendsto_toLp fun i ↦ by fin_cases i; exacts [hq_top, hs_top, tendsto_const_nhds]⟩
  · intro heq; have := congrArg (· 0) heq; simp only [barkleyX2_zero, barkleyY2_zero] at this
    linarith
  · refine hasDerivAt_toLp fun i ↦ ?_
    fin_cases i <;> dsimp [barkleyXb]
    · rw [barkleySbProfile_def]
      exact ((contDiff_barkleyQbProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt
    · have hd := ((contDiff_barkleySbProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt
      rwa [show deriv (barkleySbProfile r (barkleyD0 r)) ξ =
        deriv (deriv (barkleyQbProfile r (barkleyD0 r))) ξ from rfl,
        deriv_deriv_barkleyQbProfile_eq_barkleyFastPhi hr ξ, ← barkleySbProfile_def] at hd
    · exact hasDerivAt_const ξ (barkleyUb r)

/-- **Planar fast-front heteroclinic connection in $\mathbb{R}^2$.** -/
theorem isHeteroclinicConnectionOn_planar_barkleyQfProfile {r : ℝ} (hr : 2 / 3 < r) :
    Dynamics.IsHeteroclinicConnectionOn
      (PaperLib.Dynamics.planarFastVecField
        (fun q s ↦ barkleyFastPhi r q s 2 (barkleyD0 r) (barkleyMu0 r))) Set.univ
      !₂[0, 0] !₂[barkleyQfPlus r, 0]
      (PaperLib.Dynamics.planarPhaseCurve (barkleyQfProfile r (barkleyD0 r))) := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  have hqf_gt : 1 < barkleyQfPlus r :=
    lt_trans (barkleyQbPlus_bounds hr).1 (barkleyQbPlus_bounds hr).2.1
  obtain ⟨hq_bot, hs_bot, hq_top, hs_top⟩ := tendsto_barkleyQfProfile hr hD₀
  refine ⟨trivial, trivial, ?_, ⟨fun _ ↦ trivial, fun ξ ↦ hasDerivAt_toLp fun i ↦ ?_⟩,
    tendsto_toLp fun i ↦ by fin_cases i; exacts [hq_bot, hs_bot],
    tendsto_toLp fun i ↦ by fin_cases i; exacts [hq_top, hs_top]⟩
  · intro heq; have := congrArg (· 0) heq; simp at this; linarith
  · fin_cases i
    · exact ((contDiff_barkleyQfProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt
    · have h1 := ((contDiff_barkleySfProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt
      rwa [show deriv (barkleySfProfile r (barkleyD0 r)) ξ =
        deriv (deriv (barkleyQfProfile r (barkleyD0 r))) ξ from rfl,
        deriv_deriv_barkleyQfProfile_eq_barkleyFastPhi hr ξ] at h1

/-- **Planar fast-back heteroclinic connection in $\mathbb{R}^2$.** -/
theorem isHeteroclinicConnectionOn_planar_barkleyQbProfile {r : ℝ} (hr : 2 / 3 < r) :
    Dynamics.IsHeteroclinicConnectionOn
      (PaperLib.Dynamics.planarFastVecField
        (fun q s ↦ barkleyFastPhi r q s (barkleyUb r) (barkleyD0 r) (barkleyMu0 r)))
      Set.univ !₂[barkleyQbPlus r, 0] !₂[0, 0]
      (PaperLib.Dynamics.planarPhaseCurve (barkleyQbProfile r (barkleyD0 r))) := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  have hqb_gt : 1 < barkleyQbPlus r := (barkleyQbPlus_bounds hr).1
  obtain ⟨hq_bot, hs_bot, hq_top, hs_top⟩ := tendsto_barkleyQbProfile hr hD₀
  refine ⟨trivial, trivial, ?_, ⟨fun _ ↦ trivial, fun ξ ↦ hasDerivAt_toLp fun i ↦ ?_⟩,
    tendsto_toLp fun i ↦ by fin_cases i; exacts [hq_bot, hs_bot],
    tendsto_toLp fun i ↦ by fin_cases i; exacts [hq_top, hs_top]⟩
  · intro heq; have := congrArg (· 0) heq; simp at this; linarith
  · fin_cases i
    · exact ((contDiff_barkleyQbProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt
    · have h1 := ((contDiff_barkleySbProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt
      rwa [show deriv (barkleySbProfile r (barkleyD0 r)) ξ =
        deriv (deriv (barkleyQbProfile r (barkleyD0 r))) ξ from rfl,
        deriv_deriv_barkleyQbProfile_eq_barkleyFastPhi hr ξ] at h1

/-! ### 3. Closed-Form Profile Derivatives and Asymptotic Wronskian Determinants -/

private lemma sqrt_two_mul_frac (r D : ℝ) :
    Real.sqrt 2 * Real.sqrt ((r + 1 / 10) / D) = Real.sqrt (2 * (r + 1 / 10) / D) := by
  rw [← Real.sqrt_mul (by norm_num), mul_div_assoc]

/-- Closed-form exponential formula for $s_f(\xi; r, D)$. -/
theorem barkleySfProfile_eq_exp {r D : ℝ} (_hr : 2 / 3 < r) (_hD : 0 < D) (ξ : ℝ) :
    barkleySfProfile r D ξ =
      (1 / 2) * barkleyQfPlus r ^ 2 * Real.sqrt (2 * (r + 1 / 10) / D) *
        (Real.exp (-(1 / 2) * Real.sqrt 2 * barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ) /
          (1 + Real.exp (-(1 / 2) * Real.sqrt 2 * barkleyQfPlus r *
            Real.sqrt ((r + 1 / 10) / D) * ξ)) ^ 2) := by
  have hd := (hasDerivAt_scaledPhi (barkleyQfPlus r)
    (barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D)) ξ).deriv
  change barkleySfProfile r D ξ = _ at hd
  rw [hd, deriv_barkleyPhi_eq_exp, ← sqrt_two_mul_frac r D]
  have hexp_arg : -(Real.sqrt 2 / 2) * (barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ) =
      -(1 / 2) * Real.sqrt 2 * barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ := by ring
  rw [hexp_arg]; ring

/-- Closed-form exponential formula for $\dot{s}_f(\xi; r, D)$. -/
theorem deriv_barkleySfProfile_eq_exp {r D : ℝ} (hr : 2 / 3 < r) (hD : 0 < D) (ξ : ℝ) :
    deriv (barkleySfProfile r D) ξ =
      (barkleyQfPlus r ^ 3 / 2) * ((r + 1 / 10) / D) *
        Real.exp (-(1 / 2) * Real.sqrt 2 * barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ) *
        ((Real.exp (-(1 / 2) * Real.sqrt 2 * barkleyQfPlus r *
              Real.sqrt ((r + 1 / 10) / D) * ξ) - 1) /
          (1 + Real.exp (-(1 / 2) * Real.sqrt 2 * barkleyQfPlus r *
              Real.sqrt ((r + 1 / 10) / D) * ξ)) ^ 3) := by
  have hd := deriv_deriv_scaledPhi (barkleyQfPlus r)
    (barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D)) ξ
  change deriv (barkleySfProfile r D) ξ = _ at hd
  rw [hd, deriv_deriv_barkleyPhi_eq_exp]
  have hsq : Real.sqrt ((r + 1 / 10) / D) ^ 2 = (r + 1 / 10) / D :=
    Real.sq_sqrt (div_nonneg (by linarith) hD.le)
  have hω_sq : barkleyQfPlus r * (barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D)) ^ 2 =
      barkleyQfPlus r ^ 3 * ((r + 1 / 10) / D) := by rw [mul_pow, hsq]; ring
  have hexp_arg : -(Real.sqrt 2 / 2) * (barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ) =
      -(1 / 2) * Real.sqrt 2 * barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ := by ring
  rw [hω_sq, hexp_arg]; ring

/-- Closed-form exponential formula for $s_b(\xi; r, D)$. -/
theorem barkleySbProfile_eq_exp {r D : ℝ} (_hr : 2 / 3 < r) (_hD : 0 < D) (ξ : ℝ) :
    barkleySbProfile r D ξ =
      -(1 / 2) * barkleyQbPlus r ^ 2 * Real.sqrt (2 * (r + 1 / 10) / D) *
        (Real.exp ((1 / 2) * Real.sqrt 2 * barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ) /
          (1 + Real.exp ((1 / 2) * Real.sqrt 2 * barkleyQbPlus r *
            Real.sqrt ((r + 1 / 10) / D) * ξ)) ^ 2) := by
  have hd := (hasDerivAt_scaledPhi (barkleyQbPlus r)
    (-barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D)) ξ).deriv
  change barkleySbProfile r D ξ = _ at hd
  rw [hd, deriv_barkleyPhi_eq_exp, ← sqrt_two_mul_frac r D]
  have hexp_arg : -(Real.sqrt 2 / 2) * (-barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ) =
      (1 / 2) * Real.sqrt 2 * barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ := by ring
  rw [hexp_arg]; ring

/-- Closed-form exponential formula for $\dot{s}_b(\xi; r, D)$. -/
theorem deriv_barkleySbProfile_eq_exp {r D : ℝ} (hr : 2 / 3 < r) (hD : 0 < D) (ξ : ℝ) :
    deriv (barkleySbProfile r D) ξ =
      (barkleyQbPlus r ^ 3 / 2) * ((r + 1 / 10) / D) *
        Real.exp ((1 / 2) * Real.sqrt 2 * barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ) *
        ((Real.exp ((1 / 2) * Real.sqrt 2 * barkleyQbPlus r *
              Real.sqrt ((r + 1 / 10) / D) * ξ) - 1) /
          (1 + Real.exp ((1 / 2) * Real.sqrt 2 * barkleyQbPlus r *
              Real.sqrt ((r + 1 / 10) / D) * ξ)) ^ 3) := by
  have hd := deriv_deriv_scaledPhi (barkleyQbPlus r)
    (-barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D)) ξ
  change deriv (barkleySbProfile r D) ξ = _ at hd
  rw [hd, deriv_deriv_barkleyPhi_eq_exp]
  have hsq : Real.sqrt ((r + 1 / 10) / D) ^ 2 = (r + 1 / 10) / D :=
    Real.sq_sqrt (div_nonneg (by linarith) hD.le)
  have hω_sq : barkleyQbPlus r * (-barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D)) ^ 2 =
      barkleyQbPlus r ^ 3 * ((r + 1 / 10) / D) := by rw [mul_pow, neg_sq, hsq]; ring
  have hexp_arg : -(Real.sqrt 2 / 2) * (-barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ) =
      (1 / 2) * Real.sqrt 2 * barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ := by ring
  rw [hω_sq, hexp_arg]; ring

/-- Singular Wronskian helper
$d^0_{b^-}(\xi; r, D) = \dot{s}_f(\xi) s_b(-\xi) - s_f(\xi) \dot{s}_b(-\xi)$. -/
noncomputable def barkleyD0BMinus (r D ξ : ℝ) : ℝ :=
  deriv (barkleySfProfile r D) ξ * barkleySbProfile r D (-ξ) -
    barkleySfProfile r D ξ * deriv (barkleySbProfile r D) (-ξ)

theorem barkleyD0BMinus_def (r D ξ : ℝ) :
    barkleyD0BMinus r D ξ =
      deriv (barkleySfProfile r D) ξ * barkleySbProfile r D (-ξ) -
        barkleySfProfile r D ξ * deriv (barkleySbProfile r D) (-ξ) := rfl

/-- Singular Wronskian helper
$d^0_{f^-}(\xi; r, D) = \dot{s}_b(\xi) s_f(-\xi) - s_b(\xi) \dot{s}_f(-\xi)$. -/
noncomputable def barkleyD0FMinus (r D ξ : ℝ) : ℝ :=
  deriv (barkleySbProfile r D) ξ * barkleySfProfile r D (-ξ) -
    barkleySbProfile r D ξ * deriv (barkleySfProfile r D) (-ξ)

theorem barkleyD0FMinus_def (r D ξ : ℝ) :
    barkleyD0FMinus r D ξ =
      deriv (barkleySbProfile r D) ξ * barkleySfProfile r D (-ξ) -
        barkleySbProfile r D ξ * deriv (barkleySfProfile r D) (-ξ) := rfl

private lemma exp_cubic_sign {A t : ℝ} (hA : 0 < A) :
    (t < 0 → A * Real.exp t * ((Real.exp t - 1) / (1 + Real.exp t) ^ 3) < 0) ∧
    (0 < t → 0 < A * Real.exp t * ((Real.exp t - 1) / (1 + Real.exp t) ^ 3)) := by
  have hlead : 0 < A * Real.exp t := mul_pos hA (Real.exp_pos t)
  have hden : 0 < (1 + Real.exp t) ^ 3 := pow_pos (by linarith [Real.exp_pos t]) 3
  exact ⟨fun ht ↦ mul_neg_of_pos_of_neg hlead
      (div_neg_of_neg_of_pos (sub_neg.mpr (Real.exp_lt_one_iff.mpr ht)) hden),
    fun ht ↦ mul_pos hlead (div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)) hden)⟩

private lemma deriv_barkleySfProfile_sign {r D ξ : ℝ} (hr : 2 / 3 < r) (hD : 0 < D) :
    (0 < ξ → deriv (barkleySfProfile r D) ξ < 0) ∧
    (ξ < 0 → 0 < deriv (barkleySfProfile r D) ξ) := by
  have hq : 0 < barkleyQfPlus r :=
    by linarith [(barkleyQbPlus_bounds hr).1, (barkleyQbPlus_bounds hr).2.1]
  have hrad : 0 < Real.sqrt ((r + 1 / 10) / D) := Real.sqrt_pos.mpr (div_pos (by linarith) hD)
  have hA : 0 < (barkleyQfPlus r ^ 3 / 2) * ((r + 1 / 10) / D) :=
    mul_pos (by positivity) (div_pos (by linarith) hD)
  obtain ⟨hneg, hpos⟩ := exp_cubic_sign (t :=
    -(1 / 2) * Real.sqrt 2 * barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ) hA
  have hc : 0 < (1 / 2) * Real.sqrt 2 * barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D) := by
    positivity
  rw [deriv_barkleySfProfile_eq_exp hr hD ξ]
  exact ⟨fun hξ ↦ hneg (by nlinarith), fun hξ ↦ hpos (by nlinarith)⟩

private lemma deriv_barkleySbProfile_sign {r D ξ : ℝ} (hr : 2 / 3 < r) (hD : 0 < D) :
    (0 < ξ → 0 < deriv (barkleySbProfile r D) ξ) ∧
    (ξ < 0 → deriv (barkleySbProfile r D) ξ < 0) := by
  have hq : 0 < barkleyQbPlus r := by linarith [(barkleyQbPlus_bounds hr).1]
  have hrad : 0 < Real.sqrt ((r + 1 / 10) / D) := Real.sqrt_pos.mpr (div_pos (by linarith) hD)
  have hA : 0 < (barkleyQbPlus r ^ 3 / 2) * ((r + 1 / 10) / D) :=
    mul_pos (by positivity) (div_pos (by linarith) hD)
  obtain ⟨hneg, hpos⟩ := exp_cubic_sign (t :=
    (1 / 2) * Real.sqrt 2 * barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ) hA
  have hc : 0 < (1 / 2) * Real.sqrt 2 * barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D) := by
    positivity
  rw [deriv_barkleySbProfile_eq_exp hr hD ξ]
  exact ⟨fun hξ ↦ hpos (by nlinarith), fun hξ ↦ hneg (by nlinarith)⟩

/-- Directional sign and $+\infty$ limit properties of $s_f(\xi)$, $\dot{s}_f(\xi)$, $s_b(-\xi)$,
and $\dot{s}_b(-\xi)$ for $r > 2/3$ and $D > 0$. -/
theorem tendsto_and_signs_barkleyBMinus_factors {r D : ℝ} (hr : 2 / 3 < r) (hD : 0 < D) :
    Tendsto (barkleySfProfile r D) atTop (𝓝 0) ∧
    (∀ ξ : ℝ, 0 < barkleySfProfile r D ξ) ∧
    Tendsto (deriv (barkleySfProfile r D)) atTop (𝓝 0) ∧
    (∀ ξ : ℝ, 0 < ξ → deriv (barkleySfProfile r D) ξ < 0) ∧
    Tendsto (fun ξ ↦ barkleySbProfile r D (-ξ)) atTop (𝓝 0) ∧
    (∀ ξ : ℝ, barkleySbProfile r D (-ξ) < 0) ∧
    Tendsto (fun ξ ↦ deriv (barkleySbProfile r D) (-ξ)) atTop (𝓝 0) ∧
    (∀ ξ : ℝ, 0 < ξ → deriv (barkleySbProfile r D) (-ξ) < 0) := by
  obtain ⟨_, _, hqf_top, hsf_top⟩ := tendsto_barkleyQfProfile hr hD
  obtain ⟨hqb_bot, hsb_bot, _, _⟩ := tendsto_barkleyQbProfile hr hD
  have hdsf_top : Tendsto (deriv (barkleySfProfile r D)) atTop (𝓝 0) := by
    rw [funext (deriv_barkleySfProfile_eq_poly r D)]
    simpa using ((tendsto_const_nhds
      (x := (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D))).mul hsf_top).mul
      ((tendsto_const_nhds (x := barkleyQfPlus r)).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hqf_top))
  have hdsb_bot : Tendsto (deriv (barkleySbProfile r D)) atBot (𝓝 0) := by
    rw [funext (deriv_barkleySbProfile_eq_poly r D)]
    simpa using ((tendsto_const_nhds
      (x := -(Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D))).mul hsb_bot).mul
      ((tendsto_const_nhds (x := barkleyQbPlus r)).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hqb_bot))
  exact ⟨hsf_top, deriv_barkleyQfProfile_pos hr hD, hdsf_top,
    fun ξ hξ ↦ (deriv_barkleySfProfile_sign hr hD).1 hξ,
    hsb_bot.comp tendsto_neg_atTop_atBot, fun ξ ↦ deriv_barkleyQbProfile_neg hr hD (-ξ),
    hdsb_bot.comp tendsto_neg_atTop_atBot,
    fun ξ hξ ↦ (deriv_barkleySbProfile_sign hr hD).2 (neg_lt_zero.mpr hξ)⟩

/-- Directional sign and $+\infty$ limit properties of $s_f(-\xi)$, $\dot{s}_f(-\xi)$, $s_b(\xi)$,
and $\dot{s}_b(\xi)$ for $r > 2/3$ and $D > 0$. -/
theorem tendsto_and_signs_barkleyFMinus_factors {r D : ℝ} (hr : 2 / 3 < r) (hD : 0 < D) :
    Tendsto (fun ξ ↦ barkleySfProfile r D (-ξ)) atTop (𝓝 0) ∧
    (∀ ξ : ℝ, 0 < barkleySfProfile r D (-ξ)) ∧
    Tendsto (fun ξ ↦ deriv (barkleySfProfile r D) (-ξ)) atTop (𝓝 0) ∧
    (∀ ξ : ℝ, 0 < ξ → 0 < deriv (barkleySfProfile r D) (-ξ)) ∧
    Tendsto (barkleySbProfile r D) atTop (𝓝 0) ∧
    (∀ ξ : ℝ, barkleySbProfile r D ξ < 0) ∧
    Tendsto (deriv (barkleySbProfile r D)) atTop (𝓝 0) ∧
    (∀ ξ : ℝ, 0 < ξ → 0 < deriv (barkleySbProfile r D) ξ) := by
  obtain ⟨hqf_bot, hsf_bot, _, _⟩ := tendsto_barkleyQfProfile hr hD
  obtain ⟨_, _, hqb_top, hsb_top⟩ := tendsto_barkleyQbProfile hr hD
  have hdsf_bot : Tendsto (deriv (barkleySfProfile r D)) atBot (𝓝 0) := by
    rw [funext (deriv_barkleySfProfile_eq_poly r D)]
    simpa using ((tendsto_const_nhds
      (x := (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D))).mul hsf_bot).mul
      ((tendsto_const_nhds (x := barkleyQfPlus r)).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hqf_bot))
  have hdsb_top : Tendsto (deriv (barkleySbProfile r D)) atTop (𝓝 0) := by
    rw [funext (deriv_barkleySbProfile_eq_poly r D)]
    simpa using ((tendsto_const_nhds
      (x := -(Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D))).mul hsb_top).mul
      ((tendsto_const_nhds (x := barkleyQbPlus r)).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hqb_top))
  exact ⟨hsf_bot.comp tendsto_neg_atTop_atBot, fun ξ ↦ deriv_barkleyQfProfile_pos hr hD (-ξ),
    hdsf_bot.comp tendsto_neg_atTop_atBot,
    fun ξ hξ ↦ (deriv_barkleySfProfile_sign hr hD).2 (neg_lt_zero.mpr hξ),
    hsb_top, deriv_barkleyQbProfile_neg hr hD, hdsb_top,
    fun ξ hξ ↦ (deriv_barkleySbProfile_sign hr hD).1 hξ⟩

/-- For $r > 2/3$, $D > 0$, and $\xi > 0$, `barkleyD0BMinus r D ξ > 0`. -/
theorem barkleyD0BMinus_pos_of_pos {r D ξ : ℝ} (hr : 2 / 3 < r) (hD : 0 < D) (hξ : 0 < ξ) :
    0 < barkleyD0BMinus r D ξ := by
  obtain ⟨_, hsf, _, hdsf, _, hsb, _, hdsb⟩ := tendsto_and_signs_barkleyBMinus_factors hr hD
  rw [barkleyD0BMinus_def]
  linarith [mul_pos_of_neg_of_neg (hdsf ξ hξ) (hsb ξ),
    mul_neg_of_pos_of_neg (hsf ξ) (hdsb ξ hξ)]

/-- For $r > 2/3$, $D > 0$, and $\xi > 0$, `barkleyD0FMinus r D ξ > 0`. -/
theorem barkleyD0FMinus_pos_of_pos {r D ξ : ℝ} (hr : 2 / 3 < r) (hD : 0 < D) (hξ : 0 < ξ) :
    0 < barkleyD0FMinus r D ξ := by
  obtain ⟨_, hsf, _, hdsf, _, hsb, _, hdsb⟩ := tendsto_and_signs_barkleyFMinus_factors hr hD
  rw [barkleyD0FMinus_def]
  linarith [mul_pos (hdsb ξ hξ) (hsf ξ), mul_neg_of_neg_of_pos (hsb ξ) (hdsf ξ hξ)]

/-- For $r > 2/3$, $d^0_{b^-}(\xi; r, D_0(r)) \to 0$ as $\xi \to +\infty$ while remaining strictly
positive for all $\xi > 0$. -/
theorem tendsto_barkleyD0BMinus_atTop {r : ℝ} (hr : 2 / 3 < r) :
    Tendsto (barkleyD0BMinus r (barkleyD0 r)) atTop (𝓝 0) ∧
    ∀ᶠ ξ in atTop, 0 < barkleyD0BMinus r (barkleyD0 r) ξ := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  obtain ⟨hsf, _, hdsf, _, hsb, _, hdsb, _⟩ := tendsto_and_signs_barkleyBMinus_factors hr hD₀
  refine ⟨by unfold barkleyD0BMinus; simpa using (hdsf.mul hsb).sub (hsf.mul hdsb), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ using barkleyD0BMinus_pos_of_pos hr hD₀ hξ

/-- For $r > 2/3$, $d^0_{f^-}(\xi; r, D_0(r)) \to 0$ as $\xi \to +\infty$ while remaining strictly
positive for all $\xi > 0$. -/
theorem tendsto_barkleyD0FMinus_atTop {r : ℝ} (hr : 2 / 3 < r) :
    Tendsto (barkleyD0FMinus r (barkleyD0 r)) atTop (𝓝 0) ∧
    ∀ᶠ ξ in atTop, 0 < barkleyD0FMinus r (barkleyD0 r) ξ := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  obtain ⟨hsf, _, hdsf, _, hsb, _, hdsb, _⟩ := tendsto_and_signs_barkleyFMinus_factors hr hD₀
  refine ⟨by unfold barkleyD0FMinus; simpa using (hdsb.mul hsf).sub (hsb.mul hdsf), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ using barkleyD0FMinus_pos_of_pos hr hD₀ hξ

/-! ### 4. Planar Fast Adjoints and Three-Dimensional $\varepsilon = 0$ Counterexamples -/

/-- Three-dimensional literal front adjoint profile
$\psi_f(\xi; r) = \exp(-((\mu_0(r) + 2) / D_0(r)) \xi) (\dot{s}_f(\xi), -s_f(\xi), 0)$. -/
noncomputable def barkleyPsiFLiteral3D (r ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) •
    !₂[deriv (barkleySfProfile r (barkleyD0 r)) ξ, -barkleySfProfile r (barkleyD0 r) ξ, 0]

theorem barkleyPsiFLiteral3D_def (r ξ : ℝ) :
    barkleyPsiFLiteral3D r ξ =
      Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) •
        !₂[deriv (barkleySfProfile r (barkleyD0 r)) ξ, -barkleySfProfile r (barkleyD0 r) ξ, 0] :=
  rfl

/-- Three-dimensional literal back adjoint profile
$\psi_b(\xi; r) = \exp(-((\mu_0(r) + u_b(r)) / D_0(r)) \xi) (\dot{s}_b(\xi), -s_b(\xi), 0)$. -/
noncomputable def barkleyPsiBLiteral3D (r ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.exp (-((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ) •
    !₂[deriv (barkleySbProfile r (barkleyD0 r)) ξ, -barkleySbProfile r (barkleyD0 r) ξ, 0]

theorem barkleyPsiBLiteral3D_def (r ξ : ℝ) :
    barkleyPsiBLiteral3D r ξ =
      Real.exp (-((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ) •
        !₂[deriv (barkleySbProfile r (barkleyD0 r)) ξ, -barkleySbProfile r (barkleyD0 r) ξ, 0] :=
  rfl

/-- Explicit exponential formula for `PaperLib.Dynamics.abelIntegratingFactor` on
`barkleyFastPhi r`. -/
theorem abelIntegratingFactor_barkleyFastPhi (r u D μ : ℝ) (q : ℝ → ℝ) (ξ : ℝ) :
    PaperLib.Dynamics.abelIntegratingFactor (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ u D μ) q ξ =
      Real.exp (-((μ + u) / D) * ξ) := by
  have hpart : ∀ τ : ℝ,
      deriv (fun s ↦ barkleyFastPhi r (q τ) s u D μ) (deriv q τ) = (μ + u) / D := fun τ ↦ by
    have heq : (fun s ↦ barkleyFastPhi r (q τ) s u D μ) =
        fun s ↦ ((μ + u) / D) * s - barkleyF (q τ) u r / D :=
      funext fun s ↦ by rw [barkleyFastPhi_def]; ring
    rw [heq]
    exact (((hasDerivAt_id (deriv q τ)).const_mul ((μ + u) / D)).sub_const
      (barkleyF (q τ) u r / D) |>.congr_deriv (by ring)).deriv
  rw [PaperLib.Dynamics.abelIntegratingFactor_def]
  congr 1
  simp only [hpart, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- The $(q, s)$ projection of `barkleyPsiFLiteral3D r` equals `PaperLib.Dynamics.abelFastAdjoint`
along `barkleyQfProfile r (barkleyD0 r)`. -/
theorem planar_barkleyPsiFLiteral3D_eq_abelFastAdjoint (r ξ : ℝ) :
    !₂[barkleyPsiFLiteral3D r ξ 0, barkleyPsiFLiteral3D r ξ 1] =
      PaperLib.Dynamics.abelFastAdjoint
        (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ 2 (barkleyD0 r) (barkleyMu0 r))
        (barkleyQfProfile r (barkleyD0 r)) ξ := by
  have hlin : ∀ q₀ s₀ : ℝ,
      barkleyFastPhi r q₀ s₀ 2 (barkleyD0 r) (barkleyMu0 r) =
        ((barkleyMu0 r + 2) / barkleyD0 r) * s₀ - barkleyF q₀ 2 r / barkleyD0 r :=
    fun q₀ s₀ ↦ by rw [barkleyFastPhi_def]; ring
  rw [← @PaperLib.Dynamics.dampedFastAdjoint_eq_abelFastAdjoint
    (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ 2 (barkleyD0 r) (barkleyMu0 r))
    ((barkleyMu0 r + 2) / barkleyD0 r) (fun q₀ ↦ barkleyF q₀ 2 r / barkleyD0 r) hlin]
  ext i; fin_cases i <;> rfl

/-- The $(q, s)$ projection of `barkleyPsiBLiteral3D r` equals `PaperLib.Dynamics.abelFastAdjoint`
along `barkleyQbProfile r (barkleyD0 r)`. -/
theorem planar_barkleyPsiBLiteral3D_eq_abelFastAdjoint (r ξ : ℝ) :
    !₂[barkleyPsiBLiteral3D r ξ 0, barkleyPsiBLiteral3D r ξ 1] =
      PaperLib.Dynamics.abelFastAdjoint
        (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ (barkleyUb r) (barkleyD0 r) (barkleyMu0 r))
        (barkleyQbProfile r (barkleyD0 r)) ξ := by
  have hlin : ∀ q₀ s₀ : ℝ,
      barkleyFastPhi r q₀ s₀ (barkleyUb r) (barkleyD0 r) (barkleyMu0 r) =
        ((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * s₀ -
          barkleyF q₀ (barkleyUb r) r / barkleyD0 r :=
    fun q₀ s₀ ↦ by rw [barkleyFastPhi_def]; ring
  rw [← @PaperLib.Dynamics.dampedFastAdjoint_eq_abelFastAdjoint
    (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ (barkleyUb r) (barkleyD0 r) (barkleyMu0 r))
    ((barkleyMu0 r + barkleyUb r) / barkleyD0 r)
    (fun q₀ ↦ barkleyF q₀ (barkleyUb r) r / barkleyD0 r) hlin]
  ext i; fin_cases i <;> rfl

/-- **Planar front adjoint variational theorem.** For $r > 2/3$, the $(q, s)$ projection of
`barkleyPsiFLiteral3D r` solves the planar fast adjoint variational equation along
`barkleyQfProfile r (barkleyD0 r)`. -/
theorem isAdjointVariationalSol_planar_barkleyPsiF {r : ℝ} (hr : 2 / 3 < r) :
    Dynamics.IsAdjointVariationalSol
      (fun ξ ↦ fderiv ℝ
        (PaperLib.Dynamics.planarFastVecField
          (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ 2 (barkleyD0 r) (barkleyMu0 r)))
        (PaperLib.Dynamics.planarPhaseCurve (barkleyQfProfile r (barkleyD0 r)) ξ))
      (fun ξ ↦ !₂[barkleyPsiFLiteral3D r ξ 0, barkleyPsiFLiteral3D r ξ 1]) := by
  have hlin : ∀ q₀ s₀ : ℝ,
      barkleyFastPhi r q₀ s₀ 2 (barkleyD0 r) (barkleyMu0 r) =
        ((barkleyMu0 r + 2) / barkleyD0 r) * s₀ - barkleyF q₀ 2 r / barkleyD0 r :=
    fun q₀ s₀ ↦ by rw [barkleyFastPhi_def]; ring
  have hh : ContDiff ℝ 1 (fun q₀ ↦ barkleyF q₀ 2 r / barkleyD0 r) := by
    simp_rw [barkleyF_def]; fun_prop
  have hq₁ : ∀ ξ : ℝ, HasDerivAt (barkleyQfProfile r (barkleyD0 r))
      (deriv (barkleyQfProfile r (barkleyD0 r)) ξ) ξ :=
    fun ξ ↦ ((contDiff_barkleyQfProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt
  have hq₂ : ∀ ξ : ℝ, HasDerivAt (deriv (barkleyQfProfile r (barkleyD0 r)))
      (barkleyFastPhi r (barkleyQfProfile r (barkleyD0 r) ξ)
        (deriv (barkleyQfProfile r (barkleyD0 r)) ξ) 2 (barkleyD0 r) (barkleyMu0 r)) ξ :=
    fun ξ ↦ by
      have hd := ((contDiff_barkleySfProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt
      rwa [show deriv (barkleySfProfile r (barkleyD0 r)) ξ =
        deriv (deriv (barkleyQfProfile r (barkleyD0 r))) ξ from rfl,
        deriv_deriv_barkleyQfProfile_eq_barkleyFastPhi hr ξ] at hd
  have hdamp := (@PaperLib.Dynamics.isAdjointVariationalSol_dampedFastAdjoint
    (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ 2 (barkleyD0 r) (barkleyMu0 r))
    ((barkleyMu0 r + 2) / barkleyD0 r) (fun q₀ ↦ barkleyF q₀ 2 r / barkleyD0 r)
    (barkleyQfProfile r (barkleyD0 r)) hlin hh hq₁ hq₂).1
  have heq : (fun ξ ↦ !₂[barkleyPsiFLiteral3D r ξ 0, barkleyPsiFLiteral3D r ξ 1]) =
      PaperLib.Dynamics.dampedFastAdjoint ((barkleyMu0 r + 2) / barkleyD0 r)
        (barkleyQfProfile r (barkleyD0 r)) := by
    ext ξ i; fin_cases i <;> rfl
  rwa [heq]

/-- **Planar back adjoint variational theorem.** For $r > 2/3$, the $(q, s)$ projection of
`barkleyPsiBLiteral3D r` solves the planar fast adjoint variational equation along
`barkleyQbProfile r (barkleyD0 r)`. -/
theorem isAdjointVariationalSol_planar_barkleyPsiB {r : ℝ} (hr : 2 / 3 < r) :
    Dynamics.IsAdjointVariationalSol
      (fun ξ ↦ fderiv ℝ
        (PaperLib.Dynamics.planarFastVecField
          (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ (barkleyUb r) (barkleyD0 r) (barkleyMu0 r)))
        (PaperLib.Dynamics.planarPhaseCurve (barkleyQbProfile r (barkleyD0 r)) ξ))
      (fun ξ ↦ !₂[barkleyPsiBLiteral3D r ξ 0, barkleyPsiBLiteral3D r ξ 1]) := by
  have hlin : ∀ q₀ s₀ : ℝ,
      barkleyFastPhi r q₀ s₀ (barkleyUb r) (barkleyD0 r) (barkleyMu0 r) =
        ((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * s₀ -
          barkleyF q₀ (barkleyUb r) r / barkleyD0 r :=
    fun q₀ s₀ ↦ by rw [barkleyFastPhi_def]; ring
  have hh : ContDiff ℝ 1 (fun q₀ ↦ barkleyF q₀ (barkleyUb r) r / barkleyD0 r) := by
    simp_rw [barkleyF_def]; fun_prop
  have hq₁ : ∀ ξ : ℝ, HasDerivAt (barkleyQbProfile r (barkleyD0 r))
      (deriv (barkleyQbProfile r (barkleyD0 r)) ξ) ξ :=
    fun ξ ↦ ((contDiff_barkleyQbProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt
  have hq₂ : ∀ ξ : ℝ, HasDerivAt (deriv (barkleyQbProfile r (barkleyD0 r)))
      (barkleyFastPhi r (barkleyQbProfile r (barkleyD0 r) ξ)
        (deriv (barkleyQbProfile r (barkleyD0 r)) ξ)
        (barkleyUb r) (barkleyD0 r) (barkleyMu0 r)) ξ :=
    fun ξ ↦ by
      have hd := ((contDiff_barkleySbProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt
      rwa [show deriv (barkleySbProfile r (barkleyD0 r)) ξ =
        deriv (deriv (barkleyQbProfile r (barkleyD0 r))) ξ from rfl,
        deriv_deriv_barkleyQbProfile_eq_barkleyFastPhi hr ξ] at hd
  have hdamp := (@PaperLib.Dynamics.isAdjointVariationalSol_dampedFastAdjoint
    (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ (barkleyUb r) (barkleyD0 r) (barkleyMu0 r))
    ((barkleyMu0 r + barkleyUb r) / barkleyD0 r)
    (fun q₀ ↦ barkleyF q₀ (barkleyUb r) r / barkleyD0 r)
    (barkleyQbProfile r (barkleyD0 r)) hlin hh hq₁ hq₂).1
  have heq : (fun ξ ↦ !₂[barkleyPsiBLiteral3D r ξ 0, barkleyPsiBLiteral3D r ξ 1]) =
      PaperLib.Dynamics.dampedFastAdjoint ((barkleyMu0 r + barkleyUb r) / barkleyD0 r)
        (barkleyQbProfile r (barkleyD0 r)) := by
    ext ξ i; fin_cases i <;> rfl
  rwa [heq]

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ξ : ℝ ↦ Real.exp (-c * ξ)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id)

/-- For every $r > 2/3$, `barkleyPsiFLiteral3D r ξ → 0` as $\xi \to +\infty$. -/
theorem tendsto_barkleyPsiFLiteral3D_atTop {r : ℝ} (hr : 2 / 3 < r) :
    Tendsto (barkleyPsiFLiteral3D r) atTop (𝓝 0) := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  have hμ₀ : -8 / 5 < barkleyMu0 r := (barkleyMu0_mem_Ioo hr).1
  have hexp := tendsto_exp_neg_mul_atTop (div_pos (by linarith : 0 < barkleyMu0 r + 2) hD₀)
  obtain ⟨hsf, _, hdsf, _, _, _, _, _⟩ := tendsto_and_signs_barkleyBMinus_factors hr hD₀
  have hvec : Tendsto (fun ξ : ℝ ↦
      (!₂[deriv (barkleySfProfile r (barkleyD0 r)) ξ,
        -barkleySfProfile r (barkleyD0 r) ξ, 0] : EuclideanSpace ℝ (Fin 3))) atTop (𝓝 0) := by
    rw [show (0 : EuclideanSpace ℝ (Fin 3)) = !₂[0, -0, 0] by ext i; fin_cases i <;> simp]
    exact tendsto_toLp fun i ↦ by fin_cases i; exacts [hdsf, hsf.neg, tendsto_const_nhds]
  have hsm := hexp.smul hvec
  rw [zero_smul] at hsm
  exact hsm.congr fun _ ↦ rfl

/-- For $r > 2/3$ with $\mu_0(r) + u_b(r) > 0$, `barkleyPsiBLiteral3D r ξ → 0` as
$\xi \to +\infty$. -/
theorem tendsto_barkleyPsiBLiteral3D_atTop {r : ℝ} (hr : 2 / 3 < r)
    (hcond : 0 < barkleyMu0 r + barkleyUb r) :
    Tendsto (barkleyPsiBLiteral3D r) atTop (𝓝 0) := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  have hexp := tendsto_exp_neg_mul_atTop (div_pos hcond hD₀)
  obtain ⟨_, _, _, _, hsb, _, hdsb, _⟩ := tendsto_and_signs_barkleyFMinus_factors hr hD₀
  have hvec : Tendsto (fun ξ : ℝ ↦
      (!₂[deriv (barkleySbProfile r (barkleyD0 r)) ξ,
        -barkleySbProfile r (barkleyD0 r) ξ, 0] : EuclideanSpace ℝ (Fin 3))) atTop (𝓝 0) := by
    rw [show (0 : EuclideanSpace ℝ (Fin 3)) = !₂[0, -0, 0] by ext i; fin_cases i <;> simp]
    exact tendsto_toLp fun i ↦ by fin_cases i; exacts [hdsb, hsb.neg, tendsto_const_nhds]
  have hsm := hexp.smul hvec
  rw [zero_smul] at hsm
  exact hsm.congr fun _ ↦ rfl

private lemma fderiv_barkleyFastVecField_e2 (D μ r : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (barkleyFastVecField D μ r) X !₂[0, 0, 1] = !₂[0, (X 1 - X 0) / D, 0] := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  let c0 : ℝ := -(r + X 2 - 2 - (r + 1 / 10) * (X 0 - 1) ^ 2 -
    2 * (r + 1 / 10) * X 0 * (X 0 - 1)) / D
  let c1 : ℝ := (X 2 + μ) / D
  let c2 : ℝ := (X 1 - X 0) / D
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![p1, c0 • p0 + c1 • p1 + c2 • p2, 0]
  have hpi : HasFDerivAt (fun Y : EuclideanSpace ℝ (Fin 3) ↦
      ![Y 1, ((Y 2 + μ) * Y 1 - barkleyF (Y 0) (Y 2) r) / D, (0 : ℝ)]) L X := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact p1.hasFDerivAt (x := X)
    · have hF := hasFDerivAt_barkleyF_gen r (p0.hasFDerivAt (x := X)) (p2.hasFDerivAt (x := X))
      have hmul := ((p2.hasFDerivAt (x := X)).add_const μ).fun_mul (p1.hasFDerivAt (x := X))
      exact (hasFDerivAt_div_const (hmul.fun_sub hF) D).congr_fderiv (by
        ext v
        dsimp [L]
        simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
        dsimp [c0, c1, c2, p0, p1, p2]; ring)
    · exact hasFDerivAt_const (0 : ℝ) X
  have hfd : HasFDerivAt (barkleyFastVecField D μ r)
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp L) X :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp X hpi
  rw [hfd.fderiv]
  ext i
  fin_cases i
  · rfl
  · change (c0 • p0 + c1 • p1 + c2 • p2) !₂[0, 0, 1] = (X 1 - X 0) / D
    simp only [add_apply, smul_apply, smul_eq_mul]
    dsimp [c2, p0, p1, p2]; ring
  · rfl

/-- **Counterexample to the literal three-dimensional $\varepsilon = 0$ front adjoint.**
At $r = 7/10 > 2/3$, `barkleyPsiFLiteral3D (7/10)` does not satisfy the full three-dimensional
adjoint variational equation along `barkleyXf (7/10) (barkleyD0 (7/10))`, because its third
coordinate is identically zero while the slow-coupling derivative $(s_f(0) - q_f(0)) / D_0$ is
strictly negative at $\xi = 0$. -/
theorem not_isAdjointVariationalSol_barkleyPsiFLiteral3D_seven_tenths :
    ¬ Dynamics.IsAdjointVariationalSol
      (fun ξ ↦ fderiv ℝ
        (barkleyFastVecField (barkleyD0 (7 / 10)) (barkleyMu0 (7 / 10)) (7 / 10))
        (barkleyXf (7 / 10) (barkleyD0 (7 / 10)) ξ))
      (barkleyPsiFLiteral3D (7 / 10)) := by
  rintro ⟨ψ', hψ', hadj⟩
  set r : ℝ := 7 / 10
  have hr : 2 / 3 < r := by norm_num [r]
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hc2 : HasDerivAt (fun ξ ↦ barkleyPsiFLiteral3D r ξ 2) (ψ' 0 2) 0 :=
    p2.hasFDerivAt.comp_hasDerivAt 0 (hψ' 0)
  rw [show (fun ξ ↦ barkleyPsiFLiteral3D r ξ 2) = fun _ ↦ (0 : ℝ) from
    funext fun _ ↦ by simp [barkleyPsiFLiteral3D_def]] at hc2
  have hψ'02 : ψ' 0 2 = 0 := hc2.unique (hasDerivAt_const 0 (0 : ℝ))
  have hsf_pos : 0 < barkleySfProfile r (barkleyD0 r) 0 := deriv_barkleyQfProfile_pos hr hD₀ 0
  have hdiff_zero : barkleySfProfile r (barkleyD0 r) 0 = barkleyQfProfile r (barkleyD0 r) 0 := by
    have hpair := hadj 0 !₂[0, 0, 1]
    rw [fderiv_barkleyFastVecField_e2] at hpair
    have hcalc : 0 = barkleySfProfile r (barkleyD0 r) 0 *
        ((barkleySfProfile r (barkleyD0 r) 0 - barkleyQfProfile r (barkleyD0 r) 0) /
          barkleyD0 r) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three] at hpair
      dsimp [barkleyPsiFLiteral3D, barkleyXf] at hpair
      change 0 * _ + 0 * _ + 1 * star (ψ' 0 2) =
        -(0 * _ + _ * star (Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * 0) *
          (-barkleySfProfile r (barkleyD0 r) 0)) + 0 * _) at hpair
      simp only [hψ'02, star_trivial, mul_zero, zero_mul, Real.exp_zero, one_mul, add_zero,
        zero_add] at hpair
      linarith
    have hdiv := (mul_eq_zero.mp hcalc.symm).resolve_left hsf_pos.ne'
    linarith [(div_eq_zero_iff.mp hdiv).resolve_right hD₀.ne']
  have hphi0 : barkleyPhi 0 = 1 / 2 := by norm_num [barkleyPhi]
  have hqf0 : barkleyQfProfile r (barkleyD0 r) 0 = barkleyQfPlus r / 2 := by
    rw [barkleyQfProfile_def, mul_zero, hphi0]; ring
  have hsf0 : barkleySfProfile r (barkleyD0 r) 0 =
      (barkleyQfPlus r / 2) *
        (barkleyQfPlus r * Real.sqrt (2 * (r + 1 / 10) / barkleyD0 r) / 4) := by
    rw [barkleySfProfile_eq_logistic, hqf0, ← sqrt_two_mul_frac r (barkleyD0 r)]; ring
  have hub_gt : 13 / 10 < barkleyUb r := by
    have hu13 : (13 / 10 : ℝ) ∈ Ioo (6 / 5 : ℝ) (4 / 3) := by norm_num
    have hanti := strictAntiOn_barkleyUb hr (bijOn_barkleyRFromU.mapsTo hu13)
      (by rw [barkleyRFromU_def]; norm_num [r])
    rwa [barkleyUb_barkleyRFromU hu13] at hanti
  have hub_mem := barkleyUb_mem_Ioo hr
  have hqf_bounds := barkleyQbPlus_bounds hr
  have hqb_diff_lt : barkleyQbPlus r - 2 * barkleyQbMinus r < -1 / 2 := by
    have h3 : barkleyQbPlus r - 2 * barkleyQbMinus r = 3 * (barkleyQbPlus r - 1) - 1 := by
      rw [barkleyQbPlus_def, barkleyQbMinus_def]; ring
    rw [h3, barkleyQbPlus_sub_one_eq hr]
    have hu1 : 0 < 2 * (barkleyUb r - 1) := by linarith [hub_mem.1]
    rw [sub_lt_iff_lt_add, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      mul_div_assoc', div_lt_iff₀ hu1]
    linarith
  have hqf_diff_lt : barkleyQfPlus r - 2 * barkleyQfMinus r < 2 := by
    have hlt : Real.sqrt (r / (r + 1 / 10)) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num [r]) (by norm_num [r])
    have : 0 < barkleyQfMinus r := by rw [barkleyQfMinus_def]; linarith
    linarith [hqf_bounds.2.2]
  have hsum := (barkleyD0_pos hr).1
  have hsum_lt : (barkleyQfPlus r - 2 * barkleyQfMinus r) +
      (barkleyQbPlus r - 2 * barkleyQbMinus r) < 3 / 2 := by linarith
  have hD₀_gt : 40 / 81 < barkleyD0 r := by
    rw [barkleyD0_def]
    have hnum_gt : 2 * (2 / 3 : ℝ) ^ 2 < 2 * (2 - barkleyUb r) ^ 2 := by nlinarith [hub_mem.2]
    have hden_lt : (r + 1 / 10) *
        ((barkleyQfPlus r - 2 * barkleyQfMinus r) +
          (barkleyQbPlus r - 2 * barkleyQbMinus r)) ^ 2 < (4 / 5) * (3 / 2) ^ 2 := by
      rw [show r + 1 / 10 = 4 / 5 by norm_num [r]]
      exact mul_lt_mul_of_pos_left (by nlinarith [hsum, hsum_lt]) (by norm_num)
    rw [lt_div_iff₀ (mul_pos (by norm_num [r]) (sq_pos_of_pos hsum))]
    nlinarith
  have hrad_lt : Real.sqrt (2 * (r + 1 / 10) / barkleyD0 r) < 9 / 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 5)]
    apply Real.sqrt_lt_sqrt (div_nonneg (by norm_num [r]) hD₀.le)
    rw [div_lt_iff₀ hD₀, show 2 * (r + 1 / 10) = 8 / 5 by norm_num [r]]; linarith
  have hsf_lt_qf : barkleySfProfile r (barkleyD0 r) 0 < barkleyQfProfile r (barkleyD0 r) 0 := by
    rw [hsf0, hqf0]
    have hrad_nonneg : 0 ≤ Real.sqrt (2 * (r + 1 / 10) / barkleyD0 r) := Real.sqrt_nonneg _
    have hqf_pos : 0 < barkleyQfPlus r := by linarith [hqf_bounds.1, hqf_bounds.2.1]
    have hfac_lt : barkleyQfPlus r * Real.sqrt (2 * (r + 1 / 10) / barkleyD0 r) / 4 < 1 := by
      nlinarith [hqf_bounds.2.2, hrad_lt]
    nlinarith
  linarith

/-- Closed-form singular unstable eigenvalue
$\lambda_3^0(X_2(r)) = (\sqrt{2}/2) q_{b,+}(r) \sqrt{(r + 1/10) / D_0(r)}$ at $\varepsilon = 0$. -/
theorem barkleyLambda3_eps_zero_barkleyX2 {r : ℝ} (hr : 2 / 3 < r) (c : ℝ) :
    barkleyLambda3 (barkleyD0 r) (barkleyMu0 r) r 0 c (barkleyX2 r) =
      (Real.sqrt 2 / 2) * barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / barkleyD0 r) := by
  set D₀ := barkleyD0 r
  set μ₀ := barkleyMu0 r
  have hD₀ : 0 < D₀ := (barkleyD0_pos hr).2
  have hu := barkleyUb_mem_Ioo hr
  have hc0 : barkleyX2 r 2 ≠ 0 := by rw [barkleyX2_two]; linarith [hu.1]
  have hvec_eq : barkleyODEVecField D₀ μ₀ r 0 c = barkleyODEVecField D₀ μ₀ r 0 0 := by
    funext Y; rw [barkleyODEVecField_zero_eps, barkleyODEVecField_zero_eps]
  have hX2_H0 := (barkleyX2_mem_barkleyM2_inter_barkleyH0 hr).2
  have hfd := hasFDerivAt_barkleyODEVecField_of_mem_barkleyH0 D₀ μ₀ r 0 0 hX2_H0 hc0
  set α := (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D₀)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_sq : r + 1 / 10 = 2 * D₀ * α ^ 2 := (two_mul_D_mul_alpha_sq hr hD₀).symm
  have hmatch : barkleyUb r + μ₀ =
      -(D₀ * α) * (barkleyQbPlus r - 2 * barkleyQbMinus r) := by
    have hm := (barkleyMu0_matching_identities hr).2
    have hs := sqrt_two_mul_D_mul_r10 hr hD₀
    dsimp [D₀, μ₀, α] at hm hs ⊢
    linarith [congrArg (· * (barkleyQbPlus r - 2 * barkleyQbMinus r)) hs]
  obtain ⟨hM2, _⟩ := barkleyX2_mem_barkleyM2_inter_barkleyH0 hr
  rw [mem_barkleyM2_iff] at hM2
  simp only [barkleyX2_zero, barkleyX2_two] at hM2
  have hpar : r + barkleyUb r - 2 - (r + 1 / 10) * (barkleyQbPlus r - 1) ^ 2 = 0 := by
    linarith [hM2.2]
  have hsum_qb : barkleyQbPlus r + barkleyQbMinus r = 2 := by
    rw [barkleyQbPlus_def, barkleyQbMinus_def]; ring
  set J := barkleyODEJac D₀ μ₀ r 0 0 (barkleyQbPlus r) (barkleyUb r)
  set r₁ := -2 * α * (barkleyQbPlus r - barkleyQbMinus r)
  set r₃ := α * barkleyQbPlus r
  have hqb_gt : 1 < barkleyQbPlus r := (barkleyQbPlus_bounds hr).1
  have hr₁_neg : r₁ < 0 := by dsimp [r₁]; nlinarith
  have hr₃_pos : 0 < r₃ := by dsimp [r₃]; positivity
  have hchar : ∀ x : ℝ, J.charpoly.eval x = x * (x - r₁) * (x - r₃) := fun x ↦ by
    have hJ : J = barkleyODEJac D₀ μ₀ r 0 0 (barkleyQbPlus r) (barkleyUb r) := rfl
    rw [hJ, barkleyODEJac_def, Matrix.eval_charpoly_fin_three, Matrix.trace_fin_three,
      Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three]
    dsimp [r₁, r₃]
    have h20 : r + barkleyUb r - 2 - (r + 1 / 10) * (barkleyQbPlus r - 1) ^ 2 -
        2 * (r + 1 / 10) * barkleyQbPlus r * (barkleyQbPlus r - 1) =
        -2 * D₀ * α ^ 2 * barkleyQbPlus r * (barkleyQbPlus r - barkleyQbMinus r) := by
      have hqm1 : 2 * (barkleyQbPlus r - 1) = barkleyQbPlus r - barkleyQbMinus r := by linarith
      calc r + barkleyUb r - 2 - (r + 1 / 10) * (barkleyQbPlus r - 1) ^ 2 -
            2 * (r + 1 / 10) * barkleyQbPlus r * (barkleyQbPlus r - 1)
          = -(r + 1 / 10) * barkleyQbPlus r * (2 * (barkleyQbPlus r - 1)) := by
              linear_combination hpar
        _ = -2 * D₀ * α ^ 2 * barkleyQbPlus r * (barkleyQbPlus r - barkleyQbMinus r) := by
              rw [hqm1, hα_sq]; ring
    rw [h20, hmatch]
    field_simp [hD₀.ne']; ring
  have hfac : J.charpoly = (X - C r₁) * X * (X - C r₃) :=
    Polynomial.funext fun x ↦ by
      rw [hchar x]; simp only [eval_mul, eval_sub, eval_X, eval_C]; ring
  have hspec : Dynamics.complexifiedSpectrum
      (fderiv ℝ (barkleyODEVecField D₀ μ₀ r 0 c) (barkleyX2 r)).toLinearMap =
      {(r₁ : ℂ), (0 : ℂ), (r₃ : ℂ)} := by
    rw [hvec_eq, hfd.fderiv]
    ext z
    rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly]
    change aeval z (Matrix.toEuclideanLin J).charpoly = 0 ↔ _
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin, hfac]
    simp only [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero, Set.mem_insert_iff,
      Set.mem_singleton_iff, or_assoc]
    rfl
  have hreal_set : {x : ℝ | (x : ℂ) ∈ Dynamics.complexifiedSpectrum
      (fderiv ℝ (barkleyODEVecField D₀ μ₀ r 0 c) (barkleyX2 r)).toLinearMap} =
      {r₁, 0, r₃} := by
    ext x; rw [hspec]
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Complex.ofReal_inj, Complex.ofReal_eq_zero]
  rw [barkleyLambda3_def, hreal_set, csSup_insert (by simp), csSup_pair,
    max_eq_right hr₃_pos.le, max_eq_right (le_trans hr₁_neg.le hr₃_pos.le)]
  · dsimp [r₃, α]; ring
  · exact ⟨0, by simp⟩

/-- **Literal $\varepsilon = 0$ rescaled pairing limit vanishes.** For every $r > 2/3$ and $c \in
\mathbb{R}$, $\exp((2 \lambda_3^0(X_2(r)) - (\mu_0(r) + 2) / D_0(r)) \xi) d^0_{b^-}(\xi; r,
D_0(r)) \to 0$ as $\xi \to +\infty$. -/
theorem tendsto_barkleyLiteralEpsZeroBMinus_atTop {r : ℝ} (hr : 2 / 3 < r) (c : ℝ) :
    Tendsto (fun ξ ↦
      Real.exp ((2 * barkleyLambda3 (barkleyD0 r) (barkleyMu0 r) r 0 c (barkleyX2 r) -
        (barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
        barkleyD0BMinus r (barkleyD0 r) ξ) atTop (𝓝 0) := by
  set D₀ := barkleyD0 r
  have hD₀ : 0 < D₀ := (barkleyD0_pos hr).2
  set α := (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D₀)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hl3 := barkleyLambda3_eps_zero_barkleyX2 hr c
  have hμ2 : (barkleyMu0 r + 2) / D₀ = α * (barkleyQfPlus r - 2 * barkleyQfMinus r) := by
    have hm := (barkleyMu0_matching_identities hr).1
    rw [sqrt_two_mul_D_mul_r10 hr hD₀] at hm
    have h1 : barkleyMu0 r + 2 = D₀ * α * (barkleyQfPlus r - 2 * barkleyQfMinus r) := by
      dsimp [D₀, α] at hm ⊢; linarith
    rw [h1, mul_assoc, mul_div_cancel_left₀ _ hD₀.ne']
  set K := α * (barkleyQfPlus r + barkleyQbPlus r)
  set rate := 2 * barkleyLambda3 D₀ (barkleyMu0 r) r 0 c (barkleyX2 r) -
    (barkleyMu0 r + 2) / D₀ - K
  have hrate_neg : rate < 0 := by
    have hrate_eq : rate = α * (barkleyQbPlus r - 2 * barkleyQfPlus r + 2 * barkleyQfMinus r) := by
      dsimp [rate, K]; rw [hl3, hμ2]; dsimp [D₀, α]; ring
    rw [hrate_eq]
    have hqb_lt_qf : barkleyQbPlus r < barkleyQfPlus r := (barkleyQbPlus_bounds hr).2.1
    have hsf_gt : 2 / 3 < Real.sqrt (r / (r + 1 / 10)) := by
      rw [show (2 / 3 : ℝ) = Real.sqrt (4 / 9) by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by rw [lt_div_iff₀ (by linarith)]; linarith)
    have hqf_diff : barkleyQfPlus r - 2 * barkleyQfMinus r =
        3 * Real.sqrt (r / (r + 1 / 10)) - 1 := by
      rw [barkleyQfPlus_def, barkleyQfMinus_def]; ring
    exact mul_neg_of_pos_of_neg hα_pos (by linarith)
  have hexp_rate : Tendsto (fun ξ : ℝ ↦ Real.exp (rate * ξ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hrate_neg tendsto_id)
  have hexp_Ef := tendsto_exp_neg_mul_atTop (mul_pos hα_pos
    (by linarith [(barkleyQbPlus_bounds hr).1, (barkleyQbPlus_bounds hr).2.1] :
      0 < barkleyQfPlus r))
  have hexp_Eb := tendsto_exp_neg_mul_atTop (mul_pos hα_pos
    (by linarith [(barkleyQbPlus_bounds hr).1] : 0 < barkleyQbPlus r))
  set C₁ := (barkleyQfPlus r ^ 3 / 2) * ((r + 1 / 10) / D₀) *
    (-(1 / 2) * barkleyQbPlus r ^ 2 * Real.sqrt (2 * (r + 1 / 10) / D₀))
  set C₂ := (1 / 2) * barkleyQfPlus r ^ 2 * Real.sqrt (2 * (r + 1 / 10) / D₀) *
    ((barkleyQbPlus r ^ 3 / 2) * ((r + 1 / 10) / D₀))
  have hscaled : Tendsto (fun ξ : ℝ ↦ Real.exp (K * ξ) * barkleyD0BMinus r D₀ ξ)
      atTop (𝓝 (C₁ * (-1) - C₂ * (-1))) := by
    have hrew : (fun ξ : ℝ ↦ Real.exp (K * ξ) * barkleyD0BMinus r D₀ ξ) = fun ξ ↦
        C₁ * (((Real.exp (-(α * barkleyQfPlus r) * ξ) - 1) /
            (1 + Real.exp (-(α * barkleyQfPlus r) * ξ)) ^ 3) *
          (1 / (1 + Real.exp (-(α * barkleyQbPlus r) * ξ)) ^ 2)) -
        C₂ * ((1 / (1 + Real.exp (-(α * barkleyQfPlus r) * ξ)) ^ 2) *
          ((Real.exp (-(α * barkleyQbPlus r) * ξ) - 1) /
            (1 + Real.exp (-(α * barkleyQbPlus r) * ξ)) ^ 3)) := by
      ext ξ
      rw [barkleyD0BMinus_def, barkleySfProfile_eq_exp hr hD₀ ξ,
        deriv_barkleySfProfile_eq_exp hr hD₀ ξ,
        barkleySbProfile_eq_exp hr hD₀ (-ξ), deriv_barkleySbProfile_eq_exp hr hD₀ (-ξ)]
      have ha : -(1 / 2) * Real.sqrt 2 * barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D₀) * ξ =
          -(α * barkleyQfPlus r) * ξ := by dsimp [α]; ring
      have hb : (1 / 2) * Real.sqrt 2 * barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D₀) * (-ξ) =
          -(α * barkleyQbPlus r) * ξ := by dsimp [α]; ring
      have hexpK : Real.exp (K * ξ) * Real.exp (-(α * barkleyQfPlus r) * ξ) *
          Real.exp (-(α * barkleyQbPlus r) * ξ) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add,
          show K * ξ + -(α * barkleyQfPlus r) * ξ + -(α * barkleyQbPlus r) * ξ = 0 by
            dsimp [K]; ring, Real.exp_zero]
      rw [ha, hb]; dsimp [C₁, C₂]
      linear_combination (C₁ * (((Real.exp (-(α * barkleyQfPlus r) * ξ) - 1) /
            (1 + Real.exp (-(α * barkleyQfPlus r) * ξ)) ^ 3) *
          (1 / (1 + Real.exp (-(α * barkleyQbPlus r) * ξ)) ^ 2)) -
        C₂ * ((1 / (1 + Real.exp (-(α * barkleyQfPlus r) * ξ)) ^ 2) *
          ((Real.exp (-(α * barkleyQbPlus r) * ξ) - 1) /
            (1 + Real.exp (-(α * barkleyQbPlus r) * ξ)) ^ 3))) * hexpK
    rw [hrew]
    have ht_rat : ∀ {c : ℝ}, Tendsto (fun ξ ↦ Real.exp (-c * ξ)) atTop (𝓝 0) →
        Tendsto (fun ξ ↦ (Real.exp (-c * ξ) - 1) / (1 + Real.exp (-c * ξ)) ^ 3) atTop (𝓝 (-1)) ∧
        Tendsto (fun ξ ↦ 1 / (1 + Real.exp (-c * ξ)) ^ 2) atTop (𝓝 1) := fun hexp ↦ by
      refine ⟨?_, ?_⟩
      · rw [show (𝓝 (-1 : ℝ)) = 𝓝 ((0 - 1) / (1 + 0) ^ 3) by norm_num]
        exact (hexp.sub (tendsto_const_nhds (x := (1 : ℝ)))).div
          (((tendsto_const_nhds (x := (1 : ℝ))).add hexp).pow 3) (by norm_num)
      · rw [show (𝓝 (1 : ℝ)) = 𝓝 (1 / (1 + 0) ^ 2) by norm_num]
        exact (tendsto_const_nhds (x := (1 : ℝ))).div
          (((tendsto_const_nhds (x := (1 : ℝ))).add hexp).pow 2) (by norm_num)
    obtain ⟨ht1, ht3⟩ := ht_rat hexp_Ef
    obtain ⟨ht4, ht2⟩ := ht_rat hexp_Eb
    simpa using ((tendsto_const_nhds (x := C₁)).mul (ht1.mul ht2)).sub
      ((tendsto_const_nhds (x := C₂)).mul (ht3.mul ht4))
  have hprod := hexp_rate.mul hscaled
  rw [zero_mul] at hprod
  refine hprod.congr fun ξ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]
  congr 2; dsimp [rate]; ring

end Papers.arxiv_2502_08349
