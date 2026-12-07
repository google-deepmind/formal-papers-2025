module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González del Pino, Manuel Jesús
   Castro Díaz, Jorge Macías Sánchez, "Asymptotically well-balanced geostrophic reconstruction
   finite volumes numerical schemes for the 2D rotating NLSWE in spherical coordinates",
   arXiv:2510.16002 (v1), https://arxiv.org/abs/2510.16002. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16002.WellBalancedReconstruction
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Local Second- and Third-Order Geostrophic Equilibrium Approximations

Formalization of Sections 4.2.2 and 4.2.3 of
A. González, M. J. Castro, and J. Macías, *"Asymptotically well-balanced geostrophic reconstruction
finite volumes numerical schemes for the 2D rotating NLSWE in spherical coordinates"*
(`arXiv:2510.16002v1`), under standard Lean axioms.

## Main declarations

- **Second-order local geostrophic equilibrium (Section 4.2.2)**: `localVelTheta2`,
  `localSigmaVelPhi2`, `localEta2`, `localC2`, `localCoeffs2`, `localGeostrophic2_div_zero`,
  `localGeostrophic2_grad_eq`, `localGeostrophic2_cellAvg_stencil5`, `designMatrix2`,
  `rhsVector2`, `leastSquaresObj2`, `normalMatrix2`, `normalMatrix2_eq_diagonal`,
  `localCoeffs2_leastSquares_minimizer`, `localCoeffs2_normalMatrix_cond2`.
- **Third-order local geostrophic equilibrium (Section 4.2.3)**: `localVelTheta3`,
  `localSigmaVelPhi3`, `localEta3`, `localC3`, `localC3Unrepaired`,
  `localC3Unrepaired_gauss2x2_avg_ne`, `IsDivFreeCoeffs3`, `cwenoDivFreeCoeffs3`,
  `cwenoDivFreeCoeffs3_id_of_isDivFree`, `coeffDistSq3`, `localGeostrophic3_div_zero`,
  `localGeostrophic3_grad_eq`, `localGeostrophic3_cellAvg_eq`,
  `localEtaSigma3_gauss2x2_avg_eq`, `cwenoDivFreeCoeffs3_minimizer`, `stencil9OuterOffset`,
  `stencil9Cell_succ_eq_outerOffset`, `evalQuadBasis2D_eq_localGeostrophic3_of_isDivFree`,
  `designMatrix3`, `localGeostrophic3_cellAvg_stencil9`, `normalMatrix3`,
  `normalMatrix3_isotropic_blocks`, `normalMatrix3Cond2`, `normalMatrix3Cond2_halve`,
  `localCoeffs3_normalMatrix_cond2_quadruples`.

## Source correspondence

- `review1_ex_article.tex`:
  - Section 4.2.2: eqs. `(4.7)`–`(4.9)`, least-squares system
    $A X = B$, and condition number $\mathrm{cond}_2(A^T A) = 2$ for $\Delta\theta = \Delta\varphi$.
  - Section 4.2.3: eqs. `(4.10)`–`(4.12)`, 2-point Gauss quadrature
    constant $C$, third-order least-squares normal matrix $A^T A$ and 4-fold growth of
    $\mathrm{cond}_2(A^T A)$ under mesh halving, and CWENO null-divergence coefficient projection.

## Formalization Notes

- **Sign of the second bracketed term in the third-order Gauss quadrature constant $C$**
  (`review1_ex_article.tex`, `arXiv:2510.16002v1`, Section 4.2.3, unnumbered display for $C$
  following `(4.12)`):
  Evaluating the 4-point $2 \times 2$ Gauss quadrature average of
  $\eta^*(\theta, \varphi)\cos\varphi$ from `(4.11)` at
  $(\theta_i \pm \Delta\theta/\sqrt{12},\, \varphi_i \pm \Delta\varphi/\sqrt{12})$ gives
  $C\overline{\sigma}_i - \frac{R f}{216 g}\bigl[\frac{9}{2}(\Delta\varphi^2 u_2 -
  \Delta\theta^2 v_1)(\cos\varphi_+ + \cos\varphi_-) + \sqrt{3}\Delta\varphi(18 u_0 -
  \Delta\varphi^2 u_4)(\cos\varphi_+ - \cos\varphi_-)\bigr] = \eta_{\sigma, i}$.
  Solving for $C$ requires $-\sqrt{3}\Delta\varphi(-18 u_0 + \Delta\varphi^2 u_4)(\cos\varphi_+ -
  \cos\varphi_-)$ (equivalently $+\sqrt{3}\Delta\varphi(18 u_0 - \Delta\varphi^2 u_4)$), whereas
  the display in `arXiv:2510.16002v1` prints
  $+\sqrt{3}\Delta\varphi(-18 u_0 + \Delta\varphi^2 u_4)$.
  `localC3` implements the repaired sign (verified in `localEtaSigma3_gauss2x2_avg_eq`), while
  `localC3Unrepaired` and `localC3Unrepaired_gauss2x2_avg_ne` formalize the literal printed
  expression and its discrepancy on `earthParams`.
-/

public section

namespace Papers.arxiv_2510_16002

open scoped Matrix
open MeasureTheory

/-! ### Section 4.2.2: Second-Order Local Geostrophic Equilibrium -/

section SecondOrderGeostrophic

/-- Second-order local longitudinal velocity approximation
$u_\theta^*(\theta, \varphi) = u_0 + u_1(\theta - \theta_i) + u_2(\varphi - \varphi_i)$. -/
@[expose] noncomputable def localVelTheta2 (u0 u1 u2 θi φi θ φ : ℝ) : ℝ :=
  u0 + u1 * (θ - θi) + u2 * (φ - φi)

theorem localVelTheta2_def (u0 u1 u2 θi φi θ φ : ℝ) :
    localVelTheta2 u0 u1 u2 θi φi θ φ = u0 + u1 * (θ - θi) + u2 * (φ - φi) := rfl

/-- Second-order local $\sigma$-weighted meridional velocity approximation with $v_2 = -u_1$:
$(\sigma u_\varphi^*)(\theta, \varphi) =
v_0 + v_1(\theta - \theta_i) - u_1(\varphi - \varphi_i)$. -/
@[expose] noncomputable def localSigmaVelPhi2 (v0 v1 u1 θi φi θ φ : ℝ) : ℝ :=
  v0 + v1 * (θ - θi) - u1 * (φ - φi)

theorem localSigmaVelPhi2_def (v0 v1 u1 θi φi θ φ : ℝ) :
    localSigmaVelPhi2 v0 v1 u1 θi φi θ φ = v0 + v1 * (θ - θi) - u1 * (φ - φi) := rfl

/-- Second-order local free-surface elevation $\eta^*(\theta, \varphi)$ in geostrophic balance
with $(u_\theta^*, \sigma u_\varphi^*)$ using frozen cell-center Coriolis parameter
$f_i = 2\Omega\sin\varphi_i$. -/
@[expose] noncomputable def localEta2 (P : SphericalParams) (C u0 u1 u2 v0 v1 θi φi θ φ : ℝ) : ℝ :=
  let f := coriolisParam P.Ω φi
  C - (P.R * f / P.g) *
    (u0 * (φ - φi) + (u2 / 2) * (φ - φi) ^ 2 -
      v0 * (θ - θi) - (v1 / 2) * (θ - θi) ^ 2 + u1 * (θ - θi) * (φ - φi))

theorem localEta2_def (P : SphericalParams) (C u0 u1 u2 v0 v1 θi φi θ φ : ℝ) :
    localEta2 P C u0 u1 u2 v0 v1 θi φi θ φ =
      C - (P.R * coriolisParam P.Ω φi / P.g) *
        (u0 * (φ - φi) + (u2 / 2) * (φ - φi) ^ 2 -
          v0 * (θ - θi) - (v1 / 2) * (θ - θi) ^ 2 + u1 * (θ - θi) * (φ - φi)) := rfl

/-- Second-order integration constant $C = \eta_{\sigma, i} / \cos\varphi_i$ matching the midpoint
cell average of $\eta^* \sigma$ on $V_i$. -/
@[expose] noncomputable def localC2 (ησi φi : ℝ) : ℝ :=
  ησi / sigmaCoord φi

theorem localC2_def (ησi φi : ℝ) : localC2 ησi φi = ησi / sigmaCoord φi := rfl

/-- Exact least-squares velocity coefficients $(u_0, u_1, u_2, v_0, v_1)$ on the 5-cell stencil
$\Omega_0, \dots, \Omega_4$ for the second-order local geostrophic reconstruction. -/
@[expose] noncomputable def localCoeffs2 (dθ dφ : ℝ) (uθ σuφ : Fin 5 → ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ :=
  (uθ 0,
   (dθ * (uθ 3 - uθ 2) + dφ * (σuφ 4 - σuφ 1)) / (2 * (dθ ^ 2 + dφ ^ 2)),
   (uθ 1 - uθ 4) / (2 * dφ),
   σuφ 0,
   (σuφ 3 - σuφ 2) / (2 * dθ))

theorem localCoeffs2_def (dθ dφ : ℝ) (uθ σuφ : Fin 5 → ℝ) :
    localCoeffs2 dθ dφ uθ σuφ =
      (uθ 0,
       (dθ * (uθ 3 - uθ 2) + dφ * (σuφ 4 - σuφ 1)) / (2 * (dθ ^ 2 + dφ ^ 2)),
       (uθ 1 - uθ 4) / (2 * dφ),
       σuφ 0,
       (σuφ 3 - σuφ 2) / (2 * dθ)) := rfl

/-- Pointwise null-divergence identity
$\partial_\theta u_\theta^* + \partial_\varphi(\sigma u_\varphi^*) = 0$
for the second-order local velocity field. -/
theorem localGeostrophic2_div_zero (u0 u1 u2 v0 v1 θi φi θ φ : ℝ) :
    deriv (fun θ' ↦ localVelTheta2 u0 u1 u2 θi φi θ' φ) θ +
      deriv (fun φ' ↦ localSigmaVelPhi2 v0 v1 u1 θi φi θ φ') φ = 0 := by
  have h1 : HasDerivAt (fun θ' ↦ localVelTheta2 u0 u1 u2 θi φi θ' φ) u1 θ :=
    (((((hasDerivAt_id' θ).sub_const θi).const_mul u1).const_add u0).add_const
      (u2 * (φ - φi))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [localVelTheta2_def])
      |>.congr_deriv (by ring)
  have h2 : HasDerivAt (fun φ' ↦ localSigmaVelPhi2 v0 v1 u1 θi φi θ φ') (-u1) φ :=
    ((((hasDerivAt_id' φ).sub_const φi).const_mul u1).const_sub
      (v0 + v1 * (θ - θi))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [localSigmaVelPhi2_def])
      |>.congr_deriv (by ring)
  rw [h1.deriv, h2.deriv]; ring

/-- Second-order local geostrophic gradient identities:
$g \partial_\theta \eta^* = R f_i (\sigma u_\varphi^*)$ and
$g \partial_\varphi \eta^* = -R f_i u_\theta^*$ identically on $\mathbb{R} \times \mathbb{R}$,
together with pointwise spherical geostrophic balance `IsSphericalGeostrophicBalanceAt` at
$(\theta_i, \varphi_i)$ whenever $\sigma(\varphi_i) \neq 0$. -/
theorem localGeostrophic2_grad_eq (P : SphericalParams) (C u0 u1 u2 v0 v1 θi φi : ℝ) :
    (∀ θ φ, P.g * deriv (fun θ' ↦ localEta2 P C u0 u1 u2 v0 v1 θi φi θ' φ) θ =
      P.R * coriolisParam P.Ω φi * localSigmaVelPhi2 v0 v1 u1 θi φi θ φ) ∧
    (∀ θ φ, P.g * deriv (fun φ' ↦ localEta2 P C u0 u1 u2 v0 v1 θi φi θ φ') φ =
      -P.R * coriolisParam P.Ω φi * localVelTheta2 u0 u1 u2 θi φi θ φ) ∧
    (sigmaCoord φi ≠ 0 →
      IsSphericalGeostrophicBalanceAt P
        (localEta2 P C u0 u1 u2 v0 v1 θi φi)
        (localVelTheta2 u0 u1 u2 θi φi)
        (fun θ φ ↦ localSigmaVelPhi2 v0 v1 u1 θi φi θ φ / sigmaCoord φ)
        θi φi) := by
  have hg : P.g ≠ 0 := P.g_ne_zero
  have hdθ : ∀ θ φ, HasDerivAt (fun θ' ↦ localEta2 P C u0 u1 u2 v0 v1 θi φi θ' φ)
      ((P.R * coriolisParam P.Ω φi / P.g) * localSigmaVelPhi2 v0 v1 u1 θi φi θ φ) θ := by
    intro θ φ
    have hθ := (hasDerivAt_id' θ).sub_const θi
    have hpoly := (((hθ.const_mul v0).const_sub
      (u0 * (φ - φi) + (u2 / 2) * (φ - φi) ^ 2)).sub
      ((hθ.pow 2).const_mul (v1 / 2))).add ((hθ.const_mul u1).mul_const (φ - φi))
    have htot := (hpoly.const_mul (P.R * coriolisParam P.Ω φi / P.g)).const_sub C
    exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
      rw [localEta2_def])).congr_deriv (by
      rw [localSigmaVelPhi2_def]; push_cast; ring)
  have hdφ : ∀ θ φ, HasDerivAt (fun φ' ↦ localEta2 P C u0 u1 u2 v0 v1 θi φi θ φ')
      (-(P.R * coriolisParam P.Ω φi / P.g) * localVelTheta2 u0 u1 u2 θi φi θ φ) φ := by
    intro θ φ
    have hφ := (hasDerivAt_id' φ).sub_const φi
    have hpoly := (((hφ.const_mul u0).add ((hφ.pow 2).const_mul (u2 / 2))).sub_const
      (v0 * (θ - θi) + (v1 / 2) * (θ - θi) ^ 2)).add (hφ.const_mul (u1 * (θ - θi)))
    have htot := (hpoly.const_mul (P.R * coriolisParam P.Ω φi / P.g)).const_sub C
    exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
      rw [localEta2_def]; ring)).congr_deriv (by
      rw [localVelTheta2_def]; push_cast; ring)
  refine ⟨fun θ φ ↦ ?_, fun θ φ ↦ ?_, fun hσ ↦ ?_⟩
  · rw [(hdθ θ φ).deriv]; field_simp
  · rw [(hdφ θ φ).deriv]; field_simp
  · rw [isSphericalGeostrophicBalanceAt_def]
    have hdiv_φ : deriv (fun φ' ↦ sigmaCoord φ' *
        (localSigmaVelPhi2 v0 v1 u1 θi φi θi φ' / sigmaCoord φ')) φi =
        deriv (fun φ' ↦ localSigmaVelPhi2 v0 v1 u1 θi φi θi φ') φi := by
      refine Filter.EventuallyEq.deriv_eq ?_
      have hcos_cont : ContinuousAt sigmaCoord φi := by
        rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]
        exact Real.continuous_cos.continuousAt
      filter_upwards [hcos_cont.eventually_ne hσ] with φ' hσ'
      exact mul_div_cancel₀ _ hσ'
    refine ⟨?_, ?_, ?_⟩
    · rw [hdiv_φ]
      exact localGeostrophic2_div_zero u0 u1 u2 v0 v1 θi φi θi φi
    · rw [(hdθ θi φi).deriv]
      field_simp
    · rw [(hdφ θi φi).deriv]
      field_simp

/-- Exact 2D Lebesgue cell averages of the second-order local velocity components $u_\theta^*$ and
$\sigma u_\varphi^*$ on all 5 cells $\Omega_0, \Omega_1, \Omega_2, \Omega_3, \Omega_4$ of the
5-cell stencil. -/
theorem localGeostrophic2_cellAvg_stencil5 (u0 u1 u2 v0 v1 θi φi dθ dφ : ℝ)
    (hdθ : 0 < dθ) (hdφ : 0 < dφ) :
    let S := stencil5Cell θi φi dθ dφ
    let uθStar : ℝ × ℝ → ℝ := fun x ↦ localVelTheta2 u0 u1 u2 θi φi x.1 x.2
    let σuφStar : ℝ × ℝ → ℝ := fun x ↦ localSigmaVelPhi2 v0 v1 u1 θi φi x.1 x.2
    (exactCellAvg S 0 uθStar = u0 ∧
     exactCellAvg S 1 uθStar = u0 + u2 * dφ ∧
     exactCellAvg S 2 uθStar = u0 - u1 * dθ ∧
     exactCellAvg S 3 uθStar = u0 + u1 * dθ ∧
     exactCellAvg S 4 uθStar = u0 - u2 * dφ) ∧
    (exactCellAvg S 0 σuφStar = v0 ∧
     exactCellAvg S 1 σuφStar = v0 - u1 * dφ ∧
     exactCellAvg S 2 σuφStar = v0 - v1 * dθ ∧
     exactCellAvg S 3 σuφStar = v0 + v1 * dθ ∧
     exactCellAvg S 4 σuφStar = v0 + u1 * dφ) := by
  intro S uθStar σuφStar
  have hu : uθStar = fun x : ℝ × ℝ ↦ (u0 - u1 * θi - u2 * φi) + u1 * x.1 + u2 * x.2 := by
    ext x; simp only [uθStar, localVelTheta2_def]; ring
  have hv : σuφStar = fun x : ℝ × ℝ ↦ (v0 - v1 * θi + u1 * φi) + v1 * x.1 + (-u1) * x.2 := by
    ext x; simp only [σuφStar, localSigmaVelPhi2_def]; ring
  rw [hu, hv]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [exactCellAvg_rect_affine S 0 hdθ hdφ (stencil5Cell_zero θi φi dθ dφ)]; ring
  · rw [exactCellAvg_rect_affine S 1 hdθ hdφ (stencil5Cell_one θi φi dθ dφ)]; ring
  · rw [exactCellAvg_rect_affine S 2 hdθ hdφ (stencil5Cell_two θi φi dθ dφ)]; ring
  · rw [exactCellAvg_rect_affine S 3 hdθ hdφ (stencil5Cell_three θi φi dθ dφ)]; ring
  · rw [exactCellAvg_rect_affine S 4 hdθ hdφ (stencil5Cell_four θi φi dθ dφ)]; ring
  · rw [exactCellAvg_rect_affine S 0 hdθ hdφ (stencil5Cell_zero θi φi dθ dφ)]; ring
  · rw [exactCellAvg_rect_affine S 1 hdθ hdφ (stencil5Cell_one θi φi dθ dφ)]; ring
  · rw [exactCellAvg_rect_affine S 2 hdθ hdφ (stencil5Cell_two θi φi dθ dφ)]; ring
  · rw [exactCellAvg_rect_affine S 3 hdθ hdφ (stencil5Cell_three θi φi dθ dφ)]; ring
  · rw [exactCellAvg_rect_affine S 4 hdθ hdφ (stencil5Cell_four θi φi dθ dφ)]; ring

/-- Eight-row neighbor least-squares design matrix $A \in \mathbb{R}^{8 \times 3}$ for
$X = (u_1, u_2, v_1)^T$ across the four edge neighbors $\Omega_1, \Omega_2, \Omega_3, \Omega_4$. -/
@[expose] noncomputable def designMatrix2 (dθ dφ : ℝ) : Matrix (Fin 8) (Fin 3) ℝ :=
  ![![0, dφ, 0],
    ![-dθ, 0, 0],
    ![dθ, 0, 0],
    ![0, -dφ, 0],
    ![-dφ, 0, 0],
    ![0, 0, -dθ],
    ![0, 0, dθ],
    ![dφ, 0, 0]]

theorem designMatrix2_def (dθ dφ : ℝ) :
    designMatrix2 dθ dφ =
      ![![0, dφ, 0],
        ![-dθ, 0, 0],
        ![dθ, 0, 0],
        ![0, -dφ, 0],
        ![-dφ, 0, 0],
        ![0, 0, -dθ],
        ![0, 0, dθ],
        ![dφ, 0, 0]] := rfl

/-- Eight-component neighbor velocity difference right-hand side $B \in \mathbb{R}^8$ for the
second-order least-squares system $A X = B$. -/
@[expose] noncomputable def rhsVector2 (uθ σuφ : Fin 5 → ℝ) : Fin 8 → ℝ :=
  ![uθ 1 - uθ 0,
    uθ 2 - uθ 0,
    uθ 3 - uθ 0,
    uθ 4 - uθ 0,
    σuφ 1 - σuφ 0,
    σuφ 2 - σuφ 0,
    σuφ 3 - σuφ 0,
    σuφ 4 - σuφ 0]

theorem rhsVector2_def (uθ σuφ : Fin 5 → ℝ) :
    rhsVector2 uθ σuφ =
      ![uθ 1 - uθ 0,
        uθ 2 - uθ 0,
        uθ 3 - uθ 0,
        uθ 4 - uθ 0,
        σuφ 1 - σuφ 0,
        σuφ 2 - σuφ 0,
        σuφ 3 - σuφ 0,
        σuφ 4 - σuφ 0] := rfl

/-- Sum-of-squares objective $\sum_{k=0}^7 (A X - B)_k^2$ for the 8 neighbor velocity equations. -/
@[expose] noncomputable def leastSquaresObj2 (dθ dφ : ℝ) (uθ σuφ : Fin 5 → ℝ) (X : Fin 3 → ℝ) : ℝ :=
  ∑ k : Fin 8, ((designMatrix2 dθ dφ *ᵥ X - rhsVector2 uθ σuφ) k) ^ 2

theorem leastSquaresObj2_def (dθ dφ : ℝ) (uθ σuφ : Fin 5 → ℝ) (X : Fin 3 → ℝ) :
    leastSquaresObj2 dθ dφ uθ σuφ X =
      ∑ k : Fin 8, ((designMatrix2 dθ dφ *ᵥ X - rhsVector2 uθ σuφ) k) ^ 2 := rfl

/-- Normal matrix $A^T A \in \mathbb{R}^{3 \times 3}$ of the second-order neighbor least-squares
system. -/
@[expose] noncomputable def normalMatrix2 (dθ dφ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (designMatrix2 dθ dφ)ᵀ * designMatrix2 dθ dφ

theorem normalMatrix2_def (dθ dφ : ℝ) :
    normalMatrix2 dθ dφ = (designMatrix2 dθ dφ)ᵀ * designMatrix2 dθ dφ := rfl

/-- Closed-form diagonal evaluation
$A^T A = \mathrm{diag}\bigl(2(\Delta\theta^2 + \Delta\varphi^2),\, 2\Delta\varphi^2,\,
2\Delta\theta^2\bigr)$. -/
theorem normalMatrix2_eq_diagonal (dθ dφ : ℝ) :
    normalMatrix2 dθ dφ = Matrix.diagonal ![2 * (dθ ^ 2 + dφ ^ 2), 2 * dφ ^ 2, 2 * dθ ^ 2] := by
  ext i j
  rw [normalMatrix2_def, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_eight]
  simp only [Matrix.transpose_apply]
  rw [designMatrix2_def]
  revert i j
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val, Fin.succ_ne_zero,
    (Fin.succ_ne_zero _).symm, Fin.succ_inj, reduceIte]
  and_intros <;> ring

private theorem normalEquations2_mulVec (dθ dφ : ℝ) (X : Fin 3 → ℝ) :
    normalMatrix2 dθ dφ *ᵥ X =
      ![2 * (dθ ^ 2 + dφ ^ 2) * X 0, 2 * dφ ^ 2 * X 1, 2 * dθ ^ 2 * X 2] := by
  rw [normalMatrix2_eq_diagonal]
  ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]

private theorem transpose_mulVec_rhsVector2 (dθ dφ : ℝ) (uθ σuφ : Fin 5 → ℝ) :
    (designMatrix2 dθ dφ)ᵀ *ᵥ rhsVector2 uθ σuφ =
      ![dθ * (uθ 3 - uθ 2) + dφ * (σuφ 4 - σuφ 1),
        dφ * (uθ 1 - uθ 4),
        dθ * (σuφ 3 - σuφ 2)] := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  simp only [Matrix.transpose_apply]
  rw [designMatrix2_def, rhsVector2_def]
  revert i
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val]
  and_intros <;> ring

/-- The coefficients $(u_1, u_2, v_1)$ returned by `localCoeffs2` solve the normal equations
$A^T A X = A^T B$ and uniquely minimize the 8-equation neighbor least-squares objective among all
$(u_1, u_2, v_1) \in \mathbb{R}^3$. -/
theorem localCoeffs2_leastSquares_minimizer (dθ dφ : ℝ) (hdθ : dθ ≠ 0) (hdφ : dφ ≠ 0)
    (uθ σuφ : Fin 5 → ℝ) :
    let c := localCoeffs2 dθ dφ uθ σuφ
    let X : Fin 3 → ℝ := ![c.2.1, c.2.2.1, c.2.2.2.2]
    normalMatrix2 dθ dφ *ᵥ X = (designMatrix2 dθ dφ)ᵀ *ᵥ rhsVector2 uθ σuφ ∧
      (∀ Y : Fin 3 → ℝ, leastSquaresObj2 dθ dφ uθ σuφ X ≤ leastSquaresObj2 dθ dφ uθ σuφ Y) ∧
      (∀ Y : Fin 3 → ℝ, leastSquaresObj2 dθ dφ uθ σuφ Y = leastSquaresObj2 dθ dφ uθ σuφ X →
        Y = X) := by
  intro c X
  have hden0 : 2 * (dθ ^ 2 + dφ ^ 2) ≠ 0 := by positivity
  have hnorm : normalMatrix2 dθ dφ *ᵥ X = (designMatrix2 dθ dφ)ᵀ *ᵥ rhsVector2 uθ σuφ := by
    rw [normalEquations2_mulVec dθ dφ X, transpose_mulVec_rhsVector2]
    ext i; fin_cases i <;> simp only [X, c, localCoeffs2_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> field_simp
  have hpyth : ∀ Y : Fin 3 → ℝ,
      leastSquaresObj2 dθ dφ uθ σuφ Y =
        leastSquaresObj2 dθ dφ uθ σuφ X +
          (2 * (dθ ^ 2 + dφ ^ 2) * (Y 0 - X 0) ^ 2 +
           2 * dφ ^ 2 * (Y 1 - X 1) ^ 2 +
           2 * dθ ^ 2 * (Y 2 - X 2) ^ 2) := by
    intro Y
    have h0 : X 0 = (dθ * (uθ 3 - uθ 2) + dφ * (σuφ 4 - σuφ 1)) / (2 * (dθ ^ 2 + dφ ^ 2)) := rfl
    have h1 : X 1 = (uθ 1 - uθ 4) / (2 * dφ) := rfl
    have h2 : X 2 = (σuφ 3 - σuφ 2) / (2 * dθ) := rfl
    simp only [leastSquaresObj2_def, Fin.sum_univ_eight, Pi.sub_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, designMatrix2_def, rhsVector2_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [h0, h1, h2]
    field_simp
    ring
  refine ⟨hnorm, fun Y ↦ ?_, fun Y hEq ↦ ?_⟩
  · rw [hpyth Y]
    have hquad : 0 ≤ 2 * (dθ ^ 2 + dφ ^ 2) * (Y 0 - X 0) ^ 2 +
        2 * dφ ^ 2 * (Y 1 - X 1) ^ 2 + 2 * dθ ^ 2 * (Y 2 - X 2) ^ 2 := by positivity
    linarith
  · rw [hpyth Y] at hEq
    have ht0 : 0 ≤ 2 * (dθ ^ 2 + dφ ^ 2) * (Y 0 - X 0) ^ 2 := by positivity
    have ht1 : 0 ≤ 2 * dφ ^ 2 * (Y 1 - X 1) ^ 2 := by positivity
    have ht2 : 0 ≤ 2 * dθ ^ 2 * (Y 2 - X 2) ^ 2 := by positivity
    have hz0 : 2 * (dθ ^ 2 + dφ ^ 2) * (Y 0 - X 0) ^ 2 = 0 := by linarith
    have hz1 : 2 * dφ ^ 2 * (Y 1 - X 1) ^ 2 = 0 := by linarith
    have hz2 : 2 * dθ ^ 2 * (Y 2 - X 2) ^ 2 = 0 := by linarith
    have hy0 : Y 0 = X 0 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz0).resolve_left hden0))
    have hy1 : Y 1 = X 1 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left (by positivity)))
    have hy2 : Y 2 = X 2 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left (by positivity)))
    ext i; fin_cases i <;> simp [hy0, hy1, hy2]

/-- On isotropic meshes ($0 < \Delta\theta = \Delta\varphi$), the normal matrix
$A^T A = \mathrm{diag}(4\Delta\theta^2, 2\Delta\theta^2, 2\Delta\theta^2)$ is positive definite
with extreme eigenvalues $\lambda_{\max} = 4\Delta\theta^2$ and $\lambda_{\min} = 2\Delta\theta^2$,
giving spectral condition number $\lambda_{\max} / \lambda_{\min} = 2$. -/
theorem localCoeffs2_normalMatrix_cond2 (dθ : ℝ) (hdθ : 0 < dθ) :
    normalMatrix2 dθ dθ = Matrix.diagonal ![4 * dθ ^ 2, 2 * dθ ^ 2, 2 * dθ ^ 2] ∧
      (4 * dθ ^ 2) / (2 * dθ ^ 2) = 2 ∧
      (∀ X : Fin 3 → ℝ,
        (2 * dθ ^ 2) * (∑ i : Fin 3, X i ^ 2) ≤ dotProduct X (normalMatrix2 dθ dθ *ᵥ X) ∧
        dotProduct X (normalMatrix2 dθ dθ *ᵥ X) ≤ (4 * dθ ^ 2) * (∑ i : Fin 3, X i ^ 2)) := by
  have hdθ0 : dθ ≠ 0 := hdθ.ne'
  have hdiag : normalMatrix2 dθ dθ = Matrix.diagonal ![4 * dθ ^ 2, 2 * dθ ^ 2, 2 * dθ ^ 2] := by
    rw [normalMatrix2_eq_diagonal]
    congr 1; ext i; fin_cases i
    · simp; ring
    · simp
    · simp
  refine ⟨hdiag, ?_, fun X ↦ ?_⟩
  · field_simp; norm_num
  · rw [hdiag]
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hsq0 : 0 ≤ X 0 ^ 2 := sq_nonneg (X 0)
    have hsq1 : 0 ≤ X 1 ^ 2 := sq_nonneg (X 1)
    have hsq2 : 0 ≤ X 2 ^ 2 := sq_nonneg (X 2)
    have hd2 : 0 ≤ dθ ^ 2 := sq_nonneg dθ
    constructor <;> nlinarith

end SecondOrderGeostrophic

/-! ### Section 4.2.3: Third-Order Local Geostrophic Equilibrium -/

section ThirdOrderGeostrophic

/-- Third-order local longitudinal velocity approximation in the zero-mean $\mathbb{P}_2$ basis:
$u_\theta^*(\theta, \varphi) = u_0 + u_1(\theta - \theta_i) + u_2(\varphi - \varphi_i) +
u_3\bigl[(\theta - \theta_i)^2 - \frac{\Delta\theta^2}{12}\bigr] +
u_4\bigl[(\varphi - \varphi_i)^2 - \frac{\Delta\varphi^2}{12}\bigr] +
u_5(\theta - \theta_i)(\varphi - \varphi_i)$. -/
@[expose] noncomputable def localVelTheta3 (u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ φ : ℝ) : ℝ :=
  u0 + u1 * (θ - θi) + u2 * (φ - φi) +
    u3 * ((θ - θi) ^ 2 - dθ ^ 2 / 12) +
    u4 * ((φ - φi) ^ 2 - dφ ^ 2 / 12) +
    u5 * (θ - θi) * (φ - φi)

theorem localVelTheta3_def (u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ φ : ℝ) :
    localVelTheta3 u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ φ =
      u0 + u1 * (θ - θi) + u2 * (φ - φi) +
        u3 * ((θ - θi) ^ 2 - dθ ^ 2 / 12) +
        u4 * ((φ - φi) ^ 2 - dφ ^ 2 / 12) +
        u5 * (θ - θi) * (φ - φi) := rfl

/-- Third-order local $\sigma$-weighted meridional velocity approximation enforcing the
null-divergence relations $v_2 = -u_1$, $v_4 = -u_5 / 2$, and $v_5 = -2 u_3$. -/
@[expose] noncomputable def localSigmaVelPhi3 (v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ : ℝ) : ℝ :=
  v0 + v1 * (θ - θi) - u1 * (φ - φi) +
    v3 * ((θ - θi) ^ 2 - dθ ^ 2 / 12) -
    (u5 / 2) * ((φ - φi) ^ 2 - dφ ^ 2 / 12) -
    2 * u3 * (θ - θi) * (φ - φi)

theorem localSigmaVelPhi3_def (v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ : ℝ) :
    localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ =
      v0 + v1 * (θ - θi) - u1 * (φ - φi) +
        v3 * ((θ - θi) ^ 2 - dθ ^ 2 / 12) -
        (u5 / 2) * ((φ - φi) ^ 2 - dφ ^ 2 / 12) -
        2 * u3 * (θ - θi) * (φ - φi) := rfl

/-- Third-order local free-surface elevation $\eta^*(\theta, \varphi)$ in geostrophic balance
with $(u_\theta^*, \sigma u_\varphi^*)$ using frozen cell-center Coriolis parameter
$f_i = 2\Omega\sin\varphi_i$. -/
@[expose] noncomputable def localEta3 (P : SphericalParams)
    (C u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ : ℝ) : ℝ :=
  let f := coriolisParam P.Ω φi
  C - (P.R * f / P.g) *
    ((-v0 + v3 * (dθ ^ 2 / 12) - u5 * (dφ ^ 2 / 24)) * (θ - θi) +
      (u0 - u3 * (dθ ^ 2 / 12) - u4 * (dφ ^ 2 / 12)) * (φ - φi) +
      (u2 / 2) * (φ - φi) ^ 2 - (v1 / 2) * (θ - θi) ^ 2 +
      u1 * (θ - θi) * (φ - φi) - (v3 / 3) * (θ - θi) ^ 3 +
      (u4 / 3) * (φ - φi) ^ 3 + u3 * (θ - θi) ^ 2 * (φ - φi) +
      (u5 / 2) * (θ - θi) * (φ - φi) ^ 2)

theorem localEta3_def (P : SphericalParams)
    (C u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ : ℝ) :
    localEta3 P C u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ =
      C - (P.R * coriolisParam P.Ω φi / P.g) *
        ((-v0 + v3 * (dθ ^ 2 / 12) - u5 * (dφ ^ 2 / 24)) * (θ - θi) +
          (u0 - u3 * (dθ ^ 2 / 12) - u4 * (dφ ^ 2 / 12)) * (φ - φi) +
          (u2 / 2) * (φ - φi) ^ 2 - (v1 / 2) * (θ - θi) ^ 2 +
          u1 * (θ - θi) * (φ - φi) - (v3 / 3) * (θ - θi) ^ 3 +
          (u4 / 3) * (φ - φi) ^ 3 + u3 * (θ - θi) ^ 2 * (φ - φi) +
          (u5 / 2) * (θ - θi) * (φ - φi) ^ 2) := rfl

/-- Integration constant $C$ for the third-order local free surface $\eta^*$ determined by
requiring the 4-point $2 \times 2$ Gauss quadrature average of $\eta^*(\theta, \varphi)\cos\varphi$
on $V_i$ to equal $\eta_{\sigma, i}$ (incorporating the repaired minus sign on the
$\sqrt{3}\Delta\varphi(-18 u_0 + \Delta\varphi^2 u_4)(\cos\varphi_+ - \cos\varphi_-)$ term). -/
@[expose] noncomputable def localC3 (P : SphericalParams)
    (ησi σbar u0 u2 u4 v1 φi dθ dφ : ℝ) : ℝ :=
  let f := coriolisParam P.Ω φi
  let φPlus := φi + dφ / Real.sqrt 12
  let φMinus := φi - dφ / Real.sqrt 12
  ησi / σbar + (P.R * f / (216 * P.g * σbar)) *
    ((9 / 2) * (dφ ^ 2 * u2 - dθ ^ 2 * v1) * (Real.cos φPlus + Real.cos φMinus) -
      Real.sqrt 3 * dφ * (-18 * u0 + dφ ^ 2 * u4) * (Real.cos φPlus - Real.cos φMinus))

theorem localC3_def (P : SphericalParams) (ησi σbar u0 u2 u4 v1 φi dθ dφ : ℝ) :
    localC3 P ησi σbar u0 u2 u4 v1 φi dθ dφ =
      ησi / σbar + (P.R * coriolisParam P.Ω φi / (216 * P.g * σbar)) *
        ((9 / 2) * (dφ ^ 2 * u2 - dθ ^ 2 * v1) *
            (Real.cos (φi + dφ / Real.sqrt 12) + Real.cos (φi - dφ / Real.sqrt 12)) -
          Real.sqrt 3 * dφ * (-18 * u0 + dφ ^ 2 * u4) *
            (Real.cos (φi + dφ / Real.sqrt 12) - Real.cos (φi - dφ / Real.sqrt 12))) := rfl

/-- Literal printed expression for $C$ in Section 4.2.3 of `arXiv:2510.16002v1` (with `+` before
$\sqrt{3}\Delta\varphi(-18 u_0 + \Delta\varphi^2 u_4)$), recorded to witness the sign discrepancy in
`localC3Unrepaired_gauss2x2_avg_ne`. -/
@[expose] noncomputable def localC3Unrepaired (P : SphericalParams)
    (ησi σbar u0 u2 u4 v1 φi dθ dφ : ℝ) : ℝ :=
  let f := coriolisParam P.Ω φi
  let φPlus := φi + dφ / Real.sqrt 12
  let φMinus := φi - dφ / Real.sqrt 12
  ησi / σbar + (P.R * f / (216 * P.g * σbar)) *
    ((9 / 2) * (dφ ^ 2 * u2 - dθ ^ 2 * v1) * (Real.cos φPlus + Real.cos φMinus) +
      Real.sqrt 3 * dφ * (-18 * u0 + dφ ^ 2 * u4) * (Real.cos φPlus - Real.cos φMinus))

/-- Third-order null-divergence coefficient constraints
$v_2 = -u_1$, $v_4 = -u_5 / 2$, $v_5 = -2 u_3$. -/
def IsDivFreeCoeffs3 (u v : Fin 6 → ℝ) : Prop :=
  v 2 = -u 1 ∧ v 4 = -(u 5 / 2) ∧ v 5 = -2 * u 3

@[grind =] theorem isDivFreeCoeffs3_iff (u v : Fin 6 → ℝ) :
    IsDivFreeCoeffs3 u v ↔ v 2 = -u 1 ∧ v 4 = -(u 5 / 2) ∧ v 5 = -2 * u 3 := Iff.rfl

/-- Abstract third-order null-divergence approximation criterion (Section 4.2.3 of
`arXiv:2510.16002v1`): given unconstrained quadratic velocity coefficients `(u', v')`,
`proj u' v'` keeps the six coefficients not involved in `IsDivFreeCoeffs3`
($u_0 = u'_0, u_2 = u'_2, u_4 = u'_4, v_0 = v'_0, v_1 = v'_1, v_3 = v'_3$), enforces
`IsDivFreeCoeffs3`, and preserves approximation errors around any divergence-free `(u0, v0)`
with stability factor `L ≥ 0`. -/
@[expose] def IsDivFreeProjection3
    (proj : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 6 → ℝ) × (Fin 6 → ℝ)) : Prop :=
  (∀ u' v' : Fin 6 → ℝ,
    (proj u' v').1 0 = u' 0 ∧ (proj u' v').1 2 = u' 2 ∧ (proj u' v').1 4 = u' 4 ∧
    (proj u' v').2 0 = v' 0 ∧ (proj u' v').2 1 = v' 1 ∧ (proj u' v').2 3 = v' 3) ∧
  (∀ u' v' : Fin 6 → ℝ, IsDivFreeCoeffs3 (proj u' v').1 (proj u' v').2) ∧
  (∃ L : ℝ, 0 ≤ L ∧ ∀ (u' v' u0 v0 : Fin 6 → ℝ), IsDivFreeCoeffs3 u0 v0 →
    ∀ e0 e1 e2 : ℝ,
      |u' 0 - u0 0| ≤ e0 → |v' 0 - v0 0| ≤ e0 →
      |u' 1 - u0 1| ≤ e1 → |u' 2 - u0 2| ≤ e1 →
      |v' 1 - v0 1| ≤ e1 → |v' 2 - v0 2| ≤ e1 →
      |u' 3 - u0 3| ≤ e2 → |u' 4 - u0 4| ≤ e2 → |u' 5 - u0 5| ≤ e2 →
      |v' 3 - v0 3| ≤ e2 → |v' 4 - v0 4| ≤ e2 → |v' 5 - v0 5| ≤ e2 →
      let uR := (proj u' v').1
      let vR := (proj u' v').2
      (|uR 0 - u0 0| ≤ e0 ∧ |vR 0 - v0 0| ≤ e0) ∧
      (|uR 1 - u0 1| ≤ L * e1 ∧ |uR 2 - u0 2| ≤ L * e1 ∧
       |vR 1 - v0 1| ≤ L * e1 ∧ |vR 2 - v0 2| ≤ L * e1) ∧
      (|uR 3 - u0 3| ≤ L * e2 ∧ |uR 4 - u0 4| ≤ L * e2 ∧ |uR 5 - u0 5| ≤ L * e2 ∧
       |vR 3 - v0 3| ≤ L * e2 ∧ |vR 4 - v0 4| ≤ L * e2 ∧ |vR 5 - v0 5| ≤ L * e2))

theorem IsDivFreeProjection3.zero_eq
    {proj : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 6 → ℝ) × (Fin 6 → ℝ)}
    (hp : IsDivFreeProjection3 proj) : proj 0 0 = (0, 0) := by
  obtain ⟨L, _, hL⟩ := hp.2.2
  have hdiv0 : IsDivFreeCoeffs3 0 0 := by rw [isDivFreeCoeffs3_iff]; norm_num
  have hb := hL 0 0 0 0 hdiv0 0 0 0
  simp only [Pi.zero_apply, sub_zero, abs_zero, le_refl, mul_zero, forall_const] at hb
  ext i <;> fin_cases i
  · exact abs_nonpos_iff.mp hb.1.1
  · exact abs_nonpos_iff.mp hb.2.1.1
  · exact abs_nonpos_iff.mp hb.2.1.2.1
  · exact abs_nonpos_iff.mp hb.2.2.1
  · exact abs_nonpos_iff.mp hb.2.2.2.1
  · exact abs_nonpos_iff.mp hb.2.2.2.2.1
  · exact abs_nonpos_iff.mp hb.1.2
  · exact abs_nonpos_iff.mp hb.2.1.2.2.1
  · exact abs_nonpos_iff.mp hb.2.1.2.2.2
  · exact abs_nonpos_iff.mp hb.2.2.2.2.2.1
  · exact abs_nonpos_iff.mp hb.2.2.2.2.2.2.1
  · exact abs_nonpos_iff.mp hb.2.2.2.2.2.2.2


/-- Orthogonal $\ell^2$ projection of unconstrained quadratic velocity coefficients
$(u'_0,\dots,u'_5, v'_0,\dots,v'_5)$ onto the null-divergence subspace `IsDivFreeCoeffs3`,
preserving $u_0 = u'_0, u_2 = u'_2, u_4 = u'_4, v_0 = v'_0, v_1 = v'_1, v_3 = v'_3$ and
projecting $(u_1, v_2)$, $(u_3, v_5)$, and $(u_5, v_4)$ orthogonally onto $v_2 = -u_1$,
$v_5 = -2 u_3$, and $v_4 = -u_5 / 2$. -/
@[expose] noncomputable def cwenoDivFreeCoeffs3 (u' v' : Fin 6 → ℝ) : (Fin 6 → ℝ) × (Fin 6 → ℝ) :=
  (![u' 0, (u' 1 - v' 2) / 2, u' 2, (u' 3 - 2 * v' 5) / 5, u' 4, (4 * u' 5 - 2 * v' 4) / 5],
   ![v' 0, v' 1, (v' 2 - u' 1) / 2, v' 3, (v' 4 - 2 * u' 5) / 5, -(2 * (u' 3 - 2 * v' 5) / 5)])

theorem cwenoDivFreeCoeffs3_def (u' v' : Fin 6 → ℝ) :
    cwenoDivFreeCoeffs3 u' v' =
      (![u' 0, (u' 1 - v' 2) / 2, u' 2, (u' 3 - 2 * v' 5) / 5, u' 4, (4 * u' 5 - 2 * v' 4) / 5],
       ![v' 0, v' 1, (v' 2 - u' 1) / 2, v' 3, (v' 4 - 2 * u' 5) / 5,
         -(2 * (u' 3 - 2 * v' 5) / 5)]) := rfl

/-- Squared $\ell^2$ distance between two pairs of quadratic velocity coefficient tuples
`(u, v)` and `(u', v')` in $\mathbb{R}^6 \times \mathbb{R}^6$. -/
@[expose] noncomputable def coeffDistSq3 (u v u' v' : Fin 6 → ℝ) : ℝ :=
  ∑ k : Fin 6, (u k - u' k) ^ 2 + ∑ k : Fin 6, (v k - v' k) ^ 2

theorem coeffDistSq3_def (u v u' v' : Fin 6 → ℝ) :
    coeffDistSq3 u v u' v' =
      ∑ k : Fin 6, (u k - u' k) ^ 2 + ∑ k : Fin 6, (v k - v' k) ^ 2 := rfl

/-- Pointwise null-divergence identity
$\partial_\theta u_\theta^* + \partial_\varphi(\sigma u_\varphi^*) = 0$
for the third-order local velocity field. -/
theorem localGeostrophic3_div_zero (u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ : ℝ) :
    deriv (fun θ' ↦ localVelTheta3 u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ' φ) θ +
      deriv (fun φ' ↦ localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ') φ = 0 := by
  have hθ := (hasDerivAt_id' θ).sub_const θi
  have hd1 : HasDerivAt (fun θ' ↦ localVelTheta3 u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ' φ)
      (u1 + 2 * u3 * (θ - θi) + u5 * (φ - φi)) θ := by
    have h := (((((hθ.const_mul u1).const_add u0).add_const (u2 * (φ - φi))).add
      (((hθ.pow 2).sub_const (dθ ^ 2 / 12)).const_mul u3)).add_const
      (u4 * ((φ - φi) ^ 2 - dφ ^ 2 / 12))).add ((hθ.const_mul u5).mul_const (φ - φi))
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
      rw [localVelTheta3_def])).congr_deriv (by push_cast; ring)
  have hφ := (hasDerivAt_id' φ).sub_const φi
  have hd2 : HasDerivAt (fun φ' ↦ localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ')
      (-u1 - u5 * (φ - φi) - 2 * u3 * (θ - θi)) φ := by
    have h := (((((hφ.const_mul u1).const_sub (v0 + v1 * (θ - θi))).add_const
      (v3 * ((θ - θi) ^ 2 - dθ ^ 2 / 12))).sub
      (((hφ.pow 2).sub_const (dφ ^ 2 / 12)).const_mul (u5 / 2))).sub
      (hφ.const_mul (2 * u3 * (θ - θi))))
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
      rw [localSigmaVelPhi3_def])).congr_deriv (by push_cast; ring)
  rw [hd1.deriv, hd2.deriv]; ring

/-- Third-order local geostrophic gradient identities:
$g \partial_\theta \eta^* = R f_i (\sigma u_\varphi^*)$ and
$g \partial_\varphi \eta^* = -R f_i u_\theta^*$ identically on $\mathbb{R} \times \mathbb{R}$,
together with pointwise spherical geostrophic balance `IsSphericalGeostrophicBalanceAt` at
$(\theta_i, \varphi_i)$ whenever $\sigma(\varphi_i) \neq 0$. -/
theorem localGeostrophic3_grad_eq (P : SphericalParams)
    (C u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) :
    (∀ θ φ, P.g * deriv (fun θ' ↦
        localEta3 P C u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ' φ) θ =
      P.R * coriolisParam P.Ω φi *
        localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ) ∧
    (∀ θ φ, P.g * deriv (fun φ' ↦
        localEta3 P C u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ') φ =
      -P.R * coriolisParam P.Ω φi *
        localVelTheta3 u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ φ) ∧
    (sigmaCoord φi ≠ 0 →
      IsSphericalGeostrophicBalanceAt P
        (localEta3 P C u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ)
        (localVelTheta3 u0 u1 u2 u3 u4 u5 θi φi dθ dφ)
        (fun θ φ ↦ localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ / sigmaCoord φ)
        θi φi) := by
  have hg : P.g ≠ 0 := P.g_ne_zero
  have hdθ : ∀ θ φ, HasDerivAt
      (fun θ' ↦ localEta3 P C u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ' φ)
      ((P.R * coriolisParam P.Ω φi / P.g) *
        localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ) θ := by
    intro θ φ
    have hθ := (hasDerivAt_id' θ).sub_const θi
    have hpoly := (((((((hθ.const_mul
        (-v0 + v3 * (dθ ^ 2 / 12) - u5 * (dφ ^ 2 / 24))).add_const
      ((u0 - u3 * (dθ ^ 2 / 12) - u4 * (dφ ^ 2 / 12)) * (φ - φi) +
        (u2 / 2) * (φ - φi) ^ 2)).sub
      ((hθ.pow 2).const_mul (v1 / 2))).add
      ((hθ.const_mul u1).mul_const (φ - φi))).sub
      ((hθ.pow 3).const_mul (v3 / 3))).add_const
      ((u4 / 3) * (φ - φi) ^ 3)).add
      (((hθ.pow 2).const_mul u3).mul_const (φ - φi))).add
      ((hθ.const_mul (u5 / 2)).mul_const ((φ - φi) ^ 2))
    have htot := (hpoly.const_mul (P.R * coriolisParam P.Ω φi / P.g)).const_sub C
    exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
      rw [localEta3_def]; ring)).congr_deriv (by
      rw [localSigmaVelPhi3_def]; push_cast; ring)
  have hdφ : ∀ θ φ, HasDerivAt
      (fun φ' ↦ localEta3 P C u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ')
      (-(P.R * coriolisParam P.Ω φi / P.g) *
        localVelTheta3 u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ φ) φ := by
    intro θ φ
    have hφ := (hasDerivAt_id' φ).sub_const φi
    have hpoly := ((((((((hφ.const_mul
        (u0 - u3 * (dθ ^ 2 / 12) - u4 * (dφ ^ 2 / 12))).const_add
      ((-v0 + v3 * (dθ ^ 2 / 12) - u5 * (dφ ^ 2 / 24)) * (θ - θi))).add
      ((hφ.pow 2).const_mul (u2 / 2))).sub_const
      ((v1 / 2) * (θ - θi) ^ 2)).add
      (hφ.const_mul (u1 * (θ - θi)))).sub_const
      ((v3 / 3) * (θ - θi) ^ 3)).add
      ((hφ.pow 3).const_mul (u4 / 3))).add
      (hφ.const_mul (u3 * (θ - θi) ^ 2))).add
      ((hφ.pow 2).const_mul ((u5 / 2) * (θ - θi)))
    have htot := (hpoly.const_mul (P.R * coriolisParam P.Ω φi / P.g)).const_sub C
    exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
      rw [localEta3_def])).congr_deriv (by
      rw [localVelTheta3_def]; push_cast; ring)
  refine ⟨fun θ φ ↦ ?_, fun θ φ ↦ ?_, fun hσ ↦ ?_⟩
  · rw [(hdθ θ φ).deriv]; field_simp
  · rw [(hdφ θ φ).deriv]; field_simp
  · rw [isSphericalGeostrophicBalanceAt_def]
    have hdiv_φ : deriv (fun φ' ↦ sigmaCoord φ' *
        (localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ θi φ' / sigmaCoord φ')) φi =
        deriv (fun φ' ↦ localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ θi φ') φi := by
      refine Filter.EventuallyEq.deriv_eq ?_
      have hcos_cont : ContinuousAt sigmaCoord φi := by
        rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]
        exact Real.continuous_cos.continuousAt
      filter_upwards [hcos_cont.eventually_ne hσ] with φ' hσ'
      exact mul_div_cancel₀ _ hσ'
    refine ⟨?_, ?_, ?_⟩
    · rw [hdiv_φ]
      exact localGeostrophic3_div_zero u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θi φi
    · rw [(hdθ θi φi).deriv]
      field_simp
    · rw [(hdφ θi φi).deriv]
      field_simp

/-- Zero-mean property of the five non-constant $\mathbb{P}_2$ basis elements on
$V_i = [\theta_i - \Delta\theta/2, \theta_i + \Delta\theta/2] \times
       [\varphi_i - \Delta\varphi/2, \varphi_i + \Delta\varphi/2]$
and exact cell-average preservation for $u_\theta^*$ and $\sigma u_\varphi^*$ over $V_i$. -/
theorem localGeostrophic3_cellAvg_eq (u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) :
    ((∫ θ in (θi - dθ / 2)..(θi + dθ / 2), ∫ _φ in (φi - dφ / 2)..(φi + dφ / 2), (θ - θi)) = 0 ∧
     (∫ _θ in (θi - dθ / 2)..(θi + dθ / 2), ∫ φ in (φi - dφ / 2)..(φi + dφ / 2), (φ - φi)) = 0 ∧
     (∫ θ in (θi - dθ / 2)..(θi + dθ / 2), ∫ _φ in (φi - dφ / 2)..(φi + dφ / 2),
       ((θ - θi) ^ 2 - dθ ^ 2 / 12)) = 0 ∧
     (∫ _θ in (θi - dθ / 2)..(θi + dθ / 2), ∫ φ in (φi - dφ / 2)..(φi + dφ / 2),
       ((φ - φi) ^ 2 - dφ ^ 2 / 12)) = 0 ∧
     (∫ θ in (θi - dθ / 2)..(θi + dθ / 2), ∫ φ in (φi - dφ / 2)..(φi + dφ / 2),
       (θ - θi) * (φ - φi)) = 0) ∧
    (0 < dθ → 0 < dφ →
      exactCellAvg (fun _ : Unit ↦ rectCellSet θi φi dθ dφ) ()
          (fun x ↦ localVelTheta3 u0 u1 u2 u3 u4 u5 θi φi dθ dφ x.1 x.2) = u0 ∧
      exactCellAvg (fun _ : Unit ↦ rectCellSet θi φi dθ dφ) ()
          (fun x ↦ localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ x.1 x.2) = v0) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun hdθ hdφ ↦ ?_⟩
  · simpa using rect_integral_shifted_quad θi φi dθ dφ 0 1 0 0 0 0
  · simpa using rect_integral_shifted_quad θi φi dθ dφ 0 0 1 0 0 0
  · simpa using rect_integral_shifted_quad θi φi dθ dφ 0 0 0 1 0 0
  · simpa using rect_integral_shifted_quad θi φi dθ dφ 0 0 0 0 1 0
  · simpa using rect_integral_shifted_quad θi φi dθ dφ 0 0 0 0 0 1
  · have hd : dθ * dφ ≠ 0 := (mul_pos hdθ hdφ).ne'
    set V1 : Unit → Set (ℝ × ℝ) := fun _ ↦ rectCellSet θi φi dθ dφ
    constructor
    · rw [exactCellAvg_rectCellSet_eq V1 () hdθ hdφ rfl _
        (by simp only [localVelTheta3_def]; fun_prop)]
      have hexpU : ∀ θ φ : ℝ,
          localVelTheta3 u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ φ =
            u0 + u1 * (θ - θi) + u2 * (φ - φi) +
              u3 * ((θ - θi) ^ 2 - dθ ^ 2 / 12) + u4 * ((φ - φi) ^ 2 - dφ ^ 2 / 12) +
              u5 * ((θ - θi) * (φ - φi)) := fun θ φ ↦ by
        simp only [localVelTheta3_def]; ring
      simp_rw [hexpU, rect_integral_shifted_quad]
      field_simp
    · rw [exactCellAvg_rectCellSet_eq V1 () hdθ hdφ rfl _
        (by simp only [localSigmaVelPhi3_def]; fun_prop)]
      have hexp : ∀ θ φ : ℝ,
          localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ =
            v0 + v1 * (θ - θi) + (-u1) * (φ - φi) +
              v3 * ((θ - θi) ^ 2 - dθ ^ 2 / 12) + (-u5 / 2) * ((φ - φi) ^ 2 - dφ ^ 2 / 12) +
              (-2 * u3) * ((θ - θi) * (φ - φi)) := fun θ φ ↦ by
        simp only [localSigmaVelPhi3_def]; ring
      simp_rw [hexp, rect_integral_shifted_quad]
      field_simp

private theorem localEta3_gauss2x2_eval (P : SphericalParams)
    (C u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) :
    let θMinus := θi - dθ / Real.sqrt 12
    let θPlus := θi + dθ / Real.sqrt 12
    let φMinus := φi - dφ / Real.sqrt 12
    let φPlus := φi + dφ / Real.sqrt 12
    let ηStar := localEta3 P C u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ
    (1 / 4 : ℝ) *
      (ηStar θMinus φMinus * Real.cos φMinus + ηStar θMinus φPlus * Real.cos φPlus +
       ηStar θPlus φMinus * Real.cos φMinus + ηStar θPlus φPlus * Real.cos φPlus) =
    C * ((Real.cos φPlus + Real.cos φMinus) / 2) -
      (P.R * coriolisParam P.Ω φi / (216 * P.g)) *
        ((9 / 2) * (dφ ^ 2 * u2 - dθ ^ 2 * v1) * (Real.cos φPlus + Real.cos φMinus) +
          Real.sqrt 3 * dφ * (18 * u0 - dφ ^ 2 * u4) * (Real.cos φPlus - Real.cos φMinus)) := by
  intro θMinus θPlus φMinus φPlus ηStar
  have hs12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hg_ne : P.g ≠ 0 := P.g_ne_zero
  set cPlus := Real.cos φPlus
  set cMinus := Real.cos φMinus
  simp only [ηStar, localEta3_def]
  change (1 / 4 : ℝ) * _ = _
  simp only [θMinus, θPlus, φMinus, φPlus, add_sub_cancel_left, sub_sub_cancel_left, hs12]
  field_simp
  ring_nf
  rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 * Real.sqrt 3 ^ 2 by ring,
      show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, hs3_sq]
  ring

/-- With `C = localC3 P ησi σbar u0 u2 u4 v1 θi φi dθ dφ` where
$\overline{\sigma} = \frac{1}{2}(\cos(\varphi_i + \Delta\varphi/\sqrt{12}) +
\cos(\varphi_i - \Delta\varphi/\sqrt{12})) \neq 0$, the 4-point $2 \times 2$ Gauss quadrature
average of $\eta^*(\theta, \varphi)\cos(\varphi)$ over $V_i$ equals $\eta_{\sigma, i}$
identically. -/
theorem localEtaSigma3_gauss2x2_avg_eq (P : SphericalParams)
    (ησi u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ)
    (hσ : (Real.cos (φi + dφ / Real.sqrt 12) +
      Real.cos (φi - dφ / Real.sqrt 12)) / 2 ≠ 0) :
    let σbar := (Real.cos (φi + dφ / Real.sqrt 12) +
      Real.cos (φi - dφ / Real.sqrt 12)) / 2
    let C := localC3 P ησi σbar u0 u2 u4 v1 φi dθ dφ
    let ηStar := localEta3 P C u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ
    let θMinus := θi - dθ / Real.sqrt 12
    let θPlus := θi + dθ / Real.sqrt 12
    let φMinus := φi - dφ / Real.sqrt 12
    let φPlus := φi + dφ / Real.sqrt 12
    (1 / 4 : ℝ) *
      (ηStar θMinus φMinus * Real.cos φMinus +
       ηStar θMinus φPlus * Real.cos φPlus +
       ηStar θPlus φMinus * Real.cos φMinus +
       ηStar θPlus φPlus * Real.cos φPlus) = ησi := by
  intro σbar C ηStar θMinus θPlus φMinus φPlus
  rw [localEta3_gauss2x2_eval]
  simp only [C, localC3_def, σbar]
  set cPlus := Real.cos (φi + dφ / Real.sqrt 12)
  set cMinus := Real.cos (φi - dφ / Real.sqrt 12)
  have hg_ne : P.g ≠ 0 := P.g_ne_zero
  have hsum_ne : cPlus + cMinus ≠ 0 := by
    intro h; apply hσ; rw [h, zero_div]
  field_simp
  ring

/-- Counterexample witnessing the sign discrepancy in the printed formula `localC3Unrepaired` from
Section 4.2.3 of `arXiv:2510.16002v1`: on `earthParams` at mid-latitude $\varphi_i = \pi / 4$
with $\Delta\theta = \Delta\varphi = \pi / 180$ and unit zonal velocity $u_0 = 1$, the 4-point
$2 \times 2$ Gauss quadrature average of $\eta_{\mathrm{unrep}}^*(\theta, \varphi)\cos\varphi$
fails to equal $\eta_{\sigma, i} = 0$. -/
theorem localC3Unrepaired_gauss2x2_avg_ne :
    let P := earthParams
    let θi : ℝ := 0
    let φi : ℝ := Real.pi / 4
    let dθ : ℝ := Real.pi / 180
    let dφ : ℝ := Real.pi / 180
    let σbar := (Real.cos (φi + dφ / Real.sqrt 12) +
      Real.cos (φi - dφ / Real.sqrt 12)) / 2
    let C := localC3Unrepaired P 0 σbar 1 0 0 0 φi dθ dφ
    let ηStar := localEta3 P C 1 0 0 0 0 0 0 0 0 θi φi dθ dφ
    let θMinus := θi - dθ / Real.sqrt 12
    let θPlus := θi + dθ / Real.sqrt 12
    let φMinus := φi - dφ / Real.sqrt 12
    let φPlus := φi + dφ / Real.sqrt 12
    (1 / 4 : ℝ) *
      (ηStar θMinus φMinus * Real.cos φMinus +
       ηStar θMinus φPlus * Real.cos φPlus +
       ηStar θPlus φMinus * Real.cos φMinus +
       ηStar θPlus φPlus * Real.cos φPlus) ≠ 0 := by
  intro P θi φi dθ dφ σbar C ηStar θMinus θPlus φMinus φPlus
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hs12_gt : (1 : ℝ) < Real.sqrt 12 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hdiv_pos : 0 < dφ / Real.sqrt 12 := by dsimp [dφ]; positivity
  have hdiv_lt : dφ / Real.sqrt 12 < Real.pi / 4 := by
    dsimp [dφ]
    have h1 : Real.pi / 180 / Real.sqrt 12 < Real.pi / 180 := div_lt_self (by positivity) hs12_gt
    linarith
  have hφPlus_pos : 0 < φPlus := by dsimp [φPlus, φi]; linarith
  have hφPlus_lt : φPlus < Real.pi / 2 := by dsimp [φPlus, φi]; linarith
  have hφMinus_pos : 0 < φMinus := by dsimp [φMinus, φi]; linarith
  have hφMinus_lt : φMinus < Real.pi / 2 := by dsimp [φMinus, φi]; linarith
  have hcos_plus_pos : 0 < Real.cos φPlus :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hφPlus_lt⟩
  have hcos_minus_pos : 0 < Real.cos φMinus :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hφMinus_lt⟩
  have hσ_ne : σbar ≠ 0 := by
    dsimp [σbar, φPlus, φMinus] at hcos_plus_pos hcos_minus_pos ⊢
    linarith
  have hcos_diff_ne : Real.cos φPlus - Real.cos φMinus ≠ 0 := by
    apply sub_ne_zero.mpr
    exact Real.strictAntiOn_cos.injOn.ne
      ⟨hφPlus_pos.le, by linarith⟩
      ⟨hφMinus_pos.le, by linarith⟩
      (by intro h; dsimp [φPlus, φMinus] at h; linarith)
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hsin_pos : 0 < Real.sin φi := by
    dsimp [φi]; rw [Real.sin_pi_div_four]; positivity
  have hf_ne : coriolisParam P.Ω φi ≠ 0 := by
    rw [coriolisParam_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by norm_num [P])) hsin_pos.ne'
  have hg_ne : P.g ≠ 0 := P.g_ne_zero
  have hval : (1 / 4 : ℝ) *
      (ηStar θMinus φMinus * Real.cos φMinus +
       ηStar θMinus φPlus * Real.cos φPlus +
       ηStar θPlus φMinus * Real.cos φMinus +
       ηStar θPlus φPlus * Real.cos φPlus) =
      -(P.R * coriolisParam P.Ω φi / (6 * P.g)) * Real.sqrt 3 * dφ *
        (Real.cos φPlus - Real.cos φMinus) := by
    rw [localEta3_gauss2x2_eval]
    dsimp only [φPlus, φMinus]
    simp only [C, localC3Unrepaired, σbar]
    set cPlus := Real.cos (φi + dφ / Real.sqrt 12)
    set cMinus := Real.cos (φi - dφ / Real.sqrt 12)
    have hsum_ne : cPlus + cMinus ≠ 0 := by
      intro h; apply hσ_ne; change (cPlus + cMinus) / 2 = 0; rw [h, zero_div]
    field_simp
    ring
  rw [hval]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero P.R_ne_zero hf_ne)
      (mul_ne_zero (by norm_num) P.g_ne_zero))) hs3_ne) (by dsimp [dφ]; positivity))
    hcos_diff_ne

/-- `cwenoDivFreeCoeffs3 u' v'` satisfies the third-order null-divergence conditions
`IsDivFreeCoeffs3` and uniquely minimizes the squared $\ell^2$ distance to `(u', v')` among all
coefficient pairs `(u, v)` satisfying `IsDivFreeCoeffs3`. -/
theorem cwenoDivFreeCoeffs3_minimizer (u' v' : Fin 6 → ℝ) :
    let res := cwenoDivFreeCoeffs3 u' v'
    IsDivFreeCoeffs3 res.1 res.2 ∧
      (∀ u v : Fin 6 → ℝ, IsDivFreeCoeffs3 u v →
        coeffDistSq3 res.1 res.2 u' v' ≤ coeffDistSq3 u v u' v') ∧
      (∀ u v : Fin 6 → ℝ, IsDivFreeCoeffs3 u v →
        coeffDistSq3 u v u' v' = coeffDistSq3 res.1 res.2 u' v' →
        u = res.1 ∧ v = res.2) := by
  intro res
  have hdiv : IsDivFreeCoeffs3 res.1 res.2 := by
    rw [isDivFreeCoeffs3_iff]
    simp only [res, cwenoDivFreeCoeffs3_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have hpyth : ∀ u v : Fin 6 → ℝ, IsDivFreeCoeffs3 u v →
      coeffDistSq3 u v u' v' = coeffDistSq3 res.1 res.2 u' v' +
        ((u 0 - res.1 0) ^ 2 + 2 * (u 1 - res.1 1) ^ 2 + (u 2 - res.1 2) ^ 2 +
         5 * (u 3 - res.1 3) ^ 2 + (u 4 - res.1 4) ^ 2 + (5 / 4 : ℝ) * (u 5 - res.1 5) ^ 2 +
         (v 0 - res.2 0) ^ 2 + (v 1 - res.2 1) ^ 2 + (v 3 - res.2 3) ^ 2) := by
    intro u v huv
    rw [isDivFreeCoeffs3_iff] at huv
    rcases huv with ⟨hv2, hv4, hv5⟩
    simp only [coeffDistSq3_def, Fin.sum_univ_six, res, cwenoDivFreeCoeffs3_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hv2, hv4, hv5]
    ring
  refine ⟨hdiv, fun u v huv ↦ ?_, fun u v huv hEq ↦ ?_⟩
  · rw [hpyth u v huv]
    have hnonneg : 0 ≤ (u 0 - res.1 0) ^ 2 + 2 * (u 1 - res.1 1) ^ 2 + (u 2 - res.1 2) ^ 2 +
        5 * (u 3 - res.1 3) ^ 2 + (u 4 - res.1 4) ^ 2 + (5 / 4 : ℝ) * (u 5 - res.1 5) ^ 2 +
        (v 0 - res.2 0) ^ 2 + (v 1 - res.2 1) ^ 2 + (v 3 - res.2 3) ^ 2 := by positivity
    linarith
  · rw [hpyth u v huv] at hEq
    have hs0 : 0 ≤ (u 0 - res.1 0) ^ 2 := sq_nonneg _
    have hs1 : 0 ≤ 2 * (u 1 - res.1 1) ^ 2 := by positivity
    have hs2 : 0 ≤ (u 2 - res.1 2) ^ 2 := sq_nonneg _
    have hs3 : 0 ≤ 5 * (u 3 - res.1 3) ^ 2 := by positivity
    have hs4 : 0 ≤ (u 4 - res.1 4) ^ 2 := sq_nonneg _
    have hs5 : 0 ≤ (5 / 4 : ℝ) * (u 5 - res.1 5) ^ 2 := by positivity
    have ht0 : 0 ≤ (v 0 - res.2 0) ^ 2 := sq_nonneg _
    have ht1 : 0 ≤ (v 1 - res.2 1) ^ 2 := sq_nonneg _
    have ht3 : 0 ≤ (v 3 - res.2 3) ^ 2 := sq_nonneg _
    have hu0 : u 0 = res.1 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hu1 : u 1 = res.1 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hu2 : u 2 = res.1 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hu3 : u 3 = res.1 3 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hu4 : u 4 = res.1 4 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hu5 : u 5 = res.1 5 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hv0 : v 0 = res.2 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hv1 : v 1 = res.2 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hv3 : v 3 = res.2 3 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    rcases huv with ⟨hv2, hv4, hv5⟩
    rcases hdiv with ⟨hrv2, hrv4, hrv5⟩
    constructor
    · ext i; fin_cases i <;> simp [hu0, hu1, hu2, hu3, hu4, hu5]
    · ext i; fin_cases i <;> simp [hv0, hv1, hv2, hrv2, hu1, hv3, hv4, hrv4, hu5, hv5, hrv5, hu3]

/-- Fixed-point property of `cwenoDivFreeCoeffs3`: if `(u, v)` already satisfies
`IsDivFreeCoeffs3 u v`, then `cwenoDivFreeCoeffs3 u v = (u, v)` (preserving cell averages
`u 0` and `v 0` as well as all polynomial coefficients). -/
theorem cwenoDivFreeCoeffs3_id_of_isDivFree {u v : Fin 6 → ℝ} (h : IsDivFreeCoeffs3 u v) :
    cwenoDivFreeCoeffs3 u v = (u, v) := by
  rw [isDivFreeCoeffs3_iff] at h
  rcases h with ⟨hv2, hv4, hv5⟩
  ext i <;> fin_cases i <;>
    simp [cwenoDivFreeCoeffs3_def, hv2, hv4, hv5] <;> ring

/-- Cell-center offsets $(\delta_{\theta, k}, \delta_{\varphi, k})$ of the 8 outer cells
$\Omega_1, \dots, \Omega_8$ of `stencil9Cell θi φi dθ dφ` relative to $(\theta_i, \varphi_i)$. -/
@[expose] def stencil9OuterOffset (dθ dφ : ℝ) : Fin 8 → ℝ × ℝ :=
  ![(-dθ, dφ), (0, dφ), (dθ, dφ), (-dθ, 0), (dθ, 0), (-dθ, -dφ), (0, -dφ), (dθ, -dφ)]

theorem stencil9OuterOffset_def (dθ dφ : ℝ) :
    stencil9OuterOffset dθ dφ =
      ![(-dθ, dφ), (0, dφ), (dθ, dφ), (-dθ, 0), (dθ, 0), (-dθ, -dφ), (0, -dφ), (dθ, -dφ)] := rfl

private theorem rectCellSet_congr {a1 a2 b1 b2 dθ dφ : ℝ} (ha : a1 = a2) (hb : b1 = b2) :
    rectCellSet a1 b1 dθ dφ = rectCellSet a2 b2 dθ dφ := by
  rw [ha, hb]

/-- Every outer cell $\Omega_{k+1}$ ($k \in \{0, \dots, 7\}$) of `stencil9Cell θi φi dθ dφ` is the
rectangular cell centered at $(\theta_i, \varphi_i) + \delta_k$. -/
theorem stencil9Cell_succ_eq_outerOffset (θi φi dθ dφ : ℝ) (k : Fin 8) :
    stencil9Cell θi φi dθ dφ k.succ =
      rectCellSet (θi + (stencil9OuterOffset dθ dφ k).1)
        (φi + (stencil9OuterOffset dθ dφ k).2) dθ dφ := by
  rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hk⟩
  · rw [show (⟨0, hk⟩ : Fin 8) = 0 from rfl, show (0 : Fin 8).succ = 1 from rfl, stencil9Cell_one]
    exact rectCellSet_congr (by simp [stencil9OuterOffset_def]; ring)
      (by simp [stencil9OuterOffset_def])
  · rw [show (⟨1, hk⟩ : Fin 8) = 1 from rfl, show (1 : Fin 8).succ = 2 from rfl, stencil9Cell_two]
    exact rectCellSet_congr (by simp [stencil9OuterOffset_def])
      (by simp [stencil9OuterOffset_def])
  · rw [show (⟨2, hk⟩ : Fin 8) = 2 from rfl, show (2 : Fin 8).succ = 3 from rfl,
      stencil9Cell_three]
    exact rectCellSet_congr (by simp [stencil9OuterOffset_def])
      (by simp [stencil9OuterOffset_def])
  · rw [show (⟨3, hk⟩ : Fin 8) = 3 from rfl, show (3 : Fin 8).succ = 4 from rfl, stencil9Cell_four]
    exact rectCellSet_congr (by simp [stencil9OuterOffset_def]; ring)
      (by simp [stencil9OuterOffset_def])
  · rw [show (⟨4, hk⟩ : Fin 8) = 4 from rfl, show (4 : Fin 8).succ = 5 from rfl, stencil9Cell_five]
    exact rectCellSet_congr (by simp [stencil9OuterOffset_def])
      (by simp [stencil9OuterOffset_def])
  · rw [show (⟨5, hk⟩ : Fin 8) = 5 from rfl, show (5 : Fin 8).succ = 6 from rfl, stencil9Cell_six]
    exact rectCellSet_congr (by simp [stencil9OuterOffset_def]; ring)
      (by simp [stencil9OuterOffset_def]; ring)
  · rw [show (⟨6, hk⟩ : Fin 8) = 6 from rfl, show (6 : Fin 8).succ = 7 from rfl,
      stencil9Cell_seven]
    exact rectCellSet_congr (by simp [stencil9OuterOffset_def])
      (by simp [stencil9OuterOffset_def]; ring)
  · rw [show (⟨7, hk⟩ : Fin 8) = 7 from rfl, show (7 : Fin 8).succ = 8 from rfl,
      stencil9Cell_eight]
    exact rectCellSet_congr (by simp [stencil9OuterOffset_def])
      (by simp [stencil9OuterOffset_def]; ring)
  · omega

/-- Under `IsDivFreeCoeffs3 u v`, the bivariate quadratic polynomials `(u, v)` in the zero-mean
$\mathbb{P}_2$ basis `evalQuadBasis2D` coincide identically with `(localVelTheta3,
localSigmaVelPhi3)`. -/
theorem evalQuadBasis2D_eq_localGeostrophic3_of_isDivFree {u v : Fin 6 → ℝ}
    (h : IsDivFreeCoeffs3 u v) (θi φi dθ dφ θ φ : ℝ) :
    evalQuadBasis2D θi φi dθ dφ u (θ, φ) =
      localVelTheta3 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) θi φi dθ dφ θ φ ∧
    evalQuadBasis2D θi φi dθ dφ v (θ, φ) =
      localSigmaVelPhi3 (v 0) (v 1) (u 1) (v 3) (u 5) (u 3) θi φi dθ dφ θ φ := by
  rw [isDivFreeCoeffs3_iff] at h
  rcases h with ⟨hv2, hv4, hv5⟩
  constructor
  · rw [evalQuadBasis2D_def, localVelTheta3_def]
  · rw [evalQuadBasis2D_def, localSigmaVelPhi3_def, hv2, hv4, hv5]; ring

/-- Sixteen-row neighbor least-squares design matrix $A \in \mathbb{R}^{16 \times 7}$ for the
7 non-constant third-order divergence-free velocity coefficients
$X = (u_1, u_2, v_1, u_3, u_4, u_5, v_3)^T$ across the 8 outer cells $\Omega_1, \dots, \Omega_8$
of `stencil9Cell`. -/
@[expose] noncomputable def designMatrix3 (dθ dφ : ℝ) : Matrix (Fin 16) (Fin 7) ℝ :=
  Matrix.of fun r ↦
    if hr : r.1 < 8 then
      let δ := stencil9OuterOffset dθ dφ ⟨r.1, hr⟩
      ![δ.1, δ.2, 0, δ.1 ^ 2, δ.2 ^ 2, δ.1 * δ.2, 0]
    else
      let δ := stencil9OuterOffset dθ dφ ⟨r.1 - 8, by omega⟩
      ![-δ.2, 0, δ.1, -(2 * δ.1 * δ.2), 0, -(δ.2 ^ 2 / 2), δ.1 ^ 2]

theorem designMatrix3_def (dθ dφ : ℝ) :
    designMatrix3 dθ dφ =
      Matrix.of fun r ↦
        if hr : r.1 < 8 then
          let δ := stencil9OuterOffset dθ dφ ⟨r.1, hr⟩
          ![δ.1, δ.2, 0, δ.1 ^ 2, δ.2 ^ 2, δ.1 * δ.2, 0]
        else
          let δ := stencil9OuterOffset dθ dφ ⟨r.1 - 8, by omega⟩
          ![-δ.2, 0, δ.1, -(2 * δ.1 * δ.2), 0, -(δ.2 ^ 2 / 2), δ.1 ^ 2] := rfl

private theorem designMatrix3_castAdd (dθ dφ : ℝ) (k : Fin 8) :
    designMatrix3 dθ dφ (Fin.castAdd 8 k) =
      let δ := stencil9OuterOffset dθ dφ k
      ![δ.1, δ.2, 0, δ.1 ^ 2, δ.2 ^ 2, δ.1 * δ.2, 0] := by
  ext j
  have hk : (Fin.castAdd 8 k : Fin 16).1 < 8 := k.2
  have hsub : (⟨(Fin.castAdd 8 k : Fin 16).1, hk⟩ : Fin 8) = k := by ext; simp
  simp only [designMatrix3_def, Matrix.of_apply, hk, ↓reduceDIte, hsub]

private theorem designMatrix3_natAdd (dθ dφ : ℝ) (k : Fin 8) :
    designMatrix3 dθ dφ (Fin.natAdd 8 k) =
      let δ := stencil9OuterOffset dθ dφ k
      ![-δ.2, 0, δ.1, -(2 * δ.1 * δ.2), 0, -(δ.2 ^ 2 / 2), δ.1 ^ 2] := by
  ext j
  have hk : ¬ (Fin.natAdd 8 k : Fin 16).1 < 8 := by simp [Fin.natAdd]
  have hsub : (⟨(Fin.natAdd 8 k : Fin 16).1 - 8, by omega⟩ : Fin 8) = k := by
    ext; simp [Fin.natAdd]
  simp only [designMatrix3_def, Matrix.of_apply, hk, ↓reduceDIte, hsub]

/-- Exact 2D Lebesgue cell averages of the third-order divergence-free velocity components
`(localVelTheta3, localSigmaVelPhi3)` across `stencil9Cell θi φi dθ dφ`: the central cell average
is `(u0, v0)`, and on each of the 8 outer cells $\Omega_{k+1}$ ($k \in \{0, \dots, 7\}$) with
offset $\delta_k = (\delta_{\theta, k}, \delta_{\varphi, k})$ the cell-average differences equal
the 16 rows of `designMatrix3 dθ dφ *ᵥ X` for $X = (u_1, u_2, v_1, u_3, u_4, u_5, v_3)^T$. -/
theorem localGeostrophic3_cellAvg_stencil9
    (u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (hdθ : 0 < dθ) (hdφ : 0 < dφ) :
    let S := stencil9Cell θi φi dθ dφ
    let uθStar : ℝ × ℝ → ℝ := fun x ↦ localVelTheta3 u0 u1 u2 u3 u4 u5 θi φi dθ dφ x.1 x.2
    let σuφStar : ℝ × ℝ → ℝ := fun x ↦ localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ x.1 x.2
    let X : Fin 7 → ℝ := ![u1, u2, v1, u3, u4, u5, v3]
    (exactCellAvg S 0 uθStar = u0 ∧ exactCellAvg S 0 σuφStar = v0) ∧
    ∀ k : Fin 8,
      let δ := stencil9OuterOffset dθ dφ k
      exactCellAvg S k.succ uθStar - u0 =
        u1 * δ.1 + u2 * δ.2 + u3 * δ.1 ^ 2 + u4 * δ.2 ^ 2 + u5 * δ.1 * δ.2 ∧
      exactCellAvg S k.succ uθStar - u0 = (designMatrix3 dθ dφ *ᵥ X) (Fin.castAdd 8 k) ∧
      exactCellAvg S k.succ σuφStar - v0 =
        v1 * δ.1 - u1 * δ.2 + v3 * δ.1 ^ 2 - (1 / 2) * u5 * δ.2 ^ 2 - 2 * u3 * δ.1 * δ.2 ∧
      exactCellAvg S k.succ σuφStar - v0 = (designMatrix3 dθ dφ *ᵥ X) (Fin.natAdd 8 k) := by
  intro S uθStar σuφStar X
  have hc0 := (localGeostrophic3_cellAvg_eq u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ).2 hdθ hdφ
  refine ⟨⟨?_, ?_⟩, fun k ↦ ?_⟩
  · dsimp only [S]
    rw [exactCellAvg_def, stencil9Cell_zero, ← exactCellAvg_def (fun _ : Unit ↦ _)]
    exact hc0.1
  · dsimp only [S]
    rw [exactCellAvg_def, stencil9Cell_zero, ← exactCellAvg_def (fun _ : Unit ↦ _)]
    exact hc0.2
  · intro δ
    set u0' := u0 + u1 * δ.1 + u2 * δ.2 + u3 * δ.1 ^ 2 + u4 * δ.2 ^ 2 + u5 * δ.1 * δ.2
    set u1' := u1 + 2 * u3 * δ.1 + u5 * δ.2
    set u2' := u2 + 2 * u4 * δ.2 + u5 * δ.1
    set v0' := v0 + v1 * δ.1 - u1 * δ.2 + v3 * δ.1 ^ 2 -
      (1 / 2) * u5 * δ.2 ^ 2 - 2 * u3 * δ.1 * δ.2
    set v1' := v1 + 2 * v3 * δ.1 - 2 * u3 * δ.2
    have hshift := (localGeostrophic3_cellAvg_eq u0' u1' u2' u3 u4 u5 v0' v1' v3
      (θi + δ.1) (φi + δ.2) dθ dφ).2 hdθ hdφ
    have hu_eq : uθStar = fun x : ℝ × ℝ ↦
        localVelTheta3 u0' u1' u2' u3 u4 u5 (θi + δ.1) (φi + δ.2) dθ dφ x.1 x.2 := by
      ext x; simp only [uθStar, localVelTheta3_def, u0', u1', u2']; ring
    have hv_eq : σuφStar = fun x : ℝ × ℝ ↦
        localSigmaVelPhi3 v0' v1' u1' v3 u5 u3 (θi + δ.1) (φi + δ.2) dθ dφ x.1 x.2 := by
      ext x; simp only [σuφStar, localSigmaVelPhi3_def, v0', v1', u1']; ring
    have havg_u : exactCellAvg S k.succ uθStar - u0 =
        u1 * δ.1 + u2 * δ.2 + u3 * δ.1 ^ 2 + u4 * δ.2 ^ 2 + u5 * δ.1 * δ.2 := by
      dsimp only [S]
      rw [exactCellAvg_def, stencil9Cell_succ_eq_outerOffset,
        ← exactCellAvg_def (fun _ : Unit ↦ _), hu_eq, hshift.1]
      dsimp only [u0']; ring
    have havg_v : exactCellAvg S k.succ σuφStar - v0 =
        v1 * δ.1 - u1 * δ.2 + v3 * δ.1 ^ 2 - (1 / 2) * u5 * δ.2 ^ 2 - 2 * u3 * δ.1 * δ.2 := by
      dsimp only [S]
      rw [exactCellAvg_def, stencil9Cell_succ_eq_outerOffset,
        ← exactCellAvg_def (fun _ : Unit ↦ _), hv_eq, hshift.2]
      dsimp only [v0']; ring
    refine ⟨havg_u, ?_, havg_v, ?_⟩
    · rw [havg_u, Matrix.mulVec, designMatrix3_castAdd, dotProduct, Fin.sum_univ_seven]
      simp only [X, δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · rw [havg_v, Matrix.mulVec, designMatrix3_natAdd, dotProduct, Fin.sum_univ_seven]
      simp only [X, δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring

/-- Normal matrix $A^T A \in \mathbb{R}^{7 \times 7}$ of the third-order neighbor least-squares
system. -/
@[expose] noncomputable def normalMatrix3 (dθ dφ : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  (designMatrix3 dθ dφ)ᵀ * designMatrix3 dθ dφ

theorem normalMatrix3_def (dθ dφ : ℝ) :
    normalMatrix3 dθ dφ = (designMatrix3 dθ dφ)ᵀ * designMatrix3 dθ dφ := rfl

private theorem normalMatrix3_isotropic_eq (h : ℝ) :
    normalMatrix3 h h =
      !![12 * h ^ 2, 0, 0, 0, 0, 0, 0;
         0, 6 * h ^ 2, 0, 0, 0, 0, 0;
         0, 0, 6 * h ^ 2, 0, 0, 0, 0;
         0, 0, 0, 22 * h ^ 4, 4 * h ^ 4, 0, 0;
         0, 0, 0, 4 * h ^ 4, 6 * h ^ 4, 0, 0;
         0, 0, 0, 0, 0, (11 / 2) * h ^ 4, -(2 * h ^ 4);
         0, 0, 0, 0, 0, -(2 * h ^ 4), 6 * h ^ 4] := by
  ext i j
  rw [normalMatrix3_def, Matrix.mul_apply, Fin.sum_univ_add (a := 8) (b := 8)]
  simp only [Matrix.transpose_apply, designMatrix3_castAdd, designMatrix3_natAdd,
    Fin.sum_univ_eight, stencil9OuterOffset_def]
  revert i j
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.forall_fin_succ,
    IsEmpty.forall_iff, and_true, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_one, Matrix.cons_val]
  and_intros <;> ring

/-- On isotropic meshes ($\Delta\theta = \Delta\varphi = h$), `normalMatrix3 h h` is
block-diagonal:
- linear $(u_1, u_2, v_1)$ diagonal entries $12 h^2, 6 h^2, 6 h^2$ decoupled from all other modes,
- quadratic $(u_3, u_4)$ block $h^4 \begin{pmatrix} 22 & 4 \\ 4 & 6 \end{pmatrix}$ with exact
  eigenvalues $(14 \pm 4\sqrt{5}) h^4$,
- quadratic $(u_5, v_3)$ block $h^4 \begin{pmatrix} 11/2 & -2 \\ -2 & 6 \end{pmatrix}$ with exact
  eigenvalues $\frac{23 \pm \sqrt{65}}{4} h^4$, where $\frac{23 - \sqrt{65}}{4} < 14 - 4\sqrt{5}$.
-/
theorem normalMatrix3_isotropic_blocks (h : ℝ) :
    normalMatrix3 h h =
      !![12 * h ^ 2, 0, 0, 0, 0, 0, 0;
         0, 6 * h ^ 2, 0, 0, 0, 0, 0;
         0, 0, 6 * h ^ 2, 0, 0, 0, 0;
         0, 0, 0, 22 * h ^ 4, 4 * h ^ 4, 0, 0;
         0, 0, 0, 4 * h ^ 4, 6 * h ^ 4, 0, 0;
         0, 0, 0, 0, 0, (11 / 2) * h ^ 4, -(2 * h ^ 4);
         0, 0, 0, 0, 0, -(2 * h ^ 4), 6 * h ^ 4] ∧
    (normalMatrix3 h h 0 0 = 12 * h ^ 2 ∧
     normalMatrix3 h h 1 1 = 6 * h ^ 2 ∧
     normalMatrix3 h h 2 2 = 6 * h ^ 2 ∧
     ∀ i j : Fin 7, (i.1 < 3 ∨ j.1 < 3) → i ≠ j → normalMatrix3 h h i j = 0) ∧
    ((normalMatrix3 h h).submatrix ![3, 4] ![3, 4] = h ^ 4 • !![22, 4; 4, 6] ∧
     (normalMatrix3 h h).submatrix ![3, 4] ![5, 6] = 0 ∧
     (normalMatrix3 h h).submatrix ![5, 6] ![3, 4] = 0 ∧
     ∀ μ : ℝ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
         (normalMatrix3 h h).submatrix ![3, 4] ![3, 4]).det = 0 ↔
       μ = (14 - 4 * Real.sqrt 5) * h ^ 4 ∨ μ = (14 + 4 * Real.sqrt 5) * h ^ 4) ∧
    ((normalMatrix3 h h).submatrix ![5, 6] ![5, 6] = h ^ 4 • !![(11 / 2 : ℝ), -2; -2, 6] ∧
     (∀ μ : ℝ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
         (normalMatrix3 h h).submatrix ![5, 6] ![5, 6]).det = 0 ↔
       μ = (23 - Real.sqrt 65) / 4 * h ^ 4 ∨ μ = (23 + Real.sqrt 65) / 4 * h ^ 4) ∧
     (23 - Real.sqrt 65) / 4 < 14 - 4 * Real.sqrt 5) := by
  have hM := normalMatrix3_isotropic_eq h
  have hsub34 : (normalMatrix3 h h).submatrix ![3, 4] ![3, 4] = h ^ 4 • !![22, 4; 4, 6] := by
    rw [hM]; ext i j; revert i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Fin.forall_fin_succ, IsEmpty.forall_iff,
      and_true, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
      Matrix.cons_val]
    and_intros <;> ring
  have hsub34_56 : (normalMatrix3 h h).submatrix ![3, 4] ![5, 6] = 0 := by
    rw [hM]; ext i j; revert i j
    simp only [Matrix.submatrix_apply, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val]
  have hsub56_34 : (normalMatrix3 h h).submatrix ![5, 6] ![3, 4] = 0 := by
    rw [hM]; ext i j; revert i j
    simp only [Matrix.submatrix_apply, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val]
  have hsub56 :
      (normalMatrix3 h h).submatrix ![5, 6] ![5, 6] = h ^ 4 • !![(11 / 2 : ℝ), -2; -2, 6] := by
    rw [hM]; ext i j; revert i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Fin.forall_fin_succ, IsEmpty.forall_iff,
      and_true, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
      Matrix.cons_val]
    and_intros <;> ring
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs65 : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
  refine ⟨hM, ?_, ⟨hsub34, hsub34_56, hsub56_34, fun μ ↦ ?_⟩, ⟨hsub56, fun μ ↦ ?_, ?_⟩⟩
  · rw [hM]
    refine ⟨by simp, by simp, by simp, fun i j hij hne ↦ ?_⟩
    revert i j hij hne
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.forall_fin_succ,
      IsEmpty.forall_iff, and_true, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, ne_eq, not_true_eq_false, Fin.succ_inj, Fin.succ_ne_zero,
      (Fin.succ_ne_zero _).symm, not_false_eq_true, forall_const, Nat.reduceAdd, Nat.reduceLT,
      or_self, implies_true, and_self]
  · rw [hsub34, Matrix.det_fin_two]
    simp only [Fin.isValue, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      smul_eq_mul, mul_one, mul_zero, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hfac : (μ - h ^ 4 * 22) * (μ - h ^ 4 * 6) - (0 - h ^ 4 * 4) * (0 - h ^ 4 * 4) =
        (μ - (14 - 4 * Real.sqrt 5) * h ^ 4) * (μ - (14 + 4 * Real.sqrt 5) * h ^ 4) := by
      linear_combination 16 * h ^ 8 * hs5
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · rw [hsub56, Matrix.det_fin_two]
    simp only [Fin.isValue, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      smul_eq_mul, mul_one, mul_zero, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hfac : (μ - h ^ 4 * (11 / 2)) * (μ - h ^ 4 * 6) -
        (0 - h ^ 4 * -2) * (0 - h ^ 4 * -2) =
        (μ - (23 - Real.sqrt 65) / 4 * h ^ 4) * (μ - (23 + Real.sqrt 65) / 4 * h ^ 4) := by
      linear_combination (1 / 16) * h ^ 8 * hs65
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · have h8 : (8 : ℝ) < Real.sqrt 65 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hlt : Real.sqrt 5 < 9 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

/-- Spectral condition number $\mathrm{cond}_2(A^T A) = \lambda_{\max} / \lambda_{\min}$ of
`normalMatrix3 h h` on isotropic meshes $\Delta\theta = \Delta\varphi = h \in (0, 1/2]$. -/
@[expose] noncomputable def normalMatrix3Cond2 (h : ℝ) : ℝ :=
  (12 * h ^ 2) / (((23 - Real.sqrt 65) / 4) * h ^ 4)

theorem normalMatrix3Cond2_def (h : ℝ) :
    normalMatrix3Cond2 h = (12 * h ^ 2) / (((23 - Real.sqrt 65) / 4) * h ^ 4) := rfl

/-- Halving the isotropic mesh size $h \neq 0$ multiplies the third-order normal-matrix spectral
condition number `normalMatrix3Cond2` by a factor of `4`. -/
theorem normalMatrix3Cond2_halve (h : ℝ) (hh : h ≠ 0) :
    0 < normalMatrix3Cond2 h ∧ normalMatrix3Cond2 (h / 2) = 4 * normalMatrix3Cond2 h := by
  have hs65_lt : Real.sqrt 65 < 9 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hc_pos : 0 < (23 - Real.sqrt 65) / 4 := by linarith
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  refine ⟨by rw [normalMatrix3Cond2_def]; positivity, ?_⟩
  rw [normalMatrix3Cond2_def, normalMatrix3Cond2_def]
  have hc_ne : (23 - Real.sqrt 65) / 4 ≠ 0 := hc_pos.ne'
  field_simp; ring

/-- On isotropic meshes $0 < \Delta\theta = \Delta\varphi = h \le 1/2$, `normalMatrix3 h h` has
sharp Rayleigh-quotient bounds $\lambda_{\min} = \frac{23 - \sqrt{65}}{4} h^4$ and
$\lambda_{\max} = 12 h^2$, both attained by nonzero eigenvectors in $\mathbb{R}^7$, and its
spectral condition number `normalMatrix3Cond2 h` increases by a factor of `4` when halving $h$. -/
theorem localCoeffs3_normalMatrix_cond2_quadruples (h : ℝ) (hh : 0 < h) (hh2 : h ≤ 1 / 2) :
    (∀ X : Fin 7 → ℝ,
      ((23 - Real.sqrt 65) / 4 * h ^ 4) * (∑ i : Fin 7, X i ^ 2) ≤
        dotProduct X (normalMatrix3 h h *ᵥ X) ∧
      dotProduct X (normalMatrix3 h h *ᵥ X) ≤
        (12 * h ^ 2) * (∑ i : Fin 7, X i ^ 2)) ∧
    (∃ X_max : Fin 7 → ℝ, X_max ≠ 0 ∧
      normalMatrix3 h h *ᵥ X_max = (12 * h ^ 2) • X_max ∧
      dotProduct X_max (normalMatrix3 h h *ᵥ X_max) =
        (12 * h ^ 2) * (∑ i : Fin 7, X_max i ^ 2)) ∧
    (∃ X_min : Fin 7 → ℝ, X_min ≠ 0 ∧
      normalMatrix3 h h *ᵥ X_min = ((23 - Real.sqrt 65) / 4 * h ^ 4) • X_min ∧
      dotProduct X_min (normalMatrix3 h h *ᵥ X_min) =
        ((23 - Real.sqrt 65) / 4 * h ^ 4) * (∑ i : Fin 7, X_min i ^ 2)) ∧
    0 < normalMatrix3Cond2 h ∧
    normalMatrix3Cond2 (h / 2) = 4 * normalMatrix3Cond2 h := by
  have hM := normalMatrix3_isotropic_eq h
  have hs65 : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
  have hs65_gt : (8 : ℝ) < Real.sqrt 65 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs65_lt : Real.sqrt 65 < 9 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hh_sq_le : h ^ 2 ≤ 1 / 4 := by nlinarith
  have hh4_le : h ^ 4 ≤ (1 / 4) * h ^ 2 := by nlinarith [sq_nonneg h]
  have hh4_nonneg : 0 ≤ h ^ 4 := by positivity
  have hquad : ∀ X : Fin 7 → ℝ,
      dotProduct X (normalMatrix3 h h *ᵥ X) =
        12 * h ^ 2 * X 0 ^ 2 + 6 * h ^ 2 * X 1 ^ 2 + 6 * h ^ 2 * X 2 ^ 2 +
          h ^ 4 * (22 * X 3 ^ 2 + 8 * X 3 * X 4 + 6 * X 4 ^ 2) +
          h ^ 4 * ((11 / 2) * X 5 ^ 2 - 4 * X 5 * X 6 + 6 * X 6 ^ 2) := fun X ↦ by
    rw [hM]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_seven, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.cons_val_fin_one]
    ring
  refine ⟨fun X ↦ ?_, ?_, ?_, normalMatrix3Cond2_halve h hh.ne'⟩
  · rw [hquad X, Fin.sum_univ_seven]
    constructor
    · have hlam_le6 : (23 - Real.sqrt 65) / 4 * h ^ 4 ≤ 6 * h ^ 2 := by nlinarith
      have hlam_le5 : (23 - Real.sqrt 65) / 4 ≤ 5 := by linarith
      have h34 : 5 * (X 3 ^ 2 + X 4 ^ 2) ≤ 22 * X 3 ^ 2 + 8 * X 3 * X 4 + 6 * X 4 ^ 2 := by
        linarith [sq_nonneg (4 * X 3 + X 4), sq_nonneg (X 3)]
      have h56_eq : ((11 / 2 : ℝ) * X 5 ^ 2 - 4 * X 5 * X 6 + 6 * X 6 ^ 2) -
          (23 - Real.sqrt 65) / 4 * (X 5 ^ 2 + X 6 ^ 2) =
          (Real.sqrt 65 - 1) / 16 * (2 * X 5 - (Real.sqrt 65 + 1) / 4 * X 6) ^ 2 := by
        linear_combination ((1 / 16) * X 5 * X 6 - (Real.sqrt 65 + 1) / 256 * X 6 ^ 2) * hs65
      have h56 : (23 - Real.sqrt 65) / 4 * (X 5 ^ 2 + X 6 ^ 2) ≤
          (11 / 2) * X 5 ^ 2 - 4 * X 5 * X 6 + 6 * X 6 ^ 2 := by
        linarith [mul_nonneg (by linarith : 0 ≤ (Real.sqrt 65 - 1) / 16)
          (sq_nonneg (2 * X 5 - (Real.sqrt 65 + 1) / 4 * X 6))]
      have hb0 : (23 - Real.sqrt 65) / 4 * h ^ 4 * X 0 ^ 2 ≤ 12 * h ^ 2 * X 0 ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [sq_nonneg h]) (sq_nonneg _)
      have hb1 : (23 - Real.sqrt 65) / 4 * h ^ 4 * X 1 ^ 2 ≤ 6 * h ^ 2 * X 1 ^ 2 :=
        mul_le_mul_of_nonneg_right hlam_le6 (sq_nonneg _)
      have hb2 : (23 - Real.sqrt 65) / 4 * h ^ 4 * X 2 ^ 2 ≤ 6 * h ^ 2 * X 2 ^ 2 :=
        mul_le_mul_of_nonneg_right hlam_le6 (sq_nonneg _)
      have hb34 : (23 - Real.sqrt 65) / 4 * h ^ 4 * (X 3 ^ 2 + X 4 ^ 2) ≤
          h ^ 4 * (22 * X 3 ^ 2 + 8 * X 3 * X 4 + 6 * X 4 ^ 2) := by
        have hstep : (23 - Real.sqrt 65) / 4 * (X 3 ^ 2 + X 4 ^ 2) ≤
            22 * X 3 ^ 2 + 8 * X 3 * X 4 + 6 * X 4 ^ 2 := by
          nlinarith [add_nonneg (sq_nonneg (X 3)) (sq_nonneg (X 4))]
        nlinarith
      have hb56 : (23 - Real.sqrt 65) / 4 * h ^ 4 * (X 5 ^ 2 + X 6 ^ 2) ≤
          h ^ 4 * ((11 / 2) * X 5 ^ 2 - 4 * X 5 * X 6 + 6 * X 6 ^ 2) := by nlinarith
      linarith
    · have h34 : 22 * X 3 ^ 2 + 8 * X 3 * X 4 + 6 * X 4 ^ 2 ≤ 26 * (X 3 ^ 2 + X 4 ^ 2) := by
        linarith [sq_nonneg (X 3 - X 4), sq_nonneg (X 4)]
      have h56 : (11 / 2 : ℝ) * X 5 ^ 2 - 4 * X 5 * X 6 + 6 * X 6 ^ 2 ≤
          8 * (X 5 ^ 2 + X 6 ^ 2) := by
        linarith [sq_nonneg (X 5 + X 6), sq_nonneg (X 5)]
      nlinarith [sq_nonneg (X 1), sq_nonneg (X 2), add_nonneg (sq_nonneg (X 3)) (sq_nonneg (X 4)),
        add_nonneg (sq_nonneg (X 5)) (sq_nonneg (X 6)), sq_nonneg h]
  · refine ⟨![1, 0, 0, 0, 0, 0, 0], fun h0 ↦ by have := congr_fun h0 0; norm_num at this, ?_, ?_⟩
    · rw [hM]; ext i; revert i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, Pi.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.forall_fin_succ,
        IsEmpty.forall_iff, and_true, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Matrix.cons_val_one, Matrix.cons_val]
      and_intros <;> ring
    · rw [hquad]
      simp only [Fin.sum_univ_seven, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
  · refine ⟨![0, 0, 0, 0, 0, Real.sqrt 65 + 1, 8],
        fun h0 ↦ by have := congr_fun h0 6; norm_num at this, ?_, ?_⟩
    · rw [hM]; ext i; revert i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, Pi.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.forall_fin_succ,
        IsEmpty.forall_iff, and_true, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨by ring, by ring, by ring, by ring, by ring, ?_, by ring⟩
      linear_combination (1 / 4) * h ^ 4 * hs65
    · rw [hquad]
      simp only [Fin.sum_univ_seven, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination (1 / 4) * (Real.sqrt 65 + 1) * h ^ 4 * hs65

end ThirdOrderGeostrophic

end Papers.arxiv_2510_16002
