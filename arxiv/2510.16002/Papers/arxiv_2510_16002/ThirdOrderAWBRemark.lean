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

public import Papers.arxiv_2510_16002.FiniteVolumeScheme
public import Papers.arxiv_2510_16002.LocalGeostrophicEquilibrium

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Third-Order Asymptotic Well-Balancing, Fixed-Mesh Discrepancy, and Sharp Repairs

Formalization of Section 4.2.4 (Remark 2) and its connection to Section 4.2.3
(`(4.10)`–`(4.11)`) in A. González del Pino,
M. J. Castro Díaz, and J. Macías Sánchez, *"Asymptotically well-balanced geostrophic reconstruction
finite volumes numerical schemes for the 2D rotating NLSWE in spherical coordinates"*
(`arXiv:2510.16002v1`), under standard Lean axioms.

## Main declarations

- **$\epsilon$-scaled third-order geostrophic state**: `awbVelTheta3`, `awbSigmaVelPhi3`,
  `awbHeight3`, `awbEtaSigma3`, `awbTildeEtaSigma3`, `awbState3`, `awb3_divFreeCoeffs_and_eval`,
  `awb3_geostrophic_relations`, `awb3_gauss2x2_localC3_recovery`.
- **Fixed-mesh asymptotic decomposition and counterexample**: `awbOrder3LinearCoeff`,
  `awbOrder3LinearCoeff_meridional_const`, `awbOrder3_semidiscreteRHS_asymptotic_decomp`,
  `awbOrder3_fixedMesh_not_isBigO_sq`.
- **Sharp repaired theorems and intended-domain witness**: `awbOrder3_mass_isBigO_fixedMesh`,
  `semidiscreteVolumeIntegrandSplitCoriolis`, `semidiscreteRHSOrder3FrozenCoriolis`,
  `awbOrder3_frozenCoriolis_isBigO_fixedMesh`, `meshCoupledCell`, `awbOrder3_meshCoupled_isBigO`,
  `awbOrder3_earth_midlat_witness` (end-to-end 3rd-order CWENO wiring lives in `EndToEndCWENO`).

## Source correspondence

- `review1_ex_article.tex`:
  - Section 4.2.3: eqs. `(4.10)`–`(4.12)`.
  - Section 4.2.4: Remark 2 (lines 877--881) following Theorem 1.

## Formalization Notes

- **Fixed-mesh $\mathcal{O}(\epsilon\Delta\varphi^2)$ Coriolis quadrature residual in Remark 2**
  (`review1_ex_article.tex`, `arXiv:2510.16002v1`, Section 4.2.4, lines 877--881):
  Remark 2 states that under the hypotheses of Theorem 1 (fixed spatial mesh $(\Delta\theta,
  \Delta\varphi)$ as $\epsilon \to 0$), the third-order approximated geostrophic equilibria
  `(4.10)`–`(4.11)` satisfy
  $w_i'(0) = \mathcal{O}(\epsilon^2)$. Because `(4.11)` integrates the
  geostrophic gradient with frozen cell-center Coriolis parameter $f_i = 2\Omega\sin\varphi_i$,
  whereas `semidiscreteRHSOrder3` evaluates `sourcePhi1` at the $2 \times 2$ Gauss nodes
  $\varphi_\pm = \varphi_i \pm \Delta\varphi / \sqrt{12}$ where $f(\varphi_\pm) \neq f_i$, the
  momentum equations retain an exact linear-in-$\epsilon$ residual
  $\epsilon \cdot \mathrm{awbOrder3LinearCoeff} = \mathcal{O}(\epsilon\Delta\varphi^2)$ at fixed
  mesh (`awbOrder3_fixedMesh_not_isBigO_sq`). Three sharp repairs hold: (a) mass component `0` is
  $\mathcal{O}(\epsilon^2)$ at fixed mesh (`awbOrder3_mass_isBigO_fixedMesh`), (b) freezing the
  Coriolis metric derivative at $-\sin\varphi_i$ in `sourcePhi1` while keeping exact $-\sin\varphi$
  in `dimSourcePhi2` restores $\mathcal{O}(\epsilon^2)$ at fixed mesh
  (`awbOrder3_frozenCoriolis_isBigO_fixedMesh`), and (c) under mesh-Rossby coupling
  $\Delta\theta = c_\theta |\epsilon|$, $\Delta\varphi = c_\varphi |\epsilon|$, unmodified
  `semidiscreteRHSOrder3` is $\mathcal{O}(\epsilon^2)$ (`awbOrder3_meshCoupled_isBigO`).
-/

public section

namespace Papers.arxiv_2510_16002

open scoped Matrix

private lemma fin3_ext {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### 1. $\epsilon$-Scaled Third-Order Local Geostrophic Equilibrium State -/

/-- $\epsilon$-scaled third-order local longitudinal velocity $u_\theta^*(\theta, \varphi)$ in the
zero-mean $\mathbb{P}_2$ basis of `(4.10)`. -/
@[expose] noncomputable def awbVelTheta3 (ε u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ φ : ℝ) : ℝ :=
  ε * localVelTheta3 u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ φ

theorem awbVelTheta3_def (ε u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ φ : ℝ) :
    awbVelTheta3 ε u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ φ =
      ε * localVelTheta3 u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ φ := rfl

@[simp] theorem awbVelTheta3_zero_eps (u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ φ : ℝ) :
    awbVelTheta3 0 u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ φ = 0 := by rw [awbVelTheta3_def, zero_mul]

/-- $\epsilon$-scaled third-order local $\sigma$-weighted meridional velocity
$(\sigma u_\varphi^*)(\theta, \varphi)$ enforcing $v_2 = -u_1$, $v_4 = -u_5 / 2$, $v_5 = -2 u_3$. -/
@[expose] noncomputable def awbSigmaVelPhi3 (ε v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ : ℝ) : ℝ :=
  ε * localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ

theorem awbSigmaVelPhi3_def (ε v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ : ℝ) :
    awbSigmaVelPhi3 ε v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ =
      ε * localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ := rfl

@[simp] theorem awbSigmaVelPhi3_zero_eps (v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ : ℝ) :
    awbSigmaVelPhi3 0 v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ = 0 := by
  rw [awbSigmaVelPhi3_def, zero_mul]

/-- $\epsilon$-scaled third-order local water depth $h^*(\theta, \varphi)$ around depth $h_i$ from
`(4.11)` with frozen Coriolis parameter $f_i = 2\Omega\sin\varphi_i$. -/
@[expose] noncomputable def awbHeight3 (P : SphericalParams)
    (hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ : ℝ) : ℝ :=
  localEta3 P hi (ε * u0) (ε * u1) (ε * u2) (ε * u3) (ε * u4) (ε * u5)
    (ε * v0) (ε * v1) (ε * v3) θi φi dθ dφ θ φ

theorem awbHeight3_def (P : SphericalParams)
    (hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ : ℝ) :
    awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ =
      localEta3 P hi (ε * u0) (ε * u1) (ε * u2) (ε * u3) (ε * u4) (ε * u5)
        (ε * v0) (ε * v1) (ε * v3) θi φi dθ dφ θ φ := rfl

theorem awbHeight3_eq_add_mul (P : SphericalParams)
    (hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ : ℝ) :
    awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ =
      hi + ε * localEta3 P 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ := by
  rw [awbHeight3_def, localEta3_def, localEta3_def]; ring

@[simp] theorem awbHeight3_zero_eps (P : SphericalParams)
    (hi u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ : ℝ) :
    awbHeight3 P hi 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ = hi := by
  rw [awbHeight3_eq_add_mul]; ring

/-- $\epsilon$-scaled third-order $\sigma$-weighted free surface
$\eta_\sigma^*(\theta, \varphi) = (h^*(\theta, \varphi) - H_0) \cos\varphi$ over bottom $H_0$. -/
@[expose] noncomputable def awbEtaSigma3 (P : SphericalParams)
    (hi H0 ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (x : ℝ × ℝ) : ℝ :=
  (awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x.1 x.2 - H0) * sigmaCoord x.2

theorem awbEtaSigma3_def (P : SphericalParams)
    (hi H0 ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (x : ℝ × ℝ) :
    awbEtaSigma3 P hi H0 ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x =
      (awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x.1 x.2 - H0) *
        sigmaCoord x.2 := rfl

@[simp] theorem awbEtaSigma3_zero_eps (P : SphericalParams)
    (hi H0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (x : ℝ × ℝ) :
    awbEtaSigma3 P hi H0 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x =
      (hi - H0) * sigmaCoord x.2 := by rw [awbEtaSigma3_def, awbHeight3_zero_eps]

/-- Dimensional modified $\sigma$-weighted free surface
$\widetilde{\eta_\sigma}^*(\theta, \varphi) =
(h^*(\theta, \varphi) - H_0 + p_0^a / (\rho g)) \cos\varphi$ over flat bottom $H_0$ and pressure
$p_0^a$. -/
@[expose] noncomputable def awbTildeEtaSigma3 (P : SphericalParams)
    (hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (x : ℝ × ℝ) : ℝ :=
  tildeEtaSigma
    (awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x.1 x.2 * sigmaCoord x.2)
    (H0 * sigmaCoord x.2) (p0a / (P.ρ * P.g) * sigmaCoord x.2)

theorem awbTildeEtaSigma3_def (P : SphericalParams)
    (hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (x : ℝ × ℝ) :
    awbTildeEtaSigma3 P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x =
      tildeEtaSigma
        (awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x.1 x.2 * sigmaCoord x.2)
        (H0 * sigmaCoord x.2) (p0a / (P.ρ * P.g) * sigmaCoord x.2) := rfl

theorem awbTildeEtaSigma3_eq (P : SphericalParams)
    (hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (x : ℝ × ℝ) :
    awbTildeEtaSigma3 P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x =
      (awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x.1 x.2 - H0 +
        p0a / (P.ρ * P.g)) * sigmaCoord x.2 := by
  rw [awbTildeEtaSigma3_def, tildeEtaSigma_def]; ring

@[simp] theorem awbTildeEtaSigma3_zero_eps (P : SphericalParams)
    (hi H0 p0a u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (x : ℝ × ℝ) :
    awbTildeEtaSigma3 P hi H0 p0a 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x =
      (hi - H0 + p0a / (P.ρ * P.g)) * sigmaCoord x.2 := by
  rw [awbTildeEtaSigma3_eq, awbHeight3_zero_eps]

/-- $\epsilon$-scaled third-order conserved state vector
$w_0^*(\theta, \varphi) = (h_\sigma^*,\; h_\sigma^* u_\theta^*,\; h^* (\sigma u_\varphi^*))^T$. -/
@[expose] noncomputable def awbState3 (P : SphericalParams)
    (hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (x : ℝ × ℝ) : Fin 3 → ℝ :=
  let hStar := awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x.1 x.2
  let hσStar := hStar * sigmaCoord x.2
  ![hσStar,
    hσStar * awbVelTheta3 ε u0 u1 u2 u3 u4 u5 θi φi dθ dφ x.1 x.2,
    hStar * awbSigmaVelPhi3 ε v0 v1 u1 v3 u5 u3 θi φi dθ dφ x.1 x.2]

theorem awbState3_def (P : SphericalParams)
    (hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (x : ℝ × ℝ) :
    awbState3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x =
      ![awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x.1 x.2 * sigmaCoord x.2,
        awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x.1 x.2 * sigmaCoord x.2 *
          awbVelTheta3 ε u0 u1 u2 u3 u4 u5 θi φi dθ dφ x.1 x.2,
        awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x.1 x.2 *
          awbSigmaVelPhi3 ε v0 v1 u1 v3 u5 u3 θi φi dθ dφ x.1 x.2] := rfl

@[simp] theorem awbState3_zero (P : SphericalParams)
    (hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (x : ℝ × ℝ) :
    awbState3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x 0 =
      awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x.1 x.2 * sigmaCoord x.2 := rfl

@[simp] theorem awbState3_one (P : SphericalParams)
    (hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (x : ℝ × ℝ) :
    awbState3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x 1 =
      awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x.1 x.2 * sigmaCoord x.2 *
        awbVelTheta3 ε u0 u1 u2 u3 u4 u5 θi φi dθ dφ x.1 x.2 := rfl

@[simp] theorem awbState3_two (P : SphericalParams)
    (hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (x : ℝ × ℝ) :
    awbState3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x 2 =
      awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x.1 x.2 *
        awbSigmaVelPhi3 ε v0 v1 u1 v3 u5 u3 θi φi dθ dφ x.1 x.2 := rfl

@[simp] theorem awbState3_zero_eps (P : SphericalParams)
    (hi u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (x : ℝ × ℝ) :
    awbState3 P hi 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x = ![hi * sigmaCoord x.2, 0, 0] := by
  cases P; refine fin3_ext ?_ ?_ ?_ <;> simp

/-- Compatibility of `awbVelTheta3` and `awbSigmaVelPhi3` with `evalQuadBasis2D` and
`cwenoDivFreeCoeffs3` under `IsDivFreeCoeffs3`. -/
theorem awb3_divFreeCoeffs_and_eval {u v : Fin 6 → ℝ} (hdiv : IsDivFreeCoeffs3 u v)
    (ε θi φi dθ dφ θ φ : ℝ) :
    IsDivFreeCoeffs3 (ε • u) (ε • v) ∧
      cwenoDivFreeCoeffs3 (ε • u) (ε • v) = (ε • u, ε • v) ∧
      evalQuadBasis2D θi φi dθ dφ (ε • u) (θ, φ) =
        awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) θi φi dθ dφ θ φ ∧
      evalQuadBasis2D θi φi dθ dφ (ε • v) (θ, φ) =
        awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3) θi φi dθ dφ θ φ := by
  rw [isDivFreeCoeffs3_iff] at hdiv; rcases hdiv with ⟨hv2, hv4, hv5⟩
  have hdiv_eps : IsDivFreeCoeffs3 (ε • u) (ε • v) := by
    rw [isDivFreeCoeffs3_iff]; simp only [Pi.smul_apply, smul_eq_mul, hv2, hv4, hv5]
    exact ⟨by ring, by ring, by ring⟩
  refine ⟨hdiv_eps, cwenoDivFreeCoeffs3_id_of_isDivFree hdiv_eps, ?_, ?_⟩
  · rw [evalQuadBasis2D_def, awbVelTheta3_def, localVelTheta3_def]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · rw [evalQuadBasis2D_def, awbSigmaVelPhi3_def, localSigmaVelPhi3_def]
    simp only [Pi.smul_apply, smul_eq_mul, hv2, hv4, hv5]; ring

/-- Null-divergence, frozen-Coriolis geostrophic gradient identities, and cell-center spherical
geostrophic balance `IsSphericalGeostrophicBalanceAt` for the $\epsilon$-scaled state. -/
theorem awb3_geostrophic_relations (P : SphericalParams)
    (hi H0 ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) :
    (∀ θ φ, deriv (fun θ' ↦ awbVelTheta3 ε u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ' φ) θ +
      deriv (fun φ' ↦ awbSigmaVelPhi3 ε v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ') φ = 0) ∧
    (∀ θ φ, P.g * deriv (fun θ' ↦ awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ' φ) θ =
      P.R * coriolisParam P.Ω φi * awbSigmaVelPhi3 ε v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ) ∧
    (∀ θ φ, P.g * deriv (fun φ' ↦ awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ') φ =
      -P.R * coriolisParam P.Ω φi * awbVelTheta3 ε u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ φ) ∧
    (sigmaCoord φi ≠ 0 → IsSphericalGeostrophicBalanceAt P
      (fun θ φ ↦ awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ - H0)
      (awbVelTheta3 ε u0 u1 u2 u3 u4 u5 θi φi dθ dφ)
      (fun θ φ ↦ awbSigmaVelPhi3 ε v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ / sigmaCoord φ) θi φi) := by
  have hgrad := localGeostrophic3_grad_eq P (hi - H0)
    (ε * u0) (ε * u1) (ε * u2) (ε * u3) (ε * u4) (ε * u5) (ε * v0) (ε * v1) (ε * v3) θi φi dθ dφ
  have hgrad_hi := localGeostrophic3_grad_eq P hi
    (ε * u0) (ε * u1) (ε * u2) (ε * u3) (ε * u4) (ε * u5) (ε * v0) (ε * v1) (ε * v3) θi φi dθ dφ
  have hu : localVelTheta3 (ε * u0) (ε * u1) (ε * u2) (ε * u3) (ε * u4) (ε * u5) θi φi dθ dφ =
      awbVelTheta3 ε u0 u1 u2 u3 u4 u5 θi φi dθ dφ := by
    ext θ φ; rw [localVelTheta3_def, awbVelTheta3_def, localVelTheta3_def]; ring
  have hv : localSigmaVelPhi3 (ε * v0) (ε * v1) (ε * u1) (ε * v3) (ε * u5) (ε * u3) θi φi dθ dφ =
      awbSigmaVelPhi3 ε v0 v1 u1 v3 u5 u3 θi φi dθ dφ := by
    ext θ φ; rw [localSigmaVelPhi3_def, awbSigmaVelPhi3_def, localSigmaVelPhi3_def]; ring
  have heta : localEta3 P (hi - H0) (ε * u0) (ε * u1) (ε * u2) (ε * u3) (ε * u4) (ε * u5)
        (ε * v0) (ε * v1) (ε * v3) θi φi dθ dφ =
      fun θ φ ↦ awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ - H0 := by
    ext θ φ; rw [localEta3_def, awbHeight3_def, localEta3_def]; ring
  refine ⟨fun θ φ ↦ ?_, fun θ φ ↦ ?_, fun θ φ ↦ ?_, fun hσ ↦ ?_⟩
  · rw [← hu, ← hv]; exact localGeostrophic3_div_zero _ _ _ _ _ _ _ _ _ θi φi dθ dφ θ φ
  · rw [← hv]; exact hgrad_hi.1 θ φ
  · rw [← hu]; exact hgrad_hi.2.1 θ φ
  · have hb := hgrad.2.2 hσ; rwa [heta, hu, hv] at hb

/-- Exact recovery of $C = h_i - H_0$ and $h^*(\theta, \varphi) - H_0$ from the $2 \times 2$ Gauss
cell average of `awbEtaSigma3` via `localC3`. -/
theorem awb3_gauss2x2_localC3_recovery (P : SphericalParams) (c : CartesianCell2D)
    (hi H0 ε u0 u1 u2 u3 u4 u5 v0 v1 v3 : ℝ)
    (hσ : (Real.cos (c.φc + c.dφ / Real.sqrt 12) +
      Real.cos (c.φc - c.dφ / Real.sqrt 12)) / 2 ≠ 0) :
    let σbar := (Real.cos (c.φc + c.dφ / Real.sqrt 12) +
      Real.cos (c.φc - c.dφ / Real.sqrt 12)) / 2
    let ησStar := awbEtaSigma3 P hi H0 ε u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ
    let ησi := gauss2x2CellRule.applyOn c ησStar
    let C := localC3 P ησi σbar (ε * u0) (ε * u2) (ε * u4) (ε * v1) c.φc c.dθ c.dφ
    C = hi - H0 ∧
      ∀ θ φ, localEta3 P C (ε * u0) (ε * u1) (ε * u2) (ε * u3) (ε * u4) (ε * u5)
          (ε * v0) (ε * v1) (ε * v3) c.θc c.φc c.dθ c.dφ θ φ =
        awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ θ φ - H0 := by
  intro σbar ησStar ησi C
  have havg := localEtaSigma3_gauss2x2_avg_eq P ησi (ε * u0) (ε * u1) (ε * u2) (ε * u3) (ε * u4)
    (ε * u5) (ε * v0) (ε * v1) (ε * v3) c.θc c.φc c.dθ c.dφ hσ
  set η0 := fun θ φ ↦ awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ θ φ - H0
  have hshift : ∀ θ φ, localEta3 P C (ε * u0) (ε * u1) (ε * u2) (ε * u3) (ε * u4) (ε * u5)
      (ε * v0) (ε * v1) (ε * v3) c.θc c.φc c.dθ c.dφ θ φ = (C - (hi - H0)) + η0 θ φ := by
    intro θ φ; dsimp only [η0]; rw [localEta3_def, awbHeight3_def, localEta3_def]; ring
  set θM := c.θc - c.dθ / Real.sqrt 12; set θP := c.θc + c.dθ / Real.sqrt 12
  set φM := c.φc - c.dφ / Real.sqrt 12; set φP := c.φc + c.dφ / Real.sqrt 12
  have havg' : (1 / 4 : ℝ) * (((C - (hi - H0)) + η0 θM φM) * Real.cos φM +
      ((C - (hi - H0)) + η0 θM φP) * Real.cos φP + ((C - (hi - H0)) + η0 θP φM) * Real.cos φM +
      ((C - (hi - H0)) + η0 θP φP) * Real.cos φP) = ησi := by
    dsimp only at havg; rw [← hshift, ← hshift, ← hshift, ← hshift]; exact havg
  have hησi : ησi = (1 / 4 : ℝ) * (η0 θM φM * Real.cos φM + η0 θM φP * Real.cos φP +
      η0 θP φM * Real.cos φM + η0 θP φP * Real.cos φP) := by
    change gauss2x2CellRule.applyOn c ησStar = _
    rw [CellQuadRule.applyOn_def, Fin.sum_univ_four]
    simp only [gauss2x2CellRule_weights, gauss2x2CellRule_nodes_zero, gauss2x2CellRule_nodes_one,
      gauss2x2CellRule_nodes_two, gauss2x2CellRule_nodes_three, cellQuadPoint_def,
      ησStar, awbEtaSigma3_def, sigmaCoord_def, smul_eq_mul, η0, θM, θP, φM, φP]
    ring_nf
  have hlin : (C - (hi - H0)) * σbar + ησi = ησi := by
    conv_rhs => rw [← havg']
    rw [hησi]; dsimp only [σbar, φM, φP]; ring
  have hC : C = hi - H0 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (C - (hi - H0)) * σbar = 0)).resolve_right hσ)
  exact ⟨hC, fun θ φ ↦ by rw [hshift θ φ, hC, sub_self, zero_add]⟩

/-! ### 2. Exact Linear-in-$\epsilon$ Coefficient and Fixed-Mesh Asymptotic Decomposition -/

/-- Cell interior non-conservative pressure and geometric source integrand separating the Coriolis
metric derivative `dσdφCoriolis` (multiplying `sourcePhi1`) from `dσdφMetric` (multiplying
`dimSourcePhi2`). -/
@[expose] noncomputable def semidiscreteVolumeIntegrandSplitCoriolis (P : SphericalParams)
    (σ dσdφCoriolis dσdφMetric : ℝ × ℝ → ℝ)
    (Pcell : ℝ × ℝ → Fin 3 → ℝ) (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Fin 3 → ℝ :=
  let W := augState4 (Pcell x) (σ x)
  dpησdθ x • dimPressureTheta P.g W + dpησdφ x • dimPressurePhi P.g W +
    dσdφCoriolis x • sourcePhi1 P.R P.Ω W +
    dσdφMetric x • dimSourcePhi2 P.g (W 0) (pησTilde x) (W 3)

theorem semidiscreteVolumeIntegrandSplitCoriolis_def (P : SphericalParams)
    (σ dσdφCoriolis dσdφMetric : ℝ × ℝ → ℝ)
    (Pcell : ℝ × ℝ → Fin 3 → ℝ) (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    semidiscreteVolumeIntegrandSplitCoriolis P σ dσdφCoriolis dσdφMetric
        Pcell pησTilde dpησdθ dpησdφ x =
      let W := augState4 (Pcell x) (σ x)
      dpησdθ x • dimPressureTheta P.g W + dpησdφ x • dimPressurePhi P.g W +
        dσdφCoriolis x • sourcePhi1 P.R P.Ω W +
        dσdφMetric x • dimSourcePhi2 P.g (W 0) (pησTilde x) (W 3) := rfl

theorem semidiscreteVolumeIntegrand_eq_splitCoriolis (P : SphericalParams)
    (σ dσdφ : ℝ × ℝ → ℝ) (Pcell : ℝ × ℝ → Fin 3 → ℝ)
    (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    semidiscreteVolumeIntegrand P σ dσdφ Pcell pησTilde dpησdθ dpησdφ x =
      semidiscreteVolumeIntegrandSplitCoriolis P σ dσdφ dσdφ Pcell pησTilde dpησdθ dpησdφ x := by
  rw [semidiscreteVolumeIntegrand_def, semidiscreteVolumeIntegrandSplitCoriolis_def]
  dsimp only; rw [smul_add]; abel

/-- Repaired third-order 2-point Gauss semidiscrete operator on cell `c` in which `sourcePhi1` uses
the frozen cell-center derivative `-Real.sin c.φc` matching `(4.11)`, while
`dimSourcePhi2` retains `dσdφ` so hydrostatic pressure splitting cancels identically. -/
@[expose] noncomputable def semidiscreteRHSOrder3FrozenCoriolis (P : SphericalParams)
    (Pvisc : Polynomial ℝ) (c : CartesianCell2D) (σ dσdφ : ℝ × ℝ → ℝ)
    (wMinus wPlus : NeighborDir → ℝ × ℝ → Fin 3 → ℝ)
    (ησMinus ησPlus : NeighborDir → ℝ × ℝ → ℝ)
    (Pcell : ℝ × ℝ → Fin 3 → ℝ) (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ) : Fin 3 → ℝ :=
  -(1 / (P.R * cellArea c)) •
    (∑ dir : NeighborDir, edgeLength c dir • unitRuleApplyOn gauss2Rule1D c dir
        (semidiscreteEdgeIntegrand P.g Pvisc σ wMinus wPlus ησMinus ησPlus dir) +
      cellArea c • gauss2x2CellRule.applyOn c
        (semidiscreteVolumeIntegrandSplitCoriolis P σ (fun _ ↦ -Real.sin c.φc) dσdφ
          Pcell pησTilde dpησdθ dpησdφ))

theorem semidiscreteRHSOrder3FrozenCoriolis_def (P : SphericalParams)
    (Pvisc : Polynomial ℝ) (c : CartesianCell2D) (σ dσdφ : ℝ × ℝ → ℝ)
    (wMinus wPlus : NeighborDir → ℝ × ℝ → Fin 3 → ℝ)
    (ησMinus ησPlus : NeighborDir → ℝ × ℝ → ℝ)
    (Pcell : ℝ × ℝ → Fin 3 → ℝ) (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ) :
    semidiscreteRHSOrder3FrozenCoriolis P Pvisc c σ dσdφ wMinus wPlus ησMinus ησPlus
        Pcell pησTilde dpησdθ dpησdφ =
      -(1 / (P.R * cellArea c)) •
        (∑ dir : NeighborDir, edgeLength c dir • unitRuleApplyOn gauss2Rule1D c dir
            (semidiscreteEdgeIntegrand P.g Pvisc σ wMinus wPlus ησMinus ησPlus dir) +
          cellArea c • gauss2x2CellRule.applyOn c
            (semidiscreteVolumeIntegrandSplitCoriolis P σ (fun _ ↦ -Real.sin c.φc) dσdφ
              Pcell pησTilde dpησdθ dpησdφ)) := rfl

/-- Exact linear-in-$\epsilon$ coefficient of `semidiscreteRHSOrder3` on cell `c` for the
third-order local geostrophic state, capturing the $2 \times 2$ Gauss mismatch between
$f(\varphi_i \pm \Delta\varphi/\sqrt{12})$ and the frozen cell-center parameter $f_i$. -/
@[expose] noncomputable def awbOrder3LinearCoeff (P : SphericalParams) (c : CartesianCell2D)
    (hi u0 u1 u2 v0 : ℝ) : Fin 3 → ℝ :=
  let δφ := c.dφ / Real.sqrt 12
  let φPlus := c.φc + δφ; let φMinus := c.φc - δφ
  let fi := coriolisParam P.Ω c.φc
  let dfPlus := coriolisParam P.Ω φPlus - fi; let dfMinus := coriolisParam P.Ω φMinus - fi
  ![0,
    (hi / 2) * (dfPlus * (v0 - u1 * δφ) + dfMinus * (v0 + u1 * δφ)),
    -(hi / 2) * (sigmaCoord φPlus * dfPlus * (u0 + u2 * δφ) +
      sigmaCoord φMinus * dfMinus * (u0 - u2 * δφ))]

theorem awbOrder3LinearCoeff_def (P : SphericalParams) (c : CartesianCell2D)
    (hi u0 u1 u2 v0 : ℝ) :
    awbOrder3LinearCoeff P c hi u0 u1 u2 v0 =
      let δφ := c.dφ / Real.sqrt 12
      let φPlus := c.φc + δφ; let φMinus := c.φc - δφ
      let fi := coriolisParam P.Ω c.φc
      let dfPlus := coriolisParam P.Ω φPlus - fi; let dfMinus := coriolisParam P.Ω φMinus - fi
      ![0,
        (hi / 2) * (dfPlus * (v0 - u1 * δφ) + dfMinus * (v0 + u1 * δφ)),
        -(hi / 2) * (sigmaCoord φPlus * dfPlus * (u0 + u2 * δφ) +
          sigmaCoord φMinus * dfMinus * (u0 - u2 * δφ))] := rfl

@[simp] theorem awbOrder3LinearCoeff_zero (P : SphericalParams) (c : CartesianCell2D)
    (hi u0 u1 u2 v0 : ℝ) : awbOrder3LinearCoeff P c hi u0 u1 u2 v0 0 = 0 := rfl

@[simp] theorem awbOrder3LinearCoeff_one (P : SphericalParams) (c : CartesianCell2D)
    (hi u0 u1 u2 v0 : ℝ) :
    awbOrder3LinearCoeff P c hi u0 u1 u2 v0 1 =
      (hi / 2) *
        ((coriolisParam P.Ω (c.φc + c.dφ / Real.sqrt 12) - coriolisParam P.Ω c.φc) *
            (v0 - u1 * (c.dφ / Real.sqrt 12)) +
          (coriolisParam P.Ω (c.φc - c.dφ / Real.sqrt 12) - coriolisParam P.Ω c.φc) *
            (v0 + u1 * (c.dφ / Real.sqrt 12))) := rfl

@[simp] theorem awbOrder3LinearCoeff_two (P : SphericalParams) (c : CartesianCell2D)
    (hi u0 u1 u2 v0 : ℝ) :
    awbOrder3LinearCoeff P c hi u0 u1 u2 v0 2 =
      -(hi / 2) *
        (sigmaCoord (c.φc + c.dφ / Real.sqrt 12) *
            (coriolisParam P.Ω (c.φc + c.dφ / Real.sqrt 12) - coriolisParam P.Ω c.φc) *
            (u0 + u2 * (c.dφ / Real.sqrt 12)) +
          sigmaCoord (c.φc - c.dφ / Real.sqrt 12) *
            (coriolisParam P.Ω (c.φc - c.dφ / Real.sqrt 12) - coriolisParam P.Ω c.φc) *
            (u0 - u2 * (c.dφ / Real.sqrt 12))) := rfl

/-- Closed-form trigonometric evaluation of component `1` of `awbOrder3LinearCoeff` when $u_1 = 0$:
$-2 \Omega h_i v_0 \sin\varphi_i \bigl(1 - \cos(\Delta\varphi / \sqrt{12})\bigr)$. -/
theorem awbOrder3LinearCoeff_meridional_const (P : SphericalParams) (c : CartesianCell2D)
    (hi u0 u2 v0 : ℝ) :
    awbOrder3LinearCoeff P c hi u0 0 u2 v0 1 =
      -2 * P.Ω * hi * v0 * Real.sin c.φc * (1 - Real.cos (c.dφ / Real.sqrt 12)) := by
  rw [awbOrder3LinearCoeff_one, coriolisParam_def, coriolisParam_def, coriolisParam_def,
    Real.sin_add, Real.sin_sub]; ring

private lemma inv_sqrt12_bounds :
    (-1 / 2 : ℝ) ≤ 1 / Real.sqrt 12 ∧ (1 / Real.sqrt 12 : ℝ) ≤ 1 / 2 := by
  have hs : (2 : ℝ) ≤ Real.sqrt 12 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 1 / Real.sqrt 12 := by positivity
  exact ⟨by linarith, div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs⟩

private lemma gauss2_edgeQuadPoint_mem_cellSet (c : CartesianCell2D) (dir : NeighborDir)
    (l : Fin 2) : edgeQuadPoint c dir gauss2Rule1D l ∈ cellSet c := by
  rw [edgeQuadPoint_def]; obtain ⟨h1, h2⟩ := inv_sqrt12_bounds
  fin_cases l
  · change edgePoint c dir (gauss2Rule1D.nodes 0 - 1 / 2) ∈ cellSet c
    rw [gauss2Rule1D_nodes_zero_sub_half]
    exact edgePoint_mem_cellSet c dir (by linarith) (by linarith)
  · change edgePoint c dir (gauss2Rule1D.nodes 1 - 1 / 2) ∈ cellSet c
    rw [gauss2Rule1D_nodes_one_sub_half]; exact edgePoint_mem_cellSet c dir h1 h2

private lemma gauss2x2_cellQuadPoint_mem_cellSet (c : CartesianCell2D) (l : Fin 4) :
    cellQuadPoint c gauss2x2CellRule l ∈ cellSet c := by
  rw [mem_cellSet_iff, cellQuadPoint_def, θLeft_def, θRight_def, φBottom_def, φTop_def]
  have h2 := inv_sqrt12_bounds.2; have hpos : (0 : ℝ) ≤ 1 / Real.sqrt 12 := by positivity
  have hdθ : 0 < c.dθ := c.hdθ; have hdφ : 0 < c.dφ := c.hdφ
  have hnode : |(gauss2x2CellRule.nodes l).1| ≤ 1 / 2 ∧
      |(gauss2x2CellRule.nodes l).2| ≤ 1 / 2 := by
    fin_cases l
    · dsimp; rw [gauss2x2CellRule_nodes_zero, abs_neg, abs_of_nonneg hpos]; exact ⟨h2, h2⟩
    · dsimp; rw [gauss2x2CellRule_nodes_one, abs_neg, abs_of_nonneg hpos]; exact ⟨h2, h2⟩
    · dsimp; rw [gauss2x2CellRule_nodes_two, abs_neg, abs_of_nonneg hpos]; exact ⟨h2, h2⟩
    · dsimp; rw [gauss2x2CellRule_nodes_three, abs_of_nonneg hpos]; exact ⟨h2, h2⟩
  rcases abs_le.mp hnode.1 with ⟨hx1, hx2⟩; rcases abs_le.mp hnode.2 with ⟨hy1, hy2⟩
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma deriv_awbTildeEtaSigma3_theta (P : SphericalParams)
    (hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ : ℝ) :
    deriv (fun θ' ↦ awbTildeEtaSigma3 P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ
        (θ', φ)) θ =
      (P.R * coriolisParam P.Ω φi / P.g) *
        awbSigmaVelPhi3 ε v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ * sigmaCoord φ := by
  set hStar : ℝ → ℝ := fun θ' ↦ awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ' φ
  have hh_diff : DifferentiableAt ℝ hStar θ := by
    rw [show hStar = fun θ' ↦ hi + ε * localEta3 P 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ' φ
      from funext fun θ' ↦ awbHeight3_eq_add_mul P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ' φ]
    simp only [localEta3_def]; fun_prop
  rw [show (fun θ' ↦ awbTildeEtaSigma3 P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ (θ', φ))
      = fun θ' ↦ (hStar θ' - H0 + p0a / (P.ρ * P.g)) * sigmaCoord φ from
      funext fun θ' ↦ awbTildeEtaSigma3_eq P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ
        (θ', φ),
    (((hh_diff.hasDerivAt.sub_const H0).add_const (p0a / (P.ρ * P.g))).mul_const
      (sigmaCoord φ)).deriv]
  have hgrad := (awb3_geostrophic_relations P hi H0 ε u0 u1 u2 u3 u4 u5 v0 v1 v3
    θi φi dθ dφ).2.1 θ φ
  have hg : P.g ≠ 0 := P.g_ne_zero
  have hdiv : deriv (fun θ' ↦ awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ' φ) θ =
      (P.R * coriolisParam P.Ω φi *
        awbSigmaVelPhi3 ε v0 v1 u1 v3 u5 u3 θi φi dθ dφ θ φ) / P.g := by
    rw [eq_div_iff hg, mul_comm _ P.g]; exact hgrad
  rw [hdiv]; ring

private lemma deriv_awbTildeEtaSigma3_phi (P : SphericalParams)
    (hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ : ℝ) :
    deriv (fun φ' ↦ awbTildeEtaSigma3 P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ
        (θ, φ')) φ =
      -((P.R * coriolisParam P.Ω φi / P.g) *
          awbVelTheta3 ε u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ φ) * sigmaCoord φ -
        (awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ - H0 +
          p0a / (P.ρ * P.g)) * Real.sin φ := by
  set hStar : ℝ → ℝ := fun φ' ↦ awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ'
  have hh_diff : DifferentiableAt ℝ hStar φ := by
    rw [show hStar = fun φ' ↦ hi + ε * localEta3 P 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ'
      from funext fun φ' ↦ awbHeight3_eq_add_mul P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ']
    simp only [localEta3_def]; fun_prop
  have hcos : HasDerivAt sigmaCoord (-Real.sin φ) φ := by
    rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]; exact Real.hasDerivAt_cos φ
  rw [show (fun φ' ↦ awbTildeEtaSigma3 P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ (θ, φ'))
      = fun φ' ↦ (hStar φ' - H0 + p0a / (P.ρ * P.g)) * sigmaCoord φ' from
      funext fun φ' ↦ awbTildeEtaSigma3_eq P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ
        (θ, φ'),
    (((hh_diff.hasDerivAt.sub_const H0).add_const (p0a / (P.ρ * P.g))).fun_mul hcos).deriv]
  have hgrad := (awb3_geostrophic_relations P hi H0 ε u0 u1 u2 u3 u4 u5 v0 v1 v3
    θi φi dθ dφ).2.2.1 θ φ
  have hg : P.g ≠ 0 := P.g_ne_zero
  have hdiv : deriv (fun φ' ↦ awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ θ φ') φ =
      (-P.R * coriolisParam P.Ω φi *
        awbVelTheta3 ε u0 u1 u2 u3 u4 u5 θi φi dθ dφ θ φ) / P.g := by
    rw [eq_div_iff hg, mul_comm _ P.g]; exact hgrad
  dsimp only [hStar] at hdiv ⊢
  rw [hdiv]; field_simp [hg]; ring

private noncomputable def edgeRemFθ (P : SphericalParams)
    (hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (γ : ℝ × ℝ) : Fin 3 → ℝ :=
  let u1s := localVelTheta3 u0 u1 u2 u3 u4 u5 θi φi dθ dφ γ.1 γ.2
  let v1s := localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ γ.1 γ.2
  let hStar := hi + ε * localEta3 P 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ γ.1 γ.2
  ![localEta3 P 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ γ.1 γ.2 * u1s,
    hStar * u1s ^ 2, hStar * u1s * v1s / sigmaCoord γ.2]

private noncomputable def edgeRemFφ (P : SphericalParams)
    (hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (γ : ℝ × ℝ) : Fin 3 → ℝ :=
  let u1s := localVelTheta3 u0 u1 u2 u3 u4 u5 θi φi dθ dφ γ.1 γ.2
  let v1s := localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ γ.1 γ.2
  let hStar := hi + ε * localEta3 P 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ γ.1 γ.2
  ![localEta3 P 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ γ.1 γ.2 * v1s,
    hStar * u1s * v1s, hStar * v1s ^ 2 / sigmaCoord γ.2]

private lemma semidiscreteEdgeIntegrand_awb3_quad (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (dir : NeighborDir) (γ : ℝ × ℝ)
    (hσ : sigmaCoord γ.2 ≠ 0)
    (_hh : awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ γ.1 γ.2 ≠ 0) :
    let wStar := awbState3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ
    let ησTilde := awbTildeEtaSigma3 P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ
    let n := edgeNormal dir
    let u1s := localVelTheta3 u0 u1 u2 u3 u4 u5 θi φi dθ dφ γ.1 γ.2
    let v1s := localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ γ.1 γ.2
    semidiscreteEdgeIntegrand P.g Pvisc (fun x ↦ sigmaCoord x.2)
        (fun _ ↦ wStar) (fun _ ↦ wStar) (fun _ ↦ ησTilde) (fun _ ↦ ησTilde) dir γ =
      ε • ![hi * (n.1 * u1s + n.2 * v1s), 0, 0] +
        (ε ^ 2) • (n.1 • edgeRemFθ P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ γ +
          n.2 • edgeRemFφ P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ γ) := by
  intro wStar ησTilde n u1s v1s
  rw [semidiscreteEdgeIntegrand_def, numericalFlux2D_consistent]
  have hh_eq := awbHeight3_eq_add_mul P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ γ.1 γ.2
  refine fin3_ext ?_ ?_ ?_
  · simp only [normalFlux_zero, augState4_one, augState4_two, augState4_three, wStar,
      awbState3_one, awbState3_two, awbVelTheta3_def, awbSigmaVelPhi3_def, edgeRemFθ, edgeRemFφ,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    dsimp only [n, u1s, v1s]; field_simp [hσ]; rw [hh_eq]; ring
  · simp only [normalFlux_one, augState4_zero, augState4_one, augState4_two, augState4_three,
      wStar, awbState3_zero, awbState3_one, awbState3_two, awbVelTheta3_def, awbSigmaVelPhi3_def,
      edgeRemFθ, edgeRemFφ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    dsimp only [n, u1s, v1s]; field_simp [_hh, hσ]; rw [hh_eq]; ring
  · simp only [normalFlux_two, augState4_zero, augState4_one, augState4_two, augState4_three,
      wStar, awbState3_zero, awbState3_one, awbState3_two, awbVelTheta3_def, awbSigmaVelPhi3_def,
      edgeRemFθ, edgeRemFφ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
    dsimp only [n, u1s, v1s]; field_simp [_hh, hσ]; rw [hh_eq]; ring

private noncomputable def volLinearVec (P : SphericalParams) (dσdφCor : ℝ × ℝ → ℝ)
    (hi u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (x : ℝ × ℝ) : Fin 3 → ℝ :=
  let u1s := localVelTheta3 u0 u1 u2 u3 u4 u5 θi φi dθ dφ x.1 x.2
  let v1s := localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ x.1 x.2
  let df := coriolisParam P.Ω φi + 2 * P.Ω * dσdφCor x
  ![0, hi * P.R * df * v1s, -hi * sigmaCoord x.2 * P.R * df * u1s]

private noncomputable def volRemVec (P : SphericalParams) (dσdφCor : ℝ × ℝ → ℝ)
    (hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (x : ℝ × ℝ) : Fin 3 → ℝ :=
  let u1s := localVelTheta3 u0 u1 u2 u3 u4 u5 θi φi dθ dφ x.1 x.2
  let v1s := localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi dθ dφ x.1 x.2
  let η1 := localEta3 P 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x.1 x.2
  let hStar := hi + ε * η1
  let df := coriolisParam P.Ω φi + 2 * P.Ω * dσdφCor x
  ![0,
    η1 * P.R * df * v1s + dσdφCor x * hStar * u1s * v1s / sigmaCoord x.2,
    -η1 * sigmaCoord x.2 * P.R * df * u1s - dσdφCor x * hStar * u1s ^ 2]

private lemma semidiscreteVolumeIntegrand_awb3_quad (P : SphericalParams)
    (dσdφCor : ℝ × ℝ → ℝ) (hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ : ℝ) (x : ℝ × ℝ)
    (hσ : sigmaCoord x.2 ≠ 0)
    (_hh : awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x.1 x.2 ≠ 0) :
    let wStar := awbState3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ
    let ησTilde := awbTildeEtaSigma3 P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ
    semidiscreteVolumeIntegrandSplitCoriolis P (fun y ↦ sigmaCoord y.2) dσdφCor
        (fun y ↦ -Real.sin y.2) wStar ησTilde
        (fun y ↦ deriv (fun θ' ↦ ησTilde (θ', y.2)) y.1)
        (fun y ↦ deriv (fun φ' ↦ ησTilde (y.1, φ')) y.2) x =
      ε • volLinearVec P dσdφCor hi u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x +
        (ε ^ 2) • volRemVec P dσdφCor hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x := by
  intro wStar ησTilde
  rw [semidiscreteVolumeIntegrandSplitCoriolis_def]
  have hdθ := deriv_awbTildeEtaSigma3_theta P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3
    θi φi dθ dφ x.1 x.2
  have hdφ := deriv_awbTildeEtaSigma3_phi P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3
    θi φi dθ dφ x.1 x.2
  have hh_eq := awbHeight3_eq_add_mul P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x.1 x.2
  have hη_eq := awbTildeEtaSigma3_eq P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi dθ dφ x
  have hg : P.g ≠ 0 := P.g_ne_zero
  refine fin3_ext ?_ ?_ ?_
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dimPressureTheta_zero, dimPressurePhi_zero,
      sourcePhi1_zero, dimSourcePhi2_zero, volLinearVec, volRemVec, Matrix.cons_val_zero]; ring
  · dsimp only [wStar, ησTilde]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dimPressureTheta_one, dimPressurePhi_one,
      sourcePhi1_one, dimSourcePhi2_one, augState4_zero, augState4_one, augState4_two,
      augState4_three, hdθ, awbState3_zero, awbState3_one, awbState3_two, awbVelTheta3_def,
      awbSigmaVelPhi3_def, volLinearVec, volRemVec, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [_hh, hσ, hg]; rw [hh_eq]; ring
  · dsimp only [wStar, ησTilde]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dimPressureTheta_two, dimPressurePhi_two,
      sourcePhi1_two, dimSourcePhi2_two, augState4_zero, augState4_one, augState4_three, hdφ,
      hη_eq, awbState3_zero, awbState3_one, awbVelTheta3_def, volLinearVec, volRemVec,
      Matrix.cons_val]
    field_simp [_hh, hσ, hg]; rw [hh_eq]; ring

private lemma gauss2_edge_div_zero (c : CartesianCell2D) (u0 u1 u2 u3 u4 u5 v0 v1 v3 : ℝ) :
    ∑ dir : NeighborDir, edgeLength c dir * unitRuleApplyOn gauss2Rule1D c dir
      (fun γ ↦ (edgeNormal dir).1 * localVelTheta3 u0 u1 u2 u3 u4 u5 c.θc c.φc c.dθ c.dφ γ.1 γ.2 +
        (edgeNormal dir).2 *
          localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 c.θc c.φc c.dθ c.dφ γ.1 γ.2) = 0 := by
  rw [sum_neighborDir]
  simp only [edgeLength_north, edgeLength_west, edgeLength_east, edgeLength_south,
    edgeNormal_north, edgeNormal_west, edgeNormal_east, edgeNormal_south,
    unitRuleApplyOn_eq_sum, Fin.sum_univ_two, gauss2Rule1D_weights, edgeQuadPoint_def,
    gauss2Rule1D_nodes_zero_sub_half, gauss2Rule1D_nodes_one_sub_half,
    edgePoint_north, edgePoint_west, edgePoint_east, edgePoint_south,
    θLeft_def, θRight_def, φBottom_def, φTop_def, localVelTheta3_def, localSigmaVelPhi3_def,
    smul_eq_mul]
  ring_nf

private noncomputable def rhsRemCoeff (P : SphericalParams) (c : CartesianCell2D)
    (dσdφCor : ℝ × ℝ → ℝ) (hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 : ℝ) : Fin 3 → ℝ :=
  -(1 / (P.R * cellArea c)) •
    (∑ dir : NeighborDir, edgeLength c dir • unitRuleApplyOn gauss2Rule1D c dir
        (fun γ ↦ (edgeNormal dir).1 •
            edgeRemFθ P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ γ +
          (edgeNormal dir).2 •
            edgeRemFφ P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ γ) +
      cellArea c • gauss2x2CellRule.applyOn c
        (volRemVec P dσdφCor hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ))

private lemma splitCoriolisRHS_awb3_eq_quad (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D) (dσdφCor : ℝ × ℝ → ℝ)
    (hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 : ℝ)
    (hσ : ∀ φ ∈ Set.Icc (φBottom c) (φTop c), sigmaCoord φ ≠ 0)
    (hh : ∀ x ∈ cellSet c,
      awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ x.1 x.2 ≠ 0) :
    let wStar := awbState3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ
    let ησTilde := awbTildeEtaSigma3 P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ
    (-(1 / (P.R * cellArea c))) •
        (∑ dir : NeighborDir, edgeLength c dir • unitRuleApplyOn gauss2Rule1D c dir
            (semidiscreteEdgeIntegrand P.g Pvisc (fun x ↦ sigmaCoord x.2)
              (fun _ ↦ wStar) (fun _ ↦ wStar) (fun _ ↦ ησTilde) (fun _ ↦ ησTilde) dir) +
          cellArea c • gauss2x2CellRule.applyOn c
            (semidiscreteVolumeIntegrandSplitCoriolis P (fun x ↦ sigmaCoord x.2) dσdφCor
              (fun x ↦ -Real.sin x.2) wStar ησTilde
              (fun x ↦ deriv (fun θ' ↦ ησTilde (θ', x.2)) x.1)
              (fun x ↦ deriv (fun φ' ↦ ησTilde (x.1, φ')) x.2))) =
      ε • (-(1 / P.R) • gauss2x2CellRule.applyOn c
          (volLinearVec P dσdφCor hi u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ)) +
        (ε ^ 2) • rhsRemCoeff P c dσdφCor hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 := by
  intro wStar ησTilde
  set gLin : NeighborDir → ℝ × ℝ → ℝ := fun dir γ ↦
    (edgeNormal dir).1 * localVelTheta3 u0 u1 u2 u3 u4 u5 c.θc c.φc c.dθ c.dφ γ.1 γ.2 +
      (edgeNormal dir).2 * localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 c.θc c.φc c.dθ c.dφ γ.1 γ.2
  have hedge (dir : NeighborDir) (l : Fin 2) :=
    semidiscreteEdgeIntegrand_awb3_quad P Pvisc hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3
      c.θc c.φc c.dθ c.dφ dir (edgeQuadPoint c dir gauss2Rule1D l)
      (hσ _ (by have hm := gauss2_edgeQuadPoint_mem_cellSet c dir l; rw [mem_cellSet_iff] at hm
                exact ⟨hm.2.2.1, hm.2.2.2⟩))
      (hh _ (gauss2_edgeQuadPoint_mem_cellSet c dir l))
  have hvol (l : Fin 4) :=
    semidiscreteVolumeIntegrand_awb3_quad P dσdφCor hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3
      c.θc c.φc c.dθ c.dφ (cellQuadPoint c gauss2x2CellRule l)
      (hσ _ (by have hm := gauss2x2_cellQuadPoint_mem_cellSet c l; rw [mem_cellSet_iff] at hm
                exact ⟨hm.2.2.1, hm.2.2.2⟩))
      (hh _ (gauss2x2_cellQuadPoint_mem_cellSet c l))
  dsimp only at hedge hvol
  have hdiv : ∑ dir : NeighborDir,
      edgeLength c dir * unitRuleApplyOn gauss2Rule1D c dir (gLin dir) = 0 :=
    gauss2_edge_div_zero c u0 u1 u2 u3 u4 u5 v0 v1 v3
  simp only [sum_neighborDir, unitRuleApplyOn_eq_sum, Fin.sum_univ_two, smul_eq_mul] at hdiv
  have harea : cellArea c ≠ 0 := (cellArea_pos c).ne'
  have hR : P.R ≠ 0 := P.R_ne_zero
  dsimp only [wStar, ησTilde]
  simp only [rhsRemCoeff, unitRuleApplyOn_eq_sum, CellQuadRule.applyOn_def]
  simp_rw [hedge, hvol]
  refine fin3_ext ?_ ?_ ?_
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      volLinearVec, volRemVec, sum_neighborDir, Fin.sum_univ_two, Fin.sum_univ_four]
    dsimp only [gLin] at hdiv
    field_simp [hR, harea]
    linear_combination -(ε * hi) * hdiv
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, sum_neighborDir, Fin.sum_univ_two, Fin.sum_univ_four]
    field_simp [hR, harea]; ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val,
      sum_neighborDir, Fin.sum_univ_two, Fin.sum_univ_four]
    field_simp [hR, harea]; ring

private lemma volLinearVec_gauss2x2_eq_linearCoeff (P : SphericalParams) (c : CartesianCell2D)
    (hi u0 u1 u2 u3 u4 u5 v0 v1 v3 : ℝ) :
    -(1 / P.R) • gauss2x2CellRule.applyOn c
        (volLinearVec P (fun x ↦ -Real.sin x.2) hi u0 u1 u2 u3 u4 u5 v0 v1 v3
          c.θc c.φc c.dθ c.dφ) =
      awbOrder3LinearCoeff P c hi u0 u1 u2 v0 := by
  have hR : P.R ≠ 0 := P.R_ne_zero
  set φP := c.φc + c.dφ / Real.sqrt 12; set φM := c.φc - c.dφ / Real.sqrt 12
  have hφP : c.φc + 1 / Real.sqrt 12 * c.dφ = φP := by dsimp only [φP]; ring
  have hφM : c.φc + -(1 / Real.sqrt 12) * c.dφ = φM := by dsimp only [φM]; ring
  have hP : φP - c.φc = c.dφ / Real.sqrt 12 := by dsimp only [φP]; ring
  have hM : φM - c.φc = -(c.dφ / Real.sqrt 12) := by dsimp only [φM]; ring
  have hsq12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hP' : (Real.sqrt 12 * c.φc + c.dφ) / Real.sqrt 12 = φP := by
    dsimp only [φP]; field_simp
  have hM' : (Real.sqrt 12 * c.φc - c.dφ) / Real.sqrt 12 = φM := by
    dsimp only [φM]; field_simp
  refine fin3_ext ?_ ?_ ?_
  · simp only [Pi.smul_apply, CellQuadRule.applyOn_def, Finset.sum_apply, volLinearVec,
      smul_eq_mul, Matrix.cons_val_zero, mul_zero, Finset.sum_const_zero, awbOrder3LinearCoeff_zero]
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [CellQuadRule.applyOn_def, Fin.sum_univ_four, awbOrder3LinearCoeff_one]
    simp only [gauss2x2CellRule_weights, gauss2x2CellRule_nodes_zero, gauss2x2CellRule_nodes_one,
      gauss2x2CellRule_nodes_two, gauss2x2CellRule_nodes_three, cellQuadPoint_def, hφP, hφM,
      volLinearVec, localSigmaVelPhi3_def, coriolisParam_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hP, hM]; field_simp [hR]; rw [hP', hM', hsq12]; ring
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [CellQuadRule.applyOn_def, Fin.sum_univ_four, awbOrder3LinearCoeff_two]
    simp only [gauss2x2CellRule_weights, gauss2x2CellRule_nodes_zero, gauss2x2CellRule_nodes_one,
      gauss2x2CellRule_nodes_two, gauss2x2CellRule_nodes_three, cellQuadPoint_def, hφP, hφM,
      volLinearVec, localVelTheta3_def, coriolisParam_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val]
    rw [hP, hM]; field_simp [hR]; rw [hP', hM', hsq12]; ring

private noncomputable def paramCellBox (θi φi cθ rφ : ℝ) : Set (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
  Set.Icc (-1) 1 ×ˢ
    ((Set.Icc 0 cθ ×ˢ Set.Icc 0 rφ) ×ˢ
      (Set.Icc (θi - cθ / 2) (θi + cθ / 2) ×ˢ Set.Icc (φi - rφ / 2) (φi + rφ / 2)))

private lemma mem_paramCellBox_of_mem_cellSet {θi φi cθ rφ ε : ℝ} {c : CartesianCell2D}
    (hε : |ε| ≤ 1) (hθc : c.θc = θi) (hφc : c.φc = φi) (hdθ : c.dθ ≤ cθ) (hdφ : c.dφ ≤ rφ)
    {x : ℝ × ℝ} (hx : x ∈ cellSet c) :
    (ε, (c.dθ, c.dφ), x) ∈ paramCellBox θi φi cθ rφ := by
  rw [mem_cellSet_iff, θLeft_def, θRight_def, φBottom_def, φTop_def, hθc, hφc] at hx
  exact ⟨abs_le.mp hε, ⟨⟨c.hdθ.le, hdθ⟩, ⟨c.hdφ.le, hdφ⟩⟩,
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

private lemma awbHeight3_ne_zero_of_bound (P : SphericalParams) (c : CartesianCell2D)
    {θi φi cθ rφ hi Mη ε u0 u1 u2 u3 u4 u5 v0 v1 v3 : ℝ} (hhi : 0 < hi)
    (hMη : ∀ p ∈ paramCellBox θi φi cθ rφ,
      |localEta3 P 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2| ≤ Mη)
    (hε1 : |ε| ≤ 1) (hε : |ε| < hi / (2 * (|Mη| + 1))) (hθc : c.θc = θi) (hφc : c.φc = φi)
    (hdθ : c.dθ ≤ cθ) (hdφ : c.dφ ≤ rφ) :
    ∀ x ∈ cellSet c,
      awbHeight3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ x.1 x.2 ≠ 0 := by
  intro x hx; rw [awbHeight3_eq_add_mul, hθc, hφc]
  have hMη1 : 0 < |Mη| + 1 := by positivity
  have hxM : |localEta3 P 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi c.dθ c.dφ x.1 x.2| ≤ |Mη| + 1 :=
    (hMη _ (mem_paramCellBox_of_mem_cellSet hε1 hθc hφc hdθ hdφ hx)).trans
      (by linarith [le_abs_self Mη])
  have hprod : |ε * localEta3 P 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi c.dθ c.dφ x.1 x.2| <
      hi / 2 := by
    rw [abs_mul]
    calc |ε| * _ ≤ |ε| * (|Mη| + 1) := mul_le_mul_of_nonneg_left hxM (abs_nonneg ε)
      _ < (hi / (2 * (|Mη| + 1))) * (|Mη| + 1) := mul_lt_mul_of_pos_right hε hMη1
      _ = hi / 2 := by field_simp [hMη1.ne']
  exact (by linarith [abs_lt.mp hprod] : 0 < hi + _).ne'

private lemma exists_rhsRemCoeff_bound (P : SphericalParams) (θi φi cθ rφ : ℝ)
    {dσdφCor : ℝ × ℝ → ℝ} (hdσCor : Continuous dσdφCor)
    (hσ : ∀ φ ∈ Set.Icc (φi - rφ / 2) (φi + rφ / 2), sigmaCoord φ ≠ 0)
    (hi u0 u1 u2 u3 u4 u5 v0 v1 v3 : ℝ) :
    ∃ M Mη : ℝ, 0 ≤ M ∧
      (∀ p ∈ paramCellBox θi φi cθ rφ,
        |localEta3 P 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2| ≤ Mη) ∧
      ∀ (ε : ℝ) (c : CartesianCell2D),
        |ε| ≤ 1 → c.θc = θi → c.φc = φi → c.dθ ≤ cθ → c.dφ ≤ rφ →
          ‖rhsRemCoeff P c dσdφCor hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3‖ ≤ M := by
  set S := paramCellBox θi φi cθ rφ
  have hconv : Convex ℝ S :=
    (convex_Icc (-1) 1).prod (((convex_Icc 0 cθ).prod (convex_Icc 0 rφ)).prod
      ((convex_Icc _ _).prod (convex_Icc _ _)))
  have hcomp : IsCompact S :=
    isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
  have hσ_p : ∀ p ∈ S, sigmaCoord p.2.2.2 ≠ 0 := fun p hp ↦ hσ p.2.2.2 hp.2.2.2
  have hcd_σ : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) ↦ sigmaCoord p.2.2.2) S := by
    simp only [sigmaCoord_def]; exact (Real.contDiff_cos.comp (by fun_prop)).contDiffOn
  set uP : ℝ × (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun p ↦ localVelTheta3 u0 u1 u2 u3 u4 u5 θi φi p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2
  set vP : ℝ × (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun p ↦ localSigmaVelPhi3 v0 v1 u1 v3 u5 u3 θi φi p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2
  set ηP : ℝ × (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun p ↦ localEta3 P 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2
  set hP : ℝ × (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ hi + p.1 * ηP p
  have hcd_u : ContDiff ℝ 1 uP := by dsimp only [uP]; simp only [localVelTheta3_def]; fun_prop
  have hcd_v : ContDiff ℝ 1 vP := by dsimp only [vP]; simp only [localSigmaVelPhi3_def]; fun_prop
  have hcd_η : ContDiff ℝ 1 ηP := by dsimp only [ηP]; simp only [localEta3_def]; fun_prop
  have hcd_h : ContDiff ℝ 1 hP := contDiff_const.add (contDiff_fst.mul hcd_η)
  set Fθ : ℝ × (ℝ × ℝ) × (ℝ × ℝ) → Fin 3 → ℝ :=
    fun p ↦ edgeRemFθ P hi p.1 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi p.2.1.1 p.2.1.2 p.2.2
  set Fφ : ℝ × (ℝ × ℝ) × (ℝ × ℝ) → Fin 3 → ℝ :=
    fun p ↦ edgeRemFφ P hi p.1 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi p.2.1.1 p.2.1.2 p.2.2
  set Fvol : ℝ × (ℝ × ℝ) × (ℝ × ℝ) → Fin 3 → ℝ :=
    fun p ↦ volRemVec P dσdφCor hi p.1 u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi p.2.1.1 p.2.1.2 p.2.2
  have hFθ : ContDiffOn ℝ 1 Fθ S := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact (hcd_η.mul hcd_u).contDiffOn
    · exact (hcd_h.mul (hcd_u.pow 2)).contDiffOn
    · exact ((hcd_h.mul hcd_u).mul hcd_v).contDiffOn.div hcd_σ hσ_p
  have hFφ : ContDiffOn ℝ 1 Fφ S := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact (hcd_η.mul hcd_v).contDiffOn
    · exact ((hcd_h.mul hcd_u).mul hcd_v).contDiffOn
    · exact (hcd_h.mul (hcd_v.pow 2)).contDiffOn.div hcd_σ hσ_p
  have hFvol : ContinuousOn Fvol S := continuousOn_pi.mpr fun i ↦ by
    have hc_u := hcd_u.continuous; have hc_v := hcd_v.continuous
    have hc_η := hcd_η.continuous; have hc_h := hcd_h.continuous
    have hc_cor : Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) ↦ dσdφCor p.2.2) :=
      hdσCor.comp (by fun_prop)
    fin_cases i
    · exact continuousOn_const
    · change ContinuousOn (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) ↦
          ηP p * P.R * (coriolisParam P.Ω φi + 2 * P.Ω * dσdφCor p.2.2) * vP p +
            dσdφCor p.2.2 * hP p * uP p * vP p / sigmaCoord p.2.2.2) S
      exact (Continuous.continuousOn (by fun_prop)).add
        ((Continuous.continuousOn (by fun_prop)).div hcd_σ.continuousOn hσ_p)
    · change ContinuousOn (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) ↦
          -ηP p * sigmaCoord p.2.2.2 * P.R *
              (coriolisParam P.Ω φi + 2 * P.Ω * dσdφCor p.2.2) * uP p -
            dσdφCor p.2.2 * hP p * uP p ^ 2) S
      simp only [sigmaCoord_def]; exact Continuous.continuousOn (by fun_prop)
  obtain ⟨Kθ, hLipθ⟩ := hFθ.exists_lipschitzOnWith one_ne_zero hconv hcomp
  obtain ⟨Kφ, hLipφ⟩ := hFφ.exists_lipschitzOnWith one_ne_zero hconv hcomp
  obtain ⟨Kvol, hBvol⟩ := hcomp.exists_bound_of_continuousOn hFvol
  obtain ⟨Mη, hBη⟩ := hcomp.exists_bound_of_continuousOn hcd_η.continuous.continuousOn
  refine ⟨|1 / P.R| * ((Kθ : ℝ) + (Kφ : ℝ) + max Kvol 0), Mη, by positivity,
    fun p hp ↦ by simpa only [Real.norm_eq_abs] using hBη p hp,
    fun ε c hε hθc hφc hdθ_le hdφ_le ↦ ?_⟩
  have hR : P.R ≠ 0 := P.R_ne_zero
  have hdθ_pos : 0 < c.dθ := c.hdθ; have hdφ_pos : 0 < c.dφ := c.hdφ
  have hdθ_ne : c.dθ ≠ 0 := hdθ_pos.ne'; have hdφ_ne : c.dφ ≠ 0 := hdφ_pos.ne'
  have hident : rhsRemCoeff P c dσdφCor hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 =
      (-(1 / P.R)) •
        ((1 / c.dθ) • ∑ l : Fin 2, (1 / 2 : ℝ) •
            (Fθ (ε, (c.dθ, c.dφ), edgeQuadPoint c .east gauss2Rule1D l) -
              Fθ (ε, (c.dθ, c.dφ), edgeQuadPoint c .west gauss2Rule1D l)) +
          (1 / c.dφ) • ∑ l : Fin 2, (1 / 2 : ℝ) •
            (Fφ (ε, (c.dθ, c.dφ), edgeQuadPoint c .north gauss2Rule1D l) -
              Fφ (ε, (c.dθ, c.dφ), edgeQuadPoint c .south gauss2Rule1D l)) +
          gauss2x2CellRule.applyOn c (fun x ↦ Fvol (ε, (c.dθ, c.dφ), x))) := by
    ext i
    simp only [rhsRemCoeff, hθc, hφc, Fθ, Fφ, Fvol, sum_neighborDir, unitRuleApplyOn_eq_sum,
      Fin.sum_univ_two, gauss2Rule1D_weights, edgeLength_north, edgeLength_west, edgeLength_east,
      edgeLength_south, edgeNormal_north, edgeNormal_west, edgeNormal_east, edgeNormal_south,
      cellArea_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hR, hdθ_ne, hdφ_ne]; ring
  rw [hident, norm_smul, Real.norm_eq_abs, abs_neg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hdiff {G : ℝ × (ℝ × ℝ) × (ℝ × ℝ) → Fin 3 → ℝ} {KG : NNReal} (hLipG : LipschitzOnWith KG G S)
      (d1 d2 : NeighborDir) (hlen : ℝ) (hlen_pos : 0 < hlen)
      (hdist : ∀ l : Fin 2, dist (ε, (c.dθ, c.dφ), edgeQuadPoint c d1 gauss2Rule1D l)
        (ε, (c.dθ, c.dφ), edgeQuadPoint c d2 gauss2Rule1D l) = hlen) :
      ‖(1 / hlen) • ∑ l : Fin 2, (1 / 2 : ℝ) •
          (G (ε, (c.dθ, c.dφ), edgeQuadPoint c d1 gauss2Rule1D l) -
            G (ε, (c.dθ, c.dφ), edgeQuadPoint c d2 gauss2Rule1D l))‖ ≤ (KG : ℝ) := by
    have hterm (l : Fin 2) : ‖(1 / 2 : ℝ) •
        (G (ε, (c.dθ, c.dφ), edgeQuadPoint c d1 gauss2Rule1D l) -
          G (ε, (c.dθ, c.dφ), edgeQuadPoint c d2 gauss2Rule1D l))‖ ≤ (1 / 2 : ℝ) * (KG * hlen) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← dist_eq_norm, ← hdist l]
      exact hLipG.dist_le_mul _
        (mem_paramCellBox_of_mem_cellSet hε hθc hφc hdθ_le hdφ_le
          (gauss2_edgeQuadPoint_mem_cellSet c d1 l)) _
        (mem_paramCellBox_of_mem_cellSet hε hθc hφc hdθ_le hdφ_le
          (gauss2_edgeQuadPoint_mem_cellSet c d2 l))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), Fin.sum_univ_two]
    calc (1 / hlen) * ‖_‖
        ≤ (1 / hlen) * ((1 / 2 : ℝ) * (KG * hlen) + (1 / 2 : ℝ) * (KG * hlen)) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hterm 0) (hterm 1)))
            (by positivity)
      _ = KG := by field_simp [hlen_pos.ne']; ring
  have hew := hdiff hLipθ .east .west c.dθ hdθ_pos fun l ↦ by
    simp only [edgeQuadPoint_def, edgePoint_east, edgePoint_west, θRight_def, θLeft_def,
      Prod.dist_eq, dist_self, Real.dist_eq]
    rw [show c.θc + c.dθ / 2 - (c.θc - c.dθ / 2) = c.dθ by ring, abs_of_pos hdθ_pos,
      max_eq_left hdθ_pos.le, max_eq_right hdθ_pos.le, max_eq_right hdθ_pos.le]
  have hns := hdiff hLipφ .north .south c.dφ hdφ_pos fun l ↦ by
    simp only [edgeQuadPoint_def, edgePoint_north, edgePoint_south, φTop_def, φBottom_def,
      Prod.dist_eq, dist_self, Real.dist_eq]
    rw [show c.φc + c.dφ / 2 - (c.φc - c.dφ / 2) = c.dφ by ring, abs_of_pos hdφ_pos,
      max_eq_right hdφ_pos.le, max_eq_right hdφ_pos.le, max_eq_right hdφ_pos.le]
  have hvol_b : ‖gauss2x2CellRule.applyOn c (fun x ↦ Fvol (ε, (c.dθ, c.dφ), x))‖ ≤ max Kvol 0 := by
    rw [CellQuadRule.applyOn_def]
    calc ‖∑ l : Fin 4, gauss2x2CellRule.weights l • Fvol (ε, (c.dθ, c.dφ),
            cellQuadPoint c gauss2x2CellRule l)‖
        ≤ ∑ l : Fin 4, ‖gauss2x2CellRule.weights l • Fvol (ε, (c.dθ, c.dφ),
            cellQuadPoint c gauss2x2CellRule l)‖ := norm_sum_le _ _
      _ ≤ ∑ _l : Fin 4, (1 / 4 : ℝ) * max Kvol 0 := Finset.sum_le_sum fun l _ ↦ by
          rw [gauss2x2CellRule_weights, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
          exact mul_le_mul_of_nonneg_left
            ((hBvol _ (mem_paramCellBox_of_mem_cellSet hε hθc hφc hdθ_le hdφ_le
              (gauss2x2_cellQuadPoint_mem_cellSet c l))).trans (le_max_left _ _)) (by norm_num)
      _ = max Kvol 0 := by simp
  linarith [(norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hew hns))
    hvol_b)]

/-- Exact fixed-mesh asymptotic expansion of `semidiscreteRHSOrder3` on the $\epsilon$-scaled
third-order local geostrophic state: subtracting $\epsilon \cdot \mathrm{awbOrder3LinearCoeff}$
leaves a remainder that is $\mathcal{O}(\epsilon^2)$ as $\epsilon \to 0$. -/
theorem awbOrder3_semidiscreteRHS_asymptotic_decomp (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D) (hi H0 p0a u0 u1 u2 u3 u4 u5 v0 v1 v3 : ℝ)
    (hhi : 0 < hi) (hσ : ∀ φ ∈ Set.Icc (φBottom c) (φTop c), sigmaCoord φ ≠ 0) :
    let wStar : ℝ → ℝ × ℝ → Fin 3 → ℝ := fun ε ↦
      awbState3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ
    let ησTilde : ℝ → ℝ × ℝ → ℝ := fun ε ↦
      awbTildeEtaSigma3 P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ
    (fun ε : ℝ ↦
        semidiscreteRHSOrder3 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
          (fun _ ↦ wStar ε) (fun _ ↦ wStar ε) (fun _ ↦ ησTilde ε) (fun _ ↦ ησTilde ε)
          (wStar ε) (ησTilde ε) (fun x ↦ deriv (fun θ' ↦ ησTilde ε (θ', x.2)) x.1)
          (fun x ↦ deriv (fun φ' ↦ ησTilde ε (x.1, φ')) x.2) -
        ε • awbOrder3LinearCoeff P c hi u0 u1 u2 v0)
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  intro wStar ησTilde
  have hσ' : ∀ φ ∈ Set.Icc (c.φc - c.dφ / 2) (c.φc + c.dφ / 2), sigmaCoord φ ≠ 0 := by
    rwa [← φBottom_def, ← φTop_def]
  obtain ⟨M, Mη, _, hMη, hM⟩ := exists_rhsRemCoeff_bound P c.θc c.φc c.dθ c.dφ
    (dσdφCor := fun x ↦ -Real.sin x.2) (Real.continuous_sin.neg.comp continuous_snd) hσ'
    hi u0 u1 u2 u3 u4 u5 v0 v1 v3
  rw [Asymptotics.isBigO_iff]
  refine ⟨M, Metric.eventually_nhds_iff.mpr ⟨min 1 (hi / (2 * (|Mη| + 1))),
    lt_min zero_lt_one (by positivity), fun ε hε ↦ ?_⟩⟩
  rw [Real.dist_0_eq_abs] at hε
  have hε1 : |ε| ≤ 1 := hε.le.trans (min_le_left _ _)
  have hh := awbHeight3_ne_zero_of_bound P c hhi hMη hε1 (hε.trans_le (min_le_right _ _))
    rfl rfl le_rfl le_rfl
  rw [semidiscreteRHSOrder3_def, semidiscreteRHS_def,
    funext (semidiscreteVolumeIntegrand_eq_splitCoriolis P _ _ _ _ _ _)]
  have hquad := splitCoriolisRHS_awb3_eq_quad P Pvisc c (fun x ↦ -Real.sin x.2)
    hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 hσ hh
  dsimp only [wStar, ησTilde] at hquad ⊢
  rw [hquad, volLinearVec_gauss2x2_eq_linearCoeff, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM ε c hε1 rfl rfl le_rfl le_rfl) (sq_nonneg ε)

/-! ### 3. Compiling Fixed-Mesh Counterexample to Remark 2 -/

private lemma sampleMidlatCell_sigmaCoord_ne_zero :
    ∀ φ ∈ Set.Icc (φBottom sampleMidlatCell) (φTop sampleMidlatCell), sigmaCoord φ ≠ 0 := by
  intro φ hφ
  rw [Set.mem_Icc, φBottom_def, φTop_def, sampleMidlatCell_φc, sampleMidlatCell_dφ] at hφ
  have hpi : 0 < Real.pi := Real.pi_pos
  exact sigmaCoord_ne_zero_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- Compiling counterexample on `earthParams` and `sampleMidlatCell` ($\theta_c = 0$,
$\varphi_c = \pi / 4$, $\Delta\theta = \Delta\varphi = \pi / 180$) with $h_i = 1000$, $H_0 = 0$,
$p_0^a = 0$, $v_0 = 1$, and all other velocity coefficients zero: at fixed mesh, component `1` of
`semidiscreteRHSOrder3` has a strictly nonzero linear-in-$\epsilon$ coefficient and is NOT
$\mathcal{O}(\epsilon^2)$ as $\epsilon \to 0$. -/
theorem awbOrder3_fixedMesh_not_isBigO_sq (Pvisc : Polynomial ℝ) :
    let P := earthParams
    let c := sampleMidlatCell
    let wStar : ℝ → ℝ × ℝ → Fin 3 → ℝ := fun ε ↦
      awbState3 P 1000 ε 0 0 0 0 0 0 1 0 0 c.θc c.φc c.dθ c.dφ
    let ησTilde : ℝ → ℝ × ℝ → ℝ := fun ε ↦
      awbTildeEtaSigma3 P 1000 0 0 ε 0 0 0 0 0 0 1 0 0 c.θc c.φc c.dθ c.dφ
    ¬ ((fun ε : ℝ ↦
        semidiscreteRHSOrder3 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
          (fun _ ↦ wStar ε) (fun _ ↦ wStar ε) (fun _ ↦ ησTilde ε) (fun _ ↦ ησTilde ε)
          (wStar ε) (ησTilde ε) (fun x ↦ deriv (fun θ' ↦ ησTilde ε (θ', x.2)) x.1)
          (fun x ↦ deriv (fun φ' ↦ ησTilde ε (x.1, φ')) x.2) 1)
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2)) := by
  intro P c wStar ησTilde hbigO
  dsimp only [wStar, ησTilde] at hbigO
  have hdecomp := awbOrder3_semidiscreteRHS_asymptotic_decomp P Pvisc c
    1000 0 0 0 0 0 0 0 0 1 0 0 (by norm_num) sampleMidlatCell_sigmaCoord_ne_zero
  have hproj := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).isBigO_comp
    _ _).trans hdecomp
  set L1 := awbOrder3LinearCoeff P c 1000 0 0 0 1 1
  have hlinO : (fun ε : ℝ ↦ ε * L1) =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
    simpa only [ContinuousLinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_sub_cancel] using hbigO.sub hproj
  have hL1_ne : L1 ≠ 0 := by
    dsimp only [L1]; rw [awbOrder3LinearCoeff_meridional_const]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hs12_gt : (1 : ℝ) < Real.sqrt 12 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    set δ := c.dφ / Real.sqrt 12
    have hδ_pos : 0 < δ := by dsimp only [δ, c]; rw [sampleMidlatCell_dφ]; positivity
    have hδ_le_pi : δ ≤ Real.pi := by
      dsimp only [δ, c]; rw [sampleMidlatCell_dφ]
      linarith [div_lt_self (by positivity : 0 < Real.pi / 180) hs12_gt]
    have hcos_lt : Real.cos δ < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hδ_pos.le, hδ_le_pi⟩ hδ_pos
    have hsin_pos : 0 < Real.sin c.φc := by
      dsimp only [c]; rw [sampleMidlatCell_φc, Real.sin_pi_div_four]; positivity
    have hΩ : 0 < P.Ω := by dsimp only [P]; rw [earthParams_Ω]; norm_num
    exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hsin_pos) (by linarith)).ne
  rw [Asymptotics.isBigO_iff] at hlinO; obtain ⟨K, hK⟩ := hlinO
  rw [Metric.eventually_nhds_iff] at hK; obtain ⟨δ₀, hδ₀, hbound⟩ := hK
  have habs_pos : 0 < |L1| := abs_pos.mpr hL1_ne
  set ε₁ := min (δ₀ / 2) (|L1| / (2 * (|K| + 1)))
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hb := hbound (by
    rw [Real.dist_0_eq_abs, abs_of_pos hε₁_pos]; exact (min_le_left _ _).trans_lt (by linarith))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hε₁_pos, abs_sq] at hb
  have hK1 : 0 < |K| + 1 := by positivity
  have hdiv : |L1| ≤ (|K| + 1) * ε₁ := by nlinarith [hb, le_abs_self K, sq_nonneg ε₁, hε₁_pos]
  have hε₁_bound : (|K| + 1) * ε₁ ≤ |L1| / 2 := by
    calc (|K| + 1) * ε₁ ≤ (|K| + 1) * (|L1| / (2 * (|K| + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hK1.le
      _ = |L1| / 2 := by field_simp [hK1.ne']
  linarith

/-! ### 4. Sharp Repaired Asymptotic Well-Balancing Theorems -/

/-- **Sharp Repair (a) — Fixed-Mesh Mass Well-Balancing**: Component `0` (mass conservation) of
`semidiscreteRHSOrder3` is $\mathcal{O}(\epsilon^2)$ at fixed mesh `(c.dθ, c.dφ)` for ALL
third-order divergence-free velocity coefficients `(u0, u1, u2, u3, u4, u5, v0, v1, v3)`. -/
theorem awbOrder3_mass_isBigO_fixedMesh (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D) (hi H0 p0a u0 u1 u2 u3 u4 u5 v0 v1 v3 : ℝ)
    (hhi : 0 < hi) (hσ : ∀ φ ∈ Set.Icc (φBottom c) (φTop c), sigmaCoord φ ≠ 0) :
    let wStar : ℝ → ℝ × ℝ → Fin 3 → ℝ := fun ε ↦
      awbState3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ
    let ησTilde : ℝ → ℝ × ℝ → ℝ := fun ε ↦
      awbTildeEtaSigma3 P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ
    (fun ε : ℝ ↦
        semidiscreteRHSOrder3 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
          (fun _ ↦ wStar ε) (fun _ ↦ wStar ε) (fun _ ↦ ησTilde ε) (fun _ ↦ ησTilde ε)
          (wStar ε) (ησTilde ε) (fun x ↦ deriv (fun θ' ↦ ησTilde ε (θ', x.2)) x.1)
          (fun x ↦ deriv (fun φ' ↦ ησTilde ε (x.1, φ')) x.2) 0)
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  intro wStar ησTilde
  have hdecomp := awbOrder3_semidiscreteRHS_asymptotic_decomp P Pvisc c
    hi H0 p0a u0 u1 u2 u3 u4 u5 v0 v1 v3 hhi hσ
  have hproj := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).isBigO_comp
    _ _).trans hdecomp
  simpa only [ContinuousLinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    awbOrder3LinearCoeff_zero, mul_zero, sub_zero] using hproj

/-- **Sharp Repair (b) — Fixed-Mesh Frozen-Coriolis Well-Balancing**: When `sourcePhi1` uses the
frozen cell-center derivative `-Real.sin c.φc` matching `(4.11)` while
`dimSourcePhi2` retains exact `-Real.sin x.2`, `semidiscreteRHSOrder3FrozenCoriolis` is
$\mathcal{O}(\epsilon^2)$ at fixed mesh `(c.dθ, c.dφ)` for ALL third-order divergence-free velocity
coefficients. -/
theorem awbOrder3_frozenCoriolis_isBigO_fixedMesh (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D) (hi H0 p0a u0 u1 u2 u3 u4 u5 v0 v1 v3 : ℝ)
    (hhi : 0 < hi) (hσ : ∀ φ ∈ Set.Icc (φBottom c) (φTop c), sigmaCoord φ ≠ 0) :
    let wStar : ℝ → ℝ × ℝ → Fin 3 → ℝ := fun ε ↦
      awbState3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ
    let ησTilde : ℝ → ℝ × ℝ → ℝ := fun ε ↦
      awbTildeEtaSigma3 P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ
    (fun ε : ℝ ↦
        semidiscreteRHSOrder3FrozenCoriolis P Pvisc c
          (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
          (fun _ ↦ wStar ε) (fun _ ↦ wStar ε) (fun _ ↦ ησTilde ε) (fun _ ↦ ησTilde ε)
          (wStar ε) (ησTilde ε) (fun x ↦ deriv (fun θ' ↦ ησTilde ε (θ', x.2)) x.1)
          (fun x ↦ deriv (fun φ' ↦ ησTilde ε (x.1, φ')) x.2))
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  intro wStar ησTilde
  have hσ' : ∀ φ ∈ Set.Icc (c.φc - c.dφ / 2) (c.φc + c.dφ / 2), sigmaCoord φ ≠ 0 := by
    rwa [← φBottom_def, ← φTop_def]
  obtain ⟨M, Mη, _, hMη, hM⟩ := exists_rhsRemCoeff_bound P c.θc c.φc c.dθ c.dφ
    (dσdφCor := fun _ ↦ -Real.sin c.φc) continuous_const hσ' hi u0 u1 u2 u3 u4 u5 v0 v1 v3
  rw [Asymptotics.isBigO_iff]
  refine ⟨M, Metric.eventually_nhds_iff.mpr ⟨min 1 (hi / (2 * (|Mη| + 1))),
    lt_min zero_lt_one (by positivity), fun ε hε ↦ ?_⟩⟩
  rw [Real.dist_0_eq_abs] at hε
  have hε1 : |ε| ≤ 1 := hε.le.trans (min_le_left _ _)
  have hh := awbHeight3_ne_zero_of_bound P c hhi hMη hε1 (hε.trans_le (min_le_right _ _))
    rfl rfl le_rfl le_rfl
  rw [semidiscreteRHSOrder3FrozenCoriolis_def]
  have hquad := splitCoriolisRHS_awb3_eq_quad P Pvisc c (fun _ ↦ -Real.sin c.φc)
    hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 hσ hh
  dsimp only [wStar, ησTilde] at hquad ⊢
  have hlin0 : volLinearVec P (fun _ ↦ -Real.sin c.φc) hi u0 u1 u2 u3 u4 u5 v0 v1 v3
      c.θc c.φc c.dθ c.dφ = 0 := by
    ext x i
    fin_cases i
    · rfl
    · change hi * P.R * (coriolisParam P.Ω c.φc + 2 * P.Ω * (-Real.sin c.φc)) * _ = 0
      rw [coriolisParam_def]; ring
    · change -hi * sigmaCoord x.2 * P.R *
          (coriolisParam P.Ω c.φc + 2 * P.Ω * (-Real.sin c.φc)) * _ = 0
      rw [coriolisParam_def]; ring
  rw [hquad, hlin0]
  simp only [CellQuadRule.applyOn_def, Pi.zero_apply, smul_zero, Finset.sum_const_zero, zero_add,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hM ε c hε1 rfl rfl le_rfl le_rfl) (sq_nonneg ε)

/-- Cartesian cell centered at `(θi, φi)` whose mesh widths scale with the Rossby parameter as
`dθ = cθ * |ε|` and `dφ = cφ * |ε|` for `ε ≠ 0` (and `(cθ, cφ)` at `ε = 0`). -/
@[expose] noncomputable def meshCoupledCell (θi φi cθ cφ : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    (ε : ℝ) : CartesianCell2D where
  θc := θi
  φc := φi
  dθ := if ε = 0 then cθ else cθ * |ε|
  dφ := if ε = 0 then cφ else cφ * |ε|
  hdθ := by
    split_ifs with h
    · exact hcθ
    · exact mul_pos hcθ (abs_pos.mpr h)
  hdφ := by
    split_ifs with h
    · exact hcφ
    · exact mul_pos hcφ (abs_pos.mpr h)

@[simp] theorem meshCoupledCell_θc (θi φi cθ cφ : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ) (ε : ℝ) :
    (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).θc = θi := rfl

@[simp] theorem meshCoupledCell_φc (θi φi cθ cφ : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ) (ε : ℝ) :
    (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).φc = φi := rfl

theorem meshCoupledCell_dθ_of_ne_zero (θi φi cθ cφ : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    {ε : ℝ} (hε : ε ≠ 0) :
    (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dθ = cθ * |ε| := by simp [meshCoupledCell, hε]

theorem meshCoupledCell_dφ_of_ne_zero (θi φi cθ cφ : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    {ε : ℝ} (hε : ε ≠ 0) :
    (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dφ = cφ * |ε| := by simp [meshCoupledCell, hε]

private lemma semidiscreteRHSOrder3_awb3_zero_eps (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D) (hi H0 p0a u0 u1 u2 u3 u4 u5 v0 v1 v3 : ℝ) :
    let wStar0 := awbState3 P hi 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ
    let ησTilde0 := awbTildeEtaSigma3 P hi H0 p0a 0 u0 u1 u2 u3 u4 u5 v0 v1 v3 c.θc c.φc c.dθ c.dφ
    semidiscreteRHSOrder3 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
      (fun _ ↦ wStar0) (fun _ ↦ wStar0) (fun _ ↦ ησTilde0) (fun _ ↦ ησTilde0)
      wStar0 ησTilde0 (fun x ↦ deriv (fun θ' ↦ ησTilde0 (θ', x.2)) x.1)
      (fun x ↦ deriv (fun φ' ↦ ησTilde0 (x.1, φ')) x.2) = 0 := by
  intro wStar0 ησTilde0
  have hedge (dir : NeighborDir) (γ : ℝ × ℝ) :
      semidiscreteEdgeIntegrand P.g Pvisc (fun x ↦ sigmaCoord x.2)
        (fun _ ↦ wStar0) (fun _ ↦ wStar0) (fun _ ↦ ησTilde0) (fun _ ↦ ησTilde0) dir γ = 0 := by
    rw [semidiscreteEdgeIntegrand_def, numericalFlux2D_consistent]
    refine fin3_ext ?_ ?_ ?_ <;> dsimp only [wStar0] <;>
      simp [normalFlux_zero, normalFlux_one, normalFlux_two]
  have hvol (x : ℝ × ℝ) :
      semidiscreteVolumeIntegrand P (fun y ↦ sigmaCoord y.2) (fun y ↦ -Real.sin y.2)
        wStar0 ησTilde0 (fun y ↦ deriv (fun θ' ↦ ησTilde0 (θ', y.2)) y.1)
        (fun y ↦ deriv (fun φ' ↦ ησTilde0 (y.1, φ')) y.2) x = 0 := by
    have hdθ := deriv_awbTildeEtaSigma3_theta P hi H0 p0a 0 u0 u1 u2 u3 u4 u5 v0 v1 v3
      c.θc c.φc c.dθ c.dφ x.1 x.2
    have hdφ := deriv_awbTildeEtaSigma3_phi P hi H0 p0a 0 u0 u1 u2 u3 u4 u5 v0 v1 v3
      c.θc c.φc c.dθ c.dφ x.1 x.2
    rw [semidiscreteVolumeIntegrand_def]; refine fin3_ext ?_ ?_ ?_
    · simp
    · dsimp only [wStar0, ησTilde0]; rw [hdθ]; simp
    · dsimp only [wStar0, ησTilde0]; rw [hdφ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dimPressureTheta_two, dimPressurePhi_two,
        sourcePhi1_two, dimSourcePhi2_two, augState4_zero, augState4_one, augState4_three,
        awbVelTheta3_zero_eps, awbHeight3_zero_eps, awbState3_zero_eps, awbTildeEtaSigma3_zero_eps,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      by_cases hσ : sigmaCoord x.2 = 0
      · simp [hσ]
      · field_simp [hσ]; ring
  rw [semidiscreteRHSOrder3_def, semidiscreteRHS_def]
  simp only [unitRuleApplyOn_eq_sum, CellQuadRule.applyOn_def, hedge, hvol, smul_zero,
    Finset.sum_const_zero, add_zero]

/-- **Sharp Repair (c) — Mesh-Rossby Coupled Spherical Well-Balancing**: With the unmodified
spherical scheme `semidiscreteRHSOrder3` (`σ(φ) = cos φ`, `dσdφ(φ) = -sin φ`), when cell widths
scale with the Rossby parameter via `meshCoupledCell` (`dθ = cθ * |ε|`, `dφ = cφ * |ε|`),
`semidiscreteRHSOrder3` is $\mathcal{O}(\epsilon^2)$ as $\epsilon \to 0$ for ALL third-order
divergence-free velocity coefficients `(u0, u1, u2, u3, u4, u5, v0, v1, v3)`. -/
theorem awbOrder3_meshCoupled_isBigO (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (θi φi cθ cφ : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ) (hσi : sigmaCoord φi ≠ 0)
    (hi H0 p0a u0 u1 u2 u3 u4 u5 v0 v1 v3 : ℝ) (hhi : 0 < hi) :
    let c : ℝ → CartesianCell2D := meshCoupledCell θi φi cθ cφ hcθ hcφ
    let wStar : ℝ → ℝ × ℝ → Fin 3 → ℝ := fun ε ↦
      awbState3 P hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi (c ε).dθ (c ε).dφ
    let ησTilde : ℝ → ℝ × ℝ → ℝ := fun ε ↦
      awbTildeEtaSigma3 P hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 θi φi (c ε).dθ (c ε).dφ
    (fun ε : ℝ ↦
        semidiscreteRHSOrder3 P Pvisc (c ε) (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
          (fun _ ↦ wStar ε) (fun _ ↦ wStar ε) (fun _ ↦ ησTilde ε) (fun _ ↦ ησTilde ε)
          (wStar ε) (ησTilde ε) (fun x ↦ deriv (fun θ' ↦ ησTilde ε (θ', x.2)) x.1)
          (fun x ↦ deriv (fun φ' ↦ ησTilde ε (x.1, φ')) x.2))
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  intro c wStar ησTilde
  have hσi_pos : 0 < |sigmaCoord φi| := abs_pos.mpr hσi
  set rφ := min cφ |sigmaCoord φi|
  have hrφ_pos : 0 < rφ := lt_min hcφ hσi_pos
  have hσ_box : ∀ φ ∈ Set.Icc (φi - rφ / 2) (φi + rφ / 2), sigmaCoord φ ≠ 0 := by
    intro φ ⟨h1, h2⟩
    have hd : |φ - φi| ≤ |sigmaCoord φi| / 2 := by
      have hle : rφ ≤ |sigmaCoord φi| := min_le_right _ _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hcos : |sigmaCoord φ - sigmaCoord φi| ≤ |sigmaCoord φi| / 2 := by
      rw [sigmaCoord_def, sigmaCoord_def]; exact (Real.abs_cos_sub_cos_le φ φi).trans hd
    intro h0; rw [h0, zero_sub, abs_neg] at hcos; linarith
  obtain ⟨M, Mη, _, hMη, hM⟩ := exists_rhsRemCoeff_bound P θi φi cθ rφ
    (dσdφCor := fun x ↦ -Real.sin x.2) (Real.continuous_sin.neg.comp continuous_snd) hσ_box
    hi u0 u1 u2 u3 u4 u5 v0 v1 v3
  set linDφ : ℝ → Fin 3 → ℝ := fun dφ ↦
    let δφ := dφ / Real.sqrt 12
    ![0,
      (hi / 2) * ((coriolisParam P.Ω (φi + δφ) - coriolisParam P.Ω φi) * (v0 - u1 * δφ) +
        (coriolisParam P.Ω (φi - δφ) - coriolisParam P.Ω φi) * (v0 + u1 * δφ)),
      -(hi / 2) * (sigmaCoord (φi + δφ) * (coriolisParam P.Ω (φi + δφ) - coriolisParam P.Ω φi) *
          (u0 + u2 * δφ) + sigmaCoord (φi - δφ) *
          (coriolisParam P.Ω (φi - δφ) - coriolisParam P.Ω φi) * (u0 - u2 * δφ))]
  have hlin0 : linDφ 0 = 0 := by refine fin3_ext rfl ?_ ?_ <;> simp [linDφ]
  have hcd_lin : ContDiffOn ℝ 1 linDφ (Set.Icc 0 cφ) := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiffOn_const
    · change ContDiffOn ℝ 1 (fun dφ : ℝ ↦ (hi / 2) *
          ((coriolisParam P.Ω (φi + dφ / Real.sqrt 12) - coriolisParam P.Ω φi) *
              (v0 - u1 * (dφ / Real.sqrt 12)) +
            (coriolisParam P.Ω (φi - dφ / Real.sqrt 12) - coriolisParam P.Ω φi) *
              (v0 + u1 * (dφ / Real.sqrt 12)))) (Set.Icc 0 cφ)
      simp only [coriolisParam_def]; exact ContDiff.contDiffOn (by fun_prop)
    · change ContDiffOn ℝ 1 (fun dφ : ℝ ↦ -(hi / 2) *
          (sigmaCoord (φi + dφ / Real.sqrt 12) *
              (coriolisParam P.Ω (φi + dφ / Real.sqrt 12) - coriolisParam P.Ω φi) *
              (u0 + u2 * (dφ / Real.sqrt 12)) +
            sigmaCoord (φi - dφ / Real.sqrt 12) *
              (coriolisParam P.Ω (φi - dφ / Real.sqrt 12) - coriolisParam P.Ω φi) *
              (u0 - u2 * (dφ / Real.sqrt 12)))) (Set.Icc 0 cφ)
      simp only [sigmaCoord_def, coriolisParam_def]; exact ContDiff.contDiffOn (by fun_prop)
  obtain ⟨KL, hLipL⟩ :=
    hcd_lin.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 cφ) isCompact_Icc
  rw [Asymptotics.isBigO_iff]
  set δ := min (min 1 (rφ / cφ)) (hi / (2 * (|Mη| + 1)))
  refine ⟨(KL : ℝ) * cφ + M, Metric.eventually_nhds_iff.mpr ⟨δ,
    lt_min (lt_min zero_lt_one (by positivity)) (by positivity), fun ε hε ↦ ?_⟩⟩
  rw [Real.dist_0_eq_abs] at hε
  by_cases hε0 : ε = 0
  · subst hε0
    have h0 := semidiscreteRHSOrder3_awb3_zero_eps P Pvisc (c 0)
      hi H0 p0a u0 u1 u2 u3 u4 u5 v0 v1 v3
    dsimp only at h0
    rw [meshCoupledCell_θc, meshCoupledCell_φc] at h0
    dsimp only [wStar, ησTilde, c] at h0 ⊢
    rw [h0]; simp
  · have hε1 : |ε| ≤ 1 := (hε.le.trans (min_le_left _ _)).trans (min_le_left _ _)
    have hdθ_le : (c ε).dθ ≤ cθ := by
      dsimp only [c]; rw [meshCoupledCell_dθ_of_ne_zero _ _ _ _ hcθ hcφ hε0]; nlinarith [hcθ]
    have hdφ_le : (c ε).dφ ≤ rφ := by
      dsimp only [c]; rw [meshCoupledCell_dφ_of_ne_zero _ _ _ _ hcθ hcφ hε0]
      calc cφ * |ε| ≤ cφ * (rφ / cφ) := mul_le_mul_of_nonneg_left
              ((hε.le.trans (min_le_left _ _)).trans (min_le_right _ _)) hcφ.le
        _ = rφ := by field_simp [hcφ.ne']
    have hσ_c : ∀ φ ∈ Set.Icc (φBottom (c ε)) (φTop (c ε)), sigmaCoord φ ≠ 0 := by
      intro φ ⟨h1, h2⟩; rw [φBottom_def, meshCoupledCell_φc] at h1
      rw [φTop_def, meshCoupledCell_φc] at h2
      exact hσ_box φ ⟨by linarith [(c ε).hdφ], by linarith [(c ε).hdφ]⟩
    have hh_c := awbHeight3_ne_zero_of_bound P (c ε) hhi hMη hε1
      (hε.trans_le (min_le_right _ _)) (meshCoupledCell_θc _ _ _ _ hcθ hcφ ε)
      (meshCoupledCell_φc _ _ _ _ hcθ hcφ ε) hdθ_le hdφ_le
    have hquad := splitCoriolisRHS_awb3_eq_quad P Pvisc (c ε) (fun x ↦ -Real.sin x.2)
      hi H0 p0a ε u0 u1 u2 u3 u4 u5 v0 v1 v3 hσ_c hh_c
    rw [meshCoupledCell_θc, meshCoupledCell_φc] at hquad
    dsimp only [wStar, ησTilde, c] at hquad ⊢
    rw [semidiscreteRHSOrder3_def, semidiscreteRHS_def,
      funext (semidiscreteVolumeIntegrand_eq_splitCoriolis P _ _ _ _ _ _)]
    rw [hquad]
    have hlinV := volLinearVec_gauss2x2_eq_linearCoeff P (meshCoupledCell θi φi cθ cφ hcθ hcφ ε)
      hi u0 u1 u2 u3 u4 u5 v0 v1 v3
    rw [meshCoupledCell_θc, meshCoupledCell_φc] at hlinV
    rw [hlinV, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
    have hdφ_eq : (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dφ = cφ * |ε| :=
      meshCoupledCell_dφ_of_ne_zero _ _ _ _ hcθ hcφ hε0
    have hL_eq : awbOrder3LinearCoeff P (meshCoupledCell θi φi cθ cφ hcθ hcφ ε) hi u0 u1 u2 v0 =
        linDφ (cφ * |ε|) := by
      refine fin3_ext rfl ?_ ?_ <;>
        simp [awbOrder3LinearCoeff_one, awbOrder3LinearCoeff_two, linDφ, hdφ_eq]
    have hL_b : ‖awbOrder3LinearCoeff P (meshCoupledCell θi φi cθ cφ hcθ hcφ ε) hi u0 u1 u2 v0‖ ≤
        (KL : ℝ) * (cφ * |ε|) := by
      rw [hL_eq, ← sub_zero (linDφ _), ← hlin0, ← dist_eq_norm]
      have hmem : cφ * |ε| ∈ Set.Icc 0 cφ := ⟨by positivity, by nlinarith [hcφ]⟩
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hmem.1] using
        hLipL.dist_le_mul _ hmem 0 ⟨le_rfl, hcφ.le⟩
    have hR_b : ‖rhsRemCoeff P (meshCoupledCell θi φi cθ cφ hcθ hcφ ε)
          (fun x ↦ -Real.sin x.2) hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3‖ ≤ M :=
      hM ε (meshCoupledCell θi φi cθ cφ hcθ hcφ ε) hε1
        (meshCoupledCell_θc _ _ _ _ hcθ hcφ ε) (meshCoupledCell_φc _ _ _ _ hcθ hcφ ε)
        hdθ_le hdφ_le
    calc ‖ε • awbOrder3LinearCoeff P (meshCoupledCell θi φi cθ cφ hcθ hcφ ε) hi u0 u1 u2 v0 +
            (ε ^ 2) • rhsRemCoeff P (meshCoupledCell θi φi cθ cφ hcθ hcφ ε)
              (fun x ↦ -Real.sin x.2) hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3‖
        ≤ |ε| * ‖awbOrder3LinearCoeff P (meshCoupledCell θi φi cθ cφ hcθ hcφ ε) hi u0 u1 u2 v0‖ +
            ε ^ 2 * ‖rhsRemCoeff P (meshCoupledCell θi φi cθ cφ hcθ hcφ ε)
              (fun x ↦ -Real.sin x.2) hi ε u0 u1 u2 u3 u4 u5 v0 v1 v3‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
      _ ≤ |ε| * ((KL : ℝ) * (cφ * |ε|)) + ε ^ 2 * M := by gcongr
      _ = ((KL : ℝ) * cφ + M) * ε ^ 2 := by
          rw [show |ε| * ((KL : ℝ) * (cφ * |ε|)) = (KL : ℝ) * cφ * (|ε| * |ε|) by ring,
            ← abs_mul, ← sq, abs_of_nonneg (sq_nonneg ε)]; ring

/-- Joint intended-domain non-vacuity witness on `earthParams` and `sampleMidlatCell`
($\theta_c = 0$, $\varphi_c = \pi / 4$, $\Delta\theta = \Delta\varphi = \pi / 180$, $h_i = 4000$,
$H_0 = 500$, all-nonzero divergence-free quadratic velocity coefficients) verifying all hypotheses
and conclusions of the third-order well-balancing theorems simultaneously. -/
theorem awbOrder3_earth_midlat_witness (Pvisc : Polynomial ℝ) :
    let P := earthParams
    let c := sampleMidlatCell
    let u : Fin 6 → ℝ := ![1, 1 / 2, -1 / 3, 1 / 5, -1 / 6, 1 / 4]
    let v : Fin 6 → ℝ := ![2, 1 / 4, -1 / 2, -1 / 5, -1 / 8, -2 / 5]
    let wF := fun ε ↦ awbState3 P 4000 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (v 0) (v 1) (v 3)
      c.θc c.φc c.dθ c.dφ
    let ηF := fun ε ↦ awbTildeEtaSigma3 P 4000 500 0 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (v 0) (v 1) (v 3) c.θc c.φc c.dθ c.dφ
    let cm := meshCoupledCell c.θc c.φc c.dθ c.dφ c.hdθ c.hdφ
    let wM := fun ε ↦ awbState3 P 4000 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (v 0) (v 1) (v 3)
      c.θc c.φc (cm ε).dθ (cm ε).dφ
    let ηM := fun ε ↦ awbTildeEtaSigma3 P 4000 500 0 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (v 0) (v 1) (v 3) c.θc c.φc (cm ε).dθ (cm ε).dφ
    IsDivFreeCoeffs3 u v ∧
      coriolisParam P.Ω c.φc ≠ 0 ∧
      deriv (fun θ' ↦ awbVelTheta3 1 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        c.θc c.φc c.dθ c.dφ θ' c.φc) c.θc ≠ 0 ∧
      (∀ φ ∈ Set.Icc (φBottom c) (φTop c), sigmaCoord φ ≠ 0) ∧
      ((fun ε : ℝ ↦
          semidiscreteRHSOrder3FrozenCoriolis P Pvisc c
            (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
            (fun _ ↦ wF ε) (fun _ ↦ wF ε) (fun _ ↦ ηF ε) (fun _ ↦ ηF ε) (wF ε) (ηF ε)
            (fun x ↦ deriv (fun θ' ↦ ηF ε (θ', x.2)) x.1)
            (fun x ↦ deriv (fun φ' ↦ ηF ε (x.1, φ')) x.2))
        =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2)) ∧
      ((fun ε : ℝ ↦
          semidiscreteRHSOrder3 P Pvisc (cm ε) (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
            (fun _ ↦ wM ε) (fun _ ↦ wM ε) (fun _ ↦ ηM ε) (fun _ ↦ ηM ε) (wM ε) (ηM ε)
            (fun x ↦ deriv (fun θ' ↦ ηM ε (θ', x.2)) x.1)
            (fun x ↦ deriv (fun φ' ↦ ηM ε (x.1, φ')) x.2))
        =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2)) := by
  intro P c u v wF ηF cm wM ηM
  have hdiv : IsDivFreeCoeffs3 u v := by rw [isDivFreeCoeffs3_iff]; dsimp only [u, v]; norm_num
  have hcor : coriolisParam P.Ω c.φc ≠ 0 := by
    dsimp only [P, c]; rw [coriolisParam_def, earthParams_Ω, sampleMidlatCell_φc,
      Real.sin_pi_div_four]; positivity
  have hdu : deriv (fun θ' ↦ awbVelTheta3 1 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      c.θc c.φc c.dθ c.dφ θ' c.φc) c.θc ≠ 0 := by
    set c0 : ℝ := u 0 - u 3 * (c.dθ ^ 2 / 12) - u 4 * (c.dφ ^ 2 / 12)
    have hfun : (fun θ' ↦ awbVelTheta3 1 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        c.θc c.φc c.dθ c.dφ θ' c.φc) =
        fun θ' ↦ c0 + u 1 * (θ' - c.θc) + u 3 * (θ' - c.θc) ^ 2 := by
      ext θ'; dsimp only [c0]; rw [awbVelTheta3_def, localVelTheta3_def]; ring
    have hd1 : HasDerivAt (fun θ' ↦ θ' - c.θc) 1 c.θc := (hasDerivAt_id c.θc).sub_const c.θc
    have hd : HasDerivAt (fun θ' ↦ c0 + u 1 * (θ' - c.θc) + u 3 * (θ' - c.θc) ^ 2)
        (0 + u 1 * 1 + u 3 * (↑2 * (c.θc - c.θc) ^ (2 - 1) * 1)) c.θc :=
      ((hasDerivAt_const c.θc c0).add (hd1.const_mul (u 1))).add ((hd1.pow 2).const_mul (u 3))
    rw [hfun, hd.deriv]; dsimp only [u]; norm_num
  have hσc : sigmaCoord c.φc ≠ 0 :=
    sampleMidlatCell_sigmaCoord_ne_zero c.φc (by
      rw [Set.mem_Icc, φBottom_def, φTop_def]; exact ⟨by linarith [c.hdφ], by linarith [c.hdφ]⟩)
  exact ⟨hdiv, hcor, hdu, sampleMidlatCell_sigmaCoord_ne_zero,
    awbOrder3_frozenCoriolis_isBigO_fixedMesh P Pvisc c 4000 500 0 (u 0) (u 1) (u 2) (u 3) (u 4)
      (u 5) (v 0) (v 1) (v 3) (by norm_num) sampleMidlatCell_sigmaCoord_ne_zero,
    awbOrder3_meshCoupled_isBigO P Pvisc c.θc c.φc c.dθ c.dφ c.hdθ c.hdφ hσc 4000 500 0
      (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (v 0) (v 1) (v 3) (by norm_num)⟩

end Papers.arxiv_2510_16002
