# On the Governing Equations of Membrane O Surfaces (`arXiv:2510.19284v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Yoshiki Jikumaru
- **Title**: *On the governing equations of membrane O surfaces*
- **Preprint**: `arXiv:2510.19284v1` (submitted 2025-10-22, `math.DG`, <https://arxiv.org/abs/2510.19284>)
- **Lean Namespace**: `Papers.arxiv_2510_19284`

## Overview & Scope

This formalization translates the mathematical definitions, propositions, theorems, corollaries, and examples of Sections 2–6 of `arXiv:2510.19284v1` into Lean 4 on canonical Euclidean parametric-surface carriers (`Plane2 := EuclideanSpace ℝ (Fin 2)` and `Space3 := EuclideanSpace ℝ (Fin 3)`, building on `PaperLib.Geometry.DifferentialGeometry.ParametricSurface`). All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Scope Notes

1. **Differential-geometric PDE derivations (Sections 2–4 & 6)**: The conjugate-net equation, first/second/third fundamental forms, Mainardi–Codazzi and Gauss equations for curvature-line parametrizations, the tangential and normal membrane equilibrium equivalences, the Combescure triplet matrix formulation, the Rogers–Schief O-surface characterization (`Theorem 3.1`), Guichard surface duality (`Remark 3.2`), the governing PDE systems of the 1st and 2nd kinds (`Theorems 4.1–4.2`) with local existence of `(h, α, ξ)` parameterizations, their constant mean curvature, pseudospherical, and Liouville reductions (`Examples 4.5–4.7`), Demoulin's `Ω`-surface compatibility equations (`Corollary 4.8`), and the `ℝ^{2,2}` orthogonality characterization of `Ω` surfaces (Section 6 Appendix) are proved directly from `C^2`/`C^3` Fréchet derivatives on `Plane2 → Space3`.
2. **Lax pairs & Bäcklund transformations (Section 5)**: The `4 × 4` matrix Lax pair, the `5 × 5` scalar Lax pair, their equivalence and quadratic conservation laws, the Householder-reflected Bäcklund moving frame and fundamental forms of the transformed surface `r'`, both the algebraic parametrizations of `(A₁', A₂', H₀', K₀')` and the full PDE preservation theorems showing that `(h', α', ξ')` solves `GoverningFirstKind` / `GoverningSecondKind` (`Theorems 5.1–5.2`), and the Bianchi–Darboux CMC reduction (`Example 5.3`) are proved directly from `C^2` Fréchet derivatives and pointwise matrix/scalar calculus. Local existence of solutions to integrable Frobenius/Lax PDE systems is assumed via explicit `ScalarLaxPair` hypotheses rather than derived from a general Frobenius integration theorem.
3. **Intended-domain non-vacuity**: Concrete non-degenerate curved surface witnesses in `ℝ³` and joint theorem witnesses are proved across five dedicated witness modules:
   - `CylinderAndPseudosphere.lean`: unit circular cylinder `circularCylinderSurface` (`κ₁ = -1, κ₂ = 0` on `ℝ²`) and Beltrami pseudosphere `pseudosphereSurface` (`κ₁ = -1 / sinh x, κ₂ = sinh x, κ₁ κ₂ = -1` on `{pt | 0 < pt 0}`).
   - `InnerHalfTorus.lean`: global hyperbolic inner half-torus `innerHalfTorusSurface` (`κ₁ = 1, κ₂ < 0` on `ℝ²`).
   - `FirstKindWitnesses.lean`: `circularCylinderMembraneOSurface`, `pseudosphereMembraneOSurface`, `innerHalfTorusMembraneOSurfaceFirstKind` (for any `q_n ≠ 0`), and the global joint `thm_main2_1st` witness `innerHalfTorus_thm_main2_1st_witness`.
   - `SecondKindWitnesses.lean`: `pseudosphereMembraneOSurfaceSecondKind` (for any `q_n ≠ 0`), the 1-soliton joint `thm_main2_2nd` witness `pseudosphere_thm_main2_2nd_witness`, the global joint `bianchi_darboux_cmc_reduction` witness `bianchi_darboux_cmc_witness`, and the non-degenerate Combescure triplet witness `omegaTriplet_orthogonality_witness`.
   - `ErrataWitnesses.lean`: `reparamCylinderSurface`, `reparamCylinderMembraneOSurface`, and compiling Lean disproofs/counterexamples for all four statement-level formalization notes.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2510_19284.lean` | All | Top-level public re-export of all 23 leaf modules |
| `Papers/arxiv_2510_19284/PartialDerivatives.lean` | Preliminaries | `Plane2`, `Space3`, `partialX`, `partialY`, `partialXX`, `partialXY`, `partialYX`, `partialYY`, `partialXY_eq_partialYX` |
| `Papers/arxiv_2510_19284/CurvatureLineSurfaces.lean` | Section 2 | `DependsOnlyOnX`, `DependsOnlyOnY`, `IsCombescurePair`, `conjugate_net_rxy`, `CurvatureLineSurface`, `firstFundForm_eq`, `eq_frame_linear_comb` |
| `Papers/arxiv_2510_19284/GaussCodazziEquations.lean` | Section 2 | `secondFundFormMat_eq`, `thirdFundForm_eq`, `weingartenMatrix_eq`, `gaussCurvature_eq`, `meanCurvature_eq`, `p_eq_A₁y_div_A₂`, `q_eq_A₂x_div_A₁`, `gauss_equation` |
| `Papers/arxiv_2510_19284/MembraneEquilibrium.lean` | Section 3 | `InPlaneEquilibrium`, `OutOfPlaneEquilibrium`, `MembraneEquilibrium`, `inPlaneEquilibrium_iff_combescure`, `triplet_matrix_derivs`, `outOfPlaneEquilibrium_iff_oSurfaceOrthogonal`, `MembraneOSurface`, `rogers_schief_membrane_equilibrium_iff`, `guichard_surface_duality` |
| `Papers/arxiv_2510_19284/GoverningFirstKind.lean` | Section 4 (1st kind) | `GoverningFirstKind`, `firstKind_constraint_identity`, `firstKind_parameterization_exists`, `MembraneOSurfaceFirstKind`, `thm_main1_1st` |
| `Papers/arxiv_2510_19284/FirstKindReductions.lean` | Section 4 (1st kind) | `secondFundFormMat_firstKind`, `firstKind_principalCurvatures_distinct`, `cmc_firstKind_sinhGordon`, `cor_demoulin_omega_firstKind` |
| `Papers/arxiv_2510_19284/GoverningSecondKind.lean` | Section 4 (2nd kind) | `GoverningSecondKind`, `secondKind_constraint_identity`, `secondKind_parameterization_exists`, `MembraneOSurfaceSecondKind`, `thm_main1_2nd` |
| `Papers/arxiv_2510_19284/SecondKindReductions.lean` | Section 4 (2nd kind) | `secondFundFormMat_secondKind`, `secondKind_principalCurvatures_distinct`, `pseudospherical_secondKind_sineGordon`, `liouville_secondKind_pi_div_four`, `cor_demoulin_omega_secondKind` |
| `Papers/arxiv_2510_19284/LaxPairs.lean` | Section 5 (Lax pairs) | `MatrixLaxPair`, `matrixLaxPair_quadratic_invariant`, `ScalarLaxPair`, `scalarLaxPair_quadratic_invariant`, `backlundSurface`, `backlundA₁`, `backlundA₂`, `backlundH₀`, `backlundK₀` |
| `Papers/arxiv_2510_19284/LaxBridge.lean` | Section 5 (Lax bridge) | `matrixLaxPairInvariant_eq_scalar`, `matrixLaxPair_iff_scalarLaxPair`, `matrixBacklund_eq_scalars`, `backlundFrameX`, `backlundFrameY`, `backlundFrameN`, `backlundFrame_orthonormal` |
| `Papers/arxiv_2510_19284/BacklundGeometry.lean` | Section 5 (Bäcklund) | `backlundSurface_derivs`, `backlundSurface_fundamentalForms`, `backlundSurface_thirdFundForm` |
| `Papers/arxiv_2510_19284/BacklundFirstAlgebra.lean` | Section 5 (1st kind) | `backlundFirstKindT`, `backlundFirstKindXi`, `backlundFirstKindAlpha`, `backlundFirstKindH`, `thm_main2_1st_algebra`, `backlundFirstKind_sinh_cosh_alpha'`, `thm_main2_1st_eq3_algebra` |
| `Papers/arxiv_2510_19284/BacklundFirstCompatibility.lean` | Section 5 (1st kind) | `thm_main2_1st_eq4` |
| `Papers/arxiv_2510_19284/BacklundTransform.lean` | Section 5 (1st kind) | `thm_main2_1st` |
| `Papers/arxiv_2510_19284/BacklundSecondAlgebra.lean` | Section 5 (2nd kind) | `backlundSecondKindXi`, `backlundSecondKindAlpha`, `backlundSecondKindH`, `backlundSecondKind_sin_cos_alpha'`, `thm_main2_2nd_algebra`, `thm_main2_2nd_eq3_algebra` |
| `Papers/arxiv_2510_19284/BacklundSecondCompatibility.lean` | Section 5 (2nd kind) | `thm_main2_2nd_eq4` |
| `Papers/arxiv_2510_19284/BacklundSecondKind.lean` | Section 5 (2nd kind) | `thm_main2_2nd`, `bianchi_darboux_cmc_reduction` |
| `Papers/arxiv_2510_19284/OmegaSurfaces.lean` | Section 6 (Appendix) | `IsDemoulinOmegaSurface`, `CombescureTripletCurvatureCondition`, `omegaTriplet_orthogonality_iff`, `omegaTriplet_membrane_specialization`, `omegaTriplet_membrane_specialization_iff` |
| `Papers/arxiv_2510_19284/CylinderAndPseudosphere.lean` | Witness Surfaces | `vec3`, `circularCylinderSurface`, `cylinder_unitNormal`, `pseudosphereSurface`, `pseudosphere_unitNormal` |
| `Papers/arxiv_2510_19284/InnerHalfTorus.lean` | Witness Surfaces | `innerHalfTorus_unitNormal`, `innerHalfTorusSurface`, `innerHalfTorusSurface_unitNormal` |
| `Papers/arxiv_2510_19284/FirstKindWitnesses.lean` | 1st-Kind Witnesses | `circularCylinderMembraneOSurface`, `pseudosphereMembraneOSurface`, `innerHalfTorusMembraneOSurfaceFirstKind`, `innerHalfTorus_thm_main2_1st_witness` |
| `Papers/arxiv_2510_19284/SecondKindWitnesses.lean` | 2nd-Kind & App. Witnesses | `pseudosphereMembraneOSurfaceSecondKind`, `pseudosphere_thm_main2_2nd_witness`, `bianchi_darboux_cmc_witness`, `omegaTriplet_orthogonality_witness` |
| `Papers/arxiv_2510_19284/ErrataWitnesses.lean` | Formalization notes | `reparamCylinderSurface`, `reparamCylinderMembraneOSurface`, `erratum_swapped_log_inPlaneEquilibrium_counterexample`, `erratum_cor_demoulin_omega_secondKind_sign_disproof`, `erratum_thm_main2_2nd_cosh_typo_disproof`, `erratum_bianchi_darboux_matrix_signs_disproof` |

## Formalization Notes

Four statement-level sign, index, and function-name discrepancies between the compiled source preprint (`arXiv:2510.19284v1`) and the verified mathematical identities are documented below, together with amended theorems (`MembraneEquilibrium.lean`, `SecondKindReductions.lean`, `BacklundSecondAlgebra.lean`, `BacklundSecondKind.lean`) and compiling Lean 4 counterexamples/disproofs under standard Lean axioms in `ErrataWitnesses.lean`:
`erratum_swapped_log_inPlaneEquilibrium_counterexample`,
`erratum_cor_demoulin_omega_secondKind_sign_disproof`,
`erratum_thm_main2_2nd_cosh_typo_disproof`, and
`erratum_bianchi_darboux_matrix_signs_disproof`.

The items below record mathematical discrepancies in the compiled LaTeX source (`main.tex`, `arXiv:2510.19284v1`) identified during formalization, together with the amended statements and machine-checked disproofs/counterexamples proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Swapped Scale Factors in Tangential Membrane Equilibrium (Section 3, in-plane equilibrium equations, `main.tex:209-210`)

- **Source statement**: The tangential equilibrium equations are written as
  $$(T_1)_x + (\log A_1)_x (T_1 - T_2) = 0, \qquad (T_2)_y + (\log A_2)_y (T_2 - T_1) = 0.$$
- **Note**: For the orthogonal line element $ds^2 = A_1^2\,dx^2 + A_2^2\,dy^2$, vanishing tangential divergence of the principal membrane stress tensor $\mathrm{diag}(T_1, T_2)$ requires
  $$(A_2 T_1)_x - (A_2)_x T_2 = 0, \qquad (A_1 T_2)_y - (A_1)_y T_1 = 0,$$
  which divides by $A_2$ and $A_1$ (where nonzero) to give
  $$(T_1)_x + (\log A_2)_x (T_1 - T_2) = 0, \qquad (T_2)_y + (\log A_1)_y (T_2 - T_1) = 0.$$
  This matches the Combescure stress parametrization $\overline{A}_1 = T_2 A_1$, $\overline{A}_2 = T_1 A_2$ (`main.tex:218-219`), because $(\overline{A}_2)_x = q\overline{A}_1 = \frac{(A_2)_x}{A_1}\overline{A}_1$ (`main.tex:223-224`) expands to $(A_2 T_1)_x = (A_2)_x T_2$.
- **Lean counterexample & amended theorem**:
  - `erratum_swapped_log_inPlaneEquilibrium_counterexample` (using `reparamCylinderMembraneOSurface` in `Papers/arxiv_2510_19284/ErrataWitnesses.lean`) constructs a `MembraneOSurface Set.univ 1` instance on the unit circular cylinder parametrized by $r(x, y) = (\cos(e^x), \sin(e^x), y)$ on $\mathbb{R}^2$, which has $A_1(x, y) = e^x$, $A_2(x, y) = 1$, $\kappa_1 = -1$, $\kappa_2 = 0$, normal load $q_n = 1 \neq 0$, and principal stresses $T_1 = 1$, $T_2 = 0$. This surface satisfies `InPlaneEquilibrium`, `OutOfPlaneEquilibrium`, and Combescure stress compatibility, whereas $(T_1)_x + (\log A_1)_x (T_1 - T_2) = 0 + 1 \cdot (1 - 0) = 1 \neq 0$ everywhere on $\mathbb{R}^2$.
  - `inPlaneEquilibrium_iff_combescure` in `Papers/arxiv_2510_19284/MembraneEquilibrium.lean` proves the equivalence using `(A₂ T₁)_x - (A₂)_x T₂ = 0` and `(A₁ T₂)_y - (A₁)_y T₁ = 0`.

### 2. Sign of $\alpha_x$ and $\alpha_y$ in Corollary 4.8 (`main.tex:484-485`)

- **Source statement**: Corollary 4.8 (`main.tex:475-488`) states that for a membrane O surface of the 2nd kind,
  $$\frac{(\kappa_1)_x}{\kappa_1 - \kappa_2}\frac{A_1}{A_2} = -\alpha_x, \qquad \frac{(\kappa_2)_y}{\kappa_1 - \kappa_2}\frac{A_2}{A_1} = -\alpha_y.$$
- **Note**: Substituting $A_1 = \cos\alpha + h\sin\alpha$, $A_2 = \sin\alpha - h\cos\alpha$, $\kappa_1 = -e^\xi \sin\alpha / A_1$, and $\kappa_2 = e^\xi \cos\alpha / A_2$ together with the 2nd-kind governing PDEs for $h_x, h_y$ in Theorem 4.2 gives
  $$\kappa_1 - \kappa_2 = -\frac{e^\xi}{A_1 A_2}, \qquad (\kappa_1)_x = -\frac{e^\xi \alpha_x}{A_1^2}, \qquad (\kappa_2)_y = -\frac{e^\xi \alpha_y}{A_2^2},$$
  so both ratios equal $+\alpha_x$ and $+\alpha_y$ rather than $-\alpha_x$ and $-\alpha_y$. Cross-differentiation still yields Demoulin's $\Omega$-surface compatibility equation $(\alpha_x)_y - (\alpha_y)_x = 0$.
- **Lean disproof & amended theorem**:
  - `erratum_cor_demoulin_omega_secondKind_sign_disproof` in `Papers/arxiv_2510_19284/ErrataWitnesses.lean` evaluates `pseudosphereMembraneOSurfaceSecondKind 1 one_ne_zero` (`SecondKindWitnesses.lean`) at `pt = (1, 0)` where `α_x(1, 0) = -1 / cosh 1 ≠ 0`, proving `((κ₁)_x / (κ₁ - κ₂)) (A₁ / A₂) ≠ -α_x` and giving a counterexample to the printed `-\alpha_x` identity universally across `MembraneOSurfaceSecondKind`.
  - `cor_demoulin_omega_secondKind` in `Papers/arxiv_2510_19284/SecondKindReductions.lean`.

### 3. Hyperbolic Cosine Typo in Theorem 5.2 (`main.tex:777`)

- **Source statement**: Theorem 5.2 (`main.tex:777`) prints
  $$A_2' = \sin \alpha' - h' \cosh \alpha'.$$
- **Note**: Theorem 5.2 is the trigonometric (2nd-kind) Bäcklund transformation ($A_1' = \cos\alpha' + h'\sin\alpha'$, $H_\circ' = e^{\xi'}\sin\alpha'$, $K_\circ' = -e^{\xi'}\cos\alpha'$), where $\cosh\alpha'$ is a typographical slip for $\cos\alpha'$.
- **Lean disproof & amended theorems**:
  - `erratum_thm_main2_2nd_cosh_typo_disproof` in `Papers/arxiv_2510_19284/ErrataWitnesses.lean` uses the 1-soliton pseudosphere witness `pseudosphere_thm_main2_2nd_witness` (`SecondKindWitnesses.lean`) at `pt = (3 / 2, 1 / 20)` where `0 < h' pt` and `sin (α' pt) ≠ 0`, proving `A₂' ≠ sin (α') - h' cosh (α')` and giving a counterexample to the printed `cosh α'` identity under all hypotheses of Theorem 5.2.
  - `thm_main2_2nd` (`Papers/arxiv_2510_19284/BacklundSecondKind.lean`) and `thm_main2_2nd_algebra` (`Papers/arxiv_2510_19284/BacklundSecondAlgebra.lean`).

### 4. Signs in the Reduced $5 \times 5$ Bianchi–Darboux Lax System (`main.tex:873, 896`, Example 5.3)

- **Source statement**: In Example 5.3, the $(1, 5)$ entry of the $x$-matrix (`main.tex:873`) is printed as $+\overline{m} e^\alpha$, and the $(2, 3)$ and $(2, 5)$ entries of the $y$-matrix (`main.tex:896`) are printed as $+\cosh\alpha$ and $+\overline{m} e^\alpha$.
- **Note**: Substituting $\chi = q_n \varphi$, $\sigma = \varphi - 2\omega$, and $\overline{m} = m q_n / 2$ into the $5 \times 5$ scalar Lax system of Section 5 (`main.tex:661-708`) with $H_\circ = \sinh\alpha$, $K_\circ = \cosh\alpha$, $A_1 = A_2 = e^\alpha$, and $\overline{A}_1 = \overline{A}_2 = q_n e^\alpha$ yields
  $$\lambda_x = -\alpha_y \mu - \sinh\alpha\,\omega - \overline{m} e^{-\alpha}\varphi - \overline{m} e^\alpha \sigma,$$
  $$\mu_y = -\alpha_x \lambda - \cosh\alpha\,\omega + \overline{m} e^{-\alpha}\varphi - \overline{m} e^\alpha \sigma,$$
  which is also required for conservation of the quadratic invariant $\lambda^2 + \mu^2 + \omega^2 + 2\overline{m}\varphi\sigma$.
- **Lean disproof & amended theorem**:
  - `erratum_bianchi_darboux_matrix_signs_disproof` in `Papers/arxiv_2510_19284/ErrataWitnesses.lean` evaluates `bianchi_darboux_cmc_witness` (`SecondKindWitnesses.lean`, with `q_n = 2`, `m = 25 / 32`, `α = 0`, `m_bar = 25 / 32`) at `pt = 0`, proving `λ_x(0) = -75 / 16` and `μ_y(0) = 45 / 16` while showing strict inequality with the printed right-hand expressions (`-125 / 16` and `+155 / 16`).
  - `bianchi_darboux_cmc_reduction` in `Papers/arxiv_2510_19284/BacklundSecondKind.lean`.

### 5. Minor Typographical Slips in Intermediate Proof Displays

The following typographical slips appear only inside intermediate displays and do not affect the theorem statements:
- `main.tex:265` (Section 3, first-integral derivation): $(\mathbf{K}\Lambda\mathbf{K}^T)_x = 0$ is printed as $(\mathbf{K}\Lambda\mathbf{K}^T)_y = 0$.
- `main.tex:511-514` (Section 4, Mainardi–Codazzi display in the proof of Theorem 4.1): the LHS labels $(A_1)_y / A_2$ and $(H_\circ)_y / K_\circ$ are swapped, and $(A_2)_x / A_1$ and $(K_\circ)_x / H_\circ$ are swapped.
- `main.tex:653` (Section 5): $\mathbf{K}' = (K_\circ', A_2', \overline{A}_2')$ is printed as $(K_\circ, A_2', \overline{A}_2')$ without a prime on $K_\circ'$.
- `main.tex:823, 845, 852-853` (proof of Theorem 5.1): `main.tex:823` prints $K = m\nu(K_\circ + e^{\xi'}\sinh\alpha')$ instead of $\cosh\alpha'$, `main.tex:845` prints $t\sinh\alpha$ instead of $t\cosh\alpha$ in $A_2'$, and `main.tex:852-853` writes $\alpha_1$ for $\alpha'$.
- `main.tex:941` (Appendix): $K_\circ = -\kappa_2 K_1$ is printed as $K_\circ = -\kappa_1 K_1$.

## Source & Attribution

- **Title**: *On the governing equations of membrane O surfaces*
- **Author / Creator**: Yoshiki Jikumaru
- **Copyright**: Copyright © 2025 Yoshiki Jikumaru (retained under CC BY 4.0)
- **Source URL**: <https://arxiv.org/abs/2510.19284> (`arXiv:2510.19284v1`, 2025-10-22)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modification / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2510_19284.lean`, `Papers/arxiv_2510_19284/*.lean`, and `README.md`) is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of the source preprint into Lean 4.
- **Non-Endorsement**: No endorsement of this formalization by Yoshiki Jikumaru or arXiv is implied.
