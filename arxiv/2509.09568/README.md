# Formalization of `arXiv:2509.09568v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Symplectic realization of generalized Snyder-Poisson algebra** (`arXiv:2509.09568v1`).

## Source & Attribution

- **Title**: *Symplectic realization of generalized Snyder-Poisson algebra*
- **Author(s)**: V. G. Kupriyanov, E. L. F. de Lima
- **Copyright**: Copyright © 2025 V. G. Kupriyanov, E. L. F. de Lima (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.09568 (`arXiv:2509.09568v1`); DOI: https://doi.org/10.3390/universe11100339; Universe 2025, 11(10), 339
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2509.09568v1` (`Snyder-realizations-1.tex`, compiled body lines 515–1381; `%`-commented draft fragments on lines 1101–1168 are excluded).
- **Equation numbering**: Equation numbers follow the compiled `arXiv:2509.09568v1` PDF, where the equation counter runs continuously across sections (Eqs. (1.1)–(1.7), (2.8)–(2.73), (3.74)–(3.86), (4.87)–(4.96), and (5.97)–(5.100)).
- **Namespace isolation**: All declarations reside inside `namespace Papers.arxiv_2509_09568`.
- **Errata**: Eight compiled typographical, sign, branch, or hypothesis discrepancies identified during formalization are documented with exact repairs and verified 4D (`Fin 4`, `minkowskiMetric4`) counterexamples in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2509_09568/Errata.lean).
- **Shared canonical carriers**:
  - Canonical Darboux phase space `PhaseSpace ι := EuclideanSpace ℝ ι × EuclideanSpace ℝ ι` with Poisson bracket induced by `TauCeti.stdSymplecticForm` and Jacobi identity via `TauCeti.SmoothTwoForm.IsNondegenerate.poissonBracket_jacobi`.
  - Ambient 5D de Sitter hyperboloid `deSitterHyperboloid5` bridged to `TauCeti.lorentzForm` and `TauCeti.Hyperboloid.deSitterSpace`.
  - Type-2 generating functions and canonical transformations bridged to `TauCeti.CotangentSecondKindRelated` (via `InnerProductSpace.toDual ℝ`) and `TauCeti.SymplecticForm.IsSymplectomorphism`.
  - Variational phase-space dynamics and geodesics bridged to `TauCeti.IsActionStationary` and `TauCeti.isActionStationary_iff_eulerLagrange`.

## Module Overview

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| [`Metrics.lean`](Papers/arxiv_2509_09568/Metrics.lean) | Sec 1 (Eq. (1.1)) | `IsMinkowskiMetric`, `minkowskiMetric4`/`5`, `deSitterHyperboloid5`, index raising/lowering, `minkowskiInner`/`minkowskiNormSq` |
| [`PhaseSpace.lean`](Papers/arxiv_2509_09568/PhaseSpace.lean) | Sec 2 (Eq. (2.9)) | `PhaseSpace`, `coordY`/`coordXi`, `partialY`/`partialXi`, `canonicalBracket` via `TauCeti.stdSymplecticForm`, `canonicalBracket_jacobi` |
| [`LorentzInvariants.lean`](Papers/arxiv_2509_09568/LorentzInvariants.lean) | Sec 1–2 (Eqs. (1.2), (1.3), (2.10)) | Lorentz generators `lorentzGen`, `(invU, invV, invZ)` algebra, `HasInvariantPartials` master chain rule |
| [`CanonicalAnsatz.lean`](Papers/arxiv_2509_09568/CanonicalAnsatz.lean) | Sec 1–2 (Eqs. (1.4)–(1.7), (2.11)–(2.23)) | Algebra predicates (`IsSnyderDeSitterBrackets`, `IsSnyderBrackets`, `IsDeSitterBrackets`, `IsYangBrackets`), canonical ansatz, master PDE-algebraic system, realization coordinate maps |
| [`SnyderDeSitterSolutions.lean`](Papers/arxiv_2509_09568/SnyderDeSitterSolutions.lean) | Sec 2.1 (Eqs. (2.25), (2.27), (2.28)–(2.33)) | General `z`-only ODE reduction, quadratic discriminant linearization, `z`-linear Possibilities 1 and 2, two-sided inverses, singular limits |
| [`NonlinearAndUVSolutions.lean`](Papers/arxiv_2509_09568/NonlinearAndUVSolutions.lean) | Sec 2.1–2.3 (Eqs. (2.34)–(2.36), (2.40), (2.50), (2.51), (2.55)) | Nonlinear `z`-dependent Possibility 3 (positive & negative branches, exact `k_1 = α^2`), `v`-dependent and `u`-dependent realizations and inverses |
| [`CanonicalTransformations.lean`](Papers/arxiv_2509_09568/CanonicalTransformations.lean) | Sec 2.4 (Eqs. (2.57), (2.59), (2.60), (2.63)) | Canonical maps `canTrans1`–`canTrans3`, Jacobian symplectomorphisms, `genFuncF2Dual` via `TauCeti.CotangentSecondKindRelated`, four-realization correspondence |
| [`YangModel.lean`](Papers/arxiv_2509_09568/YangModel.lean) | Sec 2.5 (Eqs. (2.66), (2.68)) | `b = c = 0` obstruction (`not_exists_yang_ad_one_of_alpha_beta_ne_zero`), relaxed `a d ≠ 1` ODE integration, Born-reciprocal Yang realization `(yangX, yangP, yangH)`, non-recovery of Snyder/dS limits, 4D non-vacuity |
| [`LimitsAndGeometry.lean`](Papers/arxiv_2509_09568/LimitsAndGeometry.lean) | Sec 3 (Eqs. (3.74)–(3.78), (3.80)) | Flat Snyder limit (`α = 0`), momentum hyperboloid, Beltrami coordinates, repaired reduced Snyder Lagrangian, Poincaré-Cartan bridge `isActionStationary_poincareCartan_iff`, straight-line free fall |
| [`DeSitterLimit.lean`](Papers/arxiv_2509_09568/DeSitterLimit.lean) | Sec 3 (Eqs. (3.82), (2.55), (3.85), (3.86)) | Commutative de Sitter limit (`β = 0`), configuration hyperboloid, Beltrami coordinates, reduced action, Christoffel geodesic ODE, ambient hyperboloid geodesics, radial geodesic witness |
| [`SymplecticRealization.lean`](Papers/arxiv_2509_09568/SymplecticRealization.lean) | Sec 4 (Eqs. (4.87), (4.89), (4.90), (4.93), (4.94)) | Extended `4N`-Darboux space `ExtPhaseSpace`, Bopp-shift `dc2nProj`, `sdsTheta`, realization matrix `vDepGamma`, factorization `\Gamma \Theta_0 \Gamma^T = \Theta_{SdS}`, `(α, β) → (0, 0)` limits |
| [`PoissonGaugeTheory.lean`](Papers/arxiv_2509_09568/PoissonGaugeTheory.lean) | Sec 4–5 (Eqs. (4.95), (4.96), (5.97), (5.99)) | Intrinsic SdS bracket `sdsPhaseBracket`, local `C^2` Jacobi identity, failure of undeformed Leibniz, `deformedPartial`, deformed Leibniz rule, Poisson gauge transformations, algebra closure, field strength, covariance, conserved currents |
| [`Errata.lean`](Papers/arxiv_2509_09568/Errata.lean) | Sec 1–5 | Concrete 4D (`Fin 4`, `minkowskiMetric4`) counterexamples to all 8 source discrepancies and joint intended-domain non-vacuity witnesses |
| [`../arxiv_2509_09568.lean`](Papers/arxiv_2509_09568/) | All | Top-level umbrella module importing all 13 submodules |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2509_09568
lake exe axioms --module Papers.arxiv_2509_09568
```

## Formalization Notes

This section documents mathematical, sign, branch, and hypothesis discrepancies observed in the compiled TeX source of V. G. Kupriyanov and E. L. F. de Lima, *"Symplectic realization of generalized Snyder-Poisson algebra"*, `arXiv:2509.09568v1` (`Snyder-realizations-1.tex`, lines 515–1381; `%`-commented draft material on lines 1101–1168 is excluded), together with the formalizations and verified 4D (`Fin 4`, `minkowskiMetric4`) counterexamples in [`Errata.lean`](Papers/arxiv_2509_09568/Errata.lean).

---

### 1. Section 1, Eq. (1.5): Yang algebra mixed bracket

- **Compiled source statement**: Eq. (1.5) prints `{x_\mu, x_\nu} = \eta_{\mu\nu} h` immediately after Eq. (1.4), which sets `{x_\mu, x_\nu} = \beta^2 M_{\mu\nu}`.
- **Discrepancy**: For any non-degenerate metric (`\eta_{00} = -1`) and nonzero generator `h`, skew-symmetry of the Poisson bracket forces `{x_0, x_0} = 0 \ne \eta_{00} h`, and off-diagonal `{x_0, x_1} = \beta^2 M_{01}` contradicts `\eta_{01} h = 0` wherever `M_{01} \ne 0`. As confirmed in Section 2.5 (Eq. (2.69), `{x_\mu, p_\nu} = \eta_{\mu\nu} a d` with `h = a d`), the intended relation in Eq. (1.5) is `{x_\mu, p_\nu} = \eta_{\mu\nu} h`.
- **Repaired formalization & 4D disproofs**: `IsYangBrackets` in [`CanonicalAnsatz.lean`](Papers/arxiv_2509_09568/CanonicalAnsatz.lean) encodes `{x_\mu, p_\nu} = \eta_{\mu\nu} h`, verified by `isYangBrackets_yang` in [`YangModel.lean`](Papers/arxiv_2509_09568/YangModel.lean). Concrete 4D counterexamples refuting the literal printed diagonal and off-diagonal identities are proved in [`erratum_sec1_yang_xx_ne_eta_h_diag`](Papers/arxiv_2509_09568/Errata.lean) and [`erratum_sec1_yang_xx_ne_eta_h_offdiag`](Papers/arxiv_2509_09568/Errata.lean).

---

### 2. Section 2.1, Possibility 3, Eq. (2.40) and Eqs. (2.41)–(2.45): Negative-`z` branch and `k_1` coefficient

- **Compiled source statements**:
  1. Eq. (2.40) prints `z = (m^2 - 4 \alpha^2 \beta^2)^{-1/2}` unconditionally (with `m = (1 + \alpha^2 x^2 + \beta^2 p^2) / (x \cdot p)`), and Eq. (2.41) gives the positive-branch formulas for `d` and `c`.
  2. Eqs. (2.42)–(2.45) state `{x_\mu, p_\nu} = \eta_{\mu\nu} + k_1(m) x_\mu x_\nu + k_2(m) p_\mu p_\nu + k_3(m) x_\nu p_\mu` with `k_1(m) = \frac{\alpha^2}{2} \frac{m + \sqrt{m^2 - 4\alpha^2\beta^2}}{\sqrt{m^2 - 4\alpha^2\beta^2}}`, `k_2(m) = \beta^2`, and `k_3(m) = -4\alpha^2\beta^2 / m`.
- **Discrepancies**:
  1. From Eq. (2.39), `(1 + \alpha^2 x^2 + \beta^2 p^2) z = \sqrt{1 + 4\alpha^2\beta^2 z^2}\,(x \cdot p)`, so `m z = \sqrt{1 + 4\alpha^2\beta^2 z^2} > 0` whenever `x \cdot p \ne 0`. Hence `z = (m^2 - 4\alpha^2\beta^2)^{-1/2}` holds when `z > 0` (`m > 0`), whereas on the negative branch `z < 0` (`m < 0`) one has `z = -(m^2 - 4\alpha^2\beta^2)^{-1/2}` (with corresponding branch expressions for `d` and `c`).
  2. Substituting `x_\mu = \bar y_\mu + \beta^2 z \bar\xi_\mu` and `p_\mu = c \bar y_\mu + d \bar\xi_\mu` into `{x_\mu, p_\nu}` and accounting for the `\beta^2 c^2 \bar y_\mu \bar y_\nu` contribution from `p_\mu p_\nu` simplifies the coefficient of `x_\mu x_\nu` to `k_1 = \alpha^2` identically rather than the printed `k_1(m)`.
- **Repaired formalization & 4D disproofs**: Both `z > 0` (`zNonlin_invZ_eq_of_pos`, `zNonlinD_eq_of_invZ_pos`, `zNonlinC_eq_of_invZ_pos`) and `z < 0` (`zNonlin_invZ_eq_of_neg`, `zNonlinD_eq_of_invZ_neg`, `zNonlinC_eq_of_invZ_neg`) branches and the exact mixed bracket (`canonicalBracket_zNonlinX_zNonlinP_m` with `zNonlinK1 α = α^2`) are proved in [`NonlinearAndUVSolutions.lean`](Papers/arxiv_2509_09568/NonlinearAndUVSolutions.lean). Concrete 4D disproofs of the unsigned negative branch and printed `k_1(m)` are proved in [`erratum_sec2_zNonlin_neg_branch`](Papers/arxiv_2509_09568/Errata.lean) and [`erratum_sec2_zNonlin_k1Printed`](Papers/arxiv_2509_09568/Errata.lean).

---

### 3. Section 2.2, Eq. (2.52): Sign of the `M_{\mu\nu}` and mixed `x_\mu p_\nu` terms in the `v`-dependent mixed bracket

- **Compiled source statements**: For `a = \sqrt{1 - \beta^2 \bar\xi^2}`, `b = 0`, `c = -(\alpha/\beta) a`, `d = 1/a` (Eq. (2.50)), the three display lines of Eq. (2.52) write:
  - first line: `+\alpha\beta(\bar y_\mu \bar\xi_\nu - \bar\xi_\mu \bar y_\nu)` in the Darboux expansion;
  - second line: `+\alpha\beta(x_\mu p_\nu - x_\nu p_\mu)` in the factored physical form;
  - third line: `+ 2 \alpha\beta x_\mu p_\nu` in the expanded Snyder–de Sitter bracket.
- **Discrepancy**: Because `a\,\partial_z d + \dots` vanishes and `\{a, d\} = 0`, the master formula (Eq. (2.18)) gives `\{a, c\} - a\,\partial_v c \dots` with sign `-\alpha\beta(\bar y_\mu \bar\xi_\nu - \bar\xi_\mu \bar y_\nu) = -\alpha\beta(x_\mu p_\nu - x_\nu p_\mu)`, yielding `+2\alpha\beta p_\mu x_\nu` (matching Eq. (1.6)).
- **Repaired formalization & 4D disproofs**: `canonicalBracket_vDepX_vDepP_darboux`, `canonicalBracket_vDepX_vDepP_factored`, and `canonicalBracket_vDepX_vDepP` in [`NonlinearAndUVSolutions.lean`](Papers/arxiv_2509_09568/NonlinearAndUVSolutions.lean). Concrete 4D disproofs of the three printed lines are proved in [`erratum_sec2_vDep_line801`](Papers/arxiv_2509_09568/Errata.lean), [`erratum_sec2_vDep_line802`](Papers/arxiv_2509_09568/Errata.lean), and [`erratum_sec2_vDep_line803`](Papers/arxiv_2509_09568/Errata.lean).

---

### 4. Section 2.4, Eq. (2.57) (`t_1`) and Eqs. (2.60)–(2.62) (`\mathcal{F}_2^{(\beta,\Lambda)}`): Inverse formula and metric compatibility

- **Compiled source statements**:
  1. Following Eq. (2.57), the text derives `\tilde y = x + \frac{\beta}{\alpha}\bar\xi` from `\alpha x + \beta p = \beta \bar\xi`.
  2. Eqs. (2.60)–(2.62) introduce the type-2 generating function `\mathcal{F}_2^{(\beta,\Lambda)}(\bar y, \tilde\xi) = ((\Lambda \bar y)\cdot\tilde\xi)/\sqrt{1 - \beta^2 \tilde\xi^2}` under the hypothesis `\Lambda^T \Lambda = \mathbb{I}` and assert that its partial derivatives invert to `\tilde\xi = \Lambda \bar\xi / \sqrt{1 + \beta^2 \bar\xi^2}` and `\tilde y = \Lambda (\bar y + \beta^2 \bar z \bar\xi)\sqrt{1 + \beta^2 \bar\xi^2}`.
- **Discrepancies**:
  1. Substituting `\alpha x + \beta p = \beta\bar\xi` into Eq. (2.33) gives `\tilde y = x + (\beta/\alpha) p = (\beta/\alpha)\bar\xi` (as printed in Eq. (2.57), where `\xi^\mu` denotes `\bar\xi^\mu`).
  2. When norms `\tilde\xi^2 = \eta_{\mu\nu}\tilde\xi^\mu\tilde\xi^\nu` are contracted with an indefinite Minkowski metric `\eta` (such as `minkowskiMetric4`), `\Lambda^T \Lambda = \mathbb{I}` alone does not preserve `\tilde\xi^2`, so inverting `\partial\mathcal{F}_2/\partial\bar y` and `\partial\mathcal{F}_2/\partial\tilde\xi` into the closed-form transformation additionally requires metric compatibility `\Lambda^T \eta \Lambda = \eta` (which holds automatically for Euclidean metric `\eta = \mathbb{I}` or at `\Lambda = \mathbb{I}`). Conversely, a pure Lorentz boost satisfies `\Lambda^T \eta \Lambda = \eta` but violates `\Lambda^T \Lambda = \mathbb{I}`.
- **Repaired formalization & 4D disproofs**: `canTrans1` and `cotangentSecondKindRelated_genFuncF2Dual` (requiring both `Λᵀ * Λ = 1` and `Λᵀ * η * Λ = η`, specialized at `Λ = 1` in `cotangentSecondKindRelated_genFuncF2Dual_one`) in [`CanonicalTransformations.lean`](Papers/arxiv_2509_09568/CanonicalTransformations.lean). Concrete 4D disproofs are proved in [`erratum_sec2_canTrans1_line853`](Papers/arxiv_2509_09568/Errata.lean), [`erratum_sec2_genFuncF2_euclid_rot`](Papers/arxiv_2509_09568/Errata.lean), and [`erratum_sec2_genFuncF2_lorentz_boost`](Papers/arxiv_2509_09568/Errata.lean).

---

### 5. Section 2.5, Eq. (2.66): Argument slip in Yang functional equation

- **Compiled source statement**: Eq. (2.66) prints `k_1(u, z) k_2(v, z) - 2\alpha^2 u\,k_1(u, z) - 2\beta^2 v\,k_2(u, z) + 4\alpha^2\beta^2 u v = 1`.
- **Discrepancy**: Eq. (2.65) defines `a^2 = k_1(u, z) - 2\beta^2 v` and `d^2 = k_2(v, z) - 2\alpha^2 u`; expanding `a^2 d^2 = 1` produces `-2\beta^2 v\,k_2(v, z)` rather than `-2\beta^2 v\,k_2(u, z)` in the third term.
- **Repaired formalization & counterexample**: `yang_sq_mul_eq` and `not_exists_yang_ad_one_of_alpha_beta_ne_zero` in [`YangModel.lean`](Papers/arxiv_2509_09568/YangModel.lean); concrete counterexample in [`erratum_sec2_yang_M7_printed`](Papers/arxiv_2509_09568/Errata.lean).

---

### 6. Section 3, Eq. (3.80): Omitted `\beta^2` factor in the reduced Snyder action

- **Compiled source statement**: Eq. (3.80) prints
  `S_{Snyder} = \int d\tau [p_\mu \dot x^\mu + ((p \cdot x) p_\mu \dot p^\mu) / (1 + \beta^2 p^2) - H]`.
- **Discrepancy**: Differentiating the inverse Beltrami map `\bar y^\mu = x^\mu \sqrt{1 + \beta^2 p^2}` with `\bar\xi_\mu = p_\mu / \sqrt{1 + \beta^2 p^2}` (Eq. (3.79)) gives `\bar\xi_\mu \dot{\bar y}^\mu = p_\mu \dot x^\mu + \beta^2 (p \cdot x)(p_\mu \dot p^\mu)/(1 + \beta^2 p^2)`, so the second kinetic term carries an additional `\beta^2` numerator factor (as also required for the commutative limit `\beta \to 0`). By contrast, Eq. (3.85) in the commutative de Sitter limit retains the analogous `\alpha^2` factor verbatim.
- **Repaired formalization & 4D disproof**: `snyderReducedLagrangian` and `snyder_kinetic_change_of_variables` in [`LimitsAndGeometry.lean`](Papers/arxiv_2509_09568/LimitsAndGeometry.lean); concrete 4D counterexample in [`erratum_sec3_snyderReduced_omitted_beta_sq`](Papers/arxiv_2509_09568/Errata.lean).

---

### 7. Section 4, Eqs. (4.92)–(4.93) and following Eq. (4.95): Index placement in `\Gamma` and non-uniform `(\alpha, \beta) \to (0, 0)` limit

- **Compiled source statements**:
  1. Eqs. (4.92)–(4.93) mix contravariant `x^\mu, p^\mu` and covariant `p_\mu` across rows and print lowered `(\alpha x_\nu + \beta p_\nu)` in the right column of `\Gamma^{\mathcal{M}}_{\mathcal{N}}(X)` (Eq. (4.93)).
  2. Following Eq. (4.95), the text states `\Gamma^{\mathcal{M}}_{\mathcal{N}}(X) \to \delta^{\mathcal{M}}_{\mathcal{N}}` and `\bar\partial_{\mathcal{N}} \to \partial_{\mathcal{N}}` in the limits `\alpha \to 0` and `\beta \to 0`.
- **Discrepancies**:
  1. For covariant physical coordinates `X_{\mathcal{M}} = (x_\mu, p_\mu)` of Eq. (4.87), differentiating with respect to `Y^{\mathcal{N}} = (y^\nu, y_{\ast \nu})` via `\bar y_\mu = \eta_{\mu\rho} \bar y^\rho` produces contravariant `(\alpha x^\nu + \beta p^\nu)` in the right column of `\Gamma^{\mathcal{M}}_{\mathcal{N}}(X)`. Using covariant `(\alpha x_\nu + \beta p_\nu)` violates both `\Gamma \Theta_0 \Gamma^T = \Theta_{SdS}` (Eq. (4.94)) and the extended bracket `{x_\mu, \xi_\ast^\nu}_{ext}`.
  2. Because the bottom-left block of `\Gamma` carries `-\alpha/\beta`, `\Gamma` has no joint limit as `(\alpha, \beta) \to (0, 0)`: along `\alpha = \beta \to 0` the bottom-left block converges to `-\eta \ne 0`, whereas the iterated limit `\alpha = 0` followed by `\beta \to 0` converges to `diag(\eta, I)` (corresponding to metric-lowered position partials `\sum_\mu \eta_{\mu\nu} \partial_{x_\mu}` on covariant `x_\mu` and `\partial_{p_\nu}` on `p_\nu`).
- **Repaired formalization & 4D disproofs**: `vDepGamma`, `vDepGamma_mul_darbouxTheta0_mul_transpose`, `tendsto_vDepGamma_alpha_zero_beta_zero`, and `tendsto_vDepGamma_diag_inr_inl` in [`SymplecticRealization.lean`](Papers/arxiv_2509_09568/SymplecticRealization.lean); `tendsto_deformedPartial_vDepGamma_alpha_zero_beta_zero` in [`PoissonGaugeTheory.lean`](Papers/arxiv_2509_09568/PoissonGaugeTheory.lean). Concrete 4D disproofs are proved via `vDepGammaPrinted` in [`erratum_sec4_vDepGammaPrinted_factorization`](Papers/arxiv_2509_09568/Errata.lean), [`erratum_sec4_vDepGammaPrinted_extBracket`](Papers/arxiv_2509_09568/Errata.lean), and [`erratum_sec4_vDepGamma_diag_limit`](Papers/arxiv_2509_09568/Errata.lean).

---

### 8. Section 5, following Eq. (5.99): Sign of the covariant gauge variation of `\mathcal{F}_{\mathcal{M}\mathcal{N}}`

- **Compiled source statement**: Under `\delta_f A_{\mathcal{M}} := \{f, \xi_{\mathcal{M}} - A_{\mathcal{M}}\} = \bar\partial_{\mathcal{M}} f + \{A_{\mathcal{M}}, f\}` (Eq. (5.97)) and `\mathcal{F}_{\mathcal{M}\mathcal{N}} := \{\xi_{\mathcal{M}} - A_{\mathcal{M}}, \xi_{\mathcal{N}} - A_{\mathcal{N}}\} = \bar\partial_{\mathcal{M}} A_{\mathcal{N}} - \bar\partial_{\mathcal{N}} A_{\mathcal{M}} + \{A_{\mathcal{M}}, A_{\mathcal{N}}\}` (Eq. (5.99)), the text immediately following Eq. (5.99) writes `\delta_f \mathcal{F}_{\mathcal{M}\mathcal{N}} = \{f, \mathcal{F}_{\mathcal{M}\mathcal{N}}\}`.
- **Discrepancy**: Applying `\delta_f` to `\mathcal{F}_{\mathcal{M}\mathcal{N}}` via the deformed Leibniz rule (Eq. (4.96)) and Jacobi identity with `\delta_f A_{\mathcal{M}} = \bar\partial_{\mathcal{M}} f + \{A_{\mathcal{M}}, f\}` (which closes `[\delta_f, \delta_g] = \delta_{\{f, g\}}`) gives `\delta_f \mathcal{F}_{\mathcal{M}\mathcal{N}} = \{\mathcal{F}_{\mathcal{M}\mathcal{N}}, f\} = -\{f, \mathcal{F}_{\mathcal{M}\mathcal{N}}\}` (corresponding to the sign choice `\{A_{\mathcal{M}}, f\}` vs `\{f, A_{\mathcal{M}}\}`).
- **Repaired formalization & 4D disproof**: `sdsFieldStrength_covariant` in [`PoissonGaugeTheory.lean`](Papers/arxiv_2509_09568/PoissonGaugeTheory.lean) and concrete 4D disproof in [`erratum_sec5_fieldStrength_covariant_sign`](Papers/arxiv_2509_09568/Errata.lean).
