# Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with Entropy-Stable Discontinuous Galerkin Methods

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`Papers.arxiv_2508_21427`) of:

- **Authors:** Ferdinand Thein, Hendrik Ranocha
- **Title:** *Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with Entropy-Stable Discontinuous Galerkin Methods*
- **Identifier:** `arXiv:2508.21427` (`DOI: 10.1016/j.jcp.2026.114959`)
- **Compiled TeX source:** `manuscript_thein_ranocha_rev1.tex`

## Formalization Notes

All items below refer to the compiled LaTeX manuscript
`manuscript_thein_ranocha_rev1.tex` (`arXiv:2508.21427`).
Each discrepancy is witnessed by a compiling Lean counterexample on genuine admissible states
satisfying the paper's standing assumptions, alongside the amended Lean theorem.

---

### 1. Appendix A: Entropy Hessian Formulas, `ker(A₃)`, and Compatibility Verification (`lines 1825–1882`, `1992`, `2001`)

**Source location:** `manuscript_thein_ranocha_rev1.tex`, Appendix A, `lines 1825–1882`, `line 1992`, and `line 2001`.

**Statement discrepancy:**

1. **Second derivatives of `\eta` (`lines 1825–1827`, `1851–1867`):**
   - `line 1825` prints the diagonal spatial numerator as `(1 + u_i^2)(3 + 2|\mathbf{u}|^2) + u_i^2(1 + |\mathbf{u}|^2)` (equivalently `(3 + 2|\mathbf{u}|^2) + u_i^2(4 + 3|\mathbf{u}|^2)`), and `lines 1826, 1851–1858` print the off-diagonal / rank-1 matrix `A₂` factor as `4 + 3|\mathbf{u}|^2`. Differentiating `h_i = -\tfrac{1}{4} p^{-1/4} u_i` yields `7 + 6|\mathbf{u}|^2` in both places:
     `(3 + 2|\mathbf{u}|^2)\delta_{ij} + (7 + 6|\mathbf{u}|^2)u_i u_j`.
   - `line 1827` prints `\partial_{w_i w_{d+1}}^2 \eta = -\frac{u_i(5 + 6|\mathbf{u}|^2)}{16 p^{5/4}(3 + 2|\mathbf{u}|^2)}`, whereas the true mixed derivative is **positive**, `+\frac{u_i(5 + 6|\mathbf{u}|^2)}{16 p^{5/4}(3 + 2|\mathbf{u}|^2)}`. Consequently, the off-diagonal border entries of `D^2(-\eta)` (`A₃`, `lines 1861–1867`) carry a minus sign, `-u_i(5 + 6|\mathbf{u}|^2)\sqrt{1 + |\mathbf{u}|^2}`.
2. **Nullspace claim and indefiniteness of printed `A₁ + A₂ + A₃` (`lines 1875–1881`):**
   - `line 1875` states that all vectors `(v_1, \dots, v_d, 0)^T \in \R^{d+1}` belong to `\ker(A₃)` and argues for `A₁ + A₂ + A₃ > 0` by evaluating `A₁ + A₂` on `(v_1, \dots, v_d, 0)^T` and `A₃` separately on `(0, \dots, 0, v_{d+1})^T`. Because `A₃` has nonzero border entries whenever `\mathbf{u} \neq \mathbf{0}`, `(v_1, \dots, v_d, 0)^T` is not in `\ker(A₃)`, cross-terms cannot be omitted, and the printed `A₁ + A₂ + A₃` matrix fails positive semidefiniteness for `d = 2, p = 1, \mathbf{u} = (2, 0)`.
3. **Intermediate expressions in componentwise compatibility (`lines 1992, 2001`):**
   - `line 1992` writes `u_k^2(1 + |\mathbf{u}|^2) - (3 + 2|\mathbf{u}|^2)` instead of `u_k^2(1 + 2|\mathbf{u}|^2) - (3 + 2|\mathbf{u}|^2)` when summing `\nabla_{\overline{\mathbf{w}}}\eta^T \overline{\mathbf{A}}^{(k,\cdot)} + \partial_{w_{d+1}}\eta`, although `\eqref{deriv_etaflux_cons}` (`line 1901`) states the exact expression.
   - `line 2001` writes `-\frac{1}{4}\frac{\eta}{p}\frac{u_k(1 - 2|\mathbf{u}|^2)}{(1 + |\mathbf{u}|^2)(3 + 2|\mathbf{u}|^2)}` when evaluating `\nabla_{\overline{\mathbf{w}}}\eta^T \overline{\mathbf{a}} = \partial_{w_{d+1}} q_k`, with `(1 + |\mathbf{u}|^2)` instead of `\sqrt{1 + |\mathbf{u}|^2}` in the denominator (since `\eta / p = p^{-1/4}\sqrt{1 + |\mathbf{u}|^2}`), although `\eqref{deriv_etaflux_cons}` (`line 1902`) states the exact expression.

**Lean counterexamples (`EntropyHessian.lean`, `FluxJacobianCompatibility.lean`):**
- `Papers.arxiv_2508_21427.paperSecondDeriv_castSucc_ne_fderiv` (`d = 2, p = 1, u = (2, 0)`): distinguishes `fderiv ℝ (fun w ↦ physEntropyVars w 0)` from the `line 1825` formula (`EntropyHessian.lean`).
- `Papers.arxiv_2508_21427.paperMixedDeriv_ne_fderiv` (`d = 2, p = 1, u = (2, 0)`): distinguishes `∂²_{w₀ w₂} η` from the negative `line 1827` formula (`EntropyHessian.lean`).
- `Papers.arxiv_2508_21427.not_paperA3_mulVec_zero_mem`: proves `(1, 0, 0) ∉ ker(paperA3Matrix (2, 0))` (`EntropyHessian.lean`).
- `Papers.arxiv_2508_21427.paperHessianNegEntropy_not_posSemidef`: proves `ValidSpaceDim 2`, admissibility of `primToCons 1 (2, 0)`, strict negativity of the quadratic form of `paperA1Matrix + paperA2Matrix + paperA3Matrix` at `v = (-1, 0, 1)`, and `¬ (paperHessianNegEntropyMatrix 1 (2, 0)).PosSemidef` (`EntropyHessian.lean`).
- `Papers.arxiv_2508_21427.paperLine1992_compatNum_ne_fderiv`: distinguishes `∂_{w₀} q₀` from the `line 1992` expression at `d = 2, p = 1, u = (2, 0)` (`FluxJacobianCompatibility.lean`).
- `Papers.arxiv_2508_21427.paperLine2001_compatDenom_ne_fderiv`: distinguishes `∂_{w₂} q₀` from the `line 2001` expression at `d = 2, p = 1, u = (2, 0)` (`FluxJacobianCompatibility.lean`).

**Amended theorems (`EntropyHessian.lean`, `FluxJacobianCompatibility.lean`):**
- `Papers.arxiv_2508_21427.mathEntropyHessianMatrixPrim_posDef` (via Schur-complement sum-of-squares), `Papers.arxiv_2508_21427.fderiv_fderiv_mathEntropy_pos`, `Papers.arxiv_2508_21427.strictConvexOn_mathEntropy`, `Papers.arxiv_2508_21427.strictConcaveOn_physEntropy`, `Papers.arxiv_2508_21427.physEntropyVars_vecMul_consFluxJacMatrix`, `Papers.arxiv_2508_21427.fderiv_physEntropyFlux_eq_fderiv_consFlux`, and `Papers.arxiv_2508_21427.isLaxConvexEntropyPairOn_consFlux`.

---

### 2. Section 4.2: `RadSymS` Positivity Theorem `\label{apbp}` for `d = 2` (`lines 1006–1037`)

**Source location:** `manuscript_thein_ranocha_rev1.tex`, Section 4.2, Theorem `\label{apbp}` (`lines 1006–1037`).

**Statement discrepancy:**
Assuming `d ∈ {2, 3}`, `\Delta x > 0`, `\lambda \geq 1`, `|b_{\pm}| < a_{\pm}`, and merely `\overline{x} \geq 0` (splitting into `\overline{x} > 0` and `\overline{x} = 0`), Theorem `\label{apbp}` states `\tilde{q} < 1` (`line 1029`) and `|b'| < a'` (`line 1035`). In two space dimensions (`d = 2`), `\tilde{q} = \Delta x / (2\overline{x})`:
1. At `\overline{x} = \Delta x / 2` (which occurs in Step `(IV)` for even `n_{\mathrm{paper}}`, `j_{\mathrm{paper}} = 1`), `\tilde{q} = 1`, violating `\tilde{q} < 1` (though `1 - \tilde{q} = 0` still preserves `|b'| < a'`).
2. For `0 < \overline{x} < \Delta x / 2`, `\tilde{q} > 1`, so `1 - \tilde{q} < 0` and `a'` can become strictly negative.

**Lean counterexamples (`RadialSolver.lean`):**
- `Papers.arxiv_2508_21427.not_radQtilde_lt_one_at_half_dx`: proves `radQtilde 2 (dx / 2) dx = 1` for every `0 < dx`.
- `Papers.arxiv_2508_21427.not_abs_eulerStep_snd_lt_fst_small_x`: proves for `d = 2`, `\overline{x} = 1/4`, `\Delta x = 1`, `\lambda = 1`, and admissible states `(10, 0), (1, 0) ∈ radConsSet` that `(eulerStep 2 10 0 1 0 (1/4) 1 1).1 = -7/2 < 0`, giving a counterexample to `|b'| < a'`.

**Amended theorems (`RadialSolver.lean`):**
- `Papers.arxiv_2508_21427.radQtilde_le_one_of_half_dx_le` (`\tilde{q} \le 1` for `d = 2`, `\Delta x / 2 \le \overline{x}`) and `Papers.arxiv_2508_21427.radQtilde_dim3_le_sqrt_three_div_two` (`\tilde{q} \le \sqrt{3}/2 < 1` for `d = 3`, `0 < \overline{x}`).
- `Papers.arxiv_2508_21427.eulerStep_mem_radConsSet`: proves `eulerStep d am bm ap bp xbar dx lam ∈ radConsSet` under the sharp guard `xbar = 0 ∨ (d = 2 → dx / 2 ≤ xbar)`.
- `Papers.arxiv_2508_21427.radSymsState_mem_radConsSet` & `Papers.arxiv_2508_21427.radSymsState_grid_mem_radConsSet`: verify that every call in Steps `(III)–(IV)` satisfies this guard and preserves `|b_{n,j}| < a_{n,j}`.

---

### 3. Section 5: Manufactured Convergence Test Wave Speed Typo (`line 1145`)

**Source location:** `manuscript_thein_ranocha_rev1.tex`, Section 5, `line 1145`.

**Statement discrepancy:**
In the smooth manufactured convergence test (`lines 1140–1150`), the wave speeds are typeset as `\alpha_2 = \sqrt{10}{4}` and `\alpha_3 = \sqrt{15}{4}` without `\frac`. Parsed literally as `4\sqrt{10}` and `4\sqrt{15}` rather than `\sqrt{10}/4` and `\sqrt{15}/4`, the energy equation residual does not vanish as stated on `line 1150`.

**Lean counterexample (`Benchmarks.lean`):**
- `Papers.arxiv_2508_21427.not_energyResidual_zero_of_literal_alpha2`: proves that substituting `4 * Real.sqrt 10` in the `2D` manufactured solution gives energy residual `-15 * Real.sqrt 10 ≠ 0` at `(t = 0, x = 0)`.

**Amended definition and theorem (`Benchmarks.lean`):**
- `Papers.arxiv_2508_21427.manufacturedWaveSpeed d = Real.sqrt (5 * d) / 4` (giving `\sqrt{10}/4` for `d = 2` and `\sqrt{15}/4` for `d = 3`) and `Papers.arxiv_2508_21427.manufacturedConsState_pde_residual`, proving exact residual `(3/4 \cos(\dots), \dots, 3/4 \cos(\dots), 0)` for all `0 < d`, `t`, `x`.

## Source & Attribution

- **Title**: *Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with Entropy-Stable Discontinuous Galerkin Methods*
- **Author(s)**: Ferdinand Thein, Hendrik Ranocha
- **Copyright**: Copyright © 2026 Ferdinand Thein, Hendrik Ranocha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.21427 (`arXiv:2508.21427v2`); DOI: https://doi.org/10.1016/j.jcp.2026.114959; Journal of Computational Physics, vol. 561, 2026, p. 114959 (Rank #180)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizations are proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero extra axioms, and zero unproved hypotheses.

- **Included in Lean:**
  - Relativistic energy-momentum tensor and spacetime divergence (`\eqref{div}`), equation of state (`e = 3p`), conservative/primitive admissible sets and bijections (`\eqref{eq:cons-var}`, `\eqref{eq:prim-var}`), physical and mathematical entropy–entropy flux pairs (`\eqref{def:entropy}`, `\eqref{def:entropy_flux}`), entropy variables (`\eqref{deriv_eta_cons}`), and Tadmor flux potentials (`\eqref{eq:flux_potential}`).
  - Algorithmic derivation and exact proof of Tadmor entropy conservation, symmetry, consistency, and smoothness for the newly constructed two-point numerical flux (`Theorem \label{thm:entropy-conservative-flux}`), plus local Lax–Friedrichs / Rusanov entropy-stable fluxes (`lines 742, 773, 1437`).
  - First derivatives, entropy generating potential (`\eqref{eq:main_field_pot}`), repaired conservative Hessian (`D^2(-\eta)`), strict convexity/concavity (`strictConvexOn_mathEntropy`, `strictConcaveOn_physEntropy`), flux Jacobians (`\eqref{eq:flux-normal-jac}`), and entropy–flux compatibility (`\eqref{entropy_flux_rel}`).
  - Degree-3 (`P = 3`) Gauss–Lobatto–Legendre (GLL) FSBP structure, strong-form DGSEM equivalence, curvilinear free-stream/conservation/entropy telescoping, multi-element periodic semi-discrete entropy conservation and Rusanov stability, Hennemann subcell FV–DGSEM blending, shock indicator (`\tilde{p}\sqrt{1+|\mathbf{u}|^2}`), Kraaijevanger `SSPRK(4,3)` stability (`c_{\mathrm{SSP}} = 2`), concavity of conservative pressure, and the Zhang–Shu positivity-preserving limiter.
  - Radial symmetry ansatz (`\eqref{orisys}`), quasi-1D PDE and rectangular weak contour reduction (`\eqref{radsys}`, `\eqref{weak_contour}` on coordinate rectangles `[t₁, t₂] × [x₁, x₂]`), `RadSymS` staggered grid admissibility on `radDomain`, repaired positivity theorem `\label{apbp}`, and stationary preservation.
  - Rankine–Hugoniot 3-shock conditions (`\eqref{pplus}`, `\eqref{ungl}`), Lai's self-similar ODE (`\eqref{GL_ODE_sys}`), global forward existence/uniqueness up to `\theta_{\max} > \sqrt{3}`, unique 3-shock root (`\eqref{vvalue}`, `\eqref{shockvalues}`), the smooth manufactured convergence test PDE residual, and admissibility/instantiations for Examples 1–5.
- **Out of scope:** General convex piecewise-smooth contour Green's theorem (`\eqref{weak_contour}` outside axis-aligned rectangles and the triangular contour derivation of `Euler`), runtime Julia execution in `Trixi.jl`, `p4est` adaptive mesh refinement tree operations, `OrdinaryDiffEq.jl` embedded error estimators / adaptive step-size controllers, and floating-point simulation tables and figures (Tables 1–4, Figs. 1–16).

## Module Map

| Source section | Lean module | Summary |
|:--- |:--- |:--- |
| Section 2 (`lines 218–328`) | [`ConservativeSystem`](Papers/arxiv_2508_21427/ConservativeSystem.lean) | Relativistic setup, Minkowski metric, state spaces, primitive–conservative bijection |
| Section 2 (`lines 329–437`) | [`FluxAndEntropy`](Papers/arxiv_2508_21427/FluxAndEntropy.lean) | Conservative fluxes, entropies, entropy variables, flux potentials, 2D/3D witnesses |
| Section 3 (`lines 394–669`) | [`EntropyConservativeFlux`](Papers/arxiv_2508_21427/EntropyConservativeFlux.lean) | Jump/mean calculus, jump expansions, Tadmor EC flux theorem |
| Section 3, Rusanov flux | [`RusanovEntropyFlux`](Papers/arxiv_2508_21427/RusanovEntropyFlux.lean) | Local consistency and differentiability of `ecFlux`, Rusanov ES flux & witnesses |
| Appendix A (`lines 1775–1819`) | [`EntropyFirstDerivatives`](Papers/arxiv_2508_21427/EntropyFirstDerivatives.lean) | First derivatives of primitive variables, entropy derivatives, generating potential |
| Appendix A (`lines 1821–1882`) | [`EntropyHessian`](Papers/arxiv_2508_21427/EntropyHessian.lean) | Repaired entropy Hessian, `C²` regularity, strict convexity/concavity, Hessian formalization notes |
| Appendix A, `\eqref{entropy_flux_rel}` | [`FluxJacobianCompatibility`](Papers/arxiv_2508_21427/FluxJacobianCompatibility.lean) | Entropy flux derivatives, flux Jacobian, `\eqref{entropy_flux_rel}`, `lines 1992, 2001` witnesses |
| Section 4.1 (`lines 711–760`) | [`DiscontinuousGalerkin`](Papers/arxiv_2508_21427/DiscontinuousGalerkin.lean) | GLL `P = 3` FSBP, strong DGSEM, curvilinear element & 1D coupled EC/ES DGSEM |
| Section 4.1 (`lines 750–770`) | [`MultiElementDGSEM`](Papers/arxiv_2508_21427/MultiElementDGSEM.lean) | Multi-dimensional periodic curvilinear multi-element DGSEM & witnesses |
| Section 4.1 (`lines 771–775`) | [`SubcellBlending`](Papers/arxiv_2508_21427/SubcellBlending.lean) | Shock indicator, Hennemann subcell FV–DGSEM blending & stability witnesses |
| Section 4.1 (`lines 777–781`) | [`SSPRKAndLimiter`](Papers/arxiv_2508_21427/SSPRKAndLimiter.lean) | Kraaijevanger `SSPRK(4,3)`, pressure concavity, Zhang–Shu limiter & witnesses |
| Section 4.2 (`lines 809–840`) | [`RadialStateSpace`](Papers/arxiv_2508_21427/RadialStateSpace.lean) | 1D radial admissible sets, state transformations, radial momentum flux |
| Section 4, 4.2 (`lines 693–850`) | [`RadialBalance`](Papers/arxiv_2508_21427/RadialBalance.lean) | Radial ansatz, quasi-1D PDE reduction, rectangular weak contour balance |
| Section 4.2 (`lines 861–1101`) | [`RadialSolver`](Papers/arxiv_2508_21427/RadialSolver.lean) | `RadSymS` grid, `Euler` step root & repaired `\label{apbp}`, stationary preservation |
| Section 5 (RH & ODE setup) | [`RankineHugoniot`](Papers/arxiv_2508_21427/RankineHugoniot.lean) | Rankine–Hugoniot 3-shock equivalence, self-similar ODE vector field & reduction |
| Section 5 (Self-similar ODE) | [`SelfSimilarSolution`](Papers/arxiv_2508_21427/SelfSimilarSolution.lean) | Local rarefaction & global forward existence, uniqueness, and 3-shock root |
| Section 5 (Benchmarks) | [`Benchmarks`](Papers/arxiv_2508_21427/Benchmarks.lean) | Manufactured convergence test PDE residual & `line 1145` witness, Examples 1–5 |
| Umbrella export | [`arxiv-2508.21427`](Papers/arxiv_2508_21427/) | Re-exports all seventeen formalization modules under `Papers.arxiv_2508_21427` |
