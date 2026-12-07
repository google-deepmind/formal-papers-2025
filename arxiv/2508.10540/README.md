# Formalization of *Improper currents in theories with local invariance*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Nuno Barros e Sá, *"Improper currents in theories with local invariance"* (`arXiv:2508.10540v1`), isolated inside `namespace Papers.arxiv_2508_10540` and exported through [`Papers/arxiv_2508_10540.lean`](Papers/arxiv_2508_10540/).

## Source & Attribution

- **Title**: *Improper currents in theories with local invariance*
- **Author(s)**: Nuno Barros e Sá
- **Copyright**: Copyright © 2025 Nuno Barros e Sá (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.10540 (`arXiv:2508.10540v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formalizable definitions, lemmas, and main theorems across Sections 1–5 of `arXiv:2508.10540v1` (`main.tex`, lines 1–375) are formalized for arbitrary spacetime dimension $D \in \mathbb{N}$, arbitrary finite Lagrangian derivative order $n$, and arbitrary finite symmetry-parameter derivative order $m$, on smooth ($C^\infty$) coordinate fields over `EuclideanSpace ℝ (Fin D)`.
- **Modeling scope**:
  - Integration-by-parts and variational localization results use smooth compactly supported variations and cutoff functions on `EuclideanSpace ℝ (Fin D)`.
  - Gauge-covariant currents use Lie-algebra structure constants (`LieAlgebra ℝ`) and non-abelian gauge variations; diffeomorphism-covariant metric currents use smooth nondegenerate symmetric bilinear metric fields and Levi-Civita Christoffel symbols.
  - Consistent with Section 5 (`main.tex:348`), the explicit formula for $\Psi_\nu^\mu$ covers arbitrary $(s_I, r_I)$-tensor fields under coordinate Lie derivatives (spinor fields are outside the tensor-field calculation).
- **Statement discrepancies**: Three typographical discrepancies in the printed equations of `arXiv:2508.10540v1` are documented in [Formalization Notes](#formalization-notes) with compiling off-shell invariant counterexamples and repaired theorems.

## Canonical Upstream Carriers

- **Spacetime & calculus**: `EuclideanSpace ℝ (Fin D)`, `fderiv ℝ`, `ContDiff ℝ ∞`, `HasCompactSupport`, `ContDiffBump`.
- **Integration by parts & cutoffs**: `TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport`, `IsCompact.exists_contDiff_cutoff_eventuallyEq_one`.
- **Determinant variations**: `Matrix.hasDerivAt_det_one_add_smul` (`TauCeti.Analysis.Calculus.FDeriv.Det.Basic`).
- **Riemannian / Levi-Civita geometry**: `TauCeti.Manifold.christoffelFirstKind`, `TauCeti.Manifold.christoffelSecondKind`, `ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm`, `ContinuousLinearMap.isInvertible_of_pos`.
- **Lie algebras**: `LieRing`, `LieAlgebra ℝ` (`Mathlib.Algebra.Lie.Basic`), `Cross.lieRing`.

## Section-to-Module Mapping

| Paper Section | Module | Main Formalized Content |
| :--- | :--- | :--- |
| Foundations | [`JetCalculus.lean`](Papers/arxiv_2508_10540/JetCalculus.lean) | Coordinate partial derivatives `partialDeriv`, right-to-left `iteratedPartial`, `spacetimeDiv`, Schwarz symmetry |
| Foundations | [`VariationalCalculus.lean`](Papers/arxiv_2508_10540/VariationalCalculus.lean) | Total symmetrization `symmetrizeTensor`, `remainderTensor`, compact-support IBP, fundamental lemma of calculus of variations |
| Section 2 (`54–78`) | [`VariationalJet.lean`](Papers/arxiv_2508_10540/VariationalJet.lean) | Order-$n$ jet fiber `JetFiber`, `jetProlongation`, `lagrangianJetPartial`, `eulerLagrangeExpr`, `IsOnShell`, `boundaryCurrentBVert`, `boundaryCurrentB` |
| Section 2 (`60–65`) | [`BoundaryDivergence.lean`](Papers/arxiv_2508_10540/BoundaryDivergence.lean) | Combinatorial Pascal–Leibniz identity and per-order boundary divergence telescoping (`neg_div_boundaryCurrentBVert_order`) |
| Section 2 (`58–118`) | [`NoetherTheorems.lean`](Papers/arxiv_2508_10540/NoetherTheorems.lean) | First-variation identity, stationarity equivalence (`isOnShell_iff_stationary`), `localSymmetryVariation`, `noetherCurrent`, Noether's first and second theorems |
| Section 3 (`122–131`) | [`CurrentJetExpansion.lean`](Papers/arxiv_2508_10540/CurrentJetExpansion.lean) | Parameter-derivative current expansion `expandedCurrent` (Eq. (15)) and bridge `boundaryCurrentBVert_eq_expandedCurrent` |
| Section 3 (`133–156`) | [`CoefficientSystem.lean`](Papers/arxiv_2508_10540/CoefficientSystem.lean) | Order-by-order invariance expansion, symmetric/remainder split (`currentSymPart`, `currentRemPart`), repaired Eq. (18) system |
| Section 3 (`157–180`) | [`BackwardRecursion.lean`](Papers/arxiv_2508_10540/BackwardRecursion.lean) | Backward closed-form solution (Eqs. (28)–(30)), consistency check, recovery of Noether's second theorem |
| Section 3 (`181–198`) | [`ImproperCurrents.lean`](Papers/arxiv_2508_10540/ImproperCurrents.lean) | Main improperness decomposition `J^μ = Ψ^μ + R^μ` (`improper_current_decomposition`, `improper_noetherCurrent_boundaryCurrentBVert`), smooth Stueckelberg witness, and Eq. (18) counterexample |
| Section 4 (`202–244`) | [`GaugeMetricCouplings.lean`](Papers/arxiv_2508_10540/GaugeMetricCouplings.lean) | Gauge+matter split `splitLagrangian`, Lie structure constants, gauge covariant derivative/divergence pairing (Eq. (41)), metric diffeomorphism variation (Eqs. (42)–(44), `main.tex`, lines 233–241) |
| Section 4 (`245–256`, `278–282`) | [`CovariantConservation.lean`](Papers/arxiv_2508_10540/CovariantConservation.lean) | Unified, gauge, and diffeomorphism laws of covariant conservation (Eq. (46)); parcels `Ψ_a^μ` and `S_a^μ` with `∂_μ S_a^μ = 0` |
| Section 4 (`258–272`) | [`CovariantCoefficientSystem.lean`](Papers/arxiv_2508_10540/CovariantCoefficientSystem.lean) | Substituted matter invariance identity (`substituted_matter_invariance_eq`) and shifted coefficient system for `j_a^μ - 𝓙_a^μ` |
| Section 4 (`273–282`) | [`CovariantCurrents.lean`](Papers/arxiv_2508_10540/CovariantCurrents.lean) | Canonical–covariant decomposition `j_a^μ = 𝓙_a^μ + Ψ_a^μ + S_a^μ` (`lowest_order_current_eq_covariant_add_improper`), `𝔰𝔬(3)` gauge and non-flat `D = 2` metric witnesses |
| Section 5 (`286–311`) | [`CanonicalCurrents.lean`](Papers/arxiv_2508_10540/CanonicalCurrents.lean) | Order-0 boundary specialization (`fullNoetherJetCoeff_zero_eq`) and global matter restriction (`restrictMatterLagrangian`, `eulerLagrangeExpr_restrictMatterLagrangian`) |
| Section 5 (`286–290, 298`) | [`GaugeCanonicalCurrents.lean`](Papers/arxiv_2508_10540/GaugeCanonicalCurrents.lean) | Repaired non-abelian gauge lowest-order current (`gauge_lowest_order_current_eq`) and `A_μ^a = 0` canonical reduction (`gauge_lowest_order_current_at_zero`) |
| Section 5 (`288`) | [`GaugeCurrentErrata.lean`](Papers/arxiv_2508_10540/GaugeCurrentErrata.lean) | Compiling `2D` `𝔰𝔬(3)` Yang–Mills and `2D` `aff(1)` BF counterexamples to printed Eq. (53) |
| Section 5 (`292–298`) | [`DiffeoCanonicalCurrents.lean`](Papers/arxiv_2508_10540/DiffeoCanonicalCurrents.lean) | Repaired diffeomorphism lowest-order current (`diffeo_lowest_order_current_eq`) and Minkowski `g = η` reduction (`diffeo_lowest_order_current_at_minkowski`) |
| Section 5 (`294`) | [`ScalarDensityJet.lean`](Papers/arxiv_2508_10540/ScalarDensityJet.lean) | Smooth `ContDiffBump`-extended `2D` metric-vector scalar density `L_m = (1/2)√\|det g\| (div_g V)^2` and Fréchet derivative |
| Section 5 (`294`) | [`ScalarDensityInvariance.lean`](Papers/arxiv_2508_10540/ScalarDensityInvariance.lean) | Off-shell diffeomorphism invariance (`δL_m + ∂_ρ(L_m ξ^ρ) = 0`) for `scalarDensityLagrangian` on `det g ∈ (3, 5)` |
| Section 5 (`294`) | [`DiffeoCurrentErrata.lean`](Papers/arxiv_2508_10540/DiffeoCurrentErrata.lean) | Compiling `2D` curved-metric scalar-density counterexample isolating both discrepancies in Eq. (54) |
| Section 5 (`302–319, 334–346`) | [`SuperpotentialCurrents.lean`](Papers/arxiv_2508_10540/SuperpotentialCurrents.lean) | Superpotential `𝓢_a^{μχ}` (Eq. (57), `main.tex`, line 309), `j_a^μ = 𝓙_a^μ + Ψ_a^μ - ∂_χ 𝓢_a^{μχ}`, Yang–Mills (`m = 0, P = 0`) and GR (`m = 1, P = 1`) limits, sharpness, and symmetric `∂_μ ∂_χ 𝓢^{μχ} = 0` counterexample |
| Section 5 (`320–332`) | [`ElectromagneticCurrent.lean`](Papers/arxiv_2508_10540/ElectromagneticCurrent.lean) | Minkowski Maxwell Lagrangian `L_m = -(1/4) F_{μν} F^{μν}`, curved-metric stress-energy `𝓙_ν^μ`, canonical tensor `j_ν^μ`, Belinfante–superpotential identity (Eq. (63), `main.tex`, line 331), and `D = 4` dipole and plane-wave witnesses |
| Section 5 (`348–357`) | [`TensorFieldCurrents.lean`](Papers/arxiv_2508_10540/TensorFieldCurrents.lean) | General `(s_I, r_I)`-tensor Lie derivative variation (Eq. (67), `main.tex`, line 350), exact index-replacement formula (Eq. (68)), scalar vanishing, vector/covector cases, non-vanishing for every non-scalar rank in `D ≥ 2`, and `D = 1` sharpness |

## Formalization Notes

All entries below apply to Nuno Barros e Sá, *"Improper currents in theories with local invariance"*, `arXiv:2508.10540v1` (`main.tex`).

---

### 1. Extraneous trailing `= 0` in the low-order coefficient identity (`main.tex:136`, Eq. (18))

- **Source location**: `main.tex`, line 136, Eq. (18) (`arXiv:2508.10540v1`).
- **Discrepancy**: Eq. (18) prints
  $$j_a^{(\mu_i\ldots\mu_0)} = \sum_{I=1}^N \frac{\delta L}{\delta\phi_I} f_{Ia}^{\mu_i\ldots\mu_0} - \partial_\nu j_a^{\mu_i\ldots\mu_0\nu} = 0 \quad \text{for } i = 0, \ldots, m-1.$$
  In the parameter-derivative expansion (`main.tex`, lines 128–131; Eq. (16)), setting the coefficient of $\partial_{\mu_i}\cdots\partial_{\mu_0}\varepsilon^a$ to zero yields
  $$\sum_{I=1}^N \frac{\delta L}{\delta\phi_I} f_{Ia}^{\mu_i\ldots\mu_0} - \partial_\nu j_a^{\mu_i\ldots\mu_0\nu} - j_a^{(\mu_i\ldots\mu_0)} = 0,$$
  so the trailing `= 0` in Eq. (18) is extraneous: neither side need vanish identically. Indeed, `main.tex`, line 153 (Eq. (23)) and lines 159–160 (Eq. (26)) immediately drop `= 0` and solve for $j_a^{(\mu_i\ldots\mu_0)}$ as a nontrivial function of the Euler–Lagrange expressions and remainder tensors.
- **Formal counterexample**: [`ImproperCurrents.erratum_eq136_counterexample`](Papers/arxiv_2508_10540/ImproperCurrents.lean#L639) constructs a smooth ($C^\infty$) $1$-dimensional Stueckelberg gauge theory ($D = 1$, $N = 2$, $A = 1$, $m = 1$, $n = 1$, $P = 1$) with Lagrangian $L(A, \theta, \partial_0 A, \partial_0 \theta) = \frac{1}{2}(\partial_0 \theta - A)^2$ and local symmetry $\delta A = \partial_0 \varepsilon$, $\delta\theta = \varepsilon$ ($K = 0$). Off-shell local invariance holds identically for all smooth compactly supported $\varepsilon$, yet at $(A, \theta) = (1, 0)$ and $i = 0 < m$, both $j^{(0)}(0)$ and $\sum_I (\delta L / \delta\phi_I) f_I^0 - \partial_0 j^{0 0}(0)$ equal $1 \neq 0$.
- **Repaired statement**: [`CoefficientSystem.jet_coeff_sym_low_of_local_invariance`](Papers/arxiv_2508_10540/CoefficientSystem.lean#L352) proves the identity without the stray trailing `= 0`.

---

### 2. Index placement and structure-constant ordering in the non-abelian gauge current (`main.tex:288`, Eq. (53))

- **Source location**: `main.tex`, line 288, Eq. (53) (`arXiv:2508.10540v1`).
- **Discrepancies**: When substituting $\delta A_\nu^b = \partial_\nu \varepsilon^b + g\, C^{bca} A_\nu^c \varepsilon^a$ (relabeling Eq. (40) at `main.tex`, line 224) into the Noether current formula Eq. (5) (`main.tex`, line 65), the gauge-field contribution to the lowest-order coefficient $j_a^{\mu_1}$ printed in Eq. (53) has two typographical index discrepancies in the factor $g\, C^{abc} \cdots \frac{\partial L_m}{\partial(\partial_{\mu_j}\cdots\partial_{\mu_1} A_\nu^b)} \partial_{\mu_j}\cdots\partial_{\mu_{i+1}} A_\mu^c$:
  1. $A_\mu^c$ uses an uncontracted index $\mu$ rather than the summed spacetime index $\nu$ matching $A_\nu^b$; it should be $A_\nu^c$.
  2. The structure constant ordering $C^{abc}$ places the parameter index $a$ first rather than last as in $C^{bca}$ (or $-C^{bac}$ when antisymmetric in the last two slots). Note that the paper's covariant-derivative definition (`main.tex`, line 224; Eq. (40)) puts the parameter index last in $C^{abc} A_\mu^b \varepsilon^c$.
- **Formal counterexamples**:
  1. [`GaugeCurrentErrata.erratum_eq288_counterexample`](Papers/arxiv_2508_10540/GaugeCurrentErrata.lean#L644) constructs a smooth ($C^\infty$) $2$-dimensional $\mathfrak{so}(3)$ Yang–Mills theory ($D = 2$, $A = 3$, $N_m = 0$, $n = 1$, $m = 0$, via `Cross.lieRing`) that is identically gauge invariant off-shell ($K = 0$), where $j_0^0(0) = -2$ and $j_0^1(0) = 1$, refuting every interpretation of the uncontracted $A_\mu^c$ expression (both fixed $\mu \in \{0, 1\}$ and summed over $\mu$).
  2. [`GaugeCurrentErrata.erratum_eq288_lie_index_counterexample`](Papers/arxiv_2508_10540/GaugeCurrentErrata.lean#L942) constructs a smooth ($C^\infty$) $2$-dimensional $\mathfrak{aff}(1)$ non-abelian BF gauge theory ($D = 2$, $A = 2$, $N_m = 2$, $n = 1$, $m = 0$) where $A_\mu^c$ is independent of $\mu$ (isolating the Lie-index ordering), off-shell gauge invariance holds identically ($K = 0$), and $j_1^0(0) = -1$ whereas $C^{1 b c} = 0$ evaluates the printed $C^{abc}$ formula to $0 \neq -1$.
- **Repaired statement**: [`GaugeCanonicalCurrents.gauge_lowest_order_current_eq`](Papers/arxiv_2508_10540/GaugeCanonicalCurrents.lean#L312) derives the exact identity with `C b c a` and `A_field c ν`.

---

### 3. Overall sign and Christoffel index order in the diffeomorphism current (`main.tex:294–295`, Eq. (54))

- **Source location**: `main.tex`, lines 294–295, Eq. (54) (`arXiv:2508.10540v1`).
- **Discrepancies**: Substituting the metric diffeomorphism variation Eq. (42) (`main.tex`, line 233),
  $$-\delta g_{\nu_2\nu_3} = (\Gamma_{\nu_1\nu_2\nu_3} + \Gamma_{\nu_1\nu_3\nu_2})\varepsilon^{\nu_1} + g_{\nu_1\nu_2}\partial_{\nu_3}\varepsilon^{\nu_1} + g_{\nu_1\nu_3}\partial_{\nu_2}\varepsilon^{\nu_1},$$
  into Eq. (5) (`main.tex`, line 65) produces two discrepancies in the metric sum on `main.tex`, line 294:
  1. Because Eq. (42) gives $-\delta g_{\nu_2\nu_3}$ rather than $+\delta g_{\nu_2\nu_3}$, the metric-variation sum in Eq. (54) is missing an overall minus sign in front of the sum over $j, i$.
  2. Inside that sum, `(\Gamma_{\nu_1\nu_2\nu_3}+\Gamma_{\nu_1\nu_2\nu_3})` repeats the first term instead of reading `\Gamma_{\nu_1\nu_2\nu_3}+\Gamma_{\nu_1\nu_3\nu_2}` as in Eq. (42) (and for general curved metrics $\Gamma_{\nu_1\nu_2\nu_3} \neq \Gamma_{\nu_1\nu_3\nu_2}$).
- **Formal counterexample**: [`DiffeoCurrentErrata.erratum_eq294_counterexample`](Papers/arxiv_2508_10540/DiffeoCurrentErrata.lean#L551) exhibits a smooth ($C^\infty$) $2$-dimensional curved-metric plus vector-field scalar density $L_m = \frac{1}{2}\sqrt{|\det g|}\, (\nabla_\mu V^\mu)^2$ (smoothly extended via `ContDiffBump (4 : ℝ)` on `JetFiber 2 (2 * 2 + 2) 1`, first-order in derivatives, i.e. parameter `n = 0` with jet order `n + 1 = 1` and `m = 1`), proved identically diffeomorphism invariant off-shell (`K = 0`) for all smooth symmetric metrics with $\det g \in (3, 5)$ and all smooth $V, \xi$. Evaluating along $g(z)(u, v) = (2 + \frac{1}{4}\sin z_0) u_0 v_0 + \frac{1}{4}\sin z_0\,(u_0 v_1 + u_1 v_0) + 2 u_1 v_1$ and $V^0(y) = y_0 + 1, V^1(y) = 0$ at $x = 0$:
  - At $(\nu_1, \mu_1) = (0, 0)$, the true value is $j_0^0(0) = 289/256$, while both the printed Eq. (54) and its index-fixed (but still sign-missing) variant evaluate to $221/256 \neq 289/256$, isolating the missing overall minus sign.
  - At $(\nu_1, \mu_1) = (0, 1)$, the true value is $j_0^1(0) = 0$, while the printed Eq. (54) evaluates to $-17/64 \neq 0$ and its sign-fixed repeated-index variant evaluates to $17/64 \neq 0$, isolating the repeated Christoffel index typo.
- **Repaired statement**: [`DiffeoCanonicalCurrents.diffeo_lowest_order_current_eq`](Papers/arxiv_2508_10540/DiffeoCanonicalCurrents.lean#L397) derives the exact lowest-order diffeomorphism current with the overall minus sign and `Γ_{ν₁ ν₂ ν₃} + Γ_{ν₁ ν₃ ν₂}`.
