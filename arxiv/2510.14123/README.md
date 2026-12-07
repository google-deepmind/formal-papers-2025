# Exponential and algebraic decay in Euler--alignment system with nonlocal interaction forces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the pressureless Euler--alignment system with nonlocal interaction forces and radial communication weights (`arXiv:2510.14123v2`, staged source `LT_hydro_final_v2.tex`, dated 2025-10-27).

## Source & Attribution

- **Title**: *Exponential and algebraic decay in Euler--alignment system with nonlocal interaction forces*
- **Author(s)**: José A. Carrillo, Young-Pil Choi, Dowan Koo, Oliver Tse
- **Copyright**: Copyright © 2025 José A. Carrillo, Young-Pil Choi, Dowan Koo, Oliver Tse (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.14123 (`arXiv:2510.14123v2`, compiled from `LT_hydro_final_v2.tex`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Four statement-level clarifications and regularity conventions observed during formalization of `LT_hydro_final_v2.tex` (`arXiv:2510.14123v2`) are documented below.

1. **Corollary 2.1 (`LT_hydro_final_v2.tex:970-993`, `arXiv:2510.14123v2`)**: The source statement assumes `x, y, z \in \mathrm{supp}(\rho_0)` with `x > y` and the local increment bound `|\eta(x) - \eta(y)| \le R` alongside local bounds on `\psi` over `|r| \le R`. Because Remark 1.1 (`LT_hydro_final_v2.tex:371-373`) explicitly permits communication weights `\psi` that vanish outside `[-R, R]`, the local bound `|\eta(x) - \eta(y)| \le R` alone does not prevent `|\eta(x) - \eta(z)|` and `|\eta(y) - \eta(z)|` from both exceeding `R` when `D_\eta > R`, in which case `\Psi(\eta(x) - \eta(z)) - \Psi(\eta(y) - \eta(z))` can vanish. The upper bounds remain valid under `|\eta(x) - \eta(y)| \le R` alone (`Papers.arxiv_2510_14123.cor_psi_bounded_upper`, `Papers.arxiv_2510_14123.cor_psi_singular_upper`). For the two-sided bounds, `Papers.arxiv_2510_14123.cor_psi_bounded` and `Papers.arxiv_2510_14123.cor_psi_singular` assume the global diameter bound `Metric.diam (η '' S) \le R` actually used in Section 4 after waiting until `D_\eta(t) \le R` via Proposition 3.1(i), accompanied by formal counterexamples `Papers.arxiv_2510_14123.cor_psi_bounded_counterexample` (`\phi = \mathbf{1}_{[0, 1]}`, `S = [0, 10]`, `\eta = \mathrm{id}`, `R = 1`) and `Papers.arxiv_2510_14123.cor_psi_singular_counterexample` (`\phi(r) = \mathbf{1}_{[0, 1]}(r) r^{-1/2}`, `S = [0, 10]`, `\eta = \mathrm{id}`, `\alpha = 1/2`, `R = 1`).
2. **Lemma 4.1 (`LT_hydro_final_v2.tex:1474-1487`, `arXiv:2510.14123v2`)**: The source states `(X, Y) \in C^1([0, \infty); [0, \infty) \times \mathbb{R})`, which admits the identically zero curve `(X, Y) = (0, 0)` satisfying all inequalities in Eq. (4.2) (`LT_hydro_final_v2.tex:1476-1481`) while violating `Y(t) > 0` and `C_1 e^{-c_1 t} \le X(t) + Y(t)`. As the paper's own proof (`LT_hydro_final_v2.tex:1495`) immediately invokes Lemma 3.1, which requires `X(t) > 0` (matching Lemma 4.2), `Papers.arxiv_2510_14123.lem_ODI_1` takes `0 < X t` for all `t \ge 0` and establishes both `0 < Y t` and the sharp two-sided exponential bound, accompanied by the counterexample `Papers.arxiv_2510_14123.lem_ODI_1_counterexample` for `(X, Y) = (0, 0)` with `\lambda = \Lambda = c_1 = c_2 = 1`.
3. **Theorem 1.2 (`LT_hydro_final_v2.tex:420-446`) and Remark 5.2 (`LT_hydro_final_v2.tex:1936-1938`, `arXiv:2510.14123v2`)**: Theorem 1.2 states only the local lower bound `\psi(x) \ge \psi_{\rm m} > 0` on `|x| \le R` for some `R > 0`, whereas Section 1 (`LT_hydro_final_v2.tex:178`) defines `\phi : [0, \infty) \to [0, \infty)` as merely nonnegative and nonincreasing. In the proof of Theorem 1.2 (`LT_hydro_final_v2.tex:2413`), Remark 5.2 asserts that the local `|x| \le R` bounds imply positive bounds on `|x| \le \bar{D}` *"due to the fact that `\psi` is a positive monotone decreasing function of `|x|`"*. For compactly supported nonnegative weights such as `\phi = \mathbf{1}_{[0, 1]}` (`R = 1`, `\psi_{\rm m} = 1`), `2 \le \bar{D}` forces `\phi(\bar{D}) = 0`, so Remark 5.2's local-to-`\bar{D}` extension fails (`Papers.arxiv_2510_14123.rmk_5_2_counterexample`). Accordingly, `Papers.arxiv_2510_14123.thm_1_2_i` and `Papers.arxiv_2510_14123.thm_1_2_ii` take Theorem 1.2's literal local lower bound `\psi_{\rm m} \le \varphi(r)` on `(0, R]` together with the disjunction `(∀ r > 0, 0 < φ r) ∨ coulombDiamBoundEulerian φ (ρ 0) (u 0) ≤ R`, accommodating both positive monotone decreasing kernels per Remark 5.2 (including singular kernels with `\phi(0) = 0`) and compactly supported nonnegative weights whose interaction radius `R` covers the initial-data uniform diameter bound `\bar{D} = coulombDiamBoundEulerian φ (ρ 0) (u 0)` (witnessed by `Papers.arxiv_2510_14123.nonvacuity_eulerAlignment1D_coulomb_compactSupport`).
4. **Classical solution regularity (`LT_hydro_final_v2.tex:172-178, 343-344, 420-421, 478-479, 616-638`)**: In `Papers.arxiv_2510_14123.IsClassicalEulerAlignment1D` and `Papers.arxiv_2510_14123.IsClassicalEulerAlignmentMultiD`, the paper's standing hypothesis of a *"global-in-time classical solution ... with sufficient regularity"* is formalized via `C¹` regularity of `(ρ, u)`, the PDE identities, and `exists_charFlow` (existence of a global `C¹` surjective/bijective characteristic flow `η` satisfying the kinematic and variational ODEs), plus in the non-compactly-supported multi-dimensional setting finite-horizon `L¹` domination bounds (`moment_bound`, `align_bound`, mirrored in `IsLagrangianSolMultiD`) ensuring finite second moments and dominated differentiation under the integral sign on `[0, T]`. For the Coulomb--quadratic potential `W(x) = -|x| + x² / 2`, `coulombQuadDeriv x = x - Real.sign x` adopts the odd totalization `W'(0) = 0`, and `Papers.arxiv_2510_14123.NonVacuity` exhibits concrete smooth compactly supported classical PDE solutions inhabiting all predicates in 1D and every dimension `d ≥ 1`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2510_14123.Defs` | Density measures (`volume.withDensity`), `(\lambda, \Lambda)`-convex and Coulomb--quadratic potentials, radial communication weights (`IsCommWeight`, `IsCommWeight1D`), primitives (`psiPrimitive`, `phiWeightIntegral`), nonlocal forces, macroscopic observables, and classical Eulerian/Lagrangian solution predicates |
| `Papers.arxiv_2510_14123.WassersteinBridge` | Probability/support/compactness API for `densityMeasure`, Wasserstein--`L^p` estimates (Lemma 2.1), and pushforward of the stationary 1D reference profile `\eta_r` to `Uniform[-1, 1]` (Lemma 5.4) |
| `Papers.arxiv_2510_14123.LagrangianBridge1D` | 1D Eulerian-to-Lagrangian correspondence, momentum conservation, linear center-of-mass motion, and differential equations for `\omega`, `\tilde{\eta}`, and `\tilde{\omega}` |
| `Papers.arxiv_2510_14123.LagrangianBridgeMultiD` | Multi-dimensional `(\lambda, \Lambda)`-convexity consequences, Liouville determinant mass-transport bridge (`IsClassicalEulerAlignmentMultiD.exists_lagrangian`), and conservation laws |
| `Papers.arxiv_2510_14123.PrimitiveEstimates` | Analytic properties of `\Psi`, scale-adapted increment bounds (Lemma 2.2), bounded and weakly singular Lipschitz-type bounds (Corollary 2.1 + counterexamples), and averaged Lipschitz control (Lemma 2.3) |
| `Papers.arxiv_2510_14123.ODEBounds` | Quadratic Lyapunov bound `(3.5)`, qualitative 2D ODI decay (Lemma 3.1), uniform bound for shifted repulsive--attractive ODIs (Lemma 3.2), and power-law decay via optimizing `\delta(t)` (Lemma 5.3) |
| `Papers.arxiv_2510_14123.Convex1DODI` | Sharp two-sided exponential ODI decay including the resonant case (Lemma 4.1 + counterexample) and sharp two-sided algebraic ODI decay for weakly singular weights (Lemma 4.2) |
| `Papers.arxiv_2510_14123.SupportDiameter` | Velocity diameter estimate `(3.6)` and uniform-in-time 1D support-diameter bounds / qualitative flocking for `\lambda`-convex and Coulomb--quadratic potentials (Proposition 3.1) |
| `Papers.arxiv_2510_14123.Convex1DMain` | 1D `(\lambda, \Lambda)`-convex quantitative decay in Lagrangian coordinates (Proposition 4.1), Eulerian `W_\infty` / `L^\infty` convergence (Theorem 1.1), and qualitative `\lambda`-convex convergence (Remark 1.2) |
| `Papers.arxiv_2510_14123.Coulomb1DBounded` | Uniform diameter bounds (`coulombDiamBound`, `coulombDiamBoundEulerian`), `L^2` perturbation dissipation identities (Lemma 5.1), and exponential `L^2`-to-`L^\infty` decay for bounded weights (Proposition 5.1(i)) |
| `Papers.arxiv_2510_14123.Coulomb1DSingular` | Weakly singular 1D displacement estimate (Lemma 5.2), algebraic `L^2` decay (Proposition 5.1(ii)), Eulerian convergence to `\rho_\infty(t)` in `W_\infty`/`L^\infty` and `W_2`/`L^2` (Theorem 1.2), and Remark 5.2 counterexample |
| `Papers.arxiv_2510_14123.MultiDConvex` | Multi-dimensional free-energy and cross-term dissipation relations `(6.1)`--`(6.2)` and exponential `L^2` decay for bounded communication weights (Proposition 6.1(i)) |
| `Papers.arxiv_2510_14123.MultiDConvexMain` | Modified Lyapunov functional with `phiWeightIntegral`, algebraic `L^2` decay for singular communication weights `\alpha \in (0, 2)` (Proposition 6.1(ii)), and multi-dimensional Eulerian convergence in `W_2` and `L^2` (Theorem 1.3) |
| `Papers.arxiv_2510_14123.NonVacuity` | Explicit smooth compactly supported classical PDE solutions (1D convex, 1D Coulomb--quadratic for both globally positive and compactly supported `R \ge \bar{D}` weights, and arbitrary-dimension `d \ge 1` multi-D convex) and singular ODI witnesses establishing joint non-vacuity |

## Main Results Correspondence

| Source Item (`LT_hydro_final_v2.tex`) | Lean Declaration(s) (`Papers.arxiv_2510_14123.*`) |
| :--- | :--- |
| Theorem 1.1 (i), (ii) | `thm_1_1_i`, `thm_1_1_ii` |
| Remark 1.2 | `remark_1_2` |
| Theorem 1.2 (i), (ii) & Remark 5.2 | `thm_1_2_i`, `thm_1_2_ii`, `rmk_5_2_counterexample` |
| Theorem 1.3 (i), (ii) | `thm_1_3_i`, `thm_1_3_ii` |
| Lemma 2.1 | `lem_wst_le_eLpNorm`, `lem_wst_lp_bound`, `lem_wst_two_symm`, `lem_wst_dirac_essDiam`, `lem_wst_dirac` |
| Lemma 2.2 | `lem_psi_lower`, `lem_psi_upper` |
| Corollary 2.1 | `cor_psi_bounded_upper`, `cor_psi_singular_upper`, `cor_psi_bounded`, `cor_psi_singular`, `cor_psi_bounded_counterexample`, `cor_psi_singular_counterexample` |
| Lemma 2.3 | `lem_psi_avg_antitone`, `lem_psi_avg`, `lem_psi_avg_of_nonneg_mul` |
| Proposition 3.1 (i), (ii) | `prop_1dlc_0_i`, `prop_1dlc_0_ii` |
| Lemma 3.1 | `lem_1dlc_lyapunov_bound`, `lem_1dlc_basic` |
| Lemma 3.2 | `lem_aux_flock` |
| Proposition 4.1 (i), (ii) | `prop_4_1_i`, `prop_4_1_ii` |
| Lemma 4.1 | `lem_ODI_1`, `lem_ODI_1_counterexample` |
| Lemma 4.2 | `lem_ODI_2` |
| Proposition 5.1 (i), (ii) | `prop_5_1_i`, `prop_5_1_ii` |
| Lemma 5.1 | `lem_aux_energy` |
| Lemma 5.2 | `lem_wsc` |
| Lemma 5.3 | `lem_delt_game_fixed`, `lem_delt_game` |
| Lemma 5.4 | `lem_rin_chr` |
| Proposition 6.1 (i), (ii) | `prop_6_1_i`, `prop_6_1_ii` |
