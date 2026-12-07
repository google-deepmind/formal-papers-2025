# Existence, Uniqueness, and Approximability of Solutions to the Classical Melan Equation in Suspension Bridges

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, analytical kernel representations, maximum principles, monotone iterative convergence theory, physical cable derivation, and suspension-bridge applicability analysis in Jinxiang Wang, *Existence, uniqueness, and approximability of solutions to the classical Melan equation in suspension bridges* (`arXiv:2512.24915v1`, 2025).

## Formalization Notes

**Source**: Jinxiang Wang, *Existence, uniqueness, and approximability of solutions to the classical Melan equation in suspension bridges*, `arXiv:2512.24915v1` (https://arxiv.org/abs/2512.24915, 2025).

Compiled file in the source archive:
`Existence,_uniqueness,_and_approximability_of_solutions_to_the_classical_Melan_equation_in_suspension_bridges.tex`.

During formalization of `arXiv:2512.24915v1`, four statement or calculation discrepancies were identified in the compiled LaTeX source. Each item below cites the exact compiled location, records a genuine-carrier counterexample proved under standard Lean axioms in `namespace Papers.arxiv_2512_24915`, and identifies the corresponding amended theorem(s).

---

### 1. Section 2, Example 2.1 (line 375): Asymmetric Maximizer of `|y(x)|` vs. Midpoint `x = 0.5`

- **Compiled location**: Section 2, Example 2.1, line 375 (following problem `(2.11)` on lines 365–374).
- **Source statement**: For the non-positive analytical solution
  $$y(x) = 5x - 6\,\frac{\sinh x}{\sinh 1} + x^3$$
  of problem `(2.11)` (`M = N = L = 1`, $p(x) = 2.75 - 6\bigl(x + \frac{e-1}{e+1}\bigr)$), line 375 writes
  $$\max_{x \in (0, 1)} \lvert y(x) \rvert = \lvert y(0.5) \rvert = 0.03545665.$$
- **Mathematical analysis**: Although `|y(0.5)| ≈ 0.03545665` matches the midpoint value to eight decimal places (`abs_example21Sol_half_approx`), the load `p(x)` and solution `y(x)` are not symmetric about `x = 1/2`. Differentiating gives
  $$y'(1/2) = \frac{23}{4} - \frac{6\cosh(1/2)}{\sinh 1} < 0,$$
  and in fact $y'(13/25) = y'(0.52) < 0$ as well, while $y(x) < 0$ on `(0, 1)`. Thus `|y(x)| = -y(x)` strictly increases past `x = 1/2` (in particular `|y(1/2)| < |y(13/25)|`). Because `y''(x) = 6(x - \sinh x / \sinh 1) > 0` on `(0, 1)`, `y'` is strictly increasing on `[0, 1]` with `y'(1/2) < 0 < y'(1)`, so `|y|` attains its global maximum on `[0, 1]` at a unique interior point $x_0 \in (1/2, 1)$ (satisfying $x_0 > 13/25 = 0.52$, numerically $x_0 \approx 0.52078$).
- **Counterexample in Lean** (`Papers/arxiv_2512_24915/LessStiffExamples.lean`):
  - `Papers.arxiv_2512_24915.deriv_example21Sol_half_neg`: proves `deriv example21Sol (1 / 2) < 0`.
  - `Papers.arxiv_2512_24915.example21Sol_midpoint_lt_point`: proves `|example21Sol (1 / 2)| < |example21Sol (13 / 25)|`.
  - `Papers.arxiv_2512_24915.example21Sol_midpoint_lt_supNorm`: proves `|example21Sol (1 / 2)| < supNormIcc 1 example21Sol` (so `supNormIcc 1 example21Sol ≠ |example21Sol (1 / 2)|`).
- **Amended theorem in Lean** (`Papers/arxiv_2512_24915/LessStiffExamples.lean`):
  - `Papers.arxiv_2512_24915.example21Sol_existsUnique_maximizer`: proves existence and uniqueness of the maximizer $x_0 \in (1/2, 1)$ (`x₀ ∈ Ioo (1 / 2) 1`) satisfying `deriv example21Sol x₀ = 0` and `supNormIcc 1 example21Sol = |example21Sol x₀|`, alongside `isLessStiffSol_example21Sol`, `eqOn_lessStiffAnalyticSol_example21`, and `abs_example21Sol_half_approx`.

---

### 2. Section 6, Equation `(6.10)` (line 1311): Denominator Factor `8 n` vs. `800 n`

- **Compiled location**: Section 6, lines 1309–1311, equations `(6.9)` and `(6.10)`.
- **Source statement**: After deriving the necessary condition
  $$\frac{800n + \pi^2}{100}\,b \le \frac{80}{L^4} \qquad (6.9)$$
  from `(6.7)`–`(6.8)`, lines 1310–1311 state that its equivalent inequality in terms of `c` is
  $$\frac{800n + \pi^2}{8n}\,c \le \frac{80}{L^5}. \qquad (6.10)$$
- **Mathematical analysis**: By `(6.2)` and `(6.3)`, $c = \frac{q}{H}\,b = \frac{8n}{L}\,b$, so $b = \frac{L}{8n}\,c$. Substituting $b = \frac{L}{8n}\,c$ into `(6.9)` multiplies the denominator `100` by `8n`, giving `800n` rather than `8n`:
  $$\frac{800n + \pi^2}{800n}\,c \le \frac{80}{L^5}$$
  (matching the left-hand factor $c\bigl(\frac{800n + \pi^2}{800n}\bigr)$ already written in `(6.6)` on line 1304 and `(6.12)` on line 1316). With denominator `8n`, the left-hand side is larger by a factor of `100`, which fails even on the paper's admissible shortened Waal River bridge (`example62Bridge`, $L = 100$, $n = 1/9$), where `(6.12)` and `(6.9)` hold.
- **Counterexample in Lean** (`Papers/arxiv_2512_24915/CableDerivation.lean`):
  - `Papers.arxiv_2512_24915.example62Bridge_nec_cond_unscaled_false`: on the admissible bridge `example62Bridge` (satisfying all standing bridge positivity assumptions and `(6.12)` via `example62Bridge_satisfies_sigma_cond`), proves that `(6.9)` holds while the unscaled inequality $\frac{800n + \pi^2}{8n}\,c \le \frac{80}{L^5}$ is false.
- **Amended theorem in Lean** (`Papers/arxiv_2512_24915/CableDerivation.lean`):
  - `Papers.arxiv_2512_24915.SuspensionBridge.nec_cond_paramB_iff_paramC`: proves the exact equivalence between `(6.9)` and the `800 n`-scaled inequality $\frac{800n + \pi^2}{800n}\,c \le \frac{80}{L^5}$ for every `B : SuspensionBridge`.

---

### 3. Section 6, Theorem 6.1 (lines 1316–1318): Omitted Nonnegativity and Nontriviality Hypotheses on the Live Load `p`

- **Compiled location**: Section 6, Theorem 6.1, lines 1316–1318.
- **Source statement**: Theorem 6.1 assumes that the live load `p` satisfies the upper bound `(6.5)` ($p(x) \le B.\mathrm{liveLoadBound}(x)$ a.e. on `(0, L)`), $n \ge 1/15.32$, and condition `(6.12)`, and concludes that $\alpha \equiv 0$ is a lower solution, $\beta(x) = \frac{L}{100}\sin\bigl(\frac{\pi}{L}x\bigr)$ is an upper solution, and `{α_n}` and `{β_n}` converge to the unique positive solution of `(1.4)`, `(1.2)` in `[0, (L/100) sin(π x / L)]`.
- **Mathematical analysis**: Theorem 6.1 is obtained by specializing Theorems 5.1 and 5.2 (where `0 ≤ p` a.e. and `p ≢ 0` are explicitly assumed on lines 1089 and 1140), but its statement omits both lower-side load hypotheses:
  1. For $\alpha \equiv 0$, every differential and nonlocal term of `(4.1)` vanishes identically, so $\alpha \equiv 0$ is a lower solution if and only if $p(x) \ge 0$ a.e. on `(0, L)`. Any negative load $p \equiv -1$ satisfies the positive upper bound `(6.5)` everywhere, yet violates the lower-solution inequality at every interior point and admits no classical Melan solution in the sector `[0, β]`.
  2. When $p = 0$ a.e. on `(0, L)`, both `0 ≤ p` and `(6.5)` hold, and $w \equiv 0$ is the unique classical Melan solution in the sector `[0, β]`, so strict interior positivity $w(x) > 0$ on `(0, L)` additionally requires $p$ not to vanish almost everywhere on `(0, L)`.
- **Counterexamples in Lean** (`Papers/arxiv_2512_24915/BridgeCaseStudies.lean`):
  - `Papers.arxiv_2512_24915.example62Bridge_neg_load_counterexample`: on `example62Bridge` (satisfying `1 / 15.32 ≤ n` and `(6.12)`) with constant load `p = -1` (satisfying `(6.5)` everywhere), proves both `¬ IsLowerSol ... 0` and `¬ ∃ w, IsClassicalMelanSol example62Bridge (fun _ ↦ -1) w ∧ InOrderSector example62Bridge.L 0 (sinUpperSol example62Bridge.deckAmplitude example62Bridge.L) w`.
  - `Papers.arxiv_2512_24915.example62Bridge_zero_load_sol_zero`: on `example62Bridge` with `p = 0` (satisfying `0 ≤ p` and `(6.5)`), proves that `w = 0` is a classical Melan solution in the sector, that every classical Melan solution `v` in the sector satisfies `EqOn v 0 (Icc 0 example62Bridge.L)`, and hence `¬ ∃ w, IsClassicalMelanSol example62Bridge (fun _ ↦ 0) w ∧ InOrderSector ... w ∧ ∀ x ∈ Ioo 0 example62Bridge.L, 0 < w x`.
- **Amended theorems in Lean** (`Papers/arxiv_2512_24915/BridgeApplications.lean`):
  - `Papers.arxiv_2512_24915.theorem_6_1_bridge_unique_nonneg_sol`: adds `0 ≤ p(x)` a.e. on `(0, B.L)` and proves existence, uniqueness in `[0, (B.L / 100) sin(π x / B.L)]`, contraction rate `ρ < 1`, and uniform convergence of `{α_n}`, `{β_n}`, and `{u_n}`.
  - `Papers.arxiv_2512_24915.theorem_6_1_bridge_unique_positive_sol`: adds `0 ≤ p(x)` a.e. and `¬ (p =ᵐ 0)` on `(0, B.L)` and proves strict interior positivity `0 < w(x)` and strict concavity `w''(x) < 0` on `(0, B.L)`.

---

### 4. Section 6, Example 6.3, Equations `(6.30)`–`(6.31)` (lines 1530–1539): Scaling Factor in First Upper Iterate `β₁`

- **Compiled location**: Section 6, Example 6.3, equations `(6.28)`–`(6.31)`, lines 1519–1539.
- **Source statement**: For the Wollmann bridge (`example63Bridge`: $L = 460$, $n = 1/10$, $EI = 5.7 \times 10^7$, $H = 97\,750$, $E_c A_c = 3.6 \times 10^7$, $L_c = 472$) under uniform live load $p(x) \equiv 20$ with $\alpha \equiv 0$ and $\beta(x) = 4.6\sin\bigl(\frac{\pi}{460}x\bigr)$, equations `(6.29)` and `(6.31)` report
  $$\alpha_1(230) = 0.223607249946\,\mathrm{m}, \qquad \beta_1(230) = 0.22435\,\mathrm{m}$$
  (corresponding to a ratio $\beta_1(x)/\alpha_1(x) \approx 1.00333$).
- **Mathematical analysis**: Under any nonzero constant normalized load $p_0 = p / EI$, the exact analytical solution formula `(2.9)` applied to the sinusoidal iterative step `(5.5)` makes $\beta_1(x)$ an exact constant multiple of $\alpha_1(x)$. Specifically, while the sinusoidal modes cancel identically between $-M\beta''(x) = -(a + b\int_0^L \beta)\beta''(x)$ and the nonlinear $-b\bigl(\int_0^L \beta\bigr)\beta''(x)$ term, the shifted constant load term adds $(N - c)\int_0^L \beta(t)\,dt = b\lambda\frac{\pi^2}{L^2} \cdot \frac{2\lambda L}{\pi} = \frac{2 b \lambda^2 \pi}{L}$ to $p_0$, giving
  $$\beta_1(x) = \left(1 + \frac{2 b \lambda^2 \pi}{p_0 L}\right)\alpha_1(x).$$
  For `example63Bridge` ($\lambda = 4.6$, $p = 20$, $b = \frac{q}{H}\frac{E_c A_c}{EI \cdot L_c}$ with $\frac{q}{H} = \frac{8n}{L} = \frac{4}{2300}$), the exact ratio simplifies cleanly independent of $EI$ and $L$:
  $$\frac{\beta_1(x)}{\alpha_1(x)} = 1 + \frac{36}{59}\,\pi \in (2.91,\, 2.92).$$
  With the exact `example63Bridge` parameters, $\alpha_1(230) \approx 0.22284\,\mathrm{m} \in (0.22,\, 0.225)$ (close to `(6.29)`'s $0.22361\,\mathrm{m}$, which evaluates `(2.9)` at `(6.26)`'s rounded $M = 0.0048$) and $\beta_1(230) \approx 0.65000\,\mathrm{m} \in (0.64,\, 0.66)$ (or $\approx 0.6522\,\mathrm{m}$ when scaling `(6.29)`'s rounded $\alpha_1(230)$), exceeding `(6.31)`'s reported $0.22435\,\mathrm{m}$ by more than $0.41\,\mathrm{m}$ (the value $0.22435\,\mathrm{m}$ arises if $c$ is inadvertently substituted in place of $b$ in $(N - c)\int_0^L \beta$, multiplying the increment by $q/H = 4/2300$). Notably, the qualitative conclusions of Example 6.3 and Remark 6.4 (`0 < α₁ < β₁` and mid-span maximization on `(0, 460)`) remain completely valid.
- **Counterexample in Lean** (`Papers/arxiv_2512_24915/BridgeCaseStudies.lean`):
  - `Papers.arxiv_2512_24915.example63_midpoint_values_discrepancy`: proves the rounding-robust bounds `0.22 < example63LowerOne 230`, `example63LowerOne 230 < 0.225`, `0.64 < example63UpperOne 230`, `example63UpperOne 230 < 0.66`, and `0.41 < |example63UpperOne 230 - 0.22435|`.
- **Amended theorems in Lean** (`Papers/arxiv_2512_24915/BridgeCaseStudies.lean`):
  - `Papers.arxiv_2512_24915.example63_upper_lower_ratio_eq`: proves `example63UpperOne x = (1 + 36 / 59 * Real.pi) * example63LowerOne x` for all `x : ℝ`.
  - `Papers.arxiv_2512_24915.example63_upper_lower_ratio_bounds`: proves `291 / 100 * example63LowerOne x < example63UpperOne x ∧ example63UpperOne x < 292 / 100 * example63LowerOne x` for all `x ∈ (0, 460)`.
  - `Papers.arxiv_2512_24915.remark_6_4_example63_first_iterates`: proves `0 < example63LowerOne x < example63UpperOne x`, strict concavity ordering `example63UpperOne''(x) < example63LowerOne''(x) < 0` on `(0, 460)`, and midpoint attainment at `x = 230` on `[0, 460]`.

## Source & Attribution

- **Title**: *Existence, uniqueness, and approximability of solutions to the classical Melan equation in suspension bridges*
- **Author(s)**: Jinxiang Wang
- **Copyright**: Copyright © 2025 Jinxiang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.24915 (`arXiv:2512.24915v1`, `arXiv:2512.24915`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Namespace**: All declarations reside in `namespace Papers.arxiv_2512_24915` and are exported through [`Papers/arxiv_2512_24915.lean`](Papers/arxiv_2512_24915/).
- **Scope & non-theorem boundaries**: All theorems, corollaries, definitions, remarks with mathematical claims, analytical formulas in the benchmark examples (Examples 2.1, 2.2, 5.1, 6.1, 6.2, and 6.3), and the physical derivation of the classical Melan equation in the Appendix (Section 8) are formalized. Raster figure files (`figure1.PNG`, `figure2.jpg`, `figure3.jpg`, `figure4.jpg`) are not included in the arXiv source archive and correspond to illustrative schematics and MATLAB plots of the closed-form iterates already formalized analytically; open prose research questions in Section 7 are informal discussion rather than theorem statements.
- **Statement discrepancies & repairs**: Four statement or calculation discrepancies in `arXiv:2512.24915v1` (the asymmetric maximizer of `|y|` in Example 2.1, the `800 n` vs `8 n` denominator in equation `(6.10)`, omitted load nonnegativity/nontriviality hypotheses in Theorem 6.1, and the proportionality constant of the first upper iterate `β₁` in Example 6.3) are documented with formal counterexamples and amended theorems in `## Formalization Notes`.

## Mathematical Overview

The classical Melan deflection equation for a hinged suspension-bridge deck of main span `L > 0` under dead load `q`, horizontal cable tension `H`, deck flexural rigidity `EI`, and live load `p ∈ L¹[0, L]` is the nonlinear, nonlocal fourth-order boundary value problem
$$EI\,w^{(4)}(x) - \left(H + \frac{E_c A_c}{L_c}\frac{q}{H}\int_0^L w(t)\,dt\right) w''(x) + \frac{q^2}{H^2}\frac{E_c A_c}{L_c}\int_0^L w(t)\,dt = p(x), \quad x \in (0, L),$$
subject to Navier hinged boundary conditions `w(0) = w(L) = w''(0) = w''(L) = 0`. Dividing by `EI` yields the normalized nonlocal problem
$$y^{(4)}(x) - \left(a + b\int_0^L y(t)\,dt\right) y''(x) + c\int_0^L y(t)\,dt = p(x), \quad x \in (0, L).$$

1. **Analytical solution of the "less stiff" linear nonlocal model (Section 2)**: Replacing the nonlinear tension-curvature coupling by `-M y''(x) + N ∫₀^L y(t) dt` (`M > 0`), the local fourth-order operator `(opK M L y)(x) = y^{(4)}(x) - M y''(x)` is inverted via convolution of the second-order Green kernels `G₀` and `G_M` into the local fourth-order Green's function `G(x, s)` (`greenK`, `(2.6)`–`(2.7)`), yielding the exact nonlocal resolvent formula (`lessStiffAnalyticSol`, `(2.9)`)
   $$y(x) = \int_0^L G(x, s)\,p(s)\,ds - \frac{N}{1 + N\zeta(M, L)}\left(\int_0^L \int_0^L G(t, s)\,p(s)\,ds\,dt\right)\int_0^L G_M(x, s)\,ds,$$
   together with Banach–Picard contraction when `|N| ≤ 8M / L³` (`theorem_2_1_lessStiff_existsUnique`) and unconditional existence and uniqueness for all `M, N > 0` (`corollary_2_1_lessStiff_pos`).
2. **Uniform positivity and maximum principles (Section 3)**: Under the hyperbolic threshold `0 ≤ N ≤ (4M / L³) σ(√M L)`, the analytical solution of `(2.1)` preserves sign and exhibits strict interior positivity and concavity for nontrivial nonnegative loads, yielding weak and strict maximum principles for the nonlocal fourth-order operator `(opG M N L y)(x) = y^{(4)}(x) - M y''(x) + N ∫₀^L y` (`theorem_3_1_nonneg`, `opG_maximum_principle_nonneg`, `opG_strict_maximum_principle_pos`).
3. **Monotone iterative method and contraction stability (Section 4)**: Given lower and upper solutions `α, β ∈ W^{4,1}[0, L]` satisfying `α ≤ β` and `β'' ≤ α''` on `[0, L]` with `a + b ∫₀^L β ≤ M` and `c - b inf β'' ≤ N`, the shifted iteration `opG M N L u_{n+1} = melanShiftedF a b c M N L p u_n` (`melanIterOp`) preserves the order-concavity sector `[α, β]`, produces monotone sequences `{α_n}` and `{β_n}` converging uniformly in `C²[0, L]` to minimal and maximal solutions `melanMinSol` and `melanMaxSol` (`theorem_4_1_monotone_iteration`), and—under the uniqueness bound `ρ < 1`—converges geometrically from any initial `u₀ ∈ [α, β]` to the unique sector solution with explicit error estimates and `T`-stability (`theorem_4_2_unique_monotone_iteration`, `corollary_4_1_error_bounds`, `remark_4_4_t_stability`).
4. **Sinusoidal upper solutions and suspension-bridge design (Sections 5, 6, and 8)**: Choosing `α ≡ 0` and `β(x) = λ sin(π x / L)` (with `λ = L / 100` for practical deck-deflection limits and `q / H = 8n / L` from the parabolic dead-load cable) yields explicit admissibility conditions on live loads and bridge parameters (`theorem_5_1_sinusoidal_monotone_iteration`, `theorem_5_2_sinusoidal_uniqueness`, `theorem_6_1_bridge_unique_nonneg_sol`, `theorem_6_1_bridge_unique_positive_sol`), a universal `c < 80 / L⁵` necessary bound across all nonnegative concave upper profiles (`remark_6_3_universal_paramC_lt`), and concrete analyses of the Waal River (`L = 150` m and `L = 100` m) and Wollmann (`L = 460` m) suspension bridges.

## Module Map

| Module | Lines | Mathematical Content |
|:--- | ---: |:--- |
| [`SobolevNavier.lean`](Papers/arxiv_2512_24915/SobolevNavier.lean) | 1,485 | One-dimensional Sobolev spaces `MemW21Icc` (`W^{2,1}[0, L]`) and `MemW41Icc` (`W^{4,1}[0, L]`) bridged to `TauCeti.Wkp`, Navier boundary domains `InDomainD0` and `InDomainDK`, operators `opK0`, `opKM`, `opK`, `opG`, and supremum norms `supNormIcc`. |
| [`GreenSecondOrder.lean`](Papers/arxiv_2512_24915/GreenSecondOrder.lean) | 872 | Second-order Dirichlet Green kernels `green0` (`G₀`) and `greenM` (`G_M`), integral operators `green0Op` and `greenMOp`, boundary/symmetry/positivity bounds, and exact `W^{2,1}` inversion of `-u''` and `-u'' + M u`. |
| [`HyperbolicBounds.lean`](Papers/arxiv_2512_24915/HyperbolicBounds.lean) | 1,034 | Auxiliary hyperbolic functions `melanSigma` (`σ`), `melanZeta` (`ζ`), `melanTheta` (`θ`), `melanXi` (`ξ`), and `melanPhi` (`φ`), Taylor/concavity estimates, strict monotonicity of `t ↦ t² σ(t)`, and sharp bound `t² σ(t) < 20`. |
| [`LessStiffModel.lean`](Papers/arxiv_2512_24915/LessStiffModel.lean) | 792 | Local fourth-order Navier Green kernel `greenK` (`G(x, s)` in `(2.6)`–`(2.7)`), integral operator `greenKOp`, convolution identity `greenKConv_eq_greenK`, positivity, and exact `W^{4,1}` inversion of `opK`. |
| [`LessStiffCore.lean`](Papers/arxiv_2512_24915/LessStiffCore.lean) | 418 | Solution predicate `IsLessStiffSol` for `(2.1)`, closed-form analytical solution `lessStiffAnalyticSol` (`(2.9)`), and unconditional existence and uniqueness whenever `1 + N ζ(M, L) ≠ 0`. |
| [`LessStiffExamples.lean`](Papers/arxiv_2512_24915/LessStiffExamples.lean) | 1,342 | Picard operator `lessStiffPicardOp`, contraction and geometric-series convergence (`theorem_2_1_lessStiff_existsUnique`, `corollary_2_1_lessStiff_pos`), and benchmark problems Example 2.1 (with asymmetric maximizer analysis) and Example 2.2. |
| [`MaximumPrinciple.lean`](Papers/arxiv_2512_24915/MaximumPrinciple.lean) | 883 | Kernel positivity factorization and sign preservation under `(3.2)` (`theorem_3_1_nonneg`, `theorem_3_1_nonpos`), operator maximum principles for `opG` (`opG_maximum_principle_nonneg`, `opG_strict_maximum_principle_pos`), and Remarks 3.1–3.2. |
| [`MonotoneIteration.lean`](Papers/arxiv_2512_24915/MonotoneIteration.lean) | 809 | Normalized Melan BVP `IsMelanNormalizedSol`, lower/upper solutions (`IsLowerSol`, `IsUpperSol`), sector `InOrderSector`, nonlinear/shifted right-hand sides `melanRhsF` and `melanShiftedF`, iterative operator `melanIterOp`, monotone sequences `melanLowerSeq`/`melanUpperSeq`, and Remarks 4.1–4.2. |
| [`SchauderExistence.lean`](Papers/arxiv_2512_24915/SchauderExistence.lean) | 1,068 | `C²`-continuity and compact-embedding compactness of `melanIterOp` on `InOrderSector` and Schauder fixed-point existence `exists_sol_inOrderSector_schauder`. |
| [`ExtremalSolutions.lean`](Papers/arxiv_2512_24915/ExtremalSolutions.lean) | 724 | Minimal and maximal sector solutions `melanMinSol` and `melanMaxSol`, `W^{4,1}` limit regularity via `lessStiffAnalyticSol`, and `theorem_4_1_monotone_iteration`. |
| [`ContractionStability.lean`](Papers/arxiv_2512_24915/ContractionStability.lean) | 1,487 | Contraction factor `melanContractionRho`, global sector `C²` Lipschitz bound, unique convergence (`theorem_4_2_unique_monotone_iteration`), Remarks 4.3–4.5 (`T`-stability and perturbed-interval stability), and Corollary 4.1 error bounds. |
| [`SinusoidalUpperSol.lean`](Papers/arxiv_2512_24915/SinusoidalUpperSol.lean) | 598 | Sinusoidal upper profile `sinUpperSol`, quartic polynomial upper profile `polyUpperSol`, Remark 5.2 explicit recurrence, constant-load closed-form first iterates `α₁, β₁`, and Example 5.1 admissibility checks. |
| [`SinusoidalApplication.lean`](Papers/arxiv_2512_24915/SinusoidalApplication.lean) | 653 | Extremal equality `theorem_4_2_extremal_eq`, strict interior positivity `remark_5_1_strict_positivity`, sinusoidal existence/uniqueness (`theorem_5_1_sinusoidal_monotone_iteration`, `theorem_5_2_sinusoidal_uniqueness`), and Example 5.1 convergence. |
| [`CableDerivation.lean`](Papers/arxiv_2512_24915/CableDerivation.lean) | 1,330 | Appendix cable mechanics (`deadLoadCable`, `cableArcLength_deadLoadCable`, `hasDerivAt_cableElongation`, `shallow_cable_ibp`, `vonKarmanTension`), `SuspensionBridge` structure, `(6.2)`–`(6.13)` parameter equivalences, `IsClassicalMelanSol`, and `example61Bridge`–`example63Bridge`. |
| [`BridgeCaseStudies.lean`](Papers/arxiv_2512_24915/BridgeCaseStudies.lean) | 775 | Dimensional/normalized equivalence `isClassicalMelanSol_iff_isMelanNormalizedSol`, Remark 6.1 sag-span bound, `(6.12)` monotonicity, Theorem 6.1 load counterexamples, and closed-form first iterates and midpoint bounds for Examples 6.2 and 6.3 / Remark 6.4. |
| [`BridgeApplications.lean`](Papers/arxiv_2512_24915/BridgeApplications.lean) | 706 | Amended Theorem 6.1 (`theorem_6_1_bridge_unique_nonneg_sol`, `theorem_6_1_bridge_unique_positive_sol`), Remarks 6.1–6.2 convergence, hyperbolic upper profiles (`sinhUpperSol`, `cubicSinhUpperSol`), universal concave bound `remark_6_3_universal_paramC_lt`, and Example 6.2 convergence. |

## Selected Main Theorems

| Paper Item | Lean Declaration (`namespace Papers.arxiv_2512_24915`) |
|:--- |:--- |
| Theorem 2.1 | `theorem_2_1_lessStiff_existsUnique` |
| Corollary 2.1 | `corollary_2_1_lessStiff_pos` |
| Theorem 3.1 (i), (ii) | `theorem_3_1_nonneg`, `theorem_3_1_nonpos`, `lessStiffAnalyticSol_strict_pos_of_nonneg` |
| Operator `G` Maximum Principle | `opG_maximum_principle_nonneg`, `opG_strict_maximum_principle_pos` |
| Theorem 4.1 | `theorem_4_1_monotone_iteration` |
| Theorem 4.2 | `theorem_4_2_unique_monotone_iteration`, `theorem_4_2_extremal_eq` |
| Corollary 4.1 & Remarks 4.3–4.5 | `corollary_4_1_error_bounds`, `remark_4_3_upper_lower_dist`, `remark_4_4_t_stability`, `remark_4_5_perturbed_interval_stability` |
| Theorem 5.1 & Remark 5.1 | `theorem_5_1_sinusoidal_monotone_iteration`, `remark_5_1_strict_positivity` |
| Theorem 5.2 & Example 5.1 | `theorem_5_2_sinusoidal_uniqueness`, `example_5_1_monotone_convergence`, `example_5_1_first_second_iterates` |
| Theorem 6.1 (repaired) | `theorem_6_1_bridge_unique_nonneg_sol`, `theorem_6_1_bridge_unique_positive_sol` |
| Remarks 6.1, 6.2, 6.3, 6.4 | `remark_6_1_practical_bridge_convergence`, `remark_6_2_paramB_bridge_convergence`, `remark_6_3_universal_paramC_lt`, `remark_6_4_example63_first_iterates` |
| Examples 6.1, 6.2, 6.3 | `example61Bridge_no_concave_upperSol_sigma`, `example_6_2_any_admissible_load_convergence`, `example_6_2_load200_convergence`, `example63Bridge_no_concave_upperSol_sigma` |
| Appendix `(8.1)`–`(8.11)` | `deadLoadCable_equilibrium`, `cableArcLength_deadLoadCable`, `melan_equilibrium_elimination`, `hasDerivAt_cableElongation`, `shallow_cable_ibp`, `melan_classical_substitution` |
