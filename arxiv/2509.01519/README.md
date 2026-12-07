# Weak Irreducibility of Stochastic Delay Differential Equations Driven by Pure Jump Noise

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Hao Yang and Jian Wang, *Weak irreducibility of stochastic delay differential equation driven by pure jump noise*, [`arXiv:2509.01519`](https://arxiv.org/abs/2509.01519) (`arXiv:2509.01519v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three statement discrepancies and formalization notes encountered when translating Hao Yang and Jian Wang, *Weak irreducibility of stochastic delay differential equation driven by pure jump noise*, [`arXiv:2509.01519`](https://arxiv.org/abs/2509.01519) (`arXiv:2509.01519v1`, `8-31.tex`, CC BY 4.0), into Lean 4, together with the formalized statements and counterexamples establishing each refinement.

---

### 1. Degenerate Large-Jump Intensity in Equation `(2.6)` (`8-31.tex:621–623`)

#### Source statement
In Section 2 (`8-31.tex:621–623`, Equation `(2.6)`), for any fixed $\tilde{\epsilon} > 0$, the first large-jump time
$$\tau^1_{\tilde{\epsilon}} = \inf \Big\{ t \ge 0 : \int_0^t \int_{\|z\| > \tilde{\epsilon}} N(dz, ds) \ge 1 \Big\}$$
is stated to satisfy both
$$\mathbb{P}(\tau^1_{\tilde{\epsilon}} > s) = \exp\!\big(-s\,\nu(\{z : \|z\| > \tilde{\epsilon}\})\big) \quad (s \ge 0) \qquad\text{and}\qquad \mathbb{P}(0 < \tau^1_{\tilde{\epsilon}} < \infty) = 1.$$

#### Note
The second identity $\mathbb{P}(0 < \tau^1_{\tilde{\epsilon}} < \infty) = 1$ requires $\nu(\{z : \|z\| > \tilde{\epsilon}\}) > 0$. Because Section 2 allows general (possibly degenerate or bounded-jump) symmetric Lévy intensity measures $\nu$, if $\nu$ is supported inside $\{z : \|z\| \le \tilde{\epsilon}\}$ (for example, $\nu = 0$ or a jump measure with jump sizes bounded by $\tilde{\epsilon}$), then the restricted Poisson point process on $\{z : \|z\| > \tilde{\epsilon}\} \times [0, \infty)$ has zero intensity, so $\tau^1_{\tilde{\epsilon}} = \infty$ almost surely and $\mathbb{P}(0 < \tau^1_{\tilde{\epsilon}} < \infty) = 0 \ne 1$. Theorem 2.1 itself uses only the first identity $\mathbb{P}(\tau^1_{\tilde{\epsilon}} > T) = \exp(-T\,\nu(\{z : \|z\| > \tilde{\epsilon}\})) > 0$, which holds unconditionally even when $\nu(\{z : \|z\| > \tilde{\epsilon}\}) = 0$.

#### Formalized resolution and counterexample
- `Papers.arxiv_2509_01519.measureReal_firstLargeJumpTime_gt` (`WeakIrreducibility.lean`) formalizes $\mathbb{P}(\tau^1_\epsilon > s) = \exp(-\nu(\{z : \|z\| > \epsilon\})\,s)$ unconditionally for every Lévy measure $\nu$ and $\epsilon > 0$.
- `Papers.arxiv_2509_01519.measureReal_firstLargeJumpTime_pos_lt_top_iff` (`WeakIrreducibility.lean`) establishes the exact equivalence
  $$\mathbb{P}(0 < \tau^1_\epsilon < \infty) = 1 \iff \nu(\{z : \|z\| > \epsilon\}) > 0.$$
- `Papers.arxiv_2509_01519.measureReal_firstLargeJumpTime_pos_lt_top_eq_zero_of_measure_zero` (`WeakIrreducibility.lean`) proves that whenever $\nu(\{z : \|z\| > \epsilon\}) = 0$, $\mathbb{P}(0 < \tau^1_\epsilon < \infty) = 0$.

---

### 2. Equilibrium Condition $f(0) = 0$ in Proposition 3.1 (`8-31.tex:686–688`) and Offset $c = 1$ in Equation `(3.13)` (`8-31.tex:965–967`)

#### Source statement
1. **Proposition 3.1** (`8-31.tex:686–688`): Assumes `(H1)`, `(H2)`, symmetry of $\nu$, $\bar\lambda_2 - 2r - \bar\lambda_1 \mu_2^{(2r)} \ge 0$, and $\bar K_2 - \bar K_1 \mu_1^{(2r)} \ge 0$, and concludes that the solution $\{x^\xi\}_{\xi \in D_r}$ of `(2.1)` is weakly irreducible to $0 \in D_r$ by verifying Assumption 2.1 (`(A1-1)` and `(A1-2)`). In the proof (`8-31.tex:718–720`), the bound on $\|X^\xi_t\|_r$ is written as
   $$\|X^\xi_t\|_r \le e^{-rt} \sup_{0 \le s \le t} |X(s)| + e^{-rt} \|\xi\|_r$$
   (omitting the factor $e^{rs}$ inside the supremum), and $\sup_{0 \le t < \infty} |X(t)| \le C$ is used to deduce $\lim_{t \to \infty} \|X^\xi_t\|_r = 0$.
2. **Section 3 Example** (`8-31.tex:965–967`, Equation `(3.13)`): Considers the scalar distributed-delay equation
   $$dx(t) = \Big[1 - 2x(t) - 2x^3(t) + \int_{-\infty}^0 x^2(t+\theta)\,d\mu_1(\theta)\Big]\,dt + dL(t)$$
   and applies Proposition 3.1 to deduce weak irreducibility to $0 \in D_r$ when $3 - 2r \ge 0$, $2 - \mu_1^{(2r)} \ge 0$, and $\mu_1 \in M_{4r}$.

#### Note
When $f(0) \ne 0$, the deterministic delay equation $dX(t) = f(X_t)\,dt$ need not have $0 \in D_r$ as an equilibrium, so $\sup_{t \ge 0} |X(t)| \le C$ does not imply $\lim_{t \to \infty} \|X^\xi_t\|_r = 0$ (condition `(A1-1)`). Specifically, in Equation `(3.13)` with constant offset $c = 1$, $r = 1$, and $\mu_1 = \delta_0$, all standing assumptions `(H1)`, `(H2)`, $3 - 2r \ge 0$, $2 - \mu_1^{(2r)} \ge 0$, and $\mu_1 \in M_{4r}$ hold, yet the polynomial $p(x) = 1 - 2x - 2x^3 + x^2$ satisfies $p(0) = 1 > 0$ and $p(1) = -2 < 0$, hence has a root $x_{\mathrm{eq}} \in (0, 1)$. Starting from the constant initial path $\xi_{\mathrm{eq}}(\theta) \equiv x_{\mathrm{eq}}$, we have $f(\xi_{\mathrm{eq}}) = 0$ and $X^{\xi_{\mathrm{eq}}}_t = \xi_{\mathrm{eq}}$ for all $t \ge 0$, so $\|X^{\xi_{\mathrm{eq}}}_t\|_1 = x_{\mathrm{eq}} > 0$ does not converge to $0$ (and when $L \equiv 0$, $R_\lambda(\xi_{\mathrm{eq}}, B(0, x_{\mathrm{eq}}/2)) = 0$). Adding the equilibrium hypothesis $f(0) = 0$ restores `(A1-1)` and Proposition 3.1 in full generality.

#### Formalized resolution and counterexample
- `Papers.arxiv_2509_01519.detSolution_tendsto_zero` (`GlobalWellPosedness.lean`) and `Papers.arxiv_2509_01519.weakIrreducibility_to_zero_of_weakDissipative` (`Applications.lean`) formalize global asymptotic stability `(A1-1)` and Proposition 3.1 with the explicit equilibrium hypothesis `hf0 : f 0 = 0`.
- `Papers.arxiv_2509_01519.exampleDrift` (`Applications.lean`) parameterizes Equation `(3.13)` by the constant offset $c \in \mathbb{R}$.
- `Papers.arxiv_2509_01519.example_weakIrreducibility_to_zero` (`Applications.lean`) proves weak irreducibility to $0 \in D_r$ for $c = 0$ under $0 < r \le 3/2$, $\mu_1 \in M_{4r}$, and $\mu_1^{(2r)} \le 2$, and `Papers.arxiv_2509_01519.nonvacuity_proposition31` instantiates all hypotheses on a nonzero symmetric pure-jump Lévy intensity $\nu = \delta_{e_1} + \delta_{-e_1}$.
- `Papers.arxiv_2509_01519.example_nonzero_offset_stationary_point` (`Applications.lean`) constructs the explicit stationary equilibrium $\xi_{\mathrm{eq}} \in D_1$ with $\|\xi_{\mathrm{eq}}\|_1 > 0$ for $c = 1$, $r = 1$, and $\mu_1 = \delta_0$, proving that $X^{\xi_{\mathrm{eq}}}_t = \xi_{\mathrm{eq}}$ for all $t \ge 0$ and $\lim_{t \to \infty} \|X^{\xi_{\mathrm{eq}}}_t\|_1 \ne 0$.

---

### 3. Non-Separability of $D_r$, Cylindrical Measurability of $f$, and Outer-Probability Resolvent (`8-31.tex:512, 556, 571`)

#### Source statement
In Section 1 (`8-31.tex:511–514`), weak irreducibility to $\xi_0$ requires
$$R_\lambda(\xi, U) := \lambda \int_0^\infty e^{-\lambda t} \mathbb{P}(X^\xi(t) \in U)\,dt > 0$$
for all $\xi \in D_r$ and all neighborhoods $U$ of $\xi_0$. In Section 2 (`8-31.tex:553–571`), $D_r$ is equipped with the uniform weighted norm $\|\varphi\|_r = \sup_{-\infty < \theta \le 0} e^{r\theta}|\varphi(\theta)|$ and $\sigma$-algebra $\mathcal{B}(D_r)$, and the drift $f : D_r \to \mathbb{R}^n$ is assumed Borel measurable.

#### Formalization note
Under the uniform weighted norm $\|\cdot\|_r$ (rather than a Skorokhod $J_1$-type topology), the càdlàg space $D_r$ is **not** separable: the continuum family of step indicators $\theta \mapsto \mathbf{1}_{[-1, a)}(\theta) e_0$ ($a \in (-1, 0)$) has pairwise distance $\ge e^{-r}$ (`8-31.tex:519` contrasts this with Polish spaces). This non-separability has two measure-theoretic consequences on $D_r$:
1. **Cylindrical versus uniform-norm Borel $\sigma$-algebra for $f$**: The cylindrical $\sigma$-algebra $\mathcal{E}(D_r)$ generated by all coordinate evaluations $\varphi \mapsto \varphi(\theta)$ (`cylindricalMeasurableSpace n r`) is strictly coarser than the uniform-norm Borel $\sigma$-algebra $\mathcal{B}_{\|\cdot\|_r}(D_r)$. Moreover, for discontinuous initial histories such as $\xi(\theta) = \mathbf{1}_{[-1, -1/2)}(\theta) e_0$, the orbit $s \mapsto \xi_s \in D_r$ is discrete in $\|\cdot\|_r$ on $(0, 1/2)$ ($\|\xi_s - \xi_t\|_r \ge e^{-r}$ for $s \ne t$), so there exists a bounded $\mathcal{B}_{\|\cdot\|_r}(D_r)$-measurable drift $f : D_r \to \mathbb{R}^n$ with $f(0) = 0$ whose segment evaluation $s \mapsto f(\xi_s)$ equals the indicator of a Vitali non-measurable set on $(0, 1/2)$ and is not Lebesgue measurable. Equipping $D_r$ with the cylindrical $\sigma$-algebra $\mathcal{E}(D_r)$ guarantees that $(s, \omega) \mapsto x^\xi_s(\omega)$ is jointly measurable and $s \mapsto f(x^\xi_s(\omega))$ is Lebesgue measurable, while containing every point-evaluation and distributed-delay integral drift studied in Section 3.
2. **Outer-probability Lebesgue integral for $R_\lambda(\xi, U)$**: Because $\mathcal{E}(D_r) \subsetneq \mathcal{B}_{\|\cdot\|_r}(D_r)$ and discontinuous trajectories visit uncountable discrete subsets of $D_r$, an arbitrary $\|\cdot\|_r$-open neighborhood $U$ of $0 \in D_r$ need not belong to $\mathcal{E}(D_r)$, and the function $t \mapsto \mathbb{P}(x^\xi_t \in U)$ need not be Lebesgue measurable (so a naive Bochner integral $\int_0^\infty e^{-\lambda t} \mathbb{P}(x^\xi_t \in U)\,dt$ would evaluate to $0$ by non-integrability convention even when $x^\xi_t \in B(0, \kappa) \subseteq U$ with positive probability on a non-null time interval). Defining `resolvent` via the Lebesgue integral (`lintegral`) of outer probabilities
   $$R_\lambda(\xi, U) := \lambda \left(\int_{[0,\infty)} e^{-\lambda t}\, P^*\big(\{\omega \mid X^\xi(t, \omega) \in U\}\big)\,dt\right)_{\!\mathbb{R}}$$
   agrees identically with the Bochner integral on all cylindrically measurable sets $U \in \mathcal{E}(D_r)$ (including every closed and open ball $B(0, \kappa)$, which is a countable intersection over rational $\theta \in \mathbb{Q} \cap (-\infty, 0]$ by right-continuity), is monotone under $U \subseteq V$, and yields genuine weak irreducibility over **all** open neighborhoods (and all $U \in \mathcal{N}(0)$) in Theorem 2.1 and Proposition 3.1.

#### Formalized resolution and witnesses
- `Papers.arxiv_2509_01519.not_separableSpace_expCadlagPath`, `Papers.arxiv_2509_01519.exists_open_not_measurableSet_cylindrical`, and `Papers.arxiv_2509_01519.cylindricalMeasurableSpace_lt_borel` (`Applications.lean`) prove non-separability of $D_r$ and strict inclusion $\mathcal{E}(D_r) \subsetneq \mathcal{B}_{\|\cdot\|_r}(D_r)$ for all $n \ge 1$ and $r > 0$.
- `Papers.arxiv_2509_01519.exists_borel_drift_not_aestronglyMeasurable_segment` (`Applications.lean`) constructs a bounded uniform-norm Borel measurable drift $f : D_r \to \mathbb{R}^n$ with $f(0) = 0$ and an initial path $\xi \in D_r$ such that $s \mapsto f(\xi_s)$ fails `AEStronglyMeasurable` with respect to Lebesgue measure on $[0, \infty)$.
- `Papers.arxiv_2509_01519.resolvent`, `Papers.arxiv_2509_01519.resolvent_mono`, `Papers.arxiv_2509_01519.resolvent_eq_bochner_of_cylindrical`, and `Papers.arxiv_2509_01519.isWeaklyIrreducibleTo_iff_mem_nhds` (`WeakIrreducibility.lean`) establish monotonicity, agreement with the Bochner integral on $\mathcal{E}(D_r)$, and equivalence between open-neighborhood and filter-neighborhood formulations of `IsWeaklyIrreducibleTo`, from which `Papers.arxiv_2509_01519.weakIrreducibility_to_zero` (Theorem 2.1) and `Papers.arxiv_2509_01519.weakIrreducibility_to_zero_of_weakDissipative` (Proposition 3.1) conclude `IsWeaklyIrreducibleTo` directly.
- `Papers.arxiv_2509_01519.exists_open_nhds_zero_bochner_resolvent_eq_zero` (`Applications.lean`) exhibits an explicit open neighborhood $U_0$ of $0 \in D_1$ and initial path $\xi \in D_1$ for `exampleDrift 0 δ_0` where $R_1(\xi, U_0) > 0$, while the naive Bochner integral $\int_0^\infty e^{-t}\,\mathbb{P}(x^\xi_t \in U_0)\,dt$ vanishes.

## Source & Attribution

- **Title**: *Weak irreducibility of stochastic delay differential equation driven by pure jump noise*
- **Author(s)**: Hao Yang, Jian Wang
- **Copyright**: Copyright © 2025 Hao Yang, Jian Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.01519 (`arXiv:2509.01519v1`); arXiv math.PR (2025-09-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`8-31.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- [`Papers/arxiv-2509.01519.lean`](Papers/arxiv_2509_01519/): root module re-exporting all 12 submodules.
- [`Papers/arxiv-2509.01519/PhaseSpace.lean`](Papers/arxiv_2509_01519/PhaseSpace.lean): exponentially weighted càdlàg phase space $D_r$ (`ExpCadlagPath`), Banach space structure, cylindrical $\sigma$-algebra (`cylindricalMeasurableSpace`, `measurable_cylindrical_iff`), path splicing (`splicePath`) and history segments (`segment`), exponential moment classes $M_\kappa$ (`HasExpMoment`, `expMoment`), and Tonelli–Fubini delay integral bounds (`integral_exp_mul_delay_H_le`, `integral_exp_mul_delay_sq_le`).
- [`Papers/arxiv-2509.01519/JumpNoise.lean`](Papers/arxiv_2509_01519/JumpNoise.lean): Lévy intensity measures (`IsLevyMeasure`), symmetry `(A0)` (`IsSymmetricMeasure`), Poisson random measure construction of finite-activity jump integrals (`finJumpSum`), compensated small-jump processes $L^{\delta,\epsilon}(t)$ (`truncSmallJumpLevy`), and Doob's $L^2$ maximal tail inequality (`measure_exists_truncSmallJumpLevy_gt_le`).
- [`Papers/arxiv-2509.01519/LevyDecomposition.lean`](Papers/arxiv_2509_01519/LevyDecomposition.lean): uniform-on-compacts convergence $L^{\delta,\epsilon} \to L^\epsilon$ as $\delta \downarrow 0$ (`smallJumpLevy`) and the Lévy–Itô decomposition $L(t) = L^\epsilon(t) + \sum_{s \le t} \Delta L(s)\mathbf{1}_{\{\|\Delta L(s)\| > \epsilon\}}$ (`levyProcess`, `levyProcess_ae_eq_split`).
- [`Papers/arxiv-2509.01519/WeakIrreducibility.lean`](Papers/arxiv_2509_01519/WeakIrreducibility.lean): first large-jump time $\tau^1_\epsilon$ (`firstLargeJumpTime`), exponential tail law (`measureReal_firstLargeJumpTime_gt`), sharp characterization of $\mathbb{P}(0 < \tau^1_\epsilon < \infty) = 1$ (`measureReal_firstLargeJumpTime_pos_lt_top_iff`), independence from `smallJumpSigma`, Lebesgue outer-probability resolvent $R_\lambda(\xi, U)$ (`resolvent`, `resolvent_mono`, `resolvent_eq_bochner_of_cylindrical`), weak irreducibility over open neighborhoods and neighborhood filters (`IsWeaklyIrreducibleTo`, `isWeaklyIrreducibleTo_iff_mem_nhds`), `IsForcedDelaySol`-grounded Assumption 2.1 (`AssumptionA`, `AssumptionA.eq_before_firstLargeJumpTime`), and **Theorem 2.1** (`weakIrreducibility_to_zero`, `weakIrreducibility_to_zero_ball`).
- [`Papers/arxiv-2509.01519/WellPosedness.lean`](Papers/arxiv_2509_01519/WellPosedness.lean): local Lipschitz condition `(H1)` (`IsLocalLipschitzDrift`), weak dissipativity condition `(H2)` (`WeakDissipativeData`), stability balance conditions (`WeakDissipativeData.IsStable`), weighted radial retraction `pathRetract` on $D_r$, and pathwise uniqueness on compact intervals.
- [`Papers/arxiv-2509.01519/PathwiseSolutions.lean`](Papers/arxiv_2509_01519/PathwiseSolutions.lean): additive-noise càdlàg integral equations (`IsForcedDelaySol`) and global Lipschitz bounds for the truncated drift `truncDrift`.
- [`Papers/arxiv-2509.01519/LipschitzExistence.lean`](Papers/arxiv_2509_01519/LipschitzExistence.lean): Banach fixed-point existence and uniqueness of global càdlàg solutions for globally Lipschitz drifts (`exists_forcedDelaySol_of_lipschitz`).
- [`Papers/arxiv-2509.01519/GlobalDissipative.lean`](Papers/arxiv_2509_01519/GlobalDissipative.lean): chain-rule energy identity (`exp_mul_norm_sq_eq_integral`) and a priori segment radius bounds under `(H2)` (`apriori_forcedDelaySol_le`, `energy_forcedDelaySol_le`).
- [`Papers/arxiv-2509.01519/GlobalWellPosedness.lean`](Papers/arxiv_2509_01519/GlobalWellPosedness.lean): global well-posedness under `(H1)`, `(H2)`, and `hd.IsStable` (`exists_unique_forcedDelaySol_of_weakDissipative`), global solutions `detSolution`, `smallJumpSolution`, and `fullSolution`, and global asymptotic stability `(A1-1)` (`detSolution_tendsto_zero`, requiring $f(0) = 0$).
- [`Papers/arxiv-2509.01519/SolutionMeasurability.lean`](Papers/arxiv_2509_01519/SolutionMeasurability.lean): Picard-iteration measurability of `forcedDelaySol` (`measurable_forcedDelaySol_of_weakDissipative`), small-jump adaptation (`adapted_smallJumpSolution`), and joint product measurability (`measurable_fullSolution`).
- [`Papers/arxiv-2509.01519/DissipativeStability.lean`](Papers/arxiv_2509_01519/DissipativeStability.lean): Doob's $L^2$ maximal tail inequality for $L^\epsilon(t)$ (`measure_exists_smallJumpLevy_gt_le`), Gronwall stability under small forcing (`norm_forcedDelaySol_sub_le_of_bdd`), Condition `(A1-2)` (`smallJumpSolution_tendstoInMeasure`), and pathwise agreement before $\tau^1_\epsilon$ (`fullSolution_eq_smallJumpSolution_before_firstLargeJumpTime`).
- [`Papers/arxiv-2509.01519/Applications.lean`](Papers/arxiv_2509_01519/Applications.lean): verification of `AssumptionA` (`assumptionA_of_weakDissipative`), **Proposition 3.1** (`weakIrreducibility_to_zero_of_weakDissipative`, `weakIrreducibility_to_zero_ball_of_weakDissipative`), Section 3 nonlinear distributed-delay cubic example (`exampleDrift`, `measurable_exampleDrift`, `isLocalLipschitz_exampleDrift`, `weakDissipativeData_exampleDrift`, `example_weakIrreducibility_to_zero` for $c = 0$, and stationary equilibrium counterexample `example_nonzero_offset_stationary_point` for $c = 1$), non-separability and cylindrical-vs-Borel measurability witnesses (`not_separableSpace_expCadlagPath`, `exists_open_not_measurableSet_cylindrical`, `cylindricalMeasurableSpace_lt_borel`, `exists_borel_drift_not_aestronglyMeasurable_segment`, `exists_open_nhds_zero_bochner_resolvent_eq_zero`), and nonzero pure-jump non-vacuity witness (`nonvacuity_proposition31`).

## Source Notes

See `## Formalization Notes` for three statement discrepancies and formalization notes documented with explicit Lean counterexamples and sharp characterizations:
1. Degenerate large-jump intensity $\nu(\{z : \|z\| > \epsilon\}) = 0$ in Equation `(2.6)` (`measureReal_firstLargeJumpTime_pos_lt_top_iff`, `measureReal_firstLargeJumpTime_pos_lt_top_eq_zero_of_measure_zero`).
2. Equilibrium condition $f(0) = 0$ in Proposition 3.1 and constant offset $c = 1$ in the Section 3 Example (Equation `(3.13)`) (`example_nonzero_offset_stationary_point`, `example_weakIrreducibility_to_zero`).
3. Non-separability of $D_r$ under the uniform weighted norm $\|\cdot\|_r$, cylindrical versus uniform-norm Borel measurability of $f : D_r \to \mathbb{R}^n$, and outer-probability Lebesgue integration in the resolvent $R_\lambda(\xi, U)$ (`not_separableSpace_expCadlagPath`, `cylindricalMeasurableSpace_lt_borel`, `exists_borel_drift_not_aestronglyMeasurable_segment`, `exists_open_nhds_zero_bochner_resolvent_eq_zero`).
