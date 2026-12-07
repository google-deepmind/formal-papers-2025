# Opinion Dynamics for an Increasing Population of Agents (`arXiv:2505.19791v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`module` system) of Ioannis Markou, *"Opinion dynamics for an increasing population of agents. A symmetric continuous agent model"* (`arXiv:2505.19791v1`, 2025-05-26).

All declarations in `Papers/arxiv_2505_19791/` live inside `namespace Papers.arxiv_2505_19791`, are re-exported by [`Papers/arxiv_2505_19791.lean`](Papers/arxiv_2505_19791/), and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Opinion dynamics for an increasing population of agents. A symmetric continuous agent model*
- **Author(s)**: Ioannis Markou
- **Copyright**: Copyright © 2025 Ioannis Markou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.19791v1 (`arXiv:2505.19791v1`, 2025-05-26); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Canonical Carriers

Every compiled definition, proposition, lemma, theorem, and corollary from `arXiv:2505.19791v1` is formalized on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **State & Agent Spaces**: opinions evolve in `EuclideanSpace ℝ (Fin d)`; population profiles satisfy `HasPopulationGrowth b N` ($\dot{N}_t = b(t, N_t) N_t$) on `Ici (0 : ℝ)`.
- **Microscopic Consensus Model**: nonautonomous expanding-domain ODE / integral formulation via `ODE.nonautonomousFlow` (`PaperLib`), `IsMildConsensusSolution`, and `IsClassicalConsensusSolution` on `D_T = consensusDomain N T`.
- **Macroscopic (Kinetic) Model**: empirical measures `microEmpiricalMeasure` and kinetic weak solutions `IsKineticConsensusWeakSolution` in `TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))` via Kantorovich–Rubinstein duality (`TauCeti`), `MeasureTheory.diracWassersteinSpace`, and continuity equations with source `MeasureTheory.IsContinuityEquationWithSource` (`PaperLib.MeasureTheory.OptimalTransport.SymmetricEmpirical` and `ContinuityEquationSource`).

## Module Map

| Module | Paper Coverage |
| --- | --- |
| [`Papers.arxiv_2505_19791`](Papers/arxiv_2505_19791/) | Root barrel exporting all 18 submodules |
| [`Defs.lean`](Papers/arxiv_2505_19791/Defs.lean) | Definitions 1–2 (`HasPopulationGrowth`, communication weights `ψ` & `IsStrictlyUnitSupportedCommWeight`, microscopic & kinetic weak solutions, moments, variance, dissipation, `(C1)`/`(C1')`) |
| [`PopulationGrowth.lean`](Papers/arxiv_2505_19791/PopulationGrowth.lean) | Population growth monotonicity/integrability (Equation (1), `Remarks 1–2`), `(C1')` averaging (`Lemma 3`), `Examples 1–4`, Errata #1, #5 & #7 |
| [`MicroWellPosedness.lean`](Papers/arxiv_2505_19791/MicroWellPosedness.lean) | `Lemma 1` (a priori bound), `Theorem 1` (classical–mild equivalence, global existence & uniqueness), Erratum #5 counterexamples + `d = 2` witness |
| [`MicroMoments.lean`](Papers/arxiv_2505_19791/MicroMoments.lean) | `Lemma 2` (moving-domain differentiation), `Proposition 1` (moment ODEs & symmetry), `Proposition 2` (microscopic variance & boundary-variance ODEs) |
| [`MicroMomentsBalance.lean`](Papers/arxiv_2505_19791/MicroMomentsBalance.lean) | Fubini integration-by-parts, population pushforward along nondecreasing `N`, moving-domain integral balance laws for measurable `X` |
| [`MicroVarianceBalance.lean`](Papers/arxiv_2505_19791/MicroVarianceBalance.lean) | `Corollary 1` (`m₁` asymptotics), measurable dissipation integrability, and `microMomentTwo` / `microVariance` integral balance laws |
| [`MicroClusterConvergence.lean`](Papers/arxiv_2505_19791/MicroClusterConvergence.lean) | `Proposition 3` (`L¹` dissipation integrability), `Proposition 4`, `Corollary 2`, and `Theorem 2(i)` finite-growth clustering (`N_∞ < ∞`) |
| [`MicroConvergence.lean`](Papers/arxiv_2505_19791/MicroConvergence.lean) | `Proposition 5` (`(C1)` variance decay & constant-`X_c` exponential rate), `Theorem 2`, `Theorem 3` (`N_∞ < ∞` & `N_∞ = ∞`), Errata #2 & #6 |
| [`KineticDerivation.lean`](Papers/arxiv_2505_19791/KineticDerivation.lean) | `Proposition 6` (empirical-measure weak formulation from microscopic solutions) & `IsContinuityEquationWithSource` bridge + `d = 2` witness |
| [`KineticSupport.lean`](Papers/arxiv_2505_19791/KineticSupport.lean) | Support propagation & kinetic a priori support bounds (`Proposition 7` weight truncation & `closedBall 0 (max Rin XB)` invariance) |
| [`KineticStability.lean`](Papers/arxiv_2505_19791/KineticStability.lean) | Characteristic flows & Kantorovich–Rubinstein `W₁` Gronwall stability (`Theorem 4` uniqueness & stability) |
| [`KineticWellPosedness.lean`](Papers/arxiv_2505_19791/KineticWellPosedness.lean) | Empirical approximation & global well-posedness (`Proposition 7`, `Theorem 4`) + non-Dirac `d = 2` witness |
| [`KineticMoments.lean`](Papers/arxiv_2505_19791/KineticMoments.lean) | `Proposition 8` & `Corollary 3` (first/second kinetic moment identities & `N_∞ < ∞` / `N_∞ = ∞` limits) |
| [`KineticVariance.lean`](Papers/arxiv_2505_19791/KineticVariance.lean) | `Proposition 9` (`kineticVariance` balance law & macroscopic variance ODE) |
| [`KineticRegularity.lean`](Papers/arxiv_2505_19791/KineticRegularity.lean) | `Lemma 4` (uniform continuity & decay `D(f_t) → 0`), `Corollary 4` (`V(f_t) → 0` for positive Type I weights) |
| [`KineticConcentration.lean`](Papers/arxiv_2505_19791/KineticConcentration.lean) | `Lemma 5` (compactly supported mass non-concentration, finite Dirac-sum decomposition at `D = 0`, Errata #3, #4, #6 counterexamples & repairs) |
| [`KineticConvergenceFinite.lean`](Papers/arxiv_2505_19791/KineticConvergenceFinite.lean) | `W₁` Dirac distance bound, weak-\* compactness, and `Theorem 5(i)` finite-population convergence (Types I & II) |
| [`KineticConvergence.lean`](Papers/arxiv_2505_19791/KineticConvergence.lean) | `Theorem 5(ii)` infinite-population convergence (`(C1)` and Type I `b(t, N_t) → 0`) + non-Dirac `d = 2` witnesses |
| [Formalization Notes](#formalization-notes) | Seven verified mathematical errata in `arXiv:2505.19791v1` with Lean 4 counterexamples and sharp repairs |

## Formalization Notes

Seven statements or assumptions in `arXiv:2505.19791v1` fail as written and are documented below with compiling Lean 4 counterexamples and repaired theorems inside `namespace Papers.arxiv_2505_19791`:

1. **Generalized Dawson endpoint $p = 1$** (`Section 4, Example 3`): $F(1, x) \to 1 \neq 0$ (`not_tendsto_generalizedDawson_one_zero`), repaired for $p > 1$ (`tendsto_generalizedDawson_zero`).
2. **Pointwise vs. measure convergence for Type II weights** (`Theorem 2(ii)`): isolated initial agents remain fixed (`not_tendsto_const_pointwise_typeII`), repaired to convergence in normalized Lebesgue measure (`convergence_micro_infinite_const`).
3. **Omitted compactness in Lemma 5** (`Section 6.2, Lemma 5`): disjoint open subsets touching at a limit point violate non-concentration (`lemma5_counterexample_noncompact`).
4. **Radius-$1$ ball vs. diameter-$< 1$ separation in Lemma 5** (`Section 6.2, Lemma 5`): compact clusters at distance $\ge 1$ inside $B(0, 1)$ fail to interact under unit-supported weights (`lemma5_counterexample_radius_one`), repaired under pairwise separation $< 1$ or $B(x_0, 1/2)$ containment.
5. **Population plateaus and $t = 0$ compatibility** (`Section 2, Remark 2 & Theorem 1`): plateaus overdetermine the ODE via `x_t(N_t) = X(t, N_t)` (`not_exists_isClassicalConsensusSolution_of_plateau`) and violate `D_T = D_{T₁} ∪ D_{T₂}` (`not_consensusDomain_eq_union_of_plateau`), while `x₀(N₀) ≠ X(0, N₀)` precludes classical solutions (`not_exists_isClassicalConsensusSolution_of_init_ne_boundary`); repaired via `StrictMonoOn N (Ici 0)` and `x₀ (N 0) = X 0 (N 0)`.
6. **Strict unit support vs. proper subinterval support on $[0, 1]$** (`Section 2 & Sections 5–6`): weights vanishing before distance $1$ allow distinct stationary clusters at distance $< 1$ (`not_ae_tendsto_zero_or_liminf_ge_one_typeII`, `lemma5_counterexample_small_support`), repaired via `IsStrictlyUnitSupportedCommWeight`.
7. **Omitted $N_\infty = \infty$ hypothesis and $\epsilon = 1$ / lower-limit error in Example 4** (`Section 4`): bounded $N_t$ violates $(C1')$ (`not_hasC1PrimeAsymptotic_of_comp_population_bdd`), repaired for all $\epsilon > 0$ under `Tendsto N atTop atTop` (`hasC1PrimeAsymptotic_of_comp_population`).

### 1. Generalized Dawson Integral Endpoint $p = 1$ (Section 4, Example 3)

- **Source location**: Section 4 (*"Moments of the continuous model"*), Examples item 3 (*"Extremely fast population growth"*), remark following $\dot{N}_t / N_t \ge t^{\alpha}$.
- **Compiled claim in `arXiv:2505.19791v1`**: Introduces
  $$F(p, x) = e^{-x^p} \int_0^x e^{t^p} \, \mathrm{d}t, \qquad p \ge 1,$$
  and states *"This implies that when $p \ge 1$, then $F(p, x) \to 0$ as $x \to \infty$."*
- **Why false as stated**: At the endpoint $p = 1$,
  $$F(1, x) = e^{-x} \int_0^x e^t \, \mathrm{d}t = 1 - e^{-x} \xrightarrow{x \to \infty} 1 \neq 0.$$
- **Verified Lean 4 counterexample**: `Papers.arxiv_2505_19791.not_tendsto_generalizedDawson_one_zero` ([`PopulationGrowth.lean`](Papers/arxiv_2505_19791/PopulationGrowth.lean)).
- **Sharp repair**: Requiring $p > 1$ restores $F(p, x) \to 0$ as $x \to \infty$, proved in `Papers.arxiv_2505_19791.tendsto_generalizedDawson_zero`. Because Example 3 uses $p = 1 + \alpha > 1$ ($\alpha > 0$), the hyper-exponential $(C1')$ criterion (`hasC1PrimeAsymptotic_of_hyperExponential`) remains valid under its stated hypotheses.

### 2. Pointwise vs. Normalized-Measure Convergence for Type II Weights with Constant Influx (Section 2, Theorem 2(ii))

- **Source location**: Section 2, Theorem 2, part (ii).
- **Compiled claim in `arXiv:2505.19791v1`**: Theorem 2 is stated for both Type I ($\psi(r) > 0$) and Type II (compactly supported on $[0, 1]$) communication weights, and part (ii) claims *"when $X(t, N_t)$ has a constant value $X_c$, then all opinions eventually converge to that value..."*
- **Why false as stated**: When $\psi$ is compactly supported on $[0, 1]$, initial agents $s \in [0, N_0]$ at distance $\ge 1$ from $X_c$ and from all other opinions experience zero interaction force ($\dot{x}_t(s) = 0$) and stay fixed forever, never converging pointwise to $X_c$, even while new agents enter at $X_c$ with $N_t \to \infty$.
- **Verified Lean 4 counterexample**: `Papers.arxiv_2505_19791.not_tendsto_const_pointwise_typeII` ([`MicroConvergence.lean`](Papers/arxiv_2505_19791/MicroConvergence.lean)), in dimension $d = 1$ with $b \equiv 1$, $N_t = e^t \to \infty$, $\psi(r) = \max(1 - r, 0)$, $X_c = 10$, and $x_0 \equiv 0$, where $x_t(0) = 0 \not\to 10$.
- **Sharp repair**: For arbitrary Lipschitz communication weights (Types I and II), constant incoming data $X(t, n) = X_c$ with $N_\infty = \infty$ implies $m_1(t) \to X_c$, $\mathcal{V}(x_t) \to 0$, $\mathcal{V}_X(x_t) \to 0$ (with exponential decay $e^{-\int_0^t b(s, N_s)\,\mathrm{d}s}$), and convergence in normalized Lebesgue measure $(N_t)^{-1} \lvert\{s \in [0, N_t) : \|x_t(s) - X_c\| > \epsilon\}\rvert \to 0$, proved in `Papers.arxiv_2505_19791.convergence_micro_infinite_const`.

### 3. Omitted Compactness / Positive Separation Hypothesis in Lemma 5 (Section 6.2, Lemma 5)

- **Source location**: Section 6.2, Lemma 5.
- **Compiled claim in `arXiv:2505.19791v1`**: Asserts that for *any* two disjoint sets $A, B \subset B(0, 1)$ and any $\epsilon > 0$, there is no sequence $t_n \to \infty$ with $\min\{m_n(A), m_n(B)\} > \epsilon$, whereas the proof immediately writes *"since the sets $A, B$ are compact and disjoint we have that $\inf_{(x,y) \in A \times B} \psi(|x - y|)|x - y|^2 > 0$"*.
- **Why false as stated**: Arbitrary disjoint open subsets $A, B \subset B(0, 1/2)$ can touch at a common boundary point (such as $0$), so $\inf_{A \times B} \psi(|x - y|)|x - y|^2 = 0$; an evolving symmetric kinetic solution concentrating onto $\{0\}$ can keep equal positive mass $1/2 > \epsilon$ in both $A$ and $B$ for all $t \ge 0$ while $D(f_t) \to 0$.
- **Verified Lean 4 counterexample**: `Papers.arxiv_2505_19791.lemma5_counterexample_noncompact` ([`KineticConcentration.lean`](Papers/arxiv_2505_19791/KineticConcentration.lean)), in $d = 1$ with $N \equiv 1$, $b \equiv 0$, $X \equiv 0$, $\psi(r) = \max(1 - r, 0)$, the exact weak solution $f_t = \frac{1}{2}\delta_{-r(t)} + \frac{1}{2}\delta_{r(t)}$ ($r(t) = (2 + 6 e^t)^{-1}$), and open disjoint $A = (-1/2, 0)$, $B = (0, 1/2) \subset B(0, 1/2)$, where $m_n(A) = m_n(B) = 1/2 > 1/4$ along $t_n = n$.
- **Sharp repair**: Assuming $A$ and $B$ are compact and disjoint (with pairwise separation $\|x - y\| < 1$) restores non-concentration, proved in `Papers.arxiv_2505_19791.not_exists_tendsto_min_measure_gt_of_compact_disjoint` and `not_exists_tendsto_min_measure_gt_of_compact_ball_half`.

### 4. Radius-$1$ Ball vs. Diameter-$< 1$ Separation in Lemma 5 (Section 6.2, Lemma 5)

- **Source location**: Section 6.2, Lemma 5.
- **Compiled claim in `arXiv:2505.19791v1`**: Places $A, B \subset B(0, 1)$ (a ball of radius $1$) while assuming $\psi$ is compactly supported on $[0, 1]$ and claiming $\inf_{(x,y) \in A \times B} \psi(|x - y|)|x - y|^2 > 0$.
- **Why false as stated**: Points $x, y \in B(0, 1)$ can satisfy $1 \le |x - y| < 2$, where a unit-supported Type II weight vanishes ($\psi(|x - y|) = 0$). Two compact disjoint clusters inside $B(0, 1)$ at distance $\ge 1$ experience zero interaction and can retain positive mass simultaneously for all $t \ge 0$.
- **Verified Lean 4 counterexample**: `Papers.arxiv_2505_19791.lemma5_counterexample_radius_one` ([`KineticConcentration.lean`](Papers/arxiv_2505_19791/KineticConcentration.lean)), in $d = 1$ with $N_t = 2 - e^{-t} \to 2 < \infty$, $b(t, n) = e^{-t}/(2 - e^{-t})$, $X \equiv 3/4$, $\psi(r) = \max(1 - r, 0)$, compact disjoint singletons $A = \{-3/4\}$, $B = \{3/4\} \subset B(0, 1)$ with $|(-3/4) - 3/4| = 3/2 > 1$, and exact weak solution $f_t = q(t)\delta_{-3/4} + (1 - q(t))\delta_{3/4}$ ($q(t) = (2 N_t)^{-1} \in (1/4, 1/2]$), where $\min\{m_n(A), m_n(B)\} > 1/8$ for all $n$.
- **Sharp repair**: Requiring $\forall x \in A, \forall y \in B, \|x - y\| < 1$ (`not_exists_tendsto_min_measure_gt_of_compact_disjoint`), or restricting to a ball of radius $1/2$, $A, B \subseteq B(x_0, 1/2)$ (`not_exists_tendsto_min_measure_gt_of_compact_ball_half`), ensures $\psi(\|x - y\|) > 0$ on $A \times B$ and restores non-concentration.

### 5. Population Plateaus & Boundary Compatibility at $t = 0$ (Section 2, Remark 2 & Theorem 1)

- **Source location**: Section 2, Remark 2, Definition 1, and Theorem 1.
- **Compiled claim in `arXiv:2505.19791v1`**: Describes $N_t$ in Remark 2 as a nondecreasing function *"that can be constant on intervals"* while simultaneously requiring classical solutions to satisfy $x_t(N_t) = X(t, N_t)$ for all $0 \le t \le T$ (Equation (5)), and states Theorem 1 for any $x_0 \in L^\infty([0, N_0]; \mathbb{R}^d)$ and bounded $X(t, N_t)$ without $x_0(N_0) = X(0, N_0)$.
- **Why false as stated**: On any plateau interval where $N_t = s_0$ is constant, the boundary condition $x_t(N_t) = X(t, N_t)$ prescribes $t \mapsto x_t(s_0)$ directly along the vertical line $\{s_0\} \times [t_1, t_2] \subset D_T$, conflicting with the ODE $\dot{x}_t(s_0) = \text{interaction integral}$. Moreover, evaluating both $x_0(s)$ at $s = N_0$ and $x_t(N_t) = X(t, N_t)$ at $t = 0$ forces $x_0(N_0) = X(0, N_0)$.
- **Verified Lean 4 counterexamples**: `Papers.arxiv_2505_19791.not_consensusDomain_eq_union_of_plateau` ([`PopulationGrowth.lean`](Papers/arxiv_2505_19791/PopulationGrowth.lean)), `Papers.arxiv_2505_19791.not_exists_isClassicalConsensusSolution_of_plateau`, and `Papers.arxiv_2505_19791.not_exists_isClassicalConsensusSolution_of_init_ne_boundary` ([`MicroWellPosedness.lean`](Papers/arxiv_2505_19791/MicroWellPosedness.lean)).
- **Sharp repair**: Requiring strictly increasing population growth (`StrictMonoOn N (Ici 0)`, implied by `∀ t ≥ 0, 0 < b t (N t)`) and initial–boundary compatibility `x₀ (N 0) = X 0 (N 0)` restores the domain decomposition `consensusDomain_eq_union` and global existence/uniqueness in `existsUnique_isClassicalConsensusSolution` (and `existsUnique_isClassicalConsensusSolution_of_pos`).

### 6. Strict Support vs. Subset Support on $[0, 1]$ for Type II Weights (Section 2 & Sections 5–6)

- **Source location**: Section 2 (definition of Type II communication weights, Theorem 2(i), Theorem 5(i)), Section 5.1 (Proposition 4, Corollary 2), and Section 6.2 (Lemma 5).
- **Compiled claim in `arXiv:2505.19791v1`**: Defines Type II weights as Lipschitz weights *"with a compact support on $[0,1]$"*, and concludes that distinct clusters (Theorem 2(i), Proposition 4, Corollary 2) and Dirac atoms (Theorem 5(i)) are separated by $\liminf_{t \to \infty} |x_t(s) - x_t(s')| \ge 1$ / $|x_i - x_j| \ge 1$, and that disjoint sets inside $B(0, 1)$ (or $B(0, 1/2)$) cannot retain positive mass (Lemma 5).
- **Why false as stated**: A Lipschitz weight whose support is a *proper* subset $[0, R_0] \subset [0, 1]$ (such as $\psi(r) = \max(1/2 - r, 0)$) is compactly supported on $[0, 1]$, yet vanishes on $[1/2, 1)$. Stationary clusters or Dirac masses at distance $3/4 \in (1/2, 1)$ then experience zero interaction force even inside $B(0, 1/2)$.
- **Verified Lean 4 counterexamples**: `Papers.arxiv_2505_19791.not_ae_tendsto_zero_or_liminf_ge_one_typeII` ([`MicroConvergence.lean`](Papers/arxiv_2505_19791/MicroConvergence.lean)) and `Papers.arxiv_2505_19791.lemma5_counterexample_small_support` ([`KineticConcentration.lean`](Papers/arxiv_2505_19791/KineticConcentration.lean)), both using $\psi(r) = \max(1/2 - r, 0)$ and stationary clusters at $\pm 3/8$ ($|p_1 - p_2| = 3/4 < 1$).
- **Sharp repair**: Separating Type II weights into `IsTypeIICommWeight` ($\psi(r) = 0$ for $r \ge 1$) and `IsStrictlyUnitSupportedCommWeight` (additionally $\psi(r) > 0$ on $[0, 1)$) restores pairwise distance-$\ge 1$ separation in `ae_tendsto_zero_or_liminf_ge_one_of_bddAbove`, `exists_clusterPartition_of_bddAbove`, `convergence_micro_finite`, `not_exists_tendsto_min_measure_gt_of_compact_disjoint`, and `convergence_kinetic_typeII_finite`.

### 7. Omitted $N_\infty = \infty$ Hypothesis and Exponent $\epsilon = 1$ / Constant Term in Example 4 (Section 4)

- **Source location**: Section 4 (*"Moments of the continuous model"*), Examples item 4 (*"Incoming opinion profile $X(N_t)$ is only a function of the population"*).
- **Compiled claim in `arXiv:2505.19791v1`**: Assumes $|X_N(N_t)| \le C N_t^{-1-\epsilon}$ for some $\epsilon > 0$, explicitly states *"Note that in this case we don't have to assume anything on the $N_t$ growth"*, and writes the bound $\frac{1}{N_t}\int_0^t \dot{N}_s N_s^{-\epsilon}\,\mathrm{d}s = \frac{C}{1-\epsilon} N_t^{-\epsilon} \to 0$.
- **Why false as stated**: First, if $N_\infty < \infty$, the quantity $\frac{1}{N_t}\int_0^t N_s \dot{X}(N_s)\,\mathrm{d}s$ can converge to a nonzero vector even when $|X_N(n)| \le C n^{-1-\epsilon}$, so $(C1')$ fails without $N_\infty = \infty$. Second, the antiderivative identity omits the $C$ factor inside the integrand, divides by $1 - \epsilon$ (which vanishes at $\epsilon = 1$, where the integral is $\ln(N_t/N_0)$), and drops the lower-limit term $-N_0^{1-\epsilon}$ (for $\epsilon > 1$, $\int_0^t \dot{N}_s N_s^{-\epsilon}\,\mathrm{d}s \le \frac{N_0^{1-\epsilon}}{\epsilon - 1}$ is bounded, so dividing by $N_t$ still goes to $0$ precisely because $N_t \to \infty$).
- **Verified Lean 4 counterexample**: `Papers.arxiv_2505_19791.not_hasC1PrimeAsymptotic_of_comp_population_bdd` ([`PopulationGrowth.lean`](Papers/arxiv_2505_19791/PopulationGrowth.lean)), with $N_t = 2 - e^{-t} \to 2 < \infty$, $X_0(n) = (-n^{-1})e_1$, $C = 1$, and $\epsilon = 1$, where the $(C1')$ average converges to $\frac{\ln 2}{2} e_1 \neq 0$.
- **Sharp repair**: Assuming `Tendsto N atTop atTop` ($N_\infty = \infty$) restores $(C1')$ for all $\epsilon > 0$ (covering $0 < \epsilon < 1$, $\epsilon = 1$, and $\epsilon > 1$ uniformly), proved in `Papers.arxiv_2505_19791.hasC1PrimeAsymptotic_of_comp_population`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2505_19791
lake exe axioms --module Papers.arxiv_2505_19791
```
