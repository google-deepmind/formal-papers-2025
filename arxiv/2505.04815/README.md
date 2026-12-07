# Causal Discovery in Symmetric Dynamic Systems with Convergent Cross Mapping

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, dynamical-system analyses, and appendices of
*Causal Discovery in Symmetric Dynamic Systems with Convergent Cross Mapping*
(`arXiv:2505.04815v1`).

## Formalization Notes

The following compiled-source mathematical discrepancies were identified in
Yiting Duan, Yi Guo, Jack Yang, and Ming Yin, *Causal Discovery in Symmetric Dynamic Systems with
Convergent Cross Mapping*, `arXiv:2505.04815v1` (`main.tex`).
Each entry cites the exact compiled location, states the discrepancy and repair, and points to
the formally verified counterexample and amended theorem.

### 1. Number of Equilibria of the Lorenz63 System (Section 3, `main.tex:409`)

- **Compiled claim**: In Section 3 (`main.tex:409`), comparing the Chen & Ueta and Lorenz63
  systems, the text states that the Chen & Ueta system has three equilibria "as opposed to two in
  the Lorenz63."
- **Note**: For the canonical parameters $\sigma = 10$, $\rho = 28$, $\beta = 8/3$
  (and more generally whenever $\sigma \neq 0$, $\beta > 0$, $\rho > 1$), the Lorenz63 system
  (`main.tex:367–373`) has **three** distinct equilibria: $(0, 0, 0)$, $(6\sqrt{2}, 6\sqrt{2}, 27)$,
  and $(-6\sqrt{2}, -6\sqrt{2}, 27)$.
- **Formal verification** (`Papers/arxiv-2505.04815/LorenzAndBenchmarks.lean`):
  - Exact equilibria set: `Papers.arxiv_2505_04815.lorenz63_equilibria_eq` and
    `Papers.arxiv_2505_04815.lorenz63_canonical_equilibria_eq`.
  - Exact count ($3 \neq 2$): `Papers.arxiv_2505_04815.lorenz63_canonical_three_equilibria`.

### 2. Coordinate Map Generating the Invariant Burke & Shaw System (Section 4.2, `main.tex:608–616`)

- **Compiled claim**: In Section 4.2 (`main.tex:608–616`, Eq. (4.14)),
  the text states that the invariant Burke & Shaw system
  $$\dot{u} = -(\alpha+1)u - \alpha(1-w)v + (1-\alpha)\rho, \quad \dot{v} = \alpha(1-w)u - \alpha(1+w)\rho - (\alpha+1)v, \quad \dot{w} = \tfrac{\alpha}{2}v + \beta$$
  ($\rho = \sqrt{u^2 + v^2}$) is obtained by "the same process" via the differential coordinate
  map $F_{z,3}$.
- **Note**: Every differential coordinate map $F_{z,3}$ produces a vector field in companion
  form ($\dot{u} = v$, $\dot{v} = w$), whereas the displayed invariant Burke & Shaw vector field is
  not in companion form and is not conjugate to the Burke & Shaw vector field via $F_{z,3}$ (at the
  canonical parameters $\alpha = -10$, $\beta = 4.272$, the pushforward identity fails at
  $(1, 0, 0)$). Instead, the displayed system is the Gilmore–Letellier invariant image obtained via
  the two-to-one quadratic invariant coordinate map $\Phi(x, y, z) = (x^2 - y^2, 2xy, z)$.
- **Formal verification** (`Papers/arxiv-2505.04815/LorenzAndBenchmarks.lean`):
  - Counterexamples: `Papers.arxiv_2505_04815.invariantBurkeShawVec_not_companion` and
    `Papers.arxiv_2505_04815.burkeShaw_diffMapZ_not_conjugate_invariant`.
  - Adjusted formulation: `Papers.arxiv_2505_04815.fderiv_gilmoreInvariantMap_burkeShaw` and
    `Papers.arxiv_2505_04815.gilmoreInvariantMap_eq_iff`.

### 3. Symmetry Action of the 4D Hyperchaotic Lorenz-Like System (Section 5.2, `main.tex:887–895`)

- **Compiled claim**: In Section 5.2 (`main.tex:895`), the text states that the four-dimensional
  hyperchaotic Lorenz-like system (`main.tex:887–894`, Eq. (5.2)) is rotationally
  symmetric under $R_z : (x, y, z, w) \mapsto (-x, -y, z, w)$.
- **Note**: Leaving the fourth coordinate $w$ invariant breaks equivariance of the
  $\dot{y} = 28x - y - xz + w$ and $\dot{w} = -k_1 x - k_2 y$ equations for every $k_1, k_2 \in \mathbb{R}$
  (failing already at $(0, 0, 0, 1)$). The system is instead equivariant under the order-two
  involution $(x, y, z, w) \mapsto (-x, -y, z, -w)$.
- **Formal verification** (`Papers/arxiv-2505.04815/LorenzAndBenchmarks.lean`):
  - Counterexample: `Papers.arxiv_2505_04815.not_isLinearEquivariant_hyperchaotic4DLorenzVec_claimed`.
  - Adjusted formulation: `Papers.arxiv_2505_04815.isLinearEquivariant_hyperchaotic4DLorenzVec`.

### 4. Global Biconditional Nonlinear Observability (Appendix A, Theorem 1, `main.tex:1142–1144`)

- **Compiled claim**: In Appendix A (`main.tex:1142–1144`), Theorem 1 states that an $m$-dimensional
  dynamic system is state observable if and only if its observability matrix has full rank
  $\mathrm{rank}(\mathcal{O}) = m$, and describes this global equivalence as holding for both
  linear and nonlinear systems.
- **Note**: For linear systems (both autonomous and controlled), global state observability
  on $[0, t_f]$ ($t_f > 0$) is indeed equivalent to full Kalman observability rank. For smooth
  nonlinear systems, however, both directions of the global equivalence fail:
  1. Full rank is not necessary for global state observability: the 1D system $\dot{x} = 0$,
     $h(x) = x^3$ is globally state observable on $[0, t_f]$ for all $t_f \ge 0$, yet
     $\mathcal{O}(0) = 0$ has rank $0 \neq 1$.
  2. Everywhere full rank is not sufficient for global state observability: the 2D system
     $\dot{x} = (1, 0)$, $h(x_1, x_2) = e^{x_2}\cos(x_1)$ satisfies
     $\det \mathcal{O}(x) = e^{2x_2} > 0$ (rank $2$) at every $x \in \mathbb{R}^2$, yet fails
     global state observability on every $[0, t_f]$ because $(t, 0)$ and $(t + 2\pi, 0)$ have
     identical outputs.
  The sharp nonlinear result (Hermann–Krener) is *local* state observability on an open
  neighborhood of $x_0$ whenever $\mathcal{O}(x_0)$ is nonsingular.
- **Formal verification** (`Papers/arxiv-2505.04815/Observability.lean`):
  - Linear equivalence: `Papers.arxiv_2505_04815.linear_controlled_stateObservable_iff_observabilityRank`,
    `Papers.arxiv_2505_04815.linear_autonomous_stateObservable_iff_observabilityRank`, and
    `Papers.arxiv_2505_04815.linear_scalar_stateObservable_iff_observabilityRank`.
  - Nonlinear counterexamples: `Papers.arxiv_2505_04815.nonlinear_observable_not_fullRank` and
    `Papers.arxiv_2505_04815.nonlinear_fullRank_everywhere_not_globalObservable`.
  - Sharp nonlinear local repair: `Papers.arxiv_2505_04815.nonlinear_localObservable_of_fullRank`.

### 5. Discrete Phase Increment and Global Arcsine Inverse in the Bartsev Counterexample (Appendix B, `main.tex:1204–1215`)

- **Compiled claim**: For $x(t) = t/2000$ and $y(t) = \sin(\frac{\pi}{50} t)$ (`main.tex:1189–1194`),
  Appendix B writes the discrete update (`main.tex:1206`)
  $$y(t+1) = \sin\bigl(40\pi[x(t+1) - \tfrac{1}{2000}] + \tfrac{1}{50}\bigr)$$
  and the inverse relation (`main.tex:1213`)
  $$x(t+1) = \frac{\arcsin(y(t+1)) - \tfrac{1}{50}}{40\pi} + \frac{1}{2000}.$$
- **Note**:
  1. The phase increment omits a factor of $\pi$ ($\frac{1}{50}$ instead of $\frac{\pi}{50}$);
     both literal equations fail already at $t = 0$.
  2. Even after restoring $\frac{\pi}{50}$, the principal-branch arcsine inverse formula takes
     values only in $[-25/2000, 25/2000]$ and therefore cannot hold globally (failing e.g. at
     $t = 50$). The repaired inverse holds if and only if $t \in [-26, 24]$.
- **Formal verification** (`Papers/arxiv-2505.04815/Recurrence.lean`):
  - Discrete update counterexample & repair: `Papers.arxiv_2505_04815.bartsevY_step_paper_false`
    and `Papers.arxiv_2505_04815.bartsevY_step_repaired`.
  - Inverse relation counterexamples & sharp domain characterization:
    `Papers.arxiv_2505_04815.bartsevX_inverse_paper_false_at_zero`,
    `Papers.arxiv_2505_04815.bartsevX_inverse_repaired_not_global`,
    `Papers.arxiv_2505_04815.bartsevX_inverse_repaired_local`, and
    `Papers.arxiv_2505_04815.bartsevX_inverse_repaired_iff`.

## Source & Attribution

- **Title**: *Causal Discovery in Symmetric Dynamic Systems with Convergent Cross Mapping*
- **Author(s)**: Yiting Duan, Yi Guo, Jack Yang, Ming Yin
- **Copyright**: Copyright © 2025 Yiting Duan, Yi Guo, Jack Yang, Ming Yin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.04815 (`arXiv:2505.04815v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv-2505.04815/` live inside `namespace Papers.arxiv_2505_04815`
and are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (including the Section 2
Weak Whitney Embedding Theorem and Takens differential/delay embedding instantiations via
`PaperLib.Dynamics.Attractor.TakensEmbedding`).

- **Compiled TeX scope**: The formalization covers all compiled mathematical definitions,
  theorems, propositions, dynamical-system symmetry/observability/recurrence analyses, and
  fundamental-domain segmentation results in `main.tex`
  (`arXiv:2505.04815v1`). Uncompiled `%`-commented draft blocks in the source TeX are excluded,
  and numerical Runge–Kutta simulation plots and empirical k-means benchmark correlation tables in
  Sections 3 and 5 are computational experiments rather than mathematical theorems.
- **Source discrepancies**: Five compiled-source mathematical discrepancies in `arXiv:2505.04815v1`
  are documented with formal counterexamples and adjusted formulations in
  `## Formalization Notes`.

## Module Map

| Module | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv-2505.04815.lean`](Papers/arxiv_2505_04815/) | Umbrella | Re-exports all seven modules |
| [`Defs.lean`](Papers/arxiv_2505_04815/Defs.lean) | Sections 2, 4, App. A | Attractors (`IsAttractingSet`, `IsAttractor`), `flowDiffMap`, `delayMap`, `discreteDelayMap`, `observabilityMatrix` and autonomous-jet/scaling bridges built on `Dynamics.lieDeriv`/`Dynamics.iteratedLieDeriv`/`Dynamics.normalOutputCoord`, equivariance, parity, `rotPiLast`, `rotPiZ`, `inversionMap`, `IsFundamentalDomain`, `companionVectorField`, and CCM weights/estimator |
| [`Background.lean`](Papers/arxiv_2505_04815/Background.lean) | Section 2 | Autonomous lift, discrete sampling flow, concrete attractor witness (`expDecayFlow`), Weak Whitney Embedding Theorem (standard Lean axioms), Takens differential & delay embedding theorems, small-lag difference quotient bridge, skew-product coupling, Cummins et al. commutative diagrams (Fig. 2a–d), CCM estimator consistency, and Pearson forecast skill |
| [`SymmetryAndCross.lean`](Papers/arxiv_2505_04815/SymmetryAndCross.lean) | Section 4.1 | Coordinate projection parities, parity preservation under flows, delay maps, and iterated Lie derivatives, non-injectivity of even-parity reconstructions, canonical companion vector field form, and Cross's two-fold symmetry theorem with linear four-fold sharpness counterexample |
| [`LorenzAndBenchmarks.lean`](Papers/arxiv_2505_04815/LorenzAndBenchmarks.lean) | Sections 3, 4.1, 4.2, 5 | Lorenz63 (equivariance & exact 3 equilibria), Chen & Ueta, Burke & Shaw, three-scroll, Sprott reflection (non-crossing of `x = 0`), induced Lorenz63 companion system, Gilmore invariant conjugation for Burke & Shaw, 4D dissipative, 4D/5D hyperchaotic Lorenz-like, and four-fold Burke & Shaw systems |
| [`MainProposition.lean`](Papers/arxiv_2505_04815/MainProposition.lean) | Sections 4.2, 4.3 | Proposition 1 (non-injective induced cross-maps and exact two-to-one fibers for differential and delay maps, Fig. 7), time-index partitions, fundamental-domain pullback and branch bijections/homeomorphisms (sCCM / Algorithm 1), score averaging, and smooth 3D warped-circle joint non-vacuity witness |
| [`Observability.lean`](Papers/arxiv_2505_04815/Observability.lean) | Appendix A | Lie-derivative trajectory calculus, Kalman reduction, Theorem 1 linear state observability iff full Kalman rank (autonomous & controlled), nonlinear global counterexamples and repaired Hermann–Krener local observability, Rössler observability (`h = z` vs `h' = x + z`), and 9D Lorenz unobservability from `x₉` |
| [`Recurrence.lean`](Papers/arxiv_2505_04815/Recurrence.lean) | Appendix B | Poincaré recurrence (neighborhood, ball, and positive-measure forms), pairwise distance plot matrix, Bartsev monotone-versus-periodic counterexample (non-recurrence, shadow-manifold escape, absence of compact attractors and nonzero finite invariant Borel measures, discrete/inverse formulas, and sharp principal-branch repair) |

## Shared `PaperLib` Modules Added

- `PaperLib/Geometry/Manifold/WeakWhitneyEmbedding.lean`: weak Whitney embedding theorem into
  `EuclideanSpace ℝ (Fin (2 * n + 1))` for compact Hausdorff boundaryless smooth manifolds, proved
  under standard Lean axioms via Sard's theorem and generic orthogonal projection.
- `PaperLib/Dynamics/Attractor/DifferentialReconstruction.lean`: iterated smooth Lie derivatives,
  differential reconstruction maps on smooth manifolds, flow-derivative correspondence, canonical
  `C^∞` vector-field topology, equivariant parity obstructions, and the zero-dimensional
  differential Takens theorem under standard Lean axioms.
- `PaperLib/Dynamics/Attractor/TakensEmbedding.lean`: discrete delay reconstruction maps,
  equivariant parity obstructions, zero-dimensional discrete Takens theorem and explicit
  one-dimensional `Circle` embedding and non-embedding sharpness theorems under standard Lean
  axioms, plus the allowlisted Takens differential and delay embedding megatheorems and existence
  corollaries.
