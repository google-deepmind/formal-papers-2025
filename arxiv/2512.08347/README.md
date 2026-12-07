# A Constrained Approximation Theorem for Integral Functionals on $L^p$ (`arXiv:2512.08347`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Biagio Ricceri, *"A constrained approximation theorem for integral
functionals on $L^p$"*, `arXiv:2512.08347` (`arXiv:2512.08347v2`).

## Source & Attribution

- **Title**: *A constrained approximation theorem for integral functionals on $L^p$*
- **Author(s)**: Biagio Ricceri
- **Copyright**: Copyright © 2026 Biagio Ricceri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.08347 (`arXiv:2512.08347`, `arXiv:2512.08347v2`);
  arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/,
  legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are
  an AI-generated mathematical formalization adapted from the source preprint. No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, and proofs in `approx.tex`
(`arXiv:2512.08347`, `arXiv:2512.08347v2`) are formalized in Lean 4 under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no external literature axioms (`megatheorem`s)
and no conditional conjecture hypotheses. Two statement refinements—adding target first-countability
in Proposition 1(b) and specializing Theorem 3 to Bochner-absolutely-continuous curves on arbitrary
separable Banach spaces (and classical `AbsolutelyContinuousOnInterval` on finite-dimensional
spaces)—are formalized alongside explicit machine-checked counterexamples and documented under
`## Formalization Notes` below:

- **Standing function classes and functionals** (`approx.tex`, lines 22–41, 58, 134–138, 161–163,
  206–208): the Carathéodory $L^p$-integrable class $\mathcal{A}(T \times E)$, the integral
  functional $J_g(u) = \int_T g(t, u(t))\,\mathrm{d}\mu$, the sub-Lipschitz level family
  $\mathcal{V}(L^p(T, E))$, the extremum-free fiber locus $D_f$, the dominated classes $\Gamma$
  and $\Lambda$, the solution multifunction $\Phi$, the $AC([a, b], E)$ norm, and open/closed
  Euclidean set neighborhoods $B(A, r)$ and $\bar{B}(A, r)$.
- **Theorem 1** (`approx.tex`, lines 50–108): constrained pointwise-to-integral approximation on
  level sets $V \in \mathcal{V}(L^p(T, E))$ over $\sigma$-finite atomless measure spaces and
  separable real Banach spaces (`Papers.arxiv_2512_08347.constrained_approximation_lp`).
- **Proposition 1(a)–(c)** (`approx.tex`, lines 121–128): bridges between sequential and
  topological lower hemicontinuity and closure under correspondence composition, with
  Proposition 1(b) refined by `[FirstCountableTopology Y]` alongside a cocountable-topology
  counterexample on $\mathbb{R}$ (`## Formalization Notes`, Section 1).
- **Theorem 2** (`approx.tex`, lines 132–157): sequential lower hemicontinuity of the solution
  multifunction $\Phi : \Gamma \to 2^{L^p(T, E)}$ with respect to pointwise convergence on
  $T \times E$ at each point of $\Lambda$
  (`Papers.arxiv_2512_08347.seqLowerHemicontinuousAt_solutionMultifunction`).
- **Theorem 3** (`approx.tex`, lines 165–202): boundary-constrained approximation on compact
  intervals $[a, b]$ proved without assuming Carathéodory regularity on the pointwise limit $f$,
  stated both for Bochner-absolutely-continuous curves (`ODE.IsAbsolutelyContinuousOn`) over
  arbitrary separable real Banach spaces
  (`Papers.arxiv_2512_08347.constrained_approximation_bochner_ac` and interval-localized
  `Papers.arxiv_2512_08347.constrained_approximation_bochner_ac_on`) and directly for
  `AbsolutelyContinuousOnInterval` when $E$ is finite-dimensional
  (`Papers.arxiv_2512_08347.constrained_approximation_ac_of_finiteDimensional` and
  interval-localized
  `Papers.arxiv_2512_08347.constrained_approximation_ac_of_finiteDimensional_on`), accompanied by
  `acNorm` norm and total-variation bounds
  (`Papers.arxiv_2512_08347.eVariationOn_le_ofReal_acNorm_of_isAbsolutelyContinuousOn`,
  `Papers.arxiv_2512_08347.tendsto_eVariationOn_of_tendstoInAC`), a Bochner equivalence theorem
  for a.e. differentiable curves in $C_0(\mathbb{N}, \mathbb{R})$, sequential
  variation-approximation counterexamples on $C_0(\mathbb{N}, \mathbb{R})$ (`## Formalization Notes`,
  Section 2), and a joint-satisfiability witness on $\ell^2(\mathbb{N}, \mathbb{R})$ and
  $\mathbb{R}^2$ (`Papers.arxiv_2512_08347.witness_theorem3_bochner_and_finiteDim_ac`).
- **Theorem 4** (`approx.tex`, lines 210–230): existence of Lipschitz trajectories for implicit
  integral-functional differential inclusions in $\mathbb{R}^k$ via Bressan's non-convex
  differential inclusion existence theorem
  (`Papers.arxiv_2512_08347.exists_lipschitz_differential_inclusion_approx` and
  `Papers.arxiv_2512_08347.exists_lipschitz_differential_inclusion_approx'`), together with an
  infinite-dimensional joint-satisfiability instantiation on $\ell^2(\mathbb{N}, \mathbb{R})$
  (`Papers.arxiv_2512_08347.witness_infiniteDim_lp_theorems`).

All external prerequisites cited in the paper—including Lyapunov's convexity theorem for atomless
signed measures, Sainte-Beuve–Aumann measurable selection, the Antosiewicz–Cellina–Fryszkowski
continuous selection theorem in $L^1$, and Bressan's differential inclusion existence theorem—are
proved from first principles under standard Lean axioms in `PaperLib`.

## Formalization Notes

### 1. Proposition 1(b): First-Countability of the Target Topological Space

- **Source location**: `approx.tex`, lines 111–117 and 121–125
  (`arXiv:2512.08347v2`).
- **Source statement**: Given arbitrary topological spaces $X, Y$ and a multifunction
  $F : X \to 2^Y$, Proposition 1(b) states that if $F$ is lower semicontinuous and has nonempty
  values, then $F$ is sequentially lower semicontinuous.
- **Mathematical note**: While Proposition 1(a) explicitly assumes that $X$ is first-countable for
  the converse implication, Proposition 1(b) omits a countability hypothesis on neighborhoods in
  the target space $Y$. Without first-countability of $Y$, a point $\tilde{y} \in F(\tilde{x})$
  can meet every open neighborhood along $F(x_n)$ ($x_n \to \tilde{x}$) while admitting no
  convergent sequence $y_n \in F(x_n)$ with $y_n \to \tilde{y}$. Proposition 1(b) is not invoked
  in the proofs of Theorems 1–4 (Theorem 4 uses only Proposition 1(c) and Proposition 1(a)).
- **Formalized counterexample**: In `Papers/arxiv-2512.08347/Prop1Theorem2.lean`
  (`Papers.arxiv_2512_08347.prop1bCounterexampleF`,
  `Papers.arxiv_2512_08347.not_forall_seqLowerHemicontinuous_of_lowerHemicontinuous`), let
  $X = \mathbb{R}$ with its standard metric topology (hence first-countable) and let $Y$ be
  $\mathbb{R}$ equipped with the cocountable topology (`TopologicalSpace.cocountableTopology ℝ`, a
  $T_1$ topological space whose open sets are $\emptyset$ and complements of countable sets). Define
  $F : X \to 2^Y$ by $F(0) = Y$ and $F(x) = Y \setminus \{0\}$ for $x \neq 0$. Then:
  1. $F(x)$ is nonempty for every $x \in X$
     (`Papers.arxiv_2512_08347.nonempty_prop1bCounterexampleF`);
  2. $F$ is topologically lower semicontinuous everywhere on $X$, since any nonempty open set
     $\Omega \subseteq Y$ has countable complement and therefore intersects $Y \setminus \{0\}$ by
     uncountability of $\mathbb{R}$;
  3. $F$ is not sequentially lower semicontinuous at $\tilde{x} = 0$: for $\tilde{y} = 0 \in F(0)$
     and $x_n = \frac{1}{n + 1} \to 0$, any sequence $y_n \to 0$ in the cocountable topology must
     satisfy $y_n = 0$ eventually (taking the open neighborhood
     $Y \setminus \{y_k : y_k \neq 0\}$ of $0$), contradicting $y_n \in F(x_n) = Y \setminus \{0\}$
     eventually (`Papers.arxiv_2512_08347.not_forall_seqLowerHemicontinuous_of_lowerHemicontinuous`).
- **Formalized repair**: `Papers.arxiv_2512_08347.seqLowerHemicontinuous_of_lowerHemicontinuous`
  adds `[FirstCountableTopology Y]` (which holds automatically for all metric and Banach spaces in
  the paper) and generalizes Proposition 1(b) by dropping the nonemptiness hypothesis on $F$.

### 2. Theorem 3: Bochner Differentiability of Absolutely Continuous Curves in General Separable Banach Spaces

- **Source location**: `approx.tex`, lines 22, 161–163, 174–181,
  and 199 (`arXiv:2512.08347v2`).
- **Source statement**: Under the standing assumption that $E$ is a separable real Banach space
  (line 22), lines 161–163 define $AC([a, b], E)$ as the space of all absolutely continuous
  functions $u : [a, b] \to E$ equipped with the norm
  $\lVert u \rVert_{AC([a, b], E)} = \lVert u(a) \rVert_E + \int_a^b \lVert u'(t) \rVert_E\,\mathrm{d}t$,
  and Theorem 3 states that for every $u \in AC([a, b], E)$ with $\eta(u(a)) = r_0$ and
  $\eta(u(b)) = r_1$, there exists a sequence $\{u_n\}$ in $AC([a, b], E)$ converging to $u$ in
  $AC([a, b], E)$ with $\eta(u_n(a)) = r_0$, $\eta(u_n(b)) = r_1$, and
  $\int_a^b f_n(t, u_n'(t))\,\mathrm{d}t = \lambda_n$ for $n$ large enough, proved in line 199 by
  setting $u_n(t) = u(a) + \int_a^t v_n(s)\,\mathrm{d}s$ under the Radon–Nikodym identity
  $u(t) = u(a) + \int_a^t u'(s)\,\mathrm{d}s$.
- **Mathematical note**: By the classical characterization of the Radon–Nikodym property for
  Banach spaces (J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys, vol. 15,
  AMS, 1977, Chapter III and Theorem VII.1.6), every absolutely continuous function
  $u : [a, b] \to E$ is almost everywhere differentiable and equal to the Bochner primitive of its
  derivative if and only if $E$ has the Radon–Nikodym property. Separable real Banach spaces lacking
  the Radon–Nikodym property—such as $C_0(\mathbb{N}, \mathbb{R})$ and $L^1([0, 1], \mathbb{R})$—admit
  $1$-Lipschitz (hence absolutely continuous) curves that are nowhere differentiable and cannot be
  approximated in total variation by Bochner primitives or by almost-everywhere differentiable
  absolutely continuous curves. Theorem 3 has no downstream dependents among Theorems 1–4.
- **Formalized counterexample**: In `Papers/arxiv-2512.08347/Theorem3.lean` and
  `Papers/arxiv-2512.08347/Theorem3Supplement.lean`, let $E = C_0(\mathbb{N}, \mathbb{R})$
  (`ZeroAtInfty ℕ ℝ`), verified to be a complete separable real Banach space
  (`Papers.arxiv_2512_08347.completeSpace_zeroAtInfty_nat_real`,
  `Papers.arxiv_2512_08347.separableSpace_zeroAtInfty_nat_real`), and define
  `Papers.arxiv_2512_08347.rnpCounterexampleCurve` $u : \mathbb{R} \to C_0(\mathbb{N}, \mathbb{R})$
  by
  \[
    (u(t))(k) = \frac{\sin(2^k \pi t)}{2^k \pi} \qquad (k \in \mathbb{N}).
  \]
  We prove in Lean under standard Lean axioms:
  1. $u$ is $1$-Lipschitz (`Papers.arxiv_2512_08347.lipschitzWith_rnpCounterexampleCurve`) and
     hence absolutely continuous on $[0, 1]$
     (`Papers.arxiv_2512_08347.absolutelyContinuousOnInterval_rnpCounterexampleCurve`);
  2. $u$ is nowhere Fréchet differentiable on $\mathbb{R}$
     (`Papers.arxiv_2512_08347.not_differentiableAt_rnpCounterexampleCurve`), because
     coordinatewise differentiation at $t$ would force $u'(t)(k) = \cos(2^k \pi t) \to 0$ as
     $k \to \infty$, contradicting $\cos(2^{k+1} \pi t) = 2\cos^2(2^k \pi t) - 1 \to -1$;
  3. $u$ is not a Bochner primitive on $[0, 1]$
     (`Papers.arxiv_2512_08347.not_isAbsolutelyContinuousOn_rnpCounterexampleCurve`), every
     `AbsolutelyContinuousOnInterval` curve $w : \mathbb{R} \to C_0(\mathbb{N}, \mathbb{R})$ that is
     Fréchet differentiable Lebesgue-a.e. on $[a, b]$ is Bochner-absolutely-continuous
     (`Papers.arxiv_2512_08347.isAbsolutelyContinuousOn_of_ae_differentiableAt_zeroAtInfty`), and
     for every Bochner- or a.e.-differentiable-absolutely-continuous curve
     $w : \mathbb{R} \to C_0(\mathbb{N}, \mathbb{R})$, the total variation of $w - u$ on $[0, 1]$
     satisfies
     \[
       \frac{2}{\pi} \le V_0^1(w - u)
     \]
     (`Papers.arxiv_2512_08347.le_eVariationOn_sub_rnpCounterexampleCurve`,
     `Papers.arxiv_2512_08347.le_eVariationOn_sub_rnpCounterexampleCurve_of_ae_differentiableAt`,
     `Papers.arxiv_2512_08347.not_exists_ae_differentiableAt_ac_approx_of_rnpCounterexampleCurve`,
     and the full-hypothesis counterexample
     `Papers.arxiv_2512_08347.not_theorem3_unrepaired_zeroAtInfty`). Because $u$ is nowhere
     differentiable, the classical $AC$ integral $\int_0^1 \lVert u'(t) \rVert\,\mathrm{d}t$ is not
     defined via a genuine derivative for $u$ (nor for $w_n - u$ whenever $w_n$ is a.e.
     differentiable), and no sequence of a.e.-differentiable absolutely continuous curves can
     converge to $u$ in total variation on $[0, 1]$ (nor in the Bochner $W^{1,1}$ / $AC$ norm, which
     bounds total variation via
     `Papers.arxiv_2512_08347.eVariationOn_le_ofReal_acNorm_of_isAbsolutelyContinuousOn` and
     `Papers.arxiv_2512_08347.tendsto_eVariationOn_of_tendstoInAC`).
- **Formalized repair**: `Papers.arxiv_2512_08347.constrained_approximation_bochner_ac` (and
  `Papers.arxiv_2512_08347.constrained_approximation_bochner_ac_on` with Carathéodory regularity
  localized to $[a, b] \times E$) proves Theorem 3 over arbitrary separable real Banach spaces $E$
  on the Bochner-absolutely-continuous class `ODE.IsAbsolutelyContinuousOn u a b`
  ($u(t) = u(a) + \int_a^t v(s)\,\mathrm{d}s$ for some $v \in L^1([a, b], E)$, where
  `Papers.arxiv_2512_08347.acNorm_nonneg`, `Papers.arxiv_2512_08347.acNorm_eq_zero_iff`,
  `Papers.arxiv_2512_08347.acNorm_add_le`, `Papers.arxiv_2512_08347.acNorm_smul`, and
  `Papers.arxiv_2512_08347.acNorm_sub_le` confirm that $\lVert \cdot \rVert_{AC([a, b], E)}$ is a
  genuine norm), without requiring any extra Carathéodory hypothesis on the pointwise limit $f$. In
  addition, `Papers.arxiv_2512_08347.constrained_approximation_ac_of_finiteDimensional` (and
  localized `Papers.arxiv_2512_08347.constrained_approximation_ac_of_finiteDimensional_on`) proves
  the unmodified `AbsolutelyContinuousOnInterval u a b` statement whenever $E$ is
  finite-dimensional.

## Module Structure

- `Papers/arxiv-2512.08347.lean`: top-level umbrella re-exporting all paper modules.
- `Papers/arxiv-2512.08347/Defs.lean`: core definitions ($\mathcal{A}(T \times E)$, $J_g$,
  $\mathcal{V}(L^p(T, E))$, $D_f$, $\Gamma$, $\Lambda$, $\Phi$, `acNorm`, `TendstoInAC`,
  `openSetNeighborhood`, `closedSetNeighborhood`) and foundational API lemmas.
- `Papers/arxiv-2512.08347/Nemytskii.lean`: Nemytskii $L^p$-integrability, norm continuity of
  $J_g$, dominated pointwise convergence $J_{f_n}(u) \to J_f(u)$, and absence of global extrema of
  $J_f$ on $L^p(T, E)$.
- `Papers/arxiv-2512.08347/Variational.lean`: dyadic Lyapunov bisection, variational density of
  $J_f(V)$ in $J_f(L^p(T, E))$, absence of local extrema of $J_f|_V$, and Banach fixed-point
  Lipschitz retraction onto $V \in \mathcal{V}(L^p(T, E))$.
- `Papers/arxiv-2512.08347/Theorem1.lean`: proof of **Theorem 1**
  (`constrained_approximation_lp`).
- `Papers/arxiv-2512.08347/Prop1Theorem2.lean`: proofs of **Proposition 1(a)–(c)**, the
  cocountable-topology counterexample for Proposition 1(b), nonemptiness of $\Phi(f)$, and
  **Theorem 2** (`seqLowerHemicontinuousAt_solutionMultifunction`).
- `Papers/arxiv-2512.08347/Theorem3.lean`: Sainte-Beuve–Aumann measurable-limit extension,
  **Theorem 3** (`constrained_approximation_bochner_ac` and
  `constrained_approximation_ac_of_finiteDimensional`), and the $C_0(\mathbb{N}, \mathbb{R})$
  nowhere-differentiable Lipschitz counterexample.
- `Papers/arxiv-2512.08347/Theorem3Supplement.lean`: `acNorm` norm and total-variation
  inequalities, interval-localized Carathéodory **Theorem 3**
  (`constrained_approximation_bochner_ac_on` and
  `constrained_approximation_ac_of_finiteDimensional_on`), Bochner absolute continuity for a.e.
  differentiable curves in $C_0(\mathbb{N}, \mathbb{R})$, sequential variation-approximation
  counterexamples (`not_exists_ae_differentiableAt_ac_approx_of_rnpCounterexampleCurve` and
  `not_theorem3_unrepaired_zeroAtInfty`), and joint $\ell^2(\mathbb{N}, \mathbb{R})$ / $\mathbb{R}^2$
  witness (`witness_theorem3_bochner_and_finiteDim_ac`).
- `Papers/arxiv-2512.08347/Theorem4.lean`: proof of **Theorem 4**
  (`exists_lipschitz_differential_inclusion_approx` and
  `exists_lipschitz_differential_inclusion_approx'`) and infinite-dimensional
  $\ell^2(\mathbb{N}, \mathbb{R})$ joint-satisfiability witnesses.

### Shared `PaperLib` Foundations Used

- `PaperLib.Analysis.CalculusOfVariations.YoungMeasure`: Carathéodory integrands
  (`MeasureTheory.IsCaratheodoryIntegrand`) and composition integrability bounds.
- `PaperLib.Analysis.ODE.DifferentialInclusion`: Bochner absolute continuity
  (`ODE.IsAbsolutelyContinuousOn`) and differential-inclusion primitives.
- `PaperLib.MeasureTheory.VectorMeasure.Lyapunov`: Lyapunov's convexity theorem for finite
  tuples of atomless signed measures via Banach–Alaoglu and Krein–Milman.
- `PaperLib.Analysis.ODE.MeasurableSelection`: sequential lower hemicontinuity bridges and
  strongly measurable selections on compact real intervals.
- `PaperLib.Analysis.ODE.DecomposableSelection`: decomposable subsets of $L^p$ and the
  Antosiewicz–Cellina–Fryszkowski continuous selection theorem in $L^1([a, b], F)$.
- `PaperLib.Analysis.ODE.BressanExistence`: Bressan's (1980) local existence theorem for
  non-convex lower hemicontinuous differential inclusions via Schauder's fixed-point theorem.
- `PaperLib.MeasureTheory.Constructions.FilippovSelection`: Sainte-Beuve–Aumann measurable
  selection for Borel-graph correspondences into Suslin spaces.
- `PaperLib.MeasureTheory.Constructions.MeasurableProjection`: Suslin measurable projection for
  graph domains.
- `PaperLib.Topology.Cardinal.Tightness`: cocountable topology
  (`TopologicalSpace.cocountableTopology`) used in the Proposition 1(b) counterexample.
