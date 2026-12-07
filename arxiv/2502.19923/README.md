# On Piecewise Affine Reachability with Bellman Operators (`arXiv:2502.19923v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Anton Varonka and Kazuki Watanabe, *On Piecewise Affine Reachability
with Bellman Operators*, `arXiv:2502.19923v3` (2026).

## Source & Attribution

- **Title**: *On Piecewise Affine Reachability with Bellman Operators*
- **Author(s)**: Anton Varonka, Kazuki Watanabe
- **Copyright**: Copyright © 2026 Anton Varonka, Kazuki Watanabe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.19923 (`arXiv:2502.19923v3`); arXiv cs.DM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, examples, lemmas, propositions, theorems, corollaries, and decision procedures
  are formalized in Lean 4 inside `namespace Papers.arxiv_2502_19923` with zero `sorry`s and
  relying strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Every compiled mathematical definition, example, lemma, proposition, theorem, and corollary in
  `arXiv:2502.19923v3` (`intro.tex`, `main.tex`, `2d-case.tex`, `discussion.tex`) is
  formalized, with the exclusive-or wording in `Lemma \ref{2d-comp-soon}` (`2d-case.tex:76`) and
  `Lemma \ref{2d-comp-soon-min}` (`2d-case.tex:271`) repaired to inclusive disjunction (`∨`) and
  formally refuted as literal `Xor` under standard Lean axioms (see [Formalization Notes](#formalization-notes)).

## Module Overview

- [`Papers/arxiv_2502_19923.lean`](Papers/arxiv_2502_19923/) — root export module importing all
  13 formalization modules.
- [`Defs.lean`](Papers/arxiv_2502_19923/Defs.lean) — finite rational MDPs (`ReachMDP`), paths, schedulers, reachability
  probabilities, max/min Bellman operators, end components (`IsEndComponent`,
  `HasNoEndComponents`), piecewise affinity (`bellmanOp_isPiecewiseAffineOn` via
  `TauCeti.IsPiecewiseAffineOn`), comparability, tight/leaking actions, and three-valued sign
  abstractions (`Sign3`, `signAbstraction`).
- [`Contraction.lean`](Papers/arxiv_2502_19923/Contraction.lean) — quantitative escape bounds under
  `HasNoEndComponents`, $d$-step Banach contraction, unique fixed points, global VI convergence
  (`Proposition \ref{all-converge}`), non-expansiveness (`Lemma \ref{Phi-lip-like}`), computable
  step bounds, and decidability bounds when $t \neq \mu\Phi$ (`Proposition \ref{t-not-fp}`).
- [`RationalFixedPoint.lean`](Papers/arxiv_2502_19923/RationalFixedPoint.lean) — invertibility of $I - P_\pi$ over $\mathbb{Q}$,
  exact rational fixed-point solver (`computeUniqueFixedPoint`), and discrete grid radius
  $\delta = 1 / (2D)$ separating tight and leaking actions (`Lemma \ref{nbhd-tight}`).
- [`PositionalOpt.lean`](Papers/arxiv_2502_19923/PositionalOpt.lean) — finite-horizon reachability decompositions,
  monotone convergence of VI from $\mathbf{0}$ to $p^{\max}$ and $p^{\min}$, and existence of
  optimal positional schedulers (`Proposition \ref{vi-positional}`).
- [`ArbitraryDim.lean`](Papers/arxiv_2502_19923/ArbitraryDim.lean) — three-valued sign abstraction dynamics below and
  above $\mu\Phi$ (`Lemma \ref{phi-below}`, `Lemma \ref{psi-above}`, `Lemma \ref{abstr-with-tight}`),
  eventual tightness (`Corollary \ref{event-tight}`), $3^d$ pigeonhole orbit bounds, and computable
  BOR decidability for comparable targets (`Proposition \ref{below-decid}`,
  `Proposition \ref{above-decid}`, `Theorem \ref{compar-decid}`) and $t \neq \mu\Phi$
  (`Proposition \ref{t-not-fp}`).
- [`MatrixSemigroup.lean`](Papers/arxiv_2502_19923/MatrixSemigroup.lean) — substochastic product families (`ProductFamily`),
  PFR operators (`pfrMax`, `pfrMin`), BOR-to-PFR reduction inside $U_\delta(\mu\Phi)$
  (`Claim \ref{eps-facts}`, `Proposition \ref{probequiv}`), semigroup characterizations and bounds
  (`Remark \ref{not-just-reach}`), and single-matrix zero-reachability decidability
  (`Proposition \ref{position-dec}`).
- [`TwoDimLines.lean`](Papers/arxiv_2502_19923/TwoDimLines.lean) — two-dimensional product families (`ProductFamily2`),
  projective angle total preorder on $[\pi/2, \pi]$ (`angleLe2`, `angleLt2`), quadrant propagation
  on $Q_2$ and $Q_4$, extremal action rows, and singular matrix kernel lines.
- [`TwoDimDichotomy.lean`](Papers/arxiv_2502_19923/TwoDimDichotomy.lean) — two-step comparability or non-vanishing
  dichotomy for $F_{\max}$ and $F_{\min}$ in dimension two (`Lemma \ref{2d-comp-soon}` and
  `Lemma \ref{2d-comp-soon-min}`, repaired to inclusive disjunction `∨`).
- [`TwoDimDecidability.lean`](Papers/arxiv_2502_19923/TwoDimDecidability.lean) — construction of `tightProductFamily2`,
  local conjugacy on $U_\delta(\mu\Phi)$, and computable decision procedures in dimension two for
  `max`-BOR (`Theorem \ref{2d-efs}`), `min`-BOR (`Theorem \ref{2d-bor-min}`), and 2D mortality.
- [`PolytopeAndMortality.lean`](Papers/arxiv_2502_19923/PolytopeAndMortality.lean) — convex polytope epigraph and hypograph
  characterizations of Bellman operators on $[0, 1]^d$ (`discussion.tex`, Proposition 1, via
  `TauCeti.IsConvexPolyhedron`, `Convex.IsCompactPolyhedron`, and `Convex.IsPolytope`) and
  arbitrary-dimension BOR mortality equivalence and decidability (`discussion.tex:37-43`).
- [`Examples.lean`](Papers/arxiv_2502_19923/Examples.lean) — concrete MDP and product-family formalizations of
  `Example \ref{ex:intro}`, `Example \ref{ex:mdp}`, `Example \ref{fig:mdpLeakingAbove}`,
  `Example \ref{ex:3d}`, and `famEx2d` of `Example \ref{ex:2d}`.
- [`TwoDimExample.lean`](Papers/arxiv_2502_19923/TwoDimExample.lean) — concrete four-state 2D MDP $\mathcal{M}_3$
  (`Figure \ref{fig:2d}`, `Example \ref{ex:2d}`), verification of its fixed point $(5/6, 5/6)$ and
  two-step quadrant-crossing trajectory, and identification with `famEx2d`.
- [`Errata.lean`](Papers/arxiv_2502_19923/Errata.lean) — standard-Lean-axiom counterexamples refuting the literal
  exclusive-or claims of `Lemma \ref{2d-comp-soon}` and `Lemma \ref{2d-comp-soon-min}` on both
  `ProductFamily2` and a 2D no-end-component MDP inside $U_\delta(\mu\Phi)$.

## Formalization Notes

1. **Exclusive-or phrasing in the two-dimensional dichotomy (`Lemma \ref{2d-comp-soon}`,
   `2d-case.tex:71-81`, and `Lemma \ref{2d-comp-soon-min}`, `2d-case.tex:266-276`, `arXiv:2502.19923v3`)**

   - **Compiled statement**: Both lemmas assert that for every substochastic $2 \times 2$ product
     family $F \in \{F_{\max}, F_{\min}\}$ and initial vector $\varepsilon \in \mathbb{R}^2$,
     *"Exactly one of the two statements holds"*:
     1. $F^n(\varepsilon) \neq \mathbf{0}$ for all $n \ge 0$, or
     2. $F^2(\varepsilon)$ is componentwise comparable with $\mathbf{0}$.
   - **Discrepancy**: The exclusive-or (*"Exactly one"*) assertion is false as written because
     both conditions (1) and (2) can hold simultaneously, even when the initial vector
     $\varepsilon$ is incomparable with $\mathbf{0}$ ($\varepsilon \bowtie \mathbf{0}$) and lies
     inside the tight-action neighborhood $U_\delta(\mu\Phi)$ of a finite rational two-state MDP
     with no end components.
   - **Counterexample (`Papers/arxiv_2502_19923/Errata.lean`)**:
     Let $\mathcal{F}$ be the single-matrix substochastic product family `famXorErratum` with row
     sets $\mathcal{F}_1 = \{(1/3, 1/3)\}$ and $\mathcal{F}_2 = \{(1/4, 1/4)\}$, and take the
     incomparable vector $\varepsilon = (-1/2, 3/4)$ (`epsXorErratumRat`). Then:
     $$F(\varepsilon) = \left(\frac{1}{12},\, \frac{1}{16}\right) > \mathbf{0},$$
     and by positivity of the rows, $F^n(\varepsilon) > \mathbf{0}$ (hence $F^n(\varepsilon) \neq
     \mathbf{0}$) for all $n \ge 1$, while $F^0(\varepsilon) = (-1/2, 3/4) \neq \mathbf{0}$ and
     $F^2(\varepsilon) = (7/144, 7/192) \ge \mathbf{0}$ is comparable with $\mathbf{0}$. Because
     $F_{\max} = F_{\min}$ on this single-matrix family, this witnesses the violation of `Xor` for
     both lemmas (`not_xor_2d_comp_soon_max`, `not_forall_xor_2d_comp_soon_max`,
     `not_xor_2d_comp_soon_min`, `not_forall_xor_2d_comp_soon_min`), supported by the standing
     non-vacuity witness `famXorErratum_nonvacuity`. Moreover, the four-state no-end-component MDP
     `mdpXorErratum` with $\mu\Phi_{\max} = \mu\Phi_{\min} = (1/2, 1/2)$ and initial vector
     `sXorErratumRat = (31/64, 67/128)` inside $U_\delta(\mu\Phi)$ ($\delta = 1/32$) realizes the
     same phenomenon directly at the MDP level (`not_xor_mdpXorErratum_max`,
     `not_xor_mdpXorErratum_min`). All counterexample proofs use strictly standard Lean axioms.
   - **Repair (`Papers/arxiv_2502_19923/TwoDimDichotomy.lean`)**: Replace *"Exactly one of the
     two statements holds"* (`Xor`) by inclusive disjunction ($\vee$), proved in
     `pfrMax2_eventually_comparable_or_never_zero` and
     `pfrMin2_eventually_comparable_or_never_zero`. Inclusive disjunction is precisely what the
     proofs of `Lemma \ref{2d-comp-soon}` and `Lemma \ref{2d-comp-soon-min}` establish (see e.g.
     `2d-case.tex:163-164`) and is sufficient for the downstream decidability algorithms
     `Theorem \ref{2d-efs}` and `Theorem \ref{2d-bor-min}` in `TwoDimDecidability.lean`:
     whenever $F^2(\varepsilon)$ is incomparable with $\mathbf{0}$, branch (1) guarantees that
     $\mathbf{0}$ is never reached; whenever $F^2(\varepsilon)$ is comparable with $\mathbf{0}$,
     the comparable-case decision procedure (`Theorem \ref{compar-decid}`) resolves reachability
     regardless of whether $\mathbf{0}$ is reached.
