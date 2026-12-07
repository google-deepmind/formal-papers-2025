# Formalization of *A Multi-Body Dobrushin--Sokal Criterion -- Part I* (`arXiv:2508.12078v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement and proof discrepancies observed in the compiled LaTeX source
`multibody-dobrushin-i-arxiv.tex` of Jan Philipp Neumann,
*A Multi-Body Dobrushin--Sokal Criterion -- Part I* (`arXiv:2508.12078v1`), together with
formalized counterexamples and amended formulations.

### 1. Generalized fundamental identity (Section 3.2, lines 251–255)

- **Source statement**: For $\Lambda_1, \Lambda_2 \Subset \mathbb{X}$ described as *"preferably
  disjoint"*, the preprint states
  $$Z(\Lambda_1 \cup \Lambda_2 \mid B) = \sum_{X \subseteq \Lambda_1} Z(X, \Lambda_2 \mid B).$$
- **Note**: Disjointness of $\Lambda_1$ and $\Lambda_2$ is necessary rather than merely
  preferable. Whenever $\Lambda_1 \cap \Lambda_2 \neq \varnothing$, configurations meeting
  $\Lambda_1 \cap \Lambda_2$ are counted multiple times on the right-hand side.
- **Formalized counterexample**: `Papers.arxiv_2508_12078.fundamental_identity_general_counterexample`
  in `Papers/arxiv_2508_12078/PartitionFunction.lean` takes $\mathbb{X} = \mathrm{Fin}\,1$,
  $\Lambda_1 = \Lambda_2 = \{0\}$, $B = \varnothing$, $z \equiv 1$, and $W \equiv 1$, giving
  $Z(\{0\} \cup \{0\} \mid \varnothing) = 2 \neq 3 = \sum_{X \subseteq \{0\}} Z(X, \{0\} \mid \varnothing)$.
- **Amended statements**: `condPartitionFunction_union_of_disjoint` establishes the identity
  under `Disjoint Λ₁ Λ₂`, and `condPartitionFunction_union` establishes the unconditional identity
  $Z(\Lambda_1 \cup \Lambda_2 \mid B) = \sum_{X \subseteq \Lambda_1} Z(X, \Lambda_2 \setminus \Lambda_1 \mid B)$.

### 2. Intermediate non-vanishing step in the proof of `\label{prop:step-3-factorisation}` (Section 4.3, line 468)

- **Source proof step**: Assuming $Z(\Lambda) \neq 0$, $z(x)W(\{x\}) \neq 0$, and
  $Z_X(\Lambda \setminus \{x'\} \mid X'_{\prec x'}) \neq 0$ and
  $\widehat{z}_X(x', \Lambda \setminus \{x'\} \mid X'_{\prec x'}) \neq -1$ for all
  $X \in \mathbf{E}$ and $x' \in X'$, line 468 deduces $Z_X(\Lambda) \neq 0$ for all
  $X \in \mathbf{E}$ by choosing $x' = \min_\preceq(X')$, in order to invoke
  `\label{lem:step-1-interpolation}` and `\label{cor:step-2-removal}`.
- **Note**: When $X = \{x\}$, the reduced set $X' = \varnothing$ has no minimum element, so
  the hypotheses impose no condition on $X = \{x\}$. If a total order $\preceq$ on $\mathbf{F}(x)$
  places some bond ahead of $\{x\}$, then $Z_{\{x\}}(\Lambda) = 0$ can occur even though all
  hypotheses of `\label{prop:step-3-factorisation}` hold and $\{x\} \in \mathbf{E}(x, \Lambda)$.
- **Formalized counterexample**: `Papers.arxiv_2508_12078.step3_proof_step_counterexample` in
  `Papers/arxiv_2508_12078/EffectiveActivityRecursion.lean` exhibits $\mathbb{X} = \mathrm{Fin}\,2$,
  $x = 0$, $\Lambda = \{1\}$, $z \equiv 1$, $W(\{0\}) = 2$, $W(\{1\}) = 1$, $W(\{0, 1\}) = -1$,
  and the order $\{0, 1\} \prec \{0\}$, where every hypothesis of `\label{prop:step-3-factorisation}`
  holds, $\{0\} \in \mathbf{E}(0, \Lambda)$, and yet $Z_{\{0\}}(\Lambda) = 0$.
- **Amended proof**: The statement of `\label{prop:step-3-factorisation}` itself holds
  unconditionally without additional assumptions (`effectiveActivity_recursion` in
  `Papers/arxiv_2508_12078/EffectiveActivityRecursion.lean`), because for $X = \{x\}$ we have
  $Z_{\{x\}}(\Lambda \mid \{x\}) = Z_{\{x\}}(\Lambda)$, so the telescoping expansion of
  $Z(\Lambda \mid \{x\}) / Z(\Lambda)$ only requires $Z_X(\Lambda) \neq 0$ for
  $X \in \mathbf{E}(x, \Lambda) \setminus \{\{x\}\}$.

### 3. Singleton edge case in `\label{cor:criterion-interpolation-stability}` (Section 4.4, lines 549–555)

- **Source statement**: For $X \in \mathbf{F}(x)$ and all $y \in \mathbb{X}$,
  $$\prod_{Y \in \mathbf{F}(y)} \max\bigl\{|W_X(Y)|, 1 + |W_X(Y) - 1|\,\alpha^S \mid \varnothing \neq S \subseteq Y \setminus \{y\}\bigr\}
  \le \prod_{\substack{Y \in \mathbf{F}(y) : \\ x \in Y \Rightarrow Y \preceq X}}
  \max\bigl\{|W(Y)|, 1 + |W(Y) - 1|\,\alpha^S \mid \varnothing \neq S \subseteq Y \setminus \{y\}\bigr\}.$$
- **Note**: At $y = x$, if $\{x\} \prec X$ and $|W(\{x\})| < 1$, then $W_X(\{x\}) = 1$
  contributes a factor of $1$ on the left-hand side, whereas the singleton $Y = \{x\}$ satisfies
  $Y \preceq X$ and contributes the strictly smaller factor $|W(\{x\})| < 1$ on the right-hand side.
- **Formalized counterexample**: `Papers.arxiv_2508_12078.criterion_interpolation_stability_counterexample`
  in `Papers/arxiv_2508_12078/DobrushinCriterion.lean` takes $\mathbb{X} = \mathrm{Fin}\,2$,
  $x = y = 0$, $X = \{0, 1\}$ with $\{0\} \prec \{0, 1\}$, $W(\{0\}) = 0$, $W(S) = 1$ for
  $S \neq \{0\}$, and $\alpha \equiv 0$, yielding left-hand side $\ge 1$ and right-hand side $0$.
- **Formalized statement**: `dobrushinProd_interp_le` establishes the inequality whenever
  $y \neq x$, $X \preceq \{x\}$, or $1 \le |W(\{x\})|$. In the proof of
  `\label{thm:dobrushin-Z-non-zero-finite}`, only the case $y \neq x$ is invoked.

## Source & Attribution

- **Title**: *A Multi-Body Dobrushin-Sokal Criterion -- Part I*
- **Author(s)**: Jan Philipp Neumann
- **Copyright**: Copyright © 2025 Jan Philipp Neumann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.12078 (`arXiv:2508.12078v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of Jan Philipp Neumann's preprint
*A Multi-Body Dobrushin--Sokal Criterion -- Part I* (`arXiv:2508.12078v1`, compiled source
`multibody-dobrushin-i-arxiv.tex`).

Every definition, lemma, proposition, theorem, corollary, and proof from Sections 2 through 6
is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with no additional axioms or external megatheorems. All declarations live in
`namespace Papers.arxiv_2508_12078`, using `Finset 𝕏`, `ℂ`, `ℝ`, `ℝ≥0∞`, and the canonical
`Hypergraph 𝕏` carrier from `Mathlib.Combinatorics.Hypergraph.Basic` and
`PaperLib.Combinatorics.Hypergraph.{Defs,EdgeCover}`.

Three statement/proof discrepancies found in `arXiv:2508.12078v1` are documented with compiling
counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2508_12078.lean`](Papers/arxiv_2508_12078/): top-level umbrella re-exporting all
  12 submodules.
- [`Interaction.lean`](Papers/arxiv_2508_12078/Interaction.lean): monomial weights $f^X$, conditional interactions
  $W(X \mid B)$, Boltzmann factors $\kappa(X)$ and $\kappa(X \mid B)$, conditional multiplicativity, and iterated conditioning (Sections 2, 3.1).
- [`PartitionFunction.lean`](Papers/arxiv_2508_12078/PartitionFunction.lean): pinned and unpinned grand partition functions
  $Z(X, \Lambda \mid B)$, $Z(\Lambda \mid B)$, $Z(\Lambda)$, correlations $R(X, \Lambda \mid B)$,
  effective activities $\widehat{z}(x, \Lambda \mid B)$, pinned-to-boundary conversion, fundamental identities, and single-site correlation formula (Sections 2.1, 3.2–3.3).
- [`InterpolatingInteraction.lean`](Papers/arxiv_2508_12078/InterpolatingInteraction.lean): interpolating interactions
  $W_X$, bond sets $\mathbf{E}(x, \Lambda)$, Step 1 telescoping interpolation, and Step 2 root removal (Sections 4.1–4.2).
- [`EffectiveActivityRecursion.lean`](Papers/arxiv_2508_12078/EffectiveActivityRecursion.lean): multi-site correlation
  factorization, multi-body effective-activity recursion, excised reformulation, and the `Fin 2` counterexample to
  the line-468 proof step (Section 4.3).
- [`DobrushinFactor.lean`](Papers/arxiv_2508_12078/DobrushinFactor.lean): `ENNReal` infinite-product utilities, rescaled
  radius $\alpha = r/(1-r)$, Dobrushin--Sokal factors, infinite products over $\mathbf{F}(x)$, and
  `DobrushinSokalCriterion` (Section 2.2).
- [`DobrushinCriterion.lean`](Papers/arxiv_2508_12078/DobrushinCriterion.lean): conditional stability,
  repaired interpolation stability, and the
  `Fin 2` counterexample at $y = x$ (Section 4.4).
- [`DobrushinZeroFreeness.lean`](Papers/arxiv_2508_12078/DobrushinZeroFreeness.lean): first (inductive) proof of
  `\label{thm:dobrushin-Z-non-zero-finite}` establishing $|\widehat{z}(x, \Lambda)| \le r(x)$,
  $0 < (1 - r)^\Lambda \le |Z(\Lambda)| \le (1 + r)^\Lambda$, and $Z(\Lambda) \neq 0$
  (Sections 2.2, 4.5).
- [`DobrushinApplications.lean`](Papers/arxiv_2508_12078/DobrushinApplications.lean): repulsive pair reduction, local
  stability, summand-wise configuration weight bounds, Kotecký--Preiss-like criterion and its pair specialization, parameter-free
  criterion, pointwise absolutely summable potential
  criterion, and a 3-body non-vacuity witness on `Fin 3` (Sections 2.2–2.3).
- [`HypergraphIndependence.lean`](Papers/arxiv_2508_12078/HypergraphIndependence.lean): pure hard-core interactions,
  correspondence with `Hypergraph 𝕏`, hypergraph independence polynomials, minimal-edge invariance,
  Galvin et al.'s criterion, and optimality of $r = (\Delta + 1)^{-1}$
  (Section 5).
- [`BencsBuysRefinement.lean`](Papers/arxiv_2508_12078/BencsBuysRefinement.lean): hard-core effective-activity recursion, hypergraph contraction and interpolation stability,
  the Bencs--Buys zero-free region theorem, and a 3-uniform non-vacuity
  witness on `Fin 4` (Section 5.1).
- [`KirkwoodSalsburg.lean`](Papers/arxiv_2508_12078/KirkwoodSalsburg.lean): Kirkwood--Salsburg kernel $\gamma(s, N \mid B)$,
  Möbius inversion, finite-volume KS hierarchy, uniqueness, selector-independent
  Picard iteration, Jansen--Kolesnikov
  monotone domination, and the multiplicative ansatz
  $\xi$ (Sections 6.1–6.3).
- [`CoveringBound.lean`](Papers/arxiv_2508_12078/CoveringBound.lean): sign/boundary reduction, covering-sum kernel characterizations, KS recovery of root removal,
  minimal-subcover partition-scheme bound, summed weighted kernel
  bound, Gallavotti--Miracle-Solé exponential bound, and the
  independent Kirkwood--Salsburg proof of `\label{thm:dobrushin-Z-non-zero-finite}` without
  importing `DobrushinZeroFreeness` (Sections 6.4–6.5).

## Verification

Build and inspect the formalization via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2508_12078'
lake exe axioms --module 'Papers.arxiv_2508_12078'
```
