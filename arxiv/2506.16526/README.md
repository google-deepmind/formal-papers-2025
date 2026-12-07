# Upper and Lower Solution Method for Regular Discrete Second-Order Single-Variable BVPs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the regular discrete second-order boundary value problem and upper/lower
solution existence theorem from `arXiv:2506.16526`.

## Formalization Notes

Source file audited: `arxiv_version.tex` (`arXiv:2506.16526`,
published in *PUMP J. Undergrad. Res.* **9** (2026), 198–211, DOI `10.46787/pump.v9i.6129`).

The main existence result (Theorem `\ref{Theorem}`) holds as stated
under all hypotheses **(A1)**–**(A3)** and lower/upper solution conditions. Two intermediate
statements in Section 4 require minor repairs to hold under the paper's standing assumptions.

### 1. Function Space $E$ and Norm $\|u\|$ (Section 4, Step 2, lines 304–321)

- **Source statement**: Step 2 defines
  $$
    E := \{u : [0, T + 2] \to \mathbb{R} \mid u^\Delta(0) = 0,\ u(T + 2) = c\,g(T + 2)\},
    \qquad
    \|u\| := \max\{u(t) : t \in [1, T + 1]\},
  $$
  where $c > 0$ and $g : [0, T + 2] \to \mathbb{R}^+$ by **(A3)**, and states in a Lemma that
  $\langle E, \|u\| \rangle$ is a Banach space.
- **Note**:
  1. Because $c > 0$ and $g(T + 2) > 0$, the zero function satisfies $0(T + 2) = 0 \neq c\,g(T + 2)$
     and hence $0 \notin E$; likewise $E$ is not closed under addition or scalar multiplication, so
     $E$ is an affine subspace rather than a linear vector space.
  2. The functional $\|u\| = \max\{u(t) : t \in [1, T + 1]\}$ omits absolute values, so it can take
     strictly negative values on $E$ and vanishes on nonzero functions in the associated homogeneous
     linear subspace $E_0 = \{u : [0, T + 2] \to \mathbb{R} \mid u^\Delta(0) = 0,\ u(T + 2) = 0\}$.
- **Compiling counterexamples**: `Papers.arxiv_2506_16526.erratum_space_not_linear` and
  `Papers.arxiv_2506_16526.erratum_unsigned_max_not_norm` in
  [`Papers/arxiv_2506_16526/ErrataWitnesses.lean`](Papers/arxiv_2506_16526/ErrataWitnesses.lean) (with $T = 0$, $g \equiv 1$,
  $c = 1$, satisfying **(A3)**).
- **Formalized statement**: `Papers.arxiv_2506_16526.solutionDirSubmodule` ($E_0$) is a finite-dimensional real
  Banach space under $\|u\|_{E_0} = \max_{t \in [1, T + 1]} |u(t)|$, which coincides with the
  ambient supremum norm on `Fin (T + 3) → ℝ`
  (`Papers.arxiv_2506_16526.norm_eq_sup'_of_mem_solutionDirSubmodule`), and `Papers.arxiv_2506_16526.solutionAffineSet` ($E$)
  is a closed convex affine translate of $E_0$ (`Papers.arxiv_2506_16526.isClosed_solutionAffineSet`,
  `Papers.arxiv_2506_16526.convex_solutionAffineSet`) in [`Papers/arxiv_2506_16526/Operator.lean`](Papers/arxiv_2506_16526/Operator.lean).

### 2. Ball Invariance Radius Bound (Section 4, Step 3, lines 332–336)

- **Source statement**: Given $|\tilde{h}(t, x, y)| \le M$ on $[1, T + 1] \times \mathbb{R}^2$,
  Step 3 asserts that if $r \ge \sum_{s=1}^{T+1} s\,M$, then
  $\mathcal{T}(\overline{B(r)}) \subseteq \overline{B(r)}$.
- **Note**: Equation `\eqref{t_operator}` defines
  $$
    (\mathcal{T} u)(t) = c\,g(T + 2) +
      \sum_{s=t}^{T+1} \sum_{i=1}^s \tilde{h}(i, u(i), u^\Delta(i - 1)),
  $$
  which includes the additive boundary term $c\,g(T + 2) > 0$. When $c\,g(T + 2)$ exceeds the
  margin between $r$ and $\sum_{s=1}^{T+1} s\,M$, $\mathcal{T} u$ need not remain in
  $\overline{B(r)}$.
- **Compiling counterexample**: `Papers.arxiv_2506_16526.erratum_radius_bound_insufficient` in
  [`Papers/arxiv_2506_16526/ErrataWitnesses.lean`](Papers/arxiv_2506_16526/ErrataWitnesses.lean): taking $T = 0$, $c = 1$,
  $h \equiv 1$, $g \equiv 10$, $\alpha \equiv 0$, $\beta = (20, 20, 10)$, and $M = 2$ satisfies
  every standing assumption **(A1)**–**(A3)**, lower/upper solution condition, $\alpha \le \beta$,
  and $|\tilde{h}| \le M$, yet for $r = \sum_{s=1}^1 s\,M = 2$, the function $u = (0, 0, 10) \in E$
  satisfies $\max_{t \in [1, 1]} |u(t)| = 0 \le r$ while $|(\mathcal{T} u)(1)| = 11 > r$.
- **Formalized statement**: Including the boundary contribution in the radius bound
  $r \ge c\,g(T + 2) + \sum_{s=1}^{T+1} s\,M$ ensures that
  `Papers.arxiv_2506_16526.solutionOp` maps $E \cap \overline{B}_r(0)$ continuously into itself
  (`Papers.arxiv_2506_16526.solutionOp_mapsTo_closedBall`), yielding a fixed point by Brouwer's fixed-point
  theorem (`Papers.arxiv_2506_16526.exists_fixedPt_solutionOp` in
  [`Papers/arxiv_2506_16526/Operator.lean`](Papers/arxiv_2506_16526/Operator.lean)).

### Formalization Notes

- **Boundary tie in Step 5 (line 412)**: When $v(t) = u(t) - \beta(t)$ attains its maximum on
  $[0, T + 2]$ at $\ell_0 = 0$ (which can occur when $\beta^\Delta(0) = 0$ so $v(0) = v(1)$), the
  boundary inequalities $u^\Delta(0) = 0$ and $\beta^\Delta(0) \le 0$ give $v(0) \le v(1)$, so
  $\ell = 1 \in [1, T + 1]$ also attains the maximum. `Papers.arxiv_2506_16526.auxSolution_le_upper` and
  `Papers.arxiv_2506_16526.lower_le_auxSolution` select $\ell = 1$ whenever $\ell_0 = 0$.
- **Minor typographical slips**: In `arxiv_version.tex`, line 121 writes $\{0, 2, \dots, T, T+2\}$
  for $\{0, 1, \dots, T+2\}$, line 283 writes $(x, y) \in \mathbb{R}$ for
  $(x, y) \in \mathbb{R}^2$, line 297 writes $\alpha(t) \le t \le \beta(t)$ for
  $\alpha(t) \le u(t) \le \beta(t)$, and lines 356 and 369–370 contain minor index/label slips in
  the displayed induction steps of Step 4.

## Source & Attribution

- **Title**: Upper and Lower Solution Method for Regular Discrete Second-Order Single-Variable BVPs
- **Author(s)**: Shalmali Bandyopadhyay, Kyle Byassee, and Curt Lynch
- **Copyright**: Copyright © 2025 Shalmali Bandyopadhyay, Kyle Byassee, and Curt Lynch (retained
  by the authors under the CC BY 4.0 license).
- **Source**: [arXiv:2506.16526v1](https://arxiv.org/abs/2506.16526)
  (`https://arxiv.org/abs/2506.16526`), published in *PUMP J. Undergrad. Res.* **9** (2026),
  198–211, DOI `10.46787/pump.v9i.6129`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legalcode:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: In accordance with Section 5 of the CC BY 4.0 license
  (`https://creativecommons.org/licenses/by/4.0/legalcode`), the original work and adapted
  formalization are provided without warranties of any kind.
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2506_16526/`,
  `Papers/arxiv_2506_16526.lean`, and `README.md`) is an AI-generated Lean 4
  formalization adapted from the source preprint above, translating and formalizing its
  mathematical definitions, auxiliary constructions, and existence proofs in Lean 4.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

This formalization covers all definitions, remarks, intermediate steps (Steps 1–5), and the main
existence theorem of
`arxiv_version.tex` (`arXiv:2506.16526`), together with the
positive-solution corollary when the lower solution is positive on $[1, T + 1]$. Fixed-point
existence is derived via Brouwer's fixed-point theorem from
`TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint`.

Two statement discrepancies in Section 4 (Steps 2 and 3) are documented with compiling
counterexamples in [`Papers/arxiv_2506_16526/ErrataWitnesses.lean`](Papers/arxiv_2506_16526/ErrataWitnesses.lean) and
[Formalization Notes](#formalization-notes), and proved in amended form in
[`Papers/arxiv_2506_16526/Operator.lean`](Papers/arxiv_2506_16526/Operator.lean).

## Section-to-Module Mapping

| Source Section | Contents | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2 | Discrete intervals $\mathbb{T}, \mathbb{T}^\circ$ and forward differences $u^\Delta, u^{\Delta\Delta}$ | [`Preliminaries.lean`](Papers/arxiv_2506_16526/Preliminaries.lean) | `Papers.arxiv_2506_16526.discreteDomain`, `Papers.arxiv_2506_16526.discreteInterior`, `Papers.arxiv_2506_16526.deltaDeriv`, `Papers.arxiv_2506_16526.secondDeltaDeriv` |
| Section 3 | BVP `\eqref{Problem}`, positive solutions, lower/upper solutions `\eqref{alpha}`, `\eqref{beta}` | [`Problem.lean`](Papers/arxiv_2506_16526/Problem.lean) | `Papers.arxiv_2506_16526.IsBVPSolution`, `Papers.arxiv_2506_16526.IsPositiveBVPSolution`, `Papers.arxiv_2506_16526.IsLowerSolution`, `Papers.arxiv_2506_16526.IsUpperSolution`, `Papers.arxiv_2506_16526.lower_le_upper_on_domain` |
| Section 4, Step 1 | Truncation `\eqref{sigma}`, modified nonlinearity `\eqref{h_tilde}`, global bound `\eqref{extreme_value}`, auxiliary problem `\eqref{regular_problem}` | [`Auxiliary.lean`](Papers/arxiv_2506_16526/Auxiliary.lean) | `Papers.arxiv_2506_16526.sigmaTrunc`, `Papers.arxiv_2506_16526.auxNonlinearity`, `Papers.arxiv_2506_16526.exists_pos_bound_auxNonlinearity`, `Papers.arxiv_2506_16526.IsAuxSolution`, `Papers.arxiv_2506_16526.isBVPSolution_iff_isAuxSolution_of_between` |
| Section 4, Steps 2–4 | Function spaces $E_0, E$, solution operator `\eqref{t_operator}`, Brouwer fixed-point existence, fixed-point equivalence | [`Operator.lean`](Papers/arxiv_2506_16526/Operator.lean) | `Papers.arxiv_2506_16526.solutionDirSubmodule`, `Papers.arxiv_2506_16526.solutionAffineSet`, `Papers.arxiv_2506_16526.solutionOp`, `Papers.arxiv_2506_16526.solutionOp_mapsTo_closedBall`, `Papers.arxiv_2506_16526.exists_fixedPt_solutionOp`, `Papers.arxiv_2506_16526.isFixedPt_solutionOpFun_iff_isAuxSolution` |
| Section 3 & Step 5 | Extremum comparison, Theorem `\ref{Theorem}`, positive solution corollary, concrete witness | [`MainTheorem.lean`](Papers/arxiv_2506_16526/MainTheorem.lean) | `Papers.arxiv_2506_16526.auxSolution_le_upper`, `Papers.arxiv_2506_16526.lower_le_auxSolution`, `Papers.arxiv_2506_16526.exists_solution_between_lower_and_upper`, `Papers.arxiv_2506_16526.exists_positive_solution_between_lower_and_upper`, `Papers.arxiv_2506_16526.exists_positive_bvp_witness` |
| Section 4, Steps 2–3 | Counterexamples for statement discrepancies | [`ErrataWitnesses.lean`](Papers/arxiv_2506_16526/ErrataWitnesses.lean) | `Papers.arxiv_2506_16526.erratum_space_not_linear`, `Papers.arxiv_2506_16526.erratum_unsigned_max_not_norm`, `Papers.arxiv_2506_16526.erratum_radius_bound_insufficient` |
