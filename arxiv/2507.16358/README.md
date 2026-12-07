# Boundary Dynamics of Holomorphic Iterated Function Systems (`arXiv:2507.16358`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Argyrios Christodoulou, *"A note on the boundary dynamics of
holomorphic iterated function systems"* (`Comp_corrected.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Two minor mathematical discrepancies appear in the compiled LaTeX source
`Comp_corrected.tex` (`arXiv:2507.16358v2`, Argyrios Christodoulou,
*"A note on the boundary dynamics of holomorphic iterated function systems"*). Neither affects the
truth of the main results (`Claim \ref{claim1}`, `Claim \ref{claim2}`, or `Theorem \ref{mainprop}`),
which are formalized in full without alteration. Both items are accompanied by compiling
counterexamples and amended statements in `Papers/arxiv_2507_16358/Errata.lean`.

### 1. Extra $(2\pi)^{-1}$ Normalization Factor in the Hardy $H^2$ Norm Formula

- **Compiled Location**: `Comp_corrected.tex`, Section 2.1,
  equations `(2.1)` and `(2.2)` (lines 123 and 129).
- **Note**: Line 125 defines $\ell$ as the normalized Lebesgue *probability* measure on the
  unit circle $\mathbb{T}$, while lines 123 and 129 write
  $$\|f\|_2 = \left(\frac{1}{2\pi}\int_{\mathbb{T}} |f(\zeta)|^2 \,\mathrm{d}\ell(\zeta)\right)^{1/2}.$$
  With the extra factor $(2\pi)^{-1}$ in front of an integral already taken against the probability
  measure $\ell$, the constant function $f \equiv 1$ satisfies
  $(2\pi)^{-1}\int_{\mathbb{T}} |1|^2\,\mathrm{d}\ell = (2\pi)^{-1} \neq 1$, contradicting the
  Littlewood--Paley identity `(2.3)` ($\|1\|_2^2 = |1|^2 + 0 = 1$) and the boundary norm identity
  used in Section 3 (lines 396--397), where $\int_{\mathbb{T}} |g(\zeta)|^2\,\mathrm{d}\ell(\zeta) = \|g\|_2^2$.
- **Counterexample & Repair (`Papers/arxiv_2507_16358/Errata.lean`)**:
  - `Papers.arxiv_2507_16358.erratum_hardy_norm_factor_counterexample` proves
    `(2 * π)⁻¹ * ∫ _, ‖(1 : ℂ)‖ ^ 2 ∂unitCircleMeasure ≠ ‖DiskHardySpace.monomial 2 0‖ ^ 2`.
  - `Papers.arxiv_2507_16358.repaired_hardy_norm_boundary_identity` proves the corrected identity
    `‖f‖ ^ 2 = ∫ ζ, ‖innerRadialMap f ζ‖ ^ 2 ∂unitCircleMeasure` for every bounded
    `f : Complex.DiskHardySpace 2`.

### 2. Derivative Index Mismatch in $\ell(e_{k-1}(E_k))$

- **Compiled Location**: `Comp_corrected.tex`, Section 3, line 273.
- **Note**: For $k \ge 2$, line 273 writes
  $$\ell(e_{k-1}(E_k)) = \int_{E_k} |e_k'(\zeta)| \,\mathrm{d}\ell(\zeta),$$
  evaluating the Jacobian of $e_k$ instead of $e_{k-1}$ (and leaving $e_0$ undefined at $k = 1$).
  Because $e_{k-1}(\zeta) = (a_{k-1} - \zeta)/(1 - \overline{a_{k-1}}\zeta)$ with $|a_{k-1}| < 1/2$,
  the change-of-variables identity on $\mathbb{T}$ is
  $$\ell(e_{k-1}(E_k)) = \int_{E_k} |e_{k-1}'(\zeta)| \,\mathrm{d}\ell(\zeta) \ge \frac{3}{16}\,\ell(E_k),$$
  since $|e_{k-1}'(\zeta)| = (1 - |a_{k-1}|^2)/|1 - \overline{a_{k-1}}\zeta|^2 \ge (3/4)/(3/2)^2 = 1/3 > 3/16$.
  For distinct $a_{k-1} = 1/4$ and $a_k = -1/4$ (both with modulus $1/4 < 1/2$) on the open right
  semicircle $E_k = \{\zeta \in \mathbb{T} : \operatorname{Re}\zeta > 0\}$, $|e_k'(\zeta)| < 15/17 < |e_{k-1}'(\zeta)|$
  everywhere on $E_k$, so $\ell(e_{k-1}(E_k)) \neq \int_{E_k} |e_k'(\zeta)|\,\mathrm{d}\ell(\zeta)$.
- **Counterexample & Repair (`Papers/arxiv_2507_16358/Errata.lean`)**:
  - `Papers.arxiv_2507_16358.erratum_mobius_jacobian_index_counterexample` proves
    `unitCircleMeasure (mobiusInvolution (1 / 4) '' E) ≠ ENNReal.ofReal (∫ ζ in E, ‖deriv (mobiusInvolution (-1 / 4)) ζ‖ ∂unitCircleMeasure)`
    on `E = {ζ ∈ unitCircleSet | 0 < ζ.re}`.
  - `Papers.arxiv_2507_16358.repaired_mobius_jacobian_index` proves
    `(3 / 16 : ℝ) ≤ ‖deriv (mobiusInvolution a) ζ‖` on `unitCircleSet` and
    `ENNReal.ofReal (3 / 16) * unitCircleMeasure E ≤ unitCircleMeasure (mobiusInvolution a '' E)`
    whenever `‖a‖ ≤ 1 / 2`.

## Source & Attribution

- **Title**: *A note on the boundary dynamics of holomorphic iterated function systems*
- **Author / Creator**: Argyrios Christodoulou (Department of Mathematics, Aristotle University of
  Thessaloniki)
- **Source & Publication**: [`arXiv:2507.16358`](https://arxiv.org/abs/2507.16358)
  (`Comp_corrected.tex`, matching the revised manuscript published in
  *Mathematical Proceedings of the Cambridge Philosophical Society*, 2026,
  DOI [`10.1017/s0305004126102084`](https://doi.org/10.1017/s0305004126102084))
- **Copyright Notice**: Copyright © 2026 Argyrios Christodoulou.
- **License**: Creative Commons Attribution 4.0 International
  ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); legal code at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Warranty Disclaimer**: As provided in Section 5 of the CC BY 4.0 license, the original work and
  this adapted formalization are provided as-is without warranties of any kind.
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4
  formalization and accompanying documentation adapted from the original LaTeX manuscript by
  translating mathematical definitions, theorems, and proofs into machine-checked Lean 4 code.
- **Non-Endorsement**: No endorsement of this Lean 4 formalization by Argyrios Christodoulou or
  the publisher is implied.

## Scope

- All declarations in `Papers/arxiv_2507_16358/` reside inside `namespace Papers.arxiv_2507_16358`
  and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Formalizes every numbered theorem, lemma, claim, and proof step in `Comp_corrected.tex`:
  - Interior stability theorem for left iterated function systems (`Theorem \ref{thm: stability}`,
    Christodoulou–Short 2021) and the Vitali–Porter tail-convergence reduction;
  - Littlewood's inequality, the Hardy $H^2$ Nevanlinna change-of-variables identity, and
    Shapiro's measure lemma (`Lemma \ref{shlemma}`);
  - Sparse-subsequence extraction (`\eqref{dk}`) and recursive involutive Möbius normalization
    (`\eqref{assumption 1}`–`\eqref{measure}`, `\eqref{Fm}`);
  - Uniform boundary-annulus Nevanlinna decay (`Claim \ref{claim1}`), uniform strict contraction of
    $C_{\widetilde{\phi}_k}|_{H_0^2}$ (`Claim \ref{claim2}`), and almost-everywhere radial
    boundary convergence (`Theorem \ref{mainprop}`), together with an explicit non-vacuity witness
    with interior attracting fixed point $z_0 = 1 / 2 \neq 0$;
  - Compiling counterexamples and amended statements for two minor formula discrepancies in
    `Comp_corrected.tex` (documented in `## Formalization Notes`).

## Module Map

- [`Papers/arxiv_2507_16358.lean`](Papers/arxiv_2507_16358/): Root export module.
- [`Papers/arxiv_2507_16358/Normalization.lean`](Papers/arxiv_2507_16358/Normalization.lean):
  - `isHolomorphicSelfMap`, `isInnerSelfMap` (Section 1–2);
  - `stability_leftIFS` (`Theorem \ref{thm: stability}`);
  - `tendstoLocallyUniformlyOn_tailLeftIFS_zero` (Vitali–Porter tail convergence for non-constant
    holomorphic self-maps);
  - `exists_shrunk_subseq_bound` (measurable shrinking `\label{dk}` on sets of positive $\limsup$
    measure);
  - `mobiusInvolution_norm_le_four_fifths`, `mobiusInvolution_unitCircleMeasure_ge`;
  - `NormalizedIFS`, `exists_normalizedIFS` (recursive involutive Möbius normalization
    `\eqref{assumption 1}`–`\eqref{measure}`, `\eqref{Fm}`).
- [`Papers/arxiv_2507_16358/ClaimsAndMain.lean`](Papers/arxiv_2507_16358/ClaimsAndMain.lean):
  - `claim1_nevanlinna_bound` (`Claim \ref{claim1}`);
  - `shapiro_measure_lemma` (`Lemma \ref{shlemma}`);
  - `hardyZeroSubmodule`, `restrictCompOpZero`, `claim2_compOp_norm_bound` (`Claim \ref{claim2}`);
  - `mainprop` (`Theorem \ref{mainprop}`);
  - `mainprop_nonvacuity_witness` (non-degenerate witness with $z_0 = 1/2$ and $E_k = \mathbb{T}$).
- [`Papers/arxiv_2507_16358/Errata.lean`](Papers/arxiv_2507_16358/Errata.lean):
  - `erratum_hardy_norm_factor_counterexample`, `repaired_hardy_norm_boundary_identity`;
  - `erratum_mobius_jacobian_index_counterexample`, `repaired_mobius_jacobian_index`.

## Reusable `PaperLib` Modules

- [`PaperLib/Analysis/Complex/DiskSpace/NevanlinnaComposition.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/DiskSpace/NevanlinnaComposition.lean):
  multiplicity-weighted Nevanlinna counting function, Fatou upper bound, Littlewood's inequality,
  Hardy $H^2$ change-of-variables formula, boundary $L^2$ norm identity, and Shapiro's measure
  lemma.
- [`PaperLib/Analysis/Complex/WolffDenjoyStability.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/WolffDenjoyStability.lean):
  `Complex.leftIFS` API and the Christodoulou–Short interior stability theorem (`Theorem
  \ref{thm: stability}`).
