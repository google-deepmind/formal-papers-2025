# Error Analysis of Truncation Legendre Method for Solving Numerical Differentiation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maksym Kyselov, *Error Analysis of Truncation Legendre Method for Solving
Numerical Differentiation* (`arXiv:2506.11529`, 2025).

## Formalization Notes

Source checked: Maksym Kyselov, *Error Analysis of Truncation Legendre Method for Solving Numerical
Differentiation*, `arXiv:2506.11529` (`Legandre_Kyselov_fin.tex`).

None.

## Source & Attribution

- **Title**: *Error Analysis of Truncation Legendre Method for Solving Numerical Differentiation*
- **Author(s)**: Maksym Kyselov
- **Copyright**: Copyright © 2025 Maksym Kyselov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.11529 (`arXiv:2506.11529v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, corollaries, and remarks in `arXiv:2506.11529`
(`Legandre_Kyselov_fin.tex`) are formalized and proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
additional axioms or external theorem postulates.

## Module Overview

### Reusable Library Extensions (`PaperLib`)

- `PaperLib/Analysis/Approximation/NikolskiiUlyanov.lean`: best $L^2([-1, 1])$ algebraic
  polynomial approximation functional (`Approximation.bestL2ApproxIcc`), the $L^2 \to L^\infty$ and
  $L^2 \to L^q$ algebraic Nikol'skii inequalities on $[-1, 1]$ with a sharp extremal witness, and
  the Ditzian–Tikhonov $L^2 \to L^q$ Ul'yanov inequality ($2 < q \le \infty$).

### Paper Formalization (`Papers.arxiv_2506_11529`)

- `Papers/arxiv_2506_11529.lean`: umbrella export importing all modules of the formalization.
- `Papers/arxiv_2506_11529/Defs.lean`: $L^2([-1, 1])$-orthonormal Legendre polynomials
  $\varphi_k$, Fourier–Legendre coefficients, Parseval's identity, $\ell_p$ sequence perturbation
  condition, weighted Wiener spaces and unit balls $W_s^\mu$, and the
  truncated Legendre differentiation operator $\mathcal{D}_N^{(r)}$.
- `Papers/arxiv_2506_11529/LegendreDerivativeBounds.lean`: first-derivative and
  iterated-derivative expansions of $\varphi_k$,
  combinatorial weights $B_k^r$, and uniform and $L^2([-1, 1])$ bounds for
  $\varphi_k^{(r)}$.
- `Papers/arxiv_2506_11529/SummationBounds.lean`: integral comparison bounds for $p$-series,
  weighted Hölder tail estimates for $W_s^\mu$, finite-sum $\ell_p$ perturbation bounds, and
  two-term error balancing under $N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$.
- `Papers/arxiv_2506_11529/LegendreConvergence.lean`: uniform convergence of Fourier–Legendre
  series and termwise differentiated series, $C^r([-1, 1])$
  representative existence under $\mu > 2r - 1/s + 3/2$, and the $L^2([-1, 1])$ derivative
  operator under $\mu > 2r - 1/s + 1/2$.
- `Papers/arxiv_2506_11529/WeightedSobolevPrimitives.lean`,
  `Papers/arxiv_2506_11529/WeightedSobolevForward.lean`,
  `Papers/arxiv_2506_11529/WeightedSobolevConverse.lean`: weighted Sobolev space $L_2^r$ and the
  two-sided characterization $f \in W_2^r \iff \exists f_{\mathrm{rep}} =_{\mathrm{a.e.}} f,\ f_{\mathrm{rep}} \in L_2^r$
  (Remark `\label{Tom}`).
- `Papers/arxiv_2506_11529/UniformError.lean`: Section 2 uniform error estimates — Lemma
  `\label{lemma_BoundErrHCC}`, Lemma `\label{lemma_BoundPertHCC}`, Theorem `\label{Th2}`, and
  Corollary `\label{Cor2}`.
- `Papers/arxiv_2506_11529/L2Error.lean`: Section 3 $L^2([-1, 1])$ error estimates — Lemma
  `\label{lemma_BoundErrHC}`, Lemma `\label{lemma_BoundPertHC}`, Theorem `\label{Th1}`, and
  Corollary `\label{Cor1}`.
- `Papers/arxiv_2506_11529/LqError.lean`: Section 4 $L^q([-1, 1])$ ($2 \le q \le \infty$) error
  estimates — Nikol'skii inequality, Lemma `\label{lemma_Bound1_L_q}`, Lemma
  `\label{lemma_Bound2_L_q}`, Theorem `\label{Th1_L_q}`, Corollary `\label{Cor3}`, Remark
  `\label{comp1}`, and an explicit intended-domain non-vacuity witness.
