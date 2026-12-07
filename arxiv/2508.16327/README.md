# Singular Functions Obtained via Random Function Iteration

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Singular functions obtained via random function iteration* (`arXiv:2508.16327v1`) by Cristian Mitrea and Alef E. Sterk, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Singular functions obtained via random function iteration*
- **Author(s)**: Cristian Mitrea, Alef E. Sterk
- **Copyright**: Copyright © 2025 Cristian Mitrea, Alef E. Sterk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.16327 (`arXiv:2508.16327v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, numbered lemmas, theorems, equations, and examples in Sections 1–3 of `arXiv:2508.16327v1` are formalized in `namespace Papers.arxiv_2508_16327` with zero `sorry` placeholders and verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical graph plots in Figures 1–4 and informal open questions in Section 4 are not theorems of the source paper.

## Module Map

- [`Papers/arxiv_2508_16327.lean`](Papers/arxiv_2508_16327/): Top-level barrel module re-exporting all six formalization modules.
- [`Papers/arxiv_2508_16327/BernoulliShift.lean`](Papers/arxiv_2508_16327/BernoulliShift.lean): Section 2.1 — binary sequence space $\Omega = \{0, 1\}^{\mathbb{N}}$, Bernoulli product measures $\mathbb{P}_p$, cylinder sets (Equation (2)), one-sided Bernoulli shift measure preservation, and Lemma 2.1.
- [`Papers/arxiv_2508_16327/RandomIteration.lean`](Papers/arxiv_2508_16327/RandomIteration.lean): Section 2.2 — standing monotonicity and slope conditions `(A1)–(A3)` (`IsRfiPair`), reflection symmetry `(A4)` (`IsSymmetricRfiPair`), random trajectory $x_n(x_0, \omega)$ (Equation (3)), escape/trapping trichotomy (Lemma 2.2), monotonicity and bit-flip reflection symmetry (Lemma 2.3), measurability of escape and trapping events (Lemma 2.4), and almost-sure escape probabilities (Lemma 2.5).
- [`Papers/arxiv_2508_16327/EscapeProbability.lean`](Papers/arxiv_2508_16327/EscapeProbability.lean): Section 2.3 — escape probability function $F_p$, functional equation and symmetry properties (Theorem 2.1), constancy plateaus $C_n$ (Equations (4)–(5)), Bellman averaging operator $T$ on bounded continuous functions, contraction mapping on $\mathcal{V}$, exponential convergence of $F_{p,k} = T^k F_{p,0}$, and continuity of $F_p$.
- [`Papers/arxiv_2508_16327/CantorExamples.lean`](Papers/arxiv_2508_16327/CantorExamples.lean): Section 1 (Equation (1)) and Section 3.1 — ternary-series Cantor function, affine RFI family (Equation (6)), Lebesgue measure $\mathrm{Leb}(C_n) = (b - a)(1 - (b - a))^n$, almost-everywhere zero derivative for $a < b$, Chalice's characterization (Theorem 3.1), and identification of $F_{1/2}$ at $(a, b) = (1/3, 2/3)$ with `TauCeti.cantorFunction`.
- [`Papers/arxiv_2508_16327/LebesgueSingular.lean`](Papers/arxiv_2508_16327/LebesgueSingular.lean): Section 3.2 — symmetric dyadic affine RFI family ($a = b = 1/2$), piecewise linear identity at $p = 1/2$, dyadic increment scaling, strict monotonicity and absence of constancy intervals on $[0, 1]$ for $0 < p < 1$, and almost-everywhere zero derivative for $p \neq 1/2$.
- [`Papers/arxiv_2508_16327/MinkowskiQuestionMark.lean`](Papers/arxiv_2508_16327/MinkowskiQuestionMark.lean): Section 3.3 — piecewise Möbius/linear RFI family (Equation (7)), verification of `(A1)–(A4)` with $s = 2$, functional equations at $p = 1/2$, Stern–Brocot/Farey construction of Minkowski's question mark function, and identification of $F_{1/2}$ with Minkowski's question mark function.
- `## Formalization Notes`: Formalization notes log for `arXiv:2508.16327v1` (`None.`).
