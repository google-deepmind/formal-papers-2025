# Recurrence Relations for Harmonic and Derangement Numbers (`arXiv:2509.10404`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Taekyun Kim, Dae San Kim, JongKyum Kwon, and Kyo-Shin Hwang, *Recurrence relations for harmonic and derangement numbers* (`arXiv:2509.10404`).

## Source & Attribution

- **Title**: *Recurrence relations for harmonic and derangement numbers*
- **Author(s)**: Taekyun Kim, Dae san Kim, Jongkyum Kwon, Kyo-Shin Hwang (spelled Taekyun Kim, Dae San Kim, JongKyum Kwon, Kyo-Shin Hwang in the source `.tex`)
- **Copyright**: Copyright © 2025 Taekyun Kim, Dae san Kim, Jongkyum Kwon, Kyo-Shin Hwang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.10404 (`arXiv:2509.10404v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, generating functions, classical limits, intermediate identities, and main recurrence theorems (Theorems 2.1, 2.2, and 2.3, together with their hyperharmonic and degenerate hyperharmonic corollaries) from Sections 1 and 2 of `arXiv:2509.10404`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In the unnumbered degenerate hyperharmonic identity following Theorem 2.3, division by $\binom{\lambda - 1}{m}$ carries the non-vanishing domain condition $\binom{\lambda - 1}{m} \neq 0$ (i.e., $\lambda \notin \{1, \dots, m\}$).

All statements are formulated on canonical shared carriers from `Mathlib` and `PaperLib`:
- Derangement numbers $D_n$: `numDerangements` (`Mathlib.Combinatorics.Derangements.Finite`)
- Harmonic numbers $H_n$: `harmonic` (`Mathlib.NumberTheory.Harmonic.Defs`)
- Hyperharmonic numbers $H_n^{(r)}$: `Harmonic.hyperharmonic` (`PaperLib.NumberTheory.QHyperharmonic.Defs`)
- Degenerate falling factorials $(x)_{n,\lambda}$ and degenerate exponentials $e_\lambda^x(t)$: `degenerateDescFactorial`, `PowerSeries.degExp`, `Real.degenerateExp` (`PaperLib.Combinatorics.Enumerative.DegenerateStirling`)
- Generalized binomial coefficients and formal power series: `Ring.choose`, `PowerSeries.binomialSeries`, `PowerSeries.invOneSubPow`, `PowerSeries.exp`, `PowerSeries.log`

## Module Structure

| Source Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Top-level export | `Papers/arxiv_2509_10404.lean` | Public re-export of all formalized definitions and theorems |
| Section 1 (`(1)`–`(8)`) | `Papers/arxiv_2509_10404/Defs.lean` | Alternating-sum formula `(1)` and formal EGF `(2)` for $D_n$, formal OGF `(4)` for $H_n$, degenerate logarithm $\log_\lambda(t)$ (`(5)`–`(6)`), degenerate harmonic numbers $H_{n,\lambda}$ `(7)`, and formal generating series `(8)` |
| Section 1 (`(12)`–`(13)`) | `Papers/arxiv_2509_10404/DegenerateHyperharmonic.lean` | Degenerate hyperharmonic numbers $H_{n,\lambda}^{(r)}$ `(12)`, specialization at $\lambda = 0$ to `Harmonic.hyperharmonic`, formal generating series for $H_{n,\lambda}^{(r)}$, and Conway–Guy-type binomial identity `(13)` |
| Section 1 (analytic & limits) | `Papers/arxiv_2509_10404/GeneratingSeries.lean` | Real-analytic generating functions (`HasSum` on $\lvert t \rvert < 1$) for $D_n$, $H_n$, $H_n^{(r)}$, $\log_\lambda(1+t)$, $H_{n,\lambda}$, and $H_{n,\lambda}^{(r)}$, plus $\lambda \to 0$ classical limits |
| Section 2 (`(14)`, Theorem 2.1) | `Papers/arxiv_2509_10404/DerangementRecurrence.lean` | Bivariate formal Taylor-shift generating series derivation `(14)` and recurrence relation for $D_{m+n}/n!$ (Theorem 2.1) |
| Section 2 (`(15)`, Theorem 2.2) | `Papers/arxiv_2509_10404/HarmonicRecurrence.lean` | Bivariate formal generating series derivation `(15)`, recurrence relation for $\binom{m+n}{m}H_{n+m}$ (Theorem 2.2), and hyperharmonic sum representation for $H_n^{(m+1)}$ |
| Section 2 (`(16)`–`(17)`, Theorem 2.3) | `Papers/arxiv_2509_10404/DegenerateHarmonicRecurrence.lean` | Bivariate formal generating series derivations `(16)`–`(17)`, recurrence relation for $\binom{n+m}{n}H_{n+m,\lambda}$ (Theorem 2.3), degenerate hyperharmonic formula for $H_{n,\lambda}^{(m+1)}$, and joint intended-domain non-vacuity and sharpness witnesses |
