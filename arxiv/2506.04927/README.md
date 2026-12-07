# Periodic Solutions for $p(t)$-Liénard Equations with a Singular Nonlinearity of Attractive Type

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Periodic solutions for $p(t)$-Liénard equations with a singular nonlinearity of attractive type* by Petru Jebelean, Jean Mawhin, and Călin Şerban (`arXiv:2506.04927v2`).

## Source & Attribution

- **Title**: *Periodic solutions for p(t)-Lienard equations with a singular nonlinearity of attractive type*
- **Author(s)**: Petru Jebelean, Jean Mawhin, Calin Serban
- **Copyright**: Copyright © 2026 Petru Jebelean, Jean Mawhin, Calin Serban (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.04927 (`arXiv:2506.04927v2`); DOI: https://doi.org/10.1016/j.jde.2026.114620; J. Differential Equations 479 (2026), ID 114620
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, auxiliary boundary value problems, lower and upper solution comparison theorems, main existence theorem, attractive singularity corollary, and inverse-power example from `JeMaSe-arXiv.tex` (`arXiv:2506.04927v2`) are formalized and proved, including a self-contained proof of the scalar García-Huidobro–Manásevich–Mawhin–Tanaka continuation theorem via the Leray–Schauder fixed-point index.

## Formalization Notes

- **Exponent sign in display `\eqref{estim2}` (`JeMaSe-arXiv.tex:265`, `arXiv:2506.04927v2`):** In the proof of `Theorem \ref{thepsilon}`, display `\eqref{estim2}` prints
  $$T^{\frac{p_-}{p_- - 1}} \|u'\|_{L^1} \le \|u'\|_{L^{p_-}} \le R_1,$$
  whereas dividing the preceding Hölder bound $\|u'\|_{L^1} \le T^{\frac{p_- - 1}{p_-}} \|u'\|_{L^{p_-}}$ (`JeMaSe-arXiv.tex:261`) by $T^{\frac{p_- - 1}{p_-}}$ yields $T^{-\frac{p_- - 1}{p_-}} \|u'\|_{L^1} \le \|u'\|_{L^{p_-}}$. Whenever $T > 1$ and $u' \not\equiv 0$, $T^{\frac{p_-}{p_- - 1}} > 1 > T^{-\frac{p_- - 1}{p_-}}$; for example, at $T = 2$, $p(t) \equiv 2$ ($p_- = 2$), $\theta \equiv 0$, $\varepsilon = 1$, and $e(t) = -(\pi^2 + 1)\sin(\pi t)$ ($\overline{e} = 0$), the zero-mean periodic solution $u(t) = \sin(\pi t) \in C_2^1$ of `\eqref{pbepsilon}` satisfies $\|u'\|_{L^1} = 4$ and $\|u'\|_{L^2} = \pi$, giving $T^{\frac{p_-}{p_- - 1}} \|u'\|_{L^1} = 16 > \pi = \|u'\|_{L^2}$ (verified in `Papers.arxiv_2506_04927.erratum_estim2_counterexample`). The sharp repaired inequality is proved in `Papers.arxiv_2506_04927.erratum_estim2_repaired`, and the subsequent step `\eqref{jestu}` (`JeMaSe-arXiv.tex:273`) uses the correct bound $\|u'\|_{L^1} \le T^{\frac{p_- - 1}{p_-}} R_1$, so `Theorem \ref{thepsilon}` holds unmodified.

## Source-to-Lean Correspondence

| Source Reference (`JeMaSe-arXiv.tex`) | Lean Module | Main Declaration(s) |
| :--- | :--- | :--- |
| Section 1, `\eqref{pb1}` (lines 78–91) | `Papers/arxiv_2506_04927/Defs.lean` | `IsPeriodicExponent`, `lienardRhs`, `IsLienardSol` |
| Section 2, notations (lines 149–150) | `Papers/arxiv_2506_04927/Defs.lean` | `pMin`, `pMax`, `supNormIcc` |
| Section 2, Definition `\ref{def1}` & Remark `\ref{remark1}` | `Papers/arxiv_2506_04927/Defs.lean` | `IsCaratheodoryBvpSol`, `isCaratheodoryBvpSol_def`, `isClassicalBvpSol_of_continuousOn` |
| Section 2, Theorem `\ref{thHMMT}` | `Papers/arxiv_2506_04927/Defs.lean` | `continuationTheorem_hmmt` |
| Section 2, Theorem `\ref{thepsilon}` | `Papers/arxiv_2506_04927/AuxiliaryProblems.lean` | `dampedRhs`, `existence_and_bound_damped` |
| Section 2, display `\eqref{estim2}` (line 265) | `Papers/arxiv_2506_04927/MainResult.lean` | `erratum_estim2_counterexample`, `erratum_estim2_repaired` |
| Section 2, Lemma `\ref{thpfix}` | `Papers/arxiv_2506_04927/AuxiliaryProblems.lean` | `compactInverse_equiv` |
| Section 2, Theorem `\ref{thoper}` | `Papers/arxiv_2506_04927/AuxiliaryProblems.lean` | `existence_zero_damped` |
| Section 2, Proposition `\ref{lemaf0}` | `Papers/arxiv_2506_04927/AuxiliaryProblems.lean` | `existence_and_uniform_bound_shifted` |
| Section 3, Definition `\ref{lusol}` | `Papers/arxiv_2506_04927/Defs.lean` | `IsLowerSol`, `isLowerSol_def`, `IsUpperSol`, `isUpperSol_def`, `IsLowerSol.of_const`, `IsUpperSol.of_const` |
| Section 3, Lemma `\ref{elemlema}` | `Papers/arxiv_2506_04927/LowerUpper.lean` | `ivt_crossing_subinterval` |
| Section 3, Theorem `\ref{lemalu}` | `Papers/arxiv_2506_04927/LowerUpper.lean` | `existence_between_lower_and_upper` |
| Section 4, Theorem `\ref{mainth}` | `Papers/arxiv_2506_04927/MainResult.lean` | `existence_attractive_lienard` |
| Section 4, Corollary `\ref{cormth}` | `Papers/arxiv_2506_04927/MainResult.lean` | `exists_lienardSol_iff_mean_pos` |
| Section 4, Example (lines 611–623) | `Papers/arxiv_2506_04927/MainResult.lean` | `example_inverse_power_nonlinearity` |

Reusable variable-exponent $p(t)$-Laplacian operators, function spaces, and continuation theory reside in `PaperLib/Analysis/VariablePLaplacian/` (`PhiLaplacian.lean`, `PeriodicC1Space.lean`, `ZeroMeanSobolev.lean`, and `Continuation.lean`).
