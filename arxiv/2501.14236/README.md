# Formalization of `arXiv:2501.14236`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eleftherios N. Nikolidakis, *"On a constant related to the Bellman function of three integral variables of the dyadic maximal operator: Part A"*, inside `namespace Papers.arxiv_2501_14236`.

## Source & Attribution

- **Title**: *On a constant related to the Bellman function of three integral variables of the dyadic maximal operator: Part A*
- **Author(s)**: Eleftherios N. Nikolidakis
- **Copyright**: Copyright © 2025 Eleftherios N. Nikolidakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.14236 (`arXiv:2501.14236v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s.

The formalization reuses the canonical Melas root functions `Real.melasFunc` ($H_p$), `Real.melasOmega` ($\omega_p = H_p^{-1}$), and `Real.melasAlpha` ($\alpha_q$) from `PaperLib.Analysis.Real.MelasRoot`. Section 1 surveys background Bellman function results from prior literature (`[1]`–`[15]`) and recalls the greatest-element characterization of $t(s_1, s_2)$ (`isGreatest_bellmanT`), which underlies Section 2. Every definition, equation, auxiliary lemma, and theorem of Section 2 (`main.tex`) is formalized in full:

- Domain $D = \{(s_1, s_2) \in \mathbb{R}^2 : 0 < s_1^{q-1} \le s_2^{p-1} < 1\}$, boundary root $t_0(s_1, s_2)$, regime indicator `bellmanBoundaryDiff` (carrying the sign of $-t'_{s_1, s_2}(0)$), and piecewise constant $t(s_1, s_2)$, including its greatest-element characterization on $[1, t_0(s_1, s_2)]$.
- The threshold function $h(s_2)$ and inverse curve $s_2''(s_1) = h^{-1}(1/s_1^q)$, exact regime equivalence on $D$, separation $s_2^*(s_1) = \max(s_1^{(q-1)/(p-1)}, s_2''(s_1)) < s'_2(s_1) = H_q(\omega_p(s_1))$, and nonemptiness of both the nonempty and empty Case b) boundary regimes for all $1 < q < p$.
- Auxiliary identities `\eqref{eq:2p5}`–`\eqref{eq:2p15}`, positivity $E_1 < 0$ and $\Delta_1 > 0$, global bound $t(s_1, s_2) \le \omega_p(s_1)$, and Lemmas 2.1–2.4.
- Joint continuity of $t$ on $D$, implicit differentiability on $(s_2^*(s_1), 1)$, two-sided and right-sided $C^1$ threshold regularity at $s_2^*(s_1)$, boundary-branch monotonicity on $[s_1^{(q-1)/(p-1)}, s_2''(s_1)]$, and the main monotonicity theorem `\eqref{eq:2p1}` (Cases i) and ii)).
- The $(x, y, z) \leftrightarrow (s_1, s_2)$ coordinate change, $\lambda(x, y, z) = t(s_1, s_2)$, threshold bounds `\eqref{eq:2p3}`–`\eqref{eq:2p4}`, and monotonicity theorem `\eqref{eq:2p2}`, together with non-vacuity witnesses for every regime.

## Module Map

- `Papers/arxiv_2501_14236.lean` — root umbrella re-exporting all modules below.
- `Papers/arxiv_2501_14236/BellmanInverse.lean` — supplementary calculus and exponent comparisons (`s₁^{(q-1)/(p-1)} < H_q(ω_p(s₁))`, `α'`) built on `PaperLib.Analysis.Real.MelasRoot`.
- `Papers/arxiv_2501_14236/AuxiliaryFunctions.lean` — domain $D$, `\eqref{eq:2p15}`, $\tau$, $\Gamma$, $\Delta$, $F$, $A$, $E_1 < 0$, $\Delta_1 > 0$, and boundary root $t_0(s_1, s_2)$.
- `Papers/arxiv_2501_14236/Lemmas.lean` — `bellmanBoundaryDiff`, $s'_2 = H_q(\omega_p(s_1))$, piecewise $t(s_1, s_2)$, and Lemmas 2.1–2.4 (`lemma_2_1`–`lemma_2_4`).
- `Papers/arxiv_2501_14236/Threshold.lean` — threshold function $h(s_2)$, inverse $s_2''(s_1) = h^{-1}(1/s_1^q)$, regime equivalences on $D$, $s_2^*(s_1)$, and nonemptiness of both boundary regimes.
- `Papers/arxiv_2501_14236/ImplicitCurve.lean` — chain-rule identities `\eqref{eq:2p5}`–`\eqref{eq:2p11}`, global upper bound $t(s_1, s_2) \le \omega_p(s_1)$, and implicit differentiability on $(s_2^*, 1)$.
- `Papers/arxiv_2501_14236/Regularity.lean` — joint continuity of $t$ on $D$, threshold $C^1$ regularity where `bellmanBoundaryDiff = 0`, and right-sided derivative positivity at $s_2^*(s_1)$.
- `Papers/arxiv_2501_14236/MainTheorems.lean` — greatest-element characterization of $t(s_1, s_2)$, boundary-branch monotonicity, main theorem `\eqref{eq:2p1}`, integral-variable parameterization `\eqref{eq:2p2}`–`\eqref{eq:2p4}`, and non-vacuity witnesses.
