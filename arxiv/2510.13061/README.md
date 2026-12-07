# Continuous Nowhere Differentiable Multivariate Functions (`arXiv:2510.13061`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maria Girardi and Ralph Howard, *Continuous nowhere differentiable
multivariate functions*, establishing that for every bounded open set $U \subseteq \mathbb{R}^d$,
the set of functions in $C(\overline{U})$ that are strongly nowhere differentiable on $U$ (failing
to be differentiable along every unit-speed $C^{1,\gamma}$ test curve for every $\gamma \in (0, 1]$)
contains a dense $G_\delta$ subset of the Banach space $C(\overline{U})$.

## Source & Attribution

- **Title**: *Continuous nowhere differentiable multivariate functions*
- **Author(s)**: Maria Girardi and Ralph Howard
- **Source**: [https://arxiv.org/abs/2510.13061](https://arxiv.org/abs/2510.13061)
  (`arXiv:2510.13061v1`, `non_diff.tex`, dated October 12, 2025)
- **Copyright**: Copyright © 2025 Maria Girardi and Ralph Howard (retained under the Creative
  Commons Attribution 4.0 International license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without
  warranties of any kind (Section 5 of CC BY 4.0).
- **Modifications**: These Lean 4 modules and `README.md` are an AI-generated
  formalization adapted from the source preprint.
- **Non-Endorsement**: Neither the original authors nor arXiv endorse this adapted formalization.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2510_13061.GirardiHowardConjectureOne` (`EuclideanSpace.GirardiHowardConjectureOne`, Conjecture `conj:1`) and `Papers.arxiv_2510_13061.GirardiHowardConjectureTwo` (`EuclideanSpace.GirardiHowardConjectureTwo`, Conjecture `conj:2`), stated as `Prop` definitions (with `d = 1` specializations proved unconditionally).

## Formalization Notes

None.

## Scope & Coverage

- **Complete coverage**: Formalizes every definition, lemma, proposition, theorem, and appendix
  construction in `non_diff.tex` unconditionally, with zero
  `sorry`s.
- **Intended-domain witness**: `Papers.arxiv_2510_13061.exists_stronglyNowhereDiffOn_unitBall_fin_two`
  verifies joint satisfiability (including nonemptiness of `C(closure U, ℝ)` and existence of a
  unit-speed test curve inside `U`) on the open unit disk
  `Metric.ball 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`.

## Module Organization

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2510_13061.Defs` | §§1, 2, 4 | Unit-speed $C^1$ and $C^{1,\gamma}$ test curves (`IsTestCurveOn`), strong nowhere differentiability, directional-derivative corollary, diagonal counterexample, local/global precisely $C^{0,\alpha}$ predicates, and Section 4 conjectures |
| `Papers.arxiv_2510_13061.Katzourakis` | §2 & Appendix | Sawtooth distance $\phi(x) = \mathrm{dist}(x, 2\mathbb{Z})$, Katzourakis series $\Phi_{\alpha,b}$, interval oscillation bound, global $\alpha$-Hölder estimate, dyadic lower bound, non-improvability of $\alpha$, and `exists_isPreciselyHolder_even_periodic_bounded` |
| `Papers.arxiv_2510_13061.HolderCalculus` | §2 | Non-differentiability of precisely $C^{0,\alpha}$ functions ($\alpha < 1$), finite distinct-exponent sums, addition of differentiable perturbations, $C^1$/$C^{1,\gamma}$ chain-rule dichotomy, and nowhere differentiability of $\sum_j f_j(x_j)$ along $C^{1,\gamma}$ test curves |
| `Papers.arxiv_2510_13061.CurveSpace` | §3 | Compact interior margin sets $K_n$, canonical Banach space `Analysis.IntervalCkSpace 1` ($C^1([a, b]; E)$), test curve classes $\mathcal{C}_n^\gamma(U)$, and Arzelà–Ascoli compactness (`isCompact_testCurveClass` via `Analysis.IntervalCkHolderSpace`) |
| `Papers.arxiv_2510_13061.MainTheorem` | §§1, 2, 3, 4 | Sets $\mathcal{F}_n^\gamma(U)$, closedness and nowhere denseness (`isNowhereDense_curveLipFuncSet`), Baire category Main Theorem (`exists_dense_isGδ_stronglyNowhereDiffOn`), concrete bounded separated-sum example, 2D unit-disk witness, and $d = 1$ proofs of Conjectures 1 and 2 |
| `Papers.arxiv_2510_13061` | All | Top-level umbrella module re-exporting the entire formalization |
