# Conditional Probability Formula as a Consequence of the Insufficient Reason Principle

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2507.08040v1` by Alexander Dukhovny.

## Source & Attribution

- **Title**: *Conditional Probability formula as a consequence of the Insufficient Reason Principle*
- **Author**: Alexander Dukhovny (Department of Mathematics, San Francisco State University)
- **Copyright**: Copyright © 2025 Alexander Dukhovny (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2507.08040 (`arXiv:2507.08040v1`, submitted 2025-07-09)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2507_08040.lean` and `Papers/arxiv_2507_08040/*.lean`), companion paper-independent library modules (`PaperLib/InformationTheory/Divergence/*.lean`), and documentation (`Papers/arxiv_2507_08040/README.md`) constitute an AI-generated mathematical formalization adapted from `arXiv:2507.08040v1`, translating its definitions, equations, and proofs into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope & Verification

This formalization covers all definitions, identities, and proofs in `arXiv:2507.08040v1` (`main.tex`). Every paper declaration lives strictly inside `namespace Papers.arxiv_2507_08040`, backed by reusable paper-independent library modules in `PaperLib/InformationTheory/Divergence/`:

1. **Order-comonotonic grading functions and chain relative divergence** (Section 2):
   - Formalizes order-comonotonic grading functions $w \prec v \iff F(w) < F(v)$ (`Papers.arxiv_2507_08040.IsGradingFunction`, `InformationTheory.IsGradingFunction`) and the natural integer and finite indexing gradings $I(w_k) = k$ (`Papers.arxiv_2507_08040.intIndexingGrading`, `Papers.arxiv_2507_08040.finIndexingGrading`).
   - Defines chain relative divergence $\mathcal{D}(F \Vert G)\vert_W$ intrinsically over covering steps $u \lessdot v$ (`Papers.arxiv_2507_08040.chainRelDiv`) together with explicit summability (`Papers.arxiv_2507_08040.SummableChainRelDiv`), and proves exact equivalence both with the doubly infinite $\mathbb{Z}$-chain series (`Papers.arxiv_2507_08040.intChainRelDiv`, `Papers.arxiv_2507_08040.chainRelDiv_eq_intChainRelDiv`, `Papers.arxiv_2507_08040.summableChainRelDiv_iff_abs_int`) and with finite-chain sums (`Papers.arxiv_2507_08040.chainRelDiv_eq_sum_fin`, `Papers.arxiv_2507_08040.chainRelDiv_eq_two_step`).
2. **Reduction to discrete Shannon entropy** (Section 2):
   - Proves that relative divergence from the indexing grading $I$ reduces to $-\sum_{k \in \mathbb{Z}} f_k \ln f_k$ (`Papers.arxiv_2507_08040.chainRelDiv_intIndexingGrading`), and that for the cumulative distribution function $F(x) = \mu((-\infty, x])$ (`Papers.arxiv_2507_08040.chainCDF`) of a discrete probability measure $\mu$ with finite entropy (`InformationTheory.shannonEntropy μ ≠ ⊤`), $\mathcal{D}(F \Vert I)\vert_W$ equals `(InformationTheory.shannonEntropy μ).toReal` (`Papers.arxiv_2507_08040.chainRelDiv_chainCDF_eq_toReal_shannonEntropy`), alongside the finite-chain cumulative distribution identity (`Papers.arxiv_2507_08040.chainRelDiv_finChainCDF_finIndexingGrading`) and a concrete doubly infinite geometric witness on $\mathbb{Z}$ (`Papers.arxiv_2507_08040.intGeomPMF`, `Papers.arxiv_2507_08040.chainRelDiv_chainCDF_intGeomPMF_pos`).
3. **Maximum Relative Divergence Principle (MRDP)** (Section 2):
   - Formalizes MRDP optimality (`Papers.arxiv_2507_08040.IsMaxRelDivGrading`) over grading functions sharing common endpoint bounds $[a, b]$ (`Papers.arxiv_2507_08040.gradingFunctionsWithBounds`) and proves via the finite log-sum inequality that on any nontrivial finite chain, relative divergence from a null grading $G$ is uniquely maximized by the affine-rescaled grading (`Papers.arxiv_2507_08040.rescaledGrading`, `Papers.arxiv_2507_08040.isMaxRelDivGrading_fin_iff`), recovering the uniform distribution when $G = I$ (`Papers.arxiv_2507_08040.rescaledGrading_finIndexingGrading_eq_finChainCDF_uniform`).
4. **Derivation of the conditional probability formula** (Section 3, `The CP formula proof`):
   - Constructs the three-event inclusion chain $W = \{\emptyset, A \cap B, A\}$ (`Papers.arxiv_2507_08040.eventChain`, `Papers.arxiv_2507_08040.eventChainOrderIso`) on an arbitrary measurable space $(\Omega, \mathcal{F})$, the null prior grading $G(S) = \mu_{\mathbb{R}}(S)$ (`Papers.arxiv_2507_08040.priorEventGrading`), and the candidate family $F_x$ taking values $0, x, 1$ (`Papers.arxiv_2507_08040.condCandidateGrading`), proving that $\{F_x \mid x \in (0, 1)\}$ exhausts all grading functions on $W$ with bounds $[0, 1]$ (`Papers.arxiv_2507_08040.gradingFunctionsWithBounds_eventChain_eq_image`).
   - Evaluates $q(x) = \mathcal{D}(F_x \Vert G)\vert_W = -x \ln(x / p_1) - (1 - x) \ln((1 - x) / (p_2 - p_1))$ (`Papers.arxiv_2507_08040.cpObjective`, `Papers.arxiv_2507_08040.chainRelDiv_condCandidateGrading_eq_cpObjective`), computes $q'(x) = \ln(1 - x) - \ln x + \ln p_1 - \ln(p_2 - p_1)$ (`Papers.arxiv_2507_08040.deriv_cpObjective`) and $q''(x) = -((1 - x)x)^{-1} < 0$ (`Papers.arxiv_2507_08040.deriv_deriv_cpObjective`, `Papers.arxiv_2507_08040.deriv_deriv_cpObjective_neg`), establishes strict concavity on $(0, 1)$ (`Papers.arxiv_2507_08040.strictConcaveOn_cpObjective`), and proves that $q$ attains its unique maximum on $(0, 1)$ at $x = p_1 / p_2$ (`Papers.arxiv_2507_08040.isMaxOn_cpObjective_iff`).
   - Concludes that under the standing interior condition $0 < \mu_{\mathbb{R}}(A \cap B) < \mu_{\mathbb{R}}(A)$ and measurability of $A$, there exists a unique MRDP-optimal grading $F$ on $W$ (`Papers.arxiv_2507_08040.existsUnique_maxRelDivGrading_eventChain`), and its value at $A \cap B$ equals the conditional probability $(\mu[B \mid A])_{\mathbb{R}} = \mu_{\mathbb{R}}(A \cap B) / \mu_{\mathbb{R}}(A)$ (`Papers.arxiv_2507_08040.isMaxRelDivGrading_eventChain_iff`, `Papers.arxiv_2507_08040.maxRelDivGrading_apply_interEvent_eq_cond`), instantiated on a concrete non-degenerate four-outcome probability space (`Papers.arxiv_2507_08040.uniformFinFour_maxRelDivGrading_cond`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2507.08040v1`) | Lean Module | Primary Contents |
| :--- | :--- | :--- |
| Section 1 (`\label{sec:Intro}`, lines 26–39) | — | Introductory motivation on the Insufficient Reason and Maximum Entropy Principles |
| Section 2 (`\label{Basics}`, lines 40–71) | `PaperLib/InformationTheory/Divergence/{ChainRelativeDivergence,ChainShannonEntropy,MaxRelativeDivergence}.lean`, `Papers/arxiv_2507_08040/{Defs,RelativeDivergence}.lean` | `IsGradingFunction`, `intIndexingGrading`, `finIndexingGrading`, `chainRelDiv`, `intChainRelDiv`, `chainCDF`, Shannon entropy reduction, `gradingFunctionsWithBounds`, `IsMaxRelDivGrading`, finite-chain MRDP uniqueness, and `ℤ` witness |
| Section 3 (`The CP formula proof`, lines 72–93) | `Papers/arxiv_2507_08040/{Defs,ObjectiveCalculus,ConditionalProbability}.lean` | `eventChain`, `priorEventGrading`, `condCandidateGrading`, `cpObjective`, first and second derivatives, strict concavity on $(0, 1)$, unique MRDP derivation of $P(B \mid A) = P(A \cap B) / P(A)$, and `Fin 4` witness |
| Umbrella re-export | `Papers/arxiv_2507_08040.lean` | Public re-export of all modules for `arXiv:2507.08040v1` |

## Formalization Notes

None.
