# Adaptive Proximal Safeguarded Augmented Lagrangian Method for Nonsmooth DC Problems with Convex Constraints (`arXiv:2505.15369v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, optimality conditions, algorithmic structure, constraint qualifications, counterexamples, and global subsequential convergence theory of Christian Kanzow and Tanja Neder, *"An adaptive proximal safeguarded augmented Lagrangian method for nonsmooth DC problems with convex constraints"* (`arXiv:2505.15369v4`, *Journal of Nonsmooth Analysis and Optimization*, Vol. 6, 2026).

## Formalization Notes

The following two statement discrepancies were identified in `psALMDC_jnsao.tex` (`arXiv:2505.15369v4`) during formalization and verified with concrete counterexamples and proofs in `Papers/arxiv_2505_15369/ConstraintQualifications.lean`.

### 1. Nonemptiness of the Feasible Set in Lemma 3.9

- **Source location**: Lemma 3.9 (`\label{lem: CQs}`, `psALMDC_jnsao.tex` lines 772–778) and its proof in Appendix A (`psALMDC_jnsao.tex` lines 1296–1322, specifically line 1305).
- **Source statement**: Lemma 3.9 states without a feasibility hypothesis on problem `(P)` (`\eqref{eq: problemFormulation}`) that:
  - `(i)` `mSCQ` holds for `(P)`, and
  - `(ii)` `mEMFCQ` (or, equivalently, `NNAMCQ`) holds at all feasible points of `(P)`
  are equivalent.
- **Note**: When the feasible set $X := \{x \in C \mid c(x) \le 0,\; Ax = b\}$ of `(P)` is empty, assertion `(ii)` holds vacuously because its universal quantification ranges over $\widehat{x} \in X$, whereas assertion `(i)` (`mSCQ`) requires the existence of a Slater point $\widetilde{x} \in C$ with $c(\widetilde{x}) < 0$ and $A\widetilde{x} = b$ (in particular $\widetilde{x} \in X$) and is therefore false. In the proof of `(ii) ⇒ (i)` (`psALMDC_jnsao.tex` line 1305), convex separation of $0$ from $\mathcal{S} := \{(c(x) + r, \ell(x)) \mid x \in C,\; r \in \mathbb{R}^m_{> 0}\}$ produces $(\lambda, \mu) \ne 0$ with $\lambda \ge 0$ and $\lambda^\top c(x) + \mu^\top (Ax - b) \ge 0$ for all $x \in C$, which prevents $(\lambda, \mu)$ from being an abnormal multiplier at any $\widehat{x} \in X$ when `(ii)` holds only if such an $\widehat{x} \in X$ exists. Note that the main convergence theorem (`\label{thm: convergence_unbounded}`, line 783) explicitly assumes $X \ne \emptyset$, so its invocation of Lemma 3.9 in Step 4 (line 917) is unaffected.
- **Lean formalization and counterexample**:
  - `Papers.arxiv_2505_15369.DCProblem.mscq_iff_forall_memfcq` and `Papers.arxiv_2505_15369.DCProblem.mscq_iff_forall_nnamcq` prove the equivalence of `(i)` and `(ii)` under `(hfeas : P.feasibleSet.Nonempty)`, and `Papers.arxiv_2505_15369.DCProblem.mscq_iff_nonempty_and_forall_nnamcq` establishes `P.MSCQ ↔ P.feasibleSet.Nonempty ∧ ∀ xHat ∈ P.feasibleSet, P.NNAMCQ xHat`.
  - `Papers.arxiv_2505_15369.lemma_cqs_counterexample_empty_feasibleSet` constructs a non-degenerate planar problem `P : DCProblem 2 1 1` satisfying all standing assumptions of `(P)` ($g(x) = \lVert x \rVert^2 + 1$, $h(x) = x_1 + x_2$, surjective $A = (1, 0)$, $b = 0$, $C = \mathbb{R}^2$, $0 \in \mathrm{int}(\ell(C))$, and $c(x) = \lVert x \rVert^2 + 1$) with `P.feasibleSet = ∅`, `(∀ xHat ∈ P.feasibleSet, P.MEMFCQ xHat)`, `(∀ xHat ∈ P.feasibleSet, P.NNAMCQ xHat)`, and `¬ P.MSCQ`.

### 2. Implication `mSCQ ⇒ StCQ` Following Definition 3.6

- **Source location**: Prose remark immediately following Definition 3.6 (`\label{def: CQs}`, `psALMDC_jnsao.tex` line 737).
- **Source statement**: Comparing `StCQ` (`\label{def: SCQ}`, lines 318–320: existence of $\widetilde{x} \in \mathrm{ri}(C)$ with $c(\widetilde{x}) < 0$ and $A\widetilde{x} = b$) with `mSCQ` (`\label{def: CQs_mSCQ}`, lines 711–718: existence of $\widetilde{x} \in C$ with $c(\widetilde{x}) < 0$, $A\widetilde{x} = b$, and $0 \in \mathrm{int}(\ell(C))$), line 737 states: *"Note that the two notions of Slater-type constraint qualifications used in this work ... are not equivalent to each other. In fact, none of them relates to the other."*
- **Note**: While `StCQ` does not imply `mSCQ` (as demonstrated by Example 3.7, formalized in `Papers.arxiv_2505_15369.exists_stCQ_not_mscq_and_not_nnamcq`), the converse implication `mSCQ ⇒ StCQ` holds for every instance of `(P)`. Specifically, if $\widetilde{x} \in C$ witnesses `mSCQ` and $x_0 \in \mathrm{ri}(C)$ (nonempty since $C$ is nonempty and convex in $\mathbb{R}^n$), then $0 \in \mathrm{int}(\ell(C))$ implies surjectivity of the linear part of $\ell$ onto the direction space of $\mathrm{aff}(C)$ with a preimage inside $\mathrm{ri}(C)$ (`0 ∈ int(ℓ(ri(C)))`), allowing $(1 - t)\widetilde{x} + t x_0 \in \mathrm{ri}(C)$ for small $t > 0$ to be corrected back onto $\ell^{-1}(0) \cap \mathrm{ri}(C)$ arbitrarily close to $\widetilde{x}$, where $c_i < 0$ persists by continuity of the finite-valued convex functions $c_i : \mathbb{R}^n \to \mathbb{R}$. Consequently, `mSCQ` is strictly stronger than `StCQ`.
- **Lean formalization**:
  - `Papers.arxiv_2505_15369.DCProblem.MSCQ.stCQ` proves `P.MSCQ → P.StCQ` for every `P : DCProblem n m p` under the paper's standing assumptions, and `Papers.arxiv_2505_15369.exists_stCQ_not_mscq_and_not_nnamcq` proves strictness (`∃ P : DCProblem 2 1 1, P.StCQ ∧ ¬ P.MSCQ`).

## Source & Attribution

- **Title**: *An adaptive proximal safeguarded augmented Lagrangian method for nonsmooth DC problems with convex constraints*
- **Author(s)**: Christian Kanzow, Tanja Neder
- **Copyright**: Copyright © 2026 Christian Kanzow, Tanja Neder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.15369 (`arXiv:2505.15369v4`, version `arXiv:2505.15369v4`); DOI: https://doi.org/10.46298/jnsao-2026-15731; Journal of Nonsmooth Analysis and Optimization, Volume 6, Original research articles (March 31, 2026) jnsao:15731
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2505_15369/` reside inside `namespace Papers.arxiv_2505_15369` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses:

- **Section 2 (*Preliminaries*)**: Convex subdifferential sum, pointwise-maximum, gradient, and smooth scalar outer chain rules; local boundedness and sequential closed-graph properties; normal-cone/tangent-cone polarity, indicator-subdifferential representation, and sequential outer semicontinuity; convex optimality and hyperplane separation; local minimality, d-stationarity, Clarke stationarity, critical points, generalized KKT triples, and Proposition 2.6 (`StCQ` stationarity hierarchy).
- **Section 3 & Appendix A (*The algorithm and its convergence properties*)**: Full state, parameter rules, and trajectory existence for Algorithm 3.1 (`psALMDC`); finite-termination generalized KKT guarantee (Lemma 3.2); boundedness of safeguarded dual estimates (Lemma 3.3); near-monotonicity of the augmented Lagrangian merit sequence (Lemma 3.4); proximal-parameter growth equivalence (Lemma 3.5); modified constraint qualifications `mSCQ`, `mEMFCQ`, and `NNAMCQ` (Definition 3.6), planar counterexample separating classical `SCQ`/`EMFCQ` and `StCQ` from `NNAMCQ` and `mSCQ` (Example 3.7), pointwise and global equivalences among `mSCQ`, `mEMFCQ`, and `NNAMCQ` (Lemmas 3.8–3.9 and Appendix A, together with the empty-feasible-set formalization note documented in `## Formalization Notes`), and the bounded-parameter and unbounded-parameter primal-dual generalized KKT convergence theorems (Theorem 3.10(i)–(ii)), instantiated on a concrete nonsmooth nonconvex DC program.
- **Boundary of empirical material**: Section 4 (*Numerical experiments and applications*, `psALMDC_jnsao.tex` lines 938–1230) reports empirical MATLAB runtime and recovery-rate benchmarks on 50-customer location planning and random Gaussian / partial DCT compressed-sensing instances without new mathematical theorems, propositions, or lemmas, and is outside the scope of the Lean formalization.

## Module Map

- `Papers/arxiv_2505_15369.lean`: Top-level umbrella module re-exporting all formalization modules for `arXiv:2505.15369v4`.
- `Papers/arxiv_2505_15369/MatrixVec.lean`: Euclidean matrix-vector operators, componentwise `min` and positive-part calculus, quadratic forms, and spectral bounds for symmetric positive-definite matrices.
- `Papers/arxiv_2505_15369/Defs.lean`: Constrained DC problem structure `DCProblem`, stationarity notions (`IsDStationary`, `IsCriticalPoint`, `IsGeneralizedKKT`), constraint qualifications (`StCQ`, `IsSlaterPoint`, `MSCQ`, `MEMFCQ`, `NNAMCQ`), and exact/linearized safeguarded augmented Lagrangians.
- `Papers/arxiv_2505_15369/Optimality.lean`: Section 2 nonsmooth convex-analysis preliminaries, local-minimum (`IsLocalMinOn`) and Clarke-KKT comparisons, and the `StCQ` optimality hierarchy (`optCondDC_generalizedKKT`).
- `Papers/arxiv_2505_15369/Algorithm.lean`: Algorithmic parameter configuration `PsALMDC`, iterate trajectory specification `PsALMDCIterates`, stopping predicate `StopsAt`, positivity and monotonicity of `{σ_k}`, `{ρ_k}`, and `{ε_k}`, and compactness-implied iterate boundedness.
- `Papers/arxiv_2505_15369/MeritSequence.lean`: Safeguarded multiplier boundedness (Lemma 3.3) and augmented Lagrangian merit-sequence near-monotonicity (Lemma 3.4).
- `Papers/arxiv_2505_15369/ProximalGrowth.lean`: Counter/tolerance dynamics, proximal-parameter unboundedness characterization (Lemma 3.5), bounded-parameter feasibility/step-norm decay, and unbounded-parameter scaled proximal-step subsequence extraction.
- `Papers/arxiv_2505_15369/ConstraintQualifications.lean`: Modified constraint qualifications, `mSCQ ⇒ StCQ`, Example 3.7 (`exCQsProblem`), pointwise equivalence `mEMFCQ ↔ NNAMCQ` (Lemma 3.8), global equivalence with `mSCQ` under nonempty feasibility (Lemma 3.9), and the empty-feasible-set counterexample (`lemma_cqs_counterexample_empty_feasibleSet`).
- `Papers/arxiv_2505_15369/Subproblem.lean`: Subproblem strong convexity and unique solvability, infinite trajectory existence (`PsALMDC.exists_iterates`), finite-stopping generalized KKT theorem (Lemma 3.2), subgradient boundedness and closedness helpers, and bounded-parameter convergence (Theorem 3.10(i)).
- `Papers/arxiv_2505_15369/Convergence.lean`: Feasibility-penalty subdifferential calculus, unbounded-parameter convergence (Theorem 3.10(ii)), combined main convergence theorem and compact-`C` corollaries, and joint non-vacuity witness on a nonsmooth nonconvex constrained DC problem.

Supporting paper-independent variational-analysis prerequisites proved under standard Lean axioms in `PaperLib`:
- `PaperLib/Optimization/VariationalAnalysis/MoreauRockafellar.lean`: Proper extended-real convex indicators, finite-sum Moreau–Rockafellar subdifferential sum rules (under continuity and relative-interior qualifications), differentiable singleton subdifferentials, directional-derivative support calculus, local subgradient compactness, sequential closed graph, and finite-dimensional disjoint convex separation.
- `PaperLib/Optimization/VariationalAnalysis/ScalarChainRule.lean`: Strong-convexity unique constrained minimization, smooth scalar outer chain rules for convex and Clarke subdifferentials, and shifted squared positive-part penalty subdifferentials.
