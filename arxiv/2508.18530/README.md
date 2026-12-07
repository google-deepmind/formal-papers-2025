# Reformulations of Quadratic Programs for Lipschitz Continuity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Devansh R. Agrawal, Haejoon Lee, and Dimitra Panagou
- **Source**: `arXiv:2508.18530v1` (`root.tex`)
- **Entrypoint**: `Papers/arxiv_2508_18530.lean` (`Papers.arxiv_2508_18530`)

This directory formalizes `arXiv:2508.18530v1` on canonical Euclidean spaces `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems. All valid theorems, corollaries, lemmas, case studies, Claims 1–2 of Conjecture 1, the single-constraint ($p = 1$) case of Claim 3, and the unsquared-constraint counterexample are proved unconditionally, while Claim 3 of Conjecture 1 (Section III.C, `root.tex:691`, `697`, explicitly left open in the preprint) is false for $p \ge 2$ and unconditionally refuted by `Papers.arxiv_2508_18530.not_qcqpLipschitzConjecture` (no subsequent theorem or corollary depends on Claim 3).

## Source & Attribution

- **Title**: *Reformulations of Quadratic Programs for Lipschitz Continuity*
- **Author(s)**: Devansh R. Agrawal, Haejoon Lee, Dimitra Panagou
- **Copyright**: Copyright © 2025 Devansh R. Agrawal, Haejoon Lee, Dimitra Panagou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.18530 (`arXiv:2508.18530v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Conjecture 1, Claim 3 (Section III.C, `root.tex:691`, `697`, `arXiv:2508.18530v1`)**: Claims 1 and 2 (`Papers.arxiv_2508_18530.qcqp_unique_minimizer_and_mem_polyhedralSet`), the single-constraint ($p = 1$) case of Claim 3 (`Papers.arxiv_2508_18530.qcqpLipschitzConjectureFor_one`, witnessed in `Papers.arxiv_2508_18530.qcqp_one_constraint_witness`), and the discontinuity counterexample for unsquared constraints (`Papers.arxiv_2508_18530.not_continuousWithinAt_unsquaredQcqpExample`) are proved unconditionally. However, Claim 3 for general $p \ge 2$ (`Papers.arxiv_2508_18530.QcqpLipschitzConjecture`) is false and unconditionally refuted by `Papers.arxiv_2508_18530.not_qcqpLipschitzConjecture` via the two-tangent-balls counterexample `Papers.arxiv_2508_18530.not_isLocallyLipschitzAtWithin_qcqpTangentExample` ($n = 1$, $m = 2$, $p = 2$, $k = 1$ on $[0, 1]$), where `HoldsAssumptionAb`, `IsBoundedLipschitzFeasible`, and $k > 0$ hold while the minimizer exhibits an $O(\sqrt{t})$ vertical cusp at $t = 0$.
- **Dependent downstream results**: None (no subsequent theorem, corollary, or lemma in `arXiv:2508.18530v1` depends on Claim 3 of Conjecture 1; every theorem, corollary, lemma, example, and case study in the paper is proved in full).
- **Example 1 parameter domain (Sections I & IV, `root.tex:119`, `779`)**: Section I poses the example on $\mathcal{X} = \mathbb{R}$ whereas Section IV specializes to $\mathcal{X} = [-2, 2]$. Both domains are formalized: discontinuity of the raw QP at $x = 0$ on $[-2, 2]$ and $\mathbb{R}$ (`Papers.arxiv_2508_18530.not_continuousWithinAt_ex1Qp`, `Papers.arxiv_2508_18530.not_continuousAt_ex1Qp`), the global Lipschitz SOCP reformulation on $[-2, 2]$ (`Papers.arxiv_2508_18530.ex1_socp_lipschitz_reformulation`), and the local Lipschitz SOCP reformulation on $\mathbb{R}$ (`Papers.arxiv_2508_18530.ex1_socp_locallyLipschitz_univ`).

## Scope

Every valid definition, lemma, theorem, corollary, counterexample, and case study in Sections I–IV and the Appendix of `arXiv:2508.18530v1` is formalized unconditionally on canonical Euclidean spaces `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems, while the open multi-constraint ($p \ge 2$) Claim 3 of Conjecture 1 is unconditionally refuted (`Papers.arxiv_2508_18530.not_qcqpLipschitzConjecture`).

## Module Mapping

| Paper Section | Module | Summary |
| :--- | :--- | :--- |
| Sections I–II, III.A (`eqn:intro_qp`, `def:set_lipschitz`, `def:slaters`, `prob:problem`, `assum:Ab`, `assum:main`, `eqn:socp_r`) | `Papers/arxiv_2508_18530/Defs.lean` | Lipschitz and Hausdorff-Lipschitz definitions, polyhedral feasible sets, Euclidean QP projection existence/uniqueness, Slater's condition, Problem 1, singleton selection, Assumptions 1–2, and SOCP inner-ball geometry |
| Appendix (`lemma:projection_1`, `eqn:vx`) | `Papers/arxiv_2508_18530/BallProjection.lean` | Closed-form Euclidean ball projection, variational optimality/uniqueness, nonexpansiveness, $1$-Lipschitz radius sensitivity, and $(L_{v_d} + L_r)$-Lipschitz regularity |
| Section III.A (`eq:v(x)`, `eq:analytic_sol`, `theorem:main`, `cor:locally_lip`) | `Papers/arxiv_2508_18530/MainTheorem.lean` | Closed-form SOCP solution, Theorem 1 with explicit Lipschitz constant $L_{\pi_{\mathrm{des}}} + 2 L_{\pi_{\mathrm{f}}} + \max_i (L_{b_i} + L_{\pi_{\mathrm{f}}} + L_{a_i} \overline{U}_{\mathrm{f}})$, and local Lipschitz Corollary 1 without boundedness of $\pi_{\mathrm{f}}$ |
| Section III.B & Appendix (`eq:analytic_center_`, `lemma:analytic_center`) | `Papers/arxiv_2508_18530/AnalyticCenter.lean` | Logarithmic barrier functional, coercivity and strong monotonicity on compact Slater polyhedra, unique analytic center, and Appendix Lemma 1 via strongly monotone implicit-function stability |
| Section III.B & IV (`cor:main_and_analytic`, Robinson analytic-center SOCP) | `Papers/arxiv_2508_18530/AnalyticCenterSelection.lean` | Parametric analytic-center selection, Corollary 2 (both $C^2$ and local-Lipschitz forms), compact-domain global upgrade, and 4D box-extended Robinson analytic-center SOCP instantiation |
| Section III.B (Steiner point & Steiner-point SOCP corollary) | `Papers/arxiv_2508_18530/SteinerSelection.lean` | Parametric Steiner-point selection (built on `PaperLib.Geometry.Convex.SteinerPoint`), $L = m L_K$ Lipschitz bound, intrinsic inscribed-radius Lipschitz proof of the Steiner SOCP corollary without boundedness of $\mathcal{X}$, and 2D unbounded translating-square witness |
| Section III.C (`eqn:h_i`, `eqn:qcqp`, `conjecture:qcqp`) | `Papers/arxiv_2508_18530/QcqpConjecture.lean` | Completed-square QCQP ball representation, unconditional Claims 1 & 2, unconditional $p = 1$ proof of Claim 3, unconditional $p = 2$ disproof via externally tangent balls, and smooth discontinuity counterexample for unsquared constraints |
| Sections I, II, IV (`ex:dev_ex`, `ex:motivation_ex`) | `Papers/arxiv_2508_18530/CaseStudies.lean` | Analytic solutions, discontinuity / non-local-Lipschitz proofs, closed-form SOCP solutions, and Lipschitz SOCP reformulations for Examples 1 and 2 |
| Section IV (`eq:robin_raw`, `eq:robinson_constraints`) | `Papers/arxiv_2508_18530/RobinsonCaseStudy.lean` | Robinson's 4D counterexample, failure of local Lipschitzness, global SOCP reformulation, non-compactness of the unboxed feasible set, 12-constraint box compactification, and box-constraint inactivity |
