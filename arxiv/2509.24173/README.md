# Fundamental Limit of Discrete Distribution Estimation under Utility-Optimized Local Differential Privacy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper by Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun Nam, and
Si-Hyeon Lee (`arXiv:2509.24173v1`).

## Source & Attribution

- **Title**: *Fundamental Limit of Discrete Distribution Estimation under Utility-Optimized Local Differential Privacy*
- **Author(s)**: Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun Nam, Si-Hyeon Lee
- **Copyright**: Copyright © 2025 Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun Nam, Si-Hyeon Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.24173 (`arXiv:2509.24173v1`); DOI: https://doi.org/10.1109/TIFS.2026.3696567; arXiv cs.CR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and
mathematical remarks in the compiled LaTeX source of `arXiv:2509.24173v1`, including:

- Utility-optimized local differential privacy (ULDP) and pure LDP formulations, discrete
  distribution estimation, worst-case mean squared error, and asymptotic minimax error
  $M^*(w, v, \epsilon)$ (Section I-C, Section II, Definition 1, Remark 1).
- Block designs, complete block designs, block-design (BD) mechanisms and estimators, and the
  asymptotic optimality of BD schemes for pure LDP (Section III-C, Definitions 2–3, Lemma 1,
  Remark 2, Theorem 2).
- The orthogonal decomposition $\vec{\Delta}_w = \mathcal{H}_1 \oplus \mathcal{H}_2 \oplus \mathcal{H}_3$,
  Fisher information matrices, extended-real inverse trace $\mathrm{tr}_{-1}(J)$, data
  processing inequality for degraded mechanisms, extremal ULDP mechanisms, and the compact
  extremal reduction (Section V-A–C, Appendices A, C-A, C-D, C-E, Definitions 4–8, Remark 4,
  Proposition 15, Theorem 8, Table I).
- The uniform asymptotic Cramér–Rao lower bound via a cosine-squared prior, Bayesian CRLB, and
  uniform convergence exchange (Section V-A, Appendices C-B, C-C, C-F, Theorem 7, Proposition 9).
- The saddle-point optimization of $M(\alpha, t) = M_1 + M_2 + M_3$, first-order optimality
  conditions, exact closed-form characterization across the privacy regimes (Cases (a) and (b)),
  and tightness of the ULDP-to-LDP reduction (Section IV, Appendices B, D, E, Theorems 3–4,
  Remark 3).
- Utility-optimized block design (uBD) mechanisms and score-based estimators, simplified
  estimators for point-mass $t$, communication cost lower bounds, fixed-$n$ unbiased optimality,
  and optimality/suboptimality comparisons against uRR and uSS (Section IV, Section VI-A–C,
  Appendix F, Definitions 9–10, Propositions 10–11, 13, Corollaries 5–6, 12, 14, Remarks 5,
  7–8; Remark 6 is a prose comparison note between complete-BD uBD and uSS).

Section VII (empirical MATLAB simulations on synthetic distributions and the ACS 2023 PUMS
dataset, together with an open prose conjecture at `main.tex:990` that two-point $t^*$ suffices
in $(\epsilon_{\mathrm{low}}, \epsilon_{\mathrm{high}})$) and Section VIII (prose conclusion)
contain no additional proved mathematical theorem statements beyond the analytical results
formalized here.

Three minor source discrepancies in `arXiv:2509.24173v1` (Lemma 1 boundary conditions, the
Appendix C-B algebraic inequality $1/(1-z) \le 1+z$, and the sign in Appendix F's $L_2(k)$) are
proved with counterexamples and sharply repaired without affecting any downstream theorem; see
[Formalization Notes](#formalization-notes).

## Shared Carriers

- **Canonical shared carriers**: Probability distributions (`ProbabilityTheory.IsProbDist`),
  discrete Markov kernels and pure differential privacy
  (`InformationTheory.IsDiscreteMarkovKernel`, `InformationTheory.compKernel`,
  `InformationTheory.IsPureDP`), combinatorial block designs (`Configuration.IsBlockDesign`),
  and zero-sum saddle points (`GameTheory.IsSaddlePointOn`,
  `GameTheory.exists_isSaddlePointOn_of_quasiconvexOn_quasiconcaveOn`).

## Module Map

All declarations reside in `namespace Papers.arxiv_2509_24173` and are re-exported by
[`Papers/arxiv_2509_24173.lean`](Papers/arxiv_2509_24173/).

| Module | Paper Sections & Results |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2509_24173/Defs.lean) | Sec. I-C, Sec. II, Def. 1, Rmk. 1, App. F Rmk. 8 setup: probability simplex, mechanisms, MSE, asymptotic error $M^*(w, v, \epsilon)$, ULDP/LDP mechanisms, frequency estimation. |
| [`SubspaceDecomp.lean`](Papers/arxiv_2509_24173/SubspaceDecomp.lean) | Sec. I-C, Sec. V-C: tangent space $\vec{\Delta}_w$, subspaces $\mathcal{H}_1, \mathcal{H}_2, \mathcal{H}_3$, orthogonal projections $\Pi_1, \Pi_2, \Pi_3$, $P^{(\alpha)}$, Parseval identities. |
| [`InverseTrace.lean`](Papers/arxiv_2509_24173/InverseTrace.lean) | Sec. I-C, Sec. V-A, Rmk. 4, Sec. V-C, App. C-E helpers: extended-real inverse trace `trInv`, orthonormal basis invariance, Schur-complement block bounds, AM–HM trace inequality. |
| [`SaddleClosedForm.lean`](Papers/arxiv_2509_24173/SaddleClosedForm.lean) | Sec. III-C, Sec. IV, Sec. VI-B: $R^{\mathrm{BD}}(v, k, \epsilon)$, thresholds $\epsilon_{\mathrm{BD}}(v, k)$, optimal $k$ set $\mathcal{K}^*(v, \epsilon)$, objective $M(\alpha, t) = M_1 + M_2 + M_3$, derivative $F(\alpha, t)$. |
| [`BlockDesignDefs.lean`](Papers/arxiv_2509_24173/BlockDesignDefs.lean) | Sec. III-C, Defs. 2–3, Lem. 1 (+ boundary errata & repairs), Rmk. 2, Thm. 2 (BD achievability). |
| [`ExtremalAndFisher.lean`](Papers/arxiv_2509_24173/ExtremalAndFisher.lean) | Sec. V-A, App. C-A, Defs. 4–7, Rmk. 4, Prop. 15: score vectors, Fisher information matrix, degradedness, data processing inequality, pairwise Fisher comparison. |
| [`ExtremalULDP.lean`](Papers/arxiv_2509_24173/ExtremalULDP.lean) | Sec. V-B, App. C-D, Def. 8, Thm. 8: extremal ULDP mechanisms $\mathcal{Q}_{\mathrm{ext}}$, vertex characterization, compactness, and degradedness reduction to $\mathcal{Q}_{\mathrm{ext}}$. |
| [`SaddlePointOpt.lean`](Papers/arxiv_2509_24173/SaddlePointOpt.lean) | Sec. IV, Sec. VI-B, App. B, E, Rmk. 3, Thm. 4 algebra: quasiconcavity/convexity of $M(\alpha, t)$, saddle-point existence, FOC eq. (38), point-mass reduction, Cases (a) & (b). |
| [`ExtremalScores.lean`](Papers/arxiv_2509_24173/ExtremalScores.lean) | Sec. V-C, App. C-E, C-F, Table I: closed-form projected score norms on $\mathcal{H}_1, \mathcal{H}_2, \mathcal{H}_3$ for extremal ULDP mechanisms and Fisher trace representation. |
| [`UniformCRLB.lean`](Papers/arxiv_2509_24173/UniformCRLB.lean) | Sec. V-A, App. C-B (+ inequality erratum & repair), App. C-C, Thm. 7: cosine-squared prior, Bayesian CRLB, uniform convergence exchange, uniform asymptotic CRLB. |
| [`UBDDefs.lean`](Papers/arxiv_2509_24173/UBDDefs.lean) | Sec. VI-A, Def. 9: uBD family of block designs, probability weights $\gamma$, uBD mechanism $Q_{\mathrm{uBD}}$, ULDP validity, and output marginal identities. |
| [`ConverseBound.lean`](Papers/arxiv_2509_24173/ConverseBound.lean) | Sec. III-C, Sec. V-C, App. C-F, Prop. 9, Thm. 2 (converse): minimax converse lower bound $\sup_{\alpha} \inf_t M(\alpha, t) \le M^*(w, v, \epsilon)$ and pure-LDP BD optimality. |
| [`Achievability.lean`](Papers/arxiv_2509_24173/Achievability.lean) | Sec. VI-A–C, App. D, Def. 10, Props. 10–11, 13, Rmk. 7: uBD score-based estimator, worst-case MSE matching $M(\alpha, t)$, simple point-mass uBD estimator, communication cost bounds. |
| [`SchemeComparisons.lean`](Papers/arxiv_2509_24173/SchemeComparisons.lean) | Sec. VI-C, App. F, Rmk. 8 (+ $L_2(k)$ erratum & repair): uRR mechanism and estimator, privacy thresholds $\epsilon_{\mathrm{low}}, \epsilon_{\mathrm{high}}$, frequency-to-distribution bridge, uSS MSE analysis. |
| [`MainResults.lean`](Papers/arxiv_2509_24173/MainResults.lean) | Sec. IV, Sec. VI-B–C, Thms. 3–4, Cors. 5–6, 12, 14, Rmks. 3, 5, 7–8: optimal ULDP trade-off, fixed-$n$ unbiased optimality, closed-form regimes, uRR/uBD/uSS corollaries, non-vacuity witnesses. |

## Formalization Notes

This document records three minor mathematical discrepancies found in the compiled LaTeX source
of Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun Nam, and Si-Hyeon Lee, *"Fundamental Limit of
Discrete Distribution Estimation under Utility-Optimized Local Differential Privacy"*
(`arXiv:2509.24173v1`). Each discrepancy is locally repairable without changing any downstream
theorem in the paper; both a counterexample under standard Lean axioms and the sharp repair are
formalized in `Papers/arxiv_2509_24173/`.

### 1. Lemma 1 (Section III-C, `main.tex:335–345`)

- **Source statement (`arXiv:2509.24173v1`, `main.tex:335–345`)**:
  Lemma 1 asserts that every $(v, b, r, k, \lambda)$-block design satisfies $b \ge v \ge k$,
  $b \ge r \ge \lambda$, $bk = vr$, $r(k-1) = \lambda(v-1)$, and that if $v = 1$ then
  $(b, r, k, \lambda) = (1, 1, 1, 0)$.
- **Discrepancy**:
  1. Fisher's inequality $b \ge v$ requires $k < v$ (and $b \ge 1, k \ge 1$). For $k = v = 2$,
     the $(2, 2)$-complete block design with a single full block has parameters
     $(v, b, r, k, \lambda) = (2, 1, 1, 2, 1)$, which satisfies Definition 2 (Section III-C)
     with $b = 1 < 2 = v$.
  2. When $v = 1$, there are no distinct pairs $x \ne x'$ in $[v]$, so the pairwise-balance
     condition in Definition 2 holds vacuously for every $\lambda \in \mathbb{N}$ rather than
     forcing $\lambda = 0$ (which in turn means $r \ge \lambda$ requires $v \ge 2$).
- **Counterexamples & sharp repairs**:
  - `Papers.arxiv_2509_24173.completeBlockDesign_two_two_counterexample`
    (`BlockDesignDefs.lean`) constructs the $(2, 1, 1, 2, 1)$-block design satisfying Definition 2
    with $b < v$.
  - `Papers.arxiv_2509_24173.one_point_unconstrained_lambda_witness` (`BlockDesignDefs.lean`)
    shows that for $v = 1$ and arbitrary $\lambda \in \mathbb{N}$, the singleton block family
    forms a $(1, 1, 1, 1, \lambda)$-block design.
  - `Papers.arxiv_2509_24173.IsBlockDesign.blocks_ge_points_of_lt`,
    `Papers.arxiv_2509_24173.IsBlockDesign.blocks_ge_points_of_one_le`,
    `Papers.arxiv_2509_24173.IsBlockDesign.pairCount_le_replication`, and
    `Papers.arxiv_2509_24173.IsBlockDesign.eq_one_of_points_eq_one` establish the sharp
    repaired identities and inequalities, which suffice for all downstream uses (where
    $1 \le k < v$ and $v \ge 2$).

### 2. Appendix C-B Inequality (`main.tex:1076, 1084`)

- **Source statement (`arXiv:2509.24173v1`, `main.tex:1076, 1084`)**:
  In proving the local upper bound on $P_x / \tilde{P}_x^{(\theta)}$ for Theorem 7, Appendix C-B
  writes *"note that $\frac{1}{1-z} \le 1 + z$ for $z \in (0, 1)$"* and uses it with
  $C = (w-1)/\min_x P_x$ to conclude $\frac{1}{1 - C n^{-1/4}} \le 1 + C n^{-1/4}$.
- **Discrepancy**:
  For every $z \in (0, 1)$, $(1 - z)(1 + z) = 1 - z^2 < 1$, so the strict reverse inequality
  $\frac{1}{1-z} > 1 + z$ holds throughout $(0, 1)$.
- **Counterexample & sharp repair**:
  - `Papers.arxiv_2509_24173.not_one_div_one_sub_le_one_add` (`UniformCRLB.lean`) refutes
    $\forall z \in (0, 1),\; \frac{1}{1-z} \le 1 + z$ (witnessed by $z = 1/2$).
  - `Papers.arxiv_2509_24173.one_div_one_sub_le_one_add_two_mul` (`UniformCRLB.lean`) proves
    the sharp linear bound $\frac{1}{1-z} \le 1 + 2z$ for all $z \in [0, 1/2]$.
  - `Papers.arxiv_2509_24173.fisherMatrix_le_const_mul_of_mem_box` (`UniformCRLB.lean`) uses
    this bound with $C = 2(w - 1) / \min_x P_x$ and sufficiently large $N$ so that
    $C_0 n^{-1/4} \le 1/2$, proving the required uniform Fisher matrix bound and leaving
    Theorem 7 (`unifAsympCRLB`, `unifAsympCRLB_fin`) completely intact.

### 3. Appendix F Formula for $L_2(k)$ (`main.tex:1526, 1542–1543`)

- **Source statement (`arXiv:2509.24173v1`, `main.tex:1526, 1542–1543`)**:
  Appendix F defines
  $$L_2(k) = \frac{k(1 - k)(e^\epsilon - 1) + (v - 1)(v - 2k)}{k(v - k)(e^\epsilon - 1)}$$
  and then claims (lines 1542–1543) that at the uniform distribution $P$ on
  $\mathcal{X}_{\mathrm{S}}$,
  $$\left(L_1(k) + L_2(k) + 1 - \frac{1}{v}\right) - R^{\mathrm{BD}}(v, k, \epsilon) = \frac{2(k - 1)}{v - k}.$$
- **Discrepancy**:
  With $L_2(k)$ written literally with $k(1 - k)(e^\epsilon - 1)$ in the numerator, the
  difference vanishes identically:
  $L_1(k) + L_2(k) + 1 - \frac{1}{v} = R^{\mathrm{BD}}(v, k, \epsilon)$, which contradicts
  $\frac{2(k-1)}{v-k} > 0$ for every $2 \le k < v$. Flipping the sign of the first numerator term
  to $k(k - 1)(e^\epsilon - 1)$ recovers the stated identity
  $\left(L_1(k) + L_2^{\mathrm{rep}}(k) + 1 - \frac{1}{v}\right) - R^{\mathrm{BD}}(v, k, \epsilon) = \frac{2(k - 1)}{v - k}$.
- **Counterexample, repair & preservation of Corollary 6**:
  - `Papers.arxiv_2509_24173.uSSMSEAt_distPAlpha_one_eq_bdError` and
    `Papers.arxiv_2509_24173.not_uSSMSEAt_diff_eq_two_mul` (`SchemeComparisons.lean`) prove
    the exact cancellation under the printed $L_2(k)$ and refute lines 1542–1543 for
    $2 \le k < v$.
  - `Papers.arxiv_2509_24173.uSSRepairedMSEAt_distPAlpha_one_sub_bdError`
    (`SchemeComparisons.lean`) proves the $\frac{2(k-1)}{v-k}$ gap under the sign-repaired
    `uSSL2Repaired`.
  - Crucially, Corollary 6 ($M^*(w, v, \epsilon) < \min_{k \in [v-1]} R(Q_{\mathrm{uSS}, k}, \hat{P}_{\mathrm{uSS}, k})$)
    holds verbatim under **both** the literal printed $L_2(k)$ (by evaluating at
    $P^{(1-d)}$ for small $d > 0$ in `uSSMSEAt_distPAlpha_sub_bdError` and
    `bdError_lt_sSup_uSSMSEAt`) and the sign-repaired $L_2^{\mathrm{rep}}(k)$
    (`bdError_lt_sSup_uSSRepairedMSEAt`), as assembled in
    `Papers.arxiv_2509_24173.cor_uSSStrictSuboptimal` and
    `Papers.arxiv_2509_24173.cor_uSSStrictSuboptimal_scheme` (`MainResults.lean`).
