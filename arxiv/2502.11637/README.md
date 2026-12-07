# On the Definition of "Almost LUR (ALUR)" Notion (`arXiv:2502.11637v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the definition of "almost LUR (ALUR)" notion*
- **Author(s)**: Constantin Zalinescu
- **Copyright**: Copyright © 2025 Constantin Zalinescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.11637 (`arXiv:2502.11637v2`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, proof-gap analyses, counterexamples, and theorems in Constantin Zalinescu's preprint *On the definition of "almost LUR (ALUR)" notion* (`arXiv:2502.11637v2`, `main.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib`, `TauCeti`, and the reusable Banach-space geometry modules `PaperLib.Analysis.NormedSpace.AlmostLUR.Basic` and `PaperLib.Analysis.NormedSpace.AlmostLUR.Duality`.

Specifically, the formalization establishes:

1. **Iterated Limits and Almost LUR Definitions (Definitions A–D)**:
   - Formalization of row-convergent iterated limits $\lim_m \lim_n \gamma_{m,n} = \gamma$ (`Definition A`, `iteratedLimit`) and Zalinescu's reformulation using bounded iterated inferior limits $\lim_m \liminf_n \gamma_{m,n} = \gamma$ (`Definition B`, `isALURPoint`, `isWALURPoint`, `isWeakStarALURPoint`), together with proof that Definition B strengthens Definition A.
   - Formalization of unbounded nested sequences of open balls (`Definition C`, `isUnboundedNestedBalls`), norming sets (`Definition D(a)`, `isNormingSet`), asymptotically norming sets (`Definition D(b)`, `isAsymptoticallyNormed`), sphere-rotund points, MLUR/WMLUR points, nearly rotund points, and CWALUR points.

2. **Critique of Literature Proofs and Midpoint LUR Implications**:
   - Proof that `[BaHuLiTr00, Theorem 6, (a) => (b)]` remains valid under Definition A (`baHuLiTr00_thm6_a_implies_b_defA`).
   - Counterexamples showing why lower bounds $\gamma_{m,n} \ge 1 + c/r_m$ for $n \ge m$ with $r_m \to \infty$ yield $\lim_m \liminf_n \gamma_{m,n} = 1$ without guaranteeing existence of the inner limits $\lim_n \gamma_{m,n}$ (`lower_bound_tail_not_implies_iteratedLimit` and the Banach-space realization `concrete_banach_tail_lower_bound_no_inner_limit`).
   - Complete proof of `ALUR => MLUR` (`alur_implies_mlur`) and `WALUR => WMLUR` (`walur_implies_wmlur`) via unit-ball normalization $v_n = \max(1, \|x + x_n\|)^{-1}(x + x_n)$, alongside a witness on `EuclideanSpace ℝ (Fin 2)` showing that unnormalized $x + x_n$ can leave $B_X$ (`unnormalized_sum_can_leave_unit_ball`).

3. **Relative Compactness of Sequences, CWALUR, and `[ZhZhLi17, Theorems 2.1 & 2.2]`**:
   - Zalinescu's counterexample $y_{2k} = 2k$, $y_{2k+1} = (2k+1)^{-1}$ in $\mathbb{R}$ (`evenOddRealSeq`) illustrating why relative compactness of a sequence requires weakly/norm-compact closure of its range rather than merely one convergent subsequence.
   - Affirmative resolution of Remark 1(ii)–(iii) via weak metrizability of separable weakly compact subsets (`remarkR1_weakCluster_subsequence_upgrade`) and the Remark 2 constant-bidual simplification (`remarkR2_constant_bidual_iteratedLimit`).
   - Complete five-way and four-way equivalences for `[ZhZhLi17, Theorem 2.1]` (`zhZhLi17_theorem2_1`) and `[ZhZhLi17, Theorem 2.2]` (`zhZhLi17_theorem2_2`) formulated with $\lim_m \liminf_n$.

4. **Theorem E (Dual Characterization of Sphere-Rotund and $w^*$-ALUR Functionals)**:
   - Open-ball infimum identity (`openBall_inf_eq`, equation (3)) and nested-ball lower bound inequality (`theoremE_ineq_rz3`, equation (4)).
   - All six cycle implications (`theoremE_a_implies_b`, `theoremE_b_implies_b'`, `theoremE_b'_implies_c`, `theoremE_c_implies_d`, `theoremE_d_implies_e`, `theoremE_e_implies_a`), the six-way equivalence (`theoremE`), the five-way `[BaHuLiTr00, Theorem 6]` corollary (`baHuLiTr00_theorem6`), and the `[BaHuLi04, Proposition 2.5]` equivalence (`baHuLi04_proposition2_5`), together with positive and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` and `WithLp 1 (ℝ × ℝ)`.

## Formalization Notes

- **Unit-norm hypothesis in `openBall_inf_eq` (equation (3), `main.tex` line 1252)**: In the proof of Theorem E, the preprint states equation (3) for $z \in X$, $z^* \in X^*$, and $r > 0$ as $\inf z^*(B(z, r)) = z^*(z) - r$. For a general functional $z^* \in X^*$ the infimum equals $z^*(z) - r\|z^*\|$, so the stated formula requires $\|z^*\| = 1$ (which holds wherever equation (3) is invoked in the proof, since $x^*, y_n^* \in S_{X^*}$). Accordingly, `Papers.arxiv_2502_11637.openBall_inf_eq` includes the normalization hypothesis `(hz' : ‖z'‖ = 1)`.
- **Repaired formulation of `[ZhZhLi17, Theorems 2.1 & 2.2]`**: Following the preprint's critique and proposed resolution, `zhZhLi17_theorem2_1` and `zhZhLi17_theorem2_2` are formalized using the bounded iterated inferior limit $\lim_m \liminf_n$ (`Filter.IsLimLiminf`) and topological relative weak compactness (`IsCompact (closure ...)`).

## Module Map

| Source (`main.tex`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Lines 85–333, 423–424, 1171–1213 | `Papers.arxiv_2502_11637.DefinitionsAndCritique` | `iteratedLimit`, `isALURPoint`, `isWALURPoint`, `isWeakStarALURPoint`, `isUnboundedNestedBalls`, `isNormingSet`, `isAsymptoticallyNormed`, `baHuLiTr00_thm6_a_implies_b_defA`, `lower_bound_tail_not_implies_iteratedLimit`, `concrete_banach_tail_lower_bound_no_inner_limit`, `alur_implies_mlur`, `walur_implies_wmlur`, `unnormalized_sum_can_leave_unit_ball` |
| Lines 903–1161 | `Papers.arxiv_2502_11637.RelativeCompactnessAndCWALUR` | `evenOddRealSeq`, `evenOddRealSeq_has_convergent_subseq`, `not_isCompact_closure_range_evenOddRealSeq`, `remarkR1_weakCluster_subsequence_upgrade`, `remarkR2_constant_bidual_iteratedLimit`, `zhZhLi17_theorem2_1`, `zhZhLi17_theorem2_2` |
| Lines 1216–1383 | `Papers.arxiv_2502_11637.TheoremE` | `openBall_inf_eq`, `theoremE_ineq_rz3`, `theoremE_a_implies_b`, `theoremE_b_implies_b'`, `theoremE_b'_implies_c`, `theoremE_c_implies_d`, `theoremE_d_implies_e`, `theoremE_e_implies_a`, `theoremE`, `baHuLiTr00_theorem6`, `baHuLi04_proposition2_5`, `theoremE_witness_euclidean2`, `theoremE_counterexample_l1_2` |
| Entrypoint | `Papers.arxiv_2502_11637` | Re-exports all modules above |
