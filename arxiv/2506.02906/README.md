# Formalization of `arXiv:2506.02906v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Power Enhancement of Permutation-Augmented Partial-Correlation Tests via
Fixed-Row Permutations* by Tianyi Wang, Guanghui Wang, Zhaojun Wang, and Changliang Zou
(`arXiv:2506.02906v1`).

## Source & Attribution

- **Title**: *Power Enhancement of Permutation-Augmented Partial-Correlation Tests via Fixed-Row Permutations*
- **Author(s)**: Tianyi Wang, Guanghui Wang, Zhaojun Wang, Changliang Zou
- **Copyright**: Copyright © 2025 Tianyi Wang, Guanghui Wang, Zhaojun Wang, Changliang Zou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.02906 (`arXiv:2506.02906v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All mathematical definitions, examples, algorithms, remarks, propositions, and theorems in
  `main.tex` (Sections 1–2 and Appendices A.1–A.5) are formalized
  with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Section 3 (`Simulation Studies`, Table 1, and Figures 1–2) reports empirical Monte Carlo
  simulation experiments and is outside the scope of mathematical theorem formalization.

## Formalization Notes

Two boundary issues in `main.tex` (`arXiv:2506.02906v1`) were
identified during formalization; for each, a compiling counterexample under all standing and local
hypotheses and sharp repaired theorems are proved under standard Lean axioms:

1. **Half-tie conformal $p$-value at the $\alpha$-level bound in Remark 1 (`rmk:tight`,
   `main.tex:245-248`) and Appendix A.2 (`sec:specific_case`, `main.tex:413-433`)**:
   - *Source statement*: For paired F-statistics $(T_{i,0}, T_{0,i})$ with Eq. (2)'s half-tie
     conformal $p$-value (`eq:pval`, `main.tex:172` and `main.tex:423`),
     $$p_{\mathrm{val}} = \frac{1}{B+1}\left[1 + \sum_{i=1}^B \mathbb{I}(T_{0} > T_{i}) + \frac{1}{2}\mathbb{I}(T_{0} = T_{i})\right],$$
     if $P_{\pi_i \mid \mathcal{R}} Z = Z$ for all $P_{\pi_i \mid \mathcal{R}} \in \mathcal{S}_{n \mid \mathcal{R}}$, then $\Pr(p_{\mathrm{val}} \le \alpha \mid \mathcal{H}_0) \le \alpha$.
   - *Boundary issue*: Appendix A.2 appeals to Theorem 2 of Hemerik and Goeman (*TEST* 27
     (2018), 811–825), which establishes $\alpha$-level validity for the tie-inclusive
     randomization $p$-value $p_{\mathrm{val}}^{\ge} = \frac{1}{B+1}\left[1 + \sum_{i=1}^B
     \mathbb{I}(T_{0} \ge T_{i})\right]$ (weighting ties by $1$ rather than $1/2$). When ties
     $T_0 = T_i$ occur with positive probability under $\mathcal{H}_0$ (for example, when $\epsilon
     = 0$ almost surely or $\epsilon$ has a discrete exchangeable distribution), the half-tie
     $p$-value can violate $\Pr(p_{\mathrm{val}} \le \alpha \mid \mathcal{H}_0) \le \alpha$.
     Specifically, in the Example 1 paired design with $n = 4 > 2p$, $p = 1$, $B = 1$, target row
     set $\mathcal{R} = \{2, 3\}$ (1-indexed; `{1, 2}` in `Fin 4`), $X = (1, 0, 1, 0)^\top \notin
     \mathcal{C}(Z)$, $Z = (0, 1, 1, 0)^\top$, $|\mathcal{S}_{4 \mid \mathcal{R}}| = 2$, arbitrary
     $\theta$, and centered non-zero exchangeable noise
     $P = \frac{1}{2}\delta_{(1,1,1,1)^\top} + \frac{1}{2}\delta_{-(1,1,1,1)^\top}$, we have
     $T_{1,0} = T_{0,1}$ and $p_{\mathrm{val}} = 3/4$ almost surely, so
     $\Pr(p_{\mathrm{val}} \le 3/4 \mid \mathcal{H}_0) = 1 > 3/4$.
   - *Counterexample and sharp repairs* (`Papers/arxiv-2506.02906/TightBound.lean`):
     - Counterexample: `Papers.arxiv_2506_02906.remark1_counterexample_with_ties`.
     - Repair 1 (tie-inclusive $p$-value):
       `Papers.arxiv_2506_02906.remark1_tight_bound_tieInclusive` proves
       $\Pr(p_{\mathrm{val}}^{\ge} \le \alpha \mid \mathcal{H}_0) \le \alpha$ unconditionally for
       all $\alpha \ge 0$ and arbitrary exchangeable noise when $P_{\pi \mid \mathcal{R}} Z = Z$.
     - Repair 2 (no-ties regime on distinct non-identity draws):
       `Papers.arxiv_2506_02906.remark1_tight_bound_of_no_ties` proves
       $\Pr(p_{\mathrm{val}} \le \alpha \mid \mathcal{H}_0) \le \alpha$ for Eq. (2)'s exact
       half-tie `conformalPValue` when $B$ distinct non-identity permutations are drawn uniformly
       from $\mathcal{S}_{n \mid \mathcal{R}} \setminus \{1\}$ (`DistinctNonIdDraws`) and distinct
       group elements yield almost surely distinct null residual norms
       $\|(I - H_{X,Z}) P_g^{-1} \epsilon\|_2^2$, with non-vacuity verified in
       `Papers.arxiv_2506_02906.remark1_no_ties_nonvacuity`.

2. **Strict vs. non-strict remainder bound and sign typography in Proposition 1 (`prop:angle`,
   `main.tex:254-260`) and Appendix A.4 (`sec:power`, `main.tex:458-476`)**:
   - *Source statement*: Proposition 1 (`main.tex:257`) writes
     $$\Pr(p_{\mathrm{val}} \le \alpha) \ge \Pr\big(\max_{P_\pi \in \mathcal{S}_n} g(P_\pi, \epsilon; X, Z) \le \beta^2 \cdot F_{D_{\mathcal{R}}}^{-1}(\alpha + O(B^{-1/2}(\log B)^{1/2}); X, Z)\big) + O(B^{-1}),$$
     while Appendix A.4 (`main.tex:466-469`) uses $-$ signs for both $O(\cdot)$ terms, omits the
     half-tie weight $\frac{1}{2}\mathbb{I}(T_{i,0} = T_{0,i})$ in `main.tex:466`, and retains the
     non-strict inequality $\max_{P_\pi \in \mathcal{S}_n} g(P_\pi, \epsilon; X, Z) \le \beta^2
     F_{D_{\mathcal{R}}}^{-1}(\alpha - \delta_B; X, Z)$.
   - *Boundary issue*: When ties $T_{i,0} = T_{0,i}$ hold identically—for instance, $n = 3 > 2p$,
     $p = 1$, $X = (1, 1, 1)^\top \notin \mathcal{C}(Z)$, full-column-rank $Z = (1, 0, 0)^\top$
     ($\mathrm{rank}(Z) = 1$), $\mathcal{R} = \emptyset$, and $\alpha = 1/2$—every permutation fixes
     $X$, so $T_{i,0} = T_{0,i}$ and $p_{\mathrm{val}} = \frac{1 + B/2}{B+1} > 1/2$ everywhere
     (left-hand rejection probability $0$), whereas $g(P_\pi, \epsilon; X, Z) = 0 \le \beta^2
     F_{D_{\mathcal{R}}}^{-1}(1/2 - \delta; X, Z) = 0$ everywhere (right-hand probability $1 - r >
     0$ for every $r < 1$ and every probability measure $P$, including any exchangeable noise law).
     In addition, `main.tex:257` prints $+$ signs where Appendix A.4 (`main.tex:467-469`) derives
     $-$ signs.
   - *Counterexample and sharp repair* (`Papers/arxiv-2506.02906/PowerLowerBound.lean`):
     - Counterexample: `Papers.arxiv_2506_02906.proposition1_counterexample_nonStrict`.
     - Sharp repair: `Papers.arxiv_2506_02906.proposition1_power_lower_bound` proves the
       finite-sample power lower bound with strict remainder inequality
       $\max_{\pi \in \mathcal{S}_n} g(P_\pi, \epsilon; X, Z) < \beta^2
       F_{D_{\mathcal{R}}}^{-1}(\alpha - \delta_B; X, Z)$ minus $B^{-1}$, with explicit slack
       $\delta_B = \frac{1}{B} + \sqrt{\frac{\log B}{2B}} = O(B^{-1/2}(\log B)^{1/2})$
       (`Papers.arxiv_2506_02906.isBigO_powerQuantileSlack`).

## Module Map

- [Papers/arxiv-2506.02906.lean](Papers/arxiv_2506_02906/) — Umbrella module re-exporting all
  formalized components.
- [Defs.lean](Papers/arxiv_2506_02906/Defs.lean) — Fixed-row permutation subgroup $\mathcal{S}_{n \mid \mathcal{R}}$ and
  fibers $\mathcal{S}_{n \mid \mathcal{R}, k \to j}$, left row-permutation actions on Euclidean
  vectors and matrices, column spaces, orthogonal residual projections, paired F-statistics
  $(T_{i,0}, T_{0,i})$ (Eq. 1), transferability (Condition 1), conformal $p$-value (Eq. 2),
  collinearity residual quantile $F_{D_{\mathcal{R}}}^{-1}$, safety probability, and rank criterion
  $\mu_{\mathcal{R}}(Z)$.
- [Validity.lean](Papers/arxiv_2506_02906/Validity.lean) — Nuisance-parameter invariance and collinearity degeneracy
  ($p_{\mathrm{val}} > 1/2$, Section 1.1), subgroup cardinality $|\mathcal{S}_{n \mid \mathcal{R}}|
  = (n - |\mathcal{R}|)!$ (Section 2.1, Appendix A.1), transferability of paired F-statistics,
  and finite-sample Type I error bound $\Pr(p_{\mathrm{val}} \le \alpha \mid \mathcal{H}_0) <
  2\alpha$ (Theorem 1, Appendix A.1).
- [TightBound.lean](Papers/arxiv_2506_02906/TightBound.lean) — Counterexample and sharp repairs (tie-inclusive $p$-value and
  no-ties regime on distinct non-identity draws, plus non-vacuity witness) for the tightened
  $\alpha$-level bound under $P_\pi Z = Z$ (Remark 1, Appendix A.2).
- [PairedDesign.lean](Papers/arxiv_2506_02906/PairedDesign.lean) — Paired design collinearity under row swaps (Example 1),
  identifiability $X \notin \mathcal{C}(Z)$, target row-set analysis
  $\mathcal{R} = \{2, \dots, p+2\}$ (Section 1.2), and necessity of the initial shield for single
  fixed rows (Appendix A.3).
- [PowerLowerBound.lean](Papers/arxiv_2506_02906/PowerLowerBound.lean) — Finite-sample power lower bound via Hoeffding's
  inequality (repaired Proposition 1, Appendix A.4) and counterexample to the non-strict remainder
  bound.
- [PowerAndGreedy.lean](Papers/arxiv_2506_02906/PowerAndGreedy.lean) — Zero-quantile and rank-criterion monotonicity
  (Proposition 2, Appendix A.5), two-stage greedy row-selection algorithm (Algorithm 1), and
  rank-equality criterion for subspace membership (Remark 2).
