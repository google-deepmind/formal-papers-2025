# CNFs and DNFs with Exactly $k$ Solutions (`arXiv:2506.07268`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of all definitions, lemmas, observations, propositions, theorems, and corollaries in
L. Sunil Chandran, Rishikesh Gajjala, and Kuldeep S. Meel, *"CNFs and DNFs with Exactly $k$
Solutions"* (`arXiv:2506.07268`).

## Source & Attribution

- **Title**: *CNFs and DNFs with Exactly $k$ Solutions*
- **Author(s)**: L. Sunil Chandran, Rishikesh Gajjala, Kuldeep S. Meel
- **Copyright**: Copyright © 2025 L. Sunil Chandran, Rishikesh Gajjala, Kuldeep S. Meel
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.07268 (`arXiv:2506.07268v1`); DOI:
  `10.4230/LIPIcs.SAT.2025.9`; Published in *28th International Conference on Theory and
  Applications of Satisfiability Testing (SAT 2025)*, LIPIcs (2025-06-08).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file
  are an AI-generated mathematical formalization adapted from the source preprint. No endorsement
  by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All results are proved unconditionally under standard Lean axioms inside the namespace
`Papers.arxiv_2506_07268` on canonical `BooleanFunction.DNFFormula`, `BooleanFunction.CNF`, and
finite-set carriers:

- **Main Result (Theorem 1.3, `beta_bounds_main` & `alpha_le_twenty_sqrt_logb`)**: For every
  integer $k \ge 3$,
  $$\log_2(bl(k) + 1) \le \beta(k) \le
  \min\bigl\{20\sqrt{\log_2 k}\,\log_2(\log_2 k),\; bl(k) + 1\bigr\},$$
  where $\beta(k)$ is the minimum number of terms (or clauses) in a DNF (or non-empty CNF) formula
  with exactly $k$ satisfying assignments and $bl(k)$ is the block count of the binary
  representation of $k$.
- **Monotone DNF Realization & Hard Instances (`exists_monotoneDNF_size_le_twenty_sqrt_logb`,
  `exists_infinitely_many_beta_ge_loglog`, `beta_two_pow`)**: Every $k \ge 3$ admits a monotone DNF
  with $k$ solutions and at most $20\sqrt{\log_2 k}\log_2(\log_2 k)$ terms, infinitely many $k$
  satisfy $\beta(k) \ge \log_2(\tfrac{1}{2}\log_2 k + 1)$, and $\beta(2^t) = 1$ for all $t$.
- **Open Conjecture (Conjecture 1.4, `BetaPolyLogBlockConjecture`)**: Formalized as an explicit
  `Prop` predicate stating that there exist $C > 0$ and a real polynomial $f$ such that
  $\beta(k) \le C \cdot f(\log_2(bl(k)))$ for all $k \ge 1$.

## Formalization Notes

- **Remark 4.10 (, `cgm25.tex:755–758`, `arXiv:2506.07268`)**: The source paper states
  that for $F_{ij}, F_{i'j'} \in \mathcal{F}_1$, $F_{ij} \cap F_{i'j'} \neq \emptyset$ if and only
  if $i = i'$ and $j = j'$. At $i = 0$, however, $F_{0j} = [0]_{jq} = \emptyset$, so the backward
  direction fails even when $F_{0j} \in \mathcal{F}_1$ (`not_baseBlockSet_inter_nonempty_at_zero`
  in `BaseCaseIdeal.lean`); it holds sharply under the side condition $i \ge 1$
  (`baseBlockSet_inter_nonempty_iff`), while the forward disjointness property
  (`baseBlockSet_disjoint_of_ne`) used throughout the rest of the proof holds unconditionally.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2506_07268.BetaPolyLogBlockConjecture` (Conjecture 1.4, stated as a `Prop` definition rather than a kernel axiom).

## Paper-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| §1, §2.2 Definitions 1.1–1.2, 2.2–2.3, Conjecture 1.4 | `Papers/arxiv_2506_07268/Defs.lean` | `BooleanFunction.CNF`, `satCountDNF`, `satCountCNF`, `betaDNF`, `beta`, `blockCount`, `BlockRun`, `IsValidBlockRepr`, `idealGen`, `alpha`, `alpha_le_self`, `BetaPolyLogBlockConjecture` |
| §1 Definition 1.2 (existence & uniqueness) | `Papers/arxiv_2506_07268/BlockRepresentation.lean` | `blockCount_evalBlockRuns`, `exists_validBlockRepr`, `validBlockRepr_unique` |
| §4.2–4.3 Lemmas 4.2–4.4 | `Papers/arxiv_2506_07268/SplittingAndLifting.lean` | `exists_optimal_family`, `alpha_add_le`, `not_alpha_add_le_at_zero`, `alpha_two_pow_mul_le`, `alpha_two_pow_sub_one_mul_two_pow_le`, `alpha_le_blockCount_add_one`, `blockCount_le_half_log_add_one` |
| §2.4 Theorem 2.4, Corollary 2.5; §3 Theorem 3.1, Observations 3.2–3.3; §4.1 Observation 4.1 | `Papers/arxiv_2506_07268/IdealsAndDNF.lean` | `IsMonotoneDNF`, `monotoneDNFOfFamily`, `exists_monotoneDNF_of_family`, `exists_monotoneDNF_of_idealGen_card`, `familyOfMonotoneDNF`, `alpha_le_of_isMonotoneDNF`, `betaMonotoneDNF_eq_alpha`, `beta_le_alpha`, `inclusion_exclusion_finset`, `satCountDNF_eq_inclusion_exclusion`, `card_idealGen_eq_inclusion_exclusion`, `satCountTerm_eq_zero_or_two_pow` |
| §3 Observation 3.4 | `Papers/arxiv_2506_07268/SignedPowTwoBlocks.lean` | `sumPow2`, `evalSignedPow2`, `blockCount_add_two_pow_le`, `blockCount_le_add_two_pow`, `blockCount_le_of_signed_pow_two_sum`, `blockCount_le_sumPow2_sub` |
| §3 Lemma 3.5, Corollary 3.6 | `Papers/arxiv_2506_07268/LowerBound.lean` | `blockCount_add_one_le_two_pow_dnf`, `blockCount_add_one_le_two_pow_cnf`, `logb_blockCount_add_one_le_beta`, `logb_blockCount_add_one_le_alpha`, `exists_nonempty_cnf_and_dnf_satCount_pos` |
| §4.4, Appendix A.2 Remarks 4.9–4.12, Corollary 4.13, Observations 4.14–4.17, Lemma 4.18, Corollary 4.19 | `Papers/arxiv_2506_07268/BaseCaseIdeal.lean` | `BaseGround`, `baseS`, `baseT`, `baseBlockSet_disjoint_baseAll`, `baseBlockSet_disjoint_of_ne`, `beta_add_sum_F1`, `sum_F0_eq`, `fij_beta_identity`, `baseS_inter_baseT`, `baseS_inter_baseS`, `baseT_inter_baseT`, `baseS_powerset_inter`, `baseT_powerset_inter`, `baseGenST_inf_eq_of_three_le`, `card_idealGen_baseST_sub`, `card_idealGen_baseST`, `alpha_card_idealGen_baseST_le` |
| §4.3 Theorem 4.5; §4.4 Observations 4.20–4.23, Lemma 4.24, Corollary 4.25 | `Papers/arxiv_2506_07268/BaseCaseBound.lean` | `alpha_system2_le`, `baseT1_add_baseT2`, `alpha_baseT1_le`, `alpha_signed_grid_sum_le`, `exists_coeff_baseT2_eq`, `alpha_baseT2_add_one_le`, `alpha_two_pow_three_sq_add_le`, `alpha_two_pow_three_sq_add_le_ceil_logb` |
| §4.4 Observations 4.6, 4.8, Lemma 4.7; Appendix A.1; §1 Theorem 1.3 | `Papers/arxiv_2506_07268/MainBound.lean` | `exists_blockScale_decomp`, `alpha_three_sq_add_mul_two_pow_add_le`, `ceil_half_logb_add_one_lt`, `alpha_le_twenty_sqrt_logb`, `beta_bounds_main`, `beta_two_pow`, `exists_monotoneDNF_size_le_twenty_sqrt_logb`, `exists_infinitely_many_beta_ge_loglog` |
| Root Barrel | `Papers/arxiv_2506_07268.lean` | Re-exports all modules above |
