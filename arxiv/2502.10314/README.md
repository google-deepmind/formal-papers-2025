# Interval Selection with Binary Predictions (`arXiv:2502.10314`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Christodoulos Karavasilis, *Interval Selection with Binary
Predictions* (`arXiv:2502.10314`), built on `Mathlib` and verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

All sound definitions, algorithms, observations, lemmas, theorems, and corollaries of Sections 3
and 4 are formalized and proved unconditionally under standard Lean axioms, with no `sorry`s and
no megatheorem axioms. Two compiled claims in Section 4.1 — Theorem 4.3 (`theo:unw-rev-robust`)
and Corollary 4.4 — are false as stated for every $k \ge 1$ and are formally disproved alongside
a positive $(6k)$-robustness companion (see `## Formalization Notes`).
Lemma 4.9 in Section 4.2 requires either bounded robustness or greediness and is accompanied by a
formal counterexample without those assumptions together with sharp proofs under either assumption.

## Source & Attribution

- **Title**: *Interval Selection with Binary Predictions*
- **Author(s)**: Christodoulos Karavasilis
- **Copyright**: Copyright © 2025 Christodoulos Karavasilis (`\copyrightyear{2025}`)
- **Source**: https://arxiv.org/abs/2502.10314 (`arXiv:2502.10314v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Theorem 4.3 (`theo:unw-rev-robust`, `main.tex:358-405`) and Corollary 4.4 (`main.tex:407-409`, `arXiv:2502.10314`)**:
   Theorem 4.3 claims $(2k+1)$-robustness of `Revoke-Unit` with at most $k$ distinct interval lengths, and Corollary 4.4 claims the $\mathrm{ALG} \ge \max(\mathrm{OPT} - \eta, \mathrm{OPT} / (2k+1))$ trade-off for `Revoke-Unit`. The charging proof of Theorem 4.3 treats a partial-conflict replacement by an interval $I$ with $\mathrm{Prd}(I) = 1$ as increasing the maximum charge of an active interval from $2k$ to $2k + 1$. However, `Revoke-Unit` permits a newly arriving interval $I_{\mathrm{mid}}$ with $\mathrm{Prd}(I_{\mathrm{mid}}) = 1$ to partially conflict with and simultaneously revoke **two** unmarked intervals $L_0, R_0 \in S$ (one on each side). When each of $L_0$ and $R_0$ already sits at the bottom of a $k$-step proper-inclusion chain carrying $2k$ disjoint optimal intervals, displacing both merges their charges onto $I_{\mathrm{mid}}$, yielding $\mathrm{ALG} = 1$ and $\mathrm{OPT} \ge 4k > 2k + 1$ for every $k \ge 1$. Both claims are disproved for every $k \ge 1$ under all standing and local hypotheses in `Papers.arxiv_2502_10314.revokeUnitAlg_not_two_mul_add_one_robust` and `Papers.arxiv_2502_10314.revokeUnitAlg_not_max_two_mul_add_one_tradeoff`, with concrete $k = 1$ standing-hypothesis non-vacuity witness `Papers.arxiv_2502_10314.revokeUnit_refutation_nonvacuity_k1` (7 distinct intervals of length $20$, $\mathrm{ALG} = 1$, $\mathrm{OPT} = 4 > 3$). In addition, a partial-conflict replacement does not restrict the length of the replacing interval, so a marked interval of larger length can start a second proper-inclusion chain after a partial-conflict swap. Under the actual algorithm rules, `Revoke-Unit` is $(6k)$-robust (`Papers.arxiv_2502_10314.revokeUnitAlg_six_mul_robust`, with trade-off companion `Papers.arxiv_2502_10314.revokeUnitAlg_tradeoff_six_mul`), and restricting to `Prd ≡ false` recovers `BK2K`'s $(2k)$-competitiveness (`Papers.arxiv_2502_10314.bk2k_two_mul_competitive`). No downstream results depend on Theorem 4.3 or Corollary 4.4 (Section 4.2 proportional-weight results are logically independent and formalized in full).

2. **Lemma 4.9 (`main.tex:445-478`, `arXiv:2502.10314`)**:
   The literal statement claims that any $\alpha$-increasing algorithm (greedy or non-greedy) cannot be better than $(2\alpha + 1)$-consistent. Without bounded robustness or greediness, `Naive` (`Papers.arxiv_2502_10314.naiveAlg`) is a counterexample for every $\alpha > 0$: it is non-greedy, vacuously $\alpha$-increasing (it never accepts a conflicting interval), and $1$-consistent (`Papers.arxiv_2502_10314.naiveAlg_alpha_increasing_counterexample`). The proof in `main.tex:448-478` relies on Observations 4.6–4.7 (bounded robustness) — or greediness — to force the algorithm to accept the initial interval $I_1$ with $\mathrm{Prd}(I_1) = 0$. Under either bounded robustness (`Papers.arxiv_2502_10314.alpha_increasing_consistency_lower_bound_of_robust`) or greediness (`Papers.arxiv_2502_10314.alpha_increasing_consistency_lower_bound_of_greedy`), the sharp $(2\alpha + 1)$ lower bound holds for every $\alpha > 0$.

3. **Lemma 4.2 (`main.tex:350-354`, `arXiv:2502.10314`)**:
   Lemma 4.2 itself is true as stated and is proved in `Papers.arxiv_2502_10314.revokeUnitAlg_tight_instance` and `Papers.arxiv_2502_10314.revokeUnitAlg_not_better_than_opt_sub_error` using a 3-interval partial-conflict instance (`[0, 4)`, `[-2, 2)`, `[2, 6)`), where $\mathrm{OPT} = 2$, $\eta = 1$, and $\mathrm{ALG} = 1 = \mathrm{OPT} - \eta$. The remark at `main.tex:350` refers to the nested instance of Theorem 3.3, on which `Revoke-Unit`'s proper-inclusion rule revokes $I_1$ for $I_2 \subset I_1$ and produces $\mathrm{ALG} = 2 > \mathrm{OPT} - \eta = 1$.

## Module Structure & Paper Correspondence

Root export module: `Papers/arxiv_2502_10314.lean` (namespace `Papers.arxiv_2502_10314`).
Upstream reuse: `Real.goldenRatio` from `Mathlib.NumberTheory.Real.GoldenRatio`.

| Source Item (`main.tex`) | Module | Lean Declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| §2 Model, conflicts, weights, error $\eta$, consistency, robustness (`main.tex:145-196`) | `Defs.lean` | `RealInterval`, `Conflicts`, `Subsumes`, `PartialConflict`, `unitWeight`, `propWeight`, `IsIndependent`, `IsOptimal`, `OnlineAlg`, `totalError`, `IsConsistent`, `IsRobust`, `IsRobustBoundedLengths` | Proved |
| Algorithm 1 `Naive` (`alg:naive`, `main.tex:201-210`) | `Irrevocable.lean` | `naiveAlg`, `naiveAlg_isIrrevocable` | Proved |
| Theorem 3.1 (`theo:unw-naive-pos`, `main.tex:214-217`) | `Irrevocable.lean` | `naiveAlg_unit_performance` | Proved |
| Corollary 3.2 (`main.tex:224-226`) | `Irrevocable.lean` | `naiveAlg_unit_one_consistent`, `naiveAlg_prop_one_consistent` | Proved |
| Theorem 3.3 (`theo:unw-naive-neg`, `main.tex:228-231`) | `Irrevocable.lean` | `irrevocable_unit_lower_bound` | Proved |
| Corollary 3.4 (`main.tex:259-261`) | `Irrevocable.lean` | `naiveAlg_unit_optimal` | Proved |
| Theorem 3.5 (`theo:prop-naive-pos`, `main.tex:266-269`) | `Irrevocable.lean` | `naiveAlg_prop_performance` | Proved |
| Theorem 3.6 (`theo:prop-naive-neg`, `main.tex:276-279`) | `Irrevocable.lean` | `irrevocable_prop_lower_bound` | Proved |
| Corollary 3.7 (`main.tex:312-314`) | `Irrevocable.lean` | `naiveAlg_prop_optimal` | Proved |
| Algorithm 2 `Revoke-Unit` (`alg:unw-revoke`, `main.tex:321-338`) | `RevokeUnit.lean` | `RevokeUnitState`, `revokeUnitAlg` | Proved |
| Theorem 4.1 (`main.tex:341-343`) | `RevokeUnit.lean` | `revokeUnitAlg_performance`, `revokeUnitAlg_one_consistent` | Proved |
| Lemma 4.2 (`main.tex:352-354`) | `RevokeUnit.lean` | `revokeUnitAlg_tight_instance`, `revokeUnitAlg_not_better_than_opt_sub_error` | Proved |
| Theorem 4.3 (`theo:unw-rev-robust`, `main.tex:358-360`) | `RevokeUnitRefutation.lean`, `RevokeUnit.lean` | `revokeUnitAlg_not_two_mul_add_one_robust`, `revokeUnit_refutation_nonvacuity_k1`, `revokeUnitAlg_six_mul_robust`, `bk2k_two_mul_competitive` | Refuted (+ $(6k)$ companion) |
| Corollary 4.4 (`main.tex:407-409`) | `RevokeUnitRefutation.lean`, `RevokeUnit.lean` | `revokeUnitAlg_not_max_two_mul_add_one_tradeoff`, `revokeUnitAlg_tradeoff_six_mul` | Refuted (+ $(6k)$ companion) |
| Lemma 4.5 (`main.tex:413-415`) & Algorithm 3 `LR` (`alg:garay_prop`, `main.tex:416-427`) | `ProportionalBounds.lean` | `lrAlg`, `lrAlg_isAlphaIncreasing`, `lrAlg_isGreedy`, `lrAlg_competitive` | Proved |
| Observation 4.6 (`main.tex:430-432`) | `ProportionalBounds.lean` | `no_one_consistent_and_bounded_robust` | Proved |
| Observation 4.7 (`main.tex:437-439`) | `ProportionalBounds.lean` | `bounded_robust_must_accept_large`, `bounded_robust_must_reject_small` | Proved |
| Definition 4.8 ($\alpha$-increasing, `main.tex:441-444`) | `Defs.lean` | `OnlineAlg.IsAlphaIncreasing` | Proved |
| Lemma 4.9 (`main.tex:445-447`) | `ProportionalBounds.lean` | `naiveAlg_alpha_increasing_counterexample`, `alpha_increasing_consistency_lower_bound_of_robust`, `alpha_increasing_consistency_lower_bound_of_greedy` | Repaired (+ counterexample) |
| Algorithm 4 `Revoke-Proportional` (`alg:prop-revoke2`, `main.tex:481-497`, `main.tex:479`) | `RevokeProportional.lean` | `RevokePropState`, `revokePropAlg`, `revokePropAlg_one_increasing` | Proved |
| Theorem 4.10 (`theo:prop-consistent`, `main.tex:499-501`) | `RevokeProportional.lean` | `revokePropAlg_consistent` | Proved |
| Theorem 4.11 (`main.tex:540-542`) & threshold (`main.tex:580`) | `RevokeProportional.lean` | `revokePropAlg_robust`, `revokePropAlg_consistency_lt_lr_iff` | Proved |

## Build and Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2502_10314
lake exe module-system Papers.arxiv_2502_10314
lake exe runLinter --no-build
```
