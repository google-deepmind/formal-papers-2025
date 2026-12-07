# On a New Congruence in the Catalan Triangle (`arXiv:2503.05013`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jovan Mikić, *"On a New Congruence in the Catalan Triangle"* ([`arXiv:2503.05013`](https://arxiv.org/abs/2503.05013)), covering all definitions, auxiliary divisibility propositions, $M$-sum identities, main alternating convolution and divisibility theorems, and order-$2$ and order-$l$ generalized Schröder lattice-path enumeration formulas in Sections 1–7.

## Formalization Notes

None.

All definitions, propositions, lemmas, theorems, and remarks in the compiled LaTeX source of Jovan Mikić, *"On a New Congruence in the Catalan Triangle"* (`arXiv:2503.05013`, `main.tex`, lines 1–764 up to `\end{document}`) hold faithfully as formalized in `Papers.arxiv_2503_05013`.

## Source & Attribution

- **Title**: *On a New Congruence in the Catalan Triangle*
- **Author(s)**: Jovan Mikić
- **Copyright**: Copyright © 2025 Jovan Mikić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.05013 (`arXiv:2503.05013v1`, publication date `2025-03-06`); arXiv math.CO (2025) (`arxiv_metadata.json` is absent from the staged source directory, so no separate `vN` version suffix is recorded beyond `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2503_05013.lean`, `Papers/arxiv_2503_05013/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Scope**: Complete formalization of the compiled source (`main.tex`, lines 1–764 up to `\end{document}`), including:
  - Catalan triangle $C(n, k)$ closed forms, recurrences, row sums $\sum_{k=0}^n C(n,k) = C_{n+1}$, and the general slope-$1/l$ ballot theorem for East–North lattice paths (`PaperLib.Combinatorics.BallotPath.SlopeBallot`), specializing to $C(n, k)$ ($l = 1$) and the order-$3$ Fuss–Catalan numbers $C_n^{(3)}$ ($l = 2$, $(2n, n)$).
  - Order-$l$ super-diagonal Delannoy paths $\mathrm{Schr}(n, m, j, l)$ and $\mathrm{Schr}(n, m, l)$ (`PaperLib.Combinatorics.BallotPath.SchroderOrder`), last-step decomposition recurrences, and exact enumeration formulas.
  - General $M$-sums $M_S(n, j, t; a)$ and $P$-sums $M_P(n, j, 0; a)$, the alternating Catalan convolution $S(2n, m)$, and the auxiliary family $Q(2n, m, a)$ with $\mathrm{lcm}(\binom{a+n}{a}, \binom{2n}{n}) \mid Q(2n, m, a)$ (`MSums`).
  - Auxiliary coefficients $T(n, j)$ and binomial divisibilities (Propositions 1–5 and Remark 1, `Auxiliary`).
  - Exact closed form $S(2n, 1) = (-1)^n C_n^{(3)} C_n (2n^2 + n + 1)$ and divisibility $C_n^{(3)} \mid S(2n, m)$ (`MainFormula`, Lemma 1, Theorems 1–2).
  - Divisibility $\binom{2n}{n} \mid S(2n, m)$ for $n \ge 0$ and $m \ge 1$ (`Divisibility`, Theorem 3).
  - Combinatorial interpretation of $T(n, j)$ as $\mathrm{Schr}(n, 2n, j, 2)$ and generalizations to arbitrary $m \ge ln$ and order $l \ge 1$ (`SchroderPaths`, Theorems 4–5, Remarks 2–3).
- **Notation Convention**: Following Section 1 of the manuscript, *"non-negative integer"* means $\mathbb{N}$ ($0, 1, \dots$) whereas *"natural number"* means positive integer ($1 \le m, 1 \le n$). All paper-specific Lean definitions and theorems reside in `namespace Papers.arxiv_2503_05013`.
- **Source Discrepancies**: None. See `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Reusable Ballot & Catalan Triangle | [`PaperLib.Combinatorics.BallotPath.SlopeBallot`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/BallotPath/SlopeBallot.lean) | `Nat.catalanTriangle`, `Nat.catalanTriangle_eq_div`, `Nat.catalanTriangle_succ_recurrence`, `Nat.sum_catalanTriangle_eq_catalan_succ`, `Nat.two_mul_add_one_mul_raneyCatalan_three`, `Combinatorics.IsSlopeSubdiagonal`, `Combinatorics.mul_card_isSlopeSubdiagonal`, `Combinatorics.card_isSlopeSubdiagonal_one`, `Combinatorics.card_isSlopeSubdiagonal_two_eq_raneyCatalan` |
| Reusable Order-$l$ Schröder Paths | [`PaperLib.Combinatorics.BallotPath.SchroderOrder`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/BallotPath/SchroderOrder.lean) | `Combinatorics.IsSuperSlopeDelannoy`, `Combinatorics.schroderOrderPaths`, `Combinatorics.schroderOrderTotalPaths`, `Combinatorics.card_schroderOrderPaths_recurrence`, `Combinatorics.mul_card_schroderOrderPaths`, `Combinatorics.mul_card_schroderOrderTotalPaths` |
| §1–2 $M$-Sums, $S(2n,m)$, $Q(2n,m,a)$ | [`MSums.lean`](Papers/arxiv_2503_05013/MSums.lean) | `binomWeightSum`, `mSum`, `binomWeightSum_eq_mSum_zero`, `mSum_succ`, `binomProdWeight`, `pSum`, `mSum_binomProdWeight`, `catalanKernel`, `catalanAltSum`, `catalanAltSum_eq_sum`, `qKernel`, `qSum`, `mSum_qSum_zero`, `mSum_qSum_one`, `lcm_dvd_qSum` |
| §3, §5.2, §6.1, §6.3–6.5 Auxiliary Props 1–5 | [`Auxiliary.lean`](Papers/arxiv_2503_05013/Auxiliary.lean) | `tCoeff`, `tCoeffNat`, `two_mul_add_one_dvd_tCoeff_num`, `prop1_isInt`, `mul_tCoeffNat_eq`, `prop1_eq_div`, `prop2_dvd`, `prop2_isInt`, `prop3_dvd`, `prop4_dvd`, `prop5_dvd`, `remark1_dvd` |
| §4, §5.1, §5.3 Lemma 1 & Theorems 1–2 | [`MainFormula.lean`](Papers/arxiv_2503_05013/MainFormula.lean) | `lemma1_mSum_eq_tCoeff`, `lemma1_mSum_eq_rat`, `theorem1_int`, `theorem1_rat`, `raneyCatalan_three_dvd_mSum`, `theorem2_dvd` |
| §6.2, §6.6 Theorem 3 | [`Divisibility.lean`](Papers/arxiv_2503_05013/Divisibility.lean) | `theorem3_first_part`, `centralBinom_dvd_mSum_one`, `centralBinom_dvd_mSum_succ`, `theorem3_dvd`, `catalanAltSum_two_one_quot`, `theorem2_and_theorem3_joint_witness` |
| §7 Theorems 4–5 & Remarks 2–3 | [`SchroderPaths.lean`](Papers/arxiv_2503_05013/SchroderPaths.lean) | `schroder_order_two_recurrence`, `theorem5_mul`, `theorem5_nat`, `theorem5_rat`, `theorem4_nat`, `theorem4_rat`, `remark3_refined_mul`, `remark3_refined`, `remark3_total_mul`, `remark3_total` |

## Umbrella Import

Import the entire formalization via:

```lean
import Papers.arxiv_2503_05013
```

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2503_05013'
```
