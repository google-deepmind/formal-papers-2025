# Overpartitions and Kaur, Rana, and Eyyunni's Mex Sequences (`arXiv:2505.22588`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Brian Hopkins and James A. Sellers, *Overpartitions and Kaur, Rana, and Eyyunni's Mex Sequences* (`HS_KaurRanaEyyunni_0526.tex`, `arXiv:2505.22588v1`).

## Status and Scope

- **Complete scope, zero `sorry`s, standard Lean axioms only**: Every compiled definition, lemma, proposition, theorem, corollary, small-`n` example, and verification table in `HS_KaurRanaEyyunni_0526.tex` is formalized in `namespace Papers.arxiv_2505_22588` and proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external axiomatized theorems or conjecture assumptions.
- **Proof-step discrepancy resolved**: As documented in [Formalization Notes](#formalization-notes), all theorem and corollary statements in the paper hold unconditionally as written. Only the printed parity congruence and intermediate bound in the backwards recurrence of Theorem 2.3 (`HS_KaurRanaEyyunni_0526.tex:254, 257-260`) — together with a missing prime at `HS_KaurRanaEyyunni_0526.tex:268` — contain typographical discrepancies. The formalization proves the sharp repaired recurrence (`mexToOverpartition`) matching the paper's own Example 2.4(a)–(b) and Table 4, and includes a verified counterexample (`paperLiteralSigma_counterexample`) showing why the literal printed parity condition fails.

## Source & Attribution

- **Title**: *Overpartitions and Kaur, Rana, and Eyyunni's mex sequences*
- **Author(s)**: Brian Hopkins, James A. Sellers
- **Copyright**: Copyright © 2025 Brian Hopkins, James A. Sellers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.22588v1 (`arXiv:2505.22588v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Inventory

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [Papers/arxiv_2505_22588.lean](Papers/arxiv_2505_22588/) | Root export umbrella importing all five paper modules |
| [Defs.lean](Papers/arxiv_2505_22588/Defs.lean) | Mex sequence length `mexSeqLen`, `P_r^{\mathrm{mex}}(n)` (`mexPartitions`), `P_e^{>r}(n)` (`noEvenLtPartitions`), `P_{o,2}^{>r}(n)` (`OddTwoColorPartition`), `\overline{P}_r(n)` (`restrictedOverpartitions`), `HasNoGaps`, part-wise sum `partwiseAdd` (`⊕`), Section 1 examples (Example 1.3 and Section 2 part-wise sum example) |
| [ClassicalMaps.lean](Papers/arxiv_2505_22588/ClassicalMaps.lean) | Section 1 examples `p(4) = 5` and `\overline{p}(4) = 14`; conjugation bijection (Proposition 1.8, Table 1); Glaisher's base-`2` split/merge bijection `glaisherEquiv` (Table 2); `r = 1` overpartition bijection `rOneOverpartitionEquiv` (Proposition 2.1, Table 3) |
| [MexBijection.lean](Papers/arxiv_2505_22588/MexBijection.lean) | Combinatorial bijection `mexSeqOverpartitionEquiv : P_r^{\mathrm{mex}}(n) ≃ \overline{P}_r(n)` (Theorem 2.3), sharpness witness at `r = 0`, Example 2.4(a)–(c), Table 4 (`r = 2, 3`, `n = 7`), and counterexample to the printed parity test (`paperLiteralSigmaStep`, `paperLiteralSigma_counterexample`) |
| [ParityBijections.lean](Papers/arxiv_2505_22588/ParityBijections.lean) | Odd-`r` bijection `oddROverpartitionEquiv` (Proposition 2.5, Table 5 at `n = 8, r = 3`), even-`r` bijection `evenROverpartitionEquiv` (Proposition 2.6, Table 6 at `n = 6, r = 2`, plus `p_{o,2}^{>2}(6) = 8 ≠ 11 = p_e^{>2}(6)`), and the bijective proof of Corollary 1.7 (`kre_comb_interpretation`) |
| [GeneratingFunctions.lean](Papers/arxiv_2505_22588/GeneratingFunctions.lean) | Formal `R⟦X⟧` and analytic `‖q‖ < 1` generating series and `q`-Pochhammer product identities: Euler's equation (1), `p(n)` and `\overline{p}(n)` series, Theorem 1.5, Theorem 2.3, and Corollary 1.7 series |

## Canonical Shared Carriers Reused

- Ordinary partitions & Glaisher/restricted API: `Nat.Partition`, `Nat.Partition.distincts`, `Nat.Partition.odds`, `Nat.Partition.restricted` (`Mathlib.Combinatorics.Enumerative.Partition.*`)
- Partition conjugation & statistics: `Nat.Partition.conjugate` (`TauCeti.Combinatorics.Enumerative.Partition.Conjugate`, `PaperLib.Combinatorics.Enumerative.PartitionStats`)
- Minimal excludant: `Nat.Partition.mex` (`PaperLib.Combinatorics.Young.FrobeniusSymbol`)
- Overpartitions & generating series: `Nat.Partition.overpartitions`, `Nat.Partition.overpartitionCount`, `Nat.Partition.overpartitionsEquiv`, `Nat.Partition.overpartitionSeries` (`PaperLib.Combinatorics.Overpartition.Basic`, `PaperLib.Combinatorics.Overpartition.GeneratingSeries`, `PaperLib.Combinatorics.Enumerative.Partition`)
- Two-colored & weighted partition counts and analytic unit-disc convergence: `Combinatorics.ColoredPartition`, `Combinatorics.weightedPartitionCount`, `Combinatorics.HasPolyWeightGrowth`, `Combinatorics.tsum_weightedPartitionCount_eq_tprod` (`PaperLib.Combinatorics.Enumerative.ColoredPartition`, `WeightedPartition`, `WeightedPartitionAnalytic`)
- Analytic `q`-Pochhammer products: `TauCeti.qPochhammerInf` (`PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer`, `TauCeti.Analysis.SpecialFunctions.QPochhammer`)

## Formalization Notes

Reference source: Brian Hopkins and James A. Sellers, *Overpartitions and Kaur, Rana, and Eyyunni's Mex Sequences*, `HS_KaurRanaEyyunni_0526.tex` (`arXiv:2505.22588v1`).

All theorem, proposition, and corollary statements in the paper are valid as stated. The formalization records one typographical proof-step discrepancy in the combinatorial proof of Theorem 2.3:

1. **Backwards parity test and bound in the combinatorial proof of Theorem 2.3 (`HS_KaurRanaEyyunni_0526.tex:254, 257-260, 268`)**
   - **Printed source**: Definition 2.2 (`HS_KaurRanaEyyunni_0526.tex:230`) defines $\overline{P}_r(n)$ as the overpartitions of $n$ whose non-overlined parts are **strictly greater than $r$** and have **the same parity as $r + 1$**. In the proof of Theorem 2.3, however:
     - `HS_KaurRanaEyyunni_0526.tex:257` prints the backwards recurrence as
       $$\sigma_\ell = \begin{cases} \sigma_{\ell+1} & \text{if } \kappa_\ell - \sigma_{\ell+1} \equiv r \bmod 2, \\ \sigma_{\ell+1} + 1 & \text{if } \kappa_\ell - \sigma_{\ell+1} \not\equiv r \bmod 2; \end{cases}$$
     - `HS_KaurRanaEyyunni_0526.tex:254, 258-260` state the resulting lower bound on non-overlined parts as "at least $r$" / $\kappa_i - \sigma_i \ge r$ (instead of $> r$, i.e., $\ge r + 1$);
     - `HS_KaurRanaEyyunni_0526.tex:268` prints "$\kappa_{m+1} = \lambda'_{m+1}$ which is either $\lambda_m$ or $\lambda_m - 1$" instead of $\lambda'_m$ or $\lambda'_m - 1$.
   - **Why the literal rule fails (`paperLiteralSigma_counterexample`)**: Testing $\kappa_\ell - \sigma_{\ell+1} \equiv r \pmod{2}$ produces $\kappa_\ell - \sigma_\ell \equiv r \pmod{2}$, which has the opposite parity to $r + 1$, and can drop the difference down to $r$. Concretely, `Papers.arxiv_2505_22588.paperLiteralSigmaStep` and `Papers.arxiv_2505_22588.paperLiteralSigma_counterexample` (`MexBijection.lean`, verified strictly under standard Lean axioms) show:
     - On Example 2.4(a)'s $\kappa = (8,7,3,2,1,1)$ at $r = 2$ ($\sigma_3 = 3$), the literal rule yields $\sigma = (4,3,3,2,1,1)$ with conjugate $\sigma' = (6,4,3,1)$ and non-overlined parts $(4,4)$, producing $(\overline{6}, 4, 4, \overline{4}, \overline{3}, \overline{1}) \notin \overline{P}_2(22)$ (even non-overlined part $4$), whereas Example 2.4(a) (`HS_KaurRanaEyyunni_0526.tex:280`) evaluates $\sigma_2 = 4$, $7 - 4 = 3$, and $(\overline{6}, \overline{4}, \overline{3}, 3, 3, \overline{2}, \overline{1}) \in \overline{P}_2(22)$.
     - On $\kappa' = (4,1) \in P_2^{\mathrm{mex}}(5)$ ($\mathrm{mex}(\kappa') = 2$, $\sigma_2 = 1$), the literal rule yields $\sigma = (2,1)$, $\sigma' = (2,1)$, and non-overlined part $4 - 2 = 2 \not> 2$, producing $(\overline{2}, 2, \overline{1}) \notin \overline{P}_2(5)$.
   - **Sharp repair in Lean**: In `Papers.arxiv_2505_22588.mexToOverpartition` (`MexBijection.lean`), the backwards step checks `(x - sNext) % 2 = (r + 1) % 2` (`sigmaStep`). Since $\kappa_i \ge \sigma_{i+1} + r + 1$, if $\kappa_i - \sigma_{i+1} \not\equiv r + 1 \pmod 2$ then necessarily $\kappa_i - \sigma_{i+1} \ge r + 2$, so setting $\sigma_i = \sigma_{i+1} + 1$ gives $\kappa_i - \sigma_i \ge r + 1 > r$ with parity $(r + 1) \bmod 2$; inductively $(\kappa_\ell - \sigma_\ell) \ge r + 1$ and $(\kappa_\ell - \sigma_\ell) \equiv r + 1 \pmod 2$ for every $1 \le \ell \le i$, matching Example 2.4(a)–(b) (`L280-283`) and Table 4 (`L289-299`). In the inverse proof (`overpartitionToMex_mex_of_lt_largestPart`), the no-gaps step uses $\lambda'_m$ and $\lambda'_{m+1}$ directly (as illustrated in Example 2.4(c), `L284-286`, where $\lambda = (5,3,2,1)$, $\lambda' = (4,3,2,1,1)$, and $\lambda'_2 = 3 \notin \{\lambda_1, \lambda_1 - 1\} = \{5,4\}$).
