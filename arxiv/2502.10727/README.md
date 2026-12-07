# Counting Alternating Permutations with Restricted Prefix and Suffix

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ran Pan and Jeffrey Remmel, *"Counting alternating permutations with restricted prefix and suffix"* (`arXiv:2502.10727`).

## Scope

All compiled definitions, structural symmetries, inclusion-exclusion recurrences, exponential generating function (EGF) identities, Theorem 1 (prefix boundary-value equivalence), asymptotic dominance comparisons, and verified initial values from `main.tex` (`arXiv:2502.10727`) are formalized and proved with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conjecture axioms.

Ten local typographical or algebraic discrepancies in the source preprint (all minor and locally repairable) are documented below under `## Formalization Notes`, accompanied by compiling counterexample theorems in `Papers.arxiv_2502_10727.Errata` and sharp repaired theorems throughout the main modules. Section 5 (*Further discussion and special note*) consists solely of open-ended future remarks and an acknowledgement of Jeffrey Remmel, and carries no theorem claims.

## Formalization Notes

Every item below records a minor, locally repairable typographical or algebraic discrepancy verified in `main.tex` (`arXiv:2502.10727`, submitted 2025-02-15); all downstream results hold after the sharp repairs, and each discrepancy is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) by a compiling counterexample theorem in `Papers.arxiv_2502_10727.Errata`:

1. **Section 2.1 (`main.tex:256`) — condition $\sigma_1 - \sigma_2 = 1$ vs. $\sigma_1 - \sigma_3 = 1$.**
   - *Source statement*: The text states that the number of alternating permutations of length $n$ satisfying $\sigma_1 - \sigma_2 = 1$ is $E_{n - 1}$.
   - *Discrepancy & counterexample*: Every up-down alternating permutation $\sigma \in A_n$ ($n \ge 2$) satisfies $\sigma_1 < \sigma_2$, so no element of $A_n$ satisfies $\sigma_1 - \sigma_2 = 1$; the count is $0 \neq E_{n - 1}$ since $E_{n - 1} > 0$. Proved in `Papers.arxiv_2502_10727.erratum_sec2_1_sigma1_sub_sigma2_eq_one`.
   - *Repair*: The intended condition is $\sigma_1 - \sigma_3 = 1$, which has cardinality $E_{n - 1}$ for $n \ge 3$ and yields the paper's displayed identity $|A^{\sigma_1 - \sigma_3 \ge 2}(n)| = |A^{231}(n)| - E_{n - 1}$ (`Papers.arxiv_2502_10727.card_prefixGap231Set`).

2. **Section 2.3 (`main.tex:333`) — Case 1 recurrence at $n = 3$.**
   - *Source statement*: For $n \ge 3$, $|A^{\sigma_2 > \sigma_3 + 1 > \sigma_1 + 1}(n)| = |A^{132}(n)| - |A^{231}(n - 1)|$.
   - *Discrepancy & counterexample*: At $n = 3$, $|A^{\sigma_2 > \sigma_3 + 1 > \sigma_1 + 1}(3)| = 0$, while $|A^{132}(3)| - |A^{231}(2)| = 1 - 0 = 1 \neq 0$, because $A^{231}(2) = \emptyset$ whereas $|\mathrm{UUD}(2)| = 1$. Proved in `Papers.arxiv_2502_10727.erratum_sec2_3_case1_three_ne`.
   - *Repair*: $|A^{\sigma_2 > \sigma_3 + 1 > \sigma_1 + 1}(n)| = |A^{132}(n)| - |\mathrm{UUD}(n - 1)|$ holds for all $n \ge 3$ (`Papers.arxiv_2502_10727.card_prefixMidGap132Set`), and $|A^{132}(n)| - |A^{231}(n - 1)|$ holds for all $n \ge 4$ (`Papers.arxiv_2502_10727.card_prefixMidGap132Set_of_four_le`). The paper's EGF formula (`main.tex:338`) already holds for all $n \ge 3$ because $[x^2 / 2!]\,(x - 1)(\sec x + \tan x) = 1 = |\mathrm{UUD}(2)|$.

3. **Section 2.3 (`main.tex:361`) — integration variable typo $\sec x$ inside $dt$-integral.**
   - *Source statement*: $f^{\sigma_2 > \max\{\sigma_1, \sigma_3\} + 1}(x) = \sec x + \tan x - \int_0^x t(\sec x + \tan t)\,dt$.
   - *Discrepancy & counterexample*: Evaluating $\sec x$ at the upper limit $x$ instead of the integration variable $t$ yields a strictly smaller value at $x = \pi / 4$ (and for every $x \in (0, \pi / 2)$). Proved in `Papers.arxiv_2502_10727.erratum_sec2_3_combined_egf_sec_x_ne`.
   - *Repair*: Replace $\sec x$ inside the integral by $\sec t$: $\sec x + \tan x - \int_0^x t(\sec t + \tan t)\,dt$ (`Papers.arxiv_2502_10727.tsum_prefixMidGapMaxSet`).

4. **Section 3.1 (`main.tex:406`) — initial term $|A^{1324}(7)|$.**
   - *Source statement*: Lists initial terms of $|A^{1324}(n)|$ ($n \ge 4$) as $1, 4, 14, 112, 323, 1856, \dots$
   - *Discrepancy & counterexample*: At $n = 7$, $|A^{1324}(7)| = \binom{7}{2} E_5 - E_7 = 21 \cdot 16 - 272 = 64 \neq 112$. Proved in `Papers.arxiv_2502_10727.erratum_sec3_1_pat1324_seven_ne`.
   - *Repair*: $|A^{1324}(7)| = 64$ (`Papers.arxiv_2502_10727.card_prefixAltSet_pat1324_seven`).

5. **Section 3.2 (`main.tex:431`) — order characterization of pattern $1423$.**
   - *Source statement*: States that having $1423$ as prefix means $\sigma_1 < \sigma_4 < \sigma_2 < \sigma_3$.
   - *Discrepancy & counterexample*: The chain $\sigma_1 < \sigma_4 < \sigma_2 < \sigma_3$ describes pattern $1342 \notin A_4$ and contradicts $\sigma_2 > \sigma_3$, so no alternating permutation of length $n \ge 4$ satisfies it. Proved in `Papers.arxiv_2502_10727.erratum_sec3_2_pat1423_order_empty`.
   - *Repair*: Pattern $1423$ is $\sigma_1 < \sigma_3 < \sigma_4 < \sigma_2$ (`Papers.arxiv_2502_10727.blockStandardize_zero_four_eq_pat1423_iff`), under which all Section 3.2 formulas hold.

6. **Section 3.4 (`main.tex:521-523`) — strict comparison boundary at $n = 4$.**
   - *Source statement*: Claims $|A^{1324}(n)| = |A^{2314}(n)| > |A^{1423}(n)| = |A^{2413}(n)| > |A^{3412}(n)|$ for $n \ge 4$.
   - *Discrepancy & counterexample*: At $n = 4$, all five counts equal $1$, so the strict inequalities fail at $n = 4$. Proved in `Papers.arxiv_2502_10727.erratum_sec3_4_strict_ineq_four_false`.
   - *Repair*: All five equal $1$ at $n = 4$ (`Papers.arxiv_2502_10727.card_prefixAltSet_four_eq`), while the strict chain holds at $n = 5$ (`Papers.arxiv_2502_10727.card_prefixAltSet_five_strict_chain`) and eventually for all sufficiently large $n$ (`Papers.arxiv_2502_10727.eventually_card_prefixAltSet_pat1324_gt_pat1423_gt_pat3412`).

7. **Section 3.4 (`main.tex:531, 541`) — sign of $3 n E_{n - 1}$ in $|A^{1423}(n)| - |A^{3412}(n)|$.**
   - *Source statement*: Displays $|A^{1423}(n)| - |A^{3412}(n)| = 6 E_n - \frac{1}{2} n(n - 1) E_{n - 2} + 3 n E_{n - 1}$.
   - *Discrepancy & counterexample*: At $n = 4$, the LHS is $1 - 1 = 0$, whereas the printed RHS equals $6 \cdot 5 - 6 \cdot 1 + 12 \cdot 2 = 48 \neq 0$. Proved in `Papers.arxiv_2502_10727.erratum_sec3_4_sign_error_ne`.
   - *Repair*: The exact difference has $- 3 n E_{n - 1}$: $6 E_n - \frac{1}{2} n(n - 1) E_{n - 2} - 3 n E_{n - 1}$ (`Papers.arxiv_2502_10727.sub_card_prefixAltSet_pat1423_pat3412`), which gives the paper's stated asymptotic limit $(48 - \pi^2 - 12\pi) / 8$ at `main.tex:542` (`Papers.arxiv_2502_10727.tendsto_sub_card_pat1423_pat3412_div_eulerZigzag`).

8. **Section 4.3 (`main.tex:670`) — simplified closed form for $f^{2413}_{2413}(x)$.**
   - *Source statement*: Simplifies line 669 to $f^{2413}_{2413}(x) = \frac{(x^2 - 4)(x^2 + 2 x \sin x - 6)\sec x}{4}$.
   - *Discrepancy & counterexample*: Combining the two fractions in `main.tex:669` yields $\frac{(x^4 - 8 x^2 + 36 + (4 x^3 - 24 x)\sin x)\sec x}{4}$, whereas the printed product expands to $\frac{(x^4 - 10 x^2 + 24 + (2 x^3 - 8 x)\sin x)\sec x}{4}$. At degree $8$, their coefficients differ by $-153 / 8! \neq 0$. Proved in `Papers.arxiv_2502_10727.erratum_sec4_3_egf_pat2413_pat2413_ne`.
   - *Repair*: `Papers.arxiv_2502_10727.coeff_prefixSuffixEGF_pat2413_pat2413` proves the exact EGF $\frac{1}{4}\bigl(x^4 - 8 x^2 + 36 + (4 x^3 - 24 x)\sin x\bigr)\sec x$ for all degrees $k \ge 8$.

9. **Section 4.3 (`main.tex:672`) — initial term $|A^{2413}_{2413}(16)|$.**
   - *Source statement*: Lists initial terms of $|A^{2413}_{2413}(2n)|$ ($n \ge 4$) as $53, 1929, 103287, 7619719, 741197433, \dots$
   - *Discrepancy & counterexample*: At $2n = 16$, $|A^{2413}_{2413}(16)| = 741170433 \neq 741197433$. Proved in `Papers.arxiv_2502_10727.erratum_sec4_3_pat2413_pat2413_sixteen_ne`.
   - *Repair*: $|A^{2413}_{2413}(16)| = 741170433$ (`Papers.arxiv_2502_10727.card_prefixSuffixAltSet_pat2413_pat2413_initial`).

10. **Section 4.6 (`main.tex:769`) — omitted $- 4 f^{3412}_{2413}(x)$ term in partition subtraction.**
    - *Source statement*: Writes $f^{3412}_{3412}(x) = \sec x - 4 f^{1324}_{1324}(x) - 8 f^{1423}_{1423}(x) - 4 f^{2413}_{2413}(x) - 4 f^{3412}_{1324}(x)$, omitting the class of $4$ pairs represented by $f^{3412}_{2413}(x)$.
    - *Discrepancy & counterexample*: At degree $8$, the printed RHS gives coefficient $157 / 8!$, whereas $[x^8]\,f^{3412}_{3412}(x) = 17 / 8! \neq 157 / 8!$. Proved in `Papers.arxiv_2502_10727.erratum_sec4_6_missing_term_ne`.
    - *Repair*: Including $- 4 f^{3412}_{2413}(x)$ accounts for all $4 + 8 + 4 + 4 + 4 + 1 = 25$ pairs (`Papers.arxiv_2502_10727.eulerZigzag_eq_weighted_sum_prefixSuffixAltSet_four`) and yields the paper's line-770 closed form $(4 x^2 - 12 x \sin x + 9)\sec x$ (`Papers.arxiv_2502_10727.coeff_prefixSuffixEGF_pat3412_pat3412`).

## Shared Library Foundations

The formalization builds on canonical shared carriers (`Equiv.Perm (Fin n)`, `Equiv.Perm.upDownPerms`, `Equiv.Perm.downUpPerms`, `Equiv.Perm.blockStandardize`, `Nat.eulerZigzag`, `PowerSeries.egf`, and `PowerSeries.eulerZigzagSeries`) and adds one reusable paper-independent module:

- `PaperLib.Combinatorics.AlternatingPerm.AsymptoticsExt`: meromorphic simple-pole singularity transfer for $\sec z + \tan z$ at $z = \pi / 2$, proving $E_n / n! \sim 2 (2 / \pi)^{n + 1}$, $E_n \sim 2 (2 / \pi)^{n + 1} n!$, and the consecutive ratio limits $E_n / (n E_{n - 1}) \to 2 / \pi$, $n E_{n - 1} / E_n \to \pi / 2$, and $n (n - 1) E_{n - 2} / E_n \to (\pi / 2)^2$.

## Module Map

- `Papers/arxiv_2502_10727.lean`: top-level export umbrella (`Papers.arxiv_2502_10727`).
- `Papers/arxiv_2502_10727/Defs.lean`: up-up-down and up-up-up-down permutations, prefix/suffix alternating permutation sets $A^P(n)$, $A_Q(n)$, $A^P_Q(n)$, value-gap sets from Section 2, canonical patterns in $A_3$ and $A_4$, and complement duality $\sigma^c = \mathrm{revPerm} \cdot \sigma \cdot \mathrm{revPerm}$ (Section 1).
- `Papers/arxiv_2502_10727/LengthThreePrefix.lean`: Section 2 — length-3 prefix patterns $231$ and $132$, equinumerosity of $A^{231}(n)$ with up-up-down permutations, value-gap counts ($\sigma_1 - \sigma_3 \ge 2$, $\sigma_3 - \sigma_1 \ge 2$, $\sigma_2 > \max\{\sigma_1, \sigma_3\} + 1$), formal and real-analytic EGFs on $(-\pi / 2, \pi / 2)$, and initial values.
- `Papers/arxiv_2502_10727/LengthFourPrefix.lean`: Section 3 — length-4 prefix patterns ($1324$, $2314$, $1423$, $2413$, $3412$), equinumerosity of $A^{1324}(n)$ with up-up-up-down permutations, Theorem 1 (`card_prefixAltSet_eq_of_apply_last_eq`, `egf_prefixAltSet_eq_of_apply_last_eq`), formal EGFs, 5-pattern partition, exact differences, normalized asymptotic limits $(\pi^2 + 2\pi - 16)/4 > 0$ and $(48 - \pi^2 - 12\pi)/8 > 0$, eventual strict dominance $|A^{1324}(n)| > |A^{1423}(n)| > |A^{3412}(n)|$, and initial values.
- `Papers/arxiv_2502_10727/PrefixAndSuffix.lean`: Section 4 — parity necessity on $A^P_Q(n)$, prefix-suffix boundary-value invariance, partition of the $25$ pairs in $A_4 \times A_4$ into $6$ equivalence classes of sizes $4, 8, 4, 4, 4, 1$, inclusion-exclusion recurrences for all $6$ classes, and the 25-pair cardinality partition.
- `Papers/arxiv_2502_10727/PrefixAndSuffixEGF.lean`: Section 4 — formal EGFs `prefixSuffixEGF`, class EGF equalities, 25-pair EGF sum $\sum_{P, Q \in A_4} f^P_Q(x) = \sec x$ (degrees $k \ge 8$), closed-form EGFs for all $6$ classes, and verified initial values at $2n = 8, 10, 12, 14, 16$.
- `Papers/arxiv_2502_10727/Errata.lean`: compiling standard-Lean-axioms counterexample theorems for all 10 verified source discrepancies documented under `## Formalization Notes` above.

## Source & Attribution

- **Title**: *Counting alternating permutations with restricted prefix and suffix*
- **Author(s)**: Ran Pan, Jeffrey Remmel
- **Copyright**: Copyright © 2025 Ran Pan, Jeffrey Remmel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.10727 (`arXiv:2502.10727v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
