# Guess My Number! From Binary Tricks to General Base Representations - How Many Cards Do You Need?

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Guglielmo Vesco's preprint *"Guess My Number! From Binary Tricks to General Base Representations - How Many Cards Do You Need?"* (arXiv metadata title: *"Guess my number! From binary tricks to general base representations, how many cards are needed?"*), `arXiv:2510.01844v3`.

## Source & Attribution

- **Title**: *Guess my number! From binary tricks to general base representations, how many cards are needed?*
- **Author(s)**: Guglielmo Vesco
- **Copyright**: Copyright © 2026 Guglielmo Vesco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.01844 (`arXiv:2510.01844v3`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical constructions, equations, worked examples, graphical phenomena, and Appendix theorems in `arXiv:2510.01844v3` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Introduction (Polone's 6-card binary game & Figure 1b)**: Binary positional cards on $\{1, \dots, 63\}$ and restricted to $\{1, \dots, 60\}$ (`poloneCard`, `card_poloneCard_family`), exact reconstruction of every $n \in \{1, \dots, 60\}$, uniqueness of the 6-card signature, and the worked reconstruction $45 = 32 + 8 + 4 + 1$.
- **Beyond Binary: The Game in Any Base (Figures 2–5 & Equations (1)–(3))**:
  - General base-$b$ positional cards $F_{b, p}(k, d) = \{n \in \{1, \dots, b^{p+1} - 1\} : \lfloor n / b^k \rfloor \bmod b = d\}$ for $0 \le k \le p$ and $1 \le d < b$, disjointness across nonzero digits, indicator reconstruction, and signature uniqueness.
  - **Equation (1)**: Exact card count $N_{\mathrm{card}} = (b - 1)(p + 1)$ (reducing to $p + 1$ for $b = 2$), plus the base-$3$ game on $\{1, \dots, 26\}$ with $6$ cards of $9$ elements each and the card-membership walkthrough $23 = 2 \cdot 3^2 + 1 \cdot 3^1 + 2 \cdot 3^0$ (Figure 2).
  - **Equation (2)**: Logarithmic card count $N_{\mathrm{card}}(b, n) = (b - 1)(\lfloor \log_b n \rfloor + 1)$, bridged to integer and real `Real.logb` floors and proven minimal (`cardCount_minimal_iff`, `cardCount_isLeast`) for covering $\{1, \dots, n\}$.
  - **Figures 3 & 4**: Stepwise constancy on $[b^k, b^{k+1} - 1]$ with $(b - 1)$-card jumps at powers $b^{k+1}$ (Figure 3), and non-monotonicity in $b$ via the tie $N_{\mathrm{card}}(2, 8) = N_{\mathrm{card}}(3, 8) = 4$ and reversal $N_{\mathrm{card}}(5, 16) = 8 < 9 = N_{\mathrm{card}}(4, 16)$ (Figure 4).
  - **Equation (3) & Figure 5**: Maximum representable integer $n_{\max}(b, N_{\mathrm{card}}) = b^{\lfloor N_{\mathrm{card}} / (b - 1) \rfloor} - 1$, bridged to real `Real.logb`/floor expressions, specialized to $b = 2$ (`maxRepresentable_two`), illustrated by the concrete $N_{\mathrm{card}} = 5, b = 3$ example ($\lfloor 5/2 \rfloor = 2$, $n_{\max}(3, 5) = 3^2 - 1 = 8$, `baseThree_five_cards_maxRepresentable`), and characterized by the Galois adjunction $N_{\mathrm{card}}(b, n) \le N_{\mathrm{card}} \iff n \le n_{\max}(b, N_{\mathrm{card}})$.
- **Appendix Theorems 1 & 2**:
  - **Theorem 1**: $N_{\mathrm{card}}(2, n) \le N_{\mathrm{card}}(b, n)$ for all $n > 0$ and $b > 2$, with equality if and only if $(b, n) = (3, 8)$ (value $4$) or $(b, n) = (3, 2)$ (value $2$), and strict inequality otherwise (formalized in $\mathbb{N}$, $\mathbb{Z}$, and $\mathbb{R}$ floor-logarithm forms).
  - **Theorem 2**: $2^{N_{\mathrm{card}}} - 1 > b^{\lfloor N_{\mathrm{card}} / (b - 1) \rfloor} - 1$ for all $N_{\mathrm{card}} > 0$ and $b > 2$ (formalized for integer and real bases $b > 2$ under $N_{\mathrm{card}} > 0$; see [Formalization Notes](#formalization-notes) below for the $N_{\mathrm{card}} = 0$ boundary witness and the $x = 6$ intermediate bound note in Step 2 of Theorem 1).

## Formalization Notes

Two minor statement and proof-step edge cases in `arXiv:2510.01844v3` are formalized with compiling counterexamples and sharp repairs in [Errata.lean](Papers/arxiv_2510_01844/Errata.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Appendix Theorem 2 (`\label{thm:2}`, `main.tex:411–417` and `main.tex:440–442`, `arXiv:2510.01844v3`): Boundary case $N_{\mathrm{card}} = 0$**:
   - The compiled theorem states $2^{N_{\mathrm{card}}} - 1 > b^{\lfloor N_{\mathrm{card}} / (b - 1) \rfloor} - 1$ for $N_{\mathrm{card}} \in \mathbb{N}$ and $b > 2$. At $N_{\mathrm{card}} = 0$, both sides equal $0$ for every $b > 2$, and the proof's equivalence at `main.tex:440–442` implicitly uses $N_{\mathrm{card}} > 0$ (consistent with Figure 5, which plots $N_{\mathrm{card}} \in \{1, \dots, 10\}$).
   - **Counterexamples**: `Papers.arxiv_2510_01844.theorem_2_counterexample_at_zero` (`(N, b) = (0, 3)`), `Papers.arxiv_2510_01844.theorem_2_unrestricted_false` (refuting the unguarded `N : ℕ` universal statement), `Papers.arxiv_2510_01844.theorem_2_real_unrestricted_false` (refuting the unguarded real-base statement), and `Papers.arxiv_2510_01844.theorem_2_eq_at_zero` (equality at $N = 0$ for all real $b > 2$).
   - **Sharp repair**: `Papers.arxiv_2510_01844.theorem_2_repaired_iff` (and `theorem_2_real_repaired_iff` for real $b > 2$) proves the strict inequality holds if and only if $0 < N$, and `Papers.arxiv_2510_01844.theorem_2_nat`, `Papers.arxiv_2510_01844.theorem_2_real_floor`, and `Papers.arxiv_2510_01844.theorem_2_real_base` in [Optimality.lean](Papers/arxiv_2510_01844/Optimality.lean) prove Theorem 2 for all $N > 0$ and integer or real $b > 2$.
2. **Appendix Proof of Theorem 1, Step 2 (`\label{thm:1}`, `main.tex:325–345`, `arXiv:2510.01844v3`): Intermediate bound at $x = 6$**:
   - Step 2 defines $f(x) = \frac{x - 1}{2 \log_2 x}$ for $x \ge 6$, asserts $f(6) > 1$ (`main.tex:330`) and hence $x - 1 \ge 2 \log_2 x$ for all $x \ge 6$, and deduces $(x - 1)m \ge \log_2 n$ for $m = \lfloor \log_b n \rfloor \ge 1$. At $x = 6$, $2^5 = 32 < 36 = 6^2$, so $6 - 1 < 2 \log_2 6$ and $f(6) < 1$; for $(b, n) = (6, 33)$ ($m = 1$), $(6 - 1)m = 5 < \log_2 33$ (while the final inequality $\lfloor \log_2 n \rfloor < \log_2 n < (x - 1)m + (x - 2)$ in `main.tex:343` remains true).
   - **Counterexamples**: `Papers.arxiv_2510_01844.step2_bound_false_at_six`, `Papers.arxiv_2510_01844.step2_ratio_lt_one_at_six`, and `Papers.arxiv_2510_01844.step2_log_ineq_false_at_six_33`.
   - **Sharp repairs**: `Papers.arxiv_2510_01844.step2_bound_repaired_iff` ($b - 1 \ge 2 \log_2 b \iff b \ge 7$ for integer $b \ge 2$) and `Papers.arxiv_2510_01844.step2_offset_repaired` ($\log_2 n < (b - 1)\lfloor \log_b n \rfloor + (b - 2)$ for all $b \ge 6$, $n > 0$).

## Section-to-Module Mapping

| Source Location (`arXiv:2510.01844v3`) | Lean Module | Key Declarations (`Papers.arxiv_2510_01844.*`) |
| --- | --- | --- |
| Introduction, Polone's game & Fig. 1b | [CardScheme.lean](Papers/arxiv_2510_01844/CardScheme.lean) | `poloneCard`, `poloneCard_injOn`, `card_poloneCard_family`, `eq_sum_poloneCard_indicator`, `eq_of_mem_poloneCard_iff`, `polone_secret_45`, `polone_full_binary_range` |
| Base-$3$ game & Fig. 2 | [CardScheme.lean](Papers/arxiv_2510_01844/CardScheme.lean) | `baseThree_23_expansion`, `baseThree_six_cards_count` |
| General card scheme & Eq. `(1)` | [CardScheme.lean](Papers/arxiv_2510_01844/CardScheme.lean) | `guessingCard`, `guessingCardFamily`, `eq_sum_guessingCard_indicator`, `eq_of_mem_guessingCard_iff`, `card_guessingCardFamily` |
| Logarithmic card count & Eq. `(2)` | [CardScheme.lean](Papers/arxiv_2510_01844/CardScheme.lean) | `cardCount`, `cardCount_two`, `cardCount_eq_int_floor_logb`, `cardCount_eq_real_floor_logb`, `cardCount_eq_card_guessingCardFamily`, `cardCount_minimal_iff`, `cardCount_isLeast` |
| Stepwise growth & jumps (Fig. 3) | [CardScheme.lean](Papers/arxiv_2510_01844/CardScheme.lean) | `cardCount_eq_on_pow_interval`, `cardCount_jump_at_pow` |
| Non-monotonicity in base $b$ (Fig. 4) | [CardScheme.lean](Papers/arxiv_2510_01844/CardScheme.lean) | `cardCount_tie_eight`, `cardCount_reversal_sixteen` |
| Maximum representable integer, Eq. `(3)` & Fig. 5 | [CardScheme.lean](Papers/arxiv_2510_01844/CardScheme.lean) | `maxRepresentable`, `maxRepresentable_two`, `maxRepresentable_eq_rpow_floor`, `cardCount_le_iff_le_maxRepresentable`, `baseThree_five_cards_maxRepresentable` |
| Appendix Theorem 1 | [Optimality.lean](Papers/arxiv_2510_01844/Optimality.lean) | `theorem_1_nat`, `theorem_1_eq_iff`, `theorem_1_strict_of_ne`, `theorem_1_int_floor`, `theorem_1_real_floor` |
| Appendix Theorem 2 | [Optimality.lean](Papers/arxiv_2510_01844/Optimality.lean) | `theorem_2_nat`, `theorem_2_real_floor`, `theorem_2_real_base` |
| Boundary & intermediate-step notes | [Errata.lean](Papers/arxiv_2510_01844/Errata.lean) | `theorem_2_unrestricted_false`, `theorem_2_real_unrestricted_false`, `theorem_2_repaired_iff`, `theorem_2_real_repaired_iff`, `step2_bound_false_at_six`, `step2_bound_repaired_iff`, `step2_offset_repaired` |
| Package umbrella | [arxiv-2510.01844.lean](Papers/arxiv_2510_01844/) | Re-exports `CardScheme`, `Optimality`, and `Errata` |
