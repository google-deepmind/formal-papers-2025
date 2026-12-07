# Formalization of `arXiv:2509.26493`: A Generalisation of Sperner's Theorem Using Weighted Chains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Generalisation of Sperner's Theorem Using Weighted Chains* (`arXiv:2509.26493v1`) by Yaël Dillies, Matthew Johnson, and Aleksandra Kowalska.

Every declaration in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external axioms or extra hypotheses. All declarations reside inside `namespace Papers.arxiv_2509_26493`, built on canonical shared carriers (`Order.chainProdRank`, `Order.IsSymmetricChainDecomp`, `Order.IsBoundedSymmetricChainDecomp`, `Nat.modChooseSum`, `Ring.choose`, `Nat.multinomial`).

## Source & Attribution

- **Title**: *A Generalisation of Sperner's Theorem Using Weighted Chains*
- **Author(s)**: Yaël Dillies, Matthew Johnson, Aleksandra Kowalska
- **Copyright**: Copyright © 2025 Yaël Dillies, Matthew Johnson, Aleksandra Kowalska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.26493 (`arXiv:2509.26493v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

The formalization covers every compiled mathematical section, definition, lemma, theorem, and appendix argument of `main.tex` (`arXiv:2509.26493v1`):

1. **Section 1 (Boundary Regimes and Main Theorem)**:
   - General bounded-width antichain predicate `IsBoundedWidthAntichain d n k` on $\{0, \dots, d\}^n$.
   - The $k = 0$ boundary (`optimalTernarySet_zero`, `eq_optimalTernarySet_zero_iff`), $k = 1$ regime (`card_le_of_isBoundedWidthAntichain_one`, `card_modSumLayer_one`, `modSumLayer_ternary_one_ne_optimalTernarySet`), and $n / 2 \le k \le n$ symmetric-chain-product bound (`card_le_middle_rankLayer_of_isCuboidBoundedWidthAntichain`, `card_le_middle_cubeLayer_of_two_mul_ge`).
   - **Main Theorem (Theorem 1; `the_main_theorem`, `the_main_theorem_card_le`, `the_main_theorem_of_ne_one`, `the_main_theorem_unique_iff`)**: for all $n, k : \mathbb{N}$, `optimalTernarySet n k` $= \{x \in \{0, 1, 2\}^n : |x| \equiv n \pmod{2k + 1}\}$ is a bounded-width antichain of parameter $k$ achieving maximum cardinality `#A ≤ #(optimalTernarySet n k)`. Under $k \le n$, it is the unique maximum-size bounded-width antichain if and only if `k ≠ 1` (see `## Formalization Notes` below for the `k = 1` non-uniqueness note).
2. **Section 2 (Background, Katona's Bounded-Length Chains, and $\ell_1$-Difference Antichains)**:
   - Reduction at $k = n$ to Sperner antichains (`isBoundedWidthAntichain_self_iff_isAntichain`).
   - Katona's bounded-length symmetric chain decomposition theorem on arbitrary finite cuboids (Lemma 3; `Order.exists_isBoundedSymmetricChainDecomp_chainProd`, `katona_lemma`), Katona's subset-difference theorem (Theorem 2; `katona_theorem`), and exact solution to the bounded-$\ell_1$ cuboid antichain problem (Problem 3; `exists_modRankLayer_optimal_cuboidBoundedL1Antichain`, `card_le_sup_modSumLayer_of_isCuboidBoundedL1Antichain`).
3. **Section 3 & Appendix B (Boolean Hypercube $d = 1$ and Weighted Sperner Proof)**:
   - Weighted symmetric chains in $\{0, 1\}^n$ with unit induced weight (`sum_boolChainWeight_eq_one`), outer- and inner-layer positivity (`boolLayerWeightW_nonneg`, `boolLayerWeightW_pos_of_two_le_or_odd`), sharp cardinality bound (`bool_card_le_optimal`), uniqueness for $2 \le k \le n$ (`bool_eq_optimal_iff`, `bool_eq_optimal_iff_of_even`) and odd-$n$ two-layer equality (`bool_eq_optimal_iff_of_odd`), and the weighted-chain proof of Sperner's theorem (`sperner_card_le_via_weighted_chains`, `sperner_eq_iff_via_weighted_chains`).
4. **Section 4 & Appendix A (Ternary Cube $\{0, 1, 2\}^n$ and Modular Binomial Identities)**:
   - Ternary types, permutation orbits, basic chains (`IsBasicTernaryChain`), chain family `ternaryChainFamilyFinset`, and the weighted optimality/uniqueness criteria (Lemma 13; `card_le_optimalTernarySet_of_weights`, `eq_optimalTernarySet_of_weights` for $2 \le n$).
   - Orbit-uniform rational weights (`ternaryChainWeight`) with unit induced point weight (`sum_ternaryChainWeight_eq_one`).
   - Outer-layer lower/upper recurrences, shifted figurate sums $S, R, S', R'$ (Lemmas 16–18), inner-weight difference reduction $W(a, c) = U(a, c) - U(a - k, c + k)$ (Lemma 20), generalized-binomial unfolding (Lemmas 21–22; `ternaryAuxU_sub_eq_ternaryG_sub`, `ternaryG_eq_ternaryF`), reflection symmetries (`ternaryF_symm`, `ternaryF_add_pred_B_symm`), three-term Pascal recurrence (`ternaryF_succ_n`), inductive positivity (Lemmas 23–26; `ternaryF_gt_pred`, `ternaryTypeWeightW_pos`), and Appendix A's modular binomial layer comparison (Lemma 27; `layers_modulo_largest`, `Nat.modChooseSum_lt_modChooseSum_iff`).

## Module Organization

### Reusable Library Modules (`PaperLib/`)

| Module | Mathematical Content |
| :--- | :--- |
| `PaperLib/Combinatorics/Enumerative/ModularBinomialSum.lean` | Index sets `Nat.modChooseIndices`, sums `Nat.modChooseSum`, midpoint distance `Nat.modChooseDist`, and exact midpoint-distance ordering (`Nat.modChooseSum_lt_modChooseSum_iff`) for $q \ge 3$. |
| `PaperLib/Order/Chain/BoundedSymmetricChain.lean` | `Order.IsBoundedSymmetricChain`, `Order.IsBoundedSymmetricChainDecomp`, Katona's $L$-border rectangle construction, cuboid product existence (`Order.exists_isBoundedSymmetricChainDecomp_chainProd`), and `Order.card_le_sum_choose_mod_of_sdiff_gt`. |

### Paper Modules (`Papers/arxiv_2509_26493/`)

| Module | Content |
| :--- | :--- |
| `Papers/arxiv_2509_26493.lean` | Root entry point re-exporting all paper modules. |
| `Papers/arxiv_2509_26493/Defs.lean` | Core definitions, predicates, layer classifications, basic chains, and recursive weight/figurate functions. |
| `Papers/arxiv_2509_26493/SpecialCasesAndBackground.lean` | Section 1 special cases ($k = 0, 1$, $n / 2 \le k \le n$), Section 2 Katona theorem/lemma and $\ell_1$ problem, Appendix A `layers_modulo_largest`, and counterexamples. |
| `Papers/arxiv_2509_26493/BooleanCase.lean` | Section 3 Boolean hypercube ($d = 1$) proof and Appendix B weighted-chain proof of Sperner's theorem. |
| `Papers/arxiv_2509_26493/TernaryBinomial.lean` | Figurate closed forms, generalized-binomial double sums `ternaryG` and `ternaryF`, symmetry identities, and inductive inner-weight positivity. |
| `Papers/arxiv_2509_26493/TernaryOuter.lean` | Outer-layer recurrences, figurate step identities, inner-to-auxiliary reduction, and unified positivity of `ternaryTypeWeightW`. |
| `Papers/arxiv_2509_26493/TernaryChains.lean` | Ternary types, coordinate permutations, basic chains, chain family $\mathcal{C}$, weighted-chain optimality/uniqueness criteria, and $n = 1$ boundary witness. |
| `Papers/arxiv_2509_26493/TernaryChainWeights.lean` | Canonical chain orbits, orbit-uniform chain weights `ternaryChainWeight`, unit induced weight, and positivity transfer. |
| `Papers/arxiv_2509_26493/MainTheorem.lean` | Final assembly of `the_main_theorem`, uniqueness equivalence `the_main_theorem_unique_iff`, middle-layer overlap, and non-vacuity witnesses (`nonvacuity_main_theorem_ternary`, `nonvacuity_boolean_case`). |

## Figures and Non-Vacuity Notes

- The LaTeX source `main.tex` references eight illustrative diagrams (`n10_k4.png`, `n13_k6.png`, `Types.png`, `Chain.png`, `key_formula_visualisation.png`, `step_1_visualisation.png`, `step_2_visualisation_before.png`, `step_2_visualisation_after.png`). All mathematical definitions, layer classifications, example values, and recurrences they illustrate are stated explicitly in `main.tex` and formalized completely (`nonvacuity_boolean_case` checks Figure 1's $n = 10, k = 3$ parameters, and `nonvacuity_main_theorem_ternary` checks Section 4.1's $n = 5, k = 2$ basic chain example).

## Formalization Notes

Every item below records a minor discrepancy or missing boundary guard in `main.tex` (`arXiv:2509.26493v1`) encountered during formalization; each is accompanied by a machine-checked counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and a sharp repaired theorem in `Papers/arxiv_2509_26493/`.

### 1. Main Theorem Uniqueness at $k = 1$ and $n = 1$ (Theorem 1, `main.tex:109–116`)

- **Source statement**: Theorem 1 states that for any $0 \le k \le n$, $\{x \in \{0, 1, 2\}^n : |x| \equiv n \pmod{2k + 1}\}$ is the *unique* largest subset $A \subseteq \{0, 1, 2\}^n$ with no two distinct $x \le y$ differing strictly on at most $k$ coordinates.
- **Note**: As noted by the authors themselves in Section 1 (`main.tex:89–93`) for $k = 1$, every residue class modulo $d + 1 = 3$ gives a valid subset of the maximum size $3^{n - 1}$. Thus uniqueness fails whenever $k = 1$ and $1 \le n$. (Outside $k \le n$, uniqueness also fails at $n = 1$ for all $k \ge 1$ since all singletons in $\{0, 1, 2\}^1$ have size $1$.)
- **Counterexamples & Repairs**:
  - `Papers.arxiv_2509_26493.counterexample_main_theorem_unique_k_eq_one` (`SpecialCasesAndBackground.lean`) exhibits `modSumLayer 2 2 3 0 ≠ optimalTernarySet 2 1` of equal maximum size $3$ in $\{0, 1, 2\}^2$.
  - `Papers.arxiv_2509_26493.refutation_main_theorem_literal_uniqueness` (`MainTheorem.lean`) refutes the literal `0 ≤ k ≤ n` uniqueness quantifier, and `Papers.arxiv_2509_26493.nonunique_main_theorem_n_eq_one` witnesses non-uniqueness at $n = 1$ for all $k \ge 1$.
  - `Papers.arxiv_2509_26493.the_main_theorem`, `Papers.arxiv_2509_26493.the_main_theorem_of_ne_one`, and `Papers.arxiv_2509_26493.the_main_theorem_unique_iff` establish unconditional maximality for all $n, k$ and prove that uniqueness under $k \le n$ holds if and only if $k \ne 1$.

### 2. Odd Symmetry Sums in Katona's Bounded-Length Chain Lemma (Lemma 3, `main.tex:157–162`)

- **Source statement**: Lemma 3 states that chains shorter than $l$ are "symmetrical around level $m$ (i.e., the sum of coordinates of its first and last element is $2m$)" for some integer $m$.
- **Note**: In cuboids of odd total rank $\sum_i d_i$ (such as $\{0, 1\}^1$), the symmetry sum must be odd (for instance $s = 1$ when $l = 3$), so writing the target sum as an even integer $2m$ leaves the cube un-decomposable. (In Katona [1972], symmetry is around $n / 2$, allowing half-integers $m$.)
- **Counterexample & Repair**:
  - `Papers.arxiv_2509_26493.counterexample_katona_lemma_even_sum` (`SpecialCasesAndBackground.lean`) proves that no bounded-length chain decomposition of $\{0, 1\}^1$ with $l = 3$ has even symmetry sum $2m$ for any $m : \mathbb{N}$.
  - `Order.exists_isBoundedSymmetricChainDecomp_chainProd` (`BoundedSymmetricChain.lean`) and `Papers.arxiv_2509_26493.katona_lemma` (`SpecialCasesAndBackground.lean`) quantify over an arbitrary natural symmetry sum $s : \mathbb{N}$.

### 3. Middle Residue Optimality for $d \ge 2$ in Problem 3 (`main.tex:166–173`)

- **Source statement**: Line 173 infers that $|B_m| = \max_p |B_p|$ implies $m = \lfloor dn / 2 \rfloor$ or $m = \lfloor dn / 2 \rfloor$ (also containing a duplicate floor typo) and concludes $B_{\lfloor dn / 2 \rfloor}$ is optimal.
- **Note**: While Katona's argument proves optimality of $B_m$ for the *maximum* modular rank layer over all $p \bmod (k + 1)$, the specific middle residue $\lfloor dn / 2 \rfloor \bmod (k + 1)$ (or $\lceil dn / 2 \rceil \bmod (k + 1)$) need not maximize $|B_p|$ when $d \ge 2$, because the profile of rank-layer sizes of a cuboid with $d \ge 2$ lacks the binomial monotonicity of $d = 1$. (Additionally, line 146 overloads $|x|$ in the same formula.)
- **Counterexample & Repair**:
  - `Papers.arxiv_2509_26493.counterexample_another_problem_middle_residue` (`SpecialCasesAndBackground.lean`) witnesses at $d = 5, n = 1, k = 3$ that middle residues $2$ and $3$ have layer size $1$ in $\{0, \dots, 5\}^1$, whereas residue $0$ gives `{0, 4}` of size $2$.
  - `Papers.arxiv_2509_26493.exists_modRankLayer_optimal_cuboidBoundedL1Antichain` and `Papers.arxiv_2509_26493.card_le_sup_modSumLayer_of_isCuboidBoundedL1Antichain` prove optimality of a maximizing modular layer.

### 4. Boolean Hypercube ($d = 1$) Uniqueness Requires $k \ge 2$ when $n$ Is Even (Section 3, `main.tex:192–200, 300–305, 353`)

- **Source statement**: Section 3 claims that for any $1 \le k \le n$, when $n$ is even, $B = \{x \in \{0, 1\}^n : |x| \equiv n / 2 \pmod{k + 1}\}$ is the unique largest bounded-width antichain.
- **Note**: At $k = 1$, both modular layers modulo $2$ have size $2^{n - 1}$, so uniqueness for even $n$ fails at $k = 1$ and requires $k \ge 2$ (for odd $n$, both central layers already differ and form the exact two optimal sets at $k = 1$). Also note minor typographic slips in Section 3: line 305 writes "$m = 2, n - 2, \dots$" omitting $m = 1, n - 1$, and line 353 writes $V$ once for $U$.
- **Counterexample & Repair**:
  - `Papers.arxiv_2509_26493.counterexample_bool_unique_k_eq_one` (`BooleanCase.lean`) proves at $n = 2, k = 1$ that `modSumLayer 1 2 2 0` has the same maximum size as `boolOptimalFloor 2 1` while differing from both `boolOptimalFloor 2 1` and `boolOptimalCeil 2 1`.
  - `Papers.arxiv_2509_26493.bool_card_le_optimal` proves the sharp bound for all $1 \le k \le n$, `Papers.arxiv_2509_26493.bool_eq_optimal_iff_of_even` proves uniqueness for $2 \le k \le n$, and `Papers.arxiv_2509_26493.bool_eq_optimal_iff_of_odd` covers $1 \le k \le n$ for odd $n$.

### 5. Dimension Guard $n \ge 2$ When $w([(1, \dots, 1)]) = 0$ (Lemma 13, `main.tex:467–494`)

- **Source statement**: Lemma 13 proves uniqueness even when the singleton chain $((1, \dots, 1))$ has weight $0$, assuming an element of type $(1, n - 2, 1)$ exists below/comparable to points in $\{0, 1, 2\}^n$.
- **Note**: Type $(1, n - 2, 1)$ only exists when $n \ge 2$. At $n = 1, k = 1$, giving weight $1$ to the chain $(0, 1, 2)$ and weight $0$ to $(1)$ gives a valid weight assignment satisfying the lemma's hypotheses for which $\{0\}$ also achieves the maximum size $1$ while differing from $\{1\}$.
- **Counterexample & Repair**:
  - `Papers.arxiv_2509_26493.exists_counterexample_lemma_b11111_n_eq_one` (`TernaryChains.lean`) constructs the $n = 1, k = 1$ weight counterexample.
  - `Papers.arxiv_2509_26493.eq_optimalTernarySet_of_weights` (`TernaryChains.lean`) proves uniqueness under $2 \le n$ and $1 \le k$.

### 6. Shifted Figurate Index, Domain Guard $a + c \le n$, Step Degree, and Strict-Inequality Guard (Lemmas 16–18, Equation (4.10), `main.tex:620–688, 718–720`)

- **Source statement**: Section 4.5 defines $S(d, a, c)$ and $R(d, a, c)$ with coefficient $P_d(i) = \binom{i + d - 1}{d}$ (line 623 also has a dummy summation index typo), states $R(d, a, c) = S(d, \dots) - S(d, \dots) + R(d + 1, \dots)$ in Equation (4.10) (and similarly in the unnumbered $R'$ recurrence in Section 4.6), states closed forms for $S(d, a, c)$ (Lemma 16) and $S'(d, a, c)$ (Lemma 18) without explicitly noting $a + c \le n$, and states Lemma 17 with $a \ge c + d$ for strict inequality $S(d, a, c) > S(d, a + 1, c - 1)$.
- **Note**:
  1. For $S(d, a, c)$ to equal the closed form $\binom{n}{c} \binom{n - c - d - 1}{n - a - c}$ (Lemma 16), the figurate factor must be shifted to start at $i - a + 1$, i.e., $P_d(i - a + 1) = \binom{i - a + d}{d}$ (matching the inductive unfolding where $d = 1$ gives $i - a + 1$ rather than $i$). Analogously, $S'(d, a, c)$ uses $P_d(i - c + 1)$.
  2. Both closed forms (Lemmas 16 and 18) require the valid-type domain guard $a + c \le n$, which is stated explicitly in `figurateSumS_eq_closed_form` and `figurateSumSPrime_eq_closed_form` (for $a + c > n$, the natural-number subtraction $n - a - c$ truncates to $0$, whereas the sum over valid types vanishes).
  3. In Equation (4.10) and the analogous $R'$ recurrence in Section 4.6, the $S$ and $S'$ terms must have shifted degree $d + 1$ rather than $d$ (consistent with Equation (4.9) at $d = 0$, where $S(1, \dots)$ appears).
  4. At the boundary $a = c + d$, one has $S(d, a, c) = S(d, a + 1, c - 1)$ (for example at $n = 2, d = 1, a = 1, c = 0$); strict inequality requires $a > c + d$, which holds along the unfolding as the paper notes in line 680 ($a \ge c + d$ suffices for $\ge$, and $d = 0$ gives strict positivity via $a \ge c + 1$ or the $R$-positivity invariant $a \ge c + d + 1$).
- **Counterexamples & Repairs**:
  - `Papers.arxiv_2509_26493.counterexample_unshifted_figurate_sum`, `Papers.arxiv_2509_26493.counterexample_claim_s_difference_boundary` (`TernaryBinomial.lean`), `Papers.arxiv_2509_26493.counterexample_figurateSumR_step_unshifted_d`, and `Papers.arxiv_2509_26493.counterexample_figurateSumR_nonneg_boundary` (`TernaryOuter.lean`).
  - `Papers.arxiv_2509_26493.figurateSumS_eq_closed_form`, `Papers.arxiv_2509_26493.figurateSumSPrime_eq_closed_form`, `Papers.arxiv_2509_26493.figurateSumS_ge_pred`, `Papers.arxiv_2509_26493.figurateSumS_gt_pred`, `Papers.arxiv_2509_26493.figurateSumR_step`, and `Papers.arxiv_2509_26493.figurateSumR_nonneg` formalize the exact shifted statements, domain guards, and invariants.

### 7. Lower Binomial Index in Lemma 22 and Equation (4.15) (`main.tex:812–830`)

- **Source statement**: Lemma 22 and Equation (4.15) write $\binom{l_C(c) + B - i}{l_C(c)}$ in the inner sum over $0 \le i \le B$ (written with lowercase $b$ typo for $B$).
- **Note**: In the proof in Appendix A (`main.tex:1141–1145`), the intermediate factor is $\binom{l_C(c) + B - h}{l_C(c),\, B - h}$, which equals $\binom{l_C(c) + B - i}{B - i}$ — critically, when $l_C(c) < 0$ (which happens for $c > C$), $\binom{l_C(c) + B - i}{B - i}$ is a generalized binomial coefficient with non-negative lower index $B - i$ and can be nonzero, whereas $\binom{l_C(c) + B - i}{l_C(c)}$ with negative lower index vanishes or differs.
- **Counterexample & Repair**:
  - `Papers.arxiv_2509_26493.counterexample_ternaryF_lower_index` (`TernaryBinomial.lean`) verifies the mismatch at $k = 2, n = 5, B = 0, C = 2$.
  - `Papers.arxiv_2509_26493.ternaryG_eq_ternaryF` and `Papers.arxiv_2509_26493.ternaryAuxU_sub_eq_ternaryG_sub` prove the exact formula with lower index $B - i$.

### 8. Shifted Reflection Index in Lemma 25 and Boundary Guards ($k \ge 2$, $n \ge 1$) in Lemmas 24 and 26 (`main.tex:859–891`)

- **Source statement**: Lemma 24 states $F_k(n, B, 0) \ge 0$ with equality if and only if $B = n$. Lemma 25 states $F_k(n, B, C) = F_k(n, B, A)$ with $A + B + C = n$ (i.e. $F_k(n, B, C) = F_k(n, B, n - B - C)$), and Lemma 26 (lines 889–891) omits explicit $k \ge 2$ and $n \ge 1$ guards when equating $F_k(n, B, C) = F_k(n, B, C - 1)$ with $(B, C) = (n, 0)$. (Line 878 also has a typo writing $F_k(n, B, C) \ge F_k(n, B, C)$.)
- **Note**:
  1. Because `l_C(c) = (C - c) / (k + 1)` and `l_A(a) = (A - a) / (k + 1)`, the Appendix A derivation (`main.tex:1115`) requires $a + c = n - B - k - 1$ rather than $n - B$ so that $\binom{-l_A(a) + j}{i + j} = \binom{l_C(c) - 1 + i}{i + j}(-1)^{i+j}$ maps the index $c \equiv C$ to $a \equiv n - B - C - k - 1$. Thus the exact symmetry is $F_k(n, B, C) = F_k(n, B, n - B - C - k - 1)$, while $F_k(m, B, C) + F_k(m, B - 1, C)$ is symmetric under $C \leftrightarrow m - B - C$ (`ternaryF_add_pred_B_symm`), which closes the three-term boundary step cleanly.
  2. Strict inequality off $(n, 0)$ in Lemma 26 requires $k \ge 2$ (at $k = 1$, $F_1(2, 0, 1) = F_1(2, 0, 0)$).
  3. Both equality characterizations in Lemma 24 (`ternaryF_zero_C_eq_zero_iff`) and Lemma 26 (`ternaryF_eq_pred_iff`) also require the non-degeneracy guard $1 \le n$, because at the degenerate boundary $n = 0, B = 0, C = 0$ one has $F_k(0, 0, 0) = 1 > 0 = F_k(0, 0, -1)$.
- **Counterexamples & Repairs**:
  - `Papers.arxiv_2509_26493.counterexample_symmetry_lemma_literal` (`ternaryF 2 6 1 0 ≠ ternaryF 2 6 1 5`) and `Papers.arxiv_2509_26493.counterexample_lemma25_k_eq_one` (`ternaryF 1 2 0 1 = ternaryF 1 2 0 0`) in `TernaryBinomial.lean`.
  - `Papers.arxiv_2509_26493.ternaryF_zero_C_eq_zero_iff`, `Papers.arxiv_2509_26493.ternaryF_symm`, `Papers.arxiv_2509_26493.ternaryF_add_pred_B_symm`, `Papers.arxiv_2509_26493.ternaryF_ge_pred`, and `Papers.arxiv_2509_26493.ternaryF_eq_pred_iff` establish the exact repaired symmetries, boundary guards ($1 \le n$ and $2 \le k$), and monotonicity characterization.

### 9. Modulus $k + 1$ in $L(n, m)$ (Lemma 27, Appendix A, `main.tex:987–1011`)

- **Source statement**: Line 995 defines $L(n, m) := \{0 \le i \le n : i \equiv m \pmod{k}\}$ whereas line 991 sums $B(n, m)$ over $i \equiv m \pmod{k + 1}$.
- **Note**: Comparing $B(n, m)$ with modulus $k + 1$ requires defining the index set $L(n, m)$ modulo $k + 1$ (otherwise, at $k = 2, n = 3, m = 1, m' = 3$, both $L$ sets equal $\{1, 3\}$ with equal distance to $3/2$, yet $B(3, 1) = 3 > 2 = B(3, 3)$).
- **Counterexample & Repair**:
  - `Papers.arxiv_2509_26493.counterexample_layers_modulo_mod_k` (`SpecialCasesAndBackground.lean`).
  - `Nat.modChooseSum_lt_modChooseSum_iff` (`PaperLib/Combinatorics/Enumerative/ModularBinomialSum.lean`) and `Papers.arxiv_2509_26493.layers_modulo_largest` (`SpecialCasesAndBackground.lean`) prove the theorem with modulus $k + 1$.
