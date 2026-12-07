# Log-Concavity and Log-Convexity of Restricted Infinite Products

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Krystian Gajdzica, Bernhard Heim, and
Markus Neuhauser, *"Log-Concavity and Log-Convexity of Restricted Infinite Products"*,
`arXiv:2509.11246v1` (https://arxiv.org/abs/2509.11246), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record four localized discrepancies observed while formalizing Krystian Gajdzica,
Bernhard Heim, and Markus Neuhauser, *"Log-Concavity and Log-Convexity of Restricted Infinite
Products"*, `arXiv:2509.11246v1` (`GHN14092025.tex`). None affect
the main classification theorems in Section 2 or the qualitative signs of $\Delta_{E, \ell}(n)$.

### 1. Section 4.2, $n = 4$ when $1, 2, 5 \notin E$ and $3 \in E$

- **Source location**: `GHN14092025.tex` (`arXiv:2509.11246v1`),
  Section 4.2 (lines 954--966).
- **Note**: The general evaluation $Q_E(n) = 2^5 / 5^2$ for even $n$ requires $n \ge 6$
  (equivalently $n \ge 5$). At $n = 4$, since $3 \in E$, one has $M_E(3) = 2$ (from $2 + 1$),
  $M_E(4) = 4$ (from $2 + 2$), and $M_E(5) = 5$ (from $5$), so
  $$Q_E(4) = \frac{M_E(4)^2}{M_E(3) M_E(5)} = \frac{16}{2 \cdot 5} = \frac{8}{5} \neq \frac{32}{25}.$$
  The qualitative conclusion $Q_E(4) > 1$ remains true.
- **Formalized counterexamples & exact value**:
  - `Papers.arxiv_2509_11246.quotientQ_four_of_one_two_five_notMem_three_mem` proves
    `quotientQ E 4 = 8 / 5` whenever `1 ∉ E`, `2 ∉ E`, `5 ∉ E`, and `3 ∈ E`.
  - `Papers.arxiv_2509_11246.quotientQ_primePowerExceptions_three_four` instantiates this on the
    generalized $3$-regular exception set $E_3 = \{3^m : m \ge 1\}$, proving
    `quotientQ (primePowerExceptions 3) 4 = 8 / 5` and `≠ 32 / 25`.
  - `Papers.arxiv_2509_11246.quotientQ_of_one_two_five_notMem_three_mem_even` proves
    `quotientQ E n = 32 / 25` for all even $n \ge 5$.

### 2. Section 4.4, $n = 3$ when $1, 3, 5 \notin E$ and $2, 4 \in E$

- **Source location**: `GHN14092025.tex` (`arXiv:2509.11246v1`),
  Section 4.4 (lines 1005--1019).
- **Note**: The general evaluation $Q_E(n) = 3^2 / 5 = 9 / 5$ for $n \equiv 0 \pmod 3$
  requires $n \ge 6$ (equivalently $n \ge 4$). At $n = 3$, since $2, 4 \in E$, one has $M_E(2) = 1$
  (from $1 + 1$), $M_E(3) = 3$ (from $3$), and $M_E(4) = 3$ (from $3 + 1$), so
  $$Q_E(3) = \frac{M_E(3)^2}{M_E(2) M_E(4)} = \frac{9}{1 \cdot 3} = 3 \neq \frac{9}{5}.$$
  Again, the qualitative conclusion $Q_E(3) > 1$ remains true.
- **Formalized counterexamples & exact value**:
  - `Papers.arxiv_2509_11246.quotientQ_three_of_one_three_five_notMem` proves
    `quotientQ E 3 = 3` whenever `1 ∉ E`, `3 ∉ E`, `5 ∉ E`, `2 ∈ E`, and `4 ∈ E`.
  - `Papers.arxiv_2509_11246.quotientQ_primePowerExceptions_two_three` instantiates this on the
    generalized $2$-regular exception set $E_2 = \{2^m : m \ge 1\}$, proving
    `quotientQ (primePowerExceptions 2) 3 = 3` and `≠ 9 / 5`.
  - `Papers.arxiv_2509_11246.quotientQ_of_one_three_five_mod_zero` proves `quotientQ E n = 9 / 5`
    for all $n \ge 4$ with $n \equiv 0 \pmod 3$.

### 3. Weight-family normalization at $\ell = 1$ in Examples 1 and 2

- **Source location**: `GHN14092025.tex` (`arXiv:2509.11246v1`),
  Section 1 Definition 1 (line 210) and Section 2.1 Examples 1 and 2 (lines 340--432).
- **Note**: Definition 1 assumes $f_1 \equiv 1$, whereas the explicit formulas in
  Example 1 and Example 2 evaluate at $\ell = 1$ to $f_1(2) = 2 \neq 1$ and $f_1(3) = 3 \neq 1$,
  $f_1(4) = 16 \neq 1$, respectively. Since all results in Examples 1 and 2 are asymptotic as
  $\ell \to \infty$, redefining $f_1 \equiv 1$ (`exampleOneWeight` and `exampleTwoWeight`) preserves
  every partition count and discriminant for $\ell \ge 2$ while satisfying
  `IsNormalizedWeightFamily`. Both the raw and normalized sequences are formalized in
  `Papers/arxiv_2509_11246/Examples.lean`, with the $\ell = 1$ evaluations verified in
  `exampleOneWeightRaw_one_two_ne_one` and `exampleTwoWeightRaw_one_three_and_four_ne_one`
  (`Papers/arxiv_2509_11246/Witnesses.lean`).

### 4. Subleading coefficients and discriminant formula in Example 3 (2)--(3)

- **Source location**: `GHN14092025.tex` (`arXiv:2509.11246v1`),
  Section 2.3, Example 3 (2) and (3) (`\label{example13}`, lines 555--669).
- **Discrepancy (a) — discriminant expression in Example 3 (2) (lines 583, 607)**:
  - Line 607 prints $\Delta_{E, \ell}(n) \sim \frac{1}{\left(\frac{n - 1}{3}\right)!
    \left(\frac{n - 7}{3}\right)!} \frac{g_{E, \ell}(7)}{3}
    \left(\frac{g_{E, \ell}(3)}{3}\right)^{\frac{2n - 8}{3}}$ for $n \ge 6$ and $n \equiv 1
    \pmod 3$, carrying a factor $\frac{g_{E, \ell}(7)}{3}$ instead of $\frac{g_{E, \ell}(7)}{7}$
    from the preceding expansion (lines 584--586). This overstates the asymptotic scale by $7 / 3$.
    Line 583 also prints $g_{E, \ell}(n) / 3$ in place of $g_{E, \ell}(3) / 3$ as the factored
    common power. The qualitative conclusion $\Delta_{E, \ell}(n) > 0$ remains true.
  - **Formalized counterexample & amended statement**:
    - `Papers.arxiv_2509_11246.exampleThreePartTwo_paper_formula_not_isEquivalent` proves for
      $E = \{2, 4, 5, 6, 8, 9\}$, $f = \mathrm{powerWeightFamily}$, and $n = 7$ that the ratio
      of $\Delta_{E, \ell}(7)$ over the printed $g_{E, \ell}(7) / 3$ expression tends to
      $3 / 7 \neq 1$, disproving asymptotic equivalence (and
      `exampleThreePartTwo_divisorSum_seven_ne_three` checks $g_{E, 2}(7)/3 = 50/3 \neq 10/3 =
      g_{E, 2}(3)/3$).
    - `Papers.arxiv_2509_11246.restrictedDiscr_exampleThreePartTwo_isEquivalent_mod_one` proves the
      repaired asymptotic equivalence with $\frac{g_{E, \ell}(7)}{7}$.
- **Discrepancy (b) — subleading coefficient $2 / 3$ vs $(3 \lfloor m / 3 \rfloor + 1) / 6$
  (lines 560, 627, 632; propagated to lines 589--594 and 648--658)**:
  - For $m \ge 6$ with $m \equiv 0 \pmod 3$ in Example 3 (2)--(3), and for $m \ge 6$ with
    $m \equiv 1 \pmod 3$ in Example 3 (3), writing $q = \lfloor m / 3 \rfloor \ge 2$, the
    binomial-convolution leading term $\binom{q + f_\ell(3)}{q}$ minus
    $\frac{1}{q!} (g_{E, \ell}(3) / 3)^q = \frac{1}{q!} (f_\ell(3) + 1/3)^q$ has subleading term
    $$\frac{\frac{q(q + 1)}{2} - \frac{q}{3}}{q!} f_\ell(3)^{q - 1} + O\!\left(f_\ell(3)^{q - 2}\right)
      \sim \frac{3q + 1}{6\, (q - 1)!} \left(\frac{g_{E, \ell}(3)}{3}\right)^{q - 1},$$
    so the true subleading coefficient is $\frac{3 \lfloor m / 3 \rfloor + 1}{6}$ rather than
    the constant $2 / 3$ (which holds only for $q = 1$, i.e. $m \in \{3, 4\}$). While
    $p_{E, \ell}(m) \sim \beta_m^{\mathrm{paper}}(\ell)$ still holds at leading order (proved in
    `restrictedPartitionCount_exampleThreePartTwo_paperBeta_isEquivalent` and
    `restrictedPartitionCount_exampleThreePartThree_paperBeta_isEquivalent`), the second-order
    asymptotic equivalence $p_{E, \ell}(m) - L_m(\ell) \sim S_m^{\mathrm{paper}}(\ell)$ fails
    whenever $q \ge 2$ (e.g. at $m = 6$ or $m = 7$, where $\frac{7/6}{2/3} = \frac{7}{4}$). The
    lower-order difference terms in lines 589--594 and 648--658 do not affect the leading
    discriminant terms or signs.
  - **Formalized counterexamples & amended statements**:
    - `Papers.arxiv_2509_11246.exampleThreePartTwo_subleading_coeff_witness_six`,
      `Papers.arxiv_2509_11246.exampleThreePartThree_subleading_coeff_witness_six`, and
      `Papers.arxiv_2509_11246.exampleThreePartThree_subleading_coeff_witness_seven` prove on
      $E = \{2, 4, 5, 6, 8, 9\}$ ($n = 6$) and $E = \{2, 4, 5, 6, 7, 9, 10\}$ ($n = 6, 7$) with
      $f = \mathrm{powerWeightFamily}$ that the second-order remainder ratios tend to $7 / 4 \neq 1$.
    - `Papers.arxiv_2509_11246.restrictedPartitionCount_subleading_exampleThreePartTwo_isEquivalent`
      and `Papers.arxiv_2509_11246.restrictedPartitionCount_subleading_exampleThreePartThree_isEquivalent`
      prove the exact second-order asymptotic equivalences with coefficient
      $(3 \lfloor n / 3 \rfloor + 1) / 6$.

## Source & Attribution

- **Title**: *Log-Concavity and Log-Convexity of Restricted Infinite Products*
- **Author(s)**: Krystian Gajdzica, Bernhard Heim, Markus Neuhauser
- **Copyright**: Copyright © 2025 Krystian Gajdzica, Bernhard Heim, Markus Neuhauser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.11246 (`arXiv:2509.11246v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

The formalization covers all compiled definitions, asymptotic criteria, combinatorial lemmas,
$Q_E(n)$ evaluations, subleading $A_E^\star$ applications, classification theorems, generalized
$k$-regular partition corollaries, and concrete worked examples in
`GHN14092025.tex` (`arXiv:2509.11246v1`, up to `\end{document}`,
excluding `\iffalse...\fi` blocks on lines 672--677 and 1489--1506):

- **Foundations & first-order criteria (Section 1 Definition 1 & Section 3)**:
  - `IsNormalizedWeightFamily`: normalized weight families $f_\ell(n)$ bounded between
    $n^{\Phi(\ell)}$ and $n^{\Psi(\ell)}$ with $0 \le \Psi(\ell) - \Phi(\ell) \le B$,
    $f_1 \equiv 1$, and $\Phi(\ell) \to \infty$, plus the canonical power-weight family
    `powerWeightFamily` ($f_\ell(n) = n^{\ell - 1}$).
  - Equations (3.1)--(3.2) (`restrictedGeneratingSeries`, `restrictedDivisorSum`,
    `restrictedSigma`), Lemma 3.1 (`rpow_largestAllowedDivisor_le_restrictedDivisorSum`,
    `restrictedDivisorSum_le_restrictedSigma_mul_rpow`), Proposition 3.2 (`exists_ratio_bounds`),
    Theorem 3.3 (`thm_basic_logConcave` when $Q_E(n) > 1$ and `thm_basic_logConvex` when
    $Q_E(n) < 1$, plus `IsStrictLogConcaveAt` / `IsStrictLogConvexAt` forms), and the Section 3
    prime-divisibility dichotomy.
- **Combinatorial maximization of $M_E(n)$ (Section 6, Lemmas 6.1--6.5)**:
  - Exact formulas and uniqueness theorems for maximizing partitions across all six regimes of
    $E \subseteq \mathbb{N}$: $\{1, 2, 3\} \subseteq S$, $\{1, 2, 5\} \subseteq S$ with $3 \in E$,
    $\{1, 2\} \subseteq S$ with $\{3, 5\} \subseteq E$, $\{1, 3, 5\} \subseteq S$ with
    $\{2, 4\} \subseteq E$, $\{1, 3\} \subseteq S$ with $\{2, 4, 5\} \subseteq E$, and
    $\{1, r, r + 1\} \subseteq S$ with $\{2, \ldots, r - 1\} \subseteq E$ ($r \ge 3$).
- **Subleading $A_E^\star$ criterion (Section 5, Equation (5.2) & Theorem 5.1)**:
  - Second-order asymptotic expansion of $p_{E, \ell}(n)$ via `maxSupportKostantSum`, Theorem 5.1
    (`thm_involved_logConcave` / `thm_involved_logConvex` when $Q_E(n) = 1$), and ratio criteria
    for multi-maximizer cases (`eventually_logConcave_of_kostantSum_ratio`,
    `eventually_logConvex_of_kostantSum_ratio`).
- **Exact $Q_E(n)$ evaluations & classification (Section 4 & Section 2 Theorems 2.1--2.6)**:
  - `quotientQ_of_*` evaluations across Sections 4.1--4.6, `thm_one_two_three`,
    `thm_one_two_three_four_mem`, `thm_one_two_three_mem`, `thm_one_three`, `thm_one_three_five`,
    and `thm_one_r_succ`, along with generalized $k$-regular partition corollaries
    (`primePowerExceptions_two_classification`, `primePowerExceptions_three_classification`,
    `primePowerExceptions_four_classification`, `primePowerExceptions_ge_five_classification`), the
    $4 \in E$ contrast (`four_mem_classification`), the Abstract $r = 3$ specialization
    (`abstract_three_four_notMem_two_mem`), and the Section 5.2 threshold theorems
    (`eventually_logConvex_of_one_two_three_four_notMem`,
    `eventually_logConcave_of_one_two_three_four_notMem`).
- **Concrete examples (Examples 1, 2, 3 (1)--(3), and Section 5 remarks)**:
  - Example 1 (`exampleOneWeightRaw` / `exampleOneWeight`): eventual strict log-concavity for
    $n \equiv 2 \pmod 3$, $n > 2$.
  - Example 2 (`exampleTwoWeightRaw` / `exampleTwoWeight`): infinite oscillation between strict
    log-concavity on even $\ell$ and strict log-convexity on odd $\ell$ for $n \equiv 2 \pmod 3$,
    $n > 2$.
  - Example 3 (1) (`oneThreeCompl`, $S = \{1, 3\}$): exact generating series
    $(1 - X)^{-1} (1 - X^3)^{-f_\ell(3)}$, closed form
    $\binom{\lfloor n / 3 \rfloor + f_\ell(3)}{\lfloor n / 3 \rfloor}$, and Section 5 boundary witness
    showing $\Delta_{E, \ell}(n) = 0$ despite $Q_E(n) = 1$, $M_E(n) = M_E(n - 1)$, and
    $A_E(n)^2 / (A_E(n - 1) A_E(n + 1)) = 2 > 1$.
  - Example 3 (2) ($1, 3, 7 \notin E$, $2, 4, 5, 6, 8, 9 \in E$, $n \ge 6$): exact $\tilde{M}_E(n)$,
    second-order asymptotic expansion, and asymptotic formula showing $\Delta_{E, \ell}(n) > 0$
    for $n \equiv 1 \pmod 3$.
  - Example 3 (3) ($1, 3, 8 \notin E$, $2, 4, 5, 6, 7, 9, 10 \in E$, $n \ge 6$): exact
    $\tilde{M}_E(n)$, second-order asymptotic expansion, and asymptotic formula showing
    $\Delta_{E, \ell}(n) < 0$ for $n \equiv 1 \pmod 3$.

Four localized discrepancies identified against the compiled source (two boundary indices in Section
4, the $\ell = 1$ initial normalization in Examples 1 and 2, and the subleading / discriminant
formulas in Example 3 (2)--(3)) are formally disproved on canonical carriers and repaired in
`## Formalization Notes` and [Witnesses.lean](Papers/arxiv_2509_11246/Witnesses.lean).

## Module Map

| Source section | Lean module | Main declarations |
|---|---|---|
| §1 Def 1, §3 (3.1)--(3.2), Lem 3.1, Prop 3.2, Thm 3.3 | [Basic.lean](Papers/arxiv_2509_11246/Basic.lean) | `IsNormalizedWeightFamily`, `powerWeightFamily`, `restrictedPartitionCount`, `restrictedDiscr`, `quotientQ`, `thm_basic_logConcave`, `thm_basic_logConvex` |
| §6 Lemmas 6.1--6.5 | [Lemmata.lean](Papers/arxiv_2509_11246/Lemmata.lean) | `maxSupportProduct_*`, `prod_eq_maxSupportProduct_iff_*` |
| §5 (5.2), Thm 5.1, §5.2 | [Subleading.lean](Papers/arxiv_2509_11246/Subleading.lean) | `secondMaxSupportProduct`, `maxSupportCoeff`, `maxSupportKostantSum`, `thm_involved_logConcave`, `thm_involved_logConvex`, `eventually_*_of_kostantSum_ratio` |
| §4.1--4.6, §5 Remark | [Quotient.lean](Papers/arxiv_2509_11246/Quotient.lean) | `quotientQ_of_*`, `maxSupportProduct_pred_lt_*`, `maxSupportProduct_eq_pred_of_mem_two_four_five` |
| Abstract, §1, §2 Thms 2.1--2.6, §5.1--5.3 | [Classification.lean](Papers/arxiv_2509_11246/Classification.lean) | `thm_one_two_three`, `thm_one_two_three_four_mem`, `thm_one_two_three_mem`, `thm_one_three`, `thm_one_three_five`, `thm_one_r_succ`, `primePowerExceptions_*`, `abstract_three_four_notMem_two_mem` |
| §2.1 Ex 1--2, §2.3 Ex 3 (1), §5 Remark | [Examples.lean](Papers/arxiv_2509_11246/Examples.lean) | `exampleOneWeight*`, `exampleTwoWeight*`, `oneThreeCompl`, `restrictedPartitionCount_eq_choose_of_partSupport_eq_one_three`, `exampleThreePartOne_sectionFive_remark` |
| §2.3 Ex 3 (2)--(3) tail & $\tilde{M}_E(n)$ | [SubleadingExamples.lean](Papers/arxiv_2509_11246/SubleadingExamples.lean) | `tailPartitionCount`, `restrictedPartitionCount_eq_sum_choose_mul_tail`, `tail_sum_*_bound`, `secondMaxSupportProduct_exampleThreePartTwo`, `secondMaxSupportProduct_exampleThreePartThree` |
| §2.3 Ex 3 (2)--(3) asymptotics | [ExampleThree.lean](Papers/arxiv_2509_11246/ExampleThree.lean) | `exampleThreeLeading`, `exampleThreePartTwo*`, `exampleThreePartThree*`, `restrictedDiscr_exampleThreePartTwo_isEquivalent_mod_one`, `restrictedDiscr_exampleThreePartThree_isEquivalent_mod_one` |
| Formalization notes disproofs & non-vacuity witnesses | [Witnesses.lean](Papers/arxiv_2509_11246/Witnesses.lean) | `quotientQ_primePowerExceptions_*`, `exampleThreePartTwo_paper_formula_not_isEquivalent`, `exampleThreePart*_subleading_coeff_witness_*`, `witness_*` |
| Formalization notes & repairs | `## Formalization Notes` | Detailed source citations and amended statements |
| Umbrella export | [../arxiv-2509.11246.lean](Papers/arxiv_2509_11246/) | Re-exports all nine submodules |
