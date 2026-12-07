# Dividing Sums of Cycles in the Semiring of Functional Digraphs (`arXiv:2504.11943`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Florian Bridoux, Christophe Crespelle, Thi Ha Duong Phan, and Adrien
Richard, *"Dividing sums of cycles in the semiring of functional digraphs"*, `arXiv:2504.11943v2`
(compiled TeX source `2026-01-07_div_R1.tex`, DOI `10.1007/s11047-026-10065-w`).

## Formalization Notes

### Statement Discrepancies and Formalization Notes (`arXiv:2504.11943v2`)

This section records mathematical statement discrepancies identified while formalizing Florian
Bridoux, Christophe Crespelle, Thi Ha Duong Phan, and Adrien Richard, *"Dividing sums of cycles in
the semiring of functional digraphs"*, `arXiv:2504.11943v2` (compiled TeX source
`2026-01-07_div_R1.tex`, 2026-03-03, DOI `10.1007/s11047-026-10065-w`). Each item cites the exact
compiled source location, explains the discrepancy under the paper's definitions, points to a
verified Lean counterexample on non-degenerate sums of cycles in `namespace Papers.arxiv_2504_11943`,
and gives the repaired theorem proved under standard Lean axioms.

---

### 1. Consistency of Example 3 (Section 4, `2026-01-07_div_R1.tex`, lines 594–601)

- **Source statement**: The unlabelled Section 4 example following the definition of basic
  instances (compiled as Example 3) states:
  *"The two instances below are consistent, but only one is basic: $(C_2 + C_6, C_{12})$ ...
  $(C_5 + C_6, C_6 + C_{15})$."*
- **Discrepancy**: By Definition 1 (`2026-01-07_div_R1.tex`, lines 459–461), every element
  $x \in L(A, B)$ must satisfy $1 \le x \le |B| / |A|$. For $(C_2 + C_6, C_{12})$ one has
  $|C_{12}| / |C_2 + C_6| = 12 / 8 < 2$, and for $(C_5 + C_6, C_6 + C_{15})$ one has
  $|C_6 + C_{15}| / |C_5 + C_6| = 21 / 11 < 2$. In both cases $x = 1$ is the only positive integer
  at most $|B| / |A|$, and since $\{2, 6\} \lor \{1\} = \{2, 6\} \not\subseteq \{12\}$ and
  $\{5, 6\} \lor \{1\} = \{5, 6\} \not\subseteq \{6, 15\}$, both instances have
  $L(A, B) = \emptyset$ and $L(A) \lor L(A, B) = \emptyset \ne L(B)$, so neither instance is
  consistent.
- **Lean counterexamples**:
  - `Papers.arxiv_2504_11943.CycleSum.not_isConsistent_cycle_two_add_cycle_six_cycle_twelve`
    (`Papers/arxiv_2504_11943/SupportTheory.lean`)
  - `Papers.arxiv_2504_11943.CycleSum.not_isConsistent_cycle_five_add_cycle_six_cycle_six_add_cycle_fifteen`
    (`Papers/arxiv_2504_11943/SupportTheory.lean`)
- **Repaired statements**: Increasing the target cycle multiplicities while keeping $L(B)$
  unchanged restores the $|B| / |A|$ bound: $(C_2 + C_6, 8 C_{12})$ is consistent and non-basic,
  and $(C_5 + C_6, 3 C_6 + C_{15})$ is consistent and basic:
  - `Papers.arxiv_2504_11943.CycleSum.isConsistent_and_not_isBasic_example`
    (`Papers/arxiv_2504_11943/SupportTheory.lean`)
  - `Papers.arxiv_2504_11943.CycleSum.isConsistent_and_isBasic_example`
    (`Papers/arxiv_2504_11943/SupportTheory.lean`)

---

### 2. Sub-Instance Consistency in Valuation Splitting and Decomposition (Section 4.1, Lemma 4, lines 731–737; Section 4.3, Lemmas 9–10, lines 1002–1027)

- **Source statements**: Lemma 4 asserts that for every non-basic consistent instance $(A, B)$ with
  $\gcd L(A, B) = 1$, choosing $b \in L(B)$ and a prime $p$ with $\nu_p(b) > \nu_p(a)$ for all
  $a \in L(A)$ and setting $B_1$ to be the sum of cycles of $B$ of length $\ell$ with
  $\nu_p(\ell) = \nu_p(b)$ and $B_2 = B - B_1$ produces a *consistent* perfect split
  $(A, B_1), (A, B_2)$ whose supports partition $L(A, B)$. Lemmas 9 and 10 iterate Lemma 4 and
  instance reduction to obtain a longer decomposition (and ultimately a basic decomposition) of
  every consistent instance $(A, B)$ into consistent compact sub-instances.
- **Discrepancy**: In the proof of Lemma 4 (`2026-01-07_div_R1.tex`, line 736), for $x \in L(A, B)$
  the proof deduces $x \in L(A, B_i)$ from $L(A) \lor \{x\} \subseteq L(B_i)$ without checking the
  upper bound $x \le |B_i| / |A|$. When $(A, B)$ is consistent but has no solution
  ($\mathrm{Sol}(A, B) = \emptyset$), $|B_i| / |A|$ can be strictly smaller than the required
  witness $x$:
  1. For $(A, B) = (C_6, 2 C_6 + C_{12})$, $(A, B)$ is consistent ($L(A, B) = \{1, 2, 3, 4\}$),
     compact ($\gcd L(A, B) = 1$), and non-basic, and $(b, p) = (12, 2)$ satisfies
     $\nu_2(12) = 2 > 1 = \nu_2(6)$, yet $B_1 = C_{12}$ has $|B_1| / |A| = 2$, so
     $L(C_6, C_{12}) = \emptyset$ and $(C_6, B_1)$ is not consistent (nor does
     $L(A, B_1) \cup L(A, B_2) = \{1, 2\}$ equal $L(A, B) = \{1, 2, 3, 4\}$).
  2. For $(A, B) = (C_6, 4 C_{12} + C_{18})$, $(A, B)$ is consistent ($L(A, B) = \{4, 9\}$),
     compact ($\gcd(4, 9) = 1$), and non-basic, yet $(A, B)$ admits *no* consistent split
     $(C_6, B_1), (C_6, B_2)$ of any kind: any consistent summand containing $C_{18}$ requires
     $9 \in L(C_6, B_i)$ and hence $|B_i| \ge 54$, while the remaining summand is supported on
     $\{12\}$ and requires $4 \in L(C_6, B_j)$ and hence $|B_j| \ge 24$, contradicting
     $|B_1| + |B_2| = |B| = 66 < 78$. Starting from the unique compact reduction
     $\mathcal{L}_1 = [(C_6, 4 C_{12} + C_{18}, 1)]$, no length-$2$ decomposition into consistent
     instances exists.
- **Lean counterexamples**:
  - `Papers.arxiv_2504_11943.CycleSum.not_isConsistentSplit_splitByPadicVal_example`
    (`Papers/arxiv_2504_11943/SupportTheory.lean`)
  - `Papers.arxiv_2504_11943.CycleSum.not_exists_consistentSplit_splitByPadicVal`
    (`Papers/arxiv_2504_11943/SupportTheory.lean`)
  - `Papers.arxiv_2504_11943.CycleSum.not_exists_consistentSplit_four_cycle_twelve_add_eighteen`
    (`Papers/arxiv_2504_11943/DecompositionTheory.lean`)
- **Repaired statements**:
  - Unconditionally, the $p$-adic valuation split is always a *perfect* split with disjoint
    supports satisfying $L(A, B_1) \cup L(A, B_2) \subseteq L(A, B)$ and $p \mid L(A, B_1)$
    (`CycleSum.splitByPadicVal_spec`, `CycleSum.exists_perfect_split_of_not_isBasic_of_isCompact`).
    Consequently, if either split child fails consistency, then $\mathrm{Sol}(A, B) = \emptyset$
    (`CycleSum.decomposition_step_or_empty`). Testing child consistency during each $O(|B|^2)$
    decomposition step (`CycleSum.decompStepCost`, `CycleSum.computeBasicDecompCost` in
    `Papers/arxiv_2504_11943/DecompositionAlgorithm.lean`) detects unsatisfiability immediately and
    preserves Lemma 2 (`CycleSum.exists_lemma2_basic_list`, `CycleSum.lemma2AlgoCost_spec`) and
    Theorem 1 (`CycleSum.countSolutionsAlgoCost_fst`, `CycleSum.countSolutionsAlgoCost_snd_le`,
    `CycleSum.countSolutionsAlgoCost_snd_le_all`) for non-empty (and unconditionally all canonical)
    sums of cycles $A, B$.
  - Under the divisibility hypothesis $A \mid B$ (or under the explicit split size bound
    $x \le |B_i| / |A|$), the valuation split is consistent and Lemmas 4, 9, and 10 hold directly
    (`CycleSum.splitByPadicVal_consistent_spec`, `CycleSum.splitByPadicVal_union_spec`,
    `CycleSum.exists_consistent_perfect_split_of_not_isBasic_of_isCompact`,
    `CycleSum.decomposition_succ_of_not_isBasic_of_dvd`,
    `CycleSum.exists_basic_disjointDecomposition_of_dvd`).

---

### 3. Instance Support of $(C_6, 3 C_6)$ in Example 5 (Section 4.1, `2026-01-07_div_R1.tex`, line 755)

- **Source statement**: For $A = C_6$ and $B_2 = 3 C_6$, Example 5 writes
  *"Since $L(A, B_2) = \{1, 2, 3, 6\}$ we have ..."*
- **Discrepancy**: Because $|3 C_6| / |C_6| = 18 / 6 = 3 < 6$, the integer $6$ exceeds the size
  bound of Definition 1 (for the same reason noted by the authors in Example 1, line 471), so
  $L(C_6, 3 C_6) = \{1, 2, 3\}$. Since no sum of cycles of size $3$ contains $C_6$, the solution
  set $\mathrm{Sol}(C_6, 3 C_6) = \{3 C_1, C_1 + C_2, C_3\}$ and the count
  $\mathrm{sol}(C_6, 3 C_6 + 8 C_{12}) = 6$ in Example 5 are unaffected.
- **Lean counterexample & repaired statement**:
  - `Papers.arxiv_2504_11943.CycleSum.not_mem_instanceSupport_split_example_six`
    (`Papers/arxiv_2504_11943/SupportTheory.lean`)
  - `Papers.arxiv_2504_11943.CycleSum.split_example_spec`
    (`Papers/arxiv_2504_11943/SupportTheory.lean`)

---

### 4. Pairwise Support Disjointness for Solution-Count Multiplicativity (Section 4, Lemma 2, lines 630–641, and Proof of Theorem 1, line 656)

- **Source statement**: In the proof of Theorem 1 (`2026-01-07_div_R1.tex`, line 656), the
  algorithm computes $s_i = \mathrm{sol}(A_i, B_i)$ for each basic instance in Lemma 2 and outputs
  the product $s_1 \cdots s_k$, stating that this *"is correct by the fourth bullet in Lemma 2"*,
  namely $\mathrm{Sol}(A, B) = (\mathrm{Sol}(A_1, B_1) \otimes p_1) + \cdots +
  (\mathrm{Sol}(A_k, B_k) \otimes p_k)$.
- **Discrepancy**: The four bullets of Lemma 2 (and the four bullets defining a decomposition in
  Section 4.3, lines 994–999) do not record that the scaled instance supports $p_i L(A_i, B_i)$ are
  pairwise disjoint. Without pairwise disjointness, distinct tuples of sub-solutions can sum to the
  same element of $\mathrm{Sol}(A, B)$, making $\mathrm{sol}(A, B)$ strictly smaller than
  $s_1 \cdots s_k$. Concretely, for $(A, B) = (C_2, 4 C_2)$, the list
  $[(C_2, 2 C_2, 1), (C_2, 2 C_2, 1)]$ satisfies all four bullets of a basic decomposition of
  length $2 \le |B| = 8$ (since $\mathrm{Sol}(C_2, 2 C_2) = \{2 C_1, C_2\}$ and
  $\{2 C_1, C_2\} + \{2 C_1, C_2\} = \{4 C_1, 2 C_1 + C_2, 2 C_2\} = \mathrm{Sol}(C_2, 4 C_2)$),
  yet $\mathrm{sol}(C_2, 4 C_2) = 3 \ne 4 = 2 \cdot 2$.
- **Lean counterexample & repaired statements**:
  - Counterexample:
    `Papers.arxiv_2504_11943.CycleSum.counterexample_solCount_ne_prod_of_isBasicDecomposition`
    (`Papers/arxiv_2504_11943/DecompositionTheory.lean`)
  - Repaired invariant and theorems (recording pairwise disjointness of $p_i L(A_i, B_i)$, which
    the paper's split-and-reduce algorithm maintains at every step):
    `Papers.arxiv_2504_11943.CycleSum.IsDisjointDecomposition`,
    `Papers.arxiv_2504_11943.CycleSum.solCount_eq_prod_of_isDisjointDecomposition`,
    `Papers.arxiv_2504_11943.CycleSum.exists_lemma2_basic_list`
    (`Papers/arxiv_2504_11943/DecompositionTheory.lean`), and
    `Papers.arxiv_2504_11943.CycleSum.computeBasicDecompCost_spec` /
    `Papers.arxiv_2504_11943.CycleSum.lemma2AlgoCost_spec`
    (`Papers/arxiv_2504_11943/DecompositionAlgorithm.lean`).

---

### 5. At Most One vs. Unique Solution When $1 \in L(B)$ (Section 5, `2026-01-07_div_R1.tex`, line 1102)

- **Source statement**: Immediately preceding Lemma 12, Section 5 states: *"Suppose now that
  $(A, B)$ is a consistent instance and that $1 \in L(B)$. By the easy lemma below,
  $L'(A, B) = \emptyset$, hence there is a unique solution which can be computed in $O(|B|^3)$ with
  the brute force approach on the principal support."*
- **Discrepancy**: Vanishing of the principal support $L'(A, B) = \emptyset$ together with Lemma 11
  implies that $(A, B)$ has *at most one* solution ($\mathrm{sol}(A, B) \le 1$), rather than a
  *unique* solution ($\mathrm{sol}(A, B) = 1$): a consistent instance with $1 \in L(B)$ (even with
  $|A| \mid |B|$) need not have any solution. For $A = 2 C_1 + C_3$ ($|A| = 5$) and
  $B = C_1 + 8 C_3$ ($|B| = 25$), one has $1 \in L(A, B)$,
  $L(A) \lor L(A, B) = \{1, 3\} = L(B)$ (so $(A, B)$ is consistent), $1 \in L(B)$, and
  $|A| \mid |B|$, yet $(A X)(1) = 2 X(1)$ is even for every sum of cycles $X$ whereas $B(1) = 1$,
  so $\mathrm{Sol}(A, B) = \emptyset$ and $\mathrm{sol}(A, B) = 0 \ne 1$.
- **Lean counterexample & repaired statements**:
  - Counterexample:
    `Papers.arxiv_2504_11943.CycleSum.not_solCount_eq_one_of_isConsistent_of_one_mem`
    (`Papers/arxiv_2504_11943/DecompositionTheory.lean`)
  - Repaired bound and $O(|B|^3)$ solver:
    `Papers.arxiv_2504_11943.CycleSum.solCount_le_one_of_isConsistent_of_one_mem`
    (`Papers/arxiv_2504_11943/DecompositionTheory.lean`),
    `Papers.arxiv_2504_11943.CycleSum.principalSupportSolveCost_spec`,
    `Papers.arxiv_2504_11943.CycleSum.principalSupportSolveCost_length`, and
    `Papers.arxiv_2504_11943.CycleSum.principalSupportSolveCost_snd_le_of_isConsistent_of_one_mem`
    (`Papers/arxiv_2504_11943/PrincipalSupportAlgorithm.lean`).

---

### 6. Sign Typo $(1 + \epsilon)$ vs. $(1 - \epsilon)$ in the Bowman–Erdős–Odlyzko Lower Bound (Appendix B, Eq. (11), `2026-01-07_div_R1.tex`, lines 1213–1215)

- **Source statement**: Equation (11) cites Bowman, Erdős, and Odlyzko for the
  estimate that for every $\epsilon > 0$ and all sufficiently large $n$,
  $$(1 + \epsilon)\left(\frac{\mathrm{div}(n)}{2} - 1\right)\ln n \le \ln f(n) \le
    (1 + \epsilon)\frac{\mathrm{div}(n)}{2}\ln n,$$
  where $f(n) = \mathrm{sol}(C_n, n C_n)$ is the number of partitions of $n$ into divisors of $n$.
- **Discrepancy**: In Bowman–Erdős–Odlyzko (*Amer. Math. Monthly* **99**(3), 1992, Problem 6640),
  the factor on the lower bound is $(1 - \epsilon)$, not $(1 + \epsilon)$. Indeed, for every
  $n \ge 1$ with $d = \mathrm{div}(n)$, restricting a divisor partition $X \in \mathrm{Sol}(C_n, n C_n)$
  to its multiplicities on $\mathrm{Div}(n) \setminus \{1\}$ injects into
  $\prod_{a \in \mathrm{Div}(n) \setminus \{1\}} \{0, \dots, n / a\}$, yielding the universal upper
  bound $f(n) \le 2^{d - 1} n^{d / 2 - 1}$ (`CycleSum.divisorPartitionCount_le_two_pow_mul_rpow`).
  Consequently, for every composite $n \ge 4$ ($d \ge 3$, so $d - 1 \le 4(d / 2 - 1)$),
  $\ln f(n) \le (d - 1)\ln 2 + (d / 2 - 1)\ln n < (1 + \epsilon)(d / 2 - 1)\ln n$ whenever
  $\ln n > 4 \ln 2 / \epsilon$ — in particular along all sufficiently large primorial numbers
  $n = p_1 \cdots p_k$, refuting the literal $(1 + \epsilon)$ lower bound of Eq. (11). (Lemma 14
  itself remains unaffected and is proved directly.)
- **Lean counterexamples & repaired statements**:
  - Counterexamples:
    `Papers.arxiv_2504_11943.CycleSum.eventually_kthPrimorial_not_beo_one_add_lower_bound` and
    `Papers.arxiv_2504_11943.CycleSum.not_eventually_beo_one_add_lower_bound`
    (`Papers/arxiv_2504_11943/ManyIrreducibles.lean`)
  - Repaired universal bounds and Bowman–Erdős–Odlyzko asymptotic estimate
    ($(1 - \epsilon)(\mathrm{div}(n)/2 - 1)\ln n \le \ln f(n) \le (1 + \epsilon)(\mathrm{div}(n)/2)\ln n$
    for all sufficiently large $n$):
    `Papers.arxiv_2504_11943.CycleSum.divisorPartitionCount_ge_rpow_div_pow`,
    `Papers.arxiv_2504_11943.CycleSum.divisorPartitionCount_le_two_pow_mul_rpow`, and
    `Papers.arxiv_2504_11943.CycleSum.eventually_log_divisorPartitionCount_bounds`
    (`Papers/arxiv_2504_11943/ManyIrreducibles.lean`).

## Source & Attribution

- **Title**: *Dividing sums of cycles in the semiring of functional digraphs*
- **Author(s)**: Florian Bridoux, Christophe Crespelle, Thi Ha Duong Phan, Adrien Richard
- **Copyright**: Copyright © 2026 Florian Bridoux, Christophe Crespelle, Thi Ha Duong Phan, Adrien Richard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.11943 (`arXiv:2504.11943v2`, compiled source `2026-01-07_div_R1.tex`, 2026-03-03); DOI: https://doi.org/10.1007/s11047-026-10065-w
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, example, figure witness, lemma, proposition, theorem, corollary, and
algorithm in Sections 1–6 and Appendices A–C of `arXiv:2504.11943v2` is formalized inside
`namespace Papers.arxiv_2504_11943` and exported via `Papers/arxiv_2504_11943.lean` under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms,
zero external megatheorems, and zero unproved conjecture hypotheses.

Algorithmic complexity claims (Theorem 1, Lemmas 1, 2, 9, 10, 11, and the Section 5 specializations)
are formalized on explicit computable functions over canonical sparse `(length, multiplicity)` lists
(`CycleSum.CycleList`), paired with step-counted running-time bounds and exact semantic bridges to
`CycleSum` and `FuncDigraph.cycleSubsemiring`. Statement discrepancies found in the compiled TeX
source — together with concrete Lean counterexamples and sharp repaired theorems — are documented in
[Formalization Notes](#formalization-notes).

## Shared Upstream Foundations

- `Mathlib.Combinatorics.Enumerative.Partition.Basic` (`Nat.Partition`): integer partitions of $n$,
  bridged bijectively to `CycleSum` elements of vertex size $n$ (`CycleSum.equivPartition`).
- `PaperLib.Combinatorics.Partition.LogAsymptotic`: Erdős's (1942) universal upper bound
  $p(n) \le \exp(\pi \sqrt{2n/3})$ and logarithmic asymptotic $\log p(n) / \sqrt{n} \to \pi\sqrt{2/3}$
  (`Nat.Partition.card_partition_mono`, `Nat.Partition.card_partition_le_exp`,
  `Nat.Partition.tendsto_log_card_partition_div_sqrt`), used in Appendices A and C.
- `PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes`: Chebyshev prime-counting
  and $k$-th prime bounds used for the primorial asymptotics in Appendix B.

## Section-to-Module Mapping

| Paper Section | Module | Highlights |
| :--- | :--- | :--- |
| Section 1 ($\mathbb{F}$, $\mathbb{S}$) | `Papers/arxiv_2504_11943/FuncDigraph.lean` | `FuncDigraph` ($\mathbb{F}$), disjoint union & direct product semiring, `FuncDigraph.size`, `FuncDigraph.natCast_injective`, `FuncDigraph.cycleSubsemiring` ($\mathbb{S}$), Figs. 1–2 (`fig1_cyclic_transient_spec`, `ofEndo_fig2_mul`) |
| Sections 1–2 (`CycleSum`, Eqs. (3)–(4)) | `Papers/arxiv_2504_11943/CycleSum.lean` | `CycleSum`, `cycle_mul_cycle`, `mul_coeff_mul` & `coeff_mul` (Eq. (4)), `size_def` (Eq. (3)), `toFuncDigraphRingEquiv` (`CycleSum ≃+* FuncDigraph.cycleSubsemiring`) |
| Sections 1–2 (sets, partitions, factorizations) | `Papers/arxiv_2504_11943/CycleSemiring.lean` | `lcmFinset`, `finsetLcm`, `finsetGcd`, `support_mul` (Eq. (5)), `support_subset_divisorsFinset_mul` (Eq. (6)), `equivPartition`, `solutions`, `solCount`, `irreducible_cycle_iff`, `factCount_cycle_two_add_cycle_two` (Fig. 3) |
| Sections 2–4.1 ($L(A,B)$, splits) | `Papers/arxiv_2504_11943/SupportTheory.lean` | `instanceSupport`, Example 1, Eq. (9), `IsConsistent`, Example 2, `IsBasic`, `IsCompact`, `IsSplit`, `IsPerfectSplit`, Lemma 3, Lemma 4, Example 5 |
| Section 4.2 ($\otimes, \oslash, \boxslash$) | `Papers/arxiv_2504_11943/CycleOperations.lean` | `cycleScale` ($A \otimes p$), `cycleDiv` ($A \oslash p$), `cycleContract` ($A \boxslash p$, Eqs. (12)–(13)), Lemma 6, Lemma 7 |
| Sections 4.2–6 (structural theory) | `Papers/arxiv_2504_11943/DecompositionTheory.lean` | `reduceInstance` (Lemmas 5 and 8, Example 8), `IsDisjointDecomposition`, Lemmas 2, 9, and 10, `principalSupport` (Lemma 11), `solCount_le_one_of_coeff_le_one` |
| Sections 2–5 (sparse representation) | `Papers/arxiv_2504_11943/CycleList.lean` | `CycleList`, `IsCanonCycleList`, `toCycleSum`/`ofCycleSum` equivalence, `length_sq_le_two_mul_size`, cost-instrumented `gcdCost`, `lcmCost`, `minFacCost`, and `CycleList` arithmetic |
| Section 3 (Lemma 1) | `Papers/arxiv_2504_11943/BruteForceAlgorithm.lean` | `instanceSupportListCost` ($O(|B|^2)$), `isConsistentListCost` ($O(|B|^2)$), `bruteSupportSolveCost` in $O(|B|^2 (|B|/|A|)^{|L(A,B)|})$ (Eq. (10)) |
| Sections 4.1–4.2 (computable reduction) | `Papers/arxiv_2504_11943/ReductionAlgorithm.lean` | `listGcdCost`, `cycleListDivCost`, `cycleListContractCost`, `reduceInstanceListCost`, `filterByPadicValListCost`, `findNonBasicWitnessCost` |
| Section 4.3 & Theorem 1 | `Papers/arxiv_2504_11943/DecompositionAlgorithm.lean` | `decompStepCost` ($O(|B|^2)$, Lemma 9), `computeBasicDecompCost` & `lemma2AlgoCost` ($O(|B|^3)$, Lemmas 2 and 10), `countSolutionsAlgoCost` in $O(|B|^3 (|B|/|A|)^{\mathrm{div}(\mathrm{lcm}\, L(A))})$ (Eq. (2)) |
| Section 5 (principal-support solver) | `Papers/arxiv_2504_11943/PrincipalSupportAlgorithm.lean` | `extendFromPrincipalSupportCost` ($O(|B|^3)$, Lemma 11), `principalSupportSolveCost` in $O(|B|^3 (|B|/|A|)^{|L'(A,B)|})$, $O(|B|^4)$ basic prime-support case, $O(|B|^3)$ case when $1 \in L(B)$ |
| Appendices A & C (Propositions 1–3) | `Papers/arxiv_2504_11943/IrreduciblePrime.lean` | `tendsto_irredCount_div_card_partition` ($\mathrm{irred}(n)/p(n) \to 1$), `not_prime` & `not_isInlineSemiringPrime_of_ne_zero`, Dodd–Mattics bound `mulPartitionCount_le`, `prodCycleSeqCount_le` & `factCount_le_mul_exp` ($\le n e^{c_0 \sqrt{n}}$) |
| Appendix B | `Papers/arxiv_2504_11943/ManyIrreducibles.lean` | `solCount_cycle_nsmul` (Lemma 13), `eventually_log_divisorPartitionCount_bounds` (Bowman–Erdős–Odlyzko bound), `kthPrimorial` (primorials), `eventually_kthPrimorial_divisorPartitionCount_ge` (Lemma 14), `eventually_kthPrimorial_irredSolCount_ge` (Theorem 2), `eventually_kthPrimorial_factCount_ge` (Corollary 1, Eq. (1)) |
