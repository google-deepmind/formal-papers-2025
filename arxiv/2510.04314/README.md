# Relative Divergence and Maximum Relative Divergence Principle for Grading Functions on Partially Ordered Sets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Dukhovny, *"Relative Divergence and Maximum Relative Divergence Principle for Grading Functions on Partially Ordered Sets"*, `arXiv:2510.04314v1`.

## Formalization Notes

The notes below record four minor formula discrepancies identified in `MRDP_for_GFs_on_Posets.tex` (`arXiv:2510.04314v1`) during formalization, together with their amended statements and compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2510_04314/ErrataCounterexamples.lean).

### 1. General Entropy of Normalized Grading Functions (Section 2, lines 93–96)

- **Source statement**: For a grading function $F$ with value range $[m, M]$ ($M > m$) and normalized grading function $\hat{F}(w) = \frac{F(w) - m}{M - m}$, the source writes
  $$\mathcal{D}(F \Vert N)\vert_W = \mathcal{D}(\hat{F} \Vert N)\vert_W + \ln(M - m).$$
- **Mathematical analysis**: Since $F(w) - m = (M - m)\hat{F}(w)$ and $\hat{F}$ has value range $[0, 1]$ of width $1$, applying Property 1 (shift invariance) and Property 3 (line 90–91) with $c = M - m > 0$ gives
  $$\mathcal{D}(F \Vert N)\vert_W = (M - m)\,\mathcal{D}(\hat{F} \Vert N)\vert_W - (M - m)\ln(M - m).$$
- **Counterexample and formalization**: On $W = \{0, 1, 2\}$ with $N(i) = i$ and $F(i) = i$ ($m = 0, M = 2$), $\mathcal{D}(F \Vert N)\vert_W = 0$ whereas $\mathcal{D}(\hat{F} \Vert N)\vert_W + \ln(2) = 2\ln 2 \ne 0$ (`erratum1_normalized_entropy_counterexample`). The amended identity is proved in `chainGeneralEntropy_normalized` ([`Defs.lean`](Papers/arxiv_2510_04314/Defs.lean)).

### 2. Maximum Value and Piecewise-Linear Intercept in Proposition 2.1.1 (Section 2.1, lines 128 and 137)

- **Source statement**: For a grading function $F$ on $W = \{0, \dots, n\}$ with fixed knot values $F(n_k) = m_k$ ($0 = n_0 < n_1 < \dots < n_K = n$, $m = m_0 < m_1 < \dots < m_K = M$, $\Delta_k n = n_k - n_{k-1}$, $\Delta_k m = m_k - m_{k-1}$), line 128 writes the maximum General Entropy as
  $$\sum_{k=1}^K \bigl[\Delta_k m\,\Delta_k n) - \Delta_k m \ln \Delta_k n)\bigr],$$
  and line 137 writes the piecewise-linear interpolant $F(i) = a_k + b_k i$ on $I_k = (n_{k-1}, n_k]$ with $b_k = \Delta_k m / \Delta_k n$ and
  $$a_k = m_k - b_k n_{k-1}.$$
- **Mathematical analysis**:
  1. Applying Lemma One to the normalized block increments $p_i = f_i / \Delta_k m$ on each block of size $\Delta_k n$ gives the exact maximum General Entropy
     $$\sum_{k=1}^K \bigl[\Delta_k m \ln(\Delta_k n) - \Delta_k m \ln(\Delta_k m)\bigr] = -\sum_{k=1}^K \Delta_k m \ln\!\left(\frac{\Delta_k m}{\Delta_k n}\right).$$
  2. With $a_k = m_k - b_k n_{k-1}$, evaluating at $i = n_k$ gives $a_k + b_k n_k = m_k + \Delta_k m \ne m_k$, violating the boundary condition $F(n_k) = m_k$. The exact interpolating intercept is $a_k = m_k - b_k n_k = m_{k-1} - b_k n_{k-1}$.
- **Counterexample and formalization**: For $n = 2, K = 1, n_0 = 0, n_1 = 2, m_0 = 0, m_1 = 2$, the true maximum General Entropy is $0$ (attained uniquely at $F(i) = i$), whereas $\Delta_1 m\,\Delta_1 n - \Delta_1 m \ln \Delta_1 n = 4 - 2\ln 2 \ne 0$ (`erratum2a_prop_2_1_1_max_value_counterexample`), and $a_1 = m_1 - b_1 n_0 = 2$ yields $a_1 + b_1 n_1 = 4 \ne 2 = m_1$ (`erratum2b_prop_2_1_1_intercept_counterexample`). The amended statements are proved in `prop_2_1_1_upper_bound`, `prop_2_1_1_attained`, `prop_2_1_1_unique_maximizer` ([`ChainMRDP.lean`](Papers/arxiv_2510_04314/ChainMRDP.lean)) and `powerset_cardDependent_constrained_max` ([`PowersetMRDP.lean`](Papers/arxiv_2510_04314/PowersetMRDP.lean)).

### 3. Null-Function Symbol in Proposition 4.1.1 (Section 4, lines 416–421)

- **Source statement**: Proposition 4.1.1 assumes two general additively separable grading functions $F(\vec{i}) = \sum_{k=1}^K F_k(i_k)$ and $G(\vec{i}) = \sum_{k=1}^K G_k(i_k)$ on $W = W_1 \otimes \dots \otimes W_K$, while Equation `(12)` (line 420) writes $\sum_{k=1}^K \mathcal{D}(F_k \Vert N_k)\vert_{W_k}$ on the right-hand side instead of $\sum_{k=1}^K \mathcal{D}(F_k \Vert G_k)\vert_{W_k}$.
- **Mathematical analysis**: Along every maximal chain in $W$, step increments of $F$ and $G$ partition across coordinates into the increments of $F_k$ and $G_k$ on $W_k$, yielding $\mathcal{D}(F \Vert G)\vert_W = \sum_{k=1}^K \mathcal{D}(F_k \Vert G_k)\vert_{W_k}$ for general additively separable $G$, which specializes to $\sum_{k=1}^K \mathcal{D}(F_k \Vert N_k)\vert_{W_k}$ when $G = N$.
- **Counterexample and formalization**: For $K = 1, n_0 = 1, F_0(i) = i, G_0(i) = 2i$, $\mathcal{D}(F_0 \Vert G_0)\vert_{W_0} = \ln 2 \ne 0 = \mathcal{D}(F_0 \Vert N_0)\vert_{W_0}$ (`erratum3_prop_4_1_1_null_symbol_counterexample`). Both the general decomposition (`prop_4_1_1_additively_separable`) and the $G = N$ specialization (`prop_4_1_1_generalEntropy`) are proved in [`ChainBundleMRDP.lean`](Papers/arxiv_2510_04314/ChainBundleMRDP.lean).

### 4. Grading Function Extension in Proposition 3.3.2 (Section 3.3, lines 237–238)

- **Source statement**: For a poset $W$ and its minimal `[l-g]` order-enclosure $\hat{W}$, the source states that any grading function $F(w)$ on $W$ can be extended to $\hat{W}$ (preserving its range of values) by setting $F(l) := \inf_{w \in W} F(w)$ and $F(g) := \sup_{w \in W} F(w)$.
- **Mathematical analysis**: Setting $F(l) = \inf_{w \in W} F(w)$ (resp. $F(g) = \sup_{w \in W} F(w)$) yields a strictly monotone grading function on $\hat{W}$ if and only if $W$ is nonempty and, whenever $W$ lacks a least (resp. greatest) element, $\mathrm{range}(F)$ is bounded below (resp. above) and the infimum (resp. supremum) is not attained on $W$. In particular, on any finite poset with two incomparable minimal or maximal elements, the extremum is attained on $W$, so no grading-function extension can keep all values inside $[\inf_{w \in W} F(w), \sup_{w \in W} F(w)]$.
- **Counterexample and formalization**: On the 2-element discrete poset `TwoAntichain` with $F(a) = 0, F(b) = 1$, $F$ is a grading function whereas `OrderEnclosure.extendGF F` is not strictly monotone (`discrepancy4_prop_3_3_2_extendGF_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2510_04314/ErrataCounterexamples.lean)). The sufficient theorem (`OrderEnclosure.isGradingFunction_extendGF`) and the exact necessary-and-sufficient equivalence (`OrderEnclosure.isGradingFunction_extendGF_iff`) are proved in [`PosetMRDP.lean`](Papers/arxiv_2510_04314/PosetMRDP.lean).

*(Note on Section 4.1, lines 451–465)*: In `bundleRelDiv_paramControlled`, the Relative Divergence of $F(\vec{i}) = \sum_{k=1}^K p_k F_k(i_k)$ from $G(\vec{i}) = c \sum_{k=1}^K i_k$ includes the exact scaling term $(\ln c) \sum_{k=1}^K (M_k - m_k) p_k$ (which vanishes when $c = 1$), and `paramControlled_mrdp_unique_max` optimizes Equation `(13)` directly over all nonnegative probability vectors (`0 ≤ p k`, `∑ k, p k = 1`).

## Source & Attribution

- **Title**: *Relative Divergence and Maximum Relative Divergence Principle for Grading Functions on Partially Ordered Sets*
- **Author(s)**: Alexander Dukhovny
- **Copyright**: Copyright © 2025 Alexander Dukhovny (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.04314 (`arXiv:2510.04314v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, calculus derivations, and application models from `arXiv:2510.04314v1` (`MRDP_for_GFs_on_Posets.tex`, Sections 2–4) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. All declarations live inside `namespace Papers.arxiv_2510_04314`.

## Module Map

- [`Defs.lean`](Papers/arxiv_2510_04314/Defs.lean): order-comonotonic grading functions (`IsGradingFunction`), step increments (`chainIncrement`), finite-chain and $\mathbb{Z}$-indexed Relative Divergence (`chainRelDiv`, `intChainRelDiv`), General Entropy (`chainGeneralEntropy`, `intChainGeneralEntropy`), shift/scaling/normalization laws, Gibbs' inequality, and Lemma One (`shannonEntropy_le_log`, `shannonEntropy_eq_log_iff`).
- [`ChainMRDP.lean`](Papers/arxiv_2510_04314/ChainMRDP.lean): Proposition 2.1.1 (`piecewiseLinearChainGF`, `prop_2_1_1_upper_bound`, `prop_2_1_1_attained`, `prop_2_1_1_unique_maximizer`) and Section 2.2 conditional probability derivation via strict concavity of Relative Divergence on $(0, 1)$ (`condProbObj`, `strictConcaveOn_condProbObj`, `condProb_mrdp_unique_max`).
- [`PosetMRDP.lean`](Papers/arxiv_2510_04314/PosetMRDP.lean): Proposition 3.1.1 (`IndepPosetElem`, `indepMaxChain₁`, `indepMaxChain₂`, `strictConcaveOn_indepEventsObj`, `prop_3_1_1_unique_max`), Proposition 3.3.1 (`exists_maxChain_mem_bot_top`, `boundedOrder_eq_sUnion_maxChains`), Proposition 3.3.2 (`OrderEnclosure`, `OrderEnclosure.lift`, `OrderEnclosure.isoOfMinimal`, `OrderEnclosure.extendGF`, `OrderEnclosure.isGradingFunction_extendGF_iff`), serial block-chains and block-chain Relative Divergence (`IsSerialBlockChain`, `IsSerialBlockChain.emb_le_of_lt`, `blockChainRelDiv`), and even-sided split-chain Relative Divergence (`evenSidedSplitChainRelDiv`).
- [`PowersetMRDP.lean`](Papers/arxiv_2510_04314/PowersetMRDP.lean): MRDP on finite power sets $2^X$ (`permChain`, `finset_maxChain_length`, `powersetRelDiv`), subset-cardinality dependent grading functions (`powerset_cardDependent_unconstrained_max`, `powerset_cardDependent_constrained_max`), partition-induced grading functions and Sinai Partition Entropy (`partitionInducedGF`, `powersetRelDiv_partitionInducedGF`, `powersetGeneralEntropy_partitionInducedGF`, `sinai_partitionEntropy_eq`), and two-stage population group-testing updates (`groupTesting_stage1_nullCost`, `groupTesting_partition_cost_rd`).
- [`ChainBundleMRDP.lean`](Papers/arxiv_2510_04314/ChainBundleMRDP.lean): chain bundles $W = \prod_{k=1}^K \{0, \dots, n_k\}$ (`ChainBundle`, `bundleHeight`, `chainBundle_maxChain_props`), height-dependent grading functions (`heightDependent_mrdp_unique_max`), Proposition 4.1.1 on additively separable grading functions (`prop_4_1_1_additively_separable`, `prop_4_1_1_generalEntropy`), and parameter-controlled grading functions (`existsUnique_lagrangeMultiplier`, `paramControlled_mrdp_unique_max`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2510_04314/ErrataCounterexamples.lean): concrete counterexamples on genuine carriers witnessing the four source statement discrepancies documented in `## Formalization Notes`.
