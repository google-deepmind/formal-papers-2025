# Formalization of arXiv:2501.13105 — *On the Service Rate Region of Reed--Muller Codes*

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Hoang Ly, Emina Soljanin, and V. Lalitha, *On the Service Rate Region of Reed--Muller
  Codes* ([arXiv:2501.13105](https://arxiv.org/abs/2501.13105))
- **Source**: `RM-TIT.tex`
- **Root umbrella**: `Papers/arxiv_2501_13105.lean` (`Papers.arxiv_2501_13105`)
- **`PaperLib` prerequisites authored/extended**:
  - `PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight` (within
    `PaperLib.InformationTheory.Coding.ReedMuller`, `PaperLib/InformationTheory/Coding/ReedMuller`)
  - `PaperLib.InformationTheory.Coding.ServiceRate.{HypergraphLP,Region}` (`PaperLib/InformationTheory/Coding/ServiceRate`)
- **Reused foundations**:
  - `PaperLib.InformationTheory.Coding.ReedMuller.{Basic,AffineAction}`,
    `PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality`,
    `PaperLib.LinearAlgebra.FiniteDimensional.{GaussianBinomial,SubspaceCount}`,
    `PaperLib.Combinatorics.Hypergraph.MultiHypergraph`,
    `PaperLib.Optimization.LinearProgramming.StrongDuality`, and
    `TauCeti.InformationTheory.Coding.{Matrix,Duality,GeneratorParityCheck,MinimumDistance,Reindex}`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.

## Formalization Notes

All differences from the source statements found in `RM-TIT.tex` (*On the
Service Rate Region of Reed--Muller Codes*, Hoang Ly, Emina Soljanin, and V. Lalitha) are
documented below: (1) exact source location,
(2) mathematical explanation of the counterexample, (3) compiling Lean 4 counterexample satisfying
all remaining original hypotheses, and (4) sharp amended theorem(s).

---

### 1. Size-equality claim when $\ell = r$ in Theorem 5 and Remark 2 (Section IV)

1. **Source location**: `RM-TIT.tex`, Section IV, Theorem 5 and Remark 2:
   *"Furthermore, when $\ell = r$, the set $S$ has a size of $2^r$, which matches the size of
   all other recovery sets for $a_{\sigma^r}$."*
2. **Counterexample explanation**: Even when the proof restricts attention to *minimal* recovery
   sets, $2^r$ is only a lower bound, not the exact size of every minimal recovery set for an
   order-$r$ message symbol. Take $\mathrm{RM}(1, 3)$ ($r = 1, m = 3$, satisfying $r + 1 \le m$)
   and the order-$1$ message symbol $j = 3$ (0-indexed; corresponding to $\sigma^1 = (1)$ in
   $1$-based notation, where $S = \{0, 1\}$ has size $2^1 = 2$). Using the $0$-indexed columns of
   `rmGenMatrix 1 3`:
   $$c_1 + c_2 + c_4 + c_6 = \begin{pmatrix}1\\0\\0\\1\end{pmatrix} + \begin{pmatrix}1\\0\\1\\0\end{pmatrix} + \begin{pmatrix}1\\1\\0\\0\end{pmatrix} + \begin{pmatrix}1\\1\\1\\0\end{pmatrix} = \begin{pmatrix}0\\0\\0\\1\end{pmatrix} = \mathbf{e}_3,$$
   and no proper subset of $R = \{1, 2, 4, 6\}$ recovers $\mathbf{e}_3$ (since checking all linear
   combinations of columns $\{1, 2, 4, 6\}$ forces every coefficient to equal $1$ in $\mathbb{F}_2$).
   Hence $R = \{1, 2, 4, 6\}$ is a minimal recovery set for symbol $j = 3$ of order $\ell = r = 1$
   with $|R| = 4 \ne 2^1$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2501_13105/RecoverySets.lean`):
   - `Papers.arxiv_2501_13105.erratum_thm_RecoverySetSize_rmOneThree_ne`
4. **Sharp amended theorem** (`Papers/arxiv_2501_13105/RecoverySets.lean`):
   - `Papers.arxiv_2501_13105.recoverySet_card_ge_two_pow_of_order_eq` (proving $2^r \le |R|$ for
     every recovery set $R$ of an order-$r$ symbol when $r + 1 \le m$), alongside
     `Papers.arxiv_2501_13105.recoverySet_card_bounds_lt_order` for $\ell < r$ and
     `Papers.arxiv_2501_13105.reedDecoding_partition` for the $2^{m-r}$ minimum-size coset recovery
     sets of size $2^r$.

---

### 2. Omitted $R \ne S$ exclusion at $\ell = r$ in Theorem 6 and Remark 1 (Section IV)

1. **Source location**: `RM-TIT.tex`, Section IV, Theorem 6 (*"For each symbol $a_{\sigma^\ell}$,
   there are exactly $\binom{m-\ell}{r+1-\ell}_2$ recovery sets of size $2^{r+1} - 2^\ell$."*) and
   Remark 1 (*"When $\ell = r$, $\binom{m-r}{1}_2 = 2^{m-r} - 1$ additional recovery sets"*).
2. **Counterexample explanation**: Step 1 of the proof of Theorem 6 analyzes recovery sets $S'$
   *different from* $S$ (so $|S'| = 2^{r+1} - 2^\ell$ forces $S' \cap S = \emptyset$ and puts
   $S'$ in bijection with $(r+1)$-dimensional subspaces $F \supseteq \mathscr{S}$). When
   $\ell < r$, $|S| = 2^\ell < 2^r < 2^{r+1} - 2^\ell$, so $S$ does not have size $2^{r+1} - 2^\ell$
   and the exclusion $S' \ne S$ is automatic. However, when $\ell = r$,
   $$|S| = 2^r = 2^{r+1} - 2^r,$$
   so $S$ itself also has size $2^{r+1} - 2^r$. Consequently:
   - $\binom{m-r}{1}_2 = 2^{m-r} - 1$ counts only the minimal recovery sets of size $2^r$ *other
     than* $S$ (which are the $2^{m-r} - 1$ nontrivial cosets of $\mathscr{S}$),
   - while the total number of minimal (or all) recovery sets of size $2^r$ is $2^{m-r}$, as
     later stated in Remark 2.
   Explicitly, in $\mathrm{RM}(1, 2)$ ($r = 1, m = 2$) at order-$1$ symbol $j = 2$ (0-indexed),
   there are $2^{2-1} = 2$ minimal recovery sets of size $2^{1+1} - 2^1 = 2$, namely $\{0, 1\}$ and
   $\{2, 3\}$, whereas $\binom{2-1}{1+1-1}_2 = \binom{1}{1}_2 = 1 \ne 2$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2501_13105/RecoveryEnumeration.lean`):
   - `Papers.arxiv_2501_13105.erratum_thm_RecoverySetCount_rmOneTwo_ne`
4. **Sharp amended theorems** (`Papers/arxiv_2501_13105/RecoveryEnumeration.lean`):
   - `Papers.arxiv_2501_13105.recoverySetCount_ne_smallest` (unconditional count
     $\binom{m-\ell}{r+1-\ell}_2$ for all $\ell \le r$ when restricting to $R \ne S$, plus the
     1-design count $\binom{m-\ell-1}{r-\ell}_2$ for $p \notin S$),
   - `Papers.arxiv_2501_13105.recoverySetCount_of_order_lt` and
     `Papers.arxiv_2501_13105.restate_recoverySet_lt_order` (unrestricted count when $\ell < r$),
   - `Papers.arxiv_2501_13105.recoverySetCount_of_order_eq` and
     `Papers.arxiv_2501_13105.restate_recoverySet_eq_order_repaired` (exact count $2^{m-r}$ and
     pairwise disjointness when $\ell = r$).

---

### 3. Missing $\ell \le m - r$ hypothesis in the primal statement of Corollary 1 (Section IV)

1. **Source location**: `RM-TIT.tex`, Section IV, Corollary 1, third paragraph:
   *"Equivalently, for each $\ell \in \{0, 1, \dots, r\}$, the number of minimum-weight codewords
   $\boldsymbol{x}$ in the Reed--Muller code $\mathrm{RM}(r, m)$ that include the first $2^\ell$
   coordinates in their support, $\{1, 2, \dots, 2^\ell\} \subseteq \mathrm{Supp}(\boldsymbol{x})$,
   is given by the Gaussian binomial coefficient $\binom{m-\ell}{m-r-\ell}_2$."*
2. **Counterexample explanation**: Dualizing the dual-code result ($\mathrm{RM}(r, m)^\perp =
   \mathrm{RM}(m - r - 1, m)$ for $\ell \le r$, i.e., replacing $r$ by $r' = m - r - 1$) replaces
   the dual condition $\ell \le r' + 1$ — more sharply $\ell \le r'$ when constraining to
   $2^\ell \le 2^{m-r}$ points of a minimum-weight codeword — by $\ell \le m - r$. Taking $\ell$ in
   $\{0, \dots, r\}$ instead of $\{0, \dots, m - r\}$ fails whenever $m - r < \ell \le r$: a
   minimum-weight codeword of $\mathrm{RM}(r, m)$ has weight $2^{m - r} < 2^\ell$, so it cannot
   contain $2^\ell$ coordinates in its support! Explicitly, on $\mathrm{RM}(2, 3)$ ($r = 2,
   m = 3$, satisfying $r + 1 \le m$), taking $\ell = 2 \le r$ yields minimum weight $2^{3-2} = 2$,
   so no minimum-weight codeword can equal $1$ on the first $2^2 = 4$ coordinates; thus the exact
   count is $0$, whereas `qBinom 2 (3 - 2) (3 - 2 - 2) = qBinom 2 1 0 = 1 ≠ 0` (even in Lean's
   truncated $\mathbb{N}$-subtraction, and undefined/zero mathematically when $m - r - \ell < 0$).
3. **Compiling Lean counterexample** (`Papers/arxiv_2501_13105/RecoveryEnumeration.lean`):
   - `Papers.arxiv_2501_13105.erratum_constrained_minweight_primal_rmTwoThree_ne`
4. **Sharp amended theorems** (`Papers/arxiv_2501_13105/RecoveryEnumeration.lean`):
   - `Papers.arxiv_2501_13105.natCard_minWeight_dualReedMullerCode_constrained` (for `ℓ ≤ r` with
     `r + 1 ≤ m`, both on `Fin m → ZMod 2` and reindexed on `Fin (2 ^ m) → ZMod 2`),
   - `Papers.arxiv_2501_13105.natCard_minWeight_reedMullerCode_constrained` (repaired primal
     statement for `ℓ ≤ m - r` with `r ≤ m`, proving count $\binom{m - \ell}{m - r - \ell}_2$),
     alongside `Papers.arxiv_2501_13105.rmTwoFour_constrained_minweight_counts` verifying $(35, 7, 1)$
     on $\mathrm{RM}(2, 4)$.

---

*Additional minor prose notes (already handled faithfully in Lean without weakening any theorem)*:
- **Section IV (Remark 3 and preceding prose)**: The preceding prose describes the map from
  coordinate-constrained dual codewords to recovery sets as an *injection*, whereas Remark 3
  writes *"one-to-one correspondence between each recovery set $R \in \Pi$ and a codeword
  $\boldsymbol{x} \in \mathcal{C}^\perp$ with $S \subseteq \mathrm{Supp}(\boldsymbol{x})$"*. The
  Lean formalization resolves this ambiguity explicitly by proving both
  `Papers.arxiv_2501_13105.disjointRecoverySumEquivDual` (an exact bijection when $\Pi$ comprises
  all $S$-disjoint column-sum recovery sets) and
  `Papers.arxiv_2501_13105.minimalDisjointRecoveryToDual_injective` together with
  `Papers.arxiv_2501_13105.rmOneThree_minimalDisjointRecovery_not_surjective` (showing that the
  restriction to *minimal* disjoint recovery sets is strictly injective on $\mathrm{RM}(1, 3)$).
- **Section V (prose following Corollary 2)**: Prose following Corollary 2 writes strict
  inequalities $2 > \frac{1+2^{m-r}}{1+2^{m-r-1}} > \frac{1+2^{m-r}}{2^{m-r}}$, whereas at
  $m = r + 1$ the right two quantities coincide ($3/2 = 3/2$). The Lean theorem
  `Papers.arxiv_2501_13105.enclosingSimplex_ratio_lt_two` proves the universally true form with `≤`
  on the inner ratios and strict `< 2` at the outer factor-of-$2$ bound for all $r + 1 \le m$.

## Source & Attribution

- **Title**: *On the Service Rate Region of Reed-Muller Codes*
- **Author(s)**: Hoang Ly, Emina Soljanin, V. Lalitha
- **Copyright**: Copyright © 2026 Hoang Ly, Emina Soljanin, V. Lalitha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.13105 (`arXiv:2501.13105v6`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Binary Reed–Muller Ordering, Generator Matrix & Duality Bridges (`Ordering.lean`)**:
   - Constructs the canonical binary Euclidean-geometry point equivalence
     `rmPointEquiv m : Fin (2 ^ m) ≃ (Fin m → ZMod 2)`, set-column transfer `rmColsOfSet`, and
     degree-shell bitmask ordering `rmRowSubset r m j` together with exact object-order bounds
     `rmObjectOrder r m j` matching the paper's object-order range.
   - Builds the canonical binary Reed–Muller generator matrix `rmGenMatrix r m` and proves
     `linearIndependent_rmGenMatrix_row`, `generatedBy_rmGenMatrix`, and `isGeneratorMatrix_rmGenMatrix`
     unconditionally for all `r, m : ℕ`, along with dual-code and parity-check bridges
     (`mem_checkedBy_rmGenMatrix_iff_mem_dual`, `symmDiff_mem_dual_of_sum_col_eq`,
     `union_mem_dual_of_sum_col_eq`) and concrete benchmarks for $\mathrm{RM}(1, 2)$ and
     $\mathrm{RM}(2, 4)$.
2. **Problem Statement, Hypergraph LP Duality & $\mathrm{RM}(1, 2)$ (`ProblemStatement.lean`)**:
   - Formalizes polytope geometry (`serviceRateRegion_isPolytopeProperties`, Lemma 1),
     minimal-vs-all recovery allocation equivalence (`serviceRateRegion_allRecovery_equiv`), and
     fractional-matching characterization (`mem_serviceRateRegion_iff_isFracMatching`,
     Proposition 1).
   - Proves global and induced-subgraph LP sum bounds (`serviceRateRegion_sum_le_matchingNumber`,
     `sum_subset_le_inducedVertexCoverNumber_le_matchingNumber`, Proposition 2), completely determines
     the minimal recovery sets and exact service rate region $\{(d_0, d_1, d_2) \ge 0 \mid
     d_0 + d_1 + d_2 \le 2\}$ of $\mathrm{RM}(1, 2)$ (`rmOneTwo_mem_serviceRateRegion_iff`,
     Example 1), and supplies both empty ($\mathrm{RM}(1, 2)$) and nonempty
     ($\mathrm{RM}(1, 3)$) witnesses showing $\nu^*(\Gamma_{\mathbf{G}}) \ne \tau^*(\Gamma')$ in
     general (consistent with Proposition 2's $\nu^*(\Gamma') = \tau^*(\Gamma')$).
3. **Reed–Muller Geometry & $\mathrm{RM}(2, 4)$ Preliminaries (`ReedMullerProperties.lean`)**:
   - Formalizes exact parameters $[2^m, \sum_{i=0}^r \binom{m}{i}, 2^{m-r}]_2$ and Euclidean duality
     $\mathrm{RM}(r, m)^\perp = \mathrm{RM}(m - r - 1, m)$ (`reedMullerCode_params_and_dual`), the
     minimum-weight flat classification (`reedMullerCode_minWeight_iff_flat`, Theorem 1),
     generation by $(m - r)$-flat indicators (`reedMullerCode_eq_span_minWeight_flats`,
     Theorem 2), and Hadamard intersection identities (Lemma 2).
   - Verifies the full $11 \times 16$ $\mathrm{RM}(2, 4)$ generator matrix `rmGenMatrix_two_four`, flat
     intersection witnesses (Example 2), the four disjoint size-$4$ recovery sets for $a_{12}$,
     and non-minimality of the size-$12$ union (`rmTwoFour_firstTwelve_isRecoverySet_not_minimal`).
4. **Recovery Flats, Size Bounds, Reed Decoding & Enumeration (`RecoverySets.lean`, `RecoveryEnumeration.lean`)**:
   - Constructs canonical $\ell$-dimensional recovery flats `rmRecoveryFlat`, direction submodules
     `rmSmallestSubmodule`, and size-$2^\ell$ recovery sets `rmSmallestRecoverySet`, proving
     `ncard`-based intersection lemmas (`ncard_coordOneFlat_inter_rmRecoveryFlat_eq_one`,
     `ncard_coordOneFlat_inter_rmRecoveryFlat_eq_zero_of_card_eq_ne`,
     `ncard_coordOneFlat_inter_rmRecoveryFlat_eq_zero_of_lt_card`) and unconditional existence
     `rmRecoverySet_exists` (Theorem 4).
   - Establishes minimality (`rmSmallestRecoverySet_isMinimalRecoverySet`), the $\ell < r$ uniqueness
     and $2^{r+1} - 2^\ell$ lower-bound dichotomy (`recoverySet_card_bounds_lt_order`), the repaired
     $\ell = r$ bound $2^r \le |R|$ (`recoverySet_card_ge_two_pow_of_order_eq`) with its
     $\mathrm{RM}(1, 3)$ counterexample (`erratum_thm_RecoverySetSize_rmOneThree_ne`, Note 1), and
     the quotient-coset Reed decoding partition (`reedDecoding_partition`, Theorem 3).
   - Proves the subspace bijection `otherSecondSmallestRecoveryEquivSubspace`, Gaussian binomial
     enumeration & $1$-design inclusion counts (`recoverySetCount_ne_smallest`,
     `recoverySetCount_of_order_lt`, `recoverySetCount_of_order_eq`, Theorem 6 and repaired
     Remark 2 with Note 2 witness `erratum_thm_RecoverySetCount_rmOneTwo_ne`), full
     $\mathrm{RM}(2, 4)$ verification for $a_1$ (`rmTwoFour_ex_RM24`, Example 3), the dual-codeword
     correspondence (`disjointRecoverySumEquivDual`, `minimalDisjointRecoveryToDual_injective`,
     `rmOneThree_minimalDisjointRecovery_not_surjective`, Remark 3), and constrained minimum-weight
     counts (`natCard_minWeight_dualReedMullerCode_constrained`, repaired
     `natCard_minWeight_reedMullerCode_constrained` with Note 3 witness
     `erratum_constrained_minweight_primal_rmTwoThree_ne`, Corollary 1).
5. **Service Rate Region Analysis (`ServiceRate.lean`)**:
   - Proves `axisIntercept_rmGenMatrix_eq_coordMaxDemand`, defines the maximal achievable simplex
     $\mathcal{A}$ (`maximalAchievableSimplex_subset_serviceRateRegion`), simplifies the Gaussian
     binomial ratio (`qBinom_step_ratio`), and proves the exact formula $\lambda_j^{\max} =
     1 + \binom{m-\ell}{r-\ell+1}_2 / \binom{m-\ell-1}{r-\ell}_2 = 1 + (2^m - 2^\ell) /
     (2^{r+1} - 2^\ell)$ (`coordMaxDemand_rmGenMatrix_eq`, Theorem 7).
   - Establishes order invariance, monotonicity (strict for $r + 1 < m$), global demand range
     $[1 + 2^{m-r-1}, 2^{m-r}]$, coincidence $\mathcal{A} = \mathcal{S}$ on $\mathrm{RM}(1, 2)$
     (Figure 4), tight same-order sum bounds (`sum_sameOrder_le_and_tight`, Theorem 8),
     bounded-order sum bounds (`sum_order_le_of_mem_serviceRateRegion`, Theorem 9), the enclosing
     simplex $\Omega$ with $\mathcal{A} \subseteq \mathcal{S} \subseteq \Omega$ and strict
     factor-$2$ ratio bound (`enclosingSimplex_ratio_lt_two`, Corollary 2), and a strictly positive
     $\mathrm{RM}(2, 4)$ interior witness (`rmTwoFour_serviceRate_witness`).

## Source-to-Lean Correspondence

| Paper Item (`RM-TIT.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. II, Capacity constraint, Lemma 1, Proposition 1 | `ProblemStatement.lean` | `serviceRateRegion_isPolytopeProperties`, `serviceRateRegion_allRecovery_equiv`, `mem_serviceRateRegion_iff_isFracMatching` |
| Sec. II, Proposition 2 & Duality bound | `ProblemStatement.lean` | `serviceRateRegion_sum_le_matchingNumber`, `sum_subset_le_inducedVertexCoverNumber_le_matchingNumber`, `erratum_prop_sum_bound_matchingNumber_ne_inducedVertexCoverNumber`, `erratum_prop_sum_bound_nonempty_ne` |
| Sec. III, Definition 1, $\mathbf{G}_{\mathrm{RM}(1,2)}$, Example 1 | `Ordering.lean`, `ProblemStatement.lean` | `rmDim_one_two`, `rmGenMatrix_one_two`, `rmOneTwo_isMinimalRecoverySet_iff`, `rmOneTwo_matchingNumber_eq_two`, `rmOneTwo_mem_serviceRateRegion_iff` |
| Sec. III, $\mathbf{G}_{\mathrm{RM}(2,4)}$, Table 1, parameters & dual | `Ordering.lean`, `ReedMullerProperties.lean` | `rmGenMatrix`, `rmPointEquiv`, `rmGenMatrix_two_four`, `reedMullerCode_params_and_dual`, `rmTwoFour_flat_example_codeword_mem` |
| Sec. III, Theorem 1, Theorem 2, Lemma 2, Example 2 | `ReedMullerProperties.lean` | `reedMullerCode_minWeight_iff_flat`, `reedMullerCode_eq_span_minWeight_flats`, `flatIndicator_affineSubspace_inter`, `rmTwoFour_flat_intersection_example` |
| Sec. III–IV, Reed decoding examples, recovery-set equations, object-order range | `Ordering.lean`, `ReedMullerProperties.lean` | `rmRowSubset`, `rmObjectOrder`, `rmTwoFour_recoverySets_a12`, `rmTwoFour_firstTwelve_isRecoverySet_not_minimal` |
| Sec. IV, Theorem 3 (Reed's decoding algorithm) | `RecoverySets.lean` | `rmRecoveryCosetFlat`, `rmRecoveryCoset`, `rmRecoveryCoset_isMinimalRecoverySet`, `reedDecoding_partition`, `rmTwoFour_reedDecoding_ten` |
| Sec. IV, Theorem 4 & supporting flat-intersection lemmas | `RecoverySets.lean` | `rmRecoveryFlat`, `rmSmallestRecoverySet`, `ncard_coordOneFlat_inter_rmRecoveryFlat_eq_one`, `ncard_coordOneFlat_inter_rmRecoveryFlat_eq_zero_of_card_eq_ne`, `ncard_coordOneFlat_inter_rmRecoveryFlat_eq_zero_of_lt_card`, `rmRecoverySet_exists` |
| Sec. IV, Theorem 5 (size bounds & uniqueness) | `RecoverySets.lean` | `rmSmallestRecoverySet_isMinimalRecoverySet`, `recoverySet_card_bounds_lt_order`, `recoverySet_card_ge_two_pow_of_order_eq`, `erratum_thm_RecoverySetSize_rmOneThree_ne` |
| Sec. IV, Theorem 6, Remark 1, Remark 2 | `RecoveryEnumeration.lean` | `otherSecondSmallestRecoveryEquivSubspace`, `recoverySetCount_ne_smallest`, `recoverySetCount_of_order_lt`, `restate_recoverySet_lt_order`, `recoverySetCount_of_order_eq`, `restate_recoverySet_eq_order_repaired`, `erratum_thm_RecoverySetCount_rmOneTwo_ne` |
| Sec. IV, Example 3, Remark 3, Corollary 1 | `RecoveryEnumeration.lean` | `rmTwoFour_ex_RM24`, `disjointRecoverySumEquivDual`, `minimalDisjointRecoveryToDual_injective`, `rmOneThree_minimalDisjointRecovery_not_surjective`, `natCard_minWeight_dualReedMullerCode_constrained`, `natCard_minWeight_reedMullerCode_constrained`, `rmTwoFour_constrained_minweight_counts`, `erratum_constrained_minweight_primal_rmTwoThree_ne` |
| Sec. V, axis intercepts, $\mathcal{A}$, Theorem 7 | `ServiceRate.lean` | `axisIntercept_rmGenMatrix_eq_coordMaxDemand`, `maximalAchievableSimplex`, `maximalAchievableSimplex_subset_serviceRateRegion`, `qBinom_step_ratio`, `coordMaxDemand_rmGenMatrix_eq` |
| Sec. V, increasing-rate remark, Figure 4 | `ServiceRate.lean` | `coordMaxDemand_rmGenMatrix_eq_of_order_eq`, `coordMaxDemand_rmGenMatrix_mono`, `coordMaxDemand_rmGenMatrix_strictMono`, `coordMaxDemand_rmGenMatrix_bounds`, `rmOneTwo_maximalAchievableSimplex_eq_serviceRateRegion` |
| Sec. V, Theorem 8, Theorem 9, Corollary 2 | `ServiceRate.lean` | `sum_sameOrder_le_and_tight`, `sum_order_le_of_mem_serviceRateRegion`, `enclosingSimplex`, `serviceRateRegion_subset_enclosingSimplex`, `enclosingSimplex_ratio_lt_two`, `rmTwoFour_serviceRate_witness` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/InformationTheory/Coding/ReedMuller/MinimumWeight.lean` | 1,453 |
| `PaperLib/InformationTheory/Coding/ServiceRate/HypergraphLP.lean` | 542 |
| `PaperLib/InformationTheory/Coding/ServiceRate/Region.lean` | 1,070 |
| `Papers/arxiv-2501.13105/Ordering.lean` | 901 |
| `Papers/arxiv-2501.13105/ProblemStatement.lean` | 766 |
| `Papers/arxiv-2501.13105/ReedMullerProperties.lean` | 804 |
| `Papers/arxiv-2501.13105/RecoverySets.lean` | 999 |
| `Papers/arxiv-2501.13105/RecoveryEnumeration.lean` | 1,374 |
| `Papers/arxiv-2501.13105/ServiceRate.lean` | 1,214 |
| `Papers/arxiv-2501.13105.lean` | 174 |
| **Total (`Papers/arxiv-2501.13105*`)** | **6,232** |
| **Total including new/extended Layer 3 `PaperLib` modules** | **9,297** |
