# Computational Complexity of Finding Subgroups of a Given Order (`arXiv:2503.11238v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. Lakshmanan, *Computational Complexity of Finding Subgroups of a Given
Order* (`arXiv:2503.11238v2`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

> **Scope note (Refuted Proposition 4.1):** All sound definitions, algorithms, lemmas, theorems,
> and corollaries of Sections 1--4 (including adjusted formulations for Lemma 3.2 and Section 3.4
> equation (232)) are formally proved. However, **Proposition 4.1** (`recnew.tex`, lines 264--270),
> which asserts an $\Omega(n^2)$ worst-case Cayley-table query/inspection lower bound for
> determining or constructing a subgroup of a finite group of order $n$, is **formally refuted** in
> the deterministic Cayley-table query model by
> `Papers.arxiv_2503_11238.refutation_prop_4_1_subquadratic_subgroup_query_complexity` (showing
> $n(\lfloor \log_2 n \rfloor + 1) = O(n \log n) = o(n^2)$ queries suffice to reconstruct the
> entire Cayley table and decide/construct a subgroup of any order $m$ for every finite group,
> abelian or non-abelian). See `## Formalization Notes`.

## Formalization Notes

The notes below record statement discrepancies identified during the Lean 4 formalization of
K. Lakshmanan, *Computational Complexity of Finding Subgroups of a Given Order*
(`arXiv:2503.11238v2`), together with their formal counterexamples, refutations, and repaired
statements verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 3.3, Lemma 3.2 (`recnew.tex:200-214`)

- **Source location (`arXiv:2503.11238v2`)**: Section 3.3, Lemma 3.2,
  `recnew.tex:200-214`.
- **Source statement and proof step**: For $G_m = \bigoplus_{p \mid m} G_p$, Lemma 3.2 states that
  if $a_1, \dots, a_i$ are the elements retained by Algorithm 1, then
  $\langle a_1, \dots, a_i \rangle = G_m$. The first paragraph of the proof (lines 208--211) argues:
  *"By Lemma 3.1, only elements whose order shares a prime divisor with $m$ are retained. Hence
  each selected element lies in $G_m$, so $\langle a_1, \dots, a_i \rangle \subseteq G_m$."*
- **Note**: Algorithm 1 (Line 9) retains an element $a \in U \setminus \{e\}$
  whenever $\gcd(|a|, m) > 1$ (and $m \nmid |a|$), i.e., whenever $|a|$ has **at least one** prime
  divisor dividing $m$. By contrast, an element $a \in G$ lies in $G_m = \bigoplus_{p \mid m} G_p$
  if and only if **every** prime divisor of $|a|$ divides $m$. When $G$ contains an element $a$ of
  mixed order divisible by both a prime $p \mid m$ and a prime $q \nmid m$, $a$ is retained in $S$
  even though $a \notin G_m$, so $\langle S \rangle$ strictly contains $G_m$.
- **Lean counterexamples**:
  1. `Papers.arxiv_2503_11238.counterexample_lemma_3_2_prunedGeneratorsWith`
     (`Papers/arxiv_2503_11238/Pruning.lean`) proves on
     $G = \mathrm{Multiplicative}(\mathrm{ZMod}\;2 \times \mathrm{ZMod}\;6)$ ($n = 12, m = 4 \mid
     12$, where no element has order divisible by $4$) that for **every** valid non-identity
     selection rule `(pick, hpick)`, the pruned generator set
     $S = \mathrm{prunedGeneratorsWith}\;\mathrm{pick}\;\mathrm{hpick}\;4$ satisfies
     $\langle S \rangle = \top \neq G_4$.
  2. `Papers.arxiv_2503_11238.counterexample_lemma_3_2_findSubgroup_earlyExit`
     (`Papers/arxiv_2503_11238/Algorithm.lean`) exhibits a valid selection rule for literal
     Algorithm 1 (including early exit at Line 13) on the same group and divisor where Algorithm 1
     returns a subgroup of order $4$ at early exit while its final retained generator set $S$
     contains the order-$6$ element $a = \mathrm{ofAdd}(0, 1) \notin G_4$ and generates
     $\langle S \rangle = \top \neq G_4$.
  3. `Papers.arxiv_2503_11238.counterexample_lemma_3_2_retained_not_le_mPrimarySubgroup`
     (`Papers/arxiv_2503_11238/Pruning.lean`) proves the pointwise obstruction $a \notin G_4$ and
     $\langle S \rangle \neq G_4$ for every generator set $S$ containing $a$.
- **Amended statements** (all downstream claims in Sections 3.4--3.5 hold):
  1. `Papers.arxiv_2503_11238.mPrimarySubgroup_le_closure_of_pruningInvariant`,
     `Papers.arxiv_2503_11238.mPrimarySubgroup_le_closure_prunedGeneratorsWith`, and
     `Papers.arxiv_2503_11238.mPrimarySubgroup_le_closure_prunedGenerators` prove the
     unconditional containment $G_m \le \langle S \rangle$, which is the direction used in
     Sections 3.4--3.5 to deduce $m \mid |G_m| \mid |\langle S \rangle|$ and Theorem 3.3.
  2. `Papers.arxiv_2503_11238.closure_mPrimaryProjection_eq_mPrimarySubgroup` proves exact
     equality $\langle \pi_m(S) \rangle = G_m$ when each retained generator $a \in S$ is projected
     to its $m$-primary component $\pi_m(a) \in \langle a \rangle$.
  3. `Papers.arxiv_2503_11238.closure_eq_mPrimarySubgroup_of_pruningInvariant` proves exact
     equality $\langle S \rangle = G_m$ under the explicit condition that all prime divisors of
     $|a|$ divide $m$ for each $a \in S$.

---

### 2. Section 3.4, Equations (232)--(238) (`recnew.tex:226-238`)

- **Source location (`arXiv:2503.11238v2`)**: Section 3.4,
  `recnew.tex:226-238`.
- **Source statement**: For $G_m \cong \bigoplus_{j=1}^r \mathbb{Z}_{k_j}$ with cyclic generators
  $a_j$ of order $k_j$ and divisors $m_j \mid k_j$ satisfying
  $\prod_{j=1}^r \frac{k_j}{m_j} = \frac{|G_m|}{m}$, the text states that the subgroup
  $H = \langle a_1^{m_1}, \dots, a_r^{m_r} \rangle$ has order $m$.
- **Note**: By Proposition 1.1, for $m_j \mid k_j$ the
  element $a_j^{m_j}$ has order $|a_j^{m_j}| = k_j / m_j$, so the direct-sum subgroup
  $H = \langle a_1^{m_1}, \dots, a_r^{m_r} \rangle$ has order $\prod_{j=1}^r (k_j / m_j)$. Under
  the printed condition $\prod_{j=1}^r (k_j / m_j) = |G_m| / m$, the order of $H$ is $|G_m| / m$
  rather than $m$; for $|H| = m$, the exponents $m_j \mid k_j$ must satisfy
  $\prod_{j=1}^r (k_j / m_j) = m$ (equivalently $\prod_{j=1}^r m_j = |G_m| / m$).
- **Lean counterexample**:
  `Papers.arxiv_2503_11238.counterexample_sec3_4_quotient_product`
  (`Papers/arxiv_2503_11238/Algorithm.lean`) shows on $A = \mathrm{Multiplicative}(\mathrm{ZMod}\;8)$
  ($r = 1, k_0 = 8$) with divisor $m = 2 \mid 8$ that choosing $m_0 = 2 \mid 8$ so that
  $k_0 / m_0 = |A| / m = 4$ yields $|\langle a_0^{m_0} \rangle| = 4 \neq 2 = m$, whereas choosing
  $m_0 = 4 \mid 8$ so that $k_0 / m_0 = m = 2$ (and $m_0 = |A| / m = 4$) yields
  $|\langle a_0^{m_0} \rangle| = 2 = m$.
- **Amended statements**:
  `Papers.arxiv_2503_11238.card_cyclicPowerSubgroup`,
  `Papers.arxiv_2503_11238.computeExponents_spec`,
  `Papers.arxiv_2503_11238.card_cyclicPowerSubgroup_computeExponents`,
  `Papers.arxiv_2503_11238.exists_divisors_card_cyclicPowerSubgroup_eq`, and
  `Papers.arxiv_2503_11238.exists_invariantFactorBasis_and_divisors_card_eq`
  (`Papers/arxiv_2503_11238/Algorithm.lean`) prove that
  $|\langle a_1^{m_1}, \dots, a_r^{m_r} \rangle| = \prod_{j=1}^r (k_j / m_j)$ and that for every
  divisor $m \mid |A|$ the computable greedy-gcd divisors `computeExponents k m` satisfy
  $m_j \mid k_j$, $\prod_{j=1}^r (k_j / m_j) = m$, $\prod_{j=1}^r m_j = |A| / m$, and
  $|\langle a_1^{m_1}, \dots, a_r^{m_r} \rangle| = m$.

---

### 3. Section 4, Proposition 4.1 (`recnew.tex:264-270`) — Formally Refuted

- **Source location (`arXiv:2503.11238v2`)**: Section 4, Proposition 4.1,
  `recnew.tex:264-270`.
- **Source statement and proof**: *"Let $G$ be a finite group of order $n$ given by its Cayley
  table. Any algorithm that determines or constructs a subgroup of $G$ must take $\Omega(n^2)$ time
  in the worst case, since the input size is $\Theta(n^2)$."* The proof asserts: *"The Cayley table
  contains $n^2$ entries. Any algorithm must inspect at least a constant fraction of the input to
  ensure correctness in the worst case. Hence the running time is bounded below by $\Omega(n^2)$."*
- **Mathematical discrepancy (refutation)**: The proof's claim that any algorithm must inspect at
  least a constant fraction of the $n^2$ entries of a finite group's Cayley table is false in the
  standard Cayley-table query/random-access model, not merely for boundary divisors such as
  $m = n$ or $m = 1$, but for **all** finite groups $G$ (abelian or non-abelian) and **all** target
  orders $m$. Because every finite group of order $n$ admits a generating set of size at most
  $\lfloor \log_2 n \rfloor$ (by Lagrange's theorem, each generator outside the current generated
  subgroup at least doubles its order) and associativity determines all products $x \cdot y$ once
  the right-multiplication columns $(\cdot, g_i)$ of the generators are known, a fixed
  group-independent adaptive decision tree reconstructs the **entire** $n \times n$ Cayley table of
  any finite group in at most $n(\lfloor \log_2 n \rfloor + 1) = O(n \log n) = o(n^2)$ table
  queries (one row to identify the identity $e$, followed by at most $\lfloor \log_2 n \rfloor$
  generator columns), and therefore both decides existence of and constructs a subgroup of any
  prescribed order $m$ in strictly fewer than $c n^2$ queries for every $c > 0$ and sufficiently
  large $n$.
- **Lean formal refutation and standing-hypothesis non-vacuity**
  (`Papers/arxiv_2503_11238/QueryLowerBound.lean`, standard Lean axioms only):
  1. `Papers.arxiv_2503_11238.reconstructGroupTableTree`,
     `Papers.arxiv_2503_11238.reconstructGroupTableTree_cost_le`, and
     `Papers.arxiv_2503_11238.reconstructGroupTableTree_eval` construct a deterministic
     Cayley-table query tree `QueryComplexity.DTree (V × V) V (V × V → V)` costing at most
     $n(\lfloor \log_2 n \rfloor + 1)$ queries on *every* table $T : V \times V \to V$ and
     reconstructing `cayleyTable V` identically for *every* `[Group V]`.
  2. `Papers.arxiv_2503_11238.refutation_prop_4_1_subquadratic_subgroup_query_complexity` proves
     that for every $c > 0$ there exists $N_0 \in \mathbb{N}$ such that for every finite nonempty
     carrier $V$ with $|V| \ge N_0$ and every $m \in \mathbb{N}$, a single group-independent tree
     `subgroupOfOrderTree V m` makes strictly fewer than $c |V|^2$ queries on every table,
     decides and constructs a subgroup of order $m$ for every `[Group V]`, and always outputs
     `some H` for every `[CommGroup V]` whenever $m \mid |V|$.
  3. `Papers.arxiv_2503_11238.nonvacuity_prop_4_1_standing_hypotheses` witnesses all standing
     hypotheses on non-abelian $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\;3)$ ($n = 6, m = 3$),
     non-cyclic abelian $\mathbb{Z}_2 \times \mathbb{Z}_6$ ($n = 12, m = 4$), and arbitrarily large
     finite abelian groups $\mathbb{Z}_2 \times \mathbb{Z}_{2k+2}$ with proper divisor $2k + 2$.
  4. `Papers.arxiv_2503_11238.counterexample_prop_4_1_promised_group_zero_queries` records the
     boundary $0$-query witness at $m = n$.
- **Contrasting boundary (unpromised multiplication tables)**:
  `Papers.arxiv_2503_11238.subset_queriedEntries_of_decides_mulClosed`,
  `Papers.arxiv_2503_11238.card_sq_le_cost_of_decides_mulClosed`,
  `Papers.arxiv_2503_11238.card_sq_le_cost_of_constructs_mulClosed`, and
  `Papers.arxiv_2503_11238.card_sq_le_cost_of_inspects_all_entries`
  (`Papers/arxiv_2503_11238/QueryLowerBound.lean`) prove that when the input table
  $T : V \times V \to V$ is *not* promised to be a group Cayley table, certifying or deciding
  closure of a proper subset $H \subsetneq V$ requires inspecting all $|H|^2$ entries of
  $H \times H$.
- **Downstream impact**: No numbered theorem, lemma, proposition, or corollary in `recnew.tex`
  depends on Proposition 4.1. The optimality remarks on line 272 and in Section 5 Conclusion
  (lines 282--286) rely on Proposition 4.1 and are not formalized as theorems.

## Source & Attribution

- **Title**: *Computational Complexity of Finding Subgroups of a Given Order*
- **Author(s)**: K. Lakshmanan
- **Copyright**: Copyright © 2026 K. Lakshmanan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11238 (`arXiv:2503.11238v2`); arXiv cs.CC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this formalization covers:

1. **Basic Group-Theoretic Results (Section 1.2)**:
   - Lagrange's index--order identity $|G| = |G : H| \cdot |H|$ (`card_eq_index_mul_card`) and
     subgroup order divisibility $|H| \mid |G|$ (`card_subgroup_dvd_card`).
   - Theorem 1.1 (`exists_subgroup_card_eq_of_dvd_order`): existence of a subgroup of order $m$ in
     any finite abelian group $G$ of order $k$ for every divisor $m \mid k$.
   - Proposition 1.1 (`orderOf_pow_of_dvd_orderOf`): for $a \in G$ of finite
     order $k > 0$ and any divisor $m \mid k$, $|a^m| = k / m$, together with the cyclic-subgroup
     cardinality corollary $|\langle a^{|a|/m} \rangle| = m$ (`card_zpowers_pow_div_of_dvd_orderOf`).
2. **Primary Decomposition and Coprime Cyclic Removal (Sections 3.1--3.2)**:
   - Theorem 3.1 (`primaryDecomposition`, `existsUnique_primaryComponent_prod`,
     `sylow_eq_primaryComponent`, `card_primaryComponent`): canonical decomposition
     $G \cong \bigoplus_{p \mid |G|} G_p$ of a finite abelian group into its Sylow $p$-subgroups
     (`CommGroup.primaryComponent G p`), with unique element decomposition into $p$-components.
   - Corollary 3.1 (`le_mPrimarySubgroup_of_card_eq`): every subgroup
     $H \le G$ of order $m$ is contained in $G_m = \bigoplus_{p \mid m} G_p$ (`mPrimarySubgroup G m`).
   - Lemma 3.1 (`card_zpowers_inf_eq_one_of_coprime`,
     `zpowers_inf_eq_bot_of_coprime`, `eq_one_of_mem_zpowers_of_mem_of_coprime`): if
     $\gcd(|a|, m) = 1$, no subgroup of $G$ of order $m$ contains any nontrivial element of
     $\langle a \rangle$.
3. **Algorithm 1 (`FindSubgroup`) and Correctness (Sections 2, 3.3--3.5)**:
   - Algorithm 1 parameterized by an arbitrary valid non-identity selection rule `(pick, hpick)`
     (`findSubgroupWith`, `findSubgroupWithAux`, `findSubgroup`, `findSubgroupAux`,
     `constructSubgroupLe`, `removeCyclic`, `updateGenerators`, `prunedGeneratorsWith`,
     `prunedGenerators`, `cayleyTable`, `card_cayleyTable_domain`).
   - Lemma 3.2: unconditional containment $G_m \le \langle S \rangle$
     (`mPrimarySubgroup_le_closure_of_pruningInvariant`,
     `mPrimarySubgroup_le_closure_prunedGeneratorsWith`,
     `mPrimarySubgroup_le_closure_prunedGenerators`), amended equalities
     $\langle \pi_m(S) \rangle = G_m$ (`closure_mPrimaryProjection_eq_mPrimarySubgroup`) and
     $\langle S \rangle = G_m$ when all prime factors of retained element orders divide $m$
     (`closure_eq_mPrimarySubgroup_of_pruningInvariant`), and counterexamples on
     $\mathbb{Z}_2 \times \mathbb{Z}_6$ ($n = 12, m = 4$) showing $\langle S \rangle = \top \neq
     G_4$ under every valid selection rule (`counterexample_lemma_3_2_prunedGeneratorsWith`,
     `counterexample_lemma_3_2_findSubgroup_earlyExit`,
     `counterexample_lemma_3_2_retained_not_le_mPrimarySubgroup`; see `## Formalization Notes`).
   - Section 3.4 (`exists_subgroup_card_eq_of_dvd`, `exists_subgroup_le_mPrimarySubgroup_card_eq`,
     `dvd_card_closure_of_pruningInvariant`, `computeExponents`, `computeExponents_spec`,
     `cyclicPowerSubgroup`, `card_cyclicPowerSubgroup`, `card_cyclicPowerSubgroup_computeExponents`,
     `exists_divisors_card_cyclicPowerSubgroup_eq`,
     `exists_invariantFactorBasis_and_divisors_card_eq`,
     `exists_cyclicBasis_and_divisors_card_eq`, `counterexample_sec3_4_quotient_product`):
     existence of $H \le G_m \le \langle S \rangle$ of order $m$ and the invariant-factor
     direct-sum power construction $H = \langle a_1^{m_1}, \dots, a_r^{m_r} \rangle$ of order
     $\prod_{j=1}^r (k_j / m_j) = m$ via `CommGroup.invariantFactors` and computable greedy-gcd
     exponents, together with the counterexample to the printed equation (232).
   - Theorem 3.3 (`findSubgroupWith_card_eq`, `findSubgroup_card_eq`, `findSubgroupWithAux_card_eq`,
     `nonvacuity_findSubgroup_zmod2_prod_zmod6`): termination and correctness of Algorithm 1 for
     every finite abelian group $G$, every divisor $m \mid |G|$, and every valid selection rule.
4. **Complexity Analysis in the Cayley Table Model (Section 4)**:
   - $O(n^2)$ running-time upper bounds for `findSubgroupWith` and `findSubgroup` under every
     valid selection rule (`orderOf_le_card`, `findSubgroupStepsWith_le_card_sub_one`,
     `cyclicMultiplicationsWith_le_card_sq`, `subgroupGenerationWorkWith_le_card_sq`,
     `euclidSteps_le_two_mul_log2_add_one`, `computeExponentsGcdSteps_le_of_mulEquiv`,
     `finalExponentGcdStepsWith_le_card_mul_log2`, `totalAlgorithmWorkWith_le_four_mul_card_sq`,
     `totalAlgorithmWork_le_two_mul_card_sq`).
   - Proposition 4.1 (`QueryLowerBound.lean`): formally refuted in the deterministic Cayley-table
     query model (`reconstructGroupTableTree`, `subgroupOfOrderTree`,
     `refutation_prop_4_1_subquadratic_subgroup_query_complexity`,
     `nonvacuity_prop_4_1_standing_hypotheses`,
     `counterexample_prop_4_1_promised_group_zero_queries`), together with contrasting $|H|^2$
     lower bounds for unpromised multiplication-table verification
     (`subset_queriedEntries_of_decides_mulClosed`, `card_sq_le_cost_of_decides_mulClosed`,
     `card_sq_le_cost_of_constructs_mulClosed`, `card_sq_le_cost_of_inspects_all_entries`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2503.11238v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1.2 (Basic Results: Lagrange, Theorem 1.1, Proposition 1.1) | `Papers/arxiv_2503_11238/PrimaryDecomposition.lean` | `card_eq_index_mul_card`, `card_subgroup_dvd_card`, `exists_subgroup_card_eq_of_dvd_order`, `orderOf_pow_of_dvd_orderOf`, `orderOf_pow_div_of_dvd_orderOf`, `card_zpowers_pow_div_of_dvd_orderOf` |
| Section 3.1 (Theorem 3.1 Primary Decomposition, Corollary 3.1) | `Papers/arxiv_2503_11238/PrimaryDecomposition.lean` | `card_primaryComponent`, `sylow_eq_primaryComponent`, `primaryDecomposition`, `existsUnique_primaryComponent_prod`, `mPrimarySubgroup`, `mem_mPrimarySubgroup_iff`, `le_mPrimarySubgroup_of_card_eq`, `card_mPrimarySubgroup`, `dvd_card_mPrimarySubgroup`, `mPrimaryProjection` |
| Section 3.2 (Lemma 3.1) | `Papers/arxiv_2503_11238/PrimaryDecomposition.lean` | `card_zpowers_inf_eq_one_of_coprime`, `zpowers_inf_eq_bot_of_coprime`, `eq_one_of_mem_zpowers_of_mem_of_coprime` |
| Section 2 & Section 3.3 (Pruning steps & Lemma 3.2) | `Papers/arxiv_2503_11238/Pruning.lean` | `removeCyclic`, `updateGenerators`, `PruningInvariant`, `prunedGeneratorsWith`, `prunedGenerators`, `mPrimarySubgroup_le_closure_of_pruningInvariant`, `mPrimarySubgroup_le_closure_prunedGeneratorsWith`, `closure_eq_mPrimarySubgroup_of_pruningInvariant`, `closure_mPrimaryProjection_eq_mPrimarySubgroup`, `counterexample_lemma_3_2_prunedGeneratorsWith`, `counterexample_lemma_3_2_retained_not_le_mPrimarySubgroup` |
| Section 3.4 (Theorem 3.2 & cyclic direct-sum power construction) | `Papers/arxiv_2503_11238/PrimaryDecomposition.lean`, `Papers/arxiv_2503_11238/Algorithm.lean` | `exists_subgroup_card_eq_of_dvd`, `exists_subgroup_le_mPrimarySubgroup_card_eq`, `dvd_card_closure_of_pruningInvariant`, `computeExponents`, `computeExponents_spec`, `cyclicPowerSubgroup`, `card_cyclicPowerSubgroup`, `exists_invariantFactorBasis_and_divisors_card_eq`, `exists_cyclicBasis_and_divisors_card_eq`, `counterexample_sec3_4_quotient_product` |
| Section 2 & Section 3.5 (Algorithm 1 `FindSubgroup` & Theorem 3.3) | `Papers/arxiv_2503_11238/Algorithm.lean` | `cayleyTable`, `card_cayleyTable_domain`, `constructSubgroupLe`, `findSubgroupWithAux`, `findSubgroupWith`, `findSubgroup`, `findSubgroupWith_card_eq`, `findSubgroup_card_eq`, `counterexample_lemma_3_2_findSubgroup_earlyExit`, `nonvacuity_findSubgroup_zmod2_prod_zmod6` |
| Section 4, lines 250--262 ($O(n^2)$ & $O(n \log n)$ Upper Bounds) | `Papers/arxiv_2503_11238/Complexity.lean` | `orderOf_le_card`, `findSubgroupStepsWith_le_card_sub_one`, `cyclicMultiplicationsWith_le_card_sq`, `subgroupGenerationWorkWith_le_card_sq`, `euclidSteps_le_two_mul_log2_add_one`, `computeExponentsGcdSteps_le_of_mulEquiv`, `finalExponentGcdStepsWith_le_card_mul_log2`, `totalAlgorithmWorkWith_le_four_mul_card_sq`, `totalAlgorithmWork_le_two_mul_card_sq` |
| Section 4, lines 264--270 (Proposition 4.1 — **Refuted** in Cayley-table query model) | `Papers/arxiv_2503_11238/QueryLowerBound.lean` | `reconstructGroupTableTree`, `reconstructGroupTableTree_cost_le`, `reconstructGroupTableTree_eval`, `subgroupOfOrderTree`, `refutation_prop_4_1_subquadratic_subgroup_query_complexity`, `nonvacuity_prop_4_1_standing_hypotheses`, `counterexample_prop_4_1_promised_group_zero_queries`, `card_sq_le_cost_of_decides_mulClosed`, `card_sq_le_cost_of_constructs_mulClosed` |
