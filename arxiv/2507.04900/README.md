# Combinatorial Results for Zero-Divisors Regarding Right Zero Elements of Order-Preserving Transformations (`arXiv:2507.04900`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Emrah Korkmaz and Hayrullah Ayık, *"Combinatorial results for zero-divisors regarding right zero elements of order-preserving transformations"* (`arXiv:2507.04900`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two boundary discrepancies identified when formalizing Emrah Korkmaz and
Hayrullah Ayık, *"Combinatorial results for zero-divisors regarding right zero elements of
order-preserving transformations"* (`arXiv:2507.04900v2`, `Combinatorial_results_for_zero-divisors_rev.tex`), together with compiling counterexamples and sharp amended statements in `Papers/arxiv-2507.04900/`.

### 1. Semigroup vs. Monoid / Singular-Subsemigroup Generation of $\mathcal{IO}_n$ (Section 3, Theorem 3.1)

- **Source statement**: Section 1 defines $\langle A \rangle$ as the smallest subsemigroup
  containing $A$ (nonempty products) and $\mathrm{rank}(S)$ as the minimum cardinality of a
  semigroup generating set, and defines $\mathcal{IO}_n$ as the subsemigroup of
  $\mathcal{O}_n$ consisting of all transformations whose images are convex subsets (intervals) of
  $X_n$ (which includes the identity transformation $1_n$). Theorem 3.1 (citing
  Fernandes and Paulista, *Asian-Eur. J. Math.* **16** (2023), 2350069, Theorem 3.5) states that
  for $n \ge 3$, $\{\gamma_1, \ldots, \gamma_{n-2}, \beta_{n-1}\}$ is a minimal generating set of
  $\mathcal{IO}_n$, and so $\mathrm{rank}(\mathcal{IO}_n) = n - 1$.
- **Note**: Every element of $\{\gamma_1, \ldots, \gamma_{n-2}, \beta_{n-1}\}$ has image
  cardinality $n - 1 < n$, and image cardinality is non-increasing under multiplication, so no
  nonempty product of these $n - 1$ transformations equals $1_n \in \mathcal{IO}_n$. Hence
  $\{\gamma_1, \ldots, \gamma_{n-2}, \beta_{n-1}\}$ is not a semigroup generating set of
  $\mathcal{IO}_n$, and the semigroup rank of $\mathcal{IO}_n$ is $n$ (attained by inserting
  $1_n$). In Fernandes and Paulista (2023), the $(n - 1)$-element set generates $\mathcal{IO}_n$ as
  a *monoid* (allowing the empty product $1_n$), or equivalently generates the singular subsemigroup
  $\mathcal{IO}_n \setminus \{1_n\}$ as a *semigroup*. Note that Theorem 3.3 in
  `arXiv:2507.04900` applies Theorem 3.1 only to $D_{n-1}(\mathcal{IO}_n) \subseteq
  \mathcal{IO}_n \setminus \{1_n\}$, so all downstream results in the paper remain unaffected.
- **Formalization in `Papers/arxiv-2507.04900/IntervalOrderPreserving.lean`**:
  - Counterexamples: `not_isGeneratingSet_ioSemigroupGenSet` (for all $n \ge 3$,
    `ioSemigroupGenSet hn` does not generate `intervalOrderPreservingSubsemigroup n`),
    `not_isGeneratingSet_ioMinimalGenSet_three` (concrete $n = 3$ refutation), and
    `semigroupRank_intervalOrderPreservingSubsemigroup_three_eq_three` ($\mathrm{rank}(\mathcal{IO}_3) = 3 \ne 2$).
  - Adjusted formulations for $n \ge 3$:
    - Singular subsemigroup $\mathcal{IO}_n \setminus \{1_n\}$:
      `isMinimalGeneratingSet_ioSingularGenSet` and `semigroupRank_singularIntervalOrderPreserving`
      ($\mathrm{rank}(\mathcal{IO}_n \setminus \{1_n\}) = n - 1$).
    - Full subsemigroup $\mathcal{IO}_n$:
      `semigroupRank_intervalOrderPreservingSubsemigroup` ($\mathrm{rank}(\mathcal{IO}_n) = n$).
    - Monoid generation of $\mathcal{IO}_n$:
      `submonoidClosure_ioGenSet_eq_top` and `le_ncard_of_submonoidClosure_eq_top`.

### 2. Decomposability of $\rho$ at $n = 5$ vs. $n \ge 6$ (Section 3, post-Theorem-3.5 remark)

- **Source statement**: Immediately following Theorem 3.5 (stated for $n \ge 5$), the paper defines
  $$\rho = \left(\begin{matrix}
  1 & 2 & 3 & 4 & \cdots & n-2 & n-1 & n \\
  1 & 1 & 4 & 5 & \cdots & n-1 & n-1 & n-1
  \end{matrix}\right) \in D_{n-3}(\mathsf{Z}_1)$$
  and writes $\rho = \alpha \beta$ with
  $$\alpha = \left(\begin{matrix}
  1 & 2 & 3 & 4 & \cdots & n-2 & n-1 & n \\
  1 & 1 & 3 & 5 & \cdots & n-1 & n-1 & n-1
  \end{matrix}\right), \quad
  \beta = \left(\begin{matrix}
  1 & 2 & 3 & 4 & 5 & \cdots & n-1 & n \\
  1 & 1 & 4 & 4 & 5 & \cdots & n-1 & n-1
  \end{matrix}\right) \in D_{n-3}(\mathsf{Z}_1),$$
  concluding that $\rho$ is not undecomposable in $\mathsf{Z}_1$.
- **Note**: Undecomposability in a semigroup $S$ requires $s = ab$ with
  $a, b \in S \setminus \{s\}$ (Section 1). At $n = 5$, $\rho$ and $\beta = \rho_3$ both
  evaluate to $(1, 1, 4, 4, 4)$, so $\beta = \rho$ and the factorization $\rho = \alpha \beta$ is
  trivial; in fact, $\rho$ is undecomposable in $\mathsf{Z}_1$ when $n = 5$ (where $\mathsf{Z}_1$
  has rank $2n - 5 = 5$ and unique minimal generating set $H \cup M \cup \{\rho\}$). For every
  $n \ge 6$, $4\rho = 5 \ne 4 = 4\beta$ and $3\alpha = 3 \ne 4 = 3\rho$, so $\alpha, \beta \in
  \mathsf{Z}_1 \setminus \{\rho\}$ and $\rho$ is indeed decomposable.
- **Formalization in `Papers/arxiv-2507.04900/TwoSidedRanks.lean`**:
  - Counterexample at $n = 5$: `isUndecomposable_rhoWitnessTrans_five` proves that `rhoWitnessTrans`
    is undecomposable in `twoSidedZeroDivisorSubsemigroupFirst` when $n = 5$.
  - Amended statement for $n \ge 6$: `not_isUndecomposable_rhoWitnessTrans` proves that for all
    $n \ge 6$, `rhoWitnessTrans` is not undecomposable in `twoSidedZeroDivisorSubsemigroupFirst`.

## Source & Attribution

- **Title**: *Combinatorial results for zero-divisors regarding right zero elements of order-preserving transformations*
- **Author(s)**: Emrah Korkmaz, Hayrullah Ayık
- **Copyright**: Copyright © 2025 Emrah Korkmaz, Hayrullah Ayık (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.04900 (`arXiv:2507.04900`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes every definition, construction, small-$n$ rank calculation, and all 14 numbered results (Lemmas 2.1–2.3, Theorems 3.1–3.2, Corollary 3.1, Lemma 3.1, Theorem 3.3, Proposition 3.1, Lemma 3.2, Theorem 3.4, Corollary 3.2, Lemma 3.3, Theorem 3.5) of `arXiv:2507.04900`, including full self-contained proofs of the cited generating-set and rank theorems of Gomes–Howie (1992), Fernandes–Honyam–Quinteiro–Singha (2014), and Fernandes–Paulista (2023). Two boundary discrepancies in the source preprint are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv-2507.04900.lean`](Papers/arxiv_2507_04900/): Umbrella module re-exporting all submodules under `namespace Papers.arxiv_2507_04900`.
- [`Defs.lean`](Papers/arxiv_2507_04900/Defs.lean): Finite chain `Chain n` ($X_n = \{1, \ldots, n\}$), order-preserving transformation monoid `OrderPreservingChain n` ($\mathcal{O}_n$, built on `Semigroup.orderPreserving`), semigroup rank (`semigroupRank`), minimal generating sets (`IsMinimalGeneratingSet`), undecomposability (`IsUndecomposable`), constant right-zero transformations `constTrans k` ($\pi_k$), zero-divisor sets and subsemigroups ($\mathsf{L}_k, \mathsf{R}_k, \mathsf{Z}_k$), order-reversal dualities ($\alpha \mapsto \widehat{\alpha}$), convex-image subsemigroups ($\mathcal{IO}_n$, $\mathcal{IO}_n \setminus \{1_n\}$), restricted-range subsemigroups ($\mathcal{O}_n(Y)$), and stars-and-bars enumeration formulas.
- [`ZeroDivisors.lean`](Papers/arxiv_2507_04900/ZeroDivisors.lean): Structural characterizations, cardinalities, non-truncation bounds, and subsemigroup criteria for $\mathsf{L}_k$, $\mathsf{R}_k$, and $\mathsf{Z}_k$ (Section 2, Lemmas 2.1–2.3, and Section 3 opening equivalences).
- [`IntervalOrderPreserving.lean`](Papers/arxiv_2507_04900/IntervalOrderPreserving.lean): Ordered convex fiber partitions, generator families $E^+ = \{\xi_i\}$, $E^- = \{\zeta_i\}$, $\{\beta_i\}$, $\{\gamma_i\}$, $D_{n-1}(\mathsf{L}_1)$ and $D_{n-1}(\mathsf{L}_n)$, and counterexamples and adjusted formulations for Theorem 3.1 on $\mathcal{IO}_n$ and $\mathcal{IO}_n \setminus \{1_n\}$.
- [`RestrictedRangeHelpers.lean`](Papers/arxiv_2507_04900/RestrictedRangeHelpers.lean) & [`RestrictedRange.lean`](Papers/arxiv_2507_04900/RestrictedRange.lean): Combinatorial rank formula for $\mathcal{O}_n(Y)$ (Theorem 3.2) and minimal generating sets and ranks of $\mathsf{L}_1$ and $\mathsf{L}_n$ (Corollary 3.1).
- [`RightRanks.lean`](Papers/arxiv_2507_04900/RightRanks.lean): Gomes–Howie minimal generating set $G_n$ of $\mathcal{O}_n$, shift isomorphism $\mathsf{R}_1^* \simeq^* \mathcal{O}_{n-2}$ (Proposition 3.1), generating set $C \cup F$ of $\mathsf{R}_1$ (Lemma 3.2), and $\mathrm{rank}(\mathsf{R}_1) = \mathrm{rank}(\mathsf{R}_n) = 2n - 4$ (Theorem 3.4).
- [`LeftRanks.lean`](Papers/arxiv_2507_04900/LeftRanks.lean): Minimal generating set $\{\gamma_1, \beta_2\}$ at $n = 3$, $(2n - 4)$-element minimal generating set $B$ of $\mathsf{L}_2$ for $n \ge 4$ (Lemma 3.1), and $\mathrm{rank}(\mathsf{L}_k) = 2n - 4$ for all $n \ge 3$ and $2 \le k \le n - 1$ (Theorem 3.3).
- [`TwoSidedRanks.lean`](Papers/arxiv_2507_04900/TwoSidedRanks.lean): Small-chain ranks ($n = 3, 4$), shift isomorphism $\mathsf{Z}_1^* \simeq^* \mathsf{L}_{1, n-2}$ and Corollary 3.2, generating set $H \cup K \cup M$ (Lemma 3.3), $\mathrm{rank}(\mathsf{Z}_1) = \mathrm{rank}(\mathsf{Z}_n) = 2n - 5$ via $H \cup M \cup \{\rho\}$ (Theorem 3.5), and decomposability analysis of $\rho$.

## Statement Correspondence

| Source Reference | Mathematical Statement | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 2 (opening) | $\lvert \mathcal{O}_n \rvert = \binom{2n - 1}{n - 1}$ ($n \ge 1$) | `card_orderPreservingChain`, `ncard_univ_orderPreservingChain` (`Defs.lean`) |
| Section 2, Lemma 2.1 | Structure and cardinalities of $\mathsf{L}_1, \mathsf{L}_n$, and $\mathsf{L}_k$ ($2 \le k \le n - 1$) | `leftZeroDivisorSet_first`, `ncard_leftZeroDivisorSet_first`, `leftZeroDivisorSet_last`, `ncard_leftZeroDivisorSet_last`, `leftZeroDivisorSet_interior_eq_union`, `ncard_leftZeroDivisorSet_interior` (`ZeroDivisors.lean`) |
| Section 2, Lemma 2.2 | $\mathsf{R}_k = \{\alpha \in \mathcal{O}_n : k \in \mathrm{Im}(\alpha),\, k\alpha^{-1} \ne \{k\}\}$ and cardinalities of $\mathsf{R}_1, \mathsf{R}_n, \mathsf{R}_k$ | `rightZeroDivisorSet_eq_setOf`, `ncard_rightZeroDivisorSet_first`, `ncard_rightZeroDivisorSet_last`, `ncard_rightZeroDivisorSet_interior` (`ZeroDivisors.lean`) |
| Section 2, Lemma 2.3 | Small-$n$ identities and cardinalities of $\mathsf{Z}_1, \mathsf{Z}_n$, and $\mathsf{Z}_k$ ($2 \le k \le n - 1$) | `twoSidedZeroDivisorSet_first_two`, `twoSidedZeroDivisorSet_last_two`, `twoSidedZeroDivisorSet_second_three`, `ncard_twoSidedZeroDivisorSet_first`, `ncard_twoSidedZeroDivisorSet_last`, `ncard_twoSidedZeroDivisorSet_interior` (`ZeroDivisors.lean`) |
| Section 3 (opening) | $\mathsf{R}_k, \mathsf{Z}_k$ are subsemigroups iff $k \in \{1, n\}$; $\mathsf{L}_k = \mathsf{L}_2$ ($2 \le k \le n - 1$) | `mulClosed_rightZeroDivisorSet_iff`, `mulClosed_twoSidedZeroDivisorSet_iff`, `leftZeroDivisorSubsemigroup_interior_eq_second` (`ZeroDivisors.lean`) |
| Section 3, Theorem 3.1 | Minimal generating set and rank of $\mathcal{IO}_n \setminus \{1_n\}$ (rank $n - 1$) and $\mathcal{IO}_n$ (semigroup rank $n$, monoid rank $n - 1$); see `## Formalization Notes` | `not_isGeneratingSet_ioSemigroupGenSet`, `isMinimalGeneratingSet_ioSingularGenSet`, `semigroupRank_singularIntervalOrderPreserving`, `semigroupRank_intervalOrderPreservingSubsemigroup`, `submonoidClosure_ioGenSet_eq_top` (`IntervalOrderPreserving.lean`) |
| Section 3, Theorem 3.2 | $\mathrm{rank}(\mathcal{O}_n(Y)) = \binom{n - 1}{\lvert Y \rvert - 1} + \lvert Y^\sharp \rvert$ ($1 < \lvert Y \rvert < n$) | `semigroupRank_restrictedRangeSubsemigroup` (`RestrictedRange.lean`) |
| Section 3, Corollary 3.1 | $\mathrm{rank}(\mathsf{L}_1) = \mathrm{rank}(\mathsf{L}_n) = 2n - 3$ ($n \ge 3$) and minimal generating sets | `semigroupRank_leftZeroDivisorSubsemigroup_first`, `semigroupRank_leftZeroDivisorSubsemigroup_last`, `isMinimalGeneratingSet_leftZeroDivisorFirstGenSet`, `isMinimalGeneratingSet_leftZeroDivisorLastGenSet` (`RestrictedRange.lean`) |
| Section 3, Lemma 3.1 | $B = \{\gamma_1, \beta_2, \ldots, \beta_{n-1}, \xi_3, \ldots, \xi_{n-1}\}$ generates $\mathsf{L}_2$ ($n \ge 4$) | `isGeneratingSet_leftZeroDivisorSecondGenSet`, `ncard_leftZeroDivisorSecondGenSet` (`LeftRanks.lean`) |
| Section 3, Theorem 3.3 | $\mathrm{rank}(\mathsf{L}_2) = \mathrm{rank}(\mathsf{L}_k) = 2n - 4$ ($n \ge 3$, $2 \le k \le n - 1$) | `semigroupRank_leftZeroDivisorSubsemigroup_second`, `semigroupRank_leftZeroDivisorSubsemigroup_interior`, `isMinimalGeneratingSet_leftZeroDivisorSecondGenSet` (`LeftRanks.lean`) |
| Section 3, Proposition 3.1 | $\mathcal{O}_{n-2} \simeq^* \mathsf{R}_1^*$ and $C \cup \{\lambda_2, \delta_3\lambda_n\}$ is a minimal generating set of $\mathsf{R}_1^*$ ($n \ge 4$) | `rOneStarMulEquiv`, `orderPreservingChainSubTwoEquivROneStar`, `isMinimalGeneratingSet_rOneStarSubtypeGenSet`, `semigroupRank_rOneStarSubsemigroup` (`RightRanks.lean`) |
| Section 3, Lemma 3.2 | $C \cup F$ is a generating set of $\mathsf{R}_1$ ($n \ge 4$) | `isGeneratingSet_cfSubtypeGenSet`, `closure_cGenSet_union_fGenSet` (`RightRanks.lean`) |
| Section 3, Theorem 3.4 | $\mathrm{rank}(\mathsf{R}_1) = \mathrm{rank}(\mathsf{R}_n) = 2n - 4$ ($n \ge 3$; plus $n = 2$ rank $1$) | `semigroupRank_rightZeroDivisorSubsemigroupFirst`, `semigroupRank_rightZeroDivisorSubsemigroupLast`, `isMinimalGeneratingSet_cfSubtypeGenSet` (`RightRanks.lean`) |
| Section 3, Corollary 3.2 | $\mathsf{Z}_1^* \simeq^* \mathsf{L}_{1, n-2}$ and $H \cup K$ is a minimal generating set of $\mathsf{Z}_1^*$ ($n \ge 5$) | `zOneStarMulEquiv`, `isMinimalGeneratingSet_hkSubtypeGenSet`, `semigroupRank_zOneStarSubsemigroup` (`TwoSidedRanks.lean`) |
| Section 3, Lemma 3.3 | $H \cup K \cup M$ is a generating set of $\mathsf{Z}_1$ ($n \ge 5$) | `isGeneratingSet_hkmSubtypeGenSet` (`TwoSidedRanks.lean`) |
| Section 3, Theorem 3.5 & remark | $\mathrm{rank}(\mathsf{Z}_1) = \mathrm{rank}(\mathsf{Z}_n) = 2n - 5$ ($n \ge 5$; plus $n = 3, 4$ ranks $1, 2$) and decomposability of $\rho$ | `semigroupRank_twoSidedZeroDivisorSubsemigroupFirst`, `semigroupRank_twoSidedZeroDivisorSubsemigroupLast`, `isMinimalGeneratingSet_hmRhoSubtypeGenSet`, `isUndecomposable_rhoWitnessTrans_five`, `not_isUndecomposable_rhoWitnessTrans` (`TwoSidedRanks.lean`) |

## Building

```bash
lake build
```
