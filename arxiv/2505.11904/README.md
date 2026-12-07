# $K^*$-Means: A Parameter-free Clustering Algorithm

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following four formalization notes document discrepancies between heuristic expressions or indexing in `main.tex` (`arXiv:2505.11904v1`) and the exact MDL objective in Equation (1):

1. **Approximate `maybe-split` threshold (`Section 3.2.1`, line 270; `Algorithm 2`, line 293; `Appendix C`, line 1367)**:
   - *Source*: Splitting cluster $A$ into nonempty disjoint subclusters $(A_1, A_2)$ changes the reduced MDL objective of Equation (1) from $k = |P|$ to $k + 1$ by
     $$\Delta_{\mathrm{split}} = dm + |X|\bigl(\log(k + 1) - \log k\bigr) - \frac{1}{2}\bigl(Q(A) - (Q(A_1) + Q(A_2))\bigr)$$
     (proved in `splitPart_mdlObjective_sub`). Section 3.2.1 approximates $\log(k + 1) - \log k \approx \frac{1}{k+1}$ and omits the model-cost term $+dm$, testing $Q(A) - (Q(A_1) + Q(A_2)) > \frac{2|X|}{k+1}$, while Algorithm 2 writes `costchange = Q(A₁) + Q(A₂) - Q(A) + |X|/(|μ|+1)` (omitting both $+dm$ and the factor of $1/2$ on the sum-of-squares difference). Because $\log(k + 1) - \log k > \frac{1}{k+1}$ and $dm \ge 0$, a split satisfying the approximate threshold can strictly increase `mdlObjective`, violating the assumption in Appendix C (line 1367) that every performed `maybe-split` strictly decreases the MDL cost.
   - *Formalization & Counterexample*: `IsMaybeSplitStep` requires the exact decrease `mdlObjective d m S x P' < mdlObjective d m S x P`. The counterexample `exists_heuristic_split_increases_mdlObjective` in `Papers/arxiv_2505_11904/Convergence.lean` exhibits a 2-point dataset $\{-2, 2\} \subset \mathbb{R}^1$ ($d = 1, m = 3, k = 1, N = 2$) where $Q(A) - (Q(A_1) + Q(A_2)) = 8 > 2 = 2N/(k+1)$ holds, yet splitting strictly increases `mdlObjective` by $3 + 2\log 2 - 4 > 0$.

2. **Sign and scaling of the `maybe-merge` criterion (`Section 3.2.2`, line 274; `Algorithm 3`, line 329)**:
   - *Source*: Merging two distinct clusters $A_1, A_2$ into $A_1 \cup A_2$ changes the reduced MDL objective from $k$ to $k - 1$ by
     $$\Delta_{\mathrm{merge}} = -dm - |X|\bigl(\log k - \log(k - 1)\bigr) + \frac{1}{2}\bigl(Q(A_1 \cup A_2) - (Q(A_1) + Q(A_2))\bigr)$$
     (proved in `mergeParts_mdlObjective_sub`). Section 3.2.2 writes the merge condition with reversed inequality sign ($\frac{1}{2}(Q(S) - (Q(S_1) + Q(S_2))) - N/k > 0$ rather than $< 0$), while Algorithm 3 omits the factor of $1/2$ on `mainQ - subcQ` (`costchange ← mainQ - subcQ - N/|μ|`, `If costchange < 0`).
   - *Formalization*: `IsMaybeMergeStep` requires the exact decrease `mdlObjective d m S x P' < mdlObjective d m S x P`. Moreover, `merge_heuristic_lt_implies_mdlObjective_lt` in `Papers/arxiv_2505_11904/Convergence.lean` proves that whenever $0 \le dm$ and $k \ge 2$, the sign-corrected conservative condition $\frac{1}{2}(Q(A_1 \cup A_2) - (Q(A_1) + Q(A_2))) - \frac{|X|}{k} < 0$ does strictly imply $\Delta_{\mathrm{merge}} < 0$ because $\log k - \log(k - 1) > \frac{1}{k}$.

3. **Strict inequalities in initial subcluster assignment (`Algorithm 1`, line 219)**:
   - *Source*: Algorithm 1 initializes $C_s$ using strict inequalities $\{x \in X : \|x - \mu_{s_1}\| < \|x - \mu_{s_2}\|\}$ and $\{x \in X : \|x - \mu_{s_2}\| < \|x - \mu_{s_1}\|\}$, omitting any point equidistant from $\mu_{s_1}$ and $\mu_{s_2}$.
   - *Formalization & Counterexample*: `exists_strict_subcluster_misses_equidistant_point` in `Papers/arxiv_2505_11904/Convergence.lean` verifies on $\{-1, 0, 1\} \subset \mathbb{R}^1$ with $\mu_{s_1} = -1, \mu_{s_2} = 1$ that the union of the two strict-inequality sets omits $0$ and therefore fails to partition $X$. Using non-strict tie-breaking (`≤` vs `<`) yields a valid partition.

4. **Bell-number index for partitions of $N$ points (`Appendix C`, line 1367)**:
   - *Source*: Appendix C states that "the number of partitions of $N$ data points ... is given by the $N+1$th Bell number \cite{graham1994concrete}, $B_{N+1}$." In Graham, Knuth, and Patashnik (*Concrete Mathematics*, Eq. (6.10)), the number of partitions of an $N$-element set is the $N$-th Bell number $B_N$ ($B_0 = 1, B_1 = 1, B_2 = 2, B_3 = 5, \dots$). Since $B_N \le B_{N+1}$, $B_{N+1}$ remains a valid upper bound on the number of partitions and algorithm cycles.
   - *Formalization & Witness*: `card_finpartition_eq_bell` proves $|\Pi(S)| = B_{|S|}$, `card_finpartition_two_ne_bell_three` verifies $|\Pi(\{0, 1\})| = B_2 = 2 \ne 5 = B_3$, `kStarMeans_finite_convergence` proves termination in fewer than $B_{|S|}$ steps, and `kStarMeans_finite_convergence_bell_succ` deduces the paper's $B_{|S|+1}$ bound via `bell_le_bell_succ`.

## Source & Attribution

- **Title**: *$K^*$-Means: A Parameter-free Clustering Algorithm*
- **Author(s)**: Louis Mahon, Mirella Lapata
- **Copyright**: Copyright © 2025 Louis Mahon, Mirella Lapata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.11904 (`arXiv:2505.11904v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:2505.11904v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It formalizes all mathematical definitions, objective derivations, algorithm transition steps, monotone descent lemmas, and finite-time convergence proofs from Section 3, Algorithms 1–3, and Appendices B–C of the paper (experimental benchmarks in Section 4 and Appendix A are empirical evaluations rather than mathematical theorems):

1. **MDL Clustering Objective and Gaussian Likelihood Derivation (Section 3.1, Algorithm 1 `MDLCost`, Appendix B)**:
   - Isotropic unit-variance Gaussian density $p(x \mid c) = (2\pi)^{-d/2} \exp(-\frac{1}{2}\|x - c\|^2)$ (`gaussianUnitPDF`) and negative log-likelihood identity $-\log p(x \mid c) = \frac{1}{2}(d \log(2\pi) + \|x - c\|^2)$ (`neg_log_gaussianUnitPDF`).
   - Within-cluster total sum of squares $Q(A) = \sum_{y \in A} \|x_y - \mu(A)\|^2$ (`clusterSumSq`), empirical cluster variance $\mathrm{Var}(A) = Q(A) / |A|$ (`sampleVariance`), and $Q(A) = |A|\mathrm{Var}(A)$ (`clusterSumSq_eq_card_mul_sampleVariance`).
   - Reduced MDL objective $\mathrm{MDL}(P) = |P|dm + |S|\log |P| + \frac{1}{2}\sum_{A \in P} Q(A)$ (`mdlObjective`, Equation (1)), full Gaussian negative log-likelihood description length (`fullGaussianDL`, `MDLCost`), and centroid-parameterized state cost (`mdlStateCost`).
   - Exact equivalence up to the partition-independent constant $\frac{1}{2}|S|d\log(2\pi)$ (`fullGaussianDL_eq_mdlObjective_add_const`, `isMinOn_fullGaussianDL_iff_mdlObjective`), centroid optimality (`mdlObjective_le_mdlStateCost`, `mdlObjective_eq_mdlStateCost_iff`), and global existence of an MDL-optimal partition $P^* \in \Pi(S)$ with $1 \le |P^*| \le |S|$ (`exists_isMinOn_mdlObjective`).

2. **Algorithm Operations and Monotone MDL Descent (Section 3.2, Algorithms 1–3, Appendix C Lemmas 1–2)**:
   - Voronoi cluster assignment partitions (`voronoiPartition`) and canonical centroid tables (`voronoiCentroidMap`).
   - **Lemma 1** (`mdlStateCost_voronoiPartition_le`, `mdlStateCost_voronoiPartition_lt_of_reassigned`): monotone MDL decrease on every `assign` step and strict decrease whenever at least one point is reassigned under strict tie-breaking.
   - **Lemma 2** (`mdlStateCost_update_le`, `mdlStateCost_update_lt_of_ne`): monotone MDL decrease on every `update` step and strict decrease whenever at least one cluster centroid changes.
   - Combined Lloyd (`assign` + `update`) monotone and strict descent (`mdlObjective_lloydStep_le`, `mdlObjective_lloydStep_lt_of_ne`), cluster split and merge operators (`splitPart`, `mergeParts`), exact split/merge MDL objective changes (`splitPart_mdlObjective_sub`, `mergeParts_mdlObjective_sub`), and MDL-decreasing `maybe-split` and `maybe-merge` relations (`IsMaybeSplitStep`, `IsMaybeMergeStep`).

3. **Bell-Number Partition Counting and Finite-Time Convergence (Appendix C Theorem & Algorithm 1 Early Stopping)**:
   - Full $k^*$-means cycle dynamics (`IsKStarMeansCycle`) with monotone and strict MDL descent (`IsKStarMeansCycle.mdlObjective_le`, `IsKStarMeansCycle.mdlObjective_lt_of_ne`).
   - Exact cardinality $|\Pi(S)| = B_{|S|}$ (`card_finpartition_eq_bell`) and $B_{|S|} \le B_{|S|+1}$ (`bell_le_bell_succ`).
   - **Convergence Theorem** (`kStarMeans_finite_convergence`, `kStarMeans_finite_convergence_bell_succ`): every trajectory of $k^*$-means cycles visits pairwise distinct partitions until stabilization and terminates in fewer than $B_{|S|} \le B_{|S|+1}$ steps.
   - **Patience-Bounded Early Stopping (Algorithm 1, Lines 2–3 and 15–21)** (`PatienceState`, `patienceTrace`, `patienceTrace_fullGaussianDL_unimprovedCount`, `kStarMeans_patience_termination`): tracks `(best_cost, unimproved_count)` from $(\infty, 0)$, resets `unimproved_count` on `cost < best_cost` and increments otherwise, and proves that for any `1 ≤ patience`, `unimproved_count` first reaches `patience` at a cycle $t$ with $\mathrm{patience} \le t \le \mathrm{patience} \cdot B_{|S|}$ after `patience` consecutive unimproved and partition-stationary cycles.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3.1, Equation (1), Appendix B | `Papers/arxiv_2505_11904/MDLObjective.lean` | `gaussianUnitPDF`, `neg_log_gaussianUnitPDF`, `clusterSumSq`, `sampleVariance`, `mdlObjective`, `fullGaussianDL`, `mdlStateCost`, `fullGaussianDL_eq_mdlObjective_add_const`, `isMinOn_fullGaussianDL_iff_mdlObjective`, `mdlObjective_le_mdlStateCost` |
| Section 3.2, Algorithms 1–3, Appendix C Lemmas 1–2 | `Papers/arxiv_2505_11904/StepsAndDescent.lean` | `voronoiPartition`, `voronoiCentroidMap`, `mdlStateCost_voronoiPartition_le`, `mdlStateCost_voronoiPartition_lt_of_reassigned`, `mdlStateCost_update_le`, `mdlStateCost_update_lt_of_ne`, `splitPart`, `splitPart_mdlObjective_sub`, `mergeParts`, `mergeParts_mdlObjective_sub`, `IsMaybeSplitStep`, `IsMaybeMergeStep` |
| Section 3.1 Equation (1), Section 3.2, Algorithm 1, Appendix C Theorem | `Papers/arxiv_2505_11904/Convergence.lean` | `initialSingleCluster`, `IsLloydStep`, `IsKStarMeansCycle`, `card_finpartition_eq_bell`, `exists_isMinOn_mdlObjective`, `kStarMeans_strict_descent_of_ne`, `kStarMeans_no_revisit_of_ne`, `kStarMeans_finite_convergence`, `kStarMeans_finite_convergence_bell_succ`, `PatienceState`, `patienceTrace`, `patienceTrace_fullGaussianDL_unimprovedCount`, `kStarMeans_patience_termination` |
