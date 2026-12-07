# On Saturation Numbers of Complete Multipartite Graphs and Even Cycles (`arXiv:2506.09767v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
every theorem, lemma, corollary, and proof in:

- **Title**: *On saturation numbers of complete multipartite graphs and even cycles*
- **Authors**: Ali Mohammadian, Milad Poursoltani, and Behruz Tayfeh-Rezaie
- **Source**: `arXiv:2506.09767v1` (`https://arxiv.org/abs/2506.09767`), `MultipartiteCycleSat_6_11.tex`

All formalizations are complete with zero `sorry`s, zero external axioms beyond standard Lean
axioms, and all paper-specific declarations placed strictly inside `namespace Papers.arxiv_2506_09767`.
One omitted threshold condition (`|V(F)| ≤ n`) in the paper's recalled Kászonyi–Tuza upper bound
(Theorem 2.1) is documented, counterexample-verified on $F = 2K_2$ at $n = 3$,
and repaired in [Formalization Notes](#formalization-notes); all main theorems of the paper are proved in full.

---

## Source & Attribution

- **Title**: *On saturation numbers of complete multipartite graphs and even cycles*
- **Author(s)**: Ali Mohammadian, Milad Poursoltani, Behruz Tayfeh-Rezaie
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2506.09767 (`arXiv:2506.09767`); arXiv math.CO (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Main Theorems

1. **Complete multipartite graphs (Theorem 1.1)**:
   For integers $r \ge 2$ and $1 \le s_1 \le \cdots \le s_r$,
   $$\mathrm{sat}(n, K_{s_1,\dots,s_r}) = \left(s_1 + \cdots + s_{r-1} + \frac{s_r - 3}{2}\right) n + O(1)$$
   as $n \to \infty$ (`Papers.arxiv_2506_09767.hasLinearSaturationWith_completeMultipartiteGraph`,
   `Papers.arxiv_2506_09767.hasLinearSaturationWith_completeMultipartiteGraph_sum`, and
   `Papers.arxiv_2506_09767.saturationNumber_completeMultipartiteGraph_isBigO`), verifying Tuza's
   linear saturation property (`SimpleGraph.HasLinearSaturation`, Conjecture 1.4) on all complete
   multipartite graphs (`Papers.arxiv_2506_09767.hasLinearSaturation_completeMultipartiteGraph`),
   with concrete witness `hasLinearSaturationWith_completeBipartite_two_three` for $K_{2,3}$.

2. **Large even cycles (Theorem 1.3)**:
   For every even integer $k \ge 28$,
   $$\mathrm{sat}(n, C_k) = \frac{k - 3}{k - 4} n + O(1)$$
   as $n \to \infty$ (`Papers.arxiv_2506_09767.hasLinearSaturationWith_cycleGraph_even` and
   `Papers.arxiv_2506_09767.saturationNumber_cycleGraph_even_isBigO`), verifying Tuza's linear
   saturation property for all even cycles $C_k$ with $k \ge 28$
   (`Papers.arxiv_2506_09767.hasLinearSaturation_cycleGraph_even`), with concrete witness
   `hasLinearSaturationWith_cycleGraph_28` for $C_{28}$ (`slope = 25 / 24`).

3. **Open conjectures & shared saturation infrastructure (`PaperLib`)**:
   Tuza's linear saturation conjecture (`SimpleGraph.TuzaLinearSaturationConjecture`, Conjecture 1.4)
   and the uniform Füredi–Kim cycle saturation conjecture
   (`SimpleGraph.FurediKimCycleSaturationConjecture`, Conjecture 1.2, asserting
   $|\mathrm{sat}(n, C_k) - \frac{k-3}{k-4}n| \le C k^2$) are stated as unconditional
   `Prop` predicates in `PaperLib.Combinatorics.ExtremalGraphTheory.Saturation.Asymptotics`; the
   latter uniform $O(k^2)$ error bound remains open in general. The general Füredi–Kim upper bound
   $\mathrm{sat}(n, C_k) < \frac{k-3}{k-4} n + \binom{k-4}{2}$ (`k ≥ 7`, `2k - 5 ≤ n`, Equation (3))
   is proved under standard Lean axioms in
   `PaperLib.Combinatorics.ExtremalGraphTheory.Saturation.FurediKim`.
   Section 5 (*Concluding remarks*) of the paper consists of open problems and prose commentary.

---

## Module Map

### Shared `PaperLib` Modules

| Module | Contents |
| :--- | :--- |
| `PaperLib/Combinatorics/ExtremalGraphTheory/Saturation/Basic.lean` | Saturation bridges on canonical `SimpleGraph.IsSaturated` / `SimpleGraph.saturationNumber`, cycle-path characterization, and Kászonyi–Tuza upper bound |
| `PaperLib/Combinatorics/ExtremalGraphTheory/Saturation/Asymptotics.lean` | `SimpleGraph.HasLinearSaturationWith`, `SimpleGraph.HasLinearSaturation`, `SimpleGraph.TuzaLinearSaturationConjecture`, `SimpleGraph.FurediKimCycleSaturationConjecture`, small-clique witnesses |
| `PaperLib/Combinatorics/ExtremalGraphTheory/Saturation/FurediKimFree.lean` | Explicit Füredi–Kim construction `FKVertex` / `fkGraph` and $C_k$-freeness |
| `PaperLib/Combinatorics/ExtremalGraphTheory/Saturation/FurediKimSaturated.lean` | Saturation proof (`fkGraph_isSaturated`) for the Füredi–Kim graph |
| `PaperLib/Combinatorics/ExtremalGraphTheory/Saturation/FurediKim.lean` | Füredi–Kim cycle saturation upper bound (`SimpleGraph.saturationNumber_cycleGraph_mul_lt`, `SimpleGraph.saturationNumber_cycleGraph_lt`) |

### Paper Modules (`Papers.arxiv_2506_09767`)

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2506_09767.lean` | Barrel | Re-exports all 13 `Papers.arxiv_2506_09767.*` modules |
| `Papers/arxiv_2506_09767/MultipartiteLemmas.lean` | §§2–3 | `commonNeighborFinset`, `kaszonyi_tuza_saturationNumber_le` (Theorem 2.1), `kaszonyi_tuza_counterexample_lt_card`, `lowDegreeSet`, `lowCommonNeighborFamily`, `exists_subset_card_commonNeighborFinset_ge` (Lemma 3.1) |
| `Papers/arxiv_2506_09767/CompleteMultipartite.lean` | §1, §3 | `veryLowDegreeSet`, `card_le_of_mem_lowCommonNeighborFamily` (Lemma 3.2), `card_veryLowDegreeSet_le` (Lemma 3.3), `hasLinearSaturationWith_completeMultipartiteGraph` (Theorem 1.1), `hasLinearSaturation_completeMultipartiteGraph`, `hasLinearSaturationWith_completeBipartite_two_three` |
| `Papers/arxiv_2506_09767/CycleNeighbors.lean` | §4.1 | `three_le_degree_of_adj_degree_eq_one`, `degree_ge_of_degree_eq_one_pair` (Lemma 4.1) |
| `Papers/arxiv_2506_09767/CyclePaths.lean` | §4.1 | `not_common_neighbor_outside_of_deg_two_path` (Lemma 4.2), `length_lt_of_deg_two_path` & `exists_path_of_disjoint_deg_two_paths` (Lemma 4.3), `not_common_neighbor_of_disjoint_deg_two_paths` (Lemma 4.4) |
| `Papers/arxiv_2506_09767/CorePartition.lean` | §4.2 | `degCutoff`, `alphaVal`, `CoreSetup`, `exists_coreSetup`, `exists_card_core_le` (Lemma 4.5, via Bondy–Simonovits), BFS partition `setA`/`setB`/`setD0`/`layerD`/`setD`, `blackParent`, `blackEdges`, `grayEdges`, `grayDeg`, `epsVal`, `subtreeVerts`, `subtreeGray` (Equation (6)), `vertexWeight` (Equation (7)), `treeBeta` (Equation (8)), `sum_vertexWeight_setD` |
| `Papers/arxiv_2506_09767/TreeWeights.lean` | §4.2 | `IsBlackChain`, `degree_eq_one_of_subtreeGray_eq_zero` & `isPathTree_of_subtreeGray_eq_one` (Lemma 4.6), `vertexWeight_ge_degree_sub_eps`, `treeBeta_eq_sum_sub_eps`, `treeBeta_eq_treeBetaNat_mul_alpha` (Lemma 4.7, Equation (9)) |
| `Papers/arxiv_2506_09767/TreeShapes.lean` | §4.2 | `IsLeafGrayChain`, Figs 1–4 predicates (`IsFigOneTree`, `IsFigTwoOne`..`IsFigTwoThree`, `IsFigThreeOne`..`IsFigThreeFive`, `IsFigFourShape`), `isFigOneTree_of_treeBeta_eq_zero` (Lemma 4.8), `isFigTwo_of_treeBeta_eq_alpha` (Lemma 4.9), `isFigThree_of_treeBeta_eq_two_mul_alpha` (Lemma 4.10) |
| `Papers/arxiv_2506_09767/DischargingFamilies.lean` | §4.2 | `rootOf`, `IsPositiveTree`, `IsNullTree`, `connectedNullTrees`, `gammaInit`, `familyG`, `familyF`, `familyN`, `card_connectedNullTrees_add_le_subtreeGray`, `leafGrayChain_branch_root_adj` |
| `Papers/arxiv_2506_09767/DischargingBounds.lean` | §4.2 | `connectedNullTrees_disjoint_of_ne`, `notMem_familyG_of_mem_familyF`, `gammaInit_add_sum_connectedNullTrees_le_treeBeta` (Lemma 4.11), `sum_gammaInit_connectedNullTrees_le_treeBeta_of_mem_familyF` |
| `Papers/arxiv_2506_09767/FamilyFBound.lean` | §4.2 | `two_le_degree_of_mem_core_adj_notMem_core`, `injOn_rootOf_familyF`, `card_familyF_le_three_mul_card_core` & `exists_card_familyF_le` (Lemma 4.12) |
| `Papers/arxiv_2506_09767/TwinReduction.lean` | §4.2 | `IsSuspendedDegTwoPath`, `isSaturated_induce_compl_of_four_suspended_paths`, `HasBoundedTwinPaths`, `exists_reduced_saturated_graph`, `exists_distinct_anchors_of_hasBoundedTwinPaths` |
| `Papers/arxiv_2506_09767/MateDischarging.lean` | §4.2 | `HasMate`, `gammaFinal`, `IsZeroTree`, `IsHalfAlphaTree`, `exists_suspendedDegTwoPath_of_isZeroTree`, `pos_grayDeg_of_two_isZeroTree` (Lemma 4.13), `not_isZeroTree_and_isHalfAlphaTree_of_degree_eq_three` (Lemma 4.14) |
| `Papers/arxiv_2506_09767/EvenCycles.lean` | §1, §4.2 | `CoreSetup.card_edgeFinset_ge_of_hasBoundedTwinPaths`, `exists_linear_lower_bound_of_isSaturated_cycleGraph`, `hasLinearSaturationWith_cycleGraph_even` (Theorem 1.3), `saturationNumber_cycleGraph_even_isBigO`, `hasLinearSaturation_cycleGraph_even`, `hasLinearSaturationWith_cycleGraph_28` |

---

## Formalization Notes

### 1. Omitted Small-$n$ Condition $|V(F)| \le n$ in Recalled Theorem 2.1

- **Location in source**: Section 2 (*Preliminaries*), Theorem 2.1, `MultipartiteCycleSat_6_11.tex`, lines 253–260 (recalling L. Kászonyi and Zs. Tuza, *"Saturated graphs with minimal number of edges"*, *J. Graph Theory* **10** (1986), 203–210, Theorem 1).
- **Statement in `arXiv:2506.09767v1`**: For a positive integer $n$, a finite simple graph $F$, a maximum independent set $S$ in $F$, $b = |V(F)| - |S| - 1$, and $d = \min\{|N_F(x) \cap S| \mid x \in V(F) \setminus S\}$,
  $$\mathrm{sat}(n, F) \le \frac{2b + d - 1}{2} n - \frac{b(b + d)}{2}.$$
- **Note**: The Kászonyi–Tuza upper-bound construction places a clique of size $b$ joined to $n - b$ vertices (or a $(d - 1)$-regular factor on the independent part) on $n$ vertices and implicitly assumes $|V(F)| \le n$ (in fact Kászonyi and Tuza work in the regime $n \ge |V(F)|$). When $1 \le n < |V(F)|$, every simple graph on $n$ vertices is $F$-free, so the complete graph $K_n$ is the unique $F$-saturated graph on $n$ vertices and $\mathrm{sat}(n, F) = \binom{n}{2}$, which can exceed the right-hand side above. For example, taking $F = 2K_2$ on $4$ vertices (edges $\{0, 1\}$ and $\{2, 3\}$), maximum independent set $S = \{0, 2\}$ ($|S| = 2$, $b = 1$, $d = 1$), and $n = 3 \ge 1$ gives
  $$\mathrm{sat}(3, 2K_2) = \binom{3}{2} = 3 > 2 = \frac{2(1) + 1 - 1}{2} \cdot 3 - \frac{1 \cdot (1 + 1)}{2}.$$
  Because `arXiv:2506.09767v1` applies Theorem 2.1 only to obtain asymptotic $n \to \infty$ upper bounds (such as Theorem 1.1), this omitted threshold has no impact on any of the paper's main results.
- **Formalization**:
  - Counterexample at $n = 3$, $F = 2K_2$: `Papers.arxiv_2506_09767.kaszonyi_tuza_counterexample_lt_card` in `Papers/arxiv_2506_09767/MultipartiteLemmas.lean`.
  - Repaired bound with `Fintype.card W ≤ n`: `Papers.arxiv_2506_09767.kaszonyi_tuza_saturationNumber_le` in `Papers/arxiv_2506_09767/MultipartiteLemmas.lean`.

### 2. Local Discharging Conventions in Lemmas 4.11–4.12

- Minor local notation clarifications are recorded directly in the Lean definitions: `deg_G(r(T_u)) = 3` in `familyF` (matching lines 1365 and 1393 of `MultipartiteCycleSat_6_11.tex`, used in Lemmas 4.11 and 4.12) and effective charge `0` on `familyN` in `gammaFinal` (matching line 1416).

---

## Verification

```bash
lake build \
  PaperLib.Combinatorics.ExtremalGraphTheory.Saturation.{Basic,Asymptotics,FurediKimFree,FurediKimSaturated,FurediKim}
lake exe runLinter --no-build \
  PaperLib.Combinatorics.ExtremalGraphTheory.Saturation.{Basic,Asymptotics,FurediKimFree,FurediKimSaturated,FurediKim}
lake exe module-system Papers.arxiv_2506_09767 \
  PaperLib.Combinatorics.ExtremalGraphTheory.Saturation.{Basic,Asymptotics,FurediKimFree,FurediKimSaturated,FurediKim}
lake exe axioms --module Papers.arxiv_2506_09767
```
