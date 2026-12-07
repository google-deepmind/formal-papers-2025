# Intrinsic Bottleneck Distance for Merge Trees (`arXiv:2509.02755`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **David Beers and Gillian Grindstaff**, *Intrinsic Bottleneck Distance for Merge Trees*, `arXiv:2509.02755` (staged revision dated 2026-07-29, `main.tex`).

## Formalization Notes

Formalization notes for **David Beers and Gillian Grindstaff**, *Intrinsic Bottleneck Distance for Merge Trees*, `arXiv:2509.02755` (staged revision dated 2026-07-29, `main.tex`).

### 1. Leaf-Count Domain in the Second Clause of Conjecture `\label{conj:optgeo}` (`main.tex`, line 801)

- **Compiled source text** (`main.tex`, lines 793–802):
  > *"Moreover, for all $n,m \geq 0$, there exist merge trees $(T,f)$ and $(T',f')$ with $n$ and $m$ leaves respectively such that no geodesic from $(T,f)$ to $(T',f')$ meets only merge trees with $n + m - 2$ or fewer leaves."*
- **Mathematical note**: Under Definition 1 (`\label{def:mt}`, `main.tex`, lines 69–85), the compact geometric tree component of any merge tree $(T, f)$ is nonempty and $f$ attains a global minimum, so every merge tree has at least one leaf (`AlgebraicTopology.MergeTree.one_le_leaves_card` and `AlgebraicTopology.MT.one_le_numLeaves`; compare `main.tex`, line 806, which indexes $\mathrm{MT}_n$ for $n \geq 1$). At $n = 0$ (or $m = 0$), no merge tree in $\mathrm{MT}$ has $0$ leaves (`AlgebraicTopology.MT.not_exists_numLeaves_zero`), so the literal quantification over all $n, m \geq 0$ is refuted on $\mathrm{MT}$ by `Papers.arxiv_2509_02755.not_forall_nat_optgeo_second_clause`.
- **Formalization resolution**: In `AlgebraicTopology.MT.OptimalGeodesicLeafBoundConjecture` (and `Papers.arxiv_2509_02755.exists_no_geodesic_sub_two_of_conjecture`), the second clause quantifies over leaf counts $1 \leq n$ and $1 \leq m$ (`∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ...`). For $m = 1$ and arbitrary $1 \leq n$, `Papers.arxiv_2509_02755.optgeo_lower_bound_one_leaf` proves unconditionally that no path in $\mathrm{MT}_{n + 1 - 2}$ connects an $n$-leaf merge tree to a $1$-leaf merge tree, matching the authors' remark in `main.tex`, lines 804–805.

### 2. Typographical Conventions Resolved by Typing

- In the background definition of a $\delta$-good map $\alpha : T \to T'$ (`main.tex`, lines 306–313), item (2) writes $f'(x') - f(u) \leq 2\delta$ for $x' = \mathrm{LCA}(\alpha^{-1}(w)) \in T$, and item (3) writes *"For all $w \in T' - \mathrm{im}\,\alpha$, if $x' \preceq w$, then $f(w) - f(x) \leq 2\delta$."* Resolving the primed/unprimed function symbols by domain typing ($f(x') - f(u) \leq 2\delta$ on $T$ in item (2), and $f'(w) - f'(x') \leq 2\delta$ for $x' \preceq w$ in $T'$ in item (3)), `Papers.arxiv_2509_02755.isGoodMap_iff_paper` and `Papers.arxiv_2509_02755.isGoodMap_iff_paper_conds` prove that this three-condition formulation is mathematically equivalent to Touli and Wang's $\delta$-good map predicate `AlgebraicTopology.MergeTree.IsGoodMap`.

## Source & Attribution

- **Title**: *Intrinsic Bottleneck Distance for Merge Trees*
- **Author(s)**: David Beers, Gillian Grindstaff
- **Copyright**: Copyright © 2026 David Beers, Gillian Grindstaff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.02755 (`arXiv:2509.02755v2`, revision dated 2026-07-29); arXiv math.AT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every proved definition, lemma, proposition, theorem, and corollary in Sections 1–6 of `arXiv:2509.02755`—together with the cited merge-tree, bottleneck-stability, intrinsic-pseudometric, good-map, and cophenetic labeled-merge-tree results from Morozov–Beketayev–Weber (2013), Touli–Wang (2022), and Gasparovic et al. (2025)—is formalized and proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero** external megatheorem axioms.

The two open conjectures posed in Section 6 (`\label{conj:optgeo}` on `(n + m - 1)`-leaf geodesics and the unlabelled conjecture on strict inequality `(d_I)^_n > d_I` for `n > 1`) are defined as named `Prop` predicates (`AlgebraicTopology.MT.OptimalGeodesicLeafBoundConjecture` and `AlgebraicTopology.MT.RestrictedIntrinsicGapConjecture` in `PaperLib/AlgebraicTopology/MergeTree/BottleneckStability.lean`) and passed as explicit `(h : ...)` hypotheses to conditional corollaries; see `## Formalization Notes` for the `1 ≤ n, 1 ≤ m` leaf-count domain note on the second clause of `\label{conj:optgeo}`. Complexity remarks in Section 6.1 (`O(k log k)` and NP-hardness discussions) are prose background rather than formal theorem statements.

## Shared Mathematical Foundations (`PaperLib/`)

- `PaperLib/Topology/MetricSpace/IntrinsicPseudometric.lean`: continuous path variation `Metric.pathLength`, intrinsic extended pseudometric `Metric.intrinsicDist`, intrinsic geodesics `Metric.IsIntrinsicGeodesic`, subordinate partitions `Metric.exists_subordinate_partition_dist_eq`, and local-to-global path-length / intrinsic-metric equality theorems.
- `PaperLib/AlgebraicTopology/MergeTree/Basic.lean`: cellular merge trees `AlgebraicTopology.MergeTree` constructed as metric quotients `X ⊔ [0, 1) / ~` over finite trees (`SimpleGraph.IsTree`), ancestor partial order, shift maps `iShift`, least common ancestors `lca` / `lcaFinset`, leaves, branch points, isomorphisms, and the moduli space `AlgebraicTopology.MT` with `MT.numLeaves` and `MT.subspace n`.
- `PaperLib/AlgebraicTopology/MergeTree/Barcode.lean`: extended persistence intervals `ExtendedPersistence.BarcodeInterval`, multisets `Barcode`, partial matchings `PartialMatching`, bottleneck distance `bottleneckDist` / `bottleneckRealDist`, attainment on finite barcodes, and Mendelsohn–Dulmage matching theorems.
- `PaperLib/AlgebraicTopology/MergeTree/Interleaving.lean`: `ε`-interleavings `MergeTree.IsInterleaving`, interleaving distance `MergeTree.interleavingDist`, compactness attainment of `d_I`, `MetricSpace MT`, and `δ`-good maps `MergeTree.IsGoodMap`.
- `PaperLib/AlgebraicTopology/MergeTree/ElderRule.lean`: monotone leaf orderings `MonoLeafOrder`, elder death branch points `elderDeath`, order-independence of the Elder Rule barcode `MergeTree.elderBarcode`, and the bottleneck pseudometric `MT.bottleneckPseudoMetric`.
- `PaperLib/AlgebraicTopology/MergeTree/Labeled.lean`: cophenetic matrices, subdominant ultrametrics, `LabeledMergeTree`, labeled interleaving distance `d_I^L`, cophenetic tree realization, Touli–Wang and Gasparovic et al. good-map labeling reductions, and `d_I = d̂_I` on `MT`.
- `PaperLib/AlgebraicTopology/MergeTree/BottleneckStability.lean`: cophenetic Elder Rule barcode stability proving `d_B ≤ d_I` on `MT`, positive leaf-count bounds `1 ≤ MT.numLeaves`, `MT.subspace 1` intrinsic equality, and the two Section 6 open-conjecture `Prop` definitions.

## Paper Module Map (`namespace Papers.arxiv_2509_02755`)

| Module | Source Coverage (`main.tex`) | Key Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2509_02755/Background.lean` | Section 2 (`L63–316`): `\label{def:mt}`, `LMT_n`, and `δ`-good maps | `existsUnique_lca_of_leaves`, `existsUnique_lca_finset`, `lem_infint`, `isLeast_interleavingDist`, `lem_intmetric`, `thm_bottle_le_interleaving`, `thm_intrinsic_interleaving_eq`, `intrinsic_bottleneck_in_bottleneckTopology_counterexample`, `isGoodMap_iff_paper`, `isGoodMap_iff_paper_conds` |
| `Papers/arxiv_2509_02755/NoIsometry.lean` | Section 3 (`L330–381`): Proposition `\label{prop:no_isometry}` and Figure `\label{fig:no_isometry}` | `curryTree₁`, `curryTree₂`, `exists_grafted_pair_lt_dist`, `no_local_isometry_nhds`, `no_local_isometry_isOpen` |
| `Papers/arxiv_2509_02755/LocalSetup.lean` | Section 3 (`L383–459`): `4ε` critical separation, Lemma `\label{lem:sigma}`, leaf reorderings, Lemma `\label{lem:branchpoints}` | `IsCritSep`, `critSepRadius`, `sigmaLeaf`, `lem_sigma`, `alignedSourceOrder`, `alignedTargetOrder`, `sigmaIdx`, `extraIdx`, `sigmaIdx_strictMono`, `sigmaIdx_zero`, `existsUnique_source_elderDeath`, `existsUnique_target_elderDeath`, `extra_elderDeath_sub_le` |
| `Papers/arxiv_2509_02755/DeltaBounds.lean` | Section 3 (`L461–625`): Lemmas `\label{lem:deltaclose}`, and `\label{lem:lca}` | `abs_sigmaLeaf_sub_le_bottleneck`, `abs_elderDeath_sigmaIdx_sub_le_bottleneck`, `extra_elderDeath_sub_le_two_mul_bottleneck`, `lem_deltaclose`, `pPoint`, `wIdx`, `pPoint_sub_le_two_mul_bottleneck`, `lem_plemma`, `lem_lca`, `abs_lca_sub_lca_sigmaIdx_le_bottleneck` |
| `Papers/arxiv_2509_02755/LocalEquality.lean` | Section 3 (`L322–328`, `L627–709`): Theorem `\label{thm:localeq}` | `tildeAlpha`, `tildeBeta`, `isInterleaving_tildeAlpha_tildeBeta`, `bottleneck_eq_interleaving_of_isCritSep`, `exists_ball_bottleneck_eq_interleaving`, `thm_localeq` |
| `Papers/arxiv_2509_02755/MainTheorems.lean` | Introduction (`L60`), Section 4 (`L711–753`: `\label{thm:conjecture}`), Section 5 (`L754–783`: `\label{thm:geodesics}`), Section 6 (`L788–816`: `\label{conj:optgeo}` and restricted intrinsic distances) | `exists_subordinate_partition_bottleneck_eq_interleaving`, `cor_pathssame`, `thm_conjecture`, `intrinsicBottleneckIsometryEquiv`, `exists_geodesic_in_subspace`, `thm_geodesics`, `restrictedBottleneckIntrinsicDist_eq`, `interleaving_le_restrictedInterleavingIntrinsicDist`, `restrictedInterleavingIntrinsicDist_one_eq`, `optgeo_lower_bound_one_leaf`, `not_forall_nat_optgeo_second_clause`, `curryTrees_strict_pos_intrinsicBottleneck` |
