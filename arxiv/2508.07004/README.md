# On the Spectrum and Energy of Digraphs with Self-Loops (`arXiv:2508.07004v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record compiled statement discrepancies in Kevin Fung and Johnny Lim, *On the spectrum and energy of digraphs with self-loops*, `arXiv:2508.07004v2` (`v4_Digraph_loop.tex`), together with compiling counterexamples on genuine finite digraph carriers and exact repaired characterizations in `Papers.arxiv_2508_07004`.

### 1. Theorem 4.1 (`v4_Digraph_loop.tex`, lines 782–796): Missing Extremal Families in the McClelland Equality Classification

- **Compiled claim (`arXiv:2508.07004v2`, lines 789–795)**: Theorem 4.1 asserts that equality in the McClelland-type energy bound
  $$E(D_S) \le \sqrt{\frac{1}{2} n \left( m + c_2 + 2\sigma - \frac{2\sigma^2}{n} \right)}$$
  holds if and only if $D_S$ belongs to one of five families (`IsPaperMcClellandFamily`): $n\overleftrightarrow{K_1}$, $\frac{n}{2}\overleftrightarrow{K_2}$, $\frac{n}{2}\overleftrightarrow{K_1} \cup \frac{n}{2}\widetilde{K_1}$, $\frac{n}{2}\overleftrightarrow{K_2^+}$, or $\frac{n}{2}\widetilde{K_2}$.
- **Note**: Under the paper's standing assumptions (any nonempty finite digraph with self-loops), two additional families attain equality:
  1. **$n\widetilde{K_1}$ (`Digraph.diagDigraph V`)**: Every vertex is isolated and carries a self-loop ($\sigma = n$, $m = c_2 = 0$), giving $E(n\widetilde{K_1}) = 0$ and bound $0$. This family appears in the paper's proof (Case 1, line 828, and Subcase 2.1.1(iii), line 854) but is omitted from the theorem statement list (lines 790–795).
  2. **$\frac{n}{4}\widetilde{K_1} \sqcup \frac{n}{4}\overrightarrow{C_3}$**: Disjoint copies of one looped isolated vertex $\widetilde{K_1}$ and one loopless directed 3-cycle $\overrightarrow{C_3}$ (with spectrum $\{1, -\frac{1}{2} \pm i\frac{\sqrt{3}}{2}\}$) give $n = 4k$, $\sigma = k$, $m = 3k$, $c_2 = 0$, spectrum $\{[1]^{2k}, [-\frac{1}{2} + i\frac{\sqrt{3}}{2}]^k, [-\frac{1}{2} - i\frac{\sqrt{3}}{2}]^k\}$, and $E = 4k \cdot \frac{3}{4} = 3k$, matching the McClelland bound $\sqrt{\frac{1}{2}(4k)(3k + 2k - 2k^2/(4k))} = 3k$. In Subcase 2.2(ii) (lines 905–910), the proof treats $r = 1 - \sigma/n$ as precluding $\widetilde{K_1}$ components, overlooking that each $\overrightarrow{C_3}$ already supplies an eigenvalue $1$ alongside two complex eigenvalues of real part $-1/2$, while pairing with $\widetilde{K_1}$ balances the counts of eigenvalues with real part $\sigma/n + r = 1$ and $\sigma/n - r = -1/2$.
- **Compiling counterexamples** (`Papers/arxiv-2508.07004/McClellandExtremal.lean`):
  - `Papers.arxiv_2508_07004.counterexample_mcclelland_full_isolated`: proves on `Digraph.diagDigraph (Fin 2)` that `energy D = mcclellandBound D` and `¬ IsPaperMcClellandFamily D`.
  - `Papers.arxiv_2508_07004.counterexample_mcclelland_loop_and_three_cycle`: proves on `(Digraph.diagDigraph (Fin 1)).sum Digraph.cycleFinThree` (on `Fin 1 ⊕ Fin 3`, of order 4 with non-real eigenvalues) that `energy D = mcclellandBound D`, `¬ IsPaperMcClellandFamily D`, and `∃ z ∈ eigenvaluesC D, z.im ≠ 0`.
- **Formalized statement**: `IsMcClellandExtremal` (`McClellandExtremal.lean`) adjoins both missing families (`D = Digraph.diagDigraph V` and `∃ k, Nonempty (D.Iso ((Digraph.diagDigraph (Fin k)).sum (Digraph.disjointCopies (Fin k) Digraph.cycleFinThree)))`), and `Papers.arxiv_2508_07004.energy_eq_mcclellandBound_iff` (`McClellandBound.lean`) proves the complete seven-family equivalence under standard Lean axioms.

### 2. Lemma 5.5 (`v4_Digraph_loop.tex`, lines 988–1012): Missing Spectral Condition in the $2c_2/n$ Energy Equality Characterization

- **Compiled claim (`arXiv:2508.07004v2`, lines 995–1002)**: Lemma 5.5 asserts that $E(D_S) = 2c_2/n$ holds if and only if $D_S = \overleftrightarrow{G_S} + \{\text{non-cycle arcs}\}$, where $G_S$ is $(\frac{c_2+\sigma}{n}, \frac{c_2+\sigma}{n}+1)$-bidegreed with $\deg_{G_S}(v) = \frac{c_2+\sigma}{n} + 1$ for $v \in S$ and $\frac{c_2+\sigma}{n}$ for $v \notin S$.
- **Note**: In the proof chain (equation (5.4), line 1009),
  $$E(D_S) = 2\sum_{\mathrm{Re}(\lambda_i) > \sigma/n}\left(\mathrm{Re}(\lambda_i) - \frac{\sigma}{n}\right) \ge 2\left(\rho(D_S) - \frac{\sigma}{n}\right) \ge \frac{2c_2}{n},$$
  the structural bidegreed condition characterizes equality only in the second inequality $\rho(D_S) \ge (c_2+\sigma)/n$ (Lemma 5.4). Equality in the first inequality additionally requires that no eigenvalue other than the Perron root $\rho(D_S)$ has real part strictly greater than $\sigma/n$. Without this condition, any symmetric loopless $r$-regular graph with a second eigenvalue strictly exceeding $0$ satisfies the structural condition while having $E(D_S) > 2c_2/n$.
- **Compiling counterexamples** (`Papers/arxiv-2508.07004/SpectralRadiusBounds.lean`):
  - `Papers.arxiv_2508_07004.counterexample_disconnected_bidegreed_energy_ne`: $2\overleftrightarrow{K_2}$ (`toDigraphWithLoops ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) ∅` on `Fin 2 ⊕ Fin 2`) satisfies `cycleArcSubdigraph D = toDigraphWithLoops G (selfLoopSet D : Set (Fin 2 ⊕ Fin 2))` and `IsSelfLoopBidegreed G (selfLoopSet D) 1 2` with `selfLoopDegree G (selfLoopSet D) v = (if v ∈ selfLoopSet D then 2 else 1)`, yet `energy D = 4` while `2 * c₂ / n = 2`.
  - `Papers.arxiv_2508_07004.counterexample_connected_bidegreed_energy_ne`: $\overleftrightarrow{C_6}$ (`toDigraphWithLoops (SimpleGraph.cycleGraph 6) ∅` on `Fin 6`) satisfies `(SimpleGraph.cycleGraph 6).Connected` and `IsSelfLoopBidegreed (SimpleGraph.cycleGraph 6) (selfLoopSet D) 2 3` with `selfLoopDegree (SimpleGraph.cycleGraph 6) (selfLoopSet D) v = (if v ∈ selfLoopSet D then 3 else 2)`, yet `energy D = 8` while `2 * c₂ / n = 4`.
- **Amended theorems**: `Papers.arxiv_2508_07004.energy_eq_two_mul_twoCycleCount_div_iff` and `Papers.arxiv_2508_07004.energy_eq_two_mul_twoCycleCount_div_iff_bidegreed` (`SpectralRadiusBounds.lean`) prove exact biconditional characterizations adjoining `∀ z ∈ (eigenvaluesC D).erase (spectralRadius D : ℂ), z.re ≤ (D.loopCount : ℝ) / (Fintype.card V : ℝ)`.

## Source & Attribution

- **Title**: *On the spectrum and energy of digraphs with self-loops*
- **Author(s)**: Kevin Fung, Johnny Lim
- **Copyright**: Copyright © 2025 Kevin Fung, Johnny Lim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.07004 (`arXiv:2508.07004v2`, 2025-08-12); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, intermediate lemmas, propositions, theorems, corollaries, Figure 1, and worked examples in the compiled text of `v4_Digraph_loop.tex` (`arXiv:2508.07004v2`, lines 1–1354), placed strictly inside `namespace Papers.arxiv_2508_07004` (with paper-independent matrix symmetrization theory developed in `PaperLib.LinearAlgebra.Matrix.GeometricSymmetrization`).

- **Canonical Carriers**: Results are stated directly on `Digraph V`, `SimpleGraph V`, `Matrix ι ι ℝ` / `ℂ`, `Matrix.perronRoot`, and `Matrix.geometricSymmetrization`.
- **Source Statement Repairs**: Two compiled equivalence statements in `arXiv:2508.07004v2` (Theorem 4.1 and Lemma 5.5) omit valid extremal digraphs or spectral hypotheses; compiling counterexamples on finite vertex types and exact repaired `↔` characterizations are documented in [Formalization Notes](#formalization-notes). Additionally, `spectralRadius_add_selfLoopComplement_bounds` generalizes Lemma 5.11 to cover both $\sigma = 0$ and $\sigma \ge 1$ uniformly.

## Module Map

- **`Papers.arxiv_2508_07004`** ([`Papers/arxiv-2508.07004.lean`](Papers/arxiv_2508_07004/)): Root module re-exporting all nine submodules.
- **`Papers.arxiv_2508_07004.Defs`** ([`Defs.lean`](Papers/arxiv_2508_07004/Defs.lean)): Loop set `selfLoopSet`, canonical loop count `Digraph.loopCount` ($\sigma$), non-loop arc count `nonLoopArcCount` ($m$), 2-cycle count `twoCycleCount` ($c_2$), `IsAcyclicWithLoops`, `selfLoopDegree`, `IsSelfLoopBidegreed`, `toDigraphWithLoops`, `eigenvaluesC`, `spectralRadius`, `energy`, `looplessEnergy`, `deltaSigma`, `selfLoopComplement`, adjacency sum decomposition, and complement regularity.
- **`Papers.arxiv_2508_07004.ArcDeletion`** ([`ArcDeletion.lean`](Papers/arxiv_2508_07004/ArcDeletion.lean)): Perron–Frobenius theorems (`perron_frobenius_nonneg`, `perron_frobenius_pos`), integer rational roots (`exists_int_eq_of_isRoot_monic`), strong-component charpoly and spectrum factorization (`charpoly_adjMatrix_eq_prod_scc`, `eigenvaluesC_eq_sum_scc`), cycle-arc deletion (`cycleArcSubdigraph`, `charpoly_arc_deletion`, `invariants_arc_deletion`), trace moments, Schur Frobenius bound, and conjugate symmetry.
- **`Papers.arxiv_2508_07004.EnergyProperties`** ([`EnergyProperties.lean`](Papers/arxiv_2508_07004/EnergyProperties.lean)): First/second spectral moments (Lemma 3.1), zero/full-loop invariance (Lemma 3.2), positive-deviation energy formula (Proposition 3.3), real/imaginary quadratic bounds (Remark 3.4, Proposition 3.5, Corollary 3.6), and zero-energy characterization (Lemma 3.12).
- **`Papers.arxiv_2508_07004.ComponentEnergy`** ([`ComponentEnergy.lean`](Papers/arxiv_2508_07004/ComponentEnergy.lean)): Strong-component energy sum identity, loopless additivity, $2\sigma$ deviation bound (Proposition 3.8), necessary and sufficient subadditivity criteria with strict variants (Theorems 3.9–3.10, Remark 3.11), and Example 3.7 / Figure 1 (`exampleK2Plus`, `exampleC3TwoLoops`, `energy_exampleK2Plus_sum_exampleC3TwoLoops_lt`).
- **`Papers.arxiv_2508_07004.McClellandExtremal`** ([`McClellandExtremal.lean`](Papers/arxiv_2508_07004/McClellandExtremal.lean)): McClelland-type upper bound (`energy_le_mcclelland_bound`, `looplessEnergy_le_mcclelland`), canonical extremal models, sufficiency for all seven families (`energy_eq_mcclellandBound_of_isMcClellandExtremal`), and counterexamples to the paper's five-family list (`counterexample_mcclelland_full_isolated`, `counterexample_mcclelland_loop_and_three_cycle`).
- **`Papers.arxiv_2508_07004.McClellandBound`** ([`McClellandBound.lean`](Papers/arxiv_2508_07004/McClellandBound.lean)): Structural necessity analysis (`isMcClellandExtremal_of_energy_eq`) and repaired seven-family characterization (`energy_eq_mcclellandBound_iff`).
- **`PaperLib.LinearAlgebra.Matrix.GeometricSymmetrization`** ([`GeometricSymmetrization.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/GeometricSymmetrization.lean)): Reusable theory of `Matrix.geometricSymmetrization`, `Matrix.IsDiagSimilar`, Kolotilina's Perron root lower bound (`Matrix.perronRoot_geometricSymmetrization_le`), and irreducible equality rigidity (`Matrix.IsIrreducible.perronRoot_geometricSymmetrization_eq_iff_isDiagSimilar`).
- **`Papers.arxiv_2508_07004.SpectralRadiusBounds`** ([`SpectralRadiusBounds.lean`](Papers/arxiv_2508_07004/SpectralRadiusBounds.lean)): `(0, 1)` diagonal-similarity symmetry (Lemma 5.3), $\rho(D_S) \ge (c_2+\sigma)/n$ and equality characterization (Lemma 5.4), $E(D_S) \ge 2c_2/n$ with `Fin 2 ⊕ Fin 2` / `Fin 6` counterexamples and repaired `↔` characterization (Lemma 5.5), canonical extremal families (Corollary 5.6), and upper bound on $\rho$ with $K_n$ / $\widetilde{K_n}$ sharpness (Lemma 5.7).
- **`Papers.arxiv_2508_07004.ComplementBounds`** ([`ComplementBounds.lean`](Papers/arxiv_2508_07004/ComplementBounds.lean)): Spectral radius sum lower and upper bounds for $\rho(D_S) + \rho(\overline{D_S})$ (Lemma 5.11, generalized via $\delta_\sigma$ to all $\sigma \ge 0$), energy sum upper bound (Lemma 5.12), and sharpness witnesses.
- **`Papers.arxiv_2508_07004.RegularComplement`** ([`RegularComplement.lean`](Papers/arxiv_2508_07004/RegularComplement.lean)): Eigenvalues of $\overline{D_S}$ for regular digraphs (Lemma 5.10), exact energy sum formulas for $\sigma \ge n/2$ and $\sigma < n/2$ (Theorem 5.13), and complete analysis of $\overleftrightarrow{(K_{n,n-1})_S}$ (Example 5.14).

## Result Correspondence

| Source Item (`v4_Digraph_loop.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Section 1 (Introduction, lines 292–331) | `selfLoopSet`, `Digraph.loopCount`, `nonLoopArcCount`, `twoCycleCount`, `IsAcyclicWithLoops`, `selfLoopDegree`, `IsSelfLoopBidegreed`, `toDigraphWithLoops`, `isRegularOfDegree_toDigraphWithLoops_iff` | Faithful |
| Theorem 2.1 (Perron–Frobenius Theorem, lines 356–367) | `perron_frobenius_nonneg`, `perron_frobenius_pos` | Faithful |
| Lemma 2.2 (lines 369–373) | `exists_int_eq_of_isRoot_monic`, `exists_int_eq_of_isRoot_monic_real` | Faithful |
| Lemma 2.3 (lines 375–392) | `cycleArcSubdigraph`, `charpoly_arc_deletion`, `invariants_arc_deletion` | Faithful |
| Definition 2.4 (lines 395–403) | `energy`, `looplessEnergy` | Faithful |
| Lemma 3.1 (lines 413–424) | `sum_eigenvaluesC_eq_loopCount`, `sum_re_eigenvaluesC_eq_loopCount`, `sum_sq_eigenvaluesC_eq` | Faithful |
| Lemma 3.2 (lines 427–441) | `eigenvaluesC_eq_map_add_one_of_loopCount_eq_card`, `energy_eq_looplessEnergy_of_zero_or_full` | Faithful |
| Proposition 3.3 (lines 443–474) | `energy_eq_two_mul_sum_pos` | Faithful |
| Remark 3.4, Proposition 3.5, Corollary 3.6 (lines 477–517) | `sum_re_sq_sub_im_sq_eq`, `sum_re_sq_add_im_sq_le`, `sum_re_sq_le`, `sum_im_sq_le` | Faithful |
| Strong-component formula & Example 3.7 / Figure 1 (lines 519–609) | `eigenvaluesC_eq_sum_scc`, `energy_eq_sum_scc_of_isLoopless`, `exampleK2Plus`, `exampleC3TwoLoops`, `energy_exampleK2Plus_sum_exampleC3TwoLoops_lt` | Faithful |
| Proposition 3.8 (lines 612–652) | `abs_energy_sub_sum_scc_le` | Faithful |
| Theorems 3.9–3.10 & Remark 3.11 (lines 656–760) | `energy_le_sum_scc_of_weighted_globalPosCount_le`, `energy_lt_sum_scc_of_weighted_globalPosCount_lt`, `weighted_localPosCount_le_of_energy_le_sum_scc`, `weighted_localPosCount_lt_of_energy_lt_sum_scc`, `weighted_localPosCount_sub_le_weighted_globalPosCount_sub` | Faithful |
| Lemma 3.12 (lines 763–772) | `energy_eq_zero_iff_isAcyclicWithLoops` | Faithful |
| Theorem 4.1 (lines 782–914) | `energy_le_mcclelland_bound`, `energy_eq_mcclellandBound_iff`, `counterexample_mcclelland_full_isolated`, `counterexample_mcclelland_loop_and_three_cycle` | Repaired (see [Formalization Notes](#formalization-notes)) |
| Definitions 5.1–5.2 & Lemma 5.3 (lines 922–940) | `Matrix.geometricSymmetrization`, `Matrix.IsDiagSimilar`, `Matrix.perronRoot_geometricSymmetrization_le`, `Matrix.IsIrreducible.perronRoot_geometricSymmetrization_eq_iff_isDiagSimilar`, `isSymm_of_zero_one_isDiagSimilar_geometricSymmetrization` | Faithful |
| Lemma 5.4 (lines 944–985) | `spectralRadius_ge_twoCycleCount_add_loopCount_div`, `spectralRadius_eq_twoCycleCount_add_loopCount_div_iff` | Faithful |
| Lemma 5.5 (lines 988–1012) | `energy_ge_two_mul_twoCycleCount_div`, `energy_eq_two_mul_twoCycleCount_div_iff_bidegreed`, `counterexample_disconnected_bidegreed_energy_ne`, `counterexample_connected_bidegreed_energy_ne` | Repaired (see [Formalization Notes](#formalization-notes)) |
| Corollary 5.6 (lines 1015–1063) | `energy_toDigraphWithLoops_completeEquipartiteGraph_empty`, `energy_toDigraphWithLoops_top_empty`, `energy_toDigraphWithLoops_completeEquipartiteGraph_univ`, `energy_toDigraphWithLoops_top_univ`, `parameters_completeEquipartiteGraph_empty` | Faithful |
| Lemma 5.7 (lines 1066–1103) | `spectralRadius_le_upper_bound`, `spectralRadius_toDigraphWithLoops_top_empty_eq_upper_bound`, `spectralRadius_toDigraphWithLoops_top_univ_eq_upper_bound` | Faithful |
| Definition 5.8 (complement of $D_S$, lines 1106–1111) | `selfLoopComplement` | Faithful |
| Remark 5.9 & regularity observation (lines 1113–1124) | `deltaSigma`, `adjMatrix_selfLoopComplement_add_adjMatrix`, `isRegularOfDegree_selfLoopComplement` | Faithful |
| Lemma 5.10 (lines 1126–1147) | `eigenvaluesC_selfLoopComplement_of_isRegularOfDegree` | Faithful |
| Lemma 5.11 (lines 1151–1187) | `spectralRadius_add_selfLoopComplement_bounds`, `spectralRadius_add_selfLoopComplement_top_empty_eq_lower_bound` | Generalizes ($\sigma \ge 0$) |
| Lemma 5.12 (lines 1189–1216) | `energy_add_selfLoopComplement_le_sqrt`, `energy_add_selfLoopComplement_eq_sqrt_of_card_eq_one` | Faithful |
| Theorem 5.13 (lines 1218–1280) | `energy_add_selfLoopComplement_of_regular_ge_half`, `energy_add_selfLoopComplement_of_regular_lt_half`, `energy_add_selfLoopComplement_of_regular_ge_half_multiset`, `energy_add_selfLoopComplement_of_regular_lt_half_multiset` | Faithful |
| Example 5.14 (lines 1284–1324) | `loopedCompleteBipartite`, `eigenvaluesC_loopedCompleteBipartite`, `eigenvaluesC_selfLoopComplement_loopedCompleteBipartite`, `energy_add_selfLoopComplement_loopedCompleteBipartite`, `regSpec_loopedCompleteBipartite_spec` | Faithful |
