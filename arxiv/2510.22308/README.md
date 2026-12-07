# Corrections to Classical Matrix Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Corrections to Classical Matrix Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs* (`arXiv:2510.22308v1`, `2025-10-25`) by Anas A. Rahman, Daniel Munoz George, and James A. Mingo.

## Formalization Notes

Source version: Anas A. Rahman, Daniel Munoz George, and James A. Mingo, *Corrections to Classical Matrix Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs*, `arXiv:2510.22308v1` (dated `2025-10-25`, compiled source `AnnularPairings.tex`). All Lean declarations listed below reside in `namespace Papers.arxiv_2510_22308`.

### 1. Omitted `^δ` superscript in `\mathrm{NC}^\delta(n, -n)` (Section 1.2, Definition 5, line 317)

- **Source location**: `AnnularPairings.tex`, Section 1.2, line 317.
- **Note**: Line 317 defines the set $\mathrm{NC}^\delta(n, -n)$ as $\mathrm{NC}(\widetilde{1}_n)$ rather than $\mathrm{NC}^\delta(\widetilde{1}_n)$, omitting the $\delta$-symmetry condition (`IsDeltaSymmetric`) introduced four lines earlier at line 313. Under $\mathrm{NC}_2(\widetilde{1}_n)$ without $\delta$-symmetry, pairings with $(-r, r)$ cycles remain admissible, breaking the bijection $\varphi_1 : b_1(n) \to \mathrm{NC}_2^\delta(n, -n)$ of Proposition 5 (`\label{prop5}`, line 476), whose proof (lines 486–495) uses the $\delta$-symmetry conditions.
- **Counterexample witness (`Noncrossing.lean`)**: `Papers.arxiv_2510_22308.erratum1Witness` ($\tau_0 = (1, -1)(2, -2)$ on $\pm[2]$) satisfies `erratum1Witness_mem_ncPairingSet` (`erratum1Witness ∈ ncPairingSet (tildeOne 2)`), fails `IsDeltaSymmetric` (`erratum1Witness_notMem_ncPairingSymAnnular`), and has `erratum1Witness * tau0 2 = 1` (`erratum1Witness_mul_tau0`), which is the identity rather than a fixed-point-free involution.
- **Amended formalization**: `Papers.arxiv_2510_22308.ncSymAnnular n := ncDeltaSet n (tildeOne n)` and `Papers.arxiv_2510_22308.ncPairingSymAnnular n := ncDeltaPairingSet n (tildeOne n)` in `Noncrossing.lean`, giving the Proposition 5 bijection `Papers.arxiv_2510_22308.nonorientableGenusOneEquivSymAnnular` in `GaussianBijections.lean`.

### 2. Strict upper bound `v < n` vs. `v ≤ n` in Klein bottle annular pairings (Section 2.3, Definition 9 & Proposition 7, lines 638, 647, 817)

- **Source location**: `AnnularPairings.tex`, Section 2.3 (`\label{def9}`, lines 638, 647; proof of `\label{prop7}`, line 817).
- **Note**: Definition 9 restricts the Klein bottle slices $\mathrm{NC}_{2,u,v}^{\mathrm{K}}(n)$ and their union $\mathrm{NC}_2^{\mathrm{K}}(n)$ to $1 \le u < v < n$, excluding $v = n$. For any $\tau_1 \in b_2(n)$ whose minimal positive index $u \in [n]$ with $\tau_1(u) \in [n]$ satisfies $\tau_1(u) = n$, the image $\tau_1 \tau_0$ maps $u \mapsto -n$, which lies in the $v = n$ slice $(u, n)$ omitted by $v < n$. (Notice that $\widetilde{1}_{n,u,n}$ reduces coherently under the paper's convention $(v, 0) \equiv (v, -n)$ at line 644, giving $\widetilde{1}_{n,u,n} = (u, 1-n)(n, 1-u)\widetilde{1}_n$.)
- **Counterexample witness (`GaussianBijections.lean`)**: On $n = 4$, `Papers.arxiv_2510_22308.erratum2Witness` ($\tau_1 = (1, 4)(-1, -4)(2, 3)(-2, -3)$) satisfies `erratum2Witness_mem_nonorientableRibbonGraphs` ($\tau_1 \in b_2(4)$), yet `erratum2Witness_mul_tau0_notMem_ncKleinPairingLiteral` proves `erratum2Witness * tau0 4 ∉ ncKleinPairingLiteral 4`, yielding the strict cardinality gap `card_nonorientableRibbonGraphs_two_four_gt_literal` ($|\mathrm{NC}_{2}^{\mathrm{K,lit}}(4)| < |b_2(4)|$, specifically $2 < 4$).
- **Amended formalization**: `Papers.arxiv_2510_22308.ncKleinPairing n` indexes over all `u < v` in `Fin n` (corresponding to $1 \le u < v \le n$), with `Papers.arxiv_2510_22308.nonorientableGenusTwoEquivKlein` establishing `b₂(n) ≃ ncKleinPairing n` and `card_nonorientableRibbonGraphs_two`.

### 3. Strict upper bound `v < 2n` and notation typos in bipartite annular pairings (Section 3.1, Definition 12 & Proposition 8, lines 925, 928, 930, 931, 941)

- **Source location**: `AnnularPairings.tex`, Section 3.1 (Definition 12, lines 925–932; Proposition 8, lines 936–943).
- **Discrepancies**:
  1. Definition 12 inherits $1 \le u < v < n$ from Definition 9 (`v < 2n` when evaluated at $2n$ in Proposition 8), again omitting the $v = 2n$ slice of $\widetilde{\mathrm{NC}}_2^{\mathrm{K},p}(2n)$.
  2. Lines 928 and 930 print $\pi \in \mathrm{NC}_{2,u,v}^{\mathrm{T},p}(n)$ and $\pi \in \mathrm{NC}_{2,u,v}^{\mathrm{K},p}(n)$ on the right-hand side instead of $\pi \in \mathrm{NC}_{2,u,v}^{\mathrm{T}}(n)$ and $\pi \in \mathrm{NC}_{2,u,v}^{\mathrm{K}}(n)$.
- **Counterexample witness (`BipartitePairings.lean`)**: For $n = 3, p = 1$ ($2n = 6$), `Papers.arxiv_2510_22308.erratum3Witness` ($(1, -4)(-1, 4)(2, 6)(-2, -6)(3, 5)(-3, -5)$) lies in $\widetilde{b}_{2,1}(3)$ (`erratum3Witness_mem_bipartiteNonorientableRibbonGraphs`), its image `erratum3Witness * tau0 6` lies in the $u = 2, v = 6 = 2n$ slice (`erratum3Witness_mul_tau0_mem_ncBipartiteKleinPairingSlice`), and `erratum3Witness_mul_tau0_notMem_ncBipartiteKleinPairingLiteral` + `card_bipartiteNonorientableRibbonGraphs_two_three_gt_literal` prove $|\widetilde{\mathrm{NC}}_{2}^{\mathrm{K,lit},1}(6)| = 2 < 3 = |\widetilde{b}_{2,1}(3)|$.
- **Amended formalization**: `Papers.arxiv_2510_22308.ncBipartiteKleinPairing p n` extends the union to `u < v` in `Fin (2 * n)` ($1 \le u < v \le 2n$) and builds directly on `ncTorusPairingSlice` and `ncKleinPairingSlice`, establishing `Papers.arxiv_2510_22308.bipartiteNonorientableGenusTwoEquivKlein` (`b̃_{2,p}(n) ≃ ncBipartiteKleinPairing p n`).

### 4. Annular permutation definitions and Proposition 9 maps (Section 3.2, Definition 13 & Proposition 9, lines 980–999)

- **Source location**: `AnnularPairings.tex`, Section 3.2 (Definition 13, lines 980–990; Proposition 9, lines 991–999).
- **Discrepancies**:
  1. **Missing fixed-point-free guard on $\tau_0 \pi$ in $\mathrm{NC}^{\delta,p}(n, -n)$ and $\mathrm{NC}^{\mathrm{K},p}(n)$ (lines 983, 987–988)**: For general permutations (unlike involutions in $\cP_2(\pm n)$), `IsDeltaSymmetric` forbids $2$-cycles $(-r, r)$ but allows $4^+$-cycles containing steps $\pi(r) = -r$, so $\tau_0 \pi$ can have fixed points even though Definition 11 requires $\tau_0 \tau_1$ to be fixed-point-free for every $\tau_1 \in \widehat{b}_{k,p}(n)$.
  2. **Inverse vs. forward map $\pi(u) = -v$ vs. $\pi^{-1}(u) = -v$ in $\mathrm{NC}^{\mathrm{K},p}(n)$ (lines 987–988)**: Under $\pi = \tau_1^{-1}$, the minimal hypermap condition $\tau_1(u) = -v$ with $\tau_1(a) \in [n]$ for $a < u$ translates to $\pi^{-1}(u) = -v$ (matching the line-988 condition $\pi^{-1}(a) \in [n]$), whereas line 987 prints $\pi(u) = -v$.
  3. **Strict upper bound $v < n$ in $\mathrm{NC}^{\mathrm{K},p}(n)$ (line 987)**: Restricting the union to $1 \le u < v < n$ omits $v = n$ (including Figure 14 at $n = 3$, where `fig14Hypermap⁻¹` has $u = 2, v = 3 = n$).
  4. **Bijections $\widehat{\varphi}_1, \widehat{\varphi}_2$ in Proposition 9 (lines 994–998)**: Proposition 9 prints $\tau_1 \mapsto \tau_1 \tau_0$ (carried over from the ribbon-graph involutions in Propositions 5 and 7). For hypermaps $\tau_1 \in \widehat{b}_{k,p}(n)$ satisfying $\tau_0 \tau_1 \tau_0 = \tau_1^{-1}$ without $\tau_1^2 = 1$, right multiplication by $\tau_0$ generally violates both $\delta$-symmetry and cycle count, whereas $\tau_1 \mapsto \tau_1^{-1}$ matches Definition 13 (`\pi^{-1}(u) = v`, `\pi^{-1}(a) \in ...`).
- **Counterexample witnesses (`HypermapBijections.lean`)**:
  - `erratum3SymWitness` ($(1, -1, -4, 4)(2, 3, -3, -2) \in \mathrm{NC}^{\delta,1,\mathrm{lit}}(4, -4)$) and `erratum3KleinNoFixWitness` ($(1, -1, 2, -2)(3, 4, -4, -3)$) have fixed points under `tau0 4 * π` (`card_nonorientableHypermaps_one_four_lt_literal`, `card_nonorientableHypermaps_two_four_lt_withoutNoFixpoint`).
  - `erratum3Prop9B1Witness * tau0 2` has $1 \ne 2$ cycles (`erratum3Prop9B1Witness_mul_tau0_notMem_ncSymAnnularP_literal`), `fig12Hypermap * tau0 3` has $2$-cycle $(2, -2)$ (`fig12Hypermap_mul_tau0_notMem_ncSymAnnularP_literal`), and `fig14Hypermap * tau0 3` has $3 \ne 2$ cycles (`fig14Hypermap_mul_tau0_notMem_ncKleinPerm`).
  - `erratum3KleinPiUWitness⁻¹` (`erratum3KleinPiUWitness_inv_mem_upperLiteral`, `erratum3KleinPiUWitness_inv_notMem_literal`) separates $\pi^{-1}(u) = -v$ from $\pi(u) = -v$ even for $v < n$.
  - `fig14Hypermap⁻¹` separates $1 \le u < v \le n$ from $1 \le u < v < n$ (`card_ncKleinPermNoFixpointUpperLiteral_one_three_lt`).
- **Amended formalization**: `ncSymAnnularP` and `ncKleinPerm` in `AnnularPermutations.lean`, and `nonorientableHypermapsGenusOneEquivSymAnnularP` and `nonorientableHypermapsGenusTwoEquivKleinP` in `HypermapBijections.lean`.

### 5. Non-injectivity of cycle-to-partition forgetting on annular permutations with through-blocks (Section 3.2, Remark, lines 1001–1003)

- **Source location**: `AnnularPairings.tex`, Section 3.2, Remark (lines 1001–1003).
- **Note**: The Remark states that non-crossing annular permutations need not record their cycle orderings because "our non-crossing annular permutations are precisely equivalent to non-crossing annular partitions." While cycle ordering is uniquely determined by the underlying partition for disk non-crossing permutations (`NC(n)`) and whenever $\gamma$ is a single cycle (`#(\gamma) = 1`, proved in `injOn_permToFinpartition_ncDisk` and `injOn_permToFinpartition_ncSet_of_orbitCount_eq_one`), distinct annular permutations with a through-block visiting both boundary circles can induce the exact same partition.
- **Counterexample witnesses (`HypermapBijections.lean`)**:
  - Torus (`n = 4, p = 1`): the distinct $4$-cycles `remarkTorusWitness1` ($(1, 3, 4, 2)$) and `remarkTorusWitness2` ($(1, 4, 3, 2)$) both belong to `ncTorusPermSlice 1 4 0 1` ($\subseteq \mathrm{NC}^{\mathrm{T},1}(4)$) and induce the same single-block partition (`permToFinpartition_remarkTorusWitness_eq`, `not_injOn_permToFinpartition_ncTorusPermSlice`, `not_injOn_permToFinpartition_ncTorusPerm`).
  - Klein bottle (`n = 4, p = 1`): the distinct permutations `remarkKleinWitness1` and `remarkKleinWitness2` both belong to `ncKleinPerm 1 4` and induce the same partition (`permToFinpartition_remarkKleinWitness_eq`, `not_injOn_permToFinpartition_ncKleinPerm`).

## Source & Attribution

- **Title**: *Corrections to Classical Matrix Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs*
- **Author(s)**: Anas A. Rahman, Daniel Munoz George, James A. Mingo
- **Copyright**: Copyright © 2025 Anas A. Rahman, Daniel Munoz George, James A. Mingo (retained under CC BY 4.0).
- **Source**: [arXiv:2510.22308v1](https://arxiv.org/abs/2510.22308v1) (`https://arxiv.org/abs/2510.22308`, `arXiv:2510.22308v1`, dated `2025-10-25`; `arXiv math.CO (2025)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), `https://creativecommons.org/licenses/by/4.0/`, legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2510_22308.lean`, `Papers/arxiv_2510_22308/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2510.22308v1` (`AnnularPairings.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2510_22308` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:

- **Random matrix ensembles and Isserlis–Wick expansion**: Lebesgue probability measures and densities for real/complex Ginibre (`Ginibre.lean`) and GOE/GUE/LOE/LUE (`Ensembles.lean`), Gaussian entry-product moment sums (Isserlis–Wick), and trace-power integrability.
- **Non-crossing partitions and annular pairings**: the refinement lattice join on finite partitions (`instLatticeFinpartition`), the partition–permutation correspondence, relative non-crossing permutations and pairings `NC(γ)`, `NC₂(γ)`, the hypermap Euler inequality, `δ`-symmetry (`NC^δ(n, -n)`), and concrete pairing examples (`Noncrossing.lean`).
- **Combinatorial maps, ribbon graphs, and cellular surfaces**: combinatorial maps (`IsCombinatorialMap`), orientable (`a_g(n)`) and non-orientable (`b_k(n)`) ribbon graphs, Catalan numbers at genus `0`, cellular surface realizations (`TauCeti.SurfaceModel`) verifying orientability and genus formulas (`RibbonGraphs.lean`), the Gaussian bijections `b₁(n) ≃ NC₂^δ(n, -n)`, `a₁(n) = NC₂^T(n)`, and `b₂(n) ≃ NC₂^K(n)` (`GaussianBijections.lean`), and GUE/GOE genus and terminating `1/N` and `1/N²` asymptotic expansions (`GueMoments.lean`, `GaussianMoments.lean`).
- **Bipartite ribbon graphs, hypermaps, annular permutations, and Laguerre moments**: black/white quarter-edge partitions, bipartite ribbon graphs (`ã_{g,p}(n)`, `b̃_{k,p}(n)`) and combinatorial hypermaps (`â_{g,p}(n)`, `b̂_{k,p}(n)`) with their bijections (`Hypermaps.lean`), bipartite annular pairing bijections (`BipartitePairings.lean`), non-crossing annular permutation sets, minimal-odd-cut parity lemmas, and hypermap bijections (`AnnularPermutations.lean`, `HypermapBijections.lean`), and LUE/LOE genus and terminating `1/N` and `1/N²` asymptotic expansions (`LueMoments.lean`, `BipartiteMatchings.lean`, `LaguerreMoments.lean`).

Explicit domain guards and amended statements:

- The genus expansions in `GueMoments.lean`, `GaussianMoments.lean`, `LueMoments.lean`, and `LaguerreMoments.lean` carry the explicit hypothesis `0 < n` (the `n = 0` identity `E[Tr(M^0)] = N` is proved separately as `gueMoment_zero`, `goeMoment_zero`, `lueMoment_zero`, and `loeMoment_zero`, since the permutation encoding on `Fin 0` is empty); normalized `N ^ (-n/2)` and `N ^ (-n)` expansions apply for `N ≠ 0` (`Filter.atTop`).
- Several formal statement discrepancies in `arXiv:2510.22308v1` (such as `1 ≤ u < v < n` vs. `1 ≤ u < v ≤ n` in the Klein bottle pairing/permutation unions, `tau0 n * π` fixed-point freeness for non-involutions, `τ₁ ↦ τ₁⁻¹` vs. `τ₁ ↦ τ₁ * tau0 n` on non-orientable hypermaps, and through-block cycle-order non-injectivity on the annulus) are formalized with concrete Lean counterexample witnesses and repaired bijections; see `## Formalization Notes`.

## Module Map

| Source Section (`AnnularPairings.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1.1 Ginibre ensembles (Def. 1, Rmk. 1) | [`Ginibre.lean`](Papers/arxiv_2510_22308/Ginibre.lean) | `realGinibreMeasure`, `complexGinibreMeasure`, `realGinibreMeasure_eq_withDensity`, `complexGinibreMeasure_eq_withDensity` |
| §1.1 Matrix ensembles & Isserlis–Wick (Def. 1, Thm. 1) | [`Ensembles.lean`](Papers/arxiv_2510_22308/Ensembles.lean) | `goeMeasure`, `gueMeasure`, `loeMeasure`, `lueMeasure`, `isserlis_multivariateGaussian_zero_pairing` |
| §1.2 Non-crossing annular pairings (Defs. 2–5, Rmks. 3–4, Ex. 1) | [`Noncrossing.lean`](Papers/arxiv_2510_22308/Noncrossing.lean) | `IsNoncrossingWrt`, `hypermap_euler_ineq`, `IsDeltaSymmetric`, `ncSymAnnular`, `ncPairingSymAnnular` |
| §2 Combinatorial maps & surfaces (Def. 6, Ex. 2, Def. 7, Rmk. 2, Lem. 1) | [`RibbonGraphs.lean`](Papers/arxiv_2510_22308/RibbonGraphs.lean) | `IsCombinatorialMap`, `orientableRibbonGraphs`, `nonorientableRibbonGraphs`, `ribbonSurfaceModel` |
| §2.1–2.3 Gaussian bijections (Props. 5–7, Defs. 8–9) | [`GaussianBijections.lean`](Papers/arxiv_2510_22308/GaussianBijections.lean) | `nonorientableGenusOneEquivSymAnnular`, `orientableGenusOneEquivTorus`, `nonorientableGenusTwoEquivKlein` |
| §1.1 & §2.2 GUE moments (Prop. 1, `1/N²`) | [`GueMoments.lean`](Papers/arxiv_2510_22308/GueMoments.lean) | `gueMoment`, `gueMoment_genus_expansion`, `isBigO_gueMoment_sub_leading`, `isBigO_normalized_scaled_gueMoment_sub_leading` |
| §1.1, §2.1 & §2.3 GOE moments (Prop. 2, `1/N`, `1/N²`) | [`GaussianMoments.lean`](Papers/arxiv_2510_22308/GaussianMoments.lean) | `goeMoment`, `goeMoment_genus_expansion`, `isBigO_goeMoment_sub_order_one`, `isBigO_goeMoment_sub_order_two` |
| §3 Bipartite ribbon graphs & hypermaps (Defs. 10–11, Lem. 3) | [`Hypermaps.lean`](Papers/arxiv_2510_22308/Hypermaps.lean) | `bipartiteOrientableRibbonGraphs`, `bipartiteNonorientableRibbonGraphs`, `bipartiteOrientableEquivHypermap`, `bipartiteNonorientableEquivHypermap` |
| §3.1 Bipartite annular pairings (Def. 12, Prop. 8, Rmk.) | [`BipartitePairings.lean`](Papers/arxiv_2510_22308/BipartitePairings.lean) | `ncBipartiteTorusPairing`, `ncBipartiteSymAnnular`, `ncBipartiteKleinPairing`, `bipartiteNonorientableGenusTwoEquivKlein` |
| §3.2 Annular permutations & minimal-odd-cut parity (Def. 13) | [`AnnularPermutations.lean`](Papers/arxiv_2510_22308/AnnularPermutations.lean) | `ncSymAnnularP`, `ncTorusPerm`, `ncKleinPerm`, `exists_min_even_crossing_lt_of_mem_bipartiteOrientable`, `exists_even_pos_of_mem_bipartiteNonorientable` |
| §3.2 Hypermap bijections & Remark (Prop. 9, Rmk., Figs. 12–14) | [`HypermapBijections.lean`](Papers/arxiv_2510_22308/HypermapBijections.lean) | `orientableHypermapsGenusOneEquivTorusP`, `nonorientableHypermapsGenusOneEquivSymAnnularP`, `nonorientableHypermapsGenusTwoEquivKleinP` |
| §1.1 & §3 LUE moments (Prop. 3, `1/N²`) | [`LueMoments.lean`](Papers/arxiv_2510_22308/LueMoments.lean) | `lueMoment`, `bipartiteOrientableMatchingEquivPerm`, `lueMoment_genus_expansion`, `lueMoment_asymptotic_expansion` |
| §1.1 & §3 LOE bipartite matchings | [`BipartiteMatchings.lean`](Papers/arxiv_2510_22308/BipartiteMatchings.lean) | `bipHalfEquiv`, `bipartiteTau1OfMatching`, `bipartiteTau1EquivMatching` |
| §1.1 & §3 LOE moments (Prop. 4, `1/N`, `1/N²`) | [`LaguerreMoments.lean`](Papers/arxiv_2510_22308/LaguerreMoments.lean) | `loeMoment`, `loeMoment_genus_expansion`, `loeMoment_asymptotic_expansion_one_div_N`, `loeMoment_asymptotic_expansion_one_div_N_sq` |
| Umbrella export | [`../arxiv-2510.22308.lean`](Papers/arxiv_2510_22308/) | Re-exports all 14 submodules |
