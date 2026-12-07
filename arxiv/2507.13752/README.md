# On the Local Metric Dimension of $K_5$-Free Graphs (`arXiv:2507.13752`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ali Ghalavand and Xueliang Li, *"On the local metric dimension of $K_5$-free graphs"* (`arXiv:2507.13752v2`, submitted `2025-11-17`; compiled TeX source `DA18483R1.tex`).

## Source & Attribution

- **Title**: *On the local metric dimension of $K_5$-free graphs*
- **Author(s)**: Ali Ghalavand, Xueliang Li
- **Copyright**: Copyright © 2025 Ali Ghalavand, Xueliang Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.13752 (`arXiv:2507.13752v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2507_13752/` and the companion conjecture module in `PaperLib` are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized theorems.

All results are stated on the shared canonical graph theory definitions in `Mathlib` and `PaperLib`:
- `SimpleGraph.localMetricDim`, `SimpleGraph.IsLocalMetricGenerator` (`PaperLib.Combinatorics.SimpleGraph.LocalFractionalMetric`)
- `SimpleGraph.localAdjMetricDim`, `SimpleGraph.IsLocalAdjMetricGenerator` (`PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.Basic`)
- `SimpleGraph.localMetricDim_le_half_card_of_cliqueNum_eq_three` (`PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.CliqueBounds`)
- `SimpleGraph.LocalMetricDimCliqueConjecture`, `SimpleGraph.localMetricDim_le_cliqueConjectureBound_of_cliqueNum_eq_three` (`PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.Conjectures`)
- `SimpleGraph.joinCliqueUnion` (`PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin`)
- `SimpleGraph.IsStraightLinePlanar`, `SimpleGraph.IsTopologicallyPlanar` (`PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring`)

Three minor source discrepancies in `DA18483R1.tex` (a boundary failure in literal step `(5.2)`, an index typo in `(3.4)`, and the `t = 1` boundary of the `t K_3 + K_1` sharpness claim) are documented and formally verified in [Formalization Notes](#formalization-notes), [`Errata.lean`](Papers/arxiv_2507_13752/Errata.lean), and [`Sharpness.lean`](Papers/arxiv_2507_13752/Sharpness.lean).

## Main Formalized Results

1. **Main Bound (Theorem 1.2, `DA18483R1.tex:107-109`)** — [`MainTheorem.lean`](Papers/arxiv_2507_13752/MainTheorem.lean):
   - `Papers.arxiv_2507_13752.localMetricDim_le_two_thirds_of_cliqueNum_eq_four`: for every finite connected simple graph `G` with `5 ≤ Fintype.card V` and `G.cliqueNum = 4`, `G.localMetricDim ≤ Nat.floor ((2 / 3 : ℝ) * (Fintype.card V : ℝ))`.
   - `Papers.arxiv_2507_13752.three_mul_localMetricDim_le_two_mul_card_of_cliqueNum_eq_four`: cleared-denominator form `3 * G.localMetricDim ≤ 2 * Fintype.card V`.
   - `Papers.arxiv_2507_13752.localMetricDim_le_two_thirds_of_cliqueFree_five` and `localAdjMetricDim_le_two_thirds_of_cliqueFree_five`: sharper $K_5$-free versions (`G.CliqueFree 5`, `5 ≤ Fintype.card V`).
2. **Resolution of Conjecture 1.1 for `3 ≤ ω(G) ≤ 4` (`DA18483R1.tex:54, 91-95, 103-105`)**:
   - The open conjecture of Ghalavand–Henning–Tavakoli (2023, Conjecture 2) is defined universe-polymorphically as `SimpleGraph.LocalMetricDimCliqueConjecture` in [`Conjectures.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/LocalMetricDimension/Conjectures.lean).
   - `Papers.arxiv_2507_13752.localMetricDim_le_cliqueConjectureBound_of_cliqueNum_eq_four` and `localMetricDim_le_cliqueConjectureBound_of_cliqueNum_le_four` prove `(G.localMetricDim : ℝ) ≤ (((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1)) * (Fintype.card V : ℝ)` whenever `G.Connected`, `3 ≤ G.cliqueNum ≤ 4`, and `G.cliqueNum + 1 ≤ Fintype.card V`, combining the $\omega(G) = 3$ bound (imported from `PaperLib`) with Theorem 1.2. (The $\omega(G) = 2$ upper bound $\frac{2}{5}n(G)$ of Abrishami et al. 2022 and $\omega(G) = 3$ citation of Ghalavand–Klavžar–Li 2025 appear in Section 1 as cited prior literature.)
3. **Planar Sharpness (`DA18483R1.tex:111`)** — [`Sharpness.lean`](Papers/arxiv_2507_13752/Sharpness.lean):
   - `Papers.arxiv_2507_13752.sharpness_planar_cliqueNum_eq_four`: for every `t ≥ 2`, `fanTriangles t := joinCliqueUnion 1 (fun _ : Fin t ↦ 3)` ($t K_3 + K_1$) is connected, straight-line planar, has `cliqueNum = 4` and order `3 * t + 1 ≥ 5`, and attains `G.localMetricDim = 2 * t = Nat.floor ((2 / 3 : ℝ) * (Fintype.card _ : ℝ))`.
   - `Papers.arxiv_2507_13752.localMetricDim_fanTriangles_one`: boundary witness `t = 1` (`fanTriangles 1 ≃g K_4`), which has order `4 < 5` and `localMetricDim = 3 ≠ ⌊(2 / 3) * 4⌋ = 2`, illustrating why `n(G) ≥ 5` (`t ≥ 2`) is required.
4. **Sequential Greedy Decomposition & Five Processes (`DA18483R1.tex:114-362`)**:
   - [`Basic.lean`](Papers/arxiv_2507_13752/Basic.lean): model graphs $H_1, \dots, H_6$ (Figure 1), degree profiles, $K_m$/$P_3$ induced-subgraph bridges, and maximum vertex-disjoint packings.
   - [`Decomposition.lean`](Papers/arxiv_2507_13752/Decomposition.lean): sequential greedy decomposition `GreedyDecomp`, vertex partition $V_1, \dots, V_7$, and structural properties `(I)–(VII)`.
   - [`FiveProcesses.lean`](Papers/arxiv_2507_13752/FiveProcesses.lean): interaction sets $\tau_{i,4}$, repaired and literal Processes 1–5, cluster cover invariants, and `3 * S.card ≤ 2 * Fintype.card V`.
5. **Formal Errata Analysis** — [`Errata.lean`](Papers/arxiv_2507_13752/Errata.lean), [Formalization Notes](#formalization-notes):
   - `Papers.arxiv_2507_13752.literal_process5_not_two_thirds_bound` and `exists_literal_vs_repaired_witness`: formal `7`-vertex counterexample demonstrating that literal step `(5.2)` (`S = S ∪ V_7`) exceeds `(2/3)|V|` under every greedy decomposition, whereas omitting `V_7` resolves every edge and satisfies `3 * |S| ≤ 2 * |V|`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2507_13752
lake exe axioms --module Papers.arxiv_2507_13752
```

## Formalization Notes

Formalization notes for Ali Ghalavand and Xueliang Li, *"On the local metric dimension of $K_5$-free graphs"* (`arXiv:2507.13752v2`, submitted `2025-11-17`; compiled TeX source `DA18483R1.tex`).

### 1. Boundary Discrepancy in Literal Step `(5.2)` (`DA18483R1.tex:351, 361`)

- **Compiled text**: Line 351 (`DA18483R1.tex:351`, under Process 5) states:
  > *(5.2) If $i > |\mathcal{H}_6(G)|$, then set $S = S \cup \mathcal{H}_7(G)$, return $S$, and end the process. Otherwise, proceed to (5.3).*
  Line 361 then claims that the returned subset $S$ satisfies $|S| \leq \frac{2}{3} n(G)$.
- **Discrepancy**: Including the remaining isolated vertex set $V_7 = \bigcup \mathcal{H}_7(G)$ in $S$ adds vertices that need not participate in any resolving pair (since $G[V_7]$ has no edges, proved in `Papers.arxiv_2507_13752.GreedyDecomp.adj_v7_false`), and can violate $|S| \leq \frac{2}{3} n(G)$ even when all standing hypotheses of Theorem 1.2 hold (`G` finite, simple, connected, $n(G) \geq 5$, $\omega(G) = 4$, and $K_5$-free).
- **Formal counterexample (under standard Lean axioms)**:
  In [`Errata.lean`](Papers/arxiv_2507_13752/Errata.lean), `Papers.arxiv_2507_13752.counterexampleGraph52` defines the $7$-vertex graph consisting of a $4$-clique $\{0, 1, 2, 3\}$ together with three pendant leaves $\{4, 5, 6\}$ adjacent only to vertex $0$:
  - `Papers.arxiv_2507_13752.counterexampleGraph52_standing` proves `Connected`, `5 ≤ Fintype.card (Fin 7)`, `cliqueNum = 4`, and `CliqueFree 5`.
  - `Papers.arxiv_2507_13752.literal_process5_not_two_thirds_bound` proves that for **every** sequential greedy decomposition `d` of `counterexampleGraph52` and **every** literal `(5.2)` output `S_lit`, one has `S_lit.card = 5`, violating both `3 * S_lit.card ≤ 2 * Fintype.card (Fin 7)` (`15 > 14`) and `(S_lit.card : ℝ) ≤ (2 / 3 : ℝ) * 7`.
- **Sharp repair**: Omit $\mathcal{H}_7(G)$ in step `(5.2)`, returning `S = S_3 ∪ process4Set d ∪ process5Core d ⊆ V \ V_7` (`IsRepairedFiveProcessResult` in [`FiveProcesses.lean`](Papers/arxiv_2507_13752/FiveProcesses.lean)). Then:
  - `IsRepairedFiveProcessResult.three_mul_card_le_two_mul_card` proves `3 * S.card ≤ 2 * Fintype.card V` in full generality;
  - `repaired_isLocalAdjMetricGenerator` ([`MainTheorem.lean`](Papers/arxiv_2507_13752/MainTheorem.lean)) proves that `S` remains a valid local adjacency resolving set for `G` (since $V_7$ is independent and edges from $V_7$ to earlier levels are resolved within those levels);
  - `exists_literal_vs_repaired_witness` ([`Errata.lean`](Papers/arxiv_2507_13752/Errata.lean)) exhibits both a repaired set with `|S| = 3 ≤ (2 / 3) * 7` and a literal output with `|S_lit| = 5 > (2 / 3) * 7` on the same decomposition.

### 2. Typographical Subgraph Label in Step `(3.4)` (`DA18483R1.tex:310`)

- **Compiled text**: Line 310 (`DA18483R1.tex:310`, under Process 3) reads:
  > *(3.4) If $|\tau_{3,4}(H_i^3, \mathcal{X})| = 1$ and $\tau_{3,4}(H_i^2, \mathcal{X}) = \{X_1\}$, then ...*
- **Note and repair**: Inside the $3^{\mathrm{rd}}$ process (iterating over copies $H_i^3 \in \mathcal{H}_3(G)$, as used consistently in the first clause of `(3.4)` and in lines 313–315), the superscript in $\tau_{3,4}(H_i^2, \mathcal{X})$ is a typographical slip for $H_i^3$. `Papers.arxiv_2507_13752.StepH3` in [`FiveProcesses.lean`](Papers/arxiv_2507_13752/FiveProcesses.lean) consistently uses `H : graphH 2 ↪g G` (`H_i^3`) throughout `(3.4)`.

### 3. Boundary Case `t = 1` in the `t K_3 + K_1` Sharpness Construction (`DA18483R1.tex:111`)

- **Compiled text**: Line 111 (`DA18483R1.tex:111`) states:
  > *For any positive number $t$, let $G = tK_3 + K_1$. ... It is easy to observe that $\omega(G) = 4$ and $\dim_l(G) = \lfloor \frac{2}{3}n(G) \rfloor$. Therefore, there are infinitely many planar graphs $G$ such that $\omega(G) = 4$ and $\dim_l(G) = \left\lfloor \frac{2}{3}n(G) \right\rfloor$.*
- **Boundary counterexample (`t = 1`)**: For $t = 1$, $G = 1 K_3 + K_1 \cong K_4$ has $n(G) = 4 < 5$ and $\omega(G) = 4$, but $\dim_l(K_4) = 3 \ne \lfloor \frac{8}{3} \rfloor = 2$. In [`Sharpness.lean`](Papers/arxiv_2507_13752/Sharpness.lean), `Papers.arxiv_2507_13752.fanTrianglesOneIsoTop` and `Papers.arxiv_2507_13752.localMetricDim_fanTriangles_one` prove unconditionally under standard Lean axioms that `(fanTriangles 1).localMetricDim = 3` and `(fanTriangles 1).localMetricDim ≠ Nat.floor ((2 / 3 : ℝ) * (Fintype.card _ : ℝ))`.
- **Sharp repair**: Requiring `2 ≤ t` (equivalently `5 ≤ n(G)`, matching Theorem 1.2) restores equality: `Papers.arxiv_2507_13752.sharpness_planar_cliqueNum_eq_four` proves that for every `t ≥ 2`, `fanTriangles t` is connected, straight-line planar, has `cliqueNum = 4`, `5 ≤ 3 * t + 1`, and `localMetricDim = 2 * t = ⌊(2 / 3) * n(G)⌋`, preserving the infinite planar sharpness family.
