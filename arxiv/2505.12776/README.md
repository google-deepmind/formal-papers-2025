# Independent Set Enumeration in King Graphs by Tensor Network Contractions (`arXiv:2505.12776v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kai Liang, *Independent Set Enumeration in King Graphs by Tensor Network Contractions* (`arXiv:2505.12776v2`, `O4_til.tex`, revision dated 2025-06-23 per the revision note at `O4_til.tex:216` and `SOURCE_LICENSE.txt`).

## Formalization Notes

The notes below record mathematical statement discrepancies encountered while formalizing Kai Liang, *Independent Set Enumeration in King Graphs by Tensor Network Contractions* (`arXiv:2505.12776v2`, `O4_til.tex`, dated 2025-06-23). Each item below cites the compiled location in `O4_til.tex` and is accompanied by a verified counterexample and adjusted formulation in Lean 4.

### 1. Omitted Width-2 Merged Tiles in $\mathcal{T}^{(2)}$ (`O4_til.tex:317`, Section 2.1)

- **Source statement**: In Section 2.1 (`O4_til.tex:317`), the explicit expansion of the width-2 horizontally merged tile set $\mathcal{T}^{(2)}$ lists $6$ tiles:
  `[wangUnitTile, wangUnitTile]`, `[wangUnitTile, wangLeftTile]`, `[wangLeftTile, wangTopRightTile]`, `[wangLeftTile, wangKingTile]`, `[wangKingTile, wangUnitTile]`, and `[wangTopRightTile, wangUnitTile]`.
- **Discrepancy and counterexample**: By definition (`O4_til.tex:313`), $\mathcal{T}^{(l)}$ comprises all horizontal splicings of $l$ tiles from $\mathcal{T}$ with matching interior horizontal edge labels. Because `wangKingTile.right = .sharp`, `wangTopRightTile.right = .sharp`, and `wangLeftTile.left = .sharp`, the two additional pairs `![wangKingTile, wangLeftTile]` and `![wangTopRightTile, wangLeftTile]` also satisfy the splicing condition. Thus $\lvert \mathcal{T}^{(2)} \rvert = 8 = 2^3$ rather than $6$ (consistent with the general cardinality $2^{l+1}$).
- **Formalized counterexample and amended statement**: In [WangTiles.lean](Papers/arxiv_2505_12776/WangTiles.lean), `card_mergedWangTiles` proves `(mergedWangTiles l).card = 2 ^ (l + 1)` for all $l \ge 1$, `card_mergedWangTiles_two` proves `(mergedWangTiles 2).card = 8`, `mergedWangTiles_two_omitted_mem` establishes membership of both omitted tiles in `mergedWangTiles 2`, and `mergedWangTiles_two_eq` gives the complete $8$-element enumeration.

### 2. Floor-Rounding Formula for $c_{m \times n}$ from $\bar{c}_{m \times n}$ (`O4_til.tex:697`, Section 3.2)

- **Source statement**: After defining $c_{m \times n}$ (`maxCountArg m n`) to be the maximizer of $N_{m \times n, c}$ — choosing the smaller index when two adjacent counts tie for the maximum (`O4_til.tex:638`) — and defining $\bar{c}_{m \times n}$ (`interpMaxArg m n`) to be the critical point of the quadratic interpolating $\ln N_{m \times n, c}$ at $c_{m \times n} - 1, c_{m \times n}, c_{m \times n} + 1$, Section 3.2 (`O4_til.tex:697`) states unconditionally:
  $$c_{m \times n} = \lfloor \bar{c}_{m \times n} + 0.5 \rfloor.$$
- **Discrepancy and counterexample**: When $N_{m \times n, c_{m \times n} + 1} = N_{m \times n, c_{m \times n}}$ (an adjacent tie at the maximum), quadratic symmetry places the vertex at the midpoint $\bar{c}_{m \times n} = c_{m \times n} + 1/2$, so $\lfloor \bar{c}_{m \times n} + 1/2 \rfloor = c_{m \times n} + 1 \ne c_{m \times n}$. Concretely, on the $1 \times 19$ king graph ($N_{1 \times 19, c} = \binom{20 - c}{c}$), we have $N_{1 \times 19, 4} = 1820$ and $N_{1 \times 19, 5} = N_{1 \times 19, 6} = 3003$, giving $c_{1 \times 19} = 5$ and $\bar{c}_{1 \times 19} = 11/2$, hence $\lfloor \bar{c}_{1 \times 19} + 1/2 \rfloor = 6 \ne 5$.
- **Formalized counterexample and amended statement**: In [MaxEntropyDensity.lean](Papers/arxiv_2505_12776/MaxEntropyDensity.lean), `maxCountArg_1_19`, `interpMaxArg_1_19`, and `floor_interpMaxArg_1_19_add_half_ne` verify the $(1, 19)$ counterexample (`⌊interpMaxArg 1 19 + 1 / 2⌋ = 6 ≠ maxCountArg 1 19`), `floor_interpMaxArg_add_half_eq_of_strict` verifies the source formula whenever strict right descent $N_{m \times n, c + 1} < N_{m \times n, c}$ holds, and `ceil_interpMaxArg_sub_half_eq` proves the repaired unconditional identity $c_{m \times n} = \lceil \bar{c}_{m \times n} - 1/2 \rceil$ for all $m, n \in \mathbb{N}$ (with all three logarithmic stencil values strictly positive whenever $1 \le c_{m \times n}$ and $1 \le N_{m \times n, c_{m \times n} + 1}$, as verified in `interpQuad_spec`).

### 3. Pigeonhole Lower-Bound Denominator in the Proof of the Section 3.2 Proposition (`O4_til.tex:801`, Section 3.2)

- **Source statement**: In the proof of $\lim_{m,n \to \infty} \hat{\kappa}_{m \times n} = \kappa$ (`O4_til.tex:801`), the text states:
  $$\hat{N}_{m \times n} \ge \frac{N_{m \times n}}{\lfloor \frac{m+1}{2} \rfloor \lfloor \frac{n+1}{2} \rfloor + 1} \ge \frac{4 N_{m \times n}}{(m+1)(n+1)}.$$
- **Discrepancy and counterexample**: Because $\lfloor \frac{m+1}{2} \rfloor \lfloor \frac{n+1}{2} \rfloor \le \frac{(m+1)(n+1)}{4}$, adding $1$ to the denominator makes the denominator strictly larger than $\frac{(m+1)(n+1)}{4}$ whenever $m$ and $n$ are both odd (where equality holds before adding $1$). Thus the second inequality fails for every pair of odd positive integers $m, n \ge 1$ (for example, at $m = n = 1$, $N_{1 \times 1} / (1 + 1) = 1 < 2 = 4 \cdot 2 / (2 \cdot 2)$).
- **Formalized counterexample and amended statement**: In [MaxEntropyDensity.lean](Papers/arxiv_2505_12776/MaxEntropyDensity.lean), `not_paper_bound_of_odd` proves `kingIndepCount (2 * a + 1) (2 * b + 1) / (maxKingIndepNum (2 * a + 1) (2 * b + 1) + 1) < 4 * kingIndepCount (2 * a + 1) (2 * b + 1) / ((2 * a + 2) * (2 * b + 2))` over $\mathbb{R}$ for all $a, b \in \mathbb{N}$, while `four_mul_kingIndepCount_le` proves the sharp amended bound $4 N_{m \times n} \le ((m + 1)(n + 1) + 4) \hat{N}_{m \times n}$ with $(m + 1)(n + 1) + 4$ in the denominator, preserving the asymptotic proof of `tendsto_hatKappa` ($\lim_{m,n \to \infty} \hat{\kappa}_{m \times n} = \kappa$).

### 4. Limit Direction in the Section 4.3 Proposition (`O4_til.tex:985`, Section 4.3)

- **Source statement**: Following a chart whose horizontal axis plots $\frac{m+n}{mn} \to 0$ (`O4_til.tex:969`), the displayed Proposition in Section 4.3 (`O4_til.tex:985`; cf. the prose lead-in at `O4_til.tex:786`) prints:
  $$\lim_{m,n \to 0} \lambda_{m \times n} = \kappa.$$
- **Discrepancy and counterexample**: For finite king graphs $K_{m \times n}$ with positive integer side lengths $m, n \ge 1$, small dimensions do not approach $\kappa > 0$: on the minimal nonempty $1 \times 1$ board, $W(1, 1) = 1$ and $\lambda_{1 \times 1} = (\ln 1) / (1 \cdot 1) = 0 \ne \kappa$. As confirmed by the proof immediately following on `O4_til.tex:998` (`when m, n -> \infty`) and `O4_til.tex:1007`, the intended limit is $m, n \to \infty$ (where $(m + n)/(mn) \to 0$).
- **Formalized counterexample and amended statement**: In [WeightedEnumeration.lean](Papers/arxiv_2505_12776/WeightedEnumeration.lean), `lambdaRect_one_one_ne_kappa` proves `kingWeightedCount 1 1 = 1 ∧ lambdaRect 1 1 = 0 ∧ lambdaRect 1 1 ≠ kappa`, and `tendsto_lambdaRect` proves $\lim_{m,n \to \infty} \lambda_{m \times n} = \kappa$ along `Filter.atTop ×ˢ Filter.atTop`.

## Source & Attribution

- **Title**: *Independent Set Enumeration in King Graphs by Tensor Network Contractions*
- **Author(s)**: Kai Liang
- **Copyright**: Copyright © 2025 Kai Liang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.12776 (`arXiv:2505.12776v2`, `arXiv:2505.12776v2`); arXiv math.CO (2025-06-23)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every Lean theorem in `Papers.arxiv_2505_12776` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external `megatheorem` axioms, and zero unproved conjecture hypotheses.

- **Formalized mathematical content**:
  - **Sections 1 & 2.2 ([KingTiling.lean](Papers/arxiv_2505_12776/KingTiling.lean))**: King-graph independent set counts $N_{m \times n}$ and $c$-vertex independent set counts $N_{m \times n, c}$, canonical bijection with $\{1 \times 1, 2 \times 2\}$ rectangle tilings of the $(m + 1) \times (n + 1)$ grid (`kingIndepEquivRectTiling`, `card_rectTiling_eq_kingIndepCount`, `card_rectTiling_twoByTwo_eq_kingNIndepCount`), transpose symmetry, exact Fibonacci and closed-form narrow-strip formulas for $n \in \{1, 2\}$, and exact validations at $m = 39$ (`N_{39 \times 1} = 165580141`, `N_{39 \times 2} = 733007751851`).
  - **Section 2.1 ([WangTiles.lean](Papers/arxiv_2505_12776/WangTiles.lean))**: Reduction to the 4-tile Wang tile set $\mathcal{T}$ over $\{\sharp, 1\}$ (`kingWangTileSet`, `unique_twoByTwo_wangAssembly`, `wangTilingEquivIndepSet`, `wangTilingCount_eq_kingIndepCount`), horizontal tile merging $\mathcal{T}^{(l)}$ and $\mathcal{T}_0^{(l)}$ with cardinalities $2^{l+1}$ and $2^l$, vertical alphabets $\Theta^{(l)}$ and $\Theta_0^{(l)}$ with Fibonacci cardinalities $F_{l+2}$ and $F_{l+1}$, merged state-tensor dimensions (including the $m = 39$ bound $6 \cdot 8^9 < 2^{39}$), and row-to-row transfer-matrix contraction (`pow_wangTransferMatrix_sharp_eq_wangTilingCount`).
  - **Sections 2.2--2.3 ([FreeEnergy.lean](Papers/arxiv_2505_12776/FreeEnergy.lean))**: Finite-board average free energy $\kappa_{m \times n} = (\ln N_{m \times n}) / (m n)$, 2D submultiplicativity of $N_{m \times n}$ across horizontal and vertical cuts, non-triviality bounds $(\ln 2) / 4 \le \kappa \le \ln 2$, and two-dimensional Fekete convergence $\lim_{m, n \to \infty} \kappa_{m \times n} = \kappa$ (`tendsto_kappaRect`).
  - **Section 3.1 ([MaxIndepSet.lean](Papers/arxiv_2505_12776/MaxIndepSet.lean))**: Independence number $\lfloor (m + 1)/2 \rfloor \lfloor (n + 1)/2 \rfloor$ (`indepNum_kingGraph_eq`), modulo-$K$ / modulo-$85$ constrained enumeration and subtraction recovery for $85 < c \le 169$ when $\lfloor (m + 1)/2 \rfloor \lfloor (n + 1)/2 \rfloor \le 169$ (`kingNIndepCount_eq_mod_sub`, `kingNIndepCount_eq_mod85_sub`), exact closed-form counts of maximum independent sets in the three parity cases with at least one odd side (`kingNIndepCount_max_of_odd_odd`, `kingNIndepCount_max_of_odd_even`, `kingNIndepCount_max_of_even_odd`) with `(25, 25)` and `(25, 26)` checks, and the $1 \times n$ binomial formula (`kingNIndepCount_one_left`). (Note two minor typographical misprints in `O4_til.tex`: the table header at `O4_til.tex:520` prints $n$ and $N_{m \times n}$ for $c$ and $N_{26 \times 26, c}$, and the fourth branch condition at `O4_til.tex:625` repeats $2 \mid m, 2 \nmid n$ for the $2 \mid m, 2 \mid n$ case discussed on `O4_til.tex:629`.)
  - **Section 3.2 ([MaxEntropyDensity.lean](Papers/arxiv_2505_12776/MaxEntropyDensity.lean))**: Maximizing vertex count $c_{m \times n}$ (`maxCountArg`), peak count $\hat{N}_{m \times n}$ (`maxNIndepCount`), normalized peak entropy $\hat{\kappa}_{m \times n}$ (`hatKappa`), two-dimensional convergence $\lim_{m, n \to \infty} \hat{\kappa}_{m \times n} = \kappa$ (`tendsto_hatKappa`), quadratic log-interpolation $\bar{c}_{m \times n}$ (`interpQuad_spec`), maximum entropy density $\rho_{m \times n}$, conditional floor rounding under strict right descent (`floor_interpMaxArg_add_half_eq_of_strict`), and repaired ceiling rounding (`ceil_interpMaxArg_sub_half_eq`).
  - **Sections 4.1--4.3 ([WeightedTile.lean](Papers/arxiv_2505_12776/WeightedTile.lean), [WeightedThreading.lean](Papers/arxiv_2505_12776/WeightedThreading.lean), [WeightedWangBijection.lean](Papers/arxiv_2505_12776/WeightedWangBijection.lean), [WeightedEnumeration.lean](Papers/arxiv_2505_12776/WeightedEnumeration.lean))**: Vertex-number weighted enumeration $W(m, n)$ (`kingWeightedCount`), equivalence with two-colored king configurations having one black king (`card_kingPointedIndepSets_eq`), weighted Wang tile sets $\mathcal{U}_{00}$ (`2` tiles) and $\mathcal{U}$ (`9` tiles), impossibility of unthreaded rectangular right boundaries (`not_exists_unthreaded_weightedWangTiling`), row-major $'$-state bijection (`weightedWangTilingEquivPointed`, `card_weightedWangTilings_eq_kingWeightedCount`), narrow-strip recurrences for $W(m, 1)$ and $W(m, 2)$ with $m = 36$ table validations (`W(36, 1) = 394905492`, `W(36, 2) = 1119872954208`), finite-board inequalities relating $\lambda_{m \times n}$ and $\kappa_{m \times n}$, and two-dimensional convergence $\lim_{m, n \to \infty} \lambda_{m \times n} = \kappa$ (`tendsto_lambdaRect`).
- **Non-theorem computational / heuristic material in the source**:
  - Computer-generated enumeration tables beyond the proved narrow-strip cases ($m \le 39, n \le 42$; $m \le 34, n \le 100$; $N_{26 \times 26, c}$; $c_{m \times n}$ for $m, n \le 27$; $W(m, n)$ for $m \le 36, n \le 39$), empirical finite-size boundary scaling ansätze ($k_\kappa$, $\bar{\rho}$, $k_{\bar{\rho}}$, $k_{\hat{\kappa}}$, $k_\lambda$), and floating-point numerical estimates of $\kappa$ and $e^\kappa$ are empirical data/heuristics rather than mathematical theorems and are not formalized as Lean declarations.
- **Statement discrepancies repaired**: See `## Formalization Notes` for four mathematical discrepancies in `O4_til.tex` accompanied by verified Lean counterexamples and amended statements.

## Canonical Carriers Reused

- `Combinatorics.Chessboard.kingGraph`, `Combinatorics.Chessboard.rectBoard` (`PaperLib.Combinatorics.Chessboard.Basic`)
- `Combinatorics.Grid.RectTile`, `Combinatorics.Grid.rectBoard`, `Finpartition.IsRectTiling` (`PaperLib.Combinatorics.BoardTiling.RectTiling`)
- `SimpleGraph.IsIndepSet`, `SimpleGraph.IsNIndepSet`, `SimpleGraph.indepNum` (`Mathlib.Combinatorics.SimpleGraph.Clique`)
- `Nat.fib` (`Mathlib.Data.Nat.Fib.Basic`), `Matrix` (`Mathlib.Data.Matrix.Basic`)

## Module Layout

- [Papers/arxiv_2505_12776.lean](Papers/arxiv_2505_12776/): public re-export umbrella module.
- [KingTiling.lean](Papers/arxiv_2505_12776/KingTiling.lean): king-graph independent set counts, `{1 \times 1, 2 \times 2}` rectangle-tiling bijection, `n \in \{1, 2\}` closed forms, and `m = 39` exact validations.
- [WangTiles.lean](Papers/arxiv_2505_12776/WangTiles.lean): `{♯, 1}` Wang tile reduction `\mathcal{T}`, unique `2 \times 2` assembly, horizontal merging `\mathcal{T}^{(l)}` and `\mathcal{T}_0^{(l)}`, Fibonacci vertical alphabets `\Theta^{(l)}` and `\Theta_0^{(l)}`, merged state-tensor dimensions, and transfer-matrix contraction.
- [FreeEnergy.lean](Papers/arxiv_2505_12776/FreeEnergy.lean): average free energy `\kappa_{m \times n}`, 2D submultiplicativity, bounds `(\ln 2)/4 \le \kappa \le \ln 2`, and 2D Fekete convergence `tendsto_kappaRect`.
- [MaxIndepSet.lean](Papers/arxiv_2505_12776/MaxIndepSet.lean): independence number, modulo-`85` subtraction recovery, odd/even maximum independent set counts, and the `1 \times n` binomial formula.
- [MaxEntropyDensity.lean](Papers/arxiv_2505_12776/MaxEntropyDensity.lean): maximizing count `c_{m \times n}`, peak count `\hat{N}_{m \times n}`, convergence of `\hat{\kappa}_{m \times n}`, quadratic log-interpolation `\bar{c}_{m \times n}`, and maximum entropy density `\rho_{m \times n}`.
- [WeightedTile.lean](Papers/arxiv_2505_12776/WeightedTile.lean): weighted count `W(m, n)`, two-colored king configurations, and weighted tile sets `\mathcal{U}_{00}` and `\mathcal{U}`.
- [WeightedThreading.lean](Papers/arxiv_2505_12776/WeightedThreading.lean): row-major `'`-state propagation, unthreaded boundary impossibility, and unique black-king vertex extraction.
- [WeightedWangBijection.lean](Papers/arxiv_2505_12776/WeightedWangBijection.lean): canonical bijection `weightedWangTilingEquivPointed` and `#(weightedWangTilings m n) = W(m, n)`.
- [WeightedEnumeration.lean](Papers/arxiv_2505_12776/WeightedEnumeration.lean): narrow-strip recurrences for `W(m, 1)` and `W(m, 2)`, `m = 36` table validations, finite-board bounds, and `tendsto_lambdaRect`.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2505_12776'
lake exe axioms --module 'Papers.arxiv_2505_12776'
```
