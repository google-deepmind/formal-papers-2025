# A Classification of Winning Sets of Cops in $\mathbb{Z}^n$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Kenzie Fontenot, Iris Nguyen, and Cody Olsen**, *"A Classification of Winning Sets of Cops in $\mathbb{Z}^n$"* (`arXiv:2509.03464v1`, 2025-09-03).

All compiled definitions, examples, lemmas, theorems, and corollaries of `arXiv:2509.03464v1` are formalized inside `namespace Papers.arxiv_2509_03464` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. As documented in [Formalization Notes](#formalization-notes), the literal pyramid boundaries $V_{m,l}^\pm$ coincide with the $\ell_1$-cone boundaries $W_{m,l}^\pm$ in dimension $n = 2$ (where Lemma 2, Theorem 3, and Corollary 3.1 hold verbatim for $V_{m,l}^\pm$), whereas for $n \ge 3$ and $n = 1$ we prove explicit counterexamples to the literal $V_{m,l}^\pm$ sufficiency/necessity statements alongside the repaired $\ell_1$-cone boundary $W_{m,l}^\pm$ theorems across all $n \ge 1$.

## Source & Attribution

- **Title**: *A Classification of Winning Sets of Cops in $\mathbb{Z}^n$*
- **Authors**: Kenzie Fontenot, Iris Nguyen, and Cody Olsen
- **Copyright**: Copyright © 2025 Kenzie Fontenot, Iris Nguyen, and Cody Olsen (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2509.03464 (`arXiv:2509.03464v1`, 2025-09-03)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed https://creativecommons.org/licenses/by/4.0/, full legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2509_03464.lean` and `Papers/arxiv_2509_03464/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the preprint above, translating its mathematical definitions, theorems, and proofs into Lean 4 and documenting formalization notes on dimension-dependent boundary definitions. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Overview and Scope

The paper studies the infinite turn-based pursuit-evasion game of Cops and Robbers (robber moves first) on the nearest-neighbor integer lattice graph $\mathbb{Z}^n$ (`SimpleGraph.intLatticeGraph n` on `Fin n → ℤ`):

1. **Cop numbers and asymptotic box density (Section 1)**:
   - Finite simple graphs satisfy $C(G) \le |V(G)|$ (`Papers.arxiv_2509_03464.finite_copNumber_le_card`), concrete finite examples satisfy $C(C_3) = 1$, $C(C_4) = 2$, and $C(P_m \Box P_m) = 2$ for $m \ge 2$ (`Papers.arxiv_2509_03464.copNumber_cycleGraph_three`, `Papers.arxiv_2509_03464.copNumber_cycleGraph_four`, `Papers.arxiv_2509_03464.copNumber_boxPower_two_pathGraph`, `Papers.arxiv_2509_03464.copNumber_boxPower_two_pathGraph_five`), any graph with a universal vertex has cop number $1$ (`Papers.arxiv_2509_03464.copNumber_eq_one_of_universal`, instantiated on the infinite star graph `Papers.arxiv_2509_03464.natStarGraph` in `Papers.arxiv_2509_03464.copNumber_natStarGraph`), and $\mathbb{Z}^n$ ($n \ge 1$) has infinite cop number $C(\mathbb{Z}^n) = \top$ (`Papers.arxiv_2509_03464.copNumber_intLatticeGraph`).
   - Asymptotic box density $d_A = \lim_{m \to \infty} |A \cap [-m, m]^n| / |[-m, m]^n|$ (`Papers.arxiv_2509_03464.HasDensity`) is defined via centered $\ell_\infty$-balls of cardinality $(2m + 1)^n$. Both the upper half-plane $\mathcal{C}_1 = \{(x_0, x_1) \in \mathbb{Z}^2 : x_1 \ge 0\}$ and the union of even horizontal lines $\mathcal{C}_2 = \{(x_0, x_1) \in \mathbb{Z}^2 : 2 \mid x_1\}$ have density $1/2$ (`Papers.arxiv_2509_03464.hasDensity_upperHalfPlane`, `Papers.arxiv_2509_03464.hasDensity_evenLines`), yet $\mathcal{C}_1$ fails to capture a robber (`Papers.arxiv_2509_03464.not_isWinningCopSet_upperHalfPlane`) while $\mathcal{C}_2$ is a winning cop set (`Papers.arxiv_2509_03464.isWinningCopSet_evenLines`).

2. **Coordinate matching and density-zero winning sets (Section 2, Theorem 1)**:
   - Coordinate matching along axis $i$ (`Papers.arxiv_2509_03464.CoordinateMatchedAlong`, `Papers.arxiv_2509_03464.CoordinateMatched`, `Papers.arxiv_2509_03464.IsMatchedAlong`) is governed by the $\ell_1$-cone invariant `Papers.arxiv_2509_03464.InL1Cone`: whenever $2n$ distinct cops occupy the positive and negative $\ell_1$-cones $\pm(c_i - r_i) \ge \sum_{j \ne i} |c_j - r_j|$ around the robber's starting vertex $r_0$, they capture the robber within $\sum_{p} \|c_p - r_0\|_1$ rounds (`Papers.arxiv_2509_03464.robberFirstCapturesIn_of_forall_inL1Cone`, `Papers.arxiv_2509_03464.exists_copStrategy_of_forall_inL1Cone`).
   - Placing cops at $\{\pm 2^m e_i : 1 \le i \le n,\, m \ge 1\}$ (`Papers.arxiv_2509_03464.expAxisCopSet n`) produces a set of asymptotic box density $0$ (`Papers.arxiv_2509_03464.hasDensity_expAxisCopSet`) that is a winning cop set on $\mathbb{Z}^n$ for every $n \ge 1$ (`Papers.arxiv_2509_03464.isWinningCopSet_expAxisCopSet`, `Papers.arxiv_2509_03464.exists_density_zero_isWinningCopSet`).

3. **Pyramid vs. $\ell_1$-cone boundary classification and multiple robbers (Sections 2–3, Lemma 2, Theorem 3, Corollary 3.1)**:
   - Both the paper's literal topological pyramid boundaries
     $$V_{m,l}^\pm = \partial \{x \in \mathbb{R}^n : \forall i \ne m,\ \pm x_m \ge |x_i| + l\} \cap \mathbb{Z}^n$$
     (`Papers.arxiv_2509_03464.pyramidBoundaryPos`, `Papers.arxiv_2509_03464.pyramidBoundaryNeg`) and the $\ell_1$-cone boundaries
     $$W_{m,l}^\pm = \partial \Bigl\{x \in \mathbb{R}^n : \pm x_m \ge \sum_{i \ne m} |x_i| + l\Bigr\} \cap \mathbb{Z}^n = \Bigl\{x \in \mathbb{Z}^n : \pm x_m = \sum_{i \ne m} |x_i| + l\Bigr\}$$
     (`Papers.arxiv_2509_03464.l1ConeBoundaryPos`, `Papers.arxiv_2509_03464.l1ConeBoundaryNeg`) are formalized directly via `frontier` on `Fin n → ℝ`.
   - In dimension $n = 2$, $V_{m,l}^\pm = W_{m,l}^\pm$ (`Papers.arxiv_2509_03464.l1ConeBoundaryPos_two_eq_pyramidBoundaryPos`, `Papers.arxiv_2509_03464.l1ConeBoundaryNeg_two_eq_pyramidBoundaryNeg`), so Lemma 2, Theorem 3, and Corollary 3.1 hold verbatim for $V_{m,l}^\pm$ (`Papers.arxiv_2509_03464.originCatch_two`, `Papers.arxiv_2509_03464.isWinningCopSet_iff_pyramidBoundary_two`, `Papers.arxiv_2509_03464.isWinningMultiRobberSet_of_infinite_pyramidBoundary_two`).
   - In dimensions $n \ge 3$ and $n = 1$, $V_{m,l}^\pm$ diverges from $W_{m,l}^\pm$ (governed by the $\ell_\infty$ cross-norm $\max_{i \ne m} |x_i|$ for $n \ge 2$, and empty for $n = 1$). Using $W_{m,l}^\pm$ gives the exact necessary and sufficient classification for all $n \ge 1$ (`Papers.arxiv_2509_03464.originCatch_l1Cone`, `Papers.arxiv_2509_03464.isWinningCopSet_iff_l1ConeBoundary`, `Papers.arxiv_2509_03464.isWinningMultiRobberSet_of_infinite_l1ConeBoundary`), while the necessity direction for $V_{m,l}^\pm$ holds for all $n \ge 2$ (`Papers.arxiv_2509_03464.isWinningCopSet_imp_infinite_pyramidBoundary`) and explicit counterexamples in $n = 3$ and $n = 1$ document why $V_{m,l}^\pm$ fails outside $n = 2$ (see [Formalization Notes](#formalization-notes)).

## Section-to-Module Mapping

| Paper Section (`main-12.tex`, `arXiv:2509.03464v1`) | Lean Module | Key Declarations (`Papers.arxiv_2509_03464.*`) |
|:--- |:--- |:--- |
| Section 1: Cop numbers on finite/infinite graphs and grids (lines 108, 205, 209) | `Papers/arxiv_2509_03464/ElementaryCopNumbers.lean` | `finite_copNumber_le_card`, `copNumber_eq_one_of_universal`, `copNumber_natStarGraph`, `copNumber_cycleGraph_three`, `copNumber_cycleGraph_four`, `copNumber_boxPower_two_pathGraph`, `copNumber_boxPower_two_pathGraph_five`, `copNumber_intLatticeGraph` |
| Section 1: Definition 1 (box density on $\mathbb{Z}^n$) and density-$1$ / density-$1/2$ sets (lines 216–220, 296) | `Papers/arxiv_2509_03464/Defs.lean`, `Papers/arxiv_2509_03464/Density.lean` | `densityRatio`, `HasDensity`, `hasDensity_univ`, `upperHalfPlane`, `hasDensity_upperHalfPlane`, `evenLines`, `hasDensity_evenLines`, `expAxisCopSet`, `hasDensity_expAxisCopSet` |
| Section 1: Non-winning upper half-plane vs. winning even lines (line 296) | `Papers/arxiv_2509_03464/DensityZeroCapture.lean` | `not_isWinningCopSet_upperHalfPlane`, `isWinningCopSet_evenLines` |
| Section 2: Definition 2 (coordinate matching and matched along $X_i$, lines 305–313) & $\ell_1$-cone capture | `Papers/arxiv_2509_03464/Defs.lean`, `Papers/arxiv_2509_03464/CoordinateMatching.lean` | `CoordinateMatchedAlong`, `CoordinateMatched`, `IsMatchedAlong`, `InL1Cone`, `robberFirstCapturesIn_of_forall_inL1Cone`, `robberFirstCaptures_of_forall_inL1Cone`, `exists_copStrategy_of_forall_inL1Cone`, `isWinningCopConfig_of_forall_inL1Cone` |
| Section 2: Theorem 1 (density-zero winning set of cops in $\mathbb{Z}^n$, lines 355–456) | `Papers/arxiv_2509_03464/DensityZeroCapture.lean` | `isWinningCopSet_expAxisCopSet`, `exists_copStrategy_expAxisCopSet`, `exists_density_zero_isWinningCopSet` |
| Section 2: Pyramid boundaries $V_{m,l}^\pm$ (line 505) & Lemma 2 (lines 507–601) | `Papers/arxiv_2509_03464/PyramidBoundaries.lean` | `pyramidBoundaryPos`, `pyramidBoundaryNeg`, `l1ConeBoundaryPos`, `l1ConeBoundaryNeg`, `l1ConeBoundaryPos_two_eq_pyramidBoundaryPos`, `originCatch_l1Cone`, `originCatch_two` |
| Section 3: Theorem 3 (lines 607–858) & Corollary 3.1 (multiple robbers, lines 860–866) | `Papers/arxiv_2509_03464/PyramidClassification.lean` | `isWinningCopSet_iff_l1ConeBoundary`, `isWinningCopSet_iff_pyramidBoundary_two`, `isWinningCopSet_imp_infinite_pyramidBoundary`, `IsWinningMultiRobberSet`, `isWinningMultiRobberSet_of_infinite_l1ConeBoundary`, `isWinningMultiRobberSet_of_infinite_pyramidBoundary_two` |
| Dimension $n = 3$ and $n = 1$ boundary counterexamples (see [Formalization Notes](#formalization-notes)) | `Papers/arxiv_2509_03464/Counterexamples.lean` | `sixCopPyramidCounterexample`, `not_robberFirstCaptures_sixCopPyramidCounterexample`, `not_lemma2_literal_pyramid`, `infinitePyramidCounterexample`, `not_isWinningCopSet_infinitePyramidCounterexample`, `not_theorem3_literal_pyramid_sufficiency`, `not_isWinningMultiRobberSet_infinitePyramidCounterexample`, `not_corollary3_1_literal_pyramid`, `not_pyramid_iff_dimOne`, `not_theorem3_literal_pyramid_necessity` |

## Verification

Build and check the complete formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2509_03464
```

## Formalization Notes

This section records statement discrepancies identified in the compiled LaTeX source `main-12.tex` of Kenzie Fontenot, Iris Nguyen, and Cody Olsen, *"A Classification of Winning Sets of Cops in $\mathbb{Z}^n$"* (`arXiv:2509.03464v1`, 2025-09-03), together with their Lean 4 counterexamples and amended statements in `Papers/arxiv_2509_03464/PyramidBoundaries.lean`, `Papers/arxiv_2509_03464/PyramidClassification.lean`, and `Papers/arxiv_2509_03464/Counterexamples.lean` (all inside `namespace Papers.arxiv_2509_03464`).

### 1. Pyramid Boundaries $V_{m,l}^\pm$ vs. $\ell_1$-Cone Boundaries $W_{m,l}^\pm$ in Dimensions $n \ge 3$

- **Compiled source location (`arXiv:2509.03464v1`, `main-12.tex`)**:
  - Definition of $V_{m,l}^\pm$ (Section 2, line 505):
    $$V_{m,l}^+ = \partial \{(x_1, \dots, x_n) \in \mathbb{R}^n : x_m \ge |x_i| + l,\ i \ne m\} \cap \mathbb{Z}^n,$$
    $$V_{m,l}^- = \partial \{(x_1, \dots, x_n) \in \mathbb{R}^n : x_m \le -|x_i| - l,\ i \ne m\} \cap \mathbb{Z}^n.$$
  - Lemma 2 (lines 507–601), Theorem 3 (lines 607–858), and Corollary 3.1 (lines 860–866).

- **Note**:
  In dimension $n = 2$, there is only one transverse coordinate $i \ne m$, so $\max_{i \ne m} |x_i| = \sum_{i \ne m} |x_i|$ and $V_{m,l}^\pm$ coincides with the $\ell_1$-cone boundary
  $$W_{m,l}^\pm = \partial \Bigl\{x \in \mathbb{R}^n : \pm x_m \ge \sum_{i \ne m} |x_i| + l\Bigr\} \cap \mathbb{Z}^n = \Bigl\{x \in \mathbb{Z}^n : \pm x_m = \sum_{i \ne m} |x_i| + l\Bigr\}$$
  (`Papers.arxiv_2509_03464.l1ConeBoundaryPos_two_eq_pyramidBoundaryPos`, `Papers.arxiv_2509_03464.l1ConeBoundaryNeg_two_eq_pyramidBoundaryNeg`).

  In dimensions $n \ge 3$, however, a lattice point $x \in V_{m,l}^+$ satisfies $x_m = \max_{i \ne m} |x_i| + l$ (`Papers.arxiv_2509_03464.mem_pyramidBoundaryPos_iff`), which can be strictly smaller than $\sum_{i \ne m} |x_i| + l$. Because each nearest-neighbor lattice move changes only a single coordinate by $1$, a cop at $x \in V_{1,l}^+$ needs $\sum_{i \ne 1} |x_i|$ transverse steps to reach the $X_1$-axis. Whenever $x_1 - \sum_{i \ne 1} |x_i| < 0$, a robber starting at $(0, 0, \dots, 0)$ and stepping along $+e_1$ every turn maintains $r_1(t) - (c_1(t) - \sum_{i \ne 1} |c_i(t)|) > 0$ for all $t \ge 0$ and evades capture indefinitely:
  1. **Lemma 2 in $n = 3$**: Placing six pairwise distinct cops at
     $$c_1^+ = (3, 2, 2) \in V_{1,1}^+,\quad c_1^- = (-1, 0, 0) \in V_{1,1}^-,$$
     $$c_2^\pm = (0, \pm 1, 0) \in V_{2,1}^\pm,\quad c_3^\pm = (0, 0, \pm 1) \in V_{3,1}^\pm$$
     satisfies every hypothesis of Lemma 2 at $k(i)^\pm = 1$, yet $c_1^+$ has $\ell_1$-slack $3 - (2 + 2) = -1 < 0$ and the other five cops have $\ell_1$-slack $-1 < 0$ along $+e_1$, so the robber starting at $(0, 0, 0)$ and moving to $(t, 0, 0)$ at turn $t$ is never caught.
  2. **Theorem 3 (sufficiency) and Corollary 3.1 in $n = 3$**: The infinite cop set
     $$\mathcal{C} = \bigcup_{l \ge 1} \bigl\{(2l + 1, l + 1, l + 1),\, (-l, 0, 0),\, (0, l, 0),\, (0, -l, 0),\, (0, 0, l),\, (0, 0, -l)\bigr\} \subseteq \mathbb{Z}^3$$
     intersects $V_{m,l}^+$ and $V_{m,l}^-$ at every positive integer level $l \ge 1$ along all three axes $m \in \{1, 2, 3\}$, yet every point $x \in \mathcal{C}$ satisfies $x_1 - (|x_2| + |x_3|) \le (2l + 1) - 2(l + 1) = -1 < 0$, so a single robber starting at $(0, 0, 0)$ evades $\mathcal{C}$ forever.

- **Lean 4 counterexamples**:
  - `Papers.arxiv_2509_03464.sixCopPyramidCounterexample`, `Papers.arxiv_2509_03464.sixCopPyramidCounterexample_injective`, `Papers.arxiv_2509_03464.sixCopPyramidCounterexample_mem_pyramidBoundary`, `Papers.arxiv_2509_03464.not_robberFirstCaptures_sixCopPyramidCounterexample`, `Papers.arxiv_2509_03464.not_robberFirstCaptures_range_sixCopPyramidCounterexample`, and `Papers.arxiv_2509_03464.not_lemma2_literal_pyramid`.
  - `Papers.arxiv_2509_03464.infinitePyramidCounterexample`, `Papers.arxiv_2509_03464.infinitePyramidCounterexample_infinite_pyramids`, `Papers.arxiv_2509_03464.not_isWinningCopSet_infinitePyramidCounterexample`, `Papers.arxiv_2509_03464.not_theorem3_literal_pyramid_sufficiency`, `Papers.arxiv_2509_03464.not_isWinningMultiRobberSet_infinitePyramidCounterexample`, and `Papers.arxiv_2509_03464.not_corollary3_1_literal_pyramid`.

- **Amended statements**:
  - Replacing $V_{m,l}^\pm$ by the $\ell_1$-cone boundaries $W_{m,l}^\pm$ (`Papers.arxiv_2509_03464.l1ConeBoundaryPos`, `Papers.arxiv_2509_03464.l1ConeBoundaryNeg`) restores Lemma 2, Theorem 3 ($\iff$), and Corollary 3.1 across all dimensions $n \ge 1$: `Papers.arxiv_2509_03464.originCatch_l1Cone`, `Papers.arxiv_2509_03464.isWinningCopSet_iff_l1ConeBoundary`, and `Papers.arxiv_2509_03464.isWinningMultiRobberSet_of_infinite_l1ConeBoundary`.
  - For the literal pyramid boundaries $V_{m,l}^\pm$, Lemma 2, Theorem 3 ($\iff$), and Corollary 3.1 are proved verbatim in dimension $n = 2$ (`Papers.arxiv_2509_03464.originCatch_two`, `Papers.arxiv_2509_03464.isWinningCopSet_iff_pyramidBoundary_two`, `Papers.arxiv_2509_03464.isWinningMultiRobberSet_of_infinite_pyramidBoundary_two`), and the necessity direction of Theorem 3 holds for $V_{m,l}^\pm$ in all dimensions $n \ge 2$ (`Papers.arxiv_2509_03464.isWinningCopSet_imp_infinite_pyramidBoundary`).

### 2. Degeneracy of $V_{1,l}^\pm$ in Dimension $n = 1$

- **Compiled source location (`arXiv:2509.03464v1`, `main-12.tex`)**:
  - Line 505 ($V_{m,l}^\pm$) together with Theorem 3 (lines 607–609, necessity direction).

- **Note**:
  When $n = 1$, there is no coordinate index $i \in \{1, \dots, n\}$ with $i \ne 1$. Consequently, the set $\{x \in \mathbb{R}^1 : \forall i \ne 1,\ x_1 \ge |x_i| + l\}$ equals the whole line $\mathbb{R}^1$, whose topological boundary is empty, giving $V_{1,l}^+ = V_{1,l}^- = \emptyset$ for every $l \in \mathbb{N}$. On $\mathbb{Z}^1$, the full vertex set $\mathcal{C} = \mathbb{Z}^1$ immediately captures any robber on turn $0$, yet $\mathcal{C} \cap V_{1,a}^+ = \emptyset$ for all $a \in \mathbb{N}$. (Note also that the contrapositive argument in `main-12.tex` line 617 selects an index $j \in \{2, \dots, n\}$ with $|x_j| \ge 4$, which implicitly assumes $n \ge 2$.)

- **Lean 4 counterexample**:
  - `Papers.arxiv_2509_03464.pyramidBoundaryPos_dimOne_eq_empty`, `Papers.arxiv_2509_03464.pyramidBoundaryNeg_dimOne_eq_empty`, `Papers.arxiv_2509_03464.not_pyramid_iff_dimOne`, and `Papers.arxiv_2509_03464.not_theorem3_literal_pyramid_necessity`.

- **Amended statements**:
  - The $\ell_1$-cone boundary $W_{1,l}^\pm = \{\pm l\}$ (`Finset.univ.erase 0 = ∅`, so the empty sum is $0$) is nonempty in $n = 1$, and `Papers.arxiv_2509_03464.isWinningCopSet_iff_l1ConeBoundary` holds for all $1 \le n$ including $n = 1$, while `Papers.arxiv_2509_03464.isWinningCopSet_imp_infinite_pyramidBoundary` states the literal-$V_{m,l}^\pm$ necessity direction for $2 \le n$.
