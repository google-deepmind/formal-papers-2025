# VC-Dimension of Subsets of Hamming Graphs (`arXiv:2505.14641v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors**: Christopher Housholder, Layna Mangiapanello, and Steven Senger
* **Title**: *VC-dimension of subsets of Hamming graphs*
* **Source**: `arXiv:2505.14641v1` (`hammingVC.tex`; published in
  *Graphs and Combinatorics*, 2026, DOI `10.1007/s00373-026-03046-4`)
* **Foundations**: Formalized in Lean with standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s and no additional axioms or `megatheorem`s.

## Formalization Notes

This document records statement discrepancies and proof-level notes encountered while formalizing
Christopher Housholder, Layna Mangiapanello, and Steven Senger, *VC-dimension of subsets of Hamming
graphs*, `arXiv:2505.14641v1` (`hammingVC.tex`). Each item gives the
compiled source location in `arXiv:2505.14641v1`, a brief mathematical explanation, a compiling Lean
counterexample on the paper's canonical Hamming graph carriers, and the corresponding proved
statement.

---

### 1. Proposition 1.1 (`\label{prop22}`, Section 1) — Ambient Dimension $d \ge 2$ and Carrier $H(d, q)$

* **Source location (`arXiv:2505.14641v1`)**: Section 1, Proposition 1.1 (`\label{prop22}`, lines
  50–52), paired with Section 2.1, Lemma 2.1 (`\label{lemma22}`, lines 107–109) and Section 2.1.2
  (line 121).
* **Observation**: The printed statement of Proposition 1.1 specifies a subset $U$ of $H(2, q)$
  together with the cardinality bound $|U| \ge 2q^{d-1} + 1$ with $d$ unquantified, while Section 2
  (line 103) notes that Proposition 1.1 holds for $d \ge 2$ on $H(d, q)$ by partitioning into
  $q^{d-1}$ rectilinear lines. At $d = 1$, $2q^{1-1} + 1 = 3$, and neither $H(1, q)$ (which is a
  complete graph of VC-dimension at most $1$) nor a $3$-element collinear subset of $H(2, q)$
  attains VC-dimension $2$.
* **Lean counterexamples**:
  * `Papers.arxiv_2505_14641.vcDim_induce_one_eq_one_of_card_ge_two` and
    `Papers.arxiv_2505_14641.vcDim_induce_univ_one_three` (`VCDimTwo.lean`): in $H(1, 3)$,
    $U = V(H(1, 3))$ has $|U| = 3 = 2 \cdot 3^{1-1} + 1$ and induced VC-dimension $1 < 2$.
  * `Papers.arxiv_2505_14641.vcDim_induce_hammingRow_zero_two_three` (`VCDimTwo.lean`): in
    $H(2, 3)$, a single row $U$ has $|U| = 3 = 2 \cdot 3^{1-1} + 1$ and induced VC-dimension
    $1 < 2$.
* **Formalized statements**:
  * `Papers.arxiv_2505_14641.two_le_vcDim_induce_of_two_mul_pow_lt_card` (`VCDimTwo.lean`): for
    all $d \ge 2$, $q \ge 3$, and $U \subseteq V(H(d, q))$ with $|U| \ge 2q^{d-1} + 1$, the
    induced VC-dimension is at least $2$.
  * `Papers.arxiv_2505_14641.two_le_vcDim_induce_two_of_two_mul_lt_card` (`VCDimTwo.lean`):
    $d = 2$ specialization ($|U| \ge 2q + 1$ in $H(2, q)$).
  * `Papers.arxiv_2505_14641.two_le_vcDim_induce_of_three_collinear_and_off_line`
    (`VCDimTwo.lean`): Lemma 2.1 generalized to arbitrary dimension $d$ and alphabet size $q$ (with
    $d = 2$ specialization
    `Papers.arxiv_2505_14641.two_le_vcDim_induce_two_of_three_collinear_and_off_line`).

---

### 2. Lemma 2.2 (`\label{vc2tight}`, Section 2.2.1) — Alphabet Threshold $q \ge 2$ for Exact VC-Dimension $1$

* **Source location (`arXiv:2505.14641v1`)**: Section 2.2.1, Lemma 2.2 (`\label{vc2tight}`, lines
  126–128).
* **Observation**: Unlike the other results in the paper (and Section 5.1, line 361, which
  explicitly analyzes $q = 1 \in \mathbb{N}$ as having VC-dimension $0$ before imposing $q \ge 2$
  for VC-dimension $1$), Lemma 2.2 quantifies over an unrestricted natural number $q$ while
  concluding that $(U_1(q), n(U_1(q)))$ has VC-dimension $1$. When $q \le 1$ (in particular at
  $q = 1$, where $|U_1(1)| = 2(1) - 1 = 1$), $H(2, q)$ has no edges, so every subset has induced
  VC-dimension $0$.
* **Lean counterexample**:
  * `Papers.arxiv_2505_14641.vcDim_induce_two_eq_zero_of_le_one` (`VCDimTwo.lean`): for $q \le 1$
    (including $q = 1$) and every $U \subseteq V(H(2, q))$, the induced VC-dimension is $0 \ne 1$.
* **Formalized statements**:
  * `Papers.arxiv_2505_14641.card_boxPackingSet` and
    `Papers.arxiv_2505_14641.vcDim_induce_boxPackingSet_le_one` (`VCDimTwo.lean`):
    $|U_1(q)| = 2q - (q \bmod 2)$ and $\mathrm{VC}(U_1(q)) \le 1$ for all $q \in \mathbb{N}$.
  * `Papers.arxiv_2505_14641.vcDim_induce_boxPackingSet` and
    `Papers.arxiv_2505_14641.exists_subset_two_card_two_mul_sub_mod_two_vcDim_eq_one`
    (`VCDimTwo.lean`): for all $q \ge 2$, $|U_1(q)| = 2q - (q \bmod 2)$ and
    $\mathrm{VC}(U_1(q)) = 1$.

---

### 3. Section 4.2 (Proof of Proposition 1.6 `\label{sharp4+}`) — Induced VC-Dimension of the Parity Hyperplane $U_d'(q)$

* **Source location (`arXiv:2505.14641v1`)**: Section 1, Proposition 1.6 (`\label{sharp4+}`, lines
  84–86) and Section 4.2 (lines 253–259).
* **Observation**: Proposition 1.6 states that for $d, q \ge 2$, there exists $U \subseteq
  V(H(d, q))$ of size $|U| = q^{d-1}$ such that $(U, n(U))$ has VC-dimension $1$. That existential
  statement holds as written for all $d, q \ge 2$. In Section 4.2 (line 259), however, the proof
  constructs the modular parity hyperplane
  $U_d'(q) = \{(x_1, \dots, x_d) \in \mathbb{Z}_q^d : x_d = \sum_{j=1}^{d-1} x_j\}$, verifies that
  $U_d'(q)$ has no adjacent vertices, and concludes from edgelessness that
  $\mathrm{VC}(U_d'(q), n(U_d'(q))) = 1$. Because $U_d'(q)$ is an independent set, every induced
  neighborhood is empty and no singleton can be shattered, so $\mathrm{VC}(U_d'(q), n(U_d'(q))) = 0$
  (matching Section 5.1, line 361).
* **Lean counterexample (proof construction)**:
  * `Papers.arxiv_2505_14641.vcDim_induce_parityHyperplane` and
    `Papers.arxiv_2505_14641.vcDim_induce_parityHyperplane_ne_one`
    (`SubcubeAndHyperplane.lean`): for all $d, q \ge 2$, `#(parityHyperplane d q) = q ^ (d - 1)`
    and its induced VC-dimension is $0 \ne 1$.
* **Formalized statement (Proposition 1.6 verbatim)**:
  * `Papers.arxiv_2505_14641.perturbedParityHyperplane` and
    `Papers.arxiv_2505_14641.exists_subset_card_pow_vcDim_eq_one`
    (`SubcubeAndHyperplane.lean`): replacing one vertex of $U_d'(q)$ by an adjacent off-hyperplane
    vertex preserves $|U| = q^{d-1}$ and yields a non-empty star subgraph (plus isolated vertices)
    of exact induced VC-dimension $1$ for all $d, q \ge 2$.

---

### 4. Proposition 1.7 and Section 4.3.2 (Proof of Lemma 4.2 `\label{3diagonals}`) — Parameter Thresholds and the $q = 6$ Construction

* **Source location (`arXiv:2505.14641v1`)**: Section 1, Proposition 1.7 (`\label{3sharp4+}`, lines
  90–92) and Section 4.3.2, Lemma 4.2 (`\label{3diagonals}`, lines 281–344).
* **Observation**:
  1. Proposition 1.7 states that for all $d, q \ge 2$, there exists a subset $U$ of $H(3, q)$ of
     size $|U| = 3q^{d-1}$ with induced VC-dimension at most $2$, whereas Section 4.3 works on
     $H(d, q)$ and restricts Lemma 4.2 to $d \ge 3$ and $q \ge 6$. On the printed carrier
     $H(3, q)$, $3q^{d-1} > q^3 = |V(H(3, q))|$ whenever $d \ge 4$ and $q \ge 2$. Even on $H(d, q)$,
     no such subset exists when $q = 2$ ($3 \cdot 2^{d-1} > 2^d$), when $d \ge 3$ and $q = 3$
     ($3 \cdot 3^{d-1} = 3^d$ forces $U = V(H(d, 3))$, which has VC-dimension $3$), or when
     $d \ge 3$ and $q = 4$ (within Corollary 1.4's regime $d, q \ge 4$: every subset of $H(3, 4)$
     of size $48$, and hence every subset of $H(d, 4)$ of size $\ge 3 \cdot 4^{d-1}$, already has
     induced VC-dimension $3$).
  2. Lemma 4.2 (`\label{3diagonals}`, $d \ge 3$ and $q \ge 6$) holds as stated for all $d \ge 3$
     and $q \ge 6$. In its proof (line 329), however, deducing $y_1 = w_1$ from
     $2(y_1 - w_1) \equiv 0 \pmod q$ when $\epsilon_w = \epsilon_y$ requires $2(2 - (-1)) = 6 \not\equiv
     0 \pmod q$ and fails at $q = 6$: in $H(3, 6)$, the three-coset diagonal set $U_3''(6)$ contains
     the rectangle $\{(0, 1, 0), (0, 4, 0), (3, 1, 0), (3, 4, 0)\}$ and shatters
     $\{(2, 4, 2), (5, 1, 2), (5, 4, 5)\}$, giving $\mathrm{VC}(U_3''(6)) = 3$.
* **Lean counterexamples**:
  * `Papers.arxiv_2505_14641.not_forall_subset_three_card_three_mul_pow_vcDim_le_two`
    (`ThreeSharpThresholds.lean`): direct negated-universal refutation of literal Proposition 1.7 on
    $H(3, q)$.
  * `Papers.arxiv_2505_14641.not_forall_subset_card_three_mul_pow_vcDim_le_two`
    (`ThreeSharpThresholds.lean`): direct negated-universal refutation of literal Proposition 1.7
    even after replacing $H(3, q)$ by $H(d, q)$.
  * `Papers.arxiv_2505_14641.not_exists_subset_three_card_three_mul_pow`
    (`ThreeSharpThresholds.lean`): refutes $|U| = 3q^{d-1}$ on $H(3, q)$ for all $d \ge 4, q \ge 2$.
  * `Papers.arxiv_2505_14641.not_exists_subset_card_three_mul_two_pow`
    (`ThreeSharpThresholds.lean`): refutes $q = 2$ on $H(d, 2)$ for all $d \ge 1$.
  * `Papers.arxiv_2505_14641.not_exists_subset_card_three_mul_three_pow_vcDim_le_two`
    (`ThreeSharpThresholds.lean`): refutes $q = 3$ on $H(d, 3)$ for all $d \ge 3$.
  * `Papers.arxiv_2505_14641.vcDim_induce_three_four_eq_three_of_card_ge_forty_eight` and
    `Papers.arxiv_2505_14641.not_exists_subset_card_three_mul_four_pow_vcDim_le_two`
    (`ThreeSharpThresholds.lean`): proves every subset of $H(d, 4)$ ($d \ge 3$) of size
    $\ge 3 \cdot 4^{d-1}$ has induced VC-dimension $3$.
  * `Papers.arxiv_2505_14641.exists_rectangle_subset_threeCosetDiagonalSet_three_six` and
    `Papers.arxiv_2505_14641.vcDim_induce_threeCosetDiagonalSet_three_six`
    (`RectanglesAndDiagonals.lean`): proves $U_3''(6)$ contains a rectangle and has induced
    VC-dimension $3$.
* **Formalized statements**:
  * `Papers.arxiv_2505_14641.vcDim_induce_threeCosetDiagonalSet` (`RectanglesAndDiagonals.lean`):
    $U_d''(q)$ avoids rectangles and has induced VC-dimension $2$ for all $d \ge 2$ and $q \ge 7$.
  * `Papers.arxiv_2505_14641.vcDim_induce_sixAryQuadraticSet` (`RectanglesAndDiagonals.lean`):
    a quadratic $(\mathbb{Z}_2 \times \mathbb{Z}_3)^d$ construction gives $|U| = 3 \cdot 6^{d-1}$
    and induced VC-dimension $2$ for all $d \ge 3$ at $q = 6$ by avoiding $7$-point
    $2 \times 2 \times 2$ subcubes.
  * `Papers.arxiv_2505_14641.exists_subset_card_three_mul_pow_vcDim_eq_two`
    (`RectanglesAndDiagonals.lean`): proves Lemma 4.2 verbatim for all
    $d \ge 3$ and $q \ge 6$.
  * `Papers.arxiv_2505_14641.exists_subset_card_three_mul_pow_vcDim_le_two`
    (`RectanglesAndDiagonals.lean`): proves Proposition 1.7 on $H(d, q)$ across
    `(d = 2 ∧ 3 ≤ q) ∨ (3 ≤ d ∧ 6 ≤ q)`.

---

### 5. Corollary 5.2 (`\label{phpCor2}`, Section 5.2) — Lower Bound $\ge 2$ vs. Exact Equality $= 2$

* **Source location (`arXiv:2505.14641v1`)**: Section 5.2, Corollary 5.2 (`\label{phpCor2}`, lines
  372–374).
* **Observation**: Corollary 5.2 states that for $d \ge 2$, $q \ge 4$, and $U \subseteq
  V(H(d, q, 2))$ with $|U| \ge 2q^{d-1}$, the VC-dimension of $(U, n(U))$ equals $2$. Because
  Proposition 5.1 establishes the lower bound $\mathrm{VC} \ge 2$ on a $2$-plane
  slice and $H(d, q, 2)$ has maximum VC-dimension at least $3$ when $q \ge 4$, dense subsets exceed
  VC-dimension $2$. (In addition, in Section 5.2.2, line 395, the single-row/column deletion step
  $2q - k - (\ell - 1) \ge 2(q - 1)$ does not hold when $k \ge 3$; Proposition 5.1 itself holds as
  stated via minimum row-column union induction.)
* **Lean counterexamples**:
  * `Papers.arxiv_2505_14641.not_forall_vcDim_dist_two_eq_two` (`OtherDistances.lean`): direct
    negated-universal refutation of literal Corollary 5.2.
  * `Papers.arxiv_2505_14641.vcDim_induce_univ_uniformHammingDistGraph_two_four` and
    `Papers.arxiv_2505_14641.vcDim_induce_univ_uniformHammingDistGraph_two_four_ne_two`
    (`OtherDistances.lean`): at $d = 2 \ge 2$ and $q = 4 \ge 4$, $U = V(H(2, 4, 2))$ satisfies
    $|U| = 16 \ge 8 = 2 \cdot 4^{2-1}$ and shatters $\{(0, 1), (1, 2), (2, 1)\}$, giving exact
    induced VC-dimension $3 \ne 2$.
* **Formalized statements**:
  * `Papers.arxiv_2505_14641.two_le_vcDim_induce_dist_two_of_two_mul_pow_le_card` and
    `Papers.arxiv_2505_14641.two_le_vcDim_induce_dist_two_of_four_le_of_two_mul_pow_le_card`
    (`OtherDistances.lean`): for all $d \ge 2$, $q \ge 3$ (and in particular $q \ge 4$), every
    subset $U \subseteq V(H(d, q, 2))$ with $|U| \ge 2q^{d-1}$ has induced VC-dimension at least
    $2$.

## Source & Attribution

- **Title**: *VC-dimension of subsets of Hamming graphs*
- **Author(s)**: Christopher Housholder, Layna Mangiapanello, Steven Senger
- **Copyright**: Copyright © 2026 Christopher Housholder, Layna Mangiapanello, Steven Senger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.14641 (`arXiv:2505.14641v1`); DOI: https://doi.org/10.1007/s00373-026-03046-4; Graphs and Combinatorics (Rank #209)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes all sections (Sections 1–5) of `arXiv:2505.14641v1` on the canonical
uniform $q$-ary Hamming graph `SimpleGraph.uniformHammingGraph d q` (`Fin d → Fin q`) and the
fixed-distance Hamming graph `Papers.arxiv_2505_14641.uniformHammingDistGraph d q t` (together
with `Papers.arxiv_2505_14641.hammingDistNeighborFamily d q t U` covering self-distance
$t = 0$). For a finite subset `U : Finset (Fin d → Fin q)`, the VC-dimension of $(U, n(U))$ is
formalized directly as the induced subgraph VC-dimension
`((SimpleGraph.uniformHammingGraph d q).induce (U : Set (Fin d → Fin q))).vcDim` (and proven equal
to the set-family VC-dimension of restricted neighborhoods `{U.filter (G.Adj u) | u ∈ U}`).
Statement discrepancies and proof-level notes in `arXiv:2505.14641v1` are documented with
compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Structure

* `Papers/arxiv_2505_14641/Configurations.lean`: Induced neighborhood set systems and shattering
  witnesses, universal upper bound $\mathrm{VC}(H(d, q)) \le 3$, rectilinear lines, rows, columns,
  and rectangles (`IsHammingRectangle`), fixed-distance Hamming graphs $H(d, q, t)$, and $2$-plane
  slice pigeonhole reductions.
* `Papers/arxiv_2505_14641/VCDimTwo.lean`: Section 1 and
  Section 2 — collinear triple plus
  off-line point criterion, $|U| \ge 2q^{d-1} + 1$ pigeonhole bound, $2 \times 2$ diagonal box
  packing $U_1(q)$, and odd-$q$ rectangle-corner parity bound $|U| \ge 2q$.
* `Papers/arxiv_2505_14641/VCDimThree.lean`: Section 1 and
  Section 3 — collinear quadruple necessity
  for $\mathrm{VC} = 3$ in $H(2, q)$, cyclic three-band construction $U_2(q)$ of size $3q$,
  vertical/horizontal fist configurations, inductive $|U| \ge 3q + 1$ threshold, and $|U| \ge
  3q^{d-1} + 1$ slice corollary.
* `Papers/arxiv_2505_14641/SubcubeAndHyperplane.lean`: Section 1 and Sections 4.1–4.2 — parity-shifted $2 \times 2 \times 2$ banner set $U_3(q)$
  in $H(3, q)$ of size $\frac{5}{4}q^2$ and VC-dimension $1$ for even $q \ge 4$, modular parity
  hyperplane $U_d'(q)$ ($\mathrm{VC} = 0$), and single-point perturbation of size $q^{d-1}$ and
  VC-dimension $1$ for all $d, q \ge 2$.
* `Papers/arxiv_2505_14641/RectanglesAndDiagonals.lean`: Section 1 and Section
  4.3 — line-or-rectangle necessity for $\mathrm{VC} =
  3$ in $H(d, q)$, punctured $3$-cube ($Q_3^-$) criterion, three-coset diagonal set $U_d''(q)$ for
  $q \ge 7$ (plus $q = 6$ rectangle witness), quadratic $(\mathbb{Z}_2 \times \mathbb{Z}_3)^d$
  construction for $q = 6$, verbatim Lemma 4.2 for $d \ge 3, q \ge 6$, and amended Proposition 1.7.
* `Papers/arxiv_2505_14641/ThreeSharpThresholds.lean`: Carrier-cardinality and small-alphabet
  obstructions for `\label{3sharp4+}` on $H(3, q)$ ($d \ge 4$), $H(d, 2)$, $H(d, 3)$ ($d \ge 3$),
  and $H(d, 4)$ ($d \ge 3$, via $216$-subcube double counting on $H(3, 4)$).
* `Papers/arxiv_2505_14641/OtherDistances.lean`: Section 1 and Section 5
  (degenerate cases)
  — evaluations at $d = q = 1$, $t > d$, and $t = 0$, row/column-pluck configurations, inductive
  $|U| \ge 2q$ bound and $(2q - 1)$-vertex zero-axis tightness in $H(2, q, 2)$, and repaired
  $|U| \ge 2q^{d-1}$ lower bound in $H(d, q, 2)$.

## Source-to-Lean Correspondence

| Source item (`hammingVC.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Proposition 1.1 | `VCDimTwo` | `Papers.arxiv_2505_14641.two_le_vcDim_induce_of_two_mul_pow_lt_card`, `Papers.arxiv_2505_14641.two_le_vcDim_induce_two_of_two_mul_lt_card` |
| Theorem 1.2 | `VCDimTwo` | `Papers.arxiv_2505_14641.vcDim_two_odd_and_tight`, `Papers.arxiv_2505_14641.vcDim_two_even_and_tight` |
| Theorem 1.3 | `VCDimThree` | `Papers.arxiv_2505_14641.vcDim_two_eq_three_and_tight` |
| Corollary 1.4 | `VCDimThree` | `Papers.arxiv_2505_14641.vcDim_induce_eq_three_of_three_mul_pow_lt_card` |
| Proposition 1.5 | `SubcubeAndHyperplane` | `Papers.arxiv_2505_14641.exists_subset_three_card_five_mul_sq_div_four_vcDim_eq_one`, `Papers.arxiv_2505_14641.vcDim_induce_shiftedCubeBannerSet` |
| Proposition 1.6 | `SubcubeAndHyperplane` | `Papers.arxiv_2505_14641.exists_subset_card_pow_vcDim_eq_one`, `Papers.arxiv_2505_14641.vcDim_induce_perturbedParityHyperplane` |
| Proposition 1.7 | `RectanglesAndDiagonals`, `ThreeSharpThresholds` | `Papers.arxiv_2505_14641.exists_subset_card_three_mul_pow_vcDim_le_two`, `Papers.arxiv_2505_14641.not_exists_subset_card_three_mul_four_pow_vcDim_le_two`, `Papers.arxiv_2505_14641.not_forall_subset_three_card_three_mul_pow_vcDim_le_two`, `Papers.arxiv_2505_14641.not_forall_subset_card_three_mul_pow_vcDim_le_two` |
| Theorem 1.8 | `OtherDistances` | `Papers.arxiv_2505_14641.vcDim_dist_two_ge_two_and_tight` |
| Lemma 2.1 | `VCDimTwo` | `Papers.arxiv_2505_14641.two_le_vcDim_induce_of_three_collinear_and_off_line`, `Papers.arxiv_2505_14641.two_le_vcDim_induce_two_of_three_collinear_and_off_line` |
| Lemma 2.2 | `VCDimTwo` | `Papers.arxiv_2505_14641.exists_subset_two_card_two_mul_sub_mod_two_vcDim_eq_one`, `Papers.arxiv_2505_14641.card_boxPackingSet`, `Papers.arxiv_2505_14641.vcDim_induce_boxPackingSet` |
| Lemma 2.3 | `VCDimTwo` | `Papers.arxiv_2505_14641.two_le_vcDim_induce_two_of_odd` |
| Lemma 3.1 | `VCDimThree` | `Papers.arxiv_2505_14641.exists_row_or_col_card_ge_four_of_vcDim_eq_three`, `Papers.arxiv_2505_14641.exists_row_or_col_card_ge_four_of_three_le_vcDim` |
| Lemma 3.2 | `VCDimThree` | `Papers.arxiv_2505_14641.exists_subset_two_card_three_mul_vcDim_lt_three`, `Papers.arxiv_2505_14641.vcDim_induce_threeBandSet_lt_three` |
| Lemma 3.3 | `VCDimThree` | `Papers.arxiv_2505_14641.vcDim_induce_two_eq_three_of_three_mul_lt_card` |
| Lemma 4.1 | `RectanglesAndDiagonals` | `Papers.arxiv_2505_14641.exists_line_four_or_rectangle_of_vcDim_eq_three`, `Papers.arxiv_2505_14641.exists_line_four_or_rectangle_of_three_le_vcDim` |
| Lemma 4.2 | `RectanglesAndDiagonals` | `Papers.arxiv_2505_14641.exists_subset_card_three_mul_pow_vcDim_eq_two` |
| Section 5.1 observations | `OtherDistances` | `Papers.arxiv_2505_14641.vcDim_hammingDistNeighborFamily_one_one`, `Papers.arxiv_2505_14641.vcDim_hammingDistNeighborFamily_of_gt`, `Papers.arxiv_2505_14641.vcDim_hammingDistNeighborFamily_zero` |
| Proposition 5.1 | `OtherDistances` | `Papers.arxiv_2505_14641.two_le_vcDim_induce_dist_two_of_two_mul_le_card` |
| Corollary 5.2 | `OtherDistances` | `Papers.arxiv_2505_14641.two_le_vcDim_induce_dist_two_of_two_mul_pow_le_card`, `Papers.arxiv_2505_14641.vcDim_induce_univ_uniformHammingDistGraph_two_four_ne_two`, `Papers.arxiv_2505_14641.not_forall_vcDim_dist_two_eq_two` |
| Lemma 5.3 | `OtherDistances` | `Papers.arxiv_2505_14641.two_le_vcDim_induce_dist_two_of_pluck` |
| Proposition 5.4 | `OtherDistances` | `Papers.arxiv_2505_14641.exists_subset_dist_two_card_two_mul_sub_one_vcDim_lt_two`, `Papers.arxiv_2505_14641.vcDim_induce_zeroAxisSet_lt_two` |
