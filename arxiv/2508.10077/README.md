# Formalization of `arXiv:2508.10077v1`: Proximity and Radius in Outerplanar Graphs with Bounded Faces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Dankelmann, Sonwabile Mafunda, and Sufiyan Mallu,
*"Proximity and radius in outerplanar graphs with bounded faces"* (`arXiv:2508.10077v1`, single
arXiv version submitted 13 Aug 2025; DOI `10.1016/j.disc.2026.115250`, *Discrete Mathematics*). All
declarations live inside `namespace Papers.arxiv_2508_10077` and are proved unconditionally
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using shared graph,
connectivity, outerplanarity, tree-splitting, centroid, and chordal-metric infrastructure.

All fourteen numbered theorems, propositions, lemmas, and corollaries of the paper—covering the
classical bounds (Section 1), outerplanar unique Hamiltonian cycle, weak dual tree, balanced
face-arc decomposition, proximity and remoteness bounds (Section 3), and chordal and bounded-face
radius bounds (Section 4)—hold as stated and are proved in full. Two worked-example claims in
Section 3 (the odd-$q$ proximity formula in Example 3.1 and the median/proximity/gap claims for
$H_{n,3}$ in Example 3.2) contain algebraic discrepancies that are formally refuted under
standard Lean axioms and replaced by their exact formulas; no downstream theorem in the paper
depends on either example (see `## Formalization Notes`).

## Formalization Notes

Formalization notes and verified statement discrepancies against the compiled source
`Proximity_Radius_in_Outerplanar_Graphs_with_Bounded_Faces.tex`
(`arXiv:2508.10077v1`, single arXiv version submitted 13 Aug 2025; DOI
`10.1016/j.disc.2026.115250`).

All fourteen numbered theorems, propositions, lemmas, and corollaries in the paper (Theorem 1.1,
Proposition 1.2, Theorem 3.1, Proposition 3.2, Proposition 3.3, Lemma 3.4, Theorem 3.5,
Corollary 3.6, Theorem 3.7, Corollary 3.8, Proposition 3.9, Theorem 4.1, Corollary 4.2, and
Theorem 4.3) hold as stated and are proved unconditionally under standard Lean axioms. Two worked
examples in Section 3 contain algebraic discrepancies that are formally refuted and repaired in the
Lean development; no downstream theorem depends on either example.

---

### 1. Statement Discrepancies in Worked Examples (Formally Disproved and Repaired)

### 1.1 Example 3.1 (odd $q \ge 5$): Proximity Formula (`Proximity_Radius_in_Outerplanar_Graphs_with_Bounded_Faces.tex:651–662`)

- **Compiled claim** (`Proximity_Radius_in_Outerplanar_Graphs_with_Bounded_Faces.tex:658–659`):
  For odd $q \ge 5$ and $n \ge q$ with $4 \mid (n - q)$, the paper states
  $$\pi(H_{n,q}) = \frac{n + 3}{8} + \frac{q^2 - 2q - 1}{8(n - 1)}.$$
- **Note**: The constant term in the second numerator is $+1$ rather than $-1$, so the
  claimed formula is strictly smaller than the actual proximity by $\frac{1}{4(n - 1)}$ for every
  admissible $(q, n)$. Concretely, for $q = 5$ and $n = 5$, $H_{5,5} \cong C_5$ has
  $\pi(C_5) = \frac{6}{4} = \frac{3}{2}$, whereas the claimed formula evaluates to
  $1 + \frac{25 - 10 - 1}{32} = \frac{23}{16} \ne \frac{3}{2}$.
- **Formal disproof and adjusted formulation** (`Papers/arxiv_2508_10077/ProximityAndRemoteness.lean`):
  - `Papers.arxiv_2508_10077.proximity_HnqOdd_ne_claimed`: proves
    `proximity (HnqOdd q n) ≠ claimedHnqOddFormula q n` for all odd $q \ge 5$, $n \ge q$ with
    $4 \mid (n - q)$, together with `isOuterplanar_HnqOdd`, `isVertexConnected_HnqOdd`, and
    `interiorFace_card_le_HnqOdd` verifying all standing hypotheses of Theorem 3.7.
  - `Papers.arxiv_2508_10077.proximity_HnqOdd_eq`: proves the exact formula
    $$\pi(H_{n,q}) = \frac{n + 3}{8} + \frac{q^2 - 2q + 1}{8(n - 1)}.$$
  - `Papers.arxiv_2508_10077.thm37Bound_sub_proximity_HnqOdd_lt_quarter`: verifies that the
    downstream sharpness conclusion (`L660–662`, gap from the Theorem 3.7 bound strictly less than
    $1/4$) still holds for the amended formula.
- **Minor notation notes in Example 3.1**:
  - `L644` (even $q \ge 4$): writes $i = 1, 2, \ldots, \frac{q-1}{2}$ and
    $2 \sum_{i=1}^{(q-1)/2} i$ even though $q$ is even (it should sum pairs $1 \le i \le q/2 - 1$
    plus the single antipode at distance $q/2$); the resulting formula (`L650`, proved as
    `proximity_HnqEven`) is unaffected.
  - `L655` (odd $q \ge 5$): writes the chord index set in decreasing form
    $\{\frac{n+q-2}{4} - 1, \frac{n+q-2}{4} - 2, \ldots, \frac{n-1}{2} - 1\}$ instead of the
    increasing interval $\{\frac{n+q-2}{4} - 1, \ldots, \frac{n-1}{2} - 1\}$.

### 1.2 Example 3.2 ($H_{n,3}$, $n \ge 10$): Median Vertex, Exact Proximity, and Asymptotic Gap (`Proximity_Radius_in_Outerplanar_Graphs_with_Bounded_Faces.tex:681–793`)

- **Compiled claims** (`Proximity_Radius_in_Outerplanar_Graphs_with_Bounded_Faces.tex:773–793`):
  1. (`L773`) "$a_0$ is a median vertex of $H_{n,3}$."
  2. (`L777–787`) $\pi(H_{n,3}) = \frac{n + 5}{8} + \frac{r_n}{8(n - 1)}$ where
     $r_n \in \{11, 8, 11, 12\}$ for $n \equiv 0, 1, 2, 3 \pmod 4$.
  3. (`L791–793`) "The value $\pi(H_{n,3})$ differs from the bound in Corollary 3.8 by a term that
     approaches $0$ as $n$ gets large."
- **Note**: All three claims fail for every $n \ge 10$ (all other conclusions in the paper are
  independent of Example 3.2):
  1. The transmission of $a_0$ is $\sigma(a_0, H_{n,3}) = 2k^2 - 3k + 1 + k'k$, whereas $b_1$ has
     $\sigma(b_1, H_{n,3}) = 2k^2 - 3k + k'k - k' + 2 \le \sigma(a_0, H_{n,3}) - 1$ (since
     $k' \ge 2$), and for $k' \in \{3, 4, 5\}$ vertex $b_2$ has even smaller transmission
     $\sigma(b_2, H_{n,3}) = 2k^2 - 3k + k'k - 2k' + 5$. Concretely at $n = 10$ ($k = 3, k' = 2$),
     $\sigma(a_0) = 16 > 15 = \sigma(b_1)$; at $n = 12$ ($k = 3, k' = 4$),
     $\sigma(a_0) = 22 > 19 = \sigma(b_1) > 18 = \sigma(b_2)$.
  2. Even at $a_0$ itself, $\overline{\sigma}(a_0, H_{n,3}) = \frac{n + 3}{8} + \frac{r_n}{8(n - 1)}$
     with the same remainders $r_n \in \{11, 8, 11, 12\}$ (`L779–785` miswrote $\frac{n + 5}{8}$ in
     place of $\frac{n + 3}{8}$), and $\pi(H_{n,3}) \le \overline{\sigma}(a_0)$ is strictly smaller
     still.
  3. Because $\pi(H_{n,3}) = \frac{n}{8} + O(1)$ while Corollary 3.8 gives
     $\frac{n + 5}{8} + \frac{3}{4(n - 1)}$, the gap exceeds $\frac{1}{4}$ for every $n \ge 10$ and
     approaches $\frac{1}{4}$ (rather than $0$) as $n \to \infty$.
- **Formal disproofs and exact values** (`Papers/arxiv_2508_10077/ExampleHn3Base.lean` and
  `Papers/arxiv_2508_10077/ExampleHn3.lean`):
  - `Papers.arxiv_2508_10077.isMaximalOuterplanar_HThree`: verifies that `HThree n hn` satisfies
    all standing hypotheses (maximal outerplanar of order $n \ge 10$).
  - `Papers.arxiv_2508_10077.distWeight_HThree_a0` and `avgDist_HThree_a0`: exact transmission
    and average distance at $a_0$ (`(n + 3)/8 + r_n/(8(n - 1))`).
  - `Papers.arxiv_2508_10077.not_isMedian_HThree_a0`: disproves `IsMedian (HThree n hn) (HThree_a0 n hn)` for all $n \ge 10$.
  - `Papers.arxiv_2508_10077.distWeight_HThree_b1`, `distWeight_HThree_b2`, `graphWeight_HThree`,
    and `proximity_HThree_eq`: exact minimum transmission and exact proximity
    $$\pi(H_{n,3}) = \frac{n^2 + 2n - c_{n \bmod 4}}{8(n - 1)}, \qquad
      (c_0, c_1, c_2, c_3) = (24, 43, 0, 7).$$
  - `Papers.arxiv_2508_10077.proximity_HThree_ne_claimed`: disproves
    `proximity (HThree n hn) = claimedHThreeFormula n` for all $n \ge 10$.
  - `Papers.arxiv_2508_10077.cor38Bound_sub_proximity_HThree_gt_quarter`: proves
    `cor38Bound n - proximity (HThree n hn) > 1 / 4` (with exact excess
    $(3 + c_{n \bmod 4}) / (8(n - 1))$) for all $n \ge 10$.

---

### 2. Internal Proof and Notation Notes (Theorems Hold Unconditionally)

These items concern intermediate proof steps or informal remarks; the corresponding theorem
statements hold verbatim and are proved in full under standard Lean axioms.

1. **Theorem 3.7, Case 2 (`Proximity_Radius_in_Outerplanar_Graphs_with_Bounded_Faces.tex:587–613`)**:
   - In Case 2 ($p_0 \ge (n - k + 1)/2$), the paper bounds $\sigma_{c'}(w, F)$ via
     $\sigma_{c'}(w, F) \le c'(v_1) + \lfloor k/2 \rfloor (n - k - c'(w) - c'(v_1))$ (`L587`) and
     obtains `L605–607`, then writes at $p_0 = (n - k + 1)/2$ that the right-hand side evaluates to
     $\frac{1}{8}(n^2 + 2n + k^2 - 6k + \frac{1}{2})$ (`L613`).
   - For even $k$ and odd $n - k$ (e.g. $k = 4, n = 9, p_0 = 3$), the bound in `L605–607` equals
     $4 + \frac{3}{2} + 2 \cdot 2 + 4 + \frac{9}{4} = \frac{63}{4} = 15.75 > 15.125 = \frac{121}{8}$,
     so the intermediate inequality `L587` using $\lfloor k/2 \rfloor$ is too coarse to yield
     the target bound (3.7.2) ($\sigma(w, G) \le \frac{n^2 + 4n + k^2 - 4k + 4}{8}$) directly.
   - Because each weight $p_i / 2$ from $P_i$ is split equally between the adjacent cycle vertices
     $v_i$ and $v_{i+1}$, the exact pair contribution satisfies
     $(d_F(v_0, v_i) + d_F(v_0, v_{i+1})) / 2 \le (k - 1)/2$ for all $i \ne 0$. Replacing
     $\lfloor k/2 \rfloor$ with $(k - 1)/2$ yields the sharp bound
     `case2_convex_quadratic_bound` (`Papers/arxiv_2508_10077/WeightedTreesAndCycles.lean` and
     `Papers/arxiv_2508_10077/ProximityBounds.lean`), proving Theorem 3.7 unconditionally.

2. **Theorem 4.3 (`Proximity_Radius_in_Outerplanar_Graphs_with_Bounded_Faces.tex:894, 943`)**:
   - `L894` writes $p_0 \le \frac{n - 2}{4}$ instead of $p_0 \le \frac{n - 2}{2}$ (from Lemma 3.4);
     $\ell \ge 1$ still holds since $\lfloor (p_0 + 2)/2 \rfloor \le \lfloor (n + 2)/4 \rfloor \le \lfloor (n + 4)/4 \rfloor$.
   - `L943` (Case 3.2, $p_i \le k - 1$) writes $d_G(u, x) \le 2k \le \frac{n + 4}{4}$; however
     $k \le \frac{n + 2}{4}$ only gives $2k \le \frac{n + 2}{2}$. Using integer floors in `L931`,
     $d_G(u, x) \le \lfloor k/2 \rfloor + \lfloor (p_i + 2)/2 \rfloor \le \lfloor k/2 \rfloor + \lfloor (k + 1)/2 \rfloor = k \le \lfloor (n + 2)/4 \rfloor \le \lfloor n/4 \rfloor + 1$,
     so Theorem 4.3 (`toNat_radius_le_quarter_add_one_of_face_le`) holds unconditionally.

3. **Section 4 Remark (`Proximity_Radius_in_Outerplanar_Graphs_with_Bounded_Faces.tex:969–971`)**:
   - Defining $q_n$ as the largest face bound guaranteeing $\mathrm{rad}(G) \le \frac{n}{4} + 1$,
     Theorem 4.3 yields the lower bound $q_n \ge \lfloor \frac{n + 2}{4} \rfloor$ (`L969` reverses the
     inequality sign to $q_n \le \frac{n + 2}{4}$), and the face-length radius lower bound
     $\mathrm{rad}(G) \ge \lfloor q/2 \rfloor \ge (q - 1)/2$ (`half_face_div_two_le_radius`,
     `half_face_sub_one_le_radius`) gives $q_n \le \frac{n}{2} + 3$ (while `L970` writes strict
     $<$).

## Source & Attribution

- **Title**: *Proximity and radius in outerplanar graphs with bounded faces*
- **Author(s)**: Peter Dankelmann, Sonwabile Mafunda, Sufiyan Mallu
- **Copyright**: Copyright © 2025 Peter Dankelmann, Sonwabile Mafunda, Sufiyan Mallu (preprint retained under CC BY 4.0; journal version DOI `10.1016/j.disc.2026.115250`).
- **Source**: https://arxiv.org/abs/2508.10077v1 (`arXiv:2508.10077v1`, submitted 13 Aug 2025); DOI: https://doi.org/10.1016/j.disc.2026.115250 (*Discrete Mathematics*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted and Repaired Example Claims

1. **Example 3.1, odd $q \ge 5$ (`Proximity_Radius_in_Outerplanar_Graphs_with_Bounded_Faces.tex:651–662`, `arXiv:2508.10077v1`)**:
   - **Refutation**: `Papers.arxiv_2508_10077.proximity_HnqOdd_ne_claimed` proves that
     $\pi(H_{n,q}) \ne \frac{n + 3}{8} + \frac{q^2 - 2q - 1}{8(n - 1)}$ (`claimedHnqOddFormula q n`)
     for all odd $q \ge 5$ and $n \ge q$ with $4 \mid (n - q)$ (with standing hypotheses verified by
     `isOuterplanar_HnqOdd`, `isVertexConnected_HnqOdd`, and `interiorFace_card_le_HnqOdd`).
   - **Exact repair**: `Papers.arxiv_2508_10077.proximity_HnqOdd_eq` proves
     $\pi(H_{n,q}) = \frac{n + 3}{8} + \frac{q^2 - 2q + 1}{8(n - 1)}$, and
     `Papers.arxiv_2508_10077.thm37Bound_sub_proximity_HnqOdd_lt_quarter` confirms the Theorem 3.7
     sharpness gap remains strictly less than $1/4$.
   - **Dependent results omitted**: None.
2. **Example 3.2, $H_{n,3}$ (`Proximity_Radius_in_Outerplanar_Graphs_with_Bounded_Faces.tex:681–793`, `arXiv:2508.10077v1`)**:
   - **Refutations**: Under `isMaximalOuterplanar_HThree` (all $n \ge 10$):
     - `Papers.arxiv_2508_10077.not_isMedian_HThree_a0` disproves the claim (`L773`) that $a_0$ is
       a median vertex of $H_{n,3}$ (`σ(b₁) < σ(a₀)`).
     - `Papers.arxiv_2508_10077.proximity_HThree_ne_claimed` disproves the claimed formula
       `claimedHThreeFormula n` (`L777–787`) for all $n \ge 10$.
     - `Papers.arxiv_2508_10077.cor38Bound_sub_proximity_HThree_gt_quarter` disproves the claim
       (`L791–793`) that the difference from the Corollary 3.8 bound approaches $0$ as $n \to \infty$,
       proving `cor38Bound n - proximity (HThree n hn) > 1 / 4` (with limit $1/4$).
   - **Exact repairs**: `Papers.arxiv_2508_10077.avgDist_HThree_a0`,
     `Papers.arxiv_2508_10077.distWeight_HThree_b1`,
     `Papers.arxiv_2508_10077.distWeight_HThree_b2`,
     `Papers.arxiv_2508_10077.graphWeight_HThree`, and
     `Papers.arxiv_2508_10077.proximity_HThree_eq` establish exact transmissions and
     $\pi(H_{n,3}) = \frac{n^2 + 2n - c_{n \bmod 4}}{8(n - 1)}$ for $(c_0, c_1, c_2, c_3) = (24, 43, 0, 7)$.
   - **Dependent results omitted**: None.

See `## Formalization Notes` for full details and internal proof-algebra notes on
Theorems 3.7 and 4.3 and the Section 4 remark.

## Module Map

- `Papers/arxiv_2508_10077.lean` — Root umbrella importing all eleven modules below.
- `Papers/arxiv_2508_10077/Defs.lean` — Graph-metric invariants (`avgDist`, `maxDistWeight`,
  `proximity`, `remoteness`, `IsMedian`), `IsMaximalOuterplanar`, weighted distances (`weightedDist`,
  `weightedTotalDist`, `IsWeightedMedian`), isomorphism invariance, and spanning-subgraph monotonicity.
- `Papers/arxiv_2508_10077/ClassicalBounds.lean` — Exact path/cycle weights and Theorem 1.1
  (Zelinka / Aouchiche–Hansen bounds and equality characterizations for proximity and remoteness)
  plus Proposition 1.2 (folklore radius bound $\mathrm{rad}(G) \le n / 2$).
- `Papers/arxiv_2508_10077/WeightedTreesAndCycles.lean` — Kariv–Hakimi weighted tree median theorem
  (Proposition 3.3), Dankelmann's weighted cycle total-distance bounds and equality criteria
  (Theorem 3.5, Corollary 3.6), and algebraic case bounds for Theorem 3.7.
- `Papers/arxiv_2508_10077/OuterplanarCycles.lean` — Leydold–Stadler unique Hamiltonian cycle
  characterization for `2`-connected outerplanar graphs (Theorem 3.1), non-crossing embeddings of
  finite outerplanar graphs, and maximal outerplanar `2`-connectivity and chordality.
- `Papers/arxiv_2508_10077/WeakDualBase.lean` — Intrinsic `InteriorFace`, `weakDual`, chord-splitting
  induction, Proposition 3.2 (weak dual is a tree), and face-length sum $\sum (\ell_i - 2) = n - 2$.
- `Papers/arxiv_2508_10077/WeakDual.lean` — Outer-arc decomposition around an interior face,
  component bijection for $G - V(F)$, and Lemma 3.4 (median face with components of size
  $\le (n - 2)/2$).
- `Papers/arxiv_2508_10077/ProximityBounds.lean` — Theorem 3.7, Corollary 3.8, and Proposition 3.9
  (remoteness upper bound and zig-zag maximal outerplanar sharpness family `zigzagMop`).
- `Papers/arxiv_2508_10077/ProximityAndRemoteness.lean` — Example 3.1 families `HnqEven` ($q \ge 4$
  even) and `HnqOdd` ($q \ge 5$ odd), exact proximities, Theorem 3.7 gap bounds, and the odd-$q$
  disproof and adjusted formulation.
- `Papers/arxiv_2508_10077/ExampleHn3Base.lean` — Construction of $H_{n,3}$ (`HThree`), maximal
  outerplanarity proof, `1`-Lipschitz coordinates, distances from $a_0$, and exact `avgDist` at $a_0$.
- `Papers/arxiv_2508_10077/ExampleHn3.lean` — Universal pairwise lower bound on $H_{n,3}$
  transmissions, exact transmissions of $b_1$ and $b_2$, `graphWeight_HThree`, exact proximity
  formula, and formal refutations of the Example 3.2 claims.
- `Papers/arxiv_2508_10077/RadiusBounds.lean` — Section 4: Theorem 4.1 (Chang–Nemhauser chordal
  relation), Corollary 4.2, Theorem 4.3 (bounded-face radius bound $\lfloor n/4 \rfloor + 1$),
  Example 4.1 (`ladderRadiusGraph`), and the Section 4 interior-face radius lower bound.

## Result Correspondence

| Source label (`Proximity_Radius_...tex:line`) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity notes | Status |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Thm 1.1 (`L106–117`) | `one_le_proximity`, `proximity_eq_one_iff`, `proximity_eq_one_iff_exists_degree`, `proximity_le_upper`, `proximity_eq_upper_iff`, `one_le_remoteness`, `remoteness_eq_one_iff`, `remoteness_le_half`, `remoteness_eq_half_iff` | Finite connected graph `G` with `2 ≤ Fintype.card V`. | Matches $1 \le \pi(G) \le \frac{n+1}{4} + \mathbf{1}_{2 \mid n}\frac{1}{4(n-1)}$, $1 \le \rho(G) \le \frac{n}{2}$, and all four equality iff characterizations. | `SimpleGraph`, `proximity`, `remoteness`, `pathGraph`, `cycleGraph`. | Proved on canonical `SimpleGraph` with `2 ≤ card V` guarding `(n - 1)` division. | `FAITHFUL` |
| Prop 1.2 (`L121–124`) | `two_mul_radius_le_card`, `toNat_radius_le_half_card` | Finite connected graph `G`. | `2 * G.radius ≤ card V` and `(G.radius.toNat : ℝ) ≤ card V / 2`. | `SimpleGraph.radius`, `SimpleGraph.Connected`. | Proved via spanning-tree reduction without extra assumptions. | `FAITHFUL` |
| Thm 3.1 (`L280–284`) | `isHamiltonian_iff_isVertexConnected_two`, `existsUnique_spanning_cycleGraph_of_isOuterplanar_isVertexConnected`, `toSubgraph_eq_of_isHamiltonianCycle` | Finite outerplanar graph with `3 ≤ card V` or `G.IsVertexConnected 2`. | `G.IsHamiltonian ↔ G.IsVertexConnected 2` and unique spanning `cycleGraph (card V)` subgraph. | `SimpleGraph.IsOuterplanar`, `SimpleGraph.IsVertexConnected`, `SimpleGraph.IsHamiltonian`, `cycleGraph`. | Matches Leydold–Stadler; no extra hypotheses. | `FAITHFUL` |
| Prop 3.2 (`L288–291`) | `weakDual_isTree`, `weakDual_isTree_of_isNoncrossingInterval` | Finite `2`-vertex-connected outerplanar graph `G`. | `(weakDual G).IsTree`. | `InteriorFace`, `weakDual`, `SimpleGraph.IsTree`. | Weak dual defined intrinsically via `cycleGraph`-induced faces. | `FAITHFUL` |
| Prop 3.3 (`L315–319`) | `IsTree.isWeightedMedian_iff_branchWeight_le_half`, `IsTree.exists_isWeightedMedian_branchWeight_le_half` | Finite tree `T` and nonnegative vertex weights `c`. | `IsWeightedMedian T c v ↔ branchWeight T c v ≤ (∑ x, c x) / 2`. | `SimpleGraph.IsTree`, `SimpleGraph.branchWeight`, `IsWeightedMedian`. | Exact Kariv–Hakimi characterization. | `FAITHFUL` |
| Lem 3.4 (`L329–346`) | `exists_interiorFace_component_ncard_le`, `exists_median_face_arc_decomposition` | Finite `2`-vertex-connected outerplanar graph `G`. | Exists `F : InteriorFace G` whose complement components have `ncard ≤ (card V - 2) / 2`. | `InteriorFace`, `weakDual`, `ConnectedComponent`, `arcFinset`. | Combines Prop 3.2, `sum_interiorFace_card_sub_two`, and Prop 3.3. | `FAITHFUL` |
| Thm 3.5 (`L348–359`) | `weightedTotalDist_cycleGraph_even`, `_eq_iff`, `weightedTotalDist_cycleGraph_odd`, `_eq_iff`, `weightedTotalDist_le_of_iso_cycleGraph_*`, `_eq_iff` | Graph isomorphic to `cycleGraph n` (`3 ≤ n`) with real vertex weights `c`. | Exact upper bounds `nN²/8` (even) and `(n² - 1)N²/(8n)` (odd) plus equality iff characterizations. | `weightedTotalDist`, `cycleGraph`, `cycleAntipodeIso`. | Even slightly generalizes to arbitrary real weights `c : V → ℝ`. | `GENERALIZES` |
| Cor 3.6 (`L363–386`) | `exists_weightedDist_le_of_iso_cycleGraph`, `exists_weightedDist_le_cycleGraph` | Graph isomorphic to `cycleGraph n` (`3 ≤ n`), nonnegative weights `c`. | Exists vertex `v` with `weightedDist G c v ≤ nN/4` (even) or `(n² - 1)N/(4n)` (odd). | `weightedDist`, `weightedTotalDist`, `exists_isWeightedMedian`. | Proved by median averaging contradiction from Thm 3.5. | `FAITHFUL` |
| Thm 3.7 (`L391–621`) | `proximity_le_of_isOuterplanar_isVertexConnected` | Finite `2`-vertex-connected outerplanar graph `G` with all interior faces of card `≤ q`. | `proximity G ≤ (n + 5)/8 + (q² - 4q + 9)/(8(n - 1))`. | `proximity`, `IsOuterplanar`, `IsVertexConnected`, `InteriorFace`. | Proved unconditionally (Case 2 tightened via `(k - 1)/2`; see `## Formalization Notes`). | `FAITHFUL` |
| Ex 3.1 even (`L626–650`) | `HnqEven`, `isOuterplanar_HnqEven`, `isVertexConnected_HnqEven`, `interiorFace_card_le_HnqEven`, `proximity_HnqEven`, `thm37Bound_sub_proximity_HnqEven_lt_quarter` | Even `q ≥ 4`, `q ≤ n`, `4 ∣ n - q`. | Exact `π(H_{n,q}) = (n+5)/8 + (q²-4q+5)/(8(n-1))` and gap `< 1/4`. | `HnqEven`, `proximity`, `InteriorFace`. | Verifies outerplanarity, `2`-connectivity, face bound, and sharpness. | `FAITHFUL` |
| Ex 3.1 odd (`L651–664`) | `HnqOdd`, `claimedHnqOddFormula`, `proximity_HnqOdd_eq`, `proximity_HnqOdd_ne_claimed`, `thm37Bound_sub_proximity_HnqOdd_lt_quarter` | Odd `q ≥ 5`, `q ≤ n`, `4 ∣ n - q`. | Refutes `(q² - 2q - 1)/(8(n - 1))` (`proximity_HnqOdd_ne_claimed`), repairs to `(q² - 2q + 1)/(8(n - 1))`, proves gap `< 1/4`. | `HnqOdd`, `proximity`, `InteriorFace`. | Counterexample `H_{5,5} ≅ C_5`; see `## Formalization Notes` §1.1. | `SOURCE_ERRATA_REPAIRED` |
| Cor 3.8 (`L672–675`) | `proximity_le_of_isMaximalOuterplanar` | Finite maximal outerplanar graph `G` with `2 ≤ card V`. | `proximity G ≤ (n + 5)/8 + 3/(4(n - 1))`. | `IsMaximalOuterplanar`, `proximity`. | Handles `n = 2` directly and `n ≥ 3` via Thm 3.7 with `q = 3`. | `FAITHFUL` |
| Ex 3.2 (`L681–793`) | `HThree`, `isMaximalOuterplanar_HThree`, `distWeight_HThree_a0`, `avgDist_HThree_a0`, `distWeight_HThree_b1`, `distWeight_HThree_b2`, `graphWeight_HThree`, `not_isMedian_HThree_a0`, `proximity_HThree_eq`, `proximity_HThree_ne_claimed`, `cor38Bound_sub_proximity_HThree_gt_quarter` | `n ≥ 10`. | Disproves median status of `a₀`, claimed formula, and `o(1)` gap; proves exact `π(H_{n,3}) = (n² + 2n - c_r)/(8(n - 1))` and gap `> 1/4`. | `HThree`, `IsMaximalOuterplanar`, `IsMedian`, `proximity`. | See `## Formalization Notes` §1.2; no downstream theorem depends on Ex 3.2. | `SOURCE_ERRATA_REPAIRED` |
| Prop 3.9 (`L806–833`) | `remoteness_cycleGraph`, `remoteness_le_of_isOuterplanar_isVertexConnected`, `zigzagMop`, `isMaximalOuterplanar_zigzagMop`, `remoteness_zigzagMop` | Finite `2`-vertex-connected outerplanar `G`; `n ≥ 3` for `zigzagMop`. | Exact cycle/zig-zag remoteness `(n + 1)/4 + 1/(4(n - 1))` (even) or `(n + 1)/4` (odd), upper bound for all `G`. | `remoteness`, `zigzagMop`, `IsMaximalOuterplanar`. | Sharpness proved for every `n ≥ 3` via maximal outerplanar `zigzagMop n`. | `FAITHFUL` |
| Thm 4.1 (`L854–857`) | `two_mul_radius_sub_two_le_diam_of_isChordal` | Finite connected chordal graph `G`. | `2 * G.radius.toNat - 2 ≤ G.diam ∧ G.diam ≤ 2 * G.radius.toNat`. | `SimpleGraph.IsChordal`, `SimpleGraph.radius`, `SimpleGraph.diam`. | Lower bound via Chang–Nemhauser; upper bound via `ediam_le_two_mul_radius`. | `FAITHFUL` |
| Cor 4.2 (`L861–871`) | `diam_le_half_card_of_isVertexConnected_two`, `toNat_radius_le_quarter_add_one_of_isMaximalOuterplanar` | Finite nonempty maximal outerplanar graph `G`. | `G.radius.toNat ≤ Fintype.card V / 4 + 1`. | `IsMaximalOuterplanar`, `IsChordal`, `SimpleGraph.radius`. | Handles `n ≤ 2` directly and `n ≥ 3` via Thm 4.1 + Menger diameter bound. | `FAITHFUL` |
| Thm 4.3 (`L875–948`) | `toNat_radius_le_quarter_add_one_of_face_le` | Finite `2`-vertex-connected outerplanar `G` with all interior faces of card `≤ (card V + 2) / 4`. | `G.radius.toNat ≤ Fintype.card V / 4 + 1`. | `InteriorFace`, `IsOuterplanar`, `IsVertexConnected`, `SimpleGraph.radius`. | Proved unconditionally (with Case 3.2 floor correction noted in `## Formalization Notes`). | `FAITHFUL` |
| Ex 4.1 (`L953–962`) | `ladderRadiusGraph`, `isOuterplanar_ladderRadiusGraph`, `isVertexConnected_ladderRadiusGraph`, `interiorFace_card_le_four_ladderRadiusGraph`, `toNat_radius_ladderRadiusGraph` | `n ≥ 4`. | `ladderRadiusGraph n hn` is `2`-connected outerplanar with faces `≤ 4` and exact radius `n / 4 + 1`. | `ladderRadiusGraph`, `InteriorFace`, `SimpleGraph.radius`. | Proves sharpness for all even and odd `n ≥ 4`. | `FAITHFUL` |
| Sec 4 Remark (`L965–972`) | `half_face_div_two_le_radius`, `half_face_sub_one_le_radius` | Finite connected outerplanar `G` with interior face `F`. | `F.1.card / 2 ≤ G.radius.toNat` and `(F.1.card - 1) / 2 ≤ G.radius.toNat`. | `InteriorFace`, `SimpleGraph.IsOuterplanar`, `SimpleGraph.radius`. | Proves the exact face-length lower bound on radius; see `## Formalization Notes` §2.3. | `FAITHFUL` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2508_10077
lake exe axioms --module Papers.arxiv_2508_10077
```
