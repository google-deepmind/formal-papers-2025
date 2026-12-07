# Formalization of arXiv:2511.13693 — *A Note on Large Degenerate Induced Subgraphs in Sparse Graphs*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Alexander Clow, Sean Kim, and Ladislav Stacho, *A Note on Large Degenerate Induced
  Subgraphs in Sparse Graphs* ([arXiv:2511.13693](https://arxiv.org/abs/2511.13693); published in
  *The Electronic Journal of Combinatorics*, DOI: https://doi.org/10.37236/14959)
- **Source**: `main.tex`
- **Upstream `PaperLib` modules**:
  - `PaperLib.Combinatorics.SimpleGraph.Degeneracy`
  - `PaperLib.Combinatorics.SimpleGraph.InducedDegenerate`
  - `PaperLib.Combinatorics.SimpleGraph.DegeneracyRatio`
  - `PaperLib.Combinatorics.RibbonGraph.RotationMap.TriangleFreeGenus`
  - `PaperLib.Combinatorics.RibbonGraph.RotationMap.SurfaceDegeneracy`

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The four open conjectures in
  Section 4 (Conjecture 4.1 at `main.tex:399`, Conjecture 4.2 at `main.tex:403`, Conjecture 4.4
  at `main.tex:438`, and Conjecture 4.5 at `main.tex:452`) are formalized as `Prop` definitions in
  `PaperLib` (`SimpleGraph.TwoDegenerateInducedForestConjecture`,
  `SimpleGraph.DegeneracyInducedRatioConjecture`, `SimpleGraph.InducedForestGenusHalfConjecture`,
  and `SimpleGraph.GirthInducedForestRatioConjecture`, characterized in
  `Papers.arxiv_2511_13693.conj_two_degen_iff`,
  `Papers.arxiv_2511_13693.conj_degeneracy_ratio_iff`,
  `Papers.arxiv_2511_13693.conj_half_forest_iff`, and
  `Papers.arxiv_2511_13693.conj_girth_iff`) and passed explicitly as hypotheses where needed
  (`Papers.arxiv_2511_13693.half_forest_conjecture_witness_bounds`); unconditional base cases,
  lower bounds, and refutations are proved strictly under standard Lean axioms.

## Source & Attribution

- **Title**: *A Note on Large Degenerate Induced Subgraphs in Sparse Graphs*
- **Author(s)**: Alexander Clow, Sean Kim, Ladislav Stacho
- **Copyright**: Copyright © 2025 Alexander Clow, Sean Kim, Ladislav Stacho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.13693 (`arXiv:2511.13693v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

All paper declarations reside inside `namespace Papers.arxiv_2511_13693`:

1. **Degenerate Graphs, Alon–Kahn–Seymour Bounds, and Theorem 1.1 (`DegenerateSubgraphs.lean`)**:
   - Proves equivalence of subgraph degeneracy (`SimpleGraph.IsSubgraphDegenerate`), earlier- and
     later-neighbor elimination orderings (`isSubgraphDegenerate_iff_exists_laterNeighbor_card_le`),
     and $d = 0, 1$ identifications (`zero_one_degenerate_characterization`).
   - Recovers the Alon–Kahn–Seymour (1987) degree-sum bound, Caro–Wei specialization, clique-union
     tightness (`aks_tightness_disjointUnion_cliques`), average-degree bound ($D \ge 2d$), and
     $k$-degenerate specialization ($\frac{(d + 1)n}{2k + 1} \le \alpha_d(G)$), along with the sharp
     edge bound $|E| \le kn - k(k+1)/2$ and compiling disproofs of the line-94 equality claim
     $D = 2k$ for $k > 0$.
   - Proves `thm_main_degen`: for $d < k$ and finite $k$-degenerate
     $G$, $\alpha_d(G) \ge \max\bigl\{\frac{(d+1)n}{k+d+1}, n - \alpha_{k-d-1}(G)\bigr\}$ together with
     the vertex partition $V(G) = X \sqcup Y$ into $d$-degenerate $G[X]$ and $(k - d - 1)$-degenerate
     $G[Y]$.
   - Establishes the two-sided ratio bounds for $\alpha_d(k)$, the minimum-independence-number
     sharpening $\frac{(d+1)n}{k+1} \le \alpha_d(G)$, the exact evaluation $\alpha_1(3) = 1/2$, and
     the subdivided-$K_4$ witness $\alpha_1(2) \le 3/5 < 2/3$.
   - Verifies joint intended-domain non-vacuity and tightness on subdivided $K_4$ ($K_4'$), $K_4$,
     and $K_4 \sqcup P_4$.
2. **Bounded-Genus Surfaces, Euler Bounds, Theorem 1.2, and Half-Forest Conjecture (`SurfaceBounds.lean`)**:
   - Proves the repaired triangle-free Euler bound `lemma_euler_tri_free` ($|E| \le 2n + 4g - 4$
     under $|V| \ge 3 \lor g \ge 1$), paired with compiling disproofs on $K_0, K_1, K_2$ at $g = 0$.
   - Proves `lemma_large_min_degree` ($k \ge 1$, $\delta(G) \ge k + 6$ implies $|V| < 12g / k$) and the
     linear/asymptotic $\alpha_6(G) = (1 - o(1))n$ corollary (`alpha_six_bounded_genus_linear`,
     `alpha_six_bounded_genus_asymptotic`).
   - Proves `bipartite_crossing_surface_bound` ($(d - 1)|V| - 4g + 4 \le (d + 1)\alpha_d(G)$) and the
     repaired five-part surface theorem `thm_surfaces` ($d = 1..5$) over integer genus bounds
     $(G.\mathrm{graphGenus} : \mathbb{Z}) \le g$, paired with $K_{12}$ ($\mathrm{graphGenus} = 6$)
     counterexamples refuting the printed $-2g$ / $-g$ coefficients at $d = 4, 5$ and small-order
     counterexamples on $K_0, K_1$.
   - Characterizes `SimpleGraph.InducedForestGenusHalfConjecture` (`conj_half_forest_iff`), proves the
     triangle-free planar half-forest bound (`triangle_free_planar_half_forest`), derives
     additive-constant lower bounds $C \ge 3/2$ ($g = 1$ via $K_7$) and $C \ge 4$ ($g = 6$ via
     $K_{12}$), and verifies joint non-vacuity on $K_{4,4}$, $K_{12}$, and $K_4$.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations (`Papers.arxiv_2511_13693.*`) |
| :--- | :--- | :--- |
| Sec. 1 & 2, definitions & Lick–White ordering equivalence (`main.tex:69–75, 211–214`) | `DegenerateSubgraphs.lean` | `SimpleGraph.IsSubgraphDegenerate`, `SimpleGraph.IsDegenerate`, `SimpleGraph.degeneracy`, `SimpleGraph.inducedDegenerateNum`, `isSubgraphDegenerate_iff_exists_laterNeighbor_card_le`, `zero_one_degenerate_characterization` |
| Sec. 1, Alon–Kahn–Seymour bounds, Caro–Wei, clique tightness, average-degree bound & line-94 note (`main.tex:78–96`) | `DegenerateSubgraphs.lean` | `aks_degree_sum_and_caro_wei`, `aks_tightness_disjointUnion_cliques`, `aks_average_degree_lower_bound`, `k_degenerate_avg_degree_le`, `k_degenerate_avg_degree_lt_of_pos`, `card_edgeFinset_le_sub_choose_two_of_isSubgraphDegenerate`, `erratum_line94_no_equality_of_pos`, `erratum_line94_k2_witness`, `erratum_line94_k4_witness`, `aks_k_degenerate_lower_bound` |
| Sec. 1 & 2, Theorem 1.1 & proof (`main.tex:139–147, 217–284`) | `DegenerateSubgraphs.lean` | `thm_main_degen`, `thm_main_degen_isDegenerate`, `thm_main_degen_bound`, `nonvacuity_subdivided_k4_witness`, `nonvacuity_disjoint_sum_k4_p4_witness` |
| Sec. 1, $\alpha_d(k)$, min-$\alpha_0$ corollary, $\alpha_1(3) = 1/2$, subdivided-$K_4$ witness (`main.tex:150–174`) | `DegenerateSubgraphs.lean` | `SimpleGraph.degeneracyInducedRatioInf`, `alpha_d_k_two_sided_bounds`, `alpha_one_k_two_sided_bounds`, `inducedDegenerateNum_ge_of_min_indepNum`, `alpha_one_three_eq_half`, `subdivided_k4_ratio_witness`, `nonvacuity_completeGraph_fin_four_witness` |
| Sec. 1 & 3, Theorem 1.2 & proof (`main.tex:180–189, 340–390`) | `SurfaceBounds.lean` | `bipartite_crossing_surface_bound`, `thm_surfaces_d1`, `thm_surfaces_d1_strong`, `thm_surfaces_d2`, `thm_surfaces_d3`, `thm_surfaces_d4`, `thm_surfaces_d5`, `thm_surfaces`, `erratum_surfaces_d4_k12`, `erratum_surfaces_d5_k12`, `erratum_surfaces_small_order_guards`, `witness_surfaces_k44`, `witness_surfaces_k12`, `witness_planar_k4` |
| Sec. 3, Lemma 3.1 (`main.tex:301–312`) | `SurfaceBounds.lean` | `lemma_euler_tri_free`, `lemma_euler_tri_free_edgeFinset`, `erratum_euler_tri_free_k0`, `erratum_euler_tri_free_k1`, `erratum_euler_tri_free_k2` |
| Sec. 3, $\alpha_6(G) = (1 - o(1))n$ remark & Lemma 3.2 (`main.tex:321–335`) | `SurfaceBounds.lean` | `lemma_large_min_degree_cleared`, `lemma_large_min_degree`, `alpha_six_bounded_genus_linear`, `alpha_six_bounded_genus_linear_pos`, `alpha_six_bounded_genus_asymptotic` |
| Sec. 4, Conjectures 4.1 & 4.2 (`main.tex:399–405`) | `DegenerateSubgraphs.lean` | `conj_two_degen_iff`, `conj_degeneracy_ratio_iff`, `degeneracy_ratio_conjectures_settled_cases` |
| Sec. 4, Problem 4.3 on integer programs for $\alpha_d(G)$, $d \ge 2$ (`main.tex:429–432`) | *Informal open algorithmic problem* | Open complexity/IP-formulation question (asks to determine an integer program or prove none exists; not a formalizable theorem claim) |
| Sec. 4, Conjecture 4.4 & triangle-free planar case (`main.tex:438–444`) | `SurfaceBounds.lean` | `conj_half_forest_iff`, `triangle_free_planar_half_forest`, `half_forest_constant_lower_bounds`, `half_forest_conjecture_witness_bounds`, `not_inducedForestGenusHalf_one_zero` |
| Sec. 4, Conjecture 4.5, girth-$3$ remark & disjoint $k$-cycles tightness (`main.tex:448–454`) | `DegenerateSubgraphs.lean` | `conj_girth_iff`, `girth_three_and_disjoint_cycle_tightness` |

## Formalization Notes

Four boundary-guard, equality, and genus-coefficient adjustments relative to the literal text of
`main.tex` are documented below, each with (1) exact source location, (2) mathematical explanation,
(3) compiling Lean 4 counterexample(s) satisfying all remaining original hypotheses, and (4) sharp
repaired theorem(s):

1. **Section 1 (`main.tex:94`)**: Equality $D = 2k$ fails for all nonempty finite $k$-degenerate
   graphs with $k > 0$ (including maximally $k$-degenerate $K_2$ and $K_4$).
2. **Lemma 3.1 (`main.tex:302`)**: Fails at $g = 0$ on $K_0, K_1, K_2$; repaired under
   $|V| \ge 3 \lor g \ge 1$.
3. **Theorem 1.2 (`main.tex:186–187`, $d = 4, 5$)**: Under orientable genus ($2 - 2g$),
   printed $-2g$ and $-g$ fail on $K_{12}$ ($\mathrm{graphGenus} = 6$); repaired to $-4g$ and $-2g$.
4. **Theorem 1.2 (`main.tex:183–187`, small-order guards)**: Unguarded bounds fail on $K_0$
   and $K_1$; repaired with sharp vertex/genus guards.

---

### 1. Non-existence of finite nonempty $k$-degenerate graphs with average degree $2k$ ($k \ge 1$) (Section 1, `main.tex:94`)

1. **Source location**: `main.tex`, Section 1, line 94:
   *"Observe that every $k$-degenerate graph has average degree at most $2k$, with equality for any maximally $k$-degenerate graph."*
2. **Counterexample explanation**: In any $k$-degeneracy ordering $v_1, \dots, v_n$ of a finite
   $k$-degenerate graph on $n \ge 1$ vertices, the first vertex $v_1$ has $0$ earlier neighbors
   (and for $n \ge k$, the first $k$ vertices have at most $0 + 1 + \dots + (k - 1) = k(k - 1)/2$
   earlier edges), giving $|E(G)| \le k(n - 1)$ unconditionally and
   $|E(G)| \le kn - k(k + 1)/2$ whenever $k \le n$. Consequently, for every $k \ge 1$ and every
   nonempty finite $k$-degenerate graph, the average degree satisfies
   $$D = \frac{2|E(G)|}{n} \le 2k - \frac{2k}{n} < 2k$$
   strictly. Every maximally $k$-degenerate graph with $k \ge 1$ (such as $K_2$ for $k = 1$, with
   $D = 1 < 2$, or $K_4$ for $k = 3$, with $D = 3 < 6$) achieves the sharp edge count
   $|E(G)| = kn - k(k + 1)/2$ rather than $kn$, so $D = 2k$ only occurs at $k = 0$ (edgeless
   graphs) or asymptotically as $n \to \infty$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2511_13693/DegenerateSubgraphs.lean`):
   - `Papers.arxiv_2511_13693.erratum_line94_no_equality_of_pos` (universal disproof for all
     $k > 0$ and all nonempty finite $k$-degenerate graphs)
   - `Papers.arxiv_2511_13693.erratum_line94_k2_witness` (maximally $1$-degenerate $K_2$,
     average degree $1 \ne 2$)
   - `Papers.arxiv_2511_13693.erratum_line94_k4_witness` (maximally $3$-degenerate $K_4$,
     average degree $3 \ne 6$)
4. **Sharp repaired theorems** (`Papers/arxiv_2511_13693/DegenerateSubgraphs.lean`):
   - `Papers.arxiv_2511_13693.k_degenerate_avg_degree_le` ($D \le 2k$)
   - `Papers.arxiv_2511_13693.k_degenerate_avg_degree_lt_of_pos` ($k > 0, V \ne \emptyset \implies D < 2k$)
   - `Papers.arxiv_2511_13693.card_edgeFinset_le_sub_choose_two_of_isSubgraphDegenerate`
     ($k \le |V| \implies |E(G)| \le k|V| - k(k + 1)/2$)

---

### 2. Missing small-order guard $|V| \ge 3 \lor g \ge 1$ in the triangle-free Euler bound (Section 3, Lemma 3.1, `main.tex:301–303`)

1. **Source location**: `main.tex`, Section 3, Lemma 3.1 (`main.tex:301–303`):
   *"If $G$ is a triangle-free graph with genus at most $g$, then $|E(G)| \le 2n + 4g - 4$."*
2. **Counterexample explanation**: When $g = 0$ (planar graphs) and $n \le 2$, the right-hand side
   $2n + 4g - 4$ equals $-4$ ($n = 0$), $-2$ ($n = 1$), and $0$ ($n = 2$), whereas the triangle-free
   planar graphs $K_0$, $K_1$, and $K_2$ satisfy $|E(K_0)| = 0 > -4$, $|E(K_1)| = 0 > -2$, and
   $|E(K_2)| = 1 > 0$. (The proof's face-degree bound $4F \le 2|E|$ requires $|E| \ge 2$ or $F \ge 1$
   with no length-$2$ boundary walks, failing on $K_0$, $K_1$, $K_2$.) Adjoining the sharp guard
   $|V| \ge 3 \lor g \ge 1$ eliminates all three counterexamples while keeping the bound tight (e.g.
   on $K_{4,4}$ at $g = 1$, where $16 = 2\cdot 8 + 4\cdot 1 - 4$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2511_13693/SurfaceBounds.lean`):
   - `Papers.arxiv_2511_13693.erratum_euler_tri_free_k0` ($K_0$ at $g = 0$)
   - `Papers.arxiv_2511_13693.erratum_euler_tri_free_k1` ($K_1$ at $g = 0$)
   - `Papers.arxiv_2511_13693.erratum_euler_tri_free_k2` ($K_2$ at $g = 0$, wrapping
     `SimpleGraph.not_int_euler_bound_top_fin_two`)
4. **Sharp repaired theorems** (`Papers/arxiv_2511_13693/SurfaceBounds.lean`):
   - `Papers.arxiv_2511_13693.lemma_euler_tri_free`
   - `Papers.arxiv_2511_13693.lemma_euler_tri_free_edgeFinset`

---

### 3. Genus coefficients for $d = 4$ and $d = 5$ in Theorem 1.2 (Section 1, `main.tex:186–187` vs. Section 3 proof, `main.tex:365–374`)

1. **Source location**: `main.tex`, Section 1, Theorem 1.2, fourth and fifth bullets (`main.tex:186–187`):
   - *"$\alpha_4(G) \ge \frac{3n - 2g + 4}{5}$"* (`main.tex:186`)
   - *"$\alpha_5(G) \ge \frac{2n - g + 2}{3}$"* (`main.tex:187`)
   compared with the proof in Section 3 (`main.tex:365–374`):
   *"Combining these facts we obtain $|B| \ge n - \frac{2n + 4g - 4}{d + 1}$."*
2. **Counterexample explanation**: Throughout Section 3, the paper uses the orientable genus
   Euler bound $\chi \ge 2 - 2g$ (`2 - 2g \le n - |E|/2` on line 310, `n - |E|/3 > -2g` on line
   332, and `12g`, `24g` on lines 333, 380–388). Under orientable genus (`SimpleGraph.graphGenus`),
   substituting $|E(H)| \le 2n + 4g - 4$ into $|B| \ge n - \frac{2n + 4g - 4}{d + 1}$ yields:
   - $d = 4$: $\frac{5n - (2n + 4g - 4)}{5} = \frac{3n - 4g + 4}{5}$ (not $\frac{3n - 2g + 4}{5}$);
   - $d = 5$: $\frac{6n - (2n + 4g - 4)}{6} = \frac{2n - 2g + 2}{3}$ (not $\frac{2n - g + 2}{3}$).
   The complete graph $K_{12}$ has orientable genus $g(K_{12}) = 6$ (realized by an
   $A_4$-equivariant triangular rotation system with $44$ triangular faces in
   `SimpleGraph.graphGenus_top_fin_twelve`), $\alpha_4(K_{12}) = 5$, and $\alpha_5(K_{12}) = 6$.
   The printed formulas give
   $$\frac{3(12) - 2(6) + 4}{5} = \frac{28}{5} > 5 = \alpha_4(K_{12}), \qquad
     \frac{2(12) - 6 + 2}{3} = \frac{20}{3} > 6 = \alpha_5(K_{12}),$$
   refuting both printed inequalities on $K_{12}$. (Remark: at $d = 2$, the printed $-2g$
   in $\frac{n - 2g + 4}{3}$ is also stronger than the proof's $\frac{n - 4g + 4}{3}$, yet holds
   for orientable genus via the Alon–Kahn–Seymour tangent bounds `11n - 2|E| ≤ 12 a_2` and
   `45n - 6|E| ≤ 64 a_2`, as proved in `SurfaceDegeneracy.lean`. Note also that lines 306 and 331
   say "Euler genus" in prose before immediately writing $2 - 2g$ and $-2g$; if $g$ had instead
   been Euler genus $g_{\mathrm{eu}} = 2 - \chi$, then $2 - g_{\mathrm{eu}}$ gives
   $|E| \le 2n + 2g_{\mathrm{eu}} - 4$ and matches $-2g$ and $-g$ at $d = 4, 5$, but contradicts the
   paper's own lines 310, 332, 365, and 380–388.)
3. **Compiling Lean counterexamples** (`Papers/arxiv_2511_13693/SurfaceBounds.lean`):
   - `Papers.arxiv_2511_13693.erratum_surfaces_d4_k12` (wrapping `not_printed_d4_bound_top_fin_twelve`)
   - `Papers.arxiv_2511_13693.erratum_surfaces_d5_k12` (wrapping `not_printed_d5_bound_top_fin_twelve`)
4. **Sharp repaired theorems** (`Papers/arxiv_2511_13693/SurfaceBounds.lean`):
   - `Papers.arxiv_2511_13693.bipartite_crossing_surface_bound`
   - `Papers.arxiv_2511_13693.thm_surfaces_d4` ($\frac{3n - 4g + 4}{5} \le \alpha_4(G)$)
   - `Papers.arxiv_2511_13693.thm_surfaces_d5` ($\frac{2n - 2g + 2}{3} \le \alpha_5(G)$)
   - `Papers.arxiv_2511_13693.thm_surfaces`

---

### 4. Missing small-order guards in Theorem 1.2 (Section 1, `main.tex:180–189`)

1. **Source location**: `main.tex`, Section 1, Theorem 1.2 (`main.tex:180–189`), all five bullets.
2. **Counterexample explanation**: Because $\alpha_d(K_0) = 0$ and $\alpha_d(K_1) = 1$ (with
   $g(K_0) = g(K_1) = 0$), the unguarded surface inequalities fail at the boundary pairs:
   - $d = 1$: $(K_0, g = 0)$ gives $\frac{2\cdot 0 - 24\cdot 0 + 2}{7} = \frac{2}{7} > 0 = \alpha_1(K_0)$.
   - $d = 2$: $(K_0, g = 0)$ gives $\frac{4}{3} > 0$; $(K_0, g = 1)$ gives $\frac{2}{3} > 0$;
     $(K_1, g = 0)$ gives $\frac{5}{3} > 1$.
   - $d = 3$: $(K_0, g = 0)$ gives $1 > 0$; $(K_1, g = 0)$ gives $\frac{3}{2} > 1$.
   - $d = 4$ (even after the genus-coefficient repair): $(K_0, g = 0)$ gives $\frac{4}{5} > 0$;
     $(K_1, g = 0)$ gives $\frac{7}{5} > 1$.
   - $d = 5$ (even after the genus-coefficient repair): $(K_0, g = 0)$ gives $\frac{2}{3} > 0$;
     $(K_1, g = 0)$ gives $\frac{4}{3} > 1$.
   Adding the sharp guards $|V| \ge 1 \lor g \ge 1$ ($d = 1$), $|V| + g \ge 2$ ($d = 2$), and
   $|V| \ge 2 \lor g \ge 1$ ($d = 3, 4, 5$) repairs all five inequalities cleanly.
3. **Compiling Lean counterexample** (`Papers/arxiv_2511_13693/SurfaceBounds.lean`):
   - `Papers.arxiv_2511_13693.erratum_surfaces_small_order_guards` (covering $(K_0, g = 0)$ for
     $d = 1..5$, $(K_0, g = 1)$ for $d = 2$, and $(K_1, g = 0)$ for $d = 2..5$)
4. **Sharp repaired theorems** (`Papers/arxiv_2511_13693/SurfaceBounds.lean`):
   - `Papers.arxiv_2511_13693.thm_surfaces_d1` (and strengthened `thm_surfaces_d1_strong`)
   - `Papers.arxiv_2511_13693.thm_surfaces_d2`
   - `Papers.arxiv_2511_13693.thm_surfaces_d3`
   - `Papers.arxiv_2511_13693.thm_surfaces_d4`
   - `Papers.arxiv_2511_13693.thm_surfaces_d5`
   - `Papers.arxiv_2511_13693.thm_surfaces`

---

### Minor Textual Notes (No Repair Required)

- **Line 165** prints $\alpha_d(G) \ge \frac{(d - 1)n}{k + 1}$ under $\alpha_0(G) = \frac{n}{k + 1}$
  instead of $\frac{(d + 1)n}{k + 1}$; because $d - 1 < d + 1$, the printed claim is weaker rather
  than false. Both the sharp $\frac{(d + 1)n}{k + 1}$ bound and the printed $\frac{(d - 1)n}{k + 1}$
  bound are proved in `Papers.arxiv_2511_13693.inducedDegenerateNum_ge_of_min_indepNum`.
- **Line 359** omits cardinality bars in `$X \geq (d+1) \vert R \vert$` (meaning $|X| \ge (d + 1)|R|$).

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv_2511_13693/DegenerateSubgraphs.lean` | 803 |
| `Papers/arxiv_2511_13693/SurfaceBounds.lean` | 722 |
| **Total (`Papers/arxiv_2511_13693*`)** | **1,525** |
