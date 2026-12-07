# Formalization of `arXiv:2511.05454`: Finite Groupoids of Configurations of Lines in $\mathbb{P}^3_{\mathbb{C}}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jake Kettinger, *Finite groupoids of configurations of lines in
$\mathbb{P}^3_{\mathbb{C}}$* (`arXiv:2511.05454`, 2025-11-07). All formalized theorems compile with
zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
no custom axioms or `PaperLib` modifications.

## Source & Attribution

- **Title**: *Finite groupoids of configurations of lines in $\mathbb{P}^{3}_{\mathbb{C}}$*
- **Author(s)**: Jake Kettinger
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2511.05454 (`arXiv:2511.05454v1`); arXiv math.AG (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of Jake Kettinger, *Finite groupoids of configurations of lines in $\mathbb{P}^3_{\mathbb{C}}$* (`arXiv:2511.05454`, 2025-11-07), five mathematical source discrepancies and two minor typographical slips in `main.tex` were identified, documented via `0`-`sorry` standard-Lean-axioms counterexamples in [`SourceDiscrepancies.lean`](Papers/arxiv_2511_05454/SourceDiscrepancies.lean) and [`HigherDimL25Groupoid.lean`](Papers/arxiv_2511_05454/HigherDimL25Groupoid.lean), and sharply repaired in the main development:

1. **Duplicate row in the printed $D_4$ line table (`main.tex:312-315`, `main.tex:333`, `arXiv:2511.05454`)**:
   - *Printed source*: $\mathbf{L}_{11}$ (`main.tex:312-315`) is printed with rows $(1, 1, 0, 1)$ and $(1, 1, 1, 2)$, identical to $\mathbf{L}_7$ (`main.tex:296-299`), while `main.tex:333` states that every pair of lines shares exactly two common skew lines.
   - *Formal counterexamples*: `Papers.arxiv_2511_05454.d4Printed_L11_eq_L7`, `Papers.arxiv_2511_05454.d4Printed_ncard_le` ($\le 15$ distinct lines), `Papers.arxiv_2511_05454.d4Printed_common_skew_seven_eleven` ($\ge 6$ common skew lines for $(L_7, L_{11})$), and `Papers.arxiv_2511_05454.d4Printed_not_exactly_two_common_skew` ($(L_0, L_2)$ has at most one).
   - *Sharp repair*: Setting the first row of $\mathbf{L}_{11}$ to $(1, 0, 1, 1)$ in [`D4Incidence.lean`](Papers/arxiv_2511_05454/D4Incidence.lean) restores all $16$ distinct lines (`d4LineSet_card`), the $(12_4, 16_3)$ incidence (`d4_three_points_per_line`, `d4_four_lines_per_point`), two common skew lines per distinct pair (`d4_common_skew_card`), and Theorem `D4S3` (`d4_S3`, `d4_distinctGroupoid_S3`).
2. **Printed Klein point $(1, -1, -i, 1)$ (`main.tex:1160`, `arXiv:2511.05454`)**:
   - *Printed source*: The third point in `main.tex:1160` is printed as $(1, -1, -i, 1)$, which lies on none of the ten Klein lines $L_0, \dots, L_9$ (`Papers.arxiv_2511_05454.kleinPrintedBadPt_notMem_line`) and outside $\{\vec{e}^{\mathsf{T}} \cdot \mathbf{L}_k : \vec{e} \in E,\ 0 \le k \le 9\}$ (`Papers.arxiv_2511_05454.kleinPrintedBadPt_notMem_kleinUnionSet`).
   - *Sharp repair*: Replacing the fourth coordinate by $i$ gives $(1, -1, -i, i) = (-1, 1) \cdot \mathbf{L}_3$ (`Papers.arxiv_2511_05454.kleinRepairedPt_mem_kleinUnionSet`), built into `klein60Point` in [`KleinConfiguration.lean`](Papers/arxiv_2511_05454/KleinConfiguration.lean), yielding $60$ distinct points (`klein60Point_injective`, `klein60Set_eq_union`) and Theorem `KS4` (`ks4`, `ks4_distinct`).
3. **Proper subgroups of $A_4$ in the proof of Theorem `HPA4` (`main.tex:817`, `arXiv:2511.05454`)**:
   - *Printed source*: Inside the proof of Theorem `HPA4` (`main.tex:817`), the prose asserts that the only nontrivial proper subgroups of $A_4$ in $\mathrm{PGL}(2, \mathbb{C})$ are $C_2$ and $C_3$, overlooking the normal Klein four-subgroup $V_4 \cong C_2 \times C_2$.
   - *Formal counterexamples*: `Papers.arxiv_2511_05454.penroseV4Subgroup_refutes_hpa4_gap` and `Papers.arxiv_2511_05454.hpa4_exists_kleinFour_subgroup_pgl`.
   - *Resolution*: Theorem `HPA4` (`hpa4`, `hpa4_distinct` in [`PenroseHalf.lean`](Papers/arxiv_2511_05454/PenroseHalf.lean)) holds as stated because $V_4$ has no element of order $3$, while the vertex group contains explicit elements of orders $3$ and $2$ that generate all of $A_4$ (`subgroup_alternatingGroup_fin_four_eq_top_of_orders` in [`ProjectiveStabilizer.lean`](Papers/arxiv_2511_05454/ProjectiveStabilizer.lean)).
4. **Parabolic Jordan exception in Example 2 (`main.tex:261`, `arXiv:2511.05454`)**:
   - *Printed source*: `main.tex:261` states that $\pi(c, d, a) \circ \pi(a, b, c)$ has finite order in $\mathrm{PGL}(2, \mathbb{C})$ whenever the quotient of eigenvalues of its matrix is a root of unity.
   - *Formal counterexample*: `Papers.arxiv_2511_05454.ex2_finiteOrder_claim_refuted` exhibits `ex2CounterexParamLine` skew to $a, b, c$ over $\mathbb{C}$ whose composition matrix is $\begin{pmatrix} 2 & 1 \\ 0 & 2 \end{pmatrix}$, with unique eigenvalue $2$ (quotient $1$) yet infinite order in $\mathrm{PGL}(2, \mathbb{C})$.
   - *Sharp repair*: [`BackgroundExamples.lean`](Papers/arxiv_2511_05454/BackgroundExamples.lean) proves the full classification `pglOfMat_complex_isOfFinOrder_iff` and the finite-order criterion under distinct eigenvalues (`ex2_comp_isOfFinOrder_of_distinct_eigenvalues`).
5. **Six quintics generate a strict sub-ideal of $I(\mathcal{L}_{25})$ (`main.tex:1542`, `arXiv:2511.05454`)**:
   - *Printed source*: `main.tex:1542` describes the six listed quintics as minimally generating "the ideal $I$ of the $25$ lines".
   - *Formal verification*: [`HigherDimL25Groupoid.lean`](Papers/arxiv_2511_05454/HigherDimL25Groupoid.lean) proves that the six quintics vanish on all $25$ lines (`l25IdealGens_eval_eq_zero`), are homogeneous of degree $5$, $\mathbb{C}$-linearly independent, and minimal generators of their span `l25Ideal` (`l25Ideal_min_gens_card`), while exhibiting the homogeneous degree-$6$ vanishing polynomial `l25ExtraSextic` with `l25ExtraSextic ∉ l25Ideal` (`l25ExtraSextic_not_mem_l25Ideal`).
6. **Minor typographical slips (`main.tex:496`, `main.tex:1278`)**: `main.tex:1278` prints $\mathrm{Aut}_E(\mathbb{P}^2_{\mathbb{C}})$ for $\mathrm{Aut}_E(\mathbb{P}^1_{\mathbb{C}})$ (`stabSetPGL kleinESet`), and `main.tex:496` prints $\pi(C + f_C) = B + f_B$ for $\pi(C + f_C) = B + h_B$.

## Scope

Every definition, lemma, proposition, theorem, corollary, example, and remark in Sections 2–5 and
Section 6.2 of `main.tex` is formalized in `Papers.arxiv_2511_05454`.
Several results stated over the paper's standing field $K = \mathbb{C}$ are formalized more generally
over arbitrary fields $K$ (including Section 3 over any field and Section 2 Example 1 over any field
with `[NeZero (2 : K)]`, where `ex1_char2_c_eq_d` and `ex1_char2_not_pairwise_skew` in
[`SourceDiscrepancies.lean`](Papers/arxiv_2511_05454/SourceDiscrepancies.lean) show that lines $c$ and $d$ coincide over
$\mathbb{F}_2$). Sections 6.1, 6.3, and 6.4 consist of informal future-work discussion and open
questions rather than formal claims.

## Module Architecture

| Module | Role |
| --- | --- |
| [`Papers/arxiv_2511_05454.lean`](Papers/arxiv_2511_05454/) | Root export barrel importing all 17 submodules |
| [`GroupoidBackground.lean`](Papers/arxiv_2511_05454/GroupoidBackground.lean) | Section 2 groupoid/projective foundations: `ProjLine`, `AreSkew`, `lineProjEquiv`, `lineProjHom`, `lineConfigSubgroupoid`, `ParamLine`, `projSignatureMatrix`, `homToPGL` |
| [`ProjectiveStabilizer.lean`](Papers/arxiv_2511_05454/ProjectiveStabilizer.lean) | `stabSetPGL`, `RingHom.mapPGL`, `eisensteinToComplex`, `GaussianInt`, $A_4$/$S_4$ subgroup recognition |
| [`BackgroundExamples.lean`](Papers/arxiv_2511_05454/BackgroundExamples.lean) | Section 2 Example 1 (quadric $xw - yz = 0$ transversals & trivial group) and Example 2 (composition formula & complex finite-order criterion) |
| [`D4Incidence.lean`](Papers/arxiv_2511_05454/D4Incidence.lean) | Section 3 $D_4$ $16$ lines (repaired $\mathbf{L}_{11}$), $12$ points, $(12_4, 16_3)$ incidence, common skew lines, connectedness |
| [`D4Kettinger.lean`](Papers/arxiv_2511_05454/D4Kettinger.lean) | Section 3 Kettinger vertex-group case split and point-preserving projective maps |
| [`D4Configuration.lean`](Papers/arxiv_2511_05454/D4Configuration.lean) | Theorem `D4S3` (`d4_S3`, `d4_distinctGroupoid_S3`) and Remark 2 (`d4Six_S3`, `d4Six_distinctGroupoid_S3`) |
| [`PenroseConfig.lean`](Papers/arxiv_2511_05454/PenroseConfig.lean) | Section 4.1 `exists_penrose_root`, Penrose $10$-line spread $\mathcal{L}$, $40$ points $\mathcal{P}$, half-Penrose $6$ lines & $20$ points, parameter sets $X, Y$ |
| [`PenroseHalfData.lean`](Papers/arxiv_2511_05454/PenroseHalfData.lean) | Computable $\mathbb{Z}[\omega]$ matrices and incidence/action data for Section 4.1 |
| [`PenroseHalf.lean`](Papers/arxiv_2511_05454/PenroseHalf.lean) | Lemmas 1–2, Corollary 1, `IsSimpleMorphism`, and Theorem `HPA4` (`hpa4`, `hpa4_distinct`) |
| [`PenroseQuasiData.lean`](Papers/arxiv_2511_05454/PenroseQuasiData.lean) | Computable $\mathbb{Z}[\omega]$ matrices and 336-triple stabilizer data for Sections 4.2–4.3 |
| [`PenroseQuasi.lean`](Papers/arxiv_2511_05454/PenroseQuasi.lean) | Quasi-Penrose points $\mathcal{Q}$, Lemmas 3–4, Corollary 2, Proposition & Theorem `PS4` (`ps4_distinct`, `ps4_prop`) |
| [`DoublePenrose.lean`](Papers/arxiv_2511_05454/DoublePenrose.lean) | Section 4.3 Double Penrose $\mathcal{D} = \mathcal{P} \cup \mathcal{Q}$, projective equivalence $A$, quartic ideals $I_{\mathcal{P}}, I_{\mathcal{Q}}, I_{\mathcal{D}}$ |
| [`KleinConfiguration.lean`](Papers/arxiv_2511_05454/KleinConfiguration.lean) | Section 5 Klein $10$ lines, $60$ points $\mathcal{K}$, $6$-point set $E$, Lemma 5 (`kleinocta`), Corollary 3 (`kleinary`), Theorem `KS4` (`ks4`, `ks4_distinct`) |
| [`HigherDimL25Base.lean`](Papers/arxiv_2511_05454/HigherDimL25Base.lean) | $\mathbb{P}^4_K$ lines `ProjLineP4` (`Projectivization.Line K (Fin 5 → K)`), `ParamLineP4`, hyperplane projections `lineP4ProjHom`, `lineP4HyperplaneSubgroupoid` |
| [`HigherDimL25.lean`](Papers/arxiv_2511_05454/HigherDimL25.lean) | Section 6.2 $C_5^2$-orbit $\mathcal{L}_{25}$, $30$ hyperplanes, $(25_6, 30_5)$ incidence, unique joining hyperplane |
| [`HigherDimL25Groupoid.lean`](Papers/arxiv_2511_05454/HigherDimL25Groupoid.lean) | Section 6.2 quintic ideal `l25Ideal`, sextic witness `l25ExtraSextic`, connectedness, parabolic loop & infinite vertex groups |
| [`SourceDiscrepancies.lean`](Papers/arxiv_2511_05454/SourceDiscrepancies.lean) | Formal counterexamples for source discrepancies and characteristic-2 boundary note in Sections 2–5 |

## Paper-to-Lean Index

| Paper Result (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2511_05454.*`) |
| --- | --- |
| Sec 2 Regular / connected groupoid, $\mathrm{Grp}(G)$ | `IsRegularGroupoid`, `IsConnectedGroupoid`, `HasGroupOfGroupoid` |
| Sec 2 Configuration groupoids $(\mathcal{L}, \Pi)$ and $(\mathcal{L}, \Pi^*)$ | `lineConfigSubgroupoid`, `lineConfigGroupoid`, `lineConfigDistinctSubgroupoid`, `homToPGL`, `vertexGroupToPGL` |
| Sec 2 Example 1 (quadric $xw - yz = 0$) | `ex1ParamLine`, `ex1Transversal_meets_all`, `ex1_groupoid_trivial`, `ex1_distinctGroupoid_trivial` |
| Sec 2 Example 2 (4-line loop order criterion) | `ex2_homToPGL_comp`, `pglOfMat_complex_isOfFinOrder_iff`, `ex2_comp_isOfFinOrder_of_distinct_eigenvalues` |
| Sec 3 $D_4$ $(12_4, 16_3)$ incidence & $2$ skew lines | `d4_three_points_per_line`, `d4_four_lines_per_point`, `d4_line_triple_bijection`, `d4_common_skew_card` |
| Sec 3 Theorem `D4S3` & Remark 2 | `d4_S3`, `d4_distinctGroupoid_S3`, `d4Six_S3`, `d4Six_distinctGroupoid_S3` |
| Sec 4.1 Lemma 1 & Lemma 2 ($\mathrm{Aut}_X, \mathrm{Aut}_Y \cong A_4$) | `penroseAutX_iso_A4`, `penroseAutY_iso_A4` |
| Sec 4.1 Corollary 1 ($\mathrm{Aut}_{L_i \cap \mathcal{P}}(L_i) \cong A_4$) | `penroseLineStab_iso_A4` |
| Sec 4.1 Theorem `HPA4` (Half-Penrose groupoid) | `halfPenrose_simple_preserves_20Set`, `hpa4_distinct`, `hpa4` |
| Sec 4.2 Lemma 3 & Lemma 4 ($\mathrm{Aut}_{\widetilde{X}}, \mathrm{Aut}_{\widetilde{Y}} \cong S_4$) | `penroseAutWildeX_iso_S4`, `penroseWildeX_witness_not_mem_autX`, `penroseAutWildeY_iso_S4` |
| Sec 4.2 Corollary 2 ($\mathrm{Aut}_{L_i \cap (\mathcal{P} \cup \mathcal{Q})}(L_i) \cong S_4$) | `penroseLineStab_union_iso_S4` |
| Sec 4.2 Theorem `PS4` & Proposition (Penrose spread) | `penrose_simple_preserves_double`, `ps4_distinct`, `ps4_prop` |
| Sec 4.3 Double Penrose $\mathcal{D}$, map $A$, ideals | `doublePenrose80Set_ncard`, `doublePenroseAPGL_maps_penrose40Set`, `eval_eq_zero_of_mem_doublePenroseIdealD` |
| Sec 5 Lemma 5 & Corollary 3 ($\mathrm{Aut}_E \cong S_4$) | `kleinocta`, `kleinary` |
| Sec 5 Theorem `KS4` (Klein $10$-line groupoid) | `kleinESet_invariant_simple`, `ks4_distinct`, `ks4` |
| Sec 6.2 $\mathcal{L}_{25}$ $(25_6, 30_5)$ incidence & $I$ | `l25LineSet_ncard`, `l25HyperplaneSet_ncard`, `l25_incidence_thirty_five`, `l25_incidence_twentyfive_six`, `l25Ideal_vanishes_on_line`, `l25Ideal_min_gens_card` |
| Sec 6.2 Hyperplane groupoid & parabolic loop | `l25Groupoid_connected`, `l25ParabolicLoop_isConj_unipotent`, `l25Groupoid_exists_infOrder`, `l25Groupoid_vertexGroup_infinite` |
