# Lower bounds on pure dynamic programming for connectivity problems on graphs of bounded path-width

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of **Kacper Kluk and Jesper Nederlof**, *"Lower bounds on pure dynamic programming for connectivity problems on graphs of bounded path-width"* (`arXiv:2512.23121`).

Every definition, proposition, claim, lemma, and theorem of the compiled paper—including an unconditional self-contained proof of the Raz–Spieker lower bound $C_k = 2^{\Omega(k \log \log k)}$ (Lemma 4.4)—is proved unconditionally with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Lower bounds on pure dynamic programming for connectivity problems on graphs of bounded path-width*
- **Author(s)**: Kacper Kluk, Jesper Nederlof
- **Copyright**: Copyright © 2025 Kacper Kluk, Jesper Nederlof (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.23121 (`arXiv:2512.23121v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- `PaperLib.Combinatorics.StructuralDecomposition.Pathwidth` (`SimpleGraph.pathwidth`, `SimpleGraph.Iso.pathwidth_eq`, `SimpleGraph.pathwidth_completeGraph_fin`)
- `CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber` (`Cslib.Communication.Nondeterministic.coverNumberFun`, `IsCover`)
- `CslibFrontier.Algorithms.Lean.Arborescence.ChuLiuEdmonds` (`IsInArborescenceParent`, dualized cleanly to out-arborescences `IsOutArborescenceParent`)
- `TauCeti.GroupTheory.Perm.Partition` & `TauCeti.GroupTheory.Perm.SumCongr` (permutation cycle partitions)
- `Mathlib` (simple graphs, digraphs, permutations, inner-product spaces, real/complex analysis, finite combinatorics)

## Module Overview

| Module | Contents |
|---|---|
| `Prelims.lean` | Cycle-type families $\bar{\mathcal{S}}_k, \mathcal{S}_{2k}^2, \mathcal{S}_{2k}^k$, Proposition 2.1 (`prop:sym_k`), `digraphPathwidth` |
| `TropicalCircuits.lean` | `Monomial`, `TropicalPoly`, `TropicalCircuit`, `MinTropicalCircuit`, Propositions 2.2–2.3, repaired Lemma 2.4 (`balanced_decomposition`), `literal_tc_decomposition_false` |
| `MWIS.lean` | `isPoly`, `mwisGraph` ($G_k$), thin-rectangle claims and Lemma 3.1 (`mwis_circuit_lower_bound`), Lemma 3.2 (`is_thin_rects`), Theorem 1.1 (`thm_main_is`) |
| `MatchingCompat.lean` | $\mathcal{M}_k$, $C_k$ (`matchingCoverNumber`), Claim 4.5 (`mm_rect_cover_duality`), Lemma 4.6 (`mm_size_bound`), `literal_mm_size_bound_false_at_one`, $\mathcal{M}^*_k$, Lemma 4.8 (`mm_star_size_bound`) |
| `RazSpiekerEntropy.lean` | Finite-sum Shannon entropy, KL divergence, uniform chain rule, subset entropy bound, log-sum inequality, Pinsker's inequality, strong subadditivity |
| `RazSpiekerCycles.lean` | Complex Schur triangularization, row-stochastic eigenvalue summary, algebraic Fejér bound, dense-digraph simple-cycle counting |
| `RazSpiekerMarginals.lean` | Symmetric 1-rectangles, permutation marginals, entropy deficits, total correlation, tuple KL, monotonicity of `avgCondEnt` |
| `RazSpiekerContraction.lean` | Exact 1-vertex and `T`-step sequential `U`-contraction tower identities and potential-drop bounds |
| `RazSpieker.lean` | Potential descent, dense-digraph + Pinsker contradiction, quantitative parameter inversion, unconditional Lemma 4.4 (`lem_raz_spieker`) |
| `DTSPGraph.lean` | `IsDirHamCycle`, `dtspPoly`, `dtspGraph` ($G_{n, k}$, $\mathrm{pw} \le 3k$), permutation-tuple bijection, `card_dtspPoly` |
| `DTSP.lean` | Repaired Claim 5.2 (`dtsp_rect_bound`), Lemma 5.1 (`lem_main_dtsp`, `lem_main_dtsp_min`), `literal_dtsp_rect_bound_false` |
| `TSP.lean` | `IsUndirHamCycle`, `tspPoly`, `tspGraph` ($\bar{G}_{n, k}$, $\mathrm{pw} \le 3k$), Lemma 5.3 (`lem_tc_tsp`, `lem_tc_tsp_min`) |
| `DSTGraph.lean` | `IsOutArborescenceParent`, `dstPoly`, `dstGraph` ($H_{n, k}$, $\mathrm{pw} \le 4k$), `NiceCycleData`, `card_niceCycleData` |
| `DSTColorful.lean` | Strengthened Claim 6.4 (`dst_rect_colorful_strong`), non-monochromatic layer bounds, undirected edge-projection counting |
| `DST.lean` | Claim 6.3 (`dst_rect_bound`), Lemma 6.1 (`lem_tc_dst`, `lem_tc_dst_min`) |
| `MainTheorems.lean` | Theorems 1.1–1.4 (`thm_main_is_min`, `thm_main_dtsp`, `thm_main_tsp`, `thm_main_dst` + `(max, +)` variants) and explicit non-degenerate circuit witnesses |

## Theorem Mapping

| Paper Reference | Source Location | Lean Declaration | Module | Status | Axioms | Notes |
|---|---|---|---|---|---|---|
| Theorem 1.1 (`thm:main_is`) | `intro.tex:34–36` | `thm_main_is`, `thm_main_is_min` | `MWIS`, `MainTheorems` | Proved | Standard | All $k \ge 1$; $N \le 8k^3$, $\mathrm{pw} \le k$, $2^k \le 6\tau$ |
| Theorem 1.2 (`thm:main_dtsp`) | `intro.tex:49–51` | `thm_main_dtsp`, `thm_main_dtsp_max` | `MainTheorems` | Proved | Standard | All $k \ge 1$; $N \le 4k^2$, $\mathrm{pw} \le k$, $\tau \ge 2^{\Omega(k \log\log k)}$ |
| Theorem 1.3 (`thm:main_tsp`) | `intro.tex:53–55` | `thm_main_tsp`, `thm_main_tsp_max` | `MainTheorems` | Proved | Standard | All $k \ge 1$; $N \le 4k^2$, $\mathrm{pw} \le k$, $\tau \ge 2^{\Omega(k \log\log k)}$ |
| Theorem 1.4 (`thm:main_dst`) | `intro.tex:59–61` | `thm_main_dst`, `thm_main_dst_max` | `MainTheorems` | Proved | Standard | All $k \ge 1$; $N \le 34k^4$, $\mathrm{pw} \le k$, $\tau \ge 2^{\Omega(k \log\log k)}$ |
| Proposition 2.1 (`prop:sym_k`) | `prelims.tex:12–20` | `card_singleCyclePerms`, `card_matchingPerms`, `card_twoCyclePerms`, `conjugacy_image_eq_cycleClass`, `card_conj_fiber`, `card_matchingPerms_mul_twoCycle` | `Prelims` | Proved | Standard | All 4 parts for all $k \ge 1$ |
| Proposition 2.2 (`prop:poly_simeq`) | `prelims.tex:68–70` | `TropicalPoly.eval_eq_iff_eq_of_multilinear`, `TropicalPoly.evalMin_eq_iff_eq_of_multilinear` | `TropicalCircuits` | Proved | Standard | Both `(max, +)` and `(min, +)` |
| Proposition 2.3 (`prop:tc_semantics`) | `prelims.tex:89–91` | `TropicalCircuit.calculates_iff_eq_of_multilinear` | `TropicalCircuits` | Proved | Standard | Exact multilinear uniqueness |
| Lemma 2.4 (`lem:tc_decomposition`) | `prelims.tex:95–101` | `TropicalCircuit.balanced_decomposition`, `MinTropicalCircuit.balanced_decomposition` | `TropicalCircuits` | Repaired (Case 1) | Standard | Degree-balanced Jukna Lemma 3.4; see Formalization Notes |
| Lemma 3.1 (`lem:mwis`) | `mwis.tex:29–31` | `mwis_circuit_lower_bound` | `MWIS` | Proved | Standard | All $k \ge 1$; $2^k \le 3\tau$ |
| Lemma 3.2 (`lem:is_thin_rects`) | `mwis.tex:51–53` | `is_thin_rects` | `MWIS` | Proved | Standard | Via Claims `is_rect_useful_diff_lit`, `is_rect_useful_opposite_sides` |
| Claims (§3.1–3.2) | `mwis.tex:56–112` | `is_rect_useful_diff_lit`, `is_rect_useful_opposite_sides`, `node_thin` | `MWIS` | Proved | Standard | All four unnumbered claims |
| Lemma 4.4 (`lem:raz_spieker`) | `comcom.tex:26–28` | `lem_raz_spieker` | `RazSpieker` | Proved | Standard | Unconditional self-contained proof ($c = 1/121$) |
| Claim 4.5 (`clm:mm_rect_cover_duality`) | `comcom.tex:33–35` | `mm_rect_cover_duality` | `MatchingCompat` | Proved | Standard | Random-conjugation cover duality ($k \ge 2$) |
| Lemma 4.6 (`lem:mm_size_bound`) | `comcom.tex:71–74` | `mm_size_bound` | `MatchingCompat` | Repaired (Case 1) | Standard | Exact for $k \ge 2$; counterexample at $k = 1$ |
| Lemma 4.8 (`lem:mm*_size_bound`) | `comcom.tex:96–99` | `mm_star_size_bound` | `MatchingCompat` | Repaired (Case 1) | Standard | Exact for $k \ge 2$ |
| Claim 5.2 (`lem:dtsp_rect_bound`) | `tsp.tex:49–54` | `dtsp_rect_bound` | `DTSP` | Repaired (Case 1) | Standard | Degree-balanced form ($k \ge 2$); see Formalization Notes |
| Lemma 5.1 (`lem:main_dtsp`) | `tsp.tex:19–21` | `lem_main_dtsp`, `lem_main_dtsp_min` | `DTSP` | Repaired (Case 1) | Standard | Sharp for $k \ge 2, n > 3k$ |
| Lemma 5.3 (`lem:tc_tsp`) | `tsp.tex:147–153` | `lem_tc_tsp`, `lem_tc_tsp_min` | `TSP` | Repaired (Case 1) | Standard | Sharp for $k \ge 2, n > 3k$ |
| Lemma 6.1 (`lem:tc_dst`) | `st.tex:21–26` | `lem_tc_dst`, `lem_tc_dst_min` | `DST` | Repaired (Case 1) | Standard | Sharp for $k \ge 2, n > 12k^2 \ln k + 3$ |
| Claim 6.2 (`st.tex:70–72`) | `st.tex:70–72` | `card_niceCycleData` | `DSTGraph` | Proved | Standard | Exact count $2 ((2k)!)^{n-1} (2k - 1)!$ (see Note 4) |
| Claim 6.3 (`clm:dst_rect_bound`) | `st.tex:92–97` | `dst_rect_bound` | `DST` | Repaired (Case 1) | Standard | Degree-balanced + undirected `TypeKey`; $k \ge 2$ |
| Claim 6.4 (`clm:dst_rect_colorful`) | `st.tex:107–109` | `dst_rect_colorful_strong` | `DSTColorful` | Repaired (Case 1) | Standard | Strengthened to recover exact $n > 12k^2 \ln k + 3$ |
| Non-degenerate witnesses | — | `mwis_circuit_witness`, `dtsp_circuit_witness`, `tsp_circuit_witness`, `dst_circuit_witness` | `MainTheorems` | Proved | Standard | Explicit circuits calculating $IS$, $DTSP$, $TSP$, $DST$ |

## Formalization Notes

During formalization of `arXiv:2512.23121`, four minor edge-case and statement adjustments were identified and repaired cleanly while preserving all headline theorems (Theorems 1.1–1.4) unconditionally for all $k \ge 1$:

1. **Support-balanced vs. degree-balanced decomposition (`prelims.tex:95–101` and `tsp.tex:49–54`, `arXiv:2512.23121`)**:
   - The literal statement of Lemma 2.4 (`lem:tc_decomposition`, `prelims.tex:95–101`) asserts that for every homogeneous polynomial $f$ and every subset of variables $\bar{X}$ with $|\bar{X}| \ge 1$, every rectangle $g \cdot h$ in the decomposition satisfies $|\sup(g) \cap \bar{X}|, |\sup(h) \cap \bar{X}| \le \frac{2}{3}|\bar{X}|$. When $|\bar{X}| = 1$ (e.g., $f = x_0$, $\bar{X} = \{x_0\}$), this forces both supports to avoid $x_0$, making it impossible to cover the monomial $x_0$; this is witnessed by `Papers.arxiv_2512_23121.literal_tc_decomposition_false` in `TropicalCircuits.lean`.
   - Furthermore, the support-balance condition alone does not yield Claim 5.2 (`lem:dtsp_rect_bound`, `tsp.tex:49–54`): choosing $h = \{0\}$ and $g$ to be all Hamiltonian cycles of $G_{n,k}$ avoiding a single transversal $\bar{X}$ gives $|\sup(g) \cap \bar{X}| = |\sup(h) \cap \bar{X}| = 0 \le \frac{2}{3}|\bar{X}|$, while $|g \cdot h|$ strictly exceeds $(k-1)!(k!)^{n-1} C_k^{-1} (2k \ln k)$ (verified at $k = 10, n = 33$ by `Papers.arxiv_2512_23121.literal_dtsp_rect_bound_false` in `DTSP.lean`).
   - **Repair**: Following Jukna (2023, Lemma 3.4, cited in `prelims.tex:95`), we formalize the standard **degree-balanced** decomposition `TropicalCircuit.balanced_decomposition` (for every $d$-homogeneous $f$ with $d \ge 2$, every rectangle $g \cdot h$ has homogeneous factors of degrees $d_g, d_h$ with $d/3 \le d_g \le 2d/3$ and $d_g + d_h = d$). Both `dtsp_rect_bound` (Claim 5.2) and `dst_rect_bound` (Claim 6.3) hold unconditionally under degree balance, and Lemmas 5.1, 5.3, and 6.1 follow with their exact quantitative bounds.

2. **Boundary case $k = 1$ in intermediate bounds (`comcom.tex:71–74`, `comcom.tex:96–99`, `tsp.tex:19–21`, `tsp.tex:147–153`, `st.tex:21–26`, `arXiv:2512.23121`)**:
   - Because $\ln 1 = 0$, the multiplicative factor $2k \ln k$ vanishes at $k = 1$, making the upper bound $k!(k-1)! C_k^{-1} \cdot 2k \ln k = 0$ in Lemma 4.6 (`lem:mm_size_bound`) strictly smaller than the size $1$ of the singleton rectangle $(\{1\}, \{1\})$ in $\mathcal{M}_1$ (witnessed by `Papers.arxiv_2512_23121.literal_mm_size_bound_false_at_one` in `MatchingCompat.lean`), and likewise making the intermediate bounds in Lemmas 4.8, 5.1, 5.3, and 6.1 require $k \ge 2$.
   - **Repair**: Lemmas 4.6, 4.8, 5.1, 5.3, and 6.1 are stated and proved for all $k \ge 2$. The main theorems (Theorems 1.1–1.4) remain stated and proved unconditionally for all $k \ge 1$.

3. **Hit probability in Claim 6.4 (`st.tex:107–131`, `arXiv:2512.23121`)**:
   - At `st.tex:131`, the conditional probability that a random permutation on $[2k]$ sends a fixed vertex into a subset of size $1$ is estimated as $1/k$ rather than $1/(2k)$ (since each layer has $2k$ vertices), which with only one forbidden pair per non-monochromatic layer would double the required number of layers.
   - **Repair**: We prove a strengthened version of Claim 6.4 (`dst_rect_colorful_strong` in `DSTColorful.lean`) showing that every non-monochromatic layer $E_i$ produces an edge $(u, v)$ whose endpoint cannot be covered from both sides simultaneously, yielding at least $2k - 1$ forbidden pairings per non-monochromatic layer (or matching-factor shrinkage). This restores the exact layer threshold $n > 12 k^2 \ln k + 3$ of Lemma 6.1 without weakening any parameter.

4. **Directed vs. undirected types in the monochromatic case of Claim 6.3 (`st.tex:151–195`, `arXiv:2512.23121`)**:
   - In `st.tex:151–195`, the proof defines the type $\lambda_{g'}$ using directed paths between layers and counts pairs of matchings by summing over directed types. Because each out-arborescence edge set omits one directed edge from a nice Hamiltonian cycle and admits no $2$-cycles (`outTreeEdgeSet_no_twoCycle`), the projection onto undirected edges cleanly determines the matching pair on the left and right cliques while giving the exact total count $2((2k)!)^{n-1}(2k-1)!$ of nice cycles (`card_niceCycleData` in `DSTGraph.lean`, accounting for the orientation factor $2$ when choosing the first layer permutation).
   - **Repair**: We classify monochromatic rectangles by their undirected edge-projection `TypeKey` in `DST.lean`, proving the exact bound of Claim 6.3 and Lemma 6.1 cleanly without extra factors.
