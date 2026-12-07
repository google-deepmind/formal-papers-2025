# A Practical Algorithm for $2$-Admissibility

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christine Awofeso, Patrick Greaves, Oded Lachish, and Felix Reidl,
*A practical algorithm for $2$-admissibility* (`arXiv:2505.03419v2`, 2025-05-07), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Every mathematical definition, algorithm (`Main`, `Update`, `Augmenting`), claim, lemma
(Lemmas 1–9), and theorem (Theorem 1) of the compiled source (`main.tex`,
Sections 2–4, including the separation example in `figures/measures.pdf`) is formalized on
canonical `SimpleGraph` and `Digraph` carriers. Sections 5–6 and the Appendix (`table.tex`) report
empirical Rust runtime and memory benchmarks on 214 real-world networks and contain no mathematical
theorems.

## Formalization Notes

Formalization notes for Christine Awofeso, Patrick Greaves, Oded Lachish, and Felix Reidl,
*A practical algorithm for $2$-admissibility* (`arXiv:2505.03419v2`, 2025-05-07; compiled source
`main.tex`).

### 1. Display Formula for $T^2_L(v)$ in Section 2 (`main.tex`, line 433)

1. **Source location**: Section 2 (*Preliminaries*), `main.tex`, lines 431–434:
   > Moreover, we will often need the set of vertices $T^2_L(v)$ which can be reached from $v$ via
   > paths of length two that avoid $L$ and are not in $N(v)$, that is,
   > $T^2_L(v) \mathrel{:=} \{ x \in V(G) \setminus N(v) \mid N_R(x) \cap N(v) \neq \emptyset \}$.

2. **Note**:
   In a $(2, L)$-path packing rooted at $v \in L$, every length-$2$ path $v x_i y_i$ avoiding $L$
   must terminate at a vertex $y_i \in L \setminus \{v\}$. The display formula
   `Papers.arxiv_2505_03419.twoStepLeftLiteral` omits restricting $x$ to $L \setminus \{v\}$,
   allowing both $x = v$ (whenever $N_R(v) \neq \emptyset$) and vertices $x \in R \setminus N(v)$.
   Under that literal formula, Lemma 2 (`main.tex`, lines 555–560) fails even on connected graphs
   with $x \neq v$.

3. **Compiling Lean counterexample (`Papers/arxiv_2505_03419/MeasuresAndErrata.lean`)**:
   On the connected $4$-vertex path $G = P_4$ (`SimpleGraph.pathGraph 4` on `Fin 4`) with
   $L = \{0, 1\}$, $R = \{2, 3\}$, and $v = 1 \in L$ (where $L \setminus \{v\} = \{0\} \neq \emptyset$),
   we have $N_L(1) = \{0\}$ and $N_R(1) = \{2\}$, while $x = 3 \in R$ satisfies $3 \notin N(1)$,
   $3 \neq 1$, and $N_R(3) \cap N(1) = \{2\} \neq \emptyset$. Thus $\mathcal{M}_1 = \{(2, 3)\}$ is
   a valid matching of size $1$ between $N_R(1)$ and $T^{2,\mathrm{lit}}_L(1) \setminus \{1\}$,
   giving $|N_L(1)| + |\mathcal{M}_1| = 2 > 1 = \mathrm{pp}^2_L(1)$
   (`Papers.arxiv_2505_03419.errata_twoStepLeftLiteral_counterexample`).

4. **Adjusted formulation (`Papers/arxiv_2505_03419/Defs.lean`, `MeasuresAndErrata.lean`)**:
   Restricting $x$ to $L \setminus (N(v) \cup \{v\})$ gives
   $$T^2_L(v) := \{ x \in L \setminus (N(v) \cup \{v\}) \mid N_R(x) \cap N(v) \neq \emptyset \}$$
   (`Papers.arxiv_2505_03419.twoStepLeft`), matching the paper's prose and algorithmic membership
   checks (`main.tex` lines 595, 745, 760, 835, and 908), under which Lemma 2 holds with equality
   for maximum matchings (`Papers.arxiv_2505_03419.lemma_small_pp_small_matching`).

### 2. Complement Target Set $V \setminus U$ in Lemma 4 (`main.tex`, lines 624–628)

1. **Source location**: Section 4, Lemma 4 (`main.tex`, lines 624–628):
   > A graph $G$ has $r$-admissibility $p$, if and only if, for every non-empty $U \subseteq V$,
   > there exists a vertex $u \in U$ such that $\mathrm{pp}^r_{V \setminus U}(u) \leq p$.

2. **Note**:
   Along the greedy right-to-left elimination order in `Main` (`main.tex` lines 615–618) and in the
   second half of the proof of Lemma 4 (`main.tex` lines 648–662), the remaining subset $U$ forms
   the prefix of vertices placed to the left of the chosen rightmost vertex $u \in U$, so the path
   packing target set is $U$ rather than $V \setminus U$. In addition, "has $r$-admissibility $p$"
   is used in the proof (`main.tex` lines 640 and 644) in the upper-bound sense
   $\mathrm{adm}_r(G) \le p$ rather than exact equality $\mathrm{adm}_r(G) = p$.

3. **Compiling Lean counterexamples (`Papers/arxiv_2505_03419/MeasuresAndErrata.lean`)**:
   - On the connected $3$-vertex path $G = P_3$ (`SimpleGraph.pathGraph 3` on `Fin 3`) at $r = 2$
     and $p = 1$, we have $\mathrm{adm}_2(P_3) = 1 = p$ (so both $\mathrm{adm}_2(P_3) = p$ and
     $\mathrm{adm}_2(P_3) \le p$ hold), yet for the non-empty subset $U = \{1\} \subseteq V(P_3)$
     with $V \setminus U = \{0, 2\}$, the sole vertex $u = 1 \in U$ satisfies
     $\mathrm{pp}^2_{\{0, 2\}}(1) = 2 > 1 = p$
     (`Papers.arxiv_2505_03419.errata_lemma_r_admissibility_complement_counterexample`).
   - On the edgeless graph $\bot$ on `Fin 2` at $r = 2, p = 1$ (and on $P_3$ at $r = 2, p = 2$),
     every non-empty $U$ has a vertex $u \in U$ with $\mathrm{pp}^2_U(u) \le p$, while
     $\mathrm{adm}_2(G) < p$
     (`Papers.arxiv_2505_03419.errata_lemma_r_admissibility_eq_counterexample`).

4. **Adjusted formulation (`Papers/arxiv_2505_03419/MeasuresAndErrata.lean`)**:
   Replacing $\mathrm{pp}^r_{V \setminus U}(u)$ by $\mathrm{pp}^r_U(u)$ and reading admissibility
   at most $p$ yields the exact characterization
   $$\mathrm{adm}_r(G) \le p \iff \forall \emptyset \neq U \subseteq V,\ \exists u \in U,\
     \mathrm{pp}^r_U(u) \le p$$
   (`Papers.arxiv_2505_03419.lemma_r_admissibility`).

### 3. Maximality Precondition on $\mathcal{M}_v$ in Lemma 5 (`main.tex`, lines 722–725)

1. **Source location**: Section 4.1, Lemma 5 (`main.tex`, lines 722–725):
   > Given a vertex $v$ as input, `Augmenting` returns FALSE if $\mathcal{M}_v$ is a maximum
   > matching between $N_R(v)$ and $T^2_L(v)$. Otherwise, it returns a new maximal matching between
   > these sets with $|\mathcal{M}_v| + 1$ edges.

2. **Note**:
   The standalone statement of Lemma 5 omits the precondition from Oracle Condition (3) (`main.tex`
   line 716) — invoked explicitly in the first paragraph of the proof of Lemma 5 (`main.tex`
   line 990) — that the input matching $\mathcal{M}_v$ is already **maximal** between $N_R(v)$ and
   $T^2_L(v)$. Because Algorithm `Augmenting` (`main.tex`, lines 888–913) builds its auxiliary
   digraph $\vec{H}_v$ and endpoint sets $S, T$ solely on $V(\mathcal{M}_v)$, an augmenting path of
   length $1$ (a single unmatched edge between $N_R(v) \setminus R^{\mathcal{M}}_v$ and
   $T^2_L(v) \setminus L^{\mathcal{M}}_v$) is invisible when $\mathcal{M}_v$ is non-maximal.

3. **Compiling Lean counterexample (`Papers/arxiv_2505_03419/MeasuresAndErrata.lean`, `Augmenting.lean`)**:
   On the connected $3$-vertex path $G = P_3$ (`SimpleGraph.pathGraph 3` on `Fin 3`) with
   $L = \{0, 2\}$, $R = \{1\}$, and $v = 0 \in L$, we have $N_R(0) = \{1\}$ and $T^2_L(0) = \{2\}$
   joined by the edge $\{1, 2\} \in E(P_3)$. The empty matching $\mathcal{M}_0 = \emptyset$ is a
   valid matching between $N_R(0)$ and $T^2_L(0)$ that is not maximum (since $\{(1, 2)\}$ has size
   $1$), yet `Augmenting` on $\mathcal{M}_0 = \emptyset$ constructs $S = T = \emptyset$ and returns
   `false` (`Papers.arxiv_2505_03419.errata_lemma_augmenting_nonmaximal_counterexample`,
   `Papers.arxiv_2505_03419.errata_augmenting_nonmaximal_false`).

4. **Adjusted formulation (`Papers/arxiv_2505_03419/Augmenting.lean`)**:
   Making maximality explicit (`IsMaximalMatching G (rightNeighbors G L v) (twoStepLeft G L v) M`)
   yields `Papers.arxiv_2505_03419.lemma_augmenting` without circularity, and Lemma 6
   (`Papers.arxiv_2505_03419.lemma_update_step`) establishes maximality of $\mathcal{M}_u$ after
   Loop 3 prior to every Loop 4 call to `Augmenting`.

## Source & Attribution

- **Title**: *A practical algorithm for $2$-admissibility*
- **Author(s)**: Christine Awofeso, Patrick Greaves, Oded Lachish, Felix Reidl
- **Copyright**: Copyright © 2025 Christine Awofeso, Patrick Greaves, Oded Lachish, Felix Reidl (`\Copyright{Christine Awofeso, Patrick Greaves, Oded Lachish, Felix Reidl}`, retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2505.03419 (`arXiv:2505.03419v2`, submitted 2025-05-07); arXiv `cs.DS`, `math.CO` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2505_03419.lean` and `Papers/arxiv_2505_03419/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`PaperLib/Combinatorics/SimpleGraph/PathPacking.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/PathPacking.lean): Reusable theory of rooted walks, internal-vertex set avoidance, $(r, X)$-path packings, and the local path-packing number $\mathrm{pp}^r_X(v)$.
- [`PaperLib/Combinatorics/SimpleGraph/Admissibility.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/Admissibility.lean): Ordered and unordered $r$-admissibility, strong and weak $r$-coloring numbers, coincidence with `SimpleGraph.degeneracy` at $r = 1$, radius monotonicity, the comparison hierarchy $\mathrm{adm}_r \le \mathrm{scol}_r \le \mathrm{wcol}_r \le (r \cdot \mathrm{adm}_r)^r \le (r^2 \cdot \mathrm{adm}_r)^r$, the average-degree bounds, and Dvořák's greedy elimination characterization.
- [`Papers/arxiv_2505_03419.lean`](Papers/arxiv_2505_03419/): Umbrella module re-exporting all paper modules.
- [`Papers/arxiv_2505_03419/Defs.lean`](Papers/arxiv_2505_03419/Defs.lean): Section 2 partitioned neighborhoods $N_L(v)$, $N_R(v)$, two-step set $T^2_L(v)$ (`twoStepLeft`), spanning bipartite subgraph $H_v$ (`bipartiteBetween`), oriented-side bipartite matchings $(L^{\mathcal{M}}_v, R^{\mathcal{M}}_v, E^{\mathcal{M}}_v)$ (`BipartiteMatching`) bridged to `SimpleGraph.Subgraph.IsMatching` and `SimpleGraph.matchingNumber`, and `OracleState` with Conditions (1)–(3).
- [`Papers/arxiv_2505_03419/MeasuresAndErrata.lean`](Papers/arxiv_2505_03419/MeasuresAndErrata.lean): Section 3 hierarchy and degeneracy identities, the `figures/measures.pdf` 6-vertex separation example, Lemma 1 (`lemma_numberOfEdges`), Lemma 2 (`lemma_small_pp_small_matching`), Lemma 3 (`lemma_cand_stays_cand`), Lemma 4 (`lemma_r_admissibility`), and compiling counterexamples for the statement discrepancies documented in `## Formalization Notes`.
- [`Papers/arxiv_2505_03419/Augmenting.lean`](Papers/arxiv_2505_03419/Augmenting.lean): Algorithm `Augmenting` (`augmenting`), auxiliary oriented matching graph $\vec{H}_v$ (`auxDigraph`), orientation claim (`claim_auxDigraph_orientation`), per-call work and space bounds, and Lemma 5 (`lemma_augmenting`).
- [`Papers/arxiv_2505_03419/OracleUpdate.lean`](Papers/arxiv_2505_03419/OracleUpdate.lean): Oracle initialisation (`initOracle`), `returnVertex`, Algorithm `Update` (`oracleUpdate`) decomposed across Loops 1–4, the three claims inside Lemma 6 (`claim_unchanged_matching_maximal`, `claim_mem_rightVerts_of_mem_matching`, `claim_down_by_one`), and Lemma 6 (`lemma_update_init`, `lemma_update_step`).
- [`Papers/arxiv_2505_03419/MainAlgorithm.lean`](Papers/arxiv_2505_03419/MainAlgorithm.lean): Algorithm `Main` (`mainAlgorithm`) and its peeling execution trace (`mainTrace`), Lemma 7 (`lemma_update_runtime`), Lemma 8 (`lemma_augmenting_calls`), Lemma 9 (`lemma_augmenting_runtime`), Theorem 1 (`theorem_main`), and non-vacuity evaluations on $P_4$, $K_4$, and the 6-vertex separation graph.

## Source-to-Lean Correspondence

| Paper item | Source location (`main.tex`) | Lean declaration(s) (`namespace Papers.arxiv_2505_03419`) |
|:--- |:--- |:--- |
| Section 2 preliminaries ($N_L, N_R, T^2_L$) | Sec. 2 (L416–444) | `leftNeighbors`, `rightNeighbors`, `twoStepLeft`, `bipartiteBetween`, `BipartiteMatching` |
| Section 3 measures, $r = 1$ degeneracy & hierarchy | Sec. 3 (L462–526) | `ordered_measures_one_eq`, `unordered_measures_one_eq_degeneracy`, `ordered_admissibility_hierarchy`, `admissibility_hierarchy` |
| Separation diagram (`figures/measures.pdf`) | Sec. 3 (L501–505) | `measuresFigureGraph`, `measuresFigure_separation` |
| Lemma 1 (`lemma:NumberOfEdges`) | Sec. 3 (L545–552) | `lemma_numberOfEdges`, `admissibility_gt_of_edgeFinset_gt` |
| Lemma 2 (`lemma:small-pp-small-matching`) | Sec. 3 (L555–578) | `lemma_small_pp_small_matching`, `le_pathPackingNumber_two_of_isValidMatching`, `pathPackingNumber_two_eq_of_isMaximumMatching` |
| Lemma 3 (`lemma:Cand-stays-Cand`) | Sec. 3 (L580–601) | `lemma_cand_stays_cand`, `card_leftNeighbors_add_size_le_restrictTwoStepMatching` |
| Lemma 4 (`lemma:r-admissibility`) | Sec. 4 (L624–663) | `lemma_r_admissibility` |
| Algorithm `Augmenting` (`alg:Augmenting`) & orientation claim | Sec. 4.1 (L879–929, L996–1001) | `auxDigraph`, `sourceSet`, `sinkSet`, `augmenting`, `claim_auxDigraph_orientation` |
| Lemma 5 (`lemma:Augmenting`) | Sec. 4.1 (L722–725, L989–1013) | `lemma_augmenting`, `augmenting_fst_eq_false_iff_isMaximumMatching`, `augmenting_fst_eq_true_iff_not_isMaximumMatching` |
| Oracle Conditions (1)–(3) & Algorithm `Update` (`alg:Update`) | Sec. 4.1 (L699–783) | `OracleCond1`, `OracleCond2`, `OracleCond3`, `OracleConditionsHold`, `initOracle`, `returnVertex`, `oracleUpdate` |
| Lemma 6 (`lemma:Update`) & Claims (`claim:down-by-one`) | Sec. 4.1 (L791–874) | `claim_unchanged_matching_maximal`, `claim_mem_rightVerts_of_mem_matching`, `claim_down_by_one`, `lemma_update_init`, `lemma_update_step` |
| Lemma 7 (`lemma:UpdateRT`) | Sec. 4.1 (L932–956) | `lemma_update_runtime` |
| Lemma 8 (`lemma:AugmentingCalls`) | Sec. 4.1 (L958–981) | `lemma_augmenting_calls` |
| Lemma 9 (`lemma:AugmentingRT`) | Sec. 4.1 (L1031–1053) | `lemma_augmenting_runtime` |
| Theorem 1 (`theorem:main`) & `Main` | Sec. 4 (L605–619, L1058–1085) | `mainAlgorithm`, `theorem_main`, `mainAlgorithm_witness_pathGraph_four`, `mainAlgorithm_witness_completeGraph_four`, `mainAlgorithm_witness_measuresFigureGraph` |

See `## Formalization Notes` for statement discrepancies in Section 2 ($T^2_L(v)$), Lemma 4, and Lemma 5, along with compiling counterexamples and amended statements.

## Building

```bash
lake build
lake exe axioms --module Papers.arxiv_2505_03419
```
