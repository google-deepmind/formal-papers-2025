# Formalization of *Efficient $k$-limited Dominating Broadcasts in Product Graphs* (`arXiv:2502.04087`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Bharadwaj and A. Senthil Thilak, *Efficient $k$-limited Dominating Broadcasts in Product Graphs* (`m.tex`, `arXiv:2502.04087`), carried out strictly inside `namespace Papers.arxiv_2502_04087` using canonical `SimpleGraph` and complexity-theory carriers under **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

All compiled definitions, observations, constructions, lemmas, propositions, theorems, and corollaries in `m.tex:1-734` (up to `\end{document}`)—together with the diagrams `Tk1.png` and `k-eds3.png`—are formalized. Where literal compiled statements had boundary or hypothesis discrepancies, verified counterexamples and sharp amended theorems are provided and documented in [Formalization Notes](#formalization-notes). Commented draft sections (`m.tex:481-556`) and post-`\end{document}` text (`m.tex:735-793`), as well as the prose conclusion (`Section 4`), are outside the formal scope.

## Formalization Notes

This document records statement discrepancies and precision refinements identified while formalizing compiled results from `m.tex` (*Efficient $k$-limited Dominating Broadcasts in Product Graphs*, Bharadwaj & A. Senthil Thilak, `arXiv:2502.04087`). Items 1–7 below are each accompanied in Lean 4 by a verified counterexample and sharp amended theorem(s), Item 8 documents the $k = 1$ boundary witness and sharp $k \ge 2$ equivalence, and Item 9 records minor compiled-source notation notes; all Lean results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Cost Monotonicity Direction (`Observation 1.1`, `m.tex:196-198`)

- **Compiled statement**: $\gamma_{eb1}(G) \le \gamma_{eb2}(G) \le \dots \le \gamma_{ebk}(G)$, where $k = \mathrm{mcr}(G)$.
- **Note**: For $j < \mathrm{mcr}(G)$, no $j$-ELDB exists on $G$. Conversely, for $\mathrm{mcr}(G) \le k_1 \le k_2$, every $k_1$-ELDB is also a $k_2$-ELDB, so the optimal broadcast cost is non-increasing in $k$: $\gamma_{eb k_2}(G) \le \gamma_{eb k_1}(G)$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2502_04087.gammaEB_anti` (`Basic.lean`): proves $\gamma_{eb k_2}(G) \le \gamma_{eb k_1}(G)$ whenever $G$ is $k_1$-efficiently dominatable and $k_1 \le k_2$.
  - `Papers.arxiv_2502_04087.exists_strict_anti_gammaEB_mcr_one` and `gammaEB_subdividedClaw_one` / `gammaEB_subdividedClaw_two` (`DegreeBounds.lean`): on the subdivided claw $S_1(K_{1,3})$ (`SimpleGraph.subdividedClaw` on `Fin 7`), $\mathrm{mcr}(S_1(K_{1,3})) = 1$, $\gamma_{eb1}(S_1(K_{1,3})) = 3$, and $\gamma_{eb2}(S_1(K_{1,3})) = 2 < 3$.

### 2. Degree Bounds on $\gamma_{eb2}(G)$ (`Theorem 2.1`, `m.tex:222-228`)

- **Compiled statement**: $\dfrac{2n}{1+\Delta^2} \le \gamma_{eb2}(G) \le \dfrac{n}{1+\delta(G)}$.
- **Discrepancies**:
  1. **Lower bound**: A broadcaster with weight $1$ covers at most $1+\Delta$ vertices, and $2(1+\Delta) > 1+\Delta^2$ when $\Delta \in \{1, 2\}$. On $P_3$ (`pathGraph 3`), $|V| = 3$, $\Delta = 2$, and $\gamma_{eb2}(P_3) = 1$, so $(1 + \Delta^2)\gamma_{eb2}(P_3) = 5 < 6 = 2|V|$.
  2. **Upper bound**: A broadcaster with weight $2$ contributes $2$ to $\gamma_{eb2}(G)$ while covering at least $1 + \delta(G)$ vertices. On $C_4$ (`cycleGraph 4`), $|V| = 4$, $\delta = 2$, and $\gamma_{eb2}(C_4) = 2$, so $\gamma_{eb2}(C_4)(1+\delta) = 6 > 4 = |V|$.
- **Counterexamples & Repairs** (`DegreeBounds.lean`):
  - Counterexamples: `not_thm21_lower_bound_pathGraph_three`, `not_thm21_upper_bound_cycleGraph_four`.
  - Repaired lower bounds: `card_le_one_add_maxDegree_sq_mul_gammaEB_two` ($|V| \le (1+\Delta^2)\gamma_{eb2}$), `two_mul_card_le_max_mul_gammaEB_two` ($2|V| \le \max(2(1+\Delta), 1+\Delta^2)\gamma_{eb2}$), `two_mul_card_le_one_add_maxDegree_sq_mul_gammaEB_two` ($2|V| \le (1+\Delta^2)\gamma_{eb2}$ for $\Delta \ge 3$), and `two_mul_card_le_one_add_maxDegree_sq_mul_broadcastCost_of_one_free` (when no vertex has weight $1$).
  - Repaired upper bounds: `gammaEB_two_mul_one_add_minDegree_le_card` ($\gamma_{eb2}(1+\delta) \le |V|$ when $G$ is $1$-efficiently dominatable) and `gammaEB_two_mul_one_add_minDegree_le_two_mul_card` ($\gamma_{eb2}(1+\delta) \le 2|V|$ for any $2$-efficiently dominatable $G$).

### 3. Minimum Covering Radius of $G \cdot H$ for $1$-Free $G$ (`Corollary 2.2`, `m.tex:358-360`)

- **Compiled statement**: If $k$ is the minimum value for which a $1$-free graph $G$ is $[k]-\{1\}$-efficiently dominatable, then $\mathrm{mcr}(G \cdot H) = k$.
- **Note**: When $\mathrm{rad}(H) = 1$ and $G$ itself is $1$-efficiently dominatable, $G \cdot H$ admits a $1$-ELDB regardless of $G$'s $1$-free value $k \ge 2$.
- **Counterexample & Repair** (`LexicographicProduct.lean`):
  - Counterexample: `not_coro_clex_pathGraph_three_top_two`: $P_3$ is $1$-free with minimum $[k]-\{1\}$ value $k = 2$, yet $\mathrm{mcr}(P_3 \cdot K_2) = 1 \ne 2$.
  - Repair: `mcr_lexProd_of_oneFree_of_radius_ne_one` establishes $\mathrm{mcr}(G \cdot H) = k$ under the additional hypothesis $\mathrm{rad}(H) \ne 1$ (for connected nontrivial $G$ and finite nontrivial $H$).

### 4. Minimum Covering Radius of $C_m \cdot H$ (`Theorem 2.10`, `m.tex:367-403`)

- **Compiled statement**: *"$\mathrm{mcr}(C_m \cdot H) = 1$ if and only if $m \equiv 0 \pmod 3$ and $\operatorname{rad}(H) = 1$. And in all other cases,"* $\mathrm{mcr}(C_m \cdot H)$ equals $2$ if $m \equiv 0 \pmod 5$ and $m \in \{3, 4\}$, $4$ if $m \in \{9, 16, 18, 23\}$, $5$ if $m = 11$, $6$ if $m = 13$, and $3$ otherwise.
- **Discrepancies**:
  1. When $\mathrm{rad}(H) = 1$ and $m \not\equiv 0 \pmod 3$, $\mathrm{mcr}(C_m \cdot H) = \mathrm{mcr}(C_m)$ rather than following the $1$-free case split; e.g., $\mathrm{mcr}(C_8 \cdot K_2) = 2 \ne 3$.
  2. In the $2$-case (`m.tex:371`), *"and"* should be *"or"* ($m \equiv 0 \pmod 5$ or $m \in \{3, 4\}$).
  3. Even when $\mathrm{rad}(H) \ne 1$, the case $m = 8$ is omitted from $\{9, 16, 18, 23\}$: since $5, 7 < 8 < 5 + 5$, no $3$-ELDB exists on $C_8 \cdot H$ without weight $1$, whereas a single weight-$4$ vertex covers $C_8 \cdot H$, giving $\mathrm{mcr}(C_8 \cdot P_4) = 4 \ne 3$.
- **Counterexamples & Repairs** (`LexicographicProduct.lean`):
  - Counterexamples: `counterexample_cycleGraph_eight_lexProd_top_two` and `counterexample_cycleGraph_eight_lexProd_pathGraph_four`.
  - Repairs: `mcr_cycleGraph_lexProd_of_radius_eq_one` ($\mathrm{mcr}(C_m \cdot H) = \mathrm{mcr}(C_m)$ when $\mathrm{rad}(H) = 1$) and `mcr_cycleGraph_lexProd_of_radius_ne_one` (complete amended formula for $\mathrm{rad}(H) \ne 1$ with $m \equiv 0 \pmod 5 \lor m \in \{3, 4\}$ and $\{8, 9, 16, 18, 23\}$).

### 5. Optimality Claim for $C_m \boxtimes P_n$ (`Corollary 2.5`, `m.tex:459-461`)

- **Compiled statement**: The broadcast constructed in the proof of `Theorem 2.14` (`m.tex:436-457`) is a $\gamma_{ebk}$-broadcast of $C_m \boxtimes P_n$.
- **Note**: In Case (iv) ($m \not\equiv 0 \pmod 3$, $m \notin \{4, 7\}$), the proof's broadcast places one weight-$2$ row and $(m-5)/3$ weight-$1$ rows (for $m \equiv 2 \pmod 3$), which is strictly suboptimal when $5 \mid m$ (four weight-$2$ rows on $C_{20} \boxtimes P_4$ achieve cost $8 < 12$) and can also be beaten by non-row-constant $2$-ELDBs (on $C_{20} \boxtimes P_8$, an explicit $10$-center $2$-ELDB achieves cost $15 < 16$).
- **Counterexamples & Repairs** (`StrongProduct.lean`):
  - Counterexamples: `not_coro25_cycleGraph_20_strongProd_pathGraph_4` and `exists_cost_15_broadcast_cycleGraph_20_strongProd_pathGraph_8`.
  - Exact optimality holds in Cases (i)–(iii) and for $1 \le n \le 3$: `gammaEB_cycleGraph_strongProd_pathGraph_of_mod_three`, `gammaEB_cycleGraph_four_strongProd_pathGraph`, `gammaEB_cycleGraph_seven_strongProd_pathGraph`, `gammaEB_cycleGraph_strongProd_pathGraph_of_le_three`, together with the Case (iv) upper bounds `gammaEB_cycleGraph_strongProd_pathGraph_le_of_mod_two` and `gammaEB_cycleGraph_strongProd_pathGraph_le_of_mod_one`.

### 6. Perfect $3$-Code Condition for $C_7 \boxtimes H$ (`Corollary 2.6`, `m.tex:464-466`)

- **Compiled statement**: If $H$ has a perfect $1$-code and a perfect $2$-code, then $\mathrm{mcr}(C_m \boxtimes H) = \mathrm{mcr}(C_m)$.
- **Note**: For $m = 7$, $\mathrm{mcr}(C_7) = 3$, and a $3$-ELDB of $C_7 \boxtimes H$ constructed along a single $H$-fiber uses a perfect $3$-code of $H$; having only perfect $1$- and $2$-codes is insufficient.
- **Counterexample & Repair** (`StrongProduct.lean`):
  - Counterexample: `not_coro26_cycleGraph_7_strongProd_cycleGraph_15`: $C_{15}$ has both a perfect $1$-code and a perfect $2$-code, yet closed balls of radii $1 \le r \le 6$ in $C_7 \boxtimes C_{15}$ have sizes $\{9, 25, 49, 63, 77, 91\}$, none of whose nonnegative integer combinations sum to $105 = |V(C_7 \boxtimes C_{15})|$, so $\mathrm{mcr}(C_7 \boxtimes C_{15}) = 7 \ne 3$.
  - Repair: `mcr_cycleGraph_strongProd_repaired` proves $\mathrm{mcr}(C_m \boxtimes H) = \mathrm{mcr}(C_m)$ when $H$ has perfect $1$- and $2$-codes and either $m \ne 7$ or $H$ also has a perfect $3$-code.

### 7. Support Vertices at Exact Distance $f(v)$ (`Observation 3.1`, `m.tex:567-569`)

- **Compiled statement**: If $f$ is an efficient dominating broadcast on $G$, then no support vertex is at distance $f(v)$ from a broadcasting vertex $v$.
- **Note**: A single-leaf support vertex can be dominated from its own leaf broadcasting with weight $1$ (distance $1 = f(\ell)$).
- **Counterexample & Repairs** (`TreeTk.lean`):
  - Counterexample: `not_obs_oTk_completeGraph_two`: on $K_2$, $0$ is a support vertex for leaf $1$, and $f(1) = 1, f(0) = 0$ is a $1$-ELDB with $d(0, 1) = 1 = f(1)$.
  - Adjusted formulations: `obs_oTk_repaired` proves that if $\ell$ is a leaf adjacent to support vertex $s$ and a broadcaster $v$ satisfies $d(s, v) = f(v)$, then $v = \ell$ and $f(\ell) = 1$; `obs_oTk_twin_leaf` and `obs_oTk_twin_leaf_lt` prove that if $s$ has at least two distinct leaves, no broadcaster $v$ has $d(s, v) = f(v)$ (strictly $d(s, v) < f(v)$).

### 8. $k = 1$ Boundary in the Exact 3-SAT Reduction (`Theorem 3.1`, `m.tex:608-673`)

- **Formalization note**: For $k = 1$, $G_1(\Phi, 1)$ has zero internal path vertices ($k - 1 = 0$), so clause vertices attach directly to literal centers and can broadcast with weight $1$ to dominate an unsatisfiable instance. On `unsatExactWitness` (`NPCompleteness.lean`), $\Phi$ has pairwise distinct variables per clause and is not in `exactThreeSATLanguage` (`unsatExactWitness_not_mem`), yet `g1Graph unsatExactWitness 1` admits a $1$-ELDB (`isKEfficientlyDominatable_g1Graph_one_unsatExactWitness`). Requiring $k \ge 2$ and clause-distinct variables (`HasDistinctClauseVars Φ`, enforced by `threeSATToExactThreeSAT`) makes the equivalence exact (`isKEfficientlyDominatable_g1Graph_iff`) and yields unconditional $\mathrm{NP}$-completeness at $k = 2$ (`eldbLanguage_isNPComplete`).

### 9. Minor Source Notation Notes (`Definition 1.4` and `Section 3.2`)

- **`Definition 1.4` (`m.tex:200-211`)**: Both the introductory sentence (`m.tex:200`) and the set formula (`m.tex:205`) for $F_k(G)$ write *"k-ELDB"*, whereas for $k < \mathrm{mcr}(G)$ no full dominating $k$-ELDB exists by definition (`m.tex:200`) and `Observation 1.2` (`m.tex:209-211`) equates $F_1(G)$ with the $2$-packing maximum $F(G)$; thus the feasible broadcasts in $F_k(G)$ are partial efficient $k$-limited broadcasts (each vertex dominated by at most one broadcaster), formalized as `IsEfficientKLimited` in `Basic.lean` (`efficientCoveringNumber`, `efficientDominationNumber_eq_efficientCoveringNumber_one`).
- **`Abstract` and `Section 3.2` (`m.tex:129, 674`)**: Informal prose phrases the decision problem as determining whether $\mathrm{mcr}(G) = k$, whereas the formal decision instance (`m.tex:599-601`) and `Theorem 3.1` (`m.tex:608-610`) ask whether $G$ admits a $k$-ELDB (equivalently $\mathrm{mcr}(G) \le k$, formalized as `eldbLanguage` in `ELDBLanguage.lean`).

## Source & Attribution

- **Title**: *Efficient $k$-limited Dominating Broadcasts in Product Graphs*
- **Author(s)**: Bharadwaj, A. Senthil Thilak
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2502.04087 (`arXiv:2502.04087v1`); arXiv math.CO (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- [`../arxiv-2502.04087.lean`](Papers/arxiv_2502_04087/) — Root module re-exporting all paper modules.
- [`Basic.lean`](Papers/arxiv_2502_04087/Basic.lean) — Broadcast primitives, $k$-ELDB, $\mathrm{mcr}(G)$, $\gamma_{ebk}(G)$, $F_k(G)$ (`SimpleGraph.IsTwoPacking`, `SimpleGraph.setClosedNeighborSet`), $1$-free graphs, perfect $r$-codes, and repaired cost monotonicity.
- [`DegreeBounds.lean`](Papers/arxiv_2502_04087/DegreeBounds.lean) — Metric-ball bounds, Observation 1.1 counterexample on $S_1(K_{1,3})$ (`SimpleGraph.subdividedClaw`), and amended Theorem 2.1 degree bounds with $P_3$ and $C_4$ counterexamples.
- [`StandardGraphs.lean`](Papers/arxiv_2502_04087/StandardGraphs.lean) — Path perfect $d$-codes, Theorem 2.2 ($P_n$ and $1$-free $2$-ELDB bounds), Theorem 2.3 ($C_n$), and Theorem 2.4 ($S_i(K_{1,n-1})$).
- [`LexicographicProduct.lean`](Papers/arxiv_2502_04087/LexicographicProduct.lean) — Section 2.2.1 lexicographic product broadcasts, $\mathrm{mcr}(G \cdot H) \ge \mathrm{mcr}(G)$, $P_m \cdot H$, $[k]-\{1\}$ lifting, amended Corollary `clex`, and repaired $C_m \cdot H$.
- [`StrongProduct.lean`](Papers/arxiv_2502_04087/StrongProduct.lean) — Section 2.2.2 strong product broadcasts, $\mathrm{mcr}(G \boxtimes H) \ge \max\{\mathrm{mcr}(G), \mathrm{mcr}(H)\}$, $C_m \boxtimes P_n$, Corollary 2.5–2.6 counterexamples and adjusted formulations, and $\mathrm{rad}(G) = 1$ / $K_{1,n} \boxtimes H$ / $K_m \boxtimes H$.
- [`TreeTk.lean`](Papers/arxiv_2502_04087/TreeTk.lean) — Section 3.1 leaf-support observation (`SimpleGraph.IsLeaf`, `SimpleGraph.IsSupportVertex`, counterexample on $K_2$, and ambient repairs), bicentral trees $T_k$ (`Tk1.png`), `Tklemma`, and ambient center-forcing.
- [`ELDBLanguage.lean`](Papers/arxiv_2502_04087/ELDBLanguage.lean) — $k$-ELDB decision language, polynomial-time APSP certificate verifier (`eldbLanguage_inNP`), and `threeSATToExactThreeSAT` reduction.
- [`NPCompleteness.lean`](Papers/arxiv_2502_04087/NPCompleteness.lean) — Reduction graph $G_1(\Phi, k)$ (`k-eds3.png`), parametric equivalence ($k \ge 2$), $k = 1$ witness, and unconditional $\mathrm{NP}$-completeness (`eldbLanguage_isNPComplete`).

## Source-to-Lean Correspondence

| Compiled Source Item (`m.tex`) | Lean Declaration(s) | Module | Notes |
|:--- |:--- |:--- |:--- |
| §1 Broadcast primitives (`m.tex:161-175`) | `broadcastingVertices`, `silentVertices`, `DominatesVertex`, `hearerSet`, `IsOverdominated`, `closedBroadcastNeighborhood`, `broadcastCost`, `twoPackingInfluence`, `efficientDominationNumber`, `IsKLimitedDominatingBroadcast` | `Basic.lean` | Canonical `SimpleGraph` API (`IsTwoPacking`, `setClosedNeighborSet`) |
| Def 1.1 $k$-ELDB (`m.tex:177-179`) | `IsEfficientKLimitedBroadcast`, `isEfficientKLimitedBroadcast_one_iff_isPerfectCode`, `IsKEfficientlyDominatable` | `Basic.lean` | Bridges to `SimpleGraph.IsPerfectCode` |
| Def 1.2 $\mathrm{mcr}(G)$ (`m.tex:183-185`) | `mcr`, `one_le_mcr`, `mcr_le_radius`, `mcr_eq_one_iff_exists_isPerfectCode` | `Basic.lean` | Sharp on connected nontrivial finite graphs |
| Def 1.3 $\gamma_{ebk}(G)$ (`m.tex:189-194`) | `gammaEB`, `gammaEB_le_broadcastCost`, `exists_isEfficientKLimitedBroadcast_cost_eq_gammaEB` | `Basic.lean` | Total broadcast cost infimum |
| Obs 1.1 $\gamma_{ebk}$ monotonicity (`m.tex:196-198`) | `gammaEB_anti`, `exists_strict_anti_gammaEB_mcr_one`, `gammaEB_subdividedClaw_one`, `gammaEB_subdividedClaw_two` | `Basic.lean`, `DegreeBounds.lean` | Repaired (non-increasing) + `SimpleGraph.subdividedClaw` counterexample ([Formalization Notes](#formalization-notes)) |
| Def 1.4 & Obs 1.2 $F_k(G)$ (`m.tex:202-211`) | `IsEfficientKLimited`, `dominatedVertexSet`, `efficientCoveringNumber`, `efficientDominationNumber_eq_efficientCoveringNumber_one`, `efficientCoveringNumber_mono`, `efficientCoveringNumber_radius_eq_card` | `Basic.lean` | Full monotonicity chain to $\|V(G)\|$ |
| Thm 2.1 degree bounds (`m.tex:222-228`) | `card_le_one_add_maxDegree_sq_mul_gammaEB_two`, `two_mul_card_le_max_mul_gammaEB_two`, `two_mul_card_le_one_add_maxDegree_sq_mul_gammaEB_two`, `gammaEB_two_mul_one_add_minDegree_le_card`, `gammaEB_two_mul_one_add_minDegree_le_two_mul_card`, `not_thm21_lower_bound_pathGraph_three`, `not_thm21_upper_bound_cycleGraph_four` | `DegreeBounds.lean` | Amended bounds + $P_3$, $C_4$ counterexamples ([Formalization Notes](#formalization-notes)) |
| Thm 2.2 $P_n$ (`m.tex:231-233`) | `pathPerfectCode`, `isPerfectRCode_pathPerfectCode`, `mcr_pathGraph`, `gammaEB_pathGraph`, `gammaEB_oneFree_pathGraph_two` | `StandardGraphs.lean` | Proved for all $n \ge 1, k \ge 1$ |
| Thm 2.3 $C_n$ (`m.tex:234-263`) | `isPerfectRCode_cycleGraph_one_iff`, `isPerfectRCode_cycleGraph_two_iff`, `mcr_cycleGraph`, `gammaEB_cycleGraph` | `StandardGraphs.lean` | Proved for all $n \ge 3$ |
| Thm 2.4 $S_i(K_{1,n-1})$ (`m.tex:268-287`) | `subdividedStar`, `subdividedStar_zero_iso_starGraph`, `mcr_subdividedStar`, `gammaEB_subdividedStar_one` | `StandardGraphs.lean` | Exact for all $i \ge 0$, $m = n - 1 \ge 1$ |
| §2.2.1 Def `def_lex` (`m.tex:292-299`) | `SimpleGraph.lexProd` (`PaperLib.Combinatorics.FailedZeroForcing.Products`) | `LexicographicProduct.lean` | Reuses canonical carrier |
| Obs `obs_lex` (`m.tex:306-308`) | `snd_eq_of_isEfficientKLimited_lexProd`, `snd_eq_of_isEfficientKLimitedBroadcast_lexProd` | `LexicographicProduct.lean` | Under `¬ G.IsIsolated u` |
| Prop `prop` (`m.tex:310-319`) | `exists_eccent_le_one_of_lexProd_eq_one`, `radius_eq_one_of_lexProd_eq_one`, `not_prop_of_isIsolated` | `LexicographicProduct.lean` | Plus isolated-vertex boundary check ($P_1 \cdot P_4$) |
| Thm $\mathrm{mcr}(G \cdot H) \ge \mathrm{mcr}(G)$ (`m.tex:321-326`) | `isKEfficientlyDominatable_of_lexProd`, `mcr_le_mcr_lexProd`, `mcr_lexProd_eq_mcr_of_radius_eq_one` | `LexicographicProduct.lean` | Handles `Subsingleton V` and general connected `G` |
| Thm `pmh`, Thm & Coro on $P_m \cdot H$ (`m.tex:328-349`) | `mcr_pathGraph_lexProd_eq_one_iff`, `mcr_pathGraph_lexProd_of_radius_ne_one`, `mcr_pathGraph_lexProd`, `mcr_pathGraph_one_lexProd_pathGraph_four` | `LexicographicProduct.lean` | Exact for $m \ge 2$ plus $m = 1$ boundary check |
| Thm $[k]-\{1\}$ lifting (`m.tex:352-356`) | `IsKOneFreeEfficientlyDominatable`, `IsOneFree`, `isKOneFreeEfficientlyDominatable_lexProd` | `Basic.lean`, `LexicographicProduct.lean` | Direct fiber projection |
| Coro `clex` (`m.tex:358-360`) | `not_coro_clex_pathGraph_three_top_two`, `mcr_lexProd_of_oneFree_of_radius_ne_one` | `LexicographicProduct.lean` | Counterexample $P_3 \cdot K_2$ + $\mathrm{rad}(H) \ne 1$ repair ([Formalization Notes](#formalization-notes)) |
| Coro on $1$-ED $G$ (`m.tex:363-365`) | `two_le_mcr_lexProd_iff` | `LexicographicProduct.lean` | Exact equivalence |
| Thm on $C_m \cdot H$ (`m.tex:367-403`) | `mcr_cycleGraph_lexProd_eq_one_iff`, `mcr_cycleGraph_lexProd_of_radius_eq_one`, `mcr_cycleGraph_lexProd_of_radius_ne_one`, `counterexample_cycleGraph_eight_lexProd_top_two`, `counterexample_cycleGraph_eight_lexProd_pathGraph_four` | `LexicographicProduct.lean` | Counterexamples ($C_8 \cdot K_2$, $C_8 \cdot P_4$) + full repair ([Formalization Notes](#formalization-notes)) |
| §2.2.2 Def `def_str` & Thm `dis_str` (`m.tex:408-418`) | `G ⊠ H`, `SimpleGraph.edist_strongProd`, `SimpleGraph.dist_strongProd` | `StrongProduct.lean` | Reuses canonical `StrongProduct.Metric` |
| Coro `dom_str` (`m.tex:420-422`) | `dominatesVertex_strongProd_iff_of_edist_le` | `StrongProduct.lean` | Direct metric characterization |
| Thm `mcr_str` (`m.tex:424-429`) | `isKEfficientlyDominatable_left_of_strongProd`, `isKEfficientlyDominatable_right_of_strongProd`, `max_mcr_le_mcr_strongProd` | `StrongProduct.lean` | Also bounds $\gamma_{eb p}$ monotonically |
| Thm `ed_str` (`m.tex:431-433`) | `isKEfficientlyDominatable_strongProd_one`, `mcr_strongProd_eq_one_of_eq_one` | `StrongProduct.lean` | Direct product-code proof |
| Thm `cmpnbroad` (`m.tex:436-457`) | `mcr_cycleGraph_strongProd_pathGraph` | `StrongProduct.lean` | Uses `pathPerfectCode` for all $m \ge 3, n \ge 1$ |
| Coro 2.5 (`m.tex:459-461`) | `not_coro25_cycleGraph_20_strongProd_pathGraph_4`, `exists_cost_15_broadcast_cycleGraph_20_strongProd_pathGraph_8`, `gammaEB_cycleGraph_strongProd_pathGraph_of_mod_three`, `gammaEB_cycleGraph_four_strongProd_pathGraph`, `gammaEB_cycleGraph_seven_strongProd_pathGraph`, `gammaEB_cycleGraph_strongProd_pathGraph_of_le_three` | `StrongProduct.lean` | Counterexamples + sharp exact cases ([Formalization Notes](#formalization-notes)) |
| Coro 2.6 (`m.tex:464-466`) | `not_coro26_cycleGraph_7_strongProd_cycleGraph_15`, `mcr_cycleGraph_strongProd_repaired` | `StrongProduct.lean` | Counterexample $C_7 \boxtimes C_{15}$ + perfect $3$-code repair ([Formalization Notes](#formalization-notes)) |
| Thm $\mathrm{rad}(G)=1$ & Coro $K_{1,n}, K_m$ (`m.tex:468-479`) | `mcr_strongProd_of_radius_eq_one`, `gammaEB_strongProd_of_radius_eq_one`, `mcr_starGraph_strongProd`, `gammaEB_starGraph_strongProd`, `mcr_completeGraph_strongProd`, `gammaEB_completeGraph_strongProd` | `StrongProduct.lean` | Covers all $n \ge 0$ and $m \ge 1$ |
| §3.1 Obs `obs_oTk` (`m.tex:567-569`) | `not_obs_oTk_completeGraph_two`, `obs_oTk_repaired`, `obs_oTk_twin_leaf`, `obs_oTk_twin_leaf_lt` | `TreeTk.lean` | Reuses `SimpleGraph.IsLeaf`, `IsSupportVertex`; $K_2$ counterexample + adjusted formulations |
| Construction `Tk` (`m.tex:572-585`, `Tk1.png`) | `TkVertex`, `treeTk`, `card_tkVertex`, `isTree_treeTk`, `tkLiftInduceIso`, `tkAttachP3Iso` | `TreeTk.lean` | Verified against `Tk1.png`; $4k - 2$ vertices |
| Lemma `Tklemma` (`m.tex:588-595`) | `isEfficientKLimitedBroadcast_treeTk_iff`, `mcr_treeTk`, `gammaEB_treeTk`, `treeTk_embed_centers_forced` | `TreeTk.lean` | Unique broadcast up to center swap + ambient forcing |
| §3.2 Thm `npc` (`m.tex:597-674`, `k-eds3.png`) | `ELDBInstance`, `encodeELDB`, `eldbLanguage`, `eldbLanguage_inNP`, `exactThreeSATLanguage`, `threeSATToExactThreeSAT`, `G1Vertex`, `g1Graph`, `card_g1Vertex`, `isKEfficientlyDominatable_g1Graph_iff`, `isKEfficientlyDominatable_g1Graph_one_unsatExactWitness`, `threeSATToELDB`, `eldbLanguage_isNPHard`, `eldbLanguage_isNPComplete` | `ELDBLanguage.lean`, `NPCompleteness.lean` | Unconditional $\mathrm{NP}$-completeness + parametric reduction for $k \ge 2$ (`k = 1` note in [Formalization Notes](#formalization-notes)) |
