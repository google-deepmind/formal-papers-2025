# Cops and Robbers on Graphs with Path Constraints (`arXiv:2509.10941`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All definitions, lemmas, claims, theorems, and open problems from Alexander Clow and Erin Meger, *Cops and Robbers on Graphs with Path Constraints* (`arXiv:2509.10941v1`), are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The notes below document the edge-case repairs and conventions adopted during formalization:

1. **No-isolated-vertices / `[Nontrivial V]` hypothesis in Lemma 4.4 (`lemma_4_4_cliqueSub_copNumber`, `lemma_4_4_cliqueSub_copNumber_of_connected` in `CliqueSub.lean`)**: The printed statement of Lemma 4.4 (citing Lemma 2.2 of Joret, Kamiński, and Theis, 2010) asserts $c(G) \le c(H)$ for $H = \mathrm{cliqueSubstitution}(G)$ without restricting $G$. Whenever $G$ has an isolated vertex—in particular for the one-vertex connected graph $G = K_1$—that vertex contributes no darts to `G.Dart`. For $G = K_1$, `G.Dart` is empty, so $\mathrm{cliqueSubstitution}(K_1)$ is the empty graph and satisfies $c(\mathrm{cliqueSubstitution}(K_1)) = 0 < 1 = c(K_1)$ (and for disconnected graphs with an isolated vertex such as $K_2 + K_1$, $c(K_2 + K_1) = 2 > 1 = c(\mathrm{cliqueSubstitution}(K_2 + K_1))$). To repair this, `lemma_4_4_cliqueSub_copNumber` assumes `G` has no isolated vertices (`∀ v : V, ∃ u : V, G.Adj v u`), and `lemma_4_4_cliqueSub_copNumber_of_connected` assumes `[Nontrivial V]` alongside `G.Connected` (excluding $K_1$).
2. **`Subsingleton V` fallback in Theorem 1.3 (`theorem_1_3_path_to_claw_reduction` in `CliqueSub.lean`)**: Because $\mathrm{cliqueSubstitution}(K_1)$ is empty, `theorem_1_3_path_to_claw_reduction` branches on `subsingleton_or_nontrivial V`. When `Subsingleton V` holds (i.e., $G \cong K_1$ under `G.Connected`), it sets $H = G$ itself: since $p = \mathrm{longestPathOrder}(K_1) = 1$, each forbidden graph ($P_{2p+1}$ with $2p + 1 \ge 3$, `clawGraph`, `butterflyGraph`, $C_4$, and $C_5$) has at least $3$ vertices and cannot embed injectively into `V`, while $c(H) \ge t$ holds trivially. When `Nontrivial V` holds, the theorem takes $H = \mathrm{cliqueSubstitution}(G)$ and applies Lemmas 4.1–4.4.
3. **Upper bound `i ≤ 3 * (m - 1)` in Section 3, Claim 2 (`claim_2_one_third_saturating` in `PathClawButterfly.lean`)**: The preprint states Claim 2 unconditionally for all $i \ge 3$. With $m = \lceil (k - 1)/3 \rceil = \lfloor (k + 1)/3 \rfloor$ path cops $\mathcal{C}^0, \dots, \mathcal{C}^{m-1}$ occupying $\{u_{i - 3j} : 0 \le j \le m - 1,\, 3j \le i\}$ and a stationary guard on $u_0$, $\frac{1}{3}$-saturation fails once $i$ exceeds $3m$ (for example, when $m = 1$ and $i = 4$, only $\{u_0, u_4\}$ are occupied, leaving the consecutive pair $(u_1, u_2)$ without a cop on $u_1$, $u_2$, or both of $u_0, u_3$; similarly for $m = 2$ and $i = 7$, only $\{u_0, u_4, u_7\}$ are occupied). `claim_2_one_third_saturating` therefore adds the explicit upper bound `i ≤ 3 * (m - 1)`. This bound holds at every application in Theorem 1.2 because $k - 1 \le 3m$ and Step 2 stops before $i = k - 3$ (when $u_0 \dots u_{k-3} r_{k-4} r_{k-3}$ forms an induced $P_k$), so Claim 2 is only invoked for $3 \le i \le k - 4 \le 3(m - 1)$.
4. **$k = 1$ typo in Conjecture 6.2 (`PathClawLowerBoundConjecture` in `Defs.lean`)**: The source statement of Conjecture 6.2 quantifies over all integers $k \ge 1$. Since $P_1 = K_1$, every nonempty (and hence every connected) graph contains an induced $P_1$, making the literal statement false at $k = 1$ (an evident indexing slip in the preprint for $k \ge 2$ or $k \ge 3$). `PathClawLowerBoundConjecture` retains the literal bound `1 ≤ k` together with `G.Connected` for fidelity to the printed statement.
5. **Standing connectedness hypothesis and path-length convention**: Following Section 1 (*"We suppose all graphs are connected, unless stated otherwise"*), `G.Connected` (which implies `Nonempty V`) is included explicitly in `SivaramanConjecture`, `theorem_1_2_path_claw_butterfly_free`, `theorem_1_3_path_to_claw_reduction`, `theorem_1_4_main_longest_path`, `theorem_1_5_e_free`, `LinearLowerInPathLengthConjecture`, `PathClawLowerBoundConjecture`, and `PathFreeLowerBoundProblem`. Throughout the paper, a path "of length $p$" means a path of vertex order $p$ (matching $P_p$ having $p$ vertices and Lemma 4.3 proving $P_{2p+1}$-freeness). Under `[Finite V]`, this is formalized as `G.longestPathOrder = p` (`PaperLib`); infinite-graph generalizations (`lemma_4_3_cliqueSub_induced_paths_of_forall` and `theorem_1_4_main_longest_path_of_forall`) assume `∀ m : ℕ, G.HasPathOfOrder m → m ≤ p`. Theorems 1.2, 1.5, and `corollary_path_claw_free` require no finiteness hypothesis.
6. **Indexing, arithmetic, and minor source-text clarifications**:
   - `IsFlail` (`Defs.lean`) uses `0`-based `Fin (k + 1)` indexing for $u_1 \dots u_{k+1}$ and `Fin t` for $v_1 \dots v_t$. Thus $1 < i < k$ in Lemma 3.1 becomes `0 < i.1` and `i.1 + 1 < k`; $3 \le i \le k - 3$ in Lemma 5.1 becomes `2 ≤ i.1` and `i.1 + 3 < k`; and `lemma_3_2_flail_claw_butterfly` makes explicit `0 < i.1` (implicit in $(i - 1, j) \in S$). Redundant source hypotheses (`_hk : 3 ≤ k` in Lemma 3.1 and `_hno_k` in Lemma 5.1) are retained in the Lean signatures to preserve literal statement alignment.
   - Ceiling bounds $\lceil (k - 1)/3 \rceil$, $\lceil 2p/3 \rceil$, and $\lceil (k - 1)/2 \rceil$ are formalized via `Nat.ceil` over `ℚ` and linked to natural-number division in `Defs.lean`. In Conjectures 6.1 and 6.2, `ε : ℚ` (`0 < ε`) is equivalent to `ε : ℝ` (`0 < ε`) since path orders and cop numbers are natural numbers, and `[Fintype V]` with `∃ c : ℕ, G.copNumber = c` records finite cop numbers.
   - `CopFirstCaptures` and `isWinningCopConfig_iff_forall_copFirst` bridge the paper's cop-moves-first descriptions to `PaperLib`'s robber-moves-first `SimpleGraph.copNumber`. Small-$k$ cases ($k \le 3$) in Theorems 1.2 and 1.5 are dispatched via `copNumber_le_one_of_pathGraph_three_free` ($c(G) \le 1$).
   - Minor typos in the source proofs—the omitted upper bound $j < \lceil (k - 1)/3 \rceil$ in the $C^\Downarrow = C$ relabeling bullet of Section 3, and occasional occurrences of $G$ for $H = \mathrm{cliqueSubstitution}(G)$ in Lemma 4.2 and the proof of Theorem 1.3—are handled cleanly in `step2Depart` and `CliqueSub.lean`.

## Source & Attribution

- **Title**: *Cops and Robbers on Graphs with Path Constraints*
- **Author(s)**: Alexander Clow, Erin Meger
- **Copyright**: Copyright © 2025 Alexander Clow, Erin Meger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.10941v1 (`arXiv:2509.10941v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization proves all definitions, lemmas, claims, and theorems of Alexander Clow and Erin Meger, *Cops and Robbers on Graphs with Path Constraints* (`arXiv:2509.10941v1`), in Lean 4 inside `namespace Papers.arxiv_2509_10941`, solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Every graph-theoretic statement is formulated on canonical shared carriers from `Mathlib` and `PaperLib`:
- `SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.Dart`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.completeBipartiteGraph` (`Mathlib`)
- `SimpleGraph.copNumber`, `SimpleGraph.IsCopWin`, `SimpleGraph.RobberFirstCaptures`, `SimpleGraph.IsWinningCopConfig` (`PaperLib.Combinatorics.SimpleGraph.CopNumber`)
- `SimpleGraph.IsInducedSubgraphFree` (`PaperLib.Combinatorics.ErdosHajnal.Basic`)
- `SimpleGraph.IsClawFree` (`PaperLib.Combinatorics.SimpleGraph.OddIndependence`)
- `SimpleGraph.bowtieGraph` (`PaperLib.Combinatorics.SimpleGraph.FlowSeparability`)
- `SimpleGraph.HasPathOfOrder`, `SimpleGraph.longestPathOrder` (`PaperLib.Combinatorics.ExtremalGraphTheory.ExtendedCycle`)

Open conjectures and problems from Sections 1 and 6 (`Conjecture 1.1`, `Conjecture 6.1`, `Conjecture 6.2`, `Problem 6.3`) are recorded as `Prop` definitions in `Defs.lean`.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2509_10941.lean` | Top-level export module re-exporting all leaves below |
| `Papers/arxiv_2509_10941/Defs.lean` | `clawGraph`, `butterflyGraph`, `eGraph`, `IsInducedPathSeq`, `IsFlail`, `IsOneThirdSaturating`, `cliqueSubstitution`, `CopFirstCaptures` bridge to `SimpleGraph.copNumber`, ceiling helpers, and Conjectures 1.1, 6.1, 6.2 & Problem 6.3 |
| `Papers/arxiv_2509_10941/FlailLemmas.lean` | Lemma 3.1 (`lemma_3_1_flail_claw`), Lemma 3.2 (`lemma_3_2_flail_claw_butterfly`), Lemma 5.1 (`lemma_5_1_flail_e_free`), and direct induced-path flail wrappers |
| `Papers/arxiv_2509_10941/GyarfasStep1.lean` | Shared Step 1 Gyárfás path-building strategy (`StrategyCop`, `step1Config`, `Step1Verts`, `gyarfas_step1_capture`) and small-`k` base case (`copNumber_le_one_of_pathGraph_three_free`) |
| `Papers/arxiv_2509_10941/CliqueSub.lean` | Lemma 4.1 (`lemma_4_1_cliqueSub_neighborhood`, `lemma_4_1_cliqueSub_neighborhood_card`), Lemma 4.2 (`lemma_4_2_cliqueSub_c4_c5_free`), Lemma 4.3 (`lemma_4_3_cliqueSub_induced_paths`), Lemma 4.4 (`lemma_4_4_cliqueSub_copNumber`), and **Theorem 1.3** (`theorem_1_3_path_to_claw_reduction`) |
| `Papers/arxiv_2509_10941/PathClawButterfly.lean` | Section 3 Step 2 strategy: Claims 1–4 (`claim_1_cop_on_u0`, `claim_2_one_third_saturating`, `claim_3_no_adj_last_two`, `claim_4_capture_of_neighbor`) and **Theorem 1.2** (`theorem_1_2_path_claw_butterfly_free`) |
| `Papers/arxiv_2509_10941/EFree.lean` | Section 5 Step 2 arrival bound (`eFree_step2_arrival_bound`), coverage schedule (`step2_eFree_coverage`), **Theorem 1.5** (`theorem_1_5_e_free`), and the `(P_k, claw)`-free corollary (`corollary_path_claw_free`) |
| `Papers/arxiv_2509_10941/MainResults.lean` | **Theorem 1.4** (`theorem_1_4_main_longest_path` and general `theorem_1_4_main_longest_path_of_forall`) plus non-degenerate joint-hypothesis witnesses (`witness_cliqueSub_cycleGraph_four`, `witness_isOneThirdSaturating_six`) |

## Paper-to-Lean Result Index

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2509_10941.*`) |
|---|---|
| Conjecture 1.1 (`Conj: main`, L143) | `SivaramanConjecture` (`Defs.lean`) |
| Theorem 1.2 (`Thm: path,claw,butterfly free`, L184) | `theorem_1_2_path_claw_butterfly_free` (`PathClawButterfly.lean`) |
| Theorem 1.3 (`Thm: path to claw reduction`, L194) | `theorem_1_3_path_to_claw_reduction` (`CliqueSub.lean`) |
| Theorem 1.4 (`Thm: main longest path`, L202) | `theorem_1_4_main_longest_path` (`MainResults.lean`) |
| Theorem 1.5 (`Thm: E free`, L224) | `theorem_1_5_e_free` (`EFree.lean`) |
| Section 2: `(k, t, S)`-flail, `1/3`-saturation, clique substitution (L254–285) | `IsFlail`, `IsOneThirdSaturating`, `cliqueSubstitution` (`Defs.lean`) |
| Lemma 3.1 (`Lemma: Flail claw Lemma`, L307) | `lemma_3_1_flail_claw` (`FlailLemmas.lean`) |
| Lemma 3.2 (`Lemma: Flail claw,butterfly Lemma`, L338) | `lemma_3_2_flail_claw_butterfly` (`FlailLemmas.lean`) |
| Section 3 Claims 1–4 (L545–719) | `claim_1_cop_on_u0`, `claim_2_one_third_saturating`, `claim_3_no_adj_last_two`, `claim_4_capture_of_neighbor` (`PathClawButterfly.lean`) |
| Lemma 4.1 (`Lemma: Clique-Sub Neighbourhood`, L763) | `lemma_4_1_cliqueSub_neighborhood`, `lemma_4_1_cliqueSub_neighborhood_card` (`CliqueSub.lean`) |
| Lemma 4.2 (`Lemma: Clique-Sub C_4,C_5 free`, L783) | `lemma_4_2_cliqueSub_c4_free`, `lemma_4_2_cliqueSub_c5_free`, `lemma_4_2_cliqueSub_c4_c5_free` (`CliqueSub.lean`) |
| Lemma 4.3 (`Lemma: Clique-Sub induced paths`, L815) | `lemma_4_3_cliqueSub_induced_paths`, `lemma_4_3_cliqueSub_induced_paths_of_forall` (`CliqueSub.lean`) |
| Lemma 4.4 (`Lemma: Clique-Sub cop num`, L843; Joret–Kamiński–Theis Lemma 2.2) | `lemma_4_4_cliqueSub_copNumber`, `lemma_4_4_cliqueSub_copNumber_of_connected` (`CliqueSub.lean`) |
| Lemma 5.1 (`Lemma: E-free flail`, L882) | `lemma_5_1_flail_e_free` (`FlailLemmas.lean`) |
| Conjecture 6.1 (`Conj: linear lower in path length`, L1061) | `LinearLowerInPathLengthConjecture` (`Defs.lean`) |
| Conjecture 6.2 (`Conj: P_k,claw`, L1076) | `PathClawLowerBoundConjecture` (`Defs.lean`) |
| Problem 6.3 (`Prob: P_k`, L1086) | `PathFreeLowerBoundProblem` (`Defs.lean`) |
