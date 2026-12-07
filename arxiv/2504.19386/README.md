# Hardness of Finding Kings and Strong Kings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled source of Ziad Ismaili Alaoui and Nikhil S. Mande, *Hardness of Finding Kings and Strong Kings*, `arXiv:2504.19386v1` (the source archive). Both discrepancies occur in intermediate proof steps in Section 4.2; all theorem and lemma statements in the paper hold as stated.

---

### 1. Unnormalized Weight Assignment in the Proof of Theorem 4.6

- **Source location**: `Sections/lower_bounds.tex`, lines 190–198.
- **Note**: For odd $n$, the proof defines $\mu$ on $n$-vertex tournaments by $\mu(U_n) = 1/2$ and $\mu(U_n^{i,j}) = 1/\binom{n}{2}$ for single-edge reversals $U_n^{i,j}$. Summing over the $\binom{n}{2}$ unordered pairs $\{i, j\}$ ($n \ge 3$) gives total mass
  $$\frac{1}{2} + \binom{n}{2} \cdot \frac{1}{\binom{n}{2}} = \frac{3}{2} \neq 1$$
  (and $5/2$ if summed over ordered pairs $i \neq j$), so $\mu$ is not normalized as a probability distribution. Moreover, if one instead rescaled each $U_n^{i,j}$ to $\frac{1}{2\binom{n}{2}}$ while retaining $\mu(U_n) = 1/2$ so that the weights sum to $1$, then the leaf error bound becomes
  $$\frac{1}{2\binom{n}{2}}\left(\frac{n^2 - 1}{4} - c n(n - 1)\right) = \frac{n + 1}{4n} - c,$$
  which is at most $\frac{5}{16} < \frac{1}{3}$ for every odd $n \ge 5$ (and equals $1/4 < 1/3$ for a depth-$1$ deterministic decision tree on $U_5$).
- **Resolution & Lean verification**: Because every vertex of $U_n$ is already a strong king, assigning weight $0$ to $U_n$ and uniform mass $\mu(U_n^{i,j}) = \frac{1}{\binom{n}{2}}$ to each of the $\binom{n}{2}$ single-edge reversals $U_n^{i,j}$ (`strongKingHardDist` in `Papers/arxiv_2504_19386/StrongKingLowerBound.lean`) defines a valid probability distribution (`isProbVec_strongKingHardDist`) and yields distributional error at least
  $$\frac{1}{\binom{n}{2}}\left(\frac{n^2 - 1}{4} - d\right) = \frac{n + 1}{2n} - \frac{2d}{n(n - 1)} > \frac{1}{3}$$
  for every deterministic decision tree of depth $d < \frac{n(n - 1)}{12}$ (`one_third_lt_distError_strongKingHardDist`). The unnormalized sum $3/2 \ne 1$ and the $n = 5$ depth-$1$ rescaled counterexample are formalized in `errata_theorem46_weight_sum_ne_one` and `errata_theorem46_rescaled_dtree_error` (`Papers/arxiv_2504_19386/StrongKingLowerBound.lean`).

---

### 2. Two-Step Path Direction Slips in the Proof of Lemma 4.5

- **Source location**: `Sections/lower_bounds.tex`, lines 140 and 146.
- **Note**: While the lemma statement $|D(v)| = (n^2 - 1)/4$ is true for all odd $n \ge 1$ and all $v \in [n]_0$, two case-analysis bullets for $v = 0$ invert the orientation of the affected two-step path:
  1. **Line 140 (odd $j \in [n]_0 \setminus \{0\}$)**: The text states that flipping $(0, j)$ creates a new length-$2$ path $(n - 1) \to j \to 0$ and increases $\delta(n - 1, 0)$ by $1$ while leaving $\delta(0, n - 1)$ unchanged. Because $n$ is odd, $n - 1$ is even and $j < n - 1$ is odd, so $j + (n - 1)$ is odd; by Construction 3.3, the arc in $U_n$ is directed $j \to (n - 1)$ rather than $(n - 1) \to j$. Hence flipping $(0, j)$ to $(j, 0)$ leaves $\delta(n - 1, 0)$ unchanged and instead *decreases* $\delta(0, n - 1)$ by $1$ by removing the path $0 \to j \to (n - 1)$, which by Lemma 4.4 still gives $\delta'(0, n - 1) = \delta'(n - 1, 0)$ at the new in-neighbor $n - 1$ of $0$.
  2. **Line 146 (even $j > k > 0$)**: The text states that flipping $j \to k$ to $k \to j$ creates a new path $j \to k \to 0$ and increases $\delta(j, 0)$ (printed as ``increase by 0'' for ``increase by 1''). In fact, $j \to k \to 0$ was already present in $U_n$ and is *removed* by flipping $j \to k$, decreasing $\delta(j, 0)$ by $1$; meanwhile, the reversed arc $k \to j$ creates the new path $k \to j \to 0$, *increasing* $\delta(k, 0)$ by $1$ while leaving $\delta(0, k)$ unchanged, so $\delta'(k, 0) = \delta'(0, k)$ at the in-neighbor $k$ of $0$.
- **Resolution & Lean verification**: Both corrected path-count transitions are incorporated into the proof of `lemma_size_of_dv` and verified directly on $U_5$ in `errata_lemma45_direction_slips` (`Papers/arxiv_2504_19386/StrongKingLowerBound.lean`).

## Source & Attribution

- **Title**: *Hardness of Finding Kings and Strong Kings*
- **Author(s)**: Ziad Ismaili Alaoui, Nikhil S. Mande
- **Copyright**: Copyright © 2025 Ziad Ismaili Alaoui, Nikhil S. Mande (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19386 (`arXiv:2504.19386v1`); arXiv cs.CC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a complete Lean 4 formalization of *Hardness of Finding Kings and Strong Kings* by Ziad Ismaili Alaoui and Nikhil S. Mande (`arXiv:2504.19386v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, constructions, lemmas, theorems, and corollaries in the compiled paper are formalized inside `namespace Papers.arxiv_2504_19386`:

1. **King existence in general $n$-vertex directed graphs (`Theorem 1.1`, `Theorem 4.2`, `Corollary 4.3`)**: both the bounded-error randomized query complexity $\mathrm{R}(\mathrm{EXIST\text{-}KING}_n)$ and the deterministic query complexity $\mathrm{D}(\mathrm{EXIST\text{-}KING}_n)$ are $\Theta(n^2)$ (with explicit finite-$n$ lower bound $\ge n^2/64$ for all $n \ge 2$ and exact value $0$ at $n = 1$).
2. **Finding a strong king in $n$-vertex tournaments (`Theorem 1.2`, `Theorem 4.6`, `Corollary 4.7`)**: both the bounded-error randomized query complexity $\mathrm{R}(\mathrm{STRONG\text{-}KING}_n)$ and the deterministic query complexity $\mathrm{D}(\mathrm{STRONG\text{-}KING}_n)$ are $\Theta(n^2)$ (with explicit finite-$n$ lower bound $\ge n^2/48$ for all $n \ge 2$ and exact value $0$ at $n = 1$).

Two local proof-step discrepancies in Section 4.2 of `arXiv:2504.19386v1` (an unnormalized weight assignment in Theorem 4.6 and two path-direction slips in the case analysis of Lemma 4.5) are resolved in the formalization and verified by Lean counterexamples documented in `## Formalization Notes`.

---

## Module Structure & Source Correspondence

| Module | Paper Section | Key Formalized Items |
|:--- |:--- |:--- |
| [`Papers/arxiv_2504_19386.lean`](Papers/arxiv_2504_19386/) | Umbrella export | Re-exports all paper modules under `Papers.arxiv_2504_19386` |
| [`Preliminaries.lean`](Papers/arxiv_2504_19386/Preliminaries.lean) | Section 2 | Cyclic shifts $\sigma_i$ (`cyclicShiftPerm`), relabelled digraphs $\sigma(G, i)$ (`relabelShift`), balanced tournaments (`IsBalancedTournament`), dominating pairs (`IsDominatingPair`), Maurer's unique-king theorem (`lemma_source_unique_king`), Ho–Chang maximum-outdegree strong-king theorem (`lemma_strong_king_max_degree`), binary encodings (`digraphOfBits`, `tournamentOfBits`), tasks $\mathrm{KING}_n, K_n, \mathrm{EXIST\text{-}KING}_n, \mathrm{STRONG\text{-}KING}_n$, query complexities, and Yao's Minimax Principle (`lemma_yao_minimax`) |
| [`Constructions.lean`](Papers/arxiv_2504_19386/Constructions.lean) | Section 3 | Recursive balanced tournament $\Delta_n$ (`deltaTournament`, `lemma_triangle_balanced`), rotational balanced tournament $U_n$ (`universalTournament`, `lemma_universal_balanced`), and cyclic-shift automorphisms $\sigma(U_n, i) = U_n$ (`lemma_universal_symmetry`, `universalShiftAut`) |
| [`KingLowerBound.lean`](Papers/arxiv_2504_19386/KingLowerBound.lean) | Sections 1 & 4.1 | Dominating pairs of $\Delta_n$ (`lemma_triangle_domipairs`), adversary digraphs $C$ and $C_{i,j}$ (`kingConstructC`, `kingConstructCAdd`), hard distribution $\mu$ (`kingHardDist`), general-$n$ padding simulation (`randExistKingComplexity_mono`), `theorem_randomised_king_existence`, and `corollary_deterministic_king_existence` |
| [`StrongKingLowerBound.lean`](Papers/arxiv_2504_19386/StrongKingLowerBound.lean) | Sections 1 & 4.2 | Two-step path imbalance $\delta(i, j) - \delta(j, i) = 1$ in $U_n$ (`lemma_difference_one`), single-edge reversals (`flipEdge`), sensitive edge count $|D(v)| = (n^2 - 1)/4$ (`lemma_size_of_dv`), hard distribution (`strongKingHardDist`), even-$n$ universal-sink reduction (`randStrongKingComplexity_le_succ`), `theorem_randomised_strong_king`, `corollary_deterministic_strong_king`, and formalization notes counterexamples |

Reusable mathematical foundations developed alongside this formalization are exported in `PaperLib.Combinatorics.Digraph.StrongKing` (two-step walk counts, strong kings, Ho–Chang theorem, and Maurer's unique-king theorem) and `PaperLib.Computability.QueryComplexity.RelationalYao` (deterministic, randomized, and distributional query complexity for general relations, Yao's minimax equivalence, and coordinate-simulation transfers).

---

## Key Formalized Statements

Inside `namespace Papers.arxiv_2504_19386`:

- **Section 2 (`Preliminaries.lean`)**:
  - `lemma_source_unique_king`: `(∃! k : V, T.IsKing k) ↔ ∃ k : V, T.IsKing k ∧ (∀ u : V, u ≠ k → T.Adj k u) ∧ (∀ u : V, T.IsKing u → u = k)` for any finite tournament `T`.
  - `lemma_strong_king_max_degree`: `(∀ w : V, T.outDegree w ≤ T.outDegree u) → T.IsStrongKing u` for any finite tournament `T`.
  - `lemma_yao_minimax`: `k ≤ randQueryComplexityWithError ε R ↔ ∃ μ, QueryComplexity.IsProbVec μ ∧ k ≤ distQueryComplexity ε μ R`.
- **Section 3 (`Constructions.lean`)**:
  - `lemma_triangle_balanced`: `Odd n → IsBalancedTournament (deltaTournament n)`.
  - `lemma_universal_balanced`: `Odd n → IsBalancedTournament (universalTournament n)`.
  - `lemma_universal_symmetry`: `Odd n → relabelShift (universalTournament n) i = universalTournament n`.
- **Section 4.1 (`KingLowerBound.lean`)**:
  - `lemma_triangle_domipairs`: `Odd n → 3 < n → i < j → (IsDominatingPair (deltaTournament n) i j ↔ j.1 = n - 1)`.
  - `existKing_quadratic_lower_bound`: `2 ≤ n → (1 / 64 : ℝ) * (n : ℝ) ^ 2 ≤ (randExistKingComplexity n : ℝ)`.
  - `theorem_randomised_king_existence`: `(fun n : ℕ ↦ (randExistKingComplexity n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)`.
  - `corollary_deterministic_king_existence`: `(fun n : ℕ ↦ (detExistKingComplexity n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)`.
- **Section 4.2 (`StrongKingLowerBound.lean`)**:
  - `lemma_difference_one`: `Odd n → (universalTournament n).Adj j i → (universalTournament n).twoStepCount i j = (universalTournament n).twoStepCount j i + 1`.
  - `lemma_size_of_dv`: `Odd n → (sensitiveEdges n v).card = (n ^ 2 - 1) / 4`.
  - `strongKing_quadratic_lower_bound`: `2 ≤ n → (1 / 48 : ℝ) * (n : ℝ) ^ 2 ≤ (randStrongKingComplexity n : ℝ)`.
  - `theorem_randomised_strong_king`: `(fun n : ℕ ↦ (randStrongKingComplexity n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)`.
  - `corollary_deterministic_strong_king`: `(fun n : ℕ ↦ (detStrongKingComplexity n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)`.
