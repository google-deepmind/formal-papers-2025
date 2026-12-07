# A Variant of Game of Sliding Coins

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ryohei Miyadera, Hikaru Manabe, and Unchon Lee, *"A Variant of Game of Sliding Coins"* (`arXiv:2504.18606v1`, 2025-04-25).

## Formalization Notes

The notes below record two minor statement discrepancies encountered while formalizing Ryohei Miyadera, Hikaru Manabe, and Unchon Lee, *"A Variant of Game of Sliding Coins"* (`arXiv:2504.18606v1`, `variantofslide.tex`), together with their machine-checked counterexamples and sharp amended formulations. Neither discrepancy affects the main Sprague–Grundy characterization (Section 3, Theorem 2).

---

### 1. Upper Bound in the $a = 4t + 1$ Branch of $G_{6m+2,2}$ (Lemma 1(i))

- **Source location**: Section 3, Lemma 1(i) (`arXiv:2504.18606v1`, `variantofslide.tex`, lines 259–261).
- **Note**: For $n = 6m + 2$ with $m \in \mathbb{Z}_{\ge 0}$, Lemma 1(i) writes the second residue branch of $G_{n,2}$ as
  $$\{(4t + 1, 6m + 2t + 3) : t \in \mathbb{Z}_{\ge 0} \text{ and } 6t \le 6m + 2\}.$$
  By Definition 3.1(ii), membership of $(a, n + \lfloor (a + 1)/2 \rfloor)$ in $G_{n,2}$ requires $a + \lfloor (a + 1)/2 \rfloor + 1 \le n$. Substituting $a = 4t + 1$ and $n = 6m + 2$ gives
  $$(4t + 1) + (2t + 1) + 1 = 6t + 3 \le 6m + 2 \iff 6t \le 6m - 1.$$
  At the boundary value $t = m$ (for any $m \in \mathbb{Z}_{\ge 0}$, where $n = 6m + 2 \ge 2$), the inequality $6t \le 6m + 2$ holds, yet $(4m + 1, 8m + 3)$ violates $a + \lfloor (a + 1)/2 \rfloor + 1 \le n$ and belongs to $G_{6m+2,1}$ rather than $G_{6m+2,2}$ (for example, at $m = 0$, $n = 2$ and $(1, 3) \in G_{2,1} \setminus G_{2,2}$).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2504_18606.erratum_lemma1_i_set2_counterexample` (`Papers/arxiv_2504_18606/GrundySets.lean`).
  - Repaired decomposition: `Papers.arxiv_2504_18606.slidingCoinGrundySet2_six_mul_add_two` (`Papers/arxiv_2504_18606/GrundySets.lean`), replacing the second-branch bound by $(6 : \mathbb{Z}) \cdot t \le 6m - 1$.

---

### 2. Target Set $G_{n',2} \cup G_{n',3}$ vs. $G_{n',1} \cup G_{n',2} \cup G_{n',3}$ in Lemma 4

- **Source location**: Section 3, Lemma 4 vs. Case 2.2 of its proof (`arXiv:2504.18606v1`, `variantofslide.tex`, lines 391–394 and 470–491).
- **Note**: Lemma 4 states that from any position in $G_{n,2}$ (for $0 < n' < n$) one can move to a position in $G_{n',2} \cup G_{n',3}$. In Case 2.2 of the accompanying proof ($a + \lfloor (a + 1)/2 \rfloor + 1 > n'$ and $n' \equiv 2 \pmod{3}$, lines 470–491), however, the proof itself constructs a move to $(a, a + 4m + 2) \in G_{6m+2,1}$ or $(a, a + 4m + 4) \in G_{6m+5,1}$, which lies in $G_{n',1}$ rather than $G_{n',2} \cup G_{n',3}$. On the two-coin board $\{1, 5\}$ (coordinate $(2, 6) \in G_{5,2}$) with $n = 5$ and $n' = 2$, we have $G_{2,2} \cup G_{2,3} = \{(0, 2)\}$, and no legal move from $\{1, 5\}$ reaches $\{1\}$ (coordinate $(0, 2)$); instead, sliding the right coin from square $5$ to square $3$ reaches $\{1, 3\}$ with coordinate $(2, 4) \in G_{2,1}$. For Theorem 2, reaching the full level set $G_{n'} = G_{n',1} \cup G_{n',2} \cup G_{n',3}$ is the exact property needed.
- **Counterexample and formalization**:
  - Counterexample (in both coordinates and physical two-coin boards): `Papers.arxiv_2504_18606.erratum_fromto2_counterexample` (`Papers/arxiv_2504_18606/GrundyTheorem.lean`).
  - Refined subcase theorem into $G_{n',2} \cup G_{n',3}$ when $n' \not\equiv 2 \pmod{3}$ or $p.1 + \lfloor (p.1 + 1)/2 \rfloor + 1 \le n'$: `Papers.arxiv_2504_18606.exists_adj_mem_set2_union_set3_of_mem_set2` (`Papers/arxiv_2504_18606/GrundyTheorem.lean`).
  - General option-attainment theorem into $G_{n'} = G_{n',1} \cup G_{n',2} \cup G_{n',3}$ for all $0 < n' < n$: `Papers.arxiv_2504_18606.exists_adj_mem_slidingCoinGrundySet_of_mem_set2` (`Papers/arxiv_2504_18606/GrundyTheorem.lean`).

---

### Additional Clarification Notes

- **Standing domain $\mathbb{N} = \{1, 2, \dots\}$ in Lemma 2(i) (Section 3)**: Line 89 defines $\mathbb{Z}_{\ge 0} = \{0, 1, 2, \dots\}$ and $\mathbb{N} = \{1, 2, \dots\}$, and Definition 3.1 defines $G_{n,1}, G_{n,2}, G_{n,3}$ for $n \in \mathbb{N}$. For $n = 6m \in \mathbb{N}$, this standing convention gives $1 \le m$, made explicit in `Papers.arxiv_2504_18606.mem_slidingCoinGrundySet3_six_mul`.
- **Completion of Case 2.2 of Lemma 5 and Lemma 6 (Section 3)**: In `arXiv:2504.18606v1`, Case 2.2 of the proof of Lemma 5 (line 550) and the remaining subcases of Lemma 6 (lines 568–574) are left terse or omitted; complete constructive proofs are given in `Papers.arxiv_2504_18606.exists_adj_mem_slidingCoinGrundySet_of_mem_set3` and `Papers.arxiv_2504_18606.not_adj_of_mem_slidingCoinGrundySet`.

## Source & Attribution

- **Title**: *A Variant of Game of Sliding Coins*
- **Authors**: Ryohei Miyadera, Hikaru Manabe, and Unchon Lee
- **Copyright**: Copyright © 2025 Ryohei Miyadera, Hikaru Manabe, Unchon Lee (retained under `CC BY 4.0`)
- **Source**: https://arxiv.org/abs/2504.18606v1 (`arXiv:2504.18606v1`, 2025-04-25)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability) of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2504_18606/`) and the umbrella file `Papers/arxiv_2504_18606.lean` contain an AI-generated Lean 4 formalization adapted from `arXiv:2504.18606v1`, translating all definitions, lemmas, and theorems into machine-checked Lean 4 code, supplying a complete constructive proof for Case 2.2 of Lemma 5, and recording two minor statement discrepancies with repaired statements in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

Every compiled definition, lemma, and theorem of `arXiv:2504.18606v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations, zero custom `axiom` declarations, and zero unproven conditional hypotheses.

## Mathematical Overview

1. **Single-strap sliding coins with pushing (`Definition 1.1`)**: Two coins occupy distinct squares of a semi-infinite linear strap indexed by $0, 1, 2, \dots$ (`Papers.arxiv_2504_18606.slidingCoinBoardSet` $= \{S : \mathrm{Finset}\ \mathbb{N} \mid \lvert S \rvert \le 2\}$). On a turn, a player either slides a single coin leftward without jumping over the other coin (`Papers.arxiv_2504_18606.slidingCoinBoardDigraph_not_adj_jump`), slides the right coin leftward while pushing the left coin so the two coins stop on adjacent squares $\{u', u' + 1\}$ (`Papers.arxiv_2504_18606.slidingCoinBoardDigraph_adj_swap_iff`), or pushes one or both coins off the left edge of the strap (`{v}`, `{0}`, or `∅`). Because every nonempty configuration can push all remaining coins off the board in one move, `∅` is the unique $\mathcal{P}$-position (`Papers.arxiv_2504_18606.slidingCoinBoardSet_isPPosition_iff_empty`) and every nonempty configuration is an $\mathcal{N}$-position (`Papers.arxiv_2504_18606.slidingCoinBoardDigraph_isNPosition_of_nonempty`).
2. **Coordinate isomorphism and level-set decomposition (`Definition 3.1`, `Lemmas 1–2`)**: Encoding an off-board coin by `0` and board square `k` by `k + 1` yields a computable digraph isomorphism `Papers.arxiv_2504_18606.slidingCoinBoardValidIsoCoord` between valid left-strap boards and `Papers.arxiv_2504_18606.slidingCoinValidSet` $= \{p \in \mathbb{N} \times \mathbb{N} \mid p = (0, 0) \lor p.1 < p.2\}$. For each positive integer $n \ge 1$, the ordered pairs $\{p \in \mathbb{N} \times \mathbb{N} \mid p.1 < p.2\}$ are partitioned into pairwise disjoint level sets $G_n = G_{n,1} \cup G_{n,2} \cup G_{n,3}$ (`Papers.arxiv_2504_18606.slidingCoinGrundySet_pairwise_disjoint`, `Papers.arxiv_2504_18606.iUnion_slidingCoinGrundySet`), inverted explicitly by the computable closed-form function `Papers.arxiv_2504_18606.slidingCoinGrundyValue`.
3. **Sprague–Grundy theorem and four-coin two-direction game (`Lemmas 3–6`, `Theorem 2`, `Definition 1.2`)**: Establishing option attainment from $G_{n,1}$, $G_{n,2}$, and $G_{n,3}$ to $G_{n'}$ for all $0 < n' < n$ together with internal stability of $G_{n'}$ identifies the Sprague–Grundy number of every board position with `Papers.arxiv_2504_18606.slidingCoinGrundyValue` (`Papers.arxiv_2504_18606.slidingCoinCoordDigraph_grundy_eq`, `Papers.arxiv_2504_18606.slidingCoinCoordDigraph_grundy_levelSet`, `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_grundy_eq_value`). Taking the disjunctive sum (`Digraph.cartSum`) of a left-directed strap on `Finset ℕ` and a right-directed strap on nonpositive squares `Finset ℤ` produces the non-trivial four-coin game `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph`, whose Grundy value is the bitwise XOR of the two single-strap Grundy values (`Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_grundy_eq_value`) and whose $\mathcal{P}$-positions are characterized by equality of those Grundy values (`Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_isPPosition_iff_value`), witnessed both on mirror pairs (`Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_nonvacuity_witness`) and on asymmetric four-coin configurations (`Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_asymmetric_fourCoin_witness`).

## Module Structure

| Source section / item (`arXiv:2504.18606v1`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 1, Definition 1.1 (Figs. 1–6) | `BoardAndMoves.lean` | `Papers.arxiv_2504_18606.slidingCoinBoardSet`, `Papers.arxiv_2504_18606.slidingCoinBoardDigraph`, `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_not_adj_jump`, `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_adj_swap_iff`, `Papers.arxiv_2504_18606.slidingCoinValidSet`, `Papers.arxiv_2504_18606.slidingCoinCoordDigraph`, `Papers.arxiv_2504_18606.slidingCoinBoardValidIsoCoord` |
| Section 1, Definition 1.2 (Fig. 7) | `BoardAndMoves.lean` | `Papers.arxiv_2504_18606.rightSlidingCoinBoardSet`, `Papers.arxiv_2504_18606.rightSlidingCoinBoardDigraph`, `Papers.arxiv_2504_18606.rightSlidingCoinBoardValidIsoLeft`, `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph`, `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_nonvacuity_witness` |
| Section 2, Definitions 2.1–2.5 & Theorem 1 | `BoardAndMoves.lean` & `PaperLib.Combinatorics.ImpartialGame` | `Papers.arxiv_2504_18606.nat_xor_eq_sum_mod_two_pow`, `Papers.arxiv_2504_18606.Induce.grundy_eq`, `Digraph.IsPPosition`, `Digraph.IsNPosition`, `Digraph.cartSum`, `Finset.mex`, `Nat.mex`, `Digraph.grundy`, `Digraph.grundy_eq_zero_iff_isPPosition`, `Digraph.grundy_cartSum` |
| Section 3, Definition 3.1 | `GrundySets.lean` | `Papers.arxiv_2504_18606.slidingCoinGrundySet1`, `Papers.arxiv_2504_18606.slidingCoinGrundySet2`, `Papers.arxiv_2504_18606.slidingCoinGrundySet3`, `Papers.arxiv_2504_18606.slidingCoinGrundySet`, `Papers.arxiv_2504_18606.slidingCoinGrundyValue`, `Papers.arxiv_2504_18606.slidingCoinGrundySet_pairwise_disjoint`, `Papers.arxiv_2504_18606.iUnion_slidingCoinGrundySet` |
| Section 3, Lemma 1 & Lemma 2 | `GrundySets.lean` | `Papers.arxiv_2504_18606.slidingCoinGrundySet1_six_mul_add_two` .. `Papers.arxiv_2504_18606.slidingCoinGrundySet3_six_mul_add_four`, `Papers.arxiv_2504_18606.erratum_lemma1_i_set2_counterexample`, `Papers.arxiv_2504_18606.mem_slidingCoinGrundySet3_six_mul` .. `Papers.arxiv_2504_18606.mem_slidingCoinGrundySet3_six_mul_add_four` |
| Section 3, Lemmas 3–6 | `GrundyTheorem.lean` | `Papers.arxiv_2504_18606.exists_adj_mem_slidingCoinGrundySet3_of_mem_set1`, `Papers.arxiv_2504_18606.exists_adj_mem_slidingCoinGrundySet1_of_mem_set1`, `Papers.arxiv_2504_18606.erratum_fromto2_counterexample`, `Papers.arxiv_2504_18606.exists_adj_mem_set2_union_set3_of_mem_set2`, `Papers.arxiv_2504_18606.exists_adj_mem_slidingCoinGrundySet_of_mem_set2`, `Papers.arxiv_2504_18606.exists_adj_mem_slidingCoinGrundySet_of_mem_set3`, `Papers.arxiv_2504_18606.not_adj_of_mem_set1_of_mem_set2`, `Papers.arxiv_2504_18606.not_adj_of_mem_slidingCoinGrundySet` |
| Section 3, Theorem 2 & four-coin strategy | `GrundyTheorem.lean` | `Papers.arxiv_2504_18606.slidingCoinCoordDigraph_grundy_eq`, `Papers.arxiv_2504_18606.slidingCoinCoordDigraph_grundy_levelSet`, `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_grundy_eq_value`, `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_grundy_pair`, `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_grundy_eq_value`, `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_isPPosition_iff_value`, `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_asymmetric_fourCoin_witness` |
