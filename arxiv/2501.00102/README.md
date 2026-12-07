# Abundancy of $z$-Šoltés' Digraphs (`arXiv:2501.00102v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stijn Cambie, *"Abundancy of $z$-\v Solt\'es' digraphs"*,
`arXiv:2501.00102v1` (`SD.tex`, submitted 2024-12-30).

## Scope

All formalized definitions, propositions, claims, theorems, corollaries, examples, and appendix
results are proved in `namespace Papers.arxiv_2501_00102` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and
zero unproved conjecture or preprint hypotheses.

Every compiled mathematical statement and construction in `SD.tex` (Sections 1–2 and Appendices
A–C, including Figure 1's torus depiction of $D(85, \{4\})$) is formalized on canonical
`Digraph V`, `SimpleGraph V`, and `ZMod n` carriers. The brief prose remark in Section 1 (lines 161
and 164) referencing external code files in `[C24]` for an auxiliary order-$960$ $2$-regular
bipartite census example is non-theorem background prose; the paper's own asymmetric order-$3306$
construction (Section 1, lines 162–164, and Appendix C, lines 373–390) is analyzed and repaired in
full (see `## Formalization Notes`).

## Module Map

- [`Papers/arxiv_2501_00102.lean`](Papers/arxiv_2501_00102/): top-level umbrella module exporting
  all paper modules.
- [`Defs.lean`](Papers/arxiv_2501_00102/Defs.lean): directed transmissions (`outTransmission`, `inTransmission`), total
  distance (`totalDist`), vertex deletion (`deleteVert`), exact integer detour decomposition
  (`totalDist_sub_totalDist_deleteVert`), `IsZSoltesDigraph`, `IsSoltesDigraph`,
  `IsNegativeSoltesDigraph`, circulant digraphs `circulantDigraph n S` on `ZMod n` (Definition 4),
  vertex-transitivity, strong connectivity, and Example 3 (`circulant11IsoCycleGraph`,
  `isSoltesDigraph_circulant_11_1`, `isOriented_circulant_85_4`, `isSoltesDigraph_circulant_85_4`,
  `dist_circulant_85_4_one_neg_one`, `dist_deleteVert_circulant_85_4_one_neg_one`).
- [`DiameterTwo.lean`](Papers/arxiv_2501_00102/DiameterTwo.lean): Proposition 5 (`diam_le_two_of_card_le_minDegree_sum`,
  `diam_eq_two_iff_of_card_le_minDegree_sum`, `diam_deleteVert_le_two_of_card_le_minDegree_sum`,
  `totalDist_deleteVert_lt_of_card_le_minDegree_sum`, and boundary counterexample
  `top_loopless_fin4_minDegree_counterexample`), Appendix A Proposition 9
  (`exists_not_isStronglyConnected_or_totalDist_deleteVert_lt`,
  `three_le_diam_of_isNegativeSoltesDigraph`, `three_le_diam_of_isSoltesDigraph`), and Proposition 6
  (`totalDist_sub_deleteVert_circulant_lt_zero`, `isNegativeSoltesDigraph_circulant_of_sq_le`,
  `infinite_orders_neg_isZSoltesDigraph_circulant`).
- [`BaseAndFull.lean`](Papers/arxiv_2501_00102/BaseAndFull.lean): gapped base jump sets `circulantBaseSet m ℓ` and
  `circulantMinSet m ℓ`, exact distances `dist_circulant_Icc`, Equation (1)
  (`outTransmission_circulant_Icc`), and gapped out-transmission shift
  (`outTransmission_circulantBaseSet`).
- [`CirculantFormula.lean`](Papers/arxiv_2501_00102/CirculantFormula.lean): vertex-deleted circulant distances
  (`dist_deleteVert_circulant_Icc`), Equation (2) (`sum_detours_circulant_Icc`,
  `rat_totalDist_deleteVert_sub_circulant_Icc`), gapped detour and Wiener shifts
  (`sum_detours_circulantBaseSet`, `totalDist_sub_deleteVert_circulantBaseSet`), and concrete
  order-$3306$ shift benchmark (`gapped_shift_counterexample_3306`).
- [`CirculantSandwich.lean`](Papers/arxiv_2501_00102/CirculantSandwich.lean): Appendix B exact evaluations at $a = 6m - 1$,
  $r \in \{0, m\}$ (`sum_detours_appB_top`, `two_mul_totalDist_sub_deleteVert_appB_top`,
  `sum_detours_appB_bot`, `two_mul_totalDist_sub_deleteVert_appB_bot`), row-step bounds
  (`totalDist_sub_deleteVert_appB_step`), and Claim 7 (`exists_circulant_Icc_near_z`).
- [`MainTheorem.lean`](Papers/arxiv_2501_00102/MainTheorem.lean): Claim 8 (`exists_circulant_gap_even_near_z`), safe odd
  jump deletions (`circulantSafeOddPool`, `totalDist_sub_deleteVert_circulant_sdiff_odd`), Theorem 1
  (`exists_circulant_zSoltes_of_large_m`, `exists_zSoltesDigraph`, `infinite_zSoltesDigraphs`,
  `infinite_orders_isZSoltesDigraph`), and Corollary 2 (`infinite_soltesDigraphs`,
  `infinite_orders_isSoltesDigraph`).
- [`Circulant3306Base.lean`](Papers/arxiv_2501_00102/Circulant3306Base.lean): Appendix C base circulants $D(3306, S_1)$,
  $D(3306, S_2)$, $D(3306, S_3)$ (`isSoltesDigraph_circulantS₁`, `isSoltesDigraph_circulantS₂`,
  `isSoltesDigraph_circulantS₃`) and sandwich distance preservation.
- [`Circulant3306Sandwich.lean`](Papers/arxiv_2501_00102/Circulant3306Sandwich.lean): universal Wiener difference formula
  (`totalDist_sub_deleteVert_sandwich3306`, `isSoltesDigraph_of_sandwich3306_extra`) and
  automorphism rigidity (`iso_eq_add_const_of_sandwich3306`) across the order-$3306$ circulant
  sandwich.
- [`AsymmetricExample.lean`](Papers/arxiv_2501_00102/AsymmetricExample.lean): counterexamples showing neither literal
  interpretation of the printed Appendix C formula (`printedAppCDigraph`,
  `printedAppCDigraphNoNegOne`) is a Šoltés' digraph (`not_isSoltesDigraph_printedAppCDigraph`,
  `not_isSoltesDigraph_printedAppCDigraphNoNegOne`).
- [`RepairedAsymmetric3306.lean`](Papers/arxiv_2501_00102/RepairedAsymmetric3306.lean): sandwich degree-balance obstruction
  (`no_inRegular13_nonOutRegular_soltes_in_sandwich3306`) and two repaired order-$3306$ oriented
  Šoltés' digraphs with trivial automorphism group (`repairedS123Digraph` and
  `repairedNonRegular3306Digraph`).
- `## Formalization Notes`: mathematical notes and compiling counterexamples for the three minor
  source discrepancies in `arXiv:2501.00102v1`.

## Formalization Notes

Source examined: Stijn Cambie, *"Abundancy of $z$-\v Solt\'es' digraphs"*, `arXiv:2501.00102v1`
(`SD.tex`, submitted 2024-12-30).

---

### 1. Section 2, Proposition 5 (`SD.tex`, lines 194–197): Exact Diameter `2` vs. Diameter `≤ 2` on Complete Digraphs

- **Compiled statement (`arXiv:2501.00102v1`, `SD.tex`, lines 194–197)**:
  > Let $D$ be a digraph for which $\delta^-(D) + \delta^+(D) \ge n \ge 4$. Then both $D$ and $D \setminus v$ have diameter $2$ and consequently $W(D) - W(D \setminus v) > 0$.
- **Observation**:
  For every loopless digraph $D$ of order $n \ge 4$ satisfying $\delta^-(D) + \delta^+(D) \ge n$, every pair of distinct non-adjacent vertices has at least two common intermediate paths of length $2$, so $\mathrm{diam}(D) \le 2$, $\mathrm{diam}(D \setminus v) \le 2$, $d_{D \setminus v}(u, w) = d_D(u, w)$ for all $u, w \ne v$, and $W(D) - W(D \setminus v) > 0$ hold without exception. However, when $D$ is the complete bidirected loopless digraph $K_n^*$ ($n \ge 4$), $\delta^-(K_n^*) + \delta^+(K_n^*) = 2(n - 1) \ge n$, whereas $\mathrm{diam}(K_n^*) = 1$ and $\mathrm{diam}(K_n^* \setminus v) = 1$ because no non-adjacent pair of distinct vertices exists.
- **Formalized counterexample and sharp characterization (`Papers/arxiv_2501_00102/DiameterTwo.lean`)**:
  - Counterexample on `Fin 4`: `Papers.arxiv_2501_00102.top_loopless_fin4_minDegree_counterexample` verifies on `(⊤ : Digraph (Fin 4)).loopless` that `(⊤ : Digraph (Fin 4)).loopless.IsLoopless`, `minInDegree + minOutDegree = 6 ≥ 4`, `diam = 1 ≠ 2`, and `(deleteVert _ 0).diam = 1 ≠ 2`.
  - Sharp statements: `Papers.arxiv_2501_00102.diam_le_two_of_card_le_minDegree_sum`, `Papers.arxiv_2501_00102.diam_eq_two_iff_of_card_le_minDegree_sum` ($\mathrm{diam}(D) = 2 \iff D \ne K_n^*$), `Papers.arxiv_2501_00102.diam_deleteVert_le_two_of_card_le_minDegree_sum`, `Papers.arxiv_2501_00102.diam_deleteVert_eq_two_iff_of_card_le_minDegree_sum`, and `Papers.arxiv_2501_00102.totalDist_deleteVert_lt_of_card_le_minDegree_sum` ($W(D \setminus v) < W(D)$ unconditionally).

---

### 2. Section 2, Proof of Claim 8 (`\label{clm:roughD2}`, `SD.tex`, lines 284–293): Intermediate Shift Counts for $D(n, [m - \ell] \cup \{m - 1, m\})$

- **Compiled proof step (`arXiv:2501.00102v1`, `SD.tex`, lines 286–292)**:
  Claim 8 itself holds as stated, and Theorem 1 and Corollary 2 are unaffected. Within the proof of Claim 8 for $D = D(n, [m - \ell] \cup \{m - 1, m\})$ at $n = (6m - 1)(m + 1) + 1 + r$:
  1. Lines 288–289 state that $d_D(v, i)$ increases by $1$ when $km - \ell < i < k(m - 1)$ for $k \ge 1$, concluding that Equation (1) ($\sigma^+(v)$) increases by $\binom{\ell}{2}$. For each $k \ge 1$, the strict integer interval $(km - \ell, km - k)$ is nonempty only for $1 \le k \le \ell - 2$ and contains $(\ell - 1 - k)$ integers, so the total increase in $\sigma^+(v)$ is $\sum_{k=1}^{\ell - 2} (\ell - 1 - k) = \binom{\ell - 1}{2}$ rather than $\binom{\ell}{2}$.
  2. Lines 286–287 state that Equation (2) (the sum of vertex-deletion detours across $v = n$) increases by $\ell - 2$, counting only pairs from $n - j'(m - 1)$ to $m - 1$ ($j' \in [\ell - 2]$). More generally, for every pair $(n - j'(m - 1), i'(m - 1))$ with $i' \ge 1$, $j' \ge 1$, and $i' + j' \le \ell - 1$, the unique shortest path in $D$ uses $(i' + j')$ steps of $+(m - 1)$ through $v = n$, so deleting $v = n$ increases its distance by $1$. The number of such pairs is $\sum_{i'=1}^{\ell - 2} (\ell - 1 - i') = \binom{\ell - 1}{2}$ rather than $\ell - 2$.
  Combining both terms, replacing $[m]$ by $[m - \ell] \cup \{m - 1, m\}$ increases $W(D) - W(D \setminus v)$ by $2\binom{\ell - 1}{2} - \binom{\ell - 1}{2} = \binom{\ell - 1}{2}$ rather than $2\binom{\ell}{2} - \ell = \ell(\ell - 2)$.
- **Formalized counterexample and exact formulas (`Papers/arxiv_2501_00102/BaseAndFull.lean`, `CirculantFormula.lean`, `MainTheorem.lean`)**:
  - Concrete witness at $(m, \ell, a, r) = (23, 8, 137, 17)$ ($n = 3306$, matching Appendix C's parameters): `Papers.arxiv_2501_00102.gapped_shift_counterexample_3306` proves that replacing $[1, 23]$ by $[1, 15] \cup \{22, 23\}$ increases $\sigma^+(0)$ by $\binom{7}{2} = 21 \ne \binom{8}{2} = 28$, increases the detour sum by $21 \ne 8 - 2 = 6$, and increases $W(D) - W(D \setminus 0)$ by $+21 \ne 48$.
  - Exact general formulas and Claim 8 proof: `Papers.arxiv_2501_00102.outTransmission_circulantBaseSet`, `Papers.arxiv_2501_00102.sum_detours_circulantBaseSet`, and `Papers.arxiv_2501_00102.totalDist_sub_deleteVert_circulantBaseSet` establish the exact $+\binom{\ell - 1}{2}$ shifts, and `Papers.arxiv_2501_00102.exists_circulant_gap_even_near_z` proves Claim 8 using the opposite parity of consecutive triangular numbers $\binom{\ell - 1}{2}$ and $\binom{\ell}{2}$ when $\ell - 1$ is odd.

---

### 3. Section 1 (lines 162–164) and Appendix C (`\label{sec:app3}`, `SD.tex`, lines 386–390): Printed Order-`3306` Asymmetric Digraph Formula

- **Compiled construction (`arXiv:2501.00102v1`, `SD.tex`, lines 162–164 and 386–390)**:
  Section 1 (lines 162–164) describes an order-$3306$ Šoltés' digraph with trivial automorphism group satisfying $\delta^+ = 12 < \Delta^+ = 14$ and $\delta^- = \Delta^- = 13$. Appendix C (lines 386–390) defines a digraph on $V = [3306]$ with directed edges
  $$\{(i, i + k) \mid k \in S_1,\; i \equiv 0 \pmod{3} \vee i \in \{7, 13, 19\}\} \cup \{(i, i + k) \mid k \in S_3,\; i \equiv 2 \pmod{3}\} \cup \{(i, i + k) \mid k \in S_2,\; i \equiv 1 \pmod{3} \wedge i \notin \{7, 13, 19\}\}.$$
- **Observation**:
  Neither interpretation of the printed edge formula yields a Šoltés' digraph:
  1. **With $(i, i - 1)$ arcs included per Definition 4** (`printedAppCDigraph`): every vertex has out-degree $13$, whereas switching $i \in \{7, 13, 19\}$ from $S_2$ ($+7$) to $S_1$ ($+9$) gives vertices $14, 20, 26$ in-degree $12$ and vertices $16, 22, 28$ in-degree $14$. For every digraph $D$ sandwiched between $D(3306, S_1 \cap S_2 \cap S_3)$ and $D(3306, S_1 \cup S_2 \cup S_3)$, one has $W(D) - W(D \setminus v) = 26 - d^+(v) - d^-(v)$, so $W(D) - W(D \setminus 14) = 1 \ne 0$ and $W(D) - W(D \setminus 16) = -1 \ne 0$. The same identity shows that within this sandwich, $d^-(v) = 13$ for all $v$ together with $W(D) = W(D \setminus v)$ forces $d^+(v) = 13$ for all $v$.
  2. **Without $(i, i - 1)$ arcs** (`printedAppCDigraphNoNegOne`): the literal union is strongly connected and $12$-out-regular ($d^+(v) = 12$ for all $v$), and satisfies $\sigma^+(0) + \sigma^-(0) \ge 475{,}058$ while the sum of vertex-deletion detours across $0$ is at most $273{,}568$, so $W(D) - W(D \setminus 0) > 0$.
- **Formalized counterexamples and repaired constructions (`Papers/arxiv_2501_00102/AsymmetricExample.lean`, `RepairedAsymmetric3306.lean`)**:
  - Counterexamples: `Papers.arxiv_2501_00102.printedAppCDigraph_totalDist_sub_14`, `Papers.arxiv_2501_00102.printedAppCDigraph_totalDist_sub_16`, `Papers.arxiv_2501_00102.not_isSoltesDigraph_printedAppCDigraph`, and `Papers.arxiv_2501_00102.not_isSoltesDigraph_printedAppCDigraphNoNegOne`, together with the degree-balance obstruction `Papers.arxiv_2501_00102.no_inRegular13_nonOutRegular_soltes_in_sandwich3306`.
  - Repaired constructions on `ZMod 3306` with trivial automorphism group (`Subsingleton (D.Iso D)`):
    1. `Papers.arxiv_2501_00102.repairedS123Digraph`: a pure $\{S_1, S_2, S_3\}$ vertex-dependent combination (`isOriented_repairedS123Digraph`, `isSoltesDigraph_repairedS123Digraph`, `outDegree_repairedS123Digraph`, `inDegree_repairedS123Digraph`, `subsingleton_iso_repairedS123Digraph`, `not_isVertexTransitive_repairedS123Digraph`);
    2. `Papers.arxiv_2501_00102.repairedNonRegular3306Digraph`: a non-regular sandwich Šoltés' digraph with $\delta^+ = 12 < \Delta^+ = 14$ and $\delta^- = 12 < \Delta^- = 14$ (`isOriented_repairedNonRegular3306Digraph`, `isSoltesDigraph_repairedNonRegular3306Digraph`, `minOutDegree_repairedNonRegular3306Digraph`, `maxOutDegree_repairedNonRegular3306Digraph`, `subsingleton_iso_repairedNonRegular3306Digraph`, `not_isVertexTransitive_repairedNonRegular3306Digraph`).

## Source & Attribution

- **Title**: *Abundancy of $z$-\v Solt\'es' digraphs*
- **Author(s)**: Stijn Cambie
- **Copyright**: Copyright © 2024 Stijn Cambie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00102 (`arXiv:2501.00102v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
