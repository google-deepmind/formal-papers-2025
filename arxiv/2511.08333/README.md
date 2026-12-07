# Characteristic Polynomials of $\{\pm 1\}$-Matrices Modulo a Power of $2$ (`arXiv:2511.08333v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Characteristic polynomials of $\{\pm 1\}$-matrices modulo a power of $2$*
- **Author(s)**: Gary Greaves, Huu An Phan
- **Copyright**: Copyright © 2025 Gary Greaves, Huu An Phan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.08333 (`arXiv:2511.08333v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a Lean 4 formalization of Gary Greaves and Huu An Phan (`arXiv:2511.08333v1`, `paper.tex`), characterizing the residue-class sets $\mathcal{C}_e(\mathsf{M}_n)$ and characteristic-polynomial congruence classes $\det(xI - M) \bmod 2^e$ for $n \times n$ unit-diagonal $\{\pm 1\}$-matrices ($\mathsf{U}_n$), symmetric matrices ($\mathsf{S}_n$, confirming the Greaves–Yatsyna 2019 conjecture), and skew-symmetric matrices ($\mathsf{T}_n$, i.e., Seidel matrices of tournaments shifted by $I$).

All declarations live strictly in `namespace Papers.arxiv_2511_08333`, carry zero `sorry`s, and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All compiled definitions, propositions, lemmas, theorems, corollaries, examples, and remarks in `paper.tex` are formalized, using repaired hypotheses for five minor local statement discrepancies (each accompanied by a counterexample theorem and full downstream proofs; see [Formalization Notes](#formalization-notes)).

---

## Formalization Notes

### Statement Discrepancies and Repairs

1. **Lemma 2.1 (`lem:ptoe`, `paper.tex:223-234`, `arXiv:2511.08333v1`): missing hypothesis $n \ge 2$ for $k = n + 1$.**
   At $n = 1$, $\{1, \dots, n - 1\}$ is empty, so $\mathsf{p}_1(p)$ is unconstrained modulo $2^m$ and the Newton identity for $k = n + 1 = 2$ includes $\mathsf{c}_1(p) \mathsf{p}_1(p) = -\mathsf{p}_1(p)^2$. For $m = 3$, $n = 1$, and $p(x) = x^2 + 2x + 2 \in \mathbb{Z}[x]$, we have $m > n$ and $\mathsf{p}_2(p) = 0 \equiv 0 \pmod 8$, yet $\mathsf{c}_2(p) = 2$ is not divisible by $2^{3 - \nu_2(2!)} = 4$ (proved in `Papers.arxiv_2511_08333.lem_ptoe_counterexample_n_eq_one`, `Papers/arxiv-2511.08333/CoefficientLink.lean`).
   `Papers.arxiv_2511_08333.polyTopCoeff_congr_of_powerSum_zero` and `Papers.arxiv_2511_08333.monic_polyTopCoeff_congr_of_intPolyPowerSum_dvd` add the sharp hypothesis `2 ≤ n` (while `monic_polyTopCoeff_dvd_and_powerSum_congr` retains `1 ≤ n` for $k \le n$). Every downstream invocation in `paper.tex` satisfies $n \ge 2$ ($f + 1 \ge 4$ in `lem:cycle_unionLiftI`, $e + 1 \ge 4$ in `shift_graph_using_path`, $e \ge 4$ in `lem:Tt1ffp1`, and $e - 1 \ge 5$ in `lem:Tt2`). Note also that `paper.tex:252` writes $\mathsf{c}_1(p)\mathsf{c}_n(p)$ where Newton's relation gives $-\mathsf{c}_1(p)\mathsf{p}_n(p)$.

2. **Proposition 4.7(ii) (`pro:walk_of_even_path_graph`, `paper.tex:733-749`, `arXiv:2511.08333v1`): boundary $(c, k) = (n - 1, n + 1)$.**
   Part (i) (`paper.tex:736-739`) gives $\left[A(P_{2n})^{n+1}\mathbf{1}\right]_v + 1 = \left[A(P_{2n+2^m})^{n+1}\mathbf{1}\right]_w$ at $c = n - 1$, whereas part (ii) (`paper.tex:740-743`) states equality for $c \le n - 1$ and $k \le n + 1$, which fails at $(c, k) = (n - 1, n + 1)$ (for $n = 2, m = 1, c = 1, k = 3$, the walk counts are $5 \neq 6$, proved in `Papers.arxiv_2511_08333.walk_of_even_path_graph_ii_counterexample`, `Papers/arxiv-2511.08333/PathWalks.lean`).
   `Papers.arxiv_2511_08333.walk_of_even_path_graph_ii` adds the sharp exclusion `¬ (c = n - 1 ∧ k = n + 1)`; every application in Lemma 4.8 (`shift_graph_using_path`, `paper.tex:753-861`) satisfies $c \le n - 2$ when $k = n + 1$.

3. **Corollary 6.2 (`cor:powerSumSum`, `paper.tex:1188-1199`, `arXiv:2511.08333v1`): polynomial equality degree mismatch.**
   Line `paper.tex:1192` states $\mathrm{Walk}_{\Gamma, d}(x) = \mathrm{Walk}_{\Gamma_1, d}(x)\mathrm{Walk}_{\Gamma_2, d}(x)$ for $\Gamma = \Gamma_1 \oplus \Gamma_2$, but $\mathrm{Walk}_{\Gamma, d}$ has degree $d$ while the product has degree $2d$ (refuted at $d = 1, \Gamma_1 = \Gamma_2 = T_0$ in `Papers.arxiv_2511_08333.walkPoly_tournamentJoin_ne_mul_counterexample`, `Papers/arxiv-2511.08333/TournamentJoins.lean`).
   `Papers.arxiv_2511_08333.walkPoly_mul_divByMonic_eq_walkPoly_tournamentJoin` and `Papers.arxiv_2511_08333.polyTopCoeff_walkPoly_tournamentJoin` establish the exact quotient identity $(\mathrm{Walk}_{\Gamma_1, d} \cdot \mathrm{Walk}_{\Gamma_2, d}) /_{\mathrm{m}} x^d = \mathrm{Walk}_{\Gamma_1 \oplus \Gamma_2, d}$ (agreement on $\mathsf{c}_1, \dots, \mathsf{c}_d$), which suffices unchanged for power-sum additivity `intPolyPowerSum_walkPoly_tournamentJoin` for $1 \le k \le d$.

4. **Lemma 6.6 (`lem:pWalk`, `paper.tex:1334-1423`, `arXiv:2511.08333v1`): missing hypothesis $k \le d$.**
   Line `paper.tex:1337` states for $d \ge 3$ and *each* $k \in \mathbb{N}$ that $\mathsf{p}_k(\mathrm{Walk}_{T_t, d})$ has $\deg_t \le k - 3$ when $k \ge 4$ is even. For $k > d$, $\mathsf{c}_k(\mathrm{Walk}_{T_t, d}) = 0$, breaking the degree bound: at $d = 3, k = 4$, $\mathsf{p}_4(\mathrm{Walk}_{T_t, 3})$ takes values $2, 27, 72$ at $t = 0, 1, 2$ and matches no polynomial of degree $\le 1$ (`Papers.arxiv_2511_08333.pWalk_counterexample_k_gt_d`, `Papers/arxiv-2511.08333/AlmostTransitivePower.lean`).
   `Papers.arxiv_2511_08333.intPolyPowerSum_walkPoly_almostTransitive_poly` requires $1 \le k \le d$, covering every invocation in Proposition 6.8 (`pro:tournyP`). Note also that `paper.tex:1351` omits the minus sign in $-2k/(k-2)!$ present at `paper.tex:1342, 1392, 1501`.

5. **Proposition 6.7 (`pro:polySum`, `paper.tex:1436-1448`, `arXiv:2511.08333v1`): parameter typo and coefficient indexing.**
   Line `paper.tex:1438` writes `f, m ∈ ℕ` for `e, m ∈ ℕ`, and `paper.tex:1446` uses $\mathsf{c}_t(p)$, defined at `paper.tex:200` as the descending coefficient $[x^{\deg p - t}]p(x)$, under which the congruence fails at $e = 4, m = 2, a = (0, 0, 1), c_t = 2^t, p(x) = x$ (`2 ≢ 1 mod 4`, proved in `Papers.arxiv_2511_08333.pro_polySum_descending_counterexample`, `Papers/arxiv-2511.08333/LiftTournaments.lean`).
   `Papers.arxiv_2511_08333.ratModTwoPow_polySum` states the hypothesis with `e, m : ℕ` (`2 ≤ e`) and uses ascending coefficients `p.coeff t` matching Proposition 6.8.

### Minor Proof-Prose Notes (Statements Unaffected)

- **Theorem 5.4 (`thm:m2odd`, `paper.tex:990`)**: The proof writes $\Gamma_1$ twice in place of $\Gamma_2$ for $P_2 \cup (n - 2)P_1$.
- **Theorem 5.7 (`thm:m2even`, `paper.tex:1105`)**: The expression for $N_e$ writes $(e - f - 1)n_f$ in place of $n_f$ (matching Lemma 5.6 `lem:2em3belowEven` at `paper.tex:1033`).
- **Lemma 6.9 (`lem:Tt1ffp1`, `paper.tex:1519`)**: Writes $(-1)^{e+1} e$ where `pro:tournyP` (`paper.tex:1465`) gives $e$; since $e$ is even, $-e \equiv e \pmod{2^{\nu_2(e) + 1}}$.
- **Lemma 6.10 (`lem:inductiveTLiftConst`, `paper.tex:1541`)** and **Lemma 6.11 (`lem:Tt2`, `paper.tex:1572, 1599`)**: Proof prose writes modulo $2^{e-k}$ for $2^{e+1-k}$ and $+1$ for $-1$ modulo $2^e$; both statements hold verbatim.
- **Lemma 7.1 (`lem:Tub`, `paper.tex:1646, 1653`)**: Proof displays write $|\mathcal{C}_e(\mathsf{U}_n)|$ for $|\mathcal{C}_e(\mathsf{T}_n)|$, and line `1646` writes $-1$ for $+1$ in the final exponent term.
- **Lemma 7.4 (`lem:Tournament_lower_bound`, `paper.tex:1740`)**: Uses $\cup$ instead of $\oplus$ for the tournament join defining $\Gamma'$.
- **Theorem 7.5 (`thm:m3odd`, `paper.tex:1764`)**: Writes `For e ≥ 4, the claim is vacuous` as a slip for `For e ≤ 4`.
- **Theorem 7.8 (`thm:m3even`, `paper.tex:1866, 1879-1880`)**: States `e ≥ 4` whereas Theorem 1.4 (`thm:m3`, `paper.tex:155`) applies it for `e ≥ 3` (`card_charpolyModSet_skew_even_eq` proves all `e ≥ 3`), and lines `1879-1880` index subsets from `1` rather than `0` in $V_n = \{0, \dots, n-1\}$.

---

## Main Results

| Source Item | Location (`paper.tex`) | Lean Declaration(s) in `Papers.arxiv_2511_08333` |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm:symUB`, Greaves–Yatsyna) | `L90-102` | `card_charpolyModSet_symm_le`, `card_charpoly_zmod_symm_le` |
| Footnote 1 ($e \le 2$ singleton) | `L104` | `card_charpolyModSet_symm_of_le_two` |
| Theorem 1.2 (`thm:m1`) | `L127-134`, `L399-443` | `charpolyModSet_unitDiag_eq` |
| Theorem 1.3 (`thm:m2`) | `L138-149` | `charpolyModSet_symm_card_eq`, `charpoly_zmod_symm_card_eq` |
| Theorem 1.4 (`thm:m3`) | `L153-164` | `charpolyModSet_skew_card_eq`, `charpoly_zmod_skew_card_eq` |
| Lemma 2.1 (`lem:ptoe`, repaired $n \ge 2$) | `L223-255` | `polyTopCoeff_congr_of_powerSum_zero`, `monic_polyTopCoeff_congr_of_intPolyPowerSum_dvd`, `lem_ptoe_counterexample_n_eq_one` |
| Lemma 2.2 (`lem:coefficient_link_formula`) | `L264-271` | `polyTopCoeff_charpoly_allOnes_sub_two_smul`, `polyTopCoeff_charpoly_pmOneMatrixOfDigraph`, `polyTopCoeff_charpoly_pmOneMatrixOfGraph` |
| Lemma 2.3 (`lem:first3coeffs}`) | `L275-293` | `polyTopCoeff_charpoly_unitDiag_zero`, `_one`, `two_pow_dvd_polyTopCoeff_charpoly_unitDiag`, `polyTopCoeff_charpoly_symm_two`, `polyTopCoeff_charpoly_skew_two` |
| Lemma 2.4 (`lem:TcoeffRel`) | `L297-322` | `polyTopCoeff_charpoly_skew_odd`, `polyTopCoeff_charpoly_skew_odd_modEq` |
| Theorem 2.5 (`thm:burnside`, Harary–Schwenk) | `L343-353` | `burnside_trace_congruence` |
| Proposition 2.6 (`pro:evensumwalks`) | `L361-369` | `even_walkSum_adjMatrix`, `even_polyTopCoeff_charpoly_adjMatrix_of_odd` |
| Lemma 3.1 (`lem:Uub`) | `L379-394` | `card_charpolyModSet_unitDiag_le` |
| Example 3.2 (`ex:P2P2`) | `L457-507` | `ex_P2P2` |
| Remark 4.1 (`rem:K2K2`) | `L543-547` | `isLiftGraphTypeI_two_copies_P2` |
| Proposition 4.2 (`pro:trace:k_not_equal_n`) | `L567-588` | `trace_cycleGraph_pow` |
| Lemma 4.3 (`lem:cycle_unionLiftI`) | `L592-620` | `isLiftGraphTypeI_cycle_union` |
| Lemma 4.4 (`lem:inductiveLiftConst`) | `L624-632` | `isLiftGraphTypeI_two_copies`, `exists_liftGraphTypeI` |
| Proposition 4.5 (`pro:free_walk_of_path_graph`) | `L651-677` | `free_walk_of_path_graph_open`, `free_walk_of_path_graph_closed` |
| Proposition 4.6 (`pro:walk_of_odd_path_graph`) | `L679-728` | `walk_of_odd_path_graph_i_open`, `_i_closed`, `_ii`, `_iii`, `_iv` |
| Proposition 4.7 (`pro:walk_of_even_path_graph`) | `L733-749` | `walk_of_even_path_graph_i`, `_ii` (repaired), `_iii`, `walk_of_even_path_graph_ii_counterexample` |
| Lemma 4.8 (`shift_graph_using_path`) | `L753-861` | `isLiftGraphTypeII_path_union`, `exists_liftGraphTypeII` |
| Proposition 5.1 (`pro:lifting_vertices`) | `L870-890` | `charpolyModSet_symm_subset_add_two_pow` |
| Lemma 5.2 (`lem:shift_graph`) | `L894-922` | `polyTopCoeff_charpoly_sum_liftGraphTypeI_modEq`, `walkSum_sum_liftGraphTypeI_modEq` |
| Lemma 5.3 (`lem:2em3below`) | `L926-976` | `card_charpolyModSet_symm_lift_odd_ge` |
| Theorem 5.4 (`thm:m2odd`) | `L980-998` | `card_charpolyModSet_symm_odd_eq` |
| Lemma 5.5 (`lem:shift_graphII`) | `L1002-1026` | `polyTopCoeff_charpoly_sum_liftGraphTypeII_modEq`, `walkSum_sum_liftGraphTypeII_modEq` |
| Lemma 5.6 (`lem:2em3belowEven`) | `L1030-1085` | `card_charpolyModSet_symm_lift_even_ge` |
| Theorem 5.7 (`thm:m2even`) & even set | `L1089-1115` | `card_charpolyModSet_symm_even_eq`, `charpolyModSet_symm_even_eq` |
| Lemma 6.1 (`lem:sumProdAdjTourn`) | `L1161-1177` | `walkSum_tournamentJoin` |
| Corollary 6.2 (`cor:powerSumSum`, repaired) | `L1188-1199` | `walkPoly_mul_divByMonic_eq_walkPoly_tournamentJoin`, `intPolyPowerSum_walkPoly_tournamentJoin`, `walkPoly_tournamentJoin_ne_mul_counterexample` |
| Tournament $T_t$ & Figure 1 (`fig:T3`) | `L1203-1238` | `almostTransitiveTournament`, `isTournament_almostTransitiveTournament` |
| Lemma 6.3 (`lem:characteristic_polynomial_of_Gt`) | `L1243-1269` | `charpoly_almostTransitiveTournament` |
| Corollary 6.4 (`cor:pChar`) | `L1278-1287` | `almostTransitiveCharPowerPoly`, `natDegree_and_leadingCoeff_almostTransitiveCharPowerPoly` |
| Lemma 6.5 (`lem:eWalk`) | `L1291-1330` | `almostTransitiveWalkCoeffPoly`, `eval_almostTransitiveWalkCoeffPoly`, `polyTopCoeff_almostTransitiveWalkCoeffPoly_top3` |
| Lemma 6.6 (`lem:pWalk`, repaired $k \le d$) | `L1334-1423` | `almostTransitiveWalkPowerPoly`, `intPolyPowerSum_walkPoly_almostTransitive_poly`, `pWalk_counterexample_k_gt_d` |
| Proposition 6.7 (`pro:polySum`, repaired) | `L1436-1448` | `ratModTwoPow_polySum`, `pro_polySum_descending_counterexample` |
| Proposition 6.8 (`pro:tournyP`) | `L1453-1504` | `exists_almostTransitiveJoin_powerSum_modEq` |
| Lemma 6.9 (`lem:Tt1ffp1`) | `L1508-1528` | `exists_almostTransitiveJoin_liftTournamentTypeI_succ` |
| Lemma 6.10 (`lem:inductiveTLiftConst`) | `L1532-1542` | `isLiftTournamentTypeI_two_copies`, `exists_liftTournamentTypeI` |
| Lemma 6.11 (`lem:Tt2`) | `L1547-1616` | `exists_almostTransitiveJoin_liftTournamentTypeII`, `exists_liftTournamentTypeII` |
| Lemma 7.1 (`lem:Tub`) | `L1626-1655` | `card_charpolyModSet_skew_le` |
| Proposition 7.2 (`prop:lifting_vertices_tournament`) | `L1661-1674` | `charpolyModSet_skew_subset_add_two_pow` |
| Lemma 7.3 (`lem:tournament_lift_graph_effect`) | `L1679-1719` | `polyTopCoeff_charpoly_tournamentJoin_typeI_modEq` |
| Lemma 7.4 (`lem:Tournament_lower_bound`) | `L1723-1752` | `card_charpolyModSet_skew_step` |
| Theorem 7.5 (`thm:m3odd`) | `L1756-1774` | `card_charpolyModSet_skew_odd_eq` |
| Lemma 7.6 (`lem:tournament_lift_graph_for_odd_index_effect`) | `L1778-1824` | `polyTopCoeff_charpoly_tournamentJoin_typeII_modEq` |
| Lemma 7.7 (`lem:2em3belowT1`) | `L1828-1860` | `card_charpolyModSet_skew_step_even` |
| Theorem 7.8 (`thm:m3even`) | `L1864-1907` | `card_charpolyModSet_skew_even_eq` |

---

## Module Overview

- `Papers/arxiv-2511.08333.lean`: Umbrella module re-exporting all 19 submodules.
- `Papers/arxiv-2511.08333/Defs.lean`: Matrix families ($\mathsf{U}_n$, $\mathsf{S}_n$, $\mathsf{T}_n$), $J - 2A(\Gamma)$, descending polynomial coefficients `polyTopCoeff`, and residue sets `charpolyModSet`.
- `Papers/arxiv-2511.08333/Basic.lean`: Directed paths, graph copies, lift graphs (types I & II), tournament joins, walk polynomials `walkPoly`, almost-transitive tournaments $T_t$, lift tournaments (types I & II), and graph/tournament matrix correspondences.
- `Papers/arxiv-2511.08333/PowerSums.lean`: Root-defined elementary symmetric & power-sum polynomials, Newton's identities, trace identity, and guarded 2-adic valuation `twoAdicValRat`.
- `Papers/arxiv-2511.08333/CoefficientLink.lean`: Section 2 (`lem:ptoe` + counterexample, `lem:coefficient_link_formula`, `lem:first3coeffs`, `lem:TcoeffRel`).
- `Papers/arxiv-2511.08333/UniformMatrices.lean`: Section 3.1 (`lem:Uub`, `thm:m1`).
- `Papers/arxiv-2511.08333/GraphWalks.lean`: Section 2 (`thm:burnside`, `pro:evensumwalks`) and cycle closed-walk formula (`pro:trace:k_not_equal_n`).
- `Papers/arxiv-2511.08333/PathWalks.lean`: Path walk counts (`pro:free_walk_of_path_graph`, `pro:walk_of_odd_path_graph`, `pro:walk_of_even_path_graph` + counterexample).
- `Papers/arxiv-2511.08333/LiftGraphs.lean`: Section 4 constructions of lift graphs of types I and II (`rem:K2K2`, `lem:cycle_unionLiftI`, `lem:inductiveLiftConst`, `shift_graph_using_path`).
- `Papers/arxiv-2511.08333/SymmetricPolyMod.lean`: Truncated polynomial congruence, geometric Euler-product factors, and divisor power-sum identities for `thm:symUB`.
- `Papers/arxiv-2511.08333/SymmetricPowerSeries.lean`: Generating-series congruence modulo $4$ for odd-order symmetric $\{\pm 1\}$-matrices.
- `Papers/arxiv-2511.08333/SymmetricUpperBound.lean`: Proof of the Greaves–Yatsyna upper bound (`thm:symUB`).
- `Papers/arxiv-2511.08333/SymmetricLowerBounds.lean`: Example `ex:P2P2`, vertex-lifting, type-I and type-II graph shifts, and odd/even inductive lower bounds.
- `Papers/arxiv-2511.08333/SymmetricMatrices.lean`: Degenerate case $e \le 2$, `thm:m2odd`, `thm:m2even`, `thm:m2`, and exact set description for large even $n$.
- `Papers/arxiv-2511.08333/TournamentJoins.lean`: Tournament join walk sums (`lem:sumProdAdjTourn`) and walk-polynomial power-sum additivity (`cor:powerSumSum` + counterexample).
- `Papers/arxiv-2511.08333/AlmostTransitive.lean`: Characteristic polynomial (`lem:characteristic_polynomial_of_Gt`), power-sum polynomials (`cor:pChar`), and walk-coefficient polynomials (`lem:eWalk`) of $T_t$.
- `Papers/arxiv-2511.08333/AlmostTransitivePower.lean`: Walk-polynomial power-sum polynomials (`lem:pWalk` + counterexample).
- `Papers/arxiv-2511.08333/LiftTournaments.lean`: `pro:polySum` (with counterexample), `pro:tournyP`, and existence of lift tournaments of types I and II (`lem:Tt1ffp1`, `lem:inductiveTLiftConst`, `lem:Tt2`).
- `Papers/arxiv-2511.08333/SkewUpperBound.lean`: Section 7.1 (`lem:Tub`) and Section 7.2 vertex-lifting and tournament-join shift lemmas (`prop:lifting_vertices_tournament`, `lem:tournament_lift_graph_effect`, `lem:tournament_lift_graph_for_odd_index_effect`).
- `Papers/arxiv-2511.08333/SkewSymmetricMatrices.lean`: Lower-bound steps (`lem:Tournament_lower_bound`, `lem:2em3belowT1`) and main skew-symmetric results (`thm:m3odd`, `thm:m3even`, `thm:m3`).

---

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2511_08333'
```
