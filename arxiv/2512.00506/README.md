# Expected Cost of Greedy Online Facility Assignment on Regular Polygons

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical model, theoretical results, symmetry-reduced dynamic programming algorithm, and worked square validation in Md. Rawha Siddiqi Riad, Md. Tanzeem Rahat, and Md. Manzurul Hasan, *Expected Cost of Greedy Online Facility Assignment on Regular Polygons (v3)* (`arXiv:2512.00506`).

## Source & Attribution

- **Title**: *Expected Cost of Greedy Online Facility Assignment on Regular Polygons (v3)*
- **Author(s)**: Md. Rawha Siddiqi Riad, Md. Tanzeem Rahat, Md. Manzurul Hasan
- **Copyright**: Copyright © 2025 Md. Rawha Siddiqi Riad, Md. Tanzeem Rahat, Md. Manzurul Hasan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.00506 (`arXiv:2512.00506`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers every mathematical definition, theorem, lemma, structural proposition, algorithmic correctness claim, and closed-form validation calculation in `arXiv:2512.00506` (`main.tex`), proved unconditionally under standard Lean axioms:

- **Polygon metric and greedy rule** (Sections 3.1–3.3, 4.1, 4.3, Figure 1): cycle distance `δ(u, v)` proved equal to `(SimpleGraph.cycleGraph n).dist u v`, shortest edge-walk distance `dist(e, t, v)` (`eq:dist_def`), immediate cost `C_{S,e}(t)`, minimizer set, uniform tie-breaking probabilities `P_{v | S,e}(t)`, pentagon Figure 1 calculation, and one-free-endpoint orientation-sensitive formulas.
- **Stochastic process and main recurrence** (Sections 3.3, 4.1–4.2, 6.2): genuine product probability measure `processMeasure n k` of `k` independent random arrivals `(edge, pos, tieBreak)` — uniform edge in `Fin n`, Lebesgue-uniform position in `[0, 1]`, and uniform tie-breaking permutation in `Equiv.Perm (Fin n)` — non-circular value function `V(S)` defined as the Bochner expectation of the realized total remaining cost, **Theorem 1** (`thm:recurrence`, `eq:Vrec`) proved via Fubini conditioning on the first arrival, and unbiasedness of the direct Monte Carlo sample mean estimator `μ̂`.
- **Piecewise-linear integration and measure-zero ties** (Section 6.1): exact affine formulas for `edgeWalkDist e · v` on `[0, 1/2]` and `[1/2, 1]`, injectivity of the half-interval vertex orderings `leftKey` and `rightKey`, proof that all tie points in `[0, 1]` lie in `{0, 1/2, 1}` (hence have Lebesgue measure zero), unique half-interval minimizers, and exact midpoint-rule integration of the recurrence integrand.
- **Dihedral symmetry reduction, canonicalization, and Algorithm 1** (Sections 5.1–5.2, 6.1): dihedral group action `DihedralGroup n` on `SimpleGraph.cycleGraph n`, vertices, edges, and occupancy states, **Lemma 1** (`lem:dihedral_invariance`), injective binary bitmask encoding `bitmask`, orbit-minimal canonical representative `canonState`, value invariance `V(S) = V(canon(S))`, orbit-count lower bound `2^n ≤ 2n |canonicalStates|`, and exact correctness of **Algorithm 1** (`alg:small_dp`).
- **Worked closed-form validation on the square (`n = 4`)** (Section 7): exact values of `V(S)` on every square orbit (`0`, `1`, `13/8`, `3/2`, `63/32`, `71/32`), additive decomposition `V(∅) = ∑_{k=1}^4 𝔼[C_k]`, individual arrival expectations `𝔼[C_1] = 1/4`, `𝔼[C_2] = 3/8`, `𝔼[C_3] = 19/32`, `𝔼[C_4] = 1`, exact transition probabilities `(3/8, 1/4, 3/8)` from `S = {0}`, and `V(∅) = 71/32`.

Empirical Monte Carlo simulation tables (Section 8, Tables 1–2) and the C++ implementation listing (Appendix A) are computational experiments rather than formal mathematical claims and are outside the scope of formal proof.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2512_00506.lean](Papers/arxiv_2512_00506/) | Top-level export of all formalization modules |
| [Model.lean](Papers/arxiv_2512_00506/Model.lean) | Regular `n`-gon edges, `cycleDist`, `edgeWalkDist`, `immediateCost`, `argminVertices`, `assignProb`, Figure 1 example, Section 4.3 special cases & boundary counterexamples |
| [Piecewise.lean](Papers/arxiv_2512_00506/Piecewise.lean) | Half-interval affine structure, `leftKey`/`rightKey` injectivity, measure-zero tie set `⊆ {0, 1/2, 1}`, unique `leftWinner`/`rightWinner`, exact deterministic integration |
| [Process.lean](Papers/arxiv_2512_00506/Process.lean) | `ArrivalSample`, `arrivalMeasure`, `processMeasure`, permutation tie-breaking, greedy trajectory dynamics, `valueFn`, Theorem 1 (`expected_cost_recurrence`), Monte Carlo unbiasedness |
| [Symmetry.lean](Papers/arxiv_2512_00506/Symmetry.lean) | `dihedralCycleIso`, `dihedralActVertex`, `dihedralActState`, Lemma 1 (`valueFn_dihedral_invariant`), `bitmask_injective`, `canonState`, orbit bound, Algorithm 1 (`symmetryReducedDP`) |
| [Square.lean](Papers/arxiv_2512_00506/Square.lean) | Full closed-form Section 7 validation for `n = 4`: all orbit values, `𝔼[C_1..4]`, transition probabilities `(3/8, 1/4, 3/8)`, and `V(∅) = 71/32` |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2512_00506.*`) |
| :--- | :--- |
| §3.1–3.2 Vertices, edges, `δ(u, v)`, `dist(e, t, v)` (`eq:dist_def`, L175–208) | `edgeStart`, `edgeEnd`, `cycleDist`, `cycleDist_eq_simpleGraph_dist`, `edgeWalkDist`, `edgeWalkDist_eq_min` |
| Figure 1 pentagon example (`fig:dist_example`, L259–261) | `pentagon_figure_example` |
| §3.3 & §4.1 Greedy rule, `C_{S,e}(t)`, `P_{v \| S,e}(t)` (L269–296) | `immediateCost`, `argminVertices`, `assignProb`, `assignProb_eq_zero_of_mem`, `sum_assignProb_compl` |
| §4.2 Theorem 1 (`thm:recurrence`, `eq:Vrec`, L301–313) | `valueFn`, `valueFn_univ`, `expected_cost_recurrence`, `expected_cost_recurrence_exact` |
| §4.3 One-endpoint-free special cases (`sec:special_cases`, L347–359) | `immediateCost_startFree`, `assignProb_startFree_of_lt_one`, `immediateCost_endFree`, `assignProb_endFree_of_pos`, `assignProb_startFree_at_one_counterexample`, `assignProb_endFree_at_zero_counterexample` |
| §5.1 Lemma 1 (`lem:dihedral_invariance`, L375–380) | `dihedralActVertex`, `dihedralActState`, `edgeWalkDist_dihedral`, `valueFn_dihedral_invariant` |
| §5.2 Bitmask & canonicalization (`sec:canon`, L404–435) | `bitmask`, `bitmask_injective`, `dihedralOrbit`, `canonState`, `canonState_dihedralActState`, `canonState_eq_iff`, `valueFn_canonState`, `two_pow_le_two_mul_mul_card_canonicalStates` |
| §6.1 Piecewise-linear integration & measure-zero ties (`sec:alg_small`, L447–471) | `tiePoints_subset`, `volume_tiePoints_eq_zero`, `argminVertices_eq_singleton_left`, `argminVertices_eq_singleton_right`, `intervalIntegrable_recurrenceIntegrand`, `intervalIntegral_recurrenceIntegrand` |
| §6.1 Algorithm 1 (`alg:small_dp`, L477–497) | `symmetryReducedDP`, `symmetryReducedDP_eq_valueFn`, `symmetryReducedDP_empty_eq_valueFn` |
| §6.2 Monte Carlo estimator (`sec:alg_large`, L508–520) | `mcSampleMean`, `mcSampleMean_unbiased` |
| §7 Worked validation for `n = 4` (`sec:square`, L536–578) | `square_valueFn_eq_sum_arrivals`, `square_expected_first_arrival`, `square_expected_second_arrival`, `square_second_arrival_transition_probs`, `square_expected_third_arrival`, `square_expected_fourth_arrival`, `square_valueFn_empty`, `square_symmetryReducedDP_empty` |

## Formalization Notes

- **Boundary tie in Section 4.3 one-endpoint-free probability formulas (`main.tex:347-359`, `arXiv:2512.00506`)**:
  Section 4.3 states that for an edge `e = (i, j)` with `i ∉ S` and `j ∈ S`, the greedy rule chooses `i` for any `t ∈ [0, 1]`, giving `C_{S,e}(t) = dist(e, t, i) = t` and `P_{i | S, e}(t) = 1`; symmetrically, when `i ∈ S` and `j ∉ S`, it gives `C_{S,e}(t) = dist(e, t, j) = 1 - t` and `P_{j | S, e}(t) = 1`.
  While the immediate cost identities `C_{S,e}(t) = t` and `C_{S,e}(t) = 1 - t` hold on the entire closed interval `[0, 1]` (`immediateCost_startFree`, `immediateCost_endFree`), the probability identities `P_{i | S, e}(t) = 1` and `P_{j | S, e}(t) = 1` require the strict endpoint bounds `t < 1` and `0 < t` respectively (`assignProb_startFree_of_lt_one`, `assignProb_endFree_of_pos`).
  At the boundary point `t = 1` (resp. `t = 0`), the arrival lands directly on the occupied endpoint `j` (resp. `i`), which is equidistant (distance `1`) from both of its cycle neighbors whenever the second neighbor is also free. The theorems `Papers.arxiv_2512_00506.assignProb_startFree_at_one_counterexample` (square `n = 4`, `S = {1}`, `e = (0, 1)`, `t = 1`, giving `argmin = {0, 2}` and `P = 1/2`) and `Papers.arxiv_2512_00506.assignProb_endFree_at_zero_counterexample` (`n = 4`, `S = {0}`, `e = (0, 1)`, `t = 0`, giving `argmin = {1, 3}` and `P = 1/2`) verify these boundary ties unconditionally under standard Lean axioms. Because `{0, 1}` has Lebesgue measure zero, these boundary points do not affect Theorem 1, Lemma 1, Algorithm 1, or the Section 7 calculation.
