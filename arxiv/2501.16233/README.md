# Boxicity and Cubicity of A Subclass of Divisor Graphs and Power Graphs of Cyclic Groups (`arXiv:2501.16233v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of L. Sunil Chandran and Jinia Ghosh, *"Boxicity and Cubicity of A Subclass of Divisor Graphs and Power Graphs of Cyclic Groups"*, `arXiv:2501.16233v2` (https://arxiv.org/abs/2501.16233).

## Formalization Notes

Statement-level boundary notes and supplementary remarks encountered while formalizing L. Sunil Chandran and Jinia Ghosh, *"Boxicity and Cubicity of A Subclass of Divisor Graphs and Power Graphs of Cyclic Groups"*, `arXiv:2501.16233v2` (`main.tex`). Each item below affects only a degenerate boundary case under the paper's stated definitions (or provides supplementary context) and does not affect the main upper/lower bounds or exact evaluations in Sections 1.7, 3, and 4.

---

### 1. Chain and Antichain Boundary Hypotheses in Lemma 2 (Section 1.2, `main.tex:246-248`)

- **Compiled statement (`main.tex:246-248`)**: For the comparability graph $\Gamma_P$ of a poset $P$,
  $$\frac{\mathrm{box}(\Gamma_P)}{\chi(\Gamma_P) - 1} \le \mathrm{dim}(P) \le 2 \cdot \mathrm{box}(\Gamma_P).$$
- **Boundary discrepancy**:
  1. Under Definition 1 (`main.tex:198`), complete graphs have boxicity $0$ ($\mathrm{box}(K_q) = 0$), whereas poset dimension is defined as a positive integer ($\mathrm{dim}(P) \ge 1$, `main.tex:234-235`; in Adiga, Bhowmick, and Chandran, *SIAM J. Discrete Math.* 25(4):1587–1598, 2011, complete graphs are instead assigned boxicity $1$). When $P$ is a chain, $\Gamma_P$ is complete so $\mathrm{box}(\Gamma_P) = 0$ while $\mathrm{dim}(P) = 1 > 2 \cdot 0$.
  2. When $P$ is an antichain with $|P| \ge 2$, $\Gamma_P$ is edgeless so $\chi(\Gamma_P) = 1$, making $\chi(\Gamma_P) - 1 = 0$ (and violating the cleared-denominator inequality $\mathrm{box}(\Gamma_P) \le (\chi(\Gamma_P) - 1) \cdot \mathrm{dim}(P)$ since $\mathrm{box}(\overline{K_2}) = 1 > 0 \cdot 2$; Adiga, Bhowmick, and Chandran 2011, Theorem 1.2 explicitly assume $\chi(\Gamma_P) \neq 1$).
- **Formal counterexamples**:
  - `Papers.arxiv_2501_16233.not_posetDimension_fin_two_le_two_mul_boxicity` (`ComparabilityBoxicity.lean`) on the 2-element chain `Fin 2` ($\mathrm{dim} = 1$, $\mathrm{box} = 0$).
  - `Papers.arxiv_2501_16233.not_boxicity_le_chromaticNumber_sub_one_mul_posetDimension_antichain` (`ComparabilityBoxicity.lean`) on the 2-element antichain `Order.AntichainPoset (Fin 2)` ($\chi = 1$, $\mathrm{box} = 1$, $\mathrm{dim} = 2$).
- **Amended statements**:
  - `Papers.arxiv_2501_16233.posetDimension_le_two_mul_boxicity` under `comparabilityGraph P ≠ ⊤`.
  - `Papers.arxiv_2501_16233.boxicity_div_chromaticNumber_sub_one_le_posetDimension` under `2 ≤ (comparabilityGraph P).chromaticNumber` (and `boxicity_comparabilityGraph_le_cliqueNum_sub_one_mul_posetDimension` under `2 ≤ (comparabilityGraph P).cliqueNum`).
  - `Papers.arxiv_2501_16233.adiga_bhowmick_chandran_bounds` under both hypotheses.

---

### 2. Universal-Vertex Removal for Cubicity and Observation 1 (Section 1.4, `main.tex:305-309`)

- **Supplementary context**: In Section 1.4 (`main.tex:305-309`), the manuscript notes that removing universal vertices does not change the boxicity of a graph and states Observation 1 for boxicity: $\mathrm{box}(\mathrm{TC}(H_s)) = \mathrm{box}(\mathrm{TC}^*(H_s))$. Joining a complete graph $K_m$ of universal vertices preserves boxicity (`boxicity_join` and `boxicity_top` in `Boxicity.lean`, applied to $\mathrm{TC}(H_s)$ via `tcHypercubeIsoJoinTop` in `LowerBound.lean`), because boxes may have arbitrarily large side lengths. By contrast, unit $d$-cubes have side length fixed to $1$ (`main.tex:192`), so universal-vertex removal does not preserve cubicity for arbitrary graphs: for the claw $K_{1,3} = \overline{K_3} \vee K_1$ (`(⊥ : SimpleGraph (Fin 3)).join (⊤ : SimpleGraph Unit)` on `Fin 3 ⊕ Unit`), deleting its universal center vertex leaves the 3-vertex edgeless graph $\overline{K_3}$, which has $\mathrm{cub}(\overline{K_3}) = 1$ (`cubicity_bot_fin_three`), whereas $\mathrm{cub}(K_{1,3}) = 2$ (`cubicity_claw_eq_two`) because three pairwise disjoint closed unit intervals in $\mathbb{R}$ cannot all intersect a single closed unit interval (`not_isUnitIntervalGraph_claw`).
- **Formalized results**:
  - `Papers.arxiv_2501_16233.boxicity_tcHypercube_eq_boxicity_tcTruncHypercube` (`LowerBound.lean`) proves Observation 1 ($\mathrm{box}(\mathrm{TC}(H_s)) = \mathrm{box}(\mathrm{TC}^*(H_s))$) for every $s \in \mathbb{N}$.
  - `Papers.arxiv_2501_16233.cubicity_claw_ne_cubicity_bot_fin_three` (`UpperBound.lean`) records the general universal-vertex cubicity separation on $K_{1,3}$.
  - `Papers.arxiv_2501_16233.cubicity_tcHypercube_eq_cubicity_tcTruncHypercube` (`MainResults.lean`) establishes the cubicity analogue $\mathrm{cub}(\mathrm{TC}(H_s)) = \mathrm{cub}(\mathrm{TC}^*(H_s))$ for every $s \in \mathbb{N}$, proved via Corollary 1 (`corollary_one_hypercube`) and induced-subgraph monotonicity (`cubicity_induce_le`) together with the exact lower bound `sub_one_le_boxicity_tcTruncHypercube` for $s \ge 3$ (and direct verification for $s \le 2$).

---

### 3. Prime-Power Case $s = 1$ in Equation (3) (Section 1.6, `main.tex:407-409`)

- **Compiled equation (`main.tex:407-409`)**: Combining Lemma 2 (Section 1.2) and Lemma 3 (Section 1.6), Equation (3) states
  $$\mathrm{box}(D(p_1^{a_1} p_2^{a_2} \dots p_s^{a_s})) \ge \frac{s}{2}$$
  without restricting to $s \ge 2$.
- **Boundary discrepancy**: When $s = 1$ ($n = p_1^{a_1}$ with $a_1 \ge 1$), the divisibility poset $P_{D(p_1^{a_1})}$ is a chain, so $D(p_1^{a_1})$ is complete and $\mathrm{box}(D(p_1^{a_1})) = 0$ (consistent with Corollary 2(1), `main.tex:468`), which is strictly less than $1 / 2$.
- **Formal counterexample**: `Papers.arxiv_2501_16233.not_half_le_boxicity_divisorGraph_two` (`DivisibilityDimension.lean`) for $n = 2 = 2^1$ ($\mathrm{dim}(P_{D(2)}) = 1$, $\mathrm{box}(D(2)) = 0 < 1/2$).
- **Formalized statement**: `Papers.arxiv_2501_16233.eq_well_known_lower_bound_boxicity_divisorGraph` (`DivisibilityDimension.lean`) proves $s / 2 \le \mathrm{box}(D(\prod_{i=1}^s p_i^{a_i}))$ for all $s \ge 2$, pairwise distinct primes $p_i$, and positive exponents $a_i \ge 1$.

## Source & Attribution

- **Title**: *Boxicity and Cubicity of A Subclass of Divisor Graphs and Power Graphs of Cyclic Groups*
- **Author(s)**: L. Sunil Chandran, Jinia Ghosh
- **Copyright**: Copyright © 2025 L. Sunil Chandran, Jinia Ghosh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.16233 (`arXiv:2501.16233`, version `arXiv:2501.16233v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, observations, lemmas, claims, theorems, and corollaries in `main.tex` are formalized inside `namespace Papers.arxiv_2501_16233` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or open-conjecture assumptions. Two minor boundary discrepancies in the source text (Lemma 2 and Equation (3)) and a supplementary remark on Observation 1 are documented with formal counterexamples and sharp hypotheses in `## Formalization Notes`.

## Module Map

| Module | Paper sections | Mathematical content |
|:--- |:--- |:--- |
| `Papers/arxiv_2501_16233/Boxicity.lean` | §1.1, §2 | $k$-boxes (`IsKBox`), $k$-cubes (`IsKCube`), boxicity (`boxicity`), cubicity (`cubicity`), Roberts' intersection characterization (`hasBoxRep_iff_exists_iInf_intervalGraph`, `hasCubeRep_iff_exists_iInf_unitIntervalGraph`), induced-subgraph monotonicity (Lemma 1: `boxicity_induce_le`, `cubicity_induce_le`), and join additivity (Lemmas 5–6: `boxicity_join`, `boxicity_sigmaJoin`). |
| `Papers/arxiv_2501_16233/ProductGraphs.lean` | §1.4 | Comparability graphs (`comparabilityGraph`), universal divisibility realization (`exists_divisorSubgraph_iso_comparabilityGraph`), divisor posets/graphs $D(n)$ (`DivisorPoset`, `divisorGraph`), Cartesian products $C(a_1, \dots, a_s)$ (`cartesianCompleteGraph`), transitive closures $\mathrm{TCC}(a_1, \dots, a_s)$ (`tccGraph`), $\mathrm{TC}(H_s)$ (`tcHypercube`), $\mathrm{TC}^*(H_s)$ (`tcTruncHypercube`), and Observation 2 (`divisorGraphProdPrimePowIsoTcc`). |
| `Papers/arxiv_2501_16233/PowerGraph.lean` | §1.3, §1.5 | Group power graphs (`Group.powerGraph`), generator equivalence classes (`GenClass`), reduced power graphs $R(G)$ (`reducedPowerGraph`), and order isomorphism between cyclic generator classes and positive divisors (`genClassOrderEquivDivisors`). |
| `Papers/arxiv_2501_16233/PowerDivisor.lean` | §1.5 | Observation 3 (`boxicity_reducedPowerGraph`, `cubicity_reducedPowerGraph`: $\mathrm{box}(R(G)) = \mathrm{box}(\mathrm{Pow}(G))$ and $\mathrm{cub}(R(G)) = \mathrm{cub}(\mathrm{Pow}(G))$) and Observation 4 (`reducedPowerGraphIsoDivisorGraph`, `reducedPowerGraphIsoDivisorGraphOfCardEq`: $R(G) \simeq D(n)$ for cyclic groups of order $n \ge 1$). |
| `Papers/arxiv_2501_16233/PosetDimension.lean` | §1.2, §1.3, §1.6 | Transitive orientation of group power graphs (`exists_partialOrder_comparabilityGraph_eq_powerGraph`), linear extensions (`PosetLinearExtension`), realizers (`IsPosetRealizer`), Dushnik–Miller poset dimension (`posetDimension`), and Mirsky's chain-height coloring (`chromaticNumber_comparabilityGraph_eq_cliqueNum`). |
| `Papers/arxiv_2501_16233/ComparabilityBoxicity.lean` | §1.2 | Adiga–Bhowmick–Chandran bounds (Lemma 2: `posetDimension_le_two_mul_boxicity`, `boxicity_div_chromaticNumber_sub_one_le_posetDimension`, `adiga_bhowmick_chandran_bounds`) and sharp 2-element chain/antichain boundary counterexamples (`not_posetDimension_fin_two_le_two_mul_boxicity`, `not_boxicity_le_chromaticNumber_sub_one_mul_posetDimension_antichain`). |
| `Papers/arxiv_2501_16233/DivisibilityDimension.lean` | §1.6 | Explicit prime-valuation bucket realizer (`divisorBucketLinearExtension`, `isPosetRealizer_divisorBucket`), Lemma 3 (`posetDimension_divisorPoset_prod_prime_pow`: $\mathrm{dim}(P_{D(n)}) = s$), clique/chromatic numbers of $\mathrm{TCC}(a)$ and $D(n)$, and Equations (1)–(3) (`eq_well_known_upper_bound_boxicity_divisorGraph`, `eq_well_known_upper_bound_cubicity_divisorGraph`, `eq_well_known_lower_bound_boxicity_divisorGraph`, plus `not_half_le_boxicity_divisorGraph_two`). |
| `Papers/arxiv_2501_16233/UpperBound.lean` | §1.4, §1.7, §3 | Inductive unit-interval step Lemma 7 (`cubicity_tccGraph_le_init_add`) via Type 1 and Type 2 unit-interval supergraph families (Claims 1–4), Theorem 1 (`theorem_one_upper_bound`), Corollary 1 (`corollary_one_hypercube`), and the claw universal-vertex cubicity counterexample (`cubicity_claw_ne_cubicity_bot_fin_three`). |
| `Papers/arxiv_2501_16233/LowerBound.lean` | §1.4, §1.7, §4 | Observation 1 for boxicity (`boxicity_tcHypercube_eq_boxicity_tcTruncHypercube`), Lemmas 8–11 (`liftedHypercubeIsoTcTrunc`, `upsilonInduceIsoTcTrunc`, `upsilonInduceUnionIsoJoin`, `general_lower_bound_tccGraph`, `ceil_div_two_le_boxicity_tcHypercube`), exact hypercube lower bound $\mathrm{box}(\mathrm{TC}^*(H_s)) \ge s - 1$ (`sub_one_le_boxicity_tcTruncHypercube`), and Theorem 2 (`theorem_two_lower_bound_two`, `theorem_two_lower_bound_odd`, `theorem_two_lower_bound_even`, plus `sum_init_le_boxicity_tccGraph`). |
| `Papers/arxiv_2501_16233/MainResults.lean` | §1.4, §1.7 | Observation 1 for cubicity (`cubicity_tcHypercube_eq_cubicity_tcTruncHypercube`), exact monotone evaluation (`boxicity_tccGraph_eq_sum_init`, `cubicity_tccGraph_eq_sum_init`), and Corollary 2 (`corollary_two_exact_one`, `corollary_two_exact_two`, `corollary_two_exact_three`, and their `_divisorGraph`/`_powerGraph` transports). |
| `Papers/arxiv_2501_16233.lean` | All | Top-level umbrella re-exporting all ten modules. |

## Verification

Build and check the formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2501_16233
lake exe axioms --module Papers.arxiv_2501_16233
```
