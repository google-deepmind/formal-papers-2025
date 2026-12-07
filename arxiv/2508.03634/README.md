# Cyclic Subsets of Tournaments (`arXiv:2508.03634v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Zach Hunter, Teng Liu, Aleksa Milojević, and Benny Sudakov,
> *Cyclic subsets of tournaments*, `arXiv:2508.03634v1` (`main.tex`).

## Formalization Notes

1. **Section 1 parenthetical remark after Theorem 1.1 (`main.tex:124`, `arXiv:2508.03634v1`)** — *minor repairable residue-class typo (no downstream impact)*:
   - **Compiled claim**: "On the other hand, the constant $1/2$ in the conclusion cannot be improved either (unless $n=4k+1$, as we will see later)."
   - **Disproof for $n = 4k + 1$**: Under Theorem 1.1's hypothesis $\delta^0(T) \ge \lfloor (n + 2) / 4 \rfloor$, taking $n = 4k + 1$ ($k \ge 2$) gives threshold $\lfloor (4k + 3) / 4 \rfloor = k$, and the cyclic three-part tournament with $|A| = |B| = 2k$ and $|X| = 1$ (with half-regular subtournaments on $A, B$) is a Hamiltonian tournament on $4k + 1$ vertices with $\delta^0(T) = k$ whose uniformly random induced subtournament $T[S]$ is Hamiltonian with probability at most $1/2 + 2 \cdot (1/2)^{2k} = 1/2 + o(1)$. Hence the constant $1/2$ cannot be improved for $n = 4k + 1$.
     - Proved under standard Lean axioms in `Papers/arxiv_2508_03634/Tightness.lean`:
       - `Papers.arxiv_2508_03634.exists_tournament_four_mul_add_one_setBernoulli_half_le`
       - `Papers.arxiv_2508_03634.exists_tendsto_zero_tightness_four_mul_add_one`
   - **Adjusted formulation ($n = 4k + 2$)**: Specializing Theorem 1.2 to $t = 1$ and $p = 1/2$, the congruence condition $n - t \equiv 1 \pmod 4$ is $n - 1 \equiv 1 \pmod 4$, i.e., $n = 4k + 2$ (not $n = 4k + 1$). For $n = 4k + 2$, every tournament with $\delta^0(T) \ge \lfloor (n + 2) / 4 \rfloor = k + 1$ satisfies $\mathbb{P}[T[S]\text{ is Hamiltonian}] \ge 3/4 - o(1)$, and this constant $3/4$ is tight via the cyclic three-part tournament with $|A| = |B| = 2k$ and $|X| = 2$.
     - Proved under standard Lean axioms in `Papers/arxiv_2508_03634/Tightness.lean`:
       - `Papers.arxiv_2508_03634.IsTournament.exists_tendsto_zero_setBernoulli_half_isHamiltonian_of_four_mul_add_two`
       - `Papers.arxiv_2508_03634.exists_tournament_four_mul_add_two_setBernoulli_half_le`
   - **Downstream impact**: None — Theorem 1.1, Theorem 1.2 (`n - t ≡ 1 mod 4`), and all lemmas and claims in Sections 2–5 are unaffected and proved verbatim.

## Source & Attribution

- **Title**: *Cyclic Subsets of Tournaments*
- **Author(s)**: Zach Hunter, Teng Liu, Aleksa Milojević, Benny Sudakov
- **Copyright**: Copyright © 2026 Zach Hunter, Teng Liu, Aleksa Milojević, Benny Sudakov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.03634 (`arXiv:2508.03634v1`); DOI: https://doi.org/10.1002/rsa.70056; Random Structures & Algorithms (Rank #103)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Structure

### Reusable Digraph Prerequisites (`PaperLib`)
- `PaperLib.Combinatorics.Digraph.TournamentSemidegree`:
  finiteness-free digraph Hamiltonicity (`Digraph.IsHamiltonian`), Moon–Camion strong-connectivity
  equivalence (`Digraph.IsTournament.isHamiltonian_iff_isStronglyConnected`), directed cuts
  (`Digraph.IsDirectedCut`, `Digraph.not_isStronglyConnected_iff_exists_isDirectedCut`), tournament
  two-part and three-part subset degree-sum identities, the sharp `⌊(|V| + 2) / 4⌋` and linear
  `(3 / 10) |V|` minimum-semidegree Hamiltonicity criteria, and regular rotational tournaments
  (`Digraph.rotationalTournament`) with their disjoint-join sharpness witnesses.

### Paper Formalization Modules (`namespace Papers.arxiv_2508_03634`)
- `Defs.lean` — balanced bipartitions (`IsBalancedBipartition`), induced minimum semidegree
  (`induceMinSemidegree`), `ε`-good partitions (`IsEpsGoodPartition`), `k`-connectors
  (`IsConnector`), directed arc matchings (`HasArcMatchingBetween`) with König's bipartite
  degree-sum bound (`arcCountBetween_le_of_not_hasArcMatchingBetween`), bad events
  (`badEvent1`–`badEvent4`), and `ProbabilityTheory.setBernoulli` probability identities and
  arc-avoidance bounds.
- `DegreeConcentration.lean` — additive Hoeffding / binary-KL binomial concentration under
  `setBer(Set.univ, p)`, universal `ε`-`N` to `o(1)` tournament sequence lifts, subset-restricted
  and full-digraph sampled degree-ratio concentration, and low-indegree vertex-count transfers.
- `BidenseCase.lean` — directed-cut stability near `|V| / 4`
  (`IsTournament.le_ncard_inDegree_lt_of_not_isHamiltonian`), high-probability Hamiltonicity of
  `T_p` without almost-directed balanced bipartitions, and regular rotational-tournament
  non-vacuity witnesses.
- `GoodPartition.lean` — cleaning almost-directed cuts into `ε ^ (1 / 3)`-good partitions
  (`IsTournament.exists_isEpsGoodPartition_rpow`), deterministic Hamiltonicity away from bad
  events (`IsTournament.isHamiltonian_induce_of_not_badEvents`), bad-event tail bounds, connector
  and backward-matching Hamiltonicity bounds, and `cyclicConnectorTournament`.
- `MainTheorem.lean` — minimal-`|X₀|` good-partition analysis, connector counting, quantitative and
  `o(1)` forms of Theorem 1.2 (both general `1 - (1 - p) ^ t - o(1)` and improved
  `1 - (1 - p) ^ (t + 1) - o(1)` when `|V| - t ≡ 1 (mod 4)`) and Theorem 1.1 (`1 / 2 - o(1)` under
  both `setBer(Set.univ, 1 / 2)` and uniform subset counting), plus intended-domain witnesses.
- `Tightness.lean` — below-threshold disjoint-join `o(1)` upper bounds, single-connector
  `1 / 2 + o(1)` upper bounds, exact `↔` Hamiltonicity characterizations
  (`isHamiltonian_cyclicConnectorTournament_iff`, `isHamiltonian_cyclicThreePartTournament_iff`),
  half-regular tournaments `halfRegularTournament`, general cyclic 3-part extremal tournaments
  `cyclicThreePartTournament` establishing `1 - (1 - p) ^ t + o(1)` (`|V| - t ≢ 1 (mod 4)`) and
  `1 - (1 - p) ^ (t + 1) + o(1)` (`|V| - t ≡ 1 (mod 4)`) tightness, and the `n = 4k + 1`
  counterexample and sharp `n = 4k + 2` (`3 / 4`) repair for the remark on `main.tex:124`.

## Source Correspondence

All paper declarations below live inside `namespace Papers.arxiv_2508_03634`:

| Source item (`main.tex`, `arXiv:2508.03634v1`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Theorem 1.1 | `IsTournament.eventually_setBernoulli_half_isHamiltonian`, `IsTournament.exists_tendsto_zero_setBernoulli_half_isHamiltonian`, `IsTournament.exists_tendsto_zero_ncard_isHamiltonian_div_two_pow` | `MainTheorem.lean` |
| Section 1 tightness (`n = 4k + 2`, `n = 4k + 3`, general `t`, exact `↔`, and `main.tex:124` repair) | `setBernoulli_half_isHamiltonian_dijoin_rotationalTournament_le`, `isHamiltonian_cyclicConnectorTournament_iff`, `setBernoulli_half_isHamiltonian_cyclicConnectorTournament_le`, `isHamiltonian_cyclicThreePartTournament_iff`, `exists_tendsto_zero_tightness_not_modEq_one`, `exists_tendsto_zero_tightness_modEq_one`, `exists_tournament_four_mul_add_one_setBernoulli_half_le`, `exists_tendsto_zero_tightness_four_mul_add_one`, `IsTournament.exists_tendsto_zero_setBernoulli_half_isHamiltonian_of_four_mul_add_two`, `exists_tournament_four_mul_add_two_setBernoulli_half_le` | `Tightness.lean` |
| Theorem 1.2 & Section 5 | `IsTournament.eventually_setBernoulli_isHamiltonian`, `IsTournament.eventually_setBernoulli_isHamiltonian_of_modEq_one`, `IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian`, `IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_of_modEq_one`, `IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_and_modEq_one`, `IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_int` | `MainTheorem.lean` |
| Lemma 2.1 | `IsTournament.eventually_setBernoulli_isHamiltonian_of_not_almostDirectedCut`, `IsTournament.exists_tendsto_zero_isHamiltonian_of_not_almostDirectedCut` | `BidenseCase.lean` |
| Lemma 2.2 | `IsTournament.exists_isEpsGoodPartition_rpow`, `IsTournament.exists_eps_goodPartition` | `GoodPartition.lean` |
| Lemma 2.3 | `IsTournament.eventually_setBernoulli_isHamiltonian_of_connectors`, `IsTournament.eventually_setBernoulli_isHamiltonian_of_ncard_isConnector`, `IsTournament.exists_sigma_eventually_setBernoulli_isHamiltonian_of_isConnector`, `IsTournament.eventually_setBernoulli_isHamiltonian_of_hasArcMatchingBetween` | `GoodPartition.lean` |
| Claim 3.1 | `eventually_setBernoulli_induce_degree_ratio_sub_le`, `IsTournament.eventually_setBernoulli_forall_inDegree_ratio_sub_le`, `IsTournament.exists_tendsto_zero_inDegree_ratio_sub_le` | `DegreeConcentration.lean` |
| Claim 3.2 | `IsTournament.eventually_setBernoulli_low_inDegree_ncard_le`, `IsTournament.exists_tendsto_zero_low_inDegree_ncard_le` | `DegreeConcentration.lean` |
| Claim 3.3 | `IsTournament.le_ncard_inDegree_lt_of_not_isHamiltonian` | `BidenseCase.lean` |
| Claim 4.1 | `IsTournament.isHamiltonian_induce_of_not_badEvents` | `GoodPartition.lean` |
