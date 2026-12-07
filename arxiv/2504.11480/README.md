# Finite Groups with Regular Subgroup Graph (`arXiv:2504.11480`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrea Lucchini's paper *Finite groups with regular subgroup graph* (`arXiv:2504.11480`, `main.tex`; staged metadata lists `arXiv ID: 2504.11480`, publication date `2025-04-13`, with no version suffix).

All definitions, intermediate claims, the main characterization, and concrete positive/negative witnesses are formalized in `namespace Papers.arxiv_2504_11480` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Finite groups with regular subgroup graph*
- **Author(s)**: Andrea Lucchini
- **Copyright**: Copyright © 2025 Andrea Lucchini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.11480 (`arXiv:2504.11480v1`); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2504_11480.lean`: top-level umbrella importing all five modules below.
- `Papers/arxiv_2504_11480/SubgroupGraph.lean`: subgroup graph `subgroupGraph` (`SimpleGraph.hasse (Subgroup G)`), vertex degrees `delta`, `delta₁`, `delta₂`, minimal subgroup sets `minimalSubgroupsOfPrime`, `minimalSubgroups`, counts `alphaP`, `alpha`, `delta_eq_delta₁_add_delta₂`, `delta_bot_eq_alpha`, `alpha_eq_sum_alphaP`, and `IsRegularSubgroupGraph` bridges to `SimpleGraph.IsRegular` and `SimpleGraph.IsRegularOfDegree`.
- `Papers/arxiv_2504_11480/CyclicAndElemAbelian.lean`: reverse direction (`isRegularSubgroupGraph_of_isCyclic_of_squarefree`, `isRegularOfDegree_subgroupGraph_of_isCyclic_of_squarefree`), minimal/maximal subgroup counting (`mul_alphaP_add_one_eq_natCard_of_isElementaryAbelian`, `delta₁_top_eq_alpha_of_isElementaryAbelian`, `delta₁_top_eq_alpha_of_isMulCommutative_of_sylow_isElemAbelian`), and five concrete witnesses (`PUnit.{1}`, `Multiplicative (ZMod 6)`, `Multiplicative (ZMod 4)`, `Multiplicative (ZMod 2 × ZMod 2)`, `Equiv.Perm (Fin 3)`).
- `Papers/arxiv_2504_11480/OddMinimalClaim.lean`: odd-prime Robinson [5,3,6] (`exists_isAtom_not_le_of_isPGroup_odd_not_isCyclic`, `exists_isAtom_le_not_le_of_covBy_zpowers`), Claim 1 (`mem_normalizer_of_isPGroup_zpowers`, `mem_normalizer_of_orderOf_eq_prime_pow`), and Claim 2 (`oddMinimalClosure`, `oddMinimalClosure_normal`, `oddMinimalClosure_isMulCommutative`, `odd_natCard_oddMinimalClosure`, `oddMinimalClosure_sylow_isElementaryAbelian`, `oddMinimalClosure_le_centralizer_of_natCard_eq_two`).
- `Papers/arxiv_2504_11480/QuotientTwoClaim.lean`: Claim 3 (`delta₁_oddMinimalClosure_eq`, `alpha_eq_alpha_oddMinimalClosure_add_alphaP_two`, `delta₂_oddMinimalClosure_eq_alphaP_two`, `index_subgroupOf_eq_two_of_covBy_oddMinimalClosure`, `quotient_oddMinimalClosure_isPGroup_two`) and Claim 4 (`oddMinimalClosure_sup_sylow_two_eq_top`, `oddMinimalClosure_inf_sylow_two_eq_bot`, `delta₁_sylow_two_eq_alpha_quotient_frattini`, `sylow_two_isElementaryAbelian`).
- `Papers/arxiv_2504_11480/MainTheorem.lean`: Claim 5 (`isMulCommutative_of_isRegularSubgroupGraph`, `sylow_isElementaryAbelian_of_isRegularSubgroupGraph`), Claim 6 (`squarefree_natCard_of_isRegularSubgroupGraph`, `isCyclic_of_isRegularSubgroupGraph`), and the Main Theorem (`isRegularSubgroupGraph_iff_isCyclic_and_squarefree`, `subgroupGraph_isRegular_iff_isCyclic_and_squarefree`, `exists_isRegularOfDegree_subgroupGraph_iff`).
- `## Formalization Notes`: records `None.` (all theorem and claim statements in `main.tex` are true under the paper's standing assumptions).

## Source Correspondence and Notes

- `main.tex:134-153`: subgroup graph, degree decomposition, minimal subgroups $\mathcal{A}_p, \mathcal{A}$, counts $\alpha_p, \alpha$, and regularity characterization (`SubgroupGraph.lean`), plus the cyclic squarefree sufficiency proof at `main.tex:143` (`CyclicAndElemAbelian.lean`).
- `main.tex:155-172`: Claim 1 and Claim 2 (`OddMinimalClaim.lean`).
- `main.tex:174-189`: Claim 3 and Claim 4 (`QuotientTwoClaim.lean`). Note that `main.tex:188` prints a minor proof-prose slip $\delta_1(F) = 1$ where $\delta_1(F) = 0$ is meant; the deduction $F = 1$ is unaffected and formalized directly via `eq_bot_of_delta₁_eq_zero`.
- `main.tex:191-210` and `main.tex:139-141`: Claim 5, Claim 6, and the Main Theorem (`MainTheorem.lean`). Note that `main.tex:205-206` takes a maximal subgroup $X$ of index $p$ (formalized by lifting a maximal subgroup of the Sylow $p$-subgroup $P$ with its $p'$-complement) and prints minor prose typos (`"pf G"` for `"of G"` and `"\alpha_p(q)"` / `"\alpha_p(G)"` for `"\alpha_q(G)"`); the formalized identity `alphaP X p + 1 = alphaP G p` holds as intended.
