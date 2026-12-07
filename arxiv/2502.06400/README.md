# Frobenius Quotients for Prime-Power Divisors of the Exponent of Finite Groups (`arXiv:2502.06400`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiangtao Shi and Wenjing Liu, *"A note on Frobenius quotient for
prime-power divisor of the exponent of finite groups"* (`arXiv:2502.06400`), verified in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Section 3, Case 2(ii) (`main.tex`, line 201, `arXiv:2502.06400`)**:
   In the proof that $Q \ltimes Q_2$ is minimal non-nilpotent, the text considers a maximal
   subgroup $M$ of $Q Q_2$ with $|Q Q_2 : M| = 3$ and states:
   > "Let $M$ be a maximal subgroup of $QQ_2$ such that $|QQ_2:M|=3$, then $Q\leq M$. ... Then
   > $M$ is the unique maximal subgroup of $QQ_2$ that has index 3. It follows that
   > $N_{QQ_2}(Q)=M$ and then $M=Q\times(M\cap Q_2)$ is nilpotent."

   - **Note**: For a fixed cyclic non-normal $Q \in \mathrm{Syl}_2(G)$ with
     $|\mathrm{Syl}_2(G)| = 3$, an index-$3$ maximal subgroup $M < Q Q_2$ need not contain the
     fixed Sylow $2$-subgroup $Q$, need not equal $N_{Q Q_2}(Q)$, and need not be the unique
     maximal subgroup of $Q Q_2$ of index $3$.
   - **Counterexample (`Papers.arxiv_2502_06400.dihedral_three_counterexample` in
     `Papers/arxiv_2502_06400/Errata.lean`)**: Take $G = D_3 \cong S_3$ (`DihedralGroup 3`), of
     order $6$ with smallest prime divisor $q = 2$ and $\mathrm{mf}_{pp}(D_3) = 2$. Let
     $Q = \langle sr\,0 \rangle \in \mathrm{Syl}_2(D_3)$ (cyclic, non-normal,
     $|\mathrm{Syl}_2(D_3)| = 3$) and $Q_2 = \langle r\,1 \rangle \in \mathrm{Syl}_3(D_3)$ (cyclic,
     normal), so $Q Q_2 = D_3$. The subgroup $M = \langle sr\,1 \rangle$ is maximal in $D_3$ of
     index $3$, yet $Q \not\le M$, $M \neq N_{D_3}(Q) = Q$, and $M' = Q$ is a second distinct
     maximal subgroup of index $3$.
   - **Repair (`Papers.arxiv_2502_06400.exists_sylow_le_and_isNilpotent_of_index_three` in
     `Papers/arxiv_2502_06400/Errata.lean`)**: Under the standing local hypotheses ($|H| = 2^m \cdot
     3^{m_2}$ with $m, m_2 \ge 1$, cyclic $Q \in \mathrm{Syl}_2(H)$, cyclic normal
     $Q_2 \in \mathrm{Syl}_3(H)$, and $|\mathrm{Syl}_2(H)| = 3$), any subgroup $M \le H$ of index
     $3$ contains a *conjugate* Sylow $2$-subgroup $Q' \in \mathrm{Syl}_2(H)$, satisfies
     $M = N_H(Q')$ (so $M \cap Q_2 = N_H(Q') \cap Q_2$ is the unique maximal subgroup of $Q_2$),
     and is nilpotent (in fact $m_2 = 1$ and $M = Q'$). In `HallReduction.lean`, the proof of
     Theorem 1 directly deduces $m_2 = 1$ and the presentation $Q \ltimes Q_2 \simeq^*
     C_3 \rtimes C_{2^m}$ using the normalizer $N_H(Q)$ and the normal index-$2$ subgroup of $Q$,
     without assuming $Q \le M$ for arbitrary index-$3$ maximal subgroups $M$.

   Theorem 1 and Corollaries 1–3 of `arXiv:2502.06400` hold unconditionally as stated under
   standard Lean axioms.

## Source & Attribution

- **Title**: *A note on Frobenius quotient for prime-power divisor of the exponent of finite groups*
- **Author(s)**: Jiangtao Shi, Wenjing Liu
- **Copyright**: Copyright © 2025 Jiangtao Shi, Wenjing Liu (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2502.06400](https://arxiv.org/abs/2502.06400) (`arXiv:2502.06400v1`); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, Lemma 1, Theorem 1, Corollaries 1–3, and the necessity and sufficiency arguments in
Sections 1–3 of `main.tex` (`arXiv:2502.06400`) are formalized
unconditionally in Lean 4 under standard Lean axioms. A local proof-step discrepancy in Section 3,
Case 2(ii) (concerning index-$3$ maximal subgroups of $Q Q_2$) is documented and resolved in
`Papers/arxiv_2502_06400/Errata.lean` and `## Formalization Notes`.

## Section-to-Module Mapping

All formalization declarations live inside `namespace Papers.arxiv_2502_06400`.

| Source Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Frobenius quotients & spectrum | `Papers/arxiv_2502_06400/Defs.lean` | `frobeniusQuotient`, `primePowerFrobeniusSpectrum`, `maxPrimePowerFrobeniusQuotient` |
| Section 3 (Case 1, family evaluations) | `Papers/arxiv_2502_06400/FamilyEvaluations.lean` | `quaternion_primePowerFrobeniusSpectrum_two`, `dihedral_two_lt_maxPrimePowerFrobeniusQuotient_two_pow`, `semidihedral_two_lt_maxPrimePowerFrobeniusQuotient`, `modular_maxPrimePowerFrobeniusQuotient_eq`, `modular_exists_generators_relations` |
| Section 3 (Part (2) & Case 2(ii), $C_3 \rtimes C_{2^m}$) | `Papers/arxiv_2502_06400/DyadicThreeMetacyclic.lean` | `dyadicThreeMetacyclic`, `primePowerFrobeniusSpectrum_dyadicThreeMetacyclic`, `dyadicThreeMetacyclic_exists_generators_relations`, `dyadicThreeMetacyclic_nonempty_mulEquiv` |
| Section 2: Cyclic Sylow lower bound | `Papers/arxiv_2502_06400/SylowBound.lean` | `sylow_pow_add_pred_mul_le_natCard_powSolSet`, `sylow_card_add_pred_card_sylow_mul_le_exponentType` |
| Section 3 (Case 2 Sylow reductions) | `Papers/arxiv_2502_06400/SylowBound.lean` | `sylow_isCyclic_of_exponentType_le`, `sylow_normal_of_isCyclic_of_exponentType_le`, `sylow_normal_of_card_eq_prime_mul_exponent_of_exponentType_le`, `sylow_eq_two_and_card_sylow_eq_three_of_not_normal`, `sylow_exists_unique_maximal_normal_of_card_sylow_eq_three` |
| Section 3 (Case 2 Hall & $2$-$3$ reductions) | `Papers/arxiv_2502_06400/HallReduction.lean` | `exists_normal_hall_piSubgroup_of_forall_sylow_normal`, `nonNormal_sylow_two_three_structure` |
| Section 3 (Case 1 & Case 2 classification) & Theorem 1 | `Papers/arxiv_2502_06400/MainTheorem.lean` | `isPGroup_maxPrimePowerFrobeniusQuotient_le_iff`, `maxPrimePowerFrobeniusQuotient_le_minPrime_iff` |
| Corollaries 1–3 (`\label{c1}`–`\label{c3}`) & witnesses | `Papers/arxiv_2502_06400/MainTheorem.lean` | `maxPrimePowerFrobeniusQuotient_le_iff_spectrum_eq`, `isCyclic_of_maxPrimePowerFrobeniusQuotient_lt`, `le_of_primePowerFrobeniusSpectrum_eq_pair`, `witness_dyadicThreeMetacyclic_prod_five`, `witness_dihedral_eight_sharp` |
| Section 3 (Case 2(ii) index-$3$ maximal subgroup note) | `Papers/arxiv_2502_06400/Errata.lean` | `dihedral_three_counterexample`, `exists_sylow_le_and_isNilpotent_of_index_three` |
| Paper root module | `Papers/arxiv_2502_06400.lean` | Re-exports `Defs`, `FamilyEvaluations`, `DyadicThreeMetacyclic`, `SylowBound`, `HallReduction`, `MainTheorem`, `Errata` |
