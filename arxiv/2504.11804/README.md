# Advanced MST3 Encryption Scheme Based on Generalized Suzuki 2-Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Gennady Khalimov and Yevgen Kotukh, *Advanced MST3 Encryption
scheme based on generalized Suzuki 2-groups* (`arXiv:2504.11804`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Advanced MST3 Encryption scheme based on generalized Suzuki 2-groups*
- **Author(s)**: Gennady Khalimov, Yevgen Kotukh
- **Copyright**: Copyright © 2025 Gennady Khalimov, Yevgen Kotukh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.11804 (`arXiv:2504.11804v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all mathematical constructions, algebraic identities, decryption
correctness proofs, security claims, and computational validations in `arXiv:2504.11804`:

1. **Generalized Suzuki 2-groups $A_l(n, \theta)$** (`GeneralizedSuzuki.lean`): full `Group`
   structure via truncated skew-polynomial multiplication in $R[t; \theta]/(t^{l+1})$, order
   $|A_l(\mathbb{F}_{2^n}, \theta)| = 2^{nl}$ and `IsPGroup 2`, characteristic-2 recursive inverse
   formula and explicit $l = 2, 4$ Frobenius formulas, filtration normality and left/right
   cancellation invariants, and the sharp center characterization
   $Z(A_l(\mathbb{F}_{2^n}, \mathrm{Frob})) = \{S(0, \dots, 0, c)\} \iff l \le n$.
2. **Covers, tame logarithmic signatures, and telescoping** (`LogSignature.lean`): little-endian
   mixed-radix encoding (`mixedRadixEquiv`), multiplicative and additive covers and tame
   logarithmic signatures (`Cover`, `TameLogSignature`, `AddCover`, `TameAddLogSignature`), and
   single- and multi-block chained conjugation-telescoping identities (`suffix_chained_conj_cancel`).
3. **Baseline MST3 scheme and sequential key-recovery attack** (`BasicScheme.lean`): shift map
   $f$ (and its exact homomorphism criterion $m \le 1$), key generation, encryption, and
   unconditional decryption correctness on the abelian normal subgroup $G_{m+1}$ of order
   $q^{l/2}$, together with coordinate-decoupling invariance and the $(l/2)q$ sequential
   brute-force attack.
4. **Proposed full-group MST3 scheme, security analysis, and `CslibFrontier` PKE bridge**
   (`ProposedScheme.lean`): key generation on $A_l(R, \theta)$, full-group encryption
   $(y_1, y_2, y_3) = (\alpha'(\pi(R)) \cdot x, \gamma'(R), \alpha'(R))$, iterative key-peeling
   decryption correctness under both right-cancellation (`D · y₃⁻¹`) and left-cancellation
   (`y₃⁻¹ · D`), unconditional ciphertext injectivity, Attacks 1–4 sensitivity, first-coordinate
   coupling, key-space / non-central chaining-space cardinalities, and canonical instantiation of
   `Cslib.Crypto.Protocols.ExplicitCoinPKE` proving `DeltaCorrect 0` and
   `GammaSpread (n * l : ℝ)`.
5. **Concrete computable field $\mathbb{F}_{2^7}$ (`GF128.lean`) and computational validation on
   $A_4(7, \mathrm{Frob})$ (`ComputationalValidation.lean`)**: computable field `GF128` proved
   isomorphic to `AdjoinRoot (X ^ 7 + X ^ 3 + 1)` and `GaloisField 2 7`, kernel verification of
   every Table 1 bit-vector and power representation, explicit echelon inversions proving
   bijectivity of all four Table 1 tame logarithmic signatures $\beta_1, \dots, \beta_4$,
   verification of Steps 5–16 group products and recovery vectors, and unconditional non-degenerate
   key-pair witnesses for both the proposed and basic schemes.

## Module Map & Source Correspondence

| Source section (`paper.md`) | Lean module | Main declarations (`Papers.arxiv_2504_11804.*`) |
| :--- | :--- | :--- |
| *BASIC APPROACH*: $A_l(n, \theta)$, group law, order, $l = 2$, inverse (`paper.md:34-54`) | `GeneralizedSuzuki.lean` | `GenSuzuki`, `GenSuzuki.instGroup`, `GenSuzuki.card_eq`, `GenSuzuki.card_galoisField_two`, `GenSuzuki.isPGroup_two_galoisField`, `GenSuzuki.inv_coords_charTwo`, `GenSuzuki.mul_coords_two` |
| *BASIC APPROACH*: center $Z(G)$ & non-abelianness (`paper.md:55-61`) | `GeneralizedSuzuki.lean` | `GenSuzuki.lastCoordSubgroup_le_center`, `GenSuzuki.exists_not_comm_of_ne_id`, `GenSuzuki.center_eq_lastCoordSubgroup_iff`, `GenSuzuki.center_galoisField_frobenius_iff`, `GenSuzuki.abelian_genSuzuki_f2`, `GenSuzuki.center_strictly_larger_f4_l3` |
| *BASIC APPROACH*: covers, tame logarithmic signatures, mixed-radix (`paper.md:29-33,274`) | `LogSignature.lean` | `mixedRadixEquiv`, `mixedRadixEncode_three`, `Cover`, `TameLogSignature`, `AddCover`, `TameAddLogSignature`, `list_prod_conj_telescope`, `suffix_chained_conj_cancel` |
| *BASIC APPROACH*: Steps 1–9 basic MST3 & sequential attack (`paper.md:62-139`) | `BasicScheme.lean` | `shiftMap`, `shiftMap_isHom_iff`, `shiftMap_not_mul_of_two_le`, `BasicKeyPair`, `basicEncrypt`, `basicDecrypt`, `basicDecrypt_correct`, `BasicKeyPair.basic_peeled_coord_eq`, `basicSequentialAttack`, `basicSequentialAttack_correct`, `basicSequentialAttack_totalQueries`, `basicMessageSpace_card` |
| *PROPOSED APPROACH*: Steps 1–10 full-group MST3 (`paper.md:140-212`) | `ProposedScheme.lean` | `ProposedKeyPair`, `ProposedCiphertext`, `proposedEncrypt`, `proposedDecryptRight`, `proposedDecryptLeft`, `ProposedKeyPair.proposed_step_invariant_right`, `ProposedKeyPair.proposed_step_invariant_left`, `proposedDecryptRight_correct`, `proposedDecryptLeft_correct`, `proposed_y2_y3_injective`, `proposedEncrypt_injective` |
| *SECURITY ANALYSIS* & *CONCLUSION*: Attacks 1–4 (`paper.md:397-416`) | `ProposedScheme.lean` | `attack1_sensitivity`, `attack2_sensitivity`, `attack3_sensitivity`, `attack_first_coord_coupling`, `proposedKeySpace_card`, `attack4_noncentral_card`, `security_complexity_improvement`, `proposedExplicitCoinPKE`, `proposedExplicitCoinPKE_deltaCorrect_zero`, `proposedExplicitCoinPKE_gammaSpread` |
| *COMPUTATIONAL VALIDATION*: $l = 4$ formulas, $\mathbb{F}_{2^7}$, Table 1, Steps 5–17 (`paper.md:213-396`) | `GeneralizedSuzuki.lean`, `GF128.lean`, `ComputationalValidation.lean` | `GenSuzuki.mul_coords_four_frobenius`, `GenSuzuki.inv_coords_four_frobenius`, `GF128`, `irreducible_poly7`, `GF128.nonempty_ringEquiv_galoisField`, `table1_power_checks`, `tableBeta₁`–`tableBeta₄`, `validation_step5_mixedRadix`, `validation_beta_eval_and_factor`, `validation_y2_and_peeling`, `validation_DStar_left_cancel`, `validationKeyPair_nonvacuity`, `basicKeyPair_nonvacuity` |

## Formalization Notes

All notes below target `paper.md` (`arXiv:2504.11804`) and are
accompanied by compiling proofs under standard Lean axioms.

1. **Exact center condition for $A_l(n, \theta)$ (`paper.md:34-58`)**: The paper states that for
   $q = 2^n$ ($n > 0$), positive $l$, and Frobenius automorphism $\theta(x) = x^2$, the group
   $A_l(n, \theta)$ is non-abelian with center $Z(G) = \{S(0, \dots, 0, c) \mid c \in F_q\}$.
   Over a field $F$ with endomorphism $\theta$, we prove the sharp characterization
   `Papers.arxiv_2504_11804.GenSuzuki.center_eq_lastCoordSubgroup_iff` showing
   $Z(A_l(F, \theta)) = \{S(0, \dots, 0, c)\}$ if and only if $\theta^m \ne \mathrm{id}_F$ for
   all $1 \le m < l$. For Frobenius on $\mathbb{F}_{2^n}$ (`center_galoisField_frobenius_iff`),
   this holds if and only if $l \le n$. Concrete boundary counterexamples are proved in
   `Papers.arxiv_2504_11804.GenSuzuki.abelian_genSuzuki_f2` ($n = 1, l = 2$, where
   $A_2(1, \mathrm{Frob})$ is abelian) and
   `Papers.arxiv_2504_11804.GenSuzuki.center_strictly_larger_f4_l3` ($n = 2, l = 3$, where
   $A_3(2, \mathrm{Frob})$ is non-abelian yet $S(0, 1, 0)$ is central because $\theta^2 =
   \mathrm{id}$ on $\mathbb{F}_4$).
2. **Shift map $f$ and message subgroup $G_{l/2+1}$ in the basic scheme (`paper.md:71-79,138`)**:
   Step 4 describes $f(S(a_1, \dots, a_{2m})) = S(0, \dots, 0, a_1, \dots, a_m)$ as a group
   homomorphism. In `Papers.arxiv_2504_11804.shiftMap_isHom_iff` and
   `Papers.arxiv_2504_11804.shiftMap_not_mul_of_two_le`, we prove that $f$ is multiplicative
   if and only if $m \le 1$ ($l \le 2$), failing at `a = b = S(1, 0, ..., 0)` for every $m \ge 2$
   over any nontrivial ring. Nonetheless, the basic scheme's iterative decryption remains
   unconditionally correct for all $m$ (`Papers.arxiv_2504_11804.basicDecrypt_correct`) because
   only the leading non-vanishing coordinate of the peeled ciphertext is used at each step.
   Likewise, the message space $G_{m+1} = \{S(0, \dots, 0, x_{m+1}, \dots, x_{2m})\}$ of order
   $q^m = q^{l/2}$ (`basicMessageSpace_card`) is an abelian normal subgroup
   (`filtrationSubgroup_normal`, `commute_of_mem_filtration_half`) rather than the center $Z(G)$
   when $l \ge 4$ and $\mathrm{ord}(\theta) \ge l$ (coinciding with $Z(G)$ at $l = 2$).
3. **Intermediate display coordinates and cancellation side in the proposed scheme
   (`paper.md:171,187-189,205-207,307,331-332,354-355,377-378`)**: In the informal display
   equations of Steps 7–9, the first coordinate of $D^{(1)}$ omits the $k \ge 2$ cover terms and
   the first coordinate of $D^{(2)}$ is printed as `0`. The exact coordinate identities are proved
   in `Papers.arxiv_2504_11804.ProposedKeyPair.D1_first_coord_eq` and
   `Papers.arxiv_2504_11804.ProposedKeyPair.D2_first_coord_eq`, with non-zero discrepancy
   witnesses inside `Papers.arxiv_2504_11804.validationKeyPair_nonvacuity` (agreeing with
   `paper.md:331`, where $(D^{(2)})_1 = \alpha^{27} = (y_3^{(1)})_1 \ne 0$). Moreover, while
   Steps 8–9 write right-cancellation $D^{(k)} (y_3^{(k-1)})^{-1}$, the computational validation
   values in Steps 9, 11, 13, 15 match left-cancellation $(y_3^{(k-1)})^{-1} D^{(k)}$ exactly
   (`Papers.arxiv_2504_11804.validation_DStar_left_cancel`). Both cancellation orders satisfy
   the exact filtration invariant and recover $R$ and $x$ unconditionally
   (`proposedDecryptRight_correct`, `proposedDecryptLeft_correct`).
4. **Field size in the computational validation (`paper.md:215,231-395`)**: The opening sentence
   of *COMPUTATIONAL VALIDATION OF PROPOSED APPROACH* (`paper.md:215`) prints $q = 2^{10}$,
   whereas Table 1 (`paper.md:233-266`) and Steps 5–17 (`paper.md:274-395`) use 7-bit vectors,
   block types of product $4 \cdot 4 \cdot 8 = 128 = 2^7$, and a primitive element $\alpha$
   satisfying $\alpha^7 + \alpha^3 + 1 = 0$ (multiplicative order $127$). Formalizing over
   $\mathbb{F}_{2^7} = \mathbb{F}_2[X]/(X^7 + X^3 + 1)$ (`GF128`, proven isomorphic to
   `GaloisField 2 7`) matches every bit vector, power of $\alpha$, signature evaluation, and group
   product in Table 1 and Steps 5–16 (`table1_power_checks`, `validation_step5_mixedRadix`,
   `validation_beta_eval_and_factor`, `validation_y2_and_peeling`, `validation_DStar_left_cancel`).
5. **Single-component vs. joint sensitivity in Attacks 2–3 (`paper.md:404-409`)**: Modifying a
   single randomness block $R_k$ strictly changes $y_2$ (resp. $y_3$) whenever the individual
   block evaluation $\gamma_k'(R_k)$ (resp. $\alpha_k'(R_k)$) changes (`attack2_sensitivity`,
   `attack3_sensitivity`), while the pair $(y_2, y_3)$ is unconditionally injective in the full
   randomness tuple $R$ even for arbitrary non-injective covers (`proposed_y2_y3_injective`,
   yielding `GammaSpread (n * l : ℝ)` in `proposedExplicitCoinPKE_gammaSpread`).
