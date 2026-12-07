# Adjoint and Duality for Rank-Metric Codes in a Skew Polynomial Framework (`arXiv:2511.05084v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Adjoint and duality for rank-metric codes in a skew polynomial framework*
by José Gómez-Torrecillas, F. J. Lobillo, Gabriel Navarro, and Paolo Santonastaso (`arXiv:2511.05084v1`).

## Source & Attribution

- **Title**: *Adjoint and duality for rank-metric codes in a skew polynomial framework*
- **Author(s)**: José Gómez-Torrecillas, F. J. Lobillo, Gabriel Navarro, Paolo Santonastaso
- **Copyright**: Copyright © 2025 José Gómez-Torrecillas, F. J. Lobillo, Gabriel Navarro, Paolo Santonastaso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.05084 (`arXiv:2511.05084v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Inventory

All Lean declarations reside strictly inside `namespace Papers.arxiv_2511_05084`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, and exported through `Papers/arxiv-2511.05084.lean`:

- `Papers/arxiv-2511.05084/SkewQuotient.lean`: Section 2 quotients $R_F = R / R F(x^n)$, center $E_F \cong \mathbb{F}_q[y]/(F(y))$, simplicity and Wedderburn–Artin matrix isomorphism $R_F \cong M_n(E_F)$, and Section 3 monic reciprocal polynomials $\hat{F}(y)$.
- `Papers/arxiv-2511.05084/RankMetricBasics.lean`: Rank-distance metric, Singleton bound, adjoint code $C^\top$, rank-metric bilinear form $\langle -,- \rangle_{\mathrm{rk}}$ and dual code $C^\perp$, Delsarte's MRD duality theorem, and code equivalence.
- `Papers/arxiv-2511.05084/AdjointAndFrobenius.lean`: Section 3 skew-polynomial anti-isomorphism $\Theta : R_F \to R_{\hat{F}}$ and matrix transposition correspondence (`transposeAlgEquiv`), and Section 4 Frobenius algebra structures on $R_F$ and $M_n(E_F)$ with bilinear-form correspondence (`exists_unit_frobBilin_eq`).
- `Papers/arxiv-2511.05084/IdealisersAndCentres.lean`: Lemma 5.3 (representation independence up to code equivalence) and Subsection 5.1 idealisers $\mathcal{I}_\ell(C), \mathcal{I}_r(C)$, centraliser $\mathrm{Cen}(C)$, centre $Z(C)$, $\mathrm{Cen}(C)$ as a field and $\mathrm{Cen}(C) \cong \mathbb{F}$ for $d(C) < n$, and code-equivalence invariance of nuclear parameters.
- `Papers/arxiv-2511.05084/SkewRankCodes.lean`: Definitions of Sheekey codes $S_{n,s,k}(\eta,\rho,F)$ and LSS codes $D_{n,s,k}(\gamma,F)$, fixed subfields, cardinalities, and right-GCD rank formula.
- `Papers/arxiv-2511.05084/MRDConstructions.lean`: Minimum distance and MRD property for Sheekey codes (Theorem 5.4) and LSS codes (Theorem 5.5).
- `Papers/arxiv-2511.05084/AdjointAndDualCodes.lean`: Explicit determination of adjoint and dual codes of $S_{n,s,k}(\eta,\rho,F)$ and $D_{n,s,k}(\gamma,F)$ (Propositions 5.8 and 5.9).
- `Papers/arxiv-2511.05084/LSSNuclearParams.lean`: Nuclear parameters of LSS codes for $1 \le k \le n/2$ (Theorem 5.17) and $1 \le k < n$ (Theorem 5.19), with joint non-vacuity witness `nonvacuity_lssCode_nuclearParameters`.
- `Papers/arxiv-2511.05084/LSSCounterexamples.lean`: Concrete finite-field boundary counterexamples (`counterexample_prop58_II_gamma_zero`, `counterexample_prop59_II_gamma_zero`, `counterexample_prop59_II_proof_step`, `counterexample_final_thm2_even_q`) and joint non-vacuity witnesses (`nonvacuity_prop58_II_lssCode`, `nonvacuity_prop59_II_lssCode`).
- `Papers/arxiv-2511.05084/SheekeyNuclearHelpers.lean`: Finite-field Frobenius-power, fixed-subfield, and skew-quotient transfer lemmas.
- `Papers/arxiv-2511.05084/SheekeyIdealisers.lean`: Idealiser, centraliser, and dual-norm lemmas for Sheekey codes.
- `Papers/arxiv-2511.05084/SheekeyNuclearParams.lean`: Nuclear parameters of Sheekey codes for $1 \le k \le n/2$ (Theorem 5.16, covering $\eta = 0$ and $\eta \neq 0$, plus the $j = 1$ specialization).
- `Papers/arxiv-2511.05084/SheekeyNuclearGtHalf.lean`: Nuclear parameters of Sheekey codes for $n/2 < k \le n - 1$ (Theorem 5.18) and combined Theorems 5.16 & 5.18 (`sheekeyCode_nuclearParameters`), with joint non-vacuity witness `nonvacuity_sheekeyCode_nuclearParameters`.
- `Papers/arxiv-2511.05084/SheekeyCounterexamples.lean`: Concrete finite-field boundary counterexamples for Theorems 5.16 and 5.18 (`counterexample_thm516_missing_mrd`, `counterexample_thm516_missing_j`, `counterexample_thm518_s_one_k_sub_one`).
- `Papers/arxiv-2511.05084/NewMRDCodes.lean`: Final Theorem (`newmain.tex:1087-1094`) showing $S_{n,s,k}(0,\rho,F)$ (`sheekeyCode_new_mrd_gt_half`) and $D_{n,s,k}(\gamma,F)$ under odd $q$ and even $n$ (`lssCode_new_mrd_gt_half`, `exists_lssCode_nonSquare_param`) produce MRD codes for $n/2 < k \le n - 1$ whose nuclear parameters do not appear in Families I–V of Table 1 (`IsKnownTable1NuclearParams`).

## Paper-to-Lean Correspondence

| Paper Item (`newmain.tex`) | Primary Lean Declarations (`Papers.arxiv_2511_05084.*`) |
| --- | --- |
| §2 $R_F = R / R F(x^n)$, $E_F \cong \mathbb{F}_{q^s}$, $R_F \cong M_n(E_F)$ | `SkewQuotRing`, `CenterSubalgebra`, `centerAlgEquivAdjoinRoot`, `exists_algEquiv_matrix_skewQuot` |
| Lemma 3.1 (`lm:inverseofx`) | `exists_central_inv_X_pow` |
| Proposition 3.2 (`prop:howtoextend`) | `oreLift`, `oreLift_C`, `oreLift_X`, `oreLift_unique`, `oreLift_apply` |
| Lemma 3.3 (`lm:RinRFopp`) | `psiToOpp`, `psiToOpp_surjective`, `psiToOpp_centralSkewPoly` |
| Theorem 3.4 (`th:antiwithreciprocal`) | `thetaRingEquivOpp`, `thetaAlgEquivOpp` |
| Proposition 3.5 (`prop:inverseTheta`) | `thetaRingEquivOpp_symm_eq` |
| Definition 3.6 (`def:adjoint`) | `adjointElem`, `adjointElem_eq_mul_z` |
| Theorem 3.7 (`th:transposequotient`) | `transposeAlgEquiv`, `transposeAlgEquiv_adjointElem`, `exists_conj_transpose_eq` |
| Proposition 4.1 (`th:bilinearformonRF`) | `skewQuotFrobFunc`, `isFrobeniusFunctional_skewQuotFrobFunc`, `skewQuotFrobBilin` |
| Theorem 4.2 (`th:correspondencebilinear`) | `exists_unit_frobBilin_eq` |
| §5 Definitions (`eq:bilinearrank`, `eq:equivalencecode`) | `adjointCode`, `dualCode`, `rankMetricBilin`, `IsCodeEquiv`, `minRankDist_dualAddSubgroup_of_isMRD` |
| Lemma 5.3 (`lm:indipendencerepresentation`) | `isCodeEquiv_image_algEquiv` |
| Theorem 5.4 (`eq:johncodes`, Sheekey 2020 Thm 7) | `sheekeyCode`, `finrank_sheekeyCodeSubmodule`, `sheekeyCode_minRankDist`, `sheekeyCode_isMRDCode` |
| Theorem 5.5 (`eq:finiteextensiontrombzhou`, LSS 2025 Thm 6.1) | `lssCode`, `finrank_lssCodeSubmodule`, `lssCode_minRankDist`, `lssCode_isMRDCode` |
| Proposition 5.8 (`prop:determinantionadjoint`) | `isCodeEquiv_adjointCode_sheekeyCode`, `isCodeEquiv_adjointCode_sheekeyCode_zero`, `isCodeEquiv_adjointCode_lssCode` (sharp $\gamma \neq 0$) |
| Proposition 5.9 (`prop:determinantiondual`) | `isCodeEquiv_dualCode_sheekeyCode`, `isCodeEquiv_dualCode_lssCode` (sharp $\gamma \neq 0$) |
| §5.1 Idealisers, Centraliser, Centre | `leftIdealiser`, `rightIdealiser`, `centraliser`, `codeCentre` |
| Proposition 5.12 (`prop:centraliserisfield`) | `centraliser_contains_field`, `isField_centraliser_of_isMRD` |
| Theorem 5.13 (`cor:centraliserisfieldMRD`) | `centraliserAlgEquivOfIsMRD` |
| Proposition 5.15 (`prop:idequiv`) | `card_leftIdealiser_eq_of_isCodeEquiv`, `card_rightIdealiser_eq_of_isCodeEquiv`, `card_centraliser_eq_of_isCodeEquiv`, `card_codeCentre_eq_of_isCodeEquiv`, `nuclearParameters_eq_of_isCodeEquiv` |
| Theorem 5.16 (`th:parconstrsheekey`) | `sheekeyCode_zero_nuclearParameters_le_half`, `sheekeyCode_nuclearParameters_le_half`, `sheekeyCode_nuclearParameters_le_half_j_one` |
| Theorem 5.17 (`th:parametersextensiontrombetti`) | `lssCode_nuclearParameters_le_half` |
| Theorem 5.18 (`th:parconstrsheekey2`) | `sheekeyCode_zero_nuclearParameters_gt_half`, `sheekeyCode_nuclearParameters_gt_half`, `sheekeyCode_nuclearParameters` |
| Theorem 5.19 (`th:parametersextensiontrombetti2`) | `lssCode_nuclearParameters`, `nuclearParameters_lssCode` |
| Final Theorem (`newmain.tex:1087-1094`) | `sheekeyCode_new_mrd_gt_half`, `lssCode_new_mrd_gt_half`, `exists_lssCode_nonSquare_param` |

## Formalization Notes

During formalization of `arXiv:2511.05084v1`, several boundary hypotheses and exponent details omitted or imprecisely stated in the source text were identified, verified via explicit finite-field counterexamples under standard Lean axioms, and sharply repaired with all downstream proofs carried through:

1. **Proposition 5.8 Part II (`prop:determinantionadjoint`, `newmain.tex:632-635`)**: The statement writes the adjoint target as $D_{n,s,k}(\sigma^{s(n-k)}(1/\gamma), \hat{F})$ without explicitly stating $\gamma \neq 0$. At $\gamma = 0$, the Lean formalization verifies in `Papers.arxiv_2511_05084.counterexample_prop58_II_gamma_zero` (for $q = 3, n = 4, s = 1, k = 2$) that the adjoint of $D_{n,s,k}(0, F)$ is not code-equivalent to $D_{n,s,k}(0, \hat{F})$ (nor to any code using totalized $0^{-1} = 0$). Adding the sharp hypothesis `hγ : γ ≠ 0` restores the claim (`Papers.arxiv_2511_05084.isCodeEquiv_adjointCode_lssCode`, witnessed non-vacuously by `Papers.arxiv_2511_05084.nonvacuity_prop58_II_lssCode`).
2. **Proposition 5.9 Part II (`prop:determinantiondual`, `newmain.tex:723-726`, proof at `newmain.tex:784-792`)**:
   - The statement omits $\gamma \neq 0$, and fails at $\gamma = 0$ (`Papers.arxiv_2511_05084.counterexample_prop59_II_gamma_zero`, at $q = 3, n = 2, s = 2, k = 1$).
   - Moreover, even for $\gamma \neq 0$, the proof step at `newmain.tex:788-790` claiming that elements $a_0'\gamma\zeta + \sum_{i=1}^{s(n-k)-1} a_i x^i + a_0'' \zeta x^{s(n-k)}$ with independent $a_0', a_0'' \in \mathbb{F}_{q^{n/2}}$ lie in $D^\perp$ (and factor as $\zeta \gamma D_{n,s,n-k}(1/\gamma, F)$) fails when $a_0'' \neq 0$ with $a_0' \neq a_0''$—for instance, at $a_0' = 0, a_0'' = 1$ in `Papers.arxiv_2511_05084.counterexample_prop59_II_proof_step`, where $a_0'\gamma\zeta$ pairs to zero with $a_0'$-terms while $a_0''\zeta x^{s(n-k)}$ fails orthogonality with $\gamma a_0'' x^{sk} \in D$.
   - Adding `hγ : γ ≠ 0` and completing the orthogonality/cardinality proof directly via the Frobenius bilinear form establishes the sharp statement (`Papers.arxiv_2511_05084.isCodeEquiv_dualCode_lssCode`, witnessed non-vacuously by `Papers.arxiv_2511_05084.nonvacuity_prop59_II_lssCode`).
3. **Theorem 5.16 (`th:parconstrsheekey`, `newmain.tex:928-937`)**:
   - When $\eta \neq 0$, the statement omits Sheekey's MRD norm hypothesis $N_{\mathbb{F}_{q^n}/\mathbb{K}}(\eta) N_{\mathbb{F}_q/\mathbb{K}}((-1)^{sk(n-1)} F_0^k) \neq 1$ from Theorem 5.4 (`eq:johncodes`). Without this hypothesis, $\mathcal{I}_\ell(C')$ need not even be a field (it can contain a nonzero nilpotent element; verified in `Papers.arxiv_2511_05084.counterexample_thm516_missing_mrd`).
   - When $\sigma(y) = y^{p^{ej}}$ with $\gcd(j, n) = 1$ and $j \neq 1$, the stated right-idealiser field order $\mathbb{F}_{p^{(ne, ske - h)}}$ omits the factor $j$; the exact exponent is $\gcd(ne, skej - h)$ (verified in `Papers.arxiv_2511_05084.counterexample_thm516_missing_j` at $p = 3, e = 1, n = 3, s = 2, k = 1, j = 2, h = 2$).
   - Both sharp forms—for $\eta = 0$ (`Papers.arxiv_2511_05084.sheekeyCode_zero_nuclearParameters_le_half`, where no norm condition is needed) and for $\eta \neq 0$ (`Papers.arxiv_2511_05084.sheekeyCode_nuclearParameters_le_half`, plus the $j = 1$ specialization `Papers.arxiv_2511_05084.sheekeyCode_nuclearParameters_le_half_j_one`)—are proved in full.
4. **Theorem 5.18 (`th:parconstrsheekey2`, `newmain.tex:956-965`)**:
   - In addition to the MRD norm condition and the $j$-factor in $\mathcal{I}_r(C')$ inherited from Theorem 5.16, the proof reduces to the dual code $S_{n,s,n-k}(\dots)$ via Theorem 5.16 (`th:parconstrsheekey`), which requires $s(n - k) > 1$. When $s = 1$ and $k = n - 1$, $s(n - k) = 1$ and the stated formula for $\mathcal{I}_\ell(C')$ fails even under the MRD norm condition and $j = 1$ (`Papers.arxiv_2511_05084.counterexample_thm518_s_one_k_sub_one` at $q = 4, n = 3, s = 1, k = 2$).
   - Adding the sharp hypothesis `1 < F_poly.natDegree * (Module.finrank F L - k)` (together with the MRD norm condition and $j$-factor) yields the full theorem (`Papers.arxiv_2511_05084.sheekeyCode_zero_nuclearParameters_gt_half`, `Papers.arxiv_2511_05084.sheekeyCode_nuclearParameters_gt_half`, `Papers.arxiv_2511_05084.sheekeyCode_nuclearParameters`, witnessed jointly by `Papers.arxiv_2511_05084.nonvacuity_sheekeyCode_nuclearParameters`).
5. **Final Theorem Part 2 (`newmain.tex:1090`)**:
   - The statement omits the standing hypotheses from Theorem 5.5 (`eq:finiteextensiontrombzhou`) and Table 1 row VIII that $q$ is odd and $n$ is even (and that $\gamma$ satisfies the non-square norm condition). In characteristic $2$, $D_{n,s,k}(\gamma, F)$ fails to be an MRD code for every $\gamma \in \mathbb{F}_{q^n}$ (`Papers.arxiv_2511_05084.counterexample_final_thm2_even_q` at $q = 2, n = 4, s = 3, k = 3$).
   - Under the sharp hypotheses `Odd (Fintype.card F)` and `Even (Module.finrank F L)` (with existence of a valid $\gamma$ proved in `Papers.arxiv_2511_05084.exists_lssCode_nonSquare_param`), both Part 1 (`Papers.arxiv_2511_05084.sheekeyCode_new_mrd_gt_half`) and Part 2 (`Papers.arxiv_2511_05084.lssCode_new_mrd_gt_half`) hold in full.
