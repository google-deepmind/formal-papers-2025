# Infinitely Many Families of Distance-Optimal Binary Linear Codes with Respect to the Sphere Packing Bound

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hao Chen, Conghui Xie, and Cunsheng Ding, *Infinitely many families of distance-optimal binary linear codes with respect to the sphere packing bound* (`arXiv:2510.22259v1`, `binoptcode-10.25.tex`).

## Source & Attribution

- **Title**: *Infinitely many families of distance-optimal binary linear codes with respect to the sphere packing bound*
- **Author(s)**: Hao Chen, Conghui Xie, Cunsheng Ding
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2510.22259 (`arXiv:2510.22259v1`); arXiv cs.IT (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors is implied.

## Scope

Every theorem, lemma, corollary, explicit example, Table 1 threshold, and sphere-packing negative remark across Sections 1–9 of `arXiv:2510.22259v1` is formalized and proved in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Coding.bchCode`, `Coding.bchGenPoly`, `ZMod.IsCosetLeader`, `TauCeti.parityExtension`, `TauCeti.sphere_packing_bound`), with zero `sorry`s and zero unproved conditional hypotheses.

- Open conjectures from Sections 4–6 (`ConjTypeOneFiveOne`, `ConjTypeTwoThreeOne`, `ConjTypeThreeFiveOne`) and the yes/no research problem from Section 8 (Open Problem 8.4, `OpenProblemFour`) are stated as explicit `Prop` definitions, while the known parity cases proved via the Li–Li–Ding theorem (`rem_typeOne_five_one`, `rem_typeTwo_three_one`, `rem_typeThree_five_one`) are proved unconditionally.
- The remaining open-ended research questions in Section 8 (Open Problems 8.1–8.3, 8.5–8.6, asking to determine automorphism groups, $2$-designs, exact minimum distances for $\delta \ge 7$, dual minimum distances, and covering radii) are non-boolean research prompts rather than theorem claims.
- Minor typographical discrepancies in the Section 9 summary and intermediate proof lines of `arXiv:2510.22259v1` are recorded under `## Formalization Notes` below; every main lemma, theorem, example, and Table 1 row holds as stated.

## Formalization Notes

The main theorems, lemmas, examples, and Table 1 threshold values in `arXiv:2510.22259v1` (`binoptcode-10.25.tex`) hold as stated and are formalized directly. The following minor typographical discrepancies occur in the Section 9 summary and in two intermediate proof lines:

1. **Section 9 Summary (`\label{sec-summary}`, `binoptcode-10.25.tex:1226`, `arXiv:2510.22259v1`) — code length of $\mathcal{C}_{(2,n,6,0)}$**: The second bullet states that $\mathcal{C}_{(2,n,6,0)}$ with $n = (2^{2s}+1)(2^s-1)$ and $s \ge 8$ has parameters $[n+1, n-8s-1, 6]$. Because $\mathcal{C}_{(2,n,6,0)}$ is an unextended BCH code of ambient length $n \ne n+1$, its actual parameters are $[n, n-8s-1, 6]$, matching Theorem 4.6 (`\label{thm-one2-add}`, `binoptcode-10.25.tex:641`) and proved in `Papers.arxiv_2510_22259.thm_one2_add` (`Papers/arxiv_2510_22259/TypeOne.lean`).
2. **Section 9 Summary (`\label{sec-summary}`, `binoptcode-10.25.tex:1238`, `arXiv:2510.22259v1`) — lower bound on $s$ for $\overline{\mathcal{C}_{(2,n,5,1)}}$ with $n = (4^s-1)/3$**: The sixth bullet states that $\overline{\mathcal{C}_{(2,n,5,1)}}$ with $n = (4^s-1)/3$ has parameters $[n+1, n-4s, 6]$ for $s \ge 3$. For $s = 3$, $n = 21$ and $n - 4s = 9$, whereas the $2$-cyclotomic coset $C_3 = \{3, 6, 12\}$ modulo $21$ has cardinality $3 < 2s = 6$; consequently $\overline{\mathcal{C}_{(2,21,5,1)}}$ has dimension $21 - 6 - 3 = 12 \ne 9$ and parameters $[22, 12, 6]$, as stated in Example 6.11 (`binoptcode-10.25.tex:1066`) and witnessed under standard Lean axioms by `Papers.arxiv_2510_22259.typeThree_five_one_s3_dim_ne`, `Papers.arxiv_2510_22259.ex_typeThree_five_one_s3`, and `Papers.arxiv_2510_22259.exists_ex_typeThree_five_one_s3_galoisField` (`Papers/arxiv_2510_22259/TypeThree.lean`). The sharp dimension formula $n - 4s$ holds for $s \ge 4$ and sphere-packing distance-optimality holds for $s \ge 5$, matching Theorem 6.8 (`\label{thm-s61}`, `binoptcode-10.25.tex:1012`) and `Papers.arxiv_2510_22259.thm_s61`.
3. **Minor cross-reference and proof-notation slips (no change to theorem statements)**: In the proof of Theorem 6.2 (`\label{thm-five1}`, `binoptcode-10.25.tex:889,897`), the text writes $u = 3^s \ge 27$ for the substitution $u = 2^s \ge 16$ (formalized with $u = 2^s$ in `Papers.arxiv_2510_22259.thm_five1`); in the proof of Theorem 6.8 (`\label{thm-s61}`, `binoptcode-10.25.tex:1032`), $s \ge 4$ implies $n \ge 85$ rather than $n \ge 341$ (for which $n(n^2 - 54n - 31)/6 > 0$ already holds, formalized in `Papers.arxiv_2510_22259.thm_s61`); and in the Section 9 summary (`binoptcode-10.25.tex:1234`), the fifth bullet cites `\ref{thm-five1}` (Theorem 6.2) rather than `\ref{thm-five2}` (Theorem 6.5).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2510_22259.lean` | Root module re-exporting all 13 paper modules |
| `Papers/arxiv_2510_22259/Defs.lean` | Distance-optimality (`IsDistanceOptimal`), sphere-packing criterion, canonical `Coding.bchCode` coset-rep bridges, binary parity-extension bounds and dual weight distribution, Theorem 3.1 (BCH bound), Theorem 3.2 (Li–Li–Ding) |
| `Papers/arxiv_2510_22259/CodingTools.lean` | Lemma 3.3 (Aly–Klappenecker–Sarvepalli coset bound), bit-encoded `(ZMod 2)[X]` evaluation, binary residual-code bounds |
| `Papers/arxiv_2510_22259/BchEquiv.lean` | Minimum distance from exact weight distributions, BCH root-choice permutation invariance (via `Coding.isPermutationEquivalent_bchCode`), bit-polynomial minimal polynomials |
| `Papers/arxiv_2510_22259/SemiprimitiveWeights.lean` | Irreducible trace representation of `(C_{(2, n, 3, 1)})^⊥`, Frobenius trace polynomials, Type 1 length arithmetic |
| `Papers/arxiv_2510_22259/TypeOneDualWeights.lean` | Two-weight enumerator of `(C_{(2, n, 3, 1)})^⊥` for `n = (2^{2s} + 1)(2^s - 1)` |
| `Papers/arxiv_2510_22259/TypeOne.lean` | Section 4: `lem_sec3`, `thm_one1`, `thm_one2`, `thm_one2_add`, `thm_s31`, `ConjTypeOneFiveOne`, `rem_typeOne_five_one`, Examples 4.3, 4.4, 4.10, 4.11 (`s = 2, 3`) |
| `Papers/arxiv_2510_22259/TypeTwo.lean` | Section 5: `lem_sec4`, `thm_two1`, `ConjTypeTwoThreeOne`, `rem_typeTwo_three_one`, Examples 5.5, 5.6 (`s = 2, 3`) |
| `Papers/arxiv_2510_22259/TwentyOneResidual.lean` | Stages 1–4 of the `[21, 12, 5]_2` optimality proof (Example 6.11): residual Hamming code `ℋ_4`, dual weight symmetry, MacWilliams relation |
| `Papers/arxiv_2510_22259/TwentyOneCosets.lean` | Stage 5 of the `[21, 12, 5]_2` optimality proof: coordinate split and five odd coset representatives |
| `Papers/arxiv_2510_22259/TwentyOneOptimal.lean` | Stage 6 of the `[21, 12, 5]_2` optimality proof: `RM(2, 4)` polarization and nonexistence of `[21, 12, ≥ 6]_2` |
| `Papers/arxiv_2510_22259/TypeThreeDualWeights.lean` | Type 3 length arithmetic and two-weight enumerator of `(C_{(2, n, 3, 1)})^⊥` for `n = (4^s - 1) / 3` |
| `Papers/arxiv_2510_22259/TypeThree.lean` | Section 6 & Section 8 Open Problem 8.4: `lem_sec5`, `thm_five1`, `thm_five2`, `thm_s61`, `ConjTypeThreeFiveOne`, `rem_typeThree_five_one`, Examples 6.3, 6.4, 6.6, 6.7, 6.11, 6.12 (`s = 3, 4`), `OpenProblemFour` |
| `Papers/arxiv_2510_22259/ArbitraryDistance.lean` | Sections 7 & 9: `lem_secfinal`, threshold `s(ℓ, λ)`, `thm_infinite`, infinite-family corollary, Table 1 (`ℓ = 2..10`) with sharpness, sphere-packing negative remarks |

## Source Correspondence

| Source (`binoptcode-10.25.tex`) | Lean Declaration (`Papers.arxiv_2510_22259.*`) |
| :--- | :--- |
| Definition of distance-optimality (§1) | `IsDistanceOptimal`, `isDistanceOptimal_of_sphere_packing_bound` (`Defs.lean`) |
| Theorem 3.1 | `thm_bch_bound` (`Defs.lean`) |
| Theorem 3.2 | `thm_lld` (`Defs.lean`) |
| Lemma 3.3 | `lem_aks`, `lem_aks_of_two_le_orderOf` (`CodingTools.lean`) |
| Lemma 4.1 | `lem_sec3`, `lem_sec3_of_two_le` (`TypeOne.lean`) |
| Theorem 4.2 | `thm_one1`, `exists_isPrimitiveRoot_typeOne_galoisField` (`TypeOne.lean`) |
| Examples 4.3 & 4.4 (`s = 2, 3`) | `ex_typeOne_s2`, `exists_ex_typeOne_s2_galoisField`, `ex_typeOne_s3`, `exists_ex_typeOne_s3_galoisField` (`TypeOne.lean`) |
| Theorem 4.5 | `thm_one2` (`TypeOne.lean`) |
| Theorem 4.6 | `thm_one2_add` (`TypeOne.lean`) |
| Theorem 4.7 | `thm_s31` (`TypeOne.lean`) |
| Conjecture 4.8 & Remark 4.9 | `ConjTypeOneFiveOne`, `rem_typeOne_five_one` (`TypeOne.lean`) |
| Examples 4.10 & 4.11 (`s = 2, 3`) | `ex_typeOne_five_one_s2`, `exists_ex_typeOne_five_one_s2_galoisField`, `ex_typeOne_five_one_s3`, `exists_ex_typeOne_five_one_s3_galoisField` (`TypeOne.lean`) |
| Lemma 5.1 | `lem_sec4` (`TypeTwo.lean`) |
| Theorem 5.2 | `thm_two1`, `exists_isPrimitiveRoot_typeTwo_galoisField` (`TypeTwo.lean`) |
| Conjecture 5.3 & Remark 5.4 | `ConjTypeTwoThreeOne`, `rem_typeTwo_three_one` (`TypeTwo.lean`) |
| Examples 5.5 & 5.6 (`s = 2, 3`) | `example_typeTwo_s2`, `example_typeTwo_s2_galoisField`, `example_typeTwo_s3`, `example_typeTwo_s3_galoisField` (`TypeTwo.lean`) |
| Lemma 6.1 | `lem_sec5`, `lem_sec5_of_three_le` (`TypeThree.lean`) |
| Theorem 6.2 | `thm_five1`, `thm_five1_of_three_le` (`TypeThree.lean`) |
| Examples 6.3 & 6.4 (`s = 3, 4`) | `ex_typeThree_s3`, `exists_ex_typeThree_s3_galoisField`, `ex_typeThree_s4`, `exists_ex_typeThree_s4_galoisField` (`TypeThree.lean`) |
| Theorem 6.5 | `thm_five2`, `thm_five2_of_three_le` (`TypeThree.lean`) |
| Examples 6.6 & 6.7 (`s = 3, 4`) | `ex_typeThree_ext_s3`, `exists_ex_typeThree_ext_s3_galoisField`, `ex_typeThree_ext_s4`, `exists_ex_typeThree_ext_s4_galoisField` (`TypeThree.lean`) |
| Theorem 6.8 | `thm_s61`, `exists_isPrimitiveRoot_typeThree_galoisField` (`TypeThree.lean`) |
| Conjecture 6.9 & Remark 6.10 | `ConjTypeThreeFiveOne`, `rem_typeThree_five_one` (`TypeThree.lean`) |
| Examples 6.11 & 6.12 (`s = 3, 4`) | `ex_typeThree_five_one_s3`, `exists_ex_typeThree_five_one_s3_galoisField`, `ex_typeThree_five_one_s4`, `exists_ex_typeThree_five_one_s4_galoisField` (`TypeThree.lean`), `not_exists_binaryLinearCode_21_12_six`, `isDistanceOptimal_of_21_12_5` (`TwentyOneOptimal.lean`) |
| Lemma 7.1 | `lem_secfinal` (`ArbitraryDistance.lean`) |
| Theorem 7.2 | `thm_infinite`, `exists_infinite_family_distanceOptimal_of_odd_lam` (`ArbitraryDistance.lean`) |
| Table 1 (`\label{tab-one}`, `ℓ = 2..10`) | `tableOne_ell2`–`tableOne_ell10`, `tableOne_ell2_sharp`–`tableOne_ell10_sharp` (`ArbitraryDistance.lean`) |
| Section 8 Open Problem 8.4 | `OpenProblemFour` (`TypeThree.lean`) |
| Section 9 Sphere-Packing Negative Remarks | `hammingBallVolume_typeOne_le`, `hammingBallVolume_typeTwo_le`, `not_spherePacking_typeOne_bchCode`, `not_spherePacking_typeTwo_bchCode` (`ArbitraryDistance.lean`) |
