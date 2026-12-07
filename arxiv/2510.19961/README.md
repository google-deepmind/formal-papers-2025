# Loops with Squares in Two Nuclei (`arxiv-2510.19961`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Kinyon and J. D. Phillips, *Loops with squares in two nuclei* (`arXiv:2510.19961v2`, `two_nuclei.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the canonical `PaperLib.Algebra.Loop` carriers (`Quasigroup`, `Loop`, `Loop.leftNucleus`, `Loop.midNucleus`, `Loop.rightNucleus`, `Loop.nucleus`, `Loop.center`, `Loop.mulGroup`, `Loop.innerMappingGroup`, `Loop.IsNormalSubloop`, `Loop.Quotient`).

## Source & Attribution

- **Title**: *Loops with squares in two nuclei*
- **Author(s)**: Michael Kinyon, J. D. Phillips
- **Copyright**: Copyright © 2025 Michael Kinyon, J. D. Phillips (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.19961 (`arXiv:2510.19961v2`); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, and finite separating example compiled in `two_nuclei.tex` (Sections 1–7) is formalized in `namespace Papers.arxiv_2510_19961` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no custom axioms and no open conjectures assumed. Three open problems posed in Section 5 (`two_nuclei.tex:737–739`, `two_nuclei.tex:757–759`, `two_nuclei.tex:798–800`) remain open questions and are not claimed as theorems. Three localized typographic or remark-level discrepancies in the source TeX (with compiled Lean counterexamples and repaired statements) are documented under `## Formalization Notes` below.

## Formalization Notes

Every numbered proposition, lemma, theorem, and corollary in Michael Kinyon and J. D. Phillips, *Loops with squares in two nuclei* (`arXiv:2510.19961v2`, `two_nuclei.tex`), holds as stated and is proved under standard Lean axioms. The following three localized typographic and remark-level discrepancies in `arXiv:2510.19961v2` have compiled Lean witnesses and repaired formulations:

1. **Right-inverse order in the AAIP characterization (`two_nuclei.tex:250`, `arXiv:2510.19961v2`)**:
   - In Section 2, `(AAIP)` states the antiautomorphic inverse property (AAIP) as `(xy)^\ell = y^\ell x^\ell` "or equivalently, `(xy)^r = x^r y^r`". The right-hand identity `(xy)^r = x^r y^r` is the automorphic inverse property (AIP) rather than AAIP, which reverses factor order as `(xy)^r = y^r x^r`.
   - `Papers.arxiv_2510_19961.permFin3_hasAAIP` and `Papers.arxiv_2510_19961.permFin3_not_rightInv_mul_same_order` (`Basics.lean`) prove that `Equiv.Perm (Fin 3)` satisfies AAIP while failing `(xy)^r = x^r y^r`, while `Papers.arxiv_2510_19961.Ex2AIP5.hasAIP` and `Papers.arxiv_2510_19961.Ex2AIP5.not_hasAAIP` (`Basics.lean`) witness the converse separation. `Papers.arxiv_2510_19961.hasAAIP_iff_rightInv` proves the corrected equivalence `Loop.HasAAIP Q ↔ ∀ x y : Q, Loop.rightInv (x * y) = Loop.rightInv y * Loop.rightInv x`.

2. **Omitted inverse exponent in the proof of Theorem 3.4(2) (`two_nuclei.tex:399`, `arXiv:2510.19961v2`)**:
   - In Section 3, applying Lemma 3.3 to `(R_{a^r}^{-1}, L_a^{-1}, \mathrm{id}_Q) \in \mathrm{Atp}(Q, \cdot)`, the proof displays `(\mathrm{id}_Q, \lambda L_a^{-1} \rho, R_{a^r}) \in \mathrm{Atp}(Q, \circ)`, omitting the inverse exponent on `R_{a^r}^{-1}` (which equals `R_a^\circ`).
   - `Papers.arxiv_2510_19961.zmod3_iso_atp_proof_typo` (`Isostrophe.lean`) proves on `Multiplicative (ZMod 3)` with `a = Multiplicative.ofAdd 1 ∈ Loop.midNucleus Q` that the triple with `R_{a^r}` is not an autotopism of `RightIsostrophe Q`, while the corrected triple with `R_{a^r}^{-1}` is an autotopism. Theorem 3.4(2) itself holds verbatim and is proved in `Papers.arxiv_2510_19961.rightNucleus_rightIsostrophe` and `Papers.arxiv_2510_19961.midNucleus_rightIsostrophe`.

3. **Central squares versus AIP / endomorphic squaring for left C loops (`two_nuclei.tex:922`, `arXiv:2510.19961v2`)**:
   - In Section 7, the prose introducing Theorem 7.5 states that by Theorem 5.4, left C loops with central squares can also be described as AIP left C loops or as left C loops with endomorphic squaring. In fact, for loops with squares in two nuclei (in particular, left C loops), AIP and endomorphic squaring are equivalent and strictly imply central squares, whereas central squares alone do not imply AIP or endomorphic squaring (as already noted for the dihedral group of order `8` in Section 6, `two_nuclei.tex:848–849`).
   - `Papers.arxiv_2510_19961.dihedral4_leftCLoop_centralSquares_not_hasAIP` and `Papers.arxiv_2510_19961.dihedral4_leftCLoop_centralSquares_not_isSqEndo` (`LeftC.lean`, building on `Decomposition.lean`) prove that `DihedralGroup 4` is a left C loop (indeed a C loop) with central squares satisfying neither AIP nor endomorphic squaring. The equivalence of AIP and endomorphic squaring for left C loops and the implication to central squares are proved in `Papers.arxiv_2510_19961.IsLeftCLoop.hasAIP_iff_isSqEndo`, `Papers.arxiv_2510_19961.IsLeftCLoop.hasCentralizingSqEndo_of_hasAIP`, and `Papers.arxiv_2510_19961.IsLeftCLoop.hasCentralizingSqEndo_of_isSqEndo`; Theorem 7.5 explicitly assumes AIP and holds as stated (`Papers.arxiv_2510_19961.decompMulEquiv_of_isLeftCLoop_hasAIP`).

## Module Map

| Module | Paper Section | Main Contents |
|---|---|---|
| [`Papers/arxiv-2510.19961.lean`](Papers/arxiv_2510_19961/) | Umbrella | Re-exports all six modules below. |
| [`Basics.lean`](Papers/arxiv_2510_19961/Basics.lean) | §§1–2 | `Subloop`, `MulOpposite` transfer lemmas, Bol–Moufang varieties (`HasLeftNuclearSquares`, `HasMidNuclearSquares`, `HasRightNuclearSquares`, `HasNuclearSquares`, `HasCommutingSquares`, `HasCentralSquares`, `IsLeftCLoop`, `IsRightCLoop`, `IsCLoop`, `IsSimpleLoop`), four equivalent left C identities, Proposition 1.2, sections, relative multiplication groups, center fixed-point characterization (`center_eq_fixedPoints_innerMappingGroup`), `Autotopism`, Proposition 2.1 (`autotopism_id_snd`, `autotopism_id_trd`, `autotopism_id_fst`), inverse properties (`Loop.HasAAIP`, `HasAIP`), Example 2.2 (`Ex2AIP5`), and Lemma 2.3 (`leftNucleus_eq_midNucleus_of_hasLIP`, `rightNucleus_eq_midNucleus_of_hasRIP`, `leftNucleus_eq_rightNucleus_of_hasAAIP`, `lem_lmrnuc_aip`). |
| [`Isostrophe.lean`](Papers/arxiv_2510_19961/Isostrophe.lean) | §3 | `LeftIsostrophe` and `RightIsostrophe` loops, LIP/RIP characterizations, Lemma 3.1 (`rightIsostrophe_involutive`, `rightIsostrophe_mulEquiv`), Lemma 3.2 (`isNormalSubloop_rightIsostrophe_iff`), Lemma 3.3 (`isAutotopism_rightIsostrophe_iff`, `autotopismRightIsostropheEquiv`), Theorem 3.4 (`leftNucleus_rightIsostrophe`, `rightNucleus_rightIsostrophe`, `midNucleus_rightIsostrophe`), and the Section 3 proof-typo witness `zmod3_iso_atp_proof_typo`. |
| [`TwoNuclei.lean`](Papers/arxiv_2510_19961/TwoNuclei.lean) | §4 | Lemma 4.1 (`sq_mul_leftInv_of_mem_leftNucleus`, `leftMulPerm_sq_mul_leftInv_of_mem_leftNucleus`), Theorem 4.2 (`hasLeftNuclearSquares_rightIsostrophe_iff`, `hasLeftAndRightNuclearSquares_rightIsostrophe_iff`), Example 4.3 (`Ex4_Loop6`), Lemmas 4.5–4.7 (`leftMulPerm_leftInv_mul_sq`, `leftMulPerm_leftInv_mul`, `leftMulPerm_mul_rightInv_inv_and_mem`, `mul_mul_mem_leftMidNucleus`, `leftMulPerm_conj_eq_and_mem`, `leftMulPerm_inv_conj_eq_and_mem`), Theorem 4.4 (`leftSection_leftMidNucleus_normal_in_mulGroup`, `isNormalSubloop_leftMidNucleus`, and opposite-loop dual for `rightMidNucleus`), Theorem 4.8 (`isNormalSubloop_leftRightNucleus`), Corollary 4.9 (`simple_of_squaresInTwoNuclei`), and Corollary 4.10 (`isNormalSubloop_nucleus_of_hasNuclearSquares`). |
| [`CentralSquares.lean`](Papers/arxiv_2510_19961/CentralSquares.lean) | §5 | `Loop.zpow`, `loopPow`, `Loop.IsPowerAssociative`, Lemma 5.1 (`HasCentralSquares.isPowerAssociative`), Lemma 5.2 (`HasCentralSquares.sq_mul_sq`), Lemma 5.3 (`HasCentralSquares.hasAIP_iff_isSqEndo`), Theorem 5.4 (`hasAIP_iff_isSqEndo_of_squaresInTwoNuclei`, `hasCentralSquares_of_squaresInTwoNuclei_of_hasAIP`, `hasCentralSquares_of_squaresInTwoNuclei_of_isSqEndo`), and all five finite separating Mace4 loops (`Ex5_1_Loop6`, `Ex5_2_Loop6`, `Ex5_3_Loop8`, `Ex5_4_Loop8`, `Ex5_5_Loop8`). |
| [`Decomposition.lean`](Papers/arxiv_2510_19961/Decomposition.lean) | §6 | `twoPowerSubloop`, `twoElementSubloop`, Lemma 6.1 (`isNormalSubloop_twoPowerSet`, `isNormalSubloop_twoElementSet`, `quotientTwoPowerOneCommGroup`), the `DihedralGroup 4` sharpness witness (`dihedral4_hasCentralSquares`, `dihedral4_not_isSubloop_twoPowerSet_one`), `oddOrderSubloop`, Lemma 6.2 (`oddOrderSet_subset_center`, `isNormalSubloop_oddOrderSet`, `oddOrderSubloopCommGroup`), `IsTorsionLoop`, and Theorem 6.3 (`decompMulEquiv`). |
| [`LeftC.lean`](Papers/arxiv_2510_19961/LeftC.lean) | §7 | Theorem 7.1 (five-way characterization of `IsLeftCLoop`), Theorem 7.2 (`leftSection_leftNucleus_normal_in_mulGroup_of_isLeftCLoop`, `isNormalSubloop_leftNucleus_of_isLeftCLoop`), `HasExponentTwo`, `IsLeftSteinerLoop`, `IsRightSteinerLoop`, `IsSteinerLoop` and their four-way/product characterizations, C-loop quotient `quotientNucleus_isSteinerLoop_of_isCLoop`, Proposition 7.3 (`quotientLeftNucleus_isLeftSteinerLoop`), Corollary 7.4 (`simple_leftCLoop_assoc_or_leftSteiner`), Section 7 sharpness witness (`dihedral4_leftCLoop_centralSquares_not_hasAIP`, `dihedral4_leftCLoop_centralSquares_not_isSqEndo`), Theorem 7.5 (`decompMulEquiv_of_isLeftCLoop_hasAIP`), Proposition 7.6 (`isLeftCLoop_and_hasAIP_iff_isAIPLeftCIdentity`), and concrete simple, non-associative, non-unipotent witnesses (`SteinerLoop10`, `SteinerLoop10 × Multiplicative (ZMod 3)`). |

## Verification

Build the umbrella module cleanly with:

```bash
lake build
```
