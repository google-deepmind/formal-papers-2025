# Scalable Multiterminal Key Agreement via Error-Correcting Codes (`arXiv:2512.18025v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Benjamin D. Kim, Daniel Alabi, and Lav R. Varshney, *"Scalable
Multiterminal Key Agreement via Error-Correcting Codes"* (`arXiv:2512.18025v1`, cs.IT / cs.CR /
math.IT, 2025).

## Formalization Notes

All compiled mathematical definitions, constructions, algorithms, lemmas, propositions, and
theorems in `main.tex` (`arXiv:2512.18025v1`) are formalized in
`Papers.arxiv_2512_18025` without source mathematical discrepancies. Minor implicit parameter
hypotheses omitted from prose statements (`1 ≤ u ≤ k` and `|J| = k - u` in Lemma 1, `2 ≤ |V|` in
Theorem 2 and Proposition 2, and `2 ≤ |A|` in Proposition 1) are made explicit in the Lean 4
theorem binders.

## Source & Attribution

- **Title**: *Scalable Multiterminal Key Agreement via Error-Correcting Codes*
- **Author(s)**: Benjamin D. Kim, Daniel Alabi, Lav R. Varshney
- **Copyright**: Copyright © 2025 Benjamin D. Kim, Daniel Alabi, Lav R. Varshney (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.18025 (`arXiv:2512.18025v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations across `Papers.arxiv_2512_18025` are proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- Every compiled definition, construction, algorithm, lemma, proposition, and theorem in
  `main.tex` (`arXiv:2512.18025v1`) is formalized. Figure 1
  (`fig1.png`) illustrates the authenticated public-discussion model
  captured by `SKAProtocol`. Implicit non-degeneracy assumptions from the prose (`1 ≤ u ≤ k` and
  `|J| = k - u` in Lemma 1, `2 ≤ |V|` in Theorem 2 and Proposition 2, and `2 ≤ |A|` in Proposition
  1) appear explicitly in the theorem signatures; no formalization notes were found (see `## Formalization Notes`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2512_18025` | Root export module (`Papers/arxiv_2512_18025.lean`). |
| `Papers.arxiv_2512_18025.Defs` | Operational SKA (`SKAProtocol`, Defs. 1–3, Eqs. (1)–(3), Fig. 1), MDS and Reed–Solomon setups (`RSEncoding`, `linearCodeSourcePMF`, Defs. 4–5), McGill MMI (`mcgillMMI`, Def. 6), and `mcgillMMI_eq_iMeasureAtom`. |
| `Papers.arxiv_2512_18025.CircuitComp` | Straight-line De Morgan circuit composition, PPT adversaries (Def. 7), `PKEScheme`, IND-CPA security (`PKEScheme.IsINDCPA`, Def. 8), Yao coin-fixing equivalence, and `identityPKE`/`zeroPKE` separation witnesses. |
| `Papers.arxiv_2512_18025.ReedSolomonSKA` | Lagrange secret decoding (`RSEncoding.decodeSecret_encode`), `(k - 1)`-share uniformity, Algorithm 1 (`uniqueShareRSSKA`), Theorem 1 statistical secrecy, and `ZMod 5` witnesses. |
| `Papers.arxiv_2512_18025.ComputationalSecurity` | Public-key multi-share Reed–Solomon view (`pkcRSSKAViewPMF`), hybrid indistinguishability (`lemma1_pkcRSSKA_computationallyIndistinguishable`), `(1/q) + negl` secret-recovery bound (`lemma1_pkcRSSKA_secret_recovery_advantage`), and witnesses. |
| `Papers.arxiv_2512_18025.ConverseAndCapacity` | Partition KL identity (Eq. (5)), Csiszár–Narayan interactive SKA converse (Eq. (4)), MDS subset entropy, Chan et al. MMI (Eq. (6)), Theorem 2 upper bound, and Proposition 1 helper capacity bound. |
| `Papers.arxiv_2512_18025.Achievability` | Superblock repetition scaling (`isAchievableSKARate_of_oneShot`), Combinatorial Nullstellensatz cyclic block-MDS broadcast design over finite field extensions, Theorem 2 exact equality, and Eq. (6) MDS duality. |
| `Papers.arxiv_2512_18025.McGillMMI` | General linear-code subset entropy via `Matrix.colMatroid`, Crapo beta-invariant identity and deletion-contraction bound, binomial identity, and Proposition 2 MDS magnitude maximization and sign laws. |

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Def. 1 & Fig. 1 (`122–127`, `138–140`) | `SKAProtocol` |
| Def. 2, Eqs. (1)–(2) (`142–157`) | `SKAProtocol.secrecyGap`, `SKAProtocol.recoverErrorProb`, `IsValidSKAProtocolFamily` |
| Def. 3, Eq. (3) (`159–168`) | `IsAchievableSKARate`, `secretKeyCapacity`, `isAchievableSKARate_zero` |
| Def. 4 (`177–179`) | `TauCeti.IsMDS`, `isMDS_iff_minDist_eq` |
| Def. 5, `\label{RS}` (`183–200`) | `RSEncoding`, `RSEncoding.messagePoly`, `RSEncoding.encode`, `RSEncoding.encode_eq_vecMul` |
| Def. 6 (`204–212`) | `mcgillMMI`, `mcgillMMIMeasure`, `mcgillMMIPMF`, `mcgillMMI_eq_iMeasureAtom` |
| Def. 7 (`221–223`) | `BooleanCircuit.HasCircuitSize`, `BooleanCircuit.HasMultiCircuitSize`, `hasCircuitSize_comp` |
| Def. 8 (`225–229`) | `PKEScheme`, `PKEScheme.IsCorrect`, `PKEScheme.IsINDCPA`, `PKEScheme.isINDCPA_iff_deterministic` |
| Sec. 4 & Alg. 1, `\label{mdsska}` (`234–257`) | `RSEncoding.decodeSecret_encode`, `dealerMaskSourcePMF`, `uniqueShareRSSKA`, `uniqueShareRSSKA_recoverErrorProb`, `uniqueShareRSSKA_secrecyGap` |
| Theorem 1 (`260–268`, `239`) | `theorem1_maskedRSSKA_indep_and_uniform`, `maskedRSViewPMF_indepFun`, `theorem1_sharedShareRSSKA_indep_and_uniform` |
| Lemma 1 (`272–279`, `241–243`) | `lemma1_pkcRSSKA_computationallyIndistinguishable`, `lemma1_pkcRSSKA_secret_recovery_advantage` |
| Eq. (4) & Eq. (5) (`289–326`) | `klDiv_partitionProdPMF_eq`, `isAchievableSKARate_le_partitionDivBound`, `secretKeyCapacity_le_partitionDivBound` |
| Subset entropy (`333`) & Eq. (6) (`328–330`) | `subsetEntropyReal_linearCodeSourcePMF_of_isMDS`, `chanMMI`, `chanMMI_linearCodeSourcePMF_of_isMDS`, `eq6_mds_secretKeyCapacity_eq_chanMMI` |
| Theorem 2 (`285–359`) | `secretKeyCapacity_le_of_isMDS`, `isAchievableSKARate_linearCodeSourcePMF_of_isMDS`, `theorem2_mds_secretKeyCapacity_eq`, `exists_zmod_five_rs_secretKeyCapacity_eq` |
| Proposition 1 (`362–392`) | `helperPartition`, `prop1_helper_capacity_upper_bound` |
| Proposition 2 (`393–418`) | `subsetEntropyReal_linearCodeSourcePMF`, `mcgillMMIPMF_linearCodeSourcePMF_eq_crapoBeta`, `crapoBeta_le_choose`, `mcgillMMIPMF_linearCodeSourcePMF_of_isMDS`, `sum_choose_min_eq_alternating_choose`, `prop2_mds_max_abs_mcgillMMI`, `exists_mds_strict_abs_mcgillMMI_and_signs` |

## Verification

Verified on the frozen repository snapshot via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2512_18025'`
- `lake exe axioms --module 'Papers.arxiv_2512_18025'`
