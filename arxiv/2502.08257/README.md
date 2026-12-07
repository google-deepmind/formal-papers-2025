# Formalization of *The external version of a subclassical logic* (`arXiv:2502.08257v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Massimiliano Carrara and Michele Pra
Baldi, *The external version of a subclassical logic* (`arXiv:2502.08257v1`, DOI
`10.1017/s1755020325100993`, *The Review of Symbolic Logic*, 2025).

Every definition, example, assumption verification, fact, lemma, proposition, theorem, and corollary
in `main.tex` is formalized in `namespace Papers.arxiv_2502_08257`
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

A minor typographical discrepancy in Figure 1 of the compiled source (`0 ∨^{S₃} 0 = 1` at
`main.tex:403`) is formally refuted on the literal source table and repaired to the standard
Sobociński disjunction (`0 ∨^{S₃} 0 = 0`); see `## Formalization Notes` below.

## Source & Attribution

- **Title**: *The external version of a subclassical logic*
- **Author(s)**: Massimiliano Carrara, Michele Pra Baldi
- **Copyright**: Copyright © 2025 Massimiliano Carrara, Michele Pra Baldi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.08257 (`arXiv:2502.08257v1`); DOI: https://doi.org/10.1017/s1755020325100993; The Review of Symbolic Logic (Rank #233)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Figure 1 disjunction table for $\mathbf{S}_3$ (`main.tex:403`, `arXiv:2502.08257v1`)**:
  In Figure 1 (`\label{figure: algebras subclassical}`, `main.tex:400-406`), the disjunction table
  $\lor^{\mathbf{S}_3}$ prints $0 \lor^{\mathbf{S}_3} 0 = 1$ (line 403), while Example 3.2
  (`\label{example: subclassical logics}`, `main.tex:454-456`) states that
  $\textsc{S} = \langle \mathbf{S}_3, \{1, \tfrac{1}{2}\} \rangle$ and
  $\textsc{S}_t = \langle \mathbf{S}_3, \{1\} \rangle$ are subclassical in the sense of
  Definition 3.1 (`\label{def: sublcassical logic}`, `main.tex:302-309`). With
  $0 \lor^{\mathbf{S}_3} 0 = 1$ and $\neg 0 = 1$, $\neg 1 = 0$, $\neg \tfrac{1}{2} = \tfrac{1}{2}$,
  the only $\lor$-idempotent elements are $\tfrac{1}{2}$ and $1$, so $\mathbf{B}_2$ cannot embed as
  a subreduct of the literal Figure 1 table. In `Papers/arxiv_2502_08257/SubclassicalAlgebras.lean`,
  the literal compiled table (`s3SourceOr`, `S3SourceVal`, `matS3Source`) is formally refuted by
  `Papers.arxiv_2502_08257.not_isSubreduct_bool_s3Source`,
  `Papers.arxiv_2502_08257.not_isSubclassicalMatrix_matS3Source_of_designated`, and
  `Papers.arxiv_2502_08257.not_isSubclassicalMatrix_matS3Source` under standard Lean axioms.
  Restoring $0 \lor^{\mathbf{S}_3} 0 = 0$ (`s3Or`, `S3Val`, `matS`, `matSt`) gives the standard
  Sobociński disjunction (De Morgan dual of $\land^{\mathbf{S}_3}$ in `main.tex:393-399`) and
  verifies all downstream results (`isSubclassicalDefiningMatrix_matS`,
  `isSubclassicalDefiningMatrix_matSt`, `isSubclassicalAt_logicS`, `isSubclassicalAt_logicSt`,
  `isAlgebraizableWith_logicS`, `hasQuasivarietyAlg_matS`, `hasQuasivarietyAlg_matSt`,
  `semOr_zeroVal_halfVal_eq_zeroVal_matS`, `semOr_zeroVal_halfVal_eq_zeroVal_matSt`, and
  `hasFiniteDDT_logicS`).

## Module Architecture

### Reusable Abstract Algebraic Logic Library (`PaperLib/Logic/AlgebraicLogic/`)

All general Abstract Algebraic Logic foundations are formalized in paper-independent,
universe-polymorphic `PaperLib` modules under standard Lean axioms:

- `PaperLib.Logic.AlgebraicLogic.Matrix`: structural sentential consequence relations
  (`VarSententialLogic`), Deduction-Detachment Theorem (`HasDDTWith`, `HasDDT`, `HasFiniteDDT`),
  deductive equivalence (`DeductivelyEquivWith`, `IsDeductivelyEquiv`), logical matrices
  (`LogicalMatrix`), finitarity via Tychonoff compactness, logic filters, antitheorems, subreducts,
  and the two-element Boolean benchmark matrix `boolClassicalMatrix`.
- `PaperLib.Logic.AlgebraicLogic.Reduction`: Leibniz congruence (`leibnizCong`), Suszko
  congruence (`suszkoCong`), reduced matrix models, Suszko quotients, $n$-valued logics
  (`IsNValuedAt`), algebraic counterparts (`algClass`), `classISP`, the Burris–Sankappanavar
  kernel-intersection characterization (`mem_classISP_singleton_iff_exists_hom_iInf_ker_eq_bot`),
  and finitary quasi-identity characterization of `classISP {A}` for finite `A`.
- `PaperLib.Logic.AlgebraicLogic.Equational`: equational consequence (`EquationalEntails`),
  Blok–Pigozzi algebraizability (`IsAlgebraizableWith`, `IsAlgebraizable`), and classical logic
  algebraizability.
- `PaperLib.Logic.AlgebraicLogic.Czelakowski`: Leibniz formula definability, collapse of Suszko
  to Leibniz congruence on algebraizable logics, Czelakowski's Finite-Matrix Algebraizability
  Theorem (`algClass_eq_classISP`), and `Alg(CL) = ISP({Bool}) = BA`.

### Paper Formalization (`Papers/arxiv_2502_08257/`)

Exported through `Papers/arxiv_2502_08257.lean` (`Papers.arxiv_2502_08257`):

- `ThreeVal.lean`: three-element truth chain `ThreeVal` (`0 < ½ < 1`), Boolean embedding `ofBool`,
  involutive negation `neg`, external indicators `deltaOne`/`deltaZero`/`deltaHalf`, and classical
  fragment connectives `fragAnd`/`fragOr`/`fragNeg`, `semAnd`/`semOr`/`semNeg`.
- `CanonicalValues.lean`: Definition 3.1 (`IsSubclassicalMatrix`, `IsSubclassicalDefiningMatrix`,
  `IsSubclassicalAt`), unique canonical elements `zeroVal`/`halfVal`/`oneVal`, filter dichotomy
  (`{1}` vs. `{1, ½}`), automatic Leibniz/Suszko reducedness, finitarity, nontriviality, and
  unconditional `ISP(A) ⊆ Alg(L)`.
- `Subclassical.lean`: three-valuedness theorems, Assumption 1 (`HasQuasivarietyAlg`), fixed-algebra
  pairs `(L₁, L_{1/2})`, external language `ExternalLang L`, derived operators `extDeltaOne` /
  `extDeltaZero` / `extDeltaHalf`, external matrix `externalMatrix`, external logic `externalLogic`,
  conservative extension, three-valuedness of `Lᵉ`, and `AdmitsExternalStructure`.
- `SubclassicalAlgebras.lean`: Figure 1 truth tables and tagged carriers (`SKVal`, `WKVal`, `L3Val`,
  repaired `S3Val`, `S3SourceVal`, `Z3Val`), the compiled Figure 1 `S₃` source-table refutations, and
  all nine Example 3.2 subclassical logics (`K₃`, `LP`, `B`, `PWK`, `RM₃`, `S`, `S_t`, `Ł₃`, `J₃`).
- `FilterSeparation.lean`: equation transfer on `algClass`, deductive-filter entailment helpers,
  pointwise singleton algebraizability, and maximal-filter separation criteria for
  `HasQuasivarietyAlg`.
- `QuasivarietyExamples.lean`: unconditional proofs of Assumption 1 (`HasQuasivarietyAlg`) for all
  nine Example 3.2 logics (`Ł₃`, `J₃`, `RM₃`, `S` via Czelakowski; `K₃`, `LP`, `PWK`, `S_t` via
  disjunction-prime maximal-filter separation; `B` via variable-inclusion maximal-filter separation).
- `BooleanSkeleton.lean`: truth order `truthLE` (`0 ≼ ½ ≼ 1`), pointwise LUB `truthSup`, Boolean
  skeletons `boolSkeletonSub` / `boolSkeleton` (Definitions 4.1–4.2), and conuclei `IsConucleus` /
  `IsBooleanConucleus` / `IsCompleteConucleus` / `AdmitsCompleteBooleanConucleus` (Definitions
  4.3–4.4).
- `ConucleusRepresentation.lean`: Fact 4.5, Lemma 4.6, algebraizability of `Lᵉ` and
  `Alg(Lᵉ) = ISP(Aᵉ)`, Theorem 4.7 (representation via complete Boolean conuclei), and Corollary 4.8
  (separation property `(Sep)`).
- `KleeneConucleus.lean`: four-element Kleene chain `K₄` counterexample, Burris–Sankappanavar
  kernel-intersection lemma (Lemma 4.10), the Kleene-type conucleus criterion under `0 ∨ ½ ≠ 0`
  (Theorem 4.11), and unconditional non-vacuity witness `skWitness_nonvacuous`.
- `ExternalEquivalences.lean`: mutual term definability and exact deductive equivalences
  `Ł₃ ↔ K₃ᵉ` and `J₃ ↔ LPᵉ`, concrete Section 4 instantiations (`K₄ ∈ Alg(K₃)`, `0 ∨ ½ ≠ 0`
  for `K₃`, `LP`, `B`, `PWK`, `RM₃`, and the `0 ∨ ½ = 0` boundary check for `S₃`), and public
  unconditional non-vacuity witnesses (`conucleusRepresentation_nonvacuous`, `k4_nonvacuous_matK3`).
- `Recapture.lean`: Section 5 classical inference recapture (Proposition 5.1, Example 5.2 for
  `PWKᵉ` and `Bᵉ`), algebraizability and `Ł₃` implication comparison (Definition 5.3, Theorems
  5.4–5.5), Deduction-Detachment Theorem and base-logic contrast (Fact 5.6, failure of DDT in
  `K₃`/`B`/`LP`/`PWK`, DDT in `Ł₃`/`J₃`/`S`/`RM₃`), and pairwise deductive equivalence of `L₁ᵉ` and
  `L_{1/2}ᵉ` together with failure on `(K₃, LP)` and `(B, PWK)` (Definition 5.7, Theorem 5.8).

## Paper-to-Lean Correspondence

All paper declarations live in `namespace Papers.arxiv_2502_08257`.

| Source item (`main.tex`) | Lean declaration(s) |
| --- | --- |
| Def. 3.1 (`\label{def: sublcassical logic}`, L302) | `IsSubclassicalMatrix`, `IsSubclassicalDefiningMatrix`, `IsSubclassicalAt`, `semNeg_halfVal`, `designated_eq_singleton_or_pair` (`CanonicalValues.lean`) |
| Fig. 1 (`\label{figure: algebras subclassical}`, L315) | `SKVal`, `WKVal`, `L3Val`, `S3Val`, `Z3Val`; source table refutation `S3SourceVal`, `not_isSubreduct_bool_s3Source`, `not_isSubclassicalMatrix_matS3Source` (`SubclassicalAlgebras.lean`) |
| Ex. 3.2 (`\label{example: subclassical logics}`, L445) | `matK3`–`matJ3`, `logicK3`–`logicJ3`, `isSubclassicalDefiningMatrix_mat*`, `isSubclassicalAt_logic*` (`SubclassicalAlgebras.lean`) |
| Assump. 1 (`\label{Assumption: Alg}`, L465) | `HasQuasivarietyAlg` (`Subclassical.lean`); `hasQuasivarietyAlg_mat*`, `hasQuasivarietyAlg_example_logics` (`QuasivarietyExamples.lean`) |
| Def. 3.3 (`\label{def: external version 3-val logic}`, L476) | `ExternalLang`, `externalMatrix`, `externalLogic`, `externalLogicOne`, `externalLogicHalf` (`Subclassical.lean`); `isDeductivelyEquiv_logicL3_externalLogic_matK3`, `isDeductivelyEquiv_logicJ3_externalLogic_matLP` (`ExternalEquivalences.lean`) |
| Defs. 4.1–4.2 (`\label{def: boolean skeleton 2}`, L503–513) | `boolSkeletonSub`, `boolSkeleton`, `boolSkeletonSub_classicalPropLang`, `exists_nonempty_substructure_empty_boolSkeleton` (`BooleanSkeleton.lean`) |
| Defs. 4.3–4.4 (`\label{def: conucleus general}`, L526–546) | `IsConucleus`, `IsBooleanConucleus`, `IsCompleteConucleus`, `AdmitsCompleteBooleanConucleus` (`BooleanSkeleton.lean`) |
| Fact 4.5 (`\label{fact: boolean elements invariant conuncleus}`, L555) | `boolean_conucleus_of_equiv`, `complete_conucleus_of_equiv` (`ConucleusRepresentation.lean`) |
| Lem. 4.6 (`\label{lemma: delta is join of booleans}`, L559) | `semDeltaOne_eq_truthSup_boolSkeleton` (`ConucleusRepresentation.lean`) |
| Thm. 4.7 (`\label{thm: representation via conunclei}`, L574) | `admitsExternalStructure_iff_admitsCompleteBooleanConucleus`, `admitsExternalStructure_iff_admitsCompleteBooleanConucleus_of_mem_algClass` (`ConucleusRepresentation.lean`); `conucleusRepresentation_nonvacuous` (`ExternalEquivalences.lean`) |
| Cor. 4.8 (`\label{cor: on separting}`, L619) | `quasieqSep`, `separating_of_complete_boolean_conucleus`, `separating_of_admitsCompleteBooleanConucleus` (`ConucleusRepresentation.lean`) |
| Ex. 4.9 (`\label{4 element chain}`, L629) | `K4`, `k4_mem_algClass_of_skTables`, `not_admitsCompleteBooleanConucleus_k4`, `not_admitsExternalStructure_k4` (`KleeneConucleus.lean`); `k4_mem_algClass_logicK3`, `not_admitsExternalStructure_k4_matK3`, `k4_nonvacuous_matK3` (`ExternalEquivalences.lean`) |
| Lem. 4.10 (`\label{lem: intersezione kernel}`, L659) | `mem_classISP_iff_exists_hom_iInf_ker_eq_bot` (`KleeneConucleus.lean`, from `PaperLib.Logic.AlgebraicLogic.Reduction`) |
| Thm. 4.11 (`\label{thm: conucleus for kleene}`, L662) | `admitsExternalStructure_iff_exists_booleanConucleus_le_or_neg`, `admitsExternalStructure_iff_exists_booleanConucleus_le_or_neg_of_semOr_zero_half_eq_half`, `skWitness_nonvacuous` (`KleeneConucleus.lean`); concrete instantiations `admitsExternalStructure_iff_booleanConucleus_mat*` (`ExternalEquivalences.lean`) |
| Prop. 5.1 (`\label{fact: inference recapture}`, L686) | `inference_recapture_boolExternal`, `inference_recapture_classical`, `inference_recapture_classical_list` (`Recapture.lean`) |
| Ex. 5.2 (L697) | `not_mp_logicPWK`, `mp_recapture_externalLogic_matPWK`, `mp_recapture_externalLogic_matPWK_formula`, `isTheorem_em_recapture_externalLogic_matB`, `not_isTheorem_em_logicB`, `not_isTheorem_extDeltaOne_em_externalLogic_matB` (`Recapture.lean`) |
| Def. 5.3 (`\label{def: algebraizability}`, L711) | `FirstOrder.Language.VarSententialLogic.IsAlgebraizableWith`, `IsAlgebraizable` (`PaperLib.Logic.AlgebraicLogic.Equational`); `classical_isAlgebraizableWith` (`Recapture.lean`) |
| Thm. 5.4 (`\label{thm: czela on alg}`, L722) | `czelakowski_algClass_eq_classISP` (`Recapture.lean`, from `PaperLib.Logic.AlgebraicLogic.Czelakowski`) |
| Thm. 5.5 (`\label{thm: external version is algebraizable}`, L758) | `externalLogic_isAlgebraizable`, `algClass_externalLogic_eq_classISP` (`ConucleusRepresentation.lean`); `externalLogicOne_isAlgebraizableWith`, `externalLogicHalf_isAlgebraizableWith`, `externalLogic_isAlgebraizable_algClass_eq_classISP`, `semExtImpInL3_ne_l3Imp`, `interderivable_rhoExt_rhoL3` (`Recapture.lean`) |
| Fact 5.6 (`\label{thm: ddt in external versions}`, L782) | `hasDDTWith_externalLogicOne`, `hasDDTWith_externalLogicHalf`, `hasFiniteDDT_externalLogic`, `not_hasDDT_logicK3`, `not_hasDDT_logicB`, `not_hasDDT_logicLP`, `not_hasDDT_logicPWK`, `hasFiniteDDT_logicL3`, `hasFiniteDDT_logicJ3`, `hasFiniteDDT_logicS`, `hasFiniteDDT_logicRM3`, `ddtL3InExt_ne_ddtL3Std`, `hasDDTWith_logicL3_externalDDT` (`Recapture.lean`) |
| Def. 5.7 (`\label{def: deductive equivalence}`, L794) | `FirstOrder.Language.VarSententialLogic.DeductivelyEquivWith`, `IsDeductivelyEquiv` (`PaperLib.Logic.AlgebraicLogic.Matrix`) |
| Thm. 5.8 (`\label{thm: deductive equivalence}`, L806) | `deductivelyEquivWith_externalLogicOne_externalLogicHalf`, `isDeductivelyEquiv_externalLogicOne_externalLogicHalf`, `not_isTheorem_logicK3`, `not_isTheorem_logicB`, `isAntitheoremAt_var_and_neg_logicK3`, `isAntitheoremAt_var_and_neg_logicB`, `not_isAntitheoremAt_logicLP`, `not_isAntitheoremAt_logicPWK`, `not_deductivelyEquivWith_substSingleSet_logicK3_logicLP`, `not_deductivelyEquivWith_substSingleSet_logicB_logicPWK` (`Recapture.lean`) |
