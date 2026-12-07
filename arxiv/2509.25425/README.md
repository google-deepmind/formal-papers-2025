# Explicit Construction of Infinite Families of Strongly Regular Digraphs (`arXiv:2509.25425`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the recursive strongly regular digraph construction of Viktor A. Byzov and Igor A. Pushkarev (`arXiv:2509.25425`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Source**: Viktor A. Byzov and Igor A. Pushkarev, *Explicit construction of infinite families of strongly regular digraphs with parameters $((v+(2^{n+1}-4)t)2^{n-1}, k+(2^n-2)t, t, \lambda, t)$*, `arXiv:2509.25425v1` (September 2025; DOI `10.17223/20710410/69/7`).

None.

## Source & Attribution

- **Title**: *Explicit construction of infinite families of strongly regular digraphs with parameters $((v+(2^{n+1}-4)t)2^{n-1}, k+(2^n-2)t, t, \lambda, t)$*
- **Author(s)**: Viktor A. Byzov, Igor A. Pushkarev
- **Copyright**: Copyright © 2025 Viktor A. Byzov, Igor A. Pushkarev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.25425 (`arXiv:2509.25425`); DOI: https://doi.org/10.17223/20710410/69/7; *Prikladnaya Diskretnaya Matematika*, 2025, no. 69, 111–120
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, intermediate lemmas, remarks, step-two compatibility theorems, and the main inductive theorem of `arXiv:2509.25425` are formalized and verified under standard Lean axioms:

- **DSRG characterizations and $\mu = t$ regime** (`DSRGBridge.lean`): combinatorial two-walk count equivalence (`isDSRGWith_iff_directedTwoPaths`), matrix equation characterization (`IsDSRGMatrix`, `isDSRGMatrix_adjMatrix_iff`), zero-diagonal $\{0, 1\}$-matrix reconstruction (`digraphOfAdjMatrix`, `isDSRGWith_digraphOfAdjMatrix`), Duval's inequality $t > \lambda$ for nonempty $k > 0$ DSRGs with $\mu = t$ (`t_gt_lambda_of_isDSRGWith`), and a $k = 0$ sharpness witness (`exists_isDSRGWith_t_le_lambda_of_k_eq_zero`).
- **Kronecker, block, and truncation algebra** (`MatrixKronecker.lean`): `Fin`-indexed matrix and block infrastructure built on canonical `Matrix.kroneckerReindex`, `Matrix.rectAllOnes`, `Matrix.reversal`, and `Matrix.HasConstRowSum`, together with dimension reindexing `castSize`, block matrix constructors (`vStack`, `hStack`, `block2x2`, `block4x4`), and the row-truncation operator `alpha`.
- **Auxiliary matrix sequence $P_n$ and step-two construction $G_2$** (`StepTwoAndAuxiliary.lean`): closed-form $P_n$ (`pMat`), Lemma 1 (`pMat_mul_allOnes`, `allOnes_mul_pMat`, `pMat_sq`), recursive form $P'_n$ and Lemma 2 (`pRecMat`, `pRecMat_eq_pMat`), blockiness predicates (`HasUniqueOnesRowBlock`, `HasColBlockSum`), Remark 1 (`IsStep2Compatible.toIsStep2Equations`), and step-two DSRG verification for $A_2$ and $G_2$ (`aTwoMat_isDSRGMatrix`, `aTwoDigraph_isDSRGWith`).
- **Recurrent sequences $B_n$ and $C_n$** (`RecurrentSequence.lean`): parameter sequences `vSeq` and `kSeq`, recursive matrix sequences `bMat` and `cMat`, Remark 2 (`cMat_eq_kroneckerReindex_alpha`, `cMat_rowBlock_eq_alpha`), Lemma 3 (`hasConstRowSum_bMat`, `hasConstRowSum_transpose_bMat`, `hasConstRowSum_cMat`, `hasConstRowSum_transpose_cMat`), Lemma 4 (`bMat_hasUniqueOnesRowBlock`, `cMat_hasColBlockSum`), and automatic block-product identities (`bMat_mul_cMat`, `bMat_mul_pMat`, `pMat_mul_cMat`).
- **Main theorem (Theorem 1)** (`MainTheorem.lean`): recursive adjacency sequence `aMat` (`aMat_succ_eq_kroneckerReindex`) and digraph sequence `dsrgSeq`, simultaneous inductive proof of $A_n^2 + (t - \lambda)A_n = t J_{v_n}$ and coupling identities (`aMat_sq_add`, `aMat_mul_bMat_add`, `cMat_mul_aMat_add`, `cMat_mul_bMat_add`), and DSRG preservation (`aMat_isDSRGMatrix`, `dsrgSeq_isDSRGWith`, `dsrgSeq_isProperDSRGWith`).
- **Parameter series, Table 1, and explicit witnesses** (`FamiliesAndWitnesses.lean`): closed-form formulas for the $(2(t+\lambda), t+\lambda, t, \lambda, t)$ series (`vSeq_two_mul_add`, `kSeq_add`, `dsrgSeq_two_mul_add_isProperDSRGWith`), full specification and conditional preservation across all 11 families of Table 1 (`table1Families`, `table1Families_spec`, `dsrgSeq_table1_isProperDSRGWith`), an unconditional constructive witness for Family 1 starting from `Digraph.dsrgSix.looplessCompl` (`family1_isStep2Compatible`, `exists_properDSRG_family1`), and a negative sharpness witness (`sharpnessBadB₁`, `not_isDSRGWith_aTwoDigraph_sharpnessBadB₁`).

In the source paper, Section 4 searches for explicit matrices `(B₁, C₁)` numerically via Julia/Artelys Knitro and hosts the resulting matrices in an external repository rather than printing them in `article.tex`; accordingly, Families 2–11 of Table 1 are proved conditionally on compatible base data `(G₁, B₁, C₁)` (`dsrgSeq_table1_isProperDSRGWith`), while Family 1 is additionally constructed unconditionally (`exists_properDSRG_family1`).

## Modules

- `Papers/arxiv_2509_25425.lean` (`Papers.arxiv_2509_25425`) — top-level module re-exporting the formalization
- `Papers/arxiv_2509_25425/DSRGBridge.lean`
- `Papers/arxiv_2509_25425/MatrixKronecker.lean`
- `Papers/arxiv_2509_25425/StepTwoAndAuxiliary.lean`
- `Papers/arxiv_2509_25425/RecurrentSequence.lean`
- `Papers/arxiv_2509_25425/MainTheorem.lean`
- `Papers/arxiv_2509_25425/FamiliesAndWitnesses.lean`
- `## Formalization Notes` — formalization notes log (`None.`)

## Build

```bash
lake build
```
