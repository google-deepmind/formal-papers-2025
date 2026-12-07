# Enumeration Formulas for (3, 6)-Fullerenes (`arXiv:2501.09170v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in Linda Green, Yadunand Sreelesh, and Saanvi Arora, *"Enumeration formulas for (3, 6)-fullerenes"* (*Ars Combinatoria* 167 (2026), 3–27, `arXiv:2501.09170v3`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Enumeration formulas for (3, 6)-fullerenes*
- **Author(s)**: Linda Green, Yadunand Sreelesh, Saanvi Arora
- **Copyright**: Copyright © 2026 Linda Green, Yadunand Sreelesh, Saanvi Arora (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.09170 (`arXiv:2501.09170v3`); DOI: https://doi.org/10.61091/ars167-01; Ars Combinatoria. 167. 3-27 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Section-to-Module Map

| Paper Section | Source Results | Lean Module(s) |
|:--- |:--- |:--- |
| Section 2 (`sec-background`) | Signatures `(s, b, f)`, `h = 2sb + 2s + 2b`, `V = 4(s + 1)(b + 1)`, equivalent signatures (Eqs. 1–6), hexagonal tiling & orbifold quotient, Theorem 2.1 (bijection with oriented graph isomorphism classes) | `Signatures.lean`, `HexagonalTiling.lean`, `TrihexMap.lean`, `GridAutomorphisms.lean`, `EquivalenceAndGraphIso.lean` |
| Section 3 (`sec-symmetry`) | Regular hexagon tile geometry (`hexTile`), Lemma 3.1 (`lem-welldefined`), Proposition 3.2 (`prop-3foldSymmetry`) | `HexagonGeometry.lean`, `TrihexMap.lean`, `SphereHomeo.lean`, `SphericalEquivariance.lean`, `GridAutomorphisms.lean`, `SphereSymmetry.lean` |
| Section 4 (`sec-equation`) | Lemma 4.1 (`lem-ifDupThenBPlus1IsFactor`), Proposition 4.2 (`thm-dupSigsFmla`), Fact 4.3 (`fact-product`, proved unconditionally via `omega`) | `Signatures.lean`, `CongruenceSolutions.lean` |
| Section 5 (`sec-(3,6)-fullereneCounts`) | Signature count `σ(V)` (Eq. `eqn-sigma`), Theorem 5.1 (`thm-delta`), Theorem 5.2 (`thm-$(3,6)$-fullereneCount`) | `SignatureCounting.lean`, `Enumeration.lean` |
| Section 6 (`sec-mirror`) | Mirror signatures, Proposition 6.1 (`prop-mirrorSymmetry`), Lemma 6.2 (`lemma-mirrorTriples`), Corollary 6.3 (`cor-geomAndSigs` / `cor-symmBij`) | `Signatures.lean`, `HexagonGeometry.lean`, `TrihexMap.lean`, `SphereHomeo.lean`, `SphericalEquivariance.lean`, `GridAutomorphisms.lean`, `SphereSymmetry.lean`, `Symmetry.lean` |
| Section 7 (`sec-mirrorCounts`) | Lemma 7.1 (`lem-pMustBe3`), Proposition 7.2 (`prop-nu`), Proposition 7.3 (`prop-mu`) | `CongruenceSolutions.lean`, `SignatureCounting.lean`, `Enumeration.lean` |
| Section 8 (`sec-(3,6)-fullereneGraphs`) | Graph isomorphism equivalence (`TrihexGraphIso ↔ ChiralPairRel`), Lemma 8.1 (`lem-$(3,6)$-fullereneGraphCount`), Theorem 8.2 (`thm-gamma`), Corollary 8.3 (`cor-graphIsoWith3FoldSymm`) | `EquivalenceAndGraphIso.lean`, `Enumeration.lean` |
| Section 9 (`sec-examples`) | Table 1 (`table-sample1`, `V = 191,100`), Table 2 (`table-sample2`, `V = 48,400`), Table 3 (`table:bigCounts`, `V = 4, 8, ..., 480`) | `Enumeration.lean` |
