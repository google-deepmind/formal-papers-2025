# Formalization of *On Automating Proofs of Multiplier Adder Trees using the RTL Books*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Automating Proofs of Multiplier Adder Trees using the RTL Books*
- **Author(s)**: Mayank Manjrekar
- **Copyright**: Copyright © 2025 Mayank Manjrekar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.19010 (`arXiv:2507.19010v1`); DOI: https://doi.org/10.4204/EPTCS.423.5; EPTCS 423, 2025, pp. 51-55
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization is developed completely **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. It formalizes:

- The ACL2 RTL library bit-vector primitives (`bitn`, `bits`, `setbits`, arithmetic shifts `ash`) on
  arbitrary two's-complement integers `ℤ` and **Theorem 1 (`Add-3`)** (`add3_eq`), together with
  its shifted, bit-sliced, and single-bit forms (`add3_shift_eq`, `add3_shift_step`,
  `add3_bits_modEq`, `add3_bitn_eq`).
- The `8 × 8` multiplier running example and Figure 1 compression tree (`genPP8x8`, `compress8x8`,
  `compressLemma8x8`, `computeProd8x8_eq_mul`), including the shifted-parallelogram bit-support
  invariant of Figure 1 (`bitn_genPP8x8_eq_zero_of_not_mem`) and generic list-of-partial-products
  3:2 compression (`compressList32_sum_modEq`). In the paper's Section 1 listing, intermediate
  stages of `compress` are elided (`...`) and the abbreviated ACL2 snippet omits `(ash ... 1)` on
  `l4pp1` that is present as `<< 1` in the RAC listing; the formalization reconstructs the complete
  4-stage `8 → 6 → 4 → 3 → 2` compression tree directly from Figure 1 and the RAC specification.
- The `ctv-cp` clause processor algorithm of Section 2: the RTL expression AST (`RtlExpr`),
  nested lambda-application traversal (`diveLam`, `diveLam_eval`), BNF bitwise expansion trees
  (`Bv`, `Bvf`, `Bvfs`, `Bvfsl`) and their integer interpretations, single-bit recognizer
  `getNthBit` (`getNthBit_sound`), width expansion (`expandAtWidth`, `expandToBvfsl`,
  `expandToBvfsl_sound`), Transformation 1 Add-3 rewriting and canonical sorting (`normBvf`,
  `sortBvfsl`, `reduceAdd3`, `reduceAdd3_interp`, `reduceAdd3Mod`, `reduceAdd3Mod_interp_modEq`),
  Transformation 2 substitution (`substBvfsl`, `substBvfsl_sound`), deferred `integerp`
  side-condition tracking (`checkDeferredIntObls`, `ctvCpCheckWithHyps_sound`), and end-to-end
  soundness (`ctvCpCheck_sound`), applied automatically to verify `compressLemma8x8_by_ctvCp`.

## Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1–2 RTL primitives (`bitn`, `bits`, `setbits`, `ash`) | `Papers/arxiv_2507_19010/RtlPrimitives.lean` | `bitn`, `bits`, `setbits`, `sum_range_bitn_mul_two_pow`, `setbits_zero_eq_bits` |
| Section 2, Theorem 1 (`Add-3`) | `Papers/arxiv_2507_19010/RtlPrimitives.lean` | `compressorSum`, `compressorCarry`, `add3_eq`, `add3_shift_step`, `add3_bits_modEq` |
| Section 1, Figure 1 (`fig:8x8-bit-matrix`) & `compress` / `computeProd` | `Papers/arxiv_2507_19010/CompressionTree.lean` | `compressorStage32`, `compressList32_sum_modEq`, `compress8x8`, `compressLemma8x8`, `genPP8x8`, `bitn_genPP8x8_eq_zero_of_not_mem`, `computeProd8x8_eq_mul` |
| Section 2, `diveLam`, `bvfsl`/`bvfs`/`bvf`/`bv`, `get-nth-bit` | `Papers/arxiv_2507_19010/BitwiseAST.lean` | `RtlExpr`, `SubstStack`, `diveLam_eval`, `Bv`, `Bvf`, `Bvfs`, `Bvfsl`, `getNthBit_sound`, `expandToBvfsl_sound` |
| Section 2, Transformations 1–2, deferred `integerp`, `ctv-cp` & `compress-lemma-8x8` | `Papers/arxiv_2507_19010/ClauseProcessor.lean` | `normBvf`, `sortBvfsl`, `reduceAdd3_interp`, `reduceAdd3Mod_interp_modEq`, `substBvfsl_sound`, `ctvCpCheck_sound`, `ctvCpCheckWithHyps_sound`, `compressExpr8x8_ctvCpCheck`, `compressLemma8x8_by_ctvCp` |
| Package umbrella | `Papers/arxiv_2507_19010.lean` | Re-exports all four modules |
