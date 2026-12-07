# Fast Matrix Multiplication via Ternary Meta Flip Graphs (`arXiv:2511.20317`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, algebraic flip-graph operators,
bitwise ternary arithmetic, sign symmetry breaking, de Groote isotropy invariants, algorithmic
kernel soundness (`RandomWalk` and `Resize`), and concrete matrix multiplication schemes from
A. I. Perminov, *"Fast Matrix Multiplication via Ternary Meta Flip Graphs"* (`arXiv:2511.20317`),
verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Fast Matrix Multiplication via Ternary Meta Flip Graphs*
- **Author(s)**: A. I. Perminov
- **Copyright**: Copyright © 2025 A. I. Perminov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.20317 (`arXiv:2511.20317v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves all mathematical definitions, algebraic identities, representation
correctness theorems, isotropy-invariant theorems, algorithmic kernel soundness results, and
explicit example verifications appearing in Sections 1–3 of `main.tex`
under standard Lean axioms. Section 4 of the preprint reports empirical GPU search timings and
summary tables (Tables 1–5) for schemes whose explicit coefficient tensors are hosted in external
GitHub repositories rather than in `main.tex`; those external data tables are outside the compiled
TeX source and are not re-tabulated as formal theorems.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2511_20317` across the modules under
`Papers/arxiv_2511_20317/`.

| Module | Source section (`main.tex`) | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2511_20317.Defs` | §1, §3.1–3.2, §4.5 (`L89–184, 252–256, 712`) | `Cᵀ`-convention `Scheme`, Brent equations (Eq. (1)), exactness equivalence, bridges to `PaperLib` (`Matrix.BilinearMulScheme`) and `CslibFrontier` (`Cslib.Tensor.mm`, `Cslib.Tensor.Rank`), ring-homomorphism transfer (`ℤ → R`), ternary set `Z_T = {-1, 0, 1}`, closed-form naive additive complexity (`nnz - 2r - mp`), and `S₃` / rescaling symmetries |
| `Papers.arxiv_2511_20317.Operators` | §3.3 (`L258–320`) | Core operators (`flip`, signed `W`-flip, `plus`, `split`, `reduce`, zero-term pruning) across all permutations of `(U, V, W)`, flip reversibility & characteristic-2 involutivity, multi-step flip-graph relations, all six meta operators (`project`, `extend`, `merge`, `double`, `product`, `swap_sizes`), and `2 × 2` / Strassen block matrix composition |
| `Papers.arxiv_2511_20317.PackedTernary` | §3.5 (`L439–481`) | Two-bitmask `PackedTernary w` (`BitVec w`, `PackedTernary64 = PackedTernary 64`), canonical zero-masking invariant, soundness and overflow-detection completeness of bitwise `add`, `sub`, `neg`, `beq`, `bne`, `isNeg`, and `m × n ≤ w` matrix encoding bridge |
| `Papers.arxiv_2511_20317.SignSymmetry` | §3.6 (`L482–566`) | Row-major `firstNonzeroSign`, `Scheme.signNormalize`, preservation of Brent validity, ternarity, and additive complexity, idempotence, and elimination of inverse-equality checks (`uᵢ = -uⱼ`, `vᵢ = -vⱼ`) on `U` and `V` |
| `Papers.arxiv_2511_20317.Invariants` | §3.7 (`L567–585`) | Left group action `Scheme.sandwich` of `GL m K × GL n K × GL p K`, invariance of `typeInvariant`, `symmetricInvariant`, and `rankSumPolynomial` under the full de Groote isotropy group and field homomorphisms |
| `Papers.arxiv_2511_20317.Algorithms` | §3.4 (`L321–438`) | Computable ternary-safe transitions across all factor orientations and zero-term-pruned `project` for Algorithm 1 (`RandomWalk`, `L356–381`) and Algorithm 2 (`Resize`, `L396–425`), preserving Brent validity, ternarity, sign normalization, and monotone `best_rank` |
| `Papers.arxiv_2511_20317.Examples` | §3.1.1, §3.6, §3.7 (`L185–250, 487–561`) | Kernel verification of `example223` (`(2, 2, 3 : 11)`), `exampleSignRaw` / `exampleSignNorm` (`(2, 2, 2 : 7)`), exact invariants over `ℚ`, and non-degenerate witnesses for operators, `BitVec 64` arithmetic, `RandomWalk`, and `Resize` |

## Upstream Library Reuse

- **`PaperLib.LinearAlgebra.Matrix.BilinearScheme`**: reused directly via
  `Scheme.equivBilinearMulScheme : Scheme ℤ m n p r ≃ Matrix.BilinearMulScheme m n p r`,
  bridging `SatisfiesBrent`, `IsExact` (over all associative rings), `IsTernary`, `naiveAddCost`,
  `standard`, and `strassen`.
- **`CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic`**: reused directly via
  `Scheme.satisfiesBrent_iff_toCslibTensor_eq_mm` and `Scheme.exists_satisfiesBrent_iff_rank_mm`,
  certifying `Cslib.Tensor.Rank r (Cslib.Tensor.mm m n p)` over arbitrary commutative rings.
- **`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank`**: reused directly via
  `Matrix.rank_map_of_field` (field-homomorphism invariance of all three isotropy polynomials),
  `Matrix.rank_eq_zero_iff`, and `Matrix.exists_mul_eq_one_of_rank_eq_card`.
- **`Mathlib`**: `Matrix`, `Matrix.GeneralLinearGroup`, `Matrix.rank`, `MvPolynomial`,
  `Polynomial`, `Equiv.Perm`, and `Relation.ReflTransGen`.

## Source Correspondence

| Source item (`main.tex`) | Primary Lean declaration(s) |
| :--- | :--- |
| Brent equations (Eq. (1), `L170–182`) | `Scheme.SatisfiesBrent`, `Scheme.satisfiesBrent_iff_isExact`, `Scheme.satisfiesBrent_iff_toBilinearMulScheme`, `Scheme.exists_satisfiesBrent_iff_rank_mm` |
| Ternary set `Z_T` & ring transfer (`L73, 100, 255`) | `Scheme.IsTernary`, `Scheme.satisfiesBrent_map`, `Scheme.satisfiesBrent_intCast` |
| Example `(2, 2, 3 : 11)` (`L185–250`) | `example223`, `example223_satisfiesBrent`, `example223_isExact`, `example223_rank_mm`, `example223_isTernary`, `example223_m1`, `example223_c11`, `example223_totalNnz`, `example223_naiveAddCost` |
| Core flip / plus / split / reduce (`L261–298`) | `Scheme.satisfiesBrent_flipU`, `Scheme.satisfiesBrent_flipV`, `Scheme.satisfiesBrent_flipW`, `Scheme.satisfiesBrent_flipWSigned`, `Scheme.satisfiesBrent_flipU'`, `Scheme.satisfiesBrent_flipV'`, `Scheme.satisfiesBrent_flipW'`, `Scheme.satisfiesBrent_flipW'Signed`, `Scheme.flipUInv_flipU`, `Scheme.flipU_involutive_charTwo`, `Scheme.satisfiesBrent_plusU`, `Scheme.satisfiesBrent_plusU'`, `Scheme.satisfiesBrent_splitU`, `Scheme.satisfiesBrent_reduceUV`, `Scheme.coreStep_reflTransGen_preserves_brent`, `Scheme.ternaryCoreStep_reflTransGen_preserves` |
| Meta operators & block composition (`L299–320`) | `Scheme.satisfiesBrent_projectP`, `Scheme.satisfiesBrent_projectPPruned`, `projectPPrunedFin`, `Scheme.satisfiesBrent_extendP`, `Scheme.satisfiesBrent_mergePFin`, `Scheme.satisfiesBrent_doubleP`, `Scheme.satisfiesBrent_kronProductFin`, `Scheme.isTernary_kronProductFin`, `Scheme.satisfiesBrent_swapSizes`, `Scheme.satisfiesBrent_strassenBlockCompose`, `Scheme.satisfiesBrent_blockDecompose2x2`, `Scheme.satisfiesBrent_strassenPaddedBlock` |
| Algorithm 1 (`L356–381`) | `randomWalkStep`, `randomWalk`, `randomWalkStep_sound`, `randomWalk_sound`, `randomWalk_witness`, `randomWalk_flipU'_witness` |
| Algorithm 2 (`L396–425`) | `resizeStep`, `resize`, `applyResizeOp_project_nonzero`, `resizeStep_sound`, `resize_sound`, `resize_witness`, `resizeProject_prunes_zeros_witness` |
| One-bit packed ternary arithmetic (`L444–480`) | `PackedTernary`, `PackedTernary64`, `PackedTernary.add_valid_iff`, `PackedTernary.decode_add_of_valid`, `PackedTernary.sub_valid_iff`, `PackedTernary.decode_sub_of_valid`, `PackedTernary.beq_iff_decode_eq`, `PackedTernary.bne_iff_decode_ne`, `PackedTernary.isNeg_iff_decode_eq_neg`, `PackedTernary.add_encodeMatrix_valid_iff`, `PackedTernary.sub_encodeMatrix_valid_iff`, `packed64_flip_witness` |
| Sign symmetry breaking & Example (`L482–565`) | `Scheme.signNormalize`, `Scheme.signNormalize_satisfiesBrent_iff`, `Scheme.signNormalize_isTernary_iff`, `Scheme.signNormalize_isSignNormalized`, `Scheme.eq_or_eq_neg_U_iff_eq_of_isSignNormalized`, `Scheme.eq_or_eq_neg_V_iff_eq_of_isSignNormalized`, `signNormalize_exampleSignRaw`, `exampleSignNorm_w_not_signNormalized` |
| de Groote isotropy & invariants (`L567–585`) | `Scheme.sandwich`, `Scheme.sandwich_satisfiesBrent_iff`, `Scheme.typeInvariant_sandwich`, `Scheme.symmetricInvariant_rename`, `Scheme.symmetricInvariant_sandwich`, `Scheme.symmetricInvariant_cycleLeft`, `Scheme.symmetricInvariant_swapUV`, `Scheme.rankSumPolynomial_sandwich`, `Scheme.rankSumPolynomial_swapUW`, `typeInvariant_exampleSignNorm`, `rankSumPolynomial_exampleSignNorm`, `typeInvariant_exampleSignNorm_ne_standard222` |
| Additive complexity metric (`L96, 712`) | `Scheme.naiveAddCost`, `Scheme.naiveAddCost_add_eq_totalNnz`, `Scheme.naiveAddCost_eq_totalNnz_sub` |

## Formalization Notes

- **Row vs. column phrasing in Section 3.6 (`main.tex:485` vs. `main.tex:556–558`)**: The prose
  at `main.tex:485` refers to normalizing "the first non-zero coefficient in each column of the $U$
  and $V$ matrices", whereas the explicit example and commentary at `main.tex:489–559` normalize
  each *row* of the displayed `U` and `V` matrices (each row representing one flattened factor
  matrix `U⁽ˡ⁾` or `V⁽ˡ⁾`). The formalization follows the mathematical convention demonstrated in
  `main.tex:489–561`, verified by `signNormalize_exampleSignRaw : exampleSignRaw.signNormalize =
  exampleSignNorm`.
- **Canonical zero-masking for bitwise comparison (`main.tex:450, 474–478`)**: The bitwise
  comparison formulas `a = b`, `a ≠ b`, and `a = -b` require sign bits to be `0` wherever the
  corresponding `digits` bit is `0` (`PackedTernary.IsCanonical`, `signs &&& digits = signs`).
  This invariant is preserved unconditionally by `PackedTernary.encode`, `add`, `sub`, and `neg`,
  and its necessity for `beq` is witnessed by `PackedTernary.beq_not_sound_without_canonical`.
- **Non-degeneracy condition for `nnz - 2r - mp` (`main.tex:712`)**: The subtraction formula
  `totalNnz - 2*r - m*p` coincides with the per-form unshared addition count `naiveAddCost`
  whenever `Nonempty n` and no left or right factor matrix `U l` or `V l` is identically zero
  (exactness automatically guarantees every output entry receives at least one non-zero `W`
  coefficient, `Scheme.exists_W_ne_zero_of_satisfiesBrent`). This equivalence is proved as
  `Scheme.naiveAddCost_add_eq_totalNnz` and `Scheme.naiveAddCost_eq_totalNnz_sub`.
