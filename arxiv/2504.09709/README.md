# A Permutation-Based Approach to the $q$-Deformation of the Dynkin Operator

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Darij Grinberg and Ekaterina A. Vassilieva, *A permutation based approach to the $q$-deformation of the Dynkin Operator* (`arXiv:2504.09709v2`, arXiv math.CO, 2026).

## Source & Attribution

- **Title**: *A permutation based approach to the $q$-deformation of the Dynkin Operator*
- **Author(s)**: Darij Grinberg, Ekaterina A. Vassilieva
- **Copyright**: Copyright © 2026 Darij Grinberg, Ekaterina A. Vassilieva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.09709 (`arXiv:2504.09709v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, proposition, theorem, corollary, numerical example, and Remark 1's counterexample in the compiled source `20241107GrinbergVassilieva.tex` (`arXiv:2504.09709v2`, lines 1–761 up to `\end{document}`, with `\includecomment{vershort}` and `\excludecomment{verlong}`) is formalized in Lean 4 with zero `sorry`s.

Three minor boundary-guard discrepancies in `arXiv:2504.09709v2` are documented in [Formalization Notes](#formalization-notes), proved false by explicit Lean counterexamples over $\mathbb{Q}$, and formalized in repaired form together with all downstream results:

1. **Missing $n > 0$ guard in Corollary 2 (`corollary.zerocoeffs`, line 594)**: When $n = 0$, $\mathbf{V}_0^{(q)} = 0$ while $\mathbf{B}_\varnothing = 1$, falsifying all four literal biconditional clauses at $I = K = \varnothing$ (`corollary_zerocoeffs_literal_false_at_zero`; repaired in `corollary_zerocoeffs`).
2. **Missing $n > 0$ guards in Section 1.3 (`eq.Vn=cycs`, lines 258, 298, 310–311)**: Under $\mathbb{N} = \{0, 1, \dots\}$, at $n = 0$ the empty cycle product equals $1 \neq 0 = \mathbf{V}_0^{(q)}$ (`dynkinQ_zero_n_ne_prod_cycle`), $\mathbf{V}_0^{(0)} = 0 \neq 1$ (`dynkinQ_zero_param_zero_n_ne_one`), and $1 \in S_0$ has an empty peak set without being a V-permutation (`isEmptyPeakSet_one_zero_n_and_not_isVPerm`, `dynkinQ_neg_one_zero_n_ne_emptyPeakSet_sum`); all are proved under `0 < n`.
3. **Missing $p > 1$ and $n > 0$ guards in Section 3.3 (`L714`, `L718–721`)**: At $n = 1, p = 1, q = 1$, `1` has order $1 \le 1$ yet $\mathbf{V}_1^{(1)}\Sigma_1 = \Sigma_1$ is not a proper subspace (`range_dynkinLeftMul_eq_top_at_one`; repaired with `1 < p` in `range_dynkinLeftMul_lt_top_of_le`); and the Section 3.3 item 1 display (`L718–721`) inherits $0 < n$ from Theorem 2 (`thm.vnq`), failing literally at $n = 0, I = \varnothing$ (`dynkinQ_neg_one_mul_basisB_zero_n`; repaired in `dynkinQ_neg_one_mul_basisB`).

Remark 1 (lines 726–735) establishes that for $n = 7$ and $q = e^{\pi i/3}$, left multiplication by $\mathbf{V}_7^{(q)}$ on $\Sigma_7$ has a nontrivial Jordan block for eigenvalue $1$ and is not diagonalizable (`remark1_nontrivial_jordan_block_and_not_diagonalizable`), and closes with an open question on whether the $0$-eigenvalue of $\mathbf{V}_n^{(q)}$ is semisimple (which makes no claimed theorem).

## Shared Canonical Carriers

Rather than duplicating symmetric-group, composition, and descent-algebra foundations locally, this formalization states its definitions and theorems directly on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- Permutations and group algebra: `Equiv.Perm (Fin n)` and `MonoidAlgebra k (Equiv.Perm (Fin n))`
- Permutation descent sets and Coxeter right descents: `Equiv.Perm.descentSet` (`PaperLib.Combinatorics.Derangements.Excedance`) and `TauCeti.permCoxeterSystem` (`TauCeti.GroupTheory.Perm.Coxeter`)
- Integer compositions and coarsening/refinement: `List ℕ+`, `NSym.compWeight`, `NSym.compsOfWeight`, `NSym.Coarsens` (`PaperLib.Combinatorics.NoncommSymmetricFunction.{Basic,Ribbon}`)
- Descent-set / composition bijection: `DualEquivalence.descentSetToComp`, `DualEquivalence.compToDescentSet`, `DualEquivalence.descentSetCompEquiv` (`PaperLib.Combinatorics.DualEquivalence.Quasisymmetric`)
- Nonnegative composition matrices, Solomon's Mackey formula, and descent subalgebra: `DescentAlgebra.bElemSet`, `DescentAlgebra.bElem`, `DescentAlgebra.NonnegCompMatrix`, `NonnegCompMatrix.readComp`, `DescentAlgebra.bElem_mul_bElem`, `DescentAlgebra.descentSubalgebra` (`PaperLib.Combinatorics.Enumerative.DescentAlgebra`)
- $q$-integers: `QAnalogue.qInt` (`PaperLib.RingTheory.HabiroRing.QAnalogue`)

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Compositions.lean`](Papers/arxiv_2504_09709/Compositions.lean) | §1.1 (lines 173–190) | `coarsens_iff_exists_flatten`, `compSplit`, `compSplitRight`, `subset_iff_coarsens_descentSetToComp`, `subsetSplit`, `subsetSplitRight` |
| [`CompositionSplits.lean`](Papers/arxiv_2504_09709/CompositionSplits.lean) | §1.1, §2.1–2.2, §3.3 | `n_sub_lt_getLast_descentSetToComp_iff`, `mergeAdj`, `cutPoint`, `prod_map_subsetSplitRight_erase_cutPoint` |
| [`DescentBasis.lean`](Papers/arxiv_2504_09709/DescentBasis.lean) | §1.2 (lines 191–208) | `permDescentSet`, `toComp`, `basisD`, `basisB`, `basisB_eq_bElem`, `basisB_eq_sum_basisD`, `basisD_eq_sum_basisB`, `linearIndependent_basisB` |
| [`DescentAlgebra.lean`](Papers/arxiv_2504_09709/DescentAlgebra.lean) | §1.2 (`prop.solmac`, Ex. 1) | `reducedReadingWord`, `contingencyMatrices`, `contingencyMatrixEquiv`, `coeffB`, `basisB_mul_basisB`, `descentSubalgebra`, `finrank_descentSubalgebra`, `example1_coeffB` |
| [`DynkinOperator.lean`](Papers/arxiv_2504_09709/DynkinOperator.lean) | §1.3, §2.1 (`proposition.vnqd`) | `IsVPerm`, `IsEmptyPeakSet`, `dynkinQ`, `dynkinOp`, `prefixCycle`, `dynkinQ_eq_prod_cycle`, `dynkinQ_eq_sum_basisD`, `dynkinQ_zero_n_ne_prod_cycle` |
| [`QIntegers.lean`](Papers/arxiv_2504_09709/QIntegers.lean) | §2.2, §3.3 (`s_n^{(p)}`) | `QAnalogue.qInt`, `qInt_inv_mul_pow`, `qInt_dvd_add_eq`, `sum_subseq_qInt_eq_neg_prod_qInt`, `pFib`, `compsAvoidMult`, `card_compsAvoidMult_eq_pFib` |
| [`SurvivorInvolution.lean`](Papers/arxiv_2504_09709/SurvivorInvolution.lean) | §2.1 (`thm.vnk` involution) | `NoZeroColMatrix`, `IsSurvivorMatrix`, `survivorFlip`, `survivorEquiv`, `coeffB_dynkinPiece_mul_basisB_eq_sum_survivor` |
| [`DynkinAction.lean`](Papers/arxiv_2504_09709/DynkinAction.lean) | §2.1 (`thm.vnk`, Ex. 2), §2.2 (`thm.vnq`) | `coeffB_dynkinPiece_mul_basisB`, `example2_coeffB`, `coeffB_dynkinQ_mul_basisB`, `dynkinQ_mul_basisB` |
| [`IdempotenceAndSpectrum.lean`](Papers/arxiv_2504_09709/IdempotenceAndSpectrum.lean) | §3.1–3.2 (Corollaries 1–3) | `dynkinOp_mul_basisB`, `dynkinOp_sq`, `dynkinOp_idempotent`, `corollary_zerocoeffs`, `dynkinLeftMul`, `dynkinEigenval`, `charpoly_dynkinLeftMul`, `hasEigenvalue_dynkinLeftMul_iff`, `dynkinEigenval_eq_zero_iff_of_isPrimitiveRoot` |
| [`ImageDimension.lean`](Papers/arxiv_2504_09709/ImageDimension.lean) | §3.3 (Corollary 4, `eq.linrel0q.1`–`2`, `L718–721`) | `coeffB_eq_zero_of_dvd_getLast`, `coeffB_erase_cutPoint_eq_neg`, `finrank_range_dynkinLeftMul_of_not_rootOfUnity`, `finrank_range_dynkinLeftMul_of_isPrimitiveRoot`, `range_dynkinLeftMul_eq_top_at_one`, `dynkinQ_neg_one_mul_basisB`, `dynkinQ_neg_one_mul_basisB_zero_n` |
| [`NonDiagonalizability.lean`](Papers/arxiv_2504_09709/NonDiagonalizability.lean) | §3.3 (Remark 1, `L726–735`) | `sq_sub_add_one_eq_zero_of_isPrimitiveRoot_six`, `dynkinLeftMul_seven_eigenspace_one_lt_genEigenspace`, `exists_nontrivial_jordan_chain_dynkinLeftMul_seven`, `not_isSemisimple_dynkinLeftMul_seven`, `not_exists_isDiag_toMatrix_dynkinLeftMul_seven`, `remark1_nontrivial_jordan_block_and_not_diagonalizable` |

## Verification

- Build: `lake build`
- Linters, axioms & module system: `lake exe runLinter --no-build` and `lake env .lake/build/bin/module-system 'Papers.arxiv_2504_09709'`

## Formalization Notes

This section records boundary-guard discrepancies observed when formalizing Darij Grinberg and Ekaterina A. Vassilieva, *A permutation based approach to the $q$-deformation of the Dynkin Operator* (`arXiv:2504.09709v2`, `20241107GrinbergVassilieva.tex`). Each entry cites the exact compiled source location, states a verified counterexample under standard Lean axioms, and documents the repaired statement proved in `Papers/arxiv_2504_09709/`.

---

### 1. Missing $n > 0$ hypothesis in Corollary 2 (`corollary.zerocoeffs`)

- **Source location**: `20241107GrinbergVassilieva.tex:591–599` (`arXiv:2504.09709v2`, Section 3.2, `corollary.zerocoeffs`; with macro `\NN := \mathbb{N}` defined as nonnegative integers at line 44).
- **Statement discrepancy**: The source states:
  > Let $\mathbf{k}$ be a field of characteristic $0$. Fix $n \in \mathbb{N}$ and $q \in \mathbf{k}$ and $I, K \subseteq [n-1]$.
  > 1. If $q$ is a primitive $p$-th root of unity for $p > 1$, then $[\mathbf{B}_K]\mathbf{V}_n^{(q)}\mathbf{B}_I = 0$ iff $I \nsubseteq K$ or $\overline{K \mid I}$ contains a multiple of $p$.
  > 2. If $q = 1$, then $[\mathbf{B}_K]\mathbf{V}_n^{(q)}\mathbf{B}_I = 0$ iff $I \neq \varnothing$.
  > 3. If $q = 0$, then $[\mathbf{B}_K]\mathbf{V}_n^{(q)}\mathbf{B}_I = 0$ iff $I \neq K$.
  > 4. If $q$ is nonzero and not a root of unity, then $[\mathbf{B}_K]\mathbf{V}_n^{(q)}\mathbf{B}_I = 0$ iff $I \nsubseteq K$.

  When $n = 0$, the index range $[0] = \varnothing$ is empty, so $\mathbf{V}_0^{(q)} = \sum_{k=1}^0 (-q)^{k-1}\mathbf{D}_{[k-1]} = 0$, while $\mathbf{B}_\varnothing = 1 \in \mathbf{k} S_0$. Consequently, for $I = K = \varnothing \subseteq [-1] = \varnothing$,
  $$[\mathbf{B}_\varnothing]\mathbf{V}_0^{(q)}\mathbf{B}_\varnothing = 0$$
  for every $q \in \mathbf{k}$, refuting all four biconditional clauses simultaneously (in particular, the proof at line 602 invokes $\mathbf{V}_n^{(0)} = \mathrm{id}$, which itself requires $n > 0$).
- **Formalized counterexamples and non-vacuity** (`Papers/arxiv_2504_09709/IdempotenceAndSpectrum.lean`, standard Lean axioms only):
  - `Papers.arxiv_2504_09709.coeffB_dynkinQ_mul_basisB_zero_n`: shows `coeffB k 0 K (dynkinQ k 0 q * basisB k 0 I) = 0` for any commutative ring `k` and `q : k`.
  - `Papers.arxiv_2504_09709.corollary_zerocoeffs_counterexample_primitiveRoot`: refutes clause 1 over $\mathbb{Q}$ at $n = 0, I = K = \varnothing, q = -1, p = 2$ (where $\overline{\varnothing \mid \varnothing} = ()$).
  - `Papers.arxiv_2504_09709.corollary_zerocoeffs_counterexample_one`: refutes clause 2 over $\mathbb{Q}$ at $n = 0, I = K = \varnothing, q = 1$.
  - `Papers.arxiv_2504_09709.corollary_zerocoeffs_counterexample_zero`: refutes clause 3 over $\mathbb{Q}$ at $n = 0, I = K = \varnothing, q = 0$.
  - `Papers.arxiv_2504_09709.corollary_zerocoeffs_counterexample_not_rootOfUnity`: refutes clause 4 over $\mathbb{Q}$ at $n = 0, I = K = \varnothing, q = 2$.
  - `Papers.arxiv_2504_09709.corollary_zerocoeffs_literal_false_at_zero`: combined four-clause refutation at $n = 0$.
  - `Papers.arxiv_2504_09709.corollary_zerocoeffs_nonvacuous`: non-vacuity witness at $n = 1, k = \mathbb{Q}$.
- **Repair**: Require $n > 0$ (`hn : 0 < n`). All four repaired equivalences are proved in `Papers.arxiv_2504_09709.corollary_zerocoeffs` (and individual `coeffB_dynkinQ_mul_basisB_eq_zero_iff_*` theorems).

---

### 2. Missing $n > 0$ guards in Section 1.3 cycle-product expansion and specializations (`eq.Vn=cycs`, lines 258, 298, 310–311)

- **Source location**: `20241107GrinbergVassilieva.tex:258, 298, 310–311` (`arXiv:2504.09709v2`, Section 1.3; under the standing convention `\NN := \mathbb{N} = \{0, 1, 2, \dots\}` at lines 44, 159, and 291).
- **Statement discrepancy**: Without explicitly excluding $n = 0$, the source writes:
  1. Cycle-product formulas `\mathbf{V}_n = \prod_{i=2}^n (1 - \mathrm{cyc}_{i,\dots,1})` (`eq.Vn=cycs`, line 258) and `\mathbf{V}_n^{(q)} = \prod_{i=2}^n (1 - q\,\mathrm{cyc}_{i,\dots,1})` (line 298). At $n = 0$, the empty product over $2 \le i \le 0$ equals $1 \in \mathbf{k} S_0$, whereas the sum over V-permutations of $S_0$ is $\mathbf{V}_0^{(q)} = 0$ because $[0] = \varnothing$ admits no valley index $k \in [0]$.
  2. Line 311 states $\mathbf{V}_n^{(0)} = \mathrm{id} \in \mathbf{k} S_n$ and identifies $\mathbf{V}_n^{(-1)}$ (sum of all V-permutations) with the sum of all permutations having an empty peak set. At $n = 0$, $\mathbf{V}_0^{(0)} = 0 \neq 1$, while the unique permutation $\mathrm{id} \in S_0$ vacuously has an empty peak set yet is not a V-permutation, so $\mathbf{V}_0^{(-1)} = 0 \neq 1 = \sum_{w \in S_0,\, \mathrm{Peak}(w) = \varnothing} w$.
- **Formalized counterexamples and non-vacuity** (`Papers/arxiv_2504_09709/DynkinOperator.lean`, standard Lean axioms only):
  - `Papers.arxiv_2504_09709.isEmptyPeakSet_one_zero_n_and_not_isVPerm`: witnesses `IsEmptyPeakSet (1 : Equiv.Perm (Fin 0)) ∧ ¬ IsVPerm (1 : Equiv.Perm (Fin 0))`.
  - `Papers.arxiv_2504_09709.dynkinQ_zero_param_zero_n_ne_one`: proves `dynkinQ ℚ 0 0 = 0 ∧ dynkinQ ℚ 0 0 ≠ 1`.
  - `Papers.arxiv_2504_09709.dynkinQ_neg_one_zero_n_ne_emptyPeakSet_sum`: proves `dynkinQ ℚ 0 (-1) = 0 ≠ 1` against the empty-peak-set sum in $\mathbb{Q} S_0$.
  - `Papers.arxiv_2504_09709.dynkinQ_zero_n_ne_prod_cycle`: proves for every $q \in \mathbb{Q}$ that the empty cycle product equals `1` while `dynkinQ ℚ 0 q ≠ 1`.
  - `Papers.arxiv_2504_09709.dynkinQ_sec13_nonvacuous`: verifies all repaired formulas at $n = 1, 2$ over $\mathbb{Q}$.
- **Repair**: Require $n > 0$ (`hn : 0 < n`) in `Papers.arxiv_2504_09709.isVPerm_iff_isEmptyPeakSet`, `Papers.arxiv_2504_09709.dynkinQ_zero_param`, `Papers.arxiv_2504_09709.dynkinQ_neg_one`, `Papers.arxiv_2504_09709.dynkinQ_eq_prod_cycle`, and `Papers.arxiv_2504_09709.dynkinOp_eq_prod_cycle`.

---

### 3. Missing $p > 1$ and $n > 0$ guards in Section 3.3 image-properness remark and `q = -1` display (`L714`, `L718–721`)

- **Source location**: `20241107GrinbergVassilieva.tex:714, 718–721` (`arXiv:2504.09709v2`, Section 3.3).
- **Statement discrepancy**:
  1. **Line 714 (`p > 1` omitted)**: Following Corollary 4 (`corollary.rank`), line 714 remarks that $\mathbf{V}_n^{(q)}\Sigma_n$ is a proper subspace of $\Sigma_n$ whenever $q$ is a root of unity of order $\le n$, without repeating the hypothesis $p > 1$ from Corollary 4. When $n = 1$, $p = 1$, and $q = 1$, $q$ is a primitive $1$-st root of unity of order $1 \le 1$, yet $\mathbf{V}_1^{(1)} = 1$, so $\mathbf{V}_1^{(1)}\Sigma_1 = \Sigma_1$ is not a proper subspace.
  2. **Lines 718–721 (`n > 0` inherited from `thm.vnq`)**: The Section 3.3 item 1 display (Eq. `(3.5)`) invokes Theorem 2 (`thm.vnq`, which fixes $n > 0$ at line 496) without repeating $n > 0$ in its formula for $\mathbf{V}_n^+ \mathbf{B}_I$. Literally at $n = 0$ and $I = \varnothing$, $\mathbf{V}_0^{(-1)} \mathbf{B}_\varnothing = 0$, whereas the right-hand side evaluates to $2^0 (-1)^{0 - 1 - 0} \mathbf{B}_\varnothing = -1 \neq 0$.
- **Formalized counterexamples and non-vacuity** (`Papers/arxiv_2504_09709/ImageDimension.lean`, standard Lean axioms only):
  - `Papers.arxiv_2504_09709.range_dynkinLeftMul_eq_top_at_one`: proves `IsPrimitiveRoot (1 : ℚ) 1 ∧ 1 ≤ 1 ∧ LinearMap.range (dynkinLeftMul ℚ 1 1) = ⊤ ∧ ¬ LinearMap.range (dynkinLeftMul ℚ 1 1) < ⊤`.
  - `Papers.arxiv_2504_09709.dynkinQ_neg_one_mul_basisB_zero_n`: proves at $n = 0, I = \varnothing$ over $\mathbb{Q}$ that the left-hand side of lines 718–721 equals `0` while the right-hand side equals `-1`.
  - `Papers.arxiv_2504_09709.corollary_rank_nonvacuous` and `Papers.arxiv_2504_09709.dynkinQ_neg_one_mul_basisB_nonvacuous`: witness non-vacuity of the repaired statements at $(n = 3, p = 2, q = -1)$ and $(n = 1, I = \varnothing)$.
- **Repair**: Require `hp : 1 < p` in `Papers.arxiv_2504_09709.range_dynkinLeftMul_lt_top_of_le` and `hn : 0 < n` in `Papers.arxiv_2504_09709.dynkinQ_neg_one_mul_basisB`.
