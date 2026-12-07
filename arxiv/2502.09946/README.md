# Formalization of arXiv:2502.09946

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hai Jin, *Graded automorphisms of quantum affine spaces*, computing the
$\mathbb{N}$-graded automorphism group $\mathrm{Aut}_{\mathrm{gr}}(\mathcal{O}_{\mathbf{q}}(k^n))$
of an arbitrary multi-parameter quantum affine space over a field $k$ as a semidirect product of a
block-diagonal general linear group with a quotient of compatible permutations.

## Formalization Notes

Documented statement discrepancies between `main.tex`
(`arXiv:2502.09946`) and the formalized Lean 4 results, together with compiling counterexamples
and amended statements.

---

### 1. Missing $s = n$ Range in Equation `(2.2)` of `\label{lemmaquantumplane1}` and `\label{remarkquantumplane1}`

1. **Source location**: `main.tex`, Section 2.1, lines 124–138 and lines 140–146.
2. **Explanation**:
   - In `\label{lemmaquantumplane1}` (lines 126–130), Equations `(2.1)` and `(2.2)` are written as
     a single aligned system with one trailing quantifier
     `\forall\ 1 \le i < j \le n,\ 1 \le s < t \le n`. Literally read, this restricts the index
     `s` in `(2.2)` (`(q_{ij} - 1) m_{is} m_{js} = 0`) to `1 \le s < n`, leaving `s = n`
     unconstrained (whereas the proof on lines 133–137 considers all `x_s^2`, `1 \le s \le n`, as
     in `[AC1996, Lemma 1.4.1]`).
   - Likewise, `\label{remarkquantumplane1}` (lines 140–146) states that `(2.1)–(2.2)` is
     equivalent to the unrestricted system for `\forall\ 1 \le i, j, s, t \le n`, which requires
     `(2.2)` to hold for all `1 \le s \le n` (including `s = n`).
3. **Compiling Lean counterexample** (`Papers/arxiv_2502_09946/Examples.lean`):
   Take `n = 2`, `k = ℚ`, $\mathbf{q} = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$
   (`counterexampleAlevChamarieQ`), and $\mathbf{m} = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}
   \in \mathrm{GL}_2(\mathbb{Q})$ (`counterexampleAlevChamarieMat`):
   - `QuantumAffineSpace.isMultAntisymmetric_counterexampleAlevChamarieQ`: $\mathbf{q}$ satisfies
     the standing multiplicative antisymmetry assumption.
   - `QuantumAffineSpace.counterexampleAlevChamarie_literal_eq1` and
     `QuantumAffineSpace.counterexampleAlevChamarie_literal_eq2`: both `(2.1)` and `(2.2)` hold
     under the literal quantifier `∀ i j s t, i < j → s < t → ...`.
   - `QuantumAffineSpace.transposeGL_counterexampleAlevChamarie_notMem_autMatrixSubgroup`:
     `transposeGL counterexampleAlevChamarieMat ∉ autMatrixSubgroup counterexampleAlevChamarieQ`.
   - `QuantumAffineSpace.counterexampleAlevChamarie_all_indices_fail`: the unrestricted `(2.2)`
     equation fails at `(i, j, s) = (0, 1, 1)` (`s = n` in 1-based indexing).
4. **Amended statements** (`Papers/arxiv_2502_09946/AutMatrix.lean`):
   - `QuantumAffineSpace.transposeGL_mem_autMatrixSubgroup_iff_alevChamarie` and
     `QuantumAffineSpace.alevChamarie_iff_all_indices` quantify `(2.2)` over `∀ i j s: Fin n,
     i < j → (q i j - 1) * m.val i s * m.val j s = 0` (`1 \le s \le n`).

---

### 2. Left-Multiplication Permutation Convention in `\label{lemskel}` Part `(2)`

1. **Source location**: `main.tex`, Section 3 lines 235–245
   (definition of $\mathbf{r}_\pi$) and Section 4 lines 517–538 (`\label{lemskel}` part (2)),
   with related index formulas in the proofs of `\label{lemmaPhi0}` (lines 543–548),
   `\label{lemmaPhi2}` (lines 550–558), and `\label{theoremmain}` (lines 560–603).
2. **Explanation**:
   The paper defines the permutation matrix $\mathbf{r}_\pi = (r_{ij})$ by
   $r_{ij} = \delta_{i, \pi(j)}$ (so $\mathbf{r}_{\pi \sigma} = \mathbf{r}_\pi \mathbf{r}_\sigma$
   and $\mathbf{r}_\pi$ acts on column vectors by permuting coordinates via $\pi$). Under this
   matrix-multiplication convention, left multiplication of an arbitrary matrix $\mathbf{m}$ by
   $\mathbf{r}_\pi$ shifts row indices by $\pi^{-1}$:
   $$(\mathbf{r}_\pi \mathbf{m})_{ij} = \sum_{l} \delta_{i, \pi(l)} m_{lj} = m_{\pi^{-1}(i), j},$$
   whereas $(\mathbf{r}_{\pi^{-1}} \mathbf{m})_{ij} = m_{\pi(i), j}$. Consequently:
   - In `\label{lemskel}` part (2), the proof uses $m_{\pi(i)j} = 0$ for $B(i) \neq B(j)$
     (part (1)), which shows $\mathbf{r}_{\pi^{-1}} \mathbf{m} \in \mathrm{Im}\,\Phi$ (i.e.,
     $\mathbf{m} = \mathbf{r}_\pi \mathbf{g}$ with $\mathbf{g} \in \mathrm{Im}\,\Phi$), whereas
     $\mathbf{r}_\pi \mathbf{m}$ need not lie in $\mathrm{Im}\,\Phi$ whenever $\pi^2$ fails to
     preserve blocks.
   - Similarly, in the proof of `\label{lemmaPhi0}`,
     $(\mathbf{r}_\pi \mathbf{m} \mathbf{r}_{\pi^{-1}})_{ij} = m_{\pi^{-1}(i), \pi^{-1}(j)}$
     rather than $m_{\pi(i), \pi(j)}$, and in the proofs of `\label{lemmaPhi2}` and
     `\label{theoremmain}` the factorization uses $\mathbf{r}_{\pi^{-1}} \mathbf{m} \in \mathrm{Im}\,\Phi$.
     The statements of `\label{lemmaPhi0}`, and all
     corollaries hold verbatim as written.
3. **Compiling Lean counterexample** (`Papers/arxiv_2502_09946/Examples.lean`):
   Over $\mathbb{Q}$, take $\mathbf{q} = \mathtt{exampleMatrixQ2}\;2$ (from Section 3's Examples,
   a multiplicatively antisymmetric $3 \times 3$ matrix with pairwise distinct rows),
   $\pi = (0\;1\;2) \in \mathcal{P}_{\mathbf{q}}$, and $\mathbf{m} = \mathbf{r}_\pi \in
   M(\mathcal{O}_{\mathbf{q}}(\mathbb{Q}^3))$, so $\pi \in \mathrm{Skel}(\mathbf{m})$:
   - `QuantumAffineSpace.isMultAntisymmetric_exampleMatrixQ2_two`
   - `QuantumAffineSpace.counterexampleAutMatrix_mem_autMatrixSubgroup`
   - `QuantumAffineSpace.counterexamplePerm_mem_skeletonSet`
   - `QuantumAffineSpace.permMatrixGL_mul_notMem_blockDiagSubgroup_exampleMatrixQ2_two`:
     `permMatrixGL ℚ counterexamplePerm * counterexampleAutMatrix ∉ blockDiagSubgroup (exampleMatrixQ2 (2 : ℚ))`
     (its $(2, 0)$ entry is $1$ while blocks are singletons).
4. **Amended statement** (`Papers/arxiv_2502_09946/MainTheorem.lean`,
   `Papers/arxiv_2502_09946/Examples.lean`):
   - `QuantumAffineSpace.permMatrixGL_inv_mul_mem_blockDiagSubgroup`:
     `permMatrixGL k π⁻¹ * m ∈ blockDiagSubgroup q`.
   - `QuantumAffineSpace.eq_permMatrixGL_mul_blockDiag`:
     `∃ g ∈ blockDiagSubgroup q, m = permMatrixGL k π * g`.
   - `QuantumAffineSpace.permMatrixGL_inv_mul_mem_blockDiagSubgroup_exampleMatrixQ2_two`: confirms
     `permMatrixGL ℚ counterexamplePerm⁻¹ * counterexampleAutMatrix ∈ blockDiagSubgroup (exampleMatrixQ2 (2 : ℚ))`.

---

### 3. Dihedral Group Order and Characteristic-2 Condition in Section 4 Examples

1. **Source location**: `main.tex`, Section 4 `Examples`, lines
   612–628 (specifically line 627).
2. **Explanation**:
   - Line 627 describes the dihedral group $D_4$ (isomorphic to $\mathcal{P}_{\mathbf{q}}$, whose
     $8$ elements are explicitly listed on line 625) as "the dihedral group of order $4$" rather
     than order $8$.
   - The block decomposition $B_1 = \{1, 2\}$, $B_2 = \{3, 4\}$ and the identifications
     $\mathcal{I}_{\mathbf{q}} \cong C_2^2$, $\mathcal{P}_{\mathbf{q}} \cong D_4$,
     $\mathcal{P}_{\mathbf{q}} / \mathcal{I}_{\mathbf{q}} \cong C_2$ implicitly assume
     $-1 \neq 1$ in $k$ (i.e., $\mathrm{char}(k) \neq 2$). Over a field of characteristic $2$,
     $-1 = 1$, so the matrix $\mathbf{q}$ reduces to the $4 \times 4$ all-ones matrix, yielding
     $1$ block and $\mathcal{P}_{\mathbf{q}} = S_4$ of order $24$.
3. **Compiling Lean witnesses and counterexamples** (`Papers/arxiv_2502_09946/Examples.lean`):
   - Order of $D_4$ for `(-1 : k) ≠ 1`:
     `QuantumAffineSpace.card_compatiblePermSubgroup_exampleMatrixQ4` (`= 8`) and
     `QuantumAffineSpace.compatiblePermExampleMatrixQ4DihedralEquiv` (`≃* DihedralGroup 4`).
   - Characteristic-2 collapse over `ZMod 2`:
     `QuantumAffineSpace.exampleMatrixQ4_zmod2_eq_allOnes`,
     `QuantumAffineSpace.blockCount_exampleMatrixQ4_zmod2` (`= 1`), and
     `QuantumAffineSpace.card_compatiblePermSubgroup_exampleMatrixQ4_zmod2` (`= 24`).
4. **Amended statements** (`Papers/arxiv_2502_09946/Examples.lean`):
   All results for `exampleMatrixQ4 k` state the explicit hypothesis `(hchar : (-1 : k) ≠ 1)`,
   culminating in `QuantumAffineSpace.gradedAutExampleMatrixQ4MulEquiv` of order-$8$ dihedral
   symmetry `(GL (Fin 2) k × GL (Fin 2) k) ⋊[swapGLProdAction k] Multiplicative (ZMod 2)`.

## Source & Attribution

- **Title**: *Graded automorphisms of quantum affine spaces*
- **Author**: Hai Jin
- **Source**: https://arxiv.org/abs/2502.09946 (`arXiv:2502.09946v1`), *Proceedings of the
  American Mathematical Society* (2025), DOI: https://doi.org/10.1090/proc/17093
- **Copyright**: Copyright © 2025 Hai Jin.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Distributed without warranties (CC BY 4.0 Section 5).
- **Modifications**: The Lean 4 formalization modules (`Papers/arxiv_2502_09946.lean` and
  `Papers/arxiv_2502_09946/*.lean`), this `README.md` are an AI-generated
  adaptation of the source preprint. No endorsement by the original author is implied.

## Scope

- **Scope**: Complete formalization of all definitions, lemmas, propositions, theorems,
  corollaries, and concrete examples in `main.tex` (Sections 1–4),
  built on `Mathlib`, `PaperLib.QuantumGroups.QuantumAffineSpace` (multi-parameter quantum
  affine space $\mathcal{O}_{\mathbf{q}}(R^n)$ via its ordered PBW monomial basis and standard
  $\mathbb{N}$-grading), and `PaperLib.RingTheory.GradedAlgebra.Equiv` (graded algebra
  automorphisms).
- **Discrepancies**: Three statement discrepancies and related proof-index conventions in
  `main.tex` are documented with compiling Lean counterexamples and amended statements in
  `## Formalization Notes`.

## Module Overview

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2502_09946/CompatiblePermutations.lean` | Section 3 (`\label{skeleton}`–`\label{lemmaiq}`) | `skeletonSet`, `exists_mem_skeletonSet`, `permMatrix`, `permMatrixGL`, `compatiblePermSubgroup`, `exampleMatrixQ1`, `exampleMatrixQ2`, `block`, `blockQuotient`, `blockCount`, `blockPartition`, `blockDecompEquiv`, `block_eq_tfae`, `image_block_eq_block_apply`, `compatiblePermToBlockQuotientPerm`, `invariantPermSubgroup`, `instNormalInvariantPermSubgroup`, `invariantPermSubgroup_eq_ker` |
| `Papers/arxiv_2502_09946/BlockDiagonal.lean` | Section 4 ($\Phi$, canonical splitting section) | `blockDiagEmbedding`, `blockDiagFinEmbedding`, `blockDiagIdxEmbedding`, `blockDiagSubgroup`, `mem_blockDiagSubgroup_iff`, `permMatrixGL_conj_mem_blockDiagSubgroup`, `permMatrixGL_mem_blockDiagSubgroup_of_mem_invariantPermSubgroup`, `ordRep`, `blockPermSection`, `blockPermMatrixSection`, `blockPermConjAction`, `blockPermFinConjAction`, `blockPermIdxConjAction` |
| `Papers/arxiv_2502_09946/AutMatrix.lean` | Section 2 (`\label{lemmaquantumplane1}`–`\label{corollaryquantumplane}`), Section 3 | `GradedAut`, `gradedAutRep`, `gradedAutRep_injective`, `autMatrixSubgroup`, `gradedAutMulEquivAutMatrix`, `transposeGL_mem_autMatrixSubgroup_iff_alevChamarie`, `alevChamarie_iff_all_indices`, `transposeGL_mem_autMatrixSubgroup_iff`, `mem_autMatrixSubgroup_tfae`, `mem_autMatrixSubgroup_iff`, `permMatrixGL_mem_autMatrixSubgroup`, `skeletonSet_subset_compatiblePermSubgroup` |
| `Papers/arxiv_2502_09946/MainTheorem.lean` | Section 4 (`\label{lemskel}`, commutative & distinct-row corollaries, Section 1 `q_{ij} \ne 1` specialization) | `block_eq_of_mem_skeletonSet_mul_ne_zero`, `permMatrixGL_inv_mul_mem_blockDiagSubgroup`, `eq_permMatrixGL_mul_blockDiag`, `normal_blockDiagAutSubgroup`, `autMatrixToQuotientPerm`, `ker_autMatrixToQuotientPerm`, `autMatrixToQuotientPerm_surjective`, `autMatrixQuotientMulEquiv`, `autMatrixMulEquivSemidirect`, `gradedAutMulEquivSemidirect`, `gradedAutMulEquivSemidirectIdx`, `gradedAutAllOnesMulEquivGL`, `gradedAutMulEquivTorusSemidirect`, `gradedAutMulEquivTorusSemidirectOfOffDiagNeOne` |
| `Papers/arxiv_2502_09946/Examples.lean` | Section 4 $4 \times 4$ dihedral example, characteristic-2 sharpness, `\label{lemskel}`(2) and `\label{lemmaquantumplane1}` counterexamples, non-vacuity witnesses | `exampleMatrixQ4`, `blockCount_exampleMatrixQ4`, `invariantPermExampleMatrixQ4MulEquiv`, `compatiblePermExampleMatrixQ4DihedralEquiv`, `quotientExampleMatrixQ4MulEquiv`, `blockDiagExampleMatrixQ4MulEquiv`, `gradedAutExampleMatrixQ4MulEquiv`, `blockCount_exampleMatrixQ4_zmod2`, `permMatrixGL_mul_notMem_blockDiagSubgroup_exampleMatrixQ2_two`, `transposeGL_counterexampleAlevChamarie_notMem_autMatrixSubgroup` |
| `Papers/arxiv_2502_09946.lean` | Umbrella module | Re-exports all five paper modules |

## Main Structure Theorem

For any `n : ℕ`, field `k`, and multiplicatively antisymmetric parameter matrix
`q : Matrix (Fin n) (Fin n) k` (`q i i = 1` and `q i j * q j i = 1`):

- `QuantumAffineSpace.gradedAutMulEquivSemidirect` proves
  `GradedAut q ≃* (∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) ⋊[blockPermFinConjAction hq.mul_swap] (compatiblePermSubgroup q ⧸ invariantPermSubgroup q)`.
- `QuantumAffineSpace.gradedAutMulEquivSemidirectIdx` gives the indexed form over
  `Fin (blockCount q)`, matching $\left(\prod_{1 \le i \le m} \mathrm{GL}_{|B_i|}(k)\right) \rtimes (\mathcal{P}_{\mathbf{q}} / \mathcal{I}_{\mathbf{q}})$.
- `QuantumAffineSpace.gradedAutAllOnesMulEquivGL` recovers `GradedAut (allOnesMatrix k n) ≃* GL (Fin n) k` in the commutative case.
- `QuantumAffineSpace.gradedAutMulEquivTorusSemidirect` and
  `QuantumAffineSpace.gradedAutMulEquivTorusSemidirectOfOffDiagNeOne` recover
  `GradedAut q ≃* (Fin n → kˣ) ⋊[torusPermAction q] compatiblePermSubgroup q` when the rows of
  `q` are pairwise distinct (in particular, when `q i j ≠ 1` for all `i ≠ j`).
