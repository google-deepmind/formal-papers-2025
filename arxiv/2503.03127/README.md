# Positive Definiteness of 4th-Order 3-Dimensional Symmetric Tensors with Entries -1, 0, 1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Li Ye and Yisheng Song, *"Positive Definiteness of $4$th Order
$3$-Dimensional Symmetric Tensors with entries $-1$, $0$, $1$"*.

## Formalization Notes

This file documents the literal statement discrepancies identified during the Lean 4 formalization
of Li Ye and Yisheng Song, *"Positive Definiteness of $4$th Order $3$-Dimensional Symmetric Tensors
with entries $-1$, $0$, $1$"* (`arXiv:2503.03127v1`, submitted 2025-03-05;
`main.tex`). Each entry includes a compiled-source citation, a
formally verified Lean 4 counterexample on genuine objects satisfying the source hypotheses, and the
repaired statement proved in the corresponding module.

### 1. Parenthesization ambiguity in Theorem 3.12 and Corollary 3

* **Source location**: `main.tex` (`arXiv:2503.03127v1`), Theorem
  `\label{th3.12}` clause `(b)` (line 1215) and Corollary `\label{cor3}` clause `(b)` (line 1451).
* **Discrepancy**: In both clauses `(b)`, the printed condition reads
  "$t_{iijk}t_{iiij}t_{iiik}=1$, $t_{ijjk}=t_{ijkk}=0$ or $t_{iijk}t_{ijjk}t_{ijkk}=1$ with
  $t_{iiij}t_{ijkk}=1$, and $t_{1122}=t_{2233}=t_{1133}=1$" (with $t_{ijjj}=0$,
  $t_{iiij}t_{jkkk}t_{ikkk}=1$ in `\label{th3.12}` and $t_{iiij}=t_{jkkk}t_{ikkk}$ in
  `\label{cor3}`). If read flatly as
  `(t_{iijk} t_{iiij} t_{iiik} = 1 ∧ t_{ijjk} = t_{ijkk} = 0) ∨ (t_{iijk} t_{ijjk} t_{ijkk} = 1 ∧ t_{iiij} t_{ijkk} = 1)`,
  the constraint $t_{iijk}t_{iiij}t_{iiik}=1$ is omitted from the second disjunct, permitting tensors
  that are neither positive semidefinite nor positive definite. (In the source proofs at lines 1261
  and 1304, both subcases maintain $t_{iijk}t_{iiij}t_{iiik}=1$.)
* **Verified counterexample (`Papers/arxiv_2503_03127/OneZeroTwoNegEdges.lean`)**:
  `erratum1Counterexample` (`∈ \widehat{\mathcal{E}}_{4,3}`) has edge entries $(t_{0001}, t_{0111}) = (-1, 0)$,
  $(t_{1112}, t_{1222}) = (-1, 1)$, $(t_{0002}, t_{0222}) = (1, -1)$, pair-diagonal entries
  $t_{0011} = t_{1122} = t_{0022} = 1$, and mixed entries $(t_{0012}, t_{0112}, t_{0122}) = (1, -1, -1)$.
  It satisfies the unparenthesized right-hand side at `(0, 1, 2)`
  (`th3_12_unscoped_counterexample`, `cor3_unscoped_counterexample`), yet evaluates to `-1487 < 0` at
  `![6, 4, -3]` (`erratum1Counterexample_homogForm_neg`), yielding formal negations
  `th3_12_unscoped_not_iff` and `cor3_unscoped_not_iff`.
* **Repaired formalization**: `th3_12` and `cor3` (`OneZeroTwoNegEdges.lean`) scope
  $t_{iijk}t_{iiij}t_{iiik}=1$ across both disjuncts:
  `t_{iijk} * t_{iiij} * t_{iiik} = 1 ∧ ((t_{ijjk} = 0 ∧ t_{ijkk} = 0) ∨ (t_{iijk} * t_{ijjk} * t_{ijkk} = 1 ∧ t_{iiij} * t_{ijkk} = 1))`.

### 2a. Omitted single-nonzero-edge case `(i)` in Corollary 4

* **Source location**: `main.tex` (`arXiv:2503.03127v1`), Corollary
  `\label{cor4}` (lines 2546--2583).
* **Discrepancy**: For `T ∈ \mathcal{E}_{4,3}` with diagonal $t_{iiii}=0$, $t_{jjjj}=t_{kkkk}=1$,
  necessity forces $t_{iiij}=t_{iiik}=0$. Clauses `(a)`--`(h)` handle zero, two, three, or four
  nonzero entries among $(t_{ijjj}, t_{ikkk}, t_{jjjk}, t_{jkkk})$ together with the single-edge case
  `(c)` ($t_{jkkk}=\pm 1$, $t_{ijjj}=t_{jjjk}=t_{ikkk}=0$), while omitting the single-edge
  configuration $t_{ijjj}=\pm 1$, $t_{ikkk}=t_{jjjk}=t_{jkkk}=0$. Because the zero diagonal $i$ is
  not symmetric with $k$ under permutation of `(i, j, k)`, this case is not covered by `(c)`.
* **Verified counterexample (`Papers/arxiv_2503_03127/Cor4Counterexamples.lean`)**:
  `erratum2aCounterexample` (`∈ \mathcal{E}_{4,3}`) has diagonal $(0, 1, 1)$, single nonzero edge
  $t_{0111}=1$, pair-diagonal entries $t_{0011}=t_{0022}=t_{1122}=1$, and zero mixed entries. Its
  quartic form is `(x 1 ^ 2 + 2 * x 0 * x 1) ^ 2 + 2 * x 0 ^ 2 * x 1 ^ 2 + x 2 ^ 4 + 6 * x 0 ^ 2 * x 2 ^ 2 + 6 * x 1 ^ 2 * x 2 ^ 2 ≥ 0`
  (`erratum2aCounterexample_isPosSemidef`), yet `cor4_literal_2a_counterexample` and
  `cor4_literal_2a_not_iff` prove that it fails every clause `(a)`--`(h)` (even when `(a_4)` is
  quantified over distinct indices).
* **Repaired formalization**: `cor4` (`Cor4SingleZeroDiag.lean`) includes clause `(i)`
  (`cor4_suff_i`): $t_{ijjj}=\pm 1$, $t_{ikkk}=t_{jjjk}=t_{jkkk}=0$, with either `(i_1)` zero mixed
  entries and $t_{iijj}=1$, $t_{iikk},t_{jjkk}\in\{0,1\}$, or `(i_2)` $t_{iijk}=t_{ijjk}=0$,
  $t_{ijkk}=\pm 1$, $t_{0011}=t_{1122}=t_{0022}=1$.

### 2b. Fixed-index vs. permuted-index `(a_4)` in Corollary 4

* **Source location**: `main.tex` (`arXiv:2503.03127v1`), Corollary
  `\label{cor4}`, clause `(a_4)` (line 2554).
* **Discrepancy**: The literal text of clause `(a_4)` pins the indices `(i, j, k)` of
  $t_{iijk}=\pm 1$, $t_{ijjk}=t_{ijkk}=0$, $t_{iijj}=t_{iikk}=1$, $t_{jjkk}\in\{0,1\}$ to the same
  triple `(i, j, k)` specifying $t_{iiii}=0$, $t_{jjjj}=t_{kkkk}=1$ (and adds a fragmented phrase
  *"the other one is $1$ or $-1$"*). When $t_{iiii}=0$ breaks three-fold index symmetry, choosing the
  isolated nonzero mixed entry to be $t_{ijjk}=\pm 1$ with $t_{iijj}=t_{jjkk}=1$ and $t_{iikk}=0$ is
  positive semidefinite (`x_1^4 + x_2^4 + 6 x_1^2 (x_0 + x_2)^2 ≥ 0`) yet fails the fixed-`(i, j, k)`
  clause `(a_4)`.
* **Verified counterexample (`Papers/arxiv_2503_03127/Cor4Counterexamples.lean`)**:
  `erratum2bCounterexample` (`∈ \mathcal{E}_{4,3}`) has diagonal $(0, 1, 1)$, all edge entries zero,
  $t_{0011}=t_{1122}=1$, $t_{0022}=0$, and $t_{0112}=1$. Its quartic form equals
  `x 1 ^ 4 + x 2 ^ 4 + 6 * x 1 ^ 2 * (x 0 + x 2) ^ 2 ≥ 0` (`erratum2bCounterexample_isPosSemidef`),
  while `cor4_literal_2b_counterexample` and `cor4_literal_2b_not_iff` establish that it violates
  every fixed-`(i, j, k)` clause of `\label{cor4}` even with `(i)` included.
* **Repaired formalization**: `cor4` (`Cor4SingleZeroDiag.lean`) quantifies clause `(a_4)` over a
  distinct triple `(a, b, c) : Fin 3`, matching `\label{th3.1}`.

### 3. Fixed-index `(a_4)` and extra `|t_{iijk}| = 1` constraint in Corollary 5

* **Source location**: `main.tex` (`arXiv:2503.03127v1`), Corollary
  `\label{cor5}`, clause `(a_4)` (line 2652).
* **Discrepancy**: For `T ∈ \mathcal{E}_{4,3}` with diagonal $t_{iiii}=t_{jjjj}=0$, $t_{kkkk}=1$,
  clause `(a_4)` literally reads *"Two of $\{t_{iijk},t_{ijjk},t_{ijkk}\}$ are $0$, the other one
  is $1$ or $-1$, and $t_{iijj}=t_{iikk}=1$ and $t_{jjkk}\in\{0,1\}$ with $|t_{iijk}|=1$"*. Because
  $t_{kkkk}=1$ fixes $k$ as the unique unit-diagonal index, choosing $t_{ijkk}=\pm 1$,
  $t_{iijk}=t_{ijjk}=0$, $t_{iikk}=t_{jjkk}=1$, and $t_{iijj}=0$ produces a positive semidefinite
  tensor (`x_2^4 + 6(x_0 x_2 ± x_1 x_2)^2 ≥ 0`) that violates both fixed-`(i, j, k)`
  $t_{iijj}=t_{iikk}=1$ and `|t_{iijk}| = 1`.
* **Verified counterexample (`Papers/arxiv_2503_03127/DegenerateDiag.lean`)**:
  `erratum3Counterexample` (`∈ \mathcal{E}_{4,3}`) has diagonal $(0, 0, 1)$, all edge entries zero,
  $t_{0011}=0$, $t_{0022}=t_{1122}=1$, $t_{0012}=t_{0112}=0$, and $t_{0122}=-1$. Its quartic form
  equals `x 2 ^ 4 + 6 * (x 0 * x 2 - x 1 * x 2) ^ 2 ≥ 0` (`erratum3Counterexample_isPosSemidef`),
  while `cor5_literal_counterexample` and `cor5_literal_not_iff` formally refute the literal
  `\label{cor5}` equivalence both with and without `|t_{iijk}| = 1`.
* **Repaired formalization**: `cor5` (`DegenerateDiag.lean`) quantifies clause `(a_4)` over a
  distinct triple `(a, b, c) : Fin 3` matching `\label{th3.1}`, omitting `|t_{iijk}| = 1`.

## Source & Attribution

- **Title**: *Positive Definiteness of $4$th Order $3$-Dimensional Symmetric Tensors with entries $-1$, $0$, $1$*
- **Author(s)**: Li Ye, Yisheng Song
- **Copyright**: Copyright © 2025 Li Ye, Yisheng Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.03127 (`arXiv:2503.03127v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, preliminary lemmas, equations, theorems, corollaries,
and remarks in the compiled source `main.tex` (`arXiv:2503.03127v1`,
submitted `2025-03-05`; labels numbered `3.2`, `3.4`, `3.6`, `3.7`, and `3.11` are absent from the
source manuscript). All results are proved unconditionally **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) over canonical `CubicTensor 4 3 ℝ` and polynomial
carriers.

Four literal statement ambiguities or omissions in `\label{th3.12}`,
and `\label{cor5}` are documented, formally refuted on genuine tensors in `\mathcal{E}_{4,3}` and
`\widehat{\mathcal{E}}_{4,3}`, and proved in repaired form; see [Formalization Notes](#formalization-notes).

## Source-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2503_03127` and are re-exported by
[`Papers/arxiv_2503_03127.lean`](Papers/arxiv_2503_03127/).

### Section 2: Preliminaries and 2D Reductions

| Source label | Declaration(s) | Module |
| :--- | :--- | :--- |
| `\mathcal{E}_{m,n}`, `\widehat{\mathcal{E}}_{m,n}` | `InSetE`, `InHatSetE` | [`Basic.lean`](Papers/arxiv_2503_03127/Basic.lean) |
| `\label{def1}` | `def1_psd`, `def1_pd` | [`Basic.lean`](Papers/arxiv_2503_03127/Basic.lean) |
| `\label{lem:21}` | `lem2_1` | [`Basic.lean`](Papers/arxiv_2503_03127/Basic.lean) |
| `\eqref{4-2homo}` | `eq_4_2homo` | [`Basic.lean`](Papers/arxiv_2503_03127/Basic.lean) |
| `\label{lem:22}` | `lem2_2_psd`, `lem2_2_pd` | [`Basic.lean`](Papers/arxiv_2503_03127/Basic.lean) |
| `\label{lem:23}` | `lem2_3_psd`, `lem2_3_pd` | [`Basic.lean`](Papers/arxiv_2503_03127/Basic.lean) |
| `\label{lem:24}` | `lem2_4_psd`, `lem2_4_pd` | [`Basic.lean`](Papers/arxiv_2503_03127/Basic.lean) |
| `\label{lem:25}` | `lem2_5` | [`Basic.lean`](Papers/arxiv_2503_03127/Basic.lean) |
| `\label{lem:26}` | `lem2_6` | [`Basic.lean`](Papers/arxiv_2503_03127/Basic.lean) |
| `\eqref{eq:2}`, `\eqref{eq:3}` | `eq2`, `eq3` | [`Basic.lean`](Papers/arxiv_2503_03127/Basic.lean) |

### Section 3: Classification of 4th-Order 3-Dimensional Symmetric `{-1, 0, 1}` Tensors

| Source label | Declaration(s) | Module |
| :--- | :--- | :--- |
| `\label{th3.1}` | `th3_1` | [`AllZeroAndSignedEdges.lean`](Papers/arxiv_2503_03127/AllZeroAndSignedEdges.lean) |
| `\label{cor1}` | `cor1` | [`AllZeroAndSignedEdges.lean`](Papers/arxiv_2503_03127/AllZeroAndSignedEdges.lean) |
| `\label{th3.3}` | `th3_3` | [`AllZeroAndSignedEdges.lean`](Papers/arxiv_2503_03127/AllZeroAndSignedEdges.lean) |
| `\label{th3.5}` | `th3_5` | [`AllZeroAndSignedEdges.lean`](Papers/arxiv_2503_03127/AllZeroAndSignedEdges.lean) |
| `\label{th3.8}` | `th3_8` | [`ZeroPlusThreeEdges.lean`](Papers/arxiv_2503_03127/ZeroPlusThreeEdges.lean) |
| `\label{th3.9}` | `th3_9` | [`ZeroPlusTwoEdges.lean`](Papers/arxiv_2503_03127/ZeroPlusTwoEdges.lean) |
| `\label{th3.10}` | `th3_10` | [`ZeroPlusEdges.lean`](Papers/arxiv_2503_03127/ZeroPlusEdges.lean) |
| `\label{cor2}` | `Th3_1Condition`, `Th3_8Condition`, `Th3_9Condition`, `Th3_10Condition`, `cor2` | [`ZeroPlusEdges.lean`](Papers/arxiv_2503_03127/ZeroPlusEdges.lean) |
| `\label{th3.12}` | `th3_12` (with Erratum 1 counterexamples `erratum1Counterexample`, `th3_12_unscoped_not_iff`) | [`OneZeroTwoNegEdges.lean`](Papers/arxiv_2503_03127/OneZeroTwoNegEdges.lean) |
| `\label{cor3}` | `cor3` (with Erratum 1 counterexamples `cor3_unscoped_counterexample`, `cor3_unscoped_not_iff`) | [`OneZeroTwoNegEdges.lean`](Papers/arxiv_2503_03127/OneZeroTwoNegEdges.lean) |
| `\label{th3.13}` | `th3_13` | [`ZeroZeroOneEdge.lean`](Papers/arxiv_2503_03127/ZeroZeroOneEdge.lean) |
| `\label{th3.14}` | `th3_14` | [`ZeroNegOneTh314.lean`](Papers/arxiv_2503_03127/ZeroNegOneTh314.lean) |
| `\label{th3.15}` | `th3_15` | [`ZeroNegOneEdges.lean`](Papers/arxiv_2503_03127/ZeroNegOneEdges.lean) |
| `\label{r1}` | `r1_exists_neg`, `r1` | [`ZeroNegOneEdges.lean`](Papers/arxiv_2503_03127/ZeroNegOneEdges.lean) |
| `\label{cor4}` | `cor4` (supported by [`Cor4Augment.lean`](Papers/arxiv_2503_03127/Cor4Augment.lean), [`Cor4Sufficiency.lean`](Papers/arxiv_2503_03127/Cor4Sufficiency.lean), [`Cor4Refutations.lean`](Papers/arxiv_2503_03127/Cor4Refutations.lean), [`Cor4ProdNonzero.lean`](Papers/arxiv_2503_03127/Cor4ProdNonzero.lean); Errata 2a & 2b counterexamples in [`Cor4Counterexamples.lean`](Papers/arxiv_2503_03127/Cor4Counterexamples.lean)) | [`Cor4SingleZeroDiag.lean`](Papers/arxiv_2503_03127/Cor4SingleZeroDiag.lean) |
| `\label{cor5}` | `cor5` (with Erratum 3 counterexamples `erratum3Counterexample`, `cor5_literal_not_iff`) | [`DegenerateDiag.lean`](Papers/arxiv_2503_03127/DegenerateDiag.lean) |
