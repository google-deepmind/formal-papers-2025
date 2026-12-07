# Extensions of the Standard Representation of the Braid Group to the Singular Braid Group (`arXiv:2504.09256v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of Mohamad N. Nasser's paper *On extensions of the
standard representation of the braid group to the Singular Braid group* (`arXiv:2504.09256v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of
Mohamad N. Nasser, *On extensions of the standard representation of the braid group to the Singular
Braid group* (`arXiv:2504.09256v1`, `main.tex`).

### 1. Missing $n \ge 3$ Hypothesis in Theorem 9 (Section 2, line 274 of `arXiv:2504.09256v1`)

- **Source statement**: Theorem 9 (Section 2, line 274 of `main.tex`) states without a
  restriction on $n$ that the complex standard representation
  $\rho_S : B_n \to GL_n(\mathbb{C})$ is irreducible if and only if $t \neq 1$.
- **Note**: The equivalence holds for all $n \ge 3$, but fails for $n = 2$
  (and trivially for $n \le 1$, where $\mathbb{C}^n$ has dimension $0$ or $1$). When $n = 2$,
  for every $t \in \mathbb{C}^\times$, choosing $\alpha \in \mathbb{C}$ with $\alpha^2 = t$ makes
  $v_0 = (\alpha, 1)^T \in \mathbb{C}^2$ an eigenvector of
  $\rho_S(\sigma_1) = \begin{pmatrix} 0 & t \\ 1 & 0 \end{pmatrix}$ with eigenvalue $\alpha$,
  spanning a proper nonzero $B_2$-invariant subspace.
- **Formalization**:
  - Counterexample at $n = 2$:
    `Papers.arxiv_2504_09256.not_standardBraidRepComplex_two_isIrreducible` in
    `Papers/arxiv_2504_09256/Representations.lean`.
  - Repaired equivalence for all $n \ge 3$:
    `Papers.arxiv_2504_09256.standardBraidRepComplex_isIrreducible_iff` in
    `Papers/arxiv_2504_09256/Representations.lean`.

### 2. Unconstrained Outer Diagonal Scalar $u \in (\mathbb{Z}[t^{\pm 1}])^\times$ in Theorem 13 (Section 3, lines 334–364 of `arXiv:2504.09256v1`)

- **Source statement**: Theorem 13 (Section 3, lines 334–364 of `main.tex`, `arXiv:2504.09256v1`) states that for
  $n \ge 3$, every representation $\rho'_S : SB_n \to GL_n(\mathbb{Z}[t^{\pm 1}])$ extending
  $\rho_S : B_n \to GL_n(\mathbb{Z}[t^{\pm 1}])$ acts on $\tau_i$ ($1 \le i \le n - 1$) as
  $$I_{i-1} \oplus \begin{pmatrix} a & ct \\ c & a \end{pmatrix} \oplus I_{n-i-1}$$
  with $1$'s on the diagonal entries outside rows and columns $\{i, i+1\}$.
- **Note**: In the proof of Theorem 13 (line 492), the defining relations of
  $SB_n$ yield $a_2 = i_1$, equating the outer diagonal entries of $\rho'_S(\tau_1)$ and
  $\rho'_S(\tau_2)$ to a common invertible element $u \in (\mathbb{Z}[t^{\pm 1}])^\times$,
  without forcing $u = 1$. In fact, for any $a, c \in \mathbb{Z}[t^{\pm 1}]$ and any unit
  $u \in (\mathbb{Z}[t^{\pm 1}])^\times$ (such as $u = -1$ or $u = t$) with
  $a^2 - t c^2 \in (\mathbb{Z}[t^{\pm 1}])^\times$, setting
  $$\rho'_S(\tau_i) = u I_{i-1} \oplus \begin{pmatrix} a & ct \\ c & a \end{pmatrix} \oplus u I_{n-i-1}$$
  satisfies all defining relations `(1)`–`(7)` of $SB_n$ and restricts to $\rho_S$ on $B_n$.
  In particular, for $a = 1$, $c = 0$, and $u = -1$, $\rho'_S(\tau_1) = \mathrm{diag}(1, 1, -1, \dots, -1) \neq I_n$.
  The form stated in Theorem 13 holds precisely when $\rho'_S$ is local in the sense of
  Definition 5, i.e. $u = 1$.
- **Formalization**:
  - Counterexample with $u = -1$:
    `Papers.arxiv_2504_09256.exists_singularBraidExtensionLaurent_ne_unscaled` in
    `Papers/arxiv_2504_09256/SingularExtensionsThree.lean`.
  - Complete classification with outer unit $u \in R^\times$ and local specialization ($u = 1$):
    `Papers.arxiv_2504_09256.singularBraidExtension_eq_of_three_le` and
    `Papers.arxiv_2504_09256.singularBraidExtension_local_eq_of_three_le` in
    `Papers/arxiv_2504_09256/SingularExtensionsThree.lean`.

### 3. Missing $n \ge 3$ Hypothesis in Theorem 16 (Section 4.1, lines 551–585 of `arXiv:2504.09256v1`)

- **Source statement**: Theorem 16 (Section 4.1, lines 551–585 of `main.tex`, `arXiv:2504.09256v1`, following
  Lemma 14 at line 504 with $n \ge 2$) states without a lower bound $n \ge 3$ that an extension
  $\rho'_S : SB_n \to GL_n(\mathbb{C})$ of the form determined in Section 3 is irreducible when
  $t \neq 1$, and when $t = 1$ is irreducible if and only if $a + c \neq 1$.
- **Note**: For $n = 2$, $\rho'_S : SB_2 \to GL_2(\mathbb{C})$ is reducible
  for every $t \in \mathbb{C}^\times$ and every $a, c \in \mathbb{C}$ with $a^2 - t c^2 \neq 0$:
  choosing $\alpha \in \mathbb{C}$ with $\alpha^2 = t$, the vector $v_0 = (\alpha, 1)^T$ is a
  simultaneous eigenvector of $\rho'_S(\sigma_1)$ (with eigenvalue $\alpha$) and
  $\rho'_S(\tau_1)$ (with eigenvalue $a + c \alpha$), spanning a $1$-dimensional $SB_2$-invariant
  subspace. Both claims of Theorem 16 hold for all $n \ge 3$.
- **Formalization**:
  - Counterexample at $n = 2$:
    `Papers.arxiv_2504_09256.not_singularStandardBraidRepComplex_two_isIrreducible` in
    `Papers/arxiv_2504_09256/IrreducibilityAndFaithfulness.lean`.
  - Amended statements for all $n \ge 3$:
    `Papers.arxiv_2504_09256.singularStandardBraidRepComplex_isIrreducible_of_ne_one` and
    `Papers.arxiv_2504_09256.singularStandardBraidRepComplex_one_isIrreducible_iff` in
    `Papers/arxiv_2504_09256/IrreducibilityAndFaithfulness.lean`.

## Source & Attribution

- **Title**: *On extensions of the standard representation of the braid group to the Singular Braid group*
- **Author(s)**: Mohamad N. Nasser
- **Copyright**: Copyright © 2025 Mohamad N. Nasser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.09256 (`arXiv:2504.09256v1`); arXiv math.RT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Results

All mathematical definitions, lemmas, theorems, and proof arguments in `arXiv:2504.09256v1` are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Monoid and group presentations (Section 2, Definitions 1–3)**:
  - Classical braid group $B_n$ (`TauCeti.BraidGroup n`), singular braid monoid $SM_n$
    (`SingularBraidMonoid n`), singular braid group $SB_n$ (`SingularBraidGroup n`), virtual
    singular braid monoid $VSM_n$ (`VirtualSingularBraidMonoid n`), and virtual singular braid group
    $VSB_n$ (`VirtualSingularBraidGroup n`), together with canonical homomorphisms
    `B_n →* SB_n`, `B_n →* VSB_n`, `SB_n →* VSB_n`, forgetful retractions, and injectivity proofs.
- **Local representations & the standard representation (Section 2, Definitions 4–8 & Theorems 9–10)**:
  - Local and homogeneous representations of $B_n$, $SM_n$, and $SB_n$; explicit constructions of
    the Burau representation $\rho_B$, the $F$-representation $\rho_F$, and the standard
    representation $\rho_S : B_n \to GL_n(R)$ (over `LaurentPolynomial ℤ` and `ℂ`).
  - Complete proof of Sysoeva's irreducibility criterion (`standardBraidRepComplex_isIrreducible_iff`:
    $\rho_S : B_n \to GL_n(\mathbb{C})$ is irreducible iff $t \neq 1$ for $n \ge 3$, with counterexample
    at $n = 2$) and unfaithfulness (`not_injective_standardBraidRepLaurent`: $\rho_S$ is unfaithful
    for all $n \ge 3$ because $[P_n, P_n] \le \ker(\rho_S)$).
- **Classification of extensions of $\rho_S$ to $SB_n$ (Section 3, Theorems 12–13)**:
  - Complete classification of extensions $\rho'_S : SB_2 \to GL_2(R)$ (`singularBraidExtension_two_eq`).
  - Complete classification of extensions $\rho'_S : SB_n \to GL_n(R)$ for all $n \ge 3$
    (`singularBraidExtension_eq_of_three_le`), showing that $\rho'_S(\tau_i)$ has diagonal block
    $\begin{pmatrix} a & ct \\ c & a \end{pmatrix}$ at $\{i, i+1\}$ and a common unit scalar
    $u \in R^\times$ on remaining diagonal entries, specializing to $u = 1$ under the local
    representation condition (`singularBraidExtension_local_eq_of_three_le`).
- **Irreducibility and unfaithfulness of $\rho'_S$ (Section 4, Lemmas 14–15 & Theorems 16–17)**:
  - Subgroup irreducibility inheritance (`IsIrreducibleMatrixRep.of_subgroup`), basis-vector
    generation at $t = 1$ (`eq_top_of_single_mem_singular`), and complete irreducibility criterion
    for $n \ge 3$ (`singularStandardBraidRepComplex_isIrreducible_of_ne_one` and
    `singularStandardBraidRepComplex_one_isIrreducible_iff`, with $n = 2$ counterexample).
  - Unfaithfulness of every extension $\rho'_S : SB_n \to GL_n(\mathbb{Z}[t^{\pm 1}])$ for all
    $n \ge 3$ (`not_injective_of_isSingularBraidExtension_laurent`) and containment of
    $[P_n, P_n]$ in $\ker(\rho'_S)$.
- **Classification of extensions of $\rho_S$ to $VSB_2$ (Section 5, Theorem 19)**:
  - Explicit construction of all five families $\rho''_{S_1}, \dots, \rho''_{S_5} : VSB_2 \to GL_2(R)$
    and complete classification of extensions of $\rho_S$ to $VSB_2$
    (`virtualSingularBraidExtension_two_classification`).

## Module Map

| Module | Source Section | Contents |
| --- | --- | --- |
| `Papers/arxiv_2504_09256/Presentations.lean` | Section 2 (Defs. 1–3) | Presentations of $SM_n$, $SB_n$, $VSM_n$, $VSB_n$ and canonical homomorphisms |
| `Papers/arxiv_2504_09256/Representations.lean` | Section 2 (Defs. 4–8, Thm. 9) | Local representations, $\rho_B$, $\rho_F$, $\rho_S$, and irreducibility ($n \ge 3$) |
| `Papers/arxiv_2504_09256/SingularExtensions.lean` | Section 2 (Def. 5), Section 3 (Thm. 12) | Local representations of $SM_n$/$SB_n$, singular standard families, and $n = 2$ classification |
| `Papers/arxiv_2504_09256/SingularExtensionsThree.lean` | Section 3 (Thm. 13) | Classification of extensions of $\rho_S$ to $SB_n$ for $n \ge 3$ and outer-scalar counterexample |
| `Papers/arxiv_2504_09256/IrreducibilityAndFaithfulness.lean` | Section 2 (Thm. 10), Section 4 (Lems. 14–15, Thms. 16–17) | Irreducibility criteria ($n \ge 3$), $n = 2$ counterexample, and unfaithfulness of $\rho_S$ and $\rho'_S$ |
| `Papers/arxiv_2504_09256/VirtualExtensions.lean` | Section 5 (Thm. 19) | Classification of extensions of $\rho_S$ to $VSB_2$ into five families |
| `## Formalization Notes` | Formalization Notes | Source discrepancies documented with counterexamples and amended theorems |
