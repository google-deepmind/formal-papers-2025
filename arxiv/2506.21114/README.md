# Proof Verification by Polynomial Fingerprinting (`arXiv:2506.21114v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization with standard Lean axioms of **Mihai Prunescu**,
*"Proof verification by polynomial fingerprinting"* (`arXiv:2506.21114v5`, `fingerprinting2.tex`;
preliminary version published as *"Polynomial fingerprinting for trees and formulas"* in
*Electronic Proceedings in Theoretical Computer Science* **427**, 2025, pp. 33–43,
DOI: `10.4204/EPTCS.427.3`).

> **Note on Theorem 5.1:** Section 5, Theorem 5.1 (`fingerprinting2.tex`,
> *"A matrix $A \in M_{2 \times 2}(\mathbb{Z}[x_1, x_2, \dots, x_n, \dots])$ represents at most one
> well formed expression (term or formula)"*) fails over the commutative polynomial matrix ring
> $M_{2 \times 2}(\mathbb{Z}[X_1, X_2, \dots])$ due to commutator cancellations between nested
> implications; we prove explicit zero-`sorry` counterexamples and refutations under standard Lean
> axioms (`Papers.arxiv_2506_21114.not_propFormula_encodeMatrix_injective`,
> `Papers.arxiv_2506_21114.not_rankedTree_encodeMatrix_injective`, and
> `Papers.arxiv_2506_21114.not_propFormula_fingerprint_injective`) alongside sharp positive
> unique-encoding theorems (`RankedTree.encodeFree_injective` and
> `RankedTree.encodeMatrix_injective_of_arity_le_one`). See `## Formalization Notes`.

## Formalization Notes

This section records one mathematical statement discrepancy encountered while formalizing Mihai
Prunescu, *"Proof verification by polynomial fingerprinting"* (`arXiv:2506.21114v5`,
`fingerprinting2.tex`; preliminary version in EPTCS 427, 2025, pp. 33–43), together with compiling
Lean 4 counterexamples on the paper's exact carriers and sharp positive counterpart theorems.

---

### 1. Section 5 (*Non-commutative representation of edges and nodes*), Theorem 5.1 (`fingerprinting2.tex`)

### Source statement (`arXiv:2506.21114v5`)

For formulas built over an alphabet such as $A = \{x, y, z, \neg, \rightarrow\}$ and encoded in
$M_{2 \times 2}(\mathbb{Z}[X_1, X_2, \dots])$ via distinct indeterminate upper-triangular matrices
$$A(v) = \begin{pmatrix} v & 1 \\ 0 & 1 \end{pmatrix}$$
and the recursive rules $[x] = A(X)$, $[y] = A(Y)$, $[z] = A(Z)$,
$[\neg \alpha] = A(N) + A(N_1)[\alpha]$, and
$[\alpha \rightarrow \beta] = A(I) + A(I_1)[\alpha] + A(I_2)[\beta]$, Theorem 5.1 states:

> *"A matrix $A \in M_{2 \times 2}(\mathbb{Z}[x_1, x_2, \dots, x_n, \dots])$ represents at most one
> well formed expression (term or formula)."*

In the inductive step for $\varphi = \alpha \rightarrow \beta$ in the Section 5 example
(`fingerprinting2.tex`), the argument notes that because every non-root term in
$[\varphi] = A(I) + A(I_1)[\alpha] + A(I_2)[\beta]$ is a matrix product starting with $A(I_1)$ or
$A(I_2)$ and individual products of elementary matrices have unique factorizations by Lemma 4.1,
one can uniquely separate the sum into $A(I_1)[\alpha]$ and $A(I_2)[\beta]$.

### Note

While Lemma 4.1 (`elemMatrixVarProd_injective`) holds unconditionally for **single products** of
elementary matrices $A(X_{i_1}) \cdots A(X_{i_n})$, linear combinations of such products in
$M_{2 \times 2}(\mathbb{Z}[X_1, X_2, \dots])$ are **not** linearly independent: the $(0, 0)$ entry
of a product $A(X_{i_1}) \cdots A(X_{i_n})$ is the **commutative** monomial
$X_{i_1} \cdots X_{i_n}$. More precisely, for any $r, s$ in a commutative ring $R$ and any
$M \in M_{2 \times 2}(R)$,
$$(A(r)A(s) - A(s)A(r))\,M =
  \begin{pmatrix} (r - s)\,M_{1,0} & (r - s)\,M_{1,1} \\ 0 & 0 \end{pmatrix}$$
(`Papers.arxiv_2506_21114.commutator_elemMatrix_mul`). Since $[T]_{1,0} = 0$
(`RankedTree.encodeMatrix_one_zero`) and $[T]_{1,1}$ equals the total vertex count $|T|$
(`RankedTree.encodeMatrix_one_one`), any two distinct subformulas $U \neq V$ with the same number
of vertices satisfy $(A(I_1)A(I_2) - A(I_2)A(I_1))([U] - [V]) = 0$.

Consequently, in the exact propositional language $\{x, y, z, \neg, \rightarrow\}$ of Section 5
over $M_{2 \times 2}(\mathbb{Z}[X, Y, Z, N, N_1, I, I_1, I_2])$:

1. **Direct matrix collision (`Trees.lean`)**: For the two distinct formulas
   $$\varphi_1 = (x \rightarrow y) \rightarrow (z \rightarrow x), \qquad
     \varphi_2 = (x \rightarrow z) \rightarrow (y \rightarrow x),$$
   we have $\varphi_1 \neq \varphi_2$ (`propCollisionPhi_ne`), yet
   $$[\varphi_1] - [\varphi_2] = (A(I_1)A(I_2) - A(I_2)A(I_1))([y] - [z]) = 0,$$
   so $[\varphi_1] = [\varphi_2]$ (`Papers.arxiv_2506_21114.propCollision_encodeMatrix_eq`), yielding the formal
   refutations `Papers.arxiv_2506_21114.not_propFormula_encodeMatrix_injective` and
   `Papers.arxiv_2506_21114.not_rankedTree_encodeMatrix_injective` (with standing-hypothesis
   non-vacuity witnessed by `Papers.arxiv_2506_21114.propFormula_encoding_nonvacuous`).
2. **Single-variable collision (`Trees.lean`)**: Even over a single variable $\{x\}$ and $\{\to\}$,
   taking $U = (x \to x) \to x$ and $V = x \to (x \to x)$ (both of vertex count $5$), the distinct
   formulas $(x \to U) \to (V \to x)$ and $(x \to V) \to (U \to x)$ have identical encoding
   matrices (`singleVarCollision_ne`, `Papers.arxiv_2506_21114.singleVarCollision_encodeMatrix_eq`).
3. **Full fingerprint collision (`Fingerprints.lean`)**: Taking $T_{xy} = x \to y$ and
   $T_{yx} = y \to x$, the distinct formulas
   $$\Phi_1 = (T_{xy} \to T_{xy}) \to (T_{yx} \to T_{xy}), \qquad
     \Phi_2 = (T_{xy} \to T_{yx}) \to (T_{xy} \to T_{xy})$$
   satisfy both $[\Phi_1] = [\Phi_2]$ and $[\Phi_1]_v = [\Phi_2]_v$ for every variable
   $v \in \{x, y, z\}$, so their full fingerprints coincide (`propFullFingerprintCollision_ne`,
   `Papers.arxiv_2506_21114.propFullFingerprintCollision_eq`), yielding the formal refutation
   `Papers.arxiv_2506_21114.not_propFormula_fingerprint_injective`.

*(Note: All homomorphic Modus Ponens and substitution identities in Sections 6 and 7 hold without
modification, because they are forward algebraic identities rather than injectivity claims. All
remaining claims in Sections 3–7 — Theorem 3.1, Lemma 4.1, Theorems 6.1, 6.2, and 7.1, and all
worked examples — hold independently of Theorem 5.1 injectivity and are formalized in full.)*

### Amended statements proved in Lean

In `Papers/arxiv_2506_21114/Trees.lean`, we formalize both the counterexamples above and the sharp
positive unique-encoding theorems capturing the intended tree-recovery argument:

- **Non-commutative free-algebra encoding (`RankedTree.encodeFree_injective`)**: Encoding each edge
  and vertex by its generator in the free associative $R$-algebra
  $R\langle \mathrm{EdgeVar}\,S \rangle$ (where path words do not commute) is unconditionally
  injective for **every** ranked signature $S$ and every nontrivial commutative ring $R$.
- **Unary signatures over $M_{2 \times 2}(R[X])$
  (`RankedTree.encodeMatrix_injective_of_arity_le_one`)**: Whenever every symbol of $S$ has arity
  $\le 1$, the $2 \times 2$ commutative polynomial matrix encoding `RankedTree.encodeMatrix` is
  unconditionally injective over every nontrivial commutative ring $R$.
- **Unconditional root symbol recovery (`RankedTree.root_eq_of_encodeMatrix_eq`)**: For arbitrary
  ranked signatures, `[T₁] = [T₂]` always implies `T₁.root = T₂.root`.

## Source & Attribution

- **Title**: *Proof verification by polynomial fingerprinting* (preliminary EPTCS version:
  *Polynomial fingerprinting for trees and formulas*)
- **Author**: Mihai Prunescu
- **Copyright**: Copyright © 2025 Mihai Prunescu (retained under the source license)
- **Source**: https://arxiv.org/abs/2506.21114 (`arXiv:2506.21114v5`, `fingerprinting2.tex`);
  preliminary version published in *Electronic Proceedings in Theoretical Computer Science*
  (EPTCS) 427, 2025, pp. 33–43, DOI: https://doi.org/10.4204/EPTCS.427.3
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 and provided "as-is"
  without warranties of any kind (see Section 5, *Disclaimer of Warranties and Limitation of
  Liability*, of https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2506_21114.lean` and
  `Papers/arxiv_2506_21114/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint `arXiv:2506.21114v5`, translating its
  mathematical definitions, theorems, examples, and proofs into Lean 4 (including explicit
  counterexamples, formal refutations, and positive repairs for Theorem 5.1 documented in
  `## Formalization Notes`). No endorsement by or affiliation with the original author or copyright holder is
  implied.

## Mathematical Scope

All sound definitions, lemmas, theorems, and worked examples in Sections 3–7 of
`arXiv:2506.21114v5` (plus formal refutations and sharp positive repairs for Theorem 5.1) are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external megatheorem or conjecture hypotheses:

1. **Schwartz–Zippel soundness bound** (Section 3, Theorem 3.1): over any finite field
   $\mathbb{F}$, a nonzero polynomial $f \in \mathbb{F}[x_1, \dots, x_n]$ of total degree $d$
   vanishes on at most a $d / |\mathbb{F}|$ fraction of $\mathbb{F}^n$
   (`Papers.arxiv_2506_21114.schwartzZippel_finiteField`), bounding the probability that two
   distinct $2 \times 2$ polynomial matrices agree at a uniformly chosen evaluation point
   (`Papers.arxiv_2506_21114.matrix_eval_eq_bound`).
2. **Elementary $2 \times 2$ polynomial matrices and unique product factorization** (Section 4,
   Definition 4.1 and Lemma 4.1): both the motivating four-variable matrix family
   $M(k) = \begin{pmatrix} x_{4k+1} & x_{4k+2} \\ x_{4k+3} & x_{4k+4} \end{pmatrix}$
   (`fourVarMatrix`, `fourVarMatrixProd_injective`) and the upper-triangular elementary matrices
   $A(x_i) = \begin{pmatrix} x_i & 1 \\ 0 & 1 \end{pmatrix}$ (`elemMatrix`, `elemMatrixVar`)
   satisfy unique factorization of matrix products (`elemMatrixVarProd_injective`,
   `elemMatrixVarProd_injective_fin`, `elemMatrixVarProd_length_eq`).
3. **Tree and formula matrix encodings** (Section 5, Definitions 5.1–5.2 and Theorem 5.1):
   recursive polynomial matrix encoding $[T] = A(C) + \sum_{k=1}^{d} A(C_k)[T_k]$ for arbitrary
   ranked signatures (`RankedTree.encodeMatrix`), propositional formulas over
   $\{x, y, z, \neg, \rightarrow\}$ (`PropFormula.encodeMatrix`), and their exact equivalence via
   `PropFormula.toRankedTree` (`PropFormula.encodeMatrix_eq_toRankedTree`). For Theorem 5.1 (*"A
   matrix represents at most one well formed expression"*), we formalize the refutation over
   commutative polynomial entries (`not_propFormula_encodeMatrix_injective`,
   `not_rankedTree_encodeMatrix_injective`): because
   $(A(I_1)A(I_2) - A(I_2)A(I_1))(M - N) = 0$ whenever $M_{1,0} = N_{1,0}$ and
   $M_{1,1} = N_{1,1}$ (`commutator_elemMatrix_mul`), distinct nested implications such as
   $(x \to y) \to (z \to x)$ and $(x \to z) \to (y \to x)$ share the exact same encoding matrix
   (`propCollision_encodeMatrix_eq`; see `## Formalization Notes`). Alongside these refutations and the
   non-vacuity witness `propFormula_encoding_nonvacuous`, we prove the sharp positive unique-encoding
   theorems: unconditional injectivity in the non-commutative free algebra
   $R\langle \mathrm{EdgeVar}\,S \rangle$ (`RankedTree.encodeFree_injective`) and unconditional
   injectivity over $M_{2 \times 2}(R[X])$ for unary signatures
   (`RankedTree.encodeMatrix_injective_of_arity_le_one`), as well as unconditional root recovery
   (`RankedTree.root_eq_of_encodeMatrix_eq`).
4. **Fingerprints and homomorphic Modus Ponens / substitution** (Section 6, Definition 6.1,
   Theorem 6.1, Theorem 6.2, and worked example): symbolic and field-evaluated fingerprints
   $F(\varphi) = ([\varphi], [\varphi]_{x_1}, \dots, [\varphi]_{x_k})$, homomorphic recovery of
   $[\psi]$ and $[\psi]_{x_i}$ under Modus Ponens both symbolically over the rational function
   field $\mathrm{FractionRing}(R[\mathrm{PropEdgeVar}\,V])$ (`PropFormula.modusPonens_fingerprintRat`)
   and under field/ring evaluations (`PropFormula.modusPonens_fingerprint_field`,
   `PropFormula.modusPonens_fingerprint_eval`), homomorphic update of main and auxiliary prefix
   matrices under substitution for arbitrary ranked trees (`RankedTree.fingerprint_substLeaf`) and
   propositional formulas (`PropFormula.subst_fingerprint`, `PropFormula.evalFingerprint_subst`),
   and the worked example $\varphi = (x \to y) \to (x \to z)$ (`exampleFormula_encodeMatrix`,
   `exampleFormula_substPrefix`).
5. **Formalized Hilbert proof of $A \to A$ and recursive proof verification** (Section 3 &
   Section 7, Theorem 7.1): Łukasiewicz Hilbert deduction with axioms $K, S, N$ and Modus Ponens
   (`HilbertDeriv`), the classic derivation of $A \to A$ (`hilbertSelfImpDeriv`), inductive
   soundness of recursive Modus Ponens fingerprint propagation (`HilbertDeriv.derivedFingerprint`,
   `HilbertDeriv.evalFingerprint_sound`), inductive soundness of schematic substitution-plus-MP
   fingerprint propagation from the three atomic base axioms
   (`HilbertSubstDeriv.derivedFingerprint_eq_evalFingerprint`, `hilbertSubstSelfImpDeriv`), the
   Section 7 field-evaluated matrix verification (`section6_eval_translation`,
   `section6_matches_formula_eval`), and the concrete $\mathbb{F}_5$ non-vacuity witness
   `hilbertSelfImp_eval_zmod5_witness`.

## Section-to-Module Mapping

| Source Section (`fingerprinting2.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3 (The principle, Theorem 3.1) | `Papers/arxiv_2506_21114/Fingerprints.lean`, `Papers/arxiv_2506_21114/HilbertProofs.lean` | `schwartzZippel_finiteField`, `matrix_eval_eq_bound`, `HilbertSubstDeriv.derivedFingerprint_eq_evalFingerprint` |
| Section 4 (Matrices of multivariate polynomials, Def. 4.1, Lemma 4.1) | `Papers/arxiv_2506_21114/ElementaryMatrices.lean` | `elemMatrix`, `elemMatrixVar`, `elemMatrixInv`, `elemMatrixVarProd_injective`, `elemMatrixVarProd_injective_fin`, `fourVarMatrixProd_injective`, `commutator_elemMatrix_mul` |
| Section 5 (Non-commutative representation of edges and nodes, Defs. 5.1–5.2, Thm. 5.1) | `Papers/arxiv_2506_21114/Trees.lean` | `RankedSignature`, `RankedTree`, `EdgeVar`, `RankedTree.encodeMatrix`, `RankedTree.encodeMatrix_eq_sum_pathWords`, `RankedTree.root_eq_of_encodeMatrix_eq`, `RankedTree.encodeMatrix_injective_of_arity_le_one`, `RankedTree.encodeFree_injective`, `PropFormula`, `PropFormula.encodeMatrix`, `PropFormula.encodeMatrix_eq_toRankedTree`, `propCollision_encodeMatrix_eq`, `singleVarCollision_encodeMatrix_eq`, `not_propFormula_encodeMatrix_injective`, `not_rankedTree_encodeMatrix_injective`, `propFormula_encoding_nonvacuous` |
| Section 6 (Homomorphic properties, Def. 6.1, Thms. 6.1–6.2, Example) | `Papers/arxiv_2506_21114/Fingerprints.lean` | `RankedTree.encodeMatrix_substLeaf`, `RankedTree.substPrefixMatrix_mul_node_eq_sum_leafPaths`, `RankedTree.fingerprint_substLeaf`, `PropFormula.subst`, `PropFormula.substPrefix`, `PropFormula.substPrefix_eq_toRankedTree`, `PropFingerprint`, `PropFormula.fingerprint`, `PropFormula.fingerprintRat`, `PropFormula.evalFingerprint`, `PropFormula.modusPonens_fingerprintRat`, `PropFormula.modusPonens_fingerprint_field`, `PropFormula.subst_fingerprint`, `PropFormula.evalFingerprint_subst`, `exampleFormula_encodeMatrix`, `exampleFormula_substPrefix`, `propFullFingerprintCollision_eq`, `not_propFormula_fingerprint_injective` |
| Section 7 (Example of a formalized proof, Thm. 7.1) | `Papers/arxiv_2506_21114/HilbertProofs.lean` | `HilbertDeriv`, `hilbertSelfImpDeriv`, `HilbertDeriv.derivedFingerprint`, `HilbertDeriv.evalFingerprint_sound`, `hilbertSubstSelfImpDeriv`, `section6_eval_translation`, `section6_matches_formula_eval`, `hilbertSelfImp_eval_zmod5_witness` |
| Umbrella export | `Papers/arxiv_2506_21114.lean` | Re-exports all paper modules |
