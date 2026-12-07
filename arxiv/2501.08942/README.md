# Quantum Segre Maps via Cocycle Twists (`arXiv:2501.08942v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference version: Yuri Bazlov, Runyang Chen, *"Quantum Segre maps via cocycle twists"*, `arXiv:2501.08942v1` (compiled source `Segre_maps_via_twists.tex`, lines 1–902).

### 1. Lemma 3.7 (Section 3.3, `Segre_maps_via_twists.tex:653–660`)

#### Note

Lemma 3.7 states that for an $S$-graded algebra $B$, a $T$-graded algebra $C$, and a bimultiplicative pairing $\alpha \in P(S, T, \mathbb{F}^\times)$, there exists a unique $(S \times T)$-graded associative unital algebra product $*$ on the underlying vector space $B \otimes C$ such that:
1. $B \cong B \otimes \{1_C\}$ and $C \cong \{1_B\} \otimes C$ are subalgebras (with the original multiplications of $B$ and $C$), and
2. $(1_B \otimes c) * (b \otimes 1_C) = \alpha(s, t)\,(b \otimes c)$ for all $b \in B_s$ and $c \in C_t$.

In line 663 of the proof, uniqueness deduces $(b \otimes c) * (b' \otimes c') = \alpha(s', t)\,(bb' \otimes cc')$ (for $b' \in B_{s'}$, $c \in C_t$) by rewriting $b \otimes c = (b \otimes 1_C) * (1_B \otimes c)$, i.e., implicitly assuming the factorization normalization $(b \otimes 1_C) * (1_B \otimes c) = b \otimes c$ (identifying $B \otimes C$ via the multiplication map as in Definition 3.6 immediately preceding Lemma 3.7). Without this normalization hypothesis, the product $*$ is not unique even for the trivial pairing $\alpha = 1$.

#### Counterexample

In `Papers/arxiv_2501_08942/TwistedTensorProduct.lean`, the theorem `twistedTensorMul_not_unique_without_factorization` exhibits two distinct $(\mathbb{N} \times \mathbb{N})$-graded associative unital $\mathbb{Q}$-algebra products $*_1 \neq *_2$ on $\mathbb{Q}[x] \otimes_{\mathbb{Q}} \mathbb{Q}[y]$ (modeled via `AddMonoidAlgebra ℚ ℕ`, graded by `Multiplicative ℕ`, with trivial pairing $\alpha = 1$):
- $*_1$ is the classical tensor product multiplication, for which $(x \otimes 1) *_1 (1 \otimes y) = x \otimes y$;
- $*_2$ is the cocycle-twisted multiplication on $\mathbb{Q}[x] \otimes_{\mathbb{Q}} \mathbb{Q}[y]$ defined by the normalized $2$-cocycle $\sigma((m_1, n_1), (m_2, n_2)) = \beta(m_1, n_2) = 2^{m_1 n_2}$ (`pairingLeftCocycle β`). Because $\sigma((m_1, 0), (m_2, 0)) = 1$, $\sigma((0, n_1), (0, n_2)) = 1$, and $\sigma((0, n), (m, 0)) = 2^{0 \cdot 0} = 1$, $*_2$ satisfies all hypotheses stated in Lemma 3.7 for $\alpha = 1$ (including $(1 \otimes c) *_2 (b \otimes 1) = b \otimes c$), yet $(x \otimes 1) *_2 (1 \otimes y) = 2\,(x \otimes y) \neq x \otimes y = (x \otimes 1) *_1 (1 \otimes y)$.

#### Formalization

Adding the factorization normalization condition
$$(b \otimes 1_C) * (1_B \otimes c) = b \otimes c \qquad \text{for all } b \in B,\, c \in C$$
(matching Definition 3.6 immediately above Lemma 3.7) makes the $(S \times T)$-graded associative unital algebra product $*$ on $B \otimes C$ unique and forces $(b \otimes c) * (b' \otimes c') = \alpha(s', t)\,(bb' \otimes cc')$ for homogeneous $b' \in B_{s'}$ and $c \in C_t$. The repaired existence and uniqueness theorem is formalized and proved in `Papers.arxiv_2501_08942.existsUnique_twistedTensorMul` in `Papers/arxiv_2501_08942/TwistedTensorProduct.lean`.

## Source & Attribution

- **Title**: *Quantum Segre maps via cocycle twists*
- **Author(s)**: Yuri Bazlov, Runyang Chen
- **Copyright**: Copyright © 2025 Yuri Bazlov, Runyang Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.08942 (`arXiv:2501.08942v1`); arXiv math.QA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a formalization in Lean 4 of Yuri Bazlov and Runyang Chen, *"Quantum Segre maps via cocycle twists"* (`arXiv:2501.08942v1`, compiled LaTeX source `Segre_maps_via_twists.tex`, lines 1–902). Every definition, lemma, proposition, theorem, corollary, and proof in the paper is formalized inside `namespace Papers.arxiv_2501_08942` and proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

All algebraic constructions are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- `GradedAlgHom` (`→ₐᵍ[F]`) and `GradedAlgEquiv` (`≃ₐᵍ[F]`) from `PaperLib.RingTheory.GradedAlgebra.Equiv`;
- `DirectSum.IsInternal.tensorProduct` from `TauCeti.LinearAlgebra.TensorProduct.Decomposition`;
- `Matrix.IsMultAntisymmetric` and `QuantumAffineSpace` from `PaperLib.Algebra.QuantumGroup.QuantumAffineSpace.Basic`;
- `MvPolynomial`, `FreeAlgebra`, `TwoSidedIdeal`, `Matrix.kronecker` (`⊗ₖ`), and `QuotientGroup` from `Mathlib`.

## Module Map

| Module | Paper Sections | Key Declarations |
|---|---|---|
| `Papers/arxiv_2501_08942/MonoidCohomology.lean` | §2.1–§2.3, Def. 3.4 | `MonoidTwoCocycle`, `MonoidSecondCohomology`, `IsFactorizable`, `BimultPairing`, `yamazakiMap_surjective` (Prop. 2.3), `yamazakiCohomologyEquiv` (Thm. 2.4), `isFactorizable_iff_yamazakiPairing_eq_one` (Cor. 2.5), `AntisymPairing`, `IsAbelianCocycle`, `abelianCohomologyProdEquiv` (Lem. 2.7) |
| `Papers/arxiv_2501_08942/FreeAbelianCohomology.lean` | §2.4 | `FreeAbMonoid`, `abelianCohomologySubgroup_freeAbMonoid_eq_bot` (Lem. 2.8), `antisymCohomologyEquiv` (Prop. 2.9), `MultAntisymMatrix`, `matrixCocycle`, `existsUnique_bimult_upper_cocycle_in_class`, `matrixToCohomologyEquiv` (Thm. 2.10), `multAntisymBlockEquiv`, `isFactorizable_iff_corresponding_matrix_block_eq_one` (Cor. 2.11) |
| `Papers/arxiv_2501_08942/GradedTwists.lean` | §3.1–§3.2 | `CocycleTwist` (Def. 3.1), `coboundaryGradedAlgEquiv` (Lem. 3.2), `twistGradedAlgHom` (Lem. 3.3), `IsGradeCompatible`, `twistCompatibleAlgHom` (Lem. 3.5) |
| `Papers/arxiv_2501_08942/TwistedTensorProduct.lean` | §3.3 | `tensorGrading`, `GradedAlgebraFactorization` (Def. 3.6), `TwistedTensorProduct` (Def. 3.8), `existsUnique_twistedTensorMul` (repaired Lem. 3.7), `twistedTensorMul_not_unique_without_factorization` (`ℚ` counterexample), `cocycleTwistTensorGradedAlgEquiv` (Prop. 3.9) |
| `Papers/arxiv_2501_08942/ClassicalSegre.lean` | §4.1–§4.2 | `classicalSegreMap`, `classicalSegreMap_range_eq_segreProduct`, `segreMinorIdeal`, `ker_classicalSegreMap_eq_span_minors`, `polyMultiGrading`, `segreGradingHom`, `classicalSegreMap_isGradeCompatible` (Lem. 4.1) |
| `Papers/arxiv_2501_08942/QuantumProjectiveSpace.lean` | §4.3 | `QuantumProjectiveSpace` (Def. 4.2), `span_stdMonomial_eq_top`, `toTwistAlgHom_bijective`, `twistAlgEquiv` (Prop. 4.3), `stdMonomialBasis` (Remark), `equivQuantumAffineSpace`, `multiGrading`, `twistGradedAlgEquiv` |
| `Papers/arxiv_2501_08942/QuantumSegre.lean` | §4.4, Intro | `quantumSegreMap` & `quantumSegreMap_unique` (Def. 4.4), `generalQuantumSegreMatrix`, `generalQuantumSegreMap`, `factorizableQuantumSegreMatrix_eq_kronecker` (Prop. 4.5(1)), `factorizableQuantumSegre_codomainEquiv` (Prop. 4.5(2)), `aggiSegreMap`, `factorizableQuantumSegre_coincides_AGGI` (Prop. 4.5(3)), `extremeCaseA_noncommutative_witness`, `extremeCaseB_noncommutative_witness` |

## Scope

- **Generality**: Whereas the paper states its results over an arbitrary field $\mathbb{F}$, the formalization works over an arbitrary commutative ring `F` (`[CommRing F]`, and `[CommSemiring F]` wherever subtraction is unnecessary), which specializes directly to any field.
- **Formalization notes**: One statement omission in Lemma 3.7 is documented with a compiling `ℚ`-counterexample and repaired uniqueness theorem in `## Formalization Notes`.
