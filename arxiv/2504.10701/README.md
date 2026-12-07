# Properties of Reproducing Kernel Hilbert Spaces of a Group Action (`arXiv:2504.10701`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization notes identified during formalization of Tyler Blom, Samuel A. Hokamp, Alejandro Jimenez, and Jacob Laubacher, *Properties of reproducing kernel Hilbert spaces of a group action* (`main.tex`, `arXiv:2504.10701`):

1. **Lemma 3.13 (`main.tex:379-386`) — Implicit freeness assumption in the converse direction**
   - **Original statement**: For $x \in X$, $|[x]| > 1$ if and only if $|\mathcal{E}(x)| > 1$.
   - **Issue**: Because the classical point stabilizer $\operatorname{Stab}_G(x) = \{\gamma \in G \mid \gamma x = x\}$ is always contained in $\mathcal{E}(x)$, any non-free action with $|\operatorname{Stab}_G(x)| > 1$ automatically has $|\mathcal{E}(x)| > 1$ even when $[x] = \{x\}$. In `main.tex:385`, the converse proof asserts that $\alpha \neq e$ implies $\alpha x \neq x$, which holds only when $\operatorname{Stab}_G(x) = \{e\}$.
   - **Counterexample (`Errata.lean`)**: `lemclass_converse_counterexample` takes $G = S_3 = \operatorname{Perm}(\operatorname{Fin} 3)$ acting transitively on $X = \operatorname{Fin} 3$ with $H = C(\operatorname{Fin} 3, \mathbb{C})$. At $x = 0$, $\mathcal{E}(0) = \operatorname{Stab}_{S_3}(0) = \{1, (1\,2)\}$ has cardinality $2 > 1$, whereas $[0] = \{0\}$ has cardinality $1$.
   - **Repair (`RelationStabilizers.lean`)**: `nontrivial_kernelEquivClass_iff_stabilizer_lt` proves the general equivalence $|[x]| > 1 \iff \operatorname{Stab}_G(x) < \mathcal{E}(x)$, and `nontrivial_kernelEquivClass_iff_nontrivial_relationStabilizer` proves the verbatim statement $|[x]| > 1 \iff |\mathcal{E}(x)| > 1$ under the hypothesis `MulAction.stabilizer G x = ⊥`. Proposition 3.14 (`nontrivial_kernelEquivClass_iff_forall`) holds unconditionally without freeness.

2. **Theorem 4.8 (`main.tex:581-595`) — Unquantified pair $(x, y)$ in condition (a)**
   - **Original statement**: Fixes $x, y \in X$ outside the equivalence and states that the following are equivalent: (a) if $\mathcal{E}(x) = \mathcal{E}(y)$, then $x \sim y$; (b) $\mathcal{E}(z)$ is self-normalizing for all $z \in X$; (c) $\mathcal{E}(x)$ is self-normalizing.
   - **Issue**: In the proof of $(a) \Rightarrow (b)$ (`main.tex:590`), condition (a) is applied to $(\beta z, z)$ rather than to the fixed pair $(x, y)$. For a fixed pair $(x, y)$ with $\mathcal{E}(x) \neq \mathcal{E}(y)$, implication (a) holds vacuously even when $\mathcal{E}(x)$ is not self-normalizing.
   - **Counterexample (`Errata.lean`)**: `tfaecon_unquantified_counterexample` takes $G = X = D_4$ (`DihedralGroup 4`) and the $4$-dimensional left-invariant subspace `dihedral4ReflectionSubspace` of functions invariant under right multiplication by $s_0 = \operatorname{sr} 0$. Here $u \sim v \iff v \in \{u, u s_0\}$, so $\mathcal{E}(1) = \{1, s_0\} \neq \{1, s_2\} = \mathcal{E}(r_1)$. Thus $(\mathcal{E}(1) = \mathcal{E}(r_1) \Rightarrow 1 \sim r_1)$ holds vacuously, whereas $r_2 \in N_{D_4}(\mathcal{E}(1)) \setminus \mathcal{E}(1)$, so $\mathcal{E}(1)$ is not self-normalizing.
   - **Repair (`RelationStabilizers.lean`)**: `selfNormalizing_relationStabilizer_tfae` proves the four-way equivalence among (1) $\forall u, v \in X,\ \mathcal{E}(u) = \mathcal{E}(v) \Rightarrow u \sim v$, (2) $\forall y \in X,\ \mathcal{E}(x) = \mathcal{E}(y) \Rightarrow x \sim y$, (3) $\forall z \in X,\ N_G(\mathcal{E}(z)) = \mathcal{E}(z)$, and (4) $N_G(\mathcal{E}(x)) = \mathcal{E}(x)$.

3. **Theorem 2.3 (`main.tex:153-155`) — Omitted $y = 0$ case in the Cauchy–Schwarz equality clause**
   - **Original statement**: States that $|\langle x, y \rangle| = \|x\|\|y\|$ if and only if $x = c y$ for some scalar $c \in \mathbb{C}$.
   - **Issue**: When $y = 0$ and $x \neq 0$, $|\langle x, 0 \rangle| = 0 = \|x\|\|0\|$, yet $x \neq c \cdot 0$ for all $c \in \mathbb{C}$.
   - **Counterexample (`Errata.lean`)**: `cauchy_schwarz_eq_zero_vector_counterexample` exhibits $x = 1, y = 0 \in \mathbb{C}$.
   - **Repair (`Preliminaries.lean`)**: `cauchy_schwarz_eq_iff` proves `‖⟪y, x⟫_ℂ‖ = ‖x‖ * ‖y‖ ↔ y = 0 ∨ ∃ c : ℂ, x = c • y`, and `cauchy_schwarz_eq_iff_of_ne_zero` recovers `‖⟪y, x⟫_ℂ‖ = ‖x‖ * ‖y‖ ↔ ∃ c : ℂ, x = c • y` when `y ≠ 0`.

## Source & Attribution

- **Title**: *Properties of reproducing kernel Hilbert spaces of a group action*
- **Author(s)**: Tyler Blom, Samuel A. Hokamp, Alejandro Jimenez, Jacob Laubacher
- **Copyright**: Copyright © 2025 Tyler Blom, Samuel A. Hokamp, Alejandro Jimenez, Jacob Laubacher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.10701 (`arXiv:2504.10701v1`, submitted April 14, 2025); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the definitions, constructions, lemmas, propositions, theorems, and corollaries of Tyler Blom, Samuel A. Hokamp, Alejandro Jimenez, and Jacob Laubacher, *Properties of reproducing kernel Hilbert spaces of a group action* (`arXiv:2504.10701`), in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

General reusable theory for reproducing kernel Hilbert spaces of closed group-invariant subspaces of $C(X, \mathbb{C})$ in $L^2(X, \mu)$ is placed in [`PaperLib/Analysis/ReproducingKernel/GroupInvariant.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ReproducingKernel/GroupInvariant.lean).

## Scope & Disclosures

- **Axioms**: Every declaration in `Papers/arxiv_2504_10701/` and `PaperLib/Analysis/ReproducingKernel/GroupInvariant.lean` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Open conjectures / future questions**: The Nagel–Rudin–Hokamp invariant direct-sum conjecture stated in Section 1 (`main.tex:95-97`, generalizing Nagel–Rudin 1976 and Hokamp 2023) is defined as `nagelRudinHokampConjecture`, and Section 5 consists of open research questions for future work (`main.tex:600-610`).
- **Formalization notes**: Three statements in `main.tex` require explicit edge-case or quantifier hypotheses (`y = 0` in the Cauchy–Schwarz equality clause of Theorem 2.3; freeness `MulAction.stabilizer G x = ⊥` in the converse of Lemma 3.13; and universal quantification over pairs in Theorem 4.8(a)). All three are proved in sharp amended form and accompanied by compiling counterexamples in `Errata.lean`; see `## Formalization Notes`.

## Module Map

- [`Preliminaries.lean`](Papers/arxiv_2504_10701/Preliminaries.lean): Section 1 conjecture (`nagelRudinHokampConjecture`) and Section 2 standing setup (compact group action, invariant Borel probability measure, `HSpace`, sesquilinear inner product `rkhsInner`, Theorem 2.2 / Hokamp Theorem 3.5, and Cauchy–Schwarz inequality with amended equality condition).
- [`KernelProperties.lean`](Papers/arxiv_2504_10701/KernelProperties.lean): Section 3 kernel diagonal constant `c = K_x(x) > 0`, Lemma 3.1 (`kernelConst_eq_norm_sq`, `norm_kernelAt_apply_le`), Lemma 3.2 (`inner_kernelAt_eq_zero_iff`, `sub_proj_kernelAt_orthogonal`), Proposition 3.3 (`linearIndependent_kernelAt_of_pairwise_orthogonal`), Proposition 3.4 (`eq_smul_kernelAt_iff_norm_sq_eq`), Proposition 3.5 (`eq_sum_kernelAt_of_orthogonal_basis`), Corollary 3.6 (`sum_norm_sq_kernelAt_apply_eq`), Definition 3.7 (`kernelRel`), Lemma 3.8 (`equivalence_kernelRel`), Theorem 3.9 (`kernelRel_tfae`), Remark 3.10 (`kernelRel_scalar_eq_and_norm`), and Corollary 3.11 (`kernelAt_apply_eq_const_iff`).
- [`RelationStabilizers.lean`](Papers/arxiv_2504_10701/RelationStabilizers.lean): Section 3 relation stabilizer subgroup `relationStabilizer` (`\mathcal{E}(x)`), amended Lemma 3.13 (`nontrivial_kernelEquivClass_iff_stabilizer_lt` and `nontrivial_kernelEquivClass_iff_nontrivial_relationStabilizer`), Proposition 3.14 (`nontrivial_kernelEquivClass_iff_forall`), and Theorem 3.15 (`relationStabilizer_eq_of_kernelRel`); Section 4 Proposition 4.1 (`conj_mem_relationStabilizer_of_le`, `commutator_left_mem_relationStabilizer_of_le`, `commutator_right_mem_relationStabilizer_of_le`), Lemma 4.2 (`mem_relationStabilizer_iff_mem_smul`, `relationStabilizer_smul_eq`), Proposition 4.3 (`relationStabilizer_smul_le_iff`), Lemma 4.4 (`mem_normalizer_relationStabilizer_iff_mem_smul`, `normalizer_relationStabilizer_smul_eq`), Proposition 4.5 (`exists_conj_relationStabilizer`, `exists_conj_normalizer_relationStabilizer`), Corollary 4.6 (`nonempty_mulEquiv_relationStabilizer`, `nonempty_mulEquiv_normalizer_relationStabilizer`), Lemma 4.7 (`relationStabilizer_smul_eq_iff_mem_normalizer`), and amended Theorem 4.8 (`selfNormalizing_relationStabilizer_tfae`).
- [`Witnesses.lean`](Papers/arxiv_2504_10701/Witnesses.lean): Non-vacuity witnesses on `Circle` (1-dimensional harmonic subspace `ℂ ∙ (z ↦ z^2)` with nontrivial equivalence classes and self-normalizing relation stabilizers) and `Equiv.Perm (Fin 3)` (proper, nontrivial, non-normal, self-normalizing relation stabilizer `{1, (1 2)}`).
- [`Errata.lean`](Papers/arxiv_2504_10701/Errata.lean): Compiling counterexamples on genuine RKHS models for the three items documented in `## Formalization Notes`.
- `## Formalization Notes`: Mathematical analysis of the three compiled formalization notes in `arXiv:2504.10701`.
