# Artin–Wedderburn Theorem for Finite-Dimensional Von Neumann Algebras (`arXiv:2507.08856`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *A self-contained proof of the Artin-Wedderburn theorem in the case of finite-dimensional Von Neumann algebras* (`arXiv:2507.08856`, submitted 2025-07-09) from `AW.tex`.

## Formalization Notes

Formalization notes for `AW.tex` (`arXiv:2507.08856`, submitted 2025-07-09). All notes below concern intermediate proof formulas in `AW.tex`; the main Artin–Wedderburn theorem holds without modification.

### 1. Missing Normalization Factor in Spectral Projector Formula (`AW.tex:169`)

- **Source text (`AW.tex:169`)**: For a self-adjoint operator $H = \sum_k \lambda_k Q_k$ supported on $P_j$ ($\sum_k Q_k = P_j$) with distinct real eigenvalues $\lambda_k$, the proof writes
  $$Q_k = \frac{1}{\lambda_k} H \prod_{l \neq k} (H - \lambda_l P_j)$$
  for $\lambda_k \neq 0$ (and obtains any $\lambda_k = 0$ projector by subtracting the others from $P_j$).
- **Note**: The denominator $\prod_{l \neq k} (\lambda_k - \lambda_l)$ is omitted. Whenever there are at least two distinct nonzero eigenvalues, the unnormalized product evaluates on $\operatorname{Im}(Q_k)$ to $\prod_{l \neq k} (\lambda_k - \lambda_l)\, Q_k$ rather than $Q_k$.
- **Counterexample (`Papers.arxiv_2507_08856.spectral_projector_unnormalized_ne` in [`MaximalProjectors.lean`](Papers/arxiv_2507_08856/MaximalProjectors.lean))**: On `EuclideanSpace ℂ (Fin 2)` with orthogonal rank-one projections $Q_0, Q_1$ summing to $P_j = 1$ and $T = 1 \cdot Q_0 + 2 \cdot Q_1$ (distinct nonzero eigenvalues $\lambda_0 = 1$, $\lambda_1 = 2$), the unnormalized expression $(1 : \mathbb{C})^{-1} T (T - 2 \cdot 1)$ equals $-Q_0 \neq Q_0$, whereas dividing by $(1 - 2)$ recovers $Q_0$.
- **Formalization note**: `liftCornerOp_starProjection_eigenspace_mem` evaluates the normalized Lagrange interpolation polynomial (`Lagrange.basis`) on the compressed operator `VonNeumannAlgebra.compressOp (P j) H` and lifts via `VonNeumannAlgebra.liftCornerOp (P j)`, which handles all eigenvalues uniformly (including $0$).

### 2. Swapped Projections and Zero Case in Cross-Corner Proportionality (`AW.tex:207–210`, Eq. (5))

- **Source text (`AW.tex:207–210`)**: For $M = P_i A P_j$, Eq. (5) states
  $$\exists \lambda \in \mathbb{C},\quad M^\dagger M = \lambda P_i \;\wedge\; M M^\dagger = \lambda P_j,$$
  and line 210 deduces $\lambda = \mu$ from $\lambda^2 P_i = \mu \lambda P_i$ without separating the case $\lambda = 0$ ($M = 0$).
- **Note**: Since $M = P_i A P_j$ satisfies $P_i M = M = M P_j$, the operator $M^\dagger M = P_j A^\dagger P_i A P_j$ lies in the $P_j$-corner and $M M^\dagger = P_i A P_j A^\dagger P_i$ lies in the $P_i$-corner; thus the correct relation is $M^\dagger M = \lambda P_j$ and $M M^\dagger = \lambda P_i$. Additionally, $\lambda^2 P_i = \mu \lambda P_i$ only implies $\lambda = \mu$ when $\lambda \neq 0$ (though for $M = 0$, $M^\dagger M = 0$ and $M M^\dagger = 0$ both hold with $\lambda = 0$).
- **Counterexample (`Papers.arxiv_2507_08856.sympropto_swapped_counterexample` in [`EqualRankCorners.lean`](Papers/arxiv_2507_08856/EqualRankCorners.lean))**: On `EuclideanSpace ℂ (Fin 2)` with $A = \top$, maximal orthogonal projector family $P = (![|e_0\rangle\langle e_0|, |e_1\rangle\langle e_1|])$ (satisfying $\forall i, j,\; P_i A P_j \neq 0$), and $T = |e_0\rangle\langle e_1| \in A$, the corner $M = P_0 T P_1 = T \neq 0$ satisfies $M^\dagger M = P_1$ and $M M^\dagger = P_0$, so no $\lambda \in \mathbb{C}$ satisfies $M^\dagger M = \lambda P_0 \wedge M M^\dagger = \lambda P_1$.
- **Formalization note**: `cross_corner_adjoint_mul_eq_real` and `cross_corner_adjoint_mul_eq` state the corrected equations `star M * M = r • Q j` and `M * star M = r • Q i` with $r \ge 0$ and $0 < r \iff M \neq 0$, handling $M = 0$ explicitly.

### 3. Proportionality Scalar at $B = 0$ (`AW.tex:237`) and `U A U†` Notation (`AW.tex:268–269`)

- **Source text (`AW.tex:228–230, 236–242`)**: Eq. (7) is stated for all $B \in V \mathcal{A} V^\dagger$. In its proof at lines 236–237, setting $M = \tilde{P}_i B \tilde{P}_j$, the text writes $\tilde{P}_i = \lambda M M^\dagger$ and $\tilde{P}_j = \lambda M^\dagger M$.
- **Note**: While the target proportionality $B_{ij} B_{ij}^\dagger = B_{ij}^\dagger B_{ij} \propto \mathrm{id}_{\mathcal{H}_R}$ itself holds for all $B \in V \mathcal{A} V^\dagger$ (with scalar $0$ when $B_{ij} = 0$), the inverted formula $\tilde{P}_i = \lambda M M^\dagger$ only exists when $M \neq 0$; for $B = 0 \in V \mathcal{A} V^\dagger$ (coming from $0 \in \mathcal{A}$), $M = 0$ while $\tilde{P}_i \neq 0$.
- **Counterexample (`Papers.arxiv_2507_08856.localunitary_zero_counterexample` in [`FactorDecomposition.lean`](Papers/arxiv_2507_08856/FactorDecomposition.lean))**: On `EuclideanSpace ℂ (Fin 2)` with $A = \top$, $P = (![|e_0\rangle\langle e_0|, |e_1\rangle\langle e_1|])$ (satisfying maximality, nonvanishing cross-corners, and equal corner rank $q = 1$), and $0 \in A$, $M = \tilde{P}_0 (V 0 V^\dagger) \tilde{P}_1 = 0$ admits no $\lambda \in \mathbb{C}$ with $\tilde{P}_0 = \lambda M M^\dagger \wedge \tilde{P}_1 = \lambda M^\dagger M$.
- **Formalization note**: `local_unitary_block` states `Bij * star Bij = (r : ℂ) • 1 ∧ star Bij * Bij = (r : ℂ) • 1` with `0 ≤ r` and `0 < r ↔ Bij ≠ 0`, avoiding inversion when $B_{ij} = 0$.
- **Minor notation notes (`AW.tex:196`, `AW.tex:268–269`)**: At line 196, $\mathcal{A}_{I_k} = P_i \mathcal{A} P_i$ stands for $P_{I_k} \mathcal{A} P_{I_k}$ (as written on line 191). At lines 268–269, the inner operator inside $\tilde{P}_1 B \tilde{P}_i (\cdot) \tilde{P}_j B^\dagger \tilde{P}_1$ is written $U A U^\dagger$ rather than $V A V^\dagger$ (since $U = WV$ and $W$ has already been factored out on both sides in lines 266–268); `factorTensorEquiv_conj_corner_scalar` uses `V.conjStarAlgEquiv A`.

## Source & Attribution

- **Title**: *A self-contained proof of the Artin-Wedderburn theorem in the case of finite-dimensional Von Neumann algebras*
- **Author(s)**: Octave Mestoudjian, Pablo Arrighi
- **Copyright**: Copyright © 2025 Octave Mestoudjian, Pablo Arrighi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.08856 (`arXiv:2507.08856v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers the main Artin–Wedderburn theorem and every step of the self-contained proof in `AW.tex` on finite-dimensional complex Hilbert spaces `H` (`[NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]`) and concrete von Neumann algebras `A : VonNeumannAlgebra H`. All declarations are proved under standard Lean axioms with zero `sorry`s and no additional axioms.

Four minor formula/notation discrepancies in the proof exposition of `AW.tex` are documented with verified repairs and counterexamples in `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv_2507_08856.lean`](Papers/arxiv_2507_08856/) — root export module for `Papers.arxiv_2507_08856`.
- [`MaximalProjectors.lean`](Papers/arxiv_2507_08856/MaximalProjectors.lean) — finite orthogonal projector families (`IsOrthogonalProjFamily`), maximality with respect to spanned subspaces (`IsMaximalOrthogonalProjFamily`, `exists_maximal_orthogonalProjFamily`), completeness (`IsMaximalOrthogonalProjFamily.sum_eq_one`), scalar corners (`IsMaximalOrthogonalProjFamily.corner_eq_scalars`, `IsMaximalOrthogonalProjFamily.corner_set_eq`), and the normalized Lagrange spectral projector formula (`liftCornerOp_starProjection_eigenspace_mem`, `spectral_projector_unnormalized_ne`).
- [`BlockDecomposition.lean`](Papers/arxiv_2507_08856/BlockDecomposition.lean) — cross-corner equivalence relation (`projRel`, `projSetoid`), central block projections (`blockProj`, `sum_blockProj_eq_one`, `sum_blockProj_mul_eq`, `blockProj_direct_sum_unique`), orthogonal Hilbert-space direct sum (`hilbertBlockEquiv`), `⋆`-algebra block decomposition (`blockAlgebraStarAlgEquiv`), and restriction of maximal projector families to each connected block (`blockSubProj_isMaximalOrthogonalProjFamily`, `blockSubProj_cross_corner_ne_zero`).
- [`EqualRankCorners.lean`](Papers/arxiv_2507_08856/EqualRankCorners.lean) — cross-corner polar proportionality (`cross_corner_adjoint_mul_eq_real`, `cross_corner_adjoint_mul_eq`), counterexample to the swapped order (`sympropto_swapped_counterexample`), and equality/positivity of traces and corner subspace dimensions (`trace_proj_eq_of_cross_corner_ne_zero`, `finrank_cornerSubspace_eq`, `exists_equal_finrank_corners`).
- [`FactorDecomposition.lean`](Papers/arxiv_2507_08856/FactorDecomposition.lean) — tensor-product transport (`equalRankTensorEquiv`, `equalRankTensorEquiv_conj_proj`), local cross-corner block factorization (`local_unitary_block`, `localunitary_zero_counterexample`), block-diagonal gauge unitary (`factorGaugeEquiv`, `factorGaugeEquiv_conj_tensorProj`), and single-factor Artin–Wedderburn isomorphism (`factorTensorEquiv`, `factor_conjStarAlgEquiv_image_eq`, `exists_factorTensorEquiv_of_cross_corner_ne_zero`).
- [`ArtinWedderburn.lean`](Papers/arxiv_2507_08856/ArtinWedderburn.lean) — global Artin–Wedderburn theorems (`artinWedderburn`, `artinWedderburn_adjoint`, `artinWedderburn_starAlgEquiv`) and concrete non-vacuity witnesses (`artinWedderburn_subsingleton_witness`, `artinWedderburn_top_witness`, `artinWedderburn_diagonal_witness`, `artinWedderburn_rTensor_witness`).

## Verification

Built and checked with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2507_08856
lake exe axioms --module Papers.arxiv_2507_08856
```
