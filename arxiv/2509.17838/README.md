# Lean 4 Formalization of `arXiv:2509.17838v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of *Twisted aughts of alternating involutions* (`arXiv:2509.17838v1`, 2025-09-22) from `Aughts_BCIYZ_Med.tex` (compiled lines 1–3248).

## Formalization Notes

All references below are to the compiled text of `Aughts_BCIYZ_Med.tex` (`arXiv:2509.17838v1`, 2025-09-22, lines 1–3248).

### 1. Last Two Entries in Row $n$ of $K_1 K_2 \cdots K_n$ (`PropositionPodDI`)

- **Source location**: `Aughts_BCIYZ_Med.tex`, line 1187 (second displayed matrix in `\begin{theorem}\label{PropositionPodDI}`), `arXiv:2509.17838v1`.
- **Note**: The displayed matrix for the ascending product $K_1 K_2 \cdots K_{n-1} K_n$ prints the final two entries of row $n$ as $(-1)^{2n-1}$ and $(-1)^{2n}$, skipping $(-1)^{2n-2}$. By the definition of the $n$-th alternating row vector $\mathbf{r}_n = ((-1)^n, (-1)^{n+1}, \dots, (-1)^{2n-1})$ on line 452 and `LemmaOrderedProducts` on line 1037 ($K_1 \cdots K_n$ has row $n$ equal to $\mathbf{r}_n$), the $(n, k)$-entry (1-based) is $(-1)^{n+k-1}$, so the last two entries of row $n$ are $(-1)^{2n-2}$ and $(-1)^{2n-1}$. In particular, the bottom-right $(n, n)$-entry is $-1$ rather than $(-1)^{2n} = 1$ for every $n \ge 1$.
- **Formalized counterexample**: In [`Involutions.lean`](Papers/arxiv_2509_17838/Involutions.lean), `prodAllUp_bottomRight` proves for every $n \ge 1$ that the bottom-right entry of `prodAllUp n` equals `-1` (so at $n = 2$, `prodAllUp 2 ⟨1, _⟩ ⟨1, _⟩ = -1 ≠ (-1 : ℤ) ^ (2 * 2)`).
- **Formalized statement**: `prodAllUp_apply` in [`Involutions.lean`](Papers/arxiv_2509_17838/Involutions.lean) proves the exact entry formula `(-1 : ℤ) ^ (n + (k : ℕ))` in row $i = n - 1$ for 0-based column `k : Fin n` (giving `(-1)^{2n-2}` at `k = n - 2` and `(-1)^{2n-1}` at `k = n - 1`), and [`Isomorphism.lean`](Papers/arxiv_2509_17838/Isomorphism.lean) verifies the order assertion $(K_1 \cdots K_n)^{n+1} = I$ (`prodAllUp_pow_succ`, `prodAllUp_order_minimal`, `eqProdAllDI`).

### 2. Complete-Graph Coxeter Presentation of $\mathcal{M}(n)$ and $S_{n+1}$ for $n \ge 3$ (`SectionIsomorphismMS`)

- **Source location**: `Aughts_BCIYZ_Med.tex`, lines 2031–2165 (`\label{SectionIsomorphismMS}`, equations `\eqref{eqUP}` and `\eqref{eqUPd}`, diagram `\eqref{eqIsomorphismCD}`), `arXiv:2509.17838v1`.
- **Note**: Section 5 defines the complete-graph Coxeter matrix $(m_{jk})_{1 \le j, k \le n}$ by $m_{jj} = 1$ and $m_{jk} = 3$ for $j \neq k$ (lines 2032–2035), and asserts (lines 2036–2039, 2079–2088, and 2102–2136) that $(\mathcal{M}(n), \{K_1, \dots, K_n\})$ and $(S_{n+1}, \{(1, 2), \dots, (1, n+1)\})$ are presented solely by the Coxeter relations $(s_j s_k)^{m_{jk}} = \mathrm{id}$, invoking the universal property of presentations to construct homomorphisms $\Psi : \mathcal{M}(n) \to S_{n+1}$ and $\Phi : S_{n+1} \to \mathcal{M}(n)$. For $n = 2$, $(m_{jk})$ coincides with the type-$A_2$ Coxeter matrix and does present $S_3$. For every $n \ge 3$, however, the Coxeter diagram of $(m_{jk})$ is the complete graph $K_n$, which contains a triangle (affine type $\widetilde{A}_2$), so the Coxeter group presented by $(m_{jk})$ is infinite and cannot be isomorphic to the finite group $S_{n+1}$ or $\mathcal{M}(n)$. Equivalently, for pairwise distinct $i, j, k$, the star transpositions $s_i = (1, i+1)$ (and the matrices $K_i$) satisfy the degree-4 commuting relation $((s_i s_j s_i) s_k)^2 = 1$, which is not implied by $s_j^2 = (s_j s_k)^3 = 1$.
- **Formalized counterexample**: In [`CoxeterErratum.lean`](Papers/arxiv_2509_17838/CoxeterErratum.lean), `completeCoxeterMatrix n` defines $(m_{jk})$ and `affineQuotientHom n` maps `(completeCoxeterMatrix n).Group` onto an affine $\widetilde{A}_2$ permutation action on `ℤ × ℤ × ℤ`. For every `3 ≤ n`:
  - `completeCoxeterMatrix_infinite`: `Infinite (completeCoxeterMatrix n).Group`;
  - `not_nonempty_completeCoxeterMatrix_mulEquiv_perm`: `¬ Nonempty ((completeCoxeterMatrix n).Group ≃* Equiv.Perm (Fin (n + 1)))`;
  - `simple_braid_mul_simple_sq_ne_one`: `((s₀ * s₁ * s₀) * s₂) ^ 2 ≠ 1` in `(completeCoxeterMatrix n).Group`;
  whereas `completeCoxeterMatrix_two_mulEquiv` establishes `(completeCoxeterMatrix 2).Group ≃* Equiv.Perm (Fin 3)` at `n = 2`.
- **Formalized statement**: [`CoxeterErratum.lean`](Papers/arxiv_2509_17838/CoxeterErratum.lean) adjoins the missing length-4 commuting relators `((s_i s_j s_i) s_k)^2` (`starPresentationRelators n`) and proves `presentedStarPresentationEquiv n : PresentedGroup (starPresentationRelators n) ≃* Equiv.Perm (Fin (n + 1))` for all `n : ℕ`. Combined with `involutionKUnit_dist4_sq` in [`MatrixGroup.lean`](Papers/arxiv_2509_17838/MatrixGroup.lean), [`Isomorphism.lean`](Papers/arxiv_2509_17838/Isomorphism.lean) constructs `starPresentationToGroupM` and `permToGroupM` and proves `TheoremIsomorphism` ($\mathcal{M}(n) \cong S_{n+1}$ via `perm_mulEquiv_groupM` and `groupM_mulEquiv_perm`) unconditionally for all `n : ℕ`.

## Source & Attribution

- **Title**: *Twisted aughts of alternating involutions*
- **Author(s)**: Raghavendra N. Bhat, Cristian Cobeli, Shuta Iwai, Zimeng Ye, Alexandru Zaharescu
- **Copyright**: Copyright © 2025 Raghavendra N. Bhat, Cristian Cobeli, Shuta Iwai, Zimeng Ye, Alexandru Zaharescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.17838 (`arXiv:2509.17838v1`, staged snapshot 2025-09-22, `arXiv:2509.17838v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, lemmas, propositions, and theorems in Sections 1–8 of `Aughts_BCIYZ_Med.tex` (up to `\end{document}` at line 3248), including:
  - Alternating involution matrices $K_j$ and their product formulas (`LemmaInvolutionK`, `LemmaFormulaKjl`, `LemmaOrderKjl`, `LemmaOrderedProducts`, `LemmaOrderedProductsReversed`, `PropositionPodDI`, `TheoremOrderMany`);
  - The matrix group $\mathcal{M}(n)$, subgroup $\mathcal{M}_0(n)$, multiplication formulas (`LemmaMsihMultiplication`), tower embeddings, and $\mathcal{M}(3) \not\cong D_{2 \cdot 12}$;
  - The equality $\mathscr{G}_n(K) = \mathcal{M}(n)$, isomorphism $\mathcal{M}(n) \cong S_{n+1}$ (`TheoremIsomorphism`), and exact multiplicative order $n + 1$ of $K_n \cdots K_1$ and $K_1 \cdots K_n$ (`SectionProofPropositionPodDI`), with the missing Section 5 degree-4 presentation relator and the row-$n$ matrix exponent misprint documented and repaired in `## Formalization Notes`;
  - Two-dimensional orbit geometry (`SectionAughts`, `PropositionOrbits2D`), Euclidean diameter characterization, fundamental-cone representatives, triangle and segment orbit cycles (`SectionRepresentativeOrbits`), Pythagorean-square and twin-prime orbit families, `TheoremProjection2D` (disk, `[0, M]^2`, hexagon $\mathcal{H}(M)$, and `[-R, R]^2` diameter proportions), Section 8.2 diameter/side/perimeter averages, Section 8.3 exact perimeter orbit counts (`N_{o(x), X}`, `N_{o(x), P}(T)`, `S_{o(x), P}(T)`, `Av_{o(x), P}(T)`), `TheoremPerimeterOrbitsDisk` (Section 8.4), and `Theorem_rmodd` (Section 8.5).
- **Figures**: The ten `.pdf` figure files referenced in `Aughts_BCIYZ_Med.tex` are not present in the source snapshot; all mathematical claims appearing in captions and surrounding text (such as order-4 elements in $\mathcal{M}(3)$, $\mathcal{M}(3) \not\cong D_{2\cdot 12}$, triangle/segment cycles, and perimeter counts at $X = 100$ and $X = 96$) are formalized, while visual plots are out of scope.

## Module Map

| Module | Source Coverage |
|:--- |:--- |
| [`Involutions.lean`](Papers/arxiv_2509_17838/Involutions.lean) | Sections 1–2: $K_j$, `Remark_G`, `LemmaInvolutionK`–`TheoremOrderMany`, matrix half of `PropositionPodDI`, subdiagonal powers |
| [`LatticeApprox.lean`](Papers/arxiv_2509_17838/LatticeApprox.lean) | Analytic & discrete support: Gauss circle theorem, ray-bounded sector counts/sums, polar wedges, sector angle integrals (`2√2 + 4√5`), modular interval counting |
| [`CoxeterErratum.lean`](Papers/arxiv_2509_17838/CoxeterErratum.lean) | Section 5 Coxeter analysis: infiniteness of `completeCoxeterMatrix n` for $n \ge 3$, $n = 2$ equivalence, repaired `starPresentationRelators n` |
| [`MatrixGroup.lean`](Papers/arxiv_2509_17838/MatrixGroup.lean) | Sections 3–4: $M(\sigma, h, \epsilon)$, `LemmaMsihMultiplication`, $\mathcal{M}(n)$, $\mathcal{M}_0(n) \cong S_n$, tower inclusions, $\mathcal{M}(3) \not\cong D_{2\cdot 12}$, distance-4 involutions |
| [`Orbits2D.lean`](Papers/arxiv_2509_17838/Orbits2D.lean) | Section 7 & Section 8.0: `opK`, `orbitDist`, 2D 6-point orbits, size `1`/`3`/`6` classification, `PropositionOrbits2D`, Euclidean diameter, `inFundCone2D`, triangle/segment cycles, Pythagorean & twin-prime orbits |
| [`Isomorphism.lean`](Papers/arxiv_2509_17838/Isomorphism.lean) | Sections 5–6: $\mathscr{G}_n(K) = \mathcal{M}(n)$, `TheoremIsomorphism` ($\mathcal{M}(n) \cong S_{n+1}$), `finRotate (n + 1)` order proof for `PropositionPodDI` (`eqProdAllDI`) |
| [`ProjectionsAndAverages.lean`](Papers/arxiv_2509_17838/ProjectionsAndAverages.lean) | `TheoremProjection2D` and Sections 8.1–8.3: unit-circle projection arcs, disk/box/hexagon diameter proportions, `[0, M]^2` orbit averages, exact perimeter counts & averages |
| [`DiskAndModular.lean`](Papers/arxiv_2509_17838/DiskAndModular.lean) | Sections 8.4–8.5: 12-sector disk decomposition (`TheoremPerimeterOrbitsDisk`) and modular orbit tallies (`Theorem_rmodd`) |
| [`../arxiv-2509.17838.lean`](Papers/arxiv_2509_17838/) | Root re-export of all `Papers.arxiv_2509_17838` modules |
