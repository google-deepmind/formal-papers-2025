# Equivalence Between Functionally Affine LPV Models and LFT Models

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *On the equivalence between functionally affine LPV state-space representations and LFT models* (`arXiv:2505.14993`, source `CDC2023Revision.tex`) by Mihály Petreczky, Ziad Alkhoury, and Guillaume Mercère.

## Source & Attribution

- **Title**: *On the equivalence between functionally affine LPV state-space representations and LFT models*
- **Author(s)**: Mihály Petreczky, Ziad Alkhoury, Guillaume Mercère
- **Copyright**: Copyright © 2025 Mihály Petreczky, Ziad Alkhoury, Guillaume Mercère (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.14993 (`arXiv:2505.14993v3`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2505_14993` and its underlying `PaperLib` modules are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars and no open-conjecture assumptions.

- All mathematical definitions, realization results, word-decomposition and limit-approximation lemmas, main equivalence theorems (`th:FALPVtoLFT` Parts 1–3, `lem:rational`, `rem:comp1`, `rem:related`), and analytical examples (`ex:polynom`, `ex:FALPVtoDiagDzw`, `example2`, `example3`) from the compiled LaTeX source (`CDC2023Revision.tex`) are formalized.
- Discrepancies discovered in several source statements and proofs (such as the zero initial state and shifted `z₁` coordinate in Theorem 1 Part 1, word families and `ψ`-dependence in Lemma 5, and full row-rank / non-singularity hypotheses in `rem:comp1:lem1`) are repaired in the main theorems and refuted in their literal form by concrete counterexamples under standard Lean axioms; see [Formalization Notes](#formalization-notes).
- For `example2` and `example3` in Remark `rem:related`, numerical LFT outputs reported from external MATLAB/GSS symbolic toolbox runs are not re-executed; instead, the algebraic isomorphism and corrected Horner identity for `example2`, and the formal input-output non-equivalence and non-isomorphism of the explicit 4-dimensional LFT matrices in `example3`, are verified directly in Lean. Similarly, the Ho–Kalman / minimal-rank algorithm remarks (`rem:comp`, `rem:comp1`) are represented via constructive/algebraic existence and factored realization theorems.

## Module Architecture

### Paper Formalization (`Papers/arxiv-2505.14993/`)

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Papers.arxiv_2505_14993`](Papers/arxiv_2505_14993/) | Barrel export | Re-exports all 5 paper modules |
| [`Defs.lean`](Papers/arxiv_2505_14993/Defs.lean) | Def `psi:real`, `(psi:series)`, scaling remark, Lemma `lem:rational`, `FALPV2LFT`, `(sol:LFT)`, Lemma `decomp:word`, `FALPV2LFT:lemma2.0` | `IsPsiRealization`, `Recognizable`, `scaledPsiLFT_isStable_and_evalConst`, `tildeS_Sigma`, `tildeM_Psi`, `exists_minimalStablePsiLFT`, `minimalStablePsiLFT_evalConst`, `falpvToLFT`, `deltaSchedulingOp`, `IsGeneralLFTSolution`, `IsLFTSolution`, `wordDecomp_existsUnique`, `falpvToLFT_lemma2_0` |
| [`FactoredPsi.lean`](Papers/arxiv_2505_14993/FactoredPsi.lean) | Remark `rem:comp1` (`rem:comp1:lem0`, `rem:comp1:lem`, `rem:comp1:lem1`) | `tildeM_Psi_isReachable_of_isReachable`, `tildeM_Psi_isMinimal_of_unique`, `factoredPsiLFT`, `factoredPsiLFT_isMinimal`, `factoredPsiLFT_formalIO`, `factoredPsiLFT_special_zero_BCD` |
| [`WordBounds.lean`](Papers/arxiv_2505_14993/WordBounds.lean) | Word splits, `FALPV2LFT:lemma3`, `FALPV2LFT:lemma4`, `FALPV2LFT:lemma5` | `auxGuHyLFT`, `falpvToLFT_lemma3_reachWord`, `falpvToLFT_lemma3_obsWord`, `falpvToLFT_lemma3_formalIO`, `falpvToLFT_lemma3_no_none`, `falpv_exists_affine_dual_points`, `falpv_lemma4`, `falpvToLFT_lemma5_reach`, `falpvToLFT_lemma5_obs`, `falpvToLFT_lemma5_markov`, `falpvToLFT_lemma5_D` |
| [`MainTheorems.lean`](Papers/arxiv_2505_14993/MainTheorems.lean) | Theorem `th:FALPVtoLFT` (Parts 1–3), Remark `rem:related` (structural properties), joint witness | `falpvToLFT_part0_unique_sol`, `falpvToLFT_part0_converse`, `falpvToLFT_part0_behavioral_iff`, `falpvToLFT_part1`, `falpvToLFT_isIso_of_aux_formalIO_eq`, `falpvToLFT_part2`, `falpvToLFT_isIso_iff`, `isStructurallyMinimalFALPV_iff`, `isStructurallyIdentifiableFALPV_iff`, `joint_nonvacuity_th_FALPVtoLFT` |
| [`ExamplesAndErrata.lean`](Papers/arxiv_2505_14993/ExamplesAndErrata.lean) | `ex:polynom`, `ex:FALPVtoDiagDzw`, `example2`, `example3`, and errata counterexamples | `polynomPsiM_isPsiRealization`, `polynomM_psi_isMinimal`, `ratPsiM_isPsiRealization`, `ratM_psi_properties`, `example2Sys₁_isIso_and_isIOEquivalent`, `example2_horner_identity`, `example3_not_formalIO_eq_and_not_isIso`, `erratum_*` |

### Reusable Foundations (`PaperLib/`)

All general realization, stability, and feedback theory for affine LPV systems and discrete multidimensional LFTs is built cleanly in reusable `PaperLib` modules (all proved under standard Lean axioms):

- [`PaperLib.Optimization.Control.AffineLPV`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Control/AffineLPV.lean), [`AffineLPVCriteria`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Control/AffineLPVCriteria.lean), [`AffineLPVRealization`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Control/AffineLPVRealization.lean): `Dynamics.AffineLPV` systems, matrix words, Markov parameters, trajectories, dual scheduling points from linear independence, finite-horizon stabilization, Kalman reduction, and isomorphism of minimal input-output equivalent AF-LPV models (Petreczky–Tóth–Mercère 2016).
- [`PaperLib.Optimization.RobustControl.DiscreteLFT`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/RobustControl/DiscreteLFT.lean), [`DiscreteLFTRealization`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/RobustControl/DiscreteLFTRealization.lean), [`DiscreteLFTStability`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/RobustControl/DiscreteLFTStability.lean), [`DiscreteLFTFeedback`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/RobustControl/DiscreteLFTFeedback.lean): `RobustControl.DiscreteLFT` systems, canonical partitioning, formal input-output maps, Kalman reachability/observability/minimality/isomorphism theory (Beck 1999; Ball–Groenewald–Malakorn 2005), blockwise quadratic stability preservation under Kalman reduction, constant-contraction well-posedness and series convergence, and `ℓ₂` star-product well-posedness.

## Formalization Notes

All items below concern compiled text in `CDC2023Revision.tex` (`arXiv:2505.14993`, *On the equivalence between functionally affine LPV state-space representations and LFT models*, by Mihály Petreczky, Ziad Alkhoury, and Guillaume Mercère). Every discrepancy is accompanied by a verified counterexample and a repaired formalization in `Papers/arxiv-2505.14993/` proved under standard Lean axioms.

### 1. Theorem 1, Part 1 (`th:FALPVtoLFT:part0`) and `(sol:LFT)`: Zero Initial State and Shifted `z₁` Coordinate

- **Source location**: `CDC2023Revision.tex:1763–1764`, `:1777–1787`, `:3068–3079` (`arXiv:2505.14993`).
- **Source statement**: States that for *any* solution $(x, y, u, p)$ of $\Sigma$ there exists a unique solution $(z, y, u)$ of $\mathcal{M}(\Sigma)$ for $\Delta(p)$ with $z = (x^\top, \tilde{z}^\top)^\top$, and writes equations `(sol:LFT)` without requiring $x(0) = 0$.
- **Discrepancy**:
  1. Since the first uncertainty block $\lambda$ is the backward shift ($(\lambda s)(0) = 0$, $(\lambda s)(t + 1) = s(t)$), the LFT state relation for the first component reads $z_1(t) = A_0 (\lambda z_1)(t) + \mathcal{H}_x w(t) + B_0 u(t)$. Hence the FALPV state equation matches $\lambda z_1 = x$, meaning $z_1(t) = x(t + 1)$ rather than unshifted $z_1(t) = x(t)$ (which fails at $t = 0$ whenever $x(1) \ne x(0)$).
  2. Because $(\lambda z_1)(0) = 0$, any solution of $\mathcal{M}(\Sigma)$ under $\Delta(p)$ forces $x(0) = 0$, so FALPV trajectories with $x(0) \ne 0$ admit no corresponding LFT solution (Section 2.1 notes zero initial state for the input-output map, but Part 1 omits $x(0) = 0$).
- **Formalization & counterexample**: Repaired in `Defs.lean` (`shiftBack`, `deltaSchedulingOp`, `isGeneralLFTSolution_combine_iff`) and `MainTheorems.lean` (`falpvToLFT_part0_unique_sol`, `falpvToLFT_part0_converse`, `falpvToLFT_part0_behavioral_iff`) for zero-initialized trajectories `x 0 = 0` with `shiftBack z₁ = x`. Both failure modes are proved in `Papers.arxiv_2505_14993.erratum_solLFT_nonzero_init_and_unshifted` (`ExamplesAndErrata.lean`).

### 2. Lemma 5 (`FALPV2LFT:lemma5`) and Theorem 1, Part 2 Proof: Bookended Words, `ψ`-Dependence, and `D_l` Recovery

- **Source location**: `CDC2023Revision.tex:2964–2976`, `:3153–3168` (`arXiv:2505.14993`).
- **Source statement**: Lemma 5 states that $A_v B_j$, $C_i A_v$, and $C_i A_v B_j$ are limits of linear combinations of $\{[A \# B]_{w1}\}$, $\{[C \# A]_{1w}\}$, and $\{[C \# A \# B]_{1w1}\}$, respectively, with coefficients independent of $\Sigma$ and $\psi$. Theorem 1, Part 2 (`:3153–3168`) recovers $C_i A_v B_j$ and $D_0$ without explicitly recovering $D_l = \hat{D}_l$ for $l \ge 1$.
- **Discrepancy**:
  1. When $B_0 = 0$ and $C_0 = 0$, every bookended formal IO value $[C \# A \# B]_{1w1}$ of $\mathcal{M}(\Sigma)$ is identically zero (because its first block row/column correspond to $C_0 = 0$ and $B_0 = 0$), even when $C_1 B_1 \ne 0$. Recovering $C_i A_v B_j$ requires $\{[C \# A \# B]_w\}$ over words $w$ containing at least one occurrence of $1$ (not only words starting and ending with $1$), and recovering $D_l$ uses $1$-free words $\phi(\nu)$.
  2. The approximating coefficients necessarily depend on $\psi$ (specifically on dual scheduling points for $\{1, \psi_1, \dots, \psi_{n_\psi}\}$): choosing $\psi(p) = p$ with $A_1 = 1$ versus $\psi(p) = p/2$ with $A_1 = 2$ yields identical associated LFTs $\mathcal{M}(\Sigma)$ and identical formal IO maps while differing on $C_0 A_1 B_0$. The valid invariance is independence from $\Sigma$ and $\mathcal{M}(\Sigma, \psi)$ once $(\psi, M)$ is fixed.
- **Formalization & counterexample**: Repaired in `WordBounds.lean` (`falpvToLFT_lemma5_reach`, `falpvToLFT_lemma5_obs`, `falpvToLFT_lemma5_markov`, `falpvToLFT_lemma5_D`) and used in `MainTheorems.lean` (`falpvToLFT_part1_backward`). Both issues are proved in `Papers.arxiv_2505_14993.erratum_lemma5_bookended_and_psi_independent` (`ExamplesAndErrata.lean`).

### 3. Remark `rem:comp1`, Lemma `rem:comp1:lem1`: Rank Hypotheses and Index Typos

- **Source location**: `CDC2023Revision.tex:1849–1865`, `:3297–3339` (`arXiv:2505.14993`).
- **Source statement**: Factors $\begin{bmatrix} A_1 & B_1 \\ C_1 & D_1 \end{bmatrix} = L R$ assuming only that $L$ has full column rank, writes block dimensions $\{m n'_i\}_{i=1}^{n_p}$ with $n'_i = n_i (n_x + n_u)$, writes $\widetilde{\mathcal{H}} = H \otimes L$, writes $L = [A; 0]$ in `:1863`, and omits a rank hypothesis on $A_1$ in the special case $B_1 = D_1 = C_1 = 0$.
- **Discrepancy**:
  1. Without full row rank of $R$ (used in the proof at `:3317`), the factored LFT need not be reachable or minimal (for instance, taking $R = 0$).
  2. Each block size is $m n_i$ (as proved at `:3311`, `:3322`), whereas $m n'_i = m n_i (n_x + n_u)$ does not match the dimensions of $F \otimes I_m$.
  3. The output matrix is $\mathcal{H} = H \otimes L$ (not $\widetilde{\mathcal{H}}$), the upper block in `:1863` is $A_1$ (not $A$), and the special case requires $A_1$ to have full column rank.
- **Formalization & counterexample**: Repaired in `FactoredPsi.lean` (`factoredPsiLFT`, `factoredPsiLFT_isMinimal`, `factoredPsiLFT_formalIO`, `factoredPsiLFT_special_zero_BCD`). The missing full row rank of $R$ and the $m n'_i$ vs. $m n_i$ dimension mismatch are witnessed by `Papers.arxiv_2505_14993.erratum_remComp1Lem1_counterexample` (`ExamplesAndErrata.lean`).

### 4. Example `ex:polynom`: Identity Lyapunov Certificate

- **Source location**: `CDC2023Revision.tex:1888` (`arXiv:2505.14993`).
- **Source statement**: States that $M$ with $F = \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}$ is stable because $F^\top F - I = -I < 0$.
- **Discrepancy**: Direct computation gives $F^\top F - I = \mathrm{diag}(0, -1)$, which is not $-I$ and is not negative definite (at $e_1 = (1, 0)^\top$, $e_1^\top (F^\top F - I) e_1 = 0$).
- **Formalization & counterexample**: Strict quadratic stability of $M$ holds via $P = \mathrm{diag}(2, 1)$, for which $P - F^\top P F = I > 0$ (`polynomPsiM_lyapunov_posDef`, `polynomPsiM_isStable` in `ExamplesAndErrata.lean`). The $F^\top F - I$ computation is refuted in `Papers.arxiv_2505_14993.erratum_exPolynom_diag` (`ExamplesAndErrata.lean`).

### 5. Word Decomposition Lemma (`decomp:word`): Positivity and Index Typo

- **Source location**: `CDC2023Revision.tex:2681–2693` (`arXiv:2505.14993`).
- **Source statement**: Decomposes $w$ containing $1$ as $w = \phi(v_1) 1^{\alpha_1} \phi(v_2) 1^{\alpha_2} \cdots \phi(v_k) 1^{\alpha_k} \phi(v_{k+1})$ with $\{\alpha_i\}_{i=1}^k$, $|v|_i > 0$ for $i = 2, \dots, k$, without requiring $\alpha_i \ge 1$ and $k \ge 1$.
- **Discrepancy**: Including $\alpha_i = 0$ or $k = 0$ destroys uniqueness (for instance, $\phi(v_1) 1^0 \phi(\epsilon) = \phi(v_1)$ and $\phi(v_1) 1^1 = \phi(\epsilon) 1^0 \phi(v_1) 1^1$). Also $|v|_i > 0$ is a subscript typo for $|v_i| > 0$.
- **Formalization & counterexample**: Repaired in `Defs.lean` (`evalWordDecomp`, `IsCanonicalSegs`, `wordDecomp_existsUnique`) by storing $\alpha_i - 1 \in \mathbb{N}$ (representing $1^{\alpha_i}$ with $\alpha_i \ge 1$), requiring $k \ge 1$ (`segs ≠ []`), and requiring $|v_i| > 0$ for $2 \le i \le k$. Non-uniqueness when $\alpha_i = 0$ is permitted is proved in `Papers.arxiv_2505_14993.erratum_decompWord_nonunique_alpha_zero` (`ExamplesAndErrata.lean`).

### 6. Rational-Scaling Remark (Section 3): Marginal vs. Strict Stability at $\lambda = 1 / \|F\|_2$

- **Source location**: `CDC2023Revision.tex:1429–1437` (`arXiv:2505.14993`).
- **Source statement**: States that given an LFT realization $(n_\psi, 1, \{n_i\}_{i=1}^{n_p}, F, H, G, 0)$ of a rational function $\psi$, choosing $\lambda = 1 / \|F\|_2$ yields a stable LFT realization $(n_\psi, 1, \{n_i\}_{i=1}^{n_p}, \lambda F, \lambda H, G, 0)$ of $\mathbf{p} \mapsto \psi(\lambda \mathbf{p})$.
- **Discrepancy**: Setting $\lambda = 1 / \|F\|_2$ yields $\|\lambda F\|_2 = 1$, which is only marginally stable rather than strictly quadratically stable ($A^\top P A - P < 0$) and can fail well-posedness on $[-1, 1]^{n_p}$ (for example, $F = [1]$ gives $\lambda F = [1]$, so $I - (\lambda F)\Delta_1 = 0$). Any $0 \le \lambda < 1 / \|F\|_2$ (or $F = 0$) yields strict stability.
- **Formalization & counterexample**: Repaired in `Defs.lean` (`scaledPsiLFT_isStable_and_evalConst`) under $0 \le c$ and $c \|M.A\| < 1$. Failure of stability and corner well-posedness at $\lambda = 1 / \|F\|_2$ is proved in `Papers.arxiv_2505_14993.erratum_scaling_marginal` (`ExamplesAndErrata.lean`).

### 7. Operator-Norm Bound $\|\Delta_{\mathbf{p}}\| < 1$ on $\mathbb{P} = [-1, 1]^{n_p}$

- **Source location**: `CDC2023Revision.tex:1397` (`arXiv:2505.14993`).
- **Source statement**: Claims $\|\Delta_{\mathbf{p}}\| < 1$ in the operator norm for all $\mathbf{p} \in \mathbb{P} = [-1, 1]^{n_p}$.
- **Discrepancy**: For $\mathbf{p} \in [-1, 1]^{n_p}$, the sharp bound is $\|\Delta_{\mathbf{p}}\| \le 1$; at corners such as $\mathbf{p} = (1, \dots, 1)$, $\Delta_{\mathbf{p}} = I$ and $\|\Delta_{\mathbf{p}}\| = 1$. Well-posedness of $I - F\Delta_{\mathbf{p}}$ still holds because strict quadratic stability ($F^\top P F - P < 0$) implies contractivity against all $\|\Delta\| \le 1$.
- **Formalization & counterexample**: Proved for all $\|\Delta_{\mathbf{p}}\| \le 1$ in `DiscreteLFTStability.lean` (`DiscreteLFT.IsStable.isUnit_one_sub_A_mul_deltaConst`). Equality $\|\Delta_{\mathbf{p}}\| = 1$ at $\mathbf{p} = (1, \dots, 1)$ is proved in `Papers.arxiv_2505_14993.erratum_deltaP_norm_eq_one` (`ExamplesAndErrata.lean`).

### 8. Notation `lfr_proof:not1`: Index Swap in $[C \# A \# B]_{i \nu j}$

- **Source location**: `CDC2023Revision.tex:2522` (`arXiv:2505.14993`).
- **Source statement**: Writes $[C \# A \# B]_{i \nu j} = C_i [A]_{i \nu j} B_j$.
- **Discrepancy**: Because $[A]_{i_1 \cdots i_k} = A_{i_k, i_{k-1}} \cdots A_{i_2, i_1}$ has row block $j$ and column block $i$, `Y_M(i \nu j)` equals $C_j [A]_{i \nu j} B_i$ (as in Definition `def:fiom_lfr` at `:1089–1090`), whereas $C_i [A]_{i \nu j} B_j$ swaps the outer indices and is not even conformable when $d_i \ne d_j$.
- **Formalization & counterexample**: Verified in `Papers.arxiv_2505_14993.erratum_lfrProof_not1_swapped` (`ExamplesAndErrata.lean`).

### 9. Example `example2`: Horner Polynomial Typo

- **Source location**: `CDC2023Revision.tex:2259`, `:2264` (`arXiv:2505.14993`).
- **Source statement**: Writes $\psi(\mathbf{p}) = 3 \mathbf{p}_1 + (3 - 4 \mathbf{p}_2 + (-4 + \mathbf{p}_2 + \mathbf{p}_1)\mathbf{p}_1)\mathbf{p}_1$ at `:2259` and states `:2264` ($\mathbf{p}_1^3 + \mathbf{p}_2 \mathbf{p}_1^2 - 4 \mathbf{p}_1^2 - 4 \mathbf{p}_1 \mathbf{p}_2 + 3 \mathbf{p}_1 + 3 \mathbf{p}_2$) as an equivalent form.
- **Discrepancy**: The leading term $3 \mathbf{p}_1$ in `:2259` makes the two expressions differ by $3(\mathbf{p}_1 - \mathbf{p}_2)$ (e.g., $0 \ne 3$ at $(0, 1)$). Replacing the leading $3 \mathbf{p}_1$ by $3 \mathbf{p}_2$ matches `:2264`. (In `:2253–2255`, there are also minor typographical slips writing $A_0 = 0$ immediately before defining $A_0$ and omitting `$=$` in $A_1 \begin{bmatrix} 1 & 0 \\ 2 & 1 \end{bmatrix}$.)
- **Formalization & counterexample**: The corrected Horner identity is proved in `example2_horner_identity`, and the mismatch between `:2259` and `:2264` is proved in `Papers.arxiv_2505_14993.erratum_example2_polynomial_typo` (`ExamplesAndErrata.lean`).
