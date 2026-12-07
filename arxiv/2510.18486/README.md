# Prescribed Eigenvalues via Optimal Perturbation of Main-Diagonal Submatrix

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of M. R. Eslahchi and E. Kokabifar, *"Prescribed Eigenvalues via Optimal Perturbation of main-diagonal submatrix"*, `arXiv:2510.18486v1` (`math.NA`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview

Given a block-partitioned complex matrix
$$K = \begin{bmatrix} A & B \\ C & D \end{bmatrix}, \qquad A \in \mathbb{C}^{n \times n},\; D \in \mathbb{C}^{m \times m},$$
and $k \le m$ prescribed target eigenvalues $\Lambda = \{\lambda_1, \ldots, \lambda_k\} \subset \mathbb{C}$, the paper characterizes the spectral-norm distance from $D$ to the set of perturbations $D + \Delta$ such that $\Lambda \subseteq \sigma(K_{D+\Delta})$ and constructs a minimum-norm perturbation $\Delta_*$.

## Module Map

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2510_18486/BlockRank.lean`](Papers/arxiv_2510_18486/BlockRank.lean) | Sec. 2 (Lemma 2.1, Cor. 2.1, Thm. 2.2), Sec. 3.1 (Lemma 3.1, Cor. 3.1) | Shifted pencil $Q_A(\gamma)$, rank bounds $\mathrm{rank}(Q_X(\gamma)) \le k(n+m-1)$, and generalized Schur-complement rank & spectral-norm distance formula |
| [`Papers/arxiv_2510_18486/AnalyticSingular.lean`](Papers/arxiv_2510_18486/AnalyticSingular.lean) | Sec. 2.2 (Thm. 2.3), Eq. (7) | Differentiable/analytic singular-value extremality $\operatorname{Re}(u^* F' v) = 0$ and minimum-norm rank-$k$ matrix interpolation $\Delta_* = -\alpha_* U V^\dagger$ |
| [`Papers/arxiv_2510_18486/ReducedPencil.lean`](Papers/arxiv_2510_18486/ReducedPencil.lean) | Sec. 2.1–2.2 (Lemma 2.4), Sec. 3.1–3.2 (Lemmas 3.2–3.3) | Explicit upper-triangular inverse of $Q_A(\gamma)$, reduced Schur pencil $\mathcal{S}_k(D, \gamma)$, lower bound $s_{k(m-1)+1}(\mathcal{S}_k(D, \gamma)) \le \|X - D\|_2$, uniform bound, and repaired asymptotic decay $s_{k(m-1)+1}(\mathcal{S}_k(D, \gamma)) \to 0$ as $\|\gamma_{\mathrm{upper}}\| \to \infty$ |
| [`Papers/arxiv_2510_18486/ReducedPencilExistence.lean`](Papers/arxiv_2510_18486/ReducedPencilExistence.lean) | Sec. 2.2 (Def. 2.5), Sec. 3.2 | Continuity of $\gamma \mapsto s_{k(m-1)+1}(\mathcal{S}_k(D, \gamma))$, coercivity from `tendsto_singularValues_reducedPencil_zero`, and existence of a finite global maximizer $\gamma_*$ |
| [`Papers/arxiv_2510_18486/SoutheastPerturbation.lean`](Papers/arxiv_2510_18486/SoutheastPerturbation.lean) | Sec. 2.2 (Lemma 2.6), Sec. 3.2 (Lemma 3.4) | Gram isometry $U(\gamma_*)^* U(\gamma_*) = V(\gamma_*)^* V(\gamma_*)$ at a simple local extremum, $k = 2$ automatic full rank, invariant subspace equation $K_{X_*} W = W E$, and optimal southeast perturbation |
| [`Papers/arxiv_2510_18486/NormalCrossing.lean`](Papers/arxiv_2510_18486/NormalCrossing.lean) | Sec. 3.2 (Remark 3.5, Fig. 1) | Normal-matrix crossing example showing loss of simplicity and differentiability at a maximizer and explicit equality with `reducedPencil` |
| [`Papers/arxiv_2510_18486/DynamicalSystems.lean`](Papers/arxiv_2510_18486/DynamicalSystems.lean) | Sec. 5 (ODEs) | ODE equilibrium structural stability, Bogdanov–Takens points of order $k$, optimal Jacobian perturbation theorems, and strictly positive-distance nonlinear ODE witnesses |
| [`Papers/arxiv_2510_18486/Applications.lean`](Papers/arxiv_2510_18486/Applications.lean) | Sec. 5 (Spectral Clustering) | Graph Laplacian multiplicity, Rayleigh cut-trace minimum, spectral gap stability, geometric vs algebraic perturbation separation, and Laplacian southeast perturbation tie-ins |
| [`Papers/arxiv_2510_18486/DiagonalBlock.lean`](Papers/arxiv_2510_18486/DiagonalBlock.lean) | Sec. 4 & Sec. 5 | General $n$-block main-diagonal perturbation (`IsLeast` optimality and characteristic polynomial divisibility), $3 \times 3$ specialization, Section 5 $6 \times 6$ numerical setup, and joint non-vacuity witness |
| [`Papers/arxiv_2510_18486/ErrataCounterexamples.lean`](Papers/arxiv_2510_18486/ErrataCounterexamples.lean) | Formalization notes (`## Formalization Notes`) | Compiling complex-matrix counterexamples for the five discrepancies in `arXiv:2510.18486v1` |

## Scope

- Every theoretical statement, lemma, proposition, theorem, corollary, remark, and mathematical application in `K_eigenvalue_SBMD.tex` is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- For the Section 5 $6 \times 6$ floating-point numerical experiment (`numericalSixBySixMatrix`), the exact block dimensions, target eigenvalue set $\Lambda = \{1, 2 - i, \sqrt{3}\}$, reindexed blocks, invertibility of $A - \lambda_i I$, and general algebraic/variational framework are formalized symbolically, alongside an exact algebraic non-vacuity witness (`exists_joint_witness_optimalSoutheastPerturb`).
- Five discrepancies in `arXiv:2510.18486v1` are amended in the formal statements and documented with compiling counterexamples in [Formalization Notes](#formalization-notes).

## Formalization Notes

The following statements in `K_eigenvalue_SBMD.tex` (`arXiv:2510.18486v1`) do not hold as printed and have been repaired in the formalization, with compiling counterexamples on genuine complex matrices in [`Papers/arxiv_2510_18486/ErrataCounterexamples.lean`](Papers/arxiv_2510_18486/ErrataCounterexamples.lean):

1. **Row-block label `[A; B]` instead of `[A; C]` in Theorem 2.2 (`\label{mainrank3}`, lines 138–141) and `[\mathcal{A}; \mathcal{B}]` in `\label{rho}` (lines 203–206 & 450–453)**
   - **Printed text**: The border-rank term $\rho$ is printed with $\mathrm{rank}([A, B]) + \mathrm{rank}([A; B]) - \mathrm{rank}(A)$ (and $\mathrm{rank}([\mathcal{A}, \mathcal{B}]) + \mathrm{rank}([\mathcal{A}; \mathcal{B}]) - \mathrm{rank}(\mathcal{A})$), using $B$ ($\mathcal{B}$) in the vertical stack, which is not even conformable when $n \ne m$.
   - **Mathematical correction**: By the generalized Schur-complement rank identity for $K = \begin{bmatrix} A & B \\ C & D \end{bmatrix}$ (`blockBorderRank` in [`Papers/arxiv_2510_18486/BlockRank.lean`](Papers/arxiv_2510_18486/BlockRank.lean)), the vertical stack is $[A; C]$ (`Matrix.fromRows A C`), yielding $\rho = \mathrm{rank}([A, B]) + \mathrm{rank}([A; C]) - \mathrm{rank}(A)$.
   - **Counterexample**: [`erratum_theorem2_2_rank_formula_counterexample`](Papers/arxiv_2510_18486/ErrataCounterexamples.lean) exhibits $1 \times 1$ complex blocks $(A, B, C, D) = (0, [1], 0, 0)$ where $\mathrm{rank}([A; B]) = 1 \ne 0 = \mathrm{rank}([A; C])$ and the corrected identity holds.

2. **Dummy variable `S(X)` instead of `S(D)` in Theorem 2.2 (`\label{mainrank3}`, line 149)**
   - **Printed text**: The minimum-distance equality states $\min \{ \|X - D\|_2 : X \in \mathbb{C}^{m \times m},\, \mathrm{rank}(K_X) \le r \} = s_{r - \rho + 1}(S(X))$ using the bound variable $X$ instead of the unperturbed southeast block $D$.
   - **Mathematical correction**: Applying Eckart–Young to the compressed Schur complement $S(D)$ at $D$ gives the minimum-distance equality $\min \{ \|X - D\|_2 : X \in \mathbb{C}^{m \times m},\, \mathrm{rank}(K_X) \le r \} = s_{r - \rho + 1}(S(D))$ for every $\rho = \mathrm{blockBorderRank}(A, B, C) \le r$ (`isLeast_l2_opNorm_sub_of_rank_seBlockPerturb_le` and `sInf_l2_opNorm_sub_of_rank_seBlockPerturb_le` in [`Papers/arxiv_2510_18486/BlockRank.lean`](Papers/arxiv_2510_18486/BlockRank.lean)).
   - **Counterexample**: [`erratum_theorem2_2_schur_arg_counterexample`](Papers/arxiv_2510_18486/ErrataCounterexamples.lean) constructs $1 \times 1$ complex blocks $(A, B, C, D, X) = (0, 0, 0, [1], 0)$ ($\rho = 0$, $r = 0$) where $X$ attains the minimum distance $\|X - D\|_2 = 1 = s_0(S(D))$, whereas $s_0(S(X)) = 0 \ne 1$.

3. **Inequality direction `i > j` and matrix symbol `Q_A(\gamma)` in Lemma 3.3 (`\label{tend20}`, lines 503–505)**
   - **Printed text**: Lemma 3.3 states that if $N_{ij} = I_m + C(A - \lambda_i I)^{-1}(A - \lambda_j I)^{-1}B$ (printed as $\mathrm{rank}\,\mathrm{s}^k_{ij} \ge k$) holds for $i > j$, then $s_\kappa(Q_A(\gamma)) \to 0$ as $|\gamma| \to \infty$ (where $\kappa = k(m - 1) + 1$).
   - **Mathematical correction**: Both the index condition and the matrix argument are typographical slips: the free parameters $\gamma_{ij}$ occupy the strictly upper-triangular positions $i < j$ (whereas $\mathrm{s}_{ij} = 0$ for $i > j$), and the vanishing singular value is $s_\kappa(\mathcal{S}_k(D, \gamma)) \to 0$ as the upper-triangular parameter block leaves every bounded set (`tendsto_singularValues_reducedPencil_zero` in [`Papers/arxiv_2510_18486/ReducedPencil.lean`](Papers/arxiv_2510_18486/ReducedPencil.lean)), assuming only `IsUnit (A - lam i • 1)` and `k ≤ (schurBlockCoupling A B C lam i j).rank` for $i < j$ (via diagonal perturbation and Weyl's inequality; both its radial-ray specialization `tendsto_singularValues_reducedPencil_ray_zero` and global maximizer existence `exists_isMax_singularValues_reducedPencil` in [`Papers/arxiv_2510_18486/ReducedPencilExistence.lean`](Papers/arxiv_2510_18486/ReducedPencilExistence.lean) likewise require only `IsUnit (A - lam i • 1)` and `k ≤ rank N_{ij}`).
   - **Counterexample**: [`erratum_lemma3_3_lower_triangle_counterexample`](Papers/arxiv_2510_18486/ErrataCounterexamples.lean) constructs an active-regime instance with $n_1 = 3$, $m = 2$, $k = 2$ ($\kappa = 3 \le 6 = k n_1$, `0`-based index `2 < 6`), where the lower-triangular $(1, 0)$ block of $\mathcal{S}_2(D, \gamma_0)$ has rank $0 < 2$, the $1$-based singular value $s_3(Q_A(t\gamma_0))$ (`singularValues 2`) remains bounded below by $1$ for all $t$ (failing to converge to $0$), while $s_3(\mathcal{S}_2(D, t\gamma_0)) \to 0$ as $t \to \infty$.

4. **Eigenvalue column ordering in `E` (`\label{meq}`, Section 2.2 lines 354–374 and Section 3.2 lines 554–559)**
   - **Printed text**: Section 2.2 (`\label{meq}`, lines 361–365) prints the forward diagonal $E = \mathrm{diag}(\lambda_1, \lambda_2, \lambda_3)$ alongside reversed columns $(w_3, w_2, w_1; v_3, v_2, v_1)$ of $W$ before expanding column 1 using $\lambda_3$ (lines 373–392), and Section 3.2 (lines 554–559) prints $\lambda_1, A_1^{-1}$ in place of $\lambda_k, A_k^{-1}$ when expanding the first column of $K_{X_*} W = W E$ (whereas lines 534–540 already print reversed $(\lambda_k, \ldots, \lambda_1)$).
   - **Mathematical correction**: Pairing the reversed column order $(k, \ldots, 1)$ of $W$ with reversed diagonal $(\lambda_k, \ldots, \lambda_1)$ on $E$ satisfies $K_{X_*} W = W E$ identically for all $k$ (`seBlockPerturb_mul_seInvariantBasisMatrix` in [`Papers/arxiv_2510_18486/SoutheastPerturbation.lean`](Papers/arxiv_2510_18486/SoutheastPerturbation.lean)).
   - **Counterexample**: [`erratum_section2_2_column_order_counterexample`](Papers/arxiv_2510_18486/ErrataCounterexamples.lean) exhibits an explicit `k = 2` simple global maximizer with $\alpha = 1 > 0$, $\lambda = (0, 1)$, $U^* U = V^* V$, full-rank $V$, and $X_* \ne D$, where $K_{X_*} W = W E$ holds with the reversed diagonal $(\lambda_2, \lambda_1)$ on $E$ and fails with the forward diagonal $(\lambda_1, \lambda_2)$.

5. **Omitted full-rank assumption on `U(\gamma_*)` and `V(\gamma_*)` in Lemma 3.4 (`\label{lem3k}`, lines 508–511)**
   - **Printed text**: Lemma 3.4 asserts unconditionally for every $k \le m$ that if $\gamma_* > 0$ maximizes $s_\kappa(\gamma)$ and $\alpha_k^* = s_\kappa(\gamma_*) > 0$ is a simple singular value of $\mathcal{S}_k(D, \gamma_*)$, then $U(\gamma_*)$ and $V(\gamma_*)$ automatically have full column rank $k$ and satisfy $U(\gamma_*)^* U(\gamma_*) = V(\gamma_*)^* V(\gamma_*)$.
   - **Mathematical correction**: When $k = 2$, automatic full rank indeed holds whenever $(\gamma_*)_{01} \ne 0$ and $N_{01}$ is invertible (`injective_mulVec_blockCols_two` in [`Papers/arxiv_2510_18486/SoutheastPerturbation.lean`](Papers/arxiv_2510_18486/SoutheastPerturbation.lean)). For $k \ge 3$, however, simplicity at a global maximizer with strictly positive $(\gamma_*)_{ij}$ and all $A - \lambda_i I$, $M_i$, $N_{ij}$ invertible does not force $U(\gamma_*)$ or $V(\gamma_*)$ to have full rank (e.g. a whole block row of the singular vector can vanish). Therefore `optimalSoutheastPerturb_of_isLocalExtr_simple` takes full column rank `Function.Injective (blockCols v).mulVec` explicitly (matching Lemma 2.6), while `optimalSoutheastPerturb_two_of_isLocalExtr_simple` proves it unconditionally for $k = 2$.
   - **Counterexample**: [`erratum_lemma3_4_full_rank_counterexample`](Papers/arxiv_2510_18486/ErrataCounterexamples.lean) constructs an explicit $k = 3$ complex block system (`ι₁ = Fin 3`, `ι₂ = Fin 3`) where $\gamma_{*ij} = 1 > 0$ ($i < j$), every $A - \lambda_i I$, $M_i$, and $N_{ij}$ is invertible, $\gamma_*$ is a global maximizer of $s_6(\mathcal{S}_3(D, \gamma))$ with simple singular value $\alpha_3^* = 1 > 0$, and yet every unit singular pair $(u, v)$ has zero third block-row, so neither $U(\gamma_*)$ nor $V(\gamma_*)$ has full column rank.

## Source & Attribution

- **Title**: *Prescribed Eigenvalues via Optimal Perturbation of main-diagonal submatrix*
- **Authors / Creators**: M. R. Eslahchi, E. Kokabifar
- **Copyright**: Copyright © 2025 M. R. Eslahchi, E. Kokabifar.
- **Source e-print**: <https://arxiv.org/abs/2510.18486> (`arXiv:2510.18486v1`, `math.NA`, October 21, 2025)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: As provided under Section 5 of CC BY 4.0 (*Disclaimer of Warranties and Limitation of Liability*), the source material and this adaptation are provided as-is without warranties of any kind.
- **Adaptation / Modification Notice**: This directory and [`Papers/arxiv_2510_18486.lean`](Papers/arxiv_2510_18486/) contain an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX manuscript (`K_eigenvalue_SBMD.tex`).
- **Non-Endorsement Notice**: Neither the original authors nor any licensors endorse this Lean 4 adaptation.
