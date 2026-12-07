# Curvature-Weighted Contact Networks (`arXiv:2512.10331`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Curvature-Weighted Contact Networks: Spectral Reduction and Global Stability in a Markovian SIR Model* (`arXiv:2512.10331`).

## Formalization Notes

Source document: `elsarticle-template-num.tex` (Marcílio Ferreira dos Santos, *Curvature-Weighted Contact Networks: Spectral Reduction and Global Stability in a Markovian SIR Model*, `arXiv:2512.10331`, submitted `2025-12-25`, updated `2025-12-29`).

### 1. Equality Criterion in Curvature-Induced Spectral Reduction (Theorem 1 & Theorem 7, Section 2.2 `lines 318–319` & Section 5.2 `lines 1044–1046`)

- **Source claim**: For $B = A \odot W$ with $0 < W_{ij} \le 1$, $\lambda_{\max}(B) \le \lambda_{\max}(A)$ with equality if and only if $W$ is constant over the edges.
- **Note**: If $W_{ij} = c \in (0, 1)$ is constant across all edges of a connected graph with at least two vertices, then $B = c A$ and $\lambda_{\max}(B) = c\,\lambda_{\max}(A) < \lambda_{\max}(A)$ because $\lambda_{\max}(A) > 0$. Equality holds if and only if $W_{ij} = 1$ on every edge.
- **Counterexample & repair** ([`SpectralThreshold.lean`](Papers/arxiv_2512_10331/SpectralThreshold.lean)):
  - `Papers.arxiv_2512_10331.curvature_spectral_reduction_const_counterexample` constructs $K_2$ (`Fin 2`) with constant edge weight $W_{ij} = 1/2$, proving $\lambda_{\max}(A \odot W) = 1/2 < 1 = \lambda_{\max}(A)$.
  - `Papers.arxiv_2512_10331.curvature_spectral_reduction_eq_iff` and `Papers.arxiv_2512_10331.reproductionNumber_eq_unweighted_iff` establish equality if and only if $W_{ij} = 1$ on all edges.

### 2. Parameter Condition $u \le \gamma$ for Positive Invariance of $\Omega$ (Lemma 1, Section 2.4 `lines 387–403`)

- **Source claim**: The region $\Omega = \{(s, y) \in [0, 1]^n \times [0, 1]^n : s_i + y_i \le 1\}$ is positively invariant under Equation (1) for arbitrary $\beta, \gamma, u > 0$.
- **Note**: Adding the two equations of Equation (1) at a point where $s_i + y_i = 1$ gives $(s_i + y_i)' = u(1 - s_i) - \gamma y_i = (u - \gamma) y_i$, which is strictly positive when $u > \gamma$ and $y_i > 0$.
- **Counterexample & repair** ([`Invariance.lean`](Papers/arxiv_2512_10331/Invariance.lean)):
  - `Papers.arxiv_2512_10331.sirInvariantRegion_not_positivelyInvariant_of_gt` exhibits the global solution $s(t) = 1 - e^{-2t}$, $y(t) = e^{-t}$ for a single-node system ($M = 0$, $\beta = 1$, $\gamma = 1$, $u = 2$) starting at $(0, 1) \in \Omega$, for which $s(\ln 2) + y(\ln 2) = 5/4 > 1$.
  - `Papers.arxiv_2512_10331.sirInvariantRegion_positivelyInvariant`, `Papers.arxiv_2512_10331.sirInvariantRegion_positivelyInvariant_Ici`, and `Papers.arxiv_2512_10331.sir_existsUnique_globalForward_sirInvariantRegion` prove positive invariance and global forward well-posedness on $\Omega$ when $u \le \gamma$.

### 3. Basin of Attraction and Volterra Lyapunov Weights for the Endemic Equilibrium $E^\dagger$ (Theorem 3, Section 2.8 `lines 511–536`)

- **Source claim**: When $R_0 > 1$, the endemic equilibrium $E^\dagger$ is globally asymptotically stable in $\Omega \setminus \{E_0\}$, proved via the unweighted Volterra functional $W(s, y) = \sum_i (s_i - s_i^\dagger - s_i^\dagger \ln(s_i / s_i^\dagger)) + \sum_i (y_i - y_i^\dagger - y_i^\dagger \ln(y_i / y_i^\dagger))$ and $W'(s, y) \le 0$.
- **Discrepancies**:
  1. *Disease-free boundary*: Every state $(s, 0) \in \Omega$ with $s \ne \mathbf{1}$ lies in $\Omega \setminus \{E_0\}$, yet its trajectory remains on $y \equiv 0$ and converges to $E_0 \ne E^\dagger$. The true basin of attraction in $\Omega$ is $\{p \in \Omega : y \ne 0\}$ (under $u \le \gamma$ so $\Omega$ is forward invariant).
  2. *Lyapunov weights*: On heterogeneous asymmetric contact matrices $M$, the unweighted Volterra functional $W(s, y)$ can have strictly positive orbital derivative at interior points of $\Omega$. Weighting each node $i$ by $v_i = w_i / (\gamma y_i^\dagger)$, where $w > 0$ is a left Perron eigenvector of the row-stochastic matrix $(B_{ij} y_j^\dagger)$ with $B_{ij} = (\beta M_{ij} s_i^\dagger)/(\gamma y_i^\dagger)$, restores nonpositive orbital dissipation.
- **Counterexamples & repair** ([`EndemicStability.lean`](Papers/arxiv_2512_10331/EndemicStability.lean)):
  - `Papers.arxiv_2512_10331.endemicEq_not_gas_on_sdiff_dfe` shows on $K_2$ (`Fin 2`) with $\kappa = 0, \beta = 2, \gamma = 1, u = 1$ ($R_0 = 2 > 1$) that the trajectory starting at $(0, 0) \in \Omega \setminus \{E_0\}$ stays in $\Omega \setminus \{E_0\}$ and converges to $E_0 \ne E^\dagger$.
  - `Papers.arxiv_2512_10331.unweightedVolterra_deriv_pos_counterexample` constructs the irreducible asymmetric matrix $M = \begin{pmatrix} 0 & 1/100 \\ 1 & 0 \end{pmatrix}$ with $\beta = 20, \gamma = 1, u = 1$ ($R_0 = 2 > 1$) and shows that at the interior state $p = (s^\dagger, (1/16, 1/2)) \in \Omega$, the orbital derivative of `unweightedVolterraLyapunov` is $71/1960 > 0$.
  - `Papers.arxiv_2512_10331.endemicEq_isGloballyAsymptoticallyStableOn_of_posEq` proves global asymptotic stability of $E^\dagger$ on $\{p \in \Omega : p.2 \ne 0\}$ via `weightedVolterraLyapunov` and LaSalle's invariance principle.

### 4. Degree-Averaging and Jensen Inequalities in the Geometric Suppression Threshold (Theorem 4, Section 2.9 `lines 570–658`)

- **Source claim**: With $W_{ij} = e^{-\kappa_{ij}}$, $\overline{\kappa} = \frac{1}{|E|}\sum_{(i,j)\in E} \kappa_{ij}$, and $\kappa^\star = -\ln\bigl((\gamma/\beta)\,(n / (2|E|))\bigr)$, the inequality $\overline{\kappa} > \kappa^\star$ implies $R_0 < 1$ via $\lambda_{\max}(M) \le \max_i d_i(\kappa) \le (2|E|/n) e^{-\overline{\kappa}}$.
- **Discrepancies**:
  1. *Maximum vs. average degree*: Even for constant curvature $\kappa_{ij} \equiv \kappa_0$, $\lambda_{\max}(M) = e^{-\kappa_0}\lambda_{\max}(A)$ depends on the adjacency spectral radius $\lambda_{\max}(A)$, which can strictly exceed the average degree $2|E|/n$ on irregular graphs.
  2. *Jensen's inequality direction*: Because $x \mapsto e^{-x}$ is convex, Jensen's inequality gives $e^{-\overline{\kappa}} \le \frac{1}{|E|}\sum_{(i,j)\in E} e^{-\kappa_{ij}}$, which is the opposite direction of `lines 613–619`.
- **Counterexamples & repair** ([`SpectralThreshold.lean`](Papers/arxiv_2512_10331/SpectralThreshold.lean)):
  - `Papers.arxiv_2512_10331.geomthreshold_counterexample_star` shows on the star graph $K_{1,9}$ ($\lambda_{\max}(A) = 3$, $2|E|/n = 9/5$) with constant curvature $\kappa_{ij} = 7/10$ and $\beta = \gamma = 1$ that $\overline{\kappa} = 7/10 > \ln(9/5) = \kappa^\star$ while $R_0 = 3 e^{-7/10} > 1$.
  - `Papers.arxiv_2512_10331.geomthreshold_jensen_counterexample` shows on $C_4$ ($\lambda_{\max}(A) = 2|E|/n = 2$) with alternating curvatures $-10$ and $+12$ that $\overline{\kappa} = 1 > \ln 2 = \kappa^\star_{\mathrm{spec}}$ while $R_0 = e^{10} + e^{-12} > 1$.
  - `Papers.arxiv_2512_10331.reproductionNumber_lt_one_of_minCurvature_gt_spectral` and `Papers.arxiv_2512_10331.diseaseFreeEq_gas_of_minCurvature_gt_spectral` prove $R_0 < 1$ and global asymptotic stability of $E_0$ when $\kappa_{ij} > \kappa^\star_{\mathrm{spec}} = -\ln(\gamma / (\beta \lambda_{\max}(A)))$ holds on every edge.

### 5. Non-Monotone Sandwiching vs. Sub/Supersolution Monotonicity in Endemic Iteration (Theorem 5, Theorem 6, and Theorem 8; Sections 2.10–2.11 `lines 668–848` & Section 5.2 `lines 1062–1074`)

- **Source claim**: When $R_0 > 1$, for every initial condition $y_0 \in (0, 1]^n$ the iterates $T^k(y_0)$ converge monotonically to the unique positive fixed point $y^\dagger$—either $T^k(y_0) \nearrow y^\dagger$ or $T^k(y_0) \searrow y^\dagger$.
- **Note**: For $n \ge 2$, the coordinatewise order on $\mathbb{R}^n$ is only a partial order, so an arbitrary positive state $y_0 > 0$ need not satisfy $y_0 \le T(y_0)$ (subsolution) or $T(y_0) \le y_0$ (supersolution), and the sequence $T^k(y_0)$ itself need not be monotone or antitone. Global convergence $T^k(y_0) \to y^\dagger$ holds for every $y_0 > 0$ by sandwiching $T^k(y_{\mathrm{low}}) \le T^k(y_0) \le T^k(y_{\mathrm{high}})$ between monotone increasing iterates from a Perron-eigenvector subsolution $y_{\mathrm{low}} \le y_0$ and monotone decreasing iterates from a supersolution $y_0 \le y_{\mathrm{high}}$. Monotone (resp. antitone) convergence holds specifically for subsolutions $y_0 \le T(y_0)$ (resp. supersolutions $T(y_0) \le y_0$).
- **Counterexample remark ($n = 2$)**: On $K_2$ with contact matrix $M = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and parameters $\beta = 2$, $\gamma = 1$, $u = 1$ ($R_0 = 2 > 1$, $y^\dagger = (1/2, 1/2)$), the operator is $(Ty)_i = \frac{2 y_{1-i}}{1 + 2 y_{1-i}}$. Starting at $y_0 = (1/4, 1) \in (0, 1]^2$, one gets $T(y_0) = (2/3, 1/3)$ and $T^2(y_0) = (2/5, 4/7)$; at every step the coordinates lie on opposite sides of $1/2$ and alternate around $1/2$, so $T^k(y_0)$ converges to $(1/2, 1/2)$ without being monotone or antitone.
- **Formalization & adjustment** ([`EndemicEquilibrium.lean`](Papers/arxiv_2512_10331/EndemicEquilibrium.lean)):
  - `Papers.arxiv_2512_10331.tendsto_iterate_endemicOp` proves convergence $(T)^k(y_0) \to y^\dagger$ for every coordinatewise strictly positive $y_0 > 0$ via monotone/antitone sandwiching without asserting monotonicity of $(T)^k(y_0)$ itself.
  - `Papers.arxiv_2512_10331.monotone_iterate_endemicOp_of_le`, `Papers.arxiv_2512_10331.antitone_iterate_endemicOp_of_ge`, `Papers.arxiv_2512_10331.tendsto_iterate_endemicOp_of_subsolution`, and `Papers.arxiv_2512_10331.tendsto_iterate_endemicOp_of_supersolution` prove monotone (resp. antitone) convergence under the explicit subsolution ($y_0 \le T(y_0)$) and supersolution ($T(y_0) \le y_0$) hypotheses.

## Source & Attribution

- **Title**: *Curvature-Weighted Contact Networks: Spectral Reduction and Global Stability in a Markovian SIR Model*
- **Author(s)**: Marcílio Ferreira dos Santos
- **Copyright**: Copyright © 2025 Marcílio Ferreira dos Santos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.10331 (`arXiv:2512.10331v2`, submitted `2025-12-25`, updated `2025-12-29`; source TeX `elsarticle-template-num.tex`); arXiv math.DS, math.PR, q-bio.PE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers every mathematical definition, lemma, theorem, and conjecture in the source preprint (`elsarticle-template-num.tex`, lines 1–1414). Section 3 describes numerical experiments and figures without formal theorem statements and is outside the deductive scope; Section 5.2's open problem (Conjecture 1) is formalized as the explicit predicate `Papers.arxiv_2512_10331.GeometricEndemicityThresholdConjecture`.

Five statement adjustments or discrepancies in the source preprint—concerning the equality condition in spectral reduction (Theorem 1 and Theorem 7), the parameter condition $u \le \gamma$ for positive invariance of $\Omega$ (Lemma 1), the basin of attraction and Perron–Frobenius Lyapunov weights for global stability of the endemic equilibrium $E^\dagger$ (Theorem 3), the degree-averaging and Jensen inequalities in the geometric suppression threshold (Theorem 4), and sandwiching vs. sub/supersolution monotonicity for discrete endemic iteration (Theorem 5, Theorem 6, and Theorem 8)—are documented and resolved with counterexamples and amended theorems; see `## Formalization Notes`.

## Module Overview

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| [`arxiv-2512-10331.lean`](Papers/arxiv_2512_10331/) | Umbrella module | Re-exports all five sub-modules |
| [`Model.lean`](Papers/arxiv_2512_10331/Model.lean) | Sections 2.1, 2.3–2.5, 5.1 (`lines 260–423`, `1005–1011`) | `weightMatrix`, `expWeightMatrix`, `contactMatrix`, `normalizedContactMatrix`, `contactMatrix_isIrreducible`, `normalizedContactMatrix_mem_rowStochastic`, `normalizedContactMatrix_isIrreducible`, `sirField`, `sirFullField`, `hasDerivAt_sirFullField_iff`, `sirInvariantRegion`, `diseaseFreeEq`, `reproductionNumber`, `IsGloballyAsymptoticallyStableOn` |
| [`Invariance.lean`](Papers/arxiv_2512_10331/Invariance.lean) | Section 2.4 (`lines 387–403`) | `sir_nonneg_and_fst_le_one_on_Icc`, `sirInvariantRegion_mem_on_Icc`, `sirInvariantRegion_positivelyInvariant`, `sirInvariantRegion_positivelyInvariant_Ici`, `sir_existsUnique_globalForward_sirInvariantRegion`, `sir_exists_localSolutionOn_open`, `sirInvariantRegion_not_positivelyInvariant_of_gt` |
| [`SpectralThreshold.lean`](Papers/arxiv_2512_10331/SpectralThreshold.lean) | Sections 2.2, 2.6, 2.9, 5.2 (`lines 306–352`, `426–450`, `560–658`, `1035–1060`) | `perronRoot_le_of_entrywise_le`, `perronRoot_eq_iff_eq_of_isIrreducible_of_entrywise_le`, `curvature_spectral_reduction`, `curvature_spectral_reduction_eq_iff`, `reproductionNumber_le_unweighted`, `reproductionNumber_eq_unweighted_iff`, `curvature_spectral_reduction_const_counterexample`, `diseaseFreeEq_isGloballyAsymptoticallyStableOn`, `meanEdgeCurvature`, `geomSuppressionThreshold`, `correctedGeomSuppressionThreshold`, `geomthreshold_counterexample_star`, `geomthreshold_jensen_counterexample`, `reproductionNumber_lt_one_of_minCurvature_gt_spectral`, `diseaseFreeEq_gas_of_minCurvature_gt_spectral`, `GeometricEndemicityThresholdConjecture` |
| [`EndemicEquilibrium.lean`](Papers/arxiv_2512_10331/EndemicEquilibrium.lean) | Sections 2.7, 2.10–2.11, 5.2 (`lines 457–507`, `668–848`, `1062–1074`) | `endemicOp`, `endemicOp_continuous`, `endemicOp_pos`, `endemicOp_strictMonoOn_nonneg`, `endemicOp_strict_subhomogeneous`, `endemicOp_lt_div_gamma`, `sirField_eq_zero_iff_endemicOp`, `existsUnique_endemicFixedPoint`, `endemicEq`, `endemicEq_mem_sirInvariantRegion`, `existsUnique_endemicEq`, `monotone_iterate_endemicOp_of_le`, `antitone_iterate_endemicOp_of_ge`, `tendsto_iterate_endemicOp` |
| [`EndemicStability.lean`](Papers/arxiv_2512_10331/EndemicStability.lean) | Section 2.8 (`lines 511–536`) | `volterraTerm`, `unweightedVolterraLyapunov`, `endemicBalanceMatrix`, `weightedVolterraLyapunov`, `endemicEq_not_gas_on_sdiff_dfe`, `unweightedVolterra_deriv_pos_counterexample`, `sir_pos_of_pos_time_of_ne_zero`, `endemicEq_isGloballyAsymptoticallyStableOn_of_posEq` |
