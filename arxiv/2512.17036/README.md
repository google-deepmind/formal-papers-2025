# Formalization of *EBIF: Exact Bilinearization Iterative Form for Control-Affine Nonlinear Systems*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *EBIF: Exact Bilinearization Iterative Form for Control-Affine Nonlinear Systems*
- **Author(s)**: Yuan-Hung Kuan, Jr-Shin Li
- **Copyright**: Copyright © 2025 Yuan-Hung Kuan, Jr-Shin Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.17036v1 (`arXiv:2512.17036v1`, submitted 2025-12-18); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical definitions, propositions, lemmas, theorems, corollaries, and analytical examples in Kuan and Li (`arXiv:2512.17036`, `EBIF_arXiv.tex`). All theorems and proofs — including Brockett's matrix reachability theorem (`lemma:brockettreachability`, cited to Brockett 1972 in the paper) — are proved completely from first principles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Empirical simulation plots and numerical optimization runs (Section V CORA zonotope figures, unicycle pattern-steering numerical solver) are outside the scope of formal proof; all analytical derivations in Section V (explicit Koopman trajectories, Lyapunov derivative identities, and the piecewise-constant control propagation formula) are formalized. Three mathematical discrepancies discovered during formalization (in `thm:reachableset`, `lemma:stable`, and the second half of `ex:ebif`) are documented with compiling Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section / Source Labels | Lean Module | Key Declarations (`Papers.arxiv_2512_17036.*`) |
| :--- | :--- | :--- |
| Section II (`eq:Sigma`, `eq:Sigma_b`, `def:exactbilinearizable`, `eq:bilinearsystem`, `prop:psirelated`), Section III.B (`def:LtauGamma`, `def:invariant`), Appendix (`lemma:coord`, `lemma:Kstationaryproof`) | `Papers/arxiv-2512.17036/Defs.lean` | `ControlAffineSystem`, `BilinearSystem`, `InhomogeneousBilinearSystem.augment`, `IsExactBilinearizationPair`, `IsExactBilinearizable`, `IsPsiRelated`, `isPsiRelated_of_isExactBilinearizationPair`, `pushforward_coord_eq`, `lieDeriv_comp_eq_sum`, `lieDerivLinearMap`, `lieDerivSubmodule`, `IsLieInvariant`, `lieDeriv_mem_of_isLieInvariant` |
| Section III.B–C (`def:K_stationary`, `eq:EBIF_module`, `thm:Lie_invariance`, `Prop:bilinear_Noetherian`, `thm:suffcond_exactbilinear`, `cor:EBIF`) | `Papers/arxiv-2512.17036/EBIF.lean` | `ebifSeq`, `ebifModule`, `ebifDirectLimit`, `ebifDirectLimitEquiv`, `isFamilyLieInvariant_ebifModule_of_isNoetherian`, `bilinear_ebifSeq_eq_coordSubmodule`, `bilinear_ebifModule_isNoetherian`, `isExactBilinearizable_iff_exists_ebif`, `isExactBilinearizable_of_coordSubmodule_isNoetherian` |
| Section IV (`thm:reachableset`), Appendix (`lemma:brockettreachability`) | `Papers/arxiv-2512.17036/Reachability.lean` | `iteratedAd`, `brockettSubspace`, `HasAbelianAdCondition`, `brockett_matrix_reachability`, `reachableSet`, `reachableSet_subset`, `reachableSet_eq_of_complete`, `exists_trajectory_of_isClosed_range`, `reachableSet_eq_of_isClosed_range`, `reachableset_counterexample` |
| Section IV (`lemma:dimpreserve2`), Appendix (`lemma:dimpreserve`) | `Papers/arxiv-2512.17036/LieRank.lean` | `isPsiRelated_lieBracket`, `SmoothVectorField`, `lieAlgebraAt`, `finrank_lieAlgebraAt_eq` |
| Section V.B, Appendix (`lemma:stable`) | `Papers/arxiv-2512.17036/Stabilization.lean` | `lyapunovFun`, `stabilizingFeedback`, `hasDerivAt_lyapunovFun`, `lyapunovDeriv_eq_of_sqrt`, `lemma_stable_counterexample`, `lemma_stable_intermediate_inequality_counterexample`, `lyapunovDeriv_neg_of_Q_negDef`, `exp_decay_of_Q_negDef`, `lyapunovDeriv_neg_of_lowerBound` |
| Examples 1–3 (`ex:unicycle_derive`, `ex:ebif`, `ex:liftingexample`), Section IV unicycle rank, Section V.A (`eq:simulation1`), Section V.C (`eq:piecewisecontrol`) | `Papers/arxiv-2512.17036/Examples.lean` | `unicycle_isExactBilinearizationPair`, `unicycle_ebifModule_finrank`, `unicyclePsiTilde_not_injective`, `unicycle_lieAlgebraAt_finrank`, `liftingSystem_controllable`, `lifting_target_not_in_range`, `koopmanSol_eq_proj_exp`, `exactBilinearization_piecewise_constant_flow` |
| Umbrella export | `Papers/arxiv-2512.17036.lean` | Re-exports all six submodules under `Papers.arxiv_2512_17036` |

## Verification

All declarations in `Papers/arxiv-2512.17036/` reside strictly inside `namespace Papers.arxiv_2512_17036` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2512_17036'
```

## Formalization Notes

This document records statement discrepancies identified in the compiled LaTeX source (`EBIF_arXiv.tex`, `arXiv:2512.17036`, submitted 2025-12-18) during formalization, together with compiling Lean counterexamples and repaired statements.

### 1. Appendix Lemma `lemma:stable` (`EBIF_arXiv.tex`, lines 1876–1913)

- **Source statement**: For $\dot{z}(t) = A z(t) + \sum_{i=1}^m u_i(t)(B_i z(t) + D_i)$, Lyapunov function $V(z) = z^\top P z$ ($P \succ 0$), $Q = A^\top P + P A$, and feedback $u(t) = -K S(z(t))^\top P z(t)$, the lemma states that any $K \succ 0$ satisfying
  $$C_K = \|\sqrt{K}\| > \sqrt{\frac{\lambda_{\min}(Q)}{2 m \lambda_{\max}(\bar{P}_\ell)^2 \varepsilon^2}}$$
  stabilizes the bilinear system, where $\bar{P}_i = \begin{pmatrix} P B_i & \frac{1}{2} P D_i \\ \frac{1}{2} D_i^\top P^\top & 1 \end{pmatrix}$.
- **Discrepancy**:
  1. The proof begins from the hypothesis $\dot{V} < 0$ and derives a lower bound on $C_K$ (a necessary direction), rather than proving that the bound implies $\dot{V} < 0$.
  2. The parameter $\varepsilon$ in the bound is neither quantified nor defined in the statement or proof.
  3. The matrix $\bar{P}_i$ is not symmetric in general unless $P B_i$ is symmetric, whereas the proof invokes the Rayleigh quotient for real symmetric matrices.
  4. The intermediate inequality at line 1905,
     $$\frac{\|\bar{z}^\top \bar{P}_i \bar{z} - 1\|^2}{\|\bar{z}^\top \bar{z} - 1\|} \le \frac{\|\bar{z}^\top \bar{P}_i \bar{z}\|^2}{\|\bar{z}^\top \bar{z}\|},$$
     does not hold in general.
  5. As stated, the bound on $C_K$ is not sufficient for $\dot{V} < 0$ or stabilization, even when $P \succ 0$, $\bar{P}_i$ is symmetric, and $S(z)^\top P z \ne 0$ for all $z \ne 0$.
- **Lean counterexamples** (`Papers/arxiv-2512.17036/Stabilization.lean`):
  - `Papers.arxiv_2512_17036.lemma_stable_counterexample`: On $\mathbb{R}^1$ ($r = 1$, $m = 1$) with $A = [1]$, $B_1 = [\tfrac{1}{2}]$, $D_1 = [0]$, and $P = [1]$, we have $P \succ 0$, $Q = [2]$ with $\lambda_{\min}(Q) = 2$, symmetric $\bar{P}_1 = \mathrm{diag}(\tfrac{1}{2}, 1)$ with $\lambda_{\max}(\bar{P}_1) = 1$, and $S(z)^\top P z = \tfrac{1}{2} z^2 \ne 0$ for every $z \ne 0$. Yet for every $\varepsilon > 0$, choosing $K = [2/\varepsilon^2] \succ 0$ satisfies $C_K = \sqrt{2}/\varepsilon > 1/\varepsilon = \sqrt{\lambda_{\min}(Q)/(2 m \lambda_{\max}(\bar{P}_1)^2 \varepsilon^2)}$ while $\dot{V}(\varepsilon) = \varepsilon^2 > 0$; furthermore, for every $K \succ 0$ there exist nonzero states $z$ arbitrarily close to $0$ with $\dot{V}(z) > 0$.
  - `Papers.arxiv_2512_17036.lemma_stable_intermediate_inequality_counterexample`: With $\bar{P} = \mathrm{diag}(-1, 1)$ and $\bar{z} = (1, 1)^\top$ ($z = 1$), the left-hand side of line 1905 equals $1$ while the right-hand side equals $0$.
- **Repaired statements** (`Papers/arxiv-2512.17036/Stabilization.lean`):
  - `hasDerivAt_lyapunovFun` and `lyapunovDeriv_eq_of_sqrt`: exact Lyapunov derivative identity $\dot{V}(z) = z^\top (A^\top P + P A) z - 2 \|\sqrt{K} S(z)^\top P z\|_2^2$.
  - `lyapunovDeriv_neg_of_Q_negDef` and `exp_decay_of_Q_negDef`: if $P \succ 0$, $Q = A^\top P + P A \prec 0$ (noted as a practical design choice in Section V.B, line 1535), and $K \succeq 0$, then $\dot{V}(z) < 0$ for all $z \ne 0$ and $V(z(t)) \le V(z(0)) e^{-\alpha t}$ with $\alpha = \lambda_{\min}(-Q)/\lambda_{\max}(P) > 0$.
  - `lyapunovDeriv_neg_of_lowerBound`: on any subset $E \subseteq \mathbb{R}^r$ satisfying a uniform Euclidean lower bound $\|S(z)^\top P z\|_2 \ge c \|z\|_2$ ($c > 0$), if $K \succeq 0$ is symmetric with $\lambda_{\min}(K) > \lambda_{\max}(Q)/(2 c^2)$, then $\dot{V}(z) < 0$ for all $z \in E \setminus \{0\}$.

### 2. Section IV Lemma 1 (`thm:reachableset`, `EBIF_arXiv.tex`, lines 1060–1097)

- **Source statement**: For an exact bilinearization pair $(\Sigma, \Sigma_b)$ under a smooth embedding $\Psi : \mathbb{R}^n \to \mathbb{R}^r$ satisfying $[\mathrm{ad}_A^k B_i, B_j] = 0$ for $0 \le k \le r^2 - 1$, the reachable set of $\Sigma$ from $x_0$ at $T > 0$ is stated as
  $$\mathcal{R}_T(x_0) = \bigl\{\xi \in \mathbb{R}^n \mid \xi = \mathcal{P}_n\bigl(e^{AT} e^H \Psi(x_0)\bigr) \text{ for } H \in \mathfrak{h}\bigr\},$$
  where $\mathcal{P}_n : \Psi(\mathbb{R}^n) \to \mathbb{R}^n$ is the left inverse of $\Psi$.
- **Discrepancy**: Without either completeness of the nonlinear system $\Sigma$ on $[0, T]$ or closedness of the embedded submanifold $\Psi(\mathbb{R}^n)$ in $\mathbb{R}^r$, trajectories of $\Sigma$ under continuous controls can escape to infinity in finite time, and $e^{AT} e^H \Psi(x_0)$ need not lie in $\Psi(\mathbb{R}^n)$ (the domain of $\mathcal{P}_n$).
- **Lean counterexample** (`Papers/arxiv-2512.17036/Reachability.lean`):
  - `Papers.arxiv_2512_17036.reachableset_counterexample`: The smooth 1D system $\dot{x} = u e^{-x}$ ($n = 1, m = 1$) forms an exact bilinearization pair with the 2D bilinear system $A = 0$, $B_1 = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ under the smooth embedding $\Psi(x) = (e^x, 1)^\top : \mathbb{R} \hookrightarrow \mathbb{R}^2$, and satisfies $[\mathrm{ad}_A^k B_1, B_1] = 0$ for all $k$. For $x_0 = 0$, $T = 1$, and $H = -2 B_1 \in \mathfrak{h}$, we have $e^{AT} e^H \Psi(0) = (-1, 1)^\top \notin (0, \infty) \times \{1\} = \Psi(\mathbb{R})$ (the constant control $u \equiv -2$ blows up at $t = \tfrac{1}{2} < 1$).
- **Repaired statements** (`Papers/arxiv-2512.17036/Reachability.lean`):
  - `reachableSet_subset`: the forward inclusion $\mathcal{R}_T(x_0) \subseteq \{\mathcal{P}_n(e^{AT} e^H \Psi(x_0)) \mid H \in \mathfrak{h}\}$ holds unconditionally.
  - `exists_trajectory_of_isClosed_range` and `reachableSet_eq_of_isClosed_range`: if $\Psi(\mathbb{R}^n)$ is closed in $\mathbb{R}^r$ (which holds automatically for every graph embedding constructed via Corollary `cor:EBIF`), then $\Sigma$ admits global trajectories on $[0, T]$ for every continuous control and the exact reachable-set equality holds.
  - `reachableSet_eq_of_complete`: exact equality also holds whenever $\Sigma$ is complete on $[0, T]$.

### 3. Section III Example 2 (`ex:ebif`, `EBIF_arXiv.tex`, lines 693–697)

- **Source statement**: In the second part of Example 2, the map $\widetilde{\Psi} : \mathbb{R}^3 \to \mathbb{R}^4$ given by $(x_1, x_2, x_3) \mapsto (x_1, x_2, \cos x_3, \sin x_3)$ is stated to be a smooth embedding of $\mathbb{R}^3$ into $\mathbb{R}^4$ (while the accompanying prose notes that it embeds $\mathbb{R}^2 \times \mathbb{S}^1$ into $\mathbb{R}^4$).
- **Discrepancy**: On $\mathbb{R}^3$, $\widetilde{\Psi}$ is $2\pi$-periodic in $x_3$ and hence not injective ($\widetilde{\Psi}(0, 0, 0) = \widetilde{\Psi}(0, 0, 2\pi) = (0, 0, 1, 0)$), so it is not a smooth embedding of $\mathbb{R}^3$ into $\mathbb{R}^4$. It is a smooth immersion on $\mathbb{R}^3$, its vector fields are $\widetilde{\Psi}$-related to the $4 \times 4$ bilinear system in line 695, and it restricts injectively to $\mathbb{R}^2 \times (-\pi, \pi]$ (corresponding to $\mathbb{R}^2 \times \mathbb{S}^1$).
- **Lean verification** (`Papers/arxiv-2512.17036/Examples.lean`):
  - `unicyclePsiTilde_not_injective` and `unicyclePsiTilde_not_isSmoothEmbedding` verify the non-injectivity on $\mathbb{R}^3$.
  - `unicyclePsiTilde_isImmersion`, `unicyclePsiTilde_isPsiRelated`, and `unicyclePsiTilde_injOn_strip` formalize the valid immersion, $\widetilde{\Psi}$-related bilinear representation, and injectivity on $\mathbb{R}^2 \times (-\pi, \pi]$.
