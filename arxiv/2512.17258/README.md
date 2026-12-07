# Quadratic Embedding Constants of Corona Graphs (`arxiv-2512.17258`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Ferdi, Edy Tri Baskoro, Nobuaki Obata, and Aditya Purwa Santika,
> *Quadratic Embedding Constants of Corona Graphs*, `arXiv:2512.17258v1` (December 2025),
> `FBOS_QEC_CoronaGraph_20251219.tex`.

## Source & Attribution

- **Title**: *Quadratic Embedding Constants of Corona Graphs*
- **Author(s)**: Ferdi, Edy Tri Baskoro, Nobuaki Obata, Aditya Purwa Santika
- **Copyright**: Copyright © 2025 Ferdi, Edy Tri Baskoro, Nobuaki Obata, Aditya Purwa Santika (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.17258 (`arXiv:2512.17258v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Module Map

### Upstream Canonical Infrastructure
- `PaperLib.Combinatorics.FailedZeroForcing.Products`,
  `PaperLib.Combinatorics.StructuralDecomposition.Modular`,
  `PaperLib.Algebra.GraphAlgebra.AdjacencyAlgebra`,
  `PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian`,
  `PaperLib.Combinatorics.DistanceSpectrum.EuclideanEmbedding`,
  `PaperLib.Combinatorics.DistanceSpectrum.QuadraticEmbedding`,
  `PaperLib.Combinatorics.QuantumWalk.MatrixSpectralProj`,
  `PaperLib.Combinatorics.SpectralGraph.MainEigenvalue`,
  `PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra`,
  `PaperLib.Combinatorics.SimpleGraph.Kneser`, `TauCeti.LinearAlgebra.Eigenspace.Matrix`, and
  `Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs`: canonical carriers for `SimpleGraph.corona`,
  `SimpleGraph.join`, `SimpleGraph.distanceMatrix`, `SimpleGraph.allOnesMatrix`, `SimpleGraph.qec`,
  `SimpleGraph.IsOfQEClass`, `SimpleGraph.qecLagrangeSpectrum`, `spectrum ℝ A`,
  `Matrix.euclideanEigenspace`, `Matrix.realSpectralProj`, and `SimpleGraph.mainEigenvalues`.

### Paper Modules (`Papers/arxiv_2512_17258/`)
All paper declarations live strictly inside `namespace Papers.arxiv_2512_17258`:

1. `CoronaDistance.lean` (Section 2.1 & isometric embeddings of Section 2.2):
   connectivity of $G \odot H$ (`connected_corona_iff`), Cartesian product realization
   `coronaProdEquiv`, cone distances and block distance matrix of $K_1 + H$
   (`distanceMatrix_join_completeGraph_unit_eq_fromBlocks`), Kronecker decomposition of
   $D_{G \odot H}$ (`reindex_distanceMatrix_corona_eq_kronecker_fromBlocks`, Lemma 2.1), and
   isometric embeddings of $G$, $K_1 + H$, and $P_4$ into $G \odot H$.
2. `MatrixOmega.lean` (Subsections 3.1 & 3.2):
   matrix main eigenvalues `IsMatrixMainEigenvalue` / `matrixMainEigenvalues` and all-ones weights
   `projAllOnesSq` over canonical `spectrum ℝ A` and `Matrix.realSpectralProj`, pole count $k_A$
   (`matrixMainOtherCount`), ascending augmented main eigenvalues `matrixMainAugOrderEmb`,
   $\omega_A(\lambda)$ (`matrixCoronaOmega`), resolvent formula
   `matrixCoronaOmega_eq_one_add_mul_resolvent`, real analyticity, Wronskian derivative bound, and
   asymptotic/polar limits (Lemma 3.1).
3. `MatrixPsi.lean` (Subsections 3.2 & 3.3):
   cleared-denominator polynomial $p(\lambda)$ (`matrixCoronaDenPoly`) of degree $k_A$ and leading
   coefficient $n + 1$, strict interlacing and exhaustion of the $k_A$ real zeros of $\omega_A$
   (Lemmas 3.2–3.3, Proposition 3.4), sign dichotomy for the largest zero $\lambda_*$
   (`matrixCoronaLambdaStar`, Proposition 3.5), analytic extension of $\psi_A(\lambda)$ across the
   poles of $\omega_A$ (`matrixCoronaPsi`), positive derivative and $(k_A + 1)$-branch
   monotonicity/limits (Proposition 3.6), and the rightmost branch inverse $\psi_{A*}^{-1}$
   (`matrixCoronaPsiInv`, Proposition 3.7).
4. `LagrangeReduction.lean` (Subsections 2.2 & 4.1):
   isometric lower bound $\mathrm{QEC}(G \odot H) \ge \max\{-2 + \sqrt{2}, \mathrm{QEC}(G),
   \mathrm{QEC}(K_1 + H)\}$ (Lemma 2.3), zero-sum quadratic decomposition, QE-class closure, and
   boundary vanishing $\mathrm{QEC}(G \odot H) = 0$ (Proposition 2.4), Lagrange maximum formula
   (Proposition 2.5), fiber decomposition and reformulated basic equations (Lemma 2.6,
   Proposition 2.7), $k_H \ge 1$ and Perron–Frobenius main eigenvalue of $A_H$ (Lemma 4.1), and
   graph-level `coronaOmega`, `coronaPsi`, and `coronaPsiInv` theory (Proposition 4.2).
5. `MainFormula.lean` (Subsections 4.2 & 4.3):
   spectral partition $\lambda(\mathcal{S}) = \Gamma_1 \cup \Gamma_2 \cup \Gamma_3$, resolvent
   reduction under $\det(A_H + (2 + \lambda)I) \neq 0$ (Lemma 4.3), characterization and maximum
   of $\Gamma_1$ and $\Gamma_1 \cup \Gamma_2$ (Lemmas 4.4–4.6), provisional formula
   $\mathrm{QEC}(G \odot H) = \max\{\psi_{H*}^{-1}(\mathrm{QEC}(G)), \gamma_3\}$ in `EReal` and
   `ℝ` (Proposition 4.7), threshold and spectral criteria for
   $\mathrm{QEC}(G \odot H) = \psi_{H*}^{-1}(\mathrm{QEC}(G))$ (Proposition 4.8,
   Theorems 4.9–4.11), and induced-$P_3$ characterization of $\min \mathrm{ev}(A_H) > -\sqrt{2}$
   (Remark 4.12).
6. `RegularSpectra.lean` (Subsection 4.4 & Section 5 spectral foundations):
   unique main eigenvalue of $\kappa$-regular graphs (Lemma 4.13 & converse), closed-form
   $\omega_H$, $\lambda_*$, $\psi_H$, and quadratic-radical $\psi_{H*}^{-1}$, unconditional proof
   of $\mathrm{QEC}(K_1 + H)$ for regular $H$ (Lemma 4.15) and its sign equivalences with
   $\min \mathrm{ev}(A_H) \lessgtr -2$ (Proposition 4.16), plus disjoint-union, empty, complete,
   even-cycle, and $p_1 K_{q_1} \cup p_2 K_{q_2}$ spectra (`twoCliqueUnionGraph`).
7. `CoronaExamples.lean` (Subsection 4.4 Theorems 4.14 & 4.17 and Section 5):
   regular-fiber main formula (Theorem 4.14), $\min \mathrm{ev}(A_H) = -2$ dichotomy formula
   (Theorem 4.17), all seven canonical examples ($G \odot \bar{K}_n$, $K_2 \odot \bar{K}_n$,
   $K_m \odot K_1$, $G \odot p K_q$, $G \odot K_n$, $G \odot p C_q$, and
   $G \odot (p_1 K_{q_1} \cup p_2 K_{q_2})$), strict bound $\mathrm{QEC}(G \odot H) > -2 + \sqrt{2}$
   for $|V_1|, |V_2| \ge 2$, and the Remark 5.8 counterexample and sharp repaired characterization.

## Formalization Notes

- **Remark 5.8 extremal characterization (`FBOS_QEC_CoronaGraph_20251219.tex:2490`, `arXiv:2512.17258v1`)**:
  In Remark 5.8 (`lines 2490–2492`), after showing $\mathrm{QEC}(G \odot H) > -2 + \sqrt{2}$
  whenever $|V_1| \ge 2$ and $|V_2| \ge 2$ (proved in
  `Papers.arxiv_2512_17258.connected_neg_two_add_sqrt_two_lt_qec_corona_of_nontrivial`), the
  authors state:
  > "In other words, $\mathrm{QEC}(G\odot H)= -2+\sqrt{2}$ holds if and only if $G\cong K_2$ and
  > $H\cong K_1$, that is, $G\odot H \cong P_4$."
  - **Counterexample & disproof**: While $\mathrm{QEC}(G \odot H) = -2 + \sqrt{2}$ forces
    $|V_2| = 1$ ($H \cong K_1$), it does not force $|V_1| = 2$ ($G \cong K_2$). Consistent with
    Example 5.3 (`\label{05ex:bearded complete graph}`, `lines 2242–2250`), every bearded complete
    graph $K_m \odot K_1$ with $m \ge 2$ satisfies $\mathrm{QEC}(K_m \odot K_1) = -2 + \sqrt{2}$.
    Taking $G = K_3$ (`|V_1| = 3 \ge 2`, connected) and $H = K_1$ (`|V_2| = 1`) yields
    `Papers.arxiv_2512_17258.qec_corona_completeGraph_three_one_counterexample` and the universal
    disproof `Papers.arxiv_2512_17258.not_forall_qec_corona_eq_neg_two_add_sqrt_two_imp_iso_pathGraph_four`
    under standard Lean axioms.
  - **Sharp repair**: Since $\psi_{K_1 *}^{-1}$ is strictly increasing with
    $\psi_{K_1 *}^{-1}(-1) = -2 + \sqrt{2}$ and connected graphs satisfy $\mathrm{QEC}(G) = -1
    \iff G = \top$ (`Papers.arxiv_2512_17258.connected_qec_eq_neg_one_iff_eq_top`), the sharp
    necessary and sufficient condition proved in
    `Papers.arxiv_2512_17258.connected_qec_corona_eq_neg_two_add_sqrt_two_iff` is
    $\mathrm{QEC}(G \odot H) = -2 + \sqrt{2} \iff G = \top \wedge \mathrm{Subsingleton}\;V_2$
    (equivalently, $G \cong K_m$ for $m \ge 2$ and $H \cong K_1$).
