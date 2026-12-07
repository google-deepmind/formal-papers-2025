# On the Characteristic polynomial of ABS Matrix and ABS-Energy of Some Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sharad Barde, Ganesh Mundhe, Mayur Kshirsagar, and A. N. Bhavale,
*On the Characteristic polynomial of ABS Matrix and ABS-Energy of Some Graphs*, `arXiv:2509.02155v1`
(`https://arxiv.org/abs/2509.02155`).

## Source & Attribution

- **Title**: *On the Characteristic polynomial of ABS Matrix and ABS-Energy of Some Graphs*
- **Author(s)**: Sharad Barde, Ganesh Mundhe, Mayur Kshirsagar, A. N. Bhavale
- **Copyright**: Copyright © 2025 Sharad Barde, Ganesh Mundhe, Mayur Kshirsagar, A. N. Bhavale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.02155 (`arXiv:2509.02155v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, and proofs in `main__1_.tex`
(`arXiv:2509.02155v1`, Sections 1–4) are formalized inside `namespace Papers.arxiv_2509_02155`
and proved under **standard Lean axioms**. Several algebraic exponent, equality-case, boundary,
and energy-factor discrepancies in the preprint are documented with compiling counterexamples on
connected regular graphs and sharp repaired statements in `## Formalization Notes` below.

## Formalization Notes

Factual notes on mathematical discrepancies and boundary conventions identified while formalizing
`main__1_.tex` (`arXiv:2509.02155v1`), together with compiling
counterexamples and sharp repaired Lean 4 statements:

1. **Section 2, Lemma 2.1(ii) (`main__1_.tex:163`, `arXiv:2509.02155v1`)**:
   The printed identity $F(G)^t F(G) = 2 I_n + A(L(G))$ writes $2 I_n$ where the matrix dimension is
   $m = |E(G)|$, i.e., $2 I_m + A(L(G))$ (as used in Section 2 of the source itself). Proved on
   `G.edgeSet` in `Papers.arxiv_2509_02155.transpose_mul_edgeIncMatrix`.
2. **Section 2, Theorem 2.3 (`main__1_.tex:173-186`, `arXiv:2509.02155v1`)**:
   The source writes $\phi(G : \mu) = \bigl(\frac{\sqrt{r^2 - r}}{r}\bigr) \psi\bigl(G : \frac{\mu}{\sqrt{r^2 - r} / r}\bigr)$.
   Factoring $\frac{\sqrt{r^2 - r}}{r}$ out of the $n \times n$ determinant $\det(\mu I_n - \frac{\sqrt{r^2 - r}}{r} A(G))$
   (line 183, $n = |V(G)|$) yields the $n$-th power $\bigl(\frac{\sqrt{r^2 - r}}{r}\bigr)^n$.
   - *Counterexample*: `Papers.arxiv_2509_02155.eval_absCharpoly_completeGraph_three_ne_unexponentiated`
     on $K_3$ (`⊤ : SimpleGraph (Fin 3)`, connected, `2`-regular, $n = 3$) at $\mu = 1$.
   - *Repaired statements*: `Papers.arxiv_2509_02155.eval_absCharpoly_of_isRegularOfDegree` (`2 ≤ r`)
     and `Papers.arxiv_2509_02155.absCharpoly_of_isRegularOfDegree_le_one` (`r ≤ 1`).
3. **Section 2, Theorem 2.4 (`main__1_.tex:193-225`, `arXiv:2509.02155v1`)**:
   The source writes $\phi(S(G) : \mu) = \bigl(\frac{r}{r + 2}\bigr) \mu^{m - n} \psi\bigl(G : \frac{\mu^2(r + 2) - r^2}{r}\bigr)$.
   Factoring $\frac{r}{r + 2}$ out of the $n \times n$ Schur-complement determinant (line 221) yields
   $\bigl(\frac{r}{r + 2}\bigr)^n$.
   - *Counterexamples*: `Papers.arxiv_2509_02155.eval_absCharpoly_subdivisionGraph_completeGraph_three_ne`
     and `Papers.arxiv_2509_02155.not_forall_eval_absCharpoly_subdivisionGraph_unexponentiated`
     on $K_3$ ($r = 2$, $n = m = 3$, $\mu = 1$: $\phi(S(K_3) : 1) = -1/4 \neq -1$).
   - *Repaired statements*: `Papers.arxiv_2509_02155.eval_absCharpoly_subdivisionGraph_of_isRegularOfDegree`
     (`2 ≤ r`, where $n \le m$), `Papers.arxiv_2509_02155.mul_eval_absCharpoly_subdivisionGraph_of_isRegularOfDegree`
     (`1 ≤ r`), and `Papers.arxiv_2509_02155.eval_absCharpoly_subdivisionGraph_zpow_of_isRegularOfDegree`
     (`1 ≤ r`, $\mu \neq 0$).
4. **Section 2, Theorem 2.5 (`main__1_.tex:232-265`, `arXiv:2509.02155v1`)**:
   The source omits the exponent $n = |V(G)|$ on the prefactor $\sqrt{\frac{2r - 1}{2r}}\,\mu + \frac{r}{r + 1}$
   when factoring it out of the $n \times n$ Schur-complement determinant (line 262).
   - *Counterexample*: `Papers.arxiv_2509_02155.eval_absCharpoly_semitotalPointGraph_completeGraph_three_ne`
     on $K_3$ ($r = 2$, $n = m = 3$, $\mu = 2$).
   - *Repaired statements*: `Papers.arxiv_2509_02155.eval_absCharpoly_semitotalPointGraph_of_isRegularOfDegree`
     (`2 ≤ r`), `Papers.arxiv_2509_02155.mul_eval_absCharpoly_semitotalPointGraph_of_isRegularOfDegree`
     (`1 ≤ r`), and `Papers.arxiv_2509_02155.eval_absCharpoly_semitotalPointGraph_zpow_of_isRegularOfDegree`
     (`1 ≤ r`, $\mu \neq 0$).
5. **Section 2, Theorem 2.6 (`main__1_.tex:271-305`, `arXiv:2509.02155v1`)**:
   The source writes $G(L)$ for $L(G)$ (line 274) and omits the exponent $m = |E(G)|$ on the prefactor
   $\sqrt{\frac{4r - 2}{4r}}\,\mu + \frac{3r - 2}{3r}$ when factoring it out of the $m \times m$
   Schur-complement determinant (line 302).
   - *Counterexamples*: `Papers.arxiv_2509_02155.eval_absCharpoly_semitotalLineGraph_completeGraph_three_ne`
     and `Papers.arxiv_2509_02155.not_forall_eval_absCharpoly_semitotalLineGraph_unexponentiated`
     on $K_3$ ($r = 2$, $n = m = 3$, $\mu = 2$).
   - *Repaired statements*: `Papers.arxiv_2509_02155.eval_absCharpoly_semitotalLineGraph_of_isRegularOfDegree`
     (`1 ≤ r`, $\mu \neq 0$, integer power $\mu^{n - m}$),
     `Papers.arxiv_2509_02155.mul_eval_absCharpoly_semitotalLineGraph_of_isRegularOfDegree` (`1 ≤ r`),
     `Papers.arxiv_2509_02155.eval_absCharpoly_semitotalLineGraph_of_isRegularOfDegree_le_two`
     (`1 ≤ r ≤ 2`), and `Papers.arxiv_2509_02155.eval_absCharpoly_semitotalLineGraph_of_isRegularOfDegree_two` (`r = 2`).
6. **Section 3, Lemma 3.3 (`main__1_.tex:493-495`) and Corollary 3.7 (`main__1_.tex:513-516`, `arXiv:2509.02155v1`)**:
   The cycle-graph eigenvalue formulas $\lambda_i = 2 \cos(2\pi i / n)$ and $\mu_i = \sqrt{2} \cos(2\pi i / n)$
   require the simple-graph order condition $n \ge 3$: `SimpleGraph.cycleGraph 2 = ⊤` ($K_2$) has
   adjacency roots `{1, -1}` rather than `{-2, 2}` and $ABS$ roots `{0, 0}` rather than `{√2, -√2}`,
   verified in `Papers.arxiv_2509_02155.roots_adjCharpoly_cycleGraph_two_ne_cos_formula` and
   `Papers.arxiv_2509_02155.roots_absCharpoly_cycleGraph_two_ne_cos_formula`.
7. **Section 3, Lemma 3.4 (`main__1_.tex:496-498`) and Theorem 3.9 (`main__1_.tex:529-531`, `arXiv:2509.02155v1`)**:
   Presenting the spectrum of $S_n$ as two extreme eigenvalues $\pm\sqrt{n - 1}$ (respectively
   $\pm\sqrt{(n - 1)(n - 2) / n}$) together with $n - 2$ zeros requires $n \ge 2$; for $n = 1$,
   `starGraph (0 : Fin 1)` has a single eigenvalue `0` (`Papers.arxiv_2509_02155.adjCharpoly_starGraph_one`,
   `Papers.arxiv_2509_02155.roots_adjCharpoly_starGraph_one_ne_pair`,
   `Papers.arxiv_2509_02155.absCharpoly_starGraph_one`,
   `Papers.arxiv_2509_02155.roots_absCharpoly_starGraph_one_ne_pair`).
8. **Section 3, Theorem 3.10 (`main__1_.tex:537-550`, `arXiv:2509.02155v1`)**:
   The upper bound $\sum_{i=1}^n \mu_i^2 \le (n - 1)(n - 2 R_{-1}(G))$ holds for all connected graphs
   of order $n \ge 3$ (and hence $n \ge 4$), and for $r$-regular graphs ($r \ge 1$) the identity
   $\sum_{i=1}^n \mu_i^2 = r(n - 2 R_{-1}(G))$ holds (line 548). However, lines 539–540 state that
   equality in $(n - 1)(n - 2 R_{-1}(G))$ holds if and only if $G$ is $r$-regular (assuming on line 546
   that every vertex of an $r$-regular graph has degree $n - 1$). Equality holds if and only if $G \cong K_n$
   (`G = ⊤`).
   - *Counterexample*: `Papers.arxiv_2509_02155.sum_absEigenvalues_sq_lt_cycleGraph_four` on the
     connected `2`-regular cycle $C_4$ ($n = 4$: $\sum_{i=1}^4 \mu_i^2 = 4 < 6 = (4 - 1)(4 - 2 R_{-1}(C_4))$).
   - *Repaired statements*: `Papers.arxiv_2509_02155.sum_absEigenvalues_sq_le`,
     `Papers.arxiv_2509_02155.sum_absEigenvalues_sq_eq_iff_eq_top` (`↔ G = ⊤`), and
     `Papers.arxiv_2509_02155.sum_absEigenvalues_sq_of_isRegularOfDegree`.
9. **Section 4, Theorem 4.2 (`main__1_.tex:603-679`, `arXiv:2509.02155v1`)**:
   In lines 663–664, the $1 \times 1$ matrix product $J_{1 \times k} I_k J_{k \times 1} = k$ is simplified
   as $1$, turning the cubic discriminant numerator $4 r k^3 + (13 r - 8) k^2 + (11 r - 9) k + 2 r - 2$
   into $5 r k^2 + 15 r k - 9 k + 10 r - 10$; and on lines 676–678 (and statement line 604),
   $\sum_{j=1}^n |\lambda_j| = E_A(G)$ is written as $E_A(Spl_k(G))$, whereas $E_A(Spl_k(G)) = \sqrt{4 k + 1}\, E_A(G)$.
   - *Counterexamples*: `Papers.arxiv_2509_02155.absEnergy_multiSplittingGraph_completeGraph_three_ne_verbatim`
     and `Papers.arxiv_2509_02155.absEnergy_multiSplittingGraph_completeGraph_three_ne_quadratic`
     on $K_3$ ($r = 2$, $k = 2$: $E_{ABS}(Spl_2(K_3)) = 4 \sqrt{41/6}$, vs. $12\sqrt{23/6}$ and $4\sqrt{23/6}$).
   - *Repaired statements*: `Papers.arxiv_2509_02155.absEnergy_multiSplittingGraph_of_isRegularOfDegree`
     (in terms of $E_A(G)$) and
     `Papers.arxiv_2509_02155.absEnergy_multiSplittingGraph_eq_mul_energy_multiSplittingGraph`
     (in terms of $E_A(Spl_k(G))$).
10. **Section 4, Theorem 4.3 (`main__1_.tex:680-712`, `arXiv:2509.02155v1`)**:
    On lines 710–711 (and statement line 681), $\sum_{j=1}^n |\lambda_j| = E_A(G)$ is written as
    $E_A(D_k(G)) = k E_A(G)$, counting the factor $k$ twice.
    - *Counterexample*: `Papers.arxiv_2509_02155.absEnergy_shadowGraph_completeGraph_three_ne_mul_shadow_energy`
      on $K_3$ ($r = 2$, $k = 2$).
    - *Repaired statements*: `Papers.arxiv_2509_02155.absEnergy_shadowGraph_of_isRegularOfDegree`
      ($E_{ABS}(D_k(G)) = k \sqrt{1 - 1/(kr)}\, E_A(G)$) and
      `Papers.arxiv_2509_02155.absEnergy_shadowGraph_eq_mul_energy_shadowGraph`
      ($E_{ABS}(D_k(G)) = \sqrt{1 - 1/(kr)}\, E_A(D_k(G))$).

## Canonical Shared Carriers

The formalization states its results directly on upstream `Mathlib` and `PaperLib` carriers:

- Finite simple graphs `SimpleGraph V`, adjacency matrices `SimpleGraph.adjMatrix`, vertex-edge
  incidence matrices `SimpleGraph.edgeIncMatrix`, line graphs `SimpleGraph.lineGraph`, path graphs
  `SimpleGraph.pathGraph`, cycle graphs `SimpleGraph.cycleGraph`, star graphs
  `SimpleGraph.starGraph`, complete bipartite graphs `completeBipartiteGraph`, and complete graphs
  `⊤ : SimpleGraph (Fin n)`.
- Derived graph constructions `SimpleGraph.subdivisionGraph` ($S(G)$),
  `SimpleGraph.semitotalPointGraph` ($T_1(G)$), `SimpleGraph.semitotalLineGraph` ($T_2(G)$),
  `SimpleGraph.multiSplittingGraph` ($Spl_k(G)$), `SimpleGraph.shadowGraph` ($D_k(G)$), and the
  all-ones matrix `SimpleGraph.allOnesMatrix`.
- Weighted adjacency spectra and energies `SimpleGraph.absWeight`, `SimpleGraph.absIndex`,
  `SimpleGraph.weightedAdjMatrix`, `SimpleGraph.weightedAdjEigenvalues`,
  `SimpleGraph.degreeWeightedEnergy`, `SimpleGraph.degreeTopologicalIndex`,
  `SimpleGraph.edgeDegreeSum`, `SimpleGraph.generalRandicIndex`
  ($R_{-1}(G) = \text{generalRandicIndex } G\ (-1)$), `SimpleGraph.adjEigenvalues`,
  `SimpleGraph.energy`, and `Matrix.charpolyEnergy`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2509_02155.lean` | Umbrella module re-exporting all submodules |
| `Papers/arxiv_2509_02155/Defs.lean` | $ABS$ and harmonic weights/indices, `absMatrix`, `absCharpoly`, `adjCharpoly`, `absEigenvalues`, `absEnergy`, `semitotalPointGraph` ($T_1(G)$), and `semitotalLineGraph` ($T_2(G)$) |
| `Papers/arxiv_2509_02155/MatrixLemmas.lean` | Incidence Gram identities (`edgeIncMatrix`), $2 \times 2$ Schur-complement block determinant formulas (Section 2, Lemmas 2.1–2.2), and Hermitian Kronecker product characteristic polynomial and energy multiplicativity (Section 4, Lemma 4.1) |
| `Papers/arxiv_2509_02155/RegularCharpoly.lean` | $ABS$ characteristic polynomials of an $r$-regular graph $G$, its subdivision graph $S(G)$, semitotal point graph $T_1(G)$, and semitotal line graph $T_2(G)$ (Section 2, Theorems 2.3–2.6) |
| `Papers/arxiv_2509_02155/PathCharpoly.lean` | $ABS$ characteristic polynomial of the path graph $P_n$ via the scaled Chebyshev recurrence $\varOmega_m$ and worked $P_5$ specialization (Section 2, Theorem 2.7) |
| `Papers/arxiv_2509_02155/AdjacencySpectra.lean` | Adjacency characteristic polynomials and ordered eigenvalues of $K_n$, $K_{m,n}$, $C_n$, and $S_n$ (Section 3, Lemmas 3.1–3.4) |
| `Papers/arxiv_2509_02155/AbsEigenvalues.lean` | $ABS$ characteristic polynomials and ordered eigenvalues of $r$-regular graphs, $K_n$, $C_n$, $K_{m,n}$, and $S_n$ (Section 3, Theorem 3.5, Corollaries 3.6–3.7, Theorems 3.8–3.9) |
| `Papers/arxiv_2509_02155/SpectralBounds.lean` | Modified-Zagreb ($R_{-1}$) upper bound with equality iff $G = \top$ and harmonic-index spectral moment identities for $\sum \mu_i^2$ and $\sum_{i < j} \mu_i \mu_j$ (Section 3, Theorems 3.10–3.11) |
| `Papers/arxiv_2509_02155/SplittingShadowEnergy.lean` | Exact adjacency and $ABS$ energies of the $k$-splitting graph $Spl_k(G)$ and $k$-shadow graph $D_k(G)$ of an $r$-regular graph (Section 4, Theorems 4.2–4.3) |
| `Papers/arxiv_2509_02155/Errata.lean` | Compiling counterexamples on $K_3$ witnessing the Section 2 and Section 4 source discrepancies documented in `## Formalization Notes` |

## Source Correspondence Summary

- **Section 1 (Introduction & Definitions, lines 71–155)**:
  - $ABS$ index and $ABS$ matrix $\tilde{A}(G)$: `absWeight`, `absIndex`, `absMatrix`.
  - Adjacency energy $E_A(G)$ and $ABS$ energy $E_{ABS}(G)$: `SimpleGraph.energy`, `absEigenvalues`,
    `absEnergy`, `sum_absEigenvalues_eq_zero`, `absEnergy_eq_sum_absEigenvalues`.
- **Section 2 (ABS Characteristic Polynomials, lines 156–477)**:
  - Characteristic polynomials $\phi(G : \mu)$ and $\psi(G : \mu)$, subdivision graph $S(G)$
    (Definition 2.1), semitotal point graph $T_1(G)$ (Definition 2.2), and semitotal line graph
    $T_2(G)$ (Definition 2.3): `absCharpoly`, `adjCharpoly`, `SimpleGraph.subdivisionGraph`,
    `semitotalPointGraph`, `semitotalLineGraph`, and their vertex degree lemmas.
  - Lemma 2.1 (lines 159–165): `edgeIncMatrix_mul_transpose_of_isRegularOfDegree`,
    `transpose_mul_edgeIncMatrix`.
  - Lemma 2.2 (lines 166–171): `det_fromBlocks_of_isUnit_topLeft`,
    `det_fromBlocks_of_isUnit_botRight`, `det_fromBlocks_X_topLeft`, `det_fromBlocks_X_botRight`.
  - Theorems 2.3–2.6 (lines 173–305): `eval_absCharpoly_of_isRegularOfDegree`,
    `eval_absCharpoly_subdivisionGraph_of_isRegularOfDegree`,
    `eval_absCharpoly_semitotalPointGraph_of_isRegularOfDegree`,
    `eval_absCharpoly_semitotalLineGraph_of_isRegularOfDegree` (plus polynomial-cleared and
    integer-exponent forms).
  - Theorem 2.7 (lines 306–476): `pathInteriorPoly`, `absCharpoly_pathGraph`,
    `eval_absCharpoly_pathGraph`, `absCharpoly_pathGraph_five`.
- **Section 3 (ABS Eigenvalues & Bounds, lines 480–575)**:
  - Lemmas 3.1–3.4 (lines 486–498): `adjCharpoly_completeGraph`,
    `adjCharpoly_completeBipartiteGraph`, `adjCharpoly_cycleGraph`, `adjCharpoly_starGraph`, and
    ordered `adjEigenvalues_*` formulas (`3 ≤ n` for simple cycles $C_n$, `2 ≤ n` for two-extremum
    star spectra $S_n$).
  - Theorem 3.5 (lines 500–506): `absEigenvalues_of_isRegularOfDegree`,
    `absEigenvalues_of_connected_isRegularOfDegree`.
  - Corollary 3.6 (lines 507–512): `absEigenvalues_completeGraph_zero`,
    `absEigenvalues_completeGraph_of_pos`.
  - Corollary 3.7 (lines 513–520): `absCharpoly_cycleGraph`, `roots_absCharpoly_cycleGraph`.
  - Theorem 3.8 (lines 522–527): `absEigenvalues_completeBipartiteGraph_zero`,
    `absEigenvalues_completeBipartiteGraph_mid`, `absEigenvalues_completeBipartiteGraph_last`.
  - Theorem 3.9 (lines 529–535): `absEigenvalues_starGraph_zero`,
    `absEigenvalues_starGraph_mid`, `absEigenvalues_starGraph_last`.
  - Theorem 3.10 (lines 537–550): `sum_absEigenvalues_sq_le`,
    `sum_absEigenvalues_sq_eq_iff_eq_top`, `sum_absEigenvalues_sq_of_isRegularOfDegree`.
  - Theorem 3.11 (lines 552–575): `sum_absEigenvalues_sq_eq`, `sum_absEigenvalues_mul_lt_eq`.
- **Section 4 (Splitting & Shadow Graph ABS Energy, lines 579–712)**:
  - Definitions 4.1–4.3 (lines 583–598): `SimpleGraph.multiSplittingGraph`,
    `SimpleGraph.shadowGraph`, `Matrix.kroneckerMap`.
  - Lemma 4.1 (lines 599–601): `charpoly_kronecker_of_isHermitian`,
    `charpolyEnergy_kronecker_of_isHermitian'`.
  - Theorem 4.2 (lines 603–679): `energy_multiSplittingGraph`,
    `absEnergy_multiSplittingGraph_of_isRegularOfDegree`,
    `absEnergy_multiSplittingGraph_eq_mul_energy_multiSplittingGraph`.
  - Theorem 4.3 (lines 680–712): `energy_shadowGraph`,
    `absEnergy_shadowGraph_of_isRegularOfDegree`,
    `absEnergy_shadowGraph_eq_mul_energy_shadowGraph`.
