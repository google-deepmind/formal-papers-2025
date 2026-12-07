# Turing Patterns on Adaptive Networks (`arXiv:2509.10124v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of *Turing patterns on adaptive networks* by Marie Dorchain, S. Nirmala Jenifer, and Timoteo Carletti (`arXiv:2509.10124v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical shared `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *Turing patterns on adaptive networks*
- **Author(s)**: Marie Dorchain, S. Nirmala Jenifer, Timoteo Carletti
- **Copyright**: Copyright © 2026 Marie Dorchain, S. Nirmala Jenifer, Timoteo Carletti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.10124 (`arXiv:2509.10124v2`); arXiv nlin.PS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and their companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Structure

All analytical theory, linearizations, spectral reductions, Turing instability criteria, qualitative ODE invariants, model specializations (Brusselator and FitzHugh–Nagumo), concrete parameter witnesses, and repaired source discrepancies from `MainDocument.tex` are formalized under standard Lean axioms. Direct fourth-order Runge–Kutta numerical time-series integrations and empirical histogram fits reported in the figures are outside the deductive scope of the formalization; for every concrete parameter regime (`K_20`, `K_2`, `K_9`, `K_52`, and `K_15`), the corresponding exact equilibrium, Hurwitz stability, continuous Turing criterion, and discrete Laplacian mode membership/exclusion statements are proved formally.

| Module | Contents |
| :--- | :--- |
| [`Model.lean`](Papers/arxiv_2509_10124/Model.lean) | Unweighted and weighted graph Laplacians (Eqs. (10), (1)), global and local pattern amplitudes (Eqs. (5), (6)), coupled ODE system (Eqs. (2), (7), (8)), homogeneous equilibrium, and quadratic/cubic responses (Eqs. (18), (20)) |
| [`ResponseDynamics.lean`](Papers/arxiv_2509_10124/ResponseDynamics.lean) | Four-panel drift/stability regimes (Fig. 2), Grönwall positive invariance of `(0, w₁*)` and `(w₁*, w₂*)` (Footnotes 2 & 3), finite-time blowup above `w₁*`, exponential convergence bounds, and Appendix B global-amplitude dynamics |
| [`Linearization.lean`](Papers/arxiv_2509_10124/Linearization.lean) | Block matrices `modeMatrix`, `reactionDiffBlock` (Eq. (12)), `adjDiagMatrix`, `linearizedBlockLowerMatrix`, `linearizedSystemMatrix` (Eq. (11)), `activeEdgeMatrix`, active-edge restriction `adaptiveSystemActiveRHS`, and exact Fréchet derivative linearizations for full and active-edge local/global systems |
| [`SpectralReduction.lean`](Papers/arxiv_2509_10124/SpectralReduction.lean) | Non-positivity and zero-mode multiplicity of `unweightedLaplacian`, Kronecker orthogonal block-diagonalization, characteristic polynomial factorization, active-edge Hurwitz equivalence, local exponential decay for `adaptiveSystemActiveRHS`, `globalAdaptiveSystemActiveRHS`, and non-edge-fixed `adaptiveSystemRHS` trajectories, and eigenvector lifting to Lyapunov instability |
| [`TuringInstability.lean`](Papers/arxiv_2509_10124/TuringInstability.lean) | Dispersion relation `ρ(x)` (Eq. (13)), continuous Turing criterion (Eq. (14)), unstable spectral band `(Λ_-, Λ_+)`, discrete network instability, stabilization, and nonlinear active-edge exponential decay theorems, and Gierer–Meinhardt activator–inhibitor conditions |
| [`Brusselator.lean`](Papers/arxiv_2509_10124/Brusselator.lean) | Brusselator kinetics (Eq. (15)), equilibrium `(1, b/c)`, exact Fréchet derivative, Hurwitz/Turing conditions, complete-graph spectral characterization, concrete parameter verifications (`n = 20, 2, 9, 52`), and Section 4 heterogeneous-diffusion effective Laplacians |
| [`FitzHughNagumo.lean`](Papers/arxiv_2509_10124/FitzHughNagumo.lean) | Networked FitzHugh–Nagumo model (Eq. (S-2)), edge-gated weight ODE (Eq. (S-1)), Grönwall symmetry persistence (Eq. (S-3)), Gaussian kernel (Eq. (S-4)), coupled full and active-edge linearizations (Eq. (S-9)), local exponential decay for `fhnAdaptiveSystemActiveRHS`, FHN Turing unstable band (Eqs. (S-13), (S-17)), and `K_15` witness (`n = 15`) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2509_10124/ErrataCounterexamples.lean) | Formal counterexamples and sharp repairs for the three discrepancies documented in [Formalization Notes](#formalization-notes) |

## Formalization Notes

The following minor statement and proof discrepancies were observed in `MainDocument.tex` (`arXiv:2509.10124v2`) during formalization in `Papers/arxiv_2509_10124/`. Every item is paired with a formal counterexample and sharp repair proved under standard Lean axioms in [`ErrataCounterexamples.lean`](Papers/arxiv_2509_10124/ErrataCounterexamples.lean).

1. **Weight-eigenvalue multiplicity (`E` vs `2E`)** — `MainDocument.tex:216, 235` (Subsection 2.2) and `MainDocument.tex:577` (Appendix C):
   - *Source text*: In the $(2n + n^2) \times (2n + n^2)$ linearized matrix $\mathbf{M}$ (with $\mathbf{A}' = \mathrm{diag}(a_{11}, \dots, a_{nn})$ indexing all $n^2$ ordered pairs $(i,j)$), the eigenvalues $A^* \partial_w k(w_1^*)$ (main text) and $-b w^*$ (Appendix C) are stated to have multiplicity $E = \sum_{ij} a_{ij}/2$ (the number of undirected edges), while eigenvalue $0$ is stated to have multiplicity $n^2 - 2E$.
   - *Discrepancy & repair*: Because $\mathbf{A}$ is symmetric with $a_{ij} = a_{ji}$ and $a_{ii} = 0$, the unrolled $n^2 \times n^2$ diagonal matrix $\mathbf{A}'$ contains $2E$ ones (one for each ordered pair $(i,j)$ with $a_{ij} = 1$) and $n^2 - 2E$ zeros. Hence the multiplicity of $A^* \partial_w k(w_1^*)$ (respectively $-b w^*$) in $\mathbf{M}$ is $2E$, so $2E + (n^2 - 2E) = n^2$; with multiplicity $E$ instead, the eigenvalue multiplicities in $\mathbf{A}'$ sum to $E + (n^2 - 2E) = n^2 - E \neq n^2$ whenever $E \ge 1$.
   - *Formalization*: [`erratum_edge_multiplicity_counterexample`](Papers/arxiv_2509_10124/ErrataCounterexamples.lean) (exhibiting $K_4$ with $n = 4$, $E = 6$, $2E = 12$, $n^2 = 16$, and $E + (n^2 - 2E) = 10 \neq 16$) and [`erratum_edge_multiplicity_repair`](Papers/arxiv_2509_10124/ErrataCounterexamples.lean), together with [`charpoly_adjDiagBlock`](Papers/arxiv_2509_10124/SpectralReduction.lean) and [`charpoly_linearizedBlockLowerMatrix`](Papers/arxiv_2509_10124/SpectralReduction.lean).

2. **Missing adjacency factor $a_{ij}$ in Appendix C weight equation** — `MainDocument.tex:467` vs `MainDocument.tex:545, 558` (Appendix C):
   - *Source text*: Equation `(S-1)` writes $\frac{dw_{ij}}{dt} = w_{ij}[a h(u_i - u_j, v_i - v_j) - b(w_{ij} + 1)]$ without the factor $a_{ij}$ that appears in Eq. (7), whereas the equilibrium $w_{ij}^* = a_{ij}(\frac{a}{b} h(0,0) - 1)$ (Eq. (S-5)), the linearized equation Eq. (S-8) (`a_{ij} w^* a [...] - b a_{ij} w^* \delta w_{ij}`), and the matrix `-b w^* \mathbf{A}'` in Eq. (S-9) vanish at non-edges $a_{ij} = 0$.
   - *Discrepancy & repair*: At any non-edge $(i, j)$ with $a_{ij} = 0$ and $w_{ij}^* = 0$, under the standing assumption $a h(0,0) > b > 0$ (Eq. (S-3)), the derivative of the un-gated right-hand side with respect to $w_{ij}$ at $w_{ij} = 0$ is $a h(0,0) - b > 0$, rather than $-b a_{ij} w^* = 0$. Restoring the edge indicator $a_{ij}$ (or restricting weights to active edges $a_{ij} = 1$) reconciles `(S-1)` with Eqs. (S-5), (S-8), and (S-9).
   - *Formalization*: [`erratum_fhn_nonedge_linearization_counterexample`](Papers/arxiv_2509_10124/ErrataCounterexamples.lean), [`erratum_fhn_edge_gated_linearization_repair`](Papers/arxiv_2509_10124/ErrataCounterexamples.lean), and [`hasFDerivAt_fhnAdaptiveSystem`](Papers/arxiv_2509_10124/FitzHughNagumo.lean).

3. **Component count in the 20-node ring fragmentation example** — `MainDocument.tex:351` vs `MainDocument.tex:356` (Section 3, Fig. 7):
   - *Source text*: Line 351 states that the 20-node ring breaks into "$10$ smaller subnetworks composed by $2$ or $3$ nodes", whereas the Fig. 7 caption on line 356 states "$8$ subnetworks of sizes $2$ and $3$".
   - *Discrepancy & repair*: Ten components of size $2$ or $3$ summing to $20$ force every component to have size $2$ (zero components of size $3$), whereas eight components allow four of size $2$ and four of size $3$ ($4 \cdot 2 + 4 \cdot 3 = 20$), consistent with the Fig. 7 caption.
   - *Formalization*: [`erratum_twenty_node_ten_components_counterexample`](Papers/arxiv_2509_10124/ErrataCounterexamples.lean).
