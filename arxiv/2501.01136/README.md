# Symmetries-enhanced Multi-Agent Reinforcement Learning (`arXiv:2501.01136v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nikolaos Bousias, Stefanos Pertigkiozoglou, Kostas Daniilidis, and
George Pappas, *Symmetries-enhanced Multi-Agent Reinforcement Learning* (`arXiv:2501.01136v2`),
covering all sound definitions, lemmas, propositions, theorems, and corollaries under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with a standard-Lean-axioms
refutation and sharp repairs of the literal second assertion of Proposition 1 (Section 4).

## Source & Attribution

- **Title**: *Symmetries-enhanced Multi-Agent Reinforcement Learning*
- **Author(s)**: Nikolaos Bousias, Stefanos Pertigkiozoglou, Kostas Daniilidis, George Pappas
- **Copyright**: Copyright © 2025 Nikolaos Bousias, Stefanos Pertigkiozoglou, Kostas Daniilidis, George Pappas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01136 (`arXiv:2501.01136v2`); arXiv cs.RO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every mathematical definition, lemma, proposition, theorem, and corollary in the compiled LaTeX
sources of `arXiv:2501.01136v2` is formalized, with the following mathematical notes and
clarifications:

1. **Proposition 1, Part 2 (Section 4, `files/DynamicalSystemSymmetries.tex:60-62`, Appendix I,
   `files/Appendix.tex:55-76`, `arXiv:2501.01136v2`):** In `files/Appendix.tex:65-73`, the proof
   pulls the symmetry-breaking retraction $h_{\mathcal{U}}$ past $\psi_{g^{-1}}$ and substitutes
   $h_{\mathcal{U}}(\psi_{g^{-1}}(u))$ into $F(x, \cdot)$, which relies on $G$-equivariance of
   $h_{\mathcal{U}}$. Part 1 (equivalence of the original multi-robot optimal control problem in
   Section 3 and the constrained lifted problem in Section 4) holds in full generality
   (`Papers.arxiv_2501_01136.proposition_equivariant_problem_equivalence`). The literal second
   assertion—claiming that whenever $\mathcal{L}$ is $G$-invariant there exists an optimal lifted
   policy $\hat{\pi}^* : \mathcal{X}^N \to \hat{\mathcal{U}}$ for the constrained lifted problem
   (Section 4) that is $G$-equivariant—is negated under standard Lean axioms in
   `Papers.arxiv_2501_01136.not_exists_equivariant_lifted_optimal_policy_exp2` (with
   standing-hypothesis non-vacuity
   `Papers.arxiv_2501_01136.non_vacuity_artificial_equivariance_exp2`), failing on the $N = 2$
   system over $M = U = \mathbb{R}$ with $G = (\mathbb{R}, +)$ (`Multiplicative ℝ`), linear
   dynamics $f(x, u) = u e^x$, and $G$-invariant cost
   $L(x, u) = ((x_0 - x_1)^2 + 1)((u_0 + 1)^2 + (u_1 + 1)^2)$ for every linear left-inverse
   retraction $h_{\mathcal{U}}$. Sharp repaired versions are proved in
   `Papers.arxiv_2501_01136.proposition_equivariant_problem_unconstrained_hjb` (witnessed by the
   non-vacuous $N = 2$ quadratic-control example
   `Papers.arxiv_2501_01136.non_vacuity_unconstrained_hjb_exp2`) and
   `Papers.arxiv_2501_01136.proposition_equivariant_problem_equivariant_retraction` (witnessed by
   `Papers.arxiv_2501_01136.non_vacuity_equivariant_retraction_exp2`). No downstream theoretical
   claims depend on the literal second assertion of Proposition 1: all subsequent results in
   Section 5 (Main-body Lemma 2 on group canonicalization and Graphormer equivariance), Section 6
   (readout equivariance and $SE(3)$ proximity invariance), and Appendix IV are mathematically
   independent of Proposition 1, Part 2 and are formalized in full.
2. **Preliminaries typos (`files/Preliminaries.tex:4, 17`, `arXiv:2501.01136v2`):** Line 4 writes
   the identity axiom as $e \cdot g = g \cdot e = e$ instead of $e \cdot g = g \cdot e = g$, and
   line 17 writes the codomain action signature $\psi_g : X \to X$ before evaluating $\psi_g[f(x)]$
   on $f : X \to Y$ in line 19. Standard `Group` and codomain-action signatures are used throughout
   `Defs.lean`.
3. **HJB time derivative and minimizer selection (`files/DynamicalSystemSymmetries.tex:20-21`,
   `files/Appendix.tex:8, 11, 16, 18-31`, `arXiv:2501.01136v2`):**
   - `files/Appendix.tex:8, 11, 16` writes $-V_\pi(t, x(t))$ and $-V^*(t, x(t))$ on the left-hand
     side of the HJB equation, omitting $\partial_t$ from $\nabla_t V_\pi(t, x(t))\,dt$ on line 10.
     The exact time-derivative equation $-\partial_t V = H$ is proved in
     `hjb_equation_along_trajectory`, while the literal $-V$ identity is refuted on $\mathbb{R}$ in
     `not_eq_neg_val_of_hjb_unit_cost`.
   - Equivariance of the HJB $\arg\min$ selector (Main-body Theorem 1, Section 3) requires either
     uniqueness of the minimizer (`theorem_equivariant_optimal_control_hjb`,
     `isEquivariant_of_unique_optimalControlPolicy`) or a free group action on the state manifold
     (`exists_equivariant_hjb_selector_of_isFreeAction`), failing even on a smooth transitive
     homogeneous manifold (`EuclideanIsom1D`, the 1D Euclidean isometry Lie group
     $O(1) \ltimes \mathbb{R} \simeq \mathbb{Z}^\times \ltimes \mathbb{R}$ acting smoothly,
     transitively, and non-freely on $M = \mathbb{R}$, with `V = 0` proved equal to the true
     `optimalValue`) when neither uniqueness nor freeness holds
     (`non_unique_non_free_equivariant_hjb_counterexample`).
4. **Complete Reducibility, Schur's Lemma, and Maschke's Theorem
   (`files/Appendix.tex:196, 200-211, 222-224`, `arXiv:2501.01136v2`):**
   - `files/Appendix.tex:196` states that if a representation $W$ is reducible (admitting a nonzero
     proper subrepresentation), then there exists an invertible similarity matrix $Q$
     block-diagonalizing $\rho(g) = Q^{-1} [\bigoplus_i \rho_i(g)] Q$ for all $g \in G$. In general,
     block-diagonalization requires *complete reducibility* (a direct-sum decomposition into
     subrepresentations), formalized in `completelyReducible_exists_blockDiag_similarity_matrix`;
     mere reducibility does not suffice, as witnessed by the reducible but not completely reducible
     counterexample `reducible_not_completelyReducible_counterexample` in `GroupRepSchur.lean`.
   - Scalar uniqueness $f_1 = k f_2$ in Schur's Lemma (Appendix IV Lemma 1,
     `files/Appendix.tex:201`) requires an algebraically closed field and finite dimensionality
     (`schur_equiv_eq_unit_smul`, `schur_intertwiningMap_eq_smul_id_complex`), failing over
     $\mathbb{R}$ (`schur_scalar_uniqueness_counterexample_real`). Consequence 1
     (`files/Appendix.tex:208`) refers to non-isomorphic representations rather than non-isomorphic
     underlying vector spaces and intends "nontrivial intertwiners"
     (`schur_isomorphic_spaces_nonisomorphic_reps_counterexample`).
   - Maschke's dimension-square formula $|G| = \sum_i \dim(V_i)^2$ (Appendix IV Theorem 2,
     `files/Appendix.tex:223`) holds when summing over distinct isomorphism classes of simple
     $\mathbb{C}[G]$-modules (`maschke_sum_finrank_sq_simpleFDRepClasses`), not over arbitrary
     representations or repeated summands in $\mathbb{C}[S_3]$
     (`maschke_sum_dim_sq_counterexample_perm3`).
5. **Characters, Induced Representations, and Peter-Weyl (`files/Appendix.tex:245-264`,
   `arXiv:2501.01136v2`):**
   - `files/Appendix.tex:253` writes "$H$-invariant map" for the canonical map
     $p : W \to \mathrm{Ind}_H^G(W)$ and test maps $\phi : W \to V$; standard $H$-equivariant
     linear intertwiners $W \to \mathrm{Res}_H^G(V)$ are used (`IsInducedFDRep`,
     `isInducedFDRep_indFDRep`).
   - Part 2 of the Peter-Weyl Theorem (Appendix IV Theorem 3, `files/Appendix.tex:261`) writes a
     finite multiplicity index $M_\rho = \bigoplus_{i=1}^n H_\rho$ for general complex Hilbert space
     representations; for infinite-dimensional Hilbert representations the multiplicity index set
     may be infinite (`peterWeyl_part2_isotypic_irreducible_hilbertSum`), reducing to finite
     $n = \dim M_\rho / d_\rho$ when $M_\rho$ is finite-dimensional
     (`peterWeyl_part2_isotypic_finiteDimensional`).
6. **Empirical & Architecture Scope (`files/Experiments.tex`, `files/Appendix.tex:113-155`,
   `Picture1.pdf` / `Picture1.png`):** The empirical simulation results on Crazyflie 2.0 quadrotor
   swarms (Tables 1–2, APPO hyperparameters, and scenarios in `files/Experiments.tex`) are
   experimental evaluations rather than mathematical theorems; the mathematical components in
   Section 6—canonicalized mean neighbor aggregation (`graphormerMeanNeighborFeature`),
   compositional policy readout (`graphormerPolicyReadout`) matching the architecture schematic
   (`Picture1.png`), and $SE(3)$-invariance of Euclidean proximity neighborhoods
   (`proximityNeighbors_rigidMotion`)—are formalized in `EquivariantGraphormer.lean`.
7. **Theorem & Lemma Numbering Disambiguation (`main.tex` vs. `files/Appendix.tex`):** Because
   `main.tex` defines custom environments `lemma_` and `theorem_` for the main body while
   `files/Appendix.tex` uses the document class's `lemma` and `theorem` environments, the compiled
   paper reuses the numbers Lemma 1–2 and Theorem 1–2 in Appendix IV:
   - **Main-body Lemma 1** (`lemma_`, Section 4, `PushforwardExtension.lean`): pushforward linear
     automorphism on smooth vector fields (`lemma_push_forward`).
   - **Appendix IV Lemma 1** (`lemma`, `files/Appendix.tex`, `GroupRepSchur.lean`): Schur's Lemma
     (`schur_bijective_or_eq_zero`, `schur_equiv_or_eq_zero`, `schur_equiv_eq_unit_smul`).
   - **Main-body Lemma 2** (`lemma_`, Section 5, `EquivariantGraphormer.lean`): group
     canonicalization of equivariant maps on $G \times X$ (`isEquivariant_prod_iff_canonicalize`,
     `canonicalizeEquiv`).
   - **Appendix IV Lemma 2** (`lemma`, `files/Appendix.tex`, `GroupRepMaschke.lean`): Maschke's
     complement lemma (`maschke_exists_compl_subrepresentation`).
   - **Main-body Theorem 1** (`theorem_`, Section 3, `EquivariantControl.lean`): equivariance of
     optimal policies for $G$-equivariant multi-agent control problems
     (`theorem_equivariant_optimal_control_hjb`, `isEquivariant_of_unique_optimalControlPolicy`,
     `exists_equivariant_hjb_selector_of_isFreeAction`).
   - **Appendix IV Theorem 1** (`theorem`, `files/Appendix.tex`, `GroupRepSchur.lean`):
     Krull-Schmidt uniqueness of irreducible decompositions (`krull_schmidt_subrepresentations`).
   - **Main-body Theorem 2** (`theorem_`, Section 4, `PushforwardExtension.lean`): equivariant
     extended dynamics via input-space lifting (`theorem_equivariant_input_extension`).
   - **Appendix IV Theorem 2** (`theorem`, `files/Appendix.tex`, `GroupRepMaschke.lean`): Maschke's
     Theorem (`maschke_fdRep_biproduct_simples`, `maschke_sum_finrank_sq_simpleFDRepClasses`,
     `maschke_unitary_orthogonal_irreducible_decomposition`).

## Modules & Source Mapping

### Reusable PaperLib Module

* `PaperLib/Geometry/Manifold/VectorFieldPushforward.lean` — covariant pushforward
  $\varphi_* V$ of tangent vector fields and smooth sections along diffeomorphisms, functoriality,
  smoothness preservation, induced linear group representation `Manifold.vectorFieldPushforwardRep`,
  and integral-curve equivariance.

### Paper Modules (`Papers.arxiv_2501_01136`)

* `Papers/arxiv_2501_01136.lean` — root umbrella importing all 13 paper modules.
* `Papers/arxiv_2501_01136/Defs.lean` — Section 2 (`files/Preliminaries.tex`) and Section 3
  definitions (`files/DynamicalSystemSymmetries.tex:1-27`): group actions, orbits, equivariance,
  invariance, free/transitive/torsor Lie group actions (`IsHomogeneousManifold`, `IsLieGroupTorsor`
  with smooth orbit diffeomorphisms `IsLieGroupTorsor.orbitDiffeomorph`, `Heisenberg3` and
  `AdditiveVec3` on $\mathbb{R}^3$, and the 1D Euclidean isometry Lie group `EuclideanIsom1D`),
  smooth control systems, proximity graphs, distributed policies, the multi-robot optimal control
  problem (Section 3), and the definition of a $G$-equivariant optimal control problem (Section 3,
  with `[ContMDiffConstSMul]` smoothness guard on `IsEquivariantDynamics`).
* `Papers/arxiv_2501_01136/GroupRepSchur.lean` — Appendix IV (`files/Appendix.tex:161-215`):
  representations, intertwiners, subrepresentations, irreducibility, complete reducibility and
  block-diagonal similarity matrices (`completelyReducible_exists_blockDiag_similarity_matrix`,
  `reducible_not_completelyReducible_counterexample`), Schur's Lemma (Appendix IV Lemma 1, plus real
  and complex counterexamples), and Krull-Schmidt uniqueness (Appendix IV Theorem 1).
* `Papers/arxiv_2501_01136/GroupRepMaschke.lean` — Appendix IV (`files/Appendix.tex:175-182, 218-224`):
  unitary representations, Maschke's complement lemma (Appendix IV Lemma 2) and Maschke's theorem
  (Appendix IV Theorem 2), Burnside's dimension-square identity, orthogonal irreducible
  decomposition, and the $S_3$ counterexample.
* `Papers/arxiv_2501_01136/GroupRepresentation.lean` — Appendix IV (`files/Appendix.tex:227-243`):
  tensor product representations (Appendix IV Lemma 3), Hom-tensor duality, faithful
  representations, and the Burnside-Brauer tensor-power theorem (Appendix IV Lemma 4).
* `Papers/arxiv_2501_01136/Characters.lean` — Appendix IV (`files/Appendix.tex:245-251`):
  product/direct-sum characters, $L^2$ character inner product, character determination (plus the
  non-semisimple $\mathbb{Z}$ counterexample), orthogonality, and irreducibility criterion.
* `Papers/arxiv_2501_01136/InducedRep.lean` — Appendix IV (`files/Appendix.tex:253`):
  subgroup restriction $\mathrm{Res}_H^G$ and induced representation $\mathrm{Ind}_H^G$ universal
  property and uniqueness.
* `Papers/arxiv_2501_01136/PeterWeylIsotypic.lean` — Appendix IV (`files/Appendix.tex:255-263`):
  matrix coefficients and the Peter-Weyl Theorem Parts 1 and 2 (Appendix IV Theorem 3: uniform
  density/approximation and Hilbert isotypic decomposition with finite-dimensional specialization).
* `Papers/arxiv_2501_01136/PeterWeyl.lean` — Appendix IV (`files/Appendix.tex:264-267`):
  the Peter-Weyl Theorem Part 3 (Appendix IV Theorem 3: $L^2(G)$ block decomposition, regular
  multiplicity $d_\rho$, and explicit orthonormal Hilbert basis).
* `Papers/arxiv_2501_01136/EquivariantControl.lean` — Section 3 and Appendix I
  (`files/DynamicalSystemSymmetries.tex:17-27`, `files/Appendix.tex:4-40`): value function
  invariance, Bellman split, HJB equation and Hamiltonian equivariance, unique and free-action
  equivariant optimal policies (Main-body Theorem 1), the smooth transitive non-free
  `EuclideanIsom1D` counterexample, distributed local-observation equivariance, and non-vacuity on
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers/arxiv_2501_01136/PushforwardExtension.lean` — Section 4 (`files/DynamicalSystemSymmetries.tex:32-47`,
  `files/Appendix.tex:45-53`): pushforward linear automorphism on $\mathfrak{X}(X)$ (Main-body
  Lemma 1), infinite dimensionality of $\mathfrak{X}(\mathbb{R})$ and $\hat{\mathcal{U}}$, and
  equivariant extended dynamics `F` (Main-body Theorem 2).
* `Papers/arxiv_2501_01136/LiftedEquivalence.lean` — Section 4 (`files/DynamicalSystemSymmetries.tex:48-67`,
  `files/Appendix.tex:54-64`): constrained trajectory identity (Remark 1), problem equivalence
  (Proposition 1, Part 1), refutation of literal Proposition 1, Part 2
  (`not_exists_equivariant_lifted_optimal_policy_exp2`), and non-vacuity witness
  `non_vacuity_artificial_equivariance_exp2`.
* `Papers/arxiv_2501_01136/ArtificialEquivariance.lean` — Section 4 (`files/DynamicalSystemSymmetries.tex:60-67`,
  `files/Appendix.tex:65-76`): sharp repairs of Proposition 1, Part 2
  (`proposition_equivariant_problem_unconstrained_hjb` with non-vacuity witness
  `non_vacuity_unconstrained_hjb_exp2`, and `proposition_equivariant_problem_equivariant_retraction`
  with non-vacuity witness `non_vacuity_equivariant_retraction_exp2`).
* `Papers/arxiv_2501_01136/EquivariantGraphormer.lean` — Section 5, Appendix I
  (`files/SE3_Transformer.tex:1-25`, `files/Appendix.tex:77-93`), and Section 6
  (`files/Experiments.tex:14-17`): group canonicalization (Main-body Lemma 2), local Graph
  Transformer attention, multi-layer $G \times \mathrm{Perm}(V)$-equivariance of `TensorialGraph`,
  compositional policy readout equivariance, and $SE(3)$ proximity-neighborhood invariance.
