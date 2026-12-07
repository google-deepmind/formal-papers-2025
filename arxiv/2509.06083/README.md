# Formalization of `arXiv:2509.06083v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the microscopic-to-macroscopic derivations, eigenstructure,
hyperbolicity, equilibria, and numerical scheme from:

> Matteo Piu, Giuseppe Visconti, Gabriella Puppo,
> *Second-order multilane traffic flow models: from the microscopic to the macroscopic scale*,
> `arXiv:2509.06083v2`, ESAIM: M2AN, 60(5) (2026) 2113-2145.

## Formalization Notes

Statement discrepancies and minor typographical notes observed while formalizing
`arXiv:2509.06083v2` (`v14_finale.tex`), together with compiling Lean 4 counterexamples in
[`ErrataCounterexamples.lean`](Papers/arxiv_2509_06083/ErrataCounterexamples.lean) under standard Lean axioms.

1. **Sign of $P(\rho)$ in single-lane conservative ARZ relaxation (Section 1, Eq. (6) vs.
   Section 3.2, Eq. (16) and Section 3.4, Conservative Form)**:
   Eq. (6) writes $\alpha \rho (V(\rho) - y / \rho - P(\rho))$ on the right-hand side of the
   momentum equation. Since $y = \rho (v + P(\rho))$, substituting $v = y / \rho - P(\rho)$ gives
   $V(\rho) - v = V(\rho) - y / \rho + P(\rho)$ (as written in Eq. (16) and in the conservative
   Model 2 system in Section 3.4).
   - Counterexample & identity: [`arz_cons_minus_pressure_counterexample`](Papers/arxiv_2509_06083/ErrataCounterexamples.lean)
     and [`macroGenMomentum_relaxation_eq`](Papers/arxiv_2509_06083/Derivations.lean).

2. **Tie-breaking formulas at interior lanes and cross-lane priority consistency
   (Section 3.3, Eq. (18) and Eq. (19))**:
   - In `arXiv:2509.06083v2` (`v14_finale.tex`), Eq. (18) already indexes the raw transition
     probability consistently as $\tilde\pi^{j \to j'}(\rho_{j'}, \rho_j)$ matching the prose
     (fixing an earlier `v1` index swap), and our `rawLaneChangeProb` uses the same source-to-target
     convention $\tilde\pi^{h \to k}$.
   - In the tie-breaking rules following Eq. (19), item 2 writes $\tilde\pi^{j \to j+1} = 0$
     instead of $\tilde\pi^{j+1 \to j} = 0$ when $\tilde\pi^{j-1 \to j} = \tilde\pi^{j+1 \to j}$,
     and item 3 writes $\tilde\pi^{j \to j+1} = 0$ / $\tilde\pi^{j \to j-1} = 0$ (suppressing
     outgoing probabilities) while stating in prose that outgoing transitions are prioritized over
     incoming ones. Following item 2 literally would leave both $\tilde\pi^{j-1 \to j}$ and
     $\tilde\pi^{j+1 \to j}$ positive and can yield $C_j > 1$. Our `laneEventProb` follows the
     prose priority hierarchy (outgoing left, outgoing right, incoming right, incoming left),
     preserving $C_j \in [0, 1]$ (`convectiveCoupling_laneEventProb_mem_Icc`).
   - Even with corrected local tie-breaking, for $J \ge 4$ independent per-lane selection can
     assign distinct values to a shared edge $(h \to k)$ viewed from lanes $h$ and $k$ and violate
     total mass conservation $\sum_j S_j = 0$; `syncLaneChangeProb` synchronizes adjacent-lane
     priorities so $\sum_j S_j = 0$ and $C_j \in [0, 1]$ hold simultaneously for arbitrary $J$.
   - Counterexamples: [`tie_breaking_incoming_rule_counterexample`](Papers/arxiv_2509_06083/ErrataCounterexamples.lean) and
     [`per_lane_priority_mismatch_fin_four`](Papers/arxiv_2509_06083/ErrataCounterexamples.lean).

3. **Real diagonalizability vs. weak hyperbolicity and $P'(r) > 0$ in Proposition 1
   (Section 3.4)**:
   Proposition 1 deduces hyperbolicity from real eigenvalues $\lambda_1, \lambda_2 \in \mathbb{R}$
   (weak hyperbolicity) and anisotropy $\lambda_1 \le \lambda_2 = v_j$ by claiming
   $P'(r) > 0$ for all $r \in [0, \rho^{\max}]$ and $C_j \in [0, 1]$. For $\gamma > 1$, the
   classical ARZ pressure satisfies $P'(0) = 0$ (while MARZ `marzPressureDeriv` is singular at
   $\rho = \rho^{\max}$), and when an adjacent lane is empty ($\rho_{j'} = 0$, giving $C_j = 1$)
   with $\rho_j > 0$, the two eigenvalues coalesce at $v_j$ while the $(0, 1)$ entry equals
   $\rho_j \ne 0$, yielding a non-diagonalizable $2 \times 2$ Jordan block. Real
   diagonalizability (`Matrix.IsDiagonalizable`) holds iff $\rho_j = 0$ or
   $(P'(\rho_j) \ne 0 \land C_j \ne 1)$, which is guaranteed in the positive safe-density regime
   $\rho_k \in (0, \rho^{\max}/2]$ under $g(\rho) = 1 - 2\rho/\rho^{\max}$ since $C_j < 1$.
   - Counterexample & sharp criterion:
     [`model1_jordan_defect_at_C_eq_one_counterexample`](Papers/arxiv_2509_06083/ErrataCounterexamples.lean) and
     [`isDiagonalizable_model1BlockMatrix_iff`](Papers/arxiv_2509_06083/Eigenstructure.lean).

4. **Sign in prose sketch of MARZ pressure (Section 1 vs. Section 3.1, Eq. (11))**:
   The prose sketch in Section 1 writes $(1/\rho + 1/\rho^{\max})^{-\gamma}$, whereas Eq. (11) in
   Section 3.1 gives the actual MARZ pressure $(1/\rho - 1/\rho^{\max})^{-\gamma}$ which diverges
   as $\rho \to (\rho^{\max})^-$.
   - Counterexample: [`marzPressure_plus_sign_counterexample`](Papers/arxiv_2509_06083/ErrataCounterexamples.lean).

5. **Minor typographical indices in Eq. (15) and the eigenvector block matrix $\Psi$
   (Sections 3.2 and 3.4)**:
   - In Section 3.2, Eq. (15) writes the pre-jump generalized momentum on the right-hand side as
     $y_j^{(p^{j'}_n)}(t^-)$ with a primed superscript $j'$, whereas the defining relation directly
     above it and the subsequent derivation use $y_j^{(p^j_n)}(t^-)$ for vehicle $p^j_n$ in lane
     $j$. Our `localGenMomentum_jump_eq_discreteMomentumJump` uses the same vehicle $p^j_n$ before
     and after the jump.
   - In Section 3.4 (Eigenstructure), the displayed $2J \times 2J$ block-diagonal eigenvector matrix
     $\Psi$ prints $\Psi_2$ in the generic $j$-th diagonal position instead of $\Psi_j$ (whereas
     $\Lambda$ prints $\Lambda_j$). Our `model1EigenvectorMatrix` and `model2EigenvectorMatrix`
     place the $j$-th block $\Psi_j$ on the diagonal for every lane $j$.

## Source & Attribution

- **Title**: *Second-order multilane traffic flow models: from the microscopic to the macroscopic scale*
- **Author(s)**: Matteo Piu, Giuseppe Visconti, Gabriella Puppo
- **Copyright**: Copyright © 2026 Matteo Piu, Giuseppe Visconti, Gabriella Puppo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.06083 (`arXiv:2509.06083v2`); DOI: https://doi.org/10.1051/m2an/2026055; ESAIM: M2AN, 60 5 (2026) 2113-2145
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2509_06083`, compile with zero `sorry`s, and
depend strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Formalized mathematical content covers every theoretical definition, derivation, proposition,
equilibrium analysis, numerical update equivalence, and fundamental-diagram theorem in Sections
1–4 of `arXiv:2509.06083v2` (`v14_finale.tex`):

- **Microscopic & macroscopic primitives** (`Defs.lean`): Hybrid multilane BFtL system (`bftlAccel`),
  microscopic incentive/safety rules, discrete local density (Definition 1), piecewise constant
  macroscopic reconstructions (Definition 2), ARZ ($K = 0$) and MARZ ($K = l + d_s$) pressure laws
  with exact derivatives, local and macroscopic generalized momentum (Definition 3), adjacent lanes
  $T_j$, convex vehicle insertion (V4), amplification $G(\rho_h, \rho_k)$ (Eq. (23)), and post-jump
  densities (Eq. (9)).
- **Lane-changing probabilities & coupling terms** (`LaneChanging.lean`): Macroscopic indicator
  $\mathbf{1}_{lc}$, raw transition probability $\tilde\pi^{h \to k}$ (Eq. (18)), mutual exclusion,
  prioritized tie-breaking $\pi^{h \to k}$ (`laneEventProb`, Eq. (19)), globally synchronized kernel
  `syncLaneChangeProb`, coupling terms $S_j, C_j, R_j, Q_j$, exact total mass conservation
  $\sum_j S_j = 0$, and bounds $C_j \in [0, 1]$ and $C_j < 1$.
- **Microscopic-to-macroscopic derivations** (`Derivations.lean`): Discrete acceleration jump under
  (V1)–(V4), kinematic chain rule along trajectories, pressure identifications, Bernoulli expectation
  and $o(\Delta t)$ right-derivative limits for both Model 1 and Model 2, conservative flux
  identities, and exact smooth positive-density equivalence between conservative $(\rho_j, y_j)$ and
  non-conservative $(\rho_j, v_j)$ forms of Model 2.
- **Eigenstructure & hyperbolicity** (`Eigenstructure.lean`): Quasi-linear $2 \times 2$ lane blocks
  and $2J \times 2J$ block-diagonal systems $\mathcal{A}(U), \mathcal{B}(U)$ (Eqs. (20)–(21)),
  spectral matrices $\Lambda, \Psi$ (Eq. (24)), Proposition 1 (real characteristic polynomial
  splitting and anisotropy $\lambda_1 \le v_j$), full real diagonalizability
  (`Matrix.IsDiagonalizable`) with the boundary Jordan defect at $C_j = 1$, strict hyperbolicity
  (`IsStrictlyHyperbolicAt`), Lax genuine nonlinearity of field 1, and linear degeneracy of field 2.
- **Relaxation limits, equilibria & numerical scheme** (`EquilibriaAndNumerics.lean`): Formal
  singular relaxation limits ($\alpha \to +\infty$) for Model 1 and Model 2, global equilibria
  (Definition 4), sufficient conditions (C1)–(C3) with two-lane witness and $\alpha = 0$ remark,
  unique Roe wave-strength projection and upwind splitting $A^+ + A^- = A \Delta U$, exact
  semi-implicit IMEX velocity updates, Greenshields diagram, and three-parameter strictly concave
  fundamental diagram with continuous velocity at $\rho = 0$.
- **Statement discrepancy counterexamples** (`ErrataCounterexamples.lean`): Executable
  counterexamples and repairs documented in `## Formalization Notes`.

Empirical simulation experiments (finite-volume PDE runs in Tests 1–5 and highway datasets) are
outside the scope of formal deductive proof and are not included; the exact algebraic equations,
IMEX update formulas, Roe splitting, and calibrated fundamental diagram functions underlying those
experiments are formalized.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2509_06083/Defs.lean) | BFtL acceleration, discrete/piecewise macroscopic variables, ARZ/MARZ pressures, generalized momentum, $T_j$, (V4) insertion |
| [LaneChanging.lean](Papers/arxiv_2509_06083/LaneChanging.lean) | Indicator $\mathbf{1}_{lc}$, raw & tie-broken probabilities, synchronized kernel, $S_j, C_j, R_j, Q_j$, $\sum_j S_j = 0$, $C_j \in [0, 1]$ |
| [Derivations.lean](Papers/arxiv_2509_06083/Derivations.lean) | Model 1 & 2 derivations, Bernoulli limits, conservative/non-conservative Model 2 equivalence |
| [Eigenstructure.lean](Papers/arxiv_2509_06083/Eigenstructure.lean) | $2J \times 2J$ blocks, $\Lambda, \Psi$, Proposition 1, diagonalizability, Jordan defect, strict hyperbolicity, Lax fields |
| [EquilibriaAndNumerics.lean](Papers/arxiv_2509_06083/EquilibriaAndNumerics.lean) | $\alpha \to +\infty$ limits, equilibria (C1)–(C3), Roe splitting, IMEX updates, Greenshields & 3-param diagrams |
| [ErrataCounterexamples.lean](Papers/arxiv_2509_06083/ErrataCounterexamples.lean) | Counterexamples for compiled statement discrepancies |
| [`Papers/arxiv_2509_06083.lean`](Papers/arxiv_2509_06083/) | Umbrella export module |
