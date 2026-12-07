# A Direct Approach for Detection of Bottom Topography in Shallow Water

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, equations, propositions, theorems,
corollaries, remarks, and proofs of `arXiv:2510.03505v1` inside `namespace Papers.arxiv_2510_03505`,
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Lamsahel Noureddine and Carole Rosier, *"A Direct Approach for Detection of Bottom
Topography in Shallow Water"*, `arXiv:2510.03505v1` (*Studies in Applied Mathematics* 157, no. 2
(2026): e70290, DOI `10.1111/sapm.70290`).

All line references below refer to `Inverse_p_SW.tex` in
`arXiv:2510.03505v1`.

---

### 1. Indexing of the Positive Bed-Slope Decomposition in Theorem 3.1 and Corollary 3.1

- **Compiled location**: Section 3.1, Theorem 3.1 (Equation (12), lines 287–296) and Corollary 3.1
  (Equation (24), lines 411–420) of `arXiv:2510.03505v1`.
- **Statement in `arXiv:2510.03505v1`**: In Equations (12) and (24), the positive bed-variation term
  $\int_{\{x \in I : b'(x) > 0\}} b'(x)\,\mathrm{d}x$ (derived in Equation (20),
  lines 360–365, and rewritten at line 379 using openness of $\{x \in I : b'(x) > 0\}$) is written
  as $\sum_{i \ge 1} (b(\gamma_{i+1}) - b(\gamma_i))$ over a single sequence $(\gamma_i)_{i \ge 1}$
  such that $b'(\gamma_i) = 0$ and $\bigcup_{i \ge 1} (\gamma_i, \gamma_{i+1}) = \{x \in I : b'(x) > 0\}$.
- **Mathematical analysis**:
  1. For a smooth tilted bed $b(x) = x$ on $I = (0, 1)$, $\{x \in I : b'(x) > 0\} = (0, 1)$ while
     $b'(x) = 1 \neq 0$ everywhere on $\mathbb{R}$ (including at the channel endpoints $a_1 = 0$
     and $a_2 = 1$), so no sequence $(\gamma_i)$ satisfies $b'(\gamma_i) = 0$ (`Papers.arxiv_2510_03505.impossibility_critical_partition_tilted_bed` in `Nondegeneracy.lean`).
  2. Even when $\{x \in I : b'(x) > 0\}$ has interior critical endpoints, indexing consecutive pairs
     $(\gamma_i, \gamma_{i+1})$ from a single unconstrained sequence allows backward empty intervals
     $(\gamma_i, \gamma_{i+1}) = \emptyset$ ($\gamma_{i+1} \le \gamma_i$) whose telescoping terms
     cancel the positive bed variation. On $I = (0, 4)$, $t_f = 10$, $g = 1$, the $C^1$ steady
     strongly subcritical Saint-Venant flow with constant discharge $q \equiv 1/2$, depth
     $h_0(x) = 4 - 3\psi(x) \in [1, 4]$ ($\varepsilon = 1$), velocity $u_0 = (1/2)/h_0$, free
     surface $\zeta_0 = 5 - 1/(8 h_0^2)$, and bed $b = \zeta_0 - h_0$ satisfies
     $\{x \in (0, 4) : b'(x) > 0\} = (1, 3)$ with $b'(1) = b'(3) = 0$; the sequence
     $\gamma = (1, 3, 1, 1, \dots)$ satisfies $\gamma_i \in (0, 4)$, $b'(\gamma_i) = 0$,
     $\bigcup_{i \ge 1} (\gamma_i, \gamma_{i+1}) = \{x \in (0, 4) : b'(x) > 0\}$, and
     $\sum_{i \ge 1} (b(\gamma_{i+1}) - b(\gamma_i)) = 0$, so Equation (12) holds
     with $\rho = 2$, yet $q(9, 2) = 1/2 < 1 = \varepsilon \rho / 2$
     (`Papers.arxiv_2510_03505.counterexample_subcritical_unconstrained_consecutive_gamma` in
     `Nondegeneracy.lean`).
- **Resolution in formalization**: Every open subset of $I = (a_1, a_2)$ decomposes canonically into
  a countable pairwise-disjoint family of open intervals $\{(\alpha_i, \beta_i)\}_{i}$ with
  $a_1 \le \alpha_i \le \beta_i \le a_2$, $b'(\alpha_i) = 0$ whenever $\alpha_i \in I$,
  $b'(\beta_i) = 0$ whenever $\beta_i \in I$, and
  $\sum_i (b(\beta_i) - b(\alpha_i)) = \int_{\{x \in I : b'(x) > 0\}} b'(x)\,\mathrm{d}x$
  (`Papers.arxiv_2510_03505.exists_openInterval_decomposition_posSlopeSet` and
  `Papers.arxiv_2510_03505.posBottomVariation_eq_tsum_of_openInterval_partition` in
  `BedVariation.lean`). Theorem 3.1, Remark 3.2, and Corollary 3.1 are proved in full for every
  such pairwise-disjoint open-interval partition $(\alpha_i, \beta_i)$ in `Nondegeneracy.lean`.

---

### 2. Spatially Flat Free Surfaces ($\partial_x \zeta = 0$) in Proposition 3.1

- **Compiled location**: Section 3.2, Proposition 3.1 (Equations (30) and (32), lines 468–491) of
  `arXiv:2510.03505v1`.
- **Statement in `arXiv:2510.03505v1`**: For arbitrary $\zeta, \widetilde{\zeta} \in W^{1,\infty}(I)$
  and admissible inverse solutions with $h, \widetilde{h} \ge \varepsilon > 0$ and
  $q, \widetilde{q} \ge \beta > 0$, Proposition 3.1 states that the constants $C_1, C_2, C_3, C_4$
  defined in Equation (32) satisfy $C_1, C_2, C_3, C_4 > 0$ and writes the amplification
  factor (30) as $C_{1,2} = \frac{1}{C_1}(e^{C_2(a_2 - a_1)} - 1)$.
- **Mathematical analysis**: When the exact free surface $\zeta$ is spatially constant on $I$
  ($\partial_x \zeta = 0$ almost everywhere on $I$, as occurs for uniform steady channel flow over
  horizontal beds), Equation (32) gives $C_1 = g \|\partial_x \zeta\|_{L^\infty(I)} = 0$
  and $C_2 = \frac{g}{\beta^2} \|\partial_x \zeta\|_{L^\infty(I)} \|h \widetilde{h}\|_{L^\infty(I)} = 0$
  (and similarly $C_3 = 0$ whenever $\partial_x \widetilde{\zeta} = 0$ almost everywhere on $I$).
  Thus strict positivity $C_1, C_2, C_3 > 0$ does not hold on constant free surfaces, and the
  denominator $C_1$ in Equation (30) vanishes even when $\|b - \widetilde{b}\|_{L^1(I)} > 0$ for
  distinct constant beds $b \equiv 0$, $\widetilde{b} \equiv 1$ with $\zeta = \widetilde{\zeta} \equiv 2$
  and $q = \widetilde{q} \equiv 1$
  (`Papers.arxiv_2510_03505.counterexample_stability_constants_pos_flat_surface` in
  `LipschitzStability.lean`).
- **Resolution in formalization**: Extending $C_{1,2}$ continuously across $C_1 = 0$ by its limit
  $\lim_{C_1 \to 0^+} \frac{e^{C_2(a_2 - a_1)} - 1}{C_1} = \frac{\|h \widetilde{h}\|_{L^\infty(I)}}{\beta^2}(a_2 - a_1)$
  (`Papers.arxiv_2510_03505.stabilityAmplification` in `Stability.lean`) yields unconditional
  Lipschitz $L^1$ stability for all $\zeta, \widetilde{\zeta} \in W^{1,\infty}(I)$ with
  $C_1, C_2, C_3 \ge 0$ and $C_4 > 0$
  (`Papers.arxiv_2510_03505.proposition_stability_unconditional`), while under non-flat exact
  free surface $\|\partial_x \zeta\|_{L^\infty(I)} > 0$ the paper's exact quotient
  $C_{1,2} = \frac{1}{C_1}(e^{C_2(a_2 - a_1)} - 1)$ holds with $C_1, C_2, C_4 > 0$ and
  $C_3 > 0 \iff \|\partial_x \widetilde{\zeta}\|_{L^\infty(I)} > 0$
  (`Papers.arxiv_2510_03505.proposition_stability` in `LipschitzStability.lean`).

---

### 3. Explicit Regularity, Supremum Boundedness, and Admissible Perturbation Bounds

- **Compiled location**: Section 2.2 (line 161), Section 3.1 (Theorem 3.1, lines 287–296;
  Remark 3.1, lines 386–389; Remark 3.2, lines 391–393; Corollary 3.1, Equation (24),
  lines 411–420), Section 3.2 (Proposition 3.1, lines 467–492), and Appendix A
  (lines 972–1046) of `arXiv:2510.03505v1`.
- **Clarifications in formalization**:
  1. *Regularity and boundary continuity*: The paper assumes sufficient smoothness throughout
     (line 161, and $\mathbb{W}^m(t_f)$ with $m \ge 2$ in Remark 3.1, line 388) and evaluates
     traces at $x = a_1, a_2$ as well as bed-slope integrals over $I = (a_1, a_2)$.
     `Nondegeneracy.lean` makes these explicit as $u, h \in C^1$ on the interior
     $(0, t_f) \times (a_1, a_2)$ (or $(t_s, t_f) \times (a_1, a_2)$) and continuous up to
     $[a_1, a_2]$, $b \in C^1([a_1, a_2])$, and $q$ continuous on $(0, t_f) \times [a_1, a_2]$
     (`subcritical_discharge_lower_bound`, `exists_open_time_neighborhood_positive_discharge`,
     `transcritical_discharge_lower_bound`, and their shifted counterparts).
  2. *Supremum over an open space-time domain in Corollary 3.1*: In Equation (24) (line 414),
     $\max_{(0, t_f) \times I} h$ over the open rectangle $(0, t_f) \times I$ need not be attained
     and may be unbounded. Because `sSup` on `ℝ` returns `0` for unbounded sets,
     `transcritical_discharge_lower_bound` and `transcritical_discharge_lower_bound_shifted`
     replace $\max$ by `sSup` guarded by an explicit `BddAbove` hypothesis on $h$ over
     $(0, t_f) \times (a_1, a_2)$ (respectively $(t_s, t_f) \times (a_1, a_2)$).
  3. *Admissible perturbed discharge lower bound in Proposition 3.1*: Proposition 3.1 (line 468)
     invokes assumption (5) ($q \ge \beta > 0$), while the proof in Appendix A (lines 993 and
     1038–1043) also applies $1 / \widetilde{q}^2 \le 1 / \beta^2$ to the perturbed measurement.
     Both `β ≤ channelRep hab q x` and `β ≤ channelRep hab qTilde x` on $(a_1, a_2)$ are made
     explicit in `proposition_stability_unconditional` and `proposition_stability`
     (`LipschitzStability.lean`).

## Source & Attribution

- **Title**: *A Direct Approach for Detection of Bottom Topography in Shallow Water*
- **Author(s)**: Lamsahel Noureddine, Carole Rosier
- **Copyright**: Copyright © 2025 Lamsahel Noureddine, Carole Rosier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.03505 (`arXiv:2510.03505v1`); DOI: https://doi.org/10.1111/sapm.70290; *Studies in Applied Mathematics* 157, no. 2 (2026): e70290
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiomatic foundation**: Proved unconditionally under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero external `megatheorem`s and zero open-conjecture
  hypotheses.
- **Canonical shared carriers**:
  - One-dimensional Sobolev spaces $W^{1,1}(I)$ and $W^{1,\infty}(I)$ on an open channel segment
    $I = (a_1, a_2)$ are modeled by `TauCeti.W1p volume (channelOpens a₁ a₂) 1` and
    `TauCeti.W1p volume (channelOpens a₁ a₂) ⊤`, with boundary traces and continuous representatives
    from `TauCeti.Analysis.Sobolev.W1p.Interval.Representative` and $L^1(I)$ / $L^\infty(I)$ norms
    from `MeasureTheory.lpNorm`.
  - Characteristic trajectories, countable open-interval decompositions of open sets in $\mathbb{R}$,
    and Volterra–Grönwall estimates build on `ODE.exists_globalForwardODESol_or_compact_exit`,
    `Real.isOpen_eq_sUnion_countable_openIntervals`, and
    `MeasureTheory.ae_le_mul_exp_of_ae_le_add_setIntegral`.
- **Numerical discretizations and benchmark experiments (Section 4)**:
  - The continuous conservative balance-law formulation (33) in Section 4.1 and the Froude
    supercriticality criterion (53)–(54) in Section 4.3 are formalized
    in `GoverningEquations.lean` and `InverseModel.lean`.
  - The semi-discrete central-upwind finite-volume formulas (34)–(43), the
    finite-difference / Heun discretization steps (44)–(48), and the
    empirical relative-error tables and plots in Section 4 (*Tests 1–5*) are numerical simulations
    without mathematical convergence theorems in the source paper and are outside theorem scope.

## Module Architecture

| Module | Source Sections | Key Formalized Content |
|:--- |:--- |:--- |
| `GoverningEquations.lean` | §1.1, §2.1, §2.2, §4.1 | Single-instant surface data (1); velocity-elevation (2), discharge-depth (3), conservative flux-source (33), and spatially integrated (4) Saint-Venant systems and their equivalences |
| `InverseModel.lean` | §2.2, §4.3 | Discharge nondegeneracy (5); single-instant inverse system (6) and bathymetry formula (7); ODE uniqueness of $(\phi, b)$; Froude number (53) and supercritical nondegeneracy (8); closed-form steady reconstruction (9) and two-point discharge formula (10) |
| `Characteristics.lean` | §3.1 | Characteristic speeds $\lambda_1, \lambda_2$, Riemann invariants $R_1, R_2$, balance-law system (14), and backward boundary-hitting characteristics (15)–(18) on shifted intervals $(t_s, t_f)$ |
| `BedVariation.lean` | §3.1 | Jacobian change-of-variables bounds on characteristic bed-slope integrals (20)–(22) and countable pairwise-disjoint open-interval decomposition of $\{x \in I \mid b'(x) > 0\}$ |
| `Nondegeneracy.lean` | §3.1 | Remark 3.2, Theorem 3.1, Remark 3.1, shifted and standard Corollary 3.1, and counterexamples for unconstrained consecutive critical-point indexing |
| `Stability.lean` | §3.2 | Sobolev measurement tuple `stabilityMeasurement` (26), weak inverse systems (27)–(28), classical-to-Sobolev bridge, `TauCeti.W1p.value` / `channelRep` norm bridges, and constants $C_1, C_2, C_3, C_4, C_{1,2}, E$ (30)–(32) |
| `AppendixEstimates.lean` | Appendix A | Pointwise a.e. ODE gradient bound (57), integrated gradient bound (58), upstream trace perturbation bound, Volterra inequality, Grönwall $L^1$ estimate (59), and depth perturbation identity |
| `LipschitzStability.lean` | §3.2, Appendix A | Bathymetry $L^1$ reduction (60), unconditional and non-flat-surface Proposition 3.1 (Equation (29)), Remark 3.7 exponential roughness growth, and flat-surface witness for $C_1 = C_2 = C_3 = 0$ |
| `Examples.lean` | §2–§3, §4.3 | Smooth ($C^\infty$) non-flat steady subcritical and supercritical Bernoulli bump flows jointly instantiating all forward/inverse models, Theorem 3.1, Remarks 3.1–3.2, Corollary 3.1, and Proposition 3.1 |

See `## Formalization Notes` for mathematical clarifications on the compiled source `arXiv:2510.03505v1`.
