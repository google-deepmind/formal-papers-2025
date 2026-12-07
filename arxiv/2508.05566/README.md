# On Fixed Point Theorems in Bipolar Metric Spaces Involving Polynomial-Type Contractions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2508.05566v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`bipolar-poly.tex` of Gopinath Janardhanan, Gunaseelan Mani,
Nancy Delaila John Kennedy, and Yaé Ulrich Gaba, *"On Fixed Point Theorems in Bipolar Metric Spaces
Involving Polynomial-Type Contractions"*, `arXiv:2508.05566v1` (2025-08-07). Each entry cites the
compiled source lines in `arXiv:2508.05566v1`, links a compiling Lean 4 counterexample on canonical
carriers satisfying the standing assumptions, and points to the amended statement proved in Lean 4.

---

### 1. Reversed Inequality in Corollary 3.4(iii) (`bipolar-poly.tex`, lines 420–434)

- **Source location (`arXiv:2508.05566v1`)**: Section 3, Corollary 3.4, item (iii) (lines 428–431;
  note definitions and theorems/propositions/corollaries use separate per-section counters, so this
  is the first corollary after Theorem 3.1, Theorem 3.2, and Proposition 3.3).
- **Observation**: Line 419 states that Corollary 3.4 follows from Theorem 3.1 and Proposition 3.3,
  both of which assume a uniform positive *lower* bound $q_\varrho(e, f) \ge \breve{Q}_\varrho > 0$
  for some $\varrho \in \{1, \dots, \sigma\}$. In line 430, the inequality direction is printed as
  $q_\varrho(e, f) \le \breve{Q}_\varrho$, which duplicates the upper bound in item (ii) and omits
  the positive lower bound. Without a positive lower bound, $q_\upsilon \equiv 0$ satisfies all
  printed conditions for every covariant self-map.
- **Lean counterexample**:
  `Papers.arxiv_2508_05566.errata_cor3_4_upper_bound_typo_counterexample` in
  `Papers/arxiv_2508_05566/PolynomialContraction.lean` (on $(\mathbb{R}, \mathbb{R}, \mathrm{dist})$
  with $F(x) = x + 1$, $\pi = 1/2$, $\sigma = 1$, $q_0 = q_1 \equiv 0$, $\breve{W}_1 = 1$,
  $\varrho = 1$, and $\breve{Q}_1 = 1$).
- **Formalized statement**:
  `Papers.arxiv_2508_05566.IsCovariantPolyContraction.exists_fixedPt_of_q_zero` in
  `Papers/arxiv_2508_05566/PolynomialContraction.lean` (restoring
  $q_\varrho(e, f) \ge \breve{Q}_\varrho$).

---

### 2. Three-Cycle Definition and Table Values in Example 3.6 (`bipolar-poly.tex`, lines 443–523)

- **Source location (`arXiv:2508.05566v1`)**: Section 3, Example 3.6 (lines 443–523, first example
  in Section 3, numbered 3.6 on the shared theorem counter).
- **Observation**: Lines 446–447 define $\breve{F}$ with $\breve{F} e_2 = e_3$,
  $\breve{F} e_3 = e_4$, and $\breve{F} e_4 = e_2$ (exiting $\breve{E} = \{e_1, e_2, e_3\}$ and
  forming a period-$3$ cycle on $\{2, 3, 4\}$), and in the accompanying table (lines 503 and 508)
  the pairs $(1, 4)$ and $(3, 4)$ have post-transformation values $5$ and $8$ exceeding the
  pre-transformation values $3$ and $4$. No mapping possessing a nontrivial period-$3$ cycle on
  central points can satisfy the polynomial contraction inequality with $q_\varrho \ge \breve{Q}_\varrho > 0$
  and $\pi \in (0, 1)$.
- **Lean counterexamples**:
  `Papers.arxiv_2508_05566.errata_ex3_6_three_cycle_not_polyContraction` and
  `Papers.arxiv_2508_05566.errata_ex3_6_literal_table_violation` in
  `Papers/arxiv_2508_05566/PolynomialContraction.lean`.
- **Amended construction**: `Papers.arxiv_2508_05566.repairedPolyMapFin5`,
  `Papers.arxiv_2508_05566.isCovariantPolyContraction_repairedPolyMapFin5`,
  `Papers.arxiv_2508_05566.not_isCovariantBanachContraction_repairedPolyMapFin5`, and
  `Papers.arxiv_2508_05566.exists_fixedPt_repairedPolyMapFin5` on `Fin 5` ($E = \{0, 1, 2\}$,
  $P = \{0, 3, 4\}$), providing a finite discrete bipolar metric space with $q_0 \not\equiv 0$ on
  which $F$ satisfies all hypotheses of Theorem 3.1 while failing to be a Banach contraction.

---

### 3. Endpoint Value $(q + w)/3$ in Example 3.8 (`bipolar-poly.tex`, lines 536–564)

- **Source location (`arXiv:2508.05566v1`)**: Section 3, Example 3.8 (lines 536–564, second
  example in Section 3).
- **Observation**: On $\breve{E} = [q, w]$ with arbitrary $q < w$ in $\mathbb{R}$, line 542 sets
  $\breve{F}(w) = (q + w)/3$. When $w < 2q$ (for example $q = 4 < 5 = w$), $(q + w)/3 = 3 < 4 = q$,
  so $\breve{F}(w)$ lies outside $[q, w]$ (and if $\breve{E} \cap \breve{P} \ne \emptyset$ with
  $q \ne \mu$, the two piecewise formulas assign distinct values on $\breve{E} \cap \breve{P}$).
- **Lean counterexample**:
  `Papers.arxiv_2508_05566.errata_ex3_8_endpoint_escape_counterexample` in
  `Papers/arxiv_2508_05566/PolynomialContraction.lean`.
- **Amended construction**: `Papers.arxiv_2508_05566.intervalPicardStep`,
  `Papers.arxiv_2508_05566.isCovariantMap_intervalPicardStep`,
  `Papers.arxiv_2508_05566.isPicardContinuous_intervalPicardStep`, and
  `Papers.arxiv_2508_05566.not_isCovariantContinuous_intervalPicardStep` on $E = [q, w]$ and
  $P = [q, \nu]$ for all $q < w$ and $q < \nu$ in $\mathbb{R}$.

---

### 4. Degree-Zero Remainder Term in Definition 4.1 and Theorem 4.1 (`bipolar-poly.tex`, lines 600–666)

- **Source location (`arXiv:2508.05566v1`)**: Section 4, Definition 4.1 (lines 600–605) and
  Theorem 4.1 (lines 613–666).
- **Observation**: In Definition 4.1, the remainder sum
  $\pi \sum_{\upsilon=0}^\sigma q_\upsilon(e, f) \breve{H}_\upsilon \vartheta(f, \breve{F} e)^\upsilon$
  starts at $\upsilon = 0$ with $\breve{H}_0 > 0$. In a polynomial $\sum_{\upsilon=0}^\sigma c_\upsilon t^\upsilon$,
  the $\upsilon = 0$ term is the constant $c_0$ (for instance at $e = f$ when $\breve{F} e = e + 1$,
  $|f - \breve{F} e| = 1 > 0$ has $1^0 = 1$), contributing a positive additive constant
  $\pi q_0(e, f) \breve{H}_0$ on the right-hand side whenever $q_0 > 0$ and allowing fixed-point-free
  translations to satisfy all hypotheses of Theorem 4.1. In addition, for general
  $e \in \breve{E}$ and $f \in \breve{P}$ under covariant $\breve{F}$, $(\breve{F} e, f)$ rather
  than $(f, \breve{F} e)$ lies in $\breve{E} \times \breve{P}$.
- **Lean counterexample**:
  `Papers.arxiv_2508_05566.errata_thm4_1_zero_exponent_counterexample` in
  `Papers/arxiv_2508_05566/AlmostPolynomialContraction.lean` ($F(x) = x + 1$ on
  $(\mathbb{R}, \mathbb{R}, \mathrm{dist})$ with $\pi = 1/2$, $\sigma = 1$, $\breve{H}_0 = 4$,
  $\breve{H}_1 = 1$, $q_0 \equiv 2$, and $q_1 \equiv 1$).
- **Amended definition and theorem**:
  `Papers.arxiv_2508_05566.IsCovariantAlmostPolyContraction` (summing the remainder over
  $1 \le \upsilon \le \sigma$ at $\vartheta(\breve{F} e, f)^\upsilon$) and
  `Papers.arxiv_2508_05566.isCentralWeaklyPicard_of_isCovariantAlmostPolyContraction`.

---

### 5. Off-Diagonal Biconvergence, Empty Central Overlap, and Covariance in Section 4 (`bipolar-poly.tex`, lines 606–622, 667–703)

- **Source location (`arXiv:2508.05566v1`)**: Section 4, Definition 4.2 (lines 606–612), Theorem 4.1
  (lines 613–622), Proposition 4.2 (lines 667–696), and Corollary 4.3 (lines 698–703).
- **Observation**:
  1. Definition 4.2 requires biconvergence of $(\breve{F}^{[\kappa]} g_0, \breve{F}^{[\kappa]} h_0)$
     for every independent pair $(g_0, h_0) \in \breve{E} \times \breve{P}$. Because almost
     polynomial contractions allow multiple fixed points, the identity map $F = \mathrm{id}_{\mathbb{R}}$
     on $(\mathbb{R}, \mathbb{R}, \mathrm{dist})$ satisfies the positive constant-coefficient
     inequality (14) in Proposition 4.2 (line 670; cited as (9) in Corollary 4.3, line 699), while
     the off-diagonal Picard bisequence $(F^{[\kappa]}(0), F^{[\kappa]}(1)) = (0, 1)$ has constant
     distance $1$ and does not biconverge.
  2. When $\breve{E} \cap \breve{P} = \emptyset$, e.g. parallel lines
     $\breve{E} = \mathbb{R} \times \{0\}$ and $\breve{P} = \mathbb{R} \times \{1\}$ in
     $\mathbb{R}^2$ under Euclidean distance, $(\breve{E}, \breve{P}, \mathrm{dist})$ is complete
     (since $\mathrm{dist}(e, f) \ge 1$ excludes Cauchy bisequences) and $F(x, y) = (x + 1, y)$
     satisfies (14) with $\sigma = 1$, $\pi = 1/2$, $q_1 = 1$, and $\breve{H}_1 = 4$, yet $F$ has no
     fixed points.
  3. Proposition 4.2 (inequality (14)) and Corollary 4.3 write the cross-pole term as
     $\vartheta(f, \breve{F} e)$ rather than $\vartheta(\breve{F} e, f)$ (needed so that
     $(\breve{F} e, f) \in \breve{E} \times \breve{P}$) and leave covariance of $\breve{F}$
     implicit. In the formalization, Proposition 4.2 and Corollary 4.3 use the $(\breve{F} e, f)$
     argument order and explicitly require `IsCovariantMap E P F` so that Picard iterates remain in
     $E$ and $P$.
- **Lean counterexamples**:
  `Papers.arxiv_2508_05566.errata_cor4_5_off_diagonal_biconvergence_counterexample` and
  `Papers.arxiv_2508_05566.errata_cor4_5_empty_inter_counterexample` in
  `Papers/arxiv_2508_05566/AlmostPolynomialContraction.lean`.
- **Amended definitions and theorems**: `Papers.arxiv_2508_05566.IsCentralWeaklyPicard`
  (diagonal Picard orbits starting at $z_0 \in \breve{E} \cap \breve{P}$),
  `Papers.arxiv_2508_05566.isCentralWeaklyPicard_of_isCovariantAlmostPolyContraction`,
  `Papers.arxiv_2508_05566.isPicardContinuous_of_const_almostPolyContraction`,
  `Papers.arxiv_2508_05566.isPicardContinuous_of_isCovariantAlmostPolyContraction_zero_const`, and
  `Papers.arxiv_2508_05566.isCentralWeaklyPicard_of_const_almostPolyContraction` (under
  $(\breve{E} \cap \breve{P}).\mathrm{Nonempty}$ and `IsCovariantMap E P F`).

---

### 6. Piecewise Clause Precedence in Example 4.5 (`bipolar-poly.tex`, lines 707–749)

- **Source location (`arXiv:2508.05566v1`)**: Section 4, Example 4.5 (lines 707–749).
- **Observation**: In lines 720–725, $\vartheta_2$ lists the clause
  $e_\upsilon \in \breve{E}, f_\varrho \in \breve{P} \mapsto 2$ before the diagonal clause
  $e_\upsilon = f_\varrho \mapsto 0$. Since $e_1 \in \breve{E} \cap \breve{P}$, evaluating those
  clauses top-to-bottom yields $\vartheta_2(e_1, e_1) = 2 \ne 0$, violating point separation in
  Definition 2.1(1).
- **Lean counterexample**:
  `Papers.arxiv_2508_05566.errata_ex4_7_literal_case_order_not_bipolarMetric` in
  `Papers/arxiv_2508_05566/AlmostPolynomialContraction.lean`.
- **Amended construction**: `Papers.arxiv_2508_05566.weightedBipolarDistFin3`,
  `Papers.arxiv_2508_05566.isBipolarMetric_weightedBipolarDistFin3`, and
  `Papers.arxiv_2508_05566.const_central_nonexpansive_fin3` (placing $x = y \mapsto 0$ first).

---

### 7. Fractional Order, Green's Kernel Branches, Kernel Norm Bound, and Regularity Guards in Section 5 (`bipolar-poly.tex`, lines 758–799)

- **Source location (`arXiv:2508.05566v1`)**: Section 5, Equation (15) (line 759),
  Green's kernel $\breve{A}(\rho, \eta)$ (lines 763–767), Condition (2) (line 772),
  and Theorem 5.1 (lines 775–799).
- **Observation**:
  1. *Fractional order ($1 < q < 2$ vs. $\beta < 1$)*: Equation (15) writes $\beta < 1$ together
     with two-point Dirichlet boundary conditions $g(0) = g(1) = 0$. A sub-first-order
     ($0 < \beta < 1$) Caputo equation with $g(0) = g(1) = 0$ is overdetermined: for the constant
     ($0$-Lipschitz) nonlinearity $\omega \equiv 1$, any $C^1$ solution on $[0, 1]$ with $g(0) = 0$
     satisfies $g(1) = -1 / \Gamma(\beta + 1) \ne 0$. Meanwhile, the displayed Green's kernel uses
     exponents $q - 1$, corresponding to the two-point Caputo Dirichlet problem of order
     $1 < q < 2$.
  2. *Branch ordering and $1 / \Gamma(q)$ normalization in $\breve{A}(\rho, \eta)$*: Lines 765–766
     place $\rho(1 - \eta)^{q - 1} - (\rho - \eta)^{q - 1}$ (without $1 / \Gamma(q)$) on
     $0 \le \rho \le \eta \le 1$ and $\rho(1 - \eta)^{q - 1} / \Gamma(q)$ on
     $0 \le \eta \le \rho \le 1$. Even at integer order $q = 2$ ($\Gamma(2) = 1$), this swapped
     piecewise kernel gives $\int_0^1 \breve{A}(1, \eta)\,\mathrm{d}\eta = 1/2 \ne 0$, failing the
     boundary condition $g(1) = 0$.
  3. *Absolute value in Condition (2)*: For every $1 < q < 2$ and $\rho \in (0, 1)$, the repaired
     Caputo Dirichlet Green's kernel $G_q(\rho, \eta)$ is negative near $\eta = 0$
     ($G_q(\rho, 0) = (\rho - \rho^{q - 1}) / \Gamma(q) < 0$), and for signed continuous kernels an
     un-absoluted bound $\sup_{\rho \in [0, 1]} \int_0^1 K(\rho, \eta)\,\mathrm{d}\eta \le 1$ allows
     multiple fixed points. With $|\cdot|$ restored inside the integral, $G_q$ satisfies
     $\int_0^1 |G_q(\rho, \eta)|\,\mathrm{d}\eta \le 1 / \Gamma(q + 1) \le 1$ automatically for all
     $q > 1$.
  4. *Regularity guards in Theorem 5.1*: To ensure the order-$q$ ($1 < q < 2$) Caputo derivative is
     genuinely differentiable without relying on zero-totalization of `deriv`, the formalized
     boundary-value problem equivalence (`caputoDirichletBVP_iff_integral_eq`) and
     existence-uniqueness theorem (`existsUnique_solution_caputoDirichletBVP`) include explicit
     `ContDiffOn ℝ 1` and `IsCaputoC1DifferentiableOnIoo` regularity guards (satisfied by $C^2$
     functions and proved for integral-equation solutions).
- **Lean counterexamples**:
  `Papers.arxiv_2508_05566.errata_thm5_1_subfirst_order_overdetermined_counterexample`,
  `Papers.arxiv_2508_05566.errata_thm5_1_literal_green_boundary_counterexample`,
  `Papers.arxiv_2508_05566.caputoDirichletGreen_neg_at_zero`, and
  `Papers.arxiv_2508_05566.errata_thm5_1_signed_kernel_nonunique_counterexample` in
  `Papers/arxiv_2508_05566/FractionalApplication.lean`.
- **Amended definitions and theorems**: `Papers.arxiv_2508_05566.caputoDirichletGreen`,
  `Papers.arxiv_2508_05566.integral_abs_caputoDirichletGreen_le_one`,
  `Papers.arxiv_2508_05566.existsUnique_fixedPt_hammersteinIccMap`,
  `Papers.arxiv_2508_05566.caputoDirichletBVP_iff_integral_eq`, and
  `Papers.arxiv_2508_05566.existsUnique_solution_caputoDirichletBVP` in
  `Papers/arxiv_2508_05566/FractionalApplication.lean`.

## Source & Attribution

- **Title**: On Fixed Point Theorems in Bipolar Metric Spaces Involving Polynomial-Type Contractions
- **Authors**: Gopinath Janardhanan, Gunaseelan Mani, Nancy Delaila John Kennedy, and Yaé Ulrich Gaba
- **Copyright**: Copyright © 2025 Gopinath Janardhanan, Gunaseelan Mani, Nancy Delaila John Kennedy,
  and Yaé Ulrich Gaba (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2508.05566 (`arXiv:2508.05566v1`, 2025-08-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as
  set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of
  https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2508_05566/`,
  `Papers/arxiv_2508_05566.lean`, and the accompanying `README.md` files constitute
  an AI-generated formalization adapted from `arXiv:2508.05566v1`, translating mathematical
  definitions, theorems, examples, and statement-level repairs into Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2508.05566v1` (all compiled sections, Sections 1–5).
- **Statement-level repairs**: Where compiled statements or examples in `arXiv:2508.05566v1`
  require mathematical adjustments (Corollary 3.4(iii), Examples 3.6 and 3.8, Definitions 4.1–4.2,
  Theorem 4.1, Proposition 4.2, Corollary 4.3, Example 4.5, and Section 5's Caputo fractional
  Dirichlet problem), both compiling counterexamples to the unadjusted formulations and complete
  proofs of the repaired statements are included; see `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2508.05566v1`) | Lean Module | Key Formalized Content |
|:--- |:--- |:--- |
| Section 1 (Introduction) & Section 2 (Preliminaries, Definitions 2.1–2.2, Theorem 2.1) | `PaperLib.Topology.BipolarMetricSpace.Basic`, `PaperLib.Topology.BipolarMetricSpace.Contraction`, `PaperLib.Topology.FixedPoint.AlmostContraction` | Mutlu–Gürdal bipolar metric spaces (`BipolarMetric.IsBipolarMetric`), bisequences, completeness, covariant/contravariant Banach contractions, and Berinde almost contractions (`IsAlmostContraction`). |
| Section 3 (The class of polynomial contractions, Definitions 3.1–3.2, Theorems 3.1, 3.2, 3.9, Proposition 3.3, Corollaries 3.4–3.5, Remark 3.7, Examples 3.6, 3.8) | `Papers.arxiv_2508_05566.PolynomialContraction` | Covariant and contravariant polynomial contractions, existence and global uniqueness of fixed points on $E \cup P$, Picard bisequence biconvergence, automatic sequential continuity when $q_0 \equiv 0$, Picard-continuity fixed-point theorem, and asymmetric, finite discrete, and discontinuous witnesses. |
| Section 4 (The class of almost polynomial contraction, Definitions 4.1–4.2, Theorem 4.1, Proposition 4.2, Corollary 4.3, Remark 4.4, Example 4.5) | `Papers.arxiv_2508_05566.AlmostPolynomialContraction` | Covariant almost polynomial contractions, central weakly Picard operators, Picard-continuity and fixed-point convergence for variable and constant positive coefficients, specialization to Berinde's theorem, and three-point bipolar non-expansiveness witnesses. |
| Section 5 (Application to Fractional Calculus, Theorem 5.1) | `Papers.arxiv_2508_05566.FractionalApplication` | Uniform metric and sign-cone bipolar metrics on $C([0, 1], \mathbb{R})$, order-$q$ ($1 < q < 2$) Caputo Dirichlet Green's kernel and automatic bound $\int_0^1 \lvert G_q(\rho, \eta)\rvert\,\mathrm{d}\eta \le 1/\Gamma(q+1) \le 1$, equivalence with the Caputo Dirichlet boundary-value problem, unique existence, and a nonzero nonlinear instantiation at $q = 3/2$. |
| Umbrella Export | `Papers.arxiv_2508_05566` (`Papers/arxiv_2508_05566.lean`) | Public re-export of all paper modules. |
