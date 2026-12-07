# A Review of Bilevel Optimization: Methods, Emerging Applications, and Recent Advancements

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, existence theorems, single-level reductions,
descent subproblems, decomposition equivalences, and worked numerical examples in:

> Dhaval Pujara and Ankur Sinha, *"A Review of Bilevel Optimization: Methods, Emerging Applications,
> and Recent Advancements"*, `arXiv:2511.03448v2` (`math.OC`, 2026),
> https://arxiv.org/abs/2511.03448.

## Scope

All declarations in `Papers/arxiv_2511_03448/` live inside `namespace Papers.arxiv_2511_03448`
and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero custom axioms, megatheorems, or open-conjecture hypotheses.

Every compiled mathematical definition, problem formulation, reduction, algorithm specification,
numbered theorem, and worked numerical instance in `main.tex`
(`arXiv:2511.03448v2`) is formalized:

- **Section 2 (`Formulation.lean`)**: Continuous bilevel formulation,
  set-valued reaction-mapping formulation, Table 1 identities, single-valued and set-valued optimistic (`ψ^o`) and
  pessimistic (`ψ^p`) follower positions, **Theorem 1** on existence
  of optimistic bilevel optima under parametric lower-level MFCQ, and **Theorem 2** on existence of pessimistic bilevel optima in both the uncoupled
  and coupled upper-constraint settings (with hypothesis refinements documented in `## Formalization Notes`).
- **Section 3 (`Methods.lean`)**:
  - **KKT single-level reduction (Section 3.1, `main.tex:313-328`, Eqs. (16)–(21))**: coordinate
    stationarity `∇_y L(x, y, λ) = 0`, KKT reduced feasible set, and equivalence with optimistic
    bilevel optimality under convex differentiable lower-level data satisfying either lower-level
    MFCQ or Slater's condition.
  - **LP duality single-level reduction (Section 3.2, `main.tex:329-350`, Eqs. (22)–(29))**:
    explicit lower-level dual linear program, weak and strong LP duality, and equivalence between
    the linear bilevel problem and its single-level primal-dual reformulation.
  - **Value-function (`φ`-mapping) reduction (Section 3.3, `main.tex:352-363`, Eqs. (30)–(33))**: `EReal` and real
    value-function characterizations of the inducible region and optimistic optima, with automatic
    slice lower-boundedness for uncoupled continuous problems on compact constraint regions.
  - **Savard–Gauvin steepest descent (Section 3.4, `main.tex:364-392`)**: binding lower-level constraint index set,
    auxiliary linear-quadratic subproblem, partial-derivative directional objective expansion,
    linearized complementarity equivalence, first-order path feasibility, and strict upper-level
    objective decrease along feasible reaction paths.
  - **Penalty formulations (Section 3.5, `main.tex:393-395`)**: exterior constraint-violation penalty characterization
    and nonnegativity / zero-locus equivalence for the KKT complementarity penalty.
- **Sections 4–6 (`Applications.lean`)**:
  - **Mixed-integer bilevel optimization (Section 4)**: `EuclideanMixedIntBilevelProgram`,
    continuous-discrete specialization, upper-integrality relaxation lower bounds, and the
    Moore–Bard counterexample showing that relaxing lower-level integrality can strictly increase
    the optimal upper-level value.
  - **Multiobjective bilevel optimization (Section 5, Definition 3, `main.tex:418-438`, Eqs. (34)–(36))**: Pareto reaction mapping,
    optimistic Pareto-efficient solutions, scalar `(s = t = 1)` recovery, fixed-weight
    semi-vectorial scalarization, exact strict-positivity (`λ_k > 0`) upper-augmented
    semi-vectorial scalarization (`upperAugmentedPosWeightedBilevel`), and its `(x, y)`-projection
    and infimal-value equivalence with the `ε`-margin variant (`upperAugmentedWeightedBilevel`).
  - **Bilevel Optimization-Based Decomposition (Section 6.1, Definition 4 and Algorithm 1, `main.tex:468-552`, Eqs. (37)–(41))**:
    variable/constraint partition constructor (`u ∪ l = x`, `u ∩ l = ∅`), equivalence between
    single-level global minima and BOBD optimistic optima under `UpperOnlyConstraints` and slice
    attainment, equality of optimal values, and feasibility / sampled-optimality / exact-recovery
    guarantees for hybrid sampled Algorithm 1.
  - **Neural Architecture Search (Section 6.2, `main.tex:573-656`, Eqs. (42)–(44))**: `NASBilevelProblem`, canonical
    embedding into `BilevelProgram`, upper-projection surjectivity and inducible nonemptiness under
    training attainment, and optimal architecture existence for finite grid-search NAS.
- **Worked Instances, Witnesses & Smooth Counterexamples (`Examples.lean`)**:
  - Complete analysis of the paper's 3-variable nonconvex polynomial BOBD instance (`main.tex`
    Section 6.1 and Figure 3 `AutoOpt.PNG`), proving unique lower reaction `(5, 0)` on `[0, 2]`,
    unique single-level global minimizer `(5, 2, 0)` with value `-11`, and unique BOBD bilevel
    optimum `((2), (5, 0))` with value `-11`.
  - Joint non-vacuity witnesses for Theorem 1 and Theorem 2 (including strict optimistic-versus-pessimistic
    value gap `0 < 1` under follower non-uniqueness) and smooth `C^∞` polynomial counterexamples
    supporting `## Formalization Notes`.

Non-mathematical bibliographic prose, qualitative taxonomy tables and overview diagrams (Figures 1–2
and Table 2), and empirically cited external benchmark suites (such as TP1–TP10 and ZDT references)
do not state mathematical propositions and lie outside formal proof scope.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2511_03448/Formulation.lean` | Section 2: bilevel formulations, choice functions, Theorems 1 & 2 |
| `Papers/arxiv_2511_03448/Methods.lean` | Section 3: KKT, LP duality, value function, Savard–Gauvin descent, penalties |
| `Papers/arxiv_2511_03448/Applications.lean` | Sections 4–6: MIBLP, multiobjective bilevel, BOBD & Algorithm 1, NAS |
| `Papers/arxiv_2511_03448/Examples.lean` | Worked BOBD polynomial example, non-vacuity witnesses, smooth formalization notes counterexamples |
| `## Formalization Notes` | Collegial notes and counterexamples for hypothesis refinements in Theorems 1 & 2 |

General paper-independent bilevel optimization carriers and foundational results used by this
formalization reside in `PaperLib/Optimization/Bilevel/` (`Classical.lean`, `Existence.lean`,
`SingleLevelReduction.lean`, `SteepestDescent.lean`, and `Decomposition.lean`).

## Formalization Notes

The notes below record two standard hypothesis clarifications for the existence statements in Section 2
of Dhaval Pujara and Ankur Sinha, *"A Review of Bilevel Optimization: Methods, Emerging
Applications, and Recent Advancements"* (`arXiv:2511.03448v2`, `main.tex`),
together with smooth (`C^∞`) polynomial counterexamples on canonical Euclidean bilevel carriers in
`Papers/arxiv_2511_03448/Examples.lean` and the corresponding amended theorems proved in
`Papers/arxiv_2511_03448/Formulation.lean` under standard Lean axioms.

---

### 1. Theorem 1 (`main.tex:215-217`): Parametric Lower-Level MFCQ Scope

#### Source Statement
Theorem 1 states:
> *"If the objective function and constraints of bilevel optimization problem ($F$, $f$, $G_p$,
> $g_q$) are sufficiently smooth, the constraint region $\Phi$ is non-empty and compact, and the
> Mangasarian-Fromowitz constraint qualification holds at all points, then the problem is guaranteed
> to have an optimistic bilevel optimum, provided there exists a feasible solution."*

#### Clarification
In parametric and bilevel optimization (see e.g. S. Dempe, *Foundations of Bilevel Programming*,
Kluwer, 2002, Section 3.2), the Mangasarian–Fromowitz constraint qualification needed to ensure
lower hemicontinuity of the lower-level feasible mapping $\Omega(x) = \{y : g_q(x, y) \le 0\}$ and
closedness of the inducible region $I = \Phi \cap \mathrm{gph}\,\Psi$ is the **parametric
lower-level MFCQ** (`Optimization.Bilevel.BilevelProgram.HasLowerMFCQ`, requiring a lower-level
direction $v \in \mathbb{R}^m$ with $\nabla_y g_q(x, y) v < 0$ for active lower-level constraints
$g_q(x, y) = 0$) at **every** lower-level feasible pair $(x, y)$ with $x \in \mathrm{pr}_1(\Phi)$
and $y \in \Omega(x)$:

1. **Joint $(x, y)$-MFCQ on $\Phi$ does not suffice**: Even when upper-level constraints are
   uncoupled ($G_p(x) \le 0$), joint MFCQ in $(x, y)$ on $\Phi$ allows active lower-level gradients
   to vanish in the $y$-direction while remaining nonzero in the $x$-direction, so $\Omega$ can fail
   to be lower hemicontinuous and $I$ can fail to be closed.
   - **Counterexample (`Papers.arxiv_2511_03448.erratum_theo1_joint_mfcq_counterexample`)**: On
     `EuclideanBilevelProgram 1 1 2 3` with $F(x, y) = x_0^2 + (y_0 - 1)^2$, $f(x, y) = -y_0$,
     uncoupled upper constraints $-1 \le x_0 \le 1$, and lower constraints $0 \le y_0 \le 3$ and
     $(y_0 - 1)(y_0 - 2)^2 + x_0 \le 0$, all functions are $C^\infty$, $\Phi$ is nonempty and
     compact, $I$ is nonempty ($(0, 2) \in I$), and joint $(x, y)$-MFCQ holds at every point of
     $\Phi$, yet $\inf_I F = 0$ is approached along $x_0 \downarrow 0$ with $y_0 < 1$ while
     $\Psi(0) = \{2\}$, so no optimistic bilevel optimum exists.

2. **Lower-level MFCQ restricted to $\Phi$ does not suffice under coupled upper constraints**: When
   coupled upper constraints $G_p(x, y) \le 0$ exclude part of $\mathrm{gph}\,\Omega$, a lower-level
   competitor $y \in \Omega(x) \setminus \{y' : (x, y') \in \Phi\}$ can invalidate lower-level
   optimality at a limit point unless lower-level MFCQ also holds on $\Omega(x)$ outside $\Phi$.
   - **Counterexample (`Papers.arxiv_2511_03448.erratum_theo1_restricted_mfcq_counterexample`)**:
     On `EuclideanBilevelProgram 1 1 4 2` with $F(x, y) = x_0$, $f(x, y) = -y_0$, upper
     constraints $0 \le x_0 \le 1$, $0 \le y_0 \le 1$ defining the box $[0, 1]^2$, and lower
     constraints $-y_0 \le 0$ and $(y_0 - 1)(y_0 - 2)^2 + x_0^2 \le 0$ yielding
     $\Phi = \{(x_0, y_0) \in [0, 1]^2 : (y_0 - 1)(y_0 - 2)^2 + x_0^2 \le 0\}$, all functions are
     $C^\infty$, $\Phi$ is nonempty and compact, $I$ is nonempty, and both `HasLowerMFCQ` and joint
     $(x, y)$-MFCQ hold at every point of $\Phi$, yet $2 \in \Omega(0)$ forces $\Psi(0) = \{2\}$
     outside $\Phi$, so $I$ has no point with $x_0 = 0$ and $\inf_I F = 0$ is not attained.

#### Formalization
`Papers.arxiv_2511_03448.optimistic_bilevel_optimum_exists` and
`Papers.arxiv_2511_03448.optimistic_bilevel_optimum_exists_of_contDiff` in
`Papers/arxiv_2511_03448/Formulation.lean` prove existence of an optimistic bilevel optimum when
`prob.HasLowerMFCQ x y` holds for all $x \in \mathrm{pr}_1(\Phi)$ and $y \in \Omega(x)$.

---

### 2. Theorem 2 (`main.tex:238-240`): Coupled Upper Constraints and Nonempty Reaction Slices

#### Source Statement
Theorem 2 states:
> *"If the objective function and constraints of bilevel optimization problem ($F$, $f$, $G_p$,
> $g_q$) are sufficiently smooth, the constraint region $\Phi$ is non-empty and compact, and the
> set-valued mapping $\Psi(x)$ is lower semi-continuous for all upper level solutions, then the
> problem is guaranteed to have a pessimistic bilevel optimum."*

#### Clarification
As noted in Section 2 (`main.tex` lines 178–179), much of the bilevel literature restricts upper
constraints to uncoupled constraints $G_p(x) \le 0$, whereas Definition 1
allows general coupled upper constraints $G_p(x, y) \le 0$:

- **Uncoupled case (`G_p(x) ≤ 0`)**: When `prob.IsUncoupled` holds, compactness and nonemptiness of
  $\Phi$ automatically imply that $\Omega(x)$ and $\Psi(x)$ are nonempty and compact for every
  $x \in \mathrm{pr}_1(\Phi)$, and lower hemicontinuity (set-valued lower semicontinuity) of $\Psi$
  on $\mathrm{pr}_1(\Phi)$ makes the worst-case value function $\varphi^p(x) = \sup_{y \in \Psi(x)} F(x, y)$
  lower semicontinuous, so Theorem 2 holds directly as stated
  (`Papers.arxiv_2511_03448.pessimistic_bilevel_optimum_exists_of_uncoupled`).
- **Coupled case (`G_p(x, y) ≤ 0`)**: Under general coupled upper constraints, two obstructions can
  prevent existence of a pessimistic optimum even for $C^\infty$ linear or bilinear data with
  nonempty compact $\Phi$ and globally lower hemicontinuous $\Psi$:
  1. **Empty pessimistic feasible set (`I^p = ∅`)**: The follower's worst-case optimal response in
     $\Psi(x)$ can violate the coupled upper constraint $G_p(x, y) \le 0$ for every $x$.
     - **Counterexample (`Papers.arxiv_2511_03448.erratum_theo2_empty_pessimisticSet_counterexample`)**:
       On `EuclideanBilevelProgram 1 1 3 2` with $F(x, y) = x_0 + y_0$, $f(x, y) = 0$, upper
       constraints $0 \le x_0 \le 1$ and $y_0 \le 1/2$, and lower constraints $0 \le y_0 \le 1$,
       $\Phi = [0, 1] \times [0, 1/2]$ is nonempty and compact, $I = \Phi$, and $\Psi(x) = [0, 1]$
       is constant (hence globally lower hemicontinuous), yet $\psi^p(x) = \{1\}$ lies outside
       $\Phi$ for all $x \in [0, 1]$, giving $I^p = \emptyset$.
  2. **Empty reaction slice (`Ψ(x₀) = ∅`) at a boundary point of `pr₁(Φ)`**: In topological
     set-valued analysis (`LowerHemicontinuous`), an empty value $\Psi(x_0) = \emptyset$ vacuously
     satisfies the open-set intersection condition at $x_0$, allowing $\mathrm{gph}\,\Psi$ and
     $I^p$ to fail to be closed on $\Phi$.
     - **Counterexample (`Papers.arxiv_2511_03448.erratum_theo2_empty_reaction_counterexample`)**:
       On `EuclideanBilevelProgram 1 1 3 2` with $F(x, y) = x_0$, $f(x, y) = -y_0$, upper
       constraints $0 \le x_0 \le 1$ and $y_0 \le 1$, and lower constraints $-y_0 \le 0$ and
       $x_0(y_0 - 1) \le 0$, $\Phi = [0, 1]^2$ is nonempty and compact, $\Psi$ is globally lower
       hemicontinuous ($\Psi(x) = \{1\}$ for $x_0 > 0$ and $\Psi(0) = \emptyset$ since
       $\Omega(0) = [0, \infty)$ is unbounded), and $I^p = (0, 1] \times \{1\}$ is nonempty, yet
       $\inf_{I^p} F = 0$ is not attained.

#### Formalization
`Papers/arxiv_2511_03448/Formulation.lean` provides both sharp forms:
- `Papers.arxiv_2511_03448.pessimistic_bilevel_optimum_exists_of_uncoupled` for uncoupled upper
  constraints `prob.IsUncoupled` with no extra nonemptiness assumptions beyond `Φ.Nonempty`; and
- `Papers.arxiv_2511_03448.pessimistic_bilevel_optimum_exists_of_coupled` for general coupled
  upper constraints when `(prob.reactionSet x).Nonempty` holds for all $x \in \mathrm{pr}_1(\Phi)$
  and `prob.pessimisticSet.Nonempty` holds (cf. W. Wiesemann, A. Tsoukalas, P.-M. Kleniati, and
  B. Rustem, *SIAM J. Optim.* 23(1), 2013).

## Source & Attribution

- **Title**: *A Review of Bilevel Optimization: Methods, Emerging Applications, and Recent Advancements*
- **Author(s)**: Dhaval Pujara, Ankur Sinha
- **Copyright**: Copyright © 2026 Dhaval Pujara, Ankur Sinha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03448 (`arXiv:2511.03448v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
