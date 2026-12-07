# Geometric Conditions for Lossless Convexification in Linear Optimal Control with Discrete-Valued Inputs: Real-Time Implementation for Spacecraft Rendezvous

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2511.07711v3` (*Geometric Conditions for Lossless Convexification in Linear Optimal Control with Discrete-Valued Inputs: Real-Time Implementation for Spacecraft Rendezvous*, by Felipe Arenas-Uribe, Hasan A. Poonawala, and Jesse B. Hoagg).

## Source & Attribution

- **Title**: *Geometric Conditions for Lossless Convexification in Linear Optimal Control with Discrete-Valued Inputs: Real-Time Implementation for Spacecraft Rendezvous*
- **Author(s)**: Felipe Arenas-Uribe, Hasan A. Poonawala, Jesse B. Hoagg
- **Copyright**: Copyright © 2026 Felipe Arenas-Uribe, Hasan A. Poonawala, Jesse B. Hoagg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.07711 (`arXiv:2511.07711v3`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**:
  - Polyhedral convex cost functionals $\psi$, epigraphs, extremal cost bounds $\underline{u}, \bar{u}$, augmented discrete input sets $\mathcal{U}_e$, relaxed augmented input sets $\tilde{\mathcal{U}}_e$, Assumption (A1), linear time-varying (LTV) and augmented dynamics, Lagrange and Mayer Hamiltonians, adjoint equations, and strong normality conditions (Sections 2–4).
  - Compact convex polytope structure of $\tilde{\mathcal{U}}_e$ (Fact 1) and Assumption (A1) verification for hyperrectangular box grids and axis-aligned discrete actuator sets (Examples 1–2, Section 2).
  - Exact equivalence between the Lagrange-form and Mayer-form mixed-integer optimal control problems (Problems 1–2), epigraph Hamiltonian minimization (Lemma 1), extreme-point control characterization and piecewise constancy off a finite switching set (Lemma 2), equivalence of Lagrange strong normality and normal-extremal Mayer strong normality (Lemma 3), and the main lossless convexification theorem (Theorem 1, Sections 3–4, including pointwise Lagrange-Hamiltonian optimality `cp_for_micp_pointwise_hamiltonian_min`).
  - Elliptic Yamanaka–Ankersen spacecraft rendezvous model, time-varying continuity, reduction to the circular-orbit Clohessy–Wiltshire system, controllability, zero-order hold (ZOH) discretization (Problem 4), bisection search convergence and exact stopping iteration verification for minimum-time/minimum-fuel rendezvous, and discreteness distance metrics (Section 5).
  - Explicit counterexamples substantiating the four formalization notes below and a joint non-vacuity witness on a 2-dimensional undamped harmonic oscillator.
- **Empirical / numerical section note**: Hardware execution timing benchmarks (CVXPY/ECOS on Apple M1) and Monte Carlo simulation plots in Section 5 are empirical measurements rather than mathematical theorems; all mathematical models, continuity and controllability properties, ZOH discretization formulas, bisection convergence bounds, and discreteness metrics in Section 5 are formalized.

## Module Layout

- `Papers/arxiv_2511_07711/Defs.lean`: core definitions, polyhedral convexity, augmented and relaxed input sets, Assumption (A1), LTV/augmented dynamics, Hamiltonians, adjoints, and normality predicates.
- `Papers/arxiv_2511_07711/PolytopeAndExamples.lean`: polytope characterization of $\tilde{\mathcal{U}}_e$ (Fact 1) and Assumption (A1) verification for box and axis-aligned input sets (Examples 1–2).
- `Papers/arxiv_2511_07711/EquivalenceAndNormality.lean`: Problem 1 $\leftrightarrow$ Problem 2 equivalence, Lemma 1, Lemma 2, Lemma 3, and Theorem 1 (`cp_for_micp_pontryagin`, `cp_for_micp_pointwise_hamiltonian_min`).
- `Papers/arxiv_2511_07711/RendezvousAndAlgorithm.lean`: Yamanaka–Ankersen rendezvous dynamics, circular-orbit Clohessy–Wiltshire equivalence, controllability, ZOH augmented discretization, bisection algorithm convergence, and discreteness distance.
- `Papers/arxiv_2511_07711/ErrataAndWitnesses.lean`: formal counterexamples for the four formalization notes below and the 2D harmonic oscillator joint non-vacuity witness.

## Formalization Notes

Four minor mathematical precisions were required relative to the literal compiled statements in `main.tex` (`arXiv:2511.07711v3`, pinned in `formalization.yaml` and `.source/main.tex`); each is paired with a formal counterexample under standard Lean axioms in `Papers/arxiv_2511_07711/ErrataAndWitnesses.lean` and its repaired theorem in `Papers/arxiv_2511_07711/EquivalenceAndNormality.lean`:

1. **Lower epigraph bound in the discrete augmented input set $\mathcal{U}_e$ (`main.tex:206`, `arXiv:2511.07711v3`)**:
   - The compiled equation writes $\mathcal{U}_e = \{(u, \mu) \in \mathcal{U} \times [0, \bar{u}] \mid \psi(u) \le \mu\}$ with lower endpoint $0$ rather than $\underline{u} = \min_{u \in \mathcal{U}} \psi(u)$ (whereas the relaxed set $\tilde{\mathcal{U}}_e$ at `main.tex:133` uses $[\underline{u}, \bar{u}]$). When $\psi$ attains negative values on $\mathcal{U}$, $(u, \psi(u)) \notin \mathcal{U}_e$, breaking Lemma 1 and Problem 2 admissibility.
   - `Papers.arxiv_2511_07711.erratum1_augmentedInputSetNonneg_ne` exhibits $\mathcal{U} = \{-1, 1\} \subset \mathbb{R}$ and $\psi(u) = u_1$ where $(-1, \psi(-1)) = (-1, -1)$ lies in the repaired set `Papers.arxiv_2511_07711.augmentedInputSet` (using $[\underline{u}, \bar{u}]$) but not in the literal set `Papers.arxiv_2511_07711.augmentedInputSetNonneg` (using $[0, \bar{u}]$).

2. **Abnormal costate directions in Definition 1 (`main.tex:368`), Lemma 3 (`main.tex:380`), and Theorem 1 (`main.tex:420`, `arXiv:2511.07711v3`)**:
   - Definition 1 quantifies over all nonzero augmented initial costates $(p_0, p_{c0}) \in \mathbb{R}^{n+1} \setminus \{0\}$. Along the abnormal direction $(p_0, p_{c0}) = (0, 1)$, we have $p(t) \equiv 0$ and $p_c(t) \equiv 1$, reducing $H_2$ to $\mu$ identically in $u$; whenever $\psi$ is constant on two distinct points of $\mathrm{conv}(\mathcal{U})$ (in particular $\psi = 0$ and $|\mathcal{U}| \ge 2$), $H_2$ has a continuum of minimizers at every $t \in [0, t_f]$, even for controllable systems.
   - `Papers.arxiv_2511_07711.erratum2_not_isMayerStronglyNormal_abnormal` proves that literal `Papers.arxiv_2511_07711.IsMayerStronglyNormal` fails for $A = 0, B = I_1$, $\mathcal{U} = \{-1, 1\}$, and $\psi = 0$ along $(p_0, p_{c0}) = (0, 1)$. Lemma 3 (`Papers.arxiv_2511_07711.lagrangeStronglyNormal_iff_mayerNormalExtremal`) and Theorem 1 (`Papers.arxiv_2511_07711.cp_for_micp_pontryagin`) use normal-extremal Mayer strong normality (`Papers.arxiv_2511_07711.IsMayerNormalExtremalStronglyNormal`, with $p_0 \neq 0$ and $p_{c0} = 1$), which is equivalent to Lagrange strong normality (`Papers.arxiv_2511_07711.IsLagrangeStronglyNormal`).

3. **Pointwise-everywhere inclusion $u^*(t) \in \mathcal{U}$ in Lemma 2 (`main.tex:374`) and Theorem 1 (`main.tex:420`, `arXiv:2511.07711v3`)**:
   - Lemma 2 and Theorem 1 state $\hat{u}^*(t) \in \mathrm{ex}(\tilde{\mathcal{U}}_e)$ and $u^*(t) \in \mathcal{U}$ for all $t \in [0, t_f]$, whereas Definition 1 guarantees uniqueness of the Hamiltonian minimizer only off a finite switching set $S$, and Pontryagin's necessary condition constrains $(u^*(t), \mu^*(t))$ on $(0, t_f)$. Modifying a relaxed control at an isolated switching or boundary instant does not affect the trajectory or cost.
   - `Papers.arxiv_2511_07711.erratum3_pointwise_everywhere_extremePoint_fails` constructs an admissible normal Pontryagin extremal on $[0, 1]$ for $A = 0, B = I_1$, $\mathcal{U} = \{-1, 1\}$, $\psi = 0$, $p(t) \equiv 1$ with $u^*(0) = 0 \notin \mathcal{U}$ and $u^*(t) = -1$ on $(0, 1]$. Theorem 1 (`Papers.arxiv_2511_07711.cp_for_micp_pontryagin`) proves $u^*(t) = u_{\mathrm{feas}}(t) \in \mathcal{U}$ for all $t \in [0, t_f] \setminus (S \cup \{0, t_f\})$ for a finite switching set $S$, and constructs a finitely-jumped piecewise-constant discrete control $u_{\mathrm{feas}}$ taking values in $\mathcal{U}$ everywhere on $[0, t_f]$.

4. **Lower cost bound $\underline{u} = \min_{u \in \mathcal{U}} \psi(u)$ over $\mathrm{conv}(\mathcal{U})$ in Lemma 3 (`main.tex:130, 133, 380`, `arXiv:2511.07711v3`)**:
   - Section 2 defines $\underline{u} = \min_{u \in \mathcal{U}} \psi(u)$ over the discrete set $\mathcal{U}$ and forms $\tilde{\mathcal{U}}_e = (\mathrm{conv}(\mathcal{U}) \times [\underline{u}, \bar{u}]) \cap \mathrm{epi}(\psi)$. For a general polyhedral convex function $\psi$, $\min_{u \in \mathrm{conv}(\mathcal{U})} \psi(u)$ can be strictly smaller than $\underline{u}$, clipping the lower part of $\mathrm{epi}(\psi)$ in $\tilde{\mathcal{U}}_e$ and breaking the equivalence in Lemma 3.
   - `Papers.arxiv_2511_07711.erratum4_minCost_conv_and_normality_fails` exhibits $\mathcal{U} = \{-1, 1\} \subset \mathbb{R}$, $\psi(u) = \|u\|_1$, $A = 0, B = I_1$, and $t_f = 1$, where $\underline{u} = 1 > 0 = \psi(0)$ with $0 \in \mathrm{conv}(\mathcal{U})$, normal-extremal Mayer strong normality holds on $\tilde{\mathcal{U}}_e = [-1, 1] \times \{1\}$, yet Lagrange strong normality fails on $\mathrm{conv}(\mathcal{U}) = [-1, 1]$ along $p(t) \equiv 1$. Lemma 3 (`Papers.arxiv_2511_07711.lagrangeStronglyNormal_iff_mayerNormalExtremal`) and Theorem 1 (`Papers.arxiv_2511_07711.cp_for_micp_pontryagin`) include the sharp hypothesis $\forall u \in \mathrm{conv}(\mathcal{U}),\, \underline{u} \le \psi(u)$, which holds automatically whenever $0 \in \mathcal{U}$ and $\psi \ge \psi(0)$ (including Examples 1–2 and the Section 5 spacecraft rendezvous problem via `Papers.arxiv_2511_07711.minCost_le_on_convexHull_of_zero`).

Additionally, two minor source notations in `main.tex` (`arXiv:2511.07711v3`) are preserved/handled without strengthening hypotheses:
- In the proof of Fact 1 (`main.tex:339, 341`), the prose writes $0 \le \mu \le \bar{u}$ for $\mu \in [\underline{u}, \bar{u}]$; `Papers.arxiv_2511_07711.relaxedAugmentedSet_isCompactPolyhedron` proves Fact 1 directly for $[\underline{u}, \bar{u}]$ without assuming $\underline{u} \ge 0$.
- In Section 5.A (`main.tex:565`), $\bar{d}(u) = \frac{1}{N} \sum_{k=0}^N \frac{d(u_k)}{u_{\max}}$ sums $N + 1$ terms ($k = 0, \dots, N$) while dividing by $N$; `Papers.arxiv_2511_07711.avgDiscretenessDistance` preserves this literal formula and `Papers.arxiv_2511_07711.avgDiscretenessDistance_eq_zero_iff` guards $0 < N$ against division by zero.
