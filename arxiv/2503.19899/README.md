# Observability on the Classes of Non-Nilpotent Solvable Three-Dimensional Lie Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, lemmas, propositions, corollaries, remarks, and proofs in
Victor Ayala, Thiago Matheus Cavalheiro, and Alexandre José Santana, *"Observability on the classes
of non-nilpotent solvable three-dimensional Lie groups"* (`arXiv:2503.19899v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following mathematical discrepancies were identified in the compiled LaTeX source
(`main.tex`, `arXiv:2503.19899v1`) during formalization:

1. **Normality of the indistinguishability subgroup $I$ (Section 2, line 213)**:
   - *Source statement*: For an arbitrary closed subgroup $K \le G$, line 213 states that
     $I = \{g \in G : \mathcal{X}_t(g) \in K\;\forall t \in \mathbb{R}\}$ is a closed normal
     subgroup of $G$ with right-coset equivalence class $I g$.
   - *Resolution*: While $I$ is always a closed subgroup of $G$ and $g_1 g_2^{-1} \in I \iff
     g_1 \in I g_2$ holds for every closed subgroup $K \le G$, normality of $I$ requires normality
     of $K$ (which holds whenever $K = \ker h$ for a group homomorphism $h$, as in Remark 2.5
     onward and throughout Section 3). `LieObservability.lean` proves the right-coset equivalence
     and Ayala–Hacibekiroglu characterizations for arbitrary closed subgroups $K \le G$,
     provides `LinearFlow.normal_indistinguishableSubgroup` under `[K.Normal]`, and
     `nonnormal_indistinguishableSubgroup_counterexample` (`ErrataCounterexamples.lean`) exhibits
     $I = K$ non-normal on `R₂Group` for the trivial linear flow and $K = G_6$.

2. **Derivation compatibility $[\mathcal{D}^*, \theta] = 0$ for linear flows on $R_2$ and $R_3$
   (Section 3.1, lines 334–349; Section 3.2, lines 486–544; Section 3.3, lines 945–967)**:
   - *Source statement*: Section 3.1 represents a linear vector field on $G = \mathbb{R}
     \ltimes_\rho \mathbb{R}^2$ via $\mathcal{X}(t, v) = (0, \mathcal{D}^* v + \Lambda_t \xi)$
     with flow $\varphi_s(t, v) = (t, e^{s\mathcal{D}^*} v + F_s \Lambda_t \xi)$, and Sections 3.2–3.3
     analyze all three $\mathrm{GL}_2(\mathbb{R})$ canonical forms of $\mathcal{D}^*$ (diagonal,
     upper Jordan block, and rotation-scaling block).
   - *Resolution*: As proved in `SemidirectAlgebras.lean` (`isLieDerivation_semidirectLinearEnd_iff`)
     and `SemidirectGroups.lean` (`semidirectFlowMap_mul_iff_commute`), $\varphi_s$ is a group
     automorphism of $\mathbb{R} \ltimes_\rho \mathbb{R}^2$ if and only if $[\mathcal{D}^*,
     \theta] = 0$. On $R_2$ ($\theta = \mathrm{diag}(0, 1)$), $[\mathcal{D}^*, \theta] = 0$
     forces $\mathcal{D}^*$ to be diagonal, so Jordan and rotation-scaling matrices do not induce
     group automorphisms of $R_2$ (`not_forall_r2Group_flow_mul_rotScaleMat2` and
     `not_forall_r2Group_flow_mul_jordanMat2_zero` in `SemidirectGroups.lean`), whereas on
     $R_{3,1}$ ($\theta = I_2$) every $\mathcal{D}^* \in \mathfrak{gl}_2(\mathbb{R})$ commutes
     with $\theta$. Formalizing observability directly for the smooth drift flow
     `semidirectFlowMap` preserves all canonical-form results across every group while explicitly
     recording the $[\mathcal{D}^*, \theta] = 0$ automorphism equivalence.

3. **Compatibility condition for singular $\mathcal{D}^*$ fixed points on $R_2$ (Section 3.1.1,
   Equation (5), lines 384–388)**:
   - *Source statement*: When $\mathcal{D}^*$ is singular ($ad = bc$) with $a \ne 0$, lines 384–388
     state that $x = (-t\xi_1 - b y)/a$ solves the fixed-point system Equation (5)
     for every $y \in \mathbb{R}$.
   - *Resolution*: Substituting $x = (-t\xi_1 - b y)/a$ into the second equation
     $cx + dy + (e^t - 1)\xi_2 = 0$ yields $a(e^t - 1)\xi_2 = c t \xi_1$. In `SemidirectGroups.lean`,
     `r2Group_fixedPoint_singular_iff` proves the exact equivalence with this compatibility
     condition, and `r2Group_not_fixedPoint_singular_counterexample` constructs an explicit witness
     ($\mathcal{D}^* = \mathrm{diag}(1, 0)$, $\xi = (0, 1)$, $t = 1$) where no fixed point exists.

4. **Second-row kernel case when $\det B = 0$ (Section 3.2.3, lines 548–563) and subcase
   numbering (Section 3.2.5, Equation (13) vs. Proposition 3.9, lines 824–827 and 875)**:
   - *Source statement*: For $\det B = 0$ ($\alpha_1 \beta_2 = \alpha_2 \beta_1$), line 557 writes
     $K = G$ whenever $\alpha_1 = \alpha_2 = 0$; in Section 3.2.5, Equation (13)
     orders $\{x = 0\}$ second and $\{t = 0\}$ third, while Proposition 3.9 (line 875)
     refers to "cases 1, 2 and 4" for $\{G, \{t = 0\}, \{t = -\frac{\alpha_2}{\alpha_1}x\}\}$.
   - *Resolution*: When $\alpha_1 = \alpha_2 = 0$ and $(\beta_1, \beta_2) \ne (0, 0)$, the second
     row $\beta_1 t + \beta_2 x = 0$ determines a hyperplane kernel rather than $G$
     (`r2HomG1_ker_second_row_counterexample` in `ErrataCounterexamples.lean` shows
     `(r2HomG1 0 0 1 0).ker = r2SubgroupG3 ≠ ⊤`). `r2HomG1_ker_det_eq_zero` in
     `R2Observability.lean` covers both rows completely, and
     `r2Group_G1_case2_not_locallyObservable` proves non-local observability for all three
     non-observable kernel families $\{G, \{t = 0\}, \{t = -c x\}\}$.

5. **Nilpotent drift subcase in Remark 3.3 (Section 3.2.3, lines 657–663)**:
   - *Source statement*: For $K = \{x = 0\}$ and $\mathcal{D}^* = \begin{bmatrix} 0 & 1 \\ 0 & 0
     \end{bmatrix}$, lines 657–663 assume $\xi \ne 0$ and conclude $I = \{(0, 0, 0)\}$.
   - *Resolution*: The equation $y + t\xi_1 + \frac{s}{2}(e^t - 1)\xi_2 = 0$ for all $s \in
     \mathbb{R}$ forces $t = y = 0$ if and only if $\xi_2 \ne 0$; when $\xi_2 = 0$ and
     $\xi_1 \ne 0$, $I = \{(t, 0, -t\xi_1) : t \in \mathbb{R}\}$ is one-dimensional and not
     discrete. `r2Group_G1_remark_example` proves $I = \{1\} \iff \xi_2 \ne 0$, and
     `r2Group_G1_remark_nilpotent_counterexample` exhibits the explicit counterexample $\xi = (1, 0)$.

6. **Invariant-line condition for $K = \{(t, x, y) \in R_2 : t = -c x\}$ ($c \ne 0$) (Section 3.2.3,
   Proposition 3.2, lines 578–584; Section 3.2.5, Proposition 3.9, lines 883–887)**:
   - *Source statement*: For $K = \{(t, x, y) \in R_2 : t = -c x\}$ with $c \ne 0$, lines 578–584 and
     883–887 state that every trajectory starting in $K$ remains in $K$ and hence $(\mathcal{X},
     \pi_K)$ is never locally observable.
   - *Resolution*: Because $\dot{t} = 0$ and $\dot{x} = \mathcal{D}^*_{1,1} x + \mathcal{D}^*_{1,2}
     y + t \xi_1$, the line $\{t = x = 0\}$ is $\mathcal{D}^*$-invariant (and every trajectory
     starting in $\{t = x = 0\} \subseteq K$ remains in $\{t = x = 0\} \subseteq K$) whenever
     $\mathcal{D}^*_{1,2} = 0$ (in particular, whenever $[\mathcal{D}^*, \theta] = 0$), as proved
     in `r2Group_G1_case2_not_locallyObservable` in `R2Observability.lean`. For general
     $\mathcal{D}^* \in \mathfrak{gl}_2(\mathbb{R})$ with $\mathcal{D}^*_{1,2} \ne 0$, this fails:
     at $\mathcal{D}^* = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ and $\xi = (0, 1)$,
     `r2Group_G1_case2_line_kernel_counterexample` proves that $I = \{1\}$ and $(\mathcal{X},
     \pi_K)$ is both locally and globally observable on $R_2$.

7. **Kernel-stabilizer condition under $\mathrm{GL}_2(\mathbb{R})$ similarity (Section 3.2.2,
   Proposition 3.1; Section 3.2.3, Proposition 3.4; Section 3.2.4, Propositions 3.5–3.6;
   Section 3.2.5, Propositions 3.8 and 3.10; Sections 3.3.1 and 3.4.2–3.4.3)**:
   - *Source statement*: For $K = \{t = x = 0\}$ or $K = \{t = y = 0\}$, the preprint states that
     observability depends only on the $\mathrm{GL}_2(\mathbb{R})$-conjugacy class
     $[\mathcal{D}^*]$.
   - *Resolution*: Conjugating $\mathcal{D}^*$ by $P \in \mathrm{GL}_2(\mathbb{R})$ (with
     $P \mathcal{D}^* P^{-1}$ in diagonal or upper-Jordan form) preserves the observability
     dichotomy whenever $P^{-1}$ maps the invariant eigenvector/line of the canonical form into
     $\ker h \cap \{t = 0\}$ (specifically, $(P^{-1})_{1,2} = 0$ in the diagonal case or
     $(P^{-1})_{1,1} \ne 0$ in the Jordan case for $K = \{t = x = 0\}$, and $(P^{-1})_{2,1} = 0$
     for $K = \{t = y = 0\}$, as holds whenever $\mathcal{D}^*$ is already in canonical form
     $P = I$ or $P$ comes from a Lie automorphism preserving $\ker h$). For general $P \in
     \mathrm{GL}_2(\mathbb{R})$ rotating eigenspaces off the kernel line, the dichotomy flips:
     for $\mathcal{D}^* = \begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix} = P^{-1}\mathrm{diag}(2, 0)P$
     with $P = \begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$,
     `r2Group_G1_case1_mixed_eigenbasis_counterexample` (`ErrataCounterexamples.lean`) proves
     $(\mathcal{X}, \pi_K)$ is locally and globally observable on both $\{t = x = 0\}$ and
     $\{t = y = 0\}$. `R2Observability.lean` and `Solvable3DObservability.lean` prove the exact
     statements with the explicit $P^{-1}$ kernel-stabilizer conditions.

8. **Target subgroup formula for $G_3 \le R_{3,\lambda}$ (Section 3.4.3, line 1046)**:
   - *Source statement*: For $G_3 = \mathbb{R} \times \{0\} \times \mathbb{R} \le R_{3,\lambda}$,
     line 1046 writes $h(t, x, y) = (\lambda^{-1} t, \beta_2 x, 0)$.
   - *Resolution*: That literal formula maps into $G_2 = \mathbb{R} \times \mathbb{R} \times \{0\}$
     rather than $G_3$ and is not a homomorphism for $\lambda \ne 1$
     (`r3LambdaHomG3_source_formula_counterexample` in `ErrataCounterexamples.lean` verifies both
     failures at $\lambda = 1/2, \beta_2 = 1$). In `Solvable3DObservability.lean`, both valid
     continuous homomorphism families into $G_3$ are formalized:
     - the coordinate-swap repair $h_2(t, x, y) = (\lambda^{-1} t, 0, \beta_2 x)$ for $\lambda \ne 0$
       (`r3LambdaHomG3'`, obtained by composing `r3LambdaHomG2` with the isomorphism
       $G_2 \simeq^* \mathrm{Aff}^+_2(\mathbb{R}) \simeq^* G_3$ of line 1015, `r3LambdaHomG3'_eq_comp`),
       whose kernel is $\{(t, x, y) \in R_{3,\lambda} : t = x = 0\}$ (`r3LambdaSubgroupG6`) for
       $\beta_2 \ne 0$ and $\{t = 0\}$ (`r3LambdaSubgroupG1`) for $\beta_2 = 0$, matching the
       $G_2$-case kernel classification cited in line 1046; and
     - the direct homomorphism $h_1(t, x, y) = (t, 0, \beta_3 y)$ (`r3LambdaHomG3`, valid for all
       $\lambda \in \mathbb{R}$), whose kernel is $\{(t, x, y) \in R_{3,\lambda} : t = y = 0\}$
       (`r3LambdaSubgroupG5`) for $\beta_3 \ne 0$ and $\{t = 0\}$ (`r3LambdaSubgroupG1`) for
       $\beta_3 = 0$.
     `r3LambdaGroup_observability` proves the complete local and global observability
     classification for both $G_5$ and $G_6$.

## Source & Attribution

- **Title**: *Observability on the classes of non-nilpotent solvable three-dimensional Lie groups*
- **Author(s)**: Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
- **Copyright**: Copyright © 2025 Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.19899 (`arXiv:2503.19899v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2503_19899` and compile with zero `sorry`s
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building directly on
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`LieGroup`, `LieAlgebra.SemiDirectSum`,
`NormedSpace.exp`, `Matrix.IsObservable`, and `Matrix.linearVariationOfConstants`). Where the
preprint contains statement discrepancies (such as missing compatibility or kernel-stabilizer
hypotheses in Section 3, or a target-subgroup misprint in Section 3.4.3), both the exact corrected
equivalences and compiling counterexamples are formalized and documented in
`## Formalization Notes`.

## Module Structure

| Module | Paper Section | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2503_19899/EuclideanControl.lean` | Section 1 | Continuous-time Euclidean linear control systems $\Sigma_{\mathbb{R}^n}$, state indistinguishability, equivalence classes $I(x) = x + I(0)$, and Kalman observability matrix rank |
| `Papers/arxiv_2503_19899/LieObservability.lean` | Sections 1–2 | Linear flows on finite-dimensional real Lie groups, infinitesimal derivations $d(\varphi_t)_e = e^{t\mathcal{D}}$, right-coset projections, local/global observability, $I^+ = I$, and Ayala–Hacibekiroglu criteria |
| `Papers/arxiv_2503_19899/LieConjugation.lean` | Section 2 | Equal-kernel invariance, $\pi$-conjugation invariance of local and global observability, and one-dimensional benchmarks on `Multiplicative ℝ` modulo `ℤ` |
| `Papers/arxiv_2503_19899/SemidirectAlgebras.lean` | Section 3 | Planar $2 \times 2$ canonical forms, closed-form matrix exponentials, $\mathrm{GL}_2(\mathbb{R})$ similarity invariants, $\mathfrak{r}_2(\mathbb{R})$, the five Onishchik–Vinberg non-nilpotent solvable 3D Lie algebras, and Lie derivation classification |
| `Papers/arxiv_2503_19899/SemidirectGroups.lean` | Sections 3–3.1 | Simply connected semidirect-product Lie groups $R_2, R_3, R_{3,\lambda}, R'_{3,\lambda}, E$, exponential cocycle $\Lambda_t^\theta$, integral operator $F_s$, linear drift flows, automorphism criterion, and fixed-point systems |
| `Papers/arxiv_2503_19899/SemidirectObservability.lean` | Section 3 | Fiber-level observability reductions, $t = 0$ subgroup criteria, $\mathrm{GL}_2(\mathbb{R})$ conjugation transport, and invariant-line non-observability criteria for semidirect drift flows |
| `Papers/arxiv_2503_19899/R2Observability.lean` | Subsection 3.2 | Simply connected subgroups $G_1, \dots, G_6$ of $R_2$, continuous group homomorphism classifications, kernels, and complete local/global observability theorems |
| `Papers/arxiv_2503_19899/Solvable3DObservability.lean` | Subsections 3.3–3.5 | Simply connected subgroups, homomorphisms, kernels, and local/global observability theorems for $R_3$, $R_{3,\lambda}$, $R'_{3,\lambda}$, and $E$ |
| `Papers/arxiv_2503_19899/ErrataCounterexamples.lean` | Sections 2–3 | Explicit counterexample theorems on genuine Lie group carriers for all source discrepancies documented in `## Formalization Notes` |

## Main Formalized Results

- **Section 1 (Euclidean linear control systems)**:
  - `euclideanControlTrajectory_eq_exp_mulVec` & `hasDerivAt_euclideanControlTrajectory`: variation-of-constants trajectory $\phi^u_t(x_0) = e^{tA}(x_0 + \int_0^t e^{-\tau A} B u(\tau)\,d\tau)$ and Cauchy problem $\dot{x} = Ax + Bu$.
  - `linearIndistinguishable_iff_forall_output_eq`: equivalence between $(C e^{tA})(x_1 - x_0) = 0$ for all $t \ge 0$ and identical outputs across all interval-integrable controls.
  - `equivalence_linearIndistinguishable`, `coe_indistinguishableOriginSubmodule_eq_iInter`, `indistinguishableOriginSubmodule_eq_iInf_ker_fin`, `indistinguishableClass_eq_image_add`: equivalence structure, $I(0) = \bigcap_{t \ge 0} \ker(C e^{tA}) = \bigcap_{k=0}^{n-1} \ker(C A^k)$, and $I(x) = x + I(0)$.
  - `isEuclideanObservable_iff_observabilityMatrix_rank`: Kalman rank criterion.
- **Section 2 (General Lie group observability & conjugation invariance)**:
  - `LinearFlow.derivation` & `LinearFlow.lieMap_eq_exp_smul_derivation`: infinitesimal Lie derivation $\mathcal{D}$ with $d(\varphi_t)_e = e^{t\mathcal{D}}$.
  - `LinearFlow.forwardIndistinguishableSubgroup_eq_indistinguishableSubgroup`, `LinearFlow.isLocallyObservable_iff_discreteTopology`, `LinearFlow.isLocallyObservable_iff_lieSubalgebra_eq_bot`, `LinearFlow.isObservable_iff_discreteTopology_and_fixedSubgroup_inf_eq_bot`: equality $I^+ = I$ and the Ayala–Hacibekiroglu characterizations.
  - `LinearFlow.isObservable_ker_iff_of_ker_eq`, `isObservable_ker_iff_of_isPiConjugated`, `isLocallyObservable_ker_iff_of_isPiConjugated`, `discreteTopology_indistinguishableSubgroup_ker_iff_of_isPiConjugated`, `fixedSubgroup_inf_ker_eq_bot_iff_of_isPiConjugated`: kernel and $\pi$-conjugation invariance.
- **Section 3 (Non-nilpotent solvable 3D Lie groups)**:
  - `instIsSolvableSemidirectLieAlg3D`, `not_isNilpotent_r2LieAlg`–`not_isNilpotent_eLieAlg`, `existsUnique_semidirectLieDerivation`: solvability, non-nilpotency, and Lie derivation classification $[\mathcal{D}^*, \theta] = 0$ across $\mathfrak{r}_2, \mathfrak{r}_3, \mathfrak{r}_{3,\lambda}, \mathfrak{r}'_{3,\lambda}, \mathfrak{e}$.
  - `semidirectFlowMap_add`, `contMDiff_semidirectFlowMap`, `hasDerivAt_semidirectFlowMap`, `semidirectFlowMap_mul_iff_commute`, `r2Group_fixedPoint_iff_of_det_ne_zero`, `r2Group_fixedPoint_singular_iff`: drift flows, automorphism criterion, and nonsingular/singular fixed-point formulas.
  - `r2Group_G1_case1_observability`, `r2Group_G1_case2_not_locallyObservable`, `r2Group_G1_remark_example`, `r2Group_G2_observability`, `r2Group_G3_G4_G5_G6_observability`: complete observability classification on $R_2$.
  - `r3Group_observability`, `r3LambdaGroup_observability`, `r3LambdaPrimeGroup_not_locallyObservable`, `eGroup_not_locallyObservable`: complete observability classification on $R_3$, $R_{3,\lambda}$, $R'_{3,\lambda}$, and $E$.
