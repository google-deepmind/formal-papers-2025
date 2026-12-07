# Optimal Recovery Problems for Operators on Classes of $L$-Space Valued Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2508.18747v1` inside `namespace Papers.arxiv_2508_18747`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or conditional hypotheses.

## Formalization Notes

The notes below record statement discrepancies and formalization notes identified while formalizing the compiled LaTeX source `output.tex` (`arXiv:2508.18747v1`) under standard Lean axioms inside `namespace Papers.arxiv_2508_18747`.

---

### 1. Normalization Factor in the Optimal Recovery Method of Theorem 5 (`arXiv:2508.18747v1`, Section 4.3, `output.tex:593`)

- **Source statement**: In Theorem 5 (`output.tex:584-595`), for the information operator
  $$I(f) = \left(\frac{\Lambda_1(f \cdot \chi_1)}{\varphi(\chi_1)}, \dots, \frac{\Lambda_n(f \cdot \chi_n)}{\varphi(\chi_n)}\right)$$
  from equation (7) (`output.tex:98`), line 593 writes the optimal recovery method as
  $$\Phi^*(I(f)) = \varphi(\chi_{i^*})\,\Lambda_{i^*}(\chi_{i^*} f).$$
- **Note**: Because the $i^*$-th coordinate of $I(f)$ is already normalized as $\varphi(\chi_{i^*})^{-1}\Lambda_{i^*}(\chi_{i^*} f)$ (as reflected in the single-measurement bound of Theorem 2 and specialized accurately in Corollary 3, `output.tex:620`), the intended optimal method is the coordinate projection $\Phi^*(y) = y_{i^*} = \varphi(\chi_{i^*})^{-1}\Lambda_{i^*}(\chi_{i^*} f)$ rather than multiplication by $\varphi(\chi_{i^*})$. When $\varphi(\chi_{i^*}) \neq 1$, multiplying either $\Lambda_{i^*}(\chi_{i^*} f)$ or $(I(f))_{i^*}$ by $\varphi(\chi_{i^*})$ scales constant functions $f \equiv c \in H^\omega(T, \mathbb{R})$ by $\varphi(\chi_{i^*})^2 \neq 1$ or $\varphi(\chi_{i^*}) \neq 1$, causing the worst-case recovery error over $H^\omega(T, \mathbb{R})$ to diverge to $\infty$.
- **Counterexample & amended statement (`PointwiseRecovery.lean`)**:
  - `erratum1_literal_formula_fails` verifies on $T = [0, 1]$ with Lebesgue measure $\mu$, $X = Y = \mathbb{R}$, $n = 1$, $\omega(r) = r$ (`ModulusOfContinuity.id`), $t_0 = 0$, $\chi_0 \equiv 2$, $\varphi(u) = \int_T u\,d\mu$, and $\Lambda_0(f) = \int_T f\,d\mu$ that every hypothesis of Theorem 5 holds with exact optimal recovery error $1/2$ (`ENNReal.ofReal (1 / 2)`), whereas both $\Phi(y) = \varphi(\chi_0)\,y_0$ and $f \mapsto \varphi(\chi_0)\,\Lambda_0(\chi_0 f)$ have worst-case recovery error $\infty$ (`= ⊤`) and fail optimality.
  - `isOptimalRecoveryMethod_pointEval_of_compat` and `isOptimalRecoveryMethod_pointEval_of_n_eq_one` establish optimality of the coordinate projection `fun y ↦ y iStar` (`(I(f))_{i^*} = (φ (χ iStar))⁻¹ • Λ iStar ((χ iStar).smulFun f)`).

---

### 2. Multi-Measurement Compatibility for $n \ge 2$ in Theorem 5 and Corollary 3 (`arXiv:2508.18747v1`, Section 4.3, `output.tex:591, 618`)

- **Source statement**: Theorem 5 (`output.tex:584-595`) and Corollary 3 (`output.tex:605-623`) state that for arbitrary $n \ge 1$ non-negative weights $\chi_1, \dots, \chi_n$ (respectively compact sets $Q_1, \dots, Q_n$ of positive measure), the upper bounds in equation (19) (`output.tex:586-590`) and equation (20) (`output.tex:613-617`) hold with equality whenever $X$ is isotropic and the single-index assumptions hold at a minimizing index $i^*$.
- **Note**: In the proof of Theorem 5 (`output.tex:597-602`), the test pair $f = \psi_+^{\chi_{i^*}} x + \psi_-^{\chi_{i^*}} x'$ and $g = \psi_+^{\chi_{i^*}} x' + \psi_-^{\chi_{i^*}} x$ is constructed solely from the $i^*$-th centered profile $\psi^{\chi_{i^*}}$. Applying Lemma 6 to the full $n$-tuple $I = (I_1, \dots, I_n)$ requires $I_j(f) = I_j(g)$ for *all* $j \in \{1, \dots, n\}$, whereas $\chi_{i^*}$-averaging only guarantees $I_{i^*}(f) = I_{i^*}(g) = 0$. When $n \ge 2$ and the measurement sets overlap asymmetrically, linear combinations of two measurements can strictly beat every single measurement.
- **Counterexamples & amended statements (`PointwiseRecovery.lean`)**:
  - `erratum2_corollary3_strict_ineq_n_two` constructs $T = [0, 1]$ with Lebesgue measure, $X = \mathbb{R}$, $P = \mathrm{id}$, $\omega(r) = r$, $t_0 = 0$, $n = 2$, $Q_0 = [0, 1]$, and $Q_1 = [1/2, 1]$. Every standing assumption of Corollary 3 holds with unique minimizer $i^* = 0$ and $\min_{i \in \{0, 1\}} \mu(Q_i)^{-1} \int_{Q_i} |s|\,ds = \min(1/2, 3/4) = 1/2$, yet the recovery method $\Phi(y_0, y_1) = 2 y_0 - y_1 = 2 \int_0^{1/2} f(s)\,ds$ achieves worst-case error at most $1/4 < 1/2$, so $\mathcal{E} \le 1/4 < 1/2$ and coordinate projection $y \mapsto y_0$ is not optimal.
  - `erratum2_theorem5_strict_ineq_n_two` packages the corresponding $n = 2$ strict inequality for Theorem 5.
  - Unconditional upper bounds for all $n \ge 1$ are proved in `optimalRecoveryError_pointEval_le` and `optimalRecoveryError_meanValue_le`. Exact equality and optimality of coordinate projection are proved unconditionally for $n = 1$ (`optimalRecoveryError_pointEval_eq_of_n_eq_one`, `corollary3_eq_of_n_eq_one`) and for general $n \ge 1$ under multi-measurement centering compatibility (`optimalRecoveryError_pointEval_eq_of_compat`, `corollary3_eq_of_compat`), with a concrete $n = 2$ non-vacuity check on $Q_0 = [0, 1/2], Q_1 = [1/2, 1]$ at $t_0 = 1/2$ in `corollary3_compat_nonvacuous_n_two`.

---

### 3. Non-Isotropy of the Non-Convex Hyperspace $\Omega(X)$ vs. Isotropy of $\Omega_{\mathrm{conv}}(X)$ (`arXiv:2508.18747v1`, Section 2.1, `output.tex:168`)

- **Source statement**: Section 2.1 (`output.tex:168-169`) lists both the space $\Omega(X)$ of non-empty compact subsets of a separable Banach space $X$ with the Hausdorff metric and the subspace $\Omega_{\mathrm{conv}}(X)$ of convex compact subsets as examples of $L$-spaces, followed by *"All $L$-spaces mentioned above are isotropic."*
- **Note**: Minkowski addition on $\Omega(X)$ satisfies semi-isotropy $h_H(A + C, B + C) \le h_H(A, B)$, making $\Omega(X)$ an $L$-space, but translation invariance $h_H(A + C, B + C) = h_H(A, B)$ fails once $C$ can convexify non-convex sets: for $A = \{0, 2\}$, $B = [0, 2]$, and $C = [0, 2]$ in $\Omega(\mathbb{R})$, one has $A + C = [0, 4] = B + C$ so $h_H(A + C, B + C) = 0$, whereas $h_H(A, B) = 1$. By contrast, on $\Omega_{\mathrm{conv}}(X)$ Rådström's cancellation theorem ensures full isotropy.
- **Counterexample & positive theorems (`Examples.lean`)**:
  - `nonemptyCompacts_isLSpace` proves that `TopologicalSpace.NonemptyCompacts E` is an $L$-space for every separable normed space $E$, and `convexHullConvexifyingOperator` equips finite-dimensional `NonemptyCompacts E` with the closed-convex-hull convexifying operator onto $\Omega_{\mathrm{conv}}(E)$.
  - `not_isIsotropicLSpace_nonemptyCompacts_real` refutes `IsIsotropicLSpace (TopologicalSpace.NonemptyCompacts ℝ)` via $A = \{0, 2\}$ and $B = C = [0, 2]$.
  - `convexBody_dist_add_right` and `convexBody_isIsotropicLSpace` prove Rådström cancellation and `IsIsotropicLSpace (ConvexBody E)` for every separable real normed space $E$.

---

### 4. Continuity of Scalar Multiplication in $L$-Spaces (`arXiv:2508.18747v1`, Section 2.1, `output.tex:146-154`)

- **Source statement**: Definition 3 (`output.tex:146-154`) defines an $L$-space as a complete separable semilinear metric space satisfying $h_X(\alpha x, \alpha y) = |\alpha|\,h_X(x, y)$ and $h_X(x + z, y + z) \le h_X(x, y)$. Later arguments (e.g., `output.tex:86-88, 388`) form pointwise scalar products $t \mapsto u(t) x \in B(T, X)$ for arbitrary $u \in B(T, \mathbb{R})$ and $x \in X$ (not necessarily convex).
- **Note**: For convex $x \in X^{\mathrm{c}}$ (or invertible $x \in X^{\mathrm{inv}} \cap X^{\mathrm{c}}$ via Lemma 5), $|\alpha - \beta|\,h_X(x, \theta) = h_X(\alpha x, \beta x)$ makes $\alpha \mapsto \alpha x$ Lipschitz automatically. For general non-convex elements $x \notin X^{\mathrm{c}}$, however, the algebraic semilinear axioms plus $h_X(\alpha x, \alpha y) = |\alpha|\,h_X(x, y)$ and $h_X(x + z, y + z) = h_X(x, y)$ do not forbid discontinuous group homomorphisms of $(\mathbb{R}^\times, \cdot)$ acting by rotations: twisting scalar multiplication on $\mathbb{C}$ by $\alpha \odot z = \alpha\,e^{i \pi \xi(\ln |\alpha|)} z$ for $\alpha \neq 0$ (and $0 \odot z = 0$) for a discontinuous $\mathbb{Q}$-linear map $\xi : \mathbb{R} \to \mathbb{R}$ preserves completeness, separability, translation invariance, and $h(\alpha \odot x, \alpha \odot y) = |\alpha|\,h(x, y)$ while making $\alpha \mapsto \alpha \odot 1$ discontinuous, so $t \mapsto u(t) \odot x$ need not be Borel measurable.
- **Counterexample & formalization choice (`Defs.lean`, `Examples.lean`)**:
  - `TwistedComplex` (`TwistedComplex.twistedFactor`) and `not_continuousSMul_twistedComplex` construct this discontinuous-rotation example on $\mathbb{C}$ (using a $\mathbb{Q}$-linear functional separating $1$ and $\sqrt{2}$) and verify every algebraic and metric $L$-space axiom together with failure of `ContinuousSMul ℝ TwistedComplex`.
  - `IsLSpace X` in `Defs.lean` includes `[ContinuousSMul ℝ X]` alongside completeness, separability, homogeneity, and semi-isotropy; all intended $L$-space models in the paper (`NormedAddCommGroup`, `NonnegMaxSpace`, `TopologicalSpace.NonemptyCompacts E`, `ConvexBody E`) satisfy `ContinuousSMul ℝ` (`Examples.lean`).

---

### 5. Formalization Notes on Generality and Proof Details

- **Relaxing isotropy to semi-isotropy (`IsLSpace X`)**: Several results stated in `arXiv:2508.18747v1` under `IsIsotropicLSpace X` — including Lemma 2 (`ConvexifyingOperator.map_invElem`), Lemma 5 (`signedLift_hoelder_and_lIntegral`), Theorem 2 (`sSup_measuring_device_deviation_eq`), Theorem 3 (`sSup_dual_measuring_device_deviation_eq`), Corollaries 1–3, Theorem 5, and Theorem 6 — already hold in any $L$-space (`[IsLSpace X]`, just as Lemmas 3–4 and Theorem 4 do) because semi-isotropy $h_X(x + z, y + z) \le h_X(x, y)$ gives opposite inequalities upon adding $z'$ when $z + z' = 0$, and $P(X) = X^{\mathrm{c}}$ is always isotropic on convex elements (`dist_smul_of_isConvexElem_eq`).
- **Interior ball centers and flat moduli of continuity in Theorem 6 (`UniformRecovery.lean`)**:
  - In Theorem 6 (`output.tex:627-666`), requiring closed balls $B_i = \overline{B}(x_i, \varepsilon) \subset T$ for all sufficiently small $\varepsilon > 0$ is equivalent to $x_i \in \mathrm{int}(T)$ (`exists_pos_closedBall_subset_iff_forall_mem_interior`); moreover, compactness of $T \subset \mathbb{R}^d$ ($d \ge 1$) with $x_i \in \mathrm{int}(T)$ suffices without needing convexity of $T$.
  - Line 658 of `output.tex` remarks that $\{r(\overline{x}, s) : \psi(s) = 0\}$ has *exactly two* radii in $(R - \varepsilon, R + 3\varepsilon)$, which assumes $\omega$ is strictly increasing on $[R - \varepsilon, R + \varepsilon]$. To cover all moduli of continuity (including constant or piecewise-flat $\omega$), `exists_radialProfilePhi_eq_ballAvg` selects a root $\overline{R} \in [R + \varepsilon, R + 3\varepsilon]$ directly via the intermediate value theorem; `truncatedRadialPsi_mem_hoelderClass` and `setIntegral_closedBall_truncatedRadialPsi_eq_zero` then hold for every `ModulusOfContinuity`.

## Source & Attribution

- **Title**: *Some optimal recovery problems for operators on classes of $L$-space valued functions*
- **Author(s)**: V. Babenko, V. Kolesnyk, O. Kovalenko
- **Copyright**: Copyright © 2025 V. Babenko, V. Kolesnyk, O. Kovalenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.18747 (`arXiv:2508.18747v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, examples, lemmas, theorems, and corollaries of the compiled preprint (`output.tex`, `arXiv:2508.18747v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 & Section 4.1 — Optimal recovery framework**: worst-case recovery error `recoveryError`, optimal recovery error `optimalRecoveryError`, optimality predicate `IsOptimalRecoveryMethod`, and the diameter-type lower bound `half_edist_le_optimalRecoveryError` / `ofReal_half_dist_le_optimalRecoveryError` (Lemma 6).
- **Section 2.1 — Semilinear spaces, $L$-spaces, and concrete hyperspace examples**: `IsSemilinearSpace`, `IsConvexElem`, `IsLSpace`, `IsIsotropicLSpace`, separable normed modules, the non-isotropic max-space `NonnegMaxSpace` on $[0, \infty)$, the Hausdorff hyperspace `TopologicalSpace.NonemptyCompacts E` (`nonemptyCompacts_isLSpace`) with `convexHullConvexifyingOperator`, and the isotropic convex-body hyperspace `ConvexBody E` (`convexBody_isIsotropicLSpace`) via Rådström cancellation (`convexBody_dist_add_right`).
- **Section 2.2 — Measurable functions and Egorov's theorem**: distance-measurability `IsDistMeasurable` ($M(T, X)$), equivalence with Borel measurability on separable metric spaces (`isDistMeasurable_iff_measurable`), Egorov's theorem (`egorov_distMeasurable`, Theorem 1), and pointwise approximation by simple functions (`exists_simple_tendsto_ae_of_isDistMeasurable`, Lemma 1).
- **Sections 2.3–2.4 — Convexifying operators, invertible elements, signed lifts, and $L$-space Lebesgue integration**: `ConvexifyingOperator` (Remark 3 and Lemma 2), `IsInvertibleElem` and `invElem` (Lemmas 3–4), `ModulusOfContinuity`, `hoelderClass` ($H^\omega(T, X)$), simple $L$-space integration `simpleLIntegral`, bounded measurable maps `BoundedMeasurableFun T X` ($B(T, X)$), the $L$-space Lebesgue integral `lIntegral` and `setLIntegral` with Properties 1–4, agreement with Mathlib's Bochner integral (`lIntegral_id_eq_integral`), and the signed-lift regularity and integral formula (`signedLift_hoelder_and_lIntegral`, Lemma 5).
- **Section 2.5 — Operators of $(\lambda, \varphi)$-type**: `IsPosHomogeneous`, `IsHomogeneousLipschitz`, `IsMonotoneFunctional`, `IsLambdaPhiOperator`, the integral $(P, \varphi)$-operator (`isLambdaPhiOperator_setLIntegral`, Example 1), and the non-additive monotone-norm $(\lambda, \varphi)$-operator (`isLambdaPhiOperator_monotoneNormOp`, `not_additive_monotoneNormOp`, `not_additive_supSeminorm_Icc`, Example 2).
- **Section 3 — Single-measurement and dual zero-measurement deviation**: $\lambda$-extremal sequences `IsLambdaExtremalSeq`, exact single-measurement deviation on $H^\omega(T, X)$ (`measuring_device_deviation_le`, `sSup_measuring_device_deviation_eq`, Theorem 2), $\chi$-averaging functionals `IsChiAveraging`, the dual extremal set `dualExtremalSet`, exact zero-measurement deviation (`sSup_dual_measuring_device_deviation_eq`, Theorem 3), and the integral and dual Ostrowski inequalities (`sSup_ostrowski_setLIntegral_eq`, Corollary 1; `sSup_dual_ostrowski_setLIntegral_eq`, Corollary 2).
- **Sections 4.2–4.4 — Optimal recovery of integrals, pointwise values, and convexifying operators**:
  - **Theorem 4** (`optimalRecoveryError_integral_eq`, `isOptimalRecoveryMethod_integralRecoveryMethod`): exact optimal recovery of $\int_Q f\,d\mu$ from samples $(P(f(x_1)), \dots, P(f(x_n)))$ via Voronoi quadrature `integralRecoveryMethod`.
  - **Theorem 5 & Corollary 3** (`optimalRecoveryError_pointEval_le`, `optimalRecoveryError_pointEval_eq_of_compat`, `optimalRecoveryError_pointEval_eq_of_n_eq_one`, `optimalRecoveryError_meanValue_le`, `corollary3_eq_of_compat`, `corollary3_eq_of_n_eq_one`): unconditional upper bounds for all $n \ge 1$, exact optimal recovery for $n = 1$ and under multi-measurement centering compatibility for $n \ge 2$, and concrete counterexamples for the unnormalized formula and incompatible $n = 2$ families (see `## Formalization Notes`).
  - **Theorem 6** (`optimalRecoveryError_uniformRecovery_le`, `optimalRecoveryError_uniformRecovery_eq_of_separation`, `isOptimalRecoveryMethod_uniformRecoveryMethod_of_separation`, `exists_small_radius_optimal_uniformRecovery`): radial monotonicity of Euclidean ball averages in $\mathbb{R}^d$ (`ballAvg_mono_of_norm_le`) and small-radius exact optimal uniform recovery of $P$ on compact $T \subset \mathbb{R}^d$ from ball averages via piecewise Voronoi recovery `uniformRecoveryMethod`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2508_18747/Defs.lean` | Optimal recovery framework (Lemma 6), semilinear/$L$-spaces, convexifying operators, invertible elements (Lemmas 2–4), signed lifts, $H^\omega(T, X)$ |
| `Papers/arxiv_2508_18747/FunctionSpaces.lean` | $M(T, X)$, $B(T, X)$, $(\lambda, \varphi)$-operators, measurable disjoint Voronoi partitions |
| `Papers/arxiv_2508_18747/SimpleIntegration.lean` | Egorov's theorem (Theorem 1), simple-function approximation (Lemma 1), `simpleLIntegral` |
| `Papers/arxiv_2508_18747/Integration.lean` | `lIntegral` / `setLIntegral`, Properties 1–4, Bochner bridge, Lemma 5, Example 1 |
| `Papers/arxiv_2508_18747/Deviation.lean` | $\lambda$-extremal sequences and single-measurement deviation (Theorem 2) |
| `Papers/arxiv_2508_18747/DualDeviation.lean` | $\chi$-averaging functionals, $\tilde{X}$, and dual zero-measurement deviation (Theorem 3) |
| `Papers/arxiv_2508_18747/Examples.lean` | `NonnegMaxSpace`, $\Omega(E)$, $\Omega_{\mathrm{conv}}(E)$ (Rådström isotropy), `TwistedComplex`, monotone-norm $(\lambda, \varphi)$-operators (Example 2) |
| `Papers/arxiv_2508_18747/PointwiseRecovery.lean` | Corollaries 1–2, Theorem 4, Theorem 5, Corollary 3, multi-measurement counterexamples and non-vacuity |
| `Papers/arxiv_2508_18747/RadialMonotonicity.lean` | Orthogonal reflections and radial monotonicity of Euclidean ball averages in $\mathbb{R}^d$ |
| `Papers/arxiv_2508_18747/UniformRecovery.lean` | Subtype Lebesgue measure, radial extremal profile $\Psi$, and Theorem 6 |
| `## Formalization Notes` | Statement discrepancies, formalization notes, and counterexample references for `arXiv:2508.18747v1` |
