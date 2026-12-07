# Boundary Value Problem of Magnetically Insulated Diode (`arXiv:2505.02155`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below refer exclusively to compiled LaTeX in `sidsin1251arxivNEW.tex` (`arXiv:2505.02155`). Every discrepancy is paired with a compiling counterexample on genuine mathematical carriers in `Papers/arxiv_2505_02155/Errata.lean` (plus `EffectivePotentialRegimes.lean` and `DiodeIVPExistence.lean`) and a amended theorem in the corresponding module.

### 1. Sign of $\gamma$ in Proposition 3.1 (Section 3, line 186)

- **Compiled source statement**: Under `IsDiodeIVPSol` ($u(0) = 1$, $u'(0) = 0$, $v(0) = 0$, $v'(0) = \beta$), Proposition 3.1 states that $\theta = u^2 - 1 - v^2$ satisfies
  $$\theta'' = j_x \left(6\sqrt{\theta} + \frac{2}{\sqrt{\theta}} - 4\gamma\right), \qquad \gamma = -\frac{1}{2 j_x}\beta^2.$$
- **Note**: Differentiating $(u')^2 - (v')^2 - 2 j_x \sqrt{\theta}$ on $(0, \varepsilon)$ shows $(u')^2 - (v')^2 = 2 j_x \sqrt{\theta} - \beta^2$, which makes $\theta'' = 2((u')^2 - (v')^2) + 2 j_x (u^2 - v^2)/\sqrt{\theta}$ equal to $j_x(6\sqrt{\theta} + 2/\sqrt{\theta} - 4\gamma)$ with $\gamma = +\beta^2 / (2 j_x)$ rather than $-\beta^2 / (2 j_x)$. For any $j_x > 0$ and $\beta \neq 0$, the printed right-hand side exceeds $\theta''(x)$ by $4\beta^2 > 0$ at every $x \in (0, \varepsilon)$.
- **Counterexample and formalization**:
  - General refutation and concrete $j_x = 1, \beta = 1$ witness: `erratum_gamma_sign_diff`, `erratum_gamma_sign_refutation` (`Errata.lean`), and `exists_erratum_gamma_sign_witness` (`DiodeIVPExistence.lean`).
  - Amended statement: `effectivePotential_properties` (`DiodeSystem.lean`) and `exists_isDiodeIVPSol` (`DiodeIVPExistence.lean`).

### 2. Constant Term $+4\beta^2$ in the First-Order Effective Potential ODE (Section 3, line 222)

- **Compiled source statement**: Section 3 (*Insulated case*) displays
  $$(\theta')^2 = k \theta + 8 j_x \theta^{3/2} + 8 j_x \theta^{1/2} + 4\beta^2, \qquad \theta(0) = 0,$$
  with integration constant $k$.
- **Note**: Because any `IsDiodeIVPSol` satisfies $\theta(0) = \theta'(0) = 0$ (Proposition 3.1), evaluating $(\theta')^2$ at $x = 0$ gives $0$, whereas the displayed right-hand side evaluates to $4\beta^2 > 0$ for every $\beta > 0$ and every $k \in \mathbb{R}$. Integrating $\theta'' = j_x(6\sqrt{\theta} + 2/\sqrt{\theta} - 4\gamma)$ with $\gamma = \beta^2 / (2 j_x)$ yields $(\theta')^2 = 8 j_x \theta^{3/2} - 4\beta^2 \theta + 8 j_x \sqrt{\theta}$ (so $-4\beta^2$ multiplies $\theta$ rather than appearing as a constant $+4\beta^2$, and the same sign/factor applies to the steady-state cubic at $\theta' = 0$).
- **Counterexample and formalization**:
  - Endpoint & neighborhood refutations and concrete witness: `erratum_first_order_at_zero`, `erratum_first_order_diff_on_Ioo`, `erratum_first_order_near_zero_refutation` (`Errata.lean`), and `exists_erratum_first_order_witness` (`DiodeIVPExistence.lean`).
  - Repaired conserved first integral: `effectivePotential_properties` (`DiodeSystem.lean`).

### 3. Case 3 ($\gamma > 2$) Periodic Extension vs. Global Positive Solution in Theorem 3.1 (Section 3, lines 191–201)

- **Compiled source statement**: Theorem 3.1 asserts that for every $\gamma \in \mathbb{R}$ there exists a unique solution on $[0, \infty)$ of Eq. (3), while Case 3 ($\gamma > 2$) states $D \in C^1[0, a] \cap C^2(0, a]$ can be extended periodically.
- **Note**: For $\gamma > 2$, the turning-point quadrature time $a = \mathtt{case3HalfPeriod}(j_x, \gamma)$ is finite, with $D(a) = y_1(\gamma)^2 > 0$ and $D'(a^-) = 0$. The $2a$-periodic extension $D_{\mathrm{ext}}$ vanishes at $x = 2 n a$ ($n \in \mathbb{Z}$), where $D_{\mathrm{ext}} \in C^1(\mathbb{R})$ and $D_{\mathrm{ext}} \in C^2(\mathbb{R} \setminus \{2 n a : n \in \mathbb{Z}\})$, so it is neither strictly positive nor twice differentiable across $x = 2 n a$ (where $2 / \sqrt{D_{\mathrm{ext}}} \to +\infty$). In particular, no global positive `IsEffectivePotentialIVP` solution exists on $[0, \infty)$ when $\gamma > 2$.
- **Counterexample and formalization**:
  - Nonexistence proof on `[0, ∞)`: `not_isEffectivePotentialIVP_of_two_lt` (`EffectivePotentialRegimes.lean`).
  - Repaired bounded turning-point uniqueness/existence and `2a`-periodic `C^1` extension: `case3_effectivePotential_exists`, `eqOn_Icc_of_isEffectivePotentialBoundedIVP`, `case3_periodic_extension_exists`, and `effectivePotential_ivp_classification` (`EffectivePotentialRegimes.lean`).

### 4. Constant Term $\hat{\beta}^2$ vs. $\hat{\beta}$ in Propositions 3.3 and 3.4 (Section 3, lines 233 and 240–266)

- **Compiled source statement**: Both Proposition 3.3 and Proposition 3.4 write the cubic as $u^3 + \hat{k} u^2 + u + \hat{\beta}^2 = 0$, while Proposition 3.4 defines $\Delta_u$, $A_1$, and all four root cases using $\hat{\beta}$ rather than $\hat{\beta}^2$.
- **Note**: With constant term $\hat{\beta}^2$, the discriminant and root formulas of Proposition 3.4 (which are computed for $u^3 + \hat{k} u^2 + u + \hat{\beta} = 0$) fail unless $\hat{\beta} \in \{0, 1\}$. For example, at $(\hat{k}, \hat{\beta}) = (0, 2)$ ($\Delta_u = -112 < 0$, physical $j_x = 1, \beta = 2$) the real Cardano root $u_1 = -1$ solves $u^3 + u + 2 = 0$ but evaluates to $+2 \neq 0$ in $u^3 + u + 2^2$, and at $(\hat{k}, \hat{\beta}) = (7/4, 3/16)$ ($\Delta_u = 0$) all roots of $u^3 + \frac{7}{4}u^2 + u + \frac{3}{16} = 0$ fail $u^3 + \frac{7}{4}u^2 + u + (3/16)^2 = 0$.
- **Counterexample and formalization**:
  - Counterexamples: `erratum_case1_beta_sq_mismatch` and `erratum_case3_beta_sq_mismatch` (`Errata.lean`).
  - Repaired bridge & cubic factorization: `theta_sol_of_cubic_sol`, `theta_sol_of_cubic_sol_sq`, `theta_sol_of_cubic_sol_linear`, `cubicPoly`, and `cubic_roots_classification` (`InsulatedCubic.lean`).

### 5. Missing $1/2$ Factor in $u_2, u_3$ for $\Delta_u < 0$ (Section 3, lines 246–247)

- **Compiled source statement**: For $\Delta_u < 0$, Proposition 3.4 writes the real part of both complex-conjugate roots $u_2, u_3$ as $-\frac{\hat{k}}{3} - \frac{\sqrt[3]{4}}{18}(\sqrt[3]{A_1 + A_2} + \sqrt[3]{A_1 - A_2})$.
- **Note**: By Viète's sum formula $u_1 + u_2 + u_3 = -\hat{k}$, the coefficient in $\mathrm{Re}(u_2) = \mathrm{Re}(u_3)$ must be $\frac{\sqrt[3]{4}}{36}$ (half of the corresponding Cardano coefficient $\frac{\sqrt[3]{4}}{18}$ in $u_1$). At $(\hat{k}, \hat{\beta}) = (0, 2)$ ($\Delta_u = -112 < 0$), the unadapted formulas give $\mathrm{Re}(u_2) = \mathrm{Re}(u_3) = 1$ instead of $1/2$, so neither $u_2$ nor $u_3$ is a root even of $u^3 + u + 2 = 0$.
- **Counterexample and formalization**:
  - Counterexample: `erratum_case1_missing_half_u2_u3` (`Errata.lean`).
  - Amended formula & splitting proof: `case1Roots`, `case1Roots_eq_prod`, `case1Roots_isRoot` (`InsulatedCubic.lean`).

### 6. Swapped Triple-Root Conditions ($\Delta_u = 0$) in Proposition 3.4 (Section 3, lines 251–258)

- **Compiled source statement**: The second branch of Proposition 3.4 specifies $\Delta_u = 0$, $\hat{k} = \pm \frac{\sqrt{3}}{9}$, $\hat{\beta} = \pm \sqrt{3}$ with triple root $u_1 = u_2 = u_3 = \mp \frac{\sqrt{3}}{3}$, and the third branch complements these values as $\hat{k} \neq \pm \frac{\sqrt{3}}{9}$, $\hat{\beta} \neq \pm \sqrt{3}$.
- **Note**: The values for $\hat{k}$ and $\hat{\beta}$ are swapped. At $(\pm \frac{\sqrt{3}}{9}, \pm \sqrt{3})$, $\Delta_u < 0$ (for $(\sqrt{3}/9, \sqrt{3})$, $\Delta_u = -6400/81 \neq 0$) and $\mp \sqrt{3}/3$ is not a root. Conversely, at the actual triple-root parameters $(\hat{k}, \hat{\beta}) = (\sqrt{3}, \sqrt{3}/9)$ (satisfying $\Delta_u = 0$ and the unadapted third-branch inequalities), the third-branch denominators $3 - \hat{k}^2$ and $2\hat{k}^2 - 6$ vanish.
- **Counterexample and formalization**:
  - Counterexamples: `erratum_case2_swapped_params_discrim_ne_zero` and `erratum_case3_fails_at_triple_root` (`Errata.lean`).
  - Repaired characterization & splitting: `case2_cond_iff`, `case2Roots_eq_prod`, `case3Roots_eq_prod` (`InsulatedCubic.lean`).

### 7. Coefficient $4\hat{k}^3$ vs. $2\hat{k}^3$ in $A_4$ for $\Delta_u > 0$ (Section 3, line 265)

- **Compiled source statement**: For $\Delta_u > 0$, Proposition 3.4 defines
  $$A_4 = \frac{4\hat{k}^3 - 9\hat{k} + 27\hat{\beta}}{6 - 2\hat{k}^2}(\hat{k}^2 - 3)^{-1/2}.$$
- **Note**: Reducing the cubic $u^3 + \hat{k} u^2 + u + \hat{\beta} = 0$ via $u = y - \hat{k}/3$ gives a depressed constant term $\frac{2}{27}\hat{k}^3 - \frac{1}{3}\hat{k} + \hat{\beta}$, so the leading term in the numerator of $A_4$ is $2\hat{k}^3$ rather than $4\hat{k}^3$. At $(\hat{k}, \hat{\beta}) = (3, 1/27)$ ($\Delta_u = 80/27 > 0$), the unadapted expression gives $A_4 = -41 / (6\sqrt{6}) < -1$, outside the domain $[-1, 1]$ of $\arccos$, and none of the resulting values $u_1, u_2, u_3$ solves $u^3 + 3u^2 + u + 1/27 = 0$ or $u^3 + 3u^2 + u + (1/27)^2 = 0$.
- **Counterexample and formalization**:
  - Counterexamples: `erratum_case4_A4_lt_neg_one` and `erratum_case4_refutation` (`Errata.lean`).
  - Amended formula, domain bound $|A_4| < 1$, and Viète factorization: `case4A4`, `abs_case4A4_lt_one`, `case4Roots_eq_prod` (`InsulatedCubic.lean`).

## Source & Attribution

- **Title**: *Boundary value problem of magnetically insulated diode: existence of solutions and complex bifurcation*
- **Author(s)**: Denis Sidorov, Alexander Sinitsyn, David Leguizamon, Liguo Wang (listed in the TeX source as Denis N. Sidorov, Aleksander V. Sinitsyn, Toledo Leguizamón, Liguo Wang)
- **Copyright**: Copyright © 2025 Denis Sidorov, Alexander Sinitsyn, David Leguizamon, Liguo Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02155 (`arXiv:2505.02155v2`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This folder (`Papers/arxiv_2505_02155`) formalizes Sections 2–3 of `sidsin1251arxivNEW.tex` (`arXiv:2505.02155`) inside `namespace Papers.arxiv_2505_02155`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Limit BVP, reduced BVP, diode IVP, and effective potential ODE (Sections 2–3)**: equivalence between the limit system `(φ, a)` and the reduced `(u, v) = (1 + φ, a)` system; local diode IVP predicate `IsDiodeIVPSol`; derivation of the second-order ODE and first-integral identity for `θ = u^2 - 1 - v^2` (with repaired `γ = β^2 / (2 * j_x)`); and local existence of `IsDiodeIVPSol` for arbitrary `j_x > 0` and `β : ℝ`.
- **Three-regime classification of the effective potential IVP (Section 3, Theorem 3.1)**: global existence, uniqueness, and divergence `D(x) → ∞` for `γ < 2`; global existence, uniqueness, and convergence `D(x) → 1` for `γ = 2`; bounded-interval turning-point existence/uniqueness on `[0, a]` with `D(a) = y₁(γ)^2`, `2a`-periodic `C^1(ℝ)` extension smooth away from `{2na : n ∈ ℤ}`, and nonexistence of global strictly positive `C^1[0, ∞) ∩ C^2(0, ∞)` solutions when `γ > 2`.
- **Child–Langmuir sub- and supersolutions (Section 3, Proposition 3.2 "Child-Langmuir Law")**: lower solution `δ^2 x^{4/3}` and upper affine solution `α + β x` on `[0, 1]`, pointwise ordering, and concrete parameter inhabitation.
- **Insulated-case cubic reduction and root classification (Section 3, Propositions 3.3 and 3.4)**: principal complex-power reduction `θ = u^2` for `Re(u) > 0`, and complete repaired Cardano/Viète splitting and root formulas for `u^3 + kHat u^2 + u + βHat = 0` across all four discriminant/parameter cases.
- **Statement discrepancies (`## Formalization Notes` & `Errata.lean`)**: general refutations and compiling witnesses on genuine carriers for seven statement discrepancies in the compiled TeX (documented in `## Formalization Notes`).

Sections 4–5 of the preprint present numerical Python/Matplotlib bifurcation plots of the analytical cubic branches and engineering conclusions; existence of global free-boundary insulated BVP solutions on `[0, 1]` with `θ(x) < 0` on `(x*, 1]` is studied numerically in the source and is not formalized as a theorem here.

## Section-to-Module Mapping

| Source section / result | Module | Key declarations |
|:--- |:--- |:--- |
| Section 2–3: limit BVP, reduced BVP, IVP def, Prop 3.1 | `DiodeSystem.lean` | `effectivePotentialUV`, `effectivePotentialPhiA`, `IsLimitSystemBVP`, `IsReducedBVP`, `isLimitSystemBVP_iff_isReducedBVP`, `IsDiodeIVPSol`, `effectivePotential_properties` |
| Section 3: Def 3.1 & Prop 3.1 local IVP existence | `DiodeIVPExistence.lean` | `diodeIVPY0`, `diodeIVPEps`, `exists_isDiodeIVPSol`, `exists_erratum_gamma_sign_witness`, `exists_erratum_first_order_witness` |
| Section 3: Theorem 3.1 (Cases 1–2 & uniqueness) | `EffectivePotential.lean` | `IsEffectivePotentialIVP`, `IsEffectivePotentialBoundedIVP`, `quadTime`, `firstIntegral_of_Ico`, `quadrature_eq_of_deriv_pos`, `case1_effectivePotential_exists`, `case2_effectivePotential_exists`, `eqOn_Ici_of_isEffectivePotentialIVP` |
| Section 3: Theorem 3.1 (Case 3 turning-point potential) | `EffectivePotentialCase3.lean` | `case3Y1`, `case3Y2`, `case3HalfPeriod`, `case3PeriodicPotential`, `tendsto_quadTime_case3HalfPeriod`, `quadTime_le_case3HalfPeriod`, `case3PeriodicPotential_contDiff_one`, `case3PeriodicPotential_ode_Ioo` |
| Section 3: Theorem 3.1 (Case 3 periodic extension & classification) | `EffectivePotentialRegimes.lean` | `case3_effectivePotential_exists`, `eqOn_Icc_of_isEffectivePotentialBoundedIVP`, `case3_periodic_extension_exists`, `not_isEffectivePotentialIVP_of_two_lt`, `effectivePotential_ivp_classification` |
| Section 3: Proposition 3.2 ("Child-Langmuir Law") | `ChildLangmuir.lean` | `IsLowerChildLangmuirSol`, `IsUpperChildLangmuirSol`, `childLangmuirLower`, `childLangmuirUpper`, `childLangmuir_lower_upper_sol`, `childLangmuir_lower_upper_ordered`, `exists_childLangmuir_witness` |
| Section 3: Propositions 3.3 and 3.4 | `InsulatedCubic.lean` | `theta_sol_of_cubic_sol`, `cubicPoly`, `cubicDiscrim`, `case1Roots`, `case2Roots`, `case3Roots`, `case4Roots`, `cubicRoots`, `cubic_roots_classification` |
| Compiled TeX discrepancy proofs | `Errata.lean` | `erratum_gamma_sign_refutation`, `erratum_first_order_near_zero_refutation`, `erratum_case1_beta_sq_mismatch`, `erratum_case1_missing_half_u2_u3`, `erratum_case2_swapped_params_discrim_ne_zero`, `erratum_case3_fails_at_triple_root`, `erratum_case3_beta_sq_mismatch`, `erratum_case4_A4_lt_neg_one`, `erratum_case4_refutation` |
| Umbrella module | `Papers/arxiv_2505_02155.lean` | Re-exports all eight modules |
