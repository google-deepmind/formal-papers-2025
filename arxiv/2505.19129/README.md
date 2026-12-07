# Formalization of `arXiv:2505.19129`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, standard Lean axioms Lean 4 (`v4.36.0`, `module` system) formalization of:

> Yuchao He, Mengda Wu, Yonghui Xia, and Meirong Zhang,
> *A novel and application-oriented inverse nodal problem for Sturm-Liouville operators*,
> `arXiv:2505.19129` (arXiv v2, `INP20250626.tex`).

## Formalization Notes

The notes below record every mathematical omission, sign discrepancy, domain error, and formula error
identified in `INP20250626.tex` (*A novel and application-oriented inverse nodal problem for
Sturm-Liouville operators*, Y. He, M. Wu, Y. Xia, and M. Zhang): exact source location,
mathematical explanation, compiling Lean counterexample (`Papers/arxiv_2505_19129/Counterexamples.lean`),
and sharp amended theorem (in namespace `Papers.arxiv_2505_19129`).

---

### Note 1 — Suppressed standing hypotheses in Theorem 2.2 and degenerate trivial-node case in Section 2.2 (Theorem 2.3)

1. **Source location**: `INP20250626.tex`, Section 2.1, Theorem 2.2; Section 2.2, Lagrange multiplier
   equation and Theorem 2.3.
2. **Mathematical explanation**:
   - Theorem 2.2 states existence of an optimal potential $\hat q \in L^p$ without repeating the
     standing hypotheses $1 < p < \infty$, $1 \le i < m$, and $T_* \in (0, 1)$, and its proof does
     not establish that the feasible set $S_{T_*} = \{q \in L^p : T_{i,m}(q) = T_*\}$ is nonempty.
     When $T_* \notin (0, 1)$, every eigenfunction node lies strictly in $(0, 1)$, so
     $S_{T_*} = \emptyset$ and no minimizer exists.
   - Section 2.2 introduces $T_{i,m}(q_0) \ne T_*$ in prose, but omits it from the statement of
     Theorem 2.3. When $T_{i,m}(q_0) = T_*$ (e.g., $q_0 = 0$, $p = 2$, $i = 1$, $m = 2$,
     $T_* = 1/2$), the unique minimizer is $\hat q = q_0$, so $\|\hat q - q_0\|_{L^p} = 0$, the
     gradient formula $\partial_q \|q - q_0\|_{L^p}$ is undefined at $q_0$, and no nonzero
     multiplier $c \ne 0$ can satisfy
     $\|\hat q - q_0\|_{L^p}^{1-p}\phi_p(\hat q - q_0) = c\,H_{i,m}(\cdot;\hat q)E_m^2(\cdot;\hat q)$
     because the right-hand side is nonzero almost everywhere (`ODE.slNodeFDeriv_ne_zero`).
   - Minor notation typos in Section 2.2: the Lagrange multiplier equation prints $E_{i,m}$ instead
     of $E_m$, and the piecewise $\phi_p$ equation prints $\tilde a_{i,m}, \tilde b_{i,m}$ instead
     of $\hat a_{i,m}, \hat b_{i,m}$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2505_19129/Counterexamples.lean`):
   - `Papers.arxiv_2505_19129.not_exists_isOptimalNodalPotential_of_notMem_Ioo` (with concrete
     endpoint witnesses `Papers.arxiv_2505_19129.not_exists_isOptimalNodalPotential_zero` and
     `Papers.arxiv_2505_19129.not_exists_isOptimalNodalPotential_one`).
   - `Papers.arxiv_2505_19129.not_exists_nonzero_multiplier_at_trivial_node`.
4. **Sharp amended theorems**:
   - `Papers.arxiv_2505_19129.nodalConstraintSet_nonempty` (`Basic.lean`),
     `Papers.arxiv_2505_19129.exists_isOptimalNodalPotential`, and
     `Papers.arxiv_2505_19129.exists_isOptimalNodalPotential_eq_dist` (`Variational.lean`) establish
     existence under the exact sharp hypotheses $1 < p < \infty$, $1 \le i < m$, $T_* \in (0, 1)$.
   - `Papers.arxiv_2505_19129.isOptimalNodalPotential_iff_eq_of_node_eq` (`Basic.lean`)
     characterizes the trivial case $T_{i,m}(q_0) = T_*$;
     `Papers.arxiv_2505_19129.exists_nodalLagrangeMultiplier_critical_system` (`Variational.lean`)
     proves the full Section 2.2 Euler–Lagrange and nonlinear Schrödinger system under the sharp
     hypothesis `slDirichletNode q₀ 0 1 i m ≠ T_star`.

---

### Note 2 — Omission of the constant-target hypothesis in Theorem 3.2 (Section 3.2)

1. **Source location**: `INP20250626.tex`, Section 3.2, Theorem 3.2; also Theorem 3.5 and
   Theorem 3.7 (Section 3.3).
2. **Mathematical explanation**:
   - Theorem 3.2 asserts that $\varepsilon = -1$ for $0 < T_* < i/m$ and $\varepsilon = +1$ for
     $i/m < T_* < 1$ without stating in the theorem that $q_0$ is constant (mentioned only in
     Section 3 prose).
   - For a non-constant target $q_0 \in L^2([0, 1])$, the assertion fails in two distinct ways even
     for $0 < T_* < 1/2$ ($i = 1$, $m = 2$):
     1. Choosing $q_0$ with $T_{1,2}(q_0) = 1/4 < 1/2$ and setting $T_* = 1/4$ gives $\hat q = q_0$
        with no nonzero multiplier $c$.
     2. Choosing $q_0$ with $T_{1,2}(q_0) = 1/4 < 1/2$ and perturbing $q_0$ slightly upward along
        the nodal gradient kernel $K = \partial_q T_{1,2}(q_0)$ yields $T_* \in (1/4, 1/2) \subset
        (0, 1/2)$ with $T_{1,2}(q_0) \ne T_*$ and an optimal potential $\hat q \ne q_0$ whose
        Lagrange multiplier satisfies $c > 0$, i.e., $\varepsilon = +1 \ne -1$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2505_19129/Counterexamples.lean`):
   - `Papers.arxiv_2505_19129.counterexample_ep_sign_nonconstant_trivial`.
   - `Papers.arxiv_2505_19129.counterexample_ep_sign_nonconstant_pos_multiplier`.
4. **Sharp amended theorems** (`Papers/arxiv_2505_19129/HalfWave.lean`):
   - `Papers.arxiv_2505_19129.multiplier_neg_of_isOptimalNodalPotential_of_lt_div`,
     `Papers.arxiv_2505_19129.multiplier_pos_of_isOptimalNodalPotential_of_div_lt`, and
     `Papers.arxiv_2505_19129.multiplier_sign_of_isOptimalNodalPotential_of_ae_eq_const` prove the
     exact sign determination under `q₀ =ᵐ[volume.restrict (Icc 0 1)] fun _ ↦ c₀`.
   - `Papers.arxiv_2505_19129.exists_nodalParams_of_isOptimalNodalPotential` and
     `Papers.arxiv_2505_19129.existsUnique_isOptimalNodalPotential_of_ae_eq_const` state Theorems 3.5
     and 3.7 explicitly for any almost-everywhere constant target $q_0 \equiv c_0$ (using the
     shifted eigenvalue $\mu = \lambda_m(\hat q) - c_0$ and distance $\|\hat q - q_0\|_{L^p}$).

---

### Note 3 — Zero-target normalization assumed in Remark 3.3 at $T_* = i/m$

1. **Source location**: `INP20250626.tex`, Section 3.2, Remark 3.3.
2. **Mathematical explanation**:
   - Remark 3.3 states that $T_* = i/m$ implies $\hat q = 0$. This relies on the WLOG reduction
     $q_0 \equiv 0$ made in Section 3.1. For a general nonzero constant target $q_0 \equiv c_0 \ne 0$,
     the node of $q_0$ is still $T_{i,m}(q_0) = i/m$, so the unique minimizer is
     $\hat q = q_0 \ne 0$, and $0$ is not optimal (its distance to $q_0$ is $|c_0| > 0$).
3. **Compiling Lean counterexample** (`Papers/arxiv_2505_19129/Counterexamples.lean`):
   - `Papers.arxiv_2505_19129.counterexample_remark_nonzero_const_target` (at
     $p = 2, i = 1, m = 2, q_0 \equiv 1$).
4. **Sharp amended theorems** (`Papers/arxiv_2505_19129/Basic.lean`):
   - `Papers.arxiv_2505_19129.isOptimalNodalPotential_div_iff_eq_of_ae_eq_const`,
     `Papers.arxiv_2505_19129.isOptimalNodalPotential_div_const_lp_iff`, and
     `Papers.arxiv_2505_19129.isOptimalNodalPotential_div_zero_iff`.

---

### Note 4 — Spectral domain of $G$, sign of $G'$ for $i/m < T_* < 1$, and product-rule sign typo (Sections 3.2–3.4)

1. **Source location**: `INP20250626.tex`, Section 3.2 proof typos; Section 3.3, proof of Theorem 3.7;
   Section 3.4 (around Remark 3.8).
2. **Mathematical explanation**:
   - **Domain of $G(\mu)$ (Sections 3.3–3.4)**: the paper writes $G(\lambda_m)$ for all
     $\lambda_m \in \mathbb{R}^+$. In fact, the defocusing inverse map requires its quarter-period
     argument to lie in $(0, \pi/2)$ while the focusing inverse map requires its argument to lie in
     $(\pi/2, \infty)$ so that the focusing parameter remains strictly below the homoclinic blow-up
     threshold $1$. Consequently, the shifted eigenvalue $\mu = \lambda_m - c_0$ is admissible if
     and only if $\mu$ lies in the sharp finite open spectral window
     `Papers.arxiv_2505_19129.nodalSpectralWindow i m T_*`:
     $$\left(\left(\frac{(m-i)\pi}{1 - T_*}\right)^2,\ \left(\frac{i\pi}{T_*}\right)^2\right)
       \quad\text{for } 0 < T_* < \frac{i}{m}, \qquad
       \left(\left(\frac{i\pi}{T_*}\right)^2,\ \left(\frac{(m-i)\pi}{1 - T_*}\right)^2\right)
       \quad\text{for } \frac{i}{m} < T_* < 1.$$
     Outside this window (e.g., at $p = 2, i = 1, m = 2, T_* = 1/4$ with $\mu = \pi^2$ or
     $\mu = 20\pi^2$), the inverse time maps leave the admissible parameter domains
     $(0, \infty) \times (0, 1)$.
   - **Sign of $G'$ for $i/m < T_* < 1$ (Sections 3.3–3.4)**: when $0 < T_* < i/m$, the left branch
     is defocusing ($\alpha_m \in (0, \infty)$) and the right branch is focusing
     ($\beta_m \in (0, 1)$), yielding $G'(\mu) < 0$. When $i/m < T_* < 1$, the focusing and
     defocusing branches swap sides, so $G'(\mu) > 0$ (strictly increasing, not decreasing);
     uniqueness still holds by strict monotonicity. Section 3.4 also misprints $0 < T_* < 1/2$ for
     the second case $1/2 < T_* < 1$.
   - **Product-rule sign typo (proof of Theorem 3.7)**: the displayed product rule writes a minus
     sign before $\alpha_m^{p-1}\frac{d}{d\alpha_m}\left(\int_0^1 \frac{t^2}{\sqrt{D(\alpha_m, t)}}\,dt\right)$
     instead of a plus sign (the next display then uses the correct minus sign arising from
     $\partial_{\alpha_m}(D^{-1/2}) < 0$).
   - **Additional Section 3.2 typos**: $\widetilde{h}_m$ is printed as $\max_{x \in [0, T]} |u_m(x)|$
     instead of $\max_{x \in [T_*, 1]} |u_m(x)|$; $\lambda^{p-1}$ is printed for $\lambda_m^{(p-1)/2}$;
     $du_m/dx$ is inverted; $\int_0^{P_2} dx$ is printed for $\int_0^{P_2/4} dx$;
     $1 - T_*/(2m - 2i)$ is printed for $1 - (1 - T_*)/(2m - 2i)$; and `=` is omitted in the
     definition of $\overline{\mathbf{U}}_p(\beta)$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2505_19129/Counterexamples.lean`):
   - `Papers.arxiv_2505_19129.counterexample_spectral_domain_low`,
     `Papers.arxiv_2505_19129.counterexample_spectral_domain_high`.
   - `Papers.arxiv_2505_19129.counterexample_mismatchG_not_strictAnti_of_half_lt`.
   - `Papers.arxiv_2505_19129.counterexample_product_rule_sign_typo`.
4. **Sharp amended theorems**:
   - `Papers.arxiv_2505_19129.mem_nodalSpectralWindow_iff_of_lt_div` and
     `Papers.arxiv_2505_19129.mem_nodalSpectralWindow_iff_of_div_lt` (`Basic.lean`).
   - `Papers.arxiv_2505_19129.deriv_nodalMismatchG_neg_of_lt_div`,
     `Papers.arxiv_2505_19129.strictAntiOn_nodalMismatchG_of_lt_div`,
     `Papers.arxiv_2505_19129.deriv_nodalMismatchG_pos_of_div_lt`,
     `Papers.arxiv_2505_19129.strictMonoOn_nodalMismatchG_of_div_lt`,
     `Papers.arxiv_2505_19129.injOn_nodalMismatchG`, and
     `Papers.arxiv_2505_19129.existsUnique_nodalMismatchG_eq_zero` (`HalfWave.lean`, for the sharp
     threshold $3/2 \le p$).
   - `Papers.arxiv_2505_19129.deriv_nodalMismatchG_two_neg_of_lt_half`,
     `Papers.arxiv_2505_19129.deriv_nodalMismatchG_two_pos_of_half_lt`, and
     `Papers.arxiv_2505_19129.injOn_nodalMismatchG_two` (`EllipticCase.lean`).

---

### Note 5 — Six incorrect Section 3.4 elliptic integral formulas for $p = 2, i = 1, m = 2$

1. **Source location**: `INP20250626.tex`, Section 3.4 (all six $\underline{\mathbf{U}}_2$,
   $\overline{\mathbf{U}}_2$, $\underline{\mathbf{V}}_2$, $\overline{\mathbf{V}}_2$ displays and
   the corresponding $1/2 < T_* < 1$ balance equation).
2. **Mathematical explanation**:
   - **Fourth-moment formulas $\underline{\mathbf{U}}_2, \overline{\mathbf{U}}_2$**:
     - For $0 < T_* < 1/2$, $\underline{\mathbf{U}}_2(\alpha)$ writes
       $\frac{4 + 2\alpha}{3}((4 + \alpha)\mathbb{E}_1 - 4\mathbb{E}_2(-\frac{\alpha}{2+\alpha}))$,
       omitting $\sqrt{\cdot}$ on $4 + 2\alpha$, omitting $1/\alpha^2$, and omitting the argument
       $(-\frac{\alpha}{2+\alpha})$ on $\mathbb{E}_1$. The true formula for $\alpha > -1, \alpha \ne 0$
       is $\frac{\sqrt{4 + 2\alpha}}{3\alpha^2}((4 + \alpha)\mathbb{E}_1(-\frac{\alpha}{2+\alpha})
       - 4\mathbb{E}_2(-\frac{\alpha}{2+\alpha}))$.
     - For $0 < T_* < 1/2$, $\overline{\mathbf{U}}_2(\beta)$ omits $1/\beta^2$.
     - For $1/2 < T_* < 1$, $\underline{\mathbf{U}}_2(\alpha)$ omits $\sqrt{\cdot}$ on
       $4 - 2\alpha$, omits $1/\alpha^2$, and omits the argument $(\frac{\alpha}{2-\alpha})$ on
       $\mathbb{E}_1$.
     - For $1/2 < T_* < 1$, $\overline{\mathbf{U}}_2(\beta)$ omits $1/\beta^2$.
     - Moreover, the division-free identities $\alpha^2 \underline{\mathbf{U}}_2(\alpha)$ and
       $\beta^2 \overline{\mathbf{U}}_2(\beta)$ hold on the sharp integrability threshold
       $-1 < \alpha$ (respectively $\beta < 1$, $\alpha < 1$, $-1 < \beta$), failing at the
       endpoint $\alpha = -1$ where `quarticMoment 4 (-1) = 0` by Bochner totalization whereas
       `ellipticEParam 1 = 1`.
   - **Negated signs in $\underline{\mathbf{V}}_2, \overline{\mathbf{V}}_2$ for $1/2 < T_* < 1$**:
     - $\underline{\mathbf{V}}_2(\alpha)$ is printed as
       $\sqrt{4 - 2\alpha}(-\mathbb{E}_1(\frac{\alpha}{2-\alpha}) + \mathbb{E}_2(\frac{\alpha}{2-\alpha}))$,
       which is strictly negative on $\alpha \in (0, 1)$, whereas the integral
       $\underline{\mathbf{V}}_2(\alpha)$ is strictly positive and equals
       $\sqrt{4 - 2\alpha}(\mathbb{E}_1(\frac{\alpha}{2-\alpha}) - \mathbb{E}_2(\frac{\alpha}{2-\alpha}))$.
     - $\overline{\mathbf{V}}_2(\beta)$ is printed as
       $\sqrt{4 + 2\beta}(\mathbb{E}_1(-\frac{\beta}{2+\beta}) - \mathbb{E}_2(-\frac{\beta}{2+\beta}))$,
       which is strictly negative on $\beta > 0$, whereas
       $\overline{\mathbf{V}}_2(\beta) = \sqrt{4 + 2\beta}(-\mathbb{E}_1(-\frac{\beta}{2+\beta}) + \mathbb{E}_2(-\frac{\beta}{2+\beta})) > 0$.
     - Because both sides of the $1/2 < T_* < 1$ balance equation are negated simultaneously, that
       displayed equality remains algebraically equivalent to the amended equation
       (`Papers.arxiv_2505_19129.elliptic_system_negated_iff_of_half_lt`).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2505_19129/Counterexamples.lean`):
   - `Papers.arxiv_2505_19129.counterexample_lowerNodalU_two_neg_one_unrepaired` (at $\alpha = 2$),
   - `Papers.arxiv_2505_19129.counterexample_upperNodalU_two_neg_one_unrepaired` (at $\beta = 1/2$),
   - `Papers.arxiv_2505_19129.counterexample_lowerNodalU_two_one_unrepaired` (at $\alpha = 1/2$),
   - `Papers.arxiv_2505_19129.counterexample_upperNodalU_two_one_unrepaired` (at $\beta = 2$),
   - `Papers.arxiv_2505_19129.counterexample_lowerNodalV_two_one_negated` (at $\alpha = 1/2$),
   - `Papers.arxiv_2505_19129.counterexample_upperNodalV_two_one_negated` (at $\beta = 1$).
4. **Sharp amended theorems** (`Papers/arxiv_2505_19129/EllipticCase.lean`):
   - `Papers.arxiv_2505_19129.lowerNodalU_two_neg_one`,
     `Papers.arxiv_2505_19129.sq_mul_lowerNodalU_two_neg_one`,
     `Papers.arxiv_2505_19129.upperNodalU_two_neg_one`,
     `Papers.arxiv_2505_19129.sq_mul_upperNodalU_two_neg_one`,
     `Papers.arxiv_2505_19129.lowerNodalU_two_one`,
     `Papers.arxiv_2505_19129.sq_mul_lowerNodalU_two_one`,
     `Papers.arxiv_2505_19129.upperNodalU_two_one`,
     `Papers.arxiv_2505_19129.sq_mul_upperNodalU_two_one`,
     `Papers.arxiv_2505_19129.lowerNodalV_two_one`,
     `Papers.arxiv_2505_19129.upperNodalV_two_one`,
     `Papers.arxiv_2505_19129.elliptic_system_iff_of_half_lt`,
     `Papers.arxiv_2505_19129.elliptic_system_negated_iff_of_half_lt`.

---

### Note on Section 3.3 / Section 4 Threshold Sharpness ($3/2 \le p$ vs $1 < p < 3/2$)

Theorem 3.7 (Section 3.3) assumes $p > 3/2$ and Section 4 leaves $1 < p \le 3/2$ as an open
problem. Our Layer 3 theorem `ODE.deriv_halfWaveScaledV_pos_of_three_halves_le` proves strict
monotonicity at the exact endpoint $p = 3/2$ as well, yielding uniqueness of $\lambda_m$ and
$\hat q$ for all $3/2 \le p < \infty$ (`Papers.arxiv_2505_19129.existsUnique_isOptimalNodalPotential_of_ae_eq_const`).
Conversely, `Papers.arxiv_2505_19129.not_monotoneOn_lowerNodalV_neg_one_of_lt_three_halves` (with
concrete witness `Papers.arxiv_2505_19129.not_monotoneOn_lowerNodalV_five_quarters_neg_one` at
$p = 5/4$) proves that $\underline{\mathbf{V}}_p(\alpha)$ fails to be monotone on $(0, \infty)$ for
every $1 < p < 3/2$, showing that the derivative-monotonicity proof method stops sharply at
$p = 3/2$.

## Source & Attribution

- **Title**: *A novel and application-oriented inverse nodal problem for Sturm-Liouville operators*
- **Author(s)**: Yuchao He, Mengda Wu, Yonghui Xia, Meirong Zhang
- **Copyright**: Copyright © 2025 Yuchao He, Mengda Wu, Yonghui Xia, Meirong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.19129 (`arXiv:2505.19129v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Layer 3 `PaperLib` Foundations

All general reusable analysis, ODE, special-function, and functional-analysis prerequisites are
developed in Layer 3 `PaperLib/` modules on canonical `Mathlib` / `TauCeti` carriers (with
Stacks-Project-style `.tex` outlines under `PaperLib/`):

| Layer 3 Module | Role |
|:--- |:--- |
| `PaperLib.MeasureTheory.Function.LpSmooth` | Scalar signed power `Real.lpDualPower`, `C¹` / strict Fréchet smoothness of `Lᵖ` norms (`1 < p < ∞`), weak pairing convergence, and constrained `Lᵖ` Euler–Lagrange multipliers. |
| `PaperLib.Analysis.SpecialFunctions.ImaginaryEllipticIntegral` | Imaginary-modulus Landen transformations and closed-form quartic moment evaluations (`TauCeti.Real.quarticMoment`) via `TauCeti.Real.ellipticKParam` (`𝔼₁`) and `TauCeti.Real.ellipticEParam` (`𝔼₂`). |
| `PaperLib.Analysis.PlanarHamiltonian.DirichletHalfWave` | Classical `C²` two-point Dirichlet half-waves `ODE.IsDirichletHalfWaveOn`, multi-arch quadrature moments, inverse period map `ODE.halfWaveMomentInv`, and the sharp `3 / 2 ≤ p` monotonicity threshold for `ODE.halfWaveScaledV`. |
| `PaperLib.Analysis.ODE.SturmLiouvilleNodal` (`Basic`, `Prufer`, `PruferSpectral`, `Spectral`, `WeakContinuity`, `NodalKernel`, `EigenvalueDerivative`, `NodeDerivative`) | Carathéodory Sturm–Liouville fundamental solutions, Prüfer phase-amplitude theory, Dirichlet eigenvalues & normalized eigenfunctions, interior nodes & inverse nodal surjectivity, `Lᵖ` weak sequential continuity and Tonelli direct-method existence, and `C¹` / strict Fréchet differentiability of eigenvalues and interior nodes with `C¹` zero-mean nodal gradient kernels. |

## Paper Modules (`Papers/arxiv_2505_19129/`, namespace `Papers.arxiv_2505_19129`)

| Module | Source Coverage (`INP20250626.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2505_19129/Basic.lean` | Sec. 1 (Problem `(INP)`), Sec. 2.1 (`S_{T_*}`, `R_{T_*}`, shift invariance), Sec. 2.2, Sec. 3.2–3.4 (`T, V, U`, Remark 3.3, `G`) | `nodalConstraintSet`, `IsOptimalNodalPotential`, `optimalNodalDist`, `spectralConstraintSet`, `IsOptimalSpectralPotential`, `lowerNodalT`, `upperNodalT`, `lowerNodalV`, `upperNodalV`, `lowerNodalU`, `upperNodalU`, `nodalSpectralWindow`, `nodalMismatchG` |
| `Papers/arxiv_2505_19129/Variational.lean` | Sec. 2.1 (Lemma 2.1, Theorem 2.2), Sec. 2.2 (Theorem 2.3, Remark 2.4) | `hasStrictFDerivAt_slDirichletNode_unit`, `exists_isOptimalNodalPotential`, `exists_isOptimalSpectralPotential`, `scaledNodalEigenfun`, `eq_of_ae_eq_mul_slNodeGradKernel`, `isDirichletHalfWaveOn_scaledNodalEigenfun_left`, `isDirichletHalfWaveOn_scaledNodalEigenfun_right`, `exists_nodalLagrangeMultiplier_critical_system` |
| `Papers/arxiv_2505_19129/HalfWave.lean` | Sec. 3 (Lemma 3.1), Sec. 3.1, Sec. 3.2 (Theorem 3.2, Theorem 3.5, Remark 3.6), Sec. 3.3 (Theorem 3.7, strengthened to `3 / 2 ≤ p`) | `slDirichletEigenvalue_gt_const_of_isOptimalNodalPotential`, `exists_halfWave_turningPoints_of_isOptimalNodalPotential`, `multiplier_sign_of_isOptimalNodalPotential_of_ae_eq_const`, `optimalNodalProfile`, `exists_nodalParams_of_isOptimalNodalPotential`, `norm_sub_eq_of_isOptimalNodalPotential`, `deriv_nodalMismatchG_neg_of_lt_div`, `deriv_nodalMismatchG_pos_of_div_lt`, `existsUnique_nodalMismatchG_eq_zero`, `existsUnique_isOptimalNodalPotential_of_ae_eq_const` |
| `Papers/arxiv_2505_19129/EllipticCase.lean` | Sec. 3.4 (Remark 3.8, `p = 2, i = 1, m = 2` complete elliptic integral evaluations, systems, and uniqueness) | `lowerNodalT_two_neg_one`, `lowerNodalU_two_neg_one`, `lowerNodalV_two_neg_one`, `upperNodalT_two_neg_one`, `upperNodalU_two_neg_one`, `upperNodalV_two_neg_one`, `lowerNodalT_two_one`, `lowerNodalU_two_one`, `lowerNodalV_two_one`, `upperNodalT_two_one`, `upperNodalU_two_one`, `upperNodalV_two_one`, `elliptic_system_iff_of_lt_half`, `elliptic_system_iff_of_half_lt`, `injOn_nodalMismatchG_two` |
| `Papers/arxiv_2505_19129/Counterexamples.lean` | Compiling Lean counterexamples for all 5 formalization notes + `1 < p < 3 / 2` monotonicity threshold sharpness | `not_exists_isOptimalNodalPotential_of_notMem_Ioo`, `not_exists_nonzero_multiplier_at_trivial_node`, `counterexample_ep_sign_nonconstant_pos_multiplier`, `counterexample_remark_nonzero_const_target`, `counterexample_spectral_domain_low`, `counterexample_spectral_domain_high`, `counterexample_mismatchG_not_strictAnti_of_half_lt`, `counterexample_product_rule_sign_typo`, six `EllipticCase` formula counterexamples, `not_monotoneOn_lowerNodalV_neg_one_of_lt_three_halves` |
| `Papers/arxiv_2505_19129.lean` | Top-level paper umbrella exporting all five modules | — |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system PaperLib Papers`
- `lake exe axioms --module 'Papers.«arxiv_2505_19129»'` (standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`)
