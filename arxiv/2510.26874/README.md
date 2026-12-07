# Formalization of `arXiv:2510.26874v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below record local typographical or intermediate-formula discrepancies observed in the compiled LaTeX source (`arXiv:2510.26874v1`). In every case, the adjustment is localized and does not affect the paper's main methodology or physical results, and each item is witnessed by a theorem under standard Lean axioms in `namespace Papers.arxiv_2510_26874`.

1. **Undefined symbol $y$ and missing factor of $\gamma$ on $q_2^2$ in the five-point amplitude (Section 3.1, `Sections/waveform_tree.tex:117, 120, 123`, `arXiv:2510.26874v1`)**
   - *Printed statement*: The trace-subtracted expressions on lines 117, 120, and 123 print `y` (`y^2 - 1/(D_s-2)`, `-y(q_2^2 + 2 w_1 w_2)`, `(q_2^2 y + 2 w_1 w_2)^2`), although the symbol $y$ is nowhere defined in the paper; moreover, even with $y = \gamma$, line 120 prints $-y(q_2^2 + 2w_1 w_2)$ rather than $-\gamma(q_2^2\gamma + 2w_1 w_2)$.
   - *Repair & Lean witness*: From the surrounding invariants (`Sections/KMOC.tex:317`) and the $q_1^2 = 0, q_2^2 = 0$ generalized-unitarity cuts (`Sections/waveform_tree.tex:21-65`), $y$ stands for $\gamma = u_1 \cdot u_2$ and line 120 requires $-\gamma(q_2^2\gamma + 2w_1 w_2)$. `Papers.arxiv_2510_26874.treeFivePtAmplitude` uses this repair and matches both cuts (`treeFivePtAmplitude_q1_cut_eq`, `treeFivePtAmplitude_q2_cut_eq`), while `Papers.arxiv_2510_26874.treeFivePtAmplitude_y_erratum_counterexample` proves on genuine on-shell unitarity-cut kinematics ($u_1^2 = u_2^2 = 1$, $k^2 = k\cdot\varepsilon_k = \varepsilon_k^2 = q_1^2 = 0$, $u_1\cdot q_1 = u_2\cdot q_2 = 0$, $\gamma = 5/4$) that the verbatim printed expression fails the $q_1^2 = 0$ cut residue both at $y = 2$ and at $y = \gamma$.

2. **Regular-part `(2, 2)` entry in the ${}_2F_1$ expansion (Section 4, `Sections/Method.tex:450`, `arXiv:2510.26874v1`)**
   - *Printed statement*: While `Sections/Method.tex:426` correctly writes the $(2, 2)$ entry of the $(1-z)^{-1}$ coefficient matrix as $a + b - c$, the expanded form at `Sections/Method.tex:450` prints $a + b - c + 1$.
   - *Repair & Lean witness*: Using $a + b - c$ (`Papers.arxiv_2510_26874.hypergeomReg`) satisfies the Pfaffian ODE at $z = 0$ and reproduces the exact ${}_2F_1$ series (`hasDerivAt_hypergeomVec`, `formalFrobeniusSystem_hypergeomSeriesVec`), whereas $a + b - c + 1$ fails the leading-regular ODE at $z = 0$ whenever $a b \neq 0$ (`Papers.arxiv_2510_26874.hypergeom_omega0_erratum_counterexample`, instantiated concretely at $(a,b,c)=(1,1,2)$ in `Papers.arxiv_2510_26874.hypergeom_omega0_erratum_witness`).

3. **Missing column in row 1 of the soft residue matrix (`Sections/Soft_expansion.tex:70`, `arXiv:2510.26874v1`)**
   - *Printed statement*: Row 1 of the $6 \times 6$ matrix $\Omega_1^{(-1)}$ is printed with only five entries (`0`, `z_4/(2X)`, `2\varepsilon z_2 z_4(z_3 - z_2)/X`, `0`, `-\varepsilon z_4/X`), whereas rows 2–6 each have six columns.
   - *Repair & Lean witness*: Inserting `0` at 0-based column index `k = 2` (`Papers.arxiv_2510_26874.softResidueOm1`) restores a $6 \times 6$ matrix satisfying $\Omega_1^{(-1)}(\Omega_1^{(-1)} + 2\varepsilon \mathbb{1}_6) = 0$ and annihilating the hard-sector leading eigenvectors; `Papers.arxiv_2510_26874.softResidueOm1_printed_five_col_erratum` proves that $k = 2$ is the unique column index among `Fin 6` satisfying these algebraic conditions.

4. **Hard-region boundary specialization limit order and omitted $\mathcal{O}(\varepsilon^2)$ prefactors (`Sections/Soft_expansion.tex:213, 238, 246`, `arXiv:2510.26874v1`)**
   - *Printed statement*: Line 213 evaluates $\mathbf{F}_0^{(0)}|_{\mathbf{z}=\mathbf{z}^*}$ at $z_4 = 0$ before expanding in $\varepsilon$ to obtain $C_\varepsilon^{\mathrm{hard}}(1,0,0,0,0,0)^\top + \mathcal{O}(\varepsilon)$, and lines 246–253 print $\mathbf{J}_0^{(0)} = (z_4/(2X), 2\varepsilon, 2\varepsilon, 0, -z_4/(2X), 1)^\top$ without $C_\varepsilon^{\mathrm{hard}}$ or the exact rotation inverse factors.
   - *Repair & Lean witness*: Evaluating $M^{(0)} G^{-1} \mathbf{b}_{\mathrm{hard}}$ exactly yields an entry $-z_4/(2X) - 8\varepsilon^2 X/z_4$ (`Papers.arxiv_2510_26874.softHardRotM0_mul_gaugeInv_boundary`) whose norm diverges as $z_4 \to 0$ at fixed $\varepsilon \neq 0$ while vanishing if $\varepsilon \to 0$ is taken first (`Papers.arxiv_2510_26874.softHard_limit_order_erratum`). Moreover, inverting $M^{(0)}$ on $(1, -z_4/(2X), z_4/(2X), 0, 0, 0)^\top$ requires factors $(1+4\varepsilon^2)^{-1}$ and $z_4^2/(z_4^2 + 16\varepsilon^2 X^2)$, so the printed vector at line 246 disagrees with $(M^{(0)})^{-1} \mathbf{F}_{\mathrm{trunc}}$ whenever $\varepsilon^2 \neq 0$ (`Papers.arxiv_2510_26874.softHard_J0_L246_erratum`).

5. **Overloaded $3 \times 3$ subsystem symbol in the soft sector (`Sections/Soft_expansion.tex:302`, `arXiv:2510.26874v1`)**
   - *Printed statement*: The $3 \times 3$ block for $\partial_i \mathbf{F}_0^{(-2\varepsilon)}$ at line 302 reuses the same symbol $\Omega_i^{(3\times 3)}$ defined for the hard sector at lines 190–204.
   - *Repair & Lean witness*: `Papers.arxiv_2510_26874.softSoft_L302_notation_erratum` proves that the hard-sector matrices `softHardOmega2`, `softHardOmega3`, `softHardOmega4` all have identically zero first row, which is incompatible with the non-constant first component $(z_4^2 + 4X^2)/(2X z_4)$ of the soft-sector leading vector (`softPeriodP_mul_softBoundaryF0`).

6. **Basis label $\mathbf{J}_0^{(-2\varepsilon)}$ vs. $\mathbf{F}_0^{(-2\varepsilon)}$ (`Sections/Soft_expansion.tex:368`, `arXiv:2510.26874v1`)**
   - *Printed statement*: Line 368 labels the vector $C_\varepsilon^{\mathrm{soft}} \mathcal{P}(\mathbb{1} + \varepsilon \Omega_{\mathbf{f}}) \mathbf{f}_0$ as $\mathbf{J}_0^{(-2\varepsilon)}$.
   - *Repair & Lean witness*: `Papers.arxiv_2510_26874.softPeriodP_mul_dlog_eq_F0` shows that $\mathcal{P}(\mathbb{1} + \varepsilon \Omega_{\mathbf{f}}) \mathbf{f}_0$ equals the rotated vector $\mathbf{F}_0^{(-2\varepsilon)} / C_\varepsilon^{\mathrm{soft}}$, whereas `Papers.arxiv_2510_26874.softSoft_L368_erratum` proves that $(M^{(-2\varepsilon)})^{-1}$ applied to that vector differs from the printed vector already at $\varepsilon = 0$.

7. **Missing factor of $1/2$ in the Block 1 period matrix (`Sections/Canonical_form.tex:326`, `arXiv:2510.26874v1`)**
   - *Printed statement*: Column 1 of $\mathcal{P}|_{\text{block 1}}$ writes $\frac{1}{\pi}\int_{\gamma_1} u(z_3)\,\mathrm{d}z_3$ and $\frac{1}{\pi}\int_{\gamma_1} u(z_3) z_3\,\mathrm{d}z_3$ and equates them to $I_0(\hat{w}_2)$ and $\hat{w}_2 I_1(\hat{w}_2)$.
   - *Repair & Lean witness*: Because $\gamma_1$ encircles the cut $[-\hat{w}_2, +\hat{w}_2]$ and $\int_{\gamma_1} = 2\int_{\gamma_1'}$ (`Sections/Canonical_form.tex:319`), the normalizing prefactor must be $\frac{1}{2\pi}$ (`one_div_two_pi_mul_gamma1Period`, `one_div_two_pi_mul_gamma1ZPeriod`), whereas $\frac{1}{\pi}\int_{\gamma_1} u(z_3)\,\mathrm{d}z_3 = 2 I_0(\hat{w}_2) \neq I_0(\hat{w}_2)$ for all $\hat{w}_2 > 0$ (`Papers.arxiv_2510_26874.block1_L326_factor_two_erratum`).

8. **Missing subscript on $I_1(\hat{w}_2)$ in $\mathcal{P}|_{\text{block 1}}^{(ss)}$ (`Sections/Canonical_form.tex:338`, `arXiv:2510.26874v1`)**
   - *Printed statement*: The $(2, 1)$ entry of $\mathcal{P}|_{\text{block 1}}^{(ss)}$ prints $\hat{w}_2 I(\hat{w}_2)$ without a subscript.
   - *Repair & Lean witness*: Restoring $I_1(\hat{w}_2)$ (`Papers.arxiv_2510_26874.block1SemiSimple`) yields the exact factorization $\mathcal{P}^{(ss)} \mathcal{P}^{(u)} = \mathcal{P}$ (`block1SemiSimple_mul_unipotent`), whereas reading $I(\hat{w}_2)$ as $I_0(\hat{w}_2)$ breaks the $(2, 1)$ entry for every $\hat{w}_2 > 0$ (`Papers.arxiv_2510_26874.block1_L338_subscript_erratum`).

9. **Argument typo $I_1(\hat{w}_1)$ vs. $I_1(\hat{w}_2)$ in $\mathrm{d}G_1$ (`Sections/Canonical_form.tex:522, 528`, `arXiv:2510.26874v1`)**
   - *Printed statement*: Both $G_{\hat{w}_1}$ (`L522`) and $G_{\hat{w}_2}$ (`L528`) print $I_1(\hat{w}_1)$ in their second terms.
   - *Repair & Lean witness*: Replacing $I_1(\hat{w}_1)$ by $I_1(\hat{w}_2)$ (`Papers.arxiv_2510_26874.gFormW1`, `Papers.arxiv_2510_26874.gFormW2`) produces a closed 1-form satisfying all six curl identities $\partial_a G_b = \partial_b G_a$ (`Papers.arxiv_2510_26874.gForm_closed`), whereas keeping $I_1(\hat{w}_1)$ violates $\partial_x G_{\hat{w}_1} = \partial_{\hat{w}_1} G_x$ and $\partial_x G_{\hat{w}_2} = \partial_{\hat{w}_2} G_x$ at $(2, 1, 2, 2)$ (`Papers.arxiv_2510_26874.gFormW1_L522_erratum_counterexample`, `Papers.arxiv_2510_26874.gFormW2_L528_erratum_counterexample`).

10. **Top superdiagonal entry of truncated $\mathcal{L}[\partial_1]$ (Appendix C, `Sections/appC_method.tex:232`, `arXiv:2510.26874v1`)**
    - *Printed statement*: In the $(\mathrm{ord}+1) \times (\mathrm{ord}+1)$ matrix $\mathcal{L}[\partial_1]$, the $(\mathrm{ord}-1, \mathrm{ord})$ entry is printed as $\mathrm{ord} - 1$.
    - *Repair & Lean witness*: Since row $i$ represents the $z_1^i$ coefficient of $\partial_1 f$, acting on $z_1^{\mathrm{ord}}$ gives $\mathrm{ord} \cdot z_1^{\mathrm{ord}-1}$, so the $(\mathrm{ord}-1, \mathrm{ord})$ entry must be $\mathrm{ord}$ (`Papers.arxiv_2510_26874.compDeriv`); `Papers.arxiv_2510_26874.compDeriv_erratum_counterexample` proves that the printed matrix disagrees on $z_1^{\mathrm{ord}}$ for every $\mathrm{ord} \ge 1$ over $\mathbb{Z}$ (with explicit witness $1 \neq 2$ at $\mathrm{ord} = 2$).

11. **Coordinate-pullback vs. literal subscript substitution for $\mathrm{d}G_2$ and $\mathrm{d}G_4$ (`Sections/Canonical_form.tex:541, 543`, `arXiv:2510.26874v1`)**
    - *Printed statement*: Lines 541 and 543 write $\partial_a G_2(\hat{w}_1,\hat{w}_2,\gamma,x) = \partial_a G_1(\hat{w}_1,\hat{w}_2,\gamma,x)|_{x\rightarrow -x,\hat{w}_1\leftrightarrow \hat{w}_2}$ (and similarly for $G_4$ from $G_3$), where substituting $(x \mapsto -x, \hat{w}_1 \leftrightarrow \hat{w}_2)$ literally into the partial derivative without pulling back the differential index/sign ($G_{\hat{w}_1} \leftrightarrow G_{\hat{w}_2}$ and $G_x \mapsto -G_x$ under $\sigma(\hat{w}_1,\hat{w}_2,\gamma,x) = (\hat{w}_2,\hat{w}_1,\gamma,-x)$) produces a non-closed 1-form.
    - *Repair & Lean witness*: Interpreting lines 541 and 543 as the differential-form pullback $\mathrm{d}G_2 = \sigma^*(\mathrm{d}G_1)$ and $\mathrm{d}G_4 = \sigma^*(\mathrm{d}G_3)$ (`gForm2W1`, `gForm2W2`, `gForm2Gamma`, `gForm2X`, and `gForm4*`) satisfies all six closedness identities (`Papers.arxiv_2510_26874.gForm2_closed`, `Papers.arxiv_2510_26874.gForm4_closed`), whereas `Papers.arxiv_2510_26874.gForm2_literal_sub_not_closed` proves that literal un-swapped substitution breaks $\partial_{\hat{w}_1} (G_2)_x = \partial_x (G_2)_{\hat{w}_1}$ at $(2, 2, 2, 3)$.

## Source & Attribution

- **Title**: *Gravitational waveforms from restriction theory and rapid-decay homology*
- **Author(s)**: Giacomo Brunello, Vsevolod Chestnov, Giulio Crisanti, Mathieu Giroux, Sid Smith
- **Copyright**: Copyright © 2025 Giacomo Brunello, Vsevolod Chestnov, Giulio Crisanti, Mathieu Giroux, Sid Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26874 (`arXiv:2510.26874v1`); arXiv hep-th (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, constructions, identities, differential-equation reductions, asymptotic region analyses, boundary evaluations, rapid-decay homology, $\varepsilon$-factorized blocks, and companion-tensor algebra compiled in the source archive (`arXiv:2510.26874v1`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero `sorry`s** and **zero imported megatheorems**.

- **External ancillary files**: Sections 3, 6, and 7 reference external computer-algebra repository files (`IBP_coefficients.m`, `DE_waveform_tree.m`, `DE_linear_eps.m`, `DE_eps_factorized.m`, `PN_expansion_10.m`, `PN_expansion_30.tar.gz`, `PN_multipoles.m`) that are not part of the arXiv LaTeX source bundle (the source archive). Every equation, matrix, period, and construction printed in the compiled LaTeX source is formalized directly.
- **Narrative sections**: Section 1 (`Introduction.tex`) and Section 8 (`Conclusions.tex`) provide motivation, conventions, and outlook without standalone mathematical claims beyond the sections formalized below.
- **Source discrepancies**: Eleven local typographical/formula discrepancies discovered in the compiled preprint (`arXiv:2510.26874v1`) have formal counterexamples and repairs documented in `## Formalization Notes`.

## Module Map

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2510_26874.lean` | Umbrella | Re-exports all eight paper modules under `Papers.arxiv_2510_26874`. |
| `KinematicsAndAmplitude.lean` | Secs. 2–3.1 (`KMOC.tex`, `waveform_tree.tex`) | Unitary KMOC commutator expansion, optical theorem, stationary-phase Gaussian and oscillatory Fresnel limit, mostly-minus Minkowski algebra on `TauCeti.lorentzForm` / `TauCeti.hyperboloid`, `MomentumKinematics` (with rational witness `momentumKinematics_nonempty`), `WaveformKinematics`, longitudinal/transverse split, five-point tree integrand with $q_1^2 = 0$ and $q_2^2 = 0$ unitarity-cut matching (`classicalTree3Pt`, `classicalComptonNonFact`, `deDonderGlue`), Gram Jacobian, IBP vanishing. |
| `TransverseFourierIntegrals.lean` | Sec. 3.1–3.2 (`waveform_tree.tex`) | Schwinger-parameterized transverse Euclidean Fourier family $I(n_1,n_2,n_3)$, Gaussian-$L^1$ inner integrals, six-element master basis $J_1$–$J_6$, Block 1–2 shift identities, physical $d=2$ Bessel $K_0/K_1$ evaluations, agreement with `fourier_2d_inv_sq_add_one_sq`, and explicit physical non-vacuity (`masterJ_nonvacuous`). |
| `RestrictionTheory.lean` | Sec. 4 (`Method.tex`) | Pfaffian gauge transformations, analytic & formal Frobenius leading constraints and higher-order recursion, symmetry-relation and integrability eigenspace block-triangular restriction, full ${}_2F_1(a,b,c;z)$ worked example. |
| `SoftExpansion.lean` | Sec. 5 (`Soft_expansion.tex`) | Soft variables & Jacobian, soft gauge $G$, residue $\Omega_1^{(-1)}$ minimal/characteristic polynomials, hard ($\lambda = 0$) and soft ($\lambda = -2\varepsilon$) $3\times 3$ restrictions, period matrix $\mathcal{P}$ and $\mathrm{d}\log$ form $\Omega_{\mathbf{f}}$, golden-ratio boundary verification, pole cancellation as $\varepsilon \to 0$, soft waveform coefficients $c_1, c_2, c_3$ and gauge invariance. |
| `PostNewtonianExpansion.lean` | Sec. 6 (`PN_expansion.tex`) | Center-of-mass PN kinematics and explicit non-vacuity inhabitant `pnWaveformKinematics` of `WaveformKinematics`, circular polarizations, shifted stereographic coordinates & celestial Jacobian, resonant PN residue $\Omega_1^{(-1)}$ and gauge shift, symmetry restriction to the integrable $4\times 4$ subsystem (`pnOmega_zeroCurvature`), Bessel $K_0/K_1$ solution, pole factorization, multipole extraction, Hermite & Cauchy-Stokes reduction. |
| `CanonicalFormAndHomology.lean` | Sec. 7.1–7.2d (`Canonical_form.tex`) | Pfaffian gauge covariance, maximal-cut $\varepsilon$-reduction, block $V$-elimination, oriented real blow-up $\tilde{X}$ of $\mathbb{CP}^1$ at $\{\pm \hat{w}_2, \infty\}$ and rapid-decay relative cycle $[\gamma_2] \in H_1^{\mathrm{rel}}(\tilde{X}, Q; L)$ via `TopPair.twistedHomology`, branch-cut and $z_3 = -\hat{w}_2 \cosh t$ hyperbolic Bessel $I_0/I_1/K_0/K_1$ periods, Wronskian $\det = -1$, $\mathcal{P}^{(ss)}\mathcal{P}^{(u)}$ factorization, Blocks 1–3 $\varepsilon$-form and shift relation, Block 3 commutation and zero-curvature. |
| `CanonicalForm1Form.lean` | Sec. 7.2e (`Canonical_form.tex`) | Signed 1-form family $\mathrm{d}G_1, \mathrm{d}G_3$ ($\Lambda \mapsto -\Lambda$) and pullback 1-forms $\mathrm{d}G_2 = \sigma^*(\mathrm{d}G_1)$, $\mathrm{d}G_4 = \sigma^*(\mathrm{d}G_3)$ under $\sigma(\hat{w}_1,\hat{w}_2,\gamma,x) = (\hat{w}_2,\hat{w}_1,\gamma,-x)$, closedness across all 6 curl pairs (`gFormSigned_closed`, `gForm_closed`, `gForm2_closed`, `gForm3_closed`, `gForm4_closed`), symmetry relations, joint regularity witness `block3_and_gForm_nonvacuous`, `L522`/`L528` counterexamples, and literal-substitution note `gForm2_literal_sub_not_closed`. |
| `BoundaryAndCompanion.lean` | Apps. A & C (`appA_BoundarySoft.tex`, `appC_method.tex`) | Soft Feynman integral $-\frac{4}{\sqrt{5}}\log\varphi$, soft/hard pole cancellation, 2D Schwinger-Fubini Bessel $K_0/K_1$ boundary evaluations, truncated companion matrices $\mathcal{L}[z_1], \mathcal{L}[\partial_1], \mathcal{L}[z_1^{-1}]$, Weyl commutator, denominator unit criterion, companion block linear system. |

## Shared Carriers Reused

- `TauCeti.Geometry.Hyperbolic.Hyperboloid.{Basic,Tangent}` (`TauCeti.lorentzForm`, `TauCeti.minkowskiNormSq`, `TauCeti.hyperboloid`)
- `TauCeti.Analysis.SpecialFunctions.{Artanh,BesselI}`
- `TauCeti.AlgebraicTopology.Singular.Twisted.Relative` (`TopPair.ofSubset`, `TopPair.twistedHomology`) and `TauCeti.AlgebraicTopology.SimplicialSet.TopAdj`
- `PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss`
- `PaperLib.Analysis.SpecialFunctions.ModifiedBessel.{FirstKind,SecondKind,Connection,Integral}`
- `Mathlib.Analysis.SpecialFunctions.{OrdinaryHypergeometric,Gaussian.FourierTransform}`
