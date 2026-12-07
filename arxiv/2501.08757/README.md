# Formalization of arXiv:2501.08757 — *Transient Instability and Patterns of Reactivity in Diffusive-Chemotaxis Soil Carbon Dynamics*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Fasma Diele, Andrew L. Krause, Deborah Lacitignola, Carmela Marangi, Angela Monti, Edgardo Villar-Sepúlveda
- **Title**: *Transient Instability and Patterns of Reactivity in Diffusive-Chemotaxis Soil Carbon Dynamics* ([arXiv:2501.08757](https://arxiv.org/abs/2501.08757))
- **Source**: `main_arxiv.tex` (`arXiv:2501.08757v4`)
- **Root umbrella**: `Papers/arxiv_2501_08757.lean` (`Papers.arxiv_2501_08757`)
- **Supporting reusable modules**: `PaperLib.Analysis.Matrix.TransientGrowth` (`Basic`, `Pseudospectrum`, `Planar`), `PaperLib.Analysis.ODE.PlanarStability`, `PaperLib.Analysis.ODE.RouthHurwitz`
- **Axioms & scope**: `0` `sorry`s; all results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Covers all analytical PDE, linear-stability, non-normality, reactivity, Kreiss, Klika, MOMOS threshold/comparative-statics, and 1D weakly nonlinear Stuart–Landau theorems (Sections 2–5), together with machine-checked counterexamples and repairs in `## Formalization Notes`. Numerical PDE simulations (`IMSP_IE`, `ode15s`, `VisualPDE`), `EigTool` pseudospectral grid evaluations, and `pde2path` numerical continuation branches (Sections 4.1–4.2 and Section 5 computational plots/tables) are not formalized.

## Formalization Notes

Source audited: `main_arxiv.tex` (`arXiv:2501.08757`, Fasma Diele, Andrew L. Krause, Deborah Lacitignola, Carmela Marangi, Angela Monti, and Edgardo Villar-Sepúlveda, *Transient Instability and Patterns of Reactivity in Diffusive-Chemotaxis Soil Carbon Dynamics*).

---

### 1. Domain Restriction in the Non-Normality Formula Eq. (12) (Section 3.1, lines 307–313)

1. **Source location**: `main_arxiv.tex`, Section 3.1, Eq. (12) (lines 307–313).
2. **Mathematical explanation**:
   Lines 308–313 state without restricting to real eigenvalues that
   $$\|\tilde{\mathbf{v}}_+\| \,\|\tilde{\mathbf{v}}_-\| = 4 |g_u|\, \sqrt{(f_u - g_v + k^2(D_v - D_u))^2 + (g_u + f_v + k^2 \beta \ell(u_0))^2}$$
   and hence
   $$\delta(k^2) = \sqrt{\frac{\lvert (f_u - g_v + k^2(D_v - D_u))^2 + 4 g_u (f_v + k^2 \beta \ell(u_0)) \rvert}{(f_u - g_v + k^2(D_v - D_u))^2 + (g_u + f_v + k^2 \beta \ell(u_0))^2}}.$$
   This identity holds whenever the mode discriminant $\Delta_k = (f_u - g_v + k^2(D_v - D_u))^2 + 4 g_u (f_v + k^2 \beta \ell(u_0))$ is nonnegative (in particular for the MOMOS model, where $g_u, f_v, \beta \ell(u_0) > 0$). When $\Delta_k < 0$, the square root $\sqrt{\Delta_k} = i\sqrt{-\Delta_k}$ is purely imaginary, so conjugation changes the denominator product to $4 |g_u| \lvert g_u - (f_v + k^2 \beta \ell(u_0)) \rvert$ and $\delta(k^2) = \sqrt{-\Delta_k} / \lvert g_u - (f_v + k^2 \beta \ell(u_0)) \rvert \le 1$, whereas the printed formula can strictly exceed $1$.
   On the linear Hurwitz-stable chemotaxis system `nonNormalityComplexWitness` ($D_u = D_v = \beta = 1$, $f(u,v) = -u - 3v$, $g(u,v) = u - v$, $\ell = \mathrm{id}$, equilibrium $(0, 0)$, $k^2 = 1$), $\Delta_k = -12 < 0$, $\delta(1) = \sqrt{3}/2 < 1$, and the printed formula gives $\sqrt{3} > 1$; likewise on `nonNormalityComplexConstEllWitness` ($\ell \equiv 1$), $\Delta_k = -8 < 0$, $\delta(1) = 2\sqrt{2}/3 < 1$, and the printed formula gives $2\sqrt{2} > 1$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2501_08757/Errata.lean`):
   - `Papers.arxiv_2501_08757.nonNormalityComplexWitness_nonNormality_mismatch`
   - `Papers.arxiv_2501_08757.nonNormalityComplexConstEllWitness_nonNormality_mismatch`
4. **Sharp amended theorems** (`Papers/arxiv_2501_08757/NonNormality.lean`):
   - `Papers.arxiv_2501_08757.ChemotaxisPDE.eigvecOrthogonality_eq_nonNormalityFormula_of_disc_nonneg` ($\Delta_k \ge 0$, $g_u \ne 0$)
   - `Papers.arxiv_2501_08757.ChemotaxisPDE.eigvecOrthogonality_complex_eq` ($\Delta_k < 0$)

---

### 2. Asymptotic Derivative vs. Logarithmic Rate (`t → ∞`) and One-Sided Initial Limit (`t → 0⁺`) (Section 3.2, lines 325–333)

1. **Source location**: `main_arxiv.tex`, Section 3.2, lines 325–333.
2. **Mathematical explanation**:
   - Line 326 equates $\lim_{t \to \infty} \frac{d \rho_k(t)}{dt} = \lim_{t \to \infty} \frac{d}{dt}\|e^{t J_k}\| = \lim_{t \to \infty} t^{-1} \log \|e^{t J_k}\| = \alpha(J_k)$. Whenever $J_k$ is Hurwitz stable ($\alpha(J_k) < 0$), $\rho_k(t) \to 0$ as $t \to \infty$, so $\frac{d}{dt}\rho_k(t)$ cannot converge to $\alpha(J_k) < 0$ (any eventual derivative converging to $\alpha(J_k) < 0$ would force $\rho_k(t) < 0$). The quantity converging to $\alpha(J_k)$ is the logarithmic rate $t^{-1} \log \rho_k(t)$ (or $\frac{d}{dt}\log \rho_k(t)$).
   - Line 330 writes a two-sided limit $\lim_{t \to 0}$ instead of the right-hand limit $\lim_{t \to 0^+}$ (the cited reference Trefethen and Embree [16, Eq. (14.2), p. 137] takes $t \downarrow 0$). As $t \to 0^-$, $t^{-1} \log \|e^{t J_k}\|$ converges to $-r(-J_k)$ (the smallest eigenvalue of $H(J_k)$), which differs strictly from $r(J_k)$ whenever $H(J_k)$ is not a scalar multiple of the identity (for instance, on `momosBenchmark (1/20) (1/2)` at $k^2 = 1$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2501_08757/Errata.lean`):
   - `Papers.arxiv_2501_08757.tendsto_amplificationEnvelope_atTop_zero_of_isHurwitzStable`
   - `Papers.arxiv_2501_08757.not_exists_hasDerivAt_amplificationEnvelope_tendsto_spectralAbscissa`
   - `Papers.arxiv_2501_08757.amplificationEnvelope_limit_atTop_momosBenchmark`
   - `Papers.arxiv_2501_08757.amplificationEnvelope_deriv_tendsto_zero_ne_spectralAbscissa`
   - `Papers.arxiv_2501_08757.tendsto_inv_mul_log_l2_opNorm_exp_nhdsLT`
   - `Papers.arxiv_2501_08757.not_tendsto_inv_mul_log_amplificationEnvelope_nhdsNE_momosBenchmark`
4. **Sharp amended theorems** (`Papers/arxiv_2501_08757/TransientDynamics.lean`, `PaperLib/Analysis/Matrix/TransientGrowth/Basic.lean`):
   - `Papers.arxiv_2501_08757.ChemotaxisPDE.tendsto_inv_mul_log_amplificationEnvelope_atTop`
   - `Papers.arxiv_2501_08757.ChemotaxisPDE.tendsto_amplificationEnvelope_sub_one_div_nhdsGT`
   - `Papers.arxiv_2501_08757.ChemotaxisPDE.tendsto_inv_mul_log_amplificationEnvelope_nhdsGT`

---

### 3. Unsatisfiability of Case 3 and Boundary `D_u D_v = β² ℓ(u₀)² / 4` (Section 3.2 & Section 4.2, lines 412–417, 421–463, 772–819)

1. **Source location**: `main_arxiv.tex`, Section 3.2 (Eq. (14), Eq. (15), Proposition 2, lines 412–417, 421–463) and Section 4.2 (Table 3, lines 772–819).
2. **Mathematical explanation**:
   - Under $D_u, D_v \ge 0$, $\mathrm{tr}(J_0) < 0$, non-reactivity of $J_0$ ($f_u g_v \ge (f_v + g_u)^2 / 4$, forcing $f_u, g_v \le 0$), and $|\beta \ell(u_0)| \le 2\sqrt{D_u D_v}$, AM–GM and Cauchy–Schwarz imply
     $$A + \frac{(f_v + g_u)\beta \ell(u_0)}{2} = D_u g_v + D_v f_u + \frac{(f_v + g_u)\beta \ell(u_0)}{2} \le 0,$$
     and $\tilde{h}(k^2) \ge 0$ for all $k^2 \ge 0$. Hence Eq. (14) ($-\frac{(f_v + g_u)\beta\ell(u_0)}{2} < A < 0$) is unsatisfiable, Case 3 of Proposition 2 and Table 3 is empty, and reactivity of $J_k$ occurs if and only if Case 1 ($|\beta \ell(u_0)| > 2\sqrt{D_u D_v}$) or Case 2 ($J_0$ reactive) holds.
   - In Case 2, the boundary $D_u D_v = \beta^2 \ell(u_0)^2 / 4$ sets the quadratic coefficient $\tilde{a} = D_u D_v - \beta^2 \ell(u_0)^2 / 4$ of $\tilde{h}(k^2)$ to zero (witnessed by `momosBenchmark (9/800000) (9/2000)`), so the quadratic root formula Eq. (15) divides by zero unless treated linearly.
3. **Compiling Lean results** (`Papers/arxiv_2501_08757/TransientDynamics.lean`, `Papers/arxiv_2501_08757/Errata.lean`):
   - `Papers.arxiv_2501_08757.case3_eq_k2minimo2_unsatisfiable`
   - `Papers.arxiv_2501_08757.case2_quad_coeff_zero_boundary`
4. **Sharp amended theorems** (`Papers/arxiv_2501_08757/TransientDynamics.lean`):
   - `Papers.arxiv_2501_08757.ChemotaxisPDE.not_isReactive_modeJacobian_of_not_isReactive_reactJacobian`
   - `Papers.arxiv_2501_08757.ChemotaxisPDE.exists_reactive_mode_iff`
   - `Papers.arxiv_2501_08757.ChemotaxisPDE.hermitianDispersion_neg_of_quad_zero_case2`
   - `Papers.arxiv_2501_08757.ChemotaxisPDE.optimalReturnTimeWavenumber` and `Papers.arxiv_2501_08757.ChemotaxisPDE.optimalReturnTimeWavenumber_min_dispersionPoly`

---

### 4. Pointwise vs. Supremum Kreiss Lower Bound Eq. (16) (Section 3.3, lines 498–507)

1. **Source location**: `main_arxiv.tex`, Section 3.3, Eq. (16) and the display following it (lines 498–507).
2. **Mathematical explanation**:
   Lines 499–506 state $\mathcal{K}(J_k) \le \rho_k(t) \le 2 e \mathcal{K}(J_k)$ for **all** $t \ge 0$. The upper bound $\rho_k(t) \le 2 e \mathcal{K}(J_k)$ holds for every $t \ge 0$, whereas the Kreiss lower bound applies to the supremum $\mathcal{K}(J_k) \le \sup_{t \ge 0} \rho_k(t)$. On any Hurwitz-stable mode $J_k$, $\mathcal{K}(J_k) \ge 1$ while $\rho_k(t) \to 0$ as $t \to \infty$, so $\rho_k(t) < \mathcal{K}(J_k)$ for all sufficiently large $t$. Moreover, on `momosBenchmark (1/20) (4/5)` at $k^2 = 1$, $J_1$ is Hurwitz stable with $\mathcal{K}(J_1) \ge 10/9 > 1 = \rho_1(0)$, so the pointwise inequality also fails at $t = 0$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2501_08757/Errata.lean`):
   - `Papers.arxiv_2501_08757.not_kreissConst_le_amplificationEnvelope_forall_nonneg`
   - `Papers.arxiv_2501_08757.not_kreissConst_le_amplificationEnvelope_momosBenchmark`
   - `Papers.arxiv_2501_08757.amplificationEnvelope_zero_lt_kreissConst_momosBenchmark`
4. **Sharp amended theorems** (`Papers/arxiv_2501_08757/AmplificationBounds.lean`):
   - `Papers.arxiv_2501_08757.ChemotaxisPDE.kreissConst_le_sSup_amplificationEnvelope_of_hurwitz`
   - `Papers.arxiv_2501_08757.ChemotaxisPDE.amplificationEnvelope_le_two_mul_exp_one_mul_kreissConst`

---

### 5. Complex-Eigenvalue Klika Formula vs. Oscillatory Envelope (Section 3.3, lines 522–529)

1. **Source location**: `main_arxiv.tex`, Section 3.3, lines 522–529.
2. **Mathematical explanation**:
   For complex conjugate eigenvalues $\lambda_\pm = \Re\lambda \pm i \Im\lambda$ ($\Im\lambda > 0$), line 524 prints $\chi(t) := e^{\Re\lambda t}(\delta^{-1}[1 - e^{-2\delta \Im\lambda t}] + 1)$, followed on line 528 by $\overline{\chi}(t) = 2 \delta^{-1} e^{\Re\lambda t} |\sin(\Im\lambda t)|$ described as the envelope of $\chi(t)$. In fact, $\overline{\chi}(t)$ equals the complex-eigenvalue difference norm $|\delta^{-1}(e^{\lambda_+ t} - e^{\lambda_- t})|$, whereas the expression on line 524 equals $1$ at $t = 0$ (while $\overline{\chi}(0) = 0$) and is strictly smaller than $\overline{\chi}(t_0)$ at $t_0 = \pi / (2 \Im\lambda)$ whenever $0 < \delta < 1$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2501_08757/Errata.lean`):
   - `Papers.arxiv_2501_08757.klikaChiComplexPrinted_mismatch_witness`
   - `Papers.arxiv_2501_08757.klikaChiComplexPrinted_mismatch_constEll_witness`
4. **Sharp amended theorems** (`Papers/arxiv_2501_08757/AmplificationBounds.lean`):
   - `Papers.arxiv_2501_08757.ChemotaxisPDE.norm_exp_sub_conj_div_eq_klikaChiBarComplex`
   - `Papers.arxiv_2501_08757.ChemotaxisPDE.klikaChiBarComplex_le_peakTimeComplex`

---

### 6. Reversed `q^{1/4}` Thresholds and Omitted `-(k₂ - k₁)²` in MOMOS Cases 2 and 3 (Section 4, lines 598, 601, 604, 614)

1. **Source location**: `main_arxiv.tex`, Section 4, lines 595–615.
2. **Mathematical explanation**:
   - In the MOMOS model with positive parameters, $J_0$ is reactive ($A_3 > 2 A_2$, i.e. $|k_2 - k_1| > \sqrt{8 k_2 \sqrt{c q}}$) if and only if $q^{1/4} < \frac{|k_2 - k_1|}{\sqrt{8 k_2 \sqrt{c}}}$. Lines 598 and 601 print the opposite inequality directions (`>` in Case 2 and `<` in Case 3). Under the literal printed Case 2 condition (`momosBenchmark (1/20) (1/10)`), all positivity and Case 2 inequalities hold while every mode $J_k$ ($k^2 \ge 0$) is non-reactive.
   - Line 604 writes $\sqrt{8 k_2 \sqrt{c q}}$ instead of $\sqrt{8 k_2 \sqrt{c q} - (k_2 - k_1)^2}$ (omitting $-A_3^2 = -(k_2 - k_1)^2$). Moreover, by Note 3, Case 3 is empty in MOMOS as well, and the small bottom-left reactive region noted at line 614 (e.g. `momosBenchmark (9/800000) (1/1000)`) belongs to Case 2 ($J_0$ reactive).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2501_08757/Errata.lean`):
   - `Papers.arxiv_2501_08757.momosCase2_threshold_reversal_counterexample`
   - `Papers.arxiv_2501_08757.momosBottomLeft_case2_not_case3`
   - `Papers.arxiv_2501_08757.momosCase3_printed_sqrt_gt_true`
4. **Sharp amended theorems** (`Papers/arxiv_2501_08757/MomosModel.lean`):
   - `Papers.arxiv_2501_08757.MomosParameters.isReactive_reactJacobian_posEquilib_iff`
   - `Papers.arxiv_2501_08757.MomosParameters.isReactive_reactJacobian_posEquilib_iff_rpow`
   - `Papers.arxiv_2501_08757.MomosParameters.not_exists_reactive_mode_of_momosCase3`
   - `Papers.arxiv_2501_08757.MomosParameters.exists_reactive_mode_posEquilib_iff`

---

### 7. Sign of the 1D Stuart–Landau Cubic Coefficient `c₃` for Small `q` (Section 5, line 930)

1. **Source location**: `main_arxiv.tex`, Section 5, lines 926–930.
2. **Mathematical explanation**:
   Along the critical Turing bifurcation curve $\beta = \beta_c(q)$ for the benchmark parameters ($D_u = D_v = 0.6$, $k_1 = 0.4$, $k_2 = 0.6$, $c = 0.8$), line 930 states that the 1D Stuart–Landau cubic coefficient $c_3$ is negative for all $q \ge 0$. At $q = 0$, no homogeneous equilibrium exists ($f(u,v) + g(u,v) = c = 0.8 \ne 0$). For $q > 0$, writing $r := k_c^2 = \sqrt{\frac{10}{3}\sqrt{\frac{4}{5} q}}$, exact multiple-scales reduction yields
   $$c_3 = \frac{r^4 (100 - 305 r - 1014 r^2 - 1089 r^3 - 594 r^4 - 162 r^5)}{2560 (5 + 11 r + 9 r^2 + 3 r^3)}.$$
   This expression is strictly negative (supercritical) for all $q \ge 9/50000 = 0.00018$ (including the paper's benchmark values $q = 0.0196639$ and $q = 0.0433$), but strictly positive (subcritical, with $O(\varepsilon^3)$ steady-state bifurcation shift $\beta_2 = -c_3 / c_{1,\mathrm{slope}} < 0$) for $0 < q \le 9/800000$ (e.g. $c_3 = 2910499 / 7927040000000 > 0$ at $q = 9/800000$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2501_08757/WeaklyNonlinear.lean`, `Papers/arxiv_2501_08757/Errata.lean`):
   - `Papers.arxiv_2501_08757.momosBenchmark_zero_no_equilibrium`
   - `Papers.arxiv_2501_08757.momosBenchmark_subcritical_1d_witness`
   - `Papers.arxiv_2501_08757.MomosParameters.stuartLandauC3_momosBenchmark_pos`
   - `Papers.arxiv_2501_08757.MomosParameters.stuartLandauC3_momosBenchmark_eval_9_800000`
4. **Sharp amended theorems** (`Papers/arxiv_2501_08757/WeaklyNonlinear.lean`):
   - `Papers.arxiv_2501_08757.MomosParameters.stuartLandauC3_momosBenchmark_eq`
   - `Papers.arxiv_2501_08757.MomosParameters.stuartLandauC3_momosBenchmark_neg` (supercritical for all $q \ge 9/50000$)
   - `Papers.arxiv_2501_08757.MomosParameters.stuartLandauC3_momosBenchmark_neg_0196639`
   - `Papers.arxiv_2501_08757.MomosParameters.stuartLandauC3_momosBenchmark_neg_0433`

## Source & Attribution

- **Title**: *Transient Instability and Patterns of Reactivity in Diffusive-Chemotaxis Soil Carbon Dynamics*
- **Author(s)**: Fasma Diele, Andrew L. Krause, Deborah Lacitignola, Carmela Marangi, Angela Monti, Edgardo Villar-Sepúlveda
- **Copyright**: Copyright © 2025 Fasma Diele, Andrew L. Krause, Deborah Lacitignola, Carmela Marangi, Angela Monti, Edgardo Villar-Sepúlveda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.08757 (`arXiv:2501.08757`); DOI: https://doi.org/10.1007/s11538-025-01543-w; Diele, F., Krause, A.L., Lacitignola, D. et al. Transient Instability and Patterns of Reactivity in Diffusive-Chemotaxis Soil Carbon Dynamics. Bull Math Biol 87, 162 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Breakdown

| Module (`Papers/arxiv_2501_08757/`) | Lines | Role |
|:--- | ---: |:--- |
| `LinearStability.lean` | 1,206 | General chemotaxis PDE (`ChemotaxisPDE`), Gateaux linearization, plane-wave reduction, dispersion polynomial, and Turing instability criterion (Section 2) |
| `NonNormality.lean` | 983 | Mode eigenvalues/eigenvectors, non-normality measure `δ(k²)`, real and complex formulas, normality characterization, and equal-diffusion decay (Section 3.1) |
| `TransientDynamics.lean` | 948 | Amplification envelope `ρ_k(t)`, initial/asymptotic limits, `J₀` reactivity, Hermitian dispersion classification, Case 3 impossibility, and optimal return-time wavenumber selection (Section 3.2 & Section 4.2) |
| `AmplificationBounds.lean` | 1,437 | Eigenvector condition bound, Kreiss resolvent/Laplace bounds, `2 × 2` Kreiss upper bound, real/oscillatory Klika estimates, orthogonal Schur bridge, and high-wavenumber asymptote (Section 3.3 & Section 4.1) |
| `MomosModel.lean` | 1,145 | Diffusive-chemotaxis MOMOS model (`MomosParameters`), equilibria, unconditional `P₀` stability, `β_c`, reactivity thresholds, comparative statics, and `H¹` heterogeneity functionals (Section 4) |
| `WeaklyNonlinear.lean` | 1,196 | 1D PDE two-harmonic expansion, critical null vectors, 1D Stuart–Landau cubic coefficient `c₃` sign classification, benchmark `(0.0433, 0.806)` verification, and 2D cosine heterogeneity (Section 5 & Section 4.1) |
| `Errata.lean` | 1,168 | Machine-checked counterexamples on genuine `ChemotaxisPDE` and `MomosParameters` carriers for all seven documented statement discrepancies |
| `../arxiv_2501_08757.lean` | 70 | Umbrella module re-exporting all seven submodules |
| **Total** | **8,153** | |

## Source-to-Lean Correspondence

| Paper Item (`main_arxiv.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Eq. (1), Eq. (2), Eq. (3) | `LinearStability.lean` | `ChemotaxisPDE`, `pdeRhsU`, `pdeRhsV`, `reactJacobian`, `IsHomogStable`, `isHomogStable_iff` |
| Sec. 2, Eq. (4), Eq. (5), Eq. (6) | `LinearStability.lean` | `linRhsU`, `linRhsV`, `hasDerivAt_pdeRhsU_perturb`, `hasDerivAt_pdeRhsV_perturb`, `modeJacobian`, `linRhs_planeWave_eq` |
| Sec. 2, Eq. (7), `h(k²)` display, Eq. (8), Eq. (9), Eq. (10), Eq. (11) | `LinearStability.lean` | `dispersionPoly`, `dispersionDisc`, `turingLowerSq`, `turingUpperSq`, `modeJacobian_spectralAbscissa_pos_iff_dispersionPoly_neg`, `exists_unstable_mode_iff_turingCond`, `no_diffusion_turing_of_diag_nonpos` |
| Sec. 3.1, Eq. (12) & normality extremes | `NonNormality.lean`, `Errata.lean` | `eigenvaluePlus`, `eigenvalueMinus`, `unitEigvecPlus`, `unitEigvecMinus`, `eigvecOrthogonality`, `eigvecOrthogonality_eq_nonNormalityFormula_of_disc_nonneg`, `eigvecOrthogonality_complex_eq`, `eigvecOrthogonality_eq_zero_iff`, `eigvecOrthogonality_eq_one_iff_isStarNormal`, `eigvecOrthogonality_strictAntiOn_of_du_eq_dv` |
| Sec. 3.2, Proposition 1, Eq. (13), Eq. (15), Proposition 2 | `TransientDynamics.lean`, `Errata.lean` | `amplificationEnvelope`, `tendsto_inv_mul_log_amplificationEnvelope_atTop`, `tendsto_inv_mul_log_amplificationEnvelope_nhdsGT`, `amplificationEnvelope_bracket`, `isReactive_reactJacobian_iff`, `hermitianDispersion`, `not_isReactive_modeJacobian_of_not_isReactive_reactJacobian`, `exists_reactive_mode_iff` |
| Sec. 3.3, Eq. (16), Kreiss & Klika bounds (Eq. (17), Eq. (18)) | `AmplificationBounds.lean`, `Errata.lean` | `amplificationEnvelope_le_cond_mul_exp`, `kreissConst`, `kreissConst_le_sSup_amplificationEnvelope_of_hurwitz`, `amplificationEnvelope_le_two_mul_exp_one_mul_kreissConst`, `klikaChiReal`, `klikaChiStarReal`, `klikaChiReal_le_amplificationEnvelope`, `amplificationEnvelope_le_exp_add_klikaChiReal`, `klikaChiBarComplex_le_peakTimeComplex` |
| Sec. 4, Eq. (19), Eq. (20), Eq. (21) | `MomosModel.lean` | `MomosParameters`, `toChemotaxisPDE`, `isEquilibrium_iff`, `isHomogStable_posEquilib`, `critBeta`, `hasTuringCond_posEquilib_iff_chemCond`, `hasTuringCond_posEquilib_iff_critBeta_lt`, `no_turing_at_beta_zero` |
| Sec. 4 & Sec. 6, MOMOS reactivity thresholds & comparative statics | `MomosModel.lean`, `Errata.lean` | `reactivityThresholdBeta`, `isReactive_reactJacobian_posEquilib_iff_rpow`, `not_exists_reactive_mode_of_momosCase3`, `exists_reactive_mode_posEquilib_iff`, `exists_stable_reactive_mode_of_momosCase1`, `critBeta_strictMonoOn_q`, `critBeta_strictAntiOn_c`, `reactivityThresholdBeta_strictMonoOn_q`, `momosParameters_nonvacuous_intended` |
| Sec. 4.1–4.2, benchmark `(0.0433, 0.806)`, Table 3, Eq. (22) | `TransientDynamics.lean`, `AmplificationBounds.lean`, `MomosModel.lean`, `WeaklyNonlinear.lean` | `optimalReturnTimeWavenumber_min_dispersionPoly`, `tendsto_klikaChiStarReal_atTop_of_du_eq_dv`, `momosBenchmark_subcritical_reactive_regime`, `heterogeneity1D_cos_eq`, `heterogeneity2D_cos_eq` |
| Sec. 5, 1D weakly nonlinear Stuart–Landau reduction | `WeaklyNonlinear.lean`, `Errata.lean` | `pdeRhsU1D`, `pdeRhsV1D`, `critWavenumberSq`, `stuartLandauC1Slope`, `stuartLandauC3`, `pdeRhs1D_stuartLandau_expansion`, `stuartLandauC3_momosBenchmark_eq`, `stuartLandauC3_momosBenchmark_neg`, `stuartLandauC3_momosBenchmark_pos` |
