# Entropy of Spatial Network with Applications to Non-Extensive Statistical Mechanics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, variational maximization theorems, ensemble and conditional Tsallis/Shannon entropy bounds, and spatial network applications in `arXiv:2502.13225v1`.

## Formalization Notes

Mathematical discrepancies identified in the compiled LaTeX source (`manu.tex`, `arXiv:2502.13225v1`) during formalization:

1. **Non-extensive Tsallis entropy of the Erdős–Rényi ensemble (Section 2, Eq. (4), `manu.tex:187`, and Section 4, Remark 5, `manu.tex:269`)**:
   - **Compiled claim**: For an Erdős–Rényi random graph on $n$ vertices with $c_n = n(n-1)/2$ independent edges and edge probability $p$, Eq. (4) writes
     $$H^T(\mathcal{G}) = \frac{c_n}{1-q}\big[p^q + (1-p)^q - 1\big] = c_n H_2^T(p),$$
     and Remark 5 (Eq. (16)) repeats $H^T(\mathcal{G} \mid \mathcal{X}) = H^T(\mathcal{G}) = \frac{c_n}{1-q}[(1/2)^{q-1} - 1]$ for the constant half-probability connection function $g \equiv 1/2$.
   - **Mathematical resolution**: Because Tsallis entropy of order $q \ne 1$ satisfies pseudo-additivity $H_q(A \otimes B) = H_q(A) + H_q(B) + (1-q) H_q(A) H_q(B)$ rather than extensivity, the exact ensemble Tsallis entropy over the $2^{c_n}$ graphs in $\mathcal{G}_{n,p}$ is
     $$H^T(\mathcal{G}_{n,p}) = \frac{1 - \big(p^q + (1-p)^q\big)^{c_n}}{q - 1} = \frac{1 - \big(1 + (1-q) H_2^T(p)\big)^{c_n}}{q - 1},$$
     which equals $c_n H_2^T(p)$ only in the Shannon limit $q \to 1$ or when $c_n \le 1$ ($n \le 2$). In particular, for $g \equiv 1/2$, $H^T(\mathcal{G} \mid \mathcal{X}) = H^T(\mathcal{G}_{n, 1/2}) = \frac{1 - 2^{(1-q)c_n}}{q - 1}$, whereas $\frac{c_n}{1-q}[(1/2)^{q-1} - 1]$ is the additive upper bound $c_n H_2^T(1/2)$. For all $q > 1$, $n \ge 3$, and $p \in (0, 1)$, strict subadditivity holds: $H^T(\mathcal{G}_{n,p}) < c_n H_2^T(p)$.
   - **Counterexample & formalized repair**:
     - `Papers.arxiv_2502_13225.ensembleTsallisEntropy_binomialRandom` (`Papers/arxiv_2502_13225/EnsembleEntropies.lean`) proves the exact formula for all $n$, $p \in [0, 1]$, and $q \ne 1$.
     - `Papers.arxiv_2502_13225.ensembleTsallisEntropy_binomialRandom_finThree_half` (`Papers/arxiv_2502_13225/EnsembleEntropies.lean`) proves the explicit counterexample on $n = 3$ vertices (`V = Fin 3`) with $p = 1/2$ and $q = 2$:
       $$H^T(\mathcal{G}_{3, 1/2}) = \frac{7}{8} < \frac{3}{2} = c_3 H_2^T(1/2).$$
     - `Papers.arxiv_2502_13225.ensembleTsallisEntropy_binomialRandom_lt_additive` establishes the strict inequality for all $q > 1$, $n \ge 3$, and $p \in (0, 1)$, while `Papers.arxiv_2502_13225.rcmCondTsallisEntropy_half` and `Papers.arxiv_2502_13225.rcmCondTsallisEntropy_half_finThree_counterexample` (`Papers/arxiv_2502_13225/ConditionalBounds.lean`) prove $H^T(\mathcal{G} \mid \mathcal{X}) = H^T(\mathcal{G}_{n, 1/2})$ for $g \equiv 1/2$ and give the explicit $n = 3, q = 2$ counterexample $7/8 < 3/2$ to Remark 5 Eq. (16).

2. **Sign of binary Shannon entropy in Section 4, Eq. (15) (`manu.tex:264`)**:
   - **Compiled claim**: Eq. (15) writes $H_2^S(g) = g \log(g) - (1-g)\log(1-g)$, omitting the leading minus sign on $g \log(g)$ (compare Definition 2, Eq. (2), `manu.tex:174`, $H^S(p) = -\sum_x p_x \ln p_x$).
   - **Counterexample & formalized repair**: At $g = 1/2$, $g \log g - (1-g)\log(1-g) = 0$, whereas the binary Shannon entropy is $H_2^S(1/2) = \ln 2 > 0$ (`Papers.arxiv_2502_13225.binShannonEntropy_sign_typo_counterexample` in `Papers/arxiv_2502_13225/ConditionalBounds.lean`, using `InformationTheory.binShannonEntropy_half`). In `Papers.arxiv_2502_13225.rcmCondShannonEntropy_eq_edgeCount_integral` (`Papers/arxiv_2502_13225/ConditionalBounds.lean`), the identity $H^S(\mathcal{G} \mid \mathcal{X}) = c_n \int_0^D f(x) H_2^S(g(x))\,dx$ is formalized with the standard nonnegative binary Shannon entropy $H_2^S(p) = -(p \ln p + (1-p)\ln(1-p))$.

3. **Monotonicity regime of Rayleigh connection probability with respect to $\eta$ (Section 5.1, Eq. (27), `manu.tex:349`)**:
   - **Compiled claim**: Referring to the Rayleigh fading connection function $g(x) = \beta e^{-(x/x_0)^\eta}$ (Eq. (27)), line 349 states: *"The connection probability $g$ increases with an increase in $\eta$."*
   - **Counterexample & formalized repair**: For $\beta > 0$ and $x_0 > 0$, $(x/x_0)^\eta$ strictly decreases with $\eta$ when $0 < x < x_0$, is identically $1$ when $x = x_0$, and strictly increases with $\eta$ when $x > x_0$ (for example, `Papers.arxiv_2502_13225.rayleighConnection_eta_counterexample` proves $g(2) = e^{-4} < e^{-2}$ when $\beta = 1, x_0 = 1$ and $\eta$ increases from $1$ to $2$). `Papers.arxiv_2502_13225.rayleighConnection_strictMono_eta_of_lt`, `Papers.arxiv_2502_13225.rayleighConnection_at_radius`, and `Papers.arxiv_2502_13225.rayleighConnection_strictAnti_eta_of_gt` (`Papers/arxiv_2502_13225/ConnectionModels.lean`) formalize all three regimes.

## Source & Attribution

- **Title**: *Entropy of spatial network with applications to non-extensive statistical mechanics*
- **Author(s)**: O. K. Kazemi, S. M. Taheri
- **Copyright**: Copyright © 2025 O. K. Kazemi, S. M. Taheri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.13225 (`arXiv:2502.13225v1`); arXiv cond-mat.stat-mech (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2502_13225/ConnectionModels.lean`](Papers/arxiv_2502_13225/ConnectionModels.lean) — Rayleigh fading connection function $g(x) = \beta e^{-(x/x_0)^\eta}$ (Eq. (27)), monotonicity in $x \ge 0$, exact monotonicity trichotomy in $\eta > 0$ ($x < x_0$, $x = x_0$, $x > x_0$) with counterexample `rayleighConnection_eta_counterexample`, hard-disk limit as $\eta \to \infty$, three-dimensional unit-ball pair distance density $f(x) = 3x^2(1 - \frac{3}{4}x + \frac{1}{16}x^3)$ (Eq. (28)) and its normalization on $[0, 2]$, and MIMO connection function (Eq. (29)).
- [`Papers/arxiv_2502_13225/VariationalMaximization.lean`](Papers/arxiv_2502_13225/VariationalMaximization.lean) — Lagrange multiplier profile $\psi(x)$ and maximum Tsallis/Shannon connection probability $\tilde{g}(x)$ (Remark 6, Eqs. (17)–(20)), positivity and $(0, 1)$-range bounds, Euler–Lagrange first-order stationarity and interior uniqueness, global constrained optimality (`tsallisLagrangianIntegrand_le`, `integral_binTsallisEntropy_le_of_constraints`) for all $q > 0$, a.e.-positive densities $f$ (allowing endpoint-vanishing densities), and unrestricted-sign multipliers satisfying $1 - (1 - q)\psi(x) > 0$, plus convergence to the Shannon-maximizing connection probability as $q \to 1$.
- [`Papers/arxiv_2502_13225/EnsembleEntropies.lean`](Papers/arxiv_2502_13225/EnsembleEntropies.lean) — graph-ensemble Shannon and Tsallis entropies (Defs. 1–2, Eq. (5)), exact Erdős–Rényi ensemble Shannon and non-extensive Tsallis formulas (Eqs. (3)–(4)), conditional entropies for spatial random connection models (Eq. (8)), and Theorem 3 (Eq. (9)) two-sided conditional/subadditive sandwich $H^T(\mathcal{G} \mid \mathcal{X}) \le H^T(\mathcal{G}) \le c_n H_2^T(\bar{p})$.
- [`Papers/arxiv_2502_13225/ConditionalBounds.lean`](Papers/arxiv_2502_13225/ConditionalBounds.lean) — Remark 4 (Eqs. (13)–(15)) edgewise and radial-density conditional entropy bounds (with Eq. (15) sign-typo counterexample `binShannonEntropy_sign_typo_counterexample`), Remark 5 (Eq. (16)) hard-disk vanishing and half-probability specializations (with counterexample `rcmCondTsallisEntropy_half_finThree_counterexample`), $q$-th connection moments $\mu_q$ (Eq. (21)), and Theorem 7 (Eqs. (22)–(23)) quadratic Shannon moment lower bound $n(n-1)(\mu_1 - \mu_2) \le H^S(\mathcal{G} \mid \mathcal{X})$ and uniform Tsallis upper bound $H^T(\mathcal{G} \mid \mathcal{X}) \le c_n$.
- [`Papers/arxiv_2502_13225/UnitBall3D.lean`](Papers/arxiv_2502_13225/UnitBall3D.lean) — normalized three-dimensional Lebesgue probability measure `unitBall3DMeasure` on the closed unit ball $B_3 \subset \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) and first-principles derivation (`map_dist_unitBall3DMeasure`) of the Section 5.1 Eq. (28) pairwise Euclidean distance density law directly from 3D Lebesgue volume.
- [`Papers/arxiv_2502_13225/Applications.lean`](Papers/arxiv_2502_13225/Applications.lean) — constraint proportionality invariance (Section 4, Remark 6), 3D unit-ball spatial network entropy formulas and unconditional `unitBall3DMeasure` specializations (`rcmAvgEdgeProb_unitBall3DMeasure`, `rcmCondShannonEntropy_unitBall3DMeasure`, `rcmCondTsallisEntropy_unitBall3DMeasure_le`, `unitBall3DMeasure_rayleigh_moment_diff_le_condShannon`, `unitBall3DMeasure_rayleigh_condTsallis_le_edgeCount`), discrete mean squared error criterion (Section 5.2), and joint non-vacuity realizations (`spatialRayleighModel_joint_bounds`, `unitBall3DMeasure_spatialRayleigh_joint_bounds`, `integral_binTsallisEntropy_unitBall3D_sublinear_negMul_le`).
- `## Formalization Notes` — mathematical corrections and counterexamples for `arXiv:2502.13225v1`.

## Formalization Scope

- Every theorem, proposition, remark, and equation in `manu.tex` is formalized in `namespace Papers.arxiv_2502_13225` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`SimpleGraph`, `MeasureTheory.Measure`, `InformationTheory.tsallisEntropy`, `InformationTheory.binTsallisEntropy`, `ProbabilityTheory.rcmLaw`).
- Numerical plots and empirical simulation figures in Section 5 (`fig1.png`, `fig3.png`, `st1.png`, `fig5.png`, Table 1) are outside theorem scope; all underlying analytical formulas, connection models, density normalizations, MSE definitions, and entropy bounds are proved.
- All declarations compile with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
