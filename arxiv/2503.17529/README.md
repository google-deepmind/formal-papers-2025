# Network-Driven Global Stability Analysis: SVIRS Epidemic Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical model, equilibrium analysis, next-generation basic reproduction number, and Lyapunov global asymptotic stability theorems from Madhab Barman and Nachiketa Mishra, *Network-Driven Global Stability Analysis: SVIRS Epidemic Model* (`arXiv:2503.17529v1`).

## Formalization Notes

The following mathematical and typographical discrepancies were identified in `main.tex` (`arXiv:2503.17529v1`) during formalization and addressed in the Lean 4 modules. Note on numbering: in `main.tex`, the heading `section{Equilibria}` omits the leading backslash, so LaTeX compiles the Equilibria material inside Section 1 (Eqs. (1.4)–(1.12)), numbers *Global Stability* as Section 2 (Lemma 2.1, Theorem 2.2, Eqs. (2.1)–(2.12)), and numbers *Numerical Results and Discussions* as Section 3 (Figures 2–7). All section, equation, lemma, theorem, and figure numbers below follow the compiled numbering of `arXiv:2503.17529v1`.

### 1. Backward Bifurcation in Theorem 2.2(a) when $\eta > 0$ (`main.tex:339-344`, `main.tex:405-432`)

- **Source location**: Section 2 (*Global Stability*), Theorem 2.2(a) (`main.tex:339-344`) and Lyapunov derivative estimate Eq. (2.6) (`main.tex:405-432`).
- **Note**: Theorem 2.2(a) states without restricting the post-recovery immunity waning rate $\eta$ or vaccine ineffectiveness $\sigma$ that the disease-free equilibrium $\mathbf{D} = (S_0, V_0, 0)$ is globally asymptotically stable whenever $\mathcal{R}_0 < 1$. When $\eta > 0$ and $\sigma > 0$, post-recovery return to the susceptible class can induce a backward bifurcation in which a strictly positive endemic equilibrium coexists with $\mathbf{D}$ at $\mathcal{R}_0 < 1$. In the Lyapunov estimate Eq. (2.6) (`main.tex:418-419`), expanding $[\xi - \eta + p S_0 / V_0]^2 = (\xi + p S_0 / V_0)^2 - 2\eta(\xi + p S_0 / V_0) + \eta^2$ shows that dropping $-\eta$ omits both $-2\eta(\xi + p S_0 / V_0)$ and $+\eta^2$, and the $+\eta^2$ term violates $[\xi - \eta + p S_0 / V_0]^2 \le [\xi + p S_0 / V_0]^2$ whenever $\eta > 2(\xi + p S_0 / V_0)$. Moreover, the infection-coupled term $-\eta (S - S_0) I / S_0$ from Eq. (2.5) (`main.tex:378, 395`) is omitted in Eq. (2.6) (`main.tex:406`), even though it is strictly positive whenever $\eta > 0$, $S < S_0$, and $I > 0$ (and `main.tex:407` writes $1 + V_0/S_0 - N/S_0$ with $S_0 + V_0 = N$).
- **Lean counterexample**: `Papers.arxiv_2503_17529.counterexample_not_tendsto_dfe` (`Papers/arxiv_2503_17529/DiseaseFreeStability.lean`) constructs the explicit parameter tuple `counterexampleParams` with
  $$N = 24, \quad r = \frac{95}{96}, \quad \mu = \frac{1}{10}, \quad p = \frac{1}{2}, \quad \beta = \frac{111}{40}, \quad \xi = \frac{1}{100}, \quad \eta = 1, \quad \sigma = \frac{1}{10}, \quad \gamma = 11, \quad \varepsilon = 1$$
  on the connected two-vertex weighted graph $K_2$ (`counterexampleWeight`). All Table 1 parameter constraints hold and $\mathcal{R}_0 = 681 / 976 < 1$ (`counterexample_R0_lt_one`), yet $(3, 10, 1, 10)$ is a spatially uniform positive endemic equilibrium (`counterexample_endemic_isUniformEndemicEq`) whose constant trajectory solves both the full and reduced systems with positive initial data summing to $N = 24$ and does not converge to $\mathbf{D}$.
- **Amended statements**:
  1. `Papers.arxiv_2503_17529.dfe_globallyAsymptoticallyStable_of_eta_zero`: proves Lyapunov stability and global exponential convergence to $\mathbf{D}$ for all $\mathcal{R}_0 < 1$ when $\eta = 0$ (matching the $\eta = 0$ setting of Theorem 2.2(b)).
  2. `Papers.arxiv_2503_17529.dfe_globallyAsymptoticallyStable_of_beta_N_lt`: proves Lyapunov stability and global exponential convergence to $\mathbf{D}$ for arbitrary $\eta \ge 0$ under the condition $\beta N < \mu + \gamma$ (which coincides with $\mathcal{R}_0 < 1$ when $\sigma = 1$ and covers the Section 3 Figure 6 parameter regime with $\eta = 0.03 > 0$).

### 2. Omitted Factors in the Rational Endemic Equilibrium Expressions (`main.tex:269-275`)

- **Source location**: Equilibria section (compiled within Section 1), Eq. (1.10) (`main.tex:269-275`).
- **Note**: Solving the linear subsystem Eq. (1.9) (`main.tex:263-264`) for $(S, V)$ in terms of $I$ and $R$ yields denominator
  $$(\mu + p + \beta I)(\mu + \xi + \beta \sigma I) - \xi p$$
  and numerator for $S$ equal to
  $$\mu N\big(\xi + (1 - r)(\mu + \beta \sigma I)\big) + (\mu + \xi + \beta \sigma I)\eta R.$$
  In Eq. (1.10), the factor $I$ in $(\mu + p + \beta I)$ is omitted in both denominators, and the factor $R$ multiplying $\eta$ is omitted in the numerator of $S$.
- **Lean resolution**: Corrected in `endemicDenom` and `endemicS` (`Papers/arxiv_2503_17529/Equilibria.lean`) and proved equivalent to the equilibrium system Eq. (1.8) in `isUniformEndemicEq_iff_quad`.

### 3. Typographical Coefficient and Degenerate $\sigma = 0$ Case in the Endemic Quadratic (`main.tex:282-292`)

- **Source location**: Equilibria section (compiled within Section 1), Eq. (1.12) and following text (`main.tex:282-292`).
- **Note**: In the linear coefficient $b$ of $a I^2 + b I + c = 0$ (`main.tex:286`), the factor $(\mu + \xi)$ is printed as $(\mu + \sigma)$. Additionally, when $\sigma = 0$ (allowed by Table 1, $0 \le \sigma \le 1$, and used in Section 3 Figures 4 and 5), the leading coefficient $a = \frac{\beta \sigma \mu}{\mu + \eta}(\mu + \gamma + \eta)$ vanishes, so the equation reduces to the linear equation $b I + c = 0$ with $b = (\mu + \xi)\frac{\mu(\mu + \gamma + \eta)}{\mu + \eta} > 0$ rather than a quadratic solved by $(-b \pm \sqrt{b^2 - 4ac})/(2a)$.
- **Lean resolution**: Corrected in `endemicQuadB` and proved in `endemic_existsUnique_of_R0_gt_one` (`Papers/arxiv_2503_17529/Equilibria.lean`) across both regimes $\sigma > 0$ and $\sigma = 0$.

### 4. Typographical Omission in Eq. (2.3) (`main.tex:361`, `main.tex:379`)

- **Source location**: Section 2 (*Global Stability*), Eq. (2.3) (`main.tex:361`) and its substitution into Eq. (2.5) (`main.tex:379`).
- **Note**: The term $-\beta \sigma V_0 I$ in the $dV/dt$ equation is printed as $-\beta \sigma V_0$ at `main.tex:361` and `main.tex:379` (written correctly as $-\beta \sigma V_0 I$ at `main.tex:396`).
- **Lean resolution**: Formalized directly from the exact reduced system Eq. (2.1) in `dfeLyapunov_deriv_le_of_eta_zero` (`Papers/arxiv_2503_17529/DiseaseFreeStability.lean`).

### 5. Positive Birth/Death Rate ($\mu > 0$) and Nonempty Vertex Set ($|\mathcal{V}| \ge 1$) for Equilibria and Stability (`main.tex:109`, `main.tex:132`, `main.tex:149`, `main.tex:202-292`, `main.tex:339-344`, `main.tex:520`)

- **Source location**: Section 1 (`main.tex:109, 132`), Table 1 (`main.tex:149`), Equilibria section (`main.tex:202-292`), Theorem 2.2 (`main.tex:339-344`), and Section 3 (`main.tex:520`).
- **Note**: Section 1 states that model parameters are non-negative (`main.tex:132`) and Table 1 lists $\mu$ with units $\text{day}^{-1}$ without an explicit strict inequality, whereas the equilibrium and stability analyses implicitly require $\mu > 0$ (e.g., positive newborn inflow $\mu N$ at `main.tex:132`, $c = \frac{\mu(\mu+\gamma)(\mu+\xi+p)}{\beta}(1 - \mathcal{R}_0)$ in Eq. (1.12) at `main.tex:288`, $p/(p + r\mu) < 1$ at `main.tex:421`, and $\mu = 0.001$ fixed throughout Section 3 at `main.tex:520`). At $\mu = 0$, $S_0$ and $V_0$ (`main.tex:213`) become $0/0$ when $p = \xi = 0$ and the disease-free equilibrium is non-unique; Eq. (1.7) (`main.tex:246`) divides by $0$ when $\gamma = 0$; Eq. (1.8) (`main.tex:255`) forces $\gamma I = 0$ when $\eta = 0$, precluding a positive endemic equilibrium for $\gamma > 0$ even when $\mathcal{R}_0 > 1$; and the discriminant bound Eq. (2.6) (`main.tex:427`) degenerates to $0$. Similarly, the graph Laplacian matrix and next-generation spectral radius (`main.tex:109, 240-247`) require a nonempty finite graph ($|\mathcal{V}| = n \ge 1$).
- **Lean resolution**: `Papers.arxiv_2503_17529.Params` (`Papers/arxiv_2503_17529/Model.lean`) preserves Table 1's $\mu \ge 0$ (`μ_nonneg : 0 ≤ μ`), while equilibrium, spectral-radius, and global-stability theorems in `Equilibria.lean`, `DiseaseFreeStability.lean`, and `EndemicStability.lean` take the explicit hypothesis `(hμ : 0 < P.μ)` (and `[Nonempty V]` in `transitionMatrix_minEigenvalue` and `nextGenMatrix_realSpectralRadius_eq`).

## Source & Attribution

- **Title**: *Network-Driven Global Stability Analysis: SVIRS Epidemic Model*
- **Author(s)**: Madhab Barman, Nachiketa Mishra
- **Copyright**: Copyright © 2025 Madhab Barman, Nachiketa Mishra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.17529 (`arXiv:2503.17529v1`); DOI: https://doi.org/10.1142/S0218339025500093; *Journal of Biological Systems*, Vol. 13(2), 1–20 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all definitions, conservation and positivity invariants, equilibrium formulas, next-generation matrix spectral radius identity, discrete Green identities, and global asymptotic stability theorems from Sections 1–2 (Introduction, Equilibria, and Global Stability) of `arXiv:2503.17529v1`, together with an analytical verification of the Section 3 Figures 6 and 7 parameter regimes and a formal counterexample and adjusted formulations for Theorem 2.2(a) when post-recovery waning immunity $\eta > 0$ induces backward bifurcation (detailed in `## Formalization Notes`). The numerical ODE simulations on the 2,642-node Minnesota road graph in Section 3 (Figures 2–7) are empirical plots outside the analytical theorem scope.

## Module Overview

| Source Section (`arXiv:2503.17529v1`) | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1.1)–(1.3), Table 1) & Section 2 (Eq. (2.1)) | `Papers/arxiv_2503_17529/Model.lean` | Parameter record `Params`, full and reduced networked SVIRS ODE systems, per-node population conservation $S + V + I + R = N$, nonnegativity and $[0, N]$ forward invariance, strict positivity preservation, and equivalence between full and reduced systems. |
| Section 2 (Lemma 2.1, Corollaries 1 & 2) | `Papers/arxiv_2503_17529/GreenIdentity.lean` | Discrete Green's identity on weighted undirected graphs, vanishing sum of the graph Laplacian, reciprocal Laplacian identity, and quadratic/Goh–Volterra diffusion dissipation bounds. |
| Equilibria section (compiled within Section 1; Eqs. (1.5)–(1.8), (1.10), (1.12)) | `Papers/arxiv_2503_17529/Equilibria.lean` | Disease-free equilibrium $\mathbf{D} = (S_0, V_0, 0, 0)$, graph Laplacian matrix $L$, next-generation spectral radius $\rho(\mathbb{T}\Sigma^{-1}) = \mathcal{R}_0$, corrected endemic rational formulas and quadratic equation $a I^2 + b I + c = 0$, and existence and uniqueness of the endemic equilibrium $\mathbf{E}$ for $\mathcal{R}_0 > 1$ (including $\sigma = 0$). |
| Section 2 (Theorem 2.2(a), Eq. (2.6)) | `Papers/arxiv_2503_17529/DiseaseFreeStability.lean` | Compiling backward-bifurcation counterexample for $\eta > 0, \mathcal{R}_0 < 1$, negative definiteness of the quadratic form $T(S, V)$, and sharp global exponential stability of $\mathbf{D}$ for $\eta = 0, \mathcal{R}_0 < 1$ and for arbitrary $\eta \ge 0$ when $\beta N < \mu + \gamma$. |
| Section 2 (Theorem 2.2(b), Eqs. (2.9)–(2.12)) & Section 3 (Figures 6–7) | `Papers/arxiv_2503_17529/EndemicStability.lean` | Goh–Volterra Lyapunov functional $L_*(t)$, three-case AM–GM dissipation nonnegativity and zero-locus characterization, global asymptotic stability of $\mathbf{E}$ for $\eta = 0, \mathcal{R}_0 > 1$ via LaSalle's invariance principle, connected-graph single-source seeding extension, and verification of Section 3 Figures 6 and 7 parameter regimes. |
