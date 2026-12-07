# Predator-Prey Models with Memory and Kicks: Exact Solution and Discrete Maps with Memory (`arXiv:2509.18222v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vasily E. Tarasov, *Predator-prey models with memory and kicks: Exact solution and discrete maps with memory* (`arXiv:2509.18222v1`, DOI: `10.1002/mma.7510`).

## Formalization Notes

Four displayed equations in `Lotka-Volterra_ArXiV_.tex` (`arXiv:2509.18222v1`) contain sign, exponent, summation-index, or function-index discrepancies relative to the surrounding derivations. Each is documented below together with a compiling counterexample and the repaired formalization.

1. **Predator exponent sign in (LVE-Y-9) (`Lotka-Volterra_ArXiV_.tex`, line 286)**:
   - **Note**: Equation (LVE-Y-8) (line 278) derives $\ln Y_{n+1} - \ln Y_n = -c T + d T X_n$, which exponentiates to $Y_{n+1} = Y_n \exp\{(-c + d X_n) T\} = Y_n \exp\{(d X_n - c) T\}$. Equation (LVE-Y-9) (line 286) instead prints $Y_{n+1} = Y_n \exp\{-(d X_n - c) T\}$, inverting the sign of the exponent.
   - **Counterexample**: For $a = b = c = d = T = 1$ and $(x_0, y_0) = (2, 1)$, the exact predator state at $t = 2^-$ after the first kick at $t = T = 1$ (where $(X_1, Y_1) = (2 e, e^{-1})$) satisfies $Y_2 = e^{-1} \exp(2 e - 1) \ne e^{-1} \exp(-(2 e - 1))$, and likewise at the initial step $Y_0 \exp(-(d X_0 - c) T) = e^{-1} \ne e = Y_0 \exp((-c + d X_0) T)$. Formalized in `Papers.arxiv_2509_18222.erratum_lve_y_9_sign_counterexample` and `Papers.arxiv_2509_18222.erratum_lve_y_9_orbit_counterexample` (`Papers/arxiv_2509_18222/KickedLotkaVolterra.lean`).
   - **Formalized statement**: `kickedLVStep` and `kickedLVOrbit_snd_succ_of_pos` (`Papers/arxiv_2509_18222/KickedLotkaVolterra.lean`) use the exponent $(-c + d X_n) T = (d X_n - c) T$.

2. **Predator interaction exponent and sign in (LVE-Y-3F3)–(LVE-Y-3F6) (`Lotka-Volterra_ArXiV_.tex`, lines 424, 440, 456, 465)**:
   - **Note**: Starting from (LVE-Y-3F2) (lines 406–407), where the predator interaction term carries a $+d$ coefficient and fractional integral order $\beta \in (0, 1)$:
     - (LVE-Y-3F3) (line 424) prints $(t - kT)^{\alpha - 1}$ instead of $(t - kT)^{\beta - 1}$;
     - (LVE-Y-3F4) (line 440), (LVE-Y-3F5) (line 456), and (LVE-Y-3F6) (line 465) print $-\frac{d T^\beta}{\Gamma(\beta)}$ instead of $+\frac{d T^\beta}{\Gamma(\beta)}$ (which would contradict (LVE-Y-3F7) on line 483, where $+\frac{d T^\beta}{\Gamma(\beta)} X_n$ appears with a plus sign);
     - (LVE-Y-3F6) (line 465) also prints $\ln Y_m$ on the left-hand side instead of $\ln Y_n$.
   - **Counterexample**: For $c = d = T = x_0 = y_0 = 1$ and $\beta = 1/2$ at step $n = 2$ (where $X_1 = \exp(1 / \Gamma(3/2)) > 0$), $-\frac{c T^\beta}{\Gamma(\beta + 1)} 2^\beta - \frac{d T^\beta}{\Gamma(\beta)} X_1 \ne -\frac{c T^\beta}{\Gamma(\beta + 1)} 2^\beta + \frac{d T^\beta}{\Gamma(\beta)} X_1 = \ln Y_2 - \ln Y_0$. Formalized in `Papers.arxiv_2509_18222.erratum_lve_y_3f4_sign_counterexample` (`Papers/arxiv_2509_18222/FractionalLotkaVolterra.lean`).
   - **Formalized statement**: `fractionalLVPredatorSol`, `log_fractionalLVPredatorSol_sub_init_of_mem_Ioo`, `log_fractionalLVOrbit_snd_sub_init`, and `log_fractionalLVOrbit_snd_succ_sub_init` (`Papers/arxiv_2509_18222/FractionalLotkaVolterra.lean`) use $(t - kT)^{\beta - 1}$, $+\frac{d T^\beta}{\Gamma(\beta)}$, and $\ln Y_n$.

3. **Memory sum upper limit and sign in (LVE-X-3F7)–(LVE-Y-3F7) (`Lotka-Volterra_ArXiV_.tex`, lines 473–486)**:
   - **Note**: Subtracting (LVE-X-3F6) and (LVE-Y-3F6) (indexed up to $n - 1$, with the repaired $+\frac{d T^\beta}{\Gamma(\beta)}$ sign from Note 2) from (LVE-X-3F5) and (LVE-Y-3F5) (indexed up to $n$) yields sums over $k = 1, \dots, n - 1$ with $-\frac{b T^\alpha}{\Gamma(\alpha)} \sum_{k=1}^{n-1} Y_k \mathcal{V}_\alpha(n - k)$ for prey and $+\frac{d T^\beta}{\Gamma(\beta)} \sum_{k=1}^{n-1} X_k \mathcal{V}_\beta(n - k)$ for predator. Equations (LVE-X-3F7) (line 477) and (LVE-Y-3F7) (line 484) instead print the upper summation limit as $N - 1$ (where $N$ is undefined in this section), and (LVE-X-3F7) prints $+$ instead of $-$ before the prey memory sum (whereas (LVE-Y-3F7) already carries the consistent $+$ sign before the predator memory sum).
   - **Counterexample**: For $a = b = c = d = T = x_0 = y_0 = 1$, $\alpha = \beta = 1/2$, step $n = 2$, and mismatched upper bound $N = 1$, the printed prey step increment with upper limit $N - 1 = 0$ and reversed memory-sum sign differs strictly from the true step difference $\ln X_3 - \ln X_2$ (and likewise the printed predator increment with $N - 1 = 0$ omits the nonzero $k = 1$ memory term). Formalized in `Papers.arxiv_2509_18222.erratum_lve_x_3f7_upper_limit_counterexample` (`Papers/arxiv_2509_18222/FractionalLotkaVolterra.lean`).
   - **Formalized statement**: `fractionalLVLogIncX`, `fractionalLVLogIncY`, `fractionalLVLogIncX_eq_volterraSum_sub`, and `fractionalLVLogIncY_eq_volterraSum_sub` (`Papers/arxiv_2509_18222/FractionalLotkaVolterra.lean`) sum over $k \in \{1, \dots, n - 1\}$ with signs $-\frac{b T^\alpha}{\Gamma(\alpha)}$ for prey and $+\frac{d T^\beta}{\Gamma(\beta)}$ for predator.

4. **Swapped growth-rate indices $F_1, F_2$ in (KM-X-1)–(KM-Y-1) (`Lotka-Volterra_ArXiV_.tex`, lines 566–575)**:
   - **Note**: Equations (EQ-PP-F1a)–(EQ-PP-F1b) (lines 536–543) assign growth rate $F_1$ to $\ln X$ (order $\alpha_1$) and $F_2$ to $\ln Y$ (order $\alpha_2$), and (KM-X-2)–(KM-Y-2) (lines 583–590) evaluate with $F_1$ in $\ln X$ and $F_2$ in $\ln Y$. In the intermediate step (KM-X-1)–(KM-Y-1) (lines 568 and 573), $F_2$ and $F_1$ are accidentally transposed ($F_2$ inside the $I^{\alpha_1}_{RL,0+}$ integral for $\ln X$, and $F_1$ inside the $I^{\alpha_2}_{RL,0+}$ integral for $\ln Y$).
   - **Counterexample**: For constant growth rates $F_1(X, Y) = 1$ and $F_2(X, Y) = 2$ with $T = 1$, $\alpha_1 = \alpha_2 = 1/2$, $x_0 = y_0 = 1$, and $t = 3/2 \in (T, 2T)$, evaluating the transposed integral yields $\frac{2}{\Gamma(1/2)} (1/2)^{-1/2} \ne \frac{1}{\Gamma(1/2)} (1/2)^{-1/2} = \ln X(3/2) - \ln X(0)$. Formalized in `Papers.arxiv_2509_18222.erratum_km_x_1_swapped_F_counterexample` (`Papers/arxiv_2509_18222/FractionalKolmogorov.lean`).
   - **Formalized statement**: `log_fractionalKolmogorovPreySol_eq_rlKickIntegral` and `log_fractionalKolmogorovPredatorSol_eq_rlKickIntegral` (`Papers/arxiv_2509_18222/FractionalKolmogorov.lean`) pair $F_1$ with $\ln X$ (order $\alpha_1$) and $F_2$ with $\ln Y$ (order $\alpha_2$).

## Source & Attribution

- **Title**: *Predator-prey models with memory and kicks: Exact solution and discrete maps with memory*
- **Author(s)**: Vasily E. Tarasov
- **Copyright**: Copyright © 2025 Vasily E. Tarasov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.18222 (`arXiv:2509.18222v1`); DOI: https://doi.org/10.1002/mma.7510; Mathematical Methods in the Applied Sciences. 2021. Vol.44. No.14. P.11514-11525
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical derivation, exact continuous-time piecewise solution, exact discrete-time map with power-law fading memory, memoryless limit ($\alpha, \beta \to 1^-$), and linear specialization result across Sections 2–4 of `Lotka-Volterra_ArXiV_.tex` (`arXiv:2509.18222v1`) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without additional axioms or `sorry`. All declarations live inside `namespace Papers.arxiv_2509_18222`.

Four typographical sign, exponent, summation-limit, and index-swap discrepancies in intermediate or displayed equations of `arXiv:2509.18222v1` are amended in the formalization and accompanied by explicit counterexample theorems in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2509_18222/FractionalKernel.lean`](Papers/arxiv_2509_18222/FractionalKernel.lean): discrete power-law memory difference kernel $\mathcal{V}_\alpha(z) = (z + 1)^{\alpha - 1} - z^{\alpha - 1}$, power-law memory weight $M_\alpha(t, \tau)$ and Caputo fractional derivative identification, periodic Dirac kick measure $\mu_T = T \sum_{k=1}^\infty \delta_{kT}$ with exact sifting on $(0, t)$, shifted singular impulse response kernels $(t - kT)^{\alpha - 1}\theta(t - kT)$ with $(1 - \alpha)$-order Riemann–Liouville jump and inter-kick derivative annihilation, and discrete Volterra step-difference and telescoping identities.
- [`Papers/arxiv_2509_18222/KickedLotkaVolterra.lean`](Papers/arxiv_2509_18222/KickedLotkaVolterra.lean): Section 2 memoryless Lotka–Volterra model with periodic kicks ((LVE-X-2)–(LVE-Y-9)), exact piecewise-exponential solution, `tsum` and inter-kick representations, left limits at kick times ((XYn)), integrated Dirac-kick equations, inter-kick differential equations, discrete map derivation and uniqueness, and Note 1 counterexample ((LVE-Y-9)).
- [`Papers/arxiv_2509_18222/FractionalLotkaVolterra.lean`](Papers/arxiv_2509_18222/FractionalLotkaVolterra.lean): Section 3 fractional Lotka–Volterra model with periodic kicks and power-law memory ((LVE-X-3M)–(LVE-Y-3F7)), exact piecewise continuous-time solution, Volterra kick-integral identities, inter-kick Riemann–Liouville fractional derivatives, $(1 - \alpha)$/$(1 - \beta)$ fractional integral jumps, kick-time left limits, discrete-time map with memory, memoryless limit $\alpha, \beta \to 1^-$, and Formalization Notes 2–3 counterexamples.
- [`Papers/arxiv_2509_18222/FractionalKolmogorov.lean`](Papers/arxiv_2509_18222/FractionalKolmogorov.lean): Section 4 generalized Kolmogorov predator–prey model with periodic kicks and power-law memory ((EQ-PP-1a)–(KM-Y-5)), exact piecewise continuous-time solution, Volterra kick-integral identities, inter-kick Riemann–Liouville fractional derivative annihilation, $(1 - \alpha_i)$ fractional integral jumps, kick-time left limits, discrete-time map with memory, memoryless limit $\alpha_1, \alpha_2 \to 1^-$, linear specialization ((param)) and non-coincidence with the generalized Lotka–Volterra map, and Note 4 counterexample ((KM-X-1)–(KM-Y-1)).
- `## Formalization Notes`: detailed statement discrepancies and counterexample theorems for `arXiv:2509.18222v1`.
