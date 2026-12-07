# Conditional Splitting Probabilities for Hidden-State Inference in Drift-Diffusive Processes (`arXiv:2508.07386v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, analytical derivations, boundary-value uniqueness theorems, spectral expansions, and asymptotic regimes in *Conditional splitting probabilities for hidden-state inference in drift-diffusive processes* (`arXiv:2508.07386v1`).

## Source & Attribution

- **Title**: *Conditional splitting probabilities for hidden-state inference in drift-diffusive processes*
- **Author(s)**: Emir Sezik, Jacob Knight, Henry Alston, Connor Roberts, Thibault Bertrand, Gunnar Pruessner, Luca Cocconi
- **Copyright**: Copyright © 2026 Emir Sezik, Jacob Knight, Henry Alston, Connor Roberts, Thibault Bertrand, Gunnar Pruessner, Luca Cocconi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.07386 (`arXiv:2508.07386v1`); DOI: https://doi.org/10.1098/rspa.2025.0716; *Proceedings of the Royal Society A*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, and counterexamples live inside `namespace Papers.arxiv_2508_07386` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero unproved conditional hypotheses.

- Every analytical equation, boundary condition, spectral series, closed-form solution, normalization identity, symmetry relation, asymptotic limit, and qualitative analytical property in Sections 2–4 (including the concrete analytical parameter regimes plotted in Figures 1–8) of `main.tex` is formalized.
- Empirical Monte Carlo trajectory simulation markers shown alongside the analytical curves in Figures 3, 5, and 7 are numerical illustrations outside the analytical theorem scope.
- Seven minor typographical, statement, and figure-caption discrepancies in Sections 4.2 and 4.3 are documented with compiling counterexamples, separation theorems, and sharp repairs in [Formalization Notes](#formalization-notes) and `RatchetErrataCounterexamples.lean` / `StochasticResettingConditional.lean` / `IntermittentRatchetQualitative.lean`.

## Module Map

Umbrella entry point: `Papers/arxiv-2508.07386.lean` (`Papers.arxiv_2508_07386`).

| Module | Paper section | Mathematical content |
| :--- | :--- | :--- |
| `EllipticUniqueness.lean` | Sec. 2–4 | 1D cooperative elliptic maximum principles and uniqueness for coupled backward Kolmogorov systems under Dirichlet, Robin, and $C^1$-glued piecewise boundary conditions. |
| `Formalism.lean` | Sec. 2 (Formalism) | `SplitSide`, forward/backward Fokker–Planck $L^2$ adjointness (`ProbabilityTheory.diffusionGenerator`), Dirichlet and partially permeable Robin boundary conditions ($\kappa \to \infty$ and $\kappa = 0$), measure-theoretic and kernel Bayes conditional splitting probabilities, and 1D Brownian `firstExitTime` finiteness/frontier attainment. |
| `DecoupledSpectral.lean` | Sec. 3 (Decoupled hidden state) | Homogeneous Brownian Dirichlet and Robin spectral modes ($\pi_n$), biorthogonal spectral series for decoupled joint/conditional splitting probabilities, $\kappa \to \infty$ recovery, $D \to 0^+$ and $L \to \infty$ steady-state factorizations, stationary-prior collapse, and marginalization. |
| `BrownianLaplaceBridge.lean` | Sec. 3 (Decoupled hidden state) | Optional-stopping exponential-martingale bridge identifying `decoupledDirichletMode` with the stopped Laplace transform $\mathbb{E}[e^{-\lambda \tau}\mathbf{1}_{X_\tau = \sigma L/2}]$ of filtered 1D Brownian motion. |
| `RipeningSpoiling.lean` | Sec. 3.1 (Ripening-spoiling process) | Three-state irreversible chain $U \to R \to S$, Markov generator characterization, biorthogonal eigensystem for $r \neq s$, $r = s \neq 0$ non-diagonalizability, exact joint splitting formula, coupled Robin BVP uniqueness, and exit normalization. |
| `RipeningSpoilingQualitative.lean` | Sec. 3.1 (Ripening-spoiling process, Fig. 1) | Strict positivity on $(-L/2, L/2]$ (including reflecting $\kappa = 0$), boundary limits, strict decrease in permeability $\kappa$, interior spatial maxima (non-monotonicity) of joint and conditional splitting probabilities, $D \to 0^+$ factorization, and Figure 1 witness. |
| `OrnsteinUhlenbeck.lean` | Sec. 3.2 (Ornstein–Uhlenbeck process) | Hidden Ornstein–Uhlenbeck Hermite eigensystem on `Polynomial.hermite` and `ornsteinUhlenbeckGenerator`, $L^2(\mathbb{R})$ biorthogonality, polynomial-in-$n$ Hermite bounds via Mehler's formula, absolute convergence of the Hermite–$\sinh$ series, marginalization, and conditional density normalization. |
| `OrnsteinUhlenbeckAsymptotics.lean` | Sec. 3.2 (Ornstein–Uhlenbeck process, Fig. 2) | $D \to 0^+$ and $L \to \infty$ Gaussian steady-state factorizations, stationary-prior collapse, Mehler–Laplace probabilistic representation of `ouJointSplit`, strict positivity, small-$L$ concentration around the initial state $y$ ($L \to 0^+$), and Figure 2 witness. |
| `RunAndTumble.lean` | Sec. 4.1 (Run-and-tumble dynamics, Figs. 3–4) | Run-and-tumble telegraph generator, density/polarity ODE reduction, exact constants $c_1^{(y_1)},\dots,c_4^{(y_1)}$, coupled backward ODEs and $C^2$ Dirichlet uniqueness, parity symmetry, Malakar unconditional marginalization, and Bayes posterior splitting formulas. |
| `RunAndTumbleAsymptotics.lean` | Sec. 4.1 (Run-and-tumble dynamics, Figs. 3b–4) | Strict $(1/2, 1)$ conditional bounds, Péclet-number and parameter monotonicity ($L$, $\mathrm{Pe}$, $\nu$, $D$, $\alpha$), asymptotic limits ($L \to 0^+$, $L \to \infty$, $\mathrm{Pe} \to 0^+$, $\mathrm{Pe} \to \infty$, $D \to 0^+$), and Figure 3b crossover witness. |
| `IntermittentRatchetModes.lean` | Sec. 4.2 (Intermittent piecewise-linear potential) | Piecewise-linear ratchet potential $V(x)$, telegraph generator, strict intermediate-value localization of all three distinct real roots of both characteristic cubics, and exact exponential mode solutions for $\rho^{(1,2)}$, $\sigma^{(1,2)}$, and $\pi^{(1,2)}$. |
| `IntermittentRatchet.lean` | Sec. 4.2 (Intermittent piecewise-linear potential, Figs. 5–6) | Linear independence of distinct real exponentials, invertibility of the $8 \times 8$ boundary/$C^1$-apex gluing map via piecewise cooperative elliptic uniqueness, unique piecewise solution `ratchetJoint`, $(x, a) \mapsto (-x, -a)$ inversion symmetry, exit normalization, comparison principles, $h = 0$ free-Brownian reduction, and uniform-prior collapse. |
| `IntermittentRatchetQualitative.lean` | Sec. 4.2 (Intermittent piecewise-linear potential, Fig. 6) | Strict interior positivity of `ratchetJoint` and `marginalSplit`, universal `[0, 1]` bounds and normalization of Bayesian conditional splitting probabilities, symmetric-apex ($a = 0$, $x_0 = 0$) marginal `1/2` symmetry, and sharp symmetric-apex directional bias ($< 1/2$ for $h < 0$, $> 1/2$ for $h > 0$). |
| `IntermittentRatchetRegimes.lean` | Sec. 4.2 (Intermittent piecewise-linear potential, Figs. 5–6) | Exact degree-10 Bernstein sub-/supersolution verifier proving Figure 5a–c repulsive spatial crossovers ($h = 5$), Figure 5d–f confining off-phase trapping and marginal escape shifts ($h = -5$), Figure 6 non-monotonicity in $a$ for both $h < 0$ and $h > 0$, and nonzero-$h$ conditional witness. |
| `StochasticResetting.lean` | Sec. 4.3 (Stochastic resetting, Fig. 7) | Stochastic resetting inverse length scale $\alpha = \sqrt{r/D}$, exact $n = 0$ and $n \ge 1$ joint splitting probabilities for arbitrary resetting law $P_r$, coupled integral-differential backward Kolmogorov equations and inductive $C^2$ uniqueness, geometric sum $\pi^\sigma_R(x)$, exit normalization, midpoint and boundary-Dirac maximizers, mean reset count series, and rare-reset limits ($\alpha \to 0^+$, $r \to 0^+$). |
| `StochasticResettingConditional.lean` | Sec. 4.3 (Stochastic resetting, Figs. 7–8) | Conditional splitting probabilities $\Pi(n \mid \sigma L/2)$ and $\Pi(R \mid \sigma L/2)$, Bayes kernel identification, normalization, exact exponential decay ratio and universal monotonicity for $n \ge 1$, sharp $n = 0$ vs $n = 1$ criterion and counterexample, $r \to 0^+$ and $r \to \infty$ vanishing, non-monotonicity and optimal resetting rate $r^*(n) > 0$ / $\alpha^*(n) > 0$, conditional mean reset count and $(x_0, \sigma)$ dependence, and Figure 7 witness (both plotted $D = 0.2$ and caption $D = 1$ regimes). |
| `RatchetErrataCounterexamples.lean` | Sec. 4.2–4.3 | Compiling genuine-carrier counterexamples and separation theorems for the printed typographical, statement, and figure-caption discrepancies in Sections 4.2 and 4.3 (documented in [Formalization Notes](#formalization-notes)). |

## Formalization Notes

This note records seven minor typographical, statement, and figure-caption discrepancies identified in the compiled LaTeX source `main.tex` (and compiled figure `Figures/CSP_resetting_Dx_0.2_r_2_L_1_xr_0.2.pdf`) of Emir Sezik, Jacob Knight, Henry Alston, Connor Roberts, Thibault Bertrand, Gunnar Pruessner, and Luca Cocconi, *Conditional splitting probabilities for hidden-state inference in drift-diffusive processes* (`arXiv:2508.07386v1`, DOI: `10.1098/rspa.2025.0716`), together with the corresponding compiling Lean 4 counterexamples and sharp repairs proved under standard Lean axioms inside `namespace Papers.arxiv_2508_07386`.

---

### 1. Typographical exponent on $D$ in the third-order ratchet ODE (`eq:solS`, `main.tex:565`)

- **Compiled source (`main.tex:565`, Section 4.2)**: Equation `eq:solS` prints
  $$\frac{\mathrm{d}^3 \rho^{(1)}_{y_1}}{\mathrm{d}x^3} - \frac{\alpha}{D}\frac{\mathrm{d}^2 \rho^{(1)}_{y_1}}{\mathrm{d}x^2} - \frac{2 r}{D^2}\frac{\mathrm{d}\rho^{(1)}_{y_1}(x)}{\mathrm{d}x} + \frac{\alpha r}{D^2}\rho^{(1)}_{y_1}(x) = \frac{\alpha r}{D^2} c^{(y_1)}_0,$$
  writing $-\frac{2r}{D^2}$ instead of $-\frac{2r}{D}$ on the first-derivative term. Substituting $\sigma^{(1)}_{y_1}(x) = \frac{2D}{\alpha}\frac{\mathrm{d}\rho^{(1)}_{y_1}}{\mathrm{d}x} - \rho^{(1)}_{y_1}(x) + c^{(y_1)}_0$ from `eq:fixingsigma` (`main.tex:561`) into `eq:prefixingsigma` (`main.tex:556`) cancels one factor of $D$, yielding $-\frac{2r}{D}\frac{\mathrm{d}\rho^{(1)}_{y_1}}{\mathrm{d}x}$ (which matches the characteristic cubic printed immediately below on `main.tex:573`).
- **Counterexample under standing assumptions**: Whenever $D > 0$, $D \neq 1$, $r > 0$, and $k_0 \neq 0$ solves the characteristic cubic `ratchetCharPoly1 D r alpha (k 0) = 0`, the exponential mode `ratchetRho1 k 0 ![1, 0, 0]` fails the printed ODE at every $x \in \mathbb{R}$. See `Papers.arxiv_2508_07386.ratchetRho1_printed_third_ode_ne` and the concrete physical witness at $(D, r, L, a, h) = (2, 1, 4, 1, 3)$ in `Papers.arxiv_2508_07386.ratchet_solS_printed_ode_counterexample` (`Papers/arxiv-2508.07386/RatchetErrataCounterexamples.lean`).
- **Repair**: `Papers.arxiv_2508_07386.ratchetRho1_third_ode` (`Papers/arxiv-2508.07386/IntermittentRatchetModes.lean`) proves the third-order ODE with coefficient $-\frac{2r}{D}$.

---

### 2. Typographical left-region exponents in $\rho^{(2)}_{y_1}(x)$ (`eq:solutionsigmarho`, `main.tex:586`)

- **Compiled source (`main.tex:586`, Section 4.2)**: The first equation of `eq:solutionsigmarho` prints
  $$\rho^{(2)}_{y_1}(x) = d^{(y_1)}_0 + d^{(y_1)}_1 e^{k_1 x} + d^{(y_1)}_2 e^{k_2 x} + d^{(y_1)}_3 e^{k_3 x},$$
  using the left-region characteristic roots $k_i$ instead of the right-region characteristic roots $\tilde{k}_i$ defined in `eq:solE` (`main.tex:592`) and used in `eq:solutionpi` (`main.tex:601–602`).
- **Counterexample under standing assumptions**: By `Papers.arxiv_2508_07386.ratchetCharPoly2_sub_ratchetCharPoly1`, $P_2(k) - P_1(k) = \frac{\alpha + \beta}{D}(k^2 - r/D)$. Whenever $D > 0$, $r > 0$, and $\alpha + \beta \neq 0$ (i.e. $h \neq 0$ with $a \in (-L/2, L/2)$), the negative left-region root $k_0 < -\sqrt{r/D}$ satisfies $P_2(k_0) \neq 0$, so `ratchetRho2 k 0 ![1, 0, 0]` fails the right-region third-order ODE everywhere. See `Papers.arxiv_2508_07386.ratchetRho2_leftRoot_third_ode_ne` and the concrete witness at $(D, r, L, a, h) = (1, 1, 4, 1, 2)$ in `Papers.arxiv_2508_07386.ratchet_rho2_printed_exponents_counterexample` (`Papers/arxiv-2508.07386/RatchetErrataCounterexamples.lean`).
- **Repair**: `Papers.arxiv_2508_07386.ratchetRho2` and `Papers.arxiv_2508_07386.ratchetRho2_third_ode` (`Papers/arxiv-2508.07386/IntermittentRatchetModes.lean`) express $\rho^{(2)}_{y_1}(x)$ in terms of the right-region characteristic roots $\tilde{k}_i$.

---

### 3. Typographical $\alpha$ in place of $\beta$ in the third right-region mode (`eq:solutionsigmarho` and `eq:solutionpi`, `main.tex:587, 602`)

- **Compiled source (`main.tex:587, 602`, Section 4.2)**: Under the right-region substitution $\alpha \mapsto -\beta$, the third exponential term ($i = 3$) of both `eq:solutionsigmarho` (`main.tex:587`) and `eq:solutionpi` (`main.tex:602`) retains $\alpha$ in the denominator, printing $-d^{(y_1)}_3\left(\frac{2 D \tilde{k}_3}{\alpha} + 1\right)e^{\tilde{k}_3 x}$ in $\sigma^{(2)}_{y_1}(x)$ and $d^{(y_1)}_3\left(\frac{D \tilde{k}_3}{\alpha} + 1\right)e^{\tilde{k}_3 x}$ in $\pi^{(2)}_{y_1}(x, 0)$, whereas the $i = 1, 2$ terms and $\pi^{(2)}_{y_1}(x, 1)$ (`main.tex:601`) divide by $\beta$.
- **Counterexample under standing assumptions**: Whenever $D > 0$, $r > 0$, $h \neq 0$, and $a \in (-L/2, L/2) \setminus \{0\}$ (so $\alpha \neq \beta$), the printed third mode violates $\pi^{(2)}(x, 1) + \pi^{(2)}(x, 0) = \rho^{(2)}(x)$, the right-region coupled backward ODE `eq:couped_pm_ratchet`, and the right-region integrated identity corresponding to `eq:fixingsigma` at every $x \in \mathbb{R}$. See `Papers.arxiv_2508_07386.printedRatchetPi2_sum_ne_ratchetRho2`, `Papers.arxiv_2508_07386.printedRatchetPi2_false_ode_ne`, `Papers.arxiv_2508_07386.printedRatchetSigma2_fixingsigma_ne`, and the concrete witness at $(D, r, L, a, h) = (1, 1, 4, 1, 2)$ in `Papers.arxiv_2508_07386.ratchet_alpha_for_beta_printed_counterexample` (`Papers/arxiv-2508.07386/RatchetErrataCounterexamples.lean`).
- **Repair**: `Papers.arxiv_2508_07386.ratchetSigma2`, `Papers.arxiv_2508_07386.ratchetPi2`, and `Papers.arxiv_2508_07386.ratchetPi2_ode` (`Papers/arxiv-2508.07386/IntermittentRatchetModes.lean`) divide uniformly by $\beta$ across all three right-region modes.

---

### 4. Typographical subscript $\pi^\sigma_n$ in the intermediate integral for $c^\sigma_n$ (`main.tex:690`)

- **Compiled source (`main.tex:690`, Section 4.3)**: In the two-line display solving the prefactor recurrence $c^\sigma_n = q\,c^\sigma_{n-1}$ with $q = 1 - \langle \cosh(\alpha x_r)\rangle / \cosh(\alpha L / 2)$, the first line prints
  $$c^\sigma_n = \left(1 - \frac{\langle \cosh(\alpha x_r)\rangle}{\cosh(\alpha L/2)}\right)^n \int \mathrm{d}x\, P_r(x)\,\pi^\sigma_n(x)$$
  with integrand $\pi^\sigma_n(x)$ instead of $\pi^\sigma_0(x)$ (the second line `main.tex:691` and `eq:fullCSPresetting3` immediately evaluate the integral with $\pi^\sigma_0(x)$).
- **Counterexample under standing assumptions**: Because $\int P_r(x)\,\pi^\sigma_n(x)\,\mathrm{d}x = c^\sigma_n$, replacing $\pi^\sigma_0$ by $\pi^\sigma_n$ multiplies $c^\sigma_n > 0$ by an extra factor $q^n \in (0, 1)$ for every $n \ge 1$ and every resetting law $P_r$ supported in $(-L/2, L/2)$. See `Papers.arxiv_2508_07386.resettingPrefactor_printed_integral_lt` and the Figure 7 caption-parameter witness $(D, r, L, P_r, \sigma, n) = (1, 2, 1, \delta_{1/5}, -1, 1)$ in `Papers.arxiv_2508_07386.resettingPrefactor_printed_integral_counterexample` (`Papers/arxiv-2508.07386/RatchetErrataCounterexamples.lean`).
- **Repair**: `Papers.arxiv_2508_07386.resettingPrefactor` and `Papers.arxiv_2508_07386.integral_resettingJoint_eq_resettingPrefactor` (`Papers/arxiv-2508.07386/StochasticResetting.lean`) define and verify $c^\sigma_n = q^n \int P_r(x')\,\pi^\sigma_0(x')\,\mathrm{d}x'$.

---

### 5. Monotonicity in the reset count $n$ at $n = 0$ versus $n \ge 1$ (`main.tex:698, 735`)

- **Compiled source (`main.tex:698, 735`, Section 4.3)**: Following `eq:fullCSPresetting3` and `eq:CSPresetting2`, the prose remarks that $\pi^\sigma_n(x)$ is monotonically decreasing in $n$ and hence the most likely number of resets experienced prior to exiting is $n = 0$ independently of interval size, resetting rate, $\sigma$, and $x_0$. Because `eq:fullCSPresetting3` governs only $n \ge 1$, geometric decay in $n$ holds universally starting at $n = 1$, whereas comparing $n = 0$ (`eq:noreset_joint`) against $n = 1$ depends on the initial position $x_0$ relative to the target boundary $\sigma L/2$ and the resetting law $P_r$.
- **Counterexample under standing assumptions**: For $(D, r, L, P_r, \sigma, x_0) = (1, 4, 2, \delta_0, -1, 9/10)$ (a particle initialized at $x_0 = 9/10 \in (-1, 1)$ near the right boundary $+1$, resetting at rate $r = 4$ to the origin $x_r = 0$, and observed exiting at the distant left boundary $-1$), both $\pi^-_0(9/10) < \pi^-_1(9/10)$ and $\Pi(0 \mid -L/2) < \Pi(1 \mid -L/2)$ hold strictly. See `Papers.arxiv_2508_07386.resettingJoint_zero_lt_one_counterexample` and `Papers.arxiv_2508_07386.resettingCondSplit_zero_lt_one_counterexample` (`Papers/arxiv-2508.07386/StochasticResettingConditional.lean`).
- **Repair**: Universal monotonicity for all $n \ge 1$ is proved in `Papers.arxiv_2508_07386.resettingJoint_succ_le_of_one_le` and `Papers.arxiv_2508_07386.resettingCondSplit_succ_le_of_one_le`, and the exact necessary and sufficient condition for $\pi^\sigma_1(x) \le \pi^\sigma_0(x)$ (and $\Pi(1 \mid \sigma L/2) \le \Pi(0 \mid \sigma L/2)$) is established in `Papers.arxiv_2508_07386.resettingJoint_one_le_zero_iff` and `Papers.arxiv_2508_07386.resettingCondSplit_one_le_zero_iff` (`Papers/arxiv-2508.07386/StochasticResettingConditional.lean`).

---

### 6. Confining-potential bias $\Pi(\mathrm{on} \mid -L/2) < 1/2$ at $x = 0$ for asymmetric apex $a \in (-L/2, 0)$ (`main.tex:622`)

- **Compiled source (`main.tex:622`, Section 4.2)**: Without restricting the apex location $a$, the prose states that for $h < 0$ (a confining potential), the conditional probability of the potential being "on" given exit at the left boundary $-L/2$ for a particle initialized at $x = 0$ under the uniform prior of Fig. 6 is always less than $1/2$. When $a \in (-L/2, 0)$ lies near the left exit boundary $-L/2$ with slow switching rate $r$, particles initialized in the "on" state at $x = 0 > a$ experience a drift pulling them toward $a$ and hence closer to the exit at $-L/2$, making escape before switching off more likely than in the symmetric or right-shifted cases.
- **Counterexample under standing assumptions**: At $(D, r, L, a, h) = (1, 1/1000, 2, -1/2, -3)$ (satisfying $D, r, L > 0$, $a \in (-L/2, L/2)$, $h < 0$, and $x_0 = 0$), `Papers.arxiv_2508_07386.ratchet_confining_condSplit_gt_half_counterexample` (`Papers/arxiv-2508.07386/RatchetErrataCounterexamples.lean`) proves strictly $1/2 < \Pi(\mathrm{on} \mid -L/2)$ under the uniform initial prior.
- **Repair**: When the potential is symmetric about the origin ($a = 0$), `Papers.arxiv_2508_07386.condSplitPrior_ratchetJoint_center_neg_h_lt_half` (`Papers/arxiv-2508.07386/IntermittentRatchetQualitative.lean`) proves $\Pi(\mathrm{on} \mid \sigma L/2) < 1/2$ universally for all $D, r, L > 0$, $h < 0$, and $\sigma \in \{-1, 1\}$ (alongside the dual $> 1/2$ bound for $h > 0$ in `condSplitPrior_ratchetJoint_center_pos_h_gt_half`).

---

### 7. Figure 7 caption diffusivity ($D = 1$) versus plotted figure diffusivity ($D = 0.2$) (`main.tex:701--706`, `Figures/CSP_resetting_Dx_0.2_r_2_L_1_xr_0.2.pdf`)

- **Compiled source (`main.tex:703--704`, Section 4.3)**: The caption of Figure 7 states *"The parameters values used in this figure are $D = 1, r = 2, L = 1$ and $x_r = 0.2$"*, whereas the compiled graphic `Figures/CSP_resetting_Dx_0.2_r_2_L_1_xr_0.2.pdf` plots $D_x = 0.2 = 1/5$ ($\alpha = \sqrt{10}$), giving at $x = 0$ the ordering $\pi_R^{-1}(0) \approx 0.118 < \pi_0^{-1}(0) = \pi_0^{1}(0) \approx 0.197 < \pi_R^1(0) \approx 0.487$ (matching the figure's red peak near $0.49$ above the green/purple midpoint intersection just below $0.20$). Under the caption value $D = 1$ ($\alpha = \sqrt{2}$), the ordering between $\pi_R^1(0)$ and $\pi_0^{\pm 1}(0)$ reverses to $\pi_R^{-1}(0) \approx 0.057 < \pi_R^1(0) \approx 0.150 < \pi_0^{-1}(0) = \pi_0^1(0) \approx 0.397$.
- **Separation theorem under standing assumptions**: `Papers.arxiv_2508_07386.resetting_fig7_diffusivity_separation` (`Papers/arxiv-2508.07386/RatchetErrataCounterexamples.lean`) formally verifies both the exact equality $\pi_0^{-1}(0) = \pi_0^1(0)$, the caption-$D = 1$ inequality $\pi_R^{-1}(0) < \pi_R^1(0) < \pi_0^1(0)$, and the plotted-$D = 1/5$ inequality $\pi_R^{-1}(0) < \pi_0^{-1}(0) = \pi_0^1(0) < \pi_R^1(0)$.
- **Repair**: `Papers.arxiv_2508_07386.exists_resetting_splitting_witness` (`Papers/arxiv-2508.07386/StochasticResettingConditional.lean`) witnesses all Section 4.3 resetting properties on both the plotted $D = 1/5$ regime (`α = √10`) and the caption $D = 1$ regime (`α = √2`), with the exact regime-specific orderings at $x = 0$.
