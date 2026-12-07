# Formalization of `arXiv:2504.00268`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Krylov-Bogoliuvob-Mitropolsky averaging method for polynomial dynamical systems*
- **Author(s)**: Frank Alvarez Borges, Mariano Rodriguez-Ricard
- **Copyright**: Copyright © 2025 Frank Alvarez Borges, Mariano Rodriguez-Ricard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.00268 (`arXiv:2504.00268v2`, v1); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of `Template.tex` (all compiled results across Sections 1 and 2 and the Introduction). Every declaration is placed in `namespace Papers.arxiv_2504_00268`, built on canonical `Mathlib` and `PaperLib` carriers, and proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no additional axioms.

The paper constructs polynomial coordinate changes $\mathcal{H}(X) = \Gamma X + \sum_{k=2}^m \Theta_k \Lambda_k(X)$ transforming a planar polynomial ODE $\dot{X} = J_\alpha X + \sum_{k=2}^n \varphi_k \Lambda_k(X)$ near a Hopf bifurcation ($\tau_\alpha = \mathrm{tr}(J_\alpha) \to 0$, $\delta_\alpha = \det(J_\alpha) \to \delta_0 > 0$) into a scalar second-order equation $\ddot{z} - \tau_\alpha \dot{z} + \delta_\alpha z = G(z, \dot{z})$, computes the cubic Taylor expansion of $\mathcal{H}^{-1}$ and $G$, rescales to a weakly perturbed harmonic oscillator $\ddot{\varsigma} + \varsigma = \varepsilon f_1(\varsigma, \dot{\varsigma}) + \varepsilon^2 f_2(\varsigma, \dot{\varsigma}) + \varepsilon^3 R(\varsigma, \dot{\varsigma})$, and applies second-order Krylov–Bogoliubov–Mitropolsky (KBM) averaging to prove the existence, uniqueness, stability, and asymptotic approximation of the bifurcating limit cycle.

## Module Map

All modules are re-exported by [`Papers/arxiv_2504_00268.lean`](Papers/arxiv_2504_00268/):

| Module | Contents |
| :--- | :--- |
| `MonomialOperators.lean` | Homogeneous monomial basis $\Lambda_k(u,v)$, differentiation operators $R_k, L_k$, shift matrices $\widehat{S}_{k,j}, \widecheck{S}_{k,j}$, bilinear product matrices $T_{1,j,l}, T_{2,j,l}$, and power-series operators $\mathcal{P}_k(A), \mathcal{R}_2(A,B)$. |
| `KBMAveraging.lean` | Trigonometric identities, KBM averaging integrals $p_3(\mathcal{G}_3, \delta)$, $q_3(\mathcal{G}_3, \delta)$, effective Bautin coefficient $p_{3,\mathrm{eff}}(\mathcal{G}_2, \mathcal{G}_3, \delta)$, steady radius $r_0$, and frequency $\omega_0$. |
| `PolynomialTransform.lean` | Concordant linear maps, second-order condition $\dot{(\Pi_1 \mathcal{H}(X))} = \Pi_2 \mathcal{H}(X)$, homogeneous linear system for $\Theta_k$, dimension/rank bounds, **Proposition 1.1** (`proposition_polyH`), and **Corollary 1.2** (`corollary_corommin`). |
| `InverseExpansion.lean` | Analytic local inverse $\mathcal{H}^{-1}$, explicit coefficients $\Xi_2, \Xi_3$, **Theorem 1.3** (`theorem_psinvH`), and counterexample to the exact-degree wording of Corollary 1.2 (`counterexample_corommin_exact_degree`). |
| `UniformInverse.lean` | Quantitative uniform local inversion of $\mathcal{H}$ and uniform $C^1$ bounds on $\mathcal{H}^{-1}$ and its cubic remainder across parameter families. |
| `PoincareOscillator.lean` | Polar-coordinate flow, Gronwall bounds, and Poincaré return-map expansion on an annulus for weakly perturbed harmonic oscillators. |
| `OscillatorLifting.lean` | Lifting polar-angle solutions back to Cartesian $(s, \varsigma(s), \dot{\varsigma}(s))$ solutions, sinusoidal $O(\varepsilon)$ trajectory approximation, and frequency/period estimates. |
| `OscillatorReturnDiff.lean` | Quantitative contraction/expansion estimates on the Poincaré return map proving uniqueness and orbital stability/instability. |
| `OscillatorLimitCycle.lean` | Existence, uniqueness, stability, and sinusoidal approximation of periodic orbits (`oscillator_limit_cycle_exists`), plus nonexistence when $\mathrm{sign}(\tau) = -\mathrm{sign}(p_{3,\mathrm{eff}})$ (`oscillator_no_limit_cycle_opposite_sign`). |
| `SecondOrderExpansion.lean` | Equivalence between planar ODE solutions and the scalar second-order equation $\ddot{z} - \tau \dot{z} + \delta z = G(z, \dot{z})$, operators $\mathcal{S}_k, \mathcal{T}$, explicit coefficients $\mathcal{G}_2, \mathcal{G}_3$, and rescaling to $\varsigma$. |
| `SecondOrderUniform.lean` | Uniform $C^1$ remainder bounds for $G(z, \dot{z}) - \mathcal{G}_2 \cdot \Lambda_2 - \mathcal{G}_3 \cdot \Lambda_3$ across parameter families. |
| `MainTheorems.lean` | **Proposition 2.1** (`proposition_3rdLC` and uniform family version `proposition_3rdLC_uniform`), **Proposition 2.2** (`final_proposition`), and **Theorem 0.1** (`intro_theorem` and constant-limit version `intro_theorem_limit_const`). |
| `ErrataAndWitnesses.lean` | Joint intended-domain nonlinear Hopf witness (`witness_nonlinear_hopf_polynomial_system` with $n=3$, $m=2$, $\Theta_2 \neq 0$, $\Gamma \neq I$, $\delta = 4$) and formal counterexamples for Errata 2–5. |

## Paper Correspondence

| Source Result (`Template.tex`) | Lean Declaration (`Papers.arxiv_2504_00268`) | Status |
| :--- | :--- | :--- |
| Proposition 1.1 (Section 1.1) | `proposition_polyH` | Proved |
| Corollary 1.2 (Section 1.1) | `corollary_corommin` (and `counterexample_corommin_exact_degree`) | Proved (sharp degree $1 \le m' \le m$; see Erratum 1) |
| Theorem 1.3 (Section 1.1) | `theorem_psinvH` | Proved |
| Proposition 2.1 (Section 2) | `proposition_3rdLC`, `proposition_3rdLC_uniform` | Proved (with repaired $r_0, \omega_0, p_{3,\mathrm{eff}}$; see Errata 2–4) |
| Proposition 2.2 (Section 2) | `final_proposition` | Proved (with $\sqrt{|\tau_\alpha|}$ and repaired $r_0, \omega_0, p_{3,\mathrm{eff}}$; see Errata 2–5) |
| Theorem 0.1 (Introduction) | `intro_theorem`, `intro_theorem_limit_const` | Proved (with time scale $\sqrt{\delta_\alpha}$ and repaired $r_0, \omega_0, p_{3,\mathrm{eff}}$; see Errata 2–5) |

## Formalization Notes

Source document: `Template.tex` (*The Krylov-Bogoliuvob-Mitropolsky averaging method for polynomial dynamical systems*, by Frank Alvarez Borges and Mariano Rodriguez-Ricard, `arXiv:2504.00268`, v1).

### Explicit Analytic and Uniformity Hypotheses

To obtain rigorous quantitative bounds under standard Lean axioms across parameter families, the Lean formalizations of Proposition 2.1 (`proposition_3rdLC`), Proposition 2.2 (`final_proposition`), and Theorem 0.1 (`intro_theorem`, `intro_theorem_limit_const`) make explicit several uniformity and regularity hypotheses left implicit in the preprint:

- **Uniform nondegeneracy and coefficient bounds**: There exist constants $c_0 > 0$ and $M_J, M_\varphi, M_\Gamma, M_\Theta \ge 0$ such that $|\det \Gamma_\alpha| \ge c_0$ and the matrix entries of $J_\alpha, \varphi_{\alpha,k}, \Gamma_\alpha, \Theta_{\alpha,k}$ are uniformly bounded by $M_J, M_\varphi, M_\Gamma, M_\Theta$, respectively, eventually along the parameter filter.
- **Limit hypotheses**: Along the parameter filter, $\tau_\alpha = \mathrm{tr}(J_\alpha) \to 0$, $\delta_\alpha = \det(J_\alpha) \to \delta_0 > 0$, $p_{3,\mathrm{eff},\alpha} \to p_{3,0} \neq 0$, and $q_{3,\alpha} \to q_{3,0}$, together with $\sqrt{|\tau_\alpha|}/r_*(\alpha) \to 0$ for the analyticity ball radius $r_*(\alpha) > 0$.
- **Finite approximation horizon**: The $O(|\tau_\alpha|)$ trajectory approximations in `proposition_3rdLC`, `final_proposition`, `intro_theorem`, and `intro_theorem_limit_const` are proved on any fixed finite horizon $t \in [0, T_{\max}/\sqrt{\delta_\alpha}]$ (corresponding to $s \in [0, T_{\max}]$ in the rescaled time $s = \sqrt{\delta_\alpha}\,t$), for any $T_{\max} \ge 0$.
- **Convergence-rate hypotheses in `intro_theorem_limit_const`**: While `intro_theorem` states the $O(|\tau_\alpha|)$ approximation using the parameter-dependent amplitude $r_\alpha = \sqrt{\sqrt{\delta_\alpha}/(2|p_{3,\mathrm{eff},\alpha}|)}$ and frequency $\omega_\alpha$ without extra rate assumptions, `intro_theorem_limit_const` replaces $r_\alpha$ by the limit constant $r_0 = \sqrt{\sqrt{\delta_0}/(2|p_{3,0}|)}$ under the explicit $O(\sqrt{|\tau_\alpha|})$ convergence-rate bounds $|\delta_\alpha - \delta_0| \le L_\delta \sqrt{|\tau_\alpha|}$ and $|p_{3,\mathrm{eff},\alpha} - p_{3,0}| \le L_p \sqrt{|\tau_\alpha|}$.
- **Sharp $O(\varepsilon^3)$ frequency asymptotic under $\mathcal{G}_2 = 0$**: In `proposition_3rdLC` (and `proposition_3rdLC_uniform`), the general period bound is $|T - 2\pi| \le C_T \varepsilon^2$ ($\varepsilon = \sqrt{|\tau_\alpha|}$), while the sharp $O(\varepsilon^3)$ period and angular-frequency asymptotic $2\pi / T = \omega_\alpha + O(\varepsilon^3)$ (where $\omega_\alpha = 1 - \frac{\tau_\alpha}{2\sqrt{\delta_\alpha}}\frac{q_{3,\alpha}}{p_{3,\alpha}}$) is proved specifically under the vanishing quadratic reduced-coefficient condition $\mathcal{G}_2 = 0$.

### Source Discrepancies and Repaired Statements

During formalization under standard Lean axioms, five genuine mathematical discrepancies were identified in compiled statements of the source preprint. For each item below, we record the exact source location, a formally verified counterexample in `namespace Papers.arxiv_2504_00268`, and the sharp repaired statement proved in the formalization.

---

### Erratum 1: Exact Degree vs. Degree Bound in Corollary 1.2

- **Source location**: `Template.tex`, lines 491–493 (Corollary 1.2).
- **Printed claim**: For a nonlinearity $\varPsi(X)$ of degree $n$, if the rank of the homogeneous linear system (1.13) is strictly smaller than $m^2 + 3m - 2$, then there exists a nontrivial polynomial change of variables $\mathcal{H}$ of degree $m$ satisfying condition (1.6).
- **Issue**: A nontrivial kernel vector of (1.13) in the space of polynomials of degree at most $m$ can have vanishing top homogeneous component $\Theta_m = 0$, so the resulting nontrivial polynomial change of variables has exact degree $m'$ with $1 \le m' \le m$ rather than necessarily exact degree $m$.
- **Counterexample**: `Papers.arxiv_2504_00268.counterexample_corommin_exact_degree` (`InverseExpansion.lean`) exhibits a planar polynomial system of degree $n = 4$ with $m = 3$ for which the matrix of (1.13) has rank strictly less than $m^2 + 3m - 2 = 16$, yet every nontrivial kernel vector satisfies $\Theta_3 = 0$ (so no kernel solution has exact degree $3$).
- **Repaired statement**: `Papers.arxiv_2504_00268.corollary_corommin` (`PolynomialTransform.lean`) proves that when the rank of (1.13) is strictly less than $m^2 + 3m - 2$, there exists a nontrivial polynomial change of variables $\mathcal{H}$ of exact degree $m'$ with $1 \le m' \le m$ satisfying condition (1.6).

---

### Erratum 2: Missing $1/\sqrt{\delta_\alpha}$ Factor in the Linear Damping Term and Limit-Cycle Amplitude $r_0$

- **Source location**: `Template.tex`, lines 217 (Theorem 0.1), 650 (Proposition 2.1), and 659, 661 (proof of Proposition 2.1).
- **Printed claim**: The rescaled oscillator (2.7) (line 627) has linear damping coefficient $\varepsilon^2 \frac{\mathrm{sign}(\tau_\alpha)}{\sqrt{\delta_\alpha}} \dot{\varsigma}$, but line 659 drops the factor $1/\sqrt{\delta_\alpha}$ when writing
  $$A_1(r) = \sqrt{|\tau_\alpha|} \left(\mathrm{sign}(\tau_\alpha)\frac{r}{2} - \frac{p_3(\tau_\alpha)}{\delta_\alpha} r^3\right),$$
  leading to $r_0 = \sqrt{\frac{\delta_\alpha}{2 |p_3(0)|}}$ in lines 217, 650, and 661.
- **Issue**: Averaging $\frac{\mathrm{sign}(\tau_\alpha)}{\sqrt{\delta_\alpha}} \dot{\varsigma}$ against $-\sin\phi$ produces $\frac{\mathrm{sign}(\tau_\alpha)}{2\sqrt{\delta_\alpha}} r$, not $\frac{\mathrm{sign}(\tau_\alpha)}{2} r$. Setting $A_1(r) = 0$ yields
  $$\frac{1}{2\sqrt{\delta_\alpha}} = \frac{|p_3|}{\delta_\alpha} r^2 \implies r_0 = \sqrt{\frac{\sqrt{\delta_\alpha}}{2 |p_3|}},$$
  which differs from the printed $\sqrt{\frac{\delta_\alpha}{2 |p_3|}}$ by a factor of $\delta_\alpha^{1/4}$ whenever $\delta_\alpha \neq 1$.
- **Counterexample**: `Papers.arxiv_2504_00268.counterexample_erratum2_radius_delta_factor` (`ErrataAndWitnesses.lean`) takes the cubic planar system $\dot{U} = V$, $\dot{V} = -4 U + \tau V - V^3$ ($\delta = 4$, $\mathcal{G}_2 = 0$, $p_3 = 3$, $q_3 = 0$), where the true amplitude is $r_0 = \sqrt{1/3}$ while the printed formula gives $r_{\mathrm{paper}} = \sqrt{2/3} = \sqrt{2}\,r_0$. For all sufficiently small $\tau > 0$, a nontrivial periodic orbit of (2.7) exists in $[r_0/4, 4r_0]$, and universally every periodic orbit $(\varsigma, \varsigma')$ staying in $[r_0/4, 4r_0]$ satisfies $\sqrt{\varsigma(s)^2 + \varsigma'(s)^2} \le (r_0 + r_{\mathrm{paper}})/2$ for all $s \in \mathbb{R}$, hence differs from $r_{\mathrm{paper}}\sin(\omega s + \phi_0)$ by at least $(r_{\mathrm{paper}} - r_0)/2 > 0$ for every $\omega \neq 0$ and every phase shift $\phi_0$.
- **Repaired statement**: Defined via `kbmSteadyRadius δ p₃ = Real.sqrt (Real.sqrt δ / (2 * |p₃|))` (`KBMAveraging.lean`) and proved in `proposition_3rdLC`, `final_proposition`, and `intro_theorem` (`MainTheorems.lean`).

---

### Erratum 3: Inverted Fraction $p_3/q_3$ and Missing $1/\sqrt{\delta_\alpha}$ Factor in the Frequency $\omega_0$

- **Source location**: `Template.tex`, lines 217 (Theorem 0.1), 650 (Proposition 2.1), and 663 (proof of Proposition 2.1).
- **Printed claim**: The theorem statements (lines 217 and 650) write
  $$\omega_0 = 1 - \frac{\tau_\alpha}{2}\frac{p_3(0)}{q_3(0)},$$
  while the proof (line 663) writes $\omega_{\tau_\alpha} = 1 - \frac{\tau_\alpha}{2}\frac{q_3(\tau_\alpha)}{p_3(\tau_\alpha)}$.
- **Issue**: Two errors occur:
  1. In lines 217 and 650, the fraction $q_3(0)/p_3(0)$ is inverted to $p_3(0)/q_3(0)$ (which is even undefined when $q_3(0) = 0$, as for standard Rayleigh/van der Pol systems).
  2. Even after correcting the ratio to $q_3/p_3$ (as in line 663), substituting the corrected $r_0^2 = \frac{\sqrt{\delta_\alpha}}{2 |p_3|}$ into $B_1(r) = -\frac{\sqrt{|\tau_\alpha|}}{\delta_\alpha} q_3 r^2$ gives
     $$\omega_0 = 1 - \frac{\tau_\alpha}{2\sqrt{\delta_\alpha}} \frac{q_3}{p_3},$$
     so the proof's formula also misses a factor of $1/\sqrt{\delta_\alpha}$ whenever $\delta_\alpha \neq 1$.
- **Counterexample**: `Papers.arxiv_2504_00268.counterexample_erratum3_frequency_formula` (`ErrataAndWitnesses.lean`) takes $\mathcal{G}_2 = 0$, $\mathcal{G}_3 = (1, -1, 0, 0)$:
  1. At $\delta = 1$ ($p_3 = 1/8$, $q_3 = 3/8$), for all sufficiently small $\tau > 0$, a nontrivial periodic orbit exists in $[r_1/4, 4r_1]$ with minimal positive period $T$, and universally every periodic orbit in $[r_1/4, 4r_1]$ with minimal positive period $T$ has angular frequency $2\pi/T$ differing from the statement formula $1 - \frac{1}{6}\tau$ by at least $\tau$.
  2. At $\delta = 4$ ($p_3 = 1/4$, $q_3 = 3/8$), for all sufficiently small $\tau > 0$, a nontrivial periodic orbit exists in $[r_4/4, 4r_4]$ with minimal positive period $T$, and universally every periodic orbit in $[r_4/4, 4r_4]$ with minimal positive period $T$ has angular frequency $2\pi/T$ differing from the proof formula $1 - \frac{3}{4}\tau$ by at least $\frac{1}{4}\tau$.
- **Repaired statement**: Defined via `kbmPhaseFreq τ δ p₃ q₃ = 1 - (τ / (2 * Real.sqrt δ)) * (q₃ / p₃)` (`KBMAveraging.lean`) and proved in `oscillator_limit_cycle_exists` (`OscillatorLimitCycle.lean`) and `proposition_3rdLC` (`MainTheorems.lean`), which establishes the $O(\varepsilon^3)$ frequency asymptotic `2π / T = kbmPhaseFreq + O(ε³)` specifically under $\mathcal{G}_2 = 0$.

---

### Erratum 4: Missing Second-Order Quadratic Bautin Interaction Term when $\mathcal{G}_2 \neq 0$

- **Source location**: `Template.tex`, lines 206 (Theorem 0.1), 639 (Proposition 2.1), and 659 (proof of Proposition 2.1).
- **Printed claim**: The stability and existence criterion depends only on the cubic averaging integral
  $$p_3(\tau_\alpha) = \frac{1}{2\pi}\int_0^{2\pi} \mathcal{G}_3 \cdot \Lambda_3(\cos\phi, -\sqrt{\delta_\alpha}\sin\phi)\sin\phi\,d\phi,$$
  asserting that $p_3(0) \neq 0$ and $\mathrm{sign}(\tau_\alpha) = \mathrm{sign}(p_3(0))$ suffice for existence of a limit cycle even when the quadratic term $\mathcal{G}_2 \neq 0$.
- **Issue**: In equation (2.7), the quadratic term $\frac{\varepsilon}{\delta_\alpha}\mathcal{G}_2 \cdot \Lambda_2(\varsigma, \sqrt{\delta_\alpha}\dot{\varsigma})$ appears at order $O(\varepsilon)$, whereas linear damping and the cubic term appear at order $O(\varepsilon^2)$. Although the first-order average of the quadratic term vanishes, its $O(\varepsilon)$ harmonic distortion feeds back into the $O(\varepsilon^2)$ second-order averaging equation (the classical quadratic contribution to the first Lyapunov / Bautin coefficient), replacing $p_3$ by
  $$p_{3,\mathrm{eff}} = p_3 - \frac{\mathcal{G}_{2,1}}{8\sqrt{\delta_\alpha}}\left(\mathcal{G}_{2,0} + \delta_\alpha \mathcal{G}_{2,2}\right).$$
  When $\mathcal{G}_2 \neq 0$, this quadratic contribution can flip the sign of $p_{3,\mathrm{eff}}$ relative to $p_3$, destroying the limit cycle on the side $\mathrm{sign}(\tau_\alpha) = \mathrm{sign}(p_3(0))$.
- **Counterexample**: `Papers.arxiv_2504_00268.counterexample_erratum4_quadratic_bautin_sign_flip` (`ErrataAndWitnesses.lean`) takes the planar cubic system $\dot{U} = V$, $\dot{V} = -U + \tau V + 2 U^2 + 2 U V - U^2 V$ ($\delta = 1$, $\Gamma = I$, $\Theta = 0$, $\mathcal{G}_2 = (2, 2, 0)$, $\mathcal{G}_3 = (0, -1, 0, 0)$). All printed hypotheses hold with $p_3(0) = 1/8 > 0$, yet $p_{3,\mathrm{eff}} = 1/8 - (2/8)(2 + 0) = -3/8 < 0$, and for every fixed annulus $0 < l < u$ and all sufficiently small $\tau > 0$ (which satisfies $\mathrm{sign}(\tau) = \mathrm{sign}(p_3(0))$), equation (2.7) has no periodic $C^2$ solution staying in $[l, u]$.
- **Repaired statement**: Defined via `p3EffIntegral G₂ G₃ δ` (`KBMAveraging.lean`) and proved in `proposition_3rdLC`, `final_proposition`, and `intro_theorem` (`MainTheorems.lean`) under $p_{3,\mathrm{eff}} \to p_{3,0} \neq 0$ and $\mathrm{sign}(\tau_\alpha) = \mathrm{sign}(p_{3,0})$. (When $\mathcal{G}_2 = 0$, `p3EffIntegral_zero_quad` reduces $p_{3,\mathrm{eff}}$ to $p_3$ identically.)

---

### Erratum 5: Omitted $\sqrt{\delta_\alpha}$ Time Scale in Theorem 0.1 and Missing Absolute Value in Proposition 2.2

- **Source location**: `Template.tex`, line 213 (Theorem 0.1) and line 692 (Proposition 2.2).
- **Printed claim**:
  1. Line 213 writes $\bar{z}(t) = \sqrt{|\tau_\alpha|} r_0 \sin(\omega_0 t)$ for the periodic solution of (0.1) ($\ddot{z} - \tau_\alpha \dot{z} + \delta_\alpha z = G(z, \dot{z})$).
  2. Line 692 writes $\bar{X}(t) = \Gamma^{-1}\Lambda_1(\sqrt{\tau_\alpha} r_0 \sin(\sqrt{\delta_\alpha}\omega_0 t), \sqrt{\tau_\alpha \delta_\alpha} r_0 \omega_0 \cos(\sqrt{\delta_\alpha}\omega_0 t))$ with $\sqrt{\tau_\alpha}$ instead of $\sqrt{|\tau_\alpha|}$.
- **Issue**:
  1. Undoing the time rescaling $s = \sqrt{\delta_\alpha}\,t$ from (2.7) back to (0.1) produces $\bar{z}(t) = \sqrt{|\tau_\alpha|} r_0 \sin(\sqrt{\delta_\alpha}\omega_0 t)$ (as correctly included in the sine/cosine arguments of line 692). Omitting $\sqrt{\delta_\alpha}$ in line 213 makes the approximation fail at order $O(\sqrt{|\tau_\alpha|})$ whenever $\delta_\alpha \neq 1$.
  2. In line 692, $\sqrt{\tau_\alpha}$ is real only for supercritical bifurcations ($\tau_\alpha > 0$) and undefined in $\mathbb{R}$ for subcritical bifurcations ($\tau_\alpha < 0$), where $\sqrt{|\tau_\alpha|}$ is required.
- **Counterexample**: `Papers.arxiv_2504_00268.counterexample_erratum5_intro_time_scale` (`ErrataAndWitnesses.lean`) takes $\dot{U} = V$, $\dot{V} = -4 U + \tau V - V^3$ ($\delta = 4$, $\mathcal{G}_2 = 0$, $p_3 = 3$, $q_3 = 0$, $r_0 = \sqrt{1/3}$, $\omega_0 = 1$). For all sufficiently small $\tau > 0$, a nontrivial periodic solution $(z, z')$ of (0.1) exists in the $\sqrt{|\tau|}$-scaled annulus $[r_0/4, 4r_0]$, and universally for every periodic solution $(z, z')$ staying in that annulus, every frequency $\omega$ with $|\omega - 1| \le 1/4$, and every phase shift $\phi_0 \in \mathbb{R}$, there exists $t \in [0, 2\pi]$ with $|z(t) - \sqrt{|\tau|} r_0 \sin(\omega t + \phi_0)| \ge \frac{r_0}{2}\sqrt{|\tau|}$.
- **Repaired statement**: Both `intro_theorem` / `intro_theorem_limit_const` and `final_proposition` (`MainTheorems.lean`) use the true time scale $\sqrt{\delta_\alpha}\omega_0 t$ and amplitude $\sqrt{|\tau_\alpha|}$ valid for both supercritical ($\tau_\alpha > 0$) and subcritical ($\tau_\alpha < 0$) Hopf bifurcations.
