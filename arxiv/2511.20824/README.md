# Formalization of `arXiv:2511.20824v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of the Truncated-Kernel Windowed Fourier Projection (TK-WFP) method for the 3D free-space wave equation from `main.tex` (`arXiv:2511.20824v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2511.20824v1`) during formalization in Lean 4, together with compiling counterexamples and adjusted formulations in `Papers.arxiv_2511_20824`.

### 1. Midpoint Phase Sign in the Fourier Transform of $\phi'$ (Section 2.1, eq. `(19)`)

- **Compiled statement**: Equation `(19)` writes the forward Fourier transform $\widehat{\phi'}(\omega) := \int_{\mathbb{R}} \phi'(t) e^{i\omega t}\,dt$ of the Kaiser–Bessel derivative supported on $[0, \delta]$ as
  $$\widehat{\phi'}(\omega) = \frac{b e^{-i\delta\omega/2}}{\sinh b}\,\mathrm{sinc}\sqrt{\left(\frac{\delta\omega}{2}\right)^2 - b^2}.$$
- **Note**: Substituting $t = \frac{\delta}{2}(1 + s)$ with $s \in [-1, 1]$ yields $e^{i\omega t} = e^{+i\delta\omega/2} e^{i(\delta\omega/2)s}$, so the midpoint phase factor in the forward integral $\int_{\mathbb{R}} \phi'(t) e^{i\omega t}\,dt$ is $e^{+i\delta\omega/2}$ rather than $e^{-i\delta\omega/2}$ (while the modulus $|\widehat{\phi'}(\omega)|$ is unchanged).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2511_20824.counterexample_windowFT_neg_phase` (at $b = 1$, $\delta = 2$, $\omega = \pi / 2$).
  - Repair: `Papers.arxiv_2511_20824.forwardFourier1D_kbWindowDeriv` (and modulus identity `Papers.arxiv_2511_20824.norm_forwardFourier1D_kbWindowDeriv`).

### 2. Missing $(1 - \varepsilon^2)^{-1}$ Factor in Lemma 2.1 (Section 2.1, eq. `(20)`) and Appendix A

- **Compiled statement**: Lemma 2.1 (Section 2.1, eq. `(20)`) states that for $\delta > 0$, $0 < \varepsilon < 1$, $b = \ln(1/\varepsilon)$, and $\theta > 1$,
  $$|\widehat{\phi'}(\omega)| < \frac{4b\theta}{\delta} \cdot \frac{\varepsilon}{|\omega|} \qquad \text{for all } |\omega| \ge \frac{2b}{\delta\sqrt{1 - 1/\theta^2}}.$$
- **Note**: In Appendix A (proof of Lemma 2.1), $\sinh b = \frac{1 - \varepsilon^2}{2\varepsilon} < \frac{1}{2\varepsilon}$ holds for $0 < \varepsilon < 1$, so taking reciprocals reverses the inequality: $\frac{1}{\sinh b} = \frac{2\varepsilon}{1 - \varepsilon^2} > 2\varepsilon$. Consequently, as $\varepsilon \to 1^-$, the prefactor $\frac{4b\theta}{\delta}$ underestimates $|\widehat{\phi'}(\omega)|$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2511_20824.counterexample_windowFourierLem_unrepaired` (at $\delta = 2$, $\varepsilon = 9/10$, $\theta = 2$, and $\omega = \sqrt{(\pi/2)^2 + (\ln(10/9))^2}$).
  - Repairs: `Papers.arxiv_2511_20824.norm_forwardFourier1D_kbWindowDeriv_le` (exact prefactor $\frac{4b\theta}{\delta(1 - \varepsilon^2)}$), `Papers.arxiv_2511_20824.norm_forwardFourier1D_kbWindowDeriv_lt_weak` ($\varepsilon$-independent strict prefactor $\frac{2(2b + 1)\theta}{\delta}$), and `Papers.arxiv_2511_20824.norm_forwardFourier1D_kbWindowDeriv_le_small_eps` (prefactor $\frac{8b\theta}{\delta}$ for $\varepsilon \le 1/\sqrt{2}$).

### 3. Implicit Regime Condition $\delta \le 2\sqrt{3}$ in Appendix B (Proof of Theorem 1)

- **Compiled statement**: The proof of Theorem 1 in Appendix B writes
  $$\psi(\tau) := \phi(\tau)\phi(A - \tau) = \phi(\tau)[1 - \phi(\tau - A + \delta)] = \phi(\tau) - \phi(\tau - A + \delta)$$
  without explicitly restating the standing separation condition $\delta \le A - \delta$ (equivalently $\delta \le 2\sqrt{3}$ when $A = 2\sqrt{3} + \delta$, noted in Section 2.2).
- **Note**: When $\delta > 2\sqrt{3}$, $A - \delta = 2\sqrt{3} < \delta$, so there exist $\tau \in (0, \delta)$ with $\tau - A + \delta > 0$, making $\phi(\tau)\phi(\tau - A + \delta) > 0$ and $\phi(\tau)\phi(A - \tau) < \phi(\tau) - \phi(\tau - A + \delta)$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2511_20824.counterexample_windowProduct_large_delta` (at $\delta = 4 > 2\sqrt{3}$, $b = 1$, and $\tau = 7/2$).
  - Repairs: `Papers.arxiv_2511_20824.windowProduct_eq_sub` and `Papers.arxiv_2511_20824.kbWindowProduct_eq_sub` (under $\delta \le 2\sqrt{3}$), and `Papers.arxiv_2511_20824.norm_kbHistoryFourierCoeff_le_general_delta` (valid for unrestricted $\delta > 0$).

### 4. Prefactor Correction in Appendix B and Theorem 1 (Section 3.2, eq. `(28)`)

- **Compiled statement**: In the proof of Theorem 1 in Appendix B, the bound $|\hat{\psi}(\omega)| \le \frac{2|\widehat{\phi'}(\omega)|}{|\omega|} < \frac{4b\theta}{\delta}\frac{\varepsilon}{\omega^2}$ omits the factor of $2$ (as well as the $(1 - \varepsilon^2)^{-1}$ factor from Lemma 2.1) and carries that prefactor into the explicit constant $C$ for Theorem 1 (Section 3.2, eq. `(28)`).
- **Note**: Multiplying $|\widehat{\phi'}(\omega)| \le \frac{4b\theta}{\delta(1 - \varepsilon^2)}\frac{\varepsilon}{|\omega|}$ by $2 / |\omega|$ yields $\frac{8b\theta}{\delta(1 - \varepsilon^2)}\frac{\varepsilon}{\omega^2}$ (or $\frac{4(2b + 1)\theta}{\delta}\frac{\varepsilon}{\omega^2}$ in $\varepsilon$-independent strict form).
- **Formalization**: `Papers.arxiv_2511_20824.norm_angularFourier_kbRampDiff_le`, `Papers.arxiv_2511_20824.norm_angularFourier_kbRampDiff_lt_weak`, `Papers.arxiv_2511_20824.alphaDecayConstSharp`, `Papers.arxiv_2511_20824.alphaDecayConst`, `Papers.arxiv_2511_20824.norm_kbHistoryFourierCoeff_le_sharp`, and `Papers.arxiv_2511_20824.norm_kbHistoryFourierCoeff_le_weak`.

## Source & Attribution

- **Title**: *Truncated kernel windowed Fourier projection: a fast algorithm for the 3D free-space wave equation*
- **Author(s)**: Nour G. Al Hassanieh, Alex H. Barnett, Leslie Greengard
- **Copyright**: Copyright © 2025 Nour G. Al Hassanieh, Alex H. Barnett, Leslie Greengard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.20824 (`arXiv:2511.20824v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, constructions, propositions, lemmas, theorems, remarks, and Appendix A–B proofs in Sections 1–7 and Appendices A–B of `arXiv:2511.20824v1`, together with adjusted formulations and counterexample witnesses for the formalization notes documented in `## Formalization Notes`. Experimental CPU wall-clock timings and empirical benchmark plots in Section 6 (Numerical results) are empirical measurements rather than mathematical claims and are outside the formal theorem scope.

## Module Map

- `Papers/arxiv_2511_20824.lean`: Root umbrella module re-exporting all submodules below.
- `Papers/arxiv_2511_20824/KaiserBesselWindow.lean`: Computational cube $B = [-1, 1]^3$, difference cube $[-2, 2]^3$, sharp minimal truncation horizon $A = 2\sqrt{3} + \delta$, Kaiser–Bessel blending window $\phi$ and derivative $\phi'$, reflection symmetry $\phi(\delta - t) = 1 - \phi(t)$, analytical Fourier transform $\widehat{\phi'}(\omega)$ (eq. `(19)`), and Lemma 2.1 (eq. `(20)`) with formalization notes counterexamples and repairs.
- `Papers/arxiv_2511_20824/ProductFourierDecay.lean`: 1D angular forward Fourier transform on $L^1(\mathbb{R}) \cup L^2(\mathbb{R})$, Plancherel product convolution identity, $L^1$ Fourier bounds (Appendix B, Remark B.1), and Appendix B, Lemma B.1.
- `Papers/arxiv_2511_20824/WavePotentialSplit.lean`: 3D free-space wave equation and retarded potential $u$, spatially and temporally truncated Green's measure $\mathcal{G}_A$, local/history potential splitting $u = u_l + u_h$, neighbor set $\mathcal{N}_\delta(x)$, sparse precomputed local evaluation matrix $Q_{ij}$, volumetric neighbor scaling, and exact 3D spatial Fourier transform of $u_h$.
- `Papers/arxiv_2511_20824/HistoryDiscretization.lean`: 3D infinite trapezoidal Fourier discretization, exact zero aliasing on $B = [-1, 1]^3$ when $\Delta k \le 2\pi / (A + 2)$ (Proposition 3.1), unit three-torus periodization, Parseval $\ell^2(\mathbb{Z}^3)$ summability, and unconditional $L^2(B)$ convergence.
- `Papers/arxiv_2511_20824/HistoryTruncation.lean`: Product window shifted-difference identity for $\delta \le 2\sqrt{3}$ (and $\delta > 2\sqrt{3}$ counterexample), Theorem 1 (Section 3.2, eq. `(28)`) super-bandlimit $O(M \varepsilon \|k\|^{-3})$ decay of $\alpha(k, t)$, and unrestricted-$\delta$ decay bound.
- `Papers/arxiv_2511_20824/HistoryConvergence.lean`: Pointwise and uniform convergence on $B$ under $\ell^1(\mathbb{Z}^3)$ summability, $O(\|k\|^{-4})$ spectral decay and unconditional 3D lattice summability for $C^3$ windows (Remark 3.1), and a concrete $C^\infty$ monotone blending ramp witness.
- `Papers/arxiv_2511_20824/HistoryEvolution.lean`: Creation and annihilation kernels $\Psi$ and $\Psi_A$ (extended continuously to $k = 0$), forcing term $F(k, t)$, second-order harmonic-oscillator ODE initial value problem `(32)`, Duhamel integral representation `(35)`, exact $2 \times 2$ one-step evolution recurrence (Lemma 4.1, eq. `(36)`), discrete $W$-step quadrature sums `(38)`, and Kaiser–Bessel endpoint jump bound.
- `Papers/arxiv_2511_20824/ParameterSelection.lean`: Algorithmic parameter-selection formulas ($W$, $K$, $\Delta k$, $N$) from Sections 3.3 and 4.1, periodic-to-free-space FFT step ratio (Remark 7.1), eight-corner non-vacuity witness (Section 6.1), discrete error metrics $\mathcal{E}_{\Delta t}, \tilde{\mathcal{E}}_{\Delta t}$, and cruller surface parametrization and containment in $B$ (Section 6.2).
