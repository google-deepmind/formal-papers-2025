# Energy estimates for wave amplification in quasiperiodic Fibonacci time-modulated media

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, derivations, and theorems in Ilya Ruchiev and Bryn Davies, *"Energy estimates for wave amplification in quasiperiodic Fibonacci time-modulated media"* (`arXiv:2511.11140v1`).

## Formalization Notes

The following mathematical discrepancies appear in the compiled source `main.tex` (`arXiv:2511.11140v1`) and are resolved with explicit counterexamples and exact hypotheses in the Lean 4 formalization:

1. **Dispersion frequency permittivity exponent (`main.tex:122`)**
   - **Source statement**: After writing the one-dimensional wave equation $\partial_x^2 u - (\varepsilon(t)/c^2)\partial_t^2 u = 0$ (`\eqref{WE}`, `main.tex:115`) and the spatial Fourier ODE $\partial_t^2 \hat{u} + \Omega^2 \hat{u} = 0$ (`\eqref{ODE}`, `main.tex:120`), `main.tex:122` defines $\Omega = \Omega(k,t) := c^2 k^2 / \varepsilon(t)^2$.
   - **Note**: Substituting $u(x,t) = \hat{u}(k,t) e^{ikx}$ into $\partial_x^2 u - (\varepsilon(t)/c^2)\partial_t^2 u = 0$ yields $-k^2 \hat{u} - (\varepsilon(t)/c^2)\partial_t^2 \hat{u} = 0$, so the wave-equation dispersion relation is $\Omega^2 = c^2 k^2 / \varepsilon(t)$ (i.e., $\Omega = c|k|/\sqrt{\varepsilon(t)}$), rather than $\Omega = c^2 k^2 / \varepsilon(t)^2$.
   - **Formalization**: `fourierMode_satisfies_waveEq` (`TransferMatrices.lean`) proves that $\hat{u}(t)e^{ikx}$ solves `\eqref{WE}` under $\Omega^2 = c^2 k^2 / \varepsilon$, and `waveEq_dispersionFreq_discrepancy_counterexample` (`TransferMatrices.lean`) exhibits explicit parameters ($c = 1$, $\varepsilon = 2$, $k = 1$, $(\alpha, \beta) = (1, 0)$) where `dispersionFreq 1 1 2 = 1 / 4` fails both $\Omega^2 = c^2 k^2 / \varepsilon$ and `\eqref{WE}` at $(x, t) = (0, 0)$.

2. **Negation and band-edge boundary in the Bloch dispersion equivalence (`main.tex:185`)**
   - **Source statement**: `main.tex:185` states that $\max\{|\lambda_1|, |\lambda_2|\} > 1$ is equivalent to the dispersion relation `\eqref{eq:dispersion}` ($\cos(T\omega) = \frac{1}{2}\mathrm{tr}[\mathcal{M}_{\mathcal{F}_n}(k)]$) having a real-valued solution for $k$ and $\omega$.
   - **Note**: As stated consistently at `main.tex:188` and `main.tex:194`, $\max\{|\lambda_1|, |\lambda_2|\} > 1$ corresponds to $k$ lying in a $k$ gap, where $|\mathrm{tr}[\mathcal{M}_{\mathcal{F}_n}(k)]| > 2$ and `\eqref{eq:dispersion}` has **no** real-valued solution $\omega$. Moreover, at the band edge $|\mathrm{tr}(\mathcal{M})| = 2$ (for instance $\mathcal{M} = I_2$), $\max\{|\lambda_1|, |\lambda_2|\} = 1$ while $\cos(T\omega) = \pm 1$ admits real Bloch solutions $\omega$.
   - **Formalization**: `inKGap_iff_not_hasRealBlochSolution` and `isSU11_eigenpair_max_norm_gt_one_iff_inKGap` (`BlochDispersion.lean`) formalize the exact equivalence between $\max\{|\lambda_1|, |\lambda_2|\} > 1$, $|\mathrm{Re}(\mathrm{tr}(M))| > 2$, and $\neg \mathrm{HasRealBlochSolution}\ M\ T$ ($T \ne 0$), and `bandEdge_identity_hasRealBlochSolution_and_max_eigenvalue_eq_one` verifies the band-edge behavior at $M = I_2$.

3. **Two-step $k$-gap persistence in the non-negative Fricke–Vogt regime (`main.tex:198`)**
   - **Source statement**: `main.tex:198` states that if $k$ is in a $k$ gap for both $\mathcal{F}_N$ and $\mathcal{F}_{N+1}$ (i.e., $|x_N| > 2$ and $|x_{N+1}| > 2$), then $k$ lies in a $k$ gap for $\mathcal{F}_n$ for all $n \ge N$, citing Davies and Morini (*Proc. R. Soc. A* 480 (2024), 20230663).
   - **Note**: Under the Kohmoto trace map $x_{n+1} = x_n x_{n-1} - x_{n-2}$, two consecutive $k$ gaps $|x_N| > 2$ and $|x_{N+1}| > 2$ guarantee $|x_n| > 2$ for all $n \ge N$ unconditionally when the Fricke–Vogt invariant $I(x_0, x_1, x_2) = x_0^2 + x_1^2 + x_2^2 - x_0 x_1 x_2 - 4$ is negative (`inSuperKGap_of_two_consecutive_of_fricke_neg`), or whenever the preceding trace satisfies $|x_{N-1}| \le |x_{N+1}|$ (Davies–Morini, Theorem 3.1). However, every pair of temporal modulation blocks in $SU(1,1)$ satisfies $I(x_0, x_1, x_2) \ge 0$ (`frickeInvariant_blockTransferMatrix_nonneg`), and without the monotonicity bound $|x_{N-1}| \le |x_{N+1}|$ two consecutive $k$ gaps can re-enter a passband $|x_{N+2}| \le 2$.
   - **Formalization**: `inSuperKGap_of_escape_regime` (`SuperKGaps.lean`) proves unconditional persistence for all $n \ge k + 1$ under $2 < |x_{k+1}|$, $2 < |x_{k+2}|$, and $|x_k| \le |x_{k+2}|$, while `blockTransferMatrix_consecutive_inKGap_not_persistent_counterexample` (`SuperKGaps.lean`) constructs physical temporal-slab parameters ($\Omega_0 = 3\pi/4$, $\Omega_A = \pi/4$, $\Omega_B = 9\pi/4$, $\tau_0 = \tau_A = \tau_B = 1$, $I = 128/81 > 0$) with $|x_0| = 8/3 > 2$ and $|x_1| = 8/3 > 2$ yet $|x_2| = 14/9 < 2$.

4. **Sign of the trace-eigenvalue identity for negative-trace $k$ gaps (`main.tex:217`)**
   - **Source statement**: `main.tex:217` writes $x_n = \mathrm{tr}(\mathcal{M}_{\mathcal{F}_n}) = \lambda_{\mathcal{F}_n} + 1/\lambda_{\mathcal{F}_n}$ for $\lambda_{\mathcal{F}_n} = \max\{|\lambda_1|, |\lambda_2|\} > 1$.
   - **Note**: When $x_n < -2$, the two real eigenvalues of $\mathcal{M}_{\mathcal{F}_n}$ are negative ($-\lambda_{\mathcal{F}_n}$ and $-1/\lambda_{\mathcal{F}_n}$), so $x_n = -(\lambda_{\mathcal{F}_n} + 1/\lambda_{\mathcal{F}_n})$ and $|x_n| = \lambda_{\mathcal{F}_n} + 1/\lambda_{\mathcal{F}_n}$.
   - **Formalization**: `maxEigenvalueNorm_add_inv_eq_abs` (`EnergyGrowth.lean`) states and proves $|x| = \lambda + 1/\lambda$ for all $|x| > 2$.

## Source & Attribution

- **Title**: *Energy estimates for wave amplification in quasiperiodic Fibonacci time-modulated media*
- **Author(s)**: Ilya Ruchiev, Bryn Davies
- **Copyright**: Copyright © 2025 Ilya Ruchiev, Bryn Davies (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.11140 (`arXiv:2511.11140v1`); arXiv physics.optics (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical statements, derivations, convergence theorems, and concrete physical examples in `arXiv:2511.11140v1` are proven unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical time-stepping plots (`Fig. 1(b)–(c)`, `Fig. 2`, `Fig. 3`, `Fig. 4`) are represented through the exact analytical dispersion, trace-map, exponential growth-rate convergence, and concrete physical parameter-instantiation theorems.

## Module Structure

- [`Papers/arxiv_2511_11140.lean`](Papers/arxiv_2511_11140/): Root umbrella importing all paper modules.
- [`Papers/arxiv_2511_11140/TransferMatrices.lean`](Papers/arxiv_2511_11140/TransferMatrices.lean):
  - One-dimensional wave PDE $\partial_x^2 u - (\varepsilon/c^2)\partial_t^2 u = 0$, reciprocal-space ODE $\partial_t^2 \hat{u} + \Omega^2 \hat{u} = 0$, and piecewise-constant plane-wave modes $\hat{u}_j(t) = \alpha_j e^{-i\Omega_j t} + \beta_j e^{i\Omega_j t}$.
  - Fibonacci tiling words $\mathcal{F}_0 = B$, $\mathcal{F}_1 = A$, $\mathcal{F}_{n+2} = \mathcal{F}_{n+1} \cup \mathcal{F}_n$, word lengths $\mathbb{F}_n = \mathrm{fib}(n+1)$, and golden-ratio convergence of the $A$-to-$B$ letter ratio (`tendsto_count_A_div_count_B_goldenRatio`).
  - Unit-determinant $SU(1,1)$ transfer matrices conserving $|\alpha|^2 - |\beta|^2$, exact $C^1$ slab interface matching (`slabTransferMatrix_matches_c1_interface`), and Fibonacci supercell transfer matrices $\mathcal{M}_{\mathcal{F}_n}$.
- [`Papers/arxiv_2511_11140/BlochDispersion.lean`](Papers/arxiv_2511_11140/BlochDispersion.lean):
  - Temporal Bloch dispersion relation $\cos(T\omega) = \frac{1}{2}\mathrm{tr}(\mathcal{M})$, stroboscopic eigenpair iteration $\mathcal{M}^j(A\mathbf{v}_1 + B\mathbf{v}_2) = A\lambda_1^j \mathbf{v}_1 + B\lambda_2^j \mathbf{v}_2$, and three-way characterization of supercell $k$ gaps (`inKGap_iff_not_hasRealBlochSolution`, `isSU11_eigenpair_max_norm_gt_one_iff_inKGap`).
- [`Papers/arxiv_2511_11140/SuperKGaps.lean`](Papers/arxiv_2511_11140/SuperKGaps.lean):
  - Super $k$ gaps (`InSuperKGap`), Kohmoto trace-map recurrence $x_{n+1} = x_n x_{n-1} - x_{n-2}$ (`fibTrace_add_three`), Fricke–Vogt invariant $I(x,y,z) = x^2 + y^2 + z^2 - xyz - 4$, non-negativity $I \ge 0$ for temporal modulation blocks (`frickeInvariant_blockTransferMatrix_nonneg`), and super $k$-gap persistence (`inSuperKGap_of_escape_regime`).
- [`Papers/arxiv_2511_11140/EnergyGrowth.lean`](Papers/arxiv_2511_11140/EnergyGrowth.lean):
  - Instantaneous wave energy $E_j = |\alpha_j|^2 + |\beta_j|^2$, conservation on intervals of constant $\Omega(t)$ (`waveEnergy_propTransferMatrix_mulVec`), stroboscopic exponential amplification in a $k$ gap (`waveEnergy_eigenpair_pow_tendsto`), hyperbolic eigenvalue formula $\lambda_{\mathcal{F}_n} = (|x_n| + \sqrt{x_n^2 - 4})/2$, supercell growth-rate convergence $r_n = \log(\lambda_{\mathcal{F}_n}) / \mathbb{F}_n \to R \in (0, \infty)$ (`tendsto_supercellGrowthRate_of_escape_regime`), and a concrete physical instantiation (`physical_ftq_superKGap_and_positive_growth_rate_witness`).
- `## Formalization Notes`: Statement discrepancies and formalization notes with compiling counterexamples.
