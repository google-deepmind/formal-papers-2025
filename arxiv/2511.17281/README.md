# Kac-Stroock Type Approximations for the Brownian Motion (`arXiv:2511.17281v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xavier Bardina and Salim Boukfal, *"Kac-Stroock type approximations for the Brownian motion"* ([arXiv:2511.17281v1](https://arxiv.org/abs/2511.17281)).

## Scope

Every definition and theorem in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Formalization Notes

- **Theorem 2.1 (`0 < Var(U_1)` non-degeneracy)**: In Theorem 2.1 (Section 2), the normalizing constant satisfies $C^2 = \mathbb{E}[U_1]/\mathrm{Var}(U_1)$, which tacitly requires $\mathrm{Var}(U_1) > 0$ (and $\mathbb{E}[U_1] > 0$). Because division by zero in Lean evaluates to `0` rather than being undefined, `0 < Var(U_1)` (and `0 < E[U_1]`) is stated explicitly as a hypothesis in `tendsto_kacStroockProcess_stdWienerMeasure` and `tendstoInDistribution_kacStroockProcess`.

## Module Map

- **`Papers/arxiv-2511.17281.lean`**: Root module publicly importing the five formalization components.
- **`Papers/arxiv-2511.17281/ProcessDefinitions.lean`**: Pointwise and `C(unitInterval, ℝ)` realizations of the Kac-Stroock renewal processes
  $$X_n(t) = C\sqrt{n} \int_0^t (-1)^{L(nu)}\,du, \qquad t \in [0, 1],$$
  the inter-arrival scaling identity (`kacStroockEval_scale`), the random-sum and boundary-remainder decomposition (`kacStroockEval_eq_randomSumPart_add_boundaryRemainder`), overshoot majorants $\tilde{R}_n, \tilde{\tilde{R}}_n$, the normalized renewal time change $\Phi_n$, the alternating walk $\tilde{W}_n$, paired differences $U_{2j-1} - U_{2j}$, and the dyadic clock $\Psi_n$.
- **`Papers/arxiv-2511.17281/RemainderBounds.lean`**: $L^p$ maximal-term convergence $n^{-1/2}\max_{1 \le i \le n} U_i \to 0$ in probability for $p > 2$ (`tendsto_mul_sqrt_inv_finset_sup'_inMeasure`), renewal counting tail bounds, uniform convergence in probability of $\Phi_n(t) \to t$, and sup-norm convergence in probability of the boundary remainder $R_n$ and odd-term remainder to $0$.
- **`Papers/arxiv-2511.17281/TimeChangedDonsker.lean`**: Independence, identical distribution, centering, and variance $2\mathrm{Var}(U_1)$ of the paired differences $U_{2j-1} - U_{2j}$; Skorokhod-space Donsker invariance principle for the paired walk (`tendstoInDistribution_cadlagPairedWalk`) and its time-rescaled version $\tilde{W}_n(t/\mu)$ (`tendstoInDistribution_scaledPairedWalk`).
- **`Papers/arxiv-2511.17281/BrokenLineApproximation.lean`**: Continuous piecewise-linear interpolation `evenDiffBrokenLine` on `C(unitInterval, ℝ)`, weak convergence to `stdWienerMeasure` (`tendsto_evenDiffBrokenLine_stdWienerMeasure`), and uniform-norm convergence in probability $\|X_n - W_n^{\mathrm{lin}}\|_\infty \to 0$ (`tendstoInMeasure_norm_kacStroockProcess_sub_evenDiffBrokenLine`).
- **`Papers/arxiv-2511.17281/MainTheorem.lean`**:
  - `Papers.arxiv_2511_17281.tendsto_kacStroockProcess_stdWienerMeasure`: Theorem 2.1 (Section 2), weak convergence of `kacStroockProcess T C n` in `ProbabilityMeasure C(unitInterval, ℝ)` to `stdWienerMeasure`.
  - `Papers.arxiv_2511_17281.tendstoInDistribution_kacStroockProcess`: `TendstoInDistribution` formulation into the canonical glued Brownian motion on `C(unitInterval, ℝ)`.
  - `Papers.arxiv_2511_17281.tendsto_kacStroockProcess_of_one_lt_mean`: specialization to $\mu = \mathbb{E}[U_1] > 1$.
  - `Papers.arxiv_2511_17281.tendsto_kacStroockProcess_via_scaling` and `Papers.arxiv_2511_17281.tendsto_kacStroockProcess_of_one_le_mul_scaling`: the scaling reduction $\tilde{U}_k = U_k / (\rho \mu)$ ($\rho \in (0, 1)$).
  - `Papers.arxiv_2511_17281.exists_kacStroock_renewal_witness`: non-vacuity witness on an i.i.d. $\{1, 3\}$-valued renewal process.

## Source & Attribution

- **Title**: Kac-Stroock type approximations for the Brownian motion
- **Authors / Creators**: Xavier Bardina, Salim Boukfal
- **Copyright**: Copyright © 2025 Xavier Bardina, Salim Boukfal
- **Source**: [https://arxiv.org/abs/2511.17281](https://arxiv.org/abs/2511.17281) (`arXiv:2511.17281v1`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: Provided "as-is" without warranties of any kind, express or implied, as set forth in Section 5 of the CC BY 4.0 license.
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adaptation translated and formalized from the LaTeX source of `arXiv:2511.17281v1`.
- **Non-Endorsement**: No endorsement of this adaptation by the original authors or licensors is implied.
