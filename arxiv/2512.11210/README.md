# Formalization of `arXiv:2512.11210v1`: Pseudomeasure Distributions for Nonseparable, Nonlocal Mean Field Games

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Pseudomeasure distributions for nonseparable, nonlocal mean field games* (`arXiv:2512.11210v1`, `PM-MFG-v6.tex`) by David M. Ambrose, Milton C. Lopes Filho, Anna L. Mazzucato, and Helena J. Nussenzveig Lopes.

## Formalization Notes

The notes below record statement discrepancies found between the compiled preprint `PM-MFG-v6.tex` (`arXiv:2512.11210v1`) and the formalized theorems in `Papers/arxiv_2512_11210/Stability.lean`. All repairs and counterexamples compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 2 (`\label{Main2}`, Case 1): Duplicate Exponent Hypothesis Omitting $\tilde{p}_{f_i} + p_{g_i} > 0$

- **Source location**: `PM-MFG-v6.tex`, Theorem 2, Case 1, lines 903–909.
- **Note**: In Case 1, the printed exponent hypotheses duplicate $p_{f_1} + \tilde{p}_{g_1} > 0$ (line 905) and $p_{f_2} + \tilde{p}_{g_2} > 0$ (line 908), omitting the symmetric exponent conditions
  $$\tilde{p}_{f_1} + p_{g_1} > 0 \quad \text{and} \quad \tilde{p}_{f_2} + p_{g_2} > 0$$
  that appear in Theorem 1(a) (line 562) and are required in Lemma 1 (`\label{hamiltonianLipschitz}`, lines 449 and 459) to make the Lipschitz coefficients $2 c_{g_i} \tilde{c}_{f_i} \rho_1^{p_{g_i} + \tilde{p}_{f_i}} \rho_2$ small as $\|v_j\|_{(\mathcal{B}_{\alpha T})^d} \le \varepsilon \to 0$.
- **Formal counterexample**: `Papers.arxiv_2512_11210.counterexample_main2_case1_missing_exponent` in [`Stability.lean`](Papers/arxiv_2512_11210/Stability.lean) exhibits an explicit 1D instance ($d = 1$, $T = 1$, $\alpha = 1/2$, $M = 2$) with smooth Radon-measure initial data, strictly positive Assumption 1 and Assumption 2 constants (and $c_G + \tilde{c}_G < 1/2$), and $p_{f_1} + p_{g_1} > 0$, $p_{f_1} + \tilde{p}_{g_1} > 0$, $p_{f_2} + p_{g_2} > 0$, $p_{f_2} + \tilde{p}_{g_2} > 0$, $\tilde{p}_{f_2} + p_{g_2} > 0$, while $\tilde{p}_{f_1} = p_{g_1} = 0$. For every $\varepsilon > 0$, there exist mild solutions with $\|v_i\| < \varepsilon$ whose separation exceeds both $4\|m_0^1 - m_0^2\|_{PM^0}$ and $4(1 + \sqrt{d}\,\tilde{c}_G \Psi_2(2M))\|m_0^1 - m_0^2\|_{PM^0}$.
- **Formalization**: `Papers.arxiv_2512_11210.continuous_dependence_of_small_velocity` in [`Stability.lean`](Papers/arxiv_2512_11210/Stability.lean) includes all six positive-exponent conditions from Theorem 1(a).

### 2. Theorem 2 (`\label{Main2}`, Cases 1 and 2): Omitted Payoff Constant $\tilde{c}_G \Psi_2(2M)$ in the Stability Estimate and Smallness Threshold

- **Source location**: `PM-MFG-v6.tex`, Theorem 2, lines 910–925 and proof lines 938–943, 976.
- **Note**: In lines 938–943, the proof invokes the payoff contraction estimate `\eqref{LipschitzBoundPayoff}` proved in Theorem 1 (lines 775–811), where $m_0^1 = m_0^2$ caused the linear heat term $e^{\Delta T}(m_0^1 - m_0^2)$ in $\Omega(v_1, m_1) - \Omega(v_2, m_2)$ to cancel. When $m_0^1 \neq m_0^2$, the difference $\Omega(v_1, m_1) - \Omega(v_2, m_2)$ retains $e^{\Delta T}(m_0^1 - m_0^2)$, contributing
  $$\left\| e^{\Delta(T-t)} \nabla\big(G(m_1(\cdot, T)) - G(m_2(\cdot, T))\big) \right\|_{(\mathcal{B}_{\alpha T})^d} \le \sqrt{d}\,\tilde{c}_G \Psi_2(2M)\left(\|m_0^1 - m_0^2\|_{PM^0} + \|I^+(m_1, H_2(v_1, m_1)) - I^+(m_2, H_2(v_2, m_2))\|_{\mathcal{PM}^\alpha}\right)$$
  (where the $\sqrt{d}$ factor comes from bounding $\|\nabla g\|_{(B_{\alpha T})^d}$ by $\|g\|_{B_{1,\alpha T}}$ in dimension $d \ge 1$). Consequently:
  1. The smallness thresholds $\varepsilon$ (Case 1) and $\delta$ (Case 2) must also depend on $\tilde{c}_G$ and $\Psi_2(2M)$ (via $G$) so that the Duhamel perturbation factor satisfies $\sqrt{d}\,\tilde{c}_G \Psi_2(2M)\,\|I^+(m_1, H_2) - I^+(m_2, H_2)\| \le \tfrac{1}{4}(\|m_1 - m_2\| + \|v_1 - v_2\|)$.
  2. The linear-data term in the stability bound picks up the multiplier $1 + \sqrt{d}\,\tilde{c}_G \Psi_2(2M)$, yielding the sharp right-hand side $4(1 + \sqrt{d}\,\tilde{c}_G \Psi_2(2M))\|m_0^1 - m_0^2\|_{PM^0}$ rather than the literal $4\|m_0^1 - m_0^2\|_{PM^0}$ printed in lines 913, 924, and 976.
- **Formal counterexample**: `Papers.arxiv_2512_11210.counterexample_main2_payoff_constant` in [`Stability.lean`](Papers/arxiv_2512_11210/Stability.lean) constructs an explicit 1D family ($d = 1$, $T = 1$, $\alpha = 1/2$, $M = 2$) with smooth Radon-measure initial data, strictly positive Assumption 1 and Assumption 2 constants, and all six amended exponent sums strictly positive, such that for every $\delta > 0$ (Case 2) and every $\varepsilon > 0$ (Case 1) there exist mild solutions satisfying $4\|m_0^1 - m_0^2\|_{PM^0} < \|v_1 - v_2\|_{(\mathcal{B}_{1/2})^1} + \|m_1 - m_2\|_{\mathcal{PM}^{1/2}}$.
- **Formalization**: `Papers.arxiv_2512_11210.continuous_dependence_of_small_velocity` and `Papers.arxiv_2512_11210.continuous_dependence_of_small_hamiltonian` in [`Stability.lean`](Papers/arxiv_2512_11210/Stability.lean) prove the bound with right-hand side $4(1 + \sqrt{d}\,\tilde{c}_G \Psi_2(2M))\|m_0^1 - m_0^2\|_{PM^0}$ and thresholds $\varepsilon, \delta$ depending on $G$. (Note that when $m_0^1 = m_0^2$, the factor $4(1 + \sqrt{d}\,\tilde{c}_G \Psi_2(2M))\|m_0^1 - m_0^2\|_{PM^0}$ vanishes, preserving the uniqueness corollaries used in Theorem 3.)

## Source & Attribution

- **Title**: *Pseudomeasure distributions for nonseparable, nonlocal mean field games*
- **Author(s)**: David M. Ambrose, Milton C. Lopes Filho, Anna L. Mazzucato, Helena J. Nussenzveig Lopes
- **Copyright**: Copyright © 2025 David M. Ambrose, Milton C. Lopes Filho, Anna L. Mazzucato, Helena J. Nussenzveig Lopes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.11210 (`arXiv:2512.11210v1`, `PM-MFG-v6.tex`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, analytical estimates, examples, existence theorems, continuous dependence estimates, weak-$\ast$ convergence results, and counterexamples in this formalization are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external theorem postulates.

Two statement discrepancies in Theorem 2 of `arXiv:2512.11210v1` were identified during formalization: the formalization proves amended forms in `Papers/arxiv_2512_11210/Stability.lean` together with compiling counterexamples refuting the literal unamended Theorem 2 formulations; see `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv_2512_11210.lean`](Papers/arxiv_2512_11210/): Root module exporting all components below.
- [`FourierWiener.lean`](Papers/arxiv_2512_11210/FourierWiener.lean): The $d$-torus $\mathbb{T}^d = (\mathbb{R}/2\pi\mathbb{Z})^d$, normalized Haar probability measure, multivariate Fourier modes and coefficients, exponentially weighted Wiener spaces $B_\beta(\mathbb{T}^d)$ ($\beta \ge 0$), Banach algebra submultiplicativity, smooth periodic lifts, and holomorphic strip extensions for $\beta > 0$.
- [`Spaces.lean`](Papers/arxiv_2512_11210/Spaces.lean): Weighted derivative spaces $B_{1,\beta}(\mathbb{T}^d)$ and spatial gradients/Fréchet differentiability, pseudomeasure spaces $PM^\beta(\mathbb{T}^d)$, duality $PM^0(\mathbb{T}^d) \simeq (B_0(\mathbb{T}^d))^\ast$, analytic synthesis on $PM^\beta$ for $\beta > 0$, bounded Radon measures $\mathcal{BM}(\mathbb{T}^d)$, weak-$\ast$ convergence `TendstoWeakStarBM`, and the $PM^0$-separation estimate $\|\delta_0 - \delta_\varepsilon\|_{PM^0} = 2$ for $\varepsilon/(2\pi) \notin \mathbb{Q}$ (`norm_dirac_sub_dirac_rat`).
- [`SpaceTimeSpaces.lean`](Papers/arxiv_2512_11210/SpaceTimeSpaces.lean): Space-time Wiener spaces $\mathcal{B}_\beta$ and $(\mathcal{B}_\beta)^d$, space-time pseudomeasure spaces $\mathcal{PM}^\alpha$, spatial pairing (`spaceTimePairing`, `\eqref{ABound}`), and Banach-module multiplication (`mulWienerPseudomeasure`, `\eqref{productEstimate}`).
- [`Operators.lean`](Papers/arxiv_2512_11210/Operators.lean): Forward and backward heat semigroups (`forwardHeatPM`, `backwardHeatWiener`, `backwardHeatGrad`), forward Duhamel operator $I^+$ (`duhamelPlus`, Lemma 2 `\label{I+Lemma}`), and backward Duhamel operator $I^-$ (`duhamelMinus`, Lemma 3 `\label{I-Lemma}`).
- [`Assumptions.lean`](Papers/arxiv_2512_11210/Assumptions.lean): Nonlocal Hamiltonians $H_1, H_2$ (`nonlocalHamiltonian1`, `nonlocalHamiltonian2`), terminal distribution $\Omega(v, m)$ (`terminalDist`), fixed-point map $\mathcal{T}$ (`mfgMap`), `IsMildSolution`, Assumption 1 (`HamiltonianAssumptionAt`, `HamiltonianScaleAssumption`), Lemma 1 (`norm_nonlocalHamiltonian1_sub_le`, `norm_nonlocalHamiltonian2_sub_le`), and Assumption 2 (`PayoffAssumption`).
- [`Examples.lean`](Papers/arxiv_2512_11210/Examples.lean): Verification of Assumptions 1 and 2 for Examples 1–4 from Section 3 (quartic velocity Hamiltonian, quadratic velocity Hamiltonian, Fourier-truncated diagonal sine payoff, and Bessel-type smoothing operator $L^\gamma$).
- [`Existence.lean`](Papers/arxiv_2512_11210/Existence.lean): Theorem 1 (`\label{Main1}`, parts (a) and (b)): existence and local-ball uniqueness via the Banach contraction mapping principle (`exists_unique_mildSolution_of_small_payoff`, `exists_unique_mildSolution_of_small_payoff_uniform`, `exists_unique_mildSolution_of_small_hamiltonian`).
- [`Stability.lean`](Papers/arxiv_2512_11210/Stability.lean): Sharp amended Theorem 2: `continuous_dependence_of_small_velocity` (Case 1), `continuous_dependence_of_small_hamiltonian` (Case 2), uniqueness corollaries (`mildSolution_unique_of_small_velocity`, `mildSolution_unique_of_small_hamiltonian`), and the two Radon-measure counterexamples `counterexample_main2_case1_missing_exponent` and `counterexample_main2_payoff_constant`.
- [`Compactness.lean`](Papers/arxiv_2512_11210/Compactness.lean): Analytic space-time synthesis on $\mathbb{T}^d \times [\sigma, T]$ ($\sigma > 0$), uniform Lipschitz equicontinuity (`abs_mildSolution_v_sub_le`, `abs_mildSolution_m_sub_le`), and simultaneous Arzelà–Ascoli diagonal subsequence extraction (`exists_subseq_uniform_limit_mildSolution`).
- [`WeakStarConvergence.lean`](Papers/arxiv_2512_11210/WeakStarConvergence.lean): Theorem 3: limit passage in the mild formulation (`exists_subseq_mildSolution_limit`) and weak-$\ast$-to-uniform/weak-$\ast$ convergence of mild solutions (`tendsto_mildSolution_of_weakStar_of_small_velocity`, `tendsto_mildSolution_of_weakStar_of_small_hamiltonian`).
- [`DiracConvergence.lean`](Papers/arxiv_2512_11210/DiracConvergence.lean): Concrete Section 5 shifted Dirac-mass family $\mu_0^n = \delta_{1/(n+1)} \rightharpoonup^* \delta_0$ showing $\|\mu_0^n - \mu_0\|_{PM^0} = 2$ alongside uniform/weak-$\ast$ convergence of the corresponding Example 1 mild solutions (`dirac_weakStar_mildSolution_convergence`).

## Source Paper Correspondence

| Source item (`PM-MFG-v6.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| $B_\beta, \mathcal{B}_\beta, B_{1,\beta}, PM^\beta, \mathcal{PM}^\alpha, \mathcal{BM}(\mathbb{T}^d)$ | `WienerSpace`, `SpaceTimeWiener`, `WienerC1Space`, `PseudomeasureSpace`, `SpaceTimePseudomeasure`, `BoundedRadonMeasure` | `FourierWiener`, `Spaces`, `SpaceTimeSpaces` |
| `\eqref{productEstimate}`, `\eqref{ABound}` | `norm_mulWienerPseudomeasure_le`, `norm_spaceTimePairing_le` | `SpaceTimeSpaces` |
| Lemma 2, Lemma 3 | `norm_duhamelPlus_apply_le`, `norm_duhamelMinus_apply_le` | `Operators` |
| `\eqref{formOfHamiltonians}`, `\eqref{duhamelM}`, `\eqref{duhamelV}`, Assumptions 1–2 | `nonlocalHamiltonian1`, `nonlocalHamiltonian2`, `IsMildSolution`, `HamiltonianAssumptionAt`, `PayoffAssumption` | `Assumptions` |
| Lemma 1 | `norm_nonlocalHamiltonian1_sub_le`, `norm_nonlocalHamiltonian2_sub_le` | `Assumptions` |
| Section 3, Examples 1–4 | `hamiltonianScaleAssumption_example1`, `hamiltonianScaleAssumption_example2`, `payoffAssumption_example3`, `payoffAssumption_besselSmoothing` | `Examples` |
| Theorem 1 (`\label{Main1}`, parts (a)–(b)) | `exists_unique_mildSolution_of_small_payoff`, `exists_unique_mildSolution_of_small_hamiltonian` | `Existence` |
| Section 5 Dirac separation (`\|\delta_0 - \delta_\varepsilon\|_{PM^0} = 2$) | `norm_dirac_sub_dirac_of_irrational`, `norm_dirac_sub_dirac_rat`, `dirac_weakStar_mildSolution_convergence` | `Spaces`, `DiracConvergence` |
| Theorem 2 (`\label{Main2}`, amended Cases 1–2) | `continuous_dependence_of_small_velocity`, `continuous_dependence_of_small_hamiltonian`, `mildSolution_unique_of_small_velocity`, `mildSolution_unique_of_small_hamiltonian` | `Stability` |
| Theorem 3 | `tendsto_mildSolution_of_weakStar_of_small_velocity`, `tendsto_mildSolution_of_weakStar_of_small_hamiltonian`, `dirac_weakStar_mildSolution_convergence` | `WeakStarConvergence`, `DiracConvergence` |
