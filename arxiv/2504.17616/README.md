# Formalization of `arXiv:2504.17616v1`: One-Dimensional $q$-State Modified Potts Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the mathematical statement discrepancies identified while formalizing
Hasan Akın, *One-dimensional $q$-state modified Potts model and its thermodynamic functions*
(`arXiv:2504.17616v1`, `Modified-Potts-Model-JSTAT.tex`), together
with formal counterexamples and adjusted formulations proved under standard Lean axioms.

### 1. Finite-$N$ Partition Function vs. Open-Chain Partial Partition Sums (Eq. (2.5))

- **Source location**: Section 2, Eq. (2.5) (`Modified-Potts-Model-JSTAT.tex:277-283`), with
  partial partition recursion in Eq. (2.4) (`Modified-Potts-Model-JSTAT.tex:268-272`) and
  transfer-matrix recursion in Eq. (2.6) (`Modified-Potts-Model-JSTAT.tex:304-331`).
- **Note**: Equation (2.5) equates the periodic-boundary partition function
  $Z^{(N)}(\beta, h, J) = \mathrm{Tr}((\mathbf{M}^{(q)})^N)$ with the sum of open-chain partial
  partition functions $\sum_{\sigma(x)\in\Phi} Z_{\sigma(x)}^{(n)}(\beta, h, J)$ generated from a
  fixed boundary condition vector $v_0$ via $Z^{(N)} = (\mathbf{M}^{(q)})^N v_0$. For any $q \ge 2$
  and finite chain length $N$, these two partition sums differ. In particular, at $N = 1$ with
  unit boundary weights $v_0 = \mathbf{1}$,
  $$Z_{\mathrm{per}}^{(1)} = q e^{-h - J\beta} \neq
    q \bigl(e^{-h - J\beta} + (q - 1) e^{h + J\beta}\bigr) = Z_{\mathrm{open}}^{(1)}.$$
  Moreover, for $q \ge 2$ and $h + J\beta \neq 0$, no fixed boundary vector $v_0 \in \mathbb{R}^q$
  makes $\sum_{x} ((\mathbf{M}^{(q)})^N v_0)_x = \mathrm{Tr}((\mathbf{M}^{(q)})^N)$ hold for all
  $N \ge 1$ simultaneously.
- **Formal counterexamples**:
  - `Papers.arxiv_2504_17616.periodicPartitionFn_one_ne_openPartitionFn`
    (`Papers/arxiv_2504_17616/Model.lean`): proves `periodicPartitionFn q 1 β h J ≠ openPartitionFn q 1 β h J`
    for all `q ≥ 2` and `β, h, J : ℝ`.
  - `Papers.arxiv_2504_17616.not_exists_boundaryVec_periodicPartitionFn_eq_sum_partialPartitionVec`
    (`Papers/arxiv_2504_17616/SpectrumAndFreeEnergy.lean`): proves `¬ ∃ v₀, ∀ N ≥ 1,
    periodicPartitionFn q N β h J = ∑ x, partialPartitionVec q β h J v₀ N x` whenever `q ≥ 2`
    and `h + J * β ≠ 0`.
- **Repair (downstream thermodynamic limit preserved)**:
  - `Papers.arxiv_2504_17616.tendsto_freeEnergy_periodicPartitionFn` and
    `Papers.arxiv_2504_17616.tendsto_freeEnergy_openPartitionFn`
    (`Papers/arxiv_2504_17616/SpectrumAndFreeEnergy.lean`): both the periodic partition function and
    the open-chain partial sum yield the exact same bulk free energy per site `freeEnergy β h J q`
    as $N \to \infty$, leaving Eq. (3.1) and all downstream thermodynamic formulas intact.

### 2. $q$-Monotonicity of the Specific Heat Capacity Peak (Section 4.4, `Modified-Potts-Model-JSTAT.tex:867`)

- **Source location**: `Modified-Potts-Model-JSTAT.tex:867` (discussion of Figure 9 in Section 4.4).
- **Note**: Line 867 asserts unconditionally: *"Additionally, as $q$ decreases, the value
  of the peak increases."* Because the specific heat capacity is
  $$C(T, h, J, q) = \frac{(J/T)^2}{\cosh^2\bigl(J/T + h + \frac{1}{2}\ln(q - 1)\bigr)},$$
  lowering $q$ shifts $J/T + h + \frac{1}{2}\ln(q - 1)$ downward. In the antiferromagnetic regime
  ($J < 0$) with positive external field ($h > 0$), lowering $q$ can move the cancellation point
  $J/T + h + \frac{1}{2}\ln(q - 1) = 0$ toward smaller $T$ or leave the denominator bounded away
  from $1$ less favorably, causing the peak over $T > 0$ to *decrease* as $q$ decreases.
  Specifically, at $h = 4, J = -1$:
  - For $q = 2$, $\frac{1}{2}\ln(q - 1) = 0$ and $C(T, 4, -1, 2) = (1/T)^2 / \cosh^2(-1/T + 4) \le 25$
    for every $T > 0$.
  - For $q = 20$, at $T = 2/11$ we have $C(2/11, 4, -1, 20) > 25$, so the global peak over
    $T \in (0, \infty)$ for $q = 20$ strictly exceeds that for $q = 2$.
- **Formal counterexamples**:
  - `Papers.arxiv_2504_17616.heatCapacityTemp_four_neg_one_two_le`,
    `Papers.arxiv_2504_17616.heatCapacityTemp_four_neg_one_twenty_gt`, and
    `Papers.arxiv_2504_17616.heatCapacity_peak_counterexample`
    (`Papers/arxiv_2504_17616/Asymptotics.lean`): prove the existence of global maxima $C_2, C_{20}$
    of $T \mapsto C(T, 4, -1, q)$ on $(0, \infty)$ for $q = 2$ and $q = 20$ satisfying $C_2 < C_{20}$.
- **Adjusted formulation (ferromagnetic monotone regime)**:
  - `Papers.arxiv_2504_17616.heatCapacityTemp_peak_strictAnti_q` and
    `Papers.arxiv_2504_17616.heatCapacityTemp_strictAnti_q_of_pos_J`
    (`Papers/arxiv_2504_17616/Asymptotics.lean`): prove that whenever $J > 0$ and $2 \le q_1 < q_2$
    (for any external field $h \in \mathbb{R}$), the global specific-heat peak strictly increases as
    $q$ decreases from $q_2$ to $q_1$, and that when $h \ge -\frac{1}{2}\ln(q_1 - 1)$ (in
    particular for any $h \ge 0$), $C(T, h, J, q_2) < C(T, h, J, q_1)$ pointwise for all $T > 0$.

### 3. Minor Notational & Typographical Notes

- **Field normalization in Eq. (2.1) (`Modified-Potts-Model-JSTAT.tex:207-210`) vs.
  Eq. (2.2) (`Modified-Potts-Model-JSTAT.tex:239-241`)**: Eq. (2.1) writes the
  field coupling as $-h \sum \cos(\pi \delta_{\sigma(x),\sigma(y)})$, whereas Eq. (2.2)
  writes $-\frac{h}{\beta} \sum \cos(\pi \delta_{\sigma_i,\sigma_{i+1}})$ so that $\beta E^{(N)}$
  produces $(\beta J + h)\cos(\pi\delta)$ in Eq. (2.5) and Eq. (2.6). Thus $h$
  is a dimensionless field parameter; this exact scaling is recorded by
  `Papers.arxiv_2504_17616.interactionEnergy_eq_hamiltonian`.
- **Minor source typos**: Line 282 writes superscript `(n)` instead of `(N)` in $Z_{\sigma(x)}^{(n)}$;
  line 307 writes `Z_{2)}^{(N)}`; lines 548–549 write $F$ for $f$ in Eq. (4.1); line 686
  omits "second" when summarizing Eq. (4.4); lines 796 and 804 reference
  Eq. (4.3) instead of Eq. (4.5) in the description of Figure 8; and lines 860–861 mention
  `(left)`/`(right)` whereas Figure 9 displays three panels `(a)`, `(b)`, `(c)`.

## Source & Attribution

- **Title**: *One-dimensional $q$-state modified Potts model and its thermodynamic functions*
- **Author(s)**: Hasan Akin
- **Copyright**: Copyright © 2025 Hasan Akin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.17616 (`arXiv:2504.17616v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, partition-function and transfer-matrix
identities, spectral derivations, bulk free-energy limits, exact thermodynamic functions and
derivative relations ($C^\infty$ smoothness across $T > 0, h \in \mathbb{R}$, confirming the absence
of finite-temperature phase transitions noted in Section 5), extrema/peak behavior, and $T \to 0^+$,
$T \to \infty$ asymptotics in `Modified-Potts-Model-JSTAT.tex`
(`arXiv:2504.17616v1`). All declarations live inside `namespace Papers.arxiv_2504_17616`.

## Scope Notes

Mathematica-generated surface and curve plots in Figures 1–9 are represented rigorously through
their underlying analytical claims and parameter-regime theorems (`freeEnergy_q_chain_lt`,
`eventually_entropyTemp_neg_fig4`, `eventually_magnetizationTemp_neg_Icc_of_J_neg`,
`susceptibility_peak_witness_antiferro`, `thermo_witness_pos_J`, `thermo_witness_neg_J`).

## Module Map

- [Papers/arxiv_2504_17616.lean](Papers/arxiv_2504_17616/): Root export barrel for the paper.
- [Papers/arxiv_2504_17616/Model.lean](Papers/arxiv_2504_17616/Model.lean): Nearest-neighbor
  interaction `pairCosDelta`, Hamiltonians `hamiltonian` (Eq. (2.1)) and `interactionEnergy`
  (Eq. (2.2)), Boltzmann weights and partition functions (Eqs. (2.3)–(2.5)), symmetric transfer
  matrix `transferMatrix` (Eq. (2.6)), finite-$N$ trace identity
  `periodicPartitionFn_eq_trace_pow`, bridges to `MeasureTheory.gibbsPartition` and
  `Matrix.ruelleMatrix`/`Matrix.ruellePartitionFunction`, and finite-$N$ Eq. (2.5) discrepancy
  `periodicPartitionFn_one_ne_openPartitionFn`.
- [Papers/arxiv_2504_17616/SpectrumAndFreeEnergy.lean](Papers/arxiv_2504_17616/SpectrumAndFreeEnergy.lean):
  Eigenvalues `subEigenvalue` and `largestEigenvalue` (Eq. (3.4)), orthogonal-projection
  decomposition `pow_transferMatrix_eq`, characteristic polynomial `charpoly_transferMatrix` and
  Hermitian spectrum `map_eigenvalues_transferMatrix`, trace power expansion
  `periodicPartitionFn_eq_eigenvalue_sum` (Eq. (3.2)), spectral-gap dominance (Eq. (3.3)), bulk
  free energy `freeEnergy` (Eqs. (3.1), (3.5)) with `MeasureTheory.helmholtzFreeEnergy` and
  `Matrix.spectralPressure` bridges, open-chain limit repair `tendsto_freeEnergy_openPartitionFn`,
  and strict $q$-monotonicity (`strictAnti_freeEnergy_nat`, `freeEnergy_q_chain_lt`).
- [Papers/arxiv_2504_17616/Thermodynamics.lean](Papers/arxiv_2504_17616/Thermodynamics.lean):
  Temperature-parametrized free energy `freeEnergyTemp`, entropy (Eqs. (4.1), (4.2)),
  magnetization (Eq. (4.3)), susceptibility (Section 4.3, Eq. (4.4)), specific heat capacity
  (Eq. (4.5)), exact partial-derivative and second-derivative identities (`HasDerivAt`, `deriv`,
  `iteratedDeriv 2`), $C^\infty$ smoothness (`ContDiff ℝ ⊤`, `ContDiffAt ℝ ⊤`),
  positivity/nonnegativity, and concrete parameter witnesses.
- [Papers/arxiv_2504_17616/CriticalFieldAndPeaks.lean](Papers/arxiv_2504_17616/CriticalFieldAndPeaks.lean):
  Critical external magnetic field `criticalField` (Section 4.2, line 660), closed-form
  `largestEigenvalue_eq_mul_cosh`, global free-energy maximum `isGreatest_freeEnergy_h`, strict
  monotonicity and sign change of magnetization across `criticalField`, and susceptibility
  positivity, global peak value `1 / β = T` (`isGreatest_susceptibility_h`,
  `isGreatest_susceptibilityTemp_h`), and antiferromagnetic peak shift
  (`susceptibility_peak_witness_antiferro`).
- [Papers/arxiv_2504_17616/Asymptotics.lean](Papers/arxiv_2504_17616/Asymptotics.lean):
  $T \to +\infty$ and $T \to 0^+$ asymptotic limits for `freeEnergyTemp`, `entropyTemp`,
  `magnetizationTemp`, `susceptibilityTemp`, and `heatCapacityTemp`; low-temperature negative
  entropy (`eventually_entropyTemp_neg_fig4`) and negative magnetization
  (`eventually_magnetizationTemp_neg_Icc_of_J_neg`); heat-capacity $\cosh^{-2}$ identity
  (`heatCapacityTemp_eq_div_cosh_sq`) and peak attainment (`exists_isGreatest_heatCapacityTemp`);
  and the Section 4.4 heat-capacity peak counterexample (`heatCapacity_peak_counterexample`) and
  ferromagnetic repair (`heatCapacityTemp_peak_strictAnti_q`).
- `## Formalization Notes`: Detailed analysis of the two statement discrepancies and minor
  source notation notes.
