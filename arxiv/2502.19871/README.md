# Postponing the Choice: Advantage of Deferred Measurements in Quantum Information Processing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of C. Carmeli, T. Heinosaari, and A. Toigo, *Postponing the Choice: Advantage of deferred measurements in quantum information processing* (`arXiv:2502.19871v1`, DOI `10.1088/1367-2630/adf87c`, *New J. Phys.* (2025) 27, 094501).

## Formalization Notes

This document records discrepancies encountered in `CHT_postponing_choice.tex` (`arXiv:2502.19871v1`: C. Carmeli, T. Heinosaari, A. Toigo, *Postponing the choice: advantage of deferred measurements in quantum information processing*, DOI: `10.1088/1367-2630/adf87c`) during Lean 4 formalization, together with machine-checked counterexamples and adjusted formulations in `Papers.arxiv_2502_19871`.

---

### 1. Section 3.2, line 894 (`CHT_postponing_choice.tex`): Boundary Parameterization of the Lüders Instrument Channel

- **Source statement (`CHT_postponing_choice.tex`, lines 894–897)**:
  > *"Remarkably, if $(s,t)$ attains the equality in \eqref{eq:QI_comp}, the Lüders instrument \eqref{eq:Luders} is a joint instrument for the meter $\mathsf{Q}_s$ and the channel $I'_t$ given by $I'_t(\rho) = t\rho + (1-t) \sum_x \mathrm{tr}[\rho \mathsf{Q}(x)] \mathsf{Q}(x)$."*
  Here \eqref{eq:QI_comp} is the meter–channel compatibility boundary $s + t - 1 = \frac{2}{d}\sqrt{(1-s)(1-t)}$ ($k = 2$).

- **Note**:
  Evaluating $\sum_x \mathcal{J}_L^{(s)}(x, \rho) = \sum_x \mathsf{Q}_s(x)^{1/2} \rho \mathsf{Q}_s(x)^{1/2}$ with $\mathsf{Q}_s(x)^{1/2} = a_1(s)\mathsf{Q}(x) + \frac{b(s)}{\sqrt{d}}\mathbb{I}$ yields
  $$
  \sum_x \mathcal{J}_L^{(s)}(x, \rho) = I'_{1 - a_1(s)^2}(\rho),
  $$
  where $a_1(s) = \frac{1}{\sqrt{d}}(\sqrt{s(d-1)+1} - \sqrt{1-s})$ has $k = 1$, rather than $a_2(s)$ ($k = 2$). Since $I'_t = I'_{t'}$ for a sharp meter in dimension $d \ge 2$ implies $t = t'$, the Lüders instrument $\mathcal{J}_L^{(s)}$ is a joint instrument for $(\mathsf{Q}_s, I'_t)$ if and only if $1 - a_1(s)^2 = t$, i.e., if and only if $(s, t) \in [0, 1]^2$ attains equality in the meter–meter compatibility boundary \eqref{eq:QP_comp}:
  $$
  s + t - 1 = \frac{2}{\sqrt{d}}\sqrt{(1-s)(1-t)}.
  $$
  Notice that for every $(s, t)$ on the \eqref{eq:QI_comp} boundary with $s < 1$ and $t < 1$, one has $\frac{2}{d}\sqrt{(1-s)(1-t)} < \frac{2}{\sqrt{d}}\sqrt{(1-s)(1-t)}$.

- **Counterexample and Repair (`Papers/arxiv_2502_19871/JointMetersAndLuders.lean`)**:
  - **Counterexample**: [`Papers.arxiv_2502_19871.not_isJointInstrument_sharpLudersInstrument_of_qi_eq`](Papers/arxiv_2502_19871/JointMetersAndLuders.lean#L915) proves on `ZMod 2` (`d = 2`) with the standard computational basis `Matrix.stdProj 2` and `s = t = 2 / 3` that `2/3 + 2/3 - 1 = (2 / 2) * √((1 - 2/3)(1 - 2/3))` holds (saturating \eqref{eq:QI_comp}), yet `sharpLudersInstrument (Matrix.stdProj 2) (2 / 3)` is **not** a joint instrument for `(uniformNoisyMeter (stdProj 2) (2 / 3), biasedDepolarizingChannel (stdProj 2) (2 / 3))`.
  - **Formalization**: [`Papers.arxiv_2502_19871.sum_sharpLudersInstrument`](Papers/arxiv_2502_19871/JointMetersAndLuders.lean#L843) proves `∑ x, sharpLudersInstrument Q s x = biasedDepolarizingChannel Q (1 - paramA 1 d s ^ 2)` for all `2 ≤ d` and `s ∈ [m₁ d, 1]`, and [`Papers.arxiv_2502_19871.isJointInstrument_sharpLudersInstrument_of_qp_eq`](Papers/arxiv_2502_19871/JointMetersAndLuders.lean#L896) proves that `sharpLudersInstrument Q s` is a joint instrument for `(uniformNoisyMeter Q s, biasedDepolarizingChannel Q t)` whenever `(s, t) ∈ [0, 1]^2` saturates \eqref{eq:QP_comp}.

---

### 2. Section 4.2, lines 1306–1310 (`CHT_postponing_choice.tex`): Normalization of the Conditional Corner Postprocessing Map $\Pi(\cdot \mid x)$

- **Source statement (`CHT_postponing_choice.tex`, lines 1306–1310)**:
  For $d \ge 3$, the paper defines the conditional postprocessing map $\Pi(\cdot \mid x) : \mathcal{L}(\mathbb{C}^d) \to \mathcal{L}(\mathbb{C}^d)$ by
  $$
  \Pi(\rho \mid x) = \frac{1}{d-2}\sum_z (1-\delta_{x,z}) \left(\frac{1}{d-1}\mathbb{I} - \mathsf{Q}(z)\right)\rho\left(\frac{1}{d-1}\mathbb{I} - \mathsf{Q}(z)\right),
  $$
  and claims that $\mathcal{J}_{L,\Phi}^{(m_1)\,\dagger}(x, \mathsf{P}(y)) = \mathsf{G}_\Lcorner(x, y)$.

- **Note**:
  Let $K_z \coloneqq \frac{1}{d-1}\mathbb{I} - \mathsf{Q}(z)$. Since $K_z^* = K_z$ and $K_z^2 = \frac{1}{(d-1)^2}\mathbb{I} + \frac{d-3}{d-1}\mathsf{Q}(z)$, summing over the $d - 1$ indices $z \ne x$ gives
  $$
  \sum_{z \ne x} K_z^* K_z = \frac{d-1}{(d-1)^2}\mathbb{I} + \frac{d-3}{d-1}(\mathbb{I} - \mathsf{Q}(x)) = \frac{d-2}{d-1}(\mathbb{I} - \mathsf{Q}(x)) + \frac{1}{d-1}\mathsf{Q}(x),
  $$
  so the unadjusted map `paperCornerPostprocess` has trace-adjoint
  $$
  \Pi_{\mathrm{paper}}^\dagger(\mathbb{I} \mid x) = \frac{1}{d-1}(\mathbb{I} - \mathsf{Q}(x)) + \frac{1}{(d-1)(d-2)}\mathsf{Q}(x) \ne \mathbb{I}.
  $$
  In particular, $\Pi_{\mathrm{paper}}(\cdot \mid x)$ is not trace-preserving for any $d \ge 3$ (when $d = 3$, $\Pi_{\mathrm{paper}}(\rho \mid x) = \frac{1}{2}\rho$), so it is not a quantum channel, and composing it with $\mathcal{J}_L^{(m_1)}$ yields $\frac{1}{d-1}\mathsf{G}_\Lcorner(x, y)$ instead of $\mathsf{G}_\Lcorner(x, y)$ because $\mathsf{Q}_{m_1}(x)^{1/2} \mathsf{Q}(x) = \frac{1}{\sqrt{d-1}}(\mathbb{I} - \mathsf{Q}(x))\mathsf{Q}(x) = 0$.

- **Counterexample and Repair (`Papers/arxiv_2502_19871/JointMetersAndLuders.lean`)**:
  - **Counterexample**: [`Papers.arxiv_2502_19871.not_isQuantumChannel_paperCornerPostprocess`](Papers/arxiv_2502_19871/JointMetersAndLuders.lean#L1432) proves on `ZMod 3` (`d = 3`) with MUB sharp meters `Matrix.stdProj 3` and `Matrix.fourierProj 3` that `paperCornerPostprocess (Matrix.stdProj 3) 0` is **not** a quantum channel and its sequential composition with `sharpLudersInstrument (Matrix.stdProj 3) (m₁ 3)` and `Matrix.fourierProj 3` does **not** equal `cornerJointMeter (Matrix.stdProj 3) (Matrix.fourierProj 3)`.
  - **Formalization**: [`Papers.arxiv_2502_19871.cornerPostprocess`](Papers/arxiv_2502_19871/JointMetersAndLuders.lean#L1185) rescales the $z \ne x$ sum by $\frac{d-1}{d-2}$ and adds the completely positive term $\frac{d-3}{d-2}\,\mathsf{Q}(x)\rho\mathsf{Q}(x)$ (which vanishes in the trace inner product with $\mathsf{Q}_{m_1}(x)^{1/2} = \frac{1}{\sqrt{d-1}}(\mathbb{I} - \mathsf{Q}(x))$):
    $$
    \Pi_{\mathrm{repair}}(\rho \mid x) = \frac{d-1}{d-2} \sum_{z \ne x} \left(\frac{1}{d-1}\mathbb{I} - \mathsf{Q}(z)\right)\rho\left(\frac{1}{d-1}\mathbb{I} - \mathsf{Q}(z)\right) + \frac{d-3}{d-2}\mathsf{Q}(x)\rho\mathsf{Q}(x).
    $$
    [`Papers.arxiv_2502_19871.isQuantumChannel_cornerPostprocess`](Papers/arxiv_2502_19871/JointMetersAndLuders.lean#L1278) proves that `cornerPostprocess Q x` is a quantum channel (CPTP) for every $d \ge 3$, [`Papers.arxiv_2502_19871.isQuantumInstrument_cornerLudersInstrument`](Papers/arxiv_2502_19871/JointMetersAndLuders.lean#L1312) proves that `cornerLudersInstrument Q` is a quantum instrument implementing `Q_{m₁ d}`, and [`Papers.arxiv_2502_19871.sequentialMeter_cornerLudersInstrument`](Papers/arxiv_2502_19871/JointMetersAndLuders.lean#L1389) proves that `Matrix.sequentialMeter (cornerLudersInstrument Q) P = cornerJointMeter Q P` for every MUB pair $(Q, P)$ in dimension $d \ge 3$.

## Source & Attribution

- **Title**: *Postponing the choice: advantage of deferred measurements in quantum information processing*
- **Author(s)**: C. Carmeli, T. Heinosaari, A. Toigo
- **Copyright**: Copyright © 2025 C. Carmeli, T. Heinosaari, A. Toigo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.19871 (`arXiv:2502.19871v1`); DOI: https://doi.org/10.1088/1367-2630/adf87c; New J. Phys. (2025) 27, 094501
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, constructions, lemmas, propositions, theorems, and operational results in `CHT_postponing_choice.tex` (`arXiv:2502.19871v1`):

- **Section 2 (`sec:joint`, Figures 1–2)**: Uniformly noisy sharp meters $\mathsf{Q}_s, \mathsf{P}_t$, depolarizing channels $I_r$, compatibility regions $\mathrm{CR}(\mathsf{Q}, \mathsf{P})$ and $\mathrm{CR}(I, I)$, Theorem 1, dimension-squaring correspondence between $\mathrm{CR}(I, I)$ in dimension $d$ and $\mathrm{CR}(\mathsf{Q}, \mathsf{P})$ in dimension $d^2$, boundary ellipse geometry, explicit square root $\mathsf{Q}_s(x)^{1/2}$, optimal approximate joint meter $\mathsf{G}^{(s)}$, optimal asymmetric cloning channel $\Gamma^{(s)}$, and the Keyl–Werner symmetric universal cloner specialization.
- **Section 3 (`sec:sequential`)**:
  - **Section 3.1 (`sec:s1`)**: Sequential meter–channel compatibility region $\mathrm{CR}(\mathsf{Q}, I)$, the chain $\mathrm{CR}(I, I) = \mathrm{CR}(\mathsf{Q}, I) \subset \mathrm{CR}(\mathsf{Q}, \mathsf{P})$, Theorem 2, Result 1, and the cloning-induced extremal joint instrument $\mathcal{J}^{(s)}$.
  - **Section 3.2 (`sec:s2`)**: Mutually unbiased sequential measurement via the Lüders instrument $\mathcal{J}_L^{(s)}$, sequential realization $\mathcal{J}_L^{(s)\,\dagger}(x, \mathsf{P}(y)) = \mathsf{G}^{(s)}(x, y)$, Result 2, and the biased depolarizing channel $I'_t$ (with counterexample and adjusted formulation for line 894; see `## Formalization Notes`).
- **Section 4 (`sec:exceptional`, Figures 3–5, Tables 1–2)**:
  - **Section 4.1 (`sec:ext1`)**: Overnoisy visibility thresholds $m_1 = -1/(d-1)$ and $m_2 = -1/(d^2-1)$, extended compatibility regions $\mathrm{ECR}(\mathsf{Q}, \mathsf{P})$, $\mathrm{ECR}(I, I)$, and $\mathrm{ECR}(\mathsf{Q}, I)$, Theorem 3, Theorem 4, qubit unit-disk and reflection symmetries, higher-dimensional asymmetries, corner points $(m_1, m_1)$, $(m_2, m_2)$, and $(m_1, m_2)$, strict inclusions $\mathrm{ECR}(I, I) \subset \mathrm{ECR}(\mathsf{Q}, I) \subset \mathrm{ECR}(\mathsf{Q}, \mathsf{P})$, and failure of Result 1 for negative noise (`result_3_overnoisy_failure`).
  - **Section 4.2 (`sec:ext2`)**: Dual extremal devices $\tilde{\mathsf{G}}^{(t)}, \tilde{\Gamma}^{(t)}, \tilde{\mathcal{J}}^{(t)}$, negative-branch qubit meter $\mathsf{G}_-^{(s)}$ and instrument $\tilde{\mathcal{J}}_-^{(t)}$, corner devices $\mathsf{G}_\Lcorner, \Gamma_\Lcorner, \mathcal{J}_\Lcorner$, reflection postprocessing, repaired $d \ge 3$ corner postprocessing (`cornerPostprocess`, resolving the normalization bug at lines 1306–1310; see `## Formalization Notes`), and validity of Result 2 for negative noise (`result_4_mub_overnoisy_validity`).
- **Section 5 (`sec:proof`)**: Unitary equivalence of arbitrary sharp meters to `Matrix.stdProj d`, Weyl–Heisenberg symmetrization, operator-valued measure conditions `(★)`, purification/Fourier-slice bounds `sMin d t ≤ s ≤ sMax d t`, explicit boundary vector measures, and Weyl-covariant uniqueness at the upper boundary.
- **Appendix A (`app:noise`) & Appendix B (`app:Gamma_J`)**: Rigidity of rank-one uniform-noise preservers and depolarizing characterizations of universal cloners and sequential instruments, plus the Choi-isometry proof of complete positivity for $\Gamma_\Lcorner$.

Two localized discrepancies in `CHT_postponing_choice.tex` (Section 3.2 line 894 and Section 4.2 lines 1306–1310) were identified, shown not to hold as stated via counterexample, and amended; see [`## Formalization Notes`](#formalization-notes).

## Module Map

### Supporting Reusable `PaperLib` Modules

- `PaperLib/InformationTheory/QuantumChannel/Defs.lean`: Rank-one projections `Matrix.ketBraProj`, POVMs and sharp POVMs (`Matrix.IsPOVM`, `Matrix.IsSharpPOVM`), mutual unbiasedness (`Matrix.AreMutuallyUnbiasedPOVMs`), Hilbert–Schmidt adjoints, Choi–Kraus complete positivity, quantum instruments (`Matrix.IsQuantumInstrument`), depolarizing maps (`Matrix.depolarizingMap`), uniformly noisy meters (`Matrix.uniformNoisyMeter`), measure-and-prepare maps (`Matrix.measureAndPrepareMap`), and visibility threshold theorems.
- `PaperLib/InformationTheory/QuantumChannel/Compatibility.lean`: Joint and compatible meters, channels, and meter–channel pairs (`Matrix.IsJointMeter`, `Matrix.AreCompatibleMeters`, `Matrix.IsJointChannel`, `Matrix.AreCompatibleChannels`, `Matrix.IsJointInstrument`, `Matrix.IsCompatibleMeterChannel`), device reductions (`Matrix.clonerMeter`, `Matrix.sequentialMeter`, `Matrix.clonerInstrument`, `Matrix.postprocessInstrument`, `Matrix.swapChannel`), Lüders instruments (`Matrix.ludersInstrument`), and convexity.
- `PaperLib/InformationTheory/QuantumChannel/ChannelPreserver.lean`: Pointwise scalar rigidity (`LinearMap.eq_const_smul_of_forall_apply_eq_smul`), rank-one uniform-noise preservers (`Matrix.eq_depolarizingMap_of_forall_adjointMap_ketBraProj`), and universal cloner / sequential instrument depolarizing characterizations.
- `PaperLib/InformationTheory/QuantumChannel/WeylCovariant.lean`: Standard and Fourier-conjugate sharp POVMs (`Matrix.stdProj`, `Matrix.fourierProj`), discrete Weyl–Heisenberg operators, Weyl-covariant channels (`Matrix.weylCovariantChannel`), Weyl-covariant instruments (`Matrix.IsWeylCovariantInstrument`), symmetrization (`Matrix.weylSymmetrizeInstrument`), and the vector-measure representation (`Matrix.weylCovariantInstrumentOfMeasure`).

### Paper Modules (`Papers.arxiv_2502_19871`)

- `Papers/arxiv_2502_19871.lean`: Root package export importing all seven paper modules.
- [Papers/arxiv_2502_19871/Definitions.lean](Papers/arxiv_2502_19871/Definitions.lean): Visibility thresholds (`m₁`, `m₂`, `tThresh`), curve parameters (`paramA`, `paramB`, `symmNoiseParam`, `sMin`, `sMax`), ellipse equivalences, `biasedDepolarizingChannel`, bipartite `flipMatrix` / `symmProj` / `antisymmProj` projections, compatibility regions (`compatibilityRegion*`, `extCompatibilityRegion*`), chain inclusions, and `exists_unitary_conj_eq_stdProj`.
- [Papers/arxiv_2502_19871/JointMetersAndLuders.lean](Papers/arxiv_2502_19871/JointMetersAndLuders.lean): Square root `sqrtUniformNoisySharpMeter`, extremal joint meters (`optJointMeter`, `tildeJointMeter`, `minusJointMeter`, `cornerJointMeter`), Lüders and postprocessed sequential instruments (`sharpLudersInstrument`, `reflectionLudersInstrument`, `cornerLudersInstrument`), and the counterexamples/repairs for Notes #1 and #2 (`not_isJointInstrument_sharpLudersInstrument_of_qi_eq`, `isJointInstrument_sharpLudersInstrument_of_qp_eq`, `not_isQuantumChannel_paperCornerPostprocess`, `sequentialMeter_cornerLudersInstrument`).
- [Papers/arxiv_2502_19871/JointCloners.lean](Papers/arxiv_2502_19871/JointCloners.lean): Extremal cloning channels (`optClonerChannel`, `tildeClonerChannel`, `cornerClonerChannel`), Keyl–Werner symmetric specialization, and the Appendix B Choi-isometry complete-positivity proof (`choiMatrix_cornerClonerChannel`, `isJointChannel_cornerClonerChannel`).
- [Papers/arxiv_2502_19871/JointInstruments.lean](Papers/arxiv_2502_19871/JointInstruments.lean): Extremal joint instruments (`optJointInstrument`, `tildeJointInstrument`, `minusJointInstrument`, `cornerJointInstrument`) and their Weyl-covariant vector measures (`optVectorMeasure`, `tildeVectorMeasure`, `minusVectorMeasure`, `cornerVectorMeasure`).
- [Papers/arxiv_2502_19871/MeterChannelBounds.lean](Papers/arxiv_2502_19871/MeterChannelBounds.lean): Weyl symmetrization (`exists_weylCovariant_jointInstrument`), measure equations `(★)` (`SatisfiesMeasureEquations`), Fourier-slice bounds (`sMin_le_and_le_sMax_of_satisfiesMeasureEquations`), Theorems 2 and 4 (`thm_main`, `thm_main_neg`), upper-boundary covariant uniqueness (`unique_weylCovariant_jointInstrument_at_sMax`), and `ECR(Q, I)` corner and symmetry properties.
- [Papers/arxiv_2502_19871/CompatibilityRegions.lean](Papers/arxiv_2502_19871/CompatibilityRegions.lean): Theorems 1 and 3 (`thm_QP_II_a`, `thm_QP_II_b`, `thm_QP_II_neg_a`, `thm_QP_II_neg_b`), strict chain inclusions, `d²` correspondence (`compatibilityRegionChannels_eq_meters_sq`), corner points, symmetries, and Figure 2/4/5 boundary-arc and half-plane geometry.
- [Papers/arxiv_2502_19871/OperationalComparisons.lean](Papers/arxiv_2502_19871/OperationalComparisons.lean): Operational Results 1–4 (`result_1_nonneg`, `result_2_mub_nonneg`, `result_3_overnoisy_failure`, `result_4_mub_overnoisy_validity`) and paper-namespace Appendix A instantiations.
