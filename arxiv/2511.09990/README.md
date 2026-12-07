# Formalization of `arXiv:2511.09990v1` (`Papers.arxiv_2511_09990`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Improved coherence time of a non-Hermitian qubit in a $\mathcal{PT}$-symmetric Environment*
- **Author(s)**: Duttatreya, Ipsika Mohanty, Sanjib Dey
- **Copyright**: Copyright © 2025 Duttatreya, Ipsika Mohanty, Sanjib Dey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.09990 (`arXiv:2511.09990v1`); DOI: https://doi.org/10.1016/j.aop.2025.170298; Annals of Physics 484, 170298 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This package formalizes all mathematical definitions, derivations, and analytical claims of
Duttatreya, Ipsika Mohanty, and Sanjib Dey, *Improved coherence time of a non-Hermitian qubit in a
$\mathcal{PT}$-symmetric Environment*, `arXiv:2511.09990v1` (`NH_open.tex`,
Sections 2–5, Equations (1)–(22), Figures 1–5), under `namespace Papers.arxiv_2511_09990`.

Six localized typographical and analytical discrepancies in `NH_open.tex` (Eq. (5) missing `+`,
Eq. (6) exceptional-point domain $|\alpha_S| < 1$, Eq. (12) sign in the Heisenberg-picture
interaction Hamiltonian, Eq. (13) omitted $-i$ and factor $2$ in the Magnus commutator,
Eqs. (17)–(19) pointer basis and prefactor, and Section 5 `NH_open.tex:239` / Fig. 1c large-time
behavior at $\theta = 0, \pi$) are verified by explicit standard-Lean-axioms counterexamples and
paired with repaired statements and complete downstream derivations; see `## Formalization Notes`
below.

## Module Architecture

| Module | Source Section | Mathematical Content |
| :--- | :--- | :--- |
| [`DephasingKraus.lean`](Papers/arxiv_2511_09990/DephasingKraus.lean) | Sec. 2 (Eqs. (1)–(4)) | Environment partial trace (`partialTraceEnv`), unitary Kraus representation (`krausFromUnitary`, `krausChannelFromUnitary`), photon–dust phase damping channel (`phaseDampingChannel`), and continuous-time limit (`tendsto_iterPhaseDampingChannel`, `exists_iterPhaseDampingChannel_tendsto`) on `CStarMatrix` and `QuantumChannel`. |
| [`QubitSimilarity.lean`](Papers/arxiv_2511_09990/QubitSimilarity.lean) | Sec. 3 (Eqs. (5)–(6)) | Pseudo-Hermitian metric theory (`pseudoHermitian_metric_posDef`, `eigenvalue_im_eq_zero_of_isHermitian_similarity`), qubit Hamiltonian `qubitNH` ($\sigma_x + i \alpha_S \sigma_z$), eigenvalue spectrum (`qubitNH_real_spectrum_iff`), Dyson similarity `etaSystem` ($e^{\vartheta\sigma_y}$) on $|\alpha_S| < 1$ (`etaSystem_conj_qubitNH`, `etaSystem_metric`), and Eq. (5)–(6) literal-formula disproofs (`exists_qubitNHGenLiteral_ne`, `not_exists_isHermitian_similarity_exceptional`). |
| [`BosonicBathModel.lean`](Papers/arxiv_2511_09990/BosonicBathModel.lean) | Secs. 2–3 (Eqs. (7)–(10), Sec. 5 $\zeta = 1 + 4\tau^2$) | Multi-mode bosonic ladder and quadrature algebra in `WeylAlgebra ℂ (Fin M)`, polynomial Weyl representation (`weylPolyRep`), standard spin-boson Hamiltonian (`stdSpinBosonTotal`), bosonic bath Dyson map `bathDysonEquiv` with exact order-2 finite BCH match (`bch_bathSimilarityGenerator_bathNonHermitianHam`, `bathDysonEquiv_bathNonHermitianHam`), `bathNonHermitianHam_quad_tau`, and composite similarity `compositeDysonEquiv_totalHamNH`. |
| [`HeisenbergMagnus.lean`](Papers/arxiv_2511_09990/HeisenbergMagnus.lean) | Sec. 4 (Eqs. (11)–(15)) | Heisenberg-picture mode evolution (`modeFreq` $\Gamma_i = \sqrt{\zeta\delta}\omega_i$, `heisenbergModeCoeff`, `interactionHamHeisenberg`), Magnus commutator (`commutator_interactionHamHeisenberg`), displacement trajectory $\mu_i(t)$ (`displacementCoeff`, `displacementCoeff_eq_integral`, `norm_sq_displacementCoeff`), and Eq. (12)–(13) literal-formula disproofs (`interactionHamLiteralEq12_ne_interactionHamHeisenberg`, `commutatorLiteralEq13_ne_actual`). |
| [`WignerThermal.lean`](Papers/arxiv_2511_09990/WignerThermal.lean) | Sec. 4 (Eq. (18)) | Single-mode Fock number states `fockKet`, Laguerre diagonal Weyl matrix elements (`inner_fockKet_weylOp_fockKet`), negative binomial series (`hasSum_choose_pow`), single- and multi-mode thermal Wigner characteristic expectation (`thermalExpectation_weylOp`, `multiModeThermalWigner_eq_exp`) on `SymmetricFock.SymFock`. |
| [`ThermalPartialTrace.lean`](Papers/arxiv_2511_09990/ThermalPartialTrace.lean) | Sec. 4 (Eqs. (14)–(16)) | Spectral projectors `sigmaXProjPlus`/`sigmaXProjMinus`, composite unitary Weyl propagator `compositePropagatorOp` on `HilbertTensorProduct ℂ (EuclideanSpace ℂ (Fin 2)) (SymFock (EuclideanSpace ℂ (Fin M)))` (`compositePropagatorOp_unitary`, `hasDerivAt_compositePropagatorOp`), and genuine bath partial trace `reducedQubitState` via `ContinuousLinearMap.partialTraceSnd` (`reducedQubitState_eq_sigmaX_decomp`). |
| [`ThermalDephasing.lean`](Papers/arxiv_2511_09990/ThermalDephasing.lean) | Secs. 4–5 (Eqs. (16)–(22)) | Preservation of `IsDensityMatrix` (`isDensityMatrix_reducedQubitState`), $\sigma_x$-eigenbasis pure dephasing (`plusKet_reducedQubitState_plusKet`, `plusKet_reducedQubitState_minusKet`), Eq. (17)–(19) literal-formula disproofs (`exists_reducedQubitState_zero_zero_ne`, `exists_reducedQubitState_zero_one_ne_literalEq17`, `discreteDecoherenceFactorLiteralEq19_ne_actual`), and discrete-to-continuum Ohmic limit (`discreteDecoherenceFactor_ohmic_eq_riemannSum`, `exists_discreteDecoherenceFactor_close_to_continuum`). |
| [`ContinuumDecoherence.lean`](Papers/arxiv_2511_09990/ContinuumDecoherence.lean) | Sec. 5 (Eqs. (21)–(22), Figs. 1–5) | Ohmic spectral density (`ohmicSpectralDensity`), continuum decoherence factor $\Lambda(t)$ (`decoherenceFactor`), coherence decay (`coherenceDecay`), Hermitian limit $\lambda(t)$ (`decoherenceFactor_hermitian_limit`), exceptional-point unit coherence (`coherenceDecay_exceptional`), $|\alpha_S|$-monotonicity (`coherenceDecay_strictMono_abs_alphaS`), $\tau=0$ $\theta$-isotropy (`decoherenceFactor_eq_of_zeta_eq_delta`), strict $\theta=\pi/2$ optimality over $\theta=0,\pi$ (`decoherenceFactor_pi_div_two_lt_zero`, `decoherenceFactor_pi_div_two_lt_pi`), $O(\zeta^{-1/3})$ large-$\zeta$ decay (`decoherenceFactor_pi_div_two_le_rpow`, `tendsto_coherenceDecay_quad_tau_atTop`, `tendsto_coherenceDecay_pow_tau_atTop`), lower bound away from $1$ at $\theta=0,\pi$ (`not_tendsto_coherenceDecay_zero_atTop_one`), and joint asymptotic advantage (`eventually_coherenceDecay_joint_advantage`). |
| [`ContinuumAsymptotics.lean`](Papers/arxiv_2511_09990/ContinuumAsymptotics.lean) | Sec. 5 (`NH_open.tex:239, 259`, Figs. 1c & 5) | General non-orthogonal angle inferiority for every $\theta$ with $\cos\theta \ne 0$ (`exists_lower_bound_decoherenceFactor_of_cos_ne_zero`, `eventually_coherenceDecay_lt_pi_div_two_of_cos_ne_zero`, `fig5_angles_asymptotic_inferiority_witness`) and positive-temperature large-$t$ linear thermal rate at $\theta = 0, \pi$ (`tendsto_decoherenceFactor_zero_div_time_atTop`, `eventually_coherenceDecay_bothNH_lt_systemNH_pi_atTop_time`, `fig1c_large_time_coherenceDecay_crossing`). |

## Formalization Notes

During formalization of `arXiv:2511.09990v1` (`NH_open.tex`),
six localized typographical and analytical discrepancies were noted. Each item below is verified by
a standard-Lean-axioms counterexample theorem in `namespace Papers.arxiv_2511_09990` and paired
with its repaired expression and complete downstream proofs (the continuum decoherence formula
Eq. (21) and its $\theta = \pi/2$ / exceptional-point enhancement results in Section 5 remain
valid).

### 1. Missing `+` operator in Eq. (5) (`NH_open.tex:124`, `arXiv:2511.09990v1`)

- **Source text**:
  $$\mathcal{H}_S^{\text{NH}} = \alpha \sigma_+ \sigma_- + \gamma \sigma_+ + \alpha^{*} \sigma_- \sigma_+ \gamma^{*} \sigma_-.$$
- **Note**: A typographical omission drops the `+` before $\gamma^* \sigma_-$, turning the last
  two terms into the product $\alpha^* \sigma_- \sigma_+ \gamma^* \sigma_-$. Under $\alpha = i \alpha_S$
  and $\gamma = 1$, the literal right-hand side differs from $\sigma_x + i \alpha_S \sigma_z$.
- **Lean declarations** ([`QubitSimilarity.lean`](Papers/arxiv_2511_09990/QubitSimilarity.lean)):
  - Literal formula: `Papers.arxiv_2511_09990.qubitNHGenLiteral`
  - Repaired formula: `Papers.arxiv_2511_09990.qubitNHGen`, `Papers.arxiv_2511_09990.qubitNH`
  - Disproof theorems: `Papers.arxiv_2511_09990.qubitNHGenLiteral_ne_qubitNH`,
    `Papers.arxiv_2511_09990.exists_qubitNHGenLiteral_ne`
  - Repaired reduction: `Papers.arxiv_2511_09990.qubitNHGen_eq_qubitNH`

### 2. Dyson similarity domain at exceptional points $|\alpha_S| = 1$ in Eq. (6) (`NH_open.tex:126–129`, `arXiv:2511.09990v1`)

- **Source text**: States that $\mathcal{H}_S^{\text{NH}} = \sigma_x + i \alpha_S \sigma_z$ has real
  eigenvalues for $|\alpha_S| \le 1$ and introduces $\eta_S = e^{\vartheta \sigma_y}$ with
  $\vartheta = \frac{1}{2}\tanh^{-1}(\alpha_S)$ yielding
  $\mathcal{H}_S = \eta_S \mathcal{H}_S^{\text{NH}} \eta_S^{-1} = E_1 \sigma_x$ without excluding
  the boundary $|\alpha_S| = 1$.
- **Note**: At the exceptional points $\alpha_S = \pm 1$, $\mathcal{H}_S^{\text{NH}}$ is nonzero
  yet nilpotent ($(\sigma_x \pm i \sigma_z)^2 = 0$), whereas $E_1 \sigma_x = 0$, so no invertible
  matrix $S \in GL_2(\mathbb{C})$ conjugates $\mathcal{H}_S^{\text{NH}}$ to $E_1 \sigma_x$ or to
  any Hermitian matrix. The Dyson similarity holds on the strict unbroken regime $|\alpha_S| < 1$.
- **Lean declarations** ([`QubitSimilarity.lean`](Papers/arxiv_2511_09990/QubitSimilarity.lean)):
  - Disproof theorems: `Papers.arxiv_2511_09990.not_exists_conj_qubitNH_exceptional`,
    `Papers.arxiv_2511_09990.not_exists_isHermitian_similarity_exceptional`
  - Repaired similarity & metric theorems on $|\alpha_S| < 1$:
    `Papers.arxiv_2511_09990.etaSystem_conj_qubitNH`,
    `Papers.arxiv_2511_09990.etaSystem_metric`

### 3. Sign discrepancy in the Heisenberg-picture interaction Hamiltonian Eq. (12) (`NH_open.tex:161–163`, `arXiv:2511.09990v1`)

- **Source text**:
  $$\mathcal{H}_{\text{int}}(t) = E_1 \sigma_x \otimes \sum_i \left[(c_i a_i^\dagger + c_i^* a_i)\cos(\Gamma_i t) + \left\{(\zeta+\delta)(c_i a_i^\dagger - c_i^* a_i) + (\zeta-\delta)(c_i a_i - c_i^* a_i^\dagger)\right\} \frac{i\omega_i}{2\Gamma_i}\sin(\Gamma_i t)\right].$$
- **Note**: Under the Eq. (11) interaction-picture evolution
  $\mathcal{H}_{\text{int}}(t) = e^{-i(\mathcal{H}_S + \mathcal{H}_E)t}\mathcal{H}_{\text{int}}e^{i(\mathcal{H}_S + \mathcal{H}_E)t}$
  (satisfying $\dot{\mathcal{H}}_{\text{int}}(t) = -i[\mathcal{H}_S + \mathcal{H}_E, \mathcal{H}_{\text{int}}(t)]$),
  the $\sin(\Gamma_i t)$ term carries overall factor $-\frac{i \omega_i}{2\Gamma_i}$ (rather than
  $+\frac{i \omega_i}{2\Gamma_i}$); under the opposite $+i[\mathcal{H}_S + \mathcal{H}_E, \cdot]$
  convention, the $(\zeta - \delta)$ pair term has the opposite sign. Downstream Eq. (15)
  (`NH_open.tex:176`) for $\mu_i(t)$ integrates the repaired $-i[\mathcal{H}_0, \cdot]$ generator.
- **Lean declarations** ([`HeisenbergMagnus.lean`](Papers/arxiv_2511_09990/HeisenbergMagnus.lean)):
  - Literal formula: `Papers.arxiv_2511_09990.interactionHamLiteralEq12`
  - Repaired operators & ODE verification: `Papers.arxiv_2511_09990.interactionHamHeisenberg`,
    `Papers.arxiv_2511_09990.interactionHamHeisenbergPlus`,
    `Papers.arxiv_2511_09990.heisenbergModeCoeff_deriv_eq_neg_I_ad`,
    `Papers.arxiv_2511_09990.heisenbergModeCoeff_plus_deriv_eq_pos_I_ad`
  - Disproof theorems:
    `Papers.arxiv_2511_09990.interactionHamLiteralEq12_ne_interactionHamHeisenberg`,
    `Papers.arxiv_2511_09990.exists_interactionHamLiteralEq12_ne`,
    `Papers.arxiv_2511_09990.interactionHamLiteralEq12_ne_interactionHamHeisenbergPlus`,
    `Papers.arxiv_2511_09990.exists_interactionHamLiteralEq12_ne_plus`

### 4. Omitted $-i$ and factor of $2$ in the Magnus commutator Eq. (13) (`NH_open.tex:167–168`, `arXiv:2511.09990v1`)

- **Source text**:
  $$[\mathcal{H}_{\text{int}}(t), \mathcal{H}_{\text{int}}(t')] = \sigma_x^2 E_1^2 \otimes \sum_i \frac{\omega_i}{2\Gamma_i}\sin\{\Gamma_i(t' - t)\} \left[(\zeta+\delta)|c_i|^2 - (\delta-\zeta)(c_i^2 + c_i^{*2})\right].$$
- **Note**: Evaluating $[\mathcal{H}_{\text{int}}(t), \mathcal{H}_{\text{int}}(t')]$ from the exact
  Heisenberg mode evolution gives an overall factor of $-i$ (skew-Hermitian commutator of Hermitian
  operators) and coefficient $2(\zeta+\delta)|c_i|^2$ instead of $(\zeta+\delta)|c_i|^2$,
  yielding the positive-semidefinite quadratic form
  $2(\zeta+\delta)|c_i|^2 - (\delta-\zeta)(c_i^2 + c_i^{*2}) = 4(\zeta\,\mathrm{Re}[c_i]^2 + \delta\,\mathrm{Im}[c_i]^2)$.
- **Lean declarations** ([`HeisenbergMagnus.lean`](Papers/arxiv_2511_09990/HeisenbergMagnus.lean)):
  - Literal formula: `Papers.arxiv_2511_09990.commutatorLiteralEq13`
  - Repaired identities: `Papers.arxiv_2511_09990.commutator_interactionHamHeisenberg`,
    `Papers.arxiv_2511_09990.commutator_interactionHamHeisenberg_eq`
  - Disproof theorems: `Papers.arxiv_2511_09990.commutatorLiteralEq13_ne_actual`,
    `Papers.arxiv_2511_09990.exists_commutatorLiteralEq13_ne`

### 5. Pointer basis and discrete decoherence prefactor in Eqs. (17)–(19) (`NH_open.tex:185, 192, 193–198`, `arXiv:2511.09990v1`)

- **Source text**: Eq. (17) (`NH_open.tex:185`) writes
  $\rho_S^{01}(t) = \rho_S^{01}(0)\prod_i \langle \mathfrak{D}(\mu_i(t)) \rangle$, line 192 states
  that computational-basis populations are constant ($\rho_S^{ii}(t) = \rho_S^{ii}(0)$) with
  exponent $\sum_i \frac{|\mu_i(t)|^2}{2}\coth(\omega_i/(2KT))$, and Eq. (19)
  (`NH_open.tex:193–198`) writes overall factor $|c_i|^2 E_1^2 / \Gamma_i^4$ outside the bracket
  (while omitting $|c_i|^2$ on the $\Gamma_i^2 \sin^2(\Gamma_i t)$ term and the factor of $2$).
- **Note**: Because $\mathcal{H}_S = E_1 \sigma_x$ and $\mathcal{H}_{\text{int}} \propto \sigma_x$
  commute with $\sigma_x = |+\rangle\langle +| - |-\rangle\langle -|$ rather than $\sigma_z$,
  populations are preserved in the $\sigma_x$ eigenbasis $\{|+\rangle, |-\rangle\}$ (while
  computational-basis diagonal entries $\rho_S^{00}(t)$ vary in time), and the off-diagonal
  coherence $\langle + | \rho_S(t) | - \rangle$ acquires $\mathfrak{D}(2\mu_i(t))$, giving
  thermal expectation $\exp\bigl(-2\sum_i |\mu_i(t)|^2 \coth(\beta\omega_i/2)\bigr)$. Expanding
  $2\sum_i |\mu_i(t)|^2 \coth(\beta\omega_i/2)$ yields prefactor $2 E_1^2 / \Gamma_i^4$ and
  $\Gamma_i^2 |c_i|^2 \sin^2(\Gamma_i t)$, which matches continuum Eq. (21) (`NH_open.tex:222`) and
  the Hermitian limit Eq. (22) (`NH_open.tex:229`).
- **Lean declarations** ([`ThermalDephasing.lean`](Papers/arxiv_2511_09990/ThermalDephasing.lean)):
  - Disproof theorems: `Papers.arxiv_2511_09990.exists_reducedQubitState_zero_zero_ne`,
    `Papers.arxiv_2511_09990.exists_reducedQubitState_zero_one_ne_literalEq17`,
    `Papers.arxiv_2511_09990.discreteDecoherenceFactorLiteralEq19_ne_actual`
  - Repaired pure-dephasing & continuum-limit theorems:
    `Papers.arxiv_2511_09990.plusKet_reducedQubitState_plusKet`,
    `Papers.arxiv_2511_09990.minusKet_reducedQubitState_minusKet`,
    `Papers.arxiv_2511_09990.plusKet_reducedQubitState_minusKet`,
    `Papers.arxiv_2511_09990.discreteDecoherenceFactor_eq_sum_norm_sq`,
    `Papers.arxiv_2511_09990.discreteDecoherenceFactor_ohmic_eq_riemannSum`,
    `Papers.arxiv_2511_09990.exists_discreteDecoherenceFactor_close_to_continuum`

### 6. Large-time positive-temperature crossing at $\theta = 0, \pi$ (`NH_open.tex:239`, Fig. 1c, `arXiv:2511.09990v1`)

- **Source text**: Section 5 (`NH_open.tex:239`, discussing Fig. 1) asserts that "irrespective of
  the value of $\theta$, one obtains the best decoherence profile for the case when both the system
  and environment are non-Hermitian ... if we wait for a longer time for the evolution to be
  saturated, the coherence is maximally retained in the case when both the system and the
  environment are non-Hermitian."
- **Note**: For the continuum decoherence factor Eq. (21) (`NH_open.tex:221–226`) at positive
  temperature ($K, T > 0$), $\delta = 1$, and $\theta \in \{0, \pi\}$, dominated convergence gives
  the exact linear large-time rate
  $$\lim_{t \to \infty} \frac{\Lambda(t)}{t} = 4 K T E_1^2 \mathcal{A}\left(\sqrt{\zeta} + \zeta^{-1/2}\right)\int_0^\infty \frac{\sin^2 u}{u^2}\,du.$$
  Since $\sqrt{\zeta} + \zeta^{-1/2} > 2$ for every $\zeta > 1$, the both-non-Hermitian
  configuration ($\zeta > 1$, e.g. $\zeta = 1 + 4\tau^2 = 17$ at $\tau = 2$ in Fig. 1c) has a
  strictly larger asymptotic decoherence rate — and thus strictly smaller coherence $e^{-\Lambda(t)}$
  for all sufficiently large $t$ — than the system-only non-Hermitian configuration ($\zeta = 1$).
  By contrast, at $\theta = \pi/2$ the joint non-Hermitian advantage holds rigorously for large
  $\zeta$ (`eventually_coherenceDecay_joint_advantage`).
- **Lean declarations** ([`ContinuumAsymptotics.lean`](Papers/arxiv_2511_09990/ContinuumAsymptotics.lean)):
  - Asymptotic rate theorems:
    `Papers.arxiv_2511_09990.tendsto_decoherenceFactor_zero_div_time_atTop`,
    `Papers.arxiv_2511_09990.tendsto_decoherenceFactor_pi_div_time_atTop`
  - Large-time crossing & Fig. 1c witness:
    `Papers.arxiv_2511_09990.eventually_decoherenceFactor_systemNH_lt_bothNH_zero_atTop_time`,
    `Papers.arxiv_2511_09990.eventually_coherenceDecay_bothNH_lt_systemNH_pi_atTop_time`,
    `Papers.arxiv_2511_09990.fig1c_large_time_coherenceDecay_crossing`

## Barrel Export & Verification

- Entrypoint: [`Papers/arxiv_2511_09990.lean`](Papers/arxiv_2511_09990/)
- Build command: `lake build`
- Section 6 (`FinalImage41.png`): describes a qualitative experimental
  proposal (an NV center in diamond embedded inside an optomechanical cavity with two MEMS
  oscillators) with no formal mathematical claims.
