# Quantum Hypothesis Testing Lemma for Deterministic Identification over Quantum Channels

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Pau Colomer, Christian Deppe, Holger Boche, Andreas Winter
- **Title**: *Quantum Hypothesis Testing Lemma for Deterministic Identification over Quantum Channels*
- **Source**: `arXiv:2504.20991v2` ([https://arxiv.org/abs/2504.20991](https://arxiv.org/abs/2504.20991))
- **Categories**: `cs.IT`, `math.IT`, `quant-ph`
- **Root Module**: `Papers/arxiv_2504_20991.lean` (`namespace Papers.arxiv_2504_20991`)

## Source & Attribution

- **Title**: *Quantum Hypothesis Testing Lemma for Deterministic Identification over Quantum Channels*
- **Author(s)**: Pau Colomer, Christian Deppe, Holger Boche, Andreas Winter
- **Copyright**: Copyright © 2025 Pau Colomer, Christian Deppe, Holger Boche, Andreas Winter. Retained under the Creative Commons Attribution 4.0 International License.
- **Source**: [https://arxiv.org/abs/2504.20991](https://arxiv.org/abs/2504.20991) (formalized version: `arXiv:2504.20991v2`, submitted 2025-07-24)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is provided "as-is" and without warranties of any kind, as set forth in Section 5 of the `CC BY 4.0` license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2504_20991.lean` and `Papers/arxiv_2504_20991/` together with `README.md` constitute an AI-generated Lean 4 formalization adapted from `arXiv:2504.20991v2`, translating the paper's mathematical definitions, lemmas, theorems, corollaries, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, intermediate lemmas, equations, theorems, and corollaries of `arXiv:2504.20991v2` inside `namespace Papers.arxiv_2504_20991`, stated on canonical shared matrix, quantum-entropy, and metric box-dimension carriers and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section I — Introduction & Classical Hypothesis Testing Lemma**:
   - Lemma I.1 (`\label{lemma:HTL}`, `classical_hypothesis_testing_lemma`): classical hypothesis testing lemma for $n$-fold product distributions on a finite alphabet $Y$ using the entropy-typical subset $\mathcal{T}_{x^n}^\delta$.
   - Theorem I.3 (`\label{thm:cq-DI}`, `simultaneous_and_general_di_capacity_bounds`, `IsCQChannel.quarter_lowerMinkowskiDim_le_superlinearSimDICapacity`): for any cq-channel $W$ and single-system POVM $T$ inducing the concatenated classical channel $\widehat{W} = T \circ W$,
     $$\frac{1}{4}\underline{d}_M\!\left(\sqrt{\widehat{\mathcal{X}}}\right) \le \dot{C}_{\mathrm{DI}}^{\mathrm{sim}}(W) \le \dot{C}_{\mathrm{DI}}(W) \le \frac{1}{2}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right), \qquad \frac{1}{4}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right) \le \dot{C}_{\mathrm{DI}}(W).$$
   - Equation (1) (`\label{eq:final_bounds}`, `cq_di_capacity_bounds`):
     $$\frac{1}{4}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right) \le \dot{C}_{\mathrm{DI}}(W) \le \frac{1}{2}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right).$$
2. **Section II — Preliminaries & Minkowski Dimension**:
   - Classical-quantum channels (`IsCQChannel`, `cqChannelExtend`), canonical base-$2$ von Neumann entropy (`Matrix.vonNeumannEntropyTwo`), entropy-typical projector $\Pi_{x^n}^\delta$ (`entropyTypicalProjector`), and truncated output states $\widetilde{W}_{x^n} = \Pi_{x^n}^\delta W_{x^n} \Pi_{x^n}^\delta$ (`truncatedState`).
   - Equations (1)–(3) (`\label{eq:truncated}`, `IsCQChannel.truncatedState_le_cqChannelExtend`, `IsCQChannel.re_trace_mul_entropyTypicalProjector_ge`, `IsCQChannel.smul_entropyTypicalProjector_le_truncatedState`, `IsCQChannel.truncatedState_le_smul_entropyTypicalProjector`): operator inequality $\widetilde{W}_{x^n} \le W_{x^n}$, typical trace concentration $\mathrm{re}\,\mathrm{Tr}(W_{x^n}\Pi_{x^n}^\delta) \ge 1 - \eta(|B|, \delta)$, and eigenvalue sandwich $2^{-S(W_{x^n}) - \delta\sqrt{n}}\Pi_{x^n}^\delta \le \widetilde{W}_{x^n} \le 2^{-S(W_{x^n}) + \delta\sqrt{n}}\Pi_{x^n}^\delta$.
   - General DI codes (`DICode`, `maxDICodeSize`), POVMs and simultaneous DI codes (`QuantumInformation.IsPOVM`, `SimultaneousDICode`, `maxSimDICodeSize`), output state space $\widetilde{\mathcal{X}}$ (`outputStateSet`), and square-root output state space $\sqrt{\widetilde{\mathcal{X}}}$ (`sqrtOutputStateSet`).
   - Lower and upper Minkowski dimensions $\underline{d}_M(F)$ and $\overline{d}_M(F)$ (`lowerMinkowskiDim`, `upperMinkowskiDim`) on `Metric.lowerBoxDim` and `Metric.upperBoxDim`, and equivalence of the covering-number ($\Gamma_\delta$) and packing-number ($\Pi_\delta$) limit formulas (`lowerBoxDim_eq_liminf_covering_and_packing`, `upperBoxDim_eq_limsup_covering_and_packing`).
3. **Section III — Quantum Hypothesis Testing Lemma**:
   - Equations (4)–(5): Helstrom positive spectral projector $S = \{\rho - \sigma > 0\}$ (`helstromProjector`), the canonical trace norm `Matrix.traceNorm` variational identities and bounds (`re_trace_mul_two_smul_sub_one_le_traceNorm`, `one_sub_half_traceNorm_sub_eq_add_re_trace`, `re_trace_mul_one_sub_helstromProjector_le`, `re_trace_mul_helstromProjector_le`), and the operator pinching inequalities $P \le 2 S P S + 2(\mathbf{1} - S) P (\mathbf{1} - S) \le 2 S + 2(\mathbf{1} - S) P (\mathbf{1} - S)$ (`pinching_posSemidef_le`, `pinching_effect_le`).
   - Lemma III.1 (`\label{lemma:qHTL}`, `quantum_hypothesis_testing_lemma`): for $0 < \delta \le \sqrt{n}\log_2|B|$ and $x^n, {x'}^n \in X^n$ with $1 - \frac{1}{2}\|W_{x^n} - W_{{x'}^n}\|_1 \le \epsilon$, the entropy-typical projector $\Pi_{x^n}^\delta$ satisfies
     $$\mathrm{re}\,\mathrm{Tr}\!\left(W_{{x'}^n}\Pi_{x^n}^\delta\right) \le \eta(|B|, \delta) + 2\epsilon\left(1 + 2^{2\delta\sqrt{n}} 2^{S(W_{x^n}) - S(W_{{x'}^n})}\right).$$
4. **Section IV — Code Construction and Capacity Bounds**:
   - Theorem IV.1 (`\label{thm:qDI_construction}`, `exists_diCode_of_output_packing`): given $N$ codewords $u_j \in X^n$ whose output states satisfy $1 - \frac{1}{2}\|W_{u_j}^n - W_{u_k}^n\|_1 \le 2^{-3\delta\sqrt{n}}$ for all $j \ne k$, pigeonholing into $\lceil n \log_2 |B| \rceil$ entropy buckets yields a subset $\mathcal{C} \subseteq [N]$ of cardinality $|\mathcal{C}| \ge N / \lceil n \log_2 |B| \rceil$ such that $\{(u_j, \Pi_{u_j}^\delta) : j \in \mathcal{C}\}$ forms an $(n, |\mathcal{C}|, \lambda_1, \lambda_2)$-DI code with $\lambda_1 = \eta(|B|, \delta)$ and $\lambda_2 = \eta(|B|, \delta) + 6\cdot 2^{-\delta\sqrt{n}}$.
   - Equations (9)–(11): Powers–Størmer and Fuchs–van de Graaf trace-to-Frobenius distance bounds (`IsCQChannel.one_sub_half_traceNorm_cqChannelExtend_le_exp`, `IsCQChannel.neg_log_one_sub_half_traceNorm_of_hammingDist_ge`), the Gilbert–Varshamov maximal Hamming-separated code bound (`exists_hammingSeparated_code_card_ge`), and the covering-number converse bound (`DICode.card_le_coveringNumber_pow`).
   - Theorem IV.2 (`\label{thm:cq-DI-capacity}`, `cq_di_capacity_bounds`):
     $$\frac{1}{4}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right) \le \dot{C}_{\mathrm{DI}}(W) \le \liminf_{n \to \infty} \frac{\log_2 N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)}{n \log_2 n} \le \frac{1}{2}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right).$$
   - Corollary IV.3 (`\label{cor:restricted-qq-channel}`, `restricted_quantum_channel_di_capacity_bounds`): capacity bounds for a CPTP quantum channel $\mathcal{N} : A \to B$ (`QuantumInformation.IsQuantumChannel 𝒩`) restricted to product-state encodings in $\mathcal{X} \subseteq \mathcal{S}(A)$ with $\widetilde{\mathcal{X}} = \mathcal{N}(\mathcal{X})$.
   - Theorem IV.4 (`\label{thm:optimistic}`, `optimistic_cq_di_capacity_bounds`, `optimistic_restricted_quantum_di_capacity_bounds`): upper-Minkowski-dimension capacity bounds for the optimistic DI capacity $\dot{C}_{\mathrm{DI}}^{\mathrm{opt}}(W)$ and $\dot{C}_{\mathrm{DI}}^{\mathrm{opt}}(\mathcal{N}|_{\mathcal{X}})$ (see `## Formalization Notes` below regarding the omitted `\log` in the printed middle term of `Arxiv.tex:498`).
5. **Section V — Pure-State CQ-Channel Example**:
   - Theorem V.1 (`\label{thm:example}`, `superlinearDICapacity_eq_half_lowerMinkowskiDim_of_isPureCQChannel`, `isPureState_iff_exists_pureStateDensity`): for any pure-state cq-channel $W : X \to \mathcal{S}_0(B)$, direct pure-state projective decoding $E_j = W_{u_j}^n$ achieves prefactor $1/2$, yielding
     $$\dot{C}_{\mathrm{DI}}(W) = \frac{1}{2}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right) = \frac{1}{2}\underline{d}_M\!\left(\widetilde{\mathcal{X}}\right).$$
6. **Section VI — Discussion & POVM Dimension Contraction**:
   - `IsCQChannel.lowerMinkowskiDim_sqrtConcatOutputProbSet_le` and `IsCQChannel.upperMinkowskiDim_sqrtConcatOutputProbSet_le`: for any single-system POVM $T$ on $B$, the square-root output probability space $\sqrt{\widehat{\mathcal{X}}}$ of $\widehat{W} = T \circ W$ is a $1$-Lipschitz image of $\sqrt{\widetilde{\mathcal{X}}}$, so $\underline{d}_M(\sqrt{\widehat{\mathcal{X}}}) \le \underline{d}_M(\sqrt{\widetilde{\mathcal{X}}})$ and $\overline{d}_M(\sqrt{\widehat{\mathcal{X}}}) \le \overline{d}_M(\sqrt{\widetilde{\mathcal{X}}})$.

## Formalization Notes

1. **Section IV, Theorem IV.4 (`\label{thm:optimistic}`, `Arxiv.tex:498`, `arXiv:2504.20991v2`)**:
   - **Printed display**: The middle term of the displayed chain of inequalities prints
     $\limsup_{n \to \infty} \frac{1}{n \log n} N_{\mathrm{DI}}(n, \lambda_1, \lambda_2) \le \frac{1}{2} \overline{d}_M(\sqrt{\widetilde{\mathcal{X}}})$,
     omitting $\log$ before $N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)$ (compare Theorem IV.2 at `Arxiv.tex:421` and Corollary IV.3 at `Arxiv.tex:483`).
   - **Formal counterexample to the literal un-logged expression**: Proved under standard Lean axioms in `Papers.arxiv_2504_20991.optimistic_unlogged_rate_diverges_orthogonalQubit` (`Papers/arxiv_2504_20991/PureStateExample.lean`). For the orthogonal pure-state qubit cq-channel $W : \mathrm{Fin}\,2 \to \mathcal{S}_0(\mathbb{C}^2)$ ($0 \mapsto |0\rangle\langle 0|$, $1 \mapsto |1\rangle\langle 1|$), $\overline{d}_M(\sqrt{\widetilde{\mathcal{X}}}) = 0$, yet for all $\lambda_1, \lambda_2 > 0$ with $\lambda_1 + \lambda_2 < 1$ we have $N_{\mathrm{DI}}(n, \lambda_1, \lambda_2) \ge 2^n$, so $N_{\mathrm{DI}}(n, \lambda_1, \lambda_2) / (n \log_2 n) \to +\infty$ as $n \to \infty$ (with `EReal` $\limsup$ equal to $+\infty > 0$).
   - **Repaired statement**: Restoring $\log_2$ in the numerator gives
     $$\frac{1}{4}\overline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right) \le \dot{C}_{\mathrm{DI}}^{\mathrm{opt}}(W) \le \limsup_{n \to \infty} \frac{\log_2 N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)}{n \log_2 n} \le \frac{1}{2}\overline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right),$$
     proved in `Papers.arxiv_2504_20991.optimistic_cq_di_capacity_bounds` (`Papers/arxiv_2504_20991/CapacityTheorems.lean`).

## Section-to-Module Mapping

| Paper Section | Compiled Source Items | Lean 4 Module |
| :--- | :--- | :--- |
| Section I | Lemma I.1, product Shannon entropy concentration | `Papers/arxiv_2504_20991/ClassicalHTL.lean` |
| Section II | CQ-channels, entropy-typical projector, Equations (1)–(3), DI & simultaneous DI codes, $\widetilde{\mathcal{X}}$ and $\sqrt{\widetilde{\mathcal{X}}}$ | `Papers/arxiv_2504_20991/Preliminaries.lean` |
| Section III & Section IV.A | Equations (4)–(5), Lemma III.1, Theorem IV.1 | `Papers/arxiv_2504_20991/QuantumHTL.lean` |
| Section IV.B | Equations (9)–(10), Equation (11), converse covering bound | `Papers/arxiv_2504_20991/TraceFrobeniusBounds.lean` |
| Section II & Section IV.B | Lower/upper Minkowski dimensions $\underline{d}_M$, $\overline{d}_M$, DI rates/capacities, converse capacity upper bounds | `Papers/arxiv_2504_20991/CapacityBounds.lean` |
| Section I & Section IV.B–C | Equation (1), Theorem IV.2, Theorem IV.4 (Part 1) | `Papers/arxiv_2504_20991/CapacityTheorems.lean` |
| Section I, Section IV.B–C & Section VI | Corollary IV.3, Theorem IV.4 (Part 2), Theorem I.3, Section VI POVM dimension contraction | `Papers/arxiv_2504_20991/SimultaneousAndRestricted.lean` |
| Section V | Theorem V.1, continuous pure-state qubit arc channel (`superlinearDICapacity_qubitPureArcChannel`), discrete simultaneous/restricted DI code witnesses, Theorem IV.4 un-logged counterexample | `Papers/arxiv_2504_20991/PureStateExample.lean` |
