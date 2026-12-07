# Watts-Per-Intelligence: Part I (Energy Efficiency)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex` of Elija Perrier, *Watts-Per-Intelligence: Part I (Energy Efficiency)* (`arXiv:2504.05328v2`). Sections 2 and 3 (`Intelligence.lean` and `WattsPerIntelligence.lean`) require no mathematical modifications beyond making standard positivity and non-degeneracy hypotheses explicit. In Section 4, three mathematical discrepancies appear in the compiled preprint and are resolved in Lean with compiling counterexamples (`ErrataCounterexamples.lean`) and sharp amended theorems (`AlgorithmicThermodynamics.lean`).

### 1. Sign of the Environmental Entropy Flow $\Delta_e K$ (`main.tex`, Section 4, lines 208 and 213–220)

- **Source statement**: Eq. (12) (line 208) defines coarse-grained algorithmic entropy by
  $$S_\pi(x) = K(x) + \log_2 \pi(x).$$
  The unnumbered display immediately following (lines 213–220) writes
  $$\Delta K = S_\pi(y) - S_\pi(x) = \underbrace{K(y) - K(x)}_{\Delta_i K} + \underbrace{[\log_2 \pi(x) - \log_2 \pi(y)]}_{\Delta_e K}.$$
- **Note**: Expanding $S_\pi(y) - S_\pi(x)$ from Eq. (12) yields $(K(y) - K(x)) + (\log_2 \pi(y) - \log_2 \pi(x))$. With $\Delta_i K = K(y) - K(x)$ and $\Delta_e K = \log_2 \pi(x) - \log_2 \pi(y)$, the exact identity is $S_\pi(y) - S_\pi(x) = \Delta_i K - \Delta_e K$ (equivalently, $S_\pi(y) - S_\pi(x) = \Delta_i K + \Delta_e K$ holds when $\Delta_e K = \log_2 \pi(y) - \log_2 \pi(x)$). Both expressions coincide in the isolated-system specialization $\pi(x) = \pi(y)$ ($\Delta_e K = 0$).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2504_05328.erratum_env_entropy_flow_sign` in [`Papers/arxiv_2504_05328/ErrataCounterexamples.lean`](Papers/arxiv_2504_05328/ErrataCounterexamples.lean), instantiated on `x = []`, `y = [true]`, and the strictly positive normalized word distribution `geometricWordPMF w = (3 : ℝ)⁻¹ ^ (w.length + 1)` ($\sum_w \pi(w) = 1$).
  - Amended identity: `Papers.arxiv_2504_05328.algorithmicEntropy_sub_eq` and `Papers.arxiv_2504_05328.algorithmicEntropy_sub_eq_add` in [`Papers/arxiv_2504_05328/AlgorithmicThermodynamics.lean`](Papers/arxiv_2504_05328/AlgorithmicThermodynamics.lean).

### 2. Sign of $-\log(1/\delta)$ in Markov Concentration (`main.tex`, Section 4, line 303)

- **Source statement**: In the proof of Theorem 4.1 (line 303), when combining the Markov concentration bound $\Delta_i K > -\log(1/\delta)$ with a complexity estimate, the text states `(noting -\log(1/\delta) > 0)`, and line 315 subsequently treats the subtracted constant as $+\log(1/\delta)$.
- **Note**: For any probability threshold $\delta \in (0, 1)$, we have $1/\delta > 1$, so $\log(1/\delta) > 0$ and therefore $-\log(1/\delta) < 0$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2504_05328.erratum_neg_log_inv_delta_sign` in [`Papers/arxiv_2504_05328/ErrataCounterexamples.lean`](Papers/arxiv_2504_05328/ErrataCounterexamples.lean), proving `-Real.logb 2 (1 / δ) < 0` and `-Real.log (1 / δ) < 0` for all `0 < δ < 1`.
  - Repaired concentration bound: `Papers.arxiv_2504_05328.prob_logb_lt_ge_one_sub` in [`Papers/arxiv_2504_05328/AlgorithmicThermodynamics.lean`](Papers/arxiv_2504_05328/AlgorithmicThermodynamics.lean).

### 3. Extended Algorithmic Efficiency Bound and Structural Adaptivity Efficiency Bound (`main.tex`, Section 4, Theorems 4.1 and 4.2, Eqs. 14 and 16, lines 241–377)

- **Source statements**:
  - Theorem 4.1 (Eq. 14, lines 241–254) states that with probability at least $1 - \delta$,
    $$\frac{I(\mathcal{A})}{P(\mathcal{A})} \le \frac{1}{\tau}\Bigl[\log\!\bigl(\tfrac{1}{P(y,x)}\bigr) - K(x \mid y)\Bigr] + \log\!\Bigl(\tfrac{1}{\delta}\Bigr).$$
  - Theorem 4.2 (Eq. 16, lines 338–351) states that with probability at least $1 - \delta$,
    $$\frac{\Delta I}{\Delta E} \le \frac{1}{\tau}\Bigl[\log\!\bigl(\tfrac{1}{P_s(s_2,s_1)}\bigr) - K(s_1 \mid s_2)\Bigr] + \log\!\Bigl(\tfrac{1}{\delta}\Bigr).$$
- **Discrepancies**:
  1. **Unconditional negativity of the right-hand side**: For any deterministic transition $x \mapsto y$ occurring with probability $P(y, x) = 1$, we have $\log(1 / P(y, x)) = 0$. Since there exist binary words $x$ of arbitrarily large conditional Kolmogorov complexity $K(x \mid y)$ for any fixed $y$ (e.g. $y = []$), choosing $K(x \mid y) \ge 2$, $\tau = 1$, and $\delta = 1/2$ makes the right-hand side of Eqs. (14) and (16) strictly negative ($\le -1 < 0$ in base $2$, and $< 0$ in natural logarithm) on an event of probability $1 \ge 1 - \delta$, while $I(\mathcal{A}) / P(\mathcal{A}) > 0$ and $\Delta I / \Delta E > 0$ for any active system ($I(\mathcal{A}), P(\mathcal{A}), \Delta I, \Delta E > 0$).
  2. **Direction of the complexity estimate**: By Kolmogorov–Levin symmetry $K(y) - K(x) \le K(y \mid x) - K(x \mid y) + O(\log(K(x) + K(y) + 2))$ and Levin's coding theorem $K(y \mid x) \le \log_2(1 / T(y \mid x)) + C_T$ for a computable transition kernel $T$, the quantity $\log_2(1 / T(y \mid x)) - K(x \mid y)$ bounds $\Delta_i K = K(y) - K(x)$ from *above* (up to additive coding and logarithmic symmetry constants) rather than from below.
  3. **Conversion constants and $\tau$-scaling**: Dividing an intelligence upper bound $I(\mathcal{A}) \le \alpha \max(\Delta_i K, 0)$ by power $P(\mathcal{A}) = E(\mathcal{A}) / \tau \ge E_{\min} / \tau$ places $\tau$ in the *numerator* ($\frac{\alpha \tau}{E_{\min}}$, matching Theorem 3.1's $\frac{I}{P} \le \frac{\alpha \tau}{c F}$) and retains the conversion prefactor $\alpha / E_{\min}$. In Eq. (16), the left-hand side $\Delta I / \Delta E$ is intelligence per unit *energy* rather than power and therefore carries no $\tau$ factor. Conversely, when a positive lower bound $L = B - \log_2(1/\delta) > 0$ on $\Delta_i K$ holds with probability at least $1 - \delta$ and $E \ge c \Delta_i K$ while $I \le I_{\max}$, $L$ enters the *denominator* of the upper bound $\frac{I}{P} \le \frac{I_{\max} \tau}{c L}$.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2504_05328.erratum_extended_alg_bound_counterexample` and `Papers.arxiv_2504_05328.erratum_adaptivity_bound_counterexample` in [`Papers/arxiv_2504_05328/ErrataCounterexamples.lean`](Papers/arxiv_2504_05328/ErrataCounterexamples.lean), constructed on an explicit active 1-task thermodynamic configuration (`finiteTaskIntelligence`, `overheadEnergy`, `powerOfEnergy`, `wattsPerIntelligence`) and high-complexity words `x : List Bool` from `Computability.prefixComplexityCond`.
  - Amended theorems in [`Papers/arxiv_2504_05328/AlgorithmicThermodynamics.lean`](Papers/arxiv_2504_05328/AlgorithmicThermodynamics.lean):
    - `Papers.arxiv_2504_05328.repaired_extended_algorithmic_efficiency_bound` (computable transition-kernel upper bound on $I / P$ via conditional Kraft–Chaitin and prefix-free Kolmogorov–Levin symmetry),
    - `Papers.arxiv_2504_05328.repaired_fluctuation_efficiency_bound` (high-probability $1 - \delta$ fluctuation-Markov upper bound on $I / P$),
    - `Papers.arxiv_2504_05328.repaired_structural_adaptivity_bound` (computable structural kernel upper bound on $\Delta I / \Delta E$),
    - `Papers.arxiv_2504_05328.repaired_fluctuation_adaptivity_bound` (high-probability $1 - \delta$ fluctuation-Markov upper bound on $\Delta I / \Delta E$).

## Source & Attribution

- **Title**: *Watts-Per-Intelligence: Part I (Energy Efficiency)*
- **Author(s)**: Elija Perrier
- **Copyright**: Copyright © 2025 Elija Perrier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.05328 (`arXiv:2504.05328v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Summary

This directory formalizes the mathematical definitions, thermodynamic lower bounds, substrate comparisons, and algorithmic-thermodynamic efficiency bounds of Elija Perrier's *Watts-Per-Intelligence: Part I (Energy Efficiency)* (`arXiv:2504.05328v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Measuring Intelligence)**: Formalizes Legg–Hutter universal intelligence $I_{\mathrm{LH}}(\pi) = \sum_{\mu} 2^{-K(\mu)} V_\mu(\pi)$ using prefix-free Kolmogorov complexity `Computability.prefixComplexity` and Kraft's inequality (proving summability, nonnegativity, boundedness, and monotonicity), finite-task intelligence $I(\pi) = \sum_{i=1}^n w_i P_i(\pi)$, and composite agent–substrate intelligence on `Alg × Sub`.
- **Section 3 (Watts per Intelligence)**: Formalizes the Landauer constant $c = k_B T \ln 2$, average power $P = E / \tau$, overhead-scaled dissipation $E = F N c$, the watts-per-intelligence ratio $\Phi(\Sigma) = P(\Sigma) / I(\Sigma)$, the thermodynamic lower bound $\Phi(\Sigma) \ge c F(\Sigma) / (\alpha \tau)$, the reversible computing limits as $F \to 1$ and $\tau \to \infty$, and the CPU/GPU/neuromorphic substrate efficiency orderings alongside a concrete numerical benchmark.
- **Section 4 (Algorithmic Entropy and Energy Cost)**: Formalizes coarse-grained algorithmic entropy $S_\pi(x) = K(x) + \log_2 \pi(x)$, exact entropy-change decompositions and isolated-system Landauer bounds, measure-theoretic Markov concentration and discrete Jarzynski–Crooks / algorithmic Kraft fluctuation inequalities, prefix-free Kolmogorov–Levin symmetry, parametric conditional Kraft–Chaitin and Levin kernel coding theorems, and repaired extended algorithmic and structural adaptivity efficiency upper bounds.
- **Source Discrepancies & Repairs**: Three mathematical discrepancies in Section 4 of `arXiv:2504.05328v2` (the sign of $\Delta_e K$ in the decomposition following Eq. 12, the sign of $-\log(1/\delta)$ on line 303, and sign, direction, conversion-factor, and $\tau$-scaling issues in Eqs. 14 and 16) are documented in `## Formalization Notes`, accompanied by compiling counterexamples in [`Papers/arxiv_2504_05328/ErrataCounterexamples.lean`](Papers/arxiv_2504_05328/ErrataCounterexamples.lean) and sharp amended theorems in [`Papers/arxiv_2504_05328/AlgorithmicThermodynamics.lean`](Papers/arxiv_2504_05328/AlgorithmicThermodynamics.lean).
- **Source Archive Note**: `fig1.eps` is marked `"usage": "ignore"` in `00README.json` and is an unused LLNCS class template sample figure absent from `main.tex` and the compiled PDF.

## Section-to-Module Map

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Eqs. 1–2) | [`Papers/arxiv_2504_05328/Intelligence.lean`](Papers/arxiv_2504_05328/Intelligence.lean) | `leggHutterWordIntelligence`, `leggHutterIntelligence`, `finiteTaskIntelligence`, `compositeTaskIntelligence` |
| Section 3 (Eqs. 3–11, Def. 1, Thm. 3.1, Cor. 1) | [`Papers/arxiv_2504_05328/WattsPerIntelligence.lean`](Papers/arxiv_2504_05328/WattsPerIntelligence.lean) | `landauerConst`, `wattsPerIntelligence`, `thermodynamic_lower_bound`, `minimalWPI`, `tendsto_lowerBound_reversible`, `substrate_wpi_ordering` |
| Section 4 (Eqs. 12–16, Thms. 4.1–4.2 repaired) | [`Papers/arxiv_2504_05328/AlgorithmicThermodynamics.lean`](Papers/arxiv_2504_05328/AlgorithmicThermodynamics.lean) | `algorithmicEntropy`, `algorithmicEntropy_sub_eq`, `isolated_wpi_bound_of_intelligence`, `prob_logb_lt_ge_one_sub`, `discrete_jarzynski_crooks_fluctuation`, `algorithmic_kraft_fluctuation`, `prefixComplexity_sub_le_cond_sub_add_log2`, `exists_prefixComplexityCond_le_log2_kernel`, `repaired_extended_algorithmic_efficiency_bound`, `repaired_fluctuation_efficiency_bound`, `repaired_structural_adaptivity_bound`, `repaired_fluctuation_adaptivity_bound` |
| Section 4 Formalization Notes Counterexamples | [`Papers/arxiv_2504_05328/ErrataCounterexamples.lean`](Papers/arxiv_2504_05328/ErrataCounterexamples.lean) | `erratum_env_entropy_flow_sign`, `erratum_neg_log_inv_delta_sign`, `erratum_extended_alg_bound_counterexample`, `erratum_adaptivity_bound_counterexample` |
| Umbrella Export | [`Papers/arxiv_2504_05328.lean`](Papers/arxiv_2504_05328/) | Re-exports all modules in `Papers.arxiv_2504_05328` |
