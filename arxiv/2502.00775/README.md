# ATA: Adaptive Task Allocation for Efficient Resource Management in Distributed Machine Learning

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, concentration inequalities,
regret bounds, and expected runtime bounds from *ATA: Adaptive Task Allocation for Efficient
Resource Management in Distributed Machine Learning* (`arXiv:2502.00775v2`).

## Formalization Notes

The notes below record two closely related statement discrepancies in the cumulative proxy-regret
bounds of *ATA: Adaptive Task Allocation for Efficient Resource Management in Distributed Machine
Learning* (`arXiv:2502.00775v2`), together with their Lean 4 counterexamples and amended bounds.

---

### 1. Theorem 6.1 (Expected Proxy Regret of `ATA`)

#### Compiled statement in `arXiv:2502.00775v2`

Under Assumption 3.1 (positive worker task times with centered sub-exponential norms
$\|X_i - \mu_i\|_{\psi_1} \le \alpha$), Theorem 6.1 claims the existence of a universal
numerical constant $c$ such that for any $\alpha \ge \max_{i \in [n]} \|X_i - \mu_i\|_{\psi_1}$,
the expected proxy regret of `ATA` (Algorithm 1) with inputs $(B, \alpha)$ satisfies

$$
\mathcal{R}_K \le 2n \max_{i \in [n]} \{B\mu_i - \ell(\bar{\bm{a}}, \bm{\mu})\}
  + c \sum_{i=1}^n
    \frac{\alpha^2 (\bar{a}_i + k_i)(B\mu_i - \ell(\bar{\bm{a}}, \bm{\mu}))}
         {\bigl((\bar{a}_i + k_i)\mu_i - \ell(\bar{\bm{a}}, \bm{\mu})\bigr)^2} \ln K.
$$

#### Source of the discrepancy

In the proof of Theorem 6.1 (Appendix D), letting
$\Delta_i := \mu_i - \frac{\ell(\bar{\bm{a}}, \bm{\mu})}{\bar{a}_i + k_i}$, the confidence-radius
step deduces from $K_{i,k} > 24 \alpha^2 \ln(2K^2) / \Delta_i^2$ that

$$
2\,\mathrm{conf}(i,k)
  = 4\alpha \sqrt{\frac{\ln(2k^2)}{K_{i,k}}} + 4\alpha \frac{\ln(2k^2)}{K_{i,k}}
  \le \Delta_i.
$$

While the square-root term is bounded by $\frac{4}{\sqrt{24}} \Delta_i = \sqrt{\frac{2}{3}}\,\Delta_i < \Delta_i$,
the linear sub-exponential tail term $4\alpha \frac{\ln(2k^2)}{K_{i,k}}$ is only bounded by
$\frac{\Delta_i^2}{6\alpha}$, which exceeds $\Delta_i$ whenever $\alpha \ll \Delta_i$. Operationally,
because `ATA` uses the lower confidence bound $s_{i,k} = (\hat{\mu}_{i,k} - \mathrm{conf}(i,k))_+$,
the linear term $2\alpha \frac{\ln(2k^2)}{K_{i,k}}$ keeps $s_{i,k} = 0$ on a suboptimal arm until
$K_{i,k} = \Omega(\frac{\alpha \ln K}{\mu_i})$, forcing $\Omega(\alpha \ln K)$ regret in the
small-noise regime $\alpha \to 0^+$ rather than $O(\alpha^2 \ln K)$.

#### Counterexample and amended theorems in Lean 4

- **Counterexample (`Papers.arxiv_2502_00775.thm_main_original_counterexample` in `Papers/arxiv_2502_00775/Counterexamples.lean`)**:
  For every real constant $c \in \mathbb{R}$, constructs $\alpha > 0$, $K \ge 2$, and a bounded,
  strictly positive, i.i.d. two-arm product-measure Rademacher instance ($n = 2$, $B = 1$,
  $\bm{\mu} = (10, 5)$, $\|X_{i,k}^{(u)} - \mu_i\|_{\psi_1} = \alpha$) satisfying all standing
  assumptions of `arXiv:2502.00775v2` on which the expected proxy regret of `ATA` strictly exceeds
  the un-repaired $\alpha^2$ right-hand side.
- **General repair (`Papers.arxiv_2502_00775.thm_main_repaired` in `Papers/arxiv_2502_00775/RegretBounds.lean`)**:
  Replaces $\alpha^2$ in worker $i$'s summand by $\max(\alpha^2, \alpha \Delta_i)$ with explicit
  numerical constant $c = 72$, valid for all $\alpha \ge \max_i \|X_i - \mu_i\|_{\psi_1}$.
- **Uncentered specialization (`Papers.arxiv_2502_00775.thm_main_of_psiOrliczNorm_le` in `Papers/arxiv_2502_00775/RegretBounds.lean`)**:
  Whenever $\alpha$ also upper-bounds the uncentered Orlicz norms $\|X_i\|_{\psi_1} \le \alpha$
  (compare Section 3.2), Jensen's inequality gives $\Delta_i \le \mu_i \le (\ln 2)\alpha \le \alpha$,
  so $\max(\alpha^2, \alpha \Delta_i) = \alpha^2$ and the stated $\alpha^2$ bound holds with $c = 72$.

---

### 2. Theorem 6.3 (Expected Proxy Regret of `ATA-Empirical`)

#### Compiled statement in `arXiv:2502.00775v2`

Under Assumption 3.1, Theorem 6.3 claims the existence of a universal numerical constant $c$ such
that for `ATA-Empirical` (Section 5) with inputs $(B, \eta)$ where
$\eta \ge \max_{i \in [n]} \alpha_i / \mu_i$,

$$
\mathcal{R}_K \le 2n \max_{i \in [n]} \{B\mu_i - \ell(\bar{\bm{a}}, \bm{\mu})\}
  + c \eta^2 \sum_{i=1}^n
    \frac{\mu_i^2 (\bar{a}_i + k_i)(B\mu_i - \ell(\bar{\bm{a}}, \bm{\mu}))}
         {\bigl((\bar{a}_i + k_i)\mu_i - \ell(\bar{\bm{a}}, \bm{\mu})\bigr)^2} \ln K.
$$

#### Source of the discrepancy

Across `arXiv:2502.00775v2`, $\alpha_i$ is written as $\|X_i\|_{\psi_1}$ in Section 3.2, whereas
Section 4.1 (noting $\eta \le 1$ and $\eta = 0$ for deterministic arms), Lemma 6.2, Lemma E.3
(invoked in the proof of Theorem 6.3), and the proof of Theorem 4.2 define
$\alpha_i := \|X_i - \mu_i\|_{\psi_1}$ so that $\eta = \max_{i \in [n]} \|X_i - \mu_i\|_{\psi_1} / \mu_i$.
Under this centered definition, the confidence-radius bound in the proof of Theorem 6.3
(Appendix D) deduces from $K_{i,k} > 185 \eta^2 \mu_i^2 \ln(2K^2) / \Delta_i^2$ that

$$
C_{i,k} = 2 \sqrt{\frac{\ln(2k^2)}{K_{i,k}}} + 2 \frac{\ln(2k^2)}{K_{i,k}}
  \le \frac{3}{19 \eta \mu_i} \Delta_i.
$$

Here the linear term $2 \frac{\ln(2k^2)}{K_{i,k}}$ is bounded by $\frac{2}{185} \frac{\Delta_i^2}{\eta^2 \mu_i^2}$,
which is $O(\frac{\Delta_i}{\eta \mu_i})$ only when $\eta \mu_i \gtrsim \Delta_i$. When
$0 < \eta \ll \Delta_i / \mu_i$, the factor $(1 - \eta C_{i,k})_+$ in the `ATA-Empirical` lower
confidence bound vanishes until $K_{i,k} \ge 2\eta \ln(2k^2)$, forcing $\Omega(\eta \ln K)$
suboptimal pulls rather than $O(\eta^2 \ln K)$.

#### Counterexample and amended theorems in Lean 4

- **Counterexample (`Papers.arxiv_2502_00775.thm_main2_original_counterexample` in `Papers/arxiv_2502_00775/Counterexamples.lean`)**:
  For every real constant $c \in \mathbb{R}$, constructs $\eta > 0$, $K \ge 2$, and a bounded,
  strictly positive, i.i.d. two-arm product-measure Rademacher instance ($n = 2$, $B = 1$,
  $\bm{\mu} = (10, 5)$, $\|X_{i,k}^{(u)} - \mu_i\|_{\psi_1} = \eta \mu_i$) satisfying all standing
  assumptions on which the expected proxy regret of `ATA-Empirical` strictly exceeds the
  un-repaired $\eta^2 \mu_i^2$ right-hand side.
- **General repair (`Papers.arxiv_2502_00775.thm_main2_repaired` in `Papers/arxiv_2502_00775/EmpiricalAndRuntimeBounds.lean`)**:
  Replaces $(\eta \mu_i)^2$ in worker $i$'s summand by $\max((\eta \mu_i)^2, \eta \mu_i \Delta_i)$
  with explicit numerical constant $c = 555$, valid for all $\eta \ge \max_i \|X_i - \mu_i\|_{\psi_1} / \mu_i$.
- **Regime $\eta \ge 1$ (`Papers.arxiv_2502_00775.thm_main2_of_one_le_eta` in `Papers/arxiv_2502_00775/EmpiricalAndRuntimeBounds.lean`)**:
  Whenever $1 \le \eta$ (which also covers any $\eta \ge \max_i \|X_i\|_{\psi_1} / \mu_i$ since
  $\|X_i\|_{\psi_1} / \mu_i \ge 1 / \ln 2 > 1$ for positive random variables), $\Delta_i \le \mu_i \le \eta \mu_i$,
  so $\max((\eta \mu_i)^2, \eta \mu_i \Delta_i) = \eta^2 \mu_i^2$ and the stated $\eta^2 \mu_i^2$
  bound holds with $c = 555$.

## Source & Attribution

- **Title**: *ATA: Adaptive Task Allocation for Efficient Resource Management in Distributed Machine Learning*
- **Author(s)**: Artavazd Maranjyan, El Mehdi Saad, Peter Richtárik, Francesco Orabona
- **Copyright**: Copyright © 2025 Artavazd Maranjyan, El Mehdi Saad, Peter Richtárik, Francesco Orabona (`Copyright 2025 by the author(s).`, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.00775 (`arXiv:2502.00775v2`); arXiv cs.LG (2025); *Proceedings of the 42nd International Conference on Machine Learning* (ICML 2025, PMLR 267)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes the discrete task-allocation action space $\mathcal{A}$, round computation time $C(\bm{a})$ (Section 3.1), max-product proxy loss $\ell(\bm{a}, \bm{\mu})$ (Section 4.1), Recursive Allocation Selection (`RAS`, Appendix C) with optimality (Lemma C.2), minimal argmax cardinality (Lemma C.3), balancedness (Lemma D.1), over-allocation threshold $k_i \in \{1, 2\}$ (Section 6.1), and Borel measurability; sub-exponential $\psi_1$-Orlicz moment and MGF bounds (Section 3.2 and Lemma E.5), Boucheron–Lugosi–Massart positive-moment Bernstein concentration (Proposition E.2), centered and empirical multiplicative sub-exponential concentration (Lemma E.1, Lemma 6.2, and Lemma E.3), expected maximum bound (Lemma E.4), and stopped-sum martingale peeling concentration for random sample counts $K_{i,k}$; the `ATA` (Algorithm 1) and `ATA-Empirical` (Section 5) sequential allocation protocols; proxy/actual round-time equivalence (Section 4.1); cumulative proxy regret bounds (Theorems 6.1 and 6.3) together with small-noise coefficient repairs and counterexamples (see `## Formalization Notes`); total expected computation time bounds (Theorem 4.2) for both `ATA` and `ATA-Empirical`; and joint non-vacuity instantiation on a canonical infinite-product Rademacher probability space.
- **Non-theorem sections in `arXiv:2502.00775v2`**: Numerical simulation plots and tables (Section 7 and Appendix A) and theorem-free optimization wrapper pseudocode templates (Appendix B: `SGD-ATA`, `SGD-GTA`, `ASGD-ATA`, `ASGD`, which illustrate Remark 4.1 without stating mathematical propositions or proofs) are outside formal theorem scope.

## Module Map

| Module | Contents & Source Correspondence (`arXiv:2502.00775v2`) |
|:--- |:--- |
| `Papers/arxiv_2502_00775.lean` | Umbrella module re-exporting `Papers.arxiv_2502_00775`. |
| `Papers/arxiv_2502_00775/RAS.lean` | `ActionSet`, `ActionFinset`, `proxyLoss` (Section 4.1), `argmaxSet`, `argmaxCard`, `RAS` (Appendix C), `ras_optimality` (Lemma C.2), `ras_minimal_cardinality` (Lemma C.3), `ras_balanced` (Lemma D.1), `overAllocStep` (Section 6.1), and `measurable_ras`. |
| `Papers/arxiv_2502_00775/OrliczConcentration.lean` | $\psi_1$-Orlicz modular characterization (Section 3.2), `mgf_le_of_memOrliczPsi_one`, `integral_sq_le_of_memOrliczPsi_one`, `integral_pos_pow_le_of_memOrliczPsi_one` (Lemma E.5), `prop_bernstein` (Proposition E.2), `prop_concentration` (Lemma E.1), `lem_conc2` (Lemma 6.2 and Lemma E.3), `integral_sup'_le_of_memOrliczPsi_one` (Lemma E.4), and `integral_le_log_two_mul_psiOrliczNorm`. |
| `Papers/arxiv_2502_00775/PeelingConcentration.lean` | Sharp two-sided sub-gamma bridge `hasTwoSidedSubGammaMGF_of_memOrliczPsi_one` for centered $\psi_1$ variables and adapted stopped-sum martingale peeling inequality `peeling_concentration_sum_le` justifying $\mathbb{P}(\mathcal{E}_{i,k}) \le 1/k^2$ at random sample counts $K_{i,k}$. |
| `Papers/arxiv_2502_00775/ATAProtocol.lean` | `actualTime` (Section 3.1), `proxyRegret` (Section 6), `totalExpectedTime` ($\mathcal{C}_K$), `minExpectedRoundTime` ($\mathcal{C}_K^*$), `ATA` (Algorithm 1) and `ATA-Empirical` (Section 5) state machines, union-bounded bad-event probabilities `measureReal_ataBadEventAll_le` and `measureReal_ataEmpBadEventAll_le`, and canonical Rademacher product-measure model `rademacher_model_nonvacuity`. |
| `Papers/arxiv_2502_00775/RegretBounds.lean` | Proxy/time equivalence `expected_actualTime_bounds` (Section 4.1), round-tower bound `integral_actualTime_protocolAlloc_le`, benchmark lower bound `proxyLoss_ras_le_minExpectedRoundTime`, bad-round counting `proxyRegret_le_of_badRound_threshold`, repaired `ATA` regret bound `thm_main_repaired` (Theorem 6.1), and uncentered specialization `thm_main_of_psiOrliczNorm_le`. |
| `Papers/arxiv_2502_00775/EmpiricalAndRuntimeBounds.lean` | Repaired `ATA-Empirical` regret bound `thm_main2_repaired` (Theorem 6.3), exact $\eta \ge 1$ specialization `thm_main2_of_one_le_eta`, total expected computation time bounds `cor_main_ata` and `cor_main_ata_empirical` (Theorem 4.2), and joint non-vacuity instantiation `rademacher_thm_main_and_cor_main`. |
| `Papers/arxiv_2502_00775/Counterexamples.lean` | Bounded positive two-arm i.i.d. Rademacher counterexamples `thm_main_original_counterexample` and `thm_main2_original_counterexample` refuting the un-repaired small-noise regret coefficients in Theorems 6.1 and 6.3 for arbitrary universal constants $c \in \mathbb{R}$. |
