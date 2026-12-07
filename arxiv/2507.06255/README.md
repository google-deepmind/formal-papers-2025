# On the statistical nature of Betti numbers and Euler characteristic of smooth random fields (`arXiv:2507.06255v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference source: Pravabati Chingangbam, *On the statistical nature of Betti numbers and Euler characteristic of smooth random fields*, `arXiv:2507.06255v1` (`main.tex`).

The following five discrepancies were identified between formulas stated in the compiled preprint and the underlying mathematical identities; each has a compiling counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2507_06255/ErrataCounterexamples.lean) and a verified repair in the corresponding formalization module.

### 1. Zero- and Positive-Euler-Characteristic Balance in 2D (Section 4A, line 419)

- **Compiled statement**: Immediately following the Euler-characteristic decomposition $\chi = m_0 - \sum_{j=2}^{j_{\rm max}} (j - 1) m_j$, the text states that for $\chi = 0$ one has $m_0 = \sum_{j=2}^{j_{\rm max}} j m_j(\nu)$, and for $\chi > 0$ one has $m_0 > \sum_{j=2}^{j_{\rm max}} j m_j(\nu)$ (and the reverse inequality for $\chi < 0$).
- **Note**: Because $\chi = \sum_{j=0}^{j_{\rm max}} (1 - j) m_j = m_0 - \sum_{j=2}^{j_{\rm max}} (j - 1) m_j$, the coefficient of $m_j$ for $j \ge 2$ is $j - 1$ rather than $j$. Taking $j_{\rm max} = 2$ and $(m_0, m_1, m_2) = (1, 0, 1)$ gives $b_0 = 2$, $b_1 = 2$, and $\chi = 0$, whereas $\sum_{j=2}^2 j m_j = 2 \ne 1 = m_0$.
- **Formalization repair**: [`eulerChar_2D_eq_m0_sub`](Papers/arxiv_2507_06255/HomologyAndBasis.lean), [`eulerChar_2D_eq_zero_iff`](Papers/arxiv_2507_06255/HomologyAndBasis.lean), [`eulerChar_2D_pos_iff`](Papers/arxiv_2507_06255/HomologyAndBasis.lean), and [`eulerChar_2D_neg_iff`](Papers/arxiv_2507_06255/HomologyAndBasis.lean) prove $\chi = m_0 - \sum_{j=1}^{j_{\rm max}} (j - 1) m_j$; counterexample in [`erratum_2d_euler_sign_counterexample`](Papers/arxiv_2507_06255/ErrataCounterexamples.lean).

### 2. Off-Diagonal Cross-Expectations in Independent Variances and Covariance (Section 4B, lines 462–479)

- **Compiled statement**: Under independent multiplicities $m_j$, the variance and covariance formulas in Section 4B (lines 462–479) write $\sigma_{b_0}^2 = \sum_j \langle m_j^2 \rangle - \sum_{j,k} \langle m_j \rangle \langle m_k \rangle$ (with analogous weighted sums for $b_1, \chi, b_{\rm sum}$) and $\mathrm{Cov}(b_0, b_1) = \sum_j j \langle m_j^2 \rangle - \sum_{j,k} j \langle m_j \rangle \langle m_k \rangle$.
- **Note**: Expanding $\langle (\sum_j w_j m_j)^2 \rangle - \langle \sum_j w_j m_j \rangle^2$ for independent $m_j$ cancels the off-diagonal terms $+\sum_{j \ne k} w_j w_k \langle m_j \rangle \langle m_k \rangle$ against $-\sum_{j \ne k} w_j w_k \langle m_j \rangle \langle m_k \rangle$, leaving $\sum_j w_j^2 (\langle m_j^2 \rangle - \langle m_j \rangle^2) = \sum_j w_j^2 \sigma_{m_j}^2$. Without the off-diagonal positive terms, deterministic independent multiplicities $m_0 \equiv 1, m_1 \equiv 1$ yield $-2$ for $\sigma_{b_0}^2$ and $-1$ for $\mathrm{Cov}(b_0, b_1)$ instead of $0$. Moreover, with the off-diagonal terms included, independent non-negative $m_j$ always satisfy $\mathrm{Cov}(b_0, b_1) = \sum_j j \sigma_{m_j}^2 \ge 0$, confirming that negative covariance in Gaussian fields requires cross-correlations among distinct $m_j$.
- **Formalization repair**: [`variance_randBetti0_2D_of_pairwise_indep`](Papers/arxiv_2507_06255/MomentsAndVariance.lean) through [`covariance_randBetti0_randBetti1_2D_nonneg_of_pairwise_indep`](Papers/arxiv_2507_06255/MomentsAndVariance.lean); counterexample in [`erratum_independent_variance_covariance_counterexample`](Papers/arxiv_2507_06255/ErrataCounterexamples.lean).

### 3. Scaling of a Binomial Variable $\widetilde{m}_j = j m_j$ (Section 4B3, lines 612–615)

- **Compiled statement**: Section 4B3 states that if $m_j$ is Binomial-distributed with parameter $p_j$, then $\widetilde{m}_j \equiv j m_j$ is also Binomial-distributed with parameter $\widetilde{p}_j$, and writes $P(\widetilde{m}_j = k; \widetilde{p}_j, N) = {}^N C_j \widetilde{p}_j^k (1 - \widetilde{p}_j)^{N-k}$.
- **Note**: Aside from the binomial coefficient typo ${}^N C_j$ (for ${}^N C_k$), multiplying a $\mathrm{Bin}(N, p_j)$ random variable by $j \ge 2$ yields a variable supported on $\{0, j, 2j, \dots, Nj\}$ with variance $j^2 N p_j (1 - p_j)$, which is not $\mathrm{Bin}(N, \widetilde{p}_j)$ for any $\widetilde{p}_j \in [0, 1]$ when $0 < p_j < 1$ and $N \ge 1$ (since $\mathbb{P}(j m_j = 1) = 0$).
- **Formalization repair**: [`integral_and_variance_mul_of_hasLaw_binomial`](Papers/arxiv_2507_06255/GaussianAndBinomial.lean) establishes the exact moments of $j m_j$, while [`integral_and_variance_sum_binomial`](Papers/arxiv_2507_06255/GaussianAndBinomial.lean) establishes the mean and variance formulas for $b_1$ when $\widetilde{m}_j$ itself is modeled as $\mathrm{Bin}(N, \widetilde{p}_j)$; counterexample in [`erratum_scaled_binomial_counterexample`](Papers/arxiv_2507_06255/ErrataCounterexamples.lean).

### 4. State Count $N_\psi(4, 4)$ in Table 2 and Ordered vs. Unordered Counting (Section 4C, Table 2 & Case 2–3 state-count formulas, lines 736–795)

- **Compiled statement**: Table 2 lists $N_\psi = 4$ states for $b_0 = b_1 = 4$, and the Case 2 and Case 3 formulas write $N_\psi = \sum_{k=1}^{\min(n_0, n_1)} \binom{n_1 - 1}{k - 1}$.
- **Note**: At $b_0 = b_1 = 4$, Table 2 omits the fifth state $(m_0, m_1, m_2, m_3, m_4) = (2, 0, 2, 0, 0)$ (two $Q_0$ components and two $Q_2$ components), so $N_\psi(4, 4) = p(4) = 5$. Furthermore, since a state $\psi = (m_0, \dots, m_{n_1})$ records multiplicities without labeling connected components, $N_\psi(n_0, n_1)$ equals the number of unordered integer partitions of $n_1$ into at most $n_0$ parts (`stateCount2D_eq_card_partition_le`), whereas $\sum_{k=1}^{\min(n_0, n_1)} \binom{n_1 - 1}{k - 1}$ counts ordered compositions (`starsAndBarsCount_eq_card_composition_le`, giving $4$ rather than $3$ at $(n_0, n_1) = (3, 3)$).
- **Formalization repair**: [`basisState2DEquivPartition`](Papers/arxiv_2507_06255/StateCounting.lean), [`stateCount2D_diag_values`](Papers/arxiv_2507_06255/StateCounting.lean), and [`starsAndBarsCount_eq_card_composition_le`](Papers/arxiv_2507_06255/StateCounting.lean); counterexample in [`erratum_state_count_table2_and_ordered_compositions`](Papers/arxiv_2507_06255/ErrataCounterexamples.lean).

### 5. Cavity Derivative Terms in the 3D Generating Function (Section 5, lines 831–835)

- **Compiled statement**: The paper's 3D generating-function formula expresses $b_1$ in terms of $h(\vec{\alpha}) = \sum_{\vec{J}} m_{\vec{J}} e^{-\vec{J} \cdot \vec{\alpha}}$ as $\lim_{\vec{\alpha} \to 0} \left[-\frac{\partial h}{\partial \alpha_{-1}} + (-1)^n \sum_{n=1}^\ell \frac{\partial^n h}{(\partial \alpha_n)^n}\right]$.
- **Note**: Because $b_1 = \sum_{\vec{J}} (i + \sum_{n=1}^\ell n j_n) m_{\vec{J}}$ and $-\left.\frac{\partial h}{\partial \alpha_n}\right|_{\vec{\alpha}=0} = \sum_{\vec{J}} j_n m_{\vec{J}}$, each cavity index $n \in \{1, \dots, \ell\}$ requires the first-order partial derivative multiplied by $-n$, i.e., $-\sum_{n=1}^\ell n \left.\frac{\partial h}{\partial \alpha_n}\right|_{\vec{\alpha}=0}$, rather than $(-1)^n \frac{\partial^n h}{(\partial \alpha_n)^n}$. For $\ell = 2$ and a single $Q_{0001}$ component ($b_1 = 2$), $(-1)^2 \left.\frac{\partial^2 h}{\partial \alpha_2^2}\right|_{\vec{\alpha}=0} = 1 \ne 2$.
- **Formalization repair**: [`hasDerivAt_genFun3D_at_zero`](Papers/arxiv_2507_06255/HomologyAndBasis.lean), [`genFun3D_zero_identities`](Papers/arxiv_2507_06255/HomologyAndBasis.lean), and [`tendsto_genFun3D_zero`](Papers/arxiv_2507_06255/HomologyAndBasis.lean); counterexample in [`erratum_3d_genfun_second_derivative_counterexample`](Papers/arxiv_2507_06255/ErrataCounterexamples.lean).

## Source & Attribution

- **Title**: *On the statistical nature of Betti numbers and Euler characteristic of smooth random fields*
- **Author(s)**: Pravabati Chingangbam
- **Copyright**: Copyright © 2025 Pravabati Chingangbam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.06255 (`arXiv:2507.06255v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical, topological, probabilistic, and combinatorial results of Pravabati Chingangbam, *On the statistical nature of Betti numbers and Euler characteristic of smooth random fields* (`arXiv:2507.06255v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized coverage**: All mathematical definitions, algebraic identities, singular homology calculations, moment and variance-covariance formulas, Binomial and Hypergeometric limit laws, central limit theorems, and state-counting equivalences in Sections 2–5 are formalized in Lean 4. Numerical CMB temperature map simulations (`N_side = 512`, `10^4` realizations) and empirical figures are not formalized; the closed-form 2D Gaussian Euler-characteristic expectation formula (cited from Adler 1981 / Tomita 1986) is defined explicitly and its symmetry, sign, and Binomial-fit inversion properties are proved.
- **Statement discrepancies**: Five minor algebraic, combinatorial, and generating-function discrepancies in the compiled source are documented with compiling counterexamples and proved repairs in `## Formalization Notes` and [`ErrataCounterexamples.lean`](Papers/arxiv_2507_06255/ErrataCounterexamples.lean).

## Module Map

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| [`ExcursionAndScales.lean`](Papers/arxiv_2507_06255/ExcursionAndScales.lean) | Section 2 | Excursion sets `𝒬^{(ν)}`, spectral moments `σ_n^2`, coherence length scale `r_c^2 = σ₀^2 / σ₁^2`, packing fraction `q = (L / r_c)^d`, and Table 1 asymptotic scaling regimes (`L → ∞`, `R_s → 0⁺`) for both exact and asymptotically proportional (`r_c / L → c`, `r_c / R_s → c`) Type 1 and constant Type 2 power spectra. |
| [`HomologyAndBasis.lean`](Papers/arxiv_2507_06255/HomologyAndBasis.lean) | Sections 3, 4A, 5 | Finite disjoint-union additivity of singular Betti numbers, 2D and 3D basis spaces `Q_j` and `Q_{i j₀ ... j_ℓ}` via sphere wedges, Section 3 Betti tables, `UnionSpace2D` and `UnionSpace3D` singular-homology Betti numbers, 2D and 3D Betti/Euler/Betti-sum decompositions, repaired 2D Euler sign balance, and discrete Laplace generating functions `h(α)` and `h(α⃗)` with zero identities and `α⃗ → 0` limits. |
| [`MomentsAndVariance.lean`](Papers/arxiv_2507_06255/MomentsAndVariance.lean) | Sections 4B, 4B1, 5 | Ensemble expectations, general variance-covariance identities, standard deviation comparison under negative covariance, repaired variances and covariance under pairwise independence, and the negative-covariance criterion. |
| [`GaussianAndBinomial.lean`](Papers/arxiv_2507_06255/GaussianAndBinomial.lean) | Sections 4B1, 4B3, 4B4 | Analytic 2D Gaussian Euler-characteristic expectation, Binomial moments via `ProbabilityTheory.binomial`, Binomial sum formulas for `b₀` and `b₁`, positive/negative threshold `(N(ν), p(ν))` inversion, breakdown at `ν = 0`, and Hypergeometric-to-Binomial convergence. |
| [`CentralLimit.lean`](Papers/arxiv_2507_06255/CentralLimit.lean) | Sections 4B2, 5 | Lindeberg–Feller CLT for uniformly bounded independent sequences, block-sum independent sequences, triangular-array block sums, and weighted topological statistics (`b₀, b₁, χ, b_sum` in 2D; `b₀, b₁, b₂, χ, b_sum` in 3D) as `j_max → ∞`. |
| [`StateCounting.lean`](Papers/arxiv_2507_06255/StateCounting.lean) | Section 4C | Bijection between 2D basis states `ψ = (m₀, ..., m_{n₁})` with `(b₀, b₁) = (n₀, n₁)` and integer partitions of `n₁` with at most `n₀` parts, independence of `n₀` for `b₀ ≥ b₁`, stratification by multiply-connected component count, Table 2 evaluations, and ordered-composition stars-and-bars identities. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2507_06255/ErrataCounterexamples.lean) | Sections 4A, 4B, 4B3, 4C, 5 | Compiling counterexamples on genuine carriers for each of the five source discrepancies catalogued in `## Formalization Notes`. |
