# Spectral Method for Low-Dose Poisson and Bernoulli Phase Retrieval (`arXiv:2502.13263v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record a constant discrepancy identified in an intermediate step of the compiled source `spectral_method_for_poisson_and_bernoulli_PR.tex` (`arXiv:2502.13263v1`, *Spectral method for low-dose Poisson and Bernoulli phase retrieval*, by Sjoerd Dirksen, Felix Krahmer, Patricia Römer, and Palina Salanevich), together with its formal counterexample and amended statement in [`Papers/arxiv_2502_13263/ErrataWitness.lean`](Papers/arxiv_2502_13263/ErrataWitness.lean) and [`Papers/arxiv_2502_13263/PoissonMaxBound.lean`](Papers/arxiv_2502_13263/PoissonMaxBound.lean).

### 1. Missing Factor `2(β + 1)` in the Intermediate Gaussian Maximum Bound (Section 3, Eq. (6), Lines 451–460)

#### Source Statement (`arXiv:2502.13263v1`, Proof of Lemma 3, Lines 451–460)

In the proof of Lemma 3, for i.i.d. standard Gaussian measurement vectors $a_1, \dots, a_m \sim \mathcal{N}(0, I_n)$ and a fixed signal $x \in \mathbb{R}^n$, Eq. (6) (lines 452–456) writes:
$$
\mathbb{P}\!\left(\max_{i \in [m]} |\langle a_i, x \rangle|^2 \ge t\right)
= \mathbb{P}\!\left(\exists i \in [m] : |\langle a_i, x \rangle|^2 \ge t\right)
\le \sum_{i=1}^m \mathbb{P}\!\left(|\langle a_i, x \rangle|^2 \ge t\right)
= 2m \exp\!\left(-\frac{ct}{\|x\|_2^2}\right)
$$
for an absolute constant $c > 0$ (where the final step is intended as an upper bound $\le$ rather than an equality $=$). Immediately afterward (lines 457–460), the proof deduces:
> "Hence, there exists $\beta > 0$ such that
> $$
> \mathbb{P}\!\left(\max_{i \in [m]} |\langle a_i, x \rangle|^2 \ge \|x\|_2^2 \log(m)\right)
> \le 2m \exp\!\left(-(\beta + 1)\log(m)\right) = 2m^{-\beta}.
> $$"

#### Note

1. **Sub-Gaussian tail constant**: For $x \ne 0$, $\langle a_i, x \rangle \sim \mathcal{N}(0, \|x\|_2^2)$, so the standard Gaussian tail bound gives
   $$
   \mathbb{P}\!\left(|\langle a_i, x \rangle|^2 \ge t\right)
   = \mathbb{P}\!\left(|g| \ge \frac{\sqrt{t}}{\|x\|_2}\right)
   \le 2 \exp\!\left(-\frac{t}{2\|x\|_2^2}\right), \qquad g \sim \mathcal{N}(0, 1).
   $$
   Thus the largest valid absolute constant in the exponent is $c = \frac{1}{2}$, whereas substituting $t = \|x\|_2^2 \log(m)$ into $2m \exp(-ct/\|x\|_2^2)$ to obtain $2m \exp(-(\beta + 1)\log(m))$ requires $c \ge \beta + 1 > 1$.
2. **Asymptotic failure of the threshold $\|x\|_2^2 \log(m)$**: With $c = \frac{1}{2}$, the union bound at $t = \|x\|_2^2 \log(m)$ yields $2m \exp(-\frac{1}{2}\log m) = 2\sqrt{m}$, which grows rather than decays as $m \to \infty$. More concretely, for $n = 1$ and $x_0 = e_0$ ($\|x_0\|_2 = 1$), since $\mathbb{P}(g^2 \ge \log m) \sim \sqrt{\frac{2}{\pi \log m}} m^{-1/2}$ by Mills' ratio, independence across $i \in [m]$ gives
   $$
   \mathbb{P}\!\left(\max_{i \in [m]} |\langle a_i, x_0 \rangle|^2 \ge \|x_0\|_2^2 \log m\right)
   = 1 - \left(1 - \mathbb{P}(g^2 \ge \log m)\right)^m \longrightarrow 1 \qquad (m \to \infty).
   $$
   Hence no $\beta > 0$ satisfies the claimed bound $\le 2m^{-\beta}$ for all $m \ge 2$ (in fact, even for $m = 2$, $2 \cdot 2^{-\beta} < 2$ cannot hold simultaneously with the asymptotic limit $1$ for large $m$).
3. **Boundary case $x = 0$**: When $x = 0$, the non-strict event $\max_{i \in [m]} |\langle a_i, 0 \rangle|^2 \ge 0$ holds with probability $1$ for all $m \ge 1$, whereas $2m^{-\beta} < 1$ whenever $m > 2^{1/\beta}$.

#### Formal Counterexample and Amended Statements

In [`Papers/arxiv_2502_13263/ErrataWitness.lean`](Papers/arxiv_2502_13263/ErrataWitness.lean) and [`Papers/arxiv_2502_13263/PoissonMaxBound.lean`](Papers/arxiv_2502_13263/PoissonMaxBound.lean) (within `namespace Papers.arxiv_2502_13263`), we formalize both the counterexample and the adjusted formulation:

- **Counterexample (`ErrataWitness.lean`)**:
  - `x₀`: unit basis vector $e_0 \in \mathbb{R}^1$ (`‖x₀‖ = 1`).
  - `errata_intermediate_gaussian_max_tendsto_one`: proves that for i.i.d. $a_i \sim \mathcal{N}(0, I_1)$,
    $$
    \mathbb{P}\!\left(\max_{i \in [m]} |\langle a_i, x_0 \rangle|^2 \ge \|x_0\|_2^2 \log m\right) \longrightarrow 1 \quad \text{as } m \to \infty.
    $$
  - `errata_intermediate_gaussian_max_counterexample`: refutes the existence of any $\beta > 0$ such that the bound $\le 2m^{-\beta}$ holds for all $m \ge 2$ at $n = 1, x = x_0$.
  - `not_errata_intermediate_gaussian_max_repaired_at_zero`: shows that the non-strict inequality fails at $x = 0$ ($n = 1, m = 3, \beta = 1$).
- **Amended Intermediate Bound (`ErrataWitness.lean`)**:
  - `errata_intermediate_gaussian_max_repaired`: for every $\beta > 0$, $m \ge 1$, and $x \ne 0$, replacing the threshold $\|x\|_2^2 \log(m)$ by $2(\beta + 1)\|x\|_2^2 \log(m)$ gives
    $$
    \mathbb{P}\!\left(\max_{i \in [m]} |\langle a_i, x \rangle|^2 \ge 2(\beta + 1)\|x\|_2^2 \log m\right) \le 2m^{-\beta}.
    $$
  - `errata_intermediate_gaussian_max_repaired_strict`: proves the strict-inequality version $\mathbb{P}(\max_{i \in [m]} |\langle a_i, x \rangle|^2 > 2(\beta + 1)\|x\|_2^2 \log m) \le 2m^{-\beta}$ unconditionally for all $x \in \mathbb{R}^n$, including $x = 0$.
- **Downstream Preservation of Lemma 3 (`PoissonMaxBound.lean`)**:
  - Propagating the amended threshold $2(\beta + 1)\|x\|_2^2 \log(m)$ into the Poisson tail calculation (`poisson_max_bound_of_pos`) yields a $\forall \beta > 0$ variant: for every $\beta > 0$, $m \ge 1$, and $x \in \mathbb{R}^n$, setting $\tau = \max\{2e^2 (\beta + 1) \|x\|_2^2, \beta + 1\}$,
    $$
    \mathbb{P}\!\left(\max_{i \in [m]} y_i \ge \tau \log m\right) \le 3m^{-\beta}.
    $$
  - Moreover, `poisson_max_bound` proves the exact statement of Lemma 3 directly via the joint Poisson–Gaussian moment generating function (MGF), without relying on Eq. (6): there exists $\beta > 0$ (specifically $\beta = 1/10$) such that with the original threshold $\tau = \max\{e^2 \|x\|_2^2, \beta + 1\}$,
    $$
    \mathbb{P}\!\left(\max_{i \in [m]} y_i \ge \tau \log m\right) \le 3m^{-\beta}
    $$
    holds unconditionally for all $m \ge 1$ and $x \in \mathbb{R}^n$. All subsequent lemmas and theorems (`deviation_bound_poisson`, `recovery_guarantee_poisson`) remain valid without change.

## Source & Attribution

- **Title**: *Spectral method for low-dose Poisson and Bernoulli phase retrieval*
- **Author(s)**: Sjoerd Dirksen, Felix Krahmer, Patricia Römer, Palina Salanevich
- **Copyright**: Copyright © 2025 Sjoerd Dirksen, Felix Krahmer, Patricia Römer, Palina Salanevich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.13263 (`arXiv:2502.13263v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, and remarks in the compiled LaTeX source `spectral_method_for_poisson_and_bernoulli_PR.tex` (`arXiv:2502.13263v1`). All declarations live in `namespace Papers.arxiv_2502_13263` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

A minor constant discrepancy in an intermediate Gaussian maximum bound inside the proof of Lemma 3 (Section 3, Eq. (6), lines 451–460 of `arXiv:2502.13263v1`) is formally shown not to hold as stated via counterexample and repaired with the sharp factor `2(β + 1)` without affecting the statement of Lemma 3 or any downstream results; see `## Formalization Notes`.

## Module Overview

| Module | Mathematical Content |
|:--- |:--- |
| [`Papers/arxiv_2502_13263.lean`](Papers/arxiv_2502_13263/) | Top-level module re-exporting all formalization leaves. |
| [`Papers/arxiv_2502_13263/Models.lean`](Papers/arxiv_2502_13263/Models.lean) | Poisson and Bernoulli observation models (Eqs. (P) and (B)), spectral objective (Eqs. (1) and (2)), empirical matrix $Y$ (Eq. (3)), leading eigenvector estimator, expected matrices, and phaseless distance. |
| [`Papers/arxiv_2502_13263/ErrataWitness.lean`](Papers/arxiv_2502_13263/ErrataWitness.lean) | Counterexample disproving Section 3 Eq. (6) (lines 451–460) and sharp constant repair (`## Formalization Notes`). |
| [`Papers/arxiv_2502_13263/PoissonMaxBound.lean`](Papers/arxiv_2502_13263/PoissonMaxBound.lean) | High-probability tail bound on $\max_{i \in [m]} y_i$ for Poisson observations (Lemma 3). |
| [`Papers/arxiv_2502_13263/Expectation.lean`](Papers/arxiv_2502_13263/Expectation.lean) | Trivariate Gaussian conditioning decomposition (Lemma 1) and Gaussian exponential moment identities. |
| [`Papers/arxiv_2502_13263/ExpectedMatrix.lean`](Papers/arxiv_2502_13263/ExpectedMatrix.lean) | Exact formulas for $\mathbb{E}[Y]$ under Poisson and Bernoulli observations (Lemma 2). |
| [`Papers/arxiv_2502_13263/TruncatedMatrixBernstein.lean`](Papers/arxiv_2502_13263/TruncatedMatrixBernstein.lean) | Truncated i.i.d. matrix Bernstein concentration bound for $\|Y - \mathbb{E}[Y]\|$ on the bounded-sample event. |
| [`Papers/arxiv_2502_13263/DeviationBound.lean`](Papers/arxiv_2502_13263/DeviationBound.lean) | Operator-norm deviation bounds $\|Y - \mathbb{E}[Y]\|$ for Poisson and Bernoulli models when $m \ge n \log n$ (Lemma 4). |
| [`Papers/arxiv_2502_13263/RecoveryGuarantee.lean`](Papers/arxiv_2502_13263/RecoveryGuarantee.lean) | Main relative phaseless distance recovery bounds (Theorem 5), sampling complexity remarks (Remark 6, Eqs. (7) and (8)), and unit-dose optimality ($\alpha = 1$). |

## Source-to-Lean Correspondence

| Source Reference (`arXiv:2502.13263v1`) | Lean Declaration(s) in `Papers.arxiv_2502_13263` |
|:--- |:--- |
| Section 1, Eq. (P) (lines 130–132) | `poissonRate`, `poissonSingleKernel`, `poissonSingleLaw`, `poissonSampleLaw`, `IsPoissonPhaseRetrieval` |
| Section 1, Eq. (B) (lines 138–140) | `bernoulliProb`, `bernoulliSingleKernel`, `bernoulliSingleLaw`, `bernoulliSampleLaw`, `IsBernoulliPhaseRetrieval` |
| Section 2, Eqs. (1)–(3) (lines 157–177) | `spectralObjective`, `spectralMatrix`, `spectralObjective_eq_inner_spectralMatrix`, `leadingEigenvalue`, `IsLeadingSpectralEstimate`, `spectralEstimate`, `isLeadingSpectralEstimate_spectralEstimate` |
| Section 3, Lemma 1 (lines 211–225) | `technicalCorr`, `technicalCovMatrix`, `exists_technical_lemma_triple`, `technical_lemma` |
| Section 3, Lemma 2 (lines 269–281) | `expectedPoissonMatrix`, `expectedBernoulliMatrix`, `integral_spectralMatrix_eq_expectedPoissonMatrix`, `integral_spectralMatrix_eq_expectedBernoulliMatrix` |
| Section 3, Eq. (6) formalization note (lines 451–460) | `x₀`, `errata_intermediate_gaussian_max_tendsto_one`, `errata_intermediate_gaussian_max_counterexample`, `errata_intermediate_gaussian_max_repaired`, `errata_intermediate_gaussian_max_repaired_strict`, `not_errata_intermediate_gaussian_max_repaired_at_zero` |
| Section 3, Lemma 3 (lines 414–423) | `poissonMeasure_real_Ici_le_factorial_div`, `poisson_max_bound_of_pos`, `poisson_max_bound` |
| Section 3, Lemma 4 (lines 483–498) | `truncated_spectralMatrix_deviation_bound`, `deviation_bound_poisson`, `deviation_bound_bernoulli` |
| Section 3, Phaseless distance (line 742) | `phaselessDist`, `phaselessDist_sq_eq`, `phaselessDist_sq_eq_of_norm_eq` |
| Section 3, Theorem 5 (lines 746–762) | `phaselessDist_sq_div_norm_sq_le_poisson`, `phaselessDist_sq_div_norm_sq_le_bernoulli`, `recovery_guarantee_poisson`, `recovery_guarantee_poisson_spectralEstimate`, `recovery_guarantee_bernoulli`, `recovery_guarantee_bernoulli_spectralEstimate` |
| Section 3, Remark 6 & Eqs. (7)–(8) (lines 834–850) | `sampling_complexity_poisson`, `sampling_complexity_bernoulli` |
| Section 3, Unit-dose minimizer $\alpha = 1$ (line 852) | `bernoulli_complexity_factor_ge_twenty_seven`, `bernoulli_complexity_factor_at_one` |
