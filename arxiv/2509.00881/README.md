# An Elementary Proof of the Hanson–Wright Inequality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ingvar Ziemann, *"An Elementary Proof of the Hanson-Wright Inequality"* (`arXiv:2509.00881v1`).

## Formalization Notes

This section records minor discrepancies and conventions observed during the Lean 4 formalization of Ingvar Ziemann, *"An Elementary Proof of the Hanson-Wright Inequality"* (`arXiv:2509.00881v1`).

### 1. Variance normalization in Lemma 1

- **Source location**: `sections/paper.tex`, Section 2 (Lemma 1, lines 89–98) and Section 3 (Proof of Lemma 1, lines 143–151), in `arXiv:2509.00881v1`.
- **Observation**: Immediately before Lemma 1 (line 89), the paper introduces standard normal coordinates $Z_{1:n}$ by writing $G^{\mathsf{T}} \mathring{A} G = \sum_{i=1}^n \mu_i Z_i^2$ in distribution *"where $\sigma Z_{1:n}$ is equal to $G_{1:n}$ in distribution"*; since $G_{1:n} \sim \mathcal{N}(0, \sigma^2 I_n)$, this normalization sets $Z_{1:n} \sim \mathcal{N}(0, I_n)$ (with $\mu_i$ absorbing the factor $\sigma^2$, as confirmed on line 97 where $\max_{i \in [n]} \lvert\mu_i\rvert = \sigma^2 \|\mathring{A}\|_{\mathsf{op}}$ and $\sum_{i=1}^n \mu_i^2 = \sigma^4 \|\mathring{A}\|_F^2$). In the displayed statement of Lemma 1 (lines 92–95), however, $Z_{1:n}$ is written as $Z_{1:n} \sim \mathcal{N}(0, \sigma^2 I_n)$ while retaining the unit-variance domain $\lambda \in \bigl[0, \frac{1}{3 \max_{i \in [n]} \lvert\mu_i\rvert}\bigr]$ and unit-variance moment-generating identity/bound (equation (2.4)):
  $$
  \mathbf{E} \exp\!\left(\lambda \sum_{i=1}^n \mu_i Z_i^2\right)
  = \exp\!\left(-\frac{1}{2} \sum_{i=1}^n \log(1 - 2\lambda\mu_i)\right)
  \le \exp\!\left(\sum_{i=1}^n (\lambda\mu_i + 2\lambda^2\mu_i^2)\right).
  $$
  When $\sigma \ne 1$ and $Z_i \sim \mathcal{N}(0, \sigma^2)$, the moment-generating function of $\mu_i Z_i^2$ is $(1 - 2\lambda\sigma^2\mu_i)^{-1/2}$ (finite for $2\lambda\sigma^2\mu_i < 1$) rather than $(1 - 2\lambda\mu_i)^{-1/2}$. Because line 97 already absorbs $\sigma^2$ into $\mu_i$, the subsequent off-diagonal inequality (equation (2.5), line 100) and Theorem 1 are completely unaffected.
- **Counterexample in Lean**: `Papers.arxiv_2509_00881.not_chi2_mgf_le_unscaled` (`Papers/arxiv_2509_00881/AuxiliaryLemmas.lean`) instantiates $n = 1$, $\sigma = 2 > 0$, $Z_1 \sim \mathcal{N}(0, 4)$, $\mu_1 = 1$, and $\lambda = \frac{1}{9} \in \bigl[0, \frac{1}{3\lvert\mu_1\rvert}\bigr] = \bigl[0, \frac{1}{3}\bigr]$. Here $2\lambda\sigma^2\mu_1 = \frac{8}{9} < 1$, so $\exp(\lambda \mu_1 Z_1^2)$ is integrable with $\mathbf{E}[\exp(\lambda \mu_1 Z_1^2)] = (1 - \frac{8}{9})^{-1/2} = 3$, whereas the unscaled right-hand side is $\exp(\frac{1}{9} + \frac{2}{81}) = \exp(\frac{11}{81}) < 3$.
- **Formalized statements**: Both interpretations are proved in `Papers/arxiv_2509_00881/AuxiliaryLemmas.lean`:
  1. `Papers.arxiv_2509_00881.chi2_mgf_le_unit` (and `chi2_mgf_le_unit_of_le_inv`): for $Z_i \sim \mathcal{N}(0, 1)$ and $3\lvert\mu_i\rvert\lambda \le 1$, $\mathbf{E}\exp(\lambda \sum_i \mu_i Z_i^2) \le \exp(\sum_i (\lambda\mu_i + 2\lambda^2\mu_i^2))$.
  2. `Papers.arxiv_2509_00881.chi2_mgf_le`: for $Z_i \sim \mathcal{N}(0, \sigma^2)$ and $3\lvert\mu_i\rvert\sigma^2\lambda \le 1$, $\mathbf{E}\exp(\lambda \sum_i \mu_i Z_i^2) \le \exp(\sum_i (\lambda\sigma^2\mu_i + 2\lambda^2\sigma^4\mu_i^2))$.

### 2. Two-sided parameter domain in Lemma 2 and equation (2.7)

- **Source location**: `sections/paper.tex`, Section 2 (Lemma 2, equation (2.6), lines 103–109, and equation (2.7), lines 110–118), in `arXiv:2509.00881v1`.
- **Observation**: Lemma 2 states the centered squared sub-Gaussian MGF bound $\mathbf{E}\exp(\lambda(X^2 - \mathbf{E}X^2)) \le \exp(10\lambda^2\sigma^4)$ for nonnegative $\lambda \le \frac{1}{4\sigma^2}$, whereas equation (2.7) applies it to $\lambda a_{ii}$ for arbitrary real diagonal entries $a_{ii}$ (which may be negative) on $\{\lambda : \max_i \lvert 4\lambda a_{ii}\rvert \sigma^2 < 1\}$.
- **Formalized statements**: `Papers.arxiv_2509_00881.centered_sq_mgf_le_of_abs_le` (`Papers/arxiv_2509_00881/AuxiliaryLemmas.lean`) proves the two-sided bound for all real $\lambda$ satisfying $4\sigma^2\lvert\lambda\rvert \le 1$ with the same constant $10$, directly justifying both Lemma 2 (`centered_sq_mgf_le`, `centered_sq_mgf_le_of_le_inv`) and equation (2.7) (`diag_quadForm_mgf_le`).

## Source & Attribution

- **Title**: *An Elementary Proof of the Hanson-Wright Inequality*
- **Author(s)**: Ingvar Ziemann
- **Copyright**: Copyright © 2025 Ingvar Ziemann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.00881 (`arXiv:2509.00881v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, and numbered calculation in the preprint (`arXiv:2509.00881v1`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero conditional conjecture hypotheses.

In keeping with Mathlib generality, the main results are proved for arbitrary finite index types `[Fintype ι]` and mutually independent (not necessarily identically distributed) centered $\sigma^2$-sub-Gaussian coordinates (`ProbabilityTheory.HasSubgaussianMGF`), together with explicit `Fin n` specializations in vector-matrix form $X^{\mathsf{T}} M X$.

## Mathematical Overview & Module Mapping

The paper establishes exponential moment and two-regime tail concentration inequalities for quadratic forms $X^{\mathsf{T}} M X - \mathbf{E}[X^{\mathsf{T}} M X]$ of independent $\sigma^2$-sub-Gaussian random variables without invoking Bourgain's convex decoupling inequality. After symmetrizing $A = \frac{1}{2}(M + M^{\mathsf{T}})$ and splitting $A$ into its diagonal part $A - \mathring{A}$ and hollow (zero-diagonal) part $\mathring{A}$, the hollow quadratic form is compared coordinate-by-coordinate against an independent Gaussian quadratic form $G^{\mathsf{T}} \mathring{A} G$ via Fubini/Tonelli conditioning, evaluated by orthogonal diagonalization of $\mathring{A}$, and combined with a centered squared sub-Gaussian moment-generating bound via the Cauchy–Schwarz inequality.

| Paper Section (`sections/paper.tex`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2509_00881`) |
|:--- |:--- |:--- |
| §1 Setup, symmetrization (eq. (1.3)), and hollow splitting (eq. (1.4)) | `Papers/arxiv_2509_00881/AuxiliaryLemmas.lean` | `symPart`, `IsDiagFree`, `frobeniusNormSq`, `frobeniusNormSq_eq_frobenius_norm_sq`, `quadForm_symPart`, `quadForm_offDiagPart_eq_two_mul_sum_lt`, `quadForm_eq_sum_diag_add_two_mul_sum_lt`, `l2_opNorm_symPart_le`, `l2_opNorm_sub_offDiagPart_le`, `l2_opNorm_offDiagPart_le_two_mul`, `frobeniusNormSq_sub_offDiagPart_add_offDiagPart` |
| §2 Coordinatewise martingale-tower Gaussian comparison `(†)` to `(‡)` (eqs. (2.1)–(2.3)) | `Papers/arxiv_2509_00881/MartingaleComparison.lean` | `single_coord_bilinear_lintegral_le`, `block_hollow_mgf_le`, `hybridMeasure`, `hollow_hybrid_step_lintegral_le`, `lintegral_exp_quadForm_hollow_le_gaussian`, `lintegral_exp_quadForm_offDiag_le_gaussian`, `mgf_quadForm_offDiag_le_gaussian`, `mgf_two_mul_sum_lt_le_gaussian` |
| §2 & §3 Auxiliary Lemmas: Gaussian $\chi^2$ MGF (Lemma 1, eq. (2.4)) and centered-square MGF (Lemma 2, eqs. (2.6)–(2.7)) | `Papers/arxiv_2509_00881/AuxiliaryLemmas.lean` | `chi2_mgf_le_unit`, `chi2_mgf_le_unit_of_le_inv`, `chi2_mgf_le`, `gaussian_quadForm_mgf_le`, `gaussian_offDiag_quadForm_mgf_le`, `not_chi2_mgf_le_unscaled`, `centered_sq_mgf_le_of_abs_le`, `centered_sq_mgf_le`, `centered_sq_mgf_le_of_le_inv`, `diag_quadForm_mgf_le` |
| §1 & §2 Off-diagonal MGF (eq. (2.5)), Cauchy–Schwarz synthesis (eq. (2.8)), and Theorem 1 (eqs. (1.1)–(1.2)) | `Papers/arxiv_2509_00881/HansonWright.lean` | `offDiag_quadForm_mgf_le`, `offDiag_quadForm_mgf_le_of_le_inv`, `hansonWrightC1`, `hansonWrightC2`, `hansonWright_mgf_le`, `hansonWright_mgf_le_Ico`, `hansonWright_mgf_le_of_isDiagFree`, `hansonWright_mgf_le_general`, `hansonWright_tail_le`, `hansonWright_tail_le_of_isDiagFree`, `hansonWright_tail_le_general`, `hansonWright_mgf_le_fin`, `hansonWright_tail_le_fin`, `exists_intended_domain_hansonWright_witness` |
| Top-level re-export | `Papers/arxiv_2509_00881.lean` | Exports all modules above |

## Statement Notes

See [Formalization Notes](#formalization-notes) for a minor typographical note regarding the variance normalization $Z_{1:n} \sim \mathcal{N}(0, I_n)$ versus $\mathcal{N}(0, \sigma^2 I_n)$ in Lemma 1 (equation (2.4)), which leaves the downstream off-diagonal bound (equation (2.5)) and Theorem 1 unaffected. In Lemma 2 (equation (2.6)), both the stated nonnegative regime $0 \le \lambda \le \frac{1}{4\sigma^2}$ (`centered_sq_mgf_le`) and the symmetric two-sided regime $4 \sigma^2 \lvert\lambda\rvert \le 1$ (`centered_sq_mgf_le_of_abs_le`) needed when diagonal entries $a_{ii}$ have arbitrary signs in equation (2.7) are proved with the paper's constant $10$.
