# Formalization of `arXiv:2503.11955v1`: A Generalization of Zwegers' Multivariable $\mu$-Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file documents mathematical discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2503.11955v1`, dated 2025-03-15) for G. Shibukawa and S. Tsuchimi, *"A generalization of Zwegers' multivariable $\mu$-function"*. Each discrepancy has a compiling counterexample witness on the paper's domain in `Papers/arxiv_2503_11955/Errata.lean` and a proved adjusted formulation in the formalization.

---

### 1. Definition 2 (`main.tex:403`) — Missing Factor of $2$ and Parentheses in Numerator Exponent

- **Compiled claim (`main.tex:403`)**: Definition 2 writes
  $$\hat{\mu}_N(u_0, \ldots, u_N; \alpha; \tau) := e^{\pi i (\alpha - 1) u} \sum_{n \in \mathbb{Z}^N} \frac{(e^{\pi i u_0 + \alpha\tau} q^{|n|})_\infty}{e^{-\pi i u_0} (e^{2\pi i u_0} q^{|n|})_\infty} \prod_{j=1}^N \frac{(-1)^{n_j} e^{-2\pi i n_j u_j} q^{\frac{n_j(n_j+1)}{2}}}{\vartheta(u_j; \tau)},$$
  using $(e^{\pi i u_0 + \alpha\tau} q^{|n|})_\infty$ in the numerator.
- **Note**: The numerator exponent omits a factor of $2\pi i$ on the whole sum $u_0 + \alpha\tau$, violating the specialization identity $\hat{\mu}_N(u_0, \ldots, u_N; 1; \tau) = \mu_N(u_0, \ldots, u_N; \tau)$ (eq. `(1.17)`, `main.tex:419`) as well as Theorem 5 (`main.tex:801`).
- **Counterexample (`Errata.lean`)**: `erratum_def2_literal_eq_1_17_false` evaluates both sides at $N = 1$, $u = (1/2, 1/2)$, $\alpha = 1$, $\tau = i$ (where $1/2 \notin \Lambda_i$), showing $\operatorname{Re}(\mu_1(1/2, 1/2; i)\,\vartheta(1/2; i)) = 0$ (`multiMu_half_half_I_mul_theta_re`) whereas $\operatorname{Re}(\hat{\mu}_1^{\mathrm{lit}}(1/2, 1/2; 1; i)\,\vartheta(1/2; i)) > 0$ (`multiGenMuLiteral_half_half_I_mul_theta_re_pos`).
- **Formalization**: `multiGenMu` (`Defs.lean`) uses $e^{2\pi i (u_0 + \alpha\tau)} = \mathtt{xCoord}(u_0 + \alpha\tau)$ in the numerator, restoring eq. `(1.17)` (`multiGenMu_one` in `QSeriesBasic.lean`) and Theorem 5 (`multiGenMu_eq_fMulti`).

---

### 2. Equation `(1.16)` (`main.tex:412–414`) — Second Argument $-v$ vs. $\tau - v$ and Unbound Right-Hand Variable $u_1$

- **Compiled claim (`main.tex:412–414`)**: Equation `(1.16)` states
  $$-e^{\pi i \alpha(\alpha - 1)\tau} \hat{\mu}_1(u_0 - \alpha\tau, -v; \alpha; \tau) = \mu(u_0, u_1; \alpha; \tau).$$
- **Note**: Two printing slips appear in the displayed identity: the right-hand argument prints $u_1$ in place of $v$, and the second argument of $\hat{\mu}_1$ prints $-v$ instead of $\tau - v$.
- **Counterexamples (`Errata.lean`)**:
  - `erratum_eq_1_16_literal_false` provides a counterexample to the literal equation.
  - `erratum_eq_1_16_even_u1_eq_v_false` and `erratum_eq_1_16_witness` refute the relation even after replacing $u_1$ with $v$, at $u_0 = 1/2$, $v = 1/4$, $\alpha = 1$, $\tau = i$ (all arguments off $\Lambda_i$). Using `multiGenMu_fin_one` and `multiMu_add_N_tau`, agreement at $(u_0, v, \alpha, \tau) = (1/2, 1/4, 1, i)$ forces $\lVert\mu_1(1/2, -1/4; i)\rVert < 3/20$, contradicting the direct series bound showing $\lVert\mu_1(1/2, -1/4; i)\rVert > 2 / (5 \cdot (101/100)) > 3/10$.
- **Formalization**: `multiGenMu_fin_one` (`QSeriesBasic.lean`) proves
  $$-e^{\pi i \alpha(\alpha - 1)\tau} \hat{\mu}_1(u_0 - \alpha\tau, \tau - v; \alpha; \tau) = \mu(u_0, v; \alpha; \tau).$$

---

### 3. Theorem 1, Equation `(1.20)` (`main.tex:470`) — Missing Sign $(-1)^{N+1}$ and Missing $X_N$ Factor

- **Compiled claim (`main.tex:470`)**: Theorem 1 eq. `(1.20)` writes
  $$\bigl[T_{x_0}^{N+1} - \sqrt{a}\,T_{x_0}^N + \sqrt{a^{N+2}}\,X_N T_{x_0} - \sqrt{a^{N+1}}\bigr]\hat{\mu}_N = 0.$$
- **Note**: Comparing with Proposition 1 eq. `(2.27)` (`main.tex:1050`) under the substitution $x_j = -e^{2\pi i u_j}$ (so $X_N^{\mathrm{prop}} = (-1)^{N+1} X_N$), both $X_N$ terms lack the factor $(-1)^{N+1}$ and the last term omits $X_N$ altogether.
- **Counterexample (`Errata.lean`)**: `erratum_thm1_1_20_literal_false` evaluates the discrepancy between the literal expression and the amended equation at $N = 1$, $\alpha = 1$, $\tau = i$, $u = (1/2, 1/4)$ (both coordinates outside $\Lambda_i$), obtaining $e^{-2\pi}(e^{3\pi i / 2} - 1)\hat{\mu}_1(1/2, 1/4; 1; i) \ne 0$.
- **Formalization**: `multiGenMu_qdiff_u0` (`MultivariableMu.lean`) proves the sharp identity
  $$\bigl[T_{x_0}^{N+1} - \sqrt{a}\,T_{x_0}^N + (-1)^{N+1}\sqrt{a^{N+2}}\,X_N T_{x_0} - (-1)^{N+1}\sqrt{a^{N+1}}\,X_N\bigr]\hat{\mu}_N = 0.$$

---

### 4. Lemma 2, Equation `(2.20)` (`main.tex:1000`) — Constant Term $+1$ vs. $+q$

- **Compiled claim (`main.tex:1000`)**: Equation `(2.20)` writes
  $$\bigl[(1 - a q) T_a^2 - (1 + (1 - a + a^2 x) q) T_a + 1\bigr] f_1 = 0$$
  (with $x = x_0 x_1$).
- **Note**: The constant coefficient of the $q$-difference operator is $+q$, not $+1$.
- **Counterexample (`Errata.lean`)**: `erratum_lem2_2_20_literal_false` tests $(x_0, x_1, a, q) = (1, 1, 0, 1/2)$ (where $\lVert q\rVert < 1$, $q \ne 0$, $-x_0 q^k = -(1/2)^k \ne 1$, and $x_1 \ne 0$). Subtracting the amended equation leaves $(1 - 1/2) f_1(1, 1; 0; 1/2)$, every term of which is strictly positive real, so the literal equation fails.
- **Formalization**: `fMulti_one_qdiff_6` (`QSeriesF1.lean`) proves
  $$\bigl[(1 - a q) T_a^2 - (1 + (1 - a + a^2 x_0 x_1) q) T_a + q\bigr] f_1 = 0.$$

---

### 5. Corollary 6, Equation `(4.12)` (`main.tex:1888`) — Mordell Sum Prefactor $i^{-1/2 - N}$ vs. $i^{1/2 - N}$

- **Compiled claim (`main.tex:1882–1889`)**: For even $N > 0$ and $m \in \mathbb{Z}_{>0}$, eq. `(4.12)` writes the Mordell-integral correction term with prefactor
  $$+\frac{i^{-\frac{1}{2} - N}}{2\sqrt{2m}} \sum_{j=1}^{2m} e^{\frac{\pi i (2j-1)^2}{8m}} h\left(u + \frac{2j-1}{4m} - \frac{1}{2};\, N\tau - \frac{1}{2m}\right).$$
- **Note**: Matching the $u \mapsto u + 1$ jump $\widetilde{g}_N(u + 1; \tau) + \widetilde{g}_N(u; \tau)$ (prefactor $i^{-N} / \sqrt{-2mN\tau + 1}$) against $g_N(u + 1; \tau) + g_N(u; \tau)$ (prefactor $2\sqrt{2m}\,i^{-1/2} / \sqrt{-2mN\tau + 1}$) yields $i^{-N} / (2\sqrt{2m}\,i^{-1/2}) = i^{1/2 - N} / (2\sqrt{2m})$, differing from the printed $i^{-1/2 - N}$ by a factor of $i$.
- **Counterexample (`Errata.lean`)**: `erratum_cor6_4_12_literal_false` tests $N = 2$, $m = 1$, $\tau = 1/4 + i$, $u = (1/6, 1/6, 1/6)$ (all coordinates outside $\Lambda_\tau$, $u_0 + u_1 + u_2 = 1/2$, $2\tau - 1/2 = 2i$). Agreement of literal and repaired right-hand sides forces $h(1/4; 2i) = h(3/4; 2i)$, whereas symmetrizing `ModularForm.mordellIntegral` on $\tau' = 2i$ gives
  $$h(3/4; 2i) - h(1/4; 2i) = \int_{-\infty}^{\infty} e^{-2\pi x^2} \frac{\cosh(3\pi x / 2) - \cosh(\pi x / 2)}{\cosh(\pi x)}\,dx > 0.$$
- **Formalization**: `multiMu_congr_even` (`ModularTransformations.lean`) proves eq. `(4.12)` with the prefactor $i^{\frac{1}{2} - N} / (2\sqrt{2m})$.

## Source & Attribution

- **Title**: *A generalization of Zwegers' multivariable $\mu$-function*
- **Author(s)**: G. Shibukawa, S. Tsuchimi
- **Copyright**: Copyright © 2025 G. Shibukawa, S. Tsuchimi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11955 (`arXiv:2503.11955v1`); arXiv math.CA (2025-03-15)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory provides a complete, `sorry`-free Lean 4 formalization of all 23 formal compiled items (2 definitions, 7 lemmas, 3 propositions, 5 theorems, and 6 corollaries) in `main.tex` (`arXiv:2503.11955v1`), strictly inside `namespace Papers.arxiv_2503_11955` and proved **strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Non-theorem remarks (`Remark` blocks at `main.tex:775, 1569, 2023, 2054`) and commented-out draft passages are excluded as non-claims. Five verified mathematical typos in the compiled preprint (`Definition 2`, eq. `(1.16)`, Theorem 1 eq. `(1.20)`, Lemma 2 eq. `(2.20)`, and Corollary 6 eq. `(4.12)`) are documented in `## Formalization Notes`, disproved on genuine domain carriers in `Papers/arxiv_2503_11955/Errata.lean`, and formalized in sharp amended form.

## Module Architecture

Built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`UpperHalfPlane`, `UpperHalfPlane.jacobiOddTheta`, `ModularForm.eta`, `ModularForm.mordellIntegral`, `ModularForm.zwegersR`, `ModularForm.matrixTheta`, `GaussSum.halfPeriodGaussSum`, `QCalculus.qThetaSeries`, `QCalculus.basicHypergeom`, `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`), the paper formalization consists of:

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2503_11955.lean` | Public entry umbrella re-exporting all modules below |
| `Defs.lean` | Core coordinates, matrices, $\mu$-functions, completions, $q$-Borel/$q$-Laplace, $f_N$, ${}_N\tilde{\phi}_M$ |
| `QSeriesBasic.lean` | Summability, specializations, Lemma 1, and Theorem 5 ($q$-Borel/$q$-Laplace representation) |
| `ThetaAndR.lean` | Mordell integral $h$, $\nu_{N,k}$, $\Phi_N$, Zwegers $R$, and level-$N$ decomposition (Lemmas 3–6, Prop. 2) |
| `ConnectionProblem.lean` | Appendix connection problem and properties of ${}_N\tilde{\phi}_M$ (Lemma 7, Proposition 3) |
| `QSeriesF1.lean` | Basic $f_1$ shift, inversion, and $q$-difference identities (Lemma 2, `(2.12)` and `(2.14)–(2.20)`) |
| `QSeriesF1Shift.lean` | Three-term theta/Appell cancellation proof of $f_1$ sub-shift & symmetry (Lemma 2, `(2.11)` and `(2.13)`) |
| `FMultiProperties.lean` | Multivariable $f_N(x; a; q)$ and $f_N(x; q; q)$ transformations (Proposition 1, Corollary 2) |
| `MultivariableMu.lean` | Difference/symmetry laws for $\hat{\mu}_N$, $\mu_N$, and $M_N$ (Theorem 1, Corollary 1, Theorem 2) |
| `ModularCompletion.lean` | Modular $T$- and $S$-laws for $M_N$ and modular completion $\widetilde{M}_N$ (Theorems 3–4) |
| `ModularTransformations.lean` | Congruence modular transformations for odd and even $N$ (Corollaries 3–6) |
| `Errata.lean` | Compiling counterexamples disproving all 5 verified formalization notes |

Reusable background modules placed in `PaperLib/`:

- `PaperLib/Analysis/QCalculus/QThetaSeries.lean`: analytic $\theta_q$, triple product, Riemann's 4-term theta identity.
- `PaperLib/Analysis/QCalculus/WatsonConnection.lean`: Watson's ${}_{r+1}\phi_r$ connection formula.
- `PaperLib/NumberTheory/ModularForms/MatrixTheta.lean`: multivariate positive-definite matrix theta series and $S$-inversion.
- `PaperLib/NumberTheory/ModularForms/MordellIntegral.lean`: Mordell integral $h$, Zwegers' $R$, and two-period Liouville uniqueness.

## Source-to-Lean Inventory

| Source Item (`main.tex`) | Lean Declarations (`Papers.arxiv_2503_11955`) | Status |
|:--- |:--- |:--- |
| Definition 1 (`L389-395`) | `multiMu`, `multiMu_def` (`Defs.lean`) | Faithful |
| Definition 2 (`L400-407`) | `multiGenMu`, `multiGenMu_def` (`Defs.lean`), `multiGenMu_one`, `multiGenMu_fin_one` (`QSeriesBasic.lean`) | Repaired (Formalization notes 1–2) |
| Theorem 1 (`L451-505`, `1.18`–`1.23`) | `multiGenMu_add_tau_swap`, `multiGenMu_qdiff_alpha_u0`, `multiGenMu_qdiff_u0`, `multiGenMu_sub_add_cleared`, `multiGenMu_sub_add`, `multiGenMu_perm`, `multiGenMu_neg_alpha_shift` (`MultivariableMu.lean`) | Repaired (Note 3) |
| Corollary 1 (`L514-557`, `1.24`–`1.30`) | `multiMu_add_one`, `multiMu_add_N_tau`, `multiMu_factorized_qdiff`, `multiMu_add_sub_tau`, `multiMu_neg`, `multiMu_perm`, `multiMu_sub_add` (`MultivariableMu.lean`) | Faithful |
| Theorem 2 (`L561-623`, `1.31`–`1.36`) | `vecMu`, `phiVec`, `nuShift` (`Defs.lean`), `vecMu_add_one`, `vecMu_add_tau`, `vecMu_sub_add`, `vecMu_perm`, `vecMu_sub_add_tau` (`MultivariableMu.lean`) | Faithful |
| Theorem 3 (`L626-643`, `1.37`–`1.38`) | `vecMu_T_smul`, `vecMu_S_smul`, `vecH` (`ModularCompletion.lean`) | Faithful |
| Theorem 4 (`L647-677`, `1.39`–`1.42`) | `vecR`, `vecMuCompletion` (`Defs.lean`), `vecMuCompletion_add_one`, `vecMuCompletion_add_tau`, `vecMuCompletion_T_smul`, `vecMuCompletion_S_smul` (`ModularCompletion.lean`) | Faithful |
| Lemma 1 (`L746-770`) | `qDiffSeriesOp_tildeFKSeries_eq_zero`, `qDiffFunOp_convSolFun_eq_zero` (`QSeriesBasic.lean`) | Faithful |
| Theorem 5 (`L789-817`) | `fMulti` (`Defs.lean`), `multiGenMu_eq_fMulti`, `qBorelOrder_tildeFMulti_eq`, `qLaplaceOrder_borel_eq_fMulti`, `multiGenMu_eq_qLaplaceOrder_borel`, `genMu_eq_fMulti_one` (`QSeriesBasic.lean`) | Faithful |
| Lemma 2 (`L918-1003`, `2.11`–`2.20`) | `fMulti_one_shift`, `fMulti_one_inversion`, `fMulti_one_qdiff_1`..`6` (`QSeriesF1.lean`), `fMulti_one_sub_shift`, `fMulti_one_symm` (`QSeriesF1Shift.lean`) | Repaired (Note 4) |
| Proposition 1 (`L1005-1051`, `2.21`–`2.27`) | `fMulti_eq_tsum_fMulti_one`, `fMulti_sub_shift`, `fMulti_shift_eq_shift`, `fMulti_perm`, `fMulti_inversion`, `fMulti_qdiff_a_x0`, `fMulti_qdiff_x0` (`FMultiProperties.lean`) | Faithful |
| Corollary 2 (`L1155-1195`, `2.28`–`2.33`) | `fMulti_q_eq_tsum_fMulti_one`, `fMulti_q_sub_shift`, `fMulti_q_shift_eq_shift`, `fMulti_q_perm`, `fMulti_q_inv`, `fMulti_q_shift_N` (`FMultiProperties.lean`) | Faithful |
| Lemma 3 (`L1263-1275`) | `h_add_one`, `h_add_tau`, `h_unique` (`ThetaAndR.lean`) | Faithful |
| Lemma 4 (`L1343-1364`) | `nuShift_add_one`, `nuShift_add_tau`, `nuShift_add_one_tau`, `nuShift_S_smul` (`ThetaAndR.lean`) | Faithful |
| Proposition 2 (`L1408-1442`) | `phiVec_add_one`, `phiVec_add_tau`, `phiVec_add_one_tau`, `phiVec_S_smul` (`ThetaAndR.lean`) | Faithful |
| Lemma 5 (`L1606-1630`) | `zwegersR_add_one`, `zwegersR_add_tau`, `zwegersR_add_one_tau`, `zwegersR_S_transform` (`ThetaAndR.lean`) | Faithful |
| Lemma 6 (`L1631-1638`) | `zwegersR_div_relation` (`ThetaAndR.lean`) | Faithful |
| Corollary 3 (`L1711-1731`, `4.1`–`4.2`) | `multiMuCompletion` (`Defs.lean`), `multiMuCompletion_T_pow_odd`, `multiMuCompletion_congr_odd` (`ModularTransformations.lean`) | Faithful |
| Corollary 4 (`L1757-1773`, `4.4`–`4.5`) | `multiMu_T_pow_odd`, `multiMu_congr_odd` (`ModularTransformations.lean`) | Faithful |
| Corollary 5 (`L1841-1855`, `4.8`–`4.9`) | `multiMuCompletion_T_pow_even`, `multiMuCompletion_congr_even` (`ModularTransformations.lean`) | Faithful |
| Corollary 6 (`L1873-1890`, `4.10`–`4.12`) | `multiMu_T_pow_even`, `multiMu_congr_even` (`ModularTransformations.lean`) | Repaired (Note 5) |
| Lemma 7 (`L1935-1966`) | `qLaplaceOrder_watsonAnalyticK_eq`, `qLaplaceOrder_watsonAnalytic_zero_eq_tildePhi` (`ConnectionProblem.lean`) | Faithful |
| Proposition 3 (`L2028-2046`) | `tildePhi_perm_x`, `tildePhi_perm_a`, `tildePhi_perm_b`, `tildePhi_qDiff`, `tildePhi_sub_shift` (`ConnectionProblem.lean`) | Faithful |
