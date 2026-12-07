# Formalization of *The Generalized Chernoff–Stein Lemma, Applications and Examples*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Generalized Chernoff–Stein Lemma, Applications and Examples*
- **Author(s)**: Jihad Fahs, Ibrahim Abou Faycal, Ibrahim Issa
- **Copyright**: Copyright © 2025 Jihad Fahs, Ibrahim Abou Faycal, Ibrahim Issa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.12066 (`arXiv:2501.12066v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems from the compiled manuscript (`ISIT_arxiv.tex`, `arXiv:2501.12066v2`)—covering Sections II–V and Appendices A–C—are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero custom axioms.

Four classes of statement discrepancies in `arXiv:2501.12066v2` are documented alongside compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes): (1) the unrestricted finite-$n$ / varying-$\epsilon$ CLT $\epsilon$-goodness equivalences in Sections II (`ex:TTDG`/`eq:IIDeG`, `prop:epsdeltaCG`), III, and V-B (`eq:thkolmo`), repaired asymptotically for constant $\epsilon_0 \in (0, 1)$, fixed-quantile scalings $\delta_n = c\sqrt{n}$, $c\sqrt{n/2}$, and $c B_n/\sqrt{2}$ (plus the asymptotic $\sigma_s$ limit), and strict threshold inequalities `<`; (2) the strict-feasibility upper bound in `lma:BNDS`; (3) weak-norm vs. strong $\ell^2$ operator-norm inversion in `th:asymeq` item 3; and (4) the Appendix C exponent lemma at $\tau \ge 1$ (repaired on $0 < \tau < 1$). Both `thm:GCSL` and `Theorem Gaussian-Gaussian` hold unconditionally as stated.

## Module Organization

All modules are re-exported by [`Papers/arxiv_2501_12066.lean`](Papers/arxiv_2501_12066/) (`Papers.arxiv_2501_12066`), with every declaration placed inside `namespace Papers.arxiv_2501_12066`.

| Source section | Lean module | Key formalized declarations |
| :--- | :--- | :--- |
| Section II (`sec:Typical`, `sec:typicalG`) | [`TypicalSet.lean`](Papers/arxiv_2501_12066/TypicalSet.lean) | `entropyTypicalSet`, `isEntropyGood`, `measure_entropyTypicalSet_le`, `eventually_measureReal_ge_of_isEntropyGood`, `isEntropyGood_iid_linear`, `not_eq_IIDeG_unrestricted`, `tendsto_multivariateGaussian_entropyTypicalSet_clt`, `not_prop_epsdeltaCG_unrestricted`, `isEntropyGood_gaussian_of_gt_two_mul_gaussianQ`, `forall_const_isEntropyGood_gaussian_iff_tendsto_div_sqrt` |
| Section III (`sec:KLtypical`) | [`KLTypicalSet.lean`](Papers/arxiv_2501_12066/KLTypicalSet.lean) | `klDivBase`, `klTypicalSet`, `isKLGood`, `measureReal_klTypicalSet_le`, `isKLGood.eventually_measureReal_ge`, `klDiv_pi_const`, `isKLGood_iid_linear`, `tendsto_measureReal_klTypicalSet_iid_clt`, `not_kl_iid_clt_iff_unrestricted` |
| Section IV (`sec:Main`) | [`ChernoffStein.lean`](Papers/arxiv_2501_12066/ChernoffStein.lean) | `optTypeTwoError`, `optTypeTwoErrorLe`, `lma_bnds_lower`, `lma_bnds_weak`, `lma_bnds_strict_good`, `not_lma_bnds_upper_unrestricted`, `generalized_chernoff_stein_tendsto`, `generalized_chernoff_stein_isLittleO`, `generalized_chernoff_stein_of_Ioo`, `iid_chernoff_stein` |
| Appendix A-A (`appEqSeq`) | [`AsympEquivMatrices.lean`](Papers/arxiv_2501_12066/AsympEquivMatrices.lean) | `matL2Norm`, `matWeakNorm`, `AsympEquiv`, `AsympEquivReal`, `AsympEquiv.trans`, `AsympEquiv.mul`, `AsympEquiv.inv`, `not_asymeq_inv_of_weakNorm_bound`, `tendsto_sub_eigenvalue_avg_zero_of_asympEquiv`, `tendsto_eigenvalue_avg_iff` |
| Appendix A-B (`appCovM`) | [`ToeplitzAsymptotics.lean`](Papers/arxiv_2501_12066/ToeplitzAsymptotics.lean) | `spectralDensity`, `spectralDensity_bounds_of_pos`, `approxSpectrum`, `tendstoUniformly_approxSpectrum`, `toeplitzCov`, `truncToeplitzCov`, `circulantCov`, `dotProduct_toeplitzCov_eq_integral_spectralDensity`, `posDef_toeplitzCov`, `eigenvalues_toeplitzCov_mem_Icc`, `asympEquivReal_toeplitzCov_circulantCov` |
| Appendix A-B (`le:avg`, `th:CovMatEV`), Appendix B (`appD`, `appDC`), `eq:bnsim` | [`ToeplitzSpectrum.lean`](Papers/arxiv_2501_12066/ToeplitzSpectrum.lean) | `circulantEigenvalue`, `tendsto_circulantEigenvalue_avg`, `tendsto_toeplitzCov_eigenvalue_avg`, `tendsto_toeplitzCov_eigenvalue_avg_of_pos_of_continuousOn_Ioi`, `tendsto_inv_mul_klDiv_toeplitz_white`, `equal_power_kl_limit_nonneg_and_pos_iff`, `whitenedCov`, `tendsto_whitenedCov_eigenvalue_avg`, `tendsto_inv_mul_klDiv_toeplitz_toeplitz`, `tendsto_sqrt_inv_mul_sum_sq_sub_one_whitened` |
| Section V-B (`th:kolmo`, `eq:iffcond`) | [`TriangularCLT.lean`](Papers/arxiv_2501_12066/TriangularCLT.lean) | `IsInfinitesimal`, `gnedenko_kolmogorov_iff`, `shiftedChiSqArray`, `isLindebergArray_shiftedChiSqArray`, `tendsto_cdf_sum_shiftedChiSqArray`, `tendsto_measureReal_abs_le_shiftedChiSqArray_tendsto` |
| Section V (`sec:GG`, `sec:PS`, `note:Eig`, `Theorem Gaussian-Gaussian`) | [`GaussianHypotheses.lean`](Papers/arxiv_2501_12066/GaussianHypotheses.lean) | `charpoly_whitenedCov_family`, `whiteningMatrix`, `map_diagonalize_gaussianHyp`, `measureReal_klTypicalSet_multivariateGaussian`, `gaussianHypP`, `gaussianHypQ`, `gaussianChernoffSteinRate`, `gaussianHypBn`, `tendsto_measureReal_klTypicalSet_gaussianHyp_of_tendsto_div_Bn`, `tendsto_measureReal_klTypicalSet_gaussianHyp_Bn`, `tendsto_measureReal_klTypicalSet_gaussianHyp_clt`, `isKLGood_gaussianHyp_Bn_of_lt`, `not_kl_gaussianHyp_clt_iff_unrestricted`, `theorem_gaussian_gaussian`, `theorem_gaussian_gaussian_of_pos_spectralDensity`, `theorem_gaussian_gaussian_stationary` |
| Appendix C | [`SublinearExample.lean`](Papers/arxiv_2501_12066/SublinearExample.lean) | `sublinearP`, `sublinearQ`, `klDivBase_sublinearP_sublinearQ_eq`, `tendsto_klDivBase_sublinear_div_logb_sqrt`, `isKLGood_sublinear_const`, `tendsto_neg_logb_optTypeTwoError_sublinear`, `optTypeTwoError_sublinear_eq_zero_of_one_le`, `not_sublinear_gcsl_of_one_le_tau` |

## Verification

Build the full paper formalization and verify standard Lean axioms:

```bash
lake build
lake exe axioms --module Papers.arxiv_2501_12066
```

## Formalization Notes

All references below are to the compiled LaTeX manuscript `ISIT_arxiv.tex` (`arXiv:2501.12066v2`, ignoring commented-out draft passages). Each item includes a compiling Lean counterexample on genuine mathematical carriers satisfying the standing hypotheses, together with a sharp repaired statement proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Sections II, III, and V-B, CLT $\epsilon$-Goodness Equivalences (`ISIT_arxiv.tex`, L264–278, L405–417, L549–560, L1172–1175)

- **Source statements**: Four CLT-based $\epsilon$-goodness characterizations assert an unrestricted finite-$n$ / varying-$\epsilon^{[n]}$ "if and only if" equivalence whenever the scaled CLT ratio converges to $\mathcal{N}(0, 1)$:
  1. **Section II, Example `ex:TTDG` / Eq. `eq:IIDeG` (L264–278)**: for i.i.d. $X_k \sim p_1$ with variance $\sigma^2 = \operatorname{Var}(-\log p_1(X_1)) \in (0, \infty)$, $\delta$ is $\epsilon$-good iff $\epsilon^{[n]} \ge 2 Q(\delta^{[n]} / (\sigma \sqrt{n}))$ (equivalently $\delta^{[n]} \ge \sigma \sqrt{n}\,Q^{-1}(\epsilon^{[n]}/2)$) for $n$ large enough.
  2. **Section II-A, Property `prop:epsdeltaCG` (L405–417)**: for dependent zero-mean Gaussians $p^{[n]} = \mathcal{N}(0, \Lambda_n)$, $\delta$ is $\epsilon$-good iff $\epsilon^{[n]} \ge 2 Q(\sqrt{2}\,\delta^{[n]} / \sqrt{n})$ (equivalently $\delta^{[n]} \ge \sqrt{n/2}\,Q^{-1}(\epsilon^{[n]}/2)$) for $n$ large enough.
  3. **Section III, i.i.d. KL example (L549–560)**: for i.i.d. $(p_1^n, q_1^n)$ with $\sigma^2 = \operatorname{Var}_{p_1}(\log(dp_1/dq_1)) \in (0, \infty)$, $\delta$ is $\epsilon$-good iff $\epsilon^{[n]} \ge 2 Q(\delta^{[n]} / (\sigma \sqrt{n}))$ (equivalently $\delta^{[n]} \ge \sigma \sqrt{n}\,Q^{-1}(\epsilon^{[n]}/2)$) for $n$ large enough.
  4. **Section V-B, Eq. `eq:thkolmo` (L1172–1175)**: for correlated Gaussians $\mathcal{N}(0, \Lambda_{p,n})$ vs. $\mathcal{N}(0, \Lambda_{q,n})$ with distinct spectra and $B_n = (\sum_{k=1}^n (\kappa_{n,k} - 1)^2)^{1/2}$, $\delta$ is $\epsilon$-good iff $\delta^{[n]} \ge (B_n/\sqrt{2})\,Q^{-1}(\epsilon^{[n]}/2)$ (equivalently $\epsilon^{[n]} \ge 2 Q(\sqrt{2}\,\delta^{[n]} / B_n)$) for $n$ large enough.
- **Discrepancy**: Convergence in distribution to $\mathcal{N}(0, 1)$ governs fixed-threshold quantiles (modulo boundary equality), not exponentially decaying tolerances $\epsilon^{[n]} \to 0$. In all four settings, instantiating $\delta^{[n]} = 2n$ and $\epsilon^{[n]} = 2 Q(\sqrt{8n})$ satisfies every threshold inequality identically for all $n \ge 1$ (with $\sigma = 1/\sqrt{2}$ in the i.i.d. instances and $B_n = \sqrt{n}$ in the white-spectrum Gaussian instance), yet violates $p^{[n]}(A^{[n]}) \ge 1 - \epsilon^{[n]}$ for every $n \ge 20$: in every case $p^{[n]}(A^{[n]}) = P(|\chi^2_n - n| \le 4n)$, and the $\chi^2_n$ upper tail $P(\chi^2_n > 5n)$ decays strictly slower than $2 Q(\sqrt{8n}) \le \exp(-4n)$.
- **Lean counterexamples**: [`chiSquared_Icc_four_mul_lt_one_sub_two_mul_gaussianQ`](Papers/arxiv_2501_12066/TypicalSet.lean) and [`not_eventually_gaussianQ_eight_mul_le_chiSquared`](Papers/arxiv_2501_12066/TypicalSet.lean) establish the $\chi^2_n$ upper-tail gap for all $n \ge 20$, yielding four compiling disproofs:
  - [`not_eq_IIDeG_unrestricted`](Papers/arxiv_2501_12066/TypicalSet.lean) ($X_k \sim \mathcal{N}(0, 1)$, $b = e$);
  - [`not_prop_epsdeltaCG_unrestricted`](Papers/arxiv_2501_12066/TypicalSet.lean) ($\Lambda_n = I_n$ on `EuclideanSpace ℝ (Fin n)`);
  - [`not_kl_iid_clt_iff_unrestricted`](Papers/arxiv_2501_12066/KLTypicalSet.lean) ($p_1 = \mathcal{N}(0, 2)$ vs. $q_1 = \mathcal{N}(0, 1)$, $b = e$);
  - [`not_kl_gaussianHyp_clt_iff_unrestricted`](Papers/arxiv_2501_12066/GaussianHypotheses.lean) ($K_p(d) = 2\cdot \mathbf{1}_{d=0}$, $K_q(d) = \mathbf{1}_{d=0}$, $S_p \equiv 2$, $S_q \equiv 1$).
- **Repairs**: Restrict to constant $\epsilon_0 \in (0, 1)$ with fixed-quantile scaling $\delta_n = c\sqrt{n}$ (respectively $c\sqrt{n/2}$ or $c B_n / \sqrt{2}$) and strict inequalities `<`, which characterize goodness and non-goodness away from the boundary:
  - Section II i.i.d.: [`isEntropyGood_iid_of_gt_two_mul_gaussianQ`](Papers/arxiv_2501_12066/TypicalSet.lean), [`isEntropyGood_iid_of_gaussianQInv_lt`](Papers/arxiv_2501_12066/TypicalSet.lean), [`not_isEntropyGood_iid_of_lt_two_mul_gaussianQ`](Papers/arxiv_2501_12066/TypicalSet.lean);
  - Section II-A Gaussian: [`isEntropyGood_gaussian_of_gt_two_mul_gaussianQ`](Papers/arxiv_2501_12066/TypicalSet.lean), [`isEntropyGood_gaussian_of_gaussianQInv_lt`](Papers/arxiv_2501_12066/TypicalSet.lean), [`not_isEntropyGood_gaussian_of_lt_two_mul_gaussianQ`](Papers/arxiv_2501_12066/TypicalSet.lean);
  - Section III i.i.d. KL: [`isKLGood_iid_clt_of_lt`](Papers/arxiv_2501_12066/KLTypicalSet.lean), [`isKLGood_iid_clt_erfInv`](Papers/arxiv_2501_12066/KLTypicalSet.lean), [`not_isKLGood_iid_clt_of_lt`](Papers/arxiv_2501_12066/KLTypicalSet.lean);
  - Section V-B correlated Gaussian KL: [`isKLGood_gaussianHyp_Bn_of_lt`](Papers/arxiv_2501_12066/GaussianHypotheses.lean), [`isKLGood_gaussianHyp_Bn_of_gaussianQInv_lt`](Papers/arxiv_2501_12066/GaussianHypotheses.lean), [`not_isKLGood_gaussianHyp_Bn_of_lt`](Papers/arxiv_2501_12066/GaussianHypotheses.lean) (plus $\sigma_s$-limit forms [`isKLGood_gaussianHyp_sqrt_of_lt`](Papers/arxiv_2501_12066/GaussianHypotheses.lean), [`not_isKLGood_gaussianHyp_sqrt_of_lt`](Papers/arxiv_2501_12066/GaussianHypotheses.lean)).

### 2. Section IV, Lemma `lma:BNDS` (`ISIT_arxiv.tex`, L658–680)

- **Source statement**: Lemma `lma:BNDS` defines the optimal Type-II error with strict Type-I constraint
  $$\beta^{[n]}_{\tau} = \inf_{\alpha^{[n]} < \tau} \beta^{[n]}, \qquad \alpha^{[n]} = p^{[n]}(B_p^c),$$
  and claims that for any $\tau$-good family $\gamma$ (defined in Definition `def:KLgood` via $p^{[n]}(A^{[n]}) \ge 1 - \tau$, i.e., $\alpha^{[n]} \le \tau$),
  $$\beta^{[n]}_{\tau} \le b^{-(D^{[n]} - \gamma^{[n]})}$$
  eventually in $n$.
- **Discrepancy**: In the proof (L688–693), the relative-entropy $\gamma$-typical set $A^{[n]}$ only satisfies $p^{[n]}((A^{[n]})^c) \le \tau$; equality $p^{[n]}((A^{[n]})^c) = \tau$ leaves $A^{[n]}$ outside the strict feasible set $\{\alpha^{[n]} < \tau\}$. On a discrete space where the strict constraint eliminates the support point realizing the boundary mass $\tau$, $\beta^{[n]}_{\tau}$ can strictly exceed $b^{-(D^{[n]} - \gamma^{[n]})}$ for every $n \ge 1$. (Note that Theorem `thm:GCSL` itself remains unaffected and holds unconditionally under the strict definition $\alpha^{[n]} < \tau$.)
- **Lean counterexample**: [`not_lma_bnds_upper_unrestricted`](Papers/arxiv_2501_12066/ChernoffStein.lean) takes $X_n = \mathrm{Fin}\,n \to \mathrm{Bool}$, $b = 2$, $\tau = 1/4$, $\gamma_n = \tfrac{1}{4} \log_2 45$, and measures placing weights $(3/4, 1/4)$ under $p^{[n]}$ and $(1/16, 15/16)$ under $q^{[n]}$ on two distinct sequences; here $\gamma$ is $\tau$-good with $p^{[n]}(A^{[n]}) = 3/4 = 1 - \tau$, while strict feasibility $p^{[n]}(B_p^c) < 1/4$ forces both support points into $B_p$ (so $q^{[n]}(B_p) = 1$), yielding $\beta^{[n]}_{\tau} = 1 > 2^{-(D^{[n]} - \gamma^{[n]})}$ for all $n \ge 1$.
- **Repair**: Either relax the feasible set to weak Type-I error $\alpha^{[n]} \le \tau$ (`optTypeTwoErrorLe`, [`lma_bnds_weak`](Papers/arxiv_2501_12066/ChernoffStein.lean)), or require $\gamma$ to be $\tau'$-good for some $\tau' < \tau$ ([`lma_bnds_strict_good`](Papers/arxiv_2501_12066/ChernoffStein.lean)).

### 3. Appendix A-A, Property `th:asymeq` Item 3 (`ISIT_arxiv.tex`, L1472)

- **Source statement**: Property `th:asymeq` item 3 states that if $A^{[n]} \sim B^{[n]}$ and the inverses exist and satisfy uniform *weak-norm* (normalized Frobenius norm) bounds
  $$\|(A^{[n]})^{-1}\|,\; \|(B^{[n]})^{-1}\| \le K < \infty,$$
  then $(A^{[n]})^{-1} \sim (B^{[n]})^{-1}$.
- **Discrepancy**: The weak norm $\|M\| = (n^{-1} \sum_{i,j} |M_{i,j}|^2)^{1/2}$ allows a single diagonal entry of size $O(n^{1/2})$ in $(A^{[n]})^{-1}$ and $(B^{[n]})^{-1}$ while keeping both weak norms uniformly bounded. Thus: (i) $(A^{[n]})^{-1}$ and $(B^{[n]})^{-1}$ need not satisfy the uniform strong $\ell^2$ operator-norm bound required by Definition `appEqSeq`, and (ii) $\|(A^{[n]})^{-1} - (B^{[n]})^{-1}\|$ need not converge to $0$.
- **Lean counterexample**: [`not_asymeq_inv_of_weakNorm_bound`](Papers/arxiv_2501_12066/AsympEquivMatrices.lean) takes $A_n = \mathrm{diag}(n^{-1/2}, 1, \dots, 1)$ and $B_n = \mathrm{diag}(2^{-1} n^{-1/2}, 1, \dots, 1)$; these satisfy $A_n \sim B_n$, invertibility, and $\|(A_n)^{-1}\|, \|(B_n)^{-1}\| \le 3$, yet $\|(A_n)^{-1} - (B_n)^{-1}\| = 1$ for every $n \ge 1$.
- **Repair**: Replace the weak-norm assumption on the inverses by uniform strong $\ell^2$ operator-norm bounds $\|(A_n)^{-1}\|_2, \|(B_n)^{-1}\|_2 \le K < \infty$ ([`AsympEquiv.inv`](Papers/arxiv_2501_12066/AsympEquivMatrices.lean), [`AsympEquiv.inv_eventually`](Papers/arxiv_2501_12066/AsympEquivMatrices.lean), [`AsympEquivReal.inv`](Papers/arxiv_2501_12066/AsympEquivMatrices.lean)).

### 4. Appendix C, Lemma (`ISIT_arxiv.tex`, L1835–1840)

- **Source statement**: For the unit-cube density pair $(p^{[n]}, q^{[n]})$ on $[0, 1]^n$ ($n \ge 3$) whose relative entropy grows as $D^{[n]} \sim \log \sqrt{n}$, the lemma concludes that
  $$-\log \beta^{[n]}_{\tau} = D^{[n]} + o(D^{[n]}) \qquad \text{for any } \tau > 0.$$
- **Discrepancy**: Any probability measure satisfies $p^{[n]}(B^c) \le 1$, so for $\tau > 1$ the empty set $B = \emptyset$ is feasible ($p^{[n]}(\emptyset^c) = 1 < \tau$), and for $\tau = 1$ shrinking cubes $B_k = [0, (k+2)^{-1}]^n$ satisfy $p^{[n]}(B_k^c) < 1$ and $q^{[n]}(B_k) \to 0$. Hence $\beta^{[n]}_{\tau} = 0$ for every $\tau \ge 1$ and $n \ge 3$, so $-\log \beta^{[n]}_{\tau} = +\infty \neq D^{[n]} + o(D^{[n]})$ (and under real-valued totalization $\log_b 0 = 0$, the relative error $(-\log_b \beta^{[n]}_{\tau} - D^{[n]}) / D^{[n]} = -1$ for all $n \ge 3$).
- **Lean counterexample**: [`optTypeTwoError_sublinear_eq_zero_of_one_le`](Papers/arxiv_2501_12066/SublinearExample.lean) and [`not_sublinear_gcsl_of_one_le_tau`](Papers/arxiv_2501_12066/SublinearExample.lean) prove $\beta^{[n]}_{\tau} = 0$ and the constant $-1$ relative discrepancy for every $\tau \ge 1$ and $n \ge 3$.
- **Repair**: Restrict to $0 < \tau < 1$, for which the extended Chernoff–Stein lemma [`generalized_chernoff_stein_of_Ioo`](Papers/arxiv_2501_12066/ChernoffStein.lean) yields $-\log_b \beta^{[n]}_{\tau} = D^{[n]} + o(D^{[n]})$ ([`tendsto_neg_logb_optTypeTwoError_sublinear`](Papers/arxiv_2501_12066/SublinearExample.lean), [`tendsto_neg_logb_optTypeTwoError_sublinear_div`](Papers/arxiv_2501_12066/SublinearExample.lean)).
