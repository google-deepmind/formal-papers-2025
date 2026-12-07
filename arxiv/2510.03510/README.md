# Generalized Rational Prony and Bernoulli Methods (`arXiv:2510.03510`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and analytical examples from *Generalized rational
Prony and Bernoulli methods* (`arXiv:2510.03510v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: Generalized rational Prony and Bernoulli methods
- **Authors / Creators**: Tamás Dózsa, Matthias Voigt, Zoltán Szabó, József Bokor, and Péter Kovács
- **Copyright**: Copyright © 2025 Tamás Dózsa, Matthias Voigt, Zoltán Szabó, József Bokor, and
  Péter Kovács (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2510.03510](https://arxiv.org/abs/2510.03510)
  (`arXiv:2510.03510v1`, submitted 2025-10-03, updated 2025-10-07; LaTeX source
  `arxiv_version.tex`).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of warranties**: The source work and this formalization are provided as-is without
  warranties of any kind (see Section 5 of CC BY 4.0).
- **Modification / adaptation notice**: The Lean 4 modules under `Papers/arxiv_2510_03510/`, the
  umbrella `Papers/arxiv_2510_03510.lean`, and this `README.md` constitute an AI-generated
  formalization adapted from the source preprint, including explicit hypotheses and repaired
  statements documented under [`## Formalization Notes`](#formalization-notes).
- **Non-endorsement**: The original authors do not endorse this formalization, its adaptations, or
  its documentation.

## Scope

- **Umbrella module**: `Papers.arxiv_2510_03510` (`Papers/arxiv_2510_03510.lean`), namespace
  `Papers.arxiv_2510_03510`.
- **Boundary of formalization**: All theoretical definitions, theorems, lemmas, and analytical
  constructions from Sections 1–5 are formalized. Numerical MATLAB experiments, plots, and empirical
  floating-point condition-number tables in Section 5 (Table 1 and Figures 1–4) are not executed in
  floating-point arithmetic; instead, the exact underlying mathematical structures (all-pass inner
  functions, $M = 200$ benchmark pole geometry, structural/asymptotic conditioning of Vandermonde
  vs. Takenaka–Malmquist triangular systems, principal-value Fourier–Laplace inversion and the
  3-pole time-delay benchmark, and finite/infinite Legendre RKHS evaluation and the
  $N = 512, M = 30$ benchmark) are proved formally.

## Module Architecture

| Module | Sections (`arxiv_version.tex`) | Mathematical Scope |
| :--- | :--- | :--- |
| `GeneralizedProny.lean` | Sections 1 & 2.1 (Theorem 2.1) | Arbitrary complex vector-space Prony signal spaces `signalSpace`, iteration operators `IsIterationOp`, admissible evaluation and sampling schemes, GOP uniqueness (`gop_unique`), Prony polynomial annihilation (`annihilation_eq`), Hankel recovery and zero-coefficient degeneracy, Vandermonde linear recovery, and classical Prony on `ℕ → ℂ` (both geometric and exponential atoms on `ℝ + i[0, 2π)`). |
| `RationalProny.lean` | Sections 1 & 2.2 (Eq. (4), Section 2.2) | Causal BIBO-stable SISO LTI systems, converse BIBO stability (`summable_norm_of_bibo_bounded`), pole modulus bound `|\lambda_k| < 1` (`mem_ball_of_summable_exponentialImpulse`), unilateral $\mathcal{Z}$-transform and convolution, rational transfer functions in `TauCeti.HardySpace` and `TauCeti.modelSpace`, repaired unit-circle contour Fourier coefficients, backward shift `S^*` difference-quotient formula, boundary mean evaluation, GROP Hankel and square/rectangular Vandermonde recovery, and a 2-pole witness. |
| `GeneralizedBernoulli.lean` | Section 3 (Theorem 3.1) | $\gamma$-dominance (`IsGammaDominant`), Takenaka–Malmquist Fourier coefficients (`tmCoeff`), $p$-periodic generalized Bernoulli ratios (`bernRatio`), repaired sharp rate `bernRate` (`gbern_rate`), classical Bernoulli specialization (`classical_bernoulli_rate`), convergence (`gbern_tendsto`), Möbius pole recovery (`bernMobiusInv`, `gbern_recover_dominant_pole`), Laguerre case, general $M$-pole dominance (`exists_blaschke_dominant_of_injective`), Blaschke deflation, and counterexample to the printed rate formula. |
| `RationalBernoulliMethods.lean` | Section 4 (Theorem 4.1, Lemma 4.2, Theorem 4.3, Theorem 4.4) | Weighted $\mathcal{Z}$-transform (`weightedZTransform`), linear reduction of general Prony problems to $H^2(\mathbb{D})$ pole finding (existence via scaling and global disk maps, explicit canonical construction), admissibility of exponential dual evaluation schemes, unique recovery of linear parameters via the upper triangular Takenaka–Malmquist system, Prony identification via generalized Bernoulli schemes, and an end-to-end 2-pole witness on `ℕ → ℂ`. |
| `AllPassConditioning.lean` | Section 5.1 | Continuous-time and discrete-time all-pass transfer functions (`contAllPass`, finite Blaschke inner multipliers, $M = 200$ benchmark), structural comparison of `vandermondeConj` and `tmTriangular`/`tmNormalizedTriangular`, and uniform pseudohyperbolic/spectral conditioning vs. Vandermonde collapse near $\mathbb{T}$ (`twoPole_tm_vs_vandermonde`, `twoPole_tm_vs_vandermonde_spectral`). |
| `TimeDelay.lean` | Section 5.2 (lines 780–885) | Continuous-time delayed transfer functions in $H^2(\mathbb{C}_+)$, Laplace transform of $h_\tau$, symmetric principal-value Fourier–Laplace inversion (`tendsto_pv_delayedTransfer`), strip injectivity of $\lambda \mapsto e^{m_0 \lambda}$, discrete sampling into $H^2(\mathbb{D})$, pole isolation via $S^*$, repaired shifted GROP Hankel recovery (`delayHardy_shifted_hankel_unique_solution`), generalized Bernoulli recovery, and the 3-pole delay benchmark. |
| `LegendreRKHS.lean` | Section 5.3 (lines 886–955) | Compact-domain RKHS Prony signals and moment evaluation, the $(N + 1)$-dimensional Legendre polynomial RKHS `LegendrePolySpace N` on `[-1, 1]` with `RKHS` instance and `OrthonormalBasis`, Christoffel–Darboux identity (`christoffelDarboux_legendre`), and the $N = 512, M = 30$ benchmark. |
| `InfiniteLegendreRKHS.lean` | Section 5.3 (weighted Legendre kernel series, lines 908–914) | Endpoint divergence of the printed series $\sum_{k=0}^\infty \frac{2k+1}{1+k^2} P_k(x) P_k(y)$ at $x = y = \pm 1$, positive-semidefiniteness (`posSemidef_weightedLegendreKernel`), and the repaired infinite-dimensional weighted Legendre RKHS `WeightedLegendreRKHS` on `[-1, 1]` containing all polynomials (instantiated on `w_k = 1 / (1 + k^3)`). |

Supporting reusable Hardy-space infrastructure used by this formalization:
- `PaperLib.Analysis.Complex.HardySpace.TakenakaMalmquist`: Takenaka–Malmquist orthonormal
  rational systems on `TauCeti.HardySpace`, finite-Blaschke model-space orthonormal bases,
  quasi-periodic shift and Möbius ratio inversion, and Szász completeness.

## Formalization Notes

Below are the mathematical statement discrepancies identified in the compiled LaTeX source of
`arXiv:2510.03510v1` (`arxiv_version.tex`, submitted 2025-10-03, updated 2025-10-07),
together with compiling Lean 4 counterexamples (satisfying all standing and local assumptions of
the paper) and repaired Lean declarations:

1. **Missing $z^{-1}$ Factor in Contour Fourier Coefficient Formula (Section 1, Eq. (4), `arxiv_version.tex:101`)**:
   - **Discrepancy**: Eq. (4) prints
     $f_n := \langle f, z^n \rangle_{H_2(\mathbb{D})} = \frac{1}{2\pi \mathrm{i}} \int_{\mathbb{T}} f(z)\overline{z^n}\,\mathrm{d}z = \sum_{k=1}^M c_k \overline{\lambda_k}^n$.
     Because $z = e^{\mathrm{i}t}$ gives $\mathrm{d}z = \mathrm{i} z\,\mathrm{d}t$, the contour
     integral requires $\frac{\mathrm{d}z}{z}$ rather than $\mathrm{d}z$; without $z^{-1}$,
     Cauchy's theorem gives $\frac{1}{2\pi\mathrm{i}}\oint_{\mathbb{T}} f(z)\,\mathrm{d}z = 0$ at
     $n = 0$ for every function holomorphic on a neighborhood of $\overline{\mathbb{D}}$, whereas
     the $0$-th Fourier coefficient of $f(z) = (1 - \frac{1}{2}z)^{-1}$ is $1$.
   - **Counterexample & Repair (`Papers/arxiv_2510_03510/RationalProny.lean`)**:
     `Papers.arxiv_2510_03510.eq_fcoeff_unrepaired_counterexample` refutes the un-weighted
     contour formula at $M = 1, \lambda_1 = 1/2, c_1 = 1, n = 0$;
     `Papers.arxiv_2510_03510.fourierCoeff_continuous_circle_eq_contour`,
     `Papers.arxiv_2510_03510.two_pi_I_inv_circleIntegral_eq_fourierCoeff`, and
     `Papers.arxiv_2510_03510.contour_rationalTransfer_eq_exponentialImpulse` restore $z^{-1}$.

2. **Spurious $(2\pi)^{-1}$ Factor in Evaluated Backward-Shift Moment Display (Section 2.2, `arxiv_version.tex:333`)**:
   - **Discrepancy**: With $\mathfrak{F} f := \frac{1}{2\pi}\int_{-\pi}^{\pi} f(e^{\mathrm{i}t})\,\mathrm{d}t$
     (Eq. (23), line 321), line 333 prints
     $\mathcal{F}_m H = \frac{1}{2\pi}\sum_{k=1}^M c_k \int_{-\pi}^{\pi} (S^*)^m r_{\lambda_k}(e^{\mathrm{i}t})\,\mathrm{d}t = \frac{1}{2\pi}\sum_{k=1}^M c_k \overline{\lambda_k}^m$,
     retaining a spurious $(2\pi)^{-1}$ after $\int_{-\pi}^{\pi} r_{\lambda_k}(e^{\mathrm{i}t})\,\mathrm{d}t = 2\pi$ cancels.
   - **Counterexample & Repair (`Papers/arxiv_2510_03510/RationalProny.lean`)**:
     `Papers.arxiv_2510_03510.line333_unrepaired_counterexample` witnesses $1 \ne (2\pi)^{-1}$ at
     $M = 1, \lambda_1 = 0, c_1 = 1, m = 0$; repaired in
     `Papers.arxiv_2510_03510.meanEval_hardyBackwardShift_pow_rationalTransfer` and
     `Papers.arxiv_2510_03510.meanEval_hardyBackwardShift_pow_rationalTransfer_eq_intervalIntegral`.

3. **Convergence Rate Formula and Index Range in Theorem 3.1 (Section 3, Eq. (33) and Eq. (34), `arxiv_version.tex:446,460`)**:
   - **Discrepancy**:
     (a) Theorem 3.1 (line 460) states that the generalized Bernoulli ratio in Eq. (34) converges at rate
     $\mathcal{O}(\beta^k)$ with $\beta := \max_{k=2,\ldots,M} |\lambda_k| / |\lambda_1|$. Under a
     $p$-periodic Takenaka–Malmquist system generated by $\boldsymbol{a} \in \mathbb{D}^p$ with
     $\gamma := B_{\boldsymbol{a}}$, the sharp geometric decay factor is
     $\beta_\gamma := \max_{j \ne 1} |B_{\boldsymbol{a}}(\lambda_j)| / |B_{\boldsymbol{a}}(\lambda_1)| < 1$.
     For $\boldsymbol{a} \ne 0$, $|\lambda_k|/|\lambda_1|$ can exceed $1$ while $\beta_\gamma < 1$,
     and even when $|\lambda_k| < |\lambda_1|$, for $p = 1, a_0 = -1/2, \lambda = (1/2, 1/10), c = (1, 1)$,
     we have $|\lambda_2|/|\lambda_1| = 1/5$ and $\beta_\gamma = 5/7$, with error bounded below by
     $\frac{20}{161}(5/7)^k \ne \mathcal{O}((1/5)^k)$.
     (b) Eq. (33) (line 446) writes $0 < n < p$, which leaves no integer $n$ when
     $p = 1$, although line 449 and Remark 3.1(b) (line 478) apply Theorem 3.1 to $p = 1$ ($n = 0$).
   - **Counterexample & Repair (`Papers/arxiv_2510_03510/GeneralizedBernoulli.lean`)**:
     `Papers.arxiv_2510_03510.gbern_rate_counterexample` and
     `Papers.arxiv_2510_03510.gbern_two_pole_witness`; repaired in
     `Papers.arxiv_2510_03510.bernIndex`, `Papers.arxiv_2510_03510.bernRate`,
     `Papers.arxiv_2510_03510.gbern_rate`, `Papers.arxiv_2510_03510.gbern_tendsto`,
     `Papers.arxiv_2510_03510.gbern_tendsto_of_two_le`, and `Papers.arxiv_2510_03510.gbern_laguerre`.

4. **Atom-Dependent Coefficient Map $\mu$ in Theorem 4.1(b) (Section 4, `arxiv_version.tex:505-566`)**:
   - **Discrepancy**: Part (a) of Theorem 4.1 writes
     $\mathcal{G} f = \sum_{k=1}^M \mu(c_k) r_{\varrho(\lambda_k)}$ with a single injective
     $\mu : \mathbb{C} \to \mathbb{C}$, while the proof of Part (b) (line 550) sets
     $\mu(c_k) := c_k \mathfrak{F}(v_{\lambda_k})$. When $\mathfrak{F}(v_{\lambda_1}) \ne \mathfrak{F}(v_{\lambda_2})$
     on equal linear parameters $c_1 = c_2 = 1$, no single atom-independent $\mu : \mathbb{C} \to \mathbb{C}$
     exists; rather, $\mu_k(c) = c \mathfrak{F}(v_{\lambda_k})$ is atom-indexed and injective for
     each $k$ whenever $\mathfrak{F}(v_{\lambda_k}) \ne 0$. (Also, line 536 defines
     $\varrho(\lambda) = \lambda / C_\Lambda$ on $\Lambda \to \mathbb{D}$ rather than globally on
     $\mathbb{C} \to \mathbb{D}$, while radial contraction gives a global map; and lines 597–615
     in the proof of Lemma 4.2 print $c_k \varphi(\lambda_k)^m$ in $E_{\mathcal{F}}$ rather than
     $\mathcal{F}_m(v_{\lambda_k}) = \varphi(\lambda_k)^m$, though Lemma 4.2 itself holds as stated.)
   - **Counterexample & Repair (`Papers/arxiv_2510_03510/RationalBernoulliMethods.lean`)**:
     `Papers.arxiv_2510_03510.ratpron_canonical_residue_depends_on_atom`; repaired in
     `Papers.arxiv_2510_03510.ratpron_exists_linearMap_scale`,
     `Papers.arxiv_2510_03510.ratpron_exists_linearMap_global_disk`,
     `Papers.arxiv_2510_03510.ratpronOpCanonical`,
     `Papers.arxiv_2510_03510.ratpronOpCanonical_sum`,
     `Papers.arxiv_2510_03510.ratpron_canonical_exists`,
     `Papers.arxiv_2510_03510.diskFunction_ratpronOpCanonical`, and
     `Papers.arxiv_2510_03510.ratpronOpCanonical_injective_and_pole_injective`.

5. **Unshifted Delay-System Hankel Systems and Prony Roots (Section 5.2, `arxiv_version.tex:848-858`)**:
   - **Discrepancy**:
     (a) The GOP and GROP $M \times M$ Hankel systems on lines 850 and 856 start at exponent
     $m + j = 0$. Since $g_0 = \mathfrak{F}(G) = 0$ (due to the constant term $-\sum_{k=1}^M \tilde{c}_k$
     in the discrete delay transfer function $G$ of Section 5.2), row $m = 0$ omits $p_0 \sum_{k=1}^M \tilde{c}_k$. Whenever
     $\sum_{k=1}^M \tilde{c}_k \ne 0$, for $M = 1$ ($c = (1), \lambda = (-1), \tau = 1, m_0 = 2$)
     the $1 \times 1$ system has no solution, and for $M \ge 2$ (including the 3-pole benchmark on
     lines 863–870), $P(z) = \prod_{k=1}^M (z - \alpha_k)$ fails row $0$. Applying GROP to $S^* G$
     (shifting the exponent by $1$) eliminates the mirror-image pole at $0$ and uniquely recovers
     $\prod_{k=1}^M (z - \alpha_k)$.
     (b) Line 852 identifies the roots of $P_{\Lambda(S^\#)}$ with $\lambda_k$ rather than the
     discrete mirror-image roots $\alpha_k = e^{m_0 \lambda_k}$ (which recover $\lambda_k$ via
     strip injectivity on $-\pi < \mathrm{Im}(m_0 \lambda_k) \le \pi$).
   - **Counterexamples & Repair (`Papers/arxiv_2510_03510/TimeDelay.lean`)**:
     `Papers.arxiv_2510_03510.delay_hankel_unrepaired_one_pole_counterexample` and
     `Papers.arxiv_2510_03510.delayBenchmark_unrepaired_hankel_counterexample`; repaired in
     `Papers.arxiv_2510_03510.hardyBackwardShift_delayHardy`,
     `Papers.arxiv_2510_03510.hardyBackwardShift_delayHardy_eq_rationalTransfer`,
     `Papers.arxiv_2510_03510.delayHardy_shifted_hankel_eq`,
     `Papers.arxiv_2510_03510.delayHardy_shifted_hankel_unique_solution`,
     `Papers.arxiv_2510_03510.delayHardy_recover_pole_of_root`, and
     `Papers.arxiv_2510_03510.delayBenchmark_shifted_hankel_unique_solution`.

6. **Endpoint Divergence of Weighted Legendre Kernel Series (Section 5.3, `arxiv_version.tex:908-913`) and Section 5.3 Notational Notes (`arxiv_version.tex:890,894,906,915,918,929`)**:
   - **Discrepancy**: The weighted Legendre kernel display in Section 5.3 (`arxiv_version.tex:911`) defines
     $K(x, y) := \sum_{k=0}^\infty \frac{2k + 1}{1 + k^2} P_k(x) P_k(y)$ on $\mathcal{X} = [-1, 1]$.
     Since $P_k(1) = 1$ and $P_k(-1) = (-1)^k$, at $(1, 1)$ and $(-1, -1)$ the summand is
     $\frac{2k + 1}{1 + k^2} \ge \frac{1}{k}$ ($k \ge 1$), so the series diverges by comparison with
     the harmonic series. Replacing $(1 + k^2)^{-1}$ by any positive weight $w_k > 0$ with
     $\sum_{k=0}^\infty w_k (2k + 1) < \infty$ (e.g. $w_k = (1 + k^3)^{-1}$) gives a pointwise
     convergent reproducing kernel on $[-1, 1]^2$ and an infinite-dimensional RKHS containing all
     polynomials. In addition, line 890 prints $K : \mathfrak{H} \times \mathfrak{H} \to \mathbb{C}$
     for $K : \mathcal{X} \times \mathcal{X} \to \mathbb{C}$, lines 894, 906, 929 mix sesquilinear
     slot order (formalized with $\mathcal{F}_m f := \langle p_m, f \rangle_{\mathfrak{H}}$), line 915
     calls $\mathrm{span}\{\pi_0, \ldots, \pi_N\}$ "$N$-dimensional" rather than $(N + 1)$-dimensional,
     and line 918 prints summation index $n = 0$ on $\pi_k$.
   - **Counterexamples & Repair (`Papers/arxiv_2510_03510/InfiniteLegendreRKHS.lean`, `Papers/arxiv_2510_03510/LegendreRKHS.lean`)**:
     `Papers.arxiv_2510_03510.not_summable_kergoodTerm_one`,
     `Papers.arxiv_2510_03510.not_summable_kergoodTerm_neg_one`,
     `Papers.arxiv_2510_03510.exists_mem_Icc_not_summable_kergoodTerm`, and
     `Papers.arxiv_2510_03510.finrank_legendrePolySpace`; repaired in
     `Papers.arxiv_2510_03510.WeightedLegendreRKHS`,
     `Papers.arxiv_2510_03510.instRKHSWeightedLegendreRKHS`,
     `Papers.arxiv_2510_03510.kernel_weightedLegendreRKHS_eq`,
     `Papers.arxiv_2510_03510.not_finiteDimensional_weightedLegendreRKHS`,
     `Papers.arxiv_2510_03510.exists_weightedLegendreRKHS_eq_poly`,
     `Papers.arxiv_2510_03510.eval_weightedLegendreRKHS_signal`,
     `Papers.arxiv_2510_03510.cubicLegendreWeight`, and
     `Papers.arxiv_2510_03510.cubicLegendre_benchmark_eval`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2510_03510
```
