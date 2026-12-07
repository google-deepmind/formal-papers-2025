# The $2p$ Order Heisenberg–Pauli–Weyl Uncertainty Principles Related to the Offset Linear Canonical Transform (`arXiv:2507.00010v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The 2p order Heisenberg-Pauli-Weyl uncertainty principles related to the offset linear canonical transform*
- **Author(s)**: Jia-Yin Peng, Bing-Zhao Li
- **Copyright**: Copyright © 2025 Jia-Yin Peng, Bing-Zhao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.00010 (`arXiv:2507.00010v2`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This formalization verifies all definitions, identities, uncertainty inequalities, corollaries, and
analytical/numerical benchmark examples from `arXiv:2507.00010v2`
(`elsarticle-template-num-names.tex`), proved completely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Canonical carriers**: The 1D offset linear canonical transform (OLCT) is formalized on
  `M : SL(2, ℝ)` and offsets `τ, η : ℝ` (`MeasureTheory.olctKernel1D`, `MeasureTheory.olct1D`,
  `MeasureTheory.olct1DSchwartz`, `MeasureTheory.olct1DLIE`), Lebesgue spaces
  `MeasureTheory.MemLp` / `MeasureTheory.Lp ℂ 2 volume`, and Schwartz space `𝓢(ℝ, ℂ)`, building
  on `PaperLib.Analysis.LinearCanonicalTransform.Offset`,
  `PaperLib.Analysis.LinearCanonicalTransform.OffsetMoments`,
  `PaperLib.Analysis.Fourier.BochnerPlancherel`,
  `PaperLib.Analysis.Fourier.Uncertainty.HeisenbergL2`,
  `PaperLib.Analysis.Fourier.Uncertainty.HigherOrder`,
  `PaperLib.Analysis.Fourier.Uncertainty.HigherOrderInequalities`, and
  `PaperLib.Algebra.GirardWaring.Basic` alongside `TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian`.
- **Scope & statement refinements**: Every theorem is proved in both Schwartz-space (`𝓢(ℝ, ℂ)`) and
  general $C^p$ / $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ formulations with explicit integrability
  and boundary-decay hypotheses. Source statement discrepancies (including the chirp modulation in
  Theorem 2, the norm vs. square root and spatial-offset/complex-scale/weight conditions in
  Corollary 1, the SHW equality condition in Eqs. (24) and (44), and the parameter
  determinants in Examples 2–3) are documented with compiling Lean counterexamples and repaired
  theorems in [Formalization Notes](#formalization-notes).

---

## Section-to-Module Mapping

| Paper Section | Compiled Source Items | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Section 2.1 | OLCT definition (Eq. (1)), LCT/FrFT/FT reductions, Parseval | [`Preliminaries.lean`](Papers/arxiv_2507_00010/Preliminaries.lean) | `olct`, `olct_eq_integral_of_ne_zero`, `olct_eq_chirp_of_eq_zero`, `olct_lct_reduction`, `olct_frft_of_sin_ne_zero`, `olct_fourier_reduction`, `olct_parseval` |
| Section 2.2 | Identities 1–4 (Eqs. (2), (3), (5), (6), (11)) | [`Preliminaries.lean`](Papers/arxiv_2507_00010/Preliminaries.lean) | `identity1_waring`, `identity2_lagrange`, `identity3_interval_ibp`, `identity3_whole_line_ibp`, `identity3_schwartz_ibp`, `identity4_fourier_ppr` |
| Section 2.3 (Definitions) | Moments (Eqs. (12), (13), (21)), $E_{p,f}$ (Eq. (15)), Gaussian moments | [`Preliminaries.lean`](Papers/arxiv_2507_00010/Preliminaries.lean) | `weightedMoment2p`, `momentP`, `signalEnergy`, `lagrangeHpwSeries`, `lagrangeHpwSeries_eq_weightedHpwFunctional` |
| Section 2.3 (Inequalities) | FT HPW/HW/SHW (Eqs. (14), (23), (24)) | [`FourierUncertainty.lean`](Papers/arxiv_2507_00010/FourierUncertainty.lean) | `fourier_hpw_2p`, `schwartz_fourier_hpw_2p`, `fourier_hw_lp`, `fourier_shw_2p`, `schwartz_fourier_shw_2p` |
| Section 3.1 | Theorem 1 (Eq. (27)): OLCT PPR identity | [`HpwUncertainty.lean`](Papers/arxiv_2507_00010/HpwUncertainty.lean) | `olctChirp`, `olctModChirp`, `olctShiftFreq`, `olct_ppr_identity`, `olct_schwartz_ppr_identity` |
| Section 3.2 & Appendix A | Theorem 2 (Eq. (31)), Remark 1, Corollaries 1–3 (Eqs. (32), (34), (35)) | [`HpwUncertainty.lean`](Papers/arxiv_2507_00010/HpwUncertainty.lean) | `olct_hpw_2p`, `olct_schwartz_hpw_2p`, `olct_hpw_order_one`, `olct_hpw_order_one_equality`, `olct_schwartz_hpw_order_one_equality`, `olct_heisenberg_order_one`, `olct_heisenberg_order_one_unit`, `olct_hpw_2p_fourier_reduction` |
| Section 3.3 | Theorem 3 (Eq. (37)): $L^p$ OLCT HW inequality ($p \ge 2$) | [`HwShwUncertainty.lean`](Papers/arxiv_2507_00010/HwShwUncertainty.lean) | `olct_hw_lp`, `olct_schwartz_hw_lp` |
| Section 3.4 | Theorem 4 (Eq. (44)): $2p$-order OLCT SHW inequality and equality | [`HwShwUncertainty.lean`](Papers/arxiv_2507_00010/HwShwUncertainty.lean) | `olct_shw_2p`, `olct_schwartz_shw_2p`, `olct_hpw_lt_shw_of_shift_ne_zero`, `olct_shw_2p_eq_iff`, `olct_schwartz_shw_2p_eq_iff`, `olct_schwartz_shw_2p_eq_of_real_proportional`, `exists_olct_shw_2p_eq_witness` |
| Section 4 | Example 1, Table 1, Eq. (50), Figures 1–3 | [`Examples.lean`](Papers/arxiv_2507_00010/Examples.lean) | `shwComparisonDiff`, `tendsto_shwComparisonDiff_zero_right`, `strictMonoOn_shwComparisonDiff`, `tableBoundHPW_lt_tableBoundSHW`, `tableBoundSHW_eq_of_scalar_shift`, `sqrt_tableBoundHPW_add_one_lt_sqrt_tableBoundSHW`, `exampleSignal`, `exists_unit_lp_strict_chain`, `exampleShwBound_lt_sqrt_tableBoundSHW` |
| Section 3 → Section 4 | Specialization of Section 3 inequalities to Example 1 | [`ExampleBridges.lean`](Papers/arxiv_2507_00010/ExampleBridges.lean) | `exampleSignal_shwAuxShift_eq_of_ae`, `exampleSignal_lagrangeHpwSeries_eq`, `exampleSignal_shw_lower_bound_eq`, `exampleSignal_shw_bound_from_olct`, `exampleSignal_hpw_bound_from_olct`, `exampleSignal_shw_bound_from_fourier` |
| Section 4 Benchmarks | Examples 2–3 and Figures 4–5 | [`Benchmarks.lean`](Papers/arxiv_2507_00010/Benchmarks.lean) | `sl2OfTopBottom`, `sl2Ex2`, `sl2Ex3`, `example2_moments_and_bounds`, `example2_numerical_sqrt_bound`, `example3_moments_and_comparison` |
| Section 3 Counterexamples | Counterexamples for Theorem 2 (Eq. (31)), Remark 1, Corollary 1 (Eqs. (32), (34)), SHW equality (Eqs. (24), (44)) | [`ErrataCounterexamples.lean`](Papers/arxiv_2507_00010/ErrataCounterexamples.lean) | `olct_hpw_2p_unmodulated_counterexample`, `olct_remark_deriv_order_counterexample`, `olct_hpw_order_one_sqrt_counterexample`, `olct_hpw_order_one_tau_offset_counterexample`, `olct_hpw_order_one_complex_c0_counterexample`, `olct_hpw_order_one_omega_one_counterexample`, `fourier_and_olct_shw_equality_counterexample` |
| Root Export | Umbrella module re-exporting all sections | [`../arxiv_2507_00010.lean`](Papers/arxiv_2507_00010/) | `Papers.arxiv_2507_00010` |

## Formalization Notes

This section records mathematical discrepancies between the compiled LaTeX source of Jia-Yin Peng
and Bing-Zhao Li, *"The $2p$ order Heisenberg–Pauli–Weyl uncertainty principles related to the
offset linear canonical transform"*, `arXiv:2507.00010v2`
(`elsarticle-template-num-names.tex`), and the formal statements
verified in Lean 4. Every discrepancy below is accompanied by a compiling counterexample and a
repaired theorem on canonical `Mathlib` / `TauCeti` / `PaperLib` carriers.

---

### 1. Summation Index Range in Identity 2 (Eq. (3))

* **Source statement**: In Identity 2 (Eq. (3)), the cross term of $|f_\alpha^{(q)}(t)|^2$ for
  $f_\alpha(t) = e^{-i\alpha t} f(t)$ is printed as
  $2 \sum_{0 \le i \le z \le q} C_{qiz} \mathrm{Re}((-1)^{q - (i+z)/2} f^{(i)}(t)\overline{f^{(z)}(t)})$.
* **Discrepancy**: Expanding $\left|\sum_{i=0}^q \binom{q}{i}(-i\alpha)^{q-i} f^{(i)}(t)\right|^2$
  places the $i = z$ terms into the diagonal sum $\sum_{n=0}^q B_{qn}|f^{(n)}(t)|^2$, so the
  cross sum must run over the strictly upper-triangular index set $0 \le i < z \le q$ (as in
  Appendix A, Eq. (56)). Including $i = z$ duplicates the diagonal contribution.
* **Lean counterexample & repair**:
  * Counterexample: `Papers.arxiv_2507_00010.identity2_diagonal_counterexample` in
    `Papers/arxiv_2507_00010/Preliminaries.lean`, showing that for $q = 1$, $\xi_m = 1$, $f(t) = 1$,
    and $t = 0$, the left-hand side is $4\pi^2$ whereas including $i = z$ yields $12\pi^2$.
  * Repaired identity: `Papers.arxiv_2507_00010.identity2_lagrange`.

---

### 2. Sign Exponent in $I_{qn}$ and $I_{qiz}$ (Eqs. (17)–(18))

* **Source statement**: The equations defining $I_{qn}$ and $I_{qiz}$ (Eqs. (17)–(18)) in
  Subsection 2.3 print the sign factor $(-1)^{q - 2p}$.
* **Discrepancy**: Repeated integration by parts of order $p - 2q$ in Identity 3 (Eq. (6))
  and Appendix A (Eqs. (57)–(58)) produces the factor $(-1)^{p - 2q}$.
* **Lean counterexample & repair**:
  * Counterexample: `Papers.arxiv_2507_00010.lagrangeHpwSeries_sign_typo_counterexample` in
    `Papers/arxiv_2507_00010/FourierUncertainty.lean`, verifying at $p = 2, q = 1$ that
    $(-1)^{1 - 2\cdot 2} = -1 \neq 1 = (-1)^{2 - 2\cdot 1}$.
  * Repaired definitions & identity: `Papers.arxiv_2507_00010.lagrangeHpwInnerDiag`,
    `Papers.arxiv_2507_00010.lagrangeHpwInnerCross`,
    `Papers.arxiv_2507_00010.lagrangeHpwSeries`, and
    `Papers.arxiv_2507_00010.lagrangeHpwSeries_eq_weightedHpwFunctional`.

---

### 3. Chirp Modulation and Shifted Frequency Center in Theorem 2 (Eq. (31); Appendix A, Eqs. (57)–(59))

* **Source statement**: Theorem 2 (Eq. (31)) and Appendix A (Eq. (59)) write the
  right-hand side lower bound using $E_{p, f}$ evaluated on the unmodulated signal $f$ with
  frequency parameter $\alpha = 2\pi \xi_m$.
* **Discrepancy**: In Appendix A (Eqs. (56)–(58)), the derivatives and
  integrals are taken on the chirp-modulated signal $g(t) = e^{i(a/(2b))t^2} f(t)$ with effective
  frequency shift $\beta = 2\pi \sigma_m = (\xi_m - \tau)/b$, i.e.
  $E_{p, g}(\sigma_m)$ with $\sigma_m = (\xi_m - \tau)/(2\pi b)$. When $p = 1$, $|g(t)|^2 = |f(t)|^2$
  so $E_{1, g}(\sigma_m) = E_{1, f}$ identically, leaving Corollaries 1 and 2 unchanged. For
  $p \ge 2$ and $a \neq 0$, differentiating $f$ directly introduces extra chirp terms
  $(a/b) t$ that can make $|E_{p, f}|$ exceed the left-hand side.
* **Lean counterexample & repair**:
  * Counterexample: `Papers.arxiv_2507_00010.olct_hpw_2p_unmodulated_counterexample` in
    `Papers/arxiv_2507_00010/ErrataCounterexamples.lean`, taking $p = 2$,
    $(a, b, c, d, \tau, \eta) = (4, 1, -1, 0, 0, 0)$ ($\det \begin{pmatrix} 4 & 1 \\ -1 & 0 \end{pmatrix} = 1$),
    $\omega(t) = 1$, $t_m = \xi_m = 0$, and $f(t) = e^{-t^2 - 2it^2} \in \mathcal{S}(\mathbb{R}, \mathbb{C})$:
    the left-hand side equals $\sqrt{3/4}\,(\pi/2)^{1/4}$, whereas evaluating the right-hand side on
    unmodulated $f$ gives $(\sqrt{11}/2)\,(\pi/2)^{1/4} > \sqrt{3/4}\,(\pi/2)^{1/4}$.
  * Repaired theorems: `Papers.arxiv_2507_00010.olct_schwartz_hpw_2p` and
    `Papers.arxiv_2507_00010.olct_hpw_2p`.

---

### 4. Derivative Order in Remark 1 (Following Theorem 2)

* **Source statement**: Remark 1 writes
  $(\mu_{2p})_{|O_f^J(\xi)|^2} = b^{2p} \int_{\mathbb{R}} \left|\frac{\mathrm{d}^{2p}}{\mathrm{d}t^{2p}}\left(e^{-i\frac{\xi_m-\tau}{b}t} e^{i\frac{a}{2b}t^2} f(t)\right)\right|^2 \mathrm{d}t$.
* **Discrepancy**: As proved in Theorem 1 (Eq. (27)), the derivative order is $p$,
  not $2p$.
* **Lean counterexample**: `Papers.arxiv_2507_00010.olct_remark_deriv_order_counterexample` in
  `Papers/arxiv_2507_00010/ErrataCounterexamples.lean`, showing at $p = 1$,
  $M = \mathrm{Matrix.SpecialLinearGroup.fourierMatrix}$, $\tau = \eta = \xi_m = 0$, and
  $f(t) = e^{-t^2}$ that the true second moment equals $\sqrt{\pi/2}$ while the second-derivative
  integral equals $3\sqrt{\pi/2}$.

---

### 5. Lower Bound and Equality Extremal in Corollary 1 (Eqs. (32) and (34))

* **Source statement**: For $p = 1$, Eq. (32) writes
  $\sqrt{(\mu_2)_{\omega, |f(t)|^2}} \sqrt{(\mu_2)_{|O_f^J(\xi)|^2}} \ge \frac{|b|}{2} \sqrt{E_{1,f}}$,
  and Eq. (34) states that equality holds in Eq. (32) if and only if
  $f(t) = c_0 e^{-c_p(t - t_m)^2} e^{i(\frac{\xi_m}{b} t - \frac{a}{2b} t^2)}$
  with $c_0, t_m, \xi_m \in \mathbb{R}$ and $c_p \in \mathbb{R}^+$.
* **Discrepancy**:
  1. **Norm vs. square root in Eq. (32)**: Specializing Theorem 2 (Eq. (31)) to $p = 1$
     gives $\frac{|b|}{2} |E_{1,f}|$, not $\frac{|b|}{2} \sqrt{E_{1,f}}$; whenever
     $0 < E_{1,f} < 1$, we have $\sqrt{E_{1,f}} > E_{1,f} = |E_{1,f}|$.
  2. **Spatial offset $-\tau$ in Eq. (34)**: Cancellation of the linear phase in
     $g_\beta(t) = e^{-i\frac{\xi_m - \tau}{b} t} e^{i\frac{a}{2b} t^2} f(t)$ requires the linear
     exponent $\frac{\xi_m - \tau}{b} t$ rather than $\frac{\xi_m}{b} t$. When $\tau \neq 0$,
     omitting $-\tau$ leaves a residual oscillation $e^{i(\tau/b)t}$ that strictly increases
     $\int_{\mathbb{R}} |g_\beta'(t)|^2\,\mathrm{d}t$.
  3. **Complex scale $c_0 \in \mathbb{C}$ in Eq. (34)**: Multiplying a real Gaussian extremal
     by any unit-modulus complex phase (e.g. $i$) preserves equality in Eq. (32), so the exact
     extremal family requires $c_0 \in \mathbb{C}$ rather than $c_0 \in \mathbb{R}$.
  4. **Weight hypothesis $\omega = 1$ in Eq. (34)**: Corollary 1 states Eq. (34) without
     explicitly restricting $\omega(t) = 1$, whereas non-constant weights such as $\omega(t) = e^{-t}$
     can yield strict inequality on real Gaussians of the form Eq. (34).
* **Lean counterexamples & repairs**:
  * Counterexamples in `Papers/arxiv_2507_00010/ErrataCounterexamples.lean`:
    `Papers.arxiv_2507_00010.olct_hpw_order_one_sqrt_counterexample`,
    `Papers.arxiv_2507_00010.olct_hpw_order_one_tau_offset_counterexample`,
    `Papers.arxiv_2507_00010.olct_hpw_order_one_complex_c0_counterexample`, and
    `Papers.arxiv_2507_00010.olct_hpw_order_one_omega_one_counterexample`.
  * Repaired theorems in `Papers/arxiv_2507_00010/HpwUncertainty.lean`:
    `Papers.arxiv_2507_00010.olct_hpw_order_one`,
    `Papers.arxiv_2507_00010.olct_hpw_order_one_equality`, and
    `Papers.arxiv_2507_00010.olct_schwartz_hpw_order_one_equality`.

---

### 6. Unit-Norm $L^2(\mathbb{R})$ SHW Shift $A$ and Equality Realization (Eqs. (24) and (44), Example 1)

* **Source statement**: In the Fourier SHW inequality (Eq. (24)), Theorem 4 (Eq. (44)),
  and Examples 1–2, $A$ is defined by $A = \|u\|_2 x_0 - \|v\|_2 y_0$ for a unit-norm function
  $h \in L^2(\mathbb{R})$, and the text states that this choice achieves equality $Q_1 = Q_2$,
  in particular on Example 1's signal $f(t) = e^{-\frac{r}{2}t^2} e^{-i\frac{a}{2b}t^2}$ with
  $\omega(t) = e^{-rt}$ ($r > 0$).
* **Discrepancy**: Defining $A = \|u\|_2 x_0 - \|v\|_2 y_0$ from a unit-norm $h \in L^2(\mathbb{R})$
  establishes Theorem 4 as a universal lower bound $Q_2(h) \le Q_1$. Equality holds if and only
  if the underlying Cauchy–Schwarz and Gram determinant inequalities simultaneously saturate
  (`olct_shw_2p_eq_iff`, `olct_schwartz_shw_2p_eq_iff`). For Example 1's benchmark signal,
  $|u(t)| = |t| e^{-\frac{3}{2}rt^2}$ and $|v(t)| = r |t| e^{-\frac{1}{2}rt^2}$ are not
  proportional, and $x_0(h), y_0(h) > 0$ for every unit-norm $h \in L^2(\mathbb{R})$, so strict
  Cauchy–Schwarz forces $Q_2(h) < Q_1$ strictly for every unit-norm $h \in L^2(\mathbb{R})$ in
  both Eq. (24) and Eq. (44). Equality $Q_1 = Q_2$ in Figure 1(a) occurs only if $A$ is
  treated as an unconstrained real scalar $A = \pm \frac{1}{2}\sqrt{2\pi e^{r/2} G(r)}$.
* **Lean verification**:
  * Universal strict counterexample in both Eq. (24) and Eq. (44):
    `Papers.arxiv_2507_00010.fourier_and_olct_shw_equality_counterexample` in
    `Papers/arxiv_2507_00010/ErrataCounterexamples.lean`.
  * Example 1 strict chain and unconstrained scalar equality:
    `Papers.arxiv_2507_00010.exampleShwBound_lt_sqrt_tableBoundSHW`,
    `Papers.arxiv_2507_00010.exists_unit_lp_strict_chain`,
    `Papers.arxiv_2507_00010.exampleSignal_shw_lt_moment_prod`, and
    `Papers.arxiv_2507_00010.tableBoundSHW_eq_of_scalar_shift` in
    `Papers/arxiv_2507_00010/Examples.lean`.
  * General equality characterization and witness: `Papers.arxiv_2507_00010.olct_shw_2p_eq_iff`,
    `Papers.arxiv_2507_00010.olct_schwartz_shw_2p_eq_iff`,
    `Papers.arxiv_2507_00010.olct_schwartz_shw_2p_eq_of_real_proportional`, and
    `Papers.arxiv_2507_00010.exists_olct_shw_2p_eq_witness` in
    `Papers/arxiv_2507_00010/HwShwUncertainty.lean`.

---

### 7. Parameter Determinants and Scaling Factor $b$ in Examples 2 and 3

* **Source statement**: Example 2 sets $(a, b, c, d) = (0.6, 0.05, 0.5, 0.4)$ and prints
  $\sqrt{(\mu_2)_{\omega, |f|^2}} \sqrt{(\mu_2)_{|O_f^J|^2}} = 1.904493221525881$ and
  $\frac{|b|}{2}|E_{p, f}^*| = 1.904493221525881$. Example 3 considers $(a, b, c, d) = (0.6, 0.05, 0.5, 0.4)$
  and $(a, b, c, d) = (6, 0.5, 0.5, 0.4)$.
* **Discrepancy**:
  1. Unimodularity $ad - bc = 1$ fails for both printed quadruples:
     $0.6 \cdot 0.4 - 0.05 \cdot 0.5 = 0.215 \neq 1$ (requiring $c = (ad - 1)/b = -15.2$ when
     $(a, b, d) = (0.6, 0.05, 0.4)$) and $6 \cdot 0.4 - 0.5 \cdot 0.5 = 2.15 \neq 1$ (requiring
     $c = 2.8$ when $(a, b, d) = (6, 0.5, 0.4)$). Since the forward OLCT integral depends only on
     $(a, b, \tau, \eta)$, the chirp ratio $a/b = 12$ is preserved under these unimodular
     completions.
  2. For $b = 0.5$ and $r = 2$, $\sqrt{\frac{b^2}{2}\pi e^r(\frac{1}{2r} + 1)} = \sqrt{\frac{5}{32}\pi e^2} \approx 1.904493221525881$,
     whereas $b = 0.05$ yields $0.1904493221525881$.
* **Lean verification**: `Papers.arxiv_2507_00010.example2_printed_quadruple_det`,
  `Papers.arxiv_2507_00010.example3_printed_quadruple_det`,
  `Papers.arxiv_2507_00010.example2_moments_and_bounds`,
  `Papers.arxiv_2507_00010.example2_numerical_sqrt_bound`, and
  `Papers.arxiv_2507_00010.example3_moments_and_comparison` in
  `Papers/arxiv_2507_00010/Benchmarks.lean`.
