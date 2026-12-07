# Quadratic Forms, Real Zeros and Echoes of the Spectral Action (`arXiv:2511.23257v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alain Connes and Walter D. van Suijlekom, *Quadratic Forms, Real Zeros
and Echoes of the Spectral Action* (`arXiv:2511.23257v1`).

## Source & Attribution

- **Title**: *Quadratic Forms, Real Zeros and Echoes of the Spectral Action*
- **Author(s)**: Alain Connes, Walter D. van Suijlekom
- **Copyright**: Copyright © 2025 Alain Connes, Walter D. van Suijlekom (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.23257 (`arXiv:2511.23257v1`, also cited as `arXiv:2511.23257`); DOI: https://doi.org/10.1007/s00220-025-05493-1; *Communications in Mathematical Physics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Source file formalized**: `Araki-final-oct25.tex`
  (`arXiv:2511.23257v1`, 2,149 compiled lines up to `\end{document}`), including all sections
  (1–7), both appendices (A and B), and all 12 figure files (`toeplitzc.png`,
  `horizontal.pdf`, `threeeigen.pdf`, `eigenvector.pdf`, `xcyc.pdf`, `convex2.pdf`,
  `realzeros.pdf`, `above.pdf`, `above2.pdf`, `condminus1.pdf`, `condminus2.pdf`,
  `condminus3.pdf`).
- **Axioms and foundations**: Every declaration in `Papers/arxiv_2511_23257/` (namespace
  `Papers.arxiv_2511_23257`) and the supporting `PaperLib` Araki expansional modules
  (`PaperLib.Analysis.OperatorIdeal.ArakiExpansional.{Basic,FunctionalCalculus,TraceClass}`) is
  proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Statement discrepancies**: Minor missing hypotheses, typographical signs/factors, and
  domain-boundary conditions in the source text are documented below under
  [Formalization Notes](#formalization-notes), accompanied by explicit counterexample theorems in
  `Papers.arxiv_2511_23257.Errata` (plus sharpness lemmas in `FiniteEven.lean`,
  `AppendixB/CaseN1.lean`, `AppendixB/ConvexityCone.lean`, and
  `AppendixB/CaseN2EvenRealZeros.lean`) and sharp repaired proofs throughout.

## Source-to-Lean Correspondence

| Paper section / item | `Araki-final-oct25.tex` | Lean module & main declarations |
| :--- | :--- | :--- |
| Sec. 1–2: Toeplitz $*$-ideal, GNS functional, Cor. 1.1, Props. 2.1–2.2, Remark 2.3 | lines 792–798, 831–910 | `ToeplitzAlgebra` (`circleStar`, `toeplitzKernelPoly`, `toeplitzQuotientBasis`); `ToeplitzGNS` (`toeplitzLaurentFunctional`, `toeplitzGnsPairing`, `toeplitzGnsShift`, `norm_eq_one_of_isRoot_toeplitzKernelPoly`, `rootMultiplicity_eq_one_of_isRoot_toeplitzKernelPoly`, `commonZeroSet_ker_vandermonde_toeplitz`, `exists_ker_isRoot_of_rank_lt`, witnesses) |
| Sec. 3: Continuous even-kernel operator (2), Thm. 3.1, Figs. `toeplitzc.png`, `horizontal.pdf` | lines 914–984 | `ContinuousKernelApprox` (`convKernelCLM`, `convIndicatorLp`, `convApproxOp`, `tendsto_convApproxOp`, `isCompactOperator_convKernelCLM`); `ContinuousKernelZeros` (`fourierIcc`, `norm_fourierIcc_sub_le`, `thmtoepcont`, `thmtoepcont_fSigma`, witnesses) |
| Sec. 4–4.2: Symmetrization (4), basis (5), Prop. 4.1, Prop. 4.2, Rem. 4.3 | lines 993–1122 | `IntervalDistributions` (`pairInterval`, `symmetrizeDist`, `basisU`, `basisULp`, `quadFormMatrix`, `quadFormTrig`, `quadFormMatrix_delta_zero`, `quadFormTrig_delta_zero`); `QuadraticForm` (`psiDist`, `quadFormMatrix_eq_psiDist`, `IsFreedomMatrix`, `existsUnique_isRealTrigPolyDist_of_isFreedomMatrix`, `deltaDeriv_zero_one_nuance`, `integral_symmetrized_convStar_mul`) |
| Sec. 4.3 & Sec. 7: Araki expansional, Fourier calculus, trace-class analyticity, Lems. 7.1–7.3, Prop. 7.5 | lines 1124–1146, 1396–1509 | `PaperLib.Analysis.OperatorIdeal.ArakiExpansional.{Basic,FunctionalCalculus,TraceClass}` (`LinearPMap.expUnitary`, `LinearPMap.arakiExpansional`, `LinearPMap.IsArakiAdmissible`, `LinearPMap.arakiFuncCalc`, `LinearPMap.IsArakiSmoothClass`, `LinearPMap.IsResolventTraceClass`, `LinearPMap.analyticAt_operatorTrace_arakiFuncCalc`); `SpectralAction` (`arakiSpectralAction_bounded`, `arakiSpectralAction_traceClass`, `iteratedTsum`, `lem_sa`, `lem_sa_zero`/`first`/`second`/`finite`, `sa_first_second_deriv_eq_sum_Q`, `prop_der_sa`); `SpectralActionWitnesses` |
| Sec. 5 & 5.1: Finite-dimensional general `D` and circle `D`, Lems. 5.1–5.3 & 5.7–5.9, Prop. 5.5 (Eq. (20)), Thm. 5.6, Prop. 5.10 | lines 1148–1362 | `FiniteGeneral` (`specActionMatrix`, `gradingMap`, `basicsGeneral`, `keyGeneral`, `mainOdd_i`/`ii_zero`/`ii_nz`, `propFinmain`, `basics_i`/`ii`, `key_i`/`ii`, `lemMain_i`/`ii`, `finmain_i`); `FiniteEven` (`fSigma`, `shannon_i`/`ii`, `finmain_ii`, `finmain_ii_one`, witnesses) |
| Sec. 6 & Intro: Infinite-dimensional Thm. 6.1, Thm. 1.2 | lines 811–815, 1363–1392 | `SpectralGapApprox` (`evenReflectLp`, `IsEvenOnInterval`, `exists_even_trig_approx`); `MainTheorem` (`quadFormMatrixCutoff`, `quadFormTrigCutoff`, `finite_approx_real_zeros`, `thm_main`, `thm_main_fSigma`); `MainTheoremWitnesses` |
| App. A: Distribution (29), Lem. A.1, Lem. A.2 (`μ = D + R`), Prop. A.3 (part (ii) specialized to continuous densities `h ∈ C([0, L])` alongside `δ_0` doubling and `δ'_0` nuance), `μ(1)`, Fact A.4, Prop. A.5(i)–(iv) | lines 1524–1694 | `AppendixA.Matrix` (`simpleDist`, `psiDist_simpleDist`, `quadFormMatrix_simpleDist`, `muEntry`, `xiFun`, `etaFun`, `dDiag`, `rEntry`, `alphaPer`); `AppendixA.SchwartzKernel` (`rKernel`, `muKernel`, `muOp`, `inner_basisULp_muOp`); `QuadraticForm` (`integral_symmetrized_convStar_mul`, `deltaDeriv_zero_one_nuance`); `IntervalDistributions` (`quadFormTrig_delta_zero`); `AppendixA.Compression` (`mu1`, `polyP1Plus`/`Minus`, `isAlgebraic_of_polyP1Plus_eq_zero`/`Minus`, `antiPeriodicBasis`, `fPlusLp`/`fMinusLp`/`gPlusLp`/`gMinusLp`, `finrank_eigenspace_muOp_max`/`min`); `AppendixA.ExtremalFourier` (`spectrum_muOp_eq`, `hPlus`/`hMinus`/`kPlus`/`kMinus` zeros) |
| App. B.1–B.2: Case `N = 1`, Prop. B.1, Lem. B.2, Prop. B.3 (convex-cone trichotomy), Figs. `threeeigen.pdf`, `eigenvector.pdf`, `xcyc.pdf`, `convex2.pdf` | lines 1695–1843 | `AppendixB.CaseN1` (`matM`, `Xfun`, `Yfun`, `IsFormN1`, `prop_simplest`, witnesses); `AppendixB.ConvexityCone` (`mu3`, `rhoEquiv`, `coneCPlus`, `halfSpaceH`, `convexity_lemma_i`–`iii`, `convexity_prop_one`–`three`, `prop_simplest_via_convexity`, `quadFormMatN1`, `prop_simplest_dist`, `prop_simplest_dist_via_convexity`, witnesses) |
| App. B.3: Case `N = 2` even & odd, Fact B.4, Eqs. (31)–(32), Figs. `realzeros.pdf`, `above.pdf`, `above2.pdf`, `condminus1–3.pdf` | lines 1844–2050 | `AppendixB.CaseN2Even` (`mu5`, `sigma5`, `alpha5`, `strictPos_mu5_of_K_iff`); `AppendixB.CaseN2EvenDisc` (`polyP5Disc`, `fEvenMinus`/`Plus`, `above_comparison`, `above2_comparison`); `AppendixB.CaseN2EvenForms` (`q4Form`, `l1Form`, `l3Form`, `positivity_impossible_mid`); `AppendixB.CaseN2EvenReduce` (`PositivityReductionEven`, `positivityReductionEven_iff`); `AppendixB.CaseN2EvenRealZeros` (`caseN2Even_ker_roots_real`, `caseN2Even_intervalFourier_roots_real`, `exists_active_caseN2Even`, counterexamples); `AppendixB.CaseN2Odd` (`proj1Mat`, `sigmaOdd`, `oddBetaIntervals`, `caseN2Odd_ker_roots_real`, `caseN2Odd_intervalFourier_roots_real`, witnesses) |

## Module Inventory

### Supporting `PaperLib` Modules

- `PaperLib/Analysis/OperatorIdeal/ArakiExpansional/Basic.lean` — Spectral unitary groups
  `e^{i t D}`, Dyson simplex terms, Duhamel Volterra identity, and cocycle semigroup law.
- `PaperLib/Analysis/OperatorIdeal/ArakiExpansional/FunctionalCalculus.lean` — Half-line
  Laplace–resolvent identities and Araki's perturbed Fourier functional calculus.
- `PaperLib/Analysis/OperatorIdeal/ArakiExpansional/TraceClass.lean` — Schatten resolvent
  factorization, trace-class convergence, real analyticity, and Taylor derivative formulas for
  $\mathcal{E}^s$ functions.

### `Papers/arxiv_2511_23257/` Modules

- `Papers/arxiv_2511_23257/ToeplitzAlgebra.lean` — Circle involution, Toeplitz kernel
  polynomials, and monomial quotient basis.
- `Papers/arxiv_2511_23257/ToeplitzGNS.lean` — Unique positive GNS functional, unitary shift,
  Corollary 1.1, Propositions 2.1–2.2, and Remark 2.3.
- `Papers/arxiv_2511_23257/ContinuousKernelApprox.lean` — Convolution integral operator `K` on
  `L²([0, L])`, Toeplitz approximants `R_N`, norm convergence, and compactness.
- `Papers/arxiv_2511_23257/ContinuousKernelZeros.lean` — Riesz projection transfer, Hurwitz
  passage, Theorem 3.1, and witnesses.
- `Papers/arxiv_2511_23257/IntervalDistributions.lean` — Interval distributions, symmetrization,
  orthonormal Fourier basis `U_n`, and quadratic form matrix (7).
- `Papers/arxiv_2511_23257/QuadraticForm.lean` — Proposition 4.1, diagonal identities,
  Proposition 4.2, Remark 4.3, and the continuous-density Proposition A.3(ii) kernel representation.
- `Papers/arxiv_2511_23257/FiniteGeneral.lean` — General finite-dimensional spectral-action matrix
  theory and circle-Dirac specialization (`finmain_i`).
- `Papers/arxiv_2511_23257/FiniteEven.lean` — Shannon sampling (Proposition 5.5), `finmain_ii`,
  and `N = 1` witnesses.
- `Papers/arxiv_2511_23257/SpectralGapApprox.lean` — Even symmetry on `[0, L]` and Rayleigh
  trigonometric approximation.
- `Papers/arxiv_2511_23257/MainTheorem.lean` — Cutoff quadratic form (`quadFormMatrixCutoff`,
  `quadFormTrigCutoff`), Theorem 6.1, and centered Theorem 1.2.
- `Papers/arxiv_2511_23257/MainTheoremWitnesses.lean` — Positive and non-simple sharpness
  witnesses for `thm_main`.
- `Papers/arxiv_2511_23257/SpectralAction.lean` — Iterated Hilbert-space trace expansion
  (`iteratedTsum`, `lem_sa`, `lem_sa_finite`, Lemmas 7.1–7.3) and Proposition 7.5.
- `Papers/arxiv_2511_23257/SpectralActionWitnesses.lean` — Concrete `N = 0` and `N = 1` witnesses
  for `lem_sa` / `lem_sa_finite` and `prop_der_sa`.
- `Papers/arxiv_2511_23257/AppendixA/Matrix.lean` — Matrix elements of `μ` (Lemma A.1), rank-4
  decomposition (Lemma A.2), and periodic convolution `α`.
- `Papers/arxiv_2511_23257/AppendixA/SchwartzKernel.lean` — Schwartz kernel `μ(x, y)` and
  integral operator `muOp` on `L²([0, 1])` (Proposition A.3(i)).
- `Papers/arxiv_2511_23257/AppendixA/Compression.lean` — Compression `μ(1)`, anti-periodic
  diagonalization, and extremal eigenspaces at `8/3` and `-8/5` (Fact A.4).
- `Papers/arxiv_2511_23257/AppendixA/ExtremalFourier.lean` — Full spectrum of `muOp` and exact
  complex zeros of `h^±` and `k^±` (Proposition A.5).
- `Papers/arxiv_2511_23257/AppendixB/CaseN1.lean` — `N = 1` explicit eigenstructure and
  Proposition B.1.
- `Papers/arxiv_2511_23257/AppendixB/ConvexityCone.lean` — Convex-cone trichotomy (Lemma B.2,
  Proposition B.3) and second proof of Proposition B.1.
- `Papers/arxiv_2511_23257/AppendixB/CaseN2Even.lean` — `5 × 5` matrix `μ`, parity block
  decomposition, kernel subspace `K(u, v, w)`, and four positivity conditions.
- `Papers/arxiv_2511_23257/AppendixB/CaseN2EvenDisc.lean` — Quartic discriminant `polyP5Disc` and
  figure comparison curves (`above.pdf`, `above2.pdf`).
- `Papers/arxiv_2511_23257/AppendixB/CaseN2EvenForms.lean` — Linear and quadratic positivity
  forms and region impossibility lemma.
- `Papers/arxiv_2511_23257/AppendixB/CaseN2EvenReduce.lean` — Exact reduction
  `positivityReductionEven_iff` and root reality.
- `Papers/arxiv_2511_23257/AppendixB/CaseN2EvenRealZeros.lean` — `N = 2` even real-zeros
  theorems, active witness `exists_active_caseN2Even`, and weak-PSD / multi-dimensional kernel
  counterexamples.
- `Papers/arxiv_2511_23257/AppendixB/CaseN2Odd.lean` — Rank-1 odd projection `P_1(β)`, angle
  intervals `condminus1–3.pdf`, Fact B.4, `N = 2` odd real-zeros theorems, and sharpness witnesses.
- `Papers/arxiv_2511_23257/Errata.lean` — Standalone counterexample theorems accompanying
  [Formalization Notes](#formalization-notes).

## Formalization Notes

Minor statement discrepancies and distributional specializations encountered in
`Araki-final-oct25.tex` (`arXiv:2511.23257v1`) are documented
below alongside compiling counterexample theorems (under standard Lean axioms: `propext`,
`Classical.choice`, `Quot.sound`) and sharp repaired statements:

1. **Theorem 1.2 vs. Remark 4.3 (`Araki-final-oct25.tex:811–815`, `1121–1122`, `arXiv:2511.23257v1`)**:
   - The informal summary in Theorem 1.2 states the quadratic form via the symmetrized
     even distribution $\tilde{\mathcal{D}}$ on $[-L, L]$, whereas line 815 points to Theorem
     6.1 and Remark 4.3 for the `[0, L]` formulation. As Remark 4.3
     observes, $\mathcal{D} = \delta'_0$ on `[0, L]` vanishes under even symmetrization on test
     functions while yielding $q_{0,0} = 2/L \neq 0$.
   - Verified in `Papers.arxiv_2511_23257.Errata.erratum1_nuance_deltaDerivZero` and
     `Papers.arxiv_2511_23257.deltaDeriv_zero_one_nuance`; `thm_main` and `thm_main_fSigma`
     define the quadratic form directly from `T` supported on `[0, L]`.

2. **Cauchy–Schwarz Bound in Proof of Theorem 3.1 (`Araki-final-oct25.tex:982`, `arXiv:2511.23257v1`)**:
   - Line 982 writes $|\widehat{\xi}(s) - \widehat{\xi}_n(s)| \le \|\xi - \xi_n\|_{L^2} \int_0^L e^{2\operatorname{Im}(s)x}\,dx$,
     omitting the square root around the second integral factor. At $L = 1/4$, $s = 0$,
     $\xi = \mathbf{1}_{[0, 1/4]}$, $\xi_n = 0$, the RHS is $1/8 < 1/4 = \text{LHS}$
     (`Papers.arxiv_2511_23257.Errata.erratum2_cauchy_schwarz_missing_sqrt`).
   - Repaired with the square-root factor in `Errata.erratum2_cauchy_schwarz_with_sqrt` and
     `Papers.arxiv_2511_23257.norm_fourierIcc_sub_le`, completing `thmtoepcont` and
     `thmtoepcont_fSigma`.

3. **Spectral Action Second-Derivative Constant and Lemma 7.3 Divided Difference (`Araki-final-oct25.tex:1143`, `1459`, `1468`, `1482`, `arXiv:2511.23257v1`)**:
   - Line 1143 includes an extra factor of $1/2$ in front of $\frac{d^2}{dt^2}\operatorname{tr} f(D + tA)|_{t=0}$,
     whereas line 1482 and Proposition 7.5 (lines 1495–1496) omit the $1/2$.
   - Line 1459 in Lemma 7.3 writes $n! \sum R_{i_1 i_2}\cdots R_{i_n i_1} f'[\lambda_{i_1}, \dots, \lambda_{i_n}]$,
     whereas line 1468 of the proof computes the $(n+1)$-node divided difference
     $n! \sum R_{i_1 i_2}\cdots R_{i_n i_1} f[\lambda_{i_1}, \dots, \lambda_{i_n}, \lambda_{i_1}]$
     (differing by a factor of $n$ on coincident nodes for $n \ge 2$).
   - Witnessed on $f(x) = x^2$ and $g(x) = e^{-x^2} \in \mathcal{E}^0$ on $H = \mathbb{C}$ in
     `Errata.erratum3_poly_spectral_action_half`, `Errata.erratum3_gaussian_spectral_action_half`,
     `Errata.erratum3_poly_lem_sa_factorial`, and `Errata.erratum3_gaussian_lem_sa_factorial`;
     repaired in `lem_sa`, `lem_sa_finite`, `lem_sa_second`, `sa_first_second_deriv_eq_sum_Q`, and
     `prop_der_sa`.

4. **Omitted Evenness and Nonzero Hypotheses in Finite-Dimensional Statements (`Araki-final-oct25.tex:1273`, `1325`, `1356`, `arXiv:2511.23257v1`)**:
   - Lemma 5.7 (line 1325) omits the diagonal evenness $a_{-i} = a_i$ (stated at
     line 1156), without which $Q\gamma = \gamma Q$ fails; Theorem 5.6 (line 1273) and
     Proposition 5.10 (line 1356) omit $\xi \neq 0$ (invoked at line 1285), without
     which the Lagrange polynomial vanishes identically.
   - Witnessed in `Papers.arxiv_2511_23257.not_comm_grading_of_a_not_even` and
     `Papers.arxiv_2511_23257.lagrangeKernelPoly_zero_I`; repaired in `basicsGeneral`, `finmain_i`,
     `finmain_ii`, and `propFinmain`.

5. **`N = 1` Eigenvector Formula `Y(c)` and Scalar-Matrix Guard in Proposition B.1 (`Araki-final-oct25.tex:1723`, `1738–1747`, `arXiv:2511.23257v1`)**:
   - Line 1723 writes $Y(c) = -\frac{-\sqrt{c^2+2c+9}-c+3}{\sqrt{c^2+2c+9}-c-3}$, which evaluates to
     $0/0$ at $c = 0$, though its continuous extension is $Y(c) = -(\sqrt{c^2+2c+9}+c+1)/2$ ($-2$ at $c = 0$).
   - Proposition B.1 (lines 1738–1747) requires $R$ not to be a scalar multiple of the
     identity matrix ($R = d \cdot I_3$, e.g. $\mathcal{D} = \frac{1}{2}\delta_0$, admits $(1,-1,1)$
     with non-real Fourier zero $2\pi i$).
   - Verified in `Errata.erratum5_simplest_scalar_counterexample` and
     `AppendixB.not_prop_simplest_of_smul_one`; repaired in `AppendixB.Yfun` (`AppendixB.Yfun_eq_frac`),
     `AppendixB.prop_simplest`, and `AppendixB.prop_simplest_via_convexity`.

6. **Case Split in Proposition B.3 (`Araki-final-oct25.tex:1836–1842`, `arXiv:2511.23257v1`)**:
   - Lines 1836–1842 split on $a > 0$ vs. $a = 0$ for $T = \mu(a, b, c) \in C_+$, whereas the third
     eigenvalue on $(1, 0, -1)$ and the half-space boundary in Lemma B.2(ii) are governed by $a - c$:
     $T = \mu(1, 2, 1) \in C_+$ has $a > 0$ and $a - c = 0$ (`Errata.erratum6_mu3_counterexample`,
     `AppendixB.convexity_prop_a_pos_counterexample`).
   - Repaired with $a - c > 0$ vs. $a - c = 0$ in `AppendixB.convexity_prop_one`,
     `convexity_prop_two`, `convexity_prop_three`, and `prop_simplest_via_convexity`.

7. **`N = 2` Real-Roots Conditions, Strict Positivity, and Odd Polynomial `Q(s)` (`Araki-final-oct25.tex:1903–2009`, `arXiv:2511.23257v1`)**:
   - Eqs. (31)–(32) (lines 1920–1927) omit nonnegativity of the quadratic
     discriminant `polyP5Disc u v w` and $u \neq 0$; $(u,v,w) = (1,-7/10,1)$ yields a non-real root
     (`Errata.erratum7a_complex_root`), repaired in `AppendixB.polyP5_roots_real_iff`.
   - Lines 1903–1909 write non-strict $\ge 0$ conditions whereas lines 1939–1963 reduce under strict
     $> 0$ ($\dim \ker \mu = 1$); under weak $\ge 0$, $T = \mu(1,-1,5/2,1,1/2)$ gives non-real root
     $2\sqrt{2}\pi i$ (`AppendixB.not_caseN2Even_of_weak_posSemidef`), repaired in
     `AppendixB.positivityReductionEven_iff`, `caseN2Even_ker_roots_real`, and
     `caseN2Even_intervalFourier_roots_real`.
   - Line 2008 drops the factor $s$ in $s \cdot Q(s)$ (`Errata.erratum7b_qPaper_missing_zero_root`),
     and line 2009 divides by $2u + v$ which vanishes at $(1, -2)$ (`Errata.erratum7b_div_zero_at_neg_two`);
     the division-free criterion $(u+2v)(2u+v) \ge 0$ is proved in `Errata.erratum7b_sharp_real_roots_iff`
     and `AppendixB.caseN2Odd_ker_roots_real`.

8. **Schwartz Kernel Representation in Proposition A.3(ii) (`Araki-final-oct25.tex:1630–1641`, `arXiv:2511.23257v1`)**:
   - Proposition A.3(ii) states informally that the Schwartz kernel of the operator associated to a
     distribution $\mathcal{D}$ on $[0, L]$ is the restriction to $x, y \in [0, L]$ of
     $\mathcal{D}(|x - y|)$, noting on line 1636 that the coefficient of $\delta_0$ must be doubled
     and verifying the integral identity on lines 1637–1640 for an even function $h$ (while
     Remark 4.3 observes that $\delta'_0$ vanishes under even symmetrization despite yielding
     $q_{0,0} = 2/L \neq 0$).
   - Accordingly, `Papers.arxiv_2511_23257.integral_symmetrized_convStar_mul` (`QuadraticForm.lean`)
     formalizes the $\mathcal{D}(|x - y|)$ kernel identity for continuous densities $h \in C([0, L])$
     matching lines 1637–1640, complemented by `quadFormTrig_delta_zero` (`IntervalDistributions.lean`)
     for the $\delta_0$ doubling (`2 ⟪f, g⟫`) on line 1636 and `deltaDeriv_zero_one_nuance`
     (`QuadraticForm.lean`) for $\delta'_0$.
