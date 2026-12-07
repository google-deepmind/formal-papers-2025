# Clustered Eigenvalue Problem for Glassy State Relaxation and Its Inverse Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2509.16714v1` (`arXiv:2509.16714v1`) inside
`namespace Papers.arxiv_2509_16714`.

## Formalization Notes

# Statement Discrepancies and Formalization Notes (`arXiv:2509.16714v1`)

This document records minor statement discrepancies and typographical notes observed in the compiled
source `Loreti_problem_submitted_version.tex` (`arXiv:2509.16714v1` /
`arXiv:2509.16714v1`, DOI: `https://doi.org/10.1137/25m1767315`) during Lean 4 formalization,
together with the corresponding formal repairs and counterexamples verified under standard Lean
axioms in `namespace Papers.arxiv_2509_16714`.

## Source & Attribution

- **Title**: *Clustered Eigenvalue Problem for Glassy State Relaxation and Its Inverse Problem*
- **Author(s)**: Shuli Chen, Maarten V. de Hoop, Youjun Deng, Ching-Lung Lin, Gen Nakamura
- **Copyright**: Copyright © 2026 Shuli Chen, Maarten V. de Hoop, Youjun Deng, Ching-Lung Lin, Gen Nakamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.16714 (`arXiv:2509.16714v1` / `arXiv:2509.16714v1`); DOI: https://doi.org/10.1137/25m1767315; SIAM Journal on Applied Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, remarks, benchmark examples, and the inverse theorem in the compiled TeX
source `Loreti_problem_submitted_version.tex` are formalized and
verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
external megatheorem axioms and zero open-conjecture hypotheses. Polynomial root-interlacing steps
in Section 3 build on `PaperLib.Analysis.Interlacing.Basic` and
`PaperLib.Analysis.Interlacing.Obreschkoff` (also proved under standard Lean axioms). Background
contextual remarks in Sections 1 and 8 referencing numerical Prony-fitting literature and
multi-dimensional Lipschitz domain eigenfunction expansions are non-theorem motivation in the source
paper; minor statement boundary cases in Lemmas 3.2, 4.1, 4.2, and 4.3 are documented with formal
counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Source section | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Sections 1–2 (`\eqref{s_ exp_func}`–`\eqref{2.13}`) | `Papers/arxiv_2509_16714/Basic.lean` | `stretchedRelaxation`, `pronySeries`, `pronyZeroModulus`, `pronyMemoryIntegral`, Volterra integration by parts (`prony_volterra_ibp`, `prony_volterra_ibp_eq_motion1`), equations-of-motion and memory-ODE equivalence (`ebm_motion1_eq_motion2`, `ebm_pde_motion1_iff_motion2`, `hasDerivAt_pronyMemoryIntegral`, `ebm_quasistatic_system_iff`), Sturm–Liouville spatial eigenpairs on $(0, \pi/2)$ (`isEbmSpatialEigenpair_ebmSpatialMode`), augmented PDE operator `ebmAugmentedOp`, limit and characteristic polynomials `ebmLimitPoly` and `ebmCharPoly`, reduced $(N+2) \times (N+2)$ matrix `ebmReducedMatrix`, Schur-complement characteristic polynomial (`charpoly_ebmReducedMatrix_eq_C_mul_ebmCharPoly`), spectral equivalence (`exists_eigenvector_ebmReducedMatrix_iff`, `ebmAugmentedOp_ebmSpatialEigenfunction`, `contDiff_ebmSpatialEigenfunction`), and quasi-static characteristic polynomial equivalence (`exists_quasistatic_mode_iff_aeval_ebmLimitPoly_eq_zero`) |
| Section 3 | `Papers/arxiv_2509_16714/CharacteristicRoots.lean` | Rational secular functions `ebmLimitSecularFun` and `ebmCharSecularFun`, Brändén interlacing (`brandenInterlaces_pronyLinearProd_ebmLimitPoly`), simple descending limit roots `ebmLimitRoot`, modulus representations (`sum_div_ebmLimitRoot_add_eq`, `eq_sum_div_sum_ebmLimitRoot_add`), $D \gtrless h$ top-root trichotomy, mode-$k$ real roots `ebmCharRealRoot`, residual quadratic `ebmCharResidualQuad`, degree-$N$ Vieta identity (`ebmCharQuadConst_add_vieta_eq`), vertical root strips `ebmRootStrip` and `ebmClosedRootStrip`, complex root decomposition (`exists_ebmCharPoly_complex_roots`), and boundary counterexamples |
| Sections 4 & 6 (`\label{lem5.1}`–`\label{lem5.3}`, `\eqref{dist_ev}`, `\label{exm_1}`–`\label{exm_3}`) | `Papers/arxiv_2509_16714/Asymptotics.lean` | Canonical imaginary part `ebmCharImagPart`, all-$k$ monotonicity $a_j^k \le a_j$ and strictness criterion $a_j^k < a_j \iff a_j \neq 0$ (`ebmCharRealRoot_lt_ebmLimitRoot_iff`), $k \to \infty$ limits (`tendsto_ebmCharRealRoot`, `tendsto_ebmCharRealPart`), asymptotic localization (`exists_ebm_asymptotic_threshold`), $O(k^{-2})$ and $O((2k-1)^{-1})$ convergence rates (`exists_ebm_convergence_rates`), adjacent-mode spacing (`exists_ebm_adjacent_mode_bounds`, `ebm_adjacent_mode_bounds`), asymptotic bare-set inverse uniqueness (`exists_ebmEigenvalueSet_asymptotic_unique`), general $h = 1$ benchmark results for arbitrary positive couplings (`ebm_benchmark_trichotomy_of_modulus_one`, `ebm_benchmark_asymptotics_of_modulus_one`, `ebm_benchmark_five_of_modulus_one`, `ebm_benchmark_nine_of_modulus_one`), and uniform-weight $N = 5, 9$ benchmark specializations at $D \in \{1/2, 1, 5\}$ (`ebm_benchmark_trichotomy`, `ebm_benchmark_five`, `ebm_benchmark_nine`, `ebm_benchmark_eigenvalueSet_unique`) |
| Section 5 (`\eqref{f_lambda}`) | `Papers/arxiv_2509_16714/ExplicitSeparation.lean` | Perturbation polynomial `ebmPerturbPoly`, coupling extrema `ebmMaxCoupling` and `ebmMinCoupling`, adjacent rate gap `ebmMinRateGap`, separation radius `ebmSepRadius`, top limit-root bound $a_1 \le N B / D$ (`ebmLimitRoot_zero_le_maxCoupling_div`), rate-neighborhood lower bound $|P_N(\lambda)| \ge b r^{N-1}/2$ (`abs_eval_ebmLimitPoly_ge_of_mem_rate_nhd`), and pairwise root separation $|a_i - a_j| \ge 2\mu$ (`abs_ebmLimitRoot_sub_ge_two_mul_ebmSepRadius`) |
| Section 5 | `Papers/arxiv_2509_16714/ExplicitBounds.lean` | Explicit outer bound `ebmOuterBound`, root-isolation radius `ebmRootRadius`, derivative constant `ebmDerivLowerConst`, off-ball value constant `ebmValLowerConst`, strict ball disjointness $\delta < (a_i - a_j)/2$ (`ebmRootRadius_lt_half_root_gap`), and uniform lower bounds $|P_N'| \ge 2\epsilon$ and $|P_N| \ge 2m$ (`ebm_explicit_limit_bounds`) |
| Section 5 (`\label{lem6.4}`, explicit `\label{lem5.1}`) | `Papers/arxiv_2509_16714/ExplicitThreshold.lean` | Explicit mode threshold `ebmExplicitThreshold`, polynomial and derivative bounds on `ebmPerturbPoly` (`abs_eval_ebmPerturbPoly_and_derivative_le`), uniform mode-$k$ perturbation bounds (`ebm_explicit_perturbation_bounds`), complete Rouché/Rolle root localization for all $k \ge k_0$ (`ebm_explicit_threshold_realization`), and explicit benchmark bare-set uniqueness (`ebm_benchmark_explicit_threshold_unique`) |
| Section 7 (`\eqref{i7.1}`–`\eqref{i7.7}`) | `Papers/arxiv_2509_16714/InverseProblem.lean` | Eigenvalue cluster and bare-set carriers (`ebmEigenvalueCluster`, `ebmEigenvalueSet`), constructive recovery operators (`ebmRecoverOrder`, `ebmRecoverLinearProd`, `ebmRecoverRates`, `ebmRecoverCouplings`, `ebmRecoverModulus`, `ebmRecoverRelaxation`), two-mode left-inverse recovery of $(N, r, b, D)$, the Prony series, and the Volterra operator (`ebm_inverse_recovery`, `ebm_inverse_recovery_volterra`), global two-cluster uniqueness (`ebmEigenvalueCluster_two_modes_unique`, `ebmEigenvalueSet_two_modes_unique`), and single-cluster non-uniqueness (`ebm_single_cluster_not_injective`) |
| Umbrella export | `Papers/arxiv_2509_16714.lean` | Publicly re-exports all seven modules under `namespace Papers.arxiv_2509_16714` |

## 1. Formalization Notes with Verified Counterexamples

1. **Empty open root strip $B_-^D$ when $N = 1$ — Lemma 3.2 (`\label{lem4.2}`, lines 385–399) and
   Lemma 4.1 (`\label{lem5.1}`, lines 492–504)**
   - *Compiled source*: Defines the vertical strip
     $B_-^D := \{c + i d : (-r_N - a_1^k)/2 < c < (-r_1 - a_1^k)/2\}$ with strict inequalities and
     states that non-real conjugate roots of $P_N^k$ lie in $B_-^D$ (Lemma 3.2 and Lemma 4.1).
   - *Observation*: When $N = 1$, $r_N = r_1$, so the open strip $B_-^D$ is empty
     (`ebmRootStrip_eq_empty_of_one`), whereas Vieta's trace relation gives
     $\mathrm{Re}\,z = (-r_1 - a_1^k)/2 \in \overline{B_-^D}$. For instance, at $N = 1$, $k = 1$,
     $D = 5 > 0$, $r = (2)$, and $b = (10)$, $P_1^1(\lambda) = \lambda^3 + 2\lambda^2 + 5\lambda$
     has unique real root $a_1^1 = 0 > -2$ and non-real roots $-1 \pm 2i \notin B_-^D \cup (-2, 0)$.
   - *Lean counterexample & repair*: `ebm_errata_lem4_2_N_eq_one_strip_empty` in
     `Papers/arxiv_2509_16714/CharacteristicRoots.lean`. Repaired for all $N \ge 1$ using the closed
     strip `ebmClosedRootStrip` (`ebmCharRealPart_mem_Icc`, `exists_ebmCharPoly_complex_roots`,
     `exists_ebm_asymptotic_threshold`), and proved for the strict open strip `ebmRootStrip` whenever
     $N \ge 2$ (`ebmCharRealPart_mem_Ioo`, `ebm_explicit_threshold_realization`).

2. **Small-$k$ behavior of $f_P^k$ on $(-r_1, \infty)$ and endpoint multiplicity at $a_1^k$ —
   Lemma 3.2 (`\label{lem4.2}`, lines 398, 428–433, 460)**
   - *Compiled source*: States in the proof of Lemma 3.2 (line 428) that
     $f_P^k(\lambda) = D + (2k - 1)^{-2}\lambda^2 - \sum_{i=1}^N b_i (\lambda + r_i)^{-1}$ is
     strictly increasing on $(-r_1, \infty)$ with a unique root $a_1^k \in (-r_1, \infty)$, and
     places any two additional real roots in the open interval $(-r_N, a_1^k)$ (lines 398, 460).
   - *Observation*: On $(-r_1, 0)$, the term $(2k - 1)^{-2}\lambda^2$ has negative derivative
     $2\lambda / (2k - 1)^2 < 0$. Consequently, for small $k$:
     - $f_P^k$ need not be strictly increasing on $(-r_1, \infty)$ and can have three distinct real
       roots in $(-r_1, \infty)$: at $N = 1$, $k = 1$, $D = 29$, $r = (10)$, $b = (270)$,
       $P_1^1(\lambda) = (\lambda + 5)(\lambda + 4)(\lambda + 1)$.
     - $P_N^k$ can have a double root at its maximal real root $a_1^k$, placing a residual real root
       at the right endpoint $a_1^k$ rather than in the open interval $(-r_N, a_1^k)$: at $N = 2$,
       $k = 1$, $D = 92$, $r = (20, 30)$, $b = (518.4, 1881.6)$,
       $P_2^1(\lambda) = (\lambda + 28)(\lambda + 18)(\lambda + 2)^2$ with $a_1^1 = -2$.
   - *Lean counterexamples & repair*: `ebm_errata_lem4_2_three_roots_above_neg_r0` and
     `ebm_errata_lem4_2_double_top_root` in `Papers/arxiv_2509_16714/CharacteristicRoots.lean`.
     Repaired by defining $a_1^k$ canonically as the largest root of $P_N^k$ in $(-r_1, \infty)$
     (`ebmCharRealRoot`, `le_ebmCharRealRoot_zero_of_eval_eq_zero`) and localizing real residual
     roots to the half-open interval $(-r_N, a_1^k]$ (`Set.Ioc`,
     `exists_ebmCharPoly_complex_roots`).

3. **Equality $a_1^k = a_1 = 0$ at the critical modulus $D = h$ — Lemma 4.2 (`\label{lem5.2}`,
   `\eqref{n5.12}`, line 602)**
   - *Compiled source*: States $-r_j < a_j^k < a_j$ for all $1 \le j \le N$ and $k \ge k_0$.
   - *Observation*: In the critical-modulus regime $D = h = \sum_{i=1}^N b_i / r_i$ (analyzed in
     Section 1, lines 141–144 and 214, and Section 6, Examples 6.1–6.3 at $D = 1$), $P_N(0) = 0$ and
     $P_N^k(0) = P_N(0) + (2k - 1)^{-2} \cdot 0^2 \prod_{j=1}^N r_j = 0$ for every $k \ge 1$, so
     $a_1^k = 0 = a_1$ and strict inequality $a_1^k < a_1$ does not hold at $j = 1$.
   - *Lean counterexample & repair*: `ebm_errata_lem5_2_strict_lt_false_at_critical_modulus` in
     `Papers/arxiv_2509_16714/Asymptotics.lean` ($N = 1$, $D = 1$, $r = (1)$, $b = (1)$, $h = 1$).
     Repaired by proving $-r_j < a_j^k \le a_j$ for all $k \ge 1$ (`ebmCharRealRoot_le_ebmLimitRoot`)
     together with the exact characterization $a_j^k < a_j \iff a_j \neq 0$
     (`ebmCharRealRoot_lt_ebmLimitRoot_iff`, which holds unconditionally for $j \ge 2$ since
     $a_j < -r_1 < 0$ and for $j = 1$ whenever $D \neq h$).

4. **Nonnegative imaginary-part convention for $q^k$ — Lemma 4.3 (`\label{lem5.3}`, `\eqref{n5.17}`,
   line 648)**
   - *Compiled source*: Quantifies over conjugate roots $p^k + i q^k, p^k - i q^k$ with
     $p^k, q^k \in \mathbb{R}$ and states $|q^k - (2k - 1)\sqrt{D}| \le M_3 (2k - 1)^{-1}$.
   - *Observation*: Because $\{p^k + i q^k, p^k - i q^k\}$ is invariant under $q^k \mapsto -q^k$,
     choosing $q^k < 0$ gives $|q^k - (2k - 1)\sqrt{D}| \approx 2(2k - 1)\sqrt{D}$; the proof step
     `\eqref{n5.21}` (line 678) implicitly takes the nonnegative square root $q^k \ge 0$.
   - *Lean counterexample & repair*: `ebm_errata_lem5_3_neg_imag_sign` in
     `Papers/arxiv_2509_16714/Asymptotics.lean` ($N = 1$, $D = 1$, $r = (1)$, $b = (1)$). Repaired
     by defining `ebmCharImagPart` canonically as $\sqrt{c^k - (p^k)^2} \ge 0$ and proving both the
     estimate on `ebmCharImagPart` and the sign-invariant $| |q^k| - (2k - 1)\sqrt{D} |$ bound for
     arbitrary $q^k \in \mathbb{R}$ (`exists_ebm_convergence_rates`).

## 2. Minor Typographical and Index-Convention Notes

- **Augmented system sign (`\eqref{n1.5}`, line 185)**: Displays
  $v' = D \xi u + \sum_{i=1}^N b_i w_i$, whereas `\eqref{motion2}`, `\eqref{n1.3}`, `\eqref{n1.8}`,
  `\eqref{n3.1}`, `\eqref{2.12}`, and `\eqref{2.13}` consistently use
  $v' = D \xi u - \sum_{i=1}^N b_i w_i$ (`ebmAugmentedOp`, `ebmReducedMatrix`).
- **Elementary symmetric sum notation (`\eqref{n5.19}`, lines 665–666)**: Writes $\Pi_{1 \le j < l
  \le N} (r_j r_l)$ and $\Pi_{1 \le j < l \le N} (a_j^k a_l^k)$ for the degree-$N$ Vieta sums
  $\sum_{1 \le j < l \le N} r_j r_l$ and $\sum_{1 \le j < l \le N} a_j^k a_l^k$
  (`ebmCharQuadConst_add_vieta_eq`).
- **Derivative bound constant in proof of Lemma 5.4 (`\label{lem6.4}`, line 800)**: Writes
  $|f'(\lambda)| \le (N + 1) R^{N+1}$ for $f(\lambda) = \lambda^2 \prod_{j=1}^N (\lambda + r_j)$ of
  degree $N + 2$, whose uniform derivative bound on $[-r_N, a_1 + 1]$ is $(N + 2) R^{N+1}$
  (`abs_eval_ebmPerturbPoly_and_derivative_le`). The stated formula
  $k_0 = R^{(N+2)/2} / \sqrt{m} + R^{(N+1)/2} / \sqrt{\epsilon} + 1$ in Lemma 5.4 holds without
  modification (`ebm_explicit_perturbation_bounds`).
- **Benchmark prose and legend sign (Section 6, lines 832 and 894; Figures `fig_N5g05_1_5` and
  `fig_N9g05_1_5`)**: Writes $\sum_{j=1}^N \frac{b_j}{2D}$ for the real-part limit
  $-\sum_{j=1}^N \frac{b_j}{2D}$ established in `\eqref{n5.17}` while plotting the negative real
  parts on the horizontal axis (`tendsto_ebmCharRealPart`, `ebm_benchmark_five_of_modulus_one`,
  `ebm_benchmark_nine_of_modulus_one`, `ebm_benchmark_five`, `ebm_benchmark_nine`). Because
  Section 6 fixes $h = 1$, $r_i = 5i$, and $N \in \{5, 9\}$ without specifying individual $b_i$,
  the general $h = 1$ benchmark results are proved for arbitrary positive $b$ satisfying
  $\sum_{i=1}^N b_i / r_i = 1$, with the uniform-weight choice $b_i = r_i / N$ included as a
  canonical specialization.
- **Adjacent-gap index range (`\label{lem6.2}`–`\label{lem6.4}`, lines 725–801)**: The minimum
  adjacent rate gap $r = \min_{1 \le i \le N - 1} |r_{i+1} - r_i|$, pairwise root separation
  $1 \le i < j \le N$, and exponent $N - 2$ range over $N - 1 \ge 1$ intervals, made explicit via
  `2 ≤ N` in `ExplicitSeparation`, `ExplicitBounds`, and `ExplicitThreshold`.
