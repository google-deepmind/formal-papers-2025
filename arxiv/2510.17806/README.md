# General Fractional Dynamics (`arXiv:2510.17806v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vasily E. Tarasov, *"General Fractional Dynamics"* (`arXiv:2510.17806v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *General Fractional Dynamics*
- **Author(s)**: Vasily E. Tarasov
- **Copyright**: Copyright © 2025 Vasily E. Tarasov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.17806 (`arXiv:2510.17806v1`); DOI: https://doi.org/10.3390/math9131464; *Mathematics* 2021, Vol. 9, No. 13, Article number 1464.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all 7 definitions, 12 theorems, and 11 examples in Sections 1–6 of the compiled source (`GENERAL_FRACTIONAL_DYNAMICS_ForArXiV.tex`, `arXiv:2510.17806v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Luchko spaces, Sonin kernels, and General Fractional Calculus**: Laplace convolution on $(0, \infty)$, power-law kernels $h_\alpha$, Luchko function spaces $C_{a,b}(0,\infty)$, $C_{-1}(0,\infty)$, $C^m_{-1}(0,\infty)$, and $C_{-1,(K)}(0,\infty)$, Sonin kernel pairs $\mathcal{S}_{-1}$, first-order general fractional operators $I^t_{(M)}$, $D^t_{(K)}$, $D^{t,*}_{(K)}$, and their First and Second Fundamental Theorems.
- **Distributional periodic kicks and first-order nonlocal maps**: periodic Dirac comb forcing modeled via `Distribution.delta` on $\mathcal{D}'((0, s), \mathbb{R})$ and $\mathcal{D}'(\mathbb{R}, \mathbb{R})$, Young's $L^1(0, s)$ Laplace convolution and 1D du Bois–Reymond uniqueness engine, continuous-time distributional uniqueness and unconditional global causal solvability (`causalKickedTrajectory`, `causalKickedPrimitive`), and discrete pre-kick nonlocal mappings for kicked Caputo GFD, Riemann–Liouville GFD, and GFI equations.
- **Concrete Sonin kernel families**: all nine Sonin kernel families from Section 4 (power-law, tempered power-law / incomplete Gamma, Bessel / modified-Bessel, cosine / hyperbolic-cosine, two-term power-law / Mittag-Leffler, Kummer confluent hypergeometric via `Real.kummerM`, complementary error function, Mittag-Leffler relaxation, and power-logarithmic / Volterra).
- **Arbitrary-order GFC, generalized momenta, and universal discrete maps**: Luchko kernel pairs $\mathcal{L}_{n,0}$, Luchko's iterated convolution kernels $M_n = \{1\}^{n-1} * \mu$, arbitrary-order operators $I^{t,n}_{(M)}$, $D^{t,n}_{(K)}$, $D^{t,n,*}_{(K)}$, First and Second Fundamental Theorems of arbitrary order, generalized momenta $V_k$, $P_k$, $P^*_k$, iterated du Bois–Reymond distributional uniqueness, unconditional forward causal solvability and nonlocal mappings (`causalKickedPrimitive`, `causalKickedTrajectory`, `causalPolyKickedTrajectory`), reduction to Edelman's universal discrete convolution map, and joint nonlinear non-vacuity witnesses on $\mathcal{L}_{2,0}$.
- **Statement discrepancies and repairs**: seven compiled-source typographical/statement discrepancies are documented with sharp repaired theorems and compiling Lean counterexamples in [Formalization Notes](#formalization-notes).

## Module & Source Mapping

| Lean Module | Source Sections & Items | Main Contents |
| :--- | :--- | :--- |
| [`Papers.arxiv_2510_17806`](Papers/arxiv_2510_17806/) | Overview | Umbrella re-export of all nine paper modules |
| [`SoninKernels`](Papers/arxiv_2510_17806/SoninKernels.lean) | Sections 1–2; Examples 1–2; Definitions 1–3 | `laplaceConv`, `powerKernel`, `MemCab`, `MemCnegOne`, `MemCmNegOne`, `MemCnegOneKernel`, `IsSoninPair`, `gfi`, `gfdRL`, `gfdCaputo`, First and Second Fundamental Theorems (`gfdRL_gfi_eq`, `gfdCaputo_gfi_eq`, `gfi_gfdCaputo_eq`, `gfi_gfdRL_eq`, `gfi_gfdRL_eq_of_memCmNegOne`) |
| [`KickedEquations`](Papers/arxiv_2510_17806/KickedEquations.lean) | Section 3; Theorems 1, 3 (Part 1), 4 | `openIoo`, `kickTime`, `integral_comp_scaled_kick`, Young's $L^1(0,s)$ convolution & 1D du Bois–Reymond uniqueness, `kickedImpulseDist`, `kickedImpulseDistUniv`, `causalKickedPrimitive`, `causalKickedTrajectory`, `kickedCaputo_eq_solution`, `kickedRL_eq_solution`, `kickedGFI_eq_solution`, `lineDerivOp_ofFun_laplaceConv_causalKickedTrajectory_sub`, `not_kickedRL_paper_interval`, `not_kickedGFI_paper_interval` |
| [`KickedMaps`](Papers/arxiv_2510_17806/KickedMaps.lean) | Section 3; Theorems 2, 3 (Part 2), 5 | `lineDerivOp_ofFun_eq_kickedImpulseDist_of_le`, `kickedCaputo_nonlocalMap`, `kickedCaputo_nonlocalMap_of_eq`, `kickedRL_nonlocalMap`, `kickedRL_nonlocalMap_of_eq`, `not_kickedRL_paper_eq`, `kickedGFI_eq_solution_at_preKick`, `kickedGFI_nonlocalMap`, `kickedGFI_nonlocalMap_of_eq`, `not_bddAbove_abs_Ioo_of_isSoninPair`, `not_kickedGFI_paper_eq`, `kickedLimitSeq`, `causalKickedTrajectory_nonlocalMap`, `causalKickedGFI_nonlocalMap` |
| [`KernelExamples`](Papers/arxiv_2510_17806/KernelExamples.lean) | Section 4; compiled Examples 3–10 | First eight Sonin kernel families (`example1M`/`K`–`example8MRep`/`K` and `example8MAlt`/`KAlt`, using canonical `Real.kummerM` for Example 8) and counterexamples `not_isSoninPair_example7Paper_all_alpha`, `not_isSoninPair_example7Paper`, `not_isSoninPair_example8Paper` |
| [`VolterraKernel`](Papers/arxiv_2510_17806/VolterraKernel.lean) | Section 4; compiled Example 11 | Ninth Sonin family: `example9M`, `example9K`, `example9H`, `memCab_example9M`, `memCab_example9K`, `isSoninPair_example9`, `isSoninPair_example9_symm`, `example9_witness_one_half` |
| [`ArbitraryOrder`](Papers/arxiv_2510_17806/ArbitraryOrder.lean) | Sections 5.1–5.2; Definitions 4–7; Theorems 6–9 | `IsLuchkoPair`, `luchkoKernel`, `isLuchkoPair_luchkoKernel`, `isLuchkoPair_powerKernel`, `gfiOrd`, `gfdRLOrd`, `gfdCaputoOrd`, `gfdRLOrd_gfiOrd_eq`, `gfdCaputoOrd_gfiOrd_eq`, `gfiOrd_gfdCaputoOrd_eq`, `gfiOrd_gfdRLOrd_eq`, `genMomV`, `genMomP`, `genMomPStar`, `initPoly`, `iteratedDeriv_initPoly`, `contDiffAt_luchkoKernel`, `iteratedDeriv_luchkoKernel` |
| [`ArbitraryOrderEquations`](Papers/arxiv_2510_17806/ArbitraryOrderEquations.lean) | Section 5.2; Theorems 10–12 (Part 1) | `eq_of_isLuchkoPair_one`, `MemCmNegOne.memCnegOneKernel`, iterated du Bois–Reymond uniqueness (`ae_eq_zero_of_iteratedLineDerivOp_ofFun_eq_zero`), `kickedGFISolutionOrd`, `kickedPolyKernelSolution`, `kickedGFIOrd_eq_solution`, `kickedRLOrd_eq_solution`, `kickedRLOrd_momP_eq_solution`, `kickedCaputoOrd_eq_solution`, `kickedCaputoOrd_momPStar_eq_solution`, `causalPolyKickedTrajectory`, `iteratedLineDerivOp_ofFun_laplaceConv_causalKickedTrajectory`, `not_kickedOrd_paper_interval` |
| [`ArbitraryOrderMaps`](Papers/arxiv_2510_17806/ArbitraryOrderMaps.lean) | Section 5.2; Theorems 10–12 (Part 2) | `iteratedLineDerivOp_ofFun_eq_kickedImpulseDist_of_le`, `omegaKernel`, `omegaKernelIterDeriv`, `kickedGFIOrd_nonlocalMap_of_eq`, `kickedRLOrd_nonlocalMap_of_eq`, `kickedCaputoOrd_nonlocalMap_of_eq`, `kickedPolyLimitSeq`, `causalPolyKickedTrajectory_nonlocalMap`, `causalKickedGFIOrd_nonlocalMap`, `causalKickedRLOrd_momP_nonlocalMap`, `not_kickedCaputoOrd_paper_eq_timeArg`, `not_kickedCaputoOrd_paper_eq_sumLimit`, `not_kickedCaputoOrd_paper_eq_kernelIdx`, `not_isLuchkoPair_one_laplaceConv_one` |
| [`UniversalMaps`](Papers/arxiv_2510_17806/UniversalMaps.lean) | Section 6 | `edelmanG0`, `universalDiscreteMap`, `sum_eq_universalDiscreteMap`, `kickedLimitSeq_eq_universalDiscreteMap`, first-order and arbitrary-order universal discrete convolution reductions, and joint intended-domain nonlinear witnesses `exists_nonlinear_luchkoPair_two_distributional_and_nonlocalMap` and `exists_nonlinear_caputo_luchkoPair_two_with_momentum_and_nonlocalMap` |

## Formalization Notes

All entries below refer to the compiled source `GENERAL_FRACTIONAL_DYNAMICS_ForArXiV.tex` (`arXiv:2510.17806v1`). Each item includes a compiling Lean counterexample constructed on canonical Sonin or Luchko kernel pairs satisfying the paper's standing assumptions, together with the repaired statement verified under standard Lean axioms.

### 1. Section 3, Theorems 1, 3, 4 & Section 5.2, Theorems 10–12

- **Printed statement**: Each continuous-time solution theorem states its $n$-kick (or $m$-kick) finite sum over $k = 1, \dots, n$ (or $j = 1, \dots, m$) on the unshifted time interval $T n < t < T (n + 1)$ (or $T m < t < T (m + 1)$), whereas the periodic Dirac comb forcing $\sum_{k=1}^\infty \delta((t + \epsilon)/T - k)$ places the $(n + 1)$-st kick at $t_{n+1} = T (n + 1) - \epsilon \in (T n, T (n + 1))$ whenever $0 < \epsilon < T$.
- **Mathematical discrepancy**: On the subinterval $(T(n + 1) - \epsilon, T(n + 1)) \subset (T n, T (n + 1))$, the $(n + 1)$-st kick has already fired, so the true distributional solution contains $n + 1$ summands rather than $n$. The exact $n$-summand (respectively $m$-summand) interval is the $\epsilon$-shifted inter-kick interval $T n - \epsilon < t \le T (n + 1) - \epsilon$ (strict upper bound $t < T (n + 1) - \epsilon$ for differentiated GFI equations).
- **Lean counterexamples & repairs** ([`KickedEquations.lean`](Papers/arxiv_2510_17806/KickedEquations.lean), [`ArbitraryOrderEquations.lean`](Papers/arxiv_2510_17806/ArbitraryOrderEquations.lean)):
  - First-order RL/Caputo counterexample: `Papers.arxiv_2510_17806.not_kickedRL_paper_interval` constructs the canonical Sonin pair $(h_{1/2}, h_{1/2}) \in \mathcal{S}_{-1}$ with $\mathcal{G}(t, x) = 1$ and $s \in ((n + 1) T - \epsilon, (n + 1) T)$, verifying all distributional, integrability, continuity, and initial-limit hypotheses while proving $X(s)$ differs from both the $n$-summand `kickedRLSolution` and `kickedCaputoSolution`.
  - First-order GFI counterexample: `Papers.arxiv_2510_17806.not_kickedGFI_paper_interval` proves the corresponding refutation for the kicked GFI equation on $(h_{1/2}, h_{1/2}) \in \mathcal{S}_{-1}$ on $s \in ((n + 1) T - \epsilon, (n + 1) T)$.
  - Arbitrary-order counterexample: `Papers.arxiv_2510_17806.not_kickedOrd_paper_interval` proves the corresponding refutation at order $n = 2$ on $(h_{3/2}, h_{1/2}) \in \mathcal{L}_{2, 0}$ for $s \in ((m + 1) T - \epsilon, (m + 1) T)$.
  - Repaired theorems: `kickedCaputo_eq_solution`, `kickedRL_eq_solution`, `kickedGFI_eq_solution`, `kickedGFIOrd_eq_solution`, `kickedRLOrd_eq_solution`, and `kickedCaputoOrd_eq_solution` establish the exact solutions on the shifted inter-kick intervals $(t_n, t_{n+1}]$ (respectively $(t_n, t_{n+1})$).

### 2. Section 3, Theorem 3, Eq. (45)

- **Printed statement**: The discrete nonlocal mapping for the kicked Riemann–Liouville general fractional differential equation writes the isolated $k = n$ summand as $\lambda\,T\,M(T)\,\mathcal{G}(T(n + 1), X_n)$ rather than $\lambda\,T\,M(T)\,\mathcal{G}(n T, X_n)$.
- **Internal proof consistency**: In the proof of Theorem 3, Eq. (53) expresses $X_{n+1} = \lambda\,T \sum_{k=1}^n M(T(n + 1 - k))\,\mathcal{G}(T k, X_k)$, whose $k = n$ term is $\lambda\,T\,M(T)\,\mathcal{G}(n T, X_n)$; subtracting Eq. (54) yields $\mathcal{G}(n T, X_n)$.
- **Lean counterexample & repair** ([`KickedMaps.lean`](Papers/arxiv_2510_17806/KickedMaps.lean)):
  - Counterexample: `Papers.arxiv_2510_17806.not_kickedRL_paper_eq` constructs the canonical Sonin pair $(M, K) = (h_{1/2}, h_{1/2}) \in \mathcal{S}_{-1}$ with $T = 1$, $\lambda = 1$, non-autonomous forcing $\mathcal{G}(t, x) = t$, and $n = 1$, where $X_1 = 0$ and $X_2 = M(1)$ while the printed right-hand side evaluates to $2\,M(1) \ne X_2$.
  - Repaired theorems: `Papers.arxiv_2510_17806.kickedRL_nonlocalMap` and `kickedRL_nonlocalMap_of_eq` establish the mapping with $\lambda\,T\,M(T)\,\mathcal{G}(n T, X_n)$.

### 3. Section 3, Theorem 5, Eq. (67)

- **Printed statement**: The discrete nonlocal mapping for the kicked general fractional integral equation prints the sum as $\lambda\,T \sum_{k=1}^n \bigl(K^{(1)}(T(n + 1 - k)) - K^{(1)}(T(n - k))\bigr)\,\mathcal{G}(T k, X_k)$, with upper summation limit $n$ instead of $n - 1$.
- **Internal proof consistency**: Eq. (72) in the proof subtracts Eq. (71) from Eq. (70) and writes the upper summation limit as $\sum_{k=1}^{n-1}$. Including $k = n$ both double-counts the $\lambda\,T\,K^{(1)}(T)\,\mathcal{G}(n T, X_n)$ term and evaluates $K^{(1)}(T(n - n)) = K^{(1)}(0)$, whereas every Sonin kernel $K \in \mathcal{S}_{-1}$ is unbounded on $(0, \delta)$ near $0^+$.
- **Lean counterexample & repair** ([`KickedMaps.lean`](Papers/arxiv_2510_17806/KickedMaps.lean)):
  - Unboundedness theorem: `Papers.arxiv_2510_17806.not_bddAbove_abs_Ioo_of_isSoninPair` proves that for every Sonin pair $(M, K) \in \mathcal{S}_{-1}$ and $\delta > 0$, $|K|$ is unbounded on $(0, \delta)$.
  - Counterexample: `Papers.arxiv_2510_17806.not_kickedGFI_paper_eq` proves that for *every* real value $d_0 \in \mathbb{R}$ assigned to $K^{(1)}(0)$, on $(M, K) = (h_{1/2}, h_{1/2}) \in \mathcal{S}_{-1}$ with $T \in \{1, 2\}$, $\lambda = 1$, constant forcing $\mathcal{G}(t, x) = 1$, and $n = 1$, the true sequence has $X_1 = 0$ and $X_2 = T\,K^{(1)}(T)$ whereas the $\sum_{k=1}^n$ formula gives $2\,T\,K^{(1)}(T) - T\,d_0 \ne X_2$.
  - Repaired theorems: `Papers.arxiv_2510_17806.kickedGFI_nonlocalMap`, `kickedGFI_nonlocalMap_of_eq`, and `causalKickedGFI_nonlocalMap` establish the mapping with upper summation limit $n - 1$.

### 4. Section 4, Example 9, Eq. (92)

- **Printed statement**: Prints $M(t) = 1 + \frac{\lambda}{\Gamma(\alpha)\sqrt{t}}$ paired with $K(t) = \frac{1}{\sqrt{\pi t}} - \lambda\,\mathrm{e}^{\lambda^2 t}\,\mathrm{erfc}(\lambda\sqrt{t})$ for $\lambda > 0$, retaining an unspecified parameter $\alpha$ in $M$ and swapping the roles of $1$ and $\lambda$ relative to Samko–Cardoso Eq. (7.16)/(7.18).
- **Lean counterexamples & repair** ([`KernelExamples.lean`](Papers/arxiv_2510_17806/KernelExamples.lean)):
  - Universal-in-$\alpha$ counterexample: `Papers.arxiv_2510_17806.not_isSoninPair_example7Paper_all_alpha` proves that at $\lambda = 2$, for *every* parameter $\alpha \in \mathbb{R}$, `example7MPaper α 2` and `example7K 2` both belong to $C_{-1,0}(0,\infty)$, yet they never form a Sonin pair in $\mathcal{S}_{-1}$ (and `not_isSoninPair_example7Paper` gives an explicit numerical witness at $\alpha = 1/2, \lambda = 2$).
  - Repaired theorem: `Papers.arxiv_2510_17806.isSoninPair_example7Rep` (with `example7MRep`) proves that $M(t) = \lambda + \frac{1}{\sqrt{\pi t}}$ and $K(t) = \frac{1}{\sqrt{\pi t}} - \lambda\,\mathrm{e}^{\lambda^2 t}\,\mathrm{erfc}(\lambda\sqrt{t})$ form a Sonin pair in $\mathcal{S}_{-1}$ for all $\lambda \in \mathbb{R}$ (in particular $\lambda > 0$).

### 5. Section 4, Example 10, Eq. (95)

- **Printed statement**: Prints $M(t) = 1 - \frac{\lambda}{\Gamma(\alpha)}\,t^{\alpha - 1}$ paired with $K(t) = \lambda\,t^{-\alpha}\,E_{1-\alpha, 1-\alpha}(\lambda\,t^{1-\alpha})$ for $\lambda > 0$, inverting the sign and the placement of $\lambda$ relative to Samko–Cardoso Eq. (7.17)/(7.19).
- **Lean counterexample & repair** ([`KernelExamples.lean`](Papers/arxiv_2510_17806/KernelExamples.lean)):
  - Counterexample: `Papers.arxiv_2510_17806.not_isSoninPair_example8Paper` proves for *every* $0 < \alpha < 1$ and $\lambda > 0$ that although `example8MPaper α lam` and `example8K α lam` belong to $C_{-1,0}(0,\infty)$, at $t = (\lambda/\Gamma(\alpha))^{1/(1-\alpha)} > 0$ their Laplace convolution is $\le 0 < 1$.
  - Repaired theorems: `Papers.arxiv_2510_17806.isSoninPair_example8Rep` proves the Sonin property for $M(t) = \frac{t^{\alpha - 1}}{\lambda\,\Gamma(\alpha)} - 1$ paired with $K(t) = \lambda\,t^{-\alpha}\,E_{1-\alpha, 1-\alpha}(\lambda\,t^{1-\alpha})$ ($\lambda \ne 0$), and `Papers.arxiv_2510_17806.isSoninPair_example8Alt` proves the alternative Samko–Cardoso normalization $M(t) = \frac{t^{\alpha - 1}}{\Gamma(\alpha)} - \lambda$ paired with $K(t) = t^{-\alpha}\,E_{1-\alpha, 1-\alpha}(\lambda\,t^{1-\alpha})$.

### 6. Section 5.2, Theorem 12, Eq. (182)

- **Printed statement**: For $k = 0$, the discrete nonlocal mapping for $X_{m+1}$ under the $n$-th order Caputo general fractional differential equation prints
  $$\lambda\,T\,M_n(T)\,\mathcal{G}(T(m + 1), X_m) + \lambda\,T \sum_{j=1}^{n-1} \Omega_{(M_{n-k})}(T, m - j)\,\mathcal{G}(j T, X_j),$$
  exhibiting three discrepancies compared with Eq. (195) of the proof at $k = 0$: (a) $\mathcal{G}(T(m + 1), X_m)$ instead of $\mathcal{G}(m T, X_m)$; (b) upper summation limit $n - 1$ instead of $m - 1$; and (c) the unspecialized kernel subscript $M_{n-k}$ ($1 \le k \le n - 1$) instead of $M_n = M$.
- **Lean counterexamples & repair** ([`ArbitraryOrderMaps.lean`](Papers/arxiv_2510_17806/ArbitraryOrderMaps.lean)):
  - Time-argument counterexample: `Papers.arxiv_2510_17806.not_kickedCaputoOrd_paper_eq_timeArg` refutes the $\mathcal{G}(T(m + 1), X_m)$ term on $(M, K) = (h_{3/2}, h_{1/2}) \in \mathcal{L}_{2, 0}$ with $n = 2$, $m = 1$, $T = 1$, $\lambda = 1$, zero initial derivatives, and $\mathcal{G}(t, x) = t$.
  - Summation-limit counterexample: `Papers.arxiv_2510_17806.not_kickedCaputoOrd_paper_eq_sumLimit` independently refutes the $\sum_{j=1}^{n-1}$ upper summation limit on $(h_{3/2}, h_{1/2}) \in \mathcal{L}_{2, 0}$ with $n = 2$, $m = 3$, $T = 1$, $\lambda = 1$, zero initial derivatives, and autonomous forcing $\mathcal{G}(t, x) = 1$.
  - Kernel-subscript counterexample: `Papers.arxiv_2510_17806.not_kickedCaputoOrd_paper_eq_kernelIdx` independently refutes using $\Omega_{(M_{n-k})}$ for $1 \le k \le n - 1$ on $(\mu, K) = (h_{1/2}, h_{1/2}) \in \mathcal{S}_{-1}$ ($M_2 = h_{3/2}$, $M_1 = h_{1/2}$) with $n = 2$, $k = 1$, $m = 2$, $T = 1$, $\lambda = 1$, zero initial derivatives, and $\mathcal{G}(t, x) = 1$.
  - Repaired theorems: `Papers.arxiv_2510_17806.kickedCaputoOrd_nonlocalMap`, `kickedCaputoOrd_nonlocalMap_of_eq`, and `causalPolyKickedTrajectory_nonlocalMap` establish the mapping with $\mathcal{G}(m T, X_m)$, $\sum_{j=1}^{m-1}$, and $\Omega_{(M)}(T, m - j)$.

### 7. Section 5.2, Theorem 12, Eq. (180)

- **Printed statement**: Defines the auxiliary kernel family for $k = 1, \dots, n - 1$ by $M_{n-k}(t) := (h_{n-k-1} * \mu)(t)$ together with $M_0(t) := \mu(t)$. Since $1 \le k \le n - 1$, the index $n - k$ takes values in $\{1, \dots, n - 1\}$ (never $0$), and at $k = n - 1$ ($n - k = 1$), the subscript $n - k - 1 = 0$ falls outside the domain $\alpha > 0$ of $h_\alpha(t) = t^{\alpha - 1}/\Gamma(\alpha)$ (Eq. (7), Eq. (76), and Theorem 11), whereas Eq. (104) indexes Luchko's kernels from the order-$1$ base case $M_1 = \mu$ and $M_r = h_{r-1} * \mu$ for $r \ge 2$.
- **Lean uniqueness theorem, counterexample & consistent definition** ([`ArbitraryOrder.lean`](Papers/arxiv_2510_17806/ArbitraryOrder.lean), [`ArbitraryOrderEquations.lean`](Papers/arxiv_2510_17806/ArbitraryOrderEquations.lean), [`ArbitraryOrderMaps.lean`](Papers/arxiv_2510_17806/ArbitraryOrderMaps.lean)):
  - Uniqueness & counterexample: `Papers.arxiv_2510_17806.eq_of_isLuchkoPair_one` proves that for any $(\mu, K) \in \mathcal{S}_{-1}$, $\mu$ is the unique order-$1$ associated kernel in $C_{-1}(0, \infty)$, and `Papers.arxiv_2510_17806.not_isLuchkoPair_one_laplaceConv_one` proves that shifting the base case from $M_1 = \mu$ to $M_0 = \mu$ so that the order-$1$ kernel becomes $h_1 * \mu$ fails membership in $\mathcal{L}_{1, 0}$ on $(\mu, K) = (h_{1/2}, h_{1/2}) \in \mathcal{S}_{-1}$.
  - Consistent formalization: `Papers.arxiv_2510_17806.luchkoKernel` sets the order-$1$ base case $M_1(t) = \mu(t)$ (`luchkoKernel_one`) and $M_r(t) = (h_{r-1} * \mu)(t)$ for $r \ge 2$ (`luchkoKernel_of_two_le`), matching Eq. (104) and satisfying `(M_{n-k}, K) ∈ \mathcal{L}_{n-k, 0}` for all $k < n$ (`isLuchkoPair_luchkoKernel`).
