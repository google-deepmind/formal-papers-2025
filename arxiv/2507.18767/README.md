# Formalization of *Early State Exclusion in 7-Qubit Spin Chains* (`arXiv:2507.18767v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer strictly to the compiled text of `Finaldraft7x7.tex` (`arXiv:2507.18767v1`). Every discrepancy has a compiling counterexample on canonical matrices and functions in [ErrataWitnesses.lean](Papers/arxiv_2507_18767/ErrataWitnesses.lean), and the amended results are proved under standard Lean axioms across [SpinChain.lean](Papers/arxiv_2507_18767/SpinChain.lean), [NoESE.lean](Papers/arxiv_2507_18767/NoESE.lean), and [WithESE.lean](Papers/arxiv_2507_18767/WithESE.lean). Main Theorems 3.2 and 3.3 (labeled `Theorem 3.4` in the LaTeX source) hold as stated.

### 1. Coprime Earliest PST Time and Symmetric-Spectrum Index Range (`Section 1`, lines 205–210)

- **Compiled source (`Finaldraft7x7.tex`:210, `arXiv:2507.18767v1`)**:
  > *"We consider a special case where $J$ has symmetric spectrum in section 3, meaning that for $\{\lambda_k\}_{k = 0}^N$, $\lambda_j = -\lambda_{N - j}$ for all $1 \leq j \leq N - 1$. If we assume that the positive eigenvalues of $J$ are coprime, then Eq. (1.3) implies that $J$ first realizes PST at time $T = \pi$."*
- **Formalization note**: Two hypotheses are needed for this conclusion:
  1. The earliest-time statement $T = \pi$ holds for **odd** matrix order $N + 1 = 2m + 1$ ($m \ge 1$), where $0$ is an eigenvalue so consecutive positive/negative gaps include $\lambda_{m+1} - 0 = \lambda_{m+1}$; for even matrix order, the central gap $\lambda_{m} - (-\lambda_{m}) = 2\lambda_{m}$ allows a smaller PST period. On the $2 \times 2$ persymmetric Jacobi matrix `Matrix.persymmetricJacobiWitnessFin2` (ordered eigenvalues $\{-1, 1\}$, coprime positive eigenvalue $1$), [`erratum_even_order_coprime_earliest_pst`](Papers/arxiv_2507_18767/ErrataWitnesses.lean#L72-L96) proves that PST holds at $T = \pi / 2 < \pi$ and fails at $T = \pi$.
  2. Restricting symmetry to $1 \le j \le N - 1$ omits the outer indices $j = 0, N$. On the $3 \times 3$ persymmetric Jacobi matrix `Matrix.symTridiag 3 ![0, 2, 0] ![√(3/2), √(3/2)]` (ordered eigenvalues $\{-1, 0, 3\}$, realizing PST at $T = \pi$), [`erratum_symmetric_spectrum_endpoints`](Papers/arxiv_2507_18767/ErrataWitnesses.lean#L102-L191) proves $\lambda_j = -\lambda_{2 - j}$ for all $1 \le j \le 1$ ($\lambda_1 = 0$) while $\lambda_0 = -1 \ne -3 = -\lambda_2$.
- **Amended formalization**: [`IsSymmetricSpectrum`](Papers/arxiv_2507_18767/SpinChain.lean#L128) quantifies over all $0 \le k \le N$, and [`isEarliestPSTTime_pi_of_coprime`](Papers/arxiv_2507_18767/SpinChain.lean#L232-L250) (and [`isEarliestPSTTime_pi_seven_of_coprime`](Papers/arxiv_2507_18767/SpinChain.lean#L314-L328)) establishes earliest PST time $T = \pi$ for odd-order symmetric coprime chains ($2m + 1$, $m \ge 1$).

### 2. Sylvester Covariant Indexing, Numerator, and Inner Products (`Section 2.2`, lines 393, 395, 406–409)

- **Compiled source (`Finaldraft7x7.tex`:393, 395, 406–409, `arXiv:2507.18767v1`)**:
  - Line 389 defines $\lambda_0 = 0, \lambda_1 = x, \lambda_2 = y, \lambda_3 = z$, while line 393 writes $\lambda_k = -\lambda_{6 - k}$ for $k = 1, 2, 3$ (which at $k = 3$ forces $\lambda_3 = -\lambda_3 = 0$, contradicting $0 < x < y < z$).
  - Line 395 defines the Frobenius covariant as $J_j \equiv \prod_{i=0,\, i \ne j}^6 \frac{J - \lambda_j I}{\lambda_j - \lambda_i}$ with numerator $J - \lambda_j I$ in place of $J - \lambda_i I$.
  - Lines 406–409 omit the Lagrange scalar denominators ($-\frac{1}{x^2 y^2 z^2}$, $\frac{1}{x^2(y^2 - x^2)(z^2 - x^2)}$, $-\frac{1}{y^2(y^2 - x^2)(z^2 - y^2)}$, $\frac{1}{z^2(z^2 - x^2)(z^2 - y^2)}$) on the left-hand sides, omit the imaginary unit $i$ on $\lambda_k J \sin(\lambda_k t)$, and write $y J \sin(zt)$ instead of $i z J \sin(zt)$ on line 409.
- **Counterexamples**: On `jacobi7 1 2 3`:
  - [`erratum_sylvester_numerator_typo`](Papers/arxiv_2507_18767/ErrataWitnesses.lean#L311-L481) shows that replacing $J - \lambda_i I$ by $J - \lambda_j I$ yields a non-idempotent operator ($\text{wrongJ}_3^2 \ne \text{wrongJ}_3$) with $(\text{wrongJ}_3 \mathbf{e}_0)_0 = -47/48 \ne 5/16$ (the true $\lambda = 0$ projector expectation) and breaks the Sylvester sum for $e^{-i \pi J}$.
  - [`erratum_sylvester_inner_zero_denom`](Papers/arxiv_2507_18767/ErrataWitnesses.lean#L485-L510) shows that the unscaled line 406 LHS equals $-45/4 \ne 5/16$ (the line 406 RHS).
  - [`erratum_sylvester_inner_x_denom_and_i`](Papers/arxiv_2507_18767/ErrataWitnesses.lean#L515-L681) shows that the unscaled line 407 LHS equals $45/4 \ne 15/32$ at $t = 0$, and that omitting $i$ at $t = \pi / 2$ violates projector scaling and differs from the true Sylvester pair block both as matrices and on $\mathbf{e}_0$.
- **Amended formalization**: Ordered eigenvalues [`symmetricSevenSpectrum`](Papers/arxiv_2507_18767/SpinChain.lean#L253), corrected inner products [`sylvester_inner_zero`](Papers/arxiv_2507_18767/SpinChain.lean#L866-L885), [`sylvester_inner_x`](Papers/arxiv_2507_18767/SpinChain.lean#L929-L940), [`sylvester_inner_y`](Papers/arxiv_2507_18767/SpinChain.lean#L943-L953), [`sylvester_inner_z`](Papers/arxiv_2507_18767/SpinChain.lean#L956-L968), and [`exp_neg_I_smul_jacobi7_eq_sylvester`](Papers/arxiv_2507_18767/SpinChain.lean#L1062-L1138), yielding Eqs. `(2.1)`–`(2.2)` unaltered.

### 3. Intermediate Estimates in the Proof of Theorem 3.2 (`Section 3.1`, lines 475–625)

Theorem 3.2 itself is true and proved in [`not_hasESE_noESE_family`](Papers/arxiv_2507_18767/NoESE.lean#L1127-L1142); several intermediate proof lines contain typographical or directional discrepancies:

- **Maximum of $g$ and Region 1 threshold (lines 475, 484)**: Lines 475 and 484 state the maximum of $g$ as $(1 + m)(1 + 2m)(2m)$ ($660$ at $m = 5$) rather than $2(1 + m)(1 + 2m)$ ($132$ at $m = 5$), and assert $f(t_0) > (1 + m)(1 + 2m)(2m)$ at $t_0 = \frac{(2m - 1)\pi}{2m} - \frac{1}{\sqrt{m}}$. [`erratum_noESE_g_max_and_f_lower`](Papers/arxiv_2507_18767/ErrataWitnesses.lean#L727-L758) verifies `noESEG 5 t ≤ 132 < 660` for all $t$ and `noESEF 5 (9π/10 - 1/√5) < 450 < 660` (matching the plotted peak $132/2400 = 0.055$ in `figure5.eps`). Amended in [`noESEG_le`](Papers/arxiv_2507_18767/NoESE.lean#L242-L252) and [`noESEF_gt_region1`](Papers/arxiv_2507_18767/NoESE.lean#L256-L367).
- **Dropped `- 1` in $g(\pi - \frac{2\pi}{2m+1})$ (lines 489–491)**: Line 489 omits `- 1` inside $\cos(\dots) - 1$, giving $g(\pi - 2\pi/3) = 3$ at $m = 1$. [`erratum_noESE_g_endpoint_formula`](Papers/arxiv_2507_18767/ErrataWitnesses.lean#L761-L777) verifies `noESEG 1 (π - 2π/3) = 9 ≠ 3`. Amended in [`noESEF_sub_noESEG_endpoint`](Papers/arxiv_2507_18767/NoESE.lean#L380-L406).
- **Reparameterized upper endpoint (line 502)**: Under $t = \pi - s$, line 502 prints the upper endpoint of $s$ as $\frac{(2m - 1)\pi}{2m} + \frac{1}{\sqrt{m}}$ instead of $\frac{\pi}{2m} + \frac{1}{\sqrt{m}}$ (used correctly later on line 548). [`erratum_noESE_reparam_endpoint`](Papers/arxiv_2507_18767/ErrataWitnesses.lean#L781-L785) witnesses this difference at $m = 2$.
- **Unrestricted Chebyshev Sine Lemma (lines 512–518)**: Lemma 1 states $-2\sin(s/2) \le \sin(2ms) - \sin((2m+1)s) \le 2\sin(s/2)$ without requiring $\sin(s/2) \ge 0$. [`erratum_sinelemma_unrestricted`](Papers/arxiv_2507_18767/ErrataWitnesses.lean#L788-L806) refutes the unrestricted statement at $m = 1, s = 3\pi$, where $-2\sin(3\pi/2) = 2 > -2 = 2\sin(3\pi/2)$. Amended in [`sinelemma_abs`](Papers/arxiv_2507_18767/NoESE.lean#L52-L75) and [`sinelemma`](Papers/arxiv_2507_18767/NoESE.lean#L78-L84).
- **Region 2 upper/lower inequality reversals (lines 537, 548, 552)**: Line 537 replaces $\sin(s/2)$ by $s/2$ in the reversed direction for an upper bound ($\sin(s/2) < s/2$), and lines 548/552 substitute the upper endpoint $\frac{\pi}{4m} + \frac{1}{2\sqrt{m}}$ and invert $1 - s^2/8$ into $-1 + s^2/8$. [`erratum_noESE_region2_bounds`](Papers/arxiv_2507_18767/ErrataWitnesses.lean#L811-L877) verifies both discrepancies at $m = 4, s = 2\pi/9$. Repaired directly from monotonicity of $\sin$ and $\cos$ in [`noESEF_sub_noESEG_deriv_neg_region2`](Papers/arxiv_2507_18767/NoESE.lean#L437-L554).
- **Taylor lower bound justification and $A(0)$ vs $R(0)$ (lines 615, 625)**: Line 615 deduces $B(t) \le A(t)$ on $[0, \pi]$ from $A^{(12)}(\pi) < 0$ alone, and line 625 writes $A(0) = A^{(6)}(\pi)/6! > 0$ instead of $R(0) = A^{(6)}(\pi)/6! > 0$. [`erratum_taylor_lower_bound_and_A0`](Papers/arxiv_2507_18767/ErrataWitnesses.lean#L894-L954) constructs $\psi(t) = -(t - \pi)^{12} - (t - \pi)^{14}$ with $\psi^{(12)}(\pi) < 0$ and $\psi(0) < T_{12}(0)$, and proves `amp7 1 2 3 0 = 1 ≠ 1 / 64 = A^(6)(π) / 6!`. Repaired via paired cosine Taylor series bounds in [`noESEB_le_amp7`](Papers/arxiv_2507_18767/NoESE.lean#L937-L1096).

### 4. Test-Point Index Range in the Proof of Theorem 3.3 (`Section 3.2`, lines 747, 752; source label `Theorem 3.4`)

- **Compiled source (`Finaldraft7x7.tex`:747, 752, `arXiv:2507.18767v1`)**: Lists test points $t_k = \frac{k\pi}{2m + 2}$ for $0 \le k \le 2m - 1$ (and $0 \le l < m$ for even indices $k = 2l$).
- **Counterexample**: Those $2m$ points form only $2m - 1$ subintervals, missing the final interval $(t_{2m-1}, t_{2m})$. For $m = 1$ (`jacobi7 3 4 5`), [`erratum_withESE_testpoint_range`](Papers/arxiv_2507_18767/ErrataWitnesses.lean#L965-L1025) proves that $k < 2$ spans $(0, \pi/4)$, which contains at most one of the two ESE times, whereas a second ESE time lies in $(\pi/4, \pi/2)$ between $t_1 = \pi/4$ and $t_2 = \pi/2$.
- **Amended formalization**: Uses $0 \le k \le 2m$ ($0 \le l \le m$ for even indices) in [`amp7_withESETestPoint_even_pos`](Papers/arxiv_2507_18767/WithESE.lean#L418-L442) and [`ese_count_withESE_family`](Papers/arxiv_2507_18767/WithESE.lean#L663-L690).

### 5. Figure 6 Caption (`Section 4`, line 785)

- **Compiled source (`Finaldraft7x7.tex`:785, `arXiv:2507.18767v1`)**: Captions Figure 6 (`figure147.eps`) as *"Instance of ESE for $J$ with spectrum $\{0, \pm 1, \pm 4, \pm 7\}$"*.
- **Counterexample & note**: Both the plotted survival probability in Figure 6 and the surrounding discussion show that $\{0, \pm 1, \pm 4, \pm 7\}$ has **no** ESE. [`not_hasESE_spectrum_1_4_7`](Papers/arxiv_2507_18767/WithESE.lean#L896-L930) (and [`erratum_figure6_no_ese`](Papers/arxiv_2507_18767/ErrataWitnesses.lean#L1035-L1037)) proves `RealizesPST (jacobi7 1 4 7) Real.pi ∧ ¬ HasESE (jacobi7 1 4 7)`.

## Source & Attribution

- **Title**: *Early State Exclusion in 7-Qubit Spin Chains*
- **Author(s)**: Mia Gabriella Escobar, Valentin Garcia, Anastasiia Minenkova
- **Copyright**: Copyright © 2025 Mia Gabriella Escobar, Valentin Garcia, Anastasiia Minenkova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.18767 (`arXiv:2507.18767v1`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, algorithms, equations, remarks, theorems, conjectures, and concrete numerical examples from the compiled paper `Finaldraft7x7.tex` (`arXiv:2507.18767v1`). Every theorem in this paper formalization and its supporting `PaperLib` modules is proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized pillars.

Minor statement and proof discrepancies identified in `arXiv:2507.18767v1` are amended in the main theorems and documented with compiling counterexamples on canonical carriers in `## Formalization Notes`.

## Supporting Reusable Infrastructure (`PaperLib`)

General, paper-independent spectral and inverse-spectral results for finite real Jacobi matrices are formalized in:

- [`PaperLib/Analysis/Matrix/JacobiSpectrum.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/JacobiSpectrum.lean): three-term recurrence `Matrix.jacobiRecPoly`, equality with `charpoly`, strict eigenvalue simplicity and separation (`orderedEigenvalues`, `orderedEigenvector`), and the eigenvector endpoint product and alternating sign laws (`[H67]`).
- [`PaperLib/Analysis/Matrix/PersymmetricJacobi.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/PersymmetricJacobi.lean): reflection parity of eigenvectors, Christoffel spectral weights `jacobiWeight`, Stieltjes–de Boor–Golub reconstruction, Hochstadt's uniqueness theorem (`Matrix.hochstadt_uniqueness`, `[H74]`), Kay's perfect state transfer criterion (`Matrix.IsJacobiMatrix.realizesPST_iff_isPersymmetric_and_gaps`, `[Kay10]`), and affine spectral/time-evolution scaling laws.

## Paper Modules (`Papers/arxiv_2507_18767/`)

| Source Section | Main Formalized Results | Lean Module |
|:--- |:--- |:--- |
| Section 1 (`Finaldraft7x7.tex`:143–233) | `RealizesPST`, `IsEarliestPSTTime`, `HasESEAt`, `HasESE`, `realizesPST_iff_kay`, `IsSymmetricSpectrum`, `isEarliestPSTTime_pi_of_coprime`, `realizesPST_seven_coprime_iff`, `isEarliestPSTTime_pi_seven_of_coprime` | [SpinChain.lean](Papers/arxiv_2507_18767/SpinChain.lean) |
| Section 2 (`Finaldraft7x7.tex`:234–427) | Algorithm 1 (`symSpecAlgRec`, `symSpecAlgOffDiag`, `eq_symTridiag_symSpecAlg`), explicit reconstruction (`jacobi7`, `charpoly_jacobi7`, `eq_jacobi7_of_spectrum`), repaired Sylvester expansion (`exp_neg_I_smul_jacobi7_eq_sylvester`, `sylvester_inner_{zero,x,y,z}`), Eqs. `(2.1)`–`(2.2)` (`amp7`, `coeff7`, `amp7_eq_sum_coeff7`, `hasESE_jacobi7_iff`) | [SpinChain.lean](Papers/arxiv_2507_18767/SpinChain.lean) |
| Section 3.1 (`Remark 3.1`, `:433–446`) | Odd/even `t = π` derivatives (`amp7_iteratedDeriv_lt_six_eq_zero`, `amp7_iteratedDeriv_even_sign`, `amp7_iteratedDeriv_{six,ten}_pos`, `amp7_iteratedDeriv_{eight,twelve}_neg`) | [SpinChain.lean](Papers/arxiv_2507_18767/SpinChain.lean) |
| Section 3.1 (`Lemma 1`, `Theorem 3.2`, `:450–630`) | `two_mul_chebyshev_T_eq_U_sub_U`, `sinelemma_abs`, `sinelemma`, `noESEF`, `noESEG`, `amp7_noESE_pos` (small cases `m = 1, 2, 3` and Regions 1–3 for `m ≥ 4`), `not_hasESE_noESE_family` | [NoESE.lean](Papers/arxiv_2507_18767/NoESE.lean) |
| Section 3.2 (`Theorem 3.3`, source label `Theorem 3.4`, `:737–766`) | `withESEChebPoly`, `x_add_one_cube_dvd_withESEChebPoly`, `amp7_withESE_roots_ncard_le`, `withESETestPoint`, `amp7_withESETestPoint_{even_pos,odd_neg}`, `ese_count_withESE_family` (`2m` roots), `hasESE_withESE_family` | [WithESE.lean](Papers/arxiv_2507_18767/WithESE.lean) |
| Section 3.3 (`Rescaling and Translation`, `:768–770`) | General invariance (`{realizesPST,isEarliestPSTTime,hasESEAt,hasESE}_smul_add_smul_one_iff`) and centered family corollaries (`not_hasESE_centered_noESE_family`, `hasESE_centered_withESE_family`) | [SpinChain.lean](Papers/arxiv_2507_18767/SpinChain.lean), [NoESE.lean](Papers/arxiv_2507_18767/NoESE.lean), [WithESE.lean](Papers/arxiv_2507_18767/WithESE.lean) |
| Section 4 (`Observations and Future Work`, `:771–804`) | `SevenQubitESEConjecture`, verified concrete instances `not_hasESE_spectrum_1_2_3` (Fig. 2), `hasESE_spectrum_3_4_5` (Fig. 3), `not_hasESE_spectrum_1_4_7` (Fig. 6), `hasESE_spectrum_3_6_11` (Fig. 7), `hasESE_spectrum_3_4_9` (Fig. 8) | [WithESE.lean](Papers/arxiv_2507_18767/WithESE.lean) |
| Formalization notes Witnesses | Concrete canonical-carrier counterexamples for source discrepancies | [ErrataWitnesses.lean](Papers/arxiv_2507_18767/ErrataWitnesses.lean), `## Formalization Notes` |
| Root Entrypoint | Public re-export of all four paper modules | [../arxiv_2507_18767.lean](Papers/arxiv_2507_18767/) |
