# Bilinear Quadratic Output Systems and Balanced Truncation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Heike Faßbender, Serkan Gugercin, and Till Peters**, *"Bilinear quadratic output systems and balanced truncation"* (`arXiv:2507.03684v1`).

## Formalization Notes

The notes below record four minor typographical or hypothesis details encountered when formalizing Heike Faßbender, Serkan Gugercin, and Till Peters, *"Bilinear quadratic output systems and balanced truncation"* (`arXiv:2507.03684v1`, compiled source `bqo_bt.tex`). None of these items affect the main balanced-truncation framework or conclusions of the paper.

---

### 1. Column Dimension of `\bar{Q}^S_i` in Equation (3.16)

- **Source location (`arXiv:2507.03684v1`)**: Section 3.2.1, Equation (3.16) (`bqo_bt.tex` line 441).
- **Observation**: The general recursive formula writes
  $$\bar{Q}^S_i(t_1, \dots, t_i) = e^{A^T t_i}\bigl[\mathcal{N}_T (I_m \otimes \bar{Q}^S_{i-1}),\ \mathcal{M}(I_p \otimes \bar{P}_{i-1})\bigr] \in \mathbb{R}^{n \times 2 p m^{i-1}}.$$
  Because $\bar{Q}^S_1 \in \mathbb{R}^{n \times p}$ and $\bar{P}_{i-1} \in \mathbb{R}^{n \times m^{i-1}}$, horizontal concatenation of $m$ blocks of width $\mathrm{cols}(\bar{Q}^S_{i-1})$ with $p$ blocks of width $m^{i-1}$ satisfies $c_1 = p$ and $c_i = m c_{i-1} + p m^{i-1}$, giving $c_i = i p m^{i-1}$ (which agrees with $2 p m^{i-1}$ at $i = 2$, line 438, and equals $3 p m^2$ at $i = 3$).
- **Lean counterexample and sharp formula**:
  - Counterexample at $i = 3$ ($k = 2$, $m = p = 1$): `Papers.arxiv_2507_03684.barQSCol_three_counterexample` in `Papers/arxiv_2507_03684/LyapunovUniqueness.lean`.
  - Exact column-count formula `Fintype.card (BarQSCol m p k) = (k + 1) * Fintype.card p * Fintype.card m ^ k`: `Papers.arxiv_2507_03684.card_barQSCol` in `Papers/arxiv_2507_03684/LyapunovUniqueness.lean`.

---

### 2. Symmetric-Matrix Domain in Theorem 4.2

- **Source location (`arXiv:2507.03684v1`)**: Section 4, Theorem 4.2 (`bqo_bt.tex` lines 796–804).
- **Observation**: Theorem 4.2 quotes Theorem 4.1 of T. Damm (*SIAM J. Matrix Anal. Appl.* 30(3):1265–1286, 2008) for arbitrary linear maps $\mathcal{L}_A, \Pi : \mathbb{R}^{n \times n} \to \mathbb{R}^{n \times n}$ satisfying $X \ge 0 \implies \Pi(X) \ge 0$ (where $X \ge 0$ denotes symmetric positive semidefinite matrices, `bqo_bt.tex` line 222). In Damm (2008, Section 2 and Theorem 4.1), the ambient space is an ordered Hilbert space $(E, \le)$ ordered by a proper self-dual cone $E_+$, which for real matrices is the symmetric subspace $\mathcal{S}_n \subset \mathbb{R}^{n \times n}$ (or Complex Hermitian matrices $\mathcal{H}_n \subset \mathbb{C}^{n \times n}$). On the full space $\mathbb{R}^{n \times n}$ with $n \ge 2$, a linear map $\Pi$ vanishing on all symmetric matrices vacuously satisfies $X \ge 0 \implies \Pi(X) = 0 \ge 0$, yet can act with arbitrary positive eigenvalues on skew-symmetric matrices so that conditions (1)–(3) hold while conditions (4) ($\sigma(\mathcal{L}_A + \Pi) \subset \mathbb{C}_-$) and (5) ($\rho(\mathcal{L}_A^{-1}\Pi) < 1$) fail. For the completely positive Kraus operators $\Pi(X) = \sum_{k=1}^m N_k X N_k^T$ used in Theorem 4.3, all five conditions hold on both $\mathcal{S}_n$ and $\mathbb{R}^{n \times n}$.
- **Lean counterexample and amended statements**:
  - Counterexample on $\mathbb{R}^{2 \times 2}$ with Hurwitz-stable $A = -I_2$ and $\Pi(X) = 5(X - X^T)$: `Matrix.positiveLyapunov_finTwo_skewPerturbation_witness` in `PaperLib/Analysis/Matrix/PositiveLyapunov/Kraus.lean`.
  - Five-way equivalence on the symmetric space `symMatrixSubmodule n ℝ`: `Matrix.tfae_positiveLyapunov_sym` in `PaperLib/Analysis/Matrix/PositiveLyapunov/Symmetric.lean`.
  - Full-space five-way equivalence for Kraus operators $\Pi(X) = \sum_k N_k X N_k^T$ on `Matrix n n ℝ`: `Matrix.tfae_positiveLyapunov_kraus` in `PaperLib/Analysis/Matrix/PositiveLyapunov/Kraus.lean`.

---

### 3. Nonzero State Condition `x_0 ≠ 0` and Stability of `A` in Theorem 6.1(a)

- **Source location (`arXiv:2507.03684v1`)**: Section 6, Theorem 6.1(a) (`bqo_bt.tex` line 971).
- **Observation**: Theorem 6.1(a) states that if $P \ge 0$ solves $A P + P A^T + \sum_{k=1}^m N_k P N_k^T + B B^T = 0$ and $x_0 \in \ker(P)$, then $x_0$ is unreachable ($L_c(x_0) = \infty$). Two standard hypotheses from the cited Theorem 3.1 of Benner, Damm, and Redmann Cruz (2011) are needed:
  1. $x_0 \neq 0$ (explicitly assumed in Benner–Damm 2011, Theorem 3.1(i): $0 \neq x_0 \in \ker(P)$), because $0 \in \ker(P)$ always has zero reachability energy $L_c(0) = 0$ via the trivial trajectory $x \equiv 0$, $u \equiv 0$; and
  2. Hurwitz stability of $A$, since for unstable $A$ (e.g. $A = 1$, $B = 0$, $N = 0$, $P = 0$) a nonzero state $x_0 = 1 \in \ker(P)$ is reached from $x(-\infty) = 0$ at zero control cost via $x(t) = e^t$, $u \equiv 0$.
- **Lean counterexamples and amended statements**:
  - Standing-assumption-compliant $2 \times 2$ BQO system witness (`A` Hurwitz stable, `M_j` symmetric, `ExistsReachGramian sys`, `B ≠ 0`, `N ≠ 0`) with $x_0 = 0 \in \ker(P)$ and $L_c(0) = 0$: `Papers.arxiv_2507_03684.not_isUnreachable_zero_system_witness` in `Papers/arxiv_2507_03684/LyapunovUniqueness.lean` (and `Papers.arxiv_2507_03684.not_isUnreachable_zero_witness_fin_two` in `Papers/arxiv_2507_03684/EnergyFunctionals.lean`).
  - Unstable-$A$ witness with $x_0 \neq 0$: `Papers.arxiv_2507_03684.not_isUnreachable_unstable_witness_fin_one` in `Papers/arxiv_2507_03684/EnergyFunctionals.lean`.
  - Amended statements with $A$ Hurwitz stable and $x_0 \neq 0$: `Papers.arxiv_2507_03684.isUnreachable_of_lyapunov` in `Papers/arxiv_2507_03684/EnergyFunctionals.lean` and `Papers.arxiv_2507_03684.isUnreachable_of_ker_reachGramian` in `Papers/arxiv_2507_03684/LyapunovUniqueness.lean`.

---

### 4. Missing Right Factor `A` in the Rescaled `\tilde{Q}^A` Display (Section 7)

- **Source location (`arXiv:2507.03684v1`)**: Section 7, third equation of the unnumbered display on `bqo_bt.tex` line 1079.
- **Observation**: Under the input rescaling $\tilde{N}_k = \gamma N_k$, $\tilde{B} = \gamma B$ ($0 < \gamma < 1$), line 1079 prints
  $$A^T \tilde{Q}^A + \tilde{Q}^A + \sum_{j=1}^p M_j \tilde{P} M_j + C^T C = 0,$$
  omitting the right factor $A$ on the second term $\tilde{Q}^A A$ from Equation (3.30).
- **Lean counterexample and amended statement**:
  - Counterexample on a Hurwitz-stable $2 \times 2$ BQO system with $\gamma = 1/2 \in (0, 1)$, symmetric $M \neq 0$, and nonzero $B, C, N$: `Papers.arxiv_2507_03684.obsAltGramian_rescaleInput_missing_A_counterexample` in `Papers/arxiv_2507_03684/LyapunovUniqueness.lean`.
  - Repaired rescaled Lyapunov equation with $\tilde{Q}^A A$: `Papers.arxiv_2507_03684.obsAltGramian_rescaleInput_lyapunov` in `Papers/arxiv_2507_03684/TruncatedGramians.lean`.

## Source & Attribution

- **Title**: *Bilinear quadratic output systems and balanced truncation*
- **Authors**: Heike Faßbender (TU Braunschweig), Serkan Gugercin (Virginia Tech), and Till Peters (TU Braunschweig)
- **Copyright**: Copyright © 2025 Heike Faßbender, Serkan Gugercin, and Till Peters, retained under CC BY 4.0
- **Source**: https://arxiv.org/abs/2507.03684 (`arXiv:2507.03684v1`, submitted 4 July 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2507_03684.lean` and `Papers/arxiv_2507_03684/*.lean` together with `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2507.03684v1` by translating and formalizing its definitions, algorithms, theorems, and proofs into Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

Every theorem, lemma, corollary, remark, and algebraic balanced-truncation algorithm in Sections 1–7 of `arXiv:2507.03684v1` is formalized in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero imported `megatheorem`s, and zero open-conjecture assumptions:

- **Canonical mathematical carriers**: State-space systems `Papers.arxiv_2507_03684.System n m p` are represented over concrete `Mathlib` matrices (`Matrix n n ℝ`, `Matrix n m ℝ`, `Matrix p n ℝ`), spectral `ℓ²` operator norms (`Matrix.Norms.L2Operator`), matrix exponentials (`NormedSpace.exp`), improper Bochner integrals over nonnegative orthants (`[0, ∞)^k`), unconditionally summable matrix series (`∑'`), and `L²` Carathéodory trajectories on `(-∞, 0]` and `[0, ∞)`.
- **Section 7 scope boundary**: All mathematical statements in Section 7 (Numerical Experiments) — input rescaling `u ↦ γ⁻¹ u`, the adapted generalized Lyapunov equations, quadratic scaling `Γ_P(γ) = γ² Γ_P`, existence of a stabilizing rescaling factor `γ ∈ (0, 1)`, and the discrete heat-equation quadratic-output identity and Loewner inequality — are formalized. Empirical MATLAB timings and numerical simulation error plots (Tables 1–2 and Figures 1–5) are numerical illustrations rather than formal theorems.
- **Intended-domain non-vacuity**: `Papers.arxiv_2507_03684.mimoBQOWitness` (`Papers.arxiv_2507_03684.mimoBQOWitness_spec`) exhibits a concrete coupled multi-input multi-output (`n = 2, m = 2, p = 2`) system that is neither purely bilinear (`M ≠ 0`) nor linear quadratic output (`N ≠ 0`), satisfies the strict small-gain condition `Γ_{Q^S} < 2α / β²`, is controllable and observable, and possesses unique symmetric positive-definite Gramians `P`, `Q^S = Q^P`, and `Q^A` (with `Q^A_T ≠ Q^A` verified by `Papers.arxiv_2507_03684.truncObsAltGramian_ne_obsAltGramian_witness`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2507.03684v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| **Sections 1–2**: BQO state-space model, symmetrization, bilinear / LQO / port-Hamiltonian specializations, Kronecker spectral norm identities, Lemma 2.1 | `Papers/arxiv_2507_03684/Defs.lean` | `Papers.arxiv_2507_03684.System`, `Papers.arxiv_2507_03684.System.symmetrize`, `Papers.arxiv_2507_03684.System.ofBilinear`, `Papers.arxiv_2507_03684.System.ofLQO`, `Papers.arxiv_2507_03684.System.ofPortHamiltonian`, `Papers.arxiv_2507_03684.l2_opNorm_one_kronecker`, `Papers.arxiv_2507_03684.blockRow_mul_one_kronecker_mul_blockCol` |
| **Section 3**: Multi-time kernels (`\bar{P}_i`, `\bar{Q}^S_i`, `\bar{Q}^B_i`, `\bar{Q}_{i,j}`, `\bar{Q}^A_i`, `\bar{Q}^M_i`), Definitions 3.1, 3.3, 3.5, and 3.6, Theorems 3.2, 3.4, 3.7, and 3.8, Remarks 3.1, 3.2, and 3.3 | `Papers/arxiv_2507_03684/Defs.lean`, `Papers/arxiv_2507_03684/TruncatedGramians.lean`, `Papers/arxiv_2507_03684/LyapunovUniqueness.lean` | `Papers.arxiv_2507_03684.reachGramian`, `Papers.arxiv_2507_03684.obsStdGramian`, `Papers.arxiv_2507_03684.obsPadhiGramian`, `Papers.arxiv_2507_03684.obsAltGramian`, `Papers.arxiv_2507_03684.obsMixedGramian`, `Papers.arxiv_2507_03684.reachGramian_lyapunov`, `Papers.arxiv_2507_03684.obsStdGramian_lyapunov`, `Papers.arxiv_2507_03684.obsAltGramian_lyapunov`, `Papers.arxiv_2507_03684.obsMixedGramian_lyapunov`, `Papers.arxiv_2507_03684.obsStdTerm_eq_obsBilinearTerm_add_sum_obsPadhiPairTerm`, `Papers.arxiv_2507_03684.existsUnique_obsAlt_lyapunov_of_isSymmOutput` |
| **Section 4 (Existence)**: Exponential decay `IsExpStableWith`, Theorem 4.1(a)–(c), Remark 4.1 sum-of-squares bounds, Corollary 4.4 (`Q^S = Q^P`) | `Papers/arxiv_2507_03684/GramianExistence.lean` | `Papers.arxiv_2507_03684.IsExpStableWith`, `Papers.arxiv_2507_03684.gammaP`, `Papers.arxiv_2507_03684.gammaQS`, `Papers.arxiv_2507_03684.gammaQA`, `Papers.arxiv_2507_03684.existsReachGramian_of_gammaP_lt`, `Papers.arxiv_2507_03684.existsObsStdGramian_of_gammaQS_lt`, `Papers.arxiv_2507_03684.existsObsPadhiGramian_of_gammaQS_lt`, `Papers.arxiv_2507_03684.existsObsAltGramian_of_gammaQA_lt`, `Papers.arxiv_2507_03684.obsStdGramian_eq_obsPadhiGramian` |
| **Section 4 (Positive-Operator Lyapunov Stability & Uniqueness)**: Theorem 4.2, fixed-point partial-sum convergence, Theorem 4.3(a)–(b) | `PaperLib/Analysis/Matrix/PositiveLyapunov/{Symmetric,Kraus}.lean`, `Papers/arxiv_2507_03684/LyapunovUniqueness.lean` | `Matrix.tfae_positiveLyapunov_sym`, `Matrix.tfae_positiveLyapunov_kraus`, `Papers.arxiv_2507_03684.tendsto_reachPartialSum`, `Papers.arxiv_2507_03684.tendsto_obsStdPartialSum`, `Papers.arxiv_2507_03684.norm_lyapunovInv_comp_kraus_le`, `Papers.arxiv_2507_03684.existsUnique_reachGramian_lyapunov`, `Papers.arxiv_2507_03684.existsUnique_obsStdGramian_lyapunov_of_isSymmOutput` |
| **Section 5**: Truncated Gramians `P_T`, `Q^S_T`, `\hat{Q}^P`, `Q^P_T`, `Q^A_T`, Cholesky RHS factorization, Algorithms 5.1–5.4, identity `Q^A_T = \hat{Q}^P` and `Q^A_T ≠ Q^A` | `Papers/arxiv_2507_03684/TruncatedGramians.lean`, `Papers/arxiv_2507_03684/LyapunovUniqueness.lean` | `Papers.arxiv_2507_03684.truncReachGramian_lyapunov`, `Papers.arxiv_2507_03684.truncReachRHSFactor_mul_transpose`, `Papers.arxiv_2507_03684.truncObsStdGramian_lyapunov`, `Papers.arxiv_2507_03684.truncObsPadhiGramian_lyapunov`, `Papers.arxiv_2507_03684.truncObsAltGramian_lyapunov`, `Papers.arxiv_2507_03684.truncObsAltGramian_eq_hatObsPadhiGramian`, `Papers.arxiv_2507_03684.truncObsAltGramian_ne_obsAltGramian_witness` |
| **Section 6**: Nonlinear reachability and observability energy functionals, Theorem 6.1(a)–(d), `α > 0` counterexample for `Q^A`, square-root balanced truncation `BT_BQO` (Algorithm 6.1), Loewner and Hankel singular value comparisons (Remark 6.1) | `Papers/arxiv_2507_03684/EnergyFunctionals.lean`, `Papers/arxiv_2507_03684/BalancedTruncation.lean`, `Papers/arxiv_2507_03684/LyapunovUniqueness.lean` | `Papers.arxiv_2507_03684.isUnreachable_of_lyapunov`, `Papers.arxiv_2507_03684.homObsEnergyFunctional_eq_zero_of_lyapunov`, `Papers.arxiv_2507_03684.obsEnergyFunctional_zero_eq_zero_of_lyapunov_standard`, `Papers.arxiv_2507_03684.obsEnergyFunctional_zero_eq_zero_of_lyapunov_alt`, `Papers.arxiv_2507_03684.altGramian_homObs_counterexample_fin_two`, `Papers.arxiv_2507_03684.btLeftProjTranspose_mul_btRightProj`, `Papers.arxiv_2507_03684.bt_trunc_balancing`, `Papers.arxiv_2507_03684.btReducedSystem`, `Papers.arxiv_2507_03684.hankelSingularValues_mono` |
| **Section 7**: Input rescaling `u ↦ γ⁻¹ u`, adapted Lyapunov equations, rescaled `Γ_P` bound, discrete heat-equation quadratic outputs | `Papers/arxiv_2507_03684/TruncatedGramians.lean`, `Papers/arxiv_2507_03684/LyapunovUniqueness.lean` | `Papers.arxiv_2507_03684.System.rescaleInput`, `Papers.arxiv_2507_03684.reachGramian_rescaleInput_lyapunov`, `Papers.arxiv_2507_03684.obsStdGramian_rescaleInput_lyapunov`, `Papers.arxiv_2507_03684.obsAltGramian_rescaleInput_lyapunov`, `Papers.arxiv_2507_03684.gammaP_rescaleInput`, `Papers.arxiv_2507_03684.exists_rescaleInput_existsReachGramian`, `Papers.arxiv_2507_03684.heatAverageOutput_sq_eq`, `Papers.arxiv_2507_03684.heatQuadraticOutput_le` |
