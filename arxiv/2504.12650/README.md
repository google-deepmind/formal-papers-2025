# Tangent Space Parametrization for Stochastic Differential Equations on $\mathrm{SO}(n)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xi Wang and Victor Solo, *Tangent Space Parametrization for Stochastic Differential Equations on SO(n)* (`arXiv:2504.12650v1`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Tangent Space Parametrization for Stochastic Differential Equations on SO(n)*
- **Author(s)**: Xi Wang, Victor Solo
- **Copyright**: Copyright © 2025 Xi Wang, Victor Solo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.12650 (`arXiv:2504.12650v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, constructions, lemmas, and theorems in Sections II–V and Appendices A–B of `arXiv:2504.12650v1` under standard Lean axioms:

- **Geometry of $\mathrm{SO}(n)$ and Stratonovich-to-Itô conversion (Section II & Section V)**:
  Lie algebra $\mathfrak{so}(n)$, tangent space $T_R\mathrm{SO}(n)$, normal space $N_R\mathrm{SO}(n)$, Frobenius orthogonal projection $\Pi_R(A) = \frac{1}{2}(A - R A^T R)$, left-pullback formula $R_0^T \Pi_{R_0}(R_0 M) = \frac{1}{2}(M - M^T)$, canonical skew-symmetric basis $D_{rs} = E_{rs} - E_{sr}$ with Casimir identity $\sum_{r < s} D_{rs}^2 = -(n-1)I_n$, Stratonovich-to-Itô drift conversion, and exact drift formulas for Brownian motion on $\mathrm{SO}(n)$ and state-dependent Riemannian SGD on $\mathrm{SO}(n)$.
- **S-TaSP normal correction and geometry preservation (Theorem 1 & Appendices A–B)**:
  Symmetric normal correction $\mathbf{C} = \sqrt{I - Z^T Z} - I$ (`taspCorrection`), proof that $R_0 + R_0 Z + R_0 \mathbf{C} \in \mathrm{SO}(n)$ whenever $Z \in \mathfrak{so}(n)$ and $I - Z^T Z \succ 0$ (`add_mul_add_mul_taspCorrection_mem_specialOrthogonalGroup`), block-diagonal skew-symmetric matrix exponential formulas (`exp_blockSkewDiag`, `exp_conj_blockSkewDiag`), and the fourth-order Taylor remainder bound $\|\mathbf{C} - \frac{1}{2}Z^2\|_F \le \frac{1}{2}\|Z\|_F^4$ (`frobenius_norm_taspCorrection_sub_half_sq_le`).
- **Global strong existence and uniqueness on $\mathrm{SO}(n)$ (`IsSOItoSDESolution`)**:
  Under `Assumptions 1–2` and skew-symmetry (`IsSkewTangentCoeff`), global strong existence and pathwise uniqueness of the $\mathrm{SO}(n)$-valued Itô matrix SDE solution `IsSOItoSDESolution` are proved unconditionally from `Mathlib`, `TauCeti`, and `PaperLib` via clamped McShane–Whitney radial-cutoff Euclidean extension (`SdeExtension`), Frobenius orthogonality Lyapunov Itô generator annihilation for $V(M) = \|M^T M - I_n\|_F^2$ (`OrthogonalityLyapunov`), and everywhere-continuous $\mathrm{SO}(n)$-valued modification (`ContinuousUpgrade`, `SdeInvariance`) on the ambient null augmentation `ℱ.ambientNullAugmentation P` (and directly on `ℱ` whenever `ℱ` contains all ambient-measurable $P$-null events). Concrete non-degenerate $\mathrm{SO}(3)$ witnesses for both Section V-A Brownian motion and Section V-B state-dependent noise are verified in `Witnesses` and `ConvergenceWitnesses`.
- **S-TaSP scheme and strong convergence analysis (Section III, Section IV & Appendix B)**:
  Uniform grid discretization, geometry-preserving S-TaSP trajectory $\hat{R}(t) \in \mathrm{SO}(n)$ (`Algorithm 1`), Frobenius Lipschitz and boundedness assumptions (`Assumptions 1–2`), intermediate Euler–Itô process $R_\delta(t)$, Brownian maximal increment bound (`Appendix B Lemma 1`), five-term error decomposition, `Lemma 1` ($\mathbb{E}[\sup_{0 \le t \le T} \|\hat{R}(t) - R_\delta(t)\|_F^2] \le C_{\mathrm{lem1}}\,\delta^{1-\epsilon}$), unconditional and solution-parameterized `Lemma 2` ($\mathbb{E}[\sup_{0 \le t \le T} \|R_\delta(t) - R(t)\|_F^2] \le C_{\mathrm{lem2}}\,\delta^{1-\epsilon}$), and unconditional and solution-parameterized `Theorem 2` (strong convergence order $\frac{1-\epsilon}{2}$ for every $\epsilon \in (0, 1)$, `theorem2_tasp_strong_convergence`).

Section V figures (Figures 1–5) depict numerical simulations and empirical runtime plots rather than mathematical claims and are outside the formal theorem inventory.

## Formalization Notes

The following typographical discrepancies and formalization conventions in Xi Wang and Victor Solo, *Tangent Space Parametrization for Stochastic Differential Equations on SO(n)* (`arXiv:2504.12650v1`, `main_new.tex`) were identified and resolved during formalization, with compiling counterexamples on $\mathrm{SO}(2)$ in `Papers/arxiv_2504_12650/Errata.lean`:

1. **Section II-A (`main_new.tex`, line 130) tangent projection formula**:
   - **Preprint statement**: Writes the orthogonal projection onto $T_R \mathrm{SO}(n)$ as $\Pi_R(X) = \frac{1}{2}(A - R^T A^T R)$ (with a typo in the argument symbol and a left transpose $R^T$ instead of $R$).
   - **Mathematical resolution**: Because $R \in \mathrm{SO}(n)$ satisfies $R^T R = R R^T = I$, the left-invariant orthogonal projection onto $T_R \mathrm{SO}(n) = \{R Z \mid Z^T = -Z\}$ is $\Pi_R(A) = \frac{1}{2}(A - R A^T R)$, for which $R^T \Pi_R(A) = \frac{1}{2}(R^T A - A^T R) \in \mathfrak{so}(n)$.
   - **Formalization**: Defined as `Papers.arxiv_2504_12650.tangentProjSO` in `Papers/arxiv_2504_12650/Geometry.lean`; disproved at $R = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in \mathrm{SO}(2)$ and $A = E_{00}$ in `Papers.arxiv_2504_12650.sourceTangentProjTypo_not_mem_tangentSpaceSO` (`Papers/arxiv_2504_12650/Errata.lean`), where the preprint's formula produces a nonzero element of $N_R \mathrm{SO}(2) \setminus T_R \mathrm{SO}(2)$.

2. **Theorem 1 (`main_new.tex`, line 165) normal-space membership phrasing**:
   - **Preprint statement**: States "the normal correction term $\mathbf{C}_0 \in N_{R_0} \mathrm{SO}(n)$" where $\mathbf{C} = \sqrt{I - \mathcal{Z}^T \mathcal{Z}} - I$ (while line 161 writes $R_0 \mathbf{C} \in N_{R_0} \mathrm{SO}(n)$).
   - **Mathematical resolution**: $\mathbf{C} = \sqrt{I - Z^T Z} - I$ is a symmetric matrix in $\mathrm{Sym}(n) = N_I \mathrm{SO}(n)$, and the corresponding normal tangent-bundle vector at $R_0 \in \mathrm{SO}(n)$ is $R_0 \mathbf{C} \in N_{R_0} \mathrm{SO}(n)$.
   - **Formalization**: Proved as `Papers.arxiv_2504_12650.taspCorrection_mem_symmSubmodule` and `Papers.arxiv_2504_12650.mul_taspCorrection_mem_normalSpaceSO` in `Papers/arxiv_2504_12650/Correction.lean`; demonstrated at $R_0 = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in \mathrm{SO}(2)$ and $Z = \frac{1}{2}(E_{01} - E_{10})$ in `Papers.arxiv_2504_12650.taspCorrection_not_mem_normalSpaceSO` (`Papers/arxiv_2504_12650/Errata.lean`).

3. **Section V-B (`main_new.tex`, line 358) Stratonovich-to-Itô drift coefficient**:
   - **Preprint statement**: For $B_{rs}(R) = \tau(R) D_{rs}$ ($r < s$) with $\tau(R) = \frac{1}{2} - \frac{1}{2n}\mathrm{tr}(R)$, writes $B_{o,I}(R) = -\log(R) + \frac{\tau(R)}{2n}(R - R^T) - \tau^2(R)\frac{n-1}{2} I$.
   - **Mathematical resolution**: Differentiating $B_{rs}(R) = \tau(R) D_{rs}$ along $R B_{rs}(R) = \tau(R) R D_{rs}$ yields $K_{rs}(R) = -\frac{\tau(R)}{2n}\mathrm{tr}(R D_{rs}) D_{rs} = \frac{\tau(R)}{2n}(R - R^T)_{rs} D_{rs}$, so the Stratonovich-to-Itô correction $\frac{1}{2}\sum_{r < s} K_{rs}(R)$ equals $\frac{\tau(R)}{4n}(R - R^T)$ (with denominator $4n$ rather than $2n$).
   - **Formalization**: Proved as `Papers.arxiv_2504_12650.stateDepItoDrift_eq_stratonovichToItoDrift` in `Papers/arxiv_2504_12650/Geometry.lean`, and distinguished from the preprint expression on $\mathrm{SO}(2)$ at $R = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ in `Papers.arxiv_2504_12650.stateDepItoCorrection_ne_sourceTypo` (`Papers/arxiv_2504_12650/Errata.lean`).

4. **Algorithm 1 (`main_new.tex`, lines 212–217) rare non-positive-definite event**:
   - **Preprint statement**: Algorithm 1 specifies Gaussian resampling ("Repeat Step 4") whenever $I - Z_m^T Z_m$ is not positive definite, whereas Appendix B (`lines 469–525`) omits this rare event and uses the un-resampled Brownian increments $\Delta W_m$ directly.
   - **Mathematical resolution**: Resampling $\epsilon_{j,m}$ independently of the driving Brownian motion $W$ would break the strong pathwise coupling between $\hat{R}(t)$ and $R(t)$ required for strong convergence (and could fail to terminate for large $\delta$ when $\|B_e(\hat{R}_m)\delta\|_{\mathrm{op}} \ge 1$ outside the noise span). Instead, `taspStep` (`Papers/arxiv_2504_12650/Correction.lean`) uses no-op step rejection ($\hat{R}_{m+1} = \hat{R}_m$) when $I - Z_m^T Z_m \not\succ 0$, which keeps $\hat{R}_m \in \mathrm{SO}(n)$ unconditionally for all $\delta > 0$, preserves strong coupling to $W$, satisfies the same global fourth-order Taylor bound (`frobenius_norm_taspStep_sub_taylor_le`), and agrees step-for-step with Algorithm 1 on the event $\bigcap_{m < M} \{I - Z_m^T Z_m \succ 0\}$, whose complement has probability $\mathcal{O}(\delta^3)$ (`Papers.arxiv_2504_12650.prob_exists_not_posDef_taspTangentIncrement_le` in `Papers/arxiv_2504_12650/Convergence.lean`).

5. **Algorithm 1 (`main_new.tex`, lines 207 & 219) vs. Appendix B (`lines 487–492`) trajectory indexing**:
   - **Preprint statement**: Algorithm 1 line 207 loops $m = 0, \dots, M$ and line 219 defines $\hat{R}(t) = \hat{R}_m$ on $((m-1)\delta, m\delta]$, which is anticipating on $(0, \delta]$ and would prevent $\mathcal{F}_t$-adaptedness of the Itô integral in $R_\delta(t)$ (`lines 241–242`), whereas Appendix B (`lines 487–492`) uses $\hat{R}(t) = \hat{R}_m$ on $[m\delta, (m+1)\delta]$ (for $m = 0, \dots, M-1$).
   - **Formalization**: Both trajectories are formalized in `Papers/arxiv_2504_12650/Scheme.lean`—the adapted càdlàg trajectory `taspTraj` on $[m\delta, (m+1)\delta)$ (matching Appendix B and `R_\delta(t)`) and the left-continuous trajectory `taspTrajAlg1` on $((m-1)\delta, m\delta]$ (matching Algorithm 1 line 219, with $\hat{R}_0$ at $t=0$)—and Theorem 2 strong convergence at order $\frac{1-\epsilon}{2}$ is proved for both (`theorem2_tasp_strong_convergence` and `theorem2_tasp_strong_convergence_alg1` in `Papers/arxiv_2504_12650/Convergence.lean`).

6. **Lemma 2 and Theorem 2 (`main_new.tex`, lines 262–276) usual-conditions filtration & minor notation**:
   - Constructing an everywhere-continuous, everywhere-$\mathrm{SO}(n)$-valued strong solution `IsSOItoSDESolution` from an almost-surely continuous Picard solution requires modifying paths on a $P$-null set; accordingly, unconditional existence and uniqueness (`lemma2_eulerIto_sub_sol_bound`, `theorem2_tasp_strong_convergence`) are stated on the standard ambient null-augmented filtration `ℱ.ambientNullAugmentation P` (usual conditions), while raw-filtration `*_of_solution` and `*_of_nullComplete` theorems are also proved directly on `ℱ`.
   - Minor notation typos in `main_new.tex` (missing $\|\cdot\|_F$ bars and $B_J$ in Assumption 1 `lines 230–231`; omitted $\partial$ in $\frac{\partial B_j}{R_{rs}}$ at `line 146` and time dependence in `line 136`; and $\hat{R}(t) - R_\delta(t)$ on the LHS of the triangle inequality at `line 246`) are resolved to their standard mathematical meanings in `Scheme.lean`, `Geometry.lean`, and `Convergence.lean`.

## Module Map

- `Papers/arxiv_2504_12650/Geometry.lean`: $\mathfrak{so}(n)$, $T_R\mathrm{SO}(n)$, $N_R\mathrm{SO}(n)$, orthogonal projections, canonical basis $D_{rs}$, Casimir sum, Stratonovich-to-Itô conversion, and Section V drift identities.
- `Papers/arxiv_2504_12650/Correction.lean`: Theorem 1 (`thm:correction`), totalized `taspStep`, Appendix A block-diagonal exponential formulas, and Appendix B Lemma 2 fourth-order remainder bound.
- `Papers/arxiv_2504_12650/OrthogonalityLyapunov.lean`: Frobenius orthogonality Lyapunov function $V(M) = \|M^T M - I_n\|_F^2$, $C^2$ regularity, Itô generator annihilation, and continuous-path $\mathrm{SO}(n)$ invariance.
- `Papers/arxiv_2504_12650/Scheme.lean`: S-TaSP scheme (`Algorithm 1`, both `taspTraj` and `taspTrajAlg1`), Assumptions 1–2, intermediate process $R_\delta(t)$, five-term error decomposition, and Appendix B Lemma 1 Brownian maximal increment bound.
- `Papers/arxiv_2504_12650/SdeExtension.lean`: Globally Lipschitz, bounded, skew-symmetric extension of SDE coefficients from $\mathrm{SO}(n)$ to $\mathbb{R}^{n \times n} \simeq \mathbb{R}^{n^2}$.
- `Papers/arxiv_2504_12650/ContinuousUpgrade.lean`: Everywhere-continuous adapted $\mathrm{SO}(n)$ modification on ambient null-augmented and null-complete filtrations.
- `Papers/arxiv_2504_12650/GridAdaptedness.lean`: Discrete grid filtration $\mathcal{G}_k = \mathcal{F}_{k\delta}$ and measurability of S-TaSP iterates.
- `Papers/arxiv_2504_12650/MartingaleMoments.lean`: Discrete predictable martingale $L^2$ maximal inequalities and Gaussian/Brownian increment fourth- and eighth-moment estimates.
- `Papers/arxiv_2504_12650/ErrorComponents.lean`: Maximal $L^2$ bounds for the three discrete error sums in Appendix B.
- `Papers/arxiv_2504_12650/Lemma1Bound.lean`: Proof of Lemma 1 (`lemma1_tasp_sub_eulerIto_bound`).
- `Papers/arxiv_2504_12650/ConvergenceHelpers.lean`: Strong Itô SDE solution structure (`IsSOItoSDESolution`) and pathwise supremum helpers for $R_\delta(t) - R(t)$.
- `Papers/arxiv_2504_12650/SdeIntegralHelpers.lean`: Simultaneous a.s. SDE integral identities, supremum measurability (`measurable_sSup_taspTraj_sub_sol`, `measurable_sSup_taspTrajAlg1_sub_sol`), and Doob–Itô difference bounds.
- `Papers/arxiv_2504_12650/SdeInvariance.lean`: Global strong existence, $\mathrm{SO}(n)$-invariance, and pathwise uniqueness producing `IsSOItoSDESolution` unconditionally on `ℱ.ambientNullAugmentation P` and directly on null-complete filtrations.
- `Papers/arxiv_2504_12650/Lemma2Bound.lean`: Solution-parameterized proof of Lemma 2 (`lemma2_eulerIto_sub_sol_bound_of_solution`).
- `Papers/arxiv_2504_12650/Convergence.lean`: Unconditional and solution-parameterized statements of Lemma 2 (`lemma2_eulerIto_sub_sol_bound`) and Theorem 2 (`theorem2_tasp_strong_convergence`, `theorem2_tasp_strong_convergence_alg1`), plus the $\mathcal{O}(\delta^3)$ rare-event positive-definiteness bound (`prob_exists_not_posDef_taspTangentIncrement_le`).
- `Papers/arxiv_2504_12650/Witnesses.lean`: Non-degenerate $\mathrm{SO}(3)$ coefficient properties (`IsSkewTangentCoeff`, `IsFrobeniusLipschitzCoeff`, `IsFrobeniusBoundedCoeff`) and canonical 3D Wiener space hypotheses for Section V-A (`eq:son_bm`) and Section V-B (`eq:sgd-s`).
- `Papers/arxiv_2504_12650/ConvergenceWitnesses.lean`: Concrete strong-solution (`IsSOItoSDESolution`) and `Theorem 2` convergence witnesses on $\mathrm{SO}(3)$ over 3D Wiener space.
- `Papers/arxiv_2504_12650/Errata.lean`: Compiling counterexamples on $\mathrm{SO}(2)$ for typographical discrepancies in `arXiv:2504.12650v1`.
