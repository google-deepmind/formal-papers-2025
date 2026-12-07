# Formalization of *Approximate Factor Model with S-vine Copula Structure* (`arXiv:2508.11619v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Approximate Factor Model with S-vine Copula Structure*
- **Author(s)**: Jialing Han, Yu-Ning Li
- **Copyright**: Copyright © 2025 Jialing Han, Yu-Ning Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.11619 (`arXiv:2508.11619v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the definitions, sound propositions, repaired PCA consistency and uniform
CDF/entropy convergence results, explicit M-vine constructions matching all structural vine
diagrams, joint non-vacuity witnesses (`K = 1` and `K = 2`), and machine-checked refutations of
false literal claims in Jialing Han and Yu-Ning Li, *Approximate Factor Model with S-vine Copula
Structure* (`arXiv:2508.11619v1`, compiled source `MainScript-July.tex`).

**Important scope notice (refuted key claims):** Several key compiled claims in `arXiv:2508.11619v1`
(`Lemma B.1` eq. `(B.1)`, `Lemma B.2`, `Lemma B.4`, `Theorem 4.1` eq. `(4.5)`, `Theorem 4.2`,
`Proposition C.1(iii)`, and the literal uncentered/sign-unaligned/unenveloped statements of
`Lemma A.1`, `Proposition 1` eqs. `(4.3)`–`(4.4)`, `Theorem 4.1` eq. `(4.6)`, and `Lemma B.6(i)`
eqs. `(1)`–`(2)`) are mathematically false under all standing and local hypotheses of the paper.
Every refuted claim is disproved via a public, zero-`sorry`, standard-Lean-axiom theorem in
`namespace Papers.arxiv_2508_11619` together with standing-hypothesis non-vacuity witnesses
(`exists_nontrivial_joint_model_k1`, `exists_nontrivial_joint_model_k2`, `propC1_part_iii_nonvacuous`,
`lemmaB6_part_i_eq1_uniform_nonvacuous`, `lemmaB6_part_i_eq1_uniform_rot_nonvacuous`,
`thm4_1_eq4_6_repaired_k2_nonvacuous`). Where a sharp repair exists (`Definition 1` tree count,
`Lemma A.1`, `Proposition 1`, `Theorem 4.1` eq. `(4.6)`, `Lemma B.6(i)` eq. `(1)`, and
`Proposition C.1(iii)`), both the refutation of the literal claim and the full proof of the sharp
repair are formalized. Downstream claims whose proofs strictly depend on irreparably refuted
claims (`Lemma B.3`, `Lemma B.6(ii)`) are recorded under `## Formalization Notes` below. Empirical
Monte Carlo simulation tables/boxplots and S&P 500 forecast plots (Sections 5–6, `fig3`, `fig4`,
`fig:box`, `fig:FQ`) are computational studies without mathematical proofs and are outside the
formalized theorems.

## Module Map

### Paper Modules (`Papers/arxiv_2508_11619/`)

| Module | Contents |
|---|---|
| `Defs.lean` | Probability-order relations (`TendstoInProb`, `IsBigOProb`, `IsSmallOProb`, `IsMuchLess`), `ApproxFactorProcess`, PCA estimators (`pcaSampleGram`, `IsPCAFactors`, `rotMatrixNT`, `rotMatrix0`, `icScore`), empirical CDF/KDE/entropy/likelihood (`hatG`, `tildeG`, `hatDensity`, `hatDensityLOO`, `hatEntropy`, `quasiLogLik`), and `Assumption1`, `Assumption2`, `Assumption3`. |
| `DefsVine.lean` | Iterated regular-vine nodes (`VNode`), complete unions, conditioning/conditioned sets, `PreVine`, `IsRVine`, time-shift equivalence, `SVine`, `VineCopulaFamily`, `IsVineCopulaRealization`, `IsMarkovianSVineModel` (`Definition 1`), and spherical parameterization `sphericalRotMatrix` (eq. `(C.2)`). |
| `NonVacuityHelpers.lean` | Smooth compactly supported bump density `rhoBump` on `[-1, 1]`, probability measure `nuBump`, `C^2` bounds, moments, log-moment bounds, `Assumption2` witness, and asymptotic rate sequences `TSeq`, `NSeq`, `bSeq`. |
| `NonVacuityProcess.lean` | Bi-infinite i.i.d. product processes, Rademacher error helpers (`nuBoolSeq`, `boolRad`, `omegaProdMeasure`, `boolRad_mean_zero`, `boolRad_F_uncorr`, `boolRad_lam_eps_moment`, `boolRad_quad_moment`), stationarity, zero `β`-mixing (`stationary_and_betaMixing_of_infinitePi`), and Markovian S-vine realization for independent factors (`isMarkovianSVineModel_indep`). |
| `NonVacuityK1.lean` | Joint standing-hypothesis non-vacuity witness for `K = 1` (`exists_nontrivial_joint_model_k1`) satisfying `Definition 1`, `Assumptions 1–3`, eq. `(C.2)`, and $T^{4/\delta_\varepsilon+1} \ll N \ll \exp(T^{1/5})$. |
| `NonVacuityK2.lean` | Joint standing-hypothesis non-vacuity witness for `K = 2` (`model2_joint_props`, `exists_nontrivial_joint_model_k2`) with distinct eigenvalues of $\Sigma_\Lambda^{1/2}\Sigma_F\Sigma_\Lambda^{1/2}$ and explicit 2D bump projections. |
| `NonVacuityB6.lean` | Nontrivial `K = 2` joint non-vacuity witnesses (`lemmaB6_part_i_eq1_uniform_nonvacuous`, `lemmaB6_part_i_eq1_uniform_rot_nonvacuous`) on `model2` over the non-singleton compact ball $\Theta_H = \overline{B}(0, 4)$ with nonzero oscillation envelope, general `K ≤ T` PCA factor existence (`exists_isPCAFactors_of_le`), and `K = 2` joint witness (`thm4_1_eq4_6_repaired_k2_nonvacuous`) for repaired `Proposition 1` eqs. `(4.3)`–`(4.4)` and `Theorem 4.1` eq. `(4.6)`. |
| `VineInvariance.lean` | General R-vine cardinality theorems (`rVine_conditioningSet_card`, `rVine_conditionedVerts_card`, `rVine_conditionedVerts_pair`), corrected S-vine tree count `(p + 1) * K - 1` vs. literal `K * p - 1`, and concrete stationary M-vines (`dVineSVine`, `mVineSVine`, `mvineFig2` for `Fig:2` / `M-vine.png`, `svineTable1` for `fig:vs1` / `Table 1`, `svineTable2` for `fig:vs2` / `Table 2`, `mvineFig3` for `fig:vs3` / `Vine_structure_for_application.png`). |
| `PropC1.lean` | Scaling invariance of the quasi-log-likelihood under positive column scaling (`quasiLogLik_scaling_invariant`, eq. `(C.1)`) and counterexample for negative scaling (`pseudoObs_neg_scaling_ne`, `exists_neg_scaling_quasiLogLik_ne`); spherical parameterization properties (`sphericalRotMatrix_col_vecNorm`, `sphericalRotMatrix_firstRow_nonneg`, eq. `(C.2)`); proofs of `Proposition C.1(i)` (`propC1_part_i`) and `Proposition C.1(ii)` (`propC1_part_ii`); refutation of literal `Proposition C.1(iii)` (`propC1_part_iii_refuted`, `propC1_part_iii_nonvacuous`) and proof of its sharp all-tree repair (`propC1_part_iii_repair`). |
| `PCAHelpers.lean` | Reusable `IsBigOProb` calculus, matrix Frobenius/spectral norm bounds, and `β`-mixing covariance bounds for PCA asymptotics. |
| `PCAConsistency.lean` | Proof of uncentered `lemmaA1_secondMom` under `Assumption 1` alone and repaired `Lemma A.1` (`lemmaA1_repaired`, eq. `(A.2)`) under `Assumption 1` and zero-mean latent factors $\mathbb{E}[F_t] = 0$, via Weyl's inequality, Frobenius decomposition ($\Omega_1,\dots,\Omega_5$), and exponentially decaying `β`-mixing covariances. |
| `Prop1Eq42.lean` | Rate/spectral helpers and proof of `Proposition 1` eq. `(4.2)` (`prop1_eq4_2`) directly under `Assumption 1` and $T^{4/\delta_\varepsilon} \ll N$ (without requiring $\mathbb{E}[F_t] = 0$ or $N \ll \exp(T^{1/5})$). |
| `Prop1Repaired.lean` | Proofs of sign-aligned repaired `Proposition 1` eq. `(4.3)` (`prop1_eq4_3_repaired`) and eq. `(4.4)` (`prop1_eq4_4_repaired`) with diagonal sign matrix $S_{NT} \in \{\pm 1\}^K$, plus end-to-end repaired `Theorem 4.1` eq. `(4.6)` (`thm4_1_eq4_6_repaired`) wired directly from `Assumption1`, $\mathbb{E}[F_t] = 0$, $T^{4/\delta_\varepsilon+1} \ll N$, and `IsPCAFactors`. |
| `UniformConsistency.lean` | Proof of oracle uniform CDF consistency (`oracle_cdf_uniform_consistency`), sign-aligned `Theorem 4.1` eq. `(4.6)` reduction (`thm4_1_eq4_6_sign_aligned`, `thm4_1_eq4_6_of_factor_consistency`), and `Lemma B.6(i)` eq. `(1)` (`lemmaB6_part_i_eq1_pointwise`, `lemmaB6_part_i_eq1_pointwise_rot`, `lemmaB6_part_i_eq1_uniform`, `lemmaB6_part_i_eq1_uniform_rot`). |
| `RefutedAsymptotics.lean` | Shared `K = 1` affine factor-model witness family (`k1AffineModel c`), PCA factor existence (`exists_isPCAFactors_k1`), and standard-Lean-axiom refutation of `Lemma B.1` eq. `(B.1)` (`lemmaB1_eqB1_refuted`). |
| `RefutedPCAB6.lean` | Standard-Lean-axiom refutations of literal `Lemma A.1` (`lemmaA1_literal_refuted`), literal `Proposition 1` eqs. `(4.3)`–`(4.4)` both with zero mean (`prop1_eq4_3_eq4_4_literal_refuted`) and without the unstated zero-mean hypothesis (`prop1_eq4_3_eq4_4_nonzero_mean_refuted`), literal `Theorem 4.1` eq. `(4.6)` (`thm4_1_eq4_6_literal_refuted`), and literal `Lemma B.6(i)` eq. `(2)` (`lemmaB6_part_i_eq2_literal_refuted`, `lemmaB6_part_i_eq2_outside_supp`). |
| `RefutedTheorem4.lean` | Standard-Lean-axiom refutations of `Lemma B.2` (`lemmaB2_refuted`), `Lemma B.4` (`lemmaB4_refuted`), `Theorem 4.1` eq. `(4.5)` (`thm4_1_eq4_5_refuted`), and `Theorem 4.2` (`thm4_2_eq4_8_refuted`). |
| `RefutedLemmaB6.lean` | Standard-Lean-axiom `K = 7` uniform-sphere ($S^6$) disproof (`lemmaB6_part_i_eq1_literal_refuted`) of literal unrotated and rotated uniform `Lemma B.6(i)` eq. `(1)` under `Assumptions 1–3`, compact $\Theta_H$, continuous `sphericalRotMatrix`, and $T^{4/\delta_\varepsilon+1} \ll N \ll \exp(T^{1/5})$ without the local $L^1$-envelope modulus. |

### Reusable `PaperLib/` Module

- `PaperLib/Statistics/Dependence/Copula/Reflection.lean`: marginal copula reflections (`ProbabilityTheory.Copula.flipLeft`, `flipRight`), involutions, swap identities, explicit evaluations on independence/Fréchet/FGM/mixture copulas, and Sklar's theorem under strictly decreasing coordinate transforms (`sklarCopula_map_prodMap_of_strictAnti_fst`, `sklarCopula_map_prodMap_of_strictMono_fst_strictAnti_snd`).

## Formalization Notes

All references below are to `MainScript-July.tex` (`arXiv:2508.11619v1`). All refutations noted
below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorry`, and every counterexample satisfies all hypotheses required by the corresponding
result of `arXiv:2508.11619v1` (all `K = 1`/`K = 2` refutations satisfy `Definition 1` /
`IsMarkovianSVineModel`, `Assumptions 1–3`, `IsPCAFactors`, exact marginal CDF/density, and
$T^{4/\delta_\varepsilon+1} \ll N \ll \exp(T^{1/5})$; the `K = 7` sphere counterexample to
`Lemma B.6(i)` eq. `(1)` satisfies `Assumptions 1–3`, eq. `(C.2)`, and
$T^{4/\delta_\varepsilon+1} \ll N \ll \exp(T^{1/5})$, covering all hypotheses of `Lemma B.6(i)` /
`Lemma B.2`).

1. **S-vine tree count (`Definition 1`, `MainScript-July.tex:258-293`, and `Proposition C.1(iii)`,
   `MainScript-July.tex:1838`):** A $K$-dimensional Markovian S-vine of order $p$ spans the
   $(p+1)$-period window $\{0, 1, \dots, p\} \times \{1, \dots, K\}$, which has $(p + 1)K$ vertices
   and therefore $(p + 1)K - 1$ trees (not $Kp - 1$ as printed in `Definition 1` and `Proposition C.1(iii)`).
   `DefsVine.lean` and `VineInvariance.lean` formalize the exact $(p+1)K - 1$ tree count and verify
   all structural vine figures (`M-vine.png`, `Vine_structure_for_Table_1.png`,
   `Vine_structure_for_table_2.png`, `Vine_structure_for_application.png`; in `M-vine.png`, the
   bottom-right node label `U_{2t-2}` is a visual misprint for $U_{3,t-2}$).
2. **Scaling invariance sign condition (eq. `(C.1)`, `MainScript-July.tex:1823-1827`):** The paper
   states quasi-log-likelihood scaling invariance for "any nonzero constants $c_1, \dots, c_K$".
   While positive scaling ($c_j > 0$) preserves leave-one-out KDE pseudo-observations and the
   quasi-log-likelihood (`quasiLogLik_scaling_invariant`), negative scaling ($c_j < 0$) reverses
   the ordering of projected factors and strictly changes both the pseudo-observations and the
   quasi-log-likelihood (`pseudoObs_neg_scaling_ne`, `exists_neg_scaling_quasiLogLik_ne`).
3. **Missing zero-mean condition and PCA sign ambiguity (`Lemma A.1`, `MainScript-July.tex:1173-1186`;
   `Proposition 1`, `MainScript-July.tex:524-542`; `Theorem 4.1` eq. `(4.6)`,
   `MainScript-July.tex:561-564`; `Lemma B.6(i)` eq. `(2)`, `MainScript-July.tex:1644-1646`):**
   `Assumption 1` (`\label{as2}`, `MainScript-July.tex:476-508`) specifies
   $\Sigma_F := \mathrm{Var}(F_t)$ without assuming $\mathbb{E}[F_t] = 0$, whereas PCA uses the
   uncentered second-moment matrix $T^{-1} F^\top F \to \Sigma_F + \mathbb{E}[F_t]\mathbb{E}[F_t]^\top$.
   On `k1AffineModel 10` ($\mathbb{E}[F_t] = 10$), this refutes literal `Lemma A.1`
   (`Papers.arxiv_2508_11619.lemmaA1_literal_refuted`), `Proposition 1` eqs. `(4.3)`–`(4.4)`
   (`Papers.arxiv_2508_11619.prop1_eq4_3_eq4_4_nonzero_mean_refuted`), `Theorem 4.1` eq. `(4.6)`
   (`Papers.arxiv_2508_11619.thm4_1_eq4_6_literal_refuted`), and `Lemma B.6(i)` eq. `(2)`
   (`Papers.arxiv_2508_11619.lemmaB6_part_i_eq2_literal_refuted`,
   `Papers.arxiv_2508_11619.lemmaB6_part_i_eq2_outside_supp`). Moreover, even when
   $\mathbb{E}[F_t] = 0$ (`k1AffineModel 0`), PCA eigenvectors are determined only up to column
   signs, refuting literal `Proposition 1` eqs. `(4.3)`–`(4.4)` without a diagonal sign matrix
   $S_{NT} \in \{\pm 1\}^K$ (`Papers.arxiv_2508_11619.prop1_eq4_3_eq4_4_literal_refuted`).
   Notably, `Proposition 1` eq. `(4.2)` (`prop1_eq4_2`, proved via the uncentered second-moment
   eigenvalue convergence `lemmaA1_secondMom`) holds directly under `Assumption 1` and
   $T^{4/\delta_\varepsilon} \ll N$ without requiring $\mathbb{E}[F_t] = 0$. Under
   $\mathbb{E}[F_t] = 0$ (and sign alignment $S_{NT}$ for `(4.3)`–`(4.4)` and `(4.6)`), sharp
   repaired versions of `Lemma A.1` (`lemmaA1_repaired`), `Proposition 1` eqs. `(4.2)`–`(4.4)`
   (`prop1_eq4_3_repaired`, `prop1_eq4_4_repaired`), and end-to-end repaired `Theorem 4.1` eq. `(4.6)`
   (`thm4_1_eq4_6_repaired`, wiring `prop1_eq4_4_repaired` into `thm4_1_eq4_6_sign_aligned`, with
   nontrivial `K = 2` joint witness `thm4_1_eq4_6_repaired_k2_nonvacuous`) are proved in
   `PCAConsistency.lean`, `Prop1Eq42.lean`, `Prop1Repaired.lean`, and `UniformConsistency.lean`.
   The proofs of `Proposition 1` eqs. `(4.2)`–`(4.4)` require only $T^{4/\delta_\varepsilon} \ll N$
   and do not need the paper's upper rate bound $N \ll \exp(T^{1/5})$.
4. **Sign-flip copula reflection across higher trees (`Proposition C.1(iii)`,
   `MainScript-July.tex:1837-1838`):** Flipping the sign of coordinate $i$ reflects pair copulas
   involving coordinate $i$ in *all* trees $T_1, \dots, T_{(p+1)K-1}$, not only in $T_1$: the
   literal statement (reflecting copulas only in tree $T_1$ while keeping trees $T_2, \dots$
   unchanged) is refuted by `Papers.arxiv_2508_11619.propC1_part_iii_refuted` on a concrete
   $K = 2, p = 1$ piecewise-linear checkerboard copula model `cChecker` (with non-vacuity witness
   `Papers.arxiv_2508_11619.propC1_part_iii_nonvacuous`), and the sharp all-tree repair is proved
   in `Papers.arxiv_2508_11619.propC1_part_iii_repair`.
5. **Local $L^1$-envelope modulus for uniform `Lemma B.6(i)` eq. `(1)` (`MainScript-July.tex:1638-1642, 1655`):**
   Pointwise convergence in probability (`lemmaB6_part_i_eq1_pointwise`, `lemmaB6_part_i_eq1_pointwise_rot`)
   holds under `Assumption 1` alone. For uniformity over a compact parameter set $\Theta_H$, the
   paper cites the Bates–White ULLN (`[BW85]`, Theorem 2.8, `MainScript-July.tex:1655`), which
   requires a local $L^1(\mu)$-integrable bracketing/equicontinuity envelope modulus in $\theta_H$
   not implied by `Assumption 1`: `Papers.arxiv_2508_11619.lemmaB6_part_i_eq1_literal_refuted`
   (`RefutedLemmaB6.lean`) constructs an explicit `K = 7` uniform-sphere ($S^6$) factor model
   satisfying `Assumptions 1–3`, eq. `(C.2)`, and $T^{4/\delta_\varepsilon+1} \ll N \ll \exp(T^{1/5})$
   with $C^1$ projection density $\tfrac{15}{16}(1 - x^2)^2 \mathbf{1}_{|x| \le 1}$ where both the
   unrotated and rotated suprema over $\Theta_H$ diverge to $+\infty$ (unbounded) at every sample
   point. Adding the Bates–White almost-sure local $L^1$-envelope modulus yields the sharp repaired
   uniform theorems `Papers.arxiv_2508_11619.lemmaB6_part_i_eq1_uniform` and
   `Papers.arxiv_2508_11619.lemmaB6_part_i_eq1_uniform_rot` in `UniformConsistency.lean` (with no
   extra positivity assumption), and `lemmaB6_part_i_eq1_uniform_nonvacuous` /
   `lemmaB6_part_i_eq1_uniform_rot_nonvacuous` (`NonVacuityB6.lean`) prove joint non-vacuity with
   `Definition 1` and `Assumptions 1–3` on the nontrivial `K = 2` model `model2` over the compact
   ball $\Theta_H = \overline{B}(0, 4)$.
6. **Irreparable asymptotic claims (`Lemma B.1` eq. `(B.1)`, `Lemma B.2`, `Lemma B.4`,
   `Theorem 4.1` eq. `(4.5)`, `Theorem 4.2`):** Each literal claim admits a counterexample under
   all standing and local hypotheses in `RefutedAsymptotics.lean` and `RefutedTheorem4.lean`:
   - **Lemma B.1 eq. (B.1) (`MainScript-July.tex:1450-1454`, `arXiv:2508.11619v1`)** — negated in `Papers.arxiv_2508_11619.lemmaB1_eqB1_refuted`. The paper omits `P(|f' - f''|)` / outer probability convergence and writes an almost-sure / pathwise limit $\lim_{r \to 0} \lim_{T \to \infty} \sup_{\mathbb{E}|f' - f''| < r} \mathbb{G}_T(f' - f'') = 0$. On an i.i.d. `K = 1` model (`k1AffineModel 0`), Paley–Zygmund block amplification and the second Borel–Cantelli lemma show $\limsup_{T \to \infty} \sup_{\mathbb{E}|f'-f''| < r} \mathbb{G}_T(f' - f'') \ge c > 0$ almost surely (and the limit does not converge to `0` pathwise or a.s.).
   - **Lemma B.2 (`MainScript-July.tex:1500-1503`, `arXiv:2508.11619v1`)** — negated in `Papers.arxiv_2508_11619.lemmaB2_refuted`. Because $z_t = T^{-1/2}(h^\top \xi_R F_t + (1 + \|F_t\|)\delta_z)$ is random and correlated with $F_t$, $\mathbb{E}[a_t(x)]$ is not zero: on `k1AffineModel 0` with $\xi_R = 0$ and $\delta_z = 1$, at $x = 0 \in \mathcal{X}^\epsilon$ the normalized sum $T^{-1/2}\sum_{t=1}^T a_t(0)$ concentrates around the nonzero constant $-1225 / 12288 \ne 0$, refuting $o_P(1)$.
   - **Lemma B.4 (`MainScript-July.tex:1586-1590`, `arXiv:2508.11619v1`)** — negated in `Papers.arxiv_2508_11619.lemmaB4_refuted`. On `k1AffineModel 10` (which satisfies all standing hypotheses since `Assumption 1` never assumes $\mathbb{E}[F_t] = 0$), both the literal printed form with $G_j(H_j^\top \widehat{F}_t)$ / $G_j(H_j^\top R_0 F_t)$ and the $G_j(x)$-cancelled form $\sqrt{T} |\widehat{G}_j - \widetilde{G}_j|$ are at least $\tfrac{1}{2}\sqrt{T}$ almost surely at $x = 2$ for every PCA factor matrix $\widehat{F}$.
   - **Theorem 4.1 eq. (4.5) (`MainScript-July.tex:553-560`, `arXiv:2508.11619v1`)** — negated in `Papers.arxiv_2508_11619.thm4_1_eq4_5_refuted`. On `k1AffineModel 10`, at $x = 2$ the empirical process expansion fails to converge to `0` in probability (bounded below by $\tfrac{1}{2}\sqrt{T}$ almost surely for every PCA factor matrix $\widehat{F}$).
   - **Theorem 4.2 (`MainScript-July.tex:639-648`, `arXiv:2508.11619v1`)** — negated in `Papers.arxiv_2508_11619.thm4_2_eq4_8_refuted`. Even on the zero-mean `k1AffineModel 0` ($T^{-1}\sum_{t=1}^T F_t^2 \to_P 1/9$ while $T^{-1}\sum_{t=1}^T (H\widehat{F}_t)^2 = 1$ deterministically), for every PCA factor matrix $\widehat{F}$ and every parameter sequence $\widehat{\theta}_H$, $\max_{1 \le t \le T} \|H(\widehat{\theta}_H)\widehat{F}_t - F_t\| \ge 1/2$ with probability at least $1/2$ for all sufficiently large $T$, refuting the claimed $O_P((\log T)^{1/2}[((\log N)/T)^{1/2} + T^{2/\delta_\varepsilon} N^{-1/2}])$ rate (which is $o(1)$ under $T^{4/\delta_\varepsilon+1} \ll N \ll \exp(T^{1/5})$).
7. **Standing-hypothesis non-vacuity witnesses and unformalized strictly dependent downstream results:**
   - **Standing-hypothesis non-vacuity witnesses:** `Papers.arxiv_2508_11619.exists_nontrivial_joint_model_k1`, `Papers.arxiv_2508_11619.exists_nontrivial_joint_model_k2`, `Papers.arxiv_2508_11619.propC1_part_iii_nonvacuous`, `Papers.arxiv_2508_11619.lemmaB6_part_i_eq1_uniform_nonvacuous`, `Papers.arxiv_2508_11619.lemmaB6_part_i_eq1_uniform_rot_nonvacuous`, and `Papers.arxiv_2508_11619.thm4_1_eq4_6_repaired_k2_nonvacuous`.
   - **Downstream dependents of refuted `Lemma B.1` and `Lemma B.2` (not formalized):** `Lemma B.3` (`MainScript-July.tex:1538-1544`, `arXiv:2508.11619v1`; its proof explicitly invokes refuted `Lemma B.1` at `MainScript-July.tex:1578`, assumes the setup of refuted `Lemma B.2`, and serves solely as an intermediate step for refuted `Lemma B.4`; no conditional wrapper is proved).
   - **Downstream dependents of refuted `Proposition 1` eq. `(4.4)` and `Lemma B.6(i)` eq. `(2)` (not formalized):** `Lemma B.6(ii)` eq. `(B.18)` (`MainScript-July.tex:1647-1650`, `arXiv:2508.11619v1`; its proof depends on refuted literal `Proposition 1` eq. `(4.4)` at `MainScript-July.tex:1668-1673` and evaluates $\log g_j(H_j^\top \widehat{F}_t)$ on the same points outside $\mathrm{supp}(g_j)$ exhibited by `Papers.arxiv_2508_11619.lemmaB6_part_i_eq2_outside_supp`; no conditional wrapper is proved).
   - **Note on `Lemma B.1` eq. `(B.2)`** (`MainScript-July.tex:1456-1458`, `arXiv:2508.11619v1`): outer weak convergence in $\ell^\infty(\mathcal{F})$ cited from Arcones & Yu (1994) is bundled inside refuted `Lemma B.1` and is never invoked anywhere downstream in `MainScript-July.tex`.
