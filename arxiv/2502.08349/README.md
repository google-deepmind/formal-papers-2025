# Stability of $N$-Front and $N$-Back Solutions in the Barkley Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christian Kuehn and Pascal Sedlmeier, *"Stability of $N$-front and $N$-back solutions in the Barkley model"*, `arXiv:2502.08349v1` (2025).

## Scope

All declarations for this paper live inside `namespace Papers.arxiv_2502_08349` across the seven Lean modules under `Papers/arxiv_2502_08349/` (exported via `Papers.arxiv_2502_08349.+` in `lakefile.toml`).

- **Proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - Barkley PDE traveling-wave reduction, critical manifold $M_0 = M_1 \cup M_2$, equilibria $X_1 = (0, 0, 2)$ and $X_2 = (q_{b,+}(r), 0, u_b(r))$, homogeneous bistability, slow-subsystem sink criterion $c < u_b(r)$, and fast-layer saddle classification `(R1)`–`(R4)`.
  - Smooth singular matching curves $D_0(r), \mu_0(r)$ `(R9)`, equilibria hyperbolicity (Theorem 3.1, Hypothesis $H_0$), and ordered simple real spectrum $\lambda_1^\varepsilon < \lambda_2^\varepsilon < 0 < \lambda_3^\varepsilon$ with $-\lambda_2^\varepsilon < \lambda_3^\varepsilon$ and $(2, 1)$ stable/unstable dimensions (Corollary 3.2, Hypothesis $H_1$).
  - Explicit fast front/back logistic profiles $q_f, q_b$, closed-form derivatives (Section 3.8, Lemma 3.12), asymptotic Wronskian determinants, and planar fast adjoints.
  - Improper Lebesgue integrability and exact integration-by-parts identities for all parameter and slow-variable Melnikov integrals: universal determinant positivity $\widehat{M}(r) = (2 - u_b(r)) / (2 D_0(r)) > 0$ for all $r > 2/3$ (Lemma 3.3, Theorem 3.4, Theorem 3.10), explicit antiderivatives (Lemma 3.6), exact sign equivalence $\widetilde{M_f}(r) > 0 \iff 8 r < 9 D_0(r)$ establishing the analytic double-twisted interval $(2/3, 253/350)$ (Theorem 3.5; the paper estimates $\beta \approx 0.72946$ numerically), $\lim_{r \to +\infty} \widetilde{M_f}(r) = -\infty$ (Theorem 3.7), and nonvanishing of $\partial_u Q_f, \partial_u Q_b$ on $(2/3, 253/350) \cup (2, +\infty)$ (Lemma 3.8).
  - Full verification of the singular fast–slow heteroclinic loop hypotheses (`PaperLib.Dynamics.IsFastSlowSingularLoop`), 3D tangent-space transverse manifold crossings along the singular front and back on $(2/3, 253/350) \cup (2, +\infty)$ (Corollary 3.9, `barkley_transverse_crossing_cor39`), smoothness of the Barkley mass operator $\mathcal{B}_\zeta$, the exact parameter-derivative identity $\mathcal{B}_\zeta(\gamma(\xi), \omega)\dot{\gamma}(\xi) = \partial_\mu \mathcal{F}(\gamma(\xi), \omega)$ (Eq. (180)), and joint parameter admissibility at $(r, \zeta) = (7/10, 1/10)$.
  - All five formalization-note counterexample theorems (`barkleyFLiteralOuterSq_qfPlus_ne_zero`, `det_barkleyFastLiteralJacobian_pos`, `barkleyMhatBLiteral_seven_tenths_pos`, `not_isAdjointVariationalSol_barkleyPsiFLiteral3D_seven_tenths`, `tendsto_barkleyLiteralEpsZeroBMinus_atTop`, `not_isHeteroclinicConnectionOn_barkley_eps_zero`).
- **Conditional on two registered peer-reviewed external literature `megatheorem` pillars in `PaperLib/Dynamics/Flow/TwistedHeteroclinic/`** (`PaperLib.Dynamics.fenichel_deng_fastSlow_twisted_loop_persistence` and `PaperLib.Dynamics.sandstede_nFront_spectral_asymptotics`, with Sandstede's Lin's-method existence theorem `sandstede_nFront_existence_and_return_asymptotics` proved as a `@[megatheorem_corollary]`):
  - Persisted Barkley twisted heteroclinic loop (`H_2`–`H_6`, Corollary 3.9, Theorem 3.11, Appendices A–B), negative Melnikov–Evans integrals $M_f(\varepsilon), M_b(\varepsilon) < 0$ (Section 3.10, Theorem 3.14, Hypothesis $H_7$), $N$-front/$N$-back existence and return-time asymptotics (Section 3.9, Theorem 3.13), and $N$-front/$N$-back spectral stability in $U_{\delta_*}(0)$ (Section 3.11, Theorem 3.15).

Consistent with Section 3.6 (Hypothesis $H_4$, Theorem 3.10) and Sandstede (1998), the two-parameter unfolding in Theorems 3.13 and 3.15 is formulated on an open neighborhood $W \subseteq \mathbb{R}^2$ in $(D, \mu)$-space at fixed sufficiently small $\varepsilon > 0$ and fixed $\zeta$ satisfying $-(\mu_0(r) + \zeta) < u_b(r)$ (automatically satisfied for every $\zeta \ge 0$ when $r \in (2/3, 253/350)$). Numerical plots and non-theorem commentary in the paper are outside the formal theorem scope.

## Module Map

| Module | Contents & Paper Correspondence | Axioms |
|---|---|---|
| `Papers/arxiv_2502_08349/ModelEquilibria.lean` | Sections 1–2, 3.1 `(R1)`–`(R4)`: Barkley PDE, traveling-wave ODE, $M_0 = M_1 \cup M_2$, $X_1, X_2$, bistability, slow/fast geometry, Note 1 counterexample | Standard Lean axioms |
| `Papers/arxiv_2502_08349/MatchingSpectrum.lean` | Section 3.1 `(R9)` ($D_0, \mu_0$), Section 3.2 Theorem 3.1 (`H_0`), Section 3.3 Corollary 3.2 (`H_1`) | Standard Lean axioms |
| `Papers/arxiv_2502_08349/FastFrontBack.lean` | Section 3.1 `(R5)`–`(R10)`, Section 3.8 Lemma 3.12 derivatives, asymptotic Wronskians, planar fast adjoints, Notes 3–4 counterexamples | Standard Lean axioms |
| `Papers/arxiv_2502_08349/MelnikovIntegrals.lean` | Improper integrability, IBP identities, $\widehat{M}(r) > 0$ for all $r > 2/3$, exact sign criterion $8 r < 9 D_0(r)$ on $(2/3, 253/350)$ and $(2, +\infty)$ | Standard Lean axioms |
| `Papers/arxiv_2502_08349/AsymptoticIntegrals.lean` | Section 3.1 `(R10)` + Note 2 counterexample, Lemma 3.3, Theorem 3.4, Theorem 3.5, Lemma 3.6, Theorem 3.7, Lemma 3.8, Theorem 3.10 | Standard Lean axioms |
| `Papers/arxiv_2502_08349/HeteroclinicLoop.lean` | Singular fast–slow loop verification and Corollary 3.9 3D transverse crossings (standard Lean axioms), persisted twisted loop (`H_2`–`H_6`, Theorem 3.11, Appendices A–B), Barkley mass operator & Section 3.10 Theorem 3.14 (`H_7`) | Standard Lean axioms + `fenichel_deng_fastSlow_twisted_loop_persistence` |
| `Papers/arxiv_2502_08349/StabilityNFronts.lean` | Section 3.9 Theorem 3.13 ($N$-front/$N$-back existence & return times), Section 3.11 Theorem 3.15 ($N$-front/$N$-back spectral stability), Note 5 counterexample, concrete $(r, \zeta, N) = (7/10, 1/10, 2)$ non-vacuity witness | Standard Lean axioms + `fenichel_deng_fastSlow_twisted_loop_persistence`, `sandstede_nFront_spectral_asymptotics` |

Reusable dynamical-systems foundations created alongside this formalization reside in `PaperLib/Dynamics/Flow/TwistedHeteroclinic/{Defs,Melnikov,FastSlowLoop,MultiPulse}.lean` (with `Defs.lean` and `Melnikov.lean` proved strictly under standard Lean axioms, establishing heteroclinic connections, variational/adjoint pairings, Abel fast adjoints, improper Melnikov splitting, and singular fast–slow loop predicates).

## Formalization Notes

The following five compiled mathematical discrepancies were identified in `main.tex` (Christian Kuehn and Pascal Sedlmeier, *"Stability of $N$-front and $N$-back solutions in the Barkley model"*, `arXiv:2502.08349v1`, submitted 2025-02-12) under the paper's standing assumptions. Each discrepancy is accompanied by a formally verified Lean counterexample under the paper's standing assumptions and the amended formulation used in the formalization.

1. **Section 2, Eq. (3) (line 116): misplaced outer square in the reaction term $f(q, u; r)$.**
   - *Printed formula*: $f_{\mathrm{lit}}(q, u; r) = q\bigl(r + u - 2 - (r + 0.1)(q - 1)\bigr)^2$.
   - *Issue*: With the square placed outside the parenthesis rather than on $(q - 1)$, $f_{\mathrm{lit}}$ does not vanish on the parabolic critical manifold $M_2$ from Eq. (12) (line 190) and makes $(0, 0)$ an elliptic/node point rather than a hyperbolic saddle in the fast layer $u = 2$ (contradicting `(R1)` and `(R3)`). Later equations in the same paper (Eq. (12), Eq. (93), and lines 1806, 1862, 1878, 1882) use the cubic Barkley reaction term $f(q, u; r) = q\bigl(r + u - 2 - (r + 0.1)(q - 1)^2\bigr)$.
   - *Counterexample*: `Papers.arxiv_2502_08349.barkleyFLiteralOuterSq_qfPlus_ne_zero` and `Papers.arxiv_2502_08349.det_barkleyFastLiteralJacobian_pos` (`ModelEquilibria.lean`), showing at $r = 7/10 \in (2/3, \beta)$ that $f_{\mathrm{lit}}(q_{f,+}(7/10), 2; 7/10) \neq 0$ and the fast-layer Jacobian determinant at $(0, 0, 2)$ is strictly positive $(2 r + 1/10)^2 / D > 0$.
   - *Repair*: Use `barkleyF q u r = q * (r + u - 2 - (r + 1 / 10) * (q - 1) ^ 2)` throughout, matching Eq. (12) and Eq. (93).

2. **Section 3.1 `(R10)`, Eq. (30) (lines 321–322): sign and missing $D_0(r)$ factor in $\widehat{M}_b(r)$.**
   - *Printed formula*:
     $$\widehat{M}_{b,\mathrm{lit}}(r) := -\frac{q_{b,+}(r)\sqrt{2}(q_{b,+}(r) - 2 q_{b,-}(r))}{2(\mu_0(r) + u_b(r))} \int_{-\infty}^{+\infty} e^{-\sqrt{2}\left(\frac{1}{2} - \frac{q_{b,-}(r)}{q_{b,+}(r)}\right)\chi} \phi'(\chi)^2 \, \mathrm{d}\chi < 0.$$
   - *Issue*: By the back matching identity Eq. (106) (line 944), $u_b(r) + \mu_0(r) = -\frac{1}{2}\sqrt{2 D_0(r)(r + 0.1)}\,(q_{b,+}(r) - 2 q_{b,-}(r))$, so the ratio $(q_{b,+}(r) - 2 q_{b,-}(r)) / (2(\mu_0(r) + u_b(r)))$ is strictly negative whenever $\mu_0(r) + u_b(r) \neq 0$. Consequently, the leading minus sign makes $\widehat{M}_{b,\mathrm{lit}}(r) > 0$ rather than $< 0$, and the prefactor also omits the factor $D_0(r)$ present in $\widehat{M}_f(r)$ (line 293).
   - *Counterexample*: `Papers.arxiv_2502_08349.barkleyMhatBLiteral_seven_tenths_pos` (`AsymptoticIntegrals.lean`), proving $0 < \widehat{M}_{b,\mathrm{lit}}(7/10)$ at $r = 7/10 \in (2/3, \beta)$.
   - *Repair*: `barkleyMhatB` (`AsymptoticIntegrals.lean`) defines $\widehat{M}_b(r)$ via the exact rescaling $\frac{D_0(r)^2}{q_{b,+}(r)^2(r + 0.1)}\,\partial_\mu Q_b$, giving the globally smooth, strictly negative expression
     $$\widehat{M}_b(r) = -\frac{q_{b,+}(r)\sqrt{D_0(r)}}{\sqrt{r + 0.1}} \int_{-\infty}^{+\infty} e^{-\sqrt{2}\left(\frac{1}{2} - \frac{q_{b,-}(r)}{q_{b,+}(r)}\right)\chi} \phi'(\chi)^2 \, \mathrm{d}\chi < 0$$
     (which equals $+\frac{q_{b,+}(r) D_0(r)\sqrt{2}(q_{b,+}(r) - 2 q_{b,-}(r))}{2(\mu_0(r) + u_b(r))} \int \cdots$ whenever $\mu_0(r) + u_b(r) \neq 0$), proved in `barkleyMhatB_eq`, `barkleyMhatB_eq_of_ne`, and `barkleyMhatB_neg`.

3. **Section 3.6, Eq. (92) (line 851): vanishing third component in the three-dimensional $\varepsilon = 0$ adjoint variational equation.**
   - *Printed claim*: $\psi_f(\xi; r) = e^{-\frac{\mu_0(r) + 2}{D_0(r)}\xi}(\dot{s}_f(\xi), -s_f(\xi; r), 0)$ solves the three-dimensional adjoint variational equation Eq. (89) about the singular front $X_f(\xi)$.
   - *Issue*: While the two-dimensional projection $(\dot{s}_f, -s_f)$ weighted by $e^{-\frac{\mu_0(r) + 2}{D_0(r)}\xi}$ solves the planar fast adjoint variational equation (`isAdjointVariationalSol_planar_barkleyPsiF`), in the full three-dimensional $\varepsilon = 0$ linearization the off-diagonal derivative $\partial_u \Phi = (s - q) / D_0$ produces a nonzero third entry in $-(D_X \mathcal{F}(X_f(\xi)))^\top \psi_f(\xi)$, whereas the derivative of the third component $0$ vanishes identically.
   - *Counterexample*: `Papers.arxiv_2502_08349.not_isAdjointVariationalSol_barkleyPsiFLiteral3D_seven_tenths` (`FastFrontBack.lean`), proving at $r = 7/10$ that `barkleyPsiFLiteral3D (7 / 10)` is not a solution of the 3D $\varepsilon = 0$ adjoint variational equation along `barkleyXf`.
   - *Repair*: Use Abel's planar fast adjoint (`PaperLib.Dynamics.abelFastAdjoint`) in the 2D fast layers (`FastFrontBack.lean`, `MelnikovIntegrals.lean`) and the coupled 3D persisted adjoints $\psi_f^\varepsilon, \psi_b^\varepsilon$ for $\varepsilon > 0$ (`HeteroclinicLoop.lean`).

4. **Section 3.8, Eq. (111) (lines 1007–1050): vanishing of the literal $\varepsilon = 0$ rescaled inner product.**
   - *Printed claim*: Setting $\varepsilon = 0$ in $\langle w_b^-, v_b^- \rangle$ gives the strictly positive limit
     $$\lim_{\xi \to +\infty} e^{\left(2\lambda_3(X_2) - \frac{\mu_0(r) + 2}{D_0(r)}\right)\xi} \bigl(\dot{s}_f(\xi) s_b(-\xi) - s_f(\xi) \dot{s}_b(-\xi)\bigr) > 0.$$
   - *Issue*: Along the singular fast front $X_f(\xi)$ (which lies in layer $u = 2$ and approaches $Y_1(r) = (q_{f,+}(r), 0, 2)$ rather than $X_2(r)$), the combined decay rate of $d_{b^-}^0(\xi)$ and the exponential prefactor yields a strictly negative net exponent $\lambda_3^0(X_2) - \lambda_3^0(Y_1) < 0$, so the literal $\varepsilon = 0$ expression converges to $0$ as $\xi \to +\infty$ for every $r > 2/3$.
   - *Counterexample*: `Papers.arxiv_2502_08349.tendsto_barkleyLiteralEpsZeroBMinus_atTop` (`FastFrontBack.lean`), proving that the literal $\varepsilon = 0$ expression converges to $0$ as $\xi \to +\infty$ for every $r > 2/3$ and $c \in \mathbb{R}$.
   - *Repair*: Establish positivity of all four twist inner products $\langle w_b^-, v_b^- \rangle$, $\langle w_b^+, v_b^+ \rangle$, $\langle w_f^-, v_f^- \rangle$, and $\langle w_f^+, v_f^+ \rangle$ along the genuine $\varepsilon > 0$ persisted twisted heteroclinic loop via geometric singular perturbation theory and strong inclination (`barkley_persisted_loop_twist_H6` and `barkley_persisted_twisted_loop` in `HeteroclinicLoop.lean`), while retaining the exact $\varepsilon = 0$ Wronskian sign analysis (`barkleyD0BMinus_pos_of_pos`, `barkleyD0FMinus_pos_of_pos` in `FastFrontBack.lean`).

5. **Section 3.9, Theorem 3.13 (lines 1344–1348): $(\mu, \varepsilon)$-space with $D$ fixed instead of $(D, \mu)$-space at fixed $\varepsilon \in (0, \varepsilon_0)$ as the two-parameter unfolding space.**
   - *Printed claim*: For each $N > 1$ and fixed $r \in (2/3, \beta)$, there exists a unique $C^1$ curve $\omega_N \colon [0, \rho_0) \to \mathbb{R}^2$ in parameter space $(\mu, \varepsilon) \in \mathbb{R}^2$ (with $\zeta$ and $D$ fixed depending upon $(\mu, \varepsilon)$) such that the Barkley traveling-wave system has a unique $N$-front solution precisely for $\omega = \omega_N(\rho)$.
   - *Issue*: At $\varepsilon = 0$, the slow equation $\dot{u} = 0$ confines every trajectory to a constant-$u$ fast layer, so no smooth heteroclinic connection (nor twisted heteroclinic loop or $N$-front/$N$-back) exists between $X_1 = (0, 0, 2)$ and $X_2(r) = (q_{b,+}(r), 0, u_b(r))$ since $u_b(r) < 4/3 < 2$, and the slow eigenvalue $\lambda_2^0(X_k) = 0$ violates Sandstede's hyperbolicity hypothesis $H_0$; meanwhile Section 3.6 (`main.tex` lines 759–765, Hypothesis $H_4$) explicitly proves linear independence of the two-parameter Melnikov gradients with respect to $(D, \mu) \in \mathbb{R}^2$.
   - *Counterexample*: `Papers.arxiv_2502_08349.not_isHeteroclinicConnectionOn_barkley_eps_zero` (`StabilityNFronts.lean`), proving that for every $r > 2/3$ and $(D, \mu, c) \in \mathbb{R}^3$, no heteroclinic connection exists in either direction between `barkleyX1` and `barkleyX2 r` at $\varepsilon = 0$.
   - *Repair*: Formulate Theorems 3.13 and 3.15 (`barkley_nFront_existence_and_return_asymptotics`, `barkley_nBack_existence_and_return_asymptotics`, `barkley_nFront_spectral_stability`, `barkley_nBack_spectral_stability` in `StabilityNFronts.lean`) with the two-parameter unfolding in $(D, \mu) \in W \subseteq \mathbb{R}^2$ around the persisted loop parameter $\omega^*(\varepsilon) \to (D_0(r), \mu_0(r))$ at fixed $\varepsilon \in (0, \varepsilon_0)$, matching Hypothesis $H_4$ and Sandstede (1998).

## Source & Attribution

- **Title**: *Stability of N-front and N-back solutions in the Barkley model*
- **Author(s)**: Christian Kuehn, Pascal Sedlmeier
- **Copyright**: Copyright © 2025 Christian Kuehn, Pascal Sedlmeier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.08349v1 (`arXiv:2502.08349v1`); arXiv math.DS (2025, submitted 2025-02-12)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
