# Continuity of Solutions to the Anisotropic $N$-Laplacian with $L^1$ Lower Order Term (`arXiv:2505.03381v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Mariia O. Savchenko, Igor I. Skrypnik, and Yevgeniia A.
Yevgenieva, *On the continuity of solutions to the anisotropic $N$-Laplacian with $L^1$ lower order
term* (`main.tex`).

## Formalization Notes

All statement and scaling discrepancies identified in `main.tex`
(Mariia O. Savchenko, Igor I. Skrypnik, and Yevgeniia A. Yevgenieva, *On the continuity of
solutions to the anisotropic $N$-Laplacian with $L^1$ lower order term*, `arXiv:2505.03381v1`,
DOI `10.1007/s10231-026-01742-9`) are documented below with mathematical explanations, compiling
genuine-carrier counterexamples, and amended statements in
[`Errata.lean`](Papers/arxiv_2505_03381/Errata.lean).

---

### 1. Non-uniformity in $q$ of the critical anisotropic Troisi embedding constant (Section 2, Lemma 2.1, eq. (2.1), `main.tex:224–230`)

1. **Exact source location**:
   `main.tex`, Section 2, Lemma 2.1, eq. (2.1), lines 224–230.

2. **Discrepancy explanation**:
   Lemma 2.1 states that for any bounded open set $E \subset \mathbb{R}^N$ and any
   $u \in W^{1,\boldsymbol{p}}_0(E)$ with $\sum_{i=1}^N p_i^{-1} = 1$, every $q > 1$ satisfies
   $$\|u\|_{L^q(E)} \le c\,|E|^{1/q}\,\prod_{i=1}^N \|u_{x_i}\|_{L^{p_i}(E)}^{1/N},$$
   where $c > 0$ depends only on $N, p_1, \dots, p_N$ (and not on $q$). In reality, at the
   critical borderline $\sum_{i=1}^N p_i^{-1} = 1$, $W^{1,\boldsymbol{p}}_0(E)$ fails to embed
   into $L^\infty(E)$ when $N \ge 2$: already for $N = 2$ and $p_1 = p_2 = 2$ on any nonempty
   bounded open set $E \subset \mathbb{R}^2$, normalized $L^q$-norms grow without bound as
   $q \to \infty$ (scaling like $q^{1 - 1/N}$, or $q^{1/2}$ in dimension $2$), so no
   $q$-independent constant $c(N, p)$ exists even on smooth compactly supported test functions
   $C_c^\infty(E)$. Replacing the constant with the sharp $q$-dependent bound
   `Sobolev.troisiConst N p q` (derived in `PaperLib.Analysis.Sobolev.AnisotropicW1p.TroisiEmbedding`)
   restores the inequality for every $q \ge 1$ and matches the single fixed exponent $q$ used in
   Section 3.5 (`kmExponentQ hN p lam`).

3. **Compiling Lean 4 counterexamples** (`Papers/arxiv-2505.03381/Errata.lean`):
   - `Papers.arxiv_2505_03381.lem2_1_uniform_const_false_ofTestFunction`
     (negates `∃ c, ∀ q > 1, ∀ φ : 𝓓(E, ℝ), ...` on every nonempty bounded open $E \subseteq \mathbb{R}^2$ at $p = (2, 2)$)
   - `Papers.arxiv_2505_03381.lem2_1_uniform_const_false`
     (negates `∃ c, ∀ q > 1, ∀ u ∈ W^{1,(2,2)}_0(E), ...`)
   - `Papers.arxiv_2505_03381.lem2_1_single_fun_diverges`
     (exhibits a single $u \in W^{1,(2,2)}_0(E)$ whose normalized $L^q(E)$ norm tends to $+\infty$ as $q \to \infty$)
   - `Papers.arxiv_2505_03381.lem2_1_forall_eLpNorm_false`,
     `Papers.arxiv_2505_03381.lem2_1_forall_toReal_false`,
     `Papers.arxiv_2505_03381.lem2_1_dep_const_toReal_false`
     (full universal refutations permitting arbitrary dependence of $c$ on $(N, p)$)

4. **Sharp amended theorems** (`Papers/arxiv-2505.03381/Errata.lean`):
   - `Papers.arxiv_2505_03381.lem2_1_repaired` (in `ℝ≥0∞` form with explicit `Sobolev.troisiConst N p q > 0`)
   - `Papers.arxiv_2505_03381.lem2_1_repaired_toReal` (in `ℝ`-valued norm form)

---

### 2. Omitted positive-measure hypothesis $|\{u = 0\} \cap B_\rho(y)| > 0$ in the weighted Poincaré inequality (Section 2, Lemma 2.2, eq. (2.2), `main.tex:234–239`)

1. **Exact source location**:
   `main.tex`, Section 2, Lemma 2.2, eq. (2.2), lines 234–239.

2. **Discrepancy explanation**:
   Lemma 2.2 asserts that for every $u \in W^{1,q}(B_\rho(y))$ ($y \in \mathbb{R}^N$, $\rho > 0$,
   $q \ge 1$), there exists $\gamma > 0$ independent of $u$ and $\rho$ such that
   $$\|u\|_{L^q(B_\rho(y))} \le \gamma\,\frac{|B_\rho(y)|}{|\{u = 0\} \cap B_\rho(y)|^{(N-1)/N}}\,\|\nabla u\|_{L^q(B_\rho(y))},$$
   without requiring $|\{u = 0\} \cap B_\rho(y)| > 0$ (contrast DiBenedetto, *Degenerate Parabolic Equations*, Ch. I, Prop. 2.1,
   which explicitly clears the denominator or assumes a positive-measure zero set). Taking the
   nonzero constant function $u \equiv 1 \in W^{1,q}(B_\rho(y))$ gives $Z := \{u = 0\} \cap B_\rho(y) = \emptyset$,
   hence $|Z| = 0$ and $\|\nabla u\|_{L^q(B_\rho(y))} = 0$, whereas $\|u\|_{L^q(B_\rho(y))} = |B_\rho(y)|^{1/q} > 0$.
   Clearing the denominator (multiplying through by $|Z|^{(N-1)/N}$) or adding the hypothesis
   $|Z| > 0$ restores the inequality, and in Section 3.7 (eq. (3.26)) the hypothesis holds
   because $|Z| \ge \frac{1}{2} |B_1| > 0$.

3. **Compiling Lean 4 counterexamples** (`Papers/arxiv-2505.03381/Errata.lean`):
   - `Papers.arxiv_2505_03381.lem2_2_unguarded_quotient_false`
     (explicitly exhibits $u = \mathrm{W1p.const}\ 1$ on $Q = \mathrm{openCube}\ y\ \rho$ for all $N \ge 2$, $1 \le q < \infty$, $\rho > 0$ satisfying `MemAnisotropicW1p Q p u` as well as $W^{1,q}(Q)$, with `volume Z = 0`, `‖W1p.gradient u‖ = 0`, `0 < ‖W1p.value u‖`, giving a counterexample to the unguarded quotient inequality in both `ℝ` and `ℝ≥0∞` for every $\gamma \in \mathbb{R}$)
   - `Papers.arxiv_2505_03381.lem2_2_unguarded_quotient_false_forall`
     (existential negation `¬ ∃ γ, ∀ u, ...`)

4. **Sharp amended theorems** (`Papers/arxiv-2505.03381/Errata.lean`):
   - `Papers.arxiv_2505_03381.lem2_2_repaired_cleared` (cleared-denominator inequality valid without assuming $|Z| > 0$)
   - `Papers.arxiv_2505_03381.lem2_2_repaired_of_pos` (quotient inequality under `0 < volume Z`)

---

### 3. Rescaled source prefactor and Jacobian factor in Sections 3.1 and 3.6 (`main.tex:293, 559`)

1. **Exact source location**:
   `main.tex`, Section 3.1 (line 293, right-hand side of
   eq. (3.4)) and Section 3.6 (line 559).

2. **Discrepancy explanation**:
   - At `main.tex:293`, the rescaled right-hand side is printed as
     $$\tilde{f}(x) := \Big(\frac{\rho}{\omega}\Big)^{p_N} \big(x_{1,0} + x_1 \frac{\rho^{p_N/p_1}}{\omega^{(p_N-p_1)/p_1}}, \dots, x_{N,0} + x_N \rho\big),$$
     omitting the function $f$ itself and printing $(\rho / \omega)^{p_N}$ in place of
     $\rho^{p_N} / \omega^{p_N - 1}$. Because $\tilde{u}^{\pm}$ divides $u$ by $\omega$ while
     preserving the $\omega$-independent ellipticity constants $K_1, K_2$ in eq. (3.5) via
     $$\tilde{a}_i(x, \xi) = \Big(\frac{\rho}{\omega}\Big)^{p_N}\,\frac{\omega^{p_N/p_i - 1}}{\rho^{p_N/p_i}}\,a_i\Big(\Phi(x), \operatorname{diag}\Big(\frac{\omega}{\mathrm{side}_j}\Big)\xi\Big),$$
     the change of variables in the weak formulation (3.6) produces the exact prefactor
     $$\kappa = \frac{\rho^{p_N}}{\omega^{p_N - 1}}$$
     multiplying $s\,f(\Phi(x))$ ($s = +1$ for $\tilde{u}^-$, $s = -1$ for $\tilde{u}^+$), with
     Jacobian determinant $\prod_{i=1}^N (\rho^{p_N/p_i}/\omega^{(p_N-p_i)/p_i}) = \rho^{p_N}/\omega^{p_N - N}$
     since $\sum_{i=1}^N p_i^{-1} = 1$.
   - Consequently, the exact $L^1$ rescaling identity over any measurable subset $S \subseteq B_1$ is
     $$\int_S |\tilde{f}(x)|\,dx = \omega^{1-N} \int_{\Phi(S)} |f(y)|\,dy,$$
     yielding an $\omega^{1-N}$ prefactor rather than $\omega^{-N}$ at `main.tex:559` (and integrating
     $|f|$ over $\Phi(B_{r_{j-1}}(y))$ rather than $B_{\rho/2^{j-1}}(y)$, although $\Phi(B_{r_{j-1}}(y)) \subseteq B_{\rho/2^{j-2}}(x_0)$ when $\theta(\rho) \le \omega$ and $B^{(\omega)}_\rho(x_0) \subseteq B_\rho(x_0)$ when $\rho \le \omega$). Under the standing regime $\theta(\rho) \le \omega$ and $\theta(\rho) \le 1$, the extra $\omega$ factor strictly improves the power in Section 3.6 (`main.tex:559`) and leaves Lemma 3.2, Proposition 3.1, and Theorem 1.1 valid.

3. **Compiling Lean 4 counterexample** (`Papers/arxiv-2505.03381/Errata.lean`):
   - `Papers.arxiv_2505_03381.sec3_rescaling_erratum`
     (constructs a concrete $2$-dimensional bounded weak solution `sec3Sol` representing $u(x) = (x_0 + 5)^3 / 100$ on `openCube 0 4 ⊆ ℝ²` with strictly anisotropic critical exponents $p = (3/2, 3)$, $K_1 = K_2 = 1$, nonzero constant source $f \equiv -\sqrt{3/100}$, and $\omega = 2$, $\rho = 1$; verifies `IsBoundedWeakSolution` both for $u$ and for $\tilde{u}^-$ with corrected `anisotropicRescaleSource`, proves the exact $\omega^{1-N}$ identity, and refutes both the printed $(\rho/\omega)^{p_N}$ weak identity on test function `sec3TestFun` and the printed $\omega^{-N}$ integral identity on $B_1$ and $B_{1/2}$).

4. **Sharp amended formulations** (`Papers/arxiv-2505.03381/Rescaling.lean`, `OscillationBounds.lean`):
   - `Papers.arxiv_2505_03381.anisotropicRescaleSource`,
     `Papers.arxiv_2505_03381.isWeakSolution_anisotropicRescale`,
     `Papers.arxiv_2505_03381.setIntegral_abs_anisotropicRescaleSource`

---

### Minor Internal Exposition Notes (No Change to Public Theorem Statements)

For completeness, the formalization records three minor proof-level clarifications within Sections 3.7–4 that do not alter the stated hypotheses or conclusions of Theorem 1.1, Proposition 3.1, or Lemma 3.2:

- **Section 3.7 (`main.tex:594`)**: Applying the change of variables $\Phi$ to $\int_{B_1} |v_{x_i}|\,dx$ together with Hölder's inequality gives an $\omega^{2 - N/p_i}$ scaling before factoring out $\omega$; under $\theta(\rho) \le \omega$, $\theta(\rho) \le 1$, and $p_1 \le N$, the same bound (3.26) in terms of $\theta(\rho)$ holds (`OscillationIntegral.lean`, `integral_shiftedInvW1p_le_theta`).
- **Section 3.8 / Proposition 3.1 (`main.tex:254, 626–634`)**: Although `main.tex:254` writes $\omega < 2M$, Proposition 3.1 holds without that upper bound (`oscillationDichotomy` in `Oscillation.lean`): whenever $\omega > \max(1, 4M)$, $\operatorname{osc}_V u \le 2M < \frac{1}{2}\omega \le \beta\omega$ holds immediately, which allows Section 4's iteration $\omega_{n+1} = \max(\beta \omega_n, C_* \theta(\rho_n))$ to apply unconditionally even when $C_* \theta(\rho_0) \ge 2M$.
- **Section 4 (`main.tex:679–687`)**: Because the radius contraction factor from `main.tex:657` is $\eta = \frac{1}{2}\beta^{(p_N - p_1)/p_N} \in (0, \frac{1}{2}]$ rather than $2^{-1}$, the index partition in lines 679–687 uses $\eta^j \rho_0 \le \bar{\rho}$ and $\eta^m \bar{\rho} \le r$ (with $\alpha = \log \beta / \log \eta \in (0, 1)$), and line 683 retains the factor $C_*$ already present in (4.3)–(4.4). This is proved in full detail in `oscIterShiftedBound` and `oscIterQuantitativeDecay` (`Continuity.lean`).

## Source & Attribution

- **Title**: *On the continuity of solutions to the anisotropic N-Laplacian with $L^1$ lower order term*
- **Author(s)**: Mariia O. Savchenko, Igor I. Skrypnik, Yevgeniia A. Yevgenieva
- **Copyright**: Copyright © 2026 Mariia O. Savchenko, Igor I. Skrypnik, Yevgeniia A. Yevgenieva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03381v1 (`arXiv:2505.03381v1`); DOI: https://doi.org/10.1007/s10231-026-01742-9; Annali di Matematica Pura ed Applicata
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary & Verification Scope

- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); `0` `sorry`,
  `0` custom axioms, and `0` `megatheorem` axioms.
- **Umbrella target**: `Papers.arxiv_2505_03381`
  ([`Papers/arxiv-2505.03381.lean`](Papers/arxiv_2505_03381/)).
- **Coverage**: Formalizes the main continuity theorem (Theorem 1.1), its
  isotropic $N$-Laplacian specialization (`main.tex:178–180`), Definition (1.6),
  Proposition 3.1, Lemmas 3.1–3.2, Claim (3.12), all Sections 3.1–3.8 and Section 4 arguments, a joint intended-domain
  non-vacuity witness (`theorem1_1_intended_domain_nonvacuous`), and compiling counterexamples +
  repairs for the three compiled-source discrepancies in Preliminaries Lemmas 2.1–2.2 and Sections
  3.1/3.6 (see `## Formalization Notes`).
- **Mathematical scope note**: Theorem 1.1 (`continuous_preciseRepresentative_of_isBoundedWeakSolution`)
  and Proposition 3.1 (`oscillationDichotomy`) are proved at strictly full generality without
  requiring $\Omega$ to be bounded (Section 4 is purely local on cubes $Q \subseteq \Omega$) and
  without the upper assumption $\omega < 2M$ in Proposition 3.1.
- **Canonical shared carriers (`PaperLib` & `TauCeti`)**: Built on `TauCeti`'s
  `Sobolev.W1p`, `Sobolev.W1p0`, `Distributions`, and `preciseRepresentative`, together with the
  paper-independent `PaperLib` modules
  `PaperLib.Analysis.Sobolev.AnisotropicW1p.{Basic,TroisiEmbedding,TroisiSharpness,CubePoincare,StrongDifferentiation}`
  and `PaperLib.Analysis.NonlinearPotentialPDE.WolffPotential`.

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean module | Main Lean declaration(s) |
|:--- |:--- |:--- |
| Exponents & elliptic conditions ((1.1)–(1.2), L98–109) | `Defs.lean` | `IsAnisotropicExponents`, `pMin`, `pMax`, `IsAnisotropicEllipticCoeff` |
| Weak & bounded weak solutions (Def. (1.6), L161–167) | `Defs.lean` | `IsWeakSolution`, `IsBoundedWeakSolution` |
| Wolff potentials & modulus ((1.4), (1.5), (1.7), (3.1)) | `Defs.lean` | `zeroExtAbsMeasure`, `supWolffPotential`, `cubeWolffPotential`, `IsWolffPotentialVanishing`, `anisotropicThetaPow`, `anisotropicTheta` |
| Intrinsic boxes & oscillation ($B^{(\omega)}_\rho$, `essOscOn`) | `Defs.lean` | `anisotropicBox`, `volume_anisotropicBox`, `essSupOn`, `essInfOn`, `essOscOn` |
| Lemma 2.1 (eq. (2.1), L224–230; Formalization Notes) | `Errata.lean` | `lem2_1_uniform_const_false_ofTestFunction`, `lem2_1_uniform_const_false`, `lem2_1_single_fun_diverges`, `lem2_1_repaired`, `lem2_1_repaired_toReal` |
| Lemma 2.2 (eq. (2.2), L234–239; Formalization Notes) | `Errata.lean` | `lem2_2_unguarded_quotient_false`, `lem2_2_unguarded_quotient_false_forall`, `lem2_2_repaired_cleared`, `lem2_2_repaired_of_pos` |
| Sec. 3.1 rescaling & Sec. 3.6 formalization note ((3.4)–(3.6), L279–304, 559) | `Rescaling.lean`, `Errata.lean` | `anisotropicRescaleMap`, `anisotropicRescaleMinus`, `anisotropicRescalePlus`, `anisotropicRescaleCoeff`, `anisotropicRescaleSource`, `isWeakSolution_anisotropicRescale`, `setIntegral_abs_anisotropicRescaleSource`, `sec3_rescaling_erratum` |
| $C^1_c$ box cutoffs (L312, L363) | `BoxCutoff.lean` | `hermiteCutoff1D`, `boxCutoffFun`, `anisotropicBoxCutoffFun` |
| Sec. 3.2 Lemma 3.1 ((3.7), L306–336) | `LocalEnergy.lean` | `localEnergyConst`, `shiftedInvW1p`, `localEnergyEstimate` |
| Sec. 3.3 dichotomy ((3.8)–(3.9), L338–351) | `OscillationBounds.lean` | `unitCube_measure_dichotomy`, `zero_set_measure_of_quarter_measure` |
| Sec. 3.4 Claim (3.12) & sequences ((3.11)–(3.15)), (3.20) | `KilpelainenMaly.lean` | `kmLevelIntegral`, `kmInitI`, `kmLevel`, `kmDelta`, `kmDelta_zero_le`, `kmDelta_succ_le`, `kmLevelIntegral_le_kappa`, `kmAuxW`, `kmSmoothW` |
| Sec. 3.5 bounds & Lemma 3.2 ((3.16)–(3.23), L428–545) | `KilpelainenMalyBounds.lean`, `KilpelainenMalyLemma.lean` | `bound_eq3_19_and_eq3_220`, `troisi_psi_bound`, `kilpelainenMalyLemma` |
| Sec. 3.6 upper bound ((3.24)–(3.25), L548–578) | `OscillationBounds.lean` | `essSupOn_shiftedInvW1p_half_le`, `oscConstC`, `oscConstStar`, `oscBeta` |
| Sec. 3.7 weighted Poincaré bound ((3.26), L580–606) | `OscillationIntegral.lean` | `integral_shiftedInvW1p_le_theta` |
| Sec. 3.8 Proposition 3.1 ((3.2)–(3.3), (3.27)–(3.28), L265–274, 608–635) | `Oscillation.lean` | `oscillationDichotomy` |
| Sec. 4 oscillation decay ((4.1)–(4.6), L636–694) | `Continuity.lean` | `oscEta`, `oscIterRadius`, `oscIterOmega`, `oscIterShiftedBound`, `oscIterOmega_le_nu0`, `oscIterQuantitativeDecay`, `tendsto_essOscOn_ball_zero_of_isBoundedWeakSolution` |
| Theorem 1.1, Isotropic Remark (L171–180), & Joint Witness | `Continuity.lean` | `continuous_preciseRepresentative_of_isBoundedWeakSolution`, `exists_continuousOn_ae_eq_of_isBoundedWeakSolution`, `continuous_preciseRepresentative_isotropicNLaplacian`, `theorem1_1_intended_domain_nonvacuous` |

## Module Breakdown

| Module | Lines | Mathematical content |
|:--- | ---: |:--- |
| `Defs.lean` | 1,465 | Exponents, elliptic coefficients, weak solutions, intrinsic boxes, essential oscillation, Wolff potential modulus |
| `Rescaling.lean` | 1,199 | Intrinsic change of variables to `openCube 0 1`, `ũ⁻`/`ũ⁺`, rescaled weak solution identity |
| `BoxCutoff.lean` | 527 | Cubic Hermite $C^1_c$ cutoffs on `openBox` and `anisotropicBox` |
| `LocalEnergy.lean` | 1,486 | Lemma 3.1 Caccioppoli estimate and `shiftedInvW1p` test-function calculus |
| `KilpelainenMaly.lean` | 1,073 | Section 3.4 level/step sequences `kmLevel`, `kmDelta`, Claim (3.12), and `kmAuxW` |
| `KilpelainenMalyBounds.lean` | 1,399 | Section 3.5 nested box, low-excess, and Troisi--Sobolev estimates |
| `KilpelainenMalyLemma.lean` | 790 | Proof of Lemma 3.2 (`kilpelainenMalyLemma`) |
| `OscillationBounds.lean` | 1,300 | Section 3.3 measure dichotomy and Section 3.6 `essSupOn` bound via strong differentiation |
| `OscillationIntegral.lean` | 539 | Section 3.7 weighted Poincaré integral bound (3.26) |
| `Oscillation.lean` | 564 | Section 3.8 Proposition 3.1 (`oscillationDichotomy`) |
| `Continuity.lean` | 1,135 | Section 4 decay iteration, Theorem 1.1, isotropic specialization, intended-domain witness |
| `Errata.lean` | 934 | Disproofs & repairs for Lemmas 2.1–2.2 and concrete Section 3 scaling counterexample |
| `Papers/arxiv-2505.03381.lean` | 90 | Umbrella module re-exporting all 12 submodules |
| **Total (`Papers/arxiv-2505.03381*`)** | **12,501** | **13 Lean modules**, `0` `sorry`, standard Lean axioms |
