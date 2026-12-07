# Relationship between Hölder Divergence and Functional Density Power Divergence: Intersection and Generalization (`arXiv:2504.17008v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records two repairable mathematical discrepancies identified during the Lean 4
formalization of Masahiro Kobayashi, *Relationship between Hölder Divergence and Functional
Density Power Divergence: Intersection and Generalization*, `arXiv:2504.17008v1` (2025).

---

### 1. Theorem 4.1 at $\gamma = 0$: Normalized vs. Unnormalized Affine Transformation in Appendix B.2

- **Source Location (`arXiv:2504.17008v1`)**:
  - Section 2, Definition 3 (`main.tex` lines 148–158).
  - Section 4, Theorem 4.1 (`main.tex` lines 233–244, eqs. (5c)–(5d)).
  - Appendix B.2 (Subsection $\gamma = 0$, `main.tex` lines 519–533, eq. (21)).
- **Note**:
  In Definition 3, the affine transformation of a function $f$
  under $\tilde{\bm{x}} = \bm{\Sigma}\bm{x} + \bm{\mu}$ ($\det \bm{\Sigma} \neq 0$) is defined with
  the Jacobian determinant factor:
  $$\tilde{f}(\tilde{\bm{x}}) = |\det \bm{\Sigma}|\, f(\bm{x}), \qquad
    d\tilde{\bm{x}} = |\det \bm{\Sigma}|^{-1}\, d\bm{x}.$$
  Under this normalized transformation (`affineTransform`), the Jacobian factor $|\det \bm{\Sigma}|$
  cancels $|\det \bm{\Sigma}|^{-1}$ in the $L^1$ integral and equals $1$ inside the log-ratio
  $\log(\tilde{g}(\tilde{\bm{x}}) / \tilde{f}(\tilde{\bm{x}})) = \log(g(\bm{x}) / f(\bm{x}))$, so:
  $$\langle \tilde{g} \rangle = \langle g \rangle, \qquad
    \langle \tilde{f} \rangle = \langle f \rangle, \qquad
    \left\langle \tilde{g} \log \frac{\tilde{g}}{\tilde{f}} \right\rangle =
    \left\langle g \log \frac{g}{f} \right\rangle.$$
  Consequently, at $\gamma = 0$, the Functional Density Power Divergence
  $$D_{\varphi, 0}(g, f) =
    \varphi'(\langle g \rangle) \left\langle g \log \frac{g}{f} \right\rangle -
    \varphi(\langle g \rangle) + \varphi(\langle f \rangle)$$
  satisfies $D_{\varphi, 0}(\tilde{g}, \tilde{f}) = D_{\varphi, 0}(g, f)$ with scale factor
  $h(\bm{\Sigma}, \bm{\mu}) = 1$ for **every** generator $\varphi : \mathbb{R} \to \mathbb{R}$
  (`fdpDivergence_zero_affineTransform`), not only for the JHHB family (eqs. (5c)–(5d)).

  In Appendix B.2 (`main.tex` lines 522–533), the proof of Theorem 4.1 for $\gamma = 0$ instead uses
  the scaling $\langle \tilde{g} \rangle = |\det \bm{\Sigma}| \langle g \rangle$,
  $\langle \tilde{f} \rangle = |\det \bm{\Sigma}| \langle f \rangle$, and
  $\langle \tilde{g} \log(\tilde{g}/\tilde{f}) \rangle =
  |\det \bm{\Sigma}| \langle g \log(g/f) \rangle$ to obtain the scaling functional equation
  (eq. (21)):
  $$\bar{h}(A)\left[A \varphi'(A X) Z - \varphi(A X) + \varphi(A Y)\right] =
    \varphi'(X) Z - \varphi(X) + \varphi(Y),$$
  which corresponds to the unnormalized coordinate transformation
  `unnormalizedAffineTransform` ($\tilde{g}(\bm{x}) = g(\bm{\Sigma}\bm{x} + \bm{\mu})$, scaling
  both integrals by $|\det \bm{\Sigma}|^{-1}$; replacing $\bm{\Sigma}$ by $\bm{\Sigma}^{-1}$ scales
  by $|\det \bm{\Sigma}|$).
- **Counterexample in Lean 4**:
  `Papers.arxiv_2504_17008.bdpd_zero_isAffineInvariant_not_jhhb` in
  `Papers/arxiv-2504.17008/IntersectionJHHB.lean` proves under standard Lean axioms that the BDPD
  generator $\varphi(z) = \log(1 + z)$ satisfies `IsFDPDGenerator (fun z ↦ Real.log (1 + z))` and
  is affine-invariant at $\gamma = 0$ under Definition 3's `affineTransform` with scale function
  $h(\bm{\Sigma}, \bm{\mu}) = 1$, yet there do not exist $\zeta \ge 0$, $a > 0$, and
  $b \in \mathbb{R}$ such that $\log(1 + z) = a \cdot \mathrm{jhhbGenerator}\ \zeta\ z + b$ for all
  $z > 0$.
- **Amended Statements in Lean 4**:
  1. `Papers.arxiv_2504_17008.fdpDivergence_zero_unnormalizedAffineInvariant_iff` in
     `Papers/arxiv-2504.17008/IntersectionJHHB.lean` proves the full function-space biconditional
     on `PowerIntegrableClass (volume : Measure (Fin d → ℝ)) 0` ($d \ge 1$) under
     `unnormalizedAffineTransform`: affine invariance holds with scale function $h$ if and only if
     there exist $\zeta \ge 0$ and $a > 0$ such that $h(\bm{\Sigma}, \bm{\mu}) =
     |\det \bm{\Sigma}|^\zeta$ (equivalently $|\det \bm{\Sigma}|^{-\zeta}$ under $\bm{\Sigma}^{-1}$)
     and $\varphi(X) = a \cdot \mathrm{jhhbGenerator}\ \zeta\ X + \varphi(1)$ for all $X > 0$.
  2. `Papers.arxiv_2504_17008.fdpd_zero_scale_feq_classification` proves the corresponding
     functional-equation classification for eq. (21).
  3. Downstream Corollary 1 at $\gamma = 0$ (`Papers.arxiv_2504_17008.corollary1_intersection_zero`)
     holds unconditionally for any differentiable `IsFDPDGenerator φ` via Remark 1 alone, without
     relying on the normalized $\gamma = 0$ affine-invariance claim.

---

### 2. Theorem 5.3: Necessity Direction for a Fixed Hölder Generator $\eta$ in Appendix F

- **Source Location (`arXiv:2504.17008v1`)**:
  - Section 5, Theorem 5.3 (`main.tex` lines 340–343).
  - Appendix F (`main.tex` lines 771–795, specifically lines 774–777).
- **Note**:
  Theorem 5.3 states that for the generalized Hölder–FDP composite scoring rule eq. (11)
  (`generalizedHolderScore`)
  $$S_{u, c, \eta, \gamma}(g, f) =
    \eta\left(\frac{u(c \langle g f^\gamma \rangle)}{u(c \langle f^{1+\gamma} \rangle)}\right)
    u(c \langle f^{1+\gamma} \rangle),$$
  strict properness holds if and only if $\psi(z) = \log u(e^z)$ is strictly increasing and convex,
  $u : [0, \infty) \to [0, \infty]$, and $c > 0$.

  While sufficiency holds for every admissible Hölder generator $\eta$ (`IsHolderGenerator γ η`),
  the necessity proof in Appendix F (`main.tex` lines 774–777) writes
  $$S(g, f) \overset{(a)}{\ge}
    -\frac{u(c \langle g f^\gamma \rangle)^{1+\gamma}}{u(c \langle f^{1+\gamma} \rangle)^\gamma}
    \overset{(b)}{\ge} -u(c \langle g^{1+\gamma} \rangle)$$
  and claims that inequality (b) must hold because $S(g, f) \ge S(g, g) =
  -u(c \langle g^{1+\gamma} \rangle)$. For a single fixed Hölder generator $\eta$ where inequality
  (a) is strict (for instance $\eta(z) = \gamma - (1 + \gamma) z$), $S(g, f) \ge -u(c \langle g^{1+\gamma} \rangle)$
  does not imply inequality (b).

  Concretely, taking $\eta(z) = \gamma - (1 + \gamma) z$ (`dpdHolderEta γ`), $c = 1 > 0$, and
  $u(z) = \log(1 + z)$ for $z \ge 0$ (extended continuously and strictly monotonically by $u(z) = z$
  for $z < 0$), eq. (11) simplifies identically to the BDPD score
  $S_{\varphi, \gamma}(g, f) = \gamma \log(1 + \langle f^{1+\gamma} \rangle) -
  (1 + \gamma) \log(1 + \langle g f^\gamma \rangle)$, which is **strictly proper** on
  $(\mathcal{F}_\gamma(\nu), \mathcal{P}_\gamma(\nu))$ for every $\gamma > 0$ and every measure
  space $\nu$ (by Theorem A.1 and its finite-at-zero companion), even though
  $\psi(z) = \log u(e^z) = \log \log(1 + e^z)$ is **not convex** on $\mathbb{R}$ (for instance,
  $\frac{1}{2}(\psi(0) + \psi(6)) < \psi(3)$ since
  $\log(1 + e^0) \log(1 + e^6) < 1 \cdot 7 < 9 < (\log(1 + e^3))^2$).
- **Counterexample in Lean 4**:
  `Papers.arxiv_2504_17008.bdpd_generalizedHolderScore_strictlyProper_not_logConvex` in
  `Papers/arxiv-2504.17008/GeneralizedHolderCharacterization.lean` proves under standard Lean
  axioms that on every measure space $\nu$ and for every $\gamma > 0$, $u(z) = \log(1 + z)$ on
  $[0, \infty)$ (extended by $z$ on $(-\infty, 0)$) is continuous, strictly increasing, and
  nonnegative on $[0, \infty)$, `dpdHolderEta γ` satisfies `IsHolderGenerator γ`,
  `generalizedHolderScore ν u 1 (dpdHolderEta γ) γ` satisfies `IsStrictlyProperScore` on
  $(\mathcal{F}_\gamma(\nu), \mathcal{P}_\gamma(\nu))$, and
  `¬ ConvexOn ℝ Set.univ (fun z ↦ Real.log (u (Real.exp z)))`.
- **Amended Statement in Lean 4**:
  `Papers.arxiv_2504_17008.theorem_H_FDP_nonnegative_repaired` in
  `Papers/arxiv-2504.17008/GeneralizedHolderCharacterization.lean` proves the sharp repaired
  characterization: on any measure space admitting two disjoint measurable sets of positive finite
  measure, for any continuous strictly increasing $u : \mathbb{R} \to \mathbb{R}$, $c \neq 0$, and
  $\gamma > 0$, the generalized Hölder–FDP composite scoring rule eq. (11) is proper on
  $\mathcal{F}_\gamma(\nu)$ (for pairs with $\langle g f^\gamma \rangle > 0$) **for every
  admissible Hölder generator $\eta$** (`IsHolderGenerator γ η`) if and only if $c > 0$,
  $u(0) \ge 0$, $u(z) > 0$ for all $z > 0$, and `IsFDPDGenerator (fun z ↦ Real.log (u z))` (in
  which case strict properness on $\mathcal{P}_\gamma(\nu)$ also holds for every admissible $\eta$
  via `generalizedHolderScore_prob_eq_iff`).

---

### 3. Finite `ℝ → ℝ` Encoding and Domain Conventions

- **Finite `ℝ → ℝ` vs. Extended-Real $[-\infty, \infty]$ Codomains**:
  In the preprint (Definitions 5 and 6), $\psi$, $\varphi$, and $\xi$ are written with
  extended-real codomains $[-\infty, \infty]$ and $[0, \infty]$. In this Lean 4 formalization,
  all generators and divergences are encoded as total real-valued functions `ℝ → ℝ` using
  Mathlib's `Real.log` (where `Real.log 0 = 0` by totalization). Consequently, theorems involving
  `Real.log (crossPowerIntegral ν γ g f)` or `IsFDPDGenerator` include explicit positivity guards
  `0 < crossPowerIntegral ν γ g f` (e.g., `fdpDivergence_nonneg`, `fdpDivergence_eq_zero_iff`,
  `fdpDivergence_prob_eq_zero_iff`, `fdpDivergence_pos_affineInvariant_iff`,
  `xiHolderDivergence_nonneg`, `theorem_H_FDP_nonnegative_repaired`,
  `fdpDivergence_isValidDivergence_iff_isFDPDGenerator`). For finite-at-zero generators satisfying
  $\varphi(0) < \varphi(z)$ for all $z > 0$ (such as DPD, JHHB for $\zeta > 0$, and BDPD for
  $\lambda_1 > 0$), companion theorems `fdpDivergence_pos_of_crossPowerIntegral_eq_zero`,
  `fdpDivergence_nonneg_of_lt_at_zero`, and `fdpDivergence_prob_eq_zero_iff_of_lt_at_zero` in
  `FDPDNonnegativity.lean` (and `xiHolderDivergence_pos_of_crossPowerIntegral_eq_zero` in
  `XiHolderGeneralization.lean`) cover the boundary case $\langle g f^\gamma \rangle = 0$.
- **Global `StrictMono` Asymmetry in `ScoreEquivalentOn`**:
  `ScoreEquivalentOn F S₁ S₂` (Definition 2 in `Defs.lean`) requires a globally strictly
  increasing link `τ : ℝ → ℝ` (`StrictMono τ`) on all of `ℝ`. In Theorem 4.2
  (`IntersectionJHHB.lean`), `scoreEquivalentOn_holderScore_jhhbScore` holds for all `ζ ≥ 0`
  (including `ζ = 0` via `w ↦ -Real.exp (-w)`), whereas the reverse direction
  `scoreEquivalentOn_jhhbScore_holderScore` requires `0 < ζ` because at `ζ = 0` the inverse link
  `w ↦ -Real.log (-w)` is only defined and strictly increasing on `(-∞, 0)` rather than globally on
  `ℝ`.
- **`V 0 = 0` and Half-Line Conditions in Assumption 1 and Lemma 1**:
  In `GeneralizedHolderCharacterization.lean`, `HolderFormAssumption` (Assumption 1) incorporates
  `V 0 = 0` (matching Kanamori & Fujisawa Assumption 4.2(b), required for integrability of
  `V ∘ g` on `ℝ` for compactly supported `g`) and `Continuous`/`StrictMono` of `u, v` on `ℝ`.
  This forces the additive shift `b = 0` directly in `lemma_relation_V_and_U` (Lemma 1). Moreover,
  `lemma_relation_V_and_U` establishes `u (a * y) = v y` on the sign-compatible half-line
  `0 ≤ y * V c₀` (which suffices for all `y = I * V c` with `c > 0, I ≥ 0` in Theorem 5.2),
  rather than on all of `ℝ`, since `NonnegFunctionClass` only tests nonnegative functions.
- **Abstract Scalar Form of the $\gamma \to 0^+$ Limit**:
  In `RelatedDivergences.lean`, `tendsto_fdpDivergence_scalar_limit` and
  `tendsto_fdpDivergence_limit` prove the $\gamma \to 0^+$ limit for abstract scalar functions
  `G C F : ℝ → ℝ` satisfying `G 0 = C 0 = G₀`, `HasDerivAt G L_g 0`, `HasDerivAt C L_f 0`, and
  `Tendsto F (𝓝[>] 0) (𝓝 F₀)`, rather than specializing to `powerIntegral` and
  `crossPowerIntegral` via differentiation under the integral sign.

## Source & Attribution

- **Title**: *Relationship between Hölder Divergence and Functional Density Power Divergence: Intersection and Generalization*
- **Author(s)**: Masahiro Kobayashi
- **Copyright**: Copyright © 2025 Masahiro Kobayashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.17008 (`arXiv:2504.17008v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:2504.17008v1` inside
`namespace Papers.arxiv_2504_17008`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Two repairable source discrepancies identified during
formalization — Theorem 4.1 at $\gamma = 0$ (normalized vs. unnormalized affine transformation) and
Theorem 5.3's necessity direction for a fixed Hölder generator $\eta$ — are documented in
`## Formalization Notes` with formal counterexamples and sharp repaired characterizations. Figure 1 in the
preprint is an illustrative Venn diagram summarizing the relationships among the divergence
families and introduces no additional formal claims.

1. **Section 2 (`Defs.lean`)**: Measure-theoretic integrals $\langle f \rangle$,
   $\langle f^{1+\gamma} \rangle$, $\langle g f^\gamma \rangle$, and
   $\langle g \log(g/f) \rangle$ (`expectIntegral`, `powerIntegral`, `crossPowerIntegral`,
   `relEntropyIntegral`, bridged to `InformationTheory.densityRelEntropy`), function classes
   $\mathcal{L}_0, \mathcal{F}_\gamma, \mathcal{P}, \mathcal{P}_\gamma$ (`NonnegFunctionClass`,
   `PowerIntegrableClass`, `ProbDistClass`, `PowerProbDistClass`, bridged to
   `InformationTheory.IsProbDensity`), composite scoring rules and induced divergences (Definition 1,
   bridged to `InformationTheory.IsStochasticDivergenceOn`), equivalence of composite scoring rules
   (Definition 2), and affine transformations on $\mathbb{R}^d$ with the Lebesgue Jacobian
   change-of-variables formula (Definition 3).
2. **Section 3 (`RelatedDivergences.lean`)**: Hölder score and divergence (Definition 4), affine
   invariance of Hölder divergence with scale factor $|\det \bm{\Sigma}|^{-\gamma}$, DPD / PS / BHD
   special cases (including admissibility of `bhdHolderEta` and recovery of DPD and
   $\gamma$-divergence), Functional Density Power Divergence (FDPD) and Score (FDPS) (Definition 5,
   Eq. (3)), composite-score representation for $\gamma > 0$ and constant-derivative characterization
   at $\gamma = 0$ (Remark 1), generator affine-transformation invariance, the $\gamma \to 0^+$ scalar
   and integral limits, and admissibility of the DPD, $\gamma$-divergence, JHHB, and BDPD
   generators.
3. **Hölder Inequality & Step Functions (`HolderInequality.lean`)**: Measure-theoretic Hölder
   inequality and a.e. proportionality equality condition on $\mathcal{F}_\gamma$
   (`crossPowerIntegral_le_rpow_mul_rpow`, `crossPowerIntegral_eq_rpow_mul_rpow_iff`),
   nonnegativity and strict properness of Hölder divergence (`holderDivergence_nonneg`,
   `isStrictlyProperScore_holderScore`), two-set step function constructions (`twoSetStep`,
   `exists_equal_norm_pair_with_cross`), and Lebesgue disjoint-set witnesses on $\mathbb{R}$ and
   $\mathbb{R}^d$.
4. **Appendix A (`FDPDNonnegativity.lean`)**: Theorem A.1 (nonnegativity and zero-equality
   conditions for FDPD on $\mathcal{F}_\gamma$ and $\mathcal{P}_\gamma$, plus finite-at-zero
   companions), monotonicity-based convexity without a priori continuity
   (`convexOn_univ_of_monotone_of_fixed_weight_le`), Theorem A.2, and Corollary 2.
5. **Functional Equations (`FunctionalEquations.lean`)**: Cauchy and Jensen functional equations on
   $\mathbb{R}$ and $(0, \infty)$ (Aczél & Dhombres, pp. 25–30), the JHHB generator
   $\varphi_\zeta$, and the core difference-scaling classification
   (`fdpd_difference_scale_feq_classification`).
6. **Section 4 & Appendices B–C (`IntersectionJHHB.lean`)**: The JHHB divergence family (eqs.
   (5a)–(5d)), Theorem 4.1 (proved directly on function space for $\gamma > 0$, together with the
   $\gamma = 0$ normalized counterexample and unnormalized function-space repair documented in
   `## Formalization Notes`), Theorem 4.2 (with global score equivalence for all $\zeta \ge 0$), and
   Corollary 1 for arbitrary FDPD generators.
7. **Section 5 & Appendix D (`XiHolderGeneralization.lean`)**: $\xi$-Hölder score and divergence
   (Definition 6, eqs. (8)–(9)), two-step nonnegativity, strict properness on $\mathcal{P}_\gamma$,
   reductions to Hölder score and FDPS, and Theorem 5.1 (Appendix D).
8. **Section 5 & Appendices E–F (`GeneralizedHolderCharacterization.lean`)**: Assumption 1, Lemma 1,
   Lemma 2 (derived from properness of composite scoring rules), Theorem 5.2 (Appendix E, deriving
   $a m \neq 1$ and $\gamma > 0$ from Kanamori & Fujisawa Assumption 4.2(b)), Theorem 5.3
   (Appendix F, including the fixed-$\eta$ BDPD counterexample and sharp universal-$\eta$ repair in
   `## Formalization Notes`), and joint intended-domain non-vacuity witnesses on Lebesgue measure.

---

## Section-to-Module Mapping

| Paper Section | Module | Summary |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv-2504.17008/Defs.lean` | Integrals, function spaces $\mathcal{L}_0, \mathcal{F}_\gamma, \mathcal{P}, \mathcal{P}_\gamma$, Definitions 1–3 |
| Section 3 | `Papers/arxiv-2504.17008/RelatedDivergences.lean` | Definitions 4–5 (Hölder divergence, FDPD, FDPS), Remark 1, special cases, $\gamma \to 0^+$ limit |
| Section 3 & Appendix A | `Papers/arxiv-2504.17008/HolderInequality.lean` | Hölder inequality & equality on $\mathcal{F}_\gamma$, Hölder strict properness, two-set step functions |
| Appendix A | `Papers/arxiv-2504.17008/FDPDNonnegativity.lean` | Theorems A.1–A.2, Corollary 2, finite-at-zero companions |
| Appendix B (functional equations) | `Papers/arxiv-2504.17008/FunctionalEquations.lean` | Aczél Cauchy/Jensen functional equations, JHHB generator, difference-scaling classification |
| Section 4 & Appendices B–C | `Papers/arxiv-2504.17008/IntersectionJHHB.lean` | JHHB family (5a)–(5d), Theorems 4.1–4.2, Corollary 1, Note #1 |
| Section 5 & Appendix D | `Papers/arxiv-2504.17008/XiHolderGeneralization.lean` | Definition 6 ($\xi$-Hölder), strict properness, reductions, Theorem 5.1 |
| Section 5 & Appendices E–F | `Papers/arxiv-2504.17008/GeneralizedHolderCharacterization.lean` | Assumption 1, Lemmas 1–2, Theorems 5.2–5.3, Note #2, non-vacuity witnesses |

---

## Statement Fidelity Table

| Source Ref | Kind | Informal Statement Summary | Lean Declaration | Module | Status | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section 2 | Def | Integrals $\langle f \rangle, \langle f^{1+\gamma} \rangle, \langle g f^\gamma \rangle, \langle g \log(g/f) \rangle$ and classes $\mathcal{L}_0, \mathcal{F}_\gamma, \mathcal{P}, \mathcal{P}_\gamma$ | `expectIntegral`, `powerIntegral`, `crossPowerIntegral`, `relEntropyIntegral`, `NonnegFunctionClass`, `PowerIntegrableClass`, `ProbDistClass`, `PowerProbDistClass` | `Defs.lean` | Verified | Bridged to `InformationTheory.densityRelEntropy` and `InformationTheory.IsProbDensity` |
| Definition 1 | Def | Composite scoring rule $S(g, f) = T(\langle g U(f) \rangle, \langle V(f) \rangle)$, strict properness, and induced divergence $D(g, f) = S(g, f) - S(g, g)$ | `compositeScore`, `scoreDivergence`, `IsStrictlyProperScore`, `IsStrictlyProperScore.isStochasticDivergenceOn` | `Defs.lean` | Verified | Bridged to `InformationTheory.IsStochasticDivergenceOn` |
| Definition 2 | Def | Equivalence of composite scoring rules $S_1(g, f) = \tau(S_2(g, f))$ via strictly increasing $\tau$ | `ScoreEquivalentOn`, `ScoreEquivalentOn.isStrictlyProperScore_iff` | `Defs.lean` | Verified | Equivalence relation and preservation of strict properness |
| Definition 3 | Def | Affine transformation $\tilde{f}(\tilde{\bm{x}}) = |\det \bm{\Sigma}| f(\bm{x})$ and affine-invariant divergence $h(\bm{\Sigma}, \bm{\mu}) D(\tilde{g}, \tilde{f}) = D(g, f)$ | `affineTransform`, `unnormalizedAffineTransform`, `powerIntegral_affineTransform`, `crossPowerIntegral_affineTransform`, `IsAffineInvariantWith`, `IsAffineInvariant` | `Defs.lean` | Verified | Lebesgue Jacobian change-of-variables proved under a.e. nonnegativity |
| Definition 4 | Def | Hölder score (eqs. (1a)–(1b)) and divergence (eqs. (2a)–(2b)), affine invariance, strict properness, and DPD / PS / BHD special cases | `IsHolderGenerator`, `holderScore`, `holderDivergence`, `holderDivergence_affineTransform`, `dpdHolderEta`, `psHolderEta`, `bhdHolderEta`, `isHolderGenerator_bhdHolderEta`, `holderDivergence_nonneg`, `isStrictlyProperScore_holderScore` | `RelatedDivergences.lean`, `HolderInequality.lean` | Verified | Includes `holderDivergence_dpdHolderEta_eq`, `holderDivergence_psHolderEta_eq`, and `holderScore_eq_compositeScore` |
| Definition 5 | Def | Functional Density Power Divergence (Eq. (3), eqs. (3a)–(3b)) and Score (eqs. (4a)–(4b)) generated by $\varphi$ with $\psi(z) = \varphi(e^z)$ continuous, strictly increasing, and convex | `IsFDPDGenerator`, `fdpDivergence`, `fdpScore`, `fdpDivergence_affine_generator`, `tendsto_fdpDivergence_scalar_limit`, `tendsto_fdpDivergence_limit` | `RelatedDivergences.lean` | Verified | Includes DPD, $\gamma$-divergence, JHHB, and BDPD generator proofs |
| Remark 1 | Remark | FDPS is a composite scoring rule for all $\varphi$ when $\gamma > 0$, and at $\gamma = 0$ if and only if $\varphi'$ is constant on $(0, \infty)$ | `fdpScore_eq_compositeScore_of_pos`, `fdpScore_zero_isComposite_iff_deriv_const` | `RelatedDivergences.lean` | Verified | Exact necessary and sufficient condition at $\gamma = 0$ |
| Theorem 4.1 & Appendix B | Theorem | Affine-invariance classification of FDPD into the JHHB divergence family (eqs. (5a)–(5d)) | `jhhbGenerator`, `jhhbDivergence`, `fdpDivergence_pos_affineInvariant_iff`, `fdpd_pos_affine_feq_classification`, `bdpd_zero_isAffineInvariant_not_jhhb`, `fdpDivergence_zero_unnormalizedAffineInvariant_iff`, `fdpd_zero_scale_feq_classification` | `FunctionalEquations.lean`, `IntersectionJHHB.lean` | Verified (repaired at $\gamma = 0$) | Function-space biconditional for $\gamma > 0$; $\gamma = 0$ counterexample and unnormalized repair in `## Formalization Notes` #1 |
| Theorem 4.2 & Appendix C | Theorem | Representation of JHHB divergence ($\gamma > 0, \zeta \ge 0$) as a Hölder divergence with generator $\eta_{\gamma, \zeta}$ (eq. (28)) | `jhhbHolderEta`, `isHolderGenerator_jhhbHolderEta`, `fdpScore_jhhb_eq_jhhbSignedLink_holderScore`, `scoreEquivalentOn_jhhbScore_holderScore`, `scoreEquivalentOn_holderScore_jhhbScore` | `IntersectionJHHB.lean` | Verified | Global score equivalence proved for all $\zeta \ge 0$ (including $\zeta = 0$) |
| Corollary 1 | Corollary | Intersection of Hölder divergence and FDPD consists of JHHB for $\gamma > 0, \zeta \ge 0$ (eqs. (5a)–(5b)) and KL for $\gamma = 0, \zeta = 1$ (eq. (5c) with $\zeta = 1$) | `jhhbDivergence_one_zero_eq_holderDivergence_zero`, `jhhbGenerator_deriv_const_iff_zeta_eq_one`, `corollary1_intersection_pos`, `corollary1_intersection_zero` | `IntersectionJHHB.lean` | Verified | Proved for arbitrary admissible FDPD generators $\varphi$ |
| Definition 6 | Def | $\xi$-Hölder score (eq. (8)) and divergence (eq. (9)), two-step nonnegativity, strict properness on $\mathcal{P}_\gamma$, and special-case reductions | `IsXiGenerator`, `xiHolderScore`, `xiHolderDivergence`, `xiHolderDivergence_nonneg`, `xiHolderDivergence_prob_eq_zero_iff`, `xiHolderScore_id_eq_holderScore`, `xiHolderScore_dpdEta_eq_fdpScore`, `xiHolderScore_psEta_eq_neg_exp_neg_fdpScore_log` | `XiHolderGeneralization.lean` | Verified | Includes both steps (a) and (b) of nonnegativity and zero-characterization |
| Theorem 5.1 & Appendix D | Theorem | Exponential lower bound on FDPS in terms of $\varphi_* = \log \circ \varphi$ and log-convexity characterization | `fdpScore_ge_neg_exp_neg_fdpScore_log`, `isFDPDGenerator_log_comp_iff` | `XiHolderGeneralization.lean` | Verified | Continuity derived automatically from convexity on $\mathbb{R}$ |
| Assumption 1 | Assumption | Generalized Hölder composite score form eq. (10) with $u(\langle g U(g) \rangle) = v(\langle V(g) \rangle)$ on nonnegative functions | `HolderFormAssumption`, `HolderFormAssumption.scale_step_eq`, `HolderFormAssumption.unit_step_eq`, `HolderFormAssumption.two_step_eq` | `GeneralizedHolderCharacterization.lean` | Verified | Measure-theoretic formulation on `volume : Measure ℝ`; step identities derived |
| Lemma 1 | Lemma | Under Assumption 1, $u(a y) = v(y)$ and $z U(z) = a V(z)$ for a constant $a > 0$ | `lemma_relation_V_and_U` | `GeneralizedHolderCharacterization.lean` | Verified | Proved directly from Assumption 1 without auxiliary inverse-link hypotheses |
| Lemma 2 | Lemma | Euler–Lagrange stationarity ODE $V'(z) = m z U'(z)$ ($m \neq 0$) for proper composite scoring rules | `lemma_kanamori_euler_lagrange` | `GeneralizedHolderCharacterization.lean` | Verified | Derived directly from properness on two-set step functions via `IsLocalMin.hasDerivAt_eq_zero` |
| Theorem 5.2 & Appendix E | Theorem | Power-law forms $U(z) = c z^\gamma$, $V(z) = (c/a) z^{1+\gamma}$, $u(c I) = v((c/a) I)$, and score form eq. (11) | `theorem_formula_V_and_U_of_euler_lagrange`, `theorem_formula_V_and_U`, `generalizedHolderScore`, `holderAssump_eq_generalizedHolderScore`, `generalizedHolderScore_one_eq_xiHolderScore` | `GeneralizedHolderCharacterization.lean` | Verified | Derives $a m \neq 1$ and $\gamma > 0$ from Assumption 4.2(b) ($\lim_{z \to 0^+} V'(z)$ exists) |
| Theorem 5.3 & Appendix F | Theorem | Necessary and sufficient conditions on $u$ and $c > 0$ for eq. (11) to define a proper composite scoring rule | `isFDPDGenerator_log_comp_mul_iff`, `generalizedHolderScore_self_le`, `generalizedHolderScore_prob_eq_iff`, `bdpd_generalizedHolderScore_strictlyProper_not_logConvex`, `theorem_H_FDP_nonnegative_repaired` | `GeneralizedHolderCharacterization.lean` | Verified (repaired) | Fixed-$\eta$ counterexample and universal-$\eta$ sharp biconditional in `## Formalization Notes` #2 |
| Theorem A.1 | Theorem | Nonnegativity of FDPD on $\mathcal{F}_\gamma$ ($\gamma > 0$) and zero-equality characterizations on $\mathcal{F}_\gamma$ and $\mathcal{P}_\gamma$ | `fdpDivergence_two_step_decomposition`, `fdpDivergence_nonneg`, `fdpDivergence_eq_zero_iff`, `fdpDivergence_eq_zero_iff_of_strictConvex`, `fdpDivergence_prob_eq_zero_iff`, `fdpDivergence_nonneg_of_lt_at_zero` | `FDPDNonnegativity.lean` | Verified | Includes finite-at-zero companions covering $\langle g f^\gamma \rangle = 0$ |
| Theorem A.2 | Theorem | Converse: nonnegativity of FDPD on $\mathcal{F}_\gamma$ with positivity on different supports implies $\psi(z) = \varphi(e^z)$ is continuous, strictly increasing, and convex | `convexOn_univ_of_monotone_of_fixed_weight_le`, `isFDPDGenerator_of_fdpDivergence_nonneg_on`, `isFDPDGenerator_of_fdpDivergence_nonneg` | `FDPDNonnegativity.lean` | Verified | Requires no a priori continuity hypothesis on $\varphi$ |
| Corollary 2 | Corollary | FDPD is a valid divergence on $\mathcal{F}_\gamma$ and $\mathcal{P}_\gamma$ if and only if $\psi(z) = \varphi(e^z)$ is continuous, strictly increasing, and convex | `fdpDivergence_isValidDivergence_iff_isFDPDGenerator` | `FDPDNonnegativity.lean` | Verified | Exact two divergence conditions of Corollary 2; no continuity assumption |
| Non-Vacuity | Witness | Joint intended-domain non-vacuity on Lebesgue measure (`volume : Measure ℝ` and `Measure (Fin d → ℝ)`) | `unitIntervalDensity_mem_powerProbDistClass`, `volume_real_disjoint_half_intervals`, `volume_real_exists_disjoint_sets`, `volume_pi_exists_disjoint_sets`, `holderFormAssumption_witness_power` | `HolderInequality.lean`, `GeneralizedHolderCharacterization.lean` | Verified | Instantiates all standing hypotheses jointly on concrete Lebesgue objects |
