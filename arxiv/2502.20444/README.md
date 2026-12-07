# Constant Maps in Equivariant Topological Strings and Geometric Modeling of Fluxes

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, Jeffrey–Kirwan residue localization formulas,
constant-map identities, and toric geometry examples of Luca Cassia and Kiril Hristov,
*Constant maps in equivariant topological strings and geometric modeling of fluxes*
(`arXiv:2502.20444v4`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` of
Luca Cassia and Kiril Hristov, *Constant maps in equivariant topological strings and geometric
modeling of fluxes* (`arXiv:2502.20444v4`). Each item records a minor typographical or notational
discrepancy in a displayed equation together with its verified Lean 4 counterexample and repaired
statement in `namespace Papers.arxiv_2502_20444`.

---

### 1. Subscript Typo in the First-Order Expansion of $\mathrm{vol}_{\mathbb{P}^k}$ (Section 3.3)

- **Source location**: `arXiv:2502.20444v4`, Section 3.3 (*Projective space, $\mathbb{P}^k$*),
  unlabelled equation (3.25), `main.tex` lines 1122–1124:
  $$\lim_{\epsilon_i \to 0} \mathrm{vol}_{\mathbb{P}^k}(t, \epsilon) = \frac{t^k}{k!} - \frac{t^{k+1}}{(k+1)!} \sum_{i=1}^{k+1} \epsilon_k + \mathcal{O}(\epsilon^2).$$
- **Note**: The summand is printed with a fixed subscript $\epsilon_k$ rather than the
  summation index $\epsilon_i$. Because $\mathrm{vol}_{\mathbb{P}^k}(t, \epsilon)$ is symmetric in
  $(\epsilon_1, \dots, \epsilon_{k+1})$, expanding $\sum_{i=1}^{k+1} \mathrm{e}^{-\epsilon_i t} /
  \prod_{j \ne i} (\epsilon_j - \epsilon_i)$ via Lagrange interpolation gives
  $-\frac{t^{k+1}}{(k+1)!} \sum_{i=1}^{k+1} \epsilon_i$ at order $\epsilon^1$.
- **Counterexample**: `Papers.arxiv_2502_20444.projSpace_firstOrder_literal_index_typo_counterexample`
  in [`BasicExamples.lean`](Papers/arxiv_2502_20444/BasicExamples.lean) evaluates $k = 1$ ($\mathbb{P}^1$) in the positive
  chamber $\eta = (1)$ at $t = (1)$ and distinct weights $\epsilon = (1, 2)$ (where 1-indexed
  $\epsilon_k = \epsilon_1$ corresponds to `0 : Fin 2`), showing that the difference quotient
  $(\mathrm{vol}_{\mathbb{P}^1}(t, s\epsilon) - 1)/s$ does not converge as $s \to 0$ to
  $-\frac{1}{2} \sum_{i=1}^2 \epsilon_1 = -1$ (its limit is $-\frac{3}{2}$).
- **Formalized statement**: `Papers.arxiv_2502_20444.tendsto_equivariantVolume_projSpace_firstOrder`
  in [`BasicExamples.lean`](Papers/arxiv_2502_20444/BasicExamples.lean) proves for all $k \in \mathbb{N}$ and pairwise
  distinct $\epsilon : \mathrm{Fin}(k + 1) \to \mathbb{R}$ that
  $$\lim_{s \to 0,\, s \ne 0} \frac{\mathrm{vol}_{\mathbb{P}^k}(t, s\epsilon) - t_0^k / k!}{s} = -\frac{t_0^{k+1}}{(k+1)!} \sum_{i=0}^k \epsilon_i.$$

---

### 2. Subscript Typo in the Mesonic Generating Function of Local $\mathbb{P}^1 \times \mathbb{P}^1$ (Section 4.5)

- **Source location**: `arXiv:2502.20444v4`, Section 4.5 (*Local $\mathbb{P}^1 \times \mathbb{P}^1$*),
  equation (4.42), `main.tex` lines 1521–1524:
  $$\mathbb{V}(\lambda_{\mathrm{mes.}}, \epsilon) = \frac{8\,\mathrm{e}^{\epsilon_i \lambda^i} \sum_{i=1}^5 \epsilon_5}{(2(\epsilon_1 + \epsilon_3) + \epsilon_5)(2(\epsilon_1 + \epsilon_4) + \epsilon_5)(2(\epsilon_2 + \epsilon_3) + \epsilon_5)(2(\epsilon_2 + \epsilon_4) + \epsilon_5)}.$$
- **Note**: The numerator sum is printed as $\sum_{i=1}^5 \epsilon_5$ ($= 5\epsilon_5$)
  instead of $\sum_{i=1}^5 \epsilon_i$. The subsequent lines (`main.tex` lines 1539–1545) define
  $\nu_1 = \sum_{i=1}^5 \epsilon_i$ and write the reduced numerator cleanly in terms of $\nu_1$.
- **Counterexample**: `Papers.arxiv_2502_20444.localP1xP1_mesonic_literal_index_typo_counterexample`
  in [`ToricResolutions.lean`](Papers/arxiv_2502_20444/ToricResolutions.lean) verifies on the regular equivariant parameter
  $\epsilon = (1, 2, 1, 2, 0)$ in the positive chamber $\eta = (1, 1)$ at $\lambda_{\mathrm{mes.}} = 0$
  (`IsRegularEquivParam` and `IsMesonicTwist` both satisfied) that
  $\mathbb{V}(0, \epsilon) = \mathrm{vol}_{K_{F_0}}(0, \epsilon) = \frac{1}{24} \ne 0$, whereas the
  literal expression with $\sum_{i=1}^5 \epsilon_5$ evaluates to $0$.
- **Formalized statement**: `Papers.arxiv_2502_20444.mesonicEquivVolume_localP1xP1` and
  `Papers.arxiv_2502_20444.genFun_localP1xP1_of_isMesonicTwist` in
  [`ToricResolutions.lean`](Papers/arxiv_2502_20444/ToricResolutions.lean) prove the four-pole collapse with numerator
  $8\,\mathrm{e}^{\sum_{i=1}^5 \epsilon_i \lambda_{\mathrm{mes.}}^i} \sum_{i=1}^5 \epsilon_i$.

---

### 3. Total-Space $\log \mathbb{V}_Y$ vs. Fiber $\log \mathbb{V}_X$ in the Mesonic Charge Constraint (Section 5.2)

- **Source location**: `arXiv:2502.20444v4`, Section 5.2 (*Mesonic charge constraint*),
  equation `\label{eq:mesonicchargeconstraint}` and equation (5.38),
  `main.tex` lines 1907–1921:
  $$n_i \stackrel{!}{=} \left.\sum_k n_k \frac{\partial^2 \log \mathbb{V}_Y}{\partial \epsilon_k \partial \lambda^i}\right|_{\lambda = \lambda_{\mathrm{mes.}}}.$$
- **Note**: Equations `\label{eq:mesonicchargeconstraint}` and (5.38) print the total-space
  generating function $\log \mathbb{V}_Y$ in place of the fiber generating function
  $\log \mathbb{V}_X$ (consistent with Footnote 15 on line 1905, which characterizes the constraint
  as applying $\sum_k n_k \partial_{\epsilon_k}$ to the fiber mesonic constraint
  `\label{eq:mesonicconstraint}`). Because the north- and south-pole spindle localization branches
  shift the fiber equivariant parameters unequally ($\epsilon_i^+ \ne \epsilon_i^-$),
  $\sum_i v_\alpha^i \partial_{\lambda^i} \log \mathbb{V}_Y$ is a weighted combination of
  $\nu_\alpha^+$ and $\nu_\alpha^-$ rather than $\sum_i v_\alpha^i \epsilon_i$, so the linear
  contraction in (5.38) and the resolved-conifold reduction in (5.40) hold for $\log \mathbb{V}_X$
  rather than $\log \mathbb{V}_Y$.
- **Counterexample**: `Papers.arxiv_2502_20444.literalTotalMesonicChargeRHS_counterexample` in
  [`MesonicChargeConstraint.lean`](Papers/arxiv_2502_20444/MesonicChargeConstraint.lean) constructs a regular Calabi–Yau
  resolved-conifold fibration over $\mathbb{WP}^1_{1,5}$ with fluxes $n = (1, 2, 3, 0)$ and fiber
  parameters $\epsilon = (1, 4, 2, 2)$ satisfying `IsCalabiYauCharge QY`,
  `IsRegularEquivParam QY ηY εY`, and $\epsilon_1 \epsilon_2 = \epsilon_3 \epsilon_4 = 8$ together
  with $\epsilon_1 n_2 + \epsilon_2 n_1 = \epsilon_3 n_4 + \epsilon_4 n_3 = 6$; on this regular
  configuration the literal $\log \mathbb{V}_Y$ right-hand side at index $i = 4$ (`3 : Fin 4`)
  evaluates to $-1964197 / 118015350 \ne 0 = n_4$.
- **Formalized statement**: `Papers.arxiv_2502_20444.IsFiberMesonicChargeConstraint`,
  `Papers.arxiv_2502_20444.sum_fan_mul_fiberMesonicChargeRHS`, and
  `Papers.arxiv_2502_20444.isFiberMesonicChargeConstraint_resolvedConifold_iff` in
  [`MesonicChargeConstraint.lean`](Papers/arxiv_2502_20444/MesonicChargeConstraint.lean) formulate the constraint using
  $\log \mathbb{V}_X$ and prove both the fan-cokernel contraction (5.38) and the resolved-conifold
  equivalence $\epsilon_1 n_2 + \epsilon_2 n_1 = \epsilon_3 n_4 + \epsilon_4 n_3$ (5.40).

---

### 4. Overall Sign of the 8-Form Anomaly Polynomial $I_8$ in Pontryagin Classes (Appendix A)

- **Source location**: `arXiv:2502.20444v4`, Appendix A (*Exact M2-brane charge*),
  equation (A.2), `main.tex` line 2479:
  $$I_8 = -\frac{1}{2 \cdot 4!}\left(\frac{1}{4} p_1^2 - p_2\right),$$
  followed on line 2491 (equation (A.4)) for $c_1(TX_\circ) = 0$ by
  $$I_8 = -\frac{c_4(TX_\circ)}{24}.$$
- **Note**: For a complex vector bundle with $c_1 = 0$, the Pontryagin–Chern relations give
  $p_1 = -2 c_2$ and $p_2 = c_2^2 + 2 c_4$, whence $\frac{1}{4} p_1^2 - p_2 = -2 c_4$. Thus
  $I_8 = -c_4(TX_\circ)/24$ (line 2491 and equation `\label{eq:QM2}`) corresponds to the standard
  positive prefactor $+\frac{1}{2 \cdot 4!}(\frac{1}{4} p_1^2 - p_2)$, whereas the leading minus
  sign printed on line 2479 yields $+c_4(TX_\circ)/24$.
- **Counterexample**: `Papers.arxiv_2502_20444.anomalyPolynomial8LiteralSign_counterexample` in
  [`VanishingFlux.lean`](Papers/arxiv_2502_20444/VanishingFlux.lean) evaluates the literal formula on stabilized Calabi–Yau
  fourfold Chern roots `anomalyCounterexampleRoots = ![1, -1, 2, -2]` (`c_1 = 0`, `c_4 = 4`),
  obtaining $+\frac{1}{6} \ne -\frac{1}{6} = -c_4/24$.
- **Formalized statement**: `Papers.arxiv_2502_20444.anomalyPolynomial8` (`+\frac{1}{48}(\frac{1}{4}p_1^2 - p_2)`),
  `Papers.arxiv_2502_20444.anomalyPolynomial8_sumElim_zero_left`, and
  `Papers.arxiv_2502_20444.anomalyPolynomial8_sumElim_zero_left_top` in
  [`VanishingFlux.lean`](Papers/arxiv_2502_20444/VanishingFlux.lean) prove $I_8(\mathbb{R}^3 \times X_\circ) = -c_4(TX_\circ)/24$
  for any complex bundle with vanishing first Chern class.

## Source & Attribution

- **Title**: *Constant maps in equivariant topological strings and geometric modeling of fluxes*
- **Author(s)**: Luca Cassia, Kiril Hristov
- **Copyright**: Copyright © 2025 Luca Cassia, Kiril Hristov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.20444 (`arXiv:2502.20444v4`); DOI: https://doi.org/10.1088/1751-8121/ae22ac; arXiv hep-th (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2502.20444v4` (`main.tex`).
- **Mathematical representation and scope boundaries**:
  - Every mathematical definition, lemma, proposition, residue localization formula, power-series
    identity, constant-map expression, mesonic twist/constraint reduction, toric example, off-shell
    extremization identity, prepotential/OSV black-hole free-energy formula, anomaly-polynomial
    Chern/Pontryagin reduction, and projective/product fibration formula across Sections 2–7 and
    Appendices A–B is formalized inside `namespace Papers.arxiv_2502_20444`.
  - Characteristic classes (`chernClass`, `firstChernClass`, `topChernClass`,
    `HasTrivialFirstChern`, `pontryaginClass`) are stated on the shared upstream carriers in
    `PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial`, alongside `Mathlib`
    matrices, Fréchet derivatives, Lebesgue integrals, complex Cauchy circle integrals, infinite
    series (`HasSum`), Lagrange interpolation, and Bernoulli numbers.
  - Toric Kähler quotients $X = \mathbb{C}^n // \mathrm{U}(1)^r$ are modeled via their charge
    matrices $Q \in \mathbb{R}^{r \times n}$, chamber-dependent Jeffrey–Kirwan pole cones, and
    iterated residue localization operators as formulated in Section 2.2 of the paper, together
    with the explicit polar/Gaussian Lebesgue integral bridge on $\mathbb{C}^n$ (Section 3.1) and
    the complex Cauchy contour-integral bridge for rank-1 quotients (Section 2.2).
  - Narrative physics motivation and outlook sections that do not contain standalone mathematical
    definitions or theorems — specifically the schematic non-perturbative Laplace-transform
    holographic conjectures of Section 1.1 (`(1.6)`, `(1.7)`, `(1.9)`, `(1.10)`), the
    11-dimensional Lorentzian supergravity metric/three-form ansatz review in Sections 6.1–6.2
    (`(6.1)`–`(6.8)`, `(6.23)`–`(6.24)`), and the outlook commentary on refined topological strings
    and higher-degree brane systems in Section 8 (`(8.1)`–`(8.7)`) — are not formalized as
    mathematical theorems.
  - Four minor typographical/notational discrepancies in compiled equations of `arXiv:2502.20444v4`
    are documented in `## Formalization Notes` with compiling counterexamples and sharp repaired
    statements.

## Section-to-Module Mapping

| Source section (`arXiv:2502.20444v4`) | Module | Formalized content |
|:--- |:--- |:--- |
| Section 2 | [`Defs.lean`](Papers/arxiv_2502_20444/Defs.lean) | Classical volume and constant maps; equivariant Chern roots, Jeffrey–Kirwan poles and residue operator, $\mathrm{vol}_X(t, \epsilon)$, and $\mathbb{V}_X(\lambda, \epsilon)$ (Definition 2.1); Fréchet partial derivatives, divisor operators $\mathcal{D}_i$, equivariant intersection numbers (Definition 2.2), and constant maps $N_{0,0}$, $N_{1,0}$, $N_{1,0}^{\mathrm{alt}}$, $N_{\mathfrak{g} \ge 2, 0}$; Calabi–Yau charge condition, fan cokernel, mesonic twist, mesonic volume, universal parametrization, and mesonic constraint |
| Sections 2.1–2.2 | [`EquivariantVolume.lean`](Papers/arxiv_2502_20444/EquivariantVolume.lean) | Classical derivative extraction; JK residue linearity, rank-0 and rank-1 pole classification, and rank-1 Cauchy `circleIntegral` representation; Lemma 2.1 (`exp_dot_equivariantVolume_eq_genFun`); equivalence of the two formulas in Definition 2.2; permutation symmetry and convergent `HasSum` power-series expansions of $\mathbb{V}_X$ and $\mathrm{vol}_X$; genus-zero constant-map JK residue identity |
| Sections 2.2, 2.3 & 6.1 | [`ConstantMaps.lean`](Papers/arxiv_2502_20444/ConstantMaps.lean) | Lemma 2.2 (finite/infinitesimal shift invariance and unique reduced generating function) and Lemma 2.3 (fan-cokernel differential identities); genus-one and higher-genus JK Chern-class residue formulas, threefold bridge between $N_{1,0}^{\mathrm{alt}}$ and $N_{1,0}$, and Kähler independence of the orbifold Euler characteristic; mesonic collapse of constant maps, rational characterization of the mesonic constraint, and the Footnote 6 reduced section; Section 6.1 Sasakian volume, Sasakian divisor volume, master volume, and geometric R-charge identities |
| Section 3 | [`BasicExamples.lean`](Papers/arxiv_2502_20444/BasicExamples.lean) | Polar/Gaussian Lebesgue integral on $\mathbb{C}^n$ and match with JK localization, constant maps on $\mathbb{C}^n$, finite quotients $\mathbb{C}^n/\Gamma$ and cyclic $\mathbb{Z}_k$ fixed-point analysis; spindle $\mathbb{WP}^1_{a,b}$ volume, Taylor asymptotics, reduced generating function, constant maps, and mesonic volume; weighted projective space $\mathbb{WP}^k_{a_1,\dots,a_{k+1}}$ and projective space $\mathbb{P}^k$ volumes, leading and first-order non-equivariant asymptotics, reduced generating function, and constant maps in all genera |
| Sections 4.1–4.3 | [`CalabiYauCones.lean`](Papers/arxiv_2502_20444/CalabiYauCones.lean) | Local $\mathbb{P}^{n-1}$ ($K_{\mathbb{P}^{n-1}}$) in positive and negative chambers, chamber independence, Lagrange blow-down to $\frac{1}{n}\mathbb{V}_{\mathbb{C}^n}$, mesonic constraint $\epsilon_{n+1} = 0$, and constant-map comparisons (including the boundary exceptions $(n=2,\mathfrak{g}=1)$ and $(n=3,\mathfrak{g}\ge 2)$ for all $\mathfrak{g} \ge 2$); resolved conifold mesonic constraint $\epsilon_1 \epsilon_2 = \epsilon_3 \epsilon_4$ and $(\mu, \nu)$ generating function; cone over $M^{1,1,1}$ |
| Sections 4.4–4.6 | [`ToricResolutions.lean`](Papers/arxiv_2502_20444/ToricResolutions.lean) | Rank-2 Calabi–Yau resolutions: $A_2$ resolution of $\mathbb{C}^2/\mathbb{Z}_3$ and blow-down to $\frac{1}{3}\mathbb{V}_{\mathbb{C}^2}$; local $\mathbb{P}^1 \times \mathbb{P}^1$ ($K_{F_0}$) four-pole JK volume, mesonic collapse, and $(\mu, \nu)$ formula; cone over $Q^{1,1,1}$ four-pole JK volume, mesonic factorization, and 4-column fan basis of $\ker Q$ |
| Section 5.2 | [`SpindleFibrations.lean`](Papers/arxiv_2502_20444/SpindleFibrations.lean) | Block-triangular spindle-fibration charge matrix $Q_Y$, Calabi–Yau flux condition $\sum_i n_i = a + b$, north/south shifted parameters, JK pole decomposition, and two-branch factorization of $\mathrm{vol}_Y$ and $\mathbb{V}_Y$ |
| Section 5.1 | [`CdSpindleFibration.lean`](Papers/arxiv_2502_20444/CdSpindleFibration.lean) | $\mathbb{C}^d$ fibrations over $\mathbb{WP}^1_{a,b}$: explicit rational volume, factorization via $\mathbb{C}^d$, unshifted and shifted $\mathbb{V}_Y$, constant maps in all genera, total-space mesonic twist and rational mesonic constraint, and the $\mathbb{C}^2/\mathbb{Z}_2$ lens-cone specialization |
| Sections 5.2 & 6.2 | [`MesonicFiber.lean`](Papers/arxiv_2502_20444/MesonicFiber.lean) | Reduced fibration charges $p_\alpha = \sum_i v_\alpha^i n_i$, commutation of effective equivariant parameters with spindle shifts, reduced $(\mu_\pm, \nu^\pm)$ mesonic-fiber generating function, fiber-mesonic constant maps in genera $0$ and $1$ (with Calabi–Yau simplification), and Section 6.2 wrapped-brane $\mathcal{I}$-extremization derivative identities with a concrete Calabi–Yau fourfold witness |
| Section 5.2 | [`MesonicChargeConstraint.lean`](Papers/arxiv_2502_20444/MesonicChargeConstraint.lean) | Fiber mesonic charge constraint $n_i = \sum_k n_k \partial_{\epsilon_k}\partial_{\lambda^i}\log\mathbb{V}_X|_{\lambda=\lambda_{\mathrm{mes.}}}$, fan-cokernel contraction identity, resolved-conifold reduction $\epsilon_1 n_2 + \epsilon_2 n_1 = \epsilon_3 n_4 + \epsilon_4 n_3$, and counterexample to the literal $\log\mathbb{V}_Y$ expression |
| Section 7 & Appendix A | [`VanishingFlux.lean`](Papers/arxiv_2502_20444/VanishingFlux.lean) | Vanishing-flux 4d $\mathcal{N}=2$ two- and four-derivative prepotentials and $\mathbb{C} \times \mathrm{CY}_3$ constant maps; OSV black-hole free-energy fibration reformulation, match with original OSV at genera $0$ and $1$, and concrete genus-2 inequivalence; 8-form anomaly polynomial $I_8 = -c_4(TX_\circ)/24$ under $c_1(TX_\circ) = 0$, exact M2-brane charge shift, and two-derivative and exact wrapped-brane charges and flux balance |
| Appendix B | [`ProjectiveFibrations.lean`](Papers/arxiv_2502_20444/ProjectiveFibrations.lean) | Hirzebruch surfaces $F_k$ (volume, non-equivariant limit $t^1 t^2 + \frac{k}{2}(t^2)^2$, unshifted and shifted $\mathbb{V}_{F_k}$), spindle Hirzebruch surfaces $F_k^{(a,b)}$, general $\mathbb{P}^m$ fibrations over $\mathbb{WP}^1_{a,b}$, and $\mathbb{C} \times \mathbb{P}^1$ fibrations over $\mathbb{P}^1$ (volume factorization, partial specialization, full compact limit, and $\lambda$-parametrizations) |
