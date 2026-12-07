# Piecewise Continuous Biharmonic Problem in Domains with Corner Points (`arXiv:2504.17351v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of S. V. Gryshchuk and S. A. Plaksa, *"A hypercomplex method for solving
piecewise continuous biharmonic problem in domains with corner points"* (`arXiv:2504.17351v1`),
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *A hypercomplex method for solving piecewise continuous biharmonic problem in domains
  with corner points*
- **Author(s)**: S. V. Gryshchuk, S. A. Plaksa
- **Copyright**: Copyright © 2025 S. V. Gryshchuk, S. A. Plaksa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.17351 (`arXiv:2504.17351v1`); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

This formalization covers all sections, lemmas (Lemmas 1–11), Theorem 1, its biharmonic BVP
reduction corollary, Remark 1 (disproved as stated and replaced by a verified non-smooth corner
domain witness), and Remark 2 (compactness and Fredholm index zero of the excised integral
system) of `arXiv:2504.17351v1`, all proved under standard Lean axioms:

* **Sections 1–2 (Biharmonic BVP and monogenic `(1-3)`-problem)**: equivalence between the
  piecewise continuous biharmonic boundary value problem `IsBiharmonicBVP` and the monogenic
  `(1-3)`-problem `IsOneThreeProblem` in the Sobrero biharmonic algebra
  `Complex.BiharmonicAlgebra`, together with the biharmonic Cauchy-type integral
  `biharmonicCauchyIntegral` (`BiharmonicProblem.lean`).
* **Section 3.1 (Lemmas 1–3)**: Cauchy principal values on the unit circle, boundary limit
  (Lemma 1: `tendsto_circleIntegral_boundary_limit`,
  `tendsto_circleIntegral_boundary_limit_piecewise`), boundary continuity and modulus of
  continuity on excised contours (Lemma 2: `exists_bound_diff_circleIntegral_sdiff_cornerNbhd`,
  `continuousOn_circleIntegral_sdiff_cornerSet`, plus piecewise versions), and near-corner growth
  estimates (Lemma 3: `exists_bound_circleIntegral_near_corner_general`,
  `exists_bound_circleIntegral_near_corner`).
* **Section 3.2 (Lemmas 4–9)**: upper and lower bounds for the conformal difference quotient
  `conformalQuot` on excised sets and across the closed disk (Lemmas 4–7:
  `exists_bound_conformalQuot_excised`, `exists_lower_bound_conformalQuot_excised`,
  `exists_upper_bound_conformalQuot`, `exists_upper_bound_conformalQuot_components`,
  `exists_lower_bound_conformalQuot`), corner-distance bounds (`exists_lower_bound_sub_corner`,
  `exists_upper_bound_sub_corner`), and sharp complex and boundary-component versions of
  Lemmas 8–9 (`exists_upper_bound_deriv_sub_conformalQuot`,
  `exists_upper_bound_circleDeriv_sub_conformalQuot_components`,
  `exists_upper_bound_diff_conformalQuot`,
  `exists_upper_bound_diff_conformalQuot_components_boundary`).
* **Section 4 (Lemmas 10–11 & Theorem 1)**: hypercomplex kernel decomposition into `kernelOmega1`
  and `kernelOmega2`, full Lemma 10 kernel bounds for `Ω₁`, boundary `Ω₂`, and the regular
  remainder `Ω₂,reg` (`lemma10_kernelOmega1_bounds`, `lemma10_kernelOmega2_and_reg_bounds`), all
  singular-integral conclusions for both `Ω₁` and `Ω₂` (`lemma10_singularIntegral_kernelOmega1`,
  `lemma10_singularIntegral_kernelOmega2`), Lemma 11 boundary limits
  (`lemma11_boundary_limits_comp1_comp3`), class `K{γ_j}` invariance, **Theorem 1**
  (`theorem1_biharmonicIntegral_reduction`), its BVP reduction corollary
  (`theorem1_biharmonicBVP_reduction`), and joint verification of all hypotheses and conclusions
  on the non-smooth re-entrant corner domain `sectorPowerMap '' ball 0 1`
  (`sectorPower_satisfies_theorem1`).
* **Remark 2 (Excised Fredholm system)**: compactness via Arzelà–Ascoli of the excised singular
  integral operators and Schwarz constant term on `C_b(Γ \ Γ_δ⟨X⟩; ℝ)`, establishing that the
  coupled excised integral system operator is Fredholm of index `0`
  (`remark2_excisedSystemOperator_isFredholm`).
* **Formalization notes**: four literal statements in `arXiv:2504.17351v1` (the interior
  real-component quotient bounds in Lemmas 8–9, the interior modulus bound for `Ω₂` in Lemma 10,
  and Remark 1's cardioid example `σ(Z) = (Z + 1)^2`) fail under the stated hypotheses; each is
  refuted by a machine-checked counterexample and paired with its sharp repair in
  [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`namespace Papers.arxiv_2504_17351`)

* `Papers/arxiv_2504_17351.lean`: root module re-exporting all 25 paper modules.
* `BiharmonicProblem.lean`: Sections 1–2 (`IsBiharmonicBVP`, `IsBoundaryCornerBound`,
  `IsOneThreeProblem`, bidirectional equivalence, `biharmonicCauchyIntegral`).
* `SchwarzKernel.lean`, `SchwarzCornerBounds.lean`: Schwarz and planar Poisson integrals on the
  unit circle, cancellation kernel `cauchyUnitCircleK`, and near-corner estimates.
* `SingularIntegrals.lean`, `SingularIntegralLimits.lean`, `SingularIntegralPiecewise.lean`,
  `SingularIntegralCorner.lean`: Cauchy principal values and Section 3.1 Lemmas 1–3.
* `ConformalQuotients.lean`, `ConformalQuotientModuli.lean`, `ConformalQuotientDiff.lean`:
  Section 3.2 Lemmas 4–9 and Lemma 8–9 counterexamples and repairs.
* `HypercomplexKernels.lean`, `KernelPointwise.lean`, `KernelBounds.lean`,
  `KernelOmega2BdryBounds.lean`, `KernelOmega2RegBounds.lean`, `KernelLemma10.lean`,
  `KernelSingularIntegrals.lean`: Section 4 kernel identities, Lemma 10 (`Ω₂`) counterexample and
  cancellation decomposition, and Lemma 10.
* `BoundarySystemLimits.lean`, `MainTheorem.lean`: Lemma 11, class `K{γ_j}` invariance,
  Theorem 1, BVP corollary, and joint instantiation on `sectorPowerMap '' ball 0 1`.
* `CornerDomainWitness.lean`: Remark 1 (`cardioidMap`) counterexample and genuine
  re-entrant corner domain witness (`sectorPowerMap`, `β₀ = 1/2`).
* `ExcisedDomains.lean`, `ExcisedNormBounds.lean`, `ExcisedOscillation.lean`,
  `ExcisedCompactness.lean`, `ExcisedFredholmOperator.lean`: Remark 2 excised singular integral
  operators, compactness, and Fredholm index zero.

### Reusable `PaperLib` Prerequisites

* `PaperLib.Analysis.Complex.BoundaryDerivative`: Walsh–Sewell–Tamrazov boundary derivative
  extension (`Complex.derivExt`, `Complex.chordQuotient`).
* `PaperLib.Analysis.Complex.BiharmonicAlgebra.Defs`: Sobrero biharmonic algebra
  `Complex.BiharmonicAlgebra` (algebraic, topological, and normed structure).
* `PaperLib.Analysis.Complex.BiharmonicAlgebra.Monogenic`: monogenic differentiation
  (`HasBiharmonicDerivAt`, `IsMonogenicOn`), Cauchy–Riemann system, Cauchy integrals, and
  primitives.
* `PaperLib.Analysis.Complex.BiharmonicAlgebra.Biharmonic`: planar biharmonic functions
  (`IsBiharmonicOn`), Laplacian, and Goursat–Sobrero representation.

## Formalization Notes

This section records four mathematical statements in S. V. Gryshchuk and S. A. Plaksa,
*"A hypercomplex method for solving piecewise continuous biharmonic problem in domains with corner
points"* (`arXiv:2504.17351v1`) that do not hold literally under the paper's standing
assumptions, together with machine-checked counterexamples under all stated hypotheses and the
sharp repairs used to prove Theorem 1 and Remark 2 cleanly under standard Lean axioms.

---

### 1. Lemma 8 (Component-Quotient Bound in Section 3.2)

#### Statement in `arXiv:2504.17351v1`

For $\sigma = \sigma_1 + i \sigma_2$ conformal on the unit disk $\mathcal{U}$ and continuous on
$\overline{\mathcal{U}}$ with boundary derivative $\sigma'$ satisfying Eq. (42) together with the
near-corner and excised-domain modulus-of-continuity assumptions of Lemma 8, the main inequality
of Lemma 8 asserts that for all $Z \in \overline{\mathcal{U}} \setminus \mathcal{X}$ and
$S \in \Gamma \setminus \mathcal{X}$,
$$
\sum_{k=1}^{2} \bigl|\sigma_k'(S) - d_k(S, Z)\bigr|
\le c \min\!\left\{\frac{\omega(|S - Z|)}{\omega(\tfrac{1}{2}\mathcal{R}(Z))}, 1\right\}
\left(\prod_{j=1}^m |S - X_j|^{\beta_j}
  + \prod_{j=1}^m \bigl(|S - X_j| + |Z - X_j|\bigr)^{\beta_j}\right),
$$
where $d_k(S, Z) = (\sigma_k(S) - \sigma_k(Z)) / (S - Z)$ for $k \in \{1, 2\}$.

#### Counterexample

The real and imaginary parts $\sigma_1 = \operatorname{Re}\sigma$ and
$\sigma_2 = \operatorname{Im}\sigma$ are real harmonic rather than holomorphic, so their complex
difference quotients $d_k(S, Z)$ have direction-dependent limits as $Z \to S$: along the unit
circle $\Gamma$, $d_k(S, T)$ approaches the contour derivative $\sigma_{k,\Gamma}'(S)$
(for instance $\frac{1}{2}(\sigma'(S) - \overline{\sigma'(S)}\, S^{-2})$ for $k = 1$), whereas
along the radial segment $Z = (1 - r) S$, $d_1(S, Z) \to \operatorname{Re}(S \sigma'(S)) / S$.

On the unit disk with $\sigma(Z) = Z$, $m = 1$, $X_0 = -1$, $\beta_0 = 0$, $r_0 = 1/8$, and
$\omega_1(\eta) = \omega_1^\ast(\eta) = \sqrt{\min(\eta, 1)}$, all hypotheses of Lemma 8 hold
(`Papers.arxiv_2504_17351.witness_id_satisfies_hypotheses` in
`Papers/arxiv_2504_17351/ConformalQuotientModuli.lean`). Yet the stated component inequality of
Lemma 8 fails under both interpretations of $\sigma_k'(S)$:

* For $\sigma_k'(S) = (\sigma'(S))_k$ (real/imaginary parts of $\sigma'(S)$), approaching $Z = 1$
  along the circle $S = e^{i\theta}$ gives $d_1(e^{i\theta}, 1) \to 0 \ne 1$.
* For $\sigma_k'(S) = \sigma_{k,\Gamma}'(S)$ (the contour derivative along $\Gamma$), approaching
  $S = 1$ radially via $Z = 1 - r$ gives $d_1(1, 1 - r) = 1 \ne 0 = \sigma_{1,\Gamma}'(1)$ and
  $d_2(1, 1 - r) = 0 \ne -i = \sigma_{2,\Gamma}'(1)$.

Both branches are refuted in
`Papers.arxiv_2504_17351.not_lemma8_literal_component_quotient`
(`Papers/arxiv_2504_17351/ConformalQuotientModuli.lean`).

#### Sharp Repair

* **Full closed-disk bound for the complex quotient $d(S, Z) = (\sigma(S) - \sigma(Z))/(S - Z)$**:
  for all $Z \in \overline{\mathcal{U}} \setminus \mathcal{X}$ and
  $S \in \Gamma \setminus \mathcal{X}$, $|\sigma'(S) - d(S, Z)|$ obeys the full right-hand side of
  Lemma 8 (`exists_upper_bound_deriv_sub_conformalQuot` in
  `ConformalQuotientModuli.lean`).
* **Boundary component bound**: when both points lie on the unit circle,
  $S, T \in \Gamma \setminus \mathcal{X}$, the component sum
  $|\sigma_{1,\Gamma}'(S) - d_1(S, T)| + |\sigma_{2,\Gamma}'(S) - d_2(S, T)|$ obeys the right-hand
  side of Lemma 8 (`exists_upper_bound_circleDeriv_sub_conformalQuot_components` in
  `ConformalQuotientModuli.lean`).

---

### 2. Lemma 9 (Two-Point Difference Bound, Eq. (65))

#### Statement in `arXiv:2504.17351v1`

In Lemma 9 (assuming the same standing hypotheses on $\sigma$ as in Lemma 8), Eq. (65) asserts
that for all $Z_0 \in \Gamma \setminus \mathcal{X}$, $Z \in \overline{\mathcal{U}} \setminus \mathcal{X}$,
and $S \in \Gamma \setminus \mathcal{X}$ with $|S - Z_0| \ge 2|Z - Z_0|$,
$$
\sum_{k=1}^{2} \bigl|d_k(S, Z) - d_k(S, Z_0)\bigr|
\le c\,\frac{|Z - Z_0|}{|S - Z_0|}
\min\!\left\{\frac{\omega(|S - Z_0|)}{\omega(\tfrac{1}{2}\mathcal{R}(Z_0))}, 1\right\}
\left(\prod_{j=1}^m (|S - X_j| + |Z_0 - X_j|)^{\beta_j}
  + \prod_{j=1}^m (|Z - X_j| + |Z_0 - X_j|)^{\beta_j}\right).
$$

#### Counterexample

Using the same unit-disk witness (`witness_id_satisfies_hypotheses`), take $Z_0 = 1$,
$S = e^{i\theta}$, and $Z = 1 - \sin(\theta/2)$ for small $\theta > 0$. Then
$|S - Z_0| = 2\sin(\theta/2) = 2|Z - Z_0|$, so $|Z - Z_0| / |S - Z_0| = 1/2$, while the
direction-dependent difference $|d_1(S, Z) - d_1(S, Z_0)| + |d_2(S, Z) - d_2(S, Z_0)|$ remains
bounded away from $0$ as $\theta \to 0^+$, whereas the modulus factor
$\omega(|S - Z_0|) / \omega(\tfrac{1}{2}\mathcal{R}(Z_0)) \to 0$. This is proved in
`Papers.arxiv_2504_17351.not_lemma9_literal_component_quotient`
(`Papers/arxiv_2504_17351/ConformalQuotientModuli.lean`).

#### Sharp Repair

* **Full closed-disk difference bound for complex $d(S, Z)$**:
  $|d(S, Z) - d(S, Z_0)|$ obeys the full right-hand side of Eq. (65) for all
  $Z_0 \in \Gamma \setminus \mathcal{X}$, $Z \in \overline{\mathcal{U}} \setminus \mathcal{X}$,
  and $S \in \Gamma \setminus \mathcal{X}$ with $|S - Z_0| \ge 2|Z - Z_0|$
  (`exists_upper_bound_diff_conformalQuot` in `ConformalQuotientDiff.lean`).
* **Boundary component difference bound**: when $Z = T \in \Gamma \setminus \mathcal{X}$,
  $|d_1(S, T) - d_1(S, Z_0)| + |d_2(S, T) - d_2(S, Z_0)|$ obeys the full right-hand side of
  Eq. (65) (`exists_upper_bound_diff_conformalQuot_components_boundary` in
  `ConformalQuotientDiff.lean`).

---

### 3. Lemma 10 (Interior Modulus Bound for $\Omega_2^{\varphi_l}$)

#### Statement in `arXiv:2504.17351v1`

Parts 1 and 2 of Lemma 10 state that both kernels $\Omega_1^{\varphi_l}$ and
$\Omega_2^{\varphi_l}$ ($l \in \{1, 3\}$) satisfy the hypotheses of Lemmas 1–3, including the
interior modulus estimate Eq. (14) (and its local form Eq. (22)):
$$
\bigl|\Omega_2^{\varphi_l}(S, Z)\bigr|
\le \frac{c}{\mathcal{R}(S)^\beta}
\min\!\left\{\frac{\omega(|S - Z|)}{\omega(\tfrac{1}{2}\mathcal{R}(Z))}, 1\right\}
\qquad \forall Z \in \mathcal{U},\; \forall S \in \Gamma \setminus \mathcal{X}.
$$

#### Counterexample

Because $\Omega_2^{\varphi_l}(S, Z)$ depends on the real-component quotient $d_2(S, Z)$, it
inherits the radial boundary discontinuity noted for Lemma 8 above. On the unit disk with
$\sigma = \mathrm{id}$, $m = 1$, $X_0 = -1$, $\beta_0 = 0$, $r_0 = 1/8$,
$\omega_1 = \omega_1^\ast = \sqrt{\min(\cdot, 1)}$, and $\varphi_1 \equiv 1$, direct evaluation
gives
$$
\Omega_2^{\varphi_1}(1, 1 - r) = \frac{i}{2} \qquad \forall r \in (0, 1)
$$
(`kernelOmega2_unitDisk_one_sub_eq` in `Papers/arxiv_2504_17351/HypercomplexKernels.lean`). Thus
$|\Omega_2^{\varphi_1}(1, 1 - r)| = 1/2$ does not vanish as $r \to 0^+$, contradicting
Eq. (14). This is proved in
`Papers.arxiv_2504_17351.not_lemma10_literal_omega2_interior`
(`Papers/arxiv_2504_17351/HypercomplexKernels.lean`).

#### Sharp Repair and Preservation of Downstream Results

* For $\Omega_1^{\varphi_l}$, all interior and boundary kernel estimates of Lemma 10 hold
  literally (`lemma10_kernelOmega1_bounds` in `KernelLemma10.lean`).
* For $\Omega_2^{\varphi_l}$ on the boundary $Z \in \Gamma \setminus \mathcal{X}$, the boundary
  modulus and boundary two-point difference bounds of Lemma 10 hold literally
  (`lemma10_kernelOmega2_and_reg_bounds` in `KernelLemma10.lean`).
* For $\Omega_2^{\varphi_l}$ in the interior $Z \in \mathcal{U}$, writing
  $\Omega_2^{\varphi_l}(S, Z) / (S - Z)$ as the sum of a unit-circle cancellation kernel term
  involving $K(S, Z) = \frac{1}{S - Z} - \frac{1}{S - 1/\overline{Z}}$ (whose circle integral
  tends to $0$ as $Z \to Z_0 \in \Gamma \setminus \mathcal{X}$ and obeys the required corner
  growth bound via Poisson kernel estimates in `SchwarzKernel.lean` and `SchwarzCornerBounds.lean`)
  plus a regular remainder $\Omega_{2,\mathrm{reg}}^{\varphi_l}(S, Z) / (S - Z)$
  (`kernelOmega2_div_sub_eq_cauchyUnitCircleK_add_reg` in `KernelSingularIntegrals.lean`), the
  remainder $\Omega_{2,\mathrm{reg}}^{\varphi_l}$ satisfies all interior and boundary bounds of
  Lemmas 1–3 (`lemma10_kernelOmega2_and_reg_bounds`). Consequently, every singular-integral
  conclusion of Lemma 10 (boundary limits along $\mathcal{U}$, boundary continuity on
  $\Gamma \setminus \mathcal{X}$, and near-corner growth estimates) holds for both
  $\Omega_1^{\varphi_l}$ and $\Omega_2^{\varphi_l}$ (`lemma10_singularIntegral_kernelOmega1`,
  `lemma10_singularIntegral_kernelOmega2` in `KernelSingularIntegrals.lean`), so Lemma 11,
  Theorem 1, and Remark 2 hold in full without weakening.

---

### 4. Remark 1 (Cardioid Conformal Map $\sigma(Z) = (Z + 1)^2$)

#### Statement in `arXiv:2504.17351v1`

Remark 1 asserts that the domain $D_z = \sigma(\mathcal{U})$ given by the cardioid conformal map
$\sigma(Z) = (Z + 1)^2$ satisfies the hypotheses of Theorem 1 (Conditions (a) and (b) of Lemma 10,
i.e. Eqs. (42) and (44)), illustrating an inward-pointing zero-angle cusp at $\sigma(-1) = 0$.

#### Counterexample

Although $\sigma(Z) = (Z + 1)^2$ is continuous and injective on $\overline{\mathcal{U}}$ and
holomorphic on $\mathcal{U}$ (`cardioidMap_conformal_props` in
`Papers/arxiv_2504_17351/CornerDomainWitness.lean`), its derivative $\sigma'(Z) = 2(Z + 1)$
vanishes at $Z = -1$, forcing $-1$ to lie in the corner set $\mathcal{X}$ with exponent
$\beta_j \le 1$. Evaluating the conformal difference quotient at symmetric conjugate points
$S = e^{i(\pi - \theta)}$ and $Z = \overline{S} = e^{-i(\pi - \theta)}$ near $-1$ yields
$$
\sigma(S) - \sigma(\overline{S}) = (S - \overline{S})(S + \overline{S} + 2), \qquad
|d(S, \overline{S})| = 2(1 - \cos\theta) = 4\sin^2(\theta/2) = |S + 1|^2.
$$
As $\theta \to 0^+$, $|d(S, \overline{S})| = |S + 1|^2$ decays strictly faster than
$c_2 (|S + 1| + |\overline{S} + 1|)^{\beta_j} = c_2 (2|S + 1|)^{\beta_j}$ for every
$\beta_j \le 1$ and $c_2 > 0$. Thus Condition (b) (Eq. (44)) fails for every choice of
corner tuple $X$, boundary derivative $\sigma'_\Gamma$, exponents $\beta$, and positive constants
$r_0 < \mathcal{R}_0/4$, $c_1, c_2$. This is proved in
`Papers.arxiv_2504_17351.not_remark1_cardioid_hypotheses`
(`Papers/arxiv_2504_17351/CornerDomainWitness.lean`).

#### Non-Smooth Corner Domain Witness

Theorem 1's hypotheses remain jointly non-vacuous on genuinely non-smooth corner domains:
`sectorPowerMap Z = (1 + Z) ^ (3 / 2)` (`CornerDomainWitness.lean`, `MainTheorem.lean`) maps the
unit disk conformally onto a bounded domain with a re-entrant $3\pi/2$-corner at $0 = \sigma(-1)$
($\beta_0 = 1/2$, $\alpha_0 = 1/3$) and satisfies every hypothesis and both directions of Theorem 1
(`sectorPower_satisfies_hypotheses`, `sectorPower_satisfies_theorem1`).
