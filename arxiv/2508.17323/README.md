# Formalization of *Is the Frequency Principle always valid?* (`arXiv:2508.17323v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the spherical harmonic frequency analysis of shallow ReLU neural networks
on the unit sphere $\mathbb{S}^2 \subset \mathbb{R}^3$ from Qijia Zhai's preprint
*Is the Frequency Principle always valid?* (`arXiv:2508.17323v1`). All formal proofs rely solely on
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and all
project declarations enclosed inside `namespace Papers.arxiv_2508_17323`.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of
Qijia Zhai's *Is the Frequency Principle always valid?* (`arXiv:2508.17323v1`,
`sphereharmoic0331.tex`), together with the corresponding compiling
Lean 4 counterexamples and amended theorems in `Papers.arxiv_2508_17323` (all proved under
standard Lean axioms).

1. **Degree-$0$ zonal ReLU harmonic coefficient ($c_0 = \pi / 2$ vs. $\sqrt{\pi} / 2$)**
   - **Source location**: Section 3.1 (line 457) and Section 4.1 (line 1153).
   - **Printed statement**: $c_0 = \pi / 2$.
   - **Formalization note**: Direct evaluation of
     $c_0 = \sqrt{\frac{1}{4\pi}} \cdot 2\pi \int_0^1 t \, P_0(t) \, dt$ yields
     $c_0 = \frac{\sqrt{\pi}}{2} \neq \frac{\pi}{2}$.
   - **Lean verification**: `reluHarmonicCoeff_zero` and `reluHarmonicCoeff_zero_ne_pi_div_two` in
     [`SingleNeuron.lean`](Papers/arxiv_2508_17323/SingleNeuron.lean).

2. **Closed-form dyadic expression for $c_\ell$ ($\ell \ge 2$)**
   - **Source location**: Section 3.1 (lines 449–455) and Section 4.1 (line 1157).
   - **Printed statement**: For $\ell \ge 2$,
     $c_\ell = \frac{\sqrt{\pi}}{24} (1/2)^\ell \sqrt{2\ell + 1}\,(\ell^2 + 3\ell + 2)$.
   - **Formalization note**: This expression agrees with the true coefficient at $\ell = 2$
     ($c_2 = \sqrt{5\pi}/8$) but differs from $c_\ell$ for every $\ell \ge 3$. Because
     $t \mapsto \mathrm{ReLU}(t) = \max(0, t)$ on $t \in [-1, 1]$ (from substituting $t = \cos\tau$
     into $\mathrm{ReLU}(\cos\tau)$) has an odd part $\frac{1}{2} t$, which is orthogonal to all
     Legendre polynomials of degree $\ell \ge 2$,
     all higher odd coefficients vanish ($c_{2k+3} = 0$ for all $k \ge 0$), while positive even
     coefficients follow the alternating central-binomial law
     $c_{2m} = \sqrt{\pi(4m + 1)} \, (-1)^{m-1} \binom{2m - 2}{m - 1} / (2^{2m} m (m + 1))$. In
     particular, $c_3 = 0$ and $c_4 = -\sqrt{\pi}/16 < 0$.
   - **Lean verification**: `reluHarmonicCoeff_two_mul_add_three`, `reluHarmonicCoeff_two_mul`,
     `reluHarmonicCoeff_three`, `reluHarmonicCoeff_four` in [`SingleNeuron.lean`](Papers/arxiv_2508_17323/SingleNeuron.lean);
     `reluHarmonicCoeff_two_eq_claimed_formula`, `reluHarmonicCoeff_three_ne_claimed_formula`,
     `reluHarmonicCoeff_ne_claimed_formula_of_three_le` in
     [`SingleNeuronAsymptotics.lean`](Papers/arxiv_2508_17323/SingleNeuronAsymptotics.lean).

3. **Exponential vs. algebraic asymptotic decay of $c_\ell$, $D_\ell$, $C_\ell^j$, and $G_\ell^j$**
   - **Source location**: Section 3.1 (lines 459–463 and Figure 1, asymptotic plot of $|c_\ell|$),
     Section 3.3 (Remark 3, lines 816–823), Section 4.1–4.2 (lines 1162, 1216, 1254, 1264), and
     Section 4.4 (Lemma 4.1, lines 1636–1668, and Figure 18, asymptotic plots of $|C_\ell^j|$ and
     $|G_\ell^j|$).
   - **Printed statement**: $|c_\ell| = O(\ell^{5/2}/2^\ell)$, $|C_\ell^j| = O(\ell^{5/2}/2^\ell)$,
     and $|G_\ell^j| = O(\ell^{7/2}/2^\ell)$.
   - **Formalization note**: Because $c_{2m} = \Theta(m^{-2})$ from Stirling/central-binomial
     asymptotics and $c_{2k+3} = 0$, the single-neuron coefficients satisfy the sharp algebraic
     bound $|c_\ell| \le \sqrt{5\pi}/\ell^2$ ($c_\ell = O(\ell^{-2})$), incompatible with
     exponential decay $O(\ell^{5/2}/2^\ell)$. Correspondingly, fixed polar mode coefficients
     satisfy $D_\ell = O(\ell^{-2})$, trained direct coefficients satisfy
     $|C_\ell^j| = O(\ell^{-2})$ (sharp $\Theta(m^{-2})$ along even modes), and trained rotation
     coefficients (where $\nabla_{w_i} D_{j,0}^{(\ell)}$ contributes a factor $O(\ell)$) satisfy
     $|G_\ell^j| = O(\ell^{-1})$ (sharp $\Theta(m^{-1})$ along even modes).
   - **Lean verification**: `abs_reluHarmonicCoeff_le`, `isBigO_reluHarmonicCoeff`,
     `isTheta_abs_reluHarmonicCoeff_even`, `not_isBigO_reluHarmonicCoeff_exp` in
     [`SingleNeuronAsymptotics.lean`](Papers/arxiv_2508_17323/SingleNeuronAsymptotics.lean); `abs_fixedPolarModeCoeff_le`,
     `isBigO_fixedPolarModeCoeff`, `not_isBigO_fixedPolarModeCoeff_exp` in
     [`FixedWeightsFP.lean`](Papers/arxiv_2508_17323/FixedWeightsFP.lean); `norm_trainedDirectCoeff_le`,
     `isBigO_trainedDirectCoeff`, `norm_trainedDirectCoeffExact_le`, `isBigO_trainedDirectCoeffExact`,
     `norm_trainedRotationCoeff_le`, `isBigO_trainedRotationCoeff`,
     `norm_trainedRotationCoeffExact_le`, `isBigO_trainedRotationCoeffExact`,
     `trainedDirectCoeff_isTheta_even`, `trainedDirectCoeff_not_isBigO_exp`,
     `trainedDirectCoeffExact_not_isBigO_exp`, `trainedRotationCoeff_isTheta_even`,
     `trainedRotationCoeff_not_isBigO_exp`, `trainedRotationCoeffExact_isTheta_even`, and
     `trainedRotationCoeffExact_not_isBigO_exp` in
     [`TrainedWeightsEvolution.lean`](Papers/arxiv_2508_17323/TrainedWeightsEvolution.lean).

4. **Sign convention in the error-evolution equation (2.8) and $\partial L / \partial a_i$**
   - **Source location**: Section 2 (equation (2.8), lines 222–232) and Section 3.2
     (lines 531–556).
   - **Printed statement**: $\frac{\partial D}{\partial t} = +\frac{\partial u}{\partial \theta}
     \cdot \frac{\partial L}{\partial \theta}$ in equation (2.8) and
     $\frac{\partial L}{\partial a_i} = -\int_{\mathbb{S}^2} D \, \mathrm{ReLU}$ at lines 541–556.
   - **Formalization note**: Since $L = \frac{1}{2} \int_{\mathbb{S}^2} (u - h)^2$, differentiating
     gives $\frac{\partial L}{\partial a_i} = +\int_{\mathbb{S}^2} D \, \mathrm{ReLU}$, while
     gradient descent $d\theta / dt = -\nabla_\theta L$ supplies the minus sign in
     $\frac{\partial D}{\partial t} = -\frac{\partial u}{\partial \theta} \cdot \nabla_\theta L$.
     The two sign reversals cancel in the fixed-direction error update equation (3.3) (lines
     559–569), leaving the resulting error evolution PDE unchanged.
   - **Lean verification**: `hasDerivAt_sphereL2Loss_weight`, `hasDerivAt_polarL2Loss_weight`, and
     the concrete counterexample `deriv_sphereL2Loss_weight_northPole_zero_target_ne_neg` in
     [`LossGradients.lean`](Papers/arxiv_2508_17323/LossGradients.lean); consistent gradient-flow ODEs
     `hasDerivAt_sphereError_fixedDirection_gradientFlow` and
     `hasDerivAt_polarError_fixedDirection_gradientFlow` in
     [`GradientDynamics.lean`](Papers/arxiv_2508_17323/GradientDynamics.lean).

5. **Below-critical fixed-weight convergence and universal FP violation (Theorem 3.2)**
   - **Source location**: Section 3.3, Theorem 3.2 (lines 710–768).
   - **Printed statement**: When $\sum_{k=1}^m a_k < \frac{3}{2\pi} C(h)$, the proof asserts that
     $c_\ell > 0$ for all $\ell$, that $\partial D_\ell / \partial t > 0$ makes the network
     non-convergent, and that the Frequency Principle is violated for all $\ell$.
   - **Formalization note**: First, $c_3 = 0$ and $c_4 = -\sqrt{\pi}/16 < 0$. Second, under
     gradient flow with $m \ge 1$ polar-aligned neurons, $\sum_k a_k(t) \to \frac{3}{2\pi} C(h)$ and
     $D_\ell(t) \to 0$ exponentially at rate $2\pi m / 3$ even when initialized below the critical
     sum. Third, while FP violation holds at $(0, 1)$ (since $|c_0| < |c_1|$) and whenever
     $\ell_1 = 2k + 3 \ge 3$ (since $c_{2k+3} = 0$), universal FP violation across all $\ell_1 <
     \ell_2$ fails whenever $\sum_k a_k \neq \frac{3}{2\pi} C(h)$ (for instance at $(0, 2)$ and
     $(2, 4)$, because $|c_2| < |c_0|$ and $|c_4| < |c_2|$). Signed adherence in this regime holds
     precisely when $\ell_1 < \ell_2$ and both $\ell_1, \ell_2$ are positive multiples of $4$.
   - **Lean verification**: `polarAligned_weight_sum_exp_decay` in
     [`GradientDynamics.lean`](Papers/arxiv_2508_17323/GradientDynamics.lean); `not_forall_reluHarmonicCoeff_pos`,
     `reluHarmonicCoeff_four_lt_zero`, `fixedPolarModeCoeff_tendsto_zero_of_lt`,
     `violatesFP_fixedPolar_zero_one`, `violatesFP_fixedPolar_two_mul_add_three`,
     `not_violatesFP_fixedPolar_zero_two`, `not_violatesFP_fixedPolar_two_four`,
     `not_forall_violatesFP_fixedPolar_of_sum_lt`, `adheresFPSigned_fixedPolar_of_sum_lt_iff`,
     `not_adheresFPSigned_fixedPolar_of_sum_lt`, and joint witness `fixedPolar_gradientFlow_nonvacuity_cos`
     in [`FixedWeightsFP.lean`](Papers/arxiv_2508_17323/FixedWeightsFP.lean).

6. **Above-critical fixed-weight FP preservation (Theorem 3.3)**
   - **Source location**: Section 3.3, Theorem 3.3 (lines 770–815).
   - **Printed statement**: When $\sum_{k=1}^m a_k > \frac{3}{2\pi} C(h)$, the Frequency Principle
     holds for all $\ell$.
   - **Formalization note**: Because $|c_0| < |c_1|$, $c_3 = 0$, and $c_2 > 0$ while $c_4 < 0$,
     magnitude FP adherence fails unconditionally at $(0, 1)$ and $(3, 4)$, and signed FP adherence
     fails at $(2, 4)$ (where $-D_4 > 0$). Repaired sharp characterizations hold: magnitude
     adherence holds if and only if $\ell_1 < \ell_2$, $\ell_1 \in \{0, 1\}$ or $\ell_1$ is even,
     and $(\ell_1, \ell_2) \neq (0, 1)$; signed adherence holds if and only if $\ell_1 < \ell_2$,
     $\ell_1 \in \{0, 1\} \cup \{4r + 2\}$, $\ell_2 \in \{1\} \cup \{4r + 2\}$, and
     $(\ell_1, \ell_2) \neq (0, 1)$.
   - **Lean verification**: `not_adheresFPMagnitude_fixedPolar_zero_one`,
     `not_adheresFPMagnitude_fixedPolar_three_four`, `not_adheresFPSigned_fixedPolar_two_four`,
     `neg_fixedPolarModeCoeff_four_pos_of_gt`, `not_forall_adheresFPMagnitude_fixedPolar`,
     `not_forall_adheresFPSigned_fixedPolar`, `adheresFPMagnitude_fixedPolar_iff`,
     `adheresFPSigned_fixedPolar_iff`, and `fixedPolar_nonvacuity_cos` in
     [`FixedWeightsFP.lean`](Papers/arxiv_2508_17323/FixedWeightsFP.lean).

7. **Upper-hemisphere Mean Value formulas ($\sin(2\tau^*)$ factor and single-point vector MVT)**
   - **Source location**: Section 4.3 (lines 1383–1398) and Section 4.4 (equations (4.2)–(4.3) for
     $C_\ell^j$ and $G_\ell^j$, lines 1444–1474, 1579, 1693–1711).
   - **Printed statement**:
     - Scalar integral (line 1386): $\int_{\Omega_i} D(\tau', \phi') \cos\tau'\sin\tau'\, d\tau'\,
       d\phi' = \pi D(\tau_i^*, \phi_i^*) \sin(2\tau_i^*)$.
     - Vector integral (lines 1390–1398): $\int_{\Omega_i} D(\tau', \phi') y(\tau', \phi')\,
       d\tau'\,d\phi' = \pi D(\tau_i^\dagger, \phi_i^\dagger) \bar{y}_i$ with a single point
       $(\tau_i^\dagger, \phi_i^\dagger)$ and $\bar{y}_i = (\sin(2\tau_i^\dagger),
       2\sin^2\tau_i^\dagger \cos\phi_i^\dagger, 2\sin^2\tau_i^\dagger \sin\phi_i^\dagger)$.
   - **Formalization note**:
     - For the scalar active-hemisphere integral, $\int_0^{2\pi} \int_0^{\pi/2} \cos\tau\sin\tau\,
       d\tau\,d\phi = \pi$, so the true Mean Value Theorem gives $\pi D(\tau_i^*, \phi_i^*)$
       without the extra $\sin(2\tau_i^*)$ factor. The extra $\sin(2\tau_i^*)$ factor bounds the RHS
       by $\frac{3}{5}\pi < \frac{2}{3}\pi$ on the smooth zonal target
       $h(\omega) = -(1 - 2\omega_2^2 + 2\omega_2^4)$ (whose integral is $2\pi/3$).
     - For the vector-valued moment, different components attain mean-value points at different
       locations; when $w_0 = e_3$ and $D \equiv 1$, the true integral equals $\pi e_3$, whereas
       $(\pi \cdot 1) \bar{y}(\tau^\dagger, \phi^\dagger)$ cannot match $\pi e_3$ under any
       coordinate permutation (the first component would require $\sin^2(2\tau^\dagger) = 1$
       while the remaining components require $\sin^2\tau^\dagger = 0$, a contradiction).
     To preserve strict fidelity to both the paper's schematic expressions and the true dynamics,
     Section 4.4 is formalized in parallel for both the representative-point operators
     (`trainedDirectCoeff`, `trainedRotationCoeff`) and the exact surface-integral operators
     (`trainedDirectCoeffExact`, `trainedRotationCoeffExact`).
   - **Lean verification**: `exists_hemisphere_relu_mvt`, `exists_polar_hemisphere_mvt`,
     `not_exists_hemisphere_mvt_mul_sin_two`, `activeHemisphereMoment_northPole_const_neg_one`,
     `hemisphereAvgVec_ne_northPole`, and `not_exists_perm_hemisphereAvgVec_eq_activeHemisphereMoment`
     in [`HemisphereMVT.lean`](Papers/arxiv_2508_17323/HemisphereMVT.lean); `trainedDirectCoeffExact_eq_sphere_mvt` in
     [`TrainedWeightsEvolution.lean`](Papers/arxiv_2508_17323/TrainedWeightsEvolution.lean).

8. **Missing complex conjugation in Wigner $D$-element formula**
   - **Source location**: Section 4.4 (line 1499).
   - **Printed statement**: $D_{j, 0}^{(\ell)}(R_{w_i}) = \sqrt{\frac{4\pi}{2\ell + 1}}
     Y_\ell^j(\tau, \phi)$.
   - **Formalization note**: By the spherical harmonic addition theorem and Rodrigues alignment
     $R_w e_3 = w$, the global mixing identity $Y_\ell^0(R_w^{-1} x) = \sum_{j=-\ell}^\ell
     D_{j,0}^{(\ell)}(R_w) Y_\ell^j(x)$ requires complex conjugation:
     $D_{j,0}^{(\ell)}(w) = \sqrt{\frac{4\pi}{2\ell + 1}}\,\overline{Y_\ell^j(w / \|w\|)}$.
     Without conjugation, at $\ell = 1$ and $w_i = x = (0, 1, 0)$ ($\tau = \phi = \pi/2$), the sum
     evaluates to $-\sqrt{3/(4\pi)}$ rather than $+\sqrt{3/(4\pi)}$.
   - **Lean verification**: `zonalHarmonic_rodrigues_eq_sum_wignerZonal`,
     `unconjugated_wigner_sum_colatSpherePoint_pi_div_two_ne`, and
     `not_forall_unconjugated_wigner_sum_eq_zonalHarmonic` in
     [`VariableDirection.lean`](Papers/arxiv_2508_17323/VariableDirection.lean).

9. **Polar-coordinate derivative formulas and factor of $2\pi$ in equation (4.5)**
   - **Source location**: Section 4.4 (lines 1515, 1518–1524, 1538, 1579).
   - **Printed statements and notes**:
     - Line 1515 gives $+\frac{\sin\tau}{\|w_i\|^2 \sqrt{1 - \cos^2\tau / \|w_i\|^2}}$ for
       $\partial \tau / \partial z_i$; differentiating $\tau = \arccos(z_i / \|w_i\|)$ along $e_3$
       at $w = (1, 0, 0)$ gives $-1$ rather than $+1$ (`polarAngle_third_coord_erratum` in
       [`WignerGradientSpecial.lean`](Papers/arxiv_2508_17323/WignerGradientSpecial.lean)).
     - Lines 1518–1524 write $\partial \phi / \partial w_i = (-\sin\phi/\sin\tau,
       \cos\phi/\sin\tau, 0)^\top$ without the factor $1 / \|w_i\|$; scaling $w \mapsto 2w$ halves
       $\nabla_w \arctan(y/x)$ (`azimuthAngle_scaling_erratum` in
       [`WignerGradientSpecial.lean`](Papers/arxiv_2508_17323/WignerGradientSpecial.lean)).
     - Line 1538 inserts an extra minus sign in $\partial Y_\ell^j / \partial \tau$ (missing in
       lines 1553 and 1581); at $(\ell, j) = (1, 0)$, $(\tau, \phi) = (\pi/2, 0)$ the true
       derivative is $-\sqrt{3/(4\pi)}$ rather than $+\sqrt{3/(4\pi)}$
       (`polarHarmonic_one_zero_deriv_erratum` in
       [`TrainedWeightsEvolution.lean`](Papers/arxiv_2508_17323/TrainedWeightsEvolution.lean)).
     - Line 1579 (equation (4.5)) introduces a spurious prefactor $2\pi$ compared with the
       $G_\ell^j$ definition in equation (4.3) at line 1468 (`Gelljexact_extra_two_pi_erratum`,
       `trainedRotationCoeff_ne_Gelljexact_extra_two_pi` in
       [`WignerGradientSpecial.lean`](Papers/arxiv_2508_17323/WignerGradientSpecial.lean)).
   - The Lean formalization avoids all coordinate-singularity artifacts in equation (4.5) by
     using the intrinsic Euclidean Fréchet derivative of the conjugated regular solid-harmonic
     ratio `wignerZonal` in [`WignerGradient.lean`](Papers/arxiv_2508_17323/WignerGradient.lean) and
     [`TrainedWeightsEvolution.lean`](Papers/arxiv_2508_17323/TrainedWeightsEvolution.lean).

10. **Unqualified large-$\ell$ Frequency Principle statement (Remark 5)**
    - **Source location**: Section 4.4 (lines 1747–1762).
    - **Printed statement**: Under bounded non-oscillating errors and decay of $|C_\ell^j|, |G_\ell^j|$,
      the Frequency Principle holds for sufficiently large $\ell$.
    - **Formalization note**: Because $c_{2k+3} = 0$ for all $k \ge 0$, both $C_{2k+3}^j$ and
      $G_{2k+3}^j$ vanish identically for all weights and error distributions, so comparing an odd
      degree $\ell_1 = 2k + 3$ against any higher active even mode $\ell_2$ yields `ViolatesFP` at
      arbitrarily large degrees. Conversely, for any fixed active low mode $\ell_1$ with
      $C_{\ell_1}^j + G_{\ell_1}^j \neq 0$ and nonzero directions $w_i \neq 0$, `AdheresFPMagnitude`
      holds for all sufficiently large high frequencies $\ell_2 \ge L$ (including time-uniform
      thresholds over bounded trajectories).
    - **Lean verification**: `trainedDirectCoeff_two_mul_add_three`,
      `trainedRotationCoeff_two_mul_add_three`, `trainedDirectCoeffExact_two_mul_add_three`,
      `trainedRotationCoeffExact_two_mul_add_three`,
      `not_eventually_forall_adheresFPMagnitude_trainedCoeff`,
      `not_eventually_forall_adheresFPMagnitude_trainedCoeffExact`,
      `exists_threshold_adheresFPMagnitude_trainedCoeff`,
      `exists_threshold_adheresFPMagnitude_trainedCoeffExact`,
      `exists_threshold_adheresFPMagnitude_trainedCoeff_uniform`, and
      `exists_threshold_adheresFPMagnitude_trainedCoeffExact_uniform` in
      [`TrainedWeightsFP.lean`](Papers/arxiv_2508_17323/TrainedWeightsFP.lean).

## Source & Attribution

- **Title**: *Is the Frequency Principle always valid?*
- **Author(s)**: Qijia Zhai
- **Copyright**: Copyright © 2025 Qijia Zhai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.17323 (`arXiv:2508.17323v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Every mathematical definition, geometric construction, intermediate step,
  lemma, theorem, corollary, and analytical remark in **Sections 2, 3.1–3.3, and 4.1–4.4** of
  `arXiv:2508.17323v1` (`sphereharmoic0331.tex`).
- **Non-theorem empirical scope**: **Sections 3.4 and 4.5** (lines 842–1095 and 1865–2105, and
  associated training/error plots in `fqsphere/`) present empirical SGD experiments (100-neuron
  networks trained on 100 sampled points on $\mathbb{S}^2$ for $u = 0$ and
  $u(\tau, \phi) = \sin\tau\cos(3\phi) + \sin(3\tau)\cos(5\phi)$) rather than mathematical
  theorems, and are outside the formal theorem scope. The three asymptotic plots
  (`fqsphere/behavierofci.png`, `fqsphere/behaviousofC.png`, `fqsphere/behavousofG.png`) depict the
  unmodified exponential decay formulas discussed in `## Formalization Notes`.
- **Discrepancy notes & repairs**: Several compiled formulas and unqualified claims in
  `arXiv:2508.17323v1` (such as $c_0 = \pi / 2$, $O(\ell^{5/2}/2^\ell)$ vs. the true sharp
  $O(\ell^{-2})$ decay, universal FP preservation/violation across all degree pairs $\ell_1 < \ell_2$
  for Theorems 3.2–3.3 and Remark 5, the missing conjugation in $D_{j,0}^{(\ell)}$, polar gradient
  factors, and the single-point hemisphere MVT formulas) require corrections. Every discrepancy is
  paired with a compiling Lean counterexample on genuine domain objects and a proved adjusted formulation;
  see `## Formalization Notes`.

## Module Map

| Module | Paper correspondence | Key contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2508_17323`](Papers/arxiv_2508_17323/) | Full analytical paper | Top-level umbrella re-exporting all 15 concrete leaves |
| [`Defs`](Papers/arxiv_2508_17323/Defs.lean) | Section 2 (lines 126–379) | Polar–sphere bridges, `shallowReluSphere`, `shallowReluPolar`, `normalizeDirection`, `sphereL2Loss`/`polarL2Loss`, `polarHarmonic`, `sphereHarmonicCoeff`, `AdheresFPSigned`, `AdheresFPMagnitude`, `ViolatesFP` |
| [`ModalOperators`](Papers/arxiv_2508_17323/ModalOperators.lean) | Sections 3.1–3.3 & 4.1–4.4 | `reluHarmonicCoeff`, `hemisphereTargetMoment` $C(h)$, `fixedPolarModeCoeff` $D_\ell$, Rodrigues matrix `rodriguesMatrix`, conjugated `wignerZonal` $D_{j,0}^{(\ell)}$, `hemisphereAvgVec`, `trainedDirectCoeff`/`trainedRotationCoeff`, and exact integral forms `trainedDirectCoeffExact`/`trainedRotationCoeffExact` |
| [`SingleNeuron`](Papers/arxiv_2508_17323/SingleNeuron.lean) | Sections 3.1 & 4.1 (lines 392–495, 1136–1163) | Axisymmetry selection ($j = 0$), Legendre half-moment reduction, odd vanishing $c_{2k+3} = 0$, alternating even central-binomial formula, exact values $c_0 = \sqrt{\pi}/2$ ($\neq \pi/2$), $c_1, c_2, c_3, c_4$ |
| [`SingleNeuronAsymptotics`](Papers/arxiv_2508_17323/SingleNeuronAsymptotics.lean) | Sections 3.1 & 4.1 (lines 449–468, 1149–1163) | Exact sign/zero characterizations (`reluHarmonicCoeff_pos_iff`, `reluHarmonicCoeff_eq_zero_iff`), strict even-mode decay, refutation of the dyadic closed form for $\ell \ge 3$, sharp $\Theta(m^{-2})$ asymptotics (`isBigO_reluHarmonicCoeff`, `isTheta_abs_reluHarmonicCoeff_even`), and refutation of $O(\ell^{5/2}/2^\ell)$ |
| [`VariableDirection`](Papers/arxiv_2508_17323/VariableDirection.lean) | Section 4.1 & 4.4 (lines 1106–1199, 1499) | Proof that `rodriguesMatrix w ∈ SO(3)`, `rodriguesIsometry`, addition-theorem Wigner mixing, $\ell^2$-unitarity $\sum_j \|D_{j,0}^{(\ell)}(w)\|^2 = 1$, and counterexample to the unconjugated Wigner formula at line 1499 |
| [`GlobalExpansion`](Papers/arxiv_2508_17323/GlobalExpansion.lean) | Sections 4.1–4.2 (lines 1201–1276) | 3D Funk–Hecke eigenvalue bridge, global single-neuron and network harmonic expansions (equation (4.1)), and $L^2(\mathbb{S}^2)$ series convergence as truncation degree $N \to \infty$ |
| [`LossGradients`](Papers/arxiv_2508_17323/LossGradients.lean) | Sections 2, 3.2, 4.3 (lines 184–232, 497–557, 1304–1372) | Exact outer-weight derivatives (`hasDerivAt_sphereL2Loss_weight`, `hasDerivAt_polarL2Loss_weight`), ReLU sphere moments, gradient sign analysis (equation (2.8)), and inner-direction Fréchet derivative via `activeHemisphereMoment` |
| [`GradientDynamics`](Papers/arxiv_2508_17323/GradientDynamics.lean) | Sections 3.2–3.3 & 4.3 (lines 524–666, 721, 1277–1372) | Fixed-direction error ODE (equation (3.3)), polar-aligned exponential convergence $\sum a_k(t) \to \frac{3}{2\pi} C(h)$, `sphereTangentProj`, and Euclidean/Riemannian gradient-flow error ODEs |
| [`HemisphereMVT`](Papers/arxiv_2508_17323/HemisphereMVT.lean) | Section 4.3 (lines 1375–1418) | Weighted upper-hemisphere Mean Value Theorems (`exists_hemisphere_relu_mvt`, `exists_polar_hemisphere_mvt`) and counterexamples to the unadjusted $\sin(2\tau^*)$ scalar factor and single-point vector MVT |
| [`FixedWeightsFP`](Papers/arxiv_2508_17323/FixedWeightsFP.lean) | Section 3.3 (lines 624–831) | Polar-aligned modal ODE, Theorem 3.1 zero-feedback FP failure, Remark 2 active-hemisphere vanishing, counterexamples and sharp `iff` characterizations for Theorems 3.2 and 3.3, $O(\ell^{-2})$ decay vs. exponential claim (Remark 3), and joint non-vacuity on $h(\tau, \phi) = \cos\tau$ |
| [`WignerGradient`](Papers/arxiv_2508_17323/WignerGradient.lean) | Section 4.4 (lines 1477–1598) | Smoothness, radial annihilation, tangential invariance, degree-$(-1)$ homogeneity, exact addition-theorem gradient norm identity $\sum_j \|\nabla_w D_{j,0}^{(\ell)}(w)(v)\|^2 = \frac{\ell(\ell+1)}{2\|w\|^2}\|P_{T_{\hat{w}}\mathbb{S}^2} v\|^2$, and $O(\ell)$ operator norm bound |
| [`WignerGradientSpecial`](Papers/arxiv_2508_17323/WignerGradientSpecial.lean) | Section 4.4 (lines 1477–1598) | Closed-form gradients at $\ell = 0, 1, 2$, north-pole $\Theta(\ell)$ sharpness, and counterexamples to polar-angle sign (line 1515), missing $1/\|w_i\|$ scaling (lines 1518–1524), and the extra $2\pi$ factor in equation (4.5) (line 1579) |
| [`TrainedWeightsEvolution`](Papers/arxiv_2508_17323/TrainedWeightsEvolution.lean) | Section 4.4 (lines 1536–1668) | Riemannian and Euclidean modal evolution (equation (4.6)), line 1538 $\partial Y_\ell^j/\partial\tau$ sign counterexample, repaired sharp bounds ($O(\ell^{-2})$ and $O(\ell^{-1})$, with even $\Theta(m^{-2})$ and $\Theta(m^{-1})$ witnesses) refuting Lemma 4.1's $O(\ell^{5/2}/2^\ell)$ and $O(\ell^{7/2}/2^\ell)$ claims |
| [`TrainedWeightsFP`](Papers/arxiv_2508_17323/TrainedWeightsFP.lean) | Section 4.4 (lines 1671–1762) | Corollary 4.2 zero-feedback FP failure and continuous non-constant Remark 4 witness (`loss = π/3`), plus Remark 5 large-$\ell_2$ threshold adherence (pointwise and uniform trajectories) paired with odd-degree $\ell_1 = 2k+3$ counterexamples |
| [`TrainedWeightsRotationWitnesses`](Papers/arxiv_2508_17323/TrainedWeightsRotationWitnesses.lean) | Section 4.4 (lines 1794–1803) | General rotation-dominance and exact-cancellation FP violation criteria (Remark 6) and concrete Pythagorean unit-vector witnesses ($w_0 = (3/5, 0, 4/5)$) demonstrating both exact mode-1 cancellation ($a_0 = 2$) and strict nonzero rotation amplification $\|C_1^0 + G_1^0\| < \|C_2^0 + G_2^0\|$ |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2508_17323'
lake exe axioms --module 'Papers.arxiv_2508_17323'
```
