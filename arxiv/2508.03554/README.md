# Formalization of *Uniqueness problem for Prandtl spirals* (`arXiv:2508.03554v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Tomasz Cieślak, Piotr Kokocki, and Przemysław Kosewski, *Uniqueness problem for Prandtl spirals* (`arXiv:2508.03554v1`), compiled from `Prandtl_conformal_508.tex`. All declarations live in `namespace Papers.arxiv_2508_03554` and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This section records mathematical discrepancies found in `Prandtl_conformal_508.tex` (`arXiv:2508.03554v1`, Tomasz Cieślak, Piotr Kokocki, and Przemysław Kosewski, *Uniqueness problem for Prandtl spirals*), together with formal counterexamples and sharp amended statements in `Papers/arxiv_2508_03554/`.

### 1. Self-similar velocity time-scaling exponent in Section 1 (eq. (1.2) vs. eqs. (1.6) and (1.7))

- **Location**: `Prandtl_conformal_508.tex`, Section 1, eq. (1.2) (line 133), compared with eqs. (1.6) and (1.7) (lines 148–155) and Section 6 (line 697).
- **Note**: Equation (1.2) writes the time-dependent velocity field as $v(z, t) = t^\mu w(z / t^\mu)$ (omitting the $-1$ in the time exponent relative to the Euler scaling $t^{\mu - 1} w(z / t^\mu)$), while eqs. (1.6) and (1.7) assert $\mathrm{curl}\,v(t) = \gamma(t)\,\delta_{\Sigma(t)}$ with density
  $$\gamma(t, Z(t, \theta)) = \frac{\partial_\theta \Gamma(t, \theta)}{|\partial_\theta Z(t, \theta)|} = \frac{2 a g t^{\mu - 1}}{\sqrt{1 + a^2}} e^{a\theta}.$$
  Because spatial rescaling $z \mapsto z / t^\mu$ introduces a factor $t^{-\mu}$ into the curl, the distributional curl of $t^\mu w(z / t^\mu)$ equals $t\,\gamma(t)\,\delta_{\Sigma(t)}$ (`selfSimilarVelocity_isWeakCurl_scaled`), which differs from $\gamma(t)\,\delta_{\Sigma(t)}$ by a factor of $t$ whenever $t \neq 1$.
- **Counterexample**: `selfSimilarVelocity_eq_omega_1_counterexample` (`SingleSpiralMain.lean`) evaluates $v(z, 2) = 2^\mu w(z / 2^\mu)$ on the genuine single-spiral solution $w = \mathrm{ckoSingleVelocity}\ 2\ g$ at $a = 2$, $t = 2$, constructing an explicit smooth compactly supported bump test function $\varphi \in \mathcal{D}(\mathbb{C}, \mathbb{R})$ on which the distributional pairing in (1.6) fails.
- **Formalization**: Using the Euler-consistent scaling `selfSimilarEulerVelocity μ w t z = t ^ (μ - 1) * w (z / t ^ μ)` satisfies weak divergence-freeness (`selfSimilar_isWeakDivergenceFreeOn`), exact distributional curl (1.6) with density (1.7) (`selfSimilarEulerVelocity_isWeakCurl`), and origin $O(|z|)$ decay (`selfSimilar_isBigO_origin`) for all $t > 0$.

### 2. Holomorphic vs. antiholomorphic perturbations in Remark 1.1

- **Location**: `Prandtl_conformal_508.tex`, Section 1, Remark 1.1 (lines 214–216; also informal discussion at line 164).
- **Note**: Remark 1.1 states that for any holomorphic function $f$ with $f(0) = 0$, the perturbed velocity field $w + f$ remains weakly divergence-free, fulfills (1.9) and (1.10), and has distributional curl $\gamma\,\delta_\Sigma$. With the paper's identification $w = w_1 + i w_2$ (for which $w^* = \Phi'$ is holomorphic away from $\Sigma$), a holomorphic function $f$ satisfies $\mathrm{div}\,f = 2\,\mathrm{Re}\,f'$ and $\mathrm{curl}\,f = 2\,\mathrm{Im}\,f'$, so non-constant holomorphic perturbations fail to be simultaneously divergence-free and irrotational.
- **Counterexamples**:
  - `singleSpiral_remark1_2_holomorphic_counterexamples` (`SingleSpiralMain.lean`) and `multiSpiral_perturbation_dichotomy` (`MultiSpiralMain.lean`) show on genuine single- and two-spiral solutions at $a = 2$ that:
    1. $f(z) = z$ (holomorphic with $f(0) = 0$) violates weak divergence-freeness of $w + f$;
    2. $f(z) = i z$ (holomorphic, weakly divergence-free, with $f(0) = 0$) violates $\mathrm{curl}(w + f) = \gamma\,\delta_\Sigma$ (and the multi-spiral curl equation).
- **Formalization**: Replacing "holomorphic" by **antiholomorphic** ($z \mapsto (F(z))^*$ entire holomorphic with $F(0) = 0$, e.g. $F(z) = \bar z$) preserves weak divergence-freeness, distributional spiral curl, one-sided limits, normal continuity, tangential jump(s), and $O(|z|)$ origin decay (`singleSpiral_remark1_2_repaired`, `antiholomorphic_add_preserves_single_spiral`, `antiholomorphic_add_preserves_multi_spiral`).

### 3. Missing velocity-matching hypothesis (1.14) and pole of $C_a$ in Proposition 4.1

- **Location**: `Prandtl_conformal_508.tex`, Section 4, Proposition 4.1 (lines 544–556; proof lines 557–609).
- **Discrepancy (a) — missing (1.14)**: Proposition 4.1 assumes only weak divergence-freeness, (1.8), $\mathrm{curl}\,w = \gamma\,\delta_\Sigma$, and the scalar parameter equation (4.1) on $(a, \mu, g)$, omitting the velocity-matching boundary condition (1.14) on $w$. In the proof (line 558), (4.1) is invoked to deduce (1.14) for $w$, but (4.1) implies velocity matching only for the specific CKO profile `ckoSingleVelocity a g`, not for arbitrary divergence-free fields sharing the same curl and origin decay.
  - **Counterexample**: `singleSpiral_prop4_1_missing_vel_match_counterexample` (`SingleSpiralMain.lean`) takes $a = 2$, $(a, \mu, g)$ solving (4.1) with $\sin(4\pi a^2 / (1 + a^2)) \neq 0$, and $w(z) = \mathrm{ckoSingleVelocity}\ 2\ g\ z + \bar z$, which satisfies every stated hypothesis of Proposition 4.1 yet disagrees with (4.2) on the strip and with (1.3) on the spiral complement.
- **Discrepancy (b) — division-by-zero pole in $C_a$ at $\sin(\frac{4\pi a^2}{1+a^2}) = 0$**: The formula (4.2) defines
  $$C_a := \frac{\cos\left(\frac{4 a^2 \pi}{1 + a^2}\right) - e^{-\frac{4 a \pi}{1 + a^2}}}{\sin\left(\frac{4 a^2 \pi}{1 + a^2}\right)},$$
  which has a pole whenever $\sin(\frac{4\pi a^2}{1+a^2}) = 0$ (for example $a = 1$, where $\frac{4\pi a^2}{1+a^2} = 2\pi$). At $a = 1$, $\mu = 0$, $g = \tanh \pi \neq 0$, the complex parameter relation (4.1) holds (since $\coth(\pi A) = \coth(-\pi(1 + i)) = -\coth\pi$, giving $a^2 + 1 - 2\mu + 2a\mu i = 2 = 2\tanh\pi \coth\pi = -2a^2 g\coth(\pi A)$), and `ckoSingleVelocity 1 (tanh π)` satisfies every PDE, decay, and velocity-matching hypothesis while being strictly nonzero on the strip, whereas (4.2) has $0/0$ indeterminacy ($\mu = 0$ and $\sin(2\pi) = 0$; under Lean's totalized division `singleStripVelC 1 0` vanishes identically).
  - **Counterexample**: `singleSpiral_prop4_1_a_one_counterexample` (`SingleSpiralMain.lean`).
- **Repairs**:
  1. Adding (1.14) (`IsSpiralVelocityMatching`) and $\sin(\frac{4\pi a^2}{1+a^2}) \neq 0$ recovers the exact $C_a$ strip velocity (4.2), strip potential (5.1), and Remark 4.3 formula for $h^1$ (`singleStripVel_eq_singleStripVelC`).
  2. For **all** $a > 0$ (including poles such as $a = 1$), restoring (1.14) identifies $\tilde w$ with the non-singular expression `singleStripVelNonSing a g` and $w$ with `ckoSingleVelocity a g` (`singleSpiral_eq_cko`, `singleSpiral_eq_cko_of_discCond`).

### 4. Missing velocity-matching hypothesis (6.2) in Proposition 7.1 and Theorem 8.1

- **Location**: `Prandtl_conformal_508.tex`, Section 7, Proposition 7.1 (lines 999–1001; proof line 1003) and Section 8, Theorem 8.1 (lines 1127–1142).
- **Note**: Both Proposition 7.1 and Theorem 8.1 omit the velocity-matching condition (6.2) on $w$, assuming only weak divergence-freeness, (6.6), (6.18), and the scalar discrete system (7.1) on $(a, \mu, \theta_m, g_m)$. As in Proposition 4.1, (7.1) guarantees velocity matching for CKO's explicit multi-spiral velocity field `ckoMultiVelocity a θ g`, not for arbitrary perturbations $w + F$ with $F$ entire antiholomorphic and $F(0) = 0$.
- **Counterexample**: `multiSpiral_missing_vel_match_counterexample` (`MultiSpiralMain.lean`) exhibits $a = 2$, $M = 2$, $\theta = (0, \pi)$, $g = (g_0, g_0)$, $\mu > 0$ solving (7.1) and $w(z) = \mathrm{ckoMultiVelocity}\ 2\ \theta\ g\ z + \bar z$, which satisfies every stated hypothesis of Proposition 7.1 and Theorem 8.1 while differing from `multiStripVel 2 θ g` on the slit strip and from `ckoMultiVelocity 2 θ g` on the spiral complement.
- **Formalization**: Restoring (6.2) (`IsSpiralVelocityMatching`) yields the exact strip-frame and spiral-frame identifications in `multiSpiral_eq_multiStripVel`, `multiSpiral_eq_cko`, and `multiSpiral_eq_cko_of_discCond` (`MultiSpiralMain.lean`).

### 5. Widder harmonic-strip growth threshold in Section 4, Remark 4.2

- **Location**: `Prandtl_conformal_508.tex`, Section 4, first unnumbered remark after Proposition 4.1 (Remark 4.2, lines 610–612).
- **Note**: Remark 4.2 calls the real-valued harmonic function $\tilde w_1$ "holomorphic", describes exponential growth as "decay", and asserts that Widder's uniqueness theorem for harmonic functions on the strip $\mathcal{S} = (-W, 0) \times i\mathbb{R}$ of width $W = \frac{2\pi a}{1 + a^2}$ holds in the class $O(e^{(a + 1/a)|y|})$ as $|y| \to \infty$, restricting uniqueness to $a \le 1$. On a vertical strip of width $W$, however, Widder's critical growth rate is $\frac{\pi}{W} = \frac{a + a^{-1}}{2}$ (half of the stated exponent), so uniqueness fails already at $O(e^{\frac{a + a^{-1}}{2}|y|})$ — and hence in $o(e^{(a + a^{-1})|y|})$ — for every $a > 0$, including $a \le 1$.
- **Counterexample**: `widder_remark4_2_counterexample` (`StripUniqueness.lean`) proves that for every $a > 0$, the function
  $$u(x + i y) := \sin\!\left(\frac{1 + a^2}{2a} x\right) \exp\!\left(\frac{1 + a^2}{2a} y\right)$$
  is harmonic on $\mathbb{C}$ (`InnerProductSpace.HarmonicOnNhd u Set.univ`), continuous up to the closed strip, vanishes identically on both vertical edges $x = 0$ and $x = -W$, satisfies $u(-W/2) = -1 \neq 0$ inside $\mathcal{S}$, and obeys $|u(z)| \le \exp\!\left(\frac{a + a^{-1}}{2}|z.\mathrm{im}|\right)$ and $|u(z)| / \exp((a + a^{-1})|z.\mathrm{im}|) \le \exp\!\left(-\frac{a + a^{-1}}{2}|z.\mathrm{im}|\right)$.
- **Formalization**: `pi_div_spiralStripWidth` and `widder_sharp_growth_exponent_lt_iff` (`StripUniqueness.lean`) establish $\frac{\pi}{W} = \frac{a + a^{-1}}{2}$ and show that the strip boundary growth exponent $2a$ is strictly below Widder's critical harmonic threshold $\frac{\pi}{W}$ if and only if $a < 1/\sqrt{3}$ (not $a \le 1$).

## Source & Attribution

- **Title**: *Uniqueness problem for Prandtl spirals*
- **Author(s)**: Tomasz Cieślak, Piotr Kokocki, Przemysław Kosewski
- **Copyright**: Copyright © 2025 Tomasz Cieślak, Piotr Kokocki, Przemysław Kosewski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.03554 (`arXiv:2508.03554v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Weak divergence-freeness uses `TauCeti.PDE.IsWeakDivergenceFreeOn` on `ℂ` with Lebesgue measure `volume`; distributional vortex-sheet curl pairs smooth compactly supported test functions `𝓓((⊤ : Opens ℂ), ℝ)` against one-dimensional Hausdorff measure `μH[1]` along the logarithmic spiral curves; origin decay uses `Asymptotics.IsBigO` on `𝓝[R] 0`; vertical strips use `Complex.HadamardThreeLines.verticalStrip` and `Complex.HadamardThreeLines.verticalClosedStrip` with `TauCeti.Analysis.Complex.VerticalStrip`; complex hyperbolic cotangent uses `Complex.coth` (`PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent`); harmonicity uses `InnerProductSpace.HarmonicOnNhd`; elliptic regularity away from the spirals uses Weyl's lemma (`TauCeti.HasWeakConjWirtingerDerivOn.differentiableOn`); and strip uniqueness uses Schwarz reflection and Painlevé line removability from `TauCeti`.
- **Formalization notes and repairs**: Five mathematical discrepancies in `arXiv:2508.03554v1` are documented in `## Formalization Notes`, each accompanied by a formal counterexample and a sharp amended theorem.

## Module & Result Map

| Module | Paper Sections & Results | Key Declarations |
| --- | --- | --- |
| `ConformalStrip.lean` | Sec. 1 (1.4), Sec. 2 Lem. 2.1, Cor. 2.2, Rem. 2.3, Sec. 6 geometry, Sec. 8 Lem. 8.1 | `singleWindingIndex`, `windingIndex`, `stripToSpiralMap`, `spiralToStripMap`, `stripToSpiralMap_bijOn`, `tendsto_stripToSpiralMap_zero_uniform`, `tendsto_spiralToStripMap_im_atBot`, `windingIndex_sub_single_add_one`, `windingIndex_sub_single_add_one_of_mem_multiSpiralComplement` |
| `SingleStripAlgebra.lean` | Sec. 1 (1.3), (1.5), (1.16), Sec. 4 (4.1), (4.2), Rem. 4.3, Sec. 5 (5.1)–(5.4) | `singlePressureDiscCond`, `singleImagPressureCond`, `singleStripVelNonSing`, `singleStripVelC`, `singleStripPotential`, `ckoSinglePotential`, `ckoSingleVelocity`, `singleStripVelNonSing_eq_singleStripVelC`, `singleStripVelC_reflection_eq_explicitAuxH`, `ckoSinglePotential_eq_pullback` |
| `MultiStripAlgebra.lean` | Sec. 7 (7.1)–(7.4), `(B₄)`, and strip coefficient formulas; Sec. 8 multi-spiral potential and velocity formulas | `multiMatrixA`, `multiMatrixB`, `multiPressureDiscCond`, `multiStripBranchVel`, `multiStripVel`, `multiCoeff_B4`, `ckoMultiPotential`, `ckoMultiVelocity`, `ckoMultiPotential_eq_pullback` |
| `SpiralWitnesses.lean` | Concrete intended-domain & pole parameter witnesses (`a = 1`, `a = 2`) | `singleSpiral_witness_a_one`, `singleSpiral_witness_a_two`, `multiSpiral_witness_a_two` |
| `StripUniqueness.lean` | Sec. 3 Prop. 3.1, Prop. 3.2, Cor. 3.3, Rem. 4.2, Sec. 6 Prop. 6.1 | `eqOn_zero_verticalStrip`, `stripReflectPlus`, `stripReflectMinus`, `im_pressure_eq_of_singleStrip_bvp`, `hasSum_im_stripAuxH`, `singleStrip_antiholomorphic_unique`, `singleStrip_antiholomorphic_eq_zero`, `widder_sharp_growth_exponent_lt_iff`, `widder_remark4_2_counterexample`, `multiStrip_antiholomorphic_unique` |
| `SpiralBoundaryBridge.lean` | Sec. 1 (1.9)–(1.14), Sec. 3.1 (3.8)–(3.16), Sec. 6 (6.2)–(6.16) | `spiralUnitTangent`, `spiralUnitNormal`, `HasSpiralOneSidedLimits`, `HasSpiralNormalContinuity`, `HasSpiralTangentialJump`, `IsSpiralVelocityMatching`, `stripTransformVel`, `hasSpiralOneSidedLimits_single_iff`, `hasSpiralOneSidedLimits_multi_iff` |
| `SpiralDistributional.lean` | Sec. 1 (1.15), (1.8), Sec. 3.1 (3.17), Sec. 6 (6.18), (6.17) | `IsWeakSingleSpiralCurl`, `IsWeakMultiSpiralCurl`, `setIntegral_spiralCurve_hausdorffMeasure`, `differentiableOn_conj_of_weakDivCurl_single`, `differentiableOn_conj_of_weakDivCurl_multi`, `uniform_decay_stripTransformVel_single`, `uniform_decay_stripTransformVel_multi` |
| `SpiralJumpExtraction.lean` | Sec. 1, 3.1, 6 distributional-to-boundary jump extraction | `hasSpiralNormalContinuity_of_weak_single`, `hasSpiralTangentialJump_of_weak_single`, `single_strip_boundary_eqs_of_weak`, `multi_strip_boundary_eqs_of_weak` |
| `SpiralExplicitPDE.lean` | Converse weak-PDE verification for CKO profiles & antiholomorphic perturbation invariance | `converse_single_spiral_pde`, `converse_multi_spiral_pde`, `antiholomorphic_add_preserves_single_spiral`, `antiholomorphic_add_preserves_multi_spiral` |
| `SingleSpiralMain.lean` | Sec. 1 Thm. 1.1, Rem. 1.1, self-similar scaling (1.1)–(1.6), Sec. 4 Prop. 4.1 & Rem. 4.3, Sec. 5 | `singleSpiral_uniqueness`, `singleSpiral_not_exists_of_not_im_cond`, `ckoSingleVelocity_solves_pde`, `singleSpiral_eq_cko`, `singleStripVel_eq_singleStripVelC`, `singleSpiral_remark1_2_repaired`, `selfSimilarEulerVelocity_isWeakCurl`, `singleSpiral_intended_domain_witness` |
| `MultiSpiralMain.lean` | Sec. 6 Thm. 6.1, Sec. 7 `(B₁)`–`(B₆)` & Prop. 7.1, Sec. 8 Thm. 8.1 | `multiCoeff_B1`, `multiCoeff_B2`, `multiCoeff_B3`, `multiCoeff_B5_B6`, `multiSpiral_uniqueness`, `ckoMultiVelocity_solves_pde`, `multiSpiral_eq_multiStripVel`, `multiSpiral_eq_cko`, `multiSpiral_intended_domain_witness` |

## Verification

Build and verify the full paper entry point:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2508_03554
```
