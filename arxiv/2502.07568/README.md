# $\Gamma$-Convergence of Energy Functionals in Fractional Orlicz Spaces Beyond the $\Delta_2$ Condition (`arXiv:2502.07568v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *$\Gamma-$convergence of energy functionals in fractional Orlicz spaces beyond the $\Delta_2$ condition*
- **Author(s)**: Ignacio Ceresa Dussel, Julián Fernández Bonder, Ariel Salort
- **Copyright**: Copyright © 2026 Ignacio Ceresa Dussel, Julián Fernández Bonder, Ariel Salort (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.07568 (`arXiv:2502.07568v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled LaTeX source `CFBS_arxiv.tex` (`arXiv:2502.07568v2`, Ignacio Ceresa Dussel, Julián Fernández Bonder, and Ariel Salort, *$\Gamma-$convergence of energy functionals in fractional Orlicz-Sobolev spaces beyond the $\Delta_2$ condition*) during formalization, together with formal counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and repaired statements in `namespace Papers.arxiv_2502_07568`. All Section 1–3 definitions, lemmas, and theorems (Lemma 2.1 through Theorem 3.7 and Remark 3.8) hold as stated in `arXiv:2502.07568v2` and are formalized directly without modification of their mathematical domains or hypotheses.

No further theorems appear downstream of Theorem 4.1 in `CFBS_arxiv.tex`; both valid Section 4 localization regimes (`|\nabla u(x)| < 1` and `|\nabla u(x)| > 1`) together with the linearized unit-gradient regime (`|\nabla u(x)| = 1`) are formalized under the repaired hypothesis `HasRapidDecayAtZero` in [`Peridynamic.lean`](Papers/arxiv_2502_07568/Peridynamic.lean) (`tendsto_peridynamicNormalizedDensity_of_norm_gradient_lt_one`, `tendsto_peridynamicNormalizedDensity_of_one_lt_norm_gradient`, and `tendsto_linearized_normalized_of_norm_eq_one`).

---

### 1. Equation (4.4) Does Not Imply $M_0(t) = 0$ on $[0, 1)$ (`CFBS_arxiv.tex:797`–800)

- **Compiled statement (`CFBS_arxiv.tex:797`, lines 797–800)**:
  > Moreover, under the hypothesis
  > $$\liminf_{t \to 0^+} \frac{A(2t)}{A(t)} = \infty, \qquad (4.4)$$
  > it is proved in [FBS24, Proposition 2.1] that $M_0(t) = 0$ for all $t \in [0, 1)$.
- **Note**: The condition $\liminf_{t \to 0^+} A(2t)/A(t) = \infty$ controls only the dyadic factor $2$, and does not force $\limsup_{\delta \to 0^+} A(t\delta)/A(\delta) = 0$ for $t \in (1/2, 1)$. Specifically, one can construct a convex $N$-function $A(t) = \int_0^{|t|} a(\tau)\,d\tau$ whose right-continuous, nondecreasing density $a$ (`CFBS_arxiv.tex:228`) is constant equal to $2^{-j^2}$ on each interval $[(5/8)^{j+1}, (5/8)^j)$ for $j \in \mathbb{N}$ (and equals $\tau$ for $\tau \ge 1$). For every $t \in ((5/8)^{j+1}, (5/8)^j)$, we have $2t > (5/8)^j$, so $A(2t)/A(t) \ge \tfrac{2}{5} \cdot 2^{2j-1} \to \infty$ as $t \to 0^+$. Yet along $\delta_j = (5/8)^j$, $\tfrac{7}{8}\delta_j \in [(5/8)^{j+1}, (5/8)^j)$ has $A(\tfrac{7}{8}\delta_j) \ge \tfrac{1}{4}\delta_j 2^{-j^2}$ while $A(\delta_j) \le \delta_j 2^{-j^2}$, so $M_0(7/8) \ge 1/4 > 0$.
- **Counterexample and formalization**:
  - **Disproof & witness**: `Papers.arxiv_2502_07568.not_forall_matuszewskaZero_eq_zero_of_liminf_two_eq_top` and `Papers.arxiv_2502_07568.exists_isNFunction_liminf_two_eq_top_and_matuszewskaZero_pos` ([`PeridynamicCounterexamples.lean`](Papers/arxiv_2502_07568/PeridynamicCounterexamples.lean)) construct this explicit $N$-function `A = youngOfRightDeriv a` satisfying `IsNFunction A`, all `CFBS_arxiv.tex:228` density conditions, and `Tendsto (fun t ↦ ENNReal.ofReal (A (2 * t)) / ENNReal.ofReal (A t)) (𝓝[>] 0) atTop`, yet `(1 / 4 : ℝ≥0∞) ≤ matuszewskaZero A (7 / 8)`.
  - **Amended statements**: `HasRapidDecayAtZero A` (`∀ t > 1, Tendsto (fun δ ↦ ENNReal.ofReal (A (t * δ)) / ENNReal.ofReal (A δ)) (𝓝[>] 0) (𝓝 ∞)`) characterizes `∀ t ∈ Ico 0 1, matuszewskaZero A t = 0` (`hasRapidDecayAtZero_iff_matuszewskaZero_eq_zero` in [`Peridynamic.lean`](Papers/arxiv_2502_07568/Peridynamic.lean)), under which `tendsto_peridynamicNormalizedDensity_of_norm_gradient_lt_one` and `tendsto_peridynamicNormalizedDensity_of_one_lt_norm_gradient` establish the $0$ and $+\infty$ localization limits on $\{|\nabla u(x)| < 1\}$ and $\{|\nabla u(x)| > 1\}$.

---

### 2. Unit-Gradient Case $|\nabla u(x)| = 1$ and Theorem 4.1 in Section 4 (`CFBS_arxiv.tex:810`, `819`–825)

- **Compiled statement (`CFBS_arxiv.tex:819`, lines 810 and 819–825)**:
  > If $|\nabla u(x)| = 1$ the limit is related to the measure of the unit ball.
  > **Theorem 4.1.** Let $A$ be a Young function satisfying (4.4) and $u \in C^2_c(\mathbb{R}^n)$. Then, for every $x \in \mathbb{R}^n$, we have
  > $$\lim_{\delta \to 0^+} \frac{1}{A(\delta^{1-s})} \int_{B(x, \delta)} A(|D^s u|) \frac{dy}{|x - y|^n} = K_n M_0(|\nabla u(x)|),$$
  > where $K_n$ is a constant related to the measure of the unit ball of $\mathbb{R}^n$.
- **Note**: In the rescaled ball integral (Equation (4.3), `CFBS_arxiv.tex:783`),
  $$\frac{1}{A(\delta^{1-s})} \int_{B(0, 1)} A\!\left(|\nabla u(x)|\,\delta^{1-s} \left|e \cdot \frac{w}{|w|^s}\right|\right) \frac{dw}{|w|^n},$$
  the directional factor $\theta(w) = |e \cdot w / |w|^s| = |e \cdot \hat{w}| \, |w|^{1-s}$ satisfies $0 \le \theta(w) < 1$ for every $w \in B(0, 1) \setminus \{0\}$. Thus, even when $|\nabla u(x)| = 1$ (where $M_0(1) = 1$), the integrand argument $|\nabla u(x)|\,\delta^{1-s}\theta(w) = \theta(w)\,\delta^{1-s}$ has strict contraction factor $\theta(w) < 1$ almost everywhere on $B(0, 1)$. Under rapid decay at zero (which holds for e.g. $A(t) = e^{-1/|t|}$ near $0$, also satisfying Equation (4.4)), the integrand converges to $0$ almost everywhere on $B(0, 1)$ and is dominated by $|w|^{1-s-n} \in L^1(B(0, 1))$ (since $A(\theta(w)\delta^{1-s}) \le |w|^{1-s} A(\delta^{1-s})$ by convexity of $A$), so the limit is $0$ rather than $K_n M_0(1) > 0$.
- **Counterexample and formalization**:
  - **Disproof & witness**: `Papers.arxiv_2502_07568.not_peridynamic_unit_gradient_tendsto_pos` and `Papers.arxiv_2502_07568.exists_peridynamic_unit_gradient_tendsto_zero` ([`PeridynamicCounterexamples.lean`](Papers/arxiv_2502_07568/PeridynamicCounterexamples.lean)) exhibit an explicit $N$-function `A` satisfying `HasRapidDecayAtZero A` (and hence Equation (4.4)) and an explicit smooth compactly supported function $u \in C^\infty_c(\mathbb{R})$ with $\|\nabla u(0)\| = 1$ and $M_0(\|\nabla u(0)\|) = 1$, for which the full nonlinear normalized peridynamic density converges to $0$ as $\delta \to 0^+$ for every $s \in (0, 1)$.
  - **Formalized statement**: `tendsto_linearized_normalized_of_norm_eq_one` ([`Peridynamic.lean`](Papers/arxiv_2502_07568/Peridynamic.lean)) proves that for every $N$-function `A` satisfying `HasRapidDecayAtZero A` and every unit vector `e` (`‖e‖ = 1`), the normalized linearized ball integral converges to $0$ as $\delta \to 0^+$.

## Overview

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, corollaries, and proofs of Ignacio Ceresa Dussel, Julián Fernández Bonder, and Ariel Salort (`arXiv:2502.07568v2`, compiled source `CFBS_arxiv.tex`) on any finite-dimensional real inner product space `E` equipped with an additive Haar measure `μ` and any real $N$-function `A : ℝ → ℝ` (`MeasureTheory.IsNFunction A`), **without assuming the $\Delta_2$ condition on `A` or its complementary $N$-function $\bar{A}$**.

Every declaration in `Papers/arxiv_2502_07568/` lives inside `namespace Papers.arxiv_2502_07568` and is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or megatheorem axioms.

## Module Map

| File | Role |
|:--- |:--- |
| [`Papers/arxiv_2502_07568.lean`](Papers/arxiv_2502_07568/) | Root module importing and re-exporting all formalization modules |
| [`Defs.lean`](Papers/arxiv_2502_07568/Defs.lean) | Right-derivative integral representation of $N$-functions, fractional difference quotients $D^s u$, nonlocal energy $\mathcal{J}_s$, spherical limit Young function $A_0$, local energy $\mathcal{J}$, and $C^2$ seminorm |
| [`OrliczSpaces.lean`](Papers/arxiv_2502_07568/OrliczSpaces.lean) | Heart of the Orlicz space $E^A(\Omega)$ (`MemOrliczHeart`), $\Delta_2$ equivalence, strict inclusion beyond $\Delta_2$, local integrability, radial characterization, and explicit $c_n A(t/4) \le A_0(t) \le n \omega_n A(t)$ bounds + convexity (Lemma 2.2) |
| [`Spaces.lean`](Papers/arxiv_2502_07568/Spaces.lean) | Orlicz-Sobolev spaces $W^1 L^A(\Omega)$, $W^1 E^A(\Omega)$, $W^1_0 L^A(\Omega)$, $W^1_0 E^A(\Omega)$, fractional Orlicz-Sobolev spaces $W^s L^A(\mathbb{R}^n)$, $W^s E^A(\mathbb{R}^n)$, $W^s_0 L^A(\Omega)$, $W^s_0 E^A(\Omega)$, and energy-finiteness membership lemmas |
| [`UniformConvergence.lean`](Papers/arxiv_2502_07568/UniformConvergence.lean) | Local and global uniform convergence $\mathcal{J}_s \to \mathcal{J}$ as $s \uparrow 1$ on $C^2$-bounded sets (Lemma 3.3) and ball-wise sequential convergence |
| [`Mollification.lean`](Papers/arxiv_2502_07568/Mollification.lean) | Mollifier $C^2$-Orlicz estimate (Lemma 2.1), energy monotonicity $\mathcal{J}_s(u_\varepsilon) \le \mathcal{J}_s(u)$ (Lemma 3.1), and $\mathcal{J}(u) \le \liminf_{\varepsilon \downarrow 0} \mathcal{J}(u_\varepsilon)$ |
| [`GammaBounds.lean`](Papers/arxiv_2502_07568/GammaBounds.lean) | Polar radial integral identities, $(1-\lambda)$-scaled truncation estimate (Lemma 3.2), and global modular-domain upper energy bound and $\limsup$ inequalities (Lemma 3.6) |
| [`GammaConvergence.lean`](Papers/arxiv_2502_07568/GammaConvergence.lean) | Remark 3.4, complete $\liminf$ + $W^1 L^A$ theorem (Theorem 3.5), v2 extended functionals $\bar{\mathcal{J}}_s, \bar{\mathcal{J}}$ on $W^s_0 L^A(\Omega) / W^1_0 L^A(\Omega)$, $\Gamma$-convergence via constant recovery sequences (Theorem 3.7), and modular-domain separation witness (Remark 3.8) |
| [`PeridynamicDefs.lean`](Papers/arxiv_2502_07568/PeridynamicDefs.lean) | Local $\Delta_2^0$ and $\Delta_2^\infty$ conditions, Matuszewska function $M_0$ at zero, rapid decay at zero, and peridynamic fractional $A$-energy density |
| [`Peridynamic.lean`](Papers/arxiv_2502_07568/Peridynamic.lean) | Matuszewska characterization and repaired Section 4 localization limits as $\delta \to 0^+$ for $|\nabla u(x)| < 1$, $|\nabla u(x)| > 1$, and the linearized $|\nabla u(x)| = 1$ regime |
| [`PeridynamicCounterexamples.lean`](Papers/arxiv_2502_07568/PeridynamicCounterexamples.lean) | Explicit constructive counterexamples and formal disproof theorems for the two Section 4 claims |

## Source-to-Lean Correspondence

| `CFBS_arxiv.tex` (`arXiv:2502.07568v2`) | Lean Declaration (`Papers.arxiv_2502_07568`) | Module |
|:--- |:--- |:--- |
| Sec. 1, Eq. (1.2) (lines 112–115) | `fracDiffQuot`, `fracEnergyDensity`, `fracEnergy` | `Defs.lean` |
| Sec. 1, Eq. (1.5) & $\mathcal{J}(u)$ (lines 126–131) | `limitYoungFuncVec`, `limitYoungFunc`, `isNFunction_limitYoungFunc`, `limitEnergyClassical`, `limitEnergy` | `Defs.lean` |
| Sec. 1, Eq. (1.8) (lines 182–195) | `barFracEnergy`, `barLimitEnergy` | `GammaConvergence.lean` |
| Sec. 2.1, Young integral & bounds (lines 224–276) | `youngOfRightDeriv`, `youngOfRightDeriv_bounds`, `isNFunction_youngOfRightDeriv`, `isNFunction_mul_le_of_le_one`, `isNFunction_le_mul_of_one_le` | `Defs.lean` |
| Sec. 2.1, $\Delta_2^0$ & $\Delta_2^\infty$ (lines 255–266) | `SatisfiesDelta2Zero`, `SatisfiesDelta2Infty` | `PeridynamicDefs.lean` |
| Sec. 2.2.1, $E^A(\Omega)$ & $\Delta_2$ (lines 285–316) | `MemOrliczHeart`, `orliczHeartSubmodule`, `memOrlicz_iff_memOrliczHeart_of_satisfiesDelta2`, `exists_memOrlicz_not_memOrliczHeart` | `OrliczSpaces.lean` |
| Sec. 2.2.2, $W^1 L^A, W^1 E^A, W^1_0 L^A, W^1_0 E^A$ (lines 321–347) | `MemOrliczSobolev`, `MemOrliczSobolevHeart`, `eOrliczSobolevNorm`, `MemOrliczSobolevZero`, `MemOrliczSobolevZeroHeart`, `memOrliczSobolev_iff_memOrliczSobolevHeart_of_satisfiesDelta2` | `Spaces.lean` |
| Sec. 2.2.3, $W^s L^A, W^s E^A, W^s_0 L^A, W^s_0 E^A$ (lines 350–382) | `fracMeasure`, `MemFracOrliczSobolev`, `MemFracOrliczSobolevHeart`, `eFracOrliczSobolevNorm`, `MemFracOrliczSobolevZero`, `MemFracOrliczSobolevZeroHeart`, `memFracOrliczSobolev_iff_memFracOrliczSobolevHeart_of_satisfiesDelta2`, `memFracOrliczSobolev_of_fracEnergy_lt_top` | `Spaces.lean` |
| Sec. 2.3, Lemma 2.1 (lines 405–422) | `ec2Norm_convolution_le`, `ec2Norm_mollify_le`, `ec2Norm_mollify_sub_le` | `Mollification.lean` |
| Sec. 2.4, Lemma 2.2 & finiteness (lines 431–443) | `isNFunction_limitYoungFunc`, `limitYoungFunc_convexOn_norm`, `limitYoungFuncVec_convexOn`, `limitYoungFunc_lowerConst_pos`, `log_two_mul_sphere_le_limitYoungFunc`, `limitYoungFunc_le_finrank_mul_ball`, `memOrliczSobolev_top_of_limitEnergy_lt_top`, `limitEnergy_lt_top_of_hasWeakFDerivOn_lintegral` | `Defs.lean`, `OrliczSpaces.lean`, `Spaces.lean` |
| Sec. 3, Lemma 3.1 (lines 450–473) | `fracEnergy_mollify_le` | `Mollification.lean` |
| Sec. 3, Lemma 3.2 (lines 482–513) | `fracEnergy_one_sub_mul_trunc_le` | `GammaBounds.lean` |
| Sec. 3, Lemma 3.3 (lines 516–589) | `fracEnergyDensity_toReal_sub_limitYoungFuncVec_le`, `setLIntegral_fracEnergyDensity_toReal_sub_le`, `tendsto_fracEnergy_limitEnergyClassical_of_ec2Norm_le` | `UniformConvergence.lean` |
| Sec. 3, Remark 3.4 (lines 592–597) | `tendsto_setLIntegral_fracEnergyDensity_seq`, `tendsto_fracEnergy_limitEnergyClassical_seq` | `UniformConvergence.lean`, `GammaConvergence.lean` |
| Sec. 3, Theorem 3.5 (lines 603–668) | `limitEnergy_le_liminf_limitEnergyClassical_mollify`, `limitEnergy_le_liminf_fracEnergy`, `memOrliczSobolev_top_of_liminf_fracEnergy_lt_top`, `limitEnergy_le_liminf_fracEnergy_and_memOrliczSobolev` | `Mollification.lean`, `GammaConvergence.lean` |
| Sec. 3, Lemma 3.6 (lines 672–706) | `fracEnergy_le_limitEnergyClassical_add`, `fracEnergy_le_limitEnergy_add`, `limsup_fracEnergy_le_limitEnergy`, `limsup_seq_fracEnergy_le_limitEnergy` | `GammaBounds.lean` |
| Sec. 3, Theorem 3.7 (lines 710–726) | `limitEnergy_le_liminf_barFracEnergy`, `barLimitEnergy_le_liminf_barFracEnergy`, `barLimitEnergy_le_liminf_barFracEnergy_of_global`, `limsup_barFracEnergy_le_barLimitEnergy`, `limsup_nhdsLT_barFracEnergy_le_barLimitEnergy` | `GammaConvergence.lean` |
| Sec. 3, Remark 3.8 (lines 728–732) | `exists_memOrliczSobolevZero_not_memOrliczSobolevZeroHeart` | `GammaConvergence.lean` |
| Sec. 4, Matuszewska function $M_0$ & Eq. (4.4) (lines 785–800) | `matuszewskaZero`, `HasRapidDecayAtZero`, `matuszewskaZero_lt_top_of_satisfiesDelta2Zero`, `matuszewskaZero_eq_top_of_not_satisfiesDelta2Zero`, `hasRapidDecayAtZero_iff_matuszewskaZero_eq_zero`, `exists_isNFunction_liminf_two_eq_top_and_matuszewskaZero_pos`, `not_forall_matuszewskaZero_eq_zero_of_liminf_two_eq_top` | `PeridynamicDefs.lean`, `Peridynamic.lean`, `PeridynamicCounterexamples.lean` |
| Sec. 4, Localization & Theorem 4.1 (lines 741–825) | `lintegral_ball_linearized_eq`, `tendsto_peridynamicNormalizedDensity_of_norm_gradient_lt_one`, `tendsto_peridynamicNormalizedDensity_of_one_lt_norm_gradient`, `tendsto_linearized_normalized_of_norm_eq_one`, `exists_peridynamic_unit_gradient_tendsto_zero`, `not_peridynamic_unit_gradient_tendsto_pos` | `Peridynamic.lean`, `PeridynamicCounterexamples.lean` |
