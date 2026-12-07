# On the Convergence of Boundary Points for Hyperbolic Inner Functions (`arXiv:2511.20502`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following minor formal discrepancies appear in the compiled LaTeX source (`main.tex`, `arXiv:2511.20502v2`). None affects the validity of Theorem A, whose proof only invokes these intermediate steps for sufficiently small $\delta > 0$ and distinct upper/lower constants. Each item is documented with a Lean counterexample in [`Errata.lean`](Papers/arxiv_2511_20502/Errata.lean) and the sharp amended statement proved in the main modules.

## Source & Attribution

- **Title**: *On the convergence of boundary points for hyperbolic inner functions*
- **Author(s)**: Anna Jové, Mateo Mencía
- **Copyright**: Copyright © 2025 Anna Jové, Mateo Mencía (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.20502 (`arXiv:2511.20502v2`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 development formalizes the complete mathematical content of Anna Jové and Mateo Mencía, *"On the convergence of boundary points for hyperbolic inner functions"* (`arXiv:2511.20502v2`, 2025), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Let $f : \mathbb{D} \to \mathbb{D}$ be a hyperbolic inner function with Denjoy–Wolff point $p \in \partial\mathbb{D}$ and angular multiplier $\alpha = f'(p) \in (0, 1)$, and let $f^* : \partial\mathbb{D} \to \partial\mathbb{D}$ denote its radial boundary extension defined almost everywhere with respect to normalized Lebesgue measure $\lambda$ on $\partial\mathbb{D}$. Denoting the open complex annulus centered at $p$ with inner radius $a$ and outer radius $b$ by
$$
A(p; a, b) := \{ z \in \mathbb{C} : a < |z - p| < b \},
$$
the main result (Theorem A) proves that for every $0 < \varepsilon < 1$ and $\lambda$-almost every $\zeta \in \partial\mathbb{D}$,
$$
(f^*)^n(\zeta) \in A\bigl(p;\, \alpha^{(1+\varepsilon)n},\, \alpha^{(1-\varepsilon)n}\bigr) \cap \partial\mathbb{D}
$$
for all sufficiently large $n \in \mathbb{N}$.

All cited external prerequisites—including the Borel–Cantelli shrinking-target non-hitting criterion of Benini–Evdoridou–Fagella–Rippon–Stallard (2024), the Möbius recentering chord-length identity, Julia's lemma, Wolff's horocycle lemma, and the geometric orbit decay bounds at a hyperbolic Denjoy–Wolff point—are proved directly in Lean 4 on canonical unit-disk, unit-circle, Hardy-space, inner-function, and upper-half-plane types without additional axioms.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2511_20502` across the six leaf modules below (import concrete leaf modules directly):

| Source Section (`arXiv:2511.20502v2`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1, Theorem A (`main.tex:95–98`) | [`BoundaryConvergence.lean`](Papers/arxiv_2511_20502/BoundaryConvergence.lean), [`DiskCapArcs.lean`](Papers/arxiv_2511_20502/DiskCapArcs.lean) | `openAnnulus`, `theoremA` |
| Section 2, Definition 2.1, Lemma 2.2, Lemma 2.3 | [`ShrinkingTargets.lean`](Papers/arxiv_2511_20502/ShrinkingTargets.lean) | `openCircleArc`, `closedCircleArc`, `IsCircleArc`, `arcLength`, `IsShrinkingTarget`, `HitsTarget`, `ae_not_hitsTarget_of_summable`, `moebiusAtOrigin`, `moebiusAtOriginInv`, `two_mul_sin_half_arcLength_preimage_moebiusAtOrigin` |
| Section 3, Definitions 3.1–3.3, Julia–Wolff (`main.tex:171`), Lemma 3.4 (Wolff's Lemma), Non-tangential & Summability Remarks (`main.tex:187, 189`) | [`HyperbolicDynamics.lean`](Papers/arxiv_2511_20502/HyperbolicDynamics.lean) | `stolzAngle`, `HasAngularLimit`, `HasAngularDerivAtPaper`, `IsDenjoyWolffPoint`, `IsHyperbolic`, `boundaryDeriv`, `hasAngularDerivAt_of_isDenjoyWolffPoint`, `isHyperbolic_iff_boundaryDeriv_lt_one`, `mapsTo_horocycleRegion_of_hasAngularDerivAt`, `mapsTo_horocycleRegion_of_isDenjoyWolffPoint`, `iterate_mem_stolzRegion_of_isHyperbolic`, `eventually_iterate_mem_stolzAngle`, `IsHyperbolic.summable_one_sub_norm_iterate`, `IsHyperbolic.summable_one_sub_norm_iterate_zero` |
| Section 4.1, Lemma 4.1 | [`HyperbolicDynamics.lean`](Papers/arxiv_2511_20502/HyperbolicDynamics.lean) | `iterate_zero_mem_stolzRegion_of_isHyperbolic`, `eventually_iterate_zero_mem_stolzAngle`, `norm_iterate_zero_sub_denjoyWolff_bounds` |
| Section 4.2, Lemmas 4.2–4.3 | [`DiskCapArcs.lean`](Papers/arxiv_2511_20502/DiskCapArcs.lean), [`TechnicalShrinking.lean`](Papers/arxiv_2511_20502/TechnicalShrinking.lean) | `unitCircleDiskCap`, `halfChordAngle`, `isShrinkingTarget_moebius_preimage_compl_ball`, `isShrinkingTarget_moebius_preimage_ball` |
| Sections 4.3–4.4, Almost-Sure Upper & Lower Bounds | [`BoundaryConvergence.lean`](Papers/arxiv_2511_20502/BoundaryConvergence.lean) | `ae_eventually_mem_ball_iterate_innerRadialMap`, `ae_eventually_notMem_ball_iterate_innerRadialMap` |
| Concrete Witnesses & Discrepancy Counterexamples | [`Errata.lean`](Papers/arxiv_2511_20502/Errata.lean) | `blaschkeExample`, `blaschkeFifth`, `theoremA_nonvacuous`, `theoremA_blaschkeExample`, `erratum1_cotasPlus_delta_range`, `erratum2_lemmahyp2_little_o_direction`, `erratum3_section44_constant_reuse`, `erratum4_wolff_horocycle_exponent`, `erratum5_stolzAngle_cos_two_alpha_empty` |

## 1. Range of $\delta$ in Lemma 4.1 (`main.tex:212–214`)

- **Source statement (`arXiv:2511.20502v2`, `main.tex:212–214`)**: Lemma 4.1 states that for a hyperbolic self-map $f : \mathbb{D} \to \mathbb{D}$ with Denjoy–Wolff point $p \in \partial\mathbb{D}$ and multiplier $\alpha = f'(p) \in (0, 1)$, for every $\delta > 0$ there exists a real constant $C \geq 1$ such that $(1/C)(\alpha - \delta)^n \leq |f^n(0) - p| \leq C\alpha^n$ for all sufficiently large $n$.
- **Note**: Whenever $\delta > \alpha$ (even for $\delta < 1$), $\alpha - \delta < 0$, so $(\alpha - \delta)^n$ alternates sign and—once $\delta > 2\alpha$—grows strictly faster in modulus than $|f^n(0) - p| \asymp \alpha^n$.
- **Counterexample (`Errata.lean`)**: For the hyperbolic Blaschke automorphism $f_2(z) = (2 + 3z)/(3 + 2z)$ (`blaschkeFifth`, Denjoy–Wolff point $p = 1$, multiplier $\alpha = f_2'(1) = 1/5$, orbit $f_2^n(0) = (5^n - 1)/(5^n + 1)$) and $\delta = 1/2 > 0$, `erratum1_cotasPlus_delta_range` proves that $(1/C)(1/5 - 1/2)^n \leq |f_2^n(0) - 1|$ fails infinitely often for every $C \geq 1$.
- **Formalized statement**: Restricting to $0 < \delta < \alpha$ (which ensures $0 < \alpha - \delta < \alpha$) makes the two-sided bound hold for all sufficiently large $n$; proved in `norm_iterate_zero_sub_denjoyWolff_bounds` ([`HyperbolicDynamics.lean`](Papers/arxiv_2511_20502/HyperbolicDynamics.lean)).

## 2. Asymptotic Direction in the Proof of Lemma 4.3 (`main.tex:309`)

- **Source statement (`arXiv:2511.20502v2`, `main.tex:309`)**: In the proof of Lemma 4.3, where the hypothesis is $r_n / |p - f^n(0)| \to 0$, line 309 states *"By assumption, $|\delta_n| = |\eta_n| = r_n$, $|\gamma_n| = o(r_n)$"* (where $\gamma_n = f^n(0) - p$), before correctly writing $|r_n| = |\delta_n| = o(|\gamma_n|)$ at line 325.
- **Note**: Under the hypothesis $r_n / |\gamma_n| \to 0$, one has $r_n = o(|\gamma_n|)$ rather than $|\gamma_n| = o(r_n)$.
- **Counterexample (`Errata.lean`)**: For $f(z) = (1 + 3z)/(3 + z)$ (`blaschkeExample`, $|1 - f^n(0)| = 2/(2^n + 1)$) and $r_n = (1/4)^n$, `erratum2_lemmahyp2_little_o_direction` proves $r_n / |1 - f^n(0)| \to 0$ while $|1 - f^n(0)| / r_n \not\to 0$.
- **Formalized statement**: Using $r_n = o(|\gamma_n|)$ directly yields Lemma 4.3; proved in `isShrinkingTarget_moebius_preimage_ball` ([`TechnicalShrinking.lean`](Papers/arxiv_2511_20502/TechnicalShrinking.lean)).

## 3. Constant Notation in Section 4.4 (`main.tex:438, 458`)

- **Source statement (`arXiv:2511.20502v2`, `main.tex:438, 458`)**: Line 438 introduces $C > 0$ as the lower-bound constant $|p - f^n(0)| \geq C \alpha^{(1 + \varepsilon/3)n}$, and line 458 uses the same letter $C$ in the numerator upper bound $(1 - |f^n(0)|^2)|e^{i\varphi_n} - e^{i\theta_n}| \leq 4 C \alpha^n \alpha^{(1+\varepsilon)n}$ (via $1 - |f^n(0)| \leq |f^n(0) - p| \leq C_2 \alpha^n$).
- **Note**: The lower-bound constant $C > 0$ can be taken arbitrarily small, whereas the upper-bound inequality $1 - |f^n(0)|^2 \leq 4 C_2 \alpha^n$ requires the separate upper-bound constant $C_2 \geq 1$.
- **Counterexample (`Errata.lean`)**: For `blaschkeExample` ($\alpha = 1/2$) and $\varepsilon = 1/2$, `erratum3_section44_constant_reuse` proves that $C = 1/10$ satisfies $|1 - f^n(0)| \geq C \alpha^{(1 + \varepsilon/3)n}$ for all $n \in \mathbb{N}$, whereas $1 - |f^n(0)|^2 \leq 4 C \alpha^n$ fails for all $n \geq 4$.
- **Formalized statement**: Separating the lower-bound constant $1 / C_1$ from the upper-bound constant $C_2$ yields the summable bound $|I_n| \leq 8 \pi C_2 C_1^2 \alpha^{(\varepsilon/3)n}$; proved in `ae_eventually_notMem_ball_iterate_innerRadialMap` ([`BoundaryConvergence.lean`](Papers/arxiv_2511_20502/BoundaryConvergence.lean)).

## 4. Horocycle Exponent in Lemma 3.4 (Wolff's Lemma, `main.tex:179–185`)

- **Source statement (`arXiv:2511.20502v2`, `main.tex:179–185`)**: Lemma 3.4 defines $H(p, \eta) = \{ z \in \mathbb{D} : |p - z|^2 < \eta (1 - |z|)^2 \}$ (with the square outside $(1 - |z|)$ rather than $1 - |z|^2$) and asserts $f(H(p, \eta)) \subseteq H(p, f'(p)\eta)$ for every holomorphic $f : \mathbb{D} \to \mathbb{D}$ with Denjoy–Wolff point $p \in \partial\mathbb{D}$ and every $\eta > 0$. (In the proof of Lemma 4.1 at `main.tex:219`, the paper uses the standard horocycle factor $1 - |f^n(0)|^2$.)
- **Note**: On the real radius $[0, 1) \subset \mathbb{D}$ at $p = 1$, $|1 - x|^2 / (1 - |x|)^2 = 1$ identically, so $H(1, \eta)$ fails to contract under a hyperbolic map whenever $1 < \eta < 1 / f'(1)$.
- **Counterexample (`Errata.lean`)**: For the hyperbolic inner Blaschke automorphism `blaschkeExample` ($f(z) = (1 + 3z)/(3 + z)$, Denjoy–Wolff point $p = 1$, multiplier $f'(1) = 1/2$) and $\eta = 3/2 > 0$, `erratum4_wolff_horocycle_exponent` proves that $z = 0$ satisfies $|1 - 0|^2 = 1 < \frac{3}{2}(1 - |0|)^2$, while $f(0) = 1/3$ fails $|1 - 1/3|^2 < \frac{1}{2} \cdot \frac{3}{2} (1 - |1/3|)^2$.
- **Formalized statement**: Replacing $(1 - |z|)^2$ by $1 - |z|^2$ gives the standard horocycle `Complex.horocycleRegion p η`, on which $f(H(p, \eta)) \subseteq H(p, f'(p)\eta)$ holds for all holomorphic $f : \mathbb{D} \to \mathbb{D}$ with Denjoy–Wolff point $p \in \partial\mathbb{D}$; proved in `mapsTo_horocycleRegion_of_isDenjoyWolffPoint` ([`HyperbolicDynamics.lean`](Papers/arxiv_2511_20502/HyperbolicDynamics.lean)).

## 5. Stolz Angle Radius Bound in Definition 3.1 (`main.tex:149–155`)

- **Source statement (`arXiv:2511.20502v2`, `main.tex:149–155`)**: Definition 3.1 defines a Stolz angle at $a \in \partial\mathbb{D}$ as $\Delta = \{ z \in \mathbb{D} : |\arg(1 - \overline{a}z)| < \alpha, |z - a| < p \}$ with $0 < \alpha < \frac{\pi}{2}$ and $\rho < \cos(2\alpha)$ (with $p$ written for $\rho$; similarly `main.tex:171` prints $p \in \mathbb{D}$ for $p \in \partial\mathbb{D}$).
- **Note**: For $\alpha \in [\pi/4, \pi/2)$, $\cos(2\alpha) \leq 0$, so every $\rho < \cos(2\alpha)$ is negative and yields an empty Stolz region $\Delta = \emptyset$, making the angular-limit quantifier in Definition 3.2 vacuous on sectors of half-opening $\alpha \in [\pi/4, \pi/2)$.
- **Counterexample (`Errata.lean`)**: `erratum5_stolzAngle_cos_two_alpha_empty` proves that $\alpha = \pi/3 \in (0, \pi/2)$ has $\cos(2\pi/3) < 0$ and `stolzAngle a (π / 3) ρ = ∅` for every $\rho < \cos(2\pi/3)$.
- **Formalized statement**: Using the standard Pommerenke radius bound $0 < \rho < 2\cos\alpha$ (positive on the full range $0 < \alpha < \pi/2$) yields non-empty Stolz sectors whose angular limit and angular derivative (valued in `OnePoint ℂ`, $\mathbb{C} \cup \{\infty\}$, matching Definition 3.2 at `main.tex:159–167`) agree in the finite case with `Complex.HasNontangentialLimit` and `Complex.HasAngularDerivAt`; proved in `hasAngularLimit_iff_hasNontangentialLimit` and `hasAngularDerivAtPaper_iff_hasAngularDerivAt` ([`HyperbolicDynamics.lean`](Papers/arxiv_2511_20502/HyperbolicDynamics.lean)).
