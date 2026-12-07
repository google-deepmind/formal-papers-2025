# Formalization of `arXiv:2506.06263v2` in Lean 4

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor typographical domain swaps in the statement of Theorem 4.1 in `Dynamicsofrootsets.tex` (`arXiv:2506.06263v2`), together with compiling counterexamples on canonical carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2506_06263/ErrataCounterexamples.lean) and the amended formulations proved in [`RegularityAndPDE.lean`](Papers/arxiv_2506_06263/RegularityAndPDE.lean).

### 1. Domain and Codomain Swap in the Bijection Case of Theorem 4.1 (lines 468–469)

- **Source statement (`Dynamicsofrootsets.tex`, lines 468–469)**:
  > In the case where the distribution function of $\nu_0$ is a continuous and strictly increasing bijection from $[0,1]$ to $[0,A]$ for some $A > 0$, the distribution function of $(1-t)\nu_t$ is a continuous and strictly increasing bijection from $[0,1-t]$ to $[0,A(1-t)]$. In this case, these distributions functions $\Psi_0$ and $\Psi_t$ have $q_{\nu_0}$ and $q_{(1-t) \nu_t}$ as reverse bijections, respectively from $[0,1]$ to $[0,A]$ and from $[0,1-t]$ to $[0, A(1-t)]$.

- **Note**: For a probability measure $\nu_0$ supported on $[0, A]$, its cumulative distribution function $\Psi_0(x) = \nu_0([0, x])$ maps the spatial support $[0, A]$ onto the probability range $[0, 1]$, while its inverse quantile function $q_{\nu_0}$ maps $[0, 1]$ onto $[0, A]$ (and similarly $\Psi_t : [0, A(1-t)] \to [0, 1-t]$ with inverse $q_{(1-t)\nu_t} : [0, 1-t] \to [0, A(1-t)]$). In the paper's own proof (lines 1038–1040 and 1058–1060), the domains and codomains are written in this correct order. Whenever $A \neq 1$, no probability distribution function $\Psi_0$ can map $[0, 1]$ bijectively onto $[0, A]$ because $\lim_{x \to \infty} \Psi_0(x) = 1 \neq A$.

- **Formal Counterexample & Repair**:
  - For $\nu_0 = \mathrm{Unif}([0, 2])$ ($A = 2 > 0$, constructed as `erratumUnifTwo` in [`ErrataCounterexamples.lean`](Papers/arxiv_2506_06263/ErrataCounterexamples.lean)), $\Psi_0(1) = 1/2$, and `erratum1_literal_bijection_false` and `erratum1_literal_bijection_time_t_false` formally disprove the literal $[0, 1] \to [0, A]$ and $[0, 1 - t] \to [0, A(1 - t)]$ bijection claims while `bijOn_erratumUnifTwo_cdf` verifies the bijection $[0, 2] \to [0, 1]$.
  - `limitingRadialLaw_bijection_and_inverse_ratio` in [`RegularityAndPDE.lean`](Papers/arxiv_2506_06263/RegularityAndPDE.lean) proves the amended statement for $\Psi_0 : [0, A] \to [0, 1]$ and $\Psi_t : [0, A(1 - t)] \to [0, 1 - t]$.

### 2. Regularity Domain of the Initial Radial Density in Theorem 4.1 (line 491)

- **Source statement (`Dynamicsofrootsets.tex`, lines 490–491)**:
  > Moreover, if one makes the extra assumption that the density of $\nu_0$ is continuously differentiable on $(0,1)$, then the density $\psi$ is a continuously differentiable function in two variables on the set $\{(t,x) \in [0,1) \times \mathbb{R}, x \in (0, A(1-t)) \}$...

- **Note**: Here $(0, 1)$ is a typographical slip for $(0, A)$ (the interior of the support $[0, A]$ of $\nu_0$ introduced at line 473); in the proof at lines 1118–1119, the paper explicitly assumes that $\psi_0$ is continuously differentiable on $(0, A)$. When $A > 1$, continuous differentiability of $\psi_0$ on $(0, 1)$ alone does not prevent a corner at $x \in [1, A)$, which propagates to a non-differentiability of $\psi(x, t)$ at $t = 0$.

- **Formal Counterexample & Repair**:
  - For $A = 2$ and $\psi_0(x) = \frac{3}{8} + \frac{|x - 1|}{4}$ on $(0, 2)$ (`erratumKinkDensity` / `erratumKinkMeasure` in [`ErrataCounterexamples.lean`](Papers/arxiv_2506_06263/ErrataCounterexamples.lean)), $\psi_0$ is continuous and strictly positive on $(0, 2)$ with $\int_0^2 \psi_0(x)\,dx = 1$, and is smooth ($C^1$) on $(0, 1)$ where $\psi_0(x) = \frac{5}{8} - \frac{x}{4}$. However, at $t = 0$, $\psi(x, 0) = \psi_0(x)$ is not differentiable at $x = 1 \in (0, 2)$, as proved in `erratum2_literal_density_not_contDiff`.
  - `limitingRadialLaw_density_contDiff_and_pde` in [`RegularityAndPDE.lean`](Papers/arxiv_2506_06263/RegularityAndPDE.lean) proves the amended statement under `ContDiffOn ℝ 1 ψ₀ (Set.Ioo 0 A)`.

## Source & Attribution

- **Title**: *Dynamics of rotationally invariant polynomial root sets under iterated differentiations*
- **Author(s)**: André Galligo, Joseph Najnudel, Truong Vu
- **Copyright**: Copyright © 2025 André Galligo, Joseph Najnudel, Truong Vu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.06263 (`arXiv:2506.06263v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of all definitions, lemmas, propositions, and theorems in `Dynamicsofrootsets.tex` (`arXiv:2506.06263v2`), isolated inside `namespace Papers.arxiv_2506_06263` and verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

Two minor domain-swap typos in the statement of Theorem 4.1 (lines 468–469 and line 491) are shown not to hold as stated via counterexample on canonical carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2506_06263/ErrataCounterexamples.lean) and repaired in [`RegularityAndPDE.lean`](Papers/arxiv_2506_06263/RegularityAndPDE.lean) to match the paper's own proofs (lines 1038–1060 and 1118–1119); see [Formalization Notes](#formalization-notes) for details.

## Module Inventory

| Source Result (`Dynamicsofrootsets.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2506_06263`) |
|:--- |:--- |:--- |
| Section 2–4 definitions ($\Delta_n$, $P_{n,m}$, $\nu \otimes \mathrm{unif}$, $q_\nu$, $\nu_t$, $\mu_t$) | [`Defs.lean`](Papers/arxiv_2506_06263/Defs.lean) | `OrderedTuple`, `PosOrderedTuple`, `StrictOrderedPosTuple`, `weightedRootDerivPoly`, `sortedRootsAsc`, `realRootEmpiricalMeasure`, `complexRootEmpiricalMeasure`, `radialPoly`, `polarProductMeasure`, `finiteQuantile`, `limitingRadialLaw`, `limitingPolarLaw` |
| Theorem 2.1 Part 1 (lines 201–208) | [`RealRootMonotonicity.lean`](Papers/arxiv_2506_06263/RealRootMonotonicity.lean) | `splits_weightedRootDerivPoly`, `card_roots_weightedRootDerivPoly`, `weightedDerivSortedRoots`, `weightedDerivSortedRoots_mem_Icc`, `weightedDerivSortedRoots_mem_Ioo_and_sum_eq_zero`, `monotone_weightedDerivSortedRoots`, `strictMono_weightedDerivSortedRoots` |
| Theorem 2.1 Part 2 (lines 210–215) & Section 2 Proposition (lines 334–338) | [`LevyLipschitz.lean`](Papers/arxiv_2506_06263/LevyLipschitz.lean) | `levyDist_weightedDerivSortedRoots_le`, `levyDist_derivative_empiricalMeasure_le`, `levyDist_iterated_derivative_empiricalMeasure_le`, `tendsto_probabilityMeasure_iff_tendsto_levyDist`, `tendsto_iterated_derivative_empiricalMeasure_of_tendsto` |
| Lemma 3.1 (lines 401–407), Lemma 4.2 (lines 531–539) & $(Q_k)_{1 \le k \le m}$ | [`RadialConstruction.lean`](Papers/arxiv_2506_06263/RadialConstruction.lean) | `radialStepPoly`, `derivative_X_pow_mul_comp_X_pow_of_pos`, `derivative_comp_X_pow_zero`, `radialStepSortedRoots`, `radialZeroStepSortedRoots`, `monotone_radialStepSortedRoots`, `monotone_radialZeroStepSortedRoots`, `iteratedRadialPoly`, `iteratedRadialSortedRoots` |
| Lemma 4.3, Lemma 4.4, Lemma 4.5 | [`RadialRootBounds.lean`](Papers/arxiv_2506_06263/RadialRootBounds.lean) | `consecutiveRatioBound`, `radialStepSortedRoots_upper_bound`, `radialZeroStepSortedRoots_upper_bound`, `lowerBoundFactor`, `radialStepSortedRoots_lower_bound`, `radialZeroStepSortedRoots_lower_bound`, `mthDerivRadialRadii`, `derivative_m_radialPoly_eq`, `mthDerivRadialRadii_upper_bound`, `mthDerivRadialRadii_lower_bound` |
| Lemma 4.6 (lines 742–759) | [`AsymptoticRoots.lean`](Papers/arxiv_2506_06263/AsymptoticRoots.lean) | `iteratedMDerivRadii`, `fractionalStepRadii`, `derivative_sub_radialPoly_eq`, `etaSeq`, `antitoneOn_etaSeq`, `tendsto_etaSeq_zero`, `exists_asymptotic_derivative_roots` |
| Radial empirical weak convergence & Lévy–Prokhorov bounds (lines 850–986) | [`RadialWeakConvergence.lean`](Papers/arxiv_2506_06263/RadialWeakConvergence.lean) | `radialApproxMeasure`, `derivativeRootEmpiricalMeasure`, `tendsto_radialApproxMeasure_limitingRadialLaw`, `levyProkhorovDist_empiricalMeasureOfFintype_le`, `levyProkhorovDist_drop_zero_roots_le`, `levyProkhorovDist_polarDiscrete_polarProduct_le` |
| Theorem 4.1 Part 1 (lines 436–457) | [`WeakConvergence.lean`](Papers/arxiv_2506_06263/WeakConvergence.lean) | `tendsto_radialPoly_derivative_empiricalMeasure`, `tendsto_radialPoly_derivative_complexRootEmpiricalMeasure`, `tendsto_radialPoly_derivative_empiricalMeasure_of_isCompact_support` |
| Theorem 4.1 Parts 2–5 (lines 458–522) | [`RegularityAndPDE.lean`](Papers/arxiv_2506_06263/RegularityAndPDE.lean) | `limitingRadialLaw_scaled_quantile_eq` ((7)), `limitingRadialLaw_bijection_and_inverse_ratio` ((3)), `limitingRadialLaw_cdf_contDiff_and_pde` ((8)), `limitingRadialLaw_density_contDiff_and_pde` ((9)) |
| Theorem 4.1 domain-swap counterexamples | [`ErrataCounterexamples.lean`](Papers/arxiv_2506_06263/ErrataCounterexamples.lean) | `erratum1_literal_bijection_false`, `erratum1_literal_bijection_time_t_false`, `erratum2_literal_density_not_contDiff` |
| Unified umbrella & combined Theorem 4.1 | [`Umbrella.lean`](Papers/arxiv_2506_06263/Umbrella.lean) | `main_theorem` |
