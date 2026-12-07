# Proximal Optimal Transport Divergences (`arXiv:2505.12097`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Ricardo Baptista, Panagiota Birmpa, Markos A. Katsoulakis, Luc Rey-Bellet, and Benjamin J. Zhang, *Proximal optimal transport divergences*, `arXiv:2505.12097` (`journal.tex`, dated 2025-08-07).

---

### 1. Joint lower semicontinuity in Theorem 2.3 part 2 requires uniform sublevel compactness

- **Location**: `journal.tex`, Theorem 2.3 (lines 319–333, specifically lines 327–331) and its proof in Appendix A (lines 1330–1353).
- **Statement in source**: Under Assumptions **A-T** and **A-D** alone, $(P, Q) \mapsto \mathfrak{D}^c_\varepsilon(P \| Q)$ is claimed to be jointly lower semicontinuous on $\mathcal{P}(X) \times \mathcal{P}(X)$. In the proof (lines 1339–1348), given $P_n \to P$, $Q_n \to Q$, and minimizers $R_n$ with $\mathfrak{D}(R_n \| Q_n) \le \alpha$, the argument asserts that $\{R_n\}$ is tight by invoking **A-D** part 3 (precompactness of sublevel sets $\{R : \mathfrak{D}(R \| Q) \le \alpha\}$ for a *fixed* second argument $Q$).
- **Issue**: Precompactness of sublevel sets for each fixed $Q$ does not imply precompactness of the union $\bigcup_n \{R : \mathfrak{D}(R \| Q_n) \le \alpha\}$ along a weakly convergent sequence $Q_n \to Q$. Consequently, $(P, Q) \mapsto \mathfrak{D}^c_\varepsilon(P \| Q)$ can fail to be jointly weakly lower semicontinuous under **A-T** and **A-D** alone (although left lower semicontinuity $P \mapsto \mathfrak{D}^c_\varepsilon(P \| Q)$ for fixed $Q$ does hold).
- **Formalized counterexample**: `Papers.arxiv_2505_12097.counterexample_joint_lsc_assumptionAD` in `Papers/arxiv_2505_12097/Properties.lean`. On the closed Polish subspace $X_{\mathrm{ce}} = \{-1, 0\} \cup \{1/(n+2) : n \in \mathbb{N}\} \cup \{n+2 : n \in \mathbb{N}\} \subseteq \mathbb{R}$, with bounded continuous ground cost $c(x, y) = |x - y| / (1 + (x - y)^2)$ (so $T_c$ satisfies `AssumptionAT`) and the continuous map $h : X_{\mathrm{ce}} \to X_{\mathrm{ce}}$ sending $n + 2 \mapsto 1/(n+2)$ and fixing all other points, the divergence
  $$D_{\mathrm{ce}}(R, Q) = \mathbf{1}_{\{h_\# R \neq h_\# Q\}} \cdot \infty + \frac{1}{100} \sum_{k=0}^\infty 2^{-(k+1)} (R(\{e_k\}) - Q(\{e_k\}))^2$$
  satisfies all clauses of `AssumptionAD` (strict convexity, joint convexity, joint weak lower semicontinuity, divergence property, and compact sublevel closures for every fixed $Q$), yet along $P_n = \delta_{-1}$ and $Q_n = \delta_{1/(n+2)} \to \delta_0$, $\mathfrak{D}^{c_{\mathrm{ce}}}_1(P_n \| Q_n) \le c_{\mathrm{ce}}(-1, n+2) + 1/100 \to 1/100 < 1/2 = \mathfrak{D}^{c_{\mathrm{ce}}}_1(\delta_{-1} \| \delta_0)$.
- **Formalization**:
  - For fixed $Q$, left weak lower semicontinuity holds under **A-T** and **A-D** alone: `Papers.arxiv_2505_12097.lowerSemicontinuous_proxOTDiv_left` (`Properties.lean`).
  - Joint weak lower semicontinuity holds under **A-T**, **A-D**, and uniform sublevel compactness along compact sets of second arguments (`HasUniformCompactSublevels D`): `Papers.arxiv_2505_12097.lowerSemicontinuous_proxOTDiv` (`Properties.lean`).
  - For the KL divergence, `HasUniformCompactSublevels klDiv` holds unconditionally on any Polish space (`klDiv_hasUniformCompactSublevels` in `Defs.lean`), yielding joint weak lower semicontinuity of $\mathfrak{D}^c_{\mathrm{KL},\varepsilon}$ (`lowerSemicontinuous_proxKLDiv` in `Properties.lean`).

---

### 2. Spurious matrix inverse inside the inner square root of Theorem F.2

- **Location**: `journal.tex`, Theorem F.2 (lines 2248–2262, specifically line 2258).
- **Statement in source**: For commuting multivariate Gaussians $P = \mathcal{N}(m_1, \Sigma_1)$ and $Q = \mathcal{N}(m_2, \Sigma_2)$, the square root of the optimal intermediate covariance matrix $\Sigma_R$ is printed as
  $$\Sigma_R^{1/2} = \left(I + \frac{\varepsilon}{2}\Sigma_2^{-1}\right)^{-1} \frac{1}{2}\left(\Sigma_1^{1/2} + \left(\Sigma_1 + 2\varepsilon\left(I + \frac{\varepsilon}{2}\Sigma_2^{-1}\right)^{-1}\right)^{1/2}\right).$$
- **Issue**: The exponent $-1$ on the inner factor $(I + \frac{\varepsilon}{2}\Sigma_2^{-1})^{-1}$ inside the inner square root is inverted relative to the one-dimensional formula (Theorem F.1, line 2132), where $\sigma_R = \frac{1}{2(1 + \varepsilon/(2\sigma_2^2))}(\sigma_1 + \sqrt{\sigma_1^2 + 2\varepsilon(1 + \varepsilon/(2\sigma_2^2))})$ multiplies $2\varepsilon$ by $(1 + \varepsilon/(2\sigma_2^2))$ rather than its reciprocal. Even for $d = 1$, $m_1 = m_2 = 0$, $\Sigma_1 = \Sigma_2 = I_1$, and $\varepsilon = 2$ (where $P = Q = \mathcal{N}(0, 1)$, so the unique proximal minimizer is $R^* = \mathcal{N}(0, 1)$ with $\Sigma_R^{1/2} = 1$), the printed formula gives $\Sigma_R^{1/2} = (1 + \sqrt{3})/4 \neq 1$, which strictly fails to attain the infimum $0$.
- **Formalized counterexample**: `Papers.arxiv_2505_12097.counterexample_commuting_gaussian_printed_formula` in `Papers/arxiv_2505_12097/Gaussian.lean`, verifying on $d = 1$, $m_1 = m_2 = 0$, $\Sigma_1 = \Sigma_2 = I_1$, $\varepsilon = 2$ that the printed matrix has $(0,0)$-entry $(1 + \sqrt{3})/4$ and yields a strictly larger proximal objective than $\mathfrak{D}^2_{\mathrm{KL},2}(P \| Q) = 0$.
- **Formalization**: Removing the spurious inner inverse gives
  $$\Sigma_R^{1/2} = \left(I + \frac{\varepsilon}{2}\Sigma_2^{-1}\right)^{-1} \frac{1}{2}\left(\Sigma_1^{1/2} + \left(\Sigma_1 + 2\varepsilon\left(I + \frac{\varepsilon}{2}\Sigma_2^{-1}\right)\right)^{1/2}\right),$$
  implemented as `commutingGaussianProxCovSqrt` and proved to yield the unique proximal minimizer in `proxWassersteinKLDiv_commuting_multivariateGaussian` and `proxWassersteinKLDiv_commuting_multivariateGaussian_unique` (`Papers/arxiv-2505.12097/Gaussian.lean`).

## Source & Attribution

- **Title**: *Proximal optimal transport divergences*
- **Author(s)**: Ricardo Baptista, Panagiota Birmpa, Markos A. Katsoulakis, Luc Rey-Bellet, Benjamin J. Zhang
- **Copyright**: Copyright © 2025 Ricardo Baptista, Panagiota Birmpa, Markos A. Katsoulakis, Luc Rey-Bellet, Benjamin J. Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.12097 (`arXiv:2505.12097v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This folder formalizes the mathematical definitions, lemmas, propositions, theorems, examples, and remarks in `journal.tex` (arXiv `2505.12097`, dated 2025-08-07). All declarations live inside `namespace Papers.arxiv_2505_12097`, are exported by `Papers/arxiv_2505_12097.lean`, and are proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using canonical Mathlib, TauCeti, and PaperLib carriers (`Measure`, `ProbabilityMeasure`, `InformationTheory.klDiv`, `TauCeti.transportCost`, `TauCeti.wassersteinEDist`, `TauCeti.IsContinuityEquation`, `RadonSignedMeasure`, `gaussianReal`, `multivariateGaussian`).

Sections 5 and 6 of the preprint discuss algorithmic discretizations, neural estimators, generative flow heuristics, and numerical illustrations without numbered mathematical theorems; all compiled mathematical statements in Sections 2–4 and Appendices A–F are formalized. Two verified formalization notes in the source preprint (in Theorem 2.3 part 2 and Theorem F.2) are documented in `## Formalization Notes`, each accompanied by a formally proved counterexample and a formally proved amended theorem.

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv-2505.12097/Defs.lean` | Definition 2.1 (`proxOTDiv`, `proxCostOTDiv`, `proxWassersteinDiv`, `proxKLDiv`, `proxWassersteinKLDiv`), dual feasibility and objective (`DualAdmissible`, `DualAdmissibleReal`, `dualObj`, `dualSupBounded`), `IsDivergence`, Assumptions **A-T** (`AssumptionAT`) and **A-D** (`AssumptionAD`), `HasUniformCompactSublevels`, and canonical instances for `klDiv`, `transportCost`, and `wassersteinEDist`. |
| `Papers/arxiv-2505.12097/Properties.lean` | Theorem 2.3 (divergence, convexity, left and repaired joint weak lower semicontinuity, plus Note #1 counterexample `counterexample_joint_lsc_assumptionAD`), Theorem 2.4 (upper bound and unique minimizer), Definition 2.5 (`transportProxOp`), Theorem 2.8 (interpolation limits as $\varepsilon \to 0^+$ and $\varepsilon \to +\infty$), and Theorem 2.9 (Benamou–Brenier dynamic formulation). |
| `Papers/arxiv-2505.12097/DualityCompact.lean` | Weak duality (`dualObj_le_transportCost_add_klDiv_of_integrable`, `dualSupBounded_le_proxKLDiv`), concavity of `dualObj`, Lemma C.1 (`exists_dual_maximizer_compact`), Lemma C.2 (`dualityF`, convexity, Lipschitz continuity, Fenchel–Moreau biconjugation via `signedRieszMarkovEquiv`), and Proposition C.3 (`dualityF_conjugate_eq`, `dualityF_biconjugate_zero_eq_neg_proxKLDiv`, `proxKLDiv_eq_dualSupCompact`). |
| `Papers/arxiv-2505.12097/Applications.lean` | Theorem 3.5 (`proxKLDiv_map_measurableEquiv`, `proxWassersteinKLDiv_map_isometryEquiv`), Theorem 3.6 (`kernelCost`, `transportCost_comp_le`, `proxKLDiv_comp_le`), and Theorem 3.7 (`proxKLDiv_prod_prod`, `proxWassersteinKLDiv_prod_piLp`, `proxWassersteinKLDiv_pi_piLp`, `proxWassersteinKLDiv_two_pi_euclideanSpace`). |
| `Papers/arxiv-2505.12097/DualityPolish.lean` | Theorem C.4 (`proxKLDiv_eq_dualSupBounded_of_bounded_continuous`), Theorem C.5 / Theorem 3.1 (`proxKLDiv_eq_dualSupBounded`, `proxKLDiv_eq_dualSupBounded_of_le_add`), and Example 3.2 (`proxWassersteinKLDiv_one_eq_lipschitz_dual`, `inv_mul_proxWassersteinKLDiv_one_eq_lipschitz_dual`). |
| `Papers/arxiv-2505.12097/Optimizers.lean` | Theorem 3.3(a) (`existsUnique_proxKLDiv_minimizer`), Theorem 3.3(b) (`exists_dual_maximizer_uniformContinuous`), Theorem 3.3(c) & Theorem C.6 (`exists_dual_maximizer_general`), Theorem 3.3(d) (`proxKLDiv_optimizer_characterization`), and a.s. uniqueness up to constant shift (`proxKLDiv_dual_maximizer_unique`). |
| `Papers/arxiv-2505.12097/FirstVariation.lean` | Potential extension (`potentialExtension`), perturbation absolute continuity (`mutuallySingular_perturbation_absolutelyContinuous`), Theorem 4.1 (`tendsto_proxKLDiv_perturbation_rightDeriv`), and Remark 4.2 (`hasDerivAt_proxKLDiv_perturbation`). |
| `Papers/arxiv-2505.12097/Gaussian.lean` | Theorem F.1 (`proxWassersteinKLDiv_gaussianReal`, `proxWassersteinKLDiv_gaussianReal_attained`, `proxWassersteinKLDiv_gaussianReal_unique_minimizer`), simultaneous orthogonal diagonalization (`exists_orthonormalBasis_eigenvectors_of_commute`), Theorem F.2 repaired (`proxWassersteinKLDiv_commuting_multivariateGaussian`, `proxWassersteinKLDiv_commuting_multivariateGaussian_unique`), and Note #2 counterexample (`counterexample_commuting_gaussian_printed_formula`). |
| `Papers/arxiv-2505.12097.lean` | Public umbrella importing all eight submodules. |

## Paper-to-Lean Index

| Paper Item | Source Location (`journal.tex`) | Lean Declaration(s) |
|---|---|---|
| Definition 2.1 | L256–266 (`eq:def:OTdivergence`, `eq:def:WassersteinOTdivergence`) | `proxOTDiv`, `proxCostOTDiv`, `proxWassersteinDiv`, `proxKLDiv`, `proxWassersteinKLDiv` (`Defs.lean`) |
| Theorem 2.3 | L319–333 (`thm:divergence`) | `proxOTDiv_eq_zero_iff`, `isDivergence_proxOTDiv`, `proxOTDiv_convex`, `lowerSemicontinuous_proxOTDiv_left`, `lowerSemicontinuous_proxOTDiv`, `lowerSemicontinuous_proxKLDiv`, `counterexample_joint_lsc_assumptionAD` (`Properties.lean`) |
| Theorem 2.4 | L339–353 (`thm:proximal`) | `proxOTDiv_le_min`, `existsUnique_proxOTDiv_minimizer`, `existsUnique_proxOTDiv_minimizer_of_assumptions` (`Properties.lean`) |
| Definition 2.5 | L370–380 (`def: Transport proximal operator`) | `transportProxOp`, `transportProxOp_spec`, `transportProxOp_eq_of_isMin` (`Properties.lean`) |
| Theorem 2.8 | L422–435 (`thm:interpolation`) | `antitoneOn_inv_mul_proxOTDiv`, `tendsto_inv_mul_proxOTDiv_zero`, `tendsto_proxOTDiv_atTop` (`Properties.lean`) |
| Theorem 2.9 | L454–465 (`thm:dynamic:pot`) | `proxWassersteinDiv_eq_sInf_continuityEquation`, `isLeast_proxWassersteinDiv_continuityEquation` (`Properties.lean`) |
| Theorem 3.1 / Theorem C.5 | L678–688 (`thm:duality.Polish`), L1729–1795 (`thm:duality.general`) | `proxKLDiv_eq_dualSupBounded`, `proxKLDiv_eq_dualSupBounded_of_le_add` (`DualityPolish.lean`) |
| Example 3.2 | L721–734 | `proxWassersteinKLDiv_one_eq_lipschitz_dual`, `inv_mul_proxWassersteinKLDiv_one_eq_lipschitz_dual` (`DualityPolish.lean`) |
| Theorem 3.3(a–d) | L738–775 (`thm:duality.optimizers`) | `existsUnique_proxKLDiv_minimizer`, `exists_dual_maximizer_uniformContinuous`, `exists_dual_maximizer_general`, `proxKLDiv_optimizer_characterization`, `proxKLDiv_dual_maximizer_unique` (`Optimizers.lean`) |
| Theorem 3.5 | L804–808 (`thm:isomorphism.invariance`) | `proxKLDiv_map_measurableEquiv`, `proxWassersteinKLDiv_map_isometryEquiv` (`Applications.lean`) |
| Theorem 3.6 | L817–826 (`thm:dpi`) | `kernelCost`, `transportCost_comp_le`, `proxKLDiv_comp_le` (`Applications.lean`) |
| Theorem 3.7 | L831–836 (`thm:additivity`) | `proxKLDiv_prod_prod`, `proxWassersteinKLDiv_prod_piLp`, `proxWassersteinKLDiv_pi_piLp`, `proxWassersteinKLDiv_two_pi_euclideanSpace` (`Applications.lean`) |
| Theorem 4.1 | L878–886 (`thm:first variation`) | `potentialExtension`, `tendsto_proxKLDiv_perturbation_rightDeriv` (`FirstVariation.lean`) |
| Remark 4.2 | L892–896 | `hasDerivAt_proxKLDiv_perturbation` (`FirstVariation.lean`) |
| Lemma C.1 | L1486–1516 (`lem:maxDP`) | `exists_dual_maximizer_compact` (`DualityCompact.lean`) |
| Lemma C.2 | L1527–1552 (`lem:Fmap.lsc.convex`) | `dualityF`, `dualityF_convex`, `dualityF_lipschitz`, `dualityF_lowerSemicontinuous`, `dualityF_biconjugate` (`DualityCompact.lean`) |
| Proposition C.3 | L1556–1629 (`prop:LTcomputation`) | `dualityF_conjugate_eq`, `dualityF_biconjugate_zero_eq_neg_proxKLDiv`, `proxKLDiv_eq_dualSupCompact`, `proxKLDiv_eq_dualSupBounded_compact` (`DualityCompact.lean`) |
| Theorem C.4 | L1655–1725 (`thm:duality.bounded`) | `proxKLDiv_eq_dualSupBounded_of_bounded_continuous` (`DualityPolish.lean`) |
| Theorem C.6 | L1801–1895 (`thm:maximizer.generalcase`) | `exists_dual_maximizer_general` (`Optimizers.lean`) |
| Theorem F.1 | L2126–2244 (`thm:1dgaussian`) | `gaussianProxMean`, `gaussianProxStd`, `gaussianProxVal`, `proxWassersteinKLDiv_gaussianReal`, `proxWassersteinKLDiv_gaussianReal_attained`, `proxWassersteinKLDiv_gaussianReal_unique_minimizer` (`Gaussian.lean`) |
| Theorem F.2 | L2248–2266 (`thm:commuting.gaussian`) | `commutingGaussianProxMean`, `commutingGaussianProxCovSqrt`, `commutingGaussianProxCov`, `proxWassersteinKLDiv_commuting_multivariateGaussian`, `proxWassersteinKLDiv_commuting_multivariateGaussian_unique`, `counterexample_commuting_gaussian_printed_formula` (`Gaussian.lean`) |
