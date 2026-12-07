# Data Denoising with Self Consistency, Variance Maximization, and the Kantorovich Dominance

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joshua Zoen-Git Hiew, Tongseok Lim, Brendan Pass, and Marcelo Cruz de
Souza, *"Data denoising with self consistency, variance maximization, and the Kantorovich
dominance"* (`arXiv:2502.02925v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement-level discrepancies encountered while formalizing the compiled
source `KantorovichOrder-SIMODS-ver3.tex` of Joshua Zoen-Git Hiew,
Tongseok Lim, Brendan Pass, and Marcelo Cruz de Souza, *"Data denoising with self consistency,
variance maximization, and the Kantorovich dominance"* (`arXiv:2502.02925v2`). All counterexamples
and amended statements are verified under standard Lean axioms in
`Papers/arxiv_2502_02925/ErrataCounterexamples.lean` on the canonical $2$-Wasserstein space
`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1))` satisfying every standing assumption of the
paper.

---

### 1. Domain-Support Hypothesis on $\rho$ in Section 4, Theorem 4.1(ii)

- **Source location (`arXiv:2502.02925v2`)**: `KantorovichOrder-SIMODS-ver3.tex`, Section 4,
  lines 816–844 (Theorem 4.1, part `ii)` at lines 826–830, proof at
  lines 837–844).
- **Description**: Under the Section 4 standing assumptions ($\Omega \subset \mathbb{R}^d$ compact
  and convex with $0 \in \Omega$, and $\nu \in \mathcal{P}_{2,0}(\Omega)$), Problem `(12)`
  (line 818) maximizes $\mathrm{Var}(\mu)$ over
  $\mu \in \mathcal{D} \cap \mathcal{M}_{\nu, \Omega}^K$, where
  $\mathcal{M}_{\nu, \Omega}^K = \{\mu \in \mathcal{P}_2(\Omega) \mid \mu \preceq_{\mathrm{K}} \nu\}$.
  Part `ii)` of the theorem states the denoising bound
  $$\mathcal{W}_2(\mu^*, \rho) \le \sqrt{\int |y|^2\,d\nu - \int |z|^2\,d\rho} + \mathcal{W}_2(\nu, \rho)$$
  for every $\rho \in \mathcal{D} \cap \mathcal{M}_\nu^K \cap \mathcal{P}_{2,0}(\mathbb{R}^d)$,
  using $\mathcal{M}_\nu^K$ rather than $\mathcal{M}_{\nu, \Omega}^K$. The proof at line 843 invokes
  optimality of $\mu^*$ in `(12)` to deduce $\mathrm{Var}(\rho) \le \mathrm{Var}(\mu^*)$, which
  requires $\rho$ to be feasible for `(12)`, i.e., $\rho(\Omega) = 1$ ($\rho \in \mathcal{M}_{\nu, \Omega}^K$).
  As shown in Section 3 of the paper itself (lines 764–770), $\mathcal{M}_\nu^K$ contains centered
  measures whose support extends outside $\Omega$ even when $\nu \in \mathcal{P}_{2,0}(\Omega)$.
- **Counterexample (`Papers/arxiv_2502_02925/ErrataCounterexamples.lean`)**: On $d = 1$ with
  $\Omega = [-1, 1]$ (`errataOmega`), $\nu = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1 \in \mathcal{P}_{2,0}(\Omega)$
  (`errataNu`), $\rho = \frac{8}{11}\sigma_{9/10} + \frac{3}{11}\sigma_{6/5}$
  (`denoisingCounterexampleRho`), and $\mathcal{W}_2$-closed two-point domain
  $\mathcal{D} = \{\delta_0, \rho\}$ (`denoisingCounterexampleDomain`), one has
  $\rho \in \mathcal{D} \cap \mathcal{M}_\nu^K \cap \mathcal{P}_{2,0}(\mathbb{R})$, unique optimizer
  $\mu^* = \delta_0 \in \arg\max_{\mu \in \mathcal{D} \cap \mathcal{M}_{\nu, \Omega}^K} \mathrm{Var}(\mu)$,
  and
  $$\sqrt{\int |y|^2\,d\nu - \int |z|^2\,d\rho} + \mathcal{W}_2(\nu, \rho)
    = \frac{2}{\sqrt{55}} < \sqrt{\frac{54}{55}} = \mathcal{W}_2(\delta_0, \rho)$$
  (`denoisingCounterexample_strict_violation`,
  `exists_denoising_bound_counterexample_without_support`).
- **Formalized statement**: Adding `isSupportedIn Ω ρ` ($\rho \in \mathcal{D} \cap \mathcal{M}_{\nu, \Omega}^K \cap \mathcal{P}_{2,0}(\mathbb{R}^d)$)
  restores the exact inequality and proof (`kdrOptSet_denoising_bound` in
  `KantorovichOptimization.lean` and `kdrOptSet_denoising_bound_repaired` in
  `ErrataCounterexamples.lean`).

---

### 2. Closedness of $\mathcal{D}$ in Section 2, Proposition 2.5 (Stability of the Relaxed Problem) and Section 4.1, Theorem 4.5

- **Source location (`arXiv:2502.02925v2`)**: `KantorovichOrder-SIMODS-ver3.tex`, Section 2.2,
  lines 646–662 (Proposition 2.5, *"Stability of the relaxed problem"*) and Section 4.1, lines 868–877
  (Theorem 4.5).
- **Description**: Whereas the existence theorems in Section 2 (Theorem 2.4, line 473) and
  Section 4 (Theorem 4.1, line 824) explicitly assume that $\mathcal{D} \subset \mathcal{P}_2(\mathbb{R}^d)$ is
  closed in the $\mathcal{W}_2$ metric, both stability statements omit $\mathcal{W}_2$-closedness of
  $\mathcal{D}$ (or membership of the limit measure in $\mathcal{D}$). Their proofs establish the
  variational inequality at the limit ($\mathcal{W}_2^2(\mu^*, \nu) \le \mathcal{W}_2^2(\xi, \nu)$
  for all $\xi \in \mathcal{D}$, and $\mathrm{Var}(\mu) \ge \mathrm{Var}(\xi)$ for all
  $\xi \in \mathcal{D} \cap \mathcal{M}_{\nu, \Omega}^K$), which yields membership in the
  corresponding $\arg\min$ / $\arg\max$ over $\mathcal{D}$ only when the limit measure belongs to
  $\mathcal{D}$.
- **Counterexample (`Papers/arxiv_2502_02925/ErrataCounterexamples.lean`)**: On $d = 1$ with
  $\Omega = [-1, 1]$, $\nu = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1 \in \mathcal{P}_{2,0}(\Omega)$,
  $\nu_n = (1 - \frac{1}{n+2})_\# \nu \to \nu$ in $\mathcal{P}_{2,0}(\Omega)$, and the
  contraction-closed (hence interior-approachable) domain
  $\mathcal{D} = \{c_\# \nu \mid c \in [0, 1)\}$ (`openContractionDomain`), each $\mu_n = \nu_n$
  uniquely solves both the relaxed problem `(5)` and the KDR problem `(12)` for $\nu_n$ and
  converges in $\mathcal{W}_2$ to $\nu$, while $\nu \notin \mathcal{D}$ so $\nu$ is not an element
  of either optimizer set (`exists_relaxedOptSet_stability_counterexample_without_isClosed`,
  `exists_kdrOptSet_stability_counterexample_without_isClosed`).
- **Formalized statement**: Both the unconditional variational inequality on $\mathcal{D}$ (without
  closedness) and full optimizer-set stability under `IsClosed D` are formalized
  (`relaxedOptSet_stability_repaired` and `kdrOptSet_stability_repaired`).

---

### 3. Domain Support of Interior Approximants in Section 4.1, Definition 4.2 and Theorem 4.5

- **Source location (`arXiv:2502.02925v2`)**: `KantorovichOrder-SIMODS-ver3.tex`, Section 4.1,
  Definition 4.2 (lines 849–851) and Theorem 4.5 (lines 868–877).
- **Description**: Definition 4.2 defines interior approachability of
  $\mathcal{D}$ with respect to $\nu$ by requiring, for every $\mu \in \mathcal{D} \setminus \{\delta_0\}$
  with $\mu \preceq_{\mathrm{K}} \nu$, a sequence $\{\mu_n\} \subset \mathcal{D}$ with
  $\mathcal{W}_2(\mu_n, \mu) \to 0$ and $D(\mu_n, \nu) > 0$, without requiring $\mu_n(\Omega) = 1$.
  In the proof of Theorem 4.5 at line 876, however, given $\xi \in \mathcal{D} \cap \mathcal{M}_{\nu, \Omega}^K$,
  the argument selects an approximating sequence $\{\xi_m\} \subset \mathcal{D} \cap \mathcal{M}_{\nu, \Omega}^K$
  with strict KDR inequality so that $\xi_m \in \mathcal{D} \cap \mathcal{M}_{\nu_n, \Omega}^K$ for
  all large $n$. When the approximants $\{\xi_m\} \subset \mathcal{D}$ satisfy $D(\xi_m, \nu) > 0$
  only by placing small mass outside $\Omega$, they are never feasible for Problem `(12)` on
  $\Omega$, even when $\mathcal{D}$ is $\mathcal{W}_2$-compact (hence $\mathcal{W}_2$-closed) and
  $\Omega$ is compact, convex, and contains $0$.
- **Counterexample (`Papers/arxiv_2502_02925/ErrataCounterexamples.lean`)**: On $d = 1$ with
  $\Omega = [-1, 1]$, $\nu = \sigma_1 \in \mathcal{P}_{2,0}(\Omega)$,
  $\nu_n = (1 - \frac{1}{n+2})_\#\nu \to \nu$ in $\mathcal{P}_{2,0}(\Omega)$, and
  $\xi_m = \frac{9}{10}\sigma_{1 - 1/(m+2)} + \frac{1}{10}\sigma_{1 + 1/(m+2)} \to \nu$
  (`errataExteriorApproxSeq`), every $\xi_m$ satisfies $D(\xi_m, \nu) > 0$ and $\xi_m(\Omega) < 1$.
  The $\mathcal{W}_2$-compact (hence $\mathcal{W}_2$-closed) domain
  $\mathcal{D} = \{\delta_0, \nu\} \cup \{\xi_m \mid m \in \mathbb{N}\}$
  (`errataClosedStabilityDomain`) satisfies Definition 4.2
  (`isApproachableFromInterior_errataClosedStabilityDomain`), has unique $n$-th optimizer
  $\mu_n = \delta_0 \in \arg\max_{\mu \in \mathcal{D} \cap \mathcal{M}_{\nu_n, \Omega}^K} \mathrm{Var}(\mu)$
  converging to $\delta_0$, yet $\delta_0 \notin \arg\max_{\mu \in \mathcal{D} \cap \mathcal{M}_{\nu, \Omega}^K} \mathrm{Var}(\mu)$
  because $\nu \in \mathcal{D} \cap \mathcal{M}_{\nu, \Omega}^K$ has $\mathrm{Var}(\nu) = 1 > 0 = \mathrm{Var}(\delta_0)$
  (`exists_kdrOptSet_stability_counterexample_without_interior_support`).
- **Formalized statement**: Requiring the interior-approximating sequence for $\mu \in \mathcal{D} \cap \mathcal{P}_2(\Omega)$
  to remain supported in $\Omega$ (`IsApproachableFromInteriorIn D ν Ω` — which holds automatically
  when $\Omega = \mathbb{R}^d$ or when $\mathcal{D}$ is closed under contractions and $\Omega$ is
  convex with $0 \in \Omega$), together with `IsClosed D` and `IsClosed Ω`, yields Theorem 4.5
  (`kdrOptSet_stability`, `kdrOptSet_stability_univ`, and
  `kdrOptSet_stability_of_isClosedUnderContractions_repaired`).

## Source & Attribution

- **Title**: *Data denoising with self consistency, variance maximization, and the Kantorovich dominance*
- **Author(s)**: Joshua Zoen-Git Hiew, Tongseok Lim, Brendan Pass, Marcelo Cruz de Souza
- **Copyright**: Copyright © 2026 Joshua Zoen-Git Hiew, Tongseok Lim, Brendan Pass, Marcelo Cruz de Souza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.02925 (`arXiv:2502.02925v2`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, lemmas, theorems, corollaries, domain examples, and
counterexamples in Sections 2–5 and Supplement A of `arXiv:2502.02925v2` are formalized inside
`namespace Papers.arxiv_2502_02925` on the canonical $2$-Wasserstein space
`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))`, relying solely on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or conditional
conjecture hypotheses. Empirical numerical simulations and iterative alternating optimization
heuristics (Sections 2.3, 5.1–5.3 numerical runs, and Supplements B–C) are algorithmic/empirical
and outside mathematical theorem scope; Proposition 5.1 from Section 5 and Supplement A
(`counterexample_Kramkov`) are formalized in full. Three statement-level discrepancies in
`arXiv:2502.02925v2` are documented with one-dimensional counterexamples and sharp repaired
theorems in `## Formalization Notes` and
`Papers/arxiv_2502_02925/ErrataCounterexamples.lean`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2502.02925v2`) | Lean Module | Highlights |
|:--- |:--- |:--- |
| Shared setup (Sections 2–4) | `Papers/arxiv_2502_02925/Defs.lean` | `W2Space d`, `w2Mean`, `w2Variance`, `w2SecondMoment`, `isCentered`, `isSupportedIn`, `isMartingaleCoupling`, `convexOrder`, `barycentricMap`, `barycentricMarginal`, `barycentricCoupling`, `kdr`, `kdrDiscrepancy`, `selfConsistOptSet`, `maxVarOptSet`, `relaxedOptSet`, `kdrOptSet`, `dilation`, `translate`, domain predicates |
| Section 2 | `Papers/arxiv_2502_02925/SelfConsistency.lean` | Equivalence of self-consistent denoising `(2)` and variance maximization `(4)` (`selfConsistOptSet_eq_maxVarOptSet`), Lipschitz convex order (`convexOrder_iff_forall_lipschitz`), barycentric equivalence (`equivalence_relaxed_and_selfConsist`), $\mathcal{W}_p$/$\mathcal{W}_2$-compactness (`isCompact_convexOrderSublevel`), existence & vanishing-noise recovery (`exists_mem_maxVarOptSet`, `dist_le_sqrt_variance_sub_add_dist`), domain examples (`lipschitzCurveDomain`, `monotoneDomain`, `discreteDomain`, `fixedWeightDiscreteDomain`), instability counterexample (`counterexample_stability`), and relaxed stability (`relaxedOptSet_stability`) |
| Section 3 | `Papers/arxiv_2502_02925/KantorovichDominance.lean` | Translation invariance (`kdr_translate`, `kdr_iff_translate_neg_mean`), convex order implies KDR (`kdr_of_convexOrder`), centered discrepancy & $\mathcal{W}_2^2$ criteria (`kdrDiscrepancy_eq_of_centered`, `kdr_iff_discrepancy_nonneg`, `kdr_iff_w2Sq_le`, `kdr_iff_wiesel_at_self`), tail bound (`measure_norm_sq_ge_le_of_kdr`), weak precompactness & compact-$\Omega$ $\mathcal{W}_2$-compactness (`cor_Kan_order_compact`), spherical shell counterexamples (`not_convexOrder_sphereConvexComb_sphereMeasure_one`, `not_isCompact_kdrSublevel_sphereMeasure_one`), and 1D/2D non-transitivity (`kdr_not_transitive_dim_one`, `kdr_not_transitive_dim_two`) |
| Sections 4.0–4.3, Section 5 (Proposition 5.1), Supplement A | `Papers/arxiv_2502_02925/KantorovichOptimization.lean` | Existence & denoising (`exists_mem_kdrOptSet_of_isCompact`, `kdrOptSet_denoising_bound`), contraction approachability & $\mathcal{W}_2$-stability (`isApproachableFromInterior_of_isClosedUnderContractions`, `kdrOptSet_stability`), translation mean alignment (`kantorovich_same_mean`), conic-domain equivalence (`optimality_cone_inner_eq`, `optimality_cone_isCentered`, `kdrOptSet_eq_relaxedOptSet`), weak optimizer closedness (`kdrOptSet_mem_maxVarOptSet_of_isClosedUnderWeakOptimizers`, `kdrOptSet_mem_selfConsistOptSet_of_isClosedUnderWeakOptimizers`), bilinear unit-variance equivalence (`bilinear_form_of_mem_kdrOptSet`, `kdrCouplingOptSet_of_mem_bilinearOptSet`), and Kramkov–Xu comparison (`kramkov_cyclic_monotonicity`, `kramkovMuK_not_mem_selfConsistOptSet`) |
| Sections 4.2–4.3 domain remarks | `Papers/arxiv_2502_02925/DomainProperties.lean` | Cone and translation-invariance closure for `monotoneDomain`, `discreteDomain`, and `fixedWeightDiscreteDomain`, non-conicity of `lipschitzCurveDomain`, and weak optimizer closedness (`isClosedUnderWeakOptimizers_discreteDomain`, `isClosedUnderWeakOptimizers_fixedWeightDiscreteDomain`) yielding equivalence of `(2)`, `(4)`, `(5)`, and `(12)` on $\mathcal{D}^m$ and $\mathcal{D}^m_u$ |
| Section 4.4 — Subspace PCA | `Papers/arxiv_2502_02925/PrincipalComponents.lean` | Subspace PCA domains (`grassmannianSubspaces`, `pcaFixedSubspaceDomain`, `pcaSubspaceDomain`), orthogonal projection (`orthogonalProjW2`), characterization (`pcaSubspace_eq_orthogonalProjW2_of_mem_kdrOptSet`, Lemma 4.12), and equivalence with projected variance maximization (`mem_kdrOptSet_pcaSubspaceDomain_iff`) |
| Section 4.4 — Gaussian factor model | `Papers/arxiv_2502_02925/GaussianFactorDomain.lean` | Gaussian factor loading model (`linearGaussianLaw`, `noisyFactorLaw`), cone domain `(PCAD)` (`pcaGaussianDomain`), variance-bounded slice compactness (`isCompact_pcaGaussianDomain_inter_variance_le`, Lemma 4.14), and triviality of convex-order Gaussian denoising on bounded/finite-support data (`pcaGaussianDomain_inter_convexOrderSublevel_eq_singleton_of_bounded`) |
| Section 4.4 — Parameter & noise recovery | `Papers/arxiv_2502_02925/FactorRecovery.lean` | Parameter identifiability and convergence (`pcaGaussian_tendsto_parameters`, Lemma 4.15), unique population optimizer (`kdrOptSet_pcaGaussianDomain_noisyFactorLaw`), noise variance estimator (`pcaNoiseVarEstimator`), and consistent factor & noise recovery (`pcaGaussian_kdr_recovery`, Theorem 4.13) |
| Statement discrepancies (`## Formalization Notes`) | `Papers/arxiv_2502_02925/ErrataCounterexamples.lean` | Concrete 1D counterexamples on `W2Space 1` and sharp amended theorems for Section 4 Theorem 4.1(ii), Section 2 Proposition 2.5, and Section 4.1 Definition 4.2 / Theorem 4.5 |
| Root export | `Papers/arxiv_2502_02925.lean` | Re-exports all modules of `Papers.arxiv_2502_02925` |
