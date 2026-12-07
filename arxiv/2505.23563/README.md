# On the Gromov–Hausdorff Distance Between the Cloud of Bounded Metric Spaces and a Cloud with Nontrivial Stabilizer

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of B. A. Nesterov, *On the Gromov–Hausdorff distance between the cloud of
bounded metric spaces and a cloud with nontrivial stabilizer* (`arXiv:2505.23563v1`,
`arXiv:2505.23563v1`, 2025-05-29).

## Source & Attribution

- **Title**: *On the Gromov-Hausdorff distance between the cloud of bounded metric spaces and a cloud with nontrivial stabilizer*
- **Author(s)**: B. A. Nesterov
- **Copyright**: Copyright © 2025 B. A. Nesterov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.23563 (`arXiv:2505.23563v1`, version `arXiv:2505.23563v1`, 2025-05-29); arXiv math.MG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, corollaries, and concrete stabilizer benchmarks in
Sections 2–6 of `arXiv:2505.23563v1` are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproven hypotheses:

- **Universe-polymorphic cloud geometry**: Nonempty metric spaces in `Type u` up to zero
  Gromov–Hausdorff distance form `Metric.GHZeroClass.{u} : Type (u + 1)`, and each equivalence
  class at finite Gromov–Hausdorff distance from a reference space `X₀ : Type u` forms a complete
  metric space `Metric.GHCloud.{u} X₀ : Type (u + 1)` (with the cloud of bounded metric spaces
  $[\Delta_1]$ modeled as `Metric.BoundedGHCloud.{u}`). Proper-class size relative to `Type u` is
  modeled via `¬ Small.{u} (Metric.GHCloud.{u} X₀)`, and correspondences and Gromov–Hausdorff
  distances between clouds are directly `Metric.IsCorrespondence`, `Metric.edistortion`,
  `Metric.distortion`, `Metric.correspondenceEGHDist`, and `Metric.realizationEGHDist` on
  `Metric.GHCloud.{u} X₀` and `Metric.GHCloud.{u} Y₀`.
- **Stabilizers and unique cloud centers**: Positive homotheties `Metric.GHCloud.scale` induce the
  multiplicative stabilizer subgroup `Metric.GHCloud.stabilizer X₀ : Subgroup ℝ≥0ˣ`, the isometric
  dilation action `Metric.GHCloud.stabilizerAct`, and — via Banach contraction on the complete
  space `Metric.GHCloud.{u} X₀` — the unique cloud center `Metric.GHCloud.center` whenever
  `Metric.GHCloud.stabilizer X₀ ≠ ⊥`.
- **Concrete stabilizer examples**: In addition to $\mathrm{St}([\Delta_1]) = \mathbb{R}_+$ and
  $\mathrm{St}([\mathbb{R}]) = \mathbb{R}_+$, both nontrivial stabilizer benchmarks from Section 2
  are proved in full generality: $\mathrm{St}([X_q]) = \{1\}$ for
  $X_q = \{q^{\phi(n)} : n \in \mathbb{N}\}$ with $q > 1$ and
  $\phi(n + 1) - \phi(n) \to +\infty$, and $\mathrm{St}([X_p]) = \{p^n : n \in \mathbb{Z}\}$ for
  $X_p = \{p^n : n \in \mathbb{Z}\}$ ($p > 1$, in particular prime $p$).
- **Center image theorem and infinite inter-cloud distance**: Under any correspondence of finite
  distortion $\varepsilon$ between $[\Delta_1]$ and a cloud $[M]$ with nontrivial stabilizer and
  center $C$, every image $Y \in R([\Delta_1])$ satisfies $|Y, C| \le 2\varepsilon$. Combined with
  the $0$-or-$\infty$ dichotomy for clouds with intersecting stabilizers and the failure of the
  basepoint ultrametric inequality in $[\mathbb{R}]$ witnessed by $\mathbb{Z}$ and
  $\widetilde{\mathbb{R}} = (\mathbb{R} \times \{0\}) \cup \{(0, 1)\} \subseteq \mathbb{R}^2_{\ell^1}$
  ($|\mathbb{Z}, \mathbb{R}| = |\widetilde{\mathbb{R}}, \mathbb{R}| = 1/2$ while
  $|\mathbb{Z}, \widetilde{\mathbb{R}}| \ge 2/3 > 1/2$), this yields
  $|[\Delta_1], [Z]| = \infty$ under Theorem 6.2 and in particular $|[\Delta_1], [\mathbb{R}]| = \infty$.

## Section-to-Module Mapping

| Paper Section | Module | Key Declarations (`namespace Papers.arxiv_2505_23563` & `Metric`) |
|:--- |:--- |:--- |
| Reused Gromov–Hausdorff cloud infrastructure | `PaperLib.Geometry.Metric.GromovHausdorffCloud` | `Metric.GHCloud`, `Metric.BoundedGHCloud`, `Metric.SimplexAttach`, `Metric.GHCloud.not_small`, `Metric.GHCloud.instCompleteSpace`, `Metric.GHCloud.scale`, `Metric.GHCloud.stabilizer`, `Metric.GHCloud.stabilizerAct`, `Metric.GHCloud.IsCenter`, `Metric.GHCloud.existsUnique_isCenter`, `Metric.GHCloud.center` |
| §2 Preliminaries & §3 Cloud cardinality | `Papers/arxiv_2505_23563/Preliminaries.lean` | `remOneCloud`, `expGapSet`, `stabilizer_expGapSet`, `geomZSet`, `stabilizer_geomZSet`, `stabilizer_geomZSet_of_prime`, `centerLemma`, `remBoundedHomothetyDist`, `remUltraMetric`, `bddAbove_of_small_cardinal`, `colCardinal`, `exists_cloud_rep_cardinal_ge`, `ghCloud_not_small`, `cardinal_ghCloud_eq`, `nonempty_equiv_ghCloud`, `nonempty_isCorrespondence_ghCloud`, `ghCloud_correspondenceEGHDist_eq` |
| §4 Center image theorem | `Papers/arxiv_2505_23563/CenterImage.lean` | `lemDiamImage`, `lemDiamImage_diam`, `corDiamImage`, `dist_center_le_mul_distortion_of_mem_stabilizer`, `thrmCenterImage`, `thrmCenterImage_center`, `thrmCenterImage_basepoint`, `edist_center_le_two_mul_edistortion` |
| §5 Cloud of the real line and the non-ultrametric inequality | `Papers/arxiv_2505_23563/RealCloud.lean` | `lemmaDiamDist`, `TildeReal`, `correspondenceEGHDist_int_real`, `correspondenceEGHDist_tildeReal_real`, `two_thirds_le_correspondenceEGHDist_int_tildeReal`, `thrmRUltraMetric`, `thrmRUltraMetric_realization`, `intCloud`, `tildeRealCloud`, `non_ultrametric_realCloud`, `non_ultrametric_realULiftCloud` |
| §6 Gromov–Hausdorff distance between clouds | `Papers/arxiv_2505_23563/CloudDistance.lean` | `scaleIsometryEquiv`, `stabilizerActIsometryEquiv`, `correspondenceEGHDist_ghCloud_scaledMetric`, `lemmaDist`, `div_four_le_distortion_of_max_dist_le`, `thrmDist_of_isCenter`, `thrmDist`, `correspondenceEGHDist_boundedGHCloud_realCloud`, `correspondenceEGHDist_boundedGHCloud_uliftRealCloud` |
| Paper umbrella | `Papers/arxiv_2505_23563.lean` | Re-exports all paper modules |
