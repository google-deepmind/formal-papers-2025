# Raimi's Theorem for Manifolds with Circle Symmetry

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dung The Tran, *"Raimi's theorem for manifolds with circle symmetry"* (`arXiv:2512.08676v2`).

## Formalization Notes

The following discrepancies and formalization conventions were identified when formalizing Dung The Tran, *"Raimi's theorem for manifolds with circle symmetry"* (`Raimi_s_theorem__1_.tex`, `arXiv:2512.08676v2`):

### 1. Bimeasurability of $\Phi$ in Theorem 2.1 (Section 2)

- **Source location**: Section 2 (Theorem 2.1, lines 239–280 and proof lines 284–288 of `Raimi_s_theorem__1_.tex`, `arXiv:2512.08676v2`).
- **Note**: Theorem 2.1 assumes arbitrary probability spaces $(X, \mu)$ and $(Y, \nu)$ and states only that $\Phi : C \times Y \to X \setminus N$ is a *measurable bijection*, without assuming that $\Phi^{-1}$ is measurable (bimeasurable equivalence) or restricting to standard Borel spaces (where Lusin–Souslin yields measurability of $\Phi^{-1}$). Under only measurability and bijectivity of $\Phi$, forward images $\Phi(E_i^C \times Y)$ of Borel sets $E_i^C \subset C$ need not be measurable in $X$, even when the circle action satisfies the group action laws, is jointly measurable and measure-preserving, $\Phi$ is equivariant, and product disintegration holds.
- **Lean counterexample**: `Papers.arxiv_2512_08676.not_measurable_raimi_lift_of_measurable_bijection` (in [`CircleBundle.lean`](Papers/arxiv_2512_08676/CircleBundle.lean)), taking $X = \mathbb{R}/\mathbb{Z}$ with the coarse $\sigma$-algebra pulled back along $\theta \mapsto 2\theta$, the restricted Haar probability measure, $Y = \{\star\}$ with Dirac measure, $N = \emptyset$, and $\Phi(\theta, \star) = \theta$. Every hypothesis of Theorem 2.1 holds (including joint measurability and measure preservation of the circle action), yet the lifted set $\Phi(E_1^C \times Y)$ fails to be measurable in $X$.
- **Formalized statement**: `Papers.arxiv_2512_08676.general_circle_bundle_raimi` and `Papers.arxiv_2512_08676.general_circle_bundle_raimi_of_equivariant` assume a measurable equivalence `Φ : AddCircle (1 : ℝ) × Y ≃ᵐ {x : X // x ∉ N}`.

### 2. Positive base volume $\mathrm{vol}_{n-2}(\Omega) > 0$ in Theorem 1.4 (Sections 1 & 5)

- **Source location**: Section 1 (Theorem 1.4, lines 177–198) and Section 5 (lines 700–800 of `Raimi_s_theorem__1_.tex`, `arXiv:2512.08676v2`).
- **Note**: Theorem 1.4 assumes $n \ge 3$, $R > 0$, and $\Omega \subset \mathbb{R}^{n-2}$ is a bounded Borel set, without requiring $\Omega$ to have strictly positive $(n - 2)$-dimensional Lebesgue measure. When $\mathrm{vol}_{n-2}(\Omega) = 0$ — even for nonempty compact bounded Borel sets such as the singleton $\Omega = \{0\} \subset \mathbb{R}^{n-2}$ — the $(n - 1)$-dimensional Euclidean Hausdorff measure of $\mathcal{C}_{R,\Omega} \subset \mathbb{R}^n$ vanishes because $\mathcal{C}_{R,\{0\}}$ is a $1$-dimensional circle of radius $R$ in $\mathbb{R}^n$ ($n \ge 3$). Consequently, no scalar multiple of $(n - 1)$-dimensional Euclidean Hausdorff measure normalizes to a probability measure on $\mathcal{C}_{R,\{0\}}$.
- **Lean counterexample**: `Papers.arxiv_2512_08676.not_pos_euclideanHausdorffMeasure_cylindricalSurface_singleton` (in [`Cylinder.lean`](Papers/arxiv_2512_08676/Cylinder.lean)), proving for all $n \ge 3$ and $R > 0$ that $\Omega = \{0\} \subset \mathbb{R}^{n-2}$ is nonempty, Borel measurable, and bounded, yet $\mu_{\mathrm{HE}}^{n-1}(\mathcal{C}_{R,\{0\}}) = 0$, no rescaling $c \cdot \mu_{\mathrm{HE}}^{n-1}$ yields a probability measure on $\mathcal{C}_{R,\{0\}}$, and `cylinderSurfaceMeasure hn R {0}` is the zero measure admitting no Raimi partition.
- **Formalized statement**: `Papers.arxiv_2512_08676.cylinder_raimi` adds the hypothesis `(hΩ_pos : 0 < volume Ω)`.

### Additional Notes

- **arXiv version**: Formalized against `arXiv:2512.08676v2` (submitted 2026-05-10, updated 2026-05-12).
- In Theorem 1.3, the defining condition $0 < |x'| \le R$ presupposes the standing radius assumption `0 < R`, made explicit as `(hR : 0 < R)` in `Papers.arxiv_2512_08676.power_surface_raimi`.
- Theorems 1.2–1.4 implicitly inherit $r, t \ge 2$ from Theorem 1.1 and Section 1 (`r` pieces and `t`-set covers); the formalized theorems generalize this to `MeasureTheory.IsRaimiPartition` for every `1 ≤ r` (covering all `1 ≤ t` simultaneously).
- In `Papers.arxiv_2512_08676.general_circle_bundle_raimi`, product disintegration against a probability measure `ν` and `AddCircle.haarAddCircle` already implies `[IsProbabilityMeasure μ]` (`Papers.arxiv_2512_08676.isProbabilityMeasure_of_circleBundle_disint`), `μ N = 0`, and measure preservation, so those redundant hypotheses are omitted (`general_circle_bundle_raimi_of_equivariant` derives product disintegration from them).

## Source & Attribution

- **Title**: *Raimi's theorem for manifolds with circle symmetry*
- **Author(s)**: Dung The Tran
- **Copyright**: Copyright © 2026 Dung The Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.08676 (`arXiv:2512.08676v2`; arXiv math.CO, submitted 2026-05-10, updated 2026-05-12)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2512_08676.lean` and `Papers/arxiv_2512_08676/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero `sorry`s**, **zero external axioms**, and **zero open-conjecture hypotheses**.
- Covers every theorem and section proof in Sections 1–5 of `arXiv:2512.08676v2`:
  - **Theorem 1.1** (circle Raimi theorem): proved under standard Lean axioms via the explicit dyadic-annulus construction (`MeasureTheory.circleRaimiSet`, `MeasureTheory.isRaimiPartition_circleRaimiSet`, and `Papers.arxiv_2512_08676.kkt_circle_raimi`) and Mathlib's Lebesgue density theorem.
  - **Theorem 2.1** (general circle-bundle lifting): formalized with a bimeasurable trivialization `Φ : AddCircle (1 : ℝ) × Y ≃ᵐ {x : X // x ∉ N}` (`Papers.arxiv_2512_08676.general_circle_bundle_raimi` and `Papers.arxiv_2512_08676.general_circle_bundle_raimi_of_equivariant`; see [Formalization Notes](#formalization-notes) for the counterexample showing that measurability of `Φ⁻¹` is necessary in general probability spaces).
  - **Theorem 1.2** (unit spheres $\mathbb{S}^{n-1}$): formalized for $n \ge 3$ on `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` with `TauCeti.Probability.uniformSphereMeasure` (proved equal to normalized `(n - 1)`-dimensional Euclidean Hausdorff measure `μHE[n - 1]`) in `Papers.arxiv_2512_08676.sphere_raimi`.
  - **Theorem 1.3** (rotational power surfaces $\mathcal{S}_{k,R}$): formalized for $n \ge 3$, $k > 0$, and $R > 0$ on `Papers.arxiv_2512_08676.powerSurface hn k R` with normalized `μHE[n - 1]` (`Papers.arxiv_2512_08676.power_surface_raimi`), including explicit specializations to the cone ($k = 1$, `cone_raimi`) and paraboloid ($k = 2$, `paraboloid_raimi`).
  - **Theorem 1.4** (cylindrical surfaces $\mathcal{C}_{R,\Omega}$): formalized for $n \ge 3$, $R > 0$, and bounded Borel $\Omega \subset \mathbb{R}^{n-2}$ of positive volume (`0 < volume Ω`), equipped with normalized `μHE[n - 1]` (`Papers.arxiv_2512_08676.cylinder_raimi`; see [Formalization Notes](#formalization-notes) for the singleton base counterexample when `volume Ω = 0`).
- Section 1 (lines 220–222) also poses an open question on compact hyperbolic surfaces lacking circle actions; this is noted as an open question in the preprint and makes no theorem claim.

## Module Map

All declarations in `Papers/arxiv_2512_08676/*.lean` reside inside `namespace Papers.arxiv_2512_08676`.

| Source section / statement | Lean module | Main declarations |
|:--- |:--- |:--- |
| Equation (1.1) (Sec. 1) | [`CircleAction.lean`](Papers/arxiv_2512_08676/CircleAction.lean), [`EuclideanSplit.lean`](Papers/arxiv_2512_08676/EuclideanSplit.lean) | `circleSO2`, `planeRotationSO`, `planeRotation`, `planeFirstTwo`, `planeTail`, `splitTwoEquiv`, `planeInit` |
| Polar & snoc coordinates (Secs. 3–5) | [`CirclePolar.lean`](Papers/arxiv_2512_08676/CirclePolar.lean) | `addCircleHomeomorphSphereTwo`, `cylindricalPolarHomeomorph`, `snocRealEquiv` |
| Theorem 1.1, Theorem 2.1 (Secs. 1–2) | [`CircleDisintegration.lean`](Papers/arxiv_2512_08676/CircleDisintegration.lean), [`CircleBundle.lean`](Papers/arxiv_2512_08676/CircleBundle.lean) | `prod_eq_haarAddCircle_prod_of_vadd_invariant`, `isProbabilityMeasure_of_circleBundle_disint`, `integral_eq_haarAddCircle_prod_of_equivariant`, `kkt_circle_raimi`, `circleBundleLiftPartition`, `general_circle_bundle_raimi`, `general_circle_bundle_raimi_of_equivariant`, `not_measurable_raimi_lift_of_measurable_bijection` |
| Theorem 1.2, Section 3 (Secs. 1, 3) | [`Sphere.lean`](Papers/arxiv_2512_08676/Sphere.lean) | `spherePlaneRotation`, `sphereAxisSet`, `sphereTrivialization`, `sphereBaseMeasure`, `integral_sphere_eq_disintegration`, `sphere_raimi`, `sphere_fin_three_raimi_two` |
| Theorem 1.3, Section 4 (Secs. 1, 4) | [`PowerSurfaceMeasure.lean`](Papers/arxiv_2512_08676/PowerSurfaceMeasure.lean), [`PowerSurface.lean`](Papers/arxiv_2512_08676/PowerSurface.lean) | `powerSurface`, `powerSurfaceMeasure`, `powerSurfaceRotation`, `powerSurfaceAxisSet`, `powerSurfaceBase`, `powerSurfaceTrivialization`, `integral_powerSurface_eq_disintegration`, `power_surface_raimi`, `cone_raimi`, `paraboloid_raimi`, `power_surface_fin_three_raimi_two` |
| Theorem 1.4, Section 5 (Secs. 1, 5) | [`CylinderMeasure.lean`](Papers/arxiv_2512_08676/CylinderMeasure.lean), [`Cylinder.lean`](Papers/arxiv_2512_08676/Cylinder.lean) | `cylindricalSurface`, `cylinderSurfaceMeasure`, `cylinderRotation`, `cylinderTrivialization`, `integral_cylinder_eq_disintegration`, `cylinder_raimi`, `cylinder_fin_three_raimi_two`, `not_pos_euclideanHausdorffMeasure_cylindricalSurface_singleton` |
| Umbrella export | [`../arxiv_2512_08676.lean`](Papers/arxiv_2512_08676/) | Re-exports all modules above |
