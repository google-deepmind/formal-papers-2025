# Formalization of *Kan Approximations of the Persistent Homology Transform* (`arXiv:2507.22816`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Shreya Arya and Justin Curry, *Kan Approximations of the Persistent Homology Transform* (`arXiv:2507.22816`), isolated inside `namespace Papers.arxiv_2507_22816`.

## Formalization Notes

The notes below record four mathematical discrepancies observed in compiled source file `arxiv-submission.tex` of Shreya Arya and Justin Curry, *Kan Approximations of the Persistent Homology Transform* (`arXiv:2507.22816`), together with the repaired Lean 4 statements and compiling counterexamples.

---

### 1. Boundary Conditions in the Geodesic Sublevel Nesting Converse (Section 2.7, Lemma 2.14)

- **Source location**: `arxiv-submission.tex`, Section 2.7, Lemma 2.14 (`\label{lem:d_g lipschitz converse}`, lines 445–448, `arXiv:2507.22816`).
- **Source statement**: For $M = \mathbb{D}^d$, any directions $v, w \in \mathbb{S}^{d-1}$, and any $\theta \in [-\pi, 0]$, the smallest angle $\phi$ in absolute value satisfying $M_{v, \cos \phi} \subseteq M_{w, \cos \theta}$ is stated to be $\phi = \theta - \arccos(v \cdot w)$.
- **Note**: Two boundary regimes require restriction:
  1. When $\theta < d_g(v, w) - \pi$ (e.g., $v = (1, 0)$, $w = (0, 1)$, $d_g(v, w) = \pi/2$, and $\theta = -2\pi/3$), $\theta - d_g(v, w) = -7\pi/6 \notin [-\pi, 0]$ and in fact **no** $\phi \in \mathbb{R}$ satisfies $(\mathbb{D}^2)_{v, \cos \phi} \subseteq (\mathbb{D}^2)_{w, \cos(-2\pi/3)}$ because $-v \in (\mathbb{D}^2)_{v, \cos \phi}$ for every $\phi$ whereas $(-v) \cdot w = 0 > \cos(-2\pi/3) = -1/2$.
  2. At $\theta = 0$ with $v \neq w$, $(\mathbb{D}^d)_{w, \cos 0} = \mathbb{D}^d$, so $\phi = 0 \in [-\pi, 0]$ already satisfies $(\mathbb{D}^d)_{v, \cos 0} \subseteq (\mathbb{D}^d)_{w, \cos 0}$ with strictly smaller absolute value $|0| = 0 < |0 - d_g(v, w)|$.
- **Lean formalization (`Papers/arxiv_2507_22816/SphereGeometry.lean`)**:
  - `unitClosedBall_heightSublevel_cos_subset_iff`: proves the exact equivalence $(\mathbb{D}^d)_{v, \cos \varphi} \subseteq (\mathbb{D}^d)_{w, \cos \theta} \iff \theta = 0 \lor \varphi + d_g(v, w) \le \theta$ for all $\varphi, \theta \in [-\pi, 0]$.
  - `geodesicSphereDist_converse_repaired`: proves the sharp minimal-$|\varphi|$ converse under $\theta < 0$ and $d_g(v, w) - \pi \le \theta$.
  - `not_exists_heightSublevel_cos_subset_neg_two_pi_div_three` and `exists_smaller_abs_phi_at_theta_zero`: compiling counterexamples on $\mathbb{D}^2$ witnessing both boundary cases.

---

### 2. Upper Domain Bound $\varepsilon \le \pi$ ($d_g(v, w) \le \pi/2$) in Angular-to-Euclidean Reparameterization (Appendix B.1, Lemma B.2 & Section 4.3, Lemma 4.10)

- **Source location**: `arxiv-submission.tex`, Appendix B.1, Lemma B.2 (`\label{lem:reparam_interleaving}`, lines 1098–1119), Section 4.3, Lemma 4.10 (`\label{lem:reparam_angular_stability}`, lines 902–906), and Appendix B.2 (`\label{app: lem chnage of coords stability proof}`, lines 1123–1133, `arXiv:2507.22816`).
- **Source statement**: Lemma B.2 asserts for arbitrary $\varepsilon \ge 0$ that an $\varepsilon$-interleaving between $U, V : \Theta \to \mathbf{Vect}$ ($\Theta = [-\pi, 0]$) reparameterizes via $t \mapsto -\arccos t$ to a $\delta$-interleaving on $\mathbb{I} = [-1, 1]$ with $\delta = 2\sin(\varepsilon / 2)$. Lemma 4.10 substitutes $\varepsilon_g = 2 d_g(v, w) \in [0, 2\pi]$ to obtain $\delta = 2\sin(d_g(v, w))$ for arbitrary $v, w \in \mathbb{S}^{d-1}$.
- **Note**: In the proof of Lemma B.2, for $\varepsilon > \pi$ the interval $[-\pi, -\varepsilon]$ is empty and $(-\varepsilon, 0] \cap [-\pi, 0] = [-\pi, 0]$ has infimum $-\pi$ rather than $-\varepsilon$, so $\sup_{\theta \in [-\pi, 0]} (\cos(T_\varepsilon(\theta)) - \cos \theta) = 1 - \cos(-\pi) = 2 > 2\sin(\varepsilon / 2)$. In Lemma 4.10, whenever $d_g(v, w) > \pi/2$, $2\sin(d_g(v, w)) < 2$ can underestimate the true $\mathbb{I}$-interleaving distance (even vanishing at antipodal directions $d_g(v, w) = \pi$).
- **Lean formalization (`Papers/arxiv_2507_22816/CappedInterleaving.lean` & `Papers/arxiv_2507_22816/GlobalAndReparamBounds.lean`)**:
  - `cos_cappedShift_sub_cos_le` & `CappedInterleaving.reparamToUnitHeight`: prove $\delta = 2\sin(\varepsilon/2)$ for $0 \le \varepsilon \le \pi$.
  - `cos_cappedShift_sub_cos_le_clamped` & `CappedInterleaving.reparamToUnitHeightClamped`: prove the unconditional clamped bound $\delta = 2\sin(\min(\varepsilon, \pi)/2)$ for all $\varepsilon \ge 0$.
  - `not_reparamToUnitHeight_two_pi` and `not_reparamToUnitHeight_three_pi_div_two`: explicit persistence-module counterexamples at $\varepsilon = 2\pi$ and $\varepsilon = 3\pi/2$.
  - `cappedInterleavingDist_reparamAngular_kan_le` & `cappedInterleavingDist_reparamClamped_kan_le`: prove $2\sin(d_g(v, w))$ for $d_g(v, w) \le \pi/2$ and $2\sin(\min(d_g(v, w), \pi/2))$ unconditionally.
  - `isEmpty_reparamAngular_interleaving_eastSingleton_westDir` ($d_g = \pi$, $2\sin d_g = 0$, true distance $2$) and `isEmpty_reparamAngular_interleaving_southEastSingleton_northWestDir` ($d_g = 3\pi/4$, $2\sin d_g = \sqrt{2} < 2$, true distance $2$): compiling geometric counterexamples on singletons in $\mathbb{D}^2$.

---

### 3. Sign of the Bipartite Coequalizer Matrix in Example 3.5 (Section 3.2)

- **Source location**: `arxiv-submission.tex`, Section 3.2, Example 3.5 (`\label{ex:disk_geod_left}`, lines 632–642, `arXiv:2507.22816`).
- **Source statement**: For the four-object cofinal subcategory $\mathcal{C}(e^{i\pi/2}, -\pi/6)$ with generators $L_1 = (v_1, -2\pi/3)$, $L_2 = (v_2, -2\pi/3)$ mapping identically into $H_1 = (v_1, -\pi/3)$ and $H_2 = (v_2, -\pi/3)$, the colimit presentation map $W : \Bbbk^2 \to \Bbbk^2$ is written in the standard basis as $\begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix}$.
- **Note**: Identifying the colimit of a bipartite diagram $L_1, L_2 \rightrightarrows H_1, H_2$ with identity transition maps on $\Bbbk$ requires quotienting $H_1 \oplus H_2$ by the differences $i_1(x) - i_2(x)$ for $x \in L_1$ and $x \in L_2$, giving the coequalizer matrix $\begin{bmatrix} 1 & 1 \\ -1 & -1 \end{bmatrix}$. Both matrices have rank $1$ and cokernel $\cong \Bbbk$, though over a field with $2 \neq 0$ the canonical cocone augmentation $[1, 1] : \Bbbk^2 \to \Bbbk$ annihilates $\begin{bmatrix} 1 & 1 \\ -1 & -1 \end{bmatrix}$ and does not annihilate $\begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix}$.
- **Lean formalization (`Papers/arxiv_2507_22816/RightAndCenterKanBarcodes.lean`)**:
  - `diskFourObjCoequalizerMatrix` ($\begin{bmatrix} 1 & 1 \\ -1 & -1 \end{bmatrix}$), `cokernelDiskFourObjCoequalizerIso`, and `colimitFourObjIsoCokernelCoequalizer`: construct the canonical colimit-to-cokernel isomorphism.
  - `diskFourObjPaperMatrix` ($\begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix}$), `cokernelDiskFourObjPaperWIso`, and `diskFourObjPaperW_comp_sum_ne_zero`: verify that the printed matrix also has cokernel $\cong \Bbbk$ while documenting the sign difference under `[1, 1]`.

---

### 4. Top-Cap Morphisms at $\sup X = 0$ in Right and Center Kan Extensions (Sections 3.1, 3.3 & 4.1)

- **Source location**: `arxiv-submission.tex`, Section 3.1 (lines 483–495), Section 3.3, Examples 3.8 & 3.9 (`\label{ex:right-Kan-disc}`, lines 709–728), and Section 4.1, Example 4.3 (`\label{ex:disc-direction-bound}`, lines 830–833, `arXiv:2507.22816`).
- **Source statement**: In Section 3.1, the capped space-time category $\mathbb{S}^{d-1}\mathbb{X}$ includes top-cap morphisms $(v, \alpha) \to (w, \sup \mathbb{X})$ for all $v, w \in \mathbb{S}^{d-1}$ and $\alpha \in \mathbb{X}$ so that Theorem 3.10 and Lemma 4.1 hold globally. In Examples 3.8, 3.9, and 4.3 ($M = \mathbb{D}^2$, $w = e^{i\pi/2}$, $\Theta = [-\pi, 0]$), the right and center Kan barcodes are computed from the strict geodesic cone condition $\beta + d_g(v, w) \le \alpha$ as $[-\pi, -\pi/6] \oplus (-\pi/2, -\pi/6]$ and $[-5\pi/6, -\pi/6]$, respectively.
- **Note**: Because $(w, \beta) \le (v_1, 0)$ holds in $\mathbb{S}^1\Theta$ for every $\beta \in [-\pi, 0]$ via the top cap $\sup \Theta = 0$, the future light cone in $\mathbb{S}^1\Theta$ is nonempty and connected for all $\beta \in [-\pi, 0]$, yielding $[-\pi, 0]$ for the capped right Kan extension and $[-5\pi/6, 0]$ for the capped center Kan extension (which also makes their capped $\Theta$-interleaving distances to $\mathrm{PHT}_0^\Theta(\mathbb{D}^2)(w) \cong [-\pi, 0]$ equal $0$ and $\pi/6$, whereas modules supported only on $[-\pi, -\pi/6]$ vanish at $\theta = 0$ and have capped interleaving distance $\top$ from $[-\pi, 0]$). Omitting the top-cap morphisms (`StrictSpaceTime`) recovers the exact barcodes $[-\pi, -\pi/6] \oplus (-\pi/2, -\pi/6]$ and $[-5\pi/6, -\pi/6]$.
- **Lean formalization (`Papers/arxiv_2507_22816/SpaceTimeKan.lean`, `Papers/arxiv_2507_22816/RightAndCenterKanBarcodes.lean`, & `Papers/arxiv_2507_22816/HexagonAndDirectionBenchmarks.lean`)**:
  - `StrictSpaceTime` vs `CappedSpaceTime`: formalizes both space-time categories side by side.
  - `strictRightKanPHTAngularDiskNorthIso` ($[-\pi, -\pi/6] \oplus (-\pi/2, -\pi/6]$) and `strictCenterKanPHTAngularDiskNorthIso` ($[-5\pi/6, -\pi/6]$) alongside `rightKanPHTAngularDiskNorthIso` ($[-\pi, 0]$) and `centerKanPHTAngularDiskNorthIso` ($[-5\pi/6, 0]$).
  - `cappedInterleavingDist_phtAngular_disk_north_leftKan_eq` ($= \pi/6$), `cappedInterleavingDist_phtAngular_disk_north_centerKan_eq` ($= \pi/6$), `cappedInterleavingDist_phtAngular_disk_north_rightKan_eq` ($= 0$), and `cappedInterleavingDist_phtAngular_disk_north_strictKan_eq_top` ($= \top$).

## Source & Attribution

- **Title**: *Kan Approximations of the Persistent Homology Transform*
- **Author(s)**: Shreya Arya, Justin Curry
- **Copyright**: Copyright © 2025 Shreya Arya, Justin Curry (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.22816 (`arXiv:2507.22816v1`); arXiv math.AT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.
- **Canonical carriers**:
  - Euclidean ambient space `Euclid d = EuclideanSpace ℝ (Fin d)` (`WithLp 2 (Fin d → ℝ)`), unit sphere `SphereDir d = Metric.sphere (0 : Euclid d) 1`, closed unit ball `unitClosedBall d = Metric.closedBall (0 : Euclid d) 1`, and dedicated geodesic metric copy `GeodesicSphere d`.
  - Geometric o-minimal structures `Real.OMinimalStructure` and `Real.semialgebraicOMinimalStructure` from `PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.{Basic,Semialgebraic}`.
  - Persistence modules `ℝ ⥤ ModuleCat.{u} 𝓀` and `↥X ⥤ ModuleCat.{u} 𝓀`, interleaving distance `CategoryTheory.interleavingDist`, and interval modules `CategoryTheory.intervalModule` from `PaperLib.AlgebraicTopology.MultiparameterPersistence.{Interleaving,IntervalModule}`.
  - Singular homology `(AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{u} 𝓀) n).obj (ModuleCat.of 𝓀 𝓀)`, degree-`0` augmentation `TopCat.singularHomology₀ε`, and height sublevel sets `heightSublevel` from `Mathlib` and `TauCeti`.
  - Pointwise left and right Kan extensions (`Functor.pointwiseLeftKanExtension`, `Functor.pointwiseRightKanExtension`), comma categories (`CostructuredArrow`, `StructuredArrow`), cofinality (`Functor.Final`), and center Kan extension via `Limits.image (leftToRightKanNatTrans L F)`.

## Module Map

1. **`Papers/arxiv_2507_22816.lean`** — Top-level entry module re-exporting all submodules below.
2. **`Papers/arxiv_2507_22816/SphereGeometry.lean`** — Constructible sets $\mathcal{CS}(\mathbb{R}^d)$ (`Definition 2.1`), Euclidean and geodesic metrics on $\mathbb{S}^{d-1}$, directional height sublevel nesting (`Lemmas 2.12, 2.13, B.1`), exact sublevel inclusion on $\mathbb{D}^d$, and repaired converse (`Lemma 2.14`).
3. **`Papers/arxiv_2507_22816/CappedInterleaving.lean`** — Persistence modules over $\mathbb{R}$ and capped intervals $X \subseteq \mathbb{R}$ (`Definitions 2.2–2.4`), capped interleaving distance, coordinate reparameterization `cos : Θ ≃o 𝕀` (`Remark 2.8`, `Lemma B.2`), and pointwise left/right/center Kan extensions and cofinality (`Appendix A`).
4. **`Papers/arxiv_2507_22816/SpaceTimeKan.lean`** — Persistent Homology Transform in $\mathbb{R}$, $\mathbb{I} = [-1, 1]$, and $\Theta = [-\pi, 0]$ coordinates (`Definitions 2.5, 2.7`), PHT interleaving distance (`Definition 2.9`), unbounded/capped/strict metric space-time categories (`Theorem 3.1`, `Lemma 3.2`, `Proposition 3.3`, `Corollary 3.4`), past and future light cones (`Remark 3.7`), and the Lipschitz Extension Theorem (`Theorem 3.10`).
5. **`Papers/arxiv_2507_22816/DiskExamples.lean`** — Singular homology of empty and convex sublevels, $\mathbb{D}^2$ interval-module barcodes, six-direction sample $A_6$, Hausdorff distance $d_H(A_6, \mathbb{S}^1) = \pi/6$ (`Example 4.8`), interval-proportion comparison (`Example 4.9`), and cofinal light-cone subcategories at $(e^{i\pi/2}, -\pi/6)$ (`Example 3.5`) and $(e^{i\pi/2}, -2\pi/3)$ (`Example 3.6`).
6. **`Papers/arxiv_2507_22816/DiskBarcodes.lean`** — Full left Kan barcode decomposition $[-5\pi/6, 0] \oplus [-5\pi/6, -\pi/2)$ of $\mathrm{PHT}_0^\Theta(\mathbb{D}^2)$ at $w = e^{i\pi/2}$ (`Example 3.9`).
7. **`Papers/arxiv_2507_22816/RightAndCenterKanBarcodes.lean`** — Bipartite $2 \times 2$ cokernel analysis at $(e^{i\pi/2}, -\pi/6)$ (`Example 3.5`) and strict and capped right and center Kan decompositions of $\mathrm{PHT}_0^\Theta(\mathbb{D}^2)$ (`Examples 3.8, 3.9`).
8. **`Papers/arxiv_2507_22816/HexagonAndDirectionBenchmarks.lean`** — Regular hexagon $\widehat{M}$ realization of the center Kan extension (`Example 3.9`) and exact $\pi/6 < 2\pi/6$ and $2\sqrt{2 - \sqrt{3}}$ direction-wise disk benchmarks (`Examples 4.3, 4.4`).
9. **`Papers/arxiv_2507_22816/DirectionErrorBounds.lean`** — Direction-wise $2 d_2(v, w)$ and $2 d_g(v, w)$ interleaving bounds for left, center, and right Kan extensions (`Lemma 4.1`).
10. **`Papers/arxiv_2507_22816/GlobalAndReparamBounds.lean`** — Global $2 d_H(A, \mathbb{S}^{d-1})$ Hausdorff stability bounds (`Theorem 4.6`), repaired acute and clamped reparameterized angular stability bounds (`Lemma 4.10`, `Remark 4.11`), and singleton tightness/counterexample benchmarks (`Example 4.5`).
11. **`Papers/arxiv_2507_22816/DiscreteSpaceTimeBounds.lean`** — Doubly discrete space-time category $\mathbb{A}\mathbb{T} = A \times (X \cap T)$, $2\varepsilon_A + \varepsilon_T$ stability (`Theorem 4.12`), and concrete joint non-vacuity realization on $\mathbb{D}^2$.
