# Geodesic in the Gromov–Hausdorff Class for Which the Real Line Is an Interior Point

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ivan N. Mikhailov**, *Geodesic in the Gromov–Hausdorff class for which the real line is an interior point* (`arXiv:2510.22707v1`).

## Formalization Notes

# Source Formalization Notes — `arXiv:2510.22707v1`

**Paper:** *Geodesic in the Gromov–Hausdorff class for which the real line is an interior point*
**Author:** Ivan N. Mikhailov (`arXiv:2510.22707v1`, 26 October 2025)

All main results in Section 3 of `arXiv:2510.22707v1` (Lemmas 1–5 and the Main Theorem) hold as stated. One background citation in Section 2.2 contains two minor formula discrepancies noted below.

---

## Source & Attribution

- **Title:** Geodesic in the Gromov–Hausdorff class for which the real line is an interior point
- **Author / Creator:** Ivan N. Mikhailov
- **Source:** `arXiv:2510.22707v1` (26 October 2025, `math.MG`), https://arxiv.org/abs/2510.22707
- **Copyright:** Copyright © 2025 Ivan N. Mikhailov. Retained under the license below.
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties:** Provided without warranties of any kind, pursuant to the disclaimer of warranties in Section 5 of CC BY 4.0.
- **Modification / Adaptation Notice:** The Lean 4 modules (`Papers/arxiv_2510_22707.lean`, `Papers/arxiv_2510_22707/Preliminaries.lean`, `Papers/arxiv_2510_22707/GeodesicConstructions.lean`, `Papers/arxiv_2510_22707/SegmentGraph.lean`, `Papers/arxiv_2510_22707/MainTheorem.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint `arXiv:2510.22707v1`.
- **Non-Endorsement:** Nothing in this formalization constitutes or implies endorsement by the original author or licensor.

## Mathematical Scope & Verification Summary

In the cloud $[\Delta_1]$ of bounded metric spaces, the basepoint-ultrametric bound $d_{\mathrm{GH}}(X, Y) \le \frac{1}{2}\max\{\mathrm{diam}(X), \mathrm{diam}(Y)\}$ prevents the one-point space $\Delta_1$ from lying in the interior of a geodesic. Mikhailov (`arXiv:2510.22707v1`) shows that the unbounded cloud $[\mathbb{R}]$ of the Euclidean line behaves differently: for every bounded path-connected metric space $X$ of diameter $1$ and every $0 < \delta < \frac{1}{2}$, gluing the periodic integer interval thickenings
$$\mathbb{Z}_t = \bigcup_{n \in \mathbb{Z}} [n - t, n + t] \subset \mathbb{R}, \qquad t \in \Bigl[\frac{1}{2} - \delta,\, \frac{1}{2}\Bigr],$$
to the $\ell^1$-stabilized product spaces
$$\mathbb{R}_d = \mathbb{R} \times_{\ell^1} (dX), \qquad d \in [0, \delta],$$
at $\mathbb{Z}_{1/2} = \mathbb{R} \simeq \mathbb{R}_0$ yields a shortest (unit-speed geodesic) curve in the Gromov–Hausdorff cloud of $\mathbb{R}$ for which $[\mathbb{R}]$ is an interior point.

Every definition, proposition, theorem, corollary, and lemma of `arXiv:2510.22707v1` (both the preliminaries in Section 2 and the main construction in Section 3) is formalized strictly inside `namespace Papers.arxiv_2510_22707` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or conditional hypotheses.

## Section-to-Module Mapping

| Paper Section (`arXiv:2510.22707v1`) | Lean Module(s) | Key Formalized Results |
|:--- |:--- |:--- |
| Section 1 — Introduction | `Papers/arxiv_2510_22707/Preliminaries.lean`, `PaperLib/Geometry/Metric/GromovHausdorffCloud/Cloud.lean` | Motivational background and ultrametric interior obstruction at $\Delta_1$ (`Papers.arxiv_2510_22707.boundedCloud_not_isGeodesicSegment_basepoint_interior`, `Papers.arxiv_2510_22707.realizationEGHDist_punit_eq_zero_or_eq_zero_of_add_eq`). |
| Section 2.1 — Hausdorff and Gromov–Hausdorff distances | `Papers/arxiv_2510_22707/Preliminaries.lean` (building on `PaperLib/Geometry/Metric/GromovHausdorffCloud/Basic.lean`) | Open-neighborhood Hausdorff distance (`Papers.arxiv_2510_22707.hausdorffDist_eq_sInf_thickening`), isometric realizations (`Metric.GHRealization`), realization-based extended Gromov–Hausdorff distance (`Metric.realizationEGHDist`), non-empty relations (`Papers.arxiv_2510_22707.nonemptyRelations`), correspondences (`Papers.arxiv_2510_22707.correspondences`), and Proposition 1 (`Papers.arxiv_2510_22707.two_mul_realizationEGHDist_eq_iInf_correspondences`, `Papers.arxiv_2510_22707.two_mul_toReal_realizationEGHDist_eq_sInf_distortion`). |
| Section 2.2 — Clouds (Pseudometric & Bounded Cloud) | `Papers/arxiv_2510_22707/Preliminaries.lean` (building on `PaperLib/Geometry/Metric/GromovHausdorffCloud/{Basic,Cloud}.lean`) | Generalized pseudometric properties and non-isometric/infinite-distance witnesses (Theorem 1), Gromov–Hausdorff clouds (`Metric.GHCloud`, `Metric.BoundedGHCloud`), bounded-cloud diameter bounds, homothety continuity, contraction, and geodesic rays (Theorem 2). |
| Section 2.2 — Clouds (Geodesic Constructions) | `Papers/arxiv_2510_22707/GeodesicConstructions.lean` (building on `PaperLib/Geometry/Metric/GromovHausdorffCloud/{Cloud,HausdorffGeodesic}.lean`) | $\ell^1$-stabilized geodesic rays $\mathbb{R} \times_{\ell^1} (tX)$ with exact distance $\frac{\lvert t_1 - t_2 \rvert}{2}\,\mathrm{diam}(X)$ and standing-assumption counterexamples (Theorem 3), canonical Hausdorff geodesics in proper geodesic spaces (Theorem 4: `Papers.arxiv_2510_22707.nonempty_canonicalHausdorffGeodesic`, `Papers.arxiv_2510_22707.isometry_canonicalHausdorffGeodesicCloseds`, `Papers.arxiv_2510_22707.eVariationOn_canonicalHausdorffGeodesicCloseds`), and shortest Gromov–Hausdorff geodesics from closed subsets $X \subseteq \mathbb{R}$ to $\mathbb{R}$ (Corollary 1: `Papers.arxiv_2510_22707.canonicalHausdorffRealCloudCurve`, `Papers.arxiv_2510_22707.isGeodesicSegment_canonicalHausdorffRealCloudCurve`). |
| Section 3 — Main theorem (Branch Distances & Segment Graph) | `Papers/arxiv_2510_22707/SegmentGraph.lean` | Periodic thickenings $\mathbb{Z}_t$ (`Metric.intIntervalUnion`) and $\ell^1$-products $\mathbb{R}_d$ (`Papers.arxiv_2510_22707.realProdSpace`), branch distances (Lemmas 1 and 2), correspondence segment graph $G$ on $\mathbb{Z}$ (`Papers.arxiv_2510_22707.intSegmentGraph`), connectedness (Lemma 4, `Papers.arxiv_2510_22707.connected_intSegmentGraph`), step-$1$ adjacency (`Papers.arxiv_2510_22707.adj_intSegmentGraph_iff`), and fiber surjectivity (Lemma 5, `Papers.arxiv_2510_22707.nonempty_segmentRelImage_inter_fiber`). |
| Section 3 — Main theorem (Cross-Branch Formula & Glued Geodesic) | `Papers/arxiv_2510_22707/MainTheorem.lean` | Cross-branch identity $d_{\mathrm{GH}}(\mathbb{Z}_t, \mathbb{R}_d) = \frac{d}{2} + \frac{1}{2} - t$ (Lemma 3, `Papers.arxiv_2510_22707.toReal_realizationEGHDist_intIntervalUnion_realProdSpace`), glued shortest geodesic through $[\mathbb{R}]$ (`Papers.arxiv_2510_22707.gluedGeodesicThroughReal`, `Papers.arxiv_2510_22707.isometry_gluedGeodesicThroughReal`, `Papers.arxiv_2510_22707.isGeodesicSegment_reparam_gluedGeodesicThroughReal`), and unconditional instantiation on $X = [0, 1]$, $\delta = \frac{1}{4}$ (`Papers.arxiv_2510_22707.exists_geodesic_through_real_interior`). |
| Paper umbrella | `Papers/arxiv_2510_22707.lean` | Public re-export of `Preliminaries`, `GeodesicConstructions`, `SegmentGraph`, and `MainTheorem`. |

## Source Formalization Notes

All results in Section 3 hold verbatim as stated in `arXiv:2510.22707v1`. In Section 2.2, Theorem 3 displays $\frac{\lvert t_1 - t_2 \rvert}{2}$ without the factor $\mathrm{diam}(X)$ and writes an $\ell^2$ subscript in the second factor; `Papers/arxiv_2510_22707/GeodesicConstructions.lean` proves both the sharp general formula $\frac{\lvert t_1 - t_2 \rvert}{2}\,\mathrm{diam}(X)$ (which reduces to $\frac{\lvert t_1 - t_2 \rvert}{2}$ under Section 3's assumption $\mathrm{diam}(X) = 1$) and concrete counterexamples on $[0, 2]$ and $[0, 1]$. Details are documented in `## Formalization Notes`.

## 1. Section 2.2, Theorem 3 (`\label{cor: simpleboundedgeodesicR}`, `GeodesicR_ArXiv.tex`, lines 237–239)

### Compiled source statement (`arXiv:2510.22707v1`)

> For an arbitrary bounded metric space $X$, a curve $\mathbb{R}\times_{\ell^1}(tX) \colon t \in [0, +\infty)$ is a geodesic in the Gromov–Hausdorff class such that
> $$d_{GH}\bigl(\mathbb{R}\times_{\ell^1}(t_1 X),\, \mathbb{R}\times_{\ell^2}(t_2 X)\bigr) = \frac{|t_1 - t_2|}{2}.$$

### Discrepancy analysis

1. **Omitted $\mathrm{diam}(X)$ factor on the right-hand side.** For a general nonempty bounded metric space $X$, rescaling $X$ by $c > 0$ identifies $t(cX) = (ct)X$, so the Gromov–Hausdorff distance between $\mathbb{R} \times_{\ell^1} (t_1 X)$ and $\mathbb{R} \times_{\ell^1} (t_2 X)$ scales linearly with $\mathrm{diam}(X)$ and equals $\frac{|t_1 - t_2|}{2}\,\mathrm{diam}(X)$ rather than $\frac{|t_1 - t_2|}{2}$ (unless $\mathrm{diam}(X) = 1$). For instance, on the nonempty compact path-connected bounded metric space $X = [0, 2] \subset \mathbb{R}$ ($\mathrm{diam}(X) = 2$) at $t_1 = 0$, $t_2 = 1$, one has $d_{GH}(\mathbb{R} \times_{\ell^1} (0 \cdot X), \mathbb{R} \times_{\ell^1} (1 \cdot X)) = 1 \neq \frac{1}{2}$ (and when $\mathrm{diam}(X) = 0$, e.g. a one-point space, the distance vanishes identically).
2. **Typographical $\ell^2$ subscript in the second factor.** The curve in the first clause is $\mathbb{R} \times_{\ell^1} (tX)$, whereas the second factor in the displayed distance writes $\mathbb{R} \times_{\ell^2} (t_2 X)$. If the Euclidean $\ell^2$-product metric is used literally in the second argument, then at $t_1 = t_2 = 1$ on $X = [0, 1] \subset \mathbb{R}$ ($\mathrm{diam}(X) = 1$), the four-point Euclidean parallelogram inequality on $(0, 0), (1, 1), (1, 0), (0, 1)$ forces $d_{GH}(\mathbb{R} \times_{\ell^1} [0, 1], \mathbb{R} \times_{\ell^2} [0, 1]) > 0 = \frac{|1 - 1|}{2}$.

Neither discrepancy affects Section 3 of `arXiv:2510.22707v1`, where $\mathrm{diam}(X) = 1$ is explicitly assumed from the outset (`GeodesicR_ArXiv.tex`, line 260) and $\mathbb{R}_d = \mathbb{R} \times_{\ell^1} (dX)$ uses the $\ell^1$-product throughout (`GeodesicR_ArXiv.tex`, line 263), so Lemma 1 ($d_{GH}(\mathbb{R}_{d_1}, \mathbb{R}_{d_2}) = \frac{|d_1 - d_2|}{2}$) holds verbatim.

### Counterexamples and amended statements in Lean 4

In `Papers/arxiv_2510_22707/GeodesicConstructions.lean` (proved under standard Lean axioms):

- **Counterexamples on genuine nonempty compact path-connected bounded spaces:**
  - `Papers.arxiv_2510_22707.counterexample_thm3_missing_diam_factor`: verifies on $X = [0, 2] \subset \mathbb{R}$ ($\mathrm{diam}(X) = 2$) at $t_1 = 0, t_2 = 1$ that $d_{GH}(\mathbb{R} \times_{\ell^1} (0 \cdot [0, 2]), \mathbb{R} \times_{\ell^1} (1 \cdot [0, 2])) = 1 \neq \frac{|0 - 1|}{2}$.
  - `Papers.arxiv_2510_22707.counterexample_thm3_l2_subscript_typo`: verifies on $X = [0, 1] \subset \mathbb{R}$ ($\mathrm{diam}(X) = 1$) at $t_1 = t_2 = 1$ that $0 < d_{GH}(\mathbb{R} \times_{\ell^1} [0, 1], \mathbb{R} \times_{\ell^2} [0, 1]) \le \frac{1}{2}$, hence $d_{GH} \neq \frac{|1 - 1|}{2}$.
- **Sharp amended statements:**
  - `Papers.arxiv_2510_22707.realizationEGHDist_realL1Scaled`, `Papers.arxiv_2510_22707.toReal_realizationEGHDist_realL1Scaled`, `Papers.arxiv_2510_22707.dist_realL1CloudCurve`, and `Papers.arxiv_2510_22707.isGeodesicSegment_realL1CloudCurve`: for every nonempty bounded metric space $X$ and all $t_1, t_2 \ge 0$,
    $$d_{GH}\bigl(\mathbb{R} \times_{\ell^1} (t_1 X),\, \mathbb{R} \times_{\ell^1} (t_2 X)\bigr) = \frac{|t_1 - t_2|}{2}\,\mathrm{diam}(X),$$
    and $t \mapsto [\mathbb{R} \times_{\ell^1} (tX)]$ is a constant-speed geodesic ray in the Gromov–Hausdorff cloud of $\mathbb{R}$.
  - `Papers.arxiv_2510_22707.toReal_realizationEGHDist_realL1Scaled_of_diam_eq_one`: specializes to $\frac{|t_1 - t_2|}{2}$ whenever $\mathrm{diam}(X) = 1$.
