# Formalization of *Isometries of the class of ball-bodies* (`arXiv:2503.02599`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of the mathematical definitions, intermediate lemmas, propositions,
corollaries, and main classification theorem of *Isometries of the class of ball-bodies*
(`arXiv:2503.02599`) by Shiri Artstein-Avidan, Arnon Chor, and Dan Florentin, proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems
and zero open-conjecture assumptions.

## Source & Attribution

- **Title**: *Isometries of the class of ball-bodies*
- **Author(s)**: Shiri Artstein-Avidan, Arnon Chor, Dan Florentin
- **Copyright**: Copyright © 2025 Shiri Artstein-Avidan, Arnon Chor, Dan Florentin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.02599v2 (`arXiv:2503.02599v2`); arXiv math.MG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Canonical carriers**:
  - Ambient Euclidean space: `Eucl n := EuclideanSpace ℝ (Fin n)` (`Mathlib.Analysis.InnerProductSpace.PiL2`).
  - Convex bodies with Hausdorff metric and support functions: `ConvexBody (Eucl n)` (`Mathlib.Analysis.Convex.Body`, `TauCeti.Analysis.Convex.Body`, `PaperLib.Geometry.Convex.SupportFunction`, `PaperLib.Geometry.Symmetrization.Nikodym`).
  - Ball-bodies $\mathcal{S}_n$: `BallBody n := {K : ConvexBody (Eucl n) // IsBallBody K}` inside `namespace Papers.arxiv_2503_02599`, inheriting the Hausdorff `MetricSpace` structure from `ConvexBody (Eucl n)`.
  - Euclidean rigid motions: `Eucl n ≃ᵃⁱ[ℝ] Eucl n` (`Mathlib.Analysis.Normed.Affine.Isometry`, `Mathlib.Analysis.Normed.Affine.MazurUlam`).
- **Headline classification (`Theorem 1`, `thm:main`)**:
  Every bijective Hausdorff isometry $T : \mathcal{S}_n \to \mathcal{S}_n$ (in every dimension
  $n \in \mathbb{N}$, stated both for bundled `T : BallBody n ≃ᵢ BallBody n` via
  `surjective_isometry_ballBody_equiv` and for unbundled `T : BallBody n → BallBody n` with
  `Function.Bijective T` and `Isometry T` via `surjective_isometry_ballBody`) admits a Euclidean
  rigid motion $g : \mathbb{R}^n \simeq_{\mathrm{ai}} \mathbb{R}^n$ such that either $T(K) = g(K)$
  for all $K \in \mathcal{S}_n$ or $T(K) = g(K^c)$ for all $K \in \mathcal{S}_n$.
- **Low-dimensional statement notes**:
  Four intermediate characterization statements (Remark 6 on $\mathcal{K}^n$-cuteness of unit balls
  at $n = 1$, Corollary 10 at $n = 1$, and Lemma 11 / Proposition 7 at $n = 1, 2$) require explicit
  low-dimensional exclusions; see [Formalization Notes](#formalization-notes) and the compiling counterexamples in
  [`Errata.lean`](Papers/arxiv_2503_02599/Errata.lean). Lemma 12 (`point_rigidity`), Lemma 13
  (`coe_eq_iInter_closedBall_dist_singleton`), and Theorem 1 (`surjective_isometry_ballBody`) hold
  unconditionally for all $n \in \mathbb{N}$.

## Module Structure

All declarations live in `namespace Papers.arxiv_2503_02599` and are re-exported by
[`Papers/arxiv-2503.02599.lean`](Papers/arxiv_2503_02599/):

- [`Defs.lean`](Papers/arxiv_2503_02599/Defs.lean) — Ambient space `Eucl n`, unit ball `unitBall`, $c$-duality `cDualSet`
  and `BallBody.cDual` (`cDual_cDual`, `innerSupportFun_cDual`, `isometry_cDual`, `cDualEquiv`),
  ball-body class `IsBallBody` and `BallBody n`, Minkowski convex combinations `convexComb` and
  midpoint `avg` (`cDual_avg`, `dist_convexComb_geodesic`), rigid-motion action `rigidMotionImage`
  (`rigidMotionEquiv`, `cDual_rigidMotionImage`), lenses (`IsLens`, `IsProperLens`), and midpoint-
  uniqueness predicates (`IsSnCute`, `IsKnCute`).
- [`SupportingPoints.lean`](Papers/arxiv_2503_02599/SupportingPoints.lean) — Translation/reflection API (`translate`,
  `neg`, `symmLens`), Fact 2 (`fact:unique`, `existsUnique_frontier_normal`, `supportPt`),
  Lemma 4 (`lem:cuteness-and-isometry`, `IsSnCute.map_bijective_isometry`,
  `IsSnCute.map_isometryEquiv`, `IsSnCute.map_avg`), Remark 6 (`not_isKnCute_closedBall` for
  $2 \le n$ and `isKnCute_singleton`), and Lemma 5 (`lem:geod1`, `isSnCute_singleton`,
  `isSnCute_translatedUnitBall`).
- [`LensCharacterization.lean`](Papers/arxiv_2503_02599/LensCharacterization.lean) — Lemma 8 (`lem:av-is-lens`,
  `IsSnCute.isLens_avg_of_dist_ge_four`), supporting unit balls and spherical convexity
  (`IsSupportingUnitBall`, `IsSphericallyConvex`), Lemma 9 (`lem:average-cap`,
  `exists_translate_cap_subset_frontier`), and Corollary 10 (`cor:both-are-lens`,
  `exists_translate_eq_of_avg_isLens` for $n \neq 1$).
- [`CutenessRigidity.lean`](Papers/arxiv_2503_02599/CutenessRigidity.lean) — Dual-segment body `segDualBody`
  ($[-y, y]^{cc}$), opposite-translate lens midpoint construction
  (`dist_symmLens_translate_cDual_supportPt`), orthogonal/smooth/parallel lens non-cuteness
  (`not_isSnCute_symmLens_translate_of_exists_orth`, `not_isSnCute_symmLens_translate_of_smooth_dir`,
  `not_isSnCute_symmLens_translate_of_parallel`), and Lemma 11 (`lem:nocuteles`,
  `isSnCute_symmLens_translate_iff` for $n \neq 1 \land n \neq 2$).
- [`MainTheorem.lean`](Papers/arxiv_2503_02599/MainTheorem.lean) — Proposition 7 (`prop:cute-far-are-balls-and-points`,
  `isSnCute_of_dist_ge_four_iff` for $n \neq 1 \land n \neq 2$), Lemma 12
  (`lem:point_rigidity`, `point_rigidity` and `point_rigidity_equiv` for all $n \in \mathbb{N}$),
  Lemma 13 (`lem:representations`, `coe_eq_iInter_closedBall_dist_singleton` for all
  $n \in \mathbb{N}$), Theorem 1 (`thm:main`, `surjective_isometry_ballBody` and
  `surjective_isometry_ballBody_equiv` for all $n \in \mathbb{N}$), and joint non-vacuity witness
  `nonvacuity_surjective_isometry_ballBody`.
- [`Errata.lean`](Papers/arxiv_2503_02599/Errata.lean) — One-dimensional $\mathcal{S}_1$ characterization API and concrete
  compiling counterexamples in $\mathbb{R}^1$ and $\mathbb{R}^2$ for every low-dimensional statement
  note recorded in [Formalization Notes](#formalization-notes).

## Formalization Notes

This file records four dimension-edge statement discrepancies and one proof-case note observed while
formalizing Shiri Artstein-Avidan, Arnon Chor, and Dan Florentin, *"Isometries of the class of
ball-bodies"*, `arXiv:2503.02599` (`main.tex`). None of these low-
dimensional edge cases affect the paper's main results: Lemma 12 (`lem:point_rigidity`),
Lemma 13 (`lem:representations`), and the main classification Theorem 1 (`thm:main`)
all hold unconditionally in every dimension $n \in \mathbb{N}$ (`Papers.arxiv_2503_02599.point_rigidity`,
`Papers.arxiv_2503_02599.coe_eq_iInter_closedBall_dist_singleton`, and
`Papers.arxiv_2503_02599.surjective_isometry_ballBody`).

Every modified intermediate statement is accompanied by a compiling counterexample on canonical
`BallBody n` / `ConvexBody (Eucl n)` carriers in `Papers/arxiv-2503.02599/Errata.lean`.

---

### 1. Remark 6 (`main.tex`, lines 227–229): $\mathcal{K}^n$-cuteness of distinct unit balls at $n = 1$

- **Source statement**: Following Lemma 5 (`lem:geod1`), the unnumbered remark (Remark 6 in
  the shared `lemma` counter) observes that for $x \neq y$ in $\mathbb{R}^n$, a pair of unit balls
  $(x + B_2^n, y + B_2^n)$ is not $\mathcal{K}^n$-cute.
- **Low-dimensional behavior**: In dimension $n = 1$, every convex body in $\mathcal{K}^1$ is a
  closed interval $[a, b]$, and the Hausdorff distance between $[a_1, b_1]$ and $[a_2, b_2]$ is
  $\max(\lvert a_1 - a_2 \rvert, \lvert b_1 - b_2 \rvert)$. For $x < y$ in $\mathbb{R}$, any convex
  body $[a, b]$ at Hausdorff distance $(y - x)/2$ from both $[x - 1, x + 1]$ and $[y - 1, y + 1]$
  satisfies $a \le x - 1 + (y - x)/2 = (x + y)/2 - 1 \le a$ and
  $b \le x + 1 + (y - x)/2 = (x + y)/2 + 1 \le b$, so $[a, b] = [(x + y)/2 - 1, (x + y)/2 + 1]$ is
  unique. Hence $(x + B_2^1, y + B_2^1)$ is $\mathcal{K}^1$-cute for all $x, y \in \mathbb{R}$.
- **Formalized statement & counterexample**:
  - Repaired statement ($2 \le n$): `Papers.arxiv_2503_02599.not_isKnCute_closedBall` in
    `Papers/arxiv-2503.02599/SupportingPoints.lean`.
  - $n = 1$ counterexample: `Papers.arxiv_2503_02599.isKnCute_closedBall_dim_one` and
    `Papers.arxiv_2503_02599.exists_dim_one_ne_isKnCute_closedBall` in
    `Papers/arxiv-2503.02599/Errata.lean`.

---

### 2. Corollary 10 (`cor:both-are-lens`, `main.tex`, lines 312–340) at $n = 1$

- **Source statement**: Let $K_0, K_1 \in \mathcal{S}_n$ and assume $M = \frac{1}{2}(K_0 + K_1)$ is
  a lens. Then there exists $x_0 \in \mathbb{R}^n$ with $K_0 = M + x_0$ and $K_1 = M - x_0$.
- **Low-dimensional behavior**: The proof (`main.tex`, line 328) chooses a boundary point
  $z_0 \in \partial M$ belonging to both caps $A_1 = \partial M \cap \{x : \langle x, z \rangle \le 0\}$
  and $A_2 = \partial M \cap \{x : \langle x, z \rangle \ge 0\}$ when $M = (z + B_2^n) \cap (-z + B_2^n)$
  is a proper lens ($0 < \lVert z \rVert_2 < 1$). For $n \ge 2$, the equator
  $\partial M \cap z^\perp$ is a sphere of radius $\sqrt{1 - \lVert z \rVert_2^2} > 0$ and is
  nonempty; for $n = 1$, $z^\perp = \{0\}$ while $0 \in \mathrm{int}(M)$, so $A_1 \cap A_2 = \emptyset$.
  Concretely, in $\mathcal{S}_1$, $K_0 = [-2, 0] = -1 + B_2^1$ and $K_1 = \{0\}$ have Minkowski
  average $M = [-1, 0] = B_2^1 \cap (-1 + B_2^1)$, which is a lens, while $\mathrm{diam}(K_0) = 2 \neq
  0 = \mathrm{diam}(K_1)$, so $K_0$ and $K_1$ are not translates of $M$.
- **Formalized statement & counterexample**:
  - Repaired statement ($n \neq 1$): `Papers.arxiv_2503_02599.exists_translate_eq_of_avg_isLens`
    in `Papers/arxiv-2503.02599/LensCharacterization.lean`.
  - $n = 1$ counterexample: `Papers.arxiv_2503_02599.counterexample_cor_both_are_lens_dim_one` in
    `Papers/arxiv-2503.02599/Errata.lean`.

---

### 3. Lemma 11 (`lem:nocuteles`, `main.tex`, lines 342–366) at $n = 1$ and $n = 2$

- **Source statement**: Let $x, z \in \mathbb{R}^n$ with $\lVert x \rVert_2 \le 1 < \lVert z \rVert_2$
  and $L = (B_2^n + x) \cap (B_2^n - x)$. Then $(L + z, L - z)$ is an $\mathcal{S}_n$-cute pair if
  and only if $x = 0$ or $\lVert x \rVert_2 = 1$.
- **Low-dimensional behavior**:
  1. **Dimension $n = 1$**: For $x = \frac{1}{2}$ and $z = 2$, $L = [-\frac{1}{2}, \frac{1}{2}]$ has
     translates $L + z = [\frac{3}{2}, \frac{5}{2}]$ and $L - z = [-\frac{5}{2}, -\frac{3}{2}]$ at
     Hausdorff distance $4$. Any $M = [a, b] \in \mathcal{S}_1$ at distance $2$ from both intervals
     satisfies $\frac{3}{2} - 2 \le a \le -\frac{5}{2} + 2$ and
     $\frac{5}{2} - 2 \le b \le -\frac{3}{2} + 2$, forcing $M = [-\frac{1}{2}, \frac{1}{2}] = L$.
     Hence $(L + z, L - z)$ is $\mathcal{S}_1$-cute despite $0 < \lvert x \rvert = \frac{1}{2} < 1$.
  2. **Dimension $n = 2$ (singular-vertex normal-cone boundary rays and Case-2 candidate $P$)**:
     In the proof of Lemma 11 for $n = 2$ when $y \in \partial L$ is a singular vertex of $L$
     (`main.tex`, lines 360–365), the candidate midpoint
     $P = ((-y + z) + \lVert z \rVert_2 B_2^2) \cap ((y - z) + \lVert z \rVert_2 B_2^2)$ is an
     intersection of two disks of radius $\lVert z \rVert_2 > 1$ and need not belong to
     $\mathcal{S}_2$: for $x = (\frac{1}{2}, 0)$ and $z = (-1, \sqrt{3})$ ($\lVert z \rVert_2 = 2$,
     $y = (0, \frac{\sqrt{3}}{2})$), the points $\pm(\frac{\sqrt{3}}{2}, 1)$ both lie in $P$ at
     Euclidean distance $\sqrt{7} > 2$, whereas every body in $\mathcal{S}_2$ has diameter at most
     $2$. Moreover, for this same choice $x = (\frac{1}{2}, 0)$ and $z = (-1, \sqrt{3})$ (where
     $z / \lVert z \rVert_2 = (-\frac{1}{2}, \frac{\sqrt{3}}{2}) = y - x$ lies on an extreme ray of
     the normal cone of $L$ at $y$), any $M \in \mathcal{S}_2$ at Hausdorff distance $2$ from both
     $L + z$ and $L - z$ must have support points $y$ and $-y$ in directions $\pm z / \lVert z \rVert_2$;
     this forces $\pm x \in M^c$ (giving $M \subseteq L$) and $\pm y \in M$ (giving
     $M \supseteq [-y, y]^{cc} = L$ in $\mathbb{R}^2$), so $M = L$ is unique and $(L + z, L - z)$ is
     $\mathcal{S}_2$-cute.
     On the other hand, whenever $z$ lies in a smooth-boundary direction of $L$ (in particular, when
     $z$ is a nonzero scalar multiple of $x$ with $\lVert z \rVert_2 > 1$), $(L + z, L - z)$ is not
     $\mathcal{S}_2$-cute (`not_isSnCute_symmLens_translate_of_smooth_dir` and
     `not_isSnCute_symmLens_translate_of_parallel`), which suffices to prove Lemma 12
     (`point_rigidity`) in dimension $n = 2$ without modification.
- **Formalized statements & counterexamples**:
  - Repaired Lemma 11 ($n \neq 1 \land n \neq 2$):
    `Papers.arxiv_2503_02599.isSnCute_symmLens_translate_iff` in
    `Papers/arxiv-2503.02599/CutenessRigidity.lean` (together with smooth-direction and parallel
    non-cuteness for $2 \le n$).
  - $n = 1$ counterexample: `Papers.arxiv_2503_02599.counterexample_nocuteles_dim_one` in
    `Papers/arxiv-2503.02599/Errata.lean`.
  - $n = 2$ non-membership $P \notin \mathcal{S}_2$ and $\mathcal{S}_2$-cuteness counterexample:
    `Papers.arxiv_2503_02599.not_isBallBody_planar_candidate_P` and
    `Papers.arxiv_2503_02599.counterexample_nocuteles_dim_two` in
    `Papers/arxiv-2503.02599/Errata.lean`.

---

### 4. Proposition 7 (`prop:cute-far-are-balls-and-points`, `main.tex`, lines 247–249) at $n = 1, 2$

- **Source statement**: Assume $(K_0, K_1) \in \mathcal{S}_n \times \mathcal{S}_n$ is an
  $\mathcal{S}_n$-cute pair at distance $\delta(K_0, K_1) \ge 4$. Then either both $K_0, K_1$ are
  points or both $K_0, K_1$ are Euclidean unit balls.
- **Low-dimensional behavior**: Because Proposition 7 combines Lemma 8, Corollary 10, and Lemma 11
  for opposite translates $K_0 = L + z$, $K_1 = L - z$ with $\lVert z \rVert_2 = \frac{1}{2}
  \delta(K_0, K_1) \ge 2 > 1$, the proper-lens examples from Section 3 above immediately give
  $\mathcal{S}_n$-cute pairs at Hausdorff distance $4$ in dimensions $n = 1$ ($x = \frac{1}{2}$,
  $z = 2$) and $n = 2$ ($x = (\frac{1}{2}, 0)$, $z = (-1, \sqrt{3})$) that are proper lenses rather
  than points or unit balls.
- **Why Lemma 12 and Theorem 1 remain unconditional for all $n \in \mathbb{N}$**:
  - For $n \ge 3$ and $n = 0$, Proposition 7 holds as stated (`isSnCute_of_dist_ge_four_iff`).
  - For $n = 2$, if a bijective isometry $T : \mathcal{S}_2 \to \mathcal{S}_2$ mapped a singleton
    $\{p\}$ to a proper lens $L + c_0$ with $L = (B_2^2 + x) \cap (B_2^2 - x)$ ($0 < \lVert x \rVert_2
    < 1$), then Lemma 8 and Corollary 10 ($2 \neq 1$) would embed the circle
    $\{q \in \mathbb{R}^2 : \lVert q - p \rVert_2 = 4\}$ isometrically into $\mathbb{R}^2$ via lens
    centers $q \mapsto c(q)$, producing a point $q$ for which $c(q) - c_0$ is parallel to $x$ and
    contradicting `not_isSnCute_symmLens_translate_of_parallel`.
  - For $n = 1$, $\mathcal{S}_1$ is isometric to $(\mathbb{R} \times [0, 1], \ell_1)$ via interval
    center and radius; interior bodies $0 < r < 1$ admit four equidistant $\ell_1$-neighbors on a
    small sphere whose pairwise distances all equal twice the radius, whereas boundary bodies
    $r \in \{0, 1\}$ do not, and unit-step distance separation keeps $r(T(\{x\}))$ constant across
    $\mathbb{R}^1$.
- **Formalized statement & counterexamples**:
  - Repaired Proposition 7 ($n \neq 1 \land n \neq 2$):
    `Papers.arxiv_2503_02599.isSnCute_of_dist_ge_four_iff` in
    `Papers/arxiv-2503.02599/MainTheorem.lean`.
  - $n = 1$ and $n = 2$ counterexamples: `Papers.arxiv_2503_02599.counterexample_prop7_dim_one`
    and `Papers.arxiv_2503_02599.counterexample_prop7_dim_two` in
    `Papers/arxiv-2503.02599/Errata.lean`.
