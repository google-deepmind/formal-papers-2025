# Formalization of *No Infinite $(p,q)$-Theorem for Piercing Compact Convex Sets in $\mathbb{R}^3$ with Lines* (`arXiv:2509.06731v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`v4.36.0`, `module` system) of Sutanoya Chakraborty and Arijit Ghosh,
*No Infinite $(p,q)$-Theorem for Piercing Compact Convex Sets in $\mathbb{R}^3$ with Lines*
(`arXiv:2509.06731v2`), exported via [`Papers/arxiv_2509_06731.lean`](Papers/arxiv_2509_06731/).

## Source & Attribution

- **Title**: *No Infinite $(p,q)$-Theorem for Piercing Compact Convex Sets in $\mathbb{R}^3$ with Lines*
  (arXiv metadata title: *No Infinite $(p,q)$-Theorem for Piercing Compact Convex Sets with Lines in $\mathbb{R}^3$*)
- **Authors**: Sutanoya Chakraborty and Arijit Ghosh (Indian Statistical Institute, Kolkata, India)
- **Copyright**: Copyright © 2025 Sutanoya Chakraborty and Arijit Ghosh, retained under the
  Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2509.06731 — formalized version `arXiv:2509.06731v2`
  (2025-09-11; `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work is licensed "as-is" without warranties or
  conditions of any kind, as set forth in Section 5 of `CC BY 4.0`
  (https://creativecommons.org/licenses/by/4.0/legalcode#s5).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2509_06731/`, the
  umbrella module `Papers/arxiv_2509_06731.lean`, and the accompanying documentation (`README.md`)
  constitute an AI-generated formalization adapted from the source preprint
  `arXiv:2509.06731v2`, translating and formalizing its mathematical definitions, constructions,
  statements, and proofs in Lean 4. No endorsement by, or affiliation with, the original authors or
  copyright holders is implied.

## Formalized Scope

- **Sections 2 & 3 (`our_result.tex`, `example.tex`)**: All results, constructions, and proofs of
  `arXiv:2509.06731v2` — namely Theorem `\ref{exmpl:lines_R3}` and Steps I, II, and III of its
  proof on `EuclideanSpace ℝ (Fin 3)` — are formalized and proved under standard Lean axioms,
  together with Bukh's coordinate-inclusion and hyperplane-stacking extensions to $k$-flats in
  $\mathbb{R}^d$ for every $1 \le k$ and $k + 2 \le d$ (`our_result.tex`, lines 5–6; `intro.tex`,
  line 34).
- **Section 1 (`intro.tex`)**: Formalizes every definition (`Pierces`, `IsKFlat`,
  `IsKTransversal`, `IsPointTransversal`, `IsLineTransversal`, `HasFiniteKTransversal`,
  `HasKTransversalOfCardLE`, `HasFlatPQProperty`, `HasFlatAleph0Property`, `IsFatSet`,
  `IsNearBall`), every inline structural property (`(p, q) ⇒ (ℵ₀, q)`, failure of the converse
  even on compact convex $1$-near-balls, non-existence of universal transversal-size bounds in
  $(\aleph_0, q)$-theorems, and the Helly base case $p = q = d + 1$), and a self-contained proof of
  the Alon–Kalai–Matoušek–Meshulam finite $(p, q)$ impossibility theorem (`intro.tex`, lines 19–23)
  together with its higher-dimensional extensions (`intro.tex`, line 34). The five other historical
  literature theorems quoted without proof in the Section 1 background survey (Alon–Kleitman 1992
  for general $p \ge q \ge d + 1$, Holmsen–Matoušek 2004, Keller–Perles 2023, Jung–Pálvölgyi 2024,
  and Chakraborty–Ghosh–Nandi 2025) are unused background citations not required by the paper's
  proof.

## Module Overview

All declarations below are in `namespace Papers.arxiv_2509_06731`.

| Module | Mathematical Content |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2509_06731/Defs.lean) | Core Section 1 definitions and API: piercing (`Pierces`), $k$-flats and $k$-transversals (`IsKFlat`, `IsKTransversal`, `HasFiniteKTransversal`, `HasKTransversalOfCardLE`, `IsPointTransversal`, `IsLineTransversal`, `HasFinitePointTransversal`, `HasFiniteLineTransversal`), $(p, q)$- and $(\aleph_0, q)$-properties (`HasFlatPQProperty`, `HasFlatAleph0Property`, `HasFlatPQProperty.hasFlatAleph0Property`), and $\rho$-fat sets / $\rho$-near-balls (`IsFatSet`, `IsNearBall`). |
| [`BackgroundProperties.lean`](Papers/arxiv_2509_06731/BackgroundProperties.lean) | Section 1 background verifications and structural separations: closed-ball collapse under reversed radius bounds and the `intro.tex` line 47 near-ball note verified on `unitSquareFin2`, Helly $p = q = d + 1$ base case (`hasKTransversalOfCardLE_one_of_hasFlatPQProperty_self`), and moment-curve separation witnesses using `EuclideanSpace.momentCurve` (`exists_nearBall_family_not_hasKTransversalOfCardLE`, `exists_nearBall_family_hasFlatAleph0Property_not_hasFlatPQProperty`). |
| [`IntervalFamily.lean`](Papers/arxiv_2509_06731/IntervalFamily.lean) | Step I scale-$i$ open-interval covers of $[0, 1]$ and compact difference family $\mathcal{K}$ (`stepOneFamily`) of Lebesgue measure $\ge \delta$; Step II multiplicity decomposition (`interAtLeast`, `interExact`) and positive-measure $t$-fold intersection theorem (`pos_measure_interAtLeast`, `exists_mem_Icc_ncard_eq_of_infinite_subset_stepOneFamily`). |
| [`RationalClusters.lean`](Papers/arxiv_2509_06731/RationalClusters.lean) | Step III rational enumeration `unitRatSeq`, first-hit partition `stepThreePart`, pairwise disjoint rational cluster sequences `unitRatClusterSeq`, dense parameter set $T$ (`paramSet`), bijections $g : T \simeq \mathcal{K}$ (`paramSetToFamilyEquiv`) and $f : T \simeq \mathbb{N}$ (`paramSetToNatEquiv`), and tail finite-set avoidance theorems (`exists_nat_forall_ge_infinite_cluster_avoiding`, `exists_nat_forall_ge_infinite_cluster_avoiding_and_close`). |
| [`Paraboloid.lean`](Papers/arxiv_2509_06731/Paraboloid.lean) | Geometry of the hyperbolic paraboloid $\Sigma = \{z = x y\}$ (`hyperbolicParaboloid`) in `EuclideanSpace ℝ (Fin 3)`, first and second ruling-line families $l_r$ (`rulingLine1`) and $l^2_b$ (`rulingLine2`), tilted planes $\rho_{q, \varepsilon}$ (`tiltedPlane`), parabolic slices $C_{q, \varepsilon, K}$ (`paraboloidSlice`), $[0, 2]^3$ containment, vertical distance bound $\le \varepsilon$, affine-line trichotomy on $\Sigma$ (`line_hyperbolicParaboloid_trichotomy`), and disjointness criteria for $\mathcal{L}_1$, $\mathcal{L}_2$, and $\mathcal{L}_3$. |
| [`FiniteImpossibility.lean`](Papers/arxiv_2509_06731/FiniteImpossibility.lean) | Compactness reduction on bounded line transversals meeting $[0, 2]^3$ and proof of the Alon–Kalai–Matoušek–Meshulam finite $(p, q)$ line-transversal impossibility theorem in $\mathbb{R}^3$ (`exists_finset_compact_convex_lines_dim_three`, `exists_finite_compact_convex_lines_dim_three`) and $\mathbb{R}^d$ for $d \ge 3$. |
| [`BukhLifting.lean`](Papers/arxiv_2509_06731/BukhLifting.lean) | Isometric coordinate inclusion (`embedDimFamily`) and Bukh's parallel-hyperplane stacking operator (`liftAtHeight`, `bukhStackFamily`, `bukhFinStack`), proving preservation of $(p, q)$ and $(\aleph_0, q)$ properties and reflection of finite transversals, plus unconditional finite $(p, q)$ $k$-flat impossibility for all $1 \le k$ and $k + 2 \le d$ (`exists_finset_compact_convex_kFlats`, `exists_finite_compact_convex_kFlats`). |
| [`MainTheorem.lean`](Papers/arxiv_2509_06731/MainTheorem.lean) | Step III slice family $\mathcal{F} = \{C_q : q \in T\}$ (`chakrabortyGhoshSlice`, `chakrabortyGhoshFamily`), $(\aleph_0, t)$ ruling-line piercing (`exists_rulingLine1_pierces_of_infinite_subset_chakrabortyGhoshFamily`, `hasFlatAleph0Property_chakrabortyGhoshFamily`), infinitude of unpierced slices against any finite line set (`infinite_unpierced_chakrabortyGhoshFamily`), canonical family `canonicalCounterexampleFamily`, Main Theorem `\ref{exmpl:lines_R3}` (`exists_compact_convex_family_aleph0_not_hasFiniteLineTransversal`), and $(d, k)$ infinite $(\aleph_0, t)$ $k$-flat impossibility for all $1 \le k$ and $k + 2 \le d$ (`exists_compact_convex_family_aleph0_not_hasFiniteKTransversal`). |

## Source-to-Lean Correspondence

All declarations below are in `namespace Papers.arxiv_2509_06731`.

| Source Location (`arXiv:2509.06731v2`) | Module | Key Declarations |
| :--- | :--- | :--- |
| `intro.tex`, lines 1–4 ($k$-flats, $k$-transversals, point/line transversals, piercing) | `Defs.lean` | `Pierces`, `IsKFlat`, `IsKTransversal`, `IsPointTransversal`, `IsLineTransversal`, `HasFiniteKTransversal`, `HasKTransversalOfCardLE` |
| `intro.tex`, lines 9–13 ($p = q = d + 1$ Helly base case) | `BackgroundProperties.lean` | `hasKTransversalOfCardLE_one_of_forall_le_inter_nonempty`, `hasKTransversalOfCardLE_one_of_hasFlatPQProperty_self` |
| `intro.tex`, lines 19–23 (Alon–Kalai–Matoušek–Meshulam finite $(p, q)$ line impossibility in $\mathbb{R}^3$) | `FiniteImpossibility.lean` | `exists_finset_compact_convex_lines_dim_three`, `exists_finite_compact_convex_lines_dim_three` |
| `intro.tex`, line 34 (Bukh lifting to $\mathbb{R}^d$ and $k$-flats) | `FiniteImpossibility.lean`, `BukhLifting.lean` | `exists_finset_compact_convex_lines_of_three_le`, `embedDimFamily`, `bukhStackFamily`, `exists_finset_compact_convex_kFlats`, `exists_finite_compact_convex_kFlats` |
| `intro.tex`, lines 36–41 & `our_result.tex`, lines 1–3 ($(\aleph_0, q)$-property, $(p, q) \Rightarrow (\aleph_0, q)$, failure of converse) | `Defs.lean`, `BackgroundProperties.lean` | `HasFlatPQProperty`, `HasFlatAleph0Property`, `HasFlatPQProperty.hasFlatAleph0Property`, `exists_nearBall_family_hasFlatAleph0Property_not_hasFlatPQProperty` |
| `intro.tex`, lines 45–48 & 64–67 (near-balls and $\rho$-fat sets) | `Defs.lean`, `BackgroundProperties.lean` | `IsNearBall`, `IsFatSet`, `IsNearBall.isFatSet`, `unitSquareFin2`, `exists_compact_convex_isNearBall_not_closedBall_ge` |
| `intro.tex`, lines 75–77 (non-existence of universal transversal-size bounds in $(\aleph_0, q)$-theorems) | `BackgroundProperties.lean` | `exists_nearBall_family_not_hasKTransversalOfCardLE` |
| `our_result.tex`, lines 5–6 (no general $(\aleph_0, q)$-theorem for $k$-flats in $\mathbb{R}^d$, $1 \le k \le d - 2$) | `MainTheorem.lean`, `BukhLifting.lean` | `exists_compact_convex_family_aleph0_not_hasFiniteKTransversal`, `exists_compact_convex_nonempty_family_aleph0_not_hasFiniteKTransversal` |
| `our_result.tex`, lines 9–12 (**Theorem `\ref{exmpl:lines_R3}`**) | `MainTheorem.lean` | `exists_compact_convex_family_aleph0_not_hasFiniteLineTransversal`, `exists_compact_convex_family_infinite_pierced_no_finite_line_transversal`, `exists_compact_convex_nonempty_family_aleph0_not_hasFiniteLineTransversal` |
| `example.tex`, lines 5–15 (Step I: open covers and compact family $\mathcal{K}$ of measure $\ge \delta$) | `IntervalFamily.lean` | `stepOneCoverCard`, `stepOneInterval`, `Icc_subset_iUnion_stepOneInterval`, `stepOneSet`, `stepOneFamily`, `isCompact_of_mem_stepOneFamily`, `ofReal_le_volume_of_mem_stepOneFamily` |
| `example.tex`, lines 17–42 (Step II: positive measure of $S_t$ and $t$-fold intersection) | `IntervalFamily.lean` | `interAtLeast`, `interExact`, `pos_measure_interAtLeast`, `exists_mem_Icc_ncard_eq_of_infinite_subset_stepOneFamily` |
| `example.tex`, lines 44–78 (Step III: rational clusters $Q_m$, dense $T$, bijections $g, f$, slices $C_q$, family $\mathcal{F}$) | `RationalClusters.lean`, `Paraboloid.lean`, `MainTheorem.lean` | `unitRatSeq`, `stepThreePart`, `unitRatClusterSeq`, `paramSet`, `paramSetToFamilyEquiv`, `paramSetToNatEquiv`, `paraboloidSlice`, `chakrabortyGhoshSlice`, `chakrabortyGhoshFamily`, `hasFlatAleph0Property_chakrabortyGhoshFamily` |
| `example.tex`, lines 87–174 (Step III: paraboloid trichotomy and elimination of $\mathcal{L}_1, \mathcal{L}_2, \mathcal{L}_3$) | `RationalClusters.lean`, `Paraboloid.lean`, `MainTheorem.lean` | `abs_vertical_dist_le_of_mem_paraboloidSlice`, `line_hyperbolicParaboloid_trichotomy`, `rulingLine1_inter_paraboloidSlice_nonempty_iff`, `exists_nat_forall_ge_infinite_cluster_avoiding_and_close`, `disjoint_rulingLine2_paraboloidSlice`, `exists_open_interval_disjoint_lines`, `infinite_unpierced_chakrabortyGhoshFamily`, `not_hasFiniteLineTransversal_chakrabortyGhoshFamily` |

## Formalization Notes

- **Section 1 background near-ball inequality (`intro.tex`, line 47, `arXiv:2509.06731v2`)**:
  Line 47 defines a compact set $B \subseteq \mathbb{R}^d$ to be a near-ball with parameter $\rho \ge 1$ using the condition $\rho r_B \ge R_B$ and $\rho + r_B \ge R_B$ with $0 < r_B \ge R_B$ and $\overline{B}(b, r_B) \subseteq B \subseteq \overline{B}(b, R_B)$ for some $b \in B$, printing $0 < r_B \ge R_B$ instead of the intended $0 < r_B \le R_B$ (compare the parallel definition of $\rho$-fat sets on line 66 of `intro.tex`, which prints $0 < r_B \le R_B$). For $d \ge 1$ and $0 \le r_B$, $\overline{B}(b, r_B) \subseteq B \subseteq \overline{B}(b, R_B)$ implies $r_B \le R_B$, so requiring $R_B \le r_B$ forces $r_B = R_B$ and $B = \overline{B}(b, r_B)$, restricting the printed condition to exact closed Euclidean balls. `Papers.arxiv_2509_06731.IsNearBall` (`Defs.lean`) formalizes the intended condition $0 < r_B \le R_B$, and `BackgroundProperties.lean` proves both the closed-ball collapse under $R_B \le r_B$ (`Papers.arxiv_2509_06731.le_of_closedBall_subset_closedBall`, `Papers.arxiv_2509_06731.eq_closedBall_of_closedBall_subset_of_ge`) and the non-spherical compact convex witness `Papers.arxiv_2509_06731.unitSquareFin2` (`Papers.arxiv_2509_06731.exists_compact_convex_isNearBall_not_closedBall_ge`). The main theorem and its three-step proof require no changes.
