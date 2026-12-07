# Geometry of dyadic polygons I: the structure of dyadic triangles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All compiled statements and proofs in `AMAR1_GDPI_ArXiv.tex` (`arXiv:2510.05467v1`) are mathematically sound under the paper's standing definitions and conventions.

## Source & Attribution

- **Title**: *Geometry of dyadic polygons I: the structure of dyadic triangles*
- **Author(s)**: A. Mućka, A. B. Romanowska
- **Copyright**: Copyright © 2025 A. Mućka, A. B. Romanowska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.05467 (`arXiv:2510.05467v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of every compiled definition, lemma, proposition, theorem, corollary, remark, and worked example in Sections 1–5 of `AMAR1_GDPI_ArXiv.tex` (`arXiv:2510.05467v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2510_05467` and build on `Mathlib` and `PaperLib.Algebra.Group.Subgroup.RatLocalizedSubgroup` (`Rat.subringInvPrime 2` for the ring $\mathbb{D} = \mathbb{Z}[1/2]$).

## Module Map

| Module | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2510_05467.lean`](Papers/arxiv_2510_05467/) | Sections 1–5 | Top-level module re-exporting all formalization modules |
| [`DyadicRing.lean`](Papers/arxiv_2510_05467/DyadicRing.lean) | Preliminaries (`S:2`, `S:2.1`, `S:Triangles`) | Dyadic rationals $\mathbb{D} = \mathbb{Z}[1/2]$, units $\pm 2^k$, $2$-adic odd part, $\mathbb{D}^n$, $\mathrm{GL}(n, \mathbb{D})$, and $\mathrm{GA}(n, \mathbb{D})$ |
| [`AffineConvex.lean`](Papers/arxiv_2510_05467/AffineConvex.lean) | Section 2 (`S:2`, `S:2.1`, `S:2.2`, `Ss:polytopes`) | Affine $\mathbb{D}$-spaces, $m\mathbb{D}$ subspaces, $\mathcal{CB}$-modes (dyadic convex sets), geometricity, polytopes, intervals $\mathbb{D}_k$, and simplices |
| [`Rigidity1D.lean`](Papers/arxiv_2510_05467/Rigidity1D.lean) | Section 2 (`S:2`, `Ss:polytopes`) | 1D $\circ$-rigidity, interval type classification $\mathbb{D}_k \simeq_\circ \mathbb{D}_{k'} \iff k = k'$, $3$-generation of $\mathbb{D}_k$ ($k > 1$), and segment types in $\mathbb{D}^2$ |
| [`Rigidity.lean`](Papers/arxiv_2510_05467/Rigidity.lean) | Sections 3–4 (`S:Triangles`, `P:area`, `R:orient`) | Non-degenerate dyadic triangles, Euclidean area bridge, boundary types, extreme-point vertex theorem, and 2D algebraic-to-affine rigidity |
| [`Triangles.lean`](Papers/arxiv_2510_05467/Triangles.lean) | Section 3 (`S:Triangles`, `F:1`, `Ex:jjm`, `L:transrefl`, `L:fracint`, `R:fracint`, `C:fracint`, `T:classif`) | Pointed triangles $T_{i,j,m,n}$, right and hat triangles, Pythagoras' theorem, translations/reflections, denominator clearing, and type (a)/(b)/(c) classification |
| [`Classification.lean`](Papers/arxiv_2510_05467/Classification.lean) | Section 4 (`S:ClassifTriangles`, `P:area`, `R:orient`, `Ex:mmm0`, `L:onaxis`, `P:newclassif1`, `R:b2c2`, `R:rightshats`, `Ex:i1m`, `L:infisoms`, `R:infisoms`, `P:oddcoords`, `R:oddcoords`, `T:reprhats`, `R:6reprhats`, `R:rightrepr`) | Area-ratio $2^k$ invariant, unimodular axis reduction, upper-halfplane and first-quadrant reductions, shear families, odd-coordinate reduction, and representative hat classification |
| [`Characterization.lean`](Papers/arxiv_2510_05467/Characterization.lean) | Section 5 (`S:5`, `P:hathat`, `R:hathat`, `C:nonisomhats`, `R:hatright`, `Ex:isohats`, `Ex:nisohats`, `T:charactdyadtrs`) | Pointed oriented isomorphisms, $j$ isomorphism classes of representative hats, encoding triples $(i, j, m)$ with $i \in \{1, 3, \dots, 2j - 1\}$, and the main characterization theorem |

## Key Formalized Results

- **Dyadic Affine Spaces & Convexity (`AffineConvex.lean`, `Rigidity1D.lean`)**:
  - `affineSubspace_dyadic_iff_closed`, `exists_odd_eq_of_zero_mem_affineSubspace`, `not_isGeometricAffineSubspace1_mulOddSubspace`: characterization of affine $\mathbb{D}$-subspaces and non-geometricity of $(2m + 1)\mathbb{D}$ ($m \ge 1$).
  - `convex_dyadicRat_iff_isDyadicConvex`, `isGeometricDyadicConvex_iff_eq_convDyadicHull`: equivalence of $\mathcal{CB}$-mode midpoint closure with dyadic unit-interval convexity and geometricity.
  - `dyadicInterval_rigidity`, `dyadicIntervalK_equiv_iff`, `dyadicIntervalK_not_two_generated`: 1D $\circ$-rigidity, isomorphism classification of $\mathbb{D}_k = [0, k]$, and minimal $3$-generation for odd $k > 1$.
- **2D Rigidity & Pointed Classification (`Rigidity.lean`, `Triangles.lean`)**:
  - `dyadicTriangle_rigidity`, `dyadicTriangle_area_ratio_of_equiv`, `dyadicTriangle_dihedralBoundaryEq_of_equiv`: every $\circ$-isomorphism between dyadic triangles extends uniquely to $\mathrm{GA}(2, \mathbb{D})$, scaling area by $2^k$ and preserving boundary types.
  - `rightTriangle_pythagoras`, `rightTriangle_equiv_iff_dihedralBoundaryEq`, `theorem_classif`: Pythagoras' theorem for right triangles, boundary-type uniqueness, and the type (a)/(b)/(c) classification of pointed triangles $T_{i,j,m,n}$.
- **Representative Hats & Characterization (`Classification.lean`, `Characterization.lean`)**:
  - `proposition_area` (`P:area`), `lemma_onaxis` (`L:onaxis`), `proposition_newclassif1_a`, `proposition_newclassif1_b` (`P:newclassif1`), `lemma_infisoms` (`L:infisoms`), `proposition_oddcoords` (`P:oddcoords`), and `theorem_reprhats` (`T:reprhats`): every dyadic triangle is isomorphic to a representative hat $T_{i,j,m}$ with odd $i, j, m$.
  - `proposition_hathat` (`P:hathat`), `corollary_nonisomhats` (`C:nonisomhats`), `corollary_hatright` (`R:hatright`), and `theorem_charactdyadtrs` / `theorem_charactdyadtrs_triangle` (`T:charactdyadtrs`): two pointed dyadic triangles with the same vertex orientation are pointed-oriented isomorphic if and only if they share the same encoding triple $(i, j, m)$ with $i \in \{1, 3, \dots, 2j - 1\}$.
