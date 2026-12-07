# The Optimal Ratio of a Generalized Chaos Game in Regular Polytopes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christoffer Tarmet, *"The Optimal Ratio of a Generalized Chaos Game in Regular Polytopes"* (`arXiv:2505.18669`).

## Formalization Notes

### 1. Section 6 (`main.tex:545`): Sun et al. (2020) ratio for the regular dodecahedron

- **Source location**: `main.tex`, Section 6 ("Applications"), line 545 (`arXiv:2505.18669`).
- **Compiled text**:
  > Similarly, in \cite{SUN20201904}, Sun et al. play a GCG on a regular dodecahedron using $r = \frac{\sqrt{5}-1}{\sqrt{5}+2\sqrt{3}-1} \approx 0.7370$. The authors correctly state that this ratio ensures the scaled-down dodecahedra do not intersect. However, for the dodecahedra to also touch, the ratio should be $r = \frac{\phi + 1}{\phi + 2} \approx 0.7236$.
- **Note**:
  Under the paper's GCG contraction convention $w_i(x) = (1 - r)x + r v_i$ (`main.tex:81`), the fraction written algebraically in line 545 evaluates to
  $$\frac{\sqrt{5}-1}{\sqrt{5}+2\sqrt{3}-1} \approx 0.2630 < \frac{1}{2} < \frac{\phi+1}{\phi+2} \approx 0.7236,$$
  whereas its complement
  $$1 - \frac{\sqrt{5}-1}{\sqrt{5}+2\sqrt{3}-1} = \frac{2\sqrt{3}}{\sqrt{5}+2\sqrt{3}-1} \approx 0.7370$$
  matches the decimal approximation quoted in the text (corresponding to writing the contraction factor $1 - r$ instead of $r$). At the literally written value $(\sqrt{5}-1)/(\sqrt{5}+2\sqrt{3}-1)$, adjacent vertex-scaled copies of the regular dodecahedron have overlapping interiors (`¬ NoInteriorOverlap`); at the complementary value $2\sqrt{3}/(\sqrt{5}+2\sqrt{3}-1)$, distinct vertex-scaled copies are strictly pairwise disjoint (and in particular fail to touch, `¬ RegionsTouch`).
- **Formal verification (`Papers/arxiv_2505_18669/SporadicPolytopes/Dodecahedron.lean`)**:
  - `sun_literal_lt_optimalRatio_dodecahedron`: proves $(\sqrt{5}-1)/(\sqrt{5}+2\sqrt{3}-1) < (\phi+1)/(\phi+2)$.
  - `not_noInteriorOverlap_dodecahedron_sun_literal`: proves `¬ NoInteriorOverlap dodecahedron ((Real.sqrt 5 - 1) / (Real.sqrt 5 + 2 * Real.sqrt 3 - 1))` on the canonical regular dodecahedron `dodecahedron` in $\mathbb{R}^3$.
  - `sun_intended_eq_one_sub_sun_literal`: proves $2\sqrt{3}/(\sqrt{5}+2\sqrt{3}-1) = 1 - (\sqrt{5}-1)/(\sqrt{5}+2\sqrt{3}-1)$.
  - `optimalRatio_dodecahedron_lt_sun_intended`: proves $(\phi+1)/(\phi+2) < 2\sqrt{3}/(\sqrt{5}+2\sqrt{3}-1)$.
  - `disjoint_gcgStep_dodecahedron_sun_intended`, `noInteriorOverlap_dodecahedron_sun_intended`, `not_regionsTouch_dodecahedron_sun_intended`: prove strict pairwise disjointness (`Disjoint`) of distinct vertex-scaled copies, `NoInteriorOverlap`, and `¬ RegionsTouch` for $r = 2\sqrt{3}/(\sqrt{5}+2\sqrt{3}-1)$.

## Source & Attribution

- **Title**: *The Optimal Ratio of a Generalized Chaos Game in Regular Polytopes*
- **Author(s)**: Christoffer Tarmet
- **Copyright**: Copyright © 2025 Christoffer Tarmet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.18669 (`arXiv:2505.18669v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical content in `main.tex` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms:

- **Generalized Chaos Game & Hausdorff IFS** (Section 3–4, Equations (1)–(2), Definitions 1–6, Lemmas 1–3): contraction mappings on $\mathbb{R}^n$ and $\mathcal{H}(\mathbf{X})$, Hutchinson operator and attractor, non-overlap and touching predicates, uniqueness of the optimal ratio, Open Set Condition bridge, and affine/isometry/dilation/translation invariance.
- **Polytope invariants & optimal ratio derivation** (Section 4 & 4.1, Definition 8, Cases 1–2): parallelism, vertex/edge difference vectors, oriented difference sets, edge length $\ell$, parallel diameter $\delta_\parallel$, directional width, flag-extension reflection symmetry and equilaterality of full-dimensional regular polytopes, exact equivalence $r_{\mathrm{opt}} = \delta_\parallel / (\delta_\parallel + \ell)$ for adjacent pairs, and global ball-separation / hyperplane-separation lifting criteria.
- **Tables 1–4 regular polytopes** (Section 5, 2D through 5D):
  - **Infinite families**: regular $k$-gons ($k \ge 3$; including triangle, square, pentagon, hexagon), regular $n$-simplices ($n \ge 1$; including tetrahedron, 5-cell, 5-simplex), regular $n$-cubes ($n \ge 1$; including 3-cube, 4-cube / 8-cell, 5-cube), and regular $n$-orthoplexes ($n \ge 1$; including octahedron, 16-cell, 5-orthoplex).
  - **Sporadic regular polytopes**: regular icosahedron, regular dodecahedron, and regular 24-cell.
- **Section 6 biological applications**:
  - Thomas (2005) on the regular icosahedron ($r = 1/2$ causes interior overlap; unique optimal ratio is $\varphi^{-1}$).
  - Sun et al. (2020) on the regular dodecahedron (literal expression $(\sqrt{5}-1)/(\sqrt{5}+2\sqrt{3}-1) \approx 0.2630$ causes interior overlap, whereas the complementary ratio $2\sqrt{3}/(\sqrt{5}+2\sqrt{3}-1) \approx 0.7370$ separates copies without touching, and the unique optimal ratio is $(\varphi+1)/(\varphi+2) \approx 0.7236$).

**Out of scope**: Experimental Python simulation scripts and generated figure plots (Sections 1, 3.2, and 5) are outside formal Lean scope.

## Module Structure

| Module | Source correspondence | Main contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2505_18669` | Umbrella (`main.tex`) | Public re-export of all submodules |
| `Papers.arxiv_2505_18669.Basic` | Sections 3–4 (Eq. (1), Defs. 1–6, Lemmas 1–3) | Hausdorff distances, `gcgStep`, `gcgIFS`, `gcgAttractor`, `IsOptimalRatio`, uniqueness, OSC, transport |
| `Papers.arxiv_2505_18669.PolytopeInvariants` | Section 4 (lines 345–390, Def. 8, Sec. 4.1) | `IsParallelVectors`, `vertexDiffVectors`, `edgeDiffVectors`, `edgeLength`, `deltaParallel`, `optimalRatioFormula`, `directionalWidth` |
| `Papers.arxiv_2505_18669.OptimalRatio` | Section 4 (Cases 1–2, Eq. (2), Sec. 4.1) | Flag-extension symmetry, equilaterality, directional-width equality, adjacent equivalence, global separation criteria |
| `Papers.arxiv_2505_18669.InfiniteFamilies` | Section 5, Tables 1–4 | Re-export of infinite families (`Helpers`, `Polygons`, `Simplices`, `Cubes`, `Orthoplexes`) |
| `Papers.arxiv_2505_18669.InfiniteFamilies.Polygons` | Table 1 (Triangle, Square, Pentagon, Hexagon) | Regular $k$-gons ($k \ge 3$) and Table 1 specializations |
| `Papers.arxiv_2505_18669.InfiniteFamilies.Simplices` | Tables 2–4 (Tetrahedron, 5-cell, 5-simplex) | Regular $n$-simplices ($n \ge 1$) and Tables 2–4 specializations |
| `Papers.arxiv_2505_18669.InfiniteFamilies.Cubes` | Tables 2–4 (Cube, 8-cell, 5-cube) | Regular $n$-cubes ($n \ge 1$) and Tables 2–4 specializations |
| `Papers.arxiv_2505_18669.InfiniteFamilies.Orthoplexes` | Tables 2–4 (Octahedron, 16-cell, 5-orthoplex) | Regular $n$-orthoplexes ($n \ge 1$) and Tables 2–4 specializations |
| `Papers.arxiv_2505_18669.SporadicPolytopes` | Sections 4.1, 5 (Tables 2–3), 6 | Re-export of sporadic polytopes (`Helpers`, `Icosahedron`, `Dodecahedron`, `TwentyFourCell`) |
| `Papers.arxiv_2505_18669.SporadicPolytopes.Icosahedron` | Sections 4.1, 5 (Table 2), 6 | Regular icosahedron (`r_opt = φ⁻¹`) and Thomas (2005) `r = 1/2` overlap |
| `Papers.arxiv_2505_18669.SporadicPolytopes.Dodecahedron` | Sections 5 (Table 2), 6 | Regular dodecahedron (`r_opt = (φ+1)/(φ+2)`) and Sun et al. (2020) verification |
| `Papers.arxiv_2505_18669.SporadicPolytopes.TwentyFourCell` | Section 5, Table 3 | Regular 24-cell (`δ_∥ = 2ℓ`, `r_opt = 2/3`) and Open Set Condition |
