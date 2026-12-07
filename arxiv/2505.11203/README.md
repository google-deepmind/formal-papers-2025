# Homotopy Properties of Regular Mappings into Real Retract Rational Varieties (`arXiv:2505.11203v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Juliusz Banecki, *Homotopy properties of regular mappings into real retract
rational varieties* (`arXiv:2505.11203v1`), inside `namespace Papers.arxiv_2505_11203`.

## Formalization Notes

Source: Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
varieties*, `arXiv:2505.11203v1` (`v1.1.tex`; DOI:
`https://doi.org/10.1112/blms.70335`).

- **arXiv version pinned to `v1`**: This formalization targets `arXiv:2505.11203v1` (`v1.1.tex`),
  whose numbering and section layout are reflected in the theorem correspondence table below. The
  later `v2` / *Bulletin of the London Mathematical Society* revision renumbered the Rational
  H-spaces section to Section 3 and added a new Section 5 on counterexamples.

### Corollary 2.2 (`\label{gluing_cor}`, `v1.1.tex` lines 181–195): Zero-Section Extension Hypothesis

- **Source statement (`v1.1.tex`, lines 181–187)**:
  For an irreducible affine variety $Y$, a basepoint $y_0 \in Y$, $n \in \mathbb{N}$, an affine
  variety $Z$, and a germ of a regular mapping $F \colon Y \times \mathbb{R}^n \dashrightarrow Z$
  at $(y_0, 0)$, Corollary 2.2 states without further boundary assumptions on $F$ that there exists
  $q \in \mathcal{R}(Y)$ with $q(y_0) = 1$ such that the scaled germ
  $G(y, v) := F(y, q(y) v)$ extends to a regular mapping on a Zariski-open neighborhood of
  $Y \times \{0\}$ (with two minor typographical slips in lines 182–185 writing $Q \in \mathcal{R}(Y)$,
  codomain $Y$ instead of $Z$, and $G(x, v) := F(y, q(y)v)$).
- **Note**:
  The proof of Corollary 2.2 (`v1.1.tex`, lines 189–194) deduces the claim from Lemma 2.1
  (`\label{gluing_lem}`, citing Lemma 3.2 of `arXiv:2408.09233`). Lemma 2.1 explicitly assumes that
  the restriction of the germ to $U \cap (Y \times \{0\})$ admits a regular extension to all of
  $Y \times \{0\}$, and this hypothesis is indispensable: along the zero section $v = 0$, the
  rescaling factor $q(y)$ multiplies $v = 0$ and therefore leaves $G(y, 0) = F(y, 0)$ unchanged,
  so any pole of $y \mapsto F(y, 0)$ on $Y \setminus \{y_0\}$ persists for every choice of
  $q \in \mathcal{R}(Y)$.
- **Counterexample under standing assumptions**:
  Take $Y = \mathbb{R}^1$, $y_0 = 0$, $n = 1$, $Z = \mathbb{R}^1$, the Zariski-open neighborhood
  $U = \{(y, v) \in \mathbb{R}^1 \times \mathbb{R}^1 \mid 1 - y + v \neq 0\}$ of $(0, 0)$, and the
  regular map $F \colon U \to \mathbb{R}^1$, $F(y, v) = (1 - y + v)^{-1}$. Here $Y$ is a
  Zariski-irreducible real affine variety, $Z$ is a real affine variety, $(0, 0) \in U$, and $F$ is
  regular on $U$. However, for *every* function $q \colon Y \to \mathbb{R}$ (and in particular every
  $q \in \mathcal{R}(Y)$ with $q(0) = 1$), $F(y, q(y) \cdot 0) = (1 - y)^{-1}$ is unbounded as
  $y \to 1$, so no continuous or regular map $G \colon U_{\mathrm{ext}} \to Z$ on any neighborhood
  $U_{\mathrm{ext}}$ of $Y \times \{0\}$ can agree with $(y, v) \mapsto F(y, q(y) v)$ on a nonempty
  Zariski-open neighborhood of $(0, 0)$. This counterexample is verified under standard Lean axioms
  in `Papers.arxiv_2505_11203.not_zeroSection_map_gluing_without_extension` (in
  `Papers/arxiv_2505_11203/RationalHSpace.lean`).
- **Resolution and downstream impact**:
  Adding Lemma 2.1's hypothesis that $F\vert_{U \cap (Y \times \{0\})}$ extends to a regular map
  $H \colon Y \to Z$ yields `Papers.arxiv_2505_11203.zeroSection_map_gluing`, proved under
  standard Lean axioms. In the sole downstream application of Corollary 2.2 in the paper (proof of
  Theorem 2.5, `v1.1.tex` lines 224–234), $F(x, v) = R(x + v)$ satisfies $F(x, 0) = R(x) = x$ on
  $(Y \cap W) \times \{0\}$, which extends globally to the regular identity map
  $\mathrm{id}_Y \colon Y \to Y$, so Theorem 2.5 and all main theorems of the paper are unaffected.

## Source & Attribution

- **Title**: *Homotopy properties of regular mappings into real retract rational varieties*
- **Author(s)**: Juliusz Banecki
- **Copyright**: Copyright © 2026 Juliusz Banecki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.11203 (`arXiv:2505.11203`, formalized version `arXiv:2505.11203v1`); DOI: https://doi.org/10.1112/blms.70335; Bulletin of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

Across all 255 declarations in `Papers.arxiv_2505_11203` (verified by `lake exe axioms --root Papers`),
the kernel axiom footprint is:

- **Standard Lean foundational axioms**: `propext`, `Classical.choice`, `Quot.sound`.
- **Published `PaperLib` megatheorem (1)**:
  - `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.hironaka_strongLogResolution` —
    Hironaka (1964, *Ann. of Math.* (2) 79, 109–326), characteristic-zero strong log resolution of
    singularities. Used in `Papers/arxiv_2505_11203/CurveApproximation.lean` for Theorem 1.7 and
    Corollary 1.8 through the proved real-algebraic consequences
    `MvPolynomial.hironaka_realSmoothCompactification` and
    `MvPolynomial.hironaka_realRegularMapResolution`.
  - All declarations in `SphereBridge.lean`, `SphereSplits.lean`, `RationalHSpace.lean`, and
    `HomotopyGroups.lean`, as well as Bochnak–Kucharz rational curve approximation
    (`MvPolynomial.bochnakKucharz_rationalCurveApprox`), depend only on standard Lean axioms.

## Scope & Conditional Hypotheses

Every definition, lemma, observation, corollary, and theorem of `arXiv:2505.11203v1` (`v1.1.tex`)
is formalized on canonical real-algebraic and homotopy-theoretic carriers (`MvPolynomial.IsAlgebraicSet`,
`MvPolynomial.IsRegularMap`, `MvPolynomial.IsNonsingular`, `MvPolynomial.IsRetractRational`,
`TauCeti.unitSphereLocus`, `HomotopyGroup`, and `HomotopyGroup.whiteheadProduct`).

- **Cited 2024 `arXiv` preprint and open-question `Prop` hypotheses
  (`PaperLib.Geometry.RetractRational.PreprintHypotheses`)**, passed as explicit binders (not axioms)
  where invoked:
  - `PaperLib.Geometry.RetractRational.UniformRetractRationalProperty` — Banecki (2024),
    `arXiv:2411.17892`, Theorem 1.8 (every nonsingular retract rational real affine variety is
    uniformly retract rational; summarized as Theorem 1.2 in `v1.1.tex`). For varieties already
    known to be uniformly retract rational (such as $\mathbb{R}^k$ and $\mathbb{S}^k$ for $k \ge 1$),
    parallel theorems omitting this binder are also provided under standard Lean axioms.
  - `PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty` — Banecki (2024),
    `arXiv:2408.09233`, Theorem 1.5 (relative regular approximation in the compact-open topology
    into nonsingular uniformly retract rational varieties; combined with Theorem 1.2 in Theorem 1.3
    of `v1.1.tex`).
  - `PaperLib.Geometry.RetractRational.KucharzCurveApproximationConjecture` — Kucharz (2022,
    *Proyecciones* 41(2), 437–448, Question 4), referenced in the prose discussion after Theorem 1.7
    (`v1.1.tex`, lines 149–151).
- **Real-algebraic background in `PaperLib/Geometry/RetractRational/`**: Proves zero-section
  polynomial scaling (Lemma 2.1), the Łojasiewicz polynomial-decay tube inequality, local
  real-analytic submanifold charts and Euclidean density of Zariski-open subsets, closest-point
  real-analytic tubular retractions, real-analytic Weierstrass approximation
  (Guaraldo–Macrì–Tancredi 1986, Ch. VII, Theorem 2.25), one-dimensional meromorphic indeterminacy
  removal along nonsingular curves, Bochnak–Kucharz (1999, Theorem 1.1) rational curve
  approximation, and path-connectedness of nonempty compact nonsingular retract rational varieties
  directly under standard Lean axioms, while Theorem 1.7 (`\label{thm_curves}`) and Corollary 1.8 in
  `Papers/arxiv_2505_11203/CurveApproximation.lean` additionally invoke characteristic-zero Hironaka
  resolution (`PaperLib.AlgebraicGeometry.ResolutionOfSingularities.hironaka_strongLogResolution`).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2505_11203/SphereBridge.lean` | Pointed unit sphere `(TauCeti.unitSphereLocus n, unitSphereNorthPole n)`, bridge to `HomotopyGroup (Fin n) Y y₀`, algebraic homotopy classes `algebraicHomotopyClassSet`, hyperplane reflection `sphereHyperplaneSym`, and closure under inverses |
| `Papers/arxiv_2505_11203/SphereSplits.lean` | Partial multiplication slices, disjoint-hemisphere multiplication split, Whitehead product split on pointed homeomorphic spheres, basepoint path transport, and positive/negative algebraic-class witnesses |
| `Papers/arxiv_2505_11203/RationalHSpace.lean` | Section 1 summary (Def. 1.1, Thms. 1.2–1.3), Section 2 preliminaries (Lem. 2.1, Cor. 2.2 repair + counterexample, Obs. 2.3), rational H-spaces (Def. 2.4), and Theorem 2.5 |
| `Papers/arxiv_2505_11203/HomotopyGroups.lean` | Theorem 1.4 (`algebraicHomotopySubgroup`), Observation 1.5 (compact connectedness and basepoint independence), Theorem 1.6 (Whitehead products), and Remark 3.1 (homeomorphic algebraic spheres) |
| `Papers/arxiv_2505_11203/CurveApproximation.lean` | Theorem 1.7 (regular approximation on nonsingular compact curves, independent of `hURR`/`hRSW`), Corollary 1.8 ($\pi_1^{\mathrm{alg}}(Y, y_0) = \pi_1(Y, y_0)$), and intended-domain witnesses |

## Theorem Correspondence (`v1.1.tex` → Lean 4)

| Paper Item (`v1.1.tex`) | Primary Lean Declarations (`namespace Papers.arxiv_2505_11203`) | External Assumptions |
|:--- |:--- |:--- |
| Definition 1.1 (lines 93–99) | `retractRational_iff` (wrapping `MvPolynomial.IsRetractRational`) | Standard Lean axioms |
| Theorem 1.2 (`\label{rr=>urr}`, lines 104–110) | `uniformlyRetractRational_of_retractRational` | `UniformRetractRationalProperty` |
| Theorem 1.3 (`\label{approx_thm}`, lines 113–120) | `relative_regular_approximation`, `relative_regular_approximation_of_uniformlyRetractRational` | `UniformRetractRationalProperty`, `RelativeRegularApproxProperty` |
| Theorem 1.4 (`\label{thm_groups}`, lines 125–127, 271–275) | `algebraicHomotopySubgroup`, `inv_mem_algebraicHomotopyClassSet`, `mul_mem_algebraicHomotopyClassSet` | `UniformRetractRationalProperty`, `RelativeRegularApproxProperty` |
| Observation 1.5 (lines 131–136) | `isConnected_of_isCompact_retractRational`, `nonempty_homotopyGroup_mulEquiv`, `algebraicHomotopySubgroupMulEquivOfPath`, `nonempty_algebraicHomotopySubgroup_mulEquiv` | Compact connectedness & $\pi_n$ iso: standard Lean axioms; $\pi_n^{\mathrm{alg}}$ iso: `hURR`, `hRSW` |
| Theorem 1.6 (`\label{thm_products}`, lines 139–141, 277–298) | `whiteheadProduct_mem_algebraicHomotopyClassSet`, `whiteheadProduct_mem_algebraicHomotopySubgroup`, `whiteheadProduct_mem_algebraicHomotopyClassSet_of_one_le` | `UniformRetractRationalProperty`, `RelativeRegularApproxProperty` |
| Theorem 1.7 (`\label{thm_curves}`, lines 144–146, 305–313) | `exists_regular_curve_approx`, `mem_closure_regularMap_curve` | `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.hironaka_strongLogResolution` |
| Corollary 1.8 (lines 153–158) | `algebraicHomotopyClassSet_one_eq_univ`, `mem_algebraicHomotopyClassSet_one` | `hironaka_strongLogResolution` + `hURR`, `hRSW` |
| Lemma 2.1 (`\label{gluing_lem}`, lines 167–177) | `zeroSection_function_gluing` | Standard Lean axioms |
| Corollary 2.2 (`\label{gluing_cor}`, lines 181–195) | `zeroSection_map_gluing` (repaired), `not_zeroSection_map_gluing_without_extension` (counterexample; see `## Formalization Notes`) | Standard Lean axioms |
| Observation 2.3 (`\label{embedding_lem}`, lines 199–204) | `exists_ambient_zariskiOpen_retraction`, `exists_ambient_zariskiOpen_retraction_of_uniformlyRetractRational` | `hURR` (or standard Lean axioms for uniformly retract rational $Y$) |
| Definition 2.4 (lines 210–216) | `IsRationalHSpace`, `isRationalHSpace_iff` | Standard Lean axioms |
| Theorem 2.5 (`\label{rep_of_mu}`, lines 218–265) | `isRationalHSpace_of_retractRational`, `isRationalHSpace_of_uniformlyRetractRational` | `hURR` (or standard Lean axioms for uniformly retract rational $Y$) |
| Remark 3.1 (lines 299–301) | `exists_regular_whiteheadProduct_on_homeomorphic_sphere` | `UniformRetractRationalProperty`, `RelativeRegularApproxProperty` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2505_11203
lake exe axioms --root Papers
```
