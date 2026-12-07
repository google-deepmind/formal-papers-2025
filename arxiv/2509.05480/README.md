# Formalization of `arXiv:2509.05480`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Anand Chavan, *Rigidity of Kobayashi isometries of a class of 2-dimensional Lempert manifolds* (`arXiv:2509.05480`, `https://arxiv.org/abs/2509.05480`, DOI `10.1007/s00013-026-02259-6`).

All definitions, intermediate lemmas, propositions, theorems, and corollaries of `main.tex` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). The open Gaussier–Seshadri Conjecture (Conjecture 1) is formulated as a canonical `Prop` predicate (`Complex.GaussierSeshadriConjectureFor` and `Complex.GaussierSeshadriConjecture`) rather than assumed. A typographical variable swap in the denominator of `F₃` at `main.tex` line 136 is shown not to hold as stated via counterexample and repaired throughout (`## Formalization Notes`).

## Formalization Notes

This file logs statement discrepancies observed in the compiled source `main.tex` (`arXiv:2509.05480`) during formalization in Lean 4 under standard Lean axioms.

### 1. Denominator Variable Swap in `F₃` (`main.tex:136`)

- **Compiled source claim**: In Section 1.2 (`main.tex` line 136), the third function in the Carathéodory universal set `{F₁, F₂, F₃}` of `D_{a,b}` is printed as
  $$F_3(z_1, z_2) = \frac{a z_1 + b z_2 - z_1 z_2}{\overline{b} z_2 + \overline{a} z_1 - 1}.$$
- **Note**: The denominator `\overline{b} z_2 + \overline{a} z_1 - 1` swaps the variables `z_1` and `z_2` relative to the defining equation of the tridisc C-set `M_{(a,b,1)}` (`main.tex` line 135) and the defining inequality of `D_{a,b}` (`|a z_1 + b z_2 - z_1 z_2| < |\overline{b} z_1 + \overline{a} z_2 - 1|`, `main.tex` line 151). As written at line 136, `F_3` can have a zero denominator inside `D_{a,b}` and fail to map `D_{a,b}` into the open unit disc `𝔻`, even when `|a|, |b|, 1` satisfy the strict triangle inequalities.
- **Counterexample theorems (standard Lean axioms)**:
  - `Papers.arxiv_2509_05480.exists_kzThirdMapTypo_denom_zero` (in `KosinskiZwonekDomain.lean`): produces `(a, b) = (2, -3/2)` (satisfying `FormsTriangleSides ![a, b, 1]`) and `z = (1/2, 0) ∈ kzDomainSet a b` where the swapped denominator `conj b * z 1 + conj a * z 0 - 1` vanishes.
  - `Papers.arxiv_2509_05480.exists_kzThirdMapTypo_norm_gt_one` (in `KosinskiZwonekDomain.lean`): produces `(a, b) = (1, 1/2)` (satisfying `FormsTriangleSides ![a, b, 1]`) and `z = (7/10, -7/10) ∈ kzDomainSet a b` where `1 < ‖kzThirdMapTypo a b z‖`.
- **Adjusted formulation and downstream completion**: Using the consistent denominator `kzDenom a b z = conj b * z 0 + conj a * z 1 - 1` matching `M_{(a,b,1)}` (`main.tex:135`) and `D_{a,b}` (`main.tex:151`), `Papers.arxiv_2509_05480.kzThirdMap` is holomorphic on `D_{a,b}`, maps `D_{a,b}` into `𝔻` (`mapsTo_kzThirdMap_unitDisc`), lifts biholomorphically onto `M_{(a,b,1)}` (`isBiholomorphicOn_kzLift_tridiscCSet`), and yields the Lempert property, the minimal `3`-element Carathéodory universal set, and Corollary 3 in full (`KosinskiZwonekLempert.lean`, `UniversalSetRigidity.lean`).

## Source & Attribution

- **Title**: *Rigidity of Kobayashi isometries of a class of 2-dimensional Lempert manifolds*
- **Author(s)**: Anand Chavan
- **Copyright**: Copyright © 2026 Anand Chavan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.05480 (`arXiv:2509.05480v2`); DOI: https://doi.org/10.1007/s00013-026-02259-6; Archiv der Mathematik
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Main Results

- **Main Rigidity Theorem (Theorem 2)**: `Papers.arxiv_2509_05480.rigidity_of_kobayashiMetricIsometry_of_three_le_ncard`, `Papers.arxiv_2509_05480.rigidity_of_kobayashiDistIsometry_of_three_le_ncard`, and `Papers.arxiv_2509_05480.rigidity_isPseudoholomorphic_of_three_le_ncard` — every `C¹`-smooth Kobayashi metric or distance isometry between connected Hausdorff `2`-dimensional Lempert manifolds admitting finite minimal Carathéodory universal sets of cardinality `≥ 3` is either holomorphic or anti-holomorphic.
- **Kosiński–Zwonek Domains `D_{a,b}` (Corollary 3 & Remark 4)**:
  - `Papers.arxiv_2509_05480.isBiholomorphicOn_kzLift_tridiscCSet`, `Papers.arxiv_2509_05480.isLempertManifold_kzDomainOpens`, `Papers.arxiv_2509_05480.isMinimalCaratheodoryUniversalSet_kzUniversalSet`, `Papers.arxiv_2509_05480.ncard_kzUniversalSet` — when `|a|, |b|, 1` satisfy the strict triangle inequalities (`FormsTriangleSides ![a, b, 1]`), `D_{a,b}` is biholomorphic to the tridisc C-set `M_{(a,b,1)}`, connected, Kobayashi hyperbolic, a Lempert manifold, and admits `{F₁, F₂, F₃}` as a minimal `3`-element Carathéodory universal set.
  - `Papers.arxiv_2509_05480.kzDomainOpens_rigidity_of_kobayashiMetricIsometry`, `Papers.arxiv_2509_05480.kzDomainOpens_rigidity_of_kobayashiDistIsometry` — every `C¹`-smooth Kobayashi metric or distance isometry `D_{a,b} → D_{c,d}` is holomorphic or anti-holomorphic.
  - `Papers.arxiv_2509_05480.kzDomainOpens_one_one_joint_witness` — joint non-vacuity witness at `(a, b) = (1, 1)`.
  - `Papers.arxiv_2509_05480.kzDomainOpens_half_half_isometry_not_holomorphic_or_antiholomorphic` — boundary sharpness at `(a, b) = (1 / 2, 1 / 2)` (`D_{1/2, 1/2} = 𝔻²`), admitting a smooth bijective Kobayashi isometry that is neither holomorphic nor anti-holomorphic.
- **Gaussier–Seshadri Conjecture (Conjecture 1 & Section 4)**: `Complex.GaussierSeshadriConjectureFor`, `Complex.GaussierSeshadriConjecture`, `Complex.gaussierSeshadriConjectureFor_unitBallOpens`, and `Papers.arxiv_2509_05480.gaussierSeshadri_of_three_le_ncard`.
- **Linear & Boundary-Face Rigidity (Lemmas 5–7, `\label{4}`–`\label{6}`)**:
  - `Papers.arxiv_2509_05480.apply_eq_mul_or_conj_of_image_sphere_eq` (Lemma 5),
  - `Papers.arxiv_2509_05480.map_smul_or_conj_of_gauge_eq_of_image_three_lines_eq` (Lemma 6),
  - `Papers.arxiv_2509_05480.isProperBoundaryAffineFace_iInter_norm_le_one`, `Papers.arxiv_2509_05480.setOf_isLinearBoundaryFace_ne_bot_eq` (Lemma 7).
- **Radó's Theorem & `C¹` Wirtinger Dichotomy (Section 3, Theorem 8, Lemma 9, Corollary 10)**:
  - `Complex.differentiableOn_of_continuousOn_of_differentiableOn_ne_zero` (Radó's theorem, Theorem 8),
  - `Papers.arxiv_2509_05480.differentiableOn_or_isAntiholomorphicOn_of_contDiffOn` (Lemma 9 / Corollary 10),
  - `Papers.arxiv_2509_05480.mdifferentiable_or_mfderiv_antilinear_of_contMDiff_one`.

## Module Map

### Paper Modules (`Papers/arxiv_2509_05480/`)

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2509_05480.LinearRigidity`](Papers/arxiv_2509_05480/LinearRigidity.lean) | Circle-preserving `ℝ`-linear maps `ℂ → ℂ` (Lemma 5), balanced gauges, finite subspace avoidance, and three-line Minkowski gauge rigidity (Lemma 6). |
| [`Papers.arxiv_2509_05480.BoundaryFaces`](Papers/arxiv_2509_05480/BoundaryFaces.lean) | Proper boundary affine faces, linear boundary faces, uniqueness, and invariance under `ℝ`-linear homeomorphisms. |
| [`Papers.arxiv_2509_05480.SlabRigidity`](Papers/arxiv_2509_05480/SlabRigidity.lean) | Finite intersections of complex slabs, minimality criteria, enumeration of linear boundary faces (`ker (T i)`, Lemma 7), and `ℝ`-linear slab-gauge rigidity. |
| [`Papers.arxiv_2509_05480.WirtingerJacobian`](Papers/arxiv_2509_05480/WirtingerJacobian.lean) | Block-matrix `[T][J] = ±[J][T]` characterization, Wirtinger Jacobian matrices `F_z, F_{\bar z}`, setwise antiholomorphicity, and coordinate Radó theorem. |
| [`Papers.arxiv_2509_05480.WirtingerDichotomy`](Papers/arxiv_2509_05480/WirtingerDichotomy.lean) | Scalar and vector-valued `C¹` Radó–Wirtinger holomorphic/antiholomorphic dichotomy and identity principle (Lemma 9 `\label{lemma:C}`, Corollary 10 `\label{lemma:C^n}`). |
| [`Papers.arxiv_2509_05480.WirtingerRigidity`](Papers/arxiv_2509_05480/WirtingerRigidity.lean) | Local-to-global manifold gluing of the `C¹` holomorphic/antiholomorphic dichotomy on connected complex manifolds. |
| [`Papers.arxiv_2509_05480.KosinskiZwonekDomain`](Papers/arxiv_2509_05480/KosinskiZwonekDomain.lean) | Triangle sides `FormsTriangleSides`, tridisc C-set `M_α`, domain `D_{a,b}`, biholomorphism `D_{a,b} ≃ M_{(a,b,1)}`, tautness, Möbius transport, `D_{1/2,1/2} = 𝔻²`, and `F₃` typo counterexamples. |
| [`Papers.arxiv_2509_05480.StantonUniversalSet`](Papers/arxiv_2509_05480/StantonUniversalSet.lean) | Carathéodory sets, minimal Carathéodory universal sets, slab representation `(*)`, and two-functional exclusion on `2`-dimensional Lempert manifolds with `|ℱ| ≥ 3`. |
| [`Papers.arxiv_2509_05480.TridiscCSetDiscs`](Papers/arxiv_2509_05480/TridiscCSetDiscs.lean) | Explicit holomorphic discs through pairs of points and tangent vectors in `tridiscCSet α` and path-connectedness under `FormsTriangleSides α`. |
| [`Papers.arxiv_2509_05480.KosinskiZwonekLempert`](Papers/arxiv_2509_05480/KosinskiZwonekLempert.lean) | Exact invariant distances and metrics on `D_{a,b}`, Lempert property `IsLempertManifold`, minimal `3`-element universal set `{F₁, F₂, F₃}`, and `D_{1/2,1/2} ≃ bidiscOpens`. |
| [`Papers.arxiv_2509_05480.UniversalSetRigidity`](Papers/arxiv_2509_05480/UniversalSetRigidity.lean) | Main Theorem 2, Corollary 3 for `D_{a,b}`, `(1, 1)` joint witness, `(1/2, 1/2)` sharpness counterexample, and Gaussier–Seshadri remark. |
| [`Papers.arxiv_2509_05480`](Papers/arxiv_2509_05480/) | Root export importing all modules of `Papers.arxiv_2509_05480`. |

### Reusable Mathematical Foundations (`PaperLib/`)

| Module | Contents |
|:--- |:--- |
| `PaperLib.Analysis.SeveralComplexVariables.Rado` | Radó's theorem in one and several complex variables and finite-dimensional complex normed spaces. |
| `PaperLib.Geometry.Complex.KobayashiManifold` | Holomorphic discs, Poincaré-normalized Carathéodory distance `c_M`, Lempert function `l_M`, Kobayashi distance `k_M`, `c_M ≤ k_M ≤ l_M`, and biholomorphism invariance. |
| `PaperLib.Geometry.Complex.KobayashiRoyden` | Kobayashi–Royden infinitesimal pseudometric `κ_M`, indicatrix `I_M(p)`, `γ_M ≤ κ_M`, and functoriality. |
| `PaperLib.Geometry.Complex.LempertManifold` | Taut complex manifolds, Lempert manifolds (`l_M = k_M = c_M`, `κ_M = γ_M`), extremal discs, indicatrix convexity/gauge, and Montel tautness criterion. |
| `PaperLib.Geometry.Complex.KobayashiIsometry` | Kobayashi distance and `C¹` metric isometries, `C¹` differentiation (`distance isometry → metric isometry`), anti-holomorphic maps, product irreducibility, and `GaussierSeshadriConjecture`. |
| `PaperLib.Geometry.Complex.KobayashiProductExamples` | Exact invariant distances/metrics and Lempert property on `𝔻` and `𝔻²`, disc rigidity, and the non-(anti)holomorphic bidisc partial-conjugation isometry. |
