# $2$-Strong Uniqueness in Complex Polytope Norms, Their Duals, and Minimal Projections (`arXiv:2504.03542`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tomasz Kobos and Grzegorz Lewicki, *"$2$-strong uniqueness of a best approximation and of minimal projections in complex polytope norms and their duals"*, `arXiv:2504.03542`, *Journal of Approximation Theory* (2026), DOI [`10.1016/j.jat.2025.106245`](https://doi.org/10.1016/j.jat.2025.106245).

## Formalization Notes

None.

All compiled theorem, lemma, observation, and example statements in `2StrongUniquenessJATSource.tex` (`arXiv:2504.03542`, DOI `10.1016/j.jat.2025.106245`) hold as formalized under the paper's standing assumptions (spaces of dimension at least two and proper nontrivial subspaces).

## Source & Attribution

- **Title**: *$2$-strong uniqueness of a best approximation and of minimal projections in complex polytope norms and their duals*
- **Author(s)**: Tomasz Kobos, Grzegorz Lewicki
- **Copyright**: Copyright © 2026 Tomasz Kobos, Grzegorz Lewicki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.03542 (`arXiv:2504.03542v3`); DOI: https://doi.org/10.1016/j.jat.2025.106245; Journal of Approximation Theory (Rank #169)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: Covers all compiled definitions, lemmas, theorems, examples, observations, and mathematical remarks up to `\end{document}` (`942` lines) in `2StrongUniquenessJATSource.tex`. All paper-specific declarations live inside `namespace Papers.arxiv_2504_03542`.
- **Canonical shared carriers**: Built on `Mathlib` normed spaces, `PiLp`, `C(K, ℂ)`, `StrongDual`, `absConvexHull`, and `LinearMap.trace`, together with `PaperLib.Analysis.Normed.BestApproximation`, `PaperLib.Analysis.NormedSpace.Polyhedral`, `PaperLib.Analysis.PolyhedralBanach.*`, `PaperLib.Analysis.BanachLocalTheory.ProjectionConstant`, `PaperLib.Analysis.NormedSpace.Auerbach`, `PaperLib.Topology.ContinuousMap.ExtremePoints`, `TauCeti.Analysis.Convex.Caratheodory`, and the paper-independent strong-uniqueness library `PaperLib.Analysis.Normed.StrongUniqueness`.

## Module Map

- **`PaperLib.Analysis.Normed.StrongUniqueness`**: Paper-independent strong-uniqueness definitions (`IsStronglyUniqueBestApproxWith`, `IsStronglyUniqueBestApprox`), exponent monotonicity, inner-product `2`-strong uniqueness, shift and linear-isometry invariance, finite-dimensional localization, Smarzewski's quadratic criterion, the Sudolski–Wójcik real polyhedral theorem, and sharpness witnesses.
- **`Papers.arxiv_2504_03542`** (`Papers/arxiv_2504_03542.lean`): Root module exporting all eleven formalization modules below.
- **`Papers.arxiv_2504_03542.PolytopeNorms`**: Complex polytope norms and adjoint complex polytope norms (`IsVertexSystem`, `IsComplexPolytope`, `IsFacetSystem`, `IsAdjointComplexPolytope`), dual characterization, `ℓ₁^n`/`ℓ_∞^n` instances, `lemcomplex`, `lemface`, and disjointness (`twrnorms`).
- **`Papers.arxiv_2504_03542.AdjointBestApprox`**: Sudolski–Wójcik theorem (`twrsudolskiwojcik`), Singer functional criterion (`lemfunkcjonal`), adjoint facet characterizations (`charadjoint_bestApprox`, `charadjoint_uniqueBestApprox`), `1`-dimensional `2`-strong uniqueness (`obs1dim`), and the `ℓ_∞^4`/`ℓ_∞^n` counterexamples (`counterexample_*`).
- **`Papers.arxiv_2504_03542.PolytopeBestApprox`**: Complex modulus estimates (`ineqcompl`, `ineqcompl2`), vertex-system best-approximation characterizations (`lemchar_*`), localization (`lemcompact`), `2`-strong and `1`-strong uniqueness in complex `ℓ₁^n` (`twrl1`, `twrl1_one_iff_criticalSphere_empty`), and sharpness for `4 ≤ n` (`l1Example_*`).
- **`Papers.arxiv_2504_03542.RealSubspaces`**: Real forms, real subspaces, and real functionals (`realSpan`, `realPartOf`, `imagPartOf`, `IsRealSubspaceOf`, `IsRealFunctionalOf`, `IsRealSubspace`, `realcond_tfae`, `isRealSubspaceOf_tfae`).
- **`Papers.arxiv_2504_03542.GeneralRealApprox`**: `2`-strong uniqueness for `(1, …, 1)` in real subspaces of `ℓ_∞^n` (`lem1`) and the general extreme-point `2`-strong uniqueness theorem (`twr2strgeneral`).
- **`Papers.arxiv_2504_03542.ContinuousFuncExample`**: Application of `twr2strgeneral` to `C(D̄ ∪ {±1 ± i}, ℂ)` (`ckExample_isStronglyUniqueBestApprox`).
- **`Papers.arxiv_2504_03542.RealFormPolytope`**: Polyhedral real forms, real norming witnesses, and real-part dominance (`lemreal_of_isVertexSystem`, `lemreal_of_isFacetSystem`).
- **`Papers.arxiv_2504_03542.RealPolytopeApprox`**: `2`-strong uniqueness and adjoint exponent sharpness for real subspaces (`twrpolytope_of_isVertexSystem`, `twrpolytope_of_isFacetSystem`) and `1`-strong uniqueness in complex `ℓ₁^n` (`twrl12`).
- **`Papers.arxiv_2504_03542.ChalmersMetcalf`**: Minimal projections, operator-best-approximation reductions, Smarzewski's lemma (`isStronglyUniqueBestApprox_two_of_strictConvexComb`), Chalmers–Metcalf operators and trace identity, hyperplane criterion (`lemproj`), complex Odyniec theorem (`twrcompl`), and `1`-dimensional `ℓ_p^n` sharpness (`example1dim_*`).
- **`Papers.arxiv_2504_03542.LinftyMinimalProj`**: Uniqueness, norm `1 + λ`, `2`-strong uniqueness, and failure for `α < 2` for hyperplanes of complex `ℓ_∞^n` (`twrlinfty_exists_unique`, `twrlinfty`).
- **`Papers.arxiv_2504_03542.PolytopeProjections`**: `2`-strong uniqueness of minimal projections onto real subspaces (`twrprojreal_*`), complex `ℓ₁^n` hyperplanes (`twrl1proj`, `twrl1proj_strongDual`), and `1`-dimensional subspaces of `ℓ_∞^n` and `ℓ₁^n` (`unique_isMinimalProj_iff_two_stronglyUnique_*`).

## Source Correspondence

| Source item (`2StrongUniquenessJATSource.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| α-strong uniqueness (`L74–76`) & `λ(Y, X)` (`L118–120`) | `StrongUniqueness`, `ChalmersMetcalf` | `NormedSpace.IsStronglyUniqueBestApproxWith`, `IsStronglyUniqueBestApprox`, `IsLinearProj`, `IsMinimalProj`, `IsStronglyUniqueMinimalProj` |
| Theorem `twrsudolskiwojcik` (`L83–86`) | `StrongUniqueness`, `AdjointBestApprox` | `Submodule.isStronglyUniqueBestApprox_one_of_isPolyhedral_of_metricProjSet_eq_singleton`, `twrsudolskiwojcik` |
| Complex polytope & adjoint polytope norms (`L94–113`, `L122–123`) | `PolytopeNorms` | `IsVertexSystem`, `IsEssentialVertexSystem`, `IsComplexPolytope`, `IsFacetSystem`, `IsEssentialFacetSystem`, `IsAdjointComplexPolytope`, `isVertexSystem_dual_iff_isFacetSystem` |
| Lemma `lemcomplex` (`L136–141`) | `PolytopeNorms` | `lemcomplex` |
| Lemma `lemface` (`L153–158`) | `PolytopeNorms` | `lemface` |
| Theorem `twrnorms` (`L189–192`) | `PolytopeNorms` | `twrnorms` |
| Lemma `lemfunkcjonal` (`L217–220`) | `AdjointBestApprox` | `lemfunkcjonal` |
| Lemma `charadjoint` (`L224–229`) | `AdjointBestApprox` | `charadjoint_bestApprox`, `charadjoint_uniqueBestApprox` |
| Observation `obs1dim` (`L254–257`) | `AdjointBestApprox` | `obs1dim` |
| Example `counterexample` (`L271–293`) & `ℓ_∞^n` extension (`L295`) | `AdjointBestApprox` | `counterexample_uniqueBestApprox`, `counterexample_not_two_stronglyUnique`, `counterexample_not_lt_four_stronglyUnique`, `counterexample_fin_ge_four` |
| Lemma `ineqcompl` (`L299–304`) | `PolytopeBestApprox` | `ineqcompl`, `ineqcompl_eq_iff`, `ineqcompl_eq_imp_im`, `ineqcompl_eq_imp` |
| Lemma `lemchar` (`L315–326`) & `m = N` remark (`L328–329`) | `PolytopeBestApprox` | `lemchar_support_bestApprox`, `lemchar_support_uniqueBestApprox`, `lemchar_bestApprox`, `lemchar_uniqueBestApprox`, `lemchar_bestApprox_all_ne_zero`, `lemchar_piLp_one_*` |
| Lemma `ineqcompl2` (`L364–368`) | `PolytopeBestApprox` | `ineqcompl2`, `ineqcompl2_abs` |
| Lemma `lemcompact` (`L390–395`) | `StrongUniqueness`, `PolytopeBestApprox` | `Submodule.exists_pos_forall_norm_sub_ge_add_mul_norm`, `lemcompact` |
| Theorem `twrl1` (`L405–408`) | `PolytopeBestApprox` | `twrl1` |
| Remark on 1-strong uniqueness via critical sphere (`L450–452`) | `PolytopeBestApprox` | `l1CriticalSphere`, `twrl1_one_iff_criticalSphere_empty` |
| Example on `ℓ₁^n` (`n ≥ 4`) sharpness (`L456–469`) | `PolytopeBestApprox` | `l1Example_uniqueBestApprox`, `l1Example_two_stronglyUnique`, `l1Example_not_lt_two_stronglyUnique` |
| Lemma `realcond` (`L478–487`) | `RealSubspaces` | `isRealSubspaceOf_tfae`, `realcond_tfae`, `IsRealSubspaceOf.exists_dual_annihilators` |
| Lemma `lem1` (`L502–505`) | `GeneralRealApprox` | `lem1` |
| Theorem `twr2strgeneral` (`L540–555`) | `GeneralRealApprox` | `twr2strgeneral` |
| Example in `C(D̄ ∪ {±1 ± i})` (`L576–579`) | `ContinuousFuncExample` | `ckExample_isStronglyUniqueBestApprox` |
| Lemma `lemreal` (`L583–586`) | `RealFormPolytope` | `lemreal_of_isVertexSystem`, `lemreal_of_isFacetSystem` |
| Theorem `twrpolytope` (`L603–606`) | `RealPolytopeApprox` | `twrpolytope_of_isVertexSystem`, `twrpolytope_of_isFacetSystem` |
| Theorem `twrl12` (`L673–676`) | `RealPolytopeApprox` | `twrl12` |
| Projection reduction (`L697–700`) & Chalmers–Metcalf trace (`L723–731`) | `ChalmersMetcalf` | `isMinimalProj_iff_zero_mem_metricProjSet`, `isStronglyUniqueMinimalProj_iff_isStronglyUniqueBestApprox`, `IsChalmersMetcalfOperator`, `exists_chalmersMetcalfOperator`, `trace_eq_norm_of_isChalmersMetcalfOperator` |
| Lemma `lem2strong` (`L703–708`, Smarzewski) | `StrongUniqueness`, `ChalmersMetcalf` | `Submodule.isStronglyUniqueBestApprox_two_of_convex_combination_total`, `isStronglyUniqueBestApprox_two_of_strictConvexComb` |
| Lemma `lemproj` (`L736–741`) | `ChalmersMetcalf` | `lemproj`, `lemproj_of_injective` |
| Theorem `twrcompl` (`L748–751`) | `ChalmersMetcalf` | `twrcompl`, `twrcompl_exists_unique` |
| Example `example1dim` (`L770–781`) | `ChalmersMetcalf` | `example1dim_unique_minimalProj`, `example1dim_not_isStronglyUniqueMinimalProj` |
| Theorem `twrlinfty` (`L786–789`) | `LinftyMinimalProj` | `twrlinfty_exists_unique`, `twrlinfty` |
| Theorem `twrprojreal` (`L843–846`) | `PolytopeProjections` | `twrprojreal_of_isVertexSystem`, `twrprojreal_of_isEssentialVertexSystem`, `twrprojreal_of_isFacetSystem`, `twrprojreal_of_isEssentialFacetSystem` |
| Theorem `twrl1proj` (`L903–906`) & 1-dim remark (`L914`) | `PolytopeProjections` | `twrl1proj`, `twrl1proj_strongDual`, `unique_isMinimalProj_iff_two_stronglyUnique_pi`, `unique_isMinimalProj_iff_two_stronglyUnique_piLp_one` |
