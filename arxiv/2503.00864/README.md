# Hilbert Space Factor of Metric Spaces (`arXiv:2503.00864`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Zero-dimensional boundary case in the union-of-splitting-lines characterization

- **Source location**: `Hilbert.tex` (`arXiv:2503.00864`, dated `2025-03-02`), Section 1, Theorem 1.1 (lines 147–156, specifically lines 149–153), and Section 5 (lines 373–376).
- **Note**: Theorem 1.1 explicitly allows the Hilbert space factor $H$ to be zero-dimensional ("a (possibly finite- or zero-dimensional) Hilbert space") and then states:
  > *For any point $x \in X$, the maximal Hilbert space factor $H_x$ (with respect to inclusion) containing $x$ coincides with the union of all splitting lines $\ell \subset X$ containing $x$.*

  When $X$ contains no splitting lines passing through $x$ (so the Hilbert factor $H_x$ is zero-dimensional, $H_x = \{x\}$), the set $\{\ell \subset X \mid x \in \ell \text{ and } \ell \text{ is a splitting line}\}$ is empty. Its union is therefore $\emptyset$ rather than $\{x\} = H_x$. (Whenever $\dim H \ge 1$, at least one splitting line passes through $x$, so $x$ already belongs to the union and the unadjusted statement holds.)
- **Counterexample**: Formalized in [`MainTheorem.lean`](Papers/arxiv_2503_00864/MainTheorem.lean) as `Papers.arxiv_2503_00864.zero_dim_splittingLines_union_counterexample` on the complete, nonempty, nontrivial compact geodesic metric space $X = [0, 1] \subset \mathbb{R}$ (`↥(Set.Icc (0 : ℝ) 1)`) at $x = 0$, proving:
  - `CompleteSpace X`, `Nonempty X`, `Nontrivial X`, and `HasNoSplittingLines X`;
  - `maximalHilbertFactor x = {x}` while `⋃₀ {ℓ : Set X | x ∈ ℓ ∧ IsSplittingLine ℓ} = ∅`;
  - `maximalHilbertFactor x ≠ ⋃₀ {ℓ : Set X | x ∈ ℓ ∧ IsSplittingLine ℓ}`.
- **Amended statements**: Formalized in [`MainTheorem.lean`](Papers/arxiv_2503_00864/MainTheorem.lean):
  - `maximalHilbertFactor_eq_insert_sUnion_splittingLines`:
    $$\mathrm{maximalHilbertFactor}\ x = \{x\} \cup \bigcup \{\ell \subseteq X \mid x \in \ell \wedge \mathrm{IsSplittingLine}\ \ell\},$$
    which holds unconditionally for every complete metric space $X$ and every $x \in X$;
  - `maximalHilbertFactor_eq_sUnion_splittingLines_of_ne_singleton` and `maximalHilbertFactor_eq_sUnion_splittingLines_of_exists`: the unadjusted union identity holds whenever `maximalHilbertFactor x ≠ {x}` (positive Hilbert dimension) or at least one splitting line contains $x$.

### 2. Nonemptiness assumption for uniqueness of Hilbert factors and isometry-group splitting

- **Source location**: `Hilbert.tex` (`arXiv:2503.00864`, dated `2025-03-02`), Section 1, Theorem 1.1 and the isometry-group splitting (lines 147–158), and Section 5 (line 369: *"Fix a point $x \in X$"*).
- **Note**: While the existence decomposition (`exists_hilbertFactor_decomposition`), pointed fiber uniqueness (`hilbertFactor_unique_fibers`), line-free factor uniqueness (`hilbertFactor_unique_lineFree_equiv`), and single-isometry diagonal splitting (`isometry_splits_of_hasNoSplittingLines`) hold unconditionally for every complete metric space including $X = \emptyset$, the paper's proof tacitly assumes $X \neq \emptyset$ by fixing a basepoint $x \in X$ (Section 5, line 369). On $X = \emptyset$, the isometric decomposition $\emptyset \simeq_i \emptyset \times_{\ell^2} H$ holds for *every* real Hilbert space $H$ (for example both $H = \{0\}$ and $H = \mathbb{R}$), so neither uniqueness of the Hilbert factor nor the isometry-group isomorphism $\mathrm{Iso}(\emptyset) \simeq^* \mathrm{Iso}(\emptyset) \times \mathrm{Iso}(\mathbb{R})$ can hold when $X = \emptyset$.
- **Counterexample**: Formalized in [`MainTheorem.lean`](Papers/arxiv_2503_00864/MainTheorem.lean) as `Papers.arxiv_2503_00864.empty_hilbertFactor_unique_and_isometryGroup_counterexample` on $X = \emptyset$ (`Empty`), proving:
  - `CompleteSpace Empty` and `HasNoSplittingLines Empty`;
  - `Nonempty (Empty ≃ᵢ WithLp 2 (Empty × PUnit))` and `Nonempty (Empty ≃ᵢ WithLp 2 (Empty × ℝ))`;
  - `¬ Nonempty (PUnit ≃ᵢ ℝ)` and `¬ Nonempty (PUnit ≃ₗᵢ[ℝ] ℝ)`;
  - `¬ Nonempty ((Empty ≃ᵢ Empty) ≃* (Empty ≃ᵢ Empty) × (ℝ ≃ᵢ ℝ))` and `¬ Nonempty ((Empty ≃ᵢ Empty) ≃ₜ* (Empty ≃ᵢ Empty) × (ℝ ≃ᵢ ℝ))`.
- **Amended statements**: `hilbertFactor_unique_equiv`, `isometryGroupProdMulEquiv`, and `isometryGroupProdContinuousMulEquiv` make the paper's standing `[Nonempty X]` assumption explicit, while `exists_hilbertFactor_decomposition`, `hilbertFactor_unique_fibers`, `hilbertFactor_unique_lineFree_equiv`, and `isometry_splits_of_hasNoSplittingLines` are proved without `[Nonempty X]`.

## Source & Attribution

- **Title**: *Hilbert space factor of metric spaces*
- **Author(s)**: Thomas Foertsch, Alexander Lytchak, Elefterios Soultanis
- **Copyright**: Copyright © 2025 Thomas Foertsch, Alexander Lytchak, Elefterios Soultanis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.00864 (`arXiv:2503.00864v1`, dated `2025-03-02`; no explicit version tag is recorded in `SOURCE_LICENSE.txt`); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Foertsch, Lytchak, and Soultanis's decomposition theorem for complete metric spaces, formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2503_00864`.

Every compiled definition, lemma, proposition, and theorem in `Hilbert.tex` (Sections 1–5, prior to the commented draft material starting at line 385 and `\end{document}`) is formalized on canonical Mathlib $\ell^2$-product spaces (`WithLp 2 (Y × H)`), Hilbert spaces (`NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`), and isometry groups (`X ≃ᵢ X` equipped with the compact-open / pointwise-convergence topology):

- **Factor subsets, closest-point projections, and cofactors** (§2–3.1): `IsLine`, `IsSplittingLine`, `IsFactorSubset`, `factorProj`, `cofactor`, the Pythagorean distance identity, and the canonical $\ell^2$-splitting $X \simeq_i A \times_{\ell^2} B$.
- **Intersections and projections of factor subsets** (§3.2): `factorSubsetProdEquiv` and `factorSubset_prod_of_disjoint_proj`.
- **Constant-speed product splitting and projection dichotomy** (§3.3): self-contained Lean proofs of the cited Foertsch–Lytchak (`[FL, §2.4, Prop. 1.4]`) and Foertsch–Schroeder (`[fs, Prop. 1]`) ingredients (`isConstSpeedLine_fst_snd_of_withLpTwo`, `eq_speed_of_bdd_dist`, `dist_fst_eq_sub_of_isometry_withLpTwo`), yielding `IsFactorSubset.proj_isSplittingLine_or_singleton`.
- **Zorn's Lemma on Hilbert factor subsets** (§4): pre-Hilbert union carrier on an increasing chain, completion to a Hilbert space (`isIsometricToHilbert_chain_closure`), net convergence of projections and cofactors (`isFactorSubset_chain_closure`), and existence of a maximal Hilbert factor subset (`exists_maximal_hilbertFactorSubset`).
- **Main theorem, uniqueness, and isometry group splitting** (§1 & §5):
  - Existence (`exists_hilbertFactor_decomposition`), uniqueness of the line-free factor (`hilbertFactor_unique_lineFree_equiv`), and single-isometry diagonal splitting (`isometry_splits_of_hasNoSplittingLines`) hold for every complete metric space, including the empty space.
  - Uniqueness of the canonical fibers (`hilbertFactor_unique_fibers`) holds at any basepoint $x \in X$ across arbitrary factor universes; uniqueness up to isometric equivalence of both factors and linear isometric equivalence of the Hilbert factor (`hilbertFactor_unique_equiv`), as well as the canonical algebraic and topological group isomorphisms `isometryGroupProdMulEquiv` and `isometryGroupProdContinuousMulEquiv` ($(X \simeq_i X) \simeq_t^* (Y \simeq_i Y) \times (H \simeq_i H)$), explicitly include the paper's standing assumption `[Nonempty X]` (mirroring the fixed basepoint $x \in X$ at line 369; see `## Formalization Notes`).
  - As documented in `## Formalization Notes`, when $H$ is zero-dimensional ($H_x = \{x\}$), no splitting lines pass through $x$, so the empty union of splitting lines through $x$ is $\emptyset$ rather than $\{x\}$; the sharp unconditional identity proved in `MainTheorem.lean` is $H_x = \{x\} \cup \bigcup \{\ell \subseteq X \mid x \in \ell \text{ is a splitting line}\}$ (`maximalHilbertFactor_eq_insert_sUnion_splittingLines`), specializing to the pure union whenever $H_x \neq \{x\}$ or a splitting line passes through $x$.

## Section-to-Module Mapping

| Source Section (`Hilbert.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 (lines 141–145), §2–3.1 (lines 190–220), §3.2, Lemma 3.1 (lines 222–260) | [`FactorSubsets.lean`](Papers/arxiv_2503_00864/FactorSubsets.lean) | `IsLine`, `IsSplittingLine`, `IsFactorSubset`, `factorProj`, `cofactor`, `IsFactorSubset.factorSplittingEquiv`, `IsFactorSubset.cofactor_anti`, `factorSubsetProdEquiv`, `factorSubset_prod_of_disjoint_proj` |
| §3.3, Proposition 3.2 (lines 263–312), §5 (line 375) | [`SplittingLines.lean`](Papers/arxiv_2503_00864/SplittingLines.lean) | `IsConstSpeedLine`, `cauchySchwarz_threePoint_eq`, `isConstSpeedLine_fst_snd_of_withLpTwo`, `eq_speed_of_bdd_dist`, `dist_fst_eq_sub_of_isometry_withLpTwo`, `IsFactorSubset.proj_isSplittingLine_or_singleton`, `IsLine.isSplittingLine_of_hilbert`, `exists_isSplittingLine_mem_pair_of_hilbert` |
| §4, Lemma 4.1 (lines 316–359) | [`ZornMaximal.lean`](Papers/arxiv_2503_00864/ZornMaximal.lean) | `IsIsometricToHilbert`, `hilbertFactorSubsets`, `isometry_realLinear_of_map_zero`, `isIsometricToHilbert_chain_closure`, `isFactorSubset_chain_closure`, `hilbertFactorSubsets_chain_upperBound`, `exists_maximal_hilbertFactorSubset` |
| §1, Theorem 1.1 (lines 147–158), §5 (lines 364–379) | [`MainTheorem.lean`](Papers/arxiv_2503_00864/MainTheorem.lean) | `HasNoSplittingLines`, `maximalHilbertFactor`, `lineFreeFactor`, `hasNoSplittingLines_lineFreeFactor`, `maximalHilbertFactor_eq_insert_sUnion_splittingLines`, `exists_hilbertFactor_decomposition`, `hilbertFactor_unique_fibers`, `hilbertFactor_unique_equiv`, `hilbertFactor_unique_lineFree_equiv`, `isometryGroupProdMulEquiv`, `isometryGroupProdContinuousMulEquiv`, `nonvacuous_hilbertFactor_witness`, `zero_dim_splittingLines_union_counterexample`, `empty_hilbertFactor_unique_and_isometryGroup_counterexample` |
| Statement boundary notes | `## Formalization Notes` | Zero-dimensional boundary note for $H_x$ (`[0, 1]` counterexample) and `[Nonempty X]` note (`Empty` counterexample) |
