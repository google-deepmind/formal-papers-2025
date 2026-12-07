# A Universal Sequence of Tensors for the Asymptotic Rank Conjecture

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2025.64`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *A Universal Sequence of Tensors for the Asymptotic Rank Conjecture* by Petteri Kaski and Mateusz Michałek (ITCS 2025).

## Source & Attribution

- **Title**: *A Universal Sequence of Tensors for the Asymptotic Rank Conjecture*
- **Author(s)**: Petteri Kaski and Mateusz Michałek
- **Copyright**: Copyright © Petteri Kaski and Mateusz Michałek (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2025-64`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2025.64; LIPIcs ITCS 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All definitions and theorems live in `namespace Papers.lipics_itcs_2025_64` and are re-exported by [`Papers/lipics_itcs_2025_64.lean`](Papers/lipics_itcs_2025_64/):

- [`AsymptoticRank.lean`](Papers/lipics_itcs_2025_64/AsymptoticRank.lean): Coordinate tensor rank `tensorRank` over `Cslib.Tensor`, asymptotic rank `asympRank` via submultiplicativity and Fekete's lemma, individual/worst-case/sequence exponents (`tensorExponent`, `supExponent`, `seqExponent`), existence of the limit exponent (`lemma19_tendsto_supExponent`), and the matrix multiplication exponent `omega`.
- [`CompositionBasis.lean`](Papers/lipics_itcs_2025_64/CompositionBasis.lean): Composition basis tensors `compTensor` (`T^{(g)}`), support-localized span `compSpan` (`L_{Δ, q}`), `S_q`-invariance and uniqueness of disjoint-support bases (Lemma 9, Remark 10, Example 11, Definition 12, Corollary 13), dual homogeneous polynomial identification (Lemma 14), and Veronese spanning (Proposition 15, Equation (8)).
- [`UniversalSequences.lean`](Papers/lipics_itcs_2025_64/UniversalSequences.lean): Control of all tensors by the composition basis (Lemma 17, Lemma 29, Corollaries 18, 20, 21), explicit zero-one universal sequences `univSeq` (`𝒰_d`) and `univDeltaSeq` (`𝒰_Δ`), fixed-block decomposition (`compTensor_block_decomp`), Theorems 3 / 23 and 4 / 32, and the diagonal sequence `diagTensor` / `diagSeq` (Theorems 6 / 24).
- [`TightAndMatrixMult.lean`](Papers/lipics_itcs_2025_64/TightAndMatrixMult.lean): Restricted matrix multiplication `mmDelta` (`MM_Δ`), `T^⊠3 ≤ MM_{d^2}` and `T^⊠3 ≤ MM_Δ` (Lemmas 25, 26, 30), `σ(T) ≤ 2 ω / 3`, Corollary 27, repaired and literal-refuted Corollary 31, tight sets and tight tensors (`IsTightSet`, `IsTightTensor`), Strassen's Asymptotic Rank Conjecture (Conjecture 1), and the explicit tight universal sequence `tightUnivSeq` (`𝒯_d`, Definition 33, Theorems 5 / 34).
- [`SpechtDecomp.lean`](Papers/lipics_itcs_2025_64/SpechtDecomp.lean): Partition combinatorics (`I(p, d)`, `λ!`, `D(λ)`, tuple frequency profiles), Lemma 35 (Kostka positivity ↔ dominance and restriction to `≤ d` parts), and finite direct sums / multiplicity representations in `FDRep ℂ G`.
- [`SpechtTensors.lean`](Papers/lipics_itcs_2025_64/SpechtTensors.lean): Symmetric-group representation theory of `(ℂ^{d^p})^{⊗ 3}` built on `TauCeti`'s complex Specht modules and Young's rule: Equations (9)–(12), Definition 36, Remark 37, Corollary 38 (universality of invariant Specht tensors), and Remark 39.
- [`SecantEquations.lean`](Papers/lipics_itcs_2025_64/SecantEquations.lean): Homogeneous polynomial equations on tensor subsets (Proposition 40), general asymptotic rank bounds from absence of low-degree equations (Corollary 42, projective Theorem 8, subspace Theorem 44), topological border rank `borderRank` and secant loci `secantLocus` over complete nontrivially normed fields (Corollary 41, border-rank Corollary 21), and the verified numerical bound in Example 45 (`18 * ((7^3 - 1 + 186999).choose (7^3 - 1))^(1/186999) < 18.25`).

## Item-by-Item Index

| Paper Item | Lean Declaration | Module |
| --- | --- | --- |
| Conjecture 1 (Strassen's ARC) | `StrassenAsymptoticRankConjecture`, `strassenARC_iff_tightExponent_eq_one` | `TightAndMatrixMult.lean` |
| Conjecture 2 (Extended ARC) | `ExtendedAsymptoticRankConjecture`, `extendedARC_iff_supExponent_eq_one` | `UniversalSequences.lean` |
| Theorem 3 / Theorem 23 (`σ(𝒰_d) = σ(d)`) | `theorem3_theorem23_universal` | `UniversalSequences.lean` |
| Theorem 4 / Theorem 32 (`σ(𝒰_Δ) = σ(Δ)`) | `theorem4_theorem32_support_universal` | `UniversalSequences.lean` |
| Theorem 5 / Theorem 34 (`σ(𝒯_d) = σ(Tight_d)`) | `theorem5_theorem34_tight_universal` | `TightAndMatrixMult.lean` |
| Theorem 6 / Theorem 24 (Diagonal sequence) | `theorem6_theorem24_diagonal` | `UniversalSequences.lean` |
| Definition 7 (`T^{(g)}`) | `compTensor`, `compTensor_zero_or_one` | `CompositionBasis.lean` |
| Theorem 8 (Projective secant equations) | `theorem8_projective_asympRank_bound` | `SecantEquations.lean` |
| Lemma 9 (Properties of `T^{(g)}`) | `lemma9_orbit_indicator`, `compTensor_disjoint_support`, `lemma9_minimal_support` | `CompositionBasis.lean` |
| Remark 10 (Marginal invariant subspaces) | `remark10_marginal_support` | `CompositionBasis.lean` |
| Example 11 (Small Coppersmith–Winograd) | `example11_small_cw` | `CompositionBasis.lean` |
| Definition 12 (`L_{d, q}`, `L_{Δ, q}`) | `compSpan`, `fullCompSpan`, `compBasis`, `finrank_fullCompSpan` | `CompositionBasis.lean` |
| Corollary 13 (`S_q`-invariants & uniqueness) | `corollary13_permInvariant_eq_fullCompSpan`, `corollary13_unique_disjoint_basis` | `CompositionBasis.lean` |
| Lemma 14 (Dual = homogeneous polynomials) | `lemma14_dual_eval_injective`, `lemma14_dualEquivPolyFun`, `bijective_dualToHomogPoly` | `CompositionBasis.lean` |
| Proposition 15 (`L_{d, q} = span(im K_{d, q})`) | `proposition15_span_tpow`, `proposition15_span_tpow_supported`, `exists_compTensor_eq_sum_tpow` | `CompositionBasis.lean` |
| Lemma 17 & Lemma 29 (Rank control via `T^{(g)}`) | `lemma17_rank`, `lemma17_asympRank_root`, `lemma29_rank`, `lemma29_asympRank_root` | `UniversalSequences.lean` |
| Corollary 18 (Composition basis suffices for ARC) | `corollary18_compBasis_suffices` | `UniversalSequences.lean` |
| Lemma 19 (Limit exponent exists) | `lemma19_tendsto_supExponent` | `AsymptoticRank.lean` |
| Corollary 20 (`T^{(g)}` governs `σ(d)`) | `corollary20_compBasis_governs_exponents` | `UniversalSequences.lean` |
| Corollary 21 (Dichotomy) | `corollary21_dichotomy`, `corollary21_dichotomy_with_borderRank` | `UniversalSequences.lean`, `SecantEquations.lean` |
| Definition 22 (`𝒰_d`) | `univDeltaSeq`, `univSeq` | `UniversalSequences.lean` |
| Lemma 25 (`T^⊠3 ≤ MM_{d^2}`, `σ(T) ≤ 2 ω / 3`) | `lemma25_isRestriction_tpow_three_mm_sq`, `lemma25_tensorExponent_le_two_thirds_omega` | `TightAndMatrixMult.lean` |
| Lemma 26 (`T^⊠(3k) ≤ MM_{d^{2k}}`) | `lemma26_isRestriction_tpow_three_mul_mm` | `TightAndMatrixMult.lean` |
| Corollary 27 (`R(T^{(g)})` via `R(MM_{d^{2k}})`) | `corollary27_tensorRank_compTensor_le_mm` | `TightAndMatrixMult.lean` |
| Lemma 30 (`T^⊠3 ≤ MM_Δ`) | `mmDelta`, `lemma30_isRestriction_tpow_three_mmDelta` | `TightAndMatrixMult.lean` |
| Corollary 31 (Repaired & literal counterexample) | `corollary31_repaired`, `corollary31_literal_false` | `TightAndMatrixMult.lean` |
| Definition 33 (`𝒯_d`) | `tightUnivTensor`, `tightUnivSeq`, `isTightTensor_tightUnivTensor` | `TightAndMatrixMult.lean` |
| Equation (9) (`ℂ^{d^p}` into `M^μ`) | `eq9_single_leg_iso`, `eq9_triple_iso` | `SpechtTensors.lean` |
| Equation (10) (Young's rule over `ℂ`) | `eq10_young_rule_iso` | `SpechtTensors.lean` |
| Lemma 35 (`K_{α, μ} ≠ 0 ↔ α ⊵ μ`, `≤ d` parts) | `lemma35_kostkaNumber_ne_zero_iff`, `lemma35_card_parts_le` | `SpechtDecomp.lean` |
| Equation (11) (Specht decomposition of `(ℂ^{d^p})^{⊗ 3}`) | `eq11_single_leg_specht_iso`, `eq11_specht_decomp_iso` | `SpechtTensors.lean` |
| Definition 36 & Remark 37 (Invariant Specht tensors) | `InvariantSpechtSpace`, `kroneckerCoeff`, `remark37_finrank_invariantSpechtSpace` | `SpechtTensors.lean` |
| Equation (12) (Exact dimension identity) | `eq12_dimension_identity` | `SpechtTensors.lean` |
| Corollary 38 (Universality of invariant Specht tensors) | `corollary38_specht_universality` | `SpechtTensors.lean` |
| Remark 39 (`2 ω / 3` bound on invariant Specht tensors) | `remark39_specht_rank_upper_bound` | `SpechtTensors.lean` |
| Proposition 40 (Span iff no vanishing degree-`p` poly) | `proposition40_span_iff_no_vanishing_poly` | `SecantEquations.lean` |
| Corollary 41 (Secant equations → rank & `R̃` bounds) | `corollary41_secant_equations` | `SecantEquations.lean` |
| Corollary 42 (Affine implicit rank bound) | `corollary42_asympRank_bound_of_no_vanishing_poly` | `SecantEquations.lean` |
| Theorem 44 (Subspace Veronese bound) | `theorem44_subspace_asympRank_bound` | `SecantEquations.lean` |
| Example 45 (`ℂ^7 ⊗ ℂ^7 ⊗ ℂ^7`, bound `< 18.25`) | `example45_numerical_bound` | `SecantEquations.lean` |

## Upstream Dependencies Used

- `CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic` (`Cslib.Tensor`, `Tensor.restrict`, `Tensor.IsRestriction`, `Tensor.unit`, `Tensor.Rank`, `Tensor.mm`, `Tensor.tprod`, `Tensor.tprodPi`, `Tensor.tpow`, `Tensor.dsum`, `Tensor.reindex`)
- `CslibFrontier.Foundations.LinearAlgebra.Tensor.Indicator`
- `TauCeti.RepresentationTheory.Symmetric.Specht.Complex` (`TauCeti.spechtModuleℂ`, `TauCeti.character_spechtModuleℂ_intCast`)
- `TauCeti.RepresentationTheory.Symmetric.PermutationModule.Basic` and `YoungRule` (`TauCeti.permutationModuleFDRep`, `TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar`)
- `TauCeti.RepresentationTheory.CharacterTable.Determined` (`FDRep.nonempty_iso_of_character_eq`, `FDRep.finrank_hom_eq_sum_of_character_eq`)
- `TauCeti.Combinatorics.Young.Kostka` and `TauCeti.Combinatorics.Enumerative.Partition.BoxMove` (`TauCeti.kostkaNumber`, `TauCeti.dominates_of_kostkaNumber_ne_zero`, `Nat.Partition.dominates_iff_reflTransGen_isBoxMove`)

## Formalization Notes

1. **Corollary 31 (missing exponent `k`)**: In the source paper, Corollary 31 writes $R(T^{(g)}) \le R(\mathrm{MM}_\Delta)\binom{|\Delta|-1+3k}{|\Delta|-1}$ rather than raising $R(\mathrm{MM}_\Delta)$ to the $k$-th power (or using $R(\mathrm{MM}_\Delta^{\boxtimes k})$) as required by taking the $k$-th Kronecker power of Lemma 30 ($T^{\boxtimes 3} \le \mathrm{MM}_\Delta$). In [`TightAndMatrixMult.lean`](Papers/lipics_itcs_2025_64/TightAndMatrixMult.lean), we formalize both the sharp repaired inequality (`corollary31_repaired`) and a compiling refutation of the literal printed bound over every field `F` (`corollary31_literal_false`), using $d = 2$, $\Delta = \{(0,0,0), (1,1,1)\}$, $k = 3$ ($3k = 9$), and $g(0,0,0) = 4$, $g(1,1,1) = 5$, where $R(\mathrm{MM}_\Delta) \le 8$ and $\binom{10}{1} = 10$ give $80 < 126 \le R(T^{(g)})$.
2. **Theorem 5 / Theorem 34 notation**: In the source text, Theorem 5 and Theorem 34 contain a minor typographical repetition writing $\sigma(\mathcal{T}_d) = \sigma(\mathcal{T}_d)$ where the intended equality is $\sigma(\mathcal{T}_d) = \sigma(\mathrm{Tight}_d)$, proved as `theorem5_theorem34_tight_universal`.
3. **Field-cardinality hypotheses**: Proposition 40, Corollary 42, Theorem 8, and Theorem 44 are formulated for formal homogeneous polynomials (`MvPolynomial`), where the isomorphism between `L_{Δ, p}^*` and homogeneous degree-`p` polynomials (`bijective_dualToHomogPoly`) holds over every field `F` without requiring $|F| > p$. Results that evaluate polynomials on the affine space $F^\Delta$ (Lemma 14, Proposition 15, Equation (8), Corollary 27, Corollary 31) retain the sharp hypothesis `(q : ENat) < ENat.card F` (or `((3 * k : ℕ) : ENat) < ENat.card F`), and the universal-sequence theorems (Theorems 3, 4, 5, 23, 32, 34) assume `[Infinite F]`.
4. **Border rank and secant loci**: For Corollary 41 and the border-rank variant of Corollary 21, the $n$-th secant locus `secantLocus 𝕜 d n` is defined as the metric closure of `{T | Tensor.Rank n T}` over any complete nontrivially normed field `𝕜` (specializing immediately to `ℂ` and `ℝ`). Over `ℂ`, the Euclidean closure coincides with the Zariski closure of a constructible set, matching the geometric secant variety $\sigma_n(X)$.
5. **Degenerate base `d = 1`**: Because $\log_1$ is undefined, `tensorExponent` uses the explicit `d^((σ + e(p)) p)` infimum characterization from Section 2, which evaluates to `0` at `d = 1` (proved in `tensorExponent_one` and `supExponent_one`). Every theorem comparing `σ(d)` with `log_d R̃` or with `2 ω / 3` handles `d = 1` cleanly or explicitly assumes `2 ≤ d` where nontriviality of `log_d` is required (such as `corollary38_specht_universality`).
6. **Example 45**: The arithmetic inequality $18 \binom{7^3 - 1 + 186999}{7^3 - 1}^{1/186999} < 18.25$ is proved unconditionally in `example45_numerical_bound`; combined with `corollary41_secant_equations`, it yields $\widetilde{R}(T) < 18.25$ for every $T \in (\mathbb{C}^7)^{\otimes 3}$ conditional on the cited geometric fact that no nonzero homogeneous polynomial of degree $186999$ vanishes on $\sigma_{18}((\mathbb{P}^6)^3)$.
7. **Corollary 38 (infimum variable)**: In the source text, Corollary 38 prints the bound $d^{\sigma(d)p + o(p)}$ inside the infimum defining $\sigma(d)$ rather than using the bound variable $\tau$ (i.e., $d^{\tau p + o(p)}$). In [`SpechtTensors.lean`](Papers/lipics_itcs_2025_64/SpechtTensors.lean), `spechtExponentSet` and `corollary38_specht_universality` formalize the intended infimum over $\tau$ with upper bound $d^{(\tau + e(p))p}$.
