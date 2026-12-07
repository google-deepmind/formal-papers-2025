module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jozsef Solymosi, "On the Turán number of the $G_{3\times 3}$ in linear hypergraphs",
arXiv:2504.16973v3, https://arxiv.org/abs/2504.16973. Original paper copyright (c) 2025 Jozsef
Solymosi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Grid
public import Papers.arxiv_2504_16973.SubsetCovering

/-!
# Covering-Lemma and Nine-Vertex `2`-Core Errata and Repaired Bounds

This module records machine-checked counterexamples and sharp repaired theorems for the
Section 2 covering-lemma error term (`main.tex`, lines 141--187) and the Section 3 nine-vertex
`2`-core containment statement (`main.tex`, line 210) from József Solymosi,
*On the Turán number of the $G_{3\times 3}$ in linear hypergraphs* (`arXiv:2504.16973v3`), reusing
`coveringCount` and `covering_lemma` from `Papers.arxiv_2504_16973.SubsetCovering`:

1. **Section 2, Covering-Lemma Error Bound (lines 141--187)**:
   - `two_mul_card_eq_choose_two_iff_four_dvd`: `|H| = (1/2) * C(N, 2)` requires `4 ∣ N * (N - 1)`.
   - `covering_error_counterexample_nine`, `covering_error_counterexample_hundred`: concrete valid
     `N` with `4 ∣ N * (N - 1)` where the claimed bound
     `⌈E_N⌉ / (N + k)^2 = 1/12 - δ_N` with `δ_N ≤ 4 / (9 N^2)` fails (`1/156 > 4/729` at `N = 9`,
     `1/1875 > 1/22500` at `N = 100`).
   - `coveringExpectation_div_sq_even`, `coveringExpectation_div_sq_odd`,
     `sharp_coveringLowerBound`, and `exists_subset_coveringCount_sharp`: repaired exact and
     uniform `1 / 12 - (12 * N)⁻¹` (and `1 / 12 - (6 * N)⁻¹`) lower bounds.
2. **Section 3, `9`-Vertex `2`-Core Containment Claim (line 210)**:
   - `sevenEdgeLinearTwoCore_counterexample`: `sevenEdgeLinearTwoCore` is a `7`-edge linear
     `3`-uniform `2`-core on `Fin 9` into which neither `gridHypergraph 3` nor `prismHypergraph`
     embeds.
   - `gridHypergraph_three_and_prismHypergraph_properties` and `two_core_nine_vertices_repaired`:
     repaired classification at `6` hyperedges.

## Main declarations

All declarations live in `namespace Papers.arxiv_2504_16973`:

- `coveringExpectation`, `coveringLowerBound`, `coveringErrorClaim`,
  `two_mul_card_eq_choose_two_iff_four_dvd`, `covering_error_counterexample_nine`,
  `covering_error_counterexample_hundred`, `coveringExpectation_div_sq_even`,
  `coveringExpectation_div_sq_odd`, `sharp_coveringLowerBound`, `exists_subset_coveringCount_sharp`
- `sevenEdgeLinearTwoCore_counterexample`, `gridHypergraph_three_and_prismHypergraph_properties`,
  `two_core_nine_vertices_repaired`

## Source correspondence

- `main.tex`:
  - Section 2, Lemma and proof (lines 141--189): divisibility `4 ∣ N * (N - 1)` and covering
    error bound `δ_N`.
  - Section 3 (line 210): `9`-vertex `2`-core containment assertion for `gridHypergraph 3` and
    `prismHypergraph`.

## Formalization Notes

Two discrepancies in Sections 2 and 3 of `main.tex` are witnessed
and repaired in this module; Appendix discrepancies appear in `AppendixIdentities.lean` and
`AppendixCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2504_16973

open Finset TauCeti

/-! ### Part 1: Section 2 Covering-Lemma Divisibility & Error Bound (lines 141--189) -/

section CoveringLemmaErrata

/-- The real expectation `(2kN - k^2 - k) / 4` appearing in the Section 2 covering lemma
(`main.tex`, line 166). -/
noncomputable def coveringExpectation (N k : ℕ) : ℝ :=
  (2 * (k : ℝ) * N - (k : ℝ) ^ 2 - k) / 4

/-- Definitional unfolding of `coveringExpectation`. -/
lemma coveringExpectation_def (N k : ℕ) :
    coveringExpectation N k = (2 * (k : ℝ) * N - (k : ℝ) ^ 2 - k) / 4 := by rfl

/-- The rounded lower bound `⌈(2kN - k^2 - k) / 4⌉ / (N + k)^2` on `c(S)` (`main.tex`, line
180). -/
noncomputable def coveringLowerBound (N k : ℕ) : ℝ :=
  (⌈coveringExpectation N k⌉ : ℝ) / ((N : ℝ) + k) ^ 2

/-- Definitional unfolding of `coveringLowerBound`. -/
lemma coveringLowerBound_def (N k : ℕ) :
    coveringLowerBound N k = (⌈coveringExpectation N k⌉ : ℝ) / ((N : ℝ) + k) ^ 2 := by rfl

/-- The error expression `δ_N = (⌈E_N⌉ - E_N) / (N + k)^2` asserted in `main.tex`, line 186. -/
noncomputable def coveringErrorClaim (N k : ℕ) : ℝ :=
  ((⌈coveringExpectation N k⌉ : ℝ) - coveringExpectation N k) / ((N : ℝ) + k) ^ 2

/-- Definitional unfolding of `coveringErrorClaim`. -/
lemma coveringErrorClaim_def (N k : ℕ) :
    coveringErrorClaim N k =
      ((⌈coveringExpectation N k⌉ : ℝ) - coveringExpectation N k) / ((N : ℝ) + k) ^ 2 := by rfl

/-- A family `H ⊆ univ.powersetCard 2` on `Fin N` satisfying `2 * #H = N.choose 2` exists if and
only if `4 ∣ N * (N - 1)`. -/
theorem two_mul_card_eq_choose_two_iff_four_dvd (N : ℕ) :
    (∃ H : Finset (Finset (Fin N)), H ⊆ univ.powersetCard 2 ∧ 2 * #H = N.choose 2) ↔
      4 ∣ N * (N - 1) := by
  have hchoose : 2 * N.choose 2 = N * (N - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self N))
  constructor
  · rintro ⟨H, _, hcard⟩; exact ⟨#H, by omega⟩
  · rintro ⟨m, hm⟩
    have hm_le : m ≤ #(univ.powersetCard 2 : Finset (Finset (Fin N))) := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]; omega
    obtain ⟨H, hH_sub, hH_card⟩ := exists_subset_card_eq hm_le
    exact ⟨H, hH_sub, by omega⟩

/-- Counterexample at `N = 9` (`4 ∣ 9 * (9 - 1)`, `k = 4`): a valid half-complete `2`-graph `H` on
`Fin 9` exists, yet `coveringLowerBound 9 4 = 1 / 13 ≠ 1 / 12 - coveringErrorClaim 9 4` and the
actual deficit `1 / 12 - 1 / 13 = 1 / 156` strictly exceeds `4 / (9 * 9^2) = 4 / 729`. -/
theorem covering_error_counterexample_nine :
    4 ∣ 9 * (9 - 1) ∧
      (∃ H : Finset (Finset (Fin 9)), H ⊆ univ.powersetCard 2 ∧ 2 * #H = (9 : ℕ).choose 2) ∧
      coveringLowerBound 9 (9 / 2) = 1 / 13 ∧
      coveringErrorClaim 9 (9 / 2) = 0 ∧
      coveringLowerBound 9 (9 / 2) ≠ 1 / 12 - coveringErrorClaim 9 (9 / 2) ∧
      4 / (9 * (9 : ℝ) ^ 2) < 1 / 12 - coveringLowerBound 9 (9 / 2) := by
  have hdvd : 4 ∣ 9 * (9 - 1) := by decide
  have hex := (two_mul_card_eq_choose_two_iff_four_dvd 9).mpr hdvd
  have hE : coveringExpectation 9 (9 / 2) = (13 : ℤ) := by rw [coveringExpectation_def]; norm_num
  have hceil : (⌈coveringExpectation 9 (9 / 2)⌉ : ℤ) = 13 := by rw [hE, Int.ceil_intCast]
  have hL : coveringLowerBound 9 (9 / 2) = 1 / 13 := by rw [coveringLowerBound_def, hceil]; norm_num
  have hdelta : coveringErrorClaim 9 (9 / 2) = 0 := by
    rw [coveringErrorClaim_def, hceil, hE]; norm_num
  refine ⟨hdvd, hex, hL, hdelta, ?_, ?_⟩ <;> [rw [hL, hdelta]; rw [hL]] <;> norm_num

/-- Counterexample at `N = 100` (`4 ∣ 100 * (100 - 1)`, `k = 50`): a valid half-complete `2`-graph
`H` on `Fin 100` exists, yet `coveringLowerBound 100 50 = 207 / 2500` differs from
`1 / 12 - coveringErrorClaim 100 50`, and the deficit `1 / 12 - 207 / 2500 = 1 / 1875` strictly
exceeds `4 / (9 * 100^2) = 1 / 22500`. -/
theorem covering_error_counterexample_hundred :
    4 ∣ 100 * (100 - 1) ∧
      (∃ H : Finset (Finset (Fin 100)), H ⊆ univ.powersetCard 2 ∧ 2 * #H = (100 : ℕ).choose 2) ∧
      coveringLowerBound 100 (100 / 2) = 207 / 2500 ∧
      coveringErrorClaim 100 (100 / 2) = 1 / 45000 ∧
      coveringLowerBound 100 (100 / 2) ≠ 1 / 12 - coveringErrorClaim 100 (100 / 2) ∧
      4 / (9 * (100 : ℝ) ^ 2) < 1 / 12 - coveringLowerBound 100 (100 / 2) := by
  have hdvd : 4 ∣ 100 * (100 - 1) := by decide
  have hex := (two_mul_card_eq_choose_two_iff_four_dvd 100).mpr hdvd
  have hE : coveringExpectation 100 (100 / 2) = (3725 : ℝ) / 2 := by
    rw [coveringExpectation_def]; norm_num
  have hceil : (⌈coveringExpectation 100 (100 / 2)⌉ : ℤ) = 1863 := by
    rw [hE]; exact le_antisymm (Int.ceil_le.mpr (by norm_num)) (Int.le_ceil_iff.mpr (by norm_num))
  have hL : coveringLowerBound 100 (100 / 2) = 207 / 2500 := by
    rw [coveringLowerBound_def, hceil]; norm_num
  have hdelta : coveringErrorClaim 100 (100 / 2) = 1 / 45000 := by
    rw [coveringErrorClaim_def, hceil, hE]; norm_num
  refine ⟨hdvd, hex, hL, hdelta, ?_, ?_⟩ <;> [rw [hL, hdelta]; rw [hL]] <;> norm_num

/-- Exact value of `coveringExpectation N (N / 2) / (N + N / 2)^2` for even `N = 2 * m ≥ 2`:
it equals `1 / 12 - 1 / (18 * N)`. -/
theorem coveringExpectation_div_sq_even {m : ℕ} (hm : 1 ≤ m) :
    coveringExpectation (2 * m) m / (((2 * m : ℕ) : ℝ) + m) ^ 2 =
      1 / 12 - 1 / (18 * ((2 * m : ℕ) : ℝ)) := by
  rw [coveringExpectation_def, div_div]
  exact coveringExpectationDensity_even (by omega) ⟨m, two_mul m⟩ (by omega : m = (2 * m) / 2)

/-- Exact value of `coveringExpectation N (N / 2) / (N + N / 2)^2` for odd `N = 2 * m + 1 ≥ 3`:
it equals `1 / 12 - 1 / (6 * (3 * N - 1))`. -/
theorem coveringExpectation_div_sq_odd {m : ℕ} (hm : 1 ≤ m) :
    coveringExpectation (2 * m + 1) m / (((2 * m + 1 : ℕ) : ℝ) + m) ^ 2 =
      1 / 12 - 1 / (6 * (3 * ((2 * m + 1 : ℕ) : ℝ) - 1)) := by
  rw [coveringExpectation_def, div_div]
  exact coveringExpectationDensity_odd (by omega) ⟨m, rfl⟩ (by omega : m = (2 * m + 1) / 2)

/-- Sharp lower bound on `coveringExpectation N (N / 2) / (N + N / 2)^2` and `coveringLowerBound`
for every `N ≥ 2`: both are at least `1 / 12 - (12 * N)⁻¹`, and hence at least
`1 / 12 - (6 * N)⁻¹`. -/
theorem sharp_coveringLowerBound {N : ℕ} (hN : 2 ≤ N) :
    1 / 12 - (12 * (N : ℝ))⁻¹ ≤
        coveringExpectation N (N / 2) / ((N : ℝ) + (N / 2 : ℕ)) ^ 2 ∧
      1 / 12 - (12 * (N : ℝ))⁻¹ ≤ coveringLowerBound N (N / 2) ∧
      1 / 12 - (6 * (N : ℝ))⁻¹ ≤ coveringLowerBound N (N / 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hE_le : coveringExpectation N (N / 2) / ((N : ℝ) + (N / 2 : ℕ)) ^ 2 ≤
      coveringLowerBound N (N / 2) :=
    coveringLowerBound_def N (N / 2) ▸ div_le_div_of_nonneg_right (Int.le_ceil _) (sq_nonneg _)
  have h6_12 : 1 / 12 - (6 * (N : ℝ))⁻¹ ≤ 1 / 12 - (12 * (N : ℝ))⁻¹ := by
    have hinv : (12 * (N : ℝ))⁻¹ ≤ (6 * (N : ℝ))⁻¹ := inv_anti₀ (by linarith) (by linarith)
    linarith
  have herr := (coveringExpectationDensity_error_bounds hN rfl).2
  have hmain : 1 / 12 - (12 * (N : ℝ))⁻¹ ≤
      coveringExpectation N (N / 2) / ((N : ℝ) + (N / 2 : ℕ)) ^ 2 := by
    rw [coveringExpectation_def, div_div, ← one_div]; linarith
  exact ⟨hmain, hmain.trans hE_le, h6_12.trans (hmain.trans hE_le)⟩

/-- **Repaired Section 2 Covering Lemma** (via `SubsetCovering.covering_lemma`): for every
`N ≥ 2` and every `H ⊆ univ.powersetCard 2` on `Fin N` with `2 * #H = N.choose 2`, letting
`k = N / 2`, there exists a `k`-element subset `S ⊆ Fin N` hitting at least
`⌈(2kN - k^2 - k)/4⌉` pairs in `H`, and achieving density
`c(S) = coveringCount H S / (N + #S)^2 ≥ 1 / 12 - (12 * N)⁻¹ ≥ 1 / 12 - (6 * N)⁻¹`. -/
theorem exists_subset_coveringCount_sharp {N : ℕ} (hN : 2 ≤ N)
    {H : Finset (Finset (Fin N))} (hH : H ⊆ univ.powersetCard 2) (hcard : 2 * #H = N.choose 2) :
    ∃ S ∈ univ.powersetCard (N / 2),
      ⌈coveringExpectation N (N / 2)⌉ ≤ (coveringCount H S : ℤ) ∧
        1 / 12 - (12 * (N : ℝ))⁻¹ ≤ (coveringCount H S : ℝ) / ((N : ℝ) + (#S : ℕ)) ^ 2 ∧
        1 / 12 - (6 * (N : ℝ))⁻¹ ≤ (coveringCount H S : ℝ) / ((N : ℝ) + (#S : ℕ)) ^ 2 := by
  obtain ⟨S, hS, hceil, hdens⟩ := covering_lemma hN rfl hH hcard
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h6_12 : 1 / 12 - (6 * (N : ℝ))⁻¹ ≤ 1 / 12 - (12 * (N : ℝ))⁻¹ := by
    have hinv : (12 * (N : ℝ))⁻¹ ≤ (6 * (N : ℝ))⁻¹ := inv_anti₀ (by linarith) (by linarith)
    linarith
  refine ⟨S, mem_powersetCard.mpr ⟨subset_univ S, hS⟩, ?_, ?_, ?_⟩
  · rwa [coveringExpectation_def]
  · rwa [hS, ← one_div]
  · rw [← one_div (6 * (N : ℝ)), ← one_div (12 * (N : ℝ))] at h6_12
    rw [← one_div (6 * (N : ℝ)), hS]; exact h6_12.trans hdens

end CoveringLemmaErrata

/-! ### Part 2: Section 3 `9`-Vertex `2`-Core Containment & Classification (line 210) -/

section NineVertexTwoCoreErrata

/-- Counterexample to the Section 3 assertion (`main.tex`, line 210) that `gridHypergraph 3` and
`prismHypergraph` are subhypergraphs of every `2`-core on `9` vertices: `sevenEdgeLinearTwoCore`
is a linear `3`-uniform hypergraph on `Fin 9` (`7` edges, minimum degree `≥ 2`), yet neither
`gridHypergraph 3` nor `prismHypergraph` embeds into it. -/
theorem sevenEdgeLinearTwoCore_counterexample :
    Fintype.card (Fin 9) = 9 ∧
      UniformHypergraph.sevenEdgeLinearTwoCore.IsLinear ∧
      2 ≤ UniformHypergraph.sevenEdgeLinearTwoCore.minDegree ∧
      #UniformHypergraph.sevenEdgeLinearTwoCore.edges = 7 ∧
      ¬ (UniformHypergraph.gridHypergraph 3).Embeds UniformHypergraph.sevenEdgeLinearTwoCore ∧
      ¬ UniformHypergraph.prismHypergraph.Embeds UniformHypergraph.sevenEdgeLinearTwoCore :=
  ⟨Fintype.card_fin 9,
    UniformHypergraph.isLinear_sevenEdgeLinearTwoCore,
    UniformHypergraph.two_le_minDegree_sevenEdgeLinearTwoCore,
    UniformHypergraph.card_edges_sevenEdgeLinearTwoCore,
    UniformHypergraph.not_embeds_gridHypergraph_three_sevenEdgeLinearTwoCore,
    UniformHypergraph.not_embeds_prismHypergraph_sevenEdgeLinearTwoCore⟩

/-- Both canonical `6`-edge linear `3`-uniform `2`-cores on `9` vertices (`gridHypergraph 3` and
`prismHypergraph`) have `9` vertices, linearity, minimum degree `2`, `6` edges, and are pairwise
non-isomorphic. -/
theorem gridHypergraph_three_and_prismHypergraph_properties :
    Fintype.card (Fin 3 × Fin 3) = 9 ∧
      Fintype.card (Fin 9) = 9 ∧
      (UniformHypergraph.gridHypergraph 3).IsLinear ∧
      UniformHypergraph.prismHypergraph.IsLinear ∧
      (UniformHypergraph.gridHypergraph 3).minDegree = 2 ∧
      UniformHypergraph.prismHypergraph.minDegree = 2 ∧
      #(UniformHypergraph.gridHypergraph 3).edges = 6 ∧
      #UniformHypergraph.prismHypergraph.edges = 6 ∧
      ¬ (UniformHypergraph.gridHypergraph 3).IsIso UniformHypergraph.prismHypergraph :=
  ⟨by decide, Fintype.card_fin 9,
    UniformHypergraph.isLinear_gridHypergraph 3,
    UniformHypergraph.isLinear_prismHypergraph,
    UniformHypergraph.minDegree_gridHypergraph (by decide),
    UniformHypergraph.minDegree_prismHypergraph,
    UniformHypergraph.card_edges_gridHypergraph (by decide),
    UniformHypergraph.card_edges_prismHypergraph,
    UniformHypergraph.not_isIso_gridHypergraph_three_prismHypergraph⟩

/-- **Repaired Section 3 Classification**: every `3`-uniform `2`-core `H` on `9` vertices has at
least `6` hyperedges, and every *linear* `6`-edge `3`-uniform `2`-core `H` on `9` vertices is
isomorphic to (and hence embeds) either `gridHypergraph 3` or `prismHypergraph`. -/
theorem two_core_nine_vertices_repaired {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : UniformHypergraph 3 V} (hV : Fintype.card V = 9) (hlin : H.IsLinear)
    (hmin : 2 ≤ H.minDegree) :
    6 ≤ #H.edges ∧
      (#H.edges = 6 →
        ((UniformHypergraph.gridHypergraph 3).IsIso H ∨
            UniformHypergraph.prismHypergraph.IsIso H) ∧
          ((UniformHypergraph.gridHypergraph 3).Embeds H ∨
            UniformHypergraph.prismHypergraph.Embeds H)) := by
  refine ⟨UniformHypergraph.six_le_card_edges_of_two_le_minDegree hV.ge hmin, fun hcard ↦ ?_⟩
  have hiso :=
    UniformHypergraph.exists_iso_gridHypergraph_three_or_prismHypergraph_of_minDegree
      hV hlin hmin hcard
  refine ⟨hiso, ?_⟩
  rcases hiso with h | h
  · left
    rcases UniformHypergraph.isIso_iff.mp h with ⟨φ⟩
    exact φ.isInducedEmbed.isEmbed.embeds
  · right
    rcases UniformHypergraph.isIso_iff.mp h with ⟨φ⟩
    exact φ.isInducedEmbed.isEmbed.embeds

end NineVertexTwoCoreErrata

end Papers.arxiv_2504_16973
