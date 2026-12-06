module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Li, Xinyi Chen, Hao Liu, "Hexagonal and
   k-hexagonal graph's normalized Laplacian spectrum and applications", arXiv:2504.12781,
   https://arxiv.org/abs/2504.12781. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.DegreeKirchhoff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2504_12781.Defs
public import Papers.arxiv_2504_12781.OrderSize
public import Papers.arxiv_2504_12781.Spectrum

import PaperLib.Combinatorics.MatrixTree.ConeGraph
import Papers.arxiv_2504_12781.SpectrumPoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kemeny's Constant, Multiplicative Degree-Kirchhoff Index, and Spanning Trees of $H^k_n(G)$

Complete spectral derivations, recurrences, closed forms, $k = 1$ specializations, and concrete
benchmarks (under standard Lean axioms) for the Kemeny constant $K(H^k_n(G))$, multiplicative
degree-Kirchhoff index $Kf'(H^k_n(G))$, and spanning-tree count $\tau(H^k_n(G))$:

1. **Spectral bridges**: `normLapSpectrum_eq_pos_add_zero`, `normLapSpectrum_erase_zero_eq`,
   `mem_normLapSpectrum_erase_zero_pos`, `kemenyConstant_eq_sum_inv_erase_zero`,
   `multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_sum_inv_erase_zero`,
   `card_spanningTree_eq_prod_degree_mul_prod_erase_zero_div`, and `iso_card_spanningTree_eq`.
2. **One-step `hexGraph G k` invariants (`1 ≤ k`)**: `kemenyConstant_hexGraph`,
   `multiplicativeDegreeKirchhoff_hexGraph`, and `card_spanningTree_hexGraph_nat`, handling both
   bipartite (including the boundary `K_2, k = 1` where `k * E + 1 - N = 0`) and non-bipartite
   connected nontrivial graphs via Vieta identities for `r0Poly`, `r2Poly`, `q5Poly`, `q3Poly`, and
   `fiberPoly`.
3. **Recurrence coefficients (`eq47`, `eq48`)**: `muCoeff`, `etaCoeff`, and `xiCoeff` with
   definitional, base, step, and geometric-sum lemmas.
4. **General $k$-hexagonal applications (`1 ≤ k`)**: `theo45_kemenyConstant_rec`,
   `theo45_kemenyConstant_closed`, `theo46_multiplicativeDegreeKirchhoff_rec`,
   `eq46_multiplicativeDegreeKirchhoff_closed`, `theo48_card_spanningTree_rec_nat`,
   `theo48_card_spanningTree_rec`, `theo48_card_spanningTree_closed_nat`, and
   `theo48_card_spanningTree_closed`.
5. **Hexagonal (`k = 1`) applications**: `theo43_kemenyConstant_rec`,
   `theo43_kemenyConstant_closed`, `theo42_multiplicativeDegreeKirchhoff_rec`,
   `eq29_multiplicativeDegreeKirchhoff_closed`, `thm404_card_spanningTree_rec_nat`,
   `thm404_card_spanningTree_rec`, `thm404_card_spanningTree_closed_nat`, and
   `thm404_card_spanningTree_closed`.
6. **Section 3.3 `k = 1` correspondence and intended-domain witnesses**: exact invariant equalities
   between `iterHexagonalGraph G n` and `iterHexGraph G 1 n`, together with complete evaluations on
   the bipartite `K_2` and non-bipartite `K_3` benchmarks at `k = 1, n = 1` and `k = 2, n = 1`.

## Main declarations

- `Papers.«arxiv-2504.12781».normLapSpectrum_eq_pos_add_zero`, `normLapSpectrum_erase_zero_eq`,
  `kemenyConstant_eq_sum_inv_erase_zero`,
  `multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_sum_inv_erase_zero`,
  `card_spanningTree_eq_prod_degree_mul_prod_erase_zero_div`, `iso_card_spanningTree_eq`.
- `Papers.«arxiv-2504.12781».kemenyConstant_hexGraph`, `multiplicativeDegreeKirchhoff_hexGraph`,
  `card_spanningTree_hexGraph_nat`.
- `Papers.«arxiv-2504.12781».muCoeff`, `etaCoeff`, `xiCoeff`.
- `Papers.«arxiv-2504.12781».theo45_kemenyConstant_rec`, `theo45_kemenyConstant_closed`,
  `theo46_multiplicativeDegreeKirchhoff_rec`, `eq46_multiplicativeDegreeKirchhoff_closed`,
  `theo48_card_spanningTree_rec_nat`, `theo48_card_spanningTree_rec`,
  `theo48_card_spanningTree_closed_nat`, `theo48_card_spanningTree_closed`.
- `Papers.«arxiv-2504.12781».theo43_kemenyConstant_rec`, `theo43_kemenyConstant_closed`,
  `theo42_multiplicativeDegreeKirchhoff_rec`, `eq29_multiplicativeDegreeKirchhoff_closed`,
  `thm404_card_spanningTree_rec_nat`, `thm404_card_spanningTree_rec`,
  `thm404_card_spanningTree_closed_nat`, `thm404_card_spanningTree_closed`.
- `Papers.«arxiv-2504.12781».iterHexagonalGraph_kemenyConstant_eq`,
  `iterHexagonalGraph_multiplicativeDegreeKirchhoff_eq`,
  `iterHexagonalGraph_card_spanningTree_eq`, `applications_top_fin_two_witness`,
  `applications_top_fin_three_witness`.

## Source correspondence

Corresponds to Section 3 (`main.tex:864-1314`, Theorems `theo43`, `theo42`, `404`, `theo45`,
`theo46`, `theo48`, Equations `eq29`, `eq30`, `eq46`, `eq47`, `eq48`, `eq49`, and the `k = 1`
reduction in Section 3.3) of Hao Li, Xinyi Chen, and Hao Liu, *"Hexagonal and $k$-hexagonal
graph's normalized Laplacian spectrum and applications"* (`arXiv:2504.12781`).
-/

@[expose] public section

namespace Papers.arxiv_2504_12781

open Polynomial
open scoped BigOperators

/-! ### 1. Spectral Bridges for Kemeny Constant, Degree-Kirchhoff Index, and Spanning Trees -/

section SpectralBridges

/-- For a connected finite simple graph `G`, `normLapSpectrum G` splits into the multiset of the
first `|V| - 1` positive sorted eigenvalues plus `{0}`. -/
theorem normLapSpectrum_eq_pos_add_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    normLapSpectrum G =
      (Finset.univ : Finset (Fin (Fintype.card V - 1))).val.map
        (fun i ↦ G.isHermitian_normLapMatrix.eigenvalues₀
          ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) + {0} := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hcard : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel hpos
  let f : Fin (Fintype.card V) → ℝ := G.isHermitian_normLapMatrix.eigenvalues₀
  have huniv : (Finset.univ : Finset (Fin (Fintype.card V))) =
      (Finset.univ : Finset (Fin (Fintype.card V - 1 + 1))).map (finCongr hcard).toEmbedding :=
    (Finset.map_univ_equiv (finCongr hcard)).symm
  have hlast_idx : finCongr hcard (Fin.last (Fintype.card V - 1)) =
      ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩ := Fin.ext rfl
  have hlast : f (finCongr hcard (Fin.last (Fintype.card V - 1))) = 0 := by
    rw [hlast_idx]
    exact G.eigenvalues₀_normLapMatrix_last_eq_zero_of_connected hconn
  rw [normLapSpectrum_def, huniv, Finset.map_val, Multiset.map_map,
    Fin.univ_castSuccEmb (Fintype.card V - 1), Finset.cons_val, Multiset.map_cons,
    Finset.map_val, Multiset.map_map]
  change f (finCongr hcard (Fin.last (Fintype.card V - 1))) ::ₘ _ = _
  rw [hlast, ← Multiset.singleton_add, add_comm ({0} : Multiset ℝ)]
  congr 1

/-- Erasing a single `0` from `normLapSpectrum G` leaves precisely the multiset of the first
`|V| - 1` sorted eigenvalues. -/
theorem normLapSpectrum_erase_zero_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    (normLapSpectrum G).erase 0 =
      (Finset.univ : Finset (Fin (Fintype.card V - 1))).val.map
        (fun i ↦ G.isHermitian_normLapMatrix.eigenvalues₀
          ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) := by
  classical
  rw [normLapSpectrum_eq_pos_add_zero G hconn, add_comm, Multiset.singleton_add,
    Multiset.erase_cons_head]

/-- Every element of `(normLapSpectrum G).erase 0` is strictly positive when `G` is connected. -/
theorem mem_normLapSpectrum_erase_zero_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {μ : ℝ}
    (hμ : μ ∈ (normLapSpectrum G).erase 0) : 0 < μ := by
  rw [normLapSpectrum_erase_zero_eq G hconn, Multiset.mem_map] at hμ
  obtain ⟨i, _, rfl⟩ := hμ
  exact G.eigenvalues₀_normLapMatrix_pos_of_connected hconn i.2

/-- Cardinality of `(normLapSpectrum G).erase 0` equals `Fintype.card V - 1`. -/
theorem card_normLapSpectrum_erase_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    ((normLapSpectrum G).erase 0).card = Fintype.card V - 1 := by
  rw [normLapSpectrum_erase_zero_eq G hconn, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin]

/-- Kemeny's constant expressed via the multiset `(normLapSpectrum G).erase 0`. -/
theorem kemenyConstant_eq_sum_inv_erase_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    G.kemenyConstant = (((normLapSpectrum G).erase 0).map (·⁻¹)).sum := by
  rw [G.kemenyConstant_eq_sum_inv_eigenvalues₀_normLapMatrix hconn,
    normLapSpectrum_erase_zero_eq G hconn, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

/-- Multiplicative degree-Kirchhoff index expressed via `(normLapSpectrum G).erase 0`. -/
theorem multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_sum_inv_erase_zero
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    G.multiplicativeDegreeKirchhoff =
      2 * (G.edgeFinset.card : ℝ) * (((normLapSpectrum G).erase 0).map (·⁻¹)).sum := by
  rw [G.multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_kemenyConstant hconn,
    kemenyConstant_eq_sum_inv_erase_zero G hconn]

/-- Chen–Zhang normalized-Laplacian spanning-tree formula expressed via
`(normLapSpectrum G).erase 0`. -/
theorem card_spanningTree_eq_prod_degree_mul_prod_erase_zero_div {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V] :
    (Fintype.card G.SpanningTree : ℝ) =
      ((∏ v : V, (G.degree v : ℝ)) * ((normLapSpectrum G).erase 0).prod) /
        (2 * (G.edgeFinset.card : ℝ)) := by
  rw [G.card_spanningTree_eq_prod_degree_mul_prod_eigenvalues₀_div hconn,
    normLapSpectrum_erase_zero_eq G hconn, Finset.prod_eq_multiset_prod]
  rfl

private noncomputable def spanningTreeEquivOfIso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.SpanningTree ≃ H.SpanningTree where
  toFun T :=
    { toSimpleGraph := T.toSimpleGraph.map e.toEmbedding
      le := fun w₁ w₂ hw ↦ by
        rw [SimpleGraph.map_adj'] at hw
        obtain ⟨_, u₁, u₂, hadj, rfl, rfl⟩ := hw
        exact e.map_rel_iff.mpr (T.le hadj)
      isTree := (SimpleGraph.Iso.map e.toEquiv T.toSimpleGraph).isTree_iff.mp T.isTree }
  invFun T :=
    { toSimpleGraph := T.toSimpleGraph.map e.symm.toEmbedding
      le := fun u₁ u₂ hu ↦ by
        rw [SimpleGraph.map_adj'] at hu
        obtain ⟨_, w₁, w₂, hadj, rfl, rfl⟩ := hu
        exact e.symm.map_rel_iff.mpr (T.le hadj)
      isTree := (SimpleGraph.Iso.map e.symm.toEquiv T.toSimpleGraph).isTree_iff.mp T.isTree }
  left_inv T := by
    ext u v
    simp only [SimpleGraph.map_adj']
    constructor
    · rintro ⟨_, a, b, ⟨_, u', v', huv, rfl, rfl⟩, rfl, rfl⟩
      simpa using huv
    · intro huv
      exact ⟨huv.ne, e u, e v, ⟨(e.injective.ne huv.ne), u, v, huv, rfl, rfl⟩,
        e.symm_apply_apply u, e.symm_apply_apply v⟩
  right_inv T := by
    ext w₁ w₂
    simp only [SimpleGraph.map_adj']
    constructor
    · rintro ⟨_, a, b, ⟨_, w₁', w₂', hw, rfl, rfl⟩, rfl, rfl⟩
      simpa using hw
    · intro hw
      exact ⟨hw.ne, e.symm w₁, e.symm w₂, ⟨(e.symm.injective.ne hw.ne), w₁, w₂, hw, rfl, rfl⟩,
        e.apply_symm_apply w₁, e.apply_symm_apply w₂⟩

/-- Graph isomorphisms preserve the number of spanning trees. -/
theorem iso_card_spanningTree_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    Fintype.card H.SpanningTree = Fintype.card G.SpanningTree :=
  (Fintype.card_congr (spanningTreeEquivOfIso e)).symm

end SpectralBridges

/-! ### 2. One-Step $H^k(G)$ Invariant Formulas -/

section OneStepApplications

private lemma sum_inv_pair_of_prod {a b s p : ℝ} (hs : a + b = s) (hp : a * b = p) (hp0 : p ≠ 0) :
    (({a, b} : Multiset ℝ).map (·⁻¹)).sum = s / p ∧ ({a, b} : Multiset ℝ).prod = p := by
  have ha : a ≠ 0 := left_ne_zero_of_mul (hp ▸ hp0)
  have hb : b ≠ 0 := right_ne_zero_of_mul (hp ▸ hp0)
  have hsum : (({a, b} : Multiset ℝ).map (·⁻¹)).sum = a⁻¹ + b⁻¹ := by
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton]
  have hprod : ({a, b} : Multiset ℝ).prod = a * b := by
    rw [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
  refine ⟨?_, hprod.trans hp⟩
  rw [hsum, ← hs, ← hp]
  field_simp [ha, hb]
  ring

private lemma q5Poly_roots_vieta :
    (q5Poly.roots.map (·⁻¹)).sum = 2 ∧ q5Poly.roots.prod = 5 / 4 := by
  rw [roots_q5Poly]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : ((5 - Real.sqrt 5) / 4) * ((5 + Real.sqrt 5) / 4) = 5 / 4 := by
    calc ((5 - Real.sqrt 5) / 4) * ((5 + Real.sqrt 5) / 4)
        = (25 - Real.sqrt 5 ^ 2) / 16 := by ring
      _ = 5 / 4 := by rw [hsq]; norm_num
  have hs : (5 - Real.sqrt 5) / 4 + (5 + Real.sqrt 5) / 4 = 5 / 2 := by ring
  have h := sum_inv_pair_of_prod hs hp (by norm_num)
  exact ⟨by rw [h.1]; norm_num, h.2⟩

private lemma q3Poly_roots_vieta :
    (q3Poly.roots.map (·⁻¹)).sum = 6 ∧ q3Poly.roots.prod = 1 / 4 := by
  rw [roots_q3Poly]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : ((3 - Real.sqrt 5) / 4) * ((3 + Real.sqrt 5) / 4) = 1 / 4 := by
    calc ((3 - Real.sqrt 5) / 4) * ((3 + Real.sqrt 5) / 4)
        = (9 - Real.sqrt 5 ^ 2) / 16 := by ring
      _ = 1 / 4 := by rw [hsq]; norm_num
  have hs : (3 - Real.sqrt 5) / 4 + (3 + Real.sqrt 5) / 4 = 3 / 2 := by ring
  have h := sum_inv_pair_of_prod hs hp (by norm_num)
  exact ⟨by rw [h.1]; norm_num, h.2⟩

private lemma r0Poly_roots_vieta (k : ℕ) :
    ((r0Poly k).roots.map (·⁻¹)).sum = 2 * (5 * (k : ℝ) + 3) / (5 * (k : ℝ) + 1) ∧
      (r0Poly k).roots.prod = (5 * (k : ℝ) + 1) / (4 * ((k : ℝ) + 1)) := by
  rw [roots_r0Poly]
  have hdisc : 0 ≤ 5 * (k : ℝ) ^ 2 + 6 * k + 5 := by positivity
  have hsq : Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5) ^ 2 = 5 * (k : ℝ) ^ 2 + 6 * k + 5 :=
    Real.sq_sqrt hdisc
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk5 : (5 * (k : ℝ) + 1) / (4 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  have h4k : (4 * (k : ℝ) + 4) = 4 * ((k : ℝ) + 1) := by ring
  have hp :
      ((5 * (k : ℝ) + 3 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4)) *
          ((5 * (k : ℝ) + 3 + Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4)) =
        (5 * (k : ℝ) + 1) / (4 * ((k : ℝ) + 1)) := by
    have halg :
        ((5 * (k : ℝ) + 3 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4)) *
            ((5 * (k : ℝ) + 3 + Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4)) =
          ((5 * (k : ℝ) + 3) ^ 2 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5) ^ 2) /
            (4 * (k : ℝ) + 4) ^ 2 := by
      rw [div_mul_div_comm, ← sq]
      congr 1
      ring
    rw [halg, hsq, h4k, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
    field_simp [hk1]
    ring
  have hs :
      (5 * (k : ℝ) + 3 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4) +
          (5 * (k : ℝ) + 3 + Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4) =
        (5 * (k : ℝ) + 3) / (2 * ((k : ℝ) + 1)) := by
    field_simp [hk1]
    ring
  obtain ⟨hsum, hprod⟩ := sum_inv_pair_of_prod hs hp hk5
  refine ⟨?_, hprod⟩
  rw [hsum]
  field_simp [hk1, show (5 * (k : ℝ) + 1) ≠ 0 by positivity]
  ring

private lemma r2Poly_roots_vieta (k : ℕ) :
    ((r2Poly k).roots.map (·⁻¹)).sum = 2 * (3 * (k : ℝ) + 5) / ((k : ℝ) + 5) ∧
      (r2Poly k).roots.prod = ((k : ℝ) + 5) / (4 * ((k : ℝ) + 1)) := by
  rw [roots_r2Poly]
  have hdisc : 0 ≤ 5 * (k : ℝ) ^ 2 + 6 * k + 5 := by positivity
  have hsq : Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5) ^ 2 = 5 * (k : ℝ) ^ 2 + 6 * k + 5 :=
    Real.sq_sqrt hdisc
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk5 : ((k : ℝ) + 5) / (4 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  have h4k : (4 * (k : ℝ) + 4) = 4 * ((k : ℝ) + 1) := by ring
  have hp :
      ((3 * (k : ℝ) + 5 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4)) *
          ((3 * (k : ℝ) + 5 + Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4)) =
        ((k : ℝ) + 5) / (4 * ((k : ℝ) + 1)) := by
    have halg :
        ((3 * (k : ℝ) + 5 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4)) *
            ((3 * (k : ℝ) + 5 + Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4)) =
          ((3 * (k : ℝ) + 5) ^ 2 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5) ^ 2) /
            (4 * (k : ℝ) + 4) ^ 2 := by
      rw [div_mul_div_comm, ← sq]
      congr 1
      ring
    rw [halg, hsq, h4k, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
    field_simp [hk1]
    ring
  have hs :
      (3 * (k : ℝ) + 5 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4) +
          (3 * (k : ℝ) + 5 + Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4) =
        (3 * (k : ℝ) + 5) / (2 * ((k : ℝ) + 1)) := by
    field_simp [hk1]
    ring
  obtain ⟨hsum, hprod⟩ := sum_inv_pair_of_prod hs hp hk5
  refine ⟨?_, hprod⟩
  rw [hsum]
  field_simp [hk1, show ((k : ℝ) + 5) ≠ 0 by positivity]
  ring

private lemma exists_roots_fiberPoly_all {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 2) :
    ∃ f : Fin 5 → ℝ, fiberPoly k σ = ∏ i : Fin 5, (X - C (f i)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨r, _, _, _, _, _, _, _, hsplit⟩ := exists_roots_fiberCubic hσ0 hσ2
    refine ⟨![1 / 2, 3 / 2, r 0, r 1, r 2], ?_⟩
    rw [fiberPoly_one_eq, hsplit, Fin.prod_univ_five, Fin.prod_univ_three]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, mul_assoc]
  · obtain ⟨f, _, _, hsplit⟩ := exists_roots_fiberPoly hk2 hσ0 hσ2
    exact ⟨f, hsplit⟩

private lemma fiberPoly_roots_vieta {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 2) :
    (((fiberPoly k σ).roots).map (·⁻¹)).sum =
        ((25 * (k : ℝ) + 5) / ((k : ℝ) + 5)) * σ⁻¹ + 40 / ((k : ℝ) + 5) ∧
      (fiberPoly k σ).roots.prod = (((k : ℝ) + 5) / (16 * (k : ℝ) + 16)) * σ := by
  obtain ⟨f, hsplit⟩ := exists_roots_fiberPoly_all hk hσ0 hσ2
  have hroots : (fiberPoly k σ).roots = Finset.univ.val.map f := by
    rw [hsplit, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hvieta := vieta_fiberPoly hσ0.ne' hsplit
  rw [hroots, Multiset.map_map, ← Finset.sum_eq_multiset_sum, ← Finset.prod_eq_multiset_prod]
  exact hvieta

private lemma sum_map_affine_inv (m : Multiset ℝ) (c d : ℝ) :
    (m.map fun σ ↦ c * σ⁻¹ + d).sum = c * (m.map (·⁻¹)).sum + (m.card : ℝ) * d := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
      ih]
    ring

private lemma prod_map_const_mul (m : Multiset ℝ) (c : ℝ) :
    (m.map fun σ ↦ c * σ).prod = c ^ m.card * m.prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ']
    ring

private lemma sum_inv_bind_filter_fiber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    let F := (normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2
    ((F.bind fun σ ↦ (fiberPoly k σ).roots).map (·⁻¹)).sum =
      ((25 * (k : ℝ) + 5) / ((k : ℝ) + 5)) * (F.map (·⁻¹)).sum +
        (F.card : ℝ) * (40 / ((k : ℝ) + 5)) := by
  intro F
  rw [Multiset.map_bind]
  have hsum : ∀ (m : Multiset ℝ), (∀ σ ∈ m, 0 < σ ∧ σ < 2) →
      ((m.bind fun σ ↦ (fiberPoly k σ).roots.map (·⁻¹)).sum) =
        ((25 * (k : ℝ) + 5) / ((k : ℝ) + 5)) * (m.map (·⁻¹)).sum + (m.card : ℝ) *
          (40 / ((k : ℝ) + 5)) := fun m hm ↦ by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons σ s ih =>
      have hσ := hm σ (Multiset.mem_cons_self _ _)
      have hs := ih fun τ hτ ↦ hm τ (Multiset.mem_cons_of_mem hτ)
      rw [Multiset.cons_bind, Multiset.sum_add, (fiberPoly_roots_vieta hk hσ.1 hσ.2).1, hs,
        Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      push_cast
      ring
  refine hsum F fun σ hσ ↦ ?_
  rw [Multiset.mem_filter] at hσ
  exact ⟨lt_of_le_of_ne (mem_normLapSpectrum_nonneg G hσ.1) hσ.2.1.symm,
    lt_of_le_of_ne (mem_normLapSpectrum_le_two G hσ.1) hσ.2.2⟩

private lemma prod_bind_filter_fiber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    let F := (normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2
    (F.bind fun σ ↦ (fiberPoly k σ).roots).prod =
      (((k : ℝ) + 5) / (16 * (k : ℝ) + 16)) ^ F.card * F.prod := by
  intro F
  rw [Multiset.prod_bind]
  have hmem : ∀ σ ∈ F, 0 < σ ∧ σ < 2 := fun σ hσ ↦ by
    rw [Multiset.mem_filter] at hσ
    exact ⟨lt_of_le_of_ne (mem_normLapSpectrum_nonneg G hσ.1) hσ.2.1.symm,
      lt_of_le_of_ne (mem_normLapSpectrum_le_two G hσ.1) hσ.2.2⟩
  have hmap : F.map (fun σ ↦ (fiberPoly k σ).roots.prod) =
      F.map (fun σ ↦ (((k : ℝ) + 5) / (16 * (k : ℝ) + 16)) * σ) :=
    Multiset.map_congr rfl fun σ hσ ↦
      (fiberPoly_roots_vieta hk (hmem σ hσ).1 (hmem σ hσ).2).2
  rw [hmap, prod_map_const_mul]

private lemma normLapSpectrum_erase_zero_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (hbip : G.IsBipartite) :
    (normLapSpectrum G).erase 0 =
        {2} + ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2) ∧
      ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).card = Fintype.card V - 2 := by
  classical
  have hc2 : ((normLapSpectrum G).erase 0).count 2 = 1 := by
    rw [Multiset.count_erase_of_ne (by norm_num : (2 : ℝ) ≠ 0), ← normLapMult_def]
    exact normLapMult_two_of_connected_of_isBipartite G hconn Fintype.one_lt_card hbip
  have h2mem : (2 : ℝ) ∈ (normLapSpectrum G).erase 0 :=
    Multiset.count_pos.mp (by rw [hc2]; decide)
  have her : ((normLapSpectrum G).erase 0).erase 2 =
      (normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2 := by
    ext x
    by_cases hx0 : x = 0
    · subst hx0
      have h0not : (0 : ℝ) ∉ (normLapSpectrum G).erase 0 := fun h ↦
        (mem_normLapSpectrum_erase_zero_pos hconn h).ne' rfl
      rw [Multiset.count_erase_of_ne (by norm_num), Multiset.count_eq_zero.mpr h0not,
        Multiset.count_filter_of_neg (by simp)]
    · by_cases hx2 : x = 2
      · subst hx2
        rw [Multiset.count_erase_self, hc2, Nat.sub_self, Multiset.count_filter_of_neg (by simp)]
      · rw [Multiset.count_erase_of_ne hx2, Multiset.count_erase_of_ne hx0,
          Multiset.count_filter_of_pos ⟨hx0, hx2⟩]
  have hsplit : (normLapSpectrum G).erase 0 =
      {2} + ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2) := by
    calc (normLapSpectrum G).erase 0
        = 2 ::ₘ (((normLapSpectrum G).erase 0).erase 2) := (Multiset.cons_erase h2mem).symm
      _ = {2} + ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2) := by
          rw [← Multiset.singleton_add, her]
  have hcard := congrArg Multiset.card hsplit
  rw [card_normLapSpectrum_erase_zero G hconn, Multiset.card_add, Multiset.card_singleton] at hcard
  exact ⟨hsplit, by omega⟩

private lemma normLapSpectrum_erase_zero_not_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (hnb : ¬ G.IsBipartite) :
    (normLapSpectrum G).erase 0 =
        ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2) ∧
      ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).card = Fintype.card V - 1 := by
  classical
  have hc2 : (normLapSpectrum G).count 2 = 0 := by
    rw [← normLapMult_def]
    exact normLapMult_two_of_connected_of_not_isBipartite G hconn Fintype.one_lt_card hnb
  have hsplit : (normLapSpectrum G).erase 0 =
      ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2) := by
    ext x
    by_cases hx0 : x = 0
    · subst hx0
      have h0not : (0 : ℝ) ∉ (normLapSpectrum G).erase 0 := fun h ↦
        (mem_normLapSpectrum_erase_zero_pos hconn h).ne' rfl
      rw [Multiset.count_eq_zero.mpr h0not, Multiset.count_filter_of_neg (by simp)]
    · by_cases hx2 : x = 2
      · subst hx2
        rw [Multiset.count_erase_of_ne hx0, hc2, Multiset.count_filter_of_neg (by simp)]
      · rw [Multiset.count_erase_of_ne hx0, Multiset.count_filter_of_pos ⟨hx0, hx2⟩]
  have hcard := congrArg Multiset.card hsplit
  rw [card_normLapSpectrum_erase_zero G hconn] at hcard
  exact ⟨hsplit, hcard.symm⟩

private lemma normLapSpectrum_hexGraph_erase_zero_isBipartite {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (hbip : G.IsBipartite) {k : ℕ} (hk : 1 ≤ k) :
    (normLapSpectrum (hexGraph G k)).erase 0 =
      {2} + (r0Poly k).roots + (r2Poly k).roots +
        (k * G.edgeFinset.card + 1 - Fintype.card V) • q5Poly.roots +
        (k * G.edgeFinset.card + 1 - Fintype.card V) • q3Poly.roots +
        ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).bind
          fun σ ↦ (fiberPoly k σ).roots := by
  rw [normLapSpectrum_hexGraph_of_isBipartite G hconn hbip hk]
  have hpair : ({0, 2} : Multiset ℝ) = 0 ::ₘ {2} := rfl
  rw [add_assoc ({0, 2} : Multiset ℝ), add_assoc ({0, 2} : Multiset ℝ),
    add_assoc ({0, 2} : Multiset ℝ), add_assoc ({0, 2} : Multiset ℝ),
    hpair, Multiset.cons_add, Multiset.erase_cons_head]
  simp only [add_assoc]

private lemma normLapSpectrum_hexGraph_erase_zero_not_isBipartite {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (hnb : ¬ G.IsBipartite) {k : ℕ} (hk : 1 ≤ k) :
    (normLapSpectrum (hexGraph G k)).erase 0 =
      (r0Poly k).roots +
        (k * G.edgeFinset.card + 1 - Fintype.card V) • q5Poly.roots +
        (k * G.edgeFinset.card - Fintype.card V) • q3Poly.roots +
        ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).bind
          fun σ ↦ (fiberPoly k σ).roots := by
  rw [normLapSpectrum_hexGraph_of_not_isBipartite G hconn hnb hk]
  rw [add_assoc ({0} : Multiset ℝ), add_assoc ({0} : Multiset ℝ),
    add_assoc ({0} : Multiset ℝ), Multiset.singleton_add, Multiset.erase_cons_head]

/-- One-step Kemeny constant formula for `hexGraph G k` (`1 ≤ k`) on any connected nontrivial
finite simple graph `G`. -/
theorem kemenyConstant_hexGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V] {k : ℕ} (hk : 1 ≤ k) :
    (hexGraph G k).kemenyConstant =
      ((25 * (k : ℝ) + 5) / ((k : ℝ) + 5)) * G.kemenyConstant +
        8 * (k : ℝ) * (G.edgeFinset.card : ℝ) -
        (8 * (k : ℝ) / ((k : ℝ) + 5)) * (Fintype.card V : ℝ) +
        4 * (5 * (k : ℝ) ^ 2 - 23 * (k : ℝ)) / (((k : ℝ) + 5) * (5 * (k : ℝ) + 1)) := by
  classical
  have hconn_hex : (hexGraph G k).Connected := (hexGraph_connected_iff G k).mpr hconn
  rw [kemenyConstant_eq_sum_inv_erase_zero (hexGraph G k) hconn_hex,
    kemenyConstant_eq_sum_inv_erase_zero G hconn]
  have hq5 := q5Poly_roots_vieta.1
  have hq3 := q3Poly_roots_vieta.1
  have hr0 := (r0Poly_roots_vieta k).1
  have hr2 := (r2Poly_roots_vieta k).1
  have hfib := sum_inv_bind_filter_fiber G hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk5 : ((k : ℝ) + 5) ≠ 0 := by positivity
  have h5k1 : (5 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hNge : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hle1 : Fintype.card V - 1 ≤ k * G.edgeFinset.card := by
    have h := card_sub_one_le_mul_card_edgeFinset_iterHexGraph G hconn hk 0
    rw [card_hexVertIter_zero, card_edgeFinset_iterHexGraph_zero] at h
    convert h
  have hle1' : Fintype.card V ≤ k * G.edgeFinset.card + 1 := by omega
  by_cases hbip : G.IsBipartite
  · obtain ⟨hsplit, hFcard⟩ := normLapSpectrum_erase_zero_isBipartite G hconn hbip
    have hK : (((normLapSpectrum G).erase 0).map (·⁻¹)).sum =
        (2 : ℝ)⁻¹ + (((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).map (·⁻¹)).sum := by
      rw [hsplit, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
        Multiset.sum_singleton]
    rw [normLapSpectrum_hexGraph_erase_zero_isBipartite G hconn hbip hk]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
      Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul, hq5, hq3, hr0, hr2, hfib,
      hFcard, hK]
    rw [Nat.cast_sub hle1', Nat.cast_sub hNge]
    push_cast
    field_simp [hk5, h5k1]
    ring
  · obtain ⟨hsplit, hFcard⟩ := normLapSpectrum_erase_zero_not_isBipartite G hconn hbip
    have hK : (((normLapSpectrum G).erase 0).map (·⁻¹)).sum =
        (((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).map (·⁻¹)).sum := by
      rw [hsplit]
    have hle2 : Fintype.card V ≤ k * G.edgeFinset.card := by
      have h := card_le_mul_card_edgeFinset_iterHexGraph_of_not_isBipartite G hconn hbip hk 0
      rw [card_hexVertIter_zero, card_edgeFinset_iterHexGraph_zero] at h
      convert h
    rw [normLapSpectrum_hexGraph_erase_zero_not_isBipartite G hconn hbip hk]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
      nsmul_eq_mul, hq5, hq3, hr0, hfib, hFcard, hK]
    rw [Nat.cast_sub hle1', Nat.cast_sub hle2, Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
    push_cast
    field_simp [hk5, h5k1]
    ring

/-- One-step multiplicative degree-Kirchhoff index formula for `hexGraph G k` (`1 ≤ k`). -/
theorem multiplicativeDegreeKirchhoff_hexGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {k : ℕ} (hk : 1 ≤ k) :
    (hexGraph G k).multiplicativeDegreeKirchhoff =
      (5 * (5 * (k : ℝ) + 1) ^ 2 / ((k : ℝ) + 5)) * G.multiplicativeDegreeKirchhoff -
        (16 * (k : ℝ) * (5 * (k : ℝ) + 1) / ((k : ℝ) + 5)) *
          (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) +
        16 * (k : ℝ) * (5 * (k : ℝ) + 1) * (G.edgeFinset.card : ℝ) ^ 2 +
        (8 * (5 * (k : ℝ) ^ 2 - 23 * (k : ℝ)) / ((k : ℝ) + 5)) * (G.edgeFinset.card : ℝ) := by
  classical
  have hconn_hex : (hexGraph G k).Connected := (hexGraph_connected_iff G k).mpr hconn
  have hedge_hex : (hexGraph G k).edgeFinset.card = (5 * k + 1) * G.edgeFinset.card := by
    convert card_edgeFinset_hexGraph G k
  rw [(hexGraph G k).multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_kemenyConstant
      hconn_hex,
    hedge_hex, kemenyConstant_hexGraph G hconn hk,
    G.multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_kemenyConstant hconn]
  have hk5 : ((k : ℝ) + 5) ≠ 0 := by positivity
  have h5k1 : (5 * (k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hk5, h5k1]
  ring

private lemma prod_erase_zero_hexGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {k : ℕ} (hk : 1 ≤ k) :
    ((normLapSpectrum (hexGraph G k)).erase 0).prod =
      ((5 * (k : ℝ) + 1) * ((k : ℝ) + 5) ^ (Fintype.card V - 1) *
          (5 : ℝ) ^ (k * G.edgeFinset.card + 1 - Fintype.card V)) /
        (((k : ℝ) + 1) ^ Fintype.card V * (2 : ℝ) ^ (4 * k * G.edgeFinset.card)) *
        ((normLapSpectrum G).erase 0).prod := by
  have hq5 := q5Poly_roots_vieta.2
  have hq3 := q3Poly_roots_vieta.2
  have hr0 := (r0Poly_roots_vieta k).2
  have hr2 := (r2Poly_roots_vieta k).2
  have hfib := prod_bind_filter_fiber G hk
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hN2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  set E := k * G.edgeFinset.card
  have hle1 : Fintype.card V - 1 ≤ E := by
    have h := card_sub_one_le_mul_card_edgeFinset_iterHexGraph G hconn hk 0
    rwa [card_hexVertIter_zero, card_edgeFinset_iterHexGraph_zero] at h
  have hle1' : Fintype.card V ≤ E + 1 := by omega
  by_cases hbip : G.IsBipartite
  · obtain ⟨hsplit, hFcard⟩ := normLapSpectrum_erase_zero_isBipartite G hconn hbip
    have hP : ((normLapSpectrum G).erase 0).prod =
        2 * ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).prod := by
      rw [hsplit, Multiset.prod_add, Multiset.prod_singleton]
    rw [normLapSpectrum_hexGraph_erase_zero_isBipartite G hconn hbip hk]
    simp only [Multiset.prod_add, Multiset.prod_nsmul, Multiset.prod_singleton, hq5, hq3, hr0, hr2,
      hfib, hFcard]
    set a := E + 1 - Fintype.card V
    set b := Fintype.card V - 2
    have hN1 : Fintype.card V - 1 = b + 1 := by omega
    have hN0 : Fintype.card V = b + 2 := by omega
    have hpow2 : (2 : ℝ) ^ (4 * E) = (16 : ℝ) * (4 : ℝ) ^ a * (4 : ℝ) ^ a * (16 : ℝ) ^ b := by
      have hexp : 4 * E = 4 + 2 * a + 2 * a + 4 * b := by omega
      rw [hexp, pow_add, pow_add, pow_add,
        show (2 : ℝ) ^ 4 = 16 by norm_num,
        show (2 : ℝ) ^ (2 * a) = (4 : ℝ) ^ a by rw [pow_mul]; norm_num,
        show (2 : ℝ) ^ (4 * b) = (16 : ℝ) ^ b by rw [pow_mul]; norm_num]
    rw [show 4 * k * G.edgeFinset.card = 4 * E by ring, hN1, hN0, hpow2, hP,
      show (((k : ℝ) + 5) / (16 * (k : ℝ) + 16)) = ((k : ℝ) + 5) / (16 * ((k : ℝ) + 1)) by ring]
    simp only [div_pow, mul_pow, one_pow]
    rw [pow_add _ b 1, pow_one, pow_add _ b 2]
    field_simp [hk1]
    ring
  · obtain ⟨hsplit, hFcard⟩ := normLapSpectrum_erase_zero_not_isBipartite G hconn hbip
    have hP : ((normLapSpectrum G).erase 0).prod =
        ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).prod := by
      rw [hsplit]
    have hle2 : Fintype.card V ≤ E := by
      have h := card_le_mul_card_edgeFinset_iterHexGraph_of_not_isBipartite G hconn hbip hk 0
      rwa [card_hexVertIter_zero, card_edgeFinset_iterHexGraph_zero] at h
    rw [normLapSpectrum_hexGraph_erase_zero_not_isBipartite G hconn hbip hk]
    simp only [Multiset.prod_add, Multiset.prod_nsmul, hq5, hq3, hr0, hfib, hFcard, hP]
    set a := E + 1 - Fintype.card V
    set c := E - Fintype.card V
    set d := Fintype.card V - 1
    have hN0 : Fintype.card V = d + 1 := by omega
    have hpow2 : (2 : ℝ) ^ (4 * E) = (4 : ℝ) * (4 : ℝ) ^ a * (4 : ℝ) ^ c * (16 : ℝ) ^ d := by
      have hexp : 4 * E = 2 + 2 * a + 2 * c + 4 * d := by omega
      rw [hexp, pow_add, pow_add, pow_add,
        show (2 : ℝ) ^ 2 = 4 by norm_num,
        show (2 : ℝ) ^ (2 * a) = (4 : ℝ) ^ a by rw [pow_mul]; norm_num,
        show (2 : ℝ) ^ (2 * c) = (4 : ℝ) ^ c by rw [pow_mul]; norm_num,
        show (2 : ℝ) ^ (4 * d) = (16 : ℝ) ^ d by rw [pow_mul]; norm_num]
    rw [show 4 * k * G.edgeFinset.card = 4 * E by ring, hN0, hpow2,
      show (((k : ℝ) + 5) / (16 * (k : ℝ) + 16)) = ((k : ℝ) + 5) / (16 * ((k : ℝ) + 1)) by ring]
    simp only [div_pow, mul_pow, one_pow]
    rw [pow_add _ d 1, pow_one]
    field_simp [hk1]

/-- One-step natural-number spanning-tree count formula for `hexGraph G k` (`1 ≤ k`). -/
theorem card_spanningTree_hexGraph_nat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V] {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (hexGraph G k).SpanningTree =
      (k + 5) ^ (Fintype.card V - 1) * 5 ^ (k * G.edgeFinset.card + 1 - Fintype.card V) *
        Fintype.card G.SpanningTree := by
  classical
  have hconn_hex : (hexGraph G k).Connected := (hexGraph_connected_iff G k).mpr hconn
  have _ : Nontrivial (HexVert G k) := (nontrivial_hexVert_iff G k).mpr ‹_›
  have hedge : 0 < G.edgeFinset.card := by
    have h := (two_le_card_hexVertIter_and_edge_pos G hconn k 0).2
    rw [card_edgeFinset_iterHexGraph_zero] at h
    convert h
  have hdeg_hex : ∏ x : HexVert G k, ((hexGraph G k).degree x : ℝ) =
      ((k : ℝ) + 1) ^ Fintype.card V * (2 : ℝ) ^ (4 * k * G.edgeFinset.card) *
        ∏ v : V, (G.degree v : ℝ) := by
    convert prod_degree_hexGraph G k
  have hedge_hex : (hexGraph G k).edgeFinset.card = (5 * k + 1) * G.edgeFinset.card := by
    convert card_edgeFinset_hexGraph G k
  have hprod_hex : ((normLapSpectrum (hexGraph G k)).erase 0).prod =
      ((5 * (k : ℝ) + 1) * ((k : ℝ) + 5) ^ (Fintype.card V - 1) *
          (5 : ℝ) ^ (k * G.edgeFinset.card + 1 - Fintype.card V)) /
        (((k : ℝ) + 1) ^ Fintype.card V * (2 : ℝ) ^ (4 * k * G.edgeFinset.card)) *
        ((normLapSpectrum G).erase 0).prod := by
    convert prod_erase_zero_hexGraph G hconn hk
  have hreal : (Fintype.card (hexGraph G k).SpanningTree : ℝ) =
      (((k + 5) ^ (Fintype.card V - 1) * 5 ^ (k * G.edgeFinset.card + 1 - Fintype.card V) *
          Fintype.card G.SpanningTree : ℕ) : ℝ) := by
    push_cast
    rw [card_spanningTree_eq_prod_degree_mul_prod_erase_zero_div (hexGraph G k) hconn_hex,
      card_spanningTree_eq_prod_degree_mul_prod_erase_zero_div G hconn,
      hdeg_hex, hedge_hex, hprod_hex]
    have hE : (G.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hedge.ne'
    have hk1 : ((k : ℝ) + 1) ^ Fintype.card V ≠ 0 := by positivity
    have h5k1 : (5 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (4 * k * G.edgeFinset.card) ≠ 0 := by positivity
    push_cast
    field_simp [hE, hk1, h5k1, h2]
  exact_mod_cast hreal

end OneStepApplications

/-! ### 3. Recurrence Coefficients (`eq47`, `eq48`) -/

section Coefficients

/-- Geometric coefficient `μ = ((k + 5) / (24 k)) * ((5 (5k + 1) / (k + 5)) ^ n - 1)`. -/
noncomputable def muCoeff (k n : ℕ) : ℝ :=
  (((k : ℝ) + 5) / (24 * (k : ℝ))) * (((5 * (5 * (k : ℝ) + 1) / ((k : ℝ) + 5)) ^ n) - 1)

/-- Definitional expansion of `muCoeff`. -/
theorem muCoeff_def (k n : ℕ) :
    muCoeff k n =
      (((k : ℝ) + 5) / (24 * (k : ℝ))) * (((5 * (5 * (k : ℝ) + 1) / ((k : ℝ) + 5)) ^ n) - 1) :=
  rfl

/-- Base value `muCoeff k 0 = 0`. -/
@[simp, grind =]
theorem muCoeff_zero (k : ℕ) : muCoeff k 0 = 0 := by
  simp [muCoeff_def]

/-- Base value `muCoeff k 1 = 1` for `1 ≤ k`. -/
theorem muCoeff_one {k : ℕ} (hk : 1 ≤ k) : muCoeff k 1 = 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [muCoeff_def, pow_one]
  field_simp [hk_pos.ne', show ((k : ℝ) + 5) ≠ 0 by positivity]
  ring

/-- Step recurrence `muCoeff k (n + 1) = (5 (5k + 1) / (k + 5)) * muCoeff k n + 1` for `1 ≤ k`. -/
theorem muCoeff_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    muCoeff k (n + 1) = (5 * (5 * (k : ℝ) + 1) / ((k : ℝ) + 5)) * muCoeff k n + 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [muCoeff_def, muCoeff_def, pow_succ']
  field_simp [hk_pos.ne', show ((k : ℝ) + 5) ≠ 0 by positivity]
  ring

/-- Geometric coefficient `η = -((k + 5) / k) * ((5 / (k + 5)) ^ n - 1)`. -/
noncomputable def etaCoeff (k n : ℕ) : ℝ :=
  -(((k : ℝ) + 5) / (k : ℝ)) * (((5 / ((k : ℝ) + 5)) ^ n) - 1)

/-- Definitional expansion of `etaCoeff`. -/
theorem etaCoeff_def (k n : ℕ) :
    etaCoeff k n = -(((k : ℝ) + 5) / (k : ℝ)) * (((5 / ((k : ℝ) + 5)) ^ n) - 1) :=
  rfl

/-- Base value `etaCoeff k 0 = 0`. -/
@[simp, grind =]
theorem etaCoeff_zero (k : ℕ) : etaCoeff k 0 = 0 := by
  simp [etaCoeff_def]

/-- Base value `etaCoeff k 1 = 1` for `1 ≤ k`. -/
theorem etaCoeff_one {k : ℕ} (hk : 1 ≤ k) : etaCoeff k 1 = 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [etaCoeff_def, pow_one]
  field_simp [hk_pos.ne', show ((k : ℝ) + 5) ≠ 0 by positivity]
  ring

/-- Step recurrence `etaCoeff k (n + 1) = (5 / (k + 5)) * etaCoeff k n + 1` for `1 ≤ k`. -/
theorem etaCoeff_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    etaCoeff k (n + 1) = (5 / ((k : ℝ) + 5)) * etaCoeff k n + 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [etaCoeff_def, etaCoeff_def, pow_succ']
  field_simp [hk_pos.ne', show ((k : ℝ) + 5) ≠ 0 by positivity]
  ring

/-- Geometric coefficient `ξ = ((5k + 1) ^ n - 1) / (5k)`. -/
noncomputable def xiCoeff (k n : ℕ) : ℝ :=
  (((5 * (k : ℝ) + 1) ^ n) - 1) / (5 * (k : ℝ))

/-- Definitional expansion of `xiCoeff`. -/
theorem xiCoeff_def (k n : ℕ) :
    xiCoeff k n = (((5 * (k : ℝ) + 1) ^ n) - 1) / (5 * (k : ℝ)) :=
  rfl

/-- Base value `xiCoeff k 0 = 0`. -/
@[simp, grind =]
theorem xiCoeff_zero (k : ℕ) : xiCoeff k 0 = 0 := by
  simp [xiCoeff_def]

/-- Base value `xiCoeff k 1 = 1` for `1 ≤ k`. -/
theorem xiCoeff_one {k : ℕ} (hk : 1 ≤ k) : xiCoeff k 1 = 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [xiCoeff_def, pow_one]
  field_simp [hk_pos.ne']
  ring

/-- Step recurrence `xiCoeff k (n + 1) = xiCoeff k n + (5k + 1) ^ n` for `1 ≤ k`. -/
theorem xiCoeff_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    xiCoeff k (n + 1) = xiCoeff k n + (5 * (k : ℝ) + 1) ^ n := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [xiCoeff_def, xiCoeff_def, pow_succ]
  field_simp [hk_pos.ne']
  ring

/-- Sum representation `xiCoeff k n = ∑ i ∈ Finset.range n, (5k + 1) ^ i` for `1 ≤ k`. -/
theorem xiCoeff_eq_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    xiCoeff k n = ∑ i ∈ Finset.range n, (5 * (k : ℝ) + 1) ^ i := by
  induction n with
  | zero => simp
  | succ n ih => rw [xiCoeff_succ hk, Finset.sum_range_succ, ih]

end Coefficients

/-! ### 4. General $k$-Hexagonal Applications ($H^k_n(G)$, $1 \le k$) -/

section GeneralKHexagonal

/-- One-step recurrence for the Kemeny constant of `iterHexGraph G k n` (`1 ≤ k`, `1 ≤ n`). -/
theorem theo45_kemenyConstant_rec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V] {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    (iterHexGraph G k n).kemenyConstant =
      ((25 * (k : ℝ) + 5) / ((k : ℝ) + 5)) * (iterHexGraph G k (n - 1)).kemenyConstant +
        ((8 * (k : ℝ) * (5 * (k : ℝ) + 21) / (5 * ((k : ℝ) + 5))) *
            (5 * (k : ℝ) + 1) ^ (n - 1) +
          32 * (k : ℝ) / (5 * ((k : ℝ) + 5))) * (G.edgeFinset.card : ℝ) -
        (8 * (k : ℝ) / ((k : ℝ) + 5)) * (Fintype.card V : ℝ) +
        4 * (5 * (k : ℝ) ^ 2 - 23 * (k : ℝ)) / (((k : ℝ) + 5) * (5 * (k : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have _ : Nontrivial (HexVertIter G k m) := (nontrivial_hexVertIter_iff G k m).mpr ‹_›
  have hconn_m : (iterHexGraph G k m).Connected := (iterHexGraph_connected_iff G k m).mpr hconn
  have hiso := (iterHexGraphSuccIso G k m).symm.kemenyConstant_eq
    ((hexGraph_connected_iff _ k).mpr hconn_m)
  rw [hiso, kemenyConstant_hexGraph (iterHexGraph G k m) hconn_m hk,
    card_edgeFinset_iterHexGraph, card_hexVertIter_real]
  have hk5 : ((k : ℝ) + 5) ≠ 0 := by positivity
  have h5k1 : (5 * (k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hk5, h5k1]
  ring

/-- Closed-form Kemeny constant of `iterHexGraph G k n` (`1 ≤ k`, `n : ℕ`). -/
theorem theo45_kemenyConstant_closed {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (iterHexGraph G k n).kemenyConstant =
      ((25 * (k : ℝ) + 5) / ((k : ℝ) + 5)) ^ n * G.kemenyConstant +
        ((8 * (k : ℝ) * (5 * (k : ℝ) + 21) * etaCoeff k n / (5 * ((k : ℝ) + 5))) *
            (5 * (k : ℝ) + 1) ^ (n - 1) +
          32 * (k : ℝ) * muCoeff k n / (5 * ((k : ℝ) + 5))) * (G.edgeFinset.card : ℝ) -
        (8 * (k : ℝ) * muCoeff k n / ((k : ℝ) + 5)) * (Fintype.card V : ℝ) +
        4 * (5 * (k : ℝ) ^ 2 - 23 * (k : ℝ)) * muCoeff k n /
          (((k : ℝ) + 5) * (5 * (k : ℝ) + 1)) := by
  have hk5 : ((k : ℝ) + 5) ≠ 0 := by positivity
  have h5k1 : (5 * (k : ℝ) + 1) ≠ 0 := by positivity
  induction n with
  | zero =>
    change G.kemenyConstant = _
    simp
  | succ n ih =>
    rw [theo45_kemenyConstant_rec G hconn hk (by omega : 1 ≤ n + 1), Nat.add_sub_cancel, ih,
      muCoeff_succ hk n, etaCoeff_succ hk n]
    cases n with
    | zero =>
      simp only [etaCoeff_zero, mul_zero, zero_div, pow_zero, mul_one, muCoeff_zero, add_zero,
        zero_add, pow_one]
      field_simp [hk5, h5k1]
      ring
    | succ m =>
      rw [Nat.add_sub_cancel, show (5 * (k : ℝ) + 1) ^ (m + 1) =
        (5 * (k : ℝ) + 1) * (5 * (k : ℝ) + 1) ^ m by rw [pow_succ'],
        show ((25 * (k : ℝ) + 5) / ((k : ℝ) + 5)) ^ ((m + 1) + 1) =
          ((25 * (k : ℝ) + 5) / ((k : ℝ) + 5)) *
            ((25 * (k : ℝ) + 5) / ((k : ℝ) + 5)) ^ (m + 1) by rw [pow_succ']]
      generalize ((25 * (k : ℝ) + 5) / ((k : ℝ) + 5)) ^ (m + 1) = rpow
      field_simp [hk5, h5k1]
      ring

/-- Repaired one-step recurrence for the multiplicative degree-Kirchhoff index of
`iterHexGraph G k n` (`1 ≤ k`, `1 ≤ n`), supplying the missing factor `k` in the
`64 * k / (5 * (k + 5)) * (5 * k + 1) ^ n` term of `(G.edgeFinset.card : ℝ) ^ 2` so that it
matches `theo45_kemenyConstant_rec` and `eq46_multiplicativeDegreeKirchhoff_closed`. -/
theorem theo46_multiplicativeDegreeKirchhoff_rec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (iterHexGraph G k n).multiplicativeDegreeKirchhoff =
      (5 * (5 * (k : ℝ) + 1) ^ 2 / ((k : ℝ) + 5)) *
          (iterHexGraph G k (n - 1)).multiplicativeDegreeKirchhoff -
        (16 * (k : ℝ) * (5 * (k : ℝ) + 1) ^ n / ((k : ℝ) + 5)) *
          (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) +
        ((64 * (k : ℝ) / (5 * ((k : ℝ) + 5))) * (5 * (k : ℝ) + 1) ^ n +
          (16 * (k : ℝ) * (5 * (k : ℝ) + 21) / (5 * ((k : ℝ) + 5))) *
            (5 * (k : ℝ) + 1) ^ (2 * n - 1)) * (G.edgeFinset.card : ℝ) ^ 2 +
        (8 * (5 * (k : ℝ) ^ 2 - 23 * (k : ℝ)) / ((k : ℝ) + 5)) *
          (5 * (k : ℝ) + 1) ^ (n - 1) * (G.edgeFinset.card : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have hconn_n : (iterHexGraph G k (m + 1)).Connected :=
    (iterHexGraph_connected_iff G k (m + 1)).mpr hconn
  have hconn_m : (iterHexGraph G k m).Connected :=
    (iterHexGraph_connected_iff G k m).mpr hconn
  let H₁ := iterHexGraph G k (m + 1)
  let H₀ := iterHexGraph G k m
  have hR₁ := H₁.multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_kemenyConstant hconn_n
  have hR₀ := H₀.multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_kemenyConstant hconn_m
  change (iterHexGraph G k (m + 1)).multiplicativeDegreeKirchhoff = _ at hR₁
  change (iterHexGraph G k m).multiplicativeDegreeKirchhoff = _ at hR₀
  rw [hR₁, hR₀, theo45_kemenyConstant_rec G hconn hk (by omega : 1 ≤ m + 1), Nat.add_sub_cancel,
    card_edgeFinset_iterHexGraph, card_edgeFinset_iterHexGraph]
  have hk5 : ((k : ℝ) + 5) ≠ 0 := by positivity
  have h5k1 : (5 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hexp : 2 * (m + 1) - 1 = (m + 1) + m := by omega
  push_cast
  rw [pow_succ (5 * (k : ℝ) + 1) m, hexp, pow_add (5 * (k : ℝ) + 1) (m + 1) m,
    pow_succ (5 * (k : ℝ) + 1) m]
  field_simp [hk5, h5k1]
  ring

/-- Closed-form multiplicative degree-Kirchhoff index of `iterHexGraph G k n` (`1 ≤ k`, `n : ℕ`). -/
theorem eq46_multiplicativeDegreeKirchhoff_closed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (iterHexGraph G k n).multiplicativeDegreeKirchhoff =
      (5 * (5 * (k : ℝ) + 1) ^ 2 / ((k : ℝ) + 5)) ^ n * G.multiplicativeDegreeKirchhoff -
        (16 * (k : ℝ) * (5 * (k : ℝ) + 1) ^ n * muCoeff k n / ((k : ℝ) + 5)) *
          (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) +
        ((64 * (k : ℝ) * muCoeff k n / (5 * ((k : ℝ) + 5))) * (5 * (k : ℝ) + 1) ^ n +
          (16 * (k : ℝ) * (5 * (k : ℝ) + 21) * etaCoeff k n / (5 * ((k : ℝ) + 5))) *
            (5 * (k : ℝ) + 1) ^ (2 * n - 1)) * (G.edgeFinset.card : ℝ) ^ 2 +
        (8 * (5 * (k : ℝ) ^ 2 - 23 * (k : ℝ)) * muCoeff k n / ((k : ℝ) + 5)) *
          (5 * (k : ℝ) + 1) ^ (n - 1) * (G.edgeFinset.card : ℝ) := by
  have hconn_n : (iterHexGraph G k n).Connected := (iterHexGraph_connected_iff G k n).mpr hconn
  rw [(iterHexGraph G k n).multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_kemenyConstant
      hconn_n,
    G.multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_kemenyConstant hconn,
    theo45_kemenyConstant_closed G hconn hk n, card_edgeFinset_iterHexGraph]
  have hk5 : ((k : ℝ) + 5) ≠ 0 := by positivity
  have h5k1 : (5 * (k : ℝ) + 1) ≠ 0 := by positivity
  cases n with
  | zero => simp
  | succ m =>
    have hexp : 2 * (m + 1) - 1 = (m + 1) + m := by omega
    push_cast
    rw [hexp, pow_add (5 * (k : ℝ) + 1) (m + 1) m]
    have hbase : (5 * (k : ℝ) + 1) ^ (m + 1) * ((25 * (k : ℝ) + 5) / ((k : ℝ) + 5)) ^ (m + 1) =
        (5 * (5 * (k : ℝ) + 1) ^ 2 / ((k : ℝ) + 5)) ^ (m + 1) := by
      rw [← mul_pow]
      congr 1
      ring
    rw [← hbase, pow_succ (5 * (k : ℝ) + 1) m]
    generalize ((25 * (k : ℝ) + 5) / ((k : ℝ) + 5)) ^ (m + 1) = rpow
    generalize (5 * (k : ℝ) + 1) ^ m = pm
    field_simp [hk5, h5k1]
    ring

/-- One-step natural-number spanning-tree recurrence for `iterHexGraph G k n`
(`1 ≤ k`, `1 ≤ n`). -/
theorem theo48_card_spanningTree_rec_nat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Fintype.card (iterHexGraph G k n).SpanningTree =
      (k + 5) ^ (Fintype.card (HexVertIter G k (n - 1)) - 1) *
        5 ^ (k * (iterHexGraph G k (n - 1)).edgeFinset.card + 1 -
          Fintype.card (HexVertIter G k (n - 1))) *
        Fintype.card (iterHexGraph G k (n - 1)).SpanningTree := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have _ : Nontrivial (HexVertIter G k m) := (nontrivial_hexVertIter_iff G k m).mpr ‹_›
  have hconn_m : (iterHexGraph G k m).Connected := (iterHexGraph_connected_iff G k m).mpr hconn
  rw [iso_card_spanningTree_eq (iterHexGraphSuccIso G k m).symm]
  exact card_spanningTree_hexGraph_nat (iterHexGraph G k m) hconn_m hk

/-- One-step real-exponent spanning-tree recurrence for `iterHexGraph G k n`
(`1 ≤ k`, `1 ≤ n`). -/
theorem theo48_card_spanningTree_rec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V] {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    (Fintype.card (iterHexGraph G k n).SpanningTree : ℝ) =
      ((k : ℝ) + 5) ^ ((Fintype.card V : ℝ) +
          (4 / 5 : ℝ) * ((5 * (k : ℝ) + 1) ^ (n - 1) - 1) * (G.edgeFinset.card : ℝ) - 1) *
        (5 : ℝ) ^ (((5 * (k : ℝ) - 4) / 5 * (5 * (k : ℝ) + 1) ^ (n - 1) + 4 / 5) *
            (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1) *
        (Fintype.card (iterHexGraph G k (n - 1)).SpanningTree : ℝ) := by
  have hnat := congrArg (Nat.cast (R := ℝ)) (theo48_card_spanningTree_rec_nat G hconn hk hn)
  push_cast at hnat
  have h_one_le : 1 ≤ Fintype.card (HexVertIter G k (n - 1)) :=
    (two_le_card_hexVertIter_and_edge_pos G hconn k (n - 1)).1.trans' (by decide)
  have h_le : Fintype.card (HexVertIter G k (n - 1)) ≤
      k * (iterHexGraph G k (n - 1)).edgeFinset.card + 1 := by
    have hsub := card_sub_one_le_mul_card_edgeFinset_iterHexGraph G hconn hk (n - 1)
    omega
  have hexp1 : ((Fintype.card (HexVertIter G k (n - 1)) - 1 : ℕ) : ℝ) =
      (Fintype.card V : ℝ) +
        (4 / 5 : ℝ) * ((5 * (k : ℝ) + 1) ^ (n - 1) - 1) * (G.edgeFinset.card : ℝ) - 1 := by
    rw [Nat.cast_sub h_one_le, card_hexVertIter_real]
    norm_num
  have hexp2 :
      ((k * (iterHexGraph G k (n - 1)).edgeFinset.card + 1 -
          Fintype.card (HexVertIter G k (n - 1)) : ℕ) : ℝ) =
        ((5 * (k : ℝ) - 4) / 5 * (5 * (k : ℝ) + 1) ^ (n - 1) + 4 / 5) *
            (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1 := by
    rw [Nat.cast_sub h_le]
    push_cast
    rw [card_edgeFinset_iterHexGraph, card_hexVertIter_real]
    push_cast
    ring
  rw [hnat, ← Real.rpow_natCast ((k : ℝ) + 5), ← Real.rpow_natCast (5 : ℝ), hexp1, hexp2]

/-- Closed-form natural-number spanning-tree formula for `iterHexGraph G k n`
(`1 ≤ k`, `n : ℕ`). -/
theorem theo48_card_spanningTree_closed_nat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Fintype.card (iterHexGraph G k n).SpanningTree =
      (k + 5) ^ (∑ i ∈ Finset.range n, (Fintype.card (HexVertIter G k i) - 1)) *
        5 ^ (∑ i ∈ Finset.range n,
          (k * (iterHexGraph G k i).edgeFinset.card + 1 - Fintype.card (HexVertIter G k i))) *
        Fintype.card G.SpanningTree := by
  induction n with
  | zero =>
    change Fintype.card G.SpanningTree = _
    simp
  | succ n ih =>
    rw [theo48_card_spanningTree_rec_nat G hconn hk (by omega : 1 ≤ n + 1),
      Nat.add_sub_cancel, ih, Finset.sum_range_succ, Finset.sum_range_succ, pow_add, pow_add]
    ring

/-- Closed-form real-exponent spanning-tree formula for `iterHexGraph G k n`
(`1 ≤ k`, `n : ℕ`). -/
theorem theo48_card_spanningTree_closed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (Fintype.card (iterHexGraph G k n).SpanningTree : ℝ) =
      ((k : ℝ) + 5) ^ ((n : ℝ) * ((Fintype.card V : ℝ) - (4 / 5 : ℝ) *
          (G.edgeFinset.card : ℝ) - 1) + (4 / 5 : ℝ) * xiCoeff k n * (G.edgeFinset.card : ℝ)) *
        (5 : ℝ) ^ ((n : ℝ) * ((4 / 5 : ℝ) * (G.edgeFinset.card : ℝ) -
          (Fintype.card V : ℝ) + 1) + ((5 * (k : ℝ) - 4) / 5) * xiCoeff k n *
          (G.edgeFinset.card : ℝ)) *
        (Fintype.card G.SpanningTree : ℝ) := by
  have hnat := congrArg (Nat.cast (R := ℝ)) (theo48_card_spanningTree_closed_nat G hconn hk n)
  push_cast at hnat
  have hexp1 : ((∑ i ∈ Finset.range n, (Fintype.card (HexVertIter G k i) - 1) : ℕ) : ℝ) =
      (n : ℝ) * ((Fintype.card V : ℝ) - (4 / 5 : ℝ) * (G.edgeFinset.card : ℝ) - 1) +
        (4 / 5 : ℝ) * xiCoeff k n * (G.edgeFinset.card : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ i ∈ Finset.range n,
        ((Fintype.card (HexVertIter G k i) - 1 : ℕ) : ℝ) =
          ((Fintype.card V : ℝ) - (4 / 5 : ℝ) * (G.edgeFinset.card : ℝ) - 1) +
            (4 / 5 : ℝ) * ((5 * (k : ℝ) + 1) ^ i * (G.edgeFinset.card : ℝ)) := fun i _ ↦ by
      have h1 : 1 ≤ Fintype.card (HexVertIter G k i) :=
        (two_le_card_hexVertIter_and_edge_pos G hconn k i).1.trans' (by decide)
      rw [Nat.cast_sub h1, card_hexVertIter_real]
      norm_num
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, xiCoeff_eq_sum hk n]
    ring
  have hexp2 :
      ((∑ i ∈ Finset.range n,
          (k * (iterHexGraph G k i).edgeFinset.card + 1 - Fintype.card (HexVertIter G k i)) : ℕ) :
          ℝ) =
        (n : ℝ) * ((4 / 5 : ℝ) * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1) +
          ((5 * (k : ℝ) - 4) / 5) * xiCoeff k n * (G.edgeFinset.card : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ i ∈ Finset.range n,
        ((k * (iterHexGraph G k i).edgeFinset.card + 1 -
            Fintype.card (HexVertIter G k i) : ℕ) : ℝ) =
          ((4 / 5 : ℝ) * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1) +
            ((5 * (k : ℝ) - 4) / 5) * ((5 * (k : ℝ) + 1) ^ i * (G.edgeFinset.card : ℝ)) :=
      fun i _ ↦ by
        have hle : Fintype.card (HexVertIter G k i) ≤
            k * (iterHexGraph G k i).edgeFinset.card + 1 := by
          have hsub := card_sub_one_le_mul_card_edgeFinset_iterHexGraph G hconn hk i
          omega
        rw [Nat.cast_sub hle]
        push_cast
        rw [card_edgeFinset_iterHexGraph, card_hexVertIter_real]
        push_cast
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, xiCoeff_eq_sum hk n]
    ring
  rw [hnat, ← Real.rpow_natCast ((k : ℝ) + 5), ← Real.rpow_natCast (5 : ℝ), hexp1, hexp2]

end GeneralKHexagonal

/-! ### 5. Hexagonal Applications ($H_n(G) = H^1_n(G)$) -/

section Hexagonal

/-- One-step recurrence for the Kemeny constant of `iterHexagonalGraph G n` (`1 ≤ n`). -/
theorem theo43_kemenyConstant_rec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V] {n : ℕ} (hn : 1 ≤ n) :
    (iterHexagonalGraph G n).kemenyConstant =
      5 * (iterHexagonalGraph G (n - 1)).kemenyConstant -
        (4 / 3 : ℝ) * (Fintype.card V : ℝ) +
        ((104 / 15 : ℝ) * (6 : ℝ) ^ (n - 1) + 16 / 15) * (G.edgeFinset.card : ℝ) - 2 := by
  change (iterHexGraph G 1 n).kemenyConstant = _
  rw [theo45_kemenyConstant_rec G hconn le_rfl hn]
  norm_num
  ring

/-- Closed-form Kemeny constant of `iterHexagonalGraph G n` (`n : ℕ`). -/
theorem theo43_kemenyConstant_closed {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V] (n : ℕ) :
    (iterHexagonalGraph G n).kemenyConstant =
      (5 : ℝ) ^ n * G.kemenyConstant -
        (1 / 3 : ℝ) * ((5 : ℝ) ^ n - 1) * (Fintype.card V : ℝ) +
        (104 / 3 : ℝ) * (((6 / 5 : ℝ) ^ n) - 1) * (5 : ℝ) ^ (n - 1) * (G.edgeFinset.card : ℝ) +
        (4 / 15 : ℝ) * ((5 : ℝ) ^ n - 1) * (G.edgeFinset.card : ℝ) -
        (1 / 2 : ℝ) * ((5 : ℝ) ^ n - 1) := by
  change (iterHexGraph G 1 n).kemenyConstant = _
  rw [theo45_kemenyConstant_closed G hconn le_rfl n, muCoeff_def, etaCoeff_def]
  cases n with
  | zero => simp
  | succ m =>
    have h5m : (5 : ℝ) ^ m ≠ 0 := by positivity
    have h6m : (6 : ℝ) ^ m ≠ 0 := by positivity
    rw [Nat.add_sub_cancel]
    norm_num
    rw [div_pow, div_pow, pow_succ (5 : ℝ) m, pow_succ (6 : ℝ) m]
    field_simp [h5m, h6m]
    ring

/-- One-step recurrence for the multiplicative degree-Kirchhoff index of
`iterHexagonalGraph G n` (`1 ≤ n`). -/
theorem theo42_multiplicativeDegreeKirchhoff_rec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {n : ℕ} (hn : 1 ≤ n) :
    (iterHexagonalGraph G n).multiplicativeDegreeKirchhoff =
      30 * (iterHexagonalGraph G (n - 1)).multiplicativeDegreeKirchhoff -
        16 * (6 : ℝ) ^ (n - 1) * (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) +
        ((416 / 5 : ℝ) * (6 : ℝ) ^ (2 * n - 2) + (64 / 5 : ℝ) * (6 : ℝ) ^ (n - 1)) *
          (G.edgeFinset.card : ℝ) ^ 2 -
        24 * (6 : ℝ) ^ (n - 1) * (G.edgeFinset.card : ℝ) := by
  change (iterHexGraph G 1 n).multiplicativeDegreeKirchhoff = _
  rw [theo46_multiplicativeDegreeKirchhoff_rec G hconn le_rfl hn]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h2m' : 2 * (m + 1) - 2 = 2 * m := by omega
  rw [Nat.add_sub_cancel, h2m, h2m']
  norm_num
  rw [pow_succ (6 : ℝ) m, pow_succ (6 : ℝ) (2 * m)]
  ring

/-- Closed-form multiplicative degree-Kirchhoff index of `iterHexagonalGraph G n` (`n : ℕ`). -/
theorem eq29_multiplicativeDegreeKirchhoff_closed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V] (n : ℕ) :
    (iterHexagonalGraph G n).multiplicativeDegreeKirchhoff =
      (30 : ℝ) ^ n * G.multiplicativeDegreeKirchhoff -
        4 * (6 : ℝ) ^ (n - 1) * ((5 : ℝ) ^ n - 1) * (G.edgeFinset.card : ℝ) *
          (Fintype.card V : ℝ) +
        (16 / 5 : ℝ) * (6 : ℝ) ^ (n - 1) * ((5 : ℝ) ^ n - 1) * (G.edgeFinset.card : ℝ) ^ 2 +
        416 * (30 : ℝ) ^ (n - 1) * (((6 / 5 : ℝ) ^ n) - 1) * (G.edgeFinset.card : ℝ) ^ 2 -
        6 * (6 : ℝ) ^ (n - 1) * ((5 : ℝ) ^ n - 1) * (G.edgeFinset.card : ℝ) := by
  change (iterHexGraph G 1 n).multiplicativeDegreeKirchhoff = _
  rw [eq46_multiplicativeDegreeKirchhoff_closed G hconn le_rfl n, muCoeff_def, etaCoeff_def]
  cases n with
  | zero => simp
  | succ m =>
    have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [Nat.add_sub_cancel, h2m]
    norm_num
    rw [show ((5 : ℝ) / 6) ^ (m + 1) = (5 : ℝ) ^ (m + 1) / (6 : ℝ) ^ (m + 1) by rw [div_pow],
      show (6 / 5 : ℝ) ^ (m + 1) = (6 : ℝ) ^ (m + 1) / (5 : ℝ) ^ (m + 1) by rw [div_pow],
      show (30 : ℝ) ^ m = (5 : ℝ) ^ m * (6 : ℝ) ^ m by rw [← mul_pow]; norm_num,
      pow_succ (6 : ℝ) m, pow_add (6 : ℝ) (2 * m) 1, pow_one,
      show (6 : ℝ) ^ (2 * m) = (6 : ℝ) ^ m * (6 : ℝ) ^ m by rw [← pow_add, two_mul],
      pow_succ (5 : ℝ) m]
    have h5m : (5 : ℝ) ^ m ≠ 0 := by positivity
    have h6m : (6 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h5m, h6m]
    ring

/-- One-step natural-number spanning-tree recurrence for `iterHexagonalGraph G n` (`1 ≤ n`). -/
theorem thm404_card_spanningTree_rec_nat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (iterHexagonalGraph G n).SpanningTree =
      5 ^ ((iterHexagonalGraph G (n - 1)).edgeFinset.card + 1 -
          Fintype.card (HexVertIter G 1 (n - 1))) *
        6 ^ (Fintype.card (HexVertIter G 1 (n - 1)) - 1) *
        Fintype.card (iterHexagonalGraph G (n - 1)).SpanningTree := by
  change Fintype.card (iterHexGraph G 1 n).SpanningTree = _
  rw [theo48_card_spanningTree_rec_nat G hconn le_rfl hn, one_mul]
  ring

/-- One-step real-exponent spanning-tree recurrence for `iterHexagonalGraph G n` (`1 ≤ n`). -/
theorem thm404_card_spanningTree_rec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V] {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (iterHexagonalGraph G n).SpanningTree : ℝ) =
      (5 : ℝ) ^ (((1 / 5 : ℝ) * (6 : ℝ) ^ (n - 1) + 4 / 5) * (G.edgeFinset.card : ℝ) -
          (Fintype.card V : ℝ) + 1) *
        (6 : ℝ) ^ ((Fintype.card V : ℝ) +
          (4 / 5 : ℝ) * ((6 : ℝ) ^ (n - 1) - 1) * (G.edgeFinset.card : ℝ) - 1) *
        (Fintype.card (iterHexagonalGraph G (n - 1)).SpanningTree : ℝ) := by
  change (Fintype.card (iterHexGraph G 1 n).SpanningTree : ℝ) = _
  rw [theo48_card_spanningTree_rec G hconn le_rfl hn, Nat.cast_one]
  rw [show (1 : ℝ) + 5 = 6 by norm_num, show 5 * (1 : ℝ) + 1 = 6 by norm_num,
    show (5 * (1 : ℝ) - 4) / 5 = 1 / 5 by norm_num, mul_comm ((6 : ℝ) ^ _)]

/-- Closed-form natural-number spanning-tree formula for `iterHexagonalGraph G n` (`n : ℕ`). -/
theorem thm404_card_spanningTree_closed_nat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V] (n : ℕ) :
    Fintype.card (iterHexagonalGraph G n).SpanningTree =
      5 ^ (∑ i ∈ Finset.range n,
          ((iterHexagonalGraph G i).edgeFinset.card + 1 - Fintype.card (HexVertIter G 1 i))) *
        6 ^ (∑ i ∈ Finset.range n, (Fintype.card (HexVertIter G 1 i) - 1)) *
        Fintype.card G.SpanningTree := by
  change Fintype.card (iterHexGraph G 1 n).SpanningTree = _
  rw [theo48_card_spanningTree_closed_nat G hconn le_rfl n]
  simp only [one_mul]
  ring

/-- Closed-form real-exponent spanning-tree formula for `iterHexagonalGraph G n` (`n : ℕ`). -/
theorem thm404_card_spanningTree_closed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V] (n : ℕ) :
    (Fintype.card (iterHexagonalGraph G n).SpanningTree : ℝ) =
      (5 : ℝ) ^ ((n : ℝ) * ((4 / 5 : ℝ) * (G.edgeFinset.card : ℝ) -
          (Fintype.card V : ℝ) + 1) + (1 / 25 : ℝ) * ((6 : ℝ) ^ n - 1) *
          (G.edgeFinset.card : ℝ)) *
        (6 : ℝ) ^ ((n : ℝ) * ((Fintype.card V : ℝ) - (4 / 5 : ℝ) *
          (G.edgeFinset.card : ℝ) - 1) + (4 / 25 : ℝ) * ((6 : ℝ) ^ n - 1) *
          (G.edgeFinset.card : ℝ)) *
        (Fintype.card G.SpanningTree : ℝ) := by
  change (Fintype.card (iterHexGraph G 1 n).SpanningTree : ℝ) = _
  rw [theo48_card_spanningTree_closed G hconn le_rfl n, xiCoeff_def, Nat.cast_one]
  have h1 : (4 / 5 : ℝ) * (((5 * (1 : ℝ) + 1) ^ n - 1) / (5 * (1 : ℝ))) =
      (4 / 25 : ℝ) * ((6 : ℝ) ^ n - 1) := by
    norm_num
    ring
  have h2 : ((5 * (1 : ℝ) - 4) / 5) * (((5 * (1 : ℝ) + 1) ^ n - 1) / (5 * (1 : ℝ))) =
      (1 / 25 : ℝ) * ((6 : ℝ) ^ n - 1) := by
    norm_num
    ring
  rw [show (1 : ℝ) + 5 = 6 by norm_num, h1, h2, mul_comm ((6 : ℝ) ^ _)]

end Hexagonal

/-! ### 6. Section 3.3 $k = 1$ Correspondence and Intended-Domain Witnesses -/

section CorrespondenceAndWitnesses

/-- The `k = 1` iterated graph `iterHexGraph G 1 n` has the same Kemeny constant as
`iterHexagonalGraph G n`. -/
theorem iterHexagonalGraph_kemenyConstant_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    (iterHexagonalGraph G n).kemenyConstant = (iterHexGraph G 1 n).kemenyConstant :=
  rfl

/-- The `k = 1` iterated graph `iterHexGraph G 1 n` has the same multiplicative degree-Kirchhoff
index as `iterHexagonalGraph G n`. -/
theorem iterHexagonalGraph_multiplicativeDegreeKirchhoff_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    (iterHexagonalGraph G n).multiplicativeDegreeKirchhoff =
      (iterHexGraph G 1 n).multiplicativeDegreeKirchhoff :=
  rfl

/-- The `k = 1` iterated graph `iterHexGraph G 1 n` has the same number of spanning trees as
`iterHexagonalGraph G n`. -/
theorem iterHexagonalGraph_card_spanningTree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    Fintype.card (iterHexagonalGraph G n).SpanningTree =
      Fintype.card (iterHexGraph G 1 n).SpanningTree :=
  rfl

/-- Intended-domain bipartite witness on `K_2 = (⊤ : SimpleGraph (Fin 2))` (`N_0 = 2, E_0 = 1`,
where `k * E_0 + 1 - N_0 = 0` at `k = 1`), verifying exact evaluations at `k = 1, n = 1` and
`k = 2, n = 1`. -/
theorem applications_top_fin_two_witness :
    (⊤ : SimpleGraph (Fin 2)).IsBipartite ∧
      (iterHexagonalGraph (⊤ : SimpleGraph (Fin 2)) 1).kemenyConstant = 35 / 6 ∧
      (iterHexagonalGraph (⊤ : SimpleGraph (Fin 2)) 1).multiplicativeDegreeKirchhoff = 70 ∧
      Fintype.card (iterHexagonalGraph (⊤ : SimpleGraph (Fin 2)) 1).SpanningTree = 6 ∧
      (iterHexGraph (⊤ : SimpleGraph (Fin 2)) 2 1).kemenyConstant = 2157 / 154 ∧
      (iterHexGraph (⊤ : SimpleGraph (Fin 2)) 2 1).multiplicativeDegreeKirchhoff = 2157 / 7 ∧
      Fintype.card (iterHexGraph (⊤ : SimpleGraph (Fin 2)) 2 1).SpanningTree = 35 := by
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := SimpleGraph.connected_top
  have hbip : (⊤ : SimpleGraph (Fin 2)).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk id fun {u v} huv ↦ huv⟩
  obtain ⟨hK0, hR0, hT0⟩ := SimpleGraph.degreeKirchhoff_top_fin_two_witness
  have h0K1 : (iterHexagonalGraph (⊤ : SimpleGraph (Fin 2)) (1 - 1)).kemenyConstant = 1 / 2 := hK0
  have h0R1 :
      (iterHexagonalGraph (⊤ : SimpleGraph (Fin 2)) (1 - 1)).multiplicativeDegreeKirchhoff = 1 :=
    hR0
  have h0T1 :
      Fintype.card (iterHexagonalGraph (⊤ : SimpleGraph (Fin 2)) (1 - 1)).SpanningTree = 1 := hT0
  have h0K2 : (iterHexGraph (⊤ : SimpleGraph (Fin 2)) 2 (1 - 1)).kemenyConstant = 1 / 2 := hK0
  have h0R2 :
      (iterHexGraph (⊤ : SimpleGraph (Fin 2)) 2 (1 - 1)).multiplicativeDegreeKirchhoff = 1 := hR0
  have h0T2 :
      Fintype.card (iterHexGraph (⊤ : SimpleGraph (Fin 2)) 2 (1 - 1)).SpanningTree = 1 := hT0
  have hN : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hE : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  refine ⟨hbip, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := theo43_kemenyConstant_rec (⊤ : SimpleGraph (Fin 2)) hconn le_rfl
    rw [h, h0K1, hN, hE]; norm_num
  · have h := theo42_multiplicativeDegreeKirchhoff_rec (⊤ : SimpleGraph (Fin 2)) hconn le_rfl
    rw [h, h0R1, hN, hE]; norm_num
  · have h := thm404_card_spanningTree_rec_nat (⊤ : SimpleGraph (Fin 2)) hconn le_rfl
    have hV1 : Fintype.card (HexVertIter (⊤ : SimpleGraph (Fin 2)) 1 (1 - 1)) = 2 := hN
    have hE1 : (iterHexagonalGraph (⊤ : SimpleGraph (Fin 2)) (1 - 1)).edgeFinset.card = 1 := hE
    rw [h, hV1, hE1, h0T1]; norm_num
  · have h := theo45_kemenyConstant_rec (⊤ : SimpleGraph (Fin 2)) hconn (by decide : 1 ≤ 2) le_rfl
    rw [h, h0K2, hN, hE]; norm_num
  · have h := theo46_multiplicativeDegreeKirchhoff_rec (⊤ : SimpleGraph (Fin 2)) hconn
      (by decide : 1 ≤ 2) le_rfl
    rw [h, h0R2, hN, hE]; norm_num
  · have h := theo48_card_spanningTree_rec_nat (⊤ : SimpleGraph (Fin 2)) hconn
      (by decide : 1 ≤ 2) le_rfl
    have hV2 : Fintype.card (HexVertIter (⊤ : SimpleGraph (Fin 2)) 2 (1 - 1)) = 2 := hN
    have hE2 : (iterHexGraph (⊤ : SimpleGraph (Fin 2)) 2 (1 - 1)).edgeFinset.card = 1 := hE
    rw [h, hV2, hE2, h0T2]; norm_num

/-- Intended-domain non-bipartite witness on `K_3 = (⊤ : SimpleGraph (Fin 3))` (`N_0 = 3, E_0 = 3`),
verifying exact evaluations at `k = 1, n = 1` and `k = 2, n = 1`. -/
theorem applications_top_fin_three_witness :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite ∧
      (iterHexagonalGraph (⊤ : SimpleGraph (Fin 3)) 1).kemenyConstant = 74 / 3 ∧
      (iterHexagonalGraph (⊤ : SimpleGraph (Fin 3)) 1).multiplicativeDegreeKirchhoff = 888 ∧
      Fintype.card (iterHexagonalGraph (⊤ : SimpleGraph (Fin 3)) 1).SpanningTree = 540 ∧
      (iterHexGraph (⊤ : SimpleGraph (Fin 3)) 2 1).kemenyConstant = 11612 / 231 ∧
      (iterHexGraph (⊤ : SimpleGraph (Fin 3)) 2 1).multiplicativeDegreeKirchhoff = 23224 / 7 ∧
      Fintype.card (iterHexGraph (⊤ : SimpleGraph (Fin 3)) 2 1).SpanningTree = 91875 := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  have hnb : ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := by
    rintro ⟨c⟩
    have h01 : (c 0).1 ≠ (c 1).1 := Fin.val_ne_of_ne (c.valid (by decide))
    have h12 : (c 1).1 ≠ (c 2).1 := Fin.val_ne_of_ne (c.valid (by decide))
    have h02 : (c 0).1 ≠ (c 2).1 := Fin.val_ne_of_ne (c.valid (by decide))
    have h0 := (c 0).isLt
    have h1 := (c 1).isLt
    have h2 := (c 2).isLt
    omega
  obtain ⟨hK0, hR0, hT0⟩ := SimpleGraph.degreeKirchhoff_top_fin_three_witness
  have h0K1 : (iterHexagonalGraph (⊤ : SimpleGraph (Fin 3)) (1 - 1)).kemenyConstant = 4 / 3 := hK0
  have h0R1 :
      (iterHexagonalGraph (⊤ : SimpleGraph (Fin 3)) (1 - 1)).multiplicativeDegreeKirchhoff = 8 :=
    hR0
  have h0T1 :
      Fintype.card (iterHexagonalGraph (⊤ : SimpleGraph (Fin 3)) (1 - 1)).SpanningTree = 3 := hT0
  have h0K2 : (iterHexGraph (⊤ : SimpleGraph (Fin 3)) 2 (1 - 1)).kemenyConstant = 4 / 3 := hK0
  have h0R2 :
      (iterHexGraph (⊤ : SimpleGraph (Fin 3)) 2 (1 - 1)).multiplicativeDegreeKirchhoff = 8 := hR0
  have h0T2 :
      Fintype.card (iterHexGraph (⊤ : SimpleGraph (Fin 3)) 2 (1 - 1)).SpanningTree = 3 := hT0
  have hN : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have hE : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  refine ⟨hnb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := theo43_kemenyConstant_rec (⊤ : SimpleGraph (Fin 3)) hconn le_rfl
    rw [h, h0K1, hN, hE]; norm_num
  · have h := theo42_multiplicativeDegreeKirchhoff_rec (⊤ : SimpleGraph (Fin 3)) hconn le_rfl
    rw [h, h0R1, hN, hE]; norm_num
  · have h := thm404_card_spanningTree_rec_nat (⊤ : SimpleGraph (Fin 3)) hconn le_rfl
    have hV1 : Fintype.card (HexVertIter (⊤ : SimpleGraph (Fin 3)) 1 (1 - 1)) = 3 := hN
    have hE1 : (iterHexagonalGraph (⊤ : SimpleGraph (Fin 3)) (1 - 1)).edgeFinset.card = 3 := hE
    rw [h, hV1, hE1, h0T1]; norm_num
  · have h := theo45_kemenyConstant_rec (⊤ : SimpleGraph (Fin 3)) hconn (by decide : 1 ≤ 2) le_rfl
    rw [h, h0K2, hN, hE]; norm_num
  · have h := theo46_multiplicativeDegreeKirchhoff_rec (⊤ : SimpleGraph (Fin 3)) hconn
      (by decide : 1 ≤ 2) le_rfl
    rw [h, h0R2, hN, hE]; norm_num
  · have h := theo48_card_spanningTree_rec_nat (⊤ : SimpleGraph (Fin 3)) hconn
      (by decide : 1 ≤ 2) le_rfl
    have hV2 : Fintype.card (HexVertIter (⊤ : SimpleGraph (Fin 3)) 2 (1 - 1)) = 3 := hN
    have hE2 : (iterHexGraph (⊤ : SimpleGraph (Fin 3)) 2 (1 - 1)).edgeFinset.card = 3 := hE
    rw [h, hV2, hE2, h0T2]; norm_num

end CorrespondenceAndWitnesses

end Papers.arxiv_2504_12781
