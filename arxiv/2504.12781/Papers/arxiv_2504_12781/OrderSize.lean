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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2504_12781.Defs

import PaperLib.Combinatorics.SpectralGraph.IncidenceRank
import PaperLib.Combinatorics.TopologicalIndex.VertexFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order, Size, Degree Products, and Incidence-Rank Bounds for $H^k_n(G)$

Closed-form vertex and edge counts, stepwise vertex-degree products, and combinatorial edge-order
inequalities (under standard Lean axioms) for the $k$-hexagonal graph $H^k(G)$ and its iterates
$H^k_n(G)$:

1. **Closed-form edge and vertex counts**: `card_edgeFinset_iterHexGraph`,
   `five_mul_card_hexVertIter`, `card_hexVertIter_real`, and their `k = 1` specializations
   `card_edgeFinset_iterHexagonalGraph` and `card_hexagonalVertIter_real`.
2. **Degree products**: `prod_degree_hexGraph`, `prod_degree_iterHexGraph_succ`, and the `k = 1`
   degree-product ratio `prod_degree_iterHexagonalGraph_succ`.
3. **Edge-order inequalities**: `card_sub_one_le_mul_card_edgeFinset_iterHexGraph` and
   `card_le_mul_card_edgeFinset_iterHexGraph_of_not_isBipartite`.

## Main declarations

- `Papers.«arxiv-2504.12781».card_edgeFinset_iterHexGraph`
- `Papers.«arxiv-2504.12781».five_mul_card_hexVertIter`
- `Papers.«arxiv-2504.12781».card_hexVertIter_real`
- `Papers.«arxiv-2504.12781».card_edgeFinset_iterHexagonalGraph`
- `Papers.«arxiv-2504.12781».card_hexagonalVertIter_real`
- `Papers.«arxiv-2504.12781».prod_degree_hexGraph`
- `Papers.«arxiv-2504.12781».prod_degree_iterHexGraph_succ`
- `Papers.«arxiv-2504.12781».prod_degree_iterHexagonalGraph_succ`
- `Papers.«arxiv-2504.12781».card_sub_one_le_mul_card_edgeFinset_iterHexGraph`
- `Papers.«arxiv-2504.12781».card_le_mul_card_edgeFinset_iterHexGraph_of_not_isBipartite`

## Source correspondence

Corresponds to the order/size equations in Section 2 (`main.tex:241-246`), the degree-product
ratios in Section 3 (`main.tex:1009, 1275`), and the nonnegativity of fixed-eigenvalue
multiplicities in Theorems `theo1` and `theo2` (`arXiv:2504.12781`).
-/

@[expose] public section

namespace Papers.arxiv_2504_12781

open scoped BigOperators

/-! ### 1. Closed-Form Order and Size Formulas -/

section OrderAndSize

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Exact edge count of `H^k_n(G)`: `E^k_n = (5 * k + 1) ^ n * E_0`. -/
theorem card_edgeFinset_iterHexGraph (k n : ℕ) :
    (iterHexGraph G k n).edgeFinset.card = (5 * k + 1) ^ n * G.edgeFinset.card := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul, card_edgeFinset_iterHexGraph_zero]
  | succ n ih =>
    rw [card_edgeFinset_iterHexGraph_succ, ih, pow_succ', mul_assoc]

/-- Exact edge count of `H_n(G)`: `E_n = 6 ^ n * E_0`. -/
theorem card_edgeFinset_iterHexagonalGraph (n : ℕ) :
    (iterHexagonalGraph G n).edgeFinset.card = 6 ^ n * G.edgeFinset.card :=
  card_edgeFinset_iterHexGraph G 1 n

/-- Divisibility `5 ∣ (5 * k + 1) ^ n - 1` for every `k n : ℕ`. -/
theorem five_dvd_five_mul_add_one_pow_sub_one (k n : ℕ) :
    5 ∣ (5 * k + 1) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 1 ≤ (5 * k + 1) ^ n := Nat.one_le_pow n (5 * k + 1) (by omega)
    have hpos' : 1 ≤ (5 * k + 1) ^ (n + 1) := Nat.one_le_pow (n + 1) (5 * k + 1) (by omega)
    obtain ⟨q, hq⟩ := ih
    have hpow : (5 * k + 1) ^ n = 5 * q + 1 := by omega
    refine ⟨k * (5 * q + 1) + q, ?_⟩
    have hmul : (5 * k + 1) ^ (n + 1) = 5 * (k * (5 * q + 1) + q) + 1 := by
      rw [pow_succ', hpow]
      ring
    omega

/-- Natural-number closed form for the vertex count `N^k_n` of `H^k_n(G)`:
`5 * N^k_n = 5 * N_0 + 4 * ((5 * k + 1) ^ n - 1) * E_0`. -/
theorem five_mul_card_hexVertIter (k n : ℕ) :
    5 * Fintype.card (HexVertIter G k n) =
      5 * Fintype.card V + 4 * ((5 * k + 1) ^ n - 1) * G.edgeFinset.card := by
  induction n with
  | zero =>
    rw [card_hexVertIter_zero, pow_zero, Nat.sub_self, mul_zero, zero_mul, add_zero]
  | succ n ih =>
    have hpos : 1 ≤ (5 * k + 1) ^ n := Nat.one_le_pow n (5 * k + 1) (by omega)
    have hpos' : 1 ≤ (5 * k + 1) ^ (n + 1) := Nat.one_le_pow (n + 1) (5 * k + 1) (by omega)
    rw [card_hexVertIter_succ, mul_add, ih, card_edgeFinset_iterHexGraph]
    zify [hpos, hpos']
    rw [pow_succ']
    ring

/-- Real closed form for the vertex count `N^k_n` of `H^k_n(G)`:
`N^k_n = N_0 + (4 / 5) * ((5 * k + 1) ^ n - 1) * E_0`. -/
theorem card_hexVertIter_real (k n : ℕ) :
    (Fintype.card (HexVertIter G k n) : ℝ) =
      (Fintype.card V : ℝ) +
        (4 / 5 : ℝ) * (((5 * (k : ℝ) + 1) ^ n) - 1) * (G.edgeFinset.card : ℝ) := by
  have hnat : (5 : ℝ) * (Fintype.card (HexVertIter G k n) : ℝ) =
      5 * (Fintype.card V : ℝ) +
        4 * (((5 * (k : ℝ) + 1) ^ n) - 1) * (G.edgeFinset.card : ℝ) := by
    have hpos : 1 ≤ (5 * k + 1) ^ n := Nat.one_le_pow n (5 * k + 1) (by omega)
    have hcast := congrArg (Nat.cast (R := ℝ)) (five_mul_card_hexVertIter G k n)
    push_cast [Nat.cast_sub hpos] at hcast
    exact hcast
  linarith

/-- Real closed form for the vertex count `N_n` of `H_n(G)`:
`N_n = N_0 + (4 / 5) * (6 ^ n - 1) * E_0`. -/
theorem card_hexagonalVertIter_real (n : ℕ) :
    (Fintype.card (HexVertIter G 1 n) : ℝ) =
      (Fintype.card V : ℝ) + (4 / 5 : ℝ) * ((6 : ℝ) ^ n - 1) * (G.edgeFinset.card : ℝ) := by
  rw [card_hexVertIter_real]
  norm_num

end OrderAndSize

/-! ### 2. Degree Products for $H^k(G)$ and $H^k_n(G)$ -/

section DegreeProducts

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Exact vertex-degree product of `H^k(G)` over `ℕ`:
`∏ x, (hexGraph G k).degree x = (k + 1) ^ |V| * 2 ^ (4 * k * |E(G)|) * ∏ v, G.degree v`. -/
theorem prod_degree_hexGraph_nat (k : ℕ) :
    ∏ x : HexVert G k, (hexGraph G k).degree x =
      (k + 1) ^ Fintype.card V * 2 ^ (4 * k * G.edgeFinset.card) * ∏ v : V, G.degree v := by
  classical
  have hcongr : (∏ x : HexVert G k, (hexGraph G k).degree x) =
      (∏ v : V, (hexGraph G k).degree (.inl v)) *
        ∏ p : G.edgeSet × Fin k × Fin 4, (hexGraph G k).degree (.inr p) :=
    Fintype.prod_sum_type _
  have hinl : (∏ v : V, (hexGraph G k).degree (.inl v)) =
      (k + 1) ^ Fintype.card V * ∏ v : V, G.degree v := by
    simp_rw [degree_hexGraph_inl, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hinr : (∏ p : G.edgeSet × Fin k × Fin 4, (hexGraph G k).degree (.inr p)) =
      2 ^ (4 * k * G.edgeFinset.card) := by
    simp_rw [degree_hexGraph_inr, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, G.card_edgeSet]
    congr 1
    ring
  rw [hcongr, hinl, hinr]
  ring

/-- Exact real vertex-degree product of `H^k(G)`:
`∏ x, (hexGraph G k).degree x = (k + 1) ^ |V| * 2 ^ (4 * k * |E(G)|) * ∏ v, G.degree v`. -/
theorem prod_degree_hexGraph (k : ℕ) :
    ∏ x : HexVert G k, ((hexGraph G k).degree x : ℝ) =
      ((k : ℝ) + 1) ^ Fintype.card V * (2 : ℝ) ^ (4 * k * G.edgeFinset.card) *
        ∏ v : V, (G.degree v : ℝ) := by
  have h := congrArg (Nat.cast (R := ℝ)) (prod_degree_hexGraph_nat G k)
  push_cast at h
  exact h

/-- Stepwise real vertex-degree product of `H^k_{n+1}(G)`:
`∏ x, d_{n+1}(x) = (k + 1) ^ N^k_n * 2 ^ (4 * k * E^k_n) * ∏ v, d_n(v)`. -/
theorem prod_degree_iterHexGraph_succ (k n : ℕ) :
    ∏ x : HexVertIter G k (n + 1), ((iterHexGraph G k (n + 1)).degree x : ℝ) =
      ((k : ℝ) + 1) ^ Fintype.card (HexVertIter G k n) *
        (2 : ℝ) ^ (4 * k * (iterHexGraph G k n).edgeFinset.card) *
        ∏ v : HexVertIter G k n, ((iterHexGraph G k n).degree v : ℝ) := by
  exact prod_degree_hexGraph (iterHexGraph G k n) k

/-- Stepwise real vertex-degree product for `k = 1` (`H_{n+1}(G)`):
`∏ x, d_{n+1}(x) = 2 ^ N_{n+1} * ∏ v, d_n(v)`. -/
theorem prod_degree_iterHexagonalGraph_succ (n : ℕ) :
    ∏ x : HexVertIter G 1 (n + 1), ((iterHexagonalGraph G (n + 1)).degree x : ℝ) =
      (2 : ℝ) ^ Fintype.card (HexVertIter G 1 (n + 1)) *
        ∏ v : HexVertIter G 1 n, ((iterHexagonalGraph G n).degree v : ℝ) := by
  rw [prod_degree_iterHexGraph_succ G 1 n, card_hexVertIter_succ G 1 n, pow_add]
  norm_num

end DegreeProducts

/-! ### 3. Edge-Order Bounds and Positivity Helpers -/

section IncidenceRankBounds

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- On any connected graph `G` with `1 ≤ k`, `|V(H^k_n(G))| - 1 ≤ k * |E(H^k_n(G))|`. -/
theorem card_sub_one_le_mul_card_edgeFinset_iterHexGraph (hconn : G.Connected) {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) :
    Fintype.card (HexVertIter G k n) - 1 ≤ k * (iterHexGraph G k n).edgeFinset.card := by
  have hconn_n : (iterHexGraph G k n).Connected :=
    (iterHexGraph_connected_iff G k n).mpr hconn
  have hle : Fintype.card (HexVertIter G k n) - 1 ≤ (iterHexGraph G k n).edgeFinset.card :=
    hconn_n.card_sub_one_le_card_edgeFinset
  exact hle.trans (Nat.le_mul_of_pos_left _ hk)

/-- On any connected non-bipartite graph `G` with `1 ≤ k`,
`|V(H^k_n(G))| ≤ k * |E(H^k_n(G))|`. -/
theorem card_le_mul_card_edgeFinset_iterHexGraph_of_not_isBipartite (hconn : G.Connected)
    (hnb : ¬ G.IsBipartite) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Fintype.card (HexVertIter G k n) ≤ k * (iterHexGraph G k n).edgeFinset.card := by
  have hconn_n : (iterHexGraph G k n).Connected :=
    (iterHexGraph_connected_iff G k n).mpr hconn
  have hnb_n : ¬ (iterHexGraph G k n).IsBipartite := by
    rwa [iterHexGraph_isBipartite_iff]
  have hle : Fintype.card (HexVertIter G k n) ≤ (iterHexGraph G k n).edgeFinset.card :=
    hconn_n.card_le_card_edgeFinset_of_not_isBipartite hnb_n
  exact hle.trans (Nat.le_mul_of_pos_left _ hk)

/-- On any connected graph `G` with at least two vertices, `2 ≤ Fintype.card (HexVertIter G k n)`
and `0 < (iterHexGraph G k n).edgeFinset.card`. -/
theorem two_le_card_hexVertIter_and_edge_pos (hconn : G.Connected) [Nontrivial V] (k n : ℕ) :
    2 ≤ Fintype.card (HexVertIter G k n) ∧ 0 < (iterHexGraph G k n).edgeFinset.card := by
  have _ : Nontrivial (HexVertIter G k n) := (nontrivial_hexVertIter_iff G k n).mpr ‹_›
  have hconn_n : (iterHexGraph G k n).Connected :=
    (iterHexGraph_connected_iff G k n).mpr hconn
  have hcard : 2 ≤ Fintype.card (HexVertIter G k n) := Fintype.one_lt_card
  have hedge : 1 ≤ (iterHexGraph G k n).edgeFinset.card := by
    have hle := hconn_n.card_sub_one_le_card_edgeFinset
    omega
  exact ⟨hcard, hedge⟩

end IncidenceRankBounds

end Papers.arxiv_2504_12781
