module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Chandrakar, "On Shellability of
   3-Cut Complexes of Hexagonal Grid Graphs", arXiv:2512.21755 (v2),
   https://arxiv.org/abs/2512.21755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hexagonal Grid Graphs $H_{1 \times m \times n}$: Vertices, Bipartition, and Edge Families

This module formalizes the vertex carrier, canonical bipartition $V_1 \sqcup V_2$, four disjoint
edge families $\mathcal{E}_1, \mathcal{E}_2, \mathcal{E}_3, \mathcal{E}_4$, and edge-count
formulas for the one-row hexagonal grid graph $H_{1 \times m \times n}$ from Himanshu Chandrakar,
"On Shellability of 3-Cut Complexes of Hexagonal Grid Graphs" (`arXiv:2512.21755v2`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_21755.hexVertexCount`, `Papers.arxiv_2512_21755.hexHalfCount`,
  `Papers.arxiv_2512_21755.HexVertex`: vertex count $2m + 2n + 2mn$, half-count $m + n + mn$,
  and canonical linearly ordered vertex carrier `↑(Finset.Icc 1 (hexVertexCount m n))`.
* `Papers.arxiv_2512_21755.hexV1`, `Papers.arxiv_2512_21755.hexV2`: canonical bipartition
  $V(H_{1 \times m \times n}) = V_1 \sqcup V_2$ into $[1, m + n + mn]$ and
  $[m + n + mn + 1, 2m + 2n + 2mn]$.
* `Papers.arxiv_2512_21755.hexE1Indices`, `Papers.arxiv_2512_21755.hexE2Indices`,
  `Papers.arxiv_2512_21755.hexE3Indices`, `Papers.arxiv_2512_21755.hexE4Indices`,
  `Papers.arxiv_2512_21755.hexGridGraph`, `Papers.arxiv_2512_21755.hexEdges1`–`hexEdges4`:
  the four disjoint edge families $\mathcal{E}_1, \mathcal{E}_2, \mathcal{E}_3, \mathcal{E}_4$
  and the simple graph $H_{1 \times m \times n}$, together with the $H_{1 \times 4 \times 6}$
  benchmark ($68$ vertices, $91$ edges).

## Source correspondence

* Section 2.2, Definition 2.1 & Figure 1: `HexVertex`,
  `hexGridGraph`, `hexEdges1`–`hexEdges4`, `card_edgeFinset_hexGridGraph`,
  `card_hexVertex_4_6`, `card_edgeFinset_hexGridGraph_4_6`.

## Formalization Notes

* In Definition 2.1 (`arXiv:2512.21755v2`, Section 2.2), $\mathcal{E}_3$ is printed with a stray
  comma as $[m, n + nm, m + n + nm - 1]$ for $[1, m + n + nm - 1]$, and $\mathcal{E}_4$ is
  printed as the un-punctured interval $[m + 1, n + nm - 2]$ instead of the punctured index set
  excluding the column-bottom vertices $k(m + 1) - 1$ for $2 \le k \le n - 1$ (equivalently
  $\bigsqcup_{k_1 = 1}^{n - 1} [k_1(m + 1), k_1(m + 1) + m - 1]$, as drawn in Figure 1 and stated
  explicitly in Section 4, Proof of Lemma 4.4, Case 1(ii)). The explicit counterexample for the
  un-punctured interval at $m = 1, n = 3$ is formalized in `Papers.arxiv_2512_21755.HexagonalP3`.
-/

@[expose] public section

namespace Papers.arxiv_2512_21755

/-! ### Section 1: Vertex Counts, Vertex Carrier, and Bipartition -/

/-- Total number of vertices $2m + 2n + 2mn$ of the hexagonal grid graph $H_{1 \times m \times n}$.
-/
def hexVertexCount (m n : ℕ) : ℕ :=
  2 * m + 2 * n + 2 * m * n

/-- Explicit formula for `hexVertexCount`. -/
theorem hexVertexCount_def (m n : ℕ) :
    hexVertexCount m n = 2 * m + 2 * n + 2 * m * n :=
  rfl

/-- Half the number of vertices $m + n + mn$ of $H_{1 \times m \times n}$, i.e., the cardinality
of each part $V_1, V_2$ of its canonical bipartition. -/
def hexHalfCount (m n : ℕ) : ℕ :=
  m + n + m * n

/-- Explicit formula for `hexHalfCount`. -/
theorem hexHalfCount_def (m n : ℕ) :
    hexHalfCount m n = m + n + m * n :=
  rfl

/-- `hexVertexCount m n` is twice `hexHalfCount m n`. -/
theorem hexVertexCount_eq_two_mul_hexHalfCount (m n : ℕ) :
    hexVertexCount m n = 2 * hexHalfCount m n := by
  rw [hexVertexCount_def, hexHalfCount_def]; ring

/-- The vertex count of $H_{1 \times m \times n}$ is always even. -/
theorem hexVertexCount_even (m n : ℕ) : Even (hexVertexCount m n) :=
  ⟨hexHalfCount m n, by rw [hexVertexCount_eq_two_mul_hexHalfCount, two_mul]⟩

/-- For $m, n \ge 1$, each half of the bipartition has at least $3$ vertices. -/
theorem three_le_hexHalfCount {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    3 ≤ hexHalfCount m n := by
  rw [hexHalfCount_def]
  have := Nat.mul_pos hm hn
  omega

/-- For $m, n \ge 1$, $H_{1 \times m \times n}$ has at least $6$ vertices. -/
theorem six_le_hexVertexCount {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    6 ≤ hexVertexCount m n := by
  have := three_le_hexHalfCount hm hn
  rw [hexVertexCount_eq_two_mul_hexHalfCount]
  omega

/-- Vertex carrier $[1, 2m + 2n + 2mn]$ of the hexagonal grid graph $H_{1 \times m \times n}$,
inheriting `Fintype`, `DecidableEq`, and `LinearOrder` from `ℕ`. -/
abbrev HexVertex (m n : ℕ) : Type :=
  ↑(Finset.Icc 1 (hexVertexCount m n))

/-- Constructor building a vertex of $H_{1 \times m \times n}$ from a natural label in
$[1, 2m + 2n + 2mn]$. -/
def mkHexVertex {m n : ℕ} (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ hexVertexCount m n) : HexVertex m n :=
  ⟨i, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩

/-- Underlying natural-number label of `mkHexVertex`. -/
@[simp, grind =]
theorem val_mkHexVertex {m n : ℕ} (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ hexVertexCount m n) :
    (mkHexVertex i h1 h2).1 = i :=
  rfl

/-- Every vertex label in `HexVertex m n` is at least $1$. -/
theorem one_le_val {m n : ℕ} (v : HexVertex m n) : 1 ≤ v.1 :=
  (Finset.mem_Icc.mp v.2).1

/-- Every vertex label in `HexVertex m n` is at most `hexVertexCount m n`. -/
theorem val_le_hexVertexCount {m n : ℕ} (v : HexVertex m n) : v.1 ≤ hexVertexCount m n :=
  (Finset.mem_Icc.mp v.2).2

/-- Every vertex label in `HexVertex m n` is strictly positive. -/
theorem val_pos {m n : ℕ} (v : HexVertex m n) : 0 < v.1 :=
  one_le_val v

/-- Strict inequality on `HexVertex m n` reduces to strict inequality on natural labels. -/
theorem hexVertex_lt_iff {m n : ℕ} {u v : HexVertex m n} : u < v ↔ u.1 < v.1 :=
  Iff.rfl

/-- Non-strict inequality on `HexVertex m n` reduces to non-strict inequality on natural labels. -/
theorem hexVertex_le_iff {m n : ℕ} {u v : HexVertex m n} : u ≤ v ↔ u.1 ≤ v.1 :=
  Iff.rfl

/-- Cardinality of `HexVertex m n` equals `hexVertexCount m n`. -/
theorem card_hexVertex (m n : ℕ) : Fintype.card (HexVertex m n) = hexVertexCount m n := by
  rw [Fintype.card_coe, Nat.card_Icc]; omega

/-- `HexVertex m n` is nonempty whenever $1 \le m$ or $1 \le n$. -/
theorem nonempty_hexVertex {m n : ℕ} (h : 1 ≤ m ∨ 1 ≤ n) : Nonempty (HexVertex m n) :=
  ⟨mkHexVertex 1 le_rfl (by rw [hexVertexCount_def]; rcases h with hm | hn <;> omega)⟩

/-- `HexVertex m n` is nonempty whenever $1 \le m$. -/
theorem nonempty_hexVertex_of_left {m n : ℕ} (hm : 1 ≤ m) : Nonempty (HexVertex m n) :=
  nonempty_hexVertex (Or.inl hm)

/-- `HexVertex m n` is nonempty whenever $1 \le n$. -/
theorem nonempty_hexVertex_of_right {m n : ℕ} (hn : 1 ≤ n) : Nonempty (HexVertex m n) :=
  nonempty_hexVertex (Or.inr hn)

/-- Lower part $V_1 = [1, m + n + mn]$ of the vertex bipartition of $H_{1 \times m \times n}$. -/
def hexV1 (m n : ℕ) : Finset (HexVertex m n) :=
  Finset.univ.filter (fun v ↦ v.1 ≤ hexHalfCount m n)

/-- Upper part $V_2 = [m + n + mn + 1, 2m + 2n + 2mn]$ of the vertex bipartition of
$H_{1 \times m \times n}$. -/
def hexV2 (m n : ℕ) : Finset (HexVertex m n) :=
  Finset.univ.filter (fun v ↦ hexHalfCount m n + 1 ≤ v.1)

/-- Explicit definition of `hexV1`. -/
theorem hexV1_def (m n : ℕ) :
    hexV1 m n = Finset.univ.filter (fun v ↦ v.1 ≤ hexHalfCount m n) :=
  rfl

/-- Explicit definition of `hexV2`. -/
theorem hexV2_def (m n : ℕ) :
    hexV2 m n = Finset.univ.filter (fun v ↦ hexHalfCount m n + 1 ≤ v.1) :=
  rfl

/-- Membership characterization for `hexV1`. -/
@[simp, grind =]
theorem mem_hexV1_iff {m n : ℕ} {v : HexVertex m n} :
    v ∈ hexV1 m n ↔ v.1 ≤ hexHalfCount m n := by
  simp [hexV1]

/-- Membership characterization for `hexV2`. -/
@[simp, grind =]
theorem mem_hexV2_iff {m n : ℕ} {v : HexVertex m n} :
    v ∈ hexV2 m n ↔ hexHalfCount m n + 1 ≤ v.1 := by
  simp [hexV2]

/-- Every vertex belongs to `hexV1` or `hexV2`. -/
theorem mem_hexV1_or_mem_hexV2 {m n : ℕ} (v : HexVertex m n) :
    v ∈ hexV1 m n ∨ v ∈ hexV2 m n := by
  simp only [mem_hexV1_iff, mem_hexV2_iff]; omega

/-- A vertex is outside `hexV1` iff it lies in `hexV2`. -/
theorem not_mem_hexV1_iff_mem_hexV2 {m n : ℕ} {v : HexVertex m n} :
    v ∉ hexV1 m n ↔ v ∈ hexV2 m n := by
  simp only [mem_hexV1_iff, mem_hexV2_iff]; omega

/-- A vertex is outside `hexV2` iff it lies in `hexV1`. -/
theorem not_mem_hexV2_iff_mem_hexV1 {m n : ℕ} {v : HexVertex m n} :
    v ∉ hexV2 m n ↔ v ∈ hexV1 m n := by
  simp only [mem_hexV1_iff, mem_hexV2_iff]; omega

/-- The parts `hexV1 m n` and `hexV2 m n` are disjoint. -/
theorem disjoint_hexV1_hexV2 (m n : ℕ) : Disjoint (hexV1 m n) (hexV2 m n) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_hexV1_iff] at hv1; rw [mem_hexV2_iff] at hv2; omega

/-- The parts `hexV1 m n` and `hexV2 m n` cover all vertices of $H_{1 \times m \times n}$. -/
@[simp]
theorem hexV1_union_hexV2 (m n : ℕ) : hexV1 m n ∪ hexV2 m n = Finset.univ := by
  ext v
  simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_hexV1_iff, mem_hexV2_iff]
  omega

/-- Every vertex in `hexV1` is strictly smaller in the vertex order than every vertex in `hexV2`.
-/
theorem lt_of_mem_hexV1_of_mem_hexV2 {m n : ℕ} {v₁ v₂ : HexVertex m n}
    (h₁ : v₁ ∈ hexV1 m n) (h₂ : v₂ ∈ hexV2 m n) : v₁ < v₂ := by
  rw [mem_hexV1_iff] at h₁; rw [mem_hexV2_iff] at h₂; rw [hexVertex_lt_iff]; omega

/-- Cardinality of `hexV1 m n` equals `hexHalfCount m n`. -/
@[simp, grind =]
theorem card_hexV1 (m n : ℕ) : (hexV1 m n).card = hexHalfCount m n := by
  have himg : (hexV1 m n).image Subtype.val = Finset.Icc 1 (hexHalfCount m n) := by
    ext i
    simp only [Finset.mem_image, mem_hexV1_iff, Finset.mem_Icc]
    exact ⟨fun ⟨v, hv, hval⟩ ↦ hval ▸ ⟨one_le_val v, hv⟩, fun ⟨h1, h2⟩ ↦
      ⟨mkHexVertex i h1 (by rw [hexVertexCount_eq_two_mul_hexHalfCount]; omega), h2, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, Nat.card_Icc]; omega

/-- Cardinality of `hexV2 m n` equals `hexHalfCount m n`. -/
@[simp, grind =]
theorem card_hexV2 (m n : ℕ) : (hexV2 m n).card = hexHalfCount m n := by
  have hu : (hexV1 m n ∪ hexV2 m n).card = Fintype.card (HexVertex m n) := by
    rw [hexV1_union_hexV2, Finset.card_univ]
  rw [Finset.card_union_of_disjoint (disjoint_hexV1_hexV2 m n), card_hexV1, card_hexVertex,
    hexVertexCount_eq_two_mul_hexHalfCount] at hu
  omega

/-! ### Section 2: Edge Index Families, Edge Finsets, and `hexGridGraph` -/

/-- Index set $[1, m] \cup [1 + n + nm, m + n + nm]$ for the first edge family $\mathcal{E}_1$. -/
def hexE1Indices (m n : ℕ) : Finset ℕ :=
  Finset.Icc 1 m ∪ Finset.Icc (1 + n + n * m) (m + n + n * m)

/-- Index set $[m + 1, m + n + nm]$ for the second edge family $\mathcal{E}_2$. -/
def hexE2Indices (m n : ℕ) : Finset ℕ :=
  Finset.Icc (m + 1) (m + n + n * m)

/-- Index set $[1, m + n + nm - 1]$ for the third edge family $\mathcal{E}_3$. -/
def hexE3Indices (m n : ℕ) : Finset ℕ :=
  Finset.Icc 1 (m + n + n * m - 1)

/-- Repaired punctured index set for the fourth edge family $\mathcal{E}_4$: elements of
$[m + 1, n + nm - 2]$ avoiding the column-bottom vertices $k(m + 1) - 1$ for $2 \le k \le n - 1$.
-/
def hexE4Indices (m n : ℕ) : Finset ℕ :=
  Finset.Icc (m + 1) (n + n * m - 2) \
    (Finset.Icc 2 (n - 1)).image (fun k ↦ k * (m + 1) - 1)

/-- Explicit definition of `hexE1Indices`. -/
theorem hexE1Indices_def (m n : ℕ) :
    hexE1Indices m n = Finset.Icc 1 m ∪ Finset.Icc (1 + n + n * m) (m + n + n * m) :=
  rfl

/-- Explicit definition of `hexE2Indices`. -/
theorem hexE2Indices_def (m n : ℕ) :
    hexE2Indices m n = Finset.Icc (m + 1) (m + n + n * m) :=
  rfl

/-- Explicit definition of `hexE3Indices`. -/
theorem hexE3Indices_def (m n : ℕ) :
    hexE3Indices m n = Finset.Icc 1 (m + n + n * m - 1) :=
  rfl

/-- Explicit definition of `hexE4Indices`. -/
theorem hexE4Indices_def (m n : ℕ) :
    hexE4Indices m n = Finset.Icc (m + 1) (n + n * m - 2) \
      (Finset.Icc 2 (n - 1)).image (fun k ↦ k * (m + 1) - 1) :=
  rfl

/-- Membership characterization for `hexE1Indices`. -/
@[simp, grind =]
theorem mem_hexE1Indices_iff {m n i : ℕ} :
    i ∈ hexE1Indices m n ↔ (1 ≤ i ∧ i ≤ m) ∨ (1 + n + n * m ≤ i ∧ i ≤ m + n + n * m) := by
  simp [hexE1Indices]

/-- Membership characterization for `hexE2Indices`. -/
@[simp, grind =]
theorem mem_hexE2Indices_iff {m n i : ℕ} :
    i ∈ hexE2Indices m n ↔ m + 1 ≤ i ∧ i ≤ m + n + n * m := by
  simp [hexE2Indices]

/-- Membership characterization for `hexE3Indices`. -/
@[simp, grind =]
theorem mem_hexE3Indices_iff {m n i : ℕ} :
    i ∈ hexE3Indices m n ↔ 1 ≤ i ∧ i ≤ m + n + n * m - 1 := by
  simp [hexE3Indices]

/-- Membership characterization for `hexE4Indices`. -/
@[simp, grind =]
theorem mem_hexE4Indices_iff {m n i : ℕ} :
    i ∈ hexE4Indices m n ↔
      (m + 1 ≤ i ∧ i ≤ n + n * m - 2) ∧
        ∀ k, 2 ≤ k → k ≤ n - 1 → i ≠ k * (m + 1) - 1 := by
  simp only [hexE4Indices, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_image, not_exists, not_and]
  exact ⟨fun ⟨hb, hp⟩ ↦ ⟨hb, fun k h2 hn h ↦ hp k ⟨h2, hn⟩ h.symm⟩,
    fun ⟨hb, hp⟩ ↦ ⟨hb, fun k hk h ↦ hp k hk.1 hk.2 h.symm⟩⟩

private def hexE4Block (m k₁ : ℕ) : Finset ℕ :=
  Finset.Icc (k₁ * (m + 1)) (k₁ * (m + 1) + m - 1)

private lemma hexE4Indices_eq_biUnion (m n : ℕ) :
    hexE4Indices m n = (Finset.Icc 1 (n - 1)).biUnion (hexE4Block m) := by
  ext i
  simp only [mem_hexE4Indices_iff, Finset.mem_biUnion, Finset.mem_Icc, hexE4Block]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hpunc⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact False.elim (hpunc (i + 1) (by omega) (by omega) (by omega))
    have hn2 : 2 ≤ n := by
      by_contra hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : n ≤ 1) with rfl | rfl <;> omega
    let k₁ := i / (m + 1)
    let r := i % (m + 1)
    have hdiv : (m + 1) * k₁ + r = i := Nat.div_add_mod i (m + 1)
    have hrlt : r < m + 1 := Nat.mod_lt i (by omega)
    have hk1_lo : 1 ≤ k₁ := by
      by_contra hk0
      have h0 : k₁ = 0 := Nat.eq_zero_of_not_pos hk0
      have hdiv0 : i = r := by
        calc i = (m + 1) * k₁ + r := hdiv.symm
          _ = (m + 1) * 0 + r := by rw [h0]
          _ = r := by simp
      omega
    have hk1_hi : k₁ ≤ n - 1 := by
      by_contra hkbig
      have hmul : (m + 1) * n ≤ (m + 1) * k₁ := Nat.mul_le_mul_left (m + 1) (by omega)
      have hnm : (m + 1) * n = n + n * m := by ring
      omega
    have hr_ne_m : r ≠ m := by
      intro hrm
      have hi_eq : i = (k₁ + 1) * (m + 1) - 1 := by
        have h1 : (k₁ + 1) * (m + 1) = (m + 1) * k₁ + r + 1 := by rw [hrm]; ring
        omega
      by_cases hk_last : k₁ = n - 1
      · have h2 : (n - 1 + 1) * (m + 1) = n + n * m := by
          rw [show n - 1 + 1 = n by omega]; ring
        rw [hk_last, h2] at hi_eq; omega
      · exact hpunc (k₁ + 1) (by omega) (by omega) hi_eq
    have hcomm : k₁ * (m + 1) = (m + 1) * k₁ := Nat.mul_comm _ _
    have hlo_b : k₁ * (m + 1) ≤ i := by omega
    have hhi_b : i ≤ k₁ * (m + 1) + m - 1 := by
      have : r ≤ m - 1 := by omega
      omega
    exact ⟨k₁, ⟨hk1_lo, hk1_hi⟩, hlo_b, hhi_b⟩
  · rintro ⟨k₁, ⟨hk1_lo, hk1_hi⟩, hblo, hbhi⟩
    have hm : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      simp only [Nat.zero_add, mul_one, Nat.add_zero] at hblo hbhi
      omega
    have hn2 : 2 ≤ n := by omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := Nat.mul_le_mul_right (m + 1) hk1_lo; omega
    · have hkn := Nat.mul_le_mul_right (m + 1) hk1_hi
      have h3 : (n - 1) * (m + 1) + m = n + n * m - 1 := by
        have h3a : (n - 1) * (m + 1) + (m + 1) = n * (m + 1) := by
          rw [← Nat.succ_mul, show Nat.succ (n - 1) = n by omega]
        have h3b : n * (m + 1) = n + n * m := by ring
        omega
      omega
    · intro k hk2 _ hcontra
      by_cases hle : k ≤ k₁
      · have := Nat.mul_le_mul_right (m + 1) hle
        have : 2 * 1 ≤ k * (m + 1) := Nat.mul_le_mul hk2 (by omega)
        omega
      · have := Nat.mul_le_mul_right (m + 1) (by omega : k₁ + 1 ≤ k)
        have : (k₁ + 1) * (m + 1) = k₁ * (m + 1) + m + 1 := by ring
        omega

/-- Equivalence between the punctured-interval definition of `hexE4Indices` and the union of
contiguous column blocks $\bigsqcup_{k_1 = 1}^{n - 1} [k_1(m + 1), k_1(m + 1) + m - 1]$. -/
theorem mem_hexE4Indices_iff_exists_block {m n i : ℕ} :
    i ∈ hexE4Indices m n ↔
      ∃ k₁ ∈ Finset.Icc 1 (n - 1), k₁ * (m + 1) ≤ i ∧ i ≤ k₁ * (m + 1) + m - 1 := by
  rw [hexE4Indices_eq_biUnion]; simp [hexE4Block]

/-- Cardinality of `hexE1Indices m n` for $1 \le n$. -/
theorem card_hexE1Indices {m n : ℕ} (hn : 1 ≤ n) :
    (hexE1Indices m n).card = 2 * m := by
  rw [hexE1Indices_def, Finset.card_union_of_disjoint]
  · simp only [Nat.card_Icc]; omega
  · rw [Finset.disjoint_left]; intro i hi1 hi2; rw [Finset.mem_Icc] at hi1 hi2
    have := Nat.le_mul_of_pos_left m hn; omega

/-- Cardinality of `hexE2Indices m n`. -/
@[simp, grind =]
theorem card_hexE2Indices (m n : ℕ) : (hexE2Indices m n).card = n + n * m := by
  rw [hexE2Indices_def, Nat.card_Icc]; omega

/-- Cardinality of `hexE3Indices m n`. -/
@[simp, grind =]
theorem card_hexE3Indices (m n : ℕ) : (hexE3Indices m n).card = m + n + n * m - 1 := by
  rw [hexE3Indices_def, Nat.card_Icc]; omega

/-- Cardinality of `hexE4Indices m n`. -/
@[simp, grind =]
theorem card_hexE4Indices (m n : ℕ) : (hexE4Indices m n).card = m * (n - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hexE4Indices_eq_biUnion]
    have hemp : (Finset.Icc 1 (n - 1)).biUnion (hexE4Block 0) = ∅ := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_Icc, hexE4Block, Finset.notMem_empty,
        iff_false]; rintro ⟨_, _, hlo, hhi⟩; omega
    simp [hemp]
  · rw [hexE4Indices_eq_biUnion, Finset.card_biUnion]
    · have hblock : ∀ k₁ ∈ Finset.Icc 1 (n - 1), (hexE4Block m k₁).card = m := fun k₁ _ ↦ by
        rw [hexE4Block, Nat.card_Icc]; omega
      rw [Finset.sum_congr rfl hblock, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
        show n - 1 + 1 - 1 = n - 1 by omega, Nat.mul_comm]
    · intro k₁ _ k₂ _ hne
      change Disjoint (hexE4Block m k₁) (hexE4Block m k₂)
      rw [Finset.disjoint_left]; intro i hi1 hi2
      rw [hexE4Block, Finset.mem_Icc] at hi1 hi2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : k₁.succ * (m + 1) ≤ k₂ * (m + 1) := Nat.mul_le_mul_right (m + 1) hlt
        have hexp : k₁.succ * (m + 1) = k₁ * (m + 1) + m + 1 := by rw [Nat.succ_eq_add_one]; ring
        omega
      · have hle : k₂.succ * (m + 1) ≤ k₁ * (m + 1) := Nat.mul_le_mul_right (m + 1) hgt
        have hexp : k₂.succ * (m + 1) = k₂ * (m + 1) + m + 1 := by rw [Nat.succ_eq_add_one]; ring
        omega

/-- Directed adjacency relation on natural labels corresponding to $\mathcal{E}_1$. -/
def hexDirAdj1 (m n i j : ℕ) : Prop :=
  i ∈ hexE1Indices m n ∧ j = i + (m + n + m * n)

/-- Directed adjacency relation on natural labels corresponding to $\mathcal{E}_2$. -/
def hexDirAdj2 (m n i j : ℕ) : Prop :=
  i ∈ hexE2Indices m n ∧ j = i + (n + n * m)

/-- Directed adjacency relation on natural labels corresponding to $\mathcal{E}_3$. -/
def hexDirAdj3 (m n i j : ℕ) : Prop :=
  i ∈ hexE3Indices m n ∧ j = i + (m + n + m * n + 1)

/-- Directed adjacency relation on natural labels corresponding to $\mathcal{E}_4$. -/
def hexDirAdj4 (m n i j : ℕ) : Prop :=
  i ∈ hexE4Indices m n ∧ j = i + (m + n + m * n + 2)

/-- Combined directed edge relation from $V_1$ labels to $V_2$ labels in $H_{1 \times m \times n}$.
-/
def hexDirAdj (m n i j : ℕ) : Prop :=
  hexDirAdj1 m n i j ∨ hexDirAdj2 m n i j ∨ hexDirAdj3 m n i j ∨ hexDirAdj4 m n i j

/-- Explicit definition of `hexDirAdj1`. -/
theorem hexDirAdj1_def (m n i j : ℕ) :
    hexDirAdj1 m n i j ↔ i ∈ hexE1Indices m n ∧ j = i + (m + n + m * n) := Iff.rfl

/-- Explicit definition of `hexDirAdj2`. -/
theorem hexDirAdj2_def (m n i j : ℕ) :
    hexDirAdj2 m n i j ↔ i ∈ hexE2Indices m n ∧ j = i + (n + n * m) := Iff.rfl

/-- Explicit definition of `hexDirAdj3`. -/
theorem hexDirAdj3_def (m n i j : ℕ) :
    hexDirAdj3 m n i j ↔ i ∈ hexE3Indices m n ∧ j = i + (m + n + m * n + 1) := Iff.rfl

/-- Explicit definition of `hexDirAdj4`. -/
theorem hexDirAdj4_def (m n i j : ℕ) :
    hexDirAdj4 m n i j ↔ i ∈ hexE4Indices m n ∧ j = i + (m + n + m * n + 2) := Iff.rfl

/-- Explicit definition of `hexDirAdj`. -/
theorem hexDirAdj_def (m n i j : ℕ) :
    hexDirAdj m n i j ↔
      hexDirAdj1 m n i j ∨ hexDirAdj2 m n i j ∨ hexDirAdj3 m n i j ∨ hexDirAdj4 m n i j :=
  Iff.rfl

/-- Decidability of directed $\mathcal{E}_1$ adjacency `hexDirAdj1`. -/
instance instDecidableHexDirAdj1 (m n i j : ℕ) : Decidable (hexDirAdj1 m n i j) :=
  decidable_of_iff (i ∈ hexE1Indices m n ∧ j = i + (m + n + m * n)) Iff.rfl

/-- Decidability of directed $\mathcal{E}_2$ adjacency `hexDirAdj2`. -/
instance instDecidableHexDirAdj2 (m n i j : ℕ) : Decidable (hexDirAdj2 m n i j) :=
  decidable_of_iff (i ∈ hexE2Indices m n ∧ j = i + (n + n * m)) Iff.rfl

/-- Decidability of directed $\mathcal{E}_3$ adjacency `hexDirAdj3`. -/
instance instDecidableHexDirAdj3 (m n i j : ℕ) : Decidable (hexDirAdj3 m n i j) :=
  decidable_of_iff (i ∈ hexE3Indices m n ∧ j = i + (m + n + m * n + 1)) Iff.rfl

/-- Decidability of directed $\mathcal{E}_4$ adjacency `hexDirAdj4`. -/
instance instDecidableHexDirAdj4 (m n i j : ℕ) : Decidable (hexDirAdj4 m n i j) :=
  decidable_of_iff (i ∈ hexE4Indices m n ∧ j = i + (m + n + m * n + 2)) Iff.rfl

/-- Decidability of combined directed adjacency `hexDirAdj`. -/
instance instDecidableHexDirAdj (m n i j : ℕ) : Decidable (hexDirAdj m n i j) :=
  decidable_of_iff
    (hexDirAdj1 m n i j ∨ hexDirAdj2 m n i j ∨ hexDirAdj3 m n i j ∨ hexDirAdj4 m n i j) Iff.rfl

/-- Bounds on endpoints of any index in `hexE4Indices`. -/
theorem bounds_of_mem_hexE4Indices {m n i : ℕ} (hi : i ∈ hexE4Indices m n) :
    1 ≤ m ∧ 2 ≤ n ∧ m + 1 ≤ i ∧ i ≤ n + n * m - 2 := by
  rw [mem_hexE4Indices_iff_exists_block] at hi
  rcases hi with ⟨k₁, hk₁, hblo, hbhi⟩
  rw [Finset.mem_Icc] at hk₁
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    simp only [Nat.zero_add, mul_one, Nat.add_zero] at hblo hbhi
    omega
  have hn2 : 2 ≤ n := by omega
  have h1 := Nat.mul_le_mul_right (m + 1) hk₁.1
  have h2 := Nat.mul_le_mul_right (m + 1) hk₁.2
  have h3 : (n - 1) * (m + 1) + m = n + n * m - 1 := by
    have h3a : (n - 1) * (m + 1) + (m + 1) = n * (m + 1) := by
      rw [← Nat.succ_mul, show Nat.succ (n - 1) = n by omega]
    have h3b : n * (m + 1) = n + n * m := by ring
    omega
  exact ⟨hm, hn2, by omega, by omega⟩

/-- Bounds on endpoints of any directed edge in `hexDirAdj1`. -/
theorem bounds_of_hexDirAdj1 {m n i j : ℕ} (h : hexDirAdj1 m n i j) :
    1 ≤ i ∧ i ≤ hexHalfCount m n ∧ hexHalfCount m n + 1 ≤ j ∧ j ≤ hexVertexCount m n := by
  rcases h with ⟨hi, rfl⟩
  rw [mem_hexE1Indices_iff] at hi; rw [hexHalfCount_def, hexVertexCount_def]
  have hnm := Nat.mul_comm n m
  have h2mul : 2 * m * n = 2 * (m * n) := Nat.mul_assoc 2 m n
  rcases hi with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Bounds on endpoints of any directed edge in `hexDirAdj2`. -/
theorem bounds_of_hexDirAdj2 {m n i j : ℕ} (h : hexDirAdj2 m n i j) :
    1 ≤ i ∧ i ≤ hexHalfCount m n ∧ hexHalfCount m n + 1 ≤ j ∧ j ≤ hexVertexCount m n := by
  rcases h with ⟨hi, rfl⟩
  rw [mem_hexE2Indices_iff] at hi; rw [hexHalfCount_def, hexVertexCount_def]
  have hnm := Nat.mul_comm n m
  have h2mul : 2 * m * n = 2 * (m * n) := Nat.mul_assoc 2 m n
  have hm_pos : n * m = 0 ∨ m ≤ n * m := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl (by simp)
    · exact Or.inr (Nat.le_mul_of_pos_left m hn)
  rcases hm_pos with h0 | hle <;> omega

/-- Bounds on endpoints of any directed edge in `hexDirAdj3`. -/
theorem bounds_of_hexDirAdj3 {m n i j : ℕ} (h : hexDirAdj3 m n i j) :
    1 ≤ i ∧ i ≤ hexHalfCount m n ∧ hexHalfCount m n + 1 ≤ j ∧ j ≤ hexVertexCount m n := by
  rcases h with ⟨hi, rfl⟩
  rw [mem_hexE3Indices_iff] at hi; rw [hexHalfCount_def, hexVertexCount_def]
  have hnm := Nat.mul_comm n m
  have h2mul : 2 * m * n = 2 * (m * n) := Nat.mul_assoc 2 m n
  have hpos : 1 ≤ m + n + n * m := by omega
  omega

/-- Bounds on endpoints of any directed edge in `hexDirAdj4`. -/
theorem bounds_of_hexDirAdj4 {m n i j : ℕ} (h : hexDirAdj4 m n i j) :
    1 ≤ i ∧ i ≤ hexHalfCount m n ∧ hexHalfCount m n + 1 ≤ j ∧ j ≤ hexVertexCount m n := by
  rcases h with ⟨hi, rfl⟩
  have hb := bounds_of_mem_hexE4Indices hi
  rw [hexHalfCount_def, hexVertexCount_def]
  have hnm := Nat.mul_comm n m
  have h2mul : 2 * m * n = 2 * (m * n) := Nat.mul_assoc 2 m n
  have hmn_le : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
  have hle : 2 ≤ n + n * m := by omega
  omega

/-- Bounds on endpoints of any directed edge in `hexDirAdj`. -/
theorem bounds_of_hexDirAdj {m n i j : ℕ} (h : hexDirAdj m n i j) :
    1 ≤ i ∧ i ≤ hexHalfCount m n ∧ hexHalfCount m n + 1 ≤ j ∧ j ≤ hexVertexCount m n := by
  rcases h with h1 | h2 | h3 | h4
  · exact bounds_of_hexDirAdj1 h1
  · exact bounds_of_hexDirAdj2 h2
  · exact bounds_of_hexDirAdj3 h3
  · exact bounds_of_hexDirAdj4 h4

/-- Every directed edge in `hexDirAdj` goes from a strictly smaller label to a strictly larger
label. -/
theorem lt_of_hexDirAdj {m n i j : ℕ} (h : hexDirAdj m n i j) : i < j := by
  have := bounds_of_hexDirAdj h; omega

/-- The one-row hexagonal grid graph $H_{1 \times m \times n}$ on `HexVertex m n`. -/
def hexGridGraph (m n : ℕ) : SimpleGraph (HexVertex m n) where
  Adj u v := hexDirAdj m n u.1 v.1 ∨ hexDirAdj m n v.1 u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with hd | hd <;> exact Nat.lt_irrefl v.1 (lt_of_hexDirAdj hd)⟩

/-- Decidable adjacency instance for `hexGridGraph m n`. -/
instance instDecidableRelHexGridGraphAdj (m n : ℕ) : DecidableRel (hexGridGraph m n).Adj :=
  fun u v ↦ decidable_of_iff (hexDirAdj m n u.1 v.1 ∨ hexDirAdj m n v.1 u.1) Iff.rfl

/-- Explicit adjacency characterization for `hexGridGraph`. -/
@[simp, grind =]
theorem hexGridGraph_adj_iff {m n : ℕ} {u v : HexVertex m n} :
    (hexGridGraph m n).Adj u v ↔ hexDirAdj m n u.1 v.1 ∨ hexDirAdj m n v.1 u.1 :=
  Iff.rfl

/-- Explicit definition of adjacency in `hexGridGraph`. -/
theorem hexGridGraph_adj_def (m n : ℕ) (u v : HexVertex m n) :
    (hexGridGraph m n).Adj u v = (hexDirAdj m n u.1 v.1 ∨ hexDirAdj m n v.1 u.1) :=
  rfl

/-- Helper constructing an unordered edge finset from a source index finset and shift function. -/
def mkHexDirEdges {m n : ℕ} (s : Finset ℕ) (f : ℕ → ℕ)
    (hb : ∀ i ∈ s, 1 ≤ i ∧ i ≤ hexHalfCount m n ∧
      hexHalfCount m n + 1 ≤ f i ∧ f i ≤ hexVertexCount m n) :
    Finset (Sym2 (HexVertex m n)) :=
  s.attach.image (fun i ↦
    have h := hb i.1 i.2
    s(mkHexVertex i.1 h.1 (by rw [hexVertexCount_eq_two_mul_hexHalfCount]; omega),
      mkHexVertex (f i.1) (by omega) h.2.2.2))

private lemma sym2_eq_of_lt {m n : ℕ} {u₁ v₁ u₂ v₂ : HexVertex m n}
    (h1 : u₁.1 < v₁.1) (h2 : u₂.1 < v₂.1) (heq : s(u₁, v₁) = s(u₂, v₂)) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · omega

private lemma mem_mkHexDirEdges_iff {m n : ℕ} {s : Finset ℕ} {f : ℕ → ℕ}
    {hb : ∀ i ∈ s, 1 ≤ i ∧ i ≤ hexHalfCount m n ∧
      hexHalfCount m n + 1 ≤ f i ∧ f i ≤ hexVertexCount m n}
    {e : Sym2 (HexVertex m n)} :
    e ∈ mkHexDirEdges s f hb ↔
      ∃ u v : HexVertex m n, (u.1 ∈ s ∧ v.1 = f u.1) ∧ s(u, v) = e := by
  rw [mkHexDirEdges, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, hi⟩, _, rfl⟩
    exact ⟨_, _, ⟨hi, rfl⟩, rfl⟩
  · rintro ⟨u, v, ⟨his, hvf⟩, rfl⟩
    refine ⟨⟨u.1, his⟩, Finset.mem_attach _ _, ?_⟩
    exact congrArg₂ Sym2.mk (Subtype.ext rfl) (Subtype.ext hvf.symm)

private lemma card_mkHexDirEdges {m n : ℕ} (s : Finset ℕ) (f : ℕ → ℕ)
    (hb : ∀ i ∈ s, 1 ≤ i ∧ i ≤ hexHalfCount m n ∧
      hexHalfCount m n + 1 ≤ f i ∧ f i ≤ hexVertexCount m n) :
    (mkHexDirEdges s f hb).card = s.card := by
  rw [mkHexDirEdges, Finset.card_image_of_injOn, Finset.card_attach]
  intro a _ b _ hab
  have ha := hb a.1 a.2
  have hb' := hb b.1 b.2
  have heq := sym2_eq_of_lt (by simp; omega) (by simp; omega) hab
  exact Subtype.ext (by simpa using congrArg Subtype.val heq.1)

/-- Unordered edge finset $\mathcal{E}_1$ of $H_{1 \times m \times n}$. -/
def hexEdges1 (m n : ℕ) : Finset (Sym2 (HexVertex m n)) :=
  mkHexDirEdges (hexE1Indices m n) (fun i ↦ i + (m + n + m * n))
    (fun _ hi ↦ bounds_of_hexDirAdj1 ⟨hi, rfl⟩)

/-- Unordered edge finset $\mathcal{E}_2$ of $H_{1 \times m \times n}$. -/
def hexEdges2 (m n : ℕ) : Finset (Sym2 (HexVertex m n)) :=
  mkHexDirEdges (hexE2Indices m n) (fun i ↦ i + (n + n * m))
    (fun _ hi ↦ bounds_of_hexDirAdj2 ⟨hi, rfl⟩)

/-- Unordered edge finset $\mathcal{E}_3$ of $H_{1 \times m \times n}$. -/
def hexEdges3 (m n : ℕ) : Finset (Sym2 (HexVertex m n)) :=
  mkHexDirEdges (hexE3Indices m n) (fun i ↦ i + (m + n + m * n + 1))
    (fun _ hi ↦ bounds_of_hexDirAdj3 ⟨hi, rfl⟩)

/-- Unordered edge finset $\mathcal{E}_4$ of $H_{1 \times m \times n}$. -/
def hexEdges4 (m n : ℕ) : Finset (Sym2 (HexVertex m n)) :=
  mkHexDirEdges (hexE4Indices m n) (fun i ↦ i + (m + n + m * n + 2))
    (fun _ hi ↦ bounds_of_hexDirAdj4 ⟨hi, rfl⟩)

/-- Membership characterization for `hexEdges1`. -/
@[simp, grind =]
theorem mem_hexEdges1_iff {m n : ℕ} {e : Sym2 (HexVertex m n)} :
    e ∈ hexEdges1 m n ↔ ∃ u v : HexVertex m n, hexDirAdj1 m n u.1 v.1 ∧ s(u, v) = e :=
  mem_mkHexDirEdges_iff

/-- Membership characterization for `hexEdges2`. -/
@[simp, grind =]
theorem mem_hexEdges2_iff {m n : ℕ} {e : Sym2 (HexVertex m n)} :
    e ∈ hexEdges2 m n ↔ ∃ u v : HexVertex m n, hexDirAdj2 m n u.1 v.1 ∧ s(u, v) = e :=
  mem_mkHexDirEdges_iff

/-- Membership characterization for `hexEdges3`. -/
@[simp, grind =]
theorem mem_hexEdges3_iff {m n : ℕ} {e : Sym2 (HexVertex m n)} :
    e ∈ hexEdges3 m n ↔ ∃ u v : HexVertex m n, hexDirAdj3 m n u.1 v.1 ∧ s(u, v) = e :=
  mem_mkHexDirEdges_iff

/-- Membership characterization for `hexEdges4`. -/
@[simp, grind =]
theorem mem_hexEdges4_iff {m n : ℕ} {e : Sym2 (HexVertex m n)} :
    e ∈ hexEdges4 m n ↔ ∃ u v : HexVertex m n, hexDirAdj4 m n u.1 v.1 ∧ s(u, v) = e :=
  mem_mkHexDirEdges_iff

/-- Cardinality of `hexEdges1 m n` for $1 \le n$. -/
theorem card_hexEdges1 {m n : ℕ} (hn : 1 ≤ n) : (hexEdges1 m n).card = 2 * m := by
  rw [hexEdges1, card_mkHexDirEdges, card_hexE1Indices hn]

/-- Cardinality of `hexEdges2 m n`. -/
@[simp, grind =]
theorem card_hexEdges2 (m n : ℕ) : (hexEdges2 m n).card = n + n * m := by
  rw [hexEdges2, card_mkHexDirEdges, card_hexE2Indices]

/-- Cardinality of `hexEdges3 m n`. -/
@[simp, grind =]
theorem card_hexEdges3 (m n : ℕ) : (hexEdges3 m n).card = m + n + n * m - 1 := by
  rw [hexEdges3, card_mkHexDirEdges, card_hexE3Indices]

/-- Cardinality of `hexEdges4 m n`. -/
@[simp, grind =]
theorem card_hexEdges4 (m n : ℕ) : (hexEdges4 m n).card = m * (n - 1) := by
  rw [hexEdges4, card_mkHexDirEdges, card_hexE4Indices]

/-- `hexEdges1` and `hexEdges2` are disjoint. -/
theorem disjoint_hexEdges1_hexEdges2 (m n : ℕ) : Disjoint (hexEdges1 m n) (hexEdges2 m n) := by
  rw [Finset.disjoint_left]; rintro e h1e h2e
  rcases mem_hexEdges1_iff.mp h1e with ⟨u₁, v₁, h1, rfl⟩
  rcases mem_hexEdges2_iff.mp h2e with ⟨u₂, v₂, h2, heq⟩
  have ⟨rfl, rfl⟩ := sym2_eq_of_lt
    (lt_of_hexDirAdj (Or.inl h1)) (lt_of_hexDirAdj (Or.inr (Or.inl h2))) heq.symm
  rcases h1 with ⟨hi1, _⟩; rcases h2 with ⟨_, _⟩
  rw [mem_hexE1Indices_iff] at hi1; have := Nat.mul_comm n m
  rcases hi1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- `hexEdges1` and `hexEdges3` are disjoint. -/
theorem disjoint_hexEdges1_hexEdges3 (m n : ℕ) : Disjoint (hexEdges1 m n) (hexEdges3 m n) := by
  rw [Finset.disjoint_left]; rintro e h1e h3e
  rcases mem_hexEdges1_iff.mp h1e with ⟨u₁, v₁, h1, rfl⟩
  rcases mem_hexEdges3_iff.mp h3e with ⟨u₂, v₂, h3, heq⟩
  have ⟨rfl, rfl⟩ := sym2_eq_of_lt
    (lt_of_hexDirAdj (Or.inl h1)) (lt_of_hexDirAdj (Or.inr (Or.inr (Or.inl h3)))) heq.symm
  rcases h1 with ⟨_, _⟩; rcases h3 with ⟨_, _⟩; omega

/-- `hexEdges1` and `hexEdges4` are disjoint. -/
theorem disjoint_hexEdges1_hexEdges4 (m n : ℕ) : Disjoint (hexEdges1 m n) (hexEdges4 m n) := by
  rw [Finset.disjoint_left]; rintro e h1e h4e
  rcases mem_hexEdges1_iff.mp h1e with ⟨u₁, v₁, h1, rfl⟩
  rcases mem_hexEdges4_iff.mp h4e with ⟨u₂, v₂, h4, heq⟩
  have ⟨rfl, rfl⟩ := sym2_eq_of_lt
    (lt_of_hexDirAdj (Or.inl h1)) (lt_of_hexDirAdj (Or.inr (Or.inr (Or.inr h4)))) heq.symm
  rcases h1 with ⟨_, _⟩; rcases h4 with ⟨_, _⟩; omega

/-- `hexEdges2` and `hexEdges3` are disjoint. -/
theorem disjoint_hexEdges2_hexEdges3 (m n : ℕ) : Disjoint (hexEdges2 m n) (hexEdges3 m n) := by
  rw [Finset.disjoint_left]; rintro e h2e h3e
  rcases mem_hexEdges2_iff.mp h2e with ⟨u₁, v₁, h2, rfl⟩
  rcases mem_hexEdges3_iff.mp h3e with ⟨u₂, v₂, h3, heq⟩
  have ⟨rfl, rfl⟩ := sym2_eq_of_lt
    (lt_of_hexDirAdj (Or.inr (Or.inl h2)))
    (lt_of_hexDirAdj (Or.inr (Or.inr (Or.inl h3)))) heq.symm
  rcases h2 with ⟨_, _⟩; rcases h3 with ⟨_, _⟩; have := Nat.mul_comm n m; omega

/-- `hexEdges2` and `hexEdges4` are disjoint. -/
theorem disjoint_hexEdges2_hexEdges4 (m n : ℕ) : Disjoint (hexEdges2 m n) (hexEdges4 m n) := by
  rw [Finset.disjoint_left]; rintro e h2e h4e
  rcases mem_hexEdges2_iff.mp h2e with ⟨u₁, v₁, h2, rfl⟩
  rcases mem_hexEdges4_iff.mp h4e with ⟨u₂, v₂, h4, heq⟩
  have ⟨rfl, rfl⟩ := sym2_eq_of_lt
    (lt_of_hexDirAdj (Or.inr (Or.inl h2)))
    (lt_of_hexDirAdj (Or.inr (Or.inr (Or.inr h4)))) heq.symm
  rcases h2 with ⟨_, _⟩; rcases h4 with ⟨_, _⟩; have := Nat.mul_comm n m; omega

/-- `hexEdges3` and `hexEdges4` are disjoint. -/
theorem disjoint_hexEdges3_hexEdges4 (m n : ℕ) : Disjoint (hexEdges3 m n) (hexEdges4 m n) := by
  rw [Finset.disjoint_left]; rintro e h3e h4e
  rcases mem_hexEdges3_iff.mp h3e with ⟨u₁, v₁, h3, rfl⟩
  rcases mem_hexEdges4_iff.mp h4e with ⟨u₂, v₂, h4, heq⟩
  have ⟨rfl, rfl⟩ := sym2_eq_of_lt
    (lt_of_hexDirAdj (Or.inr (Or.inr (Or.inl h3))))
    (lt_of_hexDirAdj (Or.inr (Or.inr (Or.inr h4)))) heq.symm
  rcases h3 with ⟨_, _⟩; rcases h4 with ⟨_, _⟩; omega

/-- The union of `hexEdges1`, `hexEdges2`, `hexEdges3`, and `hexEdges4` is the full edge finset
of `hexGridGraph m n`. -/
theorem hexEdges_union_eq_edgeFinset (m n : ℕ) :
    hexEdges1 m n ∪ hexEdges2 m n ∪ hexEdges3 m n ∪ hexEdges4 m n =
      (hexGridGraph m n).edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_union, mem_hexEdges1_iff, mem_hexEdges2_iff, mem_hexEdges3_iff,
      mem_hexEdges4_iff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      hexGridGraph_adj_iff, hexDirAdj_def]
    constructor
    · rintro (((⟨a, b, h, heq⟩ | ⟨a, b, h, heq⟩) | ⟨a, b, h, heq⟩) | ⟨a, b, h, heq⟩) <;>
        rw [Sym2.eq_iff] at heq <;> rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rintro ((h1 | h2 | h3 | h4) | (h1 | h2 | h3 | h4))
      · exact Or.inl (Or.inl (Or.inl ⟨u, v, h1, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨u, v, h2, rfl⟩))
      · exact Or.inl (Or.inr ⟨u, v, h3, rfl⟩)
      · exact Or.inr ⟨u, v, h4, rfl⟩
      · exact Or.inl (Or.inl (Or.inl ⟨v, u, h1, Sym2.eq_swap⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨v, u, h2, Sym2.eq_swap⟩))
      · exact Or.inl (Or.inr ⟨v, u, h3, Sym2.eq_swap⟩)
      · exact Or.inr ⟨v, u, h4, Sym2.eq_swap⟩

/-- Exact edge count $|E(H_{1 \times m \times n})| = 3mn + 2m + 2n - 1$ for $m, n \ge 1$. -/
theorem card_edgeFinset_hexGridGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (hexGridGraph m n).edgeFinset.card = 3 * m * n + 2 * m + 2 * n - 1 := by
  rw [← hexEdges_union_eq_edgeFinset]
  have hd123_4 : Disjoint (hexEdges1 m n ∪ hexEdges2 m n ∪ hexEdges3 m n) (hexEdges4 m n) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨disjoint_hexEdges1_hexEdges4 m n, disjoint_hexEdges2_hexEdges4 m n⟩,
       disjoint_hexEdges3_hexEdges4 m n⟩
  have hd12_3 : Disjoint (hexEdges1 m n ∪ hexEdges2 m n) (hexEdges3 m n) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_hexEdges1_hexEdges3 m n, disjoint_hexEdges2_hexEdges3 m n⟩
  rw [Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
    Finset.card_union_of_disjoint (disjoint_hexEdges1_hexEdges2 m n),
    card_hexEdges1 hn, card_hexEdges2, card_hexEdges3, card_hexEdges4]
  have := Nat.mul_comm n m
  have := Nat.mul_sub_one m n
  have := Nat.le_mul_of_pos_right m hn
  have := Nat.mul_assoc 3 m n
  have : 1 ≤ m + n + m * n := by omega
  omega

/-- Benchmark vertex count for $H_{1 \times 4 \times 6}$: $|V(H_{1 \times 4 \times 6})| = 68$. -/
theorem card_hexVertex_4_6 : Fintype.card (HexVertex 4 6) = 68 := by
  rw [card_hexVertex, hexVertexCount_def]

/-- Benchmark edge count for $H_{1 \times 4 \times 6}$: $|E(H_{1 \times 4 \times 6})| = 91$. -/
theorem card_edgeFinset_hexGridGraph_4_6 : (hexGridGraph 4 6).edgeFinset.card = 91 := by
  rw [card_edgeFinset_hexGridGraph (by norm_num) (by norm_num)]

end Papers.arxiv_2512_21755
