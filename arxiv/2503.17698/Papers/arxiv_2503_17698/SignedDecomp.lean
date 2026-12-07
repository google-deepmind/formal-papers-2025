module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kai
   Liang, "Solving Tiling Enumeration Problems by Tensor Network Contractions", arXiv:2503.17698
   (v4), https://arxiv.org/abs/2503.17698. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2503_17698.PolyominoDecomp
public import Papers.arxiv_2503_17698.TetroPentomino

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Signed `ℤ`-Wang Decompositions of Tetrominoes and Pentominoes

This module formalizes Subsections 4.3 and 4.4 of `arXiv:2503.17698v4` (`TilEnumbyTNC_prepv1.tex`):
1. General directed-flow conservation and unique-root cardinality theorem for connected
   `RegionWangTiling` components, together with a verified backtracking evaluator
   `evalIrreducibleSum` for `irreducibleWangSum` over `ℤ`.
2. **Subsection 4.3 (Tetrominoes)**: the printed tile set (lines 1548–1558) and Erratum 6
   disproof (`tetO` evaluates to `-1` and horizontal `tetI` evaluates to `0`), together with the
   repaired `7 × 4` signed `ℤ`-Wang tile set `tetWangSet` (`σ = 4, θ = 7`, `25` nonzero tiles)
   and proof of `IsWeightedWangDecomposition TetH.sharp TetV.sharp tetWangSet tetrominoSet`.
3. **Subsection 4.4 (Pentominoes)**: the printed tile set (lines 1712–1721) and Erratum 7
   disproof (horizontal `pentI` evaluates to `0`, `pentP` evaluates to `0`, and `pentP'` and
   `180°`-rotated `pentP` evaluate to `-1`), together with the repaired `12 × 5` signed `ℤ`-Wang
   tile set `pentWangSet` (`σ = 5, θ = 12`, `50` nonzero tiles) and proof of
   `IsWeightedWangDecomposition PentH.sharp PentV.sharp pentWangSet pentominoSet`.

## Main declarations

* `TetV`, `TetH`, `tetTiles`, `tetWangSet`, `tetWangSet_isWeightedWangDecomposition`,
  `regionWangSum_tetWangSet`, `helicoidFold_rect_tetWangSet`.
* `TetHPrinted`, `TetVPrinted`, `tetPrintedTiles`, `tetWangPrintedSet`, `horizTetI`,
  `irreducibleWangSum_tetWangPrintedSet_tetO`,
  `irreducibleWangSum_tetWangPrintedSet_horizTetI`,
  `not_isWeightedWangDecomposition_tetWangPrintedSet`.
* `PentV`, `PentH`, `pentTiles`, `pentWangSet`, `pentWangSet_isWeightedWangDecomposition`,
  `regionWangSum_pentWangSet`, `helicoidFold_rect_pentWangSet`.
* `PentHPrinted`, `pentPrintedTiles`, `pentWangPrintedSet`, `pentPRot2`,
  `irreducibleWangSum_pentWangPrintedSet_pentI`,
  `irreducibleWangSum_pentWangPrintedSet_pentP`,
  `irreducibleWangSum_pentWangPrintedSet_pentP'`,
  `irreducibleWangSum_pentWangPrintedSet_pentPRot2`,
  `not_isWeightedWangDecomposition_pentWangPrintedSet`.

## Source correspondence

* `TilEnumbyTNC_prepv1.tex` (`arXiv:2503.17698v4`):
  Subsection 4.3 (lines 1451–1560) and Subsection 4.4 (lines 1561–1760).

## Formalization Notes

* **Erratum 6 (Subsection 4.3, lines 1548–1559)**: the printed tetromino tile set omits root
  `W(#,#,#,3>)`, the three `3>`-branch tiles, and `W(2>',#,#,1>)`, and misprints
  `W(#,2,#,1>)` as `W(#,2,1>,#)` (with `θ = 6` instead of `7`), causing `irreducibleWangSum`
  to return `-1` on `tetO` and `0` on horizontal `tetI`.
* **Erratum 7 (Subsection 4.4, lines 1712–1721)**: the printed pentomino tile set misprints
  `W(3>',#,#,2>)` as `W(3>',#,#,2)` (plus `3'\rtri` for `3\rtri'`) and swaps `<1` and `1>` on
  the sink tiles `W(<1,#,#,#)` and `W(#,#,#,1>)`, causing `irreducibleWangSum` to return `0` on
  horizontal `pentI` and `pentP`, and `-1` on `pentP'` and `180°`-rotated `pentP`.
-/

public section

namespace Papers.arxiv_2503_17698

open Combinatorics.Grid

/-! ### Directed-Flow Conservation and Unique-Root Size Theorem -/

section FlowConservation

private lemma card_le_card_edgeFinset_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 := by
  classical
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have hsub : T.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_subset_edgeFinset.mpr hTG
  have hcard := hT.card_edgeFinset
  have hle := Finset.card_le_card hsub
  omega

private lemma sum_ite_fst_eq {M : Type*} [AddCommMonoid M] {P : Finset (ℤ × ℤ)}
    (c : ℤ × ℤ) (a : M) (ha : c ∉ P → a = 0) :
    (∑ v : P, if v.1 = c then a else 0) = a := by
  classical
  by_cases h : c ∈ P
  · rw [Finset.sum_eq_single ⟨c, h⟩ (fun _ _ hv ↦ by simp [Subtype.ext_iff.not.mp hv])
      (fun hn ↦ False.elim (hn (Finset.mem_univ _)))]; simp
  · rw [ha h]; exact Finset.sum_eq_zero fun v _ ↦ by
      rw [ite_eq_right_iff]; intro hv; exact False.elim (h (hv ▸ v.2))

private def netFlow {Θ S : Type*} (hFlow : Θ → ℤ) (vFlow : S → ℤ) (w : WangTile Θ S) : ℤ :=
  hFlow w.left + vFlow w.top - hFlow w.right - vFlow w.bottom

private def inDeg {Θ S : Type*} (hFlow : Θ → ℤ) (vFlow : S → ℤ) (w : WangTile Θ S) : ℕ :=
  (if 0 < hFlow w.left then 1 else 0) + (if hFlow w.right < 0 then 1 else 0) +
    (if 0 < vFlow w.top then 1 else 0) + (if vFlow w.bottom < 0 then 1 else 0)

private lemma eq_add_one_fst_iff {a b : ℤ × ℤ} :
    a = (b.1 + 1, b.2) ↔ b = (a.1 - 1, a.2) := by
  simp only [Prod.ext_iff]; omega

private lemma eq_add_one_snd_iff {a b : ℤ × ℤ} :
    a = (b.1, b.2 + 1) ↔ b = (a.1, a.2 - 1) := by
  simp only [Prod.ext_iff]; omega

private lemma sum_netFlow_eq_zero {Θ S : Type*} {P : Finset (ℤ × ℤ)} {sharpΘ : Θ} {sharpS : S}
    (hFlow : Θ → ℤ) (vFlow : S → ℤ) (hSharpH : hFlow sharpΘ = 0) (hSharpV : vFlow sharpS = 0)
    (t : RegionWangTiling Θ S P sharpΘ sharpS) :
    (∑ u : P, netFlow hFlow vFlow (t.tile u)) = 0 := by
  classical
  let ef (u v : P) : ℤ :=
    (if v.1 = (u.1.1 + 1, u.1.2) then -hFlow (t.tile u).right else 0) +
      (if v.1 = (u.1.1 - 1, u.1.2) then hFlow (t.tile u).left else 0) +
      (if v.1 = (u.1.1, u.1.2 - 1) then -vFlow (t.tile u).bottom else 0) +
      (if v.1 = (u.1.1, u.1.2 + 1) then vFlow (t.tile u).top else 0)
  have hskew : ∀ u v : P, ef u v + ef v u = 0 := fun u v ↦ by
    have hX : ∀ a b : P, (if b.1 = (a.1.1 + 1, a.1.2) then -hFlow (t.tile a).right else 0) +
        (if a.1 = (b.1.1 - 1, b.1.2) then hFlow (t.tile b).left else 0) = 0 := fun a b ↦ by
      by_cases h : b.1 = (a.1.1 + 1, a.1.2)
      · simp only [eq_true h, eq_true (eq_add_one_fst_iff.mp h), ↓reduceIte, t.match_right a b h]
        omega
      · simp only [eq_false h, eq_false (mt eq_add_one_fst_iff.mpr h), ↓reduceIte, add_zero]
    have hY : ∀ a b : P, (if b.1 = (a.1.1, a.1.2 + 1) then vFlow (t.tile a).top else 0) +
        (if a.1 = (b.1.1, b.1.2 - 1) then -vFlow (t.tile b).bottom else 0) = 0 := fun a b ↦ by
      by_cases h : b.1 = (a.1.1, a.1.2 + 1)
      · simp only [eq_true h, eq_true (eq_add_one_snd_iff.mp h), ↓reduceIte, t.match_top a b h]
        omega
      · simp only [eq_false h, eq_false (mt eq_add_one_snd_iff.mpr h), ↓reduceIte, add_zero]
    have hR := hX u v; have hL := hX v u; have hT := hY u v; have hB := hY v u
    dsimp only [ef]; omega
  have hrow : ∀ u : P, (∑ v : P, ef u v) = netFlow hFlow vFlow (t.tile u) := fun u ↦ by
    simp only [ef, Finset.sum_add_distrib]
    rw [sum_ite_fst_eq _ _ fun hm ↦ by rw [t.bdry_right u hm, hSharpH, neg_zero],
      sum_ite_fst_eq _ _ fun hm ↦ by rw [t.bdry_left u hm, hSharpH],
      sum_ite_fst_eq _ _ fun hm ↦ by rw [t.bdry_bottom u hm, hSharpV, neg_zero],
      sum_ite_fst_eq _ _ fun hm ↦ by rw [t.bdry_top u hm, hSharpV]]
    dsimp only [netFlow]; omega
  have htot : (∑ u : P, ∑ v : P, ef u v) + (∑ u : P, ∑ v : P, ef u v) = 0 := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun u _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun v _ ↦ hskew u v
  simp_rw [hrow] at htot; omega

private lemma sum_inDeg_eq_card_edgeFinset {Θ S : Type*}
    {P : Finset (ℤ × ℤ)} {sharpΘ : Θ} {sharpS : S} (hFlow : Θ → ℤ) (vFlow : S → ℤ)
    (hSharpH : hFlow sharpΘ = 0) (hSharpV : vFlow sharpS = 0)
    (hNeH : ∀ θ, θ ≠ sharpΘ → hFlow θ ≠ 0) (hNeV : ∀ s, s ≠ sharpS → vFlow s ≠ 0)
    (t : RegionWangTiling Θ S P sharpΘ sharpS) [DecidableRel (glueGraph t).Adj] :
    (∑ u : P, inDeg hFlow vFlow (t.tile u)) = (glueGraph t).edgeFinset.card := by
  classical
  let ind (u v : P) : ℕ :=
    (if v.1 = (u.1.1 - 1, u.1.2) then (if 0 < hFlow (t.tile u).left then 1 else 0) else 0) +
      (if v.1 = (u.1.1 + 1, u.1.2) then (if hFlow (t.tile u).right < 0 then 1 else 0) else 0) +
      (if v.1 = (u.1.1, u.1.2 + 1) then (if 0 < vFlow (t.tile u).top then 1 else 0) else 0) +
      (if v.1 = (u.1.1, u.1.2 - 1) then (if vFlow (t.tile u).bottom < 0 then 1 else 0) else 0)
  have hind_row : ∀ u : P, (∑ v : P, ind u v) = inDeg hFlow vFlow (t.tile u) := fun u ↦ by
    simp only [ind, Finset.sum_add_distrib, inDeg]
    rw [sum_ite_fst_eq _ _ fun hm ↦ by rw [t.bdry_left u hm, hSharpH]; simp,
      sum_ite_fst_eq _ _ fun hm ↦ by rw [t.bdry_right u hm, hSharpH]; simp,
      sum_ite_fst_eq _ _ fun hm ↦ by rw [t.bdry_top u hm, hSharpV]; simp,
      sum_ite_fst_eq _ _ fun hm ↦ by rw [t.bdry_bottom u hm, hSharpV]; simp]
  have nz_sign : ∀ z : ℤ, z ≠ 0 → (if 0 < z then (1 : ℕ) else 0) + (if z < 0 then 1 else 0) = 1 :=
    fun z hz ↦ by rcases lt_trichotomy z 0 with h | h | h <;> [simp [h, show ¬ 0 < z by omega];
      exact False.elim (hz h); simp [h, show ¬ z < 0 by omega]]
  have hhoriz : ∀ u v : P, v.1 = (u.1.1 + 1, u.1.2) →
      ind u v + ind v u = if (glueGraph t).Adj u v then 1 else 0 := fun u v hR ↦ by
    have h1 : u.1 = (v.1.1 - 1, v.1.2) := eq_add_one_fst_iff.mp hR
    have hne : ¬ v.1 = (u.1.1 - 1, u.1.2) ∧ ¬ u.1 = (v.1.1 + 1, v.1.2) ∧
        ¬ v.1 = (u.1.1, u.1.2 + 1) ∧ ¬ u.1 = (v.1.1, v.1.2 - 1) ∧
        ¬ v.1 = (u.1.1, u.1.2 - 1) ∧ ¬ u.1 = (v.1.1, v.1.2 + 1) := by
      rw [Prod.ext_iff] at hR; simp only [Prod.ext_iff]; omega
    rcases hne with ⟨h2, h3, h4, h5, h6, h7⟩
    have hadj : (glueGraph t).Adj u v ↔ (t.tile u).right ≠ sharpΘ := by
      rw [glueGraph_adj]; constructor
      · rintro (⟨_, hn⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact hn
        · exact False.elim (h3 h)
        · exact False.elim (h4 h)
        · exact False.elim (h7 h)
      · exact fun hn ↦ Or.inl ⟨hR, hn⟩
    dsimp only [ind]
    simp only [eq_true hR, eq_true h1, eq_false h2, eq_false h3, eq_false h4, eq_false h5,
      eq_false h6, eq_false h7, ↓reduceIte, zero_add, add_zero]
    rw [t.match_right u v hR]; simp only [hadj]
    by_cases hne : (t.tile u).right = sharpΘ
    · rw [← t.match_right u v hR, hne, hSharpH]; simp
    · rw [ite_eq_left_iff.mpr (fun hc ↦ False.elim (hc hne)), add_comm]
      exact nz_sign _ (hNeH _ (by rw [← t.match_right u v hR]; exact hne))
  have hvert : ∀ u v : P, v.1 = (u.1.1, u.1.2 + 1) →
      ind u v + ind v u = if (glueGraph t).Adj u v then 1 else 0 := fun u v hT ↦ by
    have h1 : u.1 = (v.1.1, v.1.2 - 1) := eq_add_one_snd_iff.mp hT
    have hne : ¬ v.1 = (u.1.1 - 1, u.1.2) ∧ ¬ u.1 = (v.1.1 + 1, v.1.2) ∧
        ¬ v.1 = (u.1.1 + 1, u.1.2) ∧ ¬ u.1 = (v.1.1 - 1, v.1.2) ∧
        ¬ v.1 = (u.1.1, u.1.2 - 1) ∧ ¬ u.1 = (v.1.1, v.1.2 + 1) := by
      rw [Prod.ext_iff] at hT; simp only [Prod.ext_iff]; omega
    rcases hne with ⟨h2, h3, h4, h5, h6, h7⟩
    have hadj : (glueGraph t).Adj u v ↔ (t.tile u).top ≠ sharpS := by
      rw [glueGraph_adj]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hn⟩ | ⟨h, _⟩)
        · exact False.elim (h4 h)
        · exact False.elim (h3 h)
        · exact hn
        · exact False.elim (h7 h)
      · exact fun hn ↦ Or.inr (Or.inr (Or.inl ⟨hT, hn⟩))
    dsimp only [ind]
    simp only [eq_true hT, eq_true h1, eq_false h2, eq_false h3, eq_false h4, eq_false h5,
      eq_false h6, eq_false h7, ↓reduceIte, zero_add, add_zero]
    rw [t.match_top u v hT]; simp only [hadj]
    by_cases hne : (t.tile u).top = sharpS
    · rw [← t.match_top u v hT, hne, hSharpV]; simp
    · rw [ite_eq_left_iff.mpr (fun hc ↦ False.elim (hc hne))]
      exact nz_sign _ (hNeV _ (by rw [← t.match_top u v hT]; exact hne))
  have hpair : ∀ u v : P, ind u v + ind v u = if (glueGraph t).Adj u v then 1 else 0 := by
    intro u v
    by_cases hR : v.1 = (u.1.1 + 1, u.1.2)
    · exact hhoriz u v hR
    · by_cases hL : u.1 = (v.1.1 + 1, v.1.2)
      · rw [add_comm]; exact (hhoriz v u hL).trans (by simp only [SimpleGraph.adj_comm])
      · by_cases hT : v.1 = (u.1.1, u.1.2 + 1)
        · exact hvert u v hT
        · by_cases hB : u.1 = (v.1.1, v.1.2 + 1)
          · rw [add_comm]; exact (hvert v u hB).trans (by simp only [SimpleGraph.adj_comm])
          · have hadj : ¬ (glueGraph t).Adj u v := by
              rw [glueGraph_adj]; rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;>
                [exact hR h; exact hL h; exact hT h; exact hB h]
            simp only [ind, hR, hL, hT, hB, mt eq_add_one_fst_iff.mpr hL,
              mt eq_add_one_fst_iff.mpr hR, mt eq_add_one_snd_iff.mpr hB,
              mt eq_add_one_snd_iff.mpr hT, hadj, ↓reduceIte]
  have hsum2 : 2 * (∑ u : P, inDeg hFlow vFlow (t.tile u)) =
      2 * (glueGraph t).edgeFinset.card := by
    rw [SimpleGraph.two_mul_card_edgeFinset, Finset.card_filter]
    have hlhs : 2 * (∑ u : P, inDeg hFlow vFlow (t.tile u)) =
        ∑ p : P × P, (ind p.1 p.2 + ind p.2 p.1) := by
      simp_rw [← hind_row]
      rw [Finset.sum_add_distrib, ← Fintype.sum_prod_type',
        show (∑ p : P × P, ind p.2 p.1) = ∑ p : P × P, ind p.1 p.2 from by
          rw [Fintype.sum_prod_type', Finset.sum_comm, ← Fintype.sum_prod_type']]
      omega
    rw [hlhs]; exact Finset.sum_congr rfl fun p _ ↦ hpair p.1 p.2
  omega

private theorem card_eq_succ_of_flow_tree {Θ S : Type*}
    {P : Finset (ℤ × ℤ)} {sharpΘ : Θ} {sharpS : S} (hFlow : Θ → ℤ) (vFlow : S → ℤ)
    (hSharpH : hFlow sharpΘ = 0) (hSharpV : vFlow sharpS = 0)
    (hNeH : ∀ θ, θ ≠ sharpΘ → hFlow θ ≠ 0) (hNeV : ∀ s, s ≠ sharpS → vFlow s ≠ 0)
    {k : ℕ} (t : IrreducibleWangTiling Θ S P sharpΘ sharpS)
    (ht : ∀ u : P,
      (inDeg hFlow vFlow (t.1.tile u) = 0 ∧ netFlow hFlow vFlow (t.1.tile u) = -(k : ℤ)) ∨
        (inDeg hFlow vFlow (t.1.tile u) = 1 ∧ netFlow hFlow vFlow (t.1.tile u) = 1)) :
    P.card = k + 1 := by
  classical
  let R := Finset.univ.filter fun u : P ↦ inDeg hFlow vFlow (t.1.tile u) = 0
  let N := Finset.univ.filter fun u : P ↦ inDeg hFlow vFlow (t.1.tile u) = 1
  have hpart : R.card + N.card = P.card := by
    rw [← Fintype.card_coe P, ← Finset.card_univ,
      ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun u _ h0 h1 ↦ by omega)]
    congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ (ht u).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)⟩
  have hin : (∑ u : P, inDeg hFlow vFlow (t.1.tile u)) = N.card := by
    simp_rw [show ∀ u : P, inDeg hFlow vFlow (t.1.tile u) = if u ∈ N then 1 else 0 from fun u ↦ by
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (ht u).elim (fun h ↦ by simp [h.1]) (fun h ↦ by simp [h.1]),
      Finset.sum_boole, Nat.cast_id]
    congr 1; ext u; simp [N]
  have hedge := sum_inDeg_eq_card_edgeFinset hFlow vFlow hSharpH hSharpV hNeH hNeV t.1
  have htree := card_le_card_edgeFinset_add_one (glueGraph t.1) t.2.2
  rw [Fintype.card_coe] at htree
  have hflow := sum_netFlow_eq_zero hFlow vFlow hSharpH hSharpV t.1
  have hnet_split : (0 : ℤ) = -(k : ℤ) * R.card + (N.card : ℤ) := by
    rw [← hflow]
    simp_rw [show ∀ u : P, netFlow hFlow vFlow (t.1.tile u) =
        (if u ∈ R then -(k : ℤ) else 0) + (if u ∈ N then 1 else 0) from fun u ↦ by
      simp only [R, N, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (ht u).elim (fun h ↦ by simp [h.1, h.2]) (fun h ↦ by simp [h.1, h.2]),
      Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one, mul_comm (R.card : ℤ)]
  have hpos : 1 ≤ P.card := Finset.card_pos.mpr t.2.1
  rcases (by omega : R.card = 0 ∨ R.card = 1) with hR | hR <;>
    simp [hR] at hpart hnet_split <;> omega

end FlowConservation

/-! ### Verified Backtracking Evaluator for `irreducibleWangSum` -/

section Evaluator

/-- Look up the integer weight of a Wang tile in an explicit weighted tile list (`0` if absent). -/
def tileSetOfList {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    (tiles : List (WangTile Θ S × ℤ)) : WangTileSet Θ S ℤ :=
  fun t ↦ match tiles.find? (fun p ↦ decide (p.1 = t)) with
  | some (_, w) => w
  | none => 0

lemma tileSetOfList_def {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    (tiles : List (WangTile Θ S × ℤ)) :
    tileSetOfList tiles = fun t ↦ match tiles.find? (fun p ↦ decide (p.1 = t)) with
      | some (_, w) => w
      | none => 0 := by rfl

lemma tileSetOfList_apply {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    (tiles : List (WangTile Θ S × ℤ)) (t : WangTile Θ S) :
    tileSetOfList tiles t = match tiles.find? (fun p ↦ decide (p.1 = t)) with
      | some (_, w) => w
      | none => 0 := by rfl

private lemma tileSetOfList_eq_zero_of_notMem {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    {tiles : List (WangTile Θ S × ℤ)} {t : WangTile Θ S} (h : t ∉ tiles.map Prod.fst) :
    tileSetOfList tiles t = 0 := by
  rw [tileSetOfList_apply]
  cases hf : tiles.find? (fun p ↦ decide (p.1 = t)) with
  | none => rfl
  | some p =>
    exact False.elim (h (List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hf,
      of_decide_eq_true
        (List.find?_some (p := fun (p : WangTile Θ S × ℤ) ↦ decide (p.1 = t)) hf)⟩))

private lemma eq_of_mem_of_fst_nodup {α β : Type*} {L : List (α × β)}
    (hnd : (L.map Prod.fst).Nodup) {a b : α × β} (ha : a ∈ L) (hb : b ∈ L) (heq : a.1 = b.1) :
    a = b := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | haxs <;> rcases List.mem_cons.mp hb with rfl | hbxs
    · rfl
    · exact False.elim (hnd.1 (List.mem_map.mpr ⟨b, hbxs, heq.symm⟩))
    · exact False.elim (hnd.1 (List.mem_map.mpr ⟨a, haxs, heq⟩))
    · exact ih hnd.2 haxs hbxs

private lemma tileSetOfList_eq_snd_of_mem {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    {tiles : List (WangTile Θ S × ℤ)} (hnd : (tiles.map Prod.fst).Nodup)
    {p : WangTile Θ S × ℤ} (hp : p ∈ tiles) :
    tileSetOfList tiles p.1 = p.2 := by
  rw [tileSetOfList_apply]
  cases hf : tiles.find? (fun q ↦ decide (q.1 = p.1)) with
  | none =>
    exact False.elim (absurd (decide_eq_true rfl) (List.find?_eq_none.mp hf p hp))
  | some q =>
    have hdec := List.find?_some (p := fun (q : WangTile Θ S × ℤ) ↦ decide (q.1 = p.1)) hf
    rw [eq_of_mem_of_fst_nodup hnd (List.mem_of_find?_eq_some hf) hp (of_decide_eq_true hdec)]

private def dirReq {Θ S α : Type*} (sharp : α) (proj : WangTile Θ S → α)
    (cells : List (ℤ × ℤ)) (placed : List ((ℤ × ℤ) × WangTile Θ S)) (d : ℤ × ℤ) : Option α :=
  if d ∈ cells then
    match placed.find? (fun p ↦ decide (p.1 = d)) with
    | some (_, tw) => some (proj tw)
    | none => none
  else some sharp

private def matchOpt {α : Type*} [DecidableEq α] (req : Option α) (x : α) : Bool :=
  match req with
  | none => true
  | some y => decide (y = x)

private def matchCell {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    (sharpΘ : Θ) (sharpS : S) (cells : List (ℤ × ℤ))
    (placed : List ((ℤ × ℤ) × WangTile Θ S)) (c : ℤ × ℤ) (t : WangTile Θ S) : Bool :=
  matchOpt (dirReq sharpΘ WangTile.right cells placed (c.1 - 1, c.2)) t.left &&
  matchOpt (dirReq sharpΘ WangTile.left cells placed (c.1 + 1, c.2)) t.right &&
  matchOpt (dirReq sharpS WangTile.bottom cells placed (c.1, c.2 + 1)) t.top &&
  matchOpt (dirReq sharpS WangTile.top cells placed (c.1, c.2 - 1)) t.bottom

private def adjBool {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    (sharpΘ : Θ) (sharpS : S) (a b : (ℤ × ℤ) × WangTile Θ S) : Bool :=
  (decide (b.1 = (a.1.1 + 1, a.1.2)) && decide (a.2.right ≠ sharpΘ)) ||
  (decide (a.1 = (b.1.1 + 1, b.1.2)) && decide (b.2.right ≠ sharpΘ)) ||
  (decide (b.1 = (a.1.1, a.1.2 + 1)) && decide (a.2.top ≠ sharpS)) ||
  (decide (a.1 = (b.1.1, b.1.2 + 1)) && decide (b.2.top ≠ sharpS))

private def reachStep {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    (sharpΘ : Θ) (sharpS : S) (placed : List ((ℤ × ℤ) × WangTile Θ S))
    (vis : List ((ℤ × ℤ) × WangTile Θ S)) : List ((ℤ × ℤ) × WangTile Θ S) :=
  vis ++ placed.filter fun p ↦
    !(vis.any fun q ↦ decide (q.1 = p.1)) && vis.any fun q ↦ adjBool sharpΘ sharpS q p

private def isConnectedPlaced {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    (sharpΘ : Θ) (sharpS : S) (placed : List ((ℤ × ℤ) × WangTile Θ S)) : Bool :=
  match placed with
  | [] => false
  | p0 :: _ =>
    let fin := (reachStep sharpΘ sharpS placed)^[placed.length] [p0]
    decide (fin.length = placed.length)

private def evalAux {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    (sharpΘ : Θ) (sharpS : S) (cells : List (ℤ × ℤ))
    (tiles : List (WangTile Θ S × ℤ))
    (rem : List (ℤ × ℤ)) (placed : List ((ℤ × ℤ) × WangTile Θ S)) : ℤ :=
  match rem with
  | [] => if isConnectedPlaced sharpΘ sharpS placed then 1 else 0
  | c :: cs =>
    let rL := dirReq sharpΘ WangTile.right cells placed (c.1 - 1, c.2)
    let rR := dirReq sharpΘ WangTile.left cells placed (c.1 + 1, c.2)
    let rT := dirReq sharpS WangTile.bottom cells placed (c.1, c.2 + 1)
    let rB := dirReq sharpS WangTile.top cells placed (c.1, c.2 - 1)
    let filt := tiles.filter fun p ↦
      matchOpt rL p.1.left && matchOpt rR p.1.right &&
      matchOpt rT p.1.top && matchOpt rB p.1.bottom
    filt.foldl
      (fun acc p ↦ acc + p.2 * evalAux sharpΘ sharpS cells tiles cs ((c, p.1) :: placed)) 0

private def evalIrreducibleSum {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    (sharpΘ : Θ) (sharpS : S) (cells : List (ℤ × ℤ))
    (tiles : List (WangTile Θ S × ℤ)) : ℤ :=
  evalAux sharpΘ sharpS cells tiles cells []

private def PlacedValid {Θ S : Type*} (sharpΘ : Θ) (sharpS : S) (cells : List (ℤ × ℤ))
    (placed : List ((ℤ × ℤ) × WangTile Θ S)) : Prop :=
  (placed.map Prod.fst).Nodup ∧
    (∀ p ∈ placed, p.1 ∈ cells) ∧
    (∀ p ∈ placed, (p.1.1 - 1, p.1.2) ∉ cells → p.2.left = sharpΘ) ∧
    (∀ p ∈ placed, (p.1.1 + 1, p.1.2) ∉ cells → p.2.right = sharpΘ) ∧
    (∀ p ∈ placed, (p.1.1, p.1.2 + 1) ∉ cells → p.2.top = sharpS) ∧
    (∀ p ∈ placed, (p.1.1, p.1.2 - 1) ∉ cells → p.2.bottom = sharpS) ∧
    (∀ p ∈ placed, ∀ q ∈ placed, q.1 = (p.1.1 + 1, p.1.2) → p.2.right = q.2.left) ∧
    (∀ p ∈ placed, ∀ q ∈ placed, q.1 = (p.1.1, p.1.2 + 1) → p.2.top = q.2.bottom)

private lemma find?_eq_some_of_mem_of_nodup {α β : Type*} [DecidableEq α]
    {L : List (α × β)} (hnd : (L.map Prod.fst).Nodup) {p : α × β} (hp : p ∈ L) :
    L.find? (fun q ↦ decide (q.1 = p.1)) = some p := by
  induction L with
  | nil => simp at hp
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.find?_cons]
    rcases List.mem_cons.mp hp with rfl | hpas
    · simp
    · have hne : a.1 ≠ p.1 := fun h ↦ hnd.1 (List.mem_map.mpr ⟨p, hpas, h.symm⟩)
      simp only [hne]
      exact ih hnd.2 hpas

private lemma placedValid_cons {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    {sharpΘ : Θ} {sharpS : S} {cells : List (ℤ × ℤ)}
    {placed : List ((ℤ × ℤ) × WangTile Θ S)} {c : ℤ × ℤ} {t : WangTile Θ S}
    (hv : PlacedValid sharpΘ sharpS cells placed)
    (hc : c ∈ cells) (hcnot : c ∉ placed.map Prod.fst)
    (hm : matchCell sharpΘ sharpS cells placed c t = true) :
    PlacedValid sharpΘ sharpS cells ((c, t) :: placed) := by
  rcases hv with ⟨hnd, hmem, hbl, hbr, hbt, hbb, hmr, hmt⟩
  simp only [matchCell, dirReq, matchOpt, Bool.and_eq_true] at hm
  rcases hm with ⟨⟨⟨hmL, hmR⟩, hmT⟩, hmB⟩
  have lookup : ∀ (d : ℤ × ℤ) (q : (ℤ × ℤ) × WangTile Θ S), q ∈ placed → q.1 = d →
      placed.find? (fun p ↦ decide (p.1 = d)) = some q := fun d q hq hqd ↦
    hqd ▸ find?_eq_some_of_mem_of_nodup hnd hq
  refine ⟨List.nodup_cons.mpr ⟨hcnot, hnd⟩,
    fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hc) (hmem p),
    fun p hp hnm ↦ (List.mem_cons.mp hp).elim
      (by rintro rfl; simp only [hnm, ↓reduceIte, decide_eq_true_eq] at hmL; exact hmL.symm)
      (fun h ↦ hbl p h hnm),
    fun p hp hnm ↦ (List.mem_cons.mp hp).elim
      (by rintro rfl; simp only [hnm, ↓reduceIte, decide_eq_true_eq] at hmR; exact hmR.symm)
      (fun h ↦ hbr p h hnm),
    fun p hp hnm ↦ (List.mem_cons.mp hp).elim
      (by rintro rfl; simp only [hnm, ↓reduceIte, decide_eq_true_eq] at hmT; exact hmT.symm)
      (fun h ↦ hbt p h hnm),
    fun p hp hnm ↦ (List.mem_cons.mp hp).elim
      (by rintro rfl; simp only [hnm, ↓reduceIte, decide_eq_true_eq] at hmB; exact hmB.symm)
      (fun h ↦ hbb p h hnm), ?_, ?_⟩
  · intro p hp q hq hqp
    rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
    · have := congrArg Prod.fst hqp; dsimp at this; omega
    · have hcin : (c.1 + 1, c.2) ∈ cells := hqp ▸ hmem q hq
      simp only [hcin, ↓reduceIte, lookup _ q hq hqp, decide_eq_true_eq] at hmR; exact hmR.symm
    · have hpeq : p.1 = (c.1 - 1, c.2) :=
        Prod.ext (by simp only [Prod.ext_iff] at hqp; omega)
          (by simp only [Prod.ext_iff] at hqp; omega)
      have hcin : (c.1 - 1, c.2) ∈ cells := hpeq ▸ hmem p hp
      simp only [hcin, ↓reduceIte, lookup _ p hp hpeq, decide_eq_true_eq] at hmL; exact hmL
    · exact hmr p hp q hq hqp
  · intro p hp q hq hqp
    rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
    · have := congrArg Prod.snd hqp; dsimp at this; omega
    · have hcin : (c.1, c.2 + 1) ∈ cells := hqp ▸ hmem q hq
      simp only [hcin, ↓reduceIte, lookup _ q hq hqp, decide_eq_true_eq] at hmT; exact hmT.symm
    · have hpeq : p.1 = (c.1, c.2 - 1) :=
        Prod.ext (by simp only [Prod.ext_iff] at hqp; omega)
          (by simp only [Prod.ext_iff] at hqp; omega)
      have hcin : (c.1, c.2 - 1) ∈ cells := hpeq ▸ hmem p hp
      simp only [hcin, ↓reduceIte, lookup _ p hp hpeq, decide_eq_true_eq] at hmB; exact hmB
    · exact hmt p hp q hq hqp

private lemma matchDir_of_tiling {Θ S α : Type*} [DecidableEq α] {sharpΘ : Θ} {sharpS : S}
    {cells : List (ℤ × ℤ)} {placed : List ((ℤ × ℤ) × WangTile Θ S)}
    (t : RegionWangTiling Θ S cells.toFinset sharpΘ sharpS)
    (hagree : ∀ p ∈ placed, ∀ hp : p.1 ∈ cells.toFinset, t.tile ⟨p.1, hp⟩ = p.2)
    (sharp : α) (proj : WangTile Θ S → α) (d : ℤ × ℤ) (v : α)
    (hbd : d ∉ cells → v = sharp) (hm : ∀ hd : d ∈ cells.toFinset, proj (t.tile ⟨d, hd⟩) = v) :
    matchOpt (dirReq sharp proj cells placed d) v = true := by
  dsimp only [dirReq, matchOpt]
  by_cases hmem : d ∈ cells
  · simp only [hmem, ↓reduceIte]
    cases hf : placed.find? (fun p ↦ decide (p.1 = d)) with
    | none => rfl
    | some q =>
      have hq1 : q.1 = d := of_decide_eq_true
        (List.find?_some (p := fun (p : (ℤ × ℤ) × WangTile Θ S) ↦ decide (p.1 = d)) hf)
      have hd : d ∈ cells.toFinset := List.mem_toFinset.mpr hmem
      rw [decide_eq_true_eq, ← hagree q (List.mem_of_find?_eq_some hf) (hq1 ▸ hd),
        show (⟨q.1, hq1 ▸ hd⟩ : cells.toFinset) = ⟨d, hd⟩ from Subtype.ext hq1]
      exact hm hd
  · simp only [hmem, ↓reduceIte, decide_eq_true_eq]; exact (hbd hmem).symm

private lemma matchCell_of_tiling {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    {sharpΘ : Θ} {sharpS : S} {cells : List (ℤ × ℤ)}
    {placed : List ((ℤ × ℤ) × WangTile Θ S)}
    (t : RegionWangTiling Θ S cells.toFinset sharpΘ sharpS)
    (hagree : ∀ p ∈ placed, ∀ hp : p.1 ∈ cells.toFinset, t.tile ⟨p.1, hp⟩ = p.2)
    {c : ℤ × ℤ} (hc : c ∈ cells.toFinset) :
    matchCell sharpΘ sharpS cells placed c (t.tile ⟨c, hc⟩) = true := by
  simp only [matchCell, Bool.and_eq_true]
  refine ⟨⟨⟨matchDir_of_tiling t hagree sharpΘ WangTile.right (c.1 - 1, c.2) _
      (fun h ↦ t.bdry_left ⟨c, hc⟩ (by simpa [List.mem_toFinset] using h))
      (fun hd ↦ t.match_right ⟨_, hd⟩ ⟨c, hc⟩ (Prod.ext (by dsimp; omega) rfl)),
    matchDir_of_tiling t hagree sharpΘ WangTile.left (c.1 + 1, c.2) _
      (fun h ↦ t.bdry_right ⟨c, hc⟩ (by simpa [List.mem_toFinset] using h))
      (fun hd ↦ (t.match_right ⟨c, hc⟩ ⟨_, hd⟩ rfl).symm)⟩,
    matchDir_of_tiling t hagree sharpS WangTile.bottom (c.1, c.2 + 1) _
      (fun h ↦ t.bdry_top ⟨c, hc⟩ (by simpa [List.mem_toFinset] using h))
      (fun hd ↦ (t.match_top ⟨c, hc⟩ ⟨_, hd⟩ rfl).symm)⟩,
    matchDir_of_tiling t hagree sharpS WangTile.top (c.1, c.2 - 1) _
      (fun h ↦ t.bdry_bottom ⟨c, hc⟩ (by simpa [List.mem_toFinset] using h))
      (fun hd ↦ t.match_top ⟨_, hd⟩ ⟨c, hc⟩ (Prod.ext rfl (by dsimp; omega)))⟩

private lemma isConnectedPlaced_iff {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    {sharpΘ : Θ} {sharpS : S} {cells : List (ℤ × ℤ)}
    {placed : List ((ℤ × ℤ) × WangTile Θ S)}
    (hnd : (placed.map Prod.fst).Nodup)
    (hcov : ∀ x, x ∈ cells.toFinset ↔ x ∈ placed.map Prod.fst)
    (t : RegionWangTiling Θ S cells.toFinset sharpΘ sharpS)
    (hagree : ∀ p ∈ placed, ∀ hp : p.1 ∈ cells.toFinset, t.tile ⟨p.1, hp⟩ = p.2) :
    isConnectedPlaced sharpΘ sharpS placed = true ↔ (glueGraph t).Connected := by
  classical
  cases placed with
  | nil =>
    simp only [isConnectedPlaced, Bool.false_eq_true, false_iff]
    intro hconn; obtain ⟨x⟩ := hconn.nonempty
    have := (hcov x.1).mp x.2; simp at this
  | cons p0 rest =>
    let placed := p0 :: rest
    let step := reachStep sharpΘ sharpS placed
    let vis (k : ℕ) := step^[k] [p0]
    have hstep_sub : ∀ vs : List ((ℤ × ℤ) × WangTile Θ S),
        (vs.map Prod.fst).Nodup → (∀ q ∈ vs, q ∈ placed) →
        ((step vs).map Prod.fst).Nodup ∧ (∀ q ∈ step vs, q ∈ placed) := by
      intro vs Hnd Hsub
      rw [show step vs = vs ++ _ from rfl, List.map_append]
      refine ⟨List.nodup_append.mpr ⟨Hnd, hnd.sublist (List.filter_sublist.map Prod.fst),
          fun a ha b hb hab ↦ ?_⟩,
        fun q hq ↦ (List.mem_append.mp hq).elim (Hsub q) fun h ↦ (List.mem_filter.mp h).1⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      have hf := (List.mem_filter.mp hp).2
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hf
      obtain ⟨q, hq, hqa⟩ := List.mem_map.mp ha; exact hf.1 q hq (hqa.trans hab)
    have hiter : ∀ k : ℕ, ((vis k).map Prod.fst).Nodup ∧ (∀ q ∈ vis k, q ∈ placed) ∧
        (∀ q ∈ vis k, ∃ hq : q.1 ∈ cells.toFinset,
          (glueGraph t).Reachable ⟨p0.1, (hcov p0.1).mpr (by simp)⟩ ⟨q.1, hq⟩) := by
      intro k; induction k with
      | zero =>
        refine ⟨by simp [vis], fun q hq ↦ by
            rw [show vis 0 = [p0] from rfl, List.mem_singleton] at hq
            rw [hq]; exact List.mem_cons_self,
          fun q hq ↦ by
            rw [show vis 0 = [p0] from rfl, List.mem_singleton] at hq; rw [hq]
            exact ⟨(hcov p0.1).mpr (by simp), SimpleGraph.Reachable.refl _⟩⟩
      | succ k ih =>
        rw [show vis (k + 1) = step (vis k) from Function.iterate_succ_apply' step k [p0]]
        obtain ⟨hnd_k, hsub_k, hreach_k⟩ := ih
        obtain ⟨hnd_s, hsub_s⟩ := hstep_sub _ hnd_k hsub_k
        refine ⟨hnd_s, hsub_s, fun q hq ↦ ?_⟩
        rcases List.mem_append.mp hq with hq | hq
        · exact hreach_k q hq
        · obtain ⟨hq_pl, hfilt⟩ := List.mem_filter.mp hq
          simp only [Bool.and_eq_true, List.any_eq_true] at hfilt
          obtain ⟨u, hu_vis, hadj⟩ := hfilt.2
          obtain ⟨hu_mem, hu_reach⟩ := hreach_k u hu_vis
          have hq_mem : q.1 ∈ cells.toFinset :=
            (hcov q.1).mpr (List.mem_map.mpr ⟨q, hq_pl, rfl⟩)
          refine ⟨hq_mem, hu_reach.trans (SimpleGraph.Adj.reachable ?_)⟩
          rw [glueGraph_adj, hagree u (hsub_k u hu_vis) hu_mem, hagree q hq_pl hq_mem]
          simp only [adjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj
          tauto
    let visN := vis placed.length
    have hvisN_nd := (hiter placed.length).1
    have hvisN_sub := (hiter placed.length).2.1
    have hvisN_reach := (hiter placed.length).2.2
    have hsub_fin : ∀ L₁ L₂ : List ((ℤ × ℤ) × WangTile Θ S), (∀ q ∈ L₁, q ∈ L₂) →
        (L₁.map Prod.fst).toFinset ⊆ (L₂.map Prod.fst).toFinset := fun L₁ L₂ h x hx ↦ by
      rw [List.mem_toFinset] at hx ⊢; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨q, h q hq, rfl⟩
    have hlen_le : ∀ k : ℕ, (vis k).length ≤ placed.length := fun k ↦ by
      have hcard := Finset.card_le_card (hsub_fin (vis k) placed (hiter k).2.1)
      rwa [List.toFinset_card_of_nodup (hiter k).1, List.toFinset_card_of_nodup hnd,
        List.length_map, List.length_map] at hcard
    have hclosed : ∀ u ∈ visN, ∀ q ∈ placed, adjBool sharpΘ sharpS u q = true → q ∈ visN := by
      by_contra hnot; push Not at hnot; obtain ⟨u₀, hu₀, q₀, hq₀, hadj₀, hq₀_not⟩ := hnot
      have hstrict : ∀ k < placed.length, (vis k).length + 1 ≤ (vis (k + 1)).length := by
        intro k hk
        dsimp only [vis]; rw [Function.iterate_succ_apply' step k [p0]]
        change (vis k).length + 1 ≤ (step (vis k)).length
        rw [show step (vis k) = vis k ++ _ from rfl, List.length_append]
        have hmono : ∀ a b : ℕ, a ≤ b → ∀ v ∈ vis a, v ∈ vis b := fun a b hab ↦ by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          induction d with | zero => intro _ h; exact h | succ d ihd =>
            intro v hv
            rw [show vis (a + (d + 1)) = step (vis (a + d)) from
              Function.iterate_succ_apply' step (a + d) [p0]]
            exact List.mem_append_left _ (ihd (Nat.le_add_right a d) v hv)
        have hex : ∃ q ∈ placed, (!(List.any (vis k) fun v ↦ decide (v.1 = q.1)) &&
            List.any (vis k) (fun v ↦ adjBool sharpΘ sharpS v q)) = true := by
          by_contra hnone
          have hstep_eq : step (vis k) = vis k := by
            have hf0 : (placed.filter fun p ↦ !(List.any (vis k) fun v ↦ decide (v.1 = p.1)) &&
                List.any (vis k) (fun v ↦ adjBool sharpΘ sharpS v p)) = [] :=
              List.filter_eq_nil_iff.mpr fun p hp ht ↦ hnone ⟨p, hp, ht⟩
            change vis k ++ _ = vis k; rw [hf0, List.append_nil]
          have hfix : ∀ d : ℕ, vis (k + d) = vis k := fun d ↦ by
            induction d with | zero => rfl | succ d ihd =>
              rw [show vis (k + (d + 1)) = step (vis (k + d)) from
                Function.iterate_succ_apply' step (k + d) [p0], ihd]; exact hstep_eq
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hk)
          have hvisN_eq : visN = vis k := by dsimp [visN]; rw [hd, hfix d]
          exact hnone ⟨q₀, hq₀, by
            simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.any_eq_true,
              decide_eq_true_eq]
            exact ⟨fun v hv hveq ↦ hq₀_not (eq_of_mem_of_fst_nodup hnd ((hiter k).2.1 v hv) hq₀
              hveq ▸ hmono k placed.length (Nat.le_of_lt hk) v hv), ⟨u₀, hvisN_eq ▸ hu₀, hadj₀⟩⟩⟩
        obtain ⟨q, hq_pl, hq_f⟩ := hex
        have hpos : 0 < (placed.filter fun p ↦ !(List.any (vis k) fun v ↦ decide (v.1 = p.1)) &&
            List.any (vis k) (fun v ↦ adjBool sharpΘ sharpS v p)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hq_pl, hq_f⟩)
        omega
      have hgrow : ∀ k ≤ placed.length, 1 + k ≤ (vis k).length := fun k hk ↦ by
        induction k with | zero => simp [vis] | succ k ih =>
          exact Nat.le_trans (Nat.succ_le_succ (ih (Nat.le_of_lt hk))) (hstrict k hk)
      have hbad := hgrow placed.length le_rfl; have hle := hlen_le placed.length; omega
    have heq_len_iff : visN.length = placed.length ↔ ∀ q ∈ placed, q ∈ visN := by
      constructor
      · intro hlen q hq
        have hcard : (visN.map Prod.fst).toFinset.card = (placed.map Prod.fst).toFinset.card := by
          rw [List.toFinset_card_of_nodup hvisN_nd, List.toFinset_card_of_nodup hnd,
            List.length_map, List.length_map, hlen]
        have hq1 : q.1 ∈ (visN.map Prod.fst).toFinset := by
          rw [Finset.eq_of_subset_of_card_le (hsub_fin visN placed hvisN_sub) (le_of_eq hcard.symm),
            List.mem_toFinset]
          exact List.mem_map.mpr ⟨q, hq, rfl⟩
        obtain ⟨v, hv, hvq⟩ := List.mem_map.mp (List.mem_toFinset.mp hq1)
        exact eq_of_mem_of_fst_nodup hnd (hvisN_sub v hv) hq hvq ▸ hv
      · intro hall
        have hle1 := Finset.card_le_card (hsub_fin placed visN hall)
        rw [List.toFinset_card_of_nodup hvisN_nd, List.toFinset_card_of_nodup hnd,
          List.length_map, List.length_map] at hle1
        exact le_antisymm (hlen_le placed.length) hle1
    rw [show (isConnectedPlaced sharpΘ sharpS (p0 :: rest) = true) ↔ visN.length =
      (p0 :: rest).length from by simp only [isConnectedPlaced, visN, vis, step, placed,
        decide_eq_true_eq], heq_len_iff]
    constructor
    · intro hall
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨p0.1, (hcov p0.1).mpr (by simp)⟩, fun b ↦ ?_⟩
      obtain ⟨q, hq_pl, hqb⟩ := List.mem_map.mp ((hcov b.1).mp b.2)
      obtain ⟨hq_mem, hreach⟩ := hvisN_reach q (hall q hq_pl)
      rw [show b = ⟨q.1, hq_mem⟩ from Subtype.ext hqb.symm]; exact hreach
    · intro hconn q hq_pl
      let S0 : Finset (ℤ × ℤ) := (visN.map Prod.fst).toFinset
      have hS0_sub : S0 ⊆ cells.toFinset := fun x hx ↦ by
        rw [List.mem_toFinset] at hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        exact (hcov v.1).mpr (List.mem_map.mpr ⟨v, hvisN_sub v hv, rfl⟩)
      have hS0_ne : S0.Nonempty := ⟨p0.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p0, by
        have : ∀ k : ℕ, p0 ∈ vis k := fun k ↦ by
          induction k with | zero => simp [vis] | succ k ih =>
            rw [show vis (k + 1) = step (vis k) from Function.iterate_succ_apply' step k [p0]]
            exact List.mem_append_left _ ih
        exact this placed.length, rfl⟩)⟩
      let hirred : IrreducibleWangTiling Θ S cells.toFinset sharpΘ sharpS :=
        ⟨t, ⟨p0.1, (hcov p0.1).mpr (by simp)⟩, hconn⟩
      have hP_eq : cells.toFinset = S0 :=
        eq_of_closed_glueGraph hirred hS0_sub hS0_ne fun u w hu hadj ↦ by
          rw [List.mem_toFinset] at hu; obtain ⟨u', hu'_vis, hu'eq⟩ := List.mem_map.mp hu
          obtain ⟨w', hw'_pl, hw'eq⟩ := List.mem_map.mp ((hcov w.1).mp w.2)
          have hu'_pl := hvisN_sub u' hu'_vis
          have hu_t : t.tile u = u'.2 := (Subtype.ext hu'eq.symm : u = ⟨u'.1, (hcov u'.1).mpr
            (List.mem_map.mpr ⟨u', hu'_pl, rfl⟩)⟩) ▸ hagree u' hu'_pl _
          have hw_t : t.tile w = w'.2 := (Subtype.ext hw'eq.symm : w = ⟨w'.1, (hcov w'.1).mpr
            (List.mem_map.mpr ⟨w', hw'_pl, rfl⟩)⟩) ▸ hagree w' hw'_pl _
          have hadj_b : adjBool sharpΘ sharpS u' w' = true := by
            rw [glueGraph_adj, hu_t, hw_t, ← hu'eq, ← hw'eq] at hadj
            simp only [adjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; tauto
          exact List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨w', hclosed u' hu'_vis w' hw'_pl hadj_b, hw'eq⟩)
      have hq_S0 : q.1 ∈ S0 := hP_eq ▸ (hcov q.1).mpr (List.mem_map.mpr ⟨q, hq_pl, rfl⟩)
      obtain ⟨v, hv_vis, hvq⟩ := List.mem_map.mp (List.mem_toFinset.mp hq_S0)
      exact eq_of_mem_of_fst_nodup hnd (hvisN_sub v hv_vis) hq_pl hvq ▸ hv_vis

private lemma foldl_add_eq_sum {α : Type*} (L : List α) (f : α → ℤ) (init : ℤ) :
    L.foldl (fun acc x ↦ acc + f x) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a as ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

private lemma sigma_subtype_ext {α β : Type*} {Q : α → β → Prop}
    {x y : Σ a : α, { b : β // Q a b }} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨a, ⟨b, hb⟩⟩; rcases y with ⟨a', ⟨b', hb'⟩⟩
  dsimp at h1 h2; subst h1; subst h2; rfl

private lemma evalAux_eq {Θ S : Type*} [Fintype Θ] [Fintype S] [DecidableEq Θ] [DecidableEq S]
    (sharpΘ : Θ) (sharpS : S) (cells : List (ℤ × ℤ))
    (tiles : List (WangTile Θ S × ℤ)) (htiles : (tiles.map Prod.fst).Nodup)
    (rem : List (ℤ × ℤ)) (placed : List ((ℤ × ℤ) × WangTile Θ S))
    (hrem_nd : rem.Nodup) (hdisj : ∀ x, x ∈ rem → x ∉ placed.map Prod.fst)
    (hsub : ∀ x, x ∈ rem → x ∈ cells)
    (hcov : ∀ x, x ∈ cells ↔ x ∈ rem ∨ x ∈ placed.map Prod.fst)
    (hvalid : PlacedValid sharpΘ sharpS cells placed)
    (hplaced_tiles : ∀ p ∈ placed, p.2 ∈ tiles.map Prod.fst) :
    evalAux sharpΘ sharpS cells tiles rem placed =
      ∑ t : { t : IrreducibleWangTiling Θ S cells.toFinset sharpΘ sharpS //
          (∀ u, t.1.tile u ∈ tiles.map Prod.fst) ∧
          (∀ p ∈ placed, ∀ hp : p.1 ∈ cells.toFinset, t.1.tile ⟨p.1, hp⟩ = p.2) },
        ∏ x ∈ rem.toFinset.attach,
          tileSetOfList tiles
            (t.1.1.tile ⟨x.1, List.mem_toFinset.mpr (hsub x.1 (List.mem_toFinset.mp x.2))⟩) := by
  classical
  induction rem generalizing placed with
  | nil =>
    rw [evalAux]
    have hcov_pl : ∀ x, x ∈ cells.toFinset ↔ x ∈ placed.map Prod.fst := fun x ↦ by
      rw [List.mem_toFinset, hcov x]; simp
    have hplaced_tiling : ∃ t0 : RegionWangTiling Θ S cells.toFinset sharpΘ sharpS,
        ∀ p ∈ placed, ∀ hp : p.1 ∈ cells.toFinset, t0.tile ⟨p.1, hp⟩ = p.2 := by
      let getTile (x : cells.toFinset) : WangTile Θ S :=
        match placed.find? (fun p ↦ decide (p.1 = x.1)) with
        | some (_, tw) => tw | none => ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩
      have hget : ∀ p ∈ placed, ∀ hp : p.1 ∈ cells.toFinset, getTile ⟨p.1, hp⟩ = p.2 :=
        fun p hp hp' ↦ by dsimp [getTile]; rw [find?_eq_some_of_mem_of_nodup hvalid.1 hp]
      have hmem_pl : ∀ x : cells.toFinset, ∃ p ∈ placed, p.1 = x.1 ∧ getTile x = p.2 := fun x ↦ by
        obtain ⟨p, hp, hpx⟩ := List.mem_map.mp ((hcov_pl x.1).mp x.2)
        have hx : x = ⟨p.1, List.mem_toFinset.mpr (hvalid.2.1 p hp)⟩ := Subtype.ext hpx.symm
        exact ⟨p, hp, hpx, by rw [hx]; exact hget p hp _⟩
      refine ⟨{
        tile := getTile
        match_right := fun p q hq ↦ by
          obtain ⟨_, hp', hp1, hp2⟩ := hmem_pl p
          obtain ⟨_, hq', hq1, hq2⟩ := hmem_pl q
          rw [hp2, hq2]; exact hvalid.2.2.2.2.2.2.1 _ hp' _ hq' (by rw [hp1, hq1, hq])
        match_top := fun p q hq ↦ by
          obtain ⟨_, hp', hp1, hp2⟩ := hmem_pl p
          obtain ⟨_, hq', hq1, hq2⟩ := hmem_pl q
          rw [hp2, hq2]; exact hvalid.2.2.2.2.2.2.2 _ hp' _ hq' (by rw [hp1, hq1, hq])
        bdry_left := fun p hp ↦ by
          obtain ⟨_, hp', hp1, hp2⟩ := hmem_pl p
          rw [hp2]; exact hvalid.2.2.1 _ hp' (by simpa [hp1, List.mem_toFinset] using hp)
        bdry_right := fun p hp ↦ by
          obtain ⟨_, hp', hp1, hp2⟩ := hmem_pl p
          rw [hp2]; exact hvalid.2.2.2.1 _ hp' (by simpa [hp1, List.mem_toFinset] using hp)
        bdry_top := fun p hp ↦ by
          obtain ⟨_, hp', hp1, hp2⟩ := hmem_pl p
          rw [hp2]; exact hvalid.2.2.2.2.1 _ hp' (by simpa [hp1, List.mem_toFinset] using hp)
        bdry_bottom := fun p hp ↦ by
          obtain ⟨_, hp', hp1, hp2⟩ := hmem_pl p
          rw [hp2]; exact hvalid.2.2.2.2.2.1 _ hp' (by simpa [hp1, List.mem_toFinset] using hp) },
        hget⟩
    obtain ⟨t0, ht0_agree⟩ := hplaced_tiling
    have ht_eq0 : ∀ t : RegionWangTiling Θ S cells.toFinset sharpΘ sharpS,
        (∀ p ∈ placed, ∀ hp : p.1 ∈ cells.toFinset, t.tile ⟨p.1, hp⟩ = p.2) → t = t0 := by
      intro t ht_agree; apply RegionWangTiling.ext; funext u
      obtain ⟨p, hp, hpu⟩ := List.mem_map.mp ((hcov_pl u.1).mp u.2)
      have hu : u = ⟨p.1, List.mem_toFinset.mpr (hvalid.2.1 p hp)⟩ := Subtype.ext hpu.symm
      rw [hu, ht_agree p hp _, ht0_agree p hp _]
    simp_rw [show ∀ t : { t : IrreducibleWangTiling Θ S cells.toFinset sharpΘ sharpS //
        (∀ u, t.1.tile u ∈ tiles.map Prod.fst) ∧
        (∀ p ∈ placed, ∀ hp : p.1 ∈ cells.toFinset, t.1.tile ⟨p.1, hp⟩ = p.2) },
        (∏ x ∈ ([] : List (ℤ × ℤ)).toFinset.attach, tileSetOfList tiles (t.1.1.tile ⟨x.1,
          List.mem_toFinset.mpr (hsub x.1 (List.mem_toFinset.mp x.2))⟩)) = 1 from fun _ ↦ by simp]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    by_cases hconn : isConnectedPlaced sharpΘ sharpS placed = true
    · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hconn)]
      have hconn_t0 := (isConnectedPlaced_iff hvalid.1 hcov_pl t0 ht0_agree).mp hconn
      have hall_in : ∀ u : cells.toFinset, t0.tile u ∈ tiles.map Prod.fst := fun u ↦ by
        obtain ⟨p, hp, hpu⟩ := List.mem_map.mp ((hcov_pl u.1).mp u.2)
        rw [show u = ⟨p.1, List.mem_toFinset.mpr (hvalid.2.1 p hp)⟩ from Subtype.ext hpu.symm,
          ht0_agree p hp _]; exact hplaced_tiles p hp
      have hne_P : cells.toFinset.Nonempty := by obtain ⟨x⟩ := hconn_t0.nonempty; exact ⟨x.1, x.2⟩
      have huniq : Fintype.card { t : IrreducibleWangTiling Θ S cells.toFinset sharpΘ sharpS //
          (∀ u, t.1.tile u ∈ tiles.map Prod.fst) ∧
          (∀ p ∈ placed, ∀ hp : p.1 ∈ cells.toFinset, t.1.tile ⟨p.1, hp⟩ = p.2) } = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨⟨t0, hne_P, hconn_t0⟩, hall_in, ht0_agree⟩,
          fun ⟨_, _, ht_a⟩ ↦ Subtype.ext (Subtype.ext (ht_eq0 _ ht_a))⟩
      exact_mod_cast huniq.symm
    · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hconn hp)]
      have hnc := mt (isConnectedPlaced_iff hvalid.1 hcov_pl t0 ht0_agree).mpr hconn
      have hemp : IsEmpty { t : IrreducibleWangTiling Θ S cells.toFinset sharpΘ sharpS //
          (∀ u, t.1.tile u ∈ tiles.map Prod.fst) ∧
          (∀ p ∈ placed, ∀ hp : p.1 ∈ cells.toFinset, t.1.tile ⟨p.1, hp⟩ = p.2) } :=
        ⟨fun ⟨t, _, ht_a⟩ ↦ hnc (ht_eq0 t.1 ht_a ▸ t.2.2)⟩
      exact_mod_cast Fintype.card_eq_zero.symm
  | cons c cs ih =>
    rw [evalAux, foldl_add_eq_sum, zero_add]
    obtain ⟨hc_not_cs, hcs_nd⟩ := List.nodup_cons.mp hrem_nd
    have hc_cells : c ∈ cells := hsub c List.mem_cons_self
    have hc_not_pl : c ∉ placed.map Prod.fst := hdisj c List.mem_cons_self
    have hcs_sub : ∀ x, x ∈ cs → x ∈ cells := fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)
    let filt := tiles.filter fun p ↦ matchCell sharpΘ sharpS cells placed c p.1
    rw [show tiles.filter (fun p ↦
        matchOpt (dirReq sharpΘ WangTile.right cells placed (c.1 - 1, c.2)) p.1.left &&
        matchOpt (dirReq sharpΘ WangTile.left cells placed (c.1 + 1, c.2)) p.1.right &&
        matchOpt (dirReq sharpS WangTile.bottom cells placed (c.1, c.2 + 1)) p.1.top &&
        matchOpt (dirReq sharpS WangTile.top cells placed (c.1, c.2 - 1)) p.1.bottom) = filt
      from rfl]
    have hfilt_nd : filt.Nodup := (List.Nodup.of_map Prod.fst htiles).sublist List.filter_sublist
    rw [← List.sum_toFinset _ hfilt_nd, ← Finset.sum_coe_sort filt.toFinset]
    have hfilt_fst_inj : ∀ p q : filt.toFinset, p.1.1 = q.1.1 → p = q := fun p q heq ↦
      Subtype.ext (eq_of_mem_of_fst_nodup htiles (List.mem_filter.mp (List.mem_toFinset.mp p.2)).1
        (List.mem_filter.mp (List.mem_toFinset.mp q.2)).1 heq)
    let SubPlaced := { t : IrreducibleWangTiling Θ S cells.toFinset sharpΘ sharpS //
      (∀ u, t.1.tile u ∈ tiles.map Prod.fst) ∧
      (∀ p ∈ placed, ∀ hp : p.1 ∈ cells.toFinset, t.1.tile ⟨p.1, hp⟩ = p.2) }
    let SubCons (p : filt.toFinset) :=
      { t : IrreducibleWangTiling Θ S cells.toFinset sharpΘ sharpS //
        (∀ u, t.1.tile u ∈ tiles.map Prod.fst) ∧
        (∀ q ∈ (c, p.1.1) :: placed, ∀ hq : q.1 ∈ cells.toFinset, t.1.tile ⟨q.1, hq⟩ = q.2) }
    have hmem_filt_of : ∀ t : SubPlaced,
        ∃ p : filt.toFinset, p.1.1 = t.1.1.tile ⟨c, List.mem_toFinset.mpr hc_cells⟩ := fun t ↦ by
      obtain ⟨p, hp_tiles, hp1⟩ := List.mem_map.mp (t.2.1 ⟨c, List.mem_toFinset.mpr hc_cells⟩)
      have hm := matchCell_of_tiling t.1.1 t.2.2 (List.mem_toFinset.mpr hc_cells)
      rw [← hp1] at hm
      exact ⟨⟨p, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hp_tiles, hm⟩)⟩, hp1⟩
    let equivSigma : SubPlaced ≃ Σ p : filt.toFinset, SubCons p :=
      { toFun := fun t ↦ ⟨(hmem_filt_of t).choose, ⟨t.1, t.2.1, fun q hq hqc ↦
          (List.mem_cons.mp hq).elim (fun h ↦ h ▸ (hmem_filt_of t).choose_spec.symm)
            fun h ↦ t.2.2 q h hqc⟩⟩
        invFun := fun ⟨_, t⟩ ↦ ⟨t.1, t.2.1, fun q hq hqc ↦ t.2.2 q (List.mem_cons_of_mem _ hq) hqc⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨p, t⟩ ↦ sigma_subtype_ext (hfilt_fst_inj _ _ (by
          have hp1 := (hmem_filt_of ⟨t.1, t.2.1, fun q hq ↦
            t.2.2 q (List.mem_cons_of_mem _ hq)⟩).choose_spec
          have ht_c := t.2.2 (c, p.1.1) List.mem_cons_self (List.mem_toFinset.mpr hc_cells)
          dsimp at hp1 ht_c ⊢; rw [hp1, ht_c])) rfl }
    rw [← equivSigma.symm.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp_filt := List.mem_filter.mp (List.mem_toFinset.mp p.2)
    have hcs_disj' : ∀ x ∈ cs, x ∉ ((c, p.1.1) :: placed).map Prod.fst := fun x hx hxp ↦ by
      rw [List.map_cons, List.mem_cons] at hxp
      exact hxp.elim (fun h ↦ hc_not_cs (by dsimp only at h; exact h ▸ hx))
        (hdisj x (List.mem_cons_of_mem _ hx))
    have hcov' : ∀ x, x ∈ cells ↔ x ∈ cs ∨ x ∈ ((c, p.1.1) :: placed).map Prod.fst := fun x ↦ by
      rw [hcov x, List.mem_cons, List.map_cons, List.mem_cons]; tauto
    have hplaced_tiles' : ∀ q ∈ (c, p.1.1) :: placed, q.2 ∈ tiles.map Prod.fst := fun q hq ↦
      (List.mem_cons.mp hq).elim (fun h ↦ h ▸ List.mem_map.mpr ⟨p.1, hp_filt.1, rfl⟩)
        (hplaced_tiles q)
    rw [ih ((c, p.1.1) :: placed) hcs_nd hcs_disj' hcs_sub hcov'
      (placedValid_cons hvalid hc_cells hc_not_pl hp_filt.2) hplaced_tiles', Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    let g (x : ℤ × ℤ) : ℤ :=
      if hx : x ∈ cells.toFinset then tileSetOfList tiles (t.1.1.tile ⟨x, hx⟩) else 1
    have hprod_eq : ∀ (L : List (ℤ × ℤ)) (hL : ∀ x ∈ L, x ∈ cells),
        (∏ x ∈ L.toFinset.attach, tileSetOfList tiles
          (t.1.1.tile ⟨x.1, List.mem_toFinset.mpr (hL x.1 (List.mem_toFinset.mp x.2))⟩)) =
        ∏ x ∈ L.toFinset, g x := fun L hL ↦ by
      rw [← Finset.prod_attach L.toFinset g]
      exact Finset.prod_congr rfl fun x _ ↦ by
        dsimp only [g]
        rw [dite_eq_left (List.mem_toFinset.mpr (hL x.1 (List.mem_toFinset.mp x.2)))]
    change _ = ∏ x ∈ (c :: cs).toFinset.attach, tileSetOfList tiles
      (t.1.1.tile ⟨x.1, List.mem_toFinset.mpr (hsub x.1 (List.mem_toFinset.mp x.2))⟩)
    rw [hprod_eq cs hcs_sub, hprod_eq (c :: cs) hsub, List.toFinset_cons,
      Finset.prod_insert (show c ∉ cs.toFinset by simpa [List.mem_toFinset] using hc_not_cs),
      (tileSetOfList_eq_snd_of_mem htiles hp_filt.1).symm,
      show g c = tileSetOfList tiles (t.1.1.tile ⟨c, List.mem_toFinset.mpr hc_cells⟩) from
        dite_eq_left (List.mem_toFinset.mpr hc_cells),
      t.2.2 (c, p.1.1) List.mem_cons_self (List.mem_toFinset.mpr hc_cells)]

private theorem evalIrreducibleSum_eq_irreducibleWangSum {Θ S : Type*} [Fintype Θ] [Fintype S]
    [DecidableEq Θ] [DecidableEq S] (sharpΘ : Θ) (sharpS : S) (cells : List (ℤ × ℤ))
    (hcells : cells.Nodup) (tiles : List (WangTile Θ S × ℤ))
    (htiles : (tiles.map Prod.fst).Nodup) :
    evalIrreducibleSum sharpΘ sharpS cells tiles =
      irreducibleWangSum cells.toFinset sharpΘ sharpS (tileSetOfList tiles) := by
  classical
  have heq := evalAux_eq sharpΘ sharpS cells tiles htiles cells [] hcells (by simp) (fun _ h ↦ h)
    (fun _ ↦ by simp)
    ⟨List.nodup_nil, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ (by simp)
  rw [evalIrreducibleSum, heq, irreducibleWangSum_def]
  let P := cells.toFinset; let T := tileSetOfList tiles
  rw [show (∑ t : IrreducibleWangTiling Θ S P sharpΘ sharpS, t.1.weight T) =
      ∑ t ∈ Finset.univ.filter (fun t : IrreducibleWangTiling Θ S P sharpΘ sharpS ↦
        ∀ u, t.1.tile u ∈ tiles.map Prod.fst), t.1.weight T from by
    symm; refine Finset.sum_filter_of_ne fun t _ hw ↦ ?_
    by_contra hn; push Not at hn; obtain ⟨u, hu⟩ := hn; rw [RegionWangTiling.weight_def] at hw
    exact hw (Finset.prod_eq_zero (Finset.mem_univ u) (tileSetOfList_eq_zero_of_notMem hu))]
  let SubT := { t : IrreducibleWangTiling Θ S P sharpΘ sharpS //
    (∀ u, t.1.tile u ∈ tiles.map Prod.fst) ∧
    (∀ p ∈ ([] : List ((ℤ × ℤ) × WangTile Θ S)), ∀ hp : p.1 ∈ P, t.1.tile ⟨p.1, hp⟩ = p.2) }
  rw [show (∑ t ∈ Finset.univ.filter (fun t : IrreducibleWangTiling Θ S P sharpΘ sharpS ↦
        ∀ u, t.1.tile u ∈ tiles.map Prod.fst), t.1.weight T) = ∑ t : SubT, t.1.1.weight T from by
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_bij (fun t _ ↦ ⟨t.1, (Finset.mem_filter.mp t.2).2, by simp⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a b _ _ h ↦ Subtype.ext (congrArg (fun x : SubT ↦ x.1) h))
      (fun b _ ↦ ⟨⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2.1⟩⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [RegionWangTiling.weight_def, ← Finset.univ_eq_attach]

private theorem isWeightedWangDecomposition_of_fixedList {Θ S : Type*} [Fintype Θ] [Fintype S]
    [DecidableEq Θ] [DecidableEq S] (sharpΘ : Θ) (sharpS : S)
    (tiles : List (WangTile Θ S × ℤ)) (htiles : (tiles.map Prod.fst).Nodup)
    (M : Set (Finset (ℤ × ℤ))) (n : ℕ)
    (hCardM : ∀ Q ∈ M, Q.card = n) (hPolyM : ∀ Q ∈ M, IsPolyomino Q)
    (hComplete : ∀ N : Finset (ℤ × ℤ), IsNOmino n N → ∃ Q ∈ M, RotCongruent Q N)
    (fixedLists : List (List (ℤ × ℤ)))
    (hCover : ∀ N : Finset (ℤ × ℤ), IsNOmino n N → normalizePoly N = N →
      ∃ L ∈ fixedLists, L.toFinset = N)
    (hEval : fixedLists.all (fun L ↦
      decide L.Nodup && decide (evalIrreducibleSum sharpΘ sharpS L tiles = 1)) = true)
    (hSize : ∀ (P : Finset (ℤ × ℤ)) (t : IrreducibleWangTiling Θ S P sharpΘ sharpS),
      (∀ u : P, t.1.tile u ∈ tiles.map Prod.fst) → P.card = n) :
    IsWeightedWangDecomposition sharpΘ sharpS (tileSetOfList tiles) M := by
  classical
  refine isWeightedWangDecomposition_of_normalized fun N _ hNnorm ↦ ?_
  by_cases hcard : N.card = n
  · by_cases hpoly : IsPolyomino N
    · have hN_nom : IsNOmino n N := ⟨hpoly, hcard⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (hComplete N hN_nom))]
      obtain ⟨L, hL_mem, hLN⟩ := hCover N hN_nom hNnorm
      have hL_prop := List.all_eq_true.mp hEval L hL_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hL_prop
      rw [← hLN, ← evalIrreducibleSum_eq_irreducibleWangSum sharpΘ sharpS L hL_prop.1 tiles htiles]
      exact hL_prop.2
    · have hnM : ¬ ∃ Q ∈ M, RotCongruent Q N := fun ⟨Q, hQM, hQN⟩ ↦
        hpoly (hQN.isPolyomino_iff.mp (hPolyM Q hQM))
      rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hnM hp), irreducibleWangSum_def]
      exact @Fintype.sum_empty _ _ _ _ ⟨fun t ↦ hpoly t.isPolyomino⟩ _
  · have hnM : ¬ ∃ Q ∈ M, RotCongruent Q N := fun ⟨Q, hQM, hQN⟩ ↦
      hcard (hQN.card_eq.symm.trans (hCardM Q hQM))
    rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hnM hp), irreducibleWangSum_def]
    refine Finset.sum_eq_zero fun t _ ↦ ?_; by_contra hw
    exact hcard (hSize N t fun u ↦ by
      by_contra hnot; rw [RegionWangTiling.weight_def] at hw
      exact hw (Finset.prod_eq_zero (Finset.mem_univ u) (tileSetOfList_eq_zero_of_notMem hnot)))

private lemma exists_mem_fixedLists {n : ℕ} (rawLists fixedLists : List (List (ℤ × ℤ)))
    (hcover : ∀ T ∈ rawLists, ∀ L ∈ normOrientList T, L ∈ fixedLists)
    {M : Set (Finset (ℤ × ℤ))} (hM : M = { P | P ∈ rawLists.map List.toFinset })
    (hComp : ∀ N : Finset (ℤ × ℤ), IsNOmino n N → ∃ Q ∈ M, RotCongruent Q N)
    {N : Finset (ℤ × ℤ)} (hN : IsNOmino n N) (hNnorm : normalizePoly N = N) :
    ∃ L ∈ fixedLists, L.toFinset = N := by
  obtain ⟨Q, hQM, hQN⟩ := hComp N hN
  rw [hM, Set.mem_ofPred_eq, List.mem_map] at hQM; obtain ⟨T, hT, rfl⟩ := hQM
  rw [rotCongruent_iff_mem_rotOrientations, hNnorm, ← toFinset_normOrientList T,
    Finset.mem_image] at hQN
  obtain ⟨L, hLT, hLN⟩ := hQN
  exact ⟨L, hcover T hT L (List.mem_toFinset.mp hLT), hLN⟩

end Evaluator

/-! ### Subsection 4.3: Signed `ℤ`-Wang Decomposition of Tetrominoes and Erratum 6 -/

section Tetrominoes

/-- Vertical edge alphabet (`σ = 4`) for the repaired tetromino `ℤ`-Wang decomposition. -/
inductive TetV : Type
  | sharp | v1 | v2 | v3
  deriving DecidableEq

/-- Canonical finite enumeration of `TetV`. -/
instance instFintypeTetV : Fintype TetV :=
  ⟨⟨([.sharp, .v1, .v2, .v3] : List TetV), by decide⟩, fun x ↦ by cases x <;> simp⟩

/-- Horizontal edge alphabet (`θ = 7`) for the repaired tetromino `ℤ`-Wang decomposition. -/
inductive TetH : Type
  | sharp | r1 | l1 | r2 | r2p | l2 | r3
  deriving DecidableEq

/-- Canonical finite enumeration of `TetH`. -/
instance instFintypeTetH : Fintype TetH :=
  ⟨⟨([.sharp, .r1, .l1, .r2, .r2p, .l2, .r3] : List TetH), by decide⟩,
    fun x ↦ by cases x <;> simp⟩

/-- The `25` nonzero weighted tiles (`24` of weight `+1`, one of weight `-1`) for the repaired
tetromino signed `ℤ`-Wang decomposition (Subsection 4.3, repaired from lines 1548–1558). -/
def tetTiles : List (WangTile TetH TetV × ℤ) :=
  [(⟨.sharp, .sharp, .v3, .sharp⟩, 1), (⟨.sharp, .sharp, .v2, .r1⟩, 1),
   (⟨.sharp, .sharp, .v1, .r2p⟩, 1), (⟨.sharp, .sharp, .sharp, .r3⟩, 1),
   (⟨.l2, .v3, .sharp, .sharp⟩, 1), (⟨.sharp, .v3, .v2, .sharp⟩, 1),
   (⟨.sharp, .v3, .sharp, .r2⟩, 1), (⟨.l1, .v3, .v1, .sharp⟩, 1),
   (⟨.l1, .v3, .sharp, .r1⟩, 1), (⟨.sharp, .v3, .v1, .r1⟩, 1),
   (⟨.r3, .sharp, .v2, .sharp⟩, 1), (⟨.r3, .sharp, .sharp, .r2⟩, 1),
   (⟨.r3, .sharp, .v1, .r1⟩, 1), (⟨.l1, .v2, .sharp, .sharp⟩, 1),
   (⟨.sharp, .v2, .v1, .sharp⟩, 1), (⟨.sharp, .v2, .sharp, .r1⟩, 1),
   (⟨.r2, .sharp, .sharp, .r1⟩, 1), (⟨.r2, .sharp, .v1, .sharp⟩, 1),
   (⟨.r2p, .sharp, .sharp, .r1⟩, 1), (⟨.r2p, .sharp, .v1, .sharp⟩, -1),
   (⟨.l1, .sharp, .sharp, .l2⟩, 1), (⟨.sharp, .sharp, .v1, .l2⟩, 1),
   (⟨.sharp, .v1, .sharp, .sharp⟩, 1), (⟨.r1, .sharp, .sharp, .sharp⟩, 1),
   (⟨.sharp, .sharp, .sharp, .l1⟩, 1)]

/-- Repaired signed `ℤ`-Wang tile set (`σ = 4, θ = 7`) for all `7` one-sided tetrominoes. -/
def tetWangSet : WangTileSet TetH TetV ℤ := tileSetOfList tetTiles
lemma tetWangSet_def : tetWangSet = tileSetOfList tetTiles := by rfl

private def tetHFlow : TetH → ℤ
  | .sharp => 0 | .r1 => 1 | .l1 => -1 | .r2 => 2 | .r2p => 2 | .l2 => -2 | .r3 => 3

private def tetVFlow : TetV → ℤ
  | .sharp => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3

private lemma tet_size_eq_four (P : Finset (ℤ × ℤ))
    (t : IrreducibleWangTiling TetH TetV P .sharp .sharp)
    (ht : ∀ u : P, t.1.tile u ∈ tetTiles.map Prod.fst) : P.card = 4 := by
  have hall : tetTiles.all (fun p ↦
      decide (inDeg tetHFlow tetVFlow p.1 = 0 ∧ netFlow tetHFlow tetVFlow p.1 = -3) ||
      decide (inDeg tetHFlow tetVFlow p.1 = 1 ∧ netFlow tetHFlow tetVFlow p.1 = 1)) = true := by
    decide
  refine card_eq_succ_of_flow_tree tetHFlow tetVFlow rfl rfl
    (fun θ h ↦ by cases θ <;> simp_all [tetHFlow])
    (fun s h ↦ by cases s <;> simp_all [tetVFlow]) t fun u ↦ ?_
  obtain ⟨p, hp, hpu⟩ := List.mem_map.mp (ht u)
  have hok := List.all_eq_true.mp hall p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
  rwa [← hpu]

private def tetRawLists : List (List (ℤ × ℤ)) :=
  [[(0, 2), (0, 1), (0, 0), (1, 0)], [(0, 0), (1, 0), (1, 1), (1, 2)],
   [(0, 0), (0, 1), (1, 1), (1, 2)], [(0, 2), (0, 1), (1, 1), (1, 0)],
   [(0, 0), (0, 2), (1, 1), (0, 1)], [(0, 0), (0, 1), (0, 2), (0, 3)],
   [(0, 0), (0, 1), (1, 0), (1, 1)]]

private def fixed4NormLists : List (List (ℤ × ℤ)) :=
  dedupFast (tetRawLists.flatMap normOrientList)

/-- **Subsection 4.3 Main Theorem**: `tetWangSet` is a signed `ℤ`-Wang decomposition of all
`7` one-sided tetrominoes (`tetrominoSet`). -/
theorem tetWangSet_isWeightedWangDecomposition :
    IsWeightedWangDecomposition TetH.sharp TetV.sharp tetWangSet tetrominoSet := by
  have hM : tetrominoSet = { P | P ∈ tetRawLists.map List.toFinset } := by
    rw [tetrominoSet_def]; rfl
  rw [tetWangSet_def]
  exact isWeightedWangDecomposition_of_fixedList TetH.sharp TetV.sharp tetTiles (by decide)
    tetrominoSet 4 (fun _ hQ ↦ (isNOmino_of_mem_tetrominoSet hQ).card_eq)
    (fun _ hQ ↦ (isNOmino_of_mem_tetrominoSet hQ).isPolyomino)
    (fun _ hN ↦ exists_mem_tetrominoSet_rotCongruent hN) fixed4NormLists
    (fun _ hN hnorm ↦ exists_mem_fixedLists tetRawLists fixed4NormLists
      (fun T hT L hL ↦ mem_dedupFast.mpr (List.mem_flatMap.mpr ⟨T, hT, hL⟩)) hM
      (fun _ h ↦ exists_mem_tetrominoSet_rotCongruent h) hN hnorm)
    (by decide) tet_size_eq_four

/-- Exact signed `ℤ`-Wang sum on any finite region `R` equals
`polyominoTilingCount tetrominoSet R`. -/
theorem regionWangSum_tetWangSet (R : Finset (ℤ × ℤ)) :
    regionWangSum R TetH.sharp TetV.sharp tetWangSet =
      (polyominoTilingCount tetrominoSet R : ℤ) :=
  tetWangSet_isWeightedWangDecomposition.regionWangSum_eq R

/-- Helicoid contraction across `rectRegion (l + 1) h` counts one-sided tetromino tilings. -/
theorem helicoidFold_rect_tetWangSet (l h : ℕ) :
    helicoidFold (helicoidInitialState (l := l + 1) TetH.sharp TetV.sharp)
        (rectHelicoidTileSets l h TetH.sharp tetWangSet) (TetH.sharp, fun _ ↦ TetV.sharp) =
      (polyominoTilingCount tetrominoSet (rectRegion (l + 1) h) : ℤ) :=
  helicoidFold_rect_eq_polyominoTilingCount tetWangSet_isWeightedWangDecomposition l h

/-- Printed horizontal edge alphabet (`θ = 6`) from lines 1548–1559 (missing `3>`). -/
inductive TetHPrinted : Type
  | sharp | r1 | l1 | r2 | r2p | l2
  deriving DecidableEq

/-- Canonical finite enumeration of `TetHPrinted`. -/
instance instFintypeTetHPrinted : Fintype TetHPrinted :=
  ⟨⟨([.sharp, .r1, .l1, .r2, .r2p, .l2] : List TetHPrinted), by decide⟩,
    fun x ↦ by cases x <;> simp⟩

/-- Printed vertical edge alphabet from lines 1548–1558, including the misprinted bottom `1>`
symbol (`r1Vert`) from `W(#,2,1>,#)`. -/
inductive TetVPrinted : Type
  | sharp | v1 | v2 | v3 | r1Vert
  deriving DecidableEq

/-- Canonical finite enumeration of `TetVPrinted`. -/
instance instFintypeTetVPrinted : Fintype TetVPrinted :=
  ⟨⟨([.sharp, .v1, .v2, .v3, .r1Vert] : List TetVPrinted), by decide⟩,
    fun x ↦ by cases x <;> simp⟩

/-- The `20` weighted tiles literally printed in Subsection 4.3 (lines 1548–1558). -/
def tetPrintedTiles : List (WangTile TetHPrinted TetVPrinted × ℤ) :=
  [(⟨.sharp, .sharp, .v3, .sharp⟩, 1), (⟨.sharp, .sharp, .v2, .r1⟩, 1),
   (⟨.sharp, .sharp, .v1, .r2p⟩, 1), (⟨.l2, .v3, .sharp, .sharp⟩, 1),
   (⟨.sharp, .v3, .v2, .sharp⟩, 1), (⟨.sharp, .v3, .sharp, .r2⟩, 1),
   (⟨.l1, .v3, .v1, .sharp⟩, 1), (⟨.l1, .v3, .sharp, .r1⟩, 1),
   (⟨.sharp, .v3, .v1, .r1⟩, 1), (⟨.l1, .v2, .sharp, .sharp⟩, 1),
   (⟨.sharp, .v2, .v1, .sharp⟩, 1), (⟨.sharp, .v2, .r1Vert, .sharp⟩, 1),
   (⟨.r2, .sharp, .sharp, .r1⟩, 1), (⟨.r2, .sharp, .v1, .sharp⟩, 1),
   (⟨.r2p, .sharp, .v1, .sharp⟩, -1), (⟨.l1, .sharp, .sharp, .l2⟩, 1),
   (⟨.sharp, .sharp, .v1, .l2⟩, 1), (⟨.sharp, .v1, .sharp, .sharp⟩, 1),
   (⟨.r1, .sharp, .sharp, .sharp⟩, 1), (⟨.sharp, .sharp, .sharp, .l1⟩, 1)]

/-- Printed signed `ℤ`-Wang tile set from Subsection 4.3 (lines 1548–1558). -/
def tetWangPrintedSet : WangTileSet TetHPrinted TetVPrinted ℤ := tileSetOfList tetPrintedTiles
lemma tetWangPrintedSet_def : tetWangPrintedSet = tileSetOfList tetPrintedTiles := by rfl

/-- The horizontal `1 × 4` I-tetromino `{(0,0), (1,0), (2,0), (3,0)}`. -/
def horizTetI : Finset (ℤ × ℤ) := ([(0, 0), (1, 0), (2, 0), (3, 0)] : List (ℤ × ℤ)).toFinset
lemma horizTetI_def :
    horizTetI = ([(0, 0), (1, 0), (2, 0), (3, 0)] : List (ℤ × ℤ)).toFinset := by rfl

/-- **Erratum 6 witness 1**: the printed tetromino tile set evaluates `tetO` to `-1 ≠ 1`. -/
theorem irreducibleWangSum_tetWangPrintedSet_tetO :
    irreducibleWangSum tetO TetHPrinted.sharp TetVPrinted.sharp tetWangPrintedSet = -1 := by
  rw [show tetO = ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (ℤ × ℤ)).toFinset from rfl,
    tetWangPrintedSet_def,
    ← evalIrreducibleSum_eq_irreducibleWangSum TetHPrinted.sharp TetVPrinted.sharp
      [(0, 0), (0, 1), (1, 0), (1, 1)] (by decide) tetPrintedTiles (by decide)]
  decide

/-- **Erratum 6 witness 2**: the printed tetromino tile set evaluates horizontal `horizTetI`
to `0 ≠ 1`. -/
theorem irreducibleWangSum_tetWangPrintedSet_horizTetI :
    irreducibleWangSum horizTetI TetHPrinted.sharp TetVPrinted.sharp tetWangPrintedSet = 0 := by
  rw [horizTetI_def, tetWangPrintedSet_def,
    ← evalIrreducibleSum_eq_irreducibleWangSum TetHPrinted.sharp TetVPrinted.sharp
      [(0, 0), (1, 0), (2, 0), (3, 0)] (by decide) tetPrintedTiles (by decide)]
  decide

/-- **Erratum 6 disproof**: the printed tile set in lines 1548–1558 is not a weighted Wang
decomposition of `tetrominoSet`. -/
theorem not_isWeightedWangDecomposition_tetWangPrintedSet :
    ¬ IsWeightedWangDecomposition TetHPrinted.sharp TetVPrinted.sharp
      tetWangPrintedSet tetrominoSet := by
  intro h
  have h1 := h.irreducibleWangSum_eq_one ⟨(0, 0), by decide⟩
    ⟨tetO, by rw [mem_tetrominoSet]; decide, rotCongruent_refl tetO⟩
  rw [irreducibleWangSum_tetWangPrintedSet_tetO] at h1; omega

end Tetrominoes

/-! ### Subsection 4.4: Signed `ℤ`-Wang Decomposition of Pentominoes and Erratum 7 -/

section Pentominoes

/-- Vertical edge alphabet (`σ = 5`) for the repaired pentomino `ℤ`-Wang decomposition. -/
inductive PentV : Type
  | sharp | v1 | v2 | v3 | v4
  deriving DecidableEq

/-- Canonical finite enumeration of `PentV`. -/
instance instFintypePentV : Fintype PentV :=
  ⟨⟨([.sharp, .v1, .v2, .v3, .v4] : List PentV), by decide⟩, fun x ↦ by cases x <;> simp⟩

/-- Horizontal edge alphabet (`θ = 12`) for the repaired pentomino `ℤ`-Wang decomposition. -/
inductive PentH : Type
  | sharp | r1 | l1 | r2 | r2p | l2 | l2p | r3 | r3p | l3 | r4 | uBond
  deriving DecidableEq

/-- Canonical finite enumeration of `PentH`. -/
instance instFintypePentH : Fintype PentH :=
  ⟨⟨([.sharp, .r1, .l1, .r2, .r2p, .l2, .l2p, .r3, .r3p, .l3, .r4, .uBond] : List PentH),
    by decide⟩, fun x ↦ by cases x <;> simp⟩

/-- The `50` nonzero weighted tiles (`46` of weight `+1`, `4` of weight `-1`) for the repaired
pentomino signed `ℤ`-Wang decomposition (Subsection 4.4, repaired from lines 1712–1721). -/
def pentTiles : List (WangTile PentH PentV × ℤ) :=
  [(⟨.sharp, .sharp, .v4, .sharp⟩, 1), (⟨.sharp, .sharp, .sharp, .r4⟩, 1),
   (⟨.sharp, .sharp, .v3, .r1⟩, 1), (⟨.sharp, .sharp, .v1, .r3p⟩, 1),
   (⟨.sharp, .sharp, .v2, .r2p⟩, 1), (⟨.l3, .v4, .sharp, .sharp⟩, 1),
   (⟨.sharp, .v4, .v3, .sharp⟩, 1), (⟨.sharp, .v4, .sharp, .r3⟩, 1),
   (⟨.l2p, .v4, .v1, .sharp⟩, 1), (⟨.l2, .v4, .sharp, .r1⟩, 1),
   (⟨.l1, .v4, .v2, .sharp⟩, 1), (⟨.sharp, .v4, .v2, .r1⟩, 1),
   (⟨.l1, .v4, .v1, .r1⟩, 1), (⟨.l1, .v4, .sharp, .r2⟩, 1),
   (⟨.sharp, .v4, .v1, .r2p⟩, 1), (⟨.r4, .sharp, .v3, .sharp⟩, 1),
   (⟨.r4, .sharp, .sharp, .r3⟩, 1), (⟨.r4, .sharp, .v2, .r1⟩, 1),
   (⟨.r4, .sharp, .v1, .r2p⟩, 1), (⟨.sharp, .v4, .sharp, .uBond⟩, 1),
   (⟨.l2, .v3, .sharp, .sharp⟩, 1), (⟨.sharp, .v3, .v2, .sharp⟩, 1),
   (⟨.sharp, .v3, .sharp, .r2⟩, 1), (⟨.l1, .v3, .v1, .sharp⟩, 1),
   (⟨.l1, .v3, .sharp, .r1⟩, 1), (⟨.sharp, .v3, .v1, .r1⟩, 1),
   (⟨.r3, .sharp, .v2, .sharp⟩, 1), (⟨.r3, .sharp, .sharp, .r2⟩, 1),
   (⟨.r3, .sharp, .v1, .r1⟩, 1), (⟨.r3p, .sharp, .v2, .sharp⟩, -1),
   (⟨.r3p, .sharp, .sharp, .r2⟩, 1), (⟨.r3p, .sharp, .v1, .r1⟩, -1),
   (⟨.l2, .sharp, .sharp, .l3⟩, 1), (⟨.sharp, .sharp, .v2, .l3⟩, 1),
   (⟨.l1, .sharp, .v1, .l3⟩, 1), (⟨.uBond, .sharp, .sharp, .l3⟩, 1),
   (⟨.l1, .v2, .sharp, .sharp⟩, 1), (⟨.sharp, .v2, .v1, .sharp⟩, 1),
   (⟨.sharp, .v2, .sharp, .r1⟩, 1), (⟨.r2, .sharp, .v1, .sharp⟩, 1),
   (⟨.r2, .sharp, .sharp, .r1⟩, 1), (⟨.r2p, .sharp, .v1, .sharp⟩, -1),
   (⟨.r2p, .sharp, .sharp, .r1⟩, 1), (⟨.l1, .sharp, .sharp, .l2⟩, 1),
   (⟨.sharp, .sharp, .v1, .l2⟩, 1), (⟨.l1, .sharp, .sharp, .l2p⟩, 1),
   (⟨.sharp, .sharp, .v1, .l2p⟩, -1), (⟨.sharp, .v1, .sharp, .sharp⟩, 1),
   (⟨.r1, .sharp, .sharp, .sharp⟩, 1), (⟨.sharp, .sharp, .sharp, .l1⟩, 1)]

/-- Repaired signed `ℤ`-Wang tile set (`σ = 5, θ = 12`) for all `18` one-sided pentominoes. -/
def pentWangSet : WangTileSet PentH PentV ℤ := tileSetOfList pentTiles
lemma pentWangSet_def : pentWangSet = tileSetOfList pentTiles := by rfl

private def pentHFlow : PentH → ℤ
  | .sharp => 0 | .r1 => 1 | .l1 => -1 | .r2 => 2 | .r2p => 2 | .l2 => -2
  | .l2p => -2 | .r3 => 3 | .r3p => 3 | .l3 => -3 | .r4 => 4 | .uBond => 1

private def pentVFlow : PentV → ℤ
  | .sharp => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3 | .v4 => 4

private lemma pent_uBond_size_eq_five {P : Finset (ℤ × ℤ)}
    (t : IrreducibleWangTiling PentH PentV P .sharp .sharp)
    (ht : ∀ u : P, t.1.tile u ∈ pentTiles.map Prod.fst)
    (hu0 : ∃ u : P, t.1.tile u = ⟨.sharp, .v4, .sharp, .uBond⟩ ∨
      t.1.tile u = ⟨.uBond, .sharp, .sharp, .l3⟩) : P.card = 5 := by
  have uniq {Q : WangTile PentH PentV → Prop} [DecidablePred Q] {tw : WangTile PentH PentV}
      (hall : (pentTiles.map Prod.fst).all (fun w ↦ !decide (Q w) || decide (w = tw)) = true)
      (u : P) (hQ : Q (t.1.tile u)) : t.1.tile u = tw := by
    have hok := List.all_eq_true.mp hall (t.1.tile u) (ht u)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      at hok
    exact hok.elim (fun hn ↦ False.elim (hn hQ)) id
  obtain ⟨c1, hc1, ht1⟩ : ∃ c : ℤ × ℤ, ∃ hc : c ∈ P,
      t.1.tile ⟨c, hc⟩ = ⟨.sharp, .v4, .sharp, .uBond⟩ := by
    obtain ⟨u, h | h⟩ := hu0
    · exact ⟨u.1, u.2, h⟩
    · have hmem : (u.1.1 - 1, u.1.2) ∈ P := by
        by_contra hnot; have hb := t.1.bdry_left u hnot; rw [h] at hb; cases hb
      refine ⟨(u.1.1 - 1, u.1.2), hmem, uniq (Q := fun w ↦ w.right = .uBond) (by decide) ⟨_, hmem⟩
        (by rw [t.1.match_right ⟨_, hmem⟩ u (Prod.ext (by dsimp; omega) rfl), h])⟩
  rcases c1 with ⟨cx, cy⟩
  have hc0 : (cx, cy + 1) ∈ P := by
    by_contra hnot; have hb := t.1.bdry_top ⟨(cx, cy), hc1⟩ hnot; rw [ht1] at hb; cases hb
  have ht0 : t.1.tile ⟨(cx, cy + 1), hc0⟩ = ⟨.sharp, .sharp, .v4, .sharp⟩ :=
    uniq (Q := fun w ↦ w.bottom = .v4) (by decide) ⟨_, hc0⟩
      (by rw [← t.1.match_top ⟨(cx, cy), hc1⟩ ⟨(cx, cy + 1), hc0⟩ rfl, ht1])
  have hc2 : (cx + 1, cy) ∈ P := by
    by_contra hnot; have hb := t.1.bdry_right ⟨(cx, cy), hc1⟩ hnot; rw [ht1] at hb; cases hb
  have ht2 : t.1.tile ⟨(cx + 1, cy), hc2⟩ = ⟨.uBond, .sharp, .sharp, .l3⟩ :=
    uniq (Q := fun w ↦ w.left = .uBond) (by decide) ⟨_, hc2⟩
      (by rw [← t.1.match_right ⟨(cx, cy), hc1⟩ ⟨(cx + 1, cy), hc2⟩ rfl, ht1])
  have hc3 : (cx + 2, cy) ∈ P := by
    by_contra hnot
    have hb := t.1.bdry_right ⟨(cx + 1, cy), hc2⟩ (by simpa [Int.add_assoc] using hnot)
    rw [ht2] at hb; cases hb
  have ht3 : t.1.tile ⟨(cx + 2, cy), hc3⟩ = ⟨.l3, .v4, .sharp, .sharp⟩ :=
    uniq (Q := fun w ↦ w.left = .l3) (by decide) ⟨_, hc3⟩
      (by rw [← t.1.match_right ⟨(cx + 1, cy), hc2⟩ ⟨(cx + 2, cy), hc3⟩
        (Prod.ext (by dsimp; omega) rfl), ht2])
  have hc4 : (cx + 2, cy + 1) ∈ P := by
    by_contra hnot; have hb := t.1.bdry_top ⟨(cx + 2, cy), hc3⟩ hnot; rw [ht3] at hb; cases hb
  have ht4 : t.1.tile ⟨(cx + 2, cy + 1), hc4⟩ = ⟨.sharp, .sharp, .v4, .sharp⟩ :=
    uniq (Q := fun w ↦ w.bottom = .v4) (by decide) ⟨_, hc4⟩
      (by rw [← t.1.match_top ⟨(cx + 2, cy), hc3⟩ ⟨(cx + 2, cy + 1), hc4⟩ rfl, ht3])
  let L0 : List (ℤ × ℤ) := [(cx, cy + 1), (cx, cy), (cx + 1, cy), (cx + 2, cy), (cx + 2, cy + 1)]
  have hS0_sub : L0.toFinset ⊆ P := fun z hz ↦ by
    simp only [L0, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hP_eq : P = L0.toFinset :=
    eq_of_closed_glueGraph t hS0_sub ⟨(cx, cy), by simp [L0]⟩ fun u w hu hadj ↦ by
      rw [glueGraph_adj_iff_tile] at hadj
      simp only [L0, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
      rcases hu with hu | hu | hu | hu | hu
      · rw [show t.1.tile u = ⟨.sharp, .sharp, .v4, .sharp⟩ from
          (Subtype.ext hu : u = ⟨(cx, cy + 1), hc0⟩) ▸ ht0] at hadj
        rcases hadj with ⟨hw, hne⟩ | ⟨hw, hne⟩ | ⟨hw, hne⟩ | ⟨hw, _⟩ <;>
          first | exact False.elim (hne rfl) | (rw [hw, hu]; simp [Prod.ext_iff])
      · rw [show t.1.tile u = ⟨.sharp, .v4, .sharp, .uBond⟩ from
          (Subtype.ext hu : u = ⟨(cx, cy), hc1⟩) ▸ ht1] at hadj
        rcases hadj with ⟨hw, hne⟩ | ⟨hw, hne⟩ | ⟨hw, hne⟩ | ⟨hw, hne⟩ <;>
          first | exact False.elim (hne rfl) | (rw [hw, hu]; simp [Prod.ext_iff])
      · rw [show t.1.tile u = ⟨.uBond, .sharp, .sharp, .l3⟩ from
          (Subtype.ext hu : u = ⟨(cx + 1, cy), hc2⟩) ▸ ht2] at hadj
        rcases hadj with ⟨hw, hne⟩ | ⟨hw, hne⟩ | ⟨hw, hne⟩ | ⟨hw, hne⟩ <;> first
          | exact (hne rfl).elim | (rw [hw, hu]; simp only [Prod.ext_iff, and_true]; omega)
      · rw [show t.1.tile u = ⟨.l3, .v4, .sharp, .sharp⟩ from
          (Subtype.ext hu : u = ⟨(cx + 2, cy), hc3⟩) ▸ ht3] at hadj
        rcases hadj with ⟨hw, hne⟩ | ⟨hw, hne⟩ | ⟨hw, hne⟩ | ⟨hw, hne⟩ <;> first
          | exact (hne rfl).elim | (rw [hw, hu]; simp [Prod.ext_iff]; done)
          | (rw [hw, hu]; simp only [Prod.ext_iff, and_true]; omega)
      · rw [show t.1.tile u = ⟨.sharp, .sharp, .v4, .sharp⟩ from
          (Subtype.ext hu : u = ⟨(cx + 2, cy + 1), hc4⟩) ▸ ht4] at hadj
        rcases hadj with ⟨hw, hne⟩ | ⟨hw, hne⟩ | ⟨hw, hne⟩ | ⟨hw, _⟩ <;>
          first | exact False.elim (hne rfl) | (rw [hw, hu]; simp [Prod.ext_iff])
  have hnd : L0.Nodup := by
    simp only [L0, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff,
      not_false_eq_true, and_true, List.nodup_nil]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  rw [hP_eq, List.toFinset_card_of_nodup hnd]; rfl

private lemma pent_size_eq_five (P : Finset (ℤ × ℤ))
    (t : IrreducibleWangTiling PentH PentV P .sharp .sharp)
    (ht : ∀ u : P, t.1.tile u ∈ pentTiles.map Prod.fst) : P.card = 5 := by
  by_cases hu : ∃ u : P, t.1.tile u = ⟨.sharp, .v4, .sharp, .uBond⟩ ∨
      t.1.tile u = ⟨.uBond, .sharp, .sharp, .l3⟩
  · exact pent_uBond_size_eq_five t ht hu
  · push Not at hu
    have hall : pentTiles.all (fun p ↦
        decide (p.1 = ⟨.sharp, .v4, .sharp, .uBond⟩ ∨ p.1 = ⟨.uBond, .sharp, .sharp, .l3⟩) ||
        decide (inDeg pentHFlow pentVFlow p.1 = 0 ∧ netFlow pentHFlow pentVFlow p.1 = -4) ||
        decide (inDeg pentHFlow pentVFlow p.1 = 1 ∧ netFlow pentHFlow pentVFlow p.1 = 1)) =
        true := by decide
    refine card_eq_succ_of_flow_tree pentHFlow pentVFlow rfl rfl
      (fun θ h ↦ by cases θ <;> simp_all [pentHFlow])
      (fun s h ↦ by cases s <;> simp_all [pentVFlow]) t fun u ↦ ?_
    obtain ⟨p, hp, hpu⟩ := List.mem_map.mp (ht u)
    have hok := List.all_eq_true.mp hall p hp
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
    rcases hok with (hbad | h0) | h1
    · exact False.elim (hbad.elim (fun h ↦ (hu u).1 (hpu ▸ h)) (fun h ↦ (hu u).2 (hpu ▸ h)))
    · exact Or.inl (hpu ▸ h0)
    · exact Or.inr (hpu ▸ h1)

private def pentRawLists : List (List (ℤ × ℤ)) :=
  [[(0, 3), (0, 2), (0, 1), (0, 0), (1, 0)], [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3)],
   [(0, 2), (1, 3), (1, 2), (1, 1), (1, 0)], [(1, 2), (0, 3), (0, 2), (0, 1), (0, 0)],
   [(0, 0), (0, 1), (0, 2), (1, 2), (1, 1)], [(1, 0), (1, 1), (1, 2), (0, 2), (0, 1)],
   [(1, 0), (1, 1), (0, 1), (0, 2), (0, 3)], [(0, 0), (0, 1), (1, 1), (1, 2), (1, 3)],
   [(0, 0), (0, 1), (1, 1), (2, 1), (2, 2)], [(2, 0), (2, 1), (1, 1), (0, 1), (0, 2)],
   [(0, 0), (0, 1), (2, 1), (1, 2), (1, 1)], [(2, 0), (2, 1), (0, 1), (1, 2), (1, 1)],
   [(0, 2), (2, 2), (1, 2), (1, 1), (1, 0)], [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)],
   [(1, 0), (0, 1), (2, 1), (1, 2), (1, 1)], [(0, 1), (0, 0), (1, 0), (2, 0), (2, 1)],
   [(0, 2), (0, 1), (0, 0), (1, 0), (2, 0)], [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)]]

private def decodeGrid5 (n : ℕ) : List (ℤ × ℤ) :=
  (List.range 5).map fun i ↦
    let d := (n / 25 ^ i) % 25
    (((d / 5 : ℕ) : ℤ), ((d % 5 : ℕ) : ℤ))

private def fixed5Explicit : List (List (ℤ × ℤ)) :=
  [2001275, 6490750, 3238253, 6425650, 3238250, 6491401, 3173150, 6018775, 3238252,
   6425751, 2391900, 6037625, 2782525, 6019500, 3238251, 6428276, 2829400, 4003150,
   2831275, 4457001, 2831301, 4393775, 2423150, 4457000, 2423801, 6428250, 2831327,
   6425750, 3238150, 6037651, 3235650, 6019501, 4863150, 4019502, 4456926, 4800750,
   4410025, 4019501, 4863251, 4410127, 4457651, 4800751, 4393801, 4410125, 4800752,
   4391900, 4019500, 4865776, 8053250, 1610650, 4410126, 4456275, 2831300, 4456900,
   2813775, 3985650, 4865750, 4865802, 4798150, 4863250, 4457652, 4800650,
   4003176].map decodeGrid5

/-- **Subsection 4.4 Main Theorem**: `pentWangSet` is a signed `ℤ`-Wang decomposition of all
`18` one-sided pentominoes (`pentominoSet`). -/
theorem pentWangSet_isWeightedWangDecomposition :
    IsWeightedWangDecomposition PentH.sharp PentV.sharp pentWangSet pentominoSet := by
  have hM : pentominoSet = { P | P ∈ pentRawLists.map List.toFinset } := by
    rw [pentominoSet_def]; rfl
  have hcover : pentRawLists.all (fun T ↦ (normOrientList T).all fun X ↦ X ∈ fixed5Explicit) =
      true := by decide
  rw [pentWangSet_def]
  exact isWeightedWangDecomposition_of_fixedList PentH.sharp PentV.sharp pentTiles (by decide)
    pentominoSet 5 (fun _ hQ ↦ (isNOmino_of_mem_pentominoSet hQ).card_eq)
    (fun _ hQ ↦ (isNOmino_of_mem_pentominoSet hQ).isPolyomino)
    (fun _ hN ↦ exists_mem_pentominoSet_rotCongruent hN) fixed5Explicit
    (fun _ hN hnorm ↦ exists_mem_fixedLists pentRawLists fixed5Explicit
      (fun T hT L hL ↦ by
        simpa using List.all_eq_true.mp (List.all_eq_true.mp hcover T hT) L hL) hM
      (fun _ h ↦ exists_mem_pentominoSet_rotCongruent h) hN hnorm)
    (by decide) pent_size_eq_five

/-- Exact signed `ℤ`-Wang sum on any finite region `R` equals
`polyominoTilingCount pentominoSet R`. -/
theorem regionWangSum_pentWangSet (R : Finset (ℤ × ℤ)) :
    regionWangSum R PentH.sharp PentV.sharp pentWangSet =
      (polyominoTilingCount pentominoSet R : ℤ) :=
  pentWangSet_isWeightedWangDecomposition.regionWangSum_eq R

/-- Helicoid contraction across `rectRegion (l + 1) h` counts one-sided pentomino tilings. -/
theorem helicoidFold_rect_pentWangSet (l h : ℕ) :
    helicoidFold (helicoidInitialState (l := l + 1) PentH.sharp PentV.sharp)
        (rectHelicoidTileSets l h PentH.sharp pentWangSet) (PentH.sharp, fun _ ↦ PentV.sharp) =
      (polyominoTilingCount pentominoSet (rectRegion (l + 1) h) : ℤ) :=
  helicoidFold_rect_eq_polyominoTilingCount pentWangSet_isWeightedWangDecomposition l h

/-- Printed horizontal edge alphabet from lines 1712–1721, including the stray vertical `2`
symbol (`v2`) placed in the right slot of `W(3>',#,#,2)`. -/
inductive PentHPrinted : Type
  | sharp | r1 | l1 | r2 | r2p | l2 | l2p | r3 | r3p | l3 | r4 | uBond | v2
  deriving DecidableEq

/-- Canonical finite enumeration of `PentHPrinted`. -/
instance instFintypePentHPrinted : Fintype PentHPrinted :=
  ⟨⟨([.sharp, .r1, .l1, .r2, .r2p, .l2, .l2p, .r3, .r3p, .l3, .r4, .uBond, .v2] :
    List PentHPrinted), by decide⟩, fun x ↦ by cases x <;> simp⟩

private def toPentHPrinted : PentH → PentHPrinted
  | .sharp => .sharp | .r1 => .r1 | .l1 => .l1 | .r2 => .r2 | .r2p => .r2p
  | .l2 => .l2 | .l2p => .l2p | .r3 => .r3 | .r3p => .r3p | .l3 => .l3
  | .r4 => .r4 | .uBond => .uBond

/-- The `50` weighted tiles printed in Subsection 4.4 (lines 1712–1721), differing from
`pentTiles` by `W(3>',#,#,2)` (`v2` for `r2`) and swapped `<1`/`1>` on the sink tiles. -/
def pentPrintedTiles : List (WangTile PentHPrinted PentV × ℤ) :=
  pentTiles.map fun (w, z) ↦
    if w = ⟨.r3p, .sharp, .sharp, .r2⟩ then (⟨.r3p, .sharp, .sharp, .v2⟩, z)
    else if w = ⟨.r1, .sharp, .sharp, .sharp⟩ then (⟨.l1, .sharp, .sharp, .sharp⟩, z)
    else if w = ⟨.sharp, .sharp, .sharp, .l1⟩ then (⟨.sharp, .sharp, .sharp, .r1⟩, z)
    else (⟨toPentHPrinted w.left, w.top, w.bottom, toPentHPrinted w.right⟩, z)

/-- Printed signed `ℤ`-Wang tile set from Subsection 4.4 (lines 1712–1721). -/
def pentWangPrintedSet : WangTileSet PentHPrinted PentV ℤ := tileSetOfList pentPrintedTiles
lemma pentWangPrintedSet_def : pentWangPrintedSet = tileSetOfList pentPrintedTiles := by rfl

/-- The `180°`-rotated P-pentomino `{(0,0), (0,1), (1,0), (1,1), (1,2)}`. -/
def pentPRot2 : Finset (ℤ × ℤ) :=
  ([(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)] : List (ℤ × ℤ)).toFinset
lemma pentPRot2_def :
    pentPRot2 = ([(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)] : List (ℤ × ℤ)).toFinset := by rfl

/-- **Erratum 7 witness 1**: the printed pentomino tile set evaluates horizontal `pentI` to `0`. -/
theorem irreducibleWangSum_pentWangPrintedSet_pentI :
    irreducibleWangSum pentI PentHPrinted.sharp PentV.sharp pentWangPrintedSet = 0 := by
  rw [show pentI = ([(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] : List (ℤ × ℤ)).toFinset from rfl,
    pentWangPrintedSet_def,
    ← evalIrreducibleSum_eq_irreducibleWangSum PentHPrinted.sharp PentV.sharp
      [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] (by decide) pentPrintedTiles (by decide)]
  decide

/-- **Erratum 7 witness 2**: the printed pentomino tile set evaluates `pentP` to `0`. -/
theorem irreducibleWangSum_pentWangPrintedSet_pentP :
    irreducibleWangSum pentP PentHPrinted.sharp PentV.sharp pentWangPrintedSet = 0 := by
  rw [show pentP = ([(0, 0), (0, 1), (0, 2), (1, 2), (1, 1)] : List (ℤ × ℤ)).toFinset from rfl,
    pentWangPrintedSet_def,
    ← evalIrreducibleSum_eq_irreducibleWangSum PentHPrinted.sharp PentV.sharp
      [(0, 0), (0, 1), (0, 2), (1, 2), (1, 1)] (by decide) pentPrintedTiles (by decide)]
  decide

/-- **Erratum 7 witness 3**: the printed pentomino tile set evaluates `pentP'` to `-1`. -/
theorem irreducibleWangSum_pentWangPrintedSet_pentP' :
    irreducibleWangSum pentP' PentHPrinted.sharp PentV.sharp pentWangPrintedSet = -1 := by
  rw [show pentP' = ([(1, 0), (1, 1), (1, 2), (0, 2), (0, 1)] : List (ℤ × ℤ)).toFinset from rfl,
    pentWangPrintedSet_def,
    ← evalIrreducibleSum_eq_irreducibleWangSum PentHPrinted.sharp PentV.sharp
      [(1, 0), (1, 1), (1, 2), (0, 2), (0, 1)] (by decide) pentPrintedTiles (by decide)]
  decide

/-- **Erratum 7 witness 4**: the printed pentomino tile set evaluates `pentPRot2` to `-1`. -/
theorem irreducibleWangSum_pentWangPrintedSet_pentPRot2 :
    irreducibleWangSum pentPRot2 PentHPrinted.sharp PentV.sharp pentWangPrintedSet = -1 := by
  rw [pentPRot2_def, pentWangPrintedSet_def,
    ← evalIrreducibleSum_eq_irreducibleWangSum PentHPrinted.sharp PentV.sharp
      [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)] (by decide) pentPrintedTiles (by decide)]
  decide

/-- **Erratum 7 disproof**: the printed tile set in lines 1712–1721 is not a weighted Wang
decomposition of `pentominoSet`. -/
theorem not_isWeightedWangDecomposition_pentWangPrintedSet :
    ¬ IsWeightedWangDecomposition PentHPrinted.sharp PentV.sharp
      pentWangPrintedSet pentominoSet := by
  intro h
  have h1 := h.irreducibleWangSum_eq_one ⟨(0, 0), by decide⟩
    ⟨pentI, by rw [mem_pentominoSet]; decide, rotCongruent_refl pentI⟩
  rw [irreducibleWangSum_pentWangPrintedSet_pentI] at h1; omega

end Pentominoes

end Papers.arxiv_2503_17698
