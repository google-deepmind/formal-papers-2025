module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kai
   Liang, "Solving Tiling Enumeration Problems by Tensor Network Contractions", arXiv:2503.17698
   (v4), https://arxiv.org/abs/2503.17698. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2503_17698.DecompClosures
public import Papers.arxiv_2503_17698.TetroPentomino

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Section 4.2 Small Polyomino Wang Decompositions, 31 Subsets, and Erratum 5

Formalizes Subsection 4.2 (lines 1253–1450) of `arXiv:2503.17698v4` (`TilEnumbyTNC_prepv1.tex`)
under standard Lean axioms:
1. Directed-flow tree conservation (`P.card ∈ {2, 3}`), size-`≤ 3` connectivity, normalized 2-
   and 3-omino completeness, and verified region counter `countRegion`.
2. Examples `ex:O4` (`o4Tiles`, `i1o4Tiles`, `regionWangSum_o4Tiles_rect`), `I₂+O₄` (`i2o4Tiles`),
   `ex:I2+L3` (`i2l3Tiles`), `L₃` (`l3Tiles`), `ex:I2+I3+L3` (`i2i3l3Tiles`), `ex:I3+L3`
   (`i3l3Tiles`), and `isWangDecomposition_insert_squareO4` (`pro:O4`) extensions (`mapTileH`).
3. **Erratum 5 (`i2l3MergedTiles`, lines 1391–1402)**: merging `<1` and `1>` into `1` yields a
   unique irreducible tiling (`i2l3MergedTiles_tetZ_tiling`) on `tetZ` (zero on `tetZRot90`),
   refuting `IsWangDecomposition` on `{dominoI2, rightL3, squareO4}` and overcounting `tetZ`
   (`irreducibleWangSum_i2l3MergedTiles_tetZ`, `regionWangSum_i2l3MergedTiles_tetZ_ne`) and
   `rectRegion 3 4` (`regionWangSum_i2l3MergedTiles_3x4_ne`).
4. Full 31-subset coverage `exists_wangDecomp_of_mem_smallFiveSubsets` over `smallFiveSubsets`
   with `Fintype.card Θ ≤ 5` and `Fintype.card S ≤ 3` via `smallBaseTiles` / `smallBaseDecomp`.

## Source correspondence & errata

* `TilEnumbyTNC_prepv1.tex` (`arXiv:2503.17698v4`, Subsec. 4.2);
  Erratum 5 refutes lines 1391–1402 via `i2l3MergedTiles_tetZ_tiling`.
-/

public section

namespace Papers.arxiv_2503_17698

open Combinatorics.Grid

/-! ### Flow Conservation for Size-2/3 Trees and Unweighted Region Counter -/

section FlowAndCounter

private lemma card_le_card_edgeFinset_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 := by
  classical
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have := hT.card_edgeFinset
  have := Finset.card_le_card (SimpleGraph.edgeFinset_subset_edgeFinset.mpr hTG); omega

private lemma sum_ite_fst_eq {M : Type*} [AddCommMonoid M] {P : Finset (ℤ × ℤ)}
    (c : ℤ × ℤ) (a : M) (ha : c ∉ P → a = 0) :
    (∑ v : P, if v.1 = c then a else 0) = a := by
  classical
  by_cases h : c ∈ P
  · rw [Finset.sum_eq_single ⟨c, h⟩ (fun _ _ hv ↦ by simp [Subtype.ext_iff.not.mp hv])
      (fun hn ↦ False.elim (hn (Finset.mem_univ _)))]; simp
  · rw [ha h]; exact Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun hv ↦ absurd (hv ▸ v.2) h

private def netFlow {Θ S : Type*} (hFlow : Θ → ℤ) (vFlow : S → ℤ) (w : WangTile Θ S) : ℤ :=
  hFlow w.left + vFlow w.top - hFlow w.right - vFlow w.bottom

private def inDeg {Θ S : Type*} (hFlow : Θ → ℤ) (vFlow : S → ℤ) (w : WangTile Θ S) : ℕ :=
  (if 0 < hFlow w.left then 1 else 0) + (if hFlow w.right < 0 then 1 else 0) +
    (if 0 < vFlow w.top then 1 else 0) + (if vFlow w.bottom < 0 then 1 else 0)

private def FlowTreeOk {Θ S : Type*} (hFlow : Θ → ℤ) (vFlow : S → ℤ) (w : WangTile Θ S) : Prop :=
  (inDeg hFlow vFlow w = 0 ∧ (netFlow hFlow vFlow w = -1 ∨ netFlow hFlow vFlow w = -2)) ∨
    (inDeg hFlow vFlow w = 1 ∧ netFlow hFlow vFlow w = 1)

private def flowTreeBool {Θ S : Type*} (hFlow : Θ → ℤ) (vFlow : S → ℤ) (w : WangTile Θ S) : Bool :=
  decide (inDeg hFlow vFlow w = 0 ∧ (netFlow hFlow vFlow w = -1 ∨ netFlow hFlow vFlow w = -2)) ||
    decide (inDeg hFlow vFlow w = 1 ∧ netFlow hFlow vFlow w = 1)

private lemma eq_add_one_fst_iff {a b : ℤ × ℤ} :
    a = (b.1 + 1, b.2) ↔ b = (a.1 - 1, a.2) := by simp only [Prod.ext_iff]; omega

private lemma eq_add_one_snd_iff {a b : ℤ × ℤ} :
    a = (b.1, b.2 + 1) ↔ b = (a.1, a.2 - 1) := by simp only [Prod.ext_iff]; omega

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
  have hskew (u v : P) : ef u v + ef v u = 0 := by
    have hX (a b : P) : (if b.1 = (a.1.1 + 1, a.1.2) then -hFlow (t.tile a).right else 0) +
        (if a.1 = (b.1.1 - 1, b.1.2) then hFlow (t.tile b).left else 0) = 0 := by
      by_cases h : b.1 = (a.1.1 + 1, a.1.2)
      · simp only [eq_true h, eq_true (eq_add_one_fst_iff.mp h), ↓reduceIte,
          t.match_right a b h, neg_add_cancel]
      · simp only [eq_false h, eq_false (mt eq_add_one_fst_iff.mpr h), ↓reduceIte, add_zero]
    have hY (a b : P) : (if b.1 = (a.1.1, a.1.2 + 1) then vFlow (t.tile a).top else 0) +
        (if a.1 = (b.1.1, b.1.2 - 1) then -vFlow (t.tile b).bottom else 0) = 0 := by
      by_cases h : b.1 = (a.1.1, a.1.2 + 1)
      · simp only [eq_true h, eq_true (eq_add_one_snd_iff.mp h), ↓reduceIte,
          t.match_top a b h, add_neg_cancel]
      · simp only [eq_false h, eq_false (mt eq_add_one_snd_iff.mpr h), ↓reduceIte, add_zero]
    have := hX u v; have := hX v u; have := hY u v; have := hY v u; dsimp only [ef]; omega
  have hrow (u : P) : (∑ v : P, ef u v) = netFlow hFlow vFlow (t.tile u) := by
    simp only [ef, Finset.sum_add_distrib]
    rw [sum_ite_fst_eq _ _ fun hm ↦ by rw [t.bdry_right u hm, hSharpH, neg_zero],
      sum_ite_fst_eq _ _ fun hm ↦ by rw [t.bdry_left u hm, hSharpH],
      sum_ite_fst_eq _ _ fun hm ↦ by rw [t.bdry_bottom u hm, hSharpV, neg_zero],
      sum_ite_fst_eq _ _ fun hm ↦ by rw [t.bdry_top u hm, hSharpV]]
    dsimp only [netFlow]; omega
  have htot : (∑ u : P, ∑ v : P, ef u v) + (∑ u : P, ∑ v : P, ef u v) = 0 := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_add_distrib, hskew, Finset.sum_const_zero]
  simp_rw [hrow] at htot; omega

private lemma sum_inDeg_eq_card_edgeFinset {Θ S : Type*} {P : Finset (ℤ × ℤ)}
    {sharpΘ : Θ} {sharpS : S} (hFlow : Θ → ℤ) (vFlow : S → ℤ)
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
  have hind_row (u : P) : (∑ v : P, ind u v) = inDeg hFlow vFlow (t.tile u) := by
    simp only [ind, Finset.sum_add_distrib, inDeg]
    rw [sum_ite_fst_eq _ _ fun hm ↦ by rw [t.bdry_left u hm, hSharpH]; simp,
      sum_ite_fst_eq _ _ fun hm ↦ by rw [t.bdry_right u hm, hSharpH]; simp,
      sum_ite_fst_eq _ _ fun hm ↦ by rw [t.bdry_top u hm, hSharpV]; simp,
      sum_ite_fst_eq _ _ fun hm ↦ by rw [t.bdry_bottom u hm, hSharpV]; simp]
  have nz_sign (z : ℤ) (hz : z ≠ 0) :
      (if 0 < z then (1 : ℕ) else 0) + (if z < 0 then 1 else 0) = 1 := by split_ifs <;> omega
  have hhoriz (u v : P) (hR : v.1 = (u.1.1 + 1, u.1.2)) :
      ind u v + ind v u = if (glueGraph t).Adj u v then 1 else 0 := by
    have h1 := eq_add_one_fst_iff.mp hR
    have hne : v.1 ≠ (u.1.1 - 1, u.1.2) ∧ u.1 ≠ (v.1.1 + 1, v.1.2) ∧
        v.1 ≠ (u.1.1, u.1.2 + 1) ∧ u.1 ≠ (v.1.1, v.1.2 - 1) ∧
        v.1 ≠ (u.1.1, u.1.2 - 1) ∧ u.1 ≠ (v.1.1, v.1.2 + 1) := by
      rw [Prod.ext_iff] at hR; simp only [ne_eq, Prod.ext_iff]; omega
    have hadj : (glueGraph t).Adj u v ↔ (t.tile u).right ≠ sharpΘ := by
      rw [glueGraph_adj]; refine ⟨?_, fun hn ↦ Or.inl ⟨hR, hn⟩⟩
      rintro (⟨_, hn⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      exacts [hn, absurd h hne.2.1, absurd h hne.2.2.1, absurd h hne.2.2.2.2.2]
    simp only [ind, eq_true hR, eq_true h1, eq_false hne.1, eq_false hne.2.1, eq_false hne.2.2.1,
      eq_false hne.2.2.2.1, eq_false hne.2.2.2.2.1, eq_false hne.2.2.2.2.2, ↓reduceIte, zero_add,
      add_zero, t.match_right u v hR, hadj]
    by_cases heq : (t.tile v).left = sharpΘ
    · simp [heq, hSharpH]
    · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte]; rw [add_comm]
      exact nz_sign _ (hNeH _ heq)
  have hvert (u v : P) (hT : v.1 = (u.1.1, u.1.2 + 1)) :
      ind u v + ind v u = if (glueGraph t).Adj u v then 1 else 0 := by
    have h1 := eq_add_one_snd_iff.mp hT
    have hne : v.1 ≠ (u.1.1 - 1, u.1.2) ∧ u.1 ≠ (v.1.1 + 1, v.1.2) ∧
        v.1 ≠ (u.1.1 + 1, u.1.2) ∧ u.1 ≠ (v.1.1 - 1, v.1.2) ∧
        v.1 ≠ (u.1.1, u.1.2 - 1) ∧ u.1 ≠ (v.1.1, v.1.2 + 1) := by
      rw [Prod.ext_iff] at hT; simp only [ne_eq, Prod.ext_iff]; omega
    have hadj : (glueGraph t).Adj u v ↔ (t.tile u).top ≠ sharpS := by
      rw [glueGraph_adj]; refine ⟨?_, fun hn ↦ Or.inr (Or.inr (Or.inl ⟨hT, hn⟩))⟩
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hn⟩ | ⟨h, _⟩)
      exacts [absurd h hne.2.2.1, absurd h hne.2.1, hn, absurd h hne.2.2.2.2.2]
    simp only [ind, eq_true hT, eq_true h1, eq_false hne.1, eq_false hne.2.1, eq_false hne.2.2.1,
      eq_false hne.2.2.2.1, eq_false hne.2.2.2.2.1, eq_false hne.2.2.2.2.2, ↓reduceIte, zero_add,
      add_zero, t.match_top u v hT, hadj]
    by_cases heq : (t.tile v).bottom = sharpS
    · simp [heq, hSharpV]
    · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte]; exact nz_sign _ (hNeV _ heq)
  have hpair (u v : P) : ind u v + ind v u = if (glueGraph t).Adj u v then 1 else 0 := by
    by_cases hR : v.1 = (u.1.1 + 1, u.1.2); · exact hhoriz u v hR
    by_cases hL : u.1 = (v.1.1 + 1, v.1.2)
    · rw [add_comm]; exact (hhoriz v u hL).trans (by simp only [SimpleGraph.adj_comm])
    by_cases hT : v.1 = (u.1.1, u.1.2 + 1); · exact hvert u v hT
    by_cases hB : u.1 = (v.1.1, v.1.2 + 1)
    · rw [add_comm]; exact (hvert v u hB).trans (by simp only [SimpleGraph.adj_comm])
    have hadj : ¬ (glueGraph t).Adj u v := by
      rw [glueGraph_adj]; rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> contradiction
    simp only [ind, hR, hL, hT, hB, mt eq_add_one_fst_iff.mpr hL, mt eq_add_one_fst_iff.mpr hR,
      mt eq_add_one_snd_iff.mpr hB, mt eq_add_one_snd_iff.mpr hT, hadj, ↓reduceIte]
  have hsum2 : 2 * (∑ u : P, inDeg hFlow vFlow (t.tile u)) =
      2 * (glueGraph t).edgeFinset.card := by
    rw [SimpleGraph.two_mul_card_edgeFinset, Finset.card_filter]
    have hlhs : 2 * (∑ u : P, inDeg hFlow vFlow (t.tile u)) =
        ∑ p : P × P, (ind p.1 p.2 + ind p.2 p.1) := by
      simp_rw [← hind_row]; rw [Finset.sum_add_distrib, ← Fintype.sum_prod_type',
        show (∑ p : P × P, ind p.2 p.1) = ∑ p : P × P, ind p.1 p.2 from by
          rw [Fintype.sum_prod_type', Finset.sum_comm, ← Fintype.sum_prod_type']]; omega
    rw [hlhs]; exact Finset.sum_congr rfl fun p _ ↦ hpair p.1 p.2
  omega

private theorem card_two_or_three_of_flow_tree {Θ S : Type*} {P : Finset (ℤ × ℤ)}
    {sharpΘ : Θ} {sharpS : S} (hFlow : Θ → ℤ) (vFlow : S → ℤ)
    (hSharpH : hFlow sharpΘ = 0) (hSharpV : vFlow sharpS = 0)
    (hNeH : ∀ θ, θ ≠ sharpΘ → hFlow θ ≠ 0) (hNeV : ∀ s, s ≠ sharpS → vFlow s ≠ 0)
    (t : IrreducibleWangTiling Θ S P sharpΘ sharpS)
    (ht : ∀ u : P, FlowTreeOk hFlow vFlow (t.1.tile u)) : P.card = 2 ∨ P.card = 3 := by
  classical
  let R₁ := Finset.univ.filter fun u : P ↦
    inDeg hFlow vFlow (t.1.tile u) = 0 ∧ netFlow hFlow vFlow (t.1.tile u) = -1
  let R₂ := Finset.univ.filter fun u : P ↦
    inDeg hFlow vFlow (t.1.tile u) = 0 ∧ netFlow hFlow vFlow (t.1.tile u) = -2
  let N := Finset.univ.filter fun u : P ↦ inDeg hFlow vFlow (t.1.tile u) = 1
  have hpart : R₁.card + R₂.card + N.card = P.card := by
    rw [← Fintype.card_coe P, ← Finset.card_univ,
      ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun u _ h1 h2 ↦ by omega),
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr fun u _ h1 h2 ↦ by omega,
         Finset.disjoint_filter.mpr fun u _ h1 h2 ↦ by omega⟩)]
    congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩; rcases ht u with ⟨h0, h1 | h2⟩ | ⟨h1, _⟩ <;> tauto
  have hin : (∑ u : P, inDeg hFlow vFlow (t.1.tile u)) = N.card := by
    simp_rw [show ∀ u : P, inDeg hFlow vFlow (t.1.tile u) = if u ∈ N then 1 else 0 from fun u ↦ by
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (ht u).elim (fun h ↦ by simp [h.1]) (fun h ↦ by simp [h.1]),
      Finset.sum_boole, Nat.cast_id]; congr 1; ext u; simp [N]
  have hedge := sum_inDeg_eq_card_edgeFinset hFlow vFlow hSharpH hSharpV hNeH hNeV t.1
  have htree := card_le_card_edgeFinset_add_one (glueGraph t.1) t.2.2
  rw [Fintype.card_coe] at htree
  have hflow := sum_netFlow_eq_zero hFlow vFlow hSharpH hSharpV t.1
  have hnet : (0 : ℤ) = -(R₁.card : ℤ) - 2 * (R₂.card : ℤ) + (N.card : ℤ) := by
    rw [← hflow]
    simp_rw [show ∀ u : P, netFlow hFlow vFlow (t.1.tile u) =
        (if u ∈ R₁ then (-1 : ℤ) else 0) + (if u ∈ R₂ then (-2 : ℤ) else 0) +
          (if u ∈ N then (1 : ℤ) else 0) from fun u ↦ by
      simp only [R₁, R₂, N, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases ht u with ⟨h0, h1 | h2⟩ | ⟨h1, hn⟩ <;> simp [*],
      Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one]; ring
  have hpos : 1 ≤ P.card := Finset.card_pos.mpr t.2.1; omega

private lemma connected_of_flow_tree_le_three {Θ S : Type*} {P : Finset (ℤ × ℤ)}
    {sharpΘ : Θ} {sharpS : S} (hFlow : Θ → ℤ) (vFlow : S → ℤ)
    (hSharpH : hFlow sharpΘ = 0) (hSharpV : vFlow sharpS = 0)
    (hNeH : ∀ θ, θ ≠ sharpΘ → hFlow θ ≠ 0) (hNeV : ∀ s, s ≠ sharpS → vFlow s ≠ 0)
    (hP : P.Nonempty) (hcard : P.card ≤ 3) (t : RegionWangTiling Θ S P sharpΘ sharpS)
    (ht : ∀ u : P, FlowTreeOk hFlow vFlow (t.tile u)) : (glueGraph t).Connected := by
  classical
  let π := wangTilingFinpartition t
  have hpart_ge : ∀ Q ∈ π.parts, 2 ≤ Q.card := fun Q hQ ↦ by
    have := card_two_or_three_of_flow_tree hFlow vFlow hSharpH hSharpV hNeH hNeV
      ⟨restrictWangTilingPart t hQ, π.nonempty_of_mem_parts hQ,
        connected_glueGraph_restrictWangTilingPart t hQ⟩
      fun u ↦ by dsimp; rw [restrictWangTilingPart_tile]; exact ht ⟨u.1, π.le hQ u.2⟩
    omega
  have hsum_card : ∑ Q ∈ π.parts, Q.card = P.card := π.sum_card_parts
  have hparts_le : π.parts.card ≤ 1 := by_contra fun hgt ↦ by
    have : 2 * π.parts.card ≤ ∑ Q ∈ π.parts, Q.card :=
      (by simp [mul_comm] : 2 * π.parts.card = ∑ _ ∈ π.parts, 2).trans_le
        (Finset.sum_le_sum fun Q hQ ↦ hpart_ge Q hQ)
    omega
  obtain ⟨x, hx⟩ := hP
  obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp
    (le_antisymm hparts_le (Finset.card_pos.mpr ⟨π.part x, π.part_mem.mpr hx⟩))
  have hPmem : P ∈ π.parts :=
    (by simpa [hQ] using π.sup_parts : Q = P) ▸ hQ ▸ Finset.mem_singleton_self Q
  exact (connected_glueGraph_restrictWangTilingPart t hPmem).mono fun a b hab ↦ by
    simpa only [glueGraph_adj, restrictWangTilingPart_tile] using hab

private def dirReq {Θ S α : Type*} (sharp : α) (proj : WangTile Θ S → α)
    (cells : List (ℤ × ℤ)) (placed : List ((ℤ × ℤ) × WangTile Θ S)) (d : ℤ × ℤ) : Option α :=
  if d ∈ cells then match placed.find? (fun p ↦ decide (p.1 = d)) with
    | some (_, tw) => some (proj tw) | none => none
  else some sharp

private def matchOpt {α : Type*} [DecidableEq α] (req : Option α) (x : α) : Bool :=
  match req with | none => true | some y => decide (y = x)

private def matchCell {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    (sharpΘ : Θ) (sharpS : S) (cells : List (ℤ × ℤ))
    (placed : List ((ℤ × ℤ) × WangTile Θ S)) (c : ℤ × ℤ) (t : WangTile Θ S) : Bool :=
  matchOpt (dirReq sharpΘ WangTile.right cells placed (c.1 - 1, c.2)) t.left &&
  matchOpt (dirReq sharpΘ WangTile.left cells placed (c.1 + 1, c.2)) t.right &&
  matchOpt (dirReq sharpS WangTile.bottom cells placed (c.1, c.2 + 1)) t.top &&
  matchOpt (dirReq sharpS WangTile.top cells placed (c.1, c.2 - 1)) t.bottom

private def countRegionAux {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    (sharpΘ : Θ) (sharpS : S) (cells : List (ℤ × ℤ)) (tiles : List (WangTile Θ S))
    (rem : List (ℤ × ℤ)) (placed : List ((ℤ × ℤ) × WangTile Θ S)) : ℕ :=
  match rem with
  | [] => 1
  | c :: cs => ((tiles.filter fun tw ↦ matchCell sharpΘ sharpS cells placed c tw).map
      fun tw ↦ countRegionAux sharpΘ sharpS cells tiles cs ((c, tw) :: placed)).sum

private def countRegion {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    (sharpΘ : Θ) (sharpS : S) (cells : List (ℤ × ℤ)) (tiles : List (WangTile Θ S)) : ℕ :=
  countRegionAux sharpΘ sharpS cells tiles cells []

private def PlacedValid {Θ S : Type*} (sharpΘ : Θ) (sharpS : S) (cells : List (ℤ × ℤ))
    (placed : List ((ℤ × ℤ) × WangTile Θ S)) : Prop :=
  (placed.map Prod.fst).Nodup ∧ (∀ p ∈ placed, p.1 ∈ cells ∧
    ((p.1.1 - 1, p.1.2) ∉ cells → p.2.left = sharpΘ) ∧
    ((p.1.1 + 1, p.1.2) ∉ cells → p.2.right = sharpΘ) ∧
    ((p.1.1, p.1.2 + 1) ∉ cells → p.2.top = sharpS) ∧
    ((p.1.1, p.1.2 - 1) ∉ cells → p.2.bottom = sharpS)) ∧
  (∀ p ∈ placed, ∀ q ∈ placed, (q.1 = (p.1.1 + 1, p.1.2) → p.2.right = q.2.left) ∧
    (q.1 = (p.1.1, p.1.2 + 1) → p.2.top = q.2.bottom))

private lemma find?_eq_some_of_mem_of_nodup {α β : Type*} [DecidableEq α]
    {L : List (α × β)} (hnd : (L.map Prod.fst).Nodup) {p : α × β} (hp : p ∈ L) :
    L.find? (fun q ↦ decide (q.1 = p.1)) = some p := by
  induction L with
  | nil => simp at hp
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at hnd; rw [List.find?_cons]
    rcases List.mem_cons.mp hp with rfl | hpas
    · simp
    · simp only [show a.1 ≠ p.1 from fun h ↦ hnd.1 (List.mem_map.mpr ⟨p, hpas, h.symm⟩)]
      exact ih hnd.2 hpas

private lemma matchOpt_dirReq_eq {Θ S α : Type*} [DecidableEq α]
    {cells : List (ℤ × ℤ)} {placed : List ((ℤ × ℤ) × WangTile Θ S)}
    (hmem : ∀ p ∈ placed, p.1 ∈ cells) (hnd : (placed.map Prod.fst).Nodup)
    {sh : α} (pr : WangTile Θ S → α) {d : ℤ × ℤ} {v : α}
    (hm' : matchOpt (dirReq sh pr cells placed d) v = true) :
    (d ∉ cells → v = sh) ∧ (∀ q ∈ placed, q.1 = d → pr q.2 = v) := by
  dsimp only [dirReq, matchOpt] at hm'; refine ⟨fun hn ↦ ?_, fun q hq hqd ↦ ?_⟩
  · simp only [hn, ↓reduceIte, decide_eq_true_eq] at hm'; exact hm'.symm
  · simp only [hqd ▸ hmem q hq, ↓reduceIte, hqd ▸ find?_eq_some_of_mem_of_nodup hnd hq,
      decide_eq_true_eq] at hm'; exact hm'

private lemma placedValid_cons {Θ S : Type*} [DecidableEq Θ] [DecidableEq S]
    {sharpΘ : Θ} {sharpS : S} {cells : List (ℤ × ℤ)}
    {placed : List ((ℤ × ℤ) × WangTile Θ S)} {c : ℤ × ℤ} {t : WangTile Θ S}
    (hv : PlacedValid sharpΘ sharpS cells placed) (hc : c ∈ cells)
    (hcnot : c ∉ placed.map Prod.fst) (hm : matchCell sharpΘ sharpS cells placed c t = true) :
    PlacedValid sharpΘ sharpS cells ((c, t) :: placed) := by
  rcases hv with ⟨hnd, hmem, hm2⟩
  simp only [matchCell, Bool.and_eq_true] at hm
  have hL := matchOpt_dirReq_eq (fun p hp ↦ (hmem p hp).1) hnd WangTile.right hm.1.1.1
  have hR := matchOpt_dirReq_eq (fun p hp ↦ (hmem p hp).1) hnd WangTile.left hm.1.1.2
  have hT := matchOpt_dirReq_eq (fun p hp ↦ (hmem p hp).1) hnd WangTile.bottom hm.1.2
  have hB := matchOpt_dirReq_eq (fun p hp ↦ (hmem p hp).1) hnd WangTile.top hm.2
  refine ⟨List.nodup_cons.mpr ⟨hcnot, hnd⟩, fun p hp ↦ (List.mem_cons.mp hp).elim
    (fun h ↦ h ▸ ⟨hc, hL.1, hR.1, hT.1, hB.1⟩) (hmem p), fun p hp q hq ↦ ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨fun h ↦ absurd (congrArg Prod.fst h) (by dsimp; omega),
      fun h ↦ absurd (congrArg Prod.snd h) (by dsimp; omega)⟩
  · exact ⟨fun h ↦ (hR.2 q hq h).symm, fun h ↦ (hT.2 q hq h).symm⟩
  · exact ⟨fun h ↦ hL.2 p hp (by dsimp at h; rw [Prod.ext_iff] at h ⊢; omega),
      fun h ↦ hB.2 p hp (by dsimp at h; rw [Prod.ext_iff] at h ⊢; omega)⟩
  · exact hm2 p hp q hq

private lemma matchDir_of_tiling {Θ S α : Type*} [DecidableEq α] {sharpΘ : Θ} {sharpS : S}
    {cells : List (ℤ × ℤ)} {placed : List ((ℤ × ℤ) × WangTile Θ S)}
    (t : RegionWangTiling Θ S cells.toFinset sharpΘ sharpS)
    (hagree : ∀ p ∈ placed, ∀ hp : p.1 ∈ cells.toFinset, t.tile ⟨p.1, hp⟩ = p.2)
    (sharp : α) (proj : WangTile Θ S → α) (d : ℤ × ℤ) (v : α)
    (hbd : d ∉ cells → v = sharp) (hm : ∀ hd : d ∈ cells.toFinset, proj (t.tile ⟨d, hd⟩) = v) :
    matchOpt (dirReq sharp proj cells placed d) v = true := by
  dsimp only [dirReq, matchOpt]; by_cases hmem : d ∈ cells
  · simp only [hmem, ↓reduceIte]; cases hf : placed.find? (fun p ↦ decide (p.1 = d)) with
    | none => rfl
    | some q =>
      have hq1 : q.1 = d := of_decide_eq_true
        (List.find?_some (p := fun (p : (ℤ × ℤ) × WangTile Θ S) ↦ decide (p.1 = d)) hf)
      have hd := List.mem_toFinset.mpr hmem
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
  refine ⟨⟨⟨matchDir_of_tiling t hagree sharpΘ WangTile.right _ _
      (fun h ↦ t.bdry_left ⟨c, hc⟩ (by simpa [List.mem_toFinset] using h))
      (fun hd ↦ t.match_right ⟨_, hd⟩ ⟨c, hc⟩ (Prod.ext (by dsimp; omega) rfl)),
    matchDir_of_tiling t hagree sharpΘ WangTile.left _ _
      (fun h ↦ t.bdry_right ⟨c, hc⟩ (by simpa [List.mem_toFinset] using h))
      (fun hd ↦ (t.match_right ⟨c, hc⟩ ⟨_, hd⟩ rfl).symm)⟩,
    matchDir_of_tiling t hagree sharpS WangTile.bottom _ _
      (fun h ↦ t.bdry_top ⟨c, hc⟩ (by simpa [List.mem_toFinset] using h))
      (fun hd ↦ (t.match_top ⟨c, hc⟩ ⟨_, hd⟩ rfl).symm)⟩,
    matchDir_of_tiling t hagree sharpS WangTile.top _ _
      (fun h ↦ t.bdry_bottom ⟨c, hc⟩ (by simpa [List.mem_toFinset] using h))
      (fun hd ↦ t.match_top ⟨_, hd⟩ ⟨c, hc⟩ (Prod.ext rfl (by dsimp; omega)))⟩

private lemma sigma_subtype_ext {α β : Type*} {Q : α → β → Prop}
    {x y : Σ a : α, { b : β // Q a b }} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨_, ⟨_, _⟩⟩; rcases y with ⟨_, ⟨_, _⟩⟩; dsimp at h1 h2; subst h1 h2; rfl

private lemma countRegionAux_eq {Θ S : Type*} [Fintype Θ] [Fintype S]
    [DecidableEq Θ] [DecidableEq S] (sharpΘ : Θ) (sharpS : S) (cells : List (ℤ × ℤ))
    (tiles : List (WangTile Θ S)) (htiles : tiles.Nodup)
    (rem : List (ℤ × ℤ)) (placed : List ((ℤ × ℤ) × WangTile Θ S))
    (hrem_nd : rem.Nodup) (hdisj : ∀ x, x ∈ rem → x ∉ placed.map Prod.fst)
    (hsub : ∀ x, x ∈ rem → x ∈ cells)
    (hcov : ∀ x, x ∈ cells ↔ x ∈ rem ∨ x ∈ placed.map Prod.fst)
    (hvalid : PlacedValid sharpΘ sharpS cells placed)
    (hplaced_tiles : ∀ p ∈ placed, p.2 ∈ tiles) :
    countRegionAux sharpΘ sharpS cells tiles rem placed =
      Fintype.card { t : RegionWangTiling Θ S cells.toFinset sharpΘ sharpS //
        (∀ u, t.tile u ∈ tiles) ∧
        (∀ p ∈ placed, ∀ hp : p.1 ∈ cells.toFinset, t.tile ⟨p.1, hp⟩ = p.2) } := by
  classical
  induction rem generalizing placed with
  | nil =>
    rw [countRegionAux]
    have hcov_pl (x : ℤ × ℤ) : x ∈ cells.toFinset ↔ x ∈ placed.map Prod.fst := by
      simp [List.mem_toFinset, hcov x]
    let getTile (x : cells.toFinset) : WangTile Θ S :=
      match placed.find? (fun p ↦ decide (p.1 = x.1)) with
      | some (_, tw) => tw | none => ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩
    have hget (p : (ℤ × ℤ) × WangTile Θ S) (hp : p ∈ placed) (hp' : p.1 ∈ cells.toFinset) :
        getTile ⟨p.1, hp'⟩ = p.2 := by
      dsimp [getTile]; rw [find?_eq_some_of_mem_of_nodup hvalid.1 hp]
    have hmem_pl (x : cells.toFinset) : ∃ p ∈ placed, p.1 = x.1 ∧ getTile x = p.2 := by
      obtain ⟨p, hp, hpx⟩ := List.mem_map.mp ((hcov_pl x.1).mp x.2)
      exact ⟨p, hp, hpx, by
        rw [show x = ⟨p.1, List.mem_toFinset.mpr (hvalid.2.1 p hp).1⟩ from Subtype.ext hpx.symm]
        exact hget p hp _⟩
    let t0 : RegionWangTiling Θ S cells.toFinset sharpΘ sharpS :=
      { tile := getTile
        match_right := fun p q hq ↦ let ⟨_, hp', hp1, hp2⟩ := hmem_pl p
          let ⟨_, hq', hq1, hq2⟩ := hmem_pl q
          hp2.symm ▸ hq2.symm ▸ (hvalid.2.2 _ hp' _ hq').1 (by rw [hp1, hq1, hq])
        match_top := fun p q hq ↦ let ⟨_, hp', hp1, hp2⟩ := hmem_pl p
          let ⟨_, hq', hq1, hq2⟩ := hmem_pl q
          hp2.symm ▸ hq2.symm ▸ (hvalid.2.2 _ hp' _ hq').2 (by rw [hp1, hq1, hq])
        bdry_left := fun p hp ↦ let ⟨_, hp', hp1, hp2⟩ := hmem_pl p; hp2 ▸
          (hvalid.2.1 _ hp').2.1 (by simpa [hp1, List.mem_toFinset] using hp)
        bdry_right := fun p hp ↦ let ⟨_, hp', hp1, hp2⟩ := hmem_pl p; hp2 ▸
          (hvalid.2.1 _ hp').2.2.1 (by simpa [hp1, List.mem_toFinset] using hp)
        bdry_top := fun p hp ↦ let ⟨_, hp', hp1, hp2⟩ := hmem_pl p; hp2 ▸
          (hvalid.2.1 _ hp').2.2.2.1 (by simpa [hp1, List.mem_toFinset] using hp)
        bdry_bottom := fun p hp ↦ let ⟨_, hp', hp1, hp2⟩ := hmem_pl p; hp2 ▸
          (hvalid.2.1 _ hp').2.2.2.2 (by simpa [hp1, List.mem_toFinset] using hp) }
    have hall_in (u : cells.toFinset) : t0.tile u ∈ tiles := by
      obtain ⟨p, hp, _, hpu⟩ := hmem_pl u
      rw [show t0.tile u = getTile u from rfl, hpu]; exact hplaced_tiles p hp
    have ht_eq0 (t : RegionWangTiling Θ S cells.toFinset sharpΘ sharpS)
        (ht_a : ∀ p ∈ placed, ∀ hp : p.1 ∈ cells.toFinset, t.tile ⟨p.1, hp⟩ = p.2) : t = t0 := by
      apply RegionWangTiling.ext; funext u; obtain ⟨p, hp, hpu, _⟩ := hmem_pl u
      rw [show u = ⟨p.1, List.mem_toFinset.mpr (hvalid.2.1 p hp).1⟩ from Subtype.ext hpu.symm,
        ht_a p hp _, show t0.tile _ = getTile _ from rfl, hget p hp _]
    exact (Fintype.card_eq_one_iff.mpr ⟨⟨t0, hall_in, hget⟩,
      fun ⟨_, _, ht_a⟩ ↦ Subtype.ext (ht_eq0 _ ht_a)⟩).symm
  | cons c cs ih =>
    rw [countRegionAux]
    obtain ⟨hc_not_cs, hcs_nd⟩ := List.nodup_cons.mp hrem_nd
    have hc_cells : c ∈ cells := hsub c List.mem_cons_self
    have hc_not_pl : c ∉ placed.map Prod.fst := hdisj c List.mem_cons_self
    let filt := tiles.filter fun tw ↦ matchCell sharpΘ sharpS cells placed c tw
    rw [← List.sum_toFinset _ (htiles.sublist List.filter_sublist), ← Finset.sum_coe_sort _]
    let Sub (pl : List ((ℤ × ℤ) × WangTile Θ S)) :=
      { t : RegionWangTiling Θ S cells.toFinset sharpΘ sharpS // (∀ u, t.tile u ∈ tiles) ∧
        (∀ p ∈ pl, ∀ hp : p.1 ∈ cells.toFinset, t.tile ⟨p.1, hp⟩ = p.2) }
    have hmem_filt (t : Sub placed) :
        ∃ tw : filt.toFinset, tw.1 = t.1.tile ⟨c, List.mem_toFinset.mpr hc_cells⟩ :=
      ⟨⟨_, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨t.2.1 ⟨c, List.mem_toFinset.mpr hc_cells⟩,
         matchCell_of_tiling t.1 t.2.2 (List.mem_toFinset.mpr hc_cells)⟩)⟩, rfl⟩
    let equivSigma : Sub placed ≃ Σ tw : filt.toFinset, Sub ((c, tw.1) :: placed) :=
      { toFun := fun t ↦ ⟨(hmem_filt t).choose, ⟨t.1, t.2.1, fun q hq hqc ↦
          (List.mem_cons.mp hq).elim (fun h ↦ h ▸ (hmem_filt t).choose_spec.symm)
            fun h ↦ t.2.2 q h hqc⟩⟩
        invFun := fun ⟨_, t⟩ ↦ ⟨t.1, t.2.1, fun q hq hqc ↦ t.2.2 q (List.mem_cons_of_mem _ hq) hqc⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨tw, t⟩ ↦ sigma_subtype_ext (Subtype.ext
          ((hmem_filt ⟨t.1, t.2.1,
            fun q hq ↦ t.2.2 q (List.mem_cons_of_mem _ hq)⟩).choose_spec.trans
            (t.2.2 (c, tw.1) List.mem_cons_self (List.mem_toFinset.mpr hc_cells)))) rfl }
    rw [Fintype.card_congr equivSigma, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun tw _ ↦ ?_
    have hp_filt := List.mem_filter.mp (List.mem_toFinset.mp tw.2)
    refine ih ((c, tw.1) :: placed) hcs_nd (fun x hx hxp ↦ ?_)
      (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx))
      (fun x ↦ by rw [hcov x, List.mem_cons, List.map_cons, List.mem_cons]; tauto)
      (placedValid_cons hvalid hc_cells hc_not_pl hp_filt.2)
      (fun q hq ↦ (List.mem_cons.mp hq).elim (fun h ↦ h ▸ hp_filt.1) (hplaced_tiles q))
    rw [List.map_cons, List.mem_cons] at hxp
    exact hxp.elim (fun h ↦ hc_not_cs (by dsimp only at h; exact h ▸ hx))
      (hdisj x (List.mem_cons_of_mem _ hx))

private theorem countRegion_eq_irred_card {Θ S : Type*} [Fintype Θ] [Fintype S]
    [DecidableEq Θ] [DecidableEq S] (sharpΘ : Θ) (sharpS : S)
    (hFlow : Θ → ℤ) (vFlow : S → ℤ) (hSharpH : hFlow sharpΘ = 0) (hSharpV : vFlow sharpS = 0)
    (hNeH : ∀ θ, θ ≠ sharpΘ → hFlow θ ≠ 0) (hNeV : ∀ s, s ≠ sharpS → vFlow s ≠ 0)
    (cells : List (ℤ × ℤ)) (hcells : cells.Nodup) (hne : cells ≠ []) (hlen : cells.length ≤ 3)
    (tiles : List (WangTile Θ S)) (htiles : tiles.Nodup)
    (hTileFlow : tiles.all (flowTreeBool hFlow vFlow) = true) :
    countRegion sharpΘ sharpS cells tiles =
      Fintype.card { t : IrreducibleWangTiling Θ S cells.toFinset sharpΘ sharpS //
        ∀ u : cells.toFinset, t.1.tile u ∈ tiles } := by
  classical
  have h := countRegionAux_eq sharpΘ sharpS cells tiles htiles cells [] hcells (by simp)
    (fun _ h ↦ h) (fun _ ↦ by simp) ⟨List.nodup_nil, by simp, by simp⟩ (by simp)
  rw [countRegion, h]
  have hPne : cells.toFinset.Nonempty := by
    cases cells with | nil => exact False.elim (hne rfl) | cons a _ => exact ⟨a, by simp⟩
  have hPcard : cells.toFinset.card ≤ 3 := by rwa [List.toFinset_card_of_nodup hcells]
  refine Fintype.card_congr
    { toFun := fun t ↦ ⟨⟨t.1, hPne, connected_of_flow_tree_le_three hFlow vFlow hSharpH hSharpV
        hNeH hNeV hPne hPcard t.1 fun u ↦ by
          have hok := List.all_eq_true.mp hTileFlow (t.1.tile u) (t.2.1 u)
          simpa only [FlowTreeOk, flowTreeBool, Bool.or_eq_true,
            decide_eq_true_eq] using hok⟩, t.2.1⟩
      invFun := fun t ↦ ⟨t.1.1, t.2, by simp⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

end FlowAndCounter

/-! ### Completeness of Normalized 2- and 3-Ominoes and Small-Base Verification -/

section SmallBaseCheck

private def fixed23NormLists : List (List (ℤ × ℤ)) :=
  [[(0, 0), (0, 1)], [(0, 0), (1, 0)], [(0, 0), (0, 1), (0, 2)], [(0, 0), (1, 0), (2, 0)],
   [(0, 0), (0, 1), (1, 0)], [(0, 0), (1, 0), (1, 1)],
   [(0, 1), (1, 0), (1, 1)], [(0, 0), (0, 1), (1, 1)]]

private lemma fixed23NormLists_props :
    fixed23NormLists.all (fun L ↦ decide L.Nodup && decide (L ≠ []) &&
      decide (L.length ≤ 3)) = true := by decide

private lemma exists_adj_of_walk {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (w : G.Walk u v) : ∃ z, G.Adj u z := by
  cases w with | nil => exact False.elim (hne rfl) | @cons _ z _ h _ => exact ⟨z, h⟩

private lemma exists_fixed23NormList_of_isPolyomino {P : Finset (ℤ × ℤ)}
    (hpoly : IsPolyomino P) (hcard : P.card = 2 ∨ P.card = 3) (hnorm : normalizePoly P = P) :
    ∃ L ∈ fixed23NormLists, L.toFinset = P := by
  let dirs : List (ℤ × ℤ) := [(1, 0), (-1, 0), (0, 1), (0, -1)]
  have hdir_mem : ∀ x y : ℤ × ℤ, gridGraphZ2.Adj x y → y - x ∈ dirs := fun ⟨x1, x2⟩ ⟨y1, y2⟩ h ↦ by
    rw [gridGraphZ2_adj] at h
    simp only [dirs, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff,
      Prod.fst_sub, Prod.snd_sub]
    dsimp at h ⊢; omega
  have hnorm_trans (v : ℤ × ℤ) : normalizePoly (P.map (translateEquiv v).toEmbedding) = P :=
    (normalizePoly_translate v P).trans hnorm
  rcases hcard with hc2 | hc3
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
    have hadj : gridGraphZ2.Adj a b := by
      obtain ⟨w⟩ := hpoly.connected ⟨a, by simp⟩ ⟨b, by simp⟩
      obtain ⟨⟨z, hz⟩, haz⟩ := exists_adj_of_walk (fun h ↦ hab (congrArg Subtype.val h)) w
      rcases Finset.mem_insert.mp hz with rfl | hzb
      · exact False.elim ((polyominoGraph _).loopless.irrefl _ haz)
      · rw [Finset.mem_singleton] at hzb; exact hzb ▸ polyominoGraph_adj.mp haz
    have hcheck2 : dirs.all (fun d ↦ normList [(0, 0), d] ∈ fixed23NormLists) = true := by decide
    refine ⟨normList [(0, 0), b - a],
      of_decide_eq_true (List.all_eq_true.mp hcheck2 (b - a) (hdir_mem a b hadj)), ?_⟩
    rw [toFinset_normList, ← hnorm_trans (-a)]; congr 1; ext ⟨x, y⟩; simp [Prod.ext_iff]; omega
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc3
    have hnb (u v w : ℤ × ℤ) (hu : u ∈ ({a, b, c} : Finset _)) (hv : v ∈ ({a, b, c} : Finset _))
        (huv : u ≠ v) (hmem : ∀ z ∈ ({a, b, c} : Finset _), z = u ∨ z = v ∨ z = w) :
        gridGraphZ2.Adj u v ∨ gridGraphZ2.Adj u w := by
      obtain ⟨wk⟩ := hpoly.connected ⟨u, hu⟩ ⟨v, hv⟩
      obtain ⟨z, hz⟩ := exists_adj_of_walk (fun h ↦ huv (congrArg Subtype.val h)) wk
      have hne : z.1 ≠ u := fun h ↦
        (polyominoGraph _).loopless.irrefl ⟨u, hu⟩ ((Subtype.ext h : z = ⟨u, hu⟩) ▸ hz)
      rcases hmem z.1 z.2 with h | rfl | rfl
      exacts [False.elim (hne h), Or.inl (polyominoGraph_adj.mp hz),
        Or.inr (polyominoGraph_adj.mp hz)]
    have hnb1 := hnb a b c (by simp) (by simp) hab fun z hz ↦ by simpa using hz
    have hnb2 := hnb b a c (by simp) (by simp) hab.symm fun z hz ↦ by simp at hz; tauto
    have hnb3 := hnb c a b (by simp) (by simp) hac.symm fun z hz ↦ by simp at hz; tauto
    have hcenter : ∃ x y z : ℤ × ℤ, x ≠ z ∧ ({a, b, c} : Finset (ℤ × ℤ)) = {x, y, z} ∧
        gridGraphZ2.Adj y x ∧ gridGraphZ2.Adj y z := by
      rcases hnb1 with h1 | h1 <;> rcases hnb2 with h2 | h2 <;> rcases hnb3 with h3 | h3
      exacts [⟨b, a, c, hbc, Finset.insert_comm a b {c}, h1, h3.symm⟩,
        ⟨a, b, c, hac, rfl, h2, h3.symm⟩, ⟨b, a, c, hbc, Finset.insert_comm a b {c}, h1, h3.symm⟩,
        ⟨a, b, c, hac, rfl, h1.symm, h2⟩, ⟨b, a, c, hbc, Finset.insert_comm a b {c}, h2.symm, h1⟩,
        ⟨a, c, b, hab, congrArg (insert a) (Finset.pair_comm b c), h1.symm, h3⟩,
        ⟨a, c, b, hab, congrArg (insert a) (Finset.pair_comm b c), h3, h2.symm⟩,
        ⟨a, c, b, hab, congrArg (insert a) (Finset.pair_comm b c), h1.symm, h2.symm⟩]
    obtain ⟨x, y, z, hxz, hPeq, hyx, hyz_adj⟩ := hcenter
    have hcheck3 : dirs.all (fun d₁ ↦ dirs.all (fun d₂ ↦
        decide (d₁ = d₂) || decide (normList [(0, 0), d₁, d₂] ∈ fixed23NormLists))) = true := by
      decide
    have hmem3 := List.all_eq_true.mp (List.all_eq_true.mp hcheck3 (x - y) (hdir_mem y x hyx))
      (z - y) (hdir_mem y z hyz_adj)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hmem3
    refine ⟨normList [(0, 0), x - y, z - y],
      hmem3.resolve_left (fun h ↦ hxz (sub_left_inj.mp h)), ?_⟩
    rw [toFinset_normList, ← hnorm_trans (-y), hPeq]; congr 1; ext w
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_map,
      Equiv.toEmbedding_apply, translateEquiv_apply, Finset.mem_insert, Finset.mem_singleton,
      sub_eq_add_neg]; constructor
    · rintro (rfl | rfl | rfl) <;>
        [exact ⟨y, Or.inr (Or.inl rfl), add_neg_cancel y⟩; exact ⟨x, Or.inl rfl, rfl⟩;
         exact ⟨z, Or.inr (Or.inr rfl), rfl⟩]
    · rintro ⟨u, rfl | rfl | rfl, rfl⟩ <;>
        [exact Or.inr (Or.inl rfl); exact Or.inl (add_neg_cancel _); exact Or.inr (Or.inr rfl)]

private lemma fixed23NormLists_norm :
    fixed23NormLists.all (fun L ↦ decide (normList L = L)) = true := by decide

private lemma isWangDecomposition_of_smallBase {Θ S : Type} [Finite Θ] [Finite S]
    [DecidableEq Θ] [DecidableEq S] (sharpΘ : Θ) (sharpS : S)
    (hFlow : Θ → ℤ) (vFlow : S → ℤ) (hSharpH : hFlow sharpΘ = 0) (hSharpV : vFlow sharpS = 0)
    (hNeH : ∀ θ, θ ≠ sharpΘ → hFlow θ ≠ 0) (hNeV : ∀ s, s ≠ sharpS → vFlow s ≠ 0)
    (tiles : List (WangTile Θ S)) (htiles : tiles.Nodup)
    (hTileFlow : tiles.all (flowTreeBool hFlow vFlow) = true) (raw : List (List (ℤ × ℤ)))
    (hRaw : raw.all (fun R ↦
      isChainList R && decide R.Nodup && decide (R.length = 2 ∨ R.length = 3)) = true)
    (hCheck : fixed23NormLists.all (fun L ↦
      decide (countRegion sharpΘ sharpS L tiles =
        if raw.any (fun R ↦ decide (L ∈ normOrientList R)) then 1 else 0)) = true) :
    IsWangDecomposition sharpΘ sharpS { w | w ∈ tiles } { Q | Q ∈ raw.map List.toFinset } := by
  have : Fintype Θ := Fintype.ofFinite Θ; have : Fintype S := Fintype.ofFinite S
  refine isWangDecomposition_of_normalized fun N _ hNnorm ↦ ?_
  have hflow_ok {P : Finset (ℤ × ℤ)} (t : IrreducibleWangTiling Θ S P sharpΘ sharpS)
      (ht : ∀ u : P, t.1.tile u ∈ ({ w | w ∈ tiles } : Set _)) :
      IsPolyomino P ∧ (P.card = 2 ∨ P.card = 3) :=
    ⟨t.isPolyomino, card_two_or_three_of_flow_tree hFlow vFlow hSharpH hSharpV hNeH hNeV t
      fun u ↦ by
        have hok := List.all_eq_true.mp hTileFlow (t.1.tile u) (ht u)
        simpa only [FlowTreeOk, flowTreeBool, Bool.or_eq_true, decide_eq_true_eq] using hok⟩
  have hM_ok : ∀ Q ∈ ({ Q | Q ∈ raw.map List.toFinset } : Set _),
      IsPolyomino Q ∧ (Q.card = 2 ∨ Q.card = 3) := fun Q hQ ↦ by
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hQ
    have hRp := List.all_eq_true.mp hRaw R hR
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hRp
    refine ⟨isPolyomino_toFinset_of_isChainList hRp.1.1, ?_⟩
    rw [List.toFinset_card_of_nodup hRp.1.2]; exact hRp.2
  by_cases hPoly : IsPolyomino N ∧ (N.card = 2 ∨ N.card = 3)
  · obtain ⟨L, hL, rfl⟩ := exists_fixed23NormList_of_isPolyomino hPoly.1 hPoly.2 hNnorm
    have hLp := List.all_eq_true.mp fixed23NormLists_props L hL
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hLp
    have hLnorm : normList L = L :=
      of_decide_eq_true (List.all_eq_true.mp fixed23NormLists_norm L hL)
    have hcard : Fintype.card { t : IrreducibleWangTiling Θ S L.toFinset sharpΘ sharpS //
        ∀ u : L.toFinset, t.1.tile u ∈ tiles } =
        if raw.any (fun R ↦ decide (L ∈ normOrientList R)) then 1 else 0 := by
      rw [← countRegion_eq_irred_card sharpΘ sharpS hFlow vFlow hSharpH hSharpV hNeH hNeV
        L hLp.1.1 hLp.1.2 hLp.2 tiles htiles hTileFlow]
      exact of_decide_eq_true (List.all_eq_true.mp hCheck L hL)
    have hMiff : (∃ Q ∈ ({ Q | Q ∈ raw.map List.toFinset } : Set _),
        RotCongruent Q L.toFinset) ↔ raw.any (fun R ↦ decide (L ∈ normOrientList R)) = true := by
      simp only [Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and,
        rotCongruent_toFinset_iff_normList, hLnorm, List.any_eq_true, decide_eq_true_eq]
    rw [hMiff]; constructor
    · intro htrue; simp only [htrue, ↓reduceIte] at hcard
      obtain ⟨⟨t₀, ht₀⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hcard
      exact ⟨t₀, ht₀, fun t ht ↦ congrArg Subtype.val (huniq ⟨t, ht⟩)⟩
    · intro hfalse
      simp only [Bool.eq_false_iff.mpr hfalse, Bool.false_eq_true, ↓reduceIte] at hcard
      intro t ht; exact (Fintype.card_eq_zero_iff.mp hcard).false ⟨t, ht⟩
  · refine ⟨fun ⟨Q, hQM, hc⟩ ↦ ?_, fun _ t ht ↦ hPoly (hflow_ok t ht)⟩
    obtain ⟨hQp, _⟩ := hM_ok Q hQM
    exact False.elim (hPoly ⟨hc.isPolyomino_iff.mp hQp, by rwa [← hc.card_eq]⟩)

/-- Relabel horizontal edge characters of a Wang tile via `f : Θ₁ → Θ₂`. -/
def mapTileH {Θ₁ Θ₂ S : Type*} (f : Θ₁ → Θ₂) (w : WangTile Θ₁ S) : WangTile Θ₂ S :=
  ⟨f w.left, w.top, w.bottom, f w.right⟩

lemma mapTileH_def {Θ₁ Θ₂ S : Type*} (f : Θ₁ → Θ₂) :
    mapTileH (S := S) f = fun w ↦ ⟨f w.left, w.top, w.bottom, f w.right⟩ := by rfl

@[simp, grind =] lemma mapTileH_apply {Θ₁ Θ₂ S : Type*} (f : Θ₁ → Θ₂) (w : WangTile Θ₁ S) :
    mapTileH f w = ⟨f w.left, w.top, w.bottom, f w.right⟩ := by rfl

private def pushIrredH {Θ₁ Θ₂ S : Type*} {P : Finset (ℤ × ℤ)} {sharpΘ₁ : Θ₁} {sharpΘ₂ : Θ₂}
    {sharpS : S} (f : Θ₁ → Θ₂) (hf_zero : ∀ θ, f θ = sharpΘ₂ ↔ θ = sharpΘ₁)
    (t : IrreducibleWangTiling Θ₁ S P sharpΘ₁ sharpS) :
    IrreducibleWangTiling Θ₂ S P sharpΘ₂ sharpS :=
  have hf0 : f sharpΘ₁ = sharpΘ₂ := (hf_zero sharpΘ₁).mpr rfl
  let t' : RegionWangTiling Θ₂ S P sharpΘ₂ sharpS :=
    { tile := fun u ↦ mapTileH f (t.1.tile u)
      match_right := fun p q hq ↦ by simp [t.1.match_right p q hq]
      match_top := fun p q hq ↦ t.1.match_top p q hq
      bdry_left := fun p hp ↦ by simp [t.1.bdry_left p hp, hf0]
      bdry_right := fun p hp ↦ by simp [t.1.bdry_right p hp, hf0]
      bdry_top := fun p hp ↦ t.1.bdry_top p hp, bdry_bottom := fun p hp ↦ t.1.bdry_bottom p hp }
  ⟨t', t.2.1, t.2.2.mono fun a b hab ↦ by
    rw [glueGraph_adj] at hab ⊢
    rcases hab with ⟨h, hn⟩ | ⟨h, hn⟩ | ⟨h, hn⟩ | ⟨h, hn⟩
    exacts [Or.inl ⟨h, fun heq ↦ hn ((hf_zero _).mp heq)⟩,
      Or.inr (Or.inl ⟨h, fun heq ↦ hn ((hf_zero _).mp heq)⟩),
      Or.inr (Or.inr (Or.inl ⟨h, hn⟩)), Or.inr (Or.inr (Or.inr ⟨h, hn⟩))]⟩

private lemma isWangDecomposition_mapH_inj {Θ₁ Θ₂ S : Type*} {sharpΘ₁ : Θ₁} {sharpΘ₂ : Θ₂}
    {sharpS : S} {T : Set (WangTile Θ₁ S)} {M : Set (Finset (ℤ × ℤ))}
    (f : Θ₁ → Θ₂) (hf : Function.Injective f) (hf0 : f sharpΘ₁ = sharpΘ₂)
    (h : IsWangDecomposition sharpΘ₁ sharpS T M) :
    IsWangDecomposition sharpΘ₂ sharpS (mapTileH f '' T) M := by
  have hf_zero (θ : Θ₁) : f θ = sharpΘ₂ ↔ θ = sharpΘ₁ :=
    ⟨fun h1 ↦ hf (h1.trans hf0.symm), fun h1 ↦ h1 ▸ hf0⟩
  have pull {P : Finset (ℤ × ℤ)} (t : IrreducibleWangTiling Θ₂ S P sharpΘ₂ sharpS)
      (ht : ∀ u : P, t.1.tile u ∈ mapTileH f '' T) :
      ∃ t₁ : IrreducibleWangTiling Θ₁ S P sharpΘ₁ sharpS,
        (∀ u : P, t₁.1.tile u ∈ T) ∧ pushIrredH f hf_zero t₁ = t := by
    let g : P → WangTile Θ₁ S := fun u ↦ (ht u).choose
    have hgw (u : P) : mapTileH f (g u) = t.1.tile u := (ht u).choose_spec.2
    let t₁_reg : RegionWangTiling Θ₁ S P sharpΘ₁ sharpS :=
      { tile := g
        match_right := fun p q hq ↦ hf (by simpa [← hgw] using t.1.match_right p q hq)
        match_top := fun p q hq ↦ by simpa [← hgw] using t.1.match_top p q hq
        bdry_left := fun p hp ↦ hf (by simpa [← hgw, hf0] using t.1.bdry_left p hp)
        bdry_right := fun p hp ↦ hf (by simpa [← hgw, hf0] using t.1.bdry_right p hp)
        bdry_top := fun p hp ↦ by simpa [← hgw] using t.1.bdry_top p hp
        bdry_bottom := fun p hp ↦ by simpa [← hgw] using t.1.bdry_bottom p hp }
    have hconn : (glueGraph t₁_reg).Connected := t.2.2.mono fun a b hab ↦ by
      rw [glueGraph_adj] at hab ⊢
      rcases hab with ⟨h, hn⟩ | ⟨h, hn⟩ | ⟨h, hn⟩ | ⟨h, hn⟩
      · exact Or.inl ⟨h, fun heq ↦
          hn (by rw [← hgw, mapTileH_apply]; exact (congrArg f heq).trans hf0)⟩
      · exact Or.inr (Or.inl ⟨h, fun heq ↦
          hn (by rw [← hgw, mapTileH_apply]; exact (congrArg f heq).trans hf0)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, fun heq ↦
          hn ((congrArg WangTile.top (hgw a)).symm.trans heq)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h, fun heq ↦
          hn ((congrArg WangTile.top (hgw b)).symm.trans heq)⟩))
    exact ⟨⟨t₁_reg, t.2.1, hconn⟩, fun u ↦ (ht u).choose_spec.1,
      Subtype.ext (RegionWangTiling.ext (funext hgw))⟩
  rw [isWangDecomposition_iff] at h ⊢; intro P hP; obtain ⟨h1, h2⟩ := h P hP
  refine ⟨fun hM ↦ ?_, fun hnM t ht ↦ let ⟨t₁, ht₁, _⟩ := pull t ht; h2 hnM t₁ ht₁⟩
  obtain ⟨t₁, ht₁, huniq⟩ := h1 hM
  refine ⟨pushIrredH f hf_zero t₁, fun u ↦ ⟨t₁.1.tile u, ht₁ u, rfl⟩, fun t ht ↦ ?_⟩
  obtain ⟨t₂, ht₂, rfl⟩ := pull t ht; rw [huniq t₂ ht₂]

private lemma isWangDecomposition_insert_squareO4_fin4 {T : Set (WangTile (Fin 4) (Fin 3))}
    {M : Set (Finset (ℤ × ℤ))} (h : IsWangDecomposition 0 0 T M)
    (htop : ∀ t : WangTile (Fin 4) (Fin 3), t.top = 1 → (t ∈ T ↔ t = ⟨0, 1, 0, 0⟩))
    (hnot : ∀ Q ∈ M, ¬ RotCongruent Q squareO4) :
    IsWangDecomposition (0 : Fin 5) (0 : Fin 3)
      (insert ⟨0, 0, 1, 4⟩ (insert ⟨4, 0, 1, 0⟩ (mapTileH Fin.castSucc '' T)))
      (insert squareO4 M) := by
  have hlifted := isWangDecomposition_mapH_inj Fin.castSucc (Fin.castSucc_injective 4) rfl h
  refine isWangDecomposition_insert_squareO4 hlifted (by decide) (by decide)
    (fun t ht ↦ ⟨by rintro ⟨w, hw, rfl⟩; rw [(htop w ht).mp hw]; rfl,
      fun hteq ↦ hteq ▸ ⟨⟨0, 1, 0, 0⟩, (htop _ rfl).mpr rfl, rfl⟩⟩)
    (fun t ⟨w, _, hw⟩ ↦ by
      have h4 (x : Fin 4) : Fin.castSucc x ≠ (4 : Fin 5) := by fin_cases x <;> decide
      exact hw ▸ ⟨h4 w.left, h4 w.right⟩) hnot

private lemma not_rotCongruent_squareO4_of_card_ne {Q : Finset (ℤ × ℤ)} (h : Q.card ≠ 4) :
    ¬ RotCongruent Q squareO4 := fun hc ↦ by
  have hc' := hc.card_eq; rw [isNOmino_squareO4.card_eq] at hc'; exact h hc'

private lemma insert_o4_fin4 {T : Set (WangTile (Fin 4) (Fin 3))}
    {M M_o4 : Set (Finset (ℤ × ℤ))} (h : IsWangDecomposition 0 0 T M)
    (htop : ∀ t : WangTile (Fin 4) (Fin 3), t.top = 1 → (t ∈ T ↔ t = ⟨0, 1, 0, 0⟩))
    (hcard : ∀ Q ∈ M, Q.card = 2 ∨ Q.card = 3) (hM_o4 : insert squareO4 M = M_o4) :
    IsWangDecomposition (0 : Fin 5) (0 : Fin 3)
      (insert ⟨0, 0, 1, 4⟩ (insert ⟨4, 0, 1, 0⟩ (mapTileH Fin.castSucc '' T))) M_o4 :=
  hM_o4 ▸ isWangDecomposition_insert_squareO4_fin4 h htop fun Q hQ ↦
    not_rotCongruent_squareO4_of_card_ne (by have := hcard Q hQ; omega)

end SmallBaseCheck

/-! ### Explicit Subsection 4.2 Examples and Erratum 5 -/

section Examples

private def fin3HFlow : Fin 3 → ℤ | 0 => 0 | _ => 1
private def fin2VFlow : Fin 2 → ℤ | 0 => 0 | 1 => 1
private def fin4HFlow : Fin 4 → ℤ | 0 => 0 | 1 => 1 | 2 => 2 | 3 => -1
private def fin3VFlow : Fin 3 → ℤ | 0 => 0 | 1 => 1 | 2 => 2

private lemma dominoI2_eq_list : dominoI2 = ([(0, 0), (0, 1)] : List (ℤ × ℤ)).toFinset := by
  ext ⟨x, y⟩; simp [dominoI2_def, mem_iOmino]; omega

private lemma straightI3_eq_list :
    straightI3 = ([(0, 0), (0, 1), (0, 2)] : List (ℤ × ℤ)).toFinset := by
  ext ⟨x, y⟩; simp [straightI3_def, mem_iOmino]; omega

private lemma rightL3_eq_list :
    rightL3 = ([(0, 1), (0, 0), (1, 0)] : List (ℤ × ℤ)).toFinset := by decide

private lemma top_one_iff_of_all {tiles : List (WangTile (Fin 4) (Fin 3))}
    (hmem : (⟨0, 1, 0, 0⟩ : WangTile (Fin 4) (Fin 3)) ∈ tiles)
    (hall : tiles.all (fun w ↦ !decide (w.top = 1) || decide (w = ⟨0, 1, 0, 0⟩)) = true) :
    ∀ t : WangTile (Fin 4) (Fin 3), t.top = 1 →
      (t ∈ ({ w | w ∈ tiles } : Set _) ↔ t = ⟨0, 1, 0, 0⟩) := fun t ht ↦ by
  refine ⟨fun hm ↦ ?_, fun h ↦ h ▸ hmem⟩
  have hp := List.all_eq_true.mp hall t hm
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hp
  exact hp.resolve_left (not_not.mpr ht)

private lemma list_toSet_eq {α : Type*} [DecidableEq α] {L₁ L₂ : List α}
    (h1 : L₁.all (fun x ↦ decide (x ∈ L₂)) = true)
    (h2 : L₂.all (fun x ↦ decide (x ∈ L₁)) = true) : ({ x | x ∈ L₁ } : Set α) = { x | x ∈ L₂ } :=
  Set.ext fun x ↦ ⟨fun hx ↦ of_decide_eq_true (List.all_eq_true.mp h1 x hx),
    fun hx ↦ of_decide_eq_true (List.all_eq_true.mp h2 x hx)⟩

/-- Shared `σ = 3, θ = 4` base Wang tile list covering any nonempty subset of `{I₂, I₃, L₃}`. -/
def smallBaseTiles (b2 b3 bL3 : Bool) : List (WangTile (Fin 4) (Fin 3)) :=
  (if b2 then [⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩] else []) ++
  (if b3 || bL3 then [⟨0, 0, 0, 2⟩, ⟨0, 0, 2, 0⟩] else []) ++
  (if b3 then [⟨2, 0, 0, 1⟩, ⟨0, 2, 1, 0⟩] else []) ++
  (if bL3 then [⟨0, 0, 1, 1⟩, ⟨2, 0, 1, 0⟩, ⟨3, 2, 0, 0⟩, ⟨0, 2, 0, 1⟩, ⟨0, 0, 0, 3⟩]
    else []) ++
  [⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩]

private def smallBaseRaw (b2 b3 bL3 : Bool) : List (List (ℤ × ℤ)) :=
  (if b2 then [[(0, 0), (0, 1)]] else []) ++
  (if b3 then [[(0, 0), (0, 1), (0, 2)]] else []) ++
  (if bL3 then [[(0, 1), (0, 0), (1, 0)]] else [])

private def baseTriples : List (Bool × Bool × Bool) :=
  [(true, false, false), (false, true, false), (false, false, true),
   (true, true, false), (true, false, true), (false, true, true), (true, true, true)]

private lemma baseTriples_all_ok :
    baseTriples.all (fun p ↦
      let tiles := smallBaseTiles p.1 p.2.1 p.2.2; let raw := smallBaseRaw p.1 p.2.1 p.2.2
      decide tiles.Nodup && tiles.all (flowTreeBool fin4HFlow fin3VFlow) &&
      raw.all (fun R ↦ isChainList R && decide R.Nodup && decide (R.length = 2 ∨ R.length = 3)) &&
      fixed23NormLists.all (fun L ↦ decide (countRegion (0 : Fin 4) (0 : Fin 3) L tiles =
        if raw.any (fun R ↦ decide (L ∈ normOrientList R)) then 1 else 0)) &&
      decide ((⟨0, 1, 0, 0⟩ : WangTile (Fin 4) (Fin 3)) ∈ tiles) &&
      tiles.all (fun w ↦ !decide (w.top = 1) || decide (w = ⟨0, 1, 0, 0⟩))) = true := by decide

/-- For every nonempty combination `(b2, b3, bL3)` of `{I₂, I₃, L₃}`, `smallBaseTiles b2 b3 bL3`
is an unweighted Wang decomposition over `Fin 4 × Fin 3` (`θ = 4, σ = 3`). -/
theorem smallBaseDecomp (b2 b3 bL3 : Bool) (hne : b2 || b3 || bL3 = true) :
    IsWangDecomposition (0 : Fin 4) (0 : Fin 3) { w | w ∈ smallBaseTiles b2 b3 bL3 }
      ((if b2 then {dominoI2} else ∅) ∪ (if b3 then {straightI3} else ∅) ∪
        (if bL3 then {rightL3} else ∅)) := by
  have hok := List.all_eq_true.mp baseTriples_all_ok (b2, b3, bL3)
    (by cases b2 <;> cases b3 <;> cases bL3 <;> simp_all [baseTriples])
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hnd, htf⟩, hraw⟩, hchk⟩, _⟩, _⟩ := hok
  have hbase := isWangDecomposition_of_smallBase (0 : Fin 4) (0 : Fin 3) fin4HFlow fin3VFlow
    rfl rfl (fun θ h ↦ by fin_cases θ <;> simp_all [fin4HFlow])
    (fun s h ↦ by fin_cases s <;> simp_all [fin3VFlow])
    (smallBaseTiles b2 b3 bL3) hnd htf (smallBaseRaw b2 b3 bL3) hraw hchk
  rwa [show ({ Q | Q ∈ (smallBaseRaw b2 b3 bL3).map List.toFinset } : Set (Finset (ℤ × ℤ))) =
      ((if b2 then {dominoI2} else ∅) ∪ (if b3 then {straightI3} else ∅) ∪
        (if bL3 then {rightL3} else ∅)) from by
    ext Q; cases b2 <;> cases b3 <;> cases bL3 <;>
      simp [smallBaseRaw, dominoI2_eq_list, straightI3_eq_list, rightL3_eq_list] <;> tauto] at hbase

private lemma base_list_decomp (b2 b3 bL3 : Bool) {tiles : List (WangTile (Fin 4) (Fin 3))}
    (hne : b2 || b3 || bL3 = true)
    (h1 : tiles.all (fun w ↦ decide (w ∈ smallBaseTiles b2 b3 bL3)) = true)
    (h2 : (smallBaseTiles b2 b3 bL3).all (fun w ↦ decide (w ∈ tiles)) = true)
    {M : Set (Finset (ℤ × ℤ))} (hM : ((if b2 then {dominoI2} else ∅) ∪
      (if b3 then {straightI3} else ∅) ∪ (if bL3 then {rightL3} else ∅)) = M) :
    IsWangDecomposition (0 : Fin 4) (0 : Fin 3) { w | w ∈ tiles } M :=
  (list_toSet_eq h1 h2).symm ▸ hM ▸ smallBaseDecomp b2 b3 bL3 hne

/-- 3-tile Wang decomposition of `{squareO4}` over `Fin 2 × Fin 2` (`ex:O4`, lines 1286–1290). -/
def o4Tiles : Set (WangTile (Fin 2) (Fin 2)) := {⟨0, 0, 1, 1⟩, ⟨1, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩}
lemma o4Tiles_def : o4Tiles = {⟨0, 0, 1, 1⟩, ⟨1, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩} := by rfl

/-- Example `ex:O4`: `o4Tiles` is an unweighted Wang decomposition of `{squareO4}`. -/
theorem isWangDecomposition_o4Tiles :
    IsWangDecomposition (0 : Fin 2) (0 : Fin 2) o4Tiles {squareO4} := by
  have hbase : IsWangDecomposition (0 : Fin 2) (0 : Fin 2) ({⟨0, 1, 0, 0⟩} : Set _) ∅ := by
    rw [isWangDecomposition_iff]; intro P hP
    refine ⟨fun ⟨_, hQ, _⟩ ↦ False.elim hQ, fun _ t ht ↦ ?_⟩
    obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image P Prod.snd hP
    have htop0 := t.1.bdry_top ⟨u, hu⟩ (fun hm ↦ by have := hmax _ hm; dsimp at this; omega)
    rw [Set.mem_singleton_iff.mp (ht ⟨u, hu⟩)] at htop0; revert htop0; decide
  have hres := isWangDecomposition_insert_squareO4 hbase (c₁ := 1) (c₂' := 1)
    (by decide) (by decide) (fun _ _ ↦ Set.mem_singleton_iff)
    (fun t ht ↦ by rw [Set.mem_singleton_iff.mp ht]; decide) (fun _ h ↦ h.elim)
  rwa [show (insert squareO4 (∅ : Set (Finset (ℤ × ℤ)))) = {squareO4} from by ext; simp] at hres

/-- Example `ex:O4` + `pro:I1`: inserting `⟨0, 0, 0, 0⟩` decomposes `{monoI1, squareO4}`. -/
theorem isWangDecomposition_i1o4Tiles :
    IsWangDecomposition (0 : Fin 2) (0 : Fin 2) (insert ⟨0, 0, 0, 0⟩ o4Tiles)
      {monoI1, squareO4} := isWangDecomposition_o4Tiles.insert_monoI1

/-- Rectangular chessboard enumeration for `{squareO4}` via `o4Tiles` (line 1303). -/
theorem regionWangSum_o4Tiles_rect {l h : ℕ} (hl : 1 ≤ l) (hh : 1 ≤ h) :
    regionWangSum (rectRegion l h) (0 : Fin 2) (0 : Fin 2)
      (wangSetIndicator (K := ℕ) o4Tiles) = if Even l ∧ Even h then 1 else 0 := by
  rw [isWangDecomposition_o4Tiles.regionWangSum_eq, ← rectCellsZ2_eq_rectRegion,
    polyominoTilingCount_squareO4_rect hl hh, Nat.cast_id]

/-- Tile list for the `I₂` base inside `Fin 3 × Fin 2` (`σ = 2, θ = 3`). -/
def i2Fin3List : List (WangTile (Fin 3) (Fin 2)) :=
  [⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩]

/-- Unweighted Wang tile set for `{dominoI2}` inside `Fin 3 × Fin 2`. -/
def i2Fin3Tiles : Set (WangTile (Fin 3) (Fin 2)) := { w | w ∈ i2Fin3List }
lemma i2Fin3Tiles_def : i2Fin3Tiles = { w | w ∈ i2Fin3List } := by rfl

/-- `i2Fin3Tiles` is an unweighted Wang decomposition of `{dominoI2}` over `Fin 3 × Fin 2`. -/
theorem isWangDecomposition_i2Fin3Tiles :
    IsWangDecomposition (0 : Fin 3) (0 : Fin 2) i2Fin3Tiles {dominoI2} := by
  have hbase := isWangDecomposition_of_smallBase (0 : Fin 3) (0 : Fin 2) fin3HFlow fin2VFlow
    rfl rfl (fun θ h ↦ by fin_cases θ <;> simp_all [fin3HFlow])
    (fun s h ↦ by fin_cases s <;> simp_all [fin2VFlow])
    i2Fin3List (by decide) (by decide) [[(0, 0), (0, 1)]] (by decide) (by decide)
  rwa [show ({ Q | Q ∈ [[(0, 0), (0, 1)]].map List.toFinset } : Set (Finset (ℤ × ℤ))) =
      {dominoI2} from by ext Q; simp [dominoI2_eq_list]] at hbase

/-- 6-tile Wang decomposition of `{dominoI2, squareO4}` over `Fin 3 × Fin 2` (lines 1306–1322). -/
def i2o4Tiles : Set (WangTile (Fin 3) (Fin 2)) :=
  insert ⟨0, 0, 1, 2⟩ (insert ⟨2, 0, 1, 0⟩ i2Fin3Tiles)
lemma i2o4Tiles_def : i2o4Tiles = insert ⟨0, 0, 1, 2⟩ (insert ⟨2, 0, 1, 0⟩ i2Fin3Tiles) := by rfl

/-- Example `I₂ + O₄`: `i2o4Tiles` is an unweighted Wang decomposition of `{dominoI2, squareO4}`. -/
theorem isWangDecomposition_i2o4Tiles :
    IsWangDecomposition (0 : Fin 3) (0 : Fin 2) i2o4Tiles {dominoI2, squareO4} := by
  rw [Set.pair_comm]
  refine isWangDecomposition_insert_squareO4 isWangDecomposition_i2Fin3Tiles (c₁ := 1) (c₂' := 2)
    (by decide) (by decide) ?_ ?_ fun Q hQ ↦ by
      rw [Set.mem_singleton_iff.mp hQ]
      exact not_rotCongruent_squareO4_of_card_ne (by rw [isNOmino_dominoI2.card_eq]; omega)
  · exact fun t ht ↦ by
      simp only [i2Fin3Tiles, Set.mem_ofPred_eq, i2Fin3List, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> first | rfl | simp at ht, by rintro rfl; simp⟩
  · exact fun t ht ↦ by
      simp only [i2Fin3Tiles, Set.mem_ofPred_eq, i2Fin3List, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> decide

/-- 11-tile list for `ex:I2+L3` over `Fin 4 × Fin 3` (`σ = 3, θ = 4`, lines 1348–1350). -/
def i2l3List : List (WangTile (Fin 4) (Fin 3)) :=
  [⟨0, 0, 0, 2⟩, ⟨0, 0, 2, 0⟩, ⟨0, 0, 1, 1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩,
   ⟨2, 0, 1, 0⟩, ⟨0, 2, 0, 1⟩, ⟨3, 2, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 3⟩]

/-- Unweighted Wang tile set for `{dominoI2, rightL3}` (`ex:I2+L3`). -/
def i2l3Tiles : Set (WangTile (Fin 4) (Fin 3)) := { w | w ∈ i2l3List }
lemma i2l3Tiles_def : i2l3Tiles = { w | w ∈ i2l3List } := by rfl

/-- Example `ex:I2+L3`: `i2l3Tiles` is an unweighted Wang decomposition of `{dominoI2, rightL3}`. -/
theorem isWangDecomposition_i2l3Tiles :
    IsWangDecomposition (0 : Fin 4) (0 : Fin 3) i2l3Tiles {dominoI2, rightL3} :=
  base_list_decomp true false true rfl (by decide) (by decide) (by ext; simp; tauto)

/-- In `i2l3Tiles`, `⟨0, 1, 0, 0⟩` is the unique tile with `top = 1`. -/
theorem i2l3Tiles_top_one_iff : ∀ t : WangTile (Fin 4) (Fin 3), t.top = 1 →
    (t ∈ i2l3Tiles ↔ t = ⟨0, 1, 0, 0⟩) := top_one_iff_of_all (by decide) (by decide)

/-- Extending `i2l3Tiles` via repaired `pro:O4` (`σ = 3, θ = 5`) decomposes `{I₂, L₃, O₄}`. -/
theorem isWangDecomposition_i2l3o4Tiles :
    IsWangDecomposition (0 : Fin 5) (0 : Fin 3)
      (insert ⟨0, 0, 1, 4⟩ (insert ⟨4, 0, 1, 0⟩ (mapTileH Fin.castSucc '' i2l3Tiles)))
      {dominoI2, rightL3, squareO4} :=
  insert_o4_fin4 isWangDecomposition_i2l3Tiles i2l3Tiles_top_one_iff
    (fun _ hQ ↦ by rcases hQ with rfl | rfl <;>
      [exact Or.inl isNOmino_dominoI2.card_eq; exact Or.inr isNOmino_rightL3.card_eq])
    (by ext Q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

/-- Erratum 5 list merging `<1` (`3`) and `1>` (`1`) into `1` (`σ = 3, θ = 3`, lines 1391–1402). -/
def i2l3MergedList : List (WangTile (Fin 3) (Fin 3)) :=
  [⟨0, 0, 0, 2⟩, ⟨0, 0, 2, 0⟩, ⟨0, 0, 1, 1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩,
   ⟨2, 0, 1, 0⟩, ⟨0, 2, 0, 1⟩, ⟨1, 2, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩]

/-- Erratum 5 merged tile set `i2l3MergedTiles` over `Fin 3 × Fin 3`. -/
def i2l3MergedTiles : Set (WangTile (Fin 3) (Fin 3)) := { w | w ∈ i2l3MergedList }
lemma i2l3MergedTiles_def : i2l3MergedTiles = { w | w ∈ i2l3MergedList } := by rfl

private lemma mem_tetZ_list {u : ℤ × ℤ} :
    u ∈ tetZ ↔ u ∈ ([(0, 0), (0, 1), (1, 1), (1, 2)] : List (ℤ × ℤ)) := List.mem_toFinset

private lemma not_rotCongruent_tetZ_small :
    ¬ ∃ Q ∈ ({dominoI2, rightL3, squareO4} : Set (Finset (ℤ × ℤ))), RotCongruent Q tetZ := by
  rintro ⟨Q, hQ, hc⟩; have hcard := hc.card_eq
  have htetZ : tetZ.card = 4 := by decide
  rcases hQ with rfl | rfl | rfl
  · have := isNOmino_dominoI2.card_eq; omega
  · have := isNOmino_rightL3.card_eq; omega
  · exact (by decide : ¬ RotCongruent squareO4 tetZ) hc

private def mkPath4Irred {Θ S : Type*} {P : Finset (ℤ × ℤ)} {sharpΘ : Θ} {sharpS : S}
    (t0 : RegionWangTiling Θ S P sharpΘ sharpS) (p0 p1 p2 p3 : P)
    (a1 : (glueGraph t0).Adj p0 p1) (a2 : (glueGraph t0).Adj p1 p2)
    (a3 : (glueGraph t0).Adj p2 p3)
    (hm : ∀ b : ℤ × ℤ, b ∈ P → b = p0.1 ∨ b = p1.1 ∨ b = p2.1 ∨ b = p3.1) :
    IrreducibleWangTiling Θ S P sharpΘ sharpS :=
  ⟨t0, ⟨p0.1, p0.2⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨p0, fun b ↦ by
    rcases hm b.1 b.2 with h | h | h | h
    exacts [(Subtype.ext h : b = p0).symm ▸ .refl _, (Subtype.ext h : b = p1).symm ▸ a1.reachable,
      (Subtype.ext h : b = p2).symm ▸ a1.reachable.trans a2.reachable,
      (Subtype.ext h : b = p3).symm ▸ a1.reachable.trans (a2.reachable.trans a3.reachable)]⟩⟩

private def tetZTileFn (u : ℤ × ℤ) : WangTile (Fin 3) (Fin 3) :=
  if u = (0, 0) then ⟨0, 1, 0, 0⟩ else if u = (0, 1) then ⟨0, 0, 1, 1⟩
  else if u = (1, 1) then ⟨1, 2, 0, 0⟩ else ⟨0, 0, 2, 0⟩

/-- Explicit irreducible `tetZ` tiling using tiles from `i2l3MergedTiles` (Erratum 5 witness). -/
def i2l3MergedTiles_tetZ_tiling : IrreducibleWangTiling (Fin 3) (Fin 3) tetZ 0 0 :=
  let t0 : RegionWangTiling (Fin 3) (Fin 3) tetZ 0 0 :=
    { tile := fun u ↦ tetZTileFn u.1, match_right := by decide, match_top := by decide,
      bdry_left := by decide, bdry_right := by decide,
      bdry_top := by decide, bdry_bottom := by decide }
  mkPath4Irred t0 ⟨(0, 0), by decide⟩ ⟨(0, 1), by decide⟩ ⟨(1, 1), by decide⟩
    ⟨(1, 2), by decide⟩ (glueGraph_adj.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))))
    (glueGraph_adj.mpr (Or.inl ⟨rfl, by decide⟩))
    (glueGraph_adj.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))))
    fun _ hb ↦ by rw [mem_tetZ_list] at hb; simpa using hb

/-- Every cell of `i2l3MergedTiles_tetZ_tiling` uses a tile in `i2l3MergedTiles`. -/
theorem i2l3MergedTiles_tetZ_tiling_mem :
    ∀ u : tetZ, i2l3MergedTiles_tetZ_tiling.1.tile u ∈ i2l3MergedTiles := fun u ↦ by
  rw [i2l3MergedTiles_def, Set.mem_ofPred_eq]; change tetZTileFn u.1 ∈ i2l3MergedList
  have hmem := mem_tetZ_list.mp u.2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h <;> rw [h] <;> decide

/-- **Erratum 5 disproof**: `i2l3MergedTiles` fails `IsWangDecomposition` on `{I₂, L₃, O₄}`. -/
theorem not_isWangDecomposition_i2l3MergedTiles :
    ¬ IsWangDecomposition (0 : Fin 3) (0 : Fin 3) i2l3MergedTiles
      {dominoI2, rightL3, squareO4} := fun h ↦
  (isWangDecomposition_iff.mp h tetZ ⟨(0, 0), by decide⟩).2 not_rotCongruent_tetZ_small
    i2l3MergedTiles_tetZ_tiling i2l3MergedTiles_tetZ_tiling_mem

private lemma i2l3Merged_filter (P Q : WangTile (Fin 3) (Fin 3) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hall : i2l3MergedList.all (fun w ↦ !decide (P w) || decide (Q w)) = true)
    {w : WangTile (Fin 3) (Fin 3)} (hw : w ∈ i2l3MergedTiles) (hp : P w) : Q w := by
  have h := List.all_eq_true.mp hall w hw
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  exact h.resolve_left (not_not.mpr hp)

private lemma adj_eq_of_sides {Θ S : Type*} {P : Finset (ℤ × ℤ)} {sharpΘ : Θ} {sharpS : S}
    (t : RegionWangTiling Θ S P sharpΘ sharpS) {x : P} {y : ℤ × ℤ}
    (hR : (t.tile x).right ≠ sharpΘ → (x.1.1 + 1, x.1.2) = y)
    (hL : (t.tile x).left ≠ sharpΘ → (x.1.1 - 1, x.1.2) = y)
    (hT : (t.tile x).top ≠ sharpS → (x.1.1, x.1.2 + 1) = y)
    (hB : (t.tile x).bottom ≠ sharpS → (x.1.1, x.1.2 - 1) = y) :
    ∀ b, (glueGraph t).Adj x b → b.1 = y := fun _ h ↦ by
  rcases glueGraph_adj_iff_tile.mp h with ⟨hb, hn⟩ | ⟨hb, hn⟩ | ⟨hb, hn⟩ | ⟨hb, hn⟩
  exacts [hb.trans (hR hn), hb.trans (hL hn), hb.trans (hT hn), hb.trans (hB hn)]

private lemma not_closed_pair {Θ S : Type*} {P : Finset (ℤ × ℤ)} {sharpΘ : Θ} {sharpS : S}
    (t : IrreducibleWangTiling Θ S P sharpΘ sharpS) {x y z : ℤ × ℤ}
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hzx : z ≠ x) (hzy : z ≠ y)
    (hcx : ∀ b, (glueGraph t.1).Adj ⟨x, hx⟩ b → b.1 = y)
    (hcy : ∀ b, (glueGraph t.1).Adj ⟨y, hy⟩ b → b.1 = x) : False := by
  have hS : P = ({x, y} : Finset (ℤ × ℤ)) :=
    eq_of_closed_glueGraph t (fun w hw ↦ (Finset.mem_insert.mp hw).elim
        (fun h ↦ h ▸ hx) (fun h ↦ Finset.mem_singleton.mp h ▸ hy))
      ⟨x, Finset.mem_insert_self x {y}⟩ fun a b ha hadj ↦ by
      rcases Finset.mem_insert.mp ha with ha | ha
      · rw [hcx b ((Subtype.ext ha : a = ⟨x, hx⟩) ▸ hadj)]; simp
      · rw [hcy b ((Subtype.ext (Finset.mem_singleton.mp ha) : a = ⟨y, hy⟩) ▸ hadj)]; simp
  rcases Finset.mem_insert.mp (hS ▸ hz) with rfl | h <;> simp_all

private lemma i2l3MergedTiles_tetZ_unique
    (t : IrreducibleWangTiling (Fin 3) (Fin 3) tetZ 0 0)
    (ht : ∀ u : tetZ, t.1.tile u ∈ i2l3MergedTiles) : t = i2l3MergedTiles_tetZ_tiling := by
  let p00 : tetZ := ⟨(0, 0), by decide⟩; let p01 : tetZ := ⟨(0, 1), by decide⟩
  let p11 : tetZ := ⟨(1, 1), by decide⟩; let p12 : tetZ := ⟨(1, 2), by decide⟩
  have hp00 : t.1.tile p00 = ⟨0, 1, 0, 0⟩ :=
    i2l3Merged_filter (fun w ↦ w.left = 0 ∧ w.right = 0 ∧ w.bottom = 0)
      (fun w ↦ w = ⟨0, 1, 0, 0⟩) (by decide) (ht p00)
      ⟨t.1.bdry_left p00 (by decide), t.1.bdry_right p00 (by decide),
        t.1.bdry_bottom p00 (by decide)⟩
  have hp12_b : (t.1.tile p12).bottom ≠ 0 := fun hb0 ↦
    t.tile_ne_sharp_of_two_le_card (by decide) p12 (WangTile.ext (t.1.bdry_left p12 (by decide))
      (t.1.bdry_top p12 (by decide)) hb0 (t.1.bdry_right p12 (by decide)))
  have hp11_cases : t.1.tile p11 = ⟨1, 2, 0, 0⟩ ∨ t.1.tile p11 = ⟨0, 1, 0, 0⟩ :=
    i2l3Merged_filter (fun w ↦ w.right = 0 ∧ w.bottom = 0 ∧ w.top ≠ 0)
      (fun w ↦ w = ⟨1, 2, 0, 0⟩ ∨ w = ⟨0, 1, 0, 0⟩) (by decide) (ht p11)
      ⟨t.1.bdry_right p11 (by decide), t.1.bdry_bottom p11 (by decide),
        by rw [t.1.match_top p11 p12 rfl]; exact hp12_b⟩
  have hp11 : t.1.tile p11 = ⟨1, 2, 0, 0⟩ := hp11_cases.resolve_right fun hbad ↦ by
    have hp12 : t.1.tile p12 = ⟨0, 0, 1, 0⟩ :=
      i2l3Merged_filter (fun w ↦ w.left = 0 ∧ w.top = 0 ∧ w.right = 0 ∧ w.bottom = 1)
        (fun w ↦ w = ⟨0, 0, 1, 0⟩) (by decide) (ht p12) ⟨t.1.bdry_left p12 (by decide),
          t.1.bdry_top p12 (by decide), t.1.bdry_right p12 (by decide),
          by rw [← t.1.match_top p11 p12 rfl, hbad]⟩
    exact not_closed_pair t p11.2 p12.2 p00.2 (by decide) (by decide)
      (adj_eq_of_sides t.1 (by simp [hbad]) (by simp [hbad]) (fun _ ↦ rfl) (by simp [hbad]))
      (adj_eq_of_sides t.1 (by simp [hp12]) (by simp [hp12]) (by simp [hp12]) (fun _ ↦ rfl))
  have hp12 : t.1.tile p12 = ⟨0, 0, 2, 0⟩ :=
    i2l3Merged_filter (fun w ↦ w.left = 0 ∧ w.top = 0 ∧ w.right = 0 ∧ w.bottom = 2)
      (fun w ↦ w = ⟨0, 0, 2, 0⟩) (by decide) (ht p12) ⟨t.1.bdry_left p12 (by decide),
        t.1.bdry_top p12 (by decide), t.1.bdry_right p12 (by decide),
        by rw [← t.1.match_top p11 p12 rfl, hp11]⟩
  have hp01 : t.1.tile p01 = ⟨0, 0, 1, 1⟩ :=
    i2l3Merged_filter (fun w ↦ w.left = 0 ∧ w.top = 0 ∧ w.bottom = 1 ∧ w.right = 1)
      (fun w ↦ w = ⟨0, 0, 1, 1⟩) (by decide) (ht p01)
      ⟨t.1.bdry_left p01 (by decide), t.1.bdry_top p01 (by decide),
        by rw [← t.1.match_top p00 p01 rfl, hp00], by rw [t.1.match_right p01 p11 rfl, hp11]⟩
  apply Subtype.ext; apply RegionWangTiling.ext; funext u
  have hu := mem_tetZ_list.mp u.2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with h | h | h | h <;>
    [rw [show u = p00 from Subtype.ext h, hp00]; rw [show u = p01 from Subtype.ext h, hp01];
     rw [show u = p11 from Subtype.ext h, hp11]; rw [show u = p12 from Subtype.ext h, hp12]] <;> rfl

/-- `tetZ` admits a unique valid irreducible Wang tiling in `i2l3MergedTiles`. -/
theorem irreducibleWangSum_i2l3MergedTiles_tetZ :
    irreducibleWangSum tetZ (0 : Fin 3) (0 : Fin 3)
      (wangSetIndicator (K := ℕ) i2l3MergedTiles) = 1 := by
  classical
  rw [irreducibleWangSum_def]; simp_rw [weight_wangSetIndicator]
  rw [Finset.sum_eq_single i2l3MergedTiles_tetZ_tiling
    (fun t _ hne ↦ ite_eq_right_iff.mpr fun ht ↦
      False.elim (hne (i2l3MergedTiles_tetZ_unique t ht)))
    (fun hn ↦ False.elim (hn (Finset.mem_univ _)))]
  exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn i2l3MergedTiles_tetZ_tiling_mem)

private def merge31 : Fin 4 → Fin 3 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1

private def squareO4MergedTileFn (u : ℤ × ℤ) : WangTile (Fin 3) (Fin 3) :=
  if u = (0, 0) then ⟨0, 2, 0, 1⟩ else if u = (0, 1) then ⟨0, 0, 2, 0⟩
  else if u = (1, 0) then ⟨1, 2, 0, 0⟩ else ⟨0, 0, 2, 0⟩

private def mkSquareO4Merged : IrreducibleWangTiling (Fin 3) (Fin 3) squareO4 0 0 :=
  let t0 : RegionWangTiling (Fin 3) (Fin 3) squareO4 0 0 :=
    { tile := fun u ↦ squareO4MergedTileFn u.1, match_right := by decide, match_top := by decide,
      bdry_left := by decide, bdry_right := by decide,
      bdry_top := by decide, bdry_bottom := by decide }
  mkPath4Irred t0 ⟨(0, 1), by decide⟩ ⟨(0, 0), by decide⟩ ⟨(1, 0), by decide⟩
    ⟨(1, 1), by decide⟩ (glueGraph_adj.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩))))
    (glueGraph_adj.mpr (Or.inl ⟨rfl, by decide⟩))
    (glueGraph_adj.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))))
    fun _ hb ↦ by simp [squareO4_def] at hb; tauto

private lemma exists_irred_i2l3MergedTiles_of_mem {Q : Finset (ℤ × ℤ)} (hQ : Q.Nonempty)
    (hM : ∃ X ∈ ({dominoI2, rightL3, squareO4} : Set (Finset (ℤ × ℤ))), RotCongruent X Q) :
    ∃ t : IrreducibleWangTiling (Fin 3) (Fin 3) Q 0 0,
      ∀ u : Q, t.1.tile u ∈ i2l3MergedTiles := by
  have hmap : i2l3List.all (fun w ↦ decide (mapTileH merge31 w ∈ i2l3MergedList)) = true := by
    decide
  have liftBase (hX : ∃ X ∈ ({dominoI2, rightL3} : Set _), RotCongruent X Q) :
      ∃ t : IrreducibleWangTiling (Fin 3) (Fin 3) Q 0 0,
        ∀ u : Q, t.1.tile u ∈ i2l3MergedTiles := by
    obtain ⟨t₁, ht₁, _⟩ := (isWangDecomposition_iff.mp isWangDecomposition_i2l3Tiles Q hQ).1 hX
    exact ⟨pushIrredH merge31 (fun θ ↦ by fin_cases θ <;> decide) t₁, fun u ↦ by
      rw [i2l3MergedTiles_def, Set.mem_ofPred_eq]
      exact of_decide_eq_true (List.all_eq_true.mp hmap _ (ht₁ u))⟩
  obtain ⟨X, hX, hc⟩ := hM
  rcases hX with rfl | rfl | rfl
  · exact liftBase ⟨dominoI2, Or.inl rfl, hc⟩
  · exact liftBase ⟨rightL3, Or.inr rfl, hc⟩
  · have hrot : rotOrientations squareO4 = {squareO4} := by
      rw [show squareO4 = ([(0, 0), (0, 1), (1, 0), (1, 1)] : List _).toFinset by decide,
        ← toFinset_normOrientList]; decide
    obtain ⟨v, hv⟩ := exists_translate_eq_of_normalizePoly_eq
      ((by simpa [rotCongruent_iff_mem_rotOrientations, hrot] using
        rotCongruent_refl squareO4 : normalizePoly squareO4 = squareO4).trans
       (by simpa [rotCongruent_iff_mem_rotOrientations, hrot] using hc :
        normalizePoly Q = squareO4).symm)
    rw [← hv]
    refine ⟨(irreducibleWangTilingTranslateEquiv v squareO4 0 0).symm mkSquareO4Merged, fun u ↦ ?_⟩
    rw [i2l3MergedTiles_def, Set.mem_ofPred_eq, irreducibleWangTilingTranslateEquiv_symm_tile]
    have hw : u.1 + -v ∈ squareO4 := by
      obtain ⟨w, hw, hweq⟩ := Finset.mem_map.mp u.2
      rw [Equiv.toEmbedding_apply, translateEquiv_apply] at hweq; rw [← hweq]; simpa using hw
    change squareO4MergedTileFn (u.1 + -v) ∈ i2l3MergedList
    simp only [squareO4_def, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h | h <;> rw [h] <;> decide

private lemma regionWangSum_i2l3MergedTiles_gt_of_partition {R : Finset (ℤ × ℤ)}
    (π₀ : Finpartition R) (hnot : ¬ IsPolyominoTiling {dominoI2, rightL3, squareO4} R π₀)
    (hparts : ∀ P ∈ π₀.parts, ∃ t : IrreducibleWangTiling (Fin 3) (Fin 3) P 0 0,
      ∀ u : P, t.1.tile u ∈ i2l3MergedTiles) :
    regionWangSum R (0 : Fin 3) (0 : Fin 3) (wangSetIndicator (K := ℕ) i2l3MergedTiles) ≠
      polyominoTilingCount {dominoI2, rightL3, squareO4} R := by
  classical
  let M' : Set (Finset (ℤ × ℤ)) := {dominoI2, rightL3, squareO4}
  have hpos {Q : Finset (ℤ × ℤ)} (t : IrreducibleWangTiling (Fin 3) (Fin 3) Q 0 0)
      (ht : ∀ u : Q, t.1.tile u ∈ i2l3MergedTiles) :
      0 < irreducibleWangSum Q 0 0 (wangSetIndicator (K := ℕ) i2l3MergedTiles) := by
    rw [irreducibleWangSum_def]
    exact lt_of_lt_of_le (by rw [weight_wangSetIndicator, ite_eq_left_iff.mpr
      fun hn ↦ False.elim (hn ht)]; exact Nat.zero_lt_one)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t))
  rw [regionWangSum_eq_sum_finpartition_prod]
  have hlt : (∑ π : Finpartition R, if IsPolyominoTiling M' R π then 1 else 0) <
      ∑ π : Finpartition R, ∏ P : π.parts,
        irreducibleWangSum P.1 0 0 (wangSetIndicator (K := ℕ) i2l3MergedTiles) :=
    Finset.sum_lt_sum (fun π _ ↦ by
      split_ifs with hπ
      · refine Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun P _ ↦ ?_
        obtain ⟨t₀, ht₀⟩ := exists_irred_i2l3MergedTiles_of_mem
          (π.nonempty_of_mem_parts P.2) (hπ P.1 P.2)
        exact Nat.ne_of_gt (hpos t₀ ht₀)
      · exact Nat.zero_le _) ⟨π₀, Finset.mem_univ π₀, by
      rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (hnot hc)]
      exact Finset.prod_pos fun P _ ↦ let ⟨t₀, ht₀⟩ := hparts P.1 P.2; hpos t₀ ht₀⟩
  have hcard : polyominoTilingCount M' R =
      ∑ π : Finpartition R, if IsPolyominoTiling M' R π then 1 else 0 := by
    rw [polyominoTilingCount_def, Fintype.card_congr (Equiv.cast (polyominoTiling_def M' R)),
      Fintype.card_subtype, Finset.card_filter]
  exact ne_of_gt (hcard ▸ hlt)

/-- On `tetZ`, `i2l3MergedTiles` strictly overcounts `{I₂, L₃, O₄}` tilings (Erratum 5). -/
theorem regionWangSum_i2l3MergedTiles_tetZ_ne :
    regionWangSum tetZ (0 : Fin 3) (0 : Fin 3) (wangSetIndicator (K := ℕ) i2l3MergedTiles) ≠
      polyominoTilingCount {dominoI2, rightL3, squareO4} tetZ := by
  refine regionWangSum_i2l3MergedTiles_gt_of_partition (Finpartition.indiscrete (by decide))
    (fun h ↦ not_rotCongruent_tetZ_small (h tetZ (Finset.mem_singleton_self tetZ))) fun P hP ↦ ?_
  rw [Finset.mem_singleton.mp hP]
  exact ⟨i2l3MergedTiles_tetZ_tiling, i2l3MergedTiles_tetZ_tiling_mem⟩

/-- On `rectRegion 3 4`, `i2l3MergedTiles` strictly overcounts `{I₂, L₃, O₄}` (Erratum 5). -/
theorem regionWangSum_i2l3MergedTiles_3x4_ne :
    regionWangSum (rectRegion 3 4) (0 : Fin 3) (0 : Fin 3)
      (wangSetIndicator (K := ℕ) i2l3MergedTiles) ≠
      polyominoTilingCount {dominoI2, rightL3, squareO4} (rectCellsZ2 3 4) := by
  rw [rectCellsZ2_eq_rectRegion]
  let P2 : Finset (ℤ × ℤ) := ([(0, 2), (0, 3), (1, 3)] : List (ℤ × ℤ)).toFinset
  let P3 : Finset (ℤ × ℤ) := ([(1, 0), (2, 0), (2, 1)] : List (ℤ × ℤ)).toFinset
  let P4 : Finset (ℤ × ℤ) := ([(2, 2), (2, 3)] : List (ℤ × ℤ)).toFinset
  let π₀ : Finpartition (rectRegion 3 4) :=
    { parts := {tetZ, P2, P3, P4}, supIndep := by decide,
      sup_parts := by decide, bot_notMem := by decide }
  refine regionWangSum_i2l3MergedTiles_gt_of_partition π₀
    (fun h ↦ not_rotCongruent_tetZ_small (h tetZ (by simp [π₀]))) fun P hP ↦ ?_
  simp only [π₀, Finset.mem_insert, Finset.mem_singleton] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact ⟨i2l3MergedTiles_tetZ_tiling, i2l3MergedTiles_tetZ_tiling_mem⟩
  · exact exists_irred_i2l3MergedTiles_of_mem ⟨(0, 2), by decide⟩ ⟨rightL3, Or.inr (Or.inl rfl),
      by rw [rightL3_eq_list, rotCongruent_toFinset_iff_normList]; decide⟩
  · exact exists_irred_i2l3MergedTiles_of_mem ⟨(1, 0), by decide⟩ ⟨rightL3, Or.inr (Or.inl rfl),
      by rw [rightL3_eq_list, rotCongruent_toFinset_iff_normList]; decide⟩
  · exact exists_irred_i2l3MergedTiles_of_mem ⟨(2, 2), by decide⟩ ⟨dominoI2, Or.inl rfl,
      by rw [dominoI2_eq_list, rotCongruent_toFinset_iff_normList]; decide⟩

/-- Normalized $90^\circ$-rotated Z-tetromino `{(0, 1), (1, 0), (1, 1), (2, 0)}`. -/
def tetZRot90 : Finset (ℤ × ℤ) := ([(0, 1), (1, 0), (1, 1), (2, 0)] : List (ℤ × ℤ)).toFinset
lemma tetZRot90_def :
    tetZRot90 = ([(0, 1), (1, 0), (1, 1), (2, 0)] : List (ℤ × ℤ)).toFinset := by rfl

private lemma mem_tetZRot90 {u : ℤ × ℤ} :
    u ∈ tetZRot90 ↔ u ∈ ([(0, 1), (1, 0), (1, 1), (2, 0)] : List (ℤ × ℤ)) := by
  rw [tetZRot90_def, List.mem_toFinset]

/-- `tetZRot90` is rotationally congruent to `tetZ`. -/
theorem rotCongruent_tetZ_tetZRot90 : RotCongruent tetZ tetZRot90 := by decide

/-- `tetZRot90` has zero tilings in `i2l3MergedTiles` (not rotationally closed on `tetZ`). -/
theorem not_exists_irred_i2l3MergedTiles_tetZRot90 :
    ¬ ∃ t : IrreducibleWangTiling (Fin 3) (Fin 3) tetZRot90 0 0,
      ∀ u : tetZRot90, t.1.tile u ∈ i2l3MergedTiles := by
  rintro ⟨t, ht⟩
  let p01 : tetZRot90 := ⟨(0, 1), mem_tetZRot90.mpr (by decide)⟩
  let p10 : tetZRot90 := ⟨(1, 0), mem_tetZRot90.mpr (by decide)⟩
  let p11 : tetZRot90 := ⟨(1, 1), mem_tetZRot90.mpr (by decide)⟩
  let p20 : tetZRot90 := ⟨(2, 0), mem_tetZRot90.mpr (by decide)⟩
  have hcard : 2 ≤ tetZRot90.card := by rw [tetZRot90_def]; decide
  have hp20_nz : (t.1.tile p20).left ≠ 0 := fun hl0 ↦
    t.tile_ne_sharp_of_two_le_card hcard p20 (WangTile.ext hl0
      (t.1.bdry_top p20 (by rw [mem_tetZRot90]; decide))
      (t.1.bdry_bottom p20 (by rw [mem_tetZRot90]; decide))
      (t.1.bdry_right p20 (by rw [mem_tetZRot90]; decide)))
  have hp20 : t.1.tile p20 = ⟨1, 0, 0, 0⟩ :=
    i2l3Merged_filter (fun w ↦ w.top = 0 ∧ w.bottom = 0 ∧ w.right = 0 ∧ w.left ≠ 0)
      (fun w ↦ w = ⟨1, 0, 0, 0⟩) (by decide) (ht p20)
      ⟨t.1.bdry_top p20 (by rw [mem_tetZRot90]; decide),
        t.1.bdry_bottom p20 (by rw [mem_tetZRot90]; decide),
        t.1.bdry_right p20 (by rw [mem_tetZRot90]; decide), hp20_nz⟩
  have hp10_cases : t.1.tile p10 = ⟨0, 0, 0, 1⟩ ∨ t.1.tile p10 = ⟨0, 2, 0, 1⟩ :=
    i2l3Merged_filter (fun w ↦ w.left = 0 ∧ w.bottom = 0 ∧ w.right = 1)
      (fun w ↦ w = ⟨0, 0, 0, 1⟩ ∨ w = ⟨0, 2, 0, 1⟩) (by decide) (ht p10)
      ⟨t.1.bdry_left p10 (by rw [mem_tetZRot90]; decide),
        t.1.bdry_bottom p10 (by rw [mem_tetZRot90]; decide),
        by rw [t.1.match_right p10 p20 rfl, hp20]⟩
  have hp10 : t.1.tile p10 = ⟨0, 2, 0, 1⟩ := hp10_cases.resolve_left fun hbad ↦
    not_closed_pair t p10.2 p20.2 p01.2 (by decide) (by decide)
      (adj_eq_of_sides t.1 (fun _ ↦ rfl) (by simp [hbad]) (by simp [hbad]) (by simp [hbad]))
      (adj_eq_of_sides t.1 (by simp [hp20]) (fun _ ↦ rfl) (by simp [hp20]) (by simp [hp20]))
  have hp11 : t.1.tile p11 = ⟨0, 0, 2, 0⟩ :=
    i2l3Merged_filter (fun w ↦ w.top = 0 ∧ w.right = 0 ∧ w.bottom = 2)
      (fun w ↦ w = ⟨0, 0, 2, 0⟩) (by decide) (ht p11)
      ⟨t.1.bdry_top p11 (by rw [mem_tetZRot90]; decide),
        t.1.bdry_right p11 (by rw [mem_tetZRot90]; decide),
        by rw [← t.1.match_top p10 p11 rfl, hp10]⟩
  exact t.tile_ne_sharp_of_two_le_card hcard p01 (WangTile.ext
    (t.1.bdry_left p01 (by rw [mem_tetZRot90]; decide))
    (t.1.bdry_top p01 (by rw [mem_tetZRot90]; decide))
    (t.1.bdry_bottom p01 (by rw [mem_tetZRot90]; decide))
    (by rw [t.1.match_right p01 p11 rfl, hp11]))

/-- The 9-tile list for Example `L₃` over `Fin 4 × Fin 3` (`σ = 3, θ = 4`, lines 1413–1417). -/
def l3List : List (WangTile (Fin 4) (Fin 3)) :=
  [⟨0, 0, 0, 2⟩, ⟨0, 0, 2, 0⟩, ⟨0, 0, 1, 1⟩, ⟨2, 0, 1, 0⟩, ⟨0, 2, 0, 1⟩,
   ⟨3, 2, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 3⟩]

/-- Unweighted Wang tile set for `{rightL3}`. -/
def l3Tiles : Set (WangTile (Fin 4) (Fin 3)) := { w | w ∈ l3List }
lemma l3Tiles_def : l3Tiles = { w | w ∈ l3List } := by rfl

/-- Example `L₃`: `l3Tiles` is an unweighted Wang decomposition of `{rightL3}`. -/
theorem isWangDecomposition_l3Tiles :
    IsWangDecomposition (0 : Fin 4) (0 : Fin 3) l3Tiles {rightL3} :=
  base_list_decomp false false true rfl (by decide) (by decide) (by ext; simp)

/-- In `l3Tiles`, `⟨0, 1, 0, 0⟩` is the unique tile with `top = 1`. -/
theorem l3Tiles_top_one_iff : ∀ t : WangTile (Fin 4) (Fin 3), t.top = 1 →
    (t ∈ l3Tiles ↔ t = ⟨0, 1, 0, 0⟩) := top_one_iff_of_all (by decide) (by decide)

/-- Extending `l3Tiles` via repaired `pro:O4` yields a decomposition of `{rightL3, squareO4}`. -/
theorem isWangDecomposition_l3o4Tiles :
    IsWangDecomposition (0 : Fin 5) (0 : Fin 3)
      (insert ⟨0, 0, 1, 4⟩ (insert ⟨4, 0, 1, 0⟩ (mapTileH Fin.castSucc '' l3Tiles)))
      {rightL3, squareO4} :=
  insert_o4_fin4 isWangDecomposition_l3Tiles l3Tiles_top_one_iff
    (fun _ hQ ↦ Or.inr (Set.mem_singleton_iff.mp hQ ▸ isNOmino_rightL3.card_eq))
    (Set.pair_comm squareO4 rightL3)

/-- The 13-tile list for `ex:I2+I3+L3` over `Fin 4 × Fin 3` (`σ = 3, θ = 4`, lines 1426–1431). -/
def i2i3l3List : List (WangTile (Fin 4) (Fin 3)) :=
  [⟨0, 0, 0, 2⟩, ⟨0, 0, 2, 0⟩, ⟨0, 0, 1, 1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨2, 0, 1, 0⟩,
   ⟨2, 0, 0, 1⟩, ⟨3, 2, 0, 0⟩, ⟨0, 2, 0, 1⟩, ⟨0, 2, 1, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 3⟩]

/-- Unweighted Wang tile set for `{dominoI2, straightI3, rightL3}` (`ex:I2+I3+L3`). -/
def i2i3l3Tiles : Set (WangTile (Fin 4) (Fin 3)) := { w | w ∈ i2i3l3List }
lemma i2i3l3Tiles_def : i2i3l3Tiles = { w | w ∈ i2i3l3List } := by rfl

/-- Example `ex:I2+I3+L3`: `i2i3l3Tiles` decomposes `{dominoI2, straightI3, rightL3}`. -/
theorem isWangDecomposition_i2i3l3Tiles :
    IsWangDecomposition (0 : Fin 4) (0 : Fin 3) i2i3l3Tiles {dominoI2, straightI3, rightL3} :=
  base_list_decomp true true true rfl (by decide) (by decide) (by ext; simp; tauto)

/-- In `i2i3l3Tiles`, `⟨0, 1, 0, 0⟩` is the unique tile with `top = 1`. -/
theorem i2i3l3Tiles_top_one_iff : ∀ t : WangTile (Fin 4) (Fin 3), t.top = 1 →
    (t ∈ i2i3l3Tiles ↔ t = ⟨0, 1, 0, 0⟩) := top_one_iff_of_all (by decide) (by decide)

/-- Extending `i2i3l3Tiles` via repaired `pro:O4` decomposes `{I₂, I₃, L₃, O₄}`. -/
theorem isWangDecomposition_i2i3l3o4Tiles :
    IsWangDecomposition (0 : Fin 5) (0 : Fin 3)
      (insert ⟨0, 0, 1, 4⟩ (insert ⟨4, 0, 1, 0⟩ (mapTileH Fin.castSucc '' i2i3l3Tiles)))
      {dominoI2, straightI3, rightL3, squareO4} :=
  insert_o4_fin4 isWangDecomposition_i2i3l3Tiles i2i3l3Tiles_top_one_iff
    (fun _ hQ ↦ by rcases hQ with rfl | rfl | rfl <;>
      [exact Or.inl isNOmino_dominoI2.card_eq; exact Or.inr isNOmino_straightI3.card_eq;
       exact Or.inr isNOmino_rightL3.card_eq])
    (by ext Q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

/-- The 11-tile list for `ex:I3+L3` over `Fin 4 × Fin 3` (`σ = 3, θ = 4`, lines 1443–1448). -/
def i3l3List : List (WangTile (Fin 4) (Fin 3)) :=
  [⟨0, 0, 0, 2⟩, ⟨0, 0, 2, 0⟩, ⟨0, 0, 1, 1⟩, ⟨2, 0, 1, 0⟩, ⟨2, 0, 0, 1⟩,
   ⟨3, 2, 0, 0⟩, ⟨0, 2, 0, 1⟩, ⟨0, 2, 1, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 3⟩]

/-- Unweighted Wang tile set for `{straightI3, rightL3}` (`ex:I3+L3`). -/
def i3l3Tiles : Set (WangTile (Fin 4) (Fin 3)) := { w | w ∈ i3l3List }
lemma i3l3Tiles_def : i3l3Tiles = { w | w ∈ i3l3List } := by rfl

/-- Example `ex:I3+L3`: `i3l3Tiles` decomposes `{straightI3, rightL3}`. -/
theorem isWangDecomposition_i3l3Tiles :
    IsWangDecomposition (0 : Fin 4) (0 : Fin 3) i3l3Tiles {straightI3, rightL3} :=
  base_list_decomp false true true rfl (by decide) (by decide) (by ext; simp; tauto)

/-- In `i3l3Tiles`, `⟨0, 1, 0, 0⟩` is the unique tile with `top = 1`. -/
theorem i3l3Tiles_top_one_iff : ∀ t : WangTile (Fin 4) (Fin 3), t.top = 1 →
    (t ∈ i3l3Tiles ↔ t = ⟨0, 1, 0, 0⟩) := top_one_iff_of_all (by decide) (by decide)

/-- Extending `i3l3Tiles` via repaired `pro:O4` decomposes `{straightI3, rightL3, squareO4}`. -/
theorem isWangDecomposition_i3l3o4Tiles :
    IsWangDecomposition (0 : Fin 5) (0 : Fin 3)
      (insert ⟨0, 0, 1, 4⟩ (insert ⟨4, 0, 1, 0⟩ (mapTileH Fin.castSucc '' i3l3Tiles)))
      {straightI3, rightL3, squareO4} :=
  insert_o4_fin4 isWangDecomposition_i3l3Tiles i3l3Tiles_top_one_iff
    (fun _ hQ ↦ by rcases hQ with rfl | rfl <;>
      [exact Or.inr isNOmino_straightI3.card_eq; exact Or.inr isNOmino_rightL3.card_eq])
    (by ext Q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

end Examples

/-! ### Complete 31-Subset Coverage of `smallFiveSubsets` -/

section SmallFiveCoverage

private lemma addI1_if (b1 : Bool) {Θ S : Type*} {sharpΘ : Θ} {sharpS : S}
    {T : Set (WangTile Θ S)} {M : Set (Finset (ℤ × ℤ))}
    (h : IsWangDecomposition sharpΘ sharpS T M) :
    IsWangDecomposition sharpΘ sharpS
      (if b1 then insert ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩ T else T)
      (if b1 then insert monoI1 M else M) := by cases b1 <;> [exact h; exact h.insert_monoI1]

/-- **31-subset coverage** (lines 1253–1281, 1340): every `M ∈ smallFiveSubsets` admits an
unweighted Wang decomposition with `Fintype.card Θ ≤ 5` and `Fintype.card S ≤ 3`. -/
theorem exists_wangDecomp_of_mem_smallFiveSubsets {M : Finset (Finset (ℤ × ℤ))}
    (hM : M ∈ smallFiveSubsets) :
    ∃ (Θ S : Type) (_ : Fintype Θ) (_ : Fintype S) (sharpΘ : Θ) (sharpS : S)
      (T : Set (WangTile Θ S)), Fintype.card Θ ≤ 5 ∧ Fintype.card S ≤ 3 ∧
        IsWangDecomposition sharpΘ sharpS T (M : Set (Finset (ℤ × ℤ))) := by
  have hM_sub : M ⊆ smallFiveFinset := (Finset.mem_powerset.mp (Finset.mem_erase.mp hM).2)
  have hb (X : Finset (ℤ × ℤ)) : ∃ b : Bool, b = true ↔ X ∈ M := ⟨_, iff_of_eq decide_eq_true_eq⟩
  obtain ⟨b1, hb1⟩ := hb monoI1; obtain ⟨b2, hb2⟩ := hb dominoI2
  obtain ⟨b3, hb3⟩ := hb straightI3; obtain ⟨bL3, hbL3⟩ := hb rightL3
  obtain ⟨b4, hb4⟩ := hb squareO4
  have hM_mem (P : Finset (ℤ × ℤ)) : P ∈ (M : Set (Finset (ℤ × ℤ))) ↔
      (b1 = true ∧ P = monoI1) ∨ (b2 = true ∧ P = dominoI2) ∨ (b3 = true ∧ P = straightI3) ∨
      (bL3 = true ∧ P = rightL3) ∨ (b4 = true ∧ P = squareO4) := by
    simp only [Finset.mem_coe, hb1, hb2, hb3, hbL3, hb4]
    refine ⟨fun hPM ↦ ?_, fun h ↦
      by rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> exact h⟩
    have hP : P ∈ ({monoI1, dominoI2, straightI3, rightL3, squareO4} : Finset _) := hM_sub hPM
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl <;> simp [hPM]
  have finish {Θ S : Type} [Fintype Θ] [Fintype S] {sΘ : Θ} {sS : S}
      {T : Set (WangTile Θ S)} {M₀ : Set (Finset (ℤ × ℤ))} (hT : IsWangDecomposition sΘ sS T M₀)
      (hΘ : Fintype.card Θ ≤ 5) (hS : Fintype.card S ≤ 3)
      (hM₀ : ∀ P, P ∈ M₀ ↔ (b2 = true ∧ P = dominoI2) ∨ (b3 = true ∧ P = straightI3) ∨
        (bL3 = true ∧ P = rightL3) ∨ (b4 = true ∧ P = squareO4)) :
      ∃ (Θ' S' : Type) (_ : Fintype Θ') (_ : Fintype S') (sharpΘ : Θ') (sharpS : S')
        (T' : Set (WangTile Θ' S')), Fintype.card Θ' ≤ 5 ∧ Fintype.card S' ≤ 3 ∧
          IsWangDecomposition sharpΘ sharpS T' (M : Set (Finset (ℤ × ℤ))) :=
    ⟨Θ, S, inferInstance, inferInstance, sΘ, sS, _, hΘ, hS, (show (if b1 then insert monoI1 M₀
      else M₀) = (M : Set (Finset (ℤ × ℤ))) from by
        ext P; rw [hM_mem P]; cases b1 <;> simp [hM₀ P]) ▸ addI1_if b1 hT⟩
  by_cases hb23L3 : b2 || b3 || bL3 = true
  · let Mbase : Set (Finset (ℤ × ℤ)) := (if b2 then {dominoI2} else ∅) ∪
      (if b3 then {straightI3} else ∅) ∪ (if bL3 then {rightL3} else ∅)
    have hMbase (P : Finset (ℤ × ℤ)) : P ∈ Mbase ↔
        (b2 = true ∧ P = dominoI2) ∨ (b3 = true ∧ P = straightI3) ∨
          (bL3 = true ∧ P = rightL3) := by
      cases b2 <;> cases b3 <;> cases bL3 <;> simp [Mbase] <;> tauto
    have hmem : (b2, b3, bL3) ∈ baseTriples := by
      cases b2 <;> cases b3 <;> cases bL3 <;>
        first | exact False.elim (Bool.false_ne_true hb23L3) | decide
    have hok := List.all_eq_true.mp baseTriples_all_ok (b2, b3, bL3) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hnotO4 : ∀ Q ∈ Mbase, ¬ RotCongruent Q squareO4 := fun Q hQ ↦
      not_rotCongruent_squareO4_of_card_ne (by
        rcases (hMbase Q).mp hQ with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          [have := isNOmino_dominoI2.card_eq; have := isNOmino_straightI3.card_eq;
           have := isNOmino_rightL3.card_eq] <;> omega)
    have hbase : IsWangDecomposition (0 : Fin 4) (0 : Fin 3)
        { w | w ∈ smallBaseTiles b2 b3 bL3 } Mbase := smallBaseDecomp b2 b3 bL3 hb23L3
    cases b4
    · exact finish hbase (by simp) (by simp) fun P ↦ by simp [hMbase P]
    · exact finish (isWangDecomposition_insert_squareO4_fin4 hbase
        (top_one_iff_of_all hok.1.2 hok.2) hnotO4) (by simp) (by simp) fun P ↦ by
          simp only [Set.mem_insert_iff, hMbase P, true_and]; rw [or_comm, or_assoc, or_assoc]
  · cases b2 <;> cases b3 <;> cases bL3 <;> try exact False.elim (hb23L3 rfl)
    cases b4
    · have hempty : IsWangDecomposition (0 : Fin 1) (0 : Fin 1) ∅ ∅ := by
        rw [isWangDecomposition_iff]; intro P ⟨u, hu⟩
        exact ⟨fun ⟨_, hQ, _⟩ ↦ hQ.elim, fun _ t ht ↦ ht ⟨u, hu⟩⟩
      exact finish hempty (by simp) (by simp) fun P ↦ by simp
    · exact finish isWangDecomposition_o4Tiles (by simp) (by simp) fun P ↦ by simp

end SmallFiveCoverage

end Papers.arxiv_2503_17698
