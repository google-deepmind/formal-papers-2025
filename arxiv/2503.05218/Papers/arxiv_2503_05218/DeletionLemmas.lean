module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Guo, Klas Markström, "Density
   Conditions for k Vertex‐Disjoint Triangles in Tripartite Graphs", arXiv:2503.05218v1,
   https://arxiv.org/abs/2503.05218, DOI: https://doi.org/10.1002/jgt.70079. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05218.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex-Deletion Edge Density Lemmas for Tripartite Graphs

This module formalizes the three vertex-deletion density lemmas from Section 3 of Mingyang Guo and
Klas Markström, *Density conditions for $k$ vertex-disjoint triangles in tripartite graphs*
(`arXiv:2503.05218v1`, DOI `10.1002/jgt.70079`), together with induced-subgraph density bridges.

## Main declarations

- `edgeDensity_induce_map`, `edgeDensity_induce_subtype`: bridge between edge densities in an
  induced subgraph `G.induce s` (such as `G - S`) and `G.edgeDensity` on the remaining vertex
  parts.
- `edgeDensity_delete_two_parts`: deletion of `S ⊆ V ∪ W` (`|S| ≤ k - 1`) preserves the two
  shifted cyclic density bounds across `(U, V \ S)` and `(U, W \ S)`.
- `edgeDensity_delete_one_part`: deletion of `S ⊆ A` (`|S| ≤ k`) from the largest part `A`
  preserves the shifted cyclic density bounds when `γ ≤ α, β`.
- `edgeDensity_delete_balanced`, `edgeDensity_delete_balanced_of_perm`: deletion of an arbitrary
  subset `V₀` (`|V₀| ≤ k - 1`) from a balanced `(k, n)`-cyclic tripartite graph preserves the
  two shifted cyclic density bounds oriented toward the minimum post-deletion density.

## Source correspondence

Corresponds to `arxiv.tex:307-470`:
- `arxiv.tex:307-321, 323-388`: `Lemma 3.1` (`edgeDensity_delete_two_parts`)
- `arxiv.tex:390-403, 407-435`: `Lemma 3.2` (`edgeDensity_delete_one_part`)
- `arxiv.tex:439-450, 452-470`: `Lemma 3.3` (`edgeDensity_delete_balanced`,
  `edgeDensity_delete_balanced_of_perm`)
-/

public section

namespace Papers.arxiv_2503_05218

open Finset

section InducedDensityBridge

/-- Edge density in the induced subgraph `G.induce s` agrees with `G.edgeDensity` on the
corresponding embedded vertex finsets. -/
theorem edgeDensity_induce_map {Vtx : Type*} (G : SimpleGraph Vtx) [DecidableRel G.Adj]
    (s : Set Vtx) [DecidableRel (G.induce s).Adj]
    (X Y : Finset s) :
    (G.induce s).edgeDensity X Y =
      G.edgeDensity (X.map (Function.Embedding.subtype (· ∈ s)))
        (Y.map (Function.Embedding.subtype (· ∈ s))) := by
  rw [SimpleGraph.edgeDensity_def, SimpleGraph.edgeDensity_def, Finset.card_map, Finset.card_map]
  congr 1
  norm_cast
  refine Finset.card_bij (fun e _ ↦ (e.1.1, e.2.1)) (fun e he ↦ ?_) (fun e₁ _ e₂ _ h ↦ ?_)
    (fun e he ↦ ?_)
  · rw [SimpleGraph.mem_interedges_iff] at he ⊢
    exact ⟨Finset.mem_map.mpr ⟨e.1, he.1, rfl⟩, Finset.mem_map.mpr ⟨e.2, he.2.1, rfl⟩, he.2.2⟩
  · exact Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1) (Subtype.ext (Prod.ext_iff.mp h).2)
  · rw [SimpleGraph.mem_interedges_iff] at he
    rcases Finset.mem_map.mp he.1 with ⟨x, hx, hx_eq⟩
    rcases Finset.mem_map.mp he.2.1 with ⟨y, hy, hy_eq⟩
    have hadj : (G.induce s).Adj x y := by
      change G.Adj x.1 y.1
      rw [show x.1 = e.1 from hx_eq, show y.1 = e.2 from hy_eq]
      exact he.2.2
    exact ⟨(x, y), (SimpleGraph.mem_interedges_iff (G.induce s)).mpr ⟨hx, hy, hadj⟩,
      Prod.ext hx_eq hy_eq⟩

/-- Edge density in `G.induce s` on subtype finsets of `X` and `Y` equals `G.edgeDensity X Y`
whenever every vertex of `X` and `Y` belongs to `s`. -/
theorem edgeDensity_induce_subtype {Vtx : Type*} (G : SimpleGraph Vtx) [DecidableRel G.Adj]
    (s : Set Vtx) [DecidablePred (· ∈ s)] [DecidableRel (G.induce s).Adj]
    {X Y : Finset Vtx} (hX : ∀ x ∈ X, x ∈ s) (hY : ∀ y ∈ Y, y ∈ s) :
    (G.induce s).edgeDensity (X.subtype (· ∈ s)) (Y.subtype (· ∈ s)) = G.edgeDensity X Y := by
  rw [edgeDensity_induce_map]
  have hmapX : (X.subtype (· ∈ s)).map (Function.Embedding.subtype (· ∈ s)) = X := by
    ext v
    simp only [Finset.mem_map, Finset.mem_subtype, Subtype.exists]
    exact ⟨fun ⟨w, hw, hv, heq⟩ ↦ heq ▸ hv, fun hv ↦ ⟨v, hX v hv, hv, rfl⟩⟩
  have hmapY : (Y.subtype (· ∈ s)).map (Function.Embedding.subtype (· ∈ s)) = Y := by
    ext v
    simp only [Finset.mem_map, Finset.mem_subtype, Subtype.exists]
    exact ⟨fun ⟨w, hw, hv, heq⟩ ↦ heq ▸ hv, fun hv ↦ ⟨v, hY v hv, hv, rfl⟩⟩
  rw [hmapX, hmapY]

end InducedDensityBridge

section PrivateHelpers

private lemma edgeDensity_sdiff_right_ge {Vtx : Type*} [DecidableEq Vtx]
    (G : SimpleGraph Vtx) [DecidableRel G.Adj] {X Y : Finset Vtx} (S : Finset Vtx)
    (hX : X.Nonempty) (hYS : (Y \ S).Nonempty) :
    ((G.edgeDensity X Y : ℝ) * Y.card - (Y ∩ S).card) / (Y \ S).card ≤
      (G.edgeDensity X (Y \ S) : ℝ) := by
  have hsub : G.interedges X Y ⊆ G.interedges X (Y \ S) ∪ X ×ˢ (Y ∩ S) := by
    intro e he
    rw [SimpleGraph.mem_interedges_iff] at he
    by_cases hmem : e.2 ∈ S
    · exact Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨he.1, Finset.mem_inter.mpr ⟨he.2.1, hmem⟩⟩)
    · exact Finset.mem_union_left _
        ((SimpleGraph.mem_interedges_iff G).mpr
          ⟨he.1, Finset.mem_sdiff.mpr ⟨he.2.1, hmem⟩, he.2.2⟩)
  have hcard :
      (G.interedges X Y).card ≤ (G.interedges X (Y \ S)).card + X.card * (Y ∩ S).card := by
    calc
      (G.interedges X Y).card ≤ (G.interedges X (Y \ S) ∪ X ×ˢ (Y ∩ S)).card :=
        Finset.card_le_card hsub
      _ ≤ (G.interedges X (Y \ S)).card + (X ×ˢ (Y ∩ S)).card := Finset.card_union_le _ _
      _ = (G.interedges X (Y \ S)).card + X.card * (Y ∩ S).card := by rw [Finset.card_product]
  have hYS_nat : 0 < (Y \ S).card := hYS.card_pos
  have hYS_pos : (0 : ℝ) < (Y \ S).card := Nat.cast_pos.mpr hYS_nat
  have hX_pos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  have hY_pos : (0 : ℝ) < Y.card := by
    have hcard_eq : (Y \ S).card + (Y ∩ S).card = Y.card := Finset.card_sdiff_add_card_inter Y S
    exact Nat.cast_pos.mpr (by omega)
  have hcardR :
      ((G.interedges X Y).card : ℝ) ≤
        ((G.interedges X (Y \ S)).card : ℝ) + (X.card : ℝ) * ((Y ∩ S).card : ℝ) := by
    exact_mod_cast hcard
  rw [SimpleGraph.edgeDensity_def, SimpleGraph.edgeDensity_def]
  push_cast
  rw [div_le_div_iff₀ hYS_pos (mul_pos hX_pos hYS_pos)]
  have hmul :
      ((G.edgeDensity X Y : ℝ) * (Y.card : ℝ) - ((Y ∩ S).card : ℝ)) *
          ((X.card : ℝ) * ((Y \ S).card : ℝ)) ≤
        ((G.interedges X (Y \ S)).card : ℝ) * ((Y \ S).card : ℝ) := by
    rw [SimpleGraph.edgeDensity_def]
    push_cast
    have hex :
        ((#(G.interedges X Y) : ℝ) / ((X.card : ℝ) * (Y.card : ℝ)) * (Y.card : ℝ) -
            ((Y ∩ S).card : ℝ)) * ((X.card : ℝ) * ((Y \ S).card : ℝ)) =
          ((#(G.interedges X Y) : ℝ) - (X.card : ℝ) * ((Y ∩ S).card : ℝ)) *
            ((Y \ S).card : ℝ) := by
      field_simp [hX_pos.ne', hY_pos.ne']
    rw [hex]
    exact mul_le_mul_of_nonneg_right (by linarith) hYS_pos.le
  simpa [SimpleGraph.edgeDensity_def] using hmul

private lemma edgeDensity_sdiff_left_ge {Vtx : Type*} [DecidableEq Vtx]
    (G : SimpleGraph Vtx) [DecidableRel G.Adj] {X Y : Finset Vtx} (S : Finset Vtx)
    (hXS : (X \ S).Nonempty) (hY : Y.Nonempty) :
    ((G.edgeDensity X Y : ℝ) * X.card - (X ∩ S).card) / (X \ S).card ≤
      (G.edgeDensity (X \ S) Y : ℝ) := by
  rw [G.edgeDensity_comm X Y, G.edgeDensity_comm (X \ S) Y]
  exact edgeDensity_sdiff_right_ge G S hY hXS

private lemma density_ineq_iff_shifted {lam eta mu r m : ℝ} (hm : 0 < m) (hrm : r < m) :
    lam * (eta - r / m) + mu > 1 ↔
      lam * ((eta * m - r) / (m - r)) + (mu * m - r) / (m - r) > 1 := by
  have hmr : 0 < m - r := sub_pos.mpr hrm
  have hm0 : m ≠ 0 := hm.ne'
  have hmr0 : m - r ≠ 0 := hmr.ne'
  constructor <;> intro h
  · have hmul : (lam * (eta - r / m) + mu) * m > 1 * m := mul_lt_mul_of_pos_right h hm
    have hnum : lam * (eta * m - r) + (mu * m - r) > m - r := by
      have hid : (lam * (eta - r / m) + mu) * m = lam * (eta * m - r) + mu * m := by
        field_simp [hm0]
      linarith
    have hdiv := div_lt_div_of_pos_right hnum hmr
    have hid2 : (lam * (eta * m - r) + (mu * m - r)) / (m - r) =
        lam * ((eta * m - r) / (m - r)) + (mu * m - r) / (m - r) := by
      field_simp [hmr0]
    rw [div_self hmr0, hid2] at hdiv
    exact hdiv
  · have hmul : (lam * ((eta * m - r) / (m - r)) + (mu * m - r) / (m - r)) * (m - r) >
        1 * (m - r) := mul_lt_mul_of_pos_right h hmr
    have hnum : (lam * (eta - r / m) + mu) * m > m := by
      have hid1 : (lam * ((eta * m - r) / (m - r)) + (mu * m - r) / (m - r)) * (m - r) =
          lam * (eta * m - r) + (mu * m - r) := by
        field_simp [hmr0]
      have hid2 : (lam * (eta - r / m) + mu) * m = lam * (eta * m - r) + mu * m := by
        field_simp [hm0]
      linarith
    have hdiv := div_lt_div_of_pos_right hnum hm
    simpa [mul_div_cancel_right₀ _ hm0, div_self hm0] using hdiv

end PrivateHelpers

section DeletionLemma1

private lemma edgeDensity_delete_two_parts_half {Vtx : Type*} [DecidableEq Vtx]
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (G : SimpleGraph Vtx) [DecidableRel G.Adj] {U V W : Finset Vtx}
    (hVW : Disjoint V W)
    (hU : n ≤ U.card) (hV : n ≤ V.card) (hW : n ≤ W.card)
    {S : Finset Vtx} (hSsub : S ⊆ V ∪ W) (hScard : S.card ≤ k - 1)
    (h1 : (G.edgeDensity U W : ℝ) * ((G.edgeDensity U V : ℝ) - ((k - 1 : ℕ) : ℝ) / V.card) +
      (G.edgeDensity V W : ℝ) > 1)
    (h2 : (G.edgeDensity U V : ℝ) * ((G.edgeDensity U W : ℝ) - ((k - 1 : ℕ) : ℝ) / W.card) +
      (G.edgeDensity V W : ℝ) > 1) :
    (G.edgeDensity U (W \ S) : ℝ) *
      ((G.edgeDensity U (V \ S) : ℝ) - ((k - 1 - S.card : ℕ) : ℝ) / (V \ S).card) +
      (G.edgeDensity (V \ S) (W \ S) : ℝ) > 1 := by
  have hSsplit : S = V ∩ S ∪ W ∩ S := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hz ↦ by
      rcases Finset.mem_union.mp (hSsub hz) with hzV | hzW
      exacts [Or.inl ⟨hzV, hz⟩, Or.inr ⟨hzW, hz⟩],
      fun hz ↦ hz.elim And.right And.right⟩
  have hdisjVSWS : Disjoint (V ∩ S) (W ∩ S) :=
    hVW.mono Finset.inter_subset_left Finset.inter_subset_left
  have hxy_nat : (V ∩ S).card + (W ∩ S).card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisjVSWS, ← hSsplit]
  have hVcard_nat : (V \ S).card + (V ∩ S).card = V.card := Finset.card_sdiff_add_card_inter V S
  have hWcard_nat : (W \ S).card + (W ∩ S).card = W.card := Finset.card_sdiff_add_card_inter W S
  have hVS_ne : (V \ S).Nonempty := Finset.card_pos.mp (by omega)
  have hWS_ne : (W \ S).Nonempty := Finset.card_pos.mp (by omega)
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
  have hlam0 : 0 ≤ (G.edgeDensity U V : ℝ) := by exact_mod_cast G.edgeDensity_nonneg U V
  have heta0 : 0 ≤ (G.edgeDensity U W : ℝ) := by exact_mod_cast G.edgeDensity_nonneg U W
  have hmu1 : (G.edgeDensity V W : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one V W
  have hVcard_cast : ((V \ S).card : ℝ) + ((V ∩ S).card : ℝ) = (V.card : ℝ) := by
    exact_mod_cast hVcard_nat
  have hWcard_cast : ((W \ S).card : ℝ) + ((W ∩ S).card : ℝ) = (W.card : ℝ) := by
    exact_mod_cast hWcard_nat
  have hxy_cast : ((V ∩ S).card : ℝ) + ((W ∩ S).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast hxy_nat
  have hr_cast_eq : ((k - 1 - S.card : ℕ) : ℝ) + (S.card : ℝ) = ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hScard
  have hy_le_nat : (W ∩ S).card ≤ k - 1 := by omega
  have hy_le_cast : ((W ∩ S).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hy_le_nat
  have hv_pos_nat : 0 < V.card := by omega
  have hw_pos_nat : 0 < W.card := by omega
  set lam : ℝ := (G.edgeDensity U V : ℝ)
  set eta : ℝ := (G.edgeDensity U W : ℝ)
  set mu : ℝ := (G.edgeDensity V W : ℝ)
  set lam' : ℝ := (G.edgeDensity U (V \ S) : ℝ)
  set eta' : ℝ := (G.edgeDensity U (W \ S) : ℝ)
  set mu₁ : ℝ := (G.edgeDensity (V \ S) W : ℝ)
  set mu' : ℝ := (G.edgeDensity (V \ S) (W \ S) : ℝ)
  set v : ℝ := (V.card : ℝ)
  set w : ℝ := (W.card : ℝ)
  set x : ℝ := ((V ∩ S).card : ℝ)
  set y : ℝ := ((W ∩ S).card : ℝ)
  set t : ℝ := (S.card : ℝ)
  set r : ℝ := ((k - 1 : ℕ) : ℝ)
  have hv_pos : 0 < v := Nat.cast_pos.mpr hv_pos_nat
  have hw_pos : 0 < w := Nat.cast_pos.mpr hw_pos_nat
  have hVScard : ((V \ S).card : ℝ) = v - x := by linarith
  have hWScard : ((W \ S).card : ℝ) = w - y := by linarith
  have hvs_pos : 0 < v - x := by
    rw [← hVScard]
    exact Nat.cast_pos.mpr hVS_ne.card_pos
  have hws_pos : 0 < w - y := by
    rw [← hWScard]
    exact Nat.cast_pos.mpr hWS_ne.card_pos
  have hxy : x + y = t := hxy_cast
  have hr_cast : ((k - 1 - S.card : ℕ) : ℝ) = r - t := by linarith
  have hlam_gt : r / v < lam := by
    by_contra! hle
    have : eta * (lam - r / v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos heta0 (sub_nonpos.mpr hle)
    linarith
  have heta_gt : r / w < eta := by
    by_contra! hle
    have : lam * (eta - r / w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam0 (sub_nonpos.mpr hle)
    linarith
  have hy0 : 0 ≤ y := Nat.cast_nonneg _
  have hlam_ge : (lam * v - x) / (v - x) ≤ lam' := by
    rw [← hVScard]
    exact edgeDensity_sdiff_right_ge G S hU_ne hVS_ne
  have heta_ge : (eta * w - y) / (w - y) ≤ eta' := by
    rw [← hWScard]
    exact edgeDensity_sdiff_right_ge G S hU_ne hWS_ne
  have hmu1_ge : (mu * v - x) / (v - x) ≤ mu₁ := by
    rw [← hVScard]
    exact edgeDensity_sdiff_left_ge G S hVS_ne hW_ne
  have hmu'_ge : ((mu * v - x) / (v - x) * w - y) / (w - y) ≤ mu' := by
    have h1' : (mu₁ * w - y) / (w - y) ≤ mu' := by
      rw [← hWScard]
      exact edgeDensity_sdiff_right_ge G S hVS_ne hWS_ne
    have h2' : ((mu * v - x) / (v - x) * w - y) / (w - y) ≤ (mu₁ * w - y) / (w - y) :=
      div_le_div_of_nonneg_right
        (sub_le_sub_right (mul_le_mul_of_nonneg_right hmu1_ge hw_pos.le) y) hws_pos.le
    exact h2'.trans h1'
  have heta_num_pos : 0 < eta * w - y := by
    have : r < eta * w := (div_lt_iff₀ hw_pos).mp heta_gt
    linarith
  have heta_lb_pos : 0 < (eta * w - y) / (w - y) := div_pos heta_num_pos hws_pos
  have hlam_lb_pos : 0 < (lam * v - x) / (v - x) - (r - t) / (v - x) := by
    have hlamv : r < lam * v := (div_lt_iff₀ hv_pos).mp hlam_gt
    have hid : (lam * v - x) / (v - x) - (r - t) / (v - x) = (lam * v - (r - y)) / (v - x) := by
      rw [← hxy]
      ring
    rw [hid]
    exact div_pos (by linarith) hvs_pos
  have hmono :
      (eta * w - y) / (w - y) * ((lam * v - x) / (v - x) - (r - t) / (v - x)) +
          ((mu * v - x) / (v - x) * w - y) / (w - y) ≤
        eta' * (lam' - (r - t) / (v - x)) + mu' := by
    have hmul :
        (eta * w - y) / (w - y) * ((lam * v - x) / (v - x) - (r - t) / (v - x)) ≤
          eta' * (lam' - (r - t) / (v - x)) :=
      mul_le_mul heta_ge (sub_le_sub_right hlam_ge _) hlam_lb_pos.le
        (heta_lb_pos.le.trans heta_ge)
    linarith
  have hvw_pos : 0 < v * w := mul_pos hv_pos hw_pos
  have hcore :
      0 < eta * (lam - r / v) + y * (eta * w - lam * v) / (v * w) + mu - 1 := by
    by_cases hp : eta * w - lam * v ≥ 0
    · have hterm : 0 ≤ y * (eta * w - lam * v) / (v * w) :=
        div_nonneg (mul_nonneg hy0 hp) hvw_pos.le
      linarith
    · push Not at hp
      have hid :
          eta * (lam - r / v) + y * (eta * w - lam * v) / (v * w) + mu - 1 =
            (lam * (eta - r / w) + mu - 1) + (r - y) * (lam * v - eta * w) / (v * w) := by
        field_simp [hv_pos.ne', hw_pos.ne']
        ring
      rw [hid]
      have hterm : 0 ≤ (r - y) * (lam * v - eta * w) / (v * w) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hy_le_cast) (by linarith)) hvw_pos.le
      linarith
  have hid_main :
      (eta * w - y) / (w - y) * ((lam * v - x) / (v - x) - (r - t) / (v - x)) +
          ((mu * v - x) / (v - x) * w - y) / (w - y) - 1 =
        v * w / ((w - y) * (v - x)) *
          ((eta * (lam - r / v) + y * (eta * w - lam * v) / (v * w) + mu - 1) +
            y * (r - y) / (v * w)) := by
    rw [← hxy]
    field_simp [hv_pos.ne', hw_pos.ne', hvs_pos.ne', hws_pos.ne']
    ring
  have hextra : 0 ≤ y * (r - y) / (v * w) :=
    div_nonneg (mul_nonneg hy0 (sub_nonneg.mpr hy_le_cast)) hvw_pos.le
  have hfac : 0 < v * w / ((w - y) * (v - x)) :=
    div_pos hvw_pos (mul_pos hws_pos hvs_pos)
  have hstrict :
      1 < (eta * w - y) / (w - y) * ((lam * v - x) / (v - x) - (r - t) / (v - x)) +
        ((mu * v - x) / (v - x) * w - y) / (w - y) := by
    have hprod : 0 < v * w / ((w - y) * (v - x)) *
        ((eta * (lam - r / v) + y * (eta * w - lam * v) / (v * w) + mu - 1) +
          y * (r - y) / (v * w)) :=
      mul_pos hfac (by linarith)
    linarith
  rw [hr_cast, hVScard]
  exact hstrict.trans_le hmono

/-- Deleting a subset `S ⊆ V ∪ W` of size at most `k - 1` from a tripartite graph `G` preserves
both shifted cyclic density bounds across `(U, V \ S)` and `(U, W \ S)`. -/
theorem edgeDensity_delete_two_parts {Vtx : Type*} [Fintype Vtx] [DecidableEq Vtx]
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (G : SimpleGraph Vtx) [DecidableRel G.Adj] {U V W : Finset Vtx}
    (hG : G.IsTripartiteWith U V W)
    (hU : n ≤ U.card) (hV : n ≤ V.card) (hW : n ≤ W.card)
    {S : Finset Vtx} (hSsub : S ⊆ V ∪ W) (hScard : S.card ≤ k - 1)
    (h1 : (G.edgeDensity U W : ℝ) * ((G.edgeDensity U V : ℝ) - ((k - 1 : ℕ) : ℝ) / V.card) +
      (G.edgeDensity V W : ℝ) > 1)
    (h2 : (G.edgeDensity U V : ℝ) * ((G.edgeDensity U W : ℝ) - ((k - 1 : ℕ) : ℝ) / W.card) +
      (G.edgeDensity V W : ℝ) > 1) :
    (G.edgeDensity U (W \ S) : ℝ) *
        ((G.edgeDensity U (V \ S) : ℝ) - ((k - 1 - S.card : ℕ) : ℝ) / (V \ S).card) +
        (G.edgeDensity (V \ S) (W \ S) : ℝ) > 1 ∧
      (G.edgeDensity U (V \ S) : ℝ) *
        ((G.edgeDensity U (W \ S) : ℝ) - ((k - 1 - S.card : ℕ) : ℝ) / (W \ S).card) +
        (G.edgeDensity (V \ S) (W \ S) : ℝ) > 1 := by
  have hG' := hG.symm_yz
  refine ⟨edgeDensity_delete_two_parts_half hk hkn G hG.2.2.1 hU hV hW hSsub hScard h1 h2, ?_⟩
  have hSsub' : S ⊆ W ∪ V := by simpa only [Finset.union_comm] using hSsub
  have h1' :
      (G.edgeDensity U V : ℝ) * ((G.edgeDensity U W : ℝ) - ((k - 1 : ℕ) : ℝ) / W.card) +
        (G.edgeDensity W V : ℝ) > 1 := by
    simpa only [G.edgeDensity_comm W V] using h2
  have h2' :
      (G.edgeDensity U W : ℝ) * ((G.edgeDensity U V : ℝ) - ((k - 1 : ℕ) : ℝ) / V.card) +
        (G.edgeDensity W V : ℝ) > 1 := by
    simpa only [G.edgeDensity_comm W V] using h1
  have res := edgeDensity_delete_two_parts_half hk hkn G hG'.2.2.1 hU hW hV hSsub' hScard h1' h2'
  simpa only [G.edgeDensity_comm (W \ S) (V \ S)] using res

end DeletionLemma1

section DeletionLemma2

private lemma edgeDensity_delete_one_part_half_disjoint {Vtx : Type*} [DecidableEq Vtx]
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (G : SimpleGraph Vtx) [DecidableRel G.Adj] {A B C : Finset Vtx}
    (hnB : n ≤ B.card) (hnC : n ≤ C.card)
    (hBA : B.card ≤ A.card) (hCA : C.card ≤ A.card)
    (hγA : (G.edgeDensity B C : ℝ) ≤ (G.edgeDensity A B : ℝ))
    {S : Finset Vtx} (hSA : S ⊆ A) (hScard : S.card ≤ k)
    (h1 : (G.edgeDensity A C : ℝ) * ((G.edgeDensity A B : ℝ) - (k : ℝ) / B.card) +
      (G.edgeDensity B C : ℝ) > 1)
    (h2 : (G.edgeDensity A B : ℝ) * ((G.edgeDensity A C : ℝ) - (k : ℝ) / C.card) +
      (G.edgeDensity B C : ℝ) > 1) :
    (G.edgeDensity (A \ S) B : ℝ) *
      ((G.edgeDensity (A \ S) C : ℝ) - ((k - S.card : ℕ) : ℝ) / C.card) +
      (G.edgeDensity B C : ℝ) > 1 := by
  by_cases hS0 : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
    simpa [hSe, hS0] using h2
  have hα0 : 0 ≤ (G.edgeDensity A B : ℝ) := by exact_mod_cast G.edgeDensity_nonneg A B
  have hβ0 : 0 ≤ (G.edgeDensity A C : ℝ) := by exact_mod_cast G.edgeDensity_nonneg A C
  have hγ0 : 0 ≤ (G.edgeDensity B C : ℝ) := by exact_mod_cast G.edgeDensity_nonneg B C
  have hα1 : (G.edgeDensity A B : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one A B
  have hβ1 : (G.edgeDensity A C : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one A C
  have hγ1 : (G.edgeDensity B C : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one B C
  have hAScard_nat : (A \ S).card + S.card = A.card := by
    have hle := Finset.card_le_card hSA
    rw [Finset.card_sdiff_of_subset hSA, Nat.sub_add_cancel hle]
  have hAScard_cast : ((A \ S).card : ℝ) + (S.card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast hAScard_nat
  have hkr_cast_eq : ((k - S.card : ℕ) : ℝ) + (S.card : ℝ) = (k : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hScard
  have hB_pos_nat : 0 < B.card := by omega
  have hC_pos_nat : 0 < C.card := by omega
  set α : ℝ := (G.edgeDensity A B : ℝ)
  set β : ℝ := (G.edgeDensity A C : ℝ)
  set γ : ℝ := (G.edgeDensity B C : ℝ)
  set α' : ℝ := (G.edgeDensity (A \ S) B : ℝ)
  set β' : ℝ := (G.edgeDensity (A \ S) C : ℝ)
  set a : ℝ := (A.card : ℝ)
  set b : ℝ := (B.card : ℝ)
  set c : ℝ := (C.card : ℝ)
  set r : ℝ := (k : ℝ)
  set t : ℝ := (S.card : ℝ)
  have hr_pos : 0 < r := Nat.cast_pos.mpr hk
  have hb_pos : 0 < b := Nat.cast_pos.mpr hB_pos_nat
  have hc_pos : 0 < c := Nat.cast_pos.mpr hC_pos_nat
  have hba : b ≤ a := Nat.cast_le.mpr hBA
  have hca : c ≤ a := Nat.cast_le.mpr hCA
  have ha_pos : 0 < a := hc_pos.trans_le hca
  have hα_gt : r / b < α := by
    by_contra! hle
    have : β * (α - r / b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ0 (sub_nonpos.mpr hle)
    linarith
  have hβ_gt : r / c < β := by
    by_contra! hle
    have : α * (β - r / c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα0 (sub_nonpos.mpr hle)
    linarith
  have hrc : r < c := (div_lt_one hc_pos).mp (hβ_gt.trans_le hβ1)
  have hrb : r < b := (div_lt_one hb_pos).mp (hα_gt.trans_le hα1)
  have hrb_nat : k < B.card := Nat.cast_lt.mp hrb
  have hAS_ne : (A \ S).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hSA]; omega)
  have hB_ne : B.Nonempty := Finset.card_pos.mp hB_pos_nat
  have hC_ne : C.Nonempty := Finset.card_pos.mp hC_pos_nat
  have hAScard : ((A \ S).card : ℝ) = a - t := by linarith
  have hAS_pos : 0 < a - t := by
    rw [← hAScard]
    exact Nat.cast_pos.mpr hAS_ne.card_pos
  have htr : t ≤ r := Nat.cast_le.mpr hScard
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  have hkr_cast : ((k - S.card : ℕ) : ℝ) = r - t := by linarith
  have hinter : A ∩ S = S := Finset.inter_eq_right.mpr hSA
  have hα_ge : (α * a - t) / (a - t) ≤ α' := by
    have hle := edgeDensity_sdiff_left_ge G S hAS_ne hB_ne
    rw [hinter, hAScard] at hle
    exact hle
  have hβ_ge : (β * a - t) / (a - t) ≤ β' := by
    have hle := edgeDensity_sdiff_left_ge G S hAS_ne hC_ne
    rw [hinter, hAScard] at hle
    exact hle
  have hα0_pos : 0 < (α * a - t) / (a - t) := by
    have hr_lt_αa : r < α * a := by
      have : r < α * b := (div_lt_iff₀ hb_pos).mp hα_gt
      have : α * b ≤ α * a := mul_le_mul_of_nonneg_left hba hα0
      linarith
    exact div_pos (by linarith) hAS_pos
  have hβc_gt : r < β * c := (div_lt_iff₀ hc_pos).mp hβ_gt
  have hβ0_num_pos : 0 < (β * a - t) / (a - t) * c - (r - t) := by
    have hid : ((β * a - t) / (a - t) * c - (r - t)) * (a - t) =
        a * (β * c - r) + t * (a - c) + t * (r - t) := by
      field_simp [hAS_pos.ne']
      ring
    have hrhs : 0 < a * (β * c - r) + t * (a - c) + t * (r - t) := by
      have h1' : 0 < a * (β * c - r) := mul_pos ha_pos (by linarith)
      have h2' : 0 ≤ t * (a - c) := mul_nonneg ht0 (sub_nonneg.mpr hca)
      have h3' : 0 ≤ t * (r - t) := mul_nonneg ht0 (sub_nonneg.mpr htr)
      linarith
    nlinarith
  have hcrt_pos : 0 < c - (r - t) := by linarith
  have hrtc : r - t < c := sub_pos.mp hcrt_pos
  have hcr_pos : 0 < c - r := sub_pos.mpr hrc
  have hcr_le_at : c - r ≤ a - t := by linarith
  have h2_shift : α * ((β * c - r) / (c - r)) + (γ * c - r) / (c - r) > 1 :=
    (density_ineq_iff_shifted hc_pos hrc).mp h2
  set α₀ : ℝ := (α * a - t) / (a - t)
  set β₀ : ℝ := (β * a - t) / (a - t)
  have hdiff_id :
      (α₀ * ((β₀ * c - (r - t)) / (c - (r - t))) + (γ * c - (r - t)) / (c - (r - t))) -
          (α * ((β * c - r) / (c - r)) + (γ * c - r) / (c - r)) =
        t * c / (c - (r - t)) *
            ((1 - γ + α * (1 - β)) / (c - r) - (α * (1 - β) + β * (1 - α)) / (a - t)) +
          t * (1 - α) * (r - t) / ((a - t) * (c - (r - t))) +
          t ^ 2 * (1 - α) * (1 - β) * c / ((a - t) ^ 2 * (c - (r - t))) := by
    dsimp only [α₀, β₀]
    field_simp [hAS_pos.ne', hcr_pos.ne', hcrt_pos.ne']
    ring
  have hQ_nonneg : 0 ≤ α * (1 - β) + β * (1 - α) :=
    add_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hβ1)) (mul_nonneg hβ0 (sub_nonneg.mpr hα1))
  have hterm1 :
      0 ≤ t * c / (c - (r - t)) *
        ((1 - γ + α * (1 - β)) / (c - r) - (α * (1 - β) + β * (1 - α)) / (a - t)) := by
    have hdiv_le : (α * (1 - β) + β * (1 - α)) / (a - t) ≤
        (α * (1 - β) + β * (1 - α)) / (c - r) :=
      div_le_div_of_nonneg_left hQ_nonneg hcr_pos hcr_le_at
    have hnum_ge : 0 ≤ (1 - γ + α * (1 - β)) - (α * (1 - β) + β * (1 - α)) := by
      have hfac : (1 - α) * (1 - β) ≥ 0 :=
        mul_nonneg (sub_nonneg.mpr hα1) (sub_nonneg.mpr hβ1)
      linarith
    have hbr_nonneg :
        0 ≤ (1 - γ + α * (1 - β)) / (c - r) - (α * (1 - β) + β * (1 - α)) / (a - t) := by
      have : 0 ≤ (1 - γ + α * (1 - β)) / (c - r) - (α * (1 - β) + β * (1 - α)) / (c - r) := by
        rw [← sub_div]
        exact div_nonneg hnum_ge hcr_pos.le
      linarith
    have hpre : 0 ≤ t * c / (c - (r - t)) :=
      div_nonneg (mul_nonneg ht0 hc_pos.le) hcrt_pos.le
    exact mul_nonneg hpre hbr_nonneg
  have hterm2 : 0 ≤ t * (1 - α) * (r - t) / ((a - t) * (c - (r - t))) :=
    div_nonneg (mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr hα1)) (sub_nonneg.mpr htr))
      (mul_nonneg hAS_pos.le hcrt_pos.le)
  have hterm3 : 0 ≤ t ^ 2 * (1 - α) * (1 - β) * c / ((a - t) ^ 2 * (c - (r - t))) :=
    div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hα1))
        (sub_nonneg.mpr hβ1)) hc_pos.le)
      (mul_nonneg (sq_nonneg (a - t)) hcrt_pos.le)
  have h0_gt :
      α₀ * ((β₀ * c - (r - t)) / (c - (r - t))) + (γ * c - (r - t)) / (c - (r - t)) > 1 := by
    linarith
  have hmono :
      α₀ * ((β₀ * c - (r - t)) / (c - (r - t))) + (γ * c - (r - t)) / (c - (r - t)) ≤
        α' * ((β' * c - (r - t)) / (c - (r - t))) + (γ * c - (r - t)) / (c - (r - t)) := by
    have hfrac_le :
        (β₀ * c - (r - t)) / (c - (r - t)) ≤ (β' * c - (r - t)) / (c - (r - t)) :=
      div_le_div_of_nonneg_right (sub_le_sub_right (mul_le_mul_of_nonneg_right hβ_ge hc_pos.le) _)
        hcrt_pos.le
    have hfrac_pos : 0 ≤ (β₀ * c - (r - t)) / (c - (r - t)) :=
      (div_pos hβ0_num_pos hcrt_pos).le
    have hmul := mul_le_mul hα_ge hfrac_le hfrac_pos (hα0_pos.le.trans hα_ge)
    linarith
  have hshift_gt :
      α' * ((β' * c - (r - t)) / (c - (r - t))) + (γ * c - (r - t)) / (c - (r - t)) > 1 :=
    h0_gt.trans_le hmono
  rw [hkr_cast]
  exact (density_ineq_iff_shifted hc_pos hrtc).mpr hshift_gt

private lemma edgeDensity_delete_one_part_disjoint {Vtx : Type*} [DecidableEq Vtx]
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (G : SimpleGraph Vtx) [DecidableRel G.Adj] {A B C : Finset Vtx}
    (hnB : n ≤ B.card) (hnC : n ≤ C.card)
    (hBA : B.card ≤ A.card) (hCA : C.card ≤ A.card)
    (hγA : (G.edgeDensity B C : ℝ) ≤ (G.edgeDensity A B : ℝ))
    (hγB : (G.edgeDensity B C : ℝ) ≤ (G.edgeDensity A C : ℝ))
    {S : Finset Vtx} (hSA : S ⊆ A) (hScard : S.card ≤ k)
    (h1 : (G.edgeDensity A C : ℝ) * ((G.edgeDensity A B : ℝ) - (k : ℝ) / B.card) +
      (G.edgeDensity B C : ℝ) > 1)
    (h2 : (G.edgeDensity A B : ℝ) * ((G.edgeDensity A C : ℝ) - (k : ℝ) / C.card) +
      (G.edgeDensity B C : ℝ) > 1) :
    (G.edgeDensity (A \ S) C : ℝ) *
        ((G.edgeDensity (A \ S) B : ℝ) - ((k - S.card : ℕ) : ℝ) / B.card) +
        (G.edgeDensity B C : ℝ) > 1 ∧
      (G.edgeDensity (A \ S) B : ℝ) *
        ((G.edgeDensity (A \ S) C : ℝ) - ((k - S.card : ℕ) : ℝ) / C.card) +
        (G.edgeDensity B C : ℝ) > 1 := by
  refine ⟨?_, edgeDensity_delete_one_part_half_disjoint hk hkn G hnB hnC hBA hCA hγA hSA hScard
    h1 h2⟩
  have hγB' : (G.edgeDensity C B : ℝ) ≤ (G.edgeDensity A C : ℝ) := by
    simpa only [G.edgeDensity_comm C B] using hγB
  have h1' : (G.edgeDensity A B : ℝ) * ((G.edgeDensity A C : ℝ) - (k : ℝ) / C.card) +
      (G.edgeDensity C B : ℝ) > 1 := by
    simpa only [G.edgeDensity_comm C B] using h2
  have h2' : (G.edgeDensity A C : ℝ) * ((G.edgeDensity A B : ℝ) - (k : ℝ) / B.card) +
      (G.edgeDensity C B : ℝ) > 1 := by
    simpa only [G.edgeDensity_comm C B] using h1
  have res := edgeDensity_delete_one_part_half_disjoint hk hkn G hnC hnB hCA hBA hγB' hSA hScard
    h1' h2'
  simpa only [G.edgeDensity_comm C B] using res

/-- Deleting a subset `S ⊆ A` of size at most `k` from the largest part `A` preserves both
shifted cyclic density bounds whenever `d(B, C) ≤ d(A, B)` and `d(B, C) ≤ d(A, C)`. -/
theorem edgeDensity_delete_one_part {Vtx : Type*} [Fintype Vtx] [DecidableEq Vtx]
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (G : SimpleGraph Vtx) [DecidableRel G.Adj] {A B C : Finset Vtx}
    (_hG : G.IsTripartiteWith A B C)
    (hnB : n ≤ B.card) (hnC : n ≤ C.card)
    (hBA : B.card ≤ A.card) (hCA : C.card ≤ A.card)
    (hγA : (G.edgeDensity B C : ℝ) ≤ (G.edgeDensity A B : ℝ))
    (hγB : (G.edgeDensity B C : ℝ) ≤ (G.edgeDensity A C : ℝ))
    {S : Finset Vtx} (hSA : S ⊆ A) (hScard : S.card ≤ k)
    (h1 : (G.edgeDensity A C : ℝ) * ((G.edgeDensity A B : ℝ) - (k : ℝ) / B.card) +
      (G.edgeDensity B C : ℝ) > 1)
    (h2 : (G.edgeDensity A B : ℝ) * ((G.edgeDensity A C : ℝ) - (k : ℝ) / C.card) +
      (G.edgeDensity B C : ℝ) > 1) :
    (G.edgeDensity (A \ S) C : ℝ) *
        ((G.edgeDensity (A \ S) B : ℝ) - ((k - S.card : ℕ) : ℝ) / B.card) +
        (G.edgeDensity B C : ℝ) > 1 ∧
      (G.edgeDensity (A \ S) B : ℝ) *
        ((G.edgeDensity (A \ S) C : ℝ) - ((k - S.card : ℕ) : ℝ) / C.card) +
        (G.edgeDensity B C : ℝ) > 1 :=
  edgeDensity_delete_one_part_disjoint hk hkn G hnB hnC hBA hCA hγA hγB hSA hScard h1 h2

end DeletionLemma2

section DeletionLemma3

private def augCrossGraph {Vtx : Type*} (G : SimpleGraph Vtx) (S X : Finset Vtx) :
    SimpleGraph Vtx where
  Adj x y := x ≠ y ∧ (G.Adj x y ∨ (x ∈ S ∧ y ∈ X) ∨ (y ∈ S ∧ x ∈ X))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelAugCrossGraph {Vtx : Type*} [DecidableEq Vtx]
    (G : SimpleGraph Vtx) [DecidableRel G.Adj] (S X : Finset Vtx) :
    DecidableRel (augCrossGraph G S X).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (x ≠ y ∧ (G.Adj x y ∨ (x ∈ S ∧ y ∈ X) ∨ (y ∈ S ∧ x ∈ X))))

private lemma le_augCrossGraph {Vtx : Type*} (G : SimpleGraph Vtx) (S X : Finset Vtx) :
    G ≤ augCrossGraph G S X :=
  fun _ _ hadj ↦ ⟨G.ne_of_adj hadj, Or.inl hadj⟩

private lemma augCrossGraph_edgeDensity_le {Vtx : Type*} [DecidableEq Vtx] (G : SimpleGraph Vtx)
    [DecidableRel G.Adj] (S X P Q : Finset Vtx) :
    G.edgeDensity P Q ≤ (augCrossGraph G S X).edgeDensity P Q := by
  rw [SimpleGraph.edgeDensity_def, SimpleGraph.edgeDensity_def]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  norm_cast
  refine Finset.card_le_card fun e he ↦ ?_
  rw [SimpleGraph.mem_interedges_iff] at he ⊢
  exact ⟨he.1, he.2.1, le_augCrossGraph G S X he.2.2⟩

private lemma augCrossGraph_edgeDensity_eq_of_disjoint {Vtx : Type*} [DecidableEq Vtx]
    (G : SimpleGraph Vtx) [DecidableRel G.Adj] (S X : Finset Vtx)
    {P Q : Finset Vtx} (hPS : Disjoint P S) (hQS : Disjoint Q S) :
    (augCrossGraph G S X).edgeDensity P Q = G.edgeDensity P Q := by
  rw [SimpleGraph.edgeDensity_def, SimpleGraph.edgeDensity_def]
  congr 1
  norm_cast
  congr 1
  ext e
  rw [SimpleGraph.mem_interedges_iff, SimpleGraph.mem_interedges_iff]
  constructor
  · rintro ⟨hp, hq, _, hadj | ⟨h1, _⟩ | ⟨h2, _⟩⟩
    · exact ⟨hp, hq, hadj⟩
    · exact False.elim (Finset.disjoint_left.mp hPS hp h1)
    · exact False.elim (Finset.disjoint_left.mp hQS hq h2)
  · rintro ⟨hp, hq, hadj⟩
    exact ⟨hp, hq, le_augCrossGraph G S X hadj⟩

private lemma augCrossGraph_edgeDensity_ge_of_partition {Vtx : Type*} [DecidableEq Vtx]
    (G : SimpleGraph Vtx) [DecidableRel G.Adj] {U V₀ Q R : Finset Vtx}
    (hUQ : Disjoint U Q) (hQR : Q ⊆ R)
    {μ : ℝ} (hμ1 : μ ≤ 1) (hμ_le : μ ≤ (G.edgeDensity (U \ V₀) Q : ℝ))
    (hU : U.Nonempty) (hQ : Q.Nonempty) :
    μ ≤ ((augCrossGraph G (V₀ ∩ U) R).edgeDensity U Q : ℝ) := by
  let S₂ : Finset Vtx := V₀ ∩ U
  let U' : Finset Vtx := U \ V₀
  let Gaug : SimpleGraph Vtx := augCrossGraph G (V₀ ∩ U) R
  have hUeq : U = U' ∪ S₂ := by
    ext u
    simp only [U', S₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdisj : Disjoint U' S₂ := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_inter.mp hu2).1
  have hUcard : U.card = U'.card + S₂.card := by
    rw [hUeq, Finset.card_union_of_disjoint hdisj]
  have hinter_eq : Gaug.interedges U Q = Gaug.interedges U' Q ∪ Gaug.interedges S₂ Q := by
    ext e
    simp only [Finset.mem_union, SimpleGraph.mem_interedges_iff]
    have hmem : e.1 ∈ U ↔ e.1 ∈ U' ∨ e.1 ∈ S₂ := by
      simp only [U', S₂, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    tauto
  have hinter_disj : Disjoint (Gaug.interedges U' Q) (Gaug.interedges S₂ Q) :=
    SimpleGraph.interedges_disjoint_left Gaug hdisj Q
  have hcard_split :
      (Gaug.interedges U Q).card = (Gaug.interedges U' Q).card + (Gaug.interedges S₂ Q).card := by
    rw [hinter_eq, Finset.card_union_of_disjoint hinter_disj]
  have hU'S2 : Disjoint U' S₂ := hdisj
  have hQS2 : Disjoint Q S₂ := hUQ.symm.mono_right Finset.inter_subset_right
  have hinter1 : (Gaug.interedges U' Q).card = (G.interedges U' Q).card := by
    have heq : Gaug.interedges U' Q = G.interedges U' Q := by
      ext e
      rw [SimpleGraph.mem_interedges_iff, SimpleGraph.mem_interedges_iff]
      constructor
      · rintro ⟨hp, hq, _, hadj | ⟨h1, _⟩ | ⟨h2, _⟩⟩
        · exact ⟨hp, hq, hadj⟩
        · exact False.elim (Finset.disjoint_left.mp hU'S2 hp h1)
        · exact False.elim (Finset.disjoint_left.mp hQS2 hq h2)
      · rintro ⟨hp, hq, hadj⟩
        exact ⟨hp, hq, le_augCrossGraph G (V₀ ∩ U) R hadj⟩
    rw [heq]
  have hinter2 : (Gaug.interedges S₂ Q).card = S₂.card * Q.card := by
    have heq : Gaug.interedges S₂ Q = S₂ ×ˢ Q := by
      ext e
      rw [SimpleGraph.mem_interedges_iff, Finset.mem_product]
      constructor
      · exact fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have hne : e.1 ≠ e.2 :=
          fun heq ↦ Finset.disjoint_left.mp hUQ (Finset.inter_subset_right h1) (heq ▸ h2)
        exact ⟨h1, h2, hne, Or.inr (Or.inl ⟨h1, hQR h2⟩)⟩
    rw [heq, Finset.card_product]
  have hU_pos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
  have hQ_pos : (0 : ℝ) < Q.card := Nat.cast_pos.mpr hQ.card_pos
  have hbound1 : μ * ((U'.card : ℝ) * (Q.card : ℝ)) ≤ ((G.interedges U' Q).card : ℝ) := by
    have hμ_le' : μ ≤ ((G.interedges U' Q).card : ℝ) / ((U'.card : ℝ) * (Q.card : ℝ)) := by
      simpa [SimpleGraph.edgeDensity_def] using hμ_le
    rcases Nat.eq_zero_or_pos U'.card with h0 | hU'pos
    · have h0R : (U'.card : ℝ) = 0 := by exact_mod_cast h0
      rw [h0R]
      simp
    · have hU'Q_pos : (0 : ℝ) < (U'.card : ℝ) * (Q.card : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hU'pos) hQ_pos
      exact (le_div_iff₀ hU'Q_pos).mp hμ_le'
  have hbound2 : μ * ((S₂.card : ℝ) * (Q.card : ℝ)) ≤ (S₂.card : ℝ) * (Q.card : ℝ) :=
    mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hμ1
  have htotal : μ * ((U.card : ℝ) * (Q.card : ℝ)) ≤ ((Gaug.interedges U Q).card : ℝ) := by
    have hcardR :
        ((Gaug.interedges U Q).card : ℝ) =
          ((G.interedges U' Q).card : ℝ) + (S₂.card : ℝ) * (Q.card : ℝ) := by
      have : (Gaug.interedges U Q).card = (G.interedges U' Q).card + S₂.card * Q.card := by
        rw [hcard_split, hinter1, hinter2]
      exact_mod_cast this
    have hUcardR : (U.card : ℝ) = (U'.card : ℝ) + (S₂.card : ℝ) := by exact_mod_cast hUcard
    rw [hcardR, hUcardR]
    linarith
  rw [SimpleGraph.edgeDensity_def]
  push_cast
  exact (le_div_iff₀ (mul_pos hU_pos hQ_pos)).mpr htotal

/-- Deleting a subset `V₀` of size at most `k - 1` from a balanced `(k, n)`-cyclic tripartite
graph preserves the two shifted cyclic density bounds oriented toward the minimum post-deletion
edge density `d(G[V \ V₀, W \ V₀])`. -/
theorem edgeDensity_delete_balanced {Vtx : Type*} [Fintype Vtx] [DecidableEq Vtx]
    {n k : ℕ} {G : SimpleGraph Vtx} [DecidableRel G.Adj] {U V W : Finset Vtx}
    (hG : G.IsTripartiteWith U V W)
    (hU : U.card = n) (hV : V.card = n) (hW : W.card = n)
    (hcyc : IsKNCyclic k n (G.edgeDensity U V : ℝ) (G.edgeDensity U W : ℝ)
      (G.edgeDensity V W : ℝ))
    {V₀ : Finset Vtx} (hV₀ : V₀.card ≤ k - 1)
    (hμ_η : (G.edgeDensity (V \ V₀) (W \ V₀) : ℝ) ≤ (G.edgeDensity (U \ V₀) (V \ V₀) : ℝ))
    (hμ_lam : (G.edgeDensity (V \ V₀) (W \ V₀) : ℝ) ≤ (G.edgeDensity (U \ V₀) (W \ V₀) : ℝ)) :
    (G.edgeDensity (U \ V₀) (W \ V₀) : ℝ) *
        ((G.edgeDensity (U \ V₀) (V \ V₀) : ℝ) -
          ((k - 1 - V₀.card : ℕ) : ℝ) / (V \ V₀).card) +
        (G.edgeDensity (V \ V₀) (W \ V₀) : ℝ) > 1 ∧
      (G.edgeDensity (U \ V₀) (V \ V₀) : ℝ) *
        ((G.edgeDensity (U \ V₀) (W \ V₀) : ℝ) -
          ((k - 1 - V₀.card : ℕ) : ℝ) / (W \ V₀).card) +
        (G.edgeDensity (V \ V₀) (W \ V₀) : ℝ) > 1 := by
  rw [isKNCyclic_iff] at hcyc
  rcases hcyc with ⟨_, _, _, hk, hkn, hcyc1, hcyc2, _⟩
  set S₁ : Finset Vtx := V₀ ∩ (V ∪ W)
  set S₂ : Finset Vtx := V₀ ∩ U
  have hS1_sub : S₁ ⊆ V ∪ W := Finset.inter_subset_right
  have hS2_sub : S₂ ⊆ U := Finset.inter_subset_right
  have hS1S2_disj : Disjoint S₁ S₂ := by
    have hdisj_U : Disjoint (V ∪ W) U :=
      Finset.disjoint_union_left.mpr ⟨hG.1.symm, hG.2.1.symm⟩
    exact hdisj_U.mono Finset.inter_subset_right Finset.inter_subset_right
  have hV₀_split : V₀ = S₁ ∪ S₂ := by
    ext x
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim And.left And.left⟩
    rcases hG.mem_parts x with hxU | hxV | hxW
    exacts [Or.inr ⟨hx, hxU⟩, Or.inl ⟨hx, Or.inl hxV⟩, Or.inl ⟨hx, Or.inr hxW⟩]
  have hV₀_card : S₁.card + S₂.card = V₀.card := by
    rw [← Finset.card_union_of_disjoint hS1S2_disj, ← hV₀_split]
  have hS1_card : S₁.card ≤ k - 1 := by omega
  have hVsdiff : V \ S₁ = V \ V₀ := by
    ext x
    simp only [S₁, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    tauto
  have hWsdiff : W \ S₁ = W \ V₀ := by
    ext x
    simp only [S₁, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    tauto
  have hUsdiff : U \ S₂ = U \ V₀ := by
    ext x
    simp only [S₂, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have h1' : (G.edgeDensity U W : ℝ) * ((G.edgeDensity U V : ℝ) - ((k - 1 : ℕ) : ℝ) / V.card) +
      (G.edgeDensity V W : ℝ) > 1 := by
    simpa only [hV] using hcyc1
  have h2' : (G.edgeDensity U V : ℝ) * ((G.edgeDensity U W : ℝ) - ((k - 1 : ℕ) : ℝ) / W.card) +
      (G.edgeDensity V W : ℝ) > 1 := by
    simpa only [hW] using hcyc2
  have hdel1 := edgeDensity_delete_two_parts hk hkn.le G hG hU.ge hV.ge hW.ge hS1_sub hS1_card
    h1' h2'
  rw [hVsdiff, hWsdiff] at hdel1
  by_cases hS1_eq : S₁.card = k - 1
  · have hS2_zero : S₂.card = 0 := by omega
    have hS2_empty : S₂ = ∅ := Finset.card_eq_zero.mp hS2_zero
    have hUV₀ : U \ V₀ = U := by rw [← hUsdiff, hS2_empty, Finset.sdiff_empty]
    have hk_zero : k - 1 - V₀.card = 0 := by omega
    have hk1_zero : k - 1 - S₁.card = 0 := by omega
    rw [hUV₀, hk_zero]
    simpa only [hk1_zero] using hdel1
  · set k₂ : ℕ := k - 1 - S₁.card
    have hk₂_pos : 1 ≤ k₂ := by omega
    set V' : Finset Vtx := V \ V₀
    set W' : Finset Vtx := W \ V₀
    have hV'eq : V'.card = (V \ S₁).card := by rw [hVsdiff]
    have hW'eq : W'.card = (W \ S₁).card := by rw [hWsdiff]
    have hV'_ge : k₂ ≤ V'.card := by
      have := Finset.card_sdiff_add_card_inter V S₁
      have hle : (V ∩ S₁).card ≤ S₁.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hW'_ge : k₂ ≤ W'.card := by
      have := Finset.card_sdiff_add_card_inter W S₁
      have hle : (W ∩ S₁).card ≤ S₁.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hV'_le_U : V'.card ≤ U.card := by
      rw [hU, ← hV]
      exact Finset.card_le_card Finset.sdiff_subset
    have hW'_le_U : W'.card ≤ U.card := by
      rw [hU, ← hW]
      exact Finset.card_le_card Finset.sdiff_subset
    have hS2_le_k2 : S₂.card ≤ k₂ := by omega
    set Gaug : SimpleGraph Vtx := augCrossGraph G S₂ (V' ∪ W')
    have hdisj_UV' : Disjoint U V' := hG.1.mono_right Finset.sdiff_subset
    have hdisj_UW' : Disjoint U W' := hG.2.1.mono_right Finset.sdiff_subset
    have hdisj_V'S2 : Disjoint V' S₂ := hdisj_UV'.symm.mono_right Finset.inter_subset_right
    have hdisj_W'S2 : Disjoint W' S₂ := hdisj_UW'.symm.mono_right Finset.inter_subset_right
    have hdisj_U'S2 : Disjoint (U \ V₀) S₂ := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_inter.mp hu2).1
    have hV'W'_eq : (Gaug.edgeDensity V' W' : ℝ) = (G.edgeDensity V' W' : ℝ) := by
      exact_mod_cast augCrossGraph_edgeDensity_eq_of_disjoint G S₂ (V' ∪ W') hdisj_V'S2 hdisj_W'S2
    have hU'V'_eq : (Gaug.edgeDensity (U \ V₀) V' : ℝ) = (G.edgeDensity (U \ V₀) V' : ℝ) := by
      exact_mod_cast augCrossGraph_edgeDensity_eq_of_disjoint G S₂ (V' ∪ W') hdisj_U'S2 hdisj_V'S2
    have hU'W'_eq : (Gaug.edgeDensity (U \ V₀) W' : ℝ) = (G.edgeDensity (U \ V₀) W' : ℝ) := by
      exact_mod_cast augCrossGraph_edgeDensity_eq_of_disjoint G S₂ (V' ∪ W') hdisj_U'S2 hdisj_W'S2
    have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hV'_ne : V'.Nonempty := Finset.card_pos.mp (by omega)
    have hW'_ne : W'.Nonempty := Finset.card_pos.mp (by omega)
    have hμ1 : (G.edgeDensity V' W' : ℝ) ≤ 1 := by
      exact_mod_cast G.edgeDensity_le_one V' W'
    have hγA' : (Gaug.edgeDensity V' W' : ℝ) ≤ (Gaug.edgeDensity U V' : ℝ) := by
      rw [hV'W'_eq]
      exact augCrossGraph_edgeDensity_ge_of_partition G hdisj_UV' Finset.subset_union_left hμ1
        hμ_η hU_ne hV'_ne
    have hγB' : (Gaug.edgeDensity V' W' : ℝ) ≤ (Gaug.edgeDensity U W' : ℝ) := by
      rw [hV'W'_eq]
      exact augCrossGraph_edgeDensity_ge_of_partition G hdisj_UW' Finset.subset_union_right hμ1
        hμ_lam hU_ne hW'_ne
    have hUV'_le : (G.edgeDensity U V' : ℝ) ≤ (Gaug.edgeDensity U V' : ℝ) := by
      exact_mod_cast augCrossGraph_edgeDensity_le G S₂ (V' ∪ W') U V'
    have hUW'_le : (G.edgeDensity U W' : ℝ) ≤ (Gaug.edgeDensity U W' : ℝ) := by
      exact_mod_cast augCrossGraph_edgeDensity_le G S₂ (V' ∪ W') U W'
    have hα1_nonneg : 0 ≤ (G.edgeDensity U V' : ℝ) := by
      exact_mod_cast G.edgeDensity_nonneg U V'
    have hβ1_nonneg : 0 ≤ (G.edgeDensity U W' : ℝ) := by
      exact_mod_cast G.edgeDensity_nonneg U W'
    have hα1_sub_pos : 0 < (G.edgeDensity U V' : ℝ) - (k₂ : ℝ) / V'.card := by
      by_contra! hle
      have : (G.edgeDensity U W' : ℝ) * ((G.edgeDensity U V' : ℝ) - (k₂ : ℝ) / V'.card) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hβ1_nonneg hle
      linarith [hdel1.1]
    have hβ1_sub_pos : 0 < (G.edgeDensity U W' : ℝ) - (k₂ : ℝ) / W'.card := by
      by_contra! hle
      have : (G.edgeDensity U V' : ℝ) * ((G.edgeDensity U W' : ℝ) - (k₂ : ℝ) / W'.card) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hα1_nonneg hle
      linarith [hdel1.2]
    have hGaug1 :
        (Gaug.edgeDensity U W' : ℝ) * ((Gaug.edgeDensity U V' : ℝ) - (k₂ : ℝ) / V'.card) +
          (Gaug.edgeDensity V' W' : ℝ) > 1 := by
      have hmul :
          (G.edgeDensity U W' : ℝ) * ((G.edgeDensity U V' : ℝ) - (k₂ : ℝ) / V'.card) ≤
            (Gaug.edgeDensity U W' : ℝ) * ((Gaug.edgeDensity U V' : ℝ) - (k₂ : ℝ) / V'.card) :=
        mul_le_mul hUW'_le (sub_le_sub_right hUV'_le _) hα1_sub_pos.le
          (hβ1_nonneg.trans hUW'_le)
      linarith [hdel1.1, hV'W'_eq]
    have hGaug2 :
        (Gaug.edgeDensity U V' : ℝ) * ((Gaug.edgeDensity U W' : ℝ) - (k₂ : ℝ) / W'.card) +
          (Gaug.edgeDensity V' W' : ℝ) > 1 := by
      have hmul :
          (G.edgeDensity U V' : ℝ) * ((G.edgeDensity U W' : ℝ) - (k₂ : ℝ) / W'.card) ≤
            (Gaug.edgeDensity U V' : ℝ) * ((Gaug.edgeDensity U W' : ℝ) - (k₂ : ℝ) / W'.card) :=
        mul_le_mul hUV'_le (sub_le_sub_right hUW'_le _) hβ1_sub_pos.le
          (hα1_nonneg.trans hUV'_le)
      linarith [hdel1.2, hV'W'_eq]
    have hdel2 := edgeDensity_delete_one_part_disjoint hk₂_pos (le_min hV'_ge hW'_ge)
      Gaug (min_le_left _ _) (min_le_right _ _) hV'_le_U hW'_le_U hγA' hγB' hS2_sub hS2_le_k2
      hGaug1 hGaug2
    have hk_eq : k₂ - S₂.card = k - 1 - V₀.card := by omega
    simpa only [hUsdiff, hU'V'_eq, hU'W'_eq, hV'W'_eq, hk_eq] using hdel2

private lemma isKNCyclic_symm_ab {k n : ℕ} {α β γ : ℝ} (h : IsKNCyclic k n α β γ) :
    IsKNCyclic k n β α γ := by
  rw [isKNCyclic_iff] at h ⊢
  rcases h with ⟨hα, hβ, hγ, hk, hkn, h1, h2, h3, h4, h5, h6⟩
  exact ⟨hβ, hα, hγ, hk, hkn, h2, h1, h5, h6, h3, h4⟩

private lemma isKNCyclic_symm_bc {k n : ℕ} {α β γ : ℝ} (h : IsKNCyclic k n α β γ) :
    IsKNCyclic k n α γ β := by
  rw [isKNCyclic_iff] at h ⊢
  rcases h with ⟨hα, hβ, hγ, hk, hkn, h1, h2, h3, h4, h5, h6⟩
  exact ⟨hα, hγ, hβ, hk, hkn, h3, h4, h1, h2, h6, h5⟩

/-- Permutation form of `edgeDensity_delete_balanced`: given balanced tripartite `(A, B, C)` and
any permutation `(U, V, W)` of `{A, B, C}` orienting the minimum post-deletion density to
`(V \ V₀, W \ V₀)`, the two shifted cyclic density bounds hold. -/
theorem edgeDensity_delete_balanced_of_perm {Vtx : Type*} [Fintype Vtx] [DecidableEq Vtx]
    {n k : ℕ} {G : SimpleGraph Vtx} [DecidableRel G.Adj] {A B C U V W : Finset Vtx}
    (hG : G.IsTripartiteWith A B C)
    (hA : A.card = n) (hB : B.card = n) (hC : C.card = n)
    (hcyc : IsKNCyclic k n (G.edgeDensity A B : ℝ) (G.edgeDensity A C : ℝ)
      (G.edgeDensity B C : ℝ))
    (hperm : ({U, V, W} : Finset (Finset Vtx)) = {A, B, C})
    {V₀ : Finset Vtx} (hV₀ : V₀.card ≤ k - 1)
    (hμ_η : (G.edgeDensity (V \ V₀) (W \ V₀) : ℝ) ≤ (G.edgeDensity (U \ V₀) (V \ V₀) : ℝ))
    (hμ_lam : (G.edgeDensity (V \ V₀) (W \ V₀) : ℝ) ≤ (G.edgeDensity (U \ V₀) (W \ V₀) : ℝ)) :
    (G.edgeDensity (U \ V₀) (W \ V₀) : ℝ) *
        ((G.edgeDensity (U \ V₀) (V \ V₀) : ℝ) -
          ((k - 1 - V₀.card : ℕ) : ℝ) / (V \ V₀).card) +
        (G.edgeDensity (V \ V₀) (W \ V₀) : ℝ) > 1 ∧
      (G.edgeDensity (U \ V₀) (V \ V₀) : ℝ) *
        ((G.edgeDensity (U \ V₀) (W \ V₀) : ℝ) -
          ((k - 1 - V₀.card : ℕ) : ℝ) / (W \ V₀).card) +
        (G.edgeDensity (V \ V₀) (W \ V₀) : ℝ) > 1 := by
  have hk_lt : 1 ≤ k ∧ k < n := by
    rw [isKNCyclic_iff] at hcyc
    exact ⟨hcyc.2.2.2.1, hcyc.2.2.2.2.1⟩
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  rcases hAne with ⟨a, ha⟩
  rcases hBne with ⟨b, hb⟩
  have hABne : A ≠ B := fun h ↦ Finset.disjoint_left.mp hG.1 ha (h ▸ ha)
  have hACne : A ≠ C := fun h ↦ Finset.disjoint_left.mp hG.2.1 ha (h ▸ ha)
  have hBCne : B ≠ C := fun h ↦ Finset.disjoint_left.mp hG.2.2.1 hb (h ▸ hb)
  have hcard3 : ({U, V, W} : Finset (Finset Vtx)).card = 3 := by
    rw [hperm, Finset.card_insert_of_notMem, Finset.card_pair hBCne]
    simp [hABne, hACne]
  have hUV : U ≠ V := by
    rintro rfl
    have hle : ({U, U, W} : Finset (Finset Vtx)).card ≤ 2 := by
      simpa only [Finset.insert_idem] using Finset.card_le_two
    omega
  have hUW : U ≠ W := by
    rintro rfl
    have : ({U, V, U} : Finset (Finset Vtx)) = {U, V} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hle : ({U, V, U} : Finset (Finset Vtx)).card ≤ 2 := by
      rw [this]
      exact Finset.card_le_two
    omega
  have hVW : V ≠ W := by
    rintro rfl
    have hset : ({U, V, V} : Finset (Finset Vtx)) = {U, V} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hle : ({U, V, V} : Finset (Finset Vtx)).card ≤ 2 := by
      rw [hset]
      exact Finset.card_le_two
    omega
  have hUmem : U ∈ ({A, B, C} : Finset (Finset Vtx)) := by rw [← hperm]; simp
  have hVmem : V ∈ ({A, B, C} : Finset (Finset Vtx)) := by rw [← hperm]; simp
  have hWmem : W ∈ ({A, B, C} : Finset (Finset Vtx)) := by rw [← hperm]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hUmem hVmem hWmem
  rcases hUmem with hU_eq | hU_eq | hU_eq <;>
    rcases hVmem with hV_eq | hV_eq | hV_eq <;>
    rcases hWmem with hW_eq | hW_eq | hW_eq
  all_goals try first
    | exact absurd (hU_eq.trans hV_eq.symm) hUV
    | exact absurd (hU_eq.trans hW_eq.symm) hUW
    | exact absurd (hV_eq.trans hW_eq.symm) hVW
  · rw [hU_eq, hV_eq, hW_eq] at hμ_η hμ_lam ⊢
    exact edgeDensity_delete_balanced hG hA hB hC hcyc hV₀ hμ_η hμ_lam
  · rw [hU_eq, hV_eq, hW_eq] at hμ_η hμ_lam ⊢
    refine edgeDensity_delete_balanced hG.symm_yz hA hC hB ?_ hV₀ hμ_η hμ_lam
    simpa only [G.edgeDensity_comm C B] using isKNCyclic_symm_ab hcyc
  · rw [hU_eq, hV_eq, hW_eq] at hμ_η hμ_lam ⊢
    refine edgeDensity_delete_balanced hG.symm_xy hB hA hC ?_ hV₀ hμ_η hμ_lam
    simpa only [G.edgeDensity_comm B A] using isKNCyclic_symm_bc hcyc
  · rw [hU_eq, hV_eq, hW_eq] at hμ_η hμ_lam ⊢
    refine edgeDensity_delete_balanced hG.rotate_left hB hC hA ?_ hV₀ hμ_η hμ_lam
    simpa only [G.edgeDensity_comm B A, G.edgeDensity_comm C A] using
      isKNCyclic_symm_ab (isKNCyclic_symm_bc hcyc)
  · rw [hU_eq, hV_eq, hW_eq] at hμ_η hμ_lam ⊢
    refine edgeDensity_delete_balanced hG.rotate_right hC hA hB ?_ hV₀ hμ_η hμ_lam
    simpa only [G.edgeDensity_comm C A, G.edgeDensity_comm C B] using
      isKNCyclic_symm_bc (isKNCyclic_symm_ab hcyc)
  · rw [hU_eq, hV_eq, hW_eq] at hμ_η hμ_lam ⊢
    refine edgeDensity_delete_balanced hG.symm_xy.rotate_right hC hB hA ?_ hV₀ hμ_η hμ_lam
    simpa only [G.edgeDensity_comm C B, G.edgeDensity_comm C A, G.edgeDensity_comm B A] using
      isKNCyclic_symm_bc (isKNCyclic_symm_ab (isKNCyclic_symm_bc hcyc))

end DeletionLemma3

end Papers.arxiv_2503_05218
