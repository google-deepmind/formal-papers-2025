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
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Background Results for Disjoint Triangles (Erdős 1962)

This module formalizes Erdős's 1962 extremal theorem (`Theorem 1.1`,
`arxiv.tex:61-66`) cited in Section 1 of Mingyang Guo and Klas Markström, *Density conditions for
$k$ vertex-disjoint triangles in tripartite graphs* (`arXiv:2503.05218v1`, DOI `10.1002/jgt.70079`),
strictly under standard Lean axioms (see `BJT10.lean` for Baber--Johnson--Talbot 2010):

- `erdos_1962_extremal_disjoint_triangles`: for `1 ≤ k` and `400 * k^2 ≤ n`, the unique
  extremal `(k + 1) K_3`-free graph on `Fin n` up to isomorphism is `K_k ∨ T(n - k, 2)`.
- `erdos_1962_extremalNumber_eq`: exact extremal number `ex(n, (k + 1) K_3)`.
- `literal_density_graph_refutation` and `literal_density_graph_false`: disproof of the
  literal `K_t ∨ T(n - k, 2)` formulation when `t ≠ k`.
-/

public section

namespace Papers.arxiv_2503_05218

open Finset

section Erdos1962

private def fExt (m k : ℕ) : ℕ := k.choose 2 + (m - k) ^ 2 / 4 + k * (m - k)

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd

private lemma sq_le_four_mul_div_four_add_one (d : ℕ) : d ^ 2 ≤ 4 * (d ^ 2 / 4) + 1 := by
  set q := d / 2
  rcases (show d = 2 * q ∨ d = 2 * q + 1 by omega) with hd | hd
  · have : d ^ 2 = 4 * q ^ 2 := by rw [hd]; ring
    omega
  · have : d ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hd]; ring
    omega

private lemma sym2_card_eq_two_mul_sum_ind {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card = ∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0 := by
  classical
  rw [← G.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
  congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]

private lemma card_edgeFinset_join_top_turan (m k : ℕ) :
    ((⊤ : SimpleGraph (Fin k)).join (SimpleGraph.turanGraph (m - k) 2)).edgeFinset.card =
      fExt m k := by
  rw [SimpleGraph.card_edgeFinset_join, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin, Fintype.card_fin]
  have ht : (SimpleGraph.turanGraph (m - k) 2).edgeFinset.card = (m - k) ^ 2 / 4 := by
    simpa [SimpleGraph.turanNumber] using (SimpleGraph.turanNumber_two (n := m - k))
  rw [ht, fExt]

private lemma fExt_step {m k : ℕ} (hk : k < m) : fExt m k = fExt (m - 1) k + (m + k) / 2 := by
  dsimp only [fExt]; set d := m - k; set d' := d - 1; set q := d / 2
  rw [show m - 1 - k = d' by omega]
  have hdiv : d ^ 2 / 4 = d' ^ 2 / 4 + q := by
    rcases (show d = 2 * q ∨ d = 2 * q + 1 by omega) with hd | hd
    · set p := q - 1
      have h1 : d ^ 2 = 4 * (p + 1) ^ 2 := by rw [show d = 2 * (p + 1) by omega]; ring
      have h2 : d' ^ 2 = 4 * (p * (p + 1)) + 1 := by rw [show d' = 2 * p + 1 by omega]; ring
      have h3 : (p + 1) ^ 2 = p * (p + 1) + q := by rw [show q = p + 1 by omega]; ring
      omega
    · have h1 : d ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hd]; ring
      have h2 : d' ^ 2 = 4 * q ^ 2 := by rw [show d' = 2 * q by omega]; ring
      omega
  have hmul : k * d = k * d' + k := by rw [show d = d' + 1 by omega]; ring
  omega

private lemma sq_sub_one_le_four_mul_fExt {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    m ^ 2 ≤ 4 * fExt m k + 1 := by
  have hch := two_mul_choose_two k; set d := m - k
  have h4div := sq_le_four_mul_div_four_add_one d
  have hbound : 4 * fExt m k + 1 = 2 * (k * (k - 1)) + (4 * (d ^ 2 / 4) + 1) + 4 * (k * d) := by
    dsimp only [fExt]; rw [← hch]; ring
  rcases eq_or_lt_of_le hkm with rfl | hlt
  · have hd0 : d = 0 := by simp [d]
    have hm2 : k ^ 2 ≤ 2 * (k * (k - 1)) + 1 := by zify [hk]; nlinarith
    omega
  · have hm_eq : m = k + d := by omega
    have hm2 : m ^ 2 ≤ 2 * (k * (k - 1)) + d ^ 2 + 4 * (k * d) := by
      zify [hk]; rw [hm_eq]; push_cast; nlinarith
    omega

private lemma fExt_lt_bound {m k a : ℕ} (hk : 1 ≤ k) (hak : a < k) (hm2k : 2 * k ≤ m) :
    fExt m a + (m / 2 - k) ≤ fExt m k := by
  have hcha := two_mul_choose_two a; have hchk := two_mul_choose_two k
  have hmodk := sq_le_four_mul_div_four_add_one (m - k)
  have hdiva : 4 * ((m - a) ^ 2 / 4) ≤ (m - a) ^ 2 := Nat.mul_div_le _ 4
  have hlhs : 4 * fExt m a + 4 * (m / 2 - k) ≤
      2 * (a * (a - 1)) + (m - a) ^ 2 + 4 * (a * (m - a)) + (2 * m - 4 * k) := by
    dsimp only [fExt]; omega
  have hrhs : 2 * (k * (k - 1)) + (m - k) ^ 2 + 4 * (k * (m - k)) ≤ 4 * fExt m k + 1 := by
    dsimp only [fExt]; omega
  have hz : ((2 * (a * (a - 1)) + (m - a) ^ 2 + 4 * (a * (m - a)) + (2 * m - 4 * k) : ℕ) : ℤ) +
      1 ≤ ((2 * (k * (k - 1)) + (m - k) ^ 2 + 4 * (k * (m - k)) : ℕ) : ℤ) := by
    zify [hk, (by omega : a ≤ m), (by omega : k ≤ m), (by omega : 4 * k ≤ 2 * m)]
    have ha0 : (a : ℤ) * ((a - 1 : ℕ) : ℤ) = (a : ℤ) * ((a : ℤ) - 1) := by
      rcases Nat.eq_zero_or_pos a with rfl | ha1 <;> [simp; zify [ha1]]
    rw [ha0]
    nlinarith [(by omega : (0 : ℤ) ≤ k - a - 1), (by omega : (0 : ℤ) ≤ 2 * m - k - a - 1)]
  omega

private lemma join_top_turan_free (n k : ℕ) :
    (SimpleGraph.cliqueUnion (fun _ : Fin (k + 1) ↦ 3)).Free
      ((⊤ : SimpleGraph (Fin k)).join (SimpleGraph.turanGraph (n - k) 2)) := by
  classical
  set J := (⊤ : SimpleGraph (Fin k)).join (SimpleGraph.turanGraph (n - k) 2)
  rw [SimpleGraph.Free, ← hasDisjointTriangles_iff_isContained, hasDisjointTriangles_iff_fin]
  rintro ⟨T, hcl, hdisj⟩
  have hhit : ∀ i : Fin (k + 1), ∃ a : Fin k, Sum.inl a ∈ T i := fun i ↦ by
    by_contra hno; push Not at hno
    let S : Finset (Fin (n - k)) := (T i).preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
    have hS_img : S.image Sum.inr = T i := by
      ext v; simp only [Finset.mem_image, S]
      refine ⟨fun ⟨b, hb, h⟩ ↦ h ▸ Finset.mem_preimage.mp hb, fun hv ↦ ?_⟩
      rcases v with a | b; exacts [(hno a hv).elim, ⟨b, Finset.mem_preimage.mpr hv, rfl⟩]
    have hS_card : S.card = 3 := by
      have := Finset.card_image_of_injective S (Sum.inr_injective (α := Fin k))
      rw [hS_img, (hcl i).card_eq] at this; exact this.symm
    refine SimpleGraph.turanGraph_cliqueFree (n := n - k) (by omega : 0 < 2) S
      ⟨fun x hx y hy hne ↦ ?_, hS_card⟩
    simpa [J] using (hcl i).1 (hS_img ▸ Finset.mem_image_of_mem _ hx)
      (hS_img ▸ Finset.mem_image_of_mem _ hy) (fun h ↦ hne (Sum.inr.inj h))
  choose f hf using hhit
  have hle := Fintype.card_le_of_injective f fun i j hij ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) (hf i) (hij ▸ hf j)
  simp only [Fintype.card_fin] at hle; omega

private lemma card_edgeFinset_induce_erase {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    (G.induce (S.erase v : Set V)).edgeFinset.card +
      (G.induce (S : Set V)).degree ⟨v, hv⟩ = (G.induce (S : Set V)).edgeFinset.card := by
  set G' := G.induce (S : Set V); set u : S := ⟨v, hv⟩
  let hiso : G.induce (S.erase v : Set V) ≃g G'.induce ({u} : Set S)ᶜ :=
    { toEquiv :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, (Finset.mem_erase.mp hx).2⟩,
            fun h ↦ (Finset.mem_erase.mp hx).1 (congrArg Subtype.val h)⟩
          invFun := fun ⟨⟨x, hx⟩, hne⟩ ↦
            ⟨x, Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h), hx⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have h12 : (G.induce (S.erase v : Set V)).edgeFinset.card =
      (G'.deleteIncidenceSet u).edgeFinset.card := by
    rw [hiso.card_edgeFinset_eq]; convert SimpleGraph.card_edgeFinset_induce_compl_singleton G' u
  have h3 := SimpleGraph.card_edgeFinset_deleteIncidenceSet G' u
  have hdeg : G'.degree u ≤ G'.edgeFinset.card :=
    (G'.card_incidenceFinset_eq_degree u).symm ▸ Finset.card_le_card (G'.incidenceFinset_subset u)
  have hG'_eq : G'.edgeFinset.card = (G.induce (S : Set V)).edgeFinset.card := rfl
  have hdeg_eq : G'.degree u = (G.induce (S : Set V)).degree ⟨v, hv⟩ := rfl
  rw [h12, h3, hG'_eq, hdeg_eq]; omega

private lemma exists_min_pruned_subset {n k : ℕ} (hk : 1 ≤ k) (hn : 400 * k ^ 2 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hcard : fExt n k ≤ G.edgeFinset.card) :
    ∃ S : Finset (Fin n), 40 * k - 1 ≤ S.card ∧
      n - S.card + fExt S.card k ≤ (G.induce (S : Set (Fin n))).edgeFinset.card ∧
      ∀ u : S, (S.card + k) / 2 ≤ (G.induce (S : Set (Fin n))).degree u := by
  classical
  let P : Finset (Fin n) → Prop := fun S ↦
    k ≤ S.card ∧ n - S.card + fExt S.card k ≤ (G.induce (S : Set (Fin n))).edgeFinset.card
  have huniv : Finset.univ ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simp only [Finset.card_univ, Fintype.card_fin]; nlinarith, by
      simp only [Finset.card_univ, Fintype.card_fin, tsub_self, zero_add]
      have hiso : G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n)) ≃g G :=
        { toEquiv := ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
          map_rel_iff' := fun {_ _} ↦ Iff.rfl }
      simpa [hiso.card_edgeFinset_eq] using hcard⟩
  obtain ⟨S, hSC, hSmin⟩ := Finset.exists_min_image (Finset.univ.filter P) Finset.card ⟨_, huniv⟩
  have hSP := (Finset.mem_filter.mp hSC).2
  have hS_le_n : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hm_ge : 40 * k - 1 ≤ S.card := by
    set m := S.card
    have hE_le : (G.induce (S : Set (Fin n))).edgeFinset.card ≤ m * (m - 1) / 2 := by
      simpa [Finset.coe_sort_coe, Fintype.card_coe, Nat.choose_two_right] using
        (G.induce (S : Set (Fin n))).card_edgeFinset_le_card_choose_two
    have hE4 : 4 * (G.induce (S : Set (Fin n))).edgeFinset.card ≤ 2 * (m * (m - 1)) := by
      have := Nat.mul_div_le (m * (m - 1)) 2; omega
    have hf4 := sq_sub_one_le_four_mul_fExt hk hSP.1
    have h4n : 4 * n ≤ (m + 1) ^ 2 := by
      zify [hS_le_n] at hE4 hf4 ⊢
      have hinv : (n - m : ℤ) + (fExt m k : ℤ) ≤
          ((G.induce (S : Set (Fin n))).edgeFinset.card : ℤ) := by exact_mod_cast hSP.2
      have hm_pos : (1 : ℤ) ≤ m := by omega
      have hsub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      rw [hsub] at hE4; nlinarith
    have h40 : (40 * k) ^ 2 ≤ (m + 1) ^ 2 := by nlinarith
    have : 40 * k ≤ m + 1 := by nlinarith
    omega
  refine ⟨S, hm_ge, hSP.2, fun u ↦ ?_⟩
  by_contra hlt; push Not at hlt; set S' := S.erase u.1
  have hS'_card : S'.card = S.card - 1 := by
    have := Finset.card_erase_add_one u.2; change S'.card + 1 = S.card at this; omega
  have hstep := fExt_step (by omega : k < S.card)
  have hdrop := card_edgeFinset_induce_erase G u.2
  have hS'_P : P S' := ⟨by omega, by
    have hdeg_u : (G.induce (S : Set (Fin n))).degree ⟨u.1, u.2⟩ < (S.card + k) / 2 := hlt
    change (G.induce (S' : Set (Fin n))).edgeFinset.card +
      (G.induce (S : Set (Fin n))).degree ⟨u.1, u.2⟩ =
      (G.induce (S : Set (Fin n))).edgeFinset.card at hdrop
    have hinv := hSP.2; rw [hS'_card]; omega⟩
  have hle := hSmin S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'_P⟩); omega

private lemma exists_max_triangle_matching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ}
    (hfree : (SimpleGraph.cliqueUnion (fun _ : Fin (k + 1) ↦ 3)).Free G) :
    ∃ (𝓣 : Finset (Finset V)),
      𝓣.card ≤ k ∧ (∀ T ∈ 𝓣, G.IsNClique 3 T) ∧ (𝓣 : Set (Finset V)).Pairwise Disjoint ∧
      (G.induce ((Finset.univ \ 𝓣.biUnion id : Finset V) : Set V)).CliqueFree 3 := by
  classical
  let P : Finset (Finset V) → Prop := fun 𝓣 ↦
    (∀ T ∈ 𝓣, G.IsNClique 3 T) ∧ (𝓣 : Set (Finset V)).Pairwise Disjoint
  obtain ⟨𝓣, h𝓣C, h𝓣max⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h ↦ absurd h (by simp), by simp⟩⟩
  have h𝓣P := (Finset.mem_filter.mp h𝓣C).2
  have hle_k : 𝓣.card ≤ k := by
    by_contra hgt; push Not at hgt
    have hk1 : HasDisjointTriangles G (k + 1) :=
      ((hasDisjointTriangles_def G 𝓣.card).mpr ⟨𝓣, rfl, h𝓣P.1, h𝓣P.2⟩).mono hgt
    rw [hasDisjointTriangles_iff_isContained] at hk1; exact hfree hk1
  refine ⟨𝓣, hle_k, h𝓣P.1, h𝓣P.2, fun T hT ↦ ?_⟩
  let T' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hT'_cl : G.IsNClique 3 T' := ⟨fun x hx y hy hne ↦ by
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩; rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact hT.1 ha hb (fun h ↦ hne (congrArg Subtype.val h)), by rw [Finset.card_map, hT.card_eq]⟩
  have hT'_disj : ∀ S ∈ 𝓣, Disjoint T' S := fun S hS ↦ Finset.disjoint_left.mpr fun v hvT hvS ↦ by
    rcases Finset.mem_map.mp hvT with ⟨a, _, rfl⟩
    exact (Finset.mem_sdiff.mp a.2).2 (Finset.mem_biUnion.mpr ⟨S, hS, hvS⟩)
  have hT'_not : T' ∉ 𝓣 := fun hm ↦ by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hT'_cl.card_eq]; omega)
    exact Finset.disjoint_left.mp (hT'_disj T' hm) hv hv
  have h𝓣'P : P (insert T' 𝓣) := ⟨fun S hS ↦ (Finset.mem_insert.mp hS).elim (· ▸ hT'_cl)
    (h𝓣P.1 S), Finset.coe_insert T' 𝓣 ▸ Set.pairwise_insert.mpr ⟨h𝓣P.2, fun S hS _ ↦
      ⟨hT'_disj S hS, (hT'_disj S hS).symm⟩⟩⟩
  have hle := h𝓣max (insert T' 𝓣) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h𝓣'P⟩)
  rw [Finset.card_insert_of_notMem hT'_not] at hle; omega

private lemma card_sdiff_crossNeighbors {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) :
    (W \ G.crossNeighbors W v).card = W.card - G.crossDegree W v := by
  rw [G.crossNeighbors_def, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
    G.crossDegree_def, G.crossNeighbors_def]

private lemma fin_cons_injective {α : Type*} {t : ℕ} {x₀ : α} {x' : Fin t → α}
    (h₀ : ∀ j, x₀ ≠ x' j) (h' : Function.Injective x') : Function.Injective (Fin.cons x₀ x') := by
  intro i j hij
  cases i using Fin.cases with
  | zero => cases j using Fin.cases with
    | zero => rfl
    | succ j' => rw [Fin.cons_zero, Fin.cons_succ] at hij; exact absurd hij (h₀ j')
  | succ i' => cases j using Fin.cases with
    | zero => rw [Fin.cons_succ, Fin.cons_zero] at hij; exact absurd hij.symm (h₀ i')
    | succ j' => exact congrArg Fin.succ (h' (by simpa [Fin.cons_succ] using hij))

private lemma greedy_disjoint_triangles_from_A {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {X Y : Finset V}
    (hYmiss : ∀ x ∈ X, Y.card - G.crossDegree Y x ≤ 2 * k + 1)
    {t : ℕ} {a : Fin t → V} (ha_inj : Function.Injective a) (ha_notX : ∀ i, a i ∉ X)
    (ha_notY : ∀ i, a i ∉ Y) (ha_degX : ∀ i, 6 * k ≤ G.crossDegree X (a i))
    (ha_degY : ∀ i, 6 * k ≤ G.crossDegree Y (a i)) {UsedX0 UsedY0 : Finset V}
    (hUsedX0 : UsedX0.card + t ≤ 6 * k) (hUsedY0 : UsedY0.card + t ≤ 4 * k - 1) :
    ∃ (x y : Fin t → V), (∀ i, x i ∈ X ∧ x i ∉ UsedX0 ∧ G.Adj (a i) (x i)) ∧
      (∀ i, y i ∈ Y ∧ y i ∉ UsedY0 ∧ G.Adj (a i) (y i)) ∧ (∀ i, G.Adj (x i) (y i)) ∧
      Function.Injective x ∧ Function.Injective y := by
  classical
  induction t generalizing UsedX0 UsedY0 with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ t ih =>
    have hXrem : (G.crossNeighbors X (a 0) \ UsedX0).Nonempty := by
      rw [← Finset.card_pos]
      have hi := Finset.card_sdiff_add_card_inter (G.crossNeighbors X (a 0)) UsedX0
      have hinter : (G.crossNeighbors X (a 0) ∩ UsedX0).card ≤ UsedX0.card :=
        Finset.card_le_card Finset.inter_subset_right
      have h0 : 6 * k ≤ (G.crossNeighbors X (a 0)).card := G.crossDegree_def X (a 0) ▸ ha_degX 0
      omega
    obtain ⟨x0, hx0⟩ := hXrem
    rw [Finset.mem_sdiff, SimpleGraph.mem_crossNeighbors_iff] at hx0
    rcases hx0 with ⟨⟨hx0X, hax0⟩, hx0U⟩
    let candY : Finset V := G.crossNeighbors Y (a 0) \ UsedY0
    have hcandY_card : 2 * k + 2 ≤ candY.card := by
      have hi := Finset.card_sdiff_add_card_inter (G.crossNeighbors Y (a 0)) UsedY0
      have hinter : (G.crossNeighbors Y (a 0) ∩ UsedY0).card ≤ UsedY0.card :=
        Finset.card_le_card Finset.inter_subset_right
      have h0 : 6 * k ≤ (G.crossNeighbors Y (a 0)).card := G.crossDegree_def Y (a 0) ▸ ha_degY 0
      change candY.card + _ = _ at hi; omega
    have hy0_ex : (candY ∩ G.crossNeighbors Y x0).Nonempty := by
      rw [← Finset.card_pos]
      have hc1 : (candY \ G.crossNeighbors Y x0).card ≤ (Y \ G.crossNeighbors Y x0).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff (fun z hz ↦
          ((G.mem_crossNeighbors_iff Y (a 0) z).mp (Finset.mem_sdiff.mp hz).1).1) subset_rfl)
      have hc2 := card_sdiff_crossNeighbors G Y x0; have hmiss := hYmiss x0 hx0X
      have hi := Finset.card_sdiff_add_card_inter candY (G.crossNeighbors Y x0); omega
    obtain ⟨y0, hy0⟩ := hy0_ex
    rw [Finset.mem_inter, Finset.mem_sdiff, SimpleGraph.mem_crossNeighbors_iff,
      SimpleGraph.mem_crossNeighbors_iff] at hy0
    rcases hy0 with ⟨⟨⟨hy0Y, hay0⟩, hy0U⟩, ⟨_, hx0y0⟩⟩
    obtain ⟨x', y', hx', hy', hxy', hx'inj, hy'inj⟩ :=
      ih (fun i j hij ↦ Fin.succ_injective _ (ha_inj hij)) (fun i ↦ ha_notX i.succ)
        (fun i ↦ ha_notY i.succ) (fun i ↦ ha_degX i.succ) (fun i ↦ ha_degY i.succ)
        (UsedX0 := insert x0 UsedX0) (UsedY0 := insert y0 UsedY0)
        (by have := Finset.card_insert_le x0 UsedX0; omega)
        (by have := Finset.card_insert_le y0 UsedY0; omega)
    refine ⟨Fin.cons x0 x', Fin.cons y0 y',
      Fin.cases ⟨hx0X, hx0U, hax0⟩ (fun j ↦
        ⟨(hx' j).1, fun hm ↦ (hx' j).2.1 (Finset.mem_insert_of_mem hm), (hx' j).2.2⟩),
      Fin.cases ⟨hy0Y, hy0U, hay0⟩ (fun j ↦
        ⟨(hy' j).1, fun hm ↦ (hy' j).2.1 (Finset.mem_insert_of_mem hm), (hy' j).2.2⟩),
      Fin.cases hx0y0 hxy',
      fin_cons_injective (fun j h ↦ (hx' j).2.1 (h ▸ Finset.mem_insert_self x0 UsedX0)) hx'inj,
      fin_cons_injective (fun j h ↦ (hy' j).2.1 (h ▸ Finset.mem_insert_self y0 UsedY0)) hy'inj⟩

private lemma greedy_triples_pairwise_disjoint {V : Type*} [DecidableEq V]
    {t : ℕ} {X Y : Finset V} (hXY : Disjoint X Y) {a x y : Fin t → V}
    (ha_inj : Function.Injective a) (hx_inj : Function.Injective x)
    (hy_inj : Function.Injective y) (haX : ∀ i, a i ∉ X) (haY : ∀ i, a i ∉ Y)
    (hxX : ∀ i, x i ∈ X) (hyY : ∀ i, y i ∈ Y) :
    Pairwise (fun i j ↦ Disjoint ({a i, x i, y i} : Finset V) ({a j, x j, y j} : Finset V)) := by
  intro i j hij; rw [Finset.disjoint_left]; intro z hz1 hz2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
  rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with heq | heq | heq
  exacts [hij (ha_inj heq), haX i (heq ▸ hxX j), haY i (heq ▸ hyY j),
    haX j (heq.symm ▸ hxX i), hij (hx_inj heq), Finset.disjoint_left.mp hXY (hxX i) (heq ▸ hyY j),
    haY j (heq.symm ▸ hyY i), Finset.disjoint_left.mp hXY (hxX j) (heq.symm ▸ hyY i),
    hij (hy_inj heq)]

private lemma contra_triangle_plus_A {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hfree : (SimpleGraph.cliqueUnion (fun _ : Fin (k + 1) ↦ 3)).Free G) {X Y A : Finset V}
    (hXY : Disjoint X Y) (hAX : Disjoint A X) (hAY : Disjoint A Y)
    (hYmiss : ∀ x ∈ X, Y.card - G.crossDegree Y x ≤ 2 * k + 1) (hA_card : A.card = k)
    (hA_degX : ∀ a ∈ A, 6 * k ≤ G.crossDegree X a) (hA_degY : ∀ a ∈ A, 6 * k ≤ G.crossDegree Y a)
    {p q r : V} (hpq : G.Adj p q) (hpr : G.Adj p r) (hqr : G.Adj q r) (hpA : p ∉ A)
    (hqA : q ∉ A) (hrA : r ∉ A) (hUX : ({p, q, r} ∩ X : Finset V).card ≤ 1)
    (hUY : ({p, q, r} ∩ Y : Finset V).card ≤ 1) : False := by
  classical
  let eqv : Fin k ≃ A := (Fintype.equivFinOfCardEq (by simp [hA_card])).symm
  let a : Fin k → V := fun i ↦ (eqv i).1
  have ha_inj : Function.Injective a := fun i j hij ↦ eqv.injective (Subtype.ext hij)
  have haA : ∀ i, a i ∈ A := fun i ↦ (eqv i).2
  obtain ⟨x, y, hx, hy, hxy, hxinj, hyinj⟩ := greedy_disjoint_triangles_from_A G hYmiss ha_inj
    (fun i ↦ Finset.disjoint_left.mp hAX (haA i)) (fun i ↦ Finset.disjoint_left.mp hAY (haA i))
    (fun i ↦ hA_degX (a i) (haA i)) (fun i ↦ hA_degY (a i) (haA i))
    (UsedX0 := {p, q, r} ∩ X) (UsedY0 := {p, q, r} ∩ Y) (by omega) (by omega)
  apply hfree; rw [← hasDisjointTriangles_iff_isContained, hasDisjointTriangles_iff_fin]
  have hpair := greedy_triples_pairwise_disjoint hXY ha_inj hxinj hyinj
    (fun i ↦ Finset.disjoint_left.mp hAX (haA i)) (fun i ↦ Finset.disjoint_left.mp hAY (haA i))
    (fun i ↦ (hx i).1) (fun i ↦ (hy i).1)
  have h0j : ∀ j' : Fin k, Disjoint ({p, q, r} : Finset V) ({a j', x j', y j'} : Finset V) := by
    intro j'; rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
    rcases hz2 with rfl | rfl | rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with rfl | rfl | rfl; exacts [hpA (haA j'), hqA (haA j'), hrA (haA j')]
    · exact (hx j').2.1 (Finset.mem_inter.mpr ⟨hz1, (hx j').1⟩)
    · exact (hy j').2.1 (Finset.mem_inter.mpr ⟨hz1, (hy j').1⟩)
  refine ⟨Fin.cons ({p, q, r} : Finset V) (fun i ↦ {a i, x i, y i}), Fin.cases
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨hpq, hpr, hqr⟩)
    (fun j ↦ SimpleGraph.is3Clique_triple_iff.mpr ⟨(hx j).2.2, (hy j).2.2, hxy j⟩),
    fun i j hij ↦ ?_⟩
  cases i using Fin.cases with
  | zero => cases j using Fin.cases with | zero => exact absurd rfl hij | succ j' => exact h0j j'
  | succ i' => cases j using Fin.cases with
    | zero => exact (h0j i').symm | succ j' => exact hpair (fun h ↦ hij (congrArg Fin.succ h))

private lemma sum_ind_le_two_mul_choose_two {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) : (∑ u ∈ P, ∑ v ∈ P, if G.Adj u v then 1 else 0) ≤ 2 * P.card.choose 2 := by
  classical
  let GP := G.induce (P : Set V)
  have h1 : (∑ u ∈ P, ∑ v ∈ P, if G.Adj u v then 1 else 0) =
      ∑ u : P, ∑ v : P, if GP.Adj u v then 1 else 0 := by
    rw [← Finset.sum_attach P, Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.sum_attach P]; rfl
  have h2 : (∑ u : P, ∑ v : P, if GP.Adj u v then 1 else 0) = 2 * GP.edgeFinset.card := by
    rw [← GP.sum_degrees_eq_twice_card_edges]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
  have h3 := GP.card_edgeFinset_le_card_choose_two
  simp only [Finset.coe_sort_coe, Fintype.card_coe] at h3; omega

private lemma crossDegree_sum_eq_sum_ind {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    (∑ u ∈ A, G.crossDegree B u) = ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0 :=
  Finset.sum_congr rfl fun u _ ↦ by
    rw [G.crossDegree_def, G.crossNeighbors_def, Finset.card_filter]

private lemma sum_ind_comm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0) =
      ∑ v ∈ B, ∑ u ∈ A, if G.Adj v u then 1 else 0 := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp [G.adj_comm]

private lemma sum_ind_le_card_mul {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P Q : Finset V) : (∑ u ∈ P, ∑ v ∈ Q, if G.Adj u v then 1 else 0) ≤ P.card * Q.card :=
  (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by
    change (if G.Adj _ _ then 1 else 0) ≤ (1 : ℕ); split_ifs <;> decide).trans_eq
    (by simp [Finset.sum_const, smul_eq_mul])

private lemma sum_ind_plus_miss_eq_mul {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P Q : Finset V} (hPQ : Disjoint P Q) :
    (∑ u ∈ P, ∑ v ∈ Q, if G.Adj u v then 1 else 0) +
      (∑ u ∈ P, ∑ v ∈ Q, if u ≠ v ∧ ¬ G.Adj u v then 1 else 0) = P.card * Q.card := by
  rw [← Finset.sum_add_distrib]
  calc ∑ u ∈ P, ((∑ v ∈ Q, if G.Adj u v then 1 else 0) +
        ∑ v ∈ Q, if u ≠ v ∧ ¬ G.Adj u v then 1 else 0)
      = ∑ u ∈ P, ∑ _v ∈ Q, 1 := Finset.sum_congr rfl fun u hu ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v hv ↦ by
          have huv : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hPQ hu (heq ▸ hv)
          by_cases hadj : G.Adj u v <;> simp [huv, hadj]
    _ = P.card * Q.card := by simp [Finset.sum_const, smul_eq_mul]

private lemma adj_of_sum_miss_zero {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P Q : Finset V}
    (h0 : ∑ u ∈ P, ∑ v ∈ Q, (if u ≠ v ∧ ¬ G.Adj u v then 1 else 0) = 0)
    {u v : V} (hu : u ∈ P) (hv : v ∈ Q) (huv : u ≠ v) : G.Adj u v := by
  by_contra hnot
  have h1 : (if u ≠ v ∧ ¬ G.Adj u v then 1 else 0) = 1 := by simp [huv, hnot]
  have hle1 := Finset.single_le_sum
    (f := fun x : V ↦ ∑ y ∈ Q, if x ≠ y ∧ ¬ G.Adj x y then 1 else 0)
    (fun (x : V) _ ↦ Finset.sum_nonneg fun (y : V) _ ↦ Nat.zero_le _) hu
  have hle2 := Finset.single_le_sum (f := fun y : V ↦ if u ≠ y ∧ ¬ G.Adj u y then 1 else 0)
    (fun (y : V) _ ↦ Nat.zero_le _) hv
  omega

private lemma sq_sub_le_one_cases {a b d : ℕ} (hsum : a + b = d) (hprod : a * b = d ^ 2 / 4) :
    (a : ℤ) - b = 0 ∨ (a : ℤ) - b = 1 ∨ (a : ℤ) - b = -1 := by
  have h4' := sq_le_four_mul_div_four_add_one d
  have hsq : ((a : ℤ) - b) ^ 2 ≤ 1 := by
    have h4prod : 4 * ((a : ℤ) * b) = 4 * ((d ^ 2 / 4 : ℕ) : ℤ) := by
      exact_mod_cast congrArg (4 * ·) hprod
    have hs : (a : ℤ) + b = d := by exact_mod_cast hsum
    have h4 : 4 * (d ^ 2 / 4) ≤ d ^ 2 := Nat.mul_div_le _ 4
    have hdiff : ((d : ℤ)) ^ 2 - 4 * ((d ^ 2 / 4 : ℕ) : ℤ) ≤ 1 := by zify [h4] at h4' ⊢; omega
    nlinarith
  have hlt2 : (a : ℤ) - b < 2 ∧ -2 < (a : ℤ) - b := ⟨by nlinarith, by nlinarith⟩; omega

private lemma cliqueUnion_succ_ne_bot (k : ℕ) :
    SimpleGraph.cliqueUnion (fun _ : Fin (k + 1) ↦ 3) ≠ ⊥ := by
  intro hbot
  have hadj : (SimpleGraph.cliqueUnion (fun _ : Fin (k + 1) ↦ 3)).Adj ⟨0, 0⟩ ⟨0, 1⟩ :=
    SimpleGraph.cliqueUnion_adj_mk_self.mpr (by decide)
  rw [hbot] at hadj; exact hadj

private lemma erdos_1962_equality_arith {n m k E mAA mAB mXY xy : ℕ}
    (hmn : m ≤ n) (hinv : n - m + fExt m k ≤ E)
    (h2E : 2 * E + (mAA + 2 * mAB + 2 * mXY) = 2 * (k.choose 2 + k * (m - k) + xy))
    (hxy : xy ≤ (m - k) ^ 2 / 4) :
    m = n ∧ mAA = 0 ∧ mAB = 0 ∧ mXY = 0 ∧ xy = (n - k) ^ 2 / 4 := by
  dsimp only [fExt] at hinv; have hm : m = n := by omega
  subst hm; omega

private lemma erdos_1962_iso_join {V : Type*} [Fintype V] [DecidableEq V]
    {n k : ℕ} (G : SimpleGraph V) (A P Q : Finset V)
    (hAB_disj : Disjoint A (P ∪ Q)) (hPQ_disj : Disjoint P Q) (huniv : A ∪ (P ∪ Q) = Finset.univ)
    (hA_card : A.card = k) (hP_card : P.card = (n - k + 1) / 2) (hQ_card : Q.card = (n - k) / 2)
    (hAA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v) (hAB : ∀ u ∈ A, ∀ v ∈ P ∪ Q, G.Adj u v)
    (hP_ind : ∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v) (hQ_ind : ∀ u ∈ Q, ∀ v ∈ Q, ¬ G.Adj u v)
    (hPQ : ∀ u ∈ P, ∀ v ∈ Q, G.Adj u v) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)).join (SimpleGraph.turanGraph (n - k) 2)) := by
  classical
  set d := n - k
  let eEO : Fin ((d + 1) / 2) ⊕ Fin (d / 2) ≃ Fin d :=
    { toFun := Sum.elim (fun i ↦ ⟨2 * i.1, by omega⟩) (fun j ↦ ⟨2 * j.1 + 1, by omega⟩)
      invFun := fun m ↦ if hm : m.1 % 2 = 0 then Sum.inl ⟨m.1 / 2, by omega⟩
        else Sum.inr ⟨m.1 / 2, by omega⟩
      left_inv := by
        rintro (i | j)
        · simp only [Sum.elim_inl, Nat.mul_mod_right, ↓reduceDIte, Sum.inl.injEq]
          exact Fin.ext (by dsimp; omega)
        · simp only [Sum.elim_inr, show (2 * j.1 + 1) % 2 ≠ 0 by omega,
            ↓reduceDIte, Sum.inr.injEq]
          exact Fin.ext (by dsimp; omega)
      right_inv := fun m ↦ by
        by_cases hm : m.1 % 2 = 0 <;> simp only [hm, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr] <;>
          exact Fin.ext (by dsimp; omega) }
  have hAP_disj : Disjoint A P := hAB_disj.mono_right Finset.subset_union_left
  have hAQ_disj : Disjoint A Q := hAB_disj.mono_right Finset.subset_union_right
  let toV : A ⊕ (P ⊕ Q) → V := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  have htoV_bij : Function.Bijective toV := ⟨fun x y hxy ↦ by
    rcases x with a | (p | q) <;> rcases y with a' | (p' | q') <;> dsimp [toV] at hxy
    exacts [congrArg Sum.inl (Subtype.ext hxy),
      False.elim (Finset.disjoint_left.mp hAP_disj a.2 (hxy ▸ p'.2)),
      False.elim (Finset.disjoint_left.mp hAQ_disj a.2 (hxy ▸ q'.2)),
      False.elim (Finset.disjoint_left.mp hAP_disj a'.2 (hxy ▸ p.2)),
      congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext hxy),
      False.elim (Finset.disjoint_left.mp hPQ_disj p.2 (hxy ▸ q'.2)),
      False.elim (Finset.disjoint_left.mp hAQ_disj a'.2 (hxy ▸ q.2)),
      False.elim (Finset.disjoint_left.mp hPQ_disj p'.2 (hxy ▸ q.2)),
      congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hxy)], fun v ↦ by
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ v : v ∈ A ∪ (P ∪ Q)) with h | h
    · exact ⟨Sum.inl ⟨v, h⟩, rfl⟩
    · rcases Finset.mem_union.mp h with h | h
      exacts [⟨Sum.inr (Sum.inl ⟨v, h⟩), rfl⟩, ⟨Sum.inr (Sum.inr ⟨v, h⟩), rfl⟩]⟩
  let eAPQ := Equiv.ofBijective toV htoV_bij
  let eA : Fin k ≃ A := (Fintype.equivFinOfCardEq (by simp [hA_card])).symm
  let eP : Fin ((d + 1) / 2) ≃ P := (Fintype.equivFinOfCardEq (by simp [hP_card, d])).symm
  let eQ : Fin (d / 2) ≃ Q := (Fintype.equivFinOfCardEq (by simp [hQ_card, d])).symm
  let e : Fin k ⊕ Fin d ≃ V :=
    (Equiv.sumCongr eA (eEO.symm.trans (Equiv.sumCongr eP eQ))).trans eAPQ
  have hmod_even : ∀ (x : Fin d) (p : Fin ((d + 1) / 2)),
      eEO.symm x = Sum.inl p → x.1 % 2 = 0 ∧ e (Sum.inr x) = (eP p).1 := fun x p hx ↦
    ⟨by have h1 : x = eEO (Sum.inl p) := by rw [← hx, Equiv.apply_symm_apply]
        rw [h1]; dsimp [eEO]; omega, by simp [e, hx, eAPQ, toV]⟩
  have hmod_odd : ∀ (x : Fin d) (q : Fin (d / 2)),
      eEO.symm x = Sum.inr q → x.1 % 2 = 1 ∧ e (Sum.inr x) = (eQ q).1 := fun x q hx ↦
    ⟨by have h1 : x = eEO (Sum.inr q) := by rw [← hx, Equiv.apply_symm_apply]
        rw [h1]; dsimp [eEO]; omega, by simp [e, hx, eAPQ, toV]⟩
  have hAB_side : ∀ (a : Fin k) (u : Fin d), G.Adj (e (Sum.inl a)) (e (Sum.inr u)) := fun a u ↦ by
    rcases hu : eEO.symm u with p | q
    · rw [(hmod_even u p hu).2]
      exact hAB (eA a).1 (eA a).2 (eP p).1 (Finset.mem_union_left _ (eP p).2)
    · rw [(hmod_odd u q hu).2]
      exact hAB (eA a).1 (eA a).2 (eQ q).1 (Finset.mem_union_right _ (eQ q).2)
  let ψ : (⊤ : SimpleGraph (Fin k)).join (SimpleGraph.turanGraph d 2) ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        rcases x with a | u <;> rcases y with b | v
        · simp only [SimpleGraph.join_adj_inl, SimpleGraph.top_adj]
          change G.Adj (eA a).1 (eA b).1 ↔ a ≠ b
          exact ⟨fun hadj heq ↦ G.loopless.irrefl _ (heq ▸ hadj), fun hne ↦ hAA (eA a).1 (eA a).2
            (eA b).1 (eA b).2 (fun h ↦ hne (eA.injective (Subtype.ext h)))⟩
        · simpa using hAB_side a v
        · simpa using (hAB_side b u).symm
        · simp only [SimpleGraph.join_adj_inr, SimpleGraph.turanGraph_adj]
          rcases hu : eEO.symm u with p | p <;> rcases hv : eEO.symm v with q | q
          · obtain ⟨hm1, heu⟩ := hmod_even u p hu; obtain ⟨hm2, hev⟩ := hmod_even v q hv
            rw [heu, hev]; simp [hm1, hm2, hP_ind (eP p).1 (eP p).2 (eP q).1 (eP q).2]
          · obtain ⟨hm1, heu⟩ := hmod_even u p hu; obtain ⟨hm2, hev⟩ := hmod_odd v q hv
            rw [heu, hev]; simp [hm1, hm2, hPQ (eP p).1 (eP p).2 (eQ q).1 (eQ q).2]
          · obtain ⟨hm1, heu⟩ := hmod_odd u p hu; obtain ⟨hm2, hev⟩ := hmod_even v q hv
            rw [heu, hev]; simp [hm1, hm2, (hPQ (eP q).1 (eP q).2 (eQ p).1 (eQ p).2).symm]
          · obtain ⟨hm1, heu⟩ := hmod_odd u p hu; obtain ⟨hm2, hev⟩ := hmod_odd v q hv
            rw [heu, hev]; simp [hm1, hm2, hQ_ind (eQ p).1 (eQ p).2 (eQ q).1 (eQ q).2] }
  exact ⟨ψ.symm⟩

private lemma crossDegree_zero_of_mem_indep {V : Type*}
    (G' : SimpleGraph V) [DecidableRel G'.Adj] {Z : Finset V}
    (hZ_ind : ∀ u ∈ Z, ∀ v ∈ Z, ¬ G'.Adj u v) {w : V} (hw : w ∈ Z) :
    G'.crossDegree Z w = 0 := by
  rw [G'.crossDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro z hz; rw [G'.mem_crossNeighbors_iff] at hz; exact hZ_ind w hw z hz.1 hz.2

private lemma cross_deg_and_miss_of_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G' : SimpleGraph V) [DecidableRel G'.Adj] {m k s : ℕ} (hs : s ≤ k)
    (hm_card : Fintype.card V = m) (hm_ge : 40 * k - 1 ≤ m) (hk : 1 ≤ k)
    {U X Y : Finset V} (hU_card : U.card = 3 * s) (hXY_disj : Disjoint X Y)
    (hXY_union : X ∪ Y = Finset.univ \ U) (hdeg : ∀ v : V, (m + k) / 2 ≤ G'.degree v)
    (hX_ind : ∀ u ∈ X, ∀ v ∈ X, ¬ G'.Adj u v) (hY_ind : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G'.Adj u v) :
    Y.card ≤ m - (m + k) / 2 ∧ (∀ x ∈ X, Y.card - G'.crossDegree Y x ≤ 2 * k + 1) := by
  have hmem : ∀ w ∉ U, w ∈ X ∨ w ∈ Y := fun w hwU ↦
    Finset.mem_union.mp (hXY_union.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwU⟩)
  have hXY_card : X.card + Y.card = m - 3 * s := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    rw [Finset.card_univ, hm_card, ← hXY_union, Finset.card_union_of_disjoint hXY_disj,
      hU_card] at h; omega
  have hY_ne : Y.Nonempty := by
    by_contra hYe; rw [Finset.not_nonempty_iff_eq_empty] at hYe
    obtain ⟨x, hx⟩ := Finset.card_pos.mp
      (by rw [hYe, Finset.card_empty] at hXY_card; omega : 0 < X.card)
    have hsub : G'.neighborFinset x ⊆ U := fun w hw ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hw; by_contra hwU
      rcases hmem w hwU with hwX | hwY
      exacts [hX_ind x hx w hwX hw, (hYe ▸ Finset.notMem_empty w) hwY]
    have h1 := (Finset.card_le_card hsub).trans_eq hU_card
    have h2 := hdeg x; rw [SimpleGraph.card_neighborFinset_eq_degree] at h1; omega
  have hY_le : Y.card ≤ m - (m + k) / 2 := by
    obtain ⟨y, hy⟩ := hY_ne
    have hsub : G'.neighborFinset y ⊆ U ∪ X := fun w hw ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hw
      by_cases hwU : w ∈ U; · exact Finset.mem_union_left _ hwU
      rcases hmem w hwU with hwX | hwY
      exacts [Finset.mem_union_right _ hwX, False.elim (hY_ind y hy w hwY hw)]
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := hdeg y; rw [SimpleGraph.card_neighborFinset_eq_degree] at h1; omega
  refine ⟨hY_le, fun x hx ↦ ?_⟩
  have hsub : G'.neighborFinset x ⊆ G'.crossNeighbors Y x ∪ U := fun w hw ↦ by
    rw [SimpleGraph.mem_neighborFinset] at hw
    by_cases hwU : w ∈ U; · exact Finset.mem_union_right _ hwU
    rcases hmem w hwU with hwX | hwY
    exacts [False.elim (hX_ind x hx w hwX hw),
      Finset.mem_union_left _ ((G'.mem_crossNeighbors_iff Y x w).mpr ⟨hwY, hw⟩)]
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [SimpleGraph.card_neighborFinset_eq_degree, ← G'.crossDegree_def, hU_card] at hc
  have hdx := hdeg x; have hYle := G'.crossDegree_le_card Y x; omega

private lemma b_half_diag_bound {V : Type*} [DecidableEq V]
    (G' : SimpleGraph V) [DecidableRel G'.Adj] {k : ℕ} {Bsub Z Usub : Finset V}
    (hUsub : Usub = Bsub \ Z) (hZ_ind : ∀ u ∈ Z, ∀ v ∈ Z, ¬ G'.Adj u v)
    (hltZ : ∀ w ∈ Bsub, G'.crossDegree Z w < 6 * k) :
    (∑ u ∈ Bsub, ∑ v ∈ Bsub, if G'.Adj u v then 1 else 0) ≤
      2 * (Usub.card * (6 * k)) + ∑ u ∈ Usub, ∑ v ∈ Usub, if G'.Adj u v then 1 else 0 := by
  let ind : V → V → ℕ := fun u v ↦ if G'.Adj u v then 1 else 0
  have hd : Disjoint (Bsub ∩ Z) Usub := by
    rw [hUsub, Finset.disjoint_left]; intro w h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hun : (Bsub ∩ Z) ∪ Usub = Bsub := by
    ext w; simp only [Finset.mem_union, Finset.mem_inter, hUsub, Finset.mem_sdiff]; tauto
  have hsplit : ∀ f : V → ℕ, ∑ u ∈ Bsub, f u = ∑ u ∈ Bsub ∩ Z, f u + ∑ u ∈ Usub, f u := fun f ↦ by
    have hs := Finset.sum_union hd (f := f); rwa [hun] at hs
  have hZZ : ∑ u ∈ Bsub ∩ Z, ∑ v ∈ Bsub ∩ Z, ind u v = 0 := Finset.sum_eq_zero fun u hu ↦
    Finset.sum_eq_zero fun v hv ↦ by
      simp [ind, hZ_ind u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2]
  have hZU : ∑ u ∈ Bsub ∩ Z, ∑ v ∈ Usub, ind u v ≤ Usub.card * (6 * k) := by
    rw [sum_ind_comm]
    calc ∑ u ∈ Usub, ∑ v ∈ Bsub ∩ Z, ind u v
        ≤ ∑ u ∈ Usub, ∑ v ∈ Z, ind u v :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset Finset.inter_subset_right
      _ = ∑ u ∈ Usub, G'.crossDegree Z u := (crossDegree_sum_eq_sum_ind G' Usub Z).symm
      _ ≤ ∑ _u ∈ Usub, (6 * k) := Finset.sum_le_sum fun u hu ↦
          le_of_lt (hltZ u (by rw [hUsub] at hu; exact (Finset.mem_sdiff.mp hu).1))
      _ = Usub.card * (6 * k) := by simp [Finset.sum_const, smul_eq_mul]
  have hUZ := sum_ind_comm G' Usub (Bsub ∩ Z)
  have htot : (∑ u ∈ Bsub, ∑ v ∈ Bsub, ind u v) = (∑ u ∈ Bsub ∩ Z, ∑ v ∈ Bsub ∩ Z, ind u v) +
      (∑ u ∈ Bsub ∩ Z, ∑ v ∈ Usub, ind u v) + (∑ u ∈ Usub, ∑ v ∈ Bsub ∩ Z, ind u v) +
      (∑ u ∈ Usub, ∑ v ∈ Usub, ind u v) := by
    rw [hsplit]; simp_rw [hsplit (ind _)]; simp only [Finset.sum_add_distrib]; ring
  dsimp only [ind] at hZZ hZU hUZ htot; omega

private lemma erdos_1962_A_lt_k_arith {n m k a b1 b2 u1 u2 uc E : ℕ}
    (hk : 1 ≤ k) (hn : 400 * k ^ 2 ≤ n) (hak : a < k) (hm2k : 2 * k ≤ m)
    (hinv : n - m + fExt m k ≤ E) (hb : b1 + b2 = m - a) (hu : u1 + u2 ≤ 3 * k) (huc : uc ≤ 3 * k)
    (h2E : 2 * E ≤ 2 * a.choose 2 + 2 * (a * b1 + a * b2) + 2 * (b1 * b2) +
      (2 * (u1 * (6 * k)) + 2 * (u2 * (6 * k)) + 2 * uc.choose 2)) : False := by
  have hB_prod : b1 * b2 ≤ (m - a) ^ 2 / 4 := by
    have : 4 * (b1 * b2) ≤ (m - a) ^ 2 := by rw [← hb]; nlinarith [sq_nonneg ((b1 : ℤ) - b2)]
    omega
  have hU_ch : uc.choose 2 ≤ 5 * k ^ 2 := by
    have := two_mul_choose_two uc; have := Nat.sub_le uc 1; nlinarith
  have hmul : a * b1 + a * b2 = a * (m - a) := by rw [← mul_add, hb]
  have hU_mul : u1 * (6 * k) + u2 * (6 * k) ≤ 18 * k ^ 2 := by
    rw [← add_mul]; exact (Nat.mul_le_mul_right _ hu).trans_eq (by ring)
  have hG'_le : E ≤ fExt m a + 23 * k ^ 2 := by dsimp only [fExt]; omega
  have h_fdiff := fExt_lt_bound hk hak hm2k
  have h_n : 400 * k ^ 2 ≤ 46 * k ^ 2 + 2 * k + 1 := by omega
  nlinarith

private lemma two_mul_card_edgeFinset_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A P Q B : Finset V}
    (hAB : Disjoint A B) (hABu : A ∪ B = Finset.univ)
    (hPQ : Disjoint P Q) (hPQu : P ∪ Q = B) :
    2 * G.edgeFinset.card = (∑ u ∈ A, ∑ v ∈ A, if G.Adj u v then 1 else 0) +
      2 * ((∑ u ∈ A, ∑ v ∈ P, if G.Adj u v then 1 else 0) +
        (∑ u ∈ A, ∑ v ∈ Q, if G.Adj u v then 1 else 0)) +
      2 * (∑ u ∈ P, ∑ v ∈ Q, if G.Adj u v then 1 else 0) +
      (∑ u ∈ P, ∑ v ∈ P, if G.Adj u v then 1 else 0) +
      (∑ u ∈ Q, ∑ v ∈ Q, if G.Adj u v then 1 else 0) := by
  let ind : V → V → ℕ := fun u v ↦ if G.Adj u v then 1 else 0
  have hs : ∀ f : V → ℕ, ∑ u : V, f u = ∑ u ∈ A, f u + ∑ u ∈ P, f u + ∑ u ∈ Q, f u :=
    fun f ↦ by rw [← hABu, Finset.sum_union hAB, ← hPQu, Finset.sum_union hPQ, ← add_assoc]
  have hsum : ∑ u : V, ∑ v : V, ind u v = (∑ u ∈ A, ∑ v ∈ A, ind u v) +
      ((∑ u ∈ A, ∑ v ∈ P, ind u v) + (∑ u ∈ A, ∑ v ∈ Q, ind u v)) +
      ((∑ u ∈ P, ∑ v ∈ A, ind u v) + (∑ u ∈ Q, ∑ v ∈ A, ind u v)) +
      ((∑ u ∈ P, ∑ v ∈ Q, ind u v) + (∑ u ∈ Q, ∑ v ∈ P, ind u v)) +
      (∑ u ∈ P, ∑ v ∈ P, ind u v) + (∑ u ∈ Q, ∑ v ∈ Q, ind u v) := by
    rw [hs]; simp_rw [hs (ind _)]; simp only [Finset.sum_add_distrib]; ring
  have hall := sym2_card_eq_two_mul_sum_ind G
  have h1 := sum_ind_comm G P A; have h2 := sum_ind_comm G Q A; have h3 := sum_ind_comm G Q P
  dsimp only [ind] at hsum h1 h2 h3 ⊢; rw [hall, hsum, h1, h2, h3]; ring

private lemma erdos_1962_A_lt_k_contra {V : Type*} [Fintype V] [DecidableEq V]
    (G' : SimpleGraph V) [DecidableRel G'.Adj] {n m k : ℕ}
    (hk : 1 ≤ k) (hn : 400 * k ^ 2 ≤ n) (hm_ge : 40 * k - 1 ≤ m)
    (hm_card : Fintype.card V = m) (hinv : n - m + fExt m k ≤ G'.edgeFinset.card)
    {U X Y A B : Finset V} (hU_card : U.card ≤ 3 * k) (hXY_union : X ∪ Y = Finset.univ \ U)
    (hX_ind : ∀ u ∈ X, ∀ v ∈ X, ¬ G'.Adj u v) (hY_ind : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G'.Adj u v)
    (hA_def : A = Finset.univ.filter fun v ↦
      6 * k ≤ G'.crossDegree X v ∧ 6 * k ≤ G'.crossDegree Y v)
    (hB_def : B = Finset.univ \ A) (hAB_disj : Disjoint A B) (hAB_univ : A ∪ B = Finset.univ)
    (hA_lt : A.card < k) (hdeg : ∀ w : V, (m + k) / 2 ≤ G'.degree w)
    (hdeg_B_split : ∀ w ∈ B, G'.degree w ≤ U.card + G'.crossDegree X w + G'.crossDegree Y w) :
    False := by
  have hB_card : B.card = m - A.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    rw [Finset.card_univ, hm_card, ← hB_def] at h; omega
  let B₁ := B.filter fun w ↦ G'.crossDegree X w < 6 * k; let B₂ := B \ B₁
  have hB₁₂_disj : Disjoint B₁ B₂ := disjoint_sdiff_self_right
  have hB₁₂_union : B₁ ∪ B₂ = B := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hB₁₂_card : B₁.card + B₂.card = m - A.card := by
    rw [← Finset.card_union_of_disjoint hB₁₂_disj, hB₁₂_union, hB_card]
  have hB₁_lt : ∀ w ∈ B₁, G'.crossDegree X w < 6 * k := fun _ hw ↦ (Finset.mem_filter.mp hw).2
  have hB₂_lt : ∀ w ∈ B₂, G'.crossDegree Y w < 6 * k := fun w hw ↦ by
    have hwB := (Finset.mem_sdiff.mp hw).1
    have hwA : w ∉ A := by rw [hB_def] at hwB; exact (Finset.mem_sdiff.mp hwB).2
    have hX_ge : 6 * k ≤ G'.crossDegree X w := by
      by_contra hltX; exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨hwB, by omega⟩)
    by_contra hge; exact hwA (hA_def ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX_ge, by omega⟩)
  let U₁ := B₁ \ X; let U₂ := B₂ \ Y
  have hmem : ∀ w ∉ U, w ∈ X ∨ w ∈ Y := fun w hwU ↦
    Finset.mem_union.mp (hXY_union.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwU⟩)
  have hU₁U : U₁ ⊆ U := fun w hw ↦ by
    by_contra hwU; rcases hmem w hwU with hwX' | hwY'
    · exact (Finset.mem_sdiff.mp hw).2 hwX'
    · have hwB₁ := (Finset.mem_sdiff.mp hw).1
      have := crossDegree_zero_of_mem_indep G' hY_ind hwY'
      have := hdeg_B_split w (Finset.mem_filter.mp hwB₁).1; have := hdeg w
      have := hB₁_lt w hwB₁; omega
  have hU₂U : U₂ ⊆ U := fun w hw ↦ by
    by_contra hwU; rcases hmem w hwU with hwX' | hwY'
    · have hwB₂ := (Finset.mem_sdiff.mp hw).1
      have := crossDegree_zero_of_mem_indep G' hX_ind hwX'
      exact (Finset.mem_sdiff.mp hwB₂).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hwB₂).1, by omega⟩)
    · exact (Finset.mem_sdiff.mp hw).2 hwY'
  have hU₁U₂_disj : Disjoint U₁ U₂ := hB₁₂_disj.mono Finset.sdiff_subset Finset.sdiff_subset
  have hU₁U₂_card : U₁.card + U₂.card ≤ 3 * k := by
    rw [← Finset.card_union_of_disjoint hU₁U₂_disj]
    exact (Finset.card_le_card (Finset.union_subset hU₁U hU₂U)).trans hU_card
  let ind : V → V → ℕ := fun u v ↦ if G'.Adj u v then 1 else 0
  have hAA := sum_ind_le_two_mul_choose_two G' A
  have hAB1 := sum_ind_le_card_mul G' A B₁; have hAB2 := sum_ind_le_card_mul G' A B₂
  have hB1B2 := sum_ind_le_card_mul G' B₁ B₂
  have hB1B1 := b_half_diag_bound G' (Bsub := B₁) (Z := X) (Usub := U₁) rfl hX_ind hB₁_lt
  have hB2B2 := b_half_diag_bound G' (Bsub := B₂) (Z := Y) (Usub := U₂) rfl hY_ind hB₂_lt
  have hUU_sum : (∑ u ∈ U₁, ∑ v ∈ U₁, ind u v) + (∑ u ∈ U₂, ∑ v ∈ U₂, ind u v) ≤
      2 * U.card.choose 2 :=
    calc (∑ u ∈ U₁, ∑ v ∈ U₁, ind u v) + (∑ u ∈ U₂, ∑ v ∈ U₂, ind u v)
        ≤ (∑ u ∈ U₁, ∑ v ∈ U, ind u v) + (∑ u ∈ U₂, ∑ v ∈ U, ind u v) :=
          add_le_add (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset hU₁U)
            (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset hU₂U)
      _ = ∑ u ∈ U₁ ∪ U₂, ∑ v ∈ U, ind u v := (Finset.sum_union hU₁U₂_disj).symm
      _ ≤ ∑ u ∈ U, ∑ v ∈ U, ind u v := Finset.sum_le_sum_of_subset (Finset.union_subset hU₁U hU₂U)
      _ ≤ 2 * U.card.choose 2 := sum_ind_le_two_mul_choose_two G' U
  have htot := two_mul_card_edgeFinset_partition G' hAB_disj hAB_univ hB₁₂_disj hB₁₂_union
  have h2E : 2 * G'.edgeFinset.card ≤ 2 * A.card.choose 2 +
      2 * (A.card * B₁.card + A.card * B₂.card) + 2 * (B₁.card * B₂.card) +
      (2 * (U₁.card * (6 * k)) + 2 * (U₂.card * (6 * k)) + 2 * U.card.choose 2) := by
    dsimp only [ind] at hUU_sum; omega
  exact erdos_1962_A_lt_k_arith hk hn hA_lt (by omega) hinv hB₁₂_card hU₁U₂_card hU_card h2E

private lemma inter_crossNeighbors_nonempty {V : Type*} [DecidableEq V]
    (G' : SimpleGraph V) [DecidableRel G'.Adj] {k : ℕ} {Z : Finset V} {w z₀ : V}
    (hmiss : Z.card - G'.crossDegree Z z₀ ≤ 2 * k + 1) (hdw : 2 * k + 2 ≤ G'.crossDegree Z w) :
    (G'.crossNeighbors Z w ∩ G'.crossNeighbors Z z₀).Nonempty := by
  rw [← Finset.card_pos]
  have hc1 : (G'.crossNeighbors Z w \ G'.crossNeighbors Z z₀).card ≤
      (Z \ G'.crossNeighbors Z z₀).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) subset_rfl)
  have hc2 := card_sdiff_crossNeighbors G' Z z₀
  have hi := Finset.card_sdiff_add_card_inter (G'.crossNeighbors Z w) (G'.crossNeighbors Z z₀)
  rw [← G'.crossDegree_def] at hi; omega

private lemma card_triple_inter_le_one {V : Type*} [DecidableEq V] {a b c : V} {Z : Finset V}
    (ha : a ∉ Z) (hb : b ∉ Z) : ({a, b, c} ∩ Z : Finset V).card ≤ 1 := by
  have hs : ({a, b, c} ∩ Z : Finset V) ⊆ {c} := fun z hz ↦ by
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl | rfl | rfl, hzZ⟩
    exacts [False.elim (ha hzZ), False.elim (hb hzZ), Finset.mem_singleton_self _]
  exact (Finset.card_le_card hs).trans (Finset.card_singleton c).le

private lemma card_triple_inter_le_one_ac {V : Type*} [DecidableEq V] {a b c : V} {Z : Finset V}
    (ha : a ∉ Z) (hc : c ∉ Z) : ({a, b, c} ∩ Z : Finset V).card ≤ 1 := by
  have hs : ({a, b, c} ∩ Z : Finset V) ⊆ {b} := fun z hz ↦ by
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl | rfl | rfl, hzZ⟩
    exacts [False.elim (ha hzZ), Finset.mem_singleton_self _, False.elim (hc hzZ)]
  exact (Finset.card_le_card hs).trans (Finset.card_singleton b).le

private lemma erdos_1962_B_part_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G' : SimpleGraph V) [DecidableRel G'.Adj] {m k : ℕ} (hk : 1 ≤ k) (hm_ge : 40 * k - 1 ≤ m)
    (hfree : (SimpleGraph.cliqueUnion (fun _ : Fin (k + 1) ↦ 3)).Free G')
    {U X Y A B : Finset V} (hXY : Disjoint X Y) (hAX : Disjoint A X) (hAY : Disjoint A Y)
    (hU_card : U.card ≤ 3 * k) (hB_def : B = Finset.univ \ A) (hY_le : Y.card ≤ m - (m + k) / 2)
    (hYmiss : ∀ x ∈ X, Y.card - G'.crossDegree Y x ≤ 2 * k + 1) (hA_card : A.card = k)
    (hA_degX : ∀ a ∈ A, 6 * k ≤ G'.crossDegree X a)
    (hA_degY : ∀ a ∈ A, 6 * k ≤ G'.crossDegree Y a)
    (hY_ind : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G'.Adj u v) (hdeg : ∀ w : V, (m + k) / 2 ≤ G'.degree w)
    (hdeg_B_split : ∀ w ∈ B, G'.degree w ≤ U.card + G'.crossDegree X w + G'.crossDegree Y w) :
    ∀ w₁ ∈ B.filter (fun w ↦ G'.crossNeighbors X w = ∅),
      ∀ w₂ ∈ B.filter (fun w ↦ G'.crossNeighbors X w = ∅), ¬ G'.Adj w₁ w₂ := by
  intro w₁ hw₁ w₂ hw₂ hadj
  have h1 := (Finset.mem_filter.mp hw₁).2; have h2 := (Finset.mem_filter.mp hw₂).2
  have hw₁B := (Finset.mem_filter.mp hw₁).1; have hw₂B := (Finset.mem_filter.mp hw₂).1
  have hw₁X : w₁ ∉ X := fun hx ↦ by
    have hm := (G'.mem_crossNeighbors_iff X w₂ w₁).mpr ⟨hx, hadj.symm⟩
    rw [h2] at hm; exact Finset.notMem_empty _ hm
  have hw₂X : w₂ ∉ X := fun hx ↦ by
    have hm := (G'.mem_crossNeighbors_iff X w₁ w₂).mpr ⟨hx, hadj⟩
    rw [h1] at hm; exact Finset.notMem_empty _ hm
  have hd : ∀ w ∈ B, G'.crossNeighbors X w = ∅ →
      (m + k) / 2 - 3 * k ≤ G'.crossDegree Y w ∧ w ∉ Y ∧ w ∉ A := fun w hwB hXw ↦ by
    have := hdeg_B_split w hwB; have := hdeg w
    have hX0 : G'.crossDegree X w = 0 := by rw [G'.crossDegree_def, hXw, Finset.card_empty]
    refine ⟨by omega, fun hy ↦ ?_, by rw [hB_def] at hwB; exact (Finset.mem_sdiff.mp hwB).2⟩
    have := crossDegree_zero_of_mem_indep G' hY_ind hy; omega
  obtain ⟨hd₁, hw₁Y, hw₁A⟩ := hd w₁ hw₁B h1; obtain ⟨hd₂, hw₂Y, hw₂A⟩ := hd w₂ hw₂B h2
  have hinter : (G'.crossNeighbors Y w₁ ∩ G'.crossNeighbors Y w₂).Nonempty := by
    rw [← Finset.card_pos]
    have hc : (G'.crossNeighbors Y w₁ ∪ G'.crossNeighbors Y w₂).card ≤ Y.card := by
      rw [G'.crossNeighbors_def, G'.crossNeighbors_def]
      exact Finset.card_le_card (Finset.union_subset
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hcu := Finset.card_union_add_card_inter (G'.crossNeighbors Y w₁) (G'.crossNeighbors Y w₂)
    rw [← G'.crossDegree_def, ← G'.crossDegree_def] at hcu; omega
  obtain ⟨y, hy⟩ := hinter
  rw [Finset.mem_inter, G'.mem_crossNeighbors_iff, G'.mem_crossNeighbors_iff] at hy
  exact contra_triangle_plus_A G' hk hfree hXY hAX hAY hYmiss hA_card hA_degX hA_degY hadj
    hy.1.2 hy.2.2 hw₁A hw₂A (Finset.disjoint_right.mp hAY hy.1.1)
    (card_triple_inter_le_one hw₁X hw₂X) (card_triple_inter_le_one hw₁Y hw₂Y)

private lemma erdos_1962_finish_join_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G' : SimpleGraph V) [DecidableRel G'.Adj] {n m k : ℕ} (hm_le : m ≤ n)
    (hinv : n - m + fExt m k ≤ G'.edgeFinset.card)
    {A B X' Y' : Finset V} (hAB_disj : Disjoint A B) (hAB_univ : A ∪ B = Finset.univ)
    (hX'Y'_disj : Disjoint X' Y') (hX'Y'_union : X' ∪ Y' = B) (hA_eq_k : A.card = k)
    (hB_card : B.card = m - A.card) (hX'Y'_card : X'.card + Y'.card = m - k)
    (hX'_ind : ∀ w₁ ∈ X', ∀ w₂ ∈ X', ¬ G'.Adj w₁ w₂)
    (hY'_ind : ∀ w₁ ∈ Y', ∀ w₂ ∈ Y', ¬ G'.Adj w₁ w₂) :
    m = n ∧ Nonempty (G' ≃g
      (⊤ : SimpleGraph (Fin k)).join (SimpleGraph.turanGraph (n - k) 2)) := by
  let ind : V → V → ℕ := fun u v ↦ if G'.Adj u v then 1 else 0
  let miss : V → V → ℕ := fun u v ↦ if u ≠ v ∧ ¬ G'.Adj u v then 1 else 0
  have hAA_miss : (∑ u ∈ A, ∑ v ∈ A, ind u v) + (∑ u ∈ A, ∑ v ∈ A, miss u v) =
      2 * A.card.choose 2 := by
    rw [two_mul_choose_two, ← Finset.sum_add_distrib]
    calc ∑ u ∈ A, ((∑ v ∈ A, ind u v) + ∑ v ∈ A, miss u v)
        = ∑ u ∈ A, (A.card - 1) := Finset.sum_congr rfl fun u hu ↦ by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ v ∈ A, ind u v + miss u v = if v ≠ u then 1 else 0 := fun v _ ↦ by
            dsimp [ind, miss]
            by_cases huv : u = v; · subst huv; simp
            · by_cases hadj : G'.Adj u v <;> simp [huv, Ne.symm huv, hadj]
          have hf : A.filter (· ≠ u) = A.erase u := by
            ext v; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
          rw [Finset.sum_congr rfl h1, ← Finset.card_filter, hf, Finset.card_erase_of_mem hu]
      _ = A.card * (A.card - 1) := by simp [Finset.sum_const, smul_eq_mul]
  have hAB_miss := sum_ind_plus_miss_eq_mul G' hAB_disj
  have hX'Y'_miss := sum_ind_plus_miss_eq_mul G' hX'Y'_disj
  have hX'X'_zero : ∑ u ∈ X', ∑ v ∈ X', ind u v = 0 :=
    Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by simp [ind, hX'_ind u hu v hv]
  have hY'Y'_zero : ∑ u ∈ Y', ∑ v ∈ Y', ind u v = 0 :=
    Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by simp [ind, hY'_ind u hu v hv]
  have h2E : 2 * G'.edgeFinset.card + ((∑ u ∈ A, ∑ v ∈ A, miss u v) +
      2 * (∑ u ∈ A, ∑ v ∈ B, miss u v) + 2 * (∑ u ∈ X', ∑ v ∈ Y', miss u v)) =
      2 * (k.choose 2 + k * (m - k) + X'.card * Y'.card) := by
    have htot := two_mul_card_edgeFinset_partition G' hAB_disj hAB_univ hX'Y'_disj hX'Y'_union
    have hc1 : (∑ u ∈ A, ∑ v ∈ X', ind u v) + (∑ u ∈ A, ∑ v ∈ Y', ind u v) =
        ∑ u ∈ A, ∑ v ∈ B, ind u v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [← hX'Y'_union]; exact (Finset.sum_union hX'Y'_disj).symm
    dsimp only [ind, miss] at hX'X'_zero hY'Y'_zero hc1 hAA_miss hAB_miss hX'Y'_miss ⊢
    rw [hA_eq_k] at hAA_miss; rw [hB_card, hA_eq_k] at hAB_miss; omega
  have hXY_prod : X'.card * Y'.card ≤ (m - k) ^ 2 / 4 := by
    have : 4 * (X'.card * Y'.card) ≤ (m - k) ^ 2 := by
      rw [← hX'Y'_card]; nlinarith [sq_nonneg ((X'.card : ℤ) - Y'.card)]
    omega
  obtain ⟨hm_eq_n, hmiss_AA, hmiss_AB, hmiss_XY, hXY_eq⟩ :=
    erdos_1962_equality_arith hm_le hinv h2E hXY_prod
  have hAA_adj : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G'.Adj u v := fun _ hu _ hv huv ↦
    adj_of_sum_miss_zero G' hmiss_AA hu hv huv
  have hAB_adj : ∀ u ∈ A, ∀ v ∈ B, G'.Adj u v := fun u hu v hv ↦
    adj_of_sum_miss_zero G' hmiss_AB hu hv (fun h ↦ Finset.disjoint_left.mp hAB_disj hu (h ▸ hv))
  have hXY_adj : ∀ u ∈ X', ∀ v ∈ Y', G'.Adj u v := fun u hu v hv ↦
    adj_of_sum_miss_zero G' hmiss_XY hu hv
      (fun h ↦ Finset.disjoint_left.mp hX'Y'_disj hu (h ▸ hv))
  have finish_xy : ∀ (P Q : Finset V), Disjoint P Q → P ∪ Q = B → P.card = (n - k + 1) / 2 →
      Q.card = (n - k) / 2 → (∀ u ∈ P, ∀ v ∈ P, ¬ G'.Adj u v) → (∀ u ∈ Q, ∀ v ∈ Q, ¬ G'.Adj u v) →
      (∀ u ∈ P, ∀ v ∈ Q, G'.Adj u v) →
      Nonempty (G' ≃g (⊤ : SimpleGraph (Fin k)).join (SimpleGraph.turanGraph (n - k) 2)) :=
    fun P Q hPQ hPQ_un hPc hQc hPi hQi hPQa ↦
      erdos_1962_iso_join G' A P Q (hPQ_un.symm ▸ hAB_disj) hPQ (hPQ_un.symm ▸ hAB_univ)
        hA_eq_k hPc hQc hAA_adj (fun u hu v hv ↦ hAB_adj u hu v (hPQ_un ▸ hv)) hPi hQi hPQa
  refine ⟨hm_eq_n, ?_⟩
  rcases sq_sub_le_one_cases (by omega : X'.card + Y'.card = n - k) hXY_eq with h0 | h1 | hm1
  · exact finish_xy X' Y' hX'Y'_disj hX'Y'_union (by omega) (by omega) hX'_ind hY'_ind hXY_adj
  · exact finish_xy X' Y' hX'Y'_disj hX'Y'_union (by omega) (by omega) hX'_ind hY'_ind hXY_adj
  · exact finish_xy Y' X' hX'Y'_disj.symm (Finset.union_comm Y' X' ▸ hX'Y'_union)
      (by omega) (by omega) hY'_ind hX'_ind (fun u hu v hv ↦ (hXY_adj v hv u hu).symm)

private lemma erdos_1962_finish_join {n m k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {S : Finset (Fin n)}
    (hm_card : Fintype.card S = m) (hm_le : m ≤ n)
    (hinv : n - m + fExt m k ≤ (G.induce (S : Set (Fin n))).edgeFinset.card)
    {A B X' Y' : Finset S} (hAB_disj : Disjoint A B) (hAB_univ : A ∪ B = Finset.univ)
    (hX'Y'_disj : Disjoint X' Y') (hX'Y'_union : X' ∪ Y' = B) (hA_eq_k : A.card = k)
    (hB_card : B.card = m - A.card) (hX'Y'_card : X'.card + Y'.card = m - k)
    (hX'_ind : ∀ w₁ ∈ X', ∀ w₂ ∈ X', ¬ (G.induce (S : Set (Fin n))).Adj w₁ w₂)
    (hY'_ind : ∀ w₁ ∈ Y', ∀ w₂ ∈ Y', ¬ (G.induce (S : Set (Fin n))).Adj w₁ w₂) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)).join (SimpleGraph.turanGraph (n - k) 2)) := by
  obtain ⟨hm_eq_n, ⟨ψ⟩⟩ := erdos_1962_finish_join_aux (G.induce (S : Set (Fin n))) hm_le hinv
    hAB_disj hAB_univ hX'Y'_disj hX'Y'_union hA_eq_k hB_card hX'Y'_card hX'_ind hY'_ind
  have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S
    (by simpa [Fintype.card_fin, ← Fintype.card_coe S, hm_card] using hm_eq_n)
  exact ⟨({ toEquiv := ⟨fun v ↦ ⟨v, hS_univ ▸ Finset.mem_univ v⟩, Subtype.val,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, map_rel_iff' := fun {_ _} ↦ Iff.rfl } :
    G ≃g G.induce (S : Set (Fin n))).trans ψ⟩

private lemma erdos_1962_core {n k : ℕ} (hk : 1 ≤ k) (hn : 400 * k ^ 2 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree : (SimpleGraph.cliqueUnion (fun _ : Fin (k + 1) ↦ 3)).Free G)
    (hcard : fExt n k ≤ G.edgeFinset.card) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)).join (SimpleGraph.turanGraph (n - k) 2)) := by
  classical
  obtain ⟨S, hm_ge, hinv, hdeg⟩ := exists_min_pruned_subset hk hn G hcard
  set m := S.card; set G' := G.induce (S : Set (Fin n))
  have hdeg' : ∀ u : S, (m + k) / 2 ≤ G'.degree u := hdeg
  have hm_le : m ≤ n := by simpa [m, Fintype.card_fin] using Finset.card_le_univ S
  have hm_card : Fintype.card S = m := Fintype.card_coe S
  have hG'_free : (SimpleGraph.cliqueUnion (fun _ : Fin (k + 1) ↦ 3)).Free G' := fun hc ↦
    hfree (hc.trans ⟨SimpleGraph.Copy.induce G (S : Set (Fin n))⟩)
  obtain ⟨𝓣, hs_le, h𝓣cl, h𝓣disj, hH_free⟩ := exists_max_triangle_matching G' hG'_free
  set s := 𝓣.card; let U : Finset S := 𝓣.biUnion id
  have hU_card : U.card = 3 * s := by
    change (𝓣.biUnion fun T ↦ T).card = 3 * s
    rw [Finset.card_biUnion (fun _ h₁ _ h₂ hne ↦ h𝓣disj h₁ h₂ hne)]
    calc ∑ T ∈ 𝓣, T.card = ∑ _T ∈ 𝓣, 3 := Finset.sum_congr rfl fun T hT ↦ (h𝓣cl T hT).card_eq
      _ = 3 * s := by simp [Finset.sum_const, smul_eq_mul, mul_comm, s]
  let R : Finset S := Finset.univ \ U
  have hR_card : R.card = m - 3 * s := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    rw [Finset.card_univ, hm_card, hU_card] at h; change R.card + 3 * s = m at h; omega
  let H := G'.induce (R : Set S)
  have hR_ne : Nonempty R := by rw [Finset.nonempty_coe_sort, ← Finset.card_pos]; omega
  have hH_deg : 2 * Fintype.card R < 5 * H.minDegree := by
    rw [Fintype.card_coe, hR_card]
    have hmin : (m + k) / 2 - 3 * s ≤ H.minDegree :=
      SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun r ↦ by
        have hsub : G'.neighborFinset r.1 ⊆
            (H.neighborFinset r).map ⟨Subtype.val, Subtype.val_injective⟩ ∪ U := fun w hw ↦ by
          rw [SimpleGraph.mem_neighborFinset] at hw
          by_cases hwU : w ∈ U; · exact Finset.mem_union_right _ hwU
          exact Finset.mem_union_left _ (Finset.mem_map.mpr
            ⟨⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwU⟩⟩,
              by simpa [H, SimpleGraph.mem_neighborFinset] using hw, rfl⟩)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_map,
          SimpleGraph.card_neighborFinset_eq_degree, hU_card] at hc
        have := hdeg' r.1; omega
    omega
  obtain ⟨col⟩ :=
    SimpleGraph.isBipartite_of_cliqueFree_three_of_two_mul_lt_five_mul_minDegree H hH_free hH_deg
  let X : Finset S := R.filter fun v ↦ ∃ hv : v ∈ R, col ⟨v, hv⟩ = 0
  let Y : Finset S := R.filter fun v ↦ ∃ hv : v ∈ R, col ⟨v, hv⟩ = 1
  have hXY_disj : Disjoint X Y := Finset.disjoint_left.mpr fun v hvX hvY ↦ by
    rcases (Finset.mem_filter.mp hvX).2 with ⟨_, hc0⟩
    rcases (Finset.mem_filter.mp hvY).2 with ⟨_, hc1⟩; rw [hc0] at hc1; omega
  have hXY_union : X ∪ Y = R := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, X, Y]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ ?_⟩
    have : (col ⟨v, hv⟩).1 < 2 := (col ⟨v, hv⟩).2
    rcases (show col ⟨v, hv⟩ = 0 ∨ col ⟨v, hv⟩ = 1 by omega) with hc | hc
    exacts [Or.inl ⟨hv, hv, hc⟩, Or.inr ⟨hv, hv, hc⟩]
  have hpart_ind : ∀ (c : Fin 2) (Z : Finset S),
      (∀ v ∈ Z, ∃ hv : v ∈ R, col ⟨v, hv⟩ = c) → ∀ u ∈ Z, ∀ v ∈ Z, ¬ G'.Adj u v :=
    fun c Z hZ u hu v hv hadj ↦ by
      rcases hZ u hu with ⟨huR, hcu⟩; rcases hZ v hv with ⟨hvR, hcv⟩
      have hne := col.valid (show H.Adj ⟨u, huR⟩ ⟨v, hvR⟩ from hadj)
      rw [hcu, hcv] at hne; exact hne rfl
  have hX_ind := hpart_ind 0 X fun _ h ↦ (Finset.mem_filter.mp h).2
  have hY_ind := hpart_ind 1 Y fun _ h ↦ (Finset.mem_filter.mp h).2
  obtain ⟨hY_le, hYmiss⟩ := cross_deg_and_miss_of_bipartite G' hs_le hm_card hm_ge hk hU_card
    hXY_disj hXY_union hdeg' hX_ind hY_ind
  obtain ⟨hX_le, hXmiss⟩ := cross_deg_and_miss_of_bipartite G' hs_le hm_card hm_ge hk hU_card
    hXY_disj.symm (Finset.union_comm X Y ▸ hXY_union) hdeg' hY_ind hX_ind
  let A : Finset S := Finset.univ.filter fun v ↦
    6 * k ≤ G'.crossDegree X v ∧ 6 * k ≤ G'.crossDegree Y v
  have hAX_disj : Disjoint A X := Finset.disjoint_left.mpr fun v hvA hvX ↦ by
    have := (Finset.mem_filter.mp hvA).2.1; have := crossDegree_zero_of_mem_indep G' hX_ind hvX
    omega
  have hAY_disj : Disjoint A Y := Finset.disjoint_left.mpr fun v hvA hvY ↦ by
    have := (Finset.mem_filter.mp hvA).2.2; have := crossDegree_zero_of_mem_indep G' hY_ind hvY
    omega
  have hA_le_k : A.card ≤ k := by
    by_contra hgt; push Not at hgt
    obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq (n := k + 1) hgt
    let eqv : Fin (k + 1) ≃ A' := (Fintype.equivFinOfCardEq (by simp [hA'card])).symm
    let a : Fin (k + 1) → S := fun i ↦ (eqv i).1
    have ha_inj : Function.Injective a := fun _ _ h ↦ eqv.injective (Subtype.ext h)
    have haA : ∀ i, a i ∈ A := fun i ↦ hA'sub (eqv i).2
    obtain ⟨x, y, hx, hy, hxy, hxinj, hyinj⟩ := greedy_disjoint_triangles_from_A G' hYmiss ha_inj
      (fun i ↦ Finset.disjoint_left.mp hAX_disj (haA i))
      (fun i ↦ Finset.disjoint_left.mp hAY_disj (haA i))
      (fun i ↦ (Finset.mem_filter.mp (haA i)).2.1)
      (fun i ↦ (Finset.mem_filter.mp (haA i)).2.2)
      (UsedX0 := ∅) (UsedY0 := ∅) (by simp; omega) (by simp; omega)
    apply hG'_free; rw [← hasDisjointTriangles_iff_isContained, hasDisjointTriangles_iff_fin]
    exact ⟨fun i ↦ {a i, x i, y i},
      fun i ↦ SimpleGraph.is3Clique_triple_iff.mpr ⟨(hx i).2.2, (hy i).2.2, hxy i⟩,
      greedy_triples_pairwise_disjoint hXY_disj ha_inj hxinj hyinj
        (fun i ↦ Finset.disjoint_left.mp hAX_disj (haA i))
        (fun i ↦ Finset.disjoint_left.mp hAY_disj (haA i)) (fun i ↦ (hx i).1) (fun i ↦ (hy i).1)⟩
  let B : Finset S := Finset.univ \ A
  have hAB_disj : Disjoint A B := disjoint_sdiff_self_right
  have hAB_univ : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hB_card : B.card = m - A.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    rw [Finset.card_univ, hm_card] at h; change B.card + A.card = m at h; omega
  have hdeg_B_split : ∀ w ∈ B, G'.degree w ≤ U.card + G'.crossDegree X w + G'.crossDegree Y w :=
    fun w _ ↦ by
      have hsub : G'.neighborFinset w ⊆ U ∪ (G'.crossNeighbors X w ∪ G'.crossNeighbors Y w) :=
        fun q hq ↦ by
          rw [SimpleGraph.mem_neighborFinset] at hq
          by_cases hqU : q ∈ U; · exact Finset.mem_union_left _ hqU
          rcases Finset.mem_union.mp (hXY_union.symm ▸
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqU⟩ : q ∈ X ∪ Y) with hqX | hqY
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              ((G'.mem_crossNeighbors_iff X w q).mpr ⟨hqX, hq⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              ((G'.mem_crossNeighbors_iff Y w q).mpr ⟨hqY, hq⟩))
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hc2 := Finset.card_union_le (G'.crossNeighbors X w) (G'.crossNeighbors Y w)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
      rw [← G'.crossDegree_def, ← G'.crossDegree_def] at hc2; omega
  have hU_le3k : U.card ≤ 3 * k := by omega
  have hA_eq_k : A.card = k := by
    by_contra hne
    exact erdos_1962_A_lt_k_contra G' hk hn hm_ge hm_card hinv hU_le3k hXY_union
      hX_ind hY_ind rfl rfl hAB_disj hAB_univ (lt_of_le_of_ne hA_le_k hne) hdeg' hdeg_B_split
  have hA_degX : ∀ a ∈ A, 6 * k ≤ G'.crossDegree X a := fun a ha ↦ (Finset.mem_filter.mp ha).2.1
  have hA_degY : ∀ a ∈ A, 6 * k ≤ G'.crossDegree Y a := fun a ha ↦ (Finset.mem_filter.mp ha).2.2
  have hB_empty_or : ∀ w ∈ B, G'.crossNeighbors X w = ∅ ∨ G'.crossNeighbors Y w = ∅ := by
    intro w hwB; by_contra hboth; push Not at hboth
    rcases hboth with ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩
    rw [G'.mem_crossNeighbors_iff] at hx₀ hy₀
    have hwX : w ∉ X := fun hwX ↦ hX_ind w hwX x₀ hx₀.1 hx₀.2
    have hwY : w ∉ Y := fun hwY ↦ hY_ind w hwY y₀ hy₀.1 hy₀.2
    have hwA : w ∉ A := (Finset.mem_sdiff.mp hwB).2
    have hw_not : ¬ (6 * k ≤ G'.crossDegree X w ∧ 6 * k ≤ G'.crossDegree Y w) := fun h ↦
      hwA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hd_split := hdeg_B_split w hwB; have hd_w := hdeg' w
    by_cases hXlt : G'.crossDegree X w < 6 * k
    · have hYw_ge : 2 * k + 2 ≤ G'.crossDegree Y w := by omega
      obtain ⟨y, hy⟩ := inter_crossNeighbors_nonempty G' (hYmiss x₀ hx₀.1) hYw_ge
      rw [Finset.mem_inter, G'.mem_crossNeighbors_iff, G'.mem_crossNeighbors_iff] at hy
      exact contra_triangle_plus_A G' hk hG'_free hXY_disj hAX_disj hAY_disj hYmiss hA_eq_k
        hA_degX hA_degY hx₀.2 hy.1.2 hy.2.2 hwA (Finset.disjoint_right.mp hAX_disj hx₀.1)
        (Finset.disjoint_right.mp hAY_disj hy.1.1)
        (card_triple_inter_le_one_ac hwX (Finset.disjoint_right.mp hXY_disj hy.1.1))
        (card_triple_inter_le_one hwY (Finset.disjoint_left.mp hXY_disj hx₀.1))
    · have hXw_ge : 2 * k + 2 ≤ G'.crossDegree X w := by omega
      obtain ⟨x, hx⟩ := inter_crossNeighbors_nonempty G' (hXmiss y₀ hy₀.1) hXw_ge
      rw [Finset.mem_inter, G'.mem_crossNeighbors_iff, G'.mem_crossNeighbors_iff] at hx
      exact contra_triangle_plus_A G' hk hG'_free hXY_disj hAX_disj hAY_disj hYmiss hA_eq_k
        hA_degX hA_degY hx.1.2 hy₀.2 hx.2.2.symm hwA (Finset.disjoint_right.mp hAX_disj hx.1.1)
        (Finset.disjoint_right.mp hAY_disj hy₀.1)
        (card_triple_inter_le_one_ac hwX (Finset.disjoint_right.mp hXY_disj hy₀.1))
        (card_triple_inter_le_one hwY (Finset.disjoint_left.mp hXY_disj hx.1.1))
  have hB_nonempty_one : ∀ w ∈ B, (G'.crossNeighbors X w).Nonempty ∨
      (G'.crossNeighbors Y w).Nonempty := fun w hwB ↦ by
    have := hdeg_B_split w hwB; have := hdeg' w
    by_cases hX0 : G'.crossDegree X w = 0
    · right; rw [← Finset.card_pos, ← G'.crossDegree_def]; omega
    · left; rw [← Finset.card_pos, ← G'.crossDegree_def]; omega
  let X' := B.filter fun w ↦ G'.crossNeighbors X w = ∅
  let Y' := B.filter fun w ↦ G'.crossNeighbors Y w = ∅
  have hX'Y'_disj : Disjoint X' Y' := Finset.disjoint_left.mpr fun w hwX' hwY' ↦ by
    rcases hB_nonempty_one w (Finset.mem_filter.mp hwX').1 with hne | hne
    exacts [hne.ne_empty (Finset.mem_filter.mp hwX').2,
      hne.ne_empty (Finset.mem_filter.mp hwY').2]
  have hX'Y'_union : X' ∪ Y' = B := by
    ext w; simp only [Finset.mem_union, Finset.mem_filter, X', Y']
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hw ↦ (hB_empty_or w hw).elim (fun h ↦ Or.inl ⟨hw, h⟩) (fun h ↦ Or.inr ⟨hw, h⟩)⟩
  have hX'Y'_card : X'.card + Y'.card = m - k := by
    rw [← Finset.card_union_of_disjoint hX'Y'_disj, hX'Y'_union, hB_card, hA_eq_k]
  exact erdos_1962_finish_join G hm_card hm_le hinv hAB_disj hAB_univ hX'Y'_disj hX'Y'_union
    hA_eq_k hB_card hX'Y'_card
    (erdos_1962_B_part_indep G' hk hm_ge hG'_free hXY_disj hAX_disj hAY_disj
      hU_le3k rfl hY_le hYmiss hA_eq_k hA_degX hA_degY hY_ind hdeg' hdeg_B_split)
    (erdos_1962_B_part_indep G' hk hm_ge hG'_free hXY_disj.symm hAY_disj hAX_disj
      hU_le3k rfl hX_le hXmiss hA_eq_k hA_degY hA_degX hX_ind hdeg'
      (fun w hw ↦ by have := hdeg_B_split w hw; omega))

/-- **Erdős (1962) (`Theorem 1.1`, `arxiv.tex:61-66`, repaired).** For `1 ≤ k` and
`400 * k^2 ≤ n`, a graph `G` on `Fin n` is extremal for `(k + 1) K_3` if and only if `G` is
isomorphic to `K_k ∨ T(n - k, 2)`. -/
theorem erdos_1962_extremal_disjoint_triangles
    {n k : ℕ} (hk : 1 ≤ k) (hn : 400 * k ^ 2 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsExtremalGraph n (SimpleGraph.cliqueUnion (fun _ : Fin (k + 1) ↦ 3)) G ↔
      Nonempty (G ≃g
        (⊤ : SimpleGraph (Fin k)).join (SimpleGraph.turanGraph (n - k) 2)) := by
  classical
  set F := SimpleGraph.cliqueUnion (fun _ : Fin (k + 1) ↦ 3)
  set J := (⊤ : SimpleGraph (Fin k)).join (SimpleGraph.turanGraph (n - k) 2)
  have hkn : k ≤ n := by nlinarith
  have hJ_card : J.edgeFinset.card = fExt n k := card_edgeFinset_join_top_turan n k
  have hJ_free : F.Free J := join_top_turan_free n k
  have hex : fExt n k ≤ SimpleGraph.extremalNumber n F := by
    let eqv : (Fin k ⊕ Fin (n - k)) ≃ Fin n :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, Fintype.card_fin]; omega)
    let J' : SimpleGraph (Fin n) := J.map eqv
    have hiso : J ≃g J' := SimpleGraph.Iso.map eqv J
    have hle := SimpleGraph.card_edgeFinset_le_extremalNumber (G := J')
      ((SimpleGraph.free_congr SimpleGraph.Iso.refl hiso).mp hJ_free)
    rwa [← hiso.card_edgeFinset_eq, hJ_card, Fintype.card_fin] at hle
  constructor
  · intro hG; rw [isExtremalGraph_iff] at hG; exact erdos_1962_core hk hn G hG.1 (hG.2 ▸ hex)
  · rintro ⟨φ⟩; rw [isExtremalGraph_iff]
    obtain ⟨E, _, hE⟩ := SimpleGraph.exists_isExtremal_free (V := Fin n)
      (cliqueUnion_succ_ne_bot k)
    have hE' := SimpleGraph.isExtremal_free_iff.mp hE; rw [Fintype.card_fin] at hE'
    obtain ⟨ψ⟩ := erdos_1962_core hk hn E hE'.1 (hE'.2 ▸ hex)
    exact ⟨(SimpleGraph.free_congr SimpleGraph.Iso.refl φ.symm).mp hJ_free,
      by rw [φ.card_edgeFinset_eq, ← hE'.2, ψ.card_edgeFinset_eq]⟩

/-- Exact Turán-type extremal number `ex(n, (k + 1) K_3)` for `1 ≤ k` and `400 * k^2 ≤ n`
(`arxiv.tex:61-66`). -/
theorem erdos_1962_extremalNumber_eq
    {n k : ℕ} (hk : 1 ≤ k) (hn : 400 * k ^ 2 ≤ n) :
    SimpleGraph.extremalNumber n (SimpleGraph.cliqueUnion (fun _ : Fin (k + 1) ↦ 3)) =
      ((⊤ : SimpleGraph (Fin k)).join
        (SimpleGraph.turanGraph (n - k) 2)).edgeFinset.card := by
  classical
  set F := SimpleGraph.cliqueUnion (fun _ : Fin (k + 1) ↦ 3)
  obtain ⟨G, _, hG⟩ := SimpleGraph.exists_isExtremal_free (V := Fin n)
    (cliqueUnion_succ_ne_bot k)
  have hG' := SimpleGraph.isExtremal_free_iff.mp hG; rw [Fintype.card_fin] at hG'
  have hG_ext : IsExtremalGraph n F G := (isExtremalGraph_iff n F G).mpr hG'
  obtain ⟨φ⟩ := (erdos_1962_extremal_disjoint_triangles hk hn G).mp hG_ext
  rw [← (isExtremalGraph_iff n F G).mp hG_ext |>.2, φ.card_edgeFinset_eq]

/-- Refutation of the literal `arxiv.tex:64` expression `K_t ∨ T(n - k, 2)` whenever `t ≠ k`:
an extremal `(k + 1) K_3`-free graph on `Fin n` exists, yet cannot be isomorphic to
`K_t ∨ T(n - k, 2)` by vertex cardinality mismatch. -/
theorem literal_density_graph_refutation
    {n k t : ℕ} (hk : 1 ≤ k) (hn : 400 * k ^ 2 ≤ n) (ht : t ≠ k) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsExtremalGraph n (SimpleGraph.cliqueUnion (fun _ : Fin (k + 1) ↦ 3)) G ∧
      ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin t)).join
        (SimpleGraph.turanGraph (n - k) 2)) := by
  classical
  obtain ⟨G, _, hG⟩ := SimpleGraph.exists_isExtremal_free (V := Fin n)
    (cliqueUnion_succ_ne_bot k)
  have hG' := SimpleGraph.isExtremal_free_iff.mp hG; rw [Fintype.card_fin] at hG'
  refine ⟨G, inferInstance, (isExtremalGraph_iff n _ G).mpr hG', ?_⟩
  rintro ⟨φ⟩; have hcard := φ.card_eq; simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have hkn : k ≤ n := by nlinarith
  omega

/-- The literal universally quantified statement of `Eq. (1)` (`arxiv.tex:64`) with
parameter `t` is false (witnessed at `n = 400, k = 1, t = 0`). -/
theorem literal_density_graph_false :
    ¬ (∀ (n k t : ℕ), 1 ≤ k → 400 * k ^ 2 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        IsExtremalGraph n (SimpleGraph.cliqueUnion (fun _ : Fin (k + 1) ↦ 3)) G ↔
          Nonempty (G ≃g (⊤ : SimpleGraph (Fin t)).join
            (SimpleGraph.turanGraph (n - k) 2))) := by
  intro h
  obtain ⟨G, _, hG_ext, hno⟩ :=
    literal_density_graph_refutation (n := 400) (k := 1) (t := 0) le_rfl (by norm_num) (by decide)
  exact hno ((h 400 1 0 le_rfl (by norm_num) G).mp hG_ext)

end Erdos1962

end Papers.arxiv_2503_05218
