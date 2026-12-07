module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Demianowicz, "Progress in the study
   of the (non)existence of genuinely unextendible product bases", arXiv:2509.26135 (v3),
   https://arxiv.org/abs/2509.26135, DOI: https://doi.org/10.1007/s11128-026-05072-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2509_26135.FourteenQutritEightClass

/-!
# Fourteen-Element Connected 4-Regular Three-Qutrit Candidate LOGs and `\widehat{N}_{11}`

Formalization of Appendix B and Section IV.A.1 (connected 14-vertex 4-regular
candidates) of `arXiv:2509.26135v3` under standard Lean axioms, publicly re-exporting
`FourteenQutritEightClass` (and `FourteenQutritEight`):

1. **`O_3`-free connected 14-vertex 4-regular graphs (Appendix B, Figure 14)**:
   Explicit `FOR(3)` constructions and forced projective equalities for `N_{2359}`, `N_{11743}`,
   `N_{36919}` (with intermediate-value root existence for `x^3 - 3x^2 + x - 2 = 0`),
   `N_{87949}`, `N_{87956}`, and `N_{87957}`.
2. **`HasLocalSpanning 6` eliminations and admissibility**:
   Elimination of `N_{2359}` and `N_{87949}` (`not_hasLocalSpanning_6_graphN2359`,
   `not_hasLocalSpanning_6_graphN87949`), and Fact 1 admissibility (`HasLocalSpanning 6`) for
   the explicit `FOR(3)`s of `N_{11743}`, `N_{36919}`, `N_{87956}`, and `N_{87957}`.
3. **Obstruction `\widehat{N}_{11}` and elimination of `N_{80015}`**:
   Faithful algebraic determinant proof that `\widehat{N}_{11}` admits no `FOR(3)`
   (`not_hasFOR_graphN11Hat_3`), induced subgraph embedding `graphN11Hat_embeds_graphN80015`,
   and `not_hasFOR_graphN80015_3`.

## Main declarations

* `Papers.arxiv_2509_26135.graphN2359`, `Papers.arxiv_2509_26135.not_isFOR_graphN2359_line2953`,
  `Papers.arxiv_2509_26135.hasFOR_graphN2359_3`,
  `Papers.arxiv_2509_26135.not_hasLocalSpanning_6_graphN2359`
* `Papers.arxiv_2509_26135.graphN11743`, `Papers.arxiv_2509_26135.hasFOR_graphN11743_3`,
  `Papers.arxiv_2509_26135.graphN11743_for3_projEq`,
  `Papers.arxiv_2509_26135.exists_for3_graphN11743_hasLocalSpanning_6`
* `Papers.arxiv_2509_26135.graphN36919`, `Papers.arxiv_2509_26135.hasFOR_graphN36919_3`,
  `Papers.arxiv_2509_26135.graphN36919_for3_projEq`,
  `Papers.arxiv_2509_26135.exists_for3_graphN36919_hasLocalSpanning_6`
* `Papers.arxiv_2509_26135.graphN11Hat`, `Papers.arxiv_2509_26135.not_hasFOR_graphN11Hat_3`,
  `Papers.arxiv_2509_26135.graphN80015`, `Papers.arxiv_2509_26135.not_hasFOR_graphN80015_3`
* `Papers.arxiv_2509_26135.graphN87949`,
  `Papers.arxiv_2509_26135.not_hasLocalSpanning_6_graphN87949`
* `Papers.arxiv_2509_26135.graphN87956`, `Papers.arxiv_2509_26135.graphN87956_for3_projEq`,
  `Papers.arxiv_2509_26135.exists_for3_graphN87956_hasLocalSpanning_6`
* `Papers.arxiv_2509_26135.graphN87957`, `Papers.arxiv_2509_26135.graphN87957_for3_projEq`,
  `Papers.arxiv_2509_26135.exists_for3_graphN87957_hasLocalSpanning_6`

## Source correspondence

* Section IV.A.1, Appendix B, Figure 14, and Figure 15 in
  `GUPB-forbidden-induced-arXiv-v2.tex` (`arXiv:2509.26135v3`).

## Formalization Notes

* Appendix B.1, `N_{2359}` (line 2953): `\ket{v_{14}} = \ket{0}+\ket{1}-3\ket{2}` fails
  orthogonality with `\ket{v_{10}}..\ket{v_{13}}`; repaired to `-\ket{0}+\ket{1}-3\ket{2}`
  (`not_isFOR_graphN2359_line2953`, `hasFOR_graphN2359_3`).
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open scoped InnerProductSpace Matrix
open Finset Module SimpleGraph

private def mkFinEmbedding {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (g : Fin m → Fin n) (hinj : Function.Injective g)
    (hrel : ∀ i j, H.Adj (g i) (g j) ↔ G.Adj i j) : G ↪g H := ⟨⟨g, hinj⟩, hrel _ _⟩

private lemma isRegularOfDegree_fin {n r : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : ∀ v : Fin n, (univ.filter fun w ↦ G.Adj v w).card = r) : G.IsRegularOfDegree r :=
  fun v ↦ by rw [degree, neighborFinset_eq_filter]; exact h v

private lemma false_of_projEq_adj_not_adj {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {f : V → QuditSpace d} (hf : IsFaithfulOrthogonalRep G d f) {u v : V}
    (hp : ProjEq (f u) (f v)) (w : V) (huw : G.Adj u w) (hvw : ¬ G.Adj v w) : False := by
  have hm : w ∈ G.neighborSet u := huw; rw [hf.neighborSet_eq_of_projEq hp] at hm; exact hvw hm

private lemma square_projEq_of_diff_nbr {n : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → QuditSpace 3} (hf : IsFaithfulOrthogonalRep G 3 f) (x a y b z : Fin n)
    (hsq : ∀ i j : Fin 4, G.Adj (![x, a, y, b] i) (![x, a, y, b] j) ↔ squareGraph.Adj i j)
    (hinj : Function.Injective ![x, a, y, b]) (hxz : G.Adj x z) (hyz : ¬ G.Adj y z) :
    ProjEq (f a) (f b) :=
  (squareGraph_for3_projEq (hf.comp_embedding (mkFinEmbedding ![x, a, y, b] hinj hsq))).resolve_left
    fun h ↦ false_of_projEq_adj_not_adj hf h z hxz hyz

private lemma diamond_projEq {n : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → QuditSpace 3} (hf : IsFaithfulOrthogonalRep G 3 f) (x a y b : Fin n)
    (hd : ∀ i j : Fin 4, G.Adj (![x, a, y, b] i) (![x, a, y, b] j) ↔ diamondGraph.Adj i j)
    (hinj : Function.Injective ![x, a, y, b]) : ProjEq (f a) (f b) :=
  (diamondGraph_for3_projEq (hf.comp_embedding (mkFinEmbedding ![x, a, y, b] hinj hd))).1

private def dotZ (a b : ℤ × ℤ × ℤ) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

private def crossZ (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

private lemma inner_ket3_int (a b : ℤ × ℤ × ℤ) :
    ⟪ket3 a.1 a.2.1 a.2.2, ket3 b.1 b.2.1 b.2.2⟫_ℂ = (dotZ a b : ℂ) := by
  rw [inner_ket3]
  have hstar (z : ℤ) : star (z : ℂ) = (z : ℂ) := Complex.conj_ofReal z
  simp only [hstar, dotZ]; push_cast; rfl

private lemma isFOR3_of_intVecs {n : ℕ} (G : SimpleGraph (Fin n)) (t : Fin n → ℤ × ℤ × ℤ)
    (hcheck : ∀ i j : Fin n, G.Adj i j ↔ dotZ (t i) (t j) = 0) :
    IsFaithfulOrthogonalRep G 3 (fun i ↦ ket3 (t i).1 (t i).2.1 (t i).2.2) := fun i j ↦ by
  rw [hcheck i j, inner_ket3_int, Int.cast_eq_zero]

private def span6OkList (L : List (ℤ × ℤ × ℤ)) : Bool :=
  L.all fun a ↦
    (L.countP (fun b ↦ crossZ a b == (0, 0, 0)) ≤ 5) &&
    L.all fun b ↦
      let c := crossZ a b
      (c == (0, 0, 0)) || (L.countP (fun d ↦ dotZ c d == 0) ≤ 5)

private lemma span6OkList_col {L : List (ℤ × ℤ × ℤ)} (hok : span6OkList L = true) {a : ℤ × ℤ × ℤ}
    (ha : a ∈ L) : L.countP (fun b ↦ crossZ a b == (0, 0, 0)) ≤ 5 := by
  have h := List.all_eq_true.mp hok a ha
  rw [Bool.and_eq_true] at h
  exact decide_eq_true_eq.mp h.1

private lemma span6OkList_cop {L : List (ℤ × ℤ × ℤ)} (hok : span6OkList L = true)
    {a b : ℤ × ℤ × ℤ} (ha : a ∈ L) (hb : b ∈ L) (hc : crossZ a b ≠ (0, 0, 0)) :
    L.countP (fun d ↦ dotZ (crossZ a b) d == 0) ≤ 5 := by
  have h := List.all_eq_true.mp hok a ha
  rw [Bool.and_eq_true] at h
  have h2 := List.all_eq_true.mp h.2 b hb
  dsimp only at h2
  rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  exact h2.resolve_left hc

private lemma card_filter_le_countP {α : Type*} (t : Fin 14 → α) (S : Finset (Fin 14))
    (p : α → Bool) (hle : (List.ofFn t).countP p ≤ 5) :
    (S.filter fun j : Fin 14 ↦ p (t j)).card ≤ 5 := by
  have hsub : S.filter (fun j : Fin 14 ↦ p (t j)) ⊆
      (List.finRange 14).toFinset.filter (fun j : Fin 14 ↦ p (t j)) := fun j hj ↦ by
    simp [mem_filter.mp hj]
  have h1 : (S.filter fun j : Fin 14 ↦ p (t j)).card ≤
      ((List.finRange 14).filter fun j : Fin 14 ↦ p (t j)).length :=
    (card_le_card hsub).trans (by rw [← List.toFinset_filter]; exact List.toFinset_card_le _)
  have hmap : (List.ofFn t).countP p = ((List.finRange 14).map t).countP p := by
    rw [← List.ofFn_eq_map]
  rw [hmap, List.countP_eq_length_filter, List.filter_map, List.length_map] at hle
  exact h1.trans hle

private lemma span_top_of_three_in_S {S : Finset (Fin 14)} {f : Fin 14 → QuditSpace 3}
    {i₀ i₁ i₂ : Fin 14} (hi₀ : i₀ ∈ S) (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S)
    (hli : LinearIndependent ℂ ![f i₀, f i₁, f i₂]) :
    Submodule.span ℂ (f '' (S : Set (Fin 14))) = ⊤ := by
  let v : Fin 3 → QuditSpace 3 := ![f i₀, f i₁, f i₂]
  have hsub : Set.range v ⊆ f '' (S : Set (Fin 14)) := by
    rintro _ ⟨m, rfl⟩
    fin_cases m
    · exact ⟨i₀, mem_coe.mpr hi₀, rfl⟩
    · exact ⟨i₁, mem_coe.mpr hi₁, rfl⟩
    · exact ⟨i₂, mem_coe.mpr hi₂, rfl⟩
  have hle := Submodule.finrank_mono (R := ℂ) (Submodule.span_mono hsub)
  rw [finrank_span_eq_card hli, Fintype.card_fin] at hle
  have htop := Submodule.finrank_le (Submodule.span ℂ (f '' (S : Set (Fin 14))))
  have hdim : Module.finrank ℂ (QuditSpace 3) = 3 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  exact Submodule.eq_top_of_finrank_eq (by omega)

private lemma hasLocalSpanning_6_of_intVecs (t : Fin 14 → ℤ × ℤ × ℤ)
    (hok : span6OkList (List.ofFn t) = true) :
    HasLocalSpanning 6 (fun i ↦ ket3 (t i).1 (t i).2.1 (t i).2.2) := by
  intro S hS
  let f : Fin 14 → QuditSpace 3 := fun i ↦ ket3 (t i).1 (t i).2.1 (t i).2.2
  change Submodule.span ℂ (f '' (S : Set (Fin 14))) = ⊤
  have hmemL (i : Fin 14) : t i ∈ List.ofFn t := List.mem_ofFn.mpr ⟨i, rfl⟩
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (by omega : 0 < S.card)
  have hex₁ : ∃ i₁ ∈ S, crossZ (t i₀) (t i₁) ≠ (0, 0, 0) := by
    by_contra hnone; push Not at hnone
    have hEq : S.filter (fun j : Fin 14 ↦ crossZ (t i₀) (t j) == (0, 0, 0)) = S :=
      filter_true_of_mem fun j hj ↦ beq_iff_eq.mpr (hnone j hj)
    have h5 := card_filter_le_countP t S (fun b ↦ crossZ (t i₀) b == (0, 0, 0))
      (span6OkList_col hok (hmemL i₀))
    rw [hEq, hS] at h5; omega
  obtain ⟨i₁, hi₁, hcross⟩ := hex₁
  have hex₂ : ∃ i₂ ∈ S, dotZ (crossZ (t i₀) (t i₁)) (t i₂) ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hEq : S.filter (fun k : Fin 14 ↦ dotZ (crossZ (t i₀) (t i₁)) (t k) == 0) = S :=
      filter_true_of_mem fun k hk ↦ beq_iff_eq.mpr (hnone k hk)
    have h5 := card_filter_le_countP t S (fun d ↦ dotZ (crossZ (t i₀) (t i₁)) d == 0)
      (span6OkList_cop hok (hmemL i₀) (hmemL i₁) hcross)
    rw [hEq, hS] at h5; omega
  obtain ⟨i₂, hi₂, hdet⟩ := hex₂
  let v : Fin 3 → QuditSpace 3 := ![f i₀, f i₁, f i₂]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_three] at hc
    have hkill : ∀ w : ℤ × ℤ × ℤ, c 0 * (dotZ w (t i₀) : ℂ) + c 1 * (dotZ w (t i₁) : ℂ) +
        c 2 * (dotZ w (t i₂) : ℂ) = 0 := fun w ↦ by
      have h0 : ⟪ket3 w.1 w.2.1 w.2.2, c 0 • v 0 + c 1 • v 1 + c 2 • v 2⟫_ℂ = 0 := by
        rw [hc, inner_zero_right]
      have hv0 : v 0 = f i₀ := rfl
      have hv1 : v 1 = f i₁ := rfl
      have hv2 : v 2 = f i₂ := rfl
      rw [hv0, hv1, hv2, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_ket3_int, inner_ket3_int, inner_ket3_int] at h0
      exact h0
    have hdetC : (dotZ (crossZ (t i₀) (t i₁)) (t i₂) : ℂ) ≠ 0 := by exact_mod_cast hdet
    have hc0 : c 0 = 0 := by
      have h := hkill (crossZ (t i₁) (t i₂))
      have hd1 : dotZ (crossZ (t i₁) (t i₂)) (t i₁) = 0 := by simp [dotZ, crossZ]; ring
      have hd2 : dotZ (crossZ (t i₁) (t i₂)) (t i₂) = 0 := by simp [dotZ, crossZ]; ring
      have hd0 : dotZ (crossZ (t i₁) (t i₂)) (t i₀) = dotZ (crossZ (t i₀) (t i₁)) (t i₂) := by
        simp [dotZ, crossZ]; ring
      rw [hd1, hd2, hd0] at h; simp only [Int.cast_zero, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hdetC
    have hc1 : c 1 = 0 := by
      have h := hkill (crossZ (t i₂) (t i₀))
      have hd0 : dotZ (crossZ (t i₂) (t i₀)) (t i₀) = 0 := by simp [dotZ, crossZ]; ring
      have hd2 : dotZ (crossZ (t i₂) (t i₀)) (t i₂) = 0 := by simp [dotZ, crossZ]; ring
      have hd1 : dotZ (crossZ (t i₂) (t i₀)) (t i₁) = dotZ (crossZ (t i₀) (t i₁)) (t i₂) := by
        simp [dotZ, crossZ]; ring
      rw [hd0, hd2, hd1] at h
      simp only [Int.cast_zero, mul_zero, zero_add, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hdetC
    have hc2 : c 2 = 0 := by
      have h := hkill (crossZ (t i₀) (t i₁))
      have hd0 : dotZ (crossZ (t i₀) (t i₁)) (t i₀) = 0 := by simp [dotZ, crossZ]; ring
      have hd1 : dotZ (crossZ (t i₀) (t i₁)) (t i₁) = 0 := by simp [dotZ, crossZ]; ring
      rw [hd0, hd1] at h
      simp only [Int.cast_zero, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right hdetC
    intro m; fin_cases m <;> assumption
  exact span_top_of_three_in_S hi₀ hi₁ hi₂ hli

private lemma not_hasLocalSpanning_6_of_two_proj_sets {V : Type*} {f : V → QuditSpace 3}
    {S : Finset V} (hS : S.card = 6) {u v : V}
    (hmem : ∀ x ∈ S, ProjEq (f x) (f u) ∨ ProjEq (f x) (f v)) : ¬ HasLocalSpanning 6 f := by
  intro hspan; have htop := hspan S hS
  let g : Fin 2 → QuditSpace 3 := ![f u, f v]; let W := Submodule.span ℂ (Set.range g)
  have hle : Submodule.span ℂ (f '' (S : Set V)) ≤ W := Submodule.span_le.mpr fun _ ⟨x, hx, he⟩ ↦
    he ▸ (hmem x hx).elim
      (fun ⟨c, _, hc⟩ ↦ hc ▸ W.smul_mem c (Submodule.subset_span ⟨0, rfl⟩))
      (fun ⟨c, _, hc⟩ ↦ hc ▸ W.smul_mem c (Submodule.subset_span ⟨1, rfl⟩))
  rw [htop, top_le_iff] at hle
  have hfinW : finrank ℂ W ≤ 2 := by simpa [W, Set.finrank] using finrank_range_le_card g
  rw [hle, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at hfinW; omega

private lemma not_hasLocalSpanning_6_two_triples {V : Type*} [DecidableEq V]
    {f : V → QuditSpace 3} {a₀ a₁ a₂ b₀ b₁ b₂ : V}
    (hcard : ({a₀, a₁, a₂, b₀, b₁, b₂} : Finset V).card = 6)
    (ha01 : ProjEq (f a₀) (f a₁)) (ha12 : ProjEq (f a₁) (f a₂))
    (hb01 : ProjEq (f b₀) (f b₁)) (hb12 : ProjEq (f b₁) (f b₂)) : ¬ HasLocalSpanning 6 f :=
  not_hasLocalSpanning_6_of_two_proj_sets hcard (u := a₀) (v := b₀) fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (ProjEq.refl _)
    · exact Or.inl ha01.symm
    · exact Or.inl (ha01.trans ha12).symm
    · exact Or.inr (ProjEq.refl _)
    · exact Or.inr hb01.symm
    · exact Or.inr (hb01.trans hb12).symm

private lemma mem_orth_span_set {d : ℕ} {s : Set (QuditSpace d)} {v : QuditSpace d}
    (h : ∀ u ∈ s, ⟪u, v⟫_ℂ = 0) : v ∈ (Submodule.span ℂ s)ᗮ :=
  (Submodule.mem_orthogonal _ _).mpr fun _ hu ↦ Submodule.span_induction (fun x hx ↦ h x hx)
    (by simp) (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu

/-! ### 1. Seven Connected 14-Vertex 4-Regular `O_3`-Free Graphs (Appendix B) -/

/-- The connected 14-vertex 4-regular graph `N_{2359}` (Figure 14, top-left). -/
abbrev graphN2359 : SimpleGraph (Fin 14) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,5),(2,6),(3,5),(3,6),
    (4,5),(4,6),(5,7),(6,8),(7,9),(7,10),(7,11),(8,9),(8,10),(8,11),(9,12),(9,13),(10,12),
    (10,13),(11,12),(11,13),(12,13)].any fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i))
      (by decide) (by decide)

/-- The graph `graphN2359` is 4-regular. -/
theorem isRegularOfDegree_graphN2359 : graphN2359.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin (by decide)

/-- Errata counterexample for `N_{2359}` (Appendix B.1, line 2953): assigning `ket3 1 1 (-3)` at
`v_{14}` (`13`) fails orthogonality with `v_{10}, v_{11}, v_{12}, v_{13}`. -/
theorem not_isFOR_graphN2359_line2953 :
    let f : Fin 14 → QuditSpace 3 :=
      ![ket3 1 0 0, ket3 0 1 0, ket3 0 0 1, ket3 0 0 1, ket3 0 0 1, ket3 1 2 0, ket3 1 (-1) 0,
        ket3 2 (-1) 4, ket3 1 1 (-1), ket3 1 (-2) (-1), ket3 1 (-2) (-1), ket3 1 (-2) (-1),
        ket3 7 4 (-1), ket3 1 1 (-3)]
    ¬ IsFaithfulOrthogonalRep graphN2359 3 f := by
  intro f hf
  have h0 : ⟪f 12, f 13⟫_ℂ = 0 := (hf 12 13).mp (by decide)
  simp [f] at h0; norm_num at h0

/-- Repaired `FOR(3)` of `graphN2359` using `ket3 (-1) 1 (-3)` at `v_{14}` (`13`). -/
theorem hasFOR_graphN2359_3 : HasFOR graphN2359 3 :=
  ⟨_, isFOR3_of_intVecs graphN2359
    ![(1,0,0), (0,1,0), (0,0,1), (0,0,1), (0,0,1), (1,2,0), (1,-1,0), (2,-1,4),
      (1,1,-1), (1,-2,-1), (1,-2,-1), (1,-2,-1), (7,4,-1), (-1,1,-3)] (by decide)⟩

/-- In any `FOR(3)` of `graphN2359`, `{2,3,4}` and `{9,10,11}` are projectively equal. -/
theorem graphN2359_for3_projEq {f : Fin 14 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep graphN2359 3 f) :
    (ProjEq (f 2) (f 3) ∧ ProjEq (f 3) (f 4)) ∧ (ProjEq (f 9) (f 10) ∧ ProjEq (f 10) (f 11)) :=
  ⟨⟨diamond_projEq hf 0 2 1 3 (by decide) (by decide),
    diamond_projEq hf 0 3 1 4 (by decide) (by decide)⟩,
   ⟨square_projEq_of_diff_nbr hf 7 9 8 10 5 (by decide) (by decide) (by decide) (by decide),
    square_projEq_of_diff_nbr hf 7 10 8 11 5 (by decide) (by decide) (by decide) (by decide)⟩⟩

/-- No `FOR(3)` of `graphN2359` satisfies `HasLocalSpanning 6`. -/
theorem not_hasLocalSpanning_6_graphN2359 {f : Fin 14 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep graphN2359 3 f) : ¬ HasLocalSpanning 6 f :=
  let ⟨⟨h23, h34⟩, ⟨h910, h1011⟩⟩ := graphN2359_for3_projEq hf
  not_hasLocalSpanning_6_two_triples (a₀ := 2) (a₁ := 3) (a₂ := 4)
    (b₀ := 9) (b₁ := 10) (b₂ := 11) (by decide) h23 h34 h910 h1011

/-- The connected 14-vertex 4-regular graph `N_{11743}` (Figure 14, top-middle). -/
abbrev graphN11743 : SimpleGraph (Fin 14) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(2,6),(3,4),(3,6),
    (4,5),(5,7),(5,8),(6,9),(6,10),(7,11),(7,12),(7,13),(8,11),(8,12),(8,13),(9,11),(9,12),
    (9,13),(10,11),(10,12),(10,13)].any fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i))
      (by decide) (by decide)

/-- The graph `graphN11743` is 4-regular. -/
theorem isRegularOfDegree_graphN11743 : graphN11743.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin (by decide)

/-- Integer coordinates for the Appendix B.2 `FOR(3)` of `graphN11743`. -/
def graphN11743Vecs : Fin 14 → ℤ × ℤ × ℤ :=
  ![(1,0,0), (0,1,0), (0,0,1), (0,0,1), (0,1,0), (1,0,1), (1,1,0), (1,2,-1),
    (1,2,-1), (1,-1,1), (1,-1,1), (1,-2,-3), (1,-2,-3), (1,-2,-3)]

/-- The graph `graphN11743` admits a `FOR(3)`. -/
theorem hasFOR_graphN11743_3 : HasFOR graphN11743 3 :=
  ⟨_, isFOR3_of_intVecs graphN11743 graphN11743Vecs (by decide)⟩

/-- The Appendix B.2 `FOR(3)` of `graphN11743` satisfies `HasLocalSpanning 6`. -/
theorem hasLocalSpanning_6_graphN11743 :
    HasLocalSpanning 6
      (fun i ↦ ket3 (graphN11743Vecs i).1 (graphN11743Vecs i).2.1
        (graphN11743Vecs i).2.2) :=
  hasLocalSpanning_6_of_intVecs graphN11743Vecs (by decide)

/-- The graph `graphN11743` admits a `FOR(3)` satisfying `HasLocalSpanning 6` (admissible under
Fact 1). -/
theorem exists_for3_graphN11743_hasLocalSpanning_6 :
    ∃ f : Fin 14 → QuditSpace 3,
      IsFaithfulOrthogonalRep graphN11743 3 f ∧ HasLocalSpanning 6 f :=
  ⟨_, isFOR3_of_intVecs graphN11743 graphN11743Vecs (by decide), hasLocalSpanning_6_graphN11743⟩

/-- In any `FOR(3)` of `graphN11743`, vertices `{1,4}`, `{2,3}`, `{7,8}`, `{9,10}`, and
`{11,12,13}` are projectively equal. -/
theorem graphN11743_for3_projEq {f : Fin 14 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep graphN11743 3 f) :
    ProjEq (f 1) (f 4) ∧ ProjEq (f 2) (f 3) ∧ ProjEq (f 7) (f 8) ∧
      ProjEq (f 9) (f 10) ∧ ProjEq (f 11) (f 12) ∧ ProjEq (f 12) (f 13) :=
  ⟨diamond_projEq hf 0 1 2 4 (by decide) (by decide),
   diamond_projEq hf 0 2 1 3 (by decide) (by decide),
   square_projEq_of_diff_nbr hf 5 7 13 8 1 (by decide) (by decide) (by decide) (by decide),
   square_projEq_of_diff_nbr hf 6 9 13 10 2 (by decide) (by decide) (by decide) (by decide),
   (square_projEq_of_diff_nbr hf 8 11 10 13 5 (by decide) (by decide) (by decide)
     (by decide)).trans (square_projEq_of_diff_nbr hf 7 12 9 13 5 (by decide) (by decide)
       (by decide) (by decide)).symm,
   square_projEq_of_diff_nbr hf 7 12 9 13 5 (by decide) (by decide) (by decide) (by decide)⟩

/-- The connected 14-vertex 4-regular graph `N_{36919}` (Figure 14, top-right). -/
abbrev graphN36919 : SimpleGraph (Fin 14) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,6),(2,7),(3,6),(3,7),
    (4,8),(4,9),(4,10),(5,8),(5,9),(5,11),(6,12),(6,13),(7,12),(7,13),(8,10),(8,11),(9,10),
    (9,11),(10,12),(11,13),(12,13)].any fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i))
      (by decide) (by decide)

/-- The graph `graphN36919` is 4-regular. -/
theorem isRegularOfDegree_graphN36919 : graphN36919.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin (by decide)

private def evalPoly2 (p : ℤ × ℤ × ℤ) (x : ℝ) : ℝ :=
  (p.1 : ℝ) + (p.2.1 : ℝ) * x + (p.2.2 : ℝ) * x ^ 2

private def addPoly2 (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

private def subPoly2 (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

private def mulRed (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let t := a.2.1 * b.2.2 + a.2.2 * b.2.1; let q := a.2.2 * b.2.2
  (a.1 * b.1 + 2 * t + 6 * q, a.1 * b.2.1 + a.2.1 * b.1 - t - q,
   a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1 + 3 * t + 8 * q)

private def dotRed (u v : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) : ℤ × ℤ × ℤ :=
  addPoly2 (mulRed u.1 v.1) (addPoly2 (mulRed u.2.1 v.2.1) (mulRed u.2.2 v.2.2))

private def crossRed (u v : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :
    (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
  (subPoly2 (mulRed u.2.1 v.2.2) (mulRed u.2.2 v.2.1),
   subPoly2 (mulRed u.2.2 v.1) (mulRed u.1 v.2.2),
   subPoly2 (mulRed u.1 v.2.1) (mulRed u.2.1 v.1))

private def loPoly2 (p : ℤ × ℤ × ℤ) : ℤ :=
  10000 * p.1 + (if 0 ≤ p.2.1 then 28900 * p.2.1 else 29000 * p.2.1) +
    (if 0 ≤ p.2.2 then 83521 * p.2.2 else 84100 * p.2.2)

private def hiPoly2 (p : ℤ × ℤ × ℤ) : ℤ :=
  10000 * p.1 + (if 0 ≤ p.2.1 then 29000 * p.2.1 else 28900 * p.2.1) +
    (if 0 ≤ p.2.2 then 84100 * p.2.2 else 83521 * p.2.2)

private def detOkPoly (a b c : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) : Bool :=
  let d := dotRed (crossRed a b) c
  decide (0 < loPoly2 d ∨ hiPoly2 d < 0)

private def span6OkPolyList
    (L : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) : Bool :=
  L.all fun a ↦
    L.countP (fun b ↦ !(L.countP (fun c ↦ !detOkPoly a b c) ≤ 5)) ≤ 5

private def dotR (a b : ℝ × ℝ × ℝ) : ℝ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

private def crossR (a b : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

private def evalTriple (u : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) (x : ℝ) : ℝ × ℝ × ℝ :=
  (evalPoly2 u.1 x, evalPoly2 u.2.1 x, evalPoly2 u.2.2 x)

private lemma evalPoly2_addPoly2 (a b : ℤ × ℤ × ℤ) (x : ℝ) :
    evalPoly2 (addPoly2 a b) x = evalPoly2 a x + evalPoly2 b x := by
  simp only [evalPoly2, addPoly2]; push_cast; ring

private lemma evalPoly2_subPoly2 (a b : ℤ × ℤ × ℤ) (x : ℝ) :
    evalPoly2 (subPoly2 a b) x = evalPoly2 a x - evalPoly2 b x := by
  simp only [evalPoly2, subPoly2]; push_cast; ring

private lemma evalPoly2_mulRed (a b : ℤ × ℤ × ℤ) {x : ℝ} (hx : x ^ 3 - 3 * x ^ 2 + x - 2 = 0) :
    evalPoly2 (mulRed a b) x = evalPoly2 a x * evalPoly2 b x := by
  simp only [evalPoly2, mulRed]; push_cast
  linear_combination (-(a.2.1 * b.2.2 + a.2.2 * b.2.1 : ℝ) - (a.2.2 * b.2.2 : ℝ) * (x + 3)) * hx

private lemma evalPoly2_dotRed (u v : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) {x : ℝ}
    (hx : x ^ 3 - 3 * x ^ 2 + x - 2 = 0) :
    evalPoly2 (dotRed u v) x = dotR (evalTriple u x) (evalTriple v x) := by
  simp only [dotRed, dotR, evalTriple, evalPoly2_addPoly2, evalPoly2_mulRed _ _ hx]; ring

private lemma evalTriple_crossRed (u v : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) {x : ℝ}
    (hx : x ^ 3 - 3 * x ^ 2 + x - 2 = 0) :
    evalTriple (crossRed u v) x = crossR (evalTriple u x) (evalTriple v x) := by
  simp only [evalTriple, crossRed, crossR, evalPoly2_subPoly2, evalPoly2_mulRed _ _ hx]

private lemma int_mul_bounds {a b y : ℝ} (hy1 : a ≤ y) (hy2 : y ≤ b) (c : ℤ) :
    ((if 0 ≤ c then a * (c : ℝ) else b * (c : ℝ)) ≤ (c : ℝ) * y) ∧
      ((c : ℝ) * y ≤ if 0 ≤ c then b * (c : ℝ) else a * (c : ℝ)) := by
  split_ifs with hc
  · have h0 : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    exact ⟨by nlinarith, by nlinarith⟩
  · have h0 : (c : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_not_le hc
    exact ⟨by nlinarith, by nlinarith⟩

private lemma evalPoly2_ne_zero_of_interval (p : ℤ × ℤ × ℤ) {x : ℝ}
    (hxlo : (289 : ℝ) / 100 ≤ x) (hxhi : x ≤ (290 : ℝ) / 100)
    (hsep : 0 < loPoly2 p ∨ hiPoly2 p < 0) : evalPoly2 p x ≠ 0 := by
  have hx2l : (83521 : ℝ) / 10000 ≤ x ^ 2 := by nlinarith
  have hx2h : x ^ 2 ≤ (84100 : ℝ) / 10000 := by nlinarith
  have b1 := int_mul_bounds (a := 28900) (b := 29000) (y := 10000 * x)
    (by linarith) (by linarith) p.2.1
  have b2 := int_mul_bounds (a := 83521) (b := 84100) (y := 10000 * x ^ 2)
    (by linarith) (by linarith) p.2.2
  rcases hsep with hpos | hneg
  · have hp : (0 : ℝ) < (loPoly2 p : ℝ) := by exact_mod_cast hpos
    have hlo : (loPoly2 p : ℝ) ≤ 10000 * evalPoly2 p x := by
      simp only [loPoly2, evalPoly2]; push_cast
      linarith [b1.1, b2.1]
    linarith
  · have hn : (hiPoly2 p : ℝ) < 0 := by exact_mod_cast hneg
    have hhi : 10000 * evalPoly2 p x ≤ (hiPoly2 p : ℝ) := by
      simp only [hiPoly2, evalPoly2]; push_cast
      linarith [b1.2, b2.2]
    linarith

private lemma hasLocalSpanning_6_of_polyVecs
    (t : Fin 14 → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) {x : ℝ}
    (hx : x ^ 3 - 3 * x ^ 2 + x - 2 = 0)
    (hxlo : (289 : ℝ) / 100 ≤ x) (hxhi : x ≤ (290 : ℝ) / 100)
    (hok : span6OkPolyList (List.ofFn t) = true) :
    HasLocalSpanning 6 fun i ↦
      ket3 ((evalPoly2 (t i).1 x : ℝ) : ℂ) ((evalPoly2 (t i).2.1 x : ℝ) : ℂ)
        ((evalPoly2 (t i).2.2 x : ℝ) : ℂ) := by
  intro S hS
  let f : Fin 14 → QuditSpace 3 := fun i ↦
    ket3 ((evalPoly2 (t i).1 x : ℝ) : ℂ) ((evalPoly2 (t i).2.1 x : ℝ) : ℂ)
      ((evalPoly2 (t i).2.2 x : ℝ) : ℂ)
  change Submodule.span ℂ (f '' (S : Set (Fin 14))) = ⊤
  have hmemL (i : Fin 14) : t i ∈ List.ofFn t := List.mem_ofFn.mpr ⟨i, rfl⟩
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (by omega : 0 < S.card)
  let badB (a b : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) : Bool :=
    !decide ((List.ofFn t).countP (fun c ↦ !detOkPoly a b c) ≤ 5)
  have hcol : (List.ofFn t).countP (badB (t i₀)) ≤ 5 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp hok (t i₀) (hmemL i₀))
  have hex₁ : ∃ i₁ ∈ S, (List.ofFn t).countP (fun c ↦ !detOkPoly (t i₀) (t i₁) c) ≤ 5 := by
    by_contra hnone; push Not at hnone
    have hEq : S.filter (fun j : Fin 14 ↦ badB (t i₀) (t j)) = S :=
      filter_true_of_mem fun j hj ↦ by
        dsimp only [badB]
        rw [Bool.not_eq_true', decide_eq_false_iff_not]
        exact Nat.not_le.mpr (hnone j hj)
    have h5 := card_filter_le_countP t S (badB (t i₀)) hcol
    rw [hEq, hS] at h5; omega
  obtain ⟨i₁, hi₁, hbad₁⟩ := hex₁
  have hex₂ : ∃ i₂ ∈ S, detOkPoly (t i₀) (t i₁) (t i₂) = true := by
    by_contra hnone; push Not at hnone
    have hEq : S.filter (fun k : Fin 14 ↦ !detOkPoly (t i₀) (t i₁) (t k)) = S :=
      filter_true_of_mem fun k hk ↦ by simp [Bool.eq_false_iff.mpr (hnone k hk)]
    have h5 := card_filter_le_countP t S (fun c ↦ !detOkPoly (t i₀) (t i₁) c) hbad₁
    rw [hEq, hS] at h5; omega
  obtain ⟨i₂, hi₂, hdetOk⟩ := hex₂
  have hdetR :
      dotR (crossR (evalTriple (t i₀) x) (evalTriple (t i₁) x)) (evalTriple (t i₂) x) ≠ 0 := by
    rw [← evalTriple_crossRed _ _ hx, ← evalPoly2_dotRed _ _ hx]
    exact evalPoly2_ne_zero_of_interval _ hxlo hxhi (decide_eq_true_eq.mp hdetOk)
  let v : Fin 3 → QuditSpace 3 := ![f i₀, f i₁, f i₂]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_three] at hc
    have hkill : ∀ w : ℝ × ℝ × ℝ,
        c 0 * (dotR w (evalTriple (t i₀) x) : ℂ) +
        c 1 * (dotR w (evalTriple (t i₁) x) : ℂ) +
        c 2 * (dotR w (evalTriple (t i₂) x) : ℂ) = 0 := fun w ↦ by
      have h0 : ⟪ket3 (w.1 : ℂ) (w.2.1 : ℂ) (w.2.2 : ℂ),
          c 0 • v 0 + c 1 • v 1 + c 2 • v 2⟫_ℂ = 0 := by rw [hc, inner_zero_right]
      have hid (j : Fin 14) : ⟪ket3 (w.1 : ℂ) (w.2.1 : ℂ) (w.2.2 : ℂ), f j⟫_ℂ =
          (dotR w (evalTriple (t j) x) : ℂ) := by
        simp only [f, inner_ket3, dotR, evalTriple]
        have hstar (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
        simp only [hstar]; push_cast; rfl
      have hv0 : v 0 = f i₀ := rfl
      have hv1 : v 1 = f i₁ := rfl
      have hv2 : v 2 = f i₂ := rfl
      rw [hv0, hv1, hv2, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, hid i₀, hid i₁, hid i₂] at h0
      exact h0
    have hdetC :
        (dotR (crossR (evalTriple (t i₀) x) (evalTriple (t i₁) x))
          (evalTriple (t i₂) x) : ℂ) ≠ 0 :=
      by exact_mod_cast hdetR
    have hc0 : c 0 = 0 := by
      have h := hkill (crossR (evalTriple (t i₁) x) (evalTriple (t i₂) x))
      have hd1 : dotR (crossR (evalTriple (t i₁) x) (evalTriple (t i₂) x))
          (evalTriple (t i₁) x) = 0 := by simp [dotR, crossR]; ring
      have hd2 : dotR (crossR (evalTriple (t i₁) x) (evalTriple (t i₂) x))
          (evalTriple (t i₂) x) = 0 := by simp [dotR, crossR]; ring
      have hd0 : dotR (crossR (evalTriple (t i₁) x) (evalTriple (t i₂) x))
          (evalTriple (t i₀) x) =
          dotR (crossR (evalTriple (t i₀) x) (evalTriple (t i₁) x))
            (evalTriple (t i₂) x) := by simp [dotR, crossR]; ring
      rw [hd1, hd2, hd0] at h; simp only [Complex.ofReal_zero, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hdetC
    have hc1 : c 1 = 0 := by
      have h := hkill (crossR (evalTriple (t i₂) x) (evalTriple (t i₀) x))
      have hd0 : dotR (crossR (evalTriple (t i₂) x) (evalTriple (t i₀) x))
          (evalTriple (t i₀) x) = 0 := by simp [dotR, crossR]; ring
      have hd2 : dotR (crossR (evalTriple (t i₂) x) (evalTriple (t i₀) x))
          (evalTriple (t i₂) x) = 0 := by simp [dotR, crossR]; ring
      have hd1 : dotR (crossR (evalTriple (t i₂) x) (evalTriple (t i₀) x))
          (evalTriple (t i₁) x) =
          dotR (crossR (evalTriple (t i₀) x) (evalTriple (t i₁) x))
            (evalTriple (t i₂) x) := by simp [dotR, crossR]; ring
      rw [hd0, hd2, hd1] at h
      simp only [Complex.ofReal_zero, mul_zero, zero_add, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hdetC
    have hc2 : c 2 = 0 := by
      have h := hkill (crossR (evalTriple (t i₀) x) (evalTriple (t i₁) x))
      have hd0 : dotR (crossR (evalTriple (t i₀) x) (evalTriple (t i₁) x))
          (evalTriple (t i₀) x) = 0 := by simp [dotR, crossR]; ring
      have hd1 : dotR (crossR (evalTriple (t i₀) x) (evalTriple (t i₁) x))
          (evalTriple (t i₁) x) = 0 := by simp [dotR, crossR]; ring
      rw [hd0, hd1] at h; simp only [Complex.ofReal_zero, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right hdetC
    intro m; fin_cases m <;> assumption
  exact span_top_of_three_in_S hi₀ hi₁ hi₂ hli

/-- Polynomial `FOR(3)` coefficients for `graphN36919` over `ℝ[x]/(x^3 - 3x^2 + x - 2)`. -/
def graphN36919PolyVecs : Fin 14 → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
  ![((1,0,0),(0,0,0),(0,0,0)), ((0,0,0),(1,0,0),(0,0,0)), ((0,0,0),(0,0,0),(1,0,0)),
    ((0,0,0),(0,0,0),(1,0,0)), ((0,0,0),(1,0,0),(0,-1,0)), ((1,0,0),(0,0,0),(-1,0,0)),
    ((1,0,0),(-1,0,0),(0,0,0)), ((1,0,0),(-1,0,0),(0,0,0)), ((1,0,0),(0,1,0),(1,0,0)),
    ((1,0,0),(0,1,0),(1,0,0)), ((1,0,1),(0,-1,0),(-1,0,0)), ((0,1,0),(-2,0,0),(0,1,0)),
    ((-2,1,0),(-2,1,0),(0,2,0)), ((0,1,0),(0,1,0),(2,-1,0))]

/-- The cubic `x^3 - 3x^2 + x - 2 = 0` has a real root in `[2.89, 2.90]` by the Intermediate
Value Theorem, yielding an explicit `FOR(3)` for `graphN36919` satisfying `HasLocalSpanning 6`. -/
theorem exists_for3_graphN36919_hasLocalSpanning_6 :
    ∃ f : Fin 14 → QuditSpace 3,
      IsFaithfulOrthogonalRep graphN36919 3 f ∧ HasLocalSpanning 6 f := by
  let g : ℝ → ℝ := fun x ↦ x ^ 3 - 3 * x ^ 2 + x - 2
  have hcont : ContinuousOn g (Set.Icc (289 / 100 : ℝ) (290 / 100)) :=
    (by fun_prop : Continuous g).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (g (289 / 100)) (g (290 / 100)) := by
    constructor <;> norm_num [g]
  obtain ⟨x, ⟨hxlo, hxhi⟩, hx⟩ :=
    intermediate_value_Icc (by norm_num : (289 / 100 : ℝ) ≤ 290 / 100) hcont hmem
  dsimp only [g] at hx
  have hcheck : ∀ i j : Fin 14,
      if graphN36919.Adj i j then dotRed (graphN36919PolyVecs i) (graphN36919PolyVecs j) = (0, 0, 0)
      else 0 < loPoly2 (dotRed (graphN36919PolyVecs i) (graphN36919PolyVecs j)) ∨
        hiPoly2 (dotRed (graphN36919PolyVecs i) (graphN36919PolyVecs j)) < 0 := by decide
  let f : Fin 14 → QuditSpace 3 := fun i ↦
    ket3 ((evalPoly2 (graphN36919PolyVecs i).1 x : ℝ) : ℂ)
      ((evalPoly2 (graphN36919PolyVecs i).2.1 x : ℝ) : ℂ)
      ((evalPoly2 (graphN36919PolyVecs i).2.2 x : ℝ) : ℂ)
  refine ⟨f, fun i j ↦ ?_, hasLocalSpanning_6_of_polyVecs graphN36919PolyVecs hx hxlo hxhi
    (by decide)⟩
  have hdot :
      ⟪f i, f j⟫_ℂ =
        ((evalPoly2 (dotRed (graphN36919PolyVecs i) (graphN36919PolyVecs j)) x : ℝ) : ℂ) := by
    simp only [f, inner_ket3, dotRed]
    rw [evalPoly2_addPoly2, evalPoly2_addPoly2,
      evalPoly2_mulRed _ _ hx, evalPoly2_mulRed _ _ hx, evalPoly2_mulRed _ _ hx]
    have hstar (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    simp only [hstar]; push_cast; ring
  rw [hdot]; have hc := hcheck i j
  by_cases hadj : graphN36919.Adj i j
  · simp only [hadj, ite_true] at hc; simp only [hadj, true_iff]; rw [hc]; simp [evalPoly2]
  · simp only [hadj, ite_false] at hc; simp only [hadj, false_iff]
    exact_mod_cast
      evalPoly2_ne_zero_of_interval (dotRed (graphN36919PolyVecs i) (graphN36919PolyVecs j))
        hxlo hxhi hc

/-- The graph `graphN36919` admits a `FOR(3)`. -/
theorem hasFOR_graphN36919_3 : HasFOR graphN36919 3 :=
  let ⟨f, hf, _⟩ := exists_for3_graphN36919_hasLocalSpanning_6; ⟨f, hf⟩

/-- In any `FOR(3)` of `graphN36919`, vertices `{2,3}`, `{6,7}`, and `{8,9}` are `ProjEq`. -/
theorem graphN36919_for3_projEq {f : Fin 14 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep graphN36919 3 f) :
    ProjEq (f 2) (f 3) ∧ ProjEq (f 6) (f 7) ∧ ProjEq (f 8) (f 9) :=
  ⟨diamond_projEq hf 0 2 1 3 (by decide) (by decide),
   square_projEq_of_diff_nbr hf 2 6 12 7 1 (by decide) (by decide) (by decide) (by decide),
   square_projEq_of_diff_nbr hf 4 8 5 9 0 (by decide) (by decide) (by decide) (by decide)⟩

/-- The 11-vertex forbidden induced subgraph `\widehat{N}_{11}` (Figure 15). -/
abbrev graphN11Hat : SimpleGraph (Fin 11) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(1,2),(0,3),(0,4),(3,4),(1,5),(1,6),(5,6),(2,7),(2,8),
    (7,8),(3,9),(5,9),(7,9),(4,10),(6,10),(8,10)].any
      fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

/-- The connected 14-vertex 4-regular graph `N_{80015}` (Figure 14, bottom-left). -/
abbrev graphN80015 : SimpleGraph (Fin 14) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(3,9),
    (3,10),(4,11),(4,12),(5,6),(5,9),(5,10),(6,11),(6,12),(7,8),(7,9),(7,10),(8,11),(8,12),
    (9,13),(10,13),(11,13),(12,13)].any
      fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

/-- The graph `graphN80015` is 4-regular. -/
theorem isRegularOfDegree_graphN80015 : graphN80015.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin (by decide)

/-- Faithful algebraic determinant proof that `\widehat{N}_{11}` admits no `FOR(3)`
(Appendix B.4, lines 3060–3087). -/
theorem not_hasFOR_graphN11Hat_3 : ¬ HasFOR graphN11Hat 3 := by
  rintro ⟨f, hf⟩
  let e : Fin 3 → QuditSpace 3 := fun k ↦ (‖f (k.castAdd 8)‖ : ℂ)⁻¹ • f (k.castAdd 8)
  have hn (k : Fin 3) : (‖f (k.castAdd 8)‖ : ℂ) ≠ 0 := by simp [hf.ne_zero (k.castAdd 8)]
  have he : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]; intro k l; by_cases hkl : k = l
    · subst hkl
      simp only [ite_true, e, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
      rw [inner_self_eq_norm_sq_to_K]; field_simp [hn k]; norm_cast
    · have horth : ⟪f (k.castAdd 8), f (l.castAdd 8)⟫_ℂ = 0 := (hf _ _).mp (by
        fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | decide)
      simp only [hkl, ite_false, e, inner_smul_left, inner_smul_right, horth, mul_zero]
  have hsp : Submodule.span ℂ (Set.range e) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card he.linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace, Fintype.card_fin])
  have hrepr (v : QuditSpace 3) : v = ∑ k : Fin 3, ⟪e k, v⟫_ℂ • e k := by
    have hmem : v - ∑ k : Fin 3, ⟪e k, v⟫_ℂ • e k ∈ (Submodule.span ℂ (Set.range e))ᗮ :=
      mem_orth_span_set fun _ ⟨j, hj⟩ ↦ hj ▸ by
        simp [inner_sub_right, inner_sum, inner_smul_right, orthonormal_iff_ite.mp he]
    rw [hsp, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem; exact hmem
  let c : Fin 11 → Fin 3 → ℂ := fun i k ↦ ⟪e k, f i⟫_ℂ
  have hinner (i j : Fin 11) :
      ⟪f i, f j⟫_ℂ = star (c i 0) * c j 0 + star (c i 1) * c j 1 + star (c i 2) * c j 2 := by
    conv_lhs => rw [hrepr (f j)]
    simp only [Fin.sum_univ_three, inner_add_right, inner_smul_right]
    have hcj (k : Fin 3) : ⟪f i, e k⟫_ℂ = star (c i k) := by
      rw [← inner_conj_symm, starRingEnd_apply]
    rw [hcj 0, hcj 1, hcj 2]; simp only [c]; ring
  have hcz (i : Fin 11) (k : Fin 3) : (c i k = 0) ↔ graphN11Hat.Adj (k.castAdd 8) i := by
    simp only [c, e, inner_smul_left, mul_eq_zero, map_inv₀, Complex.conj_ofReal,
      inv_eq_zero, hn k, false_or, ← hf (k.castAdd 8) i]
  have hc30 : c 3 0 = 0 := (hcz 3 0).mpr (by decide)
  have hc31 : c 3 1 ≠ 0 := mt (hcz 3 1).mp (by decide)
  have hc40 : c 4 0 = 0 := (hcz 4 0).mpr (by decide)
  have hc42 : c 4 2 ≠ 0 := mt (hcz 4 2).mp (by decide)
  have hc51 : c 5 1 = 0 := (hcz 5 1).mpr (by decide)
  have hc50 : c 5 0 ≠ 0 := mt (hcz 5 0).mp (by decide)
  have hc52 : c 5 2 ≠ 0 := mt (hcz 5 2).mp (by decide)
  have hc61 : c 6 1 = 0 := (hcz 6 1).mpr (by decide)
  have hc62 : c 6 2 ≠ 0 := mt (hcz 6 2).mp (by decide)
  have hc72 : c 7 2 = 0 := (hcz 7 2).mpr (by decide)
  have hc70 : c 7 0 ≠ 0 := mt (hcz 7 0).mp (by decide)
  have hc82 : c 8 2 = 0 := (hcz 8 2).mpr (by decide)
  have hc81 : c 8 1 ≠ 0 := mt (hcz 8 1).mp (by decide)
  let x := c 3 2 / c 3 1; let y := c 5 2 / c 5 0; let z := c 7 1 / c 7 0
  have hy0 : y ≠ 0 := div_ne_zero hc52 hc50
  have hx_eq : c 3 2 = x * c 3 1 := (div_mul_cancel₀ _ hc31).symm
  have hy_eq : c 5 2 = y * c 5 0 := (div_mul_cancel₀ _ hc50).symm
  have hz_eq : c 7 1 = z * c 7 0 := (div_mul_cancel₀ _ hc70).symm
  have elim2 {a b u v : ℂ} (ha : a ≠ 0) (h : star a * u + star (b * a) * v = 0) :
      u + star b * v = 0 := by
    rw [star_mul, mul_assoc, ← mul_add] at h
    exact (mul_eq_zero.mp h).resolve_left (by simp [ha])
  have hc41 : c 4 1 = -star x * c 4 2 := by
    have h0 := (hf 3 4).mp (by decide)
    rw [hinner, hc30, hc40, star_zero, zero_mul, zero_add, hx_eq] at h0
    linear_combination elim2 hc31 h0
  have hc60 : c 6 0 = -star y * c 6 2 := by
    have h0 := (hf 5 6).mp (by decide)
    rw [hinner, hc51, hc61, star_zero, zero_mul, add_zero, hy_eq] at h0
    linear_combination elim2 hc50 h0
  have hc80 : c 8 0 = -star z * c 8 1 := by
    have h0 := (hf 7 8).mp (by decide)
    rw [hinner, hc72, hc82, star_zero, zero_mul, add_zero, hz_eq] at h0
    linear_combination elim2 hc70 h0
  let M₁ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r k ↦ match r, k with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => star x
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => star y
    | 2, 0 => 1 | 2, 1 => star z | 2, 2 => 0
  let M₂ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r k ↦ match r, k with
    | 0, 0 => 0 | 0, 1 => -x | 0, 2 => 1
    | 1, 0 => -y | 1, 1 => 0 | 1, 2 => 1
    | 2, 0 => -z | 2, 1 => 1 | 2, 2 => 0
  have hM₁ : M₁ *ᵥ c 9 = 0 := by
    ext r; dsimp only [Matrix.mulVec, dotProduct, Pi.zero_apply]; rw [Fin.sum_univ_three]
    fin_cases r <;> dsimp only [M₁, Matrix.of_apply]
    · have h0 := (hf 3 9).mp (by decide)
      rw [hinner, hc30, star_zero, zero_mul, zero_add, hx_eq] at h0
      linear_combination elim2 hc31 h0
    · have h0 := (hf 5 9).mp (by decide)
      rw [hinner, hc51, star_zero, zero_mul, add_zero, hy_eq] at h0
      linear_combination elim2 hc50 h0
    · have h0 := (hf 7 9).mp (by decide)
      rw [hinner, hc72, star_zero, zero_mul, add_zero, hz_eq] at h0
      linear_combination elim2 hc70 h0
  have hM₂ : M₂ *ᵥ c 10 = 0 := by
    ext r; dsimp only [Matrix.mulVec, dotProduct, Pi.zero_apply]; rw [Fin.sum_univ_three]
    fin_cases r <;> dsimp only [M₂, Matrix.of_apply]
    · have h0 := (hf 4 10).mp (by decide); rw [hinner, hc40, hc41] at h0
      have h1 : star (c 4 2) * (-x * c 10 1 + c 10 2) = 0 := by
        calc star (c 4 2) * (-x * c 10 1 + c 10 2)
            = star (0 : ℂ) * c 10 0 + star (-star x * c 4 2) * c 10 1 +
                star (c 4 2) * c 10 2 := by simp [star_mul]; ring
          _ = 0 := h0
      linear_combination (mul_eq_zero.mp h1).resolve_left (by simp [hc42])
    · have h0 := (hf 6 10).mp (by decide); rw [hinner, hc61, hc60] at h0
      have h1 : star (c 6 2) * (-y * c 10 0 + c 10 2) = 0 := by
        calc star (c 6 2) * (-y * c 10 0 + c 10 2)
            = star (-star y * c 6 2) * c 10 0 + star (0 : ℂ) * c 10 1 +
                star (c 6 2) * c 10 2 := by simp [star_mul]; ring
          _ = 0 := h0
      linear_combination (mul_eq_zero.mp h1).resolve_left (by simp [hc62])
    · have h0 := (hf 8 10).mp (by decide); rw [hinner, hc82, hc80] at h0
      have h1 : star (c 8 1) * (-z * c 10 0 + c 10 1) = 0 := by
        calc star (c 8 1) * (-z * c 10 0 + c 10 1)
            = star (-star z * c 8 1) * c 10 0 + star (c 8 1) * c 10 1 +
                star (0 : ℂ) * c 10 2 := by simp [star_mul]; ring
          _ = 0 := h0
      linear_combination (mul_eq_zero.mp h1).resolve_left (by simp [hc81])
  have hc_nz (i : Fin 11) : ∃ k : Fin 3, c i k ≠ 0 := by
    by_contra h0; push Not at h0; exact hf.ne_zero i (by rw [hrepr (f i)]; simp [c, h0])
  obtain ⟨k9, hk9⟩ := hc_nz 9; obtain ⟨k10, hk10⟩ := hc_nz 10
  have hd1 : M₁.det = 0 := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hM₁
    (mem_nonZeroDivisors_of_ne_zero hk9)
  have hd2 : M₂.det = 0 := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hM₂
    (mem_nonZeroDivisors_of_ne_zero hk10)
  have hdet1 : M₁.det = star x * star z + star y := by
    rw [Matrix.det_fin_three]; dsimp only [M₁, Matrix.of_apply]; ring
  have hdet2 : M₂.det = x * z - y := by
    rw [Matrix.det_fin_three]; dsimp only [M₂, Matrix.of_apply]; ring
  rw [hdet1] at hd1; rw [hdet2] at hd2
  have hplus : x * z + y = 0 := by
    rw [← star_eq_zero]; simpa [star_add, star_mul, mul_comm] using hd1
  exact hy0 (by linear_combination (hplus - hd2) / 2)

/-- `\widehat{N}_{11}` embeds as an induced subgraph into `N_{80015}` on `{0..9, 11}`. -/
theorem graphN11Hat_embeds_graphN80015 : Nonempty (graphN11Hat ↪g graphN80015) :=
  ⟨mkFinEmbedding ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide)⟩

/-- The connected 14-vertex 4-regular graph `N_{80015}` admits no `FOR(3)`. -/
theorem not_hasFOR_graphN80015_3 : ¬ HasFOR graphN80015 3 :=
  not_hasFOR_of_embedding not_hasFOR_graphN11Hat_3 graphN11Hat_embeds_graphN80015.some

/-- The connected 14-vertex 4-regular graph `N_{87949}` (Figure 14, middle row, center). -/
abbrev graphN87949 : SimpleGraph (Fin 14) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(3,5),
    (3,6),(3,7),(4,8),(4,9),(4,10),(5,11),(6,12),(7,13),(8,11),(8,12),(8,13),(9,11),(9,12),
    (9,13),(10,11),(10,12),(10,13)].any fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i))
      (by decide) (by decide)

/-- The graph `graphN87949` is 4-regular. -/
theorem isRegularOfDegree_graphN87949 : graphN87949.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin (by decide)

/-- The graph `graphN87949` admits a `FOR(3)`. -/
theorem hasFOR_graphN87949_3 : HasFOR graphN87949 3 :=
  ⟨_, isFOR3_of_intVecs graphN87949
    ![(1,0,0), (0,1,0), (0,1,0), (0,1,0), (0,1,-1), (5,0,-1), (3,0,-1), (2,0,-1),
      (1,-1,-1), (1,-1,-1), (1,-1,-1), (1,-4,5), (1,-2,3), (1,-1,2)] (by decide)⟩

/-- In any `FOR(3)` of `graphN87949`, `{1,2,3}` and `{8,9,10}` are projectively equal. -/
theorem graphN87949_for3_projEq {f : Fin 14 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep graphN87949 3 f) :
    (ProjEq (f 1) (f 2) ∧ ProjEq (f 2) (f 3)) ∧ (ProjEq (f 8) (f 9) ∧ ProjEq (f 9) (f 10)) :=
  ⟨⟨square_projEq_of_diff_nbr hf 5 1 6 2 11 (by decide) (by decide) (by decide) (by decide),
    square_projEq_of_diff_nbr hf 5 2 6 3 11 (by decide) (by decide) (by decide) (by decide)⟩,
   ⟨square_projEq_of_diff_nbr hf 11 8 12 9 5 (by decide) (by decide) (by decide) (by decide),
    square_projEq_of_diff_nbr hf 11 9 12 10 5 (by decide) (by decide) (by decide) (by decide)⟩⟩

/-- No `FOR(3)` of `graphN87949` satisfies `HasLocalSpanning 6`. -/
theorem not_hasLocalSpanning_6_graphN87949 {f : Fin 14 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep graphN87949 3 f) : ¬ HasLocalSpanning 6 f :=
  let ⟨⟨h12, h23⟩, ⟨h89, h910⟩⟩ := graphN87949_for3_projEq hf
  not_hasLocalSpanning_6_two_triples (a₀ := 1) (a₁ := 2) (a₂ := 3)
    (b₀ := 8) (b₁ := 9) (b₂ := 10) (by decide) h12 h23 h89 h910

/-- The connected 14-vertex 4-regular graph `N_{87956}` (Figure 14, middle row, right). -/
abbrev graphN87956 : SimpleGraph (Fin 14) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(3,5),
    (3,8),(3,9),(4,5),(4,8),(4,9),(6,10),(6,11),(7,10),(7,11),(8,12),(8,13),(9,12),(9,13),
    (10,12),(10,13),(11,12),(11,13)].any fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i))
      (by decide) (by decide)

/-- The graph `graphN87956` is 4-regular. -/
theorem isRegularOfDegree_graphN87956 : graphN87956.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin (by decide)

/-- Integer coordinates for the Appendix B.6 `FOR(3)` of `graphN87956`. -/
def graphN87956Vecs : Fin 14 → ℤ × ℤ × ℤ :=
  ![(1,0,0), (0,1,0), (0,1,0), (0,2,-1), (0,2,-1), (1,0,0), (1,0,1),
    (1,0,1), (1,-1,-2), (1,-1,-2), (4,-1,-4), (4,-1,-4), (2,-4,3), (2,-4,3)]

/-- The graph `graphN87956` admits a `FOR(3)`. -/
theorem hasFOR_graphN87956_3 : HasFOR graphN87956 3 :=
  ⟨_, isFOR3_of_intVecs graphN87956 graphN87956Vecs (by decide)⟩

/-- The Appendix B.6 `FOR(3)` of `graphN87956` satisfies `HasLocalSpanning 6`. -/
theorem hasLocalSpanning_6_graphN87956 :
    HasLocalSpanning 6
      (fun i ↦ ket3 (graphN87956Vecs i).1 (graphN87956Vecs i).2.1
        (graphN87956Vecs i).2.2) :=
  hasLocalSpanning_6_of_intVecs graphN87956Vecs (by decide)

/-- The graph `graphN87956` admits a `FOR(3)` satisfying `HasLocalSpanning 6` (not filtered out
by Fact 1). -/
theorem exists_for3_graphN87956_hasLocalSpanning_6 :
    ∃ f : Fin 14 → QuditSpace 3,
      IsFaithfulOrthogonalRep graphN87956 3 f ∧ HasLocalSpanning 6 f :=
  ⟨_, isFOR3_of_intVecs graphN87956 graphN87956Vecs (by decide), hasLocalSpanning_6_graphN87956⟩

/-- In any `FOR(3)` of `graphN87956`, all seven twin pairs are projectively equal. -/
theorem graphN87956_for3_projEq {f : Fin 14 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep graphN87956 3 f) :
    ProjEq (f 0) (f 5) ∧ ProjEq (f 1) (f 2) ∧ ProjEq (f 3) (f 4) ∧
      ProjEq (f 6) (f 7) ∧ ProjEq (f 8) (f 9) ∧ ProjEq (f 10) (f 11) ∧ ProjEq (f 12) (f 13) :=
  ⟨square_projEq_of_diff_nbr hf 2 0 3 5 6 (by decide) (by decide) (by decide) (by decide),
   square_projEq_of_diff_nbr hf 5 1 6 2 3 (by decide) (by decide) (by decide) (by decide),
   square_projEq_of_diff_nbr hf 0 3 8 4 1 (by decide) (by decide) (by decide) (by decide),
   square_projEq_of_diff_nbr hf 2 6 11 7 0 (by decide) (by decide) (by decide) (by decide),
   square_projEq_of_diff_nbr hf 3 8 12 9 0 (by decide) (by decide) (by decide) (by decide),
   square_projEq_of_diff_nbr hf 6 10 13 11 1 (by decide) (by decide) (by decide) (by decide),
   square_projEq_of_diff_nbr hf 8 12 10 13 3 (by decide) (by decide) (by decide) (by decide)⟩

/-- The connected 14-vertex 4-regular graph `N_{87957}` (Figure 14, bottom row). -/
abbrev graphN87957 : SimpleGraph (Fin 14) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(3,5),
    (3,8),(3,9),(4,5),(4,8),(4,9),(6,10),(6,11),(7,12),(7,13),(8,10),(8,11),(9,12),(9,13),
    (10,12),(10,13),(11,12),(11,13)].any fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i))
      (by decide) (by decide)

/-- The graph `graphN87957` is 4-regular. -/
theorem isRegularOfDegree_graphN87957 : graphN87957.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin (by decide)

/-- Integer coordinates for the Appendix B.7 `FOR(3)` of `graphN87957`. -/
def graphN87957Vecs : Fin 14 → ℤ × ℤ × ℤ :=
  ![(1,0,0), (0,1,0), (0,1,0), (0,2,-1), (0,2,-1), (1,0,0), (1,0,1),
    (7,0,-12), (1,-2,-4), (1,-1,-2), (2,5,-2), (2,5,-2), (12,-2,7), (12,-2,7)]

/-- The graph `graphN87957` admits a `FOR(3)`. -/
theorem hasFOR_graphN87957_3 : HasFOR graphN87957 3 :=
  ⟨_, isFOR3_of_intVecs graphN87957 graphN87957Vecs (by decide)⟩

/-- The Appendix B.7 `FOR(3)` of `graphN87957` satisfies `HasLocalSpanning 6`. -/
theorem hasLocalSpanning_6_graphN87957 :
    HasLocalSpanning 6
      (fun i ↦ ket3 (graphN87957Vecs i).1 (graphN87957Vecs i).2.1
        (graphN87957Vecs i).2.2) :=
  hasLocalSpanning_6_of_intVecs graphN87957Vecs (by decide)

/-- The graph `graphN87957` admits a `FOR(3)` satisfying `HasLocalSpanning 6` (permissible under
Fact 1). -/
theorem exists_for3_graphN87957_hasLocalSpanning_6 :
    ∃ f : Fin 14 → QuditSpace 3,
      IsFaithfulOrthogonalRep graphN87957 3 f ∧ HasLocalSpanning 6 f :=
  ⟨_, isFOR3_of_intVecs graphN87957 graphN87957Vecs (by decide), hasLocalSpanning_6_graphN87957⟩

/-- In any `FOR(3)` of `graphN87957`, pairs `{0,5}`, `{1,2}`, `{3,4}`, `{10,11}`, and `{12,13}`
are projectively equal. -/
theorem graphN87957_for3_projEq {f : Fin 14 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep graphN87957 3 f) :
    ProjEq (f 0) (f 5) ∧ ProjEq (f 1) (f 2) ∧ ProjEq (f 3) (f 4) ∧
      ProjEq (f 10) (f 11) ∧ ProjEq (f 12) (f 13) :=
  ⟨square_projEq_of_diff_nbr hf 1 0 3 5 6 (by decide) (by decide) (by decide) (by decide),
   square_projEq_of_diff_nbr hf 6 1 7 2 10 (by decide) (by decide) (by decide) (by decide),
   square_projEq_of_diff_nbr hf 8 3 9 4 10 (by decide) (by decide) (by decide) (by decide),
   square_projEq_of_diff_nbr hf 6 10 8 11 1 (by decide) (by decide) (by decide) (by decide),
   square_projEq_of_diff_nbr hf 9 12 10 13 3 (by decide) (by decide) (by decide) (by decide)⟩

end Papers.arxiv_2509_26135
