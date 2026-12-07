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

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Papers.arxiv_2509_26135.GraphCharacterization
public import Papers.arxiv_2509_26135.SmallObstructions

/-!
# Fourteen-Element Three-Qutrit Edge-Count Mismatch and Cubic Candidate LOGs

Formalization of Section IV.A.2 (`\label{remarksy}`, edge-count mismatch) and Appendix C of
`arXiv:2509.26135v3` under standard Lean axioms:

1. **Edge-count mismatch for 14-vertex regular LOGs**:
   Any `r`-regular graph on 14 vertices has `7 * r` edges (`28` for 4-regular, `21` for 3-regular,
   `35` for 5-regular), whereas `K_{14}` has `91` edges, so three 4-regular graphs account for at
   most `84 < 91` edges (`three_fourRegular_card14_edges_lt_91`) and cannot decompose `K_{14}`
   (`not_three_fourRegular_LOGs_card14`).
2. **Connected 14-vertex 3-regular graphs (Appendix C.1)**:
   - Girth-3 graph `254`: Errata #4 counterexample (`not_isFOR_cubic254_line3158`) and repaired
     `FOR(3)` (`hasFOR_cubic254_3`).
   - Girth-4 graph `411`: literal Eq. (18) `FOR(3)` fails `HasLocalSpanning 6` on
     `{0, 1, 2, 10, 11, 13}`, whereas a perturbed `FOR(3)` satisfies `HasLocalSpanning 6`
     (`exists_for3_cubic411_hasLocalSpanning_6`).
   - Girth-5 graph `501`: Eq. (19) `FOR(3)` satisfies `HasLocalSpanning 6`.
   - Girth-6 Heawood graph: 3-regular, connected, and admits a real `FOR(4)` (Eq. 20).
3. **Disconnected 14-vertex 3-regular graphs and Petersen graph (Appendix C.2–C.3)**:
   `K_{3,3}` (`k33Graph_for3_projEq`), `P_3` (`graphP3_for3_projEq`), Errata #5 counterexample
   showing `K_{3,3} ⊕g P_3` admits a `FOR(3)` satisfying `HasLocalSpanning 6`
   (`k33_sum_graphP3_hasFOR3_with_hasLocalSpanning_6`), and Petersen `FOR(3)` (Eq. 22).

## Main declarations

* `Papers.arxiv_2509_26135.three_fourRegular_card14_edges_lt_91`
* `Papers.arxiv_2509_26135.not_three_fourRegular_LOGs_card14`
* `Papers.arxiv_2509_26135.cubic254`, `Papers.arxiv_2509_26135.not_isFOR_cubic254_line3158`,
  `Papers.arxiv_2509_26135.hasFOR_cubic254_3`
* `Papers.arxiv_2509_26135.cubic411`, `Papers.arxiv_2509_26135.hasFOR_cubic411_3`,
  `Papers.arxiv_2509_26135.not_hasLocalSpanning_6_cubic411_eq18`,
  `Papers.arxiv_2509_26135.exists_for3_cubic411_hasLocalSpanning_6`
* `Papers.arxiv_2509_26135.cubic501`, `Papers.arxiv_2509_26135.hasLocalSpanning_6_cubic501`
* `Papers.arxiv_2509_26135.heawoodGraph`, `Papers.arxiv_2509_26135.hasFOR_heawoodGraph_4`
* `Papers.arxiv_2509_26135.graphP3`, `Papers.arxiv_2509_26135.k33Graph`,
  `Papers.arxiv_2509_26135.k33_sum_graphP3_hasFOR3_with_hasLocalSpanning_6`
* `Papers.arxiv_2509_26135.petersenGraph`, `Papers.arxiv_2509_26135.hasFOR_petersenGraph_3`

## Source correspondence

* Section IV.A.2, Appendix C, Eqs. (17)–(22), and
  Figures 16–20 in
  `GUPB-forbidden-induced-arXiv-v2.tex` (`arXiv:2509.26135v3`).

## Formalization Notes

* Appendix C.1.1, graph `254` (Eq. 17, line 3158):
  `\ket{v_7} = \ket{v_8} = 2\ket{0}-3\ket{1}-\ket{2}` fails orthogonality with `v_4, v_5, v_{11}`;
  repaired to `2\ket{0}-3\ket{1}-2\ket{2}` (`not_isFOR_cubic254_line3158`, `hasFOR_cubic254_3`).
* Appendix C.2, `K_{3,3} + P_3` (line 3489): claims `\ket{v_7} = \ket{v_8}` in `P_3` eliminates
  `K_{3,3} + P_3` as a LOG, whereas the three repeating vectors of `K_{3,3}` plus the two of
  `P_3` total `5 < 6` and an explicit `FOR(3)` satisfies `HasLocalSpanning 6`
  (`k33_sum_graphP3_hasFOR3_with_hasLocalSpanning_6`).
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open scoped InnerProductSpace
open Finset Module SimpleGraph

private def mkFinEmbedding {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (g : Fin m → Fin n) (hinj : Function.Injective g)
    (hrel : ∀ i j, H.Adj (g i) (g j) ↔ G.Adj i j) : G ↪g H := ⟨⟨g, hinj⟩, hrel _ _⟩

private lemma isRegularOfDegree_fin {n r : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : ∀ v : Fin n, (univ.filter fun w ↦ G.Adj v w).card = r) : G.IsRegularOfDegree r :=
  fun v ↦ by rw [degree, neighborFinset_eq_filter]; exact h v

private lemma reachable_of_chain {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) (a b : V), l.head? = some a → l.getLast? = some b →
      l.IsChain G.Adj → G.Reachable a b
  | [], _, _, h, _, _ => by simp at h
  | [x], _, _, hh, hl, _ => by
      simp only [List.head?_cons, Option.some.injEq] at hh
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hh; subst hl; exact Reachable.refl x
  | x :: y :: t, _, b, hh, hl, hc => by
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      rw [List.isChain_cons_cons] at hc
      exact hc.1.reachable.trans (reachable_of_chain (y :: t) y b rfl (by simpa using hl) hc.2)

private lemma connected_fin_of_paths {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    (paths : Fin n → List (Fin n)) (h : ∀ i : Fin n, (paths i).head? = some 0 ∧
      (paths i).getLast? = some i ∧ (paths i).IsChain G.Adj) : G.Connected :=
  ⟨fun u v ↦ (reachable_of_chain (paths u) 0 u (h u).1 (h u).2.1 (h u).2.2).symm.trans
    (reachable_of_chain (paths v) 0 v (h v).1 (h v).2.1 (h v).2.2)⟩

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

private def dotZ (a b : ℤ × ℤ × ℤ) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

private def crossZ (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

private lemma isFOR3_of_intVecs {n : ℕ} (G : SimpleGraph (Fin n)) (t : Fin n → ℤ × ℤ × ℤ)
    (hcheck : ∀ i j : Fin n, G.Adj i j ↔ dotZ (t i) (t j) = 0) :
    IsFaithfulOrthogonalRep G 3 (fun i ↦ ket3 (t i).1 (t i).2.1 (t i).2.2) := fun i j ↦ by
  rw [hcheck i j, inner_ket3, dotZ]
  have hstar (z : ℤ) : star (z : ℂ) = (z : ℂ) := Complex.conj_ofReal z
  simp only [hstar]; norm_cast

private lemma isFOR4_of_intVecs {n : ℕ} (G : SimpleGraph (Fin n)) (t : Fin n → ℤ × ℤ × ℤ × ℤ)
    (hcheck : ∀ i j : Fin n, G.Adj i j ↔
      (t i).1 * (t j).1 + (t i).2.1 * (t j).2.1 + (t i).2.2.1 * (t j).2.2.1 +
        (t i).2.2.2 * (t j).2.2.2 = 0) :
    IsFaithfulOrthogonalRep G 4
      (fun i ↦ ket4 (t i).1 (t i).2.1 (t i).2.2.1 (t i).2.2.2) := fun i j ↦ by
  rw [hcheck i j, inner_ket4]
  have hstar (z : ℤ) : star (z : ℂ) = (z : ℂ) := Complex.conj_ofReal z
  simp only [hstar]; norm_cast

private lemma inner_ket3_int (a b : ℤ × ℤ × ℤ) :
    ⟪ket3 a.1 a.2.1 a.2.2, ket3 b.1 b.2.1 b.2.2⟫_ℂ = (dotZ a b : ℂ) := by
  rw [inner_ket3]
  have hstar (z : ℤ) : star (z : ℂ) = (z : ℂ) := Complex.conj_ofReal z
  simp only [hstar, dotZ]; push_cast; rfl

private def span6OkList (L : List (ℤ × ℤ × ℤ)) : Bool :=
  L.all fun a ↦
    (L.countP (fun b ↦ crossZ a b == (0, 0, 0)) ≤ 5) &&
    L.all fun b ↦
      let c := crossZ a b
      (c == (0, 0, 0)) || (L.countP (fun d ↦ dotZ c d == 0) ≤ 5)

private lemma span6OkList_col {L : List (ℤ × ℤ × ℤ)} (hok : span6OkList L = true) {a : ℤ × ℤ × ℤ}
    (ha : a ∈ L) : L.countP (fun b ↦ crossZ a b == (0, 0, 0)) ≤ 5 := by
  have h := (List.all_eq_true.mp hok a ha)
  rw [Bool.and_eq_true] at h
  exact decide_eq_true_eq.mp h.1

private lemma span6OkList_cop {L : List (ℤ × ℤ × ℤ)} (hok : span6OkList L = true)
    {a b : ℤ × ℤ × ℤ} (ha : a ∈ L) (hb : b ∈ L) (hc : crossZ a b ≠ (0, 0, 0)) :
    L.countP (fun d ↦ dotZ (crossZ a b) d == 0) ≤ 5 := by
  have h := (List.all_eq_true.mp hok a ha)
  rw [Bool.and_eq_true] at h
  have h2 := List.all_eq_true.mp h.2 b hb
  dsimp only at h2
  rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  exact h2.resolve_left hc

private lemma hasLocalSpanning_6_of_intVecs (t : Fin 14 → ℤ × ℤ × ℤ)
    (hok : span6OkList (List.ofFn t) = true) :
    HasLocalSpanning 6 (fun i ↦ ket3 (t i).1 (t i).2.1 (t i).2.2) := by
  intro S hS
  let f : Fin 14 → QuditSpace 3 := fun i ↦ ket3 (t i).1 (t i).2.1 (t i).2.2
  change Submodule.span ℂ (f '' (S : Set (Fin 14))) = ⊤
  have hmemL (i : Fin 14) : t i ∈ List.ofFn t := List.mem_ofFn.mpr ⟨i, rfl⟩
  have hcard_le (p : ℤ × ℤ × ℤ → Bool) (hle : (List.ofFn t).countP p ≤ 5) :
      (S.filter fun j : Fin 14 ↦ p (t j)).card ≤ 5 := by
    have hsub : S.filter (fun j : Fin 14 ↦ p (t j)) ⊆
        (List.finRange 14).toFinset.filter (fun j : Fin 14 ↦ p (t j)) := by
      intro j hj; simp [mem_filter.mp hj]
    have h1 : (S.filter fun j : Fin 14 ↦ p (t j)).card ≤
        ((List.finRange 14).filter fun j : Fin 14 ↦ p (t j)).length := by
      refine (card_le_card hsub).trans ?_
      rw [← List.toFinset_filter]
      exact List.toFinset_card_le _
    have hmap : (List.ofFn t).countP p = ((List.finRange 14).map t).countP p := by
      rw [← List.ofFn_eq_map]
    rw [hmap, List.countP_eq_length_filter, List.filter_map, List.length_map] at hle
    exact h1.trans hle
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (by omega : 0 < S.card)
  have hex₁ : ∃ i₁ ∈ S, crossZ (t i₀) (t i₁) ≠ (0, 0, 0) := by
    by_contra hnone; push Not at hnone
    have hEq : S.filter (fun j : Fin 14 ↦ crossZ (t i₀) (t j) == (0, 0, 0)) = S :=
      filter_true_of_mem fun j hj ↦ beq_iff_eq.mpr (hnone j hj)
    have h5 := hcard_le (fun b ↦ crossZ (t i₀) b == (0, 0, 0))
      (span6OkList_col hok (hmemL i₀))
    rw [hEq, hS] at h5; omega
  obtain ⟨i₁, hi₁, hcross⟩ := hex₁
  have hex₂ : ∃ i₂ ∈ S, dotZ (crossZ (t i₀) (t i₁)) (t i₂) ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hEq : S.filter (fun k : Fin 14 ↦ dotZ (crossZ (t i₀) (t i₁)) (t k) == 0) = S :=
      filter_true_of_mem fun k hk ↦ beq_iff_eq.mpr (hnone k hk)
    have h5 := hcard_le (fun d ↦ dotZ (crossZ (t i₀) (t i₁)) d == 0)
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

private lemma mem_orth_span_set {d : ℕ} {s : Set (QuditSpace d)} {v : QuditSpace d}
    (h : ∀ u ∈ s, ⟪u, v⟫_ℂ = 0) : v ∈ (Submodule.span ℂ s)ᗮ :=
  (Submodule.mem_orthogonal _ _).mpr fun _ hu ↦ Submodule.span_induction (fun x hx ↦ h x hx)
    (by simp) (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu

/-! ### 1. Edge-Count Mismatch for 14-Vertex Regular LOGs -/

/-- Any `r`-regular graph on 14 vertices has `7 * r` edges. -/
theorem regular_card14_edgeFinset_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 14) {r : ℕ}
    (hreg : G.IsRegularOfDegree r) : G.edgeFinset.card = 7 * r := by
  classical
  have h := G.sum_degrees_eq_twice_card_edges
  have hs : ∑ v : V, G.degree v = 14 * r := by
    rw [sum_congr rfl fun v _ ↦ hreg v, sum_const, card_univ, hcard]; rfl
  omega

/-- The complete graph `⊤` on 14 vertices has `91` edges. -/
theorem top_card14_edgeFinset_card {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 14) : (⊤ : SimpleGraph V).edgeFinset.card = 91 := by
  classical
  have hreg : (⊤ : SimpleGraph V).IsRegularOfDegree 13 := fun v ↦ by
    rw [degree, (⊤ : SimpleGraph V).neighborFinset_eq_filter]
    have heq : (univ.filter fun w : V ↦ (⊤ : SimpleGraph V).Adj v w) = {v}ᶜ := by
      ext w; simp [top_adj, ne_comm]
    rw [heq, card_compl, card_singleton, hcard]
  simpa using regular_card14_edgeFinset_card hcard hreg

/-- Three 4-regular graphs on 14 vertices cover at most `3 * 28 = 84 < 91` edges and therefore
cannot form a decomposition of `K_{14}` (`G₁ ⊔ G₂ ⊔ G₃ ≠ ⊤`). -/
theorem three_fourRegular_card14_edges_lt_91 {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 14) {G₁ G₂ G₃ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] [DecidableRel G₃.Adj] (h1 : G₁.IsRegularOfDegree 4)
    (h2 : G₂.IsRegularOfDegree 4) (h3 : G₃.IsRegularOfDegree 4) :
    (G₁.edgeFinset ∪ G₂.edgeFinset ∪ G₃.edgeFinset).card ≤ 84 ∧
      (G₁.edgeFinset ∪ G₂.edgeFinset ∪ G₃.edgeFinset).card <
        (⊤ : SimpleGraph V).edgeFinset.card ∧
      G₁ ⊔ G₂ ⊔ G₃ ≠ ⊤ := by
  have c1 := regular_card14_edgeFinset_card hcard h1
  have c2 := regular_card14_edgeFinset_card hcard h2
  have c3 := regular_card14_edgeFinset_card hcard h3
  have ctop := top_card14_edgeFinset_card hcard
  have hle : (G₁.edgeFinset ∪ G₂.edgeFinset ∪ G₃.edgeFinset).card ≤ 84 := by
    have := card_union_le (G₁.edgeFinset ∪ G₂.edgeFinset) G₃.edgeFinset
    have := card_union_le G₁.edgeFinset G₂.edgeFinset
    omega
  refine ⟨hle, by omega, fun hEq ↦ ?_⟩
  have hsub : (⊤ : SimpleGraph V).edgeFinset ⊆
      G₁.edgeFinset ∪ G₂.edgeFinset ∪ G₃.edgeFinset := by
    intro e he; induction e using Sym2.ind with
    | _ x y =>
      have hadj : (G₁ ⊔ G₂ ⊔ G₃).Adj x y := hEq ▸ (mem_edgeFinset.mp he)
      simp only [sup_adj] at hadj
      rcases hadj with (h | h) | h <;> simp [mem_edgeFinset, h]
  have := card_le_card hsub; omega

/-- A 14-element three-qutrit GUPB cannot have all three local orthogonality graphs 4-regular. -/
theorem not_three_fourRegular_LOGs_card14 {φ : Fin 14 → Fin 3 → QuditSpace 3}
    (hφ : IsIndexedGUPB φ) :
    ¬ ∀ m : Fin 3, (localOrthogonalityGraph φ m).IsRegularOfDegree 4 := by
  intro hreg
  have htop := (iSup_localOrthogonalityGraph_eq_top_iff φ).mpr hφ.2.1
  have hsup : localOrthogonalityGraph φ 0 ⊔ localOrthogonalityGraph φ 1 ⊔
      localOrthogonalityGraph φ 2 = ⊤ := by
    rw [← htop]; ext i j
    simp only [SimpleGraph.sup_adj, SimpleGraph.iSup_adj, Fin.exists_fin_succ,
      IsEmpty.exists_iff, or_false, Fin.isValue]
    tauto
  exact (three_fourRegular_card14_edges_lt_91 (Fintype.card_fin 14)
    (hreg 0) (hreg 1) (hreg 2)).2.2 hsup

/-! ### 2. Connected 14-Vertex 3-Regular Graphs (Appendix C.1) -/

/-- The girth-3 connected 14-vertex 3-regular graph `254` (Figure 16). -/
abbrev cubic254 : SimpleGraph (Fin 14) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,6),(4,7),
    (5,8),(5,9),(6,10),(7,10),(8,11),(8,12),(9,11),(9,12),(10,13),(11,13),(12,13)].any
      fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

/-- The graph `cubic254` is 3-regular. -/
theorem isRegularOfDegree_cubic254 : cubic254.IsRegularOfDegree 3 :=
  isRegularOfDegree_fin (by decide)

/-- The graph `cubic254` is connected. -/
theorem connected_cubic254 : cubic254.Connected :=
  connected_fin_of_paths ![[0], [0,1], [0,2], [0,3], [0,1,4], [0,2,5], [0,3,6], [0,3,7],
    [0,2,5,8], [0,2,5,9], [0,3,6,10], [0,2,5,8,11], [0,2,5,8,12], [0,3,6,10,13]] (by decide)

/-- Errata counterexample for cubic graph `254` (Eq. 17, line 3158): `ket3 2 (-3) (-1)` at
`v_7, v_8` (`6, 7`) fails orthogonality with `v_4, v_5, v_{11}`. -/
theorem not_isFOR_cubic254_line3158 :
    let f : Fin 14 → QuditSpace 3 :=
      ![ket3 1 0 0, ket3 0 1 0, ket3 0 0 1, ket3 0 2 (-3), ket3 1 0 1, ket3 2 (-1) 0,
        ket3 2 (-3) (-1), ket3 2 (-3) (-1), ket3 1 2 (-3), ket3 1 2 (-3), ket3 4 2 1,
        ket3 1 1 1, ket3 1 1 1, ket3 1 (-3) 2]
    ¬ IsFaithfulOrthogonalRep cubic254 3 f := by
  intro f hf
  have h0 : ⟪f 3, f 6⟫_ℂ = 0 := (hf 3 6).mp (by decide)
  simp [f] at h0; norm_num at h0

/-- Repaired `FOR(3)` for `cubic254` using `ket3 2 (-3) (-2)` at `v_7, v_8` (`6, 7`). -/
theorem hasFOR_cubic254_3 : HasFOR cubic254 3 :=
  ⟨_, isFOR3_of_intVecs cubic254
    ![(1,0,0), (0,1,0), (0,0,1), (0,2,-3), (1,0,1), (2,-1,0), (2,-3,-2),
      (2,-3,-2), (1,2,-3), (1,2,-3), (4,2,1), (1,1,1), (1,1,1), (1,-3,2)] (by decide)⟩

/-- The girth-4 connected 14-vertex 3-regular graph `411` (Figure 17). -/
abbrev cubic411 : SimpleGraph (Fin 14) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(3,7),(4,8),
    (5,9),(6,8),(6,9),(7,10),(7,11),(8,12),(9,13),(10,12),(10,13),(11,12),(11,13)].any
      fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

/-- The graph `cubic411` is 3-regular. -/
theorem isRegularOfDegree_cubic411 : cubic411.IsRegularOfDegree 3 :=
  isRegularOfDegree_fin (by decide)

/-- The graph `cubic411` is connected. -/
theorem connected_cubic411 : cubic411.Connected :=
  connected_fin_of_paths ![[0], [0,1], [0,2], [0,3], [0,1,4], [0,1,5], [0,3,6], [0,3,7],
    [0,1,4,8], [0,1,5,9], [0,3,7,10], [0,3,7,11], [0,1,4,8,12], [0,1,5,9,13]] (by decide)

/-- Literal integer coordinates for the Eq. (18) `FOR(3)` of `cubic411`. -/
def cubic411Eq18Vecs : Fin 14 → ℤ × ℤ × ℤ :=
  ![(1,0,0), (0,1,0), (0,1,0), (0,1,-1), (2,0,-1), (4,0,-1), (5,-1,-1),
    (1,-1,-1), (1,3,2), (1,1,4), (1,1,0), (1,1,0), (1,-1,1), (1,-1,0)]

/-- Literal Eq. (18) `FOR(3)` of `cubic411`. -/
theorem hasFOR_cubic411_3 :
    IsFaithfulOrthogonalRep cubic411 3
      (fun i ↦ ket3 (cubic411Eq18Vecs i).1 (cubic411Eq18Vecs i).2.1
        (cubic411Eq18Vecs i).2.2) :=
  isFOR3_of_intVecs cubic411 cubic411Eq18Vecs (by decide)

/-- The literal Eq. (18) `FOR(3)` of `cubic411` fails `HasLocalSpanning 6` because the six
vectors `{0, 1, 2, 10, 11, 13}` all lie in the plane orthogonal to `ket3 0 0 1`. -/
theorem not_hasLocalSpanning_6_cubic411_eq18 :
    ¬ HasLocalSpanning 6
      (fun i ↦ ket3 (cubic411Eq18Vecs i).1 (cubic411Eq18Vecs i).2.1
        (cubic411Eq18Vecs i).2.2) := by
  intro hspan
  let f : Fin 14 → QuditSpace 3 :=
    fun i ↦ ket3 (cubic411Eq18Vecs i).1 (cubic411Eq18Vecs i).2.1 (cubic411Eq18Vecs i).2.2
  let S : Finset (Fin 14) := {0, 1, 2, 10, 11, 13}
  have horth : ket3 0 0 1 ∈ (Submodule.span ℂ (f '' (S : Set (Fin 14))))ᗮ :=
    mem_orth_span_set fun _ ⟨i, hi, he⟩ ↦ he ▸ by
      have hi' : i ∈ S := mem_coe.mp hi
      simp only [S, mem_insert, mem_singleton] at hi'
      rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [f, cubic411Eq18Vecs]
  rw [hspan S (by decide), Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
  exact one_ne_zero (ket3_eq_zero_iff 0 0 1 |>.mp horth).2.2

/-- Perturbing `v_8, v_{11}, v_{12}, v_{13}, v_{14}` yields a `FOR(3)` of `cubic411` satisfying
`HasLocalSpanning 6`. -/
theorem exists_for3_cubic411_hasLocalSpanning_6 :
    ∃ f : Fin 14 → QuditSpace 3, IsFaithfulOrthogonalRep cubic411 3 f ∧ HasLocalSpanning 6 f := by
  let t : Fin 14 → ℤ × ℤ × ℤ :=
    ![(1,0,0), (0,1,0), (0,1,0), (0,1,-1), (2,0,-1), (4,0,-1), (5,-1,-1),
      (2,1,1), (1,3,2), (1,1,4), (1,1,-3), (1,1,-3), (-11,5,-2), (1,-1,0)]
  exact ⟨_, isFOR3_of_intVecs cubic411 t (by decide),
    hasLocalSpanning_6_of_intVecs t (by decide)⟩

/-- The girth-5 connected 14-vertex 3-regular graph `501` (Figure 18). -/
abbrev cubic501 : SimpleGraph (Fin 14) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,6),
    (4,8),(5,7),(5,10),(6,11),(7,12),(8,13),(9,10),(9,11),(10,13),(11,12),(12,13)].any
      fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

/-- The graph `cubic501` is 3-regular. -/
theorem isRegularOfDegree_cubic501 : cubic501.IsRegularOfDegree 3 :=
  isRegularOfDegree_fin (by decide)

/-- The graph `cubic501` is connected. -/
theorem connected_cubic501 : cubic501.Connected :=
  connected_fin_of_paths ![[0], [0,1], [0,2], [0,3], [0,1,4], [0,1,5], [0,2,6], [0,2,7],
    [0,3,8], [0,3,9], [0,1,5,10], [0,2,6,11], [0,2,7,12], [0,3,8,13]] (by decide)

/-- Integer coordinates for the Eq. (19) `FOR(3)` of `cubic501`. -/
def cubic501Eq19Vecs : Fin 14 → ℤ × ℤ × ℤ :=
  ![(1,0,0), (0,1,0), (0,1,-2), (0,1,-1), (3,0,-2), (1,0,2), (2,6,3),
    (2,-2,-1), (2,3,3), (1,-3,-3), (6,5,-3), (3,-3,4), (1,1,0), (3,-3,1)]

/-- The Eq. (19) `FOR(3)` of `cubic501` satisfies `HasLocalSpanning 6`. -/
theorem hasFOR_and_hasLocalSpanning_6_cubic501 :
    ∃ f : Fin 14 → QuditSpace 3, IsFaithfulOrthogonalRep cubic501 3 f ∧ HasLocalSpanning 6 f :=
  ⟨_, isFOR3_of_intVecs cubic501 cubic501Eq19Vecs (by decide),
    hasLocalSpanning_6_of_intVecs cubic501Eq19Vecs (by decide)⟩

/-- The graph `cubic501` admits a `FOR(3)`. -/
theorem hasFOR_cubic501_3 : HasFOR cubic501 3 :=
  let ⟨f, hf, _⟩ := hasFOR_and_hasLocalSpanning_6_cubic501; ⟨f, hf⟩

/-- The Eq. (19) `FOR(3)` of `cubic501` satisfies `HasLocalSpanning 6`. -/
theorem hasLocalSpanning_6_cubic501 :
    HasLocalSpanning 6
      (fun i ↦ ket3 (cubic501Eq19Vecs i).1 (cubic501Eq19Vecs i).2.1
        (cubic501Eq19Vecs i).2.2) :=
  hasLocalSpanning_6_of_intVecs cubic501Eq19Vecs (by decide)

/-- The Heawood graph (unique `(3,6)`-cage, Figure 19). -/
abbrev heawoodGraph : SimpleGraph (Fin 14) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),
    (4,11),(5,12),(5,13),(6,10),(6,12),(7,11),(7,13),(8,10),(8,13),(9,11),(9,12)].any
      fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

/-- The Heawood graph is 3-regular. -/
theorem isRegularOfDegree_heawoodGraph : heawoodGraph.IsRegularOfDegree 3 :=
  isRegularOfDegree_fin (by decide)

/-- The Heawood graph is connected. -/
theorem connected_heawoodGraph : heawoodGraph.Connected :=
  connected_fin_of_paths ![[0], [0,1], [0,2], [0,3], [0,1,4], [0,1,5], [0,2,6], [0,2,7],
    [0,3,8], [0,3,9], [0,1,4,10], [0,1,4,11], [0,1,5,12], [0,1,5,13]] (by decide)

/-- Real `FOR(4)` of the Heawood graph from Eq. (20). -/
theorem hasFOR_heawoodGraph_4 : HasFOR heawoodGraph 4 :=
  ⟨_, isFOR4_of_intVecs heawoodGraph
    ![(1,0,0,0), (0,14,7,-4), (0,3,-2,0), (0,1,0,0), (2,-2,0,-7), (10,-22,32,-21),
      (5,2,3,0), (1,2,3,0), (1,0,-2,-1), (1,0,1,0), (2,-5,0,2), (1,1,-1,0),
      (1,-1,-1,0), (2,-1,0,2)] (by decide)⟩

/-! ### 3. Disconnected 14-Vertex 3-Regular Graphs (`K_{3,3} ⊕g P_3`) and Petersen Graph -/

/-- The 8-vertex 3-regular graph `P_3` (Figure 20). -/
abbrev graphP3 : SimpleGraph (Fin 8) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,6),(4,7),
    (5,6),(5,7)].any fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i))
      (by decide) (by decide)

/-- The graph `graphP3` is 3-regular. -/
theorem isRegularOfDegree_graphP3 : graphP3.IsRegularOfDegree 3 :=
  isRegularOfDegree_fin (by decide)

/-- The graph `graphP3` admits a `FOR(3)`. -/
theorem hasFOR_graphP3_3 : HasFOR graphP3 3 :=
  ⟨_, isFOR3_of_intVecs graphP3
    ![(1,0,0), (0,1,0), (0,0,1), (0,1,-1), (1,0,1), (1,1,0), (1,-1,-1), (1,-1,-1)] (by decide)⟩

/-- In any `FOR(3)` of `graphP3`, `v_7` (`6`) and `v_8` (`7`) are projectively equal. -/
theorem graphP3_for3_projEq {f : Fin 8 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep graphP3 3 f) : ProjEq (f 6) (f 7) :=
  square_projEq_of_diff_nbr hf 3 6 4 7 0 (by decide) (by decide) (by decide) (by decide)

/-- The complete bipartite utility graph `K_{3,3}` on `Fin 6`. -/
abbrev k33Graph : SimpleGraph (Fin 6) :=
  mkFinGraph (fun i j ↦ [(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)].any
    fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

/-- The graph `k33Graph` is 3-regular. -/
theorem isRegularOfDegree_k33Graph : k33Graph.IsRegularOfDegree 3 :=
  isRegularOfDegree_fin (by decide)

/-- In any `FOR(3)` of `k33Graph`, at least one bipartition class `{0,1,2}` or `{3,4,5}`
consists of mutually projectively equal vectors. -/
theorem k33Graph_for3_projEq {f : Fin 6 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep k33Graph 3 f) :
    (ProjEq (f 0) (f 1) ∧ ProjEq (f 0) (f 2)) ∨ (ProjEq (f 3) (f 4) ∧ ProjEq (f 3) (f 5)) := by
  let W₁ : Submodule ℂ (QuditSpace 3) := Submodule.span ℂ {f 0, f 1, f 2}
  let W₂ : Submodule ℂ (QuditSpace 3) := Submodule.span ℂ {f 3, f 4, f 5}
  have horth : ∀ i j : Fin 3, ⟪f (i.castAdd 3), f (Fin.natAdd 3 j)⟫_ℂ = 0 := fun i j ↦
    (hf _ _).mp (by fin_cases i <;> fin_cases j <;> decide)
  have hsub : W₂ ≤ W₁ᗮ := Submodule.span_le.mpr fun _ hx ↦ mem_orth_span_set fun _ hy ↦ by
    rcases hy with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl
    · exact horth 0 0
    · exact horth 0 1
    · exact horth 0 2
    · exact horth 1 0
    · exact horth 1 1
    · exact horth 1 2
    · exact horth 2 0
    · exact horth 2 1
    · exact horth 2 2
  have hsum := Submodule.finrank_add_finrank_orthogonal W₁
  have hle3 : finrank ℂ W₁ + finrank ℂ W₂ ≤ 3 := by
    have := Submodule.finrank_mono hsub
    rw [finrank_euclideanSpace, Fintype.card_fin] at hsum; omega
  rcases le_or_gt (finrank ℂ W₁) 1 with h1 | h2
  · left; exact ⟨projEq_of_finrank_le_one h1 (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp)) (hf.ne_zero 0) (hf.ne_zero 1),
      projEq_of_finrank_le_one h1 (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp)) (hf.ne_zero 0) (hf.ne_zero 2)⟩
  · have hW₂ : finrank ℂ W₂ ≤ 1 := by omega
    right; exact ⟨projEq_of_finrank_le_one hW₂ (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp)) (hf.ne_zero 3) (hf.ne_zero 4),
      projEq_of_finrank_le_one hW₂ (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp)) (hf.ne_zero 3) (hf.ne_zero 5)⟩

/-- Errata counterexample for `K_{3,3} + P_3` (Appendix C.2, line 3489): contrary to the claim
that `\ket{v_7} = \ket{v_8}` in `P_3` eliminates `K_{3,3} + P_3` via Fact 1 (`HasLocalSpanning 6`),
`k33Graph ⊕g graphP3` admits an explicit `FOR(3)` satisfying `HasLocalSpanning 6`. -/
theorem k33_sum_graphP3_hasFOR3_with_hasLocalSpanning_6 :
    ∃ f : Fin 6 ⊕ Fin 8 → QuditSpace 3,
      IsFaithfulOrthogonalRep (k33Graph ⊕g graphP3) 3 f ∧ HasLocalSpanning 6 f := by
  let t₁ : Fin 6 → ℤ × ℤ × ℤ :=
    ![(1,1,2), (1,1,2), (1,1,2), (-4,-2,3), (-3,-1,2), (-2,-4,3)]
  let t₂ : Fin 8 → ℤ × ℤ × ℤ :=
    ![(1,0,0), (0,1,0), (0,0,1), (0,1,-1), (1,0,1), (1,1,0), (1,-1,-1), (1,-1,-1)]
  let e : Fin 6 ⊕ Fin 8 ≃ Fin 14 := finSumFinEquiv (m := 6) (n := 8)
  let t : Fin 14 → ℤ × ℤ × ℤ := Sum.elim t₁ t₂ ∘ e.symm
  let f₁ := fun i ↦ ket3 (t₁ i).1 (t₁ i).2.1 (t₁ i).2.2
  let f₂ := fun i ↦ ket3 (t₂ i).1 (t₂ i).2.1 (t₂ i).2.2
  have h1 := isFOR3_of_intVecs k33Graph t₁ (by decide)
  have h2 := isFOR3_of_intVecs graphP3 t₂ (by decide)
  have h12 : ∀ (u : Fin 6) (v : Fin 8), dotZ (t₁ u) (t₂ v) ≠ 0 := by decide
  have hf : IsFaithfulOrthogonalRep (k33Graph ⊕g graphP3) 3 (Sum.elim f₁ f₂) := by
    rintro (u | u) (v | v)
    · rw [SimpleGraph.sum_adj]; exact h1 u v
    · simp only [SimpleGraph.sum_adj, Sum.elim_inl, Sum.elim_inr, f₁, f₂,
        inner_ket3_int, false_iff, Int.cast_eq_zero]
      exact h12 u v
    · simp only [SimpleGraph.sum_adj, Sum.elim_inr, Sum.elim_inl, f₁, f₂,
        inner_ket3_int, false_iff, Int.cast_eq_zero]
      rw [show dotZ (t₂ u) (t₁ v) = dotZ (t₁ v) (t₂ u) by simp [dotZ]; ring]
      exact h12 v u
    · rw [SimpleGraph.sum_adj]; exact h2 u v
  have hsp14 := hasLocalSpanning_6_of_intVecs t (by decide)
  have heq : Sum.elim f₁ f₂ = (fun i ↦ ket3 (t i).1 (t i).2.1 (t i).2.2) ∘ e := by
    ext (u | u) <;> simp [t, f₁, f₂]
  refine ⟨Sum.elim f₁ f₂, hf, fun S hS ↦ ?_⟩
  rw [heq]
  have himg : ((fun i ↦ ket3 (t i).1 (t i).2.1 (t i).2.2) ∘ e) ''
      (S : Set (Fin 6 ⊕ Fin 8)) =
      (fun i ↦ ket3 (t i).1 (t i).2.1 (t i).2.2) ''
        ((S.map e.toEmbedding : Finset (Fin 14)) : Set (Fin 14)) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨e x, mem_coe.mpr (mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_map.mp (mem_coe.mp hi)
      exact ⟨x, hx, rfl⟩
  rw [himg]
  exact hsp14 (S.map e.toEmbedding) (by simpa using hS)

/-- The Petersen graph (unique `(3,5)`-cage, Figure 21). -/
abbrev petersenGraph : SimpleGraph (Fin 10) :=
  mkFinGraph (fun i j ↦ [(0,1),(1,2),(2,3),(3,4),(4,0),(3,9),(9,7),(7,5),(5,8),
    (8,6),(6,9),(2,8),(1,7),(0,6),(4,5)].any
      fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

/-- The Petersen graph is 3-regular. -/
theorem isRegularOfDegree_petersenGraph : petersenGraph.IsRegularOfDegree 3 :=
  isRegularOfDegree_fin (by decide)

/-- The Petersen graph is connected. -/
theorem connected_petersenGraph : petersenGraph.Connected :=
  connected_fin_of_paths ![[0], [0,1], [0,1,2], [0,4,3], [0,4], [0,4,5], [0,6], [0,1,7],
    [0,1,2,8], [0,4,3,9]] (by decide)

/-- Explicit `FOR(3)` of the Petersen graph from Eq. (22). -/
theorem hasFOR_petersenGraph_3 : HasFOR petersenGraph 3 :=
  ⟨_, isFOR3_of_intVecs petersenGraph
    ![(0,1,0), (1,0,0), (0,2,3), (2,3,-2), (1,0,1),
      (1,-1,-1), (2,0,1), (0,1,-1), (1,3,-2), (1,-2,-2)] (by decide)⟩

end Papers.arxiv_2509_26135
