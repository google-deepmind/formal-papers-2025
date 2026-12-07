module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, Natalya Ter-Saakov,
   Doron Zeilberger, "Cutting 4 by $n$ grids into two congruent pieces", arXiv:2510.16153 (v2),
   https://arxiv.org/abs/2510.16153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16153.CongruenceClassification

/-!
# Exact Small-$n$ Orbit Counts and Tie-Breaking Separation ($n \le 4$)

Implements decidable breadth-first grid connectivity (`isConnectedCellsBool`) and $8$-bit
left-two-column codes for complement-symmetric $4 \times n$ matrices ($2 \le n \le 4$), proving
exact counts for $n < 4$ (including $n = 3$, where `stipulatedGrahamCount 3 = 5` and
`grahamRectSymCutCount 3 = 5`) and $n = 4$ (`grahamMatrixCount 4 4 = 44`,
`grahamCutCount 4 4 = 22`, `stipulatedGrahamCount 4 = 14`, `grahamRectSymCutCount 4 = 12`,
`grahamGridAutCutCount 4 = 6`), as well as the canonical injections into congruent grid-cut
quotients under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2510_16153.stipulatedGrahamCount_three`,
  `Papers.arxiv_2510_16153.grahamRectSymCutCount_three`: exact counts $5$ and $5$ at $n = 3$.
- `Papers.arxiv_2510_16153.grahamMatrixCount_four_four`,
  `Papers.arxiv_2510_16153.grahamCutCount_four_four`,
  `Papers.arxiv_2510_16153.stipulatedGrahamCount_four`,
  `Papers.arxiv_2510_16153.grahamRectSymCutCount_four`,
  `Papers.arxiv_2510_16153.grahamGridAutCutCount_four`: exact counts $44, 22, 14, 12, 6$ at
  $n = 4$.
- `Papers.arxiv_2510_16153.stipulatedGrahamCount_eq_grahamRectSymCutCount_of_lt_four`: exact
  equality for $n < 4$.
- `Papers.arxiv_2510_16153.grahamRectSymCutCount_le_rectSymCongruentCutCount`,
  `Papers.arxiv_2510_16153.grahamGridAutCutCount_le_gridAutCongruentCutCount`: canonical
  injections of Graham cut symmetry classes into all congruent grid cut symmetry classes.

## Source correspondence
- `decoupage.tex` (`arXiv:2510.16153v2`): Introduction (lines 213–273, first `v2` OEIS terms
  $c_1 = 1, c_2 = 3, c_3 = 5, c_4 = 6$) and Section "The grammar" (lines 331–358,
  baseline symmetry-breaking stipulations on $4 \times n$ Graham matrices).

## Formalization notes
- `decoupage.tex` (`arXiv:2510.16153v2`, Section "The grammar",
  lines 331–358): equality between `stipulatedGrahamCount n` and `grahamRectSymCutCount n` holds
  for all $n < 4$ (`stipulatedGrahamCount_eq_grahamRectSymCutCount_of_lt_four`, including $5$ vs
  $5$ at $n = 3$), while baseline tie-breaking discrepancies start at $n = 4$ (not $n = 3$), where
  baseline stipulations 1 and 2 permit symmetry-equivalent pairs of distinct stipulated $4 \times 4$
  Graham matrices so `stipulatedGrahamCount 4 = 14` exceeds `grahamRectSymCutCount 4 = 12` and
  `grahamGridAutCutCount 4 = 6`.
-/

public section

namespace Papers.arxiv_2510_16153

open Combinatorics.Grid
open scoped Finset Sym2

section SmallGridEnumeration

private lemma fin2_cases' (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | _, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]

private def gridAdjNat (u v : ℕ × ℕ) : Bool :=
  (u.1 == v.1 && (u.2 + 1 == v.2 || v.2 + 1 == u.2)) ||
  (u.2 == v.2 && (u.1 + 1 == v.1 || v.1 + 1 == u.1))
private lemma gridAdjNat_iff {m n : ℕ} (u v : Fin m × Fin n) :
    gridAdjNat (u.1, u.2) (v.1, v.2) = true ↔ (rectGridGraph m n).Adj u v := by
  simp only [gridAdjNat, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Fin.ext_iff,
    rectGridGraph_adj_iff]
private def gridFlood (cells : List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, vis => vis
  | k + 1, vis =>
    let nxt := cells.filter fun u ↦ !vis.contains u && vis.any (gridAdjNat u)
    if nxt.isEmpty then vis else gridFlood cells k (vis ++ nxt)
private def isConnectedCellsBool (m n : ℕ) (p : Fin m → Fin n → Bool) : Bool :=
  match (((List.finRange m) ×ˢ (List.finRange n)).filter fun u ↦ p u.1 u.2).map
      fun u ↦ ((u.1 : ℕ), (u.2 : ℕ)) with
  | [] => false
  | cells@(r :: _) => cells.all fun u ↦ (gridFlood cells cells.length [r]).contains u
private lemma gridFlood_mono {cells : List (ℕ × ℕ)} :
    ∀ {j k : ℕ}, j ≤ k → ∀ {vis : List (ℕ × ℕ)} {u : ℕ × ℕ},
      u ∈ gridFlood cells j vis → u ∈ gridFlood cells k vis
  | 0, 0, _, _, _, hu => hu
  | 0, k + 1, _, _, _, hu => by
    dsimp only [gridFlood]; split_ifs
    · exact hu
    · exact gridFlood_mono (Nat.zero_le k) (List.mem_append_left _ hu)
  | _ + 1, 0, hjk, _, _, _ => False.elim (Nat.not_succ_le_zero _ hjk)
  | _ + 1, _ + 1, hjk, _, _, hu => by
    dsimp only [gridFlood] at hu ⊢; split_ifs at hu ⊢
    · exact hu
    · exact gridFlood_mono (Nat.le_of_succ_le_succ hjk) hu
private lemma gridFlood_reachable {m n : ℕ} {S : Finset (Fin m × Fin n)}
    {cells : List (ℕ × ℕ)} (hcells_S : ∀ x ∈ cells, ∃ u ∈ S, ((u.1 : ℕ), (u.2 : ℕ)) = x)
    (r : Fin m × Fin n) (hr : r ∈ S) :
    ∀ (k : ℕ) {vis : List (ℕ × ℕ)}, (∀ x ∈ vis, x ∈ cells) →
      (∀ (u : Fin m × Fin n) (hu : u ∈ S), ((u.1 : ℕ), (u.2 : ℕ)) ∈ vis →
        ((rectGridGraph m n).induce (S : Set _)).Reachable ⟨r, hr⟩ ⟨u, hu⟩) →
      ∀ (u : Fin m × Fin n) (hu : u ∈ S), ((u.1 : ℕ), (u.2 : ℕ)) ∈ gridFlood cells k vis →
        ((rectGridGraph m n).induce (S : Set _)).Reachable ⟨r, hr⟩ ⟨u, hu⟩
  | 0, _, _, hreach => hreach
  | k + 1, _, hvis, hreach => by
    dsimp only [gridFlood]; split_ifs with hemp; · exact hreach
    · refine gridFlood_reachable hcells_S r hr k
        (fun x hx ↦ (List.mem_append.mp hx).elim (hvis x) fun h ↦ (List.mem_filter.mp h).1)
        fun u hu hmem ↦ ?_
      rcases List.mem_append.mp hmem with h1 | h2; · exact hreach u hu h1
      · simp only [List.mem_filter, Bool.and_eq_true, List.any_eq_true] at h2
        obtain ⟨_, _, y, hy_vis, hadj⟩ := h2; obtain ⟨v, hvS, rfl⟩ := hcells_S y (hvis y hy_vis)
        rw [gridAdjNat_iff] at hadj; exact (hreach v hvS hy_vis).trans
          (SimpleGraph.Adj.reachable (by exact hadj.symm :
            ((rectGridGraph m n).induce (S : Set _)).Adj ⟨v, hvS⟩ ⟨u, hu⟩))
private lemma gridFlood_fixed_or_grow (cells : List (ℕ × ℕ)) :
    ∀ (k : ℕ) (vis : List (ℕ × ℕ)),
      (∃ j ≤ k, ∀ u ∈ cells, ∀ v ∈ gridFlood cells j vis,
        gridAdjNat u v = true → u ∈ gridFlood cells j vis) ∨
      vis.length + k ≤ (gridFlood cells k vis).length
  | 0, _ => Or.inr (by simp [gridFlood])
  | k + 1, vis => by
    dsimp only [gridFlood]; split_ifs with hemp
    · refine Or.inl ⟨0, Nat.zero_le _, fun u hu v hv hadj ↦ ?_⟩; by_contra hunot
      have hmem : u ∈ cells.filter fun x ↦ !vis.contains x && vis.any (gridAdjNat x) :=
        List.mem_filter.mpr ⟨hu, by
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not, List.any_eq_true]
          exact ⟨hunot, v, hv, hadj⟩⟩
      rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem] at hemp; exact hemp u hmem
    · rcases gridFlood_fixed_or_grow cells k
          (vis ++ cells.filter fun u ↦ !vis.contains u && vis.any (gridAdjNat u)) with
        ⟨j, hj, hfix⟩ | hlen
      · refine Or.inl ⟨j + 1, Nat.succ_le_succ hj, fun u hu v hv hadj ↦ ?_⟩
        dsimp only [gridFlood] at hv ⊢
        simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hv ⊢
        exact hfix u hu v hv hadj
      · right; rw [List.length_append] at hlen
        have : 0 < (cells.filter fun u ↦ !vis.contains u && vis.any (gridAdjNat u)).length := by
          rw [List.length_pos_iff]; simpa [List.isEmpty_iff] using hemp
        omega
private lemma gridFlood_nodup_sub (cells : List (ℕ × ℕ)) (hnodup : cells.Nodup) :
    ∀ (k : ℕ) {vis : List (ℕ × ℕ)}, vis.Nodup → (∀ x ∈ vis, x ∈ cells) →
      (gridFlood cells k vis).Nodup ∧ ∀ x ∈ gridFlood cells k vis, x ∈ cells
  | 0, _, hnd, hsub => ⟨hnd, hsub⟩
  | k + 1, vis, hnd, hsub => by
    dsimp only [gridFlood]; split_ifs with hemp
    · exact ⟨hnd, hsub⟩
    · refine gridFlood_nodup_sub cells hnodup k (List.nodup_append.mpr ⟨hnd, hnodup.filter _,
        fun x hx1 y hy1 heq ↦ ?_⟩) fun x hx ↦ (List.mem_append.mp hx).elim (hsub x)
          fun h ↦ (List.mem_filter.mp h).1
      subst heq; simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not] at hy1
      exact hy1.2.1 hx1
private lemma isConnectedCellsBool_iff {m n : ℕ} (S : Finset (Fin m × Fin n))
    (p : Fin m → Fin n → Bool) (hp : ∀ u : Fin m × Fin n, p u.1 u.2 = true ↔ u ∈ S) :
    isConnectedCellsBool m n p = true ↔
      ((rectGridGraph m n).induce (S : Set (Fin m × Fin n))).Connected := by
  dsimp only [isConnectedCellsBool]
  generalize hcells_def :
    (((List.finRange m) ×ˢ (List.finRange n)).filter fun u ↦ p u.1 u.2).map
      (fun u ↦ ((u.1 : ℕ), (u.2 : ℕ))) = cells
  have hcells_nd : cells.Nodup := by
    rw [← hcells_def]
    exact ((List.Nodup.product (List.nodup_finRange m) (List.nodup_finRange n)).filter _).map
      fun a b h ↦ Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)
  have hmem_cells : ∀ u : Fin m × Fin n, ((u.1 : ℕ), (u.2 : ℕ)) ∈ cells ↔ u ∈ S := fun u ↦ by
    rw [← hcells_def]
    simp only [List.mem_map, List.mem_filter, Prod.mk.injEq, Prod.exists, List.mem_product,
      List.mem_finRange, and_self, true_and, hp]
    exact ⟨fun ⟨a, b, hab, h1, h2⟩ ↦ by
      have ha : a = u.1 := Fin.ext h1; have hb : b = u.2 := Fin.ext h2
      subst ha hb; exact hab, fun hu ↦ ⟨u.1, u.2, hu, rfl, rfl⟩⟩
  have hcells_S : ∀ x ∈ cells, ∃ u ∈ S, ((u.1 : ℕ), (u.2 : ℕ)) = x := fun x hx ↦ by
    rw [← hcells_def] at hx
    simp only [List.mem_map, List.mem_filter, List.mem_product, List.mem_finRange,
      and_self, true_and, hp, Prod.exists] at hx
    obtain ⟨a, b, hab, rfl⟩ := hx; exact ⟨(a, b), hab, rfl⟩
  rcases hcells_eq : cells with _ | ⟨r₀, rest⟩
  · have hemp : S = ∅ := by ext u; simp [← hmem_cells, hcells_eq]
    subst hemp
    exact ⟨fun h ↦ by simp at h, fun h ↦ by simpa using h.nonempty⟩
  · simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]
    have hr₀_cells : r₀ ∈ cells := hcells_eq ▸ List.mem_cons_self
    obtain ⟨r, hrS, rfl⟩ := hcells_S r₀ hr₀_cells; refine ⟨fun hcov ↦ ?_, fun hconn x hx ↦ ?_⟩
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      exact ⟨⟨r, hrS⟩, fun ⟨u, hu⟩ ↦ gridFlood_reachable hcells_S r hrS cells.length
        (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hr₀_cells)
        (fun x _ hx ↦ by
          obtain ⟨h1, h2⟩ := Prod.mk.inj (List.mem_singleton.mp hx)
          cases Prod.ext (Fin.ext h1) (Fin.ext h2); exact SimpleGraph.Reachable.refl _)
        u hu (by
          have hmem : ((u.1 : ℕ), (u.2 : ℕ)) ∈ ((r.1 : ℕ), (r.2 : ℕ)) :: rest :=
            hcells_eq ▸ (hmem_cells u).mpr hu
          simpa only [hcells_eq] using hcov _ hmem)⟩
    · obtain ⟨u, huS, rfl⟩ := hcells_S x (hcells_eq ▸ hx)
      obtain ⟨hnd_f, hsub_f⟩ := gridFlood_nodup_sub cells hcells_nd cells.length
        (List.nodup_singleton _) (fun z hz ↦ (List.mem_singleton.mp hz) ▸ hr₀_cells)
      have hlen_le :
          (gridFlood cells cells.length [((r.1 : ℕ), (r.2 : ℕ))]).length ≤ cells.length :=
        (List.subperm_of_subset hnd_f hsub_f).length_le
      obtain ⟨j, hj, hfix⟩ : ∃ j ≤ cells.length, ∀ a ∈ cells,
          ∀ b ∈ gridFlood cells j [((r.1 : ℕ), (r.2 : ℕ))],
            gridAdjNat a b = true → a ∈ gridFlood cells j [((r.1 : ℕ), (r.2 : ℕ))] :=
        (gridFlood_fixed_or_grow cells cells.length [((r.1 : ℕ), (r.2 : ℕ))]).resolve_right
          (by simp; omega)
      have hwalk : ∀ {a b : {x : Fin m × Fin n // x ∈ S}},
          ((rectGridGraph m n).induce (S : Set (Fin m × Fin n))).Walk a b →
          ((a.1.1 : ℕ), (a.1.2 : ℕ)) ∈ gridFlood cells j [((r.1 : ℕ), (r.2 : ℕ))] →
          ((b.1.1 : ℕ), (b.1.2 : ℕ)) ∈ gridFlood cells j [((r.1 : ℕ), (r.2 : ℕ))] := by
        intro a b q; induction q with
        | nil => exact id
        | @cons a c b hadj q ih => intro ha; exact ih (hfix _ ((hmem_cells c.1).mpr c.2) _ ha
            ((gridAdjNat_iff c.1 a.1).mpr hadj.symm))
      obtain ⟨p⟩ := hconn.preconnected ⟨r, hrS⟩ ⟨u, huS⟩
      simpa only [hcells_eq] using gridFlood_mono hj
        (hwalk p (gridFlood_mono (Nat.zero_le j) (List.mem_singleton.mpr rfl)))
private lemma fin2_add_eq_one_iff (a b : Fin 2) : a + b = 1 ↔ a = 1 - b := by
  rcases fin2_cases' a with rfl | rfl <;> rcases fin2_cases' b with rfl | rfl <;> decide
private def isGrahamMatrixBool {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) : Bool :=
  (List.finRange m).all (fun i ↦ (List.finRange n).all fun j ↦ M i j + M i.rev j.rev == 1) &&
    isConnectedCellsBool m n (fun i j ↦ M i j == 0)
private lemma isGrahamMatrixBool_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    isGrahamMatrixBool M = true ↔ IsGrahamMatrix M := by
  have hconn := isConnectedCellsBool_iff (zeroCells M) (fun i j ↦ M i j == 0)
    (fun u ↦ by simp [mem_zeroCells])
  rw [isGrahamMatrix_def, isComplementSymmetric_def, ← hconn]
  simp only [isGrahamMatrixBool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_true_left, beq_iff_eq, fin2_add_eq_one_iff]
  exact ⟨fun ⟨hcs, h0⟩ ↦
      ⟨hcs, h0, (IsComplementSymmetric.connected_oneCells_iff hcs).mpr (hconn.mp h0)⟩,
    fun ⟨hcs, h0, _⟩ ↦ ⟨hcs, h0⟩⟩
private def bitFin2 (w : Fin 256) (k : ℕ) : Fin 2 := if w.1.testBit k then 1 else 0
private def codeOfMat8 {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin 4) (Fin n) (Fin 2)) : Fin 256 :=
  ⟨(M 0 ⟨0, by omega⟩ : ℕ) + (M 0 ⟨1, by omega⟩ : ℕ) * 2 +
    (M 1 ⟨0, by omega⟩ : ℕ) * 4 + (M 1 ⟨1, by omega⟩ : ℕ) * 8 +
    (M 2 ⟨0, by omega⟩ : ℕ) * 16 + (M 2 ⟨1, by omega⟩ : ℕ) * 32 +
    (M 3 ⟨0, by omega⟩ : ℕ) * 64 + (M 3 ⟨1, by omega⟩ : ℕ) * 128, by
    have := (M 0 ⟨0, by omega⟩).2; have := (M 0 ⟨1, by omega⟩).2; have := (M 1 ⟨0, by omega⟩).2
    have := (M 1 ⟨1, by omega⟩).2; have := (M 2 ⟨0, by omega⟩).2; have := (M 2 ⟨1, by omega⟩).2
    have := (M 3 ⟨0, by omega⟩).2; have := (M 3 ⟨1, by omega⟩).2; omega⟩
private lemma bitFin2_pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Fin 2) (k : Fin 8) :
    (if ((b0 : ℕ) + (b1 : ℕ) * 2 + (b2 : ℕ) * 4 + (b3 : ℕ) * 8 +
         (b4 : ℕ) * 16 + (b5 : ℕ) * 32 + (b6 : ℕ) * 64 + (b7 : ℕ) * 128).testBit (k : ℕ)
     then (1 : Fin 2) else 0) = ![b0, b1, b2, b3, b4, b5, b6, b7] k := by
  have hb0 := b0.2; have hb1 := b1.2; have hb2 := b2.2; have hb3 := b3.2
  have hb4 := b4.2; have hb5 := b5.2; have hb6 := b6.2; have hb7 := b7.2
  rw [Nat.testBit_eq_decide_div_mod_eq]
  fin_cases k
  · rcases fin2_cases' b0 with rfl | rfl <;> simp <;> omega
  · rcases fin2_cases' b1 with rfl | rfl <;> simp <;> omega
  · rcases fin2_cases' b2 with rfl | rfl <;> simp <;> omega
  · rcases fin2_cases' b3 with rfl | rfl <;> simp <;> omega
  · rcases fin2_cases' b4 with rfl | rfl <;> simp <;> omega
  · rcases fin2_cases' b5 with rfl | rfl <;> simp <;> omega
  · rcases fin2_cases' b6 with rfl | rfl <;> simp <;> omega
  · rcases fin2_cases' b7 with rfl | rfl <;> simp <;> omega
private lemma bitFin2_codeOfMat8 {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin 4) (Fin n) (Fin 2))
    (i : Fin 4) (j : Fin n) (hj : (j : ℕ) < 2) :
    bitFin2 (codeOfMat8 hn M) (2 * (i : ℕ) + (j : ℕ)) = M i j := by
  have h := bitFin2_pack8 (M 0 ⟨0, by omega⟩) (M 0 ⟨1, by omega⟩) (M 1 ⟨0, by omega⟩)
    (M 1 ⟨1, by omega⟩) (M 2 ⟨0, by omega⟩) (M 2 ⟨1, by omega⟩) (M 3 ⟨0, by omega⟩)
    (M 3 ⟨1, by omega⟩) ⟨2 * (i : ℕ) + (j : ℕ), by omega⟩
  rw [show bitFin2 (codeOfMat8 hn M) (2 * (i : ℕ) + (j : ℕ)) = _ from h]
  rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1) with hj0 | hj1
  · have hidx : (⟨2 * (i : ℕ) + (j : ℕ), by omega⟩ : Fin 8) = ⟨2 * (i : ℕ) + 0, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hj' : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hidx, congrArg (M i) hj']; fin_cases i <;> rfl
  · have hidx : (⟨2 * (i : ℕ) + (j : ℕ), by omega⟩ : Fin 8) = ⟨2 * (i : ℕ) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hj' : j = ⟨1, by omega⟩ := Fin.ext hj1
    rw [hidx, congrArg (M i) hj']; fin_cases i <;> rfl
private def matOfCode8 (n : ℕ) (w : Fin 256) : Matrix (Fin 4) (Fin n) (Fin 2) :=
  Matrix.of fun i j ↦ if (j : ℕ) < 2 then bitFin2 w (2 * (i : ℕ) + (j : ℕ))
    else 1 - bitFin2 w (2 * (i.rev : ℕ) + (j.rev : ℕ))
private lemma bitFin2_val (w : Fin 256) (k : ℕ) : (bitFin2 w k : ℕ) = (w.1 / 2 ^ k) % 2 := by
  simp only [bitFin2, Nat.testBit_eq_decide_div_mod_eq]; split_ifs with h
  · simp only [decide_eq_true_eq] at h; exact h.symm
  · simp only [decide_eq_true_eq] at h; omega
private lemma fin2_val_one_sub (x : Fin 2) : ((1 - x : Fin 2) : ℕ) = 1 - (x : ℕ) := by
  rcases fin2_cases' x with rfl | rfl <;> rfl
private lemma matOfCode8_val (n : ℕ) (w : Fin 256) (i : Fin 4) (j : Fin n) :
    (matOfCode8 n w i j : ℕ) =
      if (j : ℕ) < 2 then (w.1 / 2 ^ (2 * (i : ℕ) + (j : ℕ))) % 2
      else 1 - (w.1 / 2 ^ (2 * (3 - (i : ℕ)) + (n - 1 - (j : ℕ)))) % 2 := by
  have hi : (i.rev : ℕ) = 3 - (i : ℕ) := by rw [Fin.val_rev]; have := i.isLt; omega
  have hj : (j.rev : ℕ) = n - 1 - (j : ℕ) := by rw [Fin.val_rev]; have := j.isLt; omega
  simp only [matOfCode8, Matrix.of_apply]; split_ifs
  · exact bitFin2_val w _
  · rw [fin2_val_one_sub, bitFin2_val, hi, hj]
private lemma matOfCode8_codeOfMat8 {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    {M : Matrix (Fin 4) (Fin n) (Fin 2)} (hM : IsGrahamMatrix M) :
    matOfCode8 n (codeOfMat8 hn2 M) = M := by
  refine Matrix.ext fun i j ↦ ?_; simp only [matOfCode8, Matrix.of_apply]; split_ifs with hj
  · exact bitFin2_codeOfMat8 hn2 M i j hj
  · rw [bitFin2_codeOfMat8 hn2 M i.rev j.rev (by simp; omega), hM.1 i j]
private def filterValidCodes8 (n : ℕ) : Finset (Fin 256) :=
  (Finset.univ : Finset (Fin 256)).filter fun w ↦ isGrahamMatrixBool (matOfCode8 n w) = true
private lemma grahamMatrices_four_eq {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    grahamMatrices 4 n = (filterValidCodes8 n).image (matOfCode8 n) := by
  ext M; simp only [filterValidCodes8, mem_grahamMatrices, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, isGrahamMatrixBool_iff]
  exact ⟨fun hM ↦ ⟨codeOfMat8 hn2 M, by rwa [matOfCode8_codeOfMat8 hn2 hn4 hM],
    matOfCode8_codeOfMat8 hn2 hn4 hM⟩, fun ⟨w, hw, hEq⟩ ↦ hEq ▸ hw⟩
private def gridAdj16 (u v : ℕ) : Bool :=
  (u + 1 == v && u % 4 < 3) || (v + 1 == u && v % 4 < 3) || u + 4 == v || v + 4 == u
private lemma gridAdj16_iff {n : ℕ} (hn : n ≤ 4) (u v : Fin 4 × Fin n) :
    gridAdj16 (4 * (u.1 : ℕ) + (u.2 : ℕ)) (4 * (v.1 : ℕ) + (v.2 : ℕ)) = true ↔
      (rectGridGraph 4 n).Adj u v := by
  have hu1 := u.1.isLt; have hu2 := u.2.isLt; have hv1 := v.1.isLt; have hv2 := v.2.isLt
  simp only [gridAdj16, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    rectGridGraph_adj_iff, Fin.ext_iff]
  omega
private def gridFlood16 (cells : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, vis => vis
  | k + 1, vis =>
    let nxt := cells.filter fun u ↦ !vis.contains u && vis.any (gridAdj16 u)
    if nxt.isEmpty then vis else gridFlood16 cells k (vis ++ nxt)
private def isConnectedCells16 (cells : List ℕ) : Bool :=
  match cells with
  | [] => false
  | r :: _ => cells.all fun u ↦ (gridFlood16 cells cells.length [r]).contains u
private lemma gridFlood16_mono {cells : List ℕ} :
    ∀ {j k : ℕ}, j ≤ k → ∀ {vis : List ℕ} {u : ℕ},
      u ∈ gridFlood16 cells j vis → u ∈ gridFlood16 cells k vis
  | 0, 0, _, _, _, hu => hu
  | 0, k + 1, _, _, _, hu => by
    dsimp only [gridFlood16]; split_ifs
    · exact hu
    · exact gridFlood16_mono (Nat.zero_le k) (List.mem_append_left _ hu)
  | _ + 1, 0, hjk, _, _, _ => False.elim (Nat.not_succ_le_zero _ hjk)
  | _ + 1, _ + 1, hjk, _, _, hu => by
    dsimp only [gridFlood16] at hu ⊢; split_ifs at hu ⊢
    · exact hu
    · exact gridFlood16_mono (Nat.le_of_succ_le_succ hjk) hu
private lemma gridFlood16_reachable {n : ℕ} (hn : n ≤ 4) {S : Finset (Fin 4 × Fin n)}
    {cells : List ℕ} (hcells_S : ∀ x ∈ cells, ∃ u ∈ S, 4 * (u.1 : ℕ) + (u.2 : ℕ) = x)
    (r : Fin 4 × Fin n) (hr : r ∈ S) :
    ∀ (k : ℕ) {vis : List ℕ}, (∀ x ∈ vis, x ∈ cells) →
      (∀ (u : Fin 4 × Fin n) (hu : u ∈ S), 4 * (u.1 : ℕ) + (u.2 : ℕ) ∈ vis →
        ((rectGridGraph 4 n).induce (S : Set _)).Reachable ⟨r, hr⟩ ⟨u, hu⟩) →
      ∀ (u : Fin 4 × Fin n) (hu : u ∈ S), 4 * (u.1 : ℕ) + (u.2 : ℕ) ∈ gridFlood16 cells k vis →
        ((rectGridGraph 4 n).induce (S : Set _)).Reachable ⟨r, hr⟩ ⟨u, hu⟩
  | 0, _, _, hreach => hreach
  | k + 1, _, hvis, hreach => by
    dsimp only [gridFlood16]; split_ifs with hemp; · exact hreach
    · refine gridFlood16_reachable hn hcells_S r hr k
        (fun x hx ↦ (List.mem_append.mp hx).elim (hvis x) fun h ↦ (List.mem_filter.mp h).1)
        fun u hu hmem ↦ ?_
      rcases List.mem_append.mp hmem with h1 | h2; · exact hreach u hu h1
      · simp only [List.mem_filter, Bool.and_eq_true, List.any_eq_true] at h2
        obtain ⟨_, _, y, hy_vis, hadj⟩ := h2; obtain ⟨v, hvS, rfl⟩ := hcells_S y (hvis y hy_vis)
        rw [gridAdj16_iff hn] at hadj; exact (hreach v hvS hy_vis).trans
          (SimpleGraph.Adj.reachable (by exact hadj.symm :
            ((rectGridGraph 4 n).induce (S : Set _)).Adj ⟨v, hvS⟩ ⟨u, hu⟩))
private lemma gridFlood16_fixed_or_grow (cells : List ℕ) :
    ∀ (k : ℕ) (vis : List ℕ),
      (∃ j ≤ k, ∀ u ∈ cells, ∀ v ∈ gridFlood16 cells j vis,
        gridAdj16 u v = true → u ∈ gridFlood16 cells j vis) ∨
      vis.length + k ≤ (gridFlood16 cells k vis).length
  | 0, _ => Or.inr (by simp [gridFlood16])
  | k + 1, vis => by
    dsimp only [gridFlood16]; split_ifs with hemp
    · refine Or.inl ⟨0, Nat.zero_le _, fun u hu v hv hadj ↦ ?_⟩; by_contra hunot
      have hmem : u ∈ cells.filter fun x ↦ !vis.contains x && vis.any (gridAdj16 x) :=
        List.mem_filter.mpr ⟨hu, by
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not, List.any_eq_true]
          exact ⟨hunot, v, hv, hadj⟩⟩
      rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem] at hemp; exact hemp u hmem
    · rcases gridFlood16_fixed_or_grow cells k
          (vis ++ cells.filter fun u ↦ !vis.contains u && vis.any (gridAdj16 u)) with
        ⟨j, hj, hfix⟩ | hlen
      · refine Or.inl ⟨j + 1, Nat.succ_le_succ hj, fun u hu v hv hadj ↦ ?_⟩
        dsimp only [gridFlood16] at hv ⊢
        simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hv ⊢
        exact hfix u hu v hv hadj
      · right; rw [List.length_append] at hlen
        have : 0 < (cells.filter fun u ↦ !vis.contains u && vis.any (gridAdj16 u)).length := by
          rw [List.length_pos_iff]; simpa [List.isEmpty_iff] using hemp
        omega
private lemma gridFlood16_nodup_sub (cells : List ℕ) (hnodup : cells.Nodup) :
    ∀ (k : ℕ) {vis : List ℕ}, vis.Nodup → (∀ x ∈ vis, x ∈ cells) →
      (gridFlood16 cells k vis).Nodup ∧ ∀ x ∈ gridFlood16 cells k vis, x ∈ cells
  | 0, _, hnd, hsub => ⟨hnd, hsub⟩
  | k + 1, vis, hnd, hsub => by
    dsimp only [gridFlood16]; split_ifs with hemp
    · exact ⟨hnd, hsub⟩
    · refine gridFlood16_nodup_sub cells hnodup k (List.nodup_append.mpr ⟨hnd, hnodup.filter _,
        fun x hx1 y hy1 heq ↦ ?_⟩) fun x hx ↦ (List.mem_append.mp hx).elim (hsub x)
          fun h ↦ (List.mem_filter.mp h).1
      subst heq; simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not] at hy1
      exact hy1.2.1 hx1
private lemma isConnectedCells16_iff {n : ℕ} (hn : n ≤ 4) (S : Finset (Fin 4 × Fin n))
    (cells : List ℕ) (hnd : cells.Nodup)
    (hmem : ∀ u : Fin 4 × Fin n, 4 * (u.1 : ℕ) + (u.2 : ℕ) ∈ cells ↔ u ∈ S)
    (hcells_S : ∀ x ∈ cells, ∃ u ∈ S, 4 * (u.1 : ℕ) + (u.2 : ℕ) = x) :
    isConnectedCells16 cells = true ↔
      ((rectGridGraph 4 n).induce (S : Set (Fin 4 × Fin n))).Connected := by
  dsimp only [isConnectedCells16]; rcases hcells_eq : cells with _ | ⟨r₀, rest⟩
  · have hemp : S = ∅ := by ext u; simp [← hmem, hcells_eq]
    subst hemp; exact ⟨fun h ↦ by simp at h, fun h ↦ by simpa using h.nonempty⟩
  · simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]
    have hr₀_cells : r₀ ∈ cells := hcells_eq ▸ List.mem_cons_self
    obtain ⟨r, hrS, rfl⟩ := hcells_S r₀ hr₀_cells; refine ⟨fun hcov ↦ ?_, fun hconn x hx ↦ ?_⟩
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      exact ⟨⟨r, hrS⟩, fun ⟨u, hu⟩ ↦ gridFlood16_reachable hn hcells_S r hrS cells.length
        (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hr₀_cells)
        (fun x _ hx ↦ by
          have := r.1.isLt; have := r.2.isLt; have := x.1.isLt; have := x.2.isLt
          have h1 := List.mem_singleton.mp hx
          have hux : x = r := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          subst hux; exact SimpleGraph.Reachable.refl _)
        u hu (by
          have hm : 4 * (u.1 : ℕ) + (u.2 : ℕ) ∈ (4 * (r.1 : ℕ) + (r.2 : ℕ)) :: rest :=
            hcells_eq ▸ (hmem u).mpr hu
          simpa only [hcells_eq] using hcov _ hm)⟩
    · obtain ⟨u, huS, rfl⟩ := hcells_S x (hcells_eq ▸ hx)
      obtain ⟨hnd_f, hsub_f⟩ := gridFlood16_nodup_sub cells hnd cells.length
        (List.nodup_singleton _) (fun z hz ↦ (List.mem_singleton.mp hz) ▸ hr₀_cells)
      have hlen_le :
          (gridFlood16 cells cells.length [4 * (r.1 : ℕ) + (r.2 : ℕ)]).length ≤ cells.length :=
        (List.subperm_of_subset hnd_f hsub_f).length_le
      obtain ⟨j, hj, hfix⟩ : ∃ j ≤ cells.length, ∀ a ∈ cells,
          ∀ b ∈ gridFlood16 cells j [4 * (r.1 : ℕ) + (r.2 : ℕ)],
            gridAdj16 a b = true → a ∈ gridFlood16 cells j [4 * (r.1 : ℕ) + (r.2 : ℕ)] :=
        (gridFlood16_fixed_or_grow cells cells.length
          [4 * (r.1 : ℕ) + (r.2 : ℕ)]).resolve_right (by simp; omega)
      have hwalk : ∀ {a b : {x : Fin 4 × Fin n // x ∈ S}},
          ((rectGridGraph 4 n).induce (S : Set (Fin 4 × Fin n))).Walk a b →
          4 * (a.1.1 : ℕ) + (a.1.2 : ℕ) ∈
            gridFlood16 cells j [4 * (r.1 : ℕ) + (r.2 : ℕ)] →
          4 * (b.1.1 : ℕ) + (b.1.2 : ℕ) ∈
            gridFlood16 cells j [4 * (r.1 : ℕ) + (r.2 : ℕ)] := by
        intro a b q; induction q with
        | nil => exact id
        | @cons a c b hadj q ih => intro ha; exact ih (hfix _ ((hmem c.1).mpr c.2) _ ha
            ((gridAdj16_iff hn c.1 a.1).mpr hadj.symm))
      obtain ⟨p⟩ := hconn.preconnected ⟨r, hrS⟩ ⟨u, huS⟩
      simpa only [hcells_eq] using gridFlood16_mono hj
        (hwalk p (gridFlood16_mono (Nat.zero_le j) (List.mem_singleton.mpr rfl)))
private def symOk8 (n w : ℕ) : Bool :=
  let b0 := w % 2 == 1; let b1 := (w / 2) % 2 == 1; let b2 := (w / 4) % 2 == 1
  let b3 := (w / 8) % 2 == 1; let b4 := (w / 16) % 2 == 1; let b5 := (w / 32) % 2 == 1
  let b6 := (w / 64) % 2 == 1; let b7 := (w / 128) % 2 == 1
  match n with
  | 2 => (b0 != b7) && (b1 != b6) && (b2 != b5) && (b3 != b4)
  | 3 => (b1 != b7) && (b3 != b5)
  | 4 => true
  | _ => false
private def col01ZeroCells (w : ℕ) : List ℕ :=
  (if w % 2 == 0 then [0] else []) ++ (if (w / 2) % 2 == 0 then [1] else []) ++
  (if (w / 4) % 2 == 0 then [4] else []) ++ (if (w / 8) % 2 == 0 then [5] else []) ++
  (if (w / 16) % 2 == 0 then [8] else []) ++ (if (w / 32) % 2 == 0 then [9] else []) ++
  (if (w / 64) % 2 == 0 then [12] else []) ++ (if (w / 128) % 2 == 0 then [13] else [])
private def col2ZeroCells3 (w : ℕ) : List ℕ :=
  (if (w / 64) % 2 == 1 then [2] else []) ++ (if (w / 16) % 2 == 1 then [6] else []) ++
  (if (w / 4) % 2 == 1 then [10] else []) ++ (if w % 2 == 1 then [14] else [])
private def cols23ZeroCells4 (w : ℕ) : List ℕ :=
  (if (w / 128) % 2 == 1 then [2] else []) ++ (if (w / 64) % 2 == 1 then [3] else []) ++
  (if (w / 32) % 2 == 1 then [6] else []) ++ (if (w / 16) % 2 == 1 then [7] else []) ++
  (if (w / 8) % 2 == 1 then [10] else []) ++ (if (w / 4) % 2 == 1 then [11] else []) ++
  (if (w / 2) % 2 == 1 then [14] else []) ++ (if w % 2 == 1 then [15] else [])
private def zeroCellsList8 (n w : ℕ) : List ℕ :=
  match n with
  | 2 => col01ZeroCells w
  | 3 => col01ZeroCells w ++ col2ZeroCells3 w
  | 4 => col01ZeroCells w ++ cols23ZeroCells4 w
  | _ => []
private def isValidCodeNat (n w : ℕ) : Bool :=
  symOk8 n w && isConnectedCells16 (zeroCellsList8 n w)
private lemma mem_cond_sing {p : Bool} {a x : ℕ} :
    x ∈ (if p then [a] else []) ↔ x = a ∧ p = true := by
  cases p <;> simp
private lemma mem_col01ZeroCells_mod4 {w x : ℕ} (hx : x ∈ col01ZeroCells w) : x % 4 < 2 := by
  simp only [col01ZeroCells, List.mem_append, mem_cond_sing] at hx
  rcases hx with (((((((⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) |
    ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) <;> decide
private lemma mem_col2ZeroCells3_mod4 {w x : ℕ} (hx : x ∈ col2ZeroCells3 w) : x % 4 = 2 := by
  simp only [col2ZeroCells3, List.mem_append, mem_cond_sing] at hx
  rcases hx with (((⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) <;> decide
private lemma mem_cols23ZeroCells4_mod4 {w x : ℕ} (hx : x ∈ cols23ZeroCells4 w) : 2 ≤ x % 4 := by
  simp only [cols23ZeroCells4, List.mem_append, mem_cond_sing] at hx
  rcases hx with (((((((⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) |
    ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) <;> decide
private lemma nodup_cond_cons {p : Bool} {a : ℕ} {l : List ℕ} (hl : l.Nodup)
    (ha : ∀ x ∈ l, a < x) : ((if p then [a] else []) ++ l).Nodup := by
  cases p with
  | false => simpa using hl
  | true =>
    simp only [↓reduceIte, List.singleton_append, List.nodup_cons, hl, and_true]
    intro h; exact absurd (ha a h) (Nat.lt_irrefl a)
private lemma nodup_col01ZeroCells (w : ℕ) : (col01ZeroCells w).Nodup := by
  unfold col01ZeroCells
  simp only [List.append_assoc]
  refine nodup_cond_cons (nodup_cond_cons (nodup_cond_cons (nodup_cond_cons
    (nodup_cond_cons (nodup_cond_cons (nodup_cond_cons (by cases _ : (w / 128) % 2 == 0 <;> simp)
      fun x hx ↦ by rw [mem_cond_sing] at hx; omega)
      fun x hx ↦ by simp only [List.mem_append, mem_cond_sing] at hx; omega)
      fun x hx ↦ by simp only [List.mem_append, mem_cond_sing] at hx; omega)
      fun x hx ↦ by simp only [List.mem_append, mem_cond_sing] at hx; omega)
      fun x hx ↦ by simp only [List.mem_append, mem_cond_sing] at hx; omega)
      fun x hx ↦ by simp only [List.mem_append, mem_cond_sing] at hx; omega)
      fun x hx ↦ by simp only [List.mem_append, mem_cond_sing] at hx; omega
private lemma nodup_col2ZeroCells3 (w : ℕ) : (col2ZeroCells3 w).Nodup := by
  unfold col2ZeroCells3; simp only [List.append_assoc]
  refine nodup_cond_cons (nodup_cond_cons (nodup_cond_cons (by cases _ : w % 2 == 1 <;> simp)
    fun x hx ↦ by rw [mem_cond_sing] at hx; omega)
    fun x hx ↦ by simp only [List.mem_append, mem_cond_sing] at hx; omega)
    fun x hx ↦ by simp only [List.mem_append, mem_cond_sing] at hx; omega
private lemma nodup_cols23ZeroCells4 (w : ℕ) : (cols23ZeroCells4 w).Nodup := by
  unfold cols23ZeroCells4; simp only [List.append_assoc]
  refine nodup_cond_cons (nodup_cond_cons (nodup_cond_cons (nodup_cond_cons
    (nodup_cond_cons (nodup_cond_cons (nodup_cond_cons (by cases _ : w % 2 == 1 <;> simp)
      fun x hx ↦ by rw [mem_cond_sing] at hx; omega)
      fun x hx ↦ by simp only [List.mem_append, mem_cond_sing] at hx; omega)
      fun x hx ↦ by simp only [List.mem_append, mem_cond_sing] at hx; omega)
      fun x hx ↦ by simp only [List.mem_append, mem_cond_sing] at hx; omega)
      fun x hx ↦ by simp only [List.mem_append, mem_cond_sing] at hx; omega)
      fun x hx ↦ by simp only [List.mem_append, mem_cond_sing] at hx; omega)
      fun x hx ↦ by simp only [List.mem_append, mem_cond_sing] at hx; omega
private lemma zeroCellsList8_nodup {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (w : ℕ) :
    (zeroCellsList8 n w).Nodup := by
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl
  · exact nodup_col01ZeroCells w
  · exact List.nodup_append.mpr ⟨nodup_col01ZeroCells w, nodup_col2ZeroCells3 w, fun x hx y hy hxy ↦
      by subst hxy; have := mem_col01ZeroCells_mod4 hx; have := mem_col2ZeroCells3_mod4 hy; omega⟩
  · exact List.nodup_append.mpr ⟨nodup_col01ZeroCells w, nodup_cols23ZeroCells4 w,
      fun x hx y hy hxy ↦ by
        subst hxy; have := mem_col01ZeroCells_mod4 hx; have := mem_cols23ZeroCells4_mod4 hy; omega⟩
private lemma mod2_beq_one_ne_iff {a b : ℕ} : (a % 2 == 1) ≠ (b % 2 == 1) ↔ a % 2 ≠ b % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb]
private lemma symOk8_iff {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (w : Fin 256) :
    symOk8 n w.1 = true ↔ IsComplementSymmetric (matOfCode8 n w) := by
  rw [isComplementSymmetric_def]
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl
  · simp only [symOk8, Bool.and_eq_true, bne_iff_ne, mod2_beq_one_ne_iff]
    have hmat : ∀ (i : Fin 4) (j : Fin 2),
        matOfCode8 2 w i j = 1 - matOfCode8 2 w i.rev j.rev ↔
          (w.1 / 2 ^ (2 * (i : ℕ) + (j : ℕ))) % 2 ≠
            (w.1 / 2 ^ (2 * (i.rev : ℕ) + (j.rev : ℕ))) % 2 := fun i j ↦ by
      rw [Fin.ext_iff, fin2_val_one_sub, matOfCode8_val, matOfCode8_val]
      simp only [show (j : ℕ) < 2 from j.isLt, show (j.rev : ℕ) < 2 from j.rev.isLt, ↓reduceIte]
      omega
    constructor
    · rintro ⟨⟨⟨h07, h16⟩, h25⟩, h34⟩ i j; rw [hmat]
      fin_cases i <;> fin_cases j <;> norm_num [Fin.val_rev] at h07 h16 h25 h34 ⊢ <;> omega
    · intro h
      have e00 := (hmat 0 0).mp (h 0 0); have e01 := (hmat 0 1).mp (h 0 1)
      have e10 := (hmat 1 0).mp (h 1 0); have e11 := (hmat 1 1).mp (h 1 1)
      norm_num [Fin.val_rev] at e00 e01 e10 e11
      exact ⟨⟨⟨e00, e01⟩, e10⟩, e11⟩
  · simp only [symOk8, Bool.and_eq_true, bne_iff_ne, mod2_beq_one_ne_iff]
    constructor
    · rintro ⟨h17, h35⟩ i j
      rw [Fin.ext_iff, fin2_val_one_sub, matOfCode8_val, matOfCode8_val]
      fin_cases i <;> fin_cases j <;> norm_num [Fin.val_rev] at h17 h35 ⊢ <;> omega
    · intro h
      have h01 := congrArg Fin.val (h 0 1); have h11 := congrArg Fin.val (h 1 1)
      rw [fin2_val_one_sub, matOfCode8_val, matOfCode8_val] at h01 h11
      norm_num [Fin.val_rev] at h01 h11
      exact ⟨by omega, by omega⟩
  · simp only [symOk8, true_iff]; intro i j
    rw [Fin.ext_iff, fin2_val_one_sub, matOfCode8_val, matOfCode8_val]
    have hi := i.isLt; have hj := j.isLt
    have hirev : (i.rev : ℕ) = 3 - (i : ℕ) := by rw [Fin.val_rev]; omega
    have hjrev : (j.rev : ℕ) = 3 - (j : ℕ) := by rw [Fin.val_rev]; omega
    split_ifs with hj1 hj2
    · omega
    · rw [show 2 * (3 - (i.rev : ℕ)) + (4 - 1 - (j.rev : ℕ)) = 2 * (i : ℕ) + (j : ℕ) by omega]
      omega
    · rw [show 2 * (3 - (i : ℕ)) + (4 - 1 - (j : ℕ)) = 2 * (i.rev : ℕ) + (j.rev : ℕ) by omega]
    · omega
private lemma zeroCellsList8_mem_iff {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (w : Fin 256)
    (u : Fin 4 × Fin n) :
    4 * (u.1 : ℕ) + (u.2 : ℕ) ∈ zeroCellsList8 n w.1 ↔ u ∈ zeroCells (matOfCode8 n w) := by
  rcases u with ⟨i, j⟩
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl
  · fin_cases i <;> fin_cases j <;>
      · rw [mem_zeroCells, Fin.ext_iff, matOfCode8_val]
        simp only [zeroCellsList8, col01ZeroCells, List.mem_append, mem_cond_sing]
        simp only [beq_iff_eq]
        norm_num
  · fin_cases i <;> fin_cases j <;>
      · rw [mem_zeroCells, Fin.ext_iff, matOfCode8_val]
        simp only [zeroCellsList8, col01ZeroCells, col2ZeroCells3, List.mem_append, mem_cond_sing]
        simp only [beq_iff_eq]
        first | (norm_num; done) | (norm_num; omega)
  · fin_cases i <;> fin_cases j <;>
      · rw [mem_zeroCells, Fin.ext_iff, matOfCode8_val]
        simp only [zeroCellsList8, col01ZeroCells, cols23ZeroCells4, List.mem_append,
          mem_cond_sing]
        simp only [beq_iff_eq]
        first | (norm_num; done) | (norm_num; omega)
private lemma zeroCellsList8_exists {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (w : Fin 256)
    {x : ℕ} (hx : x ∈ zeroCellsList8 n w.1) :
    ∃ u : Fin 4 × Fin n, u ∈ zeroCells (matOfCode8 n w) ∧ 4 * (u.1 : ℕ) + (u.2 : ℕ) = x := by
  have hlt : x < 16 ∧ x % 4 < n := by
    rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl
    · simp only [zeroCellsList8, col01ZeroCells, List.mem_append, mem_cond_sing] at hx
      rcases hx with (((((((⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) |
        ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) <;> decide
    · simp only [zeroCellsList8, col01ZeroCells, col2ZeroCells3, List.mem_append,
        mem_cond_sing] at hx
      rcases hx with (((((((⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) |
        ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) | (((⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) <;>
        decide
    · simp only [zeroCellsList8, col01ZeroCells, cols23ZeroCells4, List.mem_append,
        mem_cond_sing] at hx
      rcases hx with (((((((⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) |
        ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) | (((((((⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩) |
        ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩) <;> decide
  let u : Fin 4 × Fin n := (⟨x / 4, by omega⟩, ⟨x % 4, hlt.2⟩)
  have hu_eq : 4 * (u.1 : ℕ) + (u.2 : ℕ) = x := by dsimp [u]; omega
  exact ⟨u, (zeroCellsList8_mem_iff hn2 hn4 w u).mp (hu_eq ▸ hx), hu_eq⟩
private lemma isValidCodeNat_iff {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (w : Fin 256) :
    isValidCodeNat n w.1 = true ↔ IsGrahamMatrix (matOfCode8 n w) := by
  have hconn := isConnectedCells16_iff hn4 (zeroCells (matOfCode8 n w))
    (zeroCellsList8 n w.1) (zeroCellsList8_nodup hn2 hn4 w.1)
    (zeroCellsList8_mem_iff hn2 hn4 w) (fun x hx ↦ zeroCellsList8_exists hn2 hn4 w hx)
  rw [isValidCodeNat, Bool.and_eq_true, symOk8_iff hn2 hn4 w, hconn, isGrahamMatrix_def]
  exact ⟨fun ⟨hcs, hc0⟩ ↦ ⟨hcs, hc0, hcs.connected_oneCells_iff.mpr hc0⟩,
    fun ⟨hcs, hc0, _⟩ ↦ ⟨hcs, hc0⟩⟩
private lemma validCodes_iff_range {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (codes : List (Fin 256))
    (h1 : (List.range 256).filter (isValidCodeNat n) = codes.map Fin.val) :
    filterValidCodes8 n = codes.toFinset := by
  ext ⟨w, hw⟩
  have hmem : w ∈ (List.range 256).filter (isValidCodeNat n) ↔ w ∈ codes.map Fin.val := by
    rw [h1]
  simp only [List.mem_filter, List.mem_range, hw, true_and, isValidCodeNat_iff hn2 hn4 ⟨w, hw⟩,
    List.mem_map] at hmem
  simp only [filterValidCodes8, Finset.mem_filter, Finset.mem_univ, true_and,
    isGrahamMatrixBool_iff]
  exact hmem.trans ⟨fun ⟨c, hc, hcw⟩ ↦ (Fin.ext hcw : c = ⟨w, hw⟩) ▸ List.mem_toFinset.mpr hc,
    fun h ↦ ⟨⟨w, hw⟩, List.mem_toFinset.mp h, rfl⟩⟩
private def validCodes4 : List (Fin 256) :=
  [0, 2, 3, 7, 8, 10, 11, 15, 23, 31, 32, 34, 35, 42, 43, 47, 55, 63, 87, 95, 119, 127, 128,
   136, 160, 168, 192, 200, 208, 212, 213, 220, 221, 223, 224, 232, 240, 244, 245, 247, 248, 252,
   253, 255]
private def validCodes3 : List (Fin 256) :=
  [10, 11, 15, 31, 34, 35, 55, 95, 119, 136, 160, 200, 220, 221, 224, 240, 244, 245]
private def validCodes2 : List (Fin 256) := [15, 23, 43, 85, 170, 212, 232, 240]
private lemma validCodes4_chunk0 :
    (List.range 64).filter (isValidCodeNat 4) =
      [0, 2, 3, 7, 8, 10, 11, 15, 23, 31, 32, 34, 35, 42, 43, 47, 55, 63] := by decide
private lemma validCodes4_chunk1 :
    ((List.range 64).map (· + 64)).filter (isValidCodeNat 4) =
      [87, 95, 119, 127] := by decide
private lemma validCodes4_chunk2 :
    ((List.range 64).map (· + 128)).filter (isValidCodeNat 4) =
      [128, 136, 160, 168] := by decide
private lemma validCodes4_chunk3 :
    ((List.range 64).map (· + 192)).filter (isValidCodeNat 4) =
      [192, 200, 208, 212, 213, 220, 221, 223, 224, 232, 240, 244, 245, 247, 248, 252,
       253, 255] := by decide
private lemma range256_split :
    List.range 256 =
      List.range 64 ++ (List.range 64).map (· + 64) ++
      (List.range 64).map (· + 128) ++ (List.range 64).map (· + 192) := by
  rw [show (256 : ℕ) = 192 + 64 from rfl, List.range_add,
    show (192 : ℕ) = 128 + 64 from rfl, List.range_add,
    show (128 : ℕ) = 64 + 64 from rfl, List.range_add]
  simp [Nat.add_comm]
private lemma validCodes4_eq : filterValidCodes8 4 = validCodes4.toFinset := by
  refine validCodes_iff_range (by decide) (by decide) validCodes4 ?_
  rw [range256_split, List.filter_append, List.filter_append, List.filter_append,
    validCodes4_chunk0, validCodes4_chunk1, validCodes4_chunk2, validCodes4_chunk3]
  decide
private lemma validCodes3_chunk0 :
    (List.range 64).filter (isValidCodeNat 3) = [10, 11, 15, 31, 34, 35, 55] := by decide
private lemma validCodes3_chunk1 :
    ((List.range 64).map (· + 64)).filter (isValidCodeNat 3) = [95, 119] := by decide
private lemma validCodes3_chunk2 :
    ((List.range 64).map (· + 128)).filter (isValidCodeNat 3) = [136, 160] := by decide
private lemma validCodes3_chunk3 :
    ((List.range 64).map (· + 192)).filter (isValidCodeNat 3) =
      [200, 220, 221, 224, 240, 244, 245] := by decide
private lemma validCodes3_eq : filterValidCodes8 3 = validCodes3.toFinset := by
  refine validCodes_iff_range (by decide) (by decide) validCodes3 ?_
  rw [range256_split, List.filter_append, List.filter_append, List.filter_append,
    validCodes3_chunk0, validCodes3_chunk1, validCodes3_chunk2, validCodes3_chunk3]
  decide
private lemma validCodes2_chunk0 :
    (List.range 64).filter (isValidCodeNat 2) = [15, 23, 43] := by decide
private lemma validCodes2_chunk1 :
    ((List.range 64).map (· + 64)).filter (isValidCodeNat 2) = [85] := by decide
private lemma validCodes2_chunk2 :
    ((List.range 64).map (· + 128)).filter (isValidCodeNat 2) = [170] := by decide
private lemma validCodes2_chunk3 :
    ((List.range 64).map (· + 192)).filter (isValidCodeNat 2) = [212, 232, 240] := by decide
private lemma validCodes2_eq : filterValidCodes8 2 = validCodes2.toFinset := by
  refine validCodes_iff_range (by decide) (by decide) validCodes2 ?_
  rw [range256_split, List.filter_append, List.filter_append, List.filter_append,
    validCodes2_chunk0, validCodes2_chunk1, validCodes2_chunk2, validCodes2_chunk3]
  decide
private lemma codeOfMat8_matOfCode8 {n : ℕ} (hn : 2 ≤ n) (w : Fin 256) :
    codeOfMat8 hn (matOfCode8 n w) = w := by
  ext; change (bitFin2 w 0 : ℕ) + (bitFin2 w 1 : ℕ) * 2 + (bitFin2 w 2 : ℕ) * 4 +
    (bitFin2 w 3 : ℕ) * 8 + (bitFin2 w 4 : ℕ) * 16 + (bitFin2 w 5 : ℕ) * 32 +
    (bitFin2 w 6 : ℕ) * 64 + (bitFin2 w 7 : ℕ) * 128 = w.1
  simp only [bitFin2_val, Nat.pow_zero, Nat.reducePow]; have hw := w.isLt; omega
private lemma matOfCode8_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (matOfCode8 n) :=
  fun a b h ↦ by simpa [codeOfMat8_matOfCode8 hn] using congrArg (codeOfMat8 hn) h
private def fastComp (w : Fin 256) : Fin 256 := ⟨255 - w.1, by omega⟩
private def fastFlipV (w : Fin 256) : Fin 256 :=
  ⟨(w.1 / 64) % 2 + ((w.1 / 128) % 2) * 2 + ((w.1 / 16) % 2) * 4 + ((w.1 / 32) % 2) * 8 +
   ((w.1 / 4) % 2) * 16 + ((w.1 / 8) % 2) * 32 + (w.1 % 2) * 64 + ((w.1 / 2) % 2) * 128, by omega⟩
private def fastFlipH (n : ℕ) (w : Fin 256) : Fin 256 := match n with
  | 2 => ⟨(w.1 / 2) % 2 + (w.1 % 2) * 2 + ((w.1 / 8) % 2) * 4 +
      ((w.1 / 4) % 2) * 8 + ((w.1 / 32) % 2) * 16 + ((w.1 / 16) % 2) * 32 +
      ((w.1 / 128) % 2) * 64 + ((w.1 / 64) % 2) * 128, by omega⟩
  | 3 => ⟨(1 - (w.1 / 64) % 2) + ((w.1 / 2) % 2) * 2 +
      (1 - (w.1 / 16) % 2) * 4 + ((w.1 / 8) % 2) * 8 + (1 - (w.1 / 4) % 2) * 16 +
      ((w.1 / 32) % 2) * 32 + (1 - w.1 % 2) * 64 + ((w.1 / 128) % 2) * 128, by omega⟩
  | _ => ⟨(1 - (w.1 / 64) % 2) + (1 - (w.1 / 128) % 2) * 2 +
      (1 - (w.1 / 16) % 2) * 4 + (1 - (w.1 / 32) % 2) * 8 + (1 - (w.1 / 4) % 2) * 16 +
      (1 - (w.1 / 8) % 2) * 32 + (1 - w.1 % 2) * 64 + (1 - (w.1 / 2) % 2) * 128, by omega⟩
private def fastSwap4 (w : Fin 256) : Fin 256 :=
  ⟨w.1 % 2 + ((w.1 / 4) % 2) * 2 + ((w.1 / 2) % 2) * 4 + ((w.1 / 8) % 2) * 8 +
   (1 - (w.1 / 128) % 2) * 16 + (1 - (w.1 / 32) % 2) * 32 +
   (1 - (w.1 / 64) % 2) * 64 + (1 - (w.1 / 16) % 2) * 128, by omega⟩
private def codeComp {n : ℕ} (hn : 2 ≤ n) (w : Fin 256) : Fin 256 :=
  codeOfMat8 hn (complementMatrix (matOfCode8 n w))
private def codeAct {n : ℕ} (hn : 2 ≤ n) (σ : rectGridGraph 4 n ≃g rectGridGraph 4 n)
    (w : Fin 256) : Fin 256 := codeOfMat8 hn (actMatrixIso σ (matOfCode8 n w))
private lemma codeComp_eq {n : ℕ} (hn : 2 ≤ n) (w : Fin 256) : codeComp hn w = fastComp w := by
  ext
  simp only [codeComp, codeOfMat8, complementMatrix_apply, fin2_val_one_sub, matOfCode8_val,
    fastComp]
  norm_num; have hw := w.isLt; omega
private lemma codeOfMat8_act_flipV {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin 4) (Fin n) (Fin 2)) :
    codeOfMat8 hn (actMatrixIso (rectFlipVIso 4 n) M) = fastFlipV (codeOfMat8 hn M) := by
  ext
  have h0 : (0 : Fin 4).rev = 3 := rfl; have h1 : (1 : Fin 4).rev = 2 := rfl
  have h2 : (2 : Fin 4).rev = 1 := rfl; have h3 : (3 : Fin 4).rev = 0 := rfl
  have := (M 0 ⟨0, by omega⟩).2; have := (M 0 ⟨1, by omega⟩).2
  have := (M 1 ⟨0, by omega⟩).2; have := (M 1 ⟨1, by omega⟩).2
  have := (M 2 ⟨0, by omega⟩).2; have := (M 2 ⟨1, by omega⟩).2
  have := (M 3 ⟨0, by omega⟩).2; have := (M 3 ⟨1, by omega⟩).2
  simp only [codeOfMat8, actMatrixIso_apply, rectFlipVIso_symm_apply, h0, h1, h2, h3, fastFlipV]
  omega
private lemma codeAct_flipV_eq {n : ℕ} (hn : 2 ≤ n) (w : Fin 256) :
    codeAct hn (rectFlipVIso 4 n) w = fastFlipV w := by
  rw [codeAct, codeOfMat8_act_flipV, codeOfMat8_matOfCode8]
private lemma codeAct_flipH_eq {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (w : Fin 256) :
    codeAct hn2 (rectFlipHIso 4 n) w = fastFlipH n w := by
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl
  · ext
    simp only [codeAct, codeOfMat8, actMatrixIso_apply, rectFlipHIso_symm_apply, matOfCode8_val,
      fastFlipH]
    norm_num [Fin.val_rev]
  all_goals
    ext
    simp only [codeAct, codeOfMat8, actMatrixIso_apply, rectFlipHIso_symm_apply, matOfCode8_val,
      fastFlipH]
    norm_num [Fin.val_rev]
private lemma codeAct_rot180_eq {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (w : Fin 256) :
    codeAct hn2 (rectRot180Iso 4 n) w = fastFlipV (fastFlipH n w) := by
  have hrot : rectRot180Iso 4 n = (rectFlipHIso 4 n).trans (rectFlipVIso 4 n) :=
    RelIso.ext fun _ ↦ rfl
  rw [codeAct, hrot, ← actMatrixIso_trans, codeOfMat8_act_flipV, ← codeAct,
    codeAct_flipH_eq hn2 hn4]
private lemma codeAct_swap4_eq (w : Fin 256) :
    codeAct (n := 4) (by decide) (rectGridSwapIso 4 4) w = fastSwap4 w := by
  ext
  simp only [codeAct, codeOfMat8, actMatrixIso_apply, rectGridSwapIso_symm_apply, matOfCode8_val,
    fastSwap4]
  norm_num
private lemma codeAct_swap4_trans_eq (σ : rectGridGraph 4 4 ≃g rectGridGraph 4 4) {w : Fin 256}
    (hw : IsGrahamMatrix (matOfCode8 4 w)) :
    codeAct (n := 4) (by decide) ((rectGridSwapIso 4 4).trans σ) w =
      codeAct (n := 4) (by decide) σ (fastSwap4 w) := by
  rw [← codeAct_swap4_eq]; simp only [codeAct]
  rw [← actMatrixIso_trans, matOfCode8_codeOfMat8 (by decide) (by decide) (hw.actMatrixIso _)]
private def eqOrCodeComp {n : ℕ} (hn : 2 ≤ n) (w₂ w₁ : Fin 256) : Prop :=
  w₂ = w₁ ∨ w₂ = codeComp hn w₁
private def rectSymCode (n : ℕ) (w₁ w₂ : Fin 256) : Bool :=
  let s1 := fastFlipH n w₁; let s2 := fastFlipV w₁; let s3 := fastFlipV s1
  decide (w₂ = w₁ ∨ w₂ = fastComp w₁ ∨ w₂ = s1 ∨ w₂ = fastComp s1 ∨
    w₂ = s2 ∨ w₂ = fastComp s2 ∨ w₂ = s3 ∨ w₂ = fastComp s3)
private lemma rectSymCode_iff {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (w₁ w₂ : Fin 256) :
    (eqOrCodeComp hn2 w₂ w₁ ∨ eqOrCodeComp hn2 w₂ (codeAct hn2 (rectFlipHIso 4 n) w₁) ∨
      eqOrCodeComp hn2 w₂ (codeAct hn2 (rectFlipVIso 4 n) w₁) ∨
      eqOrCodeComp hn2 w₂ (codeAct hn2 (rectRot180Iso 4 n) w₁)) ↔ rectSymCode n w₁ w₂ = true := by
  simp only [eqOrCodeComp, codeComp_eq, codeAct_flipH_eq hn2 hn4, codeAct_flipV_eq,
    codeAct_rot180_eq hn2 hn4, rectSymCode, decide_eq_true_eq, or_assoc]
private def gridAutCode4 (w₁ w₂ : Fin 256) : Bool :=
  rectSymCode 4 w₁ w₂ || rectSymCode 4 (fastSwap4 w₁) w₂
private lemma matOfCode8_eqOrComp_iff {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) {w₁ w₂ : Fin 256}
    (hw₁ : IsGrahamMatrix (matOfCode8 n w₁)) :
    eqOrComp (matOfCode8 n w₂) (matOfCode8 n w₁) ↔ eqOrCodeComp hn2 w₂ w₁ := by
  have hcomp : matOfCode8 n (codeComp hn2 w₁) = complementMatrix (matOfCode8 n w₁) :=
    matOfCode8_codeOfMat8 hn2 hn4 (IsGrahamMatrix.complement.mpr hw₁)
  simp only [eqOrComp_iff, eqOrCodeComp, ← hcomp, (matOfCode8_injective hn2).eq_iff]
private lemma matOfCode8_eqOrComp_act_iff {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) {w₁ w₂ : Fin 256}
    (hw₁ : IsGrahamMatrix (matOfCode8 n w₁)) (σ : rectGridGraph 4 n ≃g rectGridGraph 4 n) :
    eqOrComp (matOfCode8 n w₂) (actMatrixIso σ (matOfCode8 n w₁)) ↔
      eqOrCodeComp hn2 w₂ (codeAct hn2 σ w₁) := by
  have hact : matOfCode8 n (codeAct hn2 σ w₁) = actMatrixIso σ (matOfCode8 n w₁) :=
    matOfCode8_codeOfMat8 hn2 hn4 (hw₁.actMatrixIso σ)
  rw [← hact]; exact matOfCode8_eqOrComp_iff hn2 hn4 (hact ▸ hw₁.actMatrixIso σ)
private lemma natCard_quotient_four_eq_length_minReps {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (s : Setoid (grahamMatrices 4 n))
    (r : Matrix (Fin 4) (Fin n) (Fin 2) → Matrix (Fin 4) (Fin n) (Fin 2) → Prop)
    (hs : ∀ M₁ M₂ : grahamMatrices 4 n, s.r M₁ M₂ ↔ r M₁.1 M₂.1)
    (r' : Fin 256 → Fin 256 → Bool)
    (hr : ∀ w₁ w₂ : Fin 256, IsGrahamMatrix (matOfCode8 n w₁) →
      (r (matOfCode8 n w₁) (matOfCode8 n w₂) ↔ r' w₁ w₂ = true))
    (codes : List (Fin 256)) (hnodup : codes.Nodup)
    (hcodes : filterValidCodes8 n = codes.toFinset) :
    Nat.card (Quotient s) =
      (codes.filter fun x ↦ codes.all fun y ↦ !r' x y || decide (x ≤ y)).length := by
  classical
  rw [natCard_quotient_sub_eq_card_orbitFinset (grahamMatrices 4 n) s r hs,
    grahamMatrices_four_eq hn2 hn4, hcodes, Finset.image_image]
  let S := codes.toFinset
  have hS : ∀ w ∈ S, IsGrahamMatrix (matOfCode8 n w) := fun w hw ↦ by
    have hw' : w ∈ codes.toFinset := hw
    rw [← hcodes] at hw'
    exact (isGrahamMatrixBool_iff _).mp (Finset.mem_filter.mp hw').2
  let mkG : ∀ w ∈ S, grahamMatrices 4 n :=
    fun w hw ↦ ⟨matOfCode8 n w, mem_grahamMatrices.mpr (hS w hw)⟩
  have hrel : ∀ x (hx : x ∈ S) y (hy : y ∈ S), s.r (mkG x hx) (mkG y hy) ↔ r' x y = true :=
    fun x hx y hy ↦ (hs (mkG x hx) (mkG y hy)).trans (hr x y (hS x hx))
  have hlist_eq : (codes.filter fun x ↦ codes.all fun y ↦ !r' x y || decide (x ≤ y)).toFinset =
      S.filter fun x ↦ ∀ y ∈ S, r' x y = true → x ≤ y := by
    ext x; simp [S, List.mem_toFinset, imp_iff_not_or]
  rw [← List.toFinset_card_of_nodup (hnodup.filter _), hlist_eq]
  refine (Finset.card_bij (fun x _ ↦ (S.image (matOfCode8 n)).filter fun y ↦ r (matOfCode8 n x) y)
    (fun x hx ↦ Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun T hT ↦ ?_)).symm
  · obtain ⟨hx₁S, hmin₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂S, hmin₂⟩ := Finset.mem_filter.mp hx₂
    have hmem₂ : matOfCode8 n x₂ ∈ (S.image (matOfCode8 n)).filter fun y ↦ r (matOfCode8 n x₁) y :=
      heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hx₂S,
        (hs (mkG x₂ hx₂S) (mkG x₂ hx₂S)).mp (s.iseqv.refl _)⟩
    have h12 : r' x₁ x₂ = true := (hr x₁ x₂ (hS x₁ hx₁S)).mp (Finset.mem_filter.mp hmem₂).2
    exact le_antisymm (hmin₁ x₂ hx₂S h12)
      (hmin₂ x₁ hx₁S ((hrel x₂ hx₂S x₁ hx₁S).mp (s.iseqv.symm ((hrel x₁ hx₁S x₂ hx₂S).mpr h12))))
  · obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hT
    have haO : a ∈ S.filter fun y ↦ r' a y = true :=
      Finset.mem_filter.mpr ⟨haS, (hrel a haS a haS).mp (s.iseqv.refl _)⟩
    let x := (S.filter fun y ↦ r' a y = true).min' ⟨a, haO⟩
    obtain ⟨hxS, hax⟩ := Finset.mem_filter.mp (Finset.min'_mem _ ⟨a, haO⟩)
    refine ⟨x, Finset.mem_filter.mpr ⟨hxS, fun y hyS hxy ↦ Finset.min'_le _ y
      (Finset.mem_filter.mpr ⟨hyS, (hrel a haS y hyS).mp
        (s.iseqv.trans ((hrel a haS x hxS).mpr hax) ((hrel x hxS y hyS).mpr hxy))⟩)⟩, ?_⟩
    ext M; simp only [Finset.mem_filter, Finset.mem_image]
    refine and_congr_right fun ⟨y, hyS, hyM⟩ ↦ ?_; subst hyM
    rw [hr x y (hS x hxS), hr a y (hS a haS)]
    exact ⟨fun hxy ↦ (hrel a haS y hyS).mp (s.iseqv.trans ((hrel a haS x hxS).mpr hax)
        ((hrel x hxS y hyS).mpr hxy)),
      fun hay ↦ (hrel x hxS y hyS).mp (s.iseqv.trans (s.iseqv.symm ((hrel a haS x hxS).mpr hax))
        ((hrel a haS y hyS).mpr hay))⟩
private def isStipulatedBool (n : ℕ) (M : Matrix (Fin 4) (Fin n) (Fin 2)) : Bool :=
  (List.finRange n).all (fun j ↦ decide (2 * (j : ℕ) < n) → M 3 j == 0) &&
  (List.finRange n).all (fun j ↦ decide ((j : ℕ) = 0) →
    ((List.finRange 4).filter fun i ↦ M i j == 1).length ≤
    ((List.finRange 4).filter fun i ↦ M i j == 0).length)
private lemma fin4_filter_length_eq (p : Fin 4 → Bool) :
    ((List.finRange 4).filter p).length = #(Finset.univ.filter fun i : Fin 4 ↦ p i = true) := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 4).filter _)]; congr 1; ext i; simp
private lemma isStipulatedBool_iff (n : ℕ) (M : Matrix (Fin 4) (Fin n) (Fin 2)) :
    isStipulatedBool n M = true ↔
      StipulationBottomLeftHalfZero M ∧ StipulationFirstColZeroMajority M := by
  simp only [isStipulatedBool, stipulationBottomLeftHalfZero_def,
    stipulationFirstColZeroMajority_def, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, beq_iff_eq, decide_eq_true_eq, fin4_filter_length_eq]
private def isStipulatedCode (n : ℕ) (w : Fin 256) : Bool :=
  (if n == 2 then (w.1 / 64) % 2 == 0 else w.1 < 64) &&
  decide ((w.1 % 2) + ((w.1 / 4) % 2) + ((w.1 / 16) % 2) + ((w.1 / 64) % 2) ≤ 2)
private lemma fin4_zeroMaj_iff (a b c d : Fin 2) :
    (#(Finset.univ.filter fun i : Fin 4 ↦ ![a, b, c, d] i = 1) ≤
      #(Finset.univ.filter fun i : Fin 4 ↦ ![a, b, c, d] i = 0)) ↔
      (a : ℕ) + (b : ℕ) + (c : ℕ) + (d : ℕ) ≤ 2 := by
  rcases fin2_cases' a with rfl | rfl <;> rcases fin2_cases' b with rfl | rfl <;>
    rcases fin2_cases' c with rfl | rfl <;> rcases fin2_cases' d with rfl | rfl <;> decide
private lemma isStipulatedCode_iff {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (w : Fin 256) :
    isStipulatedCode n w = true ↔ isStipulatedBool n (matOfCode8 n w) = true := by
  rw [isStipulatedBool_iff, stipulationBottomLeftHalfZero_def, stipulationFirstColZeroMajority_def]
  have hcol0 : (∀ j : Fin n, (j : ℕ) = 0 →
      #(Finset.univ.filter fun i : Fin 4 ↦ matOfCode8 n w i j = 1) ≤
      #(Finset.univ.filter fun i : Fin 4 ↦ matOfCode8 n w i j = 0)) ↔
      (w.1 % 2) + ((w.1 / 4) % 2) + ((w.1 / 16) % 2) + ((w.1 / 64) % 2) ≤ 2 := by
    have h0 : ∀ j : Fin n, (j : ℕ) = 0 ↔ j = ⟨0, by omega⟩ := fun j ↦
      ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    simp only [h0, forall_eq]
    have hvec : ∀ i : Fin 4, matOfCode8 n w i ⟨0, by omega⟩ =
        ![bitFin2 w 0, bitFin2 w 2, bitFin2 w 4, bitFin2 w 6] i := by
      intro i; fin_cases i <;> simp [matOfCode8]
    simp only [hvec, fin4_zeroMaj_iff, bitFin2_val, Nat.pow_zero, Nat.reducePow, Nat.div_one]
  have hw := w.isLt
  have hbot : (∀ j : Fin n, 2 * (j : ℕ) < n → matOfCode8 n w 3 j = 0) ↔
      (if n == 2 then (w.1 / 64) % 2 == 0 else w.1 < 64) = true := by
    rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq]
      constructor
      · intro h; have h30 := congrArg Fin.val (h 0 (by decide))
        rw [matOfCode8_val] at h30; norm_num at h30; exact h30
      · intro h j hj; have hj0 : j = 0 := Fin.ext (by omega); subst hj0
        apply Fin.ext; rw [matOfCode8_val]; norm_num; exact h
    all_goals
    · rw [ite_eq_right (by decide), decide_eq_true_iff]
      constructor
      · intro h
        have h30 := congrArg Fin.val (h 0 (by decide))
        have h31 := congrArg Fin.val (h 1 (by decide))
        rw [matOfCode8_val] at h30 h31; norm_num at h30 h31; omega
      · intro h j hj
        have hj01 : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
        apply Fin.ext; rw [matOfCode8_val]
        simp only [show (j : ℕ) < 2 by omega, ↓reduceIte, Fin.val_zero]
        rcases hj01 with hj0 | hj1
        · rw [hj0]; norm_num; omega
        · rw [hj1]; norm_num; omega
  simp only [isStipulatedCode, Bool.and_eq_true, decide_eq_true_eq, hbot, hcol0]
private lemma four_counts_eq {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (codes : List (Fin 256))
    (hnodup : codes.Nodup) (hcodes : filterValidCodes8 n = codes.toFinset) :
    stipulatedGrahamCount n = (codes.filter (isStipulatedCode n)).length ∧
    grahamRectSymCutCount n =
      (codes.filter fun x ↦ codes.all fun y ↦ !rectSymCode n x y || decide (x ≤ y)).length := by
  refine ⟨?_, ?_⟩
  · rw [stipulatedGrahamCount_def, show stipulatedGrahamMatrices n =
        (codes.filter (isStipulatedCode n)).toFinset.image (matOfCode8 n) by
      ext M; simp only [mem_stipulatedGrahamMatrices, isStipulatedGrahamMatrix_def,
        ← mem_grahamMatrices, grahamMatrices_four_eq hn2 hn4, hcodes, Finset.mem_image,
        List.mem_toFinset, List.mem_filter, isStipulatedCode_iff hn2 hn4, isStipulatedBool_iff]
      exact ⟨fun ⟨⟨w, hw, hM⟩, hs⟩ ↦ ⟨w, ⟨hw, hM ▸ hs⟩, hM⟩,
        fun ⟨w, ⟨hw, hs⟩, hM⟩ ↦ ⟨⟨w, hw, hM⟩, hM ▸ hs⟩⟩,
      Finset.card_image_of_injective _ (matOfCode8_injective hn2),
      List.toFinset_card_of_nodup (hnodup.filter _)]
  · exact (grahamRectSymCutCount_def n).trans <|
      natCard_quotient_four_eq_length_minReps hn2 hn4 (grahamRectSymSetoid n) (rectSymRel n)
        grahamRectSymSetoid_iff (rectSymCode n) (fun w₁ w₂ hw₁ ↦ by simp only [rectSymRel_iff,
          matOfCode8_eqOrComp_iff hn2 hn4 hw₁, matOfCode8_eqOrComp_act_iff hn2 hn4 hw₁,
          rectSymCode_iff hn2 hn4]) codes hnodup hcodes
private def mat41 : Matrix (Fin 4) (Fin 1) (Fin 2) :=
  Matrix.of fun i _ ↦ if (i : ℕ) < 2 then 1 else 0
private lemma isGrahamMatrix_mat41 : IsGrahamMatrix mat41 :=
  (isGrahamMatrixBool_iff mat41).mp (by decide)
private lemma stipulatedGrahamCount_one_eq : stipulatedGrahamCount 1 = grahamRectSymCutCount 1 := by
  have h1 : stipulatedGrahamCount 1 = 1 := by
    rw [stipulatedGrahamCount_def, show stipulatedGrahamMatrices 1 = {mat41} by
      ext M; rw [mem_stipulatedGrahamMatrices, isStipulatedGrahamMatrix_def, Finset.mem_singleton]
      refine ⟨fun ⟨hM, hbot, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨isGrahamMatrix_mat41, by decide, by decide⟩⟩
      have h3 : M 3 0 = 0 := hbot 0 (by decide)
      have h0 : M 0 0 = 1 := by simpa [h3] using hM.1 0 0
      rcases fin2_cases' (M 1 0) with h1 | h1
      · have h2 : M 2 0 = 1 := by
          have hcs := hM.1 1 0; rcases fin2_cases' (M 2 0) with h2 | h2 <;> simp_all
        obtain ⟨p⟩ :=
          hM.2.2.preconnected ⟨(0, 0), mem_oneCells.mpr h0⟩ ⟨(2, 0), mem_oneCells.mpr h2⟩
        cases p with | @cons _ w _ hadj _ =>
          have hw1 : M w.1.1 w.1.2 = 1 := mem_oneCells.mp w.2
          rcases w with ⟨⟨wi, wj⟩, _⟩; fin_cases wi <;> fin_cases wj <;>
            simp only [SimpleGraph.induce_adj, rectGridGraph_adj_iff] at hadj <;> simp_all
      · have h2 : M 2 0 = 0 := by
          have hcs := hM.1 1 0; rcases fin2_cases' (M 2 0) with h2 | h2 <;> simp_all
        ext i j; fin_cases i <;> fin_cases j <;> simp [mat41, h0, h1, h2, h3],
      Finset.card_singleton]
  have : Nonempty (Quotient (grahamRectSymSetoid 1)) :=
    ⟨Quotient.mk _ ⟨mat41, mem_grahamMatrices.mpr isGrahamMatrix_mat41⟩⟩
  have hpos : 0 < grahamRectSymCutCount 1 := (grahamRectSymCutCount_def 1).symm ▸ Nat.card_pos
  have := h1 ▸ grahamRectSymCutCount_le_stipulatedGrahamCount 1; omega
/-- At $n = 3$, there are $5$ stipulated $4 \times 3$ Graham matrices. -/
theorem stipulatedGrahamCount_three : stipulatedGrahamCount 3 = 5 := by
  rw [(four_counts_eq (by decide) (by decide) validCodes3 (by decide) validCodes3_eq).1]; decide
/-- At $n = 3$, there are $5$ equivalence classes of $4 \times 3$ Graham cuts modulo the
$4$-element rectangle symmetry group (`grahamRectSymCutCount 3 = 5`). -/
theorem grahamRectSymCutCount_three : grahamRectSymCutCount 3 = 5 := by
  rw [(four_counts_eq (by decide) (by decide) validCodes3 (by decide) validCodes3_eq).2]; decide
/-- There are $44$ Graham matrices of size $4 \times 4$. -/
theorem grahamMatrixCount_four_four : grahamMatrixCount 4 4 = 44 := by
  rw [grahamMatrixCount_def, grahamMatrices_four_eq (by decide) (by decide), validCodes4_eq,
    Finset.card_image_of_injective _ (matOfCode8_injective (by decide)),
    List.toFinset_card_of_nodup (by decide)]; decide
/-- There are $22$ unordered grid cuts induced by $4 \times 4$ Graham matrices. -/
theorem grahamCutCount_four_four : grahamCutCount 4 4 = 22 := by
  have h := grahamMatrixCount_eq_two_mul_grahamCutCount (by decide : 0 < 4) (by decide : 0 < 4)
  rw [grahamMatrixCount_four_four] at h; omega
private lemma validCodes4_split : validCodes4 = validCodes4.take 22 ++ validCodes4.drop 22 := by
  decide
private lemma stipulatedGrahamCount_four_half1 :
    ((validCodes4.take 22).filter (isStipulatedCode 4)).length = 14 := by
  decide
private lemma stipulatedGrahamCount_four_half2 :
    ((validCodes4.drop 22).filter (isStipulatedCode 4)).length = 0 := by
  decide
/-- At $n = 4$, there are $14$ stipulated $4 \times 4$ Graham matrices. -/
theorem stipulatedGrahamCount_four : stipulatedGrahamCount 4 = 14 := by
  rw [(four_counts_eq (by decide) (by decide) validCodes4 (by decide) validCodes4_eq).1,
    validCodes4_split, List.filter_append, List.length_append,
    stipulatedGrahamCount_four_half1, stipulatedGrahamCount_four_half2]
private lemma grahamRectSymCutCount_four_half1 :
    ((validCodes4.take 22).filter fun x ↦
      validCodes4.all fun y ↦ !rectSymCode 4 x y || decide (x ≤ y)).length = 12 := by decide
private lemma grahamRectSymCutCount_four_half2 :
    ((validCodes4.drop 22).filter fun x ↦
      validCodes4.all fun y ↦ !rectSymCode 4 x y || decide (x ≤ y)).length = 0 := by decide
/-- At $n = 4$, there are $12$ equivalence classes of $4 \times 4$ Graham cuts modulo the
$4$-element rectangle symmetry group (`grahamRectSymCutCount 4 = 12`). -/
theorem grahamRectSymCutCount_four : grahamRectSymCutCount 4 = 12 := by
  rw [(four_counts_eq (by decide) (by decide) validCodes4 (by decide) validCodes4_eq).2]
  let p : Fin 256 → Bool := fun x ↦
    validCodes4.all fun y ↦ !rectSymCode 4 x y || decide (x ≤ y)
  have hsplit : (validCodes4.filter p).length =
      ((validCodes4.take 22).filter p).length + ((validCodes4.drop 22).filter p).length := by
    rw [congrArg (fun l ↦ (l.filter p).length) validCodes4_split,
      List.filter_append, List.length_append]
  change (validCodes4.filter p).length = 12
  rw [hsplit]
  dsimp only [p]
  rw [grahamRectSymCutCount_four_half1, grahamRectSymCutCount_four_half2]
private lemma grahamGridAutCutCount_four_half1 :
    ((validCodes4.take 22).filter fun x ↦
      validCodes4.all fun y ↦ !gridAutCode4 x y || decide (x ≤ y)).length = 6 := by decide
private lemma grahamGridAutCutCount_four_half2 :
    ((validCodes4.drop 22).filter fun x ↦
      validCodes4.all fun y ↦ !gridAutCode4 x y || decide (x ≤ y)).length = 0 := by decide
/-- At $n = 4$, there are $6$ equivalence classes of $4 \times 4$ Graham cuts modulo the
$8$-element square grid automorphism group (`grahamGridAutCutCount 4 = 6`). -/
theorem grahamGridAutCutCount_four : grahamGridAutCutCount 4 = 6 := by
  rw [grahamGridAutCutCount_def, natCard_quotient_four_eq_length_minReps (by decide) (by decide)
    (grahamGridAutSetoid 4) gridAutRel4 grahamGridAutSetoid4_iff gridAutCode4 (fun w₁ w₂ hw₁ ↦ by
      simp only [gridAutRel4_iff, rectSymRel_iff, gridAutCode4, Bool.or_eq_true,
        matOfCode8_eqOrComp_iff (by decide) (by decide) hw₁,
        matOfCode8_eqOrComp_act_iff (by decide) (by decide) hw₁, codeAct_swap4_eq,
        codeAct_swap4_trans_eq _ hw₁, rectSymCode_iff (n := 4) (by decide) (by decide)])
    validCodes4 (by decide) validCodes4_eq]
  let p : Fin 256 → Bool := fun x ↦
    validCodes4.all fun y ↦ !gridAutCode4 x y || decide (x ≤ y)
  have hsplit : (validCodes4.filter p).length =
      ((validCodes4.take 22).filter p).length + ((validCodes4.drop 22).filter p).length := by
    rw [congrArg (fun l ↦ (l.filter p).length) validCodes4_split,
      List.filter_append, List.length_append]
  change (validCodes4.filter p).length = 6
  rw [hsplit]
  dsimp only [p]
  rw [grahamGridAutCutCount_four_half1, grahamGridAutCutCount_four_half2]
/-- For every $n < 4$, `stipulatedGrahamCount n = grahamRectSymCutCount n`. -/
theorem stipulatedGrahamCount_eq_grahamRectSymCutCount_of_lt_four {n : ℕ} (hn : n < 4) :
    stipulatedGrahamCount n = grahamRectSymCutCount n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl
  · have h0 : grahamMatrices 4 0 = ∅ := by
      ext M; simp only [mem_grahamMatrices, isGrahamMatrix_def, Finset.notMem_empty, iff_false]
      exact fun ⟨_, hconn, _⟩ ↦ absurd hconn.nonempty (by simp)
    have : IsEmpty (Quotient (grahamRectSymSetoid 0)) :=
      ⟨fun q ↦ Quotient.inductionOn q fun M ↦ by
        have hm : M.1 ∈ (∅ : Finset (Matrix (Fin 4) (Fin 0) (Fin 2))) := by simpa [h0] using M.2
        exact Finset.notMem_empty M.1 hm⟩
    rw [stipulatedGrahamCount_def, grahamRectSymCutCount_def, show stipulatedGrahamMatrices 0 = ∅
      by ext M; simp [mem_stipulatedGrahamMatrices, isStipulatedGrahamMatrix_def,
        ← mem_grahamMatrices, h0]]; simp
  · exact stipulatedGrahamCount_one_eq
  · have h := four_counts_eq (by decide) (by decide) validCodes2 (by decide) validCodes2_eq
    rw [h.1, h.2]; decide
  · rw [stipulatedGrahamCount_three, grahamRectSymCutCount_three]
private lemma grahamCut_mapCutIso_iff {n : ℕ} (σ : rectGridGraph 4 n ≃g rectGridGraph 4 n)
    (M₁ M₂ : Matrix (Fin 4) (Fin n) (Fin 2)) :
    grahamCut M₂ = mapCutIso σ (grahamCut M₁) ↔
      ∃ b : Bool, M₂ = if b then complementMatrix (actMatrixIso σ M₁) else actMatrixIso σ M₁ := by
  simp only [grahamCut_def, ← mapCutIso_induced_eq]; rw [← grahamCut_def, ← grahamCut_def,
    grahamCut_eq_iff]
  exact ⟨fun h ↦ h.elim (fun e ↦ ⟨false, e⟩) (fun e ↦ ⟨true, e⟩),
    fun ⟨b, hb⟩ ↦ by cases b <;> simp [hb]⟩
/-- Every equivalence class of $4 \times n$ Graham matrices modulo rectangle symmetries embeds
injectively into congruent grid cuts modulo rectangle symmetries. -/
theorem grahamRectSymCutCount_le_rectSymCongruentCutCount (n : ℕ) :
    grahamRectSymCutCount n ≤ rectSymCongruentCutCount 4 n := by
  rw [grahamRectSymCutCount_def, rectSymCongruentCutCount_def]
  refine Nat.card_le_card_of_injective (Quotient.lift
      (fun M : grahamMatrices 4 n ↦ Quotient.mk (rectSymSetoid 4 n)
        ⟨grahamCut M.1, (mem_grahamMatrices.mp M.2).toCongruentGridCut⟩)
      (fun M₁ M₂ ⟨σ, hσ, b, hM₂⟩ ↦ Quotient.sound <| by
        have hcut := (grahamCut_mapCutIso_iff σ M₁.1 M₂.1).mpr ⟨b, hM₂⟩
        rcases hσ with rfl | rfl | rfl | rfl
        · exact Or.inl (by simpa using hcut)
        · exact Or.inr (Or.inl hcut)
        · exact Or.inr (Or.inr (Or.inl hcut))
        · exact Or.inr (Or.inr (Or.inr hcut)))) fun q₁ q₂ h ↦ ?_
  induction q₁, q₂ using Quotient.inductionOn₂ with | h M₁ M₂ =>
    apply Quotient.sound; rcases (Quotient.exact h : RectSymEquiv _ _) with h0 | h1 | h2 | h3
    · obtain ⟨b, hb⟩ := (grahamCut_mapCutIso_iff (RelIso.refl _) M₁.1 M₂.1).mp (by simpa using h0)
      exact ⟨_, Set.mem_insert _ _, b, hb⟩
    · obtain ⟨b, hb⟩ := (grahamCut_mapCutIso_iff _ M₁.1 M₂.1).mp h1; exact ⟨_, by simp, b, hb⟩
    · obtain ⟨b, hb⟩ := (grahamCut_mapCutIso_iff _ M₁.1 M₂.1).mp h2; exact ⟨_, by simp, b, hb⟩
    · obtain ⟨b, hb⟩ := (grahamCut_mapCutIso_iff _ M₁.1 M₂.1).mp h3; exact ⟨_, by simp, b, hb⟩
/-- Every equivalence class of $4 \times n$ Graham matrices modulo full grid automorphisms embeds
injectively into congruent grid cuts modulo full grid automorphisms. -/
theorem grahamGridAutCutCount_le_gridAutCongruentCutCount (n : ℕ) :
    grahamGridAutCutCount n ≤ gridAutCongruentCutCount 4 n := by
  rw [grahamGridAutCutCount_def, gridAutCongruentCutCount_def]
  refine Nat.card_le_card_of_injective (Quotient.lift
      (fun M : grahamMatrices 4 n ↦ Quotient.mk (gridAutSetoid 4 n)
        ⟨grahamCut M.1, (mem_grahamMatrices.mp M.2).toCongruentGridCut⟩)
      (fun M₁ M₂ ⟨σ, b, hM₂⟩ ↦ Quotient.sound
        ⟨σ, ((grahamCut_mapCutIso_iff σ M₁.1 M₂.1).mpr ⟨b, hM₂⟩).symm⟩)) fun q₁ q₂ h ↦ ?_
  induction q₁, q₂ using Quotient.inductionOn₂ with | h M₁ M₂ =>
    apply Quotient.sound; obtain ⟨σ, hσ⟩ := Quotient.exact h
    obtain ⟨b, hb⟩ := (grahamCut_mapCutIso_iff σ M₁.1 M₂.1).mp hσ.symm; exact ⟨σ, b, hb⟩
end SmallGridEnumeration
end Papers.arxiv_2510_16153
