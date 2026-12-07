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

import Mathlib.Tactic.FinCases

/-!
# Graham-Matrix Reduction for $4 \times n$ Congruent Grid Cuts

This module proves that every connected congruent partition of a $4 \times n$ grid arises from
a $180^\circ$ complement-symmetric Graham matrix
(`isCongruentGridCut_four_iff_exists_grahamMatrix`) and lifts this bijection to exact set, count,
and symmetry-quotient equalities between congruent $4 \times n$ grid cuts and $4 \times n$ Graham
matrices/cuts under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2510_16153.isCongruentGridCut_four_iff_exists_grahamMatrix`: equivalence between
  $4 \times n$ congruent grid cuts (`IsCongruentGridCut 4 n P`) and $4 \times n$ Graham matrices
  (`IsGrahamMatrix`).
- `Papers.arxiv_2510_16153.congruentGridCuts_four_eq_grahamCuts`,
  `Papers.arxiv_2510_16153.congruentCutCount_four_eq_grahamCutCount`,
  `Papers.arxiv_2510_16153.grahamMatrixCount_four_eq_two_mul_congruentCutCount`: exact set, cut
  count, and $2$-to-$1$ matrix-to-cut count identities.
- `Papers.arxiv_2510_16153.rectSymCongruentCutCount_four_eq_grahamRectSymCutCount`,
  `Papers.arxiv_2510_16153.gridAutCongruentCutCount_four_eq_grahamGridAutCutCount`,
  `Papers.arxiv_2510_16153.gridAutCongruentCutCount_four_eq_rectSymCongruentCutCount_of_ne_four`,
  `Papers.arxiv_2510_16153.rectSymCongruentCutCount_four_le_stipulatedGrahamCount`:
  symmetry-quotient identities and comparison with `stipulatedGrahamCount`.

## Source correspondence
- `decoupage.tex` (`arXiv:2510.16153v2`): Introduction (lines 243–273, matrix
  representation and Definition 1 of Graham matrices) and Section "The grammar" (lines 331–358,
  baseline symmetry-breaking stipulations).
-/

public section

namespace Papers.arxiv_2510_16153

open Combinatorics.Grid
open scoped Finset Sym2

section GrahamEquivalence

private lemma fin_val_rev_int {n : ℕ} (j : Fin n) :
    ((j.rev : ℕ) : ℤ) = (n : ℤ) - 1 - (j : ℤ) := by
  rw [Fin.val_rev]; have := j.isLt; omega

private lemma not_mem_A_iff_mem_B {n : ℕ} {A B : Finset (Fin 4 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) (u : Fin 4 × Fin n) :
    u ∉ A ↔ u ∈ B :=
  ⟨fun hu ↦ (Finset.mem_union.mp (huniv ▸ Finset.mem_univ u)).resolve_left hu,
   fun hu ha ↦ Finset.disjoint_left.mp hdisj ha hu⟩

private lemma not_mem_B_iff_mem_A {n : ℕ} {A B : Finset (Fin 4 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) (u : Fin 4 × Fin n) :
    u ∉ B ↔ u ∈ A := by
  rw [← not_mem_A_iff_mem_B hdisj huniv u, not_not]

private lemma map_symm_embedCells {m n : ℕ} {A B : Finset (Fin m × Fin n)}
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B) :
    (embedCells B).map e.symm.toEquiv.toEmbedding = embedCells A := by
  rw [← he, Finset.map_map]; convert Finset.map_refl
  exact Function.Embedding.ext fun p ↦ by simp

private lemma card_eq_two_mul {n : ℕ} {A B : Finset (Fin 4 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B) :
    #A = 2 * n ∧ #B = 2 * n := by
  have heq : #A = #B := card_eq_of_areCongruentPieces ((areCongruentPieces_iff).mpr ⟨e, he⟩)
  have hsum : #A + #B = 4 * n := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  omega

private lemma mem_A_iff_mem_B_of_eq {n : ℕ} {A B : Finset (Fin 4 × Fin n)}
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    {u v : Fin 4 × Fin n} (huv : e ((u.1 : ℤ), (u.2 : ℤ)) = ((v.1 : ℤ), (v.2 : ℤ))) :
    u ∈ A ↔ v ∈ B := by
  have hmem : e ((u.1 : ℤ), (u.2 : ℤ)) ∈ (embedCells A).map e.toEquiv.toEmbedding ↔
      ((u.1 : ℤ), (u.2 : ℤ)) ∈ embedCells A := Finset.mem_map' _
  rw [he, huv] at hmem; simp only [mem_embedCells, Prod.ext_iff] at hmem
  constructor
  · intro hu; obtain ⟨w, hw, hw1, hw2⟩ := hmem.mpr ⟨u, hu, rfl, rfl⟩
    exact Prod.ext (Fin.ext (Int.ofNat.inj hw1)) (Fin.ext (Int.ofNat.inj hw2)) ▸ hw
  · intro hv; obtain ⟨w, hw, hw1, hw2⟩ := hmem.mp ⟨v, hv, rfl, rfl⟩
    exact Prod.ext (Fin.ext (Int.ofNat.inj hw1)) (Fin.ext (Int.ofNat.inj hw2)) ▸ hw

private lemma mem_B_of_out {n : ℕ} {A B : Finset (Fin 4 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B) {u : Fin 4 × Fin n}
    (hout : (e ((u.1 : ℤ), (u.2 : ℤ))).1 < 0 ∨ 4 ≤ (e ((u.1 : ℤ), (u.2 : ℤ))).1 ∨
      (e ((u.1 : ℤ), (u.2 : ℤ))).2 < 0 ∨ (n : ℤ) ≤ (e ((u.1 : ℤ), (u.2 : ℤ))).2) :
    u ∈ B := (not_mem_A_iff_mem_B hdisj huniv u).mp fun hu ↦ by
  obtain ⟨v, _, hv⟩ := mem_embedCells.mp
    (he ▸ Finset.mem_map_of_mem _ (mem_embedCells.mpr ⟨u, hu, rfl⟩))
  have hv' : ((v.1 : ℤ), (v.2 : ℤ)) = e ((u.1 : ℤ), (u.2 : ℤ)) := hv
  have := congrArg Prod.fst hv'; have := congrArg Prod.snd hv'
  have := v.1.isLt; have := v.2.isLt; omega

private lemma mem_A_of_pre_out {n : ℕ} {A B : Finset (Fin 4 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    {v : Fin 4 × Fin n} {p : ℤ × ℤ} (hp : e p = ((v.1 : ℤ), (v.2 : ℤ)))
    (hout : p.1 < 0 ∨ 4 ≤ p.1 ∨ p.2 < 0 ∨ (n : ℤ) ≤ p.2) :
    v ∈ A := (not_mem_B_iff_mem_A hdisj huniv v).mp fun hv ↦ by
  have hmem : e p ∈ (embedCells A).map e.toEquiv.toEmbedding :=
    he ▸ hp ▸ mem_embedCells.mpr ⟨v, hv, rfl⟩
  obtain ⟨u, _, hu⟩ := mem_embedCells.mp ((Finset.mem_map' _).mp hmem)
  have := congrArg Prod.fst hu; have := congrArg Prod.snd hu
  have := u.1.isLt; have := u.2.isLt; omega

private lemma const_of_connected_no_cross {m n : ℕ} {S : Finset (Fin m × Fin n)}
    (hconn : ((rectGridGraph m n).induce (S : Set (Fin m × Fin n))).Connected)
    (f : Fin m × Fin n → Bool)
    (hnocross : ∀ u ∈ S, ∀ v ∈ S, (rectGridGraph m n).Adj u v → f u = f v)
    {u v : Fin m × Fin n} (hu : u ∈ S) (hv : v ∈ S) : f u = f v := by
  obtain ⟨w⟩ := hconn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have h : ∀ {x y : (S : Set _)}, ((rectGridGraph m n).induce _).Walk x y → f x.1 = f y.1 := by
    intro x y p; induction p with
    | nil => rfl
    | @cons a b _ hadj _ ih => exact (hnocross a.1 a.2 b.1 b.2 hadj).trans ih
  exact h w

private lemma card_filter_fin_lt (n k : ℕ) (hk : k ≤ n) :
    #(Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k) = k := by
  suffices h : #(Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k) = #(Finset.range k) from
    h.trans (Finset.card_range k)
  exact Finset.card_bij (fun j _ ↦ (j : ℕ))
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    fun m hm ↦ ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩

private lemma const_dichotomy_of_barrier {n : ℕ} {A B : Finset (Fin 4 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 4 n).induce (A : Set (Fin 4 × Fin n))).Connected)
    (hconnB : ((rectGridGraph 4 n).induce (B : Set (Fin 4 × Fin n))).Connected)
    (side : Fin 4 × Fin n → Bool)
    (hcA : ∀ u ∈ A, ∀ v ∈ A, (rectGridGraph 4 n).Adj u v → side u = side v)
    (hcB : ∀ u ∈ B, ∀ v ∈ B, (rectGridGraph 4 n).Adj u v → side u = side v)
    {u₀ u₁ : Fin 4 × Fin n} (h01 : side u₀ ≠ side u₁) :
    ∃ cA : Bool, ∀ u : Fin 4 × Fin n, (u ∈ A ↔ side u = cA) ∧ (u ∈ B ↔ side u = !cA) := by
  obtain ⟨⟨a₀, ha₀⟩⟩ := hconnA.nonempty; obtain ⟨⟨b₀, hb₀⟩⟩ := hconnB.nonempty
  have hconstA : ∀ u ∈ A, side u = side a₀ := fun u hu ↦
    const_of_connected_no_cross hconnA side hcA hu (Finset.mem_coe.mp ha₀)
  have hconstB : ∀ u ∈ B, side u = side b₀ := fun u hu ↦
    const_of_connected_no_cross hconnB side hcB hu (Finset.mem_coe.mp hb₀)
  have hne : side a₀ ≠ side b₀ := fun heq ↦ h01 <| by
    have hAll : ∀ u, side u = side a₀ := fun u ↦
      (Finset.mem_union.mp (huniv ▸ Finset.mem_univ u)).elim
      (hconstA u) fun hb ↦ (hconstB u hb).trans heq.symm
    exact (hAll u₀).trans (hAll u₁).symm
  have hcb : side b₀ = !side a₀ := by cases h1 : side a₀ <;> cases h2 : side b₀ <;> simp_all
  refine ⟨side a₀, fun u ↦ ⟨⟨hconstA u, fun hs ↦ (not_mem_B_iff_mem_A hdisj huniv u).mp
    fun hb ↦ by have h1 := (hconstB u hb).trans hcb; cases h : side a₀ <;> simp_all⟩,
    ⟨fun hb ↦ (hconstB u hb).trans hcb, fun hs ↦ (not_mem_A_iff_mem_B hdisj huniv u).mp
      fun ha ↦ by have h1 := hconstA u ha; cases h : side a₀ <;> simp_all⟩⟩⟩

private lemma complementSymm_of_col_barrier {n : ℕ} (k : ℕ) (hk0 : 0 < k) (hkn : k < n)
    {A B : Finset (Fin 4 × Fin n)} (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 4 n).induce (A : Set (Fin 4 × Fin n))).Connected)
    (hconnB : ((rectGridGraph 4 n).induce (B : Set (Fin 4 × Fin n))).Connected) (hcard : #A = #B)
    (hbar : ∀ i : Fin 4, (i, ⟨k - 1, by omega⟩) ∈ A ↔ (i, ⟨k, hkn⟩) ∈ B) :
    ∀ i : Fin 4, ∀ j : Fin n, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  let side : Fin 4 × Fin n → Bool := fun u ↦ decide ((u.2 : ℕ) < k)
  have hcross : ∀ u v : Fin 4 × Fin n, (rectGridGraph 4 n).Adj u v → side u ≠ side v →
      ((u.1, ⟨k - 1, by omega⟩) = u ∧ (u.1, ⟨k, hkn⟩) = v) ∨
        ((u.1, ⟨k, hkn⟩) = u ∧ (u.1, ⟨k - 1, by omega⟩) = v) := fun u v hadj hne ↦ by
    rw [rectGridGraph_adj_iff] at hadj; have := u.2.isLt; have := v.2.isLt
    rcases hadj with ⟨hrow, hcol⟩ | ⟨hcol, _⟩
    · by_cases hu : (u.2 : ℕ) < k <;> by_cases hv : (v.2 : ℕ) < k
      · exact absurd (by simp [side, hu, hv]) hne
      · exact Or.inl ⟨Prod.ext rfl (Fin.ext (by dsimp; omega)),
          Prod.ext hrow (Fin.ext (by dsimp; omega))⟩
      · exact Or.inr ⟨Prod.ext rfl (Fin.ext (by dsimp; omega)),
          Prod.ext hrow (Fin.ext (by dsimp; omega))⟩
      · exact absurd (by simp [side, hu, hv]) hne
    · exact absurd (by simp [side, hcol]) hne
  obtain ⟨cA, hmem⟩ := const_dichotomy_of_barrier hdisj huniv hconnA hconnB side
    (fun u hu v hv hadj ↦ by_contra fun hne ↦
      (hcross u v hadj hne).elim
        (fun ⟨e1, e2⟩ ↦ Finset.disjoint_left.mp hdisj (e2 ▸ hv) ((hbar u.1).mp (e1 ▸ hu)))
        fun ⟨e1, e2⟩ ↦ Finset.disjoint_left.mp hdisj (e1 ▸ hu) ((hbar u.1).mp (e2 ▸ hv)))
    (fun u hu v hv hadj ↦ by_contra fun hne ↦
      (hcross u v hadj hne).elim
        (fun ⟨e1, e2⟩ ↦ Finset.disjoint_left.mp hdisj ((hbar u.1).mpr (e2 ▸ hv)) (e1 ▸ hu))
        fun ⟨e1, e2⟩ ↦ Finset.disjoint_left.mp hdisj ((hbar u.1).mpr (e1 ▸ hu)) (e2 ▸ hv))
    (u₀ := (0, ⟨0, by omega⟩)) (u₁ := (0, ⟨k, hkn⟩)) (by simp [side, hk0])
  have hsum : #A + #B = 4 * n := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  let Slt : Finset (Fin 4 × Fin n) :=
    (Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k)
  have hSlt_card : #Slt = 4 * k := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_filter_fin_lt n k (by omega)]
  have hn_eq : n = 2 * k := by
    cases hcA : cA
    · have : B = Slt := by ext ⟨i, j⟩; simp [Slt, hmem, side, hcA]
      have : #B = 4 * k := this ▸ hSlt_card; omega
    · have : A = Slt := by ext ⟨i, j⟩; simp [Slt, hmem, side, hcA]
      have : #A = 4 * k := this ▸ hSlt_card; omega
  intro i j
  have hrev : side (i.rev, j.rev) = !side (i, j) := by
    simp only [side, Fin.val_rev]; have := j.isLt
    cases h : decide ((j : ℕ) < k) <;> simp_all <;> omega
  simp only [hmem, hrev]; cases cA <;> cases side (i, j) <;> simp

private lemma complementSymm_of_row_barrier {n : ℕ} (hn : 0 < n)
    {A B : Finset (Fin 4 × Fin n)} (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 4 n).induce (A : Set (Fin 4 × Fin n))).Connected)
    (hconnB : ((rectGridGraph 4 n).induce (B : Set (Fin 4 × Fin n))).Connected)
    (hbar : ∀ j : Fin n, (1, j) ∈ A ↔ (2, j) ∈ B) :
    ∀ i : Fin 4, ∀ j : Fin n, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  let side : Fin 4 × Fin n → Bool := fun u ↦ decide ((u.1 : ℕ) < 2)
  have hcross : ∀ u v : Fin 4 × Fin n, (rectGridGraph 4 n).Adj u v → side u ≠ side v →
      ((1, u.2) = u ∧ (2, u.2) = v) ∨ ((2, u.2) = u ∧ (1, u.2) = v) := fun u v hadj hne ↦ by
    rw [rectGridGraph_adj_iff] at hadj; have := u.1.isLt; have := v.1.isLt
    rcases hadj with ⟨hrow, _⟩ | ⟨hcol, _⟩
    · exact absurd (by simp [side, hrow]) hne
    · by_cases hu : (u.1 : ℕ) < 2 <;> by_cases hv : (v.1 : ℕ) < 2
      · exact absurd (by simp only [side, decide_eq_true hu, decide_eq_true hv]) hne
      · exact Or.inl ⟨Prod.ext (Fin.ext (by dsimp; omega)) rfl,
          Prod.ext (Fin.ext (by dsimp; omega)) hcol⟩
      · exact Or.inr ⟨Prod.ext (Fin.ext (by dsimp; omega)) rfl,
          Prod.ext (Fin.ext (by dsimp; omega)) hcol⟩
      · exact absurd (by simp only [side, decide_eq_false hu, decide_eq_false hv]) hne
  obtain ⟨cA, hmem⟩ := const_dichotomy_of_barrier hdisj huniv hconnA hconnB side
    (fun u hu v hv hadj ↦ by_contra fun hne ↦
      (hcross u v hadj hne).elim
        (fun ⟨e1, e2⟩ ↦ Finset.disjoint_left.mp hdisj (e2 ▸ hv) ((hbar u.2).mp (e1 ▸ hu)))
        fun ⟨e1, e2⟩ ↦ Finset.disjoint_left.mp hdisj (e1 ▸ hu) ((hbar u.2).mp (e2 ▸ hv)))
    (fun u hu v hv hadj ↦ by_contra fun hne ↦
      (hcross u v hadj hne).elim
        (fun ⟨e1, e2⟩ ↦ Finset.disjoint_left.mp hdisj ((hbar u.2).mpr (e2 ▸ hv)) (e1 ▸ hu))
        fun ⟨e1, e2⟩ ↦ Finset.disjoint_left.mp hdisj ((hbar u.2).mpr (e1 ▸ hu)) (e2 ▸ hv))
    (u₀ := (0, ⟨0, hn⟩)) (u₁ := (3, ⟨0, hn⟩)) (by simp [side])
  intro i j
  have hrev : side (i.rev, j.rev) = !side (i, j) := by
    simp only [side, Fin.val_rev]; have := i.isLt
    cases h : decide ((i : ℕ) < 2) <;> simp_all <;> omega
  simp only [hmem, hrev]; cases cA <;> cases side (i, j) <;> simp

private lemma not_connected_row_missing {n : ℕ} {A : Finset (Fin 4 × Fin n)}
    (hconn : ((rectGridGraph 4 n).induce (A : Set (Fin 4 × Fin n))).Connected)
    (r : ℕ) {u v : Fin 4 × Fin n} (hu : u ∈ A) (hv : v ∈ A)
    (hu_lt : (u.1 : ℕ) < r) (hv_gt : r < (v.1 : ℕ))
    (hmiss : ∀ u' : Fin 4 × Fin n, (u'.1 : ℕ) = r → u' ∉ A) : False := by
  let side : Fin 4 × Fin n → Bool := fun z ↦ decide ((z.1 : ℕ) < r)
  have heq := const_of_connected_no_cross hconn side (fun x hx y hy hadj ↦ by_contra fun hne ↦ by
    rw [rectGridGraph_adj_iff] at hadj
    rcases hadj with ⟨hrow, _⟩ | ⟨_, hrow⟩
    · exact hne (by simp [side, hrow])
    · by_cases hx' : (x.1 : ℕ) < r <;> by_cases hy' : (y.1 : ℕ) < r
      · exact hne (by simp [side, hx', hy'])
      · exact hmiss y (by omega) hy
      · exact hmiss x (by omega) hx
      · exact hne (by simp [side, hx', hy'])) hu hv
  simp only [side, decide_eq_true hu_lt, decide_eq_false (by omega : ¬ (v.1 : ℕ) < r)] at heq
  cases heq

private lemma not_connected_col_missing {n : ℕ} {A : Finset (Fin 4 × Fin n)}
    (hconn : ((rectGridGraph 4 n).induce (A : Set (Fin 4 × Fin n))).Connected)
    (k : ℕ) (hk : k < n) {u v : Fin 4 × Fin n} (hu : u ∈ A) (hv : v ∈ A)
    (hu_lt : (u.2 : ℕ) < k) (hv_gt : k < (v.2 : ℕ))
    (hmiss : ∀ i : Fin 4, (i, ⟨k, hk⟩) ∉ A) : False := by
  let side : Fin 4 × Fin n → Bool := fun z ↦ decide ((z.2 : ℕ) < k)
  have heq := const_of_connected_no_cross hconn side (fun x hx y hy hadj ↦ by_contra fun hne ↦ by
    rw [rectGridGraph_adj_iff] at hadj
    rcases hadj with ⟨_, hcol⟩ | ⟨hcol, _⟩
    · by_cases hx' : (x.2 : ℕ) < k <;> by_cases hy' : (y.2 : ℕ) < k
      · exact hne (by simp [side, hx', hy'])
      · exact hmiss y.1 ((Prod.ext rfl (Fin.ext (by dsimp; omega)) : y = (y.1, ⟨k, hk⟩)) ▸ hy)
      · exact hmiss x.1 ((Prod.ext rfl (Fin.ext (by dsimp; omega)) : x = (x.1, ⟨k, hk⟩)) ▸ hx)
      · exact hne (by simp [side, hx', hy'])
    · exact hne (by simp [side, hcol])) hu hv
  simp only [side, decide_eq_true hu_lt, decide_eq_false (by omega : ¬ (v.2 : ℕ) < k)] at heq
  cases heq

private lemma nonSwap_row_shift_one {n : ℕ} (hn : 0 < n) {A B : Finset (Fin 4 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 4 n).induce (A : Set (Fin 4 × Fin n))).Connected)
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B) (b s₂ : ℤ)
    (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (he_eq : ∀ p : ℤ × ℤ, e p = (p.1 + 1, s₂ * p.2 + b)) : False := by
  have hrow3 : ∀ j : Fin n, (3, j) ∈ B := fun j ↦
    mem_B_of_out hdisj huniv he (by simp [he_eq])
  have hrow0 : ∀ j : Fin n, (0, j) ∈ A := fun j ↦
    mem_A_of_pre_out hdisj huniv he (p := (-1, s₂ * ((j : ℤ) - b)))
      (by ext <;> [simp [he_eq]; (rcases hs₂ with rfl | rfl <;> simp [he_eq])]) (Or.inl (by omega))
  have hb_eq : (s₂ = 1 ∧ b = 0) ∨ (s₂ = -1 ∧ b = (n : ℤ) - 1) := by
    obtain ⟨v0, _, hv0⟩ := mem_embedCells.mp
      (he ▸ Finset.mem_map_of_mem _ (mem_embedCells.mpr ⟨(0, ⟨0, hn⟩), hrow0 _, rfl⟩))
    obtain ⟨v1, _, hv1⟩ := mem_embedCells.mp
      (he ▸ Finset.mem_map_of_mem _ (mem_embedCells.mpr ⟨(0, ⟨n - 1, by omega⟩), hrow0 _, rfl⟩))
    have hv0_2 := congrArg Prod.snd ((hv0 : _ = e _).trans (he_eq _))
    have hv1_2 := congrArg Prod.snd ((hv1 : _ = e _).trans (he_eq _))
    simp only [Nat.cast_zero] at hv0_2 hv1_2
    have := v0.2.isLt; have := v1.2.isLt
    rcases hs₂ with rfl | rfl <;> [left; right] <;> exact ⟨rfl, by omega⟩
  have hrow1 : ∀ j : Fin n, (1, j) ∉ A := fun j hA ↦ by
    rcases hb_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp hdisj hA
        ((mem_A_iff_mem_B_of_eq he (u := (0, j)) (v := (1, j)) (by simp [he_eq])).mp (hrow0 j))
    · exact Finset.disjoint_left.mp hdisj hA ((mem_A_iff_mem_B_of_eq he
        (u := (0, j.rev)) (v := (1, j)) (by ext <;> simp [he_eq])).mp (hrow0 j.rev))
  have h20 : (2, (⟨0, hn⟩ : Fin n)) ∈ A := by
    rcases hb_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (mem_A_iff_mem_B_of_eq he (u := (2, ⟨0, hn⟩)) (v := (3, ⟨0, hn⟩))
        (by simp [he_eq])).mpr (hrow3 _)
    · exact (mem_A_iff_mem_B_of_eq he (u := (2, ⟨0, hn⟩)) (v := (3, (⟨0, hn⟩ : Fin n).rev))
        (by ext <;> [simp [he_eq]; (simp [he_eq]; omega)])).mpr (hrow3 _)
  exact not_connected_row_missing hconnA 1 (hrow0 ⟨0, hn⟩) h20 (by simp) (by simp)
    fun u hu hA ↦ hrow1 u.2 ((Prod.ext (Fin.ext hu) rfl : u = (1, u.2)) ▸ hA)

private lemma nonSwap_translate_pos {n : ℕ} (hn : 0 < n) {A B : Finset (Fin 4 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 4 n).induce (A : Set (Fin 4 × Fin n))).Connected)
    (hconnB : ((rectGridGraph 4 n).induce (B : Set (Fin 4 × Fin n))).Connected)
    (hcard : #A = #B) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (s₁ a b : ℤ) (hs₁a : (s₁ = 1 ∧ a = 0) ∨ (s₁ = -1 ∧ a = 3))
    (hb_pos : 0 < b) (hb_lt : b < n) (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.1 + a, p.2 + b)) :
    ∀ i : Fin 4, ∀ j : Fin n, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  let k : ℕ := b.toNat; have hk_eq : (k : ℤ) = b := Int.toNat_of_nonneg (le_of_lt hb_pos)
  have hk0 : 0 < k := by omega
  have hkn : k < n := by omega
  have hleft : ∀ i : Fin 4, ∀ j : Fin n, (j : ℕ) < k → (i, j) ∈ A := fun i j hj ↦
    mem_A_of_pre_out hdisj huniv he (p := (s₁ * (i : ℤ) + a, (j : ℤ) - b))
      (by rcases hs₁a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ext <;> simp [he_eq])
      (Or.inr (Or.inr (Or.inl (by omega))))
  have hright : ∀ i : Fin 4, ∀ j : Fin n, n - k ≤ (j : ℕ) → (i, j) ∈ B := fun i j hj ↦
    mem_B_of_out hdisj huniv he (Or.inr (Or.inr (Or.inr (by simp [he_eq]; omega))))
  rcases Nat.lt_trichotomy (2 * k) n with hlt | heq | hgt
  · exfalso
    have hcolk : ∀ i' : Fin 4, (i', ⟨k, hkn⟩) ∈ B := fun i' ↦ by
      rcases hs₁a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (mem_A_iff_mem_B_of_eq he (u := (i', ⟨0, hn⟩)) (v := (i', ⟨k, hkn⟩))
          (by ext <;> simp [he_eq, hk_eq])).mp (hleft i' ⟨0, hn⟩ hk0)
      · exact (mem_A_iff_mem_B_of_eq he (u := (i'.rev, ⟨0, hn⟩)) (v := (i', ⟨k, hkn⟩))
          (by have := i'.isLt; ext <;> simp [he_eq, hk_eq]; omega)).mp
            (hleft i'.rev ⟨0, hn⟩ hk0)
    have hlast : (0, ⟨n - 1 - k, by omega⟩) ∈ A := by
      rcases hs₁a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (mem_A_iff_mem_B_of_eq he (u := (0, ⟨n - 1 - k, by omega⟩))
          (v := (0, ⟨n - 1, by omega⟩)) (by ext <;> [simp [he_eq]; (simp [he_eq]; omega)])).mpr
            (hright 0 _ (by simp; omega))
      · exact (mem_A_iff_mem_B_of_eq he (u := (0, ⟨n - 1 - k, by omega⟩))
          (v := (3, ⟨n - 1, by omega⟩)) (by ext <;> [simp [he_eq]; (simp [he_eq]; omega)])).mpr
            (hright 3 _ (by simp; omega))
    rcases (by omega : n - 1 - k = k ∨ k < n - 1 - k) with hmid | hk_lt
    · have hlast' : (0, ⟨k, hkn⟩) ∈ A :=
        (congrArg (fun j' ↦ (0, j') ∈ A) (Fin.ext hmid)).mp hlast
      exact Finset.disjoint_left.mp hdisj hlast' (hcolk 0)
    · exact not_connected_col_missing hconnA k hkn (hleft 0 ⟨0, hn⟩ hk0) hlast
        (by simp [hk0]) (by simp [hk_lt]) fun i hA ↦ Finset.disjoint_left.mp hdisj hA (hcolk i)
  · exact complementSymm_of_col_barrier k hk0 hkn hdisj huniv hconnA hconnB hcard fun i ↦
      iff_of_true (hleft i ⟨k - 1, by omega⟩ (by simp; omega)) (hright i ⟨k, hkn⟩ (by simp; omega))
  · exact False.elim <| Finset.disjoint_left.mp hdisj (hleft 0 ⟨k - 1, by omega⟩ (by simp; omega))
      (hright 0 ⟨k - 1, by omega⟩ (by simp; omega))

private lemma nonSwap_translate {n : ℕ} (hn : 0 < n) {A B : Finset (Fin 4 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 4 n).induce (A : Set (Fin 4 × Fin n))).Connected)
    (hconnB : ((rectGridGraph 4 n).induce (B : Set (Fin 4 × Fin n))).Connected)
    (hcard : #A = #B) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (s₁ a b : ℤ) (hs₁a : (s₁ = 1 ∧ a = 0) ∨ (s₁ = -1 ∧ a = 3))
    (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.1 + a, p.2 + b)) :
    ∀ i : Fin 4, ∀ j : Fin n, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  by_cases hb0 : b = 0
  · subst hb0; rcases hs₁a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso
      have h00 : (0, (⟨0, hn⟩ : Fin n)) ∈ A ↔ (0, (⟨0, hn⟩ : Fin n)) ∈ B :=
        mem_A_iff_mem_B_of_eq he (by simp [he_eq])
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ (0, (⟨0, hn⟩ : Fin n))) with hA | hB
      · exact Finset.disjoint_left.mp hdisj hA (h00.mp hA)
      · exact Finset.disjoint_left.mp hdisj (h00.mpr hB) hB
    · exact complementSymm_of_row_barrier hn hdisj huniv hconnA hconnB fun j ↦
        mem_A_iff_mem_B_of_eq he (by ext <;> simp [he_eq])
  · by_cases hbig : b ≤ -(n : ℤ) ∨ (n : ℤ) ≤ b
    · exfalso; obtain ⟨⟨a₀, ha₀⟩⟩ := hconnA.nonempty
      exact Finset.disjoint_left.mp hdisj ha₀ (mem_B_of_out hdisj huniv he
        (Or.inr (Or.inr (by simp only [he_eq]; have := a₀.2.isLt; omega))))
    · rcases (by omega : 0 < b ∨ b < 0) with hb_pos | hb_neg
      · exact nonSwap_translate_pos hn hdisj huniv hconnA hconnB hcard he s₁ a b hs₁a
          hb_pos (by omega) he_eq
      · have he_symm : ∀ p : ℤ × ℤ, e.symm p = (s₁ * p.1 + a, p.2 + (-b)) := fun p ↦ by
          apply e.injective; rw [e.apply_symm_apply]
          rcases hs₁a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ext <;> simp [he_eq]
        have hres := nonSwap_translate_pos hn hdisj.symm (Finset.union_comm A B ▸ huniv)
          hconnB hconnA hcard.symm (map_symm_embedCells he) s₁ a (-b) hs₁a
          (by omega) (by omega) he_symm
        intro i j; simpa using (hres i.rev j.rev).symm

private lemma nonSwap_flipH_shift_eq {n : ℕ} (hn : 0 < n) {A B : Finset (Fin 4 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (s₁ a b : ℤ) (hs₁a : (s₁ = 1 ∧ a = 0) ∨ (s₁ = -1 ∧ a = 3))
    (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.1 + a, -p.2 + b)) : b = (n : ℤ) - 1 := by
  by_contra hne; rcases (by omega : b < (n : ℤ) - 1 ∨ (n : ℤ) - 1 < b) with hlt | hgt
  · exact Finset.disjoint_left.mp hdisj
      (mem_A_of_pre_out hdisj huniv he (v := (0, ⟨n - 1, by omega⟩))
        (p := (a, b - ((n - 1 : ℕ) : ℤ)))
        (by rcases hs₁a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ext <;> simp [he_eq])
        (Or.inr (Or.inr (Or.inl (by omega)))))
      (mem_B_of_out hdisj huniv he (u := (0, ⟨n - 1, by omega⟩))
        (Or.inr (Or.inr (Or.inl (by simp [he_eq]; omega)))))
  · exact Finset.disjoint_left.mp hdisj
      (mem_A_of_pre_out hdisj huniv he (v := (0, ⟨0, hn⟩)) (p := (a, b))
        (by rcases hs₁a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ext <;> simp [he_eq])
        (Or.inr (Or.inr (Or.inr (by omega)))))
      (mem_B_of_out hdisj huniv he (u := (0, ⟨0, hn⟩))
        (Or.inr (Or.inr (Or.inr (by simp [he_eq]; omega)))))

private lemma complementSymm_of_half_rows {n : ℕ} {X Y : Finset (Fin 4 × Fin n)}
    (hdisj : Disjoint X Y) (h01 : ∀ i : Fin 4, ∀ j : Fin n, (i : ℕ) < 2 → (i, j) ∈ Y)
    (h23 : ∀ i : Fin 4, ∀ j : Fin n, 2 ≤ (i : ℕ) → (i, j) ∈ X) :
    ∀ i : Fin 4, ∀ j : Fin n, (i, j) ∈ X ↔ (i.rev, j.rev) ∈ Y := fun i j ↦ by
  have := i.isLt; have := Fin.val_rev i
  exact ⟨fun hX ↦ h01 i.rev j.rev
      (by_contra fun h ↦ Finset.disjoint_left.mp hdisj hX (h01 i j (by omega))),
    fun hY ↦ h23 i j
      (by_contra fun h ↦ Finset.disjoint_left.mp hdisj (h23 i.rev j.rev (by omega)) hY)⟩

private lemma nonSwap_case {n : ℕ} (hn : 0 < n) {A B : Finset (Fin 4 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 4 n).induce (A : Set (Fin 4 × Fin n))).Connected)
    (hconnB : ((rectGridGraph 4 n).induce (B : Set (Fin 4 × Fin n))).Connected)
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (a b s₁ s₂ : ℤ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.1 + a, s₂ * p.2 + b)) :
    ∀ i : Fin 4, ∀ j : Fin n, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  have hcard : #A = #B := card_eq_of_areCongruentPieces ((areCongruentPieces_iff).mpr ⟨e, he⟩)
  rcases hs₁ with rfl | rfl
  · simp only [one_mul] at he_eq
    by_cases ha_out : a ≤ -4 ∨ 4 ≤ a
    · exfalso; obtain ⟨⟨a₀, ha₀⟩⟩ := hconnA.nonempty
      exact Finset.disjoint_left.mp hdisj ha₀
        (mem_B_of_out hdisj huniv he (by simp only [he_eq]; have := a₀.1.isLt; omega))
    · have ha_range : a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases ha_range with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim <| Finset.disjoint_left.mp hdisj
          (mem_A_of_pre_out hdisj huniv he (v := (1, ⟨0, hn⟩)) (p := (4, s₂ * (-b)))
            (by ext <;> [simp [he_eq]; (rcases hs₂ with rfl | rfl <;> simp [he_eq])])
            (Or.inr (Or.inl (by omega))))
          (mem_B_of_out hdisj huniv he (u := (1, ⟨0, hn⟩)) (Or.inl (by simp [he_eq])))
      · exact complementSymm_of_half_rows hdisj
          (fun i j hi ↦ mem_B_of_out hdisj huniv he (Or.inl (by simp [he_eq]; omega)))
          fun i j hi ↦ mem_A_of_pre_out hdisj huniv he (p := ((i : ℤ) + 2, s₂ * ((j : ℤ) - b)))
            (by ext <;> [simp [he_eq]; (rcases hs₂ with rfl | rfl <;> simp [he_eq])])
            (Or.inr (Or.inl (by omega)))
      · exfalso
        have he_symm : ∀ p : ℤ × ℤ, e.symm p = (p.1 + 1, s₂ * p.2 + (-s₂ * b)) := fun p ↦ by
          apply e.injective; rw [e.apply_symm_apply]
          rcases hs₂ with rfl | rfl <;> ext <;> simp [he_eq]
        exact nonSwap_row_shift_one hn hdisj.symm (Finset.union_comm A B ▸ huniv)
          hconnB (map_symm_embedCells he) (-s₂ * b) s₂ hs₂ he_symm
      · rcases hs₂ with rfl | rfl
        · exact nonSwap_translate hn hdisj huniv hconnA hconnB hcard he 1 0 b
            (Or.inl ⟨rfl, rfl⟩) (by simpa using he_eq)
        · have hb := nonSwap_flipH_shift_eq hn hdisj huniv he 1 0 b
            (Or.inl ⟨rfl, rfl⟩) (by simpa using he_eq)
          subst hb; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
          · refine complementSymm_of_col_barrier k (by omega) (by omega) hdisj huniv hconnA hconnB
              hcard fun i ↦ mem_A_iff_mem_B_of_eq he ?_
            ext <;> [simp [he_eq]; (simp [he_eq]; omega)]
          · exfalso
            have hmid : (0, (⟨k, by omega⟩ : Fin (2 * k + 1))) ∈ A ↔
                (0, (⟨k, by omega⟩ : Fin (2 * k + 1))) ∈ B :=
              mem_A_iff_mem_B_of_eq he (by ext <;> [simp [he_eq]; (simp [he_eq]; omega)])
            rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ
                (0, (⟨k, by omega⟩ : Fin (2 * k + 1)))) with hA | hB
            · exact Finset.disjoint_left.mp hdisj hA (hmid.mp hA)
            · exact Finset.disjoint_left.mp hdisj (hmid.mpr hB) hB
      · exact False.elim (nonSwap_row_shift_one hn hdisj huniv hconnA he b s₂ hs₂ he_eq)
      · intro i j; simpa only [Fin.rev_rev] using (complementSymm_of_half_rows hdisj.symm
          (fun x y hx ↦ mem_A_of_pre_out hdisj huniv he (p := ((x : ℤ) - 2, s₂ * ((y : ℤ) - b)))
            (by ext <;> [simp [he_eq]; (rcases hs₂ with rfl | rfl <;> simp [he_eq])])
            (Or.inl (by omega)))
          (fun x y hx ↦ mem_B_of_out hdisj huniv he (Or.inr (Or.inl (by simp [he_eq]; omega))))
          i.rev j.rev).symm
      · exact False.elim <| Finset.disjoint_left.mp hdisj
          (mem_A_of_pre_out hdisj huniv he (v := (1, ⟨0, hn⟩)) (p := (-2, s₂ * (-b)))
            (by ext <;> [simp [he_eq]; (rcases hs₂ with rfl | rfl <;> simp [he_eq])])
            (Or.inl (by omega)))
          (mem_B_of_out hdisj huniv he (u := (1, ⟨0, hn⟩)) (Or.inr (Or.inl (by simp [he_eq]))))
  · have ha3 : a = 3 := by_contra fun hne ↦ by
      rcases (by omega : a < 3 ∨ 3 < a) with hlt | hgt
      · exact Finset.disjoint_left.mp hdisj
          (mem_A_of_pre_out hdisj huniv he (v := (3, ⟨0, hn⟩)) (p := (a - 3, s₂ * (-b)))
            (by ext <;> [simp [he_eq]; (rcases hs₂ with rfl | rfl <;> simp [he_eq])])
            (Or.inl (by omega)))
          (mem_B_of_out hdisj huniv he (u := (3, ⟨0, hn⟩)) (Or.inl (by simp [he_eq]; omega)))
      · exact Finset.disjoint_left.mp hdisj
          (mem_A_of_pre_out hdisj huniv he (v := (0, ⟨0, hn⟩)) (p := (a, s₂ * (-b)))
            (by ext <;> [simp [he_eq]; (rcases hs₂ with rfl | rfl <;> simp [he_eq])])
            (Or.inr (Or.inl (by omega))))
          (mem_B_of_out hdisj huniv he (u := (0, ⟨0, hn⟩))
            (Or.inr (Or.inl (by simp [he_eq]; omega))))
    subst ha3; rcases hs₂ with rfl | rfl
    · exact nonSwap_translate hn hdisj huniv hconnA hconnB hcard he (-1) 3 b
        (Or.inr ⟨rfl, rfl⟩) (by simpa using he_eq)
    · have hb := nonSwap_flipH_shift_eq hn hdisj huniv he (-1) 3 b
        (Or.inr ⟨rfl, rfl⟩) (by simpa using he_eq)
      subst hb; intro i j; refine mem_A_iff_mem_B_of_eq he ?_
      have := i.isLt; have := j.isLt; ext <;> [simp [he_eq]; simp [he_eq]] <;> omega

private lemma convex_interval_of_zero {m k : ℕ} (hm : 0 < m) (S : Finset (Fin m))
    (hconv : ∀ x y z : Fin m, x ≤ y → y ≤ z → x ∈ S → z ∈ S → y ∈ S)
    (hcard : #S = k) (hkm : k ≤ m) (h0 : ⟨0, hm⟩ ∈ S) :
    S = Finset.univ.filter fun x : Fin m ↦ (x : ℕ) < k := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [card_filter_fin_lt m k hkm, hcard])
  rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; by_contra hge
  have hsub_x : Finset.univ.filter (fun y : Fin m ↦ (y : ℕ) < (x : ℕ) + 1) ⊆ S := fun y hy ↦
    hconv ⟨0, hm⟩ y x (Fin.mk_le_mk.mpr (Nat.zero_le _))
      (Fin.mk_le_mk.mpr (by have := (Finset.mem_filter.mp hy).2; omega)) h0 hx
  have hcard_x := Finset.card_le_card hsub_x
  rw [card_filter_fin_lt m ((x : ℕ) + 1) (by have := x.isLt; omega)] at hcard_x; omega

private lemma convex_cover_dichotomy {m k : ℕ} (hk : 0 < k) (hkm : k < m)
    (S₁ S₂ : Finset (Fin m))
    (hc₁ : ∀ x y z : Fin m, x ≤ y → y ≤ z → x ∈ S₁ → z ∈ S₁ → y ∈ S₁)
    (hc₂ : ∀ x y z : Fin m, x ≤ y → y ≤ z → x ∈ S₂ → z ∈ S₂ → y ∈ S₂)
    (hcard₁ : #S₁ = k) (hcard₂ : #S₂ = k) (huniv : S₁ ∪ S₂ = Finset.univ) :
    (S₁ = (Finset.univ.filter fun x : Fin m ↦ (x : ℕ) < k) ∧
      S₂ = (Finset.univ.filter fun x : Fin m ↦ m - k ≤ (x : ℕ))) ∨
    (S₂ = (Finset.univ.filter fun x : Fin m ↦ (x : ℕ) < k) ∧
      S₁ = (Finset.univ.filter fun x : Fin m ↦ m - k ≤ (x : ℕ))) := by
  have hm : 0 < m := by omega
  have half : ∀ (X Y : Finset (Fin m)),
      (∀ x y z : Fin m, x ≤ y → y ≤ z → x ∈ X → z ∈ X → y ∈ X) →
      (∀ x y z : Fin m, x ≤ y → y ≤ z → x ∈ Y → z ∈ Y → y ∈ Y) →
      #X = k → #Y = k → X ∪ Y = Finset.univ → ⟨0, hm⟩ ∈ X →
      X = (Finset.univ.filter fun x : Fin m ↦ (x : ℕ) < k) ∧
        Y = (Finset.univ.filter fun x : Fin m ↦ m - k ≤ (x : ℕ)) :=
    fun X Y hX hY hkX hkY hXY h0X ↦ by
      have hX_eq := convex_interval_of_zero hm X hX hkX (by omega) h0X
      have htopY : (⟨m - 1, by omega⟩ : Fin m) ∈ Y :=
        (Finset.mem_union.mp (hXY ▸ Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))).resolve_left
          (by rw [hX_eq, Finset.mem_filter]; dsimp; omega)
      let revEmb : Fin m ↪ Fin m := ⟨Fin.rev, Fin.rev_injective⟩
      have hYrev := convex_interval_of_zero hm (Y.map revEmb) (fun x y z hxy hyz hx hz ↦ by
        rw [Finset.mem_map] at hx hz ⊢
        obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨z', hz', rfl⟩ := hz
        refine ⟨y.rev, hY z' y.rev x' (Fin.rev_le_rev.mp ?_) (Fin.rev_le_rev.mp ?_) hz' hx', ?_⟩
        · simpa [revEmb] using hyz
        · simpa [revEmb] using hxy
        · simp [revEmb])
        (by rw [Finset.card_map, hkY]) (by omega)
        (Finset.mem_map.mpr ⟨⟨m - 1, by omega⟩, htopY, Fin.ext (by simp [revEmb]; omega)⟩)
      refine ⟨hX_eq, ?_⟩; ext x
      have hx := Finset.ext_iff.mp hYrev x.rev
      rw [Finset.mem_map, Finset.mem_filter] at hx
      simp only [Finset.mem_univ, true_and, Fin.val_rev, revEmb] at hx
      have hx' : x ∈ Y ↔ m - (↑x + 1) < k :=
        (⟨fun hxY ↦ ⟨x, hxY, rfl⟩, fun ⟨y, hy, hy_eq⟩ ↦ Fin.rev_injective hy_eq ▸ hy⟩ :
          x ∈ Y ↔ ∃ y ∈ Y, y.rev = x.rev).trans hx
      rw [hx', Finset.mem_filter]; simp only [Finset.mem_univ, true_and]; have := x.isLt; omega
  rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ (⟨0, hm⟩ : Fin m)) with h0₁ | h0₂
  · exact Or.inl (half S₁ S₂ hc₁ hc₂ hcard₁ hcard₂ huniv h0₁)
  · exact Or.inr (half S₂ S₁ hc₂ hc₁ hcard₂ hcard₁ (Finset.union_comm S₁ S₂ ▸ huniv) h0₂)

private lemma not_corners_disjoint_4x4 {S₁ S₂ : Finset (Fin 4 × Fin 4)}
    (hdisj : Disjoint S₁ S₂)
    (hconn₁ : ((rectGridGraph 4 4).induce (S₁ : Set (Fin 4 × Fin 4))).Connected)
    (hconn₂ : ((rectGridGraph 4 4).induce (S₂ : Set (Fin 4 × Fin 4))).Connected)
    (h00 : (0, 0) ∈ S₁) (h33 : (3, 3) ∈ S₁) (h30 : (3, 0) ∈ S₂) (h03 : (0, 3) ∈ S₂) :
    False := by
  let shiftHom : rectGridGraph 4 4 →g rectGridGraph 4 6 :=
    { toFun := fun u ↦ (u.1, ⟨(u.2 : ℕ) + 1, by have := u.2.isLt; omega⟩)
      map_rel' := fun {u v} h ↦ by
        rw [rectGridGraph_adj_iff] at h ⊢
        rcases h with ⟨h1, h2 | h2⟩ | ⟨h2, h1⟩
        · exact Or.inl ⟨h1, Or.inl (by dsimp; omega)⟩
        · exact Or.inl ⟨h1, Or.inr (by dsimp; omega)⟩
        · exact Or.inr ⟨Fin.ext (by have := congrArg Fin.val h2; dsimp; omega), h1⟩ }
  have exists_walk : ∀ {S : Finset (Fin 4 × Fin 4)},
      ((rectGridGraph 4 4).induce (S : Set _)).Connected →
      ∀ {u v : Fin 4 × Fin 4}, u ∈ S → v ∈ S →
        ∃ q : (rectGridGraph 4 4).Walk u v, ∀ z ∈ q.support, z ∈ S := fun hconn u v hu hv ↦ by
    obtain ⟨q⟩ := hconn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨q.map ⟨Subtype.val, fun h ↦ h⟩, fun z hz ↦ ?_⟩
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz; obtain ⟨⟨w, hw⟩, _, rfl⟩ := hz; exact hw
  obtain ⟨p₀, hp₀⟩ := exists_walk hconn₁ h00 h33; obtain ⟨w₀, hw₀⟩ := exists_walk hconn₂ h30 h03
  let p : (rectGridGraph 4 6).Walk (0, 0) (3, 4) :=
    .cons (by rw [rectGridGraph_adj_iff]; exact Or.inl ⟨rfl, Or.inl rfl⟩) (p₀.map shiftHom)
  let w : (rectGridGraph 4 6).Walk (3, 0) (0, 4) :=
    .cons (by rw [rectGridGraph_adj_iff]; exact Or.inl ⟨rfl, Or.inl rfl⟩) (w₀.map shiftHom)
  obtain ⟨u, hup, huw⟩ := not_disjoint_walks_interleaving_boundary (m := 4) (n := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) p w
  have hp_mem : u = (0, 0) ∨ ∃ a ∈ S₁, shiftHom a = u :=
    (List.mem_cons.mp hup).elim Or.inl fun hp' ↦ by
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hp'
    obtain ⟨a, ha, rfl⟩ := hp'; exact Or.inr ⟨a, hp₀ a ha, rfl⟩
  have hw_mem : u = (3, 0) ∨ ∃ b ∈ S₂, shiftHom b = u :=
    (List.mem_cons.mp huw).elim Or.inl fun hw' ↦ by
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw'
    obtain ⟨b, hb, rfl⟩ := hw'; exact Or.inr ⟨b, hw₀ b hb, rfl⟩
  rcases hp_mem with rfl | ⟨a, ha, rfl⟩ <;> rcases hw_mem with h30_eq | ⟨b, hb, hsh⟩
  · cases h30_eq
  · have := congrArg (fun z : Fin 4 × Fin 6 ↦ (z.2 : ℕ)) hsh; simp [shiftHom] at this
  · have := congrArg (fun z : Fin 4 × Fin 6 ↦ (z.2 : ℕ)) h30_eq; simp [shiftHom] at this
  · have hab : a = b := Prod.ext (congrArg Prod.fst hsh).symm (Fin.ext (by
      have hz := congrArg (fun z : Fin 4 × Fin 6 ↦ (z.2 : ℕ)) hsh; dsimp [shiftHom] at hz; omega))
    exact Finset.disjoint_left.mp hdisj ha (hab ▸ hb)

private lemma swap_conj_iso {n : ℕ} {A B : Finset (Fin 4 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 4 n).induce (A : Set (Fin 4 × Fin n))).Connected)
    (hconnB : ((rectGridGraph 4 n).induce (B : Set (Fin 4 × Fin n))).Connected)
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (σ : rectGridGraph 4 n ≃g rectGridGraph 4 n) (φ : gridGraphZ2 ≃g gridGraphZ2)
    (hφ : ∀ u : Fin 4 × Fin n, φ ((u.1 : ℤ), (u.2 : ℤ)) = (((σ u).1 : ℤ), ((σ u).2 : ℤ))) :
    Disjoint (A.map σ.toEquiv.toEmbedding) (B.map σ.toEquiv.toEmbedding) ∧
      A.map σ.toEquiv.toEmbedding ∪ B.map σ.toEquiv.toEmbedding = Finset.univ ∧
      ((rectGridGraph 4 n).induce ((A.map σ.toEquiv.toEmbedding : Finset _) : Set _)).Connected ∧
      ((rectGridGraph 4 n).induce ((B.map σ.toEquiv.toEmbedding : Finset _) : Set _)).Connected ∧
      (embedCells (A.map σ.toEquiv.toEmbedding)).map ((φ.symm.trans e).trans φ).toEquiv.toEmbedding
        = embedCells (B.map σ.toEquiv.toEmbedding) := by
  have hind : ∀ S : Finset (Fin 4 × Fin n), ((rectGridGraph 4 n).induce (S : Set _)).Connected →
      ((rectGridGraph 4 n).induce ((S.map σ.toEquiv.toEmbedding : Finset _) : Set _)).Connected :=
    fun S hS ↦ (SimpleGraph.Iso.connected_iff
      ({ toFun := fun u ↦ ⟨σ u.1, Finset.mem_map_of_mem _ u.2⟩
         invFun := fun v ↦ ⟨σ.symm v.1, Finset.mem_map_equiv.mp v.2⟩
         left_inv := fun u ↦ Subtype.ext (σ.symm_apply_apply u.1)
         right_inv := fun v ↦ Subtype.ext (σ.apply_symm_apply v.1)
         map_rel_iff' := σ.map_rel_iff } :
        (rectGridGraph 4 n).induce (S : Set _) ≃g
          (rectGridGraph 4 n).induce ((S.map σ.toEquiv.toEmbedding : Finset _) : Set _)
      )).mp hS
  have hmap : ∀ S : Finset (Fin 4 × Fin n),
      embedCells (S.map σ.toEquiv.toEmbedding) = (embedCells S).map φ.toEquiv.toEmbedding := by
    intro S; rw [embedCells_def, embedCells_def, Finset.map_map, Finset.map_map]
    congr 1; exact Function.Embedding.ext fun u ↦ (hφ u).symm
  refine ⟨(Finset.disjoint_map _).mpr hdisj, by rw [← Finset.map_union, huniv]; ext u; simp,
    hind A hconnA, hind B hconnB, ?_⟩
  rw [hmap A, hmap B, ← he, Finset.map_map, Finset.map_map]
  congr 1; exact Function.Embedding.ext fun p ↦ by simp

private lemma swap_conj_flipV {n : ℕ} {A B : Finset (Fin 4 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 4 n).induce (A : Set (Fin 4 × Fin n))).Connected)
    (hconnB : ((rectGridGraph 4 n).induce (B : Set (Fin 4 × Fin n))).Connected)
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (a b s₁ s₂ : ℤ) (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.2 + a, s₂ * p.1 + b))
    (h : ∀ {A' B' : Finset (Fin 4 × Fin n)}, Disjoint A' B' → A' ∪ B' = Finset.univ →
      ((rectGridGraph 4 n).induce (A' : Set (Fin 4 × Fin n))).Connected →
      ((rectGridGraph 4 n).induce (B' : Set (Fin 4 × Fin n))).Connected →
      ∀ e' : gridGraphZ2 ≃g gridGraphZ2,
        (embedCells A').map e'.toEquiv.toEmbedding = embedCells B' →
        (∀ p : ℤ × ℤ, e' p = ((-s₁) * p.2 + (3 - a), (-s₂) * p.1 + (3 * s₂ + b))) →
        ∀ i : Fin 4, ∀ j : Fin n, (i, j) ∈ A' ↔ (i.rev, j.rev) ∈ B') :
    ∀ i : Fin 4, ∀ j : Fin n, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  let φ : gridGraphZ2 ≃g gridGraphZ2 := gridReflectXIso.trans (gridTranslateIso (3, 0))
  have hφ : ∀ p : ℤ × ℤ, φ p = (3 - p.1, p.2) := fun p ↦ by ext <;> simp [φ]; omega
  have hφs : ∀ p : ℤ × ℤ, φ.symm p = (3 - p.1, p.2) := fun p ↦ by
    apply φ.injective; rw [φ.apply_symm_apply, hφ]; ext <;> simp
  obtain ⟨hD', hU', hCA', hCB', he'⟩ :=
    swap_conj_iso hdisj huniv hconnA hconnB he (rectFlipVIso 4 n) φ fun u ↦ by
      have := u.1.isLt; rw [hφ]; ext; · simp; omega
      · simp
  have hres := h hD' hU' hCA' hCB' ((φ.symm.trans e).trans φ) he' fun p ↦ by
    simp only [RelIso.trans_apply, hφs, hφ, he_eq]; ext <;> dsimp <;> ring
  have hiff : ∀ S : Finset (Fin 4 × Fin n), ∀ x y,
      (x, y) ∈ S.map (rectFlipVIso 4 n).toEquiv.toEmbedding ↔ (x.rev, y) ∈ S := fun S x y ↦ by
    rw [Finset.mem_map_equiv]; rfl
  intro i j; have h0 := hres i.rev j; simp only [hiff, Fin.rev_rev] at h0; exact h0

private lemma swap_conj_flipH {n : ℕ} {A B : Finset (Fin 4 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 4 n).induce (A : Set (Fin 4 × Fin n))).Connected)
    (hconnB : ((rectGridGraph 4 n).induce (B : Set (Fin 4 × Fin n))).Connected)
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (a b s₁ s₂ : ℤ) (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.2 + a, s₂ * p.1 + b))
    (h : ∀ {A' B' : Finset (Fin 4 × Fin n)}, Disjoint A' B' → A' ∪ B' = Finset.univ →
      ((rectGridGraph 4 n).induce (A' : Set (Fin 4 × Fin n))).Connected →
      ((rectGridGraph 4 n).induce (B' : Set (Fin 4 × Fin n))).Connected →
      ∀ e' : gridGraphZ2 ≃g gridGraphZ2,
        (embedCells A').map e'.toEquiv.toEmbedding = embedCells B' →
        (∀ p : ℤ × ℤ, e' p = ((-s₁) * p.2 + (s₁ * ((n : ℤ) - 1) + a),
          (-s₂) * p.1 + ((n : ℤ) - 1 - b))) →
        ∀ i : Fin 4, ∀ j : Fin n, (i, j) ∈ A' ↔ (i.rev, j.rev) ∈ B') :
    ∀ i : Fin 4, ∀ j : Fin n, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  let φ : gridGraphZ2 ≃g gridGraphZ2 := gridReflectYIso.trans (gridTranslateIso (0, (n : ℤ) - 1))
  have hφ : ∀ p : ℤ × ℤ, φ p = (p.1, (n : ℤ) - 1 - p.2) := fun p ↦ by ext <;> simp [φ]; omega
  have hφs : ∀ p : ℤ × ℤ, φ.symm p = (p.1, (n : ℤ) - 1 - p.2) := fun p ↦ by
    apply φ.injective; rw [φ.apply_symm_apply, hφ]; ext <;> simp
  obtain ⟨hD', hU', hCA', hCB', he'⟩ :=
    swap_conj_iso hdisj huniv hconnA hconnB he (rectFlipHIso 4 n) φ fun u ↦ by
      have := u.2.isLt; rw [hφ]; ext; · simp
      · simp; omega
  have hres := h hD' hU' hCA' hCB' ((φ.symm.trans e).trans φ) he' fun p ↦ by
    simp only [RelIso.trans_apply, hφs, hφ, he_eq]; ext <;> dsimp <;> ring
  have hiff : ∀ S : Finset (Fin 4 × Fin n), ∀ x y,
      (x, y) ∈ S.map (rectFlipHIso 4 n).toEquiv.toEmbedding ↔ (x, y.rev) ∈ S := fun S x y ↦ by
    rw [Finset.mem_map_equiv]; rfl
  intro i j; have h0 := hres i j.rev; simp only [hiff, Fin.rev_rev] at h0; exact h0

private lemma swap_n3_canon_s1 {A B : Finset (Fin 4 × Fin 3)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (a b s₂ : ℤ) (hs₂ : s₂ = 1 ∨ s₂ = -1) (he_eq : ∀ p : ℤ × ℤ, e p = (p.2 + a, s₂ * p.1 + b))
    (hIA : (Finset.univ.filter fun i : Fin 4 ↦ 0 ≤ s₂ * (i : ℤ) + b ∧ s₂ * (i : ℤ) + b < 3) =
      Finset.univ.filter fun i : Fin 4 ↦ (i : ℕ) < 3)
    (hIB : (Finset.univ.filter fun i' : Fin 4 ↦ ∃ j : Fin 3, (j : ℤ) + a = (i' : ℤ)) =
      Finset.univ.filter fun i' : Fin 4 ↦ 1 ≤ (i' : ℕ)) :
    ∀ i : Fin 4, ∀ j : Fin 3, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  have hrow0 : ∀ j : Fin 3, (0, j) ∈ A := fun j ↦ by
    have hnot : (0 : Fin 4) ∉ Finset.univ.filter
        (fun i' : Fin 4 ↦ ∃ j : Fin 3, (j : ℤ) + a = i') := by
      rw [hIB, Finset.mem_filter]; decide
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hnot
    change ∀ t : Fin 3, ¬ ((t : ℤ) + a = 0) at hnot
    refine mem_A_of_pre_out hdisj huniv he (p := (s₂ * ((j : ℤ) - b), -a))
      (by rcases hs₂ with rfl | rfl <;> ext <;> simp [he_eq]) ?_
    rcases lt_or_ge (-a) 0 with hlt | hge
    · exact Or.inr (Or.inr (Or.inl hlt))
    · refine Or.inr (Or.inr (Or.inr (by_contra fun hlt3 ↦ ?_)))
      exact hnot ⟨(-a).toNat, by omega⟩ (by dsimp; omega)
  have hrow3 : ∀ j : Fin 3, (3, j) ∈ B := fun j ↦ by
    have hnot : (3 : Fin 4) ∉ Finset.univ.filter
        (fun i : Fin 4 ↦ 0 ≤ s₂ * (i : ℤ) + b ∧ s₂ * (i : ℤ) + b < 3) := by
      rw [hIA, Finset.mem_filter]; decide
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    change ¬ (0 ≤ s₂ * (3 : ℤ) + b ∧ s₂ * (3 : ℤ) + b < 3) at hnot
    refine mem_B_of_out hdisj huniv he ?_; simp only [he_eq]
    rcases lt_or_ge (s₂ * (3 : ℤ) + b) 0 with hlt | hge
    · exact Or.inr (Or.inr (Or.inl hlt))
    · exact Or.inr (Or.inr (Or.inr (by_contra fun hlt3 ↦ hnot ⟨hge, by dsimp at hlt3 ⊢; omega⟩)))
  have ha1 : a = 1 := by
    have h_in : ∀ j : Fin 3, 1 ≤ (j : ℤ) + a ∧ (j : ℤ) + a ≤ 3 := fun j ↦ by
      obtain ⟨v, _, hv⟩ := mem_embedCells.mp
        (he ▸ Finset.mem_map_of_mem _ (mem_embedCells.mpr ⟨(0, j), hrow0 j, rfl⟩))
      have hv1 : (v.1 : ℤ) = (j : ℤ) + a := by simpa [he_eq] using congrArg Prod.fst hv
      have hm : v.1 ∈ Finset.univ.filter fun i' : Fin 4 ↦ 1 ≤ (i' : ℕ) :=
        hIB ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hv1.symm⟩
      rw [Finset.mem_filter] at hm; have := v.1.isLt; omega
    have h0 := h_in 0; have h2 := h_in 2
    change 1 ≤ (0 : ℤ) + a ∧ _ at h0; change _ ∧ (2 : ℤ) + a ≤ 3 at h2; omega
  have hb_eq : (s₂ = 1 ∧ b = 0) ∨ (s₂ = -1 ∧ b = 2) := by
    have h0 := (Finset.ext_iff.mp hIA 0).mpr (by decide)
    have h2 := (Finset.ext_iff.mp hIA 2).mpr (by decide)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h2
    change 0 ≤ s₂ * (0 : ℤ) + b ∧ _ at h0; change 0 ≤ s₂ * (2 : ℤ) + b ∧ _ < 3 at h2
    rcases hs₂ with rfl | rfl <;> [left; right] <;> exact ⟨rfl, by omega⟩
  have hnotA : ∀ u ∈ B, u ∉ A := fun u hu ha ↦ Finset.disjoint_left.mp hdisj ha hu
  have hnotB : ∀ u ∈ A, u ∉ B := fun u ha hu ↦ Finset.disjoint_left.mp hdisj ha hu
  subst ha1; rcases hb_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h10 : (1, 0) ∈ B := (mem_A_iff_mem_B_of_eq he (by simp [he_eq])).mp (hrow0 0)
    have h20 : (2, 0) ∈ B := (mem_A_iff_mem_B_of_eq he (by simp [he_eq])).mp (hrow0 1)
    have h11 : (1, 1) ∈ A := (not_mem_B_iff_mem_A hdisj huniv (1, 1)).mp fun h ↦
      hnotA _ h10 ((mem_A_iff_mem_B_of_eq he (u := (1, 0)) (v := (1, 1)) (by simp [he_eq])).mpr h)
    have h21 : (2, 1) ∈ B := (mem_A_iff_mem_B_of_eq he (by simp [he_eq])).mp h11
    have h12 : (1, 2) ∈ A := (mem_A_iff_mem_B_of_eq he (by simp [he_eq])).mpr (hrow3 1)
    have h22 : (2, 2) ∈ A := (mem_A_iff_mem_B_of_eq he (by simp [he_eq])).mpr (hrow3 2)
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [hrow0, hrow3, h10, h20, h11, h21, h12, h22, hnotA, hnotB]
  · exact False.elim <| Finset.disjoint_left.mp hdisj
      ((mem_A_iff_mem_B_of_eq he (u := (2, 2)) (v := (3, 0)) (by simp [he_eq])).mpr (hrow3 0))
      ((mem_A_iff_mem_B_of_eq he (u := (0, 1)) (v := (2, 2)) (by simp [he_eq])).mp (hrow0 1))

private lemma swap_ge5_left_right_cols {n : ℕ} (hn4 : 4 ≤ n) {A B : Finset (Fin 4 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (a b s₁ s₂ : ℤ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.2 + a, s₂ * p.1 + b))
    (hJA : (Finset.univ.filter fun j : Fin n ↦ 0 ≤ s₁ * (j : ℤ) + a ∧ s₁ * (j : ℤ) + a < 4) =
      Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < 4)
    (hJB : (Finset.univ.filter fun j' : Fin n ↦ ∃ i : Fin 4, s₂ * (i : ℤ) + b = (j' : ℤ)) =
      Finset.univ.filter fun j' : Fin n ↦ n - 4 ≤ (j' : ℕ)) :
    (∀ i : Fin 4, ∀ j : Fin n, 4 ≤ (j : ℕ) → (i, j) ∈ B) ∧
      (∀ i : Fin 4, ∀ j : Fin n, (j : ℕ) < n - 4 → (i, j) ∈ A) := by
  let _ := hn4; constructor
  · intro i j hj
    have hnot : j ∉ Finset.univ.filter
        (fun j : Fin n ↦ 0 ≤ s₁ * (j : ℤ) + a ∧ s₁ * (j : ℤ) + a < 4) := by
      rw [hJA, Finset.mem_filter]; omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
    refine mem_B_of_out hdisj huniv he ?_; simp only [he_eq]
    rcases lt_or_ge (s₁ * (j : ℤ) + a) 0 with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr (Or.inl (hnot hge))
  · intro i j hj
    have hnot : j ∉ Finset.univ.filter
        (fun j' : Fin n ↦ ∃ i : Fin 4, s₂ * (i : ℤ) + b = (j' : ℤ)) := by
      rw [hJB, Finset.mem_filter]; omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hnot
    refine mem_A_of_pre_out hdisj huniv he (p := (s₂ * ((j : ℤ) - b), s₁ * ((i : ℤ) - a)))
      (by rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> ext <;> simp [he_eq]) ?_
    rcases lt_or_ge (s₂ * ((j : ℤ) - b)) 0 with hlt | hge
    · exact Or.inl hlt
    · refine Or.inr (Or.inl (by_contra fun hlt4 ↦ ?_))
      exact hnot ⟨(s₂ * ((j : ℤ) - b)).toNat, by omega⟩
        (by rcases hs₂ with rfl | rfl <;> dsimp <;> omega)

private lemma swap_n5_canon_s1 {A B : Finset (Fin 4 × Fin 5)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (a b s₂ : ℤ) (hs₂ : s₂ = 1 ∨ s₂ = -1) (he_eq : ∀ p : ℤ × ℤ, e p = (p.2 + a, s₂ * p.1 + b))
    (hJA : (Finset.univ.filter fun j : Fin 5 ↦ 0 ≤ (j : ℤ) + a ∧ (j : ℤ) + a < 4) =
      Finset.univ.filter fun j : Fin 5 ↦ (j : ℕ) < 4)
    (hJB : (Finset.univ.filter fun j' : Fin 5 ↦ ∃ i : Fin 4, s₂ * (i : ℤ) + b = (j' : ℤ)) =
      Finset.univ.filter fun j' : Fin 5 ↦ 1 ≤ (j' : ℕ)) :
    ∀ i : Fin 4, ∀ j : Fin 5, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  obtain ⟨hR, hL⟩ := swap_ge5_left_right_cols (n := 5) (by decide) hdisj huniv he a b 1 s₂
    (Or.inl rfl) hs₂ (by simpa using he_eq) (by simpa using hJA) (by simpa using hJB)
  have hcol4 : ∀ i : Fin 4, (i, 4) ∈ B := fun i ↦ hR i 4 (by decide)
  have hcol0 : ∀ i : Fin 4, (i, 0) ∈ A := fun i ↦ hL i 0 (by decide)
  have ha0 : a = 0 := by
    have h0 := (Finset.ext_iff.mp hJA 0).mpr (by decide)
    have h3 := (Finset.ext_iff.mp hJA 3).mpr (by decide)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h3
    change 0 ≤ (0 : ℤ) + a ∧ _ at h0; change _ ∧ (3 : ℤ) + a < 4 at h3; omega
  have hb_eq : (s₂ = 1 ∧ b = 1) ∨ (s₂ = -1 ∧ b = 4) := by
    have h1 := (Finset.ext_iff.mp hJB 1).mpr (by decide)
    have h4 := (Finset.ext_iff.mp hJB 4).mpr (by decide)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h4
    change ∃ i : Fin 4, s₂ * (i : ℤ) + b = 1 at h1
    change ∃ i : Fin 4, s₂ * (i : ℤ) + b = 4 at h4
    obtain ⟨i1, hi1⟩ := h1; obtain ⟨i4, hi4⟩ := h4
    have := i1.isLt; have := i4.isLt
    rcases hs₂ with rfl | rfl <;> [left; right] <;> exact ⟨rfl, by omega⟩
  have hnotA : ∀ u ∈ B, u ∉ A := fun u hu ha ↦ Finset.disjoint_left.mp hdisj ha hu
  have hnotB : ∀ u ∈ A, u ∉ B := fun u ha hu ↦ Finset.disjoint_left.mp hdisj ha hu
  subst ha0; rcases hb_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h01 : (0, 1) ∈ B := (mem_A_iff_mem_B_of_eq he (by simp [he_eq])).mp (hcol0 0)
    have h02 : (0, 2) ∈ B := (mem_A_iff_mem_B_of_eq he (by simp [he_eq])).mp (hcol0 1)
    have h03 : (0, 3) ∈ B := (mem_A_iff_mem_B_of_eq he (by simp [he_eq])).mp (hcol0 2)
    have h31 : (3, 1) ∈ A := (mem_A_iff_mem_B_of_eq he (by simp [he_eq])).mpr (hcol4 1)
    have h32 : (3, 2) ∈ A := (mem_A_iff_mem_B_of_eq he (by simp [he_eq])).mpr (hcol4 2)
    have h33 : (3, 3) ∈ A := (mem_A_iff_mem_B_of_eq he (by simp [he_eq])).mpr (hcol4 3)
    have h11 : (1, 1) ∈ A := (not_mem_B_iff_mem_A hdisj huniv (1, 1)).mp fun h ↦
      hnotA _ h01 ((mem_A_iff_mem_B_of_eq he (u := (0, 1)) (v := (1, 1)) (by simp [he_eq])).mpr h)
    have h12 : (1, 2) ∈ B := (mem_A_iff_mem_B_of_eq he (by simp [he_eq])).mp h11
    have h22 : (2, 2) ∈ A := (not_mem_B_iff_mem_A hdisj huniv (2, 2)).mp fun h ↦
      hnotA _ h12 ((mem_A_iff_mem_B_of_eq he (u := (1, 2)) (v := (2, 2)) (by simp [he_eq])).mpr h)
    have h23 : (2, 3) ∈ B := (mem_A_iff_mem_B_of_eq he (by simp [he_eq])).mp h22
    have h21 : (2, 1) ∈ A := (not_mem_B_iff_mem_A hdisj huniv (2, 1)).mp fun h ↦
      hnotA _ h02 ((mem_A_iff_mem_B_of_eq he (u := (0, 2)) (v := (2, 1)) (by simp [he_eq])).mpr h)
    have h13 : (1, 3) ∈ B := (mem_A_iff_mem_B_of_eq he (by simp [he_eq])).mp h21
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [hcol0, hcol4, h01, h02, h03, h31, h32, h33, h11, h12, h22, h23, h21, h13, hnotA, hnotB]
  · exact False.elim <| Finset.disjoint_left.mp hdisj
      ((mem_A_iff_mem_B_of_eq he (u := (0, 1)) (v := (1, 4)) (by simp [he_eq])).mpr (hcol4 1))
      ((mem_A_iff_mem_B_of_eq he (u := (3, 0)) (v := (0, 1)) (by simp [he_eq])).mp (hcol0 3))

private lemma swap_n6_canon_s1 {A B : Finset (Fin 4 × Fin 6)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (a b s₂ : ℤ) (hs₂ : s₂ = 1 ∨ s₂ = -1) (he_eq : ∀ p : ℤ × ℤ, e p = (p.2 + a, s₂ * p.1 + b))
    (hJA : (Finset.univ.filter fun j : Fin 6 ↦ 0 ≤ (j : ℤ) + a ∧ (j : ℤ) + a < 4) =
      Finset.univ.filter fun j : Fin 6 ↦ (j : ℕ) < 4)
    (hJB : (Finset.univ.filter fun j' : Fin 6 ↦ ∃ i : Fin 4, s₂ * (i : ℤ) + b = (j' : ℤ)) =
      Finset.univ.filter fun j' : Fin 6 ↦ 2 ≤ (j' : ℕ)) :
    ∀ i : Fin 4, ∀ j : Fin 6, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  have hcardB : #B = 12 := (card_eq_two_mul hdisj huniv he).2
  obtain ⟨hcol45, hcol01⟩ := swap_ge5_left_right_cols (n := 6) (by decide) hdisj huniv he a b 1 s₂
    (Or.inl rfl) hs₂ (by simpa using he_eq) (by simpa using hJA) (by simpa using hJB)
  have ha0 : a = 0 := by
    have h0 := (Finset.ext_iff.mp hJA 0).mpr (by decide)
    have h3 := (Finset.ext_iff.mp hJA 3).mpr (by decide)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h3
    change 0 ≤ (0 : ℤ) + a ∧ _ at h0; change _ ∧ (3 : ℤ) + a < 4 at h3; omega
  have hb_eq : (s₂ = 1 ∧ b = 2) ∨ (s₂ = -1 ∧ b = 5) := by
    have h2 := (Finset.ext_iff.mp hJB 2).mpr (by decide)
    have h5 := (Finset.ext_iff.mp hJB 5).mpr (by decide)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2 h5
    change ∃ i : Fin 4, s₂ * (i : ℤ) + b = 2 at h2
    change ∃ i : Fin 4, s₂ * (i : ℤ) + b = 5 at h5
    obtain ⟨i2, hi2⟩ := h2; obtain ⟨i5, hi5⟩ := h5
    have := i2.isLt; have := i5.isLt
    rcases hs₂ with rfl | rfl <;> [left; right] <;> exact ⟨rfl, by omega⟩
  subst ha0
  let P : Fin 4 × Fin 6 → Prop := fun u ↦ 4 ≤ (u.2 : ℕ) ∨ ((u.1 : ℕ) < 2 ∧ 2 ≤ (u.2 : ℕ))
  have hB_eq : B = Finset.univ.filter P := (Finset.eq_of_subset_of_card_le (fun ⟨i, j⟩ hij ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hij
    rcases hij with hj4 | ⟨hi2, hj2⟩
    · exact hcol45 i j hj4
    · have hj_lt := j.isLt; rcases hb_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h_eq : e (((⟨(j : ℕ) - 2, by omega⟩ : Fin 4) : ℤ),
            ((⟨(i : ℕ), by omega⟩ : Fin 6) : ℤ)) = ((i : ℤ), (j : ℤ)) := by
          rw [he_eq]; exact Prod.ext (by dsimp only; exact add_zero _) (by dsimp only; omega)
        exact (mem_A_iff_mem_B_of_eq he h_eq).mp
          (hcol01 ⟨(j : ℕ) - 2, by omega⟩ ⟨(i : ℕ), by omega⟩ (by dsimp; omega))
      · have h_eq : e (((⟨5 - (j : ℕ), by omega⟩ : Fin 4) : ℤ),
            ((⟨(i : ℕ), by omega⟩ : Fin 6) : ℤ)) = ((i : ℤ), (j : ℤ)) := by
          rw [he_eq]; exact Prod.ext (by dsimp only; exact add_zero _) (by dsimp only; omega)
        exact (mem_A_iff_mem_B_of_eq he h_eq).mp
          (hcol01 ⟨5 - (j : ℕ), by omega⟩ ⟨(i : ℕ), by omega⟩ (by dsimp; omega)))
    (by rw [hcardB]; decide)).symm
  rcases hb_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · intro i j; rw [← not_mem_B_iff_mem_A hdisj huniv (i, j), hB_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; revert i j; decide
  · exfalso
    have h22A : (2, 2) ∈ A := (not_mem_B_iff_mem_A hdisj huniv (2, 2)).mp
      (by rw [hB_eq, Finset.mem_filter]; decide)
    have h23B : (2, 3) ∈ B := (mem_A_iff_mem_B_of_eq he (by simp [he_eq])).mp h22A
    rw [hB_eq, Finset.mem_filter] at h23B; revert h23B; decide

private lemma swap_n7_contra {A B : Finset (Fin 4 × Fin 7)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (a b s₁ s₂ : ℤ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.2 + a, s₂ * p.1 + b))
    (hJA : (Finset.univ.filter fun j : Fin 7 ↦ 0 ≤ s₁ * (j : ℤ) + a ∧ s₁ * (j : ℤ) + a < 4) =
      Finset.univ.filter fun j : Fin 7 ↦ (j : ℕ) < 4)
    (hJB : (Finset.univ.filter fun j' : Fin 7 ↦ ∃ i : Fin 4, s₂ * (i : ℤ) + b = (j' : ℤ)) =
      Finset.univ.filter fun j' : Fin 7 ↦ 3 ≤ (j' : ℕ)) : False := by
  have hcardB : #B = 14 := (card_eq_two_mul hdisj huniv he).2
  obtain ⟨hcol46, hcol02⟩ := swap_ge5_left_right_cols (n := 7) (by decide) hdisj huniv he a b s₁ s₂
    hs₁ hs₂ he_eq hJA (by simpa using hJB)
  have h3_mem := (Finset.ext_iff.mp hJB 3).mpr (by decide)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3_mem
  change ∃ i : Fin 4, s₂ * (i : ℤ) + b = 3 at h3_mem; obtain ⟨i₀, hi₀⟩ := h3_mem
  have himg : ∀ j : Fin 3, 0 ≤ s₁ * (j : ℤ) + a ∧ s₁ * (j : ℤ) + a < 4 := fun j ↦ by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      (Finset.ext_iff.mp hJA ⟨j.1, by omega⟩).mpr (by simp; omega)
  let f : Fin 3 → Fin 4 := fun j ↦ ⟨(s₁ * (j : ℤ) + a).toNat, by have := himg j; omega⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ hj ↦ Fin.ext (by
    have := himg j₁; have := himg j₂; have := congrArg Fin.val hj; dsimp [f] at *
    rcases hs₁ with rfl | rfl <;> omega)
  let S3 : Finset (Fin 4 × Fin 7) := Finset.univ.image fun j : Fin 3 ↦ (f j, 3)
  let S46 : Finset (Fin 4 × Fin 7) := Finset.univ.filter fun u : Fin 4 × Fin 7 ↦ 4 ≤ (u.2 : ℕ)
  have hS3_card : #S3 = 3 := by
    rw [Finset.card_image_of_injective _ fun _ _ hj ↦ hf_inj (congrArg Prod.fst hj)]; simp
  have hS_disj : Disjoint S3 S46 := Finset.disjoint_left.mpr fun u hu3 hu46 ↦ by
    rw [Finset.mem_image] at hu3; obtain ⟨j, _, rfl⟩ := hu3
    rw [Finset.mem_filter] at hu46; have := hu46.2; dsimp at this; omega
  have hle := Finset.card_le_card (Finset.union_subset (fun u hu ↦ by
    rw [Finset.mem_image] at hu; obtain ⟨j, _, rfl⟩ := hu; have hm := himg j
    exact (mem_A_iff_mem_B_of_eq he (u := (i₀, ⟨j.1, by omega⟩)) (v := (f j, 3))
      (by rw [he_eq]; ext
          · simp only [f, Int.toNat_of_nonneg hm.1]
          · rw [hi₀]; rfl)).mp
        (hcol02 i₀ _ j.isLt))
      (fun u hu ↦ hcol46 u.1 u.2 (Finset.mem_filter.mp hu).2) : S3 ∪ S46 ⊆ B)
  rw [Finset.card_union_of_disjoint hS_disj, hS3_card, show #S46 = 12 from by decide, hcardB] at hle
  omega

private lemma card_affine_eq_image {m k : ℕ} (c s : ℤ) (hs : s = 1 ∨ s = -1) :
    #(Finset.univ.filter fun x : Fin m ↦ 0 ≤ s * (x : ℤ) + c ∧ s * (x : ℤ) + c < k) =
      #(Finset.univ.filter fun y : Fin k ↦ ∃ x : Fin m, s * (x : ℤ) + c = (y : ℤ)) :=
  Finset.card_bij
    (fun x hx ↦ ⟨(s * (x : ℤ) + c).toNat, by have := (Finset.mem_filter.mp hx).2; omega⟩)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, by
      have := (Finset.mem_filter.mp hx).2; dsimp; omega⟩)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ Fin.ext (by
      have := (Finset.mem_filter.mp hx₁).2; have := (Finset.mem_filter.mp hx₂).2
      have := congrArg Fin.val heq; dsimp at *; rcases hs with rfl | rfl <;> omega))
    fun y hy ↦ by
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hy).2; have := y.isLt
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩,
        Fin.ext (by dsimp; omega)⟩

private lemma convex_affine_filter {m k : ℕ} (c s : ℤ) :
    ∀ x y z : Fin m, x ≤ y → y ≤ z →
      x ∈ (Finset.univ.filter fun t : Fin m ↦ 0 ≤ s * (t : ℤ) + c ∧ s * (t : ℤ) + c < k) →
      z ∈ (Finset.univ.filter fun t : Fin m ↦ 0 ≤ s * (t : ℤ) + c ∧ s * (t : ℤ) + c < k) →
      y ∈ (Finset.univ.filter fun t : Fin m ↦ 0 ≤ s * (t : ℤ) + c ∧ s * (t : ℤ) + c < k) := by
  intro x y z hxy hyz hx hz; rw [Finset.mem_filter] at hx hz ⊢
  have := Fin.mk_le_mk.mp hxy; have := Fin.mk_le_mk.mp hyz
  rcases le_or_gt 0 s with hs | hs <;> refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> nlinarith

private lemma convex_affine_image_filter {m k : ℕ} (c s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∀ x y z : Fin k, x ≤ y → y ≤ z →
      x ∈ (Finset.univ.filter fun y' : Fin k ↦ ∃ t : Fin m, s * (t : ℤ) + c = (y' : ℤ)) →
      z ∈ (Finset.univ.filter fun y' : Fin k ↦ ∃ t : Fin m, s * (t : ℤ) + c = (y' : ℤ)) →
      y ∈ (Finset.univ.filter fun y' : Fin k ↦ ∃ t : Fin m, s * (t : ℤ) + c = (y' : ℤ)) := by
  intro x y z hxy hyz hx hz; rw [Finset.mem_filter] at hx hz ⊢
  obtain ⟨t₁, ht₁⟩ := hx.2; obtain ⟨t₂, ht₂⟩ := hz.2
  have := t₁.isLt; have := t₂.isLt; have := Fin.mk_le_mk.mp hxy; have := Fin.mk_le_mk.mp hyz
  have hnonneg : 0 ≤ s * ((y : ℤ) - c) := by rcases hs with rfl | rfl <;> omega
  let ty : ℕ := (s * ((y : ℤ) - c)).toNat
  have hty : (ty : ℤ) = s * ((y : ℤ) - c) := Int.toNat_of_nonneg hnonneg
  refine ⟨Finset.mem_univ _, ⟨ty, by rcases hs with rfl | rfl <;> omega⟩, ?_⟩
  dsimp; rcases hs with rfl | rfl <;> omega

private lemma swap_symm_filter_bounds {m k : ℕ} (c s : ℤ) (hs : s = 1 ∨ s = -1)
    (X : Finset (Fin m)) :
    X = (Finset.univ.filter fun y' : Fin m ↦ ∃ t : Fin k, s * (t : ℤ) + c = (y' : ℤ)) ↔
      (Finset.univ.filter fun i : Fin m ↦ 0 ≤ s * (i : ℤ) + (-s * c) ∧ s * (i : ℤ) + (-s * c) < k)
        = X := by
  rw [eq_comm (a := X)]; refine iff_of_eq (congrArg (· = X) ?_)
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
  · rintro ⟨t, ht⟩; have := t.isLt; rcases hs with rfl | rfl <;> omega
  · intro hi; have hnonneg : 0 ≤ s * ((i : ℤ) - c) := by rcases hs with rfl | rfl <;> omega
    let t : ℕ := (s * ((i : ℤ) - c)).toNat
    have ht : (t : ℤ) = s * ((i : ℤ) - c) := Int.toNat_of_nonneg hnonneg
    exact ⟨⟨t, by rcases hs with rfl | rfl <;> omega⟩, by dsimp; rcases hs with rfl | rfl <;> omega⟩

private lemma swap_symm_filter_image {m k : ℕ} (c s : ℤ) (hs : s = 1 ∨ s = -1)
    (X : Finset (Fin m)) :
    X = (Finset.univ.filter fun t : Fin m ↦ 0 ≤ s * (t : ℤ) + c ∧ s * (t : ℤ) + c < k) ↔
      (Finset.univ.filter fun y' : Fin m ↦ ∃ t : Fin k, s * (t : ℤ) + (-s * c) = (y' : ℤ)) = X := by
  rw [eq_comm (a := X)]; refine iff_of_eq (congrArg (· = X) ?_)
  ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
  · intro hj'; let t : ℕ := (s * (j' : ℤ) + c).toNat
    have ht : (t : ℤ) = s * (j' : ℤ) + c := Int.toNat_of_nonneg hj'.1
    exact ⟨⟨t, by omega⟩, by dsimp; rcases hs with rfl | rfl <;> omega⟩
  · rintro ⟨t, ht⟩; have := t.isLt; rcases hs with rfl | rfl <;> omega

private lemma swap_n3_canon {A B : Finset (Fin 4 × Fin 3)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 4 3).induce (A : Set (Fin 4 × Fin 3))).Connected)
    (hconnB : ((rectGridGraph 4 3).induce (B : Set (Fin 4 × Fin 3))).Connected)
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (a b s₁ s₂ : ℤ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.2 + a, s₂ * p.1 + b))
    (h1 : (Finset.univ.filter fun i : Fin 4 ↦ 0 ≤ s₂ * (i : ℤ) + b ∧ s₂ * (i : ℤ) + b < 3) =
      Finset.univ.filter fun i : Fin 4 ↦ (i : ℕ) < 3)
    (h2 : (Finset.univ.filter fun i' : Fin 4 ↦ ∃ j : Fin 3, s₁ * (j : ℤ) + a = (i' : ℤ)) =
      Finset.univ.filter fun i' : Fin 4 ↦ 1 ≤ (i' : ℕ)) :
    ∀ i : Fin 4, ∀ j : Fin 3, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  rcases hs₁ with rfl | rfl
  · simp only [one_mul] at he_eq h2
    exact swap_n3_canon_s1 hdisj huniv he a b s₂ hs₂ he_eq h1 h2
  · refine swap_conj_flipH hdisj huniv hconnA hconnB he a b (-1) s₂ he_eq
      fun hD' hU' _ _ e' he'' heq'' ↦ swap_n3_canon_s1 hD' hU' he'' _ _ (-s₂)
        (hs₂.elim (fun h ↦ Or.inr (by omega)) (fun h ↦ Or.inl (by omega)))
        (fun p ↦ by simpa using heq'' p)
        (by rw [← h1]; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hs₂ with rfl | rfl <;> omega)
        (by rw [← h2]; ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.rev, by have := fin_val_rev_int j; omega⟩,
              fun ⟨j, hj⟩ ↦ ⟨j.rev, by have := fin_val_rev_int j; omega⟩⟩)

private lemma swap_n5_canon {A B : Finset (Fin 4 × Fin 5)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 4 5).induce (A : Set (Fin 4 × Fin 5))).Connected)
    (hconnB : ((rectGridGraph 4 5).induce (B : Set (Fin 4 × Fin 5))).Connected)
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (a b s₁ s₂ : ℤ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.2 + a, s₂ * p.1 + b))
    (h1 : (Finset.univ.filter fun j : Fin 5 ↦ 0 ≤ s₁ * (j : ℤ) + a ∧ s₁ * (j : ℤ) + a < 4) =
      Finset.univ.filter fun j : Fin 5 ↦ (j : ℕ) < 4)
    (h2 : (Finset.univ.filter fun j' : Fin 5 ↦ ∃ i : Fin 4, s₂ * (i : ℤ) + b = (j' : ℤ)) =
      Finset.univ.filter fun j' : Fin 5 ↦ 1 ≤ (j' : ℕ)) :
    ∀ i : Fin 4, ∀ j : Fin 5, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  rcases hs₁ with rfl | rfl
  · simp only [one_mul] at he_eq h1
    exact swap_n5_canon_s1 hdisj huniv he a b s₂ hs₂ he_eq h1 h2
  · refine swap_conj_flipV hdisj huniv hconnA hconnB he a b (-1) s₂ he_eq
      fun hD' hU' _ _ e' he'' heq'' ↦ swap_n5_canon_s1 hD' hU' he'' _ _ (-s₂)
        (hs₂.elim (fun h ↦ Or.inr (by omega)) (fun h ↦ Or.inl (by omega)))
        (fun p ↦ by simpa using heq'' p)
        (by rw [← h1]; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (by rw [← h2]; ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi⟩ ↦
                ⟨i.rev, by have := fin_val_rev_int i; rcases hs₂ with rfl | rfl <;> omega⟩,
              fun ⟨i, hi⟩ ↦
                ⟨i.rev, by have := fin_val_rev_int i; rcases hs₂ with rfl | rfl <;> omega⟩⟩)

private lemma swap_n6_canon {A B : Finset (Fin 4 × Fin 6)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 4 6).induce (A : Set (Fin 4 × Fin 6))).Connected)
    (hconnB : ((rectGridGraph 4 6).induce (B : Set (Fin 4 × Fin 6))).Connected)
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (a b s₁ s₂ : ℤ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.2 + a, s₂ * p.1 + b))
    (h1 : (Finset.univ.filter fun j : Fin 6 ↦ 0 ≤ s₁ * (j : ℤ) + a ∧ s₁ * (j : ℤ) + a < 4) =
      Finset.univ.filter fun j : Fin 6 ↦ (j : ℕ) < 4)
    (h2 : (Finset.univ.filter fun j' : Fin 6 ↦ ∃ i : Fin 4, s₂ * (i : ℤ) + b = (j' : ℤ)) =
      Finset.univ.filter fun j' : Fin 6 ↦ 2 ≤ (j' : ℕ)) :
    ∀ i : Fin 4, ∀ j : Fin 6, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  rcases hs₁ with rfl | rfl
  · simp only [one_mul] at he_eq h1
    exact swap_n6_canon_s1 hdisj huniv he a b s₂ hs₂ he_eq h1 h2
  · refine swap_conj_flipV hdisj huniv hconnA hconnB he a b (-1) s₂ he_eq
      fun hD' hU' _ _ e' he'' heq'' ↦ swap_n6_canon_s1 hD' hU' he'' _ _ (-s₂)
        (hs₂.elim (fun h ↦ Or.inr (by omega)) (fun h ↦ Or.inl (by omega)))
        (fun p ↦ by simpa using heq'' p)
        (by rw [← h1]; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (by rw [← h2]; ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi⟩ ↦
                ⟨i.rev, by have := fin_val_rev_int i; rcases hs₂ with rfl | rfl <;> omega⟩,
              fun ⟨i, hi⟩ ↦
                ⟨i.rev, by have := fin_val_rev_int i; rcases hs₂ with rfl | rfl <;> omega⟩⟩)

private lemma swap_n4_rot90_contra {A B : Finset (Fin 4 × Fin 4)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 4 4).induce (A : Set (Fin 4 × Fin 4))).Connected)
    (hconnB : ((rectGridGraph 4 4).induce (B : Set (Fin 4 × Fin 4))).Connected)
    {e : gridGraphZ2 ≃g gridGraphZ2} (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (c₁ c₃ : Fin 4 × Fin 4) (hpair : (c₁ = (0, 3) ∧ c₃ = (3, 0)) ∨ (c₁ = (3, 0) ∧ c₃ = (0, 3)))
    (h0 : e ((0 : ℤ), (0 : ℤ)) = ((c₁.1 : ℤ), (c₁.2 : ℤ)))
    (h1 : e ((c₁.1 : ℤ), (c₁.2 : ℤ)) = ((3 : ℤ), (3 : ℤ)))
    (h2 : e ((3 : ℤ), (3 : ℤ)) = ((c₃.1 : ℤ), (c₃.2 : ℤ)))
    (h3 : e ((c₃.1 : ℤ), (c₃.2 : ℤ)) = ((0 : ℤ), (0 : ℤ))) : False := by
  have hnotA : ∀ u ∈ B, u ∉ A := fun u hu ha ↦ Finset.disjoint_left.mp hdisj ha hu
  have hnotB : ∀ u ∈ A, u ∉ B := fun u ha hu ↦ Finset.disjoint_left.mp hdisj ha hu
  rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ ((0 : Fin 4), (0 : Fin 4))) with h00 | h00
  · have hc₁ : c₁ ∈ B := (mem_A_iff_mem_B_of_eq he (u := (0, 0)) (v := c₁) h0).mp h00
    have h33 : (3, 3) ∈ A := (not_mem_B_iff_mem_A hdisj huniv (3, 3)).mp fun h ↦
      hnotA _ hc₁ ((mem_A_iff_mem_B_of_eq he (u := c₁) (v := (3, 3)) h1).mpr h)
    have hc₃ : c₃ ∈ B := (mem_A_iff_mem_B_of_eq he (u := (3, 3)) (v := c₃) h2).mp h33
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_corners_disjoint_4x4 hdisj hconnA hconnB h00 h33 hc₃ hc₁
    · exact not_corners_disjoint_4x4 hdisj hconnA hconnB h00 h33 hc₁ hc₃
  · have hc₃ : c₃ ∈ A := (mem_A_iff_mem_B_of_eq he (u := c₃) (v := (0, 0)) h3).mpr h00
    have h33 : (3, 3) ∈ B := (not_mem_A_iff_mem_B hdisj huniv (3, 3)).mp fun h ↦
      hnotB _ hc₃ ((mem_A_iff_mem_B_of_eq he (u := (3, 3)) (v := c₃) h2).mp h)
    have hc₁ : c₁ ∈ A := (mem_A_iff_mem_B_of_eq he (u := c₁) (v := (3, 3)) h1).mpr h33
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_corners_disjoint_4x4 hdisj.symm hconnB hconnA h00 h33 hc₃ hc₁
    · exact not_corners_disjoint_4x4 hdisj.symm hconnB hconnA h00 h33 hc₁ hc₃

private lemma swap_case {n : ℕ} (hn : 0 < n) {A B : Finset (Fin 4 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 4 n).induce (A : Set (Fin 4 × Fin n))).Connected)
    (hconnB : ((rectGridGraph 4 n).induce (B : Set (Fin 4 × Fin n))).Connected)
    {e : gridGraphZ2 ≃g gridGraphZ2} (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (a b s₁ s₂ : ℤ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.2 + a, s₂ * p.1 + b)) :
    ∀ i : Fin 4, ∀ j : Fin n, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  obtain ⟨hcardA, hcardB⟩ := card_eq_two_mul hdisj huniv he
  let I_A : Finset (Fin 4) := Finset.univ.filter fun i ↦ 0 ≤ s₂ * (i : ℤ) + b ∧ s₂ * (i : ℤ) + b < n
  let J_A : Finset (Fin n) := Finset.univ.filter fun j ↦ 0 ≤ s₁ * (j : ℤ) + a ∧ s₁ * (j : ℤ) + a < 4
  let I_B : Finset (Fin 4) := Finset.univ.filter fun i' ↦ ∃ j : Fin n, s₁ * (j : ℤ) + a = i'
  let J_B : Finset (Fin n) := Finset.univ.filter fun j' ↦ ∃ i : Fin 4, s₂ * (i : ℤ) + b = j'
  have hA_sub : A ⊆ I_A ×ˢ J_A := fun ⟨i, j⟩ hij ↦ by
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have := i.isLt; have := j.isLt
    refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩ <;>
    · by_contra hnot; exact Finset.disjoint_left.mp hdisj hij (mem_B_of_out hdisj huniv he (by
        simp only [he_eq]; dsimp only at *
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> omega))
  have hB_sub : B ⊆ I_B ×ˢ J_B := fun ⟨i', j'⟩ hij ↦ by
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have := i'.isLt; have := j'.isLt
    refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩ <;>
    · by_contra hnot
      have hp_eq : e (s₂ * ((j' : ℤ) - b), s₁ * ((i' : ℤ) - a)) = ((i' : ℤ), (j' : ℤ)) := by
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> ext <;> simp [he_eq]
      have hout : s₂ * ((j' : ℤ) - b) < 0 ∨ 4 ≤ s₂ * ((j' : ℤ) - b) ∨
          s₁ * ((i' : ℤ) - a) < 0 ∨ (n : ℤ) ≤ s₁ * ((i' : ℤ) - a) := by
        by_contra hok; push Not at hok; apply hnot
        first
        | exact ⟨⟨(s₁ * ((i' : ℤ) - a)).toNat, by have := Int.toNat_of_nonneg hok.2.2.1; omega⟩,
            by have := Int.toNat_of_nonneg hok.2.2.1; dsimp; rcases hs₁ with rfl | rfl <;> omega⟩
        | exact ⟨⟨(s₂ * ((j' : ℤ) - b)).toNat, by have := Int.toNat_of_nonneg hok.1; omega⟩,
            by have := Int.toNat_of_nonneg hok.1; dsimp; rcases hs₂ with rfl | rfl <;> omega⟩
      exact Finset.disjoint_left.mp hdisj (mem_A_of_pre_out hdisj huniv he hp_eq hout) hij
  have hAB_cov : I_A ×ˢ J_A ∪ I_B ×ˢ J_B = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u ↦
    (Finset.mem_union.mp (huniv ▸ Finset.mem_univ u)).elim
      (fun h ↦ Finset.mem_union_left _ (hA_sub h)) (fun h ↦ Finset.mem_union_right _ (hB_sub h))
  have hIA_JB : #I_A = #J_B := card_affine_eq_image b s₂ hs₂
  have hJA_IB : #J_A = #I_B := card_affine_eq_image a s₁ hs₁
  have hIA_le : #I_A ≤ 4 := (Finset.card_filter_le _ _).trans (by simp)
  have hIB_le : #I_B ≤ 4 := (Finset.card_filter_le _ _).trans (by simp)
  have hJA_le : #J_A ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  have hJB_le : #J_B ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  have h2n_le : 2 * n ≤ #I_A * #I_B := calc
    2 * n = #A := hcardA.symm
    _ ≤ #(I_A ×ˢ J_A) := Finset.card_le_card hA_sub
    _ = #I_A * #I_B := by rw [Finset.card_product, hJA_IB]
  have hmax : #I_A * #I_B ≤ 16 := Nat.mul_le_mul hIA_le hIB_le
  have h_le8 : n ≤ 8 := by omega
  have hnot_ex : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset α), S ≠ Finset.univ →
      ∃ x : α, x ∉ S := fun S hS ↦
    by_contra fun h ↦ hS (Finset.eq_univ_iff_forall.mpr fun x ↦ by_contra fun hx ↦ h ⟨x, hx⟩)
  have h_cov_pair :
      (I_A = Finset.univ ∨ J_B = Finset.univ) ∧ (I_B = Finset.univ ∨ J_A = Finset.univ) := by
    constructor <;> by_contra hnot <;> simp only [not_or] at hnot
    · obtain ⟨i₀, hi₀⟩ := hnot_ex I_A hnot.1; obtain ⟨j₀, hj₀⟩ := hnot_ex J_B hnot.2
      exact (Finset.mem_union.mp (hAB_cov ▸ Finset.mem_univ (i₀, j₀))).elim
        (fun h ↦ hi₀ (Finset.mem_product.mp h).1) (fun h ↦ hj₀ (Finset.mem_product.mp h).2)
    · obtain ⟨i₀, hi₀⟩ := hnot_ex I_B hnot.1; obtain ⟨j₀, hj₀⟩ := hnot_ex J_A hnot.2
      exact (Finset.mem_union.mp (hAB_cov ▸ Finset.mem_univ (i₀, j₀))).elim
        (fun h ↦ hj₀ (Finset.mem_product.mp h).2) (fun h ↦ hi₀ (Finset.mem_product.mp h).1)
  have he_symm : ∀ p : ℤ × ℤ, e.symm p = (s₂ * p.2 + (-s₂ * b), s₁ * p.1 + (-s₁ * a)) := fun p ↦ by
    apply e.injective; rw [e.apply_symm_apply]
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> ext <;> simp [he_eq]
  have hge5_J : 5 ≤ n → #J_A = 4 ∧ #J_B = 4 ∧ J_A ∪ J_B = Finset.univ := fun hn5 ↦ by
    have hIA_u : I_A = Finset.univ := h_cov_pair.1.resolve_right fun h ↦ by
      have : n = #I_A := by rw [hIA_JB, h, Finset.card_univ, Fintype.card_fin]
      omega
    have hIB_u : I_B = Finset.univ := h_cov_pair.2.resolve_right fun h ↦ by
      have : n = #I_B := by rw [← hJA_IB, h, Finset.card_univ, Fintype.card_fin]
      omega
    exact ⟨by rw [hJA_IB, hIB_u, Finset.card_univ, Fintype.card_fin],
      by rw [← hIA_JB, hIA_u, Finset.card_univ, Fintype.card_fin],
      Finset.eq_univ_iff_forall.mpr fun j ↦
        (Finset.mem_union.mp (hAB_cov ▸ Finset.mem_univ (0, j))).elim
        (fun h ↦ Finset.mem_union_left _ (Finset.mem_product.mp h).2)
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_product.mp h).2)⟩
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine complementSymm_of_row_barrier (by decide) hdisj huniv hconnA hconnB fun j ↦ ?_
    have hj0 : j = 0 := Fin.ext (by omega); subst hj0
    have hsep : ∀ {X Y : Finset (Fin 4 × Fin 1)}, Disjoint X Y → X ∪ Y = Finset.univ →
        ((rectGridGraph 4 1).induce (Y : Set _)).Connected → #X = 2 →
        (1, 0) ∈ X → (2, 0) ∈ X → False := fun {X Y} hD hU hCY hX h1 h2 ↦ by
      have hX_eq : ({(1, 0), (2, 0)} : Finset (Fin 4 × Fin 1)) = X := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩) (by rw [hX]; decide)
      exact not_connected_row_missing hCY 1
        ((not_mem_A_iff_mem_B hD hU (0, 0)).mp (by rw [← hX_eq]; decide))
        ((not_mem_A_iff_mem_B hD hU (3, 0)).mp (by rw [← hX_eq]; decide))
        (by decide) (by decide) fun u hu hY ↦ Finset.disjoint_left.mp hD h1
          ((Prod.ext (Fin.ext hu) (Fin.ext (by omega)) : u = (1, 0)) ▸ hY)
    exact ⟨fun h1 ↦ by_contra fun h2n ↦
        hsep hdisj huniv hconnB hcardA h1 ((not_mem_B_iff_mem_A hdisj huniv (2, 0)).mp h2n),
      fun h2 ↦ by_contra fun h1n ↦
        hsep hdisj.symm (Finset.union_comm A B ▸ huniv) hconnA hcardB
          ((not_mem_B_iff_mem_A hdisj.symm (Finset.union_comm A B ▸ huniv) (1, 0)).mp h1n) h2⟩
  · have hIA2 : #I_A = 2 := by have := hIA_JB ▸ hJB_le; have := hJA_IB ▸ hJA_le; nlinarith
    have hIB2 : #I_B = 2 := by have := hIA_JB ▸ hJB_le; have := hJA_IB ▸ hJA_le; nlinarith
    have hJA_eq : J_A = Finset.univ := Finset.eq_univ_of_card J_A (by rw [hJA_IB, hIB2]; simp)
    have hJB_eq : J_B = Finset.univ := Finset.eq_univ_of_card J_B (by rw [← hIA_JB, hIA2]; simp)
    have hA_eq : A = I_A ×ˢ Finset.univ := hJA_eq ▸ Finset.eq_of_subset_of_card_le hA_sub
      (by rw [Finset.card_product, hJA_eq, Finset.card_univ, Fintype.card_fin, hIA2, hcardA])
    have hB_eq : B = I_B ×ˢ Finset.univ := hJB_eq ▸ Finset.eq_of_subset_of_card_le hB_sub
      (by rw [Finset.card_product, hJB_eq, Finset.card_univ, Fintype.card_fin, hIB2, hcardB])
    have hI_cov : I_A ∪ I_B = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦
      (Finset.mem_union.mp (huniv ▸ Finset.mem_univ (i, 0))).elim
        (fun h ↦ Finset.mem_union_left _ (by rw [hA_eq, Finset.mem_product] at h; exact h.1))
        (fun h ↦ Finset.mem_union_right _ (by rw [hB_eq, Finset.mem_product] at h; exact h.1))
    refine complementSymm_of_row_barrier (by decide) hdisj huniv hconnA hconnB fun j ↦ ?_
    rcases convex_cover_dichotomy (m := 4) (k := 2) (by decide) (by decide) I_A I_B
      (convex_affine_filter b s₂) (convex_affine_image_filter a s₁ hs₁)
      hIA2 hIB2 hI_cov with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> rw [hA_eq, hB_eq, h1, h2] <;> simp
  · have hIA3 : #I_A = 3 := by
      have := hIA_JB ▸ hJB_le; have := hJA_IB ▸ hJA_le
      by_contra hne; have hlt3 : #I_A ≤ 2 := by omega
      have : #I_A = 2 := by nlinarith
      have hJB_u : J_B = Finset.univ := h_cov_pair.1.resolve_left fun h ↦ by
        rw [h, Finset.card_univ, Fintype.card_fin] at this; omega
      rw [hJB_u, Finset.card_univ, Fintype.card_fin] at hIA_JB; omega
    have hIB3 : #I_B = 3 := by
      have := hJA_IB ▸ hJA_le
      by_contra hne; have hlt3 : #I_B ≤ 2 := by omega
      have : #I_B = 2 := by nlinarith [hIA3]
      have hJA_u : J_A = Finset.univ := h_cov_pair.2.resolve_left fun h ↦ by
        rw [h, Finset.card_univ, Fintype.card_fin] at this; omega
      rw [hJA_u, Finset.card_univ, Fintype.card_fin] at hJA_IB; omega
    have hI_cov : I_A ∪ I_B = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦
      (Finset.mem_union.mp (hAB_cov ▸ Finset.mem_univ (i, 0))).elim
        (fun h ↦ Finset.mem_union_left _ (Finset.mem_product.mp h).1)
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_product.mp h).1)
    rcases convex_cover_dichotomy (m := 4) (k := 3) (by decide) (by decide) I_A I_B
      (convex_affine_filter b s₂) (convex_affine_image_filter a s₁ hs₁)
      hIA3 hIB3 hI_cov with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact swap_n3_canon hdisj huniv hconnA hconnB he a b s₁ s₂ hs₁ hs₂ he_eq h1 h2
    · have hres := swap_n3_canon hdisj.symm (Finset.union_comm A B ▸ huniv) hconnB hconnA
        (map_symm_embedCells he) (-s₂ * b) (-s₁ * a) s₂ s₁ hs₂ hs₁ he_symm
        ((swap_symm_filter_bounds a s₁ hs₁ _).mp h2.symm)
        ((swap_symm_filter_image b s₂ hs₂ _).mp h1.symm)
      intro i j; simpa using (hres i.rev j.rev).symm
  · have hIA_univ : I_A = Finset.univ := h_cov_pair.1.elim id fun h ↦
      Finset.eq_univ_of_card I_A (by rw [hIA_JB, h, Finset.card_univ, Fintype.card_fin])
    have hJA_univ : J_A = Finset.univ := h_cov_pair.2.elim
      (fun h ↦ Finset.eq_univ_of_card J_A (by rw [hJA_IB, h, Finset.card_univ, Fintype.card_fin]))
      id
    have ha_eq : (s₁ = 1 ∧ a = 0) ∨ (s₁ = -1 ∧ a = 3) := by
      have h0 := (Finset.ext_iff.mp hJA_univ 0).mpr (Finset.mem_univ _)
      have h3 := (Finset.ext_iff.mp hJA_univ 3).mpr (Finset.mem_univ _)
      simp only [J_A, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h3
      change 0 ≤ s₁ * (0 : ℤ) + a ∧ _ at h0; change _ ∧ s₁ * (3 : ℤ) + a < 4 at h3
      rcases hs₁ with rfl | rfl <;> [left; right] <;> exact ⟨rfl, by omega⟩
    have hb_eq : (s₂ = 1 ∧ b = 0) ∨ (s₂ = -1 ∧ b = 3) := by
      have h0 := (Finset.ext_iff.mp hIA_univ 0).mpr (Finset.mem_univ _)
      have h3 := (Finset.ext_iff.mp hIA_univ 3).mpr (Finset.mem_univ _)
      simp only [I_A, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h3
      change 0 ≤ s₂ * (0 : ℤ) + b ∧ _ at h0; change _ ∧ s₂ * (3 : ℤ) + b < 4 at h3
      rcases hs₂ with rfl | rfl <;> [left; right] <;> exact ⟨rfl, by omega⟩
    exfalso
    rcases ha_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h00 : (0, 0) ∈ A ↔ (0, 0) ∈ B := mem_A_iff_mem_B_of_eq he (by simp [he_eq])
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ ((0 : Fin 4), (0 : Fin 4))) with h | h
      · exact Finset.disjoint_left.mp hdisj h (h00.mp h)
      · exact Finset.disjoint_left.mp hdisj (h00.mpr h) h
    · exact swap_n4_rot90_contra hdisj huniv hconnA hconnB he (0, 3) (3, 0) (Or.inl ⟨rfl, rfl⟩)
        (by simp [he_eq]) (by simp [he_eq]) (by simp [he_eq]) (by simp [he_eq])
    · exact swap_n4_rot90_contra hdisj huniv hconnA hconnB he (3, 0) (0, 3) (Or.inr ⟨rfl, rfl⟩)
        (by simp [he_eq]) (by simp [he_eq]) (by simp [he_eq]) (by simp [he_eq])
    · have h03 : (0, 3) ∈ A ↔ (0, 3) ∈ B := mem_A_iff_mem_B_of_eq he (by simp [he_eq])
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ ((0 : Fin 4), (3 : Fin 4))) with h | h
      · exact Finset.disjoint_left.mp hdisj h (h03.mp h)
      · exact Finset.disjoint_left.mp hdisj (h03.mpr h) h
  · obtain ⟨hJA4, hJB4, hJ_cov⟩ := hge5_J (by decide)
    rcases convex_cover_dichotomy (m := 5) (k := 4) (by decide) (by decide) J_A J_B
      (convex_affine_filter a s₁) (convex_affine_image_filter b s₂ hs₂)
      hJA4 hJB4 hJ_cov with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact swap_n5_canon hdisj huniv hconnA hconnB he a b s₁ s₂ hs₁ hs₂ he_eq h1 h2
    · have hres := swap_n5_canon hdisj.symm (Finset.union_comm A B ▸ huniv) hconnB hconnA
        (map_symm_embedCells he) (-s₂ * b) (-s₁ * a) s₂ s₁ hs₂ hs₁ he_symm
        ((swap_symm_filter_bounds b s₂ hs₂ _).mp h2.symm)
        ((swap_symm_filter_image a s₁ hs₁ _).mp h1.symm)
      intro i j; simpa using (hres i.rev j.rev).symm
  · obtain ⟨hJA4, hJB4, hJ_cov⟩ := hge5_J (by decide)
    rcases convex_cover_dichotomy (m := 6) (k := 4) (by decide) (by decide) J_A J_B
      (convex_affine_filter a s₁) (convex_affine_image_filter b s₂ hs₂)
      hJA4 hJB4 hJ_cov with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact swap_n6_canon hdisj huniv hconnA hconnB he a b s₁ s₂ hs₁ hs₂ he_eq h1 h2
    · have hres := swap_n6_canon hdisj.symm (Finset.union_comm A B ▸ huniv) hconnB hconnA
        (map_symm_embedCells he) (-s₂ * b) (-s₁ * a) s₂ s₁ hs₂ hs₁ he_symm
        ((swap_symm_filter_bounds b s₂ hs₂ _).mp h2.symm)
        ((swap_symm_filter_image a s₁ hs₁ _).mp h1.symm)
      intro i j; simpa using (hres i.rev j.rev).symm
  · obtain ⟨hJA4, hJB4, hJ_cov⟩ := hge5_J (by decide)
    exfalso; rcases convex_cover_dichotomy (m := 7) (k := 4) (by decide) (by decide) J_A J_B
      (convex_affine_filter a s₁) (convex_affine_image_filter b s₂ hs₂)
      hJA4 hJB4 hJ_cov with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact swap_n7_contra hdisj huniv he a b s₁ s₂ hs₁ hs₂ he_eq h1 h2
    · exact swap_n7_contra hdisj.symm (Finset.union_comm A B ▸ huniv) (map_symm_embedCells he)
        (-s₂ * b) (-s₁ * a) s₂ s₁ hs₂ hs₁ he_symm
        ((swap_symm_filter_bounds b s₂ hs₂ _).mp h2.symm)
        ((swap_symm_filter_image a s₁ hs₁ _).mp h1.symm)
  · obtain ⟨hJA4, hJB4, hJ_cov⟩ := hge5_J (by decide)
    have hIA_u : I_A = Finset.univ := h_cov_pair.1.resolve_right fun h ↦ by
      have : 8 = #I_A := by rw [hIA_JB, h, Finset.card_univ, Fintype.card_fin]
      omega
    have hIB_u : I_B = Finset.univ := h_cov_pair.2.resolve_right fun h ↦ by
      have : 8 = #I_B := by rw [← hJA_IB, h, Finset.card_univ, Fintype.card_fin]
      omega
    have hA_eq : A = Finset.univ ×ˢ J_A := hIA_u ▸ Finset.eq_of_subset_of_card_le hA_sub
      (by rw [Finset.card_product, hIA_u, Finset.card_univ, Fintype.card_fin, hJA4, hcardA])
    have hB_eq : B = Finset.univ ×ˢ J_B := hIB_u ▸ Finset.eq_of_subset_of_card_le hB_sub
      (by rw [Finset.card_product, hIB_u, Finset.card_univ, Fintype.card_fin, hJB4, hcardB])
    refine complementSymm_of_col_barrier 4 (by decide) (by decide) hdisj huniv hconnA hconnB
      (hcardA.trans hcardB.symm) fun i ↦ ?_
    rcases convex_cover_dichotomy (m := 8) (k := 4) (by decide) (by decide) J_A J_B
      (convex_affine_filter a s₁) (convex_affine_image_filter b s₂ hs₂)
      hJA4 hJB4 hJ_cov with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> rw [hA_eq, hB_eq, h1, h2] <;> simp

end GrahamEquivalence

section MainEquivalenceAndLifts

/-- **Graham-Matrix Equivalence Theorem** (Introduction, Definition 1): an unordered partition $P$
of the $4 \times n$ grid is a connected congruent grid cut (`IsCongruentGridCut 4 n`) if and only
if it arises from the $0$- and $1$-cells of a $4 \times n$ Graham matrix. -/
theorem isCongruentGridCut_four_iff_exists_grahamMatrix {n : ℕ}
    {P : Sym2 (Finset (Fin 4 × Fin n))} :
    IsCongruentGridCut 4 n P ↔
      ∃ M : Matrix (Fin 4) (Fin n) (Fin 2), IsGrahamMatrix M ∧ s(zeroCells M, oneCells M) = P := by
  constructor
  · intro hP; rw [isCongruentGridCut_def] at hP
    obtain ⟨A, B, rfl, hdisj, huniv, hconnA, hconnB, hcong⟩ := hP
    rw [areCongruentPieces_iff] at hcong; obtain ⟨e, he⟩ := hcong
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨⟨u, _⟩⟩ := hconnA.nonempty; exact Fin.elim0 u.2
    have hcs_AB : ∀ i : Fin 4, ∀ j : Fin n, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
      obtain ⟨a, b, s₁, s₂, hs₁, hs₂, he_ns | he_sw⟩ := gridGraphZ2_iso_classification e
      · exact nonSwap_case hn hdisj huniv hconnA hconnB he a b s₁ s₂ hs₁ hs₂ he_ns
      · exact swap_case hn hdisj huniv hconnA hconnB he a b s₁ s₂ hs₁ hs₂ he_sw
    let M : Matrix (Fin 4) (Fin n) (Fin 2) := Matrix.of fun i j ↦ if (i, j) ∈ A then 0 else 1
    have hZ : zeroCells M = A := by
      ext ⟨i, j⟩; simp only [mem_zeroCells, M, Matrix.of_apply]; split_ifs with h <;> simp [h]
    have hO : oneCells M = B := by
      ext ⟨i, j⟩; simp only [mem_oneCells, M, Matrix.of_apply]
      rw [← not_mem_A_iff_mem_B hdisj huniv (i, j)]; split_ifs with h <;> simp [h]
    have hcs_M : IsComplementSymmetric M := by
      rw [isComplementSymmetric_def]; intro i j; simp only [M, Matrix.of_apply]
      have hij := hcs_AB i j; rw [← not_mem_A_iff_mem_B hdisj huniv (i.rev, j.rev)] at hij
      split_ifs with h1 h2 <;> simp_all
    refine ⟨M, ?_, by rw [hZ, hO]⟩
    rw [isGrahamMatrix_def]; exact ⟨hcs_M, hZ ▸ hconnA, hO ▸ hconnB⟩
  · rintro ⟨M, hM, rfl⟩; exact hM.isCongruentGridCut

/-- For every $n$, the finite set of $4 \times n$ congruent grid cuts coincides with
`grahamCuts`. -/
theorem congruentGridCuts_four_eq_grahamCuts (n : ℕ) :
    congruentGridCuts 4 n = grahamCuts 4 n := by
  ext P; rw [mem_congruentGridCuts, mem_grahamCuts, isCongruentGridCut_four_iff_exists_grahamMatrix]
  simp only [grahamCut_def]

/-- For every $n$, `congruentCutCount 4 n = grahamCutCount 4 n`. -/
theorem congruentCutCount_four_eq_grahamCutCount (n : ℕ) :
    congruentCutCount 4 n = grahamCutCount 4 n := by
  rw [congruentCutCount_def, grahamCutCount_def, congruentGridCuts_four_eq_grahamCuts]

/-- For every $n \ge 1$, the number of $4 \times n$ Graham matrices is twice the number of
congruent $4 \times n$ grid cuts: `grahamMatrixCount 4 n = 2 * congruentCutCount 4 n`. -/
theorem grahamMatrixCount_four_eq_two_mul_congruentCutCount {n : ℕ} (hn : 0 < n) :
    grahamMatrixCount 4 n = 2 * congruentCutCount 4 n := by
  rw [congruentCutCount_four_eq_grahamCutCount,
    grahamMatrixCount_eq_two_mul_grahamCutCount (by decide) hn]

private lemma grahamCut_mapCutIso_iff' {n : ℕ} (σ : rectGridGraph 4 n ≃g rectGridGraph 4 n)
    (M₁ M₂ : Matrix (Fin 4) (Fin n) (Fin 2)) :
    grahamCut M₂ = mapCutIso σ (grahamCut M₁) ↔
      ∃ b : Bool, M₂ = if b then complementMatrix (actMatrixIso σ M₁) else actMatrixIso σ M₁ := by
  simp only [grahamCut_def, ← mapCutIso_induced_eq]; rw [← grahamCut_def, ← grahamCut_def,
    grahamCut_eq_iff]
  exact ⟨fun h ↦ h.elim (fun e ↦ ⟨false, e⟩) (fun e ↦ ⟨true, e⟩),
    fun ⟨b, hb⟩ ↦ by cases b <;> simp [hb]⟩

/-- For every $n$, the count of $4 \times n$ congruent grid cuts modulo rectangle dihedral
symmetries equals `grahamRectSymCutCount n`. -/
theorem rectSymCongruentCutCount_four_eq_grahamRectSymCutCount (n : ℕ) :
    rectSymCongruentCutCount 4 n = grahamRectSymCutCount n := by
  rw [rectSymCongruentCutCount_def, grahamRectSymCutCount_def]
  let f : Quotient (grahamRectSymSetoid n) → Quotient (rectSymSetoid 4 n) :=
    Quotient.lift (fun M : grahamMatrices 4 n ↦ Quotient.mk (rectSymSetoid 4 n)
      ⟨grahamCut M.1, (mem_grahamMatrices.mp M.2).toCongruentGridCut⟩)
      fun M₁ M₂ ⟨σ, hσ, b, hM₂⟩ ↦ Quotient.sound <| by
        have hcut := (grahamCut_mapCutIso_iff' σ M₁.1 M₂.1).mpr ⟨b, hM₂⟩
        rcases hσ with rfl | rfl | rfl | rfl
        · exact Or.inl (by simpa using hcut)
        · exact Or.inr (Or.inl hcut)
        · exact Or.inr (Or.inr (Or.inl hcut))
        · exact Or.inr (Or.inr (Or.inr hcut))
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun q₁ q₂ h ↦ ?_, fun q ↦ ?_⟩)).symm
  · induction q₁, q₂ using Quotient.inductionOn₂ with | h M₁ M₂ =>
      apply Quotient.sound
      rcases (Quotient.exact h : RectSymEquiv _ _) with h0 | h1 | h2 | h3
      · obtain ⟨b, hb⟩ := (grahamCut_mapCutIso_iff' (RelIso.refl _) M₁.1 M₂.1).mp
          (by simpa using h0)
        exact ⟨_, Set.mem_insert _ _, b, hb⟩
      · obtain ⟨b, hb⟩ := (grahamCut_mapCutIso_iff' _ M₁.1 M₂.1).mp h1; exact ⟨_, by simp, b, hb⟩
      · obtain ⟨b, hb⟩ := (grahamCut_mapCutIso_iff' _ M₁.1 M₂.1).mp h2; exact ⟨_, by simp, b, hb⟩
      · obtain ⟨b, hb⟩ := (grahamCut_mapCutIso_iff' _ M₁.1 M₂.1).mp h3; exact ⟨_, by simp, b, hb⟩
  · induction q using Quotient.inductionOn with | h P =>
      obtain ⟨M, hM, hP⟩ := isCongruentGridCut_four_iff_exists_grahamMatrix.mp
        (mem_congruentGridCuts.mp P.2)
      refine ⟨Quotient.mk _ ⟨M, mem_grahamMatrices.mpr hM⟩, Quotient.sound ?_⟩
      refine Or.inl ?_; change P.1 = grahamCut M; rw [grahamCut_def]; exact hP.symm

/-- For every $n$, the count of $4 \times n$ congruent grid cuts modulo the full graph
automorphism group equals `grahamGridAutCutCount n`. -/
theorem gridAutCongruentCutCount_four_eq_grahamGridAutCutCount (n : ℕ) :
    gridAutCongruentCutCount 4 n = grahamGridAutCutCount n := by
  rw [gridAutCongruentCutCount_def, grahamGridAutCutCount_def]
  let f : Quotient (grahamGridAutSetoid n) → Quotient (gridAutSetoid 4 n) :=
    Quotient.lift (fun M : grahamMatrices 4 n ↦ Quotient.mk (gridAutSetoid 4 n)
      ⟨grahamCut M.1, (mem_grahamMatrices.mp M.2).toCongruentGridCut⟩)
      fun M₁ M₂ ⟨σ, b, hM₂⟩ ↦ Quotient.sound
        ⟨σ, ((grahamCut_mapCutIso_iff' σ M₁.1 M₂.1).mpr ⟨b, hM₂⟩).symm⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun q₁ q₂ h ↦ ?_, fun q ↦ ?_⟩)).symm
  · induction q₁, q₂ using Quotient.inductionOn₂ with | h M₁ M₂ =>
      apply Quotient.sound; obtain ⟨σ, hσ⟩ := Quotient.exact h
      obtain ⟨b, hb⟩ := (grahamCut_mapCutIso_iff' σ M₁.1 M₂.1).mp hσ.symm; exact ⟨σ, b, hb⟩
  · induction q using Quotient.inductionOn with | h P =>
      obtain ⟨M, hM, hP⟩ := isCongruentGridCut_four_iff_exists_grahamMatrix.mp
        (mem_congruentGridCuts.mp P.2)
      refine ⟨Quotient.mk _ ⟨M, mem_grahamMatrices.mpr hM⟩, Quotient.sound ⟨RelIso.refl _, ?_⟩⟩
      change mapCutIso (RelIso.refl _) (grahamCut M) = P.1
      rw [mapCutIso_refl, grahamCut_def]; exact hP

/-- For every $n \ne 4$, the rectangle-symmetry and full-automorphism quotient counts of
congruent $4 \times n$ grid cuts coincide. -/
theorem gridAutCongruentCutCount_four_eq_rectSymCongruentCutCount_of_ne_four {n : ℕ}
    (hn : n ≠ 4) : gridAutCongruentCutCount 4 n = rectSymCongruentCutCount 4 n := by
  rw [gridAutCongruentCutCount_four_eq_grahamGridAutCutCount,
    rectSymCongruentCutCount_four_eq_grahamRectSymCutCount,
    grahamGridAutCutCount_eq_grahamRectSymCutCount_of_ne_four hn]

/-- For every $n$, `rectSymCongruentCutCount 4 n ≤ stipulatedGrahamCount n`. -/
theorem rectSymCongruentCutCount_four_le_stipulatedGrahamCount (n : ℕ) :
    rectSymCongruentCutCount 4 n ≤ stipulatedGrahamCount n := by
  rw [rectSymCongruentCutCount_four_eq_grahamRectSymCutCount]
  exact grahamRectSymCutCount_le_stipulatedGrahamCount n

end MainEquivalenceAndLifts

end Papers.arxiv_2510_16153
