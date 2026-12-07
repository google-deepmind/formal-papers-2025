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

public import Papers.arxiv_2510_16153.CongruentCutReduction
public import Papers.arxiv_2510_16153.SmallGridCounts

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# $3 \times m$ Congruent Grid Cuts and Graham-Matrix Reduction

This module establishes the Graham-matrix characterization for congruent connected cuts of
$3 \times m$ grids:
- For every odd width $2k + 1$, no $3 \times (2k + 1)$ grid admits a congruent connected cut
  (`not_isCongruentGridCut_three_odd`, `congruentCutCount_three_odd`,
  `rectSymCongruentCutCount_three_odd`, `gridAutCongruentCutCount_three_odd`).
- For every even width $2n$, a partition of the $3 \times 2n$ grid is a congruent connected cut if
  and only if it arises from a $3 \times 2n$ Graham matrix
  (`isCongruentGridCut_three_even_iff_exists_grahamMatrix`,
  `congruentCutCount_three_even_eq_grahamCutCount`).
- For all $m \in \mathbb{N}$, full grid automorphism equivalence on $3 \times m$ congruent cuts
  coincides with rectangle dihedral equivalence
  (`gridAutCongruentCutCount_three_eq_rectSymCongruentCutCount`).

Delahaye's closed-form count $2^{n + 1} - n - 1$, the $3 \times 6$ count verification
(`rectSymCongruentCutCount_three_six`), and small $4 \times n$ congruent cut separations live in
`Papers.arxiv_2510_16153.Delahaye3x2nEnumeration`.

## Source correspondence
- `decoupage.tex`: Introduction (lines 67–136, Delahaye's
  $3 \times 2n$ problem and the $3 \times 6$ gallery).
-/

public section

namespace Papers.arxiv_2510_16153

open Combinatorics.Grid
open scoped BigOperators Finset Sym2

section ThreeRowCongruentCutReduction

private lemma fin2_cases3 (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨c, hc⟩
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma not_mem_A_iff_mem_B_grid {r c : ℕ} {A B : Finset (Fin r × Fin c)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) (u : Fin r × Fin c) :
    u ∉ A ↔ u ∈ B :=
  ⟨fun hu ↦ (Finset.mem_union.mp (huniv ▸ Finset.mem_univ u)).resolve_left hu,
   fun hu ha ↦ Finset.disjoint_left.mp hdisj ha hu⟩

private lemma not_mem_B_iff_mem_A_grid {r c : ℕ} {A B : Finset (Fin r × Fin c)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) (u : Fin r × Fin c) :
    u ∉ B ↔ u ∈ A := by
  rw [← not_mem_A_iff_mem_B_grid hdisj huniv u, not_not]

private lemma map_symm_embedCells_grid {r c : ℕ} {A B : Finset (Fin r × Fin c)}
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B) :
    (embedCells B).map e.symm.toEquiv.toEmbedding = embedCells A := by
  rw [← he, Finset.map_map]; convert Finset.map_refl
  exact Function.Embedding.ext fun p ↦ by simp

private lemma mem_A_iff_mem_B_of_eq_grid {r c : ℕ} {A B : Finset (Fin r × Fin c)}
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    {u v : Fin r × Fin c} (huv : e ((u.1 : ℤ), (u.2 : ℤ)) = ((v.1 : ℤ), (v.2 : ℤ))) :
    u ∈ A ↔ v ∈ B := by
  have hmem : e ((u.1 : ℤ), (u.2 : ℤ)) ∈ (embedCells A).map e.toEquiv.toEmbedding ↔
      ((u.1 : ℤ), (u.2 : ℤ)) ∈ embedCells A := Finset.mem_map' _
  rw [he, huv] at hmem; simp only [mem_embedCells, Prod.ext_iff] at hmem
  constructor
  · intro hu; obtain ⟨w, hw, hw1, hw2⟩ := hmem.mpr ⟨u, hu, rfl, rfl⟩
    exact Prod.ext (Fin.ext (Int.ofNat.inj hw1)) (Fin.ext (Int.ofNat.inj hw2)) ▸ hw
  · intro hv; obtain ⟨w, hw, hw1, hw2⟩ := hmem.mp ⟨v, hv, rfl, rfl⟩
    exact Prod.ext (Fin.ext (Int.ofNat.inj hw1)) (Fin.ext (Int.ofNat.inj hw2)) ▸ hw

private lemma mem_B_of_out3 {c : ℕ} {A B : Finset (Fin 3 × Fin c)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B) {u : Fin 3 × Fin c}
    (hout : (e ((u.1 : ℤ), (u.2 : ℤ))).1 < 0 ∨ 3 ≤ (e ((u.1 : ℤ), (u.2 : ℤ))).1 ∨
      (e ((u.1 : ℤ), (u.2 : ℤ))).2 < 0 ∨ (c : ℤ) ≤ (e ((u.1 : ℤ), (u.2 : ℤ))).2) :
    u ∈ B := (not_mem_A_iff_mem_B_grid hdisj huniv u).mp fun hu ↦ by
  obtain ⟨v, _, hv⟩ := mem_embedCells.mp
    (he ▸ Finset.mem_map_of_mem _ (mem_embedCells.mpr ⟨u, hu, rfl⟩))
  have hv' : ((v.1 : ℤ), (v.2 : ℤ)) = e ((u.1 : ℤ), (u.2 : ℤ)) := hv
  have := congrArg Prod.fst hv'; have := congrArg Prod.snd hv'
  have := v.1.isLt; have := v.2.isLt; omega

private lemma mem_A_of_pre_out3 {c : ℕ} {A B : Finset (Fin 3 × Fin c)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    {v : Fin 3 × Fin c} {p : ℤ × ℤ} (hp : e p = ((v.1 : ℤ), (v.2 : ℤ)))
    (hout : p.1 < 0 ∨ 3 ≤ p.1 ∨ p.2 < 0 ∨ (c : ℤ) ≤ p.2) :
    v ∈ A := (not_mem_B_iff_mem_A_grid hdisj huniv v).mp fun hv ↦ by
  have hmem : e p ∈ (embedCells A).map e.toEquiv.toEmbedding :=
    he ▸ hp ▸ mem_embedCells.mpr ⟨v, hv, rfl⟩
  obtain ⟨u, _, hu⟩ := mem_embedCells.mp ((Finset.mem_map' _).mp hmem)
  have := congrArg Prod.fst hu; have := congrArg Prod.snd hu
  have := u.1.isLt; have := u.2.isLt; omega

private lemma card_eq_three_n {n : ℕ} {A B : Finset (Fin 3 × Fin (2 * n))}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B) :
    #A = 3 * n ∧ #B = 3 * n := by
  have heq : #A = #B := card_eq_of_areCongruentPieces ((areCongruentPieces_iff).mpr ⟨e, he⟩)
  have hsum : #A + #B = 3 * (2 * n) := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  omega

private lemma card_ge_four_n_contra {n : ℕ} (hn : 0 < n) {X : Finset (Fin 3 × Fin (2 * n))}
    (hcard : #X = 3 * n) {r₁ r₂ : Fin 3} (hne : r₁ ≠ r₂)
    (h1 : ∀ j : Fin (2 * n), (r₁, j) ∈ X) (h2 : ∀ j : Fin (2 * n), (r₂, j) ∈ X) : False := by
  let f : Fin 2 × Fin (2 * n) → Fin 3 × Fin (2 * n) := fun p ↦ (if p.1 = 0 then r₁ else r₂, p.2)
  have hle : #(Finset.univ.image f) ≤ #X := Finset.card_le_card fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨⟨b, j⟩, _, rfl⟩
    by_cases hb : b = 0 <;> simp [f, hb, h1, h2]
  have hf : Function.Injective f := fun ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ h ↦ by
    have hj : j₁ = j₂ := congrArg Prod.snd h
    have hr := congrArg Prod.fst h
    rcases fin2_cases3 b₁ with rfl | rfl <;> rcases fin2_cases3 b₂ with rfl | rfl
    · exact Prod.ext rfl hj
    · exact False.elim (hne (by simpa [f] using hr))
    · exact False.elim (hne.symm (by simpa [f] using hr))
    · exact Prod.ext rfl hj
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, hcard] at hle
  omega

private lemma const_of_connected_no_cross_grid {r c : ℕ} {S : Finset (Fin r × Fin c)}
    (hconn : ((rectGridGraph r c).induce (S : Set (Fin r × Fin c))).Connected)
    (f : Fin r × Fin c → Bool)
    (hnocross : ∀ u ∈ S, ∀ v ∈ S, (rectGridGraph r c).Adj u v → f u = f v)
    {u v : Fin r × Fin c} (hu : u ∈ S) (hv : v ∈ S) : f u = f v := by
  obtain ⟨w⟩ := hconn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have h : ∀ {x y : (S : Set _)}, ((rectGridGraph r c).induce _).Walk x y → f x.1 = f y.1 := by
    intro x y p; induction p with
    | nil => rfl
    | @cons a b _ hadj _ ih => exact (hnocross a.1 a.2 b.1 b.2 hadj).trans ih
  exact h w

private lemma const_dichotomy_of_barrier_grid {r c : ℕ} {A B : Finset (Fin r × Fin c)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph r c).induce (A : Set (Fin r × Fin c))).Connected)
    (hconnB : ((rectGridGraph r c).induce (B : Set (Fin r × Fin c))).Connected)
    (side : Fin r × Fin c → Bool)
    (hcA : ∀ u ∈ A, ∀ v ∈ A, (rectGridGraph r c).Adj u v → side u = side v)
    (hcB : ∀ u ∈ B, ∀ v ∈ B, (rectGridGraph r c).Adj u v → side u = side v)
    {u₀ u₁ : Fin r × Fin c} (h01 : side u₀ ≠ side u₁) :
    ∃ cA : Bool, ∀ u : Fin r × Fin c, (u ∈ A ↔ side u = cA) ∧ (u ∈ B ↔ side u = !cA) := by
  obtain ⟨⟨a₀, ha₀⟩⟩ := hconnA.nonempty; obtain ⟨⟨b₀, hb₀⟩⟩ := hconnB.nonempty
  have hconstA : ∀ u ∈ A, side u = side a₀ := fun u hu ↦
    const_of_connected_no_cross_grid hconnA side hcA hu (Finset.mem_coe.mp ha₀)
  have hconstB : ∀ u ∈ B, side u = side b₀ := fun u hu ↦
    const_of_connected_no_cross_grid hconnB side hcB hu (Finset.mem_coe.mp hb₀)
  have hne : side a₀ ≠ side b₀ := fun heq ↦ h01 <| by
    have hAll : ∀ u, side u = side a₀ := fun u ↦
      (Finset.mem_union.mp (huniv ▸ Finset.mem_univ u)).elim
        (hconstA u) fun hb ↦ (hconstB u hb).trans heq.symm
    exact (hAll u₀).trans (hAll u₁).symm
  have hcb : side b₀ = !side a₀ := by cases h1 : side a₀ <;> cases h2 : side b₀ <;> simp_all
  refine ⟨side a₀, fun u ↦ ⟨⟨hconstA u, fun hs ↦ (not_mem_B_iff_mem_A_grid hdisj huniv u).mp
    fun hb ↦ by have h1 := (hconstB u hb).trans hcb; cases h : side a₀ <;> simp_all⟩,
    ⟨fun hb ↦ (hconstB u hb).trans hcb, fun hs ↦ (not_mem_A_iff_mem_B_grid hdisj huniv u).mp
      fun ha ↦ by have h1 := hconstA u ha; cases h : side a₀ <;> simp_all⟩⟩⟩

private lemma not_connected_row_missing3 {c : ℕ} {A : Finset (Fin 3 × Fin c)}
    (hconn : ((rectGridGraph 3 c).induce (A : Set (Fin 3 × Fin c))).Connected)
    (r : ℕ) {u v : Fin 3 × Fin c} (hu : u ∈ A) (hv : v ∈ A)
    (hu_lt : (u.1 : ℕ) < r) (hv_gt : r < (v.1 : ℕ))
    (hmiss : ∀ u' : Fin 3 × Fin c, (u'.1 : ℕ) = r → u' ∉ A) : False := by
  let side : Fin 3 × Fin c → Bool := fun z ↦ decide ((z.1 : ℕ) < r)
  have heq := const_of_connected_no_cross_grid hconn side
    (fun x hx y hy hadj ↦ by_contra fun hne ↦ by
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

private lemma not_connected_col_missing3 {c : ℕ} {A : Finset (Fin 3 × Fin c)}
    (hconn : ((rectGridGraph 3 c).induce (A : Set (Fin 3 × Fin c))).Connected)
    (k : ℕ) (hk : k < c) {u v : Fin 3 × Fin c} (hu : u ∈ A) (hv : v ∈ A)
    (hu_lt : (u.2 : ℕ) < k) (hv_gt : k < (v.2 : ℕ))
    (hmiss : ∀ i : Fin 3, (i, ⟨k, hk⟩) ∉ A) : False := by
  let side : Fin 3 × Fin c → Bool := fun z ↦ decide ((z.2 : ℕ) < k)
  have heq := const_of_connected_no_cross_grid hconn side
    (fun x hx y hy hadj ↦ by_contra fun hne ↦ by
      rw [rectGridGraph_adj_iff] at hadj
      rcases hadj with ⟨_, hcol⟩ | ⟨hcol, _⟩
      · by_cases hx' : (x.2 : ℕ) < k <;> by_cases hy' : (y.2 : ℕ) < k
        · exact hne (by simp [side, hx', hy'])
        · exact hmiss y.1
            ((Prod.ext rfl (Fin.ext (by dsimp; omega)) : y = (y.1, ⟨k, hk⟩)) ▸ hy)
        · exact hmiss x.1
            ((Prod.ext rfl (Fin.ext (by dsimp; omega)) : x = (x.1, ⟨k, hk⟩)) ▸ hx)
        · exact hne (by simp [side, hx', hy'])
      · exact hne (by simp [side, hcol])) hu hv
  simp only [side, decide_eq_true hu_lt, decide_eq_false (by omega : ¬ (v.2 : ℕ) < k)] at heq
  cases heq

private lemma card_filter_fin_lt3 (n k : ℕ) (hk : k ≤ n) :
    #(Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k) = k := by
  suffices h : #(Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k) = #(Finset.range k) from
    h.trans (Finset.card_range k)
  exact Finset.card_bij (fun j _ ↦ (j : ℕ))
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    fun m hm ↦ ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩

private lemma complementSymm_of_col_barrier3 {r c : ℕ} (hr : 0 < r) (k : ℕ) (hk0 : 0 < k)
    (hkc : k < c) {A B : Finset (Fin r × Fin c)} (hdisj : Disjoint A B)
    (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph r c).induce (A : Set (Fin r × Fin c))).Connected)
    (hconnB : ((rectGridGraph r c).induce (B : Set (Fin r × Fin c))).Connected) (hcard : #A = #B)
    (hbar : ∀ i : Fin r, (i, ⟨k - 1, by omega⟩) ∈ A ↔ (i, ⟨k, hkc⟩) ∈ B) :
    ∀ i : Fin r, ∀ j : Fin c, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  let side : Fin r × Fin c → Bool := fun u ↦ decide ((u.2 : ℕ) < k)
  have hcross : ∀ u v : Fin r × Fin c, (rectGridGraph r c).Adj u v → side u ≠ side v →
      ((u.1, ⟨k - 1, by omega⟩) = u ∧ (u.1, ⟨k, hkc⟩) = v) ∨
        ((u.1, ⟨k, hkc⟩) = u ∧ (u.1, ⟨k - 1, by omega⟩) = v) := fun u v hadj hne ↦ by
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
  obtain ⟨cA, hmem⟩ := const_dichotomy_of_barrier_grid hdisj huniv hconnA hconnB side
    (fun u hu v hv hadj ↦ by_contra fun hne ↦
      (hcross u v hadj hne).elim
        (fun ⟨e1, e2⟩ ↦ Finset.disjoint_left.mp hdisj (e2 ▸ hv) ((hbar u.1).mp (e1 ▸ hu)))
        fun ⟨e1, e2⟩ ↦ Finset.disjoint_left.mp hdisj (e1 ▸ hu) ((hbar u.1).mp (e2 ▸ hv)))
    (fun u hu v hv hadj ↦ by_contra fun hne ↦
      (hcross u v hadj hne).elim
        (fun ⟨e1, e2⟩ ↦ Finset.disjoint_left.mp hdisj ((hbar u.1).mpr (e2 ▸ hv)) (e1 ▸ hu))
        fun ⟨e1, e2⟩ ↦ Finset.disjoint_left.mp hdisj ((hbar u.1).mpr (e1 ▸ hu)) (e2 ▸ hv))
    (u₀ := (⟨0, hr⟩, ⟨0, by omega⟩)) (u₁ := (⟨0, hr⟩, ⟨k, hkc⟩)) (by simp [side, hk0])
  have hsum : #A + #B = r * c := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  let Slt : Finset (Fin r × Fin c) :=
    (Finset.univ : Finset (Fin r)) ×ˢ (Finset.univ.filter fun j : Fin c ↦ (j : ℕ) < k)
  have hSlt_card : #Slt = r * k := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_filter_fin_lt3 c k (by omega)]
  have hc_eq : c = 2 * k := by
    cases hcA : cA
    · have : B = Slt := by ext ⟨i, j⟩; simp [Slt, hmem, side, hcA]
      have : #B = r * k := this ▸ hSlt_card; nlinarith
    · have : A = Slt := by ext ⟨i, j⟩; simp [Slt, hmem, side, hcA]
      have : #A = r * k := this ▸ hSlt_card; nlinarith
  intro i j
  have hrev : side (i.rev, j.rev) = !side (i, j) := by
    simp only [side, Fin.val_rev]; have := j.isLt
    cases h : decide ((j : ℕ) < k) <;> simp_all <;> omega
  simp only [hmem, hrev]; cases cA <;> cases side (i, j) <;> simp

private lemma card_affine_eq_image3 {m k : ℕ} (c s : ℤ) (hs : s = 1 ∨ s = -1) :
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

private lemma convex_affine_filter3 {m k : ℕ} (c s : ℤ) :
    ∀ x y z : Fin m, x ≤ y → y ≤ z →
      x ∈ (Finset.univ.filter fun t : Fin m ↦ 0 ≤ s * (t : ℤ) + c ∧ s * (t : ℤ) + c < k) →
      z ∈ (Finset.univ.filter fun t : Fin m ↦ 0 ≤ s * (t : ℤ) + c ∧ s * (t : ℤ) + c < k) →
      y ∈ (Finset.univ.filter fun t : Fin m ↦ 0 ≤ s * (t : ℤ) + c ∧ s * (t : ℤ) + c < k) := by
  intro x y z hxy hyz hx hz; rw [Finset.mem_filter] at hx hz ⊢
  have := Fin.mk_le_mk.mp hxy; have := Fin.mk_le_mk.mp hyz
  rcases le_or_gt 0 s with hs | hs <;> refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> nlinarith

private lemma convex_affine_image_filter3 {m k : ℕ} (c s : ℤ) (hs : s = 1 ∨ s = -1) :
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

private lemma convex_interval_of_zero3 {m k : ℕ} (hm : 0 < m) (S : Finset (Fin m))
    (hconv : ∀ x y z : Fin m, x ≤ y → y ≤ z → x ∈ S → z ∈ S → y ∈ S)
    (hcard : #S = k) (hkm : k ≤ m) (h0 : ⟨0, hm⟩ ∈ S) :
    S = Finset.univ.filter fun x : Fin m ↦ (x : ℕ) < k := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [card_filter_fin_lt3 m k hkm, hcard])
  rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; by_contra hge
  have hsub_x : Finset.univ.filter (fun y : Fin m ↦ (y : ℕ) < (x : ℕ) + 1) ⊆ S := fun y hy ↦
    hconv ⟨0, hm⟩ y x (Fin.mk_le_mk.mpr (Nat.zero_le _))
      (Fin.mk_le_mk.mpr (by have := (Finset.mem_filter.mp hy).2; omega)) h0 hx
  have hcard_x := Finset.card_le_card hsub_x
  rw [card_filter_fin_lt3 m ((x : ℕ) + 1) (by have := x.isLt; omega)] at hcard_x; omega

private lemma convex_cover_dichotomy3 {m k : ℕ} (hk : 0 < k) (hkm : k < m)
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
      have hX_eq := convex_interval_of_zero3 hm X hX hkX (by omega) h0X
      have htopY : (⟨m - 1, by omega⟩ : Fin m) ∈ Y :=
        (Finset.mem_union.mp (hXY ▸ Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))).resolve_left
          (by rw [hX_eq, Finset.mem_filter]; dsimp; omega)
      let revEmb : Fin m ↪ Fin m := ⟨Fin.rev, Fin.rev_injective⟩
      have hYrev := convex_interval_of_zero3 hm (Y.map revEmb) (fun x y z hxy hyz hx hz ↦ by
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

private lemma nonSwap_translate_pos3 {n : ℕ} (hn : 0 < n) {A B : Finset (Fin 3 × Fin (2 * n))}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 3 (2 * n)).induce (A : Set _)).Connected)
    (hconnB : ((rectGridGraph 3 (2 * n)).induce (B : Set _)).Connected)
    (hcard : #A = #B) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (s₁ a b : ℤ) (hs₁a : (s₁ = 1 ∧ a = 0) ∨ (s₁ = -1 ∧ a = 2))
    (hb_pos : 0 < b) (hb_lt : b < 2 * n) (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.1 + a, p.2 + b)) :
    ∀ i : Fin 3, ∀ j : Fin (2 * n), (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  let k : ℕ := b.toNat; have hk_eq : (k : ℤ) = b := Int.toNat_of_nonneg (le_of_lt hb_pos)
  have hk0 : 0 < k := by omega
  have hkn : k < 2 * n := by omega
  have hleft : ∀ i : Fin 3, ∀ j : Fin (2 * n), (j : ℕ) < k → (i, j) ∈ A := fun i j hj ↦
    mem_A_of_pre_out3 hdisj huniv he (p := (s₁ * (i : ℤ) + a, (j : ℤ) - b))
      (by rcases hs₁a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ext <;> simp [he_eq])
      (Or.inr (Or.inr (Or.inl (by omega))))
  have hright : ∀ i : Fin 3, ∀ j : Fin (2 * n), 2 * n - k ≤ (j : ℕ) → (i, j) ∈ B :=
    fun i j hj ↦ mem_B_of_out3 hdisj huniv he (Or.inr (Or.inr (Or.inr (by simp [he_eq]; omega))))
  rcases Nat.lt_trichotomy (2 * k) (2 * n) with hlt | heq | hgt
  · exfalso
    have hcolk : ∀ i' : Fin 3, (i', ⟨k, hkn⟩) ∈ B := fun i' ↦ by
      rcases hs₁a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (mem_A_iff_mem_B_of_eq_grid he (u := (i', ⟨0, by omega⟩))
          (v := (i', ⟨k, hkn⟩)) (by ext <;> simp [he_eq, hk_eq])).mp (hleft i' ⟨0, by omega⟩ hk0)
      · exact (mem_A_iff_mem_B_of_eq_grid he (u := (i'.rev, ⟨0, by omega⟩))
          (v := (i', ⟨k, hkn⟩)) (by have := i'.isLt; ext <;> simp [he_eq, hk_eq]; omega)).mp
            (hleft i'.rev ⟨0, by omega⟩ hk0)
    have hlast : (0, ⟨2 * n - 1 - k, by omega⟩) ∈ A := by
      rcases hs₁a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (mem_A_iff_mem_B_of_eq_grid he (u := (0, ⟨2 * n - 1 - k, by omega⟩))
          (v := (0, ⟨2 * n - 1, by omega⟩))
          (by ext <;> [simp [he_eq]; (simp [he_eq]; omega)])).mpr (hright 0 _ (by simp; omega))
      · exact (mem_A_iff_mem_B_of_eq_grid he (u := (0, ⟨2 * n - 1 - k, by omega⟩))
          (v := (2, ⟨2 * n - 1, by omega⟩))
          (by ext <;> [simp [he_eq]; (simp [he_eq]; omega)])).mpr (hright 2 _ (by simp; omega))
    rcases (by omega : 2 * n - 1 - k = k ∨ k < 2 * n - 1 - k) with hmid | hk_lt
    · have hlast' : (0, ⟨k, hkn⟩) ∈ A :=
        (congrArg (fun j' ↦ (0, j') ∈ A) (Fin.ext hmid)).mp hlast
      exact Finset.disjoint_left.mp hdisj hlast' (hcolk 0)
    · exact not_connected_col_missing3 hconnA k hkn (hleft 0 ⟨0, by omega⟩ hk0) hlast
        (by simp [hk0]) (by simp [hk_lt]) fun i hA ↦ Finset.disjoint_left.mp hdisj hA (hcolk i)
  · exact complementSymm_of_col_barrier3 (by decide) k hk0 hkn hdisj huniv hconnA hconnB hcard
      fun i ↦ iff_of_true (hleft i ⟨k - 1, by omega⟩ (by simp; omega))
        (hright i ⟨k, hkn⟩ (by simp; omega))
  · exact False.elim <| Finset.disjoint_left.mp hdisj
      (hleft 0 ⟨k - 1, by omega⟩ (by simp; omega)) (hright 0 ⟨k - 1, by omega⟩ (by simp; omega))

private lemma nonSwap_translate3 {n : ℕ} (hn : 0 < n) {A B : Finset (Fin 3 × Fin (2 * n))}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 3 (2 * n)).induce (A : Set _)).Connected)
    (hconnB : ((rectGridGraph 3 (2 * n)).induce (B : Set _)).Connected)
    (hcard : #A = #B) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (s₁ a b : ℤ) (hs₁a : (s₁ = 1 ∧ a = 0) ∨ (s₁ = -1 ∧ a = 2))
    (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.1 + a, p.2 + b)) :
    ∀ i : Fin 3, ∀ j : Fin (2 * n), (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  by_cases hb0 : b = 0
  · subst hb0; exfalso
    rcases hs₁a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h00 : (0, (⟨0, by omega⟩ : Fin (2 * n))) ∈ A ↔ (0, ⟨0, by omega⟩) ∈ B :=
        mem_A_iff_mem_B_of_eq_grid he (by simp [he_eq])
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ (0, (⟨0, by omega⟩ : Fin (2 * n))))
        with hA | hB
      · exact Finset.disjoint_left.mp hdisj hA (h00.mp hA)
      · exact Finset.disjoint_left.mp hdisj (h00.mpr hB) hB
    · have h10 : (1, (⟨0, by omega⟩ : Fin (2 * n))) ∈ A ↔ (1, ⟨0, by omega⟩) ∈ B :=
        mem_A_iff_mem_B_of_eq_grid he (by simp [he_eq])
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ (1, (⟨0, by omega⟩ : Fin (2 * n))))
        with hA | hB
      · exact Finset.disjoint_left.mp hdisj hA (h10.mp hA)
      · exact Finset.disjoint_left.mp hdisj (h10.mpr hB) hB
  · by_cases hbig : b ≤ -(2 * (n : ℤ)) ∨ 2 * (n : ℤ) ≤ b
    · exfalso; obtain ⟨⟨a₀, ha₀⟩⟩ := hconnA.nonempty
      exact Finset.disjoint_left.mp hdisj ha₀ (mem_B_of_out3 hdisj huniv he
        (Or.inr (Or.inr (by simp only [he_eq]; have := a₀.2.isLt; omega))))
    · rcases (by omega : 0 < b ∨ b < 0) with hb_pos | hb_neg
      · exact nonSwap_translate_pos3 hn hdisj huniv hconnA hconnB hcard he s₁ a b hs₁a
          hb_pos (by omega) he_eq
      · have he_symm : ∀ p : ℤ × ℤ, e.symm p = (s₁ * p.1 + a, p.2 + (-b)) := fun p ↦ by
          apply e.injective; rw [e.apply_symm_apply]
          rcases hs₁a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ext <;> simp [he_eq]
        have hres := nonSwap_translate_pos3 hn hdisj.symm (Finset.union_comm A B ▸ huniv)
          hconnB hconnA hcard.symm (map_symm_embedCells_grid he) s₁ a (-b) hs₁a
          (by omega) (by omega) he_symm
        intro i j; simpa using (hres i.rev j.rev).symm

private lemma nonSwap_flipH_shift_eq3 {n : ℕ} (hn : 0 < n) {A B : Finset (Fin 3 × Fin (2 * n))}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (s₁ a b : ℤ) (hs₁a : (s₁ = 1 ∧ a = 0) ∨ (s₁ = -1 ∧ a = 2))
    (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.1 + a, -p.2 + b)) : b = 2 * (n : ℤ) - 1 := by
  by_contra hne; rcases (by omega : b < 2 * (n : ℤ) - 1 ∨ 2 * (n : ℤ) - 1 < b) with hlt | hgt
  · exact Finset.disjoint_left.mp hdisj
      (mem_A_of_pre_out3 hdisj huniv he (v := (0, ⟨2 * n - 1, by omega⟩))
        (p := (a, b - ((2 * n - 1 : ℕ) : ℤ)))
        (by rcases hs₁a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ext <;> simp [he_eq])
        (Or.inr (Or.inr (Or.inl (by omega)))))
      (mem_B_of_out3 hdisj huniv he (u := (0, ⟨2 * n - 1, by omega⟩))
        (Or.inr (Or.inr (Or.inl (by simp [he_eq]; omega)))))
  · exact Finset.disjoint_left.mp hdisj
      (mem_A_of_pre_out3 hdisj huniv he (v := (0, ⟨0, by omega⟩)) (p := (a, b))
        (by rcases hs₁a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ext <;> simp [he_eq])
        (Or.inr (Or.inr (Or.inr (by omega)))))
      (mem_B_of_out3 hdisj huniv he (u := (0, ⟨0, by omega⟩))
        (Or.inr (Or.inr (Or.inr (by simp [he_eq]; omega)))))

private lemma nonSwap_row_shift_one3 {n : ℕ} (hn : 0 < n) {A B : Finset (Fin 3 × Fin (2 * n))}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) (hcardB : #B = 3 * n)
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B) (b s₂ : ℤ)
    (hs₂ : s₂ = 1 ∨ s₂ = -1) (he_eq : ∀ p : ℤ × ℤ, e p = (p.1 + 1, s₂ * p.2 + b)) : False := by
  have hrow2 : ∀ j : Fin (2 * n), (2, j) ∈ B := fun j ↦
    mem_B_of_out3 hdisj huniv he (by simp [he_eq])
  have hrow0 : ∀ j : Fin (2 * n), (0, j) ∈ A := fun j ↦
    mem_A_of_pre_out3 hdisj huniv he (p := (-1, s₂ * ((j : ℤ) - b)))
      (by ext <;> [simp [he_eq]; (rcases hs₂ with rfl | rfl <;> simp [he_eq])]) (Or.inl (by omega))
  have hb_eq : (s₂ = 1 ∧ b = 0) ∨ (s₂ = -1 ∧ b = 2 * (n : ℤ) - 1) := by
    obtain ⟨v0, _, hv0⟩ := mem_embedCells.mp
      (he ▸ Finset.mem_map_of_mem _ (mem_embedCells.mpr ⟨(0, ⟨0, by omega⟩), hrow0 _, rfl⟩))
    obtain ⟨v1, _, hv1⟩ := mem_embedCells.mp (he ▸ Finset.mem_map_of_mem _
      (mem_embedCells.mpr ⟨(0, ⟨2 * n - 1, by omega⟩), hrow0 _, rfl⟩))
    have hv0_2 := congrArg Prod.snd ((hv0 : _ = e _).trans (he_eq _))
    have hv1_2 := congrArg Prod.snd ((hv1 : _ = e _).trans (he_eq _))
    simp only [Nat.cast_zero] at hv0_2 hv1_2
    have := v0.2.isLt; have := v1.2.isLt
    rcases hs₂ with rfl | rfl <;> [left; right] <;> exact ⟨rfl, by omega⟩
  have hrow1 : ∀ j : Fin (2 * n), (1, j) ∈ B := fun j ↦ by
    rcases hb_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (mem_A_iff_mem_B_of_eq_grid he (u := (0, j)) (v := (1, j))
        (by simp [he_eq])).mp (hrow0 j)
    · exact (mem_A_iff_mem_B_of_eq_grid he (u := (0, j.rev)) (v := (1, j)) (by
        ext
        · simp [he_eq]
        · simp [he_eq, Fin.val_rev])).mp (hrow0 j.rev)
  exact card_ge_four_n_contra hn hcardB (by decide : (1 : Fin 3) ≠ 2) hrow1 hrow2

private lemma nonSwap_case3 {n : ℕ} (hn : 0 < n) {A B : Finset (Fin 3 × Fin (2 * n))}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 3 (2 * n)).induce (A : Set _)).Connected)
    (hconnB : ((rectGridGraph 3 (2 * n)).induce (B : Set _)).Connected)
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (a b s₁ s₂ : ℤ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.1 + a, s₂ * p.2 + b)) :
    ∀ i : Fin 3, ∀ j : Fin (2 * n), (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  obtain ⟨hcardA, hcardB⟩ := card_eq_three_n hdisj huniv he
  have hcard : #A = #B := hcardA.trans hcardB.symm
  rcases hs₁ with rfl | rfl
  · simp only [one_mul] at he_eq
    by_cases ha_out : a ≤ -3 ∨ 3 ≤ a
    · exfalso; obtain ⟨⟨a₀, ha₀⟩⟩ := hconnA.nonempty
      exact Finset.disjoint_left.mp hdisj ha₀
        (mem_B_of_out3 hdisj huniv he (by simp only [he_eq]; have := a₀.1.isLt; omega))
    · have ha_range : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases ha_range with rfl | rfl | rfl | rfl | rfl
      · exfalso
        exact card_ge_four_n_contra hn hcardB (by decide : (0 : Fin 3) ≠ 1)
          (fun j ↦ mem_B_of_out3 hdisj huniv he (Or.inl (by simp [he_eq])))
          (fun j ↦ mem_B_of_out3 hdisj huniv he (Or.inl (by simp [he_eq])))
      · exfalso
        have he_symm : ∀ p : ℤ × ℤ, e.symm p = (p.1 + 1, s₂ * p.2 + (-s₂ * b)) := fun p ↦ by
          apply e.injective; rw [e.apply_symm_apply]
          rcases hs₂ with rfl | rfl <;> ext <;> simp [he_eq]
        exact nonSwap_row_shift_one3 hn hdisj.symm (Finset.union_comm A B ▸ huniv) hcardA
          (map_symm_embedCells_grid he) (-s₂ * b) s₂ hs₂ he_symm
      · rcases hs₂ with rfl | rfl
        · exact nonSwap_translate3 hn hdisj huniv hconnA hconnB hcard he 1 0 b
            (Or.inl ⟨rfl, rfl⟩) (by simpa using he_eq)
        · have hb := nonSwap_flipH_shift_eq3 hn hdisj huniv he 1 0 b
            (Or.inl ⟨rfl, rfl⟩) (by simpa using he_eq)
          subst hb
          refine complementSymm_of_col_barrier3 (by decide) n hn (by omega) hdisj huniv
            hconnA hconnB hcard fun i ↦ mem_A_iff_mem_B_of_eq_grid he ?_
          ext <;> [simp [he_eq]; (simp [he_eq]; omega)]
      · exact False.elim (nonSwap_row_shift_one3 hn hdisj huniv hcardB he b s₂ hs₂ he_eq)
      · exfalso
        exact card_ge_four_n_contra hn hcardB (by decide : (1 : Fin 3) ≠ 2)
          (fun j ↦ mem_B_of_out3 hdisj huniv he (Or.inr (Or.inl (by simp [he_eq]))))
          (fun j ↦ mem_B_of_out3 hdisj huniv he (Or.inr (Or.inl (by simp [he_eq]))))
  · have ha2 : a = 2 := by_contra fun hne ↦ by
      rcases (by omega : a < 2 ∨ 2 < a) with hlt | hgt
      · exact Finset.disjoint_left.mp hdisj
          (mem_A_of_pre_out3 hdisj huniv he (v := (2, ⟨0, by omega⟩)) (p := (a - 2, s₂ * (-b)))
            (by ext <;> [simp [he_eq]; (rcases hs₂ with rfl | rfl <;> simp [he_eq])])
            (Or.inl (by omega)))
          (mem_B_of_out3 hdisj huniv he (u := (2, ⟨0, by omega⟩)) (Or.inl (by simp [he_eq]; omega)))
      · exact Finset.disjoint_left.mp hdisj
          (mem_A_of_pre_out3 hdisj huniv he (v := (0, ⟨0, by omega⟩)) (p := (a, s₂ * (-b)))
            (by ext <;> [simp [he_eq]; (rcases hs₂ with rfl | rfl <;> simp [he_eq])])
            (Or.inr (Or.inl (by omega))))
          (mem_B_of_out3 hdisj huniv he (u := (0, ⟨0, by omega⟩))
            (Or.inr (Or.inl (by simp [he_eq]; omega))))
    subst ha2; rcases hs₂ with rfl | rfl
    · exact nonSwap_translate3 hn hdisj huniv hconnA hconnB hcard he (-1) 2 b
        (Or.inr ⟨rfl, rfl⟩) (by simpa using he_eq)
    · have hb := nonSwap_flipH_shift_eq3 hn hdisj huniv he (-1) 2 b
        (Or.inr ⟨rfl, rfl⟩) (by simpa using he_eq)
      subst hb; intro i j; refine mem_A_iff_mem_B_of_eq_grid he ?_
      have := i.isLt; have := j.isLt; ext <;> [simp [he_eq]; simp [he_eq]] <;> omega

private lemma swap_symm_filter_bounds3 {m k : ℕ} (c s : ℤ) (hs : s = 1 ∨ s = -1)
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

private lemma swap_symm_filter_image3 {m k : ℕ} (c s : ℤ) (hs : s = 1 ∨ s = -1)
    (X : Finset (Fin m)) :
    X = (Finset.univ.filter fun t : Fin m ↦ 0 ≤ s * (t : ℤ) + c ∧ s * (t : ℤ) + c < k) ↔
      (Finset.univ.filter fun y' : Fin m ↦ ∃ t : Fin k, s * (t : ℤ) + (-s * c) = (y' : ℤ)) = X := by
  rw [eq_comm (a := X)]; refine iff_of_eq (congrArg (· = X) ?_)
  ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
  · intro hj'; let t : ℕ := (s * (j' : ℤ) + c).toNat
    have ht : (t : ℤ) = s * (j' : ℤ) + c := Int.toNat_of_nonneg hj'.1
    exact ⟨⟨t, by omega⟩, by dsimp; rcases hs with rfl | rfl <;> omega⟩
  · rintro ⟨t, ht⟩; have := t.isLt; rcases hs with rfl | rfl <;> omega

private lemma swap_conj_iso3 {n : ℕ} {A B : Finset (Fin 3 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 3 n).induce (A : Set _)).Connected)
    (hconnB : ((rectGridGraph 3 n).induce (B : Set _)).Connected)
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (σ : rectGridGraph 3 n ≃g rectGridGraph 3 n) (φ : gridGraphZ2 ≃g gridGraphZ2)
    (hφ : ∀ u : Fin 3 × Fin n, φ ((u.1 : ℤ), (u.2 : ℤ)) = (((σ u).1 : ℤ), ((σ u).2 : ℤ))) :
    Disjoint (A.map σ.toEquiv.toEmbedding) (B.map σ.toEquiv.toEmbedding) ∧
      A.map σ.toEquiv.toEmbedding ∪ B.map σ.toEquiv.toEmbedding = Finset.univ ∧
      ((rectGridGraph 3 n).induce ((A.map σ.toEquiv.toEmbedding : Finset _) : Set _)).Connected ∧
      ((rectGridGraph 3 n).induce ((B.map σ.toEquiv.toEmbedding : Finset _) : Set _)).Connected ∧
      (embedCells (A.map σ.toEquiv.toEmbedding)).map ((φ.symm.trans e).trans φ).toEquiv.toEmbedding
        = embedCells (B.map σ.toEquiv.toEmbedding) := by
  have hind : ∀ S : Finset (Fin 3 × Fin n), ((rectGridGraph 3 n).induce (S : Set _)).Connected →
      ((rectGridGraph 3 n).induce ((S.map σ.toEquiv.toEmbedding : Finset _) : Set _)).Connected :=
    fun S hS ↦ (SimpleGraph.Iso.connected_iff
      ({ toFun := fun u ↦ ⟨σ u.1, Finset.mem_map_of_mem _ u.2⟩
         invFun := fun v ↦ ⟨σ.symm v.1, Finset.mem_map_equiv.mp v.2⟩
         left_inv := fun u ↦ Subtype.ext (σ.symm_apply_apply u.1)
         right_inv := fun v ↦ Subtype.ext (σ.apply_symm_apply v.1)
         map_rel_iff' := σ.map_rel_iff } :
        (rectGridGraph 3 n).induce (S : Set _) ≃g
          (rectGridGraph 3 n).induce ((S.map σ.toEquiv.toEmbedding : Finset _) : Set _)
      )).mp hS
  have hmap : ∀ S : Finset (Fin 3 × Fin n),
      embedCells (S.map σ.toEquiv.toEmbedding) = (embedCells S).map φ.toEquiv.toEmbedding := by
    intro S; rw [embedCells_def, embedCells_def, Finset.map_map, Finset.map_map]
    congr 1; exact Function.Embedding.ext fun u ↦ (hφ u).symm
  refine ⟨(Finset.disjoint_map _).mpr hdisj, by rw [← Finset.map_union, huniv]; ext u; simp,
    hind A hconnA, hind B hconnB, ?_⟩
  rw [hmap A, hmap B, ← he, Finset.map_map, Finset.map_map]
  congr 1; exact Function.Embedding.ext fun p ↦ by simp

private lemma swap_conj_flipV3 {n : ℕ} {A B : Finset (Fin 3 × Fin n)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 3 n).induce (A : Set _)).Connected)
    (hconnB : ((rectGridGraph 3 n).induce (B : Set _)).Connected)
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (a b s₁ s₂ : ℤ) (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.2 + a, s₂ * p.1 + b))
    (h : ∀ {A' B' : Finset (Fin 3 × Fin n)}, Disjoint A' B' → A' ∪ B' = Finset.univ →
      ((rectGridGraph 3 n).induce (A' : Set _)).Connected →
      ((rectGridGraph 3 n).induce (B' : Set _)).Connected →
      ∀ e' : gridGraphZ2 ≃g gridGraphZ2,
        (embedCells A').map e'.toEquiv.toEmbedding = embedCells B' →
        (∀ p : ℤ × ℤ, e' p = ((-s₁) * p.2 + (2 - a), (-s₂) * p.1 + (2 * s₂ + b))) →
        ∀ i : Fin 3, ∀ j : Fin n, (i, j) ∈ A' ↔ (i.rev, j.rev) ∈ B') :
    ∀ i : Fin 3, ∀ j : Fin n, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  let φ : gridGraphZ2 ≃g gridGraphZ2 := gridReflectXIso.trans (gridTranslateIso (2, 0))
  have hφ : ∀ p : ℤ × ℤ, φ p = (2 - p.1, p.2) := fun p ↦ by ext <;> simp [φ]; omega
  have hφs : ∀ p : ℤ × ℤ, φ.symm p = (2 - p.1, p.2) := fun p ↦ by
    apply φ.injective; rw [φ.apply_symm_apply, hφ]; ext <;> simp
  obtain ⟨hD', hU', hCA', hCB', he'⟩ :=
    swap_conj_iso3 hdisj huniv hconnA hconnB he (rectFlipVIso 3 n) φ fun u ↦ by
      have := u.1.isLt; rw [hφ]; ext; · simp; omega
      · simp
  have hres := h hD' hU' hCA' hCB' ((φ.symm.trans e).trans φ) he' fun p ↦ by
    simp only [RelIso.trans_apply, hφs, hφ, he_eq]; ext <;> dsimp <;> ring
  have hiff : ∀ S : Finset (Fin 3 × Fin n), ∀ x y,
      (x, y) ∈ S.map (rectFlipVIso 3 n).toEquiv.toEmbedding ↔ (x.rev, y) ∈ S := fun S x y ↦ by
    rw [Finset.mem_map_equiv]; rfl
  intro i j; have h0 := hres i.rev j; simp only [hiff, Fin.rev_rev] at h0; exact h0

private lemma swap_n2_canon_s1 {A B : Finset (Fin 3 × Fin 4)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (a b s₂ : ℤ) (hs₂ : s₂ = 1 ∨ s₂ = -1) (he_eq : ∀ p : ℤ × ℤ, e p = (p.2 + a, s₂ * p.1 + b))
    (hJA : (Finset.univ.filter fun j : Fin 4 ↦ 0 ≤ (j : ℤ) + a ∧ (j : ℤ) + a < 3) =
      Finset.univ.filter fun j : Fin 4 ↦ (j : ℕ) < 3)
    (hJB : (Finset.univ.filter fun j' : Fin 4 ↦ ∃ i : Fin 3, s₂ * (i : ℤ) + b = (j' : ℤ)) =
      Finset.univ.filter fun j' : Fin 4 ↦ 1 ≤ (j' : ℕ)) :
    ∀ i : Fin 3, ∀ j : Fin 4, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  have hcol3 : ∀ i : Fin 3, (i, 3) ∈ B := fun i ↦ by
    have hnot : (3 : Fin 4) ∉ Finset.univ.filter
        (fun j : Fin 4 ↦ 0 ≤ (j : ℤ) + a ∧ (j : ℤ) + a < 3) := by
      rw [hJA, Finset.mem_filter]; decide
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
    refine mem_B_of_out3 hdisj huniv he ?_; simp only [he_eq]
    rcases lt_or_ge ((3 : ℤ) + a) 0 with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr (Or.inl (hnot hge))
  have hcol0 : ∀ i : Fin 3, (i, 0) ∈ A := fun i ↦ by
    have hnot : (0 : Fin 4) ∉ Finset.univ.filter
        (fun j' : Fin 4 ↦ ∃ i : Fin 3, s₂ * (i : ℤ) + b = j') := by
      rw [hJB, Finset.mem_filter]; decide
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hnot
    refine mem_A_of_pre_out3 hdisj huniv he (p := (s₂ * (0 - b), (i : ℤ) - a))
      (by rcases hs₂ with rfl | rfl <;> ext <;> simp [he_eq]) ?_
    rcases lt_or_ge (s₂ * (0 - b)) 0 with hlt | hge
    · exact Or.inl hlt
    · refine Or.inr (Or.inl (by_contra fun hlt3 ↦ ?_))
      exact hnot ⟨(s₂ * (0 - b)).toNat, by omega⟩
        (by rcases hs₂ with rfl | rfl <;> dsimp <;> omega)
  have ha0 : a = 0 := by
    have h0 := (Finset.ext_iff.mp hJA 0).mpr (by decide)
    have h2 := (Finset.ext_iff.mp hJA 2).mpr (by decide)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h2
    change 0 ≤ (0 : ℤ) + a ∧ _ at h0; change _ ∧ (2 : ℤ) + a < 3 at h2; omega
  have hb_eq : (s₂ = 1 ∧ b = 1) ∨ (s₂ = -1 ∧ b = 3) := by
    have h1 := (Finset.ext_iff.mp hJB 1).mpr (by decide)
    have h3 := (Finset.ext_iff.mp hJB 3).mpr (by decide)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h3
    change ∃ i : Fin 3, s₂ * (i : ℤ) + b = 1 at h1
    change ∃ i : Fin 3, s₂ * (i : ℤ) + b = 3 at h3
    obtain ⟨i1, hi1⟩ := h1; obtain ⟨i3, hi3⟩ := h3
    have := i1.isLt; have := i3.isLt
    rcases hs₂ with rfl | rfl <;> [left; right] <;> exact ⟨rfl, by omega⟩
  have hnotA : ∀ u ∈ B, u ∉ A := fun u hu ha ↦ Finset.disjoint_left.mp hdisj ha hu
  have hnotB : ∀ u ∈ A, u ∉ B := fun u ha hu ↦ Finset.disjoint_left.mp hdisj ha hu
  subst ha0; rcases hb_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h01 : (0, 1) ∈ B := (mem_A_iff_mem_B_of_eq_grid he (by simp [he_eq])).mp (hcol0 0)
    have h02 : (0, 2) ∈ B := (mem_A_iff_mem_B_of_eq_grid he (by simp [he_eq])).mp (hcol0 1)
    have h21 : (2, 1) ∈ A := (mem_A_iff_mem_B_of_eq_grid he (by simp [he_eq])).mpr (hcol3 1)
    have h22 : (2, 2) ∈ A := (mem_A_iff_mem_B_of_eq_grid he (by simp [he_eq])).mpr (hcol3 2)
    have h12 : (1, 2) ∈ B := (not_mem_A_iff_mem_B_grid hdisj huniv (1, 2)).mp fun h ↦
      hnotB _ h22 ((mem_A_iff_mem_B_of_eq_grid he
        (u := (1, 2)) (v := (2, 2)) (by simp [he_eq])).mp h)
    have h11 : (1, 1) ∈ A := (not_mem_B_iff_mem_A_grid hdisj huniv (1, 1)).mp fun h ↦
      hnotA _ h01 ((mem_A_iff_mem_B_of_eq_grid he
        (u := (0, 1)) (v := (1, 1)) (by simp [he_eq])).mpr h)
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [hcol0, hcol3, h01, h02, h21, h22, h12, h11, hnotA, hnotB]
  · exact False.elim <| Finset.disjoint_left.mp hdisj
      ((mem_A_iff_mem_B_of_eq_grid he (u := (0, 1)) (v := (1, 3)) (by simp [he_eq])).mpr (hcol3 1))
      ((mem_A_iff_mem_B_of_eq_grid he (u := (2, 0)) (v := (0, 1)) (by simp [he_eq])).mp (hcol0 2))

private lemma swap_n2_canon {A B : Finset (Fin 3 × Fin 4)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 3 4).induce (A : Set _)).Connected)
    (hconnB : ((rectGridGraph 3 4).induce (B : Set _)).Connected)
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (a b s₁ s₂ : ℤ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.2 + a, s₂ * p.1 + b))
    (h1 : (Finset.univ.filter fun j : Fin 4 ↦ 0 ≤ s₁ * (j : ℤ) + a ∧ s₁ * (j : ℤ) + a < 3) =
      Finset.univ.filter fun j : Fin 4 ↦ (j : ℕ) < 3)
    (h2 : (Finset.univ.filter fun j' : Fin 4 ↦ ∃ i : Fin 3, s₂ * (i : ℤ) + b = (j' : ℤ)) =
      Finset.univ.filter fun j' : Fin 4 ↦ 1 ≤ (j' : ℕ)) :
    ∀ i : Fin 3, ∀ j : Fin 4, (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  rcases hs₁ with rfl | rfl
  · simp only [one_mul] at he_eq h1
    exact swap_n2_canon_s1 hdisj huniv he a b s₂ hs₂ he_eq h1 h2
  · refine swap_conj_flipV3 hdisj huniv hconnA hconnB he a b (-1) s₂ he_eq
      fun hD' hU' _ _ e' he'' heq'' ↦ swap_n2_canon_s1 hD' hU' he'' _ _ (-s₂)
        (hs₂.elim (fun h ↦ Or.inr (by omega)) (fun h ↦ Or.inl (by omega)))
        (fun p ↦ by simpa using heq'' p)
        (by rw [← h1]; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (by rw [← h2]; ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, by
                rw [Fin.val_rev]; have := i.isLt; rcases hs₂ with rfl | rfl <;> omega⟩,
              fun ⟨i, hi⟩ ↦ ⟨i.rev, by
                rw [Fin.val_rev]; have := i.isLt; rcases hs₂ with rfl | rfl <;> omega⟩⟩)

private lemma swap_n1_row02 {X Y : Finset (Fin 3 × Fin 2)}
    (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ) (hcardX : #X = 3)
    (h0 : ∀ j : Fin 2, (0, j) ∈ X) (h2 : ∀ j : Fin 2, (2, j) ∈ Y) :
    ∀ i : Fin 3, ∀ j : Fin 2, (i, j) ∈ X ↔ (i.rev, j.rev) ∈ Y := by
  have h10 : (1, 0) ∈ X ↔ (1, 1) ∈ Y := by
    rw [← not_mem_A_iff_mem_B_grid hdisj huniv (1, 1)]
    refine ⟨fun h10 h11 ↦ ?_, fun h11 ↦ by_contra fun h10 ↦ ?_⟩
    · have hsub : ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (Fin 3 × Fin 2)) ⊆ X := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> simp [h0, h10, h11]
      have hcard := Finset.card_le_card hsub; rw [hcardX] at hcard
      exact absurd hcard (by decide)
    · have hsub : X ⊆ ({(0, 0), (0, 1)} : Finset (Fin 3 × Fin 2)) := fun ⟨ui, uj⟩ hu ↦ by
        fin_cases ui <;> fin_cases uj
        · exact by simp
        · exact by simp
        · exact absurd hu h10
        · exact absurd hu h11
        · exact absurd hu (Finset.disjoint_right.mp hdisj (h2 0))
        · exact absurd hu (Finset.disjoint_right.mp hdisj (h2 1))
      have hcard := Finset.card_le_card hsub; rw [hcardX] at hcard
      exact absurd hcard (by decide)
  intro i j; fin_cases i <;> fin_cases j
  · exact iff_of_true (h0 0) (h2 1)
  · exact iff_of_true (h0 1) (h2 0)
  · exact h10
  · exact (not_mem_B_iff_mem_A_grid hdisj huniv (1, 1)).symm.trans
      ((not_congr h10.symm).trans (not_mem_A_iff_mem_B_grid hdisj huniv (1, 0)))
  · have h20 : (2, 0) ∉ X := Finset.disjoint_right.mp hdisj (h2 0)
    have h01 : (0, 1) ∉ Y := Finset.disjoint_left.mp hdisj (h0 1)
    exact iff_of_false h20 h01
  · have h21 : (2, 1) ∉ X := Finset.disjoint_right.mp hdisj (h2 1)
    have h00 : (0, 0) ∉ Y := Finset.disjoint_left.mp hdisj (h0 0)
    exact iff_of_false h21 h00

private lemma swap_case3 {n : ℕ} (hn : 0 < n) {A B : Finset (Fin 3 × Fin (2 * n))}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hconnA : ((rectGridGraph 3 (2 * n)).induce (A : Set _)).Connected)
    (hconnB : ((rectGridGraph 3 (2 * n)).induce (B : Set _)).Connected)
    {e : gridGraphZ2 ≃g gridGraphZ2}
    (he : (embedCells A).map e.toEquiv.toEmbedding = embedCells B)
    (a b s₁ s₂ : ℤ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (he_eq : ∀ p : ℤ × ℤ, e p = (s₁ * p.2 + a, s₂ * p.1 + b)) :
    ∀ i : Fin 3, ∀ j : Fin (2 * n), (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
  obtain ⟨hcardA, hcardB⟩ := card_eq_three_n hdisj huniv he
  let I_A : Finset (Fin 3) :=
    Finset.univ.filter fun i ↦ 0 ≤ s₂ * (i : ℤ) + b ∧ s₂ * (i : ℤ) + b < 2 * n
  let J_A : Finset (Fin (2 * n)) :=
    Finset.univ.filter fun j ↦ 0 ≤ s₁ * (j : ℤ) + a ∧ s₁ * (j : ℤ) + a < 3
  let I_B : Finset (Fin 3) := Finset.univ.filter fun i' ↦ ∃ j : Fin (2 * n), s₁ * (j : ℤ) + a = i'
  let J_B : Finset (Fin (2 * n)) := Finset.univ.filter fun j' ↦ ∃ i : Fin 3, s₂ * (i : ℤ) + b = j'
  have hA_sub : A ⊆ I_A ×ˢ J_A := fun ⟨i, j⟩ hij ↦ by
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have := i.isLt; have := j.isLt
    refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩ <;>
    · by_contra hnot; exact Finset.disjoint_left.mp hdisj hij (mem_B_of_out3 hdisj huniv he (by
        simp only [he_eq]; dsimp only at *
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> omega))
  have hB_sub : B ⊆ I_B ×ˢ J_B := fun ⟨i', j'⟩ hij ↦ by
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have := i'.isLt; have := j'.isLt
    refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩ <;>
    · by_contra hnot
      have hp_eq : e (s₂ * ((j' : ℤ) - b), s₁ * ((i' : ℤ) - a)) = ((i' : ℤ), (j' : ℤ)) := by
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> ext <;> simp [he_eq]
      have hout : s₂ * ((j' : ℤ) - b) < 0 ∨ 3 ≤ s₂ * ((j' : ℤ) - b) ∨
          s₁ * ((i' : ℤ) - a) < 0 ∨ (2 * n : ℤ) ≤ s₁ * ((i' : ℤ) - a) := by
        by_contra hok; push Not at hok; apply hnot
        first
        | exact ⟨⟨(s₁ * ((i' : ℤ) - a)).toNat, by have := Int.toNat_of_nonneg hok.2.2.1; omega⟩,
            by have := Int.toNat_of_nonneg hok.2.2.1; dsimp; rcases hs₁ with rfl | rfl <;> omega⟩
        | exact ⟨⟨(s₂ * ((j' : ℤ) - b)).toNat, by have := Int.toNat_of_nonneg hok.1; omega⟩,
            by have := Int.toNat_of_nonneg hok.1; dsimp; rcases hs₂ with rfl | rfl <;> omega⟩
      exact Finset.disjoint_left.mp hdisj (mem_A_of_pre_out3 hdisj huniv he hp_eq hout) hij
  have hAB_cov : I_A ×ˢ J_A ∪ I_B ×ˢ J_B = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u ↦
    (Finset.mem_union.mp (huniv ▸ Finset.mem_univ u)).elim
      (fun h ↦ Finset.mem_union_left _ (hA_sub h)) (fun h ↦ Finset.mem_union_right _ (hB_sub h))
  have hIA_JB : #I_A = #J_B := card_affine_eq_image3 b s₂ hs₂
  have hJA_IB : #J_A = #I_B := card_affine_eq_image3 a s₁ hs₁
  have hIA_le : #I_A ≤ 3 := (Finset.card_filter_le _ _).trans (by simp)
  have hIB_le : #I_B ≤ 3 := (Finset.card_filter_le _ _).trans (by simp)
  have hJA_le : #J_A ≤ 2 * n := (Finset.card_filter_le _ _).trans (by simp)
  have hJB_le : #J_B ≤ 2 * n := (Finset.card_filter_le _ _).trans (by simp)
  have h3n_le : 3 * n ≤ #I_A * #I_B := calc
    3 * n = #A := hcardA.symm
    _ ≤ #(I_A ×ˢ J_A) := Finset.card_le_card hA_sub
    _ = #I_A * #I_B := by rw [Finset.card_product, hJA_IB]
  have hmax : #I_A * #I_B ≤ 9 := Nat.mul_le_mul hIA_le hIB_le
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
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
  · have hIA2 : #I_A = 2 := by have := hIA_JB ▸ hJB_le; have := hJA_IB ▸ hJA_le; nlinarith
    have hIB2 : #I_B = 2 := by have := hIA_JB ▸ hJB_le; have := hJA_IB ▸ hJA_le; nlinarith
    have hJA_eq : J_A = Finset.univ := Finset.eq_univ_of_card J_A (by rw [hJA_IB, hIB2]; simp)
    have hJB_eq : J_B = Finset.univ := Finset.eq_univ_of_card J_B (by rw [← hIA_JB, hIA2]; simp)
    have hI_cov : I_A ∪ I_B = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦
      (Finset.mem_union.mp (hAB_cov ▸ Finset.mem_univ (i, 0))).elim
        (fun h ↦ Finset.mem_union_left _ (Finset.mem_product.mp h).1)
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_product.mp h).1)
    rcases convex_cover_dichotomy3 (m := 3) (k := 2) (by decide) (by decide) I_A I_B
      (convex_affine_filter3 b s₂) (convex_affine_image_filter3 a s₁ hs₁)
      hIA2 hIB2 hI_cov with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · refine swap_n1_row02 hdisj huniv hcardA (fun j ↦ ?_) (fun j ↦ ?_)
      · exact (not_mem_B_iff_mem_A_grid hdisj huniv (0, j)).mp fun hB ↦ by
          have := (Finset.mem_product.mp (hB_sub hB)).1; rw [h2, Finset.mem_filter] at this
          dsimp at this; omega
      · exact (not_mem_A_iff_mem_B_grid hdisj huniv (2, j)).mp fun hA ↦ by
          have := (Finset.mem_product.mp (hA_sub hA)).1; rw [h1, Finset.mem_filter] at this
          dsimp at this; omega
    · have hres := swap_n1_row02 hdisj.symm (Finset.union_comm A B ▸ huniv) hcardB
        (fun j ↦ (not_mem_B_iff_mem_A_grid hdisj.symm (Finset.union_comm A B ▸ huniv) (0, j)).mp
          fun hA ↦ by
            have := (Finset.mem_product.mp (hA_sub hA)).1; rw [h1, Finset.mem_filter] at this
            dsimp at this; omega)
        (fun j ↦ (not_mem_A_iff_mem_B_grid hdisj.symm (Finset.union_comm A B ▸ huniv) (2, j)).mp
          fun hB ↦ by
            have := (Finset.mem_product.mp (hB_sub hB)).1; rw [h2, Finset.mem_filter] at this
            dsimp at this; omega)
      intro i j; simpa using (hres i.rev j.rev).symm
  · have hIA3 : #I_A = 3 := by
      have : J_B ≠ Finset.univ := fun h ↦ by
        have := congrArg Finset.card h; rw [Finset.card_univ, Fintype.card_fin] at this; omega
      simpa using congrArg Finset.card (h_cov_pair.1.resolve_right this)
    have hIB3 : #I_B = 3 := by
      have : J_A ≠ Finset.univ := fun h ↦ by
        have := congrArg Finset.card h; rw [Finset.card_univ, Fintype.card_fin] at this; omega
      simpa using congrArg Finset.card (h_cov_pair.2.resolve_right this)
    have hJA3 : #J_A = 3 := hJA_IB.trans hIB3
    have hJB3 : #J_B = 3 := hIA_JB.symm.trans hIA3
    have hJ_cov : J_A ∪ J_B = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦
      (Finset.mem_union.mp (hAB_cov ▸ Finset.mem_univ (0, j))).elim
        (fun h ↦ Finset.mem_union_left _ (Finset.mem_product.mp h).2)
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_product.mp h).2)
    rcases convex_cover_dichotomy3 (m := 4) (k := 3) (by decide) (by decide) J_A J_B
      (convex_affine_filter3 a s₁) (convex_affine_image_filter3 b s₂ hs₂)
      hJA3 hJB3 hJ_cov with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact swap_n2_canon hdisj huniv hconnA hconnB he a b s₁ s₂ hs₁ hs₂ he_eq h1 h2
    · have hres := swap_n2_canon hdisj.symm (Finset.union_comm A B ▸ huniv) hconnB hconnA
        (map_symm_embedCells_grid he) (-s₂ * b) (-s₁ * a) s₂ s₁ hs₂ hs₁ he_symm
        ((swap_symm_filter_bounds3 b s₂ hs₂ _).mp h2.symm)
        ((swap_symm_filter_image3 a s₁ hs₁ _).mp h1.symm)
      intro i j; simpa using (hres i.rev j.rev).symm
  · have hIA3 : #I_A = 3 := by nlinarith
    have hIB3 : #I_B = 3 := by nlinarith
    have hJA3 : #J_A = 3 := hJA_IB.trans hIB3
    have hJB3 : #J_B = 3 := hIA_JB.symm.trans hIA3
    have hJ_cov : J_A ∪ J_B = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦
      (Finset.mem_union.mp (hAB_cov ▸ Finset.mem_univ (0, j))).elim
        (fun h ↦ Finset.mem_union_left _ (Finset.mem_product.mp h).2)
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_product.mp h).2)
    have hA_eq : A = (Finset.univ : Finset (Fin 3)) ×ˢ J_A :=
      Finset.eq_of_subset_of_card_le
        (hA_sub.trans (Finset.product_subset_product_left (Finset.subset_univ _)))
        (by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hJA3, hcardA])
    have hB_eq : B = (Finset.univ : Finset (Fin 3)) ×ˢ J_B :=
      Finset.eq_of_subset_of_card_le
        (hB_sub.trans (Finset.product_subset_product_left (Finset.subset_univ _)))
        (by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hJB3, hcardB])
    intro i j
    rcases convex_cover_dichotomy3 (m := 6) (k := 3) (by decide) (by decide) J_A J_B
      (convex_affine_filter3 a s₁) (convex_affine_image_filter3 b s₂ hs₂)
      hJA3 hJB3 hJ_cov with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · rw [hA_eq, hB_eq, h1, h2]; simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter,
        true_and, Fin.val_rev]; have := j.isLt; omega
    · rw [hA_eq, hB_eq, h1, h2]; simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter,
        true_and, Fin.val_rev]; have := j.isLt; omega

/-- No $3 \times (2k + 1)$ grid admits a congruent connected partition, since $3(2k + 1)$ is odd. -/
theorem not_isCongruentGridCut_three_odd {k : ℕ}
    {P : Sym2 (Finset (Fin 3 × Fin (2 * k + 1)))} :
    ¬ IsCongruentGridCut 3 (2 * k + 1) P := by
  intro hP; rw [isCongruentGridCut_def] at hP
  obtain ⟨A, B, _, hdisj, huniv, _, _, hcong⟩ := hP
  have hcard : #A = #B := card_eq_of_areCongruentPieces hcong
  have hsum : #A + #B = 3 * (2 * k + 1) := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  omega

/-- For every odd width $2k + 1$, there are $0$ congruent cuts of $3 \times (2k + 1)$. -/
theorem congruentCutCount_three_odd (k : ℕ) : congruentCutCount 3 (2 * k + 1) = 0 := by
  rw [congruentCutCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP; exact not_isCongruentGridCut_three_odd (mem_congruentGridCuts.mp hP)

/-- For every odd width $2k + 1$, `rectSymCongruentCutCount 3 (2 * k + 1) = 0`. -/
theorem rectSymCongruentCutCount_three_odd (k : ℕ) :
    rectSymCongruentCutCount 3 (2 * k + 1) = 0 := by
  rw [rectSymCongruentCutCount_def]
  have hem : IsEmpty (Quotient (rectSymSetoid 3 (2 * k + 1))) :=
    ⟨fun q ↦ Quotient.inductionOn q fun P ↦
      not_isCongruentGridCut_three_odd (mem_congruentGridCuts.mp P.2)⟩
  exact @Nat.card_of_isEmpty _ hem

/-- For every odd width $2k + 1$, `gridAutCongruentCutCount 3 (2 * k + 1) = 0`. -/
theorem gridAutCongruentCutCount_three_odd (k : ℕ) :
    gridAutCongruentCutCount 3 (2 * k + 1) = 0 := by
  rw [gridAutCongruentCutCount_def]
  have hem : IsEmpty (Quotient (gridAutSetoid 3 (2 * k + 1))) :=
    ⟨fun q ↦ Quotient.inductionOn q fun P ↦
      not_isCongruentGridCut_three_odd (mem_congruentGridCuts.mp P.2)⟩
  exact @Nat.card_of_isEmpty _ hem

/-- A partition $P$ of the $3 \times 2n$ grid is a connected congruent grid cut if and only if
it arises from the $0$- and $1$-cells of a $3 \times 2n$ Graham matrix. -/
theorem isCongruentGridCut_three_even_iff_exists_grahamMatrix {n : ℕ}
    {P : Sym2 (Finset (Fin 3 × Fin (2 * n)))} :
    IsCongruentGridCut 3 (2 * n) P ↔
      ∃ M : Matrix (Fin 3) (Fin (2 * n)) (Fin 2),
        IsGrahamMatrix M ∧ s(zeroCells M, oneCells M) = P := by
  constructor
  · intro hP; rw [isCongruentGridCut_def] at hP
    obtain ⟨A, B, rfl, hdisj, huniv, hconnA, hconnB, hcong⟩ := hP
    rw [areCongruentPieces_iff] at hcong; obtain ⟨e, he⟩ := hcong
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨⟨u, _⟩⟩ := hconnA.nonempty; exact Fin.elim0 u.2
    have hcs_AB : ∀ i : Fin 3, ∀ j : Fin (2 * n), (i, j) ∈ A ↔ (i.rev, j.rev) ∈ B := by
      obtain ⟨a, b, s₁, s₂, hs₁, hs₂, he_ns | he_sw⟩ := gridGraphZ2_iso_classification e
      · exact nonSwap_case3 hn hdisj huniv hconnA hconnB he a b s₁ s₂ hs₁ hs₂ he_ns
      · exact swap_case3 hn hdisj huniv hconnA hconnB he a b s₁ s₂ hs₁ hs₂ he_sw
    let M : Matrix (Fin 3) (Fin (2 * n)) (Fin 2) :=
      Matrix.of fun i j ↦ if (i, j) ∈ A then 0 else 1
    have hZ : zeroCells M = A := by
      ext ⟨i, j⟩; simp only [mem_zeroCells, M, Matrix.of_apply]; split_ifs with h <;> simp [h]
    have hO : oneCells M = B := by
      ext ⟨i, j⟩; simp only [mem_oneCells, M, Matrix.of_apply]
      rw [← not_mem_A_iff_mem_B_grid hdisj huniv (i, j)]; split_ifs with h <;> simp [h]
    have hcs_M : IsComplementSymmetric M := by
      rw [isComplementSymmetric_def]; intro i j; simp only [M, Matrix.of_apply]
      have hij := hcs_AB i j; rw [← not_mem_A_iff_mem_B_grid hdisj huniv (i.rev, j.rev)] at hij
      split_ifs with h1 h2 <;> simp_all
    refine ⟨M, ?_, by rw [hZ, hO]⟩
    rw [isGrahamMatrix_def]; exact ⟨hcs_M, hZ ▸ hconnA, hO ▸ hconnB⟩
  · rintro ⟨M, hM, rfl⟩; exact hM.isCongruentGridCut

/-- For every $n$, `congruentGridCuts 3 (2 * n) = grahamCuts 3 (2 * n)`. -/
theorem congruentGridCuts_three_even_eq_grahamCuts (n : ℕ) :
    congruentGridCuts 3 (2 * n) = grahamCuts 3 (2 * n) := by
  ext P
  rw [mem_congruentGridCuts, mem_grahamCuts, isCongruentGridCut_three_even_iff_exists_grahamMatrix]
  simp only [grahamCut_def]

/-- For every $n$, `congruentCutCount 3 (2 * n) = grahamCutCount 3 (2 * n)`. -/
theorem congruentCutCount_three_even_eq_grahamCutCount (n : ℕ) :
    congruentCutCount 3 (2 * n) = grahamCutCount 3 (2 * n) := by
  rw [congruentCutCount_def, grahamCutCount_def, congruentGridCuts_three_even_eq_grahamCuts]

/-- For every $m$, full grid automorphism equivalence of $3 \times m$ congruent cuts coincides with
rectangle dihedral equivalence: `gridAutCongruentCutCount 3 m = rectSymCongruentCutCount 3 m`. -/
theorem gridAutCongruentCutCount_three_eq_rectSymCongruentCutCount (m : ℕ) :
    gridAutCongruentCutCount 3 m = rectSymCongruentCutCount 3 m := by
  rcases eq_or_ne m 3 with rfl | hm3
  · exact (gridAutCongruentCutCount_three_odd 1).trans (rectSymCongruentCutCount_three_odd 1).symm
  · rw [gridAutCongruentCutCount_def, rectSymCongruentCutCount_def]
    have hrel : gridAutSetoid 3 m = rectSymSetoid 3 m := by
      ext P₁ P₂; refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm0
        · exact absurd (mem_congruentGridCuts.mp P₁.2) fun hP ↦ by
            rw [isCongruentGridCut_def] at hP
            obtain ⟨_, _, _, _, _, hconnA, _, _⟩ := hP
            obtain ⟨⟨u, _⟩⟩ := hconnA.nonempty; exact Fin.elim0 u.2
        · rcases rectGridGraph_aut_classification_of_ne (by decide) hm0 hm3.symm σ with
            rfl | rfl | rfl | rfl
          · exact Or.inl (by simpa using hσ.symm)
          · exact Or.inr (Or.inl hσ.symm)
          · exact Or.inr (Or.inr (Or.inl hσ.symm))
          · exact Or.inr (Or.inr (Or.inr hσ.symm))
      · rcases h with h | h | h | h
        · exact ⟨RelIso.refl _, by simpa using h.symm⟩
        · exact ⟨rectFlipHIso 3 m, h.symm⟩
        · exact ⟨rectFlipVIso 3 m, h.symm⟩
        · exact ⟨rectRot180Iso 3 m, h.symm⟩
    rw [hrel]

end ThreeRowCongruentCutReduction

end Papers.arxiv_2510_16153
