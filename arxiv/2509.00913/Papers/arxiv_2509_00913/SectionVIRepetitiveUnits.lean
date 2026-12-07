module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Shetty, Supriyo Dutta, Palak Chawla,
   Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, V. S. Prasannaa, "Do quantum linear
   solvers offer advantage for networks-based system of linear equations?", arXiv:2509.00913
   (v4), https://arxiv.org/abs/2509.00913. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00913.SectionVIConjecture

/-!
# Section VI Illustrations: Repetitive-Unit Networks, Harary Graphs, and Trees

This module formalizes the remaining Section VI (`main.tex:888`, Fig. S.13) repetitive-unit
network illustrations of Shetty et al., *"Do quantum linear solvers offer advantage for
networks-based system of linear equations?"* (`arXiv:2509.00913v4`), under standard Lean axioms:

* `Papers.arxiv_2509_00913.harary3Graph_slowDegree_not_edgeSpawning`,
  `Papers.arxiv_2509_00913.hararyEdgeGraph_slowDegree_not_edgeSpawning`:
  Harary families $H_{3, n}$ and $H_{n+1, n}$ exhibit `HasSlowDegreeGrowth` and violate
  `HasEdgeSpawning`.
* `Papers.arxiv_2509_00913.ladderGraph_slowDegree_not_edgeSpawning`,
  `Papers.arxiv_2509_00913.circularLadderGraph_slowDegree_not_edgeSpawning`,
  `Papers.arxiv_2509_00913.ringOfCliques_slowDegree_not_edgeSpawning`:
  1D ladders, circular ladders, and rings of cliques exhibit `HasSlowDegreeGrowth` and violate
  `HasEdgeSpawning`.
* `Papers.arxiv_2509_00913.balancedBinaryTree_slowDegree_not_edgeSpawning`,
  `Papers.arxiv_2509_00913.balancedTernaryTree_slowDegree_not_edgeSpawning`,
  `Papers.arxiv_2509_00913.binomialTree_slowDegree_not_edgeSpawning`:
  balanced binary/ternary trees and binomial trees $B_n$ exhibit `HasSlowDegreeGrowth` and violate
  `HasEdgeSpawning`.

## Source correspondence

* Section VI (`main.tex:888`), Conjecture 1, and Figure S.13.
-/

public section

open scoped Matrix
open Filter SimpleGraph

namespace Papers.arxiv_2509_00913

/-! ### 1. Harary Families (`harary3Graph`, `hararyEdgeGraph`) -/

section HararyEdgeSpawning

private lemma card_fin_Ico_loc (n a b : ℕ) (ha : a ≤ b) (hb : b ≤ n) :
    (Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b).card = b - a := by
  rw [← Fintype.card_fin (b - a), ← Finset.card_univ]; symm
  exact Finset.card_bij (fun i _ ↦ ⟨a + i.val, by omega⟩)
    (fun i _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
    (fun x hx ↦ ⟨⟨x.val - a, by have := (Finset.mem_filter.mp hx).2; omega⟩,
      Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)

private lemma card_fin_Icc_loc (n a b : ℕ) (ha : a ≤ b + 1) (hb : b < n) :
    (Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val ≤ b).card = b + 1 - a := by
  rw [← Fintype.card_fin (b + 1 - a), ← Finset.card_univ]; symm
  exact Finset.card_bij (fun i _ ↦ ⟨a + i.val, by omega⟩)
    (fun i _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
    (fun x hx ↦ ⟨⟨x.val - a, by have := (Finset.mem_filter.mp hx).2; omega⟩,
      Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)

private lemma cycleGraph_adj_iff_val_s6 {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔ (u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val := by
  rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub]
  have h1 (a b : Fin n) : (n - b.val + a.val) % n = 1 ↔ (b.val + 1) % n = a.val := by
    have ha := a.isLt; have hb := b.isLt; by_cases hlt : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; by_cases hle : b.val ≤ a.val
      · rw [show n - b.val + a.val = (a.val - b.val) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show b.val + 1 = n by omega, Nat.mod_self]; by_cases ha1 : 1 + a.val < n
      · rw [show n - b.val + a.val = 1 + a.val by omega, Nat.mod_eq_of_lt ha1]; omega
      · rw [show n - b.val + a.val = n by omega, Nat.mod_self]; omega
  exact (or_congr (h1 u v) (h1 v u)).trans or_comm

private lemma one_div_mul_le_cast_of_mul_le {a b c : ℕ} (hc : 0 < c) (h : a ≤ c * b) :
    (1 / (c : ℝ)) * (a : ℝ) ≤ (b : ℝ) := by
  have hR : (a : ℝ) ≤ (c : ℝ) * (b : ℝ) := by exact_mod_cast h
  rw [one_div_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hc)]
  linarith

/-- **Section VI (`harary3Graph`, `main.tex:888`)**: exhibits slow degree growth (`d_max ≤ 4`)
and violates edge spawning (`|∂S| ≤ 16`). -/
theorem harary3Graph_slowDegree_not_edgeSpawning :
    HasSlowDegreeGrowth (fun n ↦ harary3Graph (n + 5)) ∧
      ¬ HasEdgeSpawning (fun n ↦ harary3Graph (n + 5)) := by
  refine ⟨hasSlowDegreeGrowth_of_le_const _ 4 (Eventually.of_forall fun n ↦
      (harary3Graph_structure (by omega : 5 ≤ n + 5)).2.1), ?_⟩
  let S : ∀ n : ℕ, Finset (Fin (n + 5)) := fun n ↦
    let N := n + 5
    let m := N / 2
    let q := m / 2
    if N % 2 = 0 then
      Finset.univ.filter fun x : Fin N ↦ x.val < q ∨ (m ≤ x.val ∧ x.val < m + q)
    else
      Finset.univ.filter fun x : Fin N ↦
        (1 ≤ x.val ∧ x.val ≤ q) ∨ (m + 2 ≤ x.val ∧ x.val ≤ m + 1 + q)
  have hS_card : ∀ n, 11 ≤ n → (S n).card = 2 * ((n + 5) / 2 / 2) := fun n hn ↦ by
    by_cases hev : (n + 5) % 2 = 0
    · have hS : S n = (Finset.univ.filter fun x : Fin (n + 5) ↦
            0 ≤ x.val ∧ x.val < (n + 5) / 2 / 2) ∪
          (Finset.univ.filter fun x : Fin (n + 5) ↦
            (n + 5) / 2 ≤ x.val ∧ x.val < (n + 5) / 2 + (n + 5) / 2 / 2) := by
        ext x; simp [S, hev]
      rw [hS, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega),
        card_fin_Ico_loc (n + 5) 0 ((n + 5) / 2 / 2) (by omega) (by omega),
        card_fin_Ico_loc (n + 5) ((n + 5) / 2) ((n + 5) / 2 + (n + 5) / 2 / 2)
          (by omega) (by omega)]
      omega
    · have hS : S n = (Finset.univ.filter fun x : Fin (n + 5) ↦
            1 ≤ x.val ∧ x.val ≤ (n + 5) / 2 / 2) ∪
          (Finset.univ.filter fun x : Fin (n + 5) ↦
            (n + 5) / 2 + 2 ≤ x.val ∧ x.val ≤ (n + 5) / 2 + 1 + (n + 5) / 2 / 2) := by
        ext x; simp [S, hev]
      rw [hS, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega),
        card_fin_Icc_loc (n + 5) 1 ((n + 5) / 2 / 2) (by omega) (by omega),
        card_fin_Icc_loc (n + 5) ((n + 5) / 2 + 2) ((n + 5) / 2 + 1 + (n + 5) / 2 / 2)
          (by omega) (by omega)]
      omega
  refine not_hasEdgeSpawning_of_sublinear_cut (fun n ↦ harary3Graph (n + 5)) ?_
    (by norm_num : (0 : ℝ) < 1 / 4) (C := (16 : ℝ)) (by norm_num : (0 : ℝ) < 1) S ?_ ?_ ?_
  · simp_rw [Fintype.card_fin]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 5)
  · filter_upwards [eventually_ge_atTop 11] with n hn
    rw [Fintype.card_fin, hS_card n hn]
    simpa using one_div_mul_le_cast_of_mul_le (c := 4) (by decide)
      (by omega : n + 5 ≤ 4 * (2 * ((n + 5) / 2 / 2)))
  · filter_upwards [eventually_ge_atTop 11] with n hn
    have hadd := Finset.card_add_card_compl (S n)
    rw [Fintype.card_fin, hS_card n hn] at hadd
    rw [Fintype.card_fin]
    simpa using one_div_mul_le_cast_of_mul_le (c := 4) (by decide)
      (by omega : n + 5 ≤ 4 * (S n)ᶜ.card)
  · filter_upwards [eventually_ge_atTop 11] with n hn
    let B : Finset (Fin (n + 5)) :=
      if (n + 5) % 2 = 0 then
        {⟨0, by omega⟩, ⟨(n + 5) / 2 / 2 - 1, by omega⟩,
         ⟨(n + 5) / 2, by omega⟩, ⟨(n + 5) / 2 + (n + 5) / 2 / 2 - 1, by omega⟩}
      else
        {⟨1, by omega⟩, ⟨(n + 5) / 2 / 2, by omega⟩,
         ⟨(n + 5) / 2 + 2, by omega⟩, ⟨(n + 5) / 2 + 1 + (n + 5) / 2 / 2, by omega⟩}
    have hB_sub : B ⊆ S n := by
      intro u hu; by_cases hev : (n + 5) % 2 = 0
      · simp only [B, hev, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [S, hev, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hu with rfl | rfl | rfl | rfl <;> simp only [] <;> omega
      · have hq4 : 4 ≤ (n + 5) / 2 / 2 := by omega
        simp only [B, hev, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [S, hev, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hu with rfl | rfl | rfl | rfl <;> simp only [] <;> omega
    have hB_card : B.card ≤ 4 := by
      by_cases hev : (n + 5) % 2 = 0 <;>
        simp only [B, hev, ↓reduceIte] <;>
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (by simp)))))
    have hcross : ∀ u ∈ S n, ∀ v ∉ S n, (harary3Graph (n + 5)).Adj u v → u ∈ B := by
      intro u hu v hv hadj
      rw [harary3Graph_adj] at hadj
      by_cases hev : (n + 5) % 2 = 0
      · simp only [S, hev, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        simp only [B, hev, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        rcases hadj.2 with hcyc | hch
        · rw [cycleGraph_adj_iff_val_s6 (by omega)] at hcyc
          rcases hcyc with h1 | h1
          · have hu_lt := u.isLt; have hv_lt := v.isLt
            by_cases hwrap : u.val + 1 = n + 5
            · rw [hwrap, Nat.mod_self] at h1; exfalso; apply hv; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
          · have hu_lt := u.isLt; have hv_lt := v.isLt
            by_cases hwrap : v.val + 1 = n + 5
            · rw [hwrap, Nat.mod_self] at h1; left; exact h1.symm
            · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h] at hch
          exfalso; apply hv
          rcases hu with h1 | ⟨h1, h2⟩
          · rw [hch, Nat.mod_eq_of_lt (by omega)]; right; omega
          · rw [hch, show u.val + (n + 5) / 2 = (u.val - (n + 5) / 2) + (n + 5) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; left; omega
      · simp only [S, hev, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        simp only [B, hev, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        rcases hadj.2 with hcyc | hch
        · rw [cycleGraph_adj_iff_val_s6 (by omega)] at hcyc
          rcases hcyc with h1 | h1
          · have hu_lt := u.isLt; have hv_lt := v.isLt
            rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
          · have hu_lt := u.isLt; have hv_lt := v.isLt
            by_cases hwrap : v.val + 1 = n + 5
            · rw [hwrap, Nat.mod_self] at h1; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev] at hch
          exfalso
          rcases hch with ⟨h0, _⟩ | ⟨h0, h1⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · omega
          · omega
          · apply hv; right; exact ⟨by omega, by omega⟩
          · apply hv; left; exact ⟨by omega, by omega⟩
    have hcut := card_edgeBoundaryFinset_le_of_vertexBoundary (harary3Graph (n + 5)) (S n) B
      hB_sub hcross fun u _ ↦ (harary3Graph_structure (by omega : 5 ≤ n + 5)).2.1 u
    rw [Real.rpow_zero, mul_one]
    exact_mod_cast hcut.trans (Nat.mul_le_mul_right 4 hB_card)

/-- **Section VI (`hararyEdgeGraph`, `main.tex:888`)**: exhibits slow degree growth (`d_max ≤ 3`)
and violates edge spawning (`|∂S| ≤ 6`). -/
theorem hararyEdgeGraph_slowDegree_not_edgeSpawning :
    HasSlowDegreeGrowth (fun n ↦ hararyEdgeGraph (n + 5)) ∧
      ¬ HasEdgeSpawning (fun n ↦ hararyEdgeGraph (n + 5)) := by
  refine ⟨hasSlowDegreeGrowth_of_le_const _ 3 (Eventually.of_forall fun n ↦
      (hararyEdgeGraph_structure (by omega : 4 ≤ n + 5)).2.2.1), ?_⟩
  let S : ∀ n : ℕ, Finset (Fin (n + 5)) :=
    fun n ↦ Finset.univ.filter fun x ↦ 1 ≤ x.val ∧ x.val < (n + 5) / 2
  have hS_card : ∀ n, 11 ≤ n → (S n).card = (n + 5) / 2 - 1 := fun n hn ↦
    card_fin_Ico_loc (n + 5) 1 ((n + 5) / 2) (by omega) (by omega)
  refine not_hasEdgeSpawning_of_sublinear_cut (fun n ↦ hararyEdgeGraph (n + 5)) ?_
    (by norm_num : (0 : ℝ) < 1 / 4) (C := (6 : ℝ)) (by norm_num : (0 : ℝ) < 1) S ?_ ?_ ?_
  · simp_rw [Fintype.card_fin]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 5)
  · filter_upwards [eventually_ge_atTop 11] with n hn
    rw [Fintype.card_fin, hS_card n hn]
    simpa using one_div_mul_le_cast_of_mul_le (c := 4) (by decide)
      (by omega : n + 5 ≤ 4 * ((n + 5) / 2 - 1))
  · filter_upwards [eventually_ge_atTop 11] with n hn
    have hadd := Finset.card_add_card_compl (S n)
    rw [Fintype.card_fin, hS_card n hn] at hadd
    rw [Fintype.card_fin]
    simpa using one_div_mul_le_cast_of_mul_le (c := 4) (by decide)
      (by omega : n + 5 ≤ 4 * (S n)ᶜ.card)
  · filter_upwards [eventually_ge_atTop 11] with n hn
    let B : Finset (Fin (n + 5)) := {⟨1, by omega⟩, ⟨(n + 5) / 2 - 1, by omega⟩}
    have hB_sub : B ⊆ S n := by
      intro u hu; simp only [B, S, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hu ⊢
      have hm8 : 8 ≤ (n + 5) / 2 := by omega
      rcases hu with rfl | rfl <;> simp only [] <;> omega
    have hB_card : B.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have hcross : ∀ u ∈ S n, ∀ v ∉ S n, (hararyEdgeGraph (n + 5)).Adj u v → u ∈ B := by
      intro u hu v hv hadj
      simp only [S, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff] at hu hv ⊢
      rw [hararyEdgeGraph_adj] at hadj
      rcases hadj with hcyc | ⟨_, hch | hch⟩
      · rw [cycleGraph_adj_iff_val_s6 (by omega)] at hcyc
        rcases hcyc with h1 | h1
        · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        · by_cases hwrap : v.val + 1 = n + 5
          · rw [hwrap, Nat.mod_self] at h1; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      · omega
      · omega
    have hcut := card_edgeBoundaryFinset_le_of_vertexBoundary (hararyEdgeGraph (n + 5)) (S n) B
      hB_sub hcross fun u _ ↦ (hararyEdgeGraph_structure (by omega : 4 ≤ n + 5)).2.2.1 u
    rw [Real.rpow_zero, mul_one]
    exact_mod_cast hcut.trans (Nat.mul_le_mul_right 3 hB_card)

end HararyEdgeSpawning

/-! ### 2. Ladders and Ring of Cliques (`ladderGraph`, `circularLadderGraph`, `ringOfCliques`) -/

section LaddersAndCliquesEdgeSpawning

private lemma card_filter_prod_fst_eq_le {N M : ℕ} (P : Fin N → Prop) [DecidablePred P]
    {a : ℕ} (huniq : ∀ i : Fin N, P i → i.val = a) :
    (Finset.univ.filter fun p : Fin N × Fin M ↦ P p.1).card ≤ M := by
  refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin M))) Prod.snd
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x hx y hy h ↦ by
      have hx' := huniq x.1 (Finset.mem_filter.mp hx).2
      have hy' := huniq y.1 (Finset.mem_filter.mp hy).2
      exact Prod.ext (Fin.ext (by omega)) h)).trans_eq (by simp)

private lemma tendsto_add_mul_atTop_s6 (k c : ℕ) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ ((n + k : ℕ) : ℝ) * ((c : ℕ) : ℝ)) atTop atTop := by
  have heq : (fun n : ℕ ↦ ((n + k : ℕ) : ℝ) * ((c : ℕ) : ℝ)) =
      fun n : ℕ ↦ ((c : ℕ) : ℝ) * ((n + k : ℕ) : ℝ) := by
    funext n; ring
  rw [heq]
  exact Tendsto.const_mul_atTop (Nat.cast_pos.mpr hc)
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k))

/-- **Section VI (`ladderGraph`, `main.tex:888`)**: exhibits slow degree growth (`d_max ≤ 3`)
and violates edge spawning (`|∂S| ≤ 6`). -/
theorem ladderGraph_slowDegree_not_edgeSpawning :
    HasSlowDegreeGrowth (fun n ↦ ladderGraph (n + 5)) ∧
      ¬ HasEdgeSpawning (fun n ↦ ladderGraph (n + 5)) := by
  refine ⟨hasSlowDegreeGrowth_of_le_const _ 3 (Eventually.of_forall fun n ↦
      degree_ladderGraph_le (n + 5)), ?_⟩
  let S : ∀ n : ℕ, Finset (Fin (n + 5) × Fin 2) :=
    fun n ↦ Finset.univ.filter fun p ↦ p.1.val < (n + 5) / 2
  have hS_card : ∀ n, (S n).card = ((n + 5) / 2) * 2 := fun n ↦ by
    let T : Finset (Fin (n + 5)) := Finset.univ.filter fun i : Fin (n + 5) ↦ i.val < (n + 5) / 2
    have hST : S n = T ×ˢ (Finset.univ : Finset (Fin 2)) := by ext ⟨a, b⟩; simp [S, T]
    have hT : T.card = (n + 5) / 2 := by
      simpa [T] using card_fin_Ico_loc (n + 5) 0 ((n + 5) / 2) (by omega) (by omega)
    rw [hST, Finset.card_product, Finset.card_univ, Fintype.card_fin, hT]
  refine not_hasEdgeSpawning_of_sublinear_cut (fun n ↦ ladderGraph (n + 5)) ?_
    (by norm_num : (0 : ℝ) < 1 / 3) (C := (6 : ℝ)) (by norm_num : (0 : ℝ) < 1) S ?_ ?_ ?_
  · simp_rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact tendsto_add_mul_atTop_s6 5 2 (by decide)
  · exact Eventually.of_forall fun n ↦ by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hS_card n]
      simpa using one_div_mul_le_cast_of_mul_le (c := 3) (by decide)
        (by omega : (n + 5) * 2 ≤ 3 * (((n + 5) / 2) * 2))
  · exact Eventually.of_forall fun n ↦ by
      have hadd := Finset.card_add_card_compl (S n)
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hS_card n] at hadd
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      simpa using one_div_mul_le_cast_of_mul_le (c := 3) (by decide)
        (by omega : (n + 5) * 2 ≤ 3 * (S n)ᶜ.card)
  · refine Eventually.of_forall fun n ↦ ?_
    let B : Finset (Fin (n + 5) × Fin 2) :=
      Finset.univ.filter fun p ↦ p.1.val + 1 = (n + 5) / 2
    have hB_sub : B ⊆ S n := fun p hp ↦ by
      simp only [B, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
    have hB_card : B.card ≤ 2 :=
      card_filter_prod_fst_eq_le (fun i : Fin (n + 5) ↦ i.val + 1 = (n + 5) / 2)
        (a := (n + 5) / 2 - 1) fun _ h ↦ by omega
    have hcross : ∀ u ∈ S n, ∀ v ∉ S n, (ladderGraph (n + 5)).Adj u v → u ∈ B := by
      intro u hu v hv hadj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rw [ladderGraph_adj] at hadj
      rcases hadj with ⟨hc, _⟩ | ⟨_, hu1⟩
      · rw [pathGraph_adj] at hc
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hc with h | h <;> omega
      · exfalso; apply hv; rw [← hu1]; exact hu
    have hcut := card_edgeBoundaryFinset_le_of_vertexBoundary (ladderGraph (n + 5)) (S n) B hB_sub
      hcross fun u _ ↦ degree_ladderGraph_le (n + 5) u
    rw [Real.rpow_zero, mul_one]
    exact_mod_cast hcut.trans (Nat.mul_le_mul_right 3 hB_card)

/-- **Section VI (`circularLadderGraph`, `main.tex:888`)**: exhibits slow degree growth
(`d_max ≤ 3`) and violates edge spawning (`|∂S| ≤ 12`). -/
theorem circularLadderGraph_slowDegree_not_edgeSpawning :
    HasSlowDegreeGrowth (fun n ↦ circularLadderGraph (n + 5)) ∧
      ¬ HasEdgeSpawning (fun n ↦ circularLadderGraph (n + 5)) := by
  refine ⟨hasSlowDegreeGrowth_of_le_const _ 3 (Eventually.of_forall fun n v ↦
      (isRegularOfDegree_circularLadderGraph (by omega : 3 ≤ n + 5) v).le), ?_⟩
  let S : ∀ n : ℕ, Finset (Fin (n + 5) × Fin 2) :=
    fun n ↦ Finset.univ.filter fun p ↦ p.1.val < (n + 5) / 2
  have hS_card : ∀ n, (S n).card = ((n + 5) / 2) * 2 := fun n ↦ by
    let T : Finset (Fin (n + 5)) := Finset.univ.filter fun i : Fin (n + 5) ↦ i.val < (n + 5) / 2
    have hST : S n = T ×ˢ (Finset.univ : Finset (Fin 2)) := by ext ⟨a, b⟩; simp [S, T]
    have hT : T.card = (n + 5) / 2 := by
      simpa [T] using card_fin_Ico_loc (n + 5) 0 ((n + 5) / 2) (by omega) (by omega)
    rw [hST, Finset.card_product, Finset.card_univ, Fintype.card_fin, hT]
  refine not_hasEdgeSpawning_of_sublinear_cut (fun n ↦ circularLadderGraph (n + 5)) ?_
    (by norm_num : (0 : ℝ) < 1 / 3) (C := (12 : ℝ)) (by norm_num : (0 : ℝ) < 1) S ?_ ?_ ?_
  · simp_rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact tendsto_add_mul_atTop_s6 5 2 (by decide)
  · exact Eventually.of_forall fun n ↦ by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hS_card n]
      simpa using one_div_mul_le_cast_of_mul_le (c := 3) (by decide)
        (by omega : (n + 5) * 2 ≤ 3 * (((n + 5) / 2) * 2))
  · exact Eventually.of_forall fun n ↦ by
      have hadd := Finset.card_add_card_compl (S n)
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hS_card n] at hadd
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      simpa using one_div_mul_le_cast_of_mul_le (c := 3) (by decide)
        (by omega : (n + 5) * 2 ≤ 3 * (S n)ᶜ.card)
  · refine Eventually.of_forall fun n ↦ ?_
    let B₁ : Finset (Fin (n + 5) × Fin 2) := Finset.univ.filter fun p ↦ p.1.val = 0
    let B₂ : Finset (Fin (n + 5) × Fin 2) :=
      Finset.univ.filter fun p ↦ p.1.val + 1 = (n + 5) / 2
    let B := B₁ ∪ B₂
    have hB_sub : B ⊆ S n := Finset.union_subset
      (fun p hp ↦ by simp only [B₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega)
      (fun p hp ↦ by simp only [B₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega)
    have hB₁ : B₁.card ≤ 2 :=
      card_filter_prod_fst_eq_le (fun i : Fin (n + 5) ↦ i.val = 0) (a := 0) fun _ h ↦ h
    have hB₂ : B₂.card ≤ 2 :=
      card_filter_prod_fst_eq_le (fun i : Fin (n + 5) ↦ i.val + 1 = (n + 5) / 2)
        (a := (n + 5) / 2 - 1) fun _ h ↦ by omega
    have hB_card : B.card ≤ 4 := (Finset.card_union_le B₁ B₂).trans (add_le_add hB₁ hB₂)
    have hcross : ∀ u ∈ S n, ∀ v ∉ S n, (circularLadderGraph (n + 5)).Adj u v → u ∈ B := by
      intro u hu v hv hadj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rw [circularLadderGraph_adj] at hadj
      rcases hadj with ⟨hc, _⟩ | ⟨_, hu1⟩
      · rw [cycleGraph_adj_iff_val_s6 (by omega)] at hc
        simp only [B, B₁, B₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hc with h1 | h1
        · rw [Nat.mod_eq_of_lt (by omega)] at h1; right; omega
        · by_cases hwrap : v.1.val + 1 = n + 5
          · rw [hwrap, Nat.mod_self] at h1; left; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h1; right; omega
      · exfalso; apply hv; rw [← hu1]; exact hu
    have hcut := card_edgeBoundaryFinset_le_of_vertexBoundary (circularLadderGraph (n + 5)) (S n) B
      hB_sub hcross fun u _ ↦
        (isRegularOfDegree_circularLadderGraph (by omega : 3 ≤ n + 5) u).le
    rw [Real.rpow_zero, mul_one]
    exact_mod_cast hcut.trans (Nat.mul_le_mul_right 3 hB_card)

/-- **Section VI (`ringOfCliques`, `main.tex:888`)**: exhibits slow degree growth (`d_max ≤ 3`)
and violates edge spawning (`|∂S| ≤ 18`). -/
theorem ringOfCliques_slowDegree_not_edgeSpawning :
    HasSlowDegreeGrowth (fun n ↦ ringOfCliques (n + 5)) ∧
      ¬ HasEdgeSpawning (fun n ↦ ringOfCliques (n + 5)) := by
  refine ⟨hasSlowDegreeGrowth_of_le_const _ 3 (Eventually.of_forall fun n ↦
      degree_ringOfCliques_le (n + 5)), ?_⟩
  let S : ∀ n : ℕ, Finset (Fin (n + 5) × Fin 3) :=
    fun n ↦ Finset.univ.filter fun p ↦ p.1.val < (n + 5) / 2
  have hS_card : ∀ n, (S n).card = ((n + 5) / 2) * 3 := fun n ↦ by
    let T : Finset (Fin (n + 5)) := Finset.univ.filter fun i : Fin (n + 5) ↦ i.val < (n + 5) / 2
    have hST : S n = T ×ˢ (Finset.univ : Finset (Fin 3)) := by ext ⟨a, b⟩; simp [S, T]
    have hT : T.card = (n + 5) / 2 := by
      simpa [T] using card_fin_Ico_loc (n + 5) 0 ((n + 5) / 2) (by omega) (by omega)
    rw [hST, Finset.card_product, Finset.card_univ, Fintype.card_fin, hT]
  refine not_hasEdgeSpawning_of_sublinear_cut (fun n ↦ ringOfCliques (n + 5)) ?_
    (by norm_num : (0 : ℝ) < 1 / 3) (C := (18 : ℝ)) (by norm_num : (0 : ℝ) < 1) S ?_ ?_ ?_
  · simp_rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact tendsto_add_mul_atTop_s6 5 3 (by decide)
  · exact Eventually.of_forall fun n ↦ by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hS_card n]
      simpa using one_div_mul_le_cast_of_mul_le (c := 3) (by decide)
        (by omega : (n + 5) * 3 ≤ 3 * (((n + 5) / 2) * 3))
  · exact Eventually.of_forall fun n ↦ by
      have hadd := Finset.card_add_card_compl (S n)
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hS_card n] at hadd
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      simpa using one_div_mul_le_cast_of_mul_le (c := 3) (by decide)
        (by omega : (n + 5) * 3 ≤ 3 * (S n)ᶜ.card)
  · refine Eventually.of_forall fun n ↦ ?_
    let B₁ : Finset (Fin (n + 5) × Fin 3) := Finset.univ.filter fun p ↦ p.1.val = 0
    let B₂ : Finset (Fin (n + 5) × Fin 3) :=
      Finset.univ.filter fun p ↦ p.1.val + 1 = (n + 5) / 2
    let B := B₁ ∪ B₂
    have hB_sub : B ⊆ S n := Finset.union_subset
      (fun p hp ↦ by simp only [B₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega)
      (fun p hp ↦ by simp only [B₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega)
    have hB₁ : B₁.card ≤ 3 :=
      card_filter_prod_fst_eq_le (fun i : Fin (n + 5) ↦ i.val = 0) (a := 0) fun _ h ↦ h
    have hB₂ : B₂.card ≤ 3 :=
      card_filter_prod_fst_eq_le (fun i : Fin (n + 5) ↦ i.val + 1 = (n + 5) / 2)
        (a := (n + 5) / 2 - 1) fun _ h ↦ by omega
    have hB_card : B.card ≤ 6 := (Finset.card_union_le B₁ B₂).trans (add_le_add hB₁ hB₂)
    have hcross : ∀ u ∈ S n, ∀ v ∉ S n, (ringOfCliques (n + 5)).Adj u v → u ∈ B := by
      intro u hu v hv hadj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rw [ringOfCliques_adj] at hadj
      simp only [B, B₁, B₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hadj with ⟨h1, _⟩ | ⟨hmod, _, _⟩ | ⟨hmod, _, _⟩
      · exfalso; apply hv; rw [← h1]; exact hu
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod; right; omega
      · by_cases hwrap : v.1.val + 1 = n + 5
        · rw [hwrap, Nat.mod_self] at hmod; left; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hmod; right; omega
    have hcut := card_edgeBoundaryFinset_le_of_vertexBoundary (ringOfCliques (n + 5)) (S n) B hB_sub
      hcross fun u _ ↦ degree_ringOfCliques_le (n + 5) u
    rw [Real.rpow_zero, mul_one]
    exact_mod_cast hcut.trans (Nat.mul_le_mul_right 3 hB_card)

end LaddersAndCliquesEdgeSpawning

/-! ### 3. Trees (`balancedBinaryTree`, `balancedTernaryTree`, `binomialTree`) -/

section TreeEdgeSpawning

private lemma balancedTree_const_not_edgeSpawning (r : ℕ+) (hr : 2 ≤ (r : ℕ)) :
    ¬ HasEdgeSpawning (fun n ↦ balancedTree (n + 2) (fun _ ↦ r)) := by
  let c : ∀ n, Fin (n + 2) → ℕ+ := fun _ _ ↦ r
  have hlevel (n k : ℕ) (hk : k ≤ n + 2) :
      levelCard (n + 2) (c n) k = (r : ℕ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [levelCard_succ_of_lt (by omega : k < n + 2), ih (by omega), pow_succ]
  let S : ∀ n : ℕ, Finset (BalancedTreeVertex (n + 2) (c n)) := fun n ↦
    Finset.univ.filter fun v ↦ 1 ≤ v.level.val ∧ v.idx.val < (r : ℕ) ^ (v.level.val - 1)
  have hS_card : ∀ n, (S n).card = ∑ k ∈ Finset.range (n + 2), (r : ℕ) ^ k := fun n ↦ by
    have hsig : Fintype.card (Σ k : Fin (n + 2), Fin ((r : ℕ) ^ k.val)) =
        ∑ k ∈ Finset.range (n + 2), (r : ℕ) ^ k := by
      simp [Fintype.card_sigma, Fin.sum_univ_eq_sum_range]
    rw [← hsig, ← Finset.card_univ]; symm
    exact Finset.card_bij (fun (p : Σ k : Fin (n + 2), Fin ((r : ℕ) ^ k.val)) _ ↦
        ⟨⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩, ⟨p.2.val, by
          rw [hlevel n (p.1.val + 1) (Nat.succ_le_of_lt p.1.isLt)]
          exact p.2.isLt.trans_le (Nat.pow_le_pow_right r.pos (Nat.le_succ _))⟩⟩)
      (fun p _ ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by simp, by simp⟩)
      (fun ⟨k₁, i₁⟩ _ ⟨k₂, i₂⟩ _ h ↦ by
        have hv := BalancedTreeVertex.ext_iff_val.mp h
        have h1 : k₁ = k₂ := Fin.ext (by have := congrArg Fin.val hv.1; dsimp at this ⊢; omega)
        subst h1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hv.2)))
      (fun v hv ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have := v.level.isLt
        exact ⟨⟨⟨v.level.val - 1, by omega⟩, ⟨v.idx.val, hv.2⟩⟩, Finset.mem_univ _,
          BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext (by dsimp; omega), rfl⟩⟩)
  have hcardV : ∀ n, Fintype.card (BalancedTreeVertex (n + 2) (c n)) =
      ∑ k ∈ Finset.range (n + 3), (r : ℕ) ^ k := fun n ↦ by
    rw [card_balancedTreeVertex_eq_sum_range]
    exact Finset.sum_congr rfl fun k hk ↦ hlevel n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hN_ge : ∀ n, ((2 ^ (n + 2) : ℕ) : ℝ) ≤
      (Fintype.card (BalancedTreeVertex (n + 2) (c n)) : ℝ) := fun n ↦ by
    have hterm : (r : ℕ) ^ (n + 2) ≤ ∑ k ∈ Finset.range (n + 3), (r : ℕ) ^ k :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have hpow : 2 ^ (n + 2) ≤ (r : ℕ) ^ (n + 2) := Nat.pow_le_pow_left hr _
    exact_mod_cast hpow.trans (hterm.trans_eq (hcardV n).symm)
  refine not_hasEdgeSpawning_of_sublinear_cut (fun n ↦ balancedTree (n + 2) (c n)) ?_
    (by positivity : (0 : ℝ) < 1 / ((r : ℝ) + 1)) (C := (r : ℝ) + 1)
    (by norm_num : (0 : ℝ) < 1) S ?_ ?_ ?_
  · exact tendsto_atTop_mono hN_ge (by
      simpa [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat 2))
  · refine Eventually.of_forall fun n ↦ ?_
    have hr1 : ((r : ℕ) + 1) * (S n).card ≥ Fintype.card (BalancedTreeVertex (n + 2) (c n)) := by
      rw [hS_card n, hcardV n]
      have hmul : (r : ℕ) * ∑ k ∈ Finset.range (n + 2), (r : ℕ) ^ k =
          ∑ k ∈ Finset.range (n + 2), (r : ℕ) ^ (k + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ']
      have hsum_ge : 1 ≤ ∑ k ∈ Finset.range (n + 2), (r : ℕ) ^ k := by
        simpa using Finset.single_le_sum (f := fun k ↦ (r : ℕ) ^ k)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0 < n + 2))
      have hsplit : ∑ k ∈ Finset.range (n + 3), (r : ℕ) ^ k =
          (∑ k ∈ Finset.range (n + 2), (r : ℕ) ^ (k + 1)) + 1 := by
        rw [Finset.sum_range_succ', pow_zero]
      rw [Nat.add_mul, one_mul, hmul, hsplit]; omega
    have hrr : ((Fintype.card (BalancedTreeVertex (n + 2) (c n)) : ℕ) : ℝ) ≤
        (((r : ℕ) + 1 : ℕ) : ℝ) * ((S n).card : ℝ) := by exact_mod_cast hr1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    push_cast at hrr ⊢; linarith
  · refine Eventually.of_forall fun n ↦ ?_
    have h2S : 2 * (S n).card ≤ Fintype.card (BalancedTreeVertex (n + 2) (c n)) := by
      rw [hS_card n, hcardV n]
      calc 2 * ∑ k ∈ Finset.range (n + 2), (r : ℕ) ^ k
          = ∑ k ∈ Finset.range (n + 2), 2 * (r : ℕ) ^ k := Finset.mul_sum ..
        _ ≤ ∑ k ∈ Finset.range (n + 2), (r : ℕ) ^ (k + 1) :=
            Finset.sum_le_sum fun k _ ↦ by rw [pow_succ']; exact Nat.mul_le_mul_right _ hr
        _ ≤ (∑ k ∈ Finset.range (n + 2), (r : ℕ) ^ (k + 1)) + (r : ℕ) ^ 0 := Nat.le_add_right _ _
        _ = ∑ k ∈ Finset.range (n + 3), (r : ℕ) ^ k := (Finset.sum_range_succ' _ _).symm
    have hadd := Finset.card_add_card_compl (S n)
    have hrr : (Fintype.card (BalancedTreeVertex (n + 2) (c n)) : ℝ) / 2 ≤
        ((S n)ᶜ.card : ℝ) := by
      have hnat : Fintype.card (BalancedTreeVertex (n + 2) (c n)) ≤ 2 * (S n)ᶜ.card := by omega
      have hcast : (Fintype.card (BalancedTreeVertex (n + 2) (c n)) : ℝ) ≤
          2 * ((S n)ᶜ.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hr1 : (1 : ℝ) / ((r : ℝ) + 1) ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hdiv : (Fintype.card (BalancedTreeVertex (n + 2) (c n)) : ℝ) / ((r : ℝ) + 1) ≤
        (Fintype.card (BalancedTreeVertex (n + 2) (c n)) : ℝ) / 2 := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hr1 (Nat.cast_nonneg _)
    rw [div_mul_eq_mul_div, one_mul]
    exact hdiv.trans hrr
  · refine Eventually.of_forall fun n ↦ ?_
    let c₀ : BalancedTreeVertex (n + 2) (c n) :=
      ⟨⟨1, by omega⟩, ⟨0, by rw [hlevel n 1 (by omega)]; exact pow_pos r.pos 1⟩⟩
    let B : Finset (BalancedTreeVertex (n + 2) (c n)) := {c₀}
    have hB_sub : B ⊆ S n := by simp [B, S, c₀]
    have hcross : ∀ u ∈ S n, ∀ w ∉ S n, (balancedTree (n + 2) (c n)).Adj u w → u ∈ B := by
      intro u hu w hw hadj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
      rcases balancedTree_adj_iff.mp hadj with ⟨hl, hdiv⟩ | ⟨hl, hdiv⟩
      · exfalso; apply hw
        have hpow : (r : ℕ) ^ (w.level.val - 1) = (r : ℕ) ^ (u.level.val - 1) * (r : ℕ) := by
          rw [← pow_succ, show u.level.val - 1 + 1 = w.level.val - 1 by omega]
        exact ⟨by omega, hpow ▸ (Nat.div_lt_iff_lt_mul r.pos).mp (hdiv.symm ▸ hu.2)⟩
      · by_cases hw0 : w.level.val = 0
        · have hui : u.idx.val = 0 := by
            have : u.idx.val < (r : ℕ) ^ 0 := (show u.level.val - 1 = 0 by omega) ▸ hu.2
            simpa using this
          have hlv : u.level.val = 1 := by omega
          exact Finset.mem_singleton.mpr (BalancedTreeVertex.ext_iff_val.mpr
            ⟨Fin.ext hlv, hui⟩)
        · exfalso; apply hw
          have hpow : (r : ℕ) ^ (u.level.val - 1) = (r : ℕ) * (r : ℕ) ^ (w.level.val - 1) := by
            rw [← pow_succ', show w.level.val - 1 + 1 = u.level.val - 1 by omega]
          refine ⟨by omega, ?_⟩
          dsimp [c] at hdiv; rw [← hdiv]
          exact Nat.div_lt_of_lt_mul (hpow ▸ hu.2)
    have hdeg_c₀ : (balancedTree (n + 2) (c n)).degree c₀ ≤ (r : ℕ) + 1 := by
      obtain ⟨_, hj, _⟩ := ((balancedTree_isTree (n + 2) _).isBalancedTree_iff_degree
        (l := n + 2) (by omega) (c n)).mp (IsTree.isBalancedTree_balancedTree (n + 2) _)
      rw [hj ⟨1, by omega⟩ c₀ (by simp) (vertexLength_balancedTreeRoot (n + 2) (c n) c₀)]
    have hcut := card_edgeBoundaryFinset_le_of_vertexBoundary (balancedTree (n + 2) (c n)) (S n) B
      hB_sub hcross fun u hu ↦ (Finset.mem_singleton.mp hu) ▸ hdeg_c₀
    rw [Finset.card_singleton, one_mul] at hcut
    rw [Real.rpow_zero, mul_one]
    exact_mod_cast hcut

/-- **Section VI (`balancedBinaryTree`, `main.tex:888`)**: exhibits slow degree growth
(`d_max ≤ 3`) and violates edge spawning (`|∂S| ≤ 3`). -/
theorem balancedBinaryTree_slowDegree_not_edgeSpawning :
    HasSlowDegreeGrowth (fun n ↦ balancedBinaryTree (n + 2)) ∧
      ¬ HasEdgeSpawning (fun n ↦ balancedBinaryTree (n + 2)) :=
  ⟨hasSlowDegreeGrowth_of_le_const _ 3 (Eventually.of_forall fun n ↦
      (balancedBinaryTree_structure (n + 2)).2.2.1),
    balancedTree_const_not_edgeSpawning 2 (by decide)⟩

/-- **Section VI (`balancedTernaryTree`, `main.tex:888`)**: exhibits slow degree growth
(`d_max ≤ 4`) and violates edge spawning (`|∂S| ≤ 4`). -/
theorem balancedTernaryTree_slowDegree_not_edgeSpawning :
    HasSlowDegreeGrowth (fun n ↦ balancedTernaryTree (n + 2)) ∧
      ¬ HasEdgeSpawning (fun n ↦ balancedTernaryTree (n + 2)) :=
  ⟨hasSlowDegreeGrowth_of_le_const _ 4 (Eventually.of_forall fun n ↦
      (balancedTernaryTree_structure (n + 2)).2.2.1),
    balancedTree_const_not_edgeSpawning 3 (by decide)⟩

private lemma add_two_sq_le_two_pow_s6 (n : ℕ) (hn : 2 ≤ n) : (n + 2) ^ 2 ≤ 2 ^ (n + 2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 3) ^ 2 ≤ 2 * (k + 2) ^ 2 := by nlinarith
    rw [show k + 1 + 2 = k + 3 by omega]
    refine hstep.trans ?_
    rw [show k + 3 = (k + 2) + 1 by omega, pow_succ' 2 (k + 2)]
    exact Nat.mul_le_mul_left 2 ih

/-- **Section VI (`binomialTree`, `main.tex:888`)**: exhibits slow degree growth (`d_max = log₂ N`)
and violates edge spawning (`|∂S| ≤ √N`). -/
theorem binomialTree_slowDegree_not_edgeSpawning :
    HasSlowDegreeGrowth (fun n ↦ binomialTree (n + 2)) ∧
      ¬ HasEdgeSpawning (fun n ↦ binomialTree (n + 2)) := by
  constructor
  · refine ⟨1, (Real.log 2)⁻¹, inv_pos.mpr (Real.log_pos (by norm_num)),
        Eventually.of_forall fun n ↦ ?_⟩
    have hdeg : (binomialTree (n + 2)).maxDegree ≤ n + 2 :=
      (binomialTree (n + 2)).maxDegree_le_of_forall_degree_le (n + 2)
        (binomialTree_degree_and_sparsity (n + 2)).1
    rw [pow_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_eq : Real.log ((2 ^ (n + 2) : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    calc ((binomialTree (n + 2)).maxDegree : ℝ)
        ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hdeg
      _ = (Real.log 2)⁻¹ * (Real.log ((2 ^ (n + 2) : ℕ) : ℝ)) := by
          rw [hlog_eq, mul_comm _ (Real.log 2), ← mul_assoc, inv_mul_cancel₀ hlog2.ne', one_mul]
      _ ≤ (Real.log 2)⁻¹ * max (Real.log ((2 ^ (n + 2) : ℕ) : ℝ)) 1 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_pos.mpr hlog2).le
  · let kLast : ∀ n, Fin (n + 2) := fun n ↦ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let S : ∀ n : ℕ, Finset (Fin (n + 2) → Bool) :=
      fun n ↦ Finset.univ.filter fun x ↦ x (kLast n) = true
    have hS_half : ∀ n, (S n).card = (S n)ᶜ.card := fun n ↦
      Finset.card_bij (fun x _ ↦ Function.update x (kLast n) false)
        (fun _ _ ↦ by simp [S])
        (fun x hx y hy h ↦ by
          ext j; by_cases hj : j = kLast n
          · subst hj; exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
          · have := congrFun h j; simpa [Function.update_of_ne hj] using this)
        (fun y hy ↦ ⟨Function.update y (kLast n) true, by simp [S], by
          ext j; by_cases hj : j = kLast n
          · subst hj
            simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, S] at hy
            simp [Bool.eq_false_iff.mpr hy]
          · simp [Function.update_of_ne hj]⟩)
    have hScard : ∀ n, (S n).card = 2 ^ (n + 1) ∧ (S n)ᶜ.card = 2 ^ (n + 1) := fun n ↦ by
      have hadd := Finset.card_add_card_compl (S n)
      have hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by
        rw [show n + 2 = (n + 1) + 1 by omega, pow_succ']
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hpow] at hadd
      have heq := hS_half n
      omega
    refine not_hasEdgeSpawning_of_sublinear_cut (fun n ↦ binomialTree (n + 2)) ?_
      (by norm_num : (0 : ℝ) < 1 / 2) (C := (1 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1) S ?_ ?_ ?_
    · simp_rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_add_atTop_nat 2)
    · exact Eventually.of_forall fun n ↦ by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, (hScard n).1]
        have hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by
          rw [show n + 2 = (n + 1) + 1 by omega, pow_succ']
        rw [hpow]; push_cast; linarith
    · exact Eventually.of_forall fun n ↦ by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, (hScard n).2]
        have hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by
          rw [show n + 2 = (n + 1) + 1 by omega, pow_succ']
        rw [hpow]; push_cast; linarith
    · filter_upwards [eventually_ge_atTop 2] with n hn
      let rt := binomialTreeRoot (n + 2)
      let eLast := Function.update rt (kLast n) true
      let B : Finset (Fin (n + 2) → Bool) := {eLast}
      have hB_sub : B ⊆ S n := by simp [B, S, eLast]
      have hcross : ∀ a ∈ S n, ∀ b ∉ S n, (binomialTree (n + 2)).Adj a b → a ∈ B := by
        rintro a ha b hb hadj
        rw [binomialTree_adj] at hadj
        rcases hadj with ⟨ha0, rfl⟩ | ⟨hb0, hba⟩
        · have ha_true : a (kLast n) = true := (Finset.mem_filter.mp ha).2
          have hb_false : binomialTreeParent a ha0 (kLast n) = false := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hb
            exact Bool.eq_false_iff.mpr hb
          let k₀ := (binomialTreeTrueSet a).min' (binomialTreeTrueSet_nonempty ha0)
          have hk_eq : kLast n = k₀ := by
            by_contra hnk
            have hpar : binomialTreeParent a ha0 (kLast n) = a (kLast n) := by
              change Function.update a k₀ false (kLast n) = a (kLast n)
              exact Function.update_of_ne hnk false a
            rw [ha_true, hb_false] at hpar; exact Bool.false_ne_true hpar
          refine Finset.mem_singleton.mpr ?_
          ext j; by_cases hj : j = kLast n
          · subst hj; simp [eLast, ha_true]
          · have hj_lt : j < k₀ := by
              rw [← hk_eq]; change j.val < (kLast n).val; have := j.isLt
              have : j.val ≠ (kLast n).val := fun h ↦ hj (Fin.ext h); dsimp [kLast] at *; omega
            have hnot : j ∉ binomialTreeTrueSet a :=
              fun hm ↦ not_lt.mpr (Finset.min'_le _ _ hm) hj_lt
            have hfalse : a j = false := by
              change j ∉ Finset.univ.filter (fun k : Fin (n + 2) ↦ a k = true) at hnot
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
              exact Bool.eq_false_iff.mpr hnot
            have hrt : rt j = false := rfl
            change a j = Function.update rt (kLast n) true j
            rw [Function.update_of_ne hj, hfalse, hrt]
        · exfalso; apply hb; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          have ha_true : a (kLast n) = true := (Finset.mem_filter.mp ha).2
          rw [← hba] at ha_true
          change Function.update b
            ((binomialTreeTrueSet b).min' (binomialTreeTrueSet_nonempty hb0)) false (kLast n) =
            true at ha_true
          by_cases hk : kLast n = (binomialTreeTrueSet b).min' (binomialTreeTrueSet_nonempty hb0)
          · rw [hk, Function.update_self] at ha_true; exact absurd ha_true Bool.false_ne_true
          · rwa [Function.update_of_ne hk] at ha_true
      have hcut := card_edgeBoundaryFinset_le_of_vertexBoundary (binomialTree (n + 2)) (S n) B
        hB_sub hcross fun u _ ↦ (binomialTree_degree_and_sparsity (n + 2)).1 u
      rw [Finset.card_singleton, one_mul] at hcut
      have hsq : ((n + 2 : ℕ) : ℝ) ^ 2 ≤
          ((Fintype.card (Fin (n + 2) → Bool) : ℕ) : ℝ) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact_mod_cast add_two_sq_le_two_pow_s6 n hn
      have hsqrt : ((n + 2 : ℕ) : ℝ) ≤
          (Fintype.card (Fin (n + 2) → Bool) : ℝ) ^ (1 / 2 : ℝ) :=
        (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_eq_rpow _)
      have hcutR : (((binomialTree (n + 2)).edgeBoundaryFinset (S n)).card : ℝ) ≤
          ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hcut
      linarith

end TreeEdgeSpawning

end Papers.arxiv_2509_00913

end
