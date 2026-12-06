module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Shetty, Supriyo Dutta, Palak Chawla,
   Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, V. S. Prasannaa, "Do quantum linear
   solvers offer advantage for networks-based system of linear equations?", arXiv:2509.00913
   (v1), https://arxiv.org/abs/2509.00913. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00913.SectionVIConjecture

/-!
# Section VI Illustrations: Planar Lattices and Grids (Conjecture 1)

This module formalizes the Section VI (`main.tex:859, 888`, Fig. 6) illustrations for planar
grids and lattices of Shetty et al., *"Do quantum linear solvers offer advantage for networks-based
system of linear equations?"* (`arXiv:2509.00913v1`), under standard Lean axioms:

* `Papers.arxiv_2509_00913.grid2dGraph_rect_slowDegree_not_edgeSpawning`:
  rectangular 2D grids `grid2dGraph 101 (n + 5)` satisfy `HasSlowDegreeGrowth` and violate
  `HasEdgeSpawning` (`|∂S| ≤ 408`).
* `Papers.arxiv_2509_00913.grid2dGraph_square_slowDegree_not_edgeSpawning`:
  square 2D grids `grid2dGraph (2^(n+2) - 1) (2^(n+2) - 1)` satisfy `HasSlowDegreeGrowth` and
  violate `HasEdgeSpawning` (`|∂S| ≤ 4 √N`).
* `Papers.arxiv_2509_00913.hexagonalLatticeGraph_slowDegree_not_edgeSpawning`:
  hexagonal lattices `hexagonalLatticeGraph (n + 1) 101` satisfy `HasSlowDegreeGrowth` and
  violate `HasEdgeSpawning` (`|∂S| ≤ 306`).
* `Papers.arxiv_2509_00913.triangularLatticeGraph_slowDegree_not_edgeSpawning`:
  triangular lattices `triangularLatticeGraph (n + 1) 101` satisfy `HasSlowDegreeGrowth` and
  violate `HasEdgeSpawning` (`|∂S| ≤ 312`).

## Source correspondence

* Section VI (`main.tex:859, 888`) and Figure 6.
-/

public section

open scoped Matrix
open Filter SimpleGraph

namespace Papers.arxiv_2509_00913

/-! ### 1. Section VI Lattice Illustrations (`grid2dGraph`, `hexagonalLatticeGraph`,
`triangularLatticeGraph`) -/

section LatticeEdgeSpawning

private lemma rect_grid2d_slowDegree_not_edgeSpawning (a : ℕ) :
    HasSlowDegreeGrowth (fun n ↦ grid2dGraph a (n + 5)) ∧
      ¬ HasEdgeSpawning (fun n ↦ grid2dGraph a (n + 5)) := by
  refine ⟨hasSlowDegreeGrowth_of_le_const _ 4 (Eventually.of_forall fun n ↦
      degree_grid2dGraph_le a (n + 5)), ?_⟩
  let S : ∀ n : ℕ, Finset (Fin (a + 1) × Fin (n + 6)) :=
    fun n ↦ Finset.univ.filter fun p ↦ p.2.val < (n + 6) / 2
  have hS_card : ∀ n, (S n).card = (a + 1) * ((n + 6) / 2) := fun n ↦ by
    let T : Finset (Fin (n + 6)) := Finset.univ.filter fun j : Fin (n + 6) ↦ j.val < (n + 6) / 2
    have hST : S n = (Finset.univ : Finset (Fin (a + 1))) ×ˢ T := by
      ext ⟨x, y⟩; simp [S, T]
    have hT : T.card = (n + 6) / 2 := by
      rw [← Fintype.card_fin ((n + 6) / 2), ← Finset.card_univ]
      symm; refine Finset.card_bij (fun j _ ↦ ⟨j.val, by omega⟩)
        (fun j _ ↦ by simp [T])
        (fun _ _ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; exact hv))
        (fun x hx ↦ ⟨⟨x.val, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [hST, Finset.card_product, Finset.card_univ, Fintype.card_fin, hT]
  have hSc_card : ∀ n, (S n)ᶜ.card = (a + 1) * (n + 6 - (n + 6) / 2) := fun n ↦ by
    have h := Finset.card_add_card_compl (S n)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hS_card n] at h
    have hsub : (a + 1) * (n + 6) = (a + 1) * ((n + 6) / 2) + (a + 1) * (n + 6 - (n + 6) / 2) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.div_le_self _ _)]
    omega
  refine not_hasEdgeSpawning_of_sublinear_cut (fun n ↦ grid2dGraph a (n + 5)) ?_
    (by norm_num : (0 : ℝ) < 1 / 3) (C := 4 * ((a + 1 : ℕ) : ℝ)) (by norm_num : (0 : ℝ) < 1)
    S ?_ ?_ ?_
  · simp_rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact Tendsto.const_mul_atTop (by positivity)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 6))
  · exact Eventually.of_forall fun n ↦ by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hS_card n]
      have hnat : (a + 1) * (n + 6) ≤ 3 * ((a + 1) * ((n + 6) / 2)) := by
        rw [mul_left_comm]
        exact Nat.mul_le_mul_left (a + 1) (by omega)
      have hr : (((a + 1) * (n + 6) : ℕ) : ℝ) ≤
          3 * (((a + 1) * ((n + 6) / 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hr ⊢; linarith
  · exact Eventually.of_forall fun n ↦ by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hSc_card n]
      have hnat : (a + 1) * (n + 6) ≤ 3 * ((a + 1) * (n + 6 - (n + 6) / 2)) := by
        rw [mul_left_comm]
        exact Nat.mul_le_mul_left (a + 1) (by omega)
      have hr : (((a + 1) * (n + 6) : ℕ) : ℝ) ≤
          3 * (((a + 1) * (n + 6 - (n + 6) / 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hr ⊢; linarith
  · refine Eventually.of_forall fun n ↦ ?_
    let B : Finset (Fin (a + 1) × Fin (n + 6)) :=
      Finset.univ.filter fun p ↦ p.2.val + 1 = (n + 6) / 2
    have hB_sub : B ⊆ S n := fun p hp ↦ by
      simp only [B, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
    have hB_card : B.card ≤ a + 1 := by
      refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin (a + 1)))) Prod.fst
        (fun _ _ ↦ Finset.mem_univ _)
        (fun x hx y hy h ↦ by
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          exact Prod.ext h (Fin.ext (by omega)))).trans_eq (by simp)
    have hcross : ∀ u ∈ S n, ∀ v ∉ S n, (grid2dGraph a (n + 5)).Adj u v → u ∈ B := by
      intro u hu v hv hadj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rw [grid2dGraph_adj] at hadj
      rcases hadj with ⟨_, hu2⟩ | ⟨hc, _⟩
      · exfalso; apply hv; exact hu2 ▸ hu
      · rw [pathGraph_adj] at hc
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hc with h | h <;> omega
    have hcut := card_edgeBoundaryFinset_le_of_vertexBoundary (grid2dGraph a (n + 5)) (S n) B
      hB_sub hcross fun u _ ↦ degree_grid2dGraph_le a (n + 5) u
    rw [Real.rpow_zero, mul_one]
    exact_mod_cast hcut.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left 4 hB_card)

/-- **Section VI (`grid2dGraph` rectangular `101 × (n + 5)`, `main.tex:888`)**: exhibits slow
degree growth (`d_max ≤ 4`) and violates edge spawning (`|∂S| ≤ 408`). -/
theorem grid2dGraph_rect_slowDegree_not_edgeSpawning :
    HasSlowDegreeGrowth (fun n ↦ grid2dGraph 101 (n + 5)) ∧
      ¬ HasEdgeSpawning (fun n ↦ grid2dGraph 101 (n + 5)) :=
  rect_grid2d_slowDegree_not_edgeSpawning 101

/-- **Section VI (`grid2dGraph` square `2^(n+2) × 2^(n+2)`, `main.tex:859, 888`)**: exhibits slow
degree growth (`d_max ≤ 4`) and violates edge spawning (`|∂S| ≤ 4 * √N`). -/
theorem grid2dGraph_square_slowDegree_not_edgeSpawning :
    let m := fun n : ℕ ↦ 2 ^ (n + 2)
    HasSlowDegreeGrowth (fun n ↦ grid2dGraph (m n - 1) (m n - 1)) ∧
      ¬ HasEdgeSpawning (fun n ↦ grid2dGraph (m n - 1) (m n - 1)) := by
  intro m
  refine ⟨hasSlowDegreeGrowth_of_le_const _ 4 (Eventually.of_forall fun n ↦
      degree_grid2dGraph_le (m n - 1) (m n - 1)), ?_⟩
  have hm4 : ∀ n, 4 ≤ m n := fun n ↦ Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n + 2))
  let S : ∀ n : ℕ, Finset (Fin (m n - 1 + 1) × Fin (m n - 1 + 1)) :=
    fun n ↦ Finset.univ.filter fun p ↦ p.2.val < m n / 2
  have hS_card : ∀ n, (S n).card = m n * (m n / 2) := fun n ↦ by
    have hm1 : m n - 1 + 1 = m n := Nat.sub_add_cancel (by have := hm4 n; omega)
    let T : Finset (Fin (m n - 1 + 1)) := Finset.univ.filter fun j ↦ j.val < m n / 2
    have hST : S n = (Finset.univ : Finset (Fin (m n - 1 + 1))) ×ˢ T := by
      ext ⟨a, b⟩; simp [S, T]
    have hT : T.card = m n / 2 := by
      rw [← Fintype.card_fin (m n / 2), ← Finset.card_univ]; symm
      refine Finset.card_bij (fun j _ ↦ ⟨j.val, by omega⟩) (fun j _ ↦ by simp [T])
        (fun _ _ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; exact hv))
        (fun x hx ↦ ⟨⟨x.val, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [hST, Finset.card_product, Finset.card_univ, Fintype.card_fin, hT, hm1]
  have hSc_card : ∀ n, (S n)ᶜ.card = m n * (m n - m n / 2) := fun n ↦ by
    have hm1 : m n - 1 + 1 = m n := Nat.sub_add_cancel (by have := hm4 n; omega)
    have h := Finset.card_add_card_compl (S n)
    have hcardV : Fintype.card (Fin (m n - 1 + 1) × Fin (m n - 1 + 1)) = m n * m n := by
      rw [Fintype.card_prod, Fintype.card_fin, hm1]
    rw [hcardV, hS_card n] at h
    have hsub : m n * m n = m n * (m n / 2) + m n * (m n - m n / 2) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.div_le_self _ _)]
    omega
  refine not_hasEdgeSpawning_of_sublinear_cut (fun n ↦ grid2dGraph (m n - 1) (m n - 1)) ?_
    (by norm_num : (0 : ℝ) < 1 / 4) (C := (4 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1) S ?_ ?_ ?_
  · have hm_tend : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := by
      simpa [m, Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat 2)
    have htend : Tendsto (fun n ↦ (m n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hm_tend
    refine htend.congr fun n ↦ ?_
    have hm1 : m n - 1 + 1 = m n := Nat.sub_add_cancel (by have := hm4 n; omega)
    rw [Fintype.card_prod, Fintype.card_fin, hm1]; push_cast; ring
  · exact Eventually.of_forall fun n ↦ by
      have hm1 : m n - 1 + 1 = m n := Nat.sub_add_cancel (by have := hm4 n; omega)
      have hcardV : Fintype.card (Fin (m n - 1 + 1) × Fin (m n - 1 + 1)) = m n * m n := by
        rw [Fintype.card_prod, Fintype.card_fin, hm1]
      rw [hcardV, hS_card n]
      have h4 := hm4 n
      have hnat : m n * m n ≤ 4 * (m n * (m n / 2)) := by
        nlinarith [Nat.div_add_mod (m n) 2, Nat.mod_lt (m n) two_pos]
      have hr : ((m n * m n : ℕ) : ℝ) ≤ 4 * ((m n * (m n / 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hr ⊢; linarith
  · exact Eventually.of_forall fun n ↦ by
      have hm1 : m n - 1 + 1 = m n := Nat.sub_add_cancel (by have := hm4 n; omega)
      have hcardV : Fintype.card (Fin (m n - 1 + 1) × Fin (m n - 1 + 1)) = m n * m n := by
        rw [Fintype.card_prod, Fintype.card_fin, hm1]
      rw [hcardV, hSc_card n]
      have h4 := hm4 n
      have hhalf : m n ≤ 2 * (m n - m n / 2) := by
        have := Nat.div_add_mod (m n) 2; omega
      have hnat : m n * m n ≤ 4 * (m n * (m n - m n / 2)) := by nlinarith
      have hr : ((m n * m n : ℕ) : ℝ) ≤ 4 * ((m n * (m n - m n / 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hr ⊢; linarith
  · refine Eventually.of_forall fun n ↦ ?_
    have hm1 : m n - 1 + 1 = m n := Nat.sub_add_cancel (by have := hm4 n; omega)
    let B : Finset (Fin (m n - 1 + 1) × Fin (m n - 1 + 1)) :=
      Finset.univ.filter fun p ↦ p.2.val + 1 = m n / 2
    have hB_sub : B ⊆ S n := fun p hp ↦ by
      simp only [B, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
    have hB_card : B.card ≤ m n := by
      refine (Finset.card_le_card_of_injOn
        (t := (Finset.univ : Finset (Fin (m n - 1 + 1)))) Prod.fst (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb h ↦ by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          exact Prod.ext h (Fin.ext (by omega)))).trans_eq (by simp [hm1])
    have hcross : ∀ u ∈ S n, ∀ v ∉ S n,
        (grid2dGraph (m n - 1) (m n - 1)).Adj u v → u ∈ B := by
      intro u hu v hv hadj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rw [grid2dGraph_adj] at hadj
      rcases hadj with ⟨_, hu2⟩ | ⟨hc, _⟩
      · exfalso; apply hv; exact hu2 ▸ hu
      · rw [pathGraph_adj] at hc
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hc with h | h <;> omega
    have hcut := card_edgeBoundaryFinset_le_of_vertexBoundary
      (grid2dGraph (m n - 1) (m n - 1)) (S n) B hB_sub hcross
      fun u _ ↦ degree_grid2dGraph_le (m n - 1) (m n - 1) u
    have hN_eq : (Fintype.card (Fin (m n - 1 + 1) × Fin (m n - 1 + 1)) : ℝ) = (m n : ℝ) ^ 2 := by
      rw [Fintype.card_prod, Fintype.card_fin, hm1]; push_cast; ring
    have hpow : (m n : ℝ) = (Fintype.card (Fin (m n - 1 + 1) × Fin (m n - 1 + 1)) : ℝ) ^
        (1 / 2 : ℝ) := by
      rw [hN_eq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg _)]
    have hnat : ((grid2dGraph (m n - 1) (m n - 1)).edgeBoundaryFinset (S n)).card ≤ 4 * m n :=
      hcut.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left 4 hB_card)
    rw [← hpow]
    exact_mod_cast hnat

/-- **Section VI (`hexagonalLatticeGraph`, `main.tex:859, 888`)**: exhibits slow degree growth
(`d_max ≤ 3`) and violates edge spawning (`|∂S| ≤ 306`). -/
theorem hexagonalLatticeGraph_slowDegree_not_edgeSpawning :
    HasSlowDegreeGrowth (fun n ↦ hexagonalLatticeGraph (n + 1) 101) ∧
      ¬ HasEdgeSpawning (fun n ↦ hexagonalLatticeGraph (n + 1) 101) := by
  refine ⟨hasSlowDegreeGrowth_of_le_const _ 3 (Eventually.of_forall fun n ↦
      degree_hexagonalLatticeGraph_le (n + 1) 101), ?_⟩
  let S : ∀ n : ℕ, Finset (HexLatticeVertex (n + 1) 101) :=
    fun n ↦ Finset.univ.filter fun p ↦ p.1.1.val ≤ n + 1
  have hok : ∀ (n i : ℕ), 1 ≤ i → i ≤ 2 * (n + 1) → ∀ (j : Fin 102),
      ∃ hi : i < 2 * (n + 1) + 2,
        ((⟨i, hi⟩, j) : Fin (2 * (n + 1) + 2) × Fin 102) ≠ (0, 0) ∧
        ((⟨i, hi⟩, j) : Fin (2 * (n + 1) + 2) × Fin 102) ≠ hexCornerDrop (n + 1) 101 := by
    intro n i hi1 hi2 j
    refine ⟨by omega, fun h ↦ by have := congrArg (fun x ↦ x.1.val) h; simp at this; omega,
      fun h ↦ ?_⟩
    have h1 := congrArg (fun x ↦ x.1.val) h
    have hdrop : (hexCornerDrop (n + 1) 101).1.val = 0 := by
      change (if Even 101 then 2 * (n + 1) + 1 else 0) = 0
      simp [show ¬ Even 101 by decide]
    rw [hdrop] at h1
    dsimp at h1; omega
  refine not_hasEdgeSpawning_of_sublinear_cut (fun n ↦ hexagonalLatticeGraph (n + 1) 101) ?_
    (by norm_num : (0 : ℝ) < 1 / 4) (C := (306 : ℝ)) (by norm_num : (0 : ℝ) < 1) S ?_ ?_ ?_
  · have hN_ge : ∀ n, 204 * ((n + 1 : ℕ) : ℝ) ≤
        (Fintype.card (HexLatticeVertex (n + 1) 101) : ℝ) := fun n ↦ by
      rw [card_hexLatticeVertex (n + 1) (by decide)]
      exact_mod_cast (by omega : 204 * (n + 1) ≤ 2 * (n + 2) * 102 - 2)
    exact tendsto_atTop_mono hN_ge (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  · exact Eventually.of_forall fun n ↦ by
      let φ : Fin (n + 1) × Fin 102 → HexLatticeVertex (n + 1) 101 := fun ⟨k, j⟩ ↦
        ⟨(⟨k.val + 1, by omega⟩, j),
          (hok n (k.val + 1) (by omega) (by omega) j).2⟩
      have hcard : 102 * (n + 1) ≤ (S n).card := by
        rw [show 102 * (n + 1) = (Finset.univ : Finset (Fin (n + 1) × Fin 102)).card by
          simp [Fintype.card_prod, Fintype.card_fin, mul_comm]]
        exact Finset.card_le_card_of_injOn φ
          (fun p _ ↦ by
            simp only [S, φ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Nat.succ_le_of_lt p.1.isLt)
          (fun ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ h ↦ by
            have hv := congrArg Subtype.val h
            dsimp [φ] at hv
            obtain ⟨hk, hj⟩ := Prod.mk.inj hv
            exact Prod.ext (Fin.ext (by have := congrArg Fin.val hk; dsimp at this ⊢; omega)) hj)
      rw [card_hexLatticeVertex (n + 1) (by decide)]
      have hnat : 2 * (n + 1 + 1) * (101 + 1) - 2 ≤ 4 * (S n).card := by omega
      have hr : ((2 * (n + 1 + 1) * (101 + 1) - 2 : ℕ) : ℝ) ≤ 4 * ((S n).card : ℝ) := by
        exact_mod_cast hnat
      linarith
  · exact Eventually.of_forall fun n ↦ by
      let φ : Fin (n + 1) × Fin 102 → HexLatticeVertex (n + 1) 101 := fun ⟨k, j⟩ ↦
        ⟨(⟨n + 2 + k.val, by omega⟩, j),
          (hok n (n + 2 + k.val) (by omega) (by omega) j).2⟩
      have hcard : 102 * (n + 1) ≤ (S n)ᶜ.card := by
        rw [show 102 * (n + 1) = (Finset.univ : Finset (Fin (n + 1) × Fin 102)).card by
          simp [Fintype.card_prod, Fintype.card_fin, mul_comm]]
        exact Finset.card_le_card_of_injOn φ
          (fun p _ ↦ by
            simp only [S, φ, Finset.mem_coe, Finset.mem_compl, Finset.mem_filter,
              Finset.mem_univ, true_and]
            omega)
          (fun ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ h ↦ by
            have hv := congrArg Subtype.val h
            dsimp [φ] at hv
            obtain ⟨hk, hj⟩ := Prod.mk.inj hv
            exact Prod.ext (Fin.ext (by have := congrArg Fin.val hk; dsimp at this ⊢; omega)) hj)
      rw [card_hexLatticeVertex (n + 1) (by decide)]
      have hnat : 2 * (n + 1 + 1) * (101 + 1) - 2 ≤ 4 * (S n)ᶜ.card := by omega
      have hr : ((2 * (n + 1 + 1) * (101 + 1) - 2 : ℕ) : ℝ) ≤ 4 * ((S n)ᶜ.card : ℝ) := by
        exact_mod_cast hnat
      linarith
  · refine Eventually.of_forall fun n ↦ ?_
    let B : Finset (HexLatticeVertex (n + 1) 101) :=
      Finset.univ.filter fun p ↦ p.1.1.val = n + 1
    have hB_sub : B ⊆ S n := fun p hp ↦ by
      simp only [B, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
    have hB_card : B.card ≤ 102 := by
      rw [← Fintype.card_fin 102, ← Finset.card_univ]
      exact Finset.card_le_card_of_injOn (fun p ↦ p.1.2) (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb h ↦ by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          exact Subtype.ext (Prod.ext (Fin.ext (by omega)) h))
    have hcross : ∀ u ∈ S n, ∀ v ∉ S n,
        (hexagonalLatticeGraph (n + 1) 101).Adj u v → u ∈ B := by
      intro u hu v hv hadj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rw [hexagonalLatticeGraph_adj] at hadj
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hadj with ⟨h1 | h1, _⟩ | ⟨h1, _⟩
      · omega
      · omega
      · exfalso; apply hv; rw [← h1]; exact hu
    have hcut := card_edgeBoundaryFinset_le_of_vertexBoundary
      (hexagonalLatticeGraph (n + 1) 101) (S n) B hB_sub hcross
      fun u _ ↦ degree_hexagonalLatticeGraph_le (n + 1) 101 u
    rw [Real.rpow_zero, mul_one]
    exact_mod_cast hcut.trans (Nat.mul_le_mul_right 3 hB_card)

/-- **Section VI (`triangularLatticeGraph`, `main.tex:859, 888`)**: exhibits slow degree growth
(`d_max ≤ 6`) and violates edge spawning (`|∂S| ≤ 312`). -/
theorem triangularLatticeGraph_slowDegree_not_edgeSpawning :
    HasSlowDegreeGrowth (fun n ↦ triangularLatticeGraph (n + 1) 101) ∧
      ¬ HasEdgeSpawning (fun n ↦ triangularLatticeGraph (n + 1) 101) := by
  refine ⟨hasSlowDegreeGrowth_of_le_const _ 6 (Eventually.of_forall fun n ↦
      degree_triangularLatticeGraph_le (n + 1) 101), ?_⟩
  let S : ∀ n : ℕ, Finset (TriLatticeVertex (n + 1) 101) :=
    fun n ↦ Finset.univ.filter fun p ↦ p.1.1.val ≤ (n + 1) / 2
  have hcol51 : ∀ i : ℕ, ∀ j : Fin 51, j.val < (101 + 3 - i % 2) / 2 := fun i j ↦ by
    have := Nat.mod_lt i two_pos; omega
  refine not_hasEdgeSpawning_of_sublinear_cut (fun n ↦ triangularLatticeGraph (n + 1) 101) ?_
    (by norm_num : (0 : ℝ) < 1 / 5) (C := (312 : ℝ)) (by norm_num : (0 : ℝ) < 1) S ?_ ?_ ?_
  · have hN_ge : ∀ n, 51 * ((n + 2 : ℕ) : ℝ) ≤
        (Fintype.card (TriLatticeVertex (n + 1) 101) : ℝ) := fun n ↦ by
      rw [card_triLatticeVertex (n + 1) 101]
      exact_mod_cast (by omega : 51 * (n + 2) ≤ ((n + 2) * 103 + 1) / 2)
    exact tendsto_atTop_mono hN_ge (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  · filter_upwards [eventually_ge_atTop 4] with n hn
    let k := (n + 1) / 2 + 1
    let φ : Fin k × Fin 51 → TriLatticeVertex (n + 1) 101 := fun ⟨a, j⟩ ↦
      ⟨(⟨a.val, by have := a.isLt; dsimp [k] at this; omega⟩, ⟨j.val, by omega⟩), hcol51 a.val j⟩
    have hcard : 51 * k ≤ (S n).card := by
      rw [show 51 * k = (Finset.univ : Finset (Fin k × Fin 51)).card by
        simp [Fintype.card_prod, Fintype.card_fin, mul_comm]]
      exact Finset.card_le_card_of_injOn φ
        (fun p _ ↦ by
          have := p.1.isLt
          simp only [S, φ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp [k] at this; omega)
        (fun ⟨a₁, j₁⟩ _ ⟨a₂, j₂⟩ _ h ↦ by
          have hv := congrArg Subtype.val h
          dsimp [φ] at hv
          obtain ⟨ha, hj⟩ := Prod.mk.inj hv
          exact Prod.ext (Fin.ext (by have := congrArg Fin.val ha; dsimp at this ⊢; omega))
            (Fin.ext (by have := congrArg Fin.val hj; dsimp at this ⊢; omega)))
    rw [card_triLatticeVertex (n + 1) 101]
    have hnat : ((n + 2) * 103 + 1) / 2 ≤ 5 * (S n).card := by dsimp [k] at hcard; omega
    have hr : ((((n + 2) * 103 + 1) / 2 : ℕ) : ℝ) ≤ 5 * ((S n).card : ℝ) := by exact_mod_cast hnat
    linarith
  · filter_upwards [eventually_ge_atTop 4] with n hn
    let k := n + 1 - (n + 1) / 2
    let φ : Fin k × Fin 51 → TriLatticeVertex (n + 1) 101 := fun ⟨a, j⟩ ↦
      ⟨(⟨(n + 1) / 2 + 1 + a.val, by have := a.isLt; dsimp [k] at this; omega⟩,
        ⟨j.val, by omega⟩), hcol51 ((n + 1) / 2 + 1 + a.val) j⟩
    have hcard : 51 * k ≤ (S n)ᶜ.card := by
      rw [show 51 * k = (Finset.univ : Finset (Fin k × Fin 51)).card by
        simp [Fintype.card_prod, Fintype.card_fin, mul_comm]]
      exact Finset.card_le_card_of_injOn φ
        (fun p _ ↦ by
          simp only [S, φ, Finset.mem_coe, Finset.mem_compl, Finset.mem_filter,
            Finset.mem_univ, true_and]
          omega)
        (fun ⟨a₁, j₁⟩ _ ⟨a₂, j₂⟩ _ h ↦ by
          have hv := congrArg Subtype.val h
          dsimp [φ] at hv
          obtain ⟨ha, hj⟩ := Prod.mk.inj hv
          exact Prod.ext (Fin.ext (by have := congrArg Fin.val ha; dsimp at this ⊢; omega))
            (Fin.ext (by have := congrArg Fin.val hj; dsimp at this ⊢; omega)))
    rw [card_triLatticeVertex (n + 1) 101]
    have hnat : ((n + 2) * 103 + 1) / 2 ≤ 5 * (S n)ᶜ.card := by dsimp [k] at hcard; omega
    have hr : ((((n + 2) * 103 + 1) / 2 : ℕ) : ℝ) ≤ 5 * ((S n)ᶜ.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  · refine Eventually.of_forall fun n ↦ ?_
    let B : Finset (TriLatticeVertex (n + 1) 101) :=
      Finset.univ.filter fun p ↦ p.1.1.val = (n + 1) / 2
    have hB_sub : B ⊆ S n := fun p hp ↦ by
      simp only [B, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
    have hB_card : B.card ≤ 52 := by
      rw [← Fintype.card_fin 52, ← Finset.card_univ]
      exact Finset.card_le_card_of_injOn (fun p ↦ ⟨p.1.2.val, by have := p.2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb h ↦ by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hj := congrArg Fin.val h; dsimp at hj
          exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext hj)))
    have hcross : ∀ u ∈ S n, ∀ v ∉ S n,
        (triangularLatticeGraph (n + 1) 101).Adj u v → u ∈ B := by
      intro u hu v hv hadj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rw [triangularLatticeGraph_adj] at hadj
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exfalso; apply hv; rw [← h1]; exact hu
      · omega
      · omega
    have hcut := card_edgeBoundaryFinset_le_of_vertexBoundary
      (triangularLatticeGraph (n + 1) 101) (S n) B hB_sub hcross
      fun u _ ↦ degree_triangularLatticeGraph_le (n + 1) 101 u
    rw [Real.rpow_zero, mul_one]
    exact_mod_cast hcut.trans (Nat.mul_le_mul_right 6 hB_card)

end LatticeEdgeSpawning

end Papers.arxiv_2509_00913

end
