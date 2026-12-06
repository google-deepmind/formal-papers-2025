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

public import Papers.arxiv_2509_00913.UniversalSpectralBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Table III Classifications: 2D Grids and Hexagonal & Triangular Lattices

This module formalizes the unconditional deterministic condition-number and advantage
classifications for 2D grids, hexagonal lattices, and triangular lattices (both the asymptotic
fixed-width regime and the Section S.4 finite-horizon linear-fit regime) from Table III
of Shetty et al., *"Do quantum linear solvers offer advantage for networks-based system of linear
equations?"* (`arXiv:2509.00913v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00913.grid2dGraph_rect_no_advantage`,
  `Papers.arxiv_2509_00913.grid2dGraph_square_advantage`:
  rectangular (`Nil, Nil, Nil`) and square (`Nil, Exp, Exp`) 2D grids.
* `Papers.arxiv_2509_00913.hexagonalLatticeGraph_quadratic_condition`,
  `Papers.arxiv_2509_00913.hexagonalLatticeGraph_no_advantage`:
  $\Omega(N^2)$ condition-number lower bound and `Nil, Nil, Nil` for `hexagonalLatticeGraph`.
* `Papers.arxiv_2509_00913.triangularLatticeGraph_quadratic_condition`,
  `Papers.arxiv_2509_00913.triangularLatticeGraph_asymptotic_no_advantage`,
  `Papers.arxiv_2509_00913.triangularLatticeGraph_not_linear_condition`,
  `Papers.arxiv_2509_00913.triangularLatticeGraph_linear_regime_advantage`:
  asymptotic fixed-width `Nil, Nil, Nil` correction, formal refutation of `O(N)` scaling, and
  finite-horizon linear-fit `Nil, Exp, Exp` regime for `triangularLatticeGraph`.

## Source correspondence

* Table III, Section IV.B.2 (`main.tex:624`), Section S.4 horizon discussion (`main.tex:1231`),
  and Section S.5.A.1.
-/

public section

open scoped Matrix
open Filter SimpleGraph

namespace Papers.arxiv_2509_00913

/-! ### 1. 2D Grids (`Grid 2d (No)` rectangular and square) and Lattices -/

section GridsAndLattices

/-- **Table III (`Grid 2d (No)` rectangular `101 × (n + 5)`)**: `Nil, Nil, Nil`. -/
theorem grid2dGraph_rect_no_advantage :
    let N := fun n : ℕ ↦ (systemSize ((grid2dGraph 101 (n + 5)).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((grid2dGraph 101 (n + 5)).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((grid2dGraph 101 (n + 5)).lapMatrix ℝ)
    HasNoHhlAdvantage N s κ ∧ HasNoCksOneAdvantage N s κ ∧ HasNoDreamQlsAdvantage N s κ := by
  intro N s κ
  have hN_eq : ∀ n, N n = 102 * ((n + 6 : ℕ) : ℝ) := fun n ↦ by
    change (systemSize _ : ℝ) = _
    rw [systemSize_lapMatrix_grid2dGraph]; push_cast; ring
  have hs_eq : ∀ n, s n = 5 := fun n ↦ by
    dsimp [s]; rw [matrixSparsity_lapMatrix_grid2dGraph (by decide) (by omega)]; norm_num
  have hN_tend : Tendsto N atTop atTop := by
    rw [show N = fun n : ℕ ↦ 102 * ((n + 6 : ℕ) : ℝ) from funext hN_eq]
    exact Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 6))
  have hc : (0 : ℝ) < 2 / (102 ^ 2 * Real.pi ^ 2) := by positivity
  refine no_advantage_of_bounded_sparsity_and_quad_kappa (C := 5) hc hN_tend
    (Eventually.of_forall fun n ↦ by rw [hs_eq n]; norm_num)
    (Eventually.of_forall fun n ↦ by rw [hs_eq n])
    (Eventually.of_forall fun n ↦ ?_)
  have hge := finiteConditionNumber_lapMatrix_grid2dGraph_ge 101 (c := n + 5) (by omega)
  have hcast : ((n + 5 : ℕ) : ℝ) + 1 = ((n + 6 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at hge
  calc (2 / (102 ^ 2 * Real.pi ^ 2)) * N n ^ 2
      = 2 * ((n + 6 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2 := by rw [hN_eq n]; ring
    _ ≤ κ n := hge

/-- **Table III (`Grid 2d graph (r = c) (No)` square)**: `Nil, Exp, Exp`. -/
theorem grid2dGraph_square_advantage :
    let m := fun n : ℕ ↦ 2 ^ (n + 2)
    let N := fun n : ℕ ↦ (systemSize ((grid2dGraph (m n - 1) (m n - 1)).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((grid2dGraph (m n - 1) (m n - 1)).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((grid2dGraph (m n - 1) (m n - 1)).lapMatrix ℝ)
    HasNoHhlAdvantage N s κ ∧ HasCksOneAdvantage N s κ ∧ HasDreamQlsAdvantage N s κ := by
  intro m N s κ
  have hm4 : ∀ n, 4 ≤ m n := fun n ↦ by
    dsimp [m]
    exact Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n + 2))
  have hN_eq : ∀ n, N n = ((m n : ℝ) ^ 2) := fun n ↦ by
    change (systemSize _ : ℝ) = _
    rw [systemSize_lapMatrix_grid2dGraph, Nat.sub_add_cancel (by have := hm4 n; omega)]
    push_cast; ring
  have hs_eq : ∀ n, s n = 5 := fun n ↦ by
    dsimp [s]
    rw [matrixSparsity_lapMatrix_grid2dGraph (by have := hm4 n; omega) (by have := hm4 n; omega)]
    norm_num
  have hN_tend : Tendsto N atTop atTop := by
    rw [show N = fun n : ℕ ↦ ((m n : ℝ) ^ 2) from funext hN_eq]
    have hm_tend : Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop := by
      simpa [m, Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat 2)
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hm_tend
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := Eventually.of_forall fun n ↦ by rw [hs_eq n]; norm_num
  have hs_bd : ∀ᶠ n in atTop, s n ≤ 5 * N n ^ (0 : ℝ) :=
    Eventually.of_forall fun n ↦ by rw [hs_eq n, Real.rpow_zero, mul_one]
  have hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n := Eventually.of_forall fun n ↦ by
    have _ : Nontrivial (Fin (m n - 1 + 1) × Fin (m n - 1 + 1)) :=
      ⟨⟨(0, 0), (0, ⟨1, by have := hm4 n; omega⟩), by simp [Fin.ext_iff]⟩⟩
    exact one_le_finiteConditionNumber_lapMatrix_of_connected _ (grid2dGraph_connected _ _)
  have hκ_lo : ∀ᶠ n in atTop, (2 / Real.pi ^ 2) * N n ≤ κ n := Eventually.of_forall fun n ↦ by
    have hge := finiteConditionNumber_lapMatrix_grid2dGraph_square_ge (n := m n)
      (by have := hm4 n; omega)
    rw [← hN_eq n] at hge
    exact (show 2 / Real.pi ^ 2 * N n = 2 * N n / Real.pi ^ 2 by ring).le.trans hge
  have hκ_hi : ∀ᶠ n in atTop, κ n ≤ 5 * N n ^ (2 - (1 : ℝ)) := Eventually.of_forall fun n ↦ by
    have hnt : Nontrivial (Fin (m n - 1 + 1) × Fin (m n - 1 + 1)) :=
      ⟨⟨(0, 0), (0, ⟨1, by have := hm4 n; omega⟩), by simp [Fin.ext_iff]⟩⟩
    have hκ_def : κ n = (grid2dGraph (m n - 1) (m n - 1)).maxLapEigenvalue /
        (grid2dGraph (m n - 1) (m n - 1)).algebraicConnectivity := by
      dsimp [κ]
      rw [@finiteConditionNumber_lapMatrix_of_connected _ _ _ hnt _ _
        (grid2dGraph_connected _ _)]
    have hmax : (grid2dGraph (m n - 1) (m n - 1)).maxLapEigenvalue ≤ 8 := by
      have h8 := maxLapEigenvalue_le_two_mul_of_forall_degree_le
        (grid2dGraph (m n - 1) (m n - 1)) (degree_grid2dGraph_le _ _)
      calc (grid2dGraph (m n - 1) (m n - 1)).maxLapEigenvalue
          ≤ 2 * ((4 : ℕ) : ℝ) := h8
        _ = 8 := by norm_num
    have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by have := hm4 n; omega)
    have harg_nn : 0 ≤ Real.pi / (2 * (m n : ℝ)) := by positivity
    have harg_le : Real.pi / (2 * (m n : ℝ)) ≤ Real.pi / 2 := by
      have hm1 : (1 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast (by have := hm4 n; omega : 1 ≤ m n)
      exact div_le_div_of_nonneg_left Real.pi_nonneg zero_lt_two (by linarith)
    have hsin : (1 : ℝ) / (m n : ℝ) ≤ Real.sin (Real.pi / (2 * (m n : ℝ))) := by
      have h := Real.mul_le_sin harg_nn harg_le
      rwa [show 2 / Real.pi * (Real.pi / (2 * (m n : ℝ))) = 1 / (m n : ℝ) by
        field_simp [Real.pi_ne_zero, hm_pos.ne']] at h
    have hac : (4 : ℝ) / N n ≤ (grid2dGraph (m n - 1) (m n - 1)).algebraicConnectivity := by
      rw [algebraicConnectivity_grid2dGraph_square (by have := hm4 n; omega), hN_eq n]
      have hsq : ((1 : ℝ) / (m n : ℝ)) ^ 2 ≤
          Real.sin (Real.pi / (2 * (m n : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin 2
      have h4 := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)
      rwa [show 4 * ((1 : ℝ) / (m n : ℝ)) ^ 2 = 4 / (m n : ℝ) ^ 2 by ring] at h4
    have h4N_pos : (0 : ℝ) < 4 / N n := by rw [hN_eq n]; positivity
    have hκ2 : κ n ≤ 2 * N n := by
      rw [hκ_def]
      refine (div_le_div₀ (by norm_num) hmax h4N_pos hac).trans_eq ?_
      have hNne : N n ≠ 0 := by rw [hN_eq n]; positivity
      field_simp [hNne]; norm_num
    rw [show (2 - (1 : ℝ)) = 1 by norm_num, Real.rpow_one]
    have hN0 : 0 ≤ N n := by rw [hN_eq n]; positivity
    linarith
  exact nil_exp_exp_of_subquad_bounded_kappa (by positivity) one_pos le_rfl (by norm_num)
    hN_tend hs1 hκ1 hs_bd hκ_lo hκ_hi

/-- **Quadratic $\Omega(N^2)$ condition-number lower bound** for `hexagonalLatticeGraph r 101`
(`2 ≤ r`). -/
theorem hexagonalLatticeGraph_quadratic_condition {r : ℕ} (hr : 2 ≤ r) :
    ((4 : ℝ) / (243 * 459 ^ 2)) * (Fintype.card (HexLatticeVertex r 101) : ℝ) ^ 2 ≤
      finiteConditionNumber ((hexagonalLatticeGraph r 101).lapMatrix ℝ) := by
  let G := hexagonalLatticeGraph r 101
  let f : HexLatticeVertex r 101 → ℝ := fun p ↦ (p.1.1.val : ℝ)
  have hlip : ∀ p q : HexLatticeVertex r 101, G.Adj p q → |f p - f q| ≤ 1 := by
    intro p q hpq
    rw [hexagonalLatticeGraph_adj] at hpq
    rcases hpq with ⟨h1 | h1, _⟩ | ⟨h1, _⟩
    · simp only [f]; rw [← h1]; push_cast; norm_num
    · simp only [f]; rw [← h1]; push_cast; norm_num
    · simp only [f, h1, sub_self, abs_zero]; norm_num
  let S₁ : Finset (HexLatticeVertex r 101) :=
    Finset.univ.filter fun p ↦ 1 ≤ p.1.1.val ∧ p.1.1.val ≤ r / 2
  let S₂ : Finset (HexLatticeVertex r 101) :=
    Finset.univ.filter fun p ↦ 3 * (r / 2) ≤ p.1.1.val ∧ p.1.1.val ≤ 2 * r
  have hok : ∀ i : ℕ, 1 ≤ i → ∀ (hi2 : i < 2 * r + 2), ∀ j : Fin 102,
      ((⟨i, hi2⟩, j) : Fin (2 * r + 2) × Fin 102) ≠ (0, 0) ∧
      ((⟨i, hi2⟩, j) : Fin (2 * r + 2) × Fin 102) ≠ hexCornerDrop r 101 := by
    intro i hi1 hi2 j
    refine ⟨fun h ↦ by have := congrArg (fun x ↦ x.1.val) h; simp at this; omega, fun h ↦ ?_⟩
    have h1 := congrArg (fun x ↦ x.1.val) h
    have hdrop : (hexCornerDrop r 101).1.val = 0 := by
      change (if Even 101 then 2 * r + 1 else 0) = 0
      simp [show ¬ Even 101 by decide]
    rw [hdrop] at h1
    dsimp at h1; omega
  have hS₁_card : 102 * (r / 2) ≤ S₁.card := by
    let φ : Fin (r / 2) × Fin 102 → HexLatticeVertex r 101 := fun ⟨k, j⟩ ↦
      ⟨(⟨k.val + 1, by omega⟩, j), hok (k.val + 1) (by omega) (by omega) j⟩
    have hbij : (Finset.univ : Finset (Fin (r / 2) × Fin 102)).card ≤ S₁.card :=
      Finset.card_le_card_of_injOn φ
        (fun ⟨k, j⟩ _ ↦ by
          simp only [S₁, φ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          omega)
        (fun ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ h ↦ by
          have hv := congrArg Subtype.val h
          dsimp [φ] at hv
          obtain ⟨hk, hj⟩ := Prod.mk.inj hv
          exact Prod.ext (Fin.ext (by have := congrArg Fin.val hk; dsimp at this ⊢; omega)) hj)
    simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using hbij
  have hS₂_card : 102 * (r / 2) ≤ S₂.card := by
    let φ : Fin (r / 2) × Fin 102 → HexLatticeVertex r 101 := fun ⟨k, j⟩ ↦
      ⟨(⟨3 * (r / 2) + k.val, by omega⟩, j),
        hok (3 * (r / 2) + k.val) (by omega) (by omega) j⟩
    have hbij : (Finset.univ : Finset (Fin (r / 2) × Fin 102)).card ≤ S₂.card :=
      Finset.card_le_card_of_injOn φ
        (fun ⟨k, j⟩ _ ↦ by
          simp only [S₂, φ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          omega)
        (fun ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ h ↦ by
          have hv := congrArg Subtype.val h
          dsimp [φ] at hv
          obtain ⟨hk, hj⟩ := Prod.mk.inj hv
          exact Prod.ext (Fin.ext (by have := congrArg Fin.val hk; dsimp at this ⊢; omega)) hj)
    simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using hbij
  have hr2 : 1 ≤ r / 2 := by omega
  have hN_le : (Fintype.card (HexLatticeVertex r 101) : ℝ) ≤ 918 * ((r / 2 : ℕ) : ℝ) := by
    rw [card_hexLatticeVertex r (by decide)]
    exact_mod_cast (by omega : 2 * (r + 1) * (101 + 1) - 2 ≤ 918 * (r / 2))
  have hs1r : (102 : ℝ) * ((r / 2 : ℕ) : ℝ) ≤ (S₁.card : ℝ) := by exact_mod_cast hS₁_card
  have hs2r : (102 : ℝ) * ((r / 2 : ℕ) : ℝ) ≤ (S₂.card : ℝ) := by exact_mod_cast hS₂_card
  have hba : ((3 * (r / 2) : ℕ) : ℝ) - ((r / 2 : ℕ) : ℝ) = 2 * ((r / 2 : ℕ) : ℝ) := by
    push_cast; ring
  have hadj : G.Adj
      ⟨(⟨1, by omega⟩, ⟨0, by decide⟩), hok 1 (by omega) (by omega) ⟨0, by decide⟩⟩
      ⟨(⟨2, by omega⟩, ⟨0, by decide⟩), hok 2 (by omega) (by omega) ⟨0, by decide⟩⟩ := by
    simp [G, hexagonalLatticeGraph_adj]
  have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (by omega : 0 < S₁.card)
  have hS₂_ne : S₂.Nonempty := Finset.card_pos.mp (by omega : 0 < S₂.card)
  have hf₁ : ∀ p ∈ S₁, f p ≤ ((r / 2 : ℕ) : ℝ) := fun p hp ↦ by
    dsimp only [f]; exact_mod_cast (Finset.mem_filter.mp hp).2.2
  have hf₂ : ∀ p ∈ S₂, ((3 * (r / 2) : ℕ) : ℝ) ≤ f p := fun p hp ↦ by
    dsimp only [f]; exact_mod_cast (Finset.mem_filter.mp hp).2.1
  have hab : ((r / 2 : ℕ) : ℝ) < ((3 * (r / 2) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : r / 2 < 3 * (r / 2))
  have hres := finiteConditionNumber_ge_quad_of_lipschitz G
    (hexagonalLatticeGraph_connected (by omega) (by decide)) hadj hlip (by decide)
    (degree_hexagonalLatticeGraph_le r 101) hab hS₁_ne hS₂_ne hf₁ hf₂
    (by norm_num : (0 : ℝ) < 1 / 9) (by norm_num : (0 : ℝ) < 1 / 9)
    (by norm_num : (0 : ℝ) < 1 / 459)
    (by linarith) (by linarith) (by rw [hba]; linarith)
  refine le_trans (le_of_eq (by ring)) hres

/-- **Table III (`Hexagonal lattice (No)`)**: `Nil, Nil, Nil`. -/
theorem hexagonalLatticeGraph_no_advantage :
    let N := fun n : ℕ ↦ (systemSize ((hexagonalLatticeGraph (n + 1) 101).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((hexagonalLatticeGraph (n + 1) 101).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((hexagonalLatticeGraph (n + 1) 101).lapMatrix ℝ)
    HasNoHhlAdvantage N s κ ∧ HasNoCksOneAdvantage N s κ ∧ HasNoDreamQlsAdvantage N s κ := by
  intro N s κ
  have hN_eq : ∀ n, N n = ((2 * (n + 2) * 102 - 2 : ℕ) : ℝ) := fun n ↦ by
    change (systemSize _ : ℝ) = _
    rw [systemSize_eq_card, card_hexLatticeVertex (n + 1) (by decide)]
  have hN_ge : ∀ n, 204 * ((n + 1 : ℕ) : ℝ) ≤ N n := fun n ↦ by
    rw [hN_eq n]; exact_mod_cast (by omega : 204 * (n + 1) ≤ 2 * (n + 2) * 102 - 2)
  have hN_tend : Tendsto N atTop atTop :=
    tendsto_atTop_mono hN_ge (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hne : ∀ n, hexagonalLatticeGraph (n + 1) 101 ≠ ⊥ := fun n hbot ↦ by
    have hdrop : (hexCornerDrop (n + 1) 101).1.val = 0 := by
      change (if Even 101 then 2 * (n + 1) + 1 else 0) = 0
      simp [show ¬ Even 101 by decide]
    let p₀ : HexLatticeVertex (n + 1) 101 := ⟨(⟨1, by omega⟩, ⟨0, by decide⟩),
      ⟨fun h ↦ by have h1 := congrArg (fun x ↦ x.1.val) h; simp at h1, fun h ↦ by
        have h1 := congrArg (fun x ↦ x.1.val) h
        rw [hdrop] at h1; change 1 = 0 at h1; exact one_ne_zero h1⟩⟩
    let p₁ : HexLatticeVertex (n + 1) 101 := ⟨(⟨2, by omega⟩, ⟨0, by decide⟩),
      ⟨fun h ↦ by have h1 := congrArg (fun x ↦ x.1.val) h; simp at h1, fun h ↦ by
        have h1 := congrArg (fun x ↦ x.1.val) h
        rw [hdrop] at h1; change 2 = 0 at h1; exact absurd h1 (by decide)⟩⟩
    have hadj : (hexagonalLatticeGraph (n + 1) 101).Adj p₀ p₁ := by
      simp [hexagonalLatticeGraph_adj, p₀, p₁]
    rw [hbot] at hadj; exact hadj
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := Eventually.of_forall fun n ↦ by
    dsimp [s]; rw [matrixSparsity_lapMatrix_simpleGraph_of_ne_bot _ (hne n)]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hs_bd : ∀ᶠ n in atTop, s n ≤ 4 := Eventually.of_forall fun n ↦ by
    dsimp [s]; exact_mod_cast matrixSparsity_lapMatrix_hexagonalLatticeGraph_le (n + 1) 101
  have hκ_bd : ∀ᶠ n in atTop, ((4 : ℝ) / (243 * 459 ^ 2)) * N n ^ 2 ≤ κ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa [N, systemSize_eq_card] using hexagonalLatticeGraph_quadratic_condition (r := n + 1)
      (by omega)
  exact no_advantage_of_bounded_sparsity_and_quad_kappa (by positivity) hN_tend hs1 hs_bd hκ_bd

/-- **Quadratic $\Omega(N^2)$ asymptotic condition-number lower bound** for
`triangularLatticeGraph r 101` (`5 ≤ r`). -/
theorem triangularLatticeGraph_quadratic_condition {r : ℕ} (hr : 5 ≤ r) :
    ((1 : ℝ) / 1622400) * (Fintype.card (TriLatticeVertex r 101) : ℝ) ^ 2 ≤
      finiteConditionNumber ((triangularLatticeGraph r 101).lapMatrix ℝ) := by
  let G := triangularLatticeGraph r 101
  let f : TriLatticeVertex r 101 → ℝ := fun p ↦ (p.1.1.val : ℝ)
  have hlip : ∀ p q : TriLatticeVertex r 101, G.Adj p q → |f p - f q| ≤ 1 := by
    intro p q hpq
    rw [triangularLatticeGraph_adj] at hpq
    rcases hpq with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · simp only [f, h1, sub_self, abs_zero]; norm_num
    · simp only [f]; rw [← h1]; push_cast; norm_num
    · simp only [f]; rw [← h1]; push_cast; norm_num
  let k := (r + 1) / 3
  have hk2 : 2 ≤ k := by omega
  let S₁ : Finset (TriLatticeVertex r 101) := Finset.univ.filter fun p ↦ p.1.1.val ≤ k - 1
  let S₂ : Finset (TriLatticeVertex r 101) := Finset.univ.filter fun p ↦ 2 * k ≤ p.1.1.val
  have hcol51 : ∀ i : ℕ, ∀ j : Fin 51, j.val < (101 + 3 - i % 2) / 2 := fun i j ↦ by
    have := Nat.mod_lt i two_pos; omega
  have hS₁_card : 51 * k ≤ S₁.card := by
    let φ : Fin k × Fin 51 → TriLatticeVertex r 101 := fun ⟨a, j⟩ ↦
      ⟨(⟨a.val, by omega⟩, ⟨j.val, by omega⟩), hcol51 a.val j⟩
    have hbij : (Finset.univ : Finset (Fin k × Fin 51)).card ≤ S₁.card :=
      Finset.card_le_card_of_injOn φ
        (fun ⟨a, j⟩ _ ↦ by
          simp only [S₁, φ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          omega)
        (fun ⟨a₁, j₁⟩ _ ⟨a₂, j₂⟩ _ h ↦ by
          have hv := congrArg Subtype.val h
          dsimp [φ] at hv
          obtain ⟨ha, hj⟩ := Prod.mk.inj hv
          exact Prod.ext (Fin.ext (by have := congrArg Fin.val ha; dsimp at this; omega))
            (Fin.ext (by have := congrArg Fin.val hj; dsimp at this; omega)))
    simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using hbij
  have hS₂_card : 51 * k ≤ S₂.card := by
    let φ : Fin k × Fin 51 → TriLatticeVertex r 101 := fun ⟨a, j⟩ ↦
      ⟨(⟨2 * k + a.val, by omega⟩, ⟨j.val, by omega⟩), hcol51 (2 * k + a.val) j⟩
    have hbij : (Finset.univ : Finset (Fin k × Fin 51)).card ≤ S₂.card :=
      Finset.card_le_card_of_injOn φ
        (fun ⟨a, j⟩ _ ↦ by
          simp only [S₂, φ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          omega)
        (fun ⟨a₁, j₁⟩ _ ⟨a₂, j₂⟩ _ h ↦ by
          have hv := congrArg Subtype.val h
          dsimp [φ] at hv
          obtain ⟨ha, hj⟩ := Prod.mk.inj hv
          exact Prod.ext (Fin.ext (by have := congrArg Fin.val ha; dsimp at this ⊢; omega))
            (Fin.ext (by have := congrArg Fin.val hj; dsimp at this ⊢; omega)))
    simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using hbij
  have hN_le : (Fintype.card (TriLatticeVertex r 101) : ℝ) ≤ 208 * (k : ℝ) := by
    rw [card_triLatticeVertex r 101]
    exact_mod_cast (by omega : ((r + 1) * (101 + 2) + 1) / 2 ≤ 208 * k)
  have hs1r : (51 : ℝ) * (k : ℝ) ≤ (S₁.card : ℝ) := by exact_mod_cast hS₁_card
  have hs2r : (51 : ℝ) * (k : ℝ) ≤ (S₂.card : ℝ) := by exact_mod_cast hS₂_card
  have hba : ((2 * k : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
  have h00 : (0 : ℕ) < (101 + 3 - (⟨0, by omega⟩ : Fin (r + 1)).val % 2) / 2 := by
    simp
  have h10 : (0 : ℕ) < (101 + 3 - (⟨1, by omega⟩ : Fin (r + 1)).val % 2) / 2 := by
    simp
  have hadj : G.Adj
      ⟨(⟨0, by omega⟩, ⟨0, by decide⟩), h00⟩
      ⟨(⟨1, by omega⟩, ⟨0, by decide⟩), h10⟩ := by
    change (triangularLatticeGraph r 101).Adj _ _
    rw [triangularLatticeGraph_adj]
    exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩)
  have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (by omega : 0 < S₁.card)
  have hS₂_ne : S₂.Nonempty := Finset.card_pos.mp (by omega : 0 < S₂.card)
  have hf₁ : ∀ p ∈ S₁, f p ≤ ((k - 1 : ℕ) : ℝ) := fun p hp ↦ by
    dsimp only [f]; exact_mod_cast (Finset.mem_filter.mp hp).2
  have hf₂ : ∀ p ∈ S₂, ((2 * k : ℕ) : ℝ) ≤ f p := fun p hp ↦ by
    dsimp only [f]; exact_mod_cast (Finset.mem_filter.mp hp).2
  have hab : ((k - 1 : ℕ) : ℝ) < ((2 * k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k - 1 < 2 * k)
  have hres := finiteConditionNumber_ge_quad_of_lipschitz G
    (triangularLatticeGraph_connected r 101) hadj hlip (by decide)
    (degree_triangularLatticeGraph_le r 101) hab hS₁_ne hS₂_ne hf₁ hf₂
    (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (0 : ℝ) < 1 / 5)
    (by norm_num : (0 : ℝ) < 1 / 208)
    (by linarith) (by linarith) (by rw [hba]; linarith)
  refine le_trans (le_of_eq (by ring)) hres

private lemma triangularLatticeGraph_101_ne_bot (n : ℕ) :
    triangularLatticeGraph (n + 1) 101 ≠ ⊥ := by
  intro hbot
  have h00 : (0 : ℕ) < (101 + 3 - (⟨0, by omega⟩ : Fin (n + 2)).val % 2) / 2 := by simp
  have h10 : (0 : ℕ) < (101 + 3 - (⟨1, by omega⟩ : Fin (n + 2)).val % 2) / 2 := by simp
  let p₀ : TriLatticeVertex (n + 1) 101 := ⟨(⟨0, by omega⟩, ⟨0, by decide⟩), h00⟩
  let p₁ : TriLatticeVertex (n + 1) 101 := ⟨(⟨1, by omega⟩, ⟨0, by decide⟩), h10⟩
  have hadj : (triangularLatticeGraph (n + 1) 101).Adj p₀ p₁ := by
    rw [triangularLatticeGraph_adj]
    exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩)
  rw [hbot] at hadj
  exact hadj

private lemma triangularLatticeGraph_101_systemSize_tendsto :
    Tendsto
      (fun n : ℕ ↦ (systemSize ((triangularLatticeGraph (n + 1) 101).lapMatrix ℝ) : ℝ))
      atTop atTop := by
  have hN_ge : ∀ n : ℕ, 51 * ((n + 2 : ℕ) : ℝ) ≤
      (systemSize ((triangularLatticeGraph (n + 1) 101).lapMatrix ℝ) : ℝ) := fun n ↦ by
    rw [systemSize_eq_card, card_triLatticeVertex]
    exact_mod_cast (by omega : 51 * (n + 2) ≤ ((n + 2) * 103 + 1) / 2)
  exact tendsto_atTop_mono hN_ge (Tendsto.const_mul_atTop (by norm_num)
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))

/-- **Asymptotic Table III correction (`Triangular lattice (No)`)**: beyond the finite `r ≤ 100`
horizon (`main.tex:624, 1231`), fixed-width `c = 101` gives `κ = Ω(N^2)` and `Nil, Nil, Nil`. -/
theorem triangularLatticeGraph_asymptotic_no_advantage :
    let N := fun n : ℕ ↦ (systemSize ((triangularLatticeGraph (n + 1) 101).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((triangularLatticeGraph (n + 1) 101).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((triangularLatticeGraph (n + 1) 101).lapMatrix ℝ)
    HasNoHhlAdvantage N s κ ∧ HasNoCksOneAdvantage N s κ ∧ HasNoDreamQlsAdvantage N s κ := by
  intro N s κ
  have hN_tend : Tendsto N atTop atTop := triangularLatticeGraph_101_systemSize_tendsto
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := Eventually.of_forall fun n ↦ by
    dsimp [s]; rw [matrixSparsity_lapMatrix_simpleGraph_of_ne_bot _
      (triangularLatticeGraph_101_ne_bot n)]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hs_bd : ∀ᶠ n in atTop, s n ≤ 7 := Eventually.of_forall fun n ↦ by
    dsimp [s]; exact_mod_cast matrixSparsity_lapMatrix_triangularLatticeGraph_le (n + 1) 101
  have hκ_bd : ∀ᶠ n in atTop, ((1 : ℝ) / 1622400) * N n ^ 2 ≤ κ n := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    simpa [N, systemSize_eq_card] using triangularLatticeGraph_quadratic_condition (r := n + 1)
      (by omega)
  exact no_advantage_of_bounded_sparsity_and_quad_kappa (by positivity) hN_tend hs1 hs_bd hκ_bd

/-- **Refutation of the Table III `O(N)` fit (`Triangular lattice (No)`, `main.tex:462–463`)**:
for the fixed-width `c = 101` triangular lattice family (`main.tex:1304–1306`), `κ` grows
quadratically rather than linearly (`¬ ∃ C, ∀ᶠ n, κ n ≤ C * N n`), and neither CKS(1)/AQC(1)
nor Dream QLS achieves exponential advantage. -/
theorem triangularLatticeGraph_not_linear_condition :
    let N := fun n : ℕ ↦ (systemSize ((triangularLatticeGraph (n + 1) 101).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((triangularLatticeGraph (n + 1) 101).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((triangularLatticeGraph (n + 1) 101).lapMatrix ℝ)
    (¬ ∃ C : ℝ, ∀ᶠ n in atTop, κ n ≤ C * N n) ∧
      ¬ HasCksOneAdvantage N s κ ∧ ¬ HasDreamQlsAdvantage N s κ := by
  intro N s κ
  have hN_tend : Tendsto N atTop atTop := triangularLatticeGraph_101_systemSize_tendsto
  refine ⟨fun ⟨C, hC⟩ ↦ ?_,
    triangularLatticeGraph_asymptotic_no_advantage.2.1.not_hasCksOneAdvantage,
    triangularLatticeGraph_asymptotic_no_advantage.2.2.not_hasDreamQlsAdvantage⟩
  have hκ_bd : ∀ᶠ n in atTop, ((1 : ℝ) / 1622400) * N n ^ 2 ≤ κ n := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    simpa [N, systemSize_eq_card] using
      triangularLatticeGraph_quadratic_condition (r := n + 1) (by omega)
  have hbig : ∀ᶠ n in atTop, 1622400 * max C 1 < N n :=
    hN_tend.eventually_gt_atTop _
  obtain ⟨n, ⟨hCn, hκn⟩, ⟨hNn, hpos⟩⟩ :=
    ((hC.and hκ_bd).and (hbig.and (hN_tend.eventually_gt_atTop 0))).exists
  have h1 : C * N n < ((1 : ℝ) / 1622400) * N n ^ 2 := by
    have hlt : C < ((1 : ℝ) / 1622400) * N n := by
      have : max C 1 < ((1 : ℝ) / 1622400) * N n := by linarith
      exact lt_of_le_of_lt (le_max_left C 1) this
    calc C * N n < (((1 : ℝ) / 1622400) * N n) * N n := mul_lt_mul_of_pos_right hlt hpos
      _ = ((1 : ℝ) / 1622400) * N n ^ 2 := by ring
  linarith

/-- **Table III finite-horizon linear-fit regime (`Triangular lattice (No)`, `main.tex:462–463,
624, 1231`)**: conditional on a linear-fit model `c * N ≤ κ_fit ≤ C * N` (matching Table III's
`r ≤ 100` finite-horizon fit, whereas true `c = 101` asymptotics refute `O(N)` in
`triangularLatticeGraph_not_linear_condition`), the solver classification is `Nil, Exp, Exp`. -/
theorem triangularLatticeGraph_linear_regime_advantage {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (κ_fit : ℕ → ℝ)
    (h_lo : ∀ᶠ n in atTop,
      c * (systemSize ((triangularLatticeGraph (n + 1) 101).lapMatrix ℝ) : ℝ) ≤ κ_fit n)
    (h_hi : ∀ᶠ n in atTop,
      κ_fit n ≤ C * (systemSize ((triangularLatticeGraph (n + 1) 101).lapMatrix ℝ) : ℝ)) :
    let N := fun n : ℕ ↦ (systemSize ((triangularLatticeGraph (n + 1) 101).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((triangularLatticeGraph (n + 1) 101).lapMatrix ℝ) : ℝ)
    HasNoHhlAdvantage N s κ_fit ∧ HasCksOneAdvantage N s κ_fit ∧
      HasDreamQlsAdvantage N s κ_fit := by
  intro N s
  have hN_tend : Tendsto N atTop atTop := triangularLatticeGraph_101_systemSize_tendsto
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := Eventually.of_forall fun n ↦ by
    dsimp [s]; rw [matrixSparsity_lapMatrix_simpleGraph_of_ne_bot _
      (triangularLatticeGraph_101_ne_bot n)]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hs_bd : ∀ᶠ n in atTop, s n ≤ max C 7 * N n ^ (0 : ℝ) := Eventually.of_forall fun n ↦ by
    dsimp [s]; rw [Real.rpow_zero, mul_one]
    have h7 : (matrixSparsity ((triangularLatticeGraph (n + 1) 101).lapMatrix ℝ) : ℝ) ≤ 7 := by
      exact_mod_cast matrixSparsity_lapMatrix_triangularLatticeGraph_le (n + 1) 101
    exact h7.trans (le_max_right C 7)
  have hκ1 : ∀ᶠ n in atTop, 1 ≤ κ_fit n := by
    filter_upwards [hN_tend.eventually_ge_atTop c⁻¹, h_lo] with n hNn hlo
    have : 1 ≤ c * N n := by
      have := mul_le_mul_of_nonneg_left hNn hc.le
      rwa [mul_inv_cancel₀ hc.ne'] at this
    exact this.trans hlo
  have hκ_hi' : ∀ᶠ n in atTop, κ_fit n ≤ max C 7 * N n ^ (2 - (1 : ℝ)) := by
    filter_upwards [h_hi] with n hhi
    rw [show (2 - (1 : ℝ)) = 1 by norm_num, Real.rpow_one]
    exact hhi.trans (mul_le_mul_of_nonneg_right (le_max_left C 7) (Nat.cast_nonneg _))
  exact nil_exp_exp_of_subquad_bounded_kappa hc one_pos le_rfl (by positivity)
    hN_tend hs1 hκ1 hs_bd h_lo hκ_hi'

end GridsAndLattices

end Papers.arxiv_2509_00913

end
