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

/-!
# Table III Classifications: Ladders, Ring of Cliques, Balanced Trees, and Binomial Trees

This module formalizes the remaining Table III classifications from Shetty et al., *"Do quantum
linear solvers offer advantage for networks-based system of linear equations?"*
(`arXiv:2509.00913v1`), under standard Lean axioms:

* `ladderGraph_no_advantage` (`Nil, Nil, Nil`),
* `circularLadderGraph_no_advantage` (`Nil, Nil, Nil`),
* `ringOfCliques_no_advantage` (`Nil, Nil, Nil`),
* `balancedBinaryTree_advantage` (`Nil, Exp, Exp`),
* `balancedTernaryTree_advantage` (`Nil, Exp, Exp`),
* `binomialTree_advantage` (`Nil, Exp, Exp`).

## Source correspondence

* Table III and Section S.5.A.1 (items (11)–(15)).
-/

public section

open scoped Matrix
open Filter SimpleGraph

namespace Papers.arxiv_2509_00913

/-! ### 1. Ladders and Ring of Cliques (`Nil, Nil, Nil`) -/

section LaddersAndRingOfCliques

/-- **Table III (`Ladder (No)`)**: `Nil, Nil, Nil`. -/
theorem ladderGraph_no_advantage :
    let N := fun n : ℕ ↦ (systemSize ((ladderGraph (n + 5)).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((ladderGraph (n + 5)).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((ladderGraph (n + 5)).lapMatrix ℝ)
    HasNoHhlAdvantage N s κ ∧ HasNoCksOneAdvantage N s κ ∧ HasNoDreamQlsAdvantage N s κ := by
  intro N s κ
  have hN_eq : ∀ n, N n = 2 * ((n + 5 : ℕ) : ℝ) := fun n ↦ by
    change (systemSize _ : ℝ) = _; rw [systemSize_lapMatrix_ladderGraph]; push_cast; ring
  have hN_tend : Tendsto N atTop atTop := by
    rw [show N = fun n : ℕ ↦ 2 * ((n + 5 : ℕ) : ℝ) from funext hN_eq]
    exact Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 5))
  have hs_eq : ∀ n, s n = 4 := fun n ↦ by
    dsimp [s]; rw [matrixSparsity_lapMatrix_ladderGraph (by omega)]; norm_num
  have hc : (0 : ℝ) < 1 / (2 * Real.pi ^ 2) := by positivity
  refine no_advantage_of_bounded_sparsity_and_quad_kappa (C := 4) hc hN_tend
    (Eventually.of_forall fun n ↦ by rw [hs_eq n]; norm_num)
    (Eventually.of_forall fun n ↦ by rw [hs_eq n])
    (Eventually.of_forall fun n ↦ ?_)
  have hge := finiteConditionNumber_lapMatrix_ladderGraph_ge (n := n + 5) (by omega)
  calc (1 / (2 * Real.pi ^ 2)) * N n ^ 2
      = 2 * ((n + 5 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2 := by rw [hN_eq n]; ring
    _ ≤ κ n := hge

/-- **Table III (`Circular ladder (No)`)**: `Nil, Nil, Nil`. -/
theorem circularLadderGraph_no_advantage :
    let N := fun n : ℕ ↦ (systemSize ((circularLadderGraph (n + 5)).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((circularLadderGraph (n + 5)).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((circularLadderGraph (n + 5)).lapMatrix ℝ)
    HasNoHhlAdvantage N s κ ∧ HasNoCksOneAdvantage N s κ ∧ HasNoDreamQlsAdvantage N s κ := by
  intro N s κ
  have hN_eq : ∀ n, N n = 2 * ((n + 5 : ℕ) : ℝ) := fun n ↦ by
    change (systemSize _ : ℝ) = _; rw [systemSize_def, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]; push_cast; ring
  have hN_tend : Tendsto N atTop atTop := by
    rw [show N = fun n : ℕ ↦ 2 * ((n + 5 : ℕ) : ℝ) from funext hN_eq]
    exact Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 5))
  have hs_eq : ∀ n, s n = 4 := fun n ↦ by
    dsimp [s]; rw [matrixSparsity_lapMatrix_circularLadderGraph (by omega)]; norm_num
  have hc : (0 : ℝ) < 1 / (8 * Real.pi ^ 2) := by positivity
  refine no_advantage_of_bounded_sparsity_and_quad_kappa (C := 4) hc hN_tend
    (Eventually.of_forall fun n ↦ by rw [hs_eq n]; norm_num)
    (Eventually.of_forall fun n ↦ by rw [hs_eq n])
    (Eventually.of_forall fun n ↦ ?_)
  have hge := finiteConditionNumber_lapMatrix_circularLadderGraph_ge (n := n + 5) (by omega)
  calc (1 / (8 * Real.pi ^ 2)) * N n ^ 2
      = ((n + 5 : ℕ) : ℝ) ^ 2 / (2 * Real.pi ^ 2) := by rw [hN_eq n]; ring
    _ ≤ κ n := hge

/-- **Table III (`Ring of cliques (No)`)**: `Nil, Nil, Nil`. -/
theorem ringOfCliques_no_advantage :
    let N := fun n : ℕ ↦ (systemSize ((ringOfCliques (n + 5)).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((ringOfCliques (n + 5)).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((ringOfCliques (n + 5)).lapMatrix ℝ)
    HasNoHhlAdvantage N s κ ∧ HasNoCksOneAdvantage N s κ ∧ HasNoDreamQlsAdvantage N s κ := by
  intro N s κ
  have hN_eq : ∀ n, N n = 3 * ((n + 5 : ℕ) : ℝ) := fun n ↦ by
    change (systemSize _ : ℝ) = _; rw [systemSize_lapMatrix_ringOfCliques]; push_cast; ring
  have hN_tend : Tendsto N atTop atTop := by
    rw [show N = fun n : ℕ ↦ 3 * ((n + 5 : ℕ) : ℝ) from funext hN_eq]
    exact Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 5))
  have hs_eq : ∀ n, s n = 4 := fun n ↦ by
    dsimp [s]; rw [matrixSparsity_lapMatrix_ringOfCliques (by omega)]; norm_num
  have hc : (0 : ℝ) < 1 / (6 * Real.pi ^ 2) := by positivity
  refine no_advantage_of_bounded_sparsity_and_quad_kappa (C := 4) hc hN_tend
    (Eventually.of_forall fun n ↦ by rw [hs_eq n]; norm_num)
    (Eventually.of_forall fun n ↦ by rw [hs_eq n])
    (Eventually.of_forall fun n ↦ ?_)
  have hge := finiteConditionNumber_lapMatrix_ringOfCliques_ge (n := n + 5) (by omega)
  calc (1 / (6 * Real.pi ^ 2)) * N n ^ 2
      = 3 * ((n + 5 : ℕ) : ℝ) ^ 2 / (2 * Real.pi ^ 2) := by rw [hN_eq n]; ring
    _ ≤ κ n := hge

end LaddersAndRingOfCliques

/-! ### 2. Balanced Binary/Ternary Trees and Binomial Trees (`Nil, Exp, Exp`) -/

section Trees

private lemma balancedTree_kappa_upper_bound {n : ℕ} (hn : 1 ≤ n) (r : ℕ+)
    (hd : ∀ v : BalancedTreeVertex n (fun _ ↦ r),
      (balancedTree n (fun _ ↦ r)).degree v ≤ (r : ℕ) + 1) :
    finiteConditionNumber ((balancedTree n (fun _ ↦ r)).lapMatrix ℝ) ≤
      2 * ((r : ℝ) + 1) * (Fintype.card (BalancedTreeVertex n (fun _ ↦ r)) : ℝ) * (n : ℝ) := by
  let G := balancedTree n (fun _ ↦ r)
  have hconn := (balancedTree_isTree n (fun _ ↦ r)).connected
  let o := balancedTreeRoot n (fun _ ↦ r)
  have hlc : 0 < levelCard n (fun _ ↦ r) 1 := levelCard_pos hn
  let c₁ : BalancedTreeVertex n (fun _ ↦ r) := ⟨⟨1, by omega⟩, ⟨0, hlc⟩⟩
  have hne : c₁ ≠ o := fun h ↦ by
    have := congrArg (fun v ↦ v.level.val) h
    simp [c₁, o] at this
  have hnt : Nontrivial (BalancedTreeVertex n (fun _ ↦ r)) := ⟨⟨c₁, o, hne⟩⟩
  have hwalk : ∀ a b : BalancedTreeVertex n (fun _ ↦ r), ∃ w : G.Walk a b, w.length ≤ 2 * n := by
    intro a b
    have hda : G.dist o a ≤ n := by
      rw [← vertexLength_def, vertexLength_balancedTreeRoot]; exact Nat.le_of_lt_succ a.level.isLt
    have hdb : G.dist o b ≤ n := by
      rw [← vertexLength_def, vertexLength_balancedTreeRoot]; exact Nat.le_of_lt_succ b.level.isLt
    have hdist : G.dist a b ≤ 2 * n := by
      calc G.dist a b ≤ G.dist a o + G.dist o b := hconn.dist_triangle
        _ = G.dist o a + G.dist o b := by rw [SimpleGraph.dist_comm]
        _ ≤ n + n := Nat.add_le_add hda hdb
        _ = 2 * n := by omega
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist a b
    exact ⟨w, hw.symm ▸ hdist⟩
  have hac := algebraicConnectivity_ge_of_bounded_walk G (D := 2 * n) (by omega) hwalk
  have hmax : G.maxLapEigenvalue ≤ 2 * (((r : ℕ) : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using maxLapEigenvalue_le_two_mul_of_forall_degree_le G hd
  rw [@finiteConditionNumber_lapMatrix_of_connected _ _ _ hnt G _ hconn]
  have hden_pos : 0 < (2 : ℝ) / ((Fintype.card (BalancedTreeVertex n (fun _ ↦ r)) : ℝ) *
      ((2 * n : ℕ) : ℝ)) := by
    have : 0 < Fintype.card (BalancedTreeVertex n (fun _ ↦ r)) := Fintype.card_pos
    positivity
  refine (div_le_div₀ (by positivity) hmax hden_pos hac).trans_eq ?_
  have hNne : (Fintype.card (BalancedTreeVertex n (fun _ ↦ r)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hNne, hnne]

private lemma add_two_sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : (n + 2) ^ 2 ≤ 2 ^ (n + 2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 3) ^ 2 ≤ 2 * (k + 2) ^ 2 := by nlinarith
    rw [show k + 1 + 2 = k + 3 by omega]
    refine hstep.trans ?_
    rw [show k + 3 = (k + 2) + 1 by omega, pow_succ' 2 (k + 2)]
    exact Nat.mul_le_mul_left 2 ih

/-- **Table III (`Balanced binary tree (No)`)**: unconditionally under standard Lean axioms,
$\Omega(N) \le \kappa \le O(N \log N)$ gives `Nil, Exp, Exp`. -/
theorem balancedBinaryTree_advantage :
    let N := fun n : ℕ ↦ (systemSize ((balancedBinaryTree (n + 2)).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((balancedBinaryTree (n + 2)).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((balancedBinaryTree (n + 2)).lapMatrix ℝ)
    HasNoHhlAdvantage N s κ ∧ HasCksOneAdvantage N s κ ∧ HasDreamQlsAdvantage N s κ := by
  intro N s κ
  have hN_eq : ∀ n, N n = ((2 ^ (n + 3) - 1 : ℕ) : ℝ) := fun n ↦ by
    change (systemSize _ : ℝ) = _
    rw [systemSize_def, (balancedBinaryTree_structure (n + 2)).2.1]
  have hN_ge : ∀ n, ((2 ^ (n + 2) : ℕ) : ℝ) ≤ N n := fun n ↦ by
    rw [hN_eq n]
    have hpow : 2 ^ (n + 2) ≤ 2 ^ (n + 3) - 1 := by
      have : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by rw [show n + 3 = (n + 2) + 1 by omega, pow_succ']
      have : 1 ≤ 2 ^ (n + 2) := Nat.one_le_pow _ _ (by decide)
      omega
    exact_mod_cast hpow
  have hN_tend : Tendsto N atTop atTop :=
    tendsto_atTop_mono hN_ge (by
      simpa [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat 2))
  have hs_eq : ∀ n, s n = 4 := fun n ↦ by
    dsimp [s]; rw [(balancedBinaryTree_structure (n + 2)).2.2.2.2 (by omega)]; norm_num
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := Eventually.of_forall fun n ↦ by rw [hs_eq n]; norm_num
  have hs_bd : ∀ᶠ n in atTop, s n ≤ 6 * N n ^ (0 : ℝ) :=
    Eventually.of_forall fun n ↦ by rw [hs_eq n, Real.rpow_zero, mul_one]; norm_num
  have hκ_lo : ∀ᶠ n in atTop, (1 / 4 : ℝ) * N n ≤ κ n := Eventually.of_forall fun n ↦ by
    have hsp := (balancedTrees_spectral_bounds (n := n + 2) (by omega)).1.2
    have hN2 : (1 / 4 : ℝ) * N n ≤ (2 : ℝ) ^ (n + 2) - 1 := by
      rw [hN_eq n]
      let p := 2 ^ (n + 2)
      have h1 : 4 ≤ p := Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n + 2))
      have h2 : 2 ^ (n + 3) = 2 * p := by
        rw [show n + 3 = (n + 2) + 1 by omega, pow_succ']
      have hnat : 2 ^ (n + 3) - 1 ≤ 4 * (p - 1) := by omega
      have hr : (((2 ^ (n + 3) - 1 : ℕ) : ℝ)) ≤ 4 * ((p : ℝ) - 1) := by
        rw [← show ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; simp]
        exact_mod_cast hnat
      have hp : (p : ℝ) = (2 : ℝ) ^ (n + 2) := by push_cast [p]; rfl
      linarith
    exact hN2.trans hsp
  have hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n := by
    filter_upwards [hN_tend.eventually_ge_atTop 4, hκ_lo] with n hNn hlo
    linarith
  have hκ_hi : ∀ᶠ n in atTop, κ n ≤ 6 * N n ^ (2 - (1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hup := balancedTree_kappa_upper_bound (n := n + 2) (by omega) 2
      (balancedBinaryTree_structure (n + 2)).2.2.1
    change κ n ≤ 2 * ((2 : ℕ) + 1 : ℝ) * N n * ((n + 2 : ℕ) : ℝ) at hup
    norm_num at hup
    have hnsq : ((n + 2 : ℕ) : ℝ) ^ 2 ≤ N n :=
      (by exact_mod_cast add_two_sq_le_two_pow n hn : ((n + 2 : ℕ) : ℝ) ^ 2 ≤
        ((2 ^ (n + 2) : ℕ) : ℝ)).trans (hN_ge n)
    have hn_le : ((n + 2 : ℕ) : ℝ) ≤ Real.sqrt (N n) :=
      Real.le_sqrt_of_sq_le hnsq
    have hN_pos : 0 < N n := lt_of_lt_of_le (by positivity) (hN_ge n)
    have h32 : N n * N n ^ (1 / 2 : ℝ) = N n ^ (2 - (1 / 2 : ℝ)) := by
      conv_lhs => left; rw [← Real.rpow_one (N n)]
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    rw [Real.sqrt_eq_rpow] at hn_le
    calc κ n ≤ 6 * N n * ((n + 2 : ℕ) : ℝ) := by simpa [Nat.cast_add] using hup
      _ ≤ 6 * N n * N n ^ (1 / 2 : ℝ) := by gcongr
      _ = 6 * (N n * N n ^ (1 / 2 : ℝ)) := by ring
      _ = 6 * N n ^ (2 - (1 / 2 : ℝ)) := by rw [h32]
  exact nil_exp_exp_of_subquad_bounded_kappa (by norm_num) (by norm_num) le_rfl (by norm_num)
    hN_tend hs1 hκ1 hs_bd hκ_lo hκ_hi

/-- **Table III (`Balanced ternary tree (No)`)**: unconditionally under standard Lean axioms,
$\Omega(N) \le \kappa \le O(N \log N)$ gives `Nil, Exp, Exp`. -/
theorem balancedTernaryTree_advantage :
    let N := fun n : ℕ ↦ (systemSize ((balancedTernaryTree (n + 2)).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((balancedTernaryTree (n + 2)).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((balancedTernaryTree (n + 2)).lapMatrix ℝ)
    HasNoHhlAdvantage N s κ ∧ HasCksOneAdvantage N s κ ∧ HasDreamQlsAdvantage N s κ := by
  intro N s κ
  have h2N : ∀ n, 2 * Fintype.card (BalancedTreeVertex (n + 2) (fun _ ↦ 3)) = 3 ^ (n + 3) - 1 :=
    fun n ↦ (balancedTernaryTree_structure (n + 2)).2.1
  have hN_ge : ∀ n, ((2 ^ (n + 2) : ℕ) : ℝ) ≤ N n := fun n ↦ by
    change ((2 ^ (n + 2) : ℕ) : ℝ) ≤ (Fintype.card _ : ℝ)
    have h3 : 2 * 3 ^ (n + 2) ≤ 3 ^ (n + 3) - 1 := by
      have : 3 ^ (n + 3) = 3 * 3 ^ (n + 2) := by
        rw [show n + 3 = (n + 2) + 1 by omega, pow_succ']
      have : 1 ≤ 3 ^ (n + 2) := Nat.one_le_pow _ _ (by decide)
      omega
    have h23 : 2 ^ (n + 2) ≤ 3 ^ (n + 2) := Nat.pow_le_pow_left (by decide) _
    have hle := h2N n
    exact_mod_cast (by omega : 2 ^ (n + 2) ≤ Fintype.card (BalancedTreeVertex (n + 2) (fun _ ↦ 3)))
  have hN_tend : Tendsto N atTop atTop :=
    tendsto_atTop_mono hN_ge (by
      simpa [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat 2))
  have hs_eq : ∀ n, s n = 5 := fun n ↦ by
    dsimp [s]; rw [(balancedTernaryTree_structure (n + 2)).2.2.2.2 (by omega)]; norm_num
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := Eventually.of_forall fun n ↦ by rw [hs_eq n]; norm_num
  have hs_bd : ∀ᶠ n in atTop, s n ≤ 8 * N n ^ (0 : ℝ) :=
    Eventually.of_forall fun n ↦ by rw [hs_eq n, Real.rpow_zero, mul_one]; norm_num
  have hκ_lo : ∀ᶠ n in atTop, (1 / 4 : ℝ) * N n ≤ κ n := Eventually.of_forall fun n ↦ by
    have hsp := (balancedTrees_spectral_bounds (n := n + 2) (by omega)).2.2
    have hN_eq : 2 * N n = ((3 ^ (n + 3) - 1 : ℕ) : ℝ) := by
      change 2 * (Fintype.card _ : ℝ) = _; exact_mod_cast h2N n
    have hpow : 1 ≤ 3 ^ (n + 2) := Nat.one_le_pow _ _ (by decide)
    have hle_nat : 3 ^ (n + 3) - 1 ≤ 4 * (3 ^ (n + 2) - 1) := by
      have : 3 ^ (n + 3) = 3 * 3 ^ (n + 2) := by
        rw [show n + 3 = (n + 2) + 1 by omega, pow_succ']
      have : 9 ≤ 3 ^ (n + 2) := Nat.le_trans (by decide : 9 ≤ 3 ^ 2)
        (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ n + 2))
      omega
    have hle_real : ((3 ^ (n + 3) - 1 : ℕ) : ℝ) ≤ 4 * ((3 : ℝ) ^ (n + 2) - 1) := by
      have : ((3 ^ (n + 2) - 1 : ℕ) : ℝ) = (3 : ℝ) ^ (n + 2) - 1 := by
        rw [Nat.cast_sub hpow]; push_cast; ring
      rw [← this]
      exact_mod_cast hle_nat
    have h14 : (1 / 4 : ℝ) * N n ≤ ((3 : ℝ) ^ (n + 2) - 1) / 2 := by linarith
    exact h14.trans hsp
  have hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n := by
    filter_upwards [hN_tend.eventually_ge_atTop 4, hκ_lo] with n hNn hlo
    linarith
  have hκ_hi : ∀ᶠ n in atTop, κ n ≤ 8 * N n ^ (2 - (1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hup := balancedTree_kappa_upper_bound (n := n + 2) (by omega) 3
      (balancedTernaryTree_structure (n + 2)).2.2.1
    change κ n ≤ 2 * ((3 : ℕ) + 1 : ℝ) * N n * ((n + 2 : ℕ) : ℝ) at hup
    norm_num at hup
    have hnsq : ((n + 2 : ℕ) : ℝ) ^ 2 ≤ N n :=
      (by exact_mod_cast add_two_sq_le_two_pow n hn : ((n + 2 : ℕ) : ℝ) ^ 2 ≤
        ((2 ^ (n + 2) : ℕ) : ℝ)).trans (hN_ge n)
    have hn_le : ((n + 2 : ℕ) : ℝ) ≤ N n ^ (1 / 2 : ℝ) :=
      (Real.le_sqrt_of_sq_le hnsq).trans_eq (Real.sqrt_eq_rpow _)
    have hN_pos : 0 < N n := lt_of_lt_of_le (by positivity) (hN_ge n)
    have h32 : N n * N n ^ (1 / 2 : ℝ) = N n ^ (2 - (1 / 2 : ℝ)) := by
      conv_lhs => left; rw [← Real.rpow_one (N n)]
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    calc κ n ≤ 8 * N n * ((n + 2 : ℕ) : ℝ) := by simpa [Nat.cast_add] using hup
      _ ≤ 8 * N n * N n ^ (1 / 2 : ℝ) := by gcongr
      _ = 8 * (N n * N n ^ (1 / 2 : ℝ)) := by ring
      _ = 8 * N n ^ (2 - (1 / 2 : ℝ)) := by rw [h32]
  exact nil_exp_exp_of_subquad_bounded_kappa (by norm_num) (by norm_num) le_rfl (by norm_num)
    hN_tend hs1 hκ1 hs_bd hκ_lo hκ_hi

private lemma binomialTree_walk_root_le (l : ℕ) (x : Fin l → Bool) :
    ∃ w : (binomialTree l).Walk x (binomialTreeRoot l),
      w.length ≤ (binomialTreeTrueSet x).card := by
  obtain ⟨m, hm⟩ : ∃ m, (binomialTreeTrueSet x).card = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    by_cases hx : x = binomialTreeRoot l
    · exact ⟨hx ▸ .nil, by subst hx; simp⟩
    · have hcard : (binomialTreeTrueSet (binomialTreeParent x hx)).card + 1 =
          (binomialTreeTrueSet x).card := by
        let k₀ := (binomialTreeTrueSet x).min' (binomialTreeTrueSet_nonempty hx)
        have hmem (y : Fin l → Bool) (j : Fin l) : j ∈ binomialTreeTrueSet y ↔ y j = true := by
          change j ∈ Finset.univ.filter (fun k ↦ y k = true) ↔ _
          simp
        have her : binomialTreeTrueSet (binomialTreeParent x hx) =
            (binomialTreeTrueSet x).erase k₀ := by
          ext j; rw [Finset.mem_erase, hmem, hmem]
          change Function.update x k₀ false j = true ↔ j ≠ k₀ ∧ x j = true
          by_cases hj : j = k₀ <;> simp [hj]
        rw [her, Finset.card_erase_add_one (Finset.min'_mem _ _)]
      obtain ⟨w, hw⟩ := ih (binomialTreeTrueSet (binomialTreeParent x hx)).card
        (by omega) (binomialTreeParent x hx) rfl
      have hadj : (binomialTree l).Adj x (binomialTreeParent x hx) :=
        (binomialTree_adj).mpr (Or.inl ⟨hx, rfl⟩)
      exact ⟨.cons hadj w, by simp; omega⟩

private lemma add_two_pow4_le_two_pow (n : ℕ) (hn : 14 ≤ n) : (n + 2) ^ 4 ≤ 2 ^ (n + 2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hm16 : 16 ≤ k + 2 := by omega
    have hstep : (k + 3) ^ 4 ≤ 2 * (k + 2) ^ 4 := by
      have h1 : (k + 2) ^ 3 * 16 ≤ (k + 2) ^ 4 := by
        rw [show (k + 2) ^ 4 = (k + 2) ^ 3 * (k + 2) by ring]
        exact Nat.mul_le_mul_left _ hm16
      have h2 : (k + 3) ^ 4 =
          (k + 2) ^ 4 + 4 * (k + 2) ^ 3 + 6 * (k + 2) ^ 2 + 4 * (k + 2) + 1 := by ring
      have h3 : 4 * (k + 2) ^ 3 + 6 * (k + 2) ^ 2 + 4 * (k + 2) + 1 ≤
          16 * (k + 2) ^ 3 := by nlinarith
      linarith
    rw [show k + 1 + 2 = k + 3 by omega]
    refine hstep.trans ?_
    rw [show k + 3 = (k + 2) + 1 by omega, pow_succ' 2 (k + 2)]
    exact Nat.mul_le_mul_left 2 ih

/-- **Table III (`Binomial tree (No)`)**: unconditionally under standard Lean axioms,
$\Omega(N) \le \kappa \le O(N \log^2 N)$ and $s = \log_2 N + 1$ give `Nil, Exp, Exp`. -/
theorem binomialTree_advantage :
    let N := fun n : ℕ ↦ (systemSize ((binomialTree (n + 2)).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((binomialTree (n + 2)).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((binomialTree (n + 2)).lapMatrix ℝ)
    HasNoHhlAdvantage N s κ ∧ HasCksOneAdvantage N s κ ∧ HasDreamQlsAdvantage N s κ := by
  intro N s κ
  have hN_eq : ∀ n, N n = ((2 ^ (n + 2) : ℕ) : ℝ) := fun n ↦ by
    change (systemSize _ : ℝ) = _
    rw [systemSize_def, (binomialTree_isTree_and_counts (n + 2)).2.1]
  have hN_tend : Tendsto N atTop atTop := by
    rw [show N = fun n : ℕ ↦ ((2 ^ (n + 2) : ℕ) : ℝ) from funext hN_eq]
    simpa [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_add_atTop_nat 2)
  have hs_eq : ∀ n, s n = ((n + 3 : ℕ) : ℝ) := fun n ↦ by
    dsimp [s]; rw [(binomialTree_degree_and_sparsity (n + 2)).2.2 (by omega)]
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := Eventually.of_forall fun n ↦ by
    rw [hs_eq n]; exact_mod_cast (by omega : 1 ≤ n + 3)
  have hs_bd : ∀ᶠ n in atTop, s n ≤ 2 * N n ^ (1 / 4 : ℝ) := by
    filter_upwards [eventually_ge_atTop 14] with n hn
    have h4 := add_two_pow4_le_two_pow n hn
    have hn3_4 : (n + 3 : ℝ) ^ 4 ≤ (2 * (n + 2 : ℝ)) ^ 4 := by
      have : (n + 3 : ℝ) ≤ 2 * (n + 2 : ℝ) := by linarith
      exact pow_le_pow_left₀ (by positivity) this 4
    have h2n : ((n + 2 : ℕ) : ℝ) ^ 4 ≤ N n := by rw [hN_eq n]; exact_mod_cast h4
    have hle : ((n + 3 : ℕ) : ℝ) ≤ 2 * N n ^ (1 / 4 : ℝ) := by
      have hpow : (s n / 2) ^ 4 ≤ N n := by
        rw [hs_eq n, div_pow, div_le_iff₀ (by norm_num)]
        have : ((n + 3 : ℕ) : ℝ) ^ 4 ≤ (2 ^ 4 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 4 := by
          push_cast at hn3_4 ⊢; linarith
        linarith [mul_le_mul_of_nonneg_left h2n (by norm_num : (0 : ℝ) ≤ 2 ^ 4)]
      have hsub := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (s n / 2) 4, ← Real.rpow_mul (by positivity)] at hsub
      norm_num at hsub
      rw [hs_eq n] at hsub
      linarith
    rwa [hs_eq n]
  have hκ_lo : ∀ᶠ n in atTop, (1 / 2 : ℝ) * N n ≤ κ n := Eventually.of_forall fun n ↦ by
    have hsp := (binomialTree_spectral_bounds (n := n + 2) (by omega)).2
    rw [show n + 2 - 1 = n + 1 by omega] at hsp
    have hpow : ((2 ^ (n + 2) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (n + 1) := by
      push_cast; rw [show n + 2 = (n + 1) + 1 by omega, pow_succ']
    rw [hN_eq n, hpow]
    linarith [hsp]
  have hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n := by
    filter_upwards [hN_tend.eventually_ge_atTop 2, hκ_lo] with n hNn hlo
    linarith
  have hκ_hi : ∀ᶠ n in atTop, κ n ≤ 2 * N n ^ (2 - (1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 14] with n hn
    let G := binomialTree (n + 2)
    have hconn := (binomialTree_isTree_and_counts (n + 2)).1
    have hnt : Nontrivial (Fin (n + 2) → Bool) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 2)
          (Nat.pow_le_pow_right (by decide) (by omega)))
    have hwalk : ∀ a b : Fin (n + 2) → Bool, ∃ w : G.Walk a b, w.length ≤ 2 * (n + 2) := by
      intro a b
      obtain ⟨wa, hwa⟩ := binomialTree_walk_root_le (n + 2) a
      obtain ⟨wb, hwb⟩ := binomialTree_walk_root_le (n + 2) b
      have hca : (binomialTreeTrueSet a).card ≤ n + 2 :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin (n + 2))
      have hcb : (binomialTreeTrueSet b).card ≤ n + 2 :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin (n + 2))
      exact ⟨wa.append wb.reverse, by simp only [Walk.length_append, Walk.length_reverse]; omega⟩
    have hac := algebraicConnectivity_ge_of_bounded_walk G (D := 2 * (n + 2)) (by omega) hwalk
    have hmax : G.maxLapEigenvalue ≤ 2 * ((n + 2 : ℕ) : ℝ) :=
      maxLapEigenvalue_le_two_mul_of_forall_degree_le G
        (binomialTree_degree_and_sparsity (n + 2)).1
    have hκ_le : κ n ≤ 2 * ((n + 2 : ℕ) : ℝ) ^ 2 * N n := by
      dsimp [κ]
      rw [@finiteConditionNumber_lapMatrix_of_connected _ _ _ hnt G _ hconn]
      have hden_pos :
          0 < (2 : ℝ) / ((Fintype.card (Fin (n + 2) → Bool) : ℝ) * ((2 * (n + 2) : ℕ) : ℝ)) := by
        have : 0 < Fintype.card (Fin (n + 2) → Bool) := Fintype.card_pos
        positivity
      refine (div_le_div₀ (by positivity) hmax hden_pos hac).trans_eq ?_
      change _ = 2 * ((n + 2 : ℕ) : ℝ) ^ 2 * (systemSize (G.lapMatrix ℝ) : ℝ)
      rw [systemSize_def]
      have hNne : (Fintype.card (Fin (n + 2) → Bool) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      have hnne : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hNne, hnne]
    have h4 : ((n + 2 : ℕ) : ℝ) ^ 4 ≤ N n := by
      rw [hN_eq n]; exact_mod_cast add_two_pow4_le_two_pow n hn
    have hN_pos : 0 < N n := by rw [hN_eq n]; positivity
    have hsq : ((n + 2 : ℕ) : ℝ) ^ 2 ≤ N n ^ (1 / 2 : ℝ) := by
      rw [show ((n + 2 : ℕ) : ℝ) ^ 2 = Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 4) by
        rw [show ((n + 2 : ℕ) : ℝ) ^ 4 = (((n + 2 : ℕ) : ℝ) ^ 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]]
      exact (Real.sqrt_le_sqrt h4).trans_eq (Real.sqrt_eq_rpow _)
    have h32 : N n ^ (1 / 2 : ℝ) * N n = N n ^ (2 - (1 / 2 : ℝ)) := by
      conv_lhs => right; rw [← Real.rpow_one (N n)]
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    calc κ n ≤ 2 * ((n + 2 : ℕ) : ℝ) ^ 2 * N n := hκ_le
      _ ≤ 2 * N n ^ (1 / 2 : ℝ) * N n := by gcongr
      _ = 2 * (N n ^ (1 / 2 : ℝ) * N n) := by ring
      _ = 2 * N n ^ (2 - (1 / 2 : ℝ)) := by rw [h32]
  exact nil_exp_exp_of_subquad_bounded_kappa (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hN_tend hs1 hκ1 hs_bd hκ_lo hκ_hi

end Trees

end Papers.arxiv_2509_00913

end
