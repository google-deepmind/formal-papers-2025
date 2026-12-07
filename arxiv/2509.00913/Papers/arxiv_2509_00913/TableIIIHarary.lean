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

public import Papers.arxiv_2509_00913.UniversalSpectralBounds

/-!
# Table III Classifications: Harary Graphs $H_{3, n}$ and $H_{n+1, n}$

This module formalizes the unconditional deterministic $\Omega(N^2)$ condition-number lower
bounds and `Nil, Nil, Nil` advantage classifications for Harary graphs $H_{3,n}$ and $H_{n+1,n}$
from Table III of Shetty et al., *"Do quantum linear solvers offer advantage for networks-based
system of linear equations?"* (`arXiv:2509.00913v4`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00913.harary3Graph_quadratic_condition`,
  `Papers.arxiv_2509_00913.harary3Graph_no_advantage`,
  `Papers.arxiv_2509_00913.hararyEdgeGraph_quadratic_condition`,
  `Papers.arxiv_2509_00913.hararyEdgeGraph_no_advantage`:
  $\Omega(N^2)$ lower bounds and `Nil, Nil, Nil` for both Harary graph families (even and odd `n`).

## Source correspondence

* Table III and Section S.5.A.1.
-/

public section

open scoped Matrix
open Filter SimpleGraph

namespace Papers.arxiv_2509_00913

/-! ### 1. Harary Graphs $H_{3, n}$ and $H_{n+1, n}$ (`Nil, Nil, Nil`) -/

section HararyGraphs

private lemma tent_adj_diff_le_one {m x y : ℕ} (hx : x ≤ m) (hy : y ≤ m)
    (hstep : x + 1 = y ∨ y + 1 = x) :
    |((min x (m - x) : ℕ) : ℝ) - ((min y (m - y) : ℕ) : ℝ)| ≤ 1 := by
  have hi : |(min x (m - x) : ℤ) - (min y (m - y) : ℤ)| ≤ 1 := by
    rcases hstep with h | h <;> rw [abs_le] <;> constructor <;> omega
  exact_mod_cast hi

private lemma cycleGraph_adj_iff_val_loc {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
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

private lemma card_fin_Icc_le (n a b : ℕ) (ha : a ≤ b + 1) (hb : b < n) :
    (Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val ≤ b).card = b + 1 - a := by
  rw [← Fintype.card_fin (b + 1 - a), ← Finset.card_univ]; symm
  exact Finset.card_bij (fun i _ ↦ ⟨a + i.val, by omega⟩)
    (fun i _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun x hx ↦ ⟨⟨x.val - a, by have := (Finset.mem_filter.mp hx).2; omega⟩,
      Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)

private lemma mod_succ_step_adj {m : ℕ} (hm : 2 ≤ m) (x y : ℕ)
    (_hx : x < 2 * m) (_hy : y < 2 * m) (hcyc : (x + 1) % (2 * m) = y) :
    |((min (x % m) (m - x % m) : ℕ) : ℝ) - ((min (y % m) (m - y % m) : ℕ) : ℝ)| ≤ 1 := by
  have hx1 : (x % m + 1) % m = y % m := by
    rw [← hcyc, Nat.mod_add_mod]
    exact (Nat.mod_mod_of_dvd (x + 1) ⟨2, by ring⟩).symm
  have hx_lt : x % m < m := Nat.mod_lt x (by omega)
  have hy_lt : y % m < m := Nat.mod_lt y (by omega)
  by_cases hwrap : x % m + 1 < m
  · have hy_eq : y % m = x % m + 1 := by rw [← hx1, Nat.mod_eq_of_lt hwrap]
    exact tent_adj_diff_le_one hx_lt.le hy_lt.le (Or.inl hy_eq.symm)
  · have hxm : x % m = m - 1 := by omega
    have hym : y % m = 0 := by rw [← hx1, hxm, show m - 1 + 1 = m by omega, Nat.mod_self]
    rw [hxm, hym]
    have h1 : min (m - 1) (m - (m - 1)) ≤ 1 := by omega
    have h2 : min 0 (m - 0) = 0 := by simp
    rw [h2, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast h1

private def harary3Potential (n : ℕ) (u : Fin n) : ℝ :=
  let m := n / 2
  if n % 2 = 0 then ((min (u.val % m) (m - u.val % m) : ℕ) : ℝ)
  else if u.val ≤ m then ((min u.val (m - u.val) : ℕ) : ℝ)
  else ((min (u.val - (m + 1)) (m - (u.val - (m + 1))) : ℕ) : ℝ)

private lemma harary3Potential_even {n : ℕ} (hev : n % 2 = 0) (u : Fin n) :
    harary3Potential n u = ((min (u.val % (n / 2)) (n / 2 - u.val % (n / 2)) : ℕ) : ℝ) := by
  simp [harary3Potential, hev]

private lemma harary3Potential_odd_le {n : ℕ} (hodd : n % 2 ≠ 0) {u : Fin n}
    (hu : u.val ≤ n / 2) :
    harary3Potential n u = ((min u.val (n / 2 - u.val) : ℕ) : ℝ) := by
  simp [harary3Potential, hodd, hu]

private lemma harary3Potential_odd_gt {n : ℕ} (hodd : n % 2 ≠ 0) {u : Fin n}
    (hu : ¬ u.val ≤ n / 2) :
    harary3Potential n u =
      ((min (u.val - (n / 2 + 1)) (n / 2 - (u.val - (n / 2 + 1))) : ℕ) : ℝ) := by
  simp [harary3Potential, hodd, hu]

private lemma harary3Potential_lipschitz {n : ℕ} (hn : 8 ≤ n) (u v : Fin n)
    (huv : (harary3Graph n).Adj u v) :
    |harary3Potential n u - harary3Potential n v| ≤ 1 := by
  let m := n / 2
  have hm4 : 4 ≤ m := by omega
  rw [harary3Graph_adj] at huv
  rcases huv with ⟨_, hcyc | hch⟩
  · have hstep : ∀ a b : Fin n, (a.val + 1) % n = b.val →
        |harary3Potential n a - harary3Potential n b| ≤ 1 := by
      intro a b hab
      by_cases hev : n % 2 = 0
      · have hn2 : n = 2 * m := by omega
        have hab' : (a.val + 1) % (2 * m) = b.val := by rwa [← hn2]
        rw [harary3Potential_even hev a, harary3Potential_even hev b]
        exact mod_succ_step_adj (by omega) a.val b.val (hn2 ▸ a.isLt) (hn2 ▸ b.isLt) hab'
      · have hn2 : n = 2 * m + 1 := by omega
        have ha := a.isLt; have hb := b.isLt
        by_cases ha_last : a.val + 1 = n
        · have hb0 : b.val = 0 := by rw [← hab, ha_last, Nat.mod_self]
          have h1 : ¬ a.val ≤ m := by omega
          have h2 : b.val ≤ m := by omega
          rw [harary3Potential_odd_gt hev h1, harary3Potential_odd_le hev h2]
          have ha_eq : a.val - (m + 1) = m - 1 := by omega
          rw [show n / 2 = m from rfl, ha_eq, hb0]
          have hmin1 : min (m - 1) (m - (m - 1)) ≤ 1 := by omega
          have hmin0 : min 0 (m - 0) = 0 := by simp
          rw [hmin0, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast hmin1
        · have hba : b.val = a.val + 1 := by rw [← hab, Nat.mod_eq_of_lt (by omega)]
          by_cases ham : a.val < m
          · have ha1 : a.val ≤ m := by omega
            have hb1 : b.val ≤ m := by omega
            rw [harary3Potential_odd_le hev ha1, harary3Potential_odd_le hev hb1]
            exact tent_adj_diff_le_one ha1 hb1 (Or.inl hba.symm)
          · by_cases haeq : a.val = m
            · have ha1 : a.val ≤ m := by omega
              have hb1 : ¬ b.val ≤ m := by omega
              rw [harary3Potential_odd_le hev ha1, harary3Potential_odd_gt hev hb1,
                show n / 2 = m from rfl, hba, haeq, show m + 1 - (m + 1) = 0 by omega]
              simp
            · have ha1 : ¬ a.val ≤ m := by omega
              have hb1 : ¬ b.val ≤ m := by omega
              rw [harary3Potential_odd_gt hev ha1, harary3Potential_odd_gt hev hb1]
              exact tent_adj_diff_le_one (by omega) (by omega) (Or.inl (by omega))
    rcases (cycleGraph_adj_iff_val_loc (by omega)).mp hcyc with h | h
    · exact hstep u v h
    · rw [abs_sub_comm]; exact hstep v u h
  · by_cases hev : n % 2 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h] at hch
      have hdvd : m ∣ n := ⟨2, by omega⟩
      have hmod : v.val % m = u.val % m := by
        have hmd := Nat.mod_mod_of_dvd (u.val + m) hdvd
        rw [hch, show n / 2 = m from rfl, hmd, Nat.add_mod_right]
      rw [harary3Potential_even hev u, harary3Potential_even hev v,
        show n / 2 = m from rfl, hmod, sub_self, abs_zero]
      norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev] at hch
      have hzero : ∀ a b : Fin n,
          ((a.val = 0 ∧ (b.val = m ∨ b.val = m + 1)) ∨
            (1 ≤ a.val ∧ a.val < m ∧ b.val = a.val + m + 1)) →
          harary3Potential n a = harary3Potential n b := by
        intro a b hab
        rcases hab with ⟨ha0, hbm | hbm⟩ | ⟨ha1, ham, hbv⟩
        · rw [harary3Potential_odd_le hev (by omega : a.val ≤ m),
            harary3Potential_odd_le hev (by omega : b.val ≤ m), show n / 2 = m from rfl, ha0, hbm]
          simp
        · rw [harary3Potential_odd_le hev (by omega : a.val ≤ m),
            harary3Potential_odd_gt hev (by omega : ¬ b.val ≤ m), show n / 2 = m from rfl, ha0, hbm]
          simp
        · have hsub : b.val - (m + 1) = a.val := by omega
          rw [harary3Potential_odd_le hev (by omega : a.val ≤ m),
            harary3Potential_odd_gt hev (by omega : ¬ b.val ≤ m), show n / 2 = m from rfl, hsub]
      rcases hch with h | h | h | h
      · rw [hzero u v (Or.inl h), sub_self, abs_zero]; norm_num
      · rw [hzero v u (Or.inl h), sub_self, abs_zero]; norm_num
      · rw [hzero u v (Or.inr h), sub_self, abs_zero]; norm_num
      · rw [hzero v u (Or.inr h), sub_self, abs_zero]; norm_num

/-- **Quadratic $\Omega(N^2)$ condition-number lower bound** for `harary3Graph n` (`16 ≤ n`,
both even and odd). -/
theorem harary3Graph_quadratic_condition {n : ℕ} (hn : 16 ≤ n) :
    ((1 : ℝ) / 663552) * (n : ℝ) ^ 2 ≤ finiteConditionNumber ((harary3Graph n).lapMatrix ℝ) := by
  let m := n / 2
  let q := m / 8
  have hm8 : 8 ≤ m := by omega
  have hq1 : 1 ≤ q := by omega
  have hm16q : m ≤ 16 * q := by omega
  have h6qm : 6 * q < m := by omega
  let S₁ : Finset (Fin n) := Finset.univ.filter fun u ↦ u.val ≤ q
  let S₂ : Finset (Fin n) := Finset.univ.filter fun u ↦ 3 * q ≤ u.val ∧ u.val ≤ m - 3 * q
  have hS₁_card : S₁.card = q + 1 := by
    simpa [S₁] using card_fin_Icc_le n 0 q (by omega) (by omega)
  have hS₂_card : S₂.card = m - 3 * q + 1 - 3 * q :=
    card_fin_Icc_le n (3 * q) (m - 3 * q) (by omega) (by omega)
  have hval : ∀ u : Fin n, u.val < m →
      harary3Potential n u = ((min u.val (m - u.val) : ℕ) : ℝ) := by
    intro u hu
    by_cases hev : n % 2 = 0
    · rw [harary3Potential_even hev u, show n / 2 = m from rfl, Nat.mod_eq_of_lt hu]
    · exact harary3Potential_odd_le hev (by omega : u.val ≤ m)
  have hf₁ : ∀ u ∈ S₁, harary3Potential n u ≤ (q : ℝ) := fun u hu ↦ by
    have hqu : u.val ≤ q := (Finset.mem_filter.mp hu).2
    rw [hval u (by omega)]
    exact_mod_cast (Nat.min_le_left u.val (m - u.val)).trans hqu
  have hf₂ : ∀ u ∈ S₂, ((3 * q : ℕ) : ℝ) ≤ harary3Potential n u := fun u hu ↦ by
    have hlu := (Finset.mem_filter.mp hu).2
    rw [hval u (by omega)]
    exact_mod_cast le_min hlu.1 (by omega)
  have hadj : (harary3Graph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    ⟨by simp [Fin.ext_iff], Or.inl ((cycleGraph_adj_iff_val_loc (by omega)).mpr
      (Or.inl (by change (0 + 1) % n = 1; rw [Nat.mod_eq_of_lt (by omega)])))⟩
  have hS₁_ge : (1 / 48 : ℝ) * (n : ℝ) ≤ (S₁.card : ℝ) := by
    have hnat : n ≤ 48 * S₁.card := by rw [hS₁_card]; omega
    have hr : (n : ℝ) ≤ 48 * (S₁.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hS₂_ge : (1 / 24 : ℝ) * (n : ℝ) ≤ (S₂.card : ℝ) := by
    have hnat : n ≤ 24 * S₂.card := by rw [hS₂_card]; omega
    have hr : (n : ℝ) ≤ 24 * (S₂.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hba_ge : (1 / 24 : ℝ) * (n : ℝ) ≤ ((3 * q : ℕ) : ℝ) - (q : ℝ) := by
    have hdiff : ((3 * q : ℕ) : ℝ) - (q : ℝ) = ((2 * q : ℕ) : ℝ) := by push_cast; ring
    have hnat : n ≤ 24 * (2 * q) := by omega
    have hr : (n : ℝ) ≤ 24 * ((2 * q : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hdiff]; linarith
  have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (by omega : 0 < S₁.card)
  have hS₂_ne : S₂.Nonempty := Finset.card_pos.mp (by omega : 0 < S₂.card)
  have hab : (q : ℝ) < ((3 * q : ℕ) : ℝ) := by exact_mod_cast (by omega : q < 3 * q)
  have hres := finiteConditionNumber_ge_quad_of_lipschitz (harary3Graph n)
    (harary3Graph_structure (by omega)).1 hadj (harary3Potential_lipschitz (by omega))
    (by decide : 1 ≤ 4) (harary3Graph_structure (by omega)).2.1 hab hS₁_ne hS₂_ne hf₁ hf₂
    (by norm_num : (0 : ℝ) < 1 / 48) (by norm_num : (0 : ℝ) < 1 / 24)
    (by norm_num : (0 : ℝ) < 1 / 24)
    (by simpa [Fintype.card_fin] using hS₁_ge)
    (by simpa [Fintype.card_fin] using hS₂_ge)
    (by simpa [Fintype.card_fin] using hba_ge)
  rw [Fintype.card_fin] at hres
  refine le_trans (le_of_eq (by norm_num)) hres

/-- **Table III (`H_{k, n}` Harary `(No)` with `k = 3`)**: `Nil, Nil, Nil`. -/
theorem harary3Graph_no_advantage :
    let N := fun n : ℕ ↦ (systemSize ((harary3Graph (n + 5)).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((harary3Graph (n + 5)).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((harary3Graph (n + 5)).lapMatrix ℝ)
    HasNoHhlAdvantage N s κ ∧ HasNoCksOneAdvantage N s κ ∧ HasNoDreamQlsAdvantage N s κ := by
  intro N s κ
  have hN_eq : ∀ n, N n = ((n + 5 : ℕ) : ℝ) := fun n ↦ by
    change (systemSize _ : ℝ) = _; rw [systemSize_def, Fintype.card_fin]
  have hN_tend : Tendsto N atTop atTop := by
    rw [show N = fun n : ℕ ↦ ((n + 5 : ℕ) : ℝ) from funext hN_eq]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 5)
  have hne : ∀ n, harary3Graph (n + 5) ≠ ⊥ := fun n hbot ↦ by
    have hadj : (harary3Graph (n + 5)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      ⟨by simp, Or.inl ((cycleGraph_adj_iff_val_loc (by omega)).mpr
        (Or.inl (by change (0 + 1) % (n + 5) = 1; rw [Nat.mod_eq_of_lt (by omega)])))⟩
    rw [hbot] at hadj; exact hadj
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := Eventually.of_forall fun n ↦ by
    dsimp [s]; rw [matrixSparsity_lapMatrix_simpleGraph_of_ne_bot _ (hne n)]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hs_bd : ∀ᶠ n in atTop, s n ≤ 5 := Eventually.of_forall fun n ↦ by
    dsimp [s]; exact_mod_cast (harary3Graph_structure (by omega : 5 ≤ n + 5)).2.2.1
  have hκ_bd : ∀ᶠ n in atTop, ((1 : ℝ) / 663552) * N n ^ 2 ≤ κ n := by
    filter_upwards [eventually_ge_atTop 11] with n hn
    rw [hN_eq n]
    exact harary3Graph_quadratic_condition (by omega)
  exact no_advantage_of_bounded_sparsity_and_quad_kappa (by norm_num) hN_tend hs1 hs_bd hκ_bd

private def hararyEdgePotential (n : ℕ) (u : Fin n) : ℝ :=
  let k := n / 2
  if u.val ≤ k then ((min u.val (k - u.val) : ℕ) : ℝ)
  else ((min (u.val - k) (n - u.val) : ℕ) : ℝ)

private lemma hararyEdgePotential_le {n : ℕ} {u : Fin n} (hu : u.val ≤ n / 2) :
    hararyEdgePotential n u = ((min u.val (n / 2 - u.val) : ℕ) : ℝ) := by
  simp [hararyEdgePotential, hu]

private lemma hararyEdgePotential_gt {n : ℕ} {u : Fin n} (hu : ¬ u.val ≤ n / 2) :
    hararyEdgePotential n u = ((min (u.val - n / 2) (n - u.val) : ℕ) : ℝ) := by
  simp [hararyEdgePotential, hu]

private lemma hararyEdgePotential_lipschitz {n : ℕ} (hn : 8 ≤ n) (u v : Fin n)
    (huv : (hararyEdgeGraph n).Adj u v) :
    |hararyEdgePotential n u - hararyEdgePotential n v| ≤ 1 := by
  let k := n / 2
  rw [hararyEdgeGraph_adj] at huv
  rcases huv with hcyc | ⟨_, hch | hch⟩
  · have hstep : ∀ a b : Fin n, (a.val + 1) % n = b.val →
        |hararyEdgePotential n a - hararyEdgePotential n b| ≤ 1 := by
      intro a b hab
      have ha := a.isLt; have hb := b.isLt
      by_cases ha_last : a.val + 1 = n
      · have hb0 : b.val = 0 := by rw [← hab, ha_last, Nat.mod_self]
        have h1 : ¬ a.val ≤ k := by omega
        have h2 : b.val ≤ k := by omega
        rw [hararyEdgePotential_gt h1, hararyEdgePotential_le h2, show n / 2 = k from rfl, hb0]
        have hmin1 : min (a.val - k) (n - a.val) ≤ 1 := by omega
        have hmin0 : min 0 (k - 0) = 0 := by simp
        rw [hmin0, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast hmin1
      · have hba : b.val = a.val + 1 := by rw [← hab, Nat.mod_eq_of_lt (by omega)]
        by_cases hak : a.val < k
        · have ha1 : a.val ≤ k := by omega
          have hb1 : b.val ≤ k := by omega
          rw [hararyEdgePotential_le ha1, hararyEdgePotential_le hb1]
          exact tent_adj_diff_le_one ha1 hb1 (Or.inl hba.symm)
        · by_cases haeq : a.val = k
          · have ha1 : a.val ≤ k := by omega
            have hb1 : ¬ b.val ≤ k := by omega
            rw [hararyEdgePotential_le ha1, hararyEdgePotential_gt hb1,
              show n / 2 = k from rfl, hba, haeq, show min k (k - k) = 0 by simp,
              show k + 1 - k = 1 by omega]
            have hmin1 : min 1 (n - (k + 1)) ≤ 1 := by omega
            rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast hmin1
          · have ha1 : ¬ a.val ≤ k := by omega
            have hb1 : ¬ b.val ≤ k := by omega
            rw [hararyEdgePotential_gt ha1, hararyEdgePotential_gt hb1, show n / 2 = k from rfl]
            rw [abs_sub_le_iff]; constructor
            · have hr : ((min (a.val - k) (n - a.val) : ℕ) : ℝ) ≤
                  ((min (b.val - k) (n - b.val) : ℕ) : ℝ) + 1 := by
                rw [← Nat.cast_one, ← Nat.cast_add]
                exact_mod_cast (by omega : min (a.val - k) (n - a.val) ≤
                  min (b.val - k) (n - b.val) + 1)
              linarith
            · have hr : ((min (b.val - k) (n - b.val) : ℕ) : ℝ) ≤
                  ((min (a.val - k) (n - a.val) : ℕ) : ℝ) + 1 := by
                rw [← Nat.cast_one, ← Nat.cast_add]
                exact_mod_cast (by omega : min (b.val - k) (n - b.val) ≤
                  min (a.val - k) (n - a.val) + 1)
              linarith
    rcases (cycleGraph_adj_iff_val_loc (by omega)).mp hcyc with h | h
    · exact hstep u v h
    · rw [abs_sub_comm]; exact hstep v u h
  · rw [hararyEdgePotential_le (by omega : u.val ≤ k),
      hararyEdgePotential_le (by omega : v.val ≤ k), show n / 2 = k from rfl, hch.1, hch.2]
    dsimp [k]; rw [Nat.sub_self]; simp
  · rw [hararyEdgePotential_le (by omega : u.val ≤ k),
      hararyEdgePotential_le (by omega : v.val ≤ k), show n / 2 = k from rfl, hch.1, hch.2]
    dsimp [k]; rw [Nat.sub_self]; simp

/-- **Quadratic $\Omega(N^2)$ condition-number lower bound** for `hararyEdgeGraph n` (`16 ≤ n`). -/
theorem hararyEdgeGraph_quadratic_condition {n : ℕ} (hn : 16 ≤ n) :
    ((1 : ℝ) / 497664) * (n : ℝ) ^ 2 ≤ finiteConditionNumber ((hararyEdgeGraph n).lapMatrix ℝ) := by
  let m := n / 2
  let q := m / 8
  have hm8 : 8 ≤ m := by omega
  have hq1 : 1 ≤ q := by omega
  let S₁ : Finset (Fin n) := Finset.univ.filter fun u ↦ u.val ≤ q
  let S₂ : Finset (Fin n) := Finset.univ.filter fun u ↦ 3 * q ≤ u.val ∧ u.val ≤ m - 3 * q
  have hS₁_card : S₁.card = q + 1 := by
    simpa [S₁] using card_fin_Icc_le n 0 q (by omega) (by omega)
  have hS₂_card : S₂.card = m - 3 * q + 1 - 3 * q :=
    card_fin_Icc_le n (3 * q) (m - 3 * q) (by omega) (by omega)
  have hval : ∀ u : Fin n, u.val < m →
      hararyEdgePotential n u = ((min u.val (m - u.val) : ℕ) : ℝ) := fun u hu ↦
    hararyEdgePotential_le (by omega : u.val ≤ m)
  have hf₁ : ∀ u ∈ S₁, hararyEdgePotential n u ≤ (q : ℝ) := fun u hu ↦ by
    have hqu : u.val ≤ q := (Finset.mem_filter.mp hu).2
    rw [hval u (by omega)]
    exact_mod_cast (Nat.min_le_left u.val (m - u.val)).trans hqu
  have hf₂ : ∀ u ∈ S₂, ((3 * q : ℕ) : ℝ) ≤ hararyEdgePotential n u := fun u hu ↦ by
    have hlu := (Finset.mem_filter.mp hu).2
    rw [hval u (by omega)]
    exact_mod_cast le_min hlu.1 (by omega)
  have hadj : (hararyEdgeGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    Or.inl ((cycleGraph_adj_iff_val_loc (by omega)).mpr
      (Or.inl (by change (0 + 1) % n = 1; rw [Nat.mod_eq_of_lt (by omega)])))
  have hS₁_ge : (1 / 48 : ℝ) * (n : ℝ) ≤ (S₁.card : ℝ) := by
    have hnat : n ≤ 48 * S₁.card := by rw [hS₁_card]; omega
    have hr : (n : ℝ) ≤ 48 * (S₁.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hS₂_ge : (1 / 24 : ℝ) * (n : ℝ) ≤ (S₂.card : ℝ) := by
    have hnat : n ≤ 24 * S₂.card := by rw [hS₂_card]; omega
    have hr : (n : ℝ) ≤ 24 * (S₂.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hba_ge : (1 / 24 : ℝ) * (n : ℝ) ≤ ((3 * q : ℕ) : ℝ) - (q : ℝ) := by
    have hdiff : ((3 * q : ℕ) : ℝ) - (q : ℝ) = ((2 * q : ℕ) : ℝ) := by push_cast; ring
    have hnat : n ≤ 24 * (2 * q) := by omega
    have hr : (n : ℝ) ≤ 24 * ((2 * q : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hdiff]; linarith
  have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (by omega : 0 < S₁.card)
  have hS₂_ne : S₂.Nonempty := Finset.card_pos.mp (by omega : 0 < S₂.card)
  have hab : (q : ℝ) < ((3 * q : ℕ) : ℝ) := by exact_mod_cast (by omega : q < 3 * q)
  have hres := finiteConditionNumber_ge_quad_of_lipschitz (hararyEdgeGraph n)
    (hararyEdgeGraph_structure (by omega)).1 hadj (hararyEdgePotential_lipschitz (by omega))
    (by decide : 1 ≤ 3) (hararyEdgeGraph_structure (by omega)).2.2.1 hab hS₁_ne hS₂_ne hf₁ hf₂
    (by norm_num : (0 : ℝ) < 1 / 48) (by norm_num : (0 : ℝ) < 1 / 24)
    (by norm_num : (0 : ℝ) < 1 / 24)
    (by simpa [Fintype.card_fin] using hS₁_ge)
    (by simpa [Fintype.card_fin] using hS₂_ge)
    (by simpa [Fintype.card_fin] using hba_ge)
  rw [Fintype.card_fin] at hres
  refine le_trans (le_of_eq (by norm_num)) hres

/-- **Table III (`H_{n, m}` Harary `(No)` with `m = n + 1`)**: `Nil, Nil, Nil`. -/
theorem hararyEdgeGraph_no_advantage :
    let N := fun n : ℕ ↦ (systemSize ((hararyEdgeGraph (n + 5)).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((hararyEdgeGraph (n + 5)).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((hararyEdgeGraph (n + 5)).lapMatrix ℝ)
    HasNoHhlAdvantage N s κ ∧ HasNoCksOneAdvantage N s κ ∧ HasNoDreamQlsAdvantage N s κ := by
  intro N s κ
  have hN_eq : ∀ n, N n = ((n + 5 : ℕ) : ℝ) := fun n ↦ by
    change (systemSize _ : ℝ) = _; rw [systemSize_def, Fintype.card_fin]
  have hN_tend : Tendsto N atTop atTop := by
    rw [show N = fun n : ℕ ↦ ((n + 5 : ℕ) : ℝ) from funext hN_eq]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 5)
  have hs_eq : ∀ n, s n = 4 := fun n ↦ by
    dsimp [s]; rw [(hararyEdgeGraph_structure (by omega : 4 ≤ n + 5)).2.2.2]; norm_num
  have hκ_bd : ∀ᶠ n in atTop, ((1 : ℝ) / 497664) * N n ^ 2 ≤ κ n := by
    filter_upwards [eventually_ge_atTop 11] with n hn
    rw [hN_eq n]
    exact hararyEdgeGraph_quadratic_condition (by omega)
  exact no_advantage_of_bounded_sparsity_and_quad_kappa (C := 4) (by norm_num) hN_tend
    (Eventually.of_forall fun n ↦ by rw [hs_eq n]; norm_num)
    (Eventually.of_forall fun n ↦ by rw [hs_eq n]) hκ_bd

end HararyGraphs

end Papers.arxiv_2509_00913

end
