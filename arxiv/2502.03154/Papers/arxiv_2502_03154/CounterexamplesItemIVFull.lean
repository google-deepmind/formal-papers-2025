module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Kristensen, Mathias Løkkegaard
   Laursen, "Infinite products with algebraic numbers", arXiv:2502.03154,
   https://arxiv.org/abs/2502.03154v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Papers.arxiv_2502_03154.Defs
public import Papers.arxiv_2502_03154.Theorem2Phase
public import TauCeti.NumberTheory.Height.House

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Papers.arxiv_2502_03154.CounterexamplesItemIVFullAux
import Papers.arxiv_2502_03154.MainResults

/-!
# Full-Hypothesis Counterexamples to Lemma 17 Item IV and Remark Bullet 3 Under `X * R < 1`

This module formalizes:

- `Papers.arxiv_2502_03154.not_lemma_Re_gt_full_of_mul_lt_one`: refuting Lemma 17 Item IV
  (`lem:Re>`, `main.tex:864–875`) under `X * R < 1` (`1 < X * √(1 + R^2)`) with **all** standing
  hypotheses of Theorem 2 and Lemma 17—including `hprod_house` (`main.tex:160`), `hlimsup = ⊤`
  for every `D ≥ 1` (`main.tex:169`), and `X = ⨆ m, ∑' n, b_{n,m} / ‖α_{n,m}‖` (`R = 1`).
- `Papers.arxiv_2502_03154.not_thm_main2_remark_bullet3_of_mul_lt_one`: refuting Theorem 2 Remark
  Bullet 3 (`main.tex:185`) itself under `X * R < 1` (`1 < X * √(1 + R^2)`) with **all**
  standing hypotheses of Theorem 2 (`hprod_house`, `hlimsup = ⊤` for every `D ≥ 1`, and
  `X = ⨆ m, ∑' n, b_{n,m} / ‖α_{n,m}‖`), since `doubleProd α b = diagPartialProd α b 4 ∈ ℚ`
  gives `algDeg K (doubleProd α b) = 1 ≤ D` for every `D ≥ 1`.

This proves that replacing `X * R < 1` by the Cauchy–Schwarz condition `X * √(1 + R^2) < 1` in
`PhaseCondition` and `thm_main2_remark_bullet3` is a mathematically necessary repair.
-/

public section

namespace Papers.arxiv_2502_03154

open Filter Real Set
open scoped Topology

/-! ### 1. Antidiagonal `hprod_house` and factorial-root `hlimsup` bounds -/

private lemma αFull_antidiag_bounds {n : ℕ} (hn : 5 ≤ n) :
    (n : ℝ) ^ (1 + (1 : ℝ)) ≤ ‖αFull n 1‖ ∧
    (∑ j ∈ Finset.Icc 1 n, ‖(bFull (n - j + 1) j : ℂ) / αFull (n - j + 1) j‖) ≤
      ‖αFull n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖αFull n 1‖)) ^ (3 + (1 : ℝ))) ∧
    (∏ j ∈ Finset.Icc 1 n, TauCeti.house (αFull (n - j + 1) j)) ≤
      ‖αFull n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖αFull n 1‖)) ^ (3 + (1 : ℝ))) := by
  set k : ℕ := n - 5
  have hk_def : k = n - 5 := rfl
  have hnm_eq : n - 1 = k + 4 := by omega
  set st := stepState k
  set tr := stepTrans k
  have htr_c_gt : k + 4 < tr.c := stepTrans_c_gt k
  have htr_T_ge : k + 5 ≤ tr.T := stepTrans_T_ge k
  have htr_p_pos : 1 ≤ tr.p := stepTrans_p_pos k
  set C_prod : ℕ := (3 * st.Q) ^ (k + 3) * ∏ m ∈ Finset.Icc 3 (k + 4), (st.factors m).den
  set C_sum : ℕ := 3 * tr.c + (k + 4)
  set e_idx : ℕ := max 25 (max C_prod C_sum)
  have hQ1 : 1 ≤ st.Q := (by decide : 1 ≤ 200).trans st.hQ_ge
  have hp1 : 1 ≤ tr.p := htr_p_pos
  have hnorm_n : ‖αFull n 1‖ = (st.Q : ℝ) * (tr.p : ℝ) := αFull_col1_norm hn
  have hnorm_pos : 0 < ‖αFull n 1‖ := by rw [hnorm_n]; positivity
  have h2_Cprod : 2 ^ (2 ^ e_idx) ≤ st.Q * tr.p := tr.hCprod_le
  have he_ge25 : 25 ≤ e_idx := le_max_left _ _
  have hy_ge_2_400 : (2 : ℝ) ^ (400 : ℕ) ≤ ((2 ^ (2 ^ e_idx) : ℕ) : ℝ) := by
    have h1 : (2 : ℝ) ^ (400 : ℕ) ≤ (2 : ℝ) ^ (2 ^ 25) :=
      pow_le_pow_right₀ one_le_two (by decide)
    have h2 : 2 ^ 25 ≤ 2 ^ e_idx := Nat.pow_le_pow_right zero_lt_two he_ge25
    have h3 : (2 : ℝ) ^ (2 ^ 25) ≤ ((2 ^ (2 ^ e_idx) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ one_le_two h2
    exact h1.trans h3
  have hy_le_norm : ((2 ^ (2 ^ e_idx) : ℕ) : ℝ) ≤ ‖αFull n 1‖ := by
    rw [hnorm_n]; exact_mod_cast h2_Cprod
  have hrpow_mono := rpow_inv_loglog_pow4_mono hy_ge_2_400 hy_le_norm
  have he_le_rpow : (e_idx : ℝ) ≤
      ‖αFull n 1‖ ^ (1 / (Real.log (Real.log ‖αFull n 1‖)) ^ (3 + (1 : ℝ))) :=
    (nat_le_rpow_inv_loglog_pow4_two_pow_two_pow he_ge25).trans hrpow_mono
  have hCsum_le : (C_sum : ℝ) ≤
      ‖αFull n 1‖ ^ (1 / (Real.log (Real.log ‖αFull n 1‖)) ^ (3 + (1 : ℝ))) := by
    have h1 : C_sum ≤ e_idx := (le_max_right _ _).trans (le_max_right _ _)
    exact (Nat.cast_le.mpr h1).trans he_le_rpow
  have hCprod_le : (C_prod : ℝ) ≤
      ‖αFull n 1‖ ^ (1 / (Real.log (Real.log ‖αFull n 1‖)) ^ (3 + (1 : ℝ))) := by
    have h1 : C_prod ≤ e_idx := (le_max_left _ _).trans (le_max_right _ _)
    exact (Nat.cast_le.mpr h1).trans he_le_rpow
  have hsq_bounds := stepState_u_sq_add_v_sq_bounds st
  have hT_ge_Qp : st.Q * tr.p ≤ tr.T - (k + 4) := by
    have hk4_le_p : k + 4 ≤ tr.p := by
      have hlt : k + 4 < 2 ^ (k + 4) := Nat.lt_two_pow_self
      have hpow : 2 ^ (k + 4) ≤ 2 ^ (k + 24) := Nat.pow_le_pow_right zero_lt_two (by omega)
      have hc1 : 1 ≤ tr.c := (by omega : 1 ≤ k + 4).trans htr_c_gt.le
      have h1 : 2 ^ (k + 24) * 400 ≤ tr.p :=
        (Nat.mul_le_mul_right 400 (Nat.le_mul_of_pos_right _ hc1)).trans
          (by simpa only [← tr.hc_def] using tr.hp_small)
      exact (hlt.le.trans (hpow.trans (Nat.le_mul_of_pos_right _ (by decide)))).trans h1
    have hT_big : 2 * (st.Q * tr.p) ≤ tr.T := by
      have hT_def : tr.T = tr.p * (st.u ^ 2 + st.v ^ 2) + tr.c := tr.hT_def
      have h2Q : 2 * st.Q ≤ st.u ^ 2 + st.v ^ 2 := by
        have h1 : (19805 : ℚ) / 40000 * (st.Q : ℚ) ^ 2 ≤ (st.u : ℚ) ^ 2 + (st.v : ℚ) ^ 2 := by
          have hQpos : (0 : ℚ) < st.Q := Nat.cast_pos.mpr hQ1
          have h0 : (0 : ℚ) ≤ (1 / 200 : ℚ) * (1 / 2 : ℚ) ^ k := by positivity
          have hu : (98 / 200 : ℚ) * st.Q ≤ st.u := (le_div_iff₀ hQpos).mp (by linarith [st.hu_lo])
          have hv : (101 / 200 : ℚ) * st.Q ≤ st.v := (le_div_iff₀ hQpos).mp st.hv_lo
          nlinarith
        have hQ200 : (200 : ℚ) ≤ st.Q := by exact_mod_cast st.hQ_ge
        have h2 : (2 : ℚ) * st.Q ≤ (st.u : ℚ) ^ 2 + (st.v : ℚ) ^ 2 := by nlinarith
        exact_mod_cast h2
      calc 2 * (st.Q * tr.p) = tr.p * (2 * st.Q) := by ring
        _ ≤ tr.p * (st.u ^ 2 + st.v ^ 2) := Nat.mul_le_mul_left _ h2Q
        _ ≤ tr.T := hT_def ▸ Nat.le_add_right _ _
    have hk4_Qp : k + 4 ≤ st.Q * tr.p := hk4_le_p.trans (Nat.le_mul_of_pos_left tr.p hQ1)
    omega
  have hT_ge_k5 : k + 5 ≤ tr.T := htr_T_ge
  have hT_le_3QQp : tr.T ≤ 3 * st.Q * (st.Q * tr.p) := by
    have hT_def : tr.T = tr.p * (st.u ^ 2 + st.v ^ 2) + tr.c := tr.hT_def
    have hc_le : tr.c ≤ st.Q := by
      have hQpos : (0 : ℚ) < st.Q := Nat.cast_pos.mpr hQ1
      have hu : (st.u : ℚ) ≤ (99 / 200 : ℚ) * st.Q := (div_le_iff₀ hQpos).mp st.hu_hi
      have hQ200 : (200 : ℚ) ≤ st.Q := by exact_mod_cast st.hQ_ge
      have h1 : (tr.c : ℚ) ≤ st.Q := by
        have hc_eq : (tr.c : ℚ) = 2 * st.u + 1 := by exact_mod_cast tr.hc_def
        linarith
      exact_mod_cast h1
    have hmul_eq : tr.p * st.Q ^ 2 = st.Q * (st.Q * tr.p) := by ring
    calc tr.T = tr.p * (st.u ^ 2 + st.v ^ 2) + tr.c := hT_def
      _ ≤ tr.p * st.Q ^ 2 + st.Q := Nat.add_le_add (Nat.mul_le_mul_left _ hsq_bounds.2) hc_le
      _ ≤ st.Q * (st.Q * tr.p) + st.Q * (st.Q * tr.p) :=
          Nat.add_le_add (le_of_eq hmul_eq)
            (Nat.le_mul_of_pos_right st.Q (Nat.mul_pos hQ1 hp1))
      _ = 2 * (st.Q * (st.Q * tr.p)) := by ring
      _ ≤ 3 * (st.Q * (st.Q * tr.p)) := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * st.Q * (st.Q * tr.p) := by ring
  refine ⟨?_, ?_, ?_⟩
  · have hn2 : n ^ 2 ≤ st.Q * tr.p := by
      have h2 : n ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      have h3 : (2 ^ n) ^ 2 = 2 ^ (2 * n) := by rw [← pow_mul]; ring_nf
      have h4 : 2 * n ≤ (8 * (k + 6)) ^ (k + 6) * (k + 6).factorial := by
        have hk6 : k + 6 = n + 1 := by omega
        rw [hk6]
        have hfac : 1 ≤ (n + 1).factorial := Nat.factorial_pos _
        have h8 : 2 * n ≤ (8 * (n + 1)) ^ (n + 1) := by
          calc 2 * n ≤ 8 * (n + 1) := by omega
            _ ≤ (8 * (n + 1)) ^ (n + 1) := Nat.le_self_pow (by omega) _
        exact h8.trans (Nat.le_mul_of_pos_right _ hfac)
      have hElim := tr.hElim_le
      have h5 : n ^ 2 ≤ 2 ^ ((8 * (k + 6)) ^ (k + 6) * (k + 6).factorial) :=
        h2.trans (h3 ▸ Nat.pow_le_pow_right zero_lt_two h4)
      exact h5.trans hElim
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, hnorm_n]
    exact_mod_cast hn2
  · have hterm_le : ∀ j ∈ Finset.Icc 1 n,
        ‖(bFull (n - j + 1) j : ℂ) / αFull (n - j + 1) j‖ ≤
          (if j = 1 ∨ j = 2 ∨ j = n then (tr.c : ℝ) else 1) / ‖αFull n 1‖ := by
      intro j hj
      obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
      rw [norm_div, Complex.norm_natCast]
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      · rw [show n - 1 + 1 = n by omega, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h),
          bFull_col1_ge5 hn]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj2) with rfl | hj3
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr (Or.inl rfl)) h)]
          have hn_sub : 4 ≤ n - 2 + 1 := by omega
          have hb : bFull (n - 2 + 1) 2 = tr.c := by
            rw [bFull_col2_ge4 hn_sub, show n - 2 + 1 - 4 = k by omega]
          have hα : ‖αFull (n - 2 + 1) 2‖ = ‖αFull n 1‖ := by
            rw [αFull_col2_norm hn_sub, hnorm_n, show n - 2 + 1 - 4 = k by omega]
          rw [hb, hα]
        · rcases eq_or_lt_of_le hjn with hjn_eq | hjlt
          · rw [hjn_eq, Nat.sub_self, zero_add,
              ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr (Or.inr rfl)) h),
              bFull_row_n1 hn, αFull_row_n1 hn, norm_neg, Complex.norm_natCast, hnorm_n,
              show n - 5 = k by omega]
            have hb_le : tr.c - (n - 1) + 2 ≤ tr.c := by
              have hnm2 : 2 ≤ n - 1 := by omega
              omega
            have hT_lb : st.Q * tr.p ≤ tr.T - (n - 1) + 2 := by
              rw [hnm_eq]
              omega
            exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hb_le)
              (by exact_mod_cast Nat.mul_pos hQ1 hp1) (by exact_mod_cast hT_lb)
          · have hnot : ¬(j = 1 ∨ j = 2 ∨ j = n) := by omega
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
            have hn5' : 2 ≤ n - j + 1 := by omega
            have hj3' : 3 ≤ j := by omega
            have hsum5 : 5 ≤ (n - j + 1) + j - 1 := by omega
            have hb : bFull (n - j + 1) j = (st.factors j).num.natAbs := by
              rw [bFull_mid hn5' hj3' hsum5, show n - j + 1 + j - 6 = k by omega]
            have hα : αFull (n - j + 1) j = -(((st.factors j).den * (tr.T - j + 3) : ℕ) : ℂ) := by
              rw [αFull_mid hn5' hj3' hsum5, show n - j + 1 + j - 6 = k by omega]
            rw [hb, hα, norm_neg, Complex.norm_natCast, hnorm_n]
            have hfac := st.hfac j (by omega) (by omega)
            have hnum_le_den : (st.factors j).num.natAbs ≤ (st.factors j).den := by
              have hpos : 0 < st.factors j := by
                have : (0 : ℚ) ≤ (1 / 10 : ℚ) * (1 / 2 : ℚ) ^ k := by positivity
                linarith [hfac.1]
              have hrat_lt : ((st.factors j).num : ℚ) / ((st.factors j).den : ℚ) < 1 := by
                rw [Rat.num_div_den]; exact hfac.2
              have hden_pos : (0 : ℚ) < (st.factors j).den := by positivity
              have hle : (st.factors j).num ≤ (st.factors j).den := by
                exact_mod_cast ((div_lt_one hden_pos).mp hrat_lt).le
              have hnum_pos : 0 < (st.factors j).num := Rat.num_pos.mpr hpos
              have hnatZ : ((st.factors j).num.natAbs : ℤ) = (st.factors j).num :=
                Int.natAbs_of_nonneg hnum_pos.le
              omega
            have hj_le_k4 : j ≤ k + 4 := by omega
            have hT_sub_le : tr.T - (k + 4) ≤ tr.T - j + 3 := by omega
            have hT_lb : st.Q * tr.p ≤ tr.T - j + 3 := hT_ge_Qp.trans hT_sub_le
            have hden_pos : 1 ≤ (st.factors j).den := (st.factors j).pos
            calc ((st.factors j).num.natAbs : ℝ) / (((st.factors j).den * (tr.T - j + 3) : ℕ) : ℝ)
                ≤ ((st.factors j).den : ℝ) / (((st.factors j).den * (tr.T - j + 3) : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hnum_le_den) (by positivity)
              _ = 1 / ((tr.T - j + 3 : ℕ) : ℝ) := by
                  have hden0 : (st.factors j).den ≠ 0 := by omega
                  rw [Nat.cast_mul]; field_simp [Nat.cast_ne_zero.mpr hden0]
              _ ≤ 1 / ((st.Q : ℝ) * (tr.p : ℝ)) :=
                  one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos hQ1 hp1)
                    (by exact_mod_cast hT_lb)
    have hsum_le : (∑ j ∈ Finset.Icc 1 n, ‖(bFull (n - j + 1) j : ℂ) / αFull (n - j + 1) j‖) ≤
        (C_sum : ℝ) / ‖αFull n 1‖ := by
      have h1 := Finset.sum_le_sum hterm_le
      rw [← Finset.sum_div] at h1
      refine h1.trans (div_le_div_of_nonneg_right ?_ hnorm_pos.le)
      have hsplit : Finset.Icc 1 n = insert 1 (insert 2 (insert n (Finset.Icc 3 (n - 1)))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega)]
      simp only [↓reduceIte, true_or, or_true]
      have hcongr : ∀ j ∈ Finset.Icc 3 (n - 1),
          (if j = 1 ∨ j = 2 ∨ j = n then (tr.c : ℝ) else 1) = 1 := fun j hj ↦ by
        obtain ⟨hj3, hjn1⟩ := Finset.mem_Icc.mp hj
        exact ite_eq_right_iff.mpr (fun h ↦ by omega)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have hC : (3 : ℝ) * (tr.c : ℝ) + ((n - 1 + 1 - 3 : ℕ) : ℝ) ≤ (C_sum : ℝ) := by
        have hN : 3 * tr.c + (n - 1 + 1 - 3) ≤ C_sum := by dsimp [C_sum]; omega
        exact_mod_cast hN
      linarith
    rw [add_comm (-1 : ℝ), Real.rpow_add hnorm_pos, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact hsum_le.trans (div_le_div_of_nonneg_right hCsum_le hnorm_pos.le)
  · have hprod_le : (∏ j ∈ Finset.Icc 1 n, TauCeti.house (αFull (n - j + 1) j)) ≤
        (C_prod : ℝ) * ‖αFull n 1‖ ^ n := by
      have hterm : ∀ j ∈ Finset.Icc 1 n,
          TauCeti.house (αFull (n - j + 1) j) ≤
            (if j = 1 ∨ j = 2 then (1 : ℝ)
             else if j = n then (3 * st.Q : ℝ)
             else ((st.factors j).den * (3 * st.Q) : ℕ)) * ‖αFull n 1‖ := by
        intro j hj
        obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
        rw [αFull_house_eq_norm _ _ (by omega) hj1]
        rcases eq_or_lt_of_le hj1 with rfl | hj2
        · rw [show n - 1 + 1 = n by omega,
            ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h), one_mul]
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj2) with rfl | hj3
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h), one_mul,
              αFull_col2_norm (by omega), hnorm_n, show n - 2 + 1 - 4 = k by omega]
          · rcases eq_or_lt_of_le hjn with hjn_eq | hjlt
            · rw [hjn_eq, Nat.sub_self, zero_add,
                ite_eq_right_iff.mpr (fun h ↦ by omega),
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
                αFull_row_n1 hn, norm_neg, Complex.norm_natCast, hnorm_n, show n - 5 = k by omega]
              have hle : tr.T - (n - 1) + 2 ≤ 3 * st.Q * (st.Q * tr.p) := by
                have h1 : tr.T - (k + 4) + 2 ≤ tr.T := by omega
                rw [hnm_eq]
                exact h1.trans hT_le_3QQp
              exact_mod_cast hle
            · have hnot12 : ¬(j = 1 ∨ j = 2) := by omega
              have hnotn : j ≠ n := by omega
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot12),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hnotn)]
              have hn5' : 2 ≤ n - j + 1 := by omega
              have hj3' : 3 ≤ j := by omega
              have hsum5 : 5 ≤ (n - j + 1) + j - 1 := by omega
              have hα : αFull (n - j + 1) j =
                  -(((st.factors j).den * (tr.T - j + 3) : ℕ) : ℂ) := by
                rw [αFull_mid hn5' hj3' hsum5, show n - j + 1 + j - 6 = k by omega]
              rw [hα, norm_neg, Complex.norm_natCast, hnorm_n]
              have hjT : j ≤ tr.T := (by omega : j ≤ k + 5).trans hT_ge_k5
              have hle : (st.factors j).den * (tr.T - j + 3) ≤
                  (st.factors j).den * (3 * st.Q) * (st.Q * tr.p) := by
                have h1 : tr.T - j + 3 ≤ 3 * st.Q * (st.Q * tr.p) :=
                  (by omega : tr.T - j + 3 ≤ tr.T).trans hT_le_3QQp
                calc (st.factors j).den * (tr.T - j + 3)
                    ≤ (st.factors j).den * (3 * st.Q * (st.Q * tr.p)) :=
                      Nat.mul_le_mul_left _ h1
                  _ = (st.factors j).den * (3 * st.Q) * (st.Q * tr.p) := by ring
              exact_mod_cast hle
      have hsplit : Finset.Icc 1 n = insert 1 (insert 2 (insert n (Finset.Icc 3 (n - 1)))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hprod1 := Finset.prod_le_prod₀
        (fun j _ ↦ TauCeti.house_nonneg (αFull (n - j + 1) j)) hterm
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel] at hprod1
      refine hprod1.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hnorm_pos.le n))
      rw [hsplit, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega)]
      simp only [↓reduceIte, true_or, or_true, one_mul, show ¬(n = 1 ∨ n = 2) by omega]
      have hcongr : ∀ j ∈ Finset.Icc 3 (n - 1),
          (if j = 1 ∨ j = 2 then (1 : ℝ)
           else if j = n then (3 * st.Q : ℝ)
           else ((st.factors j).den * (3 * st.Q) : ℕ)) =
          ((st.factors j).den : ℝ) * (3 * st.Q : ℝ) := fun j hj ↦ by
        obtain ⟨hj3, hjn1⟩ := Finset.mem_Icc.mp hj
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
        push_cast; rfl
      rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
        show n - 1 + 1 - 3 = k + 2 by omega]
      have hmul_eq : (3 * (st.Q : ℝ)) *
          ((∏ x ∈ Finset.Icc 3 (n - 1), ((st.factors x).den : ℝ)) * (3 * (st.Q : ℝ)) ^ (k + 2)) =
          (3 * (st.Q : ℝ)) ^ (k + 3) * ∏ x ∈ Finset.Icc 3 (n - 1), ((st.factors x).den : ℝ) := by
        rw [pow_succ']; ring
      rw [hmul_eq]
      dsimp only [C_prod]; push_cast
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
      rw [show n - 1 = k + 4 by omega]
    rw [Real.rpow_add hnorm_pos, Real.rpow_natCast, mul_comm (‖αFull n 1‖ ^ n) _]
    exact hprod_le.trans (mul_le_mul_of_nonneg_right hCprod_le (pow_nonneg hnorm_pos.le n))

private lemma αFull_diagTower_eq (n : ℕ) (hn : 1 ≤ n) :
    diagTower αFull n = IntermediateField.adjoin ℚ {Complex.I} := by
  have hI_mem_1 : Complex.I ∈ diagTower αFull 1 := by
    have hα11 : αFull 1 1 ∈ diagTower αFull 1 := mem_diagTower le_rfl le_rfl (by omega)
    have h11_eq : αFull 1 1 = -(3 : ℂ) - 3 * Complex.I := by
      rw [αFull_col1_le3 (by decide)]; ring
    have hI_eq : Complex.I = (-αFull 1 1 - 3) / 3 := by rw [h11_eq]; ring
    rw [hI_eq]
    exact (diagTower αFull 1).div_mem
      ((diagTower αFull 1).sub_mem ((diagTower αFull 1).neg_mem hα11)
        ((diagTower αFull 1).natCast_mem 3))
      ((diagTower αFull 1).natCast_mem 3)
  refine le_antisymm ?_
    (IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by
      obtain rfl := Set.mem_singleton_iff.mp hz; exact diagTower_mono αFull hn hI_mem_1)
  rw [diagTower_def, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, j, hi, hj, -, rfl⟩
  obtain ⟨x, y, hxy, -⟩ := αFull_gaussian i j hi hj
  rw [hxy]
  exact (IntermediateField.adjoin ℚ {Complex.I}).add_mem
    ((IntermediateField.adjoin ℚ {Complex.I}).intCast_mem _)
    ((IntermediateField.adjoin ℚ {Complex.I}).mul_mem
      ((IntermediateField.adjoin ℚ {Complex.I}).intCast_mem _)
      (IntermediateField.subset_adjoin ℚ {Complex.I} rfl))

private lemma αFull_hlimsup (D : ℕ) (hD : 1 ≤ D) :
    Filter.limsup (fun N : ℕ ↦
      ((‖αFull N 1‖ ^ (1 / ((D : ℝ) ^ N * (N.factorial : ℝ) *
        ∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg αFull n : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤ := by
  have habs_two : ∀ n : ℕ, 1 ≤ n → diagAbsDeg αFull n = 2 := fun n hn ↦ by
    rw [diagAbsDeg_def, αFull_diagTower_eq n hn, finrank_adjoin_I_eq_two]
  refine (EReal.tendsto_coe_atTop.comp ?_).limsup_eq
  refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine eventually_atTop.mpr ⟨max D 5, fun N hN ↦ ?_⟩
  have hND : D ≤ N := (le_max_left _ _).trans hN
  have hN5 : 5 ≤ N := (le_max_right _ _).trans hN
  set k : ℕ := N - 5
  set E_lim : ℕ := (8 * (k + 6)) ^ (k + 6) * (k + 6).factorial
  set W_N : ℕ := D ^ N * N.factorial * 2 ^ (N - 1)
  have hprod_eq : (∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg αFull n : ℝ)) = (2 : ℝ) ^ (N - 1) := by
    have hterm : ∀ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg αFull n : ℝ) = 2 := fun n hn ↦ by
      exact_mod_cast habs_two n (Finset.mem_Icc.mp hn).1
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Icc,
      show N - 1 + 1 - 1 = N - 1 by omega]
  have hW_cast : (D : ℝ) ^ N * (N.factorial : ℝ) *
      (∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg αFull n : ℝ)) = (W_N : ℝ) := by
    rw [hprod_eq]; dsimp [W_N]; push_cast; rfl
  dsimp only; rw [hW_cast]
  have hW_pos : 1 ≤ W_N := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow N D hD) (Nat.factorial_pos N))
    (Nat.one_le_pow _ _ zero_lt_two)
  have hW_le : W_N ≤ (2 * N) ^ N * (N + 1).factorial :=
    calc D ^ N * N.factorial * 2 ^ (N - 1)
        ≤ N ^ N * (N + 1).factorial * 2 ^ N :=
          Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.pow_le_pow_left hND N) (Nat.factorial_le (Nat.le_succ N)))
            (Nat.pow_le_pow_right zero_lt_two (Nat.sub_le N 1))
      _ = (2 * N) ^ N * (N + 1).factorial := by rw [mul_pow]; ring
  have hratio : N * W_N ≤ E_lim := by
    have hN4 : N ≤ 4 ^ N := (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by omega : 2 ≤ 4) N)).le
    have hk6 : k + 6 = N + 1 := by omega
    dsimp only [E_lim]
    rw [hk6]
    calc N * W_N ≤ 4 ^ N * ((2 * N) ^ N * (N + 1).factorial) := Nat.mul_le_mul hN4 hW_le
      _ = (8 * N) ^ N * (N + 1).factorial := by
          rw [← mul_assoc, ← mul_pow, show 4 * (2 * N) = 8 * N by ring]
      _ ≤ (8 * (N + 1)) ^ (N + 1) * (N + 1).factorial :=
          Nat.mul_le_mul_right _
            ((Nat.pow_le_pow_left (by omega) N).trans
              (Nat.pow_le_pow_right (by omega) (Nat.le_succ N)))
  have hexp_ge : (N : ℝ) ≤ (E_lim : ℝ) / (W_N : ℝ) := by
    have hWR : (0 : ℝ) < W_N := by exact_mod_cast hW_pos
    rw [le_div_iff₀ hWR]; exact_mod_cast hratio
  have hS_le : (2 : ℝ) ^ E_lim ≤ ‖αFull N 1‖ := by
    rw [αFull_col1_norm hN5]
    exact_mod_cast (stepTrans k).hElim_le
  calc (2 : ℝ) ^ N = (2 : ℝ) ^ (N : ℝ) := (Real.rpow_natCast 2 N).symm
    _ ≤ (2 : ℝ) ^ ((E_lim : ℝ) / (W_N : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp_ge
    _ = ((2 : ℝ) ^ E_lim) ^ (1 / (W_N : ℝ)) := by
        rw [← Real.rpow_natCast 2 E_lim, ← Real.rpow_mul zero_le_two, mul_one_div]
    _ ≤ ‖αFull N 1‖ ^ (1 / (W_N : ℝ)) := Real.rpow_le_rpow (by positivity) hS_le (by positivity)

/-! ### 2. Row sums, gap inequalities, and Item IV angle bounds -/

private lemma tail_geom_2_24 {f : ℕ → ℝ} (hf_nn : ∀ j : ℕ, 0 ≤ f j)
    (hf_le : ∀ j : ℕ, f j ≤ (1 / 2 ^ 24 : ℝ) * (1 / 2 : ℝ) ^ j) :
    Summable f ∧ 0 ≤ (∑' j : ℕ, f j) ∧ (∑' j : ℕ, f j) ≤ 1 / 1000 := by
  have hgeom : Summable (fun j : ℕ ↦ (1 / 2 ^ 24 : ℝ) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum : Summable f := hgeom.of_nonneg_of_le hf_nn hf_le
  refine ⟨hsum, tsum_nonneg hf_nn, ?_⟩
  calc (∑' j : ℕ, f j) ≤ ∑' j : ℕ, (1 / 2 ^ 24 : ℝ) * (1 / 2 : ℝ) ^ j :=
        hsum.tsum_le_tsum hf_le hgeom
    _ = (1 / 2 ^ 24 : ℝ) * (1 - 1 / 2)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ ≤ 1 / 1000 := by norm_num

private noncomputable def rowTailSeq (j : ℕ) : ℝ :=
  ((stepTrans j).c : ℝ) / (((stepState j).Q : ℝ) * ((stepTrans j).p : ℝ))

private lemma rowTailSeq_bounds (j : ℕ) :
    0 ≤ rowTailSeq j ∧ rowTailSeq j ≤ (1 / 2 ^ 24 : ℝ) * (1 / 2 : ℝ) ^ j := by
  refine ⟨by dsimp only [rowTailSeq]; positivity, ?_⟩
  dsimp only [rowTailSeq]
  have hp_small : 2 ^ (j + 24) * (stepTrans j).c * 400 ≤ (stepTrans j).p := by
    simpa only [← (stepTrans j).hc_def] using (stepTrans j).hp_small
  have hQ1 : 1 ≤ (stepState j).Q := (by decide : 1 ≤ 200).trans (stepState j).hQ_ge
  have hc1 : 1 ≤ (stepTrans j).c := (by omega : 1 ≤ j + 4).trans (stepTrans_c_gt j).le
  have hp1 : 1 ≤ (stepTrans j).p := stepTrans_p_pos j
  have hden_ge : 2 ^ (j + 24) * (stepTrans j).c ≤ (stepState j).Q * (stepTrans j).p :=
    (Nat.le_mul_of_pos_right _ (by decide : 1 ≤ 400)).trans
      (hp_small.trans (Nat.le_mul_of_pos_left _ hQ1))
  have hden_geR : ((2 : ℝ) ^ (j + 24)) * ((stepTrans j).c : ℝ) ≤
      ((stepState j).Q : ℝ) * ((stepTrans j).p : ℝ) := by exact_mod_cast hden_ge
  calc ((stepTrans j).c : ℝ) / (((stepState j).Q : ℝ) * ((stepTrans j).p : ℝ))
      ≤ ((stepTrans j).c : ℝ) / ((2 : ℝ) ^ (j + 24) * ((stepTrans j).c : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_geR
    _ = 1 / (2 : ℝ) ^ (j + 24) := by
        have hc0 : ((stepTrans j).c : ℝ) ≠ 0 := by exact_mod_cast (by omega : (stepTrans j).c ≠ 0)
        field_simp [hc0]
    _ = (1 / 2 ^ 24 : ℝ) * (1 / 2 : ℝ) ^ j := by rw [pow_add, one_div_pow]; ring

private noncomputable def fullGapX : ℝ := 101 / (100 * Real.sqrt 2) + ∑' j : ℕ, rowTailSeq j

private lemma fullGapX_bounds :
    101 / (100 * Real.sqrt 2) ≤ fullGapX ∧
      fullGapX ≤ 101 / (100 * Real.sqrt 2) + 1 / 1000 ∧
      0 ≤ fullGapX ∧ fullGapX < 3 / 4 ∧ 1 < fullGapX * Real.sqrt 2 := by
  obtain ⟨_, hts_nn, hts_le⟩ := tail_geom_2_24 (fun j ↦ (rowTailSeq_bounds j).1)
    (fun j ↦ (rowTailSeq_bounds j).2)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hfin_lt : 101 / (100 * Real.sqrt 2) ≤ 72 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : (101 : ℝ) ^ 2 ≤ ((72 / 100 : ℝ) * (100 * Real.sqrt 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  have hlo : 101 / (100 * Real.sqrt 2) ≤ fullGapX := by dsimp [fullGapX]; linarith
  have hhi : fullGapX ≤ 101 / (100 * Real.sqrt 2) + 1 / 1000 := by dsimp [fullGapX]; linarith
  have hgap : 1 < fullGapX * Real.sqrt 2 := by
    have h1 : 101 / (100 * Real.sqrt 2) * Real.sqrt 2 = 101 / 100 := by
      field_simp [hsq2_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_right hlo hsq2_pos.le]
  exact ⟨hlo, hhi, by linarith [show (0 : ℝ) ≤ 101 / (100 * Real.sqrt 2) by positivity],
    by linarith, hgap⟩

private lemma fullGap_row_sums (m : ℕ) (hm : 1 ≤ m) :
    (∑' k : ℕ, (bFull (k + 1) m : ℝ) / ‖αFull (k + 1) m‖) ≤ fullGapX ∧
      (m = 1 → (∑' k : ℕ, (bFull (k + 1) m : ℝ) / ‖αFull (k + 1) m‖) = fullGapX) := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨ht_sum, _, ht_le⟩ := tail_geom_2_24 (fun j ↦ (rowTailSeq_bounds j).1)
    (fun j ↦ (rowTailSeq_bounds j).2)
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have htail_eq : ∀ j : ℕ, (bFull (j + 4 + 1) 1 : ℝ) / ‖αFull (j + 4 + 1) 1‖ = rowTailSeq j := by
      intro j
      have h5 : 5 ≤ j + 4 + 1 := by omega
      rw [bFull_col1_ge5 h5, αFull_col1_norm h5, show j + 4 + 1 - 5 = j by omega]
      rfl
    have hfull : Summable (fun k : ℕ ↦ (bFull (k + 1) 1 : ℝ) / ‖αFull (k + 1) 1‖) := by
      rw [← summable_nat_add_iff 4]
      exact ht_sum.congr fun j ↦ (htail_eq j).symm
    have hsum_eq : (∑' k : ℕ, (bFull (k + 1) 1 : ℝ) / ‖αFull (k + 1) 1‖) = fullGapX := by
      rw [← hfull.sum_add_tsum_nat_add 4, tsum_congr htail_eq]
      have hfin4 : (∑ k ∈ Finset.range 4, (bFull (k + 1) 1 : ℝ) / ‖αFull (k + 1) 1‖) =
          101 / (100 * Real.sqrt 2) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        have hn123 : ∀ k ≤ 3, (bFull k 1 : ℝ) = 1 ∧ ‖αFull k 1‖ = 3 * Real.sqrt 2 := fun k hk ↦ by
          rw [bFull_col1_le3 hk, αFull_col1_le3 hk, norm_neg, norm_mul,
            show ‖(3 : ℂ)‖ = 3 by norm_num, norm_one_add_I_eq_sqrt_two_full]
          simp
        have hn4 : (bFull 4 1 : ℝ) = 1 ∧ ‖αFull 4 1‖ = 100 * Real.sqrt 2 := by
          rw [bFull_col1_4, αFull_col1_4, norm_neg, norm_mul,
            show ‖(100 : ℂ)‖ = 100 by norm_num, norm_one_add_I_eq_sqrt_two_full]
          simp
        rw [(hn123 1 (by decide)).1, (hn123 1 (by decide)).2,
          (hn123 2 (by decide)).1, (hn123 2 (by decide)).2,
          (hn123 3 (by decide)).1, (hn123 3 (by decide)).2, hn4.1, hn4.2]
        field_simp [hsq2_pos.ne']; ring
      rw [hfin4]; rfl
    exact ⟨hsum_eq.le, fun _ ↦ hsum_eq⟩
  · refine ⟨?_, fun h ↦ absurd h (by omega)⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm2) with rfl | hm3
    · have htail_eq : ∀ j : ℕ,
          (bFull (j + 3 + 1) 2 : ℝ) / ‖αFull (j + 3 + 1) 2‖ = rowTailSeq j := by
        intro j
        have h4 : 4 ≤ j + 3 + 1 := by omega
        rw [bFull_col2_ge4 h4, αFull_col2_norm h4, show j + 3 + 1 - 4 = j by omega]
        rfl
      have hfull : Summable (fun k : ℕ ↦ (bFull (k + 1) 2 : ℝ) / ‖αFull (k + 1) 2‖) := by
        rw [← summable_nat_add_iff 3]
        exact ht_sum.congr fun j ↦ (htail_eq j).symm
      rw [← hfull.sum_add_tsum_nat_add 3, tsum_congr htail_eq]
      have hfin3 : (∑ k ∈ Finset.range 3, (bFull (k + 1) 2 : ℝ) / ‖αFull (k + 1) 2‖) =
          101 / (100 * Real.sqrt 2) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        have hn12 : ∀ k ≤ 2, (bFull k 2 : ℝ) = 1 ∧ ‖αFull k 2‖ = 3 * Real.sqrt 2 := fun k hk ↦ by
          rw [bFull_col2_le2 hk, αFull_col2_le2 hk, norm_neg, norm_mul,
            show ‖(3 : ℂ)‖ = 3 by norm_num, norm_one_sub_I_eq_sqrt_two_full]
          simp
        have hn3 : (bFull 3 2 : ℝ) = 103 ∧ ‖αFull 3 2‖ = 300 * Real.sqrt 2 := by
          rw [bFull_col2_3, αFull_col2_3, norm_neg, norm_mul,
            show ‖(300 : ℂ)‖ = 300 by norm_num, norm_one_sub_I_eq_sqrt_two_full]
          simp
        rw [(hn12 1 (by decide)).1, (hn12 1 (by decide)).2,
          (hn12 2 (by decide)).1, (hn12 2 (by decide)).2, hn3.1, hn3.2]
        field_simp [hsq2_pos.ne']; ring
      rw [hfin3]; rfl
    · have htail_mid : ∀ k : ℕ, 1 ≤ k → 5 ≤ k + m →
          (bFull (k + 1) m : ℝ) / ‖αFull (k + 1) m‖ ≤
            ((1 / 2 : ℝ) ^ 24) * (1 / 2 : ℝ) ^ (k + m - 5) := by
        intro k hk1 hkm
        set l : ℕ := k + m - 5
        have hk2 : 2 ≤ k + 1 := by omega
        have hsum5 : 5 ≤ (k + 1) + m - 1 := by omega
        rw [bFull_mid hk2 hm3 hsum5, αFull_mid hk2 hm3 hsum5, norm_neg, Complex.norm_natCast,
          show k + 1 + m - 6 = l by omega]
        have hfac := (stepState l).hfac m hm3 (by omega)
        have hnum_le_den :
            ((stepState l).factors m).num.natAbs ≤ ((stepState l).factors m).den := by
          have hpos : 0 < (stepState l).factors m := by
            have : (0 : ℚ) ≤ (1 / 10 : ℚ) * (1 / 2 : ℚ) ^ l := by positivity
            linarith [hfac.1]
          have hrat_lt :
              (((stepState l).factors m).num : ℚ) / (((stepState l).factors m).den : ℚ) < 1 := by
            rw [Rat.num_div_den]; exact hfac.2
          have hden_pos : (0 : ℚ) < ((stepState l).factors m).den := by positivity
          have hle : ((stepState l).factors m).num ≤ ((stepState l).factors m).den := by
            exact_mod_cast ((div_lt_one hden_pos).mp hrat_lt).le
          have hnum_pos : 0 < ((stepState l).factors m).num := Rat.num_pos.mpr hpos
          have hnatZ : (((stepState l).factors m).num.natAbs : ℤ) =
              ((stepState l).factors m).num := Int.natAbs_of_nonneg hnum_pos.le
          omega
        have hT_lb : 2 ^ (l + 24) * 400 ≤ (stepTrans l).T - m + 3 :=
          stepTrans_T_sub_ge l m (by omega)
        have hden0 : ((stepState l).factors m).den ≠ 0 := ((stepState l).factors m).den_nz
        have h1 : (2 : ℝ) ^ (l + 24) ≤ ((2 ^ (l + 24) * 400 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_mul_of_pos_right (2 ^ (l + 24)) (by decide)
        calc (((stepState l).factors m).num.natAbs : ℝ) /
              ((((stepState l).factors m).den * ((stepTrans l).T - m + 3) : ℕ) : ℝ)
            ≤ (((stepState l).factors m).den : ℝ) /
              ((((stepState l).factors m).den * ((stepTrans l).T - m + 3) : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hnum_le_den) (by positivity)
          _ = 1 / (((stepTrans l).T - m + 3 : ℕ) : ℝ) := by
              rw [Nat.cast_mul]; field_simp [Nat.cast_ne_zero.mpr hden0]
          _ ≤ 1 / ((2 ^ (l + 24) * 400 : ℕ) : ℝ) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hT_lb)
          _ ≤ 1 / (2 : ℝ) ^ (l + 24) := one_div_le_one_div_of_le (by positivity) h1
          _ = ((1 / 2 : ℝ) ^ 24) * (1 / 2 : ℝ) ^ l := by
              rw [pow_add, one_div_pow, one_div_pow]; ring
      have h1m_le : (bFull 1 m : ℝ) / ‖αFull 1 m‖ ≤ 1 / 100 := by
        rcases lt_or_ge m 5 with hm5 | hm5
        · have : m = 3 ∨ m = 4 := by omega
          rcases this with rfl | rfl
          · rw [bFull_1_3, αFull_1_3, norm_neg, show ‖(100 : ℂ)‖ = 100 by norm_num]; norm_num
          · rw [bFull_1_4, αFull_1_4, norm_neg, show ‖(100 : ℂ)‖ = 100 by norm_num]; norm_num
        · rw [bFull_row_n1 hm5, αFull_row_n1 hm5, norm_neg, Complex.norm_natCast]
          set l := m - 5
          have hc_gt := stepTrans_c_gt l
          have hT_ge := stepTrans_T_ge l
          have hp_small : 2 ^ (l + 24) * (stepTrans l).c * 400 ≤ (stepTrans l).p := by
            simpa only [← (stepTrans l).hc_def] using (stepTrans l).hp_small
          have hQ1 : 1 ≤ (stepState l).Q := (by decide : 1 ≤ 200).trans (stepState l).hQ_ge
          have hT_lb : (stepTrans l).p ≤ (stepTrans l).T := by
            have huv : 1 ≤ (stepState l).u ^ 2 + (stepState l).v ^ 2 :=
              hQ1.trans (stepState_u_sq_add_v_sq_bounds (stepState l)).1
            calc (stepTrans l).p ≤ (stepTrans l).p * ((stepState l).u ^ 2 + (stepState l).v ^ 2) :=
                  Nat.le_mul_of_pos_right _ huv
              _ ≤ (stepTrans l).T := (stepTrans l).hT_def ▸ Nat.le_add_right _ _
          have hnum_le : (stepTrans l).c - (m - 1) + 2 ≤ (stepTrans l).c := by omega
          have hden_ge : 100 * (stepTrans l).c ≤ (stepTrans l).T - (m - 1) + 2 := by
            have h2p : 1 ≤ 2 ^ (l + 24) := Nat.one_le_pow _ _ zero_lt_two
            have h400c : 400 * (stepTrans l).c ≤ (stepTrans l).p := by
              calc 400 * (stepTrans l).c = 1 * (stepTrans l).c * 400 := by ring
                _ ≤ 2 ^ (l + 24) * (stepTrans l).c * 400 :=
                    Nat.mul_le_mul_right 400 (Nat.mul_le_mul_right _ h2p)
                _ ≤ (stepTrans l).p := hp_small
            omega
          have hc_pos : (0 : ℝ) < ((stepTrans l).c : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ (stepTrans l).c)
          have hden_pos : (0 : ℝ) < (((stepTrans l).T - (m - 1) + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ (stepTrans l).T - (m - 1) + 2)
          rw [div_le_div_iff₀ hden_pos (by norm_num)]
          have hnumR : (((stepTrans l).c - (m - 1) + 2 : ℕ) : ℝ) ≤ ((stepTrans l).c : ℝ) := by
            exact_mod_cast hnum_le
          have hdenR : 100 * ((stepTrans l).c : ℝ) ≤ (((stepTrans l).T - (m - 1) + 2 : ℕ) : ℝ) := by
            exact_mod_cast hden_ge
          nlinarith
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm3) with rfl | hm4
      · obtain ⟨ht2_sum, _, ht2_le⟩ := tail_geom_2_24
          (f := fun j ↦ (bFull (j + 2 + 1) 3 : ℝ) / ‖αFull (j + 2 + 1) 3‖)
          (fun _ ↦ by positivity) (fun j ↦ by
            have h1 := htail_mid (j + 2) (by omega) (by omega)
            rw [show (1 / 2 ^ 24 : ℝ) = (1 / 2 : ℝ) ^ 24 by norm_num]
            rwa [show j + 2 + 3 - 5 = j by omega] at h1)
        have hfull : Summable (fun k : ℕ ↦ (bFull (k + 1) 3 : ℝ) / ‖αFull (k + 1) 3‖) := by
          rw [← summable_nat_add_iff 2]
          exact ht2_sum
        rw [← hfull.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, zero_add]
        have h23 : (bFull 2 3 : ℝ) / ‖αFull 2 3‖ = 1 / 1000 := by
          rw [bFull_2_3, αFull_2_3, norm_neg, show ‖(1000 : ℂ)‖ = 1000 by norm_num]; norm_num
        rw [h23]
        linarith [fullGapX_bounds.1,
          show (1 / 100 : ℝ) + 1 / 1000 + 1 / 1000 ≤ 101 / (100 * Real.sqrt 2) by
          have hsq2_le2 : Real.sqrt 2 ≤ 2 := by
            rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
          have h1 : 101 / (100 * (2 : ℝ)) ≤ 101 / (100 * Real.sqrt 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
          linarith]
      · obtain ⟨ht1_sum, _, ht1_le⟩ := tail_geom_2_24
          (f := fun j ↦ (bFull (j + 1 + 1) m : ℝ) / ‖αFull (j + 1 + 1) m‖)
          (fun _ ↦ by positivity) (fun j ↦ by
            have h1 := htail_mid (j + 1) (by omega) (by omega)
            rw [show (1 / 2 ^ 24 : ℝ) = (1 / 2 : ℝ) ^ 24 by norm_num]
            have hj_le : j ≤ j + 1 + m - 5 := by omega
            refine h1.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj_le) (by positivity)))
        have hfull : Summable (fun k : ℕ ↦ (bFull (k + 1) m : ℝ) / ‖αFull (k + 1) m‖) := by
          rw [← summable_nat_add_iff 1]
          exact ht1_sum
        rw [← hfull.sum_add_tsum_nat_add 1, Finset.sum_range_one, zero_add]
        linarith [fullGapX_bounds.1, show (1 / 100 : ℝ) + 1 / 1000 ≤ 101 / (100 * Real.sqrt 2) by
          have hsq2_le2 : Real.sqrt 2 ≤ 2 := by
            rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
          have h1 : 101 / (100 * (2 : ℝ)) ≤ 101 / (100 * Real.sqrt 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
          linarith]

private lemma αFull_IV_angle (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (αFull n m / (bFull n m : ℂ)).re ≤ -(1 : ℝ) / (2 * (1 - fullGapX * 1)) ∧
      (αFull n m).re ≤ 0 ∧ |(αFull n m).im| ≤ 1 * |(αFull n m).re| := by
  have hX_le : fullGapX ≤ 721 / 1000 := by
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hfin_lt : 101 / (100 * Real.sqrt 2) ≤ 72 / 100 := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : (101 : ℝ) ^ 2 ≤ ((72 / 100 : ℝ) * (100 * Real.sqrt 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    linarith [fullGapX_bounds.2.1]
  have hbound : (-2 : ℝ) ≤ -(1 : ℝ) / (2 * (1 - fullGapX * 1)) := by
    have h1X : (1 / 4 : ℝ) ≤ 1 - fullGapX * 1 := by linarith
    have h1 : 1 / (2 * (1 - fullGapX * 1)) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [neg_div]; linarith
  have hpell_angle : ∀ k : ℕ,
      let tr := stepTrans k
      let st := stepState k
      let z := ((st.Q : ℂ) * (-(((tr.r ^ 2 - tr.s ^ 2 : ℕ) : ℂ)) -
        ((2 * tr.r * tr.s : ℕ) : ℂ) * Complex.I))
      let z' := ((st.Q : ℂ) * (-(((tr.r ^ 2 - tr.s ^ 2 : ℕ) : ℂ)) +
        ((2 * tr.r * tr.s : ℕ) : ℂ) * Complex.I))
      (z / (tr.c : ℂ)).re ≤ -2 ∧ z.re ≤ 0 ∧ |z.im| ≤ |z.re| ∧
      (z' / (tr.c : ℂ)).re ≤ -2 ∧ z'.re ≤ 0 ∧ |z'.im| ≤ |z'.re| := by
    intro k
    dsimp only
    have hQ200 : 200 ≤ (stepState k).Q := (stepState k).hQ_ge
    have hc_gt : k + 4 < (stepTrans k).c := stepTrans_c_gt k
    have hsr : (stepTrans k).s < (stepTrans k).r := (stepTrans k).hsr
    have hs2 : (stepTrans k).s ^ 2 ≤ (stepTrans k).r ^ 2 := Nat.pow_le_pow_left hsr.le 2
    have h2s2 : 2 * (stepTrans k).s ^ 2 ≤ 2 * (stepTrans k).r * (stepTrans k).s := by
      have h1 : (stepTrans k).s ^ 2 ≤ (stepTrans k).r * (stepTrans k).s := by
        rw [sq]; exact Nat.mul_le_mul_right _ hsr.le
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 h1
    have hp_lt : (stepTrans k).p < 2 * ((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2) := by
      have h2rs := (stepTrans k).h2rs
      have hp_eq := (stepTrans k).hp_eq
      have hsub : (stepTrans k).r ^ 2 - (stepTrans k).s ^ 2 + (stepTrans k).s ^ 2 =
          (stepTrans k).r ^ 2 := Nat.sub_add_cancel hs2
      omega
    have hp_small : 2 ^ (k + 24) * (stepTrans k).c * 400 ≤ (stepTrans k).p := by
      simpa only [← (stepTrans k).hc_def] using (stepTrans k).hp_small
    have h4c_le_p : 4 * (stepTrans k).c ≤ (stepTrans k).p := by
      have h2p : 1 ≤ 2 ^ (k + 24) := Nat.one_le_pow _ _ zero_lt_two
      calc 4 * (stepTrans k).c ≤ 1 * (stepTrans k).c * 400 := by omega
        _ ≤ 2 ^ (k + 24) * (stepTrans k).c * 400 :=
            Nat.mul_le_mul_right 400 (Nat.mul_le_mul_right _ h2p)
        _ ≤ (stepTrans k).p := hp_small
    have hQrs : 2 * (stepTrans k).c ≤
        (stepState k).Q * ((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2) := by
      calc 2 * (stepTrans k).c ≤ 400 * (stepTrans k).c := by omega
        _ = 100 * (4 * (stepTrans k).c) := by ring
        _ ≤ 100 * (stepTrans k).p := Nat.mul_le_mul_left 100 h4c_le_p
        _ ≤ 100 * (2 * ((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2)) :=
            Nat.mul_le_mul_left 100 hp_lt.le
        _ = 200 * ((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2) := by ring
        _ ≤ (stepState k).Q * ((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2) :=
            Nat.mul_le_mul_right _ hQ200
    have hQrsR : 2 * ((stepTrans k).c : ℝ) ≤
        ((stepState k).Q : ℝ) * (((((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2 : ℕ) : ℝ))) := by
      exact_mod_cast hQrs
    have h2rsR : ((2 * (stepTrans k).r * (stepTrans k).s : ℕ) : ℝ) ≤
        (((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast (stepTrans k).h2rs.le
    have hc_pos : (0 : ℝ) < (stepTrans k).c := by exact_mod_cast (by omega : 1 ≤ (stepTrans k).c)
    have hre1 : (((stepState k).Q : ℂ) * (-((((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2 : ℕ) : ℂ)) -
        ((2 * (stepTrans k).r * (stepTrans k).s : ℕ) : ℂ) * Complex.I)).re =
        -((stepState k).Q : ℝ) * (((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2 : ℕ) : ℝ) := by simp
    have him1 : (((stepState k).Q : ℂ) * (-((((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2 : ℕ) : ℂ)) -
        ((2 * (stepTrans k).r * (stepTrans k).s : ℕ) : ℂ) * Complex.I)).im =
        -((stepState k).Q : ℝ) * ((2 * (stepTrans k).r * (stepTrans k).s : ℕ) : ℝ) := by simp
    have hre2 : (((stepState k).Q : ℂ) * (-((((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2 : ℕ) : ℂ)) +
        ((2 * (stepTrans k).r * (stepTrans k).s : ℕ) : ℂ) * Complex.I)).re =
        -((stepState k).Q : ℝ) * (((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2 : ℕ) : ℝ) := by simp
    have him2 : (((stepState k).Q : ℂ) * (-((((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2 : ℕ) : ℂ)) +
        ((2 * (stepTrans k).r * (stepTrans k).s : ℕ) : ℂ) * Complex.I)).im =
        ((stepState k).Q : ℝ) * ((2 * (stepTrans k).r * (stepTrans k).s : ℕ) : ℝ) := by simp
    have hdiv1 : ((((stepState k).Q : ℂ) *
        (-((((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2 : ℕ) : ℂ)) -
        ((2 * (stepTrans k).r * (stepTrans k).s : ℕ) : ℂ) * Complex.I)) /
        ((stepTrans k).c : ℂ)).re ≤ -2 := by
      rw [Complex.div_natCast_re, hre1, div_le_iff₀ hc_pos]; linarith
    have hdiv2 : ((((stepState k).Q : ℂ) *
        (-((((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2 : ℕ) : ℂ)) +
        ((2 * (stepTrans k).r * (stepTrans k).s : ℕ) : ℂ) * Complex.I)) /
        ((stepTrans k).c : ℂ)).re ≤ -2 := by
      rw [Complex.div_natCast_re, hre2, div_le_iff₀ hc_pos]; linarith
    have hre_nonpos :
        -((stepState k).Q : ℝ) * (((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2 : ℕ) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have habs_le : |((stepState k).Q : ℝ) * ((2 * (stepTrans k).r * (stepTrans k).s : ℕ) : ℝ)| ≤
        |-((stepState k).Q : ℝ) * (((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2 : ℕ) : ℝ)| := by
      rw [neg_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left h2rsR (by positivity)
    refine ⟨hdiv1, ?_, ?_, hdiv2, ?_, ?_⟩
    · rw [hre1]; exact hre_nonpos
    · rw [hre1, him1, neg_mul, abs_neg]; exact habs_le
    · rw [hre2]; exact hre_nonpos
    · rw [hre2, him2]; exact habs_le
  have hmain : (αFull n m / (bFull n m : ℂ)).re ≤ -2 ∧
      (αFull n m).re ≤ 0 ∧ |(αFull n m).im| ≤ |(αFull n m).re| := by
    by_cases hm1 : m = 1
    · subst hm1
      rcases lt_or_ge n 4 with hn3 | hn4
      · rw [bFull_col1_le3 (by omega), αFull_col1_le3 (by omega), Nat.cast_one, div_one]
        simp [abs_neg]; norm_num
      · rcases eq_or_lt_of_le hn4 with rfl | hn5
        · rw [bFull_col1_4, αFull_col1_4, Nat.cast_one, div_one]
          simp [abs_neg]; norm_num
        · rw [bFull_col1_ge5 hn5, αFull_col1_ge5 hn5]
          have hpa := hpell_angle (n - 5)
          exact ⟨hpa.1, hpa.2.1, hpa.2.2.1⟩
    · by_cases hm2 : m = 2
      · subst hm2
        rcases lt_or_ge n 3 with hn2 | hn3
        · rw [bFull_col2_le2 (by omega), αFull_col2_le2 (by omega), Nat.cast_one, div_one]
          simp [abs_neg]; norm_num
        · rcases eq_or_lt_of_le hn3 with rfl | hn4
          · rw [bFull_col2_3, αFull_col2_3, Complex.div_natCast_re]
            simp [abs_neg]; norm_num
          · rw [bFull_col2_ge4 hn4, αFull_col2_ge4 hn4]
            have hpa := hpell_angle (n - 4)
            exact ⟨hpa.2.2.2.1, hpa.2.2.2.2.1, hpa.2.2.2.2.2⟩
      · have hm3 : 3 ≤ m := by omega
        by_cases hdiag : n + m - 1 ≤ 4
        · have : (n = 1 ∧ m = 3) ∨ (n = 2 ∧ m = 3) ∨ (n = 1 ∧ m = 4) := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [bFull_1_3, αFull_1_3]; norm_num
          · rw [bFull_2_3, αFull_2_3]; norm_num
          · rw [bFull_1_4, αFull_1_4]; norm_num
        · by_cases hn1 : n = 1
          · subst hn1
            have hm5 : 5 ≤ m := by omega
            rw [bFull_row_n1 hm5, αFull_row_n1 hm5, Complex.div_natCast_re]
            set l := m - 5
            have hc_gt := stepTrans_c_gt l
            have hT_ge := stepTrans_T_ge l
            have hp_small : 2 ^ (l + 24) * (stepTrans l).c * 400 ≤ (stepTrans l).p := by
              simpa only [← (stepTrans l).hc_def] using (stepTrans l).hp_small
            have hQ1 : 1 ≤ (stepState l).Q := (by decide : 1 ≤ 200).trans (stepState l).hQ_ge
            have hT_lb : (stepTrans l).p ≤ (stepTrans l).T := by
              have huv : 1 ≤ (stepState l).u ^ 2 + (stepState l).v ^ 2 :=
                hQ1.trans (stepState_u_sq_add_v_sq_bounds (stepState l)).1
              calc (stepTrans l).p ≤
                    (stepTrans l).p * ((stepState l).u ^ 2 + (stepState l).v ^ 2) :=
                    Nat.le_mul_of_pos_right _ huv
                _ ≤ (stepTrans l).T := (stepTrans l).hT_def ▸ Nat.le_add_right _ _
            have h2c_le : 2 * ((stepTrans l).c - (m - 1) + 2) ≤ (stepTrans l).T - (m - 1) + 2 := by
              have h2p : 1 ≤ 2 ^ (l + 24) := Nat.one_le_pow _ _ zero_lt_two
              have h400c : 400 * (stepTrans l).c ≤ (stepTrans l).p := by
                calc 400 * (stepTrans l).c = 1 * (stepTrans l).c * 400 := by ring
                  _ ≤ 2 ^ (l + 24) * (stepTrans l).c * 400 :=
                      Nat.mul_le_mul_right 400 (Nat.mul_le_mul_right _ h2p)
                  _ ≤ (stepTrans l).p := hp_small
              omega
            have hb_pos : (0 : ℝ) < (((stepTrans l).c - (m - 1) + 2 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ (stepTrans l).c - (m - 1) + 2)
            have h2cR : 2 * (((stepTrans l).c - (m - 1) + 2 : ℕ) : ℝ) ≤
                (((stepTrans l).T - (m - 1) + 2 : ℕ) : ℝ) := by exact_mod_cast h2c_le
            simp only [Complex.neg_re, Complex.natCast_re, Complex.neg_im, Complex.natCast_im,
              neg_zero, abs_zero, abs_nonneg, and_true]
            refine ⟨?_, neg_nonpos.mpr (Nat.cast_nonneg _)⟩
            rw [div_le_iff₀ hb_pos]; linarith
          · have hn2 : 2 ≤ n := by omega
            have h5 : 5 ≤ n + m - 1 := by omega
            rw [bFull_mid hn2 hm3 h5, αFull_mid hn2 hm3 h5, Complex.div_natCast_re]
            set l := n + m - 6
            have hfac := (stepState l).hfac m hm3 (by omega)
            have hpos : 0 < (stepState l).factors m := by
              have : (0 : ℚ) ≤ (1 / 10 : ℚ) * (1 / 2 : ℚ) ^ l := by positivity
              linarith [hfac.1]
            have hnum_le_den : ((stepState l).factors m).num.natAbs ≤
                ((stepState l).factors m).den := by
              have hrat_lt : (((stepState l).factors m).num : ℚ) /
                  (((stepState l).factors m).den : ℚ) < 1 := by
                rw [Rat.num_div_den]; exact hfac.2
              have hden_pos : (0 : ℚ) < ((stepState l).factors m).den := by positivity
              have hle : ((stepState l).factors m).num ≤ ((stepState l).factors m).den := by
                exact_mod_cast ((div_lt_one hden_pos).mp hrat_lt).le
              have hnum_pos : 0 < ((stepState l).factors m).num := Rat.num_pos.mpr hpos
              have hnatZ : (((stepState l).factors m).num.natAbs : ℤ) =
                  ((stepState l).factors m).num := Int.natAbs_of_nonneg hnum_pos.le
              omega
            have hT_lb : 2 ≤ (stepTrans l).T - m + 3 :=
              ((by decide : 2 ≤ 400).trans
                (Nat.le_mul_of_pos_left 400 (Nat.one_le_pow _ _ zero_lt_two))).trans
                (stepTrans_T_sub_ge l m (by omega))
            have hT_le_1 : 2 * ((stepState l).factors m).num.natAbs ≤
                ((stepState l).factors m).den * ((stepTrans l).T - m + 3) := by
              calc 2 * ((stepState l).factors m).num.natAbs
                  ≤ 2 * ((stepState l).factors m).den := Nat.mul_le_mul_left 2 hnum_le_den
                _ ≤ ((stepTrans l).T - m + 3) * ((stepState l).factors m).den :=
                    Nat.mul_le_mul_right _ hT_lb
                _ = ((stepState l).factors m).den * ((stepTrans l).T - m + 3) := mul_comm _ _
            have hb_pos : (0 : ℝ) < (((stepState l).factors m).num.natAbs : ℝ) := by
              exact_mod_cast Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hpos.ne')
            have h2R : 2 * (((stepState l).factors m).num.natAbs : ℝ) ≤
                ((((stepState l).factors m).den * ((stepTrans l).T - m + 3) : ℕ) : ℝ) := by
              exact_mod_cast hT_le_1
            simp only [Complex.neg_re, Complex.natCast_re, Complex.neg_im, Complex.natCast_im,
              neg_zero, abs_zero, abs_nonneg, and_true]
            refine ⟨?_, neg_nonpos.mpr (Nat.cast_nonneg _)⟩
            rw [div_le_iff₀ hb_pos]; linarith
  exact ⟨hmain.1.trans hbound, hmain.2.1, by simpa only [one_mul] using hmain.2.2⟩

/-! ### 3. Partial-sum invariants, telescoping product, and rationality of `doubleProd` -/

private lemma pell_step_complex_div (c p r s : ℕ) (_hc : (c : ℂ) ≠ 0) (hp : (p : ℂ) ≠ 0)
    (hp_eq : p = r ^ 2 + s ^ 2) (hsr : s < r) (Q : ℕ) (hQ : (Q : ℂ) ≠ 0) :
    (c : ℂ) / ((Q : ℂ) * (-(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) - ((2 * r * s : ℕ) : ℂ) * Complex.I)) =
      (-(c : ℂ) * (((r ^ 2 - s ^ 2 : ℕ) : ℂ)) + (2 * (c : ℂ) * (r : ℂ) * (s : ℂ)) * Complex.I) /
        ((Q : ℂ) * (p : ℂ) ^ 2) ∧
    (c : ℂ) / ((Q : ℂ) * (-(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) + ((2 * r * s : ℕ) : ℂ) * Complex.I)) =
      (-(c : ℂ) * (((r ^ 2 - s ^ 2 : ℕ) : ℂ)) - (2 * (c : ℂ) * (r : ℂ) * (s : ℂ)) * Complex.I) /
        ((Q : ℂ) * (p : ℂ) ^ 2) := by
  have hs2 : s ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hsr.le 2
  have hsubC : ((r ^ 2 - s ^ 2 : ℕ) : ℂ) = (r : ℂ) ^ 2 - (s : ℂ) ^ 2 := by
    rw [Nat.cast_sub hs2, Nat.cast_pow, Nat.cast_pow]
  have hpC : (p : ℂ) = (r : ℂ) ^ 2 + (s : ℂ) ^ 2 := by exact_mod_cast hp_eq
  have hsq : (-(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) - ((2 * r * s : ℕ) : ℂ) * Complex.I) *
      (-(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) + ((2 * r * s : ℕ) : ℂ) * Complex.I) = (p : ℂ) ^ 2 := by
    rw [hsubC, hpC]; push_cast
    calc (-((r : ℂ) ^ 2 - (s : ℂ) ^ 2) - 2 * (r : ℂ) * (s : ℂ) * Complex.I) *
          (-((r : ℂ) ^ 2 - (s : ℂ) ^ 2) + 2 * (r : ℂ) * (s : ℂ) * Complex.I)
        = ((r : ℂ) ^ 2 - (s : ℂ) ^ 2) ^ 2 - (2 * (r : ℂ) * (s : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
      _ = ((r : ℂ) ^ 2 + (s : ℂ) ^ 2) ^ 2 := by rw [Complex.I_sq]; ring
  have hden1 : -(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) - ((2 * r * s : ℕ) : ℂ) * Complex.I ≠ 0 := by
    intro h0; exact pow_ne_zero 2 hp (by rw [← hsq, h0, zero_mul])
  have hden2 : -(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) + ((2 * r * s : ℕ) : ℂ) * Complex.I ≠ 0 := by
    intro h0; exact pow_ne_zero 2 hp (by rw [← hsq, h0, mul_zero])
  constructor
  · rw [div_eq_div_iff (mul_ne_zero hQ hden1) (mul_ne_zero hQ (pow_ne_zero 2 hp))]
    calc (c : ℂ) * ((Q : ℂ) * (p : ℂ) ^ 2)
        = (c : ℂ) * (Q : ℂ) *
            ((-(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) - ((2 * r * s : ℕ) : ℂ) * Complex.I) *
             (-(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) + ((2 * r * s : ℕ) : ℂ) * Complex.I)) := by
            rw [hsq]; ring
      _ = (-(c : ℂ) * ((r ^ 2 - s ^ 2 : ℕ) : ℂ) +
            2 * (c : ℂ) * (r : ℂ) * (s : ℂ) * Complex.I) *
          ((Q : ℂ) * (-(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) - ((2 * r * s : ℕ) : ℂ) * Complex.I)) := by
          push_cast; ring
  · rw [div_eq_div_iff (mul_ne_zero hQ hden2) (mul_ne_zero hQ (pow_ne_zero 2 hp))]
    calc (c : ℂ) * ((Q : ℂ) * (p : ℂ) ^ 2)
        = (c : ℂ) * (Q : ℂ) *
            ((-(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) - ((2 * r * s : ℕ) : ℂ) * Complex.I) *
             (-(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) + ((2 * r * s : ℕ) : ℂ) * Complex.I)) := by
            rw [hsq]; ring
      _ = (-(c : ℂ) * ((r ^ 2 - s ^ 2 : ℕ) : ℂ) -
            2 * (c : ℂ) * (r : ℂ) * (s : ℂ) * Complex.I) *
          ((Q : ℂ) * (-(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) + ((2 * r * s : ℕ) : ℂ) * Complex.I)) := by
          push_cast; ring

private lemma row1_partial_eq (k : ℕ) :
    1 + rowPartialSum αFull bFull 1 (k + 4) =
      (((stepState k).u : ℂ) + ((stepState k).v : ℂ) * Complex.I) / ((stepState k).Q : ℂ) := by
  induction k with
  | zero =>
    have hIcc4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [zero_add, rowPartialSum_def, hIcc4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, not_false_eq_true, or_self, show (2 : ℕ) ≠ 3 by decide,
      show (2 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 4 by decide]
    rw [bFull_col1_le3 (by decide), bFull_col1_le3 (by decide), bFull_col1_le3 (by decide),
      bFull_col1_4, αFull_col1_le3 (by decide), αFull_col1_le3 (by decide),
      αFull_col1_le3 (by decide), αFull_col1_4, stepState_0_Q, stepState_0_u, stepState_0_v]
    have hinv3 : (1 : ℂ) / -((3 : ℂ) * (1 + Complex.I)) = (-1 + Complex.I) / 6 := by
      rw [div_eq_div_iff (by intro h0; have := congrArg Complex.re h0; simp at this) (by norm_num)]
      apply Complex.ext <;> simp; norm_num
    have hinv100 : (1 : ℂ) / -((100 : ℂ) * (1 + Complex.I)) = (-1 + Complex.I) / 200 := by
      rw [div_eq_div_iff (by intro h0; have := congrArg Complex.re h0; simp at this) (by norm_num)]
      apply Complex.ext <;> simp; norm_num
    push_cast; rw [hinv3, hinv100]
    apply Complex.ext <;> simp <;> norm_num
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, rowPartialSum_def,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ (k + 4) + 1), ← rowPartialSum_def, ← add_assoc, ih]
    have h5 : 5 ≤ (k + 4) + 1 := by omega
    rw [bFull_col1_ge5 h5, αFull_col1_ge5 h5, show (k + 4) + 1 - 5 = k by omega]
    have hQ0 : ((stepState k).Q : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := (stepState k).hQ_ge; omega)
    have hc0 : ((stepTrans k).c : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := stepTrans_c_gt k; omega)
    have hp0 : ((stepTrans k).p : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := stepTrans_p_pos k; omega)
    have hdiv := (pell_step_complex_div (stepTrans k).c (stepTrans k).p (stepTrans k).r
      (stepTrans k).s hc0 hp0 (stepTrans k).hp_eq (stepTrans k).hsr (stepState k).Q hQ0).1
    rw [hdiv, stepState_succ_Q, stepState_succ_u, stepState_succ_v]
    have hsubC : (((stepTrans k).p ^ 2 * (stepState k).u -
        (stepTrans k).c * ((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2) : ℕ) : ℂ) =
        ((stepTrans k).p : ℂ) ^ 2 * ((stepState k).u : ℂ) -
          ((stepTrans k).c : ℂ) * (((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (stepState_succ_u_sub k).le, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul]
    rw [hsubC]
    push_cast
    field_simp [hQ0, hp0]
    ring

private lemma row2_partial_eq (k : ℕ) :
    1 + rowPartialSum αFull bFull 2 (k + 3) =
      (((stepState k).u : ℂ) - ((stepState k).v : ℂ) * Complex.I) / ((stepState k).Q : ℂ) := by
  induction k with
  | zero =>
    have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [zero_add, rowPartialSum_def, hIcc3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, not_false_eq_true, or_self, show (2 : ℕ) ≠ 3 by decide]
    rw [bFull_col2_le2 (by decide), bFull_col2_le2 (by decide), bFull_col2_3,
      αFull_col2_le2 (by decide), αFull_col2_le2 (by decide), αFull_col2_3,
      stepState_0_Q, stepState_0_u, stepState_0_v]
    have hinv3 : (1 : ℂ) / -((3 : ℂ) * (1 - Complex.I)) = (-1 - Complex.I) / 6 := by
      rw [div_eq_div_iff (by intro h0; have := congrArg Complex.re h0; simp at this) (by norm_num)]
      apply Complex.ext <;> simp; norm_num
    have hinv300 : (103 : ℂ) / -((300 : ℂ) * (1 - Complex.I)) = 103 * (-1 - Complex.I) / 600 := by
      rw [div_eq_div_iff (by intro h0; have := congrArg Complex.re h0; simp at this) (by norm_num)]
      apply Complex.ext <;> simp; norm_num
    push_cast; rw [hinv3, hinv300]
    apply Complex.ext <;> simp <;> norm_num
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, rowPartialSum_def,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ (k + 3) + 1), ← rowPartialSum_def, ← add_assoc, ih]
    have h4 : 4 ≤ (k + 3) + 1 := by omega
    rw [bFull_col2_ge4 h4, αFull_col2_ge4 h4, show (k + 3) + 1 - 4 = k by omega]
    have hQ0 : ((stepState k).Q : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := (stepState k).hQ_ge; omega)
    have hc0 : ((stepTrans k).c : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := stepTrans_c_gt k; omega)
    have hp0 : ((stepTrans k).p : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := stepTrans_p_pos k; omega)
    have hdiv := (pell_step_complex_div (stepTrans k).c (stepTrans k).p (stepTrans k).r
      (stepTrans k).s hc0 hp0 (stepTrans k).hp_eq (stepTrans k).hsr (stepState k).Q hQ0).2
    rw [hdiv, stepState_succ_Q, stepState_succ_u, stepState_succ_v]
    have hsubC : (((stepTrans k).p ^ 2 * (stepState k).u -
        (stepTrans k).c * ((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2) : ℕ) : ℂ) =
        ((stepTrans k).p : ℂ) ^ 2 * ((stepState k).u : ℂ) -
          ((stepTrans k).c : ℂ) * (((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (stepState_succ_u_sub k).le, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul]
    rw [hsubC]
    push_cast
    field_simp [hQ0, hp0]
    ring

private lemma row_mid_partial_eq (N : ℕ) (hN : 4 ≤ N) :
    ∀ m : ℕ, 3 ≤ m → m ≤ N →
      1 + rowPartialSum αFull bFull m (N - m + 1) =
        (((stepState (N - 4)).factors m : ℚ) : ℂ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    intro m hm3 hm4
    have : m = 3 ∨ m = 4 := by omega
    rcases this with rfl | rfl
    · have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
      rw [show 4 - 3 + 1 = 2 by decide, rowPartialSum_def, hIcc2,
        Finset.sum_insert (by simp), Finset.sum_singleton,
        bFull_1_3, αFull_1_3, bFull_2_3, αFull_2_3, show 4 - 4 = 0 by decide, stepState_0_factors_3]
      push_cast; norm_num
    · have hIcc1 : Finset.Icc 1 1 = {1} := by decide
      rw [show 4 - 4 + 1 = 1 by decide, rowPartialSum_def, hIcc1, Finset.sum_singleton,
        bFull_1_4, αFull_1_4, show 4 - 4 = 0 by decide, stepState_0_factors_4]
      push_cast; norm_num
  | succ N hN4 ih =>
    intro m hm3 hmN1
    set k : ℕ := N - 4
    have hNk : N = k + 4 := by omega
    rw [show N + 1 - 4 = k + 1 by omega]
    rcases eq_or_lt_of_le hmN1 with rfl | hm_leN
    · have hIcc1 : Finset.Icc 1 1 = {1} := by decide
      have hm5 : 5 ≤ N + 1 := by omega
      rw [Nat.sub_self, zero_add, rowPartialSum_def, hIcc1, Finset.sum_singleton,
        bFull_row_n1 hm5, αFull_row_n1 hm5, show N + 1 - 5 = k by omega,
        stepState_succ_factors, hNk, nextFactors_succ, nextC_eq_c]
      have hc_gt : k + 4 < (stepTrans k).c := stepTrans_c_gt k
      have hT_ge : k + 5 ≤ (stepTrans k).T := stepTrans_T_ge k
      have hc_sub : (((stepTrans k).c - (k + 4) + 2 : ℕ) : ℂ) =
          ((stepTrans k).c : ℂ) - ((k : ℂ) + 4) + 2 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : k + 4 ≤ (stepTrans k).c)]; push_cast; ring
      have hT_sub : (((stepTrans k).T - (k + 4) + 2 : ℕ) : ℂ) =
          ((stepTrans k).T : ℂ) - ((k : ℂ) + 4) + 2 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : k + 4 ≤ (stepTrans k).T)]; push_cast; ring
      have hc_sub' : (((stepTrans k).c - (k + 4 + 1 - 1) + 2 : ℕ) : ℂ) =
          ((stepTrans k).c : ℂ) - ((k : ℂ) + 4) + 2 := by
        simpa [show k + 4 + 1 - 1 = k + 4 by omega] using hc_sub
      have hT_sub' : (((stepTrans k).T - (k + 4 + 1 - 1) + 2 : ℕ) : ℂ) =
          ((stepTrans k).T : ℂ) - ((k : ℂ) + 4) + 2 := by
        simpa [show k + 4 + 1 - 1 = k + 4 by omega] using hT_sub
      rw [hc_sub', hT_sub']
      have h1 : ((((1 - (((stepTrans k).c : ℚ) - (k + 4) + 2) /
          (((stepTrans k).T : ℚ) - (k + 4) + 2)) : ℚ)) : ℂ) =
          1 - ((((stepTrans k).c : ℂ) - ((k : ℂ) + 4) + 2) /
            (((stepTrans k).T : ℂ) - ((k : ℂ) + 4) + 2)) := by
        push_cast; rfl
      rw [h1, div_neg]
      ring
    · have hmN : m ≤ N := by omega
      rw [show N + 1 - m + 1 = (N - m + 1) + 1 by omega, rowPartialSum_def,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ (N - m + 1) + 1), ← rowPartialSum_def, ← add_assoc,
        ih m hm3 hmN, stepState_succ_factors, nextFactors_le (by omega : m ≤ k + 4)]
      have hn2 : 2 ≤ (N - m + 1) + 1 := by omega
      have h6 : 6 ≤ (N - m + 1) + 1 + m := by omega
      rw [bFull_div_αFull_mid hn2 hm3 h6, show (N - m + 1) + 1 + m - 6 = k by omega]
      set q := (stepState k).factors m
      set T := (stepTrans k).T
      have hT_ge := stepTrans_T_ge k
      have hmT : m ≤ T := (by omega : m ≤ k + 5).trans hT_ge
      have hden0 : (T - m + 3 : ℂ) ≠ 0 := by
        have h1 : 1 ≤ T - m + 3 :=
          ((by decide : 1 ≤ 400).trans (Nat.le_mul_of_pos_left 400
            (Nat.one_le_pow _ _ zero_lt_two))).trans (stepTrans_T_sub_ge k m (by omega))
        have h2 : ((T - m + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rwa [Nat.cast_add, Nat.cast_sub hmT] at h2
      have hT_cast : ((T - m + 3 : ℕ) : ℂ) = (T : ℂ) - (m : ℂ) + 3 := by
        rw [Nat.cast_add, Nat.cast_sub hmT]; push_cast; ring
      have hT2_cast : ((T - m + 2 : ℕ) : ℂ) = (T : ℂ) - (m : ℂ) + 2 := by
        rw [Nat.cast_add, Nat.cast_sub hmT]; push_cast; ring
      rw [hT_cast]
      push_cast
      field_simp [hden0]
      ring

private lemma stepState_normSq_rel (k : ℕ) :
    (((stepState (k + 1)).u : ℚ) ^ 2 + ((stepState (k + 1)).v : ℚ) ^ 2) /
        ((stepState (k + 1)).Q : ℚ) ^ 2 =
      ((stepTrans k).T : ℚ) / (((stepState k).Q : ℚ) ^ 2 * ((stepTrans k).p : ℚ)) ∧
    (((stepState k).u : ℚ) ^ 2 + ((stepState k).v : ℚ) ^ 2) / ((stepState k).Q : ℚ) ^ 2 =
      (((stepTrans k).T : ℚ) - ((stepTrans k).c : ℚ)) /
        (((stepState k).Q : ℚ) ^ 2 * ((stepTrans k).p : ℚ)) := by
  have hQ0 : ((stepState k).Q : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := (stepState k).hQ_ge; omega)
  have hp0 : ((stepTrans k).p : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := stepTrans_p_pos k; omega)
  have hT_Q : ((stepTrans k).T : ℚ) = ((stepTrans k).p : ℚ) *
      (((stepState k).u : ℚ) ^ 2 + ((stepState k).v : ℚ) ^ 2) + ((stepTrans k).c : ℚ) := by
    exact_mod_cast (stepTrans k).hT_def
  constructor
  · have hu'_Q : ((stepState (k + 1)).u : ℚ) = ((stepTrans k).p : ℚ) ^ 2 * ((stepState k).u : ℚ) -
        ((stepTrans k).c : ℚ) * (((stepTrans k).r : ℚ) ^ 2 - ((stepTrans k).s : ℚ) ^ 2) := by
      have hs2 : (stepTrans k).s ^ 2 ≤ (stepTrans k).r ^ 2 :=
        Nat.pow_le_pow_left (stepTrans k).hsr.le 2
      have hsub := stepState_succ_u_sub k
      rw [stepState_succ_u, Nat.cast_sub hsub.le, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul,
        Nat.cast_sub hs2]
      push_cast; rfl
    have hv'_Q : ((stepState (k + 1)).v : ℚ) = ((stepTrans k).p : ℚ) ^ 2 * ((stepState k).v : ℚ) +
        2 * ((stepTrans k).c : ℚ) * ((stepTrans k).r : ℚ) * ((stepTrans k).s : ℚ) := by
      rw [stepState_succ_v]; push_cast; ring
    have hQ'_Q : ((stepState (k + 1)).Q : ℚ) =
        ((stepState k).Q : ℚ) * ((stepTrans k).p : ℚ) ^ 2 := by
      rw [stepState_succ_Q]; push_cast; rfl
    have hp_Q : ((stepTrans k).p : ℚ) =
        ((stepTrans k).r : ℚ) ^ 2 + ((stepTrans k).s : ℚ) ^ 2 := by
      exact_mod_cast (stepTrans k).hp_eq
    have hpell_Q : 2 * (((stepState k).u : ℚ) * (-(((stepTrans k).c : ℚ) *
        (((stepTrans k).r : ℚ) ^ 2 - ((stepTrans k).s : ℚ) ^ 2))) +
        ((stepState k).v : ℚ) * (2 * ((stepTrans k).c : ℚ) * ((stepTrans k).r : ℚ) *
          ((stepTrans k).s : ℚ))) + ((stepTrans k).c : ℚ) ^ 2 =
        ((stepTrans k).c : ℚ) * ((stepTrans k).p : ℚ) := by
      exact_mod_cast (stepTrans k).hpell
    have hsq_num : ((stepState (k + 1)).u : ℚ) ^ 2 + ((stepState (k + 1)).v : ℚ) ^ 2 =
        ((stepTrans k).p : ℚ) ^ 3 * ((stepTrans k).T : ℚ) := by
      rw [hu'_Q, hv'_Q, hT_Q]
      calc (((stepTrans k).p : ℚ) ^ 2 * ((stepState k).u : ℚ) - ((stepTrans k).c : ℚ) *
              (((stepTrans k).r : ℚ) ^ 2 - ((stepTrans k).s : ℚ) ^ 2)) ^ 2 +
            (((stepTrans k).p : ℚ) ^ 2 * ((stepState k).v : ℚ) +
              2 * ((stepTrans k).c : ℚ) * ((stepTrans k).r : ℚ) * ((stepTrans k).s : ℚ)) ^ 2
          = ((stepTrans k).p : ℚ) ^ 4 *
                (((stepState k).u : ℚ) ^ 2 + ((stepState k).v : ℚ) ^ 2) +
              ((stepTrans k).p : ℚ) ^ 2 * (2 * (((stepState k).u : ℚ) *
                  (-(((stepTrans k).c : ℚ) *
                    (((stepTrans k).r : ℚ) ^ 2 - ((stepTrans k).s : ℚ) ^ 2))) +
                ((stepState k).v : ℚ) * (2 * ((stepTrans k).c : ℚ) * ((stepTrans k).r : ℚ) *
                  ((stepTrans k).s : ℚ)))) +
              ((stepTrans k).c : ℚ) ^ 2 *
                ((((stepTrans k).r : ℚ) ^ 2 - ((stepTrans k).s : ℚ) ^ 2) ^ 2 +
                (2 * ((stepTrans k).r : ℚ) * ((stepTrans k).s : ℚ)) ^ 2) := by ring
        _ = ((stepTrans k).p : ℚ) ^ 4 *
                (((stepState k).u : ℚ) ^ 2 + ((stepState k).v : ℚ) ^ 2) +
              ((stepTrans k).p : ℚ) ^ 2 * (2 * (((stepState k).u : ℚ) *
                  (-(((stepTrans k).c : ℚ) *
                    (((stepTrans k).r : ℚ) ^ 2 - ((stepTrans k).s : ℚ) ^ 2))) +
                ((stepState k).v : ℚ) * (2 * ((stepTrans k).c : ℚ) * ((stepTrans k).r : ℚ) *
                  ((stepTrans k).s : ℚ)))) +
              ((stepTrans k).c : ℚ) ^ 2 * ((stepTrans k).p : ℚ) ^ 2 := by
            rw [show (((stepTrans k).r : ℚ) ^ 2 - ((stepTrans k).s : ℚ) ^ 2) ^ 2 +
              (2 * ((stepTrans k).r : ℚ) * ((stepTrans k).s : ℚ)) ^ 2 =
              (((stepTrans k).r : ℚ) ^ 2 + ((stepTrans k).s : ℚ) ^ 2) ^ 2 by ring, ← hp_Q]
        _ = ((stepTrans k).p : ℚ) ^ 4 *
                (((stepState k).u : ℚ) ^ 2 + ((stepState k).v : ℚ) ^ 2) +
              ((stepTrans k).p : ℚ) ^ 2 * ((2 * (((stepState k).u : ℚ) *
                  (-(((stepTrans k).c : ℚ) *
                    (((stepTrans k).r : ℚ) ^ 2 - ((stepTrans k).s : ℚ) ^ 2))) +
                ((stepState k).v : ℚ) * (2 * ((stepTrans k).c : ℚ) * ((stepTrans k).r : ℚ) *
                  ((stepTrans k).s : ℚ))) + ((stepTrans k).c : ℚ) ^ 2)) := by ring
        _ = ((stepTrans k).p : ℚ) ^ 4 *
                (((stepState k).u : ℚ) ^ 2 + ((stepState k).v : ℚ) ^ 2) +
              ((stepTrans k).p : ℚ) ^ 2 * (((stepTrans k).c : ℚ) * ((stepTrans k).p : ℚ)) := by
            rw [hpell_Q]
        _ = ((stepTrans k).p : ℚ) ^ 3 * (((stepTrans k).p : ℚ) *
              (((stepState k).u : ℚ) ^ 2 + ((stepState k).v : ℚ) ^ 2) +
              ((stepTrans k).c : ℚ)) := by ring
    rw [hsq_num, hQ'_Q]
    field_simp [hQ0, hp0]
  · rw [hT_Q]
    field_simp [hQ0, hp0]
    ring

private lemma telescope_T_ratio (k T : ℕ) (hT : k + 5 ≤ T) :
    (∏ m ∈ Finset.Icc 3 (k + 4), (((T : ℚ) - (m : ℚ) + 2) / ((T : ℚ) - (m : ℚ) + 3))) =
      ((T : ℚ) - ((k : ℚ) + 4) + 2) / (T : ℚ) := by
  induction k with
  | zero =>
    have hIcc : Finset.Icc 3 4 = {3, 4} := by decide
    have hT0 : (T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hT1 : (T : ℚ) - 1 ≠ 0 := by
      have : (5 : ℚ) ≤ T := by exact_mod_cast hT
      linarith
    rw [zero_add, hIcc, Finset.prod_insert (by decide), Finset.prod_singleton]
    have heq1 : (T : ℚ) - ((3 : ℕ) : ℚ) + 2 = (T : ℚ) - 1 := by norm_num; ring
    have heq2 : (T : ℚ) - ((3 : ℕ) : ℚ) + 3 = (T : ℚ) := by norm_num
    have heq3 : (T : ℚ) - ((4 : ℕ) : ℚ) + 2 = (T : ℚ) - 2 := by norm_num; ring
    have heq4 : (T : ℚ) - ((4 : ℕ) : ℚ) + 3 = (T : ℚ) - 1 := by norm_num; ring
    have heq5 : (T : ℚ) - ((0 : ℕ) + 4) + 2 = (T : ℚ) - 2 := by norm_num; ring
    rw [heq1, heq2, heq3, heq4, heq5]
    field_simp [hT0, hT1]
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by omega,
      Finset.prod_Icc_succ_top (by omega : 3 ≤ (k + 4) + 1), ih (by omega)]
    have hT0 : (T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_ne : (T : ℚ) - ((k : ℚ) + 4) + 2 ≠ 0 := by
      have : ((k : ℚ) + 1 + 5) ≤ T := by exact_mod_cast hT
      linarith
    push_cast
    have heq : (T : ℚ) - ((k : ℚ) + 4 + 1) + 3 = (T : ℚ) - ((k : ℚ) + 4) + 2 := by ring
    rw [heq]
    field_simp [hT0, hk_ne]
    ring

private lemma diagPartialProd_full_const_step (N : ℕ) (hN : 4 ≤ N) :
    diagPartialProd αFull bFull (N + 1) = diagPartialProd αFull bFull N := by
  set k : ℕ := N - 4
  have hNk : N = k + 4 := by omega
  have hT_ge : k + 5 ≤ (stepTrans k).T := stepTrans_T_ge k
  have hp_pos_nat : 1 ≤ (stepTrans k).p := stepTrans_p_pos k
  have hQ0 : ((stepState k).Q : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := (stepState k).hQ_ge; omega)
  have hp0 : ((stepTrans k).p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT0 : ((stepTrans k).T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hTk4_0 : ((stepTrans k).T : ℚ) - ((k : ℚ) + 4) + 2 ≠ 0 := by
    have : ((k : ℚ) + 5) ≤ (stepTrans k).T := by exact_mod_cast hT_ge
    linarith
  have huv_pos : 0 < ((stepState k).u : ℚ) ^ 2 + ((stepState k).v : ℚ) ^ 2 := by
    have h1 : 1 ≤ (stepState k).u ^ 2 + (stepState k).v ^ 2 :=
      (by decide : 1 ≤ 200).trans
        ((stepState k).hQ_ge.trans (stepState_u_sq_add_v_sq_bounds (stepState k)).1)
    have h1Q : (1 : ℚ) ≤ ((stepState k).u : ℚ) ^ 2 + ((stepState k).v : ℚ) ^ 2 := by
      exact_mod_cast h1
    linarith
  have hTc_ne : ((stepTrans k).T : ℚ) - ((stepTrans k).c : ℚ) ≠ 0 := by
    have hT_Q : ((stepTrans k).T : ℚ) = ((stepTrans k).p : ℚ) *
        (((stepState k).u : ℚ) ^ 2 + ((stepState k).v : ℚ) ^ 2) + ((stepTrans k).c : ℚ) := by
      exact_mod_cast (stepTrans k).hT_def
    have hp_pos : (0 : ℚ) < (stepTrans k).p := by exact_mod_cast hp_pos_nat
    linarith [mul_pos hp_pos huv_pos]
  rw [diagPartialProd_def, diagPartialProd_def]
  have hprod_N : (∏ m ∈ Finset.Icc 1 N, (1 + rowPartialSum αFull bFull m (N - m + 1))) =
      (((((stepState k).u : ℚ) ^ 2 + ((stepState k).v : ℚ) ^ 2) /
          ((stepState k).Q : ℚ) ^ 2 : ℚ) : ℂ) *
        ∏ m ∈ Finset.Icc 3 N, ((((stepState k).factors m : ℚ) : ℂ)) := by
    have h12 : Finset.Icc 1 N = insert 1 (insert 2 (Finset.Icc 3 N)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h12, Finset.prod_insert (by simp), Finset.prod_insert (by simp), ← mul_assoc]
    congr 1
    · rw [show N - 1 + 1 = k + 4 by omega, show N - 2 + 1 = k + 3 by omega,
        row1_partial_eq k, row2_partial_eq k]
      have hQ0C : ((stepState k).Q : ℂ) ≠ 0 := by exact_mod_cast hQ0
      push_cast
      calc ((((stepState k).u : ℂ) + ((stepState k).v : ℂ) * Complex.I) / ((stepState k).Q : ℂ)) *
            ((((stepState k).u : ℂ) - ((stepState k).v : ℂ) * Complex.I) / ((stepState k).Q : ℂ))
          = (((stepState k).u : ℂ) ^ 2 - ((stepState k).v : ℂ) ^ 2 * Complex.I ^ 2) /
              ((stepState k).Q : ℂ) ^ 2 := by ring
        _ = (((stepState k).u : ℂ) ^ 2 + ((stepState k).v : ℂ) ^ 2) /
              ((stepState k).Q : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    · refine Finset.prod_congr rfl fun m hm ↦ ?_
      obtain ⟨hm3, hmN⟩ := Finset.mem_Icc.mp hm
      exact row_mid_partial_eq N hN m hm3 hmN
  have hprod_N1 :
      (∏ m ∈ Finset.Icc 1 (N + 1), (1 + rowPartialSum αFull bFull m (N + 1 - m + 1))) =
      (((((stepState (k + 1)).u : ℚ) ^ 2 + ((stepState (k + 1)).v : ℚ) ^ 2) /
          ((stepState (k + 1)).Q : ℚ) ^ 2 : ℚ) : ℂ) *
        (∏ m ∈ Finset.Icc 3 N, ((((stepState (k + 1)).factors m : ℚ) : ℂ))) *
        ((((stepState (k + 1)).factors (N + 1) : ℚ) : ℂ)) := by
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1), Nat.sub_self, zero_add]
    congr 1
    · have h12 : Finset.Icc 1 N = insert 1 (insert 2 (Finset.Icc 3 N)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h12, Finset.prod_insert (by simp), Finset.prod_insert (by simp), ← mul_assoc]
      congr 1
      · rw [show N + 1 - 1 + 1 = k + 1 + 4 by omega, show N + 1 - 2 + 1 = k + 1 + 3 by omega,
          row1_partial_eq (k + 1), row2_partial_eq (k + 1)]
        have hQ'0 : ((stepState (k + 1)).Q : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := (stepState (k + 1)).hQ_ge; omega)
        push_cast
        calc ((((stepState (k + 1)).u : ℂ) + ((stepState (k + 1)).v : ℂ) * Complex.I) /
                ((stepState (k + 1)).Q : ℂ)) *
              ((((stepState (k + 1)).u : ℂ) - ((stepState (k + 1)).v : ℂ) * Complex.I) /
                ((stepState (k + 1)).Q : ℂ))
            = (((stepState (k + 1)).u : ℂ) ^ 2 -
                ((stepState (k + 1)).v : ℂ) ^ 2 * Complex.I ^ 2) /
                ((stepState (k + 1)).Q : ℂ) ^ 2 := by ring
          _ = (((stepState (k + 1)).u : ℂ) ^ 2 + ((stepState (k + 1)).v : ℂ) ^ 2) /
                ((stepState (k + 1)).Q : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      · refine Finset.prod_congr rfl fun m hm ↦ ?_
        obtain ⟨hm3, hmN⟩ := Finset.mem_Icc.mp hm
        have := row_mid_partial_eq (N + 1) (by omega) m hm3 (by omega)
        rwa [show N + 1 - 4 = k + 1 by omega] at this
    · have := row_mid_partial_eq (N + 1) (by omega) (N + 1) (by omega) le_rfl
      rwa [Nat.sub_self, zero_add, show N + 1 - 4 = k + 1 by omega] at this
  rw [hprod_N, hprod_N1]
  have hfac_prodQ :
      (∏ m ∈ Finset.Icc 3 N, (stepState (k + 1)).factors m) =
        (∏ m ∈ Finset.Icc 3 N, (stepState k).factors m) *
          ((((stepTrans k).T : ℚ) - ((k : ℚ) + 4) + 2) / ((stepTrans k).T : ℚ)) := by
    have hcongr : ∀ m ∈ Finset.Icc 3 N, (stepState (k + 1)).factors m =
        (stepState k).factors m *
          ((((stepTrans k).T : ℚ) - (m : ℚ) + 2) / (((stepTrans k).T : ℚ) - (m : ℚ) + 3)) := by
      intro m hm
      obtain ⟨_, hmN⟩ := Finset.mem_Icc.mp hm
      rw [stepState_succ_factors]
      exact nextFactors_le (by omega)
    rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, hNk,
      telescope_T_ratio k (stepTrans k).T hT_ge]
  have hlastQ : (stepState (k + 1)).factors (N + 1) =
      (((stepTrans k).T : ℚ) - ((stepTrans k).c : ℚ)) /
        (((stepTrans k).T : ℚ) - ((k : ℚ) + 4) + 2) := by
    have hN1 : N + 1 = k + 5 := by omega
    rw [hN1, stepState_succ_factors, nextFactors_succ, nextC_eq_c]
    field_simp [hTk4_0]
    ring
  have hnorm_rel := stepState_normSq_rel k
  have hrat_eq :
      (((((stepState (k + 1)).u : ℚ) ^ 2 + ((stepState (k + 1)).v : ℚ) ^ 2) /
            ((stepState (k + 1)).Q : ℚ) ^ 2) *
          (∏ m ∈ Finset.Icc 3 N, (stepState (k + 1)).factors m) *
          (stepState (k + 1)).factors (N + 1)) =
        ((((stepState k).u : ℚ) ^ 2 + ((stepState k).v : ℚ) ^ 2) /
            ((stepState k).Q : ℚ) ^ 2) *
          (∏ m ∈ Finset.Icc 3 N, (stepState k).factors m) := by
    rw [hnorm_rel.1, hnorm_rel.2, hfac_prodQ, hlastQ]
    field_simp [hQ0, hp0, hT0, hTk4_0, hTc_ne]
  have hC_eq := congrArg ((↑) : ℚ → ℂ) hrat_eq
  simpa only [Rat.cast_mul, Rat.cast_prod] using hC_eq

private lemma diagPartialProd_full_4_rat :
    diagPartialProd αFull bFull 4 =
      (((((99 / 200 : ℚ) ^ 2 + (101 / 200 : ℚ) ^ 2) * (989 / 1000) * (99 / 100) : ℚ)) : ℂ) := by
  rw [diagPartialProd_def]
  have h12 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [h12, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  have h1 := row1_partial_eq 0
  have h2 := row2_partial_eq 0
  have h3 := row_mid_partial_eq 4 le_rfl 3 (by decide) (by decide)
  have h4 := row_mid_partial_eq 4 le_rfl 4 (by decide) le_rfl
  rw [zero_add, stepState_0_u, stepState_0_v, stepState_0_Q] at h1 h2
  rw [Nat.sub_self, stepState_0_factors_3] at h3
  rw [Nat.sub_self, stepState_0_factors_4] at h4
  rw [show 4 - 1 + 1 = 4 by decide, show 4 - 2 + 1 = 3 by decide, show 4 - 3 + 1 = 2 by decide,
    show 4 - 4 + 1 = 1 by decide, h1, h2, h3, h4]
  push_cast
  simp only [← mul_assoc]
  calc (((99 : ℂ) + 101 * Complex.I) / 200) * (((99 : ℂ) - 101 * Complex.I) / 200) *
        (989 / 1000 : ℂ) * (99 / 100 : ℂ)
      = ((99 : ℂ) ^ 2 - (101 : ℂ) ^ 2 * Complex.I ^ 2) / 200 ^ 2 *
          (989 / 1000 : ℂ) * (99 / 100 : ℂ) := by
          ring
    _ = ((99 / 200 : ℂ) ^ 2 + (101 / 200 : ℂ) ^ 2) * (989 / 1000 : ℂ) * (99 / 100 : ℂ) := by
          rw [Complex.I_sq]; ring

/-! ### 4. Public full-hypothesis counterexamples to Lemma 17 Item IV and Remark Bullet 3 -/

/-- **Full-hypothesis counterexample to Lemma 17 Item IV (`lem:Re>`, `main.tex:864–875`) under
`X * R < 1`**: there exist `X, R : ℝ` with `0 ≤ X < 1`, `1 ≤ R`, `X * R < 1 < X * √(1 + R^2)`
(here `R = 1` and
`X = ∑' k, b_{k+1,1} / ‖α_{k+1,1}‖ = ⨆ m, ∑' k, b_{k+1,m} / ‖α_{k+1,m}‖ ∈ (71/100, 3/4)`),
and algebraic-integer / positive-integer arrays `α, b` satisfying **all** standing hypotheses of
Theorem 2 and Lemma 17—including `hprod_house` (`main.tex:160`) and `hlimsup = ⊤` for every
`D ≥ 1` (`main.tex:169`)—yet `diagPartialProd α b N = diagPartialProd α b 4 = doubleProd α b` for
all `N ≥ 4`, refuting both the finite-fiber and eventual-separation conclusions of
Lemma 17 Item IV. -/
theorem not_lemma_Re_gt_full_of_mul_lt_one :
    ∃ (X R : ℝ) (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ),
      0 ≤ X ∧ X < 1 ∧ 1 ≤ R ∧ R < 1 / X ∧ 1 < X * Real.sqrt (1 + R ^ 2) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m)) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) ≤ ‖α n 1‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
          ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)))) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
          ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)))) ∧
      (∀ D : ℕ, 1 ≤ D → Filter.limsup (fun N : ℕ ↦
        ((‖α N 1‖ ^ (1 / ((D : ℝ) ^ N * (N.factorial : ℝ) *
          ∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg α n : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤) ∧
      ((∀ m : ℕ, 1 ≤ m → (∑' k : ℕ, (b (k + 1) m : ℝ) / ‖α (k + 1) m‖) ≤ X) ∧
        (∃ m₀ : ℕ, 1 ≤ m₀ ∧ (∑' k : ℕ, (b (k + 1) m₀ : ℝ) / ‖α (k + 1) m₀‖) = X)) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        (α n m / (b n m : ℂ)).re ≤ -(1 : ℝ) / (2 * (1 - X * R)) ∧
          (α n m).re ≤ 0 ∧ |(α n m).im| ≤ R * |(α n m).re|) ∧
      (∀ N : ℕ, 4 ≤ N → diagPartialProd α b N = diagPartialProd α b 4) ∧
      doubleProd α b = diagPartialProd α b 4 ∧
      ¬ (∀ z : ℂ, {N : ℕ | 1 ≤ N ∧ diagPartialProd α b N = z}.Finite) ∧
      ¬ (∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → diagPartialProd α b N ≠ doubleProd α b) := by
  have hX := fullGapX_bounds
  have hXpos : 0 < fullGapX := lt_of_lt_of_le (by positivity) hX.1
  have hR_lt : (1 : ℝ) < 1 / fullGapX := (lt_div_iff₀ hXpos).mpr (by linarith [hX.2.2.2.1])
  have hgap : 1 < fullGapX * Real.sqrt (1 + (1 : ℝ) ^ 2) := by
    rw [show (1 : ℝ) + (1 : ℝ) ^ 2 = 2 by norm_num]; exact hX.2.2.2.2
  have hconst_all : ∀ N : ℕ, 4 ≤ N →
      diagPartialProd αFull bFull N = diagPartialProd αFull bFull 4 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [diagPartialProd_full_const_step k hk, ih]
  have htend := tendsto_diagPartialProd zero_lt_one αFull_mono
    ⟨5, by omega, fun n hn ↦ (αFull_antidiag_bounds hn).1⟩
    ⟨5, by omega, fun n hn ↦ (αFull_antidiag_bounds hn).2.1⟩
  have htend_const : Tendsto (diagPartialProd αFull bFull) atTop
      (𝓝 (diagPartialProd αFull bFull 4)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨4, fun N hN ↦ (hconst_all N hN).symm⟩)
  have hdouble_eq : doubleProd αFull bFull = diagPartialProd αFull bFull 4 :=
    tendsto_nhds_unique htend htend_const
  refine ⟨fullGapX, 1, αFull, bFull, hX.2.2.1, by linarith [hX.2.2.2.1], le_rfl, hR_lt, hgap,
    bFull_pos, αFull_isIntegral, αFull_ne_zero, αFull_mono,
    ⟨5, by omega, fun n hn ↦ (αFull_antidiag_bounds hn).1⟩,
    ⟨5, by omega, fun n hn ↦ (αFull_antidiag_bounds hn).2.1⟩,
    ⟨5, by omega, fun n hn ↦ (αFull_antidiag_bounds hn).2.2⟩,
    αFull_hlimsup,
    ⟨fun m hm ↦ (fullGap_row_sums m hm).1, ⟨1, le_rfl, (fullGap_row_sums 1 le_rfl).2 rfl⟩⟩,
    αFull_IV_angle, hconst_all, hdouble_eq, ?_, ?_⟩
  · intro hfin
    have hinf : ({N : ℕ | 1 ≤ N ∧ diagPartialProd αFull bFull N =
        diagPartialProd αFull bFull 4}).Infinite :=
      Set.infinite_of_forall_exists_gt fun M ↦
        ⟨max M 4 + 1, ⟨by omega, hconst_all _ (by omega)⟩, by omega⟩
    exact hinf (hfin (diagPartialProd αFull bFull 4))
  · rintro ⟨N₁, hN₁⟩
    exact hN₁ (max N₁ 4) (le_max_left _ _) (by rw [hdouble_eq, hconst_all _ (le_max_right _ _)])

/-- **Full-hypothesis counterexample to Theorem 2 Remark Bullet 3 (`main.tex:185`) under
`X * R < 1`**: there exist `X, R : ℝ` with `0 ≤ X < 1`, `1 ≤ R`, `X * R < 1 < X * √(1 + R^2)`,
and algebraic-integer / positive-integer arrays `α, b` satisfying **all** standing hypotheses of
Theorem 2 (`thm_main2_remark_bullet3`, with `ε = 1`, `hprod_house`, and `hlimsup = ⊤` for every
`D ≥ 1`), yet `doubleProd α b = diagPartialProd α b 4 ∈ ℚ`, so `algDeg K (doubleProd α b) = 1`
and `¬ ((D : ℕ∞) < algDeg K (doubleProd α b))` for every `D ≥ 1`. -/
theorem not_thm_main2_remark_bullet3_of_mul_lt_one :
    ∃ (X R : ℝ) (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ),
      0 ≤ X ∧ X < 1 ∧ 1 ≤ R ∧ R < 1 / X ∧ 1 < X * Real.sqrt (1 + R ^ 2) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m)) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖) ∧
      (∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + (1 : ℝ)) ≤ ‖α n 1‖) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
          ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)))) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
          ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)))) ∧
      ((∀ m : ℕ, 1 ≤ m → (∑' k : ℕ, (b (k + 1) m : ℝ) / ‖α (k + 1) m‖) ≤ X) ∧
        (∃ m₀ : ℕ, 1 ≤ m₀ ∧ (∑' k : ℕ, (b (k + 1) m₀ : ℝ) / ‖α (k + 1) m₀‖) = X)) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        (α n m / (b n m : ℂ)).re ≤ -(1 : ℝ) / (2 * (1 - X * R)) ∧
          (α n m).re ≤ 0 ∧ |(α n m).im| ≤ R * |(α n m).re|) ∧
      (∀ D : ℕ, 1 ≤ D → Filter.limsup (fun N : ℕ ↦
        ((‖α N 1‖ ^ (1 / ((D : ℝ) ^ N * (N.factorial : ℝ) *
          ∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg α n : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤) ∧
      (∃ q : ℚ, doubleProd α b = (q : ℂ)) ∧
      algDeg (IntermediateField.adjoin ℚ {z | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ z = α n m})
        (doubleProd α b) = 1 ∧
      (∀ D : ℕ, 1 ≤ D → ¬ ((D : ℕ∞) <
        algDeg (IntermediateField.adjoin ℚ {z | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ z = α n m})
          (doubleProd α b))) := by
  have hX := fullGapX_bounds
  have hXpos : 0 < fullGapX := lt_of_lt_of_le (by positivity) hX.1
  have hR_lt : (1 : ℝ) < 1 / fullGapX := (lt_div_iff₀ hXpos).mpr (by linarith [hX.2.2.2.1])
  have hgap : 1 < fullGapX * Real.sqrt (1 + (1 : ℝ) ^ 2) := by
    rw [show (1 : ℝ) + (1 : ℝ) ^ 2 = 2 by norm_num]; exact hX.2.2.2.2
  have hconst_all : ∀ N : ℕ, 4 ≤ N →
      diagPartialProd αFull bFull N = diagPartialProd αFull bFull 4 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [diagPartialProd_full_const_step k hk, ih]
  have htend := tendsto_diagPartialProd zero_lt_one αFull_mono
    ⟨5, by omega, fun n hn ↦ (αFull_antidiag_bounds hn).1⟩
    ⟨5, by omega, fun n hn ↦ (αFull_antidiag_bounds hn).2.1⟩
  have htend_const : Tendsto (diagPartialProd αFull bFull) atTop
      (𝓝 (diagPartialProd αFull bFull 4)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨4, fun N hN ↦ (hconst_all N hN).symm⟩)
  have hdouble_eq : doubleProd αFull bFull = diagPartialProd αFull bFull 4 :=
    tendsto_nhds_unique htend htend_const
  set q₀ : ℚ := ((99 / 200 : ℚ) ^ 2 + (101 / 200 : ℚ) ^ 2) * (989 / 1000) * (99 / 100)
  have hdouble_rat : doubleProd αFull bFull = (q₀ : ℂ) := by
    rw [hdouble_eq, diagPartialProd_full_4_rat]
  set K := IntermediateField.adjoin ℚ {z | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ z = αFull n m}
  have hmem : doubleProd αFull bFull ∈ K := by
    rw [hdouble_rat, Rat.cast_def]
    exact K.div_mem (K.intCast_mem _) (K.natCast_mem _)
  have halg_one : algDeg K (doubleProd αFull bFull) = 1 := algDeg_mem hmem
  refine ⟨fullGapX, 1, αFull, bFull, hX.2.2.1, by linarith [hX.2.2.2.1], le_rfl, hR_lt, hgap,
    bFull_pos, αFull_isIntegral, αFull_ne_zero, αFull_mono,
    eventually_atTop.mpr ⟨5, fun n hn ↦ (αFull_antidiag_bounds hn).1⟩,
    eventually_atTop.mpr ⟨5, fun n hn ↦ (αFull_antidiag_bounds hn).2.1⟩,
    eventually_atTop.mpr ⟨5, fun n hn ↦ (αFull_antidiag_bounds hn).2.2⟩,
    ⟨fun m hm ↦ (fullGap_row_sums m hm).1, ⟨1, le_rfl, (fullGap_row_sums 1 le_rfl).2 rfl⟩⟩,
    αFull_IV_angle, αFull_hlimsup, ⟨q₀, hdouble_rat⟩, halg_one, fun D hD ↦ ?_⟩
  rw [halg_one, not_lt]
  exact_mod_cast hD

end Papers.arxiv_2502_03154
