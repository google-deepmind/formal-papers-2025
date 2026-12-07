module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Mehtaab Sawhney, "Bounds for
   monochromatic solutions to $\{x+y,xy\}$", arXiv:2511.09365, https://arxiv.org/abs/2511.09365v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09365.PositivityScales

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity

/-!
# Multiplicative Positivity for $\{x, xy\}$

This module formalizes Section 7.2 of Green and Sawhney
(`arXiv:2511.09365v2`) under standard Lean axioms, establishing the multiplicative Ramsey
positivity estimate (`main_ramsey_statement`):
for every $r$-colouring of $[N_0(r)]$ with $r$ sufficiently large, there exist a colour class
$A_\ell$, an increasing subsequence of highly divisible multipliers $b_1 < \dots < b_K$ in $B_0$, a
base index $j' \in [1, K - 2]$, and a scale set $I \subseteq [t]$ of cardinality $|I| \ge K$
satisfying the averaged $\{x, xy\}$ correlation lower bound.

## Main declarations

* `main_ramsey_statement`: multiplicative positivity for $\{x, xy\}$.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`):
* Section 7.2 (`\label{sec:positivity}`, lines
  853–877): `main_ramsey_statement`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### Section 7.2 Multiplicative Positivity -/

private lemma logAvg_filter_posIndicator_ge {N b : ℕ} (hN : 16 ≤ N) (hb : 1 ≤ b)
    (hb_le : b ^ 4 ≤ N) {r : ℕ} (c : ℕ → Fin r) :
    (1 / 2 : ℝ) ≤ ∑ ℓ : Fin r, (logAvg (intervalIcc N) (fun n ↦
        posIndicator (fun m ↦ m ∈ intervalIcc N ∧ c m = ℓ) ((b : ℤ) * n))).re := by
  have hden_pos : 0 < harmonicSum (N : ℝ) :=
    harmonicSum_pos (by exact_mod_cast (by omega : 1 ≤ N))
  have hden_eq : ∑ n ∈ intervalIcc N, ((n : ℂ)⁻¹) = ((harmonicSum (N : ℝ) : ℝ) : ℂ) := by
    rw [harmonicSum_def, Nat.floor_natCast, intervalIcc_def]; push_cast; rfl
  have hsum_ind : ∀ n ∈ intervalIcc N, (∑ ℓ : Fin r,
      posIndicator (fun m ↦ m ∈ intervalIcc N ∧ c m = ℓ) ((b : ℤ) * n)) =
      if b * n ≤ N then (1 : ℂ) else 0 := by
    intro n hn
    have hbn1 : 1 ≤ b * n := Nat.mul_pos hb (mem_intervalIcc.mp hn).1
    have hcast : ((b : ℤ) * (n : ℤ)) = ((b * n : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast]; simp_rw [posIndicator_natCast hbn1]
    by_cases hbn : b * n ≤ N
    · have hmem : b * n ∈ intervalIcc N := mem_intervalIcc.mpr ⟨hbn1, hbn⟩
      have hite : ∀ ℓ : Fin r, (if b * n ∈ intervalIcc N ∧ c (b * n) = ℓ then (1 : ℂ) else 0) =
          if ℓ = c (b * n) then 1 else 0 :=
        fun ℓ ↦ by simp only [hmem, true_and, eq_comm]
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ]; simp [hbn]
    · have hnot : ¬ (b * n ∈ intervalIcc N) := fun h ↦ hbn (mem_intervalIcc.mp h).2
      simp [hnot, hbn]
  have hsum_re : (∑ ℓ : Fin r, logAvg (intervalIcc N) (fun n ↦
      posIndicator (fun m ↦ m ∈ intervalIcc N ∧ c m = ℓ) ((b : ℤ) * n))).re =
      harmonicSum ((N / b : ℕ) : ℝ) / harmonicSum (N : ℝ) := by
    rw [Complex.re_sum, ← Complex.re_sum, ← logAvg_sum]
    have hcongr : logAvg (intervalIcc N) (fun n ↦ ∑ ℓ : Fin r,
        posIndicator (fun m ↦ m ∈ intervalIcc N ∧ c m = ℓ) ((b : ℤ) * n)) =
        logAvg (intervalIcc N) (fun n ↦ if b * n ≤ N then (1 : ℂ) else 0) := by
      rw [logAvg_def, logAvg_def]; congr 1
      exact Finset.sum_congr rfl fun n hn ↦ hsum_ind n hn ▸ rfl
    rw [hcongr, logAvg_def, hden_eq]
    have hnum_eq : ∑ n ∈ intervalIcc N, (if b * n ≤ N then (1 : ℂ) else 0) / (n : ℂ) =
        ((harmonicSum ((N / b : ℕ) : ℝ) : ℝ) : ℂ) := by
      have hite : ∀ n : ℕ, (if b * n ≤ N then (1 : ℂ) else 0) / (n : ℂ) =
          if b * n ≤ N then ((n : ℂ)⁻¹) else 0 := fun n ↦ by
        split_ifs <;> simp [div_eq_mul_inv]
      simp_rw [hite, ← Finset.sum_filter (p := fun n ↦ b * n ≤ N)]
      have hfil : (intervalIcc N).filter (fun n ↦ b * n ≤ N) = intervalIcc (N / b) := by
        ext n; rw [Finset.mem_filter, mem_intervalIcc, mem_intervalIcc]
        refine ⟨fun ⟨⟨h1, _⟩, hle⟩ ↦ ⟨h1, (Nat.le_div_iff_mul_le hb).mpr (by linarith)⟩,
          fun ⟨h1, hle⟩ ↦ ?_⟩
        have hnb : b * n ≤ N := by linarith [(Nat.le_div_iff_mul_le hb).mp hle]
        exact ⟨⟨h1, (Nat.le_mul_of_pos_left n hb).trans hnb⟩, hnb⟩
      rw [hfil, harmonicSum_def, Nat.floor_natCast, intervalIcc_def]; push_cast; rfl
    rw [hnum_eq,
      show ((harmonicSum ((N / b : ℕ) : ℝ) : ℝ) : ℂ) / ((harmonicSum (N : ℝ) : ℝ) : ℂ) =
        (((harmonicSum ((N / b : ℕ) : ℝ)) / harmonicSum (N : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [← Complex.re_sum, hsum_re, le_div_iff₀ hden_pos]
  have hb_le_N : b ≤ N := (Nat.le_self_pow (by norm_num) b).trans hb_le
  have hM1 : 1 ≤ N / b := Nat.div_pos hb_le_N hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_M : Real.log ((N : ℝ) / (b : ℝ)) ≤ harmonicSum ((N / b : ℕ) : ℝ) := by
    have h1 := log_div_le_sum_Icc_inv le_rfl hM1
    have hlt : (N : ℝ) / (b : ℝ) < ((N / b + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hb_pos, mul_comm]
      exact_mod_cast Nat.lt_mul_div_succ N hb
    have hlog := Real.log_le_log (div_pos hN_pos hb_pos) hlt.le
    rw [Nat.cast_one, div_one] at h1
    rw [harmonicSum_def, Nat.floor_natCast]
    exact hlog.trans h1
  have hH_N :=
    harmonicSum_le_one_add_log (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ))
  have hN_log : 4 * Real.log (b : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hb_le : ((b : ℝ) ^ 4) ≤ (N : ℝ))
    rwa [Real.log_pow] at h1
  have hlog2 : Real.log 2 ≤ Real.log (N : ℝ) / 4 := by
    have h1 := Real.log_le_log (by norm_num) (by exact_mod_cast hN : (16 : ℝ) ≤ (N : ℝ))
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlog_div : Real.log (N : ℝ) - Real.log (b : ℝ) ≤ harmonicSum ((N / b : ℕ) : ℝ) := by
    rwa [Real.log_div hN_pos.ne' hb_pos.ne'] at hlog_M
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

private lemma pigeonhole_fin {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ)
    {M : ℝ} (hsum : (S.card : ℝ) * M ≤ ∑ x ∈ S, f x) : ∃ x ∈ S, M ≤ f x := by
  by_contra hnone; push Not at hnone
  have hlt := Finset.sum_lt_sum (fun x hx ↦ (hnone x hx).le)
    ⟨hS.choose, hS.choose_spec, hnone _ hS.choose_spec⟩
  rw [Finset.sum_const, nsmul_eq_mul] at hlt; linarith

private lemma pigeonhole_subset_ge_nonneg {α : Type*} (S : Finset α) (f : α → ℝ)
    {B T : ℝ} (hB : 0 < B) (hT : 0 ≤ T) (hle : ∀ x ∈ S, f x ≤ B) (hsum : T ≤ ∑ x ∈ S, f x) :
    ∃ U ⊆ S, (T / 2) / B ≤ (U.card : ℝ) ∧ ∀ x ∈ U, T / (2 * (S.card : ℝ)) ≤ f x := by
  classical
  rcases eq_or_lt_of_le (Nat.zero_le S.card) with h0 | hpos
  · have hS0 := Finset.card_eq_zero.mp h0.symm; subst hS0
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, mul_zero, div_zero] at hsum ⊢
    have hT0 : T = 0 := le_antisymm hsum hT; subst hT0
    exact ⟨∅, Subset.rfl, by norm_num, fun _ hx ↦ by simp at hx⟩
  let θ : ℝ := T / (2 * (S.card : ℝ))
  let U : Finset α := S.filter (fun x ↦ θ ≤ f x)
  refine ⟨U, Finset.filter_subset _ _, ?_, fun x hx ↦ (Finset.mem_filter.mp hx).2⟩
  have hsplit : ∑ x ∈ S, f x = (∑ x ∈ U, f x) + ∑ x ∈ S.filter (fun x ↦ ¬ (θ ≤ f x)), f x := by
    simpa only [U] using (Finset.sum_filter_add_sum_filter_not S (fun x ↦ θ ≤ f x) f).symm
  have hU_bd : ∑ x ∈ U, f x ≤ (U.card : ℝ) * B :=
    (Finset.sum_le_sum fun x hx ↦ hle x (Finset.filter_subset _ _ hx)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hV_bd : ∑ x ∈ S.filter (fun x ↦ ¬ (θ ≤ f x)), f x ≤ (S.card : ℝ) * θ := by
    have hθ_nn : 0 ≤ θ := by positivity
    calc _ ≤ ∑ _x ∈ S.filter (fun x ↦ ¬ (θ ≤ f x)), θ :=
          Finset.sum_le_sum fun x hx ↦ le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hx).2)
      _ = ((S.filter (fun x ↦ ¬ (θ ≤ f x))).card : ℝ) * θ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * θ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le S _) hθ_nn
  have hSθ : (S.card : ℝ) * θ = T / 2 := by
    have hS0 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    dsimp [θ]; field_simp
  rw [div_le_iff₀ hB]; linarith

private lemma elliot_apply_positivity_step {C_inv C₀ r i j : ℕ}
    (hC₀ : 1 ≤ C₀) (hr : scaleThreshold C_inv C₀ ≤ r)
    (hi : 1 ≤ i) (hit : i ≤ paramT C₀ r) (hj : j ≤ paramK C₀ r) (b : ℕ)
    (g : ℤ → ℂ) (hg : IsOneBounded g) (C_ell : ℝ) (_hC_ell : 0 < C_ell)
    (hEll : ∀ {N m : ℕ} {P E : ℝ} {mcP : Fin m → Finset ℕ}, 2 ≤ N →
      (∀ u, (mcP u).Nonempty) → (∀ u, ∀ p ∈ mcP u, p.Prime ∧ (p : ℝ) ≤ P) →
      (∀ u, Real.log P / Real.log (N : ℝ) +
        (∑ p ∈ mcP u, ((p : ℝ)⁻¹)) ^ (-(1 / 2 : ℝ)) ≤ E) →
      ∀ {f : ℤ → ℂ}, IsOneBounded f →
        ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
            iterLogAvg mcP (fun ps ↦
              logAvg (intervalIcc N) (fun n ↦ f ((∏ u, (ps u : ℤ)) * n)))‖ ≤
          C_ell * (m : ℝ) * E) :
    let N := paramN0 r
    let mcP : Fin j → Finset ℕ := fun u ↦ primeSetP C₀ r i (u.1 + 1)
    ‖logAvg (intervalIcc N) (fun n ↦ g ((b : ℤ) * n)) -
        iterLogAvg mcP (fun ps ↦
          logAvg (intervalIcc N) (fun n ↦ g ((b : ℤ) * (∏ u, (ps u : ℤ)) * n)))‖ ≤
      C_ell * (paramK C₀ r : ℝ) *
        ((Real.log (paramN0 r : ℝ)) ^ (-(9 / 10 : ℝ)) + 2 * (r : ℝ) ^ (-(25 / 2 : ℝ))) := by
  intro N mcP
  have hr100 : 100 ≤ r := (hundred_le_scaleThreshold C_inv C₀).trans hr
  have hN2 : 2 ≤ N := two_le_paramN0 (by omega)
  let P : ℝ := (scaleH C₀ r (paramT C₀ r) (2 * paramK C₀ r) : ℝ)
  let E : ℝ := (Real.log (N : ℝ)) ^ (-(9 / 10 : ℝ)) + 2 * (r : ℝ) ^ (-(25 / 2 : ℝ))
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have : (2 : ℝ) < Real.exp ((r : ℝ) ^ 50) :=
      (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1).trans_le
        (Real.exp_le_exp.mpr (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))))
    linarith [exp_pow_fifty_le_log_paramN0 (by omega : 1 ≤ r)]
  have hP_top := scaleH_top_lt_exp_log_rpow (C_inv := C_inv) hC₀ hr
  have hlogP_le : Real.log P / Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (-(9 / 10 : ℝ)) := by
    have hK_ge1 : 1 ≤ paramK C₀ r := by rw [paramK_def]; exact Nat.mul_pos hC₀ (by positivity)
    have ht_ge1 : 1 ≤ paramT C₀ r := by rw [paramT_def]; exact Nat.pow_pos hK_ge1
    have hP_pos : 0 < P := by
      have hne := primeSetP_nonempty (r := r) hC₀ (by omega) ht_ge1 hK_ge1
      have hp := (mem_primeSetP.mp hne.choose_spec)
      have hle : 2 ≤ scaleH C₀ r (paramT C₀ r) (2 * paramK C₀ r) := hp.2.two_le.trans hp.1.2
      exact Nat.cast_pos.mpr (by omega)
    have hlog_lt := (Real.log_le_log hP_pos hP_top.le).trans_eq (Real.log_exp _)
    calc Real.log P / Real.log (N : ℝ)
        ≤ (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) / Real.log (N : ℝ) := by gcongr
      _ = (Real.log (N : ℝ)) ^ (-(9 / 10 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (Real.log (N : ℝ)), ← Real.rpow_add hlogN_pos]
          norm_num
  have hP_mem : ∀ u : Fin j, ∀ p ∈ mcP u, p.Prime ∧ (p : ℝ) ≤ P := by
    intro u p hp; rw [mem_primeSetP] at hp; refine ⟨hp.2, ?_⟩
    have hmono_j : scaleH C₀ r i (2 * (u.1 + 1)) ≤ scaleH C₀ r i (2 * paramK C₀ r) := by
      rcases eq_or_lt_of_le (show 2 * (u.1 + 1) ≤ 2 * paramK C₀ r by omega) with heq | hlt
      · rw [heq]
      · exact (scaleH_strictMono_right (by omega) hlt).le
    have hmono_i : scaleH C₀ r i (2 * paramK C₀ r) ≤
        scaleH C₀ r (paramT C₀ r) (2 * paramK C₀ r) := by
      rw [scaleH_def, scaleH_def]
      refine Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ?_))
      have : (i : ℝ) ≤ (paramT C₀ r : ℝ) := by exact_mod_cast hit
      gcongr
    exact Nat.cast_le.mpr (hp.1.2.trans (hmono_j.trans hmono_i))
  have hE_u : ∀ u : Fin j, Real.log P / Real.log (N : ℝ) +
      (∑ p ∈ mcP u, ((p : ℝ)⁻¹)) ^ (-(1 / 2 : ℝ)) ≤ E := by
    intro u
    have hsum_ge := sum_primeSetP_inv_ge (C₀ := C₀) (r := r) (i := i) (j := u.1 + 1)
      hC₀ (by omega) hi (by omega)
    have hrpow : (∑ p ∈ mcP u, ((p : ℝ)⁻¹)) ^ (-(1 / 2 : ℝ)) ≤ 2 * (r : ℝ) ^ (-(25 / 2 : ℝ)) := by
      calc _ ≤ ((1 / 4 : ℝ) * (r : ℝ) ^ 25) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hsum_ge (by norm_num)
        _ = 2 * (r : ℝ) ^ (-(25 / 2 : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]
            have h4 : ((1 / 4 : ℝ)) ^ (-(1 / 2 : ℝ)) = 2 := by
              rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num
            have h25 : ((r : ℝ) ^ 25) ^ (-(1 / 2 : ℝ)) = (r : ℝ) ^ (-(25 / 2 : ℝ)) := by
              rw [← Real.rpow_natCast (r : ℝ) 25, ← Real.rpow_mul (Nat.cast_nonneg r)]; norm_num
            rw [h4, h25]
    dsimp [E]; linarith
  have hres := hEll hN2 (fun u ↦ primeSetP_nonempty (r := r) hC₀ (by omega) hi (by omega))
    hP_mem hE_u (hg.comp_mul (b : ℤ))
  have heq : (fun ps : Fin j → ℕ ↦ logAvg (intervalIcc N)
      (fun n ↦ g ((b : ℤ) * ((∏ u, (ps u : ℤ)) * (n : ℤ))))) =
      fun ps : Fin j → ℕ ↦ logAvg (intervalIcc N)
        (fun n ↦ g ((b : ℤ) * (∏ u, (ps u : ℤ)) * n)) := by
    ext ps; congr 1; ext n; ring_nf
  rw [heq] at hres
  have hj_le : (j : ℝ) ≤ (paramK C₀ r : ℝ) := by exact_mod_cast hj
  have hE_nn : 0 ≤ E := by positivity
  exact hres.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj_le _hC_ell.le) hE_nn)

private lemma prod_filter_le_take_drop {K : ℕ} (u₁ : Fin K) (ps₁ : Fin (u₁.1 + 1) → ℕ)
    (ps₂ : Fin (K - (u₁.1 + 1)) → ℕ) :
    (∏ v ∈ (Finset.univ : Finset (Fin K)).filter (fun v ↦ v.1 ≤ u₁.1),
      ((if hv : v.1 < u₁.1 + 1 then ps₁ ⟨v.1, hv⟩
        else ps₂ ⟨v.1 - (u₁.1 + 1), by omega⟩ : ℕ) : ℤ)) =
      ∏ v : Fin (u₁.1 + 1), (ps₁ v : ℤ) :=
  (Finset.prod_bij (fun (v : Fin (u₁.1 + 1)) _ ↦ (⟨v.1, by omega⟩ : Fin K))
    (fun v _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun _ _ _ _ h12 ↦ Fin.ext (Fin.mk.inj h12))
    (fun v hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨⟨v.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun v _ ↦ by simp only [v.2, ↓reduceDIte])).symm

private lemma prod_filter_le_split {K : ℕ} (u₁ u₂ : Fin K) (hu : u₁.1 < u₂.1)
    (ps₁ : Fin (u₁.1 + 1) → ℕ) (ps₂ : Fin (K - (u₁.1 + 1)) → ℕ) :
    (∏ v ∈ (Finset.univ : Finset (Fin K)).filter (fun v ↦ v.1 ≤ u₂.1),
      ((if hv : v.1 < u₁.1 + 1 then ps₁ ⟨v.1, hv⟩
        else ps₂ ⟨v.1 - (u₁.1 + 1), by omega⟩ : ℕ) : ℤ)) =
      (∏ w ∈ (Finset.univ : Finset (Fin (K - (u₁.1 + 1)))).filter
          (fun w ↦ (u₁.1 + 1) + w.1 ≤ u₂.1), (ps₂ w : ℤ)) *
        (∏ v : Fin (u₁.1 + 1), (ps₁ v : ℤ)) := by
  let A := (Finset.univ : Finset (Fin K)).filter (fun v ↦ v.1 ≤ u₂.1)
  let A₁ := A.filter (fun v ↦ v.1 < u₁.1 + 1)
  let A₂ := A.filter (fun v ↦ ¬ (v.1 < u₁.1 + 1))
  have hA : A = A₁ ∪ A₂ := by
    ext v; simp only [A, A₁, A₂, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [A₁, A₂, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  change ∏ v ∈ A, _ = _
  rw [hA, Finset.prod_union hdisj, mul_comm]; congr 1
  · exact (Finset.prod_bij
      (fun (w : Fin (K - (u₁.1 + 1))) _ ↦ (⟨(u₁.1 + 1) + w.1, by omega⟩ : Fin K))
      (fun w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [A₂, A, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun _ _ _ _ h12 ↦ Fin.ext (by have := Fin.mk.inj h12; omega))
      (fun v hv ↦ by
        simp only [A₂, A, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨⟨v.1 - (u₁.1 + 1), by omega⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          by ext; simp only; omega⟩)
      (fun w _ ↦ by
        have hnot : ¬ ((u₁.1 + 1) + w.1 < u₁.1 + 1) := by omega
        simp only [hnot, ↓reduceDIte]; congr 2; ext; simp only; omega)).symm
  · exact (Finset.prod_bij (fun (v : Fin (u₁.1 + 1)) _ ↦ (⟨v.1, by omega⟩ : Fin K))
      (fun v _ ↦ by simp only [A₁, A, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun _ _ _ _ h12 ↦ Fin.ext (Fin.mk.inj h12))
      (fun v hv ↦ by
        simp only [A₁, A, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨⟨v.1, hv.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun v _ ↦ by simp only [v.2, ↓reduceDIte])).symm

private lemma prod_filter_Ioc_shift {K : ℕ} (u₁ u₂ : Fin K)
    (ps₁ : Fin (u₁.1 + 1) → ℕ) (ps₂ : Fin (K - (u₁.1 + 1)) → ℕ) :
    (∏ u ∈ (Finset.univ : Finset (Fin K)).filter (fun u ↦ u₁.1 < u.1 ∧ u.1 ≤ u₂.1),
      ((if hw : u.1 < u₁.1 + 1 then ps₁ ⟨u.1, hw⟩
        else ps₂ ⟨u.1 - (u₁.1 + 1), by omega⟩ : ℕ) : ℤ)) =
      ∏ w ∈ (Finset.univ : Finset (Fin (K - (u₁.1 + 1)))).filter
        (fun w ↦ (u₁.1 + 1) + w.1 ≤ u₂.1), (ps₂ w : ℤ) :=
  (Finset.prod_bij (fun (w : Fin (K - (u₁.1 + 1))) _ ↦ (⟨(u₁.1 + 1) + w.1, by omega⟩ : Fin K))
    (fun w hw ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; omega)
    (fun _ _ _ _ h12 ↦ Fin.ext (by have := Fin.mk.inj h12; omega))
    (fun v hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨⟨v.1 - (u₁.1 + 1), by omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        by ext; simp only; omega⟩)
    (fun w _ ↦ by
      have hnot : ¬ ((u₁.1 + 1) + w.1 < u₁.1 + 1) := by omega
      simp only [hnot, ↓reduceDIte]; congr 2; ext; simp only; omega)).symm

private lemma decouple_pair_norm_le {C_inv C₀ r i : ℕ} (hC₀ : 1 ≤ C₀)
    (hr : scaleThreshold C_inv C₀ ≤ r) (hi1 : 1 ≤ i) (hit : i ≤ paramT C₀ r)
    (mcP : Fin (paramK C₀ r) → Finset ℕ)
    (hmcP_eq : mcP = fun u ↦ primeSetP C₀ r i (u.1 + 1))
    (indA : ℤ → ℂ) (hindA : IsOneBounded indA)
    (b : Fin (paramK C₀ r) → ℕ) (u₁ u₂ : Fin (paramK C₀ r)) (hu : u₁.1 < u₂.1)
    (C_ell : ℝ) (hC_ell : 0 < C_ell)
    (hEll : ∀ {N m : ℕ} {P E : ℝ} {mcP : Fin m → Finset ℕ}, 2 ≤ N →
      (∀ u, (mcP u).Nonempty) → (∀ u, ∀ p ∈ mcP u, p.Prime ∧ (p : ℝ) ≤ P) →
      (∀ u, Real.log P / Real.log (N : ℝ) +
        (∑ p ∈ mcP u, ((p : ℝ)⁻¹)) ^ (-(1 / 2 : ℝ)) ≤ E) →
      ∀ {f : ℤ → ℂ}, IsOneBounded f →
        ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
            iterLogAvg mcP (fun ps ↦
              logAvg (intervalIcc N) (fun n ↦ f ((∏ u, (ps u : ℤ)) * n)))‖ ≤
          C_ell * (m : ℝ) * E)
    (herr_small : C_ell * (paramK C₀ r : ℝ) *
      ((Real.log (paramN0 r : ℝ)) ^ (-(9 / 10 : ℝ)) + 2 * (r : ℝ) ^ (-(25 / 2 : ℝ))) ≤
      1 / (256 * (r : ℝ) ^ 2)) :
    let N := paramN0 r
    ‖iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦
        indA ((b u₁ : ℤ) * (∏ v ∈ Finset.univ.filter (fun v ↦ v.1 ≤ u₁.1), (ps v : ℤ)) * n) *
        indA ((b u₂ : ℤ) * (∏ v ∈ Finset.univ.filter (fun v ↦ v.1 ≤ u₂.1), (ps v : ℤ)) * n))) -
      iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦
        indA ((b u₁ : ℤ) * n) * indA ((b u₂ : ℤ) *
          (∏ u ∈ Finset.univ.filter (fun u ↦ u₁.1 < u.1 ∧ u.1 ≤ u₂.1), (ps u : ℤ)) * n)))‖ ≤
      1 / (256 * (r : ℝ) ^ 2) := by
  subst hmcP_eq
  intro N
  have hr100 : 100 ≤ r := (hundred_le_scaleThreshold C_inv C₀).trans hr
  have hmcP_ne : ∀ u : Fin (paramK C₀ r), (primeSetP C₀ r i (u.1 + 1)).Nonempty :=
    fun u ↦ primeSetP_nonempty (r := r) hC₀ (by omega) hi1 (by omega)
  have hmcP_pos : ∀ u : Fin (paramK C₀ r), ∀ p ∈ primeSetP C₀ r i (u.1 + 1), 1 ≤ p :=
    fun _ _ hp ↦ (mem_primeSetP.mp hp).2.pos
  have hd_le : u₁.1 + 1 ≤ paramK C₀ r := u₁.2
  let f1 : Fin (u₁.1 + 1) → Finset ℕ := fun v ↦ primeSetP C₀ r i (v.1 + 1)
  let f2 : Fin (paramK C₀ r - (u₁.1 + 1)) → Finset ℕ :=
    fun w ↦ primeSetP C₀ r i (((u₁.1 + 1) + w.1) + 1)
  have hfp : iterLogAvg (fun u : Fin (paramK C₀ r) ↦ primeSetP C₀ r i (u.1 + 1))
      (fun ps ↦ logAvg (intervalIcc N) (fun n ↦
        indA ((b u₁ : ℤ) * (∏ v ∈ Finset.univ.filter (fun v ↦ v.1 ≤ u₁.1), (ps v : ℤ)) * n) *
        indA ((b u₂ : ℤ) * (∏ v ∈ Finset.univ.filter (fun v ↦ v.1 ≤ u₂.1), (ps v : ℤ)) * n))) =
      iterLogAvg f2 (fun ps₂ ↦ iterLogAvg f1 (fun ps₁ ↦ logAvg (intervalIcc N) (fun n ↦
        indA ((b u₁ : ℤ) * (∏ v : Fin (u₁.1 + 1), (ps₁ v : ℤ)) * (n : ℤ)) *
        indA ((b u₂ : ℤ) * (∏ w ∈ Finset.univ.filter (fun w : Fin (paramK C₀ r - (u₁.1 + 1)) ↦
          (u₁.1 + 1) + w.1 ≤ u₂.1), (ps₂ w : ℤ)) *
          (∏ v : Fin (u₁.1 + 1), (ps₁ v : ℤ)) * (n : ℤ))))) := by
    rw [iterLogAvg_take_drop hd_le, iterLogAvg_comm]
    refine iterLogAvg_congr fun ps₂ _ ↦ iterLogAvg_congr fun ps₁ _ ↦ ?_
    congr 1; ext n
    rw [prod_filter_le_take_drop u₁ ps₁ ps₂, prod_filter_le_split u₁ u₂ hu ps₁ ps₂]
    ring_nf
  have hfd : iterLogAvg (fun u : Fin (paramK C₀ r) ↦ primeSetP C₀ r i (u.1 + 1))
      (fun ps ↦ logAvg (intervalIcc N) (fun n ↦
        indA ((b u₁ : ℤ) * n) * indA ((b u₂ : ℤ) *
          (∏ u ∈ Finset.univ.filter (fun u ↦ u₁.1 < u.1 ∧ u.1 ≤ u₂.1), (ps u : ℤ)) * n))) =
      iterLogAvg f2 (fun ps₂ ↦ logAvg (intervalIcc N) (fun n ↦
        indA ((b u₁ : ℤ) * n) * indA ((b u₂ : ℤ) *
          (∏ w ∈ Finset.univ.filter (fun w : Fin (paramK C₀ r - (u₁.1 + 1)) ↦
            (u₁.1 + 1) + w.1 ≤ u₂.1), (ps₂ w : ℤ)) * n))) := by
    rw [iterLogAvg_take_drop hd_le, iterLogAvg_comm]
    refine iterLogAvg_congr fun ps₂ _ ↦ ?_
    have hconst : (fun ps₁ : Fin (u₁.1 + 1) → ℕ ↦ logAvg (intervalIcc N) (fun n ↦
        indA ((b u₁ : ℤ) * n) * indA ((b u₂ : ℤ) * (∏ u ∈ Finset.univ.filter
          (fun u : Fin (paramK C₀ r) ↦ u₁.1 < u.1 ∧ u.1 ≤ u₂.1),
          ((if hw : u.1 < u₁.1 + 1 then ps₁ ⟨u.1, hw⟩
            else ps₂ ⟨u.1 - (u₁.1 + 1), by omega⟩ : ℕ) : ℤ)) * n))) =
        fun _ ↦ logAvg (intervalIcc N) (fun n ↦ indA ((b u₁ : ℤ) * n) * indA ((b u₂ : ℤ) *
          (∏ w ∈ Finset.univ.filter (fun w : Fin (paramK C₀ r - (u₁.1 + 1)) ↦
            (u₁.1 + 1) + w.1 ≤ u₂.1), (ps₂ w : ℤ)) * n)) := by
      ext ps₁; congr 1; ext n; rw [prod_filter_Ioc_shift u₁ u₂ ps₁ ps₂]
    rw [hconst]
    exact iterLogAvg_const (fun v ↦ hmcP_ne ⟨v.1, by omega⟩) (fun v ↦ hmcP_pos ⟨v.1, by omega⟩) _
  rw [hfp, hfd, ← iterLogAvg_sub]
  refine norm_iterLogAvg_le f2 (fun w ↦ hmcP_pos ⟨(u₁.1 + 1) + w.1, by omega⟩) _ (by positivity)
    fun ps₂ _ ↦ ?_
  let Q₂ : ℤ := ∏ w ∈ Finset.univ.filter
    (fun w : Fin (paramK C₀ r - (u₁.1 + 1)) ↦ (u₁.1 + 1) + w.1 ≤ u₂.1), (ps₂ w : ℤ)
  let g : ℤ → ℂ := fun z ↦ indA ((b u₁ : ℤ) * z) * indA ((b u₂ : ℤ) * Q₂ * z)
  have hg : IsOneBounded g := (hindA.comp_mul _).mul (hindA.comp_mul _)
  have hell_p := elliot_apply_positivity_step hC₀ hr hi1 hit
    (by omega : u₁.1 + 1 ≤ paramK C₀ r) 1 g hg C_ell hC_ell hEll
  have hrew_g1 : logAvg (intervalIcc N)
      (fun n ↦ indA ((b u₁ : ℤ) * (n : ℤ)) * indA ((b u₂ : ℤ) * Q₂ * (n : ℤ))) =
      logAvg (intervalIcc N) (fun n ↦ g ((1 : ℕ) * (n : ℤ))) := by
    congr 1; ext n; dsimp [g]; simp
  have hrew_g2 : iterLogAvg f1 (fun ps₁ ↦ logAvg (intervalIcc N) (fun n ↦
      indA ((b u₁ : ℤ) * (∏ v : Fin (u₁.1 + 1), (ps₁ v : ℤ)) * (n : ℤ)) *
      indA ((b u₂ : ℤ) * Q₂ * (∏ v : Fin (u₁.1 + 1), (ps₁ v : ℤ)) * (n : ℤ)))) =
      iterLogAvg f1 (fun ps₁ ↦ logAvg (intervalIcc N) (fun n ↦
        g ((1 : ℕ) * (∏ v : Fin (u₁.1 + 1), (ps₁ v : ℤ)) * n))) := by
    congr 1; ext ps₁; congr 1; ext n; dsimp [g]; ring_nf
  rw [hrew_g1, hrew_g2, norm_sub_rev]
  simpa only [Nat.cast_one] using hell_p.trans herr_small

private lemma positivity_per_i {C_inv C₀ r K t i : ℕ} (hC₀ : 1 ≤ C₀)
    (hr : scaleThreshold C_inv C₀ ≤ r) (hK_eq : K = paramK C₀ r) (ht_eq : t = paramT C₀ r)
    (hi1 : 1 ≤ i) (hit : i ≤ t) (c : ℕ → Fin r) (ℓ : Fin r) (b : Fin K → ℕ)
    (hb_val : ∀ u : Fin K, 1 / (4 * (r : ℝ)) ≤
      (logAvg (intervalIcc (paramN0 r)) (fun n ↦
        posIndicator (fun m ↦ m ∈ intervalIcc (paramN0 r) ∧ c m = ℓ) ((b u : ℤ) * n))).re)
    (C_ell : ℝ) (hC_ell : 0 < C_ell)
    (hEll : ∀ {N m : ℕ} {P E : ℝ} {mcP : Fin m → Finset ℕ}, 2 ≤ N →
      (∀ u, (mcP u).Nonempty) → (∀ u, ∀ p ∈ mcP u, p.Prime ∧ (p : ℝ) ≤ P) →
      (∀ u, Real.log P / Real.log (N : ℝ) +
        (∑ p ∈ mcP u, ((p : ℝ)⁻¹)) ^ (-(1 / 2 : ℝ)) ≤ E) →
      ∀ {f : ℤ → ℂ}, IsOneBounded f →
        ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
            iterLogAvg mcP (fun ps ↦
              logAvg (intervalIcc N) (fun n ↦ f ((∏ u, (ps u : ℤ)) * n)))‖ ≤
          C_ell * (m : ℝ) * E)
    (herr_small : C_ell * (K : ℝ) *
      ((Real.log (paramN0 r : ℝ)) ^ (-(9 / 10 : ℝ)) + 2 * (r : ℝ) ^ (-(25 / 2 : ℝ))) ≤
      1 / (256 * (r : ℝ) ^ 2)) :
    let N := paramN0 r
    let indA : ℤ → ℂ := posIndicator (fun m ↦ m ∈ intervalIcc N ∧ c m = ℓ)
    let mcP : Fin K → Finset ℕ := fun u ↦ primeSetP C₀ r i (u.1 + 1)
    let S_lt := (Finset.univ : Finset (Fin K × Fin K)).filter (fun p ↦ p.1.1 + 1 < p.2.1)
    (2 : ℝ) ^ (-9 : ℤ) * (K : ℝ) ^ 2 / (r : ℝ) ^ 2 ≤
      (iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦
        ∑ p ∈ S_lt, indA ((b p.1 : ℤ) * (n : ℤ)) * indA ((b p.2 : ℤ) *
          (∏ u ∈ Finset.univ.filter (fun u : Fin K ↦ p.1.1 < u.1 ∧ u.1 ≤ p.2.1),
            (ps u : ℤ)) * (n : ℤ))))).re := by
  subst hK_eq ht_eq
  intro N indA mcP S_lt
  have hr100 : 100 ≤ r := (hundred_le_scaleThreshold C_inv C₀).trans hr
  have hmcP_ne : ∀ u, (mcP u).Nonempty :=
    fun u ↦ primeSetP_nonempty (r := r) hC₀ (by omega) hi1 (by omega)
  have hmcP_pos : ∀ u, ∀ p ∈ mcP u, 1 ≤ p := fun u p hp ↦ (mem_primeSetP.mp hp).2.pos
  have hN_ne : (intervalIcc N).Nonempty :=
    intervalIcc_nonempty_iff.mpr (by have := two_le_paramN0 (by omega : 1 ≤ r); omega)
  have hN_pos : ∀ n ∈ intervalIcc N, 1 ≤ n := fun _ hn ↦ (mem_intervalIcc.mp hn).1
  let indA_real : ℤ → ℝ :=
    fun z ↦ if 1 ≤ z ∧ (z.toNat ∈ intervalIcc N ∧ c z.toNat = ℓ) then 1 else 0
  have hindA_real : ∀ z : ℤ, indA z = (indA_real z : ℂ) := fun z ↦ by
    have hpos_def : ∀ (A : ℕ → Prop) [DecidablePred A] (z : ℤ),
        posIndicator A z = if 1 ≤ z ∧ A z.toNat then 1 else 0 := fun _ _ _ ↦ rfl
    dsimp [indA, indA_real]; rw [hpos_def]; split_ifs <;> simp
  have hsingle : ∀ u : Fin (paramK C₀ r), 1 / (8 * (r : ℝ)) ≤
      (iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦
        indA ((b u : ℤ) * (∏ v ∈ Finset.univ.filter (fun v : Fin (paramK C₀ r) ↦ v.1 ≤ u.1),
          (ps v : ℤ)) * (n : ℤ))))).re := by
    intro u
    have hfactor : iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦
        indA ((b u : ℤ) * (∏ v ∈ Finset.univ.filter (fun v : Fin (paramK C₀ r) ↦ v.1 ≤ u.1),
          (ps v : ℤ)) * (n : ℤ)))) =
        iterLogAvg (fun v : Fin (u.1 + 1) ↦ mcP ⟨v.1, by omega⟩) (fun qs ↦
          logAvg (intervalIcc N) (fun n ↦
            indA ((b u : ℤ) * (∏ v : Fin (u.1 + 1), (qs v : ℤ)) * (n : ℤ)))) := by
      have hrew : (fun ps : Fin (paramK C₀ r) → ℕ ↦ logAvg (intervalIcc N) (fun n ↦
          indA ((b u : ℤ) * (∏ v ∈ Finset.univ.filter (fun v : Fin (paramK C₀ r) ↦ v.1 ≤ u.1),
            (ps v : ℤ)) * (n : ℤ)))) =
          fun ps ↦ (fun qs : Fin (u.1 + 1) → ℕ ↦ logAvg (intervalIcc N) (fun n ↦
            indA ((b u : ℤ) * (∏ v : Fin (u.1 + 1), (qs v : ℤ)) * (n : ℤ))))
            (fun v : Fin (u.1 + 1) ↦ ps ⟨0 + v.1, by omega⟩) := by
        ext ps; congr 1; ext n; congr 2; congr 1
        refine (Finset.prod_bij (fun (v : Fin (u.1 + 1)) _ ↦ (⟨v.1, by omega⟩ : Fin (paramK C₀ r)))
          (fun v _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun _ _ _ _ h12 ↦ Fin.ext (Fin.mk.inj h12))
          (fun v hv ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact ⟨⟨v.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ by simp only [zero_add])).symm
      rw [hrew]
      have hsub := iterLogAvg_subinterval (K := paramK C₀ r) (a := 0) (d := u.1 + 1)
        (by omega : 0 + (u.1 + 1) ≤ paramK C₀ r) hmcP_ne hmcP_pos
        (fun qs : Fin (u.1 + 1) → ℕ ↦ logAvg (intervalIcc N) (fun n ↦
          indA ((b u : ℤ) * (∏ v : Fin (u.1 + 1), (qs v : ℤ)) * (n : ℤ))))
      simpa only [zero_add] using hsub
    rw [hfactor]
    have hell_u := elliot_apply_positivity_step hC₀ hr hi1 hit
      (by omega : u.1 + 1 ≤ paramK C₀ r)
      (b u) indA (isNonnegOneBounded_posIndicator _).isOneBounded C_ell hC_ell hEll
    have hdiff_re : |(logAvg (intervalIcc N) (fun n ↦ indA ((b u : ℤ) * n))).re -
        (iterLogAvg (fun v : Fin (u.1 + 1) ↦ mcP ⟨v.1, by omega⟩) (fun qs ↦
          logAvg (intervalIcc N) (fun n ↦
            indA ((b u : ℤ) * (∏ v : Fin (u.1 + 1), (qs v : ℤ)) * (n : ℤ))))).re| ≤
        1 / (256 * (r : ℝ) ^ 2) := by
      have h1 := Complex.abs_re_le_norm (logAvg (intervalIcc N) (fun n ↦ indA ((b u : ℤ) * n)) -
        iterLogAvg (fun v : Fin (u.1 + 1) ↦ mcP ⟨v.1, by omega⟩) (fun qs ↦
          logAvg (intervalIcc N) (fun n ↦
            indA ((b u : ℤ) * (∏ v : Fin (u.1 + 1), (qs v : ℤ)) * (n : ℤ)))))
      rw [Complex.sub_re] at h1; exact h1.trans (hell_u.trans herr_small)
    have h8r : 1 / (256 * (r : ℝ) ^ 2) ≤ 1 / (8 * (r : ℝ)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      nlinarith
    rw [abs_le] at hdiff_re
    have hbu := hb_val u
    have heq_bu : (logAvg (intervalIcc N) (fun n ↦ indA ((b u : ℤ) * (n : ℤ)))).re =
        (logAvg (intervalIcc (paramN0 r)) (fun n ↦
          posIndicator (fun m ↦ m ∈ intervalIcc (paramN0 r) ∧ c m = ℓ) ((b u : ℤ) * n))).re := rfl
    have h48 : 1 / (8 * (r : ℝ)) + 1 / (8 * (r : ℝ)) = 1 / (4 * (r : ℝ)) := by ring
    linarith [hdiff_re.2, hbu, heq_bu, h8r, h48]
  let G : (Fin (paramK C₀ r) → ℕ) → ℕ → ℝ := fun ps n ↦
    ∑ u : Fin (paramK C₀ r), indA_real ((b u : ℤ) *
      (∏ v ∈ Finset.univ.filter (fun v : Fin (paramK C₀ r) ↦ v.1 ≤ u.1), (ps v : ℤ)) * (n : ℤ))
  have hsum_single : (paramK C₀ r : ℝ) / (8 * (r : ℝ)) ≤
      (iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ (G ps n : ℂ)))).re := by
    have hrew : (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ (G ps n : ℂ))) =
        fun ps ↦ ∑ u : Fin (paramK C₀ r), logAvg (intervalIcc N) (fun n ↦
          indA ((b u : ℤ) * (∏ v ∈ Finset.univ.filter (fun v : Fin (paramK C₀ r) ↦ v.1 ≤ u.1),
            (ps v : ℤ)) * (n : ℤ))) := by
      ext ps; rw [← logAvg_sum]; congr 1; ext n; simp only [G, Complex.ofReal_sum, hindA_real]
    rw [hrew, iterLogAvg_sum, Complex.re_sum]
    calc (paramK C₀ r : ℝ) / (8 * (r : ℝ))
        = ∑ _u : Fin (paramK C₀ r), (1 / (8 * (r : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun u _ ↦ hsingle u
  have hcs_ge : (2 : ℝ) ^ (-6 : ℤ) * (paramK C₀ r : ℝ) ^ 2 / (r : ℝ) ^ 2 ≤
      (iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ (((G ps n) ^ 2 : ℝ) : ℂ)))).re := by
    have hsq_eq : (2 : ℝ) ^ (-6 : ℤ) * (paramK C₀ r : ℝ) ^ 2 / (r : ℝ) ^ 2 =
        ((paramK C₀ r : ℝ) / (8 * (r : ℝ))) ^ 2 := by norm_num [div_pow, mul_pow]; ring
    exact hsq_eq.symm ▸ (pow_le_pow_left₀ (by positivity) hsum_single 2).trans
      (sq_re_iterLogAvg_logAvg_le hmcP_ne hmcP_pos hN_ne hN_pos G)
  let T_pair : Fin (paramK C₀ r) → Fin (paramK C₀ r) → (Fin (paramK C₀ r) → ℕ) → ℕ → ℂ :=
    fun u₁ u₂ ps n ↦
      indA ((b u₁ : ℤ) * (∏ v ∈ Finset.univ.filter (fun v : Fin (paramK C₀ r) ↦ v.1 ≤ u₁.1),
        (ps v : ℤ)) * (n : ℤ)) *
      indA ((b u₂ : ℤ) * (∏ v ∈ Finset.univ.filter (fun v : Fin (paramK C₀ r) ↦ v.1 ≤ u₂.1),
        (ps v : ℤ)) * (n : ℤ))
  let S_all : Finset (Fin (paramK C₀ r) × Fin (paramK C₀ r)) := Finset.univ
  let S_gt := S_all.filter (fun p ↦ p.2.1 + 1 < p.1.1)
  let S_near := S_all.filter (fun p ↦ ¬ (p.1.1 + 1 < p.2.1) ∧ ¬ (p.2.1 + 1 < p.1.1))
  have hG_pair_decomp : ∀ ps n, (((G ps n) ^ 2 : ℝ) : ℂ) =
      (∑ p ∈ S_lt, 2 * T_pair p.1 p.2 ps n) + ∑ p ∈ S_near, T_pair p.1 p.2 ps n := by
    intro ps n
    have hsq : (((G ps n) ^ 2 : ℝ) : ℂ) = (∑ u, indA ((b u : ℤ) * (∏ v ∈ Finset.univ.filter
        (fun v : Fin (paramK C₀ r) ↦ v.1 ≤ u.1), (ps v : ℤ)) * (n : ℤ))) *
        (∑ u, indA ((b u : ℤ) * (∏ v ∈ Finset.univ.filter
        (fun v : Fin (paramK C₀ r) ↦ v.1 ≤ u.1), (ps v : ℤ)) * (n : ℤ))) := by
      rw [sq]; push_cast; simp only [G, Complex.ofReal_sum, hindA_real]
    rw [hsq, Finset.sum_mul_sum, ← Finset.sum_product']
    have hpart : S_all = S_lt ∪ (S_gt ∪ S_near) := by
      ext p; simp only [S_all, S_lt, S_gt, S_near, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; tauto
    have hdisj1 : Disjoint S_lt (S_gt ∪ S_near) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [S_lt, S_gt, S_near, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hdisj2 : Disjoint S_gt S_near := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [S_gt, S_near, Finset.mem_filter] at h1 h2; omega
    have hS_eq : ∑ p ∈ S_gt, T_pair p.1 p.2 ps n = ∑ p ∈ S_lt, T_pair p.1 p.2 ps n :=
      Finset.sum_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ by
          simp only [S_gt, S_lt, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp ↦ ⟨(p.2, p.1), by
          simp only [S_gt, S_lt, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp, rfl⟩)
        (fun p _ ↦ mul_comm _ _)
    calc ∑ p ∈ (Finset.univ : Finset (Fin (paramK C₀ r))) ×ˢ
            (Finset.univ : Finset (Fin (paramK C₀ r))), T_pair p.1 p.2 ps n
        = ∑ p ∈ S_all, T_pair p.1 p.2 ps n := by congr 1
      _ = ∑ p ∈ S_lt, T_pair p.1 p.2 ps n +
            (∑ p ∈ S_gt, T_pair p.1 p.2 ps n + ∑ p ∈ S_near, T_pair p.1 p.2 ps n) := by
          rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
      _ = (∑ p ∈ S_lt, 2 * T_pair p.1 p.2 ps n) + ∑ p ∈ S_near, T_pair p.1 p.2 ps n := by
          rw [hS_eq]; simp_rw [two_mul, Finset.sum_add_distrib]; ring
  have hnear_card : S_near.card ≤ 3 * paramK C₀ r := by
    have hsub : S_near ⊆ (Finset.univ : Finset (Fin (paramK C₀ r))).biUnion (fun u ↦
        (Finset.univ : Finset (Fin (paramK C₀ r))).filter (fun v ↦ v.1 ≤ u.1 + 1 ∧ u.1 ≤ v.1 + 1)
          |>.map ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩) := by
      intro ⟨u, v⟩ hp; simp only [S_near, S_all, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_map] at hp ⊢; exact ⟨u, ⟨v, by omega, rfl⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ u : Fin (paramK C₀ r), (((Finset.univ : Finset (Fin (paramK C₀ r))).filter
          (fun v ↦ v.1 ≤ u.1 + 1 ∧ u.1 ≤ v.1 + 1)).map _).card
        ≤ ∑ _u : Fin (paramK C₀ r), 3 := by
          refine Finset.sum_le_sum fun u _ ↦ ?_; rw [Finset.card_map]
          have hsub3 : ((Finset.univ : Finset (Fin (paramK C₀ r))).filter
              (fun v ↦ v.1 ≤ u.1 + 1 ∧ u.1 ≤ v.1 + 1)).image Fin.val ⊆
              Finset.Icc (u.1 - 1) (u.1 + 1) := by
            intro m hm; rcases Finset.mem_image.mp hm with ⟨v, hv, rfl⟩
            rw [Finset.mem_filter] at hv; rw [Finset.mem_Icc]; omega
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          exact (Finset.card_le_card hsub3).trans (by rw [Nat.card_Icc]; omega)
      _ = 3 * paramK C₀ r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hnear_bd : (iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦
      ∑ p ∈ S_near, T_pair p.1 p.2 ps n))).re ≤ 3 * (paramK C₀ r : ℝ) := by
    refine (Complex.re_le_norm _).trans
      (norm_iterLogAvg_le mcP hmcP_pos _ (by positivity) fun ps _ ↦ ?_)
    refine norm_logAvg_le (intervalIcc N) hN_pos _ (by positivity) fun n _ ↦
      (norm_sum_le _ _).trans ?_
    have hT1 : ∀ p : Fin (paramK C₀ r) × Fin (paramK C₀ r), ‖T_pair p.1 p.2 ps n‖ ≤ (1 : ℝ) :=
      fun p ↦ by
        have h1 :=
          (isNonnegOneBounded_posIndicator (fun m ↦ m ∈ intervalIcc N ∧ c m = ℓ)).isOneBounded
        dsimp [T_pair]; rw [norm_mul]
        calc ‖indA _‖ * ‖indA _‖ ≤ 1 * 1 := mul_le_mul (h1 _) (h1 _) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    calc ∑ p ∈ S_near, ‖T_pair p.1 p.2 ps n‖
        ≤ ∑ _p ∈ S_near, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦ hT1 p
      _ = (S_near.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 3 * (paramK C₀ r : ℝ) := by exact_mod_cast hnear_card
  have h3K_le :
      3 * (paramK C₀ r : ℝ) ≤ (2 : ℝ) ^ (-7 : ℤ) * (paramK C₀ r : ℝ) ^ 2 / (r : ℝ) ^ 2 := by
    have hr100_r : (100 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr100
    have hC₀1 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
    have hr8 : (paramK C₀ r : ℝ) = (C₀ : ℝ) * (r : ℝ) ^ 8 := by rw [paramK_def]; push_cast; rfl
    have h384 : (384 : ℝ) ≤ (r : ℝ) ^ 6 :=
      (by norm_num : (384 : ℝ) ≤ (100 : ℝ) ^ 6).trans (pow_le_pow_left₀ (by norm_num) hr100_r 6)
    have hr_pow : 3 * 128 * (r : ℝ) ^ 2 ≤ (paramK C₀ r : ℝ) := by
      nlinarith [sq_nonneg (r : ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 8,
        show (r : ℝ) ^ 8 = (r : ℝ) ^ 6 * (r : ℝ) ^ 2 by ring]
    rw [le_div_iff₀ (by positivity)]
    calc 3 * (paramK C₀ r : ℝ) * (r : ℝ) ^ 2
        = (2 : ℝ) ^ (-7 : ℤ) * ((3 * 128 * (r : ℝ) ^ 2) * (paramK C₀ r : ℝ)) := by norm_num; ring
      _ ≤ (2 : ℝ) ^ (-7 : ℤ) * ((paramK C₀ r : ℝ) * (paramK C₀ r : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ (-7 : ℤ) * (paramK C₀ r : ℝ) ^ 2 := by ring
  have hsum_lt_ge : (2 : ℝ) ^ (-8 : ℤ) * (paramK C₀ r : ℝ) ^ 2 / (r : ℝ) ^ 2 ≤
      (iterLogAvg mcP
        (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ ∑ p ∈ S_lt, T_pair p.1 p.2 ps n))).re := by
    have hfn : (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ (((G ps n) ^ 2 : ℝ) : ℂ))) =
        fun ps ↦ (((2 : ℝ) : ℂ) * logAvg (intervalIcc N) (fun n ↦ ∑ p ∈ S_lt, T_pair p.1 p.2 ps n) +
          logAvg (intervalIcc N) (fun n ↦ ∑ p ∈ S_near, T_pair p.1 p.2 ps n)) := by
      ext ps; simp_rw [hG_pair_decomp, logAvg_add, ← Finset.mul_sum, logAvg_const_mul]; norm_num
    have hsplit_re :
        (iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ (((G ps n) ^ 2 : ℝ) : ℂ)))).re =
        2 * (iterLogAvg mcP
          (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ ∑ p ∈ S_lt, T_pair p.1 p.2 ps n))).re +
        (iterLogAvg mcP
          (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ ∑ p ∈ S_near, T_pair p.1 p.2 ps n))).re := by
      rw [hfn, iterLogAvg_add, iterLogAvg_const_mul, Complex.add_re, Complex.re_ofReal_mul]
    linarith [hcs_ge, hnear_bd, h3K_le, hsplit_re,
      show (2 : ℝ) ^ (-6 : ℤ) * (paramK C₀ r : ℝ) ^ 2 / (r : ℝ) ^ 2 -
          (2 : ℝ) ^ (-7 : ℤ) * (paramK C₀ r : ℝ) ^ 2 / (r : ℝ) ^ 2 =
          2 * ((2 : ℝ) ^ (-8 : ℤ) * (paramK C₀ r : ℝ) ^ 2 / (r : ℝ) ^ 2) by norm_num; ring]
  let T_dec : Fin (paramK C₀ r) → Fin (paramK C₀ r) → (Fin (paramK C₀ r) → ℕ) → ℕ → ℂ :=
    fun u₁ u₂ ps n ↦ indA ((b u₁ : ℤ) * (n : ℤ)) * indA ((b u₂ : ℤ) *
      (∏ u ∈ Finset.univ.filter (fun u : Fin (paramK C₀ r) ↦ u₁.1 < u.1 ∧ u.1 ≤ u₂.1),
        (ps u : ℤ)) * (n : ℤ))
  have hdec_pair : ∀ p ∈ S_lt,
      ‖iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ T_pair p.1 p.2 ps n)) -
        iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ T_dec p.1 p.2 ps n))‖ ≤
        1 / (256 * (r : ℝ) ^ 2) := by
    intro ⟨u₁, u₂⟩ hp; simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact decouple_pair_norm_le hC₀ hr hi1 hit mcP rfl indA
      (isNonnegOneBounded_posIndicator _).isOneBounded b u₁ u₂ (by omega)
      C_ell hC_ell hEll herr_small
  have hdiff_sum :
      (iterLogAvg mcP
        (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ ∑ p ∈ S_lt, T_pair p.1 p.2 ps n))).re -
      (iterLogAvg mcP
        (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ ∑ p ∈ S_lt, T_dec p.1 p.2 ps n))).re ≤
      (2 : ℝ) ^ (-9 : ℤ) * (paramK C₀ r : ℝ) ^ 2 / (r : ℝ) ^ 2 := by
    have hswap : ∀ T : Fin (paramK C₀ r) → Fin (paramK C₀ r) → (Fin (paramK C₀ r) → ℕ) → ℕ → ℂ,
        iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ ∑ p ∈ S_lt, T p.1 p.2 ps n)) =
        ∑ p ∈ S_lt, iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ T p.1 p.2 ps n)) :=
      fun T ↦ by
        have h1 : (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ ∑ p ∈ S_lt, T p.1 p.2 ps n)) =
            fun ps ↦ ∑ p ∈ S_lt, logAvg (intervalIcc N) (fun n ↦ T p.1 p.2 ps n) := by
          ext ps; exact logAvg_sum S_lt (intervalIcc N) (fun p n ↦ T p.1 p.2 ps n)
        rw [h1, iterLogAvg_sum]
    rw [hswap T_pair, hswap T_dec, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    have hsum_le : ∑ p ∈ S_lt,
        ((iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ T_pair p.1 p.2 ps n))).re -
        (iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ T_dec p.1 p.2 ps n))).re) ≤
        ∑ _p ∈ S_lt, (1 / (256 * (r : ℝ) ^ 2)) := Finset.sum_le_sum fun p hp ↦ by
      have h1 := Complex.re_le_norm
        (iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ T_pair p.1 p.2 ps n)) -
        iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦ T_dec p.1 p.2 ps n)))
      rw [Complex.sub_re] at h1; exact h1.trans (hdec_pair p hp)
    have hcard_lt : (S_lt.card : ℝ) ≤ (paramK C₀ r : ℝ) ^ 2 / 2 := by
      have hdisj : Disjoint S_lt S_gt := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [S_lt, S_gt, Finset.mem_filter] at h1 h2; omega
      have heq_card : S_gt.card = S_lt.card := Finset.card_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ by
          simp only [S_gt, S_lt, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp ↦ ⟨(p.2, p.1), by
          simp only [S_gt, S_lt, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp, rfl⟩)
      have hle2 : 2 * S_lt.card ≤ (paramK C₀ r) ^ 2 := by
        calc 2 * S_lt.card = S_lt.card + S_gt.card := by omega
          _ = (S_lt ∪ S_gt).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (Finset.univ : Finset (Fin (paramK C₀ r) × Fin (paramK C₀ r))).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = (paramK C₀ r) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
      have hle2_r : 2 * (S_lt.card : ℝ) ≤ (paramK C₀ r : ℝ) ^ 2 := by exact_mod_cast hle2
      linarith
    refine hsum_le.trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
    calc (S_lt.card : ℝ) * (1 / (256 * (r : ℝ) ^ 2))
        ≤ ((paramK C₀ r : ℝ) ^ 2 / 2) * (1 / (256 * (r : ℝ) ^ 2)) := by gcongr
      _ = (2 : ℝ) ^ (-9 : ℤ) * (paramK C₀ r : ℝ) ^ 2 / (r : ℝ) ^ 2 := by norm_num; ring
  linarith [hsum_lt_ge, hdiff_sum, show (2 : ℝ) ^ (-8 : ℤ) * (paramK C₀ r : ℝ) ^ 2 / (r : ℝ) ^ 2 -
    (2 : ℝ) ^ (-9 : ℤ) * (paramK C₀ r : ℝ) ^ 2 / (r : ℝ) ^ 2 =
    (2 : ℝ) ^ (-9 : ℤ) * (paramK C₀ r : ℝ) ^ 2 / (r : ℝ) ^ 2 by norm_num; ring]

private lemma hb_fourth_le_paramN0 {C_inv C₀ r m : ℕ} (hC_inv : 1 ≤ C_inv) (hC₀ : 1 ≤ C₀)
    (hr : scaleThreshold C_inv C₀ ≤ r) (hm : m ∈ intervalIcc (paramT C₀ r)) :
    ((paramV C_inv r) ^ (4 ^ m)) ^ 4 ≤ paramN0 r := by
  rw [mem_intervalIcc] at hm
  have hr100 : 100 ≤ r := (hundred_le_scaleThreshold C_inv C₀).trans hr
  have hK_ge1 : 1 ≤ paramK C₀ r := by rw [paramK_def]; exact Nat.mul_pos hC₀ (by positivity)
  have ht_pos : 1 ≤ paramT C₀ r := by rw [paramT_def]; exact Nat.pow_pos hK_ge1
  have h1 := scaleH_top_lt_exp_log_rpow (C_inv := C_inv) hC₀ hr
  have h2 := paramV_pow_lt_scaleH_one_zero hC_inv hC₀ hr
  have h3 : scaleH C₀ r 1 0 ≤ scaleH C₀ r (paramT C₀ r) (2 * paramK C₀ r) := by
    have hmono_i : scaleH C₀ r 1 (2 * paramK C₀ r) ≤
        scaleH C₀ r (paramT C₀ r) (2 * paramK C₀ r) := by
      rw [scaleH_def, scaleH_def]
      refine Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ?_))
      have : (1 : ℝ) ≤ (paramT C₀ r : ℝ) := by exact_mod_cast ht_pos
      gcongr
    exact (scaleH_strictMono_right (by omega) (by omega)).le.trans hmono_i
  have hV_lt : ((paramV C_inv r ^ (4 ^ paramT C₀ r) : ℕ) : ℝ) <
      Real.exp ((Real.log (paramN0 r : ℝ)) ^ (1 / 10 : ℝ)) :=
    (by exact_mod_cast (h2.trans_le h3) :
      ((paramV C_inv r ^ (4 ^ paramT C₀ r) : ℕ) : ℝ) <
        (scaleH C₀ r (paramT C₀ r) (2 * paramK C₀ r) : ℝ)).trans h1
  have hlog_ge : (16 : ℝ) ≤ Real.log (paramN0 r : ℝ) := by
    have : (100 : ℝ) ≤ (r : ℝ) ^ 50 := (by exact_mod_cast hr100 : (100 : ℝ) ≤ r).trans
      (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ r)) (by norm_num))
    have hexp16 : (16 : ℝ) ≤ Real.exp ((r : ℝ) ^ 50) := by
      linarith [Real.add_one_lt_exp (by positivity : (r : ℝ) ^ 50 ≠ 0)]
    exact hexp16.trans (exp_pow_fifty_le_log_paramN0 (by omega : 1 ≤ r))
  have h4_le : 4 * (Real.log (paramN0 r : ℝ)) ^ (1 / 10 : ℝ) ≤ Real.log (paramN0 r : ℝ) := by
    have h4_le_16 : (4 : ℝ) ≤ (16 : ℝ) ^ (9 / 10 : ℝ) := by
      have := Real.rpow_le_rpow (by norm_num)
        (by norm_num : (4 : ℝ) ^ (10 : ℝ) ≤ (16 : ℝ) ^ (9 : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at this
      norm_num at this; exact this
    have h10 := h4_le_16.trans (Real.rpow_le_rpow (by norm_num) hlog_ge (by norm_num))
    calc 4 * (Real.log (paramN0 r : ℝ)) ^ (1 / 10 : ℝ)
        ≤ (Real.log (paramN0 r : ℝ)) ^ (9 / 10 : ℝ) *
            (Real.log (paramN0 r : ℝ)) ^ (1 / 10 : ℝ) := by gcongr
      _ = Real.log (paramN0 r : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
  have hN0_pos : (0 : ℝ) < (paramN0 r : ℝ) := by
    exact_mod_cast (by have := two_le_paramN0 (by omega : 1 ≤ r); omega : 0 < paramN0 r)
  have hexp4 : Real.exp (4 * (Real.log (paramN0 r : ℝ)) ^ (1 / 10 : ℝ)) ≤ (paramN0 r : ℝ) :=
    (Real.exp_le_exp.mpr h4_le).trans_eq (Real.exp_log hN0_pos)
  have hV_le : (paramV C_inv r) ^ (4 ^ m) ≤ (paramV C_inv r) ^ (4 ^ paramT C₀ r) :=
    Nat.pow_le_pow_right (paramV_pos C_inv r) (Nat.pow_le_pow_right (by norm_num) hm.2)
  have hpow4 : (((paramV C_inv r ^ (4 ^ m) : ℕ) ^ 4 : ℕ) : ℝ) ≤ (paramN0 r : ℝ) := by
    calc _ = ((paramV C_inv r ^ (4 ^ m) : ℕ) : ℝ) ^ 4 := by push_cast; ring
      _ ≤ ((paramV C_inv r ^ (4 ^ paramT C₀ r) : ℕ) : ℝ) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hV_le) 4
      _ ≤ (Real.exp ((Real.log (paramN0 r : ℝ)) ^ (1 / 10 : ℝ))) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hV_lt.le 4
      _ = Real.exp (4 * (Real.log (paramN0 r : ℝ)) ^ (1 / 10 : ℝ)) := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ (paramN0 r : ℝ) := hexp4
  exact_mod_cast hpow4

private lemma err_small_of_threshold {C_inv C₀ r : ℕ} (hr_st : scaleThreshold C_inv C₀ ≤ r)
    {C_ell : ℝ} (hC_ell : 0 < C_ell) (hr_ge_ell : 64 * C_ell * (C₀ : ℝ) ≤ (r : ℝ)) :
    C_ell * (paramK C₀ r : ℝ) *
      ((Real.log (paramN0 r : ℝ)) ^ (-(9 / 10 : ℝ)) + 2 * (r : ℝ) ^ (-(25 / 2 : ℝ))) ≤
      1 / (256 * (r : ℝ) ^ 2) := by
  have hr100 : 100 ≤ r := (hundred_le_scaleThreshold C_inv C₀).trans hr_st
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hexp := exp_pow_fifty_le_log_paramN0 (by omega : 1 ≤ r)
  have hr50 : (r : ℝ) ^ 20 ≤ Real.exp ((r : ℝ) ^ 50) := by
    have := Real.add_one_le_exp ((r : ℝ) ^ 50)
    have := pow_le_pow_right₀ hr1 (by norm_num : 20 ≤ 50); linarith
  have h18_le : (r : ℝ) ^ 18 ≤ (Real.log (paramN0 r : ℝ)) ^ (9 / 10 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) (hr50.trans hexp) (by norm_num : (0 : ℝ) ≤ 9 / 10)
    have h2 : ((r : ℝ) ^ 20) ^ (9 / 10 : ℝ) = (r : ℝ) ^ 18 := by
      rw [← Real.rpow_natCast (r : ℝ) 20, ← Real.rpow_mul (Nat.cast_nonneg r)]; norm_num
    linarith
  have hlogN_ge : (r : ℝ) ^ 15 ≤ (Real.log (paramN0 r : ℝ)) ^ (9 / 10 : ℝ) :=
    (pow_le_pow_right₀ hr1 (by norm_num : 15 ≤ 18)).trans h18_le
  have hinv_log : (Real.log (paramN0 r : ℝ)) ^ (-(9 / 10 : ℝ)) ≤ (r : ℝ) ^ (-15 : ℤ) := by
    calc (Real.log (paramN0 r : ℝ)) ^ (-(9 / 10 : ℝ))
        = ((Real.log (paramN0 r : ℝ)) ^ (9 / 10 : ℝ))⁻¹ :=
          Real.rpow_neg (by linarith [Real.exp_pos ((r : ℝ) ^ 50)]) _
      _ ≤ ((r : ℝ) ^ 15)⁻¹ := inv_anti₀ (by positivity) hlogN_ge
      _ = (r : ℝ) ^ (-15 : ℤ) := (zpow_neg (r : ℝ) 15).symm
  have hr15_le_125 : (r : ℝ) ^ (-15 : ℤ) ≤ (r : ℝ) ^ (-(25 / 2 : ℝ)) := by
    rw [← Real.rpow_intCast (r : ℝ) (-15)]; exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have hr_half_le : (r : ℝ) ^ (-(25 / 2 : ℝ)) ≤ (r : ℝ) ^ (-12 : ℤ) := by
    rw [← Real.rpow_intCast (r : ℝ) (-12)]; exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have hK_eq : (paramK C₀ r : ℝ) = (C₀ : ℝ) * (r : ℝ) ^ 8 := by rw [paramK_def]; push_cast; rfl
  have hpow_id : (r : ℝ) ^ 8 * (r : ℝ) ^ (-12 : ℤ) = ((r : ℝ) ^ 2 * (r : ℝ) * (r : ℝ))⁻¹ := by
    rw [← zpow_natCast (r : ℝ) 8, ← zpow_add₀ hr_pos.ne']; norm_num [zpow_neg, zpow_ofNat]; ring
  have hr100_r : (100 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr100
  have h3C : 3 * C_ell * (C₀ : ℝ) ≤ (r : ℝ) / 16 := by linarith [hr_ge_ell, hC_ell]
  have hinv : ((r : ℝ) ^ 2 * (r : ℝ) * (r : ℝ))⁻¹ ≤ ((r : ℝ) ^ 2 * 100 * (r : ℝ))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_; have hsq : 0 ≤ (r : ℝ) ^ 2 * (r : ℝ) := by positivity
    calc (r : ℝ) ^ 2 * 100 * (r : ℝ) = ((r : ℝ) ^ 2 * (r : ℝ)) * 100 := by ring
      _ ≤ ((r : ℝ) ^ 2 * (r : ℝ)) * (r : ℝ) := mul_le_mul_of_nonneg_left hr100_r hsq
      _ = (r : ℝ) ^ 2 * (r : ℝ) * (r : ℝ) := by ring
  have hCK_mul :
      C_ell * (paramK C₀ r : ℝ) * (3 * (r : ℝ) ^ (-12 : ℤ)) ≤ 1 / (256 * (r : ℝ) ^ 2) := by
    calc C_ell * (paramK C₀ r : ℝ) * (3 * (r : ℝ) ^ (-12 : ℤ))
        = (3 * C_ell * (C₀ : ℝ)) * ((r : ℝ) ^ 8 * (r : ℝ) ^ (-12 : ℤ)) := by rw [hK_eq]; ring
      _ = (3 * C_ell * (C₀ : ℝ)) * ((r : ℝ) ^ 2 * (r : ℝ) * (r : ℝ))⁻¹ := by rw [hpow_id]
      _ ≤ ((r : ℝ) / 16) * ((r : ℝ) ^ 2 * 100 * (r : ℝ))⁻¹ :=
          mul_le_mul h3C hinv (by positivity) (by positivity)
      _ = 1 / (1600 * (r : ℝ) ^ 2) := by field_simp; ring
      _ ≤ 1 / (256 * (r : ℝ) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (r : ℝ)])
  exact (mul_le_mul_of_nonneg_left
    (by linarith : _ ≤ 3 * (r : ℝ) ^ (-12 : ℤ)) (by positivity)).trans hCK_mul

private lemma pigeonhole_jPrime_of_per_i {K : ℕ} (hK4 : 4 ≤ K) {mcP : Fin K → Finset ℕ}
    {N : ℕ} (indA : ℤ → ℂ) (b : ℕ → ℕ) {r : ℕ}
    (hpi : (2 : ℝ) ^ (-9 : ℤ) * (K : ℝ) ^ 2 / (r : ℝ) ^ 2 ≤
      (iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦
        ∑ p ∈ (Finset.univ : Finset (Fin K × Fin K)).filter (fun p ↦ p.1.1 + 1 < p.2.1),
          indA ((b (p.1.1 + 1) : ℤ) * (n : ℤ)) * indA ((b (p.2.1 + 1) : ℤ) *
            (∏ u ∈ Finset.univ.filter (fun u : Fin K ↦ p.1.1 < u.1 ∧ u.1 ≤ p.2.1),
              (ps u : ℤ)) * (n : ℤ))))).re) :
    ∃ j' ∈ Finset.Icc 1 (K - 2),
      (2 : ℝ) ^ (-9 : ℤ) * (K : ℝ) / (r : ℝ) ^ 2 ≤
        (iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦
          ∑ j ∈ Finset.Icc (j' + 2) K,
            indA ((b j' : ℤ) * (n : ℤ)) * indA ((b j : ℤ) *
              (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
                  (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)) * (n : ℤ))))).re := by
  let S_lt := (Finset.univ : Finset (Fin K × Fin K)).filter (fun p ↦ p.1.1 + 1 < p.2.1)
  let S_idx := (Finset.Icc 1 (K - 2)).sigma (fun j' ↦ Finset.Icc (j' + 2) K)
  let g_idx : (j' : ℕ) × ℕ → (Fin K → ℕ) → ℕ → ℂ := fun q ps n ↦
    indA ((b q.1 : ℤ) * (n : ℤ)) * indA ((b q.2 : ℤ) *
      (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
        (fun u ↦ q.1 < u.1 + 1 ∧ u.1 + 1 ≤ q.2), (ps u : ℤ)) * (n : ℤ))
  have hreidx : ∀ (ps : Fin K → ℕ) (n : ℕ),
      (∑ p ∈ S_lt, indA ((b (p.1.1 + 1) : ℤ) * (n : ℤ)) * indA ((b (p.2.1 + 1) : ℤ) *
        (∏ u ∈ Finset.univ.filter (fun u : Fin K ↦ p.1.1 < u.1 ∧ u.1 ≤ p.2.1),
          (ps u : ℤ)) * (n : ℤ))) = ∑ q ∈ S_idx, g_idx q ps n := fun ps n ↦ by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1.1 + 1, p.2.1 + 1⟩)
      (fun p hp ↦ by
        simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [S_idx, Finset.mem_sigma, Finset.mem_Icc]; omega)
      (fun p₁ hp₁ p₂ hp₂ h12 ↦ by
        simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have hfst : p₁.1.1 + 1 = p₂.1.1 + 1 := (Sigma.ext_iff.mp h12).1
        have hsnd : HEq (p₁.2.1 + 1) (p₂.2.1 + 1) := (Sigma.ext_iff.mp h12).2
        rw [heq_eq_eq] at hsnd; ext <;> [omega; omega])
      (fun q hq ↦ by
        simp only [S_idx, Finset.mem_sigma, Finset.mem_Icc] at hq
        refine ⟨(⟨q.1 - 1, by omega⟩, ⟨q.2 - 1, by omega⟩), ?_, ?_⟩
        · simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega)))
      (fun p hp ↦ by
        simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        dsimp only [g_idx]; congr 4)
  let Φ : ℕ → ℝ := fun j' ↦
    (iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦
      ∑ j ∈ Finset.Icc (j' + 2) K, g_idx ⟨j', j⟩ ps n))).re
  have hsum_eq : ∑ j' ∈ Finset.Icc 1 (K - 2), Φ j' =
      (iterLogAvg mcP (fun ps ↦
        logAvg (intervalIcc N) (fun n ↦ ∑ q ∈ S_idx, g_idx q ps n))).re := by
    have h1 : (fun ps : Fin K → ℕ ↦ logAvg (intervalIcc N) (fun n ↦ ∑ q ∈ S_idx, g_idx q ps n)) =
        fun ps ↦ ∑ j' ∈ Finset.Icc 1 (K - 2), logAvg (intervalIcc N) (fun n ↦
          ∑ j ∈ Finset.Icc (j' + 2) K, g_idx ⟨j', j⟩ ps n) := by
      ext ps
      have hs : (fun n : ℕ ↦ ∑ q ∈ S_idx, g_idx q ps n) =
          fun n ↦ ∑ j' ∈ Finset.Icc 1 (K - 2),
            ∑ j ∈ Finset.Icc (j' + 2) K, g_idx ⟨j', j⟩ ps n := by
        ext n
        exact (Finset.sum_sigma' (Finset.Icc 1 (K - 2)) (fun j' ↦ Finset.Icc (j' + 2) K)
          (fun j' j ↦ g_idx ⟨j', j⟩ ps n)).symm
      rw [hs, logAvg_sum]
    rw [h1, iterLogAvg_sum, Complex.re_sum]
  have hrew_pi : (iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦
      ∑ q ∈ S_idx, g_idx q ps n))).re =
      (iterLogAvg mcP (fun ps ↦ logAvg (intervalIcc N) (fun n ↦
        ∑ p ∈ S_lt, indA ((b (p.1.1 + 1) : ℤ) * (n : ℤ)) * indA ((b (p.2.1 + 1) : ℤ) *
          (∏ u ∈ Finset.univ.filter (fun u : Fin K ↦ p.1.1 < u.1 ∧ u.1 ≤ p.2.1),
            (ps u : ℤ)) * (n : ℤ))))).re := by
    congr 2; ext ps; congr 1; ext n; exact (hreidx ps n).symm
  have hsum_ge : ((Finset.Icc 1 (K - 2)).card : ℝ) *
      ((2 : ℝ) ^ (-9 : ℤ) * (K : ℝ) / (r : ℝ) ^ 2) ≤ ∑ j' ∈ Finset.Icc 1 (K - 2), Φ j' := by
    rw [hsum_eq, hrew_pi, Nat.card_Icc]
    have hcard_le : ((K - 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 2
    have hpos : 0 ≤ (2 : ℝ) ^ (-9 : ℤ) * (K : ℝ) / (r : ℝ) ^ 2 := by positivity
    calc (((K - 2 + 1 - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (-9 : ℤ) * (K : ℝ) / (r : ℝ) ^ 2))
        = (K - 2 : ℕ) * ((2 : ℝ) ^ (-9 : ℤ) * (K : ℝ) / (r : ℝ) ^ 2) := by congr 2
      _ ≤ (K : ℝ) * ((2 : ℝ) ^ (-9 : ℤ) * (K : ℝ) / (r : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_le hpos
      _ = (2 : ℝ) ^ (-9 : ℤ) * (K : ℝ) ^ 2 / (r : ℝ) ^ 2 := by ring
      _ ≤ _ := hpi
  obtain ⟨j', hj'_mem, hj'_ge⟩ :=
    pigeonhole_fin (Finset.Icc 1 (K - 2)) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ Φ hsum_ge
  exact ⟨j', hj'_mem, hj'_ge⟩

private noncomputable def positivityThreshold (C_inv C₀ : ℕ) (C_ell : ℝ) : ℕ :=
  max (scaleThreshold C_inv C₀) (⌈max 10 (64 * C_ell * (C₀ : ℝ))⌉₊)

/-- Intermediate double-sum positivity and full Section 7.2 statement
(`\label{main-ramsey-statement}`, lines 853–877). -/
theorem main_ramsey_statement (C_inv C₀ : ℕ) (hC_inv : 1 ≤ C_inv) (hC₀ : 1 ≤ C₀) :
    ∃ r₀ ≥ 3, ∀ r ≥ r₀, ∀ c : ℕ → Fin r,
      let K : ℕ := paramK C₀ r
      let t : ℕ := paramT C₀ r
      let N : ℕ := paramN0 r
      let indA : Fin r → ℤ → ℂ := fun ℓ ↦ posIndicator (fun m ↦ m ∈ intervalIcc N ∧ c m = ℓ)
      ∃ (ℓ : Fin r) (e : ℕ → ℕ)
        (_ : ∀ u v, 1 ≤ u → u < v → v ≤ K → e u < e v)
        (_ : ∀ u, 1 ≤ u → u ≤ K → 1 ≤ e u ∧ e u ≤ t)
        (j' : ℕ) (_ : 1 ≤ j' ∧ j' + 2 ≤ K)
        (I : Finset ℕ) (_ : I ⊆ intervalIcc t) (_ : K ≤ I.card),
        let b : ℕ → ℕ := fun m ↦ (paramV C_inv r) ^ (4 ^ (e m))
        let f : ℤ → ℂ := fun n ↦ indA ℓ ((b j' : ℤ) * n)
        ∀ i ∈ I,
          let mcP : Fin K → Finset ℕ := fun u ↦ primeSetP C₀ r i (u.1 + 1)
          (2 : ℝ) ^ (-9 : ℤ) * (K : ℝ) / (r : ℝ) ^ 2 ≤
            (iterLogAvg mcP (fun ps ↦
              logAvg (intervalIcc N) (fun n ↦
                ∑ j ∈ Finset.Icc (j' + 2) K,
                  f (n : ℤ) * indA ℓ ((b j : ℤ) *
                    (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
                        (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j),
                      (ps u : ℤ)) * (n : ℤ))))).re := by
  classical
  obtain ⟨C_ell, hC_ell, hEll⟩ := elliot_logAvg_fin
  refine ⟨positivityThreshold C_inv C₀ C_ell, ?_, fun r hr c ↦ ?_⟩
  · exact (by omega : 3 ≤ 100).trans ((hundred_le_scaleThreshold C_inv C₀).trans (le_max_left _ _))
  intro K t N indA
  have hr_st : scaleThreshold C_inv C₀ ≤ r := (le_max_left _ _).trans hr
  have hr100 : 100 ≤ r := (hundred_le_scaleThreshold C_inv C₀).trans hr_st
  have hr_ge_ell : 64 * C_ell * (C₀ : ℝ) ≤ (r : ℝ) :=
    (le_max_right _ _).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hr)))
  have hN16 : 16 ≤ N := by
    have hr100_r : (100 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr100
    have hexp16 : (16 : ℝ) ≤ Real.exp ((r : ℝ) ^ 50) := by
      have : (100 : ℝ) ≤ (r : ℝ) ^ 50 := hr100_r.trans (le_self_pow₀ (by linarith) (by norm_num))
      linarith [Real.add_one_lt_exp (by positivity : (r : ℝ) ^ 50 ≠ 0)]
    have hlogN : Real.log (N : ℝ) ≤ (N : ℝ) :=
      (Real.log_le_sub_one_of_pos
        (by exact_mod_cast (by have := two_le_paramN0 (by omega : 1 ≤ r); omega : 0 < N))).trans
        (by linarith)
    exact_mod_cast (show (16 : ℝ) ≤ (N : ℝ) by
      linarith [exp_pow_fifty_le_log_paramN0 (by omega : 1 ≤ r)])
  have hK_ge4 : 4 ≤ K := by
    dsimp [K]; rw [paramK_def]
    exact (by norm_num : 4 ≤ 1 * 100 ^ 8).trans (Nat.mul_le_mul hC₀ (Nat.pow_le_pow_left hr100 8))
  have ht_pos : 1 ≤ t := by dsimp [t]; rw [paramT_def]; nlinarith
  have hsum_all : (t : ℝ) / 2 ≤ ∑ ℓ : Fin r, ∑ m ∈ intervalIcc t,
      (logAvg (intervalIcc N) (fun n ↦ indA ℓ (((paramV C_inv r ^ (4 ^ m) : ℕ) : ℤ) * n))).re := by
    rw [Finset.sum_comm]
    calc (t : ℝ) / 2 = ∑ _m ∈ intervalIcc t, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, card_intervalIcc, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun m hm ↦ logAvg_filter_posIndicator_ge hN16
            (Nat.one_le_pow _ _ (paramV_pos C_inv r)) (hb_fourth_le_paramN0 hC_inv hC₀ hr_st hm) c
  obtain ⟨ℓ, _, hℓ_sum⟩ := pigeonhole_fin (Finset.univ : Finset (Fin r))
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun ℓ ↦ ∑ m ∈ intervalIcc t, (logAvg (intervalIcc N) (fun n ↦
      indA ℓ (((paramV C_inv r ^ (4 ^ m) : ℕ) : ℤ) * n))).re)
    (by have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Finset.card_univ, Fintype.card_fin]
        calc (r : ℝ) * ((t : ℝ) / (2 * (r : ℝ))) = (t : ℝ) / 2 := by field_simp
          _ ≤ _ := hsum_all)
  have hle1 : ∀ m ∈ intervalIcc t,
      (logAvg (intervalIcc N) (fun n ↦
        indA ℓ (((paramV C_inv r ^ (4 ^ m) : ℕ) : ℤ) * n))).re ≤ 1 := fun m _ ↦ by
    have hbnd := ((isNonnegOneBounded_posIndicator
      (fun m ↦ m ∈ intervalIcc N ∧ c m = ℓ)).isOneBounded).comp_mul
      ((paramV C_inv r ^ (4 ^ m) : ℕ) : ℤ)
    exact (Complex.re_le_norm _).trans
      (norm_logAvg_le (intervalIcc N) (fun _ hn ↦ (mem_intervalIcc.mp hn).1)
        (fun n ↦ indA ℓ (((paramV C_inv r ^ (4 ^ m) : ℕ) : ℤ) * (n : ℤ)))
        zero_le_one fun n _ ↦ hbnd (n : ℤ))
  obtain ⟨U, hU_sub, hU_card, hU_val⟩ := pigeonhole_subset_ge_nonneg (intervalIcc t)
    (fun m ↦ (logAvg (intervalIcc N) (fun n ↦
      indA ℓ (((paramV C_inv r ^ (4 ^ m) : ℕ) : ℤ) * n))).re)
    one_pos (by positivity) hle1 hℓ_sum
  have hK_le_U : K ≤ U.card := by
    have htK : (t : ℝ) = (K : ℝ) * (K : ℝ) := by dsimp [t]; rw [paramT_def]; push_cast; ring
    have h4r_le_K : 4 * (r : ℝ) ≤ (K : ℝ) := by
      dsimp [K]; rw [paramK_def]; push_cast
      have hC₀1 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
      have hr7 : (4 : ℝ) ≤ (r : ℝ) ^ 7 :=
        (by norm_num : (4 : ℝ) ≤ (100 : ℝ) ^ 7).trans
          (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hr100) 7)
      have h1 : 4 * (r : ℝ) ≤ (r : ℝ) ^ 8 := by
        nlinarith [show (r : ℝ) ^ 8 = (r : ℝ) ^ 7 * (r : ℝ) by ring]
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 8]
    have hK_mul : (K : ℝ) * (4 * (r : ℝ)) ≤ (K : ℝ) * (K : ℝ) :=
      mul_le_mul_of_nonneg_left h4r_le_K (Nat.cast_nonneg K)
    have hdiv : (K : ℝ) ≤ (K : ℝ) * (K : ℝ) / (4 * (r : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr hK_mul
    have hcalc : (K : ℝ) ≤ ((t : ℝ) / (2 * (r : ℝ)) / 2) / 1 := by
      rw [htK, div_one]
      linarith [show (K : ℝ) * (K : ℝ) / (4 * (r : ℝ)) =
        (K : ℝ) * (K : ℝ) / (2 * (r : ℝ)) / 2 by ring]
    exact Nat.cast_le.mp (hcalc.trans hU_card)
  obtain ⟨M, hMU, hMK⟩ := Finset.exists_subset_card_eq hK_le_U
  have hM_sub : M ⊆ intervalIcc t := hMU.trans hU_sub
  have hM_val : ∀ m ∈ M, 1 / (4 * (r : ℝ)) ≤
      (logAvg (intervalIcc N) (fun n ↦
        indA ℓ (((paramV C_inv r ^ (4 ^ m) : ℕ) : ℤ) * n))).re := fun m hm ↦ by
    have hval := hU_val m (hMU hm)
    rw [show ((intervalIcc t).card : ℝ) = (t : ℝ) by rw [card_intervalIcc]] at hval
    have hfrac : 1 / (4 * (r : ℝ)) = ((t : ℝ) / (2 * (r : ℝ))) / (2 * (t : ℝ)) := by
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      field_simp; norm_num
    linarith
  let eEmb := M.orderEmbOfFin hMK
  let e : ℕ → ℕ := fun m ↦ eEmb ⟨min (m - 1) (K - 1), by omega⟩
  have he_mono : ∀ u v, 1 ≤ u → u < v → v ≤ K → e u < e v := fun u v hu huv hv ↦
    eEmb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have he_mem : ∀ u, 1 ≤ u → u ≤ K → 1 ≤ e u ∧ e u ≤ t := fun u _ _ ↦
    mem_intervalIcc.mp (hM_sub (Finset.orderEmbOfFin_mem M hMK _))
  let b : ℕ → ℕ := fun m ↦ (paramV C_inv r) ^ (4 ^ (e m))
  have herr_small := err_small_of_threshold hr_st hC_ell hr_ge_ell
  have hj_per_i : ∀ i ∈ intervalIcc t, ∃ j' ∈ Finset.Icc 1 (K - 2),
      (2 : ℝ) ^ (-9 : ℤ) * (K : ℝ) / (r : ℝ) ^ 2 ≤
        (iterLogAvg (fun u : Fin K ↦ primeSetP C₀ r i (u.1 + 1)) (fun ps ↦
          logAvg (intervalIcc N) (fun n ↦ ∑ j ∈ Finset.Icc (j' + 2) K,
            indA ℓ ((b j' : ℤ) * (n : ℤ)) * indA ℓ ((b j : ℤ) *
              (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
                  (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)) * (n : ℤ))))).re :=
    fun i hi_mem ↦
      pigeonhole_jPrime_of_per_i hK_ge4 (indA ℓ) b
        (positivity_per_i hC₀ hr_st rfl rfl (mem_intervalIcc.mp hi_mem).1
          (mem_intervalIcc.mp hi_mem).2 c ℓ (fun u ↦ b (u.1 + 1))
          (fun u ↦ hM_val (e (u.1 + 1)) (Finset.orderEmbOfFin_mem M hMK _))
          C_ell hC_ell hEll herr_small)
  let jFun : ℕ → ℕ := fun i ↦ if h : i ∈ intervalIcc t then (hj_per_i i h).choose else 1
  have hjFun_spec : ∀ i ∈ intervalIcc t, jFun i ∈ Finset.Icc 1 (K - 2) ∧
      (2 : ℝ) ^ (-9 : ℤ) * (K : ℝ) / (r : ℝ) ^ 2 ≤
        (iterLogAvg (fun u : Fin K ↦ primeSetP C₀ r i (u.1 + 1)) (fun ps ↦
          logAvg (intervalIcc N) (fun n ↦ ∑ j ∈ Finset.Icc (jFun i + 2) K,
            indA ℓ ((b (jFun i) : ℤ) * (n : ℤ)) * indA ℓ ((b j : ℤ) *
              (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
                  (fun u ↦ jFun i < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)) * (n : ℤ))))).re :=
    fun i hi ↦ by
      have hj_eq : jFun i = (hj_per_i i hi).choose := by simp only [jFun, hi, ↓reduceDIte]
      have hchoose := (hj_per_i i hi).choose_spec
      have hj_icc := Finset.mem_Icc.mp hchoose.1
      refine ⟨Finset.mem_Icc.mpr ⟨hj_eq ▸ hj_icc.1, hj_eq ▸ hj_icc.2⟩, ?_⟩
      simp only [jFun, hi, ↓reduceDIte]; exact hchoose.2
  let fibers : ℕ → Finset ℕ := fun j' ↦ (intervalIcc t).filter (fun i ↦ jFun i = j')
  have hsum_fibers : ∑ j' ∈ Finset.Icc 1 (K - 2), (fibers j').card = t := by
    rw [← Finset.card_biUnion (fun a _ b _ hab ↦ by
      change Disjoint (fibers a) (fibers b)
      rw [Finset.disjoint_left]; intro x ha hb
      simp only [fibers, Finset.mem_filter] at ha hb; exact hab (ha.2.symm.trans hb.2))]
    have hunion : (Finset.Icc 1 (K - 2)).biUnion fibers = intervalIcc t := by
      ext i; simp only [Finset.mem_biUnion, fibers, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨_, _, h1, _⟩ ↦ h1,
        fun hi ↦ ⟨jFun i, Finset.mem_Icc.mp (hjFun_spec i hi).1, hi, rfl⟩⟩
    rw [hunion, card_intervalIcc]
  obtain ⟨j', hj'_mem, hj'_card⟩ := pigeonhole_fin (Finset.Icc 1 (K - 2))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun j' ↦ ((fibers j').card : ℝ)) (by
      rw [← Nat.cast_sum, hsum_fibers, Nat.card_Icc]
      have hK_eq : (t : ℝ) = (K : ℝ) * (K : ℝ) := by dsimp [t]; rw [paramT_def]; push_cast; ring
      rw [hK_eq]
      have hcard_le : ((K - 2 + 1 - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (by omega : K - 2 + 1 - 1 ≤ K)
      exact mul_le_mul_of_nonneg_right hcard_le (Nat.cast_nonneg K))
  have hj'_icc := Finset.mem_Icc.mp hj'_mem
  refine ⟨ℓ, e, he_mono, he_mem, j', ⟨hj'_icc.1, by omega⟩, fibers j', Finset.filter_subset _ _,
    Nat.cast_le.mp hj'_card, fun i hi_fib ↦ ?_⟩
  have hspec := (hjFun_spec i (Finset.filter_subset _ _ hi_fib)).2
  have hfib_eq : jFun i = j' := (Finset.mem_filter.mp hi_fib).2
  simpa only [hfib_eq] using hspec

end Papers.arxiv_2511_09365
