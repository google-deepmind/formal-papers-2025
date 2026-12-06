module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Suarez, Maria K. Cameron, William F.
   Fagan, Doron Levy, "A predator-prey model with age-structured role reversal",
   arXiv:2502.19748 (v2), https://arxiv.org/abs/2502.19748. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19748.SolutionRegularity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forward-Euler Convergence Rate and Dyadic Cauchy Convergence in `PreyPredatorSpace`

Appendix A.5 (Lemma A.5, Eq. (3.15)) of Luis Suarez, Maria K. Cameron, William F. Fagan, and
Doron Levy, *A predator-prey model with age-structured role reversal* (`arXiv:2502.19748v2`),
formalized under standard Lean axioms:

* **Nodal & `L¹` convergence (`eulerTrajectory_error_le`, `eulerTrajectory_convergence_rate`)**:
  global `O(h)` error bound on `[0, T_1]` in both the composite-trapezoidal nodal norm and the
  `PreyPredatorSpace (maxAge τ_0max T_1)` norm for `0 < h ≤ h_max`.
* **Dyadic mesh Cauchy convergence (`eulerTrajectory_dyadic_cauchy`,
  `tendsto_dyadic_eulerTrajectory`)**: uniform `O(h)` discrepancy (Eq. (3.15)) and convergence
  of dyadic Forward-Euler refinements `(h / 2^p)` in `PreyPredatorSpace`.
-/

public section

namespace Papers.arxiv_2502_19748

open Filter MeasureTheory Set
open scoped Topology

/-! ## Discrete Shift-Additivity, Piecewise-Lipschitz Cell Helper, and Characteristic Step -/

private lemma discreteTrap_shift_add_le {h c : ℝ} {N₂ : ℕ} (hh : 0 ≤ h) (hc : 0 ≤ c)
    (hN₂ : 0 < N₂) (V A d : ℕ → ℝ) (hA : ∀ j ≤ N₂, 0 ≤ A j) (hd : ∀ j < N₂, 0 ≤ d j)
    (hshift : ∀ j < N₂, V (j + 1) ≤ c * A j + d j) :
    discreteTrap h 0 N₂ V ≤
      h * (V 0 / 2) + c * discreteTrap h 0 N₂ A + h * (c * A 0 / 2) +
        ∑ j ∈ Finset.Ico 0 N₂, h * d j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN₂.ne'
  have hsharp : discreteTrap h 0 (m + 1) V ≤
      h * (V 0 / 2) + c * discreteTrap h 0 m A + h * (c * A 0 / 2) +
        ∑ j ∈ Finset.Ico 0 m, h * d j + h * (d m / 2) := by
    induction m with
    | zero =>
      rw [discreteTrap_eq_sum_Ico, Nat.Ico_succ_singleton, Finset.sum_singleton,
        discreteTrap_of_ge h le_rfl A, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero,
        add_zero]
      exact (mul_le_mul_of_nonneg_left (by linarith [hshift 0 Nat.zero_lt_one] :
        (V 0 + V 1) / 2 ≤ V 0 / 2 + c * A 0 / 2 + d 0 / 2) hh).trans_eq (by ring)
    | succ k ih =>
      have hk := ih (Nat.succ_pos k) (fun j hj ↦ hA j (Nat.le_succ_of_le hj))
        (fun j hj ↦ hd j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hshift j (Nat.lt_succ_of_lt hj))
      rw [← discreteTrap_add_adjacent h (Nat.zero_le (k + 1)) (Nat.le_succ (k + 1)) V,
        ← discreteTrap_add_adjacent h (Nat.zero_le k) (Nat.le_succ k) A,
        Finset.sum_Ico_succ_top (Nat.zero_le k)]
      have hlast : discreteTrap h (k + 1) (k + 2) V ≤
          c * discreteTrap h k (k + 1) A + h * (d k / 2) + h * (d (k + 1) / 2) := by
        simp only [discreteTrap_eq_sum_Ico, Nat.Ico_succ_singleton, Finset.sum_singleton]
        have hpt : (V (k + 1) + V (k + 2)) / 2 ≤
            c * ((A k + A (k + 1)) / 2) + d k / 2 + d (k + 1) / 2 := by
          linarith [hshift k (by omega), hshift (k + 1) (by omega)]
        exact (mul_le_mul_of_nonneg_left hpt hh).trans_eq (by ring)
      linarith
  rw [← discreteTrap_add_adjacent h (Nat.zero_le m) (Nat.le_succ m) A,
    Finset.sum_Ico_succ_top (Nat.zero_le m)]
  have hnn : 0 ≤ discreteTrap h m (m + 1) A := discreteTrap_nonneg hh fun k hk ↦
    hA k (Finset.mem_Icc.mp hk).2
  have hdm : 0 ≤ d m := hd m (Nat.lt_succ_self m)
  nlinarith

private lemma pw_lip_cell {f : ℝ → ℝ} {h τ_max L : ℝ} {N_a N_b N₂ j : ℕ} {P : Finset ℝ}
    (hh : 0 ≤ h) (hNb : N_b ≤ N₂) (hτ : (N₂ : ℝ) * h ≤ τ_max)
    (hf : ∀ τ₁ ∈ Icc 0 τ_max, ∀ τ₂ ∈ Icc 0 τ_max, τ₁ ≤ τ₂ →
      (∀ p ∈ P, p ∉ Icc τ₁ τ₂) → |f τ₁ - f τ₂| ≤ L * |τ₁ - τ₂|)
    (hj : j ∈ Finset.Ico N_a N_b) (hno : ∀ p ∈ P, p ∉ Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h))
    {x y : ℝ} (hx : x ∈ Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h))
    (hy : y ∈ Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)) : |f x - f y| ≤ L * |x - y| := by
  have hup : ((j + 1 : ℕ) : ℝ) * h ≤ τ_max := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hNb)) hh).trans hτ
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (f x), abs_sub_comm x]; exact this hy hx (le_of_not_ge hxy)
  have hxI : x ∈ Icc 0 τ_max := ⟨le_trans (by positivity) hx.1, hx.2.trans hup⟩
  have hyI : y ∈ Icc 0 τ_max := ⟨le_trans (by positivity) hy.1, hy.2.trans hup⟩
  exact hf x hxI y hyI hxy fun p hp hI ↦ hno p hp ⟨hx.1.trans hI.1, hI.2.trans hy.2⟩

private lemma abs_piecewiseLinearAge_sub_le (h : ℝ) (N₂ : ℕ) (U V : ℕ → ℝ) (τ : ℝ) :
    |piecewiseLinearAge h N₂ U τ - piecewiseLinearAge h N₂ V τ| ≤
      piecewiseLinearAge h N₂ (fun j ↦ |U j - V j|) τ := by
  rw [piecewiseLinearAge_apply, piecewiseLinearAge_apply, piecewiseLinearAge_apply]
  split_ifs with hc
  · obtain ⟨hh, hN₂, hτ⟩ := hc
    set j := min (N₂ - 1) ⌊τ / h⌋₊; set θ := (τ - (j : ℝ) * h) / h
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ((le_div_iff₀ hh).mp
      ((Nat.cast_le.mpr (Nat.min_le_right _ _)).trans (Nat.floor_le (div_nonneg hτ.1 hh.le)))))
      hh.le
    have hθ1 : θ ≤ 1 := (div_le_one hh).mpr <| by
      rcases le_or_gt ⌊τ / h⌋₊ (N₂ - 1) with hle | hgt
      · linarith [(div_lt_iff₀ hh).mp (show τ / h < (j : ℝ) + 1 by
          rw [show j = ⌊τ / h⌋₊ from Nat.min_eq_right hle]; exact Nat.lt_floor_add_one (τ / h))]
      · rw [show (j : ℝ) = (N₂ : ℝ) - 1 by
          rw [show j = N₂ - 1 from Nat.min_eq_left hgt.le, Nat.cast_sub hN₂, Nat.cast_one]]
        linarith [hτ.2]
    rw [show (1 - θ) * U j + θ * U (j + 1) - ((1 - θ) * V j + θ * V (j + 1)) =
      (1 - θ) * (U j - V j) + θ * (U (j + 1) - V (j + 1)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
  · simp

private lemma exact_predator_step_eq
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u)
    (hμB : ContinuousOn μ_B (Ici 0)) {h : ℝ} (hh : 0 < h) {m j : ℕ}
    (hm1 : ((m + 1 : ℕ) : ℝ) * h ≤ T_1) :
    u (((m + 1 : ℕ) : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h) =
      u ((m : ℝ) * h) ((j : ℝ) * h) *
        Real.exp (-∫ s in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h),
          deathRate g μ_M ρ ν τ_star μ_B (x s) ((j : ℝ) * h + (s - (m : ℝ) * h))) := by
  have hx_cont := continuousOn_prey_of_isCharacteristicSolution hsol
  set tk : ℝ := (m : ℝ) * h; set tk1 : ℝ := ((m + 1 : ℕ) : ℝ) * h
  have htk_le : tk ≤ tk1 := by dsimp [tk, tk1]; gcongr; exact m.le_succ
  have htk1_Icc : tk1 ∈ Icc 0 T_1 := ⟨by positivity, hm1⟩
  have htk_Icc : tk ∈ Icc 0 T_1 := ⟨by positivity, htk_le.trans hm1⟩
  rcases le_or_gt m j with hmj | hjm
  · set τ₀ : ℝ := ((j - m : ℕ) : ℝ) * h; have hτ₀_nn : 0 ≤ τ₀ := by positivity
    have hage0 : tk + τ₀ = (j : ℝ) * h := by dsimp [tk, τ₀]; rw [Nat.cast_sub hmj]; ring
    have hage1 : tk1 + τ₀ = ((j + 1 : ℕ) : ℝ) * h := by
      dsimp [tk1, τ₀]; rw [Nat.cast_sub hmj]; push_cast; ring
    have hint : IntervalIntegrable
        (fun s ↦ deathRate g μ_M ρ ν τ_star μ_B (x s) (s + τ₀)) volume 0 tk1 :=
      deathRate_intervalIntegrable g μ_M ρ ν τ_star htk1_Icc.1
        (hx_cont.mono (Icc_subset_Icc_right hm1)) (by fun_prop)
        (fun s hs ↦ add_nonneg hs.1 hτ₀_nn) hμB
    have h0k := hint.mono_set (by
      rw [uIcc_of_le htk_Icc.1, uIcc_of_le htk1_Icc.1]; exact Icc_subset_Icc_right htk_le)
    have hk1 := hint.mono_set (by
      rw [uIcc_of_le htk_le, uIcc_of_le htk1_Icc.1]; exact Icc_subset_Icc_left htk_Icc.1)
    rw [← hage1, ← hage0, initialCohort_eq_exp hsol hμB hτ₀_nn htk1_Icc,
      initialCohort_eq_exp hsol hμB hτ₀_nn htk_Icc,
      ← intervalIntegral.integral_add_adjacent_intervals h0k hk1, neg_add, Real.exp_add, mul_assoc]
    congr 2; exact congrArg Real.exp (congrArg Neg.neg
      (intervalIntegral.integral_congr fun s _ ↦ congrArg _ (by ring)))
  · set t₀ : ℝ := ((m - j : ℕ) : ℝ) * h
    have ht₀_pos : 0 < t₀ := mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hjm)) hh
    have ht₀_le : t₀ ≤ tk := by dsimp [t₀, tk]; gcongr; exact Nat.sub_le m j
    have ht₀_Ioc : t₀ ∈ Ioc 0 T_1 := ⟨ht₀_pos, ht₀_le.trans htk_Icc.2⟩
    have hage0 : tk - t₀ = (j : ℝ) * h := by dsimp [t₀, tk]; rw [Nat.cast_sub hjm.le]; ring
    have hage1 : tk1 - t₀ = ((j + 1 : ℕ) : ℝ) * h := by
      dsimp [t₀, tk1]; rw [Nat.cast_sub hjm.le]; push_cast; ring
    have hint : IntervalIntegrable
        (fun s ↦ deathRate g μ_M ρ ν τ_star μ_B (x s) (s - t₀)) volume t₀ tk1 :=
      deathRate_intervalIntegrable g μ_M ρ ν τ_star (ht₀_le.trans htk_le)
        (hx_cont.mono (Icc_subset_Icc ht₀_pos.le hm1)) (by fun_prop)
        (fun s hs ↦ sub_nonneg.mpr hs.1) hμB
    have h0k := hint.mono_set (by
      rw [uIcc_of_le ht₀_le, uIcc_of_le (ht₀_le.trans htk_le)]; exact Icc_subset_Icc_right htk_le)
    have hk1 := hint.mono_set (by
      rw [uIcc_of_le htk_le, uIcc_of_le (ht₀_le.trans htk_le)]; exact Icc_subset_Icc_left ht₀_le)
    rw [← hage1, ← hage0, renewalCohort_eq_exp hsol hμB ht₀_Ioc ⟨ht₀_le.trans htk_le, hm1⟩,
      renewalCohort_eq_exp hsol hμB ht₀_Ioc ⟨ht₀_le, htk_Icc.2⟩,
      ← intervalIntegral.integral_add_adjacent_intervals h0k hk1, neg_add, Real.exp_add, mul_assoc]
    congr 2; exact congrArg Real.exp (congrArg Neg.neg
      (intervalIntegral.integral_congr fun s _ ↦ congrArg _ (by ring)))

/-! ## Global `O(h)` Convergence (`eulerTrajectory_error_le`, `eulerTrajectory_convergence_rate`) -/

private lemma eulerPredator_eq_zero_of_gt
    {r a s b k g ζ μ_M ρ ν τ_star : ℝ} {B_tilde μ_B : ℝ → ℝ} {h : ℝ} {N₁ N₂ : ℕ}
    {x₀ : ℝ} {u₀ : ℝ → ℝ} {m j : ℕ} (hj : N₂ < j) :
    eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ m j = 0 := by
  cases m with
  | zero =>
    rw [eulerPredator_zero, eulerInitPredator_apply]
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hj (not_lt_of_ge hle)
  | succ m =>
    cases j with
    | zero => exact absurd hj (Nat.not_lt_zero _)
    | succ j' =>
      rw [eulerPredator_succ, eulerPredatorStep_succ]
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hj (not_lt_of_ge hle)

private lemma discreteTrap_tail_eq_half {h : ℝ} {N₁ N₂ : ℕ} (hN : N₂ < N₁) {U : ℕ → ℝ}
    (hU : ∀ j, N₂ < j → U j = 0) : discreteTrap h N₂ N₁ U = h * (U N₂ / 2) := by
  rw [discreteTrap_of_lt h hN, hU N₁ hN,
    Finset.sum_eq_zero fun k hk ↦ hU k (Finset.mem_Ico.mp hk).1]
  ring

private lemma half_mul_abs_last_le_discreteTrap {h : ℝ} (hh : 0 ≤ h) {N₂ : ℕ} (hN₂ : 0 < N₂)
    (A : ℕ → ℝ) : h * (|A N₂| / 2) ≤ discreteTrap h 0 N₂ (fun j ↦ |A j|) := by
  rw [discreteTrap_eq_sum_Ico]
  have hmem : N₂ - 1 ∈ Finset.Ico 0 N₂ :=
    Finset.mem_Ico.mpr ⟨Nat.zero_le _, Nat.sub_lt hN₂ Nat.zero_lt_one⟩
  have hsingle := Finset.single_le_sum
    (f := fun j ↦ h * ((|A j| + |A (j + 1)|) / 2))
    (fun j _ ↦ mul_nonneg hh (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      zero_le_two)) hmem
  rw [Nat.sub_add_cancel hN₂] at hsingle
  have hhalf : h * (|A N₂| / 2) ≤ h * ((|A (N₂ - 1)| + |A N₂|) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (A (N₂ - 1))]) hh
  exact hhalf.trans hsingle

private lemma eulerTrajectory_x_step
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0) (hμB_cont : ContinuousOn μ_B (Ici 0))
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u)
    {R_sol R_num L_f1 M_u L_uτ C_q_u C_x1 C_x2 : ℝ} {N_Pu : ℕ} {Pu : Finset ℝ}
    (hR_sol : R_sol ≤ R_num) (hMu_nn : 0 ≤ M_u) (hLf1_nn : 0 ≤ L_f1) (hLuτ_nn : 0 ≤ L_uτ)
    (hPu_c : Pu.card ≤ N_Pu)
    (hCqu : 3 / 2 * L_uτ * maxAge τ_0max T_1 + 4 * (N_Pu : ℝ) * M_u ≤ C_q_u)
    (hCx1_l : |r| + 2 * |a| * R_num + (|s| + |b|) * R_sol ≤ C_x1)
    (hCx1_r : 2 * R_num * (|s| + |b|) ≤ C_x1)
    (hCx2 : R_num * (|s| + |b|) * (C_q_u + M_u) + L_f1 ≤ C_x2)
    {h : ℝ} {N₁ N₂ m : ℕ} (hh_pos : 0 < h) (hN₂_pos : 0 < N₂)
    (hN1τ : (N₁ : ℝ) * h = τ_star) (hN2τ : (N₂ : ℝ) * h = maxAge τ_0max T_1)
    (hm1 : ((m + 1 : ℕ) : ℝ) * h ≤ T_1)
    (hsol_tm : |x ((m : ℝ) * h)| ≤ R_sol ∧ ∫ τ in Ici 0, |u ((m : ℝ) * h) τ| ≤ R_sol)
    (hrf_lip : ∀ ξ ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h),
      |preyRhs r a s b τ_star (x ξ) (u ξ) -
        preyRhs r a s b τ_star (x ((m : ℝ) * h)) (u ((m : ℝ) * h))| ≤ L_f1 * |ξ - (m : ℝ) * h|)
    (hu_int : IntervalIntegrable (u ((m : ℝ) * h)) volume 0 (maxAge τ_0max T_1))
    (h_bdd : ∀ τ ∈ Icc 0 (maxAge τ_0max T_1), |u ((m : ℝ) * h) τ| ≤ M_u)
    (hu_lip : ∀ τ₁ ∈ Icc 0 (maxAge τ_0max T_1), ∀ τ₂ ∈ Icc 0 (maxAge τ_0max T_1),
      τ₁ ≤ τ₂ → (∀ p ∈ Pu, p ∉ Icc τ₁ τ₂) → |u ((m : ℝ) * h) τ₁ - u ((m : ℝ) * h) τ₂| ≤
        L_uτ * |τ₁ - τ₂|)
    (hX_R : |eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ m| ≤ R_num) :
    let X := eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
    let U := eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
    let E_m := |X m - x ((m : ℝ) * h)| +
      discreteTrap h 0 N₂ (fun j ↦ |U m j - u ((m : ℝ) * h) ((j : ℝ) * h)|)
    |X (m + 1) - x (((m + 1 : ℕ) : ℝ) * h)| ≤
      |X m - x ((m : ℝ) * h)| + C_x1 * h * E_m + C_x2 * h ^ 2 := by
  intro X U E_m
  set tm : ℝ := (m : ℝ) * h
  set tm1 : ℝ := ((m + 1 : ℕ) : ℝ) * h
  set τ_max : ℝ := maxAge τ_0max T_1
  have hmax_nn : 0 ≤ τ_max := hN2τ ▸ mul_nonneg (Nat.cast_nonneg N₂) hh_pos.le
  have htm_le : tm ≤ tm1 := by dsimp [tm, tm1]; gcongr; exact m.le_succ
  have htm_T1 : tm ≤ T_1 := htm_le.trans hm1
  have htm_Icc : tm ∈ Icc 0 T_1 := ⟨by positivity, htm_T1⟩
  have htm_diff : tm1 - tm = h := by dsimp [tm, tm1]; push_cast; ring
  have hRnum_nn : 0 ≤ R_num := (abs_nonneg _).trans hX_R
  have hCx1_nn : 0 ≤ C_x1 := (by positivity : 0 ≤ 2 * R_num * (|s| + |b|)).trans hCx1_r
  let c := preyRhs r a s b τ_star (x tm) (u tm)
  have hmvt : |(x tm1 - tm1 * c) - (x tm - tm * c)| ≤ (L_f1 * h) * (tm1 - tm) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htm_le)] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc tm tm1)
        (f := fun ξ ↦ x ξ - ξ * c) (f' := fun ξ ↦ preyRhs r a s b τ_star (x ξ) (u ξ) - c)
        (C := L_f1 * h)
        (fun ξ hξ ↦ ((hsol.hasDerivWithinAt_prey ⟨htm_Icc.1.trans hξ.1,
          hξ.2.trans hm1⟩).mono (Icc_subset_Icc htm_Icc.1 hm1)).sub
          (((hasDerivAt_id' ξ).mul_const c).congr_deriv (one_mul c)).hasDerivWithinAt)
        (fun ξ hξ ↦ by
          rw [Real.norm_eq_abs]
          refine (hrf_lip ξ hξ).trans (mul_le_mul_of_nonneg_left ?_ hLf1_nn)
          rw [abs_of_nonneg (sub_nonneg.mpr hξ.1)]; linarith [hξ.2, htm_diff])
        (convex_Icc tm tm1) ⟨le_rfl, htm_le⟩ ⟨htm_le, le_rfl⟩
  have hmvt' : |x tm1 - x tm - h * c| ≤ L_f1 * h ^ 2 := by
    rw [htm_diff] at hmvt
    simpa [show (x tm1 - tm1 * c) - (x tm - tm * c) = x tm1 - x tm - h * c by
      rw [← htm_diff]; ring, sq, mul_assoc] using hmvt
  have hy1_b : |juvenilePop τ_star (u tm)| ≤ R_sol := by
    rw [juvenilePop_apply]
    exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_set (hsol.integrableOn htm_Icc).norm
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall Ico_subset_Ici_self)).trans hsol_tm.2)
  have hy2_b : |adultPop τ_star (u tm)| ≤ R_sol := by
    rw [adultPop_apply]
    exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_set (hsol.integrableOn htm_Icc).norm
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall (Ici_subset_Ici.mpr hτ_star))).trans hsol_tm.2)
  set Y1n := discreteY1 h N₁ (U m); set Y2n := discreteY2 h N₁ N₂ (U m)
  set y1 := juvenilePop τ_star (u tm); set y2 := adultPop τ_star (u tm)
  set Eu_m := discreteTrap h 0 N₂ (fun j ↦ |U m j - u tm ((j : ℝ) * h)|)
  have hEu_nn : 0 ≤ Eu_m := discreteTrap_nonneg hh_pos.le fun _ _ ↦ abs_nonneg _
  have hCqu_nn : 0 ≤ C_q_u :=
    (add_nonneg (mul_nonneg (by positivity) hmax_nn) (by positivity)).trans hCqu
  obtain ⟨hY1_e, hY2_e⟩ : |Y1n - y1| ≤ 2 * Eu_m + (C_q_u + M_u) * h ∧
      |Y2n - y2| ≤ 2 * Eu_m + (C_q_u + M_u) * h := by
    rcases le_or_gt N₁ N₂ with hN12 | hN21
    · have hN1_le_τmax : (N₁ : ℝ) * h ≤ τ_max :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN12) hh_pos.le).trans_eq hN2τ
      have hY1_q : |discreteY1 h N₁ (fun j ↦ u tm ((j : ℝ) * h)) - y1| ≤ C_q_u * h := by
        have hint1 : IntervalIntegrable (u tm) volume ((0 : ℕ) * h) ((N₁ : ℝ) * h) := by
          rw [Nat.cast_zero, zero_mul]
          exact hu_int.mono_set (by
            rw [uIcc_of_le (by positivity), uIcc_of_le hmax_nn]
            exact Icc_subset_Icc le_rfl hN1_le_τmax)
        have hq := abs_discreteTrap_sub_integral_le_of_piecewise (f := u tm) hh_pos hLuτ_nn
          (Nat.zero_le N₁) (P := Pu) (M := M_u) (L := L_uτ) hint1
          (fun τ hτ ↦ by
            rw [Nat.cast_zero, zero_mul] at hτ
            exact h_bdd τ ⟨hτ.1, hτ.2.trans hN1_le_τmax⟩)
          (fun j hj hno x₁ hx₁ x₂ hx₂ ↦ pw_lip_cell hh_pos.le hN12 hN2τ.le hu_lip hj hno hx₁ hx₂)
        dsimp only [y1]
        rw [discreteY1_apply, juvenilePop_apply, show (∫ τ in Ico 0 τ_star, u tm τ) =
          ∫ τ in Icc ((0 : ℕ) * h) ((N₁ : ℝ) * h), u tm τ by
            rw [Nat.cast_zero, zero_mul, hN1τ, setIntegral_congr_set Ico_ae_eq_Icc]]
        exact hq.trans (mul_le_mul_of_nonneg_right (by
          have : ((N₁ : ℝ) - ((0 : ℕ) : ℝ)) * h ≤ τ_max := by
            rw [Nat.cast_zero, sub_zero]; exact hN1_le_τmax
          exact (by gcongr : 3 / 2 * L_uτ * (((N₁ : ℝ) - ((0 : ℕ) : ℝ)) * h) +
            4 * (Pu.card : ℝ) * M_u ≤ 3 / 2 * L_uτ * τ_max + 4 * (N_Pu : ℝ) * M_u).trans hCqu)
          hh_pos.le)
      have hY2_q : |discreteY2 h N₁ N₂ (fun j ↦ u tm ((j : ℝ) * h)) - y2| ≤ C_q_u * h := by
        have hτs_max : τ_star ≤ τ_max := hN1τ ▸ hN1_le_τmax
        have hint2 : IntervalIntegrable (u tm) volume ((N₁ : ℝ) * h) ((N₂ : ℝ) * h) := by
          rw [hN1τ, hN2τ]
          exact hu_int.mono_set (by
            rw [uIcc_of_le hτs_max, uIcc_of_le hmax_nn]; exact Icc_subset_Icc hτ_star le_rfl)
        have had_eq : (∫ τ in Ici τ_star, u tm τ) =
            ∫ τ in Icc ((N₁ : ℝ) * h) ((N₂ : ℝ) * h), u tm τ := by
          rw [hN1τ, hN2τ, ← Icc_union_Ioi_eq_Ici hτs_max]
          rw [setIntegral_union
            (disjoint_left.mpr fun _ (h1 : _ ∈ Icc τ_star τ_max) (h2 : _ ∈ Ioi τ_max) ↦
              not_lt_of_ge h1.2 h2)
            measurableSet_Ioi ((hsol.integrableOn htm_Icc).mono_set
              fun _ (hτ : _ ∈ Icc τ_star τ_max) ↦ hτ_star.trans hτ.1)
            ((hsol.integrableOn htm_Icc).mono_set fun _ (hτ : _ ∈ Ioi τ_max) ↦ hmax_nn.trans hτ.le)]
          rw [setIntegral_eq_zero_of_forall_eq_zero fun τ (hτ : τ ∈ Ioi τ_max) ↦
              predator_eq_zero_of_gt_maxAge hsol hμB_cont hτ0 hu₀_supp htm_Icc (by
                have hlt : τ_max < τ := hτ
                dsimp [τ_max] at hlt; rw [maxAge_apply] at *; linarith [htm_T1]),
            add_zero]
        have hq := abs_discreteTrap_sub_integral_le_of_piecewise (f := u tm) hh_pos hLuτ_nn
          hN12 (P := Pu) (M := M_u) (L := L_uτ) hint2
          (fun τ hτ ↦ h_bdd τ ⟨(by positivity : 0 ≤ (N₁ : ℝ) * h).trans hτ.1, hτ.2.trans hN2τ.le⟩)
          (fun j hj hno x₁ hx₁ x₂ hx₂ ↦ pw_lip_cell hh_pos.le le_rfl hN2τ.le hu_lip hj hno hx₁ hx₂)
        dsimp only [y2]; rw [discreteY2_apply, adultPop_apply, had_eq]
        exact hq.trans (mul_le_mul_of_nonneg_right (by
          have : ((N₂ : ℝ) - (N₁ : ℝ)) * h ≤ τ_max := by rw [sub_mul, hN2τ, hN1τ]; linarith
          exact (by gcongr : 3 / 2 * L_uτ * (((N₂ : ℝ) - (N₁ : ℝ)) * h) +
            4 * (Pu.card : ℝ) * M_u ≤ 3 / 2 * L_uτ * τ_max + 4 * (N_Pu : ℝ) * M_u).trans hCqu)
          hh_pos.le)
      have hY1_d : |Y1n - discreteY1 h N₁ (fun j ↦ u tm ((j : ℝ) * h))| ≤ Eu_m := by
        dsimp only [Y1n, Eu_m]; rw [discreteY1_apply, discreteY1_apply, ← discreteTrap_sub]
        refine (abs_discreteTrap_le hh_pos.le 0 N₁ _).trans ?_
        rw [← discreteTrap_add_adjacent h (Nat.zero_le N₁) hN12
          (fun j ↦ |U m j - u tm ((j : ℝ) * h)|)]
        linarith [discreteTrap_nonneg hh_pos.le (a_idx := N₁) (b_idx := N₂)
          (U := fun j ↦ |U m j - u tm ((j : ℝ) * h)|) fun _ _ ↦ abs_nonneg _]
      have hY2_d : |Y2n - discreteY2 h N₁ N₂ (fun j ↦ u tm ((j : ℝ) * h))| ≤ Eu_m := by
        dsimp only [Y2n, Eu_m]; rw [discreteY2_apply, discreteY2_apply, ← discreteTrap_sub]
        refine (abs_discreteTrap_le hh_pos.le N₁ N₂ _).trans ?_
        rw [← discreteTrap_add_adjacent h (Nat.zero_le N₁) hN12
          (fun j ↦ |U m j - u tm ((j : ℝ) * h)|)]
        linarith [discreteTrap_nonneg hh_pos.le (a_idx := 0) (b_idx := N₁)
          (U := fun j ↦ |U m j - u tm ((j : ℝ) * h)|) fun _ _ ↦ abs_nonneg _]
      have hY1_e0 : |Y1n - y1| ≤ Eu_m + C_q_u * h :=
        (abs_sub_le Y1n (discreteY1 h N₁ (fun j ↦ u tm ((j : ℝ) * h))) y1).trans
          (add_le_add hY1_d hY1_q)
      have hY2_e0 : |Y2n - y2| ≤ Eu_m + C_q_u * h :=
        (abs_sub_le Y2n (discreteY2 h N₁ N₂ (fun j ↦ u tm ((j : ℝ) * h))) y2).trans
          (add_le_add hY2_d hY2_q)
      have hMu_h : 0 ≤ M_u * h := mul_nonneg hMu_nn hh_pos.le
      exact ⟨by linarith, by linarith⟩
    · have hmax_lt_τs : τ_max < τ_star := by
        rw [← hN2τ, ← hN1τ]; exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hN21) hh_pos
      have hY2_zero : Y2n = 0 := by
        dsimp only [Y2n]; rw [discreteY2_apply, discreteTrap_of_ge h hN21.le]
      have hy2_zero : y2 = 0 := by
        dsimp only [y2]; rw [adultPop_apply]
        exact setIntegral_eq_zero_of_forall_eq_zero fun τ (hτ : τ ∈ Ici τ_star) ↦
          predator_eq_zero_of_gt_maxAge hsol hμB_cont hτ0 hu₀_supp htm_Icc (by
            have hlt : τ_max < τ := hmax_lt_τs.trans_le hτ
            dsimp [τ_max] at hlt; rw [maxAge_apply] at *; linarith [htm_T1])
      have hY2_e : |Y2n - y2| ≤ 2 * Eu_m + (C_q_u + M_u) * h := by
        rw [hY2_zero, hy2_zero, sub_zero, abs_zero]
        have h1 : 0 ≤ (C_q_u + M_u) * h := mul_nonneg (add_nonneg hCqu_nn hMu_nn) hh_pos.le
        linarith
      have hy1_eq : y1 = ∫ τ in Icc ((0 : ℕ) * h) ((N₂ : ℝ) * h), u tm τ := by
        dsimp only [y1]; rw [juvenilePop_apply, ← Ico_union_Ico_eq_Ico hmax_nn hmax_lt_τs.le]
        rw [setIntegral_union
          (disjoint_left.mpr fun _ (h1 : _ ∈ Ico 0 τ_max) (h2 : _ ∈ Ico τ_max τ_star) ↦
            not_lt_of_ge h2.1 h1.2)
          measurableSet_Ico
          ((hsol.integrableOn htm_Icc).mono_set fun _ (hτ : _ ∈ Ico 0 τ_max) ↦ hτ.1)
          ((hsol.integrableOn htm_Icc).mono_set fun _ (hτ : _ ∈ Ico τ_max τ_star) ↦
            hmax_nn.trans hτ.1)]
        rw [setIntegral_eq_zero_of_forall_eq_zero fun τ (hτ : τ ∈ Ico τ_max τ_star) ↦
            predator_eq_zero_of_gt_maxAge hsol hμB_cont hτ0 hu₀_supp htm_Icc (by
              have hle : τ_max ≤ τ := hτ.1
              dsimp [τ_max] at hle; rw [maxAge_apply] at *; linarith [htm_diff, hm1, hh_pos]),
          add_zero, Nat.cast_zero, zero_mul, hN2τ, setIntegral_congr_set Ico_ae_eq_Icc]
      have hY1_split : Y1n = discreteTrap h 0 N₂ (U m) + h * (U m N₂ / 2) := by
        dsimp only [Y1n]; rw [discreteY1_apply,
          ← discreteTrap_add_adjacent h (Nat.zero_le N₂) hN21.le (U m),
          discreteTrap_tail_eq_half hN21 fun j hj ↦ eulerPredator_eq_zero_of_gt hj]
      set Q₂ := discreteTrap h 0 N₂ (fun j ↦ u tm ((j : ℝ) * h))
      have hY1_d : |discreteTrap h 0 N₂ (U m) - Q₂| ≤ Eu_m := by
        dsimp only [Q₂, Eu_m]; rw [← discreteTrap_sub]
        exact abs_discreteTrap_le hh_pos.le 0 N₂ _
      have hY1_q : |Q₂ - y1| ≤ C_q_u * h := by
        have hq := abs_discreteTrap_sub_integral_le_of_piecewise (f := u tm) hh_pos hLuτ_nn
          (Nat.zero_le N₂) (P := Pu) (M := M_u) (L := L_uτ)
          (by rw [Nat.cast_zero, zero_mul, hN2τ]; exact hu_int)
          (fun τ hτ ↦ by rw [Nat.cast_zero, zero_mul, hN2τ] at hτ; exact h_bdd τ hτ)
          (fun j hj hno x₁ hx₁ x₂ hx₂ ↦ pw_lip_cell hh_pos.le le_rfl hN2τ.le hu_lip hj hno hx₁ hx₂)
        rw [hy1_eq]
        exact hq.trans (mul_le_mul_of_nonneg_right (by
          rw [Nat.cast_zero, sub_zero, hN2τ]
          exact (by gcongr : 3 / 2 * L_uτ * τ_max + 4 * (Pu.card : ℝ) * M_u ≤
            3 / 2 * L_uτ * τ_max + 4 * (N_Pu : ℝ) * M_u).trans hCqu) hh_pos.le)
      have hY1_tail : |h * (U m N₂ / 2)| ≤ Eu_m + M_u * h := by
        have hU_N2 : |U m N₂| ≤ |U m N₂ - u tm ((N₂ : ℝ) * h)| + M_u := by
          have h1 : |U m N₂| ≤ |U m N₂ - u tm ((N₂ : ℝ) * h)| + |u tm ((N₂ : ℝ) * h)| := by
            simpa using abs_add_le (U m N₂ - u tm ((N₂ : ℝ) * h)) (u tm ((N₂ : ℝ) * h))
          have h2 : |u tm ((N₂ : ℝ) * h)| ≤ M_u :=
            h_bdd ((N₂ : ℝ) * h) ⟨by positivity, hN2τ.le⟩
          linarith
        have hlast := half_mul_abs_last_le_discreteTrap hh_pos.le hN₂_pos
          (fun j ↦ U m j - u tm ((j : ℝ) * h))
        have htail_abs : |h * (U m N₂ / 2)| = h * (|U m N₂| / 2) := by
          rw [abs_mul, abs_of_pos hh_pos, abs_div, show |(2 : ℝ)| = 2 by norm_num]
        have hdiv : h * (|U m N₂| / 2) ≤
            h * (|U m N₂ - u tm ((N₂ : ℝ) * h)| / 2) + h * (M_u / 2) := by
          have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hU_N2 zero_le_two) hh_pos.le
          linarith
        have hMu_half : h * (M_u / 2) ≤ M_u * h := by nlinarith [hh_pos.le, hMu_nn]
        dsimp only [Eu_m] at *; linarith
      have hY1_e : |Y1n - y1| ≤ 2 * Eu_m + (C_q_u + M_u) * h := by
        have htri : |Y1n - y1| ≤
            |discreteTrap h 0 N₂ (U m) - Q₂| + |Q₂ - y1| + |h * (U m N₂ / 2)| := by
          rw [hY1_split, show discreteTrap h 0 N₂ (U m) + h * (U m N₂ / 2) - y1 =
            (discreteTrap h 0 N₂ (U m) - y1) + h * (U m N₂ / 2) by ring]
          have h1 := abs_add_le (discreteTrap h 0 N₂ (U m) - y1) (h * (U m N₂ / 2))
          have h2 := abs_sub_le (discreteTrap h 0 N₂ (U m)) Q₂ y1
          linarith
        linarith
      exact ⟨hY1_e, hY2_e⟩
  have hfn_e : |X m * (r - a * X m + s * Y1n - b * Y2n) - c| ≤
      C_x1 * E_m + R_num * (|s| + |b|) * (C_q_u + M_u) * h := by
    have halg : X m * (r - a * X m + s * Y1n - b * Y2n) - c =
        (X m - x tm) * (r - a * (X m + x tm) + s * y1 - b * y2) +
          X m * (s * (Y1n - y1) - b * (Y2n - y2)) := by
      dsimp [c, y1, y2]; rw [preyRhs_apply, preyGrowthRate_apply]; ring
    have ht1 : |(X m - x tm) * (r - a * (X m + x tm) + s * y1 - b * y2)| ≤ C_x1 * |X m - x tm| := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans_eq (mul_comm _ _)
      have h1 : |r - a * (X m + x tm) + s * y1 - b * y2| ≤
          |r| + |a| * (|X m| + |x tm|) + |s| * |y1| + |b| * |y2| := by
        have hA := abs_sub (r - a * (X m + x tm) + s * y1) (b * y2)
        have hB := abs_add_le (r - a * (X m + x tm)) (s * y1)
        have hC := abs_sub r (a * (X m + x tm))
        have hD := mul_le_mul_of_nonneg_left (abs_add_le (X m) (x tm)) (abs_nonneg a)
        rw [abs_mul b] at hA; rw [abs_mul s] at hB; rw [abs_mul a] at hC
        linarith
      have hax : |a| * (|X m| + |x tm|) ≤ 2 * |a| * R_num :=
        (mul_le_mul_of_nonneg_left (add_le_add hX_R (hsol_tm.1.trans hR_sol))
          (abs_nonneg a)).trans_eq (by ring)
      have hsy : |s| * |y1| ≤ |s| * R_sol := mul_le_mul_of_nonneg_left hy1_b (abs_nonneg s)
      have hby : |b| * |y2| ≤ |b| * R_sol := mul_le_mul_of_nonneg_left hy2_b (abs_nonneg b)
      linarith
    have ht2 : |X m * (s * (Y1n - y1) - b * (Y2n - y2))| ≤
        C_x1 * Eu_m + R_num * (|s| + |b|) * (C_q_u + M_u) * h := by
      have hsb : |s * (Y1n - y1) - b * (Y2n - y2)| ≤
          |s| * (2 * Eu_m + (C_q_u + M_u) * h) + |b| * (2 * Eu_m + (C_q_u + M_u) * h) := by
        calc |s * (Y1n - y1) - b * (Y2n - y2)|
            ≤ |s * (Y1n - y1)| + |b * (Y2n - y2)| := abs_sub _ _
          _ = |s| * |Y1n - y1| + |b| * |Y2n - y2| := by rw [abs_mul, abs_mul]
          _ ≤ |s| * (2 * Eu_m + (C_q_u + M_u) * h) + |b| * (2 * Eu_m + (C_q_u + M_u) * h) :=
              add_le_add (mul_le_mul_of_nonneg_left hY1_e (abs_nonneg s))
                (mul_le_mul_of_nonneg_left hY2_e (abs_nonneg b))
      rw [abs_mul]
      have h1 := mul_le_mul hX_R hsb (abs_nonneg _) hRnum_nn
      have h2 : 2 * R_num * (|s| + |b|) * Eu_m ≤ C_x1 * Eu_m :=
        mul_le_mul_of_nonneg_right hCx1_r hEu_nn
      linarith
    rw [halg]; exact (abs_add_le _ _).trans (by dsimp [E_m]; linarith)
  have hstep_alg : X (m + 1) - x tm1 = (X m - x tm) +
      h * (X m * (r - a * X m + s * Y1n - b * Y2n) - c) - (x tm1 - x tm - h * c) := by
    rw [show X (m + 1) = eulerPreyStep r a s b h N₁ N₂ (X m) (U m) from
      eulerPrey_succ r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ m,
      eulerPreyStep_apply]; ring
  have hh_fn : |h * (X m * (r - a * X m + s * Y1n - b * Y2n) - c)| ≤
      h * (C_x1 * E_m + R_num * (|s| + |b|) * (C_q_u + M_u) * h) := by
    rw [abs_mul, abs_of_pos hh_pos]; exact mul_le_mul_of_nonneg_left hfn_e hh_pos.le
  calc |X (m + 1) - x tm1|
      ≤ |(X m - x tm) + h * (X m * (r - a * X m + s * Y1n - b * Y2n) - c)| +
          |x tm1 - x tm - h * c| := by rw [hstep_alg]; exact abs_sub _ _
    _ ≤ (|X m - x tm| + |h * (X m * (r - a * X m + s * Y1n - b * Y2n) - c)|) +
          |x tm1 - x tm - h * c| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |X m - x tm| + h * (C_x1 * E_m + R_num * (|s| + |b|) * (C_q_u + M_u) * h) +
          L_f1 * h ^ 2 := add_le_add (add_le_add le_rfl hh_fn) hmvt'
    _ ≤ |X m - x tm| + C_x1 * h * E_m + C_x2 * h ^ 2 := by
          have h2 := mul_le_mul_of_nonneg_right hCx2 (sq_nonneg h)
          linarith

private lemma eulerTrajectory_bd_step
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hτ0 : 0 ≤ τ_0max)
    (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0) (hμB_cont : ContinuousOn μ_B (Ici 0))
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u)
    {R_sol R_num B_max L_B L_b M_bu L_buτ C_q_b C_b1 C_b2 : ℝ} {N_Pbu : ℕ} {Pbu : Finset ℝ}
    (hR_sol : R_sol ≤ R_num) (hLB_nn : 0 ≤ L_B)
    (hLbuτ_nn : 0 ≤ L_buτ) (hPbu_c : Pbu.card ≤ N_Pbu)
    (hbr_bdd : ∀ ⦃w τ⦄, |w| ≤ R_sol → τ ∈ Icc 0 (maxAge τ_0max T_1) →
      |birthRate k ζ ν τ_star B_tilde w τ| ≤ B_max)
    (hbr_lip : ∀ ⦃w₁ w₂ τ⦄, |w₁| ≤ R_num → |w₂| ≤ R_num → τ ∈ Icc 0 (maxAge τ_0max T_1) →
      |birthRate k ζ ν τ_star B_tilde w₁ τ - birthRate k ζ ν τ_star B_tilde w₂ τ| ≤
        L_B * |w₁ - w₂|)
    (hCqb : 3 / 2 * L_buτ * maxAge τ_0max T_1 + 4 * (N_Pbu : ℝ) * M_bu ≤ C_q_b)
    (hCb1_l : L_B * R_num ≤ C_b1) (hCb1_r : B_max ≤ C_b1) (hCb2 : C_q_b + L_b ≤ C_b2)
    {h : ℝ} {N₁ N₂ m : ℕ} (hh_pos : 0 < h) (hN2τ : (N₂ : ℝ) * h = maxAge τ_0max T_1)
    (hm1 : ((m + 1 : ℕ) : ℝ) * h ≤ T_1) (hx_tm : |x ((m : ℝ) * h)| ≤ R_sol)
    (hbex_lip : |(if (m : ℝ) * h = 0 then
        ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ else u ((m : ℝ) * h) 0) -
        u (((m + 1 : ℕ) : ℝ) * h) 0| ≤ L_b * h)
    (hbu_int : IntervalIntegrable
      (fun τ ↦ birthRate k ζ ν τ_star B_tilde (x ((m : ℝ) * h)) τ * u ((m : ℝ) * h) τ)
      volume 0 (maxAge τ_0max T_1))
    (hbu_bdd : ∀ τ ∈ Icc 0 (maxAge τ_0max T_1),
      |birthRate k ζ ν τ_star B_tilde (x ((m : ℝ) * h)) τ * u ((m : ℝ) * h) τ| ≤ M_bu)
    (hbu_lip : ∀ τ₁ ∈ Icc 0 (maxAge τ_0max T_1), ∀ τ₂ ∈ Icc 0 (maxAge τ_0max T_1),
      τ₁ ≤ τ₂ → (∀ p ∈ Pbu, p ∉ Icc τ₁ τ₂) →
        |birthRate k ζ ν τ_star B_tilde (x ((m : ℝ) * h)) τ₁ * u ((m : ℝ) * h) τ₁ -
          birthRate k ζ ν τ_star B_tilde (x ((m : ℝ) * h)) τ₂ * u ((m : ℝ) * h) τ₂| ≤
          L_buτ * |τ₁ - τ₂|)
    (hX_R : |eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ m| ≤ R_num)
    (hU_abs : discreteAbsNorm h N₂
      (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ m) ≤ R_num) :
    let X := eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
    let U := eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
    let E_m := |X m - x ((m : ℝ) * h)| +
      discreteTrap h 0 N₂ (fun j ↦ |U m j - u ((m : ℝ) * h) ((j : ℝ) * h)|)
    |U (m + 1) 0 - u (((m + 1 : ℕ) : ℝ) * h) 0| ≤ C_b1 * E_m + C_b2 * h := by
  intro X U E_m
  set tm : ℝ := (m : ℝ) * h
  set tm1 : ℝ := ((m + 1 : ℕ) : ℝ) * h
  set τ_max : ℝ := maxAge τ_0max T_1
  let br := birthRate k ζ ν τ_star B_tilde
  let b_ex_tm := if tm = 0 then ∫ τ in Ici 0, br x₀ τ * u₀ τ else u tm 0
  have hmax_nn : 0 ≤ τ_max := hN2τ ▸ mul_nonneg (Nat.cast_nonneg N₂) hh_pos.le
  have htm_le : tm ≤ tm1 := by dsimp [tm, tm1]; gcongr; exact m.le_succ
  have htm_T1 : tm ≤ T_1 := htm_le.trans hm1
  have htm_Icc : tm ∈ Icc 0 T_1 := ⟨by positivity, htm_T1⟩
  have hU0_eq : U (m + 1) 0 = discreteBirth k ζ ν τ_star B_tilde h N₂ (X m) (U m) := by
    dsimp [U]; rw [eulerPredator_succ, eulerPredatorStep_zero]
  have hbex_int : b_ex_tm = ∫ τ in Icc 0 τ_max, br (x tm) τ * u tm τ := by
    have hIci : b_ex_tm = ∫ τ in Ici 0, br (x tm) τ * u tm τ := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp only [tm, Nat.cast_zero, zero_mul, b_ex_tm, ↓reduceIte, hsol.prey_init]
        exact setIntegral_congr_fun measurableSet_Ici fun τ hτ ↦ by rw [hsol.predator_init hτ]
      · have htm_pos : 0 < tm := mul_pos (Nat.cast_pos.mpr hm_pos) hh_pos
        rw [show b_ex_tm = u tm 0 from ite_eq_right htm_pos.ne']
        exact hsol.renewal_boundary ⟨htm_pos, htm_T1⟩
    rw [hIci, ← Icc_union_Ioi_eq_Ici hmax_nn]
    rw [setIntegral_union
      (disjoint_left.mpr fun _ (h1 : _ ∈ Icc 0 τ_max) (h2 : _ ∈ Ioi τ_max) ↦ not_lt_of_ge h1.2 h2)
      measurableSet_Ioi ((intervalIntegrable_iff_integrableOn_Icc_of_le hmax_nn).mp hbu_int)
      ((integrableOn_zero (μ := volume) (s := Ioi τ_max)).congr_fun
        (fun τ (hτ : τ ∈ Ioi τ_max) ↦ by
          rw [predator_eq_zero_of_gt_maxAge hsol hμB_cont hτ0 hu₀_supp htm_Icc (by
            have hlt : τ_max < τ := hτ
            dsimp [τ_max] at hlt; rw [maxAge_apply] at *; linarith [htm_T1]), mul_zero])
        measurableSet_Ioi)]
    rw [setIntegral_eq_zero_of_forall_eq_zero fun τ (hτ : τ ∈ Ioi τ_max) ↦ by
        rw [predator_eq_zero_of_gt_maxAge hsol hμB_cont hτ0 hu₀_supp htm_Icc (by
          have hlt : τ_max < τ := hτ
          dsimp [τ_max] at hlt; rw [maxAge_apply] at *; linarith [htm_T1]), mul_zero],
      add_zero]
  have hB1 : |discreteBirth k ζ ν τ_star B_tilde h N₂ (X m) (U m) -
      discreteBirth k ζ ν τ_star B_tilde h N₂ (x tm) (U m)| ≤ L_B * R_num * |X m - x tm| := by
    rw [discreteBirth_apply, discreteBirth_apply, ← discreteTrap_sub]
    refine (abs_discreteTrap_le hh_pos.le 0 N₂ _).trans ?_
    have hm0 : discreteTrap h 0 N₂ (fun j ↦ |br (X m) ((j : ℝ) * h) * U m j -
        br (x tm) ((j : ℝ) * h) * U m j|) =
        discreteTrap h 0 N₂ (fun j ↦ |(br (X m) ((j : ℝ) * h) -
          br (x tm) ((j : ℝ) * h)) * U m j|) :=
      discreteTrap_congr h fun _ _ ↦ by rw [sub_mul]
    have hm1 : discreteTrap h 0 N₂ (fun j ↦ |(br (X m) ((j : ℝ) * h) -
        br (x tm) ((j : ℝ) * h)) * U m j|) ≤
        discreteTrap h 0 N₂ (fun j ↦ (L_B * |X m - x tm|) * |U m j|) :=
      discreteTrap_mono hh_pos.le fun j hj ↦ by
        rw [abs_mul]
        have hjh : (j : ℝ) * h ∈ Icc 0 τ_max := ⟨by positivity,
          hN2τ ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2) hh_pos.le⟩
        exact mul_le_mul_of_nonneg_right (hbr_lip hX_R (hx_tm.trans hR_sol) hjh) (abs_nonneg _)
    rw [discreteTrap_const_mul] at hm1
    have hU_abs' : discreteTrap h 0 N₂ (fun j ↦ |U m j|) ≤ R_num := by
      simpa [discreteAbsNorm_apply] using hU_abs
    exact (hm0.trans_le hm1).trans
      ((mul_le_mul_of_nonneg_left hU_abs' (mul_nonneg hLB_nn (abs_nonneg _))).trans_eq (by ring))
  have hB2 : |discreteBirth k ζ ν τ_star B_tilde h N₂ (x tm) (U m) -
      discreteBirth k ζ ν τ_star B_tilde h N₂ (x tm) (fun j ↦ u tm ((j : ℝ) * h))| ≤
      B_max * discreteTrap h 0 N₂ (fun j ↦ |U m j - u tm ((j : ℝ) * h)|) := by
    rw [discreteBirth_apply, discreteBirth_apply, ← discreteTrap_sub]
    refine (abs_discreteTrap_le hh_pos.le 0 N₂ _).trans ?_
    rw [← discreteTrap_const_mul]
    refine discreteTrap_mono hh_pos.le fun j hj ↦ ?_
    rw [← mul_sub, abs_mul]
    have hjh : (j : ℝ) * h ∈ Icc 0 τ_max := ⟨by positivity,
      hN2τ ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2) hh_pos.le⟩
    exact mul_le_mul_of_nonneg_right (hbr_bdd hx_tm hjh) (abs_nonneg _)
  have hB3 : |discreteBirth k ζ ν τ_star B_tilde h N₂ (x tm) (fun j ↦ u tm ((j : ℝ) * h)) -
      b_ex_tm| ≤ C_q_b * h := by
    rw [hbex_int, discreteBirth_apply]
    have hq := abs_discreteTrap_sub_integral_le_of_piecewise
      (f := fun τ ↦ br (x tm) τ * u tm τ) hh_pos hLbuτ_nn (Nat.zero_le N₂) (P := Pbu)
      (M := M_bu) (L := L_buτ) (by rw [Nat.cast_zero, zero_mul, hN2τ]; exact hbu_int)
      (fun τ hτ ↦ hbu_bdd τ (by rwa [Nat.cast_zero, zero_mul, hN2τ] at hτ))
      (fun j hj hno x₁ hx₁ x₂ hx₂ ↦ pw_lip_cell hh_pos.le le_rfl hN2τ.le hbu_lip hj hno hx₁ hx₂)
    rw [Nat.cast_zero, zero_mul, sub_zero, hN2τ] at hq
    have hMbu_nn : 0 ≤ M_bu := (abs_nonneg _).trans (hbu_bdd 0 ⟨le_rfl, hmax_nn⟩)
    exact hq.trans (mul_le_mul_of_nonneg_right
      ((by gcongr : 3 / 2 * L_buτ * τ_max + 4 * (Pbu.card : ℝ) * M_bu ≤
        3 / 2 * L_buτ * τ_max + 4 * (N_Pbu : ℝ) * M_bu).trans hCqb) hh_pos.le)
  rw [hU0_eq]
  have htri : |discreteBirth k ζ ν τ_star B_tilde h N₂ (X m) (U m) - u tm1 0| ≤
      |discreteBirth k ζ ν τ_star B_tilde h N₂ (X m) (U m) -
        discreteBirth k ζ ν τ_star B_tilde h N₂ (x tm) (U m)| +
      |discreteBirth k ζ ν τ_star B_tilde h N₂ (x tm) (U m) -
        discreteBirth k ζ ν τ_star B_tilde h N₂ (x tm) (fun j ↦ u tm ((j : ℝ) * h))| +
      |discreteBirth k ζ ν τ_star B_tilde h N₂ (x tm) (fun j ↦ u tm ((j : ℝ) * h)) - b_ex_tm| +
      |b_ex_tm - u tm1 0| := by
    linarith [abs_sub_le (discreteBirth k ζ ν τ_star B_tilde h N₂ (X m) (U m))
      (discreteBirth k ζ ν τ_star B_tilde h N₂ (x tm) (U m)) (u tm1 0),
      abs_sub_le (discreteBirth k ζ ν τ_star B_tilde h N₂ (x tm) (U m))
      (discreteBirth k ζ ν τ_star B_tilde h N₂ (x tm) (fun j ↦ u tm ((j : ℝ) * h))) (u tm1 0),
      abs_sub_le (discreteBirth k ζ ν τ_star B_tilde h N₂ (x tm) (fun j ↦ u tm ((j : ℝ) * h)))
      (b_ex_tm) (u tm1 0)]
  have h1 : L_B * R_num * |X m - x tm| +
      B_max * discreteTrap h 0 N₂ (fun j ↦ |U m j - u tm ((j : ℝ) * h)|) ≤ C_b1 * E_m := by
    dsimp [E_m]; exact (add_le_add
      (mul_le_mul_of_nonneg_right hCb1_l (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hCb1_r
        (discreteTrap_nonneg hh_pos.le fun _ _ ↦ abs_nonneg _))).trans_eq (by ring)
  have h2 : (C_q_b + L_b) * h ≤ C_b2 * h := mul_le_mul_of_nonneg_right hCb2 hh_pos.le
  linarith

private lemma eulerTrajectory_char_step
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hμB_cont : ContinuousOn μ_B (Ici 0)) (hx_cont : ContinuousOn x (Icc 0 T_1))
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u)
    {R_num M_u L_x μ_max K_μw K_μτ : ℝ}
    (hMu_nn : 0 ≤ M_u) (hLx_nn : 0 ≤ L_x) (hKμw_nn : 0 ≤ K_μw) (hKμτ_nn : 0 ≤ K_μτ)
    (hd_bdd : ∀ ⦃w τ⦄, |w| ≤ R_num → τ ∈ Icc 0 (maxAge τ_0max T_1) →
      |deathRate g μ_M ρ ν τ_star μ_B w τ| ≤ μ_max)
    (hd_lip : ∀ ⦃w₁ w₂ σ₁ σ₂⦄, |w₁| ≤ R_num → |w₂| ≤ R_num →
      σ₁ ∈ Icc 0 (maxAge τ_0max T_1) → σ₂ ∈ Icc 0 (maxAge τ_0max T_1) →
      |deathRate g μ_M ρ ν τ_star μ_B w₁ σ₁ - deathRate g μ_M ρ ν τ_star μ_B w₂ σ₂| ≤
        K_μw * |w₁ - w₂| + K_μτ * |σ₁ - σ₂|)
    {h : ℝ} {N₁ N₂ m : ℕ} (hh_pos : 0 < h) (hN2τ : (N₂ : ℝ) * h = maxAge τ_0max T_1)
    (hm1 : ((m + 1 : ℕ) : ℝ) * h ≤ T_1) (hμ_le : h * μ_max ≤ 1)
    (hX_R : |eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ m| ≤ R_num)
    (hx_bnd : ∀ ξ ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h), |x ξ| ≤ R_num)
    (hx_step_lip : ∀ ξ ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h),
      |x ((m : ℝ) * h) - x ξ| ≤ L_x * |(m : ℝ) * h - ξ|)
    (hu_bdd : ∀ τ ∈ Icc 0 (maxAge τ_0max T_1), |u ((m : ℝ) * h) τ| ≤ M_u) :
    let X := eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
    let U := eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
    let d_step := M_u * K_μw * h * |X m - x ((m : ℝ) * h)| +
      M_u * (μ_max ^ 2 + K_μw * L_x + K_μτ) * h ^ 2
    ∀ j < N₂, |U (m + 1) (j + 1) - u (((m + 1 : ℕ) : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)| ≤
      (1 + h * μ_max) * |U m j - u ((m : ℝ) * h) ((j : ℝ) * h)| + d_step := by
  intro X U d_step j hj
  set tm : ℝ := (m : ℝ) * h
  set tm1 : ℝ := ((m + 1 : ℕ) : ℝ) * h
  set τ_max : ℝ := maxAge τ_0max T_1
  have htm_le : tm ≤ tm1 := by dsimp [tm, tm1]; gcongr; exact m.le_succ
  have htm_diff : tm1 - tm = h := by dsimp [tm, tm1]; push_cast; ring
  have hjm1 : (j : ℝ) * h ∈ Icc 0 τ_max := ⟨by positivity,
    hN2τ ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hh_pos.le⟩
  have hj1m : ((j + 1 : ℕ) : ℝ) * h ≤ τ_max :=
    hN2τ ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh_pos.le
  let μ_num := deathRate g μ_M ρ ν τ_star μ_B (X m) ((j : ℝ) * h)
  let I_ex := ∫ s in tm..tm1, deathRate g μ_M ρ ν τ_star μ_B (x s) ((j : ℝ) * h + (s - tm))
  have hU_succ : U (m + 1) (j + 1) = U m j * (1 - h * μ_num) := by
    dsimp [U]; rw [eulerPredator_succ]
    exact eulerPredatorStep_succ_of_le k g ζ μ_M ρ ν τ_star B_tilde μ_B h hj (X m) (U m)
  have hu_succ := exact_predator_step_eq hsol hμB_cont hh_pos hm1 (j := j)
  have hSnum : |1 - h * μ_num| ≤ 1 + h * μ_max := (abs_sub 1 (h * μ_num)).trans <| by
    rw [abs_one, abs_mul, abs_of_pos hh_pos]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hd_bdd hX_R hjm1) hh_pos.le)
  have hage_s : ∀ s ∈ Icc tm tm1, (j : ℝ) * h + (s - tm) ∈ Icc 0 τ_max := fun s hs ↦
    ⟨add_nonneg (by positivity) (sub_nonneg.mpr hs.1),
      by push_cast at hj1m; linarith [hs.2, htm_diff]⟩
  have hage_cont : ContinuousOn (fun s ↦ (j : ℝ) * h + (s - tm)) (Icc tm tm1) :=
    (continuous_const.add (continuous_id.sub continuous_const)).continuousOn
  have hint_dr : IntervalIntegrable (fun s ↦
      deathRate g μ_M ρ ν τ_star μ_B (x s) ((j : ℝ) * h + (s - tm))) volume tm tm1 :=
    deathRate_intervalIntegrable g μ_M ρ ν τ_star htm_le
      (hx_cont.mono (Icc_subset_Icc (by positivity) hm1)) hage_cont
      (fun s hs ↦ (hage_s s hs).1) hμB_cont
  have hI_bd : |I_ex| ≤ h * μ_max :=
    (intervalIntegral.abs_integral_le_integral_abs htm_le).trans
      ((intervalIntegral.integral_mono_on (g := fun _ ↦ μ_max) htm_le hint_dr.abs
        intervalIntegrable_const fun s hs ↦ hd_bdd (hx_bnd s hs) (hage_s s hs)).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, htm_diff]))
  have hexp_rem : |Real.exp (-I_ex) - (1 - I_ex)| ≤ h ^ 2 * μ_max ^ 2 := by
    have h1 := abs_exp_neg_sub_one_sub_le (h := 1) (μ := I_ex) (μ_max := h * μ_max)
      zero_le_one hI_bd (by simpa using hμ_le)
    simp only [neg_mul, one_mul, one_pow] at h1
    exact h1.trans_eq (by ring)
  have hI_diff : |h * μ_num - I_ex| ≤ K_μw * h * |X m - x tm| + (K_μw * L_x + K_μτ) * h ^ 2 := by
    rw [show h * μ_num = ∫ _ in tm..tm1, μ_num by
      rw [intervalIntegral.integral_const, smul_eq_mul, htm_diff],
      ← intervalIntegral.integral_sub intervalIntegrable_const hint_dr]
    refine (intervalIntegral.abs_integral_le_integral_abs htm_le).trans <|
      (intervalIntegral.integral_mono_on
        (g := fun _ ↦ K_μw * |X m - x tm| + (K_μw * L_x + K_μτ) * h)
        htm_le (intervalIntegrable_const.sub hint_dr).abs
        intervalIntegrable_const fun s hs ↦ ?_).trans_eq (by
          rw [intervalIntegral.integral_const, smul_eq_mul, htm_diff]; ring)
    have hdl := hd_lip hX_R (hx_bnd s hs) hjm1 (hage_s s hs)
    have hXs : |X m - x s| ≤ |X m - x tm| + L_x * h := (abs_sub_le (X m) (x tm) (x s)).trans
      (add_le_add le_rfl ((hx_step_lip s hs).trans (mul_le_mul_of_nonneg_left (by
        rw [abs_of_nonpos (sub_nonpos.mpr hs.1)]; linarith [hs.2, htm_diff]) hLx_nn)))
    have hσs : |(j : ℝ) * h - ((j : ℝ) * h + (s - tm))| ≤ h := by
      rw [show (j : ℝ) * h - ((j : ℝ) * h + (s - tm)) = -(s - tm) by ring, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2, htm_diff]
    have h1 := mul_le_mul_of_nonneg_left hXs hKμw_nn
    have h2 := mul_le_mul_of_nonneg_left hσs hKμτ_nn
    linarith
  have hS_diff : |(1 - h * μ_num) - Real.exp (-I_ex)| ≤
      K_μw * h * |X m - x tm| + (μ_max ^ 2 + K_μw * L_x + K_μτ) * h ^ 2 := by
    rw [show (1 - h * μ_num) - Real.exp (-I_ex) =
      (1 - I_ex - Real.exp (-I_ex)) - (h * μ_num - I_ex) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_sub_comm (1 - I_ex) (Real.exp (-I_ex))]
    linarith
  have hu_m : |u tm ((j : ℝ) * h)| ≤ M_u := hu_bdd ((j : ℝ) * h) hjm1
  have hmul_alg : U (m + 1) (j + 1) - u tm1 (((j + 1 : ℕ) : ℝ) * h) =
      (U m j - u tm ((j : ℝ) * h)) * (1 - h * μ_num) +
        u tm ((j : ℝ) * h) * ((1 - h * μ_num) - Real.exp (-I_ex)) := by
    rw [hU_succ, hu_succ]; change _ - u tm ((j : ℝ) * h) * Real.exp (-I_ex) = _; ring
  rw [hmul_alg]
  refine (abs_add_le _ _).trans (add_le_add (by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hSnum (abs_nonneg _)).trans_eq (mul_comm _ _))
    ?_)
  rw [abs_mul]
  exact (mul_le_mul hu_m hS_diff (abs_nonneg _) hMu_nn).trans_eq (by dsimp [d_step]; ring)

private lemma eulerTrajectory_exp_ind {C₁ C₂ h tm tm1 Φm : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (hh : 0 ≤ h) (htm : tm1 - tm = h)
    (hΦ : Φm ≤ (Real.exp (C₁ * tm) - 1) * (C₂ / C₁) * h) :
    (1 + C₁ * h) * Φm + C₂ * h ^ 2 ≤ (Real.exp (C₁ * tm1) - 1) * (C₂ / C₁) * h := by
  have hC1ne : C₁ ≠ 0 := hC₁.ne'
  have hexp_mul : (1 + C₁ * h) * ((Real.exp (C₁ * tm) - 1) * (C₂ / C₁) * h) + C₂ * h ^ 2 =
      ((1 + C₁ * h) * Real.exp (C₁ * tm) - 1) * (C₂ / C₁) * h := by field_simp; ring
  have hexp_le : (1 + C₁ * h) * Real.exp (C₁ * tm) ≤ Real.exp (C₁ * tm1) :=
    (mul_le_mul_of_nonneg_right ((add_comm 1 (C₁ * h)).trans_le (Real.add_one_le_exp (C₁ * h)))
      (Real.exp_pos _).le).trans_eq (by
      rw [← Real.exp_add, show C₁ * h + C₁ * tm = C₁ * tm1 by rw [← htm]; ring])
  refine (add_le_add (mul_le_mul_of_nonneg_left hΦ (by positivity)) le_rfl).trans ?_
  rw [hexp_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hexp_le 1)
    (div_nonneg hC₂ hC₁.le)) hh

private lemma eulerTrajectory_phi_step
    {h μ_max C_x1 C_x2 C_u1 C_u2 C_b1 C_b2 C₁ C₂ x_m u_m b_m x_m1 u_m1 b_m1 sd : ℝ}
    (hh : 0 ≤ h) (hμmax : 0 ≤ μ_max) (hCx1 : 0 ≤ C_x1) (hCu1 : 0 ≤ C_u1) (hCb1 : 0 ≤ C_b1)
    (hC₁ : μ_max + C_x1 + C_u1 + 3 / 2 * C_b1 + 1 = C₁)
    (hC₂ : C_x2 + C_u2 + 3 / 2 * C_b2 = C₂)
    (hxm : 0 ≤ x_m) (hum : 0 ≤ u_m) (hbm : 0 ≤ b_m)
    (hX : x_m1 ≤ x_m + C_x1 * h * (x_m + u_m) + C_x2 * h ^ 2)
    (hbd : b_m1 ≤ C_b1 * (x_m + u_m) + C_b2 * h)
    (htrap : u_m1 ≤ h * (b_m1 / 2) + (1 + h * μ_max) * u_m + h * ((1 + h * μ_max) * b_m / 2) + sd)
    (hA0 : h * ((1 + h * μ_max) * b_m / 2) ≤ h * b_m)
    (hsd : sd ≤ C_u1 * h * (x_m + u_m) + C_u2 * h ^ 2) :
    (x_m1 + u_m1) + h * b_m1 ≤ (1 + C₁ * h) * ((x_m + u_m) + h * b_m) + C₂ * h ^ 2 := by
  have h1 : x_m1 + u_m1 + h * b_m1 ≤ x_m + (1 + h * μ_max) * u_m + h * b_m +
      (C_x1 + C_u1) * h * (x_m + u_m) + 3 / 2 * h * b_m1 + (C_x2 + C_u2) * h ^ 2 := by
    linarith
  have h2 : 3 / 2 * h * b_m1 ≤ 3 / 2 * C_b1 * h * (x_m + u_m) + 3 / 2 * C_b2 * h ^ 2 := by
    have := mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ 3 / 2 * h)
    linarith
  have h3 : x_m + (1 + h * μ_max) * u_m + h * b_m ≤ (1 + h * μ_max) * ((x_m + u_m) + h * b_m) := by
    have ha : 0 ≤ h * μ_max * x_m := mul_nonneg (mul_nonneg hh hμmax) hxm
    have hb : 0 ≤ h * μ_max * (h * b_m) := mul_nonneg (mul_nonneg hh hμmax) (mul_nonneg hh hbm)
    linarith
  have h4 : (C_x1 + C_u1 + 3 / 2 * C_b1) * h * (x_m + u_m) ≤
      (C_x1 + C_u1 + 3 / 2 * C_b1) * h * ((x_m + u_m) + h * b_m) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hh hbm))
      (mul_nonneg (by linarith) hh)
  have hΦ_nn : 0 ≤ h * ((x_m + u_m) + h * b_m) :=
    mul_nonneg hh (add_nonneg (add_nonneg hxm hum) (mul_nonneg hh hbm))
  have hC₁_split : (1 + C₁ * h) * ((x_m + u_m) + h * b_m) + C₂ * h ^ 2 =
      (1 + h * μ_max) * ((x_m + u_m) + h * b_m) +
        (C_x1 + C_u1 + 3 / 2 * C_b1) * h * ((x_m + u_m) + h * b_m) +
        h * ((x_m + u_m) + h * b_m) + (C_x2 + C_u2 + 3 / 2 * C_b2) * h ^ 2 := by
    rw [← hC₁, ← hC₂]; ring
  linarith

private lemma eulerTrajectory_l1_step
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u)
    {M_u L_uτ C_q_int A_nodal : ℝ} {N_Pu : ℕ} {Pun : Finset ℝ}
    (hLuτ_nn : 0 ≤ L_uτ) (hPu_c : Pun.card ≤ N_Pu)
    (hCqint : 2 * L_uτ * maxAge τ_0max T_1 + 4 * (N_Pu : ℝ) * M_u ≤ C_q_int)
    {h : ℝ} {N₁ N₂ n : ℕ} (hh_pos : 0 < h)
    (hN2τ : (N₂ : ℝ) * h = maxAge τ_0max T_1) (hn : (n : ℝ) * h ≤ T_1)
    (hun_int : IntervalIntegrable (u ((n : ℝ) * h)) volume 0 (maxAge τ_0max T_1))
    (hn_bdd : ∀ τ ∈ Icc 0 (maxAge τ_0max T_1), |u ((n : ℝ) * h) τ| ≤ M_u)
    (hun_lip : ∀ τ₁ ∈ Icc 0 (maxAge τ_0max T_1), ∀ τ₂ ∈ Icc 0 (maxAge τ_0max T_1),
      τ₁ ≤ τ₂ → (∀ p ∈ Pun, p ∉ Icc τ₁ τ₂) → |u ((n : ℝ) * h) τ₁ - u ((n : ℝ) * h) τ₂| ≤
        L_uτ * |τ₁ - τ₂|)
    (hEn : |eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n -
        x ((n : ℝ) * h)| +
      discreteTrap h 0 N₂ (fun j ↦ |eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B
        h N₁ N₂ x₀ u₀ n j - u ((n : ℝ) * h) ((j : ℝ) * h)|) ≤ A_nodal * h) :
    ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n -
      exactStateLp ((N₂ : ℝ) * h) (x ((n : ℝ) * h)) (u ((n : ℝ) * h))‖ ≤
        (A_nodal + C_q_int) * h := by
  let X := eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
  let U := eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
  set tn : ℝ := (n : ℝ) * h
  have htn_Icc : tn ∈ Icc 0 T_1 := ⟨by positivity, hn⟩
  have hu_lin_int : IntegrableOn (piecewiseLinearAge h N₂ (U n)) (Icc 0 ((N₂ : ℝ) * h)) volume :=
    (continuousOn_piecewiseLinearAge h N₂ (U n)).integrableOn_Icc
  have hu_ex_int : IntegrableOn (u tn) (Icc 0 ((N₂ : ℝ) * h)) volume :=
    hN2τ ▸ ((hsol.integrableOn htn_Icc).mono_set Icc_subset_Ici_self)
  rw [eulerTrajectoryLp_apply, ← exactStateLp_piecewiseLinearAge_eq h N₂ (X n) (U n),
    norm_exactStateLp_sub_eq hu_lin_int hu_ex_int]
  set u_intp := piecewiseLinearAge h N₂ (fun j ↦ u tn ((j : ℝ) * h))
  have hint_tri : ∫ τ in Icc 0 ((N₂ : ℝ) * h), |piecewiseLinearAge h N₂ (U n) τ - u tn τ| ≤
      discreteTrap h 0 N₂ (fun j ↦ |U n j - u tn ((j : ℝ) * h)|) + C_q_int * h := by
    have hi_diff : IntegrableOn (fun τ ↦ |piecewiseLinearAge h N₂ (U n) τ - u tn τ|)
        (Icc 0 ((N₂ : ℝ) * h)) volume := (hu_lin_int.sub hu_ex_int).norm
    have hi_1 : IntegrableOn (piecewiseLinearAge h N₂ (fun j ↦ |U n j - u tn ((j : ℝ) * h)|))
        (Icc 0 ((N₂ : ℝ) * h)) volume :=
      (continuousOn_piecewiseLinearAge h N₂ _).integrableOn_Icc
    have hi_2 : IntegrableOn (fun τ ↦ |u_intp τ - u tn τ|) (Icc 0 ((N₂ : ℝ) * h)) volume :=
      ((continuousOn_piecewiseLinearAge h N₂ _).integrableOn_Icc.sub hu_ex_int).norm
    have hmono := integral_mono hi_diff (hi_1.add hi_2) fun τ ↦
      (abs_sub_le (piecewiseLinearAge h N₂ (U n) τ) (u_intp τ) (u tn τ)).trans
        (add_le_add (abs_piecewiseLinearAge_sub_le h N₂ (U n) (fun j ↦ u tn ((j : ℝ) * h)) τ)
          le_rfl)
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hi_1 hi_2] at hmono
    have hpart1 : (∫ τ in Icc 0 ((N₂ : ℝ) * h),
        piecewiseLinearAge h N₂ (fun j ↦ |U n j - u tn ((j : ℝ) * h)|) τ) =
        discreteTrap h 0 N₂ (fun j ↦ |U n j - u tn ((j : ℝ) * h)|) := by
      simpa using integral_piecewiseLinearAge_Icc (fun j ↦ |U n j - u tn ((j : ℝ) * h)|) hh_pos
        (Nat.zero_le N₂) le_rfl
    have hpart2 : (∫ τ in Icc 0 ((N₂ : ℝ) * h), |u_intp τ - u tn τ|) ≤ C_q_int * h := by
      have hiq := integral_abs_piecewiseLinearAge_sub_le_of_piecewise (f := u tn) hh_pos
        hLuτ_nn (P := Pun) (M := M_u) (L := L_uτ) (hN2τ ▸ hun_int)
        (fun τ hτ ↦ hn_bdd τ (hN2τ ▸ hτ))
        (fun j hj hno x₁ hx₁ x₂ hx₂ ↦ pw_lip_cell hh_pos.le le_rfl hN2τ.le hun_lip hj hno hx₁ hx₂)
      have hτmax_nn : 0 ≤ maxAge τ_0max T_1 :=
        hN2τ ▸ mul_nonneg (Nat.cast_nonneg N₂) hh_pos.le
      have hMu_nn : 0 ≤ M_u := (abs_nonneg _).trans (hn_bdd 0 ⟨le_rfl, hτmax_nn⟩)
      have hC_sub : 2 * L_uτ * ((N₂ : ℝ) * h) + 4 * (Pun.card : ℝ) * M_u ≤ C_q_int := by
        rw [hN2τ]
        exact (by gcongr : 2 * L_uτ * maxAge τ_0max T_1 + 4 * (Pun.card : ℝ) * M_u ≤
          2 * L_uτ * maxAge τ_0max T_1 + 4 * (N_Pu : ℝ) * M_u).trans hCqint
      exact hiq.trans (mul_le_mul_of_nonneg_right hC_sub hh_pos.le)
    linarith
  linarith

/-- Explicit mesh-independent `O(h)` convergence bound for the Forward-Euler + Trapezoidal scheme:
for all commensurable meshes `N₁ * h = τ_star`, `N₂ * h = maxAge τ_0max T_1` with `0 < h ≤ h_max`,
both the composite-trapezoidal nodal discrepancy and the `PreyPredatorSpace ((N₂ : ℝ) * h)` norm
error are bounded by `A_nodal * h` and `A * h`, respectively, for every step `n * h ≤ T_1`. -/
theorem eulerTrajectory_error_le
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T_1) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hB_smooth : IsPiecewiseSmoothOn B_tilde 0 (maxAge τ_0max T_1))
    (hμB_cont : ContinuousOn μ_B (Ici 0))
    (hμB_smooth : IsPiecewiseSmoothOn μ_B 0 (maxAge τ_0max T_1))
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u) :
    ∃ h_max A_nodal A : ℝ, 0 < h_max ∧ 0 ≤ A_nodal ∧ 0 ≤ A ∧
      ∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → h ≤ h_max → 0 < N₂ →
        (N₁ : ℝ) * h = τ_star → (N₂ : ℝ) * h = maxAge τ_0max T_1 →
        ∀ n : ℕ, (n : ℝ) * h ≤ T_1 →
          let X := eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
          let U := eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
          |X n - x ((n : ℝ) * h)| +
            discreteTrap h 0 N₂ (fun j ↦ |U n j - u ((n : ℝ) * h) ((j : ℝ) * h)|) ≤
              A_nodal * h ∧
          ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n -
            exactStateLp ((N₂ : ℝ) * h) (x ((n : ℝ) * h)) (u ((n : ℝ) * h))‖ ≤ A * h := by
  set τ_max := maxAge τ_0max T_1
  have hmax_nn : 0 ≤ τ_max := by dsimp [τ_max]; rw [maxAge_apply]; linarith
  obtain ⟨R_sol, _, L_x, L_b, _, L_f1, hR_nn, _, hLx_nn, hLb_nn, _, hLf1_nn,
      hsol_bds, hx_lip, hb_lip, _, hrf_lip⟩ :=
    lipschitz_renewal_and_l1_of_isCharacteristicSolution hT hτ_star hτ0 hu₀_smooth hu₀_supp
      hB_smooth hμB_cont hμB_smooth hsol
  obtain ⟨M_u, M_bu, L_uτ, L_buτ, N_Pu, N_Pbu, hMu_nn, hMbu_nn, hLuτ_nn, hLbuτ_nn, hsp_pw⟩ :=
    spatial_piecewise_lipschitz_of_isCharacteristicSolution hT hτ_star hτ0 hu₀_smooth hu₀_supp
      hB_smooth hμB_cont hμB_smooth hsol
  obtain ⟨B₀, _, _, hB₀_nn, _, _, _, _, hB_bdd, _⟩ := hB_smooth.exists_jumpSet_lipschitz hmax_nn
  obtain ⟨M_μB, L_μB, L_φ, hμ_bd⟩ :=
    continuousOn_muB_and_phi_bounds (ν := ν) (τ_star := τ_star) hmax_nn hμB_cont hμB_smooth
  have ⟨hMμB_nn, hLφ_nn, hLμB_nn, _, hμB_bdd, _, _⟩ := (deathKernelBound_iff ..).mp hμ_bd
  have hx_cont := continuousOn_prey_of_isCharacteristicSolution hsol
  let R_num := R_sol + 2
  have hRnum_pos : 0 < R_num := by dsimp [R_num]; linarith
  let C_q_u := 3 / 2 * L_uτ * τ_max + 4 * (N_Pu : ℝ) * M_u
  let C_q_b := 3 / 2 * L_buτ * τ_max + 4 * (N_Pbu : ℝ) * M_bu
  let C_q_int := 2 * L_uτ * τ_max + 4 * (N_Pu : ℝ) * M_u
  let C_x1 := max (|r| + 2 * |a| * R_num + (|s| + |b|) * R_sol) (2 * R_num * (|s| + |b|))
  let C_x2 := R_num * (|s| + |b|) * (C_q_u + M_u) + L_f1
  let B_max := |k| * R_sol + B₀ * (1 + Real.exp (|ζ| * R_sol))
  let L_B := |k| + B₀ * |ζ| * Real.exp (|ζ| * R_num)
  let C_b1 := max (L_B * R_num) B_max
  let C_b2 := C_q_b + L_b
  let μ_max := |g| * R_num + M_μB + |μ_M| * Real.exp (|ρ| * R_num)
  let K_μw := |g| + |μ_M| * |ρ| * Real.exp (|ρ| * R_num)
  let K_μτ := |g| * R_num * L_φ + L_μB
  let C_u1 := τ_max * M_u * K_μw
  let C_u2 := τ_max * M_u * (μ_max ^ 2 + K_μw * L_x + K_μτ)
  let C₁ := μ_max + C_x1 + C_u1 + 3 / 2 * C_b1 + 1
  let C₂ := C_x2 + C_u2 + 3 / 2 * C_b2
  have hC₁_eq : μ_max + C_x1 + C_u1 + 3 / 2 * C_b1 + 1 = C₁ := rfl
  have hC₂_eq : C_x2 + C_u2 + 3 / 2 * C_b2 = C₂ := rfl
  have hCqu : 0 ≤ C_q_u := by dsimp [C_q_u]; positivity
  have hCqb : 0 ≤ C_q_b := by dsimp [C_q_b]; positivity
  have hCqint : 0 ≤ C_q_int := by dsimp [C_q_int]; positivity
  have hCx1 : 0 ≤ C_x1 := (by positivity : 0 ≤ 2 * R_num * (|s| + |b|)).trans (le_max_right _ _)
  have hCx2 : 0 ≤ C_x2 := by dsimp [C_x2]; positivity
  have hBmax : 0 ≤ B_max := by dsimp [B_max]; positivity
  have hLB : 0 ≤ L_B := by dsimp [L_B]; positivity
  have hCb1 : 0 ≤ C_b1 := hBmax.trans (le_max_right _ _)
  have hCb2 : 0 ≤ C_b2 := by dsimp [C_b2]; positivity
  have hμmax : 0 ≤ μ_max := by dsimp [μ_max]; positivity
  have hKμw : 0 ≤ K_μw := by dsimp [K_μw]; positivity
  have hKμτ : 0 ≤ K_μτ := by dsimp [K_μτ]; positivity
  have hCu1 : 0 ≤ C_u1 := by dsimp [C_u1]; positivity
  have hCu2 : 0 ≤ C_u2 := by dsimp [C_u2]; positivity
  have hC₁ : 0 < C₁ := by dsimp [C₁]; linarith
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  let A_nodal := (Real.exp (C₁ * T_1) - 1) * (C₂ / C₁)
  have hAnodal : 0 ≤ A_nodal :=
    mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (div_nonneg hC₂ hC₁.le)
  let h_max := min 1 (min (1 / (C_q_u + 1)) (min (1 / (μ_max + 1)) (1 / (A_nodal + 1))))
  have hhmax_pos : 0 < h_max := lt_min zero_lt_one (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  refine ⟨h_max, A_nodal, A_nodal + C_q_int, hhmax_pos, hAnodal, add_nonneg hAnodal hCqint,
    fun {h N₁ N₂} hh_pos hh_le hN₂_pos hN1τ hN2τ n hn ↦ ?_⟩
  have hq_le : C_q_u * h ≤ 1 := by
    have hh_cq : h ≤ 1 / (C_q_u + 1) := hh_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc C_q_u * h ≤ C_q_u * (1 / (C_q_u + 1)) := mul_le_mul_of_nonneg_left hh_cq hCqu
      _ ≤ (C_q_u + 1) * (1 / (C_q_u + 1)) := by gcongr; linarith
      _ = 1 := mul_one_div_cancel (by linarith)
  have hμ_le : h * μ_max ≤ 1 := by
    have hh_μ : h ≤ 1 / (μ_max + 1) :=
      hh_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc h * μ_max ≤ (1 / (μ_max + 1)) * μ_max := mul_le_mul_of_nonneg_right hh_μ hμmax
      _ ≤ (1 / (μ_max + 1)) * (μ_max + 1) := by gcongr; linarith
      _ = 1 := one_div_mul_cancel (by linarith)
  have hA_le : A_nodal * h ≤ 1 := by
    have hh_A : h ≤ 1 / (A_nodal + 1) :=
      hh_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc A_nodal * h ≤ A_nodal * (1 / (A_nodal + 1)) := mul_le_mul_of_nonneg_left hh_A hAnodal
      _ ≤ (A_nodal + 1) * (1 / (A_nodal + 1)) := by gcongr; linarith
      _ = 1 := mul_one_div_cancel (by linarith)
  let X := eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
  let U := eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
  let E m := |X m - x ((m : ℝ) * h)| +
    discreteTrap h 0 N₂ (fun j ↦ |U m j - u ((m : ℝ) * h) ((j : ℝ) * h)|)
  let E_bd m := |U m 0 - u ((m : ℝ) * h) 0|
  let Φ m := E m + h * E_bd m
  have hΦ_nonneg (m : ℕ) : 0 ≤ Φ m := add_nonneg (add_nonneg (abs_nonneg _)
    (discreteTrap_nonneg hh_pos.le fun _ _ ↦ abs_nonneg _)) (mul_nonneg hh_pos.le (abs_nonneg _))
  have hΦ_bound : ∀ m : ℕ, (m : ℝ) * h ≤ T_1 →
      Φ m ≤ (Real.exp (C₁ * ((m : ℝ) * h)) - 1) * (C₂ / C₁) * h := by
    intro m; induction m with
    | zero =>
      intro _
      have hX0 : X 0 - x ((0 : ℕ) * h) = 0 := by simp [X, hsol.prey_init]
      have hU0 : ∀ j ∈ Finset.Icc 0 N₂, |U 0 j - u ((0 : ℕ) * h) ((j : ℝ) * h)| = 0 := by
        intro j hj
        rw [show U 0 j = u₀ ((j : ℝ) * h) by simp [U, (Finset.mem_Icc.mp hj).2],
          Nat.cast_zero, zero_mul, hsol.predator_init (by positivity), sub_self, abs_zero]
      have hE0 : E 0 = 0 := by
        dsimp [E]; rw [hX0, abs_zero, zero_add, discreteTrap_congr h hU0]
        simp
      have hbd0 : E_bd 0 = 0 := by
        dsimp [E_bd]
        simpa [U] using congrArg abs (sub_eq_zero.mpr (hsol.predator_init le_rfl).symm)
      simp [Φ, hE0, hbd0]
    | succ m ih =>
      intro hm1
      set tm : ℝ := (m : ℝ) * h; set tm1 : ℝ := ((m + 1 : ℕ) : ℝ) * h
      have htm_le : tm ≤ tm1 := by dsimp [tm, tm1]; gcongr; exact m.le_succ
      have htm_T1 : tm ≤ T_1 := htm_le.trans hm1
      have htm_Icc : tm ∈ Icc 0 T_1 := ⟨by positivity, htm_T1⟩
      have htm1_Icc : tm1 ∈ Icc 0 T_1 := ⟨by positivity, hm1⟩
      have htm1_pos : 0 < tm1 := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) hh_pos
      have htm_diff : tm1 - tm = h := by dsimp [tm, tm1]; push_cast; ring
      have hΦm := ih htm_T1
      have hΦm_le_A : Φ m ≤ A_nodal * h := hΦm.trans <|
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htm_T1 hC₁.le)) 1)
          (div_nonneg hC₂ hC₁.le)) hh_pos.le
      have hEm_le_one : E m ≤ 1 := by
        have : 0 ≤ h * E_bd m := mul_nonneg hh_pos.le (abs_nonneg _)
        have := hΦm_le_A.trans hA_le; dsimp [Φ] at this; linarith
      obtain ⟨Pu, Pbu, hPu_c, hPbu_c, hu_int, hbu_int, h_bdd, hu_lip, hbu_lip⟩ :=
        hsp_pw tm htm_Icc
      have hX_R : |X m| ≤ R_num := by
        have hEu_nn : 0 ≤ discreteTrap h 0 N₂ (fun j ↦ |U m j - u tm ((j : ℝ) * h)|) :=
          discreteTrap_nonneg hh_pos.le fun _ _ ↦ abs_nonneg _
        have hXm_err : |X m - x tm| ≤ 1 := by dsimp [E] at hEm_le_one; linarith
        linarith [abs_sub_abs_le_abs_sub (X m) (x tm), (hsol_bds tm htm_Icc).1]
      have hq_abs_u : discreteTrap h 0 N₂ (fun j ↦ |u tm ((j : ℝ) * h)|) ≤ R_sol + 1 := by
        have hq := abs_discreteTrap_sub_integral_le_of_piecewise (f := fun τ ↦ |u tm τ|)
          hh_pos hLuτ_nn (Nat.zero_le N₂) (P := Pu) (M := M_u) (L := L_uτ)
          (by rw [Nat.cast_zero, zero_mul, hN2τ]; exact hu_int.abs)
          (fun τ hτ ↦ by
            rw [Nat.cast_zero, zero_mul, hN2τ] at hτ
            rw [abs_abs]; exact (h_bdd τ hτ).1)
          (fun j hj hno x₁ hx₁ x₂ hx₂ ↦ (abs_abs_sub_abs_le_abs_sub (u tm x₁) (u tm x₂)).trans
            (pw_lip_cell hh_pos.le le_rfl hN2τ.le hu_lip hj hno hx₁ hx₂))
        rw [Nat.cast_zero, zero_mul, sub_zero, hN2τ] at hq
        have hq_le_C : (3 / 2 * L_uτ * τ_max + 4 * (Pu.card : ℝ) * M_u) * h ≤ 1 :=
          (mul_le_mul_of_nonneg_right (by dsimp [C_q_u]; gcongr) hh_pos.le).trans hq_le
        have hint_le : ∫ τ in Icc 0 τ_max, |u tm τ| ≤ R_sol :=
          (setIntegral_mono_set (hsol.integrableOn htm_Icc).norm
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall Icc_subset_Ici_self)).trans (hsol_bds tm htm_Icc).2.1
        linarith [(abs_le.mp hq).2]
      have hU_abs : discreteAbsNorm h N₂ (U m) ≤ R_num := by
        rw [discreteAbsNorm_apply]
        have hmono := discreteTrap_mono hh_pos.le (a_idx := 0) (b_idx := N₂)
          (U := fun j ↦ |U m j|) (V := fun j ↦ |U m j - u tm ((j : ℝ) * h)| + |u tm ((j : ℝ) * h)|)
          fun j _ ↦ by linarith [abs_sub_abs_le_abs_sub (U m j) (u tm ((j : ℝ) * h))]
        rw [discreteTrap_add] at hmono
        have hEm_u : discreteTrap h 0 N₂ (fun j ↦ |U m j - u tm ((j : ℝ) * h)|) ≤ 1 := by
          have : 0 ≤ |X m - x tm| := abs_nonneg _; dsimp [E] at hEm_le_one; linarith
        dsimp [R_num]; linarith
      have hX_step : |X (m + 1) - x tm1| ≤ |X m - x tm| + C_x1 * h * E m + C_x2 * h ^ 2 :=
        eulerTrajectory_x_step hτ_star hτ0 hu₀_supp hμB_cont hsol
          (show R_sol ≤ R_num by dsimp [R_num]; linarith) hMu_nn hLf1_nn hLuτ_nn hPu_c le_rfl
          (le_max_left _ _) (le_max_right _ _) le_rfl hh_pos hN₂_pos hN1τ hN2τ hm1
          ⟨(hsol_bds tm htm_Icc).1, (hsol_bds tm htm_Icc).2.1⟩
          (fun ξ hξ ↦ hrf_lip ξ ⟨htm_Icc.1.trans hξ.1, hξ.2.trans hm1⟩ tm htm_Icc)
          hu_int (fun τ hτ ↦ (h_bdd τ hτ).1) hu_lip hX_R
      have hbex_lip : |(if tm = 0 then
          ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ else u tm 0) -
          u tm1 0| ≤ L_b * h := by
        have hlip := hb_lip tm htm_Icc tm1 htm1_Icc
        rw [ite_eq_right htm1_pos.ne', show tm - tm1 = -h by rw [← htm_diff]; ring,
          abs_neg, abs_of_pos hh_pos] at hlip
        exact hlip
      have hbd_step : E_bd (m + 1) ≤ C_b1 * E m + C_b2 * h :=
        eulerTrajectory_bd_step hτ0 hu₀_supp hμB_cont hsol
          (show R_sol ≤ R_num by dsimp [R_num]; linarith) hLB hLbuτ_nn hPbu_c
          (fun w τ hw hτ ↦ (birthRate_bound_lip hB₀_nn).1 hw (hB_bdd _ hτ))
          (fun w₁ w₂ τ hw₁ hw₂ hτ ↦ (birthRate_bound_lip hB₀_nn).2 hw₁ hw₂ (hB_bdd _ hτ))
          le_rfl (le_max_left _ _) (le_max_right _ _) le_rfl hh_pos hN2τ hm1
          (hsol_bds tm htm_Icc).1 hbex_lip hbu_int (fun τ hτ ↦ (h_bdd τ hτ).2) hbu_lip hX_R
          hU_abs
      let V j := |U (m + 1) j - u tm1 ((j : ℝ) * h)|
      let A j := |U m j - u tm ((j : ℝ) * h)|
      let d_step := M_u * K_μw * h * |X m - x tm| + M_u * (μ_max ^ 2 + K_μw * L_x + K_μτ) * h ^ 2
      have hd_nn : 0 ≤ d_step := by dsimp [d_step]; positivity
      have hchar_step : ∀ j < N₂, V (j + 1) ≤ (1 + h * μ_max) * A j + d_step :=
        eulerTrajectory_char_step hμB_cont hx_cont hsol hMu_nn hLx_nn hKμw hKμτ
          (fun w τ hw hτ ↦ deathRate_bound (R := R_num) hμB_bdd hw hτ)
          (fun w₁ w₂ σ₁ σ₂ hw₁ hw₂ hσ₁ hσ₂ ↦ deathRate_lip hμ_bd hw₁ hw₂ hσ₁ hσ₂)
          hh_pos hN2τ hm1 hμ_le hX_R
          (fun ξ hξ ↦ (hsol_bds ξ ⟨htm_Icc.1.trans hξ.1, hξ.2.trans hm1⟩).1.trans
            (show R_sol ≤ R_num by dsimp [R_num]; linarith))
          (fun ξ hξ ↦ hx_lip tm htm_Icc ξ ⟨htm_Icc.1.trans hξ.1, hξ.2.trans hm1⟩)
          (fun τ hτ ↦ (h_bdd τ hτ).1)
      have htrap_u := discreteTrap_shift_add_le hh_pos.le (by positivity) hN₂_pos V A
        (fun _ ↦ d_step) (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ hd_nn) hchar_step
      have hsum_d : ∑ _j ∈ Finset.Ico 0 N₂, h * d_step ≤ C_u1 * h * E m + C_u2 * h ^ 2 := by
        rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul, ← mul_assoc, hN2τ]
        have hXm_le : |X m - x tm| ≤ E m := by
          have := discreteTrap_nonneg hh_pos.le (a_idx := 0) (b_idx := N₂)
            (U := fun j ↦ |U m j - u tm ((j : ℝ) * h)|) fun _ _ ↦ abs_nonneg _
          dsimp [E]; linarith
        have hmul := mul_le_mul_of_nonneg_left hXm_le (by positivity : 0 ≤ τ_max * M_u * K_μw * h)
        calc τ_max * d_step
            = τ_max * M_u * K_μw * h * |X m - x tm| + C_u2 * h ^ 2 := by
                dsimp [d_step, C_u2]; ring
          _ ≤ τ_max * M_u * K_μw * h * E m + C_u2 * h ^ 2 := add_le_add hmul le_rfl
          _ = C_u1 * h * E m + C_u2 * h ^ 2 := rfl
      have hA0_eq : A 0 = E_bd m := by dsimp [A, E_bd, tm]; rw [Nat.cast_zero, zero_mul]
      have hA0_le : h * ((1 + h * μ_max) * E_bd m / 2) ≤ h * E_bd m := by
        rw [show h * ((1 + h * μ_max) * E_bd m / 2) = ((1 + h * μ_max) / 2) * (h * E_bd m) by ring]
        exact mul_le_of_le_one_left (mul_nonneg hh_pos.le (abs_nonneg _)) (by linarith [hμ_le])
      have hV0_eq : V 0 = E_bd (m + 1) := by dsimp [V, E_bd, tm1]; rw [Nat.cast_zero, zero_mul]
      have hΦ_step : Φ (m + 1) ≤ (1 + C₁ * h) * Φ m + C₂ * h ^ 2 := by
        have hV0_lt := htrap_u
        rw [hV0_eq, hA0_eq] at hV0_lt
        exact eulerTrajectory_phi_step hh_pos.le hμmax hCx1 hCu1 hCb1 hC₁_eq hC₂_eq (abs_nonneg _)
          (discreteTrap_nonneg hh_pos.le fun _ _ ↦ abs_nonneg _) (abs_nonneg _)
          hX_step hbd_step hV0_lt hA0_le hsum_d
      exact hΦ_step.trans (eulerTrajectory_exp_ind hC₁ hC₂ hh_pos.le htm_diff hΦm)
  have hEn : E n ≤ A_nodal * h := by
    have hΦn := hΦ_bound n hn
    have hnn : 0 ≤ h * E_bd n := mul_nonneg hh_pos.le (abs_nonneg _)
    have hE_le : E n ≤ (Real.exp (C₁ * ((n : ℝ) * h)) - 1) * (C₂ / C₁) * h := by
      dsimp [Φ] at hΦn; linarith
    exact hE_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn hC₁.le)) 1) (div_nonneg hC₂ hC₁.le))
      hh_pos.le)
  refine ⟨hEn, ?_⟩
  obtain ⟨Pun, _, hPun_c, _, hun_int, _, hn_bdd, hun_lip, _⟩ :=
    hsp_pw ((n : ℝ) * h) ⟨mul_nonneg (Nat.cast_nonneg n) hh_pos.le, hn⟩
  exact eulerTrajectory_l1_step hsol hLuτ_nn hPun_c le_rfl hh_pos hN2τ hn hun_int
    (fun τ hτ ↦ (hn_bdd τ hτ).1) hun_lip hEn

/-- Global `O(h)` convergence rate in `PreyPredatorSpace ((N₂ : ℝ) * h)` for the Forward-Euler +
Trapezoidal scheme on `[0, T_1]`. -/
theorem eulerTrajectory_convergence_rate
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T_1) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hB_smooth : IsPiecewiseSmoothOn B_tilde 0 (maxAge τ_0max T_1))
    (hμB_cont : ContinuousOn μ_B (Ici 0))
    (hμB_smooth : IsPiecewiseSmoothOn μ_B 0 (maxAge τ_0max T_1))
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u) :
    ∃ h_max A : ℝ, 0 < h_max ∧ 0 ≤ A ∧
      ∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → h ≤ h_max → 0 < N₂ →
        (N₁ : ℝ) * h = τ_star → (N₂ : ℝ) * h = maxAge τ_0max T_1 →
        ∀ n : ℕ, (n : ℝ) * h ≤ T_1 →
          ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n -
            exactStateLp ((N₂ : ℝ) * h) (x ((n : ℝ) * h)) (u ((n : ℝ) * h))‖ ≤ A * h := by
  obtain ⟨h_max, _, A, hh_pos, _, hA_nn, hbd⟩ := eulerTrajectory_error_le hT hτ_star hτ0 hu₀_smooth
    hu₀_supp hB_smooth hμB_cont hμB_smooth hsol
  exact ⟨h_max, A, hh_pos, hA_nn, fun {h N₁ N₂} hh hle hN₂ hN1τ hN2τ n hn ↦
    (hbd hh hle hN₂ hN1τ hN2τ n hn).2⟩

/-! ## Dyadic Mesh `O(h)` Bound (Eq. (3.15) and Appendix A.5) and Cauchy Convergence -/

private lemma eqRec_exactStateLp {M₁ M₂ : ℝ} (heq : M₁ = M₂) (X : ℝ) (uv : ℝ → ℝ) :
    heq ▸ exactStateLp M₁ X uv = exactStateLp M₂ X uv := by
  subst heq; rfl

private lemma dyadic_euler_eq_cast
    {r a s b k g ζ μ_M ρ ν τ_star τ_0max T_1 : ℝ} {B_tilde μ_B : ℝ → ℝ} {h : ℝ} {N₁ N₂ : ℕ}
    {x₀ : ℝ} {u₀ : ℝ → ℝ} (hN2τ : (N₂ : ℝ) * h = maxAge τ_0max T_1) (n : ℕ) :
    exactStateLp (maxAge τ_0max T_1)
      (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ 0) (2 ^ 0 * N₁)
        (2 ^ 0 * N₂) x₀ u₀ (2 ^ 0 * n))
      (piecewiseLinearAge (h / 2 ^ 0) (2 ^ 0 * N₂)
        (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ 0) (2 ^ 0 * N₁)
          (2 ^ 0 * N₂) x₀ u₀ (2 ^ 0 * n))) =
      hN2τ ▸ eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n := by
  simp only [pow_zero, div_one, one_mul]
  rw [eulerTrajectoryLp_apply, ← exactStateLp_piecewiseLinearAge_eq h N₂, eqRec_exactStateLp hN2τ]

/-- Uniform dyadic `O(h)` discrepancy (Eq. (3.15) and Appendix A.5) in
`PreyPredatorSpace (maxAge τ_0max T_1)`: for any `0 < h ≤ h_max` and any refinement level `p : ℕ`,
the `2^p * n`-step Euler solution at step `h / 2^p` differs from the coarse `n`-step Euler
solution at step `h` by at most `C * h`, uniformly in `p`, `n`, `h`, `N₁`, and `N₂`. -/
theorem eulerTrajectory_dyadic_cauchy
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T_1) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hB_smooth : IsPiecewiseSmoothOn B_tilde 0 (maxAge τ_0max T_1))
    (hμB_cont : ContinuousOn μ_B (Ici 0))
    (hμB_smooth : IsPiecewiseSmoothOn μ_B 0 (maxAge τ_0max T_1))
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u) :
    ∃ h_max C : ℝ, 0 < h_max ∧ 0 ≤ C ∧
      ∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → h ≤ h_max → 0 < N₂ →
        (N₁ : ℝ) * h = τ_star → ∀ (hN2τ : (N₂ : ℝ) * h = maxAge τ_0max T_1),
        ∀ n p : ℕ, (n : ℝ) * h ≤ T_1 →
          let approx := fun q : ℕ ↦ exactStateLp (maxAge τ_0max T_1)
            (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ q) (2 ^ q * N₁)
              (2 ^ q * N₂) x₀ u₀ (2 ^ q * n))
            (piecewiseLinearAge (h / 2 ^ q) (2 ^ q * N₂)
              (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ q) (2 ^ q * N₁)
                (2 ^ q * N₂) x₀ u₀ (2 ^ q * n)))
          approx 0 = hN2τ ▸
            eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n ∧
          ‖approx p - approx 0‖ ≤ C * h := by
  obtain ⟨h_max, A, hh_pos, hA_nn, hrate⟩ := eulerTrajectory_convergence_rate hT hτ_star hτ0
    hu₀_smooth hu₀_supp hB_smooth hμB_cont hμB_smooth hsol
  refine ⟨h_max, 2 * A, hh_pos, mul_nonneg zero_le_two hA_nn,
    fun {h N₁ N₂} hh hle hN₂ hN1τ hN2τ n p hn ↦ ?_⟩
  refine ⟨dyadic_euler_eq_cast hN2τ n, ?_⟩
  have hbound (q : ℕ) :
      ‖exactStateLp (maxAge τ_0max T_1)
          (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ q) (2 ^ q * N₁)
            (2 ^ q * N₂) x₀ u₀ (2 ^ q * n))
          (piecewiseLinearAge (h / 2 ^ q) (2 ^ q * N₂)
            (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ q) (2 ^ q * N₁)
              (2 ^ q * N₂) x₀ u₀ (2 ^ q * n))) -
        exactStateLp (maxAge τ_0max T_1) (x ((n : ℝ) * h)) (u ((n : ℝ) * h))‖ ≤ A * h := by
    have h2pos : (0 : ℝ) < 2 ^ q := by positivity
    have hq_pos : 0 < h / 2 ^ q := div_pos hh h2pos
    have hq_le : h / 2 ^ q ≤ h_max :=
      (div_le_self hh.le (by exact_mod_cast Nat.one_le_pow q 2 (by norm_num))).trans hle
    have hNq2_pos : 0 < 2 ^ q * N₂ := Nat.mul_pos (pow_pos (by norm_num) q) hN₂
    have hNq1τ : ((2 ^ q * N₁ : ℕ) : ℝ) * (h / 2 ^ q) = τ_star := by
      push_cast; field_simp [h2pos.ne']; exact hN1τ
    have hNq2τ : ((2 ^ q * N₂ : ℕ) : ℝ) * (h / 2 ^ q) = maxAge τ_0max T_1 := by
      push_cast; field_simp [h2pos.ne']; exact hN2τ
    have hnq_le : ((2 ^ q * n : ℕ) : ℝ) * (h / 2 ^ q) ≤ T_1 := by
      push_cast; rw [show (2 : ℝ) ^ q * (n : ℝ) * (h / 2 ^ q) = (n : ℝ) * h by
        field_simp [h2pos.ne']]; exact hn
    have hr := hrate hq_pos hq_le hNq2_pos hNq1τ hNq2τ (2 ^ q * n) hnq_le
    rw [eulerTrajectoryLp_apply, ← exactStateLp_piecewiseLinearAge_eq, hNq2τ,
      show ((2 ^ q * n : ℕ) : ℝ) * (h / 2 ^ q) = (n : ℝ) * h by
        push_cast; field_simp [h2pos.ne']] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left
      (div_le_self hh.le (by exact_mod_cast Nat.one_le_pow q 2 (by norm_num))) hA_nn)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (exactStateLp (maxAge τ_0max T_1) (x ((n : ℝ) * h))
    (u ((n : ℝ) * h))) _).trans (by
      rw [norm_sub_rev (exactStateLp (maxAge τ_0max T_1) (x ((n : ℝ) * h)) (u ((n : ℝ) * h)))]
      linarith [hbound p, hbound 0])

/-- Dyadic Forward-Euler refinement sequence converges in `PreyPredatorSpace (maxAge τ_0max T_1)`
to the exact characteristic solution at time `t = n * h` (and hence is a `CauchySeq`), for any
initial commensurable step `h > 0`. -/
theorem tendsto_dyadic_eulerTrajectory
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T_1) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hB_smooth : IsPiecewiseSmoothOn B_tilde 0 (maxAge τ_0max T_1))
    (hμB_cont : ContinuousOn μ_B (Ici 0))
    (hμB_smooth : IsPiecewiseSmoothOn μ_B 0 (maxAge τ_0max T_1))
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u)
    {h : ℝ} {N₁ N₂ : ℕ} (hh : 0 < h) (hN₂ : 0 < N₂)
    (hN1τ : (N₁ : ℝ) * h = τ_star) (hN2τ : (N₂ : ℝ) * h = maxAge τ_0max T_1)
    {n : ℕ} (hn : (n : ℝ) * h ≤ T_1) :
    let approx := fun p : ℕ ↦ exactStateLp (maxAge τ_0max T_1)
      (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
        (2 ^ p * N₂) x₀ u₀ (2 ^ p * n))
      (piecewiseLinearAge (h / 2 ^ p) (2 ^ p * N₂)
        (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
          (2 ^ p * N₂) x₀ u₀ (2 ^ p * n)))
    Tendsto approx atTop
      (𝓝 (exactStateLp (maxAge τ_0max T_1) (x ((n : ℝ) * h)) (u ((n : ℝ) * h)))) ∧
      CauchySeq approx := by
  obtain ⟨h_max, A, hh_max, hA_nn, hrate⟩ := eulerTrajectory_convergence_rate hT hτ_star hτ0
    hu₀_smooth hu₀_supp hB_smooth hμB_cont hμB_smooth hsol
  intro approx
  have htend_step : Tendsto (fun p : ℕ ↦ h / (2 : ℝ) ^ p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hev_le : ∀ᶠ p in atTop, h / (2 : ℝ) ^ p ≤ h_max :=
    htend_step.eventually (Iic_mem_nhds hh_max)
  have hbound_ev : ∀ᶠ p in atTop,
      ‖approx p - exactStateLp (maxAge τ_0max T_1) (x ((n : ℝ) * h)) (u ((n : ℝ) * h))‖ ≤
        A * (h / 2 ^ p) := hev_le.mono fun p hp ↦ by
    have h2pos : (0 : ℝ) < 2 ^ p := by positivity
    have hp_pos : 0 < h / 2 ^ p := div_pos hh h2pos
    have hNp2_pos : 0 < 2 ^ p * N₂ := Nat.mul_pos (pow_pos (by norm_num) p) hN₂
    have hNp1τ : ((2 ^ p * N₁ : ℕ) : ℝ) * (h / 2 ^ p) = τ_star := by
      push_cast; field_simp [h2pos.ne']; exact hN1τ
    have hNp2τ : ((2 ^ p * N₂ : ℕ) : ℝ) * (h / 2 ^ p) = maxAge τ_0max T_1 := by
      push_cast; field_simp [h2pos.ne']; exact hN2τ
    have hnp_le : ((2 ^ p * n : ℕ) : ℝ) * (h / 2 ^ p) ≤ T_1 := by
      push_cast; rw [show (2 : ℝ) ^ p * (n : ℝ) * (h / 2 ^ p) = (n : ℝ) * h by
        field_simp [h2pos.ne']]; exact hn
    have hr := hrate hp_pos hp hNp2_pos hNp1τ hNp2τ (2 ^ p * n) hnp_le
    dsimp [approx]
    rwa [eulerTrajectoryLp_apply, ← exactStateLp_piecewiseLinearAge_eq, hNp2τ,
      show ((2 ^ p * n : ℕ) : ℝ) * (h / 2 ^ p) = (n : ℝ) * h by
        push_cast; field_simp [h2pos.ne']] at hr
  have htend : Tendsto approx atTop
      (𝓝 (exactStateLp (maxAge τ_0max T_1) (x ((n : ℝ) * h)) (u ((n : ℝ) * h)))) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_ev (by simpa using htend_step.const_mul A)
  exact ⟨htend, htend.cauchySeq⟩

end Papers.arxiv_2502_19748
