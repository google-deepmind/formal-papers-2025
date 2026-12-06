module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kowalczyk, Jan Sieber, "Dynamics of
   singularly perturbed sliding flow in Filippov systems", arXiv:2508.03942,
   https://arxiv.org/abs/2508.03942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03942.ReturnMapBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Long-Term Slow Drift and Finite-Time Reachability for the Truncated System

Formalizes Lemma 5 (Eq. (60)) and Corollary 2 of
Section 5 (`main.tex:937–988`) of `arXiv:2508.03942` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Iterated return-map slow drift (Eq. (58), Lemma 5)**: cumulative excursion
   travel times `totalTravelTimeMinus`, `totalTravelTimePlus`, `totalTravelTime`, exact
   decomposition `iterate_returnMapX_eq`, uniform `R_y`-orbit norm bounds, and `O(1/ℓ)` slow drift
   convergence `exists_drift_bound` toward `f_{rd,s}^0`.
2. **Finite-time reachability of `ℋ₀⁺` (`Corollary 2`)**: uniform arrival
   time bound `exists_reach_H0Plus` on bounded regions for every initial point `(x, y)` (outside
   or inside the repelling sliding segment `ℋ_{0,su}`).

## Main declarations

* `Papers.arxiv_2508_03942.LinearizedSlowFast.totalTravelTimeMinus`,
  `LinearizedSlowFast.totalTravelTimePlus`, `LinearizedSlowFast.totalTravelTime`,
  `LinearizedSlowFast.iterate_returnMapX_eq`.
* `Papers.arxiv_2508_03942.LinearizedSlowFast.exists_returnMapY_orbit_bound`,
  `LinearizedSlowFast.iterate_returnMapX_sub_drift_norm_le`,
  `LinearizedSlowFast.exists_drift_bound` (Lemma 5).
* `Papers.arxiv_2508_03942.LinearizedSlowFast.exists_reach_H0Plus` (Corollary 2),
  `LinearizedSlowFast.exists_reach_time_gt_of_normY`,
  `LinearizedSlowFast.not_exists_uniform_reach_time_of_normY`,
  `LinearizedSlowFast.exists_reach_H0Plus_on_H0`,
  `LinearizedSlowFast.exists_reach_H0Plus_on_H0su`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2508.03942`), Section 5 (`main.tex:937–988`): Eq. (58),
  Lemma 5, and Corollary 2.

## Formalization notes

- In `main.tex:986` (Corollary 2), the initial arrival time `t_{ini}` is stated
  to have a uniform upper bound `t_{bd}` depending only on `‖y‖ ≤ R` (without bounding
  `|H(x, y)|` or restricting `(x, y) ∈ ℋ₀`). This literal norm-`y`-only bound fails for large
  `|H(x, y)|` (`not_exists_uniform_reach_time_of_normY`), while restricting to `(x, y) ∈ ℋ₀`
  recovers a strictly `‖y‖`-only bound (`exists_reach_H0Plus_on_H0`). See
  `Papers/arxiv_2508_03942/README.md`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2508_03942

namespace LinearizedSlowFast

section General

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### 1. Iterated Travel Times and Lemma 5 -/

/-- Cumulative negative-side excursion time `T_{ℓ,-}(y) = ∑_{i=0}^{ℓ-1} t_-(R_y^i(y))`
(Eq. (58), `main.tex:941`). -/
noncomputable def totalTravelTimeMinus (L : LinearizedSlowFast E F) (y : F) (ℓ : ℕ) : ℝ :=
  ∑ i ∈ Finset.range ℓ, L.returnTimeMinus (L.returnMapY^[i] y)

/-- Cumulative positive-side excursion time `T_{ℓ,+}(y) = ∑_{i=0}^{ℓ-1} t_+(R_y^i(y))`
(Eq. (58), `main.tex:941`). -/
noncomputable def totalTravelTimePlus (L : LinearizedSlowFast E F) (y : F) (ℓ : ℕ) : ℝ :=
  ∑ i ∈ Finset.range ℓ, L.returnTimePlus (L.returnMapY^[i] y)

/-- Total return-map travel time `T_ℓ(y) = T_{ℓ,-}(y) + T_{ℓ,+}(y)`
(Eq. (58), `main.tex:941`). -/
noncomputable def totalTravelTime (L : LinearizedSlowFast E F) (y : F) (ℓ : ℕ) : ℝ :=
  L.totalTravelTimeMinus y ℓ + L.totalTravelTimePlus y ℓ

@[simp] theorem totalTravelTimeMinus_apply (L : LinearizedSlowFast E F) (y : F) (ℓ : ℕ) :
    L.totalTravelTimeMinus y ℓ =
      ∑ i ∈ Finset.range ℓ, L.returnTimeMinus (L.returnMapY^[i] y) := by
  dsimp [totalTravelTimeMinus]

@[simp] theorem totalTravelTimePlus_apply (L : LinearizedSlowFast E F) (y : F) (ℓ : ℕ) :
    L.totalTravelTimePlus y ℓ = ∑ i ∈ Finset.range ℓ, L.returnTimePlus (L.returnMapY^[i] y) := by
  dsimp [totalTravelTimePlus]

@[simp] theorem totalTravelTime_apply (L : LinearizedSlowFast E F) (y : F) (ℓ : ℕ) :
    L.totalTravelTime y ℓ = L.totalTravelTimeMinus y ℓ + L.totalTravelTimePlus y ℓ := by
  dsimp [totalTravelTime]

/-- Exact `ℓ`-iterate decomposition `(R_x^ℓ(x, y), R_y^ℓ(y))` (Eq. (58)). -/
theorem iterate_returnMapX_eq (L : LinearizedSlowFast E F) (x : E) (y : F) (ℓ : ℕ) :
    (L.returnMap^[ℓ] (x, y)).1 =
      x + L.totalTravelTimePlus y ℓ • L.fPlus₀ + L.totalTravelTimeMinus y ℓ • L.fMinus₀ ∧
      (L.returnMap^[ℓ] (x, y)).2 = L.returnMapY^[ℓ] y := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', returnMap_apply,
      returnMapX_apply, ih.1, ih.2, totalTravelTimePlus_apply, totalTravelTimeMinus_apply,
      totalTravelTimePlus_apply, totalTravelTimeMinus_apply,
      Finset.sum_range_succ, Finset.sum_range_succ, add_smul, add_smul]
    exact ⟨by module, rfl⟩

/-- Uniform orbit norm bound `‖R_y^k(y)‖ ≤ B_y` for all `y ∈ ℋ_{0,y}⁺` with `‖y‖ ≤ R` and
`k : ℕ`. -/
theorem exists_returnMapY_orbit_bound (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B_y ≥ 0, ∀ y : F, L.TPlus ≤ L.hy₀ y → ‖y‖ ≤ R → ∀ k : ℕ, ‖L.returnMapY^[k] y‖ ≤ B_y := by
  obtain ⟨K, α, _, hK, hα, _, hdecay, _⟩ := L.exists_exp_norm_bounds
  obtain ⟨H_inf, _, hbdd, _, _, habs⟩ := L.exists_absorbing_ball_returnMapY hrep
  obtain ⟨R_inf₀, hR_inf₀⟩ := isBounded_iff_forall_norm_le.1 hbdd
  obtain ⟨ℓ_min, hℓ_min⟩ := habs R hR
  let M : ℝ := max 1 K; have hM1 : 1 ≤ M := le_max_left _ _
  let C_step : ℝ := 2 * K * ‖L.yslMinus‖ + (1 + K) * ‖L.yslPlus‖
  have hstep : ∀ z : F, ‖L.returnMapY z‖ ≤ M * ‖z‖ + C_step := by
    intro z; rw [L.returnMapY_eq_formula]
    have ht₁ := L.returnTimeMinus_nonneg z; have ht₂ := L.returnTimePlus_nonneg z
    have he₁ := L.norm_exp_smul_le_of_decay hK hα hdecay (add_nonneg ht₁ ht₂)
    have he₂ := L.norm_exp_smul_le_of_decay hK hα hdecay ht₂
    have he₃ : ‖(1 : F →L[ℝ] F) - NormedSpace.exp (L.returnTimePlus z • L.gy₀)‖ ≤ 1 + K := by
      simpa [norm_sub_rev, add_comm] using L.norm_exp_smul_sub_one_le_of_decay hK hα hdecay ht₂
    have h1 := (ContinuousLinearMap.le_opNorm
      (NormedSpace.exp ((L.returnTimeMinus z + L.returnTimePlus z) • L.gy₀)) z).trans
      (mul_le_mul_of_nonneg_right (he₁.trans (le_max_right (1 : ℝ) K)) (norm_nonneg z))
    have he_diff : ‖NormedSpace.exp (L.returnTimePlus z • L.gy₀) -
        NormedSpace.exp ((L.returnTimeMinus z + L.returnTimePlus z) • L.gy₀)‖ ≤ 2 * K :=
      (norm_sub_le _ _).trans (by linarith)
    have h2 := (ContinuousLinearMap.le_opNorm
      (NormedSpace.exp (L.returnTimePlus z • L.gy₀) -
        NormedSpace.exp ((L.returnTimeMinus z + L.returnTimePlus z) • L.gy₀)) L.yslMinus).trans
      (mul_le_mul_of_nonneg_right he_diff (norm_nonneg L.yslMinus))
    have h3 := (ContinuousLinearMap.le_opNorm
      (1 - NormedSpace.exp (L.returnTimePlus z • L.gy₀)) L.yslPlus).trans
      (mul_le_mul_of_nonneg_right he₃ (norm_nonneg _))
    exact ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq
      (by dsimp [M, C_step]; ring)
  let B_init : ℝ := M ^ ℓ_min * (R + (ℓ_min : ℝ) * C_step)
  refine ⟨max (max 0 R_inf₀) B_init, le_trans (le_max_left 0 R_inf₀) (le_max_left _ _), ?_⟩
  intro y hy hy_norm k
  by_cases hk : ℓ_min ≤ k
  · exact ((hR_inf₀ _ (hℓ_min y hy hy_norm k hk)).trans (le_max_right 0 R_inf₀)).trans
      (le_max_left _ _)
  · push Not at hk
    have hpre : ∀ j ≤ ℓ_min, ‖L.returnMapY^[j] y‖ ≤ M ^ j * (R + (j : ℝ) * C_step) := by
      intro j; induction j with
      | zero => intro _; simp [hy_norm]
      | succ j ih =>
        intro hj; rw [Function.iterate_succ_apply']
        have hj1 : 1 ≤ M ^ (j + 1) := one_le_pow₀ hM1
        have := ih (Nat.le_of_succ_le hj)
        have hC0 : 0 ≤ C_step := by dsimp [C_step]; positivity
        refine (hstep _).trans ((by nlinarith [show (0 : ℝ) ≤ M by positivity] :
          M * ‖L.returnMapY^[j] y‖ + C_step ≤
            M * (M ^ j * (R + (j : ℝ) * C_step)) + M ^ (j + 1) * C_step).trans_eq ?_)
        rw [Nat.cast_succ, pow_succ']; ring
    have hpow : M ^ k ≤ M ^ ℓ_min := pow_le_pow_right₀ hM1 (le_of_lt hk)
    have hk_le : (k : ℝ) ≤ (ℓ_min : ℝ) := Nat.cast_le.2 (le_of_lt hk)
    have hC0 : 0 ≤ C_step := by dsimp [C_step]; positivity
    have h1 : M ^ k * (R + (k : ℝ) * C_step) ≤ B_init :=
      (mul_le_mul_of_nonneg_right hpow (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
    exact ((hpre k (le_of_lt hk)).trans h1).trans (le_max_right _ _)

/-- Uniform displacement error bound `‖(R_x^ℓ(x, y) - x) - T_ℓ(y) f_{rd,s}^0‖ ≤ M_x` along an
orbit in `ℋ₀⁺` bounded by `B_y`. -/
theorem iterate_returnMapX_sub_drift_norm_le (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {B_y : ℝ} (_hBy : 0 ≤ B_y) {x : E} {y : F}
    (hx : L.switchFun x y = 0) (hy : L.TPlus ≤ L.hy₀ y)
    (horb : ∀ k : ℕ, ‖L.returnMapY^[k] y‖ ≤ B_y) (ℓ : ℕ) :
    ‖((L.returnMap^[ℓ] (x, y)).1 - x) - L.totalTravelTime y ℓ • L.frds₀‖ ≤
      (‖L.hy₀.comp L.gyInv‖ * (2 * B_y) / L.hrdx₀ (L.fMinus₀ - L.fPlus₀)) *
        ‖L.fMinus₀ - L.fPlus₀‖ := by
  let d : ℝ := L.hrdx₀ (L.fMinus₀ - L.fPlus₀)
  have hd : 0 < d := L.hrdx₀_sub_pos; have hd0 : d ≠ 0 := ne_of_gt hd
  obtain ⟨hx_iter, hy_iter⟩ := L.iterate_returnMapX_eq x y ℓ
  have hmem_ℓ := (L.mapsTo_returnMap hrep).iterate ℓ (x := (x, y)) ⟨hx, hy⟩
  have hvec : ((L.returnMap^[ℓ] (x, y)).1 - x) - L.totalTravelTime y ℓ • L.frds₀ =
      (L.totalTravelTimeMinus y ℓ - L.totalTravelTime y ℓ * L.alphaRd) •
        (L.fMinus₀ - L.fPlus₀) := by
    rw [hx_iter, totalTravelTime_apply, L.frds₀_eq]; module
  have hscalar : L.totalTravelTimeMinus y ℓ - L.totalTravelTime y ℓ * L.alphaRd =
      L.hrdx₀ ((L.returnMap^[ℓ] (x, y)).1 - x) / d := by
    have hcoeff : d * (L.totalTravelTimeMinus y ℓ - L.totalTravelTime y ℓ * L.alphaRd) =
        L.hrdx₀ ((L.returnMap^[ℓ] (x, y)).1 - x) := by
      rw [hx_iter, totalTravelTime_apply, L.alphaRd_eq]
      simp only [map_add, map_sub, map_smul, smul_eq_mul]
      have hd_eq : d = L.hrdx₀ L.fMinus₀ - L.hrdx₀ L.fPlus₀ := by dsimp [d]; rw [map_sub]
      rw [hd_eq] at hd0 ⊢; field_simp [hd0]; ring
    rw [← hcoeff, mul_div_cancel_left₀ _ hd0]
  have hhrd :
      |L.hrdx₀ ((L.returnMap^[ℓ] (x, y)).1 - x)| ≤ ‖L.hy₀.comp L.gyInv‖ * (2 * B_y) := by
    have h1 := hmem_ℓ.1; rw [switchFun_apply, hy_iter] at h1
    have h0 := hx; rw [switchFun_apply] at h0
    have heq : L.hrdx₀ ((L.returnMap^[ℓ] (x, y)).1 - x) =
        (L.hy₀.comp L.gyInv) (L.returnMapY^[ℓ] y - y) := by
      simp only [map_sub, ContinuousLinearMap.comp_apply]; linarith
    rw [heq, ← Real.norm_eq_abs]
    have hy0 : ‖y‖ ≤ B_y := by simpa using horb 0
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [horb ℓ])) (norm_nonneg _))
  rw [hvec, norm_smul, Real.norm_eq_abs, hscalar, abs_div, abs_of_pos hd]; gcongr

/-- **Lemma 5 (`main.tex:946–978`)**: For any
`R ≥ 0`, there exists `C_drift ≥ 0` such that for all `(x, y) ∈ ℋ₀⁺` with `‖y‖ ≤ R` and all
`ℓ ≥ 1`, `‖(T_ℓ(y))⁻¹ • (R_x^ℓ(x, y) - x) - f_{rd,s}^0‖ ≤ C_drift / ℓ`. -/
theorem exists_drift_bound (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C_drift ≥ 0, ∀ (x : E) (y : F),
      L.switchFun x y = 0 → L.TPlus ≤ L.hy₀ y → ‖y‖ ≤ R →
      ∀ ℓ : ℕ, 1 ≤ ℓ →
        ‖(L.totalTravelTime y ℓ)⁻¹ • ((L.returnMap^[ℓ] (x, y)).1 - x) - L.frds₀‖ ≤
          C_drift / (ℓ : ℝ) := by
  obtain ⟨B_y, hBy, horb⟩ := L.exists_returnMapY_orbit_bound hrep hR
  obtain ⟨t_low, ht_low, hlow⟩ := L.exists_returnTime_lower_bound hrep hBy
  let M_x : ℝ := (‖L.hy₀.comp L.gyInv‖ * (2 * B_y) / L.hrdx₀ (L.fMinus₀ - L.fPlus₀)) *
    ‖L.fMinus₀ - L.fPlus₀‖
  have hMx : 0 ≤ M_x := by have := L.hrdx₀_sub_pos; dsimp [M_x]; positivity
  refine ⟨M_x / t_low, by positivity, fun x y hx hy hy_norm ℓ hℓ ↦ ?_⟩
  have horb_y := horb y hy hy_norm
  have hT_ge : t_low * (ℓ : ℝ) ≤ L.totalTravelTime y ℓ := by
    rw [totalTravelTime_apply, totalTravelTimeMinus_apply, totalTravelTimePlus_apply]
    have hsum : (ℓ : ℝ) * t_low ≤
        ∑ i ∈ Finset.range ℓ, L.returnTimeMinus (L.returnMapY^[i] y) := by
      calc
        (ℓ : ℝ) * t_low = ∑ _i ∈ Finset.range ℓ, t_low := by simp [nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range ℓ, L.returnTimeMinus (L.returnMapY^[i] y) :=
            Finset.sum_le_sum fun i _ ↦
              (hlow _ ((L.mapsTo_returnMapY hrep).iterate i hy) (horb_y i)).1
    have hp0 : 0 ≤ ∑ i ∈ Finset.range ℓ, L.returnTimePlus (L.returnMapY^[i] y) :=
      Finset.sum_nonneg fun i _ ↦ L.returnTimePlus_nonneg _
    nlinarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hℓ)
  have hT_pos : 0 < L.totalTravelTime y ℓ := lt_of_lt_of_le (mul_pos ht_low hℓ_pos) hT_ge
  have hrewrite : (L.totalTravelTime y ℓ)⁻¹ • ((L.returnMap^[ℓ] (x, y)).1 - x) - L.frds₀ =
      (L.totalTravelTime y ℓ)⁻¹ •
        (((L.returnMap^[ℓ] (x, y)).1 - x) - L.totalTravelTime y ℓ • L.frds₀) := by
    conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hT_pos), one_smul]
  rw [hrewrite, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (le_of_lt hT_pos))]
  exact (mul_le_mul (inv_anti₀ (mul_pos ht_low hℓ_pos) hT_ge)
    (L.iterate_returnMapX_sub_drift_norm_le hrep hBy hx hy horb_y ℓ) (norm_nonneg _)
    (by positivity)).trans_eq (by rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring)

/-! ### 2. Corollary 2: Reachability of the crossing domain `ℋ₀⁺` -/

private lemma first_pos_zero_of_pos_zero {g g' : ℝ → ℝ} {c_inf : ℝ}
    (hg0 : 0 < g 0) (hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (htend : Tendsto (fun t : ℝ ↦ g t / t) atTop (𝓝 c_inf)) (hc_inf : c_inf < 0) :
    let t₁ := sInf {t : ℝ | 0 < t ∧ g t = 0}
    0 < t₁ ∧ g t₁ = 0 ∧ (∀ s ∈ Ico 0 t₁, 0 < g s) ∧ g' t₁ ≤ 0 := by
  dsimp only; set S : Set ℝ := {t : ℝ | 0 < t ∧ g t = 0}; set t₁ : ℝ := sInf S
  have hcont : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hderiv t).continuousAt
  obtain ⟨δ, hδ, hpos⟩ : ∃ δ > 0, ∀ t ∈ Ico 0 δ, 0 < g t := by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (g 0 / 2) (by positivity)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have :=
      (abs_lt.1 (hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2))).1
    linarith
  have hne : S.Nonempty := by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds hc_inf))
    let b : ℝ := max (δ + 1) (M + 1)
    have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hgb : g b < 0 := (div_neg_iff.1 (hM b ((le_add_of_nonneg_right zero_le_one).trans
      (le_max_right _ _)))).resolve_left (fun h ↦ not_lt_of_gt hb_pos h.2) |>.1
    obtain ⟨t₀, ht₀, heq⟩ := intermediate_value_Icc' (le_of_lt hb_pos) hcont.continuousOn
      ⟨le_of_lt hgb, le_of_lt hg0⟩
    exact ⟨t₀, lt_of_le_of_ne ht₀.1 (fun h0 ↦ ne_of_gt hg0 (h0 ▸ heq)), heq⟩
  have hbdd : BddBelow S := ⟨0, fun _ ht ↦ le_of_lt ht.1⟩
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le hδ (le_csInf hne fun t ht ↦ by
    by_contra hlt; push Not at hlt; exact ne_of_gt (hpos t ⟨le_of_lt ht.1, hlt⟩) ht.2)
  have hgt₁ : g t₁ = 0 := continuous_sInf_pos_zero_eq hcont hne ht₁_pos
  have hpos_Ico : ∀ s ∈ Ico 0 t₁, 0 < g s := by
    intro s hs; rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact hg0
    · by_contra hle; push Not at hle
      obtain ⟨r, hr, heq⟩ :=
        intermediate_value_Icc' (le_of_lt hs0) hcont.continuousOn ⟨hle, le_of_lt hg0⟩
      exact not_le_of_gt (lt_of_le_of_lt hr.2 hs.2)
        (csInf_le hbdd ⟨lt_of_le_of_ne hr.1 (fun h0 ↦ ne_of_gt hg0 (h0 ▸ heq)), heq⟩)
  have hg'_le : g' t₁ ≤ 0 := by
    have h0 := nonpos_deriv_at_first_zero (f := fun t ↦ -g t) (f' := fun t ↦ -g' t)
      (fun t ↦ (hderiv t).neg) ht₁_pos (by simp [hgt₁])
      (fun s hs ↦ neg_lt_zero.2 (hpos_Ico s ⟨le_of_lt hs.1, hs.2⟩))
    linarith
  exact ⟨ht₁_pos, hgt₁, hpos_Ico, hg'_le⟩

private lemma first_pos_zero_of_eventually_pos {g g' : ℝ → ℝ} {c_inf : ℝ}
    (hpos : ∃ δ > 0, ∀ t ∈ Ioo 0 δ, 0 < g t) (hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (htend : Tendsto (fun t : ℝ ↦ g t / t) atTop (𝓝 c_inf)) (hc_inf : c_inf < 0) :
    let t₁ := sInf {t : ℝ | 0 < t ∧ g t = 0}
    0 < t₁ ∧ g t₁ = 0 ∧ (∀ s ∈ Ioo 0 t₁, 0 < g s) ∧ g' t₁ ≤ 0 := by
  dsimp only; set S : Set ℝ := {t : ℝ | 0 < t ∧ g t = 0}; set t₁ : ℝ := sInf S
  have hcont : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hderiv t).continuousAt
  obtain ⟨δ, hδ, hpos_Ioo⟩ := hpos
  have ha_pos : 0 < δ / 2 := half_pos hδ
  have hga : 0 < g (δ / 2) := hpos_Ioo (δ / 2) ⟨ha_pos, half_lt_self hδ⟩
  have hne : S.Nonempty := by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds hc_inf))
    let b : ℝ := max (δ + 1) (M + 1)
    have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hab : δ / 2 ≤ b := (by linarith : δ / 2 ≤ δ + 1).trans (le_max_left _ _)
    have hgb : g b < 0 := (div_neg_iff.1 (hM b ((le_add_of_nonneg_right zero_le_one).trans
      (le_max_right _ _)))).resolve_left (fun h ↦ not_lt_of_gt hb_pos h.2) |>.1
    obtain ⟨t₀, ht₀, heq⟩ := intermediate_value_Icc' hab hcont.continuousOn
      ⟨le_of_lt hgb, le_of_lt hga⟩
    exact ⟨t₀, lt_of_lt_of_le ha_pos ht₀.1, heq⟩
  have hbdd : BddBelow S := ⟨0, fun _ ht ↦ le_of_lt ht.1⟩
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le hδ (le_csInf hne fun t ht ↦ by
    by_contra hlt; push Not at hlt; exact ne_of_gt (hpos_Ioo t ⟨ht.1, hlt⟩) ht.2)
  have hgt₁ : g t₁ = 0 := continuous_sInf_pos_zero_eq hcont hne ht₁_pos
  have hpos_t₁ : ∀ s ∈ Ioo 0 t₁, 0 < g s := by
    intro s hs
    by_cases hsδ : s < δ
    · exact hpos_Ioo s ⟨hs.1, hsδ⟩
    · push Not at hsδ
      by_contra hle; push Not at hle
      obtain ⟨r, hr, heq⟩ :=
        intermediate_value_Icc' (by linarith : δ / 2 ≤ s) hcont.continuousOn ⟨hle, le_of_lt hga⟩
      exact not_le_of_gt (lt_of_le_of_lt hr.2 hs.2)
        (csInf_le hbdd ⟨lt_of_lt_of_le ha_pos hr.1, heq⟩)
  have hg'_le : g' t₁ ≤ 0 := by
    have h0 := nonpos_deriv_at_first_zero (f := fun t ↦ -g t) (f' := fun t ↦ -g' t)
      (fun t ↦ (hderiv t).neg) ht₁_pos (by simp [hgt₁])
      (fun s hs ↦ neg_lt_zero.2 (hpos_t₁ s hs))
    linarith
  exact ⟨ht₁_pos, hgt₁, hpos_t₁, hg'_le⟩

/-- **Corollary 2 (`main.tex:982–987`)**: For any `R ≥ 0`, there exists a
uniform time bound `t_bd ≥ 0` such that every initial state `(x, y)` with `‖y‖ ≤ R` and
`|L.switchFun x y| ≤ R` reaches `ℋ₀⁺` in time `≤ t_bd` along every admissible non-sliding flow
(`F_+` from `ℋ_+`, `F_-` possibly followed by `F_+` from `ℋ_-`, `t_ini = 0` from `ℋ₀⁺`, `F_+` from
`ℋ₀ \ ℋ₀⁺`, and also `F_-` followed by `F_+` from any point of `ℋ₀ \ ℋ₀⁺`—in particular every point
of `ℋ_{0,su}`—whose forward `F_-`-trajectory enters `ℋ_-`). -/
theorem exists_reach_H0Plus (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {R : ℝ} (hR : 0 ≤ R) :
    ∃ t_bd : ℝ, 0 ≤ t_bd ∧ ∀ (x : E) (y : F), ‖y‖ ≤ R → |L.switchFun x y| ≤ R →
      (0 < L.switchFun x y → ∃ t_ini ∈ Icc (0 : ℝ) t_bd,
        (∀ s ∈ Ico 0 t_ini, 0 < L.switchFun (L.flowXPlus s x) (L.flowYPlus s y)) ∧
        L.switchFun (L.flowXPlus t_ini x) (L.flowYPlus t_ini y) = 0 ∧
        L.TPlus ≤ L.hy₀ (L.flowYPlus t_ini y)) ∧
      (L.switchFun x y < 0 → ∃ t_a ∈ Icc (0 : ℝ) t_bd,
        (∀ s ∈ Ico 0 t_a, L.switchFun (L.flowXMinus s x) (L.flowYMinus s y) < 0) ∧
        L.switchFun (L.flowXMinus t_a x) (L.flowYMinus t_a y) = 0 ∧
        (L.TPlus ≤ L.hy₀ (L.flowYMinus t_a y) ∨
          ∃ t_b ∈ Icc (0 : ℝ) t_bd, t_a + t_b ≤ t_bd ∧
            let x₁ := L.flowXMinus t_a x; let y₁ := L.flowYMinus t_a y
            (∀ s ∈ Ioo 0 t_b, 0 < L.switchFun (L.flowXPlus s x₁) (L.flowYPlus s y₁)) ∧
            L.switchFun (L.flowXPlus t_b x₁) (L.flowYPlus t_b y₁) = 0 ∧
            L.TPlus ≤ L.hy₀ (L.flowYPlus t_b y₁))) ∧
      (L.switchFun x y = 0 →
        L.TPlus ≤ L.hy₀ y ∨
        (L.hy₀ y < L.TPlus ∧
          (0 < L.tPlus y ∧ L.tPlus y ≤ t_bd ∧
            (∀ s ∈ Ioo 0 (L.tPlus y), 0 < L.switchFun (L.flowXPlus s x) (L.flowYPlus s y)) ∧
            L.switchFun (L.flowXPlus (L.tPlus y) x) (L.flowYPlus (L.tPlus y) y) = 0 ∧
            L.TPlus ≤ L.hy₀ (L.flowYPlus (L.tPlus y) y)) ∧
          ((∃ δ > 0, ∀ s ∈ Ioo 0 δ,
              L.switchFun (L.flowXMinus s x) (L.flowYMinus s y) < 0) →
            ∃ t_a ∈ Icc (0 : ℝ) t_bd, 0 < t_a ∧
              (∀ s ∈ Ioo 0 t_a, L.switchFun (L.flowXMinus s x) (L.flowYMinus s y) < 0) ∧
              L.switchFun (L.flowXMinus t_a x) (L.flowYMinus t_a y) = 0 ∧
              let x₁ := L.flowXMinus t_a x; let y₁ := L.flowYMinus t_a y
              L.hy₀ y₁ ≤ L.TMinus ∧
              0 < L.tPlus y₁ ∧ t_a + L.tPlus y₁ ≤ t_bd ∧
              (∀ s ∈ Ioo 0 (L.tPlus y₁),
                0 < L.switchFun (L.flowXPlus s x₁) (L.flowYPlus s y₁)) ∧
              L.switchFun (L.flowXPlus (L.tPlus y₁) x₁) (L.flowYPlus (L.tPlus y₁) y₁) = 0 ∧
              L.TPlus ≤ L.hy₀ (L.flowYPlus (L.tPlus y₁) y₁)))) := by
  rw [L.isRepellingSlidingCase_def] at hrep
  obtain ⟨K, α, _, hK, hα, _, hdecay, _⟩ := L.exists_exp_norm_bounds
  have hc₁ : 0 < L.TMinus - L.SMinus := sub_pos.2 hrep.1
  have hc₂ : 0 < L.SPlus - L.TPlus := sub_pos.2 hrep.2.2
  let R₁ : ℝ := R + ‖L.yslMinus‖ + K * (R + ‖L.yslMinus‖)
  let B_plus : ℝ := R + ‖L.hy₀.comp L.gyInv‖ * (K + 1) * (R₁ + ‖L.yslPlus‖)
  let B_minus : ℝ := R + ‖L.hy₀.comp L.gyInv‖ * (K + 1) * (R + ‖L.yslMinus‖)
  let t_plus_bd : ℝ := B_plus / (L.SPlus - L.TPlus)
  let t_minus_bd : ℝ := B_minus / (L.TMinus - L.SMinus)
  let t_bd : ℝ := t_plus_bd + t_minus_bd
  have ht_plus_bd : 0 ≤ t_plus_bd := by positivity
  have ht_minus_bd : 0 ≤ t_minus_bd := by positivity
  have ht_bd : 0 ≤ t_bd := add_nonneg ht_plus_bd ht_minus_bd
  have hbound_plus : ∀ (y : F) (t : ℝ), 0 ≤ t → ‖y‖ ≤ R₁ →
      L.switchAlongPlus t y ≤ -((L.SPlus - L.TPlus) * t) +
        ‖L.hy₀.comp L.gyInv‖ * (K + 1) * (R₁ + ‖L.yslPlus‖) := by
    intro y t ht hy_norm; rw [L.switchAlongPlus_eq, L.hrdx₀_fPlus₀_eq]
    have hrem := L.abs_hy₀_gyInv_exp_sub_one_le hK (by positivity)
      (L.norm_exp_smul_sub_one_le_of_decay hK hα hdecay ht)
      ((norm_sub_le _ _).trans (by linarith) : ‖y - L.yslPlus‖ ≤ R₁ + ‖L.yslPlus‖)
    have := (abs_le.1 hrem).1; linarith
  have hR_le_R₁ : R ≤ R₁ := by
    have : 0 ≤ ‖L.yslMinus‖ + K * (R + ‖L.yslMinus‖) := by positivity
    dsimp [R₁]; linarith
  refine ⟨t_bd, ht_bd, fun x y hy_norm hH_norm ↦ ⟨?_, ?_, ?_⟩⟩
  · intro hH_pos
    let g : ℝ → ℝ := fun t ↦ L.switchFun (L.flowXPlus t x) (L.flowYPlus t y)
    have hg_eq : ∀ t : ℝ, g t = L.switchFun x y + L.switchAlongPlus t y :=
      L.switchFun_flowPlus_eq x y
    have htend : Tendsto (fun t : ℝ ↦ g t / t) atTop (𝓝 (L.TPlus - L.SPlus)) := by
      have h1 := (tendsto_const_nhds.div_atTop tendsto_id (a := L.switchFun x y)).add
        (L.tendsto_switchAlongPlus_div y)
      rw [zero_add] at h1; exact h1.congr fun t ↦ by simp only [hg_eq, add_div, id_eq]
    have hprops := first_pos_zero_of_pos_zero (by simpa [g] using hH_pos)
      (fun t ↦ by
        have hd := (L.hasDerivAt_switchAlongPlus y t).const_add (L.switchFun x y)
        simpa only [← hg_eq] using hd) htend (by linarith)
    set t_ini := sInf {t : ℝ | 0 < t ∧ g t = 0}
    have h0 := hprops.2.1; rw [hg_eq] at h0
    have hle_B : t_ini ≤ t_bd := by
      have hb := hbound_plus y t_ini (le_of_lt hprops.1) (hy_norm.trans hR_le_R₁)
      have hH_le : L.switchFun x y ≤ R := (abs_le.1 hH_norm).2
      have hle_p : t_ini ≤ t_plus_bd := (le_div_iff₀ hc₂).2 (by dsimp [B_plus]; linarith)
      linarith
    exact ⟨t_ini, ⟨le_of_lt hprops.1, hle_B⟩, hprops.2.2.1, hprops.2.1, by linarith [hprops.2.2.2]⟩
  · intro hH_neg
    let g : ℝ → ℝ := fun t ↦ -L.switchFun (L.flowXMinus t x) (L.flowYMinus t y)
    have hg_eq : ∀ t : ℝ, g t = -(L.switchFun x y + L.switchAlongMinus t y) := fun t ↦ by
      simp only [g, L.switchFun_flowMinus_eq]
    have htend : Tendsto (fun t : ℝ ↦ g t / t) atTop (𝓝 (-(L.TMinus - L.SMinus))) := by
      have h1 := ((tendsto_const_nhds.div_atTop tendsto_id (a := L.switchFun x y)).add
        (L.tendsto_switchAlongMinus_div y)).neg
      rw [zero_add] at h1; exact h1.congr fun t ↦ by simp only [hg_eq, neg_div, add_div, id_eq]
    have hprops := first_pos_zero_of_pos_zero (by simpa [g] using neg_pos.2 hH_neg)
      (fun t ↦ by
        have hg_fun : g = -(fun s ↦ L.switchFun x y + L.switchAlongMinus s y) := by
          ext s; exact hg_eq s
        rw [hg_fun]; exact ((L.hasDerivAt_switchAlongMinus y t).const_add (L.switchFun x y)).neg)
      htend (by linarith)
    set t_a := sInf {t : ℝ | 0 < t ∧ g t = 0}
    have h0 : L.switchAlongMinus t_a y = -L.switchFun x y := by
      have := neg_eq_zero.1 hprops.2.1; rw [L.switchFun_flowMinus_eq] at this; linarith
    have hta_le_m : t_a ≤ t_minus_bd := by
      rw [L.switchAlongMinus_eq, L.hrdx₀_fMinus₀_eq] at h0
      have hrem := L.abs_hy₀_gyInv_exp_sub_one_le hK (by positivity)
        (L.norm_exp_smul_sub_one_le_of_decay hK hα hdecay (le_of_lt hprops.1))
        ((norm_sub_le _ _).trans (by linarith) : ‖y - L.yslMinus‖ ≤ R + ‖L.yslMinus‖)
      have hH_ge : -R ≤ L.switchFun x y := (abs_le.1 hH_norm).1
      exact (le_div_iff₀ hc₁).2 (by have := (abs_le.1 hrem).2; dsimp [B_minus]; linarith)
    have hta_le : t_a ≤ t_bd := by linarith
    let x₁ := L.flowXMinus t_a x; let y₁ := L.flowYMinus t_a y
    refine ⟨t_a, ⟨le_of_lt hprops.1, hta_le⟩,
      fun s hs ↦ neg_pos.1 (hprops.2.2.1 s hs), neg_eq_zero.1 hprops.2.1, ?_⟩
    by_cases hy₁ : L.TPlus ≤ L.hy₀ y₁
    · exact Or.inl hy₁
    · push Not at hy₁; right
      have hy₁_norm : ‖y₁‖ ≤ R₁ := by
        dsimp [y₁]; rw [L.flowYMinus_eq]
        exact (L.norm_flowY_le hK hα hdecay (le_of_lt hprops.1) hy_norm).trans
          (by dsimp [R₁]; linarith)
      let t_b := L.tPlus y₁
      have htb_le_p : t_b ≤ t_plus_bd := by
        have h1 := L.switchAlongPlus_tPlus hy₁
        have hb := hbound_plus y₁ t_b (le_of_lt (L.tPlus_pos hy₁)) hy₁_norm
        exact (le_div_iff₀ hc₂).2 (by dsimp [B_plus]; linarith)
      have htb_le : t_b ≤ t_bd := by linarith
      refine ⟨t_b, ⟨le_of_lt (L.tPlus_pos hy₁), htb_le⟩, by linarith, ?_, ?_,
        L.TPlus_le_hy₀_flowYPlus_tPlus hy₁⟩
      · intro s hs; rw [L.switchFun_flowPlus_eq, neg_eq_zero.1 hprops.2.1, zero_add]
        exact L.switchAlongPlus_pos_of_mem_Ioo hy₁ hs
      · rw [L.switchFun_flowPlus_eq, neg_eq_zero.1 hprops.2.1, zero_add]
        exact L.switchAlongPlus_tPlus hy₁
  · intro hH_zero
    by_cases hy_ge : L.TPlus ≤ L.hy₀ y
    · exact Or.inl hy_ge
    · push Not at hy_ge; right
      have htb_le : L.tPlus y ≤ t_bd := by
        have h1 := L.switchAlongPlus_tPlus hy_ge
        have hb := hbound_plus y (L.tPlus y) (le_of_lt (L.tPlus_pos hy_ge))
          (hy_norm.trans hR_le_R₁)
        have hle_p : L.tPlus y ≤ t_plus_bd := (le_div_iff₀ hc₂).2 (by dsimp [B_plus]; linarith)
        linarith
      refine ⟨hy_ge, ⟨L.tPlus_pos hy_ge, htb_le, ?_, ?_, L.TPlus_le_hy₀_flowYPlus_tPlus hy_ge⟩, ?_⟩
      · intro s hs; rw [L.switchFun_flowPlus_eq, hH_zero, zero_add]
        exact L.switchAlongPlus_pos_of_mem_Ioo hy_ge hs
      · rw [L.switchFun_flowPlus_eq, hH_zero, zero_add]; exact L.switchAlongPlus_tPlus hy_ge
      · intro hminus_enter
        let g : ℝ → ℝ := fun t ↦ -L.switchFun (L.flowXMinus t x) (L.flowYMinus t y)
        have hg_eq : ∀ t : ℝ, g t = -L.switchAlongMinus t y := fun t ↦ by
          simp only [g, L.switchFun_flowMinus_eq, hH_zero, zero_add]
        have htend : Tendsto (fun t : ℝ ↦ g t / t) atTop (𝓝 (-(L.TMinus - L.SMinus))) := by
          exact (L.tendsto_switchAlongMinus_div y).neg.congr fun t ↦ by
            simp only [hg_eq, neg_div]
        have hpos_ev : ∃ δ > 0, ∀ t ∈ Ioo 0 δ, 0 < g t := by
          obtain ⟨δ, hδ, hneg⟩ := hminus_enter
          exact ⟨δ, hδ, fun t ht ↦ neg_pos.2 (hneg t ht)⟩
        have hprops := first_pos_zero_of_eventually_pos hpos_ev
          (fun t ↦ by
            have hg_fun : g = -(fun s ↦ L.switchAlongMinus s y) := by ext s; exact hg_eq s
            rw [hg_fun]; exact (L.hasDerivAt_switchAlongMinus y t).neg)
          htend (by linarith)
        set t_a := sInf {t : ℝ | 0 < t ∧ g t = 0}
        have h0 : L.switchAlongMinus t_a y = 0 := by
          have := neg_eq_zero.1 hprops.2.1
          rwa [L.switchFun_flowMinus_eq, hH_zero, zero_add] at this
        have hta_le_m : t_a ≤ t_minus_bd := by
          rw [L.switchAlongMinus_eq, L.hrdx₀_fMinus₀_eq] at h0
          have hrem := L.abs_hy₀_gyInv_exp_sub_one_le hK (by positivity)
            (L.norm_exp_smul_sub_one_le_of_decay hK hα hdecay (le_of_lt hprops.1))
            ((norm_sub_le _ _).trans (by linarith) : ‖y - L.yslMinus‖ ≤ R + ‖L.yslMinus‖)
          exact (le_div_iff₀ hc₁).2 (by have := (abs_le.1 hrem).2; dsimp [B_minus]; linarith)
        have hta_le : t_a ≤ t_bd := by linarith
        let x₁ := L.flowXMinus t_a x; let y₁ := L.flowYMinus t_a y
        have hy₁_le : L.hy₀ y₁ ≤ L.TMinus := by
          have := hprops.2.2.2; dsimp [y₁]; linarith
        have hy₁_lt : L.hy₀ y₁ < L.TPlus := lt_of_le_of_lt hy₁_le hrep.2.1
        have hy₁_norm : ‖y₁‖ ≤ R₁ := by
          dsimp [y₁]; rw [L.flowYMinus_eq]
          exact (L.norm_flowY_le hK hα hdecay (le_of_lt hprops.1) hy_norm).trans
            (by dsimp [R₁]; linarith)
        have htb_le_p : L.tPlus y₁ ≤ t_plus_bd := by
          have h1 := L.switchAlongPlus_tPlus hy₁_lt
          have hb := hbound_plus y₁ (L.tPlus y₁) (le_of_lt (L.tPlus_pos hy₁_lt)) hy₁_norm
          exact (le_div_iff₀ hc₂).2 (by dsimp [B_plus]; linarith)
        refine ⟨t_a, ⟨le_of_lt hprops.1, hta_le⟩, hprops.1,
          fun s hs ↦ neg_pos.1 (hprops.2.2.1 s hs), neg_eq_zero.1 hprops.2.1,
          hy₁_le, L.tPlus_pos hy₁_lt, by linarith, ?_, ?_,
          L.TPlus_le_hy₀_flowYPlus_tPlus hy₁_lt⟩
        · intro s hs; rw [L.switchFun_flowPlus_eq, neg_eq_zero.1 hprops.2.1, zero_add]
          exact L.switchAlongPlus_pos_of_mem_Ioo hy₁_lt hs
        · rw [L.switchFun_flowPlus_eq, neg_eq_zero.1 hprops.2.1, zero_add]
          exact L.switchAlongPlus_tPlus hy₁_lt

/-- For every `B : ℝ` and every repelling-sliding `LinearizedSlowFast E F`, there exists an
initial state `(x, 0)` in `ℋ_+` (`‖0‖ = 0`) whose unique forward `F_+`-trajectory reaches `ℋ₀⁺` at
a first crossing time `t_ini > B`. -/
theorem exists_reach_time_gt_of_normY (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) (B : ℝ) :
    ∃ x : E, 0 < L.switchFun x 0 ∧
      ∃ t_ini : ℝ, B < t_ini ∧
        (∀ s ∈ Ico 0 t_ini, 0 < L.switchFun (L.flowXPlus s x) (L.flowYPlus s 0)) ∧
        L.switchFun (L.flowXPlus t_ini x) (L.flowYPlus t_ini 0) = 0 ∧
        L.TPlus ≤ L.hy₀ (L.flowYPlus t_ini 0) := by
  obtain ⟨K, α, _, hK, hα, _, hdecay, _⟩ := L.exists_exp_norm_bounds
  have hv_ex : ∃ v : E, L.hrdx₀ v ≠ 0 := by
    by_contra h
    apply L.hrdx₀_ne_zero
    ext v
    exact not_not.1 fun hne ↦ h ⟨v, hne⟩
  obtain ⟨v, hv⟩ := hv_ex
  let B₀ : ℝ := max B 0
  let M : ℝ := B₀ * |L.hrdx₀ L.fPlus₀| + ‖L.hy₀.comp L.gyInv‖ * (K + 1) * ‖L.yslPlus‖ + 1
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hM_pos : 0 < M := by positivity
  let x : E := (M / L.hrdx₀ v) • v
  have hsw0 : L.switchFun x 0 = M := by
    rw [switchFun_apply, map_zero, map_zero, sub_zero, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  obtain ⟨_, _, hreach⟩ := L.exists_reach_H0Plus hrep hM_pos.le
  obtain ⟨t_ini, ht_mem, ht_Ico, ht_sw, ht_H⟩ :=
    (hreach x 0 (by simpa using hM_pos.le) (by rw [hsw0, abs_of_pos hM_pos])).1
      (by rw [hsw0]; exact hM_pos)
  refine ⟨x, by rw [hsw0]; exact hM_pos, t_ini, ?_, ht_Ico, ht_sw, ht_H⟩
  by_contra hle; push Not at hle
  have ht_le_B₀ : t_ini ≤ B₀ := hle.trans (le_max_left B 0)
  have hsw_abs : |L.switchAlongPlus t_ini 0| ≤
      B₀ * |L.hrdx₀ L.fPlus₀| + ‖L.hy₀.comp L.gyInv‖ * (K + 1) * ‖L.yslPlus‖ := by
    rw [L.switchAlongPlus_eq]
    have h1 : |t_ini * L.hrdx₀ L.fPlus₀| ≤ B₀ * |L.hrdx₀ L.fPlus₀| := by
      rw [abs_mul, abs_of_nonneg ht_mem.1]
      exact mul_le_mul_of_nonneg_right ht_le_B₀ (abs_nonneg _)
    have h2 : |L.hy₀ (L.gyInv ((NormedSpace.exp (t_ini • L.gy₀) - 1) (0 - L.yslPlus)))| ≤
        ‖L.hy₀.comp L.gyInv‖ * (K + 1) * ‖L.yslPlus‖ :=
      L.abs_hy₀_gyInv_exp_sub_one_le hK (norm_nonneg L.yslPlus)
        (L.norm_exp_smul_sub_one_le_of_decay hK hα hdecay ht_mem.1)
        (by rw [zero_sub, norm_neg])
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hpos : 0 < L.switchFun (L.flowXPlus t_ini x) (L.flowYPlus t_ini 0) := by
    rw [L.switchFun_flowPlus_eq, hsw0]
    linarith [(abs_le.1 hsw_abs).1]
  exact hpos.ne' ht_sw

/-- Disproof of the literal `‖y‖`-only uniform reachability claim in Corollary 2 (`main.tex:986`):
for every repelling-sliding `LinearizedSlowFast E F` and every `R ≥ 0`, there is no uniform time
bound `t_bd ≥ 0` on reaching `ℋ₀⁺` valid over all `(x, y)` with `‖y‖ ≤ R` unless
`|L.switchFun x y|` is also bounded or `(x, y)` is restricted to `ℋ₀`. -/
theorem not_exists_uniform_reach_time_of_normY (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {R : ℝ} (hR : 0 ≤ R) :
    ¬ ∃ t_bd : ℝ, 0 ≤ t_bd ∧ ∀ (x : E) (y : F), ‖y‖ ≤ R →
      0 < L.switchFun x y → ∃ t_ini ∈ Icc (0 : ℝ) t_bd,
        L.switchFun (L.flowXPlus t_ini x) (L.flowYPlus t_ini y) = 0 ∧
        L.TPlus ≤ L.hy₀ (L.flowYPlus t_ini y) := by
  rintro ⟨t_bd, _, hbd⟩
  obtain ⟨x, hx_pos, t_ini, ht_gt, ht_Ico, _, _⟩ := L.exists_reach_time_gt_of_normY hrep t_bd
  obtain ⟨s, hs_mem, hs_sw, _⟩ := hbd x 0 (by simpa using hR) hx_pos
  exact (ht_Ico s ⟨hs_mem.1, hs_mem.2.trans_lt ht_gt⟩).ne' hs_sw

/-- Specialization of Corollary 2 to initial points `(x, y) ∈ ℋ₀`: when
`L.switchFun x y = 0`, the arrival-time bound `t_bd` depends strictly on `‖y‖ ≤ R` and covers both
the `F_+`-branch and every admissible `F_-`-branch (followed by `F_+`) leaving `ℋ₀ \ ℋ₀⁺`. -/
theorem exists_reach_H0Plus_on_H0 (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {R : ℝ} (hR : 0 ≤ R) :
    ∃ t_bd : ℝ, 0 ≤ t_bd ∧ ∀ (x : E) (y : F), ‖y‖ ≤ R → L.switchFun x y = 0 →
      L.TPlus ≤ L.hy₀ y ∨
      (L.hy₀ y < L.TPlus ∧
        (0 < L.tPlus y ∧ L.tPlus y ≤ t_bd ∧
          (∀ s ∈ Ioo 0 (L.tPlus y), 0 < L.switchFun (L.flowXPlus s x) (L.flowYPlus s y)) ∧
          L.switchFun (L.flowXPlus (L.tPlus y) x) (L.flowYPlus (L.tPlus y) y) = 0 ∧
          L.TPlus ≤ L.hy₀ (L.flowYPlus (L.tPlus y) y)) ∧
        ((∃ δ > 0, ∀ s ∈ Ioo 0 δ,
            L.switchFun (L.flowXMinus s x) (L.flowYMinus s y) < 0) →
          ∃ t_a ∈ Icc (0 : ℝ) t_bd, 0 < t_a ∧
            (∀ s ∈ Ioo 0 t_a, L.switchFun (L.flowXMinus s x) (L.flowYMinus s y) < 0) ∧
            L.switchFun (L.flowXMinus t_a x) (L.flowYMinus t_a y) = 0 ∧
            let x₁ := L.flowXMinus t_a x; let y₁ := L.flowYMinus t_a y
            L.hy₀ y₁ ≤ L.TMinus ∧
            0 < L.tPlus y₁ ∧ t_a + L.tPlus y₁ ≤ t_bd ∧
            (∀ s ∈ Ioo 0 (L.tPlus y₁),
              0 < L.switchFun (L.flowXPlus s x₁) (L.flowYPlus s y₁)) ∧
            L.switchFun (L.flowXPlus (L.tPlus y₁) x₁) (L.flowYPlus (L.tPlus y₁) y₁) = 0 ∧
            L.TPlus ≤ L.hy₀ (L.flowYPlus (L.tPlus y₁) y₁))) := by
  obtain ⟨t_bd, ht_bd, h⟩ := L.exists_reach_H0Plus hrep hR
  exact ⟨t_bd, ht_bd, fun x y hy hsw ↦
    (h x y hy (by rw [hsw, abs_zero]; exact hR)).2.2 hsw⟩

/-- Specialization of Corollary 2 to initial points `(x, y) ∈ ℋ_{0,su}`
(`L.switchFun x y = 0` and `T_- < h_y^0 y < T_+`): both admissible non-sliding trajectories
leaving `ℋ_{0,su}` (entering `ℋ_+` via `F_+`, or entering `ℋ_-` via `F_-` and then `ℋ_+` via
`F_+`) reach `ℋ₀⁺` within a uniform time `t_bd` depending strictly on `‖y‖ ≤ R`. -/
theorem exists_reach_H0Plus_on_H0su (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {R : ℝ} (hR : 0 ≤ R) :
    ∃ t_bd : ℝ, 0 ≤ t_bd ∧ ∀ (x : E) (y : F), ‖y‖ ≤ R → L.switchFun x y = 0 →
      L.TMinus < L.hy₀ y → L.hy₀ y < L.TPlus →
      (0 < L.tPlus y ∧ L.tPlus y ≤ t_bd ∧
        (∀ s ∈ Ioo 0 (L.tPlus y), 0 < L.switchFun (L.flowXPlus s x) (L.flowYPlus s y)) ∧
        L.switchFun (L.flowXPlus (L.tPlus y) x) (L.flowYPlus (L.tPlus y) y) = 0 ∧
        L.TPlus ≤ L.hy₀ (L.flowYPlus (L.tPlus y) y)) ∧
      (∃ t_a ∈ Icc (0 : ℝ) t_bd, 0 < t_a ∧
        (∀ s ∈ Ioo 0 t_a, L.switchFun (L.flowXMinus s x) (L.flowYMinus s y) < 0) ∧
        L.switchFun (L.flowXMinus t_a x) (L.flowYMinus t_a y) = 0 ∧
        let x₁ := L.flowXMinus t_a x; let y₁ := L.flowYMinus t_a y
        L.hy₀ y₁ ≤ L.TMinus ∧
        0 < L.tPlus y₁ ∧ t_a + L.tPlus y₁ ≤ t_bd ∧
        (∀ s ∈ Ioo 0 (L.tPlus y₁),
          0 < L.switchFun (L.flowXPlus s x₁) (L.flowYPlus s y₁)) ∧
        L.switchFun (L.flowXPlus (L.tPlus y₁) x₁) (L.flowYPlus (L.tPlus y₁) y₁) = 0 ∧
        L.TPlus ≤ L.hy₀ (L.flowYPlus (L.tPlus y₁) y₁)) := by
  obtain ⟨t_bd, ht_bd, h⟩ := L.exists_reach_H0Plus_on_H0 hrep hR
  refine ⟨t_bd, ht_bd, fun x y hy hsw hy_gt hy_lt ↦ ?_⟩
  rcases h x y hy hsw with hge | ⟨_, hplus, hminus⟩
  · exact absurd hge (not_le_of_gt hy_lt)
  · refine ⟨hplus, hminus ⟨L.tMinus y, L.tMinus_pos hy_gt, fun s hs ↦ ?_⟩⟩
    rw [L.switchFun_flowMinus_eq, hsw, zero_add]
    exact L.switchAlongMinus_neg_of_mem_Ioo hy_gt hs

end General

end LinearizedSlowFast

end Papers.arxiv_2508_03942
