module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalal Daw, Marko Nedeljkov, Sanja Ružičić,
   "Maximal dissipation and shallow water flow -- the dam-break problem", arXiv:2502.08329,
   https://arxiv.org/abs/2502.08329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08329.WeakDamEdgeLimits

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positive-Time Energy-Rate Invariance for `IsWeakDamSolution`

Proves `hasDerivWithinAt_weakDamSolution_eq_damWave_gt` (for the fixed-bed-trace class
`IsWeakDamSolution`) and `hasDerivWithinAt_weakDamSolutionCadlag_eq_damWave_gt_of_eq` (for the
unrestricted càdlàg branching class `IsWeakDamSolutionCadlag` at `[b] = maxDepthRoot`): any
competitor agreeing with an admissible dam-break Riemann solution `W` (`IsDamRiemannSolution`) on
`[0, τ)` for `τ ∈ Ioo 0 T` has the exact same forward time derivative of `intervalTotalEnergy` at
`t = τ` as `W` under the stated bed-trace hypotheses.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08329

open MeasureTheory Set Filter Topology

section PosTauInvariance

private lemma rarefactionOneFan_depth_pos_of_le {g h₁ u₁ ξ : ℝ} (hg : 0 < g) {h₀ : ℝ}
    (hh₀ : 0 < h₀) (hxi : ξ ≤ u₁ + 2 * Real.sqrt (g * h₁) - 3 * Real.sqrt (g * h₀)) :
    0 < rarefactionOneFan g h₁ u₁ ξ 0 := by
  rw [rarefactionOneFan_zero]
  have hsq : 0 < Real.sqrt (g * h₀) := Real.sqrt_pos.mpr (mul_pos hg hh₀)
  have hdiff : 0 < u₁ + 2 * Real.sqrt (g * h₁) - ξ := by linarith
  exact div_pos (sq_pos_of_pos hdiff) (by linarith)

private lemma rarefactionOneFan_depth_lt_of_gt {g h₁ u₁ ξ : ℝ} (hg : 0 < g) (hh₁ : 0 < h₁)
    (hxi_gt : u₁ - Real.sqrt (g * h₁) < ξ) (hxi_le : ξ ≤ u₁ + 2 * Real.sqrt (g * h₁)) :
    rarefactionOneFan g h₁ u₁ ξ 0 < h₁ := by
  rw [rarefactionOneFan_zero]
  have hdiff_nn : 0 ≤ u₁ + 2 * Real.sqrt (g * h₁) - ξ := by linarith
  have hdiff_lt : u₁ + 2 * Real.sqrt (g * h₁) - ξ < 3 * Real.sqrt (g * h₁) := by linarith
  have hsq_lt : (u₁ + 2 * Real.sqrt (g * h₁) - ξ) ^ 2 < (3 * Real.sqrt (g * h₁)) ^ 2 :=
    sq_lt_sq' (by linarith) hdiff_lt
  have h9 : (3 * Real.sqrt (g * h₁)) ^ 2 / (9 * g) = h₁ := by
    rw [mul_pow, Real.sq_sqrt (mul_pos hg hh₁).le]
    field_simp [hg.ne']
    ring
  calc
    (u₁ + 2 * Real.sqrt (g * h₁) - ξ) ^ 2 / (9 * g) < (3 * Real.sqrt (g * h₁)) ^ 2 / (9 * g) :=
      div_lt_div_of_pos_right hsq_lt (by linarith)
    _ = h₁ := h9

private lemma rarefactionVacuumProfile_zero_state (g x t : ℝ) (ht : 0 < t) (hx : 0 ≤ x) :
    rarefactionVacuumProfile g 0 0 x t = ![0, 0] := by
  rw [rarefactionVacuumProfile_def]
  simp [ht.not_ge, hx.not_gt]

private lemma ae_ne_real_rates (c : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ c := by
  simp [ae_iff]

private lemma damWave_front_bounds_of_const {g b₀ b₁ T L τ : ℝ} {Vₗ V₀ V₁ : Fin 2 → ℝ}
    {W : ℝ → ℝ → Fin 2 → ℝ}
    (hg : 0 < g) (hhₗ : 0 < Vₗ 0) (hT : 0 < T)
    (hτ : τ ∈ Ioo 0 T) (hL : 0 < L)
    (hconn : IsDamConnection g b₀ b₁ Vₗ V₀ V₁)
    (hW : (((V₀ = Vₗ ∨ IsOneShock g Vₗ V₀) ∧ W = damWaveProfile g Vₗ V₀ V₁) ∨
      (IsOneRarefaction g Vₗ V₀ ∧ W = damLeftRarefactionProfile g Vₗ V₀ V₁)))
    (hconst : ∀ t ∈ Ioc 0 T, ∀ x, L < |x| → W x t = W (-L) t ∨ W x t = W L t) :
    ∃ frontL : ℝ,
      (V₀ = Vₗ → frontL = 0) ∧
      (IsOneShock g Vₗ V₀ → frontL = oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)) ∧
      (IsOneRarefaction g Vₗ V₀ → frontL = Vₗ 1 - Real.sqrt (g * Vₗ 0)) ∧
      -L < frontL * τ ∧
      (V₁ = ![0, 0] ∨ (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * τ < L) := by
  classical
  let frontL : ℝ :=
    if V₀ = Vₗ then 0
    else if IsOneShock g Vₗ V₀ then oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
    else Vₗ 1 - Real.sqrt (g * Vₗ 0)
  have hleft_pos : ∀ t ∈ Ioc 0 T, ∀ x, x < 0 → 0 < W x t 0 := by
    intro t ht x hx
    rcases hW with ⟨hleft, rfl⟩ | ⟨hR1, rfl⟩
    · simp only [damWaveProfile_def, ht.1.not_ge, ↓reduceIte, hx]
      split_ifs
      · exact hhₗ
      · rcases hleft with rfl | hS1
        · exact hhₗ
        · exact hhₗ.trans hS1.2.1
    · simp only [damLeftRarefactionProfile_def, ht.1.not_ge, ↓reduceIte, hx]
      have hV₀_pos : 0 < V₀ 0 := hR1.1
      split_ifs with hl hr
      · exact hhₗ
      · have hle_r : x / t ≤ V₀ 1 - Real.sqrt (g * V₀ 0) :=
          (div_lt_iff₀ ht.1).mpr hr |>.le
        have hconst_inv : Vₗ 1 + 2 * Real.sqrt (g * Vₗ 0) = V₀ 1 + 2 * Real.sqrt (g * V₀ 0) := by
          rw [hR1.2.2, oneRarefactionVelocity_def]; ring
        have hxi_le : x / t ≤ Vₗ 1 + 2 * Real.sqrt (g * Vₗ 0) - 3 * Real.sqrt (g * V₀ 0) := by
          linarith [hle_r, hconst_inv]
        exact rarefactionOneFan_depth_pos_of_le hg hV₀_pos hxi_le
      · exact hV₀_pos
  have hright_nonneg : V₁ = ![0, 0] ∨ (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * T ≤ L := by
    rcases hconn.2.2.2 with hV1_0 | hVac
    · exact Or.inl hV1_0
    · right
      by_contra hlt_neg
      have hLT : L < (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * T := lt_of_not_ge hlt_neg
      let r₁ := V₁ 1 + 2 * Real.sqrt (g * V₁ 0)
      let x₂ := r₁ * T + 1
      have hsq : 0 < Real.sqrt (g * V₁ 0) := Real.sqrt_pos.mpr (mul_pos hg hVac.1)
      have hr_pos : 0 < r₁ := by dsimp [r₁]; linarith [hVac.2.1]
      have hx₂_pos : 0 < x₂ := by dsimp [x₂]; nlinarith
      have hL_lt_x₂ : L < |x₂| := by rw [abs_of_pos hx₂_pos]; dsimp [x₂]; linarith
      have hWL_neg : 0 < W (-L) T 0 := hleft_pos T ⟨hT, le_rfl⟩ (-L) (by linarith)
      have hWL_pos : 0 < W L T 0 := by
        have hWR : W L T = rarefactionVacuumProfile g (V₁ 0) (V₁ 1) L T := by
          rcases hW with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            simp [damWaveProfile_def, damLeftRarefactionProfile_def, hT.not_ge, hL.not_gt]
        rw [hWR, rarefactionVacuumProfile_def]
        simp only [hT.not_ge, ↓reduceIte, hLT]
        split_ifs
        · exact hVac.1
        · have hxi : L / T < V₁ 1 + 2 * Real.sqrt (g * V₁ 0) := (div_lt_iff₀ hT).mpr hLT
          rw [rarefactionOneFan_zero]
          exact div_pos (sq_pos_of_pos (sub_pos.mpr hxi)) (by linarith)
      have hWx₂ : W x₂ T = ![0, 0] := by
        have hWR : W x₂ T = rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x₂ T := by
          rcases hW with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            simp [damWaveProfile_def, damLeftRarefactionProfile_def, hT.not_ge, hx₂_pos.not_gt]
        rw [hWR, rarefactionVacuumProfile_def]
        have hnotr : ¬ x₂ < (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * T := by
          dsimp [x₂, r₁]; linarith
        have hsq0 : 0 ≤ Real.sqrt (g * V₁ 0) := Real.sqrt_nonneg _
        have hnotl : ¬ x₂ < (V₁ 1 - Real.sqrt (g * V₁ 0)) * T := by
          dsimp [x₂, r₁]; nlinarith
        simp only [hT.not_ge, ↓reduceIte, hnotr, hnotl]
      rcases hconst T ⟨hT, le_rfl⟩ x₂ hL_lt_x₂ with h_eq | h_eq
      · have h0 : W x₂ T 0 = 0 := by rw [hWx₂]; rfl
        have h1 := congrArg (fun V ↦ V 0) h_eq
        linarith
      · have h0 : W x₂ T 0 = 0 := by rw [hWx₂]; rfl
        have h1 := congrArg (fun V ↦ V 0) h_eq
        linarith
  have hright_tau : V₁ = ![0, 0] ∨ (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * τ < L := by
    rcases hright_nonneg with h0 | hle
    · exact Or.inl h0
    · rcases hconn.2.2.2 with h0 | hVac
      · exact Or.inl h0
      · right
        have hsq : 0 < Real.sqrt (g * V₁ 0) := Real.sqrt_pos.mpr (mul_pos hg hVac.1)
        have hr_pos : 0 < V₁ 1 + 2 * Real.sqrt (g * V₁ 0) := by linarith [hVac.2.1]
        exact (mul_lt_mul_of_pos_left hτ.2 hr_pos).trans_le hle
  have hW_L_zero : W L T = ![0, 0] := by
    have hWR : W L T = rarefactionVacuumProfile g (V₁ 0) (V₁ 1) L T := by
      rcases hW with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        simp [damWaveProfile_def, damLeftRarefactionProfile_def, hT.not_ge, hL.not_gt]
    rw [hWR, rarefactionVacuumProfile_def]
    rcases hright_nonneg with rfl | hle
    · have hnot : ¬ L < (0 : ℝ) := hL.not_gt
      simp [hT.not_ge, hnot]
    · have hsq : 0 ≤ Real.sqrt (g * V₁ 0) := Real.sqrt_nonneg _
      have hlt : V₁ 1 - Real.sqrt (g * V₁ 0) ≤ V₁ 1 + 2 * Real.sqrt (g * V₁ 0) := by linarith
      have hnotl : ¬ L < (V₁ 1 - Real.sqrt (g * V₁ 0)) * T :=
        not_lt_of_ge ((mul_le_mul_of_nonneg_right hlt hT.le).trans hle)
      simp [hT.not_ge, hle.not_gt, hnotl]
  have hleft_tau : -L < frontL * τ := by
    by_cases hf0 : 0 ≤ frontL
    · nlinarith [hτ.1]
    · have hf_neg : frontL < 0 := lt_of_not_ge hf0
      by_contra hle_neg
      have hle_tau : frontL * τ ≤ -L := le_of_not_gt hle_neg
      have hlt_T : frontL * T < -L := (mul_lt_mul_of_neg_left hτ.2 hf_neg).trans_le hle_tau
      let x₁ := frontL * T - 1
      have hx₁_neg : x₁ < 0 := by dsimp [x₁]; nlinarith
      have hx₁_abs : L < |x₁| := by rw [abs_of_neg hx₁_neg]; dsimp [x₁]; linarith
      rcases hW with ⟨hleft, rfl⟩ | ⟨hR1, rfl⟩
      · rcases hleft with rfl | hS1
        · simp [frontL] at hf_neg
        · have hnot : ¬ V₀ = Vₗ := fun heq ↦ by linarith [heq ▸ hS1.2.1]
          have hfr : frontL = oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) := by
            simp [frontL, hnot, hS1]
          have hx₁_val : damWaveProfile g Vₗ V₀ V₁ x₁ T = Vₗ := by
            have hxc : x₁ < oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * T := by
              rw [← hfr]; dsimp [x₁]; linarith
            simp [damWaveProfile_def, hT.not_ge, hx₁_neg, hxc]
          have hL_val : damWaveProfile g Vₗ V₀ V₁ (-L) T = V₀ := by
            have hcL : ¬ -L < oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * T := by
              rw [← hfr]; exact hlt_T.not_gt
            simp [damWaveProfile_def, hT.not_ge, show (-L : ℝ) < 0 by linarith, hcL]
          rcases hconst T ⟨hT, le_rfl⟩ x₁ hx₁_abs with heq | heq
          · have h0 := congrArg (fun V ↦ V 0) heq
            rw [hx₁_val, hL_val] at h0
            linarith [hS1.2.1]
          · have h0 := congrArg (fun V ↦ V 0) heq
            simp only [hx₁_val, hW_L_zero, Matrix.cons_val_zero] at h0
            linarith
      · have hnot : ¬ V₀ = Vₗ := fun heq ↦ by linarith [heq ▸ hR1.2.1]
        have hnotS : ¬ IsOneShock g Vₗ V₀ := fun hS1 ↦ by linarith [hS1.2.1, hR1.2.1]
        have hfr : frontL = Vₗ 1 - Real.sqrt (g * Vₗ 0) := by simp [frontL, hnot, hnotS]
        have hx₁_val : damLeftRarefactionProfile g Vₗ V₀ V₁ x₁ T = Vₗ := by
          have hxc : x₁ < (Vₗ 1 - Real.sqrt (g * Vₗ 0)) * T := by
            rw [← hfr]; dsimp [x₁]; linarith
          simp [damLeftRarefactionProfile_def, hT.not_ge, hx₁_neg, hxc]
        have hL_depth : damLeftRarefactionProfile g Vₗ V₀ V₁ (-L) T 0 < Vₗ 0 := by
          have hnotl : ¬ -L < (Vₗ 1 - Real.sqrt (g * Vₗ 0)) * T := by
            rw [← hfr]; exact hlt_T.not_gt
          simp only [damLeftRarefactionProfile_def, hT.not_ge, ↓reduceIte,
            show (-L : ℝ) < 0 by linarith, hnotl]
          split_ifs with hr
          · have hlt_xi : Vₗ 1 - Real.sqrt (g * Vₗ 0) < (-L) / T :=
              (lt_div_iff₀ hT).mpr (by rw [← hfr]; exact hlt_T)
            have hle_xi : (-L) / T ≤ Vₗ 1 + 2 * Real.sqrt (g * Vₗ 0) := by
              have hr_lt : (-L) / T < V₀ 1 - Real.sqrt (g * V₀ 0) := (div_lt_iff₀ hT).mpr hr
              have hconst_inv :
                  Vₗ 1 + 2 * Real.sqrt (g * Vₗ 0) = V₀ 1 + 2 * Real.sqrt (g * V₀ 0) := by
                rw [hR1.2.2, oneRarefactionVelocity_def]; ring
              have hsq : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
              linarith
            exact rarefactionOneFan_depth_lt_of_gt hg hhₗ hlt_xi hle_xi
          · exact hR1.2.1
        rcases hconst T ⟨hT, le_rfl⟩ x₁ hx₁_abs with heq | heq
        · have h0 := congrArg (fun V ↦ V 0) heq
          rw [hx₁_val] at h0
          linarith
        · have h0 := congrArg (fun V ↦ V 0) heq
          simp only [hx₁_val, hW_L_zero, Matrix.cons_val_zero] at h0
          linarith
  refine ⟨frontL, ?_, ?_, ?_, hleft_tau, hright_tau⟩
  · intro heq; simp [frontL, heq]
  · intro hS1
    have hne : V₀ ≠ Vₗ := fun heq ↦ by linarith [heq ▸ hS1.2.1]
    simp [frontL, hne, hS1]
  · intro hR1
    have hne : V₀ ≠ Vₗ := fun heq ↦ by linarith [heq ▸ hR1.2.1]
    have hnotS : ¬ IsOneShock g Vₗ V₀ := fun hS1 ↦ by linarith [hS1.2.1, hR1.2.1]
    simp [frontL, hne, hnotS]

private lemma oneRarefaction_tail_nonpos_left {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (hR1 : IsOneRarefaction g Vₗ V₀)
    (hlam0 : PDE.ShallowWater.swEigenvalues g V₀ 0 ≤ 0) :
    Vₗ 1 - Real.sqrt (g * Vₗ 0) < 0 := by
  have hlt : Vₗ 1 - Real.sqrt (g * Vₗ 0) < V₀ 1 - Real.sqrt (g * V₀ 0) := by
    rw [hR1.2.2, oneRarefactionVelocity_def]
    have hsq : Real.sqrt (g * V₀ 0) < Real.sqrt (g * Vₗ 0) :=
      Real.sqrt_lt_sqrt (mul_pos hg hR1.1).le (mul_lt_mul_of_pos_left hR1.2.1 hg)
    linarith
  rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def] at hlam0
  linarith

private lemma damWave_raref1_left_cont {g τ L : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (hτ : 0 < τ) (hR1 : IsOneRarefaction g Vₗ V₀)
    (hl_lt_r : (Vₗ 1 - Real.sqrt (g * Vₗ 0)) * τ < (V₀ 1 - Real.sqrt (g * V₀ 0)) * τ) :
    let l₁ := Vₗ 1 - Real.sqrt (g * Vₗ 0)
    let r₁ := V₀ 1 - Real.sqrt (g * V₀ 0)
    let U_ref : ℝ → Fin 2 → ℝ := fun x ↦
      if x < l₁ * τ then Vₗ
      else if x < r₁ * τ then rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / τ)
      else V₀;
    ContinuousOn U_ref (Icc (-L) 0) := by
  intro l₁ r₁ U_ref
  have hhₗ : 0 < Vₗ 0 := hR1.1.trans hR1.2.1
  have hfan_cont : Continuous (fun x ↦ rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / τ)) := by
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · change Continuous (fun x ↦ rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / τ) 0)
      simp only [rarefactionOneFan_zero]; fun_prop
    · change Continuous (fun x ↦ rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / τ) 1)
      simp only [rarefactionOneFan_one]; fun_prop
  have hmatch_l : ∀ x ∈ Icc (-L) 0, x = l₁ * τ →
      Vₗ = rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / τ) := by
    rintro x _ rfl
    rw [mul_div_cancel_right₀ _ hτ.ne']
    have heq := rarefactionOneFan_left_eq hg hhₗ.le (u₁ := Vₗ 1)
    have hvec : ![Vₗ 0, Vₗ 1] = Vₗ := by ext i; fin_cases i <;> rfl
    exact (heq.trans hvec).symm
  have hmatch_r : ∀ x ∈ Icc (-L) 0, x = r₁ * τ →
      rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / τ) = V₀ := by
    rintro x _ rfl
    rw [mul_div_cancel_right₀ _ hτ.ne']
    have hinv : Vₗ 1 + 2 * Real.sqrt (g * Vₗ 0) = V₀ 1 + 2 * Real.sqrt (g * V₀ 0) := by
      rw [hR1.2.2, oneRarefactionVelocity_def]; ring
    ext i; fin_cases i
    · change rarefactionOneFan g (Vₗ 0) (Vₗ 1) r₁ 0 = V₀ 0
      rw [rarefactionOneFan_zero]
      have hsub : Vₗ 1 + 2 * Real.sqrt (g * Vₗ 0) - r₁ = 3 * Real.sqrt (g * V₀ 0) := by
        dsimp [r₁]; linarith
      rw [hsub, mul_pow, Real.sq_sqrt (mul_pos hg hR1.1).le]
      field_simp [hg.ne']; ring
    · change rarefactionOneFan g (Vₗ 0) (Vₗ 1) r₁ 1 = V₀ 1
      rw [rarefactionOneFan_one]
      have hsum : Vₗ 1 + 2 * Real.sqrt (g * Vₗ 0) + 2 * r₁ = 3 * V₀ 1 := by
        dsimp [r₁]; linarith
      rw [hsum]; ring
  let G1 : ℝ → Fin 2 → ℝ := fun x ↦
    if x ∈ Iic (r₁ * τ) then rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / τ) else V₀
  have hG1 : ContinuousOn G1 (Icc (-L) 0) := by
    refine ContinuousOn.if (fun x hx ↦ ?_) hfan_cont.continuousOn continuousOn_const
    change x ∈ Icc (-L) 0 ∩ frontier (Iic (r₁ * τ)) at hx
    rw [frontier_Iic] at hx
    exact hmatch_r x hx.1 hx.2
  let G2 : ℝ → Fin 2 → ℝ := fun x ↦ if x ∈ Iic (l₁ * τ) then Vₗ else G1 x
  have hG2 : ContinuousOn G2 (Icc (-L) 0) := by
    refine ContinuousOn.if (fun x hx ↦ ?_) continuousOn_const (hG1.mono inter_subset_left)
    change x ∈ Icc (-L) 0 ∩ frontier (Iic (l₁ * τ)) at hx
    rw [frontier_Iic] at hx
    have hx_eq : x = l₁ * τ := mem_singleton_iff.mp hx.2
    subst hx_eq
    have hle : l₁ * τ ≤ r₁ * τ := hl_lt_r.le
    dsimp [G1]
    simp only [mem_Iic, hle, ↓reduceIte]
    exact hmatch_l _ hx.1 rfl
  refine hG2.congr fun x hx ↦ ?_
  have hlt' : l₁ * τ < r₁ * τ := hl_lt_r
  dsimp [G2, G1, U_ref]
  rcases lt_trichotomy x (l₁ * τ) with hltl | rfl | hgtl
  · simp [hltl, hltl.le]
  · simp only [mem_Iic, le_refl, ↓reduceIte, lt_self_iff_false, hlt']
    exact (hmatch_l _ hx rfl).symm
  · rcases lt_trichotomy x (r₁ * τ) with hltr | rfl | hgtr
    · simp [hgtl.not_gt, hgtl.not_ge, hltr, hltr.le]
    · simp only [mem_Iic, not_le.mpr hgtl, ↓reduceIte, le_refl, hgtl.not_gt, lt_self_iff_false]
      exact (hmatch_r _ hx rfl).symm
    · simp [hgtl.not_gt, hgtl.not_ge, hgtr.not_gt, hgtr.not_ge]

private lemma hasDerivWithinAt_weakDamSolution_agree_lt_eq_rate
    {g b₀ b₁ b_lo b_hi T L τ dW frontL : ℝ} {Vₗ V₀ V₁ : Fin 2 → ℝ}
    {W W_sol : ℝ → ℝ → Fin 2 → ℝ}
    (hg : 0 < g) (hb : b₀ < b₁) (hhₗ : 0 < Vₗ 0) (huₗ : 0 ≤ Vₗ 1)
    (hτ : τ ∈ Ioo 0 T) (hL : 0 < L)
    (hconn : IsDamConnection g b₀ b₁ Vₗ V₀ V₁)
    (hW : (((V₀ = Vₗ ∨ IsOneShock g Vₗ V₀) ∧ W = damWaveProfile g Vₗ V₀ V₁) ∨
      (IsOneRarefaction g Vₗ V₀ ∧ W = damLeftRarefactionProfile g Vₗ V₀ V₁)))
    (hfrontL0 : V₀ = Vₗ → frontL = 0)
    (hfrontLS : IsOneShock g Vₗ V₀ → frontL = oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0))
    (hfrontLR : IsOneRarefaction g Vₗ V₀ → frontL = Vₗ 1 - Real.sqrt (g * Vₗ 0))
    (hfrontL : -L < frontL * τ)
    (hfrontR : V₁ = ![0, 0] ∨ (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * τ < L)
    (hweak : IsWeakDamSolution g b₀ b₁ T Vₗ W_sol)
    (hagree : ∀ t < τ, ∀ x : ℝ, W_sol x t = W x t)
    (hdW : HasDerivWithinAt
      (fun t ↦ intervalTotalEnergy g (bedStep b_lo b_hi) W_sol L t) dW (Ici τ) τ) :
    ∃ rateL : ℝ,
      (V₀ = Vₗ → rateL = 0) ∧
      (IsOneShock g Vₗ V₀ → rateL = leftShockEnergyProd g b_lo (Vₗ 0) (Vₗ 1) (V₀ 0)) ∧
      (IsOneRarefaction g Vₗ V₀ → rateL = swLitEnergyFlux g b_lo Vₗ - swLitEnergyFlux g b_lo V₀) ∧
      dW = rateL + swLitEnergyFlux g b_hi V₁ := by
  classical
  have hT : 0 < T := hweak.ht_pos
  have hsolW : IsDamRiemannSolution g b₀ b₁ Vₗ W := ⟨V₀, V₁, hconn, hW⟩
  have hweak_W : IsWeakDamSolution g b₀ b₁ T Vₗ W :=
    isWeakDamSolution_of_isDamRiemannSolution hg hb hhₗ huₗ hT hsolW
  have hV0_pos : 0 < V₀ 0 := by
    rcases hW with ⟨rfl | hS1, _⟩ | ⟨hR1, _⟩
    · exact hhₗ
    · exact hhₗ.trans hS1.2.1
    · exact hR1.1
  have hfrontL' : -L < frontL * τ := hfrontL
  have hbox : ∃ r > 0, ∀ t ∈ Ico 0 τ,
      (∀ x ∈ Ioo (-L - r) (-L + r), W_sol x t = Vₗ) ∧
      (∀ x ∈ Ioo (L - r) (L + r), W_sol x t = ![0, 0]) := by
    let rL : ℝ := L + min 0 (frontL * τ)
    let rR : ℝ := if V₁ = ![0, 0] then L else L - (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * τ
    have hrL_pos : 0 < rL := by
      have : -L < min 0 (frontL * τ) := lt_min (by linarith) hfrontL'
      dsimp [rL]; linarith
    have hrR_pos : 0 < rR := by
      dsimp [rR]
      split_ifs with h0
      · exact hL
      · linarith [hfrontR.resolve_left h0]
    let r := min (L / 2) (min rL rR) / 2
    have hr_pos : 0 < r := by positivity
    have hr_ltL : r < L := by
      dsimp [r]; linarith [min_le_left (L / 2) (min rL rR)]
    have hr_L : -L + r < min 0 (frontL * τ) := by
      have h1 : r ≤ rL / 2 :=
        div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
      dsimp [rL] at h1; linarith
    have hr_R : ∀ hne : V₁ ≠ ![0, 0], (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * τ < L - r := by
      intro hne
      have h1 : r ≤ rR / 2 :=
        div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
      have hrp : rR = L - (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * τ := by simp [rR, hne]
      rw [hrp] at h1; linarith
    refine ⟨r, hr_pos, fun t ht ↦ ?_⟩
    have hag : ∀ x, W_sol x t = W x t := hagree t ht.2
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hx0 : x < 0 := by linarith [hx.2, min_le_left (0 : ℝ) (frontL * τ)]
        rw [hag x]
        rcases hW with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · simp [hx0]
        · simp [hx0]
      · have hx0 : 0 < x := by linarith [hx.1]
        rw [hag x]
        rcases hW with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · simp [hx0.not_gt]
        · simp [hx0.not_gt]
    · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hx0 : x < 0 := by linarith [hx.2, min_le_left (0 : ℝ) (frontL * τ)]
        have hxf : x < frontL * t := by
          have hf_t : min 0 (frontL * τ) ≤ frontL * t := by
            by_cases hfn : 0 ≤ frontL
            · exact (min_le_left _ _).trans (mul_nonneg hfn ht_pos.le)
            · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left ht.2.le (le_of_not_ge hfn))
          linarith [hx.2]
        rw [hag x]
        rcases hW with ⟨hleft, rfl⟩ | ⟨hR1, rfl⟩
        · rcases hleft with rfl | hS1
          · simp [damWaveProfile_def, ht_pos.not_ge, hx0]
          · have hfr : frontL = oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) := hfrontLS hS1
            rw [hfr] at hxf
            simp [damWaveProfile_def, ht_pos.not_ge, hx0, hxf]
        · have hfr : frontL = Vₗ 1 - Real.sqrt (g * Vₗ 0) := hfrontLR hR1
          rw [hfr] at hxf
          simp [damLeftRarefactionProfile_def, ht_pos.not_ge, hx0, hxf]
      · have hx0 : 0 < x := by linarith [hx.1]
        rw [hag x]
        have hWR : W x t = rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x t := by
          rcases hW with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            simp [damWaveProfile_def, damLeftRarefactionProfile_def, ht_pos.not_ge, hx0.not_gt]
        rw [hWR]
        rcases hconn.2.2.2 with h0 | hVac
        · rw [h0, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact rarefactionVacuumProfile_zero_state g x t ht_pos hx0.le
        · rw [rarefactionVacuumProfile_def]
          have hne : V₁ ≠ ![0, 0] := fun h0 ↦ by have := hVac.1; simp [h0] at this
          have hsq : 0 ≤ Real.sqrt (g * V₁ 0) := Real.sqrt_nonneg _
          have hr_pos : 0 < V₁ 1 + 2 * Real.sqrt (g * V₁ 0) := by linarith [hVac.2.1]
          have hx_gt : (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * t < x := by
            have hmul := mul_le_mul_of_nonneg_left ht.2.le hr_pos.le
            linarith [hr_R hne, hx.1]
          have hl_gt : (V₁ 1 - Real.sqrt (g * V₁ 0)) * t < x := by
            have : V₁ 1 - Real.sqrt (g * V₁ 0) ≤ V₁ 1 + 2 * Real.sqrt (g * V₁ 0) := by linarith
            linarith [mul_le_mul_of_nonneg_right this ht_pos.le]
          simp [ht_pos.not_ge, hx_gt.not_gt, hl_gt.not_gt]
  obtain ⟨V₀_bar, V₁_bar, _, _, hcV₀, hcV₁, _, _, hbt_oo, _, _, _, _, _, hgt_chain⟩ :=
    hweak.bed_traces
  obtain ⟨δ, hδ, _, segs_L, segs_R, hc_L, hc_R⟩ := hgt_chain τ hτ L hL hbox
  have hderiv_L := isSWChain_hasDerivWithinAt_any_bed (b' := b_lo) hg hδ hc_L
  have hderiv_R := isSWChain_hasDerivWithinAt_any_bed (b' := b_hi) hg hδ hc_R
  have hderiv_sum := hderiv_L.add hderiv_R
  have hev : (fun t ↦ intervalTotalEnergy g (bedStep b_lo b_hi) W_sol L t) =ᶠ[𝓝[≥] τ]
      fun t ↦ (∫ x in (-L)..0, swEnergy g b_lo (W_sol x t)) +
        (∫ x in (0 : ℝ)..L, swEnergy g b_hi (W_sol x t)) := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (lt_add_of_pos_right τ hδ)] with t ht_lt ht_ge
    exact bedStep_integral_split hL
      (isSWChain_intervalIntegrable_any_bed hc_L t ⟨ht_ge, ht_lt⟩)
      (isSWChain_intervalIntegrable_any_bed hc_R t ⟨ht_ge, ht_lt⟩)
  have hd_eq : dW =
      (swLitEnergyFlux g b_lo Vₗ - swLitEnergyFlux g b_lo (V₀_bar τ) +
        (segs_L.map (segEnergyProd g b₀)).sum) +
      (swLitEnergyFlux g b_hi (V₁_bar τ) + (segs_R.map (segEnergyProd g b₁)).sum) := by
    have heq := (uniqueDiffWithinAt_Ici τ).eq_deriv _ hdW
      (hderiv_sum.congr_of_eventuallyEq hev (hev.eq_of_nhdsWithin le_rfl))
    simpa [swLitEnergyFlux_zero_depth] using heq
  have hint_tau_W : ∀ a b : ℝ, ∀ i : Fin 2, ∫ x in a..b, W_sol x τ i = ∫ x in a..b, W x τ i := by
    intro a b i
    have h1 : ContinuousOn (fun t ↦ ∫ x in a..b, W_sol x t i) (Icc 0 T) := hweak.weak_cont a b i
    have h2 : ContinuousOn (fun t ↦ ∫ x in a..b, W x t i) (Icc 0 T) := hweak_W.weak_cont a b i
    have heq_Ioo : EqOn (fun t ↦ ∫ x in a..b, W_sol x t i)
        (fun t ↦ ∫ x in a..b, W x t i) (Ioo 0 τ) := fun t ht ↦
      intervalIntegral.integral_congr (fun x _ ↦ congrArg (fun V ↦ V i) (hagree t ht.2 x))
    refine continuousOn_eqOn_closure h1 h2 heq_Ioo (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc le_rfl hτ.2.le)) ⟨?_, Ioo_subset_Icc_self hτ⟩
    rw [closure_Ioo hτ.1.ne]
    exact right_mem_Icc.mpr hτ.1.le
  have hV1_Ioo : ∀ t' ∈ Ioo 0 τ, VacEq (V₁_bar t') V₁ := by
    intro t' ht'
    obtain ⟨r, hr, hbox_tau⟩ := hbox
    have hbox' : ∃ r > 0, ∀ t ∈ Ico 0 t',
        (∀ x ∈ Ioo (-L - r) (-L + r), W_sol x t = Vₗ) ∧
        (∀ x ∈ Ioo (L - r) (L + r), W_sol x t = ![0, 0]) :=
      ⟨r, hr, fun t ht ↦ hbox_tau t ⟨ht.1, ht.2.trans ht'.2⟩⟩
    obtain ⟨δ₁, hδ₁, _, _, segs_R1, _, hc_R1⟩ :=
      hgt_chain t' ⟨ht'.1, ht'.2.trans hτ.2⟩ L hL hbox'
    let δ₁' := min δ₁ (τ - t')
    have hδ₁' : 0 < δ₁' := lt_min hδ₁ (sub_pos.mpr ht'.2)
    have hδ₁'_le : δ₁' ≤ δ₁ := min_le_left _ _
    have hlt_tau : ∀ t ∈ Ioo t' (t' + δ₁'), t < τ := fun t ht ↦ by
      have : t' + δ₁' ≤ τ := by dsimp [δ₁']; linarith [min_le_right δ₁ (τ - t')]
      linarith [ht.2]
    have hint_R1 : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ L → ∀ i : Fin 2,
        ∫ x in p..q, W_sol x t' i = ∫ x in p..q, W x t' i := fun p q _ _ _ i ↦
      intervalIntegral.integral_congr (fun x _ ↦ congrArg (fun V ↦ V i) (hagree t' ht'.2 x))
    rcases hconn.2.2.2 with hV1_0 | hVac
    · have hres := isSWChain_left_edge_at_zero_of_lim (U_ref := fun _ _ ↦ V₁) hg hδ₁ hδ₁' hδ₁'_le
        hL (Or.inl hV1_0) continuousOn_const rfl (fun t ht x hx ↦ by
          have ht_pos : 0 < t := ht'.1.trans ht.1
          rw [hagree t (hlt_tau t ht) x]
          rcases hW with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            simp only [damWaveProfile_def, damLeftRarefactionProfile_def, ht_pos.not_ge,
              ↓reduceIte, hx.1.not_gt, hV1_0, Matrix.cons_val_zero, Matrix.cons_val_one,
              rarefactionVacuumProfile_zero_state g x t ht_pos hx.1.le])
        hc_R1 rfl hL.le (Eventually.of_forall fun _ ↦ le_rfl) rfl
        (fun p q hp hpq hq i ↦ by
          rw [hint_R1 p q hp hpq (hq.trans (min_le_right _ _)) i]
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le hpq]
          filter_upwards with x hx_mem
          have hx0 : 0 ≤ x := hp.trans hx_mem.1.le
          rcases hW with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            simp only [damWaveProfile_def, damLeftRarefactionProfile_def, ht'.1.not_ge,
              ↓reduceIte, hx0.not_gt, hV1_0, Matrix.cons_val_zero, Matrix.cons_val_one,
              rarefactionVacuumProfile_zero_state g x t' ht'.1 hx0])
      rcases hres with hvac | ⟨hL0, _⟩
      · exact hvac
      · exact absurd hL0 hL.ne'
    · have hV1_or : V₁ = ![0, 0] ∨ IsPosOneRarefactionVacuum g V₁ := Or.inr hVac
      rcases eq_or_lt_of_le hVac.2.2 with hl0 | hl_pos
      · let r₁ := V₁ 1 + 2 * Real.sqrt (g * V₁ 0)
        have hsq : 0 < Real.sqrt (g * V₁ 0) := Real.sqrt_pos.mpr (mul_pos hg hVac.1)
        have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith [hVac.2.1]
        let x₁ := min L (r₁ * t')
        have hx₁_pos : 0 < x₁ := lt_min hL (mul_pos hr₁_pos ht'.1)
        let U_ref : ℝ → ℝ → Fin 2 → ℝ := fun x t ↦ rarefactionOneFan g (V₁ 0) (V₁ 1) (x / t)
        have hU_cont : ContinuousOn (fun p : ℝ × ℝ ↦ U_ref p.1 p.2)
            (Icc 0 x₁ ×ˢ Ico t' (t' + δ₁')) := by
          have hdiv : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 / p.2)
              (Icc 0 x₁ ×ˢ Ico t' (t' + δ₁')) :=
            continuousOn_fst.div continuousOn_snd (fun p hp ↦ (ht'.1.trans_le hp.2.1).ne')
          refine continuousOn_pi.mpr fun i ↦ ?_
          fin_cases i
          · change ContinuousOn (fun p : ℝ × ℝ ↦ rarefactionOneFan g (V₁ 0) (V₁ 1) (p.1 / p.2) 0)
              (Icc 0 x₁ ×ˢ Ico t' (t' + δ₁'))
            simp only [rarefactionOneFan_zero]
            exact ((continuousOn_const.sub hdiv).pow 2).div_const _
          · change ContinuousOn (fun p : ℝ × ℝ ↦ rarefactionOneFan g (V₁ 0) (V₁ 1) (p.1 / p.2) 1)
              (Icc 0 x₁ ×ˢ Ico t' (t' + δ₁'))
            simp only [rarefactionOneFan_one]
            exact (continuousOn_const.add (hdiv.const_mul 2)).div_const _
        have hlam0 : V₁ 1 - Real.sqrt (g * V₁ 0) = 0 := by
          rw [← PDE.ShallowWater.waveSpeed_def, ← PDE.ShallowWater.swEigenvalues_zero, ← hl0]
        have hU_lim : U_ref 0 t' = V₁ := by
          dsimp [U_ref]; rw [zero_div]
          have heq := rarefactionOneFan_left_eq hg hVac.1.le (u₁ := V₁ 1)
          rw [hlam0] at heq
          have hvec : ![V₁ 0, V₁ 1] = V₁ := by ext i; fin_cases i <;> rfl
          exact heq.trans hvec
        have hW_eq_fan : ∀ t ∈ Ico t' (t' + δ₁'), ∀ x ∈ Ioo 0 x₁, W x t = U_ref x t := by
          intro t ht x hx
          have ht_pos : 0 < t := ht'.1.trans_le ht.1
          have hx_r : x < r₁ * t := by
            have h1 : x < r₁ * t' := hx.2.trans_le (min_le_right _ _)
            nlinarith [ht.1]
          have hx_nl : ¬ x < (V₁ 1 - Real.sqrt (g * V₁ 0)) * t := by
            rw [hlam0, zero_mul]; exact hx.1.not_gt
          have hWR : W x t = rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x t := by
            rcases hW with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
              simp [damWaveProfile_def, damLeftRarefactionProfile_def, ht_pos.not_ge, hx.1.not_gt]
          rw [hWR, rarefactionVacuumProfile_def]
          simp [ht_pos.not_ge, hx_r, hx_nl, U_ref, r₁]
        have hres := isSWChain_left_edge_at_zero_of_lim hg hδ₁ hδ₁' hδ₁'_le hx₁_pos hV1_or
          hU_cont hU_lim (fun t ht x hx ↦ by
            rw [hagree t (hlt_tau t ht) x]
            exact hW_eq_fan t ⟨ht.1.le, ht.2⟩ x hx)
          hc_R1 rfl hL.le (Eventually.of_forall fun _ ↦ le_rfl) rfl
          (fun p q hp hpq hq i ↦ by
            rw [hint_R1 p q hp hpq (hq.trans ((min_le_right _ _).trans (min_le_left _ _))) i]
            refine intervalIntegral.integral_congr_ae ?_
            rw [uIoc_of_le hpq]
            filter_upwards [ae_ne_real_rates 0, ae_ne_real_rates x₁] with x hx0 hxx1 hx_mem
            have hx_oo : x ∈ Ioo 0 x₁ := ⟨lt_of_le_of_ne (hp.trans hx_mem.1.le) hx0.symm,
              lt_of_le_of_ne (hx_mem.2.trans (hq.trans (min_le_right _ _))) hxx1⟩
            exact congrArg (fun V ↦ V i)
              (hW_eq_fan t' ⟨le_rfl, lt_add_of_pos_right t' hδ₁'⟩ x hx_oo))
        rcases hres with hvac | ⟨hL0, _⟩
        · exact hvac
        · exact absurd hL0 hL.ne'
      · let l₁ := V₁ 1 - Real.sqrt (g * V₁ 0)
        have hl₁_pos : 0 < l₁ := by
          dsimp [l₁]; rwa [← PDE.ShallowWater.waveSpeed_def, ← PDE.ShallowWater.swEigenvalues_zero]
        let x₁ := min L (l₁ * t')
        have hx₁_pos : 0 < x₁ := lt_min hL (mul_pos hl₁_pos ht'.1)
        have hW_eq_V1 : ∀ t ∈ Ico t' (t' + δ₁'), ∀ x ∈ Ioo 0 x₁, W x t = V₁ := by
          intro t ht x hx
          have ht_pos : 0 < t := ht'.1.trans_le ht.1
          have hx_l : x < l₁ * t := by
            have h1 : x < l₁ * t' := hx.2.trans_le (min_le_right _ _)
            nlinarith [ht.1]
          have hWR : W x t = rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x t := by
            rcases hW with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
              simp [damWaveProfile_def, damLeftRarefactionProfile_def, ht_pos.not_ge, hx.1.not_gt]
          rw [hWR, rarefactionVacuumProfile_def]
          have hvec : ![V₁ 0, V₁ 1] = V₁ := by ext i; fin_cases i <;> rfl
          simp [ht_pos.not_ge, show x < (V₁ 1 - Real.sqrt (g * V₁ 0)) * t from hx_l, hvec]
        have hres := isSWChain_left_edge_at_zero_of_lim (U_ref := fun _ _ ↦ V₁) hg hδ₁ hδ₁'
          hδ₁'_le hx₁_pos hV1_or continuousOn_const rfl (fun t ht x hx ↦ by
            rw [hagree t (hlt_tau t ht) x]
            exact hW_eq_V1 t ⟨ht.1.le, ht.2⟩ x hx)
          hc_R1 rfl hL.le (Eventually.of_forall fun _ ↦ le_rfl) rfl
          (fun p q hp hpq hq i ↦ by
            rw [hint_R1 p q hp hpq (hq.trans ((min_le_right _ _).trans (min_le_left _ _))) i]
            refine intervalIntegral.integral_congr_ae ?_
            rw [uIoc_of_le hpq]
            filter_upwards [ae_ne_real_rates 0, ae_ne_real_rates x₁] with x hx0 hxx1 hx_mem
            have hx_oo : x ∈ Ioo 0 x₁ := ⟨lt_of_le_of_ne (hp.trans hx_mem.1.le) hx0.symm,
              lt_of_le_of_ne (hx_mem.2.trans (hq.trans (min_le_right _ _))) hxx1⟩
            exact congrArg (fun V ↦ V i)
              (hW_eq_V1 t' ⟨le_rfl, lt_add_of_pos_right t' hδ₁'⟩ x hx_oo))
        rcases hres with hvac | ⟨hL0, _⟩
        · exact hvac
        · exact absurd hL0 hL.ne'
  have hV1_tau : VacEq (V₁_bar τ) V₁ := by
    rcases hconn.2.2.2 with hV1_0 | hVac
    · have h0_on : EqOn (fun t ↦ V₁_bar t 0) (fun _ ↦ 0) (Ioo 0 τ) := fun t ht ↦ by
        rcases hV1_Ioo t ht with heq | ⟨h0, _⟩
        · dsimp only; rw [heq, hV1_0]; rfl
        · exact h0
      have h0_τ : V₁_bar τ 0 = 0 :=
        continuousOn_eqOn_closure ((continuous_apply 0).comp_continuousOn hcV₁) continuousOn_const
          h0_on (Ioo_subset_Ioo_right hτ.2.le)
          ⟨by rw [closure_Ioo hτ.1.ne]; exact right_mem_Icc.mpr hτ.1.le, hτ⟩
      exact Or.inr ⟨h0_τ, by rw [hV1_0]; rfl⟩
    · have heq_on : EqOn V₁_bar (fun _ ↦ V₁) (Ioo 0 τ) := fun t ht ↦
        vacEq_eq_of_pos_right (hV1_Ioo t ht) hVac.1
      have h_τ : V₁_bar τ = V₁ :=
        continuousOn_eqOn_closure hcV₁ continuousOn_const heq_on (Ioo_subset_Ioo_right hτ.2.le)
          ⟨by rw [closure_Ioo hτ.1.ne]; exact right_mem_Icc.mpr hτ.1.le, hτ⟩
      exact Or.inl h_τ
  let U₀_L : Fin 2 → ℝ :=
    if V₀ = Vₗ ∨ (IsOneShock g Vₗ V₀ ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) = 0) then Vₗ else V₀
  have hU₀_pos : 0 < U₀_L 0 := by dsimp [U₀_L]; split_ifs <;> assumption
  have hStatL_Ioo : ∀ t' ∈ Ioo 0 τ, StatL g U₀_L (V₀_bar t') := by
    intro t' ht'
    obtain ⟨r, hr, hbox_tau⟩ := hbox
    have hbox' : ∃ r > 0, ∀ t ∈ Ico 0 t',
        (∀ x ∈ Ioo (-L - r) (-L + r), W_sol x t = Vₗ) ∧
        (∀ x ∈ Ioo (L - r) (L + r), W_sol x t = ![0, 0]) :=
      ⟨r, hr, fun t ht ↦ hbox_tau t ⟨ht.1, ht.2.trans ht'.2⟩⟩
    obtain ⟨δ₁, hδ₁, _, segs_L1, _, hc_L1, _⟩ :=
      hgt_chain t' ⟨ht'.1, ht'.2.trans hτ.2⟩ L hL hbox'
    let δ₁' := min δ₁ (τ - t')
    have hδ₁' : 0 < δ₁' := lt_min hδ₁ (sub_pos.mpr ht'.2)
    have hδ₁'_le : δ₁' ≤ δ₁ := min_le_left _ _
    have hlt_tau : ∀ t ∈ Ioo t' (t' + δ₁'), t < τ := fun t ht ↦ by
      have : t' + δ₁' ≤ τ := by dsimp [δ₁']; linarith [min_le_right δ₁ (τ - t')]
      linarith [ht.2]
    have hbt_t' := hbt_oo t' ⟨ht'.1, ht'.2.trans hτ.2⟩
    have hV0_t'_pos : 0 < V₀_bar t' 0 := hbt_t'.1
    have hV0_t'_nn : 0 ≤ V₀_bar t' 1 := by
      by_contra hneg
      have hlt0 : V₀_bar t' 1 < 0 := lt_of_not_ge hneg
      obtain ⟨_, _, hmass, _⟩ := hbt_t'.2.2.1
      have hprod_neg : V₁_bar t' 0 * V₁_bar t' 1 < 0 := by
        rw [hmass]; exact mul_neg_of_pos_of_neg hV0_t'_pos hlt0
      rcases hconn.2.2.2 with hV1_0 | hVac
      · have h0 : V₁_bar t' 0 = 0 := by
          rcases hV1_Ioo t' ht' with heq | ⟨h0, _⟩
          · rw [heq, hV1_0]; rfl
          · exact h0
        simp [h0] at hprod_neg
      · have heq := vacEq_eq_of_pos_right (hV1_Ioo t' ht') hVac.1
        rw [heq] at hprod_neg
        linarith [mul_pos hVac.1 hVac.2.1]
    have hint_L1 : ∀ p q : ℝ, -L ≤ p → p ≤ q → q ≤ 0 → ∀ i : Fin 2,
        ∫ x in p..q, W_sol x t' i = ∫ x in p..q, W x t' i := fun p q _ _ _ i ↦
      intervalIntegral.integral_congr (fun x _ ↦ congrArg (fun V ↦ V i) (hagree t' ht'.2 x))
    by_cases hcase1 : V₀ = Vₗ ∨ (IsOneShock g Vₗ V₀ ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) = 0)
    · have hU₀_eq : U₀_L = Vₗ := by simp [U₀_L, hcase1]
      rw [hU₀_eq]
      have hW_eq_Vl : ∀ t ∈ Ico t' (t' + δ₁'), ∀ x ∈ Ioo (-L) 0, W x t = Vₗ := by
        intro t ht x hx
        have ht_pos : 0 < t := ht'.1.trans_le ht.1
        rcases hcase1 with rfl | ⟨hS1, hc1⟩
        · rcases hW with ⟨_, rfl⟩ | ⟨hR1, rfl⟩
          · simp only [damWaveProfile_def, ht_pos.not_ge, ↓reduceIte, hx.2, ite_self]
          · exfalso; exact hR1.2.1.ne rfl
        · have hnotR : ¬ IsOneRarefaction g Vₗ V₀ := fun hR1 ↦ by linarith [hS1.2.1, hR1.2.1]
          rcases hW with ⟨_, rfl⟩ | ⟨hR1, _⟩
          · simp only [damWaveProfile_def, ht_pos.not_ge, ↓reduceIte, hx.2, hc1, zero_mul]
          · exact absurd hR1 hnotR
      have hres := isSWChain_right_edge_at_zero_of_lim (U_ref := fun _ _ ↦ Vₗ) hg hδ₁ hδ₁'
        hδ₁'_le (by linarith : -L < 0) continuousOn_const rfl (fun t ht x hx ↦ by
          rw [hagree t (hlt_tau t ht) x]
          exact hW_eq_Vl t ⟨ht.1.le, ht.2⟩ x hx)
        hc_L1 (by linarith) rfl (Eventually.of_forall fun _ ↦ le_rfl) rfl hV0_t'_pos hV0_t'_nn
        (fun p q hp hpq hq i ↦ by
          have hp' : -L ≤ p := (le_max_right (-L) (-L)).trans hp
          rw [hint_L1 p q hp' hpq hq i]
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le hpq]
          filter_upwards [ae_ne_real_rates (-L), ae_ne_real_rates 0] with x hxL hx0 hx_mem
          have hx_oo : x ∈ Ioo (-L) 0 := ⟨lt_of_le_of_ne (hp'.trans hx_mem.1.le) hxL.symm,
            lt_of_le_of_ne (hx_mem.2.trans hq) hx0⟩
          exact congrArg (fun V ↦ V i) (hW_eq_Vl t' ⟨le_rfl, lt_add_of_pos_right t' hδ₁'⟩ x hx_oo))
      rcases hres with hstat | ⟨hL0, _⟩
      · exact hstat
      · exact absurd hL0 (by linarith)
    · have hU₀_eq : U₀_L = V₀ := by simp [U₀_L, hcase1]
      rw [hU₀_eq]
      rcases hW with ⟨hleft, rfl⟩ | ⟨hR1, rfl⟩
      · have hS1 : IsOneShock g Vₗ V₀ ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) < 0 := by
          rcases hleft with rfl | hS1
          · exact absurd (Or.inl rfl) hcase1
          · have hle0 : oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) ≤ 0 := by
              rcases hconn.1 with rfl | ⟨_, hc1⟩ | ⟨hS2, _⟩ | ⟨hR1, _⟩ | ⟨hR2, _⟩ |
                  ⟨Vm, hS1m, _, hR2m, _⟩ | ⟨Vm, hR1m, _, hR2m, _⟩ | hSS | hRS
              · linarith [hS1.2.1]
              · exact hc1
              · linarith [hS1.2.1, hS2.2.1]
              · linarith [hS1.2.1, hR1.2.1]
              · exfalso
                have heq_vel : twoRarefactionVelocity g (Vₗ 0) (Vₗ 1) (V₀ 0) =
                    oneShockVelocity g (Vₗ 0) (Vₗ 1) (V₀ 0) :=
                  hR2.2.2.symm.trans hS1.2.2
                rw [twoRarefactionVelocity_def, oneShockVelocity_def] at heq_vel
                have hlt1 : Real.sqrt (g * Vₗ 0) < Real.sqrt (g * V₀ 0) :=
                  Real.sqrt_lt_sqrt (mul_pos hg hhₗ).le (mul_lt_mul_of_pos_left hS1.2.1 hg)
                have hmul : 0 ≤ Real.sqrt (g / 2 * (1 / V₀ 0 + 1 / Vₗ 0)) * (V₀ 0 - Vₗ 0) :=
                  mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hS1.2.1.le)
                linarith
              · exfalso; exact (twoWave_impossible_from_oneShock hg hS1m hS1).2 hR2m
              · exfalso; exact twoRaref_impossible_from_oneRaref_to_oneShock hg hR1m hR2m hS1
              · exfalso; exact dam_connection_not_S1S2 hg hSS hconn.2.1 hconn.2.2.2
              · exfalso; exact not_isNonposOneRarefactionTwoShock hg huₗ hRS
            exact ⟨hS1, lt_of_le_of_ne hle0 fun h0 ↦ hcase1 (Or.inr ⟨hS1, h0⟩)⟩
        let c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
        let x₀ := max (-L) (c₁ * t')
        have hx₀_neg : x₀ < 0 := max_lt (by linarith) (mul_neg_of_neg_of_pos hS1.2 ht'.1)
        have hW_eq_V0 : ∀ t ∈ Ico t' (t' + δ₁'), ∀ x ∈ Ioo x₀ 0,
            damWaveProfile g Vₗ V₀ V₁ x t = V₀ := by
          intro t ht x hx
          have ht_pos : 0 < t := ht'.1.trans_le ht.1
          have hxc : ¬ x < oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * t := by
            have h1 : c₁ * t ≤ c₁ * t' := mul_le_mul_of_nonpos_left ht.1 hS1.2.le
            have h2 : c₁ * t' ≤ x₀ := le_max_right _ _
            change ¬ x < c₁ * t
            linarith [hx.1]
          simp only [damWaveProfile_def, ht_pos.not_ge, ↓reduceIte, hx.2, hxc]
        have hres := isSWChain_right_edge_at_zero_of_lim (U_ref := fun _ _ ↦ V₀) hg hδ₁ hδ₁'
          hδ₁'_le hx₀_neg continuousOn_const rfl (fun t ht x hx ↦ by
            rw [hagree t (hlt_tau t ht) x]
            exact hW_eq_V0 t ⟨ht.1.le, ht.2⟩ x hx)
          hc_L1 (by linarith) rfl (Eventually.of_forall fun _ ↦ le_rfl) rfl hV0_t'_pos hV0_t'_nn
          (fun p q hp hpq hq i ↦ by
            have hpL : -L ≤ p := (le_max_left (-L) x₀).trans hp
            rw [hint_L1 p q hpL hpq hq i]
            refine intervalIntegral.integral_congr_ae ?_
            rw [uIoc_of_le hpq]
            filter_upwards [ae_ne_real_rates x₀, ae_ne_real_rates 0] with x hxx0 hx0 hx_mem
            have hx_oo : x ∈ Ioo x₀ 0 :=
              ⟨lt_of_le_of_ne ((le_max_right (-L) x₀).trans hp |>.trans hx_mem.1.le) hxx0.symm,
               lt_of_le_of_ne (hx_mem.2.trans hq) hx0⟩
            exact congrArg (fun V ↦ V i)
              (hW_eq_V0 t' ⟨le_rfl, lt_add_of_pos_right t' hδ₁'⟩ x hx_oo))
        rcases hres with hstat | ⟨hL0, _⟩
        · exact hstat
        · exact absurd hL0 (by linarith)
      · have hr1_le0 : PDE.ShallowWater.swEigenvalues g V₀ 0 ≤ 0 := by
          rcases hconn.1 with rfl | ⟨hS1, _⟩ | ⟨hS2, hc2⟩ | ⟨_, hlam⟩ | ⟨_, hlam⟩ |
              ⟨Vm, hS1m, _, hR2m, _⟩ | ⟨Vm, _, _, _, hlam, _⟩ | hSS | hRS
          · exact absurd hR1.2.1 (lt_irrefl _)
          · exfalso; linarith [hS1.2.1, hR1.2.1]
          · rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def,
              hS2.2.2, twoShockVelocity_def]
            rw [twoShockSpeed_def] at hc2
            have hsq1 : 0 ≤ Real.sqrt (g * (V₀ 0 + Vₗ 0) * V₀ 0 / (2 * Vₗ 0)) := Real.sqrt_nonneg _
            have hsq2 : 0 ≤ Real.sqrt (g / 2 * (1 / V₀ 0 + 1 / Vₗ 0)) := Real.sqrt_nonneg _
            have hsq3 : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
            have hsub : 0 ≤ Vₗ 0 - V₀ 0 := sub_nonneg.mpr hR1.2.1.le
            nlinarith [mul_nonneg hsq2 hsub]
          · exact hlam
          · rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def]
            rw [PDE.ShallowWater.swEigenvalues_one, PDE.ShallowWater.waveSpeed_def] at hlam
            have hsq : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
            linarith
          · exfalso; linarith [hS1m.2.1, hR2m.2.1, hR1.2.1]
          · rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def]
            rw [PDE.ShallowWater.swEigenvalues_one, PDE.ShallowWater.waveSpeed_def] at hlam
            have hsq : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
            linarith
          · exfalso; exact dam_connection_not_S1S2 hg hSS hconn.2.1 hconn.2.2.2
          · exfalso; exact not_isNonposOneRarefactionTwoShock hg huₗ hRS
        rcases lt_or_eq_of_le hr1_le0 with hr1_lt | hr1_eq
        · let r₁ := V₀ 1 - Real.sqrt (g * V₀ 0)
          have hr1_neg : r₁ < 0 := by
            dsimp [r₁]
            rwa [← PDE.ShallowWater.waveSpeed_def, ← PDE.ShallowWater.swEigenvalues_zero]
          let x₀ := max (-L) (r₁ * t')
          have hx₀_neg : x₀ < 0 := max_lt (by linarith) (mul_neg_of_neg_of_pos hr1_neg ht'.1)
          have hW_eq_V0 : ∀ t ∈ Ico t' (t' + δ₁'), ∀ x ∈ Ioo x₀ 0,
              damLeftRarefactionProfile g Vₗ V₀ V₁ x t = V₀ := by
            intro t ht x hx
            have ht_pos : 0 < t := ht'.1.trans_le ht.1
            have hxr : ¬ x < r₁ * t := by
              have h1 : r₁ * t ≤ r₁ * t' := mul_le_mul_of_nonpos_left ht.1 hr1_neg.le
              have h2 : r₁ * t' ≤ x₀ := le_max_right _ _
              linarith [hx.1]
            have hl_lt_r : Vₗ 1 - Real.sqrt (g * Vₗ 0) < r₁ := by
              dsimp [r₁]; rw [hR1.2.2, oneRarefactionVelocity_def]
              have hsq : Real.sqrt (g * V₀ 0) < Real.sqrt (g * Vₗ 0) :=
                Real.sqrt_lt_sqrt (mul_pos hg hR1.1).le (mul_lt_mul_of_pos_left hR1.2.1 hg)
              linarith
            have hxl : ¬ x < (Vₗ 1 - Real.sqrt (g * Vₗ 0)) * t :=
              not_lt_of_ge ((mul_le_mul_of_nonneg_right hl_lt_r.le ht_pos.le).trans (not_lt.mp hxr))
            simp only [damLeftRarefactionProfile_def, ht_pos.not_ge, ↓reduceIte, hx.2, hxl,
              show ¬ x < (V₀ 1 - Real.sqrt (g * V₀ 0)) * t from hxr]
          have hres := isSWChain_right_edge_at_zero_of_lim (U_ref := fun _ _ ↦ V₀) hg hδ₁ hδ₁'
            hδ₁'_le hx₀_neg continuousOn_const rfl (fun t ht x hx ↦ by
              rw [hagree t (hlt_tau t ht) x]
              exact hW_eq_V0 t ⟨ht.1.le, ht.2⟩ x hx)
            hc_L1 (by linarith) rfl (Eventually.of_forall fun _ ↦ le_rfl) rfl hV0_t'_pos hV0_t'_nn
            (fun p q hp hpq hq i ↦ by
              have hpL : -L ≤ p := (le_max_left (-L) x₀).trans hp
              rw [hint_L1 p q hpL hpq hq i]
              refine intervalIntegral.integral_congr_ae ?_
              rw [uIoc_of_le hpq]
              filter_upwards [ae_ne_real_rates x₀, ae_ne_real_rates 0] with x hxx0 hx0 hx_mem
              have hx_oo : x ∈ Ioo x₀ 0 :=
                ⟨lt_of_le_of_ne ((le_max_right (-L) x₀).trans hp |>.trans hx_mem.1.le) hxx0.symm,
                 lt_of_le_of_ne (hx_mem.2.trans hq) hx0⟩
              exact congrArg (fun V ↦ V i)
                (hW_eq_V0 t' ⟨le_rfl, lt_add_of_pos_right t' hδ₁'⟩ x hx_oo))
          rcases hres with hstat | ⟨hL0, _⟩
          · exact hstat
          · exact absurd hL0 (by linarith)
        · let l₁ := Vₗ 1 - Real.sqrt (g * Vₗ 0)
          have hl1_neg : l₁ < 0 := oneRarefaction_tail_nonpos_left hg hR1 hr1_eq.le
          let x₀ := max (-L) (l₁ * t')
          have hx₀_neg : x₀ < 0 := max_lt (by linarith) (mul_neg_of_neg_of_pos hl1_neg ht'.1)
          let U_ref : ℝ → ℝ → Fin 2 → ℝ := fun x t ↦ rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / t)
          have hU_cont : ContinuousOn (fun p : ℝ × ℝ ↦ U_ref p.1 p.2)
              (Icc x₀ 0 ×ˢ Ico t' (t' + δ₁')) := by
            have hdiv : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 / p.2)
                (Icc x₀ 0 ×ˢ Ico t' (t' + δ₁')) :=
              continuousOn_fst.div continuousOn_snd (fun p hp ↦ (ht'.1.trans_le hp.2.1).ne')
            refine continuousOn_pi.mpr fun i ↦ ?_
            fin_cases i
            · change ContinuousOn (fun p : ℝ × ℝ ↦ rarefactionOneFan g (Vₗ 0) (Vₗ 1) (p.1 / p.2) 0)
                (Icc x₀ 0 ×ˢ Ico t' (t' + δ₁'))
              simp only [rarefactionOneFan_zero]
              exact ((continuousOn_const.sub hdiv).pow 2).div_const _
            · change ContinuousOn (fun p : ℝ × ℝ ↦ rarefactionOneFan g (Vₗ 0) (Vₗ 1) (p.1 / p.2) 1)
                (Icc x₀ 0 ×ˢ Ico t' (t' + δ₁'))
              simp only [rarefactionOneFan_one]
              exact (continuousOn_const.add (hdiv.const_mul 2)).div_const _
          have hr1_0 : V₀ 1 - Real.sqrt (g * V₀ 0) = 0 := by
            rwa [← PDE.ShallowWater.waveSpeed_def, ← PDE.ShallowWater.swEigenvalues_zero]
          have hU_lim : U_ref 0 t' = V₀ := by
            dsimp [U_ref]; rw [zero_div, ← hr1_0]
            have hinv : Vₗ 1 + 2 * Real.sqrt (g * Vₗ 0) = V₀ 1 + 2 * Real.sqrt (g * V₀ 0) := by
              rw [hR1.2.2, oneRarefactionVelocity_def]; ring
            ext i; fin_cases i
            · change rarefactionOneFan g (Vₗ 0) (Vₗ 1) (V₀ 1 - Real.sqrt (g * V₀ 0)) 0 = V₀ 0
              rw [rarefactionOneFan_zero, hinv]
              have hsub : V₀ 1 + 2 * Real.sqrt (g * V₀ 0) - (V₀ 1 - Real.sqrt (g * V₀ 0)) =
                  3 * Real.sqrt (g * V₀ 0) := by ring
              rw [hsub, mul_pow, Real.sq_sqrt (mul_pos hg hR1.1).le]
              field_simp [hg.ne']; ring
            · change rarefactionOneFan g (Vₗ 0) (Vₗ 1) (V₀ 1 - Real.sqrt (g * V₀ 0)) 1 = V₀ 1
              rw [rarefactionOneFan_one, hinv]; ring
          have hW_eq_fan : ∀ t ∈ Ico t' (t' + δ₁'), ∀ x ∈ Ioo x₀ 0,
              damLeftRarefactionProfile g Vₗ V₀ V₁ x t = U_ref x t := by
            intro t ht x hx
            have ht_pos : 0 < t := ht'.1.trans_le ht.1
            have hxl : ¬ x < l₁ * t := by
              have h1 : l₁ * t ≤ l₁ * t' := mul_le_mul_of_nonpos_left ht.1 hl1_neg.le
              have h2 : l₁ * t' ≤ x₀ := le_max_right _ _
              linarith [hx.1]
            have hxr : x < (V₀ 1 - Real.sqrt (g * V₀ 0)) * t := by
              rw [hr1_0, zero_mul]; exact hx.2
            simp only [damLeftRarefactionProfile_def, ht_pos.not_ge, ↓reduceIte, hx.2, hxl, hxr,
              U_ref, l₁]
          have hres := isSWChain_right_edge_at_zero_of_lim hg hδ₁ hδ₁' hδ₁'_le hx₀_neg
            hU_cont hU_lim (fun t ht x hx ↦ by
              rw [hagree t (hlt_tau t ht) x]
              exact hW_eq_fan t ⟨ht.1.le, ht.2⟩ x hx)
            hc_L1 (by linarith) rfl (Eventually.of_forall fun _ ↦ le_rfl) rfl hV0_t'_pos hV0_t'_nn
            (fun p q hp hpq hq i ↦ by
              have hpL : -L ≤ p := (le_max_left (-L) x₀).trans hp
              rw [hint_L1 p q hpL hpq hq i]
              refine intervalIntegral.integral_congr_ae ?_
              rw [uIoc_of_le hpq]
              filter_upwards [ae_ne_real_rates x₀, ae_ne_real_rates 0] with x hxx0 hx0 hx_mem
              have hx_oo : x ∈ Ioo x₀ 0 :=
                ⟨lt_of_le_of_ne ((le_max_right (-L) x₀).trans hp |>.trans hx_mem.1.le) hxx0.symm,
                 lt_of_le_of_ne (hx_mem.2.trans hq) hx0⟩
              exact congrArg (fun V ↦ V i)
                (hW_eq_fan t' ⟨le_rfl, lt_add_of_pos_right t' hδ₁'⟩ x hx_oo))
          rcases hres with hstat | ⟨hL0, _⟩
          · exact hstat
          · exact absurd hL0 (by linarith)
  have hStatL_tau : StatL g U₀_L (V₀_bar τ) := by
    have hcl := statL_isClosed hg hU₀_pos
    have htend : Tendsto V₀_bar (𝓝[Ioo 0 τ] τ) (𝓝 (V₀_bar τ)) :=
      (hcV₀ τ hτ).tendsto.mono_left (nhdsWithin_mono τ (Ioo_subset_Ioo_right hτ.2.le))
    have hne : (𝓝[Ioo 0 τ] τ).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hτ.1.ne]; exact right_mem_Icc.mpr hτ.1.le)
    exact hcl.mem_of_tendsto htend (eventually_nhdsWithin_of_forall hStatL_Ioo)
  have hbt_tau := hbt_oo τ hτ
  have hR_collapse : swLitEnergyFlux g b_hi (V₁_bar τ) + (segs_R.map (segEnergyProd g b₁)).sum =
      swLitEnergyFlux g b_hi V₁ := by
    have hflux_eq : swLitEnergyFlux g b_hi (V₁_bar τ) = swLitEnergyFlux g b_hi V₁ :=
      swLitEnergyFlux_eq_of_vacEq g b_hi hV1_tau
    have hsumR_0 : (segs_R.map (segEnergyProd g b₁)).sum = 0 := by
      rcases hconn.2.2.2 with hV1_0 | hVac
      · have hint_R : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ L → ∀ i : Fin 2,
            ∫ x in p..q, W_sol x τ i = ∫ _ in p..q, (![0, 0] : Fin 2 → ℝ) i := by
          intro p q hp hpq _ i
          rw [hint_tau_W p q i]
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le hpq]
          filter_upwards with x hx_mem
          have hx0 : 0 ≤ x := hp.trans hx_mem.1.le
          rcases hW with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            simp only [damWaveProfile_def, damLeftRarefactionProfile_def, hτ.1.not_ge, ↓reduceIte,
              hx0.not_gt, hV1_0, Matrix.cons_val_zero, Matrix.cons_val_one,
              rarefactionVacuumProfile_zero_state g x τ hτ.1 hx0]
        obtain ⟨sRL, sRR, _, _, hcRL, hcRR, hsumR⟩ :=
          (isSWChain_const_collapse hg hδ hc_R hint_R).2 hL
        have hV1_bar_0 : V₁_bar τ 0 = 0 := by
          rcases hV1_tau with heq | ⟨h0, _⟩
          · rw [heq, hV1_0]; rfl
          · exact h0
        have hsumRL_0 := (vacChainValid_zero_depth (b := b₁) hcRL hV1_bar_0).2
        have hsumRR_0 := vacChainValid_collapse_same (b := b₁) hg hcRR (vacEq_refl ![0, 0])
        linarith
      · have hV1_bar_eq : V₁_bar τ = V₁ := vacEq_eq_of_pos_right hV1_tau hVac.1
        have hint_R : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ L → ∀ i : Fin 2,
            ∫ x in p..q, W_sol x τ i =
              ∫ x in p..q, rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x τ i := by
          intro p q hp hpq _ i
          rw [hint_tau_W p q i]
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le hpq]
          filter_upwards with x hx_mem
          have hx0 : ¬ x < 0 := not_lt_of_gt (hp.trans_lt hx_mem.1)
          rcases hW with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            simp only [damWaveProfile_def, damLeftRarefactionProfile_def, hτ.1.not_ge, ↓reduceIte,
              hx0]
        have hl1_nn : 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0) := by
          have := hVac.2.2
          rwa [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def] at this
        obtain ⟨sRL, sRR, _, _, hcRL, hcRR, hsumR⟩ :=
          (isSWChain_rightVac_collapse hg hδ hτ.1 hVac.1 hl1_nn hc_R le_rfl hint_R).2 hL
        have hr_ltL : (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * τ < L := by
          rcases hfrontR with h0 | hlt
          · exfalso; have := hVac.1; simp [h0] at this
          · exact hlt
        have h0_lt_r : 0 < (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * τ := by
          have hsq : 0 < Real.sqrt (g * V₁ 0) := Real.sqrt_pos.mpr (mul_pos hg hVac.1)
          exact mul_pos (by linarith [hVac.2.1]) hτ.1
        obtain ⟨_, h0_fan, _⟩ := continuousOn_rightFanCont hg hVac.1 hτ.1 hl1_nn
        have hsumRL_0 := vacChainValid_collapse_same (b := b₁) hg hcRL (Or.inl (by
          rw [hV1_bar_eq]; simp [h0_lt_r, h0_fan]))
        have hsumRR_0 := vacChainValid_collapse_same (b := b₁) hg hcRR (Or.inl (by
          simp [hr_ltL.not_ge]))
        linarith
    rw [hflux_eq, hsumR_0, add_zero]
  let rateL : ℝ :=
    if V₀ = Vₗ then 0
    else if IsOneShock g Vₗ V₀ then leftShockEnergyProd g b_lo (Vₗ 0) (Vₗ 1) (V₀ 0)
    else swLitEnergyFlux g b_lo Vₗ - swLitEnergyFlux g b_lo V₀
  have hL_collapse :
      swLitEnergyFlux g b_lo Vₗ - swLitEnergyFlux g b_lo (V₀_bar τ) +
        (segs_L.map (segEnergyProd g b₀)).sum = rateL := by
    by_cases hcase1 : V₀ = Vₗ ∨ (IsOneShock g Vₗ V₀ ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) = 0)
    · have hU₀_eq : U₀_L = Vₗ := by simp [U₀_L, hcase1]
      rw [hU₀_eq] at hStatL_tau
      have hint_L : ∀ p q : ℝ, -L ≤ p → p ≤ q → q ≤ 0 → ∀ i : Fin 2,
          ∫ x in p..q, W_sol x τ i = ∫ _ in p..q, Vₗ i := by
        intro p q _ hpq hq0 i
        rw [hint_tau_W p q i]
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hpq]
        filter_upwards [ae_ne_real_rates 0] with x hx0 hx_mem
        have hx_lt : x < 0 := lt_of_le_of_ne (hx_mem.2.trans hq0) hx0
        rcases hcase1 with rfl | ⟨hS1, hc1⟩
        · rcases hW with ⟨_, rfl⟩ | ⟨hR1, rfl⟩
          · simp only [damWaveProfile_def, hτ.1.not_ge, ↓reduceIte, hx_lt, ite_self]
          · exfalso; exact hR1.2.1.ne rfl
        · rcases hW with ⟨_, rfl⟩ | ⟨hR1, _⟩
          · simp only [damWaveProfile_def, hτ.1.not_ge, ↓reduceIte, hx_lt, hc1, zero_mul]
          · exfalso; linarith [hS1.2.1, hR1.2.1]
      obtain ⟨sLL, sLR, _, _, hcLL, hcLR, hsumL⟩ :=
        (isSWChain_const_collapse hg hδ hc_L hint_L).2 (by linarith)
      have hsumLL_0 := vacChainValid_collapse_same (b := b₀) hg hcLL (vacEq_refl Vₗ)
      obtain ⟨cL, hcL_chain, hsum_cL⟩ :=
        vacChainValid_to_chainValid (b := b₀) hg hcLR hhₗ (Or.inl hbt_tau.1)
      have hLHS_0 : swLitEnergyFlux g b_lo Vₗ - swLitEnergyFlux g b_lo (V₀_bar τ) +
          (segs_L.map (segEnergyProd g b₀)).sum = 0 := by
        rcases hStatL_tau with heq | ⟨hS1_bar, hc1_bar⟩
        · have hsum_cL0 := chainValid_collapse_same (b := b₀) hg (heq ▸ hcL_chain)
          rw [heq]; linarith
        · have hsum_cL1 := chainValid_collapse_oneShock (b := b₀) hg hS1_bar hcL_chain
          have hsp := shockProd_any_bed (b_bed := b₀) (b_lo := b_lo) hg hS1_bar
          rw [hc1_bar, neg_zero, zero_mul, zero_add] at hsum_cL1 hsp
          linarith
      have hRHS_0 : rateL = 0 := by
        rcases hcase1 with rfl | ⟨hS1, hc1⟩
        · simp [rateL]
        · have hne : V₀ ≠ Vₗ := fun heq ↦ by linarith [heq ▸ hS1.2.1]
          simp [rateL, hne, hS1, leftShockEnergyProd_def, hc1]
      exact hLHS_0.trans hRHS_0.symm
    · have hU₀_eq : U₀_L = V₀ := by simp [U₀_L, hcase1]
      rw [hU₀_eq] at hStatL_tau
      rcases hW with ⟨hleft, rfl⟩ | ⟨hR1, rfl⟩
      · have hS1 : IsOneShock g Vₗ V₀ ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) < 0 := by
          rcases hleft with rfl | hS1
          · exact absurd (Or.inl rfl) hcase1
          · have hle0 : oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) ≤ 0 := by
              rcases hconn.1 with rfl | ⟨_, hc1⟩ | ⟨hS2, _⟩ | ⟨hR1, _⟩ | ⟨hR2, _⟩ |
                  ⟨Vm, hS1m, _, hR2m, _⟩ | ⟨Vm, hR1m, _, hR2m, _⟩ | hSS | hRS
              · linarith [hS1.2.1]
              · exact hc1
              · linarith [hS1.2.1, hS2.2.1]
              · linarith [hS1.2.1, hR1.2.1]
              · exfalso
                have heq_vel : twoRarefactionVelocity g (Vₗ 0) (Vₗ 1) (V₀ 0) =
                    oneShockVelocity g (Vₗ 0) (Vₗ 1) (V₀ 0) :=
                  hR2.2.2.symm.trans hS1.2.2
                rw [twoRarefactionVelocity_def, oneShockVelocity_def] at heq_vel
                have hlt1 : Real.sqrt (g * Vₗ 0) < Real.sqrt (g * V₀ 0) :=
                  Real.sqrt_lt_sqrt (mul_pos hg hhₗ).le (mul_lt_mul_of_pos_left hS1.2.1 hg)
                have hmul : 0 ≤ Real.sqrt (g / 2 * (1 / V₀ 0 + 1 / Vₗ 0)) * (V₀ 0 - Vₗ 0) :=
                  mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hS1.2.1.le)
                linarith
              · exfalso; exact (twoWave_impossible_from_oneShock hg hS1m hS1).2 hR2m
              · exfalso; exact twoRaref_impossible_from_oneRaref_to_oneShock hg hR1m hR2m hS1
              · exfalso; exact dam_connection_not_S1S2 hg hSS hconn.2.1 hconn.2.2.2
              · exfalso; exact not_isNonposOneRarefactionTwoShock hg huₗ hRS
            exact ⟨hS1, lt_of_le_of_ne hle0 fun h0 ↦ hcase1 (Or.inr ⟨hS1, h0⟩)⟩
        have hV0_lam_neg : PDE.ShallowWater.swEigenvalues g V₀ 0 < 0 := by
          have hL := (isOneShock_isLaxShock hg hS1.1).2.2.2
          rcases hL with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact h1.trans hS1.2
          · have hsq : 0 < Real.sqrt (g * V₀ 0) := Real.sqrt_pos.mpr (mul_pos hg hV0_pos)
            rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def]
            rw [PDE.ShallowWater.swEigenvalues_one, PDE.ShallowWater.waveSpeed_def] at h2
            linarith [hS1.2]
        have hV0_tau_eq : V₀_bar τ = V₀ := by
          rcases hStatL_tau with heq | ⟨hS1_b, hc1_b⟩
          · exact heq
          · exfalso
            have hc_lt : oneShockSpeed g (V₀ 0) (V₀ 1) (V₀_bar τ 0) <
                PDE.ShallowWater.swEigenvalues g V₀ 0 := by
              have hL := (isOneShock_isLaxShock hg hS1_b).2.2.2
              rcases hL with ⟨_, h1⟩ | ⟨_, h2⟩
              · exact h1
              · have hsq : 0 < Real.sqrt (g * V₀ 0) := Real.sqrt_pos.mpr (mul_pos hg hV0_pos)
                rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def]
                rw [PDE.ShallowWater.swEigenvalues_one, PDE.ShallowWater.waveSpeed_def] at h2
                rw [oneShockSpeed_def] at h2 ⊢
                have hmul : g * V₀ 0 < g * (V₀_bar τ 0 + V₀ 0) * V₀_bar τ 0 / (2 * V₀ 0) := by
                  have hsub : g * (V₀_bar τ 0 + V₀ 0) * V₀_bar τ 0 / (2 * V₀ 0) - g * V₀ 0 =
                      g * ((V₀_bar τ 0 - V₀ 0) * (V₀_bar τ 0 + 2 * V₀ 0)) / (2 * V₀ 0) := by
                    field_simp [hV0_pos.ne']; ring
                  have hpos : 0 < g * ((V₀_bar τ 0 - V₀ 0) * (V₀_bar τ 0 + 2 * V₀ 0)) /
                      (2 * V₀ 0) :=
                    div_pos (mul_pos hg (mul_pos (sub_pos.mpr hS1_b.2.1)
                      (by linarith [hS1_b.2.1]))) (by linarith)
                  linarith
                linarith [Real.sqrt_lt_sqrt (mul_pos hg hV0_pos).le hmul]
            linarith
        let c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
        have hne : V₀ ≠ Vₗ := fun heq ↦ by linarith [heq ▸ hS1.1.2.1]
        have hfr_eq : frontL = c₁ := hfrontLS hS1.1
        have hL_lt_c : -L < c₁ * τ := by rwa [← hfr_eq]
        have hc_lt_0 : c₁ * τ < 0 := mul_neg_of_neg_of_pos hS1.2 hτ.1
        have hintL : ∀ p q : ℝ, -L ≤ p → p ≤ q → q ≤ min 0 (c₁ * τ) → ∀ i : Fin 2,
            ∫ x in p..q, W_sol x τ i = ∫ _ in p..q, Vₗ i := by
          intro p q _ hpq hqm i
          rw [hint_tau_W p q i]
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le hpq]
          filter_upwards [ae_ne_real_rates (c₁ * τ)] with x hxc hx_mem
          have hx_c : x < c₁ * τ :=
            lt_of_le_of_ne (hx_mem.2.trans (hqm.trans (min_le_right _ _))) hxc
          have hx_0 : x < 0 := hx_c.trans hc_lt_0
          simp only [damWaveProfile_def, hτ.1.not_ge, ↓reduceIte, hx_0,
            show x < oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * τ from hx_c]
        have hintR : ∀ p q : ℝ, max (-L) (c₁ * τ) ≤ p → p ≤ q → q ≤ 0 → ∀ i : Fin 2,
            ∫ x in p..q, W_sol x τ i = ∫ _ in p..q, V₀ i := by
          intro p q hp hpq hq0 i
          rw [hint_tau_W p q i]
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le hpq]
          filter_upwards [ae_ne_real_rates 0] with x hx0 hx_mem
          have hx_c : ¬ x < c₁ * τ := by
            have := (le_max_right (-L) (c₁ * τ)).trans hp |>.trans hx_mem.1.le
            linarith
          have hx_lt : x < 0 := lt_of_le_of_ne (hx_mem.2.trans hq0) hx0
          simp only [damWaveProfile_def, hτ.1.not_ge, ↓reduceIte, hx_lt,
            show ¬ x < oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * τ from hx_c]
        obtain ⟨sLL, sLR, _, _, hcLL, hcLR, hsumL⟩ :=
          (isSWChain_step_collapse hg hδ hc_L hS1.1 hintL hintR).2.2.2 hL_lt_c hc_lt_0
        have hsumLL_0 := vacChainValid_collapse_same (b := b₀) hg hcLL (vacEq_refl Vₗ)
        have hsumLR_0 := vacChainValid_collapse_same (b := b₀) hg hcLR
          (Or.inl hV0_tau_eq.symm)
        rw [hsumLL_0, hsumLR_0, zero_add, zero_add, shockProd_any_bed hg (b_lo := b_lo) hS1.1]
          at hsumL
        rw [hV0_tau_eq, hsumL]
        have hrate_eq : swLitEnergyFlux g b_lo Vₗ - swLitEnergyFlux g b_lo V₀ +
            (-oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) *
              (swEnergy g b_lo V₀ - swEnergy g b_lo Vₗ) +
              (swLitEnergyFlux g b_lo V₀ - swLitEnergyFlux g b_lo Vₗ)) =
            leftShockEnergyProd g b_lo (Vₗ 0) (Vₗ 1) (V₀ 0) := by
          rw [leftShockEnergyProd_def, ← hS1.1.2.2]
          have hvec : ![Vₗ 0, Vₗ 1] = Vₗ := by ext i; fin_cases i <;> rfl
          have hvec0 : ![V₀ 0, V₀ 1] = V₀ := by ext i; fin_cases i <;> rfl
          rw [hvec, hvec0]; ring
        rw [hrate_eq]
        simp [rateL, hne, hS1.1]
      · have hr1_le0 : PDE.ShallowWater.swEigenvalues g V₀ 0 ≤ 0 := by
          rcases hconn.1 with rfl | ⟨hS1, _⟩ | ⟨hS2, hc2⟩ | ⟨_, hlam⟩ | ⟨_, hlam⟩ |
              ⟨Vm, hS1m, _, hR2m, _⟩ | ⟨Vm, _, _, _, hlam, _⟩ | hSS | hRS
          · exact absurd hR1.2.1 (lt_irrefl _)
          · exfalso; linarith [hS1.2.1, hR1.2.1]
          · rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def,
              hS2.2.2, twoShockVelocity_def]
            rw [twoShockSpeed_def] at hc2
            have hsq1 : 0 ≤ Real.sqrt (g * (V₀ 0 + Vₗ 0) * V₀ 0 / (2 * Vₗ 0)) := Real.sqrt_nonneg _
            have hsq2 : 0 ≤ Real.sqrt (g / 2 * (1 / V₀ 0 + 1 / Vₗ 0)) := Real.sqrt_nonneg _
            have hsq3 : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
            have hsub : 0 ≤ Vₗ 0 - V₀ 0 := sub_nonneg.mpr hR1.2.1.le
            nlinarith [mul_nonneg hsq2 hsub]
          · exact hlam
          · rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def]
            rw [PDE.ShallowWater.swEigenvalues_one, PDE.ShallowWater.waveSpeed_def] at hlam
            have hsq : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
            linarith
          · exfalso; linarith [hS1m.2.1, hR2m.2.1, hR1.2.1]
          · rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def]
            rw [PDE.ShallowWater.swEigenvalues_one, PDE.ShallowWater.waveSpeed_def] at hlam
            have hsq : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
            linarith
          · exfalso; exact dam_connection_not_S1S2 hg hSS hconn.2.1 hconn.2.2.2
          · exfalso; exact not_isNonposOneRarefactionTwoShock hg huₗ hRS
        have hV0_tau_eq : V₀_bar τ = V₀ := by
          rcases hStatL_tau with heq | ⟨hS1_b, hc1_b⟩
          · exact heq
          · exfalso
            have hc_lt : oneShockSpeed g (V₀ 0) (V₀ 1) (V₀_bar τ 0) <
                PDE.ShallowWater.swEigenvalues g V₀ 0 := by
              have hL := (isOneShock_isLaxShock hg hS1_b).2.2.2
              rcases hL with ⟨_, h1⟩ | ⟨_, h2⟩
              · exact h1
              · have hsq : 0 < Real.sqrt (g * V₀ 0) := Real.sqrt_pos.mpr (mul_pos hg hV0_pos)
                rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def]
                rw [PDE.ShallowWater.swEigenvalues_one, PDE.ShallowWater.waveSpeed_def] at h2
                rw [oneShockSpeed_def] at h2 ⊢
                have hmul : g * V₀ 0 < g * (V₀_bar τ 0 + V₀ 0) * V₀_bar τ 0 / (2 * V₀ 0) := by
                  have hsub : g * (V₀_bar τ 0 + V₀ 0) * V₀_bar τ 0 / (2 * V₀ 0) - g * V₀ 0 =
                      g * ((V₀_bar τ 0 - V₀ 0) * (V₀_bar τ 0 + 2 * V₀ 0)) / (2 * V₀ 0) := by
                    field_simp [hV0_pos.ne']; ring
                  have hpos : 0 < g * ((V₀_bar τ 0 - V₀ 0) * (V₀_bar τ 0 + 2 * V₀ 0)) /
                      (2 * V₀ 0) :=
                    div_pos (mul_pos hg (mul_pos (sub_pos.mpr hS1_b.2.1)
                      (by linarith [hS1_b.2.1]))) (by linarith)
                  linarith
                linarith [Real.sqrt_lt_sqrt (mul_pos hg hV0_pos).le hmul]
            linarith
        let l₁ := Vₗ 1 - Real.sqrt (g * Vₗ 0)
        let r₁ := V₀ 1 - Real.sqrt (g * V₀ 0)
        have hne : V₀ ≠ Vₗ := fun heq ↦ by linarith [heq ▸ hR1.2.1]
        have hnotS : ¬ IsOneShock g Vₗ V₀ := fun hS1 ↦ by linarith [hS1.2.1, hR1.2.1]
        have hfr_eq : frontL = l₁ := hfrontLR hR1
        have hL_lt_l : -L < l₁ * τ := by rwa [← hfr_eq]
        have hl_lt_r : l₁ * τ < r₁ * τ := by
          have hlt : l₁ < r₁ := by
            dsimp [l₁, r₁]; rw [hR1.2.2, oneRarefactionVelocity_def]
            have hsq : Real.sqrt (g * V₀ 0) < Real.sqrt (g * Vₗ 0) :=
              Real.sqrt_lt_sqrt (mul_pos hg hR1.1).le (mul_lt_mul_of_pos_left hR1.2.1 hg)
            linarith
          exact mul_lt_mul_of_pos_right hlt hτ.1
        have hr_le_0 : r₁ * τ ≤ 0 := by
          have hr_le : r₁ ≤ 0 := by
            dsimp [r₁]
            rwa [← PDE.ShallowWater.waveSpeed_def, ← PDE.ShallowWater.swEigenvalues_zero]
          exact mul_nonpos_of_nonpos_of_nonneg hr_le hτ.1.le
        let F_ref : ℝ → Fin 2 → ℝ := fun x ↦
          if x < l₁ * τ then Vₗ
          else if x < r₁ * τ then rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / τ)
          else V₀
        have hF_cont : ContinuousOn F_ref (Icc (-L) 0) :=
          damWave_raref1_left_cont hg hτ.1 hR1 hl_lt_r
        have hint_L : ∀ p q : ℝ, -L ≤ p → p ≤ q → q ≤ 0 → ∀ i : Fin 2,
            ∫ x in p..q, W_sol x τ i = ∫ x in p..q, F_ref x i := by
          intro p q _ hpq hq0 i
          rw [hint_tau_W p q i]
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le hpq]
          filter_upwards [ae_ne_real_rates 0] with x hx0 hx_mem
          have hx_lt : x < 0 := lt_of_le_of_ne (hx_mem.2.trans hq0) hx0
          simp only [damLeftRarefactionProfile_def, hτ.1.not_ge, ↓reduceIte, hx_lt, F_ref, l₁, r₁]
        obtain ⟨sLL, sLR, _, _, hcLL, hcLR, hsumL⟩ :=
          (isSWChain_cont_collapse hg hδ hc_L hF_cont hint_L).2 (by linarith)
        have hF_negL : F_ref (-L) = Vₗ := by simp [F_ref, hL_lt_l]
        have hF_zero : F_ref 0 = V₀ := by
          have h1 : ¬ (0 : ℝ) < l₁ * τ := not_lt_of_ge (hl_lt_r.le.trans hr_le_0)
          have h2 : ¬ (0 : ℝ) < r₁ * τ := not_lt_of_ge hr_le_0
          simp [F_ref, h1, h2]
        have hsumLL_0 := vacChainValid_collapse_same (b := b₀) hg hcLL (Or.inl hF_negL.symm)
        have hsumLR_0 := vacChainValid_collapse_same (b := b₀) hg hcLR
          (Or.inl (hF_zero.trans hV0_tau_eq.symm))
        rw [hsumLL_0, hsumLR_0, add_zero] at hsumL
        rw [hV0_tau_eq, hsumL, add_zero]
        simp [rateL, hne, hnotS]
  refine ⟨rateL, ?_, ?_, ?_, by rw [hd_eq, hL_collapse, hR_collapse]⟩
  · intro heq; simp [rateL, heq]
  · intro hS1
    have hne : V₀ ≠ Vₗ := fun heq ↦ by linarith [heq ▸ hS1.2.1]
    simp [rateL, hne, hS1]
  · intro hR1
    have hne : V₀ ≠ Vₗ := fun heq ↦ by linarith [heq ▸ hR1.2.1]
    have hnotS : ¬ IsOneShock g Vₗ V₀ := fun hS1 ↦ by linarith [hS1.2.1, hR1.2.1]
    simp [rateL, hne, hnotS]

/-- At any positive time `τ ∈ Ioo 0 T`, any competing piecewise-smooth weak solution `Vbar` in the
**continuous-bed-trace** class `IsWeakDamSolution g b₀ b₁ T Vₗ` that agrees with an admissible
dam-break Riemann solution `W` on `[0, τ)` has the exact same forward time derivative of
`intervalTotalEnergy` at `t = τ` as `W` (without forcing `Vbar = W` for `t > τ`).

Note: this invariance relies on `ContinuousOn V₀ (Ioo 0 T) ∧ ContinuousOn V₁ (Ioo 0 T)` in
`IsWeakDamSolution`, which forbids `V₀, V₁` from jumping at `t = τ`. In the unrestricted càdlàg
class `IsWeakDamSolutionCadlag`, invariance at `τ > 0` holds at the static boundary
`b₁ - b₀ = V₀ 0` (`hasDerivWithinAt_weakDamSolutionCadlag_eq_damWave_gt_of_eq`) and fails in
general when `[b] < maxDepthRoot` (`counterexample_theorem5_1_cadlag_branching`). -/
theorem hasDerivWithinAt_weakDamSolution_eq_damWave_gt
    {g b₀ b₁ b_lo b_hi T L τ dW dVbar : ℝ} {Vₗ : Fin 2 → ℝ}
    {W Vbar : ℝ → ℝ → Fin 2 → ℝ}
    (hg : 0 < g) (hb : b₀ < b₁) (hhₗ : 0 < Vₗ 0) (huₗ : 0 ≤ Vₗ 1)
    (hT : 0 < T) (hτ : τ ∈ Ioo 0 T) (hL : 0 < L)
    (hsol : IsDamRiemannSolution g b₀ b₁ Vₗ W)
    (hconst : ∀ t ∈ Ioc 0 T, ∀ x, L < |x| → W x t = W (-L) t ∨ W x t = W L t)
    (hweak_bar : IsWeakDamSolution g b₀ b₁ T Vₗ Vbar)
    (hagree : ∀ t < τ, ∀ x : ℝ, W x t = Vbar x t)
    (hdW : HasDerivWithinAt (fun t ↦ intervalTotalEnergy g (bedStep b_lo b_hi) W L t) dW (Ici τ) τ)
    (hdVbar : HasDerivWithinAt
      (fun t ↦ intervalTotalEnergy g (bedStep b_lo b_hi) Vbar L t) dVbar (Ici τ) τ) :
    dVbar = dW := by
  obtain ⟨V₀, V₁, hconn, hW⟩ := hsol
  obtain ⟨frontL, hf0, hfS, hfR, hfrontL, hfrontR⟩ :=
    damWave_front_bounds_of_const hg hhₗ hT hτ hL hconn hW hconst
  have hweak_W : IsWeakDamSolution g b₀ b₁ T Vₗ W :=
    isWeakDamSolution_of_isDamRiemannSolution hg hb hhₗ huₗ hT ⟨V₀, V₁, hconn, hW⟩
  obtain ⟨r1, hr1_0, hr1_S, hr1_R, hd1⟩ := hasDerivWithinAt_weakDamSolution_agree_lt_eq_rate
    hg hb hhₗ huₗ hτ hL hconn hW hf0 hfS hfR hfrontL hfrontR
    hweak_bar (fun t ht x ↦ (hagree t ht x).symm) hdVbar
  obtain ⟨r2, hr2_0, hr2_S, hr2_R, hd2⟩ := hasDerivWithinAt_weakDamSolution_agree_lt_eq_rate
    hg hb hhₗ huₗ hτ hL hconn hW hf0 hfS hfR hfrontL hfrontR
    hweak_W (fun _ _ _ ↦ rfl) hdW
  rcases hW with ⟨rfl | hS1, _⟩ | ⟨hR1, _⟩
  · rw [hr1_0 rfl] at hd1; rw [hr2_0 rfl] at hd2; exact hd1.trans hd2.symm
  · rw [hr1_S hS1] at hd1; rw [hr2_S hS1] at hd2; exact hd1.trans hd2.symm
  · rw [hr1_R hR1] at hd1; rw [hr2_R hR1] at hd2; exact hd1.trans hd2.symm

/-- Static-boundary forward-derivative invariance at any positive time `τ ∈ Ioo 0 T` over the
unrestricted càdlàg branching class `IsWeakDamSolutionCadlag`: when `b₁ - b₀ = V₀ 0`,
`V₁ = ![0, 0]`, and `IsOneShock g Vₗ V₀` with `V₀ 1 = 0` and negative shock speed, every
`IsWeakDamSolutionCadlag` competitor agreeing with `damWaveProfile g Vₗ V₀ ![0, 0]` on `[0, τ)`
must maintain `(V₀, ![0, 0])` as its forward bed trace at `t = τ⁺` and therefore has the exact
same forward energy derivative as `damWaveProfile g Vₗ V₀ ![0, 0]`. -/
theorem hasDerivWithinAt_weakDamSolutionCadlag_eq_damWave_gt_of_eq
    {g b₀ b₁ b_lo b_hi T L τ dW dVbar : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    {Vbar : ℝ → ℝ → Fin 2 → ℝ}
    (hg : 0 < g) (hb : b₀ < b₁) (hhₗ : 0 < Vₗ 0) (huₗ : 0 ≤ Vₗ 1)
    (hT : 0 < T) (hτ : τ ∈ Ioo 0 T) (hL : 0 < L)
    (hS1 : IsOneShock g Vₗ V₀) (hc1 : oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) < 0)
    (hu₀_zero : V₀ 1 = 0) (hb_eq : b₁ - b₀ = V₀ 0)
    (hconst : ∀ t ∈ Ioc 0 T, ∀ x, L < |x| →
      damWaveProfile g Vₗ V₀ ![0, 0] x t = damWaveProfile g Vₗ V₀ ![0, 0] (-L) t ∨
      damWaveProfile g Vₗ V₀ ![0, 0] x t = damWaveProfile g Vₗ V₀ ![0, 0] L t)
    (hweak_bar : IsWeakDamSolutionCadlag g b₀ b₁ T Vₗ Vbar)
    (hagree : ∀ t < τ, ∀ x : ℝ, damWaveProfile g Vₗ V₀ ![0, 0] x t = Vbar x t)
    (hdW : HasDerivWithinAt
      (fun t ↦ intervalTotalEnergy g (bedStep b_lo b_hi) (damWaveProfile g Vₗ V₀ ![0, 0]) L t)
      dW (Ici τ) τ)
    (hdVbar : HasDerivWithinAt
      (fun t ↦ intervalTotalEnergy g (bedStep b_lo b_hi) Vbar L t) dVbar (Ici τ) τ) :
    dVbar = dW := by
  classical
  set W := damWaveProfile g Vₗ V₀ ![0, 0]
  have hV0_pos : 0 < V₀ 0 := hhₗ.trans hS1.2.1
  have hb_sub_pos : 0 < b₁ - b₀ := sub_pos.mpr hb
  have hSW_main : ∃ χ : ℝ, IsStationaryShadowWaveRH g b₀ b₁ V₀ ![0, 0] χ := by
    refine ⟨V₀ 0 ^ 2 / (2 * (b₁ - b₀)), by positivity, ?_, ?_⟩
    · simp [hu₀_zero]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hu₀_zero]
      have hdiv : g * (b₁ - b₀) * (V₀ 0 ^ 2 / (2 * (b₁ - b₀))) = g / 2 * V₀ 0 ^ 2 := by
        field_simp [hb_sub_pos.ne']
      linarith
  have hconn : IsDamConnection g b₀ b₁ Vₗ V₀ ![0, 0] :=
    ⟨Or.inr (Or.inl ⟨hS1, hc1.le⟩), hSW_main,
      by simp only [isJumpEntropyAdmissible_iff, Matrix.cons_val_zero]; linarith, Or.inl rfl⟩
  have hW_rel : (((V₀ = Vₗ ∨ IsOneShock g Vₗ V₀) ∧ W = damWaveProfile g Vₗ V₀ ![0, 0]) ∨
      (IsOneRarefaction g Vₗ V₀ ∧ W = damLeftRarefactionProfile g Vₗ V₀ ![0, 0])) :=
    Or.inl ⟨Or.inr hS1, rfl⟩
  have hweak_W : IsWeakDamSolution g b₀ b₁ T Vₗ W :=
    isWeakDamSolution_of_isDamRiemannSolution hg hb hhₗ huₗ hT ⟨V₀, ![0, 0], hconn, hW_rel⟩
  obtain ⟨frontL, hf0, hfS, hfR, hfrontL, hfrontR⟩ :=
    damWave_front_bounds_of_const hg hhₗ hT hτ hL hconn hW_rel hconst
  have hL_lt_c : -L < oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * τ := by
    rwa [← hfS hS1]
  have hc_lt_0 : oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * τ < 0 :=
    mul_neg_of_neg_of_pos hc1 hτ.1
  let c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
  have hbox : ∃ r > 0, ∀ t ∈ Ico 0 τ,
      (∀ x ∈ Ioo (-L - r) (-L + r), Vbar x t = Vₗ) ∧
      (∀ x ∈ Ioo (L - r) (L + r), Vbar x t = ![0, 0]) := by
    let r := min (L / 2) ((L + c₁ * τ) / 2)
    have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
    refine ⟨r, hr_pos, fun t ht ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · rw [← hagree t ht.2 x]
      have hx_cτ : x < c₁ * τ := by linarith [hx.2, min_le_right (L / 2) ((L + c₁ * τ) / 2)]
      have hx_neg : x < 0 := hx_cτ.trans hc_lt_0
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [W, hx_neg]
      · have hxc : x < c₁ * t :=
          hx_cτ.trans_le (mul_le_mul_of_nonpos_left ht.2.le hc1.le)
        simp [W, damWaveProfile_def, ht_pos.not_ge, hx_neg, c₁, hxc]
    · rw [← hagree t ht.2 x]
      have hx_pos : 0 < x := by linarith [hx.1, min_le_left (L / 2) ((L + c₁ * τ) / 2)]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [W, hx_pos.not_gt]
      · simp [W, damWaveProfile_def, ht_pos.not_ge, hx_pos.not_gt,
          rarefactionVacuumProfile_zero_state g x t ht_pos hx_pos.le]
  obtain ⟨δ, hδ, _, V₀_τ, V₁_τ, hV0_τ_pos, hV1_τ_nn, hSW_τ, hadm_τ, segs_L, segs_R, hc_L, hc_R⟩ :=
    hweak_bar.pos_chain τ hτ L hL hbox
  have hderiv_sum := (isSWChain_hasDerivWithinAt_any_bed (b' := b_lo) hg hδ hc_L).add
    (isSWChain_hasDerivWithinAt_any_bed (b' := b_hi) hg hδ hc_R)
  have hev : (fun t ↦ intervalTotalEnergy g (bedStep b_lo b_hi) Vbar L t) =ᶠ[𝓝[≥] τ]
      fun t ↦ (∫ x in (-L)..0, swEnergy g b_lo (Vbar x t)) +
        (∫ x in (0 : ℝ)..L, swEnergy g b_hi (Vbar x t)) := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (lt_add_of_pos_right τ hδ)] with t ht_lt ht_ge
    exact bedStep_integral_split hL
      (isSWChain_intervalIntegrable_any_bed hc_L t ⟨ht_ge, ht_lt⟩)
      (isSWChain_intervalIntegrable_any_bed hc_R t ⟨ht_ge, ht_lt⟩)
  have hd_bar_eq : dVbar =
      (swLitEnergyFlux g b_lo Vₗ - swLitEnergyFlux g b_lo V₀_τ +
        (segs_L.map (segEnergyProd g b₀)).sum) +
      (swLitEnergyFlux g b_hi V₁_τ + (segs_R.map (segEnergyProd g b₁)).sum) := by
    have heq := (uniqueDiffWithinAt_Ici τ).eq_deriv _ hdVbar
      (hderiv_sum.congr_of_eventuallyEq hev (hev.eq_of_nhdsWithin le_rfl))
    simpa [swLitEnergyFlux_zero_depth] using heq
  have hint_tau_W : ∀ a b : ℝ, ∀ i : Fin 2, ∫ x in a..b, Vbar x τ i = ∫ x in a..b, W x τ i := by
    intro a b i
    have h1 := hweak_bar.weak_cont a b i
    have h2 := hweak_W.weak_cont a b i
    have heq_Ioo : EqOn (fun t ↦ ∫ x in a..b, Vbar x t i)
        (fun t ↦ ∫ x in a..b, W x t i) (Ioo 0 τ) := fun t ht ↦
      intervalIntegral.integral_congr (fun x _ ↦ congrArg (fun V ↦ V i) (hagree t ht.2 x).symm)
    refine continuousOn_eqOn_closure h1 h2 heq_Ioo (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc le_rfl hτ.2.le)) ⟨?_, Ioo_subset_Icc_self hτ⟩
    rw [closure_Ioo hτ.1.ne]
    exact right_mem_Icc.mpr hτ.1.le
  have hint_R : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ L → ∀ i : Fin 2,
      ∫ x in p..q, Vbar x τ i = ∫ _ in p..q, (![0, 0] : Fin 2 → ℝ) i := by
    intro p q hp hpq _ i
    rw [hint_tau_W p q i]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hpq]
    filter_upwards with x hx_mem
    have hx0 : 0 ≤ x := hp.trans hx_mem.1.le
    simp only [W, damWaveProfile_def, hτ.1.not_ge, ↓reduceIte, hx0.not_gt,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      rarefactionVacuumProfile_zero_state g x τ hτ.1 hx0]
  obtain ⟨sRL, sRR, _, _, hcRL, hcRR, hsumR⟩ :=
    (isSWChain_const_collapse hg hδ hc_R hint_R).2 hL
  have hu₀_τ_nn : 0 ≤ V₀_τ 1 := by
    obtain ⟨_, _, hmass, _⟩ := hSW_τ
    rcases eq_or_lt_of_le hV1_τ_nn with h0 | hpos
    · have hprod0 : V₀_τ 0 * V₀_τ 1 = 0 := by rw [← hmass, ← h0, zero_mul]
      rcases mul_eq_zero.mp hprod0 with h0' | h1'
      · linarith
      · exact h1'.ge
    · obtain ⟨cR, hcR_chain, _⟩ := vacChainValid_to_chainValid (b := b₁) hg hcRL hpos (Or.inr rfl)
      obtain ⟨hvac_c, _⟩ := chainValid_collapse_right_vac (b := b₁) hg hcR_chain
      have hu1_pos : 0 < V₁_τ 1 := by
        rcases hvac_c with heq | ⟨_, hu1, _⟩
        · have : V₁_τ 0 = 0 := by simp [heq]
          linarith
        · exact hu1
      have hprod_pos : 0 < V₀_τ 0 * V₀_τ 1 := by rw [← hmass]; exact mul_pos hpos hu1_pos
      exact (pos_of_mul_pos_right hprod_pos hV0_τ_pos.le).le
  have hintL : ∀ p q : ℝ, -L ≤ p → p ≤ q → q ≤ min 0 (c₁ * τ) → ∀ i : Fin 2,
      ∫ x in p..q, Vbar x τ i = ∫ _ in p..q, Vₗ i := by
    intro p q _ hpq hqm i
    rw [hint_tau_W p q i]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hpq]
    filter_upwards [ae_ne_real_rates (c₁ * τ)] with x hxc hx_mem
    have hx_c : x < c₁ * τ :=
      lt_of_le_of_ne (hx_mem.2.trans (hqm.trans (min_le_right _ _))) hxc
    have hx_0 : x < 0 := hx_c.trans hc_lt_0
    simp only [W, damWaveProfile_def, hτ.1.not_ge, ↓reduceIte, hx_0,
      show x < oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * τ from hx_c]
  have hintR : ∀ p q : ℝ, max (-L) (c₁ * τ) ≤ p → p ≤ q → q ≤ 0 → ∀ i : Fin 2,
      ∫ x in p..q, Vbar x τ i = ∫ _ in p..q, V₀ i := by
    intro p q hp hpq hq0 i
    rw [hint_tau_W p q i]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hpq]
    filter_upwards [ae_ne_real_rates 0] with x hx0 hx_mem
    have hx_c : ¬ x < c₁ * τ := by
      have := (le_max_right (-L) (c₁ * τ)).trans hp |>.trans hx_mem.1.le
      linarith
    have hx_lt : x < 0 := lt_of_le_of_ne (hx_mem.2.trans hq0) hx0
    simp only [W, damWaveProfile_def, hτ.1.not_ge, ↓reduceIte, hx_lt,
      show ¬ x < oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * τ from hx_c]
  obtain ⟨sLL, sLR, _, _, hcLL, hcLR, hsumL⟩ :=
    (isSWChain_step_collapse hg hδ hc_L hS1 hintL hintR).2.2.2 hL_lt_c hc_lt_0
  have hsumLL_0 := vacChainValid_collapse_same (b := b₀) hg hcLL (vacEq_refl Vₗ)
  obtain ⟨cLR, hcLR_chain, hsum_cLR⟩ :=
    vacChainValid_to_chainValid (b := b₀) hg hcLR hV0_pos (Or.inl hV0_τ_pos)
  obtain ⟨_, hLR_cases⟩ := chainValid_collapse_left (b := b₀) hg hu₀_τ_nn hV0_τ_pos hcLR_chain
  have hV0_eq : V₀_τ = V₀ ∧ (cLR.map (segEnergyProd g b₀)).sum = 0 := by
    rcases hLR_cases with ⟨heq, hsum⟩ | ⟨hS1_b, _, _⟩ | ⟨hR1_b, _, _⟩
    · exact ⟨heq, hsum⟩
    · exfalso
      have hu_neg : V₀_τ 1 < 0 := by
        rw [hS1_b.2.2, oneShockVelocity_def, hu₀_zero]
        have hfac : 0 < Real.sqrt (g / 2 * (1 / V₀_τ 0 + 1 / V₀ 0)) :=
          Real.sqrt_pos.mpr (by positivity)
        have hdiff : 0 < V₀_τ 0 - V₀ 0 := sub_pos.mpr hS1_b.2.1
        nlinarith
      linarith
    · exfalso
      have hadm' : V₁_τ 0 + b₁ ≤ V₀_τ 0 + b₀ := by
        simpa [isJumpEntropyAdmissible_iff] using hadm_τ
      linarith [hR1_b.2.1]
  have hV1_zero : V₁_τ 0 = 0 := by
    have hadm' : V₁_τ 0 + b₁ ≤ V₀_τ 0 + b₀ := by
      simpa [isJumpEntropyAdmissible_iff] using hadm_τ
    rw [hV0_eq.1] at hadm'
    linarith
  have hsumRL_0 := (vacChainValid_zero_depth (b := b₁) hcRL hV1_zero).2
  have hsumRR_0 := vacChainValid_collapse_same (b := b₁) hg hcRR (vacEq_refl ![0, 0])
  have hsumR_0 : (segs_R.map (segEnergyProd g b₁)).sum = 0 := by linarith
  have hfluxR_0 : swLitEnergyFlux g b_hi V₁_τ = 0 := by
    simp [swLitEnergyFlux_def, swEnergyFlux_def, hV1_zero]
  have hsumLR_0 : (sLR.map (segEnergyProd g b₀)).sum = 0 := by
    rw [← hsum_cLR, hV0_eq.2]
  rw [hsumLL_0, hsumLR_0, zero_add, zero_add, shockProd_any_bed hg (b_lo := b_lo) hS1] at hsumL
  have hrate_bar : dVbar = leftShockEnergyProd g b_lo (Vₗ 0) (Vₗ 1) (V₀ 0) := by
    rw [hd_bar_eq, hV0_eq.1, hfluxR_0, hsumR_0, add_zero, add_zero, hsumL]
    rw [leftShockEnergyProd_def, ← hS1.2.2]
    have hvec : ![Vₗ 0, Vₗ 1] = Vₗ := by ext i; fin_cases i <;> rfl
    have hvec0 : ![V₀ 0, V₀ 1] = V₀ := by ext i; fin_cases i <;> rfl
    rw [hvec, hvec0]; ring
  obtain ⟨r2, _, hr2_S, _, hd2⟩ := hasDerivWithinAt_weakDamSolution_agree_lt_eq_rate
    hg hb hhₗ huₗ hτ hL hconn hW_rel hf0 hfS hfR hfrontL hfrontR hweak_W (fun _ _ _ ↦ rfl) hdW
  rw [hr2_S hS1, swLitEnergyFlux_zero_depth, add_zero] at hd2
  exact hrate_bar.trans hd2.symm

end PosTauInvariance

end Papers.arxiv_2502_08329
