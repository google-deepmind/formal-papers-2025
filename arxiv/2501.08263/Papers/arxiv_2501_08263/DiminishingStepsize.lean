module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Sayantan Choudhury, Nicolas
   Loizou, "Multiplayer Federated Learning: Reaching Equilibrium with Less Communication",
   arXiv:2501.08263 (v1), https://arxiv.org/abs/2501.08263. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08263.DiminishingBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Diminishing Step-Size Convergence for PEARL-SGD (Theorem 3)

This module completes the proof of **Theorem 3** (`theorem:stochastic-plog-diminishing-stepsize`,
`1_arxiv.tex:507-519, 1299-1366`) of Yoon–Choudhury–Loizou (`arXiv:2501.08263v2`), chaining the
Phase-2 round contraction `O(1/p)` recursion onto the Phase-1 bound from
`Papers.arxiv_2501_08263.DiminishingBounds`.

## Main declarations

- `Papers.arxiv_2501_08263.theorem_stochastic_plog_diminishing_stepsize`: **Theorem 3**
  (`theorem:stochastic-plog-diminishing-stepsize`, `1_arxiv.tex:507-519`).
-/

public section

open MeasureTheory

namespace Papers.arxiv_2501_08263

section DiminishingTheorem

variable {ι Ω : Type*} {E : ι → Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] [IsProbabilityMeasure P]

private lemma pearlStoch_phase2_round {ℱ : MeasureTheory.Filtration ℕ m₀} {G : MpFLGame ι E}
    {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ} {xStar : PiLp 2 E} {μ ℓ : ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (hqsm : HasQSM G xStar μ) (hsco : HasSCO G xStar ℓ) [Nontrivial (PiLp 2 E)]
    (γ : ℕ → ℝ) {τ : ℕ} (hτ : 1 ≤ τ) {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P) (p : ℕ)
    (hp_ge : 2 * (1 + 2 * qParam (Lmax L) μ ℓ) * kappa μ ℓ ≤ (p : ℝ))
    (hγp : ∀ s < τ, γ (τ * p + s) = (2 * (p : ℝ) + 1) / ((τ : ℝ) * μ * ((p : ℝ) + 1) ^ 2)) :
    ((τ * (p + 1) : ℕ) : ℝ) ^ 2 *
        (∫ ω, ‖pearlStoch gStoch γ τ x₀ (τ * (p + 1)) ω - xStar‖ ^ 2 ∂P) ≤
      ((τ * p : ℕ) : ℝ) ^ 2 * (∫ ω, ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 ∂P) +
        4 * (1 + qParam (Lmax L) μ ℓ) * (τ : ℝ) * totalVariance σ / μ ^ 2 +
        32 * (1 + qParam (Lmax L) μ ℓ) * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ /
          (μ ^ 3 * ((p : ℝ) + 1)) := by
  let q : ℝ := qParam (Lmax L) μ ℓ
  let κ : ℝ := kappa μ ℓ
  let γ_p : ℝ := (2 * (p : ℝ) + 1) / ((τ : ℝ) * μ * ((p : ℝ) + 1) ^ 2)
  have hμ_pos : 0 < μ := hqsm.pos
  have hℓ_pos : 0 < ℓ := hsco.pos
  have hLnn : 0 ≤ Lmax L := lmax_nonneg L
  have htv_nn : 0 ≤ totalVariance σ := totalVariance_nonneg σ
  have hμℓ : μ ≤ ℓ := mu_le_ell_of_hasQSM_hasSCO hqsm hsco
  have hqnn : 0 ≤ q := qParam_nonneg hLnn
  have hκ1 : 1 ≤ κ := one_le_kappa hμ_pos hμℓ
  have hK2 : 2 ≤ (p : ℝ) := by
    have : 2 ≤ 2 * (1 + 2 * q) * κ := by nlinarith
    exact this.trans hp_ge
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hγp_pos : 0 < γ_p := by dsimp [γ_p]; positivity
  have hratio_le : (2 * (p : ℝ) + 1) / ((p : ℝ) + 1) ^ 2 ≤ 1 / ((1 + 2 * q) * κ) := by
    have h2p : (2 * (p : ℝ) + 1) / ((p : ℝ) + 1) ^ 2 ≤ 2 / ((p : ℝ) + 1) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hp1_pos) hp1_pos]
      nlinarith
    have hK_le : 2 * (1 + 2 * q) * κ ≤ (p : ℝ) + 1 := by linarith
    have h2_le : 2 / ((p : ℝ) + 1) ≤ 1 / ((1 + 2 * q) * κ) := by
      rw [div_le_div_iff₀ hp1_pos (by positivity)]
      linarith
    exact h2p.trans h2_le
  have hstep : γ_p * (ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * Lmax L * Real.sqrt κ) ≤ 1 := by
    have hLmul : Lmax L * Real.sqrt κ = q * ℓ := lmax_mul_sqrt_kappa_eq hμ_pos hℓ_pos
    have hτ_ge1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
    have h1 : ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * Lmax L * Real.sqrt κ ≤
        ℓ * (τ : ℝ) * (1 + 2 * q) := by
      rw [mul_assoc (2 * ((τ : ℝ) - 1)) (Lmax L), hLmul]
      have hnn : 0 ≤ q * ℓ := mul_nonneg hqnn hℓ_pos.le
      nlinarith
    have hγp_le : γ_p ≤ 1 / (ℓ * (τ : ℝ) * (1 + 2 * q)) := by
      have hid1 : γ_p = (1 / ((τ : ℝ) * μ)) * ((2 * (p : ℝ) + 1) / ((p : ℝ) + 1) ^ 2) := by
        dsimp [γ_p]; field_simp [hτ_pos.ne', hμ_pos.ne', hp1_pos.ne']
      have hid2 : (1 / ((τ : ℝ) * μ)) * (1 / ((1 + 2 * q) * κ)) =
          1 / (ℓ * (τ : ℝ) * (1 + 2 * q)) := by
        dsimp [κ]; rw [kappa_def]; field_simp [hμ_pos.ne', hℓ_pos.ne', hτ_pos.ne']
      rw [hid1, ← hid2]
      exact mul_le_mul_of_nonneg_left hratio_le (by positivity)
    have h1nn : 0 ≤ ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * Lmax L * Real.sqrt κ := by
      have hτ1 : 0 ≤ (τ : ℝ) - 1 := by linarith
      positivity
    calc
      γ_p * (ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * Lmax L * Real.sqrt κ)
          ≤ (1 / (ℓ * (τ : ℝ) * (1 + 2 * q))) * (ℓ * (τ : ℝ) * (1 + 2 * q)) :=
            mul_le_mul hγp_le h1 h1nn (by positivity)
      _ = 1 := by
            have h12q : 0 < 1 + 2 * q := by linarith
            field_simp [hℓ_pos.ne', hτ_pos.ne', h12q.ne']
  have hci := pearlStoch_round_contraction_integral hcvx hsm hbv hqsm hsco γ hτ hx₀m hx₀lp
    p hγp_pos hstep hγp
  have hζ1 : 1 ≤ zeta τ γ_p (Lmax L) μ ℓ :=
    one_le_zeta hτ hγp_pos hLnn hμ_pos hℓ_pos hstep
  have hcontr : ((τ * (p + 1) : ℕ) : ℝ) ^ 2 *
      (1 - γ_p * (τ : ℝ) * μ * zeta τ γ_p (Lmax L) μ ℓ) ≤ ((τ * p : ℕ) : ℝ) ^ 2 := by
    have hmul_eq : γ_p * (τ : ℝ) * μ = (2 * (p : ℝ) + 1) / ((p : ℝ) + 1) ^ 2 := by
      dsimp [γ_p]
      field_simp [hτ_pos.ne', hμ_pos.ne', hp1_pos.ne']
    have h1 : 1 - γ_p * (τ : ℝ) * μ * zeta τ γ_p (Lmax L) μ ℓ ≤
        (p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 2 := by
      have hle : γ_p * (τ : ℝ) * μ ≤ γ_p * (τ : ℝ) * μ * zeta τ γ_p (Lmax L) μ ℓ :=
        le_mul_of_one_le_right (by positivity) hζ1
      have hid : 1 - (2 * (p : ℝ) + 1) / ((p : ℝ) + 1) ^ 2 = (p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 2 := by
        field_simp [hp1_pos.ne']
        ring
      linarith [hle, hmul_eq, hid]
    have hcast1 : ((τ * (p + 1) : ℕ) : ℝ) ^ 2 = (τ : ℝ) ^ 2 * ((p : ℝ) + 1) ^ 2 := by
      push_cast; ring
    have hcast0 : ((τ * p : ℕ) : ℝ) ^ 2 = (τ : ℝ) ^ 2 * (p : ℝ) ^ 2 := by
      push_cast; ring
    rw [hcast1, hcast0]
    have hsq_nn : 0 ≤ (τ : ℝ) ^ 2 * ((p : ℝ) + 1) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 hsq_nn
    refine hmul.trans_eq ?_
    field_simp [hp1_pos.ne']
  have hnoise : ((τ * (p + 1) : ℕ) : ℝ) ^ 2 *
      (γ_p ^ 2 * (τ : ℝ) *
        (1 + ((τ : ℝ) - 1) *
          ((4 + Real.sqrt 3 * q) * γ_p * (τ : ℝ) * Lmax L + q / (2 * (τ : ℝ)))) *
        totalVariance σ) ≤
      4 * (1 + q) * (τ : ℝ) * totalVariance σ / μ ^ 2 +
        32 * (1 + q) * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ / (μ ^ 3 * ((p : ℝ) + 1)) := by
    have hτ_ge1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
    have hτ1 : 0 ≤ (τ : ℝ) - 1 := by linarith
    have hsqrt3 : Real.sqrt 3 ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h4q : 4 + Real.sqrt 3 * q ≤ 4 * (1 + q) := by nlinarith
    have hγp_tau : γ_p * (τ : ℝ) ≤ 2 / (μ * ((p : ℝ) + 1)) := by
      have hid : γ_p * (τ : ℝ) = ((2 * (p : ℝ) + 1) / ((p : ℝ) + 1)) / (μ * ((p : ℝ) + 1)) := by
        dsimp [γ_p]
        field_simp [hτ_pos.ne', hμ_pos.ne', hp1_pos.ne']
      rw [hid]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ hp1_pos]
      linarith
    have hq_piece : 1 + ((τ : ℝ) - 1) * (q / (2 * (τ : ℝ))) ≤ 1 + q := by
      have h1 : ((τ : ℝ) - 1) * (q / (2 * (τ : ℝ))) ≤ (τ : ℝ) * (q / (2 * (τ : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hqnn (by positivity))
      have h2 : (τ : ℝ) * (q / (2 * (τ : ℝ))) = q / 2 := by field_simp [hτ_pos.ne']
      linarith
    have hL_piece : ((τ : ℝ) - 1) * ((4 + Real.sqrt 3 * q) * γ_p * (τ : ℝ) * Lmax L) ≤
        8 * (1 + q) * (τ : ℝ) * Lmax L / (μ * ((p : ℝ) + 1)) := by
      have hsq3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      have hmul : ((τ : ℝ) - 1) * ((4 + Real.sqrt 3 * q) * (γ_p * (τ : ℝ)) * Lmax L) ≤
          (τ : ℝ) * ((4 * (1 + q)) * (2 / (μ * ((p : ℝ) + 1))) * Lmax L) := by
        gcongr
        linarith
      linarith [hmul, show (τ : ℝ) * ((4 * (1 + q)) * (2 / (μ * ((p : ℝ) + 1))) * Lmax L) =
          8 * (1 + q) * (τ : ℝ) * Lmax L / (μ * ((p : ℝ) + 1)) by ring]
    have hbrack : 1 + ((τ : ℝ) - 1) *
        ((4 + Real.sqrt 3 * q) * γ_p * (τ : ℝ) * Lmax L + q / (2 * (τ : ℝ))) ≤
        (1 + q) + 8 * (1 + q) * (τ : ℝ) * Lmax L / (μ * ((p : ℝ) + 1)) := by
      linarith [hq_piece, hL_piece]
    have hsq_fac : ((τ * (p + 1) : ℕ) : ℝ) ^ 2 * γ_p ^ 2 ≤ 4 / μ ^ 2 := by
      have hlin : ((τ * (p + 1) : ℕ) : ℝ) * γ_p ≤ 2 / μ := by
        have hcast : ((τ * (p + 1) : ℕ) : ℝ) = (τ : ℝ) * ((p : ℝ) + 1) := by push_cast; ring
        rw [hcast]
        have hid : (τ : ℝ) * ((p : ℝ) + 1) * γ_p = ((2 * (p : ℝ) + 1) / ((p : ℝ) + 1)) / μ := by
          dsimp [γ_p]
          field_simp [hτ_pos.ne', hμ_pos.ne', hp1_pos.ne']
        rw [hid]
        refine div_le_div_of_nonneg_right ?_ hμ_pos.le
        rw [div_le_iff₀ hp1_pos]
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) hlin 2
      have h4 : (2 / μ) ^ 2 = 4 / μ ^ 2 := by ring
      linarith [hsq, h4, show ((τ * (p + 1) : ℕ) : ℝ) ^ 2 * γ_p ^ 2 =
          (((τ * (p + 1) : ℕ) : ℝ) * γ_p) ^ 2 by ring]
    have htv_mul_nn : 0 ≤ (τ : ℝ) * totalVariance σ :=
      mul_nonneg hτ_pos.le htv_nn
    calc
      ((τ * (p + 1) : ℕ) : ℝ) ^ 2 *
          (γ_p ^ 2 * (τ : ℝ) *
            (1 + ((τ : ℝ) - 1) *
              ((4 + Real.sqrt 3 * q) * γ_p * (τ : ℝ) * Lmax L + q / (2 * (τ : ℝ)))) *
            totalVariance σ)
          = (((τ * (p + 1) : ℕ) : ℝ) ^ 2 * γ_p ^ 2) *
              (1 + ((τ : ℝ) - 1) *
                ((4 + Real.sqrt 3 * q) * γ_p * (τ : ℝ) * Lmax L + q / (2 * (τ : ℝ)))) *
              ((τ : ℝ) * totalVariance σ) := by ring
      _ ≤ (4 / μ ^ 2) *
              ((1 + q) + 8 * (1 + q) * (τ : ℝ) * Lmax L / (μ * ((p : ℝ) + 1))) *
              ((τ : ℝ) * totalVariance σ) := by
            have hsq3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
            gcongr
      _ = 4 * (1 + q) * (τ : ℝ) * totalVariance σ / μ ^ 2 +
            32 * (1 + q) * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ /
              (μ ^ 3 * ((p : ℝ) + 1)) := by
            field_simp [hμ_pos.ne', hp1_pos.ne']
            ring
  have hint_nn : 0 ≤ ∫ ω, ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hmul1 : ((τ * (p + 1) : ℕ) : ℝ) ^ 2 *
      ((1 - γ_p * (τ : ℝ) * μ * zeta τ γ_p (Lmax L) μ ℓ) *
        (∫ ω, ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 ∂P)) ≤
      ((τ * p : ℕ) : ℝ) ^ 2 * (∫ ω, ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 ∂P) := by
    have h1 := mul_le_mul_of_nonneg_right hcontr hint_nn
    linarith [h1, show ((τ * (p + 1) : ℕ) : ℝ) ^ 2 *
        ((1 - γ_p * (τ : ℝ) * μ * zeta τ γ_p (Lmax L) μ ℓ) *
          (∫ ω, ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 ∂P)) =
        (((τ * (p + 1) : ℕ) : ℝ) ^ 2 *
          (1 - γ_p * (τ : ℝ) * μ * zeta τ γ_p (Lmax L) μ ℓ)) *
          (∫ ω, ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 ∂P) by ring]
  have hmul_all := mul_le_mul_of_nonneg_left hci (sq_nonneg ((τ * (p + 1) : ℕ) : ℝ))
  dsimp [q, κ, γ_p] at hmul1 hnoise
  linarith [hmul_all, hmul1, hnoise]

private lemma pearlStoch_phase2_chain {ℱ : MeasureTheory.Filtration ℕ m₀} {G : MpFLGame ι E}
    {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ} {xStar : PiLp 2 E} {μ ℓ : ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (hqsm : HasQSM G xStar μ) (hsco : HasSCO G xStar ℓ) [Nontrivial (PiLp 2 E)]
    (γ : ℕ → ℝ) {τ : ℕ} (hτ : 1 ≤ τ) {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P)
    (p₁ R : ℕ) (hp₁ : 2 * (1 + 2 * qParam (Lmax L) μ ℓ) * kappa μ ℓ ≤ (p₁ : ℝ))
    (hγ2 : ∀ p, p₁ ≤ p → p < R → ∀ s < τ,
      γ (τ * p + s) = (2 * (p : ℝ) + 1) / ((τ : ℝ) * μ * ((p : ℝ) + 1) ^ 2)) :
    ∀ k : ℕ, p₁ + k ≤ R →
      ((τ * (p₁ + k) : ℕ) : ℝ) ^ 2 *
          (∫ ω, ‖pearlStoch gStoch γ τ x₀ (τ * (p₁ + k)) ω - xStar‖ ^ 2 ∂P) ≤
        ((τ * p₁ : ℕ) : ℝ) ^ 2 * (∫ ω, ‖pearlStoch gStoch γ τ x₀ (τ * p₁) ω - xStar‖ ^ 2 ∂P) +
          4 * (1 + qParam (Lmax L) μ ℓ) * (τ : ℝ) * (k : ℝ) * totalVariance σ / μ ^ 2 +
          32 * (1 + qParam (Lmax L) μ ℓ) * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ / μ ^ 3 *
            ∑ p ∈ Finset.Ico p₁ (p₁ + k), (1 : ℝ) / ((p : ℝ) + 1)
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := pearlStoch_phase2_chain hcvx hsm hbv hqsm hsco γ hτ hx₀m hx₀lp p₁ R hp₁ hγ2 k
      (Nat.le_of_succ_le hk)
    have hp_ge : 2 * (1 + 2 * qParam (Lmax L) μ ℓ) * kappa μ ℓ ≤ ((p₁ + k : ℕ) : ℝ) :=
      hp₁.trans (by exact_mod_cast Nat.le_add_right p₁ k)
    have hlt : p₁ + k < R := hk
    have hr := pearlStoch_phase2_round hcvx hsm hbv hqsm hsco γ hτ hx₀m hx₀lp (p₁ + k) hp_ge
      (hγ2 (p₁ + k) (Nat.le_add_right p₁ k) hlt)
    have hico : Finset.Ico p₁ (p₁ + (k + 1)) =
        insert (p₁ + k) (Finset.Ico p₁ (p₁ + k)) := by
      rw [← add_assoc, Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right p₁ k)]
    have hsum_eq : 32 * (1 + qParam (Lmax L) μ ℓ) * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ / μ ^ 3 *
          ∑ p ∈ Finset.Ico p₁ (p₁ + (k + 1)), (1 : ℝ) / ((p : ℝ) + 1) =
        32 * (1 + qParam (Lmax L) μ ℓ) * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ / μ ^ 3 *
            (1 / (((p₁ + k : ℕ) : ℝ) + 1)) +
          32 * (1 + qParam (Lmax L) μ ℓ) * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ / μ ^ 3 *
            ∑ p ∈ Finset.Ico p₁ (p₁ + k), (1 : ℝ) / ((p : ℝ) + 1) := by
      rw [hico, Finset.sum_insert (by simp), mul_add]
    have hrew : 32 * (1 + qParam (Lmax L) μ ℓ) * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ /
          (μ ^ 3 * (((p₁ + k : ℕ) : ℝ) + 1)) =
        32 * (1 + qParam (Lmax L) μ ℓ) * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ / μ ^ 3 *
          (1 / (((p₁ + k : ℕ) : ℝ) + 1)) := by
      have hp1k_pos : (0 : ℝ) < ((p₁ + k : ℕ) : ℝ) + 1 := by positivity
      field_simp [hqsm.pos.ne', hp1k_pos.ne']
    have hrew2 : 4 * (1 + qParam (Lmax L) μ ℓ) * (τ : ℝ) * ((k : ℝ) + 1) * totalVariance σ / μ ^ 2 =
        4 * (1 + qParam (Lmax L) μ ℓ) * (τ : ℝ) * (k : ℝ) * totalVariance σ / μ ^ 2 +
          4 * (1 + qParam (Lmax L) μ ℓ) * (τ : ℝ) * totalVariance σ / μ ^ 2 := by ring
    have hcastk : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hsum_eq, ← add_assoc p₁ k 1, hcastk, hrew2]
    rw [hrew] at hr
    linarith [ih, hr]

/-- **Theorem 3** (`theorem:stochastic-plog-diminishing-stepsize`, `1_arxiv.tex:507-519`):
under `(CVX)`, `(SM)`, `(BV)`, `(QSM)`, and `(SCO)`, with `τ ≥ 1`, `R ≥ 1`, `T = τ * R`, and the
two-phase diminishing step-size `γ_k = 1 / (ℓ τ (1 + 2 q))` for `p < 2(1 + 2 q) κ` and
`γ_k = (2 p + 1) / (τ μ (p + 1)²)` for `p ≥ 2(1 + 2 q) κ` (`p = ⌊k / τ⌋`), `PEARL-SGD` satisfies
`𝔼[‖x_T - x⋆‖²] ≤ 4(1+2q)² κ² τ² ‖x₀ - x⋆‖² / (e T²) + 4(1+q) σ² / (μ² T)`
`+ 4(1+2q)² κ τ σ² (1 + 2 τ / √κ) / (μ² T²) + 32(1+q) τ² L_max σ² log T / (μ³ T²)`. -/
theorem theorem_stochastic_plog_diminishing_stepsize {ℱ : MeasureTheory.Filtration ℕ m₀}
    {G : MpFLGame ι E} {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ}
    {xStar : PiLp 2 E} {μ ℓ : ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (hqsm : HasQSM G xStar μ) (hsco : HasSCO G xStar ℓ) [Nontrivial (PiLp 2 E)]
    (γ : ℕ → ℝ) {τ : ℕ} (hτ : 1 ≤ τ) {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P)
    {R : ℕ} (hR : 1 ≤ R)
    (hγ : ∀ p < R, ∀ s < τ, γ (τ * p + s) =
      if (p : ℝ) < 2 * (1 + 2 * qParam (Lmax L) μ ℓ) * kappa μ ℓ then
        1 / (ℓ * (τ : ℝ) * (1 + 2 * qParam (Lmax L) μ ℓ))
      else (2 * (p : ℝ) + 1) / ((τ : ℝ) * μ * ((p : ℝ) + 1) ^ 2)) :
    ∫ ω, ‖pearlStoch gStoch γ τ x₀ (τ * R) ω - xStar‖ ^ 2 ∂P ≤
      4 * (1 + 2 * qParam (Lmax L) μ ℓ) ^ 2 * kappa μ ℓ ^ 2 * (τ : ℝ) ^ 2 *
          (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / (Real.exp 1 * ((τ * R : ℕ) : ℝ) ^ 2) +
        4 * (1 + qParam (Lmax L) μ ℓ) * totalVariance σ / (μ ^ 2 * ((τ * R : ℕ) : ℝ)) +
        4 * (1 + 2 * qParam (Lmax L) μ ℓ) ^ 2 * kappa μ ℓ * (τ : ℝ) * totalVariance σ /
            (μ ^ 2 * ((τ * R : ℕ) : ℝ) ^ 2) *
          (1 + 2 * (τ : ℝ) / Real.sqrt (kappa μ ℓ)) +
        32 * (1 + qParam (Lmax L) μ ℓ) * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ *
            Real.log ((τ * R : ℕ) : ℝ) /
          (μ ^ 3 * ((τ * R : ℕ) : ℝ) ^ 2) := by
  let q : ℝ := qParam (Lmax L) μ ℓ
  let κ : ℝ := kappa μ ℓ
  let K : ℝ := 2 * (1 + 2 * q) * κ
  let p₁ : ℕ := Nat.ceil K
  let T : ℝ := ((τ * R : ℕ) : ℝ)
  have hμ_pos : 0 < μ := hqsm.pos
  have hℓ_pos : 0 < ℓ := hsco.pos
  have hLnn : 0 ≤ Lmax L := lmax_nonneg L
  have htv_nn : 0 ≤ totalVariance σ := totalVariance_nonneg σ
  have hμℓ : μ ≤ ℓ := mu_le_ell_of_hasQSM_hasSCO hqsm hsco
  have hqnn : 0 ≤ q := qParam_nonneg hLnn
  have hκ1 : 1 ≤ κ := one_le_kappa hμ_pos hμℓ
  have hK2 : 2 ≤ K := by dsimp [K]; nlinarith
  have hp₁_pos : 1 ≤ p₁ := by
    have hge : (1 : ℝ) ≤ K := by linarith
    exact_mod_cast (show (1 : ℝ) ≤ (p₁ : ℝ) from hge.trans (Nat.le_ceil K))
  have hτ_pos : 0 < τ := Nat.lt_of_lt_of_le Nat.zero_lt_one hτ
  have hT_ge1 : 1 ≤ T := by
    have htr : 1 ≤ τ * R := Nat.mul_pos hτ hR
    dsimp [T]; exact_mod_cast htr
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  have hT_eq : T = (τ : ℝ) * (R : ℝ) := by dsimp [T]; push_cast; rfl
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT_ge1
  have hT2_pos : 0 < T ^ 2 := sq_pos_of_pos hT_pos
  suffices hscaled : T ^ 2 * (∫ ω, ‖pearlStoch gStoch γ τ x₀ (τ * R) ω - xStar‖ ^ 2 ∂P) ≤
      4 * (1 + 2 * q) ^ 2 * κ ^ 2 * (τ : ℝ) ^ 2 * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / Real.exp 1 +
        4 * (1 + q) * T * totalVariance σ / μ ^ 2 +
        4 * (1 + 2 * q) ^ 2 * κ * (τ : ℝ) * totalVariance σ / μ ^ 2 *
          (1 + 2 * (τ : ℝ) / Real.sqrt κ) +
        32 * (1 + q) * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ * Real.log T / μ ^ 3 by
    rw [← le_div_iff₀' hT2_pos] at hscaled
    refine hscaled.trans_eq ?_
    have hsqrtκ : Real.sqrt (kappa μ ℓ) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hκ1)).ne'
    have hTR_ne : ((τ * R : ℕ) : ℝ) ≠ 0 := hT_pos.ne'
    dsimp [q, κ, T]
    field_simp [hμ_pos.ne', (Real.exp_pos 1).ne', hTR_ne, hsqrtκ]
  rcases le_or_gt R p₁ with hR_le | hp₁_lt
  · have hm_lt : (R : ℝ) < K + 1 := by
      have hp₁_lt_real : (p₁ : ℝ) < K + 1 := Nat.ceil_lt_add_one (by linarith)
      have hR_le_real : (R : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hR_le
      linarith
    have hγ1 : ∀ k < τ * R, γ k = 1 / (ℓ * (τ : ℝ) * (1 + 2 * q)) := by
      intro k hk
      have hp_lt_R : k / τ < R := Nat.div_lt_of_lt_mul (mul_comm τ R ▸ hk)
      have hs_lt : k % τ < τ := Nat.mod_lt k hτ_pos
      have hk_eq : k = τ * (k / τ) + k % τ := (Nat.div_add_mod k τ).symm
      have hp_lt_K : ((k / τ : ℕ) : ℝ) < K := by
        have hlt_p1 : k / τ < p₁ := lt_of_lt_of_le hp_lt_R hR_le
        exact Nat.lt_ceil.mp hlt_p1
      have hkp := hγ (k / τ) hp_lt_R (k % τ) hs_lt
      dsimp [q, κ, K] at hp_lt_K
      rw [← hk_eq] at hkp
      simp only [hp_lt_K, ↓reduceIte] at hkp
      exact hkp
    have hp1 := pearlStoch_phase1_bound hcvx hsm hbv hqsm hsco γ hτ hx₀m hx₀lp hR hm_lt hγ1
    have hlast_nn :
        0 ≤ 32 * (1 + q) * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ * Real.log T / μ ^ 3 := by
      positivity
    have hrew_lin :
        4 * (1 + qParam (Lmax L) μ ℓ) * ((τ : ℝ) * (R : ℝ)) * totalVariance σ / μ ^ 2 =
          4 * (1 + qParam (Lmax L) μ ℓ) * (τ : ℝ) * (R : ℝ) * totalVariance σ / μ ^ 2 := by
      ring
    rw [Nat.cast_mul τ R] at hp1
    rw [hT_eq] at hlast_nn ⊢
    dsimp [q, κ, K] at hp1 hlast_nn ⊢
    linarith [hp1, hlast_nn, hrew_lin]
  · have hp₁_le_R : p₁ ≤ R := hp₁_lt.le
    have hp₁_lt_K : (p₁ : ℝ) < K + 1 := Nat.ceil_lt_add_one (by linarith)
    have hγ1 : ∀ k < τ * p₁, γ k = 1 / (ℓ * (τ : ℝ) * (1 + 2 * q)) := by
      intro k hk
      have hp_lt_p₁ : k / τ < p₁ := Nat.div_lt_of_lt_mul (mul_comm τ p₁ ▸ hk)
      have hp_lt_R : k / τ < R := lt_of_lt_of_le hp_lt_p₁ hp₁_le_R
      have hs_lt : k % τ < τ := Nat.mod_lt k hτ_pos
      have hk_eq : k = τ * (k / τ) + k % τ := (Nat.div_add_mod k τ).symm
      have hp_lt_K : ((k / τ : ℕ) : ℝ) < K := Nat.lt_ceil.mp hp_lt_p₁
      have hkp := hγ (k / τ) hp_lt_R (k % τ) hs_lt
      dsimp [q, κ, K] at hp_lt_K
      rw [← hk_eq] at hkp
      simp only [hp_lt_K, ↓reduceIte] at hkp
      exact hkp
    have hp1 := pearlStoch_phase1_bound hcvx hsm hbv hqsm hsco γ hτ hx₀m hx₀lp
      hp₁_pos hp₁_lt_K hγ1
    have hp₁_ge_K : K ≤ (p₁ : ℝ) := Nat.le_ceil K
    have hγ2 : ∀ p, p₁ ≤ p → p < R → ∀ s < τ,
        γ (τ * p + s) = (2 * (p : ℝ) + 1) / ((τ : ℝ) * μ * ((p : ℝ) + 1) ^ 2) := by
      intro p hp_ge hp_lt s hs
      have hp_ge_K : K ≤ (p : ℝ) := hp₁_ge_K.trans (by exact_mod_cast hp_ge)
      have hnot : ¬ (p : ℝ) < K := not_lt.mpr hp_ge_K
      have hkp := hγ p hp_lt s hs
      dsimp [q, κ, K] at hnot
      simp only [hnot, ↓reduceIte] at hkp
      exact hkp
    have hchain := pearlStoch_phase2_chain hcvx hsm hbv hqsm hsco γ hτ hx₀m hx₀lp
      p₁ R hp₁_ge_K hγ2 (R - p₁) (by omega)
    have hadd : p₁ + (R - p₁) = R := Nat.add_sub_cancel' hp₁_le_R
    rw [hadd] at hchain
    have hlog_sum := harmonic_ico_sum_le_log hp₁_pos hp₁_le_R
    have hlog_R_le_T : Real.log (R : ℝ) ≤ Real.log T := by
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
      have hR_le_T : (R : ℝ) ≤ T := by
        rw [hT_eq]
        exact le_mul_of_one_le_left hR_pos.le (by exact_mod_cast hτ)
      exact Real.log_le_log hR_pos hR_le_T
    have hlog_bound :
        32 * (1 + q) * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ / μ ^ 3 *
            ∑ p ∈ Finset.Ico p₁ R, (1 : ℝ) / ((p : ℝ) + 1) ≤
          32 * (1 + q) * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ * Real.log T / μ ^ 3 := by
      have hpref : 0 ≤ 32 * (1 + q) * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ / μ ^ 3 := by
        positivity
      have hmul := mul_le_mul_of_nonneg_left (hlog_sum.trans hlog_R_le_T) hpref
      exact hmul.trans_eq (by ring)
    have hlin_sum :
        4 * (1 + q) * (τ : ℝ) * (p₁ : ℝ) * totalVariance σ / μ ^ 2 +
            4 * (1 + q) * (τ : ℝ) * ((R - p₁ : ℕ) : ℝ) * totalVariance σ / μ ^ 2 =
          4 * (1 + q) * T * totalVariance σ / μ ^ 2 := by
      have hcast_sub : ((R - p₁ : ℕ) : ℝ) = (R : ℝ) - (p₁ : ℝ) := by
        rw [Nat.cast_sub hp₁_le_R]
      rw [hcast_sub, hT_eq]
      ring
    dsimp [q, κ, K, T] at hp1 hchain hlog_bound hlin_sum ⊢
    linarith [hp1, hchain, hlog_bound, hlin_sum]

end DiminishingTheorem

end Papers.arxiv_2501_08263

end
