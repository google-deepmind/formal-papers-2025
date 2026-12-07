module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Hu, Shamsulhaq Basir, Inanc Senocak,
   "Conditionally adaptive augmented Lagrangian method for physics-informed learning of forward
   and inverse problems", arXiv:2508.15695 (v2), https://arxiv.org/abs/2508.15695v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15695.Convergence

import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formal Counterexamples to Unsharpened CAPU Statements

Formal counterexamples on smooth equality-constrained optimization problems over `ℝ` documenting the
statement discrepancies in Lemma 1 and Theorem 1 from `arXiv:2508.15695v2` (`main.tex:1733-1780`).

## Main declarations

- **Counterexample problem components**: `erratumConstObj`, `erratumLinearConstraint`,
  `erratumZeroConstraint`.
- **Penalty boundedness counterexamples**:
  `erratum_lemma1_counterexamples`.
- **Multiplier convergence counterexample**:
  `erratum_theorem1_counterexample`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2508.15695v2`, Appendix C.2,
`main.tex:1733-1780`):
- Lemma 1 (`main.tex:1733-1741`): `erratum_lemma1_counterexamples`.
- Theorem 1 (`main.tex:1759-1780`): `erratum_theorem1_counterexample`.

## Formalization notes

See `Papers/arxiv_2508_15695/README.md` (`## Formalization Notes`) for detailed mathematical
explanations and repaired statements corresponding to Theorem 1 and Lemma 1.
-/

public section

namespace Papers.arxiv_2508_15695

open Filter Topology
open scoped BigOperators Real

section ErrataCounterexamples

/-- Constant objective `J(θ) = 1` used in the CAPU boundedness and convergence counterexamples. -/
def erratumConstObj : ℝ → ℝ := fun _ ↦ 1

/-- Linear single constraint `C_0(θ) = θ` used in the CAPU boundedness and convergence
counterexamples. -/
def erratumLinearConstraint : Fin 1 → ℝ → ℝ := fun _ θ ↦ θ

/-- Identically zero single constraint `C_0(θ) = 0` used for exact equality/lower-bound checks. -/
def erratumZeroConstraint : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0

/-- **Erratum 2 counterexamples** (Lemma 1 & strict bound
`\mu_i < \eta_i / \sqrt{\epsilon}` in Theorem 1):
1. With default CAPU hyperparameters (`ζ = 0.99`, `ω_t = 0.999`, `ε = 10^{-16}`), `η = 0.01`,
   constant positive constraint `C_0(θ) = 10^{-9}` (`\bar{v}_0^e < ε / 100 ≪ ε` for all `e`),
   the conditional trigger fires for all `e ≥ 1`, yet `capuMu ... e 0` converges to
   `0.01 / √(199/10000 * 10^{-18} + 10^{-16}) < 0.01 / √ε`.
2. Even with `C_0(θ) = 0`, at `η = 0.01` we get `capuMu ... 2 0 = η / √ε` (falsifying strict `<`),
   and with `η = 10^{-9} < √ε = 10^{-8}` we get `capuMu ... e 0 = 1 > η / √ε`. -/
theorem erratum_lemma1_counterexamples :
    (∃ (step : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ) (θ₀ : ℝ) (η : Fin 1 → ℝ),
      (∀ e : ℕ, 0 ≤ capuV erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η e 0 ∧
        capuV erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta capuDefaultOmegaT
          capuDefaultEps η e 0 < capuDefaultEps / 100) ∧
      (∀ e : ℕ, 1 ≤ e → capuTriggered erratumConstObj erratumLinearConstraint step θ₀
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e) ∧
      ∃ μLim : ℝ,
        Tendsto (fun e ↦ capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η e 0) atTop (𝓝 μLim) ∧
          μLim < η 0 / Real.sqrt capuDefaultEps) ∧
    (capuMu erratumConstObj erratumZeroConstraint (fun θ _ _ ↦ θ) 0 capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps (fun _ ↦ 1 / 100) 2 0 =
      (1 / 100 : ℝ) / Real.sqrt capuDefaultEps) ∧
    (∀ e : ℕ, (10 : ℝ) ^ (-9 : ℤ) / Real.sqrt capuDefaultEps <
      capuMu erratumConstObj erratumZeroConstraint (fun θ _ _ ↦ θ) 0 capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps (fun _ ↦ (10 : ℝ) ^ (-9 : ℤ)) e 0) := by
  have heps : (0 : ℝ) < capuDefaultEps := by rw [capuDefaultEps_def]; positivity
  have hζ0 : 0 ≤ capuDefaultZeta := by rw [capuDefaultZeta_def]; norm_num
  have hζ1 : capuDefaultZeta ≤ 1 := by rw [capuDefaultZeta_def]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · let c₀ : ℝ := (10 : ℝ) ^ (-9 : ℤ)
    let step : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ _ ↦ c₀
    let η : Fin 1 → ℝ := fun _ ↦ (1 / 100 : ℝ)
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
    have hθ : ∀ e : ℕ, capuTheta erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps η e = c₀ := by
      intro e
      cases e with
      | zero => rw [capuTheta_zero]
      | succ e => rw [capuTheta_succ]
    have hv_formula : ∀ e : ℕ,
        capuV erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta capuDefaultOmegaT
          capuDefaultEps η e 0 = (1 - capuDefaultZeta ^ e) * c₀ ^ 2 := by
      intro e
      rw [capuV_eq_emaSeq]
      exact emaSeq_const capuDefaultZeta c₀ (fun k _ ↦ by simp [erratumLinearConstraint, hθ k]) e
    have hv_bounds : ∀ e : ℕ,
        0 ≤ capuV erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η e 0 ∧
          capuV erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η e 0 < capuDefaultEps / 100 := by
      intro e
      rw [hv_formula]
      have hpow_le : capuDefaultZeta ^ e ≤ 1 := pow_le_one₀ hζ0 hζ1
      have hpow_pos : 0 < capuDefaultZeta ^ e :=
        pow_pos (by rw [capuDefaultZeta_def]; norm_num) e
      have hc2 : c₀ ^ 2 = capuDefaultEps / 100 := by
        dsimp only [c₀]
        rw [capuDefaultEps_def]
        norm_num
      refine ⟨mul_nonneg (sub_nonneg.mpr hpow_le) (sq_nonneg _), ?_⟩
      rw [hc2]
      have hlt : 1 - capuDefaultZeta ^ e < 1 := by linarith
      exact mul_lt_of_lt_one_left (by positivity) hlt
    have hmono_lam : Monotone (fun e ↦ capuLambda erratumConstObj erratumLinearConstraint step c₀
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e 0) := by
      refine monotone_nat_of_le_succ fun e ↦ ?_
      rw [capuLambda_succ]
      split_ifs
      · have hμ := capuMu_ge_one erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η e 0
        have hC : 0 ≤ erratumLinearConstraint 0 (capuTheta erratumConstObj
            erratumLinearConstraint step c₀ capuDefaultZeta capuDefaultOmegaT capuDefaultEps η
            (e + 1)) := by
          rw [erratumLinearConstraint, hθ]
          exact hc₀_pos.le
        nlinarith
      · exact le_rfl
    have hlam_ge1 : ∀ e : ℕ, 1 ≤ capuLambda erratumConstObj erratumLinearConstraint step c₀
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e 0 := fun e ↦
      (capuLambda_zero erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps η 0).symm ▸ hmono_lam (Nat.zero_le e)
    have htrig : ∀ e : ℕ, 1 ≤ e → capuTriggered erratumConstObj erratumLinearConstraint step c₀
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e := by
      intro e he
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
      rw [Nat.add_comm 1 k, capuTriggered_succ]
      have hL1_pos : 0 < heteroAugLagrangian erratumConstObj erratumLinearConstraint
          (capuTheta erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η (k + 1))
          (capuLambda erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η k)
          (capuMu erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η k) := by
        simp only [heteroAugLagrangian_def, Fin.sum_univ_one, erratumConstObj,
          erratumLinearConstraint, hθ]
        have hl : 0 ≤ capuLambda erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η k 0 * c₀ :=
          mul_nonneg (zero_le_one.trans (hlam_ge1 k)) hc₀_pos.le
        have hμ : 0 ≤ capuMu erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η k 0 * c₀ ^ 2 :=
          mul_nonneg (zero_le_one.trans (capuMu_ge_one erratumConstObj erratumLinearConstraint step
            c₀ capuDefaultZeta capuDefaultOmegaT capuDefaultEps η k 0)) (sq_nonneg c₀)
        exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos hl)
          (mul_nonneg (by norm_num) hμ)
      have hL_le : heteroAugLagrangian erratumConstObj erratumLinearConstraint
          (capuTheta erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η (k + 1))
          (capuLambda erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η k)
          (capuMu erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η k) ≤
          heteroAugLagrangian erratumConstObj erratumLinearConstraint
            (capuTheta erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
              capuDefaultOmegaT capuDefaultEps η (k + 2))
            (capuLambda erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
              capuDefaultOmegaT capuDefaultEps η (k + 1))
            (capuMu erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
              capuDefaultOmegaT capuDefaultEps η (k + 1)) := by
        simp only [heteroAugLagrangian_def, Fin.sum_univ_one, erratumConstObj,
          erratumLinearConstraint, hθ]
        have hlam_le := mul_le_mul_of_nonneg_right (hmono_lam (Nat.le_succ k)) hc₀_pos.le
        have hμ_le := mul_le_mul_of_nonneg_right
          (capuMu_monotone erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η 0 (Nat.le_succ k)) (sq_nonneg c₀)
        exact add_le_add (add_le_add le_rfl hlam_le) (mul_le_mul_of_nonneg_left hμ_le (by norm_num))
      have hω1 : capuDefaultOmegaT ≤ 1 := by rw [capuDefaultOmegaT_def]; norm_num
      exact ⟨hL1_pos, hω1.trans ((one_le_div hL1_pos).mpr hL_le)⟩
    have hv_mono : Monotone (fun e ↦ capuV erratumConstObj erratumLinearConstraint step c₀
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e 0) := by
      intro a b hab
      dsimp only
      rw [hv_formula a, hv_formula b]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hpow := pow_le_pow_of_le_one hζ0 hζ1 hab
      linarith
    have hμ2 : capuMu erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps η 2 0 =
        rmspropPenalty (η 0) (capuV erratumConstObj erratumLinearConstraint step c₀
          capuDefaultZeta capuDefaultOmegaT capuDefaultEps η 2 0) capuDefaultEps := by
      have hμ1 : capuMu erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η 1 0 = 1 := by
        rw [(capuIter_one_not_triggered erratumConstObj erratumLinearConstraint step c₀
          capuDefaultZeta capuDefaultOmegaT capuDefaultEps η).2]
      rw [capuMu_succ, ite_eq_left (htrig 1 le_rfl), hμ1]
      refine max_eq_right ?_
      have hv2_lt := (hv_bounds 2).2
      rw [rmspropPenalty_def]
      refine (one_le_div (Real.sqrt_pos.mpr (by linarith [(hv_bounds 2).1]))).mpr ?_
      have hden_le : capuV erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η 2 0 + capuDefaultEps ≤ (1 / 100 : ℝ) ^ 2 := by
        rw [capuDefaultEps_def] at hv2_lt ⊢
        linarith
      exact (Real.sqrt_le_sqrt hden_le).trans_eq (Real.sqrt_sq (by norm_num))
    have hμ_const : ∀ e : ℕ, 2 ≤ e →
        capuMu erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta capuDefaultOmegaT
          capuDefaultEps η e 0 =
        capuMu erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta capuDefaultOmegaT
          capuDefaultEps η 2 0 := by
      intro e he
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [← Nat.add_assoc, capuMu_succ]
        split_ifs
        · rw [ih (by omega), hμ2]
          refine max_eq_left ?_
          exact rmspropPenalty_antitoneOn (by dsimp [η]; norm_num) heps (hv_bounds 2).1
            (hv_bounds (2 + k + 1)).1 (hv_mono (by omega))
        · exact ih (by omega)
    refine ⟨step, c₀, η, hv_bounds, htrig,
      capuMu erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta capuDefaultOmegaT
        capuDefaultEps η 2 0,
      ?_, ?_⟩
    · exact tendsto_atTop_of_eventually_const fun e he ↦ hμ_const e he
    · rw [hμ2]
      have hv2_pos : 0 < capuV erratumConstObj erratumLinearConstraint step c₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η 2 0 := by
        rw [hv_formula 2, capuDefaultZeta_def]
        positivity
      simpa only [rmspropPenalty_def, zero_add] using
        rmspropPenalty_strictAntiOn (by dsimp only [η]; norm_num : (0 : ℝ) < η 0) heps le_rfl
          (hv_bounds 2).1 hv2_pos
  · have htrig1 : capuTriggered erratumConstObj erratumZeroConstraint (fun θ _ _ ↦ θ) 0
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps (fun _ ↦ 1 / 100) 1 := by
      rw [capuTriggered_succ]
      simp only [heteroAugLagrangian_def, erratumConstObj, erratumZeroConstraint, mul_zero,
        Finset.sum_const_zero, add_zero, capuDefaultOmegaT_def]
      norm_num
    have hv2 : capuV erratumConstObj erratumZeroConstraint (fun θ _ _ ↦ θ) 0 capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps (fun _ ↦ 1 / 100) 2 0 = 0 := by
      rw [capuV_eq_emaSeq]
      exact emaSeq_const capuDefaultZeta 0 (fun _ _ ↦ rfl) 2 |>.trans (by simp)
    have hμ1 : capuMu erratumConstObj erratumZeroConstraint (fun θ _ _ ↦ θ) 0 capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps (fun _ ↦ 1 / 100) 1 0 = 1 := by
      rw [(capuIter_one_not_triggered erratumConstObj erratumZeroConstraint (fun θ _ _ ↦ θ) 0
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps (fun _ ↦ 1 / 100)).2]
    rw [capuMu_succ, ite_eq_left htrig1, hμ1, hv2, rmspropPenalty_def, zero_add]
    refine max_eq_right ?_
    refine (one_le_div (Real.sqrt_pos.mpr heps)).mpr ?_
    have heps_le : capuDefaultEps ≤ (1 / 100 : ℝ) ^ 2 := by rw [capuDefaultEps_def]; norm_num
    exact (Real.sqrt_le_sqrt heps_le).trans_eq (Real.sqrt_sq (by norm_num))
  · intro e
    have hge1 := capuMu_ge_one erratumConstObj erratumZeroConstraint (fun θ _ _ ↦ θ) 0
      capuDefaultZeta capuDefaultOmegaT capuDefaultEps (fun _ ↦ (10 : ℝ) ^ (-9 : ℤ)) e 0
    have hlt1 : (10 : ℝ) ^ (-9 : ℤ) / Real.sqrt capuDefaultEps < 1 := by
      have hrt : Real.sqrt capuDefaultEps = (10 : ℝ) ^ (-8 : ℤ) := by
        rw [capuDefaultEps_def, show (10 : ℝ) ^ (-16 : ℤ) = ((10 : ℝ) ^ (-8 : ℤ)) ^ 2 by norm_num,
          Real.sqrt_sq (by positivity)]
      rw [hrt]
      norm_num
    exact hlt1.trans_le hge1

/-- **Statement discrepancy counterexample for CAPU multiplier convergence**:
on smooth `J(θ) = 1`, `C_0(θ) = θ` over `ℝ` with unique feasible point and global minimizer `0`,
default CAPU hyperparameters (`ζ = 0.99`, `ω_t = 0.999`, `ε = 10^{-16}`), recommended `η = 0.01`,
and primal trajectory `θ^e = 10^{-20} / (e + 1)` generated by `step θ _ _ = θ / (1 + 10^{20} θ)`:
- `0 < C_0(θ^e) ≤ 10^{-20} ≪ √ε = 10^{-8}` for all `e` and `C_0(θ^e) → 0`;
- the conditional trigger `L^e / L^{e-1} ≥ ω_t` fires at every epoch `e ≥ 1`;
- `capuMu ... e 0` remains bounded (`≤ 10^6`) and converges to `η_0 / √ε = 10^6`;
- the moving average satisfies `0 ≤ capuV ... e 0 ≤ 10^{-40} ≪ ε` for all `e`;
- strict primal descent `L(θ^{e+1}, λ^e; μ^e) < L(θ^e, λ^e; μ^e)` holds at every epoch `e`;
- yet `capuLambda ... e 0 → +∞`, so no finite limit exists. -/
theorem erratum_theorem1_counterexample :
    ∃ (step : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ) (θ₀ : ℝ) (η : Fin 1 → ℝ),
      (∀ e : ℕ, 0 < erratumLinearConstraint 0 (capuTheta erratumConstObj erratumLinearConstraint
          step θ₀ capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e) ∧
        erratumLinearConstraint 0 (capuTheta erratumConstObj erratumLinearConstraint step θ₀
          capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e) ≤ (10 : ℝ) ^ (-20 : ℤ)) ∧
      Tendsto (fun e ↦ erratumLinearConstraint 0 (capuTheta erratumConstObj
        erratumLinearConstraint step θ₀ capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e))
        atTop (𝓝 0) ∧
      (∀ e : ℕ, 1 ≤ e → capuTriggered erratumConstObj erratumLinearConstraint step θ₀
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e) ∧
      (∀ e : ℕ, capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps η e 0 ≤ (10 : ℝ) ^ (6 : ℕ)) ∧
      Tendsto (fun e ↦ capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps η e 0) atTop atTop ∧
      (¬ ∃ lamLim : ℝ, Tendsto (fun e ↦ capuLambda erratumConstObj erratumLinearConstraint step θ₀
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e 0) atTop (𝓝 lamLim)) ∧
      (∀ e : ℕ, 0 ≤ capuV erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η e 0 ∧
        capuV erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta capuDefaultOmegaT
          capuDefaultEps η e 0 ≤ (10 : ℝ) ^ (-40 : ℤ)) ∧
      Tendsto (fun e ↦ capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps η e 0) atTop (𝓝 ((10 : ℝ) ^ (6 : ℕ))) ∧
      (∀ e : ℕ,
        heteroAugLagrangian erratumConstObj erratumLinearConstraint
          (capuTheta erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η (e + 1))
          (capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η e)
          (capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η e) <
        heteroAugLagrangian erratumConstObj erratumLinearConstraint
          (capuTheta erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η e)
          (capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η e)
          (capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η e)) ∧
      ((eqConstrainedProgram erratumConstObj erratumLinearConstraint).IsFeasible 0 ∧
        ∀ θ : ℝ, (eqConstrainedProgram erratumConstObj erratumLinearConstraint).IsFeasible θ →
          θ = 0) := by
  let θ₀ : ℝ := (10 : ℝ) ^ (-20 : ℤ)
  let step : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
    fun θ _ _ ↦ θ / (1 + (10 : ℝ) ^ (20 : ℕ) * θ)
  let η : Fin 1 → ℝ := fun _ ↦ (1 / 100 : ℝ)
  have heps : (0 : ℝ) < capuDefaultEps := by rw [capuDefaultEps_def]; positivity
  have hζ0 : 0 ≤ capuDefaultZeta := by rw [capuDefaultZeta_def]; norm_num
  have hζ_lt : capuDefaultZeta < 1 := by rw [capuDefaultZeta_def]; norm_num
  have hζ1 : capuDefaultZeta ≤ 1 := hζ_lt.le
  have hθ : ∀ e : ℕ, capuTheta erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
      capuDefaultOmegaT capuDefaultEps η e = (10 : ℝ) ^ (-20 : ℤ) / ((e : ℝ) + 1) := by
    intro e
    induction e with
    | zero => simp [θ₀]
    | succ e ih =>
      rw [capuTheta_succ, ih]
      dsimp only [step]
      have hpos : (e : ℝ) + 1 ≠ 0 := by positivity
      have hden : 1 + (10 : ℝ) ^ (20 : ℕ) * ((10 : ℝ) ^ (-20 : ℤ) / ((e : ℝ) + 1)) =
          ((e : ℝ) + 2) / ((e : ℝ) + 1) := by
        have hpow : (10 : ℝ) ^ (20 : ℕ) * (10 : ℝ) ^ (-20 : ℤ) = 1 := by norm_num
        field_simp
        nlinarith [hpow]
      rw [hden]
      push_cast
      field_simp
      ring
  have hC_pos : ∀ e : ℕ, 0 < erratumLinearConstraint 0 (capuTheta erratumConstObj
      erratumLinearConstraint step θ₀ capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e) := by
    intro e
    rw [erratumLinearConstraint, hθ]
    positivity
  have hC_le : ∀ e : ℕ, erratumLinearConstraint 0 (capuTheta erratumConstObj
      erratumLinearConstraint step θ₀ capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e) ≤
      (10 : ℝ) ^ (-20 : ℤ) := by
    intro e
    rw [erratumLinearConstraint, hθ]
    exact div_le_self (by positivity) (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  have hC_zero : Tendsto (fun e ↦ erratumLinearConstraint 0 (capuTheta erratumConstObj
      erratumLinearConstraint step θ₀ capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e))
      atTop (𝓝 0) := by
    simp_rw [erratumLinearConstraint, hθ]
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrt : Real.sqrt capuDefaultEps = (10 : ℝ) ^ (-8 : ℤ) := by
    rw [capuDefaultEps_def, show (10 : ℝ) ^ (-16 : ℤ) = ((10 : ℝ) ^ (-8 : ℤ)) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  have hμ_le : ∀ e : ℕ, capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
      capuDefaultOmegaT capuDefaultEps η e 0 ≤ (10 : ℝ) ^ (6 : ℕ) := by
    intro e
    induction e with
    | zero =>
      rw [capuMu_zero]
      norm_num
    | succ e ih =>
      rw [capuMu_succ]
      split_ifs
      · refine max_le ih ?_
        have hv : 0 ≤ capuV erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η (e + 1) 0 := by
          rw [capuV_eq_emaSeq]
          exact emaSeq_nonneg hζ0 hζ1 le_rfl _ _
        have hrms := rmspropPenalty_le_div_sqrt (by dsimp [η]; norm_num : 0 ≤ η 0) hv heps
        have hval : η 0 / Real.sqrt capuDefaultEps = (10 : ℝ) ^ (6 : ℕ) := by
          rw [hrt]; dsimp [η]; norm_num
        exact hrms.trans_eq hval
      · exact ih
  have hlam_bounds : ∀ e : ℕ,
      1 ≤ capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η e 0 ∧
        capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η e 0 ≤ 1 + (e : ℝ) * (10 : ℝ) ^ (-14 : ℤ) := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [capuLambda_succ]
      split_ifs
      · have hμ0 : 0 ≤ capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η e 0 := by
          linarith [capuMu_ge_one erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η e 0]
        have hstep_nonneg := mul_nonneg hμ0 (hC_pos (e + 1)).le
        have hstep_le : capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η e 0 *
            erratumLinearConstraint 0 (capuTheta erratumConstObj erratumLinearConstraint step θ₀
              capuDefaultZeta capuDefaultOmegaT capuDefaultEps η (e + 1)) ≤
            (10 : ℝ) ^ (-14 : ℤ) := by
          calc
            capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
                capuDefaultOmegaT capuDefaultEps η e 0 *
                erratumLinearConstraint 0 (capuTheta erratumConstObj erratumLinearConstraint step θ₀
                  capuDefaultZeta capuDefaultOmegaT capuDefaultEps η (e + 1))
              ≤ (10 : ℝ) ^ (6 : ℕ) * (10 : ℝ) ^ (-20 : ℤ) :=
                  mul_le_mul (hμ_le e) (hC_le (e + 1)) (hC_pos (e + 1)).le (by positivity)
            _ = (10 : ℝ) ^ (-14 : ℤ) := by norm_num
        refine ⟨by linarith [ih.1], ?_⟩
        push_cast
        linarith [ih.2]
      · refine ⟨ih.1, ?_⟩
        push_cast
        linarith [ih.2, (show (0 : ℝ) ≤ (10 : ℝ) ^ (-14 : ℤ) by positivity)]
  have hL_bounds : ∀ e : ℕ,
      1 ≤ heteroAugLagrangian erratumConstObj erratumLinearConstraint
          (capuTheta erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η (e + 1))
          (capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η e)
          (capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η e) ∧
        heteroAugLagrangian erratumConstObj erratumLinearConstraint
          (capuTheta erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η (e + 1))
          (capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η e)
          (capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η e) ≤ 1 + (10 : ℝ) ^ (-10 : ℤ) := by
    intro e
    simp only [heteroAugLagrangian_def, Fin.sum_univ_one, erratumConstObj]
    have hl1 := (hlam_bounds e).1
    have hl2 := (hlam_bounds e).2
    have hμ0 : 0 ≤ capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps η e 0 := by
      linarith [capuMu_ge_one erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps η e 0]
    have hc1 := hC_pos (e + 1)
    have hprod_le : capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps η e 0 *
        erratumLinearConstraint 0 (capuTheta erratumConstObj erratumLinearConstraint step θ₀
          capuDefaultZeta capuDefaultOmegaT capuDefaultEps η (e + 1)) ≤
        (10 : ℝ) ^ (-20 : ℤ) + (10 : ℝ) ^ (-34 : ℤ) := by
      have h1 : capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η e 0 *
          erratumLinearConstraint 0 (capuTheta erratumConstObj erratumLinearConstraint step θ₀
            capuDefaultZeta capuDefaultOmegaT capuDefaultEps η (e + 1)) ≤
          (1 + (e : ℝ) * (10 : ℝ) ^ (-14 : ℤ)) * ((10 : ℝ) ^ (-20 : ℤ) / ((e : ℝ) + 2)) := by
        rw [erratumLinearConstraint, hθ]
        push_cast
        have hpos_div : 0 ≤ (10 : ℝ) ^ (-20 : ℤ) / ((e : ℝ) + 1 + 1) := by positivity
        simpa [add_assoc, one_add_one_eq_two] using mul_le_mul_of_nonneg_right hl2 hpos_div
      have hfrac : (e : ℝ) / ((e : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hdiv1 : (10 : ℝ) ^ (-20 : ℤ) / ((e : ℝ) + 2) ≤ (10 : ℝ) ^ (-20 : ℤ) :=
        div_le_self (by positivity) (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
      calc
        capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η e 0 *
            erratumLinearConstraint 0 (capuTheta erratumConstObj erratumLinearConstraint step θ₀
              capuDefaultZeta capuDefaultOmegaT capuDefaultEps η (e + 1))
          ≤ (1 + (e : ℝ) * (10 : ℝ) ^ (-14 : ℤ)) * ((10 : ℝ) ^ (-20 : ℤ) / ((e : ℝ) + 2)) := h1
        _ = (10 : ℝ) ^ (-20 : ℤ) / ((e : ℝ) + 2) +
              ((10 : ℝ) ^ (-14 : ℤ) * (10 : ℝ) ^ (-20 : ℤ)) * ((e : ℝ) / ((e : ℝ) + 2)) := by
            ring
        _ = (10 : ℝ) ^ (-20 : ℤ) / ((e : ℝ) + 2) +
              (10 : ℝ) ^ (-34 : ℤ) * ((e : ℝ) / ((e : ℝ) + 2)) := by
            rw [show (10 : ℝ) ^ (-14 : ℤ) * (10 : ℝ) ^ (-20 : ℤ) = (10 : ℝ) ^ (-34 : ℤ) by
              norm_num]
        _ ≤ (10 : ℝ) ^ (-20 : ℤ) + (10 : ℝ) ^ (-34 : ℤ) * 1 :=
            add_le_add hdiv1 (mul_le_mul_of_nonneg_left hfrac (by positivity))
        _ = (10 : ℝ) ^ (-20 : ℤ) + (10 : ℝ) ^ (-34 : ℤ) := by rw [mul_one]
    have hpen_le : (1 / 2 : ℝ) *
        (capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta capuDefaultOmegaT
          capuDefaultEps η e 0 *
          erratumLinearConstraint 0 (capuTheta erratumConstObj erratumLinearConstraint step θ₀
            capuDefaultZeta capuDefaultOmegaT capuDefaultEps η (e + 1)) ^ 2) ≤
        (10 : ℝ) ^ (-34 : ℤ) := by
      have hsq_le : erratumLinearConstraint 0 (capuTheta erratumConstObj erratumLinearConstraint
          step θ₀ capuDefaultZeta capuDefaultOmegaT capuDefaultEps η (e + 1)) ^ 2 ≤
          ((10 : ℝ) ^ (-20 : ℤ)) ^ 2 :=
        pow_le_pow_left₀ hc1.le (hC_le (e + 1)) 2
      have hmul := mul_le_mul (hμ_le e) hsq_le (sq_nonneg _) (by positivity)
      calc
        (1 / 2 : ℝ) *
            (capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
              capuDefaultOmegaT capuDefaultEps η e 0 *
              erratumLinearConstraint 0 (capuTheta erratumConstObj erratumLinearConstraint step θ₀
                capuDefaultZeta capuDefaultOmegaT capuDefaultEps η (e + 1)) ^ 2)
          ≤ (1 / 2 : ℝ) * ((10 : ℝ) ^ (6 : ℕ) * ((10 : ℝ) ^ (-20 : ℤ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ ≤ (10 : ℝ) ^ (-34 : ℤ) := by norm_num
    refine ⟨?_, ?_⟩
    · have hlin_nonneg : 0 ≤ capuLambda erratumConstObj erratumLinearConstraint step θ₀
          capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e 0 *
          erratumLinearConstraint 0 (capuTheta erratumConstObj erratumLinearConstraint step θ₀
            capuDefaultZeta capuDefaultOmegaT capuDefaultEps η (e + 1)) :=
        mul_nonneg (zero_le_one.trans hl1) hc1.le
      have hquad_nonneg : 0 ≤ (1 / 2 : ℝ) * (capuMu erratumConstObj erratumLinearConstraint step
          θ₀ capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e 0 *
          erratumLinearConstraint 0 (capuTheta erratumConstObj erratumLinearConstraint step θ₀
            capuDefaultZeta capuDefaultOmegaT capuDefaultEps η (e + 1)) ^ 2) :=
        mul_nonneg (by norm_num) (mul_nonneg hμ0 (sq_nonneg _))
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hlin_nonneg) hquad_nonneg
    · calc
        1 +
            capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
              capuDefaultOmegaT capuDefaultEps η e 0 *
              erratumLinearConstraint 0 (capuTheta erratumConstObj erratumLinearConstraint step θ₀
                capuDefaultZeta capuDefaultOmegaT capuDefaultEps η (e + 1)) +
            (1 / 2 : ℝ) *
              (capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
                capuDefaultOmegaT capuDefaultEps η e 0 *
                erratumLinearConstraint 0 (capuTheta erratumConstObj erratumLinearConstraint step
                  θ₀ capuDefaultZeta capuDefaultOmegaT capuDefaultEps η (e + 1)) ^ 2)
          = 1 + (capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
              capuDefaultOmegaT capuDefaultEps η e 0 *
              erratumLinearConstraint 0 (capuTheta erratumConstObj erratumLinearConstraint step θ₀
                capuDefaultZeta capuDefaultOmegaT capuDefaultEps η (e + 1)) +
              (1 / 2 : ℝ) *
                (capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
                  capuDefaultOmegaT capuDefaultEps η e 0 *
                  erratumLinearConstraint 0 (capuTheta erratumConstObj erratumLinearConstraint step
                    θ₀ capuDefaultZeta capuDefaultOmegaT capuDefaultEps η (e + 1)) ^ 2)) :=
            add_assoc _ _ _
        _ ≤ 1 + ((10 : ℝ) ^ (-20 : ℤ) + (10 : ℝ) ^ (-34 : ℤ) + (10 : ℝ) ^ (-34 : ℤ)) :=
            add_le_add le_rfl (add_le_add hprod_le hpen_le)
        _ ≤ 1 + (10 : ℝ) ^ (-10 : ℤ) := add_le_add le_rfl (by norm_num)
  have htrig : ∀ e : ℕ, 1 ≤ e → capuTriggered erratumConstObj erratumLinearConstraint step θ₀
      capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e := by
    intro e he
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
    rw [Nat.add_comm 1 k, capuTriggered_succ]
    have hk_low := (hL_bounds (k + 1)).1
    have hk_up := (hL_bounds k).2
    have hden_pos : 0 < heteroAugLagrangian erratumConstObj erratumLinearConstraint
        (capuTheta erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η (k + 1))
        (capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η k)
        (capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η k) := by
      linarith [(hL_bounds k).1]
    have hω_le : capuDefaultOmegaT ≤ 1 / (1 + (10 : ℝ) ^ (-10 : ℤ)) := by
      rw [capuDefaultOmegaT_def]; norm_num
    exact ⟨hden_pos, hω_le.trans ((div_le_div_iff₀ (by positivity) hden_pos).mpr (by nlinarith))⟩
  have hv_bounds : ∀ e : ℕ,
      0 ≤ capuV erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η e 0 ∧
        capuV erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η e 0 ≤ (10 : ℝ) ^ (-40 : ℤ) := by
    intro e
    rw [capuV_eq_emaSeq]
    refine ⟨emaSeq_nonneg hζ0 hζ1 le_rfl _ e, ?_⟩
    exact emaSeq_le hζ0 hζ1 (by positivity) _ (fun k _ ↦ by
      rw [erratumLinearConstraint, hθ]
      have hk1 : (10 : ℝ) ^ (-20 : ℤ) / ((k : ℝ) + 1) ≤ (10 : ℝ) ^ (-20 : ℤ) :=
        div_le_self (by positivity) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      have hsq : ((10 : ℝ) ^ (-20 : ℤ) / ((k : ℝ) + 1)) ^ 2 ≤ ((10 : ℝ) ^ (-20 : ℤ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hk1 2
      simpa only [show ((10 : ℝ) ^ (-20 : ℤ)) ^ 2 = (10 : ℝ) ^ (-40 : ℤ) by norm_num] using hsq) e
  have hμ2_ge : (5 : ℝ) * (10 : ℝ) ^ (5 : ℕ) ≤
      capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta capuDefaultOmegaT
        capuDefaultEps η 2 0 := by
    rw [capuMu_succ]
    split_ifs with h
    · rw [rmspropPenalty_def]
      refine le_max_of_le_right ?_
      have hden_le :
          Real.sqrt (capuV erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η 2 0 + capuDefaultEps) ≤ 2 * (10 : ℝ) ^ (-8 : ℤ) := by
        have hsum_le : capuV erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η 2 0 + capuDefaultEps ≤
            (2 * (10 : ℝ) ^ (-8 : ℤ)) ^ 2 := by
          calc
            capuV erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
                capuDefaultOmegaT capuDefaultEps η 2 0 + capuDefaultEps
              ≤ (10 : ℝ) ^ (-40 : ℤ) + (10 : ℝ) ^ (-16 : ℤ) := by
                  rw [← capuDefaultEps_def]
                  exact add_le_add (hv_bounds 2).2 le_rfl
            _ ≤ (2 * (10 : ℝ) ^ (-8 : ℤ)) ^ 2 := by norm_num
        exact (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (by positivity))
      have hden_pos : 0 < Real.sqrt (capuV erratumConstObj erratumLinearConstraint step θ₀
          capuDefaultZeta capuDefaultOmegaT capuDefaultEps η 2 0 + capuDefaultEps) :=
        Real.sqrt_pos.mpr (by linarith [(hv_bounds 2).1])
      have hquot : (1 / 100 : ℝ) / (2 * (10 : ℝ) ^ (-8 : ℤ)) ≤
          (1 / 100 : ℝ) / Real.sqrt (capuV erratumConstObj erratumLinearConstraint step θ₀
            capuDefaultZeta capuDefaultOmegaT capuDefaultEps η 2 0 + capuDefaultEps) :=
        div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
      have hval : (5 : ℝ) * (10 : ℝ) ^ (5 : ℕ) = (1 / 100 : ℝ) / (2 * (10 : ℝ) ^ (-8 : ℤ)) := by
        norm_num
      rw [hval]
      exact hquot
    · exact absurd (htrig 1 le_rfl) h
  have hstep_lower : ∀ k : ℕ,
      (5 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) * (1 / ((k + 3 : ℕ) + 1 : ℝ)) ≤
      capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta capuDefaultOmegaT
        capuDefaultEps η (k + 3) 0 -
      capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta capuDefaultOmegaT
        capuDefaultEps η (k + 2) 0 := by
    intro k
    rw [capuLambda_succ]
    split_ifs with h
    swap
    · exact absurd (htrig (k + 2) (by omega)) h
    rw [add_sub_cancel_left, erratumLinearConstraint, hθ]
    have hμ_ge : (5 : ℝ) * (10 : ℝ) ^ (5 : ℕ) ≤
        capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta capuDefaultOmegaT
          capuDefaultEps η (k + 2) 0 :=
      hμ2_ge.trans (capuMu_monotone erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps η 0 (by omega))
    have hc_pos : 0 ≤ (10 : ℝ) ^ (-20 : ℤ) / (((k + 3 : ℕ) : ℝ) + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hμ_ge hc_pos
    have hpow : (5 : ℝ) * (10 : ℝ) ^ (5 : ℕ) *
          ((10 : ℝ) ^ (-20 : ℤ) / (((k + 3 : ℕ) : ℝ) + 1)) =
        (5 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) * (1 / ((k + 3 : ℕ) + 1 : ℝ)) := by
      have hnum : (5 : ℝ) * (10 : ℝ) ^ (5 : ℕ) * (10 : ℝ) ^ (-20 : ℤ) =
          (5 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) := by norm_num
      push_cast
      rw [mul_div_assoc', mul_one_div, hnum]
    exact hpow ▸ hmul
  have hsum_lower : ∀ n : ℕ,
      capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta capuDefaultOmegaT
          capuDefaultEps η 2 0 +
        (5 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) *
          ∑ k ∈ Finset.range n, (1 / ((k + 3 : ℕ) + 1 : ℝ)) ≤
        capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta capuDefaultOmegaT
          capuDefaultEps η (n + 2) 0 := by
    intro n
    have htel := Finset.sum_range_sub
      (fun j ↦ capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps η (j + 2) 0) n
    have hsum : ∑ k ∈ Finset.range n,
        ((5 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) * (1 / ((k + 3 : ℕ) + 1 : ℝ))) ≤
        ∑ k ∈ Finset.range n,
          (capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η (k + 3) 0 -
           capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η (k + 2) 0) :=
      Finset.sum_le_sum fun k _ ↦ hstep_lower k
    rw [← Finset.mul_sum] at hsum
    have htel' : ∑ k ∈ Finset.range n,
        (capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η (k + 3) 0 -
         capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η (k + 2) 0) =
        capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η (n + 2) 0 -
        capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η 2 0 := by
      simpa only [Nat.add_assoc, Nat.zero_add] using htel
    exact (add_le_add le_rfl (hsum.trans_eq htel')).trans_eq (add_sub_cancel _ _)
  have hharmonic_tail :
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (1 / ((k + 3 : ℕ) + 1 : ℝ))) atTop atTop := by
    have hshift : Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 3), (1 / (i + 1) : ℝ)) atTop atTop :=
      Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 3)
    have hsub : Tendsto
        (fun n ↦ (∑ i ∈ Finset.range (n + 3), (1 / (i + 1) : ℝ)) -
          ∑ i ∈ Finset.range 3, (1 / (i + 1) : ℝ)) atTop atTop :=
      hshift.atTop_add tendsto_const_nhds
    have heq : ∀ n : ℕ,
        (∑ i ∈ Finset.range (n + 3), (1 / (i + 1) : ℝ)) -
          ∑ i ∈ Finset.range 3, (1 / (i + 1) : ℝ) =
          ∑ k ∈ Finset.range n, (1 / ((k + 3 : ℕ) + 1 : ℝ)) := by
      intro n
      rw [Nat.add_comm n 3, Finset.sum_range_add (fun i : ℕ ↦ (1 / (i + 1) : ℝ)) 3 n,
        add_sub_cancel_left]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_comm 3 k]
    simpa only [heq] using hsub
  have hlam_shift_top : Tendsto
      (fun n ↦ capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps η (n + 2) 0) atTop atTop := by
    have hlb : Tendsto
        (fun n ↦ capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
            capuDefaultOmegaT capuDefaultEps η 2 0 +
          (5 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) *
            ∑ k ∈ Finset.range n, (1 / ((k + 3 : ℕ) + 1 : ℝ))) atTop atTop :=
      tendsto_const_nhds.add_atTop
        (Tendsto.const_mul_atTop (by norm_num) hharmonic_tail)
    exact tendsto_atTop_mono hsum_lower hlb
  have hlam_top : Tendsto
      (fun e ↦ capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps η e 0) atTop atTop :=
    (tendsto_add_atTop_iff_nat 2).mp hlam_shift_top
  have hlam_not_conv : ¬ ∃ lamLim : ℝ,
      Tendsto (fun e ↦ capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps η e 0) atTop (𝓝 lamLim) := by
    rintro ⟨lamLim, hlim⟩
    exact not_tendsto_atTop_of_tendsto_nhds hlim hlam_top
  have hμ_tend : Tendsto
      (fun e ↦ capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps η e 0) atTop (𝓝 ((10 : ℝ) ^ (6 : ℕ))) := by
    have hη_ge : Real.sqrt capuDefaultEps ≤ η 0 := by rw [hrt]; dsimp [η]; norm_num
    have hraw := tendsto_capuMu_of_tendsto_zero erratumConstObj erratumLinearConstraint step θ₀
      hζ0 hζ_lt heps hη_ge hC_zero
      (fun N ↦ ⟨max N 1, le_max_left _ _, htrig _ (le_max_right _ _)⟩)
    have hval : η 0 / Real.sqrt capuDefaultEps = (10 : ℝ) ^ (6 : ℕ) := by
      rw [hrt]; dsimp [η]; norm_num
    rwa [hval] at hraw
  have hL_descent : ∀ e : ℕ,
      heteroAugLagrangian erratumConstObj erratumLinearConstraint
        (capuTheta erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η (e + 1))
        (capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η e)
        (capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η e) <
      heteroAugLagrangian erratumConstObj erratumLinearConstraint
        (capuTheta erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η e)
        (capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η e)
        (capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η e) := by
    intro e
    simp only [heteroAugLagrangian_def, Fin.sum_univ_one, erratumConstObj, erratumLinearConstraint,
      hθ]
    have hθ_pos : (0 : ℝ) < (10 : ℝ) ^ (-20 : ℤ) / (((e + 1 : ℕ) : ℝ) + 1) := by positivity
    have hθ_lt : (10 : ℝ) ^ (-20 : ℤ) / (((e + 1 : ℕ) : ℝ) + 1) <
        (10 : ℝ) ^ (-20 : ℤ) / ((e : ℝ) + 1) := by
      push_cast
      exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
    have hlam_pos : 0 < capuLambda erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps η e 0 :=
      lt_of_lt_of_le zero_lt_one (hlam_bounds e).1
    have hμ_pos : 0 < capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
        capuDefaultOmegaT capuDefaultEps η e 0 :=
      lt_of_lt_of_le zero_lt_one (capuMu_ge_one erratumConstObj erratumLinearConstraint step θ₀
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e 0)
    have hlin_lt := mul_lt_mul_of_pos_left hθ_lt hlam_pos
    have hsq_lt : ((10 : ℝ) ^ (-20 : ℤ) / (((e + 1 : ℕ) : ℝ) + 1)) ^ 2 <
        ((10 : ℝ) ^ (-20 : ℤ) / ((e : ℝ) + 1)) ^ 2 :=
      pow_lt_pow_left₀ hθ_lt hθ_pos.le (by decide : 2 ≠ 0)
    have hquad_lt : (1 / 2 : ℝ) * (capuMu erratumConstObj erratumLinearConstraint step θ₀
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps η e 0 *
        ((10 : ℝ) ^ (-20 : ℤ) / (((e + 1 : ℕ) : ℝ) + 1)) ^ 2) <
        (1 / 2 : ℝ) * (capuMu erratumConstObj erratumLinearConstraint step θ₀ capuDefaultZeta
          capuDefaultOmegaT capuDefaultEps η e 0 *
          ((10 : ℝ) ^ (-20 : ℤ) / ((e : ℝ) + 1)) ^ 2) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsq_lt hμ_pos) (by norm_num)
    linarith
  have hfeas_uniq :
      (eqConstrainedProgram erratumConstObj erratumLinearConstraint).IsFeasible 0 ∧
        ∀ θ : ℝ, (eqConstrainedProgram erratumConstObj erratumLinearConstraint).IsFeasible θ →
          θ = 0 := by
    refine ⟨?_, ?_⟩
    · rw [isFeasible_eqConstrainedProgram_iff]
      intro _
      rfl
    · intro θ hθ_feas
      exact (isFeasible_eqConstrainedProgram_iff _ _ _).mp hθ_feas 0
  exact ⟨step, θ₀, η, fun e ↦ ⟨hC_pos e, hC_le e⟩, hC_zero, htrig, hμ_le, hlam_top,
    hlam_not_conv, hv_bounds, hμ_tend, hL_descent, hfeas_uniq⟩

end ErrataCounterexamples

end Papers.arxiv_2508_15695
