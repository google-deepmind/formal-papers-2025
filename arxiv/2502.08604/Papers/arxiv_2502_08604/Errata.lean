module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Ohlmann, "Scattering of Rational
   Solutions to the Half-Wave Maps Equation", arXiv:2502.08604,
   https://arxiv.org/abs/2502.08604v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08604.Defs
public import Papers.arxiv_2502_08604.SobolevBridges
public import Papers.arxiv_2502_08604.SobolevScattering
public import Papers.arxiv_2502_08604.ScatteringConditions
public import Papers.arxiv_2502_08604.LocalCondition
public import Papers.arxiv_2502_08604.Creation
public import Papers.arxiv_2502_08604.ScatteringMap

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source-Claim Counterexamples for `arXiv:2502.08604`

Explicit genuine-carrier counterexamples under standard Lean axioms showing why six literal
formulations in `arXiv:2502.08604` require the repaired hypotheses proved in the main modules:
1. `errata_creationForN_unit_speed`: `thm:creationForN` (`Final.tex:303–316`) requires `|ω j| < 1`.
2. `errata_corollary_localAlpha_needs_sameOrder`: Corollary (`Final.tex:953–979`) of
   `Proposition \ref{scattering}` requires `SameOrderAsSpeeds` for immediate monotone separation.
3. `errata_C2_not_imp_C1`: Equivalence Lemma (`Final.tex:419–447`) requires distinct speeds.
4. `errata_scatteringMap_boxed_sign`: Boxed asymptotic spin formulas (`Final.tex:1815, 1820`)
   have a `+` sign (`asymptoticSpinMat`), not a `-` sign.
5. `errata_isolated_unbounded_im`: Lemma `isolated` (`Final.tex:2792–2811`) requires bounded pole
   imaginary parts `∃ M, ∀ p, (z p k₀).im ≤ M`.
6a. `errata_sobolevToZero_unbounded_im`: Appendix C Theorem (`Final.tex:2934–2947`) fails when an
   eigenvalue of `L₀` has positive imaginary part (poles drift to `+∞ * I`).
6b. `errata_sobolevToZero_colliding_poles`: Appendix C Theorem (`Final.tex:2934–2947`) fails even
   with Hermitian real-spectrum `L₀`, unitary `U`, constant `(x t j).im = 1`, and distinct poles,
   when two poles collide asymptotically with cancelling spins.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08604

open scoped Matrix ComplexConjugate Topology
open Finset Filter

/-! ### 1. Creation Theorem Requires Sub-Unit Target Speeds (`Final.tex:303–316`) -/

/-- Counterexample showing `thm:creationForN` (`Final.tex:303–316`, `arXiv:2502.08604v2`) fails
without the sub-unit target speed bound `∀ j, |ω j| < 1` (repaired in `theorem_creationForN`). -/
theorem errata_creationForN_unit_speed :
    let ω : Fin 1 → ℝ := fun _ ↦ 2
    let ε : ℝ := 1 / 2
    Function.Injective ω ∧ 0 < ε ∧
      ¬ ∃ (m₀ : Fin 3 → ℝ) (s : ℝ → Fin 1 → Fin 3 → ℂ) (x : ℝ → Fin 1 → ℂ),
        IsRationalHWMSolutionNonneg 1 m₀ s x ∧
          ∀ t ≥ 0, ∀ j, ‖poleVelocity m₀ (s t) (x t) j - (ω j : ℂ)‖ ≤ ε := by
  intro ω ε
  refine ⟨fun a b _ ↦ Subsingleton.elim a b, by norm_num, ?_⟩
  rintro ⟨m₀, s, x, hsol, hv⟩
  have hcons0 := hsol.constraints 0 (Set.mem_Ici.mpr le_rfl)
  have hsne0 := hsol.spin_ne_zero 0 (Set.mem_Ici.mpr le_rfl) 0
  have hlt1 := (singleSoliton_poleVelocity_real_and_lt_one hcons0 hsne0).2
  have hle : |(poleVelocity m₀ (s 0) (x 0) 0).re - 2| ≤ 1 / 2 := by
    have h := (Complex.abs_re_le_norm (poleVelocity m₀ (s 0) (x 0) 0 - (ω 0 : ℂ))).trans
      (hv 0 le_rfl 0)
    simpa only [ω, ε, Complex.sub_re, Complex.ofReal_re] using h
  rw [abs_lt] at hlt1
  rw [abs_le] at hle
  linarith

/-! ### 2. Local Condition Corollary Requires `SameOrderAsSpeeds` (`Final.tex:953–979`) -/

private def errataAlphaM0 : Fin 3 → ℝ := ![0, 0, 1]

private def errataAlphaS0 : Fin 2 → Fin 3 → ℂ :=
  ![![((30027 / 50125 : ℝ) : ℂ) + ((8373 / 1002500 : ℝ) : ℂ) * Complex.I,
      ((30027 / 1253125 : ℝ) : ℂ) - ((120108 / 250625 : ℝ) : ℂ) * Complex.I,
      ((90081 / 5012500 : ℝ) : ℂ) + ((90369 / 250625 : ℝ) : ℂ) * Complex.I],
    ![((30123 / 50125 : ℝ) : ℂ) + ((30027 / 1002500 : ℝ) : ℂ) * Complex.I,
      ((-30027 / 1253125 : ℝ) : ℂ) + ((120492 / 250625 : ℝ) : ℂ) * Complex.I,
      ((-90081 / 5012500 : ℝ) : ℂ) + ((90369 / 250625 : ℝ) : ℂ) * Complex.I]]

private def errataAlphaX0 : Fin 2 → ℂ := ![-20 + Complex.I, 20 + Complex.I]

private lemma errataAlphaS0_ne_zero : ∀ j : Fin 2, errataAlphaS0 j ≠ 0 :=
  Fin.forall_fin_two.mpr
    ⟨fun h ↦ by
      have h0 := congr_arg Complex.re (congr_fun h 0)
      simp only [errataAlphaS0, Matrix.cons_val_zero, Pi.zero_apply, Complex.zero_re,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im] at h0
      norm_num at h0,
     fun h ↦ by
      have h0 := congr_arg Complex.re (congr_fun h 0)
      simp only [errataAlphaS0, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply,
        Complex.zero_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] at h0
      norm_num at h0⟩

private lemma errataAlphaS0_dot_self :
    ∀ j : Fin 2, dotProduct (errataAlphaS0 j) (errataAlphaS0 j) = 0 :=
  Fin.forall_fin_two.mpr
    ⟨by
      simp only [errataAlphaS0, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      apply Complex.ext <;>
        (simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; norm_num),
     by
      simp only [errataAlphaS0, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      apply Complex.ext <;>
        (simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im]; norm_num)⟩

private lemma errataAlphaS0_dot_field : ∀ j : Fin 2,
    dotProduct (errataAlphaS0 j)
      (spinFieldAt errataAlphaM0 errataAlphaS0 errataAlphaX0 j) = 0 := by
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have herase : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
    simp only [spinFieldAt_def, errataAlphaM0, errataAlphaS0, errataAlphaX0, herase,
      sum_singleton, Fin.sum_univ_two, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, vecReal_apply, vecConj_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    apply Complex.ext
    · simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.neg_re,
        Complex.mul_re, Complex.inv_re, Complex.add_im, Complex.sub_im, Complex.neg_im,
        Complex.mul_im, Complex.inv_im, Complex.normSq_apply, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
      norm_num
    · simp only [Complex.zero_im, Complex.add_re, Complex.sub_re, Complex.neg_re,
        Complex.mul_re, Complex.inv_re, Complex.add_im, Complex.sub_im, Complex.neg_im,
        Complex.mul_im, Complex.inv_im, Complex.normSq_apply, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
      norm_num
  · have herase : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
    simp only [spinFieldAt_def, errataAlphaM0, errataAlphaS0, errataAlphaX0, herase,
      sum_singleton, Fin.sum_univ_two, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, vecReal_apply, vecConj_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    apply Complex.ext
    · simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.neg_re,
        Complex.mul_re, Complex.inv_re, Complex.add_im, Complex.sub_im, Complex.neg_im,
        Complex.mul_im, Complex.inv_im, Complex.normSq_apply, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
      norm_num
    · simp only [Complex.zero_im, Complex.add_re, Complex.sub_re, Complex.neg_re,
        Complex.mul_re, Complex.inv_re, Complex.add_im, Complex.sub_im, Complex.neg_im,
        Complex.mul_im, Complex.inv_im, Complex.normSq_apply, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
      norm_num

private lemma errataAlpha_cons :
    SatisfiesConstraints errataAlphaM0 errataAlphaS0 errataAlphaX0 := by
  refine ⟨?_, ?_, ?_, errataAlphaS0_dot_self, errataAlphaS0_dot_field⟩
  · simp [errataAlphaM0, dotProduct, Fin.sum_univ_three]
  · exact Fin.forall_fin_two.mpr ⟨by simp [errataAlphaX0], by simp [errataAlphaX0]⟩
  · refine Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun h ↦ ?_⟩,
       Fin.forall_fin_two.mpr ⟨fun h ↦ ?_, fun _ ↦ rfl⟩⟩
    · have hr := congr_arg Complex.re h
      simp only [errataAlphaX0, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
        Complex.neg_re, Complex.re_ofNat, Complex.I_re, add_zero] at hr
      norm_num at hr
    · have hr := congr_arg Complex.re h
      simp only [errataAlphaX0, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
        Complex.neg_re, Complex.re_ofNat, Complex.I_re, add_zero] at hr
      norm_num at hr

private lemma errataAlpha_poleVel0 :
    poleVelocity errataAlphaM0 errataAlphaS0 errataAlphaX0 0 =
      ((40136 / 50125 : ℝ) : ℂ) + ((9 / 250625 : ℝ) : ℂ) * Complex.I := by
  have herase : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [poleVelocity_def, spinFieldAt_def, herase, sum_singleton, Fin.sum_univ_two]
  simp only [errataAlphaM0, errataAlphaS0, errataAlphaX0, spinNormSq_def, dotProduct,
    cross_apply, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, vecReal_apply, vecConj_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.I_re, Complex.I_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, map_add, map_sub, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  apply Complex.ext <;>
    (simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.div_re,
      Complex.inv_re, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im,
      Complex.div_im, Complex.inv_im, Complex.normSq_apply, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num)

private lemma errataAlpha_poleVel1 :
    poleVelocity errataAlphaM0 errataAlphaS0 errataAlphaX0 1 =
      ((-40064 / 50125 : ℝ) : ℂ) - ((9 / 250625 : ℝ) : ℂ) * Complex.I := by
  have herase : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [poleVelocity_def, spinFieldAt_def, herase, sum_singleton, Fin.sum_univ_two]
  simp only [errataAlphaM0, errataAlphaS0, errataAlphaX0, spinNormSq_def, dotProduct,
    cross_apply, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, vecReal_apply, vecConj_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.I_re, Complex.I_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  apply Complex.ext <;>
    (simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.div_re,
      Complex.inv_re, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im,
      Complex.div_im, Complex.inv_im, Complex.normSq_apply, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num)

/-- Counterexample showing the immediate monotone separation corollary (`Final.tex:953–979`,
`arXiv:2502.08604v2`) of `Proposition \ref{scattering}` fails without `SameOrderAsSpeeds`
(repaired in `corollary_localAlpha`). -/
theorem errata_corollary_localAlpha_needs_sameOrder :
    let m₀ : Fin 3 → ℝ := ![0, 0, 1]
    let s₀ : Fin 2 → Fin 3 → ℂ :=
      ![![((30027 / 50125 : ℝ) : ℂ) + ((8373 / 1002500 : ℝ) : ℂ) * Complex.I,
          ((30027 / 1253125 : ℝ) : ℂ) - ((120108 / 250625 : ℝ) : ℂ) * Complex.I,
          ((90081 / 5012500 : ℝ) : ℂ) + ((90369 / 250625 : ℝ) : ℂ) * Complex.I],
        ![((30123 / 50125 : ℝ) : ℂ) + ((30027 / 1002500 : ℝ) : ℂ) * Complex.I,
          ((-30027 / 1253125 : ℝ) : ℂ) + ((120492 / 250625 : ℝ) : ℂ) * Complex.I,
          ((-90081 / 5012500 : ℝ) : ℂ) + ((90369 / 250625 : ℝ) : ℂ) * Complex.I]]
    let x₀ : Fin 2 → ℂ := ![-20 + Complex.I, 20 + Complex.I]
    SatisfiesConstraints m₀ s₀ x₀ ∧
    (∀ j, s₀ j ≠ 0) ∧
    0 < minReVelGap m₀ s₀ x₀ ∧
    0 < localAlpha m₀ s₀ x₀ ∧
    (x₀ 0).re < (x₀ 1).re ∧
    (poleVelocity m₀ s₀ x₀ 1).re < (poleVelocity m₀ s₀ x₀ 0).re ∧
    ¬ SameOrderAsSpeeds m₀ s₀ x₀ ∧
    ∀ {s : ℝ → Fin 2 → Fin 3 → ℂ} {x : ℝ → Fin 2 → ℂ},
      IsRationalHWMSolutionNonneg 2 m₀ s x →
      s 0 = s₀ → x 0 = x₀ →
      ¬ ∃ η > 0, ∀ t ≥ 0, minRePoleGap x₀ + η * t ≤ |(x t 0).re - (x t 1).re| := by
  intro m₀ s₀ x₀
  change SatisfiesConstraints errataAlphaM0 errataAlphaS0 errataAlphaX0 ∧
    (∀ j, errataAlphaS0 j ≠ 0) ∧
    0 < minReVelGap errataAlphaM0 errataAlphaS0 errataAlphaX0 ∧
    0 < localAlpha errataAlphaM0 errataAlphaS0 errataAlphaX0 ∧
    (errataAlphaX0 0).re < (errataAlphaX0 1).re ∧
    (poleVelocity errataAlphaM0 errataAlphaS0 errataAlphaX0 1).re <
      (poleVelocity errataAlphaM0 errataAlphaS0 errataAlphaX0 0).re ∧
    ¬ SameOrderAsSpeeds errataAlphaM0 errataAlphaS0 errataAlphaX0 ∧
    ∀ {s : ℝ → Fin 2 → Fin 3 → ℂ} {x : ℝ → Fin 2 → ℂ},
      IsRationalHWMSolutionNonneg 2 errataAlphaM0 s x →
      s 0 = errataAlphaS0 → x 0 = errataAlphaX0 →
      ¬ ∃ η > 0, ∀ t ≥ 0, minRePoleGap errataAlphaX0 + η * t ≤ |(x t 0).re - (x t 1).re|
  have hre_vel0 :
      (poleVelocity errataAlphaM0 errataAlphaS0 errataAlphaX0 0).re = 40136 / 50125 := by
    rw [errataAlpha_poleVel0]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]
    norm_num
  have hre_vel1 :
      (poleVelocity errataAlphaM0 errataAlphaS0 errataAlphaX0 1).re = -40064 / 50125 := by
    rw [errataAlpha_poleVel1]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]
    norm_num
  have hν_eq : minReVelGap errataAlphaM0 errataAlphaS0 errataAlphaX0 = 8 / 5 := by
    refine le_antisymm ?_ ((le_minReVelGap_iff (by omega) _ _ _).mpr ?_)
    · exact (minReVelGap_le errataAlphaM0 errataAlphaS0 errataAlphaX0
        (by decide : (0 : Fin 2) ≠ 1)).trans_eq (by rw [hre_vel0, hre_vel1]; norm_num)
    · refine Fin.forall_fin_two.mpr
        ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ absurd rfl h, fun _ ↦ ?_⟩,
         Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun h ↦ absurd rfl h⟩⟩
      · rw [hre_vel0, hre_vel1]; norm_num
      · rw [hre_vel0, hre_vel1]; norm_num
  have hD_eq : minRePoleGap errataAlphaX0 = 40 := by
    refine le_antisymm ?_ ((le_minRePoleGap_iff (by omega) _).mpr ?_)
    · exact (minRePoleGap_le errataAlphaX0 (by decide : (0 : Fin 2) ≠ 1)).trans_eq
        (by simp [errataAlphaX0]; norm_num)
    · refine Fin.forall_fin_two.mpr
        ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ absurd rfl h, fun _ ↦ ?_⟩,
         Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun h ↦ absurd rfl h⟩⟩
      · simp only [errataAlphaX0, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
          Complex.neg_re, Complex.re_ofNat, Complex.I_re, add_zero]
        norm_num
      · simp only [errataAlphaX0, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
          Complex.neg_re, Complex.re_ofNat, Complex.I_re, add_zero]
        norm_num
  have hS_le : maxSpinNorm errataAlphaS0 ≤ 1 := by
    rw [maxSpinNorm_le_iff zero_le_one]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      (rw [spinNorm_def, Real.sqrt_le_one]
       simp only [errataAlphaS0, spinNormSq_def, Fin.sum_univ_three,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
         ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
         Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
         Complex.ofReal_im, Complex.I_re, Complex.I_im]
       norm_num)
  have hα_pos : 0 < localAlpha errataAlphaM0 errataAlphaS0 errataAlphaX0 := by
    rw [localAlpha_def, hD_eq, hν_eq]
    have : 16 * ((2 : ℕ) : ℝ) * maxSpinNorm errataAlphaS0 / (8 / 5 : ℝ) ≤ 20 := by
      have := hS_le; norm_num at *; linarith
    linarith
  have hx00 : (errataAlphaX0 0).re = -20 := by simp [errataAlphaX0]
  have hx01 : (errataAlphaX0 1).re = 20 := by simp [errataAlphaX0]
  have hord_not : ¬ SameOrderAsSpeeds errataAlphaM0 errataAlphaS0 errataAlphaX0 := fun h ↦ by
    have := (sameOrderAsSpeeds_def _ _ _).mp h 0 1 (by rw [hre_vel0, hre_vel1]; norm_num)
    linarith
  refine ⟨errataAlpha_cons, errataAlphaS0_ne_zero, by rw [hν_eq]; norm_num, hα_pos,
    by linarith, by rw [hre_vel0, hre_vel1]; norm_num, hord_not, ?_⟩
  rintro s x hsol hs0 hx0 ⟨η, hη, hsep⟩
  let g : ℝ → ℝ := fun t ↦ (x t 1).re - (x t 0).re
  have hg_deriv : HasDerivWithinAt g (-8 / 5) (Set.Ici 0) 0 := by
    have hd0 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0
      (hsol.hasDerivWithinAt_pole (uniqueDiffOn_Ici 0) (Set.mem_Ici.mpr le_rfl) 0)
    have hd1 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0
      (hsol.hasDerivWithinAt_pole (uniqueDiffOn_Ici 0) (Set.mem_Ici.mpr le_rfl) 1)
    have hsub := hd1.fun_sub hd0
    simpa only [Function.comp_def, Complex.reCLM_apply, hs0, hx0, hre_vel0, hre_vel1,
      show (-40064 / 50125 : ℝ) - 40136 / 50125 = -8 / 5 by norm_num] using hsub
  have hg_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t := by
    have hcont : ContinuousWithinAt g (Set.Ioi 0) 0 :=
      hg_deriv.continuousWithinAt.mono Set.Ioi_subset_Ici_self
    have hg0 : g 0 = 40 := by simp [g, hx0, errataAlphaX0]; norm_num
    exact hcont.tendsto.eventually (lt_mem_nhds (by linarith))
  have hg_slope : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope g 0 t < 0 := by
    have hlim := (hasDerivWithinAt_iff_tendsto_slope.mp hg_deriv).mono_left
      (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ Set.Ici 0 \ {0} from fun _ ht ↦ ⟨ht.le, ht.ne'⟩))
    exact hlim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨t, ht_pos, hg_t_pos, hslope_neg⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ))).and
      (hg_pos.and hg_slope)).exists
  rw [Set.mem_Ioi] at ht_pos
  have hgt_lt : g t < g 0 := by
    rw [slope_def_field, sub_zero, div_lt_iff₀ ht_pos, zero_mul] at hslope_neg
    linarith
  have h1 := hsep t ht_pos.le
  rw [hD_eq, abs_sub_comm, abs_of_pos hg_t_pos] at h1
  have hg0 : g 0 = 40 := by simp [g, hx0, errataAlphaX0]; norm_num
  nlinarith

/-! ### 3. Equivalence $(C_1) \iff (C_2) \iff (C_3)$ Requires Distinct Speeds -/

/-- Counterexample showing $(C_2)$ and $(C_3)$ do not imply $(C_1)$ (`Final.tex:419–447`,
`arXiv:2502.08604v2`) when asymptotic speeds are not distinct (repaired in
`ScatteringConditionC2Distinct`/`ScatteringConditionC3Distinct`). -/
theorem errata_C2_not_imp_C1 :
    let a : Fin 2 → ℂ := ![Complex.I, 2 * Complex.I]
    let m₀ := blaschkeM0 (0 : ℝ)
    let s : ℝ → Fin 2 → Fin 3 → ℂ := fun _ ↦ blaschkeSpin 0 a
    let x : ℝ → Fin 2 → ℂ := blaschkePole 0 a
    IsRationalHWMSolution 2 m₀ s x ∧
    ScatteringConditionC3 m₀ s x ∧
    ScatteringConditionC2 s x ∧
    ¬ ScatteringConditionC1 s x := by
  intro a m₀ s x
  have ha_inj : Function.Injective a := fun j k h ↦ by
    fin_cases j <;> fin_cases k
    · rfl
    · have him := congr_arg Complex.im h; simp [a] at him
    · have him := congr_arg Complex.im h; simp [a] at him
    · rfl
  have ha_im : ∀ j : Fin 2, 0 < (a j).im := fun j ↦ by
    fin_cases j <;> simp [a]
  have hsol : IsRationalHWMSolution 2 m₀ s x :=
    isRationalHWMSolution_blaschkeTravelingWave (by norm_num) ha_inj ha_im
  have hx_eq : ∀ t j, x t j - (((0 : Fin 2 → ℝ) j * t : ℝ) : ℂ) = a j := fun t j ↦ by
    simp [x, blaschkePole_def]
  refine ⟨hsol, ?_, ?_, ?_⟩
  · rw [scatteringConditionC3_def]
    refine ⟨0, a, blaschkeSpin 0 a, ha_im, ?_, fun _ ↦ tendsto_const_nhds, ?_⟩
    · intro j; simp_rw [hx_eq]; exact tendsto_const_nhds
    · intro j
      simp_rw [show ∀ t : ℝ, poleVelocity m₀ (s t) (x t) j = ((0 : ℝ) : ℂ) from fun t ↦
        blaschke_poleVelocity_eq (v := 0) (by norm_num) ha_inj ha_im t j]
      exact tendsto_const_nhds
  · rw [scatteringConditionC2_def]
    refine ⟨0, 1, 2, spinNorm (blaschkeSpin 0 a 0) + spinNorm (blaschkeSpin 0 a 1),
      one_pos, fun t _ ↦ Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      fun t _ ↦ Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [hx_eq]; simp only [a, Matrix.cons_val_zero, Complex.norm_I]; norm_num
    · rw [hx_eq]; simp only [a, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul,
        Complex.norm_ofNat, Complex.norm_I]; norm_num
    · exact le_add_of_nonneg_right (spinNorm_nonneg _)
    · exact le_add_of_nonneg_left (spinNorm_nonneg _)
  · rw [scatteringConditionC1_def]
    rintro ⟨t₀, η, _, hη, hsep, -⟩
    let t := max (t₀ + 1) (2 / η)
    have ht : t₀ < t := lt_of_lt_of_le (lt_add_one t₀) (le_max_left _ _)
    have h1 := hsep t ht 0 1 (by decide)
    have hdiff : ‖x t 0 - x t 1‖ = 1 := by
      simp only [x, blaschkePole_def, a, zero_mul, Complex.ofReal_zero, add_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show Complex.I - 2 * Complex.I = -Complex.I by ring, norm_neg, Complex.norm_I]
    have h2 : 2 ≤ η * t := by
      rw [← mul_div_cancel₀ 2 hη.ne']
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hη.le
    linarith

/-! ### 4. Sign in Boxed Scattering Map Spin Formula (`Final.tex:1775–1844`) -/

/-- Counterexample showing the boxed minus sign in `Final.tex:1815, 1820` (`arXiv:2502.08604v2`)
is incorrect and must be `+` as formalized in `theorem_scatteringMap_identity`. -/
theorem errata_scatteringMap_boxed_sign :
    let a : Fin 1 → ℂ := fun _ ↦ Complex.I
    let m₀ := blaschkeM0 (0 : ℝ)
    let s : ℝ → Fin 1 → Fin 3 → ℂ := fun _ ↦ blaschkeSpin 0 a
    let x : ℝ → Fin 1 → ℂ := blaschkePole 0 a
    let P : Matrix (Fin 1) (Fin 1) ℂ := 1
    let hsol : IsRationalHWMSolution 1 m₀ s x :=
      isRationalHWMSolution_blaschkeTravelingWave (by norm_num)
        (fun j k _ ↦ Subsingleton.elim j k) (fun _ ↦ by simp [a])
    IsUnit P ∧
    laxL hsol 0 = P * Matrix.diagonal (fun _ ↦ (0 : ℂ)) * P⁻¹ ∧
    pauliC (s 0 0) = asymptoticSpinMat hsol P 0 ∧
    pauliC (s 0 0) ≠ -asymptoticSpinMat hsol P 0 := by
  intro a m₀ s x P hsol
  have hL : laxL hsol 0 = P * Matrix.diagonal (fun _ ↦ (0 : ℂ)) * P⁻¹ := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    simp only [P, Matrix.one_mul, inv_one, Matrix.mul_one, laxL_apply,
      Matrix.diagonal_apply, ↓reduceIte]
    exact blaschke_poleVelocity_eq (v := 0) (by norm_num) (fun j k _ ↦ Subsingleton.elim j k)
      (fun _ ↦ by simp [a]) 0 0
  obtain ⟨_a, b, φ, -, -, hb, hplus, -⟩ :=
    theorem_scatteringMap_identity hsol isUnit_one (v := fun _ ↦ (0 : ℝ))
      (fun j k _ ↦ Subsingleton.elim j k) (by simpa only [Complex.ofReal_zero] using hL)
  have hφ0 : φ.symm 0 = 0 := Subsingleton.elim _ _
  have hb_eq : b 0 = s 0 0 := by
    have ht := (hplus 0).2
    rw [hφ0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have heq : pauliC (s 0 0) = asymptoticSpinMat hsol P 0 := by
    rw [← hb_eq, (hb 0).1]
  have hne0 : pauliC (s 0 0) ≠ 0 := fun h ↦
    blaschkeSpin_ne_zero (v := 0) (by norm_num) (fun j k _ ↦ Subsingleton.elim j k)
      (fun _ ↦ by simp [a]) 0 (pauliC_injective (h.trans (map_zero pauliC).symm))
  refine ⟨isUnit_one, hL, heq, fun hneg ↦ hne0 ?_⟩
  have h2 : (2 : ℂ) • pauliC (s 0 0) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (by rw [← heq] at hneg; exact hneg)
  exact smul_eq_zero.mp h2 |>.resolve_left (by norm_num)

/-! ### 5. Lemma `isolated` Requires Bounded Pole Imaginary Parts (`Final.tex:2792–2811`) -/

/-- Counterexample showing Lemma `isolated` (`Final.tex:2792–2811`, `arXiv:2502.08604v2`) fails
without a uniform upper bound on `(z p k₀).im` (repaired in `lemma_isolated`). -/
theorem errata_isolated_unbounded_im :
    let c : ℕ → Fin 1 → Fin 3 → ℂ := fun _ _ ↦ ![1, Complex.I, 0]
    let z : ℕ → Fin 1 → ℂ := fun p _ ↦ ((p + 1 : ℝ) : ℂ) * Complex.I
    have hz : ∀ p j, 0 < (z p j).im := fun p _ ↦ by
      dsimp only [z]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linarith [show (0 : ℝ) < (p : ℝ) + 1 by positivity]
    (∀ p j, spinNorm (c p j) ≤ Real.sqrt 2) ∧
    (∀ p k, k ≠ 0 → 1 ≤ ‖z p 0 - z p k‖) ∧
    Tendsto (fun p ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (c p) (z p) (hz p))) atTop (𝓝 0) ∧
    ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun r ↦ c (φ r) 0) atTop (𝓝 0) := by
  intro c z hz
  have hc_norm : ∀ p j, spinNorm (c p j) = Real.sqrt 2 := fun p j ↦ by
    have hsq : spinNormSq (c p j) = 2 := by
      simp only [c, spinNormSq_def, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, norm_one, one_pow, Complex.norm_I, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      norm_num
    rw [spinNorm_def, hsq]
  refine ⟨fun p j ↦ (hc_norm p j).le, fun p k hk ↦ (hk (Subsingleton.elim k 0)).elim, ?_, ?_⟩
  · have hsq_eq : ∀ p : ℕ, MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolNegLp (c p) (z p) (hz p)) ^ 2 = Real.pi / ((p : ℝ) + 1) ^ 2 := fun p ↦ by
      rw [homSobolevNorm_ratSolNeg_half_sq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, c, z]
      have hdot : dotProduct (![1, Complex.I, 0] : Fin 3 → ℂ) (vecConj ![1, Complex.I, 0]) = 2 := by
        simp only [dotProduct, Fin.sum_univ_three, vecConj_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, map_one, map_zero, Complex.conj_I, mul_one,
          mul_neg, mul_zero, add_zero]
        norm_num
      have hden : ((((p : ℝ) + 1 : ℝ) : ℂ) * Complex.I -
          conj ((((p : ℝ) + 1 : ℝ) : ℂ) * Complex.I)) ^ 2 =
          ((-4 * ((p : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_neg_eq_add]
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hdot, hden, show (-2 * (Real.pi : ℂ) * 2 / ((-4 * ((p : ℝ) + 1) ^ 2 : ℝ) : ℂ)) =
          ((Real.pi / ((p : ℝ) + 1) ^ 2 : ℝ) : ℂ) by
        push_cast
        have hp : ((p : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < p + 1).ne'
        field_simp [hp]; ring, Complex.ofReal_re]
    have hlim_sq : Tendsto (fun p : ℕ ↦
        MeasureTheory.Lp.homSobolevNorm (1 / 2) (ratSolNegLp (c p) (z p) (hz p)) ^ 2)
        atTop (𝓝 0) := by
      simp_rw [hsq_eq]
      have hden : Tendsto (fun p : ℕ ↦ ((p : ℝ) + 1) ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := Real.pi)).div_atTop hden
    have hlim_sqrt := hlim_sq.sqrt
    simp only [Real.sqrt_zero] at hlim_sqrt
    exact hlim_sqrt.congr fun p ↦ Real.sqrt_sq (MeasureTheory.Lp.homSobolevNorm_nonneg _ _)
  · rintro ⟨φ, _, hlim⟩
    have h0 : Tendsto (fun r ↦ c (φ r) 0 0) atTop (𝓝 (0 : ℂ)) :=
      (continuous_apply 0).continuousAt.tendsto.comp hlim
    have hconst : (fun r : ℕ ↦ c (φ r) 0 0) = fun _ ↦ (1 : ℂ) := rfl
    rw [hconst] at h0
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-! ### 6. Appendix C Theorem Counterexamples (`Final.tex:2934–2947`) -/

private def errataSpin0 : Fin 3 → ℂ := ![1, Complex.I, 0]

private lemma errataSpin0_spec :
    errataSpin0 ≠ 0 ∧ dotProduct errataSpin0 errataSpin0 = 0 ∧
    dotProduct errataSpin0 (vecConj errataSpin0) = 2 ∧ spinNormSq errataSpin0 = 2 :=
  ⟨fun h ↦ by have h0 := congr_fun h 0; simp [errataSpin0] at h0,
   by simp [errataSpin0, dotProduct, Fin.sum_univ_three],
   by simp [errataSpin0, dotProduct, Fin.sum_univ_three, vecConj_apply]; norm_num,
   by simp [errataSpin0, spinNormSq_def, Fin.sum_univ_three]; norm_num⟩

private lemma not_tendsto_const_errataSpin0 :
    ¬ Tendsto (fun _ : ℝ ↦ errataSpin0) atTop (𝓝 0) ∧
    ¬ Tendsto (fun _ : ℝ ↦ pauliC errataSpin0) atTop (𝓝 0) :=
  ⟨fun h ↦ errataSpin0_spec.1 (tendsto_nhds_unique tendsto_const_nhds h), fun h ↦ errataSpin0_spec.1
    (pauliC_injective ((tendsto_nhds_unique tendsto_const_nhds h).trans (map_zero pauliC).symm))⟩

/-- Counterexample showing the literal Appendix C Theorem (`Final.tex:2934–2947`,
`arXiv:2502.08604v2`) fails when `L₀` has an eigenvalue with positive imaginary part: the pole
drifts to `+∞ * I` so the `H^{1/2}` norm vanishes as `t → +∞` while the spin stays nonzero. -/
theorem errata_sobolevToZero_unbounded_im :
    let X₀ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ ↦ Complex.I)
    let L₀ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ ↦ Complex.I)
    let U : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let x : ℝ → Fin 1 → ℂ := fun t _ ↦ ((max t 0 + 1 : ℝ) : ℂ) * Complex.I
    let s : ℝ → Fin 1 → Fin 3 → ℂ := fun _ _ ↦ ![1, Complex.I, 0]
    have hx_im : ∀ t j, 0 < (x t j).im := fun t _ ↦ by
      dsimp only [x]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linarith [le_max_right t 0]
    (∀ t, IsUnit (U t) ∧ U t * (U t)ᴴ = 1) ∧
    (∀ t ≥ 0, Matrix.diagonal (x t) = U t * (X₀ + (t : ℂ) • L₀) * (U t)⁻¹) ∧
    (∀ t j, s t j ≠ 0 ∧ dotProduct (s t j) (s t j) = 0 ∧ spinNorm (s t j) ≤ Real.sqrt 2) ∧
    Tendsto (fun t : ℝ ↦
      MeasureTheory.Lp.homSobolevNorm (1 / 2) (ratSolPerturbLp (s t) (x t) (hx_im t)))
      atTop (𝓝 0) ∧
    ¬ Tendsto (fun t : ℝ ↦ s t 0) atTop (𝓝 0) ∧
    ¬ Tendsto (fun t : ℝ ↦ pauliC (s t 0)) atTop (𝓝 0) := by
  intro X₀ L₀ U x s hx_im
  refine ⟨fun _ ↦ ⟨isUnit_one, by simp [U]⟩, ?_, fun t j ↦ ⟨errataSpin0_spec.1,
    errataSpin0_spec.2.1, by rw [spinNorm_def, show spinNormSq (s t j) = 2 from
      errataSpin0_spec.2.2.2]⟩, ?_, not_tendsto_const_errataSpin0.1,
    not_tendsto_const_errataSpin0.2⟩
  · intro t ht; ext i j; fin_cases i; fin_cases j
    simp only [X₀, L₀, U, x, max_eq_left ht, Matrix.one_mul, inv_one, Matrix.mul_one,
      Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    push_cast; ring
  · have hsq : ∀ t : ℝ, MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolPerturbLp (s t) (x t) (hx_im t)) ^ 2 = 2 * Real.pi / (max t 0 + 1) ^ 2 := fun t ↦ by
      rw [homSobolevNorm_ratSolPerturb_half_sq, homSobolevNorm_ratSolNeg_half_sq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, s, x]
      have ha : ((max t 0 + 1 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (show (0 : ℝ) < max t 0 + 1 by linarith [le_max_right t 0]).ne'
      have hden : (((max t 0 + 1 : ℝ) : ℂ) * Complex.I -
          conj (((max t 0 + 1 : ℝ) : ℂ) * Complex.I)) ^ 2 = ((-4 * (max t 0 + 1) ^ 2 : ℝ) : ℂ) :=
        by simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_neg_eq_add]
           push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [show dotProduct (![1, Complex.I, 0] : Fin 3 → ℂ) (vecConj ![1, Complex.I, 0]) = 2 from
        errataSpin0_spec.2.2.1, hden,
        show (-2 * (Real.pi : ℂ) * 2 / ((-4 * (max t 0 + 1) ^ 2 : ℝ) : ℂ)) =
          ((Real.pi / (max t 0 + 1) ^ 2 : ℝ) : ℂ) by push_cast; field_simp [ha]; ring,
        Complex.ofReal_re]; ring
    have hlim_sq := ((tendsto_const_nhds (x := 2 * Real.pi)).div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_mono
        (fun t ↦ (le_max_left t 0).trans (le_add_of_nonneg_right zero_le_one)) tendsto_id))).congr
      fun t ↦ (hsq t).symm
    exact Tendsto.congr (fun t ↦ Real.sqrt_sq (MeasureTheory.Lp.homSobolevNorm_nonneg _ _))
      (by simpa only [Real.sqrt_zero] using hlim_sq.sqrt)

private def colLamM (t : ℝ) : ℝ := (t - Real.sqrt (t ^ 2 + 4)) / 2
private def colLamP (t : ℝ) : ℝ := (t + Real.sqrt (t ^ 2 + 4)) / 2

private lemma colLam_props (t : ℝ) :
    (colLamM t < 0 ∧ 0 < colLamP t) ∧ (colLamM t * colLamP t = -1 ∧
      colLamM t ^ 2 = t * colLamM t + 1 ∧ colLamP t ^ 2 = t * colLamP t + 1) := by
  have habs : |t| < Real.sqrt (t ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  rw [abs_lt] at habs
  have hsq : Real.sqrt (t ^ 2 + 4) ^ 2 = t ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hsum : colLamM t + colLamP t = t := by simp only [colLamM, colLamP]; ring
  have hmul : colLamM t * colLamP t = -1 := by simp only [colLamM, colLamP]; nlinarith
  exact ⟨⟨by simp only [colLamM]; linarith, by simp only [colLamP]; linarith⟩, hmul,
    by linear_combination colLamM t * hsum - hmul, by linear_combination colLamP t * hsum - hmul⟩

private lemma colLam_zero : colLamM 0 = -1 ∧ colLamP 0 = 1 := by
  have h4 : Real.sqrt ((0 : ℝ) ^ 2 + 4) = 2 := by
    rw [show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨by simp only [colLamM, h4]; norm_num, by simp only [colLamP, h4]; norm_num⟩

private lemma colLamM_tendsto : Tendsto colLamM atTop (𝓝 0) := by
  have heq : colLamM = fun t ↦ -2 / (t + Real.sqrt (t ^ 2 + 4)) := funext fun t ↦ by
    have hpos : 0 < t + Real.sqrt (t ^ 2 + 4) := by
      have hp := (colLam_props t).1.2; simp only [colLamP] at hp; linarith
    have hsq : Real.sqrt (t ^ 2 + 4) ^ 2 = t ^ 2 + 4 := Real.sq_sqrt (by positivity)
    rw [colLamM, eq_div_iff hpos.ne']; nlinarith
  rw [heq]
  exact (tendsto_const_nhds (x := (-2 : ℝ))).div_atTop
    (tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_right (Real.sqrt_nonneg _)) tendsto_id)

private def colX (t : ℝ) : Fin 3 → ℂ :=
  ![Complex.I, (colLamM t : ℂ) + Complex.I, (colLamP t : ℂ) + Complex.I]
private def colL0 : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![0, 0, 0], ![0, (1 / 2 : ℂ), -(1 / 2 : ℂ)], ![0, -(1 / 2 : ℂ), (1 / 2 : ℂ)]]
private def colQ0 : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![1, 0, 0], ![0, ((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)],
    ![0, -((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]]
private def colW (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![1, 0, 0],
    ![0, ((Real.sqrt (1 + colLamM t ^ 2))⁻¹ : ℂ), ((Real.sqrt (1 + colLamP t ^ 2))⁻¹ : ℂ)],
    ![0, ((colLamM t / Real.sqrt (1 + colLamM t ^ 2) : ℝ) : ℂ),
      ((colLamP t / Real.sqrt (1 + colLamP t ^ 2) : ℝ) : ℂ)]]
private def colU (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := (colW t)ᴴ * colQ0
private def colCoeff (t : ℝ) : Fin 3 → ℂ := ![1, -1, (((1 + t ^ 2)⁻¹ : ℝ) : ℂ)]
private def colS (t : ℝ) : Fin 3 → Fin 3 → ℂ :=
  ![errataSpin0, -errataSpin0, (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) • errataSpin0]
private def colM (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![Complex.I, 0, 0], ![0, Complex.I, 1], ![0, 1, (t : ℂ) + Complex.I]]

private lemma colW_zero : colW 0 = colQ0 := by
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [colW, colQ0, colLam_zero.1, colLam_zero.2, h2, neg_div, one_div]

private lemma colW_conjTranspose_mul (t : ℝ) : (colW t)ᴴ * colW t = 1 := by
  have hcol : ∀ a b : ℝ, ((Real.sqrt (1 + a ^ 2) : ℂ)⁻¹) * ((Real.sqrt (1 + b ^ 2) : ℂ)⁻¹) +
      ((a : ℂ) / (Real.sqrt (1 + a ^ 2) : ℂ)) * ((b : ℂ) / (Real.sqrt (1 + b ^ 2) : ℂ)) =
      (((1 + a * b) / (Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + b ^ 2)) : ℝ) : ℂ) := fun a b ↦ by
    have ha : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hb : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_div, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1; field_simp [ha.ne', hb.ne']
  have h1 : ∀ r : ℝ, ((1 + r * r) / (Real.sqrt (1 + r ^ 2) * Real.sqrt (1 + r ^ 2)) : ℝ) = 1 :=
    fun r ↦ by rw [Real.mul_self_sqrt (by positivity), ← sq, div_self (by positivity)]
  have hm := (colLam_props t).2.1
  have hm' : colLamP t * colLamM t = -1 := by rw [mul_comm]; exact hm
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [colW, hcol, h1, hm, hm']

private lemma colQ0_unitary : colQ0 * colQ0ᴴ = 1 ∧ colQ0ᴴ * colQ0 = 1 := by
  have h : colQ0ᴴ * colQ0 = 1 := by rw [← colW_zero]; exact colW_conjTranspose_mul 0
  exact ⟨mul_eq_one_comm.mp h, h⟩

private lemma colM_mul_colW (t : ℝ) : colM t * colW t = colW t * Matrix.diagonal (colX t) := by
  have hr1 : ∀ r : ℝ, Complex.I * ((Real.sqrt (1 + r ^ 2) : ℂ)⁻¹) +
      ((r : ℂ) / (Real.sqrt (1 + r ^ 2) : ℂ)) =
      ((Real.sqrt (1 + r ^ 2) : ℂ)⁻¹) * ((r : ℂ) + Complex.I) := fun r ↦ by ring
  have hr2 : ∀ r : ℝ, r ^ 2 = t * r + 1 → ((Real.sqrt (1 + r ^ 2) : ℂ)⁻¹) +
      ((t : ℂ) + Complex.I) * ((r : ℂ) / (Real.sqrt (1 + r ^ 2) : ℂ)) =
      ((r : ℂ) / (Real.sqrt (1 + r ^ 2) : ℂ)) * ((r : ℂ) + Complex.I) := fun r hr ↦ by
    have hrc := congr_arg (fun u : ℝ ↦ (u : ℂ)) hr; push_cast at hrc
    rw [div_eq_mul_inv]; linear_combination -hrc * ((Real.sqrt (1 + r ^ 2) : ℂ)⁻¹)
  ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;>
    simp [colM, colW, colX, hr1, hr2 _ (colLam_props t).2.2.1, hr2 _ (colLam_props t).2.2.2]

private lemma colL0_spec :
    colL0ᴴ = colL0 ∧ colL0 = colQ0ᴴ * Matrix.diagonal ![(0 : ℂ), 0, 1] * colQ0 := by
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, h]; push_cast; rfl
  refine ⟨by ext i j; rw [Matrix.conjTranspose_apply]; fin_cases i <;> fin_cases j <;> simp [colL0],
    ?_⟩
  ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [colL0, colQ0, hs2]

private lemma colU_diag (t : ℝ) :
    colU t * (colU t)ᴴ = 1 ∧ (colU t)ᴴ * colU t = 1 ∧ IsUnit (colU t) ∧
    Matrix.diagonal (colX t) =
      colU t * (Matrix.diagonal (colX 0) + (t : ℂ) • colL0) * (colU t)⁻¹ := by
  have hU_mul : colU t * (colU t)ᴴ = 1 := by
    simp only [colU, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc colQ0 colQ0ᴴ, colQ0_unitary.1, Matrix.one_mul, colW_conjTranspose_mul]
  have hU_mul' : (colU t)ᴴ * colU t = 1 := mul_eq_one_comm.mp hU_mul
  have hQX0 : colQ0 * Matrix.diagonal (colX 0) * colQ0ᴴ = colM 0 := by
    have h0 := colM_mul_colW 0; rw [colW_zero] at h0
    rw [← h0, Matrix.mul_assoc, colQ0_unitary.1, Matrix.mul_one]
  have hQL0 : colQ0 * colL0 * colQ0ᴴ = Matrix.diagonal ![(0 : ℂ), 0, 1] := by
    rw [colL0_spec.2]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc colQ0 colQ0ᴴ, colQ0_unitary.1, Matrix.one_mul, Matrix.mul_one]
  have hM_eq : colM 0 + (t : ℂ) • Matrix.diagonal ![(0 : ℂ), 0, 1] = colM t := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [colM, add_comm]
  refine ⟨hU_mul, hU_mul', ⟨⟨colU t, (colU t)ᴴ, hU_mul, hU_mul'⟩, rfl⟩, ?_⟩
  rw [Matrix.inv_eq_right_inv hU_mul]
  simp only [colU, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hstep : colQ0 * (Matrix.diagonal (colX 0) + (t : ℂ) • colL0) * colQ0ᴴ = colM t := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hQX0, hQL0, hM_eq]
  rw [show Matrix.diagonal (colX t) = (colW t)ᴴ * (colM t * colW t) by
    rw [colM_mul_colW, ← Matrix.mul_assoc, colW_conjTranspose_mul, Matrix.one_mul], ← hstep]
  simp only [Matrix.mul_assoc]

private lemma colX_im (t : ℝ) (j : Fin 3) : (colX t j).im = 1 := by fin_cases j <;> simp [colX]
private lemma colS_eq_smul (t : ℝ) (j : Fin 3) : colS t j = colCoeff t j • errataSpin0 := by
  fin_cases j <;> simp [colS, colCoeff]

private lemma col_sobolevNorm_tendsto (hx_im : ∀ t j, 0 < (colX t j).im) :
    Tendsto (fun t : ℝ ↦
      MeasureTheory.Lp.homSobolevNorm (1 / 2) (ratSolPerturbLp (colS t) (colX t) (hx_im t)))
      atTop (𝓝 0) := by
  have hlam : Tendsto (fun t : ℝ ↦ (colLamM t : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp colLamM_tendsto
  have hα : Tendsto (fun t : ℝ ↦ (1 + (t : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_id)))
  have hdot : ∀ t j k, dotProduct (colS t j) (vecConj (colS t k)) =
      colCoeff t j * colCoeff t k * 2 := fun t j k ↦ by
    have hc : conj (colCoeff t k) = colCoeff t k := by fin_cases k <;> simp [colCoeff]
    rw [colS_eq_smul, colS_eq_smul, vecConj_smul, hc, smul_dotProduct, dotProduct_smul,
      errataSpin0_spec.2.2.1]; simp only [smul_eq_mul]; ring
  let F : ℝ → Fin 3 → Fin 3 → ℂ := fun t j k ↦ -2 * (Real.pi : ℂ) *
    dotProduct (colS t j) (vecConj (colS t k)) / (colX t j - conj (colX t k)) ^ 2
  have hX01 : ∀ j : Fin 3, j = 0 ∨ j = 1 → Tendsto (fun t ↦ colX t j) atTop (𝓝 Complex.I) := by
    rintro j (rfl | rfl)
    · simp [colX]
    · simpa [colX] using hlam.add (tendsto_const_nhds (x := Complex.I))
  have hsmall : ∀ j k : Fin 3, (j = 0 ∨ j = 1) → (k = 0 ∨ k = 1) →
      Tendsto (fun t ↦ F t j k) atTop (𝓝 (if j = k then (Real.pi : ℂ) else -(Real.pi : ℂ))) := by
    intro j k hj hk
    have hconst : ∀ t, colCoeff t j * colCoeff t k = if j = k then 1 else -1 := fun t ↦ by
      rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> simp [colCoeff]
    have hden : Tendsto (fun t ↦ (colX t j - conj (colX t k)) ^ 2) atTop (𝓝 (-4 : ℂ)) := by
      have hc : Tendsto (fun t ↦ conj (colX t k)) atTop (𝓝 (-Complex.I)) := by
        simpa [Function.comp_def, Complex.conj_I] using
          (Complex.continuous_conj.tendsto Complex.I).comp (hX01 k hk)
      simpa only [show (Complex.I - -Complex.I) ^ 2 = (-4 : ℂ) by
        ring_nf; rw [Complex.I_sq]; ring] using ((hX01 j hj).sub hc).pow 2
    have hlim := (tendsto_const_nhds (x := -4 * (Real.pi : ℂ) * (if j = k then 1 else -1))).div
      hden (by norm_num : (-4 : ℂ) ≠ 0)
    rw [show -4 * (Real.pi : ℂ) * (if j = k then (1 : ℂ) else -1) / (-4 : ℂ) =
      if j = k then (Real.pi : ℂ) else -(Real.pi : ℂ) by split_ifs <;> ring] at hlim
    exact hlim.congr fun t ↦ by simp only [F, Pi.div_apply, hdot, hconst t]; ring
  have htwo : ∀ j k : Fin 3, j = 2 ∨ k = 2 → Tendsto (fun t ↦ F t j k) atTop (𝓝 0) := by
    intro j k hjk
    have hc : Tendsto (fun t ↦ colCoeff t j * colCoeff t k) atTop (𝓝 0) := by
      have hαn : Tendsto (fun t : ℝ ↦ -(1 + (t : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by simpa using hα.neg
      have hα2 : Tendsto (fun t : ℝ ↦ (1 + (t : ℂ) ^ 2)⁻¹ * (1 + (t : ℂ) ^ 2)⁻¹) atTop (𝓝 0) :=
        by simpa using hα.mul hα
      fin_cases j <;> fin_cases k <;> simp [colCoeff, hα, hαn, hα2] at hjk ⊢
    have hf : Tendsto (fun t ↦ -4 * (Real.pi : ℂ) * (colCoeff t j * colCoeff t k)) atTop (𝓝 0) :=
      by simpa using (tendsto_const_nhds (x := -4 * (Real.pi : ℂ))).mul hc
    refine squeeze_zero_norm (fun t ↦ ?_)
      (by simpa only [norm_zero, zero_div] using hf.norm.div_const (4 : ℝ))
    have h4 : (4 : ℝ) ≤ ‖(colX t j - conj (colX t k)) ^ 2‖ := by
      have h2 := Complex.abs_im_le_norm (colX t j - conj (colX t k))
      rw [show (colX t j - conj (colX t k)).im = 2 by
        simp only [Complex.sub_im, Complex.conj_im, colX_im]; norm_num,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2; rw [norm_pow]; nlinarith
    have hnum : -2 * (Real.pi : ℂ) * dotProduct (colS t j) (vecConj (colS t k)) =
        -4 * (Real.pi : ℂ) * (colCoeff t j * colCoeff t k) := by rw [hdot]; ring
    simp only [F, hnum, norm_div]
    exact div_le_div_of_nonneg_left
      (norm_nonneg (-4 * (Real.pi : ℂ) * (colCoeff t j * colCoeff t k))) (by norm_num) h4
  have hsum_c : Tendsto (fun t : ℝ ↦ ∑ j : Fin 3, ∑ k : Fin 3, F t j k) atTop (𝓝 0) := by
    simp_rw [Fin.sum_univ_three]
    have htot := (((hsmall 0 0 (.inl rfl) (.inl rfl)).add (hsmall 0 1 (.inl rfl) (.inr rfl))).add
      (htwo 0 2 (.inr rfl))).add ((((hsmall 1 0 (.inr rfl) (.inl rfl)).add
        (hsmall 1 1 (.inr rfl) (.inr rfl))).add (htwo 1 2 (.inr rfl))).add
        (((htwo 2 0 (.inl rfl)).add (htwo 2 1 (.inl rfl))).add (htwo 2 2 (.inl rfl))))
    simp only [↓reduceIte, Fin.reduceEq, add_zero, add_neg_cancel, neg_add_cancel] at htot
    exact htot.congr fun t ↦ by ring
  have hlim_sq : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolPerturbLp (colS t) (colX t) (hx_im t)) ^ 2) atTop (𝓝 0) :=
    (by simpa only [Function.comp_def, Complex.zero_re, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul ((Complex.continuous_re.tendsto 0).comp hsum_c) :
      Tendsto (fun t : ℝ ↦ 2 * (∑ j : Fin 3, ∑ k : Fin 3, F t j k).re) atTop (𝓝 0)).congr
      fun t ↦ by rw [homSobolevNorm_ratSolPerturb_half_sq, homSobolevNorm_ratSolNeg_half_sq]
  exact Tendsto.congr (fun t ↦ Real.sqrt_sq (MeasureTheory.Lp.homSobolevNorm_nonneg _ _))
    (by simpa only [Real.sqrt_zero] using hlim_sq.sqrt)

/-- Counterexample showing the literal Appendix C Theorem (`Final.tex:2934–2947`,
`arXiv:2502.08604v2`) fails even with Hermitian real-spectrum `L₀`, unitary `U t` with `U 0 = 1`,
diagonal `X₀`, constant `(x t j).im = 1`, pairwise distinct poles for all `t`, and strictly
nonzero nilpotent bounded spins, because two poles collide asymptotically with cancelling spins. -/
theorem errata_sobolevToZero_colliding_poles :
    let lamM : ℝ → ℝ := fun t ↦ (t - Real.sqrt (t ^ 2 + 4)) / 2
    let lamP : ℝ → ℝ := fun t ↦ (t + Real.sqrt (t ^ 2 + 4)) / 2
    let x : ℝ → Fin 3 → ℂ := fun t ↦
      ![Complex.I, (lamM t : ℂ) + Complex.I, (lamP t : ℂ) + Complex.I]
    let X₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (x 0)
    let L₀ : Matrix (Fin 3) (Fin 3) ℂ :=
      ![![0, 0, 0], ![0, (1 / 2 : ℂ), -(1 / 2 : ℂ)], ![0, -(1 / 2 : ℂ), (1 / 2 : ℂ)]]
    let Q₀ : Matrix (Fin 3) (Fin 3) ℂ :=
      ![![1, 0, 0], ![0, ((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)],
        ![0, -((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]]
    let W : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun t ↦
      ![![1, 0, 0],
        ![0, ((Real.sqrt (1 + lamM t ^ 2))⁻¹ : ℂ), ((Real.sqrt (1 + lamP t ^ 2))⁻¹ : ℂ)],
        ![0, ((lamM t / Real.sqrt (1 + lamM t ^ 2) : ℝ) : ℂ),
          ((lamP t / Real.sqrt (1 + lamP t ^ 2) : ℝ) : ℂ)]]
    let U : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun t ↦ (W t)ᴴ * Q₀
    let s₀ : Fin 3 → ℂ := ![1, Complex.I, 0]
    let s : ℝ → Fin 3 → Fin 3 → ℂ := fun t ↦ ![s₀, -s₀, (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) • s₀]
    have hx_im : ∀ t j, 0 < (x t j).im := fun t j ↦ by fin_cases j <;> simp [x]
    L₀ᴴ = L₀ ∧
    (∃ Q : Matrix (Fin 3) (Fin 3) ℂ,
      Q * Qᴴ = 1 ∧ Qᴴ * Q = 1 ∧ L₀ = Qᴴ * Matrix.diagonal ![(0 : ℂ), 0, 1] * Q) ∧
    U 0 = 1 ∧
    (∀ t, U t * (U t)ᴴ = 1 ∧ (U t)ᴴ * U t = 1 ∧ IsUnit (U t)) ∧
    (∀ t, Matrix.diagonal (x t) = U t * (X₀ + (t : ℂ) • L₀) * (U t)⁻¹) ∧
    (∀ t j, (x t j).im = 1) ∧
    (∀ t, Function.Injective (x t)) ∧
    (∀ t j, s t j ≠ 0 ∧ dotProduct (s t j) (s t j) = 0 ∧ spinNorm (s t j) ≤ Real.sqrt 2) ∧
    Tendsto (fun t : ℝ ↦
      MeasureTheory.Lp.homSobolevNorm (1 / 2) (ratSolPerturbLp (s t) (x t) (hx_im t)))
      atTop (𝓝 0) ∧
    ¬ Tendsto (fun t : ℝ ↦ s t 0) atTop (𝓝 0) ∧
    ¬ Tendsto (fun t : ℝ ↦ pauliC (s t 0)) atTop (𝓝 0) := by
  intro lamM lamP x X₀ L₀ Q₀ W U s₀ s hx_im
  refine ⟨colL0_spec.1, ⟨colQ0, colQ0_unitary.1, colQ0_unitary.2, colL0_spec.2⟩,
    by rw [show U 0 = colU 0 from rfl, colU, colW_zero, colQ0_unitary.2],
    fun t ↦ ⟨(colU_diag t).1, (colU_diag t).2.1, (colU_diag t).2.2.1⟩,
    fun t ↦ (colU_diag t).2.2.2, colX_im, ?_, ?_, col_sobolevNorm_tendsto hx_im,
    not_tendsto_const_errataSpin0.1, not_tendsto_const_errataSpin0.2⟩
  · intro t j k h; have hr := congr_arg Complex.re h
    have ⟨hm, hp⟩ := (colLam_props t).1; simp only [colLamM, colLamP] at hm hp
    fin_cases j <;> fin_cases k <;> simp [x, lamM, lamP] at hr ⊢ <;> linarith
  · intro t j
    have hc : colCoeff t j ≠ 0 ∧ ‖colCoeff t j‖ ≤ 1 := by
      have h2 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 ∧ ‖(1 : ℂ) + (t : ℂ) ^ 2‖⁻¹ ≤ 1 := by
        rw [show (1 : ℂ) + (t : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact ⟨by exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2).ne',
          inv_le_one_of_one_le₀ (by nlinarith)⟩
      fin_cases j <;> simp [colCoeff, h2.1, h2.2]
    rw [show s t j = colCoeff t j • errataSpin0 from colS_eq_smul t j]
    refine ⟨smul_ne_zero hc.1 errataSpin0_spec.1,
      by simp [smul_dotProduct, dotProduct_smul, errataSpin0_spec.2.1], ?_⟩
    rw [spinNorm_def]; apply Real.sqrt_le_sqrt
    simp only [spinNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum]
    rw [show ∑ i : Fin 3, ‖errataSpin0 i‖ ^ 2 = 2 from errataSpin0_spec.2.2.2]
    nlinarith [norm_nonneg (colCoeff t j), hc.2]

end Papers.arxiv_2502_08604
