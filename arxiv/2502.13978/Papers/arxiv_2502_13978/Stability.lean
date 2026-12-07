module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen Lobo, Saravanan Arumugam, "On the
   dynamical evolution of randomness Part A: Random experiments as dynamical systems",
   arXiv:2502.13978 (v2), https://arxiv.org/abs/2502.13978v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2502_13978.Defs
public import Papers.arxiv_2502_13978.Evolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamical Behaviour and Linearized Stability Analysis

This module formalizes the dynamical systems and stability analysis in Section 4 of Lobo and
Arumugam (`arXiv:2502.13978v2`): the reduction of the Malthusian `Λ`-entropy growth equation
`dΛ_σ/dn = h(f, n) Λ_σ` in the two-outcome case `P_H + P_T = 1` to the nonlinear ODE
`dP_H/dn = h(f, n) P_H (1 - P_H)/(1 - 2 P_H)` away from the singularity `P_H = 1/2`, the
equilibrium classification (`P_H^* ∈ {0, 1}` when `h ≠ 0`, and `ln ∏ᵢ fᵢ = m ln n + C` when
`h = 0`), the linearization derivative `h · (1 + 2 P_H^2 - 2 P_H)/(1 - 2 P_H)^2` evaluating to
`h` at both `P_H^* = 0` and `P_H^* = 1`, and the sign analysis on `(0, 1/2)` and `(1/2, 1)`.

## Main declarations

* `Papers.arxiv_2502_13978.twoOutcome_deriv_prod_eq`: derivative of `P_H P_T`.
* `Papers.arxiv_2502_13978.twoOutcome_hasDerivAt_iff_malthusian`: equivalence with the nonlinear
  ODE.
* `Papers.arxiv_2502_13978.twoOutcome_malthusianGrowthRate_eq`: bridge from `Λ_σ` to `P_H` ODE.
* `Papers.arxiv_2502_13978.twoOutcomeProbVectorField_eq_zero_iff`: equilibrium classification.
* `Papers.arxiv_2502_13978.lambdaEntropy_const_of_malthusianGrowthRate_zero`: `h = 0` invariant.
* `Papers.arxiv_2502_13978.hasDerivAt_twoOutcomeProbVectorField`: Jacobian derivative formula.
* `Papers.arxiv_2502_13978.deriv_twoOutcomeProbVectorField_zero`: eigenvalue `h` at `P_H^* = 0`.
* `Papers.arxiv_2502_13978.deriv_twoOutcomeProbVectorField_one`: eigenvalue `h` at `P_H^* = 1`.

## Source correspondence

* `twoOutcome_deriv_prod_eq`: equations (25)–(26) (`main.tex:273-274`).
* `twoOutcome_hasDerivAt_iff_malthusian`, `twoOutcome_malthusianGrowthRate_eq`: equation (27)
  (`main.tex:275`).
* `twoOutcomeProbVectorField_eq_zero_iff`: equation (28) (`main.tex:279-283`).
* `lambdaEntropy_const_of_malthusianGrowthRate_zero`: equation (29) (`main.tex:284-286`).
* `hasDerivAt_twoOutcomeProbVectorField`, `deriv_twoOutcomeProbVectorField_zero`,
  `deriv_twoOutcomeProbVectorField_one`: equation (30) (`main.tex:287-290`).
* `twoOutcomeProbVectorField_neg_of_neg_of_mem_Ioo_left` through
  `twoOutcomeProbVectorField_neg_of_pos_of_mem_Ioo_right`: phase-flow sign analysis
  (`main.tex:292`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_13978

noncomputable section

/-- Product derivative identity `d/ds (P_H(s) P_T(s)) = P_H'(t) (1 - 2 P_H(t))` when
`P_T(s) = 1 - P_H(s)` (`main.tex:273-274`). -/
theorem twoOutcome_deriv_prod_eq {pH pT : ℝ → ℝ} {pH' t : ℝ}
    (hpH : HasDerivAt pH pH' t) (hsum : ∀ s : ℝ, pT s = 1 - pH s) :
    HasDerivAt (fun s ↦ pH s * pT s) (pH' * (1 - 2 * pH t)) t := by
  have hpT : HasDerivAt pT (-pH') t := by
    have h1 : pT = fun s ↦ 1 - pH s := funext hsum
    rw [h1]
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hpH
  have hmul := hpH.fun_mul hpT
  convert hmul using 1
  rw [hsum t]
  ring

/-- Away from the singularity `P_H(t) = 1/2`, the Malthusian growth law
`d/dt (P_H P_T) = h · (P_H P_T)` is equivalent to the nonlinear evolution ODE
`P_H'(t) = h · P_H(t)(1 - P_H(t)) / (1 - 2 P_H(t))` (`main.tex:275`). -/
theorem twoOutcome_hasDerivAt_iff_malthusian {pH pT : ℝ → ℝ} {pH' h t : ℝ}
    (hsum : ∀ s : ℝ, pT s = 1 - pH s) (hsing : pH t ≠ 1 / 2) :
    pH' * (1 - 2 * pH t) = h * (pH t * pT t) ↔
      pH' = twoOutcomeProbVectorField h (pH t) := by
  have hne : 1 - 2 * pH t ≠ 0 := by
    intro hzero
    apply hsing
    linarith
  rw [hsum t, twoOutcomeProbVectorField_apply]
  constructor
  · intro heq
    apply mul_right_cancel₀ hne
    rw [heq, mul_assoc, div_mul_cancel₀ _ hne]
  · intro heq
    rw [heq, mul_assoc, div_mul_cancel₀ _ hne]

/-- Direct derivation of the nonlinear two-outcome probability ODE from the two-outcome
frequency system `f : Fin 2 → ℝ → ℝ` with `f 0 s + f 1 s = s` (`main.tex:271-275`). -/
theorem twoOutcome_malthusianGrowthRate_eq {f : Fin 2 → ℝ → ℝ} {t : ℝ}
    (hsum : ∀ s : ℝ, f 0 s + f 1 s = s)
    (hf : ∀ i : Fin 2, DifferentiableAt ℝ (f i) t)
    (hpos : ∀ i : Fin 2, 0 < f i t) (ht : 0 < t)
    (hsing : empiricalProb (fun i ↦ f i t) t 0 ≠ 1 / 2) :
    deriv (fun s ↦ empiricalProb (fun i ↦ f i s) s 0) t =
      twoOutcomeProbVectorField (malthusianGrowthRate f t)
        (empiricalProb (fun i ↦ f i t) t 0) := by
  let pH : ℝ → ℝ := fun s ↦ empiricalProb (fun i ↦ f i s) s 0
  let pT : ℝ → ℝ := fun s ↦ empiricalProb (fun i ↦ f i s) s 1
  have hpH_eq : pH = fun s ↦ f 0 s / s := by
    ext s
    simp [pH]
  have hpH_diff : DifferentiableAt ℝ pH t := by
    rw [hpH_eq]
    exact (hf 0).div differentiableAt_id ht.ne'
  have hp_sum : ∀ s : ℝ, s ≠ 0 → pH s + pT s = 1 := by
    intro s hs
    have hfin : ∑ i : Fin 2, f i s = s := by
      rw [Fin.sum_univ_two]
      exact hsum s
    simpa [pH, pT, Fin.sum_univ_two] using sum_empiricalProb_eq_one hfin hs
  have hp_prod : ∀ s : ℝ, lambdaEntropy (fun i ↦ f i s) s = pH s * pT s := by
    intro s
    rw [lambdaEntropy_def, Fin.prod_univ_two]
  have hlam_deriv := hasDerivAt_lambdaEntropy (fun i ↦ (hf i).hasDerivAt)
    (fun i ↦ (hpos i).ne') ht.ne'
  rw [← malthusianGrowthRate_def] at hlam_deriv
  have hp_prod_deriv : HasDerivAt (fun s ↦ pH s * pT s)
      (malthusianGrowthRate f t * (pH t * pT t)) t := by
    have heq : (fun s ↦ lambdaEntropy (fun i ↦ f i s) s) = fun s ↦ pH s * pT s :=
      funext hp_prod
    rw [heq, hp_prod t, mul_comm] at hlam_deriv
    exact hlam_deriv
  have hpT_deriv : HasDerivAt pT (-deriv pH t) t := by
    have hev : pT =ᶠ[nhds t] fun s ↦ 1 - pH s := by
      filter_upwards [eventually_ne_nhds ht.ne'] with s hs
      linarith [hp_sum s hs]
    have hsub := (hasDerivAt_const t (1 : ℝ)).fun_sub hpH_diff.hasDerivAt
    rw [zero_sub] at hsub
    exact hsub.congr_of_eventuallyEq hev
  have hp_prod_deriv' : HasDerivAt (fun s ↦ pH s * pT s)
      (deriv pH t * (1 - 2 * pH t)) t := by
    have hmul := hpH_diff.hasDerivAt.fun_mul hpT_deriv
    convert hmul using 1
    have hpTt : pT t = 1 - pH t := by linarith [hp_sum t ht.ne']
    rw [hpTt]
    ring
  have hderiv_eq : deriv pH t * (1 - 2 * pH t) =
      malthusianGrowthRate f t * (pH t * pT t) :=
    hp_prod_deriv'.unique hp_prod_deriv
  have hne : 1 - 2 * pH t ≠ 0 := by
    intro hzero
    apply hsing
    change pH t = 1 / 2
    linarith
  have hpTt : pT t = 1 - pH t := by linarith [hp_sum t ht.ne']
  rw [hpTt] at hderiv_eq
  change deriv pH t = twoOutcomeProbVectorField (malthusianGrowthRate f t) (pH t)
  rw [twoOutcomeProbVectorField_apply]
  apply mul_right_cancel₀ hne
  rw [hderiv_eq, mul_assoc, div_mul_cancel₀ _ hne]

/-- Equilibrium points of the two-outcome evolution equation: away from the singularity `p = 1/2`,
`h · p(1 - p) / (1 - 2p) = 0` iff `h = 0`, `p = 0`, or `p = 1` (`main.tex:279-283`). -/
theorem twoOutcomeProbVectorField_eq_zero_iff {h p : ℝ} (hsing : p ≠ 1 / 2) :
    twoOutcomeProbVectorField h p = 0 ↔ h = 0 ∨ p = 0 ∨ p = 1 := by
  have hne : 1 - 2 * p ≠ 0 := by
    intro hzero
    apply hsing
    linarith
  rw [twoOutcomeProbVectorField_apply]
  simp only [mul_eq_zero, div_eq_zero_iff, hne, or_false, sub_eq_zero]
  constructor
  · rintro (hh | hp0 | hp1)
    · exact Or.inl hh
    · exact Or.inr (Or.inl hp0)
    · exact Or.inr (Or.inr hp1.symm)
  · rintro (hh | hp0 | hp1)
    · exact Or.inl hh
    · exact Or.inr (Or.inl hp0)
    · exact Or.inr (Or.inr hp1.symm)

/-- When the Malthusian growth rate `h(f, t)` vanishes identically on `[a, b]` (`0 < a ≤ b`),
`Λ_σ(t)` is constant on `[a, b]` and `ln ∏ᵢ fᵢ(b) - m ln b = ln ∏ᵢ fᵢ(a) - m ln a`
(`main.tex:284-286`). -/
theorem lambdaEntropy_const_of_malthusianGrowthRate_zero {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hpos : ∀ i : ι, ∀ t ∈ Set.Icc a b, 0 < f i t)
    (hdiff : ∀ i : ι, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (f i) t)
    (hh : ∀ t ∈ Set.Icc a b, malthusianGrowthRate f t = 0) :
    lambdaEntropy (fun i ↦ f i b) b = lambdaEntropy (fun i ↦ f i a) a ∧
      Real.log (∏ i : ι, f i b) - (Fintype.card ι : ℝ) * Real.log b =
        Real.log (∏ i : ι, f i a) - (Fintype.card ι : ℝ) * Real.log a := by
  have hconst : lambdaEntropy (fun i ↦ f i b) b = lambdaEntropy (fun i ↦ f i a) a := by
    rcases hab.eq_or_lt with rfl | hlt
    · rfl
    · have hcont : ContinuousOn (fun s ↦ lambdaEntropy (fun i ↦ f i s) s) (Set.Icc a b) := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
        exact ((hasDerivAt_lambdaEntropy (fun i ↦ (hdiff i t ht).hasDerivAt)
          (fun i ↦ (hpos i t ht).ne') ht_pos.ne').continuousAt).continuousWithinAt
      have hderiv_zero : ∀ t ∈ Set.Ioo a b,
          HasDerivAt (fun s ↦ lambdaEntropy (fun i ↦ f i s) s) 0 t := by
        intro t ht
        have htIcc : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le⟩
        have ht_pos : 0 < t := lt_of_lt_of_le ha htIcc.1
        have hd := hasDerivAt_lambdaEntropy (fun i ↦ (hdiff i t htIcc).hasDerivAt)
          (fun i ↦ (hpos i t htIcc).ne') ht_pos.ne'
        have hht := hh t htIcc
        rw [malthusianGrowthRate_def] at hht
        rw [hht, mul_zero] at hd
        exact hd
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun s ↦ lambdaEntropy (fun i ↦ f i s) s) (fun _ ↦ (0 : ℝ)) hlt hcont hderiv_zero
      have hb_sub_a : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [eq_comm, div_eq_iff hb_sub_a, zero_mul, sub_eq_zero] at hslope
      exact hslope
  refine ⟨hconst, ?_⟩
  have hlog_eq : Real.log (lambdaEntropy (fun i ↦ f i b) b) =
      Real.log (lambdaEntropy (fun i ↦ f i a) a) := congrArg Real.log hconst
  have hprod_a_pos : 0 < ∏ i : ι, f i a :=
    Finset.prod_pos fun i _ ↦ hpos i a ⟨le_rfl, hab⟩
  have hprod_b_pos : 0 < ∏ i : ι, f i b :=
    Finset.prod_pos fun i _ ↦ hpos i b ⟨hab, le_rfl⟩
  rw [lambdaEntropy_eq_prod_div_pow,
    Real.log_div hprod_b_pos.ne' (pow_ne_zero _ (lt_of_lt_of_le ha hab).ne'),
    Real.log_pow, lambdaEntropy_eq_prod_div_pow,
    Real.log_div hprod_a_pos.ne' (pow_ne_zero _ ha.ne'), Real.log_pow] at hlog_eq
  exact hlog_eq

/-- Linearization derivative of the two-outcome probability vector field with respect to `p`
away from `p = 1/2` (`main.tex:287`). -/
theorem hasDerivAt_twoOutcomeProbVectorField (h : ℝ) {p : ℝ} (hsing : p ≠ 1 / 2) :
    HasDerivAt (twoOutcomeProbVectorField h)
      (h * ((1 + 2 * p ^ 2 - 2 * p) / (1 - 2 * p) ^ 2)) p := by
  have hne : 1 - 2 * p ≠ 0 := by
    intro hzero
    apply hsing
    linarith
  have hnum : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 * (1 - p) + p * (0 - 1)) p :=
    (hasDerivAt_id p).fun_mul ((hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p))
  have hden : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (0 - 2 * 1) p :=
    (hasDerivAt_const p (1 : ℝ)).fun_sub ((hasDerivAt_id p).const_mul (2 : ℝ))
  have hquot := (hnum.fun_div hden hne).const_mul h
  have hfun : twoOutcomeProbVectorField h =
      fun x : ℝ ↦ h * (x * (1 - x) / (1 - 2 * x)) :=
    twoOutcomeProbVectorField_def h
  rw [hfun]
  convert hquot using 1
  field_simp
  ring

/-- At the boundary equilibrium `P_H^* = 0`, the linearized growth rate equals `h`
(`main.tex:288`). -/
theorem deriv_twoOutcomeProbVectorField_zero (h : ℝ) :
    deriv (twoOutcomeProbVectorField h) 0 = h := by
  have hd := hasDerivAt_twoOutcomeProbVectorField h (p := 0) (by norm_num)
  rw [hd.deriv]
  norm_num

/-- At the boundary equilibrium `P_H^* = 1`, the linearized growth rate equals `h`
(`main.tex:289`). -/
theorem deriv_twoOutcomeProbVectorField_one (h : ℝ) :
    deriv (twoOutcomeProbVectorField h) 1 = h := by
  have hd := hasDerivAt_twoOutcomeProbVectorField h (p := 1) (by norm_num)
  rw [hd.deriv]
  norm_num

/-- On `(0, 1/2)`, when `h < 0`, the vector field is strictly negative (flow decays toward `0`)
(`main.tex:292`). -/
theorem twoOutcomeProbVectorField_neg_of_neg_of_mem_Ioo_left {h p : ℝ}
    (hh : h < 0) (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    twoOutcomeProbVectorField h p < 0 := by
  rw [twoOutcomeProbVectorField_apply]
  have hnum : 0 < p * (1 - p) := mul_pos hp.1 (by linarith [hp.2])
  have hden : 0 < 1 - 2 * p := by linarith [hp.2]
  exact mul_neg_of_neg_of_pos hh (div_pos hnum hden)

/-- On `(0, 1/2)`, when `0 < h`, the vector field is strictly positive (flow moves away from `0`
toward `1/2`) (`main.tex:292`). -/
theorem twoOutcomeProbVectorField_pos_of_pos_of_mem_Ioo_left {h p : ℝ}
    (hh : 0 < h) (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < twoOutcomeProbVectorField h p := by
  rw [twoOutcomeProbVectorField_apply]
  have hnum : 0 < p * (1 - p) := mul_pos hp.1 (by linarith [hp.2])
  have hden : 0 < 1 - 2 * p := by linarith [hp.2]
  exact mul_pos hh (div_pos hnum hden)

/-- On `(1/2, 1)`, when `h < 0`, the vector field is strictly positive (flow grows toward `1`)
(`main.tex:292`). -/
theorem twoOutcomeProbVectorField_pos_of_neg_of_mem_Ioo_right {h p : ℝ}
    (hh : h < 0) (hp : p ∈ Set.Ioo ((1 : ℝ) / 2) 1) :
    0 < twoOutcomeProbVectorField h p := by
  rw [twoOutcomeProbVectorField_apply]
  have hnum : 0 < p * (1 - p) := mul_pos (by linarith [hp.1]) (by linarith [hp.2])
  have hden : 1 - 2 * p < 0 := by linarith [hp.1]
  exact mul_pos_of_neg_of_neg hh (div_neg_of_pos_of_neg hnum hden)

/-- On `(1/2, 1)`, when `0 < h`, the vector field is strictly negative (flow moves away from `1`
toward `1/2`) (`main.tex:292`). -/
theorem twoOutcomeProbVectorField_neg_of_pos_of_mem_Ioo_right {h p : ℝ}
    (hh : 0 < h) (hp : p ∈ Set.Ioo ((1 : ℝ) / 2) 1) :
    twoOutcomeProbVectorField h p < 0 := by
  rw [twoOutcomeProbVectorField_apply]
  have hnum : 0 < p * (1 - p) := mul_pos (by linarith [hp.1]) (by linarith [hp.2])
  have hden : 1 - 2 * p < 0 := by linarith [hp.1]
  exact mul_neg_of_pos_of_neg hh (div_neg_of_pos_of_neg hnum hden)

end

end Papers.arxiv_2502_13978
