module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vrabel, "Piecewise Linear
   Approximation and PID Control Optimization for Nonlinear Systems", arXiv:2501.00820,
   https://arxiv.org/abs/2501.00820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Banach Contraction, Differential Grönwall Inequality, and Companion First-Order System

Formalizes Section 2 (Banach Contraction Principle and Theorem 2) and the
companion first-order reduction (Equations (2)–(3) and Lemma 4) from `arXiv:2501.00820`
(`ms.tex`, lines 143–284).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal

namespace Papers.arxiv_2501_00820

/-! ### Section 2: Banach Contraction Principle and Differential Grönwall Inequality -/

/-- **Banach Contraction Principle** (Section 2, `ms.tex` lines 145–152): every contraction
`T : X → X` with factor `c ∈ [0, 1)` on a nonempty complete metric space `(X, d)` has a unique
fixed point. -/
theorem banach_contraction_principle {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hT : ∀ x y : X, dist (T x) (T y) ≤ c * dist x y) :
    ∃! xstar : X, T xstar = xstar := by
  let cnn : ℝ≥0 := ⟨c, hc0⟩
  have hcw : ContractingWith cnn T :=
    ⟨by exact_mod_cast hc1, LipschitzWith.of_dist_le_mul fun x y ↦ hT x y⟩
  exact ⟨hcw.fixedPoint T, hcw.fixedPoint_isFixedPt, fun y hy ↦ hcw.fixedPoint_unique hy⟩

/-- **Differential Grönwall Inequality** (Section 2, Theorem 2, `ms.tex` lines 154–164): for an
arbitrary-sign continuous solution `w` on `[a, b]` with interior derivative
`w'` satisfying `w'(t) ≤ f(t) * w(t) + g(t)` on `(a, b)` for continuous `f, g` on `[a, b]`,
`w(t) ≤ w(a) exp (∫ s in a..t, f s) + ∫ s in a..t, g s * exp (∫ τ in s..t, f τ)` for all
`t ∈ [a, b]`. -/
theorem gronwall_differential_ineq {a b : ℝ} (hab : a ≤ b) {w w' f g : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b))
    (hw' : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hineq : ∀ t ∈ Ioo a b, w' t ≤ f t * w t + g t) :
    ∀ t ∈ Icc a b,
      w t ≤ w a * Real.exp (∫ s in a..t, f s) +
        ∫ s in a..t, g s * Real.exp (∫ τ in s..t, f τ) := by
  intro t ht
  have hfInt : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hgInt : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  let F : ℝ → ℝ := fun r ↦ ∫ s in a..r, f s
  have hF_cont : ContinuousOn F (Icc a b) := by
    simpa only [F, uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hfInt left_mem_uIcc
  have hF_deriv : ∀ r ∈ Ioo a b, HasDerivAt F (f r) r := fun r hr ↦
    intervalIntegral.integral_hasDerivAt_right
      (hfInt.mono_set
        (by rw [uIcc_of_le hab, uIcc_of_le hr.1.le]; exact Icc_subset_Icc le_rfl hr.2.le))
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hf.continuousAt (Icc_mem_nhds hr.1 hr.2))
  let q : ℝ → ℝ := fun s ↦ g s * Real.exp (-F s)
  have hq_cont : ContinuousOn q (Icc a b) :=
    hg.mul ((Real.continuous_exp.comp continuous_neg).comp_continuousOn hF_cont)
  have hqInt : IntervalIntegrable q volume a b := hq_cont.intervalIntegrable_of_Icc hab
  let Q : ℝ → ℝ := fun r ↦ ∫ s in a..r, q s
  have hQ_cont : ContinuousOn Q (Icc a b) := by
    simpa only [Q, uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hqInt left_mem_uIcc
  have hQ_deriv : ∀ r ∈ Ioo a b, HasDerivAt Q (q r) r := fun r hr ↦
    intervalIntegral.integral_hasDerivAt_right
      (hqInt.mono_set
        (by rw [uIcc_of_le hab, uIcc_of_le hr.1.le]; exact Icc_subset_Icc le_rfl hr.2.le))
      ((hq_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hq_cont.continuousAt (Icc_mem_nhds hr.1 hr.2))
  let H : ℝ → ℝ := fun r ↦ w r * Real.exp (-F r) - Q r
  have hH_cont : ContinuousOn H (Icc a b) :=
    (hw.mul ((Real.continuous_exp.comp continuous_neg).comp_continuousOn hF_cont)).sub hQ_cont
  have hH_deriv : ∀ r ∈ Ioo a b, HasDerivAt H
      ((w' r - f r * w r - g r) * Real.exp (-F r)) r := fun r hr ↦ by
    have hE := (hF_deriv r hr).neg.exp
    convert ((hw' r hr).mul hE).sub (hQ_deriv r hr) using 1
    simp only [q, Pi.neg_apply]
    ring
  have hH_anti : AntitoneOn H (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun r ↦ (w' r - f r * w r - g r) * Real.exp (-F r)) (convex_Icc a b) hH_cont ?_ ?_
    · intro r hr
      exact (hH_deriv r (by simpa only [interior_Icc] using hr)).hasDerivWithinAt
    · intro r hr
      have hr' : r ∈ Ioo a b := by simpa only [interior_Icc] using hr
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hineq r hr']) (Real.exp_pos _).le
  have hHa_eq : H a = w a := by
    simp only [H, F, Q, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one,
      sub_zero]
  have hHt_le : H t ≤ w a := hHa_eq ▸ hH_anti (left_mem_Icc.mpr hab) ht ht.1
  have hmul : w t * Real.exp (-F t) ≤ w a + Q t := by linarith
  have hscaled := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (F t)).le
  have hleft : (w t * Real.exp (-F t)) * Real.exp (F t) = w t := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hright_int : Q t * Real.exp (F t) =
      ∫ s in a..t, g s * Real.exp (∫ τ in s..t, f τ) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Icc a b := (uIcc_subset_Icc (left_mem_Icc.mpr hab) ht) hs
    have hsub : F t - F s = ∫ τ in s..t, f τ := by
      simpa only [F] using intervalIntegral.integral_interval_sub_left
        (hfInt.mono_set (by rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2))
        (hfInt.mono_set
          (by rw [uIcc_of_le hab, uIcc_of_le hs_mem.1]; exact Icc_subset_Icc le_rfl hs_mem.2))
    dsimp only [q]
    rw [mul_assoc, ← Real.exp_add, ← sub_eq_neg_add, hsub]
  rw [hleft, add_mul, hright_int] at hscaled
  exact hscaled

/-- Variant of `gronwall_differential_ineq` assuming `DifferentiableOn ℝ w (Icc a b)` and pointwise
inequality for `deriv w` on `(a, b)` (matching `ms.tex` Theorem 2). -/
theorem gronwall_differential_ineq_of_differentiableOn {a b : ℝ} (hab : a ≤ b) {w f g : ℝ → ℝ}
    (hw : DifferentiableOn ℝ w (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hineq : ∀ t ∈ Ioo a b, deriv w t ≤ f t * w t + g t) :
    ∀ t ∈ Icc a b,
      w t ≤ w a * Real.exp (∫ s in a..t, f s) +
        ∫ s in a..t, g s * Real.exp (∫ τ in s..t, f τ) :=
  gronwall_differential_ineq hab hw.continuousOn
    (fun _ ht ↦ (hw.differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt) hf hg hineq

/-! ### Section 3: Companion First-Order System and Lemma 4 -/

/-- State jet `ȳ(t) = (y(t), y'(t), ..., y^(n-1)(t))` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def stateJet (n : ℕ) (y : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ iteratedDeriv i.1 y t)

@[simp]
theorem stateJet_apply (n : ℕ) (y : ℝ → ℝ) (t : ℝ) (i : Fin n) :
    stateJet n y t i = iteratedDeriv i.1 y t := rfl

/-- Companion first-order vector field `\tilde f : ℝ^n → ℝ^n` associated to `f : ℝ^n → ℝ`,
defined by `(x₂, ..., xₙ, -f(x))` (`ms.tex` Equation (3)). -/
def companionField (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩ else -f x)

@[simp]
theorem companionField_apply_lt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : i.1 + 1 < n) :
    companionField n f x i = x ⟨i.1 + 1, hi⟩ := by
  simp [companionField, hi]

@[simp]
theorem companionField_apply_last {n : ℕ} (hn : 0 < n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    companionField n f x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = -f x := by
  have hnot : ¬ ((n - 1 : ℕ) + 1 < n) := by omega
  simp [companionField, hnot]

/-- Companion forcing vector `\tilde u(t) = (0, ..., 0, u(t))` in `EuclideanSpace ℝ (Fin n)`. -/
def companionInput (n : ℕ) (u : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if h : 0 < n then EuclideanSpace.single ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ (u t) else 0

@[simp]
theorem companionInput_apply_of_lt {n : ℕ} (hn : 0 < n) (u : ℝ → ℝ) (t : ℝ) {i : Fin n}
    (hi : i.1 + 1 < n) :
    companionInput n u t i = 0 := by
  have hne : i ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [companionInput, hn, hne]

@[simp]
theorem companionInput_apply_last {n : ℕ} (hn : 0 < n) (u : ℝ → ℝ) (t : ℝ) :
    companionInput n u t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = u t := by
  simp [companionInput, hn]

theorem norm_companionInput {n : ℕ} (hn : 0 < n) (u : ℝ → ℝ) (t : ℝ) :
    ‖companionInput n u t‖ = |u t| := by
  simp [companionInput, hn, Real.norm_eq_abs]

theorem continuous_companionInput {n : ℕ} {u : ℝ → ℝ} (hu : Continuous u) :
    Continuous (companionInput n u) := by
  by_cases hn : 0 < n
  · have heq : companionInput n u = fun t ↦
        (EuclideanSpace.equiv (Fin n) ℝ).symm
          (Pi.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (u t)) := by
      ext t i
      simp [companionInput, hn, EuclideanSpace.single, PiLp.single_apply]
    rw [heq]
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    by_cases hi : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    · subst hi; simpa using hu
    · simp [Pi.single_eq_of_ne hi, continuous_const]
  · have heq : companionInput n u = fun _ ↦ 0 := by
      ext t i; simp [companionInput, hn]
    rw [heq]; exact continuous_const

theorem continuous_companionField {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) : Continuous (companionField n f) := by
  have heq : companionField n f = fun x ↦
      (EuclideanSpace.equiv (Fin n) ℝ).symm
        (fun i : Fin n ↦ if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩ else -f x) := rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  by_cases hi : i.1 + 1 < n
  · simp only [dite_eq_left hi]
    exact (EuclideanSpace.proj (⟨i.1 + 1, hi⟩ : Fin n)).continuous
  · simp only [dite_eq_right hi]
    exact hf.neg

/-- Lipschitz constant `\tilde L = \sqrt{(n - 1) + L^2}` for the companion vector field. -/
def companionLipConst (n : ℕ) (L : ℝ) : ℝ :=
  Real.sqrt (((n - 1 : ℕ) : ℝ) + L ^ 2)

theorem companionLipConst_nonneg (n : ℕ) (L : ℝ) : 0 ≤ companionLipConst n L :=
  Real.sqrt_nonneg _

theorem companionLipConst_one (L : ℝ) (hL : 0 ≤ L) : companionLipConst 1 L = L := by
  simp [companionLipConst, Real.sqrt_sq hL]

theorem companionLipConst_pos {n : ℕ} {L : ℝ} (hdeg : 1 < n ∨ 0 < L) :
    0 < companionLipConst n L := by
  rw [companionLipConst, Real.sqrt_pos]
  rcases hdeg with hn2 | hLpos
  · have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn2
    linarith [sq_nonneg L]
  · have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- **Lemma 4** (`ms.tex` lines 279–284, Appendix A lines 1372–1414): if `f : ℝ^n → ℝ` is
globally `L`-Lipschitz (`L ≥ 0`, `n ≥ 1`), then `companionField n f` is globally
`\tilde L`-Lipschitz with `\tilde L = \sqrt{(n - 1) + L^2}`. -/
theorem lipschitzWith_companionField {n : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : ℝ} (hf : ∀ x y : EuclideanSpace ℝ (Fin n), |f x - f y| ≤ L * ‖x - y‖) :
    ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖companionField n f x - companionField n f y‖ ≤ companionLipConst n L * ‖x - y‖ := by
  intro x y
  have hsq : ‖companionField n f x - companionField n f y‖ ^ 2 ≤
      (((n - 1 : ℕ) : ℝ) + L ^ 2) * ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsplit : (∑ i : Fin n, ‖(companionField n f x - companionField n f y) i‖ ^ 2) =
        (∑ i ∈ Finset.univ.erase ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩,
          ‖(companionField n f x - companionField n f y) i‖ ^ 2) +
        ‖(companionField n f x - companionField n f y) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩),
        add_comm]
    rw [hsplit]
    have hlast :
        ‖(companionField n f x - companionField n f y) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩‖ ^ 2 ≤
          L ^ 2 * ‖x - y‖ ^ 2 := by
      rw [PiLp.sub_apply, companionField_apply_last hn, companionField_apply_last hn,
        Real.norm_eq_abs, show -f x - -f y = -(f x - f y) by ring, abs_neg]
      calc |f x - f y| ^ 2 ≤ (L * ‖x - y‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hf x y) 2
        _ = L ^ 2 * ‖x - y‖ ^ 2 := by ring
    have hinit : (∑ i ∈ Finset.univ.erase ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩,
        ‖(companionField n f x - companionField n f y) i‖ ^ 2) ≤
        ((n - 1 : ℕ) : ℝ) * ‖x - y‖ ^ 2 := by
      have hterm : ∀ i ∈ Finset.univ.erase ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩,
          ‖(companionField n f x - companionField n f y) i‖ ^ 2 ≤ ‖x - y‖ ^ 2 := fun i hi ↦ by
        have hne : i ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Finset.ne_of_mem_erase hi
        have hlt : i.1 + 1 < n := by
          have : i.1 ≠ n - 1 := fun heq ↦ hne (Fin.ext heq)
          omega
        rw [PiLp.sub_apply, companionField_apply_lt f x hlt, companionField_apply_lt f y hlt,
          ← PiLp.sub_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (x - y) ⟨i.1 + 1, hlt⟩) 2
      have hcard :
          (Finset.univ.erase (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n)).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      exact (Finset.sum_le_sum hterm).trans_eq (by
        rw [Finset.sum_const, hcard, nsmul_eq_mul])
    linarith
  have hrhs_nn : 0 ≤ companionLipConst n L * ‖x - y‖ :=
    mul_nonneg (companionLipConst_nonneg n L) (norm_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nn]
  refine Real.sqrt_le_sqrt (hsq.trans_eq ?_)
  rw [mul_pow, companionLipConst, Real.sq_sqrt (by positivity)]

/-- Equivalence between `n`-th order scalar ODE solutions `y : ℝ → ℝ` of
`y^(n) + f(ȳ) = u` with zero initial conditions `y^(k)(0) = 0` (`k < n`) and solutions
`Y : ℝ → ℝ^n` of the companion first-order ODE `Y' = \tilde f(Y) + \tilde u` with `Y(0) = 0`. -/
theorem scalar_ode_of_companion_ode {n : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) {u : ℝ → ℝ} (hu_cont : Continuous u)
    {Y : ℝ → EuclideanSpace ℝ (Fin n)} (hY0 : Y 0 = 0)
    (hY : ∀ t : ℝ, HasDerivAt Y (companionField n f (Y t) + companionInput n u t) t) :
    let y : ℝ → ℝ := fun t ↦ Y t ⟨0, hn⟩
    ContDiff ℝ n y ∧
      (∀ k : ℕ, k < n → iteratedDeriv k y 0 = 0) ∧
      (∀ t : ℝ, stateJet n y t = Y t) ∧
      (∀ t : ℝ, iteratedDeriv n y t + f (stateJet n y t) = u t) := by
  intro y
  have hY_cont : Continuous Y := continuous_iff_continuousAt.mpr fun t ↦ (hY t).continuousAt
  have hcoord_deriv : ∀ (i : Fin n) (t : ℝ),
      HasDerivAt (fun s ↦ Y s i)
        ((companionField n f (Y t) + companionInput n u t) i) t := fun i t ↦ by
    have hpi : HasDerivAt (fun s ↦ (EuclideanSpace.equiv (Fin n) ℝ (Y s)))
        (EuclideanSpace.equiv (Fin n) ℝ (companionField n f (Y t) + companionInput n u t)) t :=
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
        t (hY t)
    exact hasDerivAt_pi.mp hpi i
  have hshift : ∀ k : ℕ, ∀ (hk : k < n) (t : ℝ),
      iteratedDeriv k y t = Y t ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk t; simp [y]
    | succ k ih =>
      intro hk t
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hfun : iteratedDeriv k y = fun s ↦ Y s ⟨k, hk'⟩ := funext (ih hk')
      rw [iteratedDeriv_succ, hfun]
      have hd := hcoord_deriv ⟨k, hk'⟩ t
      have hlt : (⟨k, hk'⟩ : Fin n).1 + 1 < n := hk
      have heq := hd.deriv
      rw [PiLp.add_apply, companionField_apply_lt f (Y t) hlt,
        companionInput_apply_of_lt hn u t hlt, add_zero] at heq
      exact heq
  have hstate : ∀ t : ℝ, stateJet n y t = Y t := fun t ↦ by
    ext i; rw [stateJet_apply]; exact hshift i.1 i.2 t
  have hlast_deriv : ∀ t : ℝ, HasDerivAt (iteratedDeriv (n - 1) y) (-f (Y t) + u t) t := fun t ↦ by
    have hfun : iteratedDeriv (n - 1) y = fun s ↦ Y s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
      funext (hshift (n - 1) (Nat.sub_lt hn zero_lt_one))
    rw [hfun]
    simpa [companionField_apply_last hn, companionInput_apply_last hn] using
      hcoord_deriv ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ t
  have hode : ∀ t : ℝ, iteratedDeriv n y t + f (stateJet n y t) = u t := fun t ↦ by
    have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    have hd := (hlast_deriv t).deriv
    rw [← iteratedDeriv_succ, hn_eq] at hd
    rw [hd, hstate t]
    ring
  have hcd_aux : ∀ k m : ℕ, ∀ (hm : m < n), m + k ≤ n →
      ContDiff ℝ k (fun t ↦ Y t ⟨m, hm⟩) := by
    intro k
    induction k with
    | zero =>
      intro m hm _
      rw [Nat.cast_zero, contDiff_zero]
      exact (EuclideanSpace.proj ⟨m, hm⟩).continuous.comp hY_cont
    | succ k ih =>
      intro m hm hmk
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hcoord_deriv ⟨m, hm⟩ t).differentiableAt, by simp, ?_⟩
      by_cases hm1 : m + 1 < n
      · have hder : deriv (fun t ↦ Y t ⟨m, hm⟩) = fun t ↦ Y t ⟨m + 1, hm1⟩ := by
          ext t
          have hd := (hcoord_deriv ⟨m, hm⟩ t).deriv
          rwa [PiLp.add_apply, companionField_apply_lt f (Y t) hm1,
            companionInput_apply_of_lt hn u t hm1, add_zero] at hd
        rw [hder]
        exact ih (m + 1) hm1 (by omega)
      · have hk0 : k = 0 := by omega
        have hmlast : m = n - 1 := by omega
        subst hk0 hmlast
        have hder : deriv (fun t ↦ Y t ⟨n - 1, hm⟩) = fun t ↦ -f (Y t) + u t := by
          ext t
          have hd := (hcoord_deriv ⟨n - 1, hm⟩ t).deriv
          simpa [companionField_apply_last hn, companionInput_apply_last hn] using hd
        rw [Nat.cast_zero, contDiff_zero, hder]
        exact (hf_cont.comp hY_cont).neg.add hu_cont
  refine ⟨hcd_aux n 0 hn (by omega), fun k hk ↦ ?_, hstate, hode⟩
  rw [hshift k hk 0, hY0]; rfl

/-- Converse reduction: any `C^n` scalar solution `y : ℝ → ℝ` of `y^(n) + f(ȳ) = u` with
zero initial conditions `y^(k)(0) = 0` (`k < n`) produces a solution `stateJet n y` of the
companion first-order ODE `Y' = \tilde f(Y) + \tilde u` with `Y(0) = 0`. -/
theorem companion_ode_of_scalar_ode {n : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {u y : ℝ → ℝ} (hy_cd : ContDiff ℝ n y)
    (hy0 : ∀ k : ℕ, k < n → iteratedDeriv k y 0 = 0)
    (hode : ∀ t : ℝ, iteratedDeriv n y t + f (stateJet n y t) = u t) :
    stateJet n y 0 = 0 ∧
      ∀ t : ℝ, HasDerivAt (stateJet n y)
        (companionField n f (stateJet n y t) + companionInput n u t) t := by
  refine ⟨by ext i; rw [stateJet_apply]; exact hy0 i.1 i.2, fun t ↦ ?_⟩
  have hproj : ∀ i : Fin n, HasDerivAt (fun s ↦ stateJet n y s i)
      ((companionField n f (stateJet n y t) + companionInput n u t) i) t := fun i ↦ by
    simp only [stateJet_apply, PiLp.add_apply]
    by_cases hi : i.1 + 1 < n
    · rw [companionField_apply_lt f (stateJet n y t) hi, companionInput_apply_of_lt hn u t hi,
        add_zero, stateJet_apply]
      have hd := (hy_cd.differentiable_iteratedDeriv i.1 (by exact_mod_cast i.2) t).hasDerivAt
      simpa only [← iteratedDeriv_succ] using hd
    · have hilast : i.1 = n - 1 := by omega
      have hsub : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext hilast
      rw [hsub, companionField_apply_last hn, companionInput_apply_last hn]
      have hn_eq : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel hn
      have hlt : (n - 1 : ℕ) < n := Nat.sub_lt hn zero_lt_one
      have hd := (hy_cd.differentiable_iteratedDeriv (n - 1) (by exact_mod_cast hlt) t).hasDerivAt
      rw [← iteratedDeriv_succ, hn_eq] at hd
      convert hd using 1
      linarith [hode t]
  have heq : stateJet n y = fun s ↦
      (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ stateJet n y s i) := by
    ext s i; rfl
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_pi.mpr hproj))

end Papers.arxiv_2501_00820

end
