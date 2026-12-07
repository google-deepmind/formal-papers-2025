module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangjun Cho, Fabio V. G. Amaral, Andrei A.
   Klishin, Cassio M. Oishi, Steven L. Brunton, "From STLS to Projection-based Dictionary
   Selection in Sparse Regression for System Identification", arXiv:2512.14404 (v1),
   https://arxiv.org/abs/2512.14404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.PartialDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak-SINDy and PDE-FIND Applications

Formalizes the weak-formulation results from Section 2.5 and Section 2.6 of
`arXiv:2512.14404v1`.

## Main declarations

* `weakSindy_ode_ibp`, `weakSindyPolyTestFn`, `weakSindy_polyTestFn_vanish`,
  `hasDerivAt_weakSindyPolyTestFn`: Weak-SINDy integration by parts and polynomial test functions.
* `spatialCoords`, `timeCoord`, `spatiotemporalDomain`, `setIntegral_mul_partialDerivVec_eq`,
  `weak_pde_find_identity`, `weak_pde_find_linear_system`, `ibp_iteratedDeriv`,
  `weak_pde_find_identity_1d`: spatiotemporal multi-index integration by parts and PDE-FIND weak
  formulation on open domains `Ω ⊆ ℝ^d` (plus 1+1D specialization).

## Source correspondence

* Section 2.5 (lines 392–410): `weakSindy_ode_ibp`, `weakSindyPolyTestFn`,
  `weakSindy_polyTestFn_vanish`, `hasDerivAt_weakSindyPolyTestFn`.
* Section 2.6 (lines 413–437): `spatialCoords`, `timeCoord`, `spatiotemporalDomain`,
  `setIntegral_mul_partialDerivVec_eq`, `weak_pde_find_identity`, `weak_pde_find_linear_system`,
  `ibp_iteratedDeriv`, `weak_pde_find_identity_1d`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Matrix InnerProductSpace Topology Interval NNReal

namespace Papers.arxiv_2512_14404

section WeakSindy

/-- Weak-SINDy ODE integration-by-parts identity: if `φ` vanishes at `a` and `b`, `x` solves
`x' = f(x)` on `Set.uIcc a b`, and the weak integrand is interval integrable, then
`∫ t in a..b, (φ' t • x t + φ t • f (x t)) = 0`. -/
theorem weakSindy_ode_ibp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {φ φ' : ℝ → ℝ} {x : ℝ → E} {f : E → E}
    (hφ : ∀ t ∈ Set.uIcc a b, HasDerivAt φ (φ' t) t)
    (hx : ∀ t ∈ Set.uIcc a b, HasDerivAt x (f (x t)) t)
    (hint : IntervalIntegrable (fun t ↦ φ' t • x t + φ t • f (x t)) volume a b)
    (hφa : φ a = 0) (hφb : φ b = 0) :
    ∫ t in a..b, (φ' t • x t + φ t • f (x t)) = 0 := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ φ s • x s) (φ' t • x t + φ t • f (x t)) t := fun t ht ↦ by
    simpa [add_comm] using (hφ t ht).fun_smul (hx t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hφa, hφb, zero_smul, zero_smul,
    sub_self]

/-- Weak-SINDy ODE integration-by-parts identity under continuity of `φ'` and `f ∘ x` on
`Set.uIcc a b`. -/
theorem weakSindy_ode_ibp_of_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} {φ φ' : ℝ → ℝ} {x : ℝ → E} {f : E → E}
    (hφ : ∀ t ∈ Set.uIcc a b, HasDerivAt φ (φ' t) t)
    (hx : ∀ t ∈ Set.uIcc a b, HasDerivAt x (f (x t)) t)
    (hφ' : ContinuousOn φ' (Set.uIcc a b))
    (hfx : ContinuousOn (f ∘ x) (Set.uIcc a b))
    (hφa : φ a = 0) (hφb : φ b = 0) :
    ∫ t in a..b, (φ' t • x t + φ t • f (x t)) = 0 := by
  have hcontφ : ContinuousOn φ (Set.uIcc a b) :=
    fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt
  have hcontx : ContinuousOn x (Set.uIcc a b) :=
    fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt
  exact weakSindy_ode_ibp hφ hx ((hφ'.smul hcontx).add (hcontφ.smul hfx)).intervalIntegrable
    hφa hφb

/-- Scalar real specialization of `weakSindy_ode_ibp`. -/
theorem weakSindy_ode_ibp_real {a b : ℝ} {φ φ' x f : ℝ → ℝ}
    (hφ : ∀ t ∈ Set.uIcc a b, HasDerivAt φ (φ' t) t)
    (hx : ∀ t ∈ Set.uIcc a b, HasDerivAt x (f (x t)) t)
    (hint : IntervalIntegrable (fun t ↦ φ' t * x t + φ t * f (x t)) volume a b)
    (hφa : φ a = 0) (hφb : φ b = 0) :
    ∫ t in a..b, (φ' t * x t + φ t * f (x t)) = 0 :=
  weakSindy_ode_ibp hφ hx hint hφa hφb

/-- Messenger–Bortz polynomial test function `φ(t) = C * (t - a)^p * (b - t)^q`. -/
def weakSindyPolyTestFn (C a b : ℝ) (p q : ℕ) (t : ℝ) : ℝ :=
  C * (t - a) ^ p * (b - t) ^ q

/-- Definitional equation for `weakSindyPolyTestFn`. -/
theorem weakSindyPolyTestFn_def (C a b : ℝ) (p q : ℕ) :
    weakSindyPolyTestFn C a b p q = fun t ↦ C * (t - a) ^ p * (b - t) ^ q := by rfl

/-- Evaluation of `weakSindyPolyTestFn`. -/
@[simp, grind =]
theorem weakSindyPolyTestFn_apply (C a b : ℝ) (p q : ℕ) (t : ℝ) :
    weakSindyPolyTestFn C a b p q t = C * (t - a) ^ p * (b - t) ^ q := by rfl

/-- Boundary vanishing of `weakSindyPolyTestFn` at `a` and `b` when `1 ≤ p` and `1 ≤ q`. -/
theorem weakSindy_polyTestFn_vanish (C a b : ℝ) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    weakSindyPolyTestFn C a b p q a = 0 ∧ weakSindyPolyTestFn C a b p q b = 0 := by
  have hp0 : p ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  simp [zero_pow hp0, zero_pow hq0]

/-- Explicit derivative of `weakSindyPolyTestFn` everywhere on `ℝ`. -/
theorem hasDerivAt_weakSindyPolyTestFn (C a b : ℝ) (p q : ℕ) (t : ℝ) :
    HasDerivAt (weakSindyPolyTestFn C a b p q)
      (C * ((p : ℝ) * (t - a) ^ (p - 1) * (b - t) ^ q -
        (t - a) ^ p * ((q : ℝ) * (b - t) ^ (q - 1)))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - a) ^ p) ((p : ℝ) * (t - a) ^ (p - 1)) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - a) (1 : ℝ) t := (hasDerivAt_id t).sub_const a
    simpa [mul_one] using hsub.fun_pow p
  have h2 : HasDerivAt (fun s : ℝ ↦ (b - s) ^ q) (-((q : ℝ) * (b - t) ^ (q - 1))) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ b - s) (-1 : ℝ) t := by
      simpa using (hasDerivAt_const t b).fun_sub (hasDerivAt_id t)
    simpa [mul_neg, mul_one] using hsub.fun_pow q
  have hprod := h1.fun_mul h2
  have hconst := hprod.const_mul C
  convert hconst using 1
  · ext s
    simp [mul_assoc]
  · ring

/-- Weak-SINDy ODE integration-by-parts applied to the Messenger–Bortz polynomial test function. -/
theorem weakSindy_ode_ibp_polyTestFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {C a b : ℝ} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {x : ℝ → E} {f : E → E}
    (hx : ∀ t ∈ Set.uIcc a b, HasDerivAt x (f (x t)) t)
    (hfx : ContinuousOn (f ∘ x) (Set.uIcc a b)) :
    ∫ t in a..b,
      ((C * ((p : ℝ) * (t - a) ^ (p - 1) * (b - t) ^ q -
        (t - a) ^ p * ((q : ℝ) * (b - t) ^ (q - 1)))) • x t +
        weakSindyPolyTestFn C a b p q t • f (x t)) = 0 := by
  have hvan := weakSindy_polyTestFn_vanish C a b hp hq
  have hcontDeriv : ContinuousOn (fun t : ℝ ↦
      C * ((p : ℝ) * (t - a) ^ (p - 1) * (b - t) ^ q -
        (t - a) ^ p * ((q : ℝ) * (b - t) ^ (q - 1)))) (Set.uIcc a b) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      C * ((p : ℝ) * (t - a) ^ (p - 1) * (b - t) ^ q -
        (t - a) ^ p * ((q : ℝ) * (b - t) ^ (q - 1)))).continuousOn
  exact weakSindy_ode_ibp_of_continuousOn
    (fun t _ ↦ hasDerivAt_weakSindyPolyTestFn C a b p q t) hx hcontDeriv hfx hvan.1 hvan.2

end WeakSindy

section PdeFind

/-- One-dimensional iterated integration by parts on `[a, b]`: if `ψ` and `g` are `C^k` and
`iteratedDeriv j ψ` vanishes at `a` and `b` for all `j < k`, then
`∫ x in a..b, ψ x * iteratedDeriv k g x = ∫ x in a..b, ((-1 : ℝ)^k * iteratedDeriv k ψ x) * g x`.
-/
theorem ibp_iteratedDeriv (k : ℕ) {a b : ℝ} {ψ g : ℝ → ℝ}
    (hψ : ContDiff ℝ k ψ) (hg : ContDiff ℝ k g)
    (hbdry : ∀ j < k, iteratedDeriv j ψ a = 0 ∧ iteratedDeriv j ψ b = 0) :
    ∫ x in a..b, ψ x * iteratedDeriv k g x =
      ∫ x in a..b, ((-1 : ℝ) ^ k * iteratedDeriv k ψ x) * g x := by
  induction k generalizing ψ with
  | zero =>
    simp
  | succ k ih =>
    have hψ1 : Differentiable ℝ ψ := hψ.differentiable (by simp)
    have hg_k : Differentiable ℝ (iteratedDeriv k g) := hg.differentiable_iteratedDeriv' k
    have hψ_deriv_cont : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
    have hg_deriv_cont : Continuous (deriv (iteratedDeriv k g)) := by
      rw [← iteratedDeriv_succ]
      exact hg.continuous_iteratedDeriv' (k + 1)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := b)
      (fun x _ ↦ hψ1 x |>.hasDerivAt)
      (fun x _ ↦ hg_k x |>.hasDerivAt)
      (hψ_deriv_cont.intervalIntegrable a b)
      (hg_deriv_cont.intervalIntegrable a b)
    have h0 : ψ a = 0 ∧ ψ b = 0 := by
      simpa using hbdry 0 (Nat.zero_lt_succ k)
    have hibp' : ∫ x in a..b, ψ x * iteratedDeriv (k + 1) g x =
        -∫ x in a..b, deriv ψ x * iteratedDeriv k g x := by
      rw [iteratedDeriv_succ, hibp, h0.1, h0.2]
      ring
    have hψ' : ContDiff ℝ k (deriv ψ) := hψ.deriv'
    have hg' : ContDiff ℝ k g := hg.of_le (by exact_mod_cast Nat.le_succ k)
    have hbdry' : ∀ j < k, iteratedDeriv j (deriv ψ) a = 0 ∧ iteratedDeriv j (deriv ψ) b = 0 := by
      intro j hj
      rw [← iteratedDeriv_succ']
      exact hbdry (j + 1) (Nat.succ_lt_succ hj)
    have hih := ih hψ' hg' hbdry'
    rw [hibp', hih, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← iteratedDeriv_succ', pow_succ]
    ring

/-- Weak formulation of the 1+1D PDE-FIND system: integrating against a test function `ψ(x, t)`
vanishing at `t = 0, T` and with spatial derivatives of order `< α s` vanishing at `x = a, b`
transfers time and spatial derivatives onto `ψ`. -/
theorem weak_pde_find_identity_1d {S m : ℕ} {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    {α : Fin S → ℕ} {w : Fin S → Fin m → ℝ} {f : Fin m → ℝ → ℝ} {u ψ : ℝ → ℝ → ℝ}
    (hψ_t : ∀ x ∈ Set.Icc a b, ContDiff ℝ 1 (ψ x))
    (hu_t : ∀ x ∈ Set.Icc a b, ContDiff ℝ 1 (u x))
    (hψ_x : ∀ t ∈ Set.Icc 0 T, ∀ s : Fin S, ContDiff ℝ (α s) (fun ξ ↦ ψ ξ t))
    (hfu_x : ∀ t ∈ Set.Icc 0 T, ∀ s : Fin S, ∀ j : Fin m,
      ContDiff ℝ (α s) (fun ξ ↦ f j (u ξ t)))
    (hcont : ∀ s : Fin S, ∀ j : Fin m,
      ContinuousOn
        (fun p : ℝ × ℝ ↦ ψ p.1 p.2 * iteratedDeriv (α s) (fun ξ ↦ f j (u ξ p.2)) p.1)
        (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hψ_bdry_t : ∀ x ∈ Set.Icc a b, ψ x 0 = 0 ∧ ψ x T = 0)
    (hψ_bdry_x : ∀ t ∈ Set.Icc 0 T, ∀ s : Fin S, ∀ k < α s,
      iteratedDeriv k (fun ξ ↦ ψ ξ t) a = 0 ∧ iteratedDeriv k (fun ξ ↦ ψ ξ t) b = 0)
    (hpde : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T,
      deriv (u x) t = ∑ s : Fin S, ∑ j : Fin m,
        w s j * iteratedDeriv (α s) (fun ξ ↦ f j (u ξ t)) x) :
    -∫ x in a..b, ∫ t in (0 : ℝ)..T, deriv (ψ x) t * u x t =
      ∑ s : Fin S, ∑ j : Fin m, w s j *
        ∫ t in (0 : ℝ)..T, ∫ x in a..b,
          ((-1 : ℝ) ^ α s * iteratedDeriv (α s) (fun ξ ↦ ψ ξ t) x) * f j (u x t) := by
  have huIcc_ab : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have huIcc_0T : Set.uIcc (0 : ℝ) T = Set.Icc 0 T := Set.uIcc_of_le hT
  have hstep1 : -∫ x in a..b, ∫ t in (0 : ℝ)..T, deriv (ψ x) t * u x t =
      ∫ x in a..b, ∫ t in (0 : ℝ)..T, ψ x t * deriv (u x) t := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [huIcc_ab] at hx
    have hψ1 := hψ_t x hx
    have hu1 := hu_t x hx
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := T)
      (fun t _ ↦ (hψ1.differentiable (by simp) t).hasDerivAt)
      (fun t _ ↦ (hu1.differentiable (by simp) t).hasDerivAt)
      ((hψ1.continuous_deriv (by simp)).intervalIntegrable 0 T)
      ((hu1.continuous_deriv (by simp)).intervalIntegrable 0 T)
    have hbd := hψ_bdry_t x hx
    rw [hibp, hbd.1, hbd.2]
    ring
  let F : Fin S → Fin m → ℝ → ℝ → ℝ :=
    fun s j x t ↦ ψ x t * iteratedDeriv (α s) (fun ξ ↦ f j (u ξ t)) x
  have hF_int_t : ∀ s : Fin S, ∀ j : Fin m, ∀ x ∈ Set.Icc a b,
      IntervalIntegrable (fun t ↦ F s j x t) volume 0 T := by
    intro s j x hx
    have hct : ContinuousOn (fun t ↦ F s j x t) (Set.Icc 0 T) := by
      have hmap : Continuous (fun t : ℝ ↦ (x, t)) := continuous_const.prodMk continuous_id
      refine (hcont s j).comp hmap.continuousOn fun t ht ↦ ?_
      exact ⟨hx, ht⟩
    rw [← huIcc_0T] at hct
    exact hct.intervalIntegrable
  have hF_int_prod : ∀ s : Fin S, ∀ j : Fin m,
      IntegrableOn (Function.uncurry (F s j)) (Set.uIoc a b ×ˢ Set.uIoc 0 T) := by
    intro s j
    have hcomp : IntegrableOn (Function.uncurry (F s j)) (Set.Icc a b ×ˢ Set.Icc 0 T) :=
      (hcont s j).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine hcomp.mono_set ?_
    rw [Set.uIoc_of_le hab, Set.uIoc_of_le hT]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hF_int_x : ∀ s : Fin S, ∀ j : Fin m,
      IntervalIntegrable (fun x ↦ ∫ t in (0 : ℝ)..T, F s j x t) volume a b := by
    intro s j
    have hp := hF_int_prod s j
    rw [Set.uIoc_of_le hab, Set.uIoc_of_le hT] at hp
    change Integrable (Function.uncurry (F s j))
      (volume.restrict (Set.Ioc a b ×ˢ Set.Ioc 0 T)) at hp
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hp
    have hleft : Integrable (fun x ↦ ∫ t in Set.Ioc 0 T, F s j x t)
        (volume.restrict (Set.Ioc a b)) := hp.integral_prod_left
    have hleft' : IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T, F s j x t) (Set.Ioc a b) := by
      have heq : (fun x ↦ ∫ t in (0 : ℝ)..T, F s j x t) =
          (fun x ↦ ∫ t in Set.Ioc 0 T, F s j x t) := by
        ext x
        exact intervalIntegral.integral_of_le hT
      rw [heq]
      exact hleft
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hleft'
  have hstep2 : ∫ x in a..b, ∫ t in (0 : ℝ)..T, ψ x t * deriv (u x) t =
      ∑ s : Fin S, ∑ j : Fin m, w s j * ∫ x in a..b, ∫ t in (0 : ℝ)..T, F s j x t := by
    have hin : ∫ x in a..b, ∫ t in (0 : ℝ)..T, ψ x t * deriv (u x) t =
        ∫ x in a..b, ∑ s : Fin S, ∑ j : Fin m, w s j * ∫ t in (0 : ℝ)..T, F s j x t := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [huIcc_ab] at hx
      have hin_t : ∫ t in (0 : ℝ)..T, ψ x t * deriv (u x) t =
          ∫ t in (0 : ℝ)..T, ∑ s : Fin S, ∑ j : Fin m, w s j * F s j x t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [huIcc_0T] at ht
        rw [hpde x hx t ht, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [F]
        ring
      rw [hin_t, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact intervalIntegral.integral_const_mul (w s j) (fun t ↦ F s j x t)
        · intro j _
          exact (hF_int_t s j x hx).const_mul (w s j)
      · intro s _
        have hsum := IntervalIntegrable.sum (Finset.univ : Finset (Fin m))
          (f := fun j t ↦ w s j * F s j x t) fun j _ ↦ (hF_int_t s j x hx).const_mul (w s j)
        convert hsum using 1
        ext t
        simp
    rw [hin, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact intervalIntegral.integral_const_mul (w s j) (fun x ↦ ∫ t in (0 : ℝ)..T, F s j x t)
      · intro j _
        exact (hF_int_x s j).const_mul (w s j)
    · intro s _
      have hsum := IntervalIntegrable.sum (Finset.univ : Finset (Fin m))
        (f := fun j x ↦ w s j * ∫ t in (0 : ℝ)..T, F s j x t)
        fun j _ ↦ (hF_int_x s j).const_mul (w s j)
      convert hsum using 1
      ext x
      simp
  rw [hstep1, hstep2]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [intervalIntegral_intervalIntegral_swap (hF_int_prod s j)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [huIcc_0T] at ht
  exact ibp_iteratedDeriv (α s) (hψ_x t ht s) (hfu_x t ht s j) (hψ_bdry_x t ht s)

/-- Spatial projection `(x₁, …, x_d, t) ↦ (x₁, …, x_d)` from spatiotemporal ambient space
`Fin (d + 1) → ℝ` onto `Fin d → ℝ`. -/
@[expose] def spatialCoords {d : ℕ} (z : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun i ↦ z i.castSucc

/-- Time coordinate `(x₁, …, x_d, t) ↦ t` on spatiotemporal ambient space `Fin (d + 1) → ℝ`. -/
@[expose] def timeCoord {d : ℕ} (z : Fin (d + 1) → ℝ) : ℝ :=
  z (Fin.last d)

/-- Definitional equation for `spatialCoords`. -/
theorem spatialCoords_def {d : ℕ} (z : Fin (d + 1) → ℝ) :
    spatialCoords z = fun i ↦ z i.castSucc := rfl

/-- Definitional equation for `timeCoord`. -/
theorem timeCoord_def {d : ℕ} (z : Fin (d + 1) → ℝ) :
    timeCoord z = z (Fin.last d) := rfl

/-- Spatiotemporal cylinder `Ω × (0, T) ⊆ ℝ^(d + 1)` (`Sec. 2.6`, lines 416–435). -/
def spatiotemporalDomain {d : ℕ} (Ω : Set (Fin d → ℝ)) (T : ℝ) : Set (Fin (d + 1) → ℝ) :=
  {z | spatialCoords z ∈ Ω ∧ timeCoord z ∈ Set.Ioo 0 T}

/-- Membership characterization for `spatiotemporalDomain`. -/
@[simp, grind =]
theorem mem_spatiotemporalDomain {d : ℕ} {Ω : Set (Fin d → ℝ)} {T : ℝ}
    {z : Fin (d + 1) → ℝ} :
    z ∈ spatiotemporalDomain Ω T ↔ spatialCoords z ∈ Ω ∧ timeCoord z ∈ Set.Ioo 0 T :=
  Iff.rfl

/-- `spatiotemporalDomain Ω T` is open whenever `Ω ⊆ ℝ^d` is open. -/
theorem isOpen_spatiotemporalDomain {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) (T : ℝ) :
    IsOpen (spatiotemporalDomain Ω T) := by
  have h1 : Continuous (spatialCoords (d := d)) :=
    continuous_pi fun i ↦ continuous_apply i.castSucc
  have h2 : Continuous (timeCoord (d := d)) := continuous_apply (Fin.last d)
  exact (hΩ.preimage h1).inter (isOpen_Ioo.preimage h2)

/-- `spatiotemporalDomain Ω T` is bounded whenever `Ω ⊆ ℝ^d` is bounded. -/
theorem isBounded_spatiotemporalDomain {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ : Bornology.IsBounded Ω) (T : ℝ) :
    Bornology.IsBounded (spatiotemporalDomain Ω T) := by
  obtain ⟨R₁, hR₁⟩ := hΩ.exists_norm_le
  refine (Metric.isBounded_iff_subset_closedBall (0 : Fin (d + 1) → ℝ)).mpr
    ⟨max R₁ |T|, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (le_max_of_le_right (abs_nonneg T))]
  intro k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · have ht : z (Fin.last d) ∈ Set.Ioo 0 T := hz.2
    have habs : |z (Fin.last d)| ≤ |T| := by
      rw [abs_of_pos ht.1]
      exact (ht.2.le).trans (le_abs_self T)
    simpa [Real.norm_eq_abs] using habs.trans (le_max_right R₁ |T|)
  · have hsp : ‖spatialCoords z‖ ≤ R₁ := hR₁ (spatialCoords z) hz.1
    have hcoord : ‖z i.castSucc‖ ≤ ‖spatialCoords z‖ := norm_le_pi_norm (spatialCoords z) i
    exact (hcoord.trans hsp).trans (le_max_left R₁ |T|)

private lemma tsupport_fderiv_apply_subset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : E → F) (v : E) :
    tsupport (fun x ↦ fderiv ℝ ψ x v) ⊆ tsupport ψ := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
  by_contra hnot
  have hzero : ψ =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hf : fderiv ℝ ψ x = 0 := by
    rw [hzero.fderiv_eq]
    simp
  exact hx (by simp [hf])

private lemma tsupport_partialDerivVec_subset {d : ℕ} (α : MultiIndex d)
    (ψ : (Fin d → ℝ) → ℝ) :
    tsupport (partialDerivVec ℝ α ψ) ⊆ tsupport ψ := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
  by_contra hnot
  have hzero : ψ =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hpd : partialDerivVec ℝ α ψ x = 0 := by
    rw [partialDerivVec_congr_of_eventuallyEq hzero α, partialDerivVec_zero_fun]
  exact hx hpd

private lemma partialDerivVec_single_add_comm {d : ℕ} :
    ∀ (n : ℕ) (β : MultiIndex d), β.degree = n →
      ∀ {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (i : Fin d),
        ContDiffAt ℝ (β.degree + 1 : ℕ) g x →
        partialDerivVec ℝ (Pi.single i 1 + β) g x =
          partialDerivVec ℝ β (fun y ↦ fderiv ℝ g y (Pi.single i 1)) x
  | 0, β, hdeg, g, x, i, hg => by
    have hβ0 : β = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    subst hβ0
    rw [add_zero, partialDerivVec_zero]
    have h0 : partialDerivVec ℝ (0 : MultiIndex d) g = g := funext fun y ↦ partialDerivVec_zero g y
    have h1 := partialDerivVec_single_add i 0 (by simpa using hg)
    rwa [h0] at h1
  | n + 1, β, hdeg, g, x, i, hg => by
    have hβne : β ≠ 0 := fun h ↦ by simp [h] at hdeg
    have hex : ∃ j : Fin d, 0 < β j := by
      by_contra hall
      push Not at hall
      exact hβne (funext fun j ↦ Nat.eq_zero_of_le_zero (hall j))
    rcases hex with ⟨j, hj⟩
    let γ : MultiIndex d := fun k ↦ if k = j then β k - 1 else β k
    have hβeq : β = Pi.single j 1 + γ := by
      ext k
      by_cases hkj : k = j <;> simp [γ, hkj]
      omega
    have hγdeg : γ.degree = n := by
      have hsum := congrArg MultiIndex.degree hβeq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hdeg] at hsum
      omega
    have hg_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (γ.degree + 1 : ℕ) g y := by
      have hle : ((γ.degree + 1 : ℕ) : WithTop ℕ∞) ≤ ((β.degree + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (by omega : γ.degree + 1 ≤ β.degree + 1)
      exact (hg.of_le (m := (γ.degree + 1 : ℕ)) hle).eventually (by simp)
    have hinner : partialDerivVec ℝ (Pi.single i 1 + γ) g =ᶠ[𝓝 x]
        partialDerivVec ℝ γ (fun y ↦ fderiv ℝ g y (Pi.single i 1)) := by
      filter_upwards [hg_nhds] with y hy
      exact partialDerivVec_single_add_comm n γ hγdeg i hy
    have hcd_γ1 : ContDiffAt ℝ (γ.degree + 1 : ℕ) (fun y ↦ fderiv ℝ g y (Pi.single i 1)) x := by
      have hg_fderiv : ContDiffAt ℝ (γ.degree + 1 : ℕ) (fderiv ℝ g) x := by
        refine hg.fderiv_right (m := (γ.degree + 1 : ℕ)) ?_
        norm_cast
        omega
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).contDiff.contDiffAt.comp x hg_fderiv
    have hiγ_deg : (Pi.single i 1 + γ : MultiIndex d).degree + 1 = β.degree + 1 := by
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hdeg, hγdeg]
      ring
    calc partialDerivVec ℝ (Pi.single i 1 + β) g x
        = partialDerivVec ℝ (Pi.single j 1 + (Pi.single i 1 + γ)) g x := by
            rw [hβeq, add_left_comm]
      _ = fderiv ℝ (partialDerivVec ℝ (Pi.single i 1 + γ) g) x (Pi.single j 1) :=
          partialDerivVec_single_add j (Pi.single i 1 + γ) (hiγ_deg ▸ hg)
      _ = fderiv ℝ (partialDerivVec ℝ γ (fun y ↦ fderiv ℝ g y (Pi.single i 1))) x
            (Pi.single j 1) := by rw [hinner.fderiv_eq]
      _ = partialDerivVec ℝ (Pi.single j 1 + γ) (fun y ↦ fderiv ℝ g y (Pi.single i 1)) x :=
          (partialDerivVec_single_add j γ hcd_γ1).symm
      _ = partialDerivVec ℝ β (fun y ↦ fderiv ℝ g y (Pi.single i 1)) x := by rw [← hβeq]

private lemma contDiffOn_partialDerivVec {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {m : ℕ} {α : MultiIndex d} {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiffOn ℝ (α.degree + m : ℕ) g U) :
    ContDiffOn ℝ m (partialDerivVec ℝ α g) U := by
  have h1 : ContDiffOn ℝ m (iteratedFDeriv ℝ α.degree g) U :=
    hU.contDiffOn_iff.mpr fun x hx ↦
      (hg.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right
        (by exact_mod_cast (by omega : m + α.degree ≤ α.degree + m))
  let eval : ContinuousMultilinearMap ℝ (fun _ : Fin α.degree ↦ (Fin d → ℝ)) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.degree ↦ (Fin d → ℝ)) ℝ
      (fun k ↦ Pi.single (α.coordFun k) 1)
  exact eval.contDiff.comp_contDiffOn h1

private lemma integrable_mul_of_continuousOn_of_compactSupport {d : ℕ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) {ϕ h : (Fin d → ℝ) → ℝ}
    (hϕ_cont : Continuous ϕ) (hϕ_cpt : HasCompactSupport ϕ) (hϕ_supp : tsupport ϕ ⊆ U)
    (hh_cont : ContinuousOn h U) :
    Integrable (fun x ↦ ϕ x * h x) := by
  have h1 : ContinuousOn (fun x ↦ ϕ x * h x) U := hϕ_cont.continuousOn.mul hh_cont
  have h2 : ContinuousOn (fun x ↦ ϕ x * h x) (tsupport ϕ)ᶜ := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hunion := h1.union_of_isOpen h2 hU isClosed_closure.isOpen_compl
  have hcov : U ∪ (tsupport ϕ)ᶜ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases hx : x ∈ tsupport ϕ
    · exact Or.inl (hϕ_supp hx)
    · exact Or.inr hx
  rw [hcov] at hunion
  have hglob : Continuous (fun x ↦ ϕ x * h x) := continuousOn_univ.mp hunion
  have hcpt : HasCompactSupport (fun x ↦ ϕ x * h x) :=
    HasCompactSupport.of_support_subset_isCompact hϕ_cpt fun x hx ↦ by
      by_contra hnot
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])
  exact hglob.integrable_of_hasCompactSupport hcpt

private lemma setIntegral_mul_partialDerivVec_eq_aux {d : ℕ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) :
    ∀ (n : ℕ) (α : MultiIndex d), α.degree = n →
      ∀ (ψ g : (Fin d → ℝ) → ℝ),
        ContDiff ℝ α.degree ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ContDiffOn ℝ α.degree g U →
        ∫ z in U, ψ z * partialDerivVec ℝ α g z =
          ∫ z in U, ((-1 : ℝ) ^ α.degree * partialDerivVec ℝ α ψ z) * g z
  | 0, α, hdeg, ψ, g, _, _, _, _ => by
    have hα0 : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    subst hα0
    simp
  | n + 1, α, hdeg, ψ, g, hψ, hψ_cpt, hψ_supp, hg => by
    have hαne : α ≠ 0 := fun h ↦ by simp [h] at hdeg
    have hex : ∃ i : Fin d, 0 < α i := by
      by_contra hall
      push Not at hall
      exact hαne (funext fun i ↦ Nat.eq_zero_of_le_zero (hall i))
    rcases hex with ⟨i, hi⟩
    let β : MultiIndex d := fun k ↦ if k = i then α k - 1 else α k
    have hαeq : α = Pi.single i 1 + β := by
      ext k
      by_cases hki : k = i <;> simp [β, hki]
      omega
    have hβdeg : β.degree = n := by
      have hsum := congrArg MultiIndex.degree hαeq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hdeg] at hsum
      omega
    let g₁ : (Fin d → ℝ) → ℝ := fun y ↦ fderiv ℝ g y (Pi.single i 1)
    have hg_n1 : ContDiffOn ℝ (β.degree + 1 : ℕ) g U := by
      rwa [hβdeg, ← hdeg]
    have hg₁_cd : ContDiffOn ℝ β.degree g₁ U := by
      have hf : ContDiffOn ℝ β.degree (fderiv ℝ g) U :=
        hU.contDiffOn_iff.mpr fun x hx ↦
          (hg_n1.contDiffAt (hU.mem_nhds hx)).fderiv_right (by norm_cast)
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).contDiff.comp_contDiffOn hf
    have hψ_β : ContDiff ℝ β.degree ψ :=
      hψ.of_le (by exact_mod_cast (by rw [hβdeg, hdeg]; exact Nat.le_succ n))
    have heq_g : Set.EqOn (fun z ↦ ψ z * partialDerivVec ℝ α g z)
        (fun z ↦ ψ z * partialDerivVec ℝ β g₁ z) U := by
      intro z hz
      have hcd_at : ContDiffAt ℝ (β.degree + 1 : ℕ) g z := hg_n1.contDiffAt (hU.mem_nhds hz)
      have hpd := partialDerivVec_single_add_comm n β hβdeg i hcd_at
      dsimp only
      rw [← hαeq] at hpd
      rw [hpd]
    have hstep1 : ∫ z in U, ψ z * partialDerivVec ℝ α g z =
        ∫ z in U, ψ z * partialDerivVec ℝ β g₁ z :=
      setIntegral_congr_fun hU.measurableSet heq_g
    have hih := setIntegral_mul_partialDerivVec_eq_aux hU n β hβdeg ψ g₁
      hψ_β hψ_cpt hψ_supp hg₁_cd
    let φ : (Fin d → ℝ) → ℝ := partialDerivVec ℝ β ψ
    have hφ_cd1 : ContDiff ℝ 1 φ := by
      have hψ_cd' : ContDiff ℝ (β.degree + 1 : ℕ) ψ := by
        rwa [hβdeg, ← hdeg]
      have hcd := contDiffOn_partialDerivVec (U := Set.univ) isOpen_univ (m := 1) (α := β)
        (by simpa [contDiffOn_univ] using hψ_cd')
      exact contDiffOn_univ.mp hcd
    have hφ_supp : tsupport φ ⊆ U := (tsupport_partialDerivVec_subset β ψ).trans hψ_supp
    have hφ_cpt : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact hψ_cpt
        (subset_tsupport φ |>.trans (tsupport_partialDerivVec_subset β ψ))
    have hset_lhs : ∫ z in U, ((-1 : ℝ) ^ β.degree * φ z) * g₁ z =
        (-1 : ℝ) ^ β.degree * ∫ z, φ z * fderiv ℝ g z (Pi.single i 1) := by
      have heq_mul : (fun z ↦ ((-1 : ℝ) ^ β.degree * φ z) * g₁ z) =
          fun z ↦ (-1 : ℝ) ^ β.degree * (φ z * fderiv ℝ g z (Pi.single i 1)) := by
        ext z; ring
      rw [heq_mul, integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro z hz
      have hz' : z ∉ tsupport φ := fun h ↦ hz (hφ_supp h)
      simp [image_eq_zero_of_notMem_tsupport hz']
    have hg_cd1 : ContDiffOn ℝ 1 g U := by
      refine hg_n1.of_le ?_
      norm_cast
      omega
    have hg_cont : ContinuousOn g U := hg_cd1.continuousOn
    have hg₁_cont : ContinuousOn g₁ U := hg₁_cd.continuousOn.congr fun _ _ ↦ rfl
    have hint1 : Integrable (fun z ↦ fderiv ℝ φ z (Pi.single i 1) * g z) :=
      integrable_mul_of_continuousOn_of_compactSupport hU
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
          (hφ_cd1.continuous_fderiv one_ne_zero))
        (HasCompactSupport.of_support_subset_isCompact hφ_cpt
          ((subset_tsupport _).trans (tsupport_fderiv_apply_subset φ (Pi.single i 1))))
        ((tsupport_fderiv_apply_subset φ (Pi.single i 1)).trans hφ_supp) hg_cont
    have hint2 : Integrable (fun z ↦ φ z * fderiv ℝ g z (Pi.single i 1)) :=
      integrable_mul_of_continuousOn_of_compactSupport hU
        hφ_cd1.continuous hφ_cpt hφ_supp hg₁_cont
    have hint3 : Integrable (fun z ↦ φ z * g z) :=
      integrable_mul_of_continuousOn_of_compactSupport hU
        hφ_cd1.continuous hφ_cpt hφ_supp hg_cont
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := φ) (g := g) (v := Pi.single i 1)
      hint1 hint2 hint3
      (fun z _ ↦ (hφ_cd1.differentiable one_ne_zero z))
      (fun z hz ↦ (hg_cd1.differentiableOn one_ne_zero z (hφ_supp hz)).differentiableAt
        (hU.mem_nhds (hφ_supp hz)))
    have hset_rhs : (-1 : ℝ) ^ β.degree * (-∫ z, fderiv ℝ φ z (Pi.single i 1) * g z) =
        ∫ z in U, ((-1 : ℝ) ^ α.degree * partialDerivVec ℝ α ψ z) * g z := by
      have hψ_at : ∀ z, ContDiffAt ℝ (β.degree + 1 : ℕ) ψ z := fun z ↦ by
        have hψ' : ContDiff ℝ (β.degree + 1 : ℕ) ψ := by rwa [hβdeg, ← hdeg]
        exact hψ'.contDiffAt
      have heq_f : ∀ z, fderiv ℝ φ z (Pi.single i 1) = partialDerivVec ℝ α ψ z := fun z ↦ by
        dsimp only [φ]
        rw [hαeq]
        exact (partialDerivVec_single_add i β (hψ_at z)).symm
      simp_rw [heq_f]
      have hpow : (-1 : ℝ) ^ α.degree = -((-1 : ℝ) ^ β.degree) := by
        rw [hdeg, hβdeg, pow_succ]
        ring
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
        (f := fun z ↦ partialDerivVec ℝ α ψ z * g z) (fun z hz ↦ by
          have hz' : z ∉ tsupport (partialDerivVec ℝ α ψ) :=
            fun h ↦ hz ((tsupport_partialDerivVec_subset α ψ).trans hψ_supp h)
          simp [image_eq_zero_of_notMem_tsupport hz'])]
      rw [← integral_neg, ← integral_const_mul]
      refine setIntegral_congr_fun hU.measurableSet fun z _ ↦ ?_
      rw [hpow]
      ring
    rw [hstep1, hih, hset_lhs, hibp, hset_rhs]

/-- Multi-index integration by parts on an open domain `U ⊆ ℝ^d`: for any smooth compactly
supported test function `ψ` with `tsupport ψ ⊆ U` and any `C^{|α|}` function `g` on `U`,
`∫ z in U, ψ z * partialDerivVec ℝ α g z = ∫ z in U, ((-1)^|α| * partialDerivVec ℝ α ψ z) * g z`.
-/
theorem setIntegral_mul_partialDerivVec_eq {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (α : MultiIndex d) {ψ g : (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ α.degree ψ) (hψ_cpt : HasCompactSupport ψ) (hψ_supp : tsupport ψ ⊆ U)
    (hg : ContDiffOn ℝ α.degree g U) :
    ∫ z in U, ψ z * partialDerivVec ℝ α g z =
      ∫ z in U, ((-1 : ℝ) ^ α.degree * partialDerivVec ℝ α ψ z) * g z :=
  setIntegral_mul_partialDerivVec_eq_aux hU α.degree α rfl ψ g hψ hψ_cpt hψ_supp hg

/-- Weak formulation of the general `(1 + d)`-dimensional PDE-FIND system (`Sec. 2.6`,
lines 416–435): on an open spatial domain `Ω ⊆ ℝ^d` over `(0, T)` with spatiotemporal
multi-indices `α : Fin S → MultiIndex (d + 1)`, testing against a smooth compactly supported
function `ψ` in `Ω × (0, T)` transfers time and spatiotemporal derivatives onto `ψ`. -/
theorem weak_pde_find_identity {d S m : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) (T : ℝ)
    {α : Fin S → MultiIndex (d + 1)} {w : Fin S → Fin m → ℝ} {f : Fin m → ℝ → ℝ}
    {u ψ : (Fin (d + 1) → ℝ) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ spatiotemporalDomain Ω T)
    (hu : ContDiffOn ℝ 1 u (spatiotemporalDomain Ω T))
    (hfu : ∀ s : Fin S, ∀ j : Fin m,
      ContDiffOn ℝ ((α s).degree : ℕ) (fun z ↦ f j (u z)) (spatiotemporalDomain Ω T))
    (hpde : ∀ z ∈ spatiotemporalDomain Ω T,
      partialDerivVec ℝ (Pi.single (Fin.last d) 1) u z =
        ∑ s : Fin S, ∑ j : Fin m, w s j * partialDerivVec ℝ (α s) (fun y ↦ f j (u y)) z) :
    -∫ z in spatiotemporalDomain Ω T,
        partialDerivVec ℝ (Pi.single (Fin.last d) 1) ψ z * u z =
      ∑ s : Fin S, ∑ j : Fin m, w s j *
        ∫ z in spatiotemporalDomain Ω T,
          ((-1 : ℝ) ^ (α s).degree * partialDerivVec ℝ (α s) ψ z) * f j (u z) := by
  let U := spatiotemporalDomain Ω T
  have hU : IsOpen U := isOpen_spatiotemporalDomain hΩ T
  let e_t : MultiIndex (d + 1) := Pi.single (Fin.last d) 1
  have het_deg : e_t.degree = 1 := MultiIndex.degree_single (Fin.last d) 1
  have hψ_1 : ContDiff ℝ (e_t.degree : ℕ) ψ := by
    rw [het_deg]
    exact hψ.of_le (by simp)
  have hu_1 : ContDiffOn ℝ (e_t.degree : ℕ) u U := by
    rw [het_deg]
    exact hu
  have hibp_t := setIntegral_mul_partialDerivVec_eq hU e_t hψ_1 hψ_cpt hψ_supp hu_1
  rw [het_deg, pow_one] at hibp_t
  have hlhs : -∫ z in U, partialDerivVec ℝ e_t ψ z * u z =
      ∫ z in U, ψ z * partialDerivVec ℝ e_t u z := by
    rw [hibp_t, ← integral_neg]
    refine setIntegral_congr_fun hU.measurableSet fun z _ ↦ ?_
    ring
  have hint_prod : ∀ s : Fin S, ∀ j : Fin m,
      IntegrableOn (fun z ↦ ψ z * partialDerivVec ℝ (α s) (fun y ↦ f j (u y)) z) U := by
    intro s j
    have hcont_pd : ContinuousOn (partialDerivVec ℝ (α s) (fun y ↦ f j (u y))) U :=
      (contDiffOn_partialDerivVec hU (m := 0) (by simpa using hfu s j)).continuousOn
    exact (integrable_mul_of_continuousOn_of_compactSupport hU hψ.continuous hψ_cpt hψ_supp
      hcont_pd).integrableOn
  have hrhs_pde : ∫ z in U, ψ z * partialDerivVec ℝ e_t u z =
      ∑ s : Fin S, ∑ j : Fin m,
        w s j * ∫ z in U, ψ z * partialDerivVec ℝ (α s) (fun y ↦ f j (u y)) z := by
    have heq : Set.EqOn (fun z ↦ ψ z * partialDerivVec ℝ e_t u z)
        (fun z ↦ ∑ s : Fin S, ∑ j : Fin m,
          w s j * (ψ z * partialDerivVec ℝ (α s) (fun y ↦ f j (u y)) z)) U := by
      intro z hz
      dsimp only
      rw [hpde z hz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [setIntegral_congr_fun hU.measurableSet heq, integral_finsetSum]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact integral_const_mul (w s j) _
      · intro j _
        exact (hint_prod s j).const_mul (w s j)
    · intro s _
      exact integrable_finsetSum Finset.univ fun j _ ↦ (hint_prod s j).const_mul (w s j)
  rw [hlhs, hrhs_pde]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hψ_s : ContDiff ℝ ((α s).degree : ℕ) ψ := hψ.of_le (by simp)
  exact setIntegral_mul_partialDerivVec_eq hU (α s) hψ_s hψ_cpt hψ_supp (hfu s j)

/-- Multi-test-function linear system `b = G w` for weak PDE-FIND (`Sec. 2.6`, lines 435–436):
for `k` smooth compactly supported test functions `ψ 0, …, ψ (k - 1)` on `Ω × (0, T)`,
`b ℓ = ∑ s, ∑ j, G ℓ (s, j) * w s j`. -/
theorem weak_pde_find_linear_system {d S m k : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) (T : ℝ)
    {α : Fin S → MultiIndex (d + 1)} {w : Fin S → Fin m → ℝ} {f : Fin m → ℝ → ℝ}
    {u : (Fin (d + 1) → ℝ) → ℝ} {ψ : Fin k → (Fin (d + 1) → ℝ) → ℝ}
    (hψ : ∀ ℓ, ContDiff ℝ ∞ (ψ ℓ)) (hψ_cpt : ∀ ℓ, HasCompactSupport (ψ ℓ))
    (hψ_supp : ∀ ℓ, tsupport (ψ ℓ) ⊆ spatiotemporalDomain Ω T)
    (hu : ContDiffOn ℝ 1 u (spatiotemporalDomain Ω T))
    (hfu : ∀ s : Fin S, ∀ j : Fin m,
      ContDiffOn ℝ ((α s).degree : ℕ) (fun z ↦ f j (u z)) (spatiotemporalDomain Ω T))
    (hpde : ∀ z ∈ spatiotemporalDomain Ω T,
      partialDerivVec ℝ (Pi.single (Fin.last d) 1) u z =
        ∑ s : Fin S, ∑ j : Fin m, w s j * partialDerivVec ℝ (α s) (fun y ↦ f j (u y)) z) :
    let b : Fin k → ℝ := fun ℓ ↦
      -∫ z in spatiotemporalDomain Ω T,
        partialDerivVec ℝ (Pi.single (Fin.last d) 1) (ψ ℓ) z * u z
    let G : Fin k → Fin S × Fin m → ℝ := fun ℓ p ↦
      ∫ z in spatiotemporalDomain Ω T,
        ((-1 : ℝ) ^ (α p.1).degree * partialDerivVec ℝ (α p.1) (ψ ℓ) z) * f p.2 (u z)
    ∀ ℓ : Fin k, b ℓ = ∑ s : Fin S, ∑ j : Fin m, G ℓ (s, j) * w s j := by
  intro b G ℓ
  simpa [b, G, mul_comm] using
    weak_pde_find_identity hΩ T (hψ ℓ) (hψ_cpt ℓ) (hψ_supp ℓ) hu hfu hpde

end PdeFind

end Papers.arxiv_2512_14404
