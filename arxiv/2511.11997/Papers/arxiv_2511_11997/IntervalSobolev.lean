module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Foganholo Biazetto,
Mirko Fiacchini, Christophe Prieur, and Gustavo Artur de Andrade, "Imitation Learning with
Safety and L2 Stability Certificates for Boundary Control of Reaction-Diffusion PDEs",
arXiv:2511.11997 (v1), https://arxiv.org/abs/2511.11997. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.MeasureTheory.Function.Lp.CastMeasure

/-!
# Hilbert Space $L^2(0, 1)$ and Sobolev Spaces $H^1(0, 1), H^2(0, 1)$

Provides the unit-interval Hilbert space `L2UnitInterval` and Sobolev spaces
`IntervalH1`, `IntervalH2` with continuous representatives and endpoint traces used by
`SturmLiouvilleLifting`.
-/

public section

namespace Papers.arxiv_2511_11997

open MeasureTheory Set intervalIntegral
open scoped Real Interval ENNReal

/-- Lebesgue measure restricted to the closed unit interval $[0, 1]$. -/
noncomputable def unitIntervalMeasure : Measure ℝ := volume.restrict (Icc 0 1)

theorem unitIntervalMeasure_def : unitIntervalMeasure = volume.restrict (Icc 0 1) := by rfl

/-- Equality of `unitIntervalMeasure` with Lebesgue measure restricted to $(0, 1)$. -/
theorem unitIntervalMeasure_eq_Ioo :
    unitIntervalMeasure = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [unitIntervalMeasure_def]
  exact Measure.restrict_congr_set Ioo_ae_eq_Icc.symm

/-- The restricted Lebesgue measure on $[0, 1]$ is finite. -/
instance instIsFiniteMeasureUnitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]; exact isFiniteMeasure_restrict.2 (by simp)

/-- The real Hilbert space $L^2(0, 1)$ of square-integrable functions on $[0, 1]$. -/
abbrev L2UnitInterval : Type := Lp ℝ 2 unitIntervalMeasure

/-- The $L^2(0, 1)$ inner product of two square-integrable functions agrees with their interval
integral $\int_0^1 f(x) g(x)\,dx$. -/
theorem inner_toLp_unitIntervalMeasure {f g : ℝ → ℝ}
    (hf : MemLp f 2 unitIntervalMeasure) (hg : MemLp g 2 unitIntervalMeasure) :
    @inner ℝ L2UnitInterval _ (hf.toLp f) (hg.toLp g) = ∫ x in (0 : ℝ)..1, f x * g x := by
  rw [L2.inner_def]
  have hae : (fun x ↦ @inner ℝ ℝ _ (hf.toLp f x) (hg.toLp g x)) =ᵐ[unitIntervalMeasure]
      fun x ↦ f x * g x := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp [hfx, hgx, mul_comm]
  rw [integral_congr_ae hae, unitIntervalMeasure_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- Inner product in $L^2(0, 1)$ expressed via the interval integral of `Lp` representatives. -/
theorem inner_l2UnitInterval_eq_integral (f g : L2UnitInterval) :
    @inner ℝ L2UnitInterval _ f g = ∫ x in (0 : ℝ)..1, f x * g x := by
  have h1 : @inner ℝ L2UnitInterval _ f g =
      ∫ x, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x ∂unitIntervalMeasure := by
    rw [L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])
  let fn : ℝ → ℝ := fun x ↦ (f : ℝ → ℝ) x * (g : ℝ → ℝ) x
  have h2 : ∫ x, fn x ∂unitIntervalMeasure = ∫ x in Icc (0 : ℝ) 1, fn x := by
    rw [unitIntervalMeasure_def]
  rw [h1]
  change ∫ x, fn x ∂unitIntervalMeasure = ∫ x in (0 : ℝ)..1, f x * g x
  rw [h2, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- Open unit interval $(0, 1) \subset \mathbb{R}$. -/
abbrev IntervalDomain01 : TopologicalSpace.Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- First-order real Sobolev space $H^1(0, 1) = W^{1,2}(0, 1)$. -/
abbrev IntervalH1 : Type := TauCeti.W1p volume IntervalDomain01 2

/-- Second-order real Sobolev space $H^2(0, 1) = W^{2,2}(0, 1)$. -/
abbrev IntervalH2 : Type := TauCeti.Wkp volume IntervalDomain01 2 2

/-- Isometric equivalence between $L^2((0, 1))$ and `L2UnitInterval`. -/
noncomputable def unitIntervalL2EquivIoo :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ≃ₗᵢ[ℝ] L2UnitInterval :=
  TauCeti.castLpₗᵢ (𝕜 := ℝ) unitIntervalMeasure_eq_Ioo.symm

@[simp]
theorem ae_eq_coeFn_unitIntervalL2EquivIoo
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (unitIntervalL2EquivIoo f : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f := by
  filter_upwards with x
  exact TauCeti.coeFn_castLpₗᵢ unitIntervalMeasure_eq_Ioo.symm f x

/-- Continuous embedding $H^1(0, 1) \to L^2(0, 1)$. -/
noncomputable def h1ToL2 : IntervalH1 →L[ℝ] L2UnitInterval :=
  unitIntervalL2EquivIoo.toLinearIsometry.toContinuousLinearMap.comp
    (TauCeti.W1p.valueL (E := ℝ) (mu := volume) (Omega := IntervalDomain01) (p := 2))

theorem h1ToL2_apply (v : IntervalH1) :
    h1ToL2 v = unitIntervalL2EquivIoo (TauCeti.W1p.value v) := by
  simpa [h1ToL2] using congrArg unitIntervalL2EquivIoo (TauCeti.W1p.valueL_apply v)

/-- Continuous representative on $[0, 1]$ of an $H^1(0, 1)$ function. -/
noncomputable def h1ValRep : IntervalH1 →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one

theorem h1ValRep_def :
    h1ValRep = TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one := by rfl

theorem h1ValRep_eq_iff (v : IntervalH1) (f : C(Icc (0 : ℝ) 1, ℝ)) :
    h1ValRep v = f ↔ (TauCeti.W1p.value v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      fun t ↦ f (projIcc 0 1 zero_le_one t) :=
  TauCeti.W1p.intervalRepresentativeL_eq_iff (p := (2 : ℝ≥0∞)) zero_lt_one v f

theorem absolutelyContinuousOnInterval_h1ValRep (v : IntervalH1) :
    AbsolutelyContinuousOnInterval (fun x ↦ h1ValRep v (projIcc 0 1 zero_le_one x)) 0 1 :=
  TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL (p := (2 : ℝ≥0∞))
    zero_lt_one v

theorem ae_hasDerivAt_h1ValRep (v : IntervalH1) :
    ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun t ↦ h1ValRep v (projIcc 0 1 zero_le_one t))
        (TauCeti.W1p.gradient v x) x :=
  TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL (p := (2 : ℝ≥0∞)) zero_lt_one v

/-- Endpoint evaluation at $x = 0$ for $H^1(0, 1)$. -/
noncomputable def h1Val0 (u : IntervalH1) : ℝ :=
  h1ValRep u ⟨0, left_mem_Icc.2 zero_le_one⟩

theorem h1Val0_def (u : IntervalH1) :
    h1Val0 u = h1ValRep u ⟨0, left_mem_Icc.2 zero_le_one⟩ := by rfl

/-- Endpoint evaluation at $x = 1$ for $H^1(0, 1)$. -/
noncomputable def h1Val1 (u : IntervalH1) : ℝ :=
  h1ValRep u ⟨1, right_mem_Icc.2 zero_le_one⟩

theorem h1Val1_def (u : IntervalH1) :
    h1Val1 u = h1ValRep u ⟨1, right_mem_Icc.2 zero_le_one⟩ := by rfl

/-- First-order $H^1(0, 1)$ component of an $H^2(0, 1)$ function. -/
noncomputable def h2Lower : IntervalH2 →L[ℝ] IntervalH1 :=
  TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := IntervalDomain01) (p := 2) 1

theorem h2Lower_apply (u : IntervalH2) :
    h2Lower u = TauCeti.Wkp.lowerOrder 1 u := by
  dsimp only [h2Lower]; exact TauCeti.Wkp.lowerOrderL_apply 1 u

/-- Value of $u \in H^2(0, 1)$ in `L2UnitInterval`. -/
noncomputable def h2ValLp : IntervalH2 →L[ℝ] L2UnitInterval :=
  h1ToL2.comp h2Lower

theorem h2ValLp_apply (u : IntervalH2) : h2ValLp u = h1ToL2 (h2Lower u) := by rfl

/-- Continuous representative on $[0, 1]$ of $u \in H^2(0, 1)$. -/
noncomputable def h2ValRep : IntervalH2 →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) := h1ValRep.comp h2Lower

theorem h2ValRep_apply (u : IntervalH2) : h2ValRep u = h1ValRep (h2Lower u) := by rfl

/-- First weak derivative $u' \in H^1(0, 1)$ of $u \in H^2(0, 1)$. -/
noncomputable def h2Deriv : IntervalH2 →L[ℝ] IntervalH1 :=
  (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := IntervalDomain01) (p := 2) 0).comp
    (TauCeti.Wkp.lineDerivL (mu := volume) (Omega := IntervalDomain01) (p := 2) (1 : ℝ) 1)

theorem h2Deriv_def :
    h2Deriv = (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := IntervalDomain01) (p := 2) 0).comp
      (TauCeti.Wkp.lineDerivL (mu := volume) (Omega := IntervalDomain01) (p := 2) (1 : ℝ) 1) := by
  rfl

/-- Continuous representative on $[0, 1]$ of the first derivative $u'$ for $u \in H^2(0, 1)$. -/
noncomputable def h2DerivRep : IntervalH2 →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) := h1ValRep.comp h2Deriv

theorem h2DerivRep_apply (u : IntervalH2) : h2DerivRep u = h1ValRep (h2Deriv u) := by rfl

/-- Weak second derivative $u'' \in L^2((0, 1))$ of $u \in H^2(0, 1)$. -/
noncomputable def h2SecondDeriv :
    IntervalH2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (TauCeti.W1p.gradientL (mu := volume) (Omega := IntervalDomain01) (p := 2)).comp h2Deriv

theorem h2SecondDeriv_apply (u : IntervalH2) :
    h2SecondDeriv u = TauCeti.W1p.gradient (h2Deriv u) := by
  dsimp only [h2SecondDeriv, ContinuousLinearMap.comp_apply]
  exact TauCeti.W1p.gradientL_apply (h2Deriv u)

/-- Endpoint value $u(0)$ for $u \in H^2(0, 1)$. -/
noncomputable def h2Val0 (u : IntervalH2) : ℝ := h2ValRep u ⟨0, left_mem_Icc.2 zero_le_one⟩

theorem h2Val0_def (u : IntervalH2) :
    h2Val0 u = h2ValRep u ⟨0, left_mem_Icc.2 zero_le_one⟩ := by rfl

/-- Endpoint value $u(1)$ for $u \in H^2(0, 1)$. -/
noncomputable def h2Val1 (u : IntervalH2) : ℝ := h2ValRep u ⟨1, right_mem_Icc.2 zero_le_one⟩

theorem h2Val1_def (u : IntervalH2) :
    h2Val1 u = h2ValRep u ⟨1, right_mem_Icc.2 zero_le_one⟩ := by rfl

theorem h1Val0_h2Lower (u : IntervalH2) : h1Val0 (h2Lower u) = h2Val0 u := by
  dsimp [h1Val0, h2Val0, h2ValRep]

theorem h1Val1_h2Lower (u : IntervalH2) : h1Val1 (h2Lower u) = h2Val1 u := by
  dsimp [h1Val1, h2Val1, h2ValRep]

/-- Endpoint derivative trace $u'(0)$ for $u \in H^2(0, 1)$. -/
noncomputable def h2Deriv0 (u : IntervalH2) : ℝ := h2DerivRep u ⟨0, left_mem_Icc.2 zero_le_one⟩

theorem h2Deriv0_def (u : IntervalH2) :
    h2Deriv0 u = h2DerivRep u ⟨0, left_mem_Icc.2 zero_le_one⟩ := by rfl

/-- Endpoint derivative trace $u'(1)$ for $u \in H^2(0, 1)$. -/
noncomputable def h2Deriv1 (u : IntervalH2) : ℝ := h2DerivRep u ⟨1, right_mem_Icc.2 zero_le_one⟩

theorem h2Deriv1_def (u : IntervalH2) :
    h2Deriv1 u = h2DerivRep u ⟨1, right_mem_Icc.2 zero_le_one⟩ := by rfl

theorem h1ToL2_val_ae_eq_rep (v : IntervalH1) :
    (h1ToL2 v : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      fun x ↦ h1ValRep v (projIcc 0 1 zero_le_one x) := by
  have h1 : (h1ToL2 v : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      TauCeti.W1p.value v := by
    change (unitIntervalL2EquivIoo (TauCeti.W1p.valueL v) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] _
    rw [TauCeti.W1p.valueL_apply]
    exact ae_eq_coeFn_unitIntervalL2EquivIoo (TauCeti.W1p.value v)
  have h2 : (TauCeti.W1p.value v : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      fun x ↦ h1ValRep v (projIcc 0 1 zero_le_one x) := by
    rw [unitIntervalMeasure_eq_Ioo]
    exact (TauCeti.W1p.intervalRepresentativeL_eq_iff (p := (2 : ℝ≥0∞)) zero_lt_one v
      (h1ValRep v)).mp rfl
  exact h1.trans h2

theorem h2Deriv_value_ae_eq_gradient (u : IntervalH2) :
    (TauCeti.W1p.value (h2Deriv u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      TauCeti.W1p.gradient (h2Lower u) := by
  have hw1 : TauCeti.HasWeakLineDerivOn volume IntervalDomain01
      (TauCeti.Wkp.value 2 u) (TauCeti.W1p.value (h2Deriv u)) (1 : ℝ) := by
    have hld := TauCeti.Wkp.hasWeakLineDerivOn_lineDerivL (mu := volume)
      (Omega := IntervalDomain01) (p := (2 : ℝ≥0∞)) (1 : ℝ) 1 u
    have hval : TauCeti.Wkp.value 1 (TauCeti.Wkp.lineDerivL (1 : ℝ) 1 u) =
        TauCeti.W1p.value (h2Deriv u) := by
      dsimp only [h2Deriv, ContinuousLinearMap.comp_apply]
      rw [TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_zero, TauCeti.Wkp.value_one]
    rwa [hval] at hld
  have hw2 : TauCeti.HasWeakLineDerivOn volume IntervalDomain01
      (TauCeti.Wkp.value 2 u) (TauCeti.W1p.gradient (h2Lower u)) (1 : ℝ) := by
    have hwf := (TauCeti.W1p.hasWeakFDerivOn (h2Lower u)).hasWeakLineDerivOn (1 : ℝ)
    have hlo : h2Lower u = TauCeti.Wkp.lowerOrder 1 u := by
      dsimp only [h2Lower]; exact TauCeti.Wkp.lowerOrderL_apply 1 u
    have hvl : (TauCeti.W1p.value (h2Lower u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
        TauCeti.Wkp.value 2 u := by
      rw [hlo, TauCeti.Wkp.value_lowerOrder_one u]
    refine (hwf.congr_ae hvl).congr_ae_deriv ?_
    filter_upwards with x
    simp
  exact hw1.ae_eq hw2

theorem h2DerivRep_ae_eq_gradient (u : IntervalH2) :
    (fun x ↦ h2DerivRep u (projIcc 0 1 zero_le_one x)) =ᵐ[volume.restrict (Ioo 0 1)]
      TauCeti.W1p.gradient (h2Lower u) := by
  have h1 : (TauCeti.W1p.value (h2Deriv u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      fun x ↦ h2DerivRep u (projIcc 0 1 zero_le_one x) :=
    (TauCeti.W1p.intervalRepresentativeL_eq_iff (p := (2 : ℝ≥0∞)) zero_lt_one (h2Deriv u)
      (h2DerivRep u)).mp rfl
  exact h1.symm.trans (h2Deriv_value_ae_eq_gradient u)

theorem h2ValLp_val_ae_eq_rep (u : IntervalH2) :
    (h2ValLp u : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      fun x ↦ h2ValRep u (projIcc 0 1 zero_le_one x) := by
  rw [h2ValLp_apply, h2ValRep_apply]
  exact h1ToL2_val_ae_eq_rep (h2Lower u)

/-- Square-integrability on $[0, 1]$ of any function continuous on $[0, 1]$. -/
theorem memLp_unitIntervalMeasure_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) : MemLp f 2 unitIntervalMeasure := by
  rw [unitIntervalMeasure_def, memLp_two_iff_integrable_sq
    (hf.aestronglyMeasurable measurableSet_Icc)]
  exact (hf.pow 2).integrableOn_Icc

end Papers.arxiv_2511_11997
