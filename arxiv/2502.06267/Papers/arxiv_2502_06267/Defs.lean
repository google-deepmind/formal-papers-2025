module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Gavish, Guy Katriel, "Optimal
   regulation in a periodic environment: insights from a simple model", arXiv:2502.06267 (v2),
   https://arxiv.org/abs/2502.06267v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
import Mathlib.Order.Filter.AtTopBot.Field
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Periodic Optimal Regulation: Core Carriers, Problem Formulation, and ODE Foundations

This module formalizes the core definitions, spaces, data assumptions, periodic state operator,
cost functional, and ODE foundations of Gavish and Katriel, *"Optimal regulation in a periodic
environment: insights from a simple model"* (`arXiv:2502.06267v2`, Sections 1–3 and Appendix A).

## Main declarations

- `PeriodicStieltjes`: cumulative effort profiles $\alpha \in \mathcal{M}(T)$, built on Mathlib's
  `StieltjesFunction ℝ` with $\alpha(0) = 0$ and $\alpha(t + T) = \alpha(t) + \alpha(T)$,
  together with `PeriodicStieltjes.measure`, `PeriodicStieltjes.activeSupport`,
  `PeriodicStieltjes.convexComb`, and `PeriodicStieltjes.effortFromDensity`.
- `IsExistenceData`, `IsRegularData`, `IsPiecewiseRegularData`: the paper's standing assumptions
  for existence/uniqueness, continuous regularity, and piecewise-continuous data.
- `costRatio`, `jumpDiscontinuitySet`, `upwardJumps`, `downwardJumps`: the ratio $\varphi = c / w$
  and its discontinuity/jump sets $D$, $D_+$, and $D_-$.
- `stateOp`, `periodicKernel`, `costFunctional`, `IsOptimal`: the state operator
  $\mathcal{S}[\alpha]$, kernel $K(t, r)$, cost functional $\Phi[\alpha]$, and optimization problem.
- `stateOp_periodic`, `stateOp_eq_kernel_integral`, `stateOp_nonneg`, `stateOp_le_bound`:
  periodicity, Green's kernel representation on $[0, T]$, nonnegativity, and uniform $L^\infty$
  bound for $\mathcal{S}[\alpha]$.

## Source correspondence

- `PeriodicControl_preprint.tex`, §1.2 (`\label{eq:aper}`–`\label{prob:main}`):
  `PeriodicStieltjes`, `stateOp`, `periodicKernel`, `costFunctional`, `IsOptimal`,
  `stateOp_periodic`, `stateOp_eq_kernel_integral`, `stateOp_nonneg`, `stateOp_le_bound`.
- `PeriodicControl_preprint.tex`, §2: `IsExistenceData`.
- `PeriodicControl_preprint.tex`, §3:
  `PeriodicStieltjes.mem_activeSupport_iff`, `IsRegularData`, `IsPiecewiseRegularData`,
  `costRatio`, `jumpDiscontinuitySet`, `upwardJumps`, `downwardJumps`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for `lemma:pc` and `prop:sd`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology ENNReal

namespace Papers.arxiv_2502_06267

/-! ### Cumulative effort profiles $\mathcal{M}(T)$ -/

/-- A $T$-periodic cumulative effort profile $\alpha \in \mathcal{M}(T)$: a right-continuous
monotone nondecreasing function $\alpha : \mathbb{R} \to \mathbb{R}$ (bundled as a
`StieltjesFunction ℝ`) normalized at $\alpha(0) = 0$ with periodic increment
$\alpha(t + T) = \alpha(t) + \alpha(T)$. -/
@[ext]
structure PeriodicStieltjes (T : ℝ) where
  /-- The underlying monotone right-continuous Stieltjes function. -/
  toStieltjes : StieltjesFunction ℝ
  /-- Normalization at $t = 0$. -/
  apply_zero' : toStieltjes 0 = 0
  /-- Quasi-periodicity of the cumulative effort function. -/
  add_period' : ∀ t : ℝ, toStieltjes (t + T) = toStieltjes t + toStieltjes T

namespace PeriodicStieltjes

instance instCoeFun (T : ℝ) : CoeFun (PeriodicStieltjes T) (fun _ ↦ ℝ → ℝ) where
  coe α := α.toStieltjes

lemma ext_apply {T : ℝ} {α β : PeriodicStieltjes T} (h : ∀ t : ℝ, α t = β t) : α = β := by
  ext t
  exact h t

@[simp]
lemma apply_zero {T : ℝ} (α : PeriodicStieltjes T) : α 0 = 0 := α.apply_zero'

lemma add_period {T : ℝ} (α : PeriodicStieltjes T) (t : ℝ) : α (t + T) = α t + α T :=
  α.add_period' t

lemma mono {T : ℝ} (α : PeriodicStieltjes T) : Monotone α := α.toStieltjes.mono

lemma right_continuous {T : ℝ} (α : PeriodicStieltjes T) (t : ℝ) :
    ContinuousWithinAt α (Ici t) t := α.toStieltjes.right_continuous t

lemma rightLim_eq {T : ℝ} (α : PeriodicStieltjes T) (t : ℝ) : rightLim α t = α t :=
  α.toStieltjes.rightLim_eq t

lemma sub_period {T : ℝ} (α : PeriodicStieltjes T) (t : ℝ) : α (t - T) = α t - α T := by
  have h := α.add_period (t - T)
  rw [sub_add_cancel] at h
  linarith

lemma add_nsmul_period {T : ℝ} (α : PeriodicStieltjes T) (t : ℝ) (n : ℕ) :
    α (t + n * T) = α t + n * α T := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [show t + (n + 1 : ℝ) * T = (t + n * T) + T by ring, α.add_period, ih]
    ring

lemma add_zsmul_period {T : ℝ} (α : PeriodicStieltjes T) (t : ℝ) (k : ℤ) :
    α (t + k * T) = α t + k * α T := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show t + ((k : ℝ) + 1) * T = (t + (k : ℝ) * T) + T by ring, α.add_period, ih]
    ring
  | pred k ih =>
    push_cast at ih ⊢
    rw [show t + (-(k : ℝ) - 1) * T = (t + (-(k : ℝ)) * T) - T by ring, α.sub_period, ih]
    ring

lemma nonneg_of_nonneg {T : ℝ} (α : PeriodicStieltjes T) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ α t := by
  simpa using α.mono ht

lemma apply_le_of_le_period {T : ℝ} (α : PeriodicStieltjes T) {t : ℝ} (ht : t ≤ T) :
    α t ≤ α T := α.mono ht

lemma le_apply_period_of_mem_Icc {T : ℝ} (α : PeriodicStieltjes T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    α t ∈ Icc 0 (α T) :=
  ⟨α.nonneg_of_nonneg ht.1, α.apply_le_of_le_period ht.2⟩

lemma abs_le_of_mem_Icc {T : ℝ} (α : PeriodicStieltjes T)
    {t : ℝ} (ht : t ∈ Icc 0 T) : |α t| ≤ α T := by
  have hmem := α.le_apply_period_of_mem_Icc ht
  rw [abs_of_nonneg hmem.1]
  exact hmem.2

/-- The Lebesgue–Stieltjes Borel measure $\mu_\alpha$ associated to $\alpha \in \mathcal{M}(T)$. -/
def measure {T : ℝ} (α : PeriodicStieltjes T) : Measure ℝ := α.toStieltjes.measure

lemma measure_def {T : ℝ} (α : PeriodicStieltjes T) :
    α.measure = α.toStieltjes.measure := by rfl

instance instIsLocallyFiniteMeasure {T : ℝ} (α : PeriodicStieltjes T) :
    IsLocallyFiniteMeasure α.measure := by
  rw [measure_def]
  infer_instance

lemma measure_Ioc {T : ℝ} (α : PeriodicStieltjes T) (a b : ℝ) :
    α.measure (Ioc a b) = ENNReal.ofReal (α b - α a) := by
  rw [measure_def]
  exact α.toStieltjes.measure_Ioc a b

lemma measure_Ico {T : ℝ} (α : PeriodicStieltjes T) (a b : ℝ) :
    α.measure (Ico a b) = ENNReal.ofReal (leftLim α b - leftLim α a) := by
  rw [measure_def]
  exact α.toStieltjes.measure_Ico a b

lemma measure_Ioo {T : ℝ} (α : PeriodicStieltjes T) (a b : ℝ) :
    α.measure (Ioo a b) = ENNReal.ofReal (leftLim α b - α a) := by
  rw [measure_def]
  exact α.toStieltjes.measure_Ioo

lemma measure_Icc {T : ℝ} (α : PeriodicStieltjes T) (a b : ℝ) :
    α.measure (Icc a b) = ENNReal.ofReal (α b - leftLim α a) := by
  rw [measure_def]
  exact α.toStieltjes.measure_Icc a b

lemma measure_singleton {T : ℝ} (α : PeriodicStieltjes T) (a : ℝ) :
    α.measure {a} = ENNReal.ofReal (α a - leftLim α a) := by
  rw [measure_def]
  exact α.toStieltjes.measure_singleton a

lemma measure_Ioc_zero_period {T : ℝ} (α : PeriodicStieltjes T) :
    α.measure (Ioc 0 T) = ENNReal.ofReal (α T) := by
  simp [measure_Ioc]

lemma measure_Ioc_add_period {T : ℝ} (α : PeriodicStieltjes T) (a b : ℝ) :
    α.measure (Ioc (a + T) (b + T)) = α.measure (Ioc a b) := by
  simp [measure_Ioc, α.add_period]

lemma measure_map_add_period {T : ℝ} (α : PeriodicStieltjes T) :
    Measure.map (fun t ↦ t + T) α.measure = α.measure := by
  have hloc : IsLocallyFiniteMeasure (Measure.map (fun t ↦ t + T) α.measure) := by
    refine ⟨fun x ↦ ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
    rw [Measure.map_apply (continuous_add_const T).measurable measurableSet_Ioo]
    have hsub : (fun t ↦ t + T) ⁻¹' Ioo (x - 1) (x + 1) ⊆ Ioc (x - 1 - T) (x + 1 - T) := by
      intro y hy
      simp only [mem_preimage, mem_Ioo] at hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine (measure_mono hsub).trans_lt ?_
    rw [α.measure_Ioc]
    exact ENNReal.ofReal_lt_top
  refine Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_
  rw [Measure.map_apply (continuous_add_const T).measurable measurableSet_Ioc]
  have hpre : (fun t ↦ t + T) ⁻¹' Ioc a b = Ioc (a - T) (b - T) := by
    ext t
    simp [sub_lt_iff_lt_add, le_sub_iff_add_le]
  rw [hpre, α.measure_Ioc, α.sub_period, α.sub_period, sub_sub_sub_cancel_right, α.measure_Ioc]

lemma measure_preimage_add_period {T : ℝ} (α : PeriodicStieltjes T) {s : Set ℝ}
    (hs : MeasurableSet s) : α.measure ((fun t ↦ t + T) ⁻¹' s) = α.measure s := by
  rw [← Measure.map_apply (continuous_add_const T).measurable hs, α.measure_map_add_period]

/-- The support $\Omega(\alpha) = \mathrm{supp}(\mu_\alpha)$ of the measure $\mu_\alpha$. -/
def activeSupport {T : ℝ} (α : PeriodicStieltjes T) : Set ℝ := α.measure.support

lemma activeSupport_def {T : ℝ} (α : PeriodicStieltjes T) :
    α.activeSupport = α.measure.support := by rfl

lemma isClosed_activeSupport {T : ℝ} (α : PeriodicStieltjes T) : IsClosed α.activeSupport := by
  rw [activeSupport_def]
  exact Measure.isClosed_support

lemma mem_activeSupport_iff {T : ℝ} (α : PeriodicStieltjes T) (t : ℝ) :
    t ∈ α.activeSupport ↔ ∀ ε > 0, 0 < α (t + ε) - α (t - ε) := by
  rw [activeSupport_def, Metric.nhds_basis_ball.mem_measureSupport]
  constructor
  · intro h ε hε
    have hpos : 0 < α.measure (Metric.ball t ε) := h ε hε
    have hsub : Metric.ball t ε ⊆ Ioc (t - ε) (t + ε) := by
      intro x hx
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      exact ⟨by linarith, by linarith⟩
    have hpos' : 0 < α.measure (Ioc (t - ε) (t + ε)) := hpos.trans_le (measure_mono hsub)
    rw [measure_Ioc, ENNReal.ofReal_pos] at hpos'
    exact hpos'
  · intro h ε hε
    have hsub : Ioc (t - ε / 2) (t + ε / 2) ⊆ Metric.ball t ε := by
      intro x hx
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [measure_Ioc, ENNReal.ofReal_pos]
    exact h (ε / 2) (half_pos hε)

lemma add_period_mem_activeSupport_iff {T : ℝ} (α : PeriodicStieltjes T) (t : ℝ) :
    t + T ∈ α.activeSupport ↔ t ∈ α.activeSupport := by
  simp only [mem_activeSupport_iff]
  have heq : ∀ ε : ℝ, α (t + T + ε) - α (t + T - ε) = α (t + ε) - α (t - ε) := fun ε ↦ by
    rw [show t + T + ε = (t + ε) + T by ring, show t + T - ε = (t - ε) + T by ring,
      α.add_period, α.add_period]
    ring
  simp_rw [heq]

lemma add_zsmul_period_mem_activeSupport_iff {T : ℝ} (α : PeriodicStieltjes T)
    (t : ℝ) (k : ℤ) : t + k * T ∈ α.activeSupport ↔ t ∈ α.activeSupport := by
  simp only [mem_activeSupport_iff]
  have heq : ∀ ε : ℝ, α (t + k * T + ε) - α (t + k * T - ε) = α (t + ε) - α (t - ε) :=
    fun ε ↦ by
      rw [show t + k * T + ε = (t + ε) + k * T by ring,
        show t + k * T - ε = (t - ε) + k * T by ring, α.add_zsmul_period, α.add_zsmul_period]
      ring
  simp_rw [heq]

lemma eqOn_Ico_of_Ioo_subset_compl_activeSupport {T : ℝ} (α : PeriodicStieltjes T)
    {a b : ℝ} (hsub : Ioo a b ⊆ α.activeSupportᶜ) : EqOn α (fun _ ↦ α a) (Ico a b) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rfl
  have hmeas0 : α.measure (Ioo a b) = 0 :=
    measure_mono_null hsub (Measure.measure_compl_support (μ := α.measure))
  rw [measure_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hmeas0
  have hle : α x ≤ leftLim α b := α.mono.le_leftLim hx.2
  have hge : α a ≤ α x := α.mono hx.1
  linarith

lemma eventually_eq_const_of_notMem_activeSupport {T : ℝ} (α : PeriodicStieltjes T)
    {t : ℝ} (ht : t ∉ α.activeSupport) : ∀ᶠ s in 𝓝 t, α s = α t := by
  have hopen : IsOpen α.activeSupportᶜ := α.isClosed_activeSupport.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t ht
  have hsub : Ioo (t - ε) (t + ε) ⊆ α.activeSupportᶜ := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hconst := α.eqOn_Ico_of_Ioo_subset_compl_activeSupport hsub
  have heq : α (t - ε) = α t := (hconst ⟨by linarith, by linarith⟩).symm
  filter_upwards [Ioo_mem_nhds (by linarith : t - ε < t) (by linarith : t < t + ε)] with s hs
  exact (hconst ⟨hs.1.le, hs.2⟩).trans heq

lemma hasDerivAt_zero_of_notMem_activeSupport {T : ℝ} (α : PeriodicStieltjes T)
    {t : ℝ} (ht : t ∉ α.activeSupport) : HasDerivAt α 0 t :=
  (hasDerivAt_const t (α t)).congr_of_eventuallyEq
    (α.eventually_eq_const_of_notMem_activeSupport ht)

lemma activeSupport_nonempty_of_period_pos {T : ℝ} (α : PeriodicStieltjes T)
    (hpos : 0 < α T) : (α.activeSupport ∩ Ioc 0 T).Nonempty := by
  have hm_pos : 0 < α.measure (Ioc 0 T) := by
    rw [measure_Ioc_zero_period, ENNReal.ofReal_pos]
    exact hpos
  have hm_eq : α.measure (Ioc 0 T ∩ α.activeSupport) = α.measure (Ioc 0 T) := by
    have hsplit := measure_inter_add_sdiff (Ioc 0 T) α.isClosed_activeSupport.measurableSet
      (μ := α.measure)
    have hdiff0 : α.measure (Ioc 0 T \ α.activeSupport) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) (Measure.measure_compl_support (μ := α.measure))
    rw [hdiff0, add_zero] at hsplit
    exact hsplit
  rw [← hm_eq] at hm_pos
  rcases Set.eq_empty_or_nonempty (α.activeSupport ∩ Ioc 0 T) with h | h
  · rw [inter_comm, h, measure_empty] at hm_pos
    exact absurd hm_pos (lt_irrefl 0)
  · exact h

/-- Convex combination $(1 - \varepsilon)\alpha + \varepsilon\beta$ of two cumulative effort
profiles in $\mathcal{M}(T)$. -/
def convexComb {T : ℝ} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (α β : PeriodicStieltjes T) : PeriodicStieltjes T where
  toStieltjes :=
    { toFun := fun t ↦ (1 - ε) * α t + ε * β t
      mono' := fun _ _ hab ↦ add_le_add
        (mul_le_mul_of_nonneg_left (α.mono hab) (sub_nonneg.mpr hε1))
        (mul_le_mul_of_nonneg_left (β.mono hab) hε0)
      right_continuous' := fun t ↦
        ((α.right_continuous t).const_smul (1 - ε)).add ((β.right_continuous t).const_smul ε) }
  apply_zero' := by simp
  add_period' := fun t ↦ by
    change (1 - ε) * α (t + T) + ε * β (t + T) =
      ((1 - ε) * α t + ε * β t) + ((1 - ε) * α T + ε * β T)
    rw [α.add_period, β.add_period]
    ring

@[simp]
lemma convexComb_apply {T : ℝ} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (α β : PeriodicStieltjes T) (t : ℝ) :
    convexComb ε hε0 hε1 α β t = (1 - ε) * α t + ε * β t := by rfl

lemma convexComb_apply_period {T : ℝ} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {α β : PeriodicStieltjes T} {c : ℝ} (hα : α T = c) (hβ : β T = c) :
    convexComb ε hε0 hε1 α β T = c := by
  simp only [convexComb_apply, hα, hβ]
  ring

/-- Embed a nonnegative $T$-periodic locally integrable effort rate $\eta \in L^1_+(T)$ into
$\mathcal{M}(T)$ via $\alpha(t) = \int_0^t \eta(s)\,ds$. -/
def effortFromDensity {T : ℝ} (hT : 0 < T) (η : ℝ → ℝ) (hper : Periodic η T)
    (hnn : ∀ᵐ t, 0 ≤ η t) (hint : IntervalIntegrable η volume 0 T) : PeriodicStieltjes T where
  toStieltjes :=
    { toFun := fun t ↦ ∫ s in (0 : ℝ)..t, η s
      mono' := fun a b hab ↦ by
        have ha := hper.intervalIntegrable₀ hT.ne' hint 0 a
        have hb := hper.intervalIntegrable₀ hT.ne' hint 0 b
        dsimp only
        rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left hb ha]
        exact intervalIntegral.integral_nonneg_of_ae hab hnn
      right_continuous' := fun t ↦
        (intervalIntegral.continuous_primitive
          (fun a b ↦ hper.intervalIntegrable₀ hT.ne' hint a b) 0).continuousAt.continuousWithinAt }
  apply_zero' := by simp
  add_period' := fun t ↦ by
    change ∫ s in (0 : ℝ)..t + T, η s = (∫ s in (0 : ℝ)..t, η s) + ∫ s in (0 : ℝ)..T, η s
    have h1 := hper.intervalIntegrable₀ hT.ne' hint 0 T
    have h2 := hper.intervalIntegrable₀ hT.ne' hint T (t + T)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_comm]
    congr 1
    have hc : ∫ s in (0 : ℝ)..t, η (s + T) = ∫ s in (0 + T)..(t + T), η s :=
      intervalIntegral.integral_comp_add_right η T
    rw [zero_add] at hc
    rw [← hc]
    simp_rw [hper _]

@[simp]
lemma effortFromDensity_apply {T : ℝ} (hT : 0 < T) (η : ℝ → ℝ) (hper : Periodic η T)
    (hnn : ∀ᵐ t, 0 ≤ η t) (hint : IntervalIntegrable η volume 0 T) (t : ℝ) :
    effortFromDensity hT η hper hnn hint t = ∫ s in (0 : ℝ)..t, η s := by rfl

end PeriodicStieltjes

/-! ### Standing assumptions on the data $c, w$ -/

/-- **Assumption 1**: $T > 0$, $c, w \in L^1_+(T)$ are $T$-periodic, nonnegative
almost everywhere, neither vanishes almost everywhere, and at least one of $c, w$ is strictly
positive almost everywhere. -/
def IsExistenceData (T : ℝ) (c w : ℝ → ℝ) : Prop :=
  0 < T ∧ Periodic c T ∧ Periodic w T ∧
    IntervalIntegrable c volume 0 T ∧ IntervalIntegrable w volume 0 T ∧
    (∀ᵐ t, 0 ≤ c t) ∧ (∀ᵐ t, 0 ≤ w t) ∧
    ¬ (c =ᵐ[volume] 0) ∧ ¬ (w =ᵐ[volume] 0) ∧
    ((∀ᵐ t, 0 < c t) ∨ (∀ᵐ t, 0 < w t))

lemma isExistenceData_def (T : ℝ) (c w : ℝ → ℝ) :
    IsExistenceData T c w =
      (0 < T ∧ Periodic c T ∧ Periodic w T ∧
        IntervalIntegrable c volume 0 T ∧ IntervalIntegrable w volume 0 T ∧
        (∀ᵐ t, 0 ≤ c t) ∧ (∀ᵐ t, 0 ≤ w t) ∧
        ¬ (c =ᵐ[volume] 0) ∧ ¬ (w =ᵐ[volume] 0) ∧
        ((∀ᵐ t, 0 < c t) ∨ (∀ᵐ t, 0 < w t))) := by rfl

@[simp]
lemma isExistenceData_iff (T : ℝ) (c w : ℝ → ℝ) :
    IsExistenceData T c w ↔
      0 < T ∧ Periodic c T ∧ Periodic w T ∧
        IntervalIntegrable c volume 0 T ∧ IntervalIntegrable w volume 0 T ∧
        (∀ᵐ t, 0 ≤ c t) ∧ (∀ᵐ t, 0 ≤ w t) ∧
        ¬ (c =ᵐ[volume] 0) ∧ ¬ (w =ᵐ[volume] 0) ∧
        ((∀ᵐ t, 0 < c t) ∨ (∀ᵐ t, 0 < w t)) := Iff.rfl

namespace IsExistenceData

lemma period_pos {T : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) : 0 < T := h.1
lemma c_periodic {T : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) : Periodic c T := h.2.1
lemma w_periodic {T : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) : Periodic w T := h.2.2.1
lemma c_integrable {T : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) :
    IntervalIntegrable c volume 0 T := h.2.2.2.1
lemma w_integrable {T : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) :
    IntervalIntegrable w volume 0 T := h.2.2.2.2.1
lemma c_ae_nonneg {T : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) :
    ∀ᵐ t, 0 ≤ c t := h.2.2.2.2.2.1
lemma w_ae_nonneg {T : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) :
    ∀ᵐ t, 0 ≤ w t := h.2.2.2.2.2.2.1
lemma c_not_ae_zero {T : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) :
    ¬ (c =ᵐ[volume] 0) := h.2.2.2.2.2.2.2.1
lemma w_not_ae_zero {T : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) :
    ¬ (w =ᵐ[volume] 0) := h.2.2.2.2.2.2.2.2.1
lemma c_or_w_ae_pos {T : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) :
    (∀ᵐ t, 0 < c t) ∨ (∀ᵐ t, 0 < w t) := h.2.2.2.2.2.2.2.2.2

lemma c_intervalIntegrable {T : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) (a b : ℝ) :
    IntervalIntegrable c volume a b :=
  h.c_periodic.intervalIntegrable₀ h.period_pos.ne' h.c_integrable a b

lemma w_intervalIntegrable {T : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) (a b : ℝ) :
    IntervalIntegrable w volume a b :=
  h.w_periodic.intervalIntegrable₀ h.period_pos.ne' h.w_integrable a b

private lemma ae_zero_of_integral_period_eq_zero {T : ℝ} {f : ℝ → ℝ} (hT : 0 < T)
    (hper : Periodic f T) (hf_int : IntervalIntegrable f volume 0 T) (hf_nn : ∀ᵐ t, 0 ≤ f t)
    (h0 : ∫ t in (0 : ℝ)..T, f t = 0) : f =ᵐ[volume] 0 := by
  have hint : ∫ t in Ioc (0 : ℝ) T, f t = 0 := by
    rwa [← intervalIntegral.integral_of_le hT.le]
  have hae_ioc : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), f t = 0 := by
    rw [setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hf_nn) hf_int.1] at hint
    exact hint
  have hcover : (univ : Set ℝ) = ⋃ k : ℤ, (fun t ↦ t + (-k : ℤ) * T) ⁻¹' Ioc 0 T := by
    ext t
    simp only [mem_univ, mem_iUnion, mem_preimage, true_iff]
    obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ioc hT t 0
    refine ⟨-k, ?_⟩
    simpa [zero_add, zsmul_eq_mul] using hk.1
  rw [EventuallyEq, ae_iff]
  change volume {t : ℝ | ¬ f t = 0} = 0
  have hsub : {t : ℝ | ¬ f t = 0} ⊆ ⋃ k : ℤ, {t | t + (-k : ℤ) * T ∈ Ioc 0 T ∧ ¬ f t = 0} := by
    intro t ht
    have htu : t ∈ (univ : Set ℝ) := mem_univ t
    rw [hcover, mem_iUnion] at htu
    rcases htu with ⟨k, hk⟩
    exact mem_iUnion.mpr ⟨k, hk, ht⟩
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  have heq : {t : ℝ | t + (-k : ℤ) * T ∈ Ioc 0 T ∧ ¬ f t = 0} =
      (fun t ↦ t + (-k : ℤ) * T) ⁻¹' (Ioc 0 T ∩ {s : ℝ | ¬ f s = 0}) := by
    ext t
    have hft : f (t + (-k : ℤ) * T) = f t := by
      simpa [zsmul_eq_mul] using hper.zsmul (-k) t
    simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, hft]
  rw [heq, measure_preimage_add_right volume ((-k : ℤ) * T)]
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hae_ioc
  simpa [inter_comm] using hae_ioc

lemma integral_c_pos {T : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) :
    0 < ∫ t in (0 : ℝ)..T, c t := by
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, c t :=
    intervalIntegral.integral_nonneg_of_ae h.period_pos.le h.c_ae_nonneg
  rcases hnn.eq_or_lt with h0 | hpos
  · exfalso
    exact h.c_not_ae_zero (ae_zero_of_integral_period_eq_zero h.period_pos h.c_periodic
      h.c_integrable h.c_ae_nonneg h0.symm)
  · exact hpos

lemma integral_w_pos {T : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) :
    0 < ∫ t in (0 : ℝ)..T, w t := by
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, w t :=
    intervalIntegral.integral_nonneg_of_ae h.period_pos.le h.w_ae_nonneg
  rcases hnn.eq_or_lt with h0 | hpos
  · exfalso
    exact h.w_not_ae_zero (ae_zero_of_integral_period_eq_zero h.period_pos h.w_periodic
      h.w_integrable h.w_ae_nonneg h0.symm)
  · exact hpos

end IsExistenceData

/-- **Assumption 2**: $T > 0$, $c, w$ are $T$-periodic, continuous and
absolutely continuous on $[0, T]$, differentiable outside a countable set, and strictly positive
everywhere. -/
def IsRegularData (T : ℝ) (c w : ℝ → ℝ) : Prop :=
  0 < T ∧ Periodic c T ∧ Periodic w T ∧
    AbsolutelyContinuousOnInterval c 0 T ∧ AbsolutelyContinuousOnInterval w 0 T ∧
    (∃ S : Set ℝ, S.Countable ∧ (∀ t ∉ S, DifferentiableAt ℝ c t) ∧
      (∀ t ∉ S, DifferentiableAt ℝ w t)) ∧
    (∀ t, 0 < c t) ∧ (∀ t, 0 < w t)

lemma isRegularData_def (T : ℝ) (c w : ℝ → ℝ) :
    IsRegularData T c w =
      (0 < T ∧ Periodic c T ∧ Periodic w T ∧
        AbsolutelyContinuousOnInterval c 0 T ∧ AbsolutelyContinuousOnInterval w 0 T ∧
        (∃ S : Set ℝ, S.Countable ∧ (∀ t ∉ S, DifferentiableAt ℝ c t) ∧
          (∀ t ∉ S, DifferentiableAt ℝ w t)) ∧
        (∀ t, 0 < c t) ∧ (∀ t, 0 < w t)) := by rfl

@[simp]
lemma isRegularData_iff (T : ℝ) (c w : ℝ → ℝ) :
    IsRegularData T c w ↔
      0 < T ∧ Periodic c T ∧ Periodic w T ∧
        AbsolutelyContinuousOnInterval c 0 T ∧ AbsolutelyContinuousOnInterval w 0 T ∧
        (∃ S : Set ℝ, S.Countable ∧ (∀ t ∉ S, DifferentiableAt ℝ c t) ∧
          (∀ t ∉ S, DifferentiableAt ℝ w t)) ∧
        (∀ t, 0 < c t) ∧ (∀ t, 0 < w t) := Iff.rfl

namespace IsRegularData

lemma period_pos {T : ℝ} {c w : ℝ → ℝ} (h : IsRegularData T c w) : 0 < T := h.1
lemma c_periodic {T : ℝ} {c w : ℝ → ℝ} (h : IsRegularData T c w) : Periodic c T := h.2.1
lemma w_periodic {T : ℝ} {c w : ℝ → ℝ} (h : IsRegularData T c w) : Periodic w T := h.2.2.1
lemma c_ac_zero_period {T : ℝ} {c w : ℝ → ℝ} (h : IsRegularData T c w) :
    AbsolutelyContinuousOnInterval c 0 T := h.2.2.2.1
lemma w_ac_zero_period {T : ℝ} {c w : ℝ → ℝ} (h : IsRegularData T c w) :
    AbsolutelyContinuousOnInterval w 0 T := h.2.2.2.2.1
lemma exists_countable_diff {T : ℝ} {c w : ℝ → ℝ} (h : IsRegularData T c w) :
    ∃ S : Set ℝ, S.Countable ∧ (∀ t ∉ S, DifferentiableAt ℝ c t) ∧
      (∀ t ∉ S, DifferentiableAt ℝ w t) := h.2.2.2.2.2.1
lemma c_pos {T : ℝ} {c w : ℝ → ℝ} (h : IsRegularData T c w) : ∀ t, 0 < c t := h.2.2.2.2.2.2.1
lemma w_pos {T : ℝ} {c w : ℝ → ℝ} (h : IsRegularData T c w) : ∀ t, 0 < w t := h.2.2.2.2.2.2.2

private lemma continuous_of_periodic_ac {T : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (hper : Periodic f T)
    (hac : AbsolutelyContinuousOnInterval f 0 T) : Continuous f := by
  have hcon : ContinuousOn f (Icc 0 T) := by simpa [uIcc_of_le hT.le] using hac.continuousOn
  rw [continuous_iff_continuousAt]
  intro t
  have hcover : ∃ k : ℤ, t ∈ Ico (k * T) ((k + 1) * T) := by
    refine ⟨⌊t / T⌋, ?_, ?_⟩
    · rw [← le_div_iff₀ hT]; exact Int.floor_le (t / T)
    · rw [← div_lt_iff₀ hT]; exact Int.lt_floor_add_one (t / T)
  rcases hcover with ⟨k, hk1, hk2⟩
  have hshift : ContinuousAt (fun s ↦ f (s - k * T)) t := by
    by_cases hkt : t = k * T
    · subst hkt
      have hcR : ContinuousWithinAt f (Ici 0) 0 :=
        (hcon.continuousWithinAt ⟨le_rfl, hT.le⟩).mono_of_mem_nhdsWithin
          (mem_of_superset (Ico_mem_nhdsGE hT) Ico_subset_Icc_self)
      have hcL : ContinuousWithinAt f (Iic T) T :=
        (hcon.continuousWithinAt ⟨hT.le, le_rfl⟩).mono_of_mem_nhdsWithin
          (mem_of_superset (Ioc_mem_nhdsLE hT) Ioc_subset_Icc_self)
      have hcR' : ContinuousWithinAt (fun s ↦ f (s - k * T)) (Ici (k * T)) (k * T) := by
        have hcR0 : ContinuousWithinAt f (Ici (k * T - k * T)) (k * T - k * T) := by
          simpa only [sub_self] using hcR
        exact ContinuousWithinAt.comp (g := f) (f := fun s ↦ s - k * T) (s := Ici (k * T))
          (x := k * T) hcR0 (continuous_sub_right (k * T)).continuousWithinAt
          fun x hx ↦ by
            simp only [mem_Ici]
            exact sub_le_sub_right (mem_Ici.mp hx) (k * T)
      have hcL' : ContinuousWithinAt (fun s ↦ f (s - k * T)) (Iic (k * T)) (k * T) := by
        have hper_eq : ∀ s, f (s - k * T) = f (s - k * T + T) := fun s ↦ (hper (s - k * T)).symm
        simp_rw [hper_eq]
        have hcLT : ContinuousWithinAt f (Iic (k * T - k * T + T)) (k * T - k * T + T) := by
          simpa only [sub_self, zero_add] using hcL
        exact ContinuousWithinAt.comp (g := f) (f := fun s ↦ s - k * T + T) (s := Iic (k * T))
          (x := k * T) hcLT
          ((continuous_sub_right (k * T)).add continuous_const).continuousWithinAt
          fun x hx ↦ by
            change x - k * T + T ∈ Iic (k * T - k * T + T)
            rw [mem_Iic] at hx ⊢
            linarith
      exact continuousAt_iff_continuous_left_right.mpr ⟨hcL', hcR'⟩
    · have hlt : k * T < t := lt_of_le_of_ne hk1 (Ne.symm hkt)
      have hmem : t - k * T ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
      have hca : ContinuousAt f (t - k * T) :=
        hcon.continuousAt (Icc_mem_nhds hmem.1 hmem.2)
      exact ContinuousAt.comp (g := f) (f := fun s ↦ s - k * T) (x := t) hca
        (continuous_sub_right (k * T)).continuousAt
  refine hshift.congr (Eventually.of_forall fun s ↦ ?_)
  have := hper.zsmul (-k) s
  simpa [sub_eq_add_neg, zsmul_eq_mul] using this

lemma continuous_c {T : ℝ} {c w : ℝ → ℝ} (h : IsRegularData T c w) : Continuous c :=
  continuous_of_periodic_ac h.period_pos h.c_periodic h.c_ac_zero_period

lemma continuous_w {T : ℝ} {c w : ℝ → ℝ} (h : IsRegularData T c w) : Continuous w :=
  continuous_of_periodic_ac h.period_pos h.w_periodic h.w_ac_zero_period

lemma toIsExistenceData {T : ℝ} {c w : ℝ → ℝ} (h : IsRegularData T c w) :
    IsExistenceData T c w := by
  have hc_int : IntervalIntegrable c volume 0 T := h.continuous_c.intervalIntegrable 0 T
  have hw_int : IntervalIntegrable w volume 0 T := h.continuous_w.intervalIntegrable 0 T
  refine ⟨h.period_pos, h.c_periodic, h.w_periodic, hc_int, hw_int,
    Eventually.of_forall (fun t ↦ (h.c_pos t).le),
    Eventually.of_forall (fun t ↦ (h.w_pos t).le),
    fun hc0 ↦ ?_, fun hw0 ↦ ?_, Or.inl (Eventually.of_forall h.c_pos)⟩
  · obtain ⟨t, ht⟩ := hc0.exists
    exact (h.c_pos t).ne' ht
  · obtain ⟨t, ht⟩ := hw0.exists
    exact (h.w_pos t).ne' ht

lemma c_ac_on {T : ℝ} {c w : ℝ → ℝ} (h : IsRegularData T c w) (a b : ℝ) :
    AbsolutelyContinuousOnInterval c a b := by
  obtain ⟨S, hS_count, hS_c, _⟩ := h.exists_countable_diff
  have hb : IntervalIntegrable (deriv c) volume a b :=
    h.c_periodic.deriv.intervalIntegrable₀ h.period_pos.ne'
      h.c_ac_zero_period.intervalIntegrable_deriv a b
  exact h.continuous_c.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    hS_count (fun t ht ↦ (hS_c t ht.2).hasDerivAt) hb

lemma w_ac_on {T : ℝ} {c w : ℝ → ℝ} (h : IsRegularData T c w) (a b : ℝ) :
    AbsolutelyContinuousOnInterval w a b := by
  obtain ⟨S, hS_count, _, hS_w⟩ := h.exists_countable_diff
  have hb : IntervalIntegrable (deriv w) volume a b :=
    h.w_periodic.deriv.intervalIntegrable₀ h.period_pos.ne'
      h.w_ac_zero_period.intervalIntegrable_deriv a b
  exact h.continuous_w.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    hS_count (fun t ht ↦ (hS_w t ht.2).hasDerivAt) hb

end IsRegularData

/-- The ratio $\varphi(t) = c(t) / w(t)$. -/
def costRatio (c w : ℝ → ℝ) (t : ℝ) : ℝ := c t / w t

lemma costRatio_def (c w : ℝ → ℝ) (t : ℝ) : costRatio c w t = c t / w t := by rfl

/-- The set $D = \{t \mid \varphi(t+) \neq \varphi(t-)\}$ of jump discontinuities of
$\varphi = c / w$. -/
def jumpDiscontinuitySet (c w : ℝ → ℝ) : Set ℝ :=
  {t : ℝ | rightLim (costRatio c w) t ≠ leftLim (costRatio c w) t}

@[simp]
lemma mem_jumpDiscontinuitySet_iff (c w : ℝ → ℝ) (t : ℝ) :
    t ∈ jumpDiscontinuitySet c w ↔
      rightLim (costRatio c w) t ≠ leftLim (costRatio c w) t := by rfl

/-- Upward jumps $D_+ = \{t \mid \varphi(t+) > \varphi(t-)\}$. -/
def upwardJumps (c w : ℝ → ℝ) : Set ℝ :=
  {t : ℝ | leftLim (costRatio c w) t < rightLim (costRatio c w) t}

@[simp]
lemma mem_upwardJumps_iff (c w : ℝ → ℝ) (t : ℝ) :
    t ∈ upwardJumps c w ↔ leftLim (costRatio c w) t < rightLim (costRatio c w) t := by rfl

/-- Downward jumps $D_- = \{t \mid \varphi(t+) < \varphi(t-)\}$. -/
def downwardJumps (c w : ℝ → ℝ) : Set ℝ :=
  {t : ℝ | rightLim (costRatio c w) t < leftLim (costRatio c w) t}

@[simp]
lemma mem_downwardJumps_iff (c w : ℝ → ℝ) (t : ℝ) :
    t ∈ downwardJumps c w ↔ rightLim (costRatio c w) t < leftLim (costRatio c w) t := by rfl

lemma jumpDiscontinuitySet_eq_union (c w : ℝ → ℝ) :
    jumpDiscontinuitySet c w = upwardJumps c w ∪ downwardJumps c w := by
  ext t
  simp only [mem_jumpDiscontinuitySet_iff, mem_union, mem_upwardJumps_iff, mem_downwardJumps_iff]
  rw [ne_iff_lt_or_gt]
  exact or_comm

/-- **Assumption 3**: piecewise-regular $T$-periodic data $c, w$ with positive
one-sided limits everywhere, finite jump set $D \cap [0, T)$ of $\varphi = c / w$, and
absolute continuity plus countable-exceptional-set differentiability on closed intervals in
$U = \mathbb{R} \setminus D$ (standing on top of `IsExistenceData`). -/
def IsPiecewiseRegularData (T : ℝ) (c w : ℝ → ℝ) : Prop :=
  IsExistenceData T c w ∧
    (∀ t : ℝ, (∃ cR > 0, Tendsto c (𝓝[>] t) (𝓝 cR)) ∧
      (∃ cL > 0, Tendsto c (𝓝[<] t) (𝓝 cL)) ∧
      (∃ wR > 0, Tendsto w (𝓝[>] t) (𝓝 wR)) ∧
      (∃ wL > 0, Tendsto w (𝓝[<] t) (𝓝 wL))) ∧
    (jumpDiscontinuitySet c w ∩ Ico 0 T).Finite ∧
    (∃ S : Set ℝ, S.Countable ∧
      ∀ a b : ℝ, a ≤ b → Icc a b ⊆ (jumpDiscontinuitySet c w)ᶜ →
        AbsolutelyContinuousOnInterval c a b ∧ AbsolutelyContinuousOnInterval w a b ∧
        (∀ t ∈ Icc a b \ S, DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ w t))

lemma isPiecewiseRegularData_def (T : ℝ) (c w : ℝ → ℝ) :
    IsPiecewiseRegularData T c w =
      (IsExistenceData T c w ∧
        (∀ t : ℝ, (∃ cR > 0, Tendsto c (𝓝[>] t) (𝓝 cR)) ∧
          (∃ cL > 0, Tendsto c (𝓝[<] t) (𝓝 cL)) ∧
          (∃ wR > 0, Tendsto w (𝓝[>] t) (𝓝 wR)) ∧
          (∃ wL > 0, Tendsto w (𝓝[<] t) (𝓝 wL))) ∧
        (jumpDiscontinuitySet c w ∩ Ico 0 T).Finite ∧
        (∃ S : Set ℝ, S.Countable ∧
          ∀ a b : ℝ, a ≤ b → Icc a b ⊆ (jumpDiscontinuitySet c w)ᶜ →
            AbsolutelyContinuousOnInterval c a b ∧ AbsolutelyContinuousOnInterval w a b ∧
            (∀ t ∈ Icc a b \ S, DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ w t))) := by rfl

@[simp]
lemma isPiecewiseRegularData_iff (T : ℝ) (c w : ℝ → ℝ) :
    IsPiecewiseRegularData T c w ↔
      IsExistenceData T c w ∧
        (∀ t : ℝ, (∃ cR > 0, Tendsto c (𝓝[>] t) (𝓝 cR)) ∧
          (∃ cL > 0, Tendsto c (𝓝[<] t) (𝓝 cL)) ∧
          (∃ wR > 0, Tendsto w (𝓝[>] t) (𝓝 wR)) ∧
          (∃ wL > 0, Tendsto w (𝓝[<] t) (𝓝 wL))) ∧
        (jumpDiscontinuitySet c w ∩ Ico 0 T).Finite ∧
        (∃ S : Set ℝ, S.Countable ∧
          ∀ a b : ℝ, a ≤ b → Icc a b ⊆ (jumpDiscontinuitySet c w)ᶜ →
            AbsolutelyContinuousOnInterval c a b ∧ AbsolutelyContinuousOnInterval w a b ∧
            (∀ t ∈ Icc a b \ S, DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ w t)) := Iff.rfl

namespace IsPiecewiseRegularData

lemma toIsExistenceData {T : ℝ} {c w : ℝ → ℝ} (h : IsPiecewiseRegularData T c w) :
    IsExistenceData T c w := h.1

lemma period_pos {T : ℝ} {c w : ℝ → ℝ} (h : IsPiecewiseRegularData T c w) : 0 < T :=
  h.1.period_pos

lemma c_periodic {T : ℝ} {c w : ℝ → ℝ} (h : IsPiecewiseRegularData T c w) : Periodic c T :=
  h.1.c_periodic

lemma w_periodic {T : ℝ} {c w : ℝ → ℝ} (h : IsPiecewiseRegularData T c w) : Periodic w T :=
  h.1.w_periodic

lemma tendsto_c_right {T : ℝ} {c w : ℝ → ℝ} (h : IsPiecewiseRegularData T c w) (t : ℝ) :
    Tendsto c (𝓝[>] t) (𝓝 (rightLim c t)) ∧ 0 < rightLim c t := by
  obtain ⟨cR, hcR_pos, hcR⟩ := (h.2.1 t).1
  rw [rightLim_eq_of_tendsto hcR]
  exact ⟨hcR, hcR_pos⟩

lemma tendsto_c_left {T : ℝ} {c w : ℝ → ℝ} (h : IsPiecewiseRegularData T c w) (t : ℝ) :
    Tendsto c (𝓝[<] t) (𝓝 (leftLim c t)) ∧ 0 < leftLim c t := by
  obtain ⟨cL, hcL_pos, hcL⟩ := (h.2.1 t).2.1
  rw [leftLim_eq_of_tendsto hcL]
  exact ⟨hcL, hcL_pos⟩

lemma tendsto_w_right {T : ℝ} {c w : ℝ → ℝ} (h : IsPiecewiseRegularData T c w) (t : ℝ) :
    Tendsto w (𝓝[>] t) (𝓝 (rightLim w t)) ∧ 0 < rightLim w t := by
  obtain ⟨wR, hwR_pos, hwR⟩ := (h.2.1 t).2.2.1
  rw [rightLim_eq_of_tendsto hwR]
  exact ⟨hwR, hwR_pos⟩

lemma tendsto_w_left {T : ℝ} {c w : ℝ → ℝ} (h : IsPiecewiseRegularData T c w) (t : ℝ) :
    Tendsto w (𝓝[<] t) (𝓝 (leftLim w t)) ∧ 0 < leftLim w t := by
  obtain ⟨wL, hwL_pos, hwL⟩ := (h.2.1 t).2.2.2
  rw [leftLim_eq_of_tendsto hwL]
  exact ⟨hwL, hwL_pos⟩

lemma finite_jumpDiscontinuitySet_inter_Ico {T : ℝ} {c w : ℝ → ℝ}
    (h : IsPiecewiseRegularData T c w) : (jumpDiscontinuitySet c w ∩ Ico 0 T).Finite := h.2.2.1

lemma add_period_mem_jumpDiscontinuitySet_iff {T : ℝ} {c w : ℝ → ℝ}
    (h : IsPiecewiseRegularData T c w) (t : ℝ) :
    t + T ∈ jumpDiscontinuitySet c w ↔ t ∈ jumpDiscontinuitySet c w := by
  have hper : Periodic (costRatio c w) T := fun s ↦ by
    simp only [costRatio_def, h.c_periodic s, h.w_periodic s]
  have hsubR : Tendsto (fun s : ℝ ↦ s - T) (𝓝[>] (t + T)) (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Tendsto (fun s : ℝ ↦ s - T) (𝓝 (t + T)) (𝓝 (t + T - T)) :=
        (continuous_sub_right T).continuousAt
      rw [add_sub_cancel_right] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun s hs ↦ by
        simp only [mem_Ioi] at hs ⊢
        linarith
  have hsubL : Tendsto (fun s : ℝ ↦ s - T) (𝓝[<] (t + T)) (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Tendsto (fun s : ℝ ↦ s - T) (𝓝 (t + T)) (𝓝 (t + T - T)) :=
        (continuous_sub_right T).continuousAt
      rw [add_sub_cancel_right] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun s hs ↦ by
        simp only [mem_Iio] at hs ⊢
        linarith
  have hfun : (fun x ↦ c x / w x) = costRatio c w := by
    ext x
    rw [costRatio_def]
  have hR : rightLim (costRatio c w) (t + T) = rightLim (costRatio c w) t := by
    have h1 : Tendsto (costRatio c w) (𝓝[>] t) (𝓝 (rightLim c t / rightLim w t)) := by
      rw [← hfun]
      exact (h.tendsto_c_right t).1.div (h.tendsto_w_right t).1 (h.tendsto_w_right t).2.ne'
    have h2 : Tendsto (costRatio c w) (𝓝[>] (t + T)) (𝓝 (rightLim c t / rightLim w t)) := by
      have hcomp := h1.comp hsubR
      refine hcomp.congr fun s ↦ ?_
      simpa using (hper (s - T)).symm
    rw [rightLim_eq_of_tendsto h2, rightLim_eq_of_tendsto h1]
  have hL : leftLim (costRatio c w) (t + T) = leftLim (costRatio c w) t := by
    have h1 : Tendsto (costRatio c w) (𝓝[<] t) (𝓝 (leftLim c t / leftLim w t)) := by
      rw [← hfun]
      exact (h.tendsto_c_left t).1.div (h.tendsto_w_left t).1 (h.tendsto_w_left t).2.ne'
    have h2 : Tendsto (costRatio c w) (𝓝[<] (t + T)) (𝓝 (leftLim c t / leftLim w t)) := by
      have hcomp := h1.comp hsubL
      refine hcomp.congr fun s ↦ ?_
      simpa using (hper (s - T)).symm
    rw [leftLim_eq_of_tendsto h2, leftLim_eq_of_tendsto h1]
  simp only [mem_jumpDiscontinuitySet_iff, hR, hL]

end IsPiecewiseRegularData

/-! ### State operator $\mathcal{S}[\alpha]$, kernel $K(t, r)$, cost $\Phi[\alpha]$ -/

/-- Forward integral factor $A_\alpha(t) = \int_0^t c(r) e^{\alpha(r) + \delta r}\,dr +
e^{-(\bar\eta + \delta) T} \int_t^T c(r) e^{\alpha(r) + \delta r}\,dr$. -/
def forwardStateInt (T δ ηBar : ℝ) (c α : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..t, c r * Real.exp (α r + δ * r)) +
    Real.exp (-(ηBar + δ) * T) * ∫ r in t..T, c r * Real.exp (α r + δ * r)

lemma forwardStateInt_def (T δ ηBar : ℝ) (c α : ℝ → ℝ) (t : ℝ) :
    forwardStateInt T δ ηBar c α t =
      (∫ r in (0 : ℝ)..t, c r * Real.exp (α r + δ * r)) +
        Real.exp (-(ηBar + δ) * T) * ∫ r in t..T, c r * Real.exp (α r + δ * r) := by rfl

/-- Backward adjoint integral factor $B_\alpha(t) = e^{-(\bar\eta + \delta) T} \int_0^t
w(r) e^{-\alpha(r) - \delta r}\,dr + \int_t^T w(r) e^{-\alpha(r) - \delta r}\,dr$. -/
def backwardAdjointInt (T δ ηBar : ℝ) (w α : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(ηBar + δ) * T) * (∫ r in (0 : ℝ)..t, w r * Real.exp (-(α r) - δ * r)) +
    ∫ r in t..T, w r * Real.exp (-(α r) - δ * r)

lemma backwardAdjointInt_def (T δ ηBar : ℝ) (w α : ℝ → ℝ) (t : ℝ) :
    backwardAdjointInt T δ ηBar w α t =
      Real.exp (-(ηBar + δ) * T) * (∫ r in (0 : ℝ)..t, w r * Real.exp (-(α r) - δ * r)) +
        ∫ r in t..T, w r * Real.exp (-(α r) - δ * r) := by rfl

/-- The periodic state operator $\mathcal{S}[\alpha](t)$. -/
def stateOp (T δ ηBar : ℝ) (c α : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
    forwardStateInt T δ ηBar c α t

lemma stateOp_def (T δ ηBar : ℝ) (c α : ℝ → ℝ) (t : ℝ) :
    stateOp T δ ηBar c α t =
      Real.exp (-(α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
        ((∫ r in (0 : ℝ)..t, c r * Real.exp (α r + δ * r)) +
          Real.exp (-(ηBar + δ) * T) * ∫ r in t..T, c r * Real.exp (α r + δ * r)) := by rfl

lemma stateOp_eq_forwardStateInt (T δ ηBar : ℝ) (c α : ℝ → ℝ) (t : ℝ) :
    stateOp T δ ηBar c α t =
      Real.exp (-(α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
        forwardStateInt T δ ηBar c α t := by rfl

/-- The periodic Green's kernel $K(t, r)$. -/
def periodicKernel (T δ ηBar t r : ℝ) : ℝ :=
  if r < t then (1 - Real.exp (-(ηBar + δ) * T))⁻¹
  else (Real.exp ((ηBar + δ) * T) - 1)⁻¹

lemma periodicKernel_def (T δ ηBar t r : ℝ) :
    periodicKernel T δ ηBar t r =
      if r < t then (1 - Real.exp (-(ηBar + δ) * T))⁻¹
      else (Real.exp ((ηBar + δ) * T) - 1)⁻¹ := by rfl

@[simp]
lemma periodicKernel_of_lt {T δ ηBar t r : ℝ} (h : r < t) :
    periodicKernel T δ ηBar t r = (1 - Real.exp (-(ηBar + δ) * T))⁻¹ := by
  rw [periodicKernel_def, ite_eq_left_iff]
  intro h'
  exact absurd h h'

@[simp]
lemma periodicKernel_of_le {T δ ηBar t r : ℝ} (h : t ≤ r) :
    periodicKernel T δ ηBar t r = (Real.exp ((ηBar + δ) * T) - 1)⁻¹ := by
  rw [periodicKernel_def, ite_eq_right_iff]
  intro h'
  exact absurd h' (not_lt.mpr h)

lemma periodicKernel_lower_bound {T δ ηBar : ℝ} (h : 0 < (ηBar + δ) * T) (t r : ℝ) :
    (Real.exp ((ηBar + δ) * T) - 1)⁻¹ ≤ periodicKernel T δ ηBar t r := by
  rw [periodicKernel_def]
  split_ifs
  · have he1 : 1 < Real.exp ((ηBar + δ) * T) := Real.one_lt_exp_iff.mpr h
    have hem : Real.exp (-(ηBar + δ) * T) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 : 1 - Real.exp (-(ηBar + δ) * T) ≤ Real.exp ((ηBar + δ) * T) - 1 := by
      have hexp : Real.exp (-(ηBar + δ) * T) = (Real.exp ((ηBar + δ) * T))⁻¹ := by
        rw [neg_mul, Real.exp_neg]
      rw [hexp]
      have hsq : 0 ≤ (Real.exp ((ηBar + δ) * T) - 1) ^ 2 := sq_nonneg _
      have hpos : 0 < Real.exp ((ηBar + δ) * T) := Real.exp_pos _
      rw [← sub_nonneg]
      have hdiff : Real.exp ((ηBar + δ) * T) - 1 - (1 - (Real.exp ((ηBar + δ) * T))⁻¹) =
          (Real.exp ((ηBar + δ) * T) - 1) ^ 2 / Real.exp ((ηBar + δ) * T) := by
        field_simp
      rw [hdiff]
      exact div_nonneg hsq hpos.le
    exact inv_anti₀ (by linarith) h1
  · exact le_rfl

lemma periodicKernel_pos {T δ ηBar : ℝ} (h : 0 < (ηBar + δ) * T) (t r : ℝ) :
    0 < periodicKernel T δ ηBar t r := by
  have h1 : 0 < (Real.exp ((ηBar + δ) * T) - 1)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr h))
  exact h1.trans_le (periodicKernel_lower_bound h t r)

lemma periodicKernel_nonneg {T δ ηBar : ℝ} (h : 0 < (ηBar + δ) * T) (t r : ℝ) :
    0 ≤ periodicKernel T δ ηBar t r :=
  (periodicKernel_pos h t r).le

lemma periodicKernel_le_upper {T δ ηBar : ℝ} (h : 0 < (ηBar + δ) * T) (t r : ℝ) :
    periodicKernel T δ ηBar t r ≤ (1 - Real.exp (-(ηBar + δ) * T))⁻¹ := by
  rw [periodicKernel_def]
  split_ifs
  · exact le_rfl
  · have hpos1 : 0 < 1 - Real.exp (-(ηBar + δ) * T) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have h1 : 1 - Real.exp (-(ηBar + δ) * T) ≤ Real.exp ((ηBar + δ) * T) - 1 := by
      have hexp : Real.exp (-(ηBar + δ) * T) = (Real.exp ((ηBar + δ) * T))⁻¹ := by
        rw [neg_mul, Real.exp_neg]
      rw [hexp]
      have hsq : 0 ≤ (Real.exp ((ηBar + δ) * T) - 1) ^ 2 := sq_nonneg _
      have hpos : 0 < Real.exp ((ηBar + δ) * T) := Real.exp_pos _
      rw [← sub_nonneg]
      have hdiff : Real.exp ((ηBar + δ) * T) - 1 - (1 - (Real.exp ((ηBar + δ) * T))⁻¹) =
          (Real.exp ((ηBar + δ) * T) - 1) ^ 2 / Real.exp ((ηBar + δ) * T) := by
        field_simp
      rw [hdiff]
      exact div_nonneg hsq hpos.le
    exact inv_anti₀ hpos1 h1

/-- The total weighted cost functional $\Phi[\alpha] = \int_0^T w(t)\mathcal{S}[\alpha](t)\,dt$. -/
def costFunctional (T δ ηBar : ℝ) (c w α : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, w t * stateOp T δ ηBar c α t

lemma costFunctional_def (T δ ηBar : ℝ) (c w α : ℝ → ℝ) :
    costFunctional T δ ηBar c w α = ∫ t in (0 : ℝ)..T, w t * stateOp T δ ηBar c α t := by rfl

/-- **Problem 1**: $\alpha \in \mathcal{M}(T, \bar\eta)$ minimizes
$\Phi[\alpha]$ over $\mathcal{M}(T, \bar\eta)$. -/
def IsOptimal (T δ ηBar : ℝ) (c w : ℝ → ℝ) (α : PeriodicStieltjes T) : Prop :=
  α T = T * ηBar ∧
    ∀ α' : PeriodicStieltjes T, α' T = T * ηBar →
      costFunctional T δ ηBar c w α ≤ costFunctional T δ ηBar c w α'

lemma isOptimal_def (T δ ηBar : ℝ) (c w : ℝ → ℝ) (α : PeriodicStieltjes T) :
    IsOptimal T δ ηBar c w α =
      (α T = T * ηBar ∧
        ∀ α' : PeriodicStieltjes T, α' T = T * ηBar →
          costFunctional T δ ηBar c w α ≤ costFunctional T δ ηBar c w α') := by rfl

@[simp]
lemma isOptimal_iff (T δ ηBar : ℝ) (c w : ℝ → ℝ) (α : PeriodicStieltjes T) :
    IsOptimal T δ ηBar c w α ↔
      α T = T * ηBar ∧
        ∀ α' : PeriodicStieltjes T, α' T = T * ηBar →
          costFunctional T δ ηBar c w α ≤ costFunctional T δ ηBar c w α' := Iff.rfl

section BasicStateProperties

lemma intervalIntegrable_mul_exp_of_monotone {f α : ℝ → ℝ} {a b : ℝ} (δ : ℝ)
    (hf : IntervalIntegrable f volume a b) (hα : Monotone α) :
    IntervalIntegrable (fun r ↦ f r * Real.exp (α r + δ * r)) volume a b := by
  have hg_meas : Measurable (fun r ↦ Real.exp (α r + δ * r)) :=
    Real.continuous_exp.measurable.comp
      (hα.measurable.add (continuous_const.mul continuous_id).measurable)
  have hbd : ∀ r ∈ uIoc a b, ‖Real.exp (α r + δ * r)‖ ≤
      Real.exp (max (α (max a b) + δ * max a b) (α (max a b) + δ * min a b)) := by
    intro r hr
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle : r ≤ max a b := (uIoc_subset_uIcc hr).2
    have hge : min a b ≤ r := (uIoc_subset_uIcc hr).1
    refine Real.exp_le_exp.mpr ?_
    rcases le_total 0 δ with hδ0 | hδ0
    · exact le_max_of_le_left (add_le_add (hα hle) (mul_le_mul_of_nonneg_left hle hδ0))
    · exact le_max_of_le_right (add_le_add (hα hle) (mul_le_mul_of_nonpos_left hge hδ0))
  rw [intervalIntegrable_iff] at hf ⊢
  exact hf.mul_bdd hg_meas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_uIoc hbd)

lemma intervalIntegrable_mul_exp_neg_of_monotone {f α : ℝ → ℝ} {a b : ℝ} (δ : ℝ)
    (hf : IntervalIntegrable f volume a b) (hα : Monotone α) :
    IntervalIntegrable (fun r ↦ f r * Real.exp (-(α r) - δ * r)) volume a b := by
  have hg_meas : Measurable (fun r ↦ Real.exp (-(α r) - δ * r)) :=
    Real.continuous_exp.measurable.comp
      (hα.measurable.neg.sub (continuous_const.mul continuous_id).measurable)
  have hbd : ∀ r ∈ uIoc a b, ‖Real.exp (-(α r) - δ * r)‖ ≤
      Real.exp (-(α (min a b)) + max (-(δ * min a b)) (-(δ * max a b))) := by
    intro r hr
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hge : min a b ≤ r := (uIoc_subset_uIcc hr).1
    have hle : r ≤ max a b := (uIoc_subset_uIcc hr).2
    refine Real.exp_le_exp.mpr ?_
    have h1 : -(α r) ≤ -(α (min a b)) := neg_le_neg (hα hge)
    have h2 : -(δ * r) ≤ max (-(δ * min a b)) (-(δ * max a b)) := by
      rcases le_total 0 δ with hδ0 | hδ0
      · exact le_max_of_le_left (neg_le_neg (mul_le_mul_of_nonneg_left hge hδ0))
      · exact le_max_of_le_right (neg_le_neg (mul_le_mul_of_nonpos_left hle hδ0))
    linarith
  rw [intervalIntegrable_iff] at hf ⊢
  exact hf.mul_bdd hg_meas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_uIoc hbd)

lemma forwardStateInt_add_period {T δ ηBar : ℝ} {c α : ℝ → ℝ}
    (hc_per : Periodic c T) (hα_per : ∀ t, α (t + T) = α t + T * ηBar)
    (hce_int : ∀ a b, IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume a b)
    (t : ℝ) :
    forwardStateInt T δ ηBar c α (t + T) =
      Real.exp ((ηBar + δ) * T) * forwardStateInt T δ ηBar c α t := by
  let g : ℝ → ℝ := fun r ↦ c r * Real.exp (α r + δ * r)
  have hg_shift : ∀ r, g (r + T) = Real.exp ((ηBar + δ) * T) * g r := fun r ↦ by
    simp only [g, hc_per r, hα_per r]
    rw [show α r + T * ηBar + δ * (r + T) = (α r + δ * r) + (ηBar + δ) * T by ring,
      Real.exp_add]
    ring
  have h1 : ∫ r in (0 : ℝ)..t + T, g r =
      (∫ r in (0 : ℝ)..T, g r) + Real.exp ((ηBar + δ) * T) * ∫ r in (0 : ℝ)..t, g r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hce_int 0 T) (hce_int T (t + T))]
    congr 1
    have hc : ∫ r in (0 : ℝ)..t, g (r + T) = ∫ r in (0 + T)..(t + T), g r :=
      intervalIntegral.integral_comp_add_right g T
    rw [zero_add] at hc
    rw [← hc]
    simp_rw [hg_shift]
    exact intervalIntegral.integral_const_mul _ _
  have h2 : ∫ r in t + T..T, g r =
      -Real.exp ((ηBar + δ) * T) * ∫ r in (0 : ℝ)..t, g r := by
    rw [intervalIntegral.integral_symm T (t + T)]
    have hc : ∫ r in (0 : ℝ)..t, g (r + T) = ∫ r in (0 + T)..(t + T), g r :=
      intervalIntegral.integral_comp_add_right g T
    rw [zero_add] at hc
    rw [← hc]
    simp_rw [hg_shift]
    rw [intervalIntegral.integral_const_mul]
    ring
  have hsplit : ∫ r in (0 : ℝ)..T, g r = (∫ r in (0 : ℝ)..t, g r) + ∫ r in t..T, g r :=
    (intervalIntegral.integral_add_adjacent_intervals (hce_int 0 t) (hce_int t T)).symm
  rw [forwardStateInt_def]
  change (∫ r in (0 : ℝ)..t + T, g r) + Real.exp (-(ηBar + δ) * T) * ∫ r in t + T..T, g r =
    Real.exp ((ηBar + δ) * T) * ((∫ r in (0 : ℝ)..t, g r) +
      Real.exp (-(ηBar + δ) * T) * ∫ r in t..T, g r)
  rw [h1, h2, hsplit]
  have hexp : Real.exp (-(ηBar + δ) * T) * Real.exp ((ηBar + δ) * T) = 1 := by
    rw [← Real.exp_add, show -(ηBar + δ) * T + (ηBar + δ) * T = 0 by ring, Real.exp_zero]
  calc _ = (Real.exp ((ηBar + δ) * T) * ∫ r in (0 : ℝ)..t, g r) + ∫ r in t..T, g r := by
        rw [show Real.exp (-(ηBar + δ) * T) * (-Real.exp ((ηBar + δ) * T) *
            ∫ r in (0 : ℝ)..t, g r) = -(Real.exp (-(ηBar + δ) * T) * Real.exp ((ηBar + δ) * T)) *
            ∫ r in (0 : ℝ)..t, g r by ring, hexp]
        ring
    _ = Real.exp ((ηBar + δ) * T) *
          ((∫ r in (0 : ℝ)..t, g r) + Real.exp (-(ηBar + δ) * T) * ∫ r in t..T, g r) := by
        rw [mul_add, ← mul_assoc, mul_comm (Real.exp ((ηBar + δ) * T)) (Real.exp (-(ηBar + δ) * T)),
          hexp, one_mul]

lemma stateOp_periodic {T δ ηBar : ℝ} {c α : ℝ → ℝ}
    (hc_per : Periodic c T) (hα_per : ∀ t, α (t + T) = α t + T * ηBar)
    (hce_int : ∀ a b, IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume a b) :
    Periodic (stateOp T δ ηBar c α) T := by
  intro t
  rw [stateOp_eq_forwardStateInt, stateOp_eq_forwardStateInt]
  have hfwd := forwardStateInt_add_period hc_per hα_per hce_int t
  rw [hfwd, hα_per t,
    show -(α t + T * ηBar) - δ * (t + T) = (-(α t) - δ * t) + -(ηBar + δ) * T by ring,
    Real.exp_add]
  have hexp : Real.exp (-(ηBar + δ) * T) * Real.exp ((ηBar + δ) * T) = 1 := by
    rw [← Real.exp_add, show -(ηBar + δ) * T + (ηBar + δ) * T = 0 by ring, Real.exp_zero]
  calc Real.exp (-(α t) - δ * t) * Real.exp (-(ηBar + δ) * T) /
        (1 - Real.exp (-(ηBar + δ) * T)) *
        (Real.exp ((ηBar + δ) * T) * forwardStateInt T δ ηBar c α t)
      = Real.exp (-(α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
          ((Real.exp (-(ηBar + δ) * T) * Real.exp ((ηBar + δ) * T)) *
            forwardStateInt T δ ηBar c α t) := by ring
    _ = Real.exp (-(α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
          forwardStateInt T δ ηBar c α t := by rw [hexp, one_mul]

lemma stateOp_periodic_of_periodicStieltjes {T δ ηBar : ℝ} (hT : 0 < T)
    {c : ℝ → ℝ} (hc_per : Periodic c T) (hc_int : IntervalIntegrable c volume 0 T)
    (α : PeriodicStieltjes T) (hα : α T = T * ηBar) :
    Periodic (stateOp T δ ηBar c α) T :=
  stateOp_periodic hc_per (fun t ↦ by rw [α.add_period, hα])
    (fun a b ↦ intervalIntegrable_mul_exp_of_monotone δ
      (hc_per.intervalIntegrable₀ hT.ne' hc_int a b) α.mono)

lemma stateOp_eq_kernel_integral {T δ ηBar : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hη : 0 < ηBar)
    {c α : ℝ → ℝ} (hce : IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume 0 T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    stateOp T δ ηBar c α t =
      Real.exp (-(α t) - δ * t) *
        ∫ r in (0 : ℝ)..T, periodicKernel T δ ηBar t r * (c r * Real.exp (α r + δ * r)) := by
  have hratio : Real.exp (-(ηBar + δ) * T) / (1 - Real.exp (-(ηBar + δ) * T)) =
      (Real.exp ((ηBar + δ) * T) - 1)⁻¹ := by
    have hexp : Real.exp (-(ηBar + δ) * T) = (Real.exp ((ηBar + δ) * T))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    rw [hexp]
    have hpos : Real.exp ((ηBar + δ) * T) ≠ 0 := Real.exp_ne_zero _
    have hne1 : Real.exp ((ηBar + δ) * T) - 1 ≠ 0 := by
      have : 1 < Real.exp ((ηBar + δ) * T) := Real.one_lt_exp_iff.mpr (by nlinarith)
      linarith
    field_simp
  have hsub0 : IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume 0 t :=
    hce.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le]))
  have hsubT : IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume t T :=
    hce.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hT.le]) right_mem_uIcc)
  have hne_t : ∀ᵐ r : ℝ, r ≠ t := compl_mem_ae_iff.mpr (measure_singleton t)
  have hk_split : ∫ r in (0 : ℝ)..T, periodicKernel T δ ηBar t r * (c r * Real.exp (α r + δ * r)) =
      (∫ r in (0 : ℝ)..t, periodicKernel T δ ηBar t r * (c r * Real.exp (α r + δ * r))) +
        ∫ r in t..T, periodicKernel T δ ηBar t r * (c r * Real.exp (α r + δ * r)) := by
    have hk0 : IntervalIntegrable (fun r ↦ periodicKernel T δ ηBar t r *
        (c r * Real.exp (α r + δ * r))) volume 0 t := by
      refine (hsub0.const_mul (1 - Real.exp (-(ηBar + δ) * T))⁻¹).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hne_t] with r hrt hr
      rw [uIoc_of_le ht.1] at hr
      rw [periodicKernel_of_lt (lt_of_le_of_ne hr.2 hrt)]
    have hkT : IntervalIntegrable (fun r ↦ periodicKernel T δ ηBar t r *
        (c r * Real.exp (α r + δ * r))) volume t T := by
      refine (hsubT.const_mul (Real.exp ((ηBar + δ) * T) - 1)⁻¹).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      refine ae_of_all _ fun r hr ↦ ?_
      rw [uIoc_of_le ht.2] at hr
      rw [periodicKernel_of_le hr.1.le]
    exact (intervalIntegral.integral_add_adjacent_intervals hk0 hkT).symm
  have hk0_eq : ∫ r in (0 : ℝ)..t, periodicKernel T δ ηBar t r * (c r * Real.exp (α r + δ * r)) =
      (1 - Real.exp (-(ηBar + δ) * T))⁻¹ * ∫ r in (0 : ℝ)..t, c r * Real.exp (α r + δ * r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne_t] with r hrt hr
    rw [uIoc_of_le ht.1] at hr
    rw [periodicKernel_of_lt (lt_of_le_of_ne hr.2 hrt)]
  have hkT_eq : ∫ r in t..T, periodicKernel T δ ηBar t r * (c r * Real.exp (α r + δ * r)) =
      (Real.exp ((ηBar + δ) * T) - 1)⁻¹ * ∫ r in t..T, c r * Real.exp (α r + δ * r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with r hr
    rw [uIoc_of_le ht.2] at hr
    rw [periodicKernel_of_le hr.1.le]
  rw [stateOp_def, hk_split, hk0_eq, hkT_eq, ← hratio]
  ring

lemma stateOp_nonneg {T δ ηBar : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hη : 0 < ηBar)
    {c α : ℝ → ℝ} (hc_nn : ∀ᵐ r, 0 ≤ c r) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ stateOp T δ ηBar c α t := by
  rw [stateOp_def]
  have hden : 0 < 1 - Real.exp (-(ηBar + δ) * T) := by
    have : Real.exp (-(ηBar + δ) * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hi1 : 0 ≤ ∫ r in (0 : ℝ)..t, c r * Real.exp (α r + δ * r) :=
    intervalIntegral.integral_nonneg_of_ae ht.1
      (hc_nn.mono fun r hr ↦ mul_nonneg hr (Real.exp_pos _).le)
  have hi2 : 0 ≤ ∫ r in t..T, c r * Real.exp (α r + δ * r) :=
    intervalIntegral.integral_nonneg_of_ae ht.2
      (hc_nn.mono fun r hr ↦ mul_nonneg hr (Real.exp_pos _).le)
  have hbr : 0 ≤ (∫ r in (0 : ℝ)..t, c r * Real.exp (α r + δ * r)) +
      Real.exp (-(ηBar + δ) * T) * ∫ r in t..T, c r * Real.exp (α r + δ * r) :=
    add_nonneg hi1 (mul_nonneg (Real.exp_pos _).le hi2)
  exact mul_nonneg (div_nonneg (Real.exp_pos _).le hden.le) hbr

lemma stateOp_le_bound {T δ ηBar : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hη : 0 < ηBar)
    {c : ℝ → ℝ} (hc_int : IntervalIntegrable c volume 0 T) (hc_nn : ∀ᵐ r, 0 ≤ c r)
    (α : PeriodicStieltjes T) (hα : α T = T * ηBar) {t : ℝ} (ht : t ∈ Icc 0 T) :
    stateOp T δ ηBar c α t ≤
      (∫ r in (0 : ℝ)..T, c r) / (1 - Real.exp (-(ηBar + δ) * T)) := by
  have hden : 0 < 1 - Real.exp (-(ηBar + δ) * T) := by
    have : Real.exp (-(ηBar + δ) * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hce_int : IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume 0 T :=
    intervalIntegrable_mul_exp_of_monotone δ hc_int α.mono
  have hsub0 : IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume 0 t :=
    hce_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le]))
  have hsubT : IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume t T :=
    hce_int.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hT.le]) right_mem_uIcc)
  have hc0 : IntervalIntegrable c volume 0 t :=
    hc_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le]))
  have hcT : IntervalIntegrable c volume t T :=
    hc_int.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hT.le]) right_mem_uIcc)
  have hi1 : ∫ r in (0 : ℝ)..t, c r * Real.exp (α r + δ * r) ≤
      Real.exp (α t + δ * t) * ∫ r in (0 : ℝ)..t, c r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict ht.1 hsub0 (hc0.const_mul _) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hc_nn] with r hr hmem
    rw [mul_comm (Real.exp (α t + δ * t))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (add_le_add (α.mono hmem.2) (mul_le_mul_of_nonneg_left hmem.2 hδ.le))) hr
  have hi2 : Real.exp (-(ηBar + δ) * T) * ∫ r in t..T, c r * Real.exp (α r + δ * r) ≤
      ∫ r in t..T, c r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict ht.2 (hsubT.const_mul _) hcT ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hc_nn] with r hr hmem
    have hle : Real.exp (-(ηBar + δ) * T) * Real.exp (α r + δ * r) ≤ 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]
      refine Real.exp_le_exp.mpr ?_
      have hαr : α r ≤ T * ηBar := (α.mono hmem.2).trans_eq hα
      nlinarith [hmem.2]
    calc Real.exp (-(ηBar + δ) * T) * (c r * Real.exp (α r + δ * r))
        = (Real.exp (-(ηBar + δ) * T) * Real.exp (α r + δ * r)) * c r := by ring
      _ ≤ 1 * c r := mul_le_mul_of_nonneg_right hle hr
      _ = c r := one_mul _
  have hexp_t_le : Real.exp (-(α t) - δ * t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [α.nonneg_of_nonneg ht.1, ht.1])
  have hcT_nn : 0 ≤ ∫ r in t..T, c r := intervalIntegral.integral_nonneg_of_ae ht.2 hc_nn
  have hsum_c : (∫ r in (0 : ℝ)..t, c r) + ∫ r in t..T, c r = ∫ r in (0 : ℝ)..T, c r :=
    intervalIntegral.integral_add_adjacent_intervals hc0 hcT
  have hinv_exp : Real.exp (-(α t) - δ * t) * Real.exp (α t + δ * t) = 1 := by
    rw [← Real.exp_add, show -(α t) - δ * t + (α t + δ * t) = 0 by ring, Real.exp_zero]
  rw [stateOp_def]
  calc Real.exp (-(α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
        ((∫ r in (0 : ℝ)..t, c r * Real.exp (α r + δ * r)) +
          Real.exp (-(ηBar + δ) * T) * ∫ r in t..T, c r * Real.exp (α r + δ * r))
      ≤ Real.exp (-(α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
          (Real.exp (α t + δ * t) * (∫ r in (0 : ℝ)..t, c r) + ∫ r in t..T, c r) :=
        mul_le_mul_of_nonneg_left (add_le_add hi1 hi2) (div_nonneg (Real.exp_pos _).le hden.le)
    _ = ((Real.exp (-(α t) - δ * t) * Real.exp (α t + δ * t)) * (∫ r in (0 : ℝ)..t, c r) +
          Real.exp (-(α t) - δ * t) * ∫ r in t..T, c r) / (1 - Real.exp (-(ηBar + δ) * T)) := by
        ring
    _ = ((∫ r in (0 : ℝ)..t, c r) + Real.exp (-(α t) - δ * t) * ∫ r in t..T, c r) /
          (1 - Real.exp (-(ηBar + δ) * T)) := by rw [hinv_exp, one_mul]
    _ ≤ ((∫ r in (0 : ℝ)..t, c r) + 1 * ∫ r in t..T, c r) /
          (1 - Real.exp (-(ηBar + δ) * T)) :=
        div_le_div_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_right hexp_t_le hcT_nn) _) hden.le
    _ = (∫ r in (0 : ℝ)..T, c r) / (1 - Real.exp (-(ηBar + δ) * T)) := by
        rw [one_mul, hsum_c]

lemma stateOp_nonneg_all {T δ ηBar : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hη : 0 < ηBar)
    {c : ℝ → ℝ} (hc_per : Periodic c T) (hc_int : IntervalIntegrable c volume 0 T)
    (hc_nn : ∀ᵐ r, 0 ≤ c r) (α : PeriodicStieltjes T) (hα : α T = T * ηBar) (t : ℝ) :
    0 ≤ stateOp T δ ηBar c α t := by
  obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico hT t 0
  have hper := stateOp_periodic_of_periodicStieltjes (δ := δ) hT hc_per hc_int α hα
  rw [← hper.zsmul k t]
  have hmem : t + k • T ∈ Icc 0 T := ⟨by simpa using hk.1.1, by simpa using hk.1.2.le⟩
  exact stateOp_nonneg hT hδ hη hc_nn hmem

lemma stateOp_le_bound_all {T δ ηBar : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hη : 0 < ηBar)
    {c : ℝ → ℝ} (hc_per : Periodic c T) (hc_int : IntervalIntegrable c volume 0 T)
    (hc_nn : ∀ᵐ r, 0 ≤ c r) (α : PeriodicStieltjes T) (hα : α T = T * ηBar) (t : ℝ) :
    stateOp T δ ηBar c α t ≤
      (∫ r in (0 : ℝ)..T, c r) / (1 - Real.exp (-(ηBar + δ) * T)) := by
  obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico hT t 0
  have hper := stateOp_periodic_of_periodicStieltjes (δ := δ) hT hc_per hc_int α hα
  rw [← hper.zsmul k t]
  have hmem : t + k • T ∈ Icc 0 T := ⟨by simpa using hk.1.1, by simpa using hk.1.2.le⟩
  exact stateOp_le_bound hT hδ hη hc_int hc_nn α hα hmem

lemma forwardStateInt_continuous {T δ ηBar : ℝ} {c α : ℝ → ℝ}
    (hce : ∀ a b, IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume a b) :
    Continuous (forwardStateInt T δ ηBar c α) := by
  have h1 : Continuous (fun t ↦ ∫ r in (0 : ℝ)..t, c r * Real.exp (α r + δ * r)) :=
    intervalIntegral.continuous_primitive hce 0
  have h2 : Continuous (fun t ↦ ∫ r in t..T, c r * Real.exp (α r + δ * r)) := by
    have : (fun t ↦ ∫ r in t..T, c r * Real.exp (α r + δ * r)) =
        fun t ↦ (∫ r in (0 : ℝ)..T, c r * Real.exp (α r + δ * r)) -
          ∫ r in (0 : ℝ)..t, c r * Real.exp (α r + δ * r) := by
      ext t
      exact (intervalIntegral.integral_interval_sub_left (hce 0 T) (hce 0 t)).symm
    rw [this]
    exact continuous_const.sub h1
  change Continuous (fun t ↦ (∫ r in (0 : ℝ)..t, c r * Real.exp (α r + δ * r)) +
    Real.exp (-(ηBar + δ) * T) * ∫ r in t..T, c r * Real.exp (α r + δ * r))
  exact h1.add (continuous_const.mul h2)

lemma stateOp_aestronglyMeasurable {T δ ηBar : ℝ} (hT : 0 < T)
    {c : ℝ → ℝ} (hc_per : Periodic c T) (hc_int : IntervalIntegrable c volume 0 T)
    (α : PeriodicStieltjes T) :
    AEStronglyMeasurable (stateOp T δ ηBar c α) volume := by
  have hce : ∀ a b, IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume a b :=
    fun a b ↦ intervalIntegrable_mul_exp_of_monotone δ
      (hc_per.intervalIntegrable₀ hT.ne' hc_int a b) α.mono
  have hm_exp : Measurable (fun t ↦ Real.exp (-(α t) - δ * t) /
      (1 - Real.exp (-(ηBar + δ) * T))) :=
    (Real.continuous_exp.measurable.comp
      (α.mono.measurable.neg.sub (continuous_const.mul continuous_id).measurable)).div_const _
  have hm_fwd : Continuous (forwardStateInt T δ ηBar c α) := forwardStateInt_continuous hce
  change AEStronglyMeasurable (fun t ↦ Real.exp (-(α t) - δ * t) /
      (1 - Real.exp (-(ηBar + δ) * T)) * forwardStateInt T δ ηBar c α t) volume
  exact (hm_exp.mul hm_fwd.measurable).aestronglyMeasurable

lemma mul_stateOp_intervalIntegrable {T δ ηBar : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hη : 0 < ηBar)
    {c w : ℝ → ℝ} (hc_per : Periodic c T) (hc_int : IntervalIntegrable c volume 0 T)
    (hc_nn : ∀ᵐ r, 0 ≤ c r) (hw_int : IntervalIntegrable w volume 0 T)
    (α : PeriodicStieltjes T) (hα : α T = T * ηBar) :
    IntervalIntegrable (fun t ↦ w t * stateOp T δ ηBar c α t) volume 0 T := by
  have haes : AEStronglyMeasurable (stateOp T δ ηBar c α) (volume.restrict (uIoc 0 T)) :=
    (stateOp_aestronglyMeasurable hT hc_per hc_int α).mono_measure Measure.restrict_le_self
  have hbd : ∀ᵐ t ∂(volume.restrict (uIoc 0 T)),
      ‖stateOp T δ ηBar c α t‖ ≤ (∫ r in (0 : ℝ)..T, c r) / (1 - Real.exp (-(ηBar + δ) * T)) := by
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_
    rw [uIoc_of_le hT.le] at ht
    have hmem : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    rw [Real.norm_of_nonneg (stateOp_nonneg hT hδ hη hc_nn hmem)]
    exact stateOp_le_bound hT hδ hη hc_int hc_nn α hα hmem
  rw [intervalIntegrable_iff] at hw_int ⊢
  exact hw_int.mul_bdd haes hbd

end BasicStateProperties

end Papers.arxiv_2502_06267

