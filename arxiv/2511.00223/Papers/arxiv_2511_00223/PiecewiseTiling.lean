module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hussein Nassar and Andrew Weber, "How periodic surfaces bend without stretching",
arXiv:2511.00223 (v1), https://arxiv.org/abs/2511.00223v1 (DOI: 10.3929/ethz-b-000728788;
Proceedings of the IASS 2024 Symposium). Copyright (c) 2024 by Hussein NASSAR and Andrew WEBER;
published in the Proceedings of the IASS Annual Symposium 2024 with permission; licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_00223.LinearizedGauss

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Curvilinear Periodic Tilings, Divergence Theorem, and Piecewise-$C^2$ Predicates

Elementary planar divergence theorem (`stripInt_div`) over horizontal curvilinear strips bounded
by `C¹` crease curves, periodic curvilinear row-slab tilings (`PeriodicTiling`), piecewise-`C²`
surface/isometry/mode predicates, and strip-local derivative/constancy helpers.

## Main declarations

- `CurvedHStrip`, `CurvedHStrip.translate`, `CurvedHStrip.isOpen_interior`,
  `CurvedHStrip.closure_interior`, `stripInt`, `stripInt_div`.
- `PeriodicTiling`, `PeriodicTiling.strip`, `PeriodicTiling.shiftedStrip`,
  `PeriodicTiling.covers`, `periodicTilingTrivial`.
- `IsPiecewiseC2Surface`, `IsPiecewiseC2Isometric`, `IsPiecewiseC2MembraneMode`,
  `IsPiecewiseC2FlexureMode`, `isPiecewiseC2Surface_of_contDiff`,
  `isPiecewiseC2Isometric_of_contDiff`, `partialX_eq_of_eventuallyEq`,
  `partialY_eq_of_eventuallyEq`.

## Source correspondence

Supports the extension of Theorem 1 of `arXiv:2511.00223v1` (Section 1, lines 94 and 141–149)
to piecewise-smooth curved-crease and piecewise-linear origami periodic surfaces.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00223

open MinimalSurface Matrix
open scoped ContDiff InnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Curvilinear Horizontal Strips and Planar Divergence Theorem -/

/-- A horizontal curvilinear strip `{(x, y) : y ∈ [y₀, y₁], α y ≤ x ≤ β y}` bounded by `C¹`
curves `α ≤ β` with nondegenerate open interior (`α y < β y` for `y ∈ (y₀, y₁)`). -/
structure CurvedHStrip where
  /-- Lower vertical bound. -/
  y₀ : ℝ
  /-- Upper vertical bound. -/
  y₁ : ℝ
  /-- Left boundary curve `x = α y`. -/
  α : ℝ → ℝ
  /-- Right boundary curve `x = β y`. -/
  β : ℝ → ℝ
  /-- Strict vertical extent `y₀ < y₁`. -/
  hy : y₀ < y₁
  /-- Differentiability of `α` on `[y₀, y₁]`. -/
  hα_diff : ∀ y ∈ Set.Icc y₀ y₁, DifferentiableAt ℝ α y
  /-- Differentiability of `β` on `[y₀, y₁]`. -/
  hβ_diff : ∀ y ∈ Set.Icc y₀ y₁, DifferentiableAt ℝ β y
  /-- Continuity of `deriv α` on `[y₀, y₁]`. -/
  hα'_cont : ContinuousOn (deriv α) (Set.Icc y₀ y₁)
  /-- Continuity of `deriv β` on `[y₀, y₁]`. -/
  hβ'_cont : ContinuousOn (deriv β) (Set.Icc y₀ y₁)
  /-- Ordering `α y ≤ β y` across `[y₀, y₁]`. -/
  hαβ : ∀ y ∈ Set.Icc y₀ y₁, α y ≤ β y
  /-- Strict ordering `α y < β y` on `(y₀, y₁)`. -/
  hαβ_lt : ∀ y ∈ Set.Ioo y₀ y₁, α y < β y

attribute [nolint defsWithUnderscore]
  CurvedHStrip.y₀ CurvedHStrip.y₁ CurvedHStrip.α CurvedHStrip.β

/-- Closed membership predicate for a curvilinear horizontal strip `S`. -/
@[nolint defsWithUnderscore]
def CurvedHStrip.mem (S : CurvedHStrip) (p : ℝ²) : Prop :=
  p 1 ∈ Set.Icc S.y₀ S.y₁ ∧ p 0 ∈ Set.Icc (S.α (p 1)) (S.β (p 1))

/-- Open interior membership predicate for a curvilinear horizontal strip `S`. -/
@[nolint defsWithUnderscore]
def CurvedHStrip.interior (S : CurvedHStrip) (p : ℝ²) : Prop :=
  p 1 ∈ Set.Ioo S.y₀ S.y₁ ∧ p 0 ∈ Set.Ioo (S.α (p 1)) (S.β (p 1))

/-- Translating a `CurvedHStrip` by `(a, b) : ℝ × ℝ`. -/
@[nolint defsWithUnderscore]
def CurvedHStrip.translate (S : CurvedHStrip) (a b : ℝ) : CurvedHStrip where
  y₀ := S.y₀ + b
  y₁ := S.y₁ + b
  α := fun y ↦ S.α (y - b) + a
  β := fun y ↦ S.β (y - b) + a
  hy := by linarith [S.hy]
  hα_diff := fun y hy ↦
    ((S.hα_diff (y - b) ⟨by linarith [hy.1], by linarith [hy.2]⟩).comp y
      (differentiableAt_id.sub (differentiableAt_const b))).add (differentiableAt_const a)
  hβ_diff := fun y hy ↦
    ((S.hβ_diff (y - b) ⟨by linarith [hy.1], by linarith [hy.2]⟩).comp y
      (differentiableAt_id.sub (differentiableAt_const b))).add (differentiableAt_const a)
  hα'_cont := by
    have heq : Set.EqOn (deriv fun y ↦ S.α (y - b) + a) (fun y ↦ deriv S.α (y - b))
        (Set.Icc (S.y₀ + b) (S.y₁ + b)) := fun y hy ↦ by
      have hd := ((S.hα_diff (y - b) ⟨by linarith [hy.1], by linarith [hy.2]⟩).hasDerivAt.comp y
        ((hasDerivAt_id' y).sub_const b)).add_const a
      simpa using hd.deriv
    refine ContinuousOn.congr (S.hα'_cont.comp (continuousOn_id.sub continuousOn_const)
      fun y hy ↦ by
        simp only [Pi.sub_apply, id_eq, Set.mem_Icc] at hy ⊢
        exact ⟨by linarith, by linarith⟩) heq
  hβ'_cont := by
    have heq : Set.EqOn (deriv fun y ↦ S.β (y - b) + a) (fun y ↦ deriv S.β (y - b))
        (Set.Icc (S.y₀ + b) (S.y₁ + b)) := fun y hy ↦ by
      have hd := ((S.hβ_diff (y - b) ⟨by linarith [hy.1], by linarith [hy.2]⟩).hasDerivAt.comp y
        ((hasDerivAt_id' y).sub_const b)).add_const a
      simpa using hd.deriv
    refine ContinuousOn.congr (S.hβ'_cont.comp (continuousOn_id.sub continuousOn_const)
      fun y hy ↦ by
        simp only [Pi.sub_apply, id_eq, Set.mem_Icc] at hy ⊢
        exact ⟨by linarith, by linarith⟩) heq
  hαβ := fun y hy ↦ by
    linarith [S.hαβ (y - b) ⟨by linarith [hy.1], by linarith [hy.2]⟩]
  hαβ_lt := fun y hy ↦ by
    linarith [S.hαβ_lt (y - b) ⟨by linarith [hy.1], by linarith [hy.2]⟩]

@[simp] theorem CurvedHStrip.mem_translate {S : CurvedHStrip} {a b : ℝ} {p : ℝ²} :
    (S.translate a b).mem p ↔ S.mem (pt (p 0 - a) (p 1 - b)) := by
  simp only [CurvedHStrip.mem, CurvedHStrip.translate, pt_apply_zero, pt_apply_one, Set.mem_Icc]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Iterated 2D integral over a curvilinear horizontal strip `S`. -/
@[nolint defsWithUnderscore]
def stripInt (S : CurvedHStrip) (g : ℝ² → ℝ) : ℝ :=
  ∫ y in S.y₀..S.y₁, ∫ x in S.α y..S.β y, g (pt x y)

lemma CurvedHStrip.continuousOn_α (S : CurvedHStrip) :
    ContinuousOn S.α (Set.Icc S.y₀ S.y₁) := fun y hy ↦
  (S.hα_diff y hy).continuousAt.continuousWithinAt

lemma CurvedHStrip.continuousOn_β (S : CurvedHStrip) :
    ContinuousOn S.β (Set.Icc S.y₀ S.y₁) := fun y hy ↦
  (S.hβ_diff y hy).continuousAt.continuousWithinAt

lemma CurvedHStrip.mem_pt_of_mem {S : CurvedHStrip} {x y : ℝ}
    (hy : y ∈ Set.Icc S.y₀ S.y₁) (hx : x ∈ Set.Icc (S.α y) (S.β y)) :
    S.mem (pt x y) := by
  simpa [CurvedHStrip.mem] using ⟨hy, hx⟩

lemma CurvedHStrip.mem_pt_aff {S : CurvedHStrip} {t y : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc S.y₀ S.y₁) :
    S.mem (pt (S.α y + (S.β y - S.α y) * t) y) := by
  refine S.mem_pt_of_mem hy ?_
  have hαβ := S.hαβ y hy
  constructor <;> nlinarith [ht.1, ht.2]

lemma continuous_pt : Continuous (fun q : ℝ × ℝ ↦ pt q.1 q.2) := by
  rw [show (fun q : ℝ × ℝ ↦ pt q.1 q.2) = fun q ↦ q.1 • e0 + q.2 • e1 from
    funext fun q ↦ by ext i; fin_cases i <;> simp]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

lemma slice_pt_x_hasDerivAt_at {g : ℝ² → ℝ} {x y : ℝ}
    (hg : DifferentiableAt ℝ g (pt x y)) :
    HasDerivAt (fun t : ℝ ↦ g (pt t y)) (partialX g (pt x y)) x := by
  have hline : HasDerivAt (fun t : ℝ ↦ pt t y) e0 x := by
    rw [show (fun t : ℝ ↦ pt t y) = fun t ↦ pt 0 y + t • e0 from
      funext fun t ↦ by rw [pt_add_smul_e0, zero_add]]
    simpa only [one_smul] using ((hasDerivAt_id' x).smul_const e0).const_add (pt 0 y)
  rw [partialX_def, ← e0_def]
  exact hg.hasFDerivAt.comp_hasDerivAt x (by simpa only [pt_add_smul_e0, zero_add] using hline)

lemma slice_pt_y_hasDerivAt_at {g : ℝ² → ℝ} {x y : ℝ}
    (hg : DifferentiableAt ℝ g (pt x y)) :
    HasDerivAt (fun t : ℝ ↦ g (pt x t)) (partialY g (pt x y)) y := by
  have hline : HasDerivAt (fun t : ℝ ↦ pt x t) e1 y := by
    rw [show (fun t : ℝ ↦ pt x t) = fun t ↦ pt x 0 + t • e1 from
      funext fun t ↦ by rw [pt_add_smul_e1, zero_add]]
    simpa only [one_smul] using ((hasDerivAt_id' y).smul_const e1).const_add (pt x 0)
  rw [partialY_def, ← e1_def]
  exact hg.hasFDerivAt.comp_hasDerivAt y (by simpa only [pt_add_smul_e1, zero_add] using hline)

private lemma continuousOn_intervalIntegral_zero_one {G : ℝ × ℝ → ℝ} {a b : ℝ}
    (hG : ContinuousOn G (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b)) :
    ContinuousOn (fun y ↦ ∫ t in (0 : ℝ)..1, G (t, y)) (Set.Icc a b) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hG
  have hmeas : ∀ y ∈ Set.Icc a b, MeasureTheory.AEStronglyMeasurable
      (fun t ↦ G (t, y)) (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := fun y hy ↦
    (hG.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t (ht : t ∈ Set.Ioc (0 : ℝ) 1) ↦ ⟨⟨ht.1.le, ht.2⟩, hy⟩)).aestronglyMeasurable
      measurableSet_Ioc
  have hbound : ∀ y ∈ Set.Icc a b,
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 1)), ‖G (t, y)‖ ≤ C := fun y hy ↦ by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC (t, y) ⟨⟨ht.1.le, ht.2⟩, hy⟩
  have hcont_pt : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 1)),
      ContinuousOn (fun y ↦ G (t, y)) (Set.Icc a b) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    exact hG.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ ⟨⟨ht.1.le, ht.2⟩, hy⟩
  have hbint : MeasureTheory.Integrable (fun _ : ℝ ↦ C)
      (MeasureTheory.volume.restrict (Set.Ioc 0 1)) :=
    MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hres := MeasureTheory.continuousOn_of_dominated hmeas hbound hbint hcont_pt
  refine ContinuousOn.congr hres fun y _ ↦ ?_
  rw [intervalIntegral.integral_of_le zero_le_one]

private lemma stripInt_inner_continuousOn {S : CurvedHStrip} {g : ℝ² → ℝ}
    (hg : ContinuousOn g { p | S.mem p }) :
    ContinuousOn (fun y ↦ ∫ x in S.α y..S.β y, g (pt x y)) (Set.Icc S.y₀ S.y₁) := by
  let h := fun y ↦ S.β y - S.α y
  have hh_cont : ContinuousOn h (Set.Icc S.y₀ S.y₁) := S.continuousOn_β.sub S.continuousOn_α
  have hbox_snd : ContinuousOn (Prod.snd : ℝ × ℝ → ℝ)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) := continuousOn_snd
  have hbox_fst : ContinuousOn (Prod.fst : ℝ × ℝ → ℝ)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) := continuousOn_fst
  have hh_box : ContinuousOn (fun q : ℝ × ℝ ↦ h q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) := hh_cont.comp hbox_snd fun _ hq ↦ hq.2
  have hα_box : ContinuousOn (fun q : ℝ × ℝ ↦ S.α q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) :=
    S.continuousOn_α.comp hbox_snd fun _ hq ↦ hq.2
  have harg : ContinuousOn (fun q : ℝ × ℝ ↦ pt (S.α q.2 + h q.2 * q.1) q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) :=
    continuous_pt.comp_continuousOn ((hα_box.add (hh_box.mul hbox_fst)).prodMk hbox_snd)
  have hG_cont : ContinuousOn (fun q : ℝ × ℝ ↦ g (pt (S.α q.2 + h q.2 * q.1) q.2) * h q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) :=
    (hg.comp harg fun q hq ↦ S.mem_pt_aff hq.1 hq.2).mul hh_box
  have heq : Set.EqOn (fun y ↦ ∫ x in S.α y..S.β y, g (pt x y))
      (fun y ↦ ∫ t in (0 : ℝ)..1, g (pt (S.α y + h y * t) y) * h y) (Set.Icc S.y₀ S.y₁) := by
    intro y _
    dsimp only
    rw [intervalIntegral.integral_mul_const, mul_comm, ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_add_mul (f := fun x ↦ g (pt x y))]
    simp [h]
  exact (continuousOn_intervalIntegral_zero_one hG_cont).congr heq

private lemma stripInt_inner_intervalIntegrable {S : CurvedHStrip} {g : ℝ² → ℝ}
    (hg : ContinuousOn g { p | S.mem p }) :
    IntervalIntegrable (fun y ↦ ∫ x in S.α y..S.β y, g (pt x y))
      MeasureTheory.volume S.y₀ S.y₁ :=
  (stripInt_inner_continuousOn hg).intervalIntegrable_of_Icc S.hy.le

lemma stripInt_add {S : CurvedHStrip} {f g : ℝ² → ℝ}
    (hf : ContinuousOn f { p | S.mem p }) (hg : ContinuousOn g { p | S.mem p }) :
    stripInt S (fun p ↦ f p + g p) = stripInt S f + stripInt S g := by
  dsimp only [stripInt]
  have hinner : ∀ y ∈ Set.uIcc S.y₀ S.y₁,
      (∫ x in S.α y..S.β y, f (pt x y) + g (pt x y)) =
        (∫ x in S.α y..S.β y, f (pt x y)) + (∫ x in S.α y..S.β y, g (pt x y)) := by
    intro y hy
    rw [Set.uIcc_of_le S.hy.le] at hy
    have hpt : ContinuousOn (fun x ↦ pt x y) (Set.Icc (S.α y) (S.β y)) :=
      (continuous_pt.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hf_int : IntervalIntegrable (fun x ↦ f (pt x y)) MeasureTheory.volume (S.α y) (S.β y) :=
      (hf.comp hpt fun x hx ↦ S.mem_pt_of_mem hy hx).intervalIntegrable_of_Icc (S.hαβ y hy)
    have hg_int : IntervalIntegrable (fun x ↦ g (pt x y)) MeasureTheory.volume (S.α y) (S.β y) :=
      (hg.comp hpt fun x hx ↦ S.mem_pt_of_mem hy hx).intervalIntegrable_of_Icc (S.hαβ y hy)
    exact intervalIntegral.integral_add hf_int hg_int
  rw [intervalIntegral.integral_congr hinner]
  exact intervalIntegral.integral_add (stripInt_inner_intervalIntegrable hf)
    (stripInt_inner_intervalIntegrable hg)

lemma stripInt_congr {S : CurvedHStrip} {f g : ℝ² → ℝ}
    (hfg : ∀ p, S.mem p → f p = g p) :
    stripInt S f = stripInt S g := by
  dsimp only [stripInt]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le S.hy.le] at hy
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (S.hαβ y hy)] at hx
  exact hfg (pt x y) (S.mem_pt_of_mem hy hx)

private lemma stripInt_partialX {S : CurvedHStrip} {F₁ : ℝ² → ℝ}
    (hF₁_diff : ∀ p, S.mem p → DifferentiableAt ℝ F₁ p)
    (hF₁x_cont : ContinuousOn (partialX F₁) { p | S.mem p }) :
    stripInt S (partialX F₁) =
      ∫ y in S.y₀..S.y₁, (F₁ (pt (S.β y) y) - F₁ (pt (S.α y) y)) := by
  dsimp only [stripInt]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le S.hy.le] at hy
  have hint : IntervalIntegrable (fun x ↦ partialX F₁ (pt x y))
      MeasureTheory.volume (S.α y) (S.β y) :=
    (hF₁x_cont.comp (continuous_pt.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun x hx ↦ S.mem_pt_of_mem hy hx).intervalIntegrable_of_Icc (S.hαβ y hy)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ by
      rw [Set.uIcc_of_le (S.hαβ y hy)] at hx
      exact slice_pt_x_hasDerivAt_at (hF₁_diff (pt x y) (S.mem_pt_of_mem hy hx)))
    hint

private lemma stripInt_partialY {S : CurvedHStrip} {F₂ : ℝ² → ℝ}
    (hF₂_diff : ∀ p, S.mem p → DifferentiableAt ℝ F₂ p)
    (hF₂_cont : ContinuousOn F₂ { p | S.mem p })
    (hF₂x_cont : ContinuousOn (partialX F₂) { p | S.mem p })
    (hF₂y_cont : ContinuousOn (partialY F₂) { p | S.mem p }) :
    stripInt S (partialY F₂) =
      (∫ x in S.α S.y₁..S.β S.y₁, F₂ (pt x S.y₁)) -
        (∫ x in S.α S.y₀..S.β S.y₀, F₂ (pt x S.y₀)) -
        ∫ y in S.y₀..S.y₁,
          (F₂ (pt (S.β y) y) * deriv S.β y - F₂ (pt (S.α y) y) * deriv S.α y) := by
  let h := fun y ↦ S.β y - S.α y
  let xmap := fun t y ↦ S.α y + h y * t
  let xderiv := fun t y ↦ deriv S.α y + (deriv S.β y - deriv S.α y) * t
  let K := fun t y ↦ F₂ (pt (xmap t y) y) * h y
  let M := fun t y ↦ F₂ (pt (xmap t y) y) * xderiv t y
  let Ky := fun t y ↦
    (xderiv t y * partialX F₂ (pt (xmap t y) y) + partialY F₂ (pt (xmap t y) y)) * h y +
      F₂ (pt (xmap t y) y) * (deriv S.β y - deriv S.α y)
  let Mt := fun t y ↦
    h y * partialX F₂ (pt (xmap t y) y) * xderiv t y +
      F₂ (pt (xmap t y) y) * (deriv S.β y - deriv S.α y)
  have hh_cont : ContinuousOn h (Set.Icc S.y₀ S.y₁) := S.continuousOn_β.sub S.continuousOn_α
  have hbox_snd : ContinuousOn (Prod.snd : ℝ × ℝ → ℝ)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) := continuousOn_snd
  have hbox_fst : ContinuousOn (Prod.fst : ℝ × ℝ → ℝ)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) := continuousOn_fst
  have hh_box : ContinuousOn (fun q : ℝ × ℝ ↦ h q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) := hh_cont.comp hbox_snd fun _ hq ↦ hq.2
  have hα_box : ContinuousOn (fun q : ℝ × ℝ ↦ S.α q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) := S.continuousOn_α.comp hbox_snd fun _ hq ↦ hq.2
  have hα'_box : ContinuousOn (fun q : ℝ × ℝ ↦ deriv S.α q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) := S.hα'_cont.comp hbox_snd fun _ hq ↦ hq.2
  have hβα'_box : ContinuousOn (fun q : ℝ × ℝ ↦ deriv S.β q.2 - deriv S.α q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) :=
    (S.hβ'_cont.sub S.hα'_cont).comp hbox_snd fun _ hq ↦ hq.2
  have hxd_cont : ContinuousOn (fun q : ℝ × ℝ ↦ xderiv q.1 q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) := hα'_box.add (hβα'_box.mul hbox_fst)
  have hpt_cont : ContinuousOn (fun q : ℝ × ℝ ↦ pt (xmap q.1 q.2) q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) :=
    continuous_pt.comp_continuousOn ((hα_box.add (hh_box.mul hbox_fst)).prodMk hbox_snd)
  have hpt_mem : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁,
      S.mem (pt (xmap q.1 q.2) q.2) := fun q hq ↦ S.mem_pt_aff hq.1 hq.2
  have hF₂_comp : ContinuousOn (fun q : ℝ × ℝ ↦ F₂ (pt (xmap q.1 q.2) q.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) := hF₂_cont.comp hpt_cont hpt_mem
  have hF₂x_comp : ContinuousOn (fun q : ℝ × ℝ ↦ partialX F₂ (pt (xmap q.1 q.2) q.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) := hF₂x_cont.comp hpt_cont hpt_mem
  have hF₂y_comp : ContinuousOn (fun q : ℝ × ℝ ↦ partialY F₂ (pt (xmap q.1 q.2) q.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) := hF₂y_cont.comp hpt_cont hpt_mem
  have hKy_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Ky q.1 q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) :=
    (((hxd_cont.mul hF₂x_comp).add hF₂y_comp).mul hh_box).add (hF₂_comp.mul hβα'_box)
  have hMt_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Mt q.1 q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc S.y₀ S.y₁) :=
    ((hh_box.mul hF₂x_comp).mul hxd_cont).add (hF₂_comp.mul hβα'_box)
  have hKy_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc S.y₀ S.y₁,
      HasDerivAt (fun s ↦ K t s) (Ky t y) y := by
    intro t ht y hy
    have hαd := (S.hα_diff y hy).hasDerivAt
    have hβd := (S.hβ_diff y hy).hasDerivAt
    have hhd : HasDerivAt h (deriv S.β y - deriv S.α y) y := hβd.fun_sub hαd
    have hxd : HasDerivAt (fun s ↦ xmap t s) (xderiv t y) y := by
      simpa [xmap, xderiv] using hαd.fun_add (hhd.mul_const t)
    have hptd : HasDerivAt (fun s ↦ pt (xmap t s) s) (xderiv t y • e0 + (1 : ℝ) • e1) y := by
      have heq : (fun s ↦ pt (xmap t s) s) = fun s ↦ xmap t s • e0 + s • e1 :=
        funext fun s ↦ by ext i; fin_cases i <;> simp
      rw [heq]
      exact (hxd.smul_const e0).fun_add ((hasDerivAt_id' y).smul_const e1)
    have hFd : HasDerivAt (fun s ↦ F₂ (pt (xmap t s) s))
        (fderiv ℝ F₂ (pt (xmap t y) y) (xderiv t y • e0 + (1 : ℝ) • e1)) y :=
      (hF₂_diff (pt (xmap t y) y) (S.mem_pt_aff ht hy)).hasFDerivAt.comp_hasDerivAt
        (f := fun s ↦ pt (xmap t s) s) y hptd
    have hFd_val : fderiv ℝ F₂ (pt (xmap t y) y) (xderiv t y • e0 + (1 : ℝ) • e1) =
        xderiv t y * partialX F₂ (pt (xmap t y) y) + partialY F₂ (pt (xmap t y) y) := by
      rw [fderiv_apply_eq_partials]
      simp [e0_apply_zero, e0_apply_one, e1_apply_zero, e1_apply_one]
    rw [hFd_val] at hFd
    simpa [K, Ky] using hFd.fun_mul hhd
  have hMt_deriv : ∀ y ∈ Set.Icc S.y₀ S.y₁, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u ↦ M u y) (Mt t y) t := by
    intro y hy t ht
    have hxd : HasDerivAt (fun u ↦ xmap u y) (h y) t := by
      simpa [xmap] using ((hasDerivAt_id' t).const_mul (h y)).const_add (S.α y)
    have hptd : HasDerivAt (fun u ↦ pt (xmap u y) y) (h y • e0) t := by
      have heq : (fun u ↦ pt (xmap u y) y) = fun u ↦ xmap u y • e0 + y • e1 :=
        funext fun u ↦ by ext i; fin_cases i <;> simp
      rw [heq]
      simpa using (hxd.smul_const e0).add_const (y • e1)
    have hFd : HasDerivAt (fun u ↦ F₂ (pt (xmap u y) y))
        (fderiv ℝ F₂ (pt (xmap t y) y) (h y • e0)) t :=
      (hF₂_diff (pt (xmap t y) y) (S.mem_pt_aff ht hy)).hasFDerivAt.comp_hasDerivAt
        (f := fun u ↦ pt (xmap u y) y) t hptd
    have hFd_val : fderiv ℝ F₂ (pt (xmap t y) y) (h y • e0) =
        h y * partialX F₂ (pt (xmap t y) y) := by
      rw [fderiv_apply_eq_partials]
      simp [e0_apply_zero, e0_apply_one]
    rw [hFd_val] at hFd
    have hxdd : HasDerivAt (fun u ↦ xderiv u y) (deriv S.β y - deriv S.α y) t := by
      simpa [xderiv] using ((hasDerivAt_id' t).const_mul (deriv S.β y - deriv S.α y)).const_add
        (deriv S.α y)
    simpa [M, Mt] using hFd.fun_mul hxdd
  have hKy_int : MeasureTheory.IntegrableOn (Function.uncurry fun y t ↦ Ky t y)
      (Set.uIoc S.y₀ S.y₁ ×ˢ Set.uIoc 0 1) := by
    have hcomp : IsCompact (Set.Icc S.y₀ S.y₁ ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    have hswap : ContinuousOn (Function.uncurry fun y t ↦ Ky t y)
        (Set.Icc S.y₀ S.y₁ ×ˢ Set.Icc (0 : ℝ) 1) :=
      hKy_cont.comp (continuous_swap.continuousOn (s := Set.Icc S.y₀ S.y₁ ×ˢ Set.Icc (0 : ℝ) 1))
        fun _ hq ↦ ⟨hq.2, hq.1⟩
    refine (hswap.integrableOn_compact hcomp).mono_set ?_
    rw [Set.uIoc_of_le S.hy.le, Set.uIoc_of_le zero_le_one]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hLHS_sub : stripInt S (partialY F₂) =
      ∫ y in S.y₀..S.y₁, ∫ t in (0 : ℝ)..1, (Ky t y - Mt t y) := by
    dsimp only [stripInt]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le S.hy.le] at hy
    have heq : (fun t ↦ Ky t y - Mt t y) = fun t ↦ partialY F₂ (pt (xmap t y) y) * h y := by
      funext t; dsimp only [Ky, Mt]; ring
    rw [heq, intervalIntegral.integral_mul_const, mul_comm, ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_add_mul (f := fun x ↦ partialY F₂ (pt x y))]
    simp [h]
  have hKy_slice_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun y ↦ Ky t y) MeasureTheory.volume S.y₀ S.y₁ := fun t ht ↦
    (hKy_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ ⟨ht, hy⟩).intervalIntegrable_of_Icc S.hy.le
  have hMt_slice_int : ∀ y ∈ Set.Icc S.y₀ S.y₁,
      IntervalIntegrable (fun t ↦ Mt t y) MeasureTheory.volume 0 1 := fun y hy ↦
    (hMt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨ht, hy⟩).intervalIntegrable_of_Icc zero_le_one
  have hKy_int_outer :
      (∫ y in S.y₀..S.y₁, ∫ t in (0 : ℝ)..1, Ky t y) =
        (∫ x in S.α S.y₁..S.β S.y₁, F₂ (pt x S.y₁)) -
          (∫ x in S.α S.y₀..S.β S.y₀, F₂ (pt x S.y₀)) := by
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hKy_int]
    have hK_ftc : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        (∫ y in S.y₀..S.y₁, Ky t y) = K t S.y₁ - K t S.y₀ := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy ↦ hKy_deriv t ht y (by rwa [Set.uIcc_of_le S.hy.le] at hy))
        (hKy_slice_int t ht)
    rw [intervalIntegral.integral_congr hK_ftc]
    have hK1_int : IntervalIntegrable (fun t ↦ K t S.y₁) MeasureTheory.volume 0 1 :=
      ((hF₂_comp.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, ⟨S.hy.le, le_rfl⟩⟩).mul continuousOn_const).intervalIntegrable_of_Icc
        zero_le_one
    have hK0_int : IntervalIntegrable (fun t ↦ K t S.y₀) MeasureTheory.volume 0 1 :=
      ((hF₂_comp.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, ⟨le_rfl, S.hy.le⟩⟩).mul continuousOn_const).intervalIntegrable_of_Icc
        zero_le_one
    rw [intervalIntegral.integral_sub hK1_int hK0_int]
    have hev (y₀ : ℝ) : (∫ t in (0 : ℝ)..1, K t y₀) = ∫ x in S.α y₀..S.β y₀, F₂ (pt x y₀) := by
      dsimp only [K]
      rw [intervalIntegral.integral_mul_const, mul_comm, ← smul_eq_mul,
        intervalIntegral.smul_integral_comp_add_mul (f := fun x ↦ F₂ (pt x y₀))]
      simp [h]
    rw [hev S.y₁, hev S.y₀]
  have hMt_int_outer :
      (∫ y in S.y₀..S.y₁, ∫ t in (0 : ℝ)..1, Mt t y) =
        ∫ y in S.y₀..S.y₁, (F₂ (pt (S.β y) y) * deriv S.β y - F₂ (pt (S.α y) y) * deriv S.α y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le S.hy.le] at hy
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hMt_deriv y hy t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
      (hMt_slice_int y hy)]
    simp [M, xmap, xderiv, h]
  have hKy_y_int : IntervalIntegrable (fun y ↦ ∫ t in (0 : ℝ)..1, Ky t y)
      MeasureTheory.volume S.y₀ S.y₁ :=
    (continuousOn_intervalIntegral_zero_one hKy_cont).intervalIntegrable_of_Icc S.hy.le
  have hMt_y_int : IntervalIntegrable (fun y ↦ ∫ t in (0 : ℝ)..1, Mt t y)
      MeasureTheory.volume S.y₀ S.y₁ :=
    (continuousOn_intervalIntegral_zero_one hMt_cont).intervalIntegrable_of_Icc S.hy.le
  have hsub_inner : ∀ y ∈ Set.uIcc S.y₀ S.y₁,
      (∫ t in (0 : ℝ)..1, (Ky t y - Mt t y)) =
        (∫ t in (0 : ℝ)..1, Ky t y) - (∫ t in (0 : ℝ)..1, Mt t y) := by
    intro y hy
    rw [Set.uIcc_of_le S.hy.le] at hy
    have hKy_t : IntervalIntegrable (fun t ↦ Ky t y) MeasureTheory.volume 0 1 :=
      (hKy_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, hy⟩).intervalIntegrable_of_Icc zero_le_one
    exact intervalIntegral.integral_sub hKy_t (hMt_slice_int y hy)
  rw [hLHS_sub, intervalIntegral.integral_congr hsub_inner,
    intervalIntegral.integral_sub hKy_y_int hMt_y_int, hKy_int_outer, hMt_int_outer]

/-- Planar divergence theorem over a curvilinear horizontal strip `S`. -/
lemma stripInt_div {S : CurvedHStrip} {F₁ F₂ : ℝ² → ℝ}
    (hF₁_diff : ∀ p, S.mem p → DifferentiableAt ℝ F₁ p)
    (hF₁x_cont : ContinuousOn (partialX F₁) { p | S.mem p })
    (hF₂_diff : ∀ p, S.mem p → DifferentiableAt ℝ F₂ p)
    (hF₂_cont : ContinuousOn F₂ { p | S.mem p })
    (hF₂x_cont : ContinuousOn (partialX F₂) { p | S.mem p })
    (hF₂y_cont : ContinuousOn (partialY F₂) { p | S.mem p }) :
    stripInt S (fun p ↦ partialX F₁ p + partialY F₂ p) =
      (∫ x in S.α S.y₁..S.β S.y₁, F₂ (pt x S.y₁)) -
        (∫ x in S.α S.y₀..S.β S.y₀, F₂ (pt x S.y₀)) +
        ∫ y in S.y₀..S.y₁,
          ((F₁ (pt (S.β y) y) - F₂ (pt (S.β y) y) * deriv S.β y) -
            (F₁ (pt (S.α y) y) - F₂ (pt (S.α y) y) * deriv S.α y)) := by
  have hF₁_cont : ContinuousOn F₁ { p | S.mem p } := fun p hp ↦
    (hF₁_diff p hp).continuousAt.continuousWithinAt
  have hβ_int : IntervalIntegrable (fun y ↦ F₁ (pt (S.β y) y)) MeasureTheory.volume S.y₀ S.y₁ :=
    (hF₁_cont.comp (continuous_pt.comp_continuousOn
      (S.continuousOn_β.prodMk continuousOn_id)) fun y hy ↦
        S.mem_pt_of_mem hy ⟨S.hαβ y hy, le_rfl⟩).intervalIntegrable_of_Icc S.hy.le
  have hα_int : IntervalIntegrable (fun y ↦ F₁ (pt (S.α y) y)) MeasureTheory.volume S.y₀ S.y₁ :=
    (hF₁_cont.comp (continuous_pt.comp_continuousOn
      (S.continuousOn_α.prodMk continuousOn_id)) fun y hy ↦
        S.mem_pt_of_mem hy ⟨le_rfl, S.hαβ y hy⟩).intervalIntegrable_of_Icc S.hy.le
  have hβd_int : IntervalIntegrable (fun y ↦ F₂ (pt (S.β y) y) * deriv S.β y)
      MeasureTheory.volume S.y₀ S.y₁ :=
    ((hF₂_cont.comp (continuous_pt.comp_continuousOn
      (S.continuousOn_β.prodMk continuousOn_id)) fun y hy ↦
        S.mem_pt_of_mem hy ⟨S.hαβ y hy, le_rfl⟩).mul S.hβ'_cont).intervalIntegrable_of_Icc
      S.hy.le
  have hαd_int : IntervalIntegrable (fun y ↦ F₂ (pt (S.α y) y) * deriv S.α y)
      MeasureTheory.volume S.y₀ S.y₁ :=
    ((hF₂_cont.comp (continuous_pt.comp_continuousOn
      (S.continuousOn_α.prodMk continuousOn_id)) fun y hy ↦
        S.mem_pt_of_mem hy ⟨le_rfl, S.hαβ y hy⟩).mul S.hα'_cont).intervalIntegrable_of_Icc
      S.hy.le
  rw [stripInt_add hF₁x_cont hF₂y_cont, stripInt_partialX hF₁_diff hF₁x_cont,
    stripInt_partialY hF₂_diff hF₂_cont hF₂x_cont hF₂y_cont]
  have hsub := intervalIntegral.integral_sub (hβ_int.sub hα_int) (hβd_int.sub hαd_int)
  have heq : (fun y ↦ (F₁ (pt (S.β y) y) - F₁ (pt (S.α y) y)) -
      (F₂ (pt (S.β y) y) * deriv S.β y - F₂ (pt (S.α y) y) * deriv S.α y)) =
      fun y ↦ (F₁ (pt (S.β y) y) - F₂ (pt (S.β y) y) * deriv S.β y) -
        (F₁ (pt (S.α y) y) - F₂ (pt (S.α y) y) * deriv S.α y) := by
    funext y; ring
  rw [heq] at hsub
  linarith

/-! ### Strip Interior, Closure, Periodic Tilings, and Piecewise-`C²` Predicates -/

lemma CurvedHStrip.interior_subset {S : CurvedHStrip} {p : ℝ²} (hp : S.interior p) : S.mem p :=
  ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩

lemma CurvedHStrip.isOpen_interior (S : CurvedHStrip) : IsOpen { p | S.interior p } := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hIoo : Set.Ioo S.y₀ S.y₁ ∈ 𝓝 (p 1) := isOpen_Ioo.mem_nhds hp.1
  have hα_at : ContinuousAt S.α (p 1) :=
    (S.continuousOn_α.mono Set.Ioo_subset_Icc_self).continuousAt hIoo
  have hβ_at : ContinuousAt S.β (p 1) :=
    (S.continuousOn_β.mono Set.Ioo_subset_Icc_self).continuousAt hIoo
  have hp0 : Continuous (fun q : ℝ² ↦ q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hp1 : Continuous (fun q : ℝ² ↦ q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have h1 : ∀ᶠ q : ℝ² in 𝓝 p, S.y₀ < q 1 :=
    (isOpen_Ioi.preimage hp1).mem_nhds hp.1.1
  have h2 : ∀ᶠ q : ℝ² in 𝓝 p, q 1 < S.y₁ :=
    (isOpen_Iio.preimage hp1).mem_nhds hp.1.2
  have h3 : ∀ᶠ q : ℝ² in 𝓝 p, 0 < q 0 - S.α (q 1) :=
    (hp0.continuousAt.sub
      (ContinuousAt.comp (f := fun q : ℝ² ↦ q 1) hα_at hp1.continuousAt)).eventually
      (isOpen_Ioi.mem_nhds (sub_pos.mpr hp.2.1))
  have h4 : ∀ᶠ q : ℝ² in 𝓝 p, 0 < S.β (q 1) - q 0 :=
    ((ContinuousAt.comp (f := fun q : ℝ² ↦ q 1) hβ_at hp1.continuousAt).sub
      hp0.continuousAt).eventually
      (isOpen_Ioi.mem_nhds (sub_pos.mpr hp.2.2))
  filter_upwards [h1, h2, h3, h4] with q hq1 hq2 hq3 hq4
  exact ⟨⟨hq1, hq2⟩, ⟨sub_pos.mp hq3, sub_pos.mp hq4⟩⟩

lemma CurvedHStrip.closure_interior (S : CurvedHStrip) :
    { p | S.mem p } ⊆ closure { p | S.interior p } := by
  intro p hp
  rw [mem_closure_iff_seq_limit]
  let ym : ℝ := (S.y₀ + S.y₁) / 2
  let ySeq : ℕ → ℝ := fun n ↦ p 1 + (ym - p 1) / (n + 2 : ℝ)
  let t : ℝ := if S.α (p 1) = S.β (p 1) then 1 / 2 else
    (p 0 - S.α (p 1)) / (S.β (p 1) - S.α (p 1))
  let tSeq : ℕ → ℝ := fun n ↦ t + (1 / 2 - t) / (n + 2 : ℝ)
  let pSeq : ℕ → ℝ² := fun n ↦ pt (S.α (ySeq n) + (S.β (ySeq n) - S.α (ySeq n)) * tSeq n) (ySeq n)
  have hym : ym ∈ Set.Ioo S.y₀ S.y₁ := by
    dsimp only [ym]
    exact ⟨by linarith [S.hy], by linarith [S.hy]⟩
  have hySeq_mem : ∀ n : ℕ, ySeq n ∈ Set.Ioo S.y₀ S.y₁ := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hdiv_pos : (0 : ℝ) < 1 / (n + 2 : ℝ) := one_div_pos.mpr hn_pos
    have hdiv_lt : (1 : ℝ) / (n + 2 : ℝ) < 1 := by
      rw [div_lt_one hn_pos]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hy0 := hp.1.1
    have hy1 := hp.1.2
    have heq : ySeq n = (1 - 1 / (n + 2 : ℝ)) * p 1 + (1 / (n + 2 : ℝ)) * ym := by
      dsimp only [ySeq]; ring
    rw [heq]
    constructor <;> nlinarith [hym.1, hym.2]
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hEq : S.α (p 1) = S.β (p 1)
    · simp only [t, hEq, ↓reduceIte, Set.mem_Icc]; norm_num
    · have hlt : S.α (p 1) < S.β (p 1) := lt_of_le_of_ne (S.hαβ (p 1) hp.1) hEq
      have hdiff : 0 < S.β (p 1) - S.α (p 1) := sub_pos.mpr hlt
      simp only [t, hEq, ↓reduceIte, Set.mem_Icc]
      exact ⟨div_nonneg (sub_nonneg.mpr hp.2.1) hdiff.le,
        (div_le_one hdiff).mpr (by linarith [hp.2.2])⟩
  have htSeq_mem : ∀ n : ℕ, tSeq n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hdiv_pos : (0 : ℝ) < 1 / (n + 2 : ℝ) := one_div_pos.mpr hn_pos
    have hdiv_lt : (1 : ℝ) / (n + 2 : ℝ) < 1 := by
      rw [div_lt_one hn_pos]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have h : tSeq n = (1 - 1 / (n + 2 : ℝ)) * t + (1 / (n + 2 : ℝ)) * (1 / 2) := by
      dsimp only [tSeq]; ring
    rw [h]
    constructor <;> nlinarith [ht_mem.1, ht_mem.2]
  refine ⟨pSeq, fun n ↦ ?_, ?_⟩
  · have hy_n := hySeq_mem n
    have ht_n := htSeq_mem n
    have hlt := S.hαβ_lt (ySeq n) hy_n
    refine ⟨by simpa [pSeq] using hy_n, ?_⟩
    simp only [pSeq, pt_apply_zero, pt_apply_one, Set.mem_Ioo]
    constructor <;> nlinarith [ht_n.1, ht_n.2]
  · have hnat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hy_lim : Filter.Tendsto ySeq Filter.atTop (𝓝 (p 1)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hnat)
    have ht_lim : Filter.Tendsto tSeq Filter.atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hnat)
    have hy_within : Filter.Tendsto ySeq Filter.atTop (𝓝[Set.Icc S.y₀ S.y₁] (p 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ySeq hy_lim
        (Filter.Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hySeq_mem n))
    have hα_lim : Filter.Tendsto (fun n ↦ S.α (ySeq n)) Filter.atTop (𝓝 (S.α (p 1))) :=
      (S.continuousOn_α.continuousWithinAt hp.1).tendsto.comp hy_within
    have hβ_lim : Filter.Tendsto (fun n ↦ S.β (ySeq n)) Filter.atTop (𝓝 (S.β (p 1))) :=
      (S.continuousOn_β.continuousWithinAt hp.1).tendsto.comp hy_within
    have hx_val : S.α (p 1) + (S.β (p 1) - S.α (p 1)) * t = p 0 := by
      by_cases hEq : S.α (p 1) = S.β (p 1)
      · have hp0 : p 0 = S.α (p 1) := le_antisymm (by linarith [hp.2.2]) hp.2.1
        simp [t, hEq, hp0]
      · have hsub : S.β (p 1) - S.α (p 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
        simp only [t, hEq, ↓reduceIte]
        field_simp [hsub]
        ring
    have hx_lim : Filter.Tendsto
        (fun n ↦ S.α (ySeq n) + (S.β (ySeq n) - S.α (ySeq n)) * tSeq n)
        Filter.atTop (𝓝 (p 0)) := by
      simpa [hx_val] using hα_lim.add ((hβ_lim.sub hα_lim).mul ht_lim)
    rw [show p = pt (p 0) (p 1) from (pt_eta p).symm]
    have hpair : Filter.Tendsto
        (fun n ↦ (S.α (ySeq n) + (S.β (ySeq n) - S.α (ySeq n)) * tSeq n, ySeq n))
        Filter.atTop (𝓝 (p 0, p 1)) := by
      rw [nhds_prod_eq]
      exact hx_lim.prodMk hy_lim
    exact (continuous_pt.continuousAt (x := (p 0, p 1))).tendsto.comp hpair

/-- A doubly periodic curvilinear row-slab tiling of `ℝ²` with positive periods `(L₁, L₂)`:
`rows ≥ 1` horizontal slabs `0 = y₀ < y₁ < ... < y_R = L₂`, each partitioned horizontally
between `C¹` crease curves `η j 0 ≤ ... ≤ η j (N j) = η j 0 + L₁` with nondegenerate interiors
`η j i < η j (i + 1)` on `(y_j, y_{j+1})`. -/
structure PeriodicTiling (L₁ L₂ : ℝ) where
  /-- Positive horizontal period. -/
  hL₁ : 0 < L₁
  /-- Positive vertical period. -/
  hL₂ : 0 < L₂
  /-- Number of horizontal rows in one period `[0, L₂]`. -/
  rows : ℕ
  /-- At least one row. -/
  hrows : 0 < rows
  /-- Row vertical partition breakpoints `0 = y 0 < ... < y rows = L₂`. -/
  y : Fin (rows + 1) → ℝ
  /-- Lower vertical period endpoint. -/
  hy₀ : y 0 = 0
  /-- Upper vertical period endpoint. -/
  hyR : y ⟨rows, Nat.lt_succ_self rows⟩ = L₂
  /-- Strict monotonicity of row breakpoints. -/
  hy_strict : StrictMono y
  /-- Number of curvilinear columns in row `j`. -/
  cols : Fin rows → ℕ
  /-- At least one column per row. -/
  hcols : ∀ j, 0 < cols j
  /-- Column crease curves `x = η j i y` in row `j`. -/
  η : (j : Fin rows) → Fin (cols j + 1) → ℝ → ℝ
  /-- Each crease curve is differentiable on `[y j, y (j + 1)]`. -/
  hη_diff : ∀ j i t, t ∈ Set.Icc (y j.castSucc) (y j.succ) → DifferentiableAt ℝ (η j i) t
  /-- Derivative of each crease curve is continuous on `[y j, y (j + 1)]`. -/
  hη'_cont : ∀ j i, ContinuousOn (deriv (η j i)) (Set.Icc (y j.castSucc) (y j.succ))
  /-- Periodicity of right vs. left row boundary curves: `η j (cols j) t = η j 0 t + L₁`. -/
  hη_period : ∀ j t, η j ⟨cols j, Nat.lt_succ_self (cols j)⟩ t = η j 0 t + L₁
  /-- Non-crossing of adjacent crease curves across `[y j, y (j + 1)]`. -/
  hη_le : ∀ j (i : Fin (cols j)) t,
    t ∈ Set.Icc (y j.castSucc) (y j.succ) → η j i.castSucc t ≤ η j i.succ t
  /-- Strict separation of adjacent crease curves on `(y j, y (j + 1))`. -/
  hη_lt : ∀ j (i : Fin (cols j)) t,
    t ∈ Set.Ioo (y j.castSucc) (y j.succ) → η j i.castSucc t < η j i.succ t

attribute [nolint defsWithUnderscore]
  PeriodicTiling.rows PeriodicTiling.y PeriodicTiling.cols PeriodicTiling.η

/-- The `(j, i)`-th fundamental strip of a periodic curvilinear tiling `T`. -/
@[nolint defsWithUnderscore]
def PeriodicTiling.strip {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (i : Fin (T.cols j)) : CurvedHStrip where
  y₀ := T.y j.castSucc
  y₁ := T.y j.succ
  α := T.η j i.castSucc
  β := T.η j i.succ
  hy := T.hy_strict (show j.castSucc < j.succ from Nat.lt_succ_self j)
  hα_diff := fun t ht ↦ T.hη_diff j i.castSucc t ht
  hβ_diff := fun t ht ↦ T.hη_diff j i.succ t ht
  hα'_cont := T.hη'_cont j i.castSucc
  hβ'_cont := T.hη'_cont j i.succ
  hαβ := fun t ht ↦ T.hη_le j i t ht
  hαβ_lt := fun t ht ↦ T.hη_lt j i t ht

/-- Lattice translate of `T.strip j i` by `(n₁ * L₁, n₂ * L₂)`. -/
@[nolint defsWithUnderscore]
def PeriodicTiling.shiftedStrip {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) : CurvedHStrip :=
  (T.strip j i).translate ((n₁ : ℝ) * L₁) ((n₂ : ℝ) * L₂)

theorem CurvedHStrip.mem_iff (S : CurvedHStrip) (p : ℝ²) :
    S.mem p ↔ p 1 ∈ Set.Icc S.y₀ S.y₁ ∧ p 0 ∈ Set.Icc (S.α (p 1)) (S.β (p 1)) := by rfl

theorem PeriodicTiling.strip_def {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (i : Fin (T.cols j)) :
    (T.strip j i).y₀ = T.y j.castSucc ∧ (T.strip j i).y₁ = T.y j.succ ∧
      (T.strip j i).α = T.η j i.castSucc ∧ (T.strip j i).β = T.η j i.succ :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem PeriodicTiling.shiftedStrip_def {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) :
    T.shiftedStrip j i n₁ n₂ = (T.strip j i).translate ((n₁ : ℝ) * L₁) ((n₂ : ℝ) * L₂) := by
  rfl

lemma exists_fin_mem_Icc_of_mono (N : ℕ) (hN : 0 < N) (a : Fin (N + 1) → ℝ)
    (hmono : ∀ i : Fin N, a i.castSucc ≤ a i.succ) {x : ℝ}
    (hx0 : a 0 ≤ x) (hxN : x ≤ a ⟨N, Nat.lt_succ_self N⟩) :
    ∃ i : Fin N, x ∈ Set.Icc (a i.castSucc) (a i.succ) := by
  induction N with
  | zero => exact (Nat.lt_irrefl 0 hN).elim
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      exact ⟨0, hx0, hxN⟩
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      let iLast : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      let a' : Fin (m + 1) → ℝ := fun k ↦ a k.castSucc
      by_cases hx_mid : x ≤ a' ⟨m, Nat.lt_succ_self m⟩
      · obtain ⟨i, hi⟩ := ih hm_pos a' (fun k ↦ hmono k.castSucc) hx0 hx_mid
        exact ⟨i.castSucc, hi⟩
      · exact ⟨iLast, (not_le.mp hx_mid).le, hxN⟩

/-- Lattice translates of the tiles of `T` cover `ℝ²`. -/
lemma PeriodicTiling.covers {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂) (p : ℝ²) :
    ∃ j i n₁ n₂, (T.shiftedStrip j i n₁ n₂).mem p := by
  let n₂ : ℤ := Int.floor (p 1 / L₂)
  let y' : ℝ := p 1 - (n₂ : ℝ) * L₂
  have hy'_ge : 0 ≤ y' := by
    have hfl : (n₂ : ℝ) ≤ p 1 / L₂ := Int.floor_le _
    dsimp only [y']; nlinarith [(le_div_iff₀ T.hL₂).mp hfl]
  have hy'_le : y' ≤ L₂ := by
    have hfl : p 1 / L₂ < (n₂ : ℝ) + 1 := Int.lt_floor_add_one _
    dsimp only [y']; nlinarith [(div_lt_iff₀ T.hL₂).mp hfl]
  obtain ⟨j, hj⟩ := exists_fin_mem_Icc_of_mono T.rows T.hrows T.y
    (fun k ↦ (T.hy_strict (show k.castSucc < k.succ from Nat.lt_succ_self k)).le)
    (x := y') (by rw [T.hy₀]; exact hy'_ge) (by rw [T.hyR]; exact hy'_le)
  let n₁ : ℤ := Int.floor ((p 0 - T.η j 0 y') / L₁)
  let x' : ℝ := p 0 - (n₁ : ℝ) * L₁
  have hx'_ge : T.η j 0 y' ≤ x' := by
    have hfl : (n₁ : ℝ) ≤ (p 0 - T.η j 0 y') / L₁ := Int.floor_le _
    dsimp only [x']; nlinarith [(le_div_iff₀ T.hL₁).mp hfl]
  have hx'_le : x' ≤ T.η j ⟨T.cols j, Nat.lt_succ_self (T.cols j)⟩ y' := by
    rw [T.hη_period j y']
    have hfl : (p 0 - T.η j 0 y') / L₁ < (n₁ : ℝ) + 1 := Int.lt_floor_add_one _
    dsimp only [x']; nlinarith [(div_lt_iff₀ T.hL₁).mp hfl]
  obtain ⟨i, hi⟩ := exists_fin_mem_Icc_of_mono (T.cols j) (T.hcols j) (fun k ↦ T.η j k y')
    (fun k ↦ T.hη_le j k y' hj) (x := x') hx'_ge hx'_le
  refine ⟨j, i, n₁, n₂, ?_⟩
  rw [PeriodicTiling.shiftedStrip, CurvedHStrip.mem_translate]
  dsimp only [PeriodicTiling.strip, CurvedHStrip.mem, Set.mem_Icc]
  rw [pt_apply_zero, pt_apply_one]
  exact ⟨hj, hi⟩

/-- The trivial single-rectangle periodic tiling of `[0, L₁] × [0, L₂]`. -/
@[nolint defsWithUnderscore]
def periodicTilingTrivial {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    PeriodicTiling L₁ L₂ where
  hL₁ := hL₁
  hL₂ := hL₂
  rows := 1
  hrows := Nat.one_pos
  y := fun k ↦ (k : ℝ) * L₂
  hy₀ := by simp
  hyR := by simp
  hy_strict := fun a b hab ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) hL₂
  cols := fun _ ↦ 1
  hcols := fun _ ↦ Nat.one_pos
  η := fun _ i _ ↦ (i : ℝ) * L₁
  hη_diff := fun _ _ _ _ ↦ differentiableAt_const _
  hη'_cont := fun _ _ ↦ by
    simpa [deriv_const'] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) _)
  hη_period := fun _ _ ↦ by simp
  hη_le := fun _ i _ _ ↦ by fin_cases i; simp [hL₁.le]
  hη_lt := fun _ i _ _ ↦ by fin_cases i; simp [hL₁]

/-- A function `f : ℝ² → ℝ` is a piecewise-`C²` `(L₁, L₂)`-doubly periodic surface over `T` if
`f` is continuous and doubly periodic on `ℝ²`, and on every tile of `T` (equivalently every
translated strip) `f` agrees with a `C²` local extension on an open neighborhood of the tile. -/
@[nolint defsWithUnderscore]
def IsPiecewiseC2Surface {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂) (f : ℝ² → ℝ) : Prop :=
  Continuous f ∧ IsDoublyPeriodic L₁ L₂ f ∧
    ∀ j i (n₁ n₂ : ℤ), ∃ (U : Set ℝ²) (fLoc : ℝ² → ℝ),
      IsOpen U ∧ { p | (T.shiftedStrip j i n₁ n₂).mem p } ⊆ U ∧
        ContDiffOn ℝ 2 fLoc U ∧ ∀ p, (T.shiftedStrip j i n₁ n₂).mem p → f p = fLoc p

/-- On a piecewise-`C²` surface `f` over `T`, a displacement field `dx : ℝ² → ℝ³` is a
piecewise-`C²` infinitesimal isometric deflection if `dx` is continuous globally and, on every
translated strip of `T`, `(f, dx)` agree with `C²` local extensions `(fLoc, dxLoc)` whose
infinitesimal strains vanish on the strip. -/
@[nolint defsWithUnderscore]
def IsPiecewiseC2Isometric {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) : Prop :=
  Continuous dx ∧
    ∀ j i (n₁ n₂ : ℤ), ∃ (U : Set ℝ²) (fLoc : ℝ² → ℝ) (dxLoc : ℝ² → ℝ³),
      IsOpen U ∧ { p | (T.shiftedStrip j i n₁ n₂).mem p } ⊆ U ∧
        ContDiffOn ℝ 2 fLoc U ∧ ContDiffOn ℝ 2 dxLoc U ∧
        (∀ p, (T.shiftedStrip j i n₁ n₂).mem p → f p = fLoc p ∧ dx p = dxLoc p) ∧
        (∀ p, (T.shiftedStrip j i n₁ n₂).mem p →
          infStrain11 fLoc dxLoc p = 0 ∧ infStrain22 fLoc dxLoc p = 0 ∧
            infStrain12 fLoc dxLoc p = 0)

/-- Piecewise-`C²` effective membrane mode on a periodic tiling `T`. -/
@[nolint defsWithUnderscore]
def IsPiecewiseC2MembraneMode {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) : Prop :=
  IsPiecewiseC2Isometric T f dx ∧ IsDoublyPeriodic L₁ L₂ (dispW dx) ∧
    (effectiveStrain11 f dx L₁ ≠ 0 ∨ effectiveStrain22 f dx L₂ ≠ 0 ∨
      effectiveStrain12 f dx L₁ L₂ ≠ 0)

/-- Piecewise-`C²` effective flexure mode on a periodic tiling `T`. -/
@[nolint defsWithUnderscore]
def IsPiecewiseC2FlexureMode {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (χ₁₁ χ₂₂ χ₁₂ : ℝ) : Prop :=
  IsPiecewiseC2Isometric T f dx ∧ HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂ ∧
    (χ₁₁ ≠ 0 ∨ χ₂₂ ≠ 0 ∨ χ₁₂ ≠ 0)

theorem isPiecewiseC2Surface_iff {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂) (f : ℝ² → ℝ) :
    IsPiecewiseC2Surface T f ↔
      Continuous f ∧ IsDoublyPeriodic L₁ L₂ f ∧
        ∀ j i (n₁ n₂ : ℤ), ∃ (U : Set ℝ²) (fLoc : ℝ² → ℝ),
          IsOpen U ∧ { p | (T.shiftedStrip j i n₁ n₂).mem p } ⊆ U ∧
            ContDiffOn ℝ 2 fLoc U ∧ ∀ p, (T.shiftedStrip j i n₁ n₂).mem p → f p = fLoc p := by
  rfl

theorem isPiecewiseC2Isometric_iff {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) :
    IsPiecewiseC2Isometric T f dx ↔
      Continuous dx ∧
        ∀ j i (n₁ n₂ : ℤ), ∃ (U : Set ℝ²) (fLoc : ℝ² → ℝ) (dxLoc : ℝ² → ℝ³),
          IsOpen U ∧ { p | (T.shiftedStrip j i n₁ n₂).mem p } ⊆ U ∧
            ContDiffOn ℝ 2 fLoc U ∧ ContDiffOn ℝ 2 dxLoc U ∧
            (∀ p, (T.shiftedStrip j i n₁ n₂).mem p → f p = fLoc p ∧ dx p = dxLoc p) ∧
            (∀ p, (T.shiftedStrip j i n₁ n₂).mem p →
              infStrain11 fLoc dxLoc p = 0 ∧ infStrain22 fLoc dxLoc p = 0 ∧
                infStrain12 fLoc dxLoc p = 0) := by
  rfl

theorem isPiecewiseC2MembraneMode_iff {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) :
    IsPiecewiseC2MembraneMode T f dx ↔
      IsPiecewiseC2Isometric T f dx ∧ IsDoublyPeriodic L₁ L₂ (dispW dx) ∧
        (effectiveStrain11 f dx L₁ ≠ 0 ∨ effectiveStrain22 f dx L₂ ≠ 0 ∨
          effectiveStrain12 f dx L₁ L₂ ≠ 0) := by
  rfl

theorem isPiecewiseC2FlexureMode_iff {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (χ₁₁ χ₂₂ χ₁₂ : ℝ) :
    IsPiecewiseC2FlexureMode T f dx χ₁₁ χ₂₂ χ₁₂ ↔
      IsPiecewiseC2Isometric T f dx ∧ HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂ ∧
        (χ₁₁ ≠ 0 ∨ χ₂₂ ≠ 0 ∨ χ₁₂ ≠ 0) := by
  rfl

lemma isPiecewiseC2Surface_of_contDiff {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} (hf : ContDiff ℝ 2 f) (hper : IsDoublyPeriodic L₁ L₂ f) :
    IsPiecewiseC2Surface T f :=
  ⟨hf.continuous, hper, fun _ _ _ _ ↦
    ⟨Set.univ, f, isOpen_univ, Set.subset_univ _, hf.contDiffOn, fun _ _ ↦ rfl⟩⟩

lemma isPiecewiseC2Isometric_of_contDiff {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} (hf : ContDiff ℝ 2 f) (hdx : ContDiff ℝ 2 dx)
    (hiso : IsIsometricDeflection f dx) :
    IsPiecewiseC2Isometric T f dx :=
  ⟨hdx.continuous, fun _ _ _ _ ↦
    ⟨Set.univ, f, dx, isOpen_univ, Set.subset_univ _, hf.contDiffOn, hdx.contDiffOn,
      fun _ _ ↦ ⟨rfl, rfl⟩, fun p _ ↦ (isIsometricDeflection_iff f dx).mp hiso p⟩⟩

/-! ### Strip-Local Calculus and Constancy Helpers -/

lemma partialX_eq_of_eventuallyEq {g₁ g₂ : ℝ² → ℝ} {p : ℝ²}
    (h : g₁ =ᶠ[𝓝 p] g₂) : partialX g₁ p = partialX g₂ p := by
  rw [partialX_def, partialX_def, h.fderiv_eq]

lemma partialY_eq_of_eventuallyEq {g₁ g₂ : ℝ² → ℝ} {p : ℝ²}
    (h : g₁ =ᶠ[𝓝 p] g₂) : partialY g₁ p = partialY g₂ p := by
  rw [partialY_def, partialY_def, h.fderiv_eq]

lemma eq_of_continuousAt_of_interior {S : CurvedHStrip} {g₁ g₂ : ℝ² → ℝ}
    {p : ℝ²} (hp : S.mem p) (h1 : ContinuousAt g₁ p) (h2 : ContinuousAt g₂ p)
    (heq : ∀ q, S.interior q → g₁ q = g₂ q) : g₁ p = g₂ p := by
  by_contra hne
  have hnhds : ∀ᶠ q in 𝓝 p, g₁ q - g₂ q ≠ 0 := (h1.sub h2).eventually_ne (sub_ne_zero.mpr hne)
  obtain ⟨q, hq_ne, hq_int⟩ := mem_closure_iff_nhds.mp (S.closure_interior hp) _ hnhds
  exact hq_ne (sub_eq_zero.mpr (heq q hq_int))

lemma contDiffAt_partialX {g : ℝ² → ℝ} {m n : ℕ} {p : ℝ²}
    (hg : ContDiffAt ℝ n g p) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (partialX g) p := by
  rw [show partialX g = fun q ↦ fderiv ℝ g q e0 from
    funext fun q ↦ by rw [partialX_def, ← e0_def]]
  exact (hg.fderiv_right (by exact_mod_cast hmn)).clm_apply contDiffAt_const

lemma contDiffAt_partialY {g : ℝ² → ℝ} {m n : ℕ} {p : ℝ²}
    (hg : ContDiffAt ℝ n g p) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (partialY g) p := by
  rw [show partialY g = fun q ↦ fderiv ℝ g q e1 from
    funext fun q ↦ by rw [partialY_def, ← e1_def]]
  exact (hg.fderiv_right (by exact_mod_cast hmn)).clm_apply contDiffAt_const

lemma contDiffAt_dispU {dx : ℝ² → ℝ³} {k : ℕ} {p : ℝ²}
    (hdx : ContDiffAt ℝ k dx p) : ContDiffAt ℝ k (dispU dx) p := by
  rw [show dispU dx = fun q ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) (dx q) from
    funext fun q ↦ dispU_def dx q]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.comp p hdx

lemma contDiffAt_dispV {dx : ℝ² → ℝ³} {k : ℕ} {p : ℝ²}
    (hdx : ContDiffAt ℝ k dx p) : ContDiffAt ℝ k (dispV dx) p := by
  rw [show dispV dx = fun q ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) (dx q) from
    funext fun q ↦ dispV_def dx q]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp p hdx

lemma contDiffAt_dispW {dx : ℝ² → ℝ³} {k : ℕ} {p : ℝ²}
    (hdx : ContDiffAt ℝ k dx p) : ContDiffAt ℝ k (dispW dx) p := by
  rw [show dispW dx = fun q ↦ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (dx q) from
    funext fun q ↦ dispW_def dx q]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp p hdx

lemma partialX_mul_at {a b : ℝ² → ℝ} {p : ℝ²}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    partialX (fun q ↦ a q * b q) p = partialX a p * b p + a p * partialX b p := by
  rw [show (fun q ↦ a q * b q) = a * b from rfl]
  rw [partialX_def, partialX_def, partialX_def]
  have h := (ha.hasFDerivAt.mul hb.hasFDerivAt).fderiv
  rw [h, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

lemma partialY_mul_at {a b : ℝ² → ℝ} {p : ℝ²}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    partialY (fun q ↦ a q * b q) p = partialY a p * b p + a p * partialY b p := by
  rw [show (fun q ↦ a q * b q) = a * b from rfl]
  rw [partialY_def, partialY_def, partialY_def]
  have h := (ha.hasFDerivAt.mul hb.hasFDerivAt).fderiv
  rw [h, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

lemma eq_partials_of_eq_on_strip {S : CurvedHStrip} {U₁ U₂ : Set ℝ²}
    {g₁ g₂ : ℝ² → ℝ}
    (hU₁ : IsOpen U₁) (hSU₁ : { p | S.mem p } ⊆ U₁) (hg₁ : ContDiffOn ℝ 2 g₁ U₁)
    (hU₂ : IsOpen U₂) (hSU₂ : { p | S.mem p } ⊆ U₂) (hg₂ : ContDiffOn ℝ 2 g₂ U₂)
    (heq : ∀ p, S.mem p → g₁ p = g₂ p) {p : ℝ²} (hp : S.mem p) :
    partialX g₁ p = partialX g₂ p ∧ partialY g₁ p = partialY g₂ p ∧
      partialXX g₁ p = partialXX g₂ p ∧ partialXY g₁ p = partialXY g₂ p ∧
      partialYY g₁ p = partialYY g₂ p := by
  have hf1 := hg₁.contDiffAt (hU₁.mem_nhds (hSU₁ hp))
  have hf2 := hg₂.contDiffAt (hU₂.mem_nhds (hSU₂ hp))
  have h_int (k : (ℝ² → ℝ) → ℝ² → ℝ) (hc1 : ContinuousAt (k g₁) p) (hc2 : ContinuousAt (k g₂) p)
      (hloc : ∀ q, S.interior q → k g₁ q = k g₂ q) : k g₁ p = k g₂ p :=
    eq_of_continuousAt_of_interior hp hc1 hc2 hloc
  have hX_int : ∀ q, S.interior q → partialX g₁ q = partialX g₂ q := fun q hq ↦
    partialX_eq_of_eventuallyEq (by
      filter_upwards [S.isOpen_interior.mem_nhds hq] with r hr
      exact heq r (S.interior_subset hr))
  have hY_int : ∀ q, S.interior q → partialY g₁ q = partialY g₂ q := fun q hq ↦
    partialY_eq_of_eventuallyEq (by
      filter_upwards [S.isOpen_interior.mem_nhds hq] with r hr
      exact heq r (S.interior_subset hr))
  have hX : partialX g₁ p = partialX g₂ p :=
    h_int partialX (contDiffAt_partialX (m := 1) (n := 2) hf1 (by norm_num)).continuousAt
      (contDiffAt_partialX (m := 1) (n := 2) hf2 (by norm_num)).continuousAt hX_int
  have hY : partialY g₁ p = partialY g₂ p :=
    h_int partialY (contDiffAt_partialY (m := 1) (n := 2) hf1 (by norm_num)).continuousAt
      (contDiffAt_partialY (m := 1) (n := 2) hf2 (by norm_num)).continuousAt hY_int
  have hXX : partialXX g₁ p = partialXX g₂ p := by
    have hc1 : ContinuousAt (partialXX g₁) p := by
      rw [show partialXX g₁ = partialX (partialX g₁) from funext (partialXX_def g₁)]
      exact (contDiffAt_partialX (m := 0) (n := 1)
        (contDiffAt_partialX (m := 1) (n := 2) hf1 (by norm_num)) le_rfl).continuousAt
    have hc2 : ContinuousAt (partialXX g₂) p := by
      rw [show partialXX g₂ = partialX (partialX g₂) from funext (partialXX_def g₂)]
      exact (contDiffAt_partialX (m := 0) (n := 1)
        (contDiffAt_partialX (m := 1) (n := 2) hf2 (by norm_num)) le_rfl).continuousAt
    exact h_int partialXX hc1 hc2 fun q hq ↦ by
      rw [partialXX_def, partialXX_def]
      exact partialX_eq_of_eventuallyEq (by
        filter_upwards [S.isOpen_interior.mem_nhds hq] with r hr
        exact hX_int r hr)
  have hXY : partialXY g₁ p = partialXY g₂ p := by
    have hc1 : ContinuousAt (partialXY g₁) p := by
      rw [show partialXY g₁ = partialY (partialX g₁) from funext (partialXY_def g₁)]
      exact (contDiffAt_partialY (m := 0) (n := 1)
        (contDiffAt_partialX (m := 1) (n := 2) hf1 (by norm_num)) le_rfl).continuousAt
    have hc2 : ContinuousAt (partialXY g₂) p := by
      rw [show partialXY g₂ = partialY (partialX g₂) from funext (partialXY_def g₂)]
      exact (contDiffAt_partialY (m := 0) (n := 1)
        (contDiffAt_partialX (m := 1) (n := 2) hf2 (by norm_num)) le_rfl).continuousAt
    exact h_int partialXY hc1 hc2 fun q hq ↦ by
      rw [partialXY_def, partialXY_def]
      exact partialY_eq_of_eventuallyEq (by
        filter_upwards [S.isOpen_interior.mem_nhds hq] with r hr
        exact hX_int r hr)
  have hYY : partialYY g₁ p = partialYY g₂ p := by
    have hc1 : ContinuousAt (partialYY g₁) p := by
      rw [show partialYY g₁ = partialY (partialY g₁) from funext (partialYY_def g₁)]
      exact (contDiffAt_partialY (m := 0) (n := 1)
        (contDiffAt_partialY (m := 1) (n := 2) hf1 (by norm_num)) le_rfl).continuousAt
    have hc2 : ContinuousAt (partialYY g₂) p := by
      rw [show partialYY g₂ = partialY (partialY g₂) from funext (partialYY_def g₂)]
      exact (contDiffAt_partialY (m := 0) (n := 1)
        (contDiffAt_partialY (m := 1) (n := 2) hf2 (by norm_num)) le_rfl).continuousAt
    exact h_int partialYY hc1 hc2 fun q hq ↦ by
      rw [partialYY_def, partialYY_def]
      exact partialY_eq_of_eventuallyEq (by
        filter_upwards [S.isOpen_interior.mem_nhds hq] with r hr
        exact hY_int r hr)
  exact ⟨hX, hY, hXX, hXY, hYY⟩

lemma const_on_strip_of_partials_zero {S : CurvedHStrip} {U : Set ℝ²}
    {g : ℝ² → ℝ} (hU : IsOpen U) (hSU : { p | S.mem p } ⊆ U)
    (hg : DifferentiableOn ℝ g U)
    (hx0 : ∀ p, S.mem p → partialX g p = 0)
    (hy0 : ∀ p, S.mem p → partialY g p = 0) :
    ∀ p q, S.mem p → S.mem q → g p = g q := by
  have hconst_x (y : ℝ) (hy : y ∈ Set.Ioo S.y₀ S.y₁) (a b : ℝ)
      (ha : a ∈ Set.Ioo (S.α y) (S.β y)) (hb : b ∈ Set.Ioo (S.α y) (S.β y)) :
      g (pt a y) = g (pt b y) := by
    have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t ↦ g (pt t y)) 0 x := fun x hx ↦ by
      rw [Set.uIcc_eq_union] at hx
      have hx' : x ∈ Set.Ioo (S.α y) (S.β y) := hx.elim
        (fun h ↦ ⟨lt_of_lt_of_le ha.1 h.1, lt_of_le_of_lt h.2 hb.2⟩)
        (fun h ↦ ⟨lt_of_lt_of_le hb.1 h.1, lt_of_le_of_lt h.2 ha.2⟩)
      have hmem : S.mem (pt x y) := S.interior_subset ⟨by simpa using hy, by simpa using hx'⟩
      rw [← hx0 (pt x y) hmem]
      exact slice_pt_x_hasDerivAt_at (hg.differentiableAt (hU.mem_nhds (hSU hmem)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  let hmid : ℝ → ℝ := fun s ↦ (S.α s + S.β s) / 2
  have hmid_oo (s : ℝ) (hs : s ∈ Set.Ioo S.y₀ S.y₁) : hmid s ∈ Set.Ioo (S.α s) (S.β s) := by
    have hlt := S.hαβ_lt s hs
    dsimp only [hmid]
    exact ⟨by linarith, by linarith⟩
  have hconst_mid (y₁ y₂ : ℝ) (hy₁ : y₁ ∈ Set.Ioo S.y₀ S.y₁) (hy₂ : y₂ ∈ Set.Ioo S.y₀ S.y₁) :
      g (pt (hmid y₁) y₁) = g (pt (hmid y₂) y₂) := by
    have hderiv : ∀ s ∈ Set.uIcc y₁ y₂,
        HasDerivAt (fun t ↦ g (pt (hmid t) t)) 0 s := fun s hs ↦ by
      rw [Set.uIcc_eq_union] at hs
      have hs_oo : s ∈ Set.Ioo S.y₀ S.y₁ := hs.elim
        (fun h ↦ ⟨lt_of_lt_of_le hy₁.1 h.1, lt_of_le_of_lt h.2 hy₂.2⟩)
        (fun h ↦ ⟨lt_of_lt_of_le hy₂.1 h.1, lt_of_le_of_lt h.2 hy₁.2⟩)
      have hs_cc : s ∈ Set.Icc S.y₀ S.y₁ := Set.Ioo_subset_Icc_self hs_oo
      have hoo := hmid_oo s hs_oo
      have hmid_mem : S.mem (pt (hmid s) s) :=
        S.mem_pt_of_mem hs_cc ⟨hoo.1.le, hoo.2.le⟩
      have hαd := (S.hα_diff s hs_cc).hasDerivAt
      have hβd := (S.hβ_diff s hs_cc).hasDerivAt
      have hmdd : HasDerivAt hmid ((deriv S.α s + deriv S.β s) / 2) s := by
        change HasDerivAt (fun t ↦ (S.α t + S.β t) / 2) _ s
        exact (hαd.add hβd).div_const 2
      have hptd : HasDerivAt (fun t ↦ pt (hmid t) t)
          (((deriv S.α s + deriv S.β s) / 2) • e0 + (1 : ℝ) • e1) s := by
        have heq : (fun t ↦ pt (hmid t) t) = fun t ↦ hmid t • e0 + t • e1 :=
          funext fun t ↦ by ext i; fin_cases i <;> simp
        rw [heq]
        exact (hmdd.smul_const e0).fun_add ((hasDerivAt_id' s).smul_const e1)
      have hgd := (hg.differentiableAt (hU.mem_nhds (hSU hmid_mem))).hasFDerivAt.comp_hasDerivAt
        (f := fun t ↦ pt (hmid t) t) s hptd
      have hval : fderiv ℝ g (pt (hmid s) s)
          (((deriv S.α s + deriv S.β s) / 2) • e0 + (1 : ℝ) • e1) = 0 := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          e0_def, e1_def, ← partialX_def, ← partialY_def, hx0 _ hmid_mem, hy0 _ hmid_mem]
        ring
      rw [hval] at hgd
      exact hgd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  have hInt : ∀ p q, S.interior p → S.interior q → g p = g q := fun p q hp hq ↦ by
    calc g p = g (pt (p 0) (p 1)) := by rw [pt_eta]
      _ = g (pt (hmid (p 1)) (p 1)) :=
          hconst_x (p 1) hp.1 (p 0) (hmid (p 1)) hp.2 (hmid_oo (p 1) hp.1)
      _ = g (pt (hmid (q 1)) (q 1)) := hconst_mid (p 1) (q 1) hp.1 hq.1
      _ = g (pt (q 0) (q 1)) :=
          (hconst_x (q 1) hq.1 (q 0) (hmid (q 1)) hq.2 (hmid_oo (q 1) hq.1)).symm
      _ = g q := by rw [pt_eta]
  let ym : ℝ := (S.y₀ + S.y₁) / 2
  let pm : ℝ² := pt (hmid ym) ym
  have hym : ym ∈ Set.Ioo S.y₀ S.y₁ := by
    dsimp only [ym]
    exact ⟨by linarith [S.hy], by linarith [S.hy]⟩
  have hpm_int : S.interior pm := by
    have hoo := hmid_oo ym hym
    refine ⟨by simpa [pm] using hym, by simpa [pm] using hoo⟩
  have hconst_pm : ∀ p, S.mem p → g p = g pm := fun p hp ↦
    eq_of_continuousAt_of_interior hp
      ((hg.differentiableAt (hU.mem_nhds (hSU hp))).continuousAt) continuousAt_const
      fun r hr ↦ hInt r pm hr hpm_int
  intro p q hp hq
  rw [hconst_pm p hp, hconst_pm q hq]

end

end Papers.arxiv_2511_00223
