module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Set-valued metrics and generalized Hausdorff distances", arXiv:2503.10815
(2026-03-11), https://arxiv.org/abs/2503.10815. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2503_10815.IntegralHausdorff
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Double-Integral and Vector-Space Generalized Hausdorff Distances

Formalizes `Example DIntHausDist` and `Example MetVecSpDist` (including its footnote on $L^p$ and
max finite combinations of metrics) from Section 3.2 of Earnest Akofor, *Set-valued metrics and
generalized Hausdorff distances* (`arXiv:2503.10815`, `2026-03-11`).

## Main declarations

- `Metric.doubleIntHausdorffDist`, `Metric.doubleIntHausdorffDist_comm`,
  `Metric.doubleIntHausdorffDist_triangle`, `Metric.doubleIntHausdorffDist_pos_of_ne`: repaired
  $L^p(X \times Y^2, \nu \times \mu^2)$ double-integral Hausdorff distances (`1 ≤ p < ∞`) proved
  via Tonelli and Minkowski without the contradictory support condition `(i)` (`Example
  DIntHausDist`).
- `Metric.finLpSumDist`, `Metric.isMetricDist_finLpSumDist`, `Metric.finMaxDist`,
  `Metric.isMetricDist_finMaxDist`: finite $L^p$ and supremum combinations of metrics
  (`Example MetVecSpDist` footnote, `lines 584–587`).
- `weightedVecDoubleIntDist`, `weightedVecDoubleIntDist_comm`,
  `weightedVecDoubleIntDist_triangle`, `weightedVecDoubleIntDist_pos_of_ne`:
  weighted metric-vector-space double-integral Hausdorff distances (`[MetricSpace X]`,
  `[AddCommGroup X]`) with $(y, y')$-independent weights (`Example MetVecSpDist`).

## Source correspondence

- `SvMetricsGenHausDist.tex` (Section 3.2, lines 592–650):
  - `DIntHausDist`, `DIntHausEq1`, `DIntHausEq2`, `PracGHDistEq2`
    (`doubleIntHausdorffDist`, `doubleIntHausdorffDist_comm`,
    `doubleIntHausdorffDist_triangle`, `doubleIntHausdorffDist_pos_of_ne`)
  - `MetVecSpDist`, `PracGHDistEq3` (`finLpSumDist`, `finMaxDist`,
    `isMetricDist_finLpSumDist`, `isMetricDist_finMaxDist`,
    `weightedVecDoubleIntDist`, `weightedVecDoubleIntDist_comm`,
    `weightedVecDoubleIntDist_triangle`, `weightedVecDoubleIntDist_pos_of_ne`)
-/

public section

namespace Papers.arxiv_2503_10815

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### $L^p(X \times Y^2, \nu \times \mu)$-Integral Hausdorff Distance (`Example DIntHausDist`) -/

section DIntHausDistSection

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Y]

/-- $L^p(X \times Y^2, \nu \times \mu^2)$-integral Hausdorff distance (`Eq. (PracGHDistEq2)` in
`Example DIntHausDist`). -/
@[expose]
noncomputable def doubleIntHausdorffDist (ν : Measure X) (μ : Measure Y)
    (c : (Y → X) → (Y → X) → X → Y → Y → ℝ) (p : ℝ) (f g : Y → X) : ℝ :=
  ((∫⁻ z : X × Y × Y, ENNReal.ofReal |dist z.1 (f z.2.1) - dist z.1 (g z.2.2)| ^ p *
    ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))).toReal) ^ (1 / p)

/-- Definitional unfolding of `Metric.doubleIntHausdorffDist`. -/
theorem doubleIntHausdorffDist_def (ν : Measure X) (μ : Measure Y)
    (c : (Y → X) → (Y → X) → X → Y → Y → ℝ) (p : ℝ) (f g : Y → X) :
    doubleIntHausdorffDist ν μ c p f g =
      ((∫⁻ z : X × Y × Y, ENNReal.ofReal |dist z.1 (f z.2.1) - dist z.1 (g z.2.2)| ^ p *
        ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))).toReal) ^ (1 / p) := rfl

/-- Nonnegativity of `doubleIntHausdorffDist`. -/
theorem doubleIntHausdorffDist_nonneg (ν : Measure X) (μ : Measure Y)
    (c : (Y → X) → (Y → X) → X → Y → Y → ℝ) (p : ℝ) (f g : Y → X) :
    0 ≤ doubleIntHausdorffDist ν μ c p f g :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- Vanishing of `doubleIntHausdorffDist` when the indicator weight `c f g` is nonpositive. -/
theorem doubleIntHausdorffDist_self_of_zero {ν : Measure X} {μ : Measure Y}
    {c : (Y → X) → (Y → X) → X → Y → Y → ℝ} {p : ℝ} (hp : 0 < p) {f g : Y → X}
    (hc0 : ∀ x y y', c f g x y y' ≤ 0) :
    doubleIntHausdorffDist ν μ c p f g = 0 := by
  have hzero : ∀ z : X × Y × Y, ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) = 0 := fun z ↦
    ENNReal.ofReal_eq_zero.mpr (hc0 z.1 z.2.1 z.2.2)
  simp [doubleIntHausdorffDist, hzero, inv_ne_zero hp.ne']

/-- Iterated Tonelli formula on triple product spaces `α × β × β`. -/
theorem lintegral_prod3 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) (μ : Measure β) [SFinite μ]
    (φ : α → β → β → ℝ≥0∞)
    (hφ : Measurable fun z : α × β × β ↦ φ z.1 z.2.1 z.2.2) :
    ∫⁻ z : α × β × β, φ z.1 z.2.1 z.2.2 ∂(ν.prod (μ.prod μ)) =
      ∫⁻ x : α, ∫⁻ y : β, ∫⁻ y' : β, φ x y y' ∂μ ∂μ ∂ν := by
  rw [lintegral_prod _ hφ.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hx : Measurable fun q : β × β ↦ φ x q.1 q.2 :=
    hφ.comp (measurable_const.prodMk measurable_id)
  exact lintegral_prod _ hx.aemeasurable

private lemma lintegral_prod4 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) (μ : Measure β) [SFinite μ]
    (ψ : α → β → β → β → ℝ≥0∞)
    (hψ : Measurable fun z : α × β × β × β ↦ ψ z.1 z.2.1 z.2.2.1 z.2.2.2) :
    ∫⁻ z : α × β × β × β, ψ z.1 z.2.1 z.2.2.1 z.2.2.2 ∂(ν.prod (μ.prod (μ.prod μ))) =
      ∫⁻ x : α, ∫⁻ y : β, ∫⁻ y' : β, ∫⁻ y'' : β, ψ x y y' y'' ∂μ ∂μ ∂μ ∂ν := by
  rw [lintegral_prod _ hψ.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hx : Measurable fun q : β × β × β ↦ ψ x q.1 q.2.1 q.2.2 :=
    hψ.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hx.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  have hxy : Measurable fun r : β × β ↦ ψ x y r.1 r.2 :=
    hx.comp (measurable_const.prodMk measurable_id)
  exact lintegral_prod _ hxy.aemeasurable

/-- Measurability of `(x, y, y') ↦ |dist x (u y) - dist x (v y')|` on `X × Y × Y`. -/
theorem measurable_abs_dist_sub
    (hdist : Measurable fun q : X × X ↦ dist q.1 q.2) {u v : Y → X}
    (hu : Measurable u) (hv : Measurable v) :
    Measurable fun z : X × Y × Y ↦ |dist z.1 (u z.2.1) - dist z.1 (v z.2.2)| :=
  continuous_abs.measurable.comp
    ((hdist.comp (measurable_fst.prodMk (hu.comp (measurable_fst.comp measurable_snd)))).sub
      (hdist.comp (measurable_fst.prodMk (hv.comp (measurable_snd.comp measurable_snd)))))

/-- Symmetry of `doubleIntHausdorffDist` under symmetric indicator weights `c`. -/
theorem doubleIntHausdorffDist_comm {ν : Measure X} {μ : Measure Y} [SFinite μ]
    {c : (Y → X) → (Y → X) → X → Y → Y → ℝ} {p : ℝ} {f g : Y → X}
    (hdist : Measurable fun q : X × X ↦ dist q.1 q.2)
    (hf : Measurable f) (hg : Measurable g)
    (hcfg : Measurable fun z : X × Y × Y ↦ c f g z.1 z.2.1 z.2.2)
    (hcgf : Measurable fun z : X × Y × Y ↦ c g f z.1 z.2.1 z.2.2)
    (hc_symm : ∀ x y y', c g f x y' y = c f g x y y') :
    doubleIntHausdorffDist ν μ c p f g = doubleIntHausdorffDist ν μ c p g f := by
  rw [doubleIntHausdorffDist, doubleIntHausdorffDist]
  have hf_xy : Measurable fun z : X × Y × Y ↦
      ENNReal.ofReal |dist z.1 (f z.2.1) - dist z.1 (g z.2.2)| ^ p *
        ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) :=
    ((measurable_abs_dist_sub hdist hf hg).ennreal_ofReal.pow_const p).mul hcfg.ennreal_ofReal
  have hg_xy : Measurable fun z : X × Y × Y ↦
      ENNReal.ofReal |dist z.1 (g z.2.1) - dist z.1 (f z.2.2)| ^ p *
        ENNReal.ofReal (c g f z.1 z.2.1 z.2.2) :=
    ((measurable_abs_dist_sub hdist hg hf).ennreal_ofReal.pow_const p).mul hcgf.ennreal_ofReal
  rw [lintegral_prod3 ν μ (fun x y y' ↦ ENNReal.ofReal |dist x (f y) - dist x (g y')| ^ p *
        ENNReal.ofReal (c f g x y y')) hf_xy,
    lintegral_prod3 ν μ (fun x y y' ↦ ENNReal.ofReal |dist x (g y) - dist x (f y')| ^ p *
        ENNReal.ofReal (c g f x y y')) hg_xy]
  congr 2
  refine lintegral_congr fun x ↦ ?_
  have hx : Measurable fun q : Y × Y ↦
      ENNReal.ofReal |dist x (f q.1) - dist x (g q.2)| ^ p * ENNReal.ofReal (c f g x q.1 q.2) :=
    hf_xy.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_lintegral_swap hx.aemeasurable]
  refine lintegral_congr fun y' ↦ lintegral_congr fun y ↦ ?_
  rw [abs_sub_comm (dist x (f y)) (dist x (g y')), hc_symm x y y']

end DIntHausDistSection

private lemma lintegral_triple_lp_triangle {X α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {μ : Measure β} [SFinite μ]
    {κ : (β → X) → (β → X) → α → β → β → ℝ}
    {c : (β → X) → (β → X) → α → β → β → ℝ} {p : ℝ} (hp : 1 ≤ p) {f g h : β → X}
    (hκ_nn : ∀ u v x y y', 0 ≤ κ u v x y y')
    (hκ_tri : ∀ x y y' y'', κ f g x y y' ≤ κ f h x y y'' + κ h g x y'' y')
    (hκfg : Measurable fun z : α × β × β ↦ κ f g z.1 z.2.1 z.2.2)
    (hκfh : Measurable fun z : α × β × β ↦ κ f h z.1 z.2.1 z.2.2)
    (hκhg : Measurable fun z : α × β × β ↦ κ h g z.1 z.2.1 z.2.2)
    (hcfg : Measurable fun z : α × β × β ↦ c f g z.1 z.2.1 z.2.2)
    (hcfh : Measurable fun z : α × β × β ↦ c f h z.1 z.2.1 z.2.2)
    (hchg : Measurable fun z : α × β × β ↦ c h g z.1 z.2.1 z.2.2)
    (hc3 : ∀ x y'', ∫⁻ y : β, ENNReal.ofReal (c f h x y y'') ∂μ ≤ 1)
    (hc4 : ∀ x y'', ∫⁻ y' : β, ENNReal.ofReal (c h g x y'' y') ∂μ ≤ 1)
    (hc5 : ∀ x y y', ENNReal.ofReal (c f g x y y') ≤
      ∫⁻ y'' : β, ENNReal.ofReal (c f h x y y'') * ENNReal.ofReal (c h g x y'' y') ∂μ)
    (hfin_fh : (∫⁻ z : α × β × β, ENNReal.ofReal (κ f h z.1 z.2.1 z.2.2) ^ p *
      ENNReal.ofReal (c f h z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))) < ⊤)
    (hfin_hg : (∫⁻ z : α × β × β, ENNReal.ofReal (κ h g z.1 z.2.1 z.2.2) ^ p *
      ENNReal.ofReal (c h g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))) < ⊤) :
    (∫⁻ z : α × β × β, ENNReal.ofReal (κ f g z.1 z.2.1 z.2.2) ^ p *
      ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))) < ⊤ ∧
    ((∫⁻ z : α × β × β, ENNReal.ofReal (κ f g z.1 z.2.1 z.2.2) ^ p *
      ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))).toReal) ^ (1 / p) ≤
    ((∫⁻ z : α × β × β, ENNReal.ofReal (κ f h z.1 z.2.1 z.2.2) ^ p *
      ENNReal.ofReal (c f h z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))).toReal) ^ (1 / p) +
    ((∫⁻ z : α × β × β, ENNReal.ofReal (κ h g z.1 z.2.1 z.2.2) ^ p *
      ENNReal.ofReal (c h g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))).toReal) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let M₃ : Measure (α × β × β) := ν.prod (μ.prod μ)
  let M₄ : Measure (α × β × β × β) := ν.prod (μ.prod (μ.prod μ))
  let p0 : α × β × β × β → α × β × β := fun z ↦ (z.1, z.2.1, z.2.2.1)
  let p1 : α × β × β × β → α × β × β := fun z ↦ (z.1, z.2.1, z.2.2.2)
  let p2 : α × β × β × β → α × β × β := fun z ↦ (z.1, z.2.2.2, z.2.2.1)
  have hp0m : Measurable p0 := measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hp1m : Measurable p1 := measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hp2m : Measurable p2 := measurable_fst.prodMk
    ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  let w : α × β × β × β → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (c f h z.1 z.2.1 z.2.2.2) * ENNReal.ofReal (c h g z.1 z.2.2.2 z.2.2.1)
  have hw_meas : Measurable w :=
    (hcfh.comp hp1m).ennreal_ofReal.mul (hchg.comp hp2m).ennreal_ofReal
  let W : Measure (α × β × β × β) := M₄.withDensity w
  let D₀ : α × β × β × β → ℝ := fun z ↦ κ f g z.1 z.2.1 z.2.2.1
  let D₁ : α × β × β × β → ℝ := fun z ↦ κ f h z.1 z.2.1 z.2.2.2
  let D₂ : α × β × β × β → ℝ := fun z ↦ κ h g z.1 z.2.2.2 z.2.2.1
  have hD₀m : Measurable D₀ := hκfg.comp hp0m
  have hD₁m : Measurable D₁ := hκfh.comp hp1m
  have hD₂m : Measurable D₂ := hκhg.comp hp2m
  have hp'1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hp'0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  have hp'top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have heLp (F : α × β × β × β → ℝ) (hFm : Measurable F) (hFnn : ∀ z, 0 ≤ F z) :
      eLpNorm F (ENNReal.ofReal p) W =
        (∫⁻ z : α × β × β × β, ENNReal.ofReal (F z) ^ p * w z ∂M₄) ^ (1 / p) := by
    rw [eLpNorm_eq_eLpNorm' hp'0 hp'top hFm.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
      ENNReal.toReal_ofReal hp_pos.le, one_div,
      lintegral_withDensity_eq_lintegral_mul M₄ hw_meas (hFm.eNorm.pow_const p)]
    congr 1
    refine lintegral_congr fun z ↦ ?_
    change w z * ‖F z‖ₑ ^ p = _
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hFnn z), mul_comm]
  have hI₀ : (∫⁻ z : α × β × β, ENNReal.ofReal (κ f g z.1 z.2.1 z.2.2) ^ p *
      ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂M₃) ≤
      ∫⁻ z : α × β × β × β, ENNReal.ofReal (D₀ z) ^ p * w z ∂M₄ := by
    have hm3 : Measurable fun z : α × β × β ↦
        ENNReal.ofReal (κ f g z.1 z.2.1 z.2.2) ^ p * ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) :=
      (hκfg.ennreal_ofReal.pow_const p).mul hcfg.ennreal_ofReal
    have hm4 : Measurable fun z : α × β × β × β ↦ ENNReal.ofReal (D₀ z) ^ p * w z :=
      (hD₀m.ennreal_ofReal.pow_const p).mul hw_meas
    rw [lintegral_prod3 ν μ (fun x y y' ↦ ENNReal.ofReal (κ f g x y y') ^ p *
          ENNReal.ofReal (c f g x y y')) hm3,
      lintegral_prod4 ν μ (fun x y y' y'' ↦ ENNReal.ofReal (D₀ (x, y, y', y'')) ^ p *
          w (x, y, y', y'')) hm4]
    refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ lintegral_mono fun y' ↦ ?_
    calc
      ENNReal.ofReal (κ f g x y y') ^ p * ENNReal.ofReal (c f g x y y')
          ≤ ENNReal.ofReal (κ f g x y y') ^ p *
              ∫⁻ y'', ENNReal.ofReal (c f h x y y'') * ENNReal.ofReal (c h g x y'' y') ∂μ :=
            mul_le_mul_of_nonneg_left (hc5 x y y') zero_le
      _ = ∫⁻ y'', ENNReal.ofReal (D₀ (x, y, y', y'')) ^ p *
            (ENNReal.ofReal (c f h x y y'') * ENNReal.ofReal (c h g x y'' y')) ∂μ := by
            have hm_cc : Measurable fun y'' : β ↦
                ENNReal.ofReal (c f h x y y'') * ENNReal.ofReal (c h g x y'' y') :=
              ((hcfh.comp (measurable_const.prodMk (measurable_const.prodMk
                measurable_id))).ennreal_ofReal).mul (hchg.comp (measurable_const.prodMk
                (measurable_id.prodMk measurable_const))).ennreal_ofReal
            rw [← lintegral_const_mul _ hm_cc]
  have hI₁ : (∫⁻ z : α × β × β × β, ENNReal.ofReal (D₁ z) ^ p * w z ∂M₄) ≤
      ∫⁻ z : α × β × β, ENNReal.ofReal (κ f h z.1 z.2.1 z.2.2) ^ p *
        ENNReal.ofReal (c f h z.1 z.2.1 z.2.2) ∂M₃ := by
    have hm4 : Measurable fun z : α × β × β × β ↦ ENNReal.ofReal (D₁ z) ^ p * w z :=
      (hD₁m.ennreal_ofReal.pow_const p).mul hw_meas
    have hm3 : Measurable fun z : α × β × β ↦
        ENNReal.ofReal (κ f h z.1 z.2.1 z.2.2) ^ p * ENNReal.ofReal (c f h z.1 z.2.1 z.2.2) :=
      (hκfh.ennreal_ofReal.pow_const p).mul hcfh.ennreal_ofReal
    rw [lintegral_prod4 ν μ (fun x y y' y'' ↦ ENNReal.ofReal (D₁ (x, y, y', y'')) ^ p *
          w (x, y, y', y'')) hm4,
      lintegral_prod3 ν μ (fun x y y' ↦ ENNReal.ofReal (κ f h x y y') ^ p *
          ENNReal.ofReal (c f h x y y')) hm3]
    refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_
    have hxy : Measurable fun q : β × β ↦ ENNReal.ofReal (D₁ (x, y, q.1, q.2)) ^ p *
        (ENNReal.ofReal (c f h x y q.2) * ENNReal.ofReal (c h g x q.2 q.1)) :=
      hm4.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [lintegral_lintegral_swap hxy.aemeasurable]
    refine lintegral_mono fun y'' ↦ ?_
    have hrew : (∫⁻ y' : β, ENNReal.ofReal (D₁ (x, y, y', y'')) ^ p *
        (ENNReal.ofReal (c f h x y y'') * ENNReal.ofReal (c h g x y'' y')) ∂μ) =
        (ENNReal.ofReal (κ f h x y y'') ^ p * ENNReal.ofReal (c f h x y y'')) *
          ∫⁻ y' : β, ENNReal.ofReal (c h g x y'' y') ∂μ := by
      have hm_hg : Measurable fun y' : β ↦ ENNReal.ofReal (c h g x y'' y') :=
        (hchg.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal
      rw [← lintegral_const_mul _ hm_hg]
      refine lintegral_congr fun y' ↦ ?_
      simp [D₁, mul_assoc]
    rw [hrew]
    exact mul_le_of_le_one_right' (hc4 x y'')
  have hI₂ : (∫⁻ z : α × β × β × β, ENNReal.ofReal (D₂ z) ^ p * w z ∂M₄) ≤
      ∫⁻ z : α × β × β, ENNReal.ofReal (κ h g z.1 z.2.1 z.2.2) ^ p *
        ENNReal.ofReal (c h g z.1 z.2.1 z.2.2) ∂M₃ := by
    have hm4 : Measurable fun z : α × β × β × β ↦ ENNReal.ofReal (D₂ z) ^ p * w z :=
      (hD₂m.ennreal_ofReal.pow_const p).mul hw_meas
    have hm3 : Measurable fun z : α × β × β ↦
        ENNReal.ofReal (κ h g z.1 z.2.1 z.2.2) ^ p * ENNReal.ofReal (c h g z.1 z.2.1 z.2.2) :=
      (hκhg.ennreal_ofReal.pow_const p).mul hchg.ennreal_ofReal
    rw [lintegral_prod4 ν μ (fun x y y' y'' ↦ ENNReal.ofReal (D₂ (x, y, y', y'')) ^ p *
          w (x, y, y', y'')) hm4,
      lintegral_prod3 ν μ (fun x y y' ↦ ENNReal.ofReal (κ h g x y y') ^ p *
          ENNReal.ofReal (c h g x y y')) hm3]
    refine lintegral_mono fun x ↦ ?_
    have hx : Measurable fun q : β × β × β ↦ ENNReal.ofReal (D₂ (x, q.1, q.2.1, q.2.2)) ^ p *
        (ENNReal.ofReal (c f h x q.1 q.2.2) * ENNReal.ofReal (c h g x q.2.2 q.2.1)) :=
      hm4.comp (measurable_const.prodMk measurable_id)
    have hswap1 : (∫⁻ y : β, ∫⁻ y' : β, ∫⁻ y'' : β,
        ENNReal.ofReal (D₂ (x, y, y', y'')) ^ p *
          (ENNReal.ofReal (c f h x y y'') * ENNReal.ofReal (c h g x y'' y')) ∂μ ∂μ ∂μ) =
        ∫⁻ y'' : β, ∫⁻ y' : β, ∫⁻ y : β,
          ENNReal.ofReal (D₂ (x, y, y', y'')) ^ p *
            (ENNReal.ofReal (c f h x y y'') * ENNReal.ofReal (c h g x y'' y')) ∂μ ∂μ ∂μ := by
      have hm_in : ∀ y : β, Measurable fun r : β × β ↦ ENNReal.ofReal (D₂ (x, y, r.1, r.2)) ^ p *
          (ENNReal.ofReal (c f h x y r.2) * ENNReal.ofReal (c h g x r.2 r.1)) := fun y ↦
        hx.comp (measurable_const.prodMk measurable_id)
      calc
        _ = ∫⁻ y : β, ∫⁻ y'' : β, ∫⁻ y' : β,
            ENNReal.ofReal (D₂ (x, y, y', y'')) ^ p *
              (ENNReal.ofReal (c f h x y y'') * ENNReal.ofReal (c h g x y'' y')) ∂μ ∂μ ∂μ :=
          lintegral_congr fun y ↦ lintegral_lintegral_swap (hm_in y).aemeasurable
        _ = ∫⁻ y'' : β, ∫⁻ y : β, ∫⁻ y' : β,
            ENNReal.ofReal (D₂ (x, y, y', y'')) ^ p *
              (ENNReal.ofReal (c f h x y y'') * ENNReal.ofReal (c h g x y'' y')) ∂μ ∂μ ∂μ := by
          have hH : Measurable (Function.uncurry fun y y'' : β ↦ ∫⁻ y' : β,
              ENNReal.ofReal (D₂ (x, y, y', y'')) ^ p *
                (ENNReal.ofReal (c f h x y y'') * ENNReal.ofReal (c h g x y'' y')) ∂μ) := by
            have hΦ : Measurable fun q : (β × β) × β ↦
                ENNReal.ofReal (D₂ (x, q.1.1, q.2, q.1.2)) ^ p *
                  (ENNReal.ofReal (c f h x q.1.1 q.1.2) *
                    ENNReal.ofReal (c h g x q.1.2 q.2)) :=
              hx.comp ((measurable_fst.comp measurable_fst).prodMk
                (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
            exact Measurable.lintegral_prod_right' hΦ
          exact lintegral_lintegral_swap hH.aemeasurable
        _ = _ := lintegral_congr fun y'' ↦ lintegral_lintegral_swap
            ((hm4.comp (measurable_const.prodMk (Measurable.prodMk measurable_fst
              (measurable_snd.prodMk measurable_const)))).aemeasurable)
    rw [hswap1]
    refine lintegral_mono fun y'' ↦ lintegral_mono fun y' ↦ ?_
    have hrew : (∫⁻ y : β, ENNReal.ofReal (D₂ (x, y, y', y'')) ^ p *
        (ENNReal.ofReal (c f h x y y'') * ENNReal.ofReal (c h g x y'' y')) ∂μ) =
        (ENNReal.ofReal (κ h g x y'' y') ^ p * ENNReal.ofReal (c h g x y'' y')) *
          ∫⁻ y : β, ENNReal.ofReal (c f h x y y'') ∂μ := by
      have hm_fh : Measurable fun y : β ↦ ENNReal.ofReal (c f h x y y'') :=
        (hcfh.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).ennreal_ofReal
      rw [← lintegral_const_mul _ hm_fh]
      refine lintegral_congr fun y ↦ ?_
      simp only [D₂]
      ring
    rw [hrew]
    exact mul_le_of_le_one_right' (hc3 x y'')
  have hmono : eLpNorm D₀ (ENNReal.ofReal p) W ≤ eLpNorm (D₁ + D₂) (ENNReal.ofReal p) W := by
    refine eLpNorm_mono_eNorm hD₀m.aestronglyMeasurable fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, Pi.add_apply,
      abs_of_nonneg (hκ_nn f g z.1 z.2.1 z.2.2.1),
      abs_of_nonneg (add_nonneg (hκ_nn f h z.1 z.2.1 z.2.2.2) (hκ_nn h g z.1 z.2.2.2 z.2.2.1))]
    exact ENNReal.ofReal_le_ofReal (hκ_tri z.1 z.2.1 z.2.2.1 z.2.2.2)
  have hmink : eLpNorm (D₁ + D₂) (ENNReal.ofReal p) W ≤
      eLpNorm D₁ (ENNReal.ofReal p) W + eLpNorm D₂ (ENNReal.ofReal p) W :=
    eLpNorm_add_le hp'1
  have hb0 : (∫⁻ z : α × β × β, ENNReal.ofReal (κ f g z.1 z.2.1 z.2.2) ^ p *
      ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂M₃) ^ (1 / p) ≤
      eLpNorm D₀ (ENNReal.ofReal p) W := by
    rw [heLp D₀ hD₀m fun z ↦ hκ_nn f g z.1 z.2.1 z.2.2.1]
    exact ENNReal.rpow_le_rpow hI₀ (by positivity)
  have hb1 : eLpNorm D₁ (ENNReal.ofReal p) W ≤
      (∫⁻ z : α × β × β, ENNReal.ofReal (κ f h z.1 z.2.1 z.2.2) ^ p *
        ENNReal.ofReal (c f h z.1 z.2.1 z.2.2) ∂M₃) ^ (1 / p) := by
    rw [heLp D₁ hD₁m fun z ↦ hκ_nn f h z.1 z.2.1 z.2.2.2]
    exact ENNReal.rpow_le_rpow hI₁ (by positivity)
  have hb2 : eLpNorm D₂ (ENNReal.ofReal p) W ≤
      (∫⁻ z : α × β × β, ENNReal.ofReal (κ h g z.1 z.2.1 z.2.2) ^ p *
        ENNReal.ofReal (c h g z.1 z.2.1 z.2.2) ∂M₃) ^ (1 / p) := by
    rw [heLp D₂ hD₂m fun z ↦ hκ_nn h g z.1 z.2.2.2 z.2.2.1]
    exact ENNReal.rpow_le_rpow hI₂ (by positivity)
  have hlt1 : (∫⁻ z : α × β × β, ENNReal.ofReal (κ f h z.1 z.2.1 z.2.2) ^ p *
      ENNReal.ofReal (c f h z.1 z.2.1 z.2.2) ∂M₃) ^ (1 / p) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin_fh.ne).ne
  have hlt2 : (∫⁻ z : α × β × β, ENNReal.ofReal (κ h g z.1 z.2.1 z.2.2) ^ p *
      ENNReal.ofReal (c h g z.1 z.2.1 z.2.2) ∂M₃) ^ (1 / p) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin_hg.ne).ne
  have hsum_top := ENNReal.add_ne_top.mpr ⟨hlt1, hlt2⟩
  have hpow_le := hb0.trans ((hmono.trans hmink).trans (add_le_add hb1 hb2))
  have hpow_lt : (∫⁻ z : α × β × β, ENNReal.ofReal (κ f g z.1 z.2.1 z.2.2) ^ p *
      ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂M₃) ^ (1 / p) < ⊤ :=
    hpow_le.trans_lt (lt_top_iff_ne_top.mpr hsum_top)
  have hfg_lt : (∫⁻ z : α × β × β, ENNReal.ofReal (κ f g z.1 z.2.1 z.2.2) ^ p *
      ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂M₃) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hpow_lt
    exact lt_irrefl ⊤ hpow_lt
  have hfin_enn := ENNReal.toReal_mono hsum_top hpow_le
  rw [ENNReal.toReal_add hlt1 hlt2, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow] at hfin_enn
  exact ⟨hfg_lt, hfin_enn⟩

section DIntHausDistTriSection

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Y]

/-- Repaired triangle inequality for `doubleIntHausdorffDist` (`Example DIntHausDist`,
`lines 569–579`) for all `1 ≤ p`, proved via Tonelli and Minkowski (`eLpNorm_add_le`). -/
theorem doubleIntHausdorffDist_triangle {ν : Measure X} {μ : Measure Y} [SFinite μ]
    {c : (Y → X) → (Y → X) → X → Y → Y → ℝ} {p : ℝ} (hp : 1 ≤ p) {f g h : Y → X}
    (hdist : Measurable fun q : X × X ↦ dist q.1 q.2)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcfg : Measurable fun z : X × Y × Y ↦ c f g z.1 z.2.1 z.2.2)
    (hcfh : Measurable fun z : X × Y × Y ↦ c f h z.1 z.2.1 z.2.2)
    (hchg : Measurable fun z : X × Y × Y ↦ c h g z.1 z.2.1 z.2.2)
    (hc3 : ∀ x y'', ∫⁻ y : Y, ENNReal.ofReal (c f h x y y'') ∂μ ≤ 1)
    (hc4 : ∀ x y'', ∫⁻ y' : Y, ENNReal.ofReal (c h g x y'' y') ∂μ ≤ 1)
    (hc5 : ∀ x y y', ENNReal.ofReal (c f g x y y') ≤
      ∫⁻ y'' : Y, ENNReal.ofReal (c f h x y y'') * ENNReal.ofReal (c h g x y'' y') ∂μ)
    (hfin_fh : (∫⁻ z : X × Y × Y, ENNReal.ofReal |dist z.1 (f z.2.1) - dist z.1 (h z.2.2)| ^ p *
      ENNReal.ofReal (c f h z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))) < ⊤)
    (hfin_hg : (∫⁻ z : X × Y × Y, ENNReal.ofReal |dist z.1 (h z.2.1) - dist z.1 (g z.2.2)| ^ p *
      ENNReal.ofReal (c h g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))) < ⊤) :
    doubleIntHausdorffDist ν μ c p f g ≤
      doubleIntHausdorffDist ν μ c p f h + doubleIntHausdorffDist ν μ c p h g :=
  (lintegral_triple_lp_triangle (κ := fun u v x y y' ↦ |dist x (u y) - dist x (v y')|)
    (f := f) (g := g) (h := h) hp (fun _ _ _ _ _ ↦ abs_nonneg _)
    (fun x y y' y'' ↦ abs_sub_le (dist x (f y)) (dist x (h y'')) (dist x (g y')))
    (measurable_abs_dist_sub hdist hf hg) (measurable_abs_dist_sub hdist hf hh)
    (measurable_abs_dist_sub hdist hh hg) hcfg hcfh hchg hc3 hc4 hc5 hfin_fh hfin_hg).2

/-- Positivity of a triple-product Lebesgue integral from positivity of the integrand at a point
inside an open neighborhood under full-support measures. -/
theorem lintegral_prod3_pos_of_open_point [TopologicalSpace Y] {ν : Measure X} {μ : Measure Y}
    [ν.IsOpenPosMeasure] [μ.IsOpenPosMeasure] [SFinite μ]
    {φ : X × Y × Y → ℝ≥0∞} (hφ_meas : Measurable φ) {O : Set (X × Y × Y)} (hO : IsOpen O)
    {x₀ : X} {y₀ y'₀ : Y} (hmem : (x₀, y₀, y'₀) ∈ O) (hpos : ∀ z ∈ O, 0 < φ z) :
    0 < ∫⁻ z : X × Y × Y, φ z ∂(ν.prod (μ.prod μ)) := by
  have hnhds : O ∈ 𝓝 (x₀, (y₀, y'₀)) := hO.mem_nhds hmem
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨U₁, hU₁, P, hP, hUP⟩ := hnhds
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hP
  obtain ⟨V₁, hV₁, W₁, hW₁, hVW⟩ := hP
  obtain ⟨U, hUU₁, hUopen, hx₀⟩ := _root_.mem_nhds_iff.mp hU₁
  obtain ⟨V, hVV₁, hVopen, hy₀⟩ := _root_.mem_nhds_iff.mp hV₁
  obtain ⟨W, hWW₁, hWopen, hy'₀⟩ := _root_.mem_nhds_iff.mp hW₁
  have hbox_sub : U ×ˢ (V ×ˢ W) ⊆ Function.support φ := by
    rintro ⟨x, y, y'⟩ ⟨hx, hy, hy'⟩
    exact (hpos (x, y, y') (hUP ⟨hUU₁ hx, hVW ⟨hVV₁ hy, hWW₁ hy'⟩⟩)).ne'
  have hbox_pos : 0 < (ν.prod (μ.prod μ)) (U ×ˢ (V ×ˢ W)) := by
    rw [Measure.prod_prod, Measure.prod_prod]
    exact ENNReal.mul_pos (hUopen.measure_pos ν ⟨x₀, hx₀⟩).ne'
      (ENNReal.mul_pos (hVopen.measure_pos μ ⟨y₀, hy₀⟩).ne'
        (hWopen.measure_pos μ ⟨y'₀, hy'₀⟩).ne').ne'
  exact (lintegral_pos_iff_support hφ_meas).mpr (lt_of_lt_of_le hbox_pos (measure_mono hbox_sub))

end DIntHausDistTriSection

section WitnessOfClosureNe

/-- Whenever two maps `f, g : Y → X` (`[Nonempty Y]`) have distinct image closures, there exists
a witness triple `(x₀, y₀, y'₀)` with `|dist x₀ (f y₀) - dist x₀ (g y'₀)| > 0`. -/
theorem exists_witness_of_closure_range_ne {X Y : Type*} [MetricSpace X] [Nonempty Y]
    {f g : Y → X} (hq : closure (Set.range f) ≠ closure (Set.range g)) :
    ∃ x₀ : X, ∃ y₀ y'₀ : Y,
      (dist x₀ (f y₀) = 0 ∧ 0 < dist x₀ (g y'₀)) ∨
        (0 < dist x₀ (f y₀) ∧ dist x₀ (g y'₀) = 0) := by
  classical
  by_cases hfg : Set.range f ⊆ closure (Set.range g)
  · have hgf : ¬ (Set.range g ⊆ closure (Set.range f)) := fun h ↦
      hq (le_antisymm (closure_minimal hfg isClosed_closure)
        (closure_minimal h isClosed_closure))
    rw [Set.not_subset] at hgf
    obtain ⟨_, ⟨y'₀, rfl⟩, hy'₀⟩ := hgf
    have hpos : 0 < infDist (g y'₀) (closure (Set.range f)) :=
      (isClosed_closure.notMem_iff_infDist_pos (Set.range_nonempty f).closure).mp hy'₀
    let y₀ := Classical.arbitrary Y
    refine ⟨g y'₀, y₀, y'₀, Or.inr ⟨?_, dist_self _⟩⟩
    exact hpos.trans_le (infDist_le_dist_of_mem (subset_closure (Set.mem_range_self y₀)))
  · rw [Set.not_subset] at hfg
    obtain ⟨_, ⟨y₀, rfl⟩, hy₀⟩ := hfg
    have hpos : 0 < infDist (f y₀) (closure (Set.range g)) :=
      (isClosed_closure.notMem_iff_infDist_pos (Set.range_nonempty g).closure).mp hy₀
    let y'₀ := Classical.arbitrary Y
    refine ⟨f y₀, y₀, y'₀, Or.inl ⟨dist_self _, ?_⟩⟩
    exact hpos.trans_le (infDist_le_dist_of_mem (subset_closure (Set.mem_range_self y'₀)))

end WitnessOfClosureNe

section DIntHausDistPos

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Y]

/-- Positivity / faithfulness of `doubleIntHausdorffDist` on continuous functions when
`q(f) ≠ q(g)` and `c f g > 0` under full-support measures `[ν.IsOpenPosMeasure]` and
`[μ.IsOpenPosMeasure]`. -/
theorem doubleIntHausdorffDist_pos_of_ne [TopologicalSpace Y] [BorelSpace X]
    [OpensMeasurableSpace Y] {ν : Measure X} {μ : Measure Y}
    [ν.IsOpenPosMeasure] [μ.IsOpenPosMeasure] [SFinite μ]
    {c : (Y → X) → (Y → X) → X → Y → Y → ℝ} {p : ℝ} {f g : Y → X}
    (hf : Continuous f) (hg : Continuous g) (hq : closure (Set.range f) ≠ closure (Set.range g))
    (hdist : Measurable fun q : X × X ↦ dist q.1 q.2)
    (hcfg : Measurable fun z : X × Y × Y ↦ c f g z.1 z.2.1 z.2.2)
    (hc_pos : ∀ x y y', 0 < c f g x y y')
    (hfin : (∫⁻ z : X × Y × Y, ENNReal.ofReal |dist z.1 (f z.2.1) - dist z.1 (g z.2.2)| ^ p *
      ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))) < ⊤) :
    0 < doubleIntHausdorffDist ν μ c p f g := by
  have : Nonempty Y := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hq (by simp [Set.range_eq_empty])
  obtain ⟨x₀, y₀, y'₀, hpt⟩ := exists_witness_of_closure_range_ne hq
  let F : X × Y × Y → ℝ := fun z ↦ |dist z.1 (f z.2.1) - dist z.1 (g z.2.2)|
  have hF_cont : Continuous F :=
    (((continuous_fst.dist (hf.comp (continuous_fst.comp continuous_snd))).sub
      (continuous_fst.dist (hg.comp (continuous_snd.comp continuous_snd))))).abs
  let O : Set (X × Y × Y) := {z | 0 < F z}
  have hO : IsOpen O := isOpen_lt continuous_const hF_cont
  have hmem : (x₀, y₀, y'₀) ∈ O := by
    change 0 < |dist x₀ (f y₀) - dist x₀ (g y'₀)|
    rcases hpt with ⟨h0, hpos⟩ | ⟨hpos, h0⟩ <;> simp [h0, hpos]
  have hφ_meas : Measurable fun z : X × Y × Y ↦
      ENNReal.ofReal (F z) ^ p * ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) :=
    ((measurable_abs_dist_sub hdist hf.measurable hg.measurable).ennreal_ofReal.pow_const p).mul
      hcfg.ennreal_ofReal
  have hint_pos : 0 < ∫⁻ z : X × Y × Y,
      ENNReal.ofReal (F z) ^ p * ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ)) :=
    lintegral_prod3_pos_of_open_point hφ_meas hO hmem fun z hz ↦
      ENNReal.mul_pos (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hz) ENNReal.ofReal_ne_top).ne'
        (ENNReal.ofReal_pos.mpr (hc_pos z.1 z.2.1 z.2.2)).ne'
  have htoReal_pos : 0 < (∫⁻ z : X × Y × Y,
      ENNReal.ofReal (F z) ^ p * ENNReal.ofReal (c f g z.1 z.2.1 z.2.2)
        ∂(ν.prod (μ.prod μ))).toReal :=
    ENNReal.toReal_pos hint_pos.ne' hfin.ne
  exact Real.rpow_pos_of_pos htoReal_pos _

end DIntHausDistPos

/-! ### Finite $L^p$ Metric Sums and Vector-Space Integral Hausdorff Distances
(`Example MetVecSpDist`) -/

section MetVecSpDistSection

section FinMetricCombinations

variable {Z : Type*} {n : ℕ}

/-- Finite $L^p$-combination of metrics (`Example MetVecSpDist` footnote, `line 586`):
$d_p(z, z') := \left(\sum_{i=1}^n d_i(z, z')^p\right)^{1/p}$. -/
@[expose]
noncomputable def finLpSumDist (d : Fin n → Z → Z → ℝ) (p : ℝ) (x y : Z) : ℝ :=
  (∑ i : Fin n, (d i x y) ^ p) ^ (1 / p)

/-- Definitional unfolding of `Metric.finLpSumDist`. -/
theorem finLpSumDist_def (d : Fin n → Z → Z → ℝ) (p : ℝ) (x y : Z) :
    finLpSumDist d p x y = (∑ i : Fin n, (d i x y) ^ p) ^ (1 / p) := rfl

/-- Maximum combination of metrics (`Example MetVecSpDist` footnote, `line 586`):
$d_\infty(z, z') := \max_i d_i(z, z')$. -/
@[expose]
def finMaxDist [NeZero n] (d : Fin n → Z → Z → ℝ) (x y : Z) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun i ↦ d i x y

/-- Definitional unfolding of `Metric.finMaxDist`. -/
theorem finMaxDist_def [NeZero n] (d : Fin n → Z → Z → ℝ) (x y : Z) :
    finMaxDist d x y = Finset.sup' Finset.univ Finset.univ_nonempty fun i ↦ d i x y := rfl

/-- Finite $L^p$ sum (`1 ≤ p`) of metrics on `Z` is a metric. -/
theorem isMetricDist_finLpSumDist [NeZero n] {d : Fin n → Z → Z → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hd : ∀ i : Fin n, QuasiUniformity.IsMetricDist (d i)) :
    QuasiUniformity.IsMetricDist (finLpSumDist d p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hnn : ∀ i x y, 0 ≤ d i x y := fun i x y ↦
    (hd i).isPseudometric.isQuasiPseudometric.isPremetric.nonneg x y
  refine ⟨⟨⟨⟨fun x y ↦ Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦
      Real.rpow_nonneg (hnn i x y) p) _, fun x ↦ ?_⟩, fun x y z ↦ ?_⟩, fun x y ↦ ?_⟩,
      fun {x y} h ↦ ?_⟩
  · simp only [finLpSumDist,
      fun i ↦ (hd i).isPseudometric.isQuasiPseudometric.isPremetric.self x,
      Real.zero_rpow hp0.ne', Finset.sum_const_zero, one_div,
      Real.zero_rpow (inv_ne_zero hp0.ne')]
  · have htri_le : ∀ i : Fin n, d i x z ≤ d i x y + d i y z := fun i ↦
      (hd i).isPseudometric.isQuasiPseudometric.triangle x y z
    have h1 : (∑ i : Fin n, d i x z ^ p) ^ (1 / p) ≤
        (∑ i : Fin n, |d i x y + d i y z| ^ p) ^ (1 / p) := by
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hnn i x z) p)
        (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      rw [abs_of_nonneg (add_nonneg (hnn i x y) (hnn i y z))]
      exact Real.rpow_le_rpow (hnn i x z) (htri_le i) hp0.le
    have h2 := Real.Lp_add_le (Finset.univ : Finset (Fin n)) (fun i ↦ d i x y)
      (fun i ↦ d i y z) hp
    simp only [fun i ↦ abs_of_nonneg (hnn i x y), fun i ↦ abs_of_nonneg (hnn i y z)] at h2
    exact h1.trans h2
  · simp only [finLpSumDist]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(hd i).isPseudometric.symm x y]
  · rw [finLpSumDist, Real.rpow_eq_zero (Finset.sum_nonneg fun i _ ↦
      Real.rpow_nonneg (hnn i x y) p) (one_div_ne_zero hp0.ne')] at h
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), d i x y ^ p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Real.rpow_nonneg (hnn i x y) p).mp h
    have h0 : d 0 x y = 0 :=
      (Real.rpow_eq_zero (hnn 0 x y) hp0.ne').mp (hall 0 (Finset.mem_univ 0))
    exact (hd 0).eq_of_eq_zero h0

/-- Maximum combination of finitely many metrics on `Z` is a metric. -/
theorem isMetricDist_finMaxDist [NeZero n] {d : Fin n → Z → Z → ℝ}
    (hd : ∀ i : Fin n, QuasiUniformity.IsMetricDist (d i)) :
    QuasiUniformity.IsMetricDist (finMaxDist d) := by
  have hnn : ∀ i x y, 0 ≤ d i x y := fun i x y ↦
    (hd i).isPseudometric.isQuasiPseudometric.isPremetric.nonneg x y
  refine ⟨⟨⟨⟨fun x y ↦ le_trans (hnn 0 x y) (Finset.le_sup' (fun i ↦ d i x y)
      (Finset.mem_univ 0)), fun x ↦ ?_⟩, fun x y z ↦ ?_⟩, fun x y ↦ ?_⟩, fun {x y} h ↦ ?_⟩
  · refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [(hd i).isPseudometric.isQuasiPseudometric.isPremetric.self x]
    · exact ((hd 0).isPseudometric.isQuasiPseudometric.isPremetric.self x).symm.trans_le
        (Finset.le_sup' (fun i ↦ d i x x) (Finset.mem_univ 0))
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact ((hd i).isPseudometric.isQuasiPseudometric.triangle x y z).trans (add_le_add
      (Finset.le_sup' (fun j ↦ d j x y) (Finset.mem_univ i))
      (Finset.le_sup' (fun j ↦ d j y z) (Finset.mem_univ i)))
  · refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (Finset.sup'_le _ _ fun i _ ↦ ?_)
    · rw [(hd i).isPseudometric.symm x y]
      exact Finset.le_sup' (fun j ↦ d j y x) (Finset.mem_univ i)
    · rw [(hd i).isPseudometric.symm y x]
      exact Finset.le_sup' (fun j ↦ d j x y) (Finset.mem_univ i)
  · have h0 : d 0 x y ≤ 0 :=
      (Finset.le_sup' (fun i ↦ d i x y) (Finset.mem_univ 0)).trans_eq h
    exact (hd 0).eq_of_eq_zero (le_antisymm h0 (hnn 0 x y))

end FinMetricCombinations

section WeightedVecDoubleInt

variable {X Y : Type*} [MetricSpace X] [AddCommGroup X] [MeasurableSpace X] [MeasurableSpace Y]

/-- Weighted metric-vector-space integral Hausdorff distance (`Eq. (PracGHDistEq3)` in
`Example MetVecSpDist`). -/
@[expose]
noncomputable def weightedVecDoubleIntDist (ν : Measure X) (μ : Measure Y)
    (c : (Y → X) → (Y → X) → X → Y → Y → ℝ) (α β : X → Y → Y → ℝ) (p : ℝ)
    (f g : Y → X) : ℝ :=
  ((∫⁻ z : X × Y × Y,
    (ENNReal.ofReal (α z.1 z.2.1 z.2.2) *
      ENNReal.ofReal |dist z.1 (f z.2.1) - dist z.1 (g z.2.2)| ^ p +
     ENNReal.ofReal (β z.1 z.2.1 z.2.2) *
      ENNReal.ofReal (dist (z.1 - f z.2.1) (z.1 - g z.2.2)) ^ p) *
    ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))).toReal) ^ (1 / p)

/-- Definitional unfolding of `weightedVecDoubleIntDist`. -/
theorem weightedVecDoubleIntDist_def (ν : Measure X) (μ : Measure Y)
    (c : (Y → X) → (Y → X) → X → Y → Y → ℝ) (α β : X → Y → Y → ℝ) (p : ℝ)
    (f g : Y → X) :
    weightedVecDoubleIntDist ν μ c α β p f g =
      ((∫⁻ z : X × Y × Y,
        (ENNReal.ofReal (α z.1 z.2.1 z.2.2) *
          ENNReal.ofReal |dist z.1 (f z.2.1) - dist z.1 (g z.2.2)| ^ p +
         ENNReal.ofReal (β z.1 z.2.1 z.2.2) *
          ENNReal.ofReal (dist (z.1 - f z.2.1) (z.1 - g z.2.2)) ^ p) *
        ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))).toReal) ^ (1 / p) := rfl

/-- Nonnegativity of `weightedVecDoubleIntDist`. -/
theorem weightedVecDoubleIntDist_nonneg (ν : Measure X) (μ : Measure Y)
    (c : (Y → X) → (Y → X) → X → Y → Y → ℝ) (α β : X → Y → Y → ℝ) (p : ℝ) (f g : Y → X) :
    0 ≤ weightedVecDoubleIntDist ν μ c α β p f g :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- Vanishing of `weightedVecDoubleIntDist` when the indicator weight `c f g` is nonpositive. -/
theorem weightedVecDoubleIntDist_self_of_zero {ν : Measure X} {μ : Measure Y}
    {c : (Y → X) → (Y → X) → X → Y → Y → ℝ} {α β : X → Y → Y → ℝ} {p : ℝ} (hp : 0 < p)
    {f g : Y → X} (hc0 : ∀ x y y', c f g x y y' ≤ 0) :
    weightedVecDoubleIntDist ν μ c α β p f g = 0 := by
  have hzero : ∀ z : X × Y × Y, ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) = 0 := fun z ↦
    ENNReal.ofReal_eq_zero.mpr (hc0 z.1 z.2.1 z.2.2)
  simp [weightedVecDoubleIntDist, hzero, inv_ne_zero hp.ne']

/-- Measurability of `(x, y, y') ↦ dist (x - u y) (x - v y')` on `X × Y × Y`. -/
theorem measurable_dist_sub_left [MeasurableSub₂ X]
    (hdist : Measurable fun q : X × X ↦ dist q.1 q.2) {u v : Y → X}
    (hu : Measurable u) (hv : Measurable v) :
    Measurable fun z : X × Y × Y ↦ dist (z.1 - u z.2.1) (z.1 - v z.2.2) :=
  hdist.comp
    ((measurable_fst.sub (hu.comp (measurable_fst.comp measurable_snd))).prodMk
      (measurable_fst.sub (hv.comp (measurable_snd.comp measurable_snd))))

/-- Symmetry of `weightedVecDoubleIntDist` under symmetric `α`, `β`, and `c`. -/
theorem weightedVecDoubleIntDist_comm [MeasurableSub₂ X] {ν : Measure X} {μ : Measure Y} [SFinite μ]
    {c : (Y → X) → (Y → X) → X → Y → Y → ℝ} {α β : X → Y → Y → ℝ} {p : ℝ} {f g : Y → X}
    (hdist : Measurable fun q : X × X ↦ dist q.1 q.2)
    (hf : Measurable f) (hg : Measurable g)
    (hα_m : Measurable fun z : X × Y × Y ↦ α z.1 z.2.1 z.2.2)
    (hβ_m : Measurable fun z : X × Y × Y ↦ β z.1 z.2.1 z.2.2)
    (hcfg : Measurable fun z : X × Y × Y ↦ c f g z.1 z.2.1 z.2.2)
    (hcgf : Measurable fun z : X × Y × Y ↦ c g f z.1 z.2.1 z.2.2)
    (hα_symm : ∀ x y y', α x y' y = α x y y') (hβ_symm : ∀ x y y', β x y' y = β x y y')
    (hc_symm : ∀ x y y', c g f x y' y = c f g x y y') :
    weightedVecDoubleIntDist ν μ c α β p f g = weightedVecDoubleIntDist ν μ c α β p g f := by
  have mkMeas (u v : Y → X) (hu : Measurable u) (hv : Measurable v)
      (hcu : Measurable fun z : X × Y × Y ↦ c u v z.1 z.2.1 z.2.2) :
      Measurable fun z : X × Y × Y ↦
        (ENNReal.ofReal (α z.1 z.2.1 z.2.2) *
          ENNReal.ofReal |dist z.1 (u z.2.1) - dist z.1 (v z.2.2)| ^ p +
         ENNReal.ofReal (β z.1 z.2.1 z.2.2) *
          ENNReal.ofReal (dist (z.1 - u z.2.1) (z.1 - v z.2.2)) ^ p) *
          ENNReal.ofReal (c u v z.1 z.2.1 z.2.2) :=
    ((hα_m.ennreal_ofReal.mul
        ((measurable_abs_dist_sub hdist hu hv).ennreal_ofReal.pow_const p)).add
      (hβ_m.ennreal_ofReal.mul
        ((measurable_dist_sub_left hdist hu hv).ennreal_ofReal.pow_const p))).mul
      hcu.ennreal_ofReal
  have hf_xy := mkMeas f g hf hg hcfg
  have hg_xy := mkMeas g f hg hf hcgf
  rw [weightedVecDoubleIntDist, weightedVecDoubleIntDist,
    lintegral_prod3 ν μ (fun x y y' ↦
      (ENNReal.ofReal (α x y y') * ENNReal.ofReal |dist x (f y) - dist x (g y')| ^ p +
       ENNReal.ofReal (β x y y') * ENNReal.ofReal (dist (x - f y) (x - g y')) ^ p) *
        ENNReal.ofReal (c f g x y y')) hf_xy,
    lintegral_prod3 ν μ (fun x y y' ↦
      (ENNReal.ofReal (α x y y') * ENNReal.ofReal |dist x (g y) - dist x (f y')| ^ p +
       ENNReal.ofReal (β x y y') * ENNReal.ofReal (dist (x - g y) (x - f y')) ^ p) *
        ENNReal.ofReal (c g f x y y')) hg_xy]
  congr 2
  refine lintegral_congr fun x ↦ ?_
  have hx : Measurable fun q : Y × Y ↦
      (ENNReal.ofReal (α x q.1 q.2) * ENNReal.ofReal |dist x (f q.1) - dist x (g q.2)| ^ p +
       ENNReal.ofReal (β x q.1 q.2) * ENNReal.ofReal (dist (x - f q.1) (x - g q.2)) ^ p) *
        ENNReal.ofReal (c f g x q.1 q.2) :=
    hf_xy.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_lintegral_swap hx.aemeasurable]
  refine lintegral_congr fun y' ↦ lintegral_congr fun y ↦ ?_
  rw [abs_sub_comm (dist x (f y)) (dist x (g y')), dist_comm (x - g y') (x - f y),
    hα_symm x y y', hβ_symm x y y', hc_symm x y y']

private lemma lintegral_prod3_withDensity_left {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ν : Measure α} {μ : Measure β} [SFinite μ]
    {w₀ : α → ℝ} (hw : Measurable w₀) {φ : α × β × β → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z : α × β × β, ENNReal.ofReal (w₀ z.1) * φ z ∂(ν.prod (μ.prod μ)) =
      ∫⁻ z : α × β × β, φ z
        ∂((ν.withDensity fun x ↦ ENNReal.ofReal (w₀ x)).prod (μ.prod μ)) := by
  have hφ' : Measurable fun z : α × β × β ↦ ENNReal.ofReal (w₀ z.1) * φ z :=
    (hw.comp measurable_fst).ennreal_ofReal.mul hφ
  rw [lintegral_prod _ hφ'.aemeasurable, lintegral_prod _ hφ.aemeasurable]
  have hinner : Measurable fun x : α ↦ ∫⁻ q : β × β, φ (x, q) ∂(μ.prod μ) :=
    Measurable.lintegral_prod_right' hφ
  rw [lintegral_withDensity_eq_lintegral_mul ν hw.ennreal_ofReal hinner]
  refine lintegral_congr fun x ↦ ?_
  have hφx : Measurable fun q : β × β ↦ φ (x, q) :=
    hφ.comp (measurable_const.prodMk measurable_id)
  dsimp only [Pi.mul_apply]
  exact lintegral_const_mul _ hφx

private lemma fin2_lp_norm_eq (a b : ℝ≥0∞) {p : ℝ} (hp0 : p ≠ 0) :
    (∑ i : Fin 2, |(![a.toReal ^ (1 / p), b.toReal ^ (1 / p)] : Fin 2 → ℝ) i| ^ p) ^
      (1 / p) = (a.toReal + b.toReal) ^ (1 / p) := by
  congr 1
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul ENNReal.toReal_nonneg,
    one_div_mul_cancel hp0, Real.rpow_one, Real.rpow_one]

/-- Repaired triangle inequality for `weightedVecDoubleIntDist` (`Example MetVecSpDist`,
`Eq. (PracGHDistEq3)`, `lines 637–650`) for all `1 ≤ p` when the weights `α, β` depend only on
`x : X` (`α x y y' = α₀ x`, `β x y y' = β₀ x`). -/
theorem weightedVecDoubleIntDist_triangle [MeasurableSub₂ X] {ν : Measure X} {μ : Measure Y}
    [SFinite μ] {c : (Y → X) → (Y → X) → X → Y → Y → ℝ} {α β : X → Y → Y → ℝ} {α₀ β₀ : X → ℝ}
    {p : ℝ} (hp : 1 ≤ p) {f g h : Y → X}
    (hα_eq : ∀ x y y', α x y y' = α₀ x) (hβ_eq : ∀ x y y', β x y y' = β₀ x)
    (hα_m : Measurable α₀) (hβ_m : Measurable β₀)
    (hdist : Measurable fun q : X × X ↦ dist q.1 q.2)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcfg : Measurable fun z : X × Y × Y ↦ c f g z.1 z.2.1 z.2.2)
    (hcfh : Measurable fun z : X × Y × Y ↦ c f h z.1 z.2.1 z.2.2)
    (hchg : Measurable fun z : X × Y × Y ↦ c h g z.1 z.2.1 z.2.2)
    (hc3 : ∀ x y'', ∫⁻ y : Y, ENNReal.ofReal (c f h x y y'') ∂μ ≤ 1)
    (hc4 : ∀ x y'', ∫⁻ y' : Y, ENNReal.ofReal (c h g x y'' y') ∂μ ≤ 1)
    (hc5 : ∀ x y y', ENNReal.ofReal (c f g x y y') ≤
      ∫⁻ y'' : Y, ENNReal.ofReal (c f h x y y'') * ENNReal.ofReal (c h g x y'' y') ∂μ)
    (hfin_fh : (∫⁻ z : X × Y × Y,
      (ENNReal.ofReal (α z.1 z.2.1 z.2.2) *
        ENNReal.ofReal |dist z.1 (f z.2.1) - dist z.1 (h z.2.2)| ^ p +
       ENNReal.ofReal (β z.1 z.2.1 z.2.2) *
        ENNReal.ofReal (dist (z.1 - f z.2.1) (z.1 - h z.2.2)) ^ p) *
      ENNReal.ofReal (c f h z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))) < ⊤)
    (hfin_hg : (∫⁻ z : X × Y × Y,
      (ENNReal.ofReal (α z.1 z.2.1 z.2.2) *
        ENNReal.ofReal |dist z.1 (h z.2.1) - dist z.1 (g z.2.2)| ^ p +
       ENNReal.ofReal (β z.1 z.2.1 z.2.2) *
        ENNReal.ofReal (dist (z.1 - h z.2.1) (z.1 - g z.2.2)) ^ p) *
      ENNReal.ofReal (c h g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))) < ⊤) :
    weightedVecDoubleIntDist ν μ c α β p f g ≤
      weightedVecDoubleIntDist ν μ c α β p f h +
        weightedVecDoubleIntDist ν μ c α β p h g := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let κ₁ : (Y → X) → (Y → X) → X → Y → Y → ℝ := fun u v x y y' ↦ |dist x (u y) - dist x (v y')|
  let κ₂ : (Y → X) → (Y → X) → X → Y → Y → ℝ := fun u v x y y' ↦ dist (x - u y) (x - v y')
  let ν₁ : Measure X := ν.withDensity fun x ↦ ENNReal.ofReal (α₀ x)
  let ν₂ : Measure X := ν.withDensity fun x ↦ ENNReal.ofReal (β₀ x)
  let I₁ (u v : Y → X) : ℝ≥0∞ :=
    ∫⁻ z : X × Y × Y, ENNReal.ofReal (κ₁ u v z.1 z.2.1 z.2.2) ^ p *
      ENNReal.ofReal (c u v z.1 z.2.1 z.2.2) ∂(ν₁.prod (μ.prod μ))
  let I₂ (u v : Y → X) : ℝ≥0∞ :=
    ∫⁻ z : X × Y × Y, ENNReal.ofReal (κ₂ u v z.1 z.2.1 z.2.2) ^ p *
      ENNReal.ofReal (c u v z.1 z.2.1 z.2.2) ∂(ν₂.prod (μ.prod μ))
  have hsplit (u v : Y → X) (hu : Measurable u) (hv : Measurable v)
      (hcu : Measurable fun z : X × Y × Y ↦ c u v z.1 z.2.1 z.2.2) :
      (∫⁻ z : X × Y × Y,
        (ENNReal.ofReal (α z.1 z.2.1 z.2.2) *
          ENNReal.ofReal (κ₁ u v z.1 z.2.1 z.2.2) ^ p +
         ENNReal.ofReal (β z.1 z.2.1 z.2.2) *
          ENNReal.ofReal (κ₂ u v z.1 z.2.1 z.2.2) ^ p) *
        ENNReal.ofReal (c u v z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))) =
      I₁ u v + I₂ u v := by
    have hm₁ : Measurable fun z : X × Y × Y ↦
        ENNReal.ofReal (κ₁ u v z.1 z.2.1 z.2.2) ^ p * ENNReal.ofReal (c u v z.1 z.2.1 z.2.2) :=
      ((measurable_abs_dist_sub hdist hu hv).ennreal_ofReal.pow_const p).mul hcu.ennreal_ofReal
    have hm₂ : Measurable fun z : X × Y × Y ↦
        ENNReal.ofReal (κ₂ u v z.1 z.2.1 z.2.2) ^ p * ENNReal.ofReal (c u v z.1 z.2.1 z.2.2) :=
      ((measurable_dist_sub_left hdist hu hv).ennreal_ofReal.pow_const p).mul hcu.ennreal_ofReal
    have hrew : (fun z : X × Y × Y ↦
        (ENNReal.ofReal (α z.1 z.2.1 z.2.2) *
          ENNReal.ofReal (κ₁ u v z.1 z.2.1 z.2.2) ^ p +
         ENNReal.ofReal (β z.1 z.2.1 z.2.2) *
          ENNReal.ofReal (κ₂ u v z.1 z.2.1 z.2.2) ^ p) *
        ENNReal.ofReal (c u v z.1 z.2.1 z.2.2)) =
        fun z : X × Y × Y ↦
          ENNReal.ofReal (α₀ z.1) *
            (ENNReal.ofReal (κ₁ u v z.1 z.2.1 z.2.2) ^ p *
              ENNReal.ofReal (c u v z.1 z.2.1 z.2.2)) +
          ENNReal.ofReal (β₀ z.1) *
            (ENNReal.ofReal (κ₂ u v z.1 z.2.1 z.2.2) ^ p *
              ENNReal.ofReal (c u v z.1 z.2.1 z.2.2)) := by
      ext z
      rw [hα_eq, hβ_eq, add_mul]
      simp only [mul_assoc]
    have hterm₁ : Measurable fun z : X × Y × Y ↦
        ENNReal.ofReal (α₀ z.1) *
          (ENNReal.ofReal (κ₁ u v z.1 z.2.1 z.2.2) ^ p *
            ENNReal.ofReal (c u v z.1 z.2.1 z.2.2)) :=
      ((hα_m.comp measurable_fst).ennreal_ofReal).mul hm₁
    rw [hrew, lintegral_add_left hterm₁,
      lintegral_prod3_withDensity_left hα_m hm₁, lintegral_prod3_withDensity_left hβ_m hm₂]
  have hfh_sp := hsplit f h hf hh hcfh
  have hhg_sp := hsplit h g hh hg hchg
  have hfg_sp := hsplit f g hf hg hcfg
  have h1_fh_lt : I₁ f h < ⊤ := lt_of_le_of_lt le_self_add (hfh_sp ▸ hfin_fh)
  have h2_fh_lt : I₂ f h < ⊤ := lt_of_le_of_lt le_add_self (hfh_sp ▸ hfin_fh)
  have h1_hg_lt : I₁ h g < ⊤ := lt_of_le_of_lt le_self_add (hhg_sp ▸ hfin_hg)
  have h2_hg_lt : I₂ h g < ⊤ := lt_of_le_of_lt le_add_self (hhg_sp ▸ hfin_hg)
  obtain ⟨h1_fg_lt, htri₁⟩ := lintegral_triple_lp_triangle (κ := κ₁) (f := f) (g := g) (h := h)
    hp (fun _ _ _ _ _ ↦ abs_nonneg _)
    (fun x y y' y'' ↦ abs_sub_le (dist x (f y)) (dist x (h y'')) (dist x (g y')))
    (measurable_abs_dist_sub hdist hf hg) (measurable_abs_dist_sub hdist hf hh)
    (measurable_abs_dist_sub hdist hh hg) hcfg hcfh hchg hc3 hc4 hc5 h1_fh_lt h1_hg_lt
  obtain ⟨h2_fg_lt, htri₂⟩ := lintegral_triple_lp_triangle (κ := κ₂) (f := f) (g := g) (h := h)
    hp (fun _ _ _ _ _ ↦ dist_nonneg)
    (fun x y y' y'' ↦ dist_triangle (x - f y) (x - h y'') (x - g y'))
    (measurable_dist_sub_left hdist hf hg) (measurable_dist_sub_left hdist hf hh)
    (measurable_dist_sub_left hdist hh hg) hcfg hcfh hchg hc3 hc4 hc5 h2_fh_lt h2_hg_lt
  rw [weightedVecDoubleIntDist, weightedVecDoubleIntDist, weightedVecDoubleIntDist,
    hfg_sp, hfh_sp, hhg_sp, ENNReal.toReal_add h1_fg_lt.ne h2_fg_lt.ne,
    ENNReal.toReal_add h1_fh_lt.ne h2_fh_lt.ne, ENNReal.toReal_add h1_hg_lt.ne h2_hg_lt.ne]
  let u : Fin 2 → ℝ := ![(I₁ f h).toReal ^ (1 / p), (I₂ f h).toReal ^ (1 / p)]
  let v : Fin 2 → ℝ := ![(I₁ h g).toReal ^ (1 / p), (I₂ h g).toReal ^ (1 / p)]
  have hp0 : p ≠ 0 := hp_pos.ne'
  have hsum_le : (I₁ f g).toReal + (I₂ f g).toReal ≤ ∑ i : Fin 2, |u i + v i| ^ p := by
    rw [Fin.sum_univ_two]
    have ha : (I₁ f g).toReal ≤ |u 0 + v 0| ^ p := by
      have huv0 : 0 ≤ u 0 + v 0 :=
        add_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      rw [abs_of_nonneg huv0]
      calc
        (I₁ f g).toReal = ((I₁ f g).toReal ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp0, Real.rpow_one]
        _ ≤ (u 0 + v 0) ^ p := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _)
            htri₁ hp_pos.le
    have hb : (I₂ f g).toReal ≤ |u 1 + v 1| ^ p := by
      have huv1 : 0 ≤ u 1 + v 1 :=
        add_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      rw [abs_of_nonneg huv1]
      calc
        (I₂ f g).toReal = ((I₂ f g).toReal ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp0, Real.rpow_one]
        _ ≤ (u 1 + v 1) ^ p := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _)
            htri₂ hp_pos.le
    exact add_le_add ha hb
  have h1 := Real.rpow_le_rpow (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    hsum_le (one_div_nonneg.mpr hp_pos.le)
  have h2 := Real.Lp_add_le (Finset.univ : Finset (Fin 2)) u v hp
  exact h1.trans (h2.trans_eq (by
    rw [fin2_lp_norm_eq (I₁ f h) (I₂ f h) hp0, fin2_lp_norm_eq (I₁ h g) (I₂ h g) hp0]))

/-- Positivity / faithfulness of `weightedVecDoubleIntDist` on continuous functions when
`q(f) ≠ q(g)` and `α, c > 0` under full-support measures. -/
theorem weightedVecDoubleIntDist_pos_of_ne [TopologicalSpace Y] [BorelSpace X]
    [OpensMeasurableSpace Y] [MeasurableSub₂ X] {ν : Measure X} {μ : Measure Y}
    [ν.IsOpenPosMeasure] [μ.IsOpenPosMeasure] [SFinite μ]
    {c : (Y → X) → (Y → X) → X → Y → Y → ℝ} {α β : X → Y → Y → ℝ} {p : ℝ} {f g : Y → X}
    (hf : Continuous f) (hg : Continuous g)
    (hq : closure (Set.range f) ≠ closure (Set.range g))
    (hdist : Measurable fun q : X × X ↦ dist q.1 q.2)
    (hα_m : Measurable fun z : X × Y × Y ↦ α z.1 z.2.1 z.2.2)
    (hβ_m : Measurable fun z : X × Y × Y ↦ β z.1 z.2.1 z.2.2)
    (hcfg : Measurable fun z : X × Y × Y ↦ c f g z.1 z.2.1 z.2.2)
    (hα_pos : ∀ x y y', 0 < α x y y') (hc_pos : ∀ x y y', 0 < c f g x y y')
    (hfin : (∫⁻ z : X × Y × Y,
      (ENNReal.ofReal (α z.1 z.2.1 z.2.2) *
        ENNReal.ofReal |dist z.1 (f z.2.1) - dist z.1 (g z.2.2)| ^ p +
       ENNReal.ofReal (β z.1 z.2.1 z.2.2) *
        ENNReal.ofReal (dist (z.1 - f z.2.1) (z.1 - g z.2.2)) ^ p) *
      ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))) < ⊤) :
    0 < weightedVecDoubleIntDist ν μ c α β p f g := by
  have : Nonempty Y := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hq (by simp [Set.range_eq_empty])
  obtain ⟨x₀, y₀, y'₀, hpt⟩ := exists_witness_of_closure_range_ne hq
  let F : X × Y × Y → ℝ := fun z ↦ |dist z.1 (f z.2.1) - dist z.1 (g z.2.2)|
  have hF_cont : Continuous F :=
    (((continuous_fst.dist (hf.comp (continuous_fst.comp continuous_snd))).sub
      (continuous_fst.dist (hg.comp (continuous_snd.comp continuous_snd))))).abs
  let O : Set (X × Y × Y) := {z | 0 < F z}
  have hO : IsOpen O := isOpen_lt continuous_const hF_cont
  have hmem : (x₀, y₀, y'₀) ∈ O := by
    change 0 < |dist x₀ (f y₀) - dist x₀ (g y'₀)|
    rcases hpt with ⟨h0, hpos⟩ | ⟨hpos, h0⟩ <;> simp [h0, hpos]
  have hφ_meas : Measurable fun z : X × Y × Y ↦
      (ENNReal.ofReal (α z.1 z.2.1 z.2.2) * ENNReal.ofReal (F z) ^ p +
       ENNReal.ofReal (β z.1 z.2.1 z.2.2) *
        ENNReal.ofReal (dist (z.1 - f z.2.1) (z.1 - g z.2.2)) ^ p) *
      ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) :=
    ((hα_m.ennreal_ofReal.mul
        ((measurable_abs_dist_sub hdist hf.measurable
          hg.measurable).ennreal_ofReal.pow_const p)).add
      (hβ_m.ennreal_ofReal.mul
        ((measurable_dist_sub_left hdist hf.measurable hg.measurable).ennreal_ofReal.pow_const
          p))).mul hcfg.ennreal_ofReal
  have hint_pos : 0 < ∫⁻ z : X × Y × Y,
      (ENNReal.ofReal (α z.1 z.2.1 z.2.2) * ENNReal.ofReal (F z) ^ p +
       ENNReal.ofReal (β z.1 z.2.1 z.2.2) *
        ENNReal.ofReal (dist (z.1 - f z.2.1) (z.1 - g z.2.2)) ^ p) *
      ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ)) := by
    refine lintegral_prod3_pos_of_open_point hφ_meas hO hmem fun z hz ↦ ?_
    have hleft : 0 < ENNReal.ofReal (α z.1 z.2.1 z.2.2) * ENNReal.ofReal (F z) ^ p :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hα_pos z.1 z.2.1 z.2.2)).ne'
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hz) ENNReal.ofReal_ne_top).ne'
    exact ENNReal.mul_pos (add_pos_of_pos_of_nonneg hleft zero_le).ne'
      (ENNReal.ofReal_pos.mpr (hc_pos z.1 z.2.1 z.2.2)).ne'
  have htoReal_pos : 0 < (∫⁻ z : X × Y × Y,
      (ENNReal.ofReal (α z.1 z.2.1 z.2.2) * ENNReal.ofReal (F z) ^ p +
       ENNReal.ofReal (β z.1 z.2.1 z.2.2) *
        ENNReal.ofReal (dist (z.1 - f z.2.1) (z.1 - g z.2.2)) ^ p) *
      ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))).toReal :=
    ENNReal.toReal_pos hint_pos.ne' hfin.ne
  exact Real.rpow_pos_of_pos htoReal_pos _

end WeightedVecDoubleInt

end MetVecSpDistSection

end Papers.arxiv_2503_10815

end
