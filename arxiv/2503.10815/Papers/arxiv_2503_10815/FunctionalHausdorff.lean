module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Set-valued metrics and generalized Hausdorff distances", arXiv:2503.10815
(2026-03-11), https://arxiv.org/abs/2503.10815. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2503_10815.DoubleIntegralHausdorff

/-!
# Functional Generalized Hausdorff Semimetrics and Intended-Domain Witnesses

Formalizes `Example FunHausDist` (`Metric.extendedIntHausdorffDist` and its semimetric theorem)
from Section 3.2 of Earnest Akofor, *Set-valued metrics and generalized Hausdorff distances*
(`arXiv:2503.10815`, `2026-03-11`), together with concrete intended-domain metric and semimetric
witnesses on $FS_2(\mathbb{R})$ (`indexedCloseds (Set.univ : Set (Fin 2 → ℝ))`) using Gaussian
measure on $\mathbb{R}$ and uniform counting measure on $\mathrm{Fin}\,2$.

## Main declarations

- `Metric.extendedIntHausdorffDist`, `Metric.extendedIntHausdorffDist_comm`,
  `Metric.extendedIntHausdorffDist_pos_of_ne`, `Metric.isSemimetric_extendedIntHausdorffDist`:
  functional generalized Hausdorff semimetrics $d_{F, G}$ (`Example FunHausDist`).
- `Metric.gaussianMeasureReal`, `Metric.halfCountFin2`, `Metric.fin2IndicatorC`: Gaussian measure
  on $\mathbb{R}$, normalized counting measure on $\mathrm{Fin}\,2$, and pair indicator weight.
- `Metric.doubleIntHausdorffDist_real_finTwo_isMetricDist`,
  `Metric.weightedVecDoubleIntDist_real_finTwo_isMetricDist`,
  `Metric.extendedIntHausdorffDist_real_finTwo_isSemimetric`: non-degenerate intended-domain metric
  and semimetric witnesses on `indexedCloseds (Set.univ : Set (Fin 2 → ℝ))`.

## Source correspondence

- `SvMetricsGenHausDist.tex` (Section 3.2, lines 652–668):
  - `Example 9 (FunHausDist)`, `PracGHDistEq4` (`Metric.extendedIntHausdorffDist`,
    `Metric.extendedIntHausdorffDist_comm`, `Metric.extendedIntHausdorffDist_pos_of_ne`,
    `Metric.isSemimetric_extendedIntHausdorffDist`)
  - Intended-domain witnesses for `Example 7 (DIntHausDist)`, `Example 8 (MetVecSpDist)`,
    and `Example 9 (FunHausDist)` (`Metric.doubleIntHausdorffDist_real_finTwo_isMetricDist`,
    `Metric.weightedVecDoubleIntDist_real_finTwo_isMetricDist`,
    `Metric.extendedIntHausdorffDist_real_finTwo_isSemimetric`)
-/

public section

namespace Papers.arxiv_2503_10815

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### Functional Generalized Hausdorff Semimetrics (`Example FunHausDist`) -/

section FunHausDistSection

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Y]

/-- Extended functional integral Hausdorff distance (`Eq. (PracGHDistEq4)` in
`Example FunHausDist`). -/
@[expose]
noncomputable def extendedIntHausdorffDist (ν : Measure X) (μ : Measure Y)
    (c : (Y → X) → (Y → X) → X → Y → Y → ℝ) (F : ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ)
    (f g : Y → X) : ℝ :=
  F ((∫⁻ z : X × Y × Y,
    ENNReal.ofReal (G (dist z.1 (f z.2.1)) (dist z.1 (g z.2.2)) (dist (f z.2.1) (g z.2.2))) *
    ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))).toReal)

/-- Definitional unfolding of `Metric.extendedIntHausdorffDist`. -/
theorem extendedIntHausdorffDist_def (ν : Measure X) (μ : Measure Y)
    (c : (Y → X) → (Y → X) → X → Y → Y → ℝ) (F : ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ)
    (f g : Y → X) :
    extendedIntHausdorffDist ν μ c F G f g =
      F ((∫⁻ z : X × Y × Y,
        ENNReal.ofReal (G (dist z.1 (f z.2.1)) (dist z.1 (g z.2.2)) (dist (f z.2.1) (g z.2.2))) *
        ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))).toReal) := rfl

/-- Nonnegativity of `extendedIntHausdorffDist` when `F` preserves `[0, ∞)`. -/
theorem extendedIntHausdorffDist_nonneg (ν : Measure X) (μ : Measure Y)
    (c : (Y → X) → (Y → X) → X → Y → Y → ℝ) {F : ℝ → ℝ} (hF : ∀ t, 0 ≤ t → 0 ≤ F t)
    (G : ℝ → ℝ → ℝ → ℝ) (f g : Y → X) :
    0 ≤ extendedIntHausdorffDist ν μ c F G f g :=
  hF _ ENNReal.toReal_nonneg

/-- Vanishing of `extendedIntHausdorffDist` when `F 0 = 0` and `c f g ≤ 0`. -/
theorem extendedIntHausdorffDist_self_of_zero {ν : Measure X} {μ : Measure Y}
    {c : (Y → X) → (Y → X) → X → Y → Y → ℝ} {F : ℝ → ℝ} (hF0 : F 0 = 0)
    (G : ℝ → ℝ → ℝ → ℝ) {f g : Y → X} (hc0 : ∀ x y y', c f g x y y' ≤ 0) :
    extendedIntHausdorffDist ν μ c F G f g = 0 := by
  have hzero : ∀ z : X × Y × Y, ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) = 0 := fun z ↦
    ENNReal.ofReal_eq_zero.mpr (hc0 z.1 z.2.1 z.2.2)
  simp [extendedIntHausdorffDist, hzero, hF0]

private lemma measurable_G_triple (hdist : Measurable fun q : X × X ↦ dist q.1 q.2)
    {G : ℝ → ℝ → ℝ → ℝ} (hG_m : Measurable fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)
    {u v : Y → X} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun z : X × Y × Y ↦
      G (dist z.1 (u z.2.1)) (dist z.1 (v z.2.2)) (dist (u z.2.1) (v z.2.2)) :=
  hG_m.comp
    ((hdist.comp (measurable_fst.prodMk (hu.comp (measurable_fst.comp measurable_snd)))).prodMk
      ((hdist.comp (measurable_fst.prodMk (hv.comp (measurable_snd.comp measurable_snd)))).prodMk
        (hdist.comp
          ((hu.comp (measurable_fst.comp measurable_snd)).prodMk
            (hv.comp (measurable_snd.comp measurable_snd))))))

/-- Symmetry of `extendedIntHausdorffDist` under symmetric `G` and `c`. -/
theorem extendedIntHausdorffDist_comm {ν : Measure X} {μ : Measure Y} [SFinite μ]
    {c : (Y → X) → (Y → X) → X → Y → Y → ℝ} (F : ℝ → ℝ) {G : ℝ → ℝ → ℝ → ℝ}
    {f g : Y → X} (hdist : Measurable fun q : X × X ↦ dist q.1 q.2)
    (hf : Measurable f) (hg : Measurable g)
    (hG_m : Measurable fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)
    (hcfg : Measurable fun z : X × Y × Y ↦ c f g z.1 z.2.1 z.2.2)
    (hcgf : Measurable fun z : X × Y × Y ↦ c g f z.1 z.2.1 z.2.2)
    (hG_symm : ∀ r s t, G r s t = G s r t) (hc_symm : ∀ x y y', c g f x y' y = c f g x y y') :
    extendedIntHausdorffDist ν μ c F G f g = extendedIntHausdorffDist ν μ c F G g f := by
  rw [extendedIntHausdorffDist, extendedIntHausdorffDist]
  have hf_xy : Measurable fun z : X × Y × Y ↦
      ENNReal.ofReal (G (dist z.1 (f z.2.1)) (dist z.1 (g z.2.2)) (dist (f z.2.1) (g z.2.2))) *
        ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) :=
    (measurable_G_triple hdist hG_m hf hg).ennreal_ofReal.mul hcfg.ennreal_ofReal
  have hg_xy : Measurable fun z : X × Y × Y ↦
      ENNReal.ofReal (G (dist z.1 (g z.2.1)) (dist z.1 (f z.2.2)) (dist (g z.2.1) (f z.2.2))) *
        ENNReal.ofReal (c g f z.1 z.2.1 z.2.2) :=
    (measurable_G_triple hdist hG_m hg hf).ennreal_ofReal.mul hcgf.ennreal_ofReal
  rw [lintegral_prod3 ν μ (fun x y y' ↦
        ENNReal.ofReal (G (dist x (f y)) (dist x (g y')) (dist (f y) (g y'))) *
          ENNReal.ofReal (c f g x y y')) hf_xy,
    lintegral_prod3 ν μ (fun x y y' ↦
        ENNReal.ofReal (G (dist x (g y)) (dist x (f y')) (dist (g y) (f y'))) *
          ENNReal.ofReal (c g f x y y')) hg_xy]
  congr 2
  refine lintegral_congr fun x ↦ ?_
  have hx : Measurable fun q : Y × Y ↦
      ENNReal.ofReal (G (dist x (f q.1)) (dist x (g q.2)) (dist (f q.1) (g q.2))) *
        ENNReal.ofReal (c f g x q.1 q.2) :=
    hf_xy.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_lintegral_swap hx.aemeasurable]
  refine lintegral_congr fun y' ↦ lintegral_congr fun y ↦ ?_
  rw [hG_symm (dist x (f y)) (dist x (g y')) (dist (f y) (g y')),
    dist_comm (f y) (g y'), hc_symm x y y']

/-- Positivity / faithfulness of `extendedIntHausdorffDist` on continuous functions under
items 2 and 3 of `Example FunHausDist`. -/
theorem extendedIntHausdorffDist_pos_of_ne [TopologicalSpace Y] [BorelSpace X]
    [OpensMeasurableSpace Y] {ν : Measure X} {μ : Measure Y}
    [ν.IsOpenPosMeasure] [μ.IsOpenPosMeasure] [SFinite μ]
    {c : (Y → X) → (Y → X) → X → Y → Y → ℝ} {F : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    {f g : Y → X} (hf : Continuous f) (hg : Continuous g)
    (hq : closure (Set.range f) ≠ closure (Set.range g))
    (hF_pos : ∀ t, 0 < t → 0 < F t)
    (hG_nn : ∀ r s t, 0 ≤ G r s t)
    (hG_cont : Continuous fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)
    (hG_zero_left : ∀ s t, G 0 s t = 0 → s = 0)
    (hG_zero_right : ∀ r t, G r 0 t = 0 → r = 0)
    (hdist : Measurable fun q : X × X ↦ dist q.1 q.2)
    (hcfg : Measurable fun z : X × Y × Y ↦ c f g z.1 z.2.1 z.2.2)
    (hc_pos : ∀ x y y', 0 < c f g x y y')
    (hfin : (∫⁻ z : X × Y × Y,
      ENNReal.ofReal (G (dist z.1 (f z.2.1)) (dist z.1 (g z.2.2)) (dist (f z.2.1) (g z.2.2))) *
      ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))) < ⊤) :
    0 < extendedIntHausdorffDist ν μ c F G f g := by
  have : Nonempty Y := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hq (by simp [Set.range_eq_empty])
  obtain ⟨x₀, y₀, y'₀, hpt⟩ := exists_witness_of_closure_range_ne hq
  let Φ : X × Y × Y → ℝ :=
    fun z ↦ G (dist z.1 (f z.2.1)) (dist z.1 (g z.2.2)) (dist (f z.2.1) (g z.2.2))
  have hΦ_cont : Continuous Φ :=
    hG_cont.comp
      ((continuous_fst.dist (hf.comp (continuous_fst.comp continuous_snd))).prodMk
        ((continuous_fst.dist (hg.comp (continuous_snd.comp continuous_snd))).prodMk
          ((hf.comp (continuous_fst.comp continuous_snd)).dist
            (hg.comp (continuous_snd.comp continuous_snd)))))
  let O : Set (X × Y × Y) := {z | 0 < Φ z}
  have hO : IsOpen O := isOpen_lt continuous_const hΦ_cont
  have hmem : (x₀, y₀, y'₀) ∈ O := by
    change 0 < G (dist x₀ (f y₀)) (dist x₀ (g y'₀)) (dist (f y₀) (g y'₀))
    refine lt_of_le_of_ne (hG_nn _ _ _) ?_
    intro h0
    rcases hpt with ⟨hd0, hdpos⟩ | ⟨hdpos, hd0⟩
    · rw [hd0] at h0
      exact hdpos.ne' (hG_zero_left _ _ h0.symm)
    · rw [hd0] at h0
      exact hdpos.ne' (hG_zero_right _ _ h0.symm)
  have hφ_meas : Measurable fun z : X × Y × Y ↦
      ENNReal.ofReal (Φ z) * ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) :=
    (measurable_G_triple hdist hG_cont.measurable hf.measurable hg.measurable).ennreal_ofReal.mul
      hcfg.ennreal_ofReal
  have hint_pos : 0 < ∫⁻ z : X × Y × Y,
      ENNReal.ofReal (Φ z) * ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ)) :=
    lintegral_prod3_pos_of_open_point hφ_meas hO hmem fun z hz ↦
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hz).ne'
        (ENNReal.ofReal_pos.mpr (hc_pos z.1 z.2.1 z.2.2)).ne'
  have htoReal_pos : 0 < (∫⁻ z : X × Y × Y,
      ENNReal.ofReal (Φ z) * ENNReal.ofReal (c f g z.1 z.2.1 z.2.2)
        ∂(ν.prod (μ.prod μ))).toReal :=
    ENNReal.toReal_pos hint_pos.ne' hfin.ne
  exact hF_pos _ htoReal_pos

/-- Under the hypotheses of `Example FunHausDist`, `extendedIntHausdorffDist` descends along
`unorderingQuotMap ℱ` to a genuine `Metric.IsSemimetric` on `indexedCloseds ℱ`. -/
theorem isSemimetric_extendedIntHausdorffDist [TopologicalSpace Y] [BorelSpace X]
    [OpensMeasurableSpace Y] {ν : Measure X} {μ : Measure Y}
    [ν.IsOpenPosMeasure] [μ.IsOpenPosMeasure] [SFinite μ]
    (ℱ : Set (Y → X)) (hcont : ∀ f ∈ ℱ, Continuous f)
    (c : (Y → X) → (Y → X) → X → Y → Y → ℝ) (F : ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ)
    (hinv : ∀ f₁ f₂ g₁ g₂ : ℱ,
      unorderingQuotMap ℱ f₁ = unorderingQuotMap ℱ f₂ →
      unorderingQuotMap ℱ g₁ = unorderingQuotMap ℱ g₂ →
      extendedIntHausdorffDist ν μ c F G f₁.1 g₁.1 =
        extendedIntHausdorffDist ν μ c F G f₂.1 g₂.1)
    (hF_nn : ∀ t, 0 ≤ t → 0 ≤ F t) (hF_zero : ∀ t, 0 ≤ t → (F t = 0 ↔ t = 0))
    (hG_nn : ∀ r s t, 0 ≤ G r s t)
    (hG_cont : Continuous fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)
    (hG_zero_left : ∀ s t, G 0 s t = 0 → s = 0)
    (hG_zero_right : ∀ r t, G r 0 t = 0 → r = 0)
    (hG_symm : ∀ r s t, G r s t = G s r t)
    (hdist : Measurable fun q : X × X ↦ dist q.1 q.2)
    (hc_m : ∀ f ∈ ℱ, ∀ g ∈ ℱ, Measurable fun z : X × Y × Y ↦ c f g z.1 z.2.1 z.2.2)
    (hc_self : ∀ f ∈ ℱ, ∀ x y y', c f f x y y' ≤ 0)
    (hc_symm : ∀ f ∈ ℱ, ∀ g ∈ ℱ, ∀ x y y', c g f x y' y = c f g x y y')
    (hc_pos : ∀ f ∈ ℱ, ∀ g ∈ ℱ, closure (Set.range f) ≠ closure (Set.range g) →
      ∀ x y y', 0 < c f g x y y')
    (hfin : ∀ f ∈ ℱ, ∀ g ∈ ℱ, (∫⁻ z : X × Y × Y,
      ENNReal.ofReal (G (dist z.1 (f z.2.1)) (dist z.1 (g z.2.2)) (dist (f z.2.1) (g z.2.2))) *
      ENNReal.ofReal (c f g z.1 z.2.1 z.2.2) ∂(ν.prod (μ.prod μ))) < ⊤) :
    IsSemimetric (quotientMetricOfParam ℱ fun f g ↦
      extendedIntHausdorffDist ν μ c F G f.1 g.1) := by
  rw [isSemimetric_iff]
  refine ⟨fun A B ↦ extendedIntHausdorffDist_nonneg ν μ c hF_nn G _ _, fun A B ↦ ?_, fun A B ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := surjective_unorderingQuotMap ℱ A
    obtain ⟨g, rfl⟩ := surjective_unorderingQuotMap ℱ B
    rw [quotientMetricOfParam_apply hinv f g]
    refine ⟨fun h0 ↦ ?_, fun hEq ↦ ?_⟩
    · by_contra hne
      have hq : closure (Set.range f.1) ≠ closure (Set.range g.1) := fun hc ↦
        hne (Subtype.ext (Closeds.ext (by simpa [coe_unorderingQuotMap] using hc)))
      have hpos := extendedIntHausdorffDist_pos_of_ne (hcont f.1 f.2) (hcont g.1 g.2) hq
        (fun t ht ↦ lt_of_le_of_ne (hF_nn t ht.le) fun h ↦ ht.ne' ((hF_zero t ht.le).mp h.symm))
        hG_nn hG_cont hG_zero_left hG_zero_right hdist (hc_m f.1 f.2 g.1 g.2)
        (hc_pos f.1 f.2 g.1 g.2 hq) (hfin f.1 f.2 g.1 g.2)
      exact hpos.ne' h0
    · rw [hinv f f g f rfl hEq.symm]
      exact extendedIntHausdorffDist_self_of_zero ((hF_zero 0 le_rfl).mpr rfl) G
        (hc_self f.1 f.2)
  · obtain ⟨f, rfl⟩ := surjective_unorderingQuotMap ℱ A
    obtain ⟨g, rfl⟩ := surjective_unorderingQuotMap ℱ B
    rw [quotientMetricOfParam_apply hinv f g, quotientMetricOfParam_apply hinv g f]
    exact extendedIntHausdorffDist_comm F hdist (hcont f.1 f.2).measurable
      (hcont g.1 g.2).measurable hG_cont.measurable (hc_m f.1 f.2 g.1 g.2)
      (hc_m g.1 g.2 f.1 f.2) hG_symm (hc_symm f.1 f.2 g.1 g.2)

end FunHausDistSection

/-! ### Non-Degenerate Intended-Domain Witnesses on `ℝ` and `Fin 2` -/

section GaussianFinTwoWitnesses

/-- Gaussian-weighted Lebesgue measure $e^{-x^2}\,dx$ on `ℝ`. -/
@[expose]
noncomputable def gaussianMeasureReal : Measure ℝ :=
  weightedMeasure (volume : Measure ℝ) (fun x : ℝ ↦ Real.exp (-x ^ 2))

/-- Definitional unfolding of `Metric.gaussianMeasureReal`. -/
theorem gaussianMeasureReal_def :
    gaussianMeasureReal = weightedMeasure (volume : Measure ℝ) (fun x : ℝ ↦ Real.exp (-x ^ 2)) :=
  rfl

private lemma isOpenPosMeasure_gaussianMeasureReal : gaussianMeasureReal.IsOpenPosMeasure :=
  isOpenPosMeasure_weightedMeasure (by fun_prop) (fun x ↦ Real.exp_pos _)

private lemma isFiniteMeasure_gaussianMeasureReal : IsFiniteMeasure gaussianMeasureReal := by
  refine ⟨weightedMeasure_univ_lt_top ?_⟩
  simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one

/-- Uniform probability counting measure `(1/2) • Measure.count` on `Fin 2`. -/
@[expose]
noncomputable def halfCountFin2 : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.count

/-- Definitional unfolding of `Metric.halfCountFin2`. -/
theorem halfCountFin2_def : halfCountFin2 = (1 / 2 : ℝ≥0∞) • Measure.count := rfl

private lemma halfCountFin2_univ : halfCountFin2 Set.univ = 1 := by
  rw [halfCountFin2, smul_apply, smul_eq_mul, Measure.count_univ]
  simp only [ENat.card_eq_coe_natCard, Nat.card_fin, Nat.cast_ofNat, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma isFiniteMeasure_halfCountFin2 : IsFiniteMeasure halfCountFin2 :=
  ⟨halfCountFin2_univ ▸ ENNReal.one_lt_top⟩

private lemma isOpenPosMeasure_halfCountFin2 : halfCountFin2.IsOpenPosMeasure := by
  refine ⟨fun U _ hUne ↦ ?_⟩
  obtain ⟨i, hi⟩ := hUne
  exact (lt_of_lt_of_le (by simp [halfCountFin2])
    (measure_mono (μ := halfCountFin2) (Set.singleton_subset_iff.mpr hi))).ne'

private lemma lintegral_halfCountFin2 (φ : Fin 2 → ℝ≥0∞) :
    ∫⁻ y : Fin 2, φ y ∂halfCountFin2 = (1 / 2 : ℝ≥0∞) * (φ 0 + φ 1) := by
  rw [halfCountFin2, lintegral_smul_measure, lintegral_count, tsum_fintype, Fin.sum_univ_two]
  simp [smul_eq_mul]

/-- Pairwise indicator weight `c_{fg}` on `Fin 2 → ℝ` equal to `0` when `q(f) = q(g)` and `1`
otherwise. -/
@[expose]
noncomputable def fin2IndicatorC (f g : Fin 2 → ℝ) (_ : ℝ) (_ _ : Fin 2) : ℝ := by
  classical
  exact if closure (Set.range f) = closure (Set.range g) then 0 else 1

/-- Definitional unfolding of `Metric.fin2IndicatorC`. -/
theorem fin2IndicatorC_def (f g : Fin 2 → ℝ) (x : ℝ) (y y' : Fin 2) :
    fin2IndicatorC f g x y y' = by
      classical
      exact if closure (Set.range f) = closure (Set.range g) then 0 else 1 := rfl

private lemma fin2IndicatorC_meas (f g : Fin 2 → ℝ) :
    Measurable fun z : ℝ × Fin 2 × Fin 2 ↦ fin2IndicatorC f g z.1 z.2.1 z.2.2 :=
  measurable_const

private lemma fin2IndicatorC_symm (f g : Fin 2 → ℝ) (x : ℝ) (y y' : Fin 2) :
    fin2IndicatorC g f x y' y = fin2IndicatorC f g x y y' := by
  classical
  simp [fin2IndicatorC, eq_comm]

private lemma fin2IndicatorC_self (f : Fin 2 → ℝ) (x : ℝ) (y y' : Fin 2) :
    fin2IndicatorC f f x y y' ≤ 0 := by
  classical
  simp [fin2IndicatorC]

private lemma fin2IndicatorC_hc34 (u v : Fin 2 → ℝ) (x : ℝ) (y₀ : Fin 2) :
    (∫⁻ y : Fin 2, ENNReal.ofReal (fin2IndicatorC u v x y y₀) ∂halfCountFin2 ≤ 1) ∧
    (∫⁻ y' : Fin 2, ENNReal.ofReal (fin2IndicatorC u v x y₀ y') ∂halfCountFin2 ≤ 1) := by
  classical
  have hle : ∀ a b : Fin 2, ENNReal.ofReal (fin2IndicatorC u v x a b) ≤ 1 := fun a b ↦ by
    dsimp only [fin2IndicatorC]
    split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · refine (lintegral_mono fun y ↦ hle y y₀).trans_eq ?_
    simp [halfCountFin2_univ]
  · refine (lintegral_mono fun y' ↦ hle y₀ y').trans_eq ?_
    simp [halfCountFin2_univ]

private lemma range_finTwo_eq_cases {u v : Fin 2 → ℝ}
    (h : closure (Set.range u) = closure (Set.range v)) :
    (u 0 = v 0 ∧ u 1 = v 1) ∨ (u 0 = v 1 ∧ u 1 = v 0) := by
  have hr : Set.range u = Set.range v := by
    simpa only [(Set.finite_range u).isCompact.isClosed.closure_eq,
      (Set.finite_range v).isCompact.isClosed.closure_eq] using h
  have hu0 : u 0 = v 0 ∨ u 0 = v 1 := by
    have h0 : u 0 ∈ Set.range v := hr ▸ Set.mem_range_self 0
    simpa [Fin.exists_fin_two, eq_comm] using h0
  have hu1 : u 1 = v 0 ∨ u 1 = v 1 := by
    have h1 : u 1 ∈ Set.range v := hr ▸ Set.mem_range_self 1
    simpa [Fin.exists_fin_two, eq_comm] using h1
  have hv0 : v 0 = u 0 ∨ v 0 = u 1 := by
    have h0' : v 0 ∈ Set.range u := hr.symm ▸ Set.mem_range_self 0
    simpa [Fin.exists_fin_two, eq_comm] using h0'
  have hv1 : v 1 = u 0 ∨ v 1 = u 1 := by
    have h1' : v 1 ∈ Set.range u := hr.symm ▸ Set.mem_range_self 1
    simpa [Fin.exists_fin_two, eq_comm] using h1'
  rcases hu0 with h00 | h01 <;> rcases hu1 with h10 | h11
  · rcases hv1 with h2 | h2
    · exact Or.inr ⟨h2.symm, h10⟩
    · exact Or.inl ⟨h00, h2.symm⟩
  · exact Or.inl ⟨h00, h11⟩
  · exact Or.inr ⟨h01, h10⟩
  · rcases hv0 with h2 | h2
    · exact Or.inl ⟨h2.symm, h11⟩
    · exact Or.inr ⟨h01, h2.symm⟩

private lemma lintegral_prod3_finTwo_invariant (Φ : ℝ → ℝ → ℝ → ℝ≥0∞)
    (hΦ : ∀ (u v : Fin 2 → ℝ), Measurable fun z : ℝ × Fin 2 × Fin 2 ↦ Φ z.1 (u z.2.1) (v z.2.2))
    {f₁ f₂ g₁ g₂ : Fin 2 → ℝ} (hf : closure (Set.range f₁) = closure (Set.range f₂))
    (hg : closure (Set.range g₁) = closure (Set.range g₂)) :
    let _ := isFiniteMeasure_gaussianMeasureReal
    let _ := isFiniteMeasure_halfCountFin2
    ∫⁻ z : ℝ × Fin 2 × Fin 2, Φ z.1 (f₁ z.2.1) (g₁ z.2.2)
      ∂(gaussianMeasureReal.prod (halfCountFin2.prod halfCountFin2)) =
    ∫⁻ z : ℝ × Fin 2 × Fin 2, Φ z.1 (f₂ z.2.1) (g₂ z.2.2)
      ∂(gaussianMeasureReal.prod (halfCountFin2.prod halfCountFin2)) := by
  have := isFiniteMeasure_gaussianMeasureReal
  have := isFiniteMeasure_halfCountFin2
  rw [lintegral_prod3 gaussianMeasureReal halfCountFin2 (fun x y y' ↦ Φ x (f₁ y) (g₁ y'))
      (hΦ f₁ g₁),
    lintegral_prod3 gaussianMeasureReal halfCountFin2 (fun x y y' ↦ Φ x (f₂ y) (g₂ y'))
      (hΦ f₂ g₂)]
  refine lintegral_congr fun x ↦ ?_
  simp only [lintegral_halfCountFin2]
  rcases range_finTwo_eq_cases hf with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    rcases range_finTwo_eq_cases hg with ⟨k0, k1⟩ | ⟨k0, k1⟩
  · rw [h0, h1, k0, k1]
  · rw [h0, h1, k0, k1, add_comm (Φ x (f₂ 0) (g₂ 1)), add_comm (Φ x (f₂ 1) (g₂ 1))]
  · rw [h0, h1, k0, k1, add_comm ((1 / 2 : ℝ≥0∞) * _)]
  · rw [h0, h1, k0, k1, add_comm ((1 / 2 : ℝ≥0∞) * _),
      add_comm (Φ x (f₂ 1) (g₂ 1)), add_comm (Φ x (f₂ 0) (g₂ 1))]

private lemma lintegral_prod3_finTwo_lt_top {φ : ℝ × Fin 2 × Fin 2 → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hle : ∀ z, φ z ≤ C) :
    (∫⁻ z : ℝ × Fin 2 × Fin 2, φ z
      ∂(gaussianMeasureReal.prod (halfCountFin2.prod halfCountFin2))) < ⊤ := by
  have := isFiniteMeasure_gaussianMeasureReal
  have := isFiniteMeasure_halfCountFin2
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) (measure_lt_top _ Set.univ)

private lemma dist_finTwo_bdd (f g : Fin 2 → ℝ) (x : ℝ) (y y' : Fin 2) :
    |dist x (f y) - dist x (g y')| ≤
        Finset.sup' Finset.univ Finset.univ_nonempty
          (fun p : Fin 2 × Fin 2 ↦ dist (f p.1) (g p.2)) ∧
      dist (x - f y) (x - g y') ≤
        Finset.sup' Finset.univ Finset.univ_nonempty
          (fun p : Fin 2 × Fin 2 ↦ dist (f p.1) (g p.2)) := by
  have h1 : |dist x (f y) - dist x (g y')| ≤ dist (f y) (g y') := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith [dist_triangle x (g y') (f y), dist_comm (g y') (f y)],
      by linarith [dist_triangle x (f y) (g y')]⟩
  have h2 : dist (x - f y) (x - g y') = dist (f y) (g y') := by
    rw [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev, ← dist_eq_norm]
  have hsup : dist (f y) (g y') ≤
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun p : Fin 2 × Fin 2 ↦ dist (f p.1) (g p.2)) :=
    Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦ dist (f p.1) (g p.2)) (Finset.mem_univ (y, y'))
  exact ⟨h1.trans hsup, h2 ▸ hsup⟩

private lemma finTwo_doubleInt_lt_top {p : ℝ} (hp : 0 < p) (f g : Fin 2 → ℝ) :
    (∫⁻ z : ℝ × Fin 2 × Fin 2,
      ENNReal.ofReal |dist z.1 (f z.2.1) - dist z.1 (g z.2.2)| ^ p *
        ENNReal.ofReal (fin2IndicatorC f g z.1 z.2.1 z.2.2)
      ∂(gaussianMeasureReal.prod (halfCountFin2.prod halfCountFin2))) < ⊤ := by
  let M := Finset.sup' Finset.univ Finset.univ_nonempty
    (fun q : Fin 2 × Fin 2 ↦ dist (f q.1) (g q.2))
  refine lintegral_prod3_finTwo_lt_top (C := ENNReal.ofReal M ^ p * 1)
    (ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top).ne
      ENNReal.one_ne_top) fun z ↦ ?_
  have hc1 : ENNReal.ofReal (fin2IndicatorC f g z.1 z.2.1 z.2.2) ≤ 1 := by
    classical dsimp only [fin2IndicatorC]; split_ifs <;> simp
  exact mul_le_mul (ENNReal.rpow_le_rpow
    (ENNReal.ofReal_le_ofReal (dist_finTwo_bdd f g z.1 z.2.1 z.2.2).1) hp.le) hc1
    zero_le zero_le

private lemma finTwo_quotientMetric_isMetricDist (d : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
    (hnn : ∀ f g, 0 ≤ d f g) (hcomm : ∀ f g, d f g = d g f)
    (hzero : ∀ f g, closure (Set.range f) = closure (Set.range g) → d f g = 0)
    (hinv_l : ∀ f h g, closure (Set.range f) = closure (Set.range h) → d h g = d f g)
    (hinv_r : ∀ f h g, closure (Set.range h) = closure (Set.range g) → d f h = d f g)
    (htri : ∀ f g h, closure (Set.range f) ≠ closure (Set.range h) →
      closure (Set.range h) ≠ closure (Set.range g) → d f g ≤ d f h + d h g)
    (hpos : ∀ f g, closure (Set.range f) ≠ closure (Set.range g) → 0 < d f g) :
    QuasiUniformity.IsMetricDist
      (quotientMetricOfParam (Set.univ : Set (Fin 2 → ℝ)) fun f g ↦ d f.1 g.1) := by
  let d' : ↑(Set.univ : Set (Fin 2 → ℝ)) → ↑(Set.univ : Set (Fin 2 → ℝ)) → ℝ :=
    fun f g ↦ d f.1 g.1
  have hps : QuasiUniformity.IsPseudometric d' := by
    refine ⟨⟨⟨fun f g ↦ hnn f.1 g.1, fun f ↦ hzero f.1 f.1 rfl⟩, fun f h g ↦ ?_⟩,
      fun f g ↦ hcomm f.1 g.1⟩
    by_cases hfg : closure (Set.range f.1) = closure (Set.range g.1)
    · rw [show d' f g = 0 from hzero f.1 g.1 hfg]
      exact add_nonneg (hnn f.1 h.1) (hnn h.1 g.1)
    · by_cases hfh : closure (Set.range f.1) = closure (Set.range h.1)
      · rw [show d' f g = d' h g from (hinv_l f.1 h.1 g.1 hfh).symm]
        exact le_add_of_nonneg_left (hnn f.1 h.1)
      · by_cases hhg : closure (Set.range h.1) = closure (Set.range g.1)
        · rw [show d' f g = d' f h from (hinv_r f.1 h.1 g.1 hhg).symm]
          exact le_add_of_nonneg_right (hnn h.1 g.1)
        · exact htri f.1 g.1 h.1 hfh hhg
  have hfaith : ∀ f g : ↑(Set.univ : Set (Fin 2 → ℝ)),
      d' f g = 0 ↔ unorderingQuotMap Set.univ f = unorderingQuotMap Set.univ g := by
    intro f g
    constructor
    · intro h0
      by_contra hne
      have hq : closure (Set.range f.1) ≠ closure (Set.range g.1) := fun hc ↦
        hne (Subtype.ext (Closeds.ext (by simpa [coe_unorderingQuotMap] using hc)))
      exact (hpos f.1 g.1 hq).ne' h0
    · intro hEq
      have hq : closure (Set.range f.1) = closure (Set.range g.1) := by
        simpa [coe_unorderingQuotMap] using congrArg (fun C : indexedCloseds _ ↦ (C.1 : Set ℝ)) hEq
      exact hzero f.1 g.1 hq
  exact ((pullback_quotientMetric_iff (Set.univ : Set (Fin 2 → ℝ))).2 d' hps hfaith).1

/-- Concrete non-degenerate intended-domain metric witness for `Example DIntHausDist` on
`indexedCloseds (Set.univ : Set (Fin 2 → ℝ))` ($FS_2(\mathbb{R})$) with Gaussian `ν` on `ℝ` and
uniform `μ` on `Fin 2`. -/
theorem doubleIntHausdorffDist_real_finTwo_isMetricDist {p : ℝ} (hp : 1 ≤ p) :
    QuasiUniformity.IsMetricDist
      (quotientMetricOfParam (Set.univ : Set (Fin 2 → ℝ)) fun f g ↦
        doubleIntHausdorffDist gaussianMeasureReal halfCountFin2 fin2IndicatorC p f.1 g.1) := by
  have := isOpenPosMeasure_gaussianMeasureReal
  have := isOpenPosMeasure_halfCountFin2
  have := isFiniteMeasure_gaussianMeasureReal
  have := isFiniteMeasure_halfCountFin2
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hdist : Measurable fun q : ℝ × ℝ ↦ dist q.1 q.2 := continuous_dist.measurable
  refine finTwo_quotientMetric_isMetricDist
    (doubleIntHausdorffDist gaussianMeasureReal halfCountFin2 fin2IndicatorC p)
    (doubleIntHausdorffDist_nonneg _ _ _ _)
    (fun f g ↦ doubleIntHausdorffDist_comm hdist (measurable_of_finite _) (measurable_of_finite _)
      (fin2IndicatorC_meas f g) (fin2IndicatorC_meas g f) (fin2IndicatorC_symm f g))
    (fun f g hq ↦ doubleIntHausdorffDist_self_of_zero hp_pos fun x y y' ↦ by
      classical simp [fin2IndicatorC, hq])
    (fun f h g hfh ↦ ?_) (fun f h g hhg ↦ ?_) (fun f g h hfh hhg ↦ ?_) (fun f g hq ↦ ?_)
  · rw [doubleIntHausdorffDist_def, doubleIntHausdorffDist_def]
    congr 2
    have hc_eq : fin2IndicatorC h g = fin2IndicatorC f g := by
      funext x y y'; classical simp [fin2IndicatorC, hfh]
    rw [hc_eq]
    exact lintegral_prod3_finTwo_invariant
      (fun x a b ↦ ENNReal.ofReal |dist x a - dist x b| ^ p *
        ENNReal.ofReal (fin2IndicatorC f g 0 0 0))
      (fun u v ↦ ((measurable_abs_dist_sub hdist (measurable_of_finite _)
        (measurable_of_finite _)).ennreal_ofReal.pow_const p).mul measurable_const)
      hfh.symm rfl
  · rw [doubleIntHausdorffDist_def, doubleIntHausdorffDist_def]
    congr 2
    have hc_eq : fin2IndicatorC f h = fin2IndicatorC f g := by
      funext x y y'; classical simp [fin2IndicatorC, hhg]
    rw [hc_eq]
    exact lintegral_prod3_finTwo_invariant
      (fun x a b ↦ ENNReal.ofReal |dist x a - dist x b| ^ p *
        ENNReal.ofReal (fin2IndicatorC f g 0 0 0))
      (fun u v ↦ ((measurable_abs_dist_sub hdist (measurable_of_finite _)
        (measurable_of_finite _)).ennreal_ofReal.pow_const p).mul measurable_const)
      rfl hhg
  · refine doubleIntHausdorffDist_triangle hp hdist (measurable_of_finite _)
      (measurable_of_finite _) (measurable_of_finite _)
      (fin2IndicatorC_meas f g) (fin2IndicatorC_meas f h)
      (fin2IndicatorC_meas h g) (fun x y'' ↦ (fin2IndicatorC_hc34 f h x y'').1)
      (fun x y'' ↦ (fin2IndicatorC_hc34 h g x y'').2) (fun x y y' ↦ by
        classical simp [fin2IndicatorC, hfh, hhg, halfCountFin2_univ]; split_ifs <;> norm_num)
      (finTwo_doubleInt_lt_top hp_pos f h) (finTwo_doubleInt_lt_top hp_pos h g)
  · exact doubleIntHausdorffDist_pos_of_ne continuous_of_discreteTopology
      continuous_of_discreteTopology hq hdist (fin2IndicatorC_meas f g)
      (fun x y y' ↦ by classical simp [fin2IndicatorC, hq]) (finTwo_doubleInt_lt_top hp_pos f g)

private lemma finTwo_weightedVec_lt_top {p : ℝ} (hp : 0 < p) (f g : Fin 2 → ℝ) :
    (∫⁻ z : ℝ × Fin 2 × Fin 2,
      (ENNReal.ofReal (1 : ℝ) * ENNReal.ofReal |dist z.1 (f z.2.1) - dist z.1 (g z.2.2)| ^ p +
       ENNReal.ofReal (1 : ℝ) * ENNReal.ofReal (dist (z.1 - f z.2.1) (z.1 - g z.2.2)) ^ p) *
      ENNReal.ofReal (fin2IndicatorC f g z.1 z.2.1 z.2.2)
      ∂(gaussianMeasureReal.prod (halfCountFin2.prod halfCountFin2))) < ⊤ := by
  let M := Finset.sup' Finset.univ Finset.univ_nonempty
    (fun q : Fin 2 × Fin 2 ↦ dist (f q.1) (g q.2))
  refine lintegral_prod3_finTwo_lt_top (C := (ENNReal.ofReal M ^ p + ENNReal.ofReal M ^ p) * 1)
    (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
      ⟨(ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top).ne,
       (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top).ne⟩)
      ENNReal.one_ne_top) fun z ↦ ?_
  have hc1 : ENNReal.ofReal (fin2IndicatorC f g z.1 z.2.1 z.2.2) ≤ 1 := by
    classical dsimp only [fin2IndicatorC]; split_ifs <;> simp
  have hbd := dist_finTwo_bdd f g z.1 z.2.1 z.2.2
  refine mul_le_mul (add_le_add ?_ ?_) hc1 zero_le zero_le
  · simpa using ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hbd.1) hp.le
  · simpa using ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hbd.2) hp.le

/-- Concrete non-degenerate intended-domain metric witness for `Example MetVecSpDist` on
`indexedCloseds (Set.univ : Set (Fin 2 → ℝ))`. -/
theorem weightedVecDoubleIntDist_real_finTwo_isMetricDist {p : ℝ} (hp : 1 ≤ p) :
    QuasiUniformity.IsMetricDist
      (quotientMetricOfParam (Set.univ : Set (Fin 2 → ℝ)) fun f g ↦
        weightedVecDoubleIntDist gaussianMeasureReal halfCountFin2 fin2IndicatorC
          (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) p f.1 g.1) := by
  have := isOpenPosMeasure_gaussianMeasureReal
  have := isOpenPosMeasure_halfCountFin2
  have := isFiniteMeasure_gaussianMeasureReal
  have := isFiniteMeasure_halfCountFin2
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hdist : Measurable fun q : ℝ × ℝ ↦ dist q.1 q.2 := continuous_dist.measurable
  refine finTwo_quotientMetric_isMetricDist
    (weightedVecDoubleIntDist gaussianMeasureReal halfCountFin2 fin2IndicatorC
      (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) p)
    (weightedVecDoubleIntDist_nonneg _ _ _ _ _ _)
    (fun f g ↦ weightedVecDoubleIntDist_comm hdist (measurable_of_finite _) (measurable_of_finite _)
      measurable_const measurable_const (fin2IndicatorC_meas f g) (fin2IndicatorC_meas g f)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fin2IndicatorC_symm f g))
    (fun f g hq ↦ weightedVecDoubleIntDist_self_of_zero hp_pos fun x y y' ↦ by
      classical simp [fin2IndicatorC, hq])
    (fun f h g hfh ↦ ?_) (fun f h g hhg ↦ ?_) (fun f g h hfh hhg ↦ ?_) (fun f g hq ↦ ?_)
  · rw [weightedVecDoubleIntDist_def, weightedVecDoubleIntDist_def]
    congr 2
    have hc_eq : fin2IndicatorC h g = fin2IndicatorC f g := by
      funext x y y'; classical simp [fin2IndicatorC, hfh]
    rw [hc_eq]
    exact lintegral_prod3_finTwo_invariant
      (fun x a b ↦ (ENNReal.ofReal 1 * ENNReal.ofReal |dist x a - dist x b| ^ p +
        ENNReal.ofReal 1 * ENNReal.ofReal (dist (x - a) (x - b)) ^ p) *
        ENNReal.ofReal (fin2IndicatorC f g 0 0 0))
      (fun u v ↦ (((measurable_const.mul
          ((measurable_abs_dist_sub hdist (measurable_of_finite _)
            (measurable_of_finite _)).ennreal_ofReal.pow_const p)).add
        (measurable_const.mul
          ((measurable_dist_sub_left hdist (measurable_of_finite _)
            (measurable_of_finite _)).ennreal_ofReal.pow_const p))).mul measurable_const))
      hfh.symm rfl
  · rw [weightedVecDoubleIntDist_def, weightedVecDoubleIntDist_def]
    congr 2
    have hc_eq : fin2IndicatorC f h = fin2IndicatorC f g := by
      funext x y y'; classical simp [fin2IndicatorC, hhg]
    rw [hc_eq]
    exact lintegral_prod3_finTwo_invariant
      (fun x a b ↦ (ENNReal.ofReal 1 * ENNReal.ofReal |dist x a - dist x b| ^ p +
        ENNReal.ofReal 1 * ENNReal.ofReal (dist (x - a) (x - b)) ^ p) *
        ENNReal.ofReal (fin2IndicatorC f g 0 0 0))
      (fun u v ↦ (((measurable_const.mul
          ((measurable_abs_dist_sub hdist (measurable_of_finite _)
            (measurable_of_finite _)).ennreal_ofReal.pow_const p)).add
        (measurable_const.mul
          ((measurable_dist_sub_left hdist (measurable_of_finite _)
            (measurable_of_finite _)).ennreal_ofReal.pow_const p))).mul measurable_const))
      rfl hhg
  · refine weightedVecDoubleIntDist_triangle hp (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      measurable_const measurable_const hdist (measurable_of_finite _) (measurable_of_finite _)
      (measurable_of_finite _) (fin2IndicatorC_meas f g) (fin2IndicatorC_meas f h)
      (fin2IndicatorC_meas h g) (fun x y'' ↦ (fin2IndicatorC_hc34 f h x y'').1)
      (fun x y'' ↦ (fin2IndicatorC_hc34 h g x y'').2) (fun x y y' ↦ by
        classical simp [fin2IndicatorC, hfh, hhg, halfCountFin2_univ]; split_ifs <;> norm_num)
      (finTwo_weightedVec_lt_top hp_pos f h) (finTwo_weightedVec_lt_top hp_pos h g)
  · exact weightedVecDoubleIntDist_pos_of_ne continuous_of_discreteTopology
      continuous_of_discreteTopology hq hdist measurable_const measurable_const
      (fin2IndicatorC_meas f g) (fun _ _ _ ↦ zero_lt_one)
      (fun x y y' ↦ by classical simp [fin2IndicatorC, hq]) (finTwo_weightedVec_lt_top hp_pos f g)

/-- Concrete non-degenerate intended-domain semimetric witness for `Example FunHausDist` on
`indexedCloseds (Set.univ : Set (Fin 2 → ℝ))`, with `F = Real.sqrt` and
`G r s t = |r - s| + |t|`. -/
theorem extendedIntHausdorffDist_real_finTwo_isSemimetric :
    IsSemimetric (quotientMetricOfParam (Set.univ : Set (Fin 2 → ℝ)) fun f g ↦
      extendedIntHausdorffDist gaussianMeasureReal halfCountFin2 fin2IndicatorC
        Real.sqrt (fun r s t ↦ |r - s| + |t|) f.1 g.1) := by
  have := isOpenPosMeasure_gaussianMeasureReal
  have := isOpenPosMeasure_halfCountFin2
  have := isFiniteMeasure_gaussianMeasureReal
  have := isFiniteMeasure_halfCountFin2
  have hdist : Measurable fun q : ℝ × ℝ ↦ dist q.1 q.2 := continuous_dist.measurable
  let G : ℝ → ℝ → ℝ → ℝ := fun r s t ↦ |r - s| + |t|
  have hG_cont : Continuous fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2 :=
    (continuous_abs.comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).add
      (continuous_abs.comp (continuous_snd.comp continuous_snd))
  refine isSemimetric_extendedIntHausdorffDist (Set.univ : Set (Fin 2 → ℝ))
    (fun _ _ ↦ continuous_of_discreteTopology) fin2IndicatorC Real.sqrt G ?_
    (fun _ _ ↦ Real.sqrt_nonneg _) (fun t ht ↦ Real.sqrt_eq_zero ht)
    (fun r s t ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hG_cont
    (fun s t h ↦ by
      have h0 : |0 - s| = 0 := le_antisymm (by linarith [abs_nonneg t]) (abs_nonneg _)
      simpa using h0)
    (fun r t h ↦ by
      have h0 : |r - 0| = 0 := le_antisymm (by linarith [abs_nonneg t]) (abs_nonneg _)
      simpa using h0)
    (fun r s t ↦ by simp [G, abs_sub_comm]) hdist
    (fun f _ g _ ↦ fin2IndicatorC_meas f g) (fun f _ ↦ fin2IndicatorC_self f)
    (fun f _ g _ ↦ fin2IndicatorC_symm f g)
    (fun f _ g _ hq x y y' ↦ by classical simp [fin2IndicatorC, hq]) ?_
  · intro f₁ f₂ g₁ g₂ hf hg
    have hqf : closure (Set.range f₁.1) = closure (Set.range f₂.1) := by
      simpa [coe_unorderingQuotMap] using congrArg (fun C : indexedCloseds _ ↦ (C.1 : Set ℝ)) hf
    have hqg : closure (Set.range g₁.1) = closure (Set.range g₂.1) := by
      simpa [coe_unorderingQuotMap] using congrArg (fun C : indexedCloseds _ ↦ (C.1 : Set ℝ)) hg
    dsimp only [extendedIntHausdorffDist]
    congr 2
    have hc_eq : fin2IndicatorC f₁.1 g₁.1 = fin2IndicatorC f₂.1 g₂.1 := by
      funext x y y'; classical simp [fin2IndicatorC, hqf, hqg]
    rw [hc_eq]
    exact lintegral_prod3_finTwo_invariant
      (fun x a b ↦ ENNReal.ofReal (G (dist x a) (dist x b) (dist a b)) *
        ENNReal.ofReal (fin2IndicatorC f₂.1 g₂.1 0 0 0))
      (fun u v ↦ (measurable_G_triple hdist hG_cont.measurable (measurable_of_finite _)
        (measurable_of_finite _)).ennreal_ofReal.mul measurable_const) hqf hqg
  · intro f _ g _
    let M := Finset.sup' Finset.univ Finset.univ_nonempty
      (fun q : Fin 2 × Fin 2 ↦ dist (f q.1) (g q.2))
    refine lintegral_prod3_finTwo_lt_top (C := ENNReal.ofReal (2 * M) * 1)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.one_ne_top) fun z ↦ ?_
    have hc1 : ENNReal.ofReal (fin2IndicatorC f g z.1 z.2.1 z.2.2) ≤ 1 := by
      classical dsimp only [fin2IndicatorC]; split_ifs <;> simp
    have hbd := dist_finTwo_bdd f g z.1 z.2.1 z.2.2
    have hdt : dist (f z.2.1) (g z.2.2) ≤ M :=
      Finset.le_sup' (fun q : Fin 2 × Fin 2 ↦ dist (f q.1) (g q.2))
        (Finset.mem_univ (z.2.1, z.2.2))
    have hG_le : G (dist z.1 (f z.2.1)) (dist z.1 (g z.2.2)) (dist (f z.2.1) (g z.2.2)) ≤
        2 * M := by
      dsimp only [G]
      rw [abs_of_nonneg dist_nonneg]
      linarith [hbd.1, hdt]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal hG_le) hc1 zero_le zero_le

end GaussianFinTwoWitnesses

end Papers.arxiv_2503_10815

end
