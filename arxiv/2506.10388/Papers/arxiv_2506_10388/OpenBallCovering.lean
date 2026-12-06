module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radoslaw Czaja, Stefanie Sonner, "A
   panoramic view of exponential attractors", arXiv:2506.10388,
   https://arxiv.org/abs/2506.10388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.BoxDimension
public import PaperLib.Topology.MetricSpace.OpenCovering
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Internal Open-Ball Covering Number Bridges and Geometric Box-Dimension Bounds

This module connects `Metric.internalOpenCoveringNumber` (from
`PaperLib.Topology.MetricSpace.OpenCovering`) with `Metric.diamCoveringNumber`,
`Metric.eUpperBoxDim`, `Metric.HasFiniteUpperBoxDim`, and `Metric.realUpperBoxDim` (from
`PaperLib.Dynamics.Semigroup.BoxDimension`) for the covering-number and upper box-counting
dimension estimates of Czaja and Sonner, *A panoramic view of exponential attractors*
(arXiv:2506.10388), Sections 2, 3, and 9, in `namespace Papers.arxiv_2506_10388`:
1. Union subadditivity (`internalOpenCoveringNumber_union_le`), guarded real upper-bound
   equivalence (`coe_internalOpenCoveringNumber_le_ofReal_iff`), and open-neighborhood transfer
   (`internalOpenCoveringNumber_le_of_subset_iUnion_ball`,
   `internalOpenCoveringNumber_four_mul_le_of_subset_iUnion_ball`).
2. Quantitative bridges between internal open-ball covering numbers and diameter covering numbers
   (`internalOpenCoveringNumber_le_of_hasDiamCover`,
   `internalOpenCoveringNumber_three_mul_le_diamCoveringNumber`,
   `diamCoveringNumber_two_mul_le_internalOpenCoveringNumber`), base-$(1/\varepsilon)$ ratio
   identity (`boxDimScaleRatio_eq_logb`), and equivalence of `Metric.eUpperBoxDim`
   (`eUpperBoxDim_eq_limsup_internalOpenCoveringNumber`).
3. Geometric-scale upper box-counting dimension bounds
   (`hasFiniteUpperBoxDim_and_realUpperBoxDim_le_of_internalOpenCoveringNumber_geom`,
   `hasFiniteUpperBoxDim_and_realUpperBoxDim_le_of_internalOpenCoveringNumber_geom_sub`,
   `hasFiniteUpperBoxDim_and_realUpperBoxDim_le_of_internalOpenCoveringNumber_geom_zero`),
   finite-union box-dimension preservation (`hasFiniteUpperBoxDim_union_and_realUpperBoxDim_le`),
   and eventually polynomial covering bounds
   (`eventually_internalOpenCoveringNumber_le_rpow_of_hasFiniteUpperBoxDim`).

## Main declarations

* `internalOpenCoveringNumber_union_le`, `coe_internalOpenCoveringNumber_le_ofReal_iff`,
  `internalOpenCoveringNumber_le_of_subset_iUnion_ball`,
  `internalOpenCoveringNumber_four_mul_le_of_subset_iUnion_ball`: subadditivity, real upper-bound
  equivalence, and neighborhood-transfer inequalities for `Metric.internalOpenCoveringNumber`.
* `internalOpenCoveringNumber_le_of_hasDiamCover`,
  `internalOpenCoveringNumber_three_mul_le_diamCoveringNumber`,
  `diamCoveringNumber_two_mul_le_internalOpenCoveringNumber`,
  `eUpperBoxDim_eq_limsup_internalOpenCoveringNumber`: equivalence with `Metric.diamCoveringNumber`
  and `Metric.eUpperBoxDim`.
* `eventually_internalOpenCoveringNumber_le_rpow_of_hasFiniteUpperBoxDim`,
  `hasFiniteUpperBoxDim_and_realUpperBoxDim_le_of_internalOpenCoveringNumber_geom`,
  `hasFiniteUpperBoxDim_and_realUpperBoxDim_le_of_internalOpenCoveringNumber_geom_sub`,
  `hasFiniteUpperBoxDim_and_realUpperBoxDim_le_of_internalOpenCoveringNumber_geom_zero`,
  `hasFiniteUpperBoxDim_union_and_realUpperBoxDim_le`: two-way scale bridges and finite-union
  bounds for `Metric.HasFiniteUpperBoxDim` / `Metric.realUpperBoxDim`.

## Source correspondence

* `Czaja-Sonner.tex`, Section 2 (`\label{sec:EXPO}`, lines
  312–322, and `\label{thm:EXDEXPAT}`, lines 413–419, 434–440, 469–498) and Section 3 (`N^V(A, 3ε)
  ≤ N̂^V(A, ε)`, line 763), together with Section 9 (`\label{thm:SEM3}`, lines 1638–1653).

## Formalization notes

None.
-/

public section

open Set Filter Topology Bornology Metric
open scoped ENNReal

namespace Papers.arxiv_2506_10388

section InternalOpenCoveringBridges

variable {V : Type*} [PseudoMetricSpace V]

/-- Subadditivity of `Metric.internalOpenCoveringNumber` over binary unions. -/
lemma internalOpenCoveringNumber_union_le (G₁ G₂ : Set V) (ε : ℝ) :
    internalOpenCoveringNumber (G₁ ∪ G₂) ε ≤
      internalOpenCoveringNumber G₁ ε + internalOpenCoveringNumber G₂ ε := by
  by_cases h₁ : internalOpenCoveringNumber G₁ ε = ⊤
  · simp [h₁]
  by_cases h₂ : internalOpenCoveringNumber G₂ ε = ⊤
  · simp [h₂]
  classical
  rcases exists_finset_subset_ball_cover_of_internalOpenCoveringNumber_lt_top
      (lt_top_iff_ne_top.mpr h₁) with ⟨W₁, hW₁, hcard₁, hcov₁⟩
  rcases exists_finset_subset_ball_cover_of_internalOpenCoveringNumber_lt_top
      (lt_top_iff_ne_top.mpr h₂) with ⟨W₂, hW₂, hcard₂, hcov₂⟩
  refine (internalOpenCoveringNumber_le_card_of_cover (s := W₁ ∪ W₂) ?_ ?_).trans ?_
  · rw [Finset.coe_union]; exact union_subset_union hW₁ hW₂
  · intro x hx
    rcases hx with hx | hx
    · rcases mem_iUnion₂.mp (hcov₁ hx) with ⟨y, hy, hxy⟩
      exact mem_iUnion₂.mpr ⟨y, Finset.mem_union_left _ hy, hxy⟩
    · rcases mem_iUnion₂.mp (hcov₂ hx) with ⟨y, hy, hxy⟩
      exact mem_iUnion₂.mpr ⟨y, Finset.mem_union_right _ hy, hxy⟩
  · rw [← hcard₁, ← hcard₂]; exact_mod_cast Finset.card_union_le W₁ W₂

/-- Guarded real upper-bound equivalence for `Metric.internalOpenCoveringNumber` in `ℝ≥0∞`
(avoiding `⊤ ↦ 0` truncation via `ENat.toENNReal`). -/
theorem coe_internalOpenCoveringNumber_le_ofReal_iff {G : Set V} {ε B : ℝ} (hB : 0 ≤ B) :
    (internalOpenCoveringNumber G ε : ℝ≥0∞) ≤ ENNReal.ofReal B ↔
      ∃ W : Finset V, (W : Set V) ⊆ G ∧ G ⊆ ⋃ x ∈ W, Metric.ball x ε ∧ (W.card : ℝ) ≤ B := by
  constructor
  · intro hle
    have hfin : internalOpenCoveringNumber G ε < ⊤ := by
      rw [← ENat.toENNReal_lt_top]
      exact hle.trans_lt ENNReal.ofReal_lt_top
    rcases exists_finset_subset_ball_cover_of_internalOpenCoveringNumber_lt_top hfin with
      ⟨W, hWG, hcard, hcov⟩
    refine ⟨W, hWG, hcov, ?_⟩
    rw [← hcard, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hB]
      at hle
    exact hle
  · rintro ⟨W, hWG, hcov, hcard⟩
    calc (internalOpenCoveringNumber G ε : ℝ≥0∞)
      _ ≤ ((W.card : ℕ∞) : ℝ≥0∞) :=
          ENat.toENNReal_mono (internalOpenCoveringNumber_le_card_of_cover hWG hcov)
      _ = ENNReal.ofReal (W.card : ℝ) := by rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hcard

/-- Neighborhood transfer for `Metric.internalOpenCoveringNumber`: if `A` is contained in the open
`r`-neighborhood of `M`, then
`internalOpenCoveringNumber A (2 * (r + ε)) ≤ internalOpenCoveringNumber M ε`. -/
theorem internalOpenCoveringNumber_le_of_subset_iUnion_ball {A M : Set V} {r ε : ℝ}
    (hsub : A ⊆ ⋃ x ∈ M, Metric.ball x r) :
    internalOpenCoveringNumber A (2 * (r + ε)) ≤ internalOpenCoveringNumber M ε := by
  by_cases hfin : internalOpenCoveringNumber M ε = ⊤
  · simp [hfin]
  classical
  rcases exists_finset_subset_ball_cover_of_internalOpenCoveringNumber_lt_top
      (lt_top_iff_ne_top.mpr hfin) with ⟨W, _, hcard, hcov⟩
  let W' : Finset V := W.filter fun w ↦ (A ∩ Metric.ball w (r + ε)).Nonempty
  have hne : ∀ w ∈ W', (A ∩ Metric.ball w (r + ε)).Nonempty :=
    fun _ hw ↦ (Finset.mem_filter.mp hw).2
  let Z : Finset V := W'.attach.image fun w ↦ (hne w.1 w.2).some
  refine (internalOpenCoveringNumber_le_card_of_cover (s := Z) ?_ ?_).trans ?_
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩
    exact (hne w.1 w.2).some_mem.1
  · intro a ha
    rcases mem_iUnion₂.mp (hsub ha) with ⟨x, hxM, hax⟩
    rcases mem_iUnion₂.mp (hcov hxM) with ⟨w, hwW, hxw⟩
    have haw : a ∈ Metric.ball w (r + ε) := mem_ball.mpr <|
      (dist_triangle a x w).trans_lt (add_lt_add (mem_ball.mp hax) (mem_ball.mp hxw))
    have hwW' : w ∈ W' := Finset.mem_filter.mpr ⟨hwW, ⟨a, ha, haw⟩⟩
    refine mem_iUnion₂.mpr ⟨(hne w hwW').some,
      Finset.mem_image.mpr ⟨⟨w, hwW'⟩, Finset.mem_attach _ _, rfl⟩, mem_ball.mpr ?_⟩
    have hzw : dist (hne w hwW').some w < r + ε := mem_ball.mp (hne w hwW').some_mem.2
    linarith [dist_triangle_right a (hne w hwW').some w, mem_ball.mp haw]
  · rw [← hcard]
    exact_mod_cast Finset.card_image_le.trans
      (Finset.card_attach.trans_le (Finset.card_filter_le _ _))

/-- Equal-scale `4 * r` specialization of
`internalOpenCoveringNumber_le_of_subset_iUnion_ball`. -/
theorem internalOpenCoveringNumber_four_mul_le_of_subset_iUnion_ball {A M : Set V} {r : ℝ}
    (hsub : A ⊆ ⋃ x ∈ M, Metric.ball x r) :
    internalOpenCoveringNumber A (4 * r) ≤ internalOpenCoveringNumber M r := by
  simpa [show 2 * (r + r) = 4 * r by ring] using
    internalOpenCoveringNumber_le_of_subset_iUnion_ball (ε := r) hsub

/-- Every finite diameter-`r` cover of `G` of size `n` yields an internal open-`ε`-ball cover of
size at most `n` whenever `r < ε`. -/
theorem internalOpenCoveringNumber_le_of_hasDiamCover {r ε : ℝ} (hrε : r < ε) {G : Set V} {n : ℕ}
    (h : HasDiamCover r G n) : internalOpenCoveringNumber G ε ≤ n := by
  rcases hasDiamCover_iff.mp h with ⟨U, hU_cov, hU_diam⟩
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ (G ∩ U i).Nonempty
  have hne : ∀ i ∈ S, (G ∩ U i).Nonempty := fun _ hi ↦ (Finset.mem_filter.mp hi).2
  let Z : Finset V := S.attach.image fun i ↦ (hne i.1 i.2).some
  refine (internalOpenCoveringNumber_le_card_of_cover (s := Z) ?_ ?_).trans ?_
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    exact (hne i.1 i.2).some_mem.1
  · intro x hxG
    rcases mem_iUnion.mp (hU_cov hxG) with ⟨i, hxi⟩
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, hxG, hxi⟩⟩
    refine mem_iUnion₂.mpr ⟨(hne i hiS).some,
      Finset.mem_image.mpr ⟨⟨i, hiS⟩, Finset.mem_attach _ _, rfl⟩, mem_ball.mpr ?_⟩
    exact ((dist_le_diam_of_mem (hU_diam i).1 hxi (hne i hiS).some_mem.2).trans
      (hU_diam i).2).trans_lt hrε
  · exact_mod_cast Finset.card_image_le.trans
      (Finset.card_attach.trans_le ((Finset.card_filter_le _ _).trans_eq (by simp)))

/-- Bridge $N^V(G, 3\varepsilon) \le \widehat{N}^V(G, \varepsilon)$: for `ε > 0`, when `G` admits a
finite diameter-`(2 * ε)` cover,
`internalOpenCoveringNumber G (3 * ε) ≤ diamCoveringNumber (2 * ε) G`. -/
theorem internalOpenCoveringNumber_three_mul_le_diamCoveringNumber {ε : ℝ} (hε : 0 < ε)
    {G : Set V} (hfin : ∃ n, HasDiamCover (2 * ε) G n) :
    internalOpenCoveringNumber G (3 * ε) ≤ diamCoveringNumber (2 * ε) G := by
  have hmem : HasDiamCover (2 * ε) G (diamCoveringNumber (2 * ε) G) :=
    Nat.sInf_mem (s := {n : ℕ | HasDiamCover (2 * ε) G n}) hfin
  exact internalOpenCoveringNumber_le_of_hasDiamCover (by linarith) hmem

/-- Every finite open-`ε`-ball cover of `G` (`ε ≥ 0`) induces a diameter-`(2 * ε)` cover, so
`(diamCoveringNumber (2 * ε) G : ℕ∞) ≤ internalOpenCoveringNumber G ε`. -/
theorem diamCoveringNumber_two_mul_le_internalOpenCoveringNumber {ε : ℝ} (hε : 0 ≤ ε)
    {G : Set V} (hfin : internalOpenCoveringNumber G ε < ⊤) :
    (diamCoveringNumber (2 * ε) G : ℕ∞) ≤ internalOpenCoveringNumber G ε := by
  rcases exists_finset_subset_ball_cover_of_internalOpenCoveringNumber_lt_top hfin with
    ⟨W, _, hcard, hcov⟩
  rw [← hcard, Nat.cast_le]
  let e := W.equivFin
  refine diamCoveringNumber_le_of_hasDiamCover <| hasDiamCover_iff.mpr
    ⟨fun i ↦ Metric.ball (e.symm i).1 ε, fun x hx ↦ ?_,
      fun _ ↦ ⟨isBounded_ball, diam_ball hε⟩⟩
  rcases mem_iUnion₂.mp (hcov hx) with ⟨w, hwW, hxw⟩
  exact mem_iUnion.mpr ⟨e ⟨w, hwW⟩, by simpa using hxw⟩

/-- Identification of `Metric.boxDimScaleRatio N ε` with base-`(1 / ε)` logarithm
`Real.logb (1 / ε) (N ε : ℝ)`. -/
lemma boxDimScaleRatio_eq_logb (N : ℝ → ℕ) (ε : ℝ) :
    boxDimScaleRatio N ε = ((Real.logb (1 / ε) (N ε : ℝ) : ℝ) : EReal) := by
  rw [boxDimScaleRatio_apply, Real.logb, one_div, Real.log_inv]

private lemma limsup_boxDimScaleRatio_comp_mul_le (N : ℝ → ℕ) {c : ℝ} (hc : 0 < c) :
    limsup (boxDimScaleRatio (fun r ↦ N (c * r))) (𝓝[>] 0) ≤
      limsup (boxDimScaleRatio N) (𝓝[>] 0) := by
  let φ : ℝ → ℝ := fun r ↦ c * r
  have hφ : Tendsto φ (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc0 : Continuous φ := continuous_const.mul continuous_id
      simpa [φ] using (hc0.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using mul_pos hc hr
  have hφ_lt : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < φ r ∧ φ r < 1 :=
    hφ.eventually (Ioo_mem_nhdsGT zero_lt_one)
  have hu_nn : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ (boxDimScaleRatio N ∘ φ) r := by
    filter_upwards [hφ_lt] with r hr
    rw [Function.comp_apply, boxDimScaleRatio_apply, EReal.coe_nonneg]
    refine div_nonneg ?_ (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le))
    rcases (N (φ r)).eq_zero_or_pos with h0 | hp
    · simp [h0]
    · exact Real.log_nonneg (by exact_mod_cast hp)
  have hv_lim : Tendsto (fun r : ℝ ↦ ((-Real.log (φ r) / -Real.log r : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (1 : EReal)) := by
    have h0 : Tendsto (fun r : ℝ ↦ (-Real.log c) / -Real.log r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have h1 : Tendsto (fun r : ℝ ↦ ((1 + (-Real.log c) / -Real.log r : ℝ) : EReal))
        (𝓝[>] 0) (𝓝 (1 : EReal)) := by
      refine (continuous_coe_real_ereal.tendsto (1 : ℝ)).comp ?_
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hnlog : -Real.log r ≠ 0 := neg_ne_zero.mpr (Real.log_neg hr.1 hr.2).ne
    congr 1
    dsimp only [φ]
    rw [Real.log_mul hc.ne' hr.1.ne',
      show -(Real.log c + Real.log r) = -Real.log r + -Real.log c by ring,
      add_div, div_self hnlog]
  have hv_nn : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (0 : EReal) ≤ ((-Real.log (φ r) / -Real.log r : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hφ_lt] with r hr hφr
    exact EReal.coe_nonneg.mpr (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hφr.1.le hφr.2.le))
      (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)))
  have h_congr : boxDimScaleRatio (fun r ↦ N (φ r)) =ᶠ[𝓝[>] 0]
      ((boxDimScaleRatio N ∘ φ) * fun r ↦ ((-Real.log (φ r) / -Real.log r : ℝ) : EReal)) := by
    filter_upwards [hφ_lt] with r hφr
    rw [Pi.mul_apply, Function.comp_apply, boxDimScaleRatio_apply, boxDimScaleRatio_apply,
      ← EReal.coe_mul, div_mul_div_cancel₀ (neg_ne_zero.mpr (Real.log_neg hφr.1 hφr.2).ne)]
  have hv_ls := hv_lim.limsup_eq
  calc limsup (boxDimScaleRatio (fun r ↦ N (φ r))) (𝓝[>] 0)
    _ = limsup ((boxDimScaleRatio N ∘ φ) *
          fun r ↦ ((-Real.log (φ r) / -Real.log r : ℝ) : EReal)) (𝓝[>] 0) := limsup_congr h_congr
    _ ≤ limsup (boxDimScaleRatio N ∘ φ) (𝓝[>] 0) *
          limsup (fun r : ℝ ↦ ((-Real.log (φ r) / -Real.log r : ℝ) : EReal)) (𝓝[>] 0) :=
        EReal.limsup_mul_le hu_nn.frequently hv_nn
          (Or.inr (by rw [hv_ls, ← EReal.coe_one]; exact EReal.coe_ne_top 1))
          (Or.inr (by rw [hv_ls]; exact one_ne_zero))
    _ = limsup (boxDimScaleRatio N ∘ φ) (𝓝[>] 0) := by rw [hv_ls, mul_one]
    _ ≤ limsup (boxDimScaleRatio N) (𝓝[>] 0) := hφ.limsup_comp_le_limsup

private lemma limsup_boxDimScaleRatio_mono_eventually {M N : ℝ → ℕ}
    (hMN : ∀ᶠ r in 𝓝[>] (0 : ℝ), M r ≤ N r) :
    limsup (boxDimScaleRatio M) (𝓝[>] 0) ≤ limsup (boxDimScaleRatio N) (𝓝[>] 0) := by
  refine limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hMN] with r hr hle
  rw [boxDimScaleRatio_apply, boxDimScaleRatio_apply, EReal.coe_le_coe_iff]
  refine div_le_div_of_nonneg_right ?_ (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le))
  rcases (M r).eq_zero_or_pos with h0 | hm
  · rw [h0, Nat.cast_zero, Real.log_zero]
    rcases (N r).eq_zero_or_pos with hN0 | hn
    · simp [hN0]
    · exact Real.log_nonneg (by exact_mod_cast hn)
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hle)

/-- For a totally bounded subset `K ⊆ V`, `Metric.eUpperBoxDim K` coincides with the upper limit as
`ε → 0⁺` of `boxDimScaleRatio (fun ε ↦ (internalOpenCoveringNumber K ε).toNat)`. -/
theorem eUpperBoxDim_eq_limsup_internalOpenCoveringNumber {K : Set V} (hK : TotallyBounded K) :
    eUpperBoxDim K =
      Filter.limsup (boxDimScaleRatio (fun ε ↦ (internalOpenCoveringNumber K ε).toNat))
        (𝓝[>] 0) := by
  let M : ℝ → ℕ := fun ε ↦ (internalOpenCoveringNumber K ε).toNat
  let D : ℝ → ℕ := fun r ↦ diamCoveringNumber r K
  have hfin : ∀ ε > 0, internalOpenCoveringNumber K ε < ⊤ :=
    totallyBounded_iff_forall_internalOpenCoveringNumber_lt_top.mp hK
  rw [eUpperBoxDim_def]
  refine le_antisymm ?_ ?_
  · refine (limsup_boxDimScaleRatio_mono_eventually (N := fun r ↦ M ((1 / 2 : ℝ) * r)) ?_).trans
      (limsup_boxDimScaleRatio_comp_mul_le M (by positivity))
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hr2 : 0 < (1 / 2 : ℝ) * r := by positivity
    have hle := diamCoveringNumber_two_mul_le_internalOpenCoveringNumber hr2.le (hfin _ hr2)
    rw [show 2 * ((1 / 2 : ℝ) * r) = r by ring] at hle
    exact (ENat.toNat_le_toNat hle (hfin _ hr2).ne).trans_eq' (ENat.toNat_natCast _)
  · refine (limsup_boxDimScaleRatio_mono_eventually (N := fun r ↦ D ((1 / 2 : ℝ) * r)) ?_).trans
      (limsup_boxDimScaleRatio_comp_mul_le D (by positivity))
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hr2 : 0 < (1 / 2 : ℝ) * r := by positivity
    have hle : internalOpenCoveringNumber K r ≤ D ((1 / 2 : ℝ) * r) :=
      internalOpenCoveringNumber_le_of_hasDiamCover (by linarith)
        (hasDiamCover_diamCoveringNumber_of_totallyBounded hK hr2)
    exact (ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)

/-- If `K` has finite upper box-counting dimension strictly below `χ`, then eventually as
`ε → 0⁺`, `(internalOpenCoveringNumber K ε : ℝ≥0∞) ≤ ENNReal.ofReal (ε ^ (-χ))`. -/
theorem eventually_internalOpenCoveringNumber_le_rpow_of_hasFiniteUpperBoxDim {K : Set V}
    (hK : HasFiniteUpperBoxDim K) {χ : ℝ} (hχ : realUpperBoxDim K < χ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (internalOpenCoveringNumber K ε : ℝ≥0∞) ≤ ENNReal.ofReal (ε ^ (-χ)) := by
  have hlt : limsup (boxDimScaleRatio (fun ε ↦ (internalOpenCoveringNumber K ε).toNat)) (𝓝[>] 0) <
      (χ : EReal) := by
    rw [← eUpperBoxDim_eq_limsup_internalOpenCoveringNumber hK.totallyBounded,
      ← hK.coe_realUpperBoxDim]
    exact EReal.coe_lt_coe_iff.mpr hχ
  have hev := eventually_lt_of_limsup_lt hlt
  have hfin := totallyBounded_iff_forall_internalOpenCoveringNumber_lt_top.mp hK.totallyBounded
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hev] with ε hε hratio
  rw [boxDimScaleRatio_apply, EReal.coe_lt_coe_iff] at hratio
  have hnlog : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε.1 hε.2)
  have hlog : Real.log ((internalOpenCoveringNumber K ε).toNat : ℝ) < -χ * Real.log ε := by
    have h1 := (div_lt_iff₀ hnlog).mp hratio
    linarith
  have hfin_ε := hfin ε hε.1
  have hcoe : (internalOpenCoveringNumber K ε : ℝ≥0∞) =
      ENNReal.ofReal ((internalOpenCoveringNumber K ε).toNat : ℝ) := by
    conv_lhs => rw [← ENat.natCast_toNat hfin_ε.ne]
    rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
  rw [hcoe]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases ((internalOpenCoveringNumber K ε).toNat).eq_zero_or_pos with h0 | hp
  · rw [h0, Nat.cast_zero]; exact Real.rpow_nonneg hε.1.le _
  · calc ((internalOpenCoveringNumber K ε).toNat : ℝ)
      _ = Real.exp (Real.log ((internalOpenCoveringNumber K ε).toNat : ℝ)) :=
          (Real.exp_log (by exact_mod_cast hp)).symm
      _ ≤ Real.exp (-χ * Real.log ε) := Real.exp_le_exp.mpr hlog.le
      _ = ε ^ (-χ) := by rw [Real.rpow_def_of_pos hε.1, mul_comm]

/-- **Geometric-scale upper box-counting dimension bound**: if for `a > 0`, `q ∈ (0, 1)`, `h ≥ 1`,
`α ≥ 0`, `c > 0`, and all `k ≥ k₀`, `(internalOpenCoveringNumber E (a * q ^ k) : ℝ≥0∞)` is at most
`ENNReal.ofReal (c * (k + 1) ^ 2 * h ^ k * (q ^ k) ^ (-α))`, then `E` has finite upper box-counting
dimension bounded by `α + Real.logb (1 / q) h`. -/
theorem hasFiniteUpperBoxDim_and_realUpperBoxDim_le_of_internalOpenCoveringNumber_geom
    {E : Set V} {k₀ : ℕ} {a c q h α : ℝ} (ha : 0 < a) (hc : 0 < c) (hq : q ∈ Set.Ioo 0 1)
    (hh : 1 ≤ h) (hα : 0 ≤ α)
    (hcov : ∀ k ≥ k₀, (internalOpenCoveringNumber E (a * q ^ k) : ℝ≥0∞) ≤
      ENNReal.ofReal (c * ((k : ℝ) + 1) ^ 2 * h ^ k * (q ^ k) ^ (-α))) :
    HasFiniteUpperBoxDim E ∧ realUpperBoxDim E ≤ α + Real.logb (1 / q) h := by
  rcases hq with ⟨hq0, hq1⟩
  let β : ℝ := Real.logb (1 / q) h
  have h1q : 1 < 1 / q := one_lt_one_div hq0 hq1
  have hβ_nn : 0 ≤ β := Real.logb_nonneg h1q hh
  let s : ℝ := α + β
  have hs_nn : 0 ≤ s := add_nonneg hα hβ_nn
  have hh_eq : ∀ k : ℕ, h ^ k = (q ^ k) ^ (-β) := fun k ↦ by
    have hpos : 0 < h := zero_lt_one.trans_le hh
    have hlog : Real.log h = -β * Real.log q := by
      dsimp [β]
      rw [Real.logb, one_div, Real.log_inv, div_neg, neg_neg,
        div_mul_cancel₀ _ (Real.log_neg hq0 hq1).ne]
    calc h ^ k = Real.exp (Real.log (h ^ k)) := (Real.exp_log (pow_pos hpos k)).symm
      _ = (q ^ k) ^ (-β) := by
          rw [Real.log_pow, hlog, Real.rpow_def_of_pos (pow_pos hq0 k), Real.log_pow]
          congr 1; ring
  let r₀ : ℝ := 2 * a * q ^ k₀
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hdiam_rpow : ∀ δ : ℝ, 0 < δ → ∃ C > 0, ∀ r, 0 < r → r < r₀ →
      ∃ m : ℕ, HasDiamCover r E m ∧ (m : ℝ) ≤ C * r ^ (-(s + δ)) := fun δ hδ ↦ by
    have hnlogq : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
    let μ : ℝ := (δ / 2) * (-Real.log q)
    have hμ : 0 < μ := by dsimp [μ]; positivity
    let C₁ : ℝ := μ⁻¹ ^ 2 * Real.exp (2 * μ)
    have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
    let C : ℝ := c * C₁ * (q / (2 * a)) ^ (-(s + δ))
    have hC : 0 < C := by
      dsimp [C]
      exact mul_pos (mul_pos hc hC₁) (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨C, hC, fun r hr0 hr_lt ↦ ?_⟩
    let x : ℝ := r / r₀
    have hx0 : 0 < x := div_pos hr0 hr₀
    have hx1 : x < 1 := (div_lt_one hr₀).mpr hr_lt
    let t : ℝ := Real.log x / Real.log q
    have ht_pos : 0 < t := div_pos_of_neg_of_neg (Real.log_neg hx0 hx1) (Real.log_neg hq0 hq1)
    let j : ℕ := ⌊t⌋₊ + 1
    let k : ℕ := k₀ + j
    have hk_ge : k₀ ≤ k := Nat.le_add_right k₀ j
    have hqj_lt : q ^ j < x := by
      have hj_gt : t < (j : ℝ) := by dsimp [j]; exact_mod_cast Nat.lt_floor_add_one t
      have hmul : (j : ℝ) * Real.log q < Real.log x := by
        have h := mul_lt_mul_of_neg_right hj_gt (Real.log_neg hq0 hq1)
        rwa [div_mul_cancel₀ _ (Real.log_neg hq0 hq1).ne] at h
      calc q ^ j = Real.exp ((j : ℝ) * Real.log q) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, mul_comm]
        _ < Real.exp (Real.log x) := Real.exp_lt_exp.mpr hmul
        _ = x := Real.exp_log hx0
    have hscale_lt : 2 * (a * q ^ k) < r := by
      calc 2 * (a * q ^ k) = r₀ * q ^ j := by dsimp [r₀, k]; rw [pow_add]; ring
        _ < r₀ * x := mul_lt_mul_of_pos_left hqj_lt hr₀
        _ = r := mul_div_cancel₀ r hr₀.ne'
    have hxq_le : x * q ≤ q ^ j := by
      have hj_le : (j : ℝ) ≤ t + 1 := by
        dsimp [j]; push_cast; linarith [Nat.floor_le ht_pos.le]
      have hmul : (t + 1) * Real.log q ≤ (j : ℝ) * Real.log q :=
        mul_le_mul_of_nonpos_right hj_le (Real.log_neg hq0 hq1).le
      have hmul' : Real.log (x * q) ≤ (j : ℝ) * Real.log q := by
        dsimp [t] at hmul
        rw [Real.log_mul hx0.ne' hq0.ne']
        simpa [add_mul, div_mul_cancel₀ _ (Real.log_neg hq0 hq1).ne] using hmul
      calc x * q = Real.exp (Real.log (x * q)) := (Real.exp_log (mul_pos hx0 hq0)).symm
        _ ≤ Real.exp ((j : ℝ) * Real.log q) := Real.exp_le_exp.mpr hmul'
        _ = q ^ j := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, mul_comm]
    have hqk_ge : (q / (2 * a)) * r ≤ q ^ k := by
      calc (q / (2 * a)) * r = x * q * q ^ k₀ := by
            dsimp [x, r₀]; field_simp [ha.ne', (pow_pos hq0 k₀).ne']
        _ ≤ q ^ j * q ^ k₀ := mul_le_mul_of_nonneg_right hxq_le (pow_nonneg hq0.le k₀)
        _ = q ^ k := by rw [← pow_add, add_comm]
    have hB_nn : 0 ≤ c * ((k : ℝ) + 1) ^ 2 * h ^ k * (q ^ k) ^ (-α) :=
      mul_nonneg (mul_nonneg (mul_nonneg hc.le (sq_nonneg _)) (pow_nonneg (by linarith) k))
        (Real.rpow_nonneg (pow_nonneg hq0.le k) _)
    rcases (coe_internalOpenCoveringNumber_le_ofReal_iff hB_nn).mp (hcov k hk_ge) with
      ⟨W, _, hW_cov, hW_card⟩
    have hdiam_W : HasDiamCover r E W.card := by
      let e := W.equivFin
      refine (HasDiamCover.mono_scale ?_ hscale_lt.le)
      refine hasDiamCover_iff.mpr ⟨fun i ↦ Metric.ball (e.symm i).1 (a * q ^ k), fun z hz ↦ ?_,
        fun _ ↦ ⟨isBounded_ball, diam_ball (by positivity)⟩⟩
      rcases mem_iUnion₂.mp (hW_cov hz) with ⟨w, hwW, hzw⟩
      exact mem_iUnion.mpr ⟨e ⟨w, hwW⟩, by simpa using hzw⟩
    refine ⟨W.card, hdiam_W, hW_card.trans ?_⟩
    have hk_sq : ((k : ℝ) + 1) ^ 2 ≤ C₁ * (q ^ k) ^ (-δ) := by
      have hu : μ * ((k : ℝ) + 1) ≤ Real.exp (μ * ((k : ℝ) + 1)) :=
        (lt_add_one _).le.trans (Real.add_one_le_exp _)
      have hk1 : (k : ℝ) + 1 ≤ μ⁻¹ * Real.exp (μ * ((k : ℝ) + 1)) := by
        have := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hμ.le)
        rwa [inv_mul_cancel_left₀ hμ.ne'] at this
      have hsq : ((k : ℝ) + 1) ^ 2 ≤ (μ⁻¹ * Real.exp (μ * ((k : ℝ) + 1))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hk1 2
      refine hsq.trans_eq ?_
      calc (μ⁻¹ * Real.exp (μ * ((k : ℝ) + 1))) ^ 2
        _ = μ⁻¹ ^ 2 * Real.exp (2 * μ * ((k : ℝ) + 1)) := by
            rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
        _ = C₁ * (q ^ k) ^ (-δ) := by
            dsimp [C₁]
            rw [Real.rpow_def_of_pos (pow_pos hq0 k), Real.log_pow, mul_assoc (μ⁻¹ ^ 2),
              ← Real.exp_add]
            congr 2
            dsimp [μ]; ring
    have hcomb : c * ((k : ℝ) + 1) ^ 2 * h ^ k * (q ^ k) ^ (-α) ≤
        c * C₁ * (q ^ k) ^ (-(s + δ)) := by
      calc c * ((k : ℝ) + 1) ^ 2 * h ^ k * (q ^ k) ^ (-α)
        _ ≤ c * (C₁ * (q ^ k) ^ (-δ)) * (q ^ k) ^ (-β) * (q ^ k) ^ (-α) := by
            rw [hh_eq k]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_sq hc.le)
                (Real.rpow_nonneg (pow_nonneg hq0.le k) _))
              (Real.rpow_nonneg (pow_nonneg hq0.le k) _)
        _ = c * C₁ * ((q ^ k) ^ (-δ) * (q ^ k) ^ (-β) * (q ^ k) ^ (-α)) := by ring
        _ = c * C₁ * (q ^ k) ^ (-(s + δ)) := by
            rw [← Real.rpow_add (pow_pos hq0 k), ← Real.rpow_add (pow_pos hq0 k)]
            dsimp [s]; ring_nf
    refine hcomb.trans ?_
    have hrpow_le : (q ^ k) ^ (-(s + δ)) ≤ ((q / (2 * a)) * r) ^ (-(s + δ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hqk_ge (by linarith)
    calc c * C₁ * (q ^ k) ^ (-(s + δ))
      _ ≤ c * C₁ * ((q / (2 * a)) * r) ^ (-(s + δ)) :=
          mul_le_mul_of_nonneg_left hrpow_le (mul_pos hc hC₁).le
      _ = C * r ^ (-(s + δ)) := by
          dsimp [C]
          rw [Real.mul_rpow (by positivity) hr0.le]; ring
  rcases hdiam_rpow 1 zero_lt_one with ⟨C₀, hC₀, hcov₀⟩
  refine ⟨hasFiniteUpperBoxDim_of_hasDiamCover_rpow hC₀ (by linarith) hr₀ hcov₀, ?_⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rcases hdiam_rpow δ hδ with ⟨Cδ, hCδ, hcovδ⟩
  exact realUpperBoxDim_le_of_hasDiamCover_rpow hCδ (by linarith) hr₀ hcovδ

/-- Shifted-polynomial `(k - k₀ + 1 : ℝ) ^ 2` specialization of
`hasFiniteUpperBoxDim_and_realUpperBoxDim_le_of_internalOpenCoveringNumber_geom`. -/
theorem hasFiniteUpperBoxDim_and_realUpperBoxDim_le_of_internalOpenCoveringNumber_geom_sub
    {E : Set V} {k₀ : ℕ} {a c q h α : ℝ} (ha : 0 < a) (hc : 0 < c) (hq : q ∈ Set.Ioo 0 1)
    (hh : 1 ≤ h) (hα : 0 ≤ α)
    (hcov : ∀ k ≥ k₀, (internalOpenCoveringNumber E (a * q ^ k) : ℝ≥0∞) ≤
      ENNReal.ofReal (c * ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k * (q ^ k) ^ (-α))) :
    HasFiniteUpperBoxDim E ∧ realUpperBoxDim E ≤ α + Real.logb (1 / q) h := by
  refine hasFiniteUpperBoxDim_and_realUpperBoxDim_le_of_internalOpenCoveringNumber_geom
    ha hc hq hh hα fun k hk ↦ (hcov k hk).trans (ENNReal.ofReal_le_ofReal ?_)
  have hk0 : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq : ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k₀]) 2
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hc.le)
      (pow_nonneg (by linarith) k))
    (Real.rpow_nonneg (pow_nonneg hq.1.le k) _)

/-- Pure geometric-scale (`α = 0`) upper box-counting dimension bound from
`(internalOpenCoveringNumber E (a * q ^ k) : ℝ≥0∞) ≤ ENNReal.ofReal (c * (k - k₀ + 1) ^ 2 * h ^ k)`.
-/
theorem hasFiniteUpperBoxDim_and_realUpperBoxDim_le_of_internalOpenCoveringNumber_geom_zero
    {E : Set V} {k₀ : ℕ} {a c q h : ℝ} (ha : 0 < a) (hc : 0 < c) (hq : q ∈ Set.Ioo 0 1)
    (hh : 1 ≤ h)
    (hcov : ∀ k ≥ k₀, (internalOpenCoveringNumber E (a * q ^ k) : ℝ≥0∞) ≤
      ENNReal.ofReal (c * ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k)) :
    HasFiniteUpperBoxDim E ∧ realUpperBoxDim E ≤ Real.logb (1 / q) h := by
  simpa using hasFiniteUpperBoxDim_and_realUpperBoxDim_le_of_internalOpenCoveringNumber_geom_sub
    ha hc hq hh le_rfl (α := 0) (fun k hk ↦ by simpa using hcov k hk)

/-- Finite-union preservation for `Metric.HasFiniteUpperBoxDim` and `Metric.realUpperBoxDim`: if
`A` and `E` both have finite upper box-counting dimension at most `d`, so does `A ∪ E`. -/
theorem hasFiniteUpperBoxDim_union_and_realUpperBoxDim_le {A E : Set V}
    (hA : HasFiniteUpperBoxDim A) (hE : HasFiniteUpperBoxDim E) {d : ℝ}
    (hAd : realUpperBoxDim A ≤ d) (hEd : realUpperBoxDim E ≤ d) :
    HasFiniteUpperBoxDim (A ∪ E) ∧ realUpperBoxDim (A ∪ E) ≤ d := by
  have hd_nn : 0 ≤ d := (realUpperBoxDim_nonneg A).trans hAd
  have htb : TotallyBounded (A ∪ E) := hA.totallyBounded.union hE.totallyBounded
  have h1 : ∀ {K : Set V} {s : ℝ}, HasFiniteUpperBoxDim K → realUpperBoxDim K ≤ d →
      d < s → ∀ᶠ r in 𝓝[>] 0,
        (internalOpenCoveringNumber K r : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ (-s)) := fun hK hKd hds ↦
    eventually_internalOpenCoveringNumber_le_rpow_of_hasFiniteUpperBoxDim hK (hKd.trans_lt hds)
  have h_bound : ∀ s : ℝ, d < s → eUpperBoxDim (A ∪ E) ≤ (s : EReal) := by
    intro s hds
    have hs_pos : 0 < s := hd_nn.trans_lt hds
    have hA_ev := h1 hA hAd hds
    have hE_ev := h1 hE hEd hds
    have hev : ∀ᶠ r in 𝓝[>] 0,
        (internalOpenCoveringNumber (A ∪ E) r : ℝ≥0∞) ≤ ENNReal.ofReal (2 * r ^ (-s)) := by
      filter_upwards [hA_ev, hE_ev, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hrA hrE hr01
      have hpos_r : 0 < r := hr01.1
      calc (internalOpenCoveringNumber (A ∪ E) r : ℝ≥0∞)
        _ ≤ (internalOpenCoveringNumber A r : ℝ≥0∞) +
              (internalOpenCoveringNumber E r : ℝ≥0∞) := by
            exact_mod_cast internalOpenCoveringNumber_union_le A E r
        _ ≤ ENNReal.ofReal (r ^ (-s)) + ENNReal.ofReal (r ^ (-s)) := add_le_add hrA hrE
        _ = ENNReal.ofReal (2 * r ^ (-s)) := by
            rw [← ENNReal.ofReal_add (Real.rpow_nonneg hpos_r.le _) (Real.rpow_nonneg hpos_r.le _),
              two_mul]
    rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hev with ⟨r₀, hr₀, _⟩
    rw [eUpperBoxDim_eq_limsup_internalOpenCoveringNumber htb]
    have hfin := totallyBounded_iff_forall_internalOpenCoveringNumber_lt_top.mp htb
    have hratio_le : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        boxDimScaleRatio (fun r ↦ (internalOpenCoveringNumber (A ∪ E) r).toNat) r ≤
          ((s + Real.log 2 / (-Real.log r) : ℝ) : EReal) := by
      filter_upwards [hev, Ioo_mem_nhdsGT (lt_min zero_lt_one hr₀)] with r hrCov hr_mem
      have hr01 : r ∈ Ioo 0 1 := ⟨hr_mem.1, hr_mem.2.trans_le (min_le_left _ _)⟩
      have hnlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr01.1 hr01.2)
      have hfin_r := hfin r hr01.1
      have hcoe : (internalOpenCoveringNumber (A ∪ E) r : ℝ≥0∞) =
          ENNReal.ofReal ((internalOpenCoveringNumber (A ∪ E) r).toNat : ℝ) := by
        conv_lhs => rw [← ENat.natCast_toNat hfin_r.ne]
        rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
      rw [hcoe] at hrCov
      have hrCov_real : ((internalOpenCoveringNumber (A ∪ E) r).toNat : ℝ) ≤ 2 * r ^ (-s) :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (Real.rpow_nonneg hr01.1.le _))).mp
          hrCov
      rw [boxDimScaleRatio_apply, EReal.coe_le_coe_iff, div_le_iff₀ hnlog]
      rcases ((internalOpenCoveringNumber (A ∪ E) r).toNat).eq_zero_or_pos with h0 | hp
      · rw [h0, Nat.cast_zero, Real.log_zero]
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
        have hprod : 0 ≤ s * -Real.log r + Real.log 2 :=
          add_nonneg (mul_nonneg hs_pos.le hnlog.le) hlog2
        have hrhs : (s + Real.log 2 / (-Real.log r)) * (-Real.log r) =
            s * -Real.log r + Real.log 2 := by
          rw [add_mul, div_mul_cancel₀ _ hnlog.ne']
        rw [hrhs]
        exact hprod
      · calc Real.log ((internalOpenCoveringNumber (A ∪ E) r).toNat : ℝ)
          _ ≤ Real.log (2 * r ^ (-s)) := Real.log_le_log (by exact_mod_cast hp) hrCov_real
          _ = Real.log 2 + -s * Real.log r := by
              rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hr01.1 _).ne',
                Real.log_rpow hr01.1]
          _ = (s + Real.log 2 / (-Real.log r)) * (-Real.log r) := by
              rw [add_mul, div_mul_cancel₀ _ hnlog.ne']; ring
    have htend : Tendsto (fun r : ℝ ↦ ((s + Real.log 2 / (-Real.log r) : ℝ) : EReal)) (𝓝[>] 0)
        (𝓝 (s : EReal)) := by
      have hlog_top : Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝[>] 0) atTop :=
        tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      have hdiv0 : Tendsto (fun r : ℝ ↦ Real.log 2 / (-Real.log r)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog_top
      have hadd := (tendsto_const_nhds (x := s)).add hdiv0
      rw [add_zero] at hadd
      exact (continuous_coe_real_ereal.tendsto s).comp hadd
    exact (limsup_le_limsup hratio_le).trans_eq htend.limsup_eq
  have he_le : eUpperBoxDim (A ∪ E) ≤ (d : EReal) := by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot => exact absurd hc not_lt_bot
    | top => exact le_top
    | coe s => exact h_bound s (EReal.coe_lt_coe_iff.mp hc)
  have hfin_dim : HasFiniteUpperBoxDim (A ∪ E) :=
    ⟨htb, he_le.trans_lt (EReal.coe_lt_top d)⟩
  refine ⟨hfin_dim, ?_⟩
  rw [← EReal.coe_le_coe_iff, hfin_dim.coe_realUpperBoxDim]
  exact he_le

end InternalOpenCoveringBridges

end Papers.arxiv_2506_10388
