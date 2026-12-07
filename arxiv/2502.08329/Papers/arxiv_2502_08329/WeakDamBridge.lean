module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalal Daw, Marko Nedeljkov, Sanja Ružičić,
   "Maximal dissipation and shallow water flow -- the dam-break problem", arXiv:2502.08329,
   https://arxiv.org/abs/2502.08329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08329.WeakDamClass

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Embedding `IsDamRiemannSolution` into `IsWeakDamSolution`

Proves `isWeakDamSolution_of_isDamRiemannSolution`, embedding every admissible self-similar
dam-break Riemann solution (constant, $1$-shock, and $1$-rarefaction left patterns paired with
right vacuum or $1$-rarefaction-to-vacuum waves) into `IsWeakDamSolution`.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08329

open MeasureTheory Set Filter Topology

section RiemannEmbedding

private lemma ae_ne_real'' (c : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ c := by
  simp [ae_iff]

private lemma lt_of_lt_clamp {a b m x : ℝ} (hax : a < x) (hxm : x < max a (min b m)) : x < m := by
  have h1 : a < min b m := by
    by_contra hle
    rw [max_eq_left (not_lt.mp hle)] at hxm
    linarith
  rw [max_eq_right h1.le] at hxm
  exact lt_of_lt_of_le hxm (min_le_right _ _)

private lemma lt_of_clamp_lt {a b m x : ℝ} (hmx : max a (min b m) < x) (hxb : x ≤ b) : m < x := by
  have h1 : min b m < b := lt_of_le_of_lt (le_max_right a (min b m)) (hmx.trans_le hxb)
  have h2 : m < b := by
    by_contra hle
    rw [min_eq_left (not_lt.mp hle)] at h1
    exact lt_irrefl _ h1
  rw [min_eq_right h2.le] at hmx
  exact (le_max_right a m).trans_lt hmx

private lemma continuousWithinAt_Ici_of_Ioi' {f : ℝ → ℝ} {τ : ℝ}
    (h : Tendsto f (𝓝[>] τ) (𝓝 (f τ))) : ContinuousWithinAt f (Ici τ) τ := by
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ', hδ', hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp h ε hε
  refine ⟨δ', hδ', fun t ht_mem ht_dist ↦ ?_⟩
  rcases eq_or_lt_of_le (mem_Ici.mp ht_mem) with rfl | ht_gt
  · simpa using hε
  · exact hball ht_gt ht_dist

private def fanAntiComp (g h₁ u₁ : ℝ) (i : Fin 2) (t x : ℝ) : ℝ :=
  let A := u₁ + 2 * Real.sqrt (g * h₁)
  match i with
  | ⟨0, _⟩ => -(t * (A - x / t) ^ 3) / (27 * g)
  | ⟨1, _⟩ => (A * x + x ^ 2 / t) / 3

private lemma hasDerivAt_fanAntiComp {g h₁ u₁ t x : ℝ} (hg : 0 < g) (ht : t ≠ 0) (i : Fin 2) :
    HasDerivAt (fanAntiComp g h₁ u₁ i t) (rarefactionOneFan g h₁ u₁ (x / t) i) x := by
  set A := u₁ + 2 * Real.sqrt (g * h₁)
  fin_cases i
  · change HasDerivAt (fun y ↦ -(t * (A - y / t) ^ 3) / (27 * g))
      ((A - x / t) ^ 2 / (9 * g)) x
    have hdiv : HasDerivAt (fun y ↦ y / t) (1 / t) x := (hasDerivAt_id x).div_const t
    have hsub : HasDerivAt (fun y ↦ A - y / t) (-(1 / t)) x := by
      simpa using (hasDerivAt_const x A).fun_sub hdiv
    have hpow : HasDerivAt (fun y ↦ (A - y / t) ^ 3)
        (3 * (A - x / t) ^ 2 * (-(1 / t))) x := by
      simpa using hsub.fun_pow 3
    have hmul := (hpow.const_mul (-t)).div_const (27 * g)
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · ring
    · field_simp [hg.ne', ht]
      ring
  · change HasDerivAt (fun y ↦ (A * y + y ^ 2 / t) / 3) ((A + 2 * (x / t)) / 3) x
    have h1 : HasDerivAt (fun y ↦ A * y) A x := by
      simpa using (hasDerivAt_id x).const_mul A
    have h2 : HasDerivAt (fun y ↦ y ^ 2 / t) (2 * x / t) x := by
      simpa using ((hasDerivAt_id x).pow 2).div_const t
    refine ((h1.add h2).div_const 3).congr_deriv ?_
    ring

private lemma continuousOn_fanAntiComp {g h₁ u₁ : ℝ} (i : Fin 2) {p : ℝ → ℝ} {s : Set ℝ}
    (hs : ∀ t ∈ s, t ≠ 0) (hp : ContinuousOn p s) :
    ContinuousOn (fun t ↦ fanAntiComp g h₁ u₁ i t (p t)) s := by
  fin_cases i
  · change ContinuousOn
      (fun t ↦ -(t * (u₁ + 2 * Real.sqrt (g * h₁) - p t / t) ^ 3) / (27 * g)) s
    have hdiv : ContinuousOn (fun t ↦ p t / t) s := hp.div continuousOn_id hs
    exact (((continuousOn_id.mul ((continuousOn_const.sub hdiv).pow 3)).neg)).div_const _
  · change ContinuousOn
      (fun t ↦ ((u₁ + 2 * Real.sqrt (g * h₁)) * p t + p t ^ 2 / t) / 3) s
    have hdiv : ContinuousOn (fun t ↦ p t ^ 2 / t) s := (hp.pow 2).div continuousOn_id hs
    exact ((continuousOn_const.mul hp).add hdiv).div_const _

private lemma fanAntiComp_scale (g h₁ u₁ : ℝ) (i : Fin 2) {t c : ℝ} (ht : t ≠ 0) :
    fanAntiComp g h₁ u₁ i t (c * t) = t * fanAntiComp g h₁ u₁ i 1 c := by
  fin_cases i <;> [(simp [fanAntiComp, ht]; ring); (simp [fanAntiComp]; field_simp [ht])]

private lemma continuous_rarefactionOneFan_comp {g h₁ u₁ t : ℝ} (i : Fin 2) :
    Continuous (fun x ↦ rarefactionOneFan g h₁ u₁ (x / t) i) := by
  fin_cases i
  · change Continuous (fun x ↦ rarefactionOneFan g h₁ u₁ (x / t) 0)
    simp only [rarefactionOneFan_zero]; fun_prop
  · change Continuous (fun x ↦ rarefactionOneFan g h₁ u₁ (x / t) 1)
    simp only [rarefactionOneFan_one]; fun_prop

private lemma intervalIntegrable_rarefactionOneFan_comp {g h₁ u₁ a b t : ℝ} (i : Fin 2) :
    IntervalIntegrable (fun x ↦ rarefactionOneFan g h₁ u₁ (x / t) i) volume a b :=
  (continuous_rarefactionOneFan_comp i).intervalIntegrable a b

private lemma intervalIntegral_rarefactionFan_sub {g h₁ u₁ : ℝ} (hg : 0 < g)
    {t p q : ℝ} (ht : t ≠ 0) (i : Fin 2) :
    ∫ x in p..q, rarefactionOneFan g h₁ u₁ (x / t) i =
      fanAntiComp g h₁ u₁ i t q - fanAntiComp g h₁ u₁ i t p :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ _ ↦ hasDerivAt_fanAntiComp hg ht i) (intervalIntegrable_rarefactionOneFan_comp i)

private lemma piecewise_fan_pieces {g h₁ u₁ l r a b t : ℝ} {A B : Fin 2 → ℝ}
    (hlr : l ≤ r) (ht : 0 < t) (hab : a ≤ b) (i : Fin 2) :
    let p := max a (min b (l * t))
    let q := max a (min b (r * t))
    let F := fun x ↦
      (if x < l * t then A else if x < r * t then rarefactionOneFan g h₁ u₁ (x / t) else B) i
    (IntervalIntegrable F volume a p ∧ IntervalIntegrable F volume p q ∧
      IntervalIntegrable F volume q b) ∧
    ((∀ᵐ x ∂volume, x ∈ uIoc a p → F x = A i) ∧
      (∀ᵐ x ∂volume, x ∈ uIoc p q → F x = rarefactionOneFan g h₁ u₁ (x / t) i) ∧
      (∀ᵐ x ∂volume, x ∈ uIoc q b → F x = B i)) := by
  let p := max a (min b (l * t))
  let q := max a (min b (r * t))
  have hap : a ≤ p := le_max_left _ _
  have hqb : q ≤ b := max_le hab (min_le_left _ _)
  have hpq : p ≤ q :=
    max_le_max_left a (min_le_min_left b (mul_le_mul_of_nonneg_right hlr ht.le))
  have h1 : ∀ᵐ x ∂volume, x ∈ uIoc a p →
      (if x < l * t then A else if x < r * t then rarefactionOneFan g h₁ u₁ (x / t) else B) i =
        A i := by
    rw [uIoc_of_le hap]; filter_upwards [ae_ne_real'' p] with x hxp hx_mem
    simp [lt_of_lt_clamp hx_mem.1 (lt_of_le_of_ne hx_mem.2 hxp)]
  have h2 : ∀ᵐ x ∂volume, x ∈ uIoc p q →
      (if x < l * t then A else if x < r * t then rarefactionOneFan g h₁ u₁ (x / t) else B) i =
        rarefactionOneFan g h₁ u₁ (x / t) i := by
    rw [uIoc_of_le hpq]; filter_upwards [ae_ne_real'' q] with x hxq hx_mem
    have hnot_l : ¬ x < l * t := not_lt_of_gt (lt_of_clamp_lt hx_mem.1 (hx_mem.2.trans hqb))
    have hlt_r : x < r * t := lt_of_lt_clamp (hap.trans_lt hx_mem.1) (lt_of_le_of_ne hx_mem.2 hxq)
    simp [hnot_l, hlt_r]
  have h3 : ∀ᵐ x ∂volume, x ∈ uIoc q b →
      (if x < l * t then A else if x < r * t then rarefactionOneFan g h₁ u₁ (x / t) else B) i =
        B i := by
    rw [uIoc_of_le hqb]; filter_upwards with x hx_mem
    have hnot_r : ¬ x < r * t := not_lt_of_gt (lt_of_clamp_lt hx_mem.1 hx_mem.2)
    have hnot_l : ¬ x < l * t := fun h ↦ hnot_r (h.trans_le (mul_le_mul_of_nonneg_right hlr ht.le))
    simp [hnot_l, hnot_r]
  refine ⟨⟨(intervalIntegrable_const (c := A i)).congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr h1).mono fun _ h ↦ h.symm),
    (intervalIntegrable_rarefactionOneFan_comp (g := g) (h₁ := h₁) (u₁ := u₁) (t := t) i).congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr h2).mono fun _ h ↦ h.symm),
    (intervalIntegrable_const (c := B i)).congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr h3).mono fun _ h ↦ h.symm)⟩, h1, h2, h3⟩

private lemma intervalIntegrable_piecewise_fan {g h₁ u₁ l r a b t : ℝ}
    {A B : Fin 2 → ℝ} (hlr : l ≤ r) (ht : 0 < t) (hab : a ≤ b) (i : Fin 2) :
    IntervalIntegrable (fun x ↦
      (if x < l * t then A else if x < r * t then rarefactionOneFan g h₁ u₁ (x / t) else B) i)
      volume a b := by
  obtain ⟨⟨hi1, hi2, hi3⟩, _⟩ := piecewise_fan_pieces (g := g) (h₁ := h₁) (u₁ := u₁) hlr ht hab i
  exact (hi1.trans hi2).trans hi3

private lemma intervalIntegral_piecewise_fan_eq {g h₁ u₁ l r a b t : ℝ}
    {A B : Fin 2 → ℝ} (hg : 0 < g) (hlr : l ≤ r) (ht : 0 < t) (hab : a ≤ b) (i : Fin 2) :
    ∫ x in a..b,
      (if x < l * t then A else if x < r * t then rarefactionOneFan g h₁ u₁ (x / t) else B) i =
      let p := max a (min b (l * t))
      let q := max a (min b (r * t))
      (p - a) * A i + (fanAntiComp g h₁ u₁ i t q - fanAntiComp g h₁ u₁ i t p) + (b - q) * B i := by
  obtain ⟨⟨hi1, hi2, hi3⟩, h1, h2, h3⟩ :=
    piecewise_fan_pieces (g := g) (h₁ := h₁) (u₁ := u₁) hlr ht hab i
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_congr_ae h1, intervalIntegral.integral_congr_ae h2,
    intervalIntegral.integral_congr_ae h3,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    intervalIntegral_rarefactionFan_sub hg ht.ne' i, smul_eq_mul, smul_eq_mul]

private lemma continuousOn_piecewise_fan_Ioi {g h₁ u₁ l r a b : ℝ} {A B : Fin 2 → ℝ} (i : Fin 2) :
    ContinuousOn (fun t ↦
      let p := max a (min b (l * t))
      let q := max a (min b (r * t))
      (p - a) * A i + (fanAntiComp g h₁ u₁ i t q - fanAntiComp g h₁ u₁ i t p) + (b - q) * B i)
      (Ioi 0) := by
  let pfn : ℝ → ℝ := fun t ↦ max a (min b (l * t))
  let qfn : ℝ → ℝ := fun t ↦ max a (min b (r * t))
  have hp_cont : ContinuousOn pfn (Ioi 0) := by dsimp [pfn]; fun_prop
  have hq_cont : ContinuousOn qfn (Ioi 0) := by dsimp [qfn]; fun_prop
  have hA1 : ContinuousOn (fun t ↦ fanAntiComp g h₁ u₁ i t (qfn t)) (Ioi 0) :=
    continuousOn_fanAntiComp i (fun _ ht ↦ ne_of_gt ht) hq_cont
  have hA2 : ContinuousOn (fun t ↦ fanAntiComp g h₁ u₁ i t (pfn t)) (Ioi 0) :=
    continuousOn_fanAntiComp i (fun _ ht ↦ ne_of_gt ht) hp_cont
  exact (((hp_cont.sub continuousOn_const).mul continuousOn_const).add (hA1.sub hA2)).add
    ((continuousOn_const.sub hq_cont).mul continuousOn_const)

theorem intervalIntegral_step_ray_continuousOn {c : ℝ} {A B : Fin 2 → ℝ}
    {a b T : ℝ} (hab : a ≤ b) (hb0 : b ≤ 0) (_hc0 : c ≤ 0) (i : Fin 2) :
    ContinuousOn (fun t ↦ ∫ x in a..b,
      (if t ≤ 0 then A else if x < c * t then A else B) i) (Icc 0 T) := by
  let g_cont : ℝ → ℝ := fun t ↦
    (max a (min b (c * t)) - a) * A i + (b - max a (min b (c * t))) * B i
  have hg_cont : ContinuousOn g_cont (Icc 0 T) := by dsimp [g_cont]; fun_prop
  refine hg_cont.congr fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [g_cont, mul_zero, min_eq_left hb0, max_eq_right hab]
  · have ht_not : ¬ t ≤ 0 := not_le_of_gt ht_pos
    let p := max a (min b (c * t))
    have hap : a ≤ p := le_max_left _ _
    have hpb : p ≤ b := max_le hab (min_le_left _ _)
    have h1 : ∀ᵐ x ∂volume, x ∈ uIoc a p →
        (if t ≤ 0 then A else if x < c * t then A else B) i = A i := by
      rw [uIoc_of_le hap]
      filter_upwards [ae_ne_real'' p] with x hxp hx_mem
      have hlt : x < c * t := lt_of_lt_clamp hx_mem.1 (lt_of_le_of_ne hx_mem.2 hxp)
      simp [ht_not, hlt]
    have h2 : ∀ᵐ x ∂volume, x ∈ uIoc p b →
        (if t ≤ 0 then A else if x < c * t then A else B) i = B i := by
      rw [uIoc_of_le hpb]
      filter_upwards with x hx_mem
      have hnot : ¬ x < c * t := not_lt_of_gt (lt_of_clamp_lt hx_mem.1 hx_mem.2)
      simp [ht_not, hnot]
    have hi1 : IntervalIntegrable
        (fun x ↦ (if t ≤ 0 then A else if x < c * t then A else B) i) volume a p :=
      (intervalIntegrable_const (c := A i)).congr_ae
        (((ae_restrict_iff' measurableSet_uIoc).mpr h1).mono fun _ h ↦ h.symm)
    have hi2 : IntervalIntegrable
        (fun x ↦ (if t ≤ 0 then A else if x < c * t then A else B) i) volume p b :=
      (intervalIntegrable_const (c := B i)).congr_ae
        (((ae_restrict_iff' measurableSet_uIoc).mpr h2).mono fun _ h ↦ h.symm)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_congr_ae h1, intervalIntegral.integral_congr_ae h2,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]

theorem intervalIntegral_leftRaref_continuousOn {g l₁ r₁ : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    {a b T : ℝ} (hg : 0 < g) (hab : a ≤ b) (hb0 : b ≤ 0) (hlr : l₁ < r₁) (hr0 : r₁ ≤ 0)
    (i : Fin 2) :
    ContinuousOn (fun t ↦ ∫ x in a..b,
      (if t ≤ 0 then Vₗ
        else if x < l₁ * t then Vₗ
        else if x < r₁ * t then rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / t)
        else V₀) i) (Icc 0 T) := by
  let F : ℝ → ℝ := fun t ↦ ∫ x in a..b,
    (if t ≤ 0 then Vₗ
      else if x < l₁ * t then Vₗ
      else if x < r₁ * t then rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / t)
      else V₀) i
  let G : ℝ → ℝ := fun t ↦
    let p := max a (min b (l₁ * t))
    let q := max a (min b (r₁ * t))
    (p - a) * Vₗ i + (fanAntiComp g (Vₗ 0) (Vₗ 1) i t q - fanAntiComp g (Vₗ 0) (Vₗ 1) i t p) +
      (b - q) * V₀ i
  have hF_eq_G : ∀ t > 0, F t = G t := by
    intro t ht_pos
    have hpw := intervalIntegral_piecewise_fan_eq (h₁ := Vₗ 0) (u₁ := Vₗ 1)
      (A := Vₗ) (B := V₀) hg hlr.le ht_pos hab i
    refine (intervalIntegral.integral_congr_ae ?_).trans hpw
    filter_upwards with x _
    simp [ht_pos.not_ge]
  have hG_cont : ContinuousOn G (Ioi 0) := continuousOn_piecewise_fan_Ioi i
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · refine (continuousWithinAt_Ici_of_Ioi' ?_).mono Icc_subset_Ici_self
    have hF0 : (∫ x in a..b, (if (0 : ℝ) ≤ 0 then Vₗ
        else if x < l₁ * 0 then Vₗ
        else if x < r₁ * 0 then rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / 0)
        else V₀) i) = (b - a) * Vₗ i := by simp
    rw [hF0]
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp only [sub_self, zero_mul]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      simp
    · have hl_neg : l₁ < 0 := hlr.trans_le hr0
      rcases eq_or_lt_of_le hb0 with rfl | hb_neg
      · let C := l₁ * Vₗ i + (fanAntiComp g (Vₗ 0) (Vₗ 1) i 1 r₁ -
            fanAntiComp g (Vₗ 0) (Vₗ 1) i 1 l₁) - r₁ * V₀ i
        have hδ0 : 0 < (-a) / (-l₁) := div_pos (neg_pos.mpr hab_lt) (neg_pos.mpr hl_neg)
        have hev : F =ᶠ[𝓝[>] 0] fun s ↦ (-a) * Vₗ i + s * C := by
          rw [EventuallyEq, eventually_nhdsWithin_iff]
          filter_upwards [Iio_mem_nhds hδ0] with s hs_lt hs_pos
          have hsl : a < l₁ * s := by
            have : s * (-l₁) < -a := (lt_div_iff₀ (neg_pos.mpr hl_neg)).mp hs_lt
            linarith
          have hs_r0 : r₁ * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr0 hs_pos.le
          have hs_lr : l₁ * s ≤ r₁ * s := mul_le_mul_of_nonneg_right hlr.le hs_pos.le
          have hp : max a (min 0 (l₁ * s)) = l₁ * s := by
            rw [min_eq_right (hs_lr.trans hs_r0), max_eq_right hsl.le]
          have hq : max a (min 0 (r₁ * s)) = r₁ * s := by
            rw [min_eq_right hs_r0, max_eq_right (hsl.le.trans hs_lr)]
          rw [hF_eq_G s hs_pos]
          dsimp [G]
          rw [hp, hq, fanAntiComp_scale g (Vₗ 0) (Vₗ 1) i hs_pos.ne',
            fanAntiComp_scale g (Vₗ 0) (Vₗ 1) i hs_pos.ne']
          dsimp [C]
          ring
        have htend : Tendsto (fun s ↦ (-a) * Vₗ i + s * C) (𝓝[>] 0) (𝓝 ((0 - a) * Vₗ i)) := by
          have : (0 - a) * Vₗ i = (-a) * Vₗ i + 0 * C := by ring
          rw [this]
          exact tendsto_const_nhds.add (continuousWithinAt_id.tendsto.mul_const C)
        exact htend.congr' hev.symm
      · have hδ0 : 0 < (-b) / (-l₁) := div_pos (neg_pos.mpr hb_neg) (neg_pos.mpr hl_neg)
        have hev : F =ᶠ[𝓝[>] 0] fun _ ↦ (b - a) * Vₗ i := by
          rw [EventuallyEq, eventually_nhdsWithin_iff]
          filter_upwards [Iio_mem_nhds hδ0] with s hs_lt hs_pos
          have hsl : b < l₁ * s := by
            have : s * (-l₁) < -b := (lt_div_iff₀ (neg_pos.mpr hl_neg)).mp hs_lt
            linarith
          have hs_lr : l₁ * s ≤ r₁ * s := mul_le_mul_of_nonneg_right hlr.le hs_pos.le
          have hp : max a (min b (l₁ * s)) = b := by
            rw [min_eq_left hsl.le, max_eq_right hab]
          have hq : max a (min b (r₁ * s)) = b := by
            rw [min_eq_left (hsl.le.trans hs_lr), max_eq_right hab]
          rw [hF_eq_G s hs_pos]
          dsimp [G]
          rw [hp, hq]
          ring
        exact tendsto_const_nhds.congr' hev.symm
  · have hcont_G_t : ContinuousWithinAt G (Ioi 0) t := hG_cont t ht_pos
    have hcont_nhds : ContinuousAt G t := hcont_G_t.continuousAt (isOpen_Ioi.mem_nhds ht_pos)
    have hev : F =ᶠ[𝓝 t] G := by
      filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with s hs
      exact hF_eq_G s hs
    exact (hcont_nhds.congr_of_eventuallyEq hev).continuousWithinAt

theorem intervalIntegral_rightVac_continuousOn {g h₁ u₁ a b T : ℝ}
    (hg : 0 < g) (_hh₁ : 0 ≤ h₁) (hab : a ≤ b) (ha0 : 0 ≤ a)
    (hlam : 0 ≤ u₁ - Real.sqrt (g * h₁)) (i : Fin 2) :
    ContinuousOn (fun t ↦ ∫ x in a..b, rarefactionVacuumProfile g h₁ u₁ x t i) (Icc 0 T) := by
  let l₁ := u₁ - Real.sqrt (g * h₁)
  let r₁ := u₁ + 2 * Real.sqrt (g * h₁)
  have hlr : l₁ ≤ r₁ := by dsimp [l₁, r₁]; linarith [Real.sqrt_nonneg (g * h₁)]
  have h0i : (![0, 0] : Fin 2 → ℝ) i = 0 := by fin_cases i <;> rfl
  let F : ℝ → ℝ := fun t ↦ ∫ x in a..b, rarefactionVacuumProfile g h₁ u₁ x t i
  let G : ℝ → ℝ := fun t ↦
    let p := max a (min b (l₁ * t))
    let q := max a (min b (r₁ * t))
    (p - a) * (![h₁, u₁] : Fin 2 → ℝ) i +
      (fanAntiComp g h₁ u₁ i t q - fanAntiComp g h₁ u₁ i t p) + (b - q) * (![0, 0] : Fin 2 → ℝ) i
  have hF_eq_G : ∀ t > 0, F t = G t := by
    intro t ht_pos
    have hpw := intervalIntegral_piecewise_fan_eq (h₁ := h₁) (u₁ := u₁)
      (A := ![h₁, u₁]) (B := ![0, 0]) hg hlr ht_pos hab i
    refine (intervalIntegral.integral_congr_ae ?_).trans hpw
    filter_upwards with x _
    simp [rarefactionVacuumProfile_def, ht_pos.not_ge, l₁, r₁]
  have hG_cont : ContinuousOn G (Ioi 0) := continuousOn_piecewise_fan_Ioi i
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · refine (continuousWithinAt_Ici_of_Ioi' ?_).mono Icc_subset_Ici_self
    have hF0 : (∫ x in a..b, rarefactionVacuumProfile g h₁ u₁ x 0 i) = 0 := by
      simp [rarefactionVacuumProfile_def, h0i]
    rw [hF0]
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      simp
    · rcases eq_or_lt_of_le ha0 with rfl | ha_pos
      · let C := l₁ * (![h₁, u₁] : Fin 2 → ℝ) i +
          (fanAntiComp g h₁ u₁ i 1 r₁ - fanAntiComp g h₁ u₁ i 1 l₁)
        have hM : 0 < r₁ + 1 := by linarith [hlam.trans hlr]
        have hδ0 : 0 < b / (r₁ + 1) := div_pos hab_lt hM
        have hev : F =ᶠ[𝓝[>] 0] fun s ↦ s * C := by
          rw [EventuallyEq, eventually_nhdsWithin_iff]
          filter_upwards [Iio_mem_nhds hδ0] with s hs_lt hs_pos
          have hsr : r₁ * s ≤ b := by
            have h1 : s * (r₁ + 1) < b := (lt_div_iff₀ hM).mp hs_lt
            nlinarith [hs_pos]
          have hs_l0 : 0 ≤ l₁ * s := mul_nonneg hlam hs_pos.le
          have hs_lr : l₁ * s ≤ r₁ * s := mul_le_mul_of_nonneg_right hlr hs_pos.le
          have hp : max 0 (min b (l₁ * s)) = l₁ * s := by
            rw [min_eq_right (hs_lr.trans hsr), max_eq_right hs_l0]
          have hq : max 0 (min b (r₁ * s)) = r₁ * s := by
            rw [min_eq_right hsr, max_eq_right (hs_l0.trans hs_lr)]
          rw [hF_eq_G s hs_pos]
          dsimp [G]
          rw [hp, hq, fanAntiComp_scale g h₁ u₁ i hs_pos.ne',
            fanAntiComp_scale g h₁ u₁ i hs_pos.ne', h0i]
          dsimp [C]
          ring
        have htend : Tendsto (fun s ↦ s * C) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi 0)).tendsto.mul_const C)
        exact htend.congr' hev.symm
      · have hM : 0 < r₁ + 1 := by linarith [hlam.trans hlr]
        have hδ0 : 0 < a / (r₁ + 1) := div_pos ha_pos hM
        have hev : F =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
          rw [EventuallyEq, eventually_nhdsWithin_iff]
          filter_upwards [Iio_mem_nhds hδ0] with s hs_lt hs_pos
          have hsr : r₁ * s < a := by
            have h1 : s * (r₁ + 1) < a := (lt_div_iff₀ hM).mp hs_lt
            nlinarith [hs_pos]
          have hs_lr : l₁ * s ≤ r₁ * s := mul_le_mul_of_nonneg_right hlr hs_pos.le
          have hp : max a (min b (l₁ * s)) = a := by
            rw [min_eq_right ((hs_lr.trans hsr.le).trans hab), max_eq_left (hs_lr.trans hsr.le)]
          have hq : max a (min b (r₁ * s)) = a := by
            rw [min_eq_right (hsr.le.trans hab), max_eq_left hsr.le]
          rw [hF_eq_G s hs_pos]
          dsimp [G]
          rw [hp, hq, h0i]
          ring
        exact tendsto_const_nhds.congr' hev.symm
  · have hcont_G_t : ContinuousWithinAt G (Ioi 0) t := hG_cont t ht_pos
    have hcont_nhds : ContinuousAt G t := hcont_G_t.continuousAt (isOpen_Ioi.mem_nhds ht_pos)
    have hev : F =ᶠ[𝓝 t] G := by
      filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with s hs
      exact hF_eq_G s hs
    exact (hcont_nhds.congr_of_eventuallyEq hev).continuousWithinAt

theorem intervalIntegrable_leftRaref {g l₁ r₁ : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    {a b t : ℝ} (hab : a ≤ b) (hlr : l₁ < r₁) (i : Fin 2) :
    IntervalIntegrable (fun x ↦
      (if t ≤ 0 then Vₗ
        else if x < l₁ * t then Vₗ
        else if x < r₁ * t then rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / t)
        else V₀) i) volume a b := by
  by_cases ht : t ≤ 0
  · refine (intervalIntegrable_const (c := Vₗ i)).congr_ae ?_
    filter_upwards with x; simp [ht]
  · refine (intervalIntegrable_piecewise_fan (g := g) (h₁ := Vₗ 0) (u₁ := Vₗ 1)
      (A := Vₗ) (B := V₀) hlr.le (lt_of_not_ge ht) hab i).congr_ae ?_
    filter_upwards with x; simp [ht]

theorem intervalIntegrable_rightVac {g h₁ u₁ a b t : ℝ}
    (hab : a ≤ b) (_hh₁ : 0 ≤ h₁) (i : Fin 2) :
    IntervalIntegrable (fun x ↦ rarefactionVacuumProfile g h₁ u₁ x t i) volume a b := by
  by_cases ht : t ≤ 0
  · refine (intervalIntegrable_const (c := (![0, 0] : Fin 2 → ℝ) i)).congr_ae ?_
    filter_upwards with x; simp [rarefactionVacuumProfile_def, ht]
  · have hlr : u₁ - Real.sqrt (g * h₁) ≤ u₁ + 2 * Real.sqrt (g * h₁) := by
      linarith [Real.sqrt_nonneg (g * h₁)]
    refine (intervalIntegrable_piecewise_fan (g := g) (h₁ := h₁) (u₁ := u₁)
      (A := ![h₁, u₁]) (B := ![0, 0]) hlr (lt_of_not_ge ht) hab i).congr_ae ?_
    filter_upwards with x; simp [rarefactionVacuumProfile_def, ht]

theorem isSWStrip_const {g b_bed τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {V : Fin 2 → ℝ}
    (hδ : 0 < δ) (hV : 0 ≤ V 0)
    (hle : ∀ t ∈ Ico τ (τ + δ), α t ≤ β t)
    (hα_tau : HasDerivWithinAt α (α' τ) (Ici τ) τ)
    (hβ_tau : HasDerivWithinAt β (β' τ) (Ici τ) τ)
    (hα_oo : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt α (α' t) t)
    (hβ_oo : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt β (β' t) t)
    (hα'_cont : ContinuousOn α' (Ioo τ (τ + δ)))
    (hβ'_cont : ContinuousOn β' (Ioo τ (τ + δ)))
    (hα'_tend : Tendsto α' (𝓝[>] τ) (𝓝 (α' τ)))
    (hβ'_tend : Tendsto β' (𝓝[>] τ) (𝓝 (β' τ)))
    (hW_oo : ∀ t ∈ Ioo τ (τ + δ), ∀ x ∈ Ioo (α t) (β t), W x t = V)
    (hW_tau : α τ < β τ → ∀ x ∈ Ioo (α τ) (β τ), W x τ = V) :
    IsSWStrip g b_bed τ δ W α β α' β' V V := by
  have hSW : IsSmoothSWOn g (fun _ _ ↦ V) univ := by
    refine ⟨contDiffOn_const, fun x t _ ↦ ?_⟩
    refine ⟨hV, 0, 0, 0, 0, hasDerivAt_const t (V 0), hasDerivAt_const x (V 0),
      hasDerivAt_const t (V 1), hasDerivAt_const x (V 1), by ring, by ring⟩
  have hint_eq : ∀ t ∈ Ico τ (τ + δ),
      (∫ x in (α t)..(β t), swEnergy g b_bed (W x t)) = (β t - α t) * swEnergy g b_bed V := by
    intro t ht
    rcases eq_or_lt_of_le (hle t ht) with heq | hlt
    · simp [heq]
    · have hW_t : ∀ x ∈ Ioo (α t) (β t), W x t = V := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
        · exact hW_tau hlt
        · exact hW_oo t ⟨ht_gt, ht.2⟩
      have hae : ∀ᵐ x ∂volume, x ∈ uIoc (α t) (β t) →
          swEnergy g b_bed (W x t) = swEnergy g b_bed V := by
        rw [uIoc_of_le hlt.le]
        filter_upwards [ae_ne_real'' (β t)] with x hxb hx_mem
        exact congrArg (swEnergy g b_bed) (hW_t x ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hxb⟩)
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
  refine ⟨hle, hα_tau, hβ_tau, hα_oo, hβ_oo, hα'_cont, hβ'_cont, hα'_tend, hβ'_tend,
    ⟨fun _ _ ↦ V, univ, isOpen_univ, hSW, fun _ _ _ _ ↦ mem_univ _,
      fun t ht x hx ↦ hW_oo t ht x hx, tendsto_const_nhds, tendsto_const_nhds,
      fun hlt ↦ ⟨fun _ _ ↦ mem_univ _, hW_tau hlt⟩⟩, ?_⟩
  have hcont_lin : ContinuousWithinAt (fun t ↦ (β t - α t) * swEnergy g b_bed V) (Ici τ) τ :=
    (hβ_tau.continuousWithinAt.sub hα_tau.continuousWithinAt).mul_const _
  have hev : (fun t ↦ ∫ x in (α t)..(β t), swEnergy g b_bed (W x t)) =ᶠ[𝓝[≥] τ]
      fun t ↦ (β t - α t) * swEnergy g b_bed V := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (lt_add_of_pos_right τ hδ)] with t ht_lt ht_ge
    exact hint_eq t ⟨ht_ge, ht_lt⟩
  exact hcont_lin.congr_of_eventuallyEq hev (hint_eq τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩)

private def rarefactionEnAnti (g b h₁ u₁ ξ : ℝ) : ℝ :=
  let V := rarefactionOneFan g h₁ u₁ ξ
  ξ * swEnergy g b V - swLitEnergyFlux g b V

private lemma hasDerivAt_rarefactionEnAnti {g b h₁ u₁ ξ : ℝ} (hg : 0 < g) :
    HasDerivAt (rarefactionEnAnti g b h₁ u₁) (swEnergy g b (rarefactionOneFan g h₁ u₁ ξ)) ξ := by
  set A := u₁ + 2 * Real.sqrt (g * h₁)
  have h0 : HasDerivAt (fun s ↦ rarefactionOneFan g h₁ u₁ s 0) (-(2 * (A - ξ)) / (9 * g)) ξ := by
    change HasDerivAt (fun s ↦ (A - s) ^ 2 / (9 * g)) _ ξ
    have hs : HasDerivAt (fun s ↦ A - s) (-1) ξ := by
      simpa using (hasDerivAt_const ξ A).fun_sub (hasDerivAt_id ξ)
    refine ((hs.fun_pow 2).div_const (9 * g)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have h1 : HasDerivAt (fun s ↦ rarefactionOneFan g h₁ u₁ s 1) (2 / 3) ξ := by
    change HasDerivAt (fun s ↦ (A + 2 * s) / 3) _ ξ
    refine (((hasDerivAt_const ξ A).fun_add
      ((hasDerivAt_id ξ).const_mul 2)).div_const 3).congr_deriv ?_
    ring
  have hη : HasDerivAt (fun s ↦ swEnergy g b (rarefactionOneFan g h₁ u₁ s))
      ((-(2 * (A - ξ)) / (9 * g)) *
          ((rarefactionOneFan g h₁ u₁ ξ 1) ^ 2 / 2 + g * rarefactionOneFan g h₁ u₁ ξ 0 + b) +
        rarefactionOneFan g h₁ u₁ ξ 0 * rarefactionOneFan g h₁ u₁ ξ 1 * (2 / 3)) ξ := by
    change HasDerivAt (fun s ↦ rarefactionOneFan g h₁ u₁ s 0 *
        (rarefactionOneFan g h₁ u₁ s 1 ^ 2 / 2) +
        g / 2 * rarefactionOneFan g h₁ u₁ s 0 ^ 2 +
        b * rarefactionOneFan g h₁ u₁ s 0) _ ξ
    have ha := h0.fun_mul ((h1.fun_pow 2).div_const 2)
    have hb := (h0.fun_pow 2).const_mul (g / 2)
    have hc := h0.const_mul b
    refine ((ha.fun_add hb).fun_add hc).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hQ : HasDerivAt (fun s ↦ swLitEnergyFlux g b (rarefactionOneFan g h₁ u₁ s))
      ((2 * g * rarefactionOneFan g h₁ u₁ ξ 0 * rarefactionOneFan g h₁ u₁ ξ 1 +
          b * rarefactionOneFan g h₁ u₁ ξ 1 + rarefactionOneFan g h₁ u₁ ξ 1 ^ 3 / 2) *
          (-(2 * (A - ξ)) / (9 * g)) +
        (3 / 2 * rarefactionOneFan g h₁ u₁ ξ 0 * rarefactionOneFan g h₁ u₁ ξ 1 ^ 2 +
          g * rarefactionOneFan g h₁ u₁ ξ 0 ^ 2 +
          b * rarefactionOneFan g h₁ u₁ ξ 0) * (2 / 3)) ξ := by
    change HasDerivAt (fun s ↦ (g * rarefactionOneFan g h₁ u₁ s 1 * rarefactionOneFan g h₁ u₁ s 0 *
        (rarefactionOneFan g h₁ u₁ s 0 + b) +
        rarefactionOneFan g h₁ u₁ s 0 * (rarefactionOneFan g h₁ u₁ s 1 ^ 3 / 2)) +
        (1 - g) * b * rarefactionOneFan g h₁ u₁ s 0 * rarefactionOneFan g h₁ u₁ s 1) _ ξ
    have hq1 := (((((h1.const_mul g).fun_mul h0).fun_mul
      (h0.fun_add (hasDerivAt_const ξ b))).fun_add
      (h0.fun_mul ((h1.fun_pow 3).div_const 2))).fun_add
      ((h0.const_mul ((1 - g) * b)).fun_mul h1))
    refine hq1.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
  have hd := (((hasDerivAt_id ξ).fun_mul hη).fun_sub hQ)
  refine hd.congr_deriv ?_
  simp only [id_eq, one_mul, swEnergy_def, rarefactionOneFan_zero, rarefactionOneFan_one, A]
  field_simp [hg.ne']
  ring

private lemma isSWStrip_raref1Fan {g b_bed τ δ h₁ u₁ l r : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    (hg : 0 < g) (hτ : 0 ≤ τ) (hδ : 0 < δ) (hlr : l ≤ r)
    (hW_oo : ∀ t ∈ Ioo τ (τ + δ), ∀ x ∈ Ioo (l * t) (r * t),
      W x t = rarefactionOneFan g h₁ u₁ (x / t))
    (hW_tau : 0 < τ → l < r → ∀ x ∈ Ioo (l * τ) (r * τ),
      W x τ = rarefactionOneFan g h₁ u₁ (x / τ)) :
    IsSWStrip g b_bed τ δ W (fun t ↦ l * t) (fun t ↦ r * t) (fun _ ↦ l) (fun _ ↦ r)
      (rarefactionOneFan g h₁ u₁ l) (rarefactionOneFan g h₁ u₁ r) := by
  have hle : ∀ t ∈ Ico τ (τ + δ), l * t ≤ r * t := fun t ht ↦
    mul_le_mul_of_nonneg_right hlr (hτ.trans ht.1)
  have hα_tau : HasDerivWithinAt (fun t ↦ l * t) l (Ici τ) τ :=
    (((hasDerivAt_id τ).const_mul l).congr_deriv (by simp)).hasDerivWithinAt
  have hβ_tau : HasDerivWithinAt (fun t ↦ r * t) r (Ici τ) τ :=
    (((hasDerivAt_id τ).const_mul r).congr_deriv (by simp)).hasDerivWithinAt
  have hα_oo : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt (fun s ↦ l * s) l t := fun t _ ↦
    ((hasDerivAt_id t).const_mul l).congr_deriv (by simp)
  have hβ_oo : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt (fun s ↦ r * s) r t := fun t _ ↦
    ((hasDerivAt_id t).const_mul r).congr_deriv (by simp)
  let U : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 < p.2 }
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hSW := rarefactionOneFan_isSmoothSWOn (h₁ := h₁) (u₁ := u₁) hg
  have hA_tend : Tendsto (fun t ↦ rarefactionOneFan g h₁ u₁ ((l * t) / t)) (𝓝[>] τ)
      (𝓝 (rarefactionOneFan g h₁ u₁ l)) := by
    refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards with t ht_gt
    have ht_pos : 0 < t := hτ.trans_lt ht_gt
    rw [mul_div_cancel_right₀ _ ht_pos.ne']
  have hB_tend : Tendsto (fun t ↦ rarefactionOneFan g h₁ u₁ ((r * t) / t)) (𝓝[>] τ)
      (𝓝 (rarefactionOneFan g h₁ u₁ r)) := by
    refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards with t ht_gt
    have ht_pos : 0 < t := hτ.trans_lt ht_gt
    rw [mul_div_cancel_right₀ _ ht_pos.ne']
  let C := rarefactionEnAnti g b_bed h₁ u₁ r - rarefactionEnAnti g b_bed h₁ u₁ l
  have hint_eq : ∀ t ∈ Ico τ (τ + δ),
      (∫ x in (l * t)..(r * t), swEnergy g b_bed (W x t)) = t * C := by
    intro t ht
    rcases eq_or_lt_of_le (hτ.trans ht.1) with rfl | ht_pos
    · simp
    · rcases eq_or_lt_of_le hlr with rfl | hlr_lt
      · simp [C]
      · have hW_t : ∀ x ∈ Ioo (l * t) (r * t), W x t = rarefactionOneFan g h₁ u₁ (x / t) := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
          · exact hW_tau ht_pos hlr_lt
          · exact hW_oo t ⟨ht_gt, ht.2⟩
        have hlt_x : l * t < r * t := mul_lt_mul_of_pos_right hlr_lt ht_pos
        have hae : ∀ᵐ x ∂volume, x ∈ uIoc (l * t) (r * t) →
            swEnergy g b_bed (W x t) = swEnergy g b_bed (rarefactionOneFan g h₁ u₁ (x / t)) := by
          rw [uIoc_of_le hlt_x.le]
          filter_upwards [ae_ne_real'' (r * t)] with x hxr hx_mem
          exact congrArg (swEnergy g b_bed) (hW_t x ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hxr⟩)
        have hcont_en :
            Continuous (fun x ↦ swEnergy g b_bed (rarefactionOneFan g h₁ u₁ (x / t))) := by
          simp only [swEnergy_def, rarefactionOneFan_zero, rarefactionOneFan_one]; fun_prop
        have hftc : ∫ x in (l * t)..(r * t),
            swEnergy g b_bed (rarefactionOneFan g h₁ u₁ (x / t)) =
            t * rarefactionEnAnti g b_bed h₁ u₁ (r * t / t) -
              t * rarefactionEnAnti g b_bed h₁ u₁ (l * t / t) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun x ↦ t * rarefactionEnAnti g b_bed h₁ u₁ (x / t)) ?_
            (hcont_en.intervalIntegrable _ _)
          intro x _
          have hd := (hasDerivAt_rarefactionEnAnti (b := b_bed) (h₁ := h₁) (u₁ := u₁)
            (ξ := x / t) hg).comp x ((hasDerivAt_id x).div_const t)
          refine (hd.const_mul t).congr_deriv ?_
          field_simp [ht_pos.ne']
        rw [intervalIntegral.integral_congr_ae hae, hftc,
          mul_div_cancel_right₀ _ ht_pos.ne', mul_div_cancel_right₀ _ ht_pos.ne']
        dsimp [C]; ring
  refine ⟨hle, hα_tau, hβ_tau, hα_oo, hβ_oo, continuousOn_const, continuousOn_const,
    tendsto_const_nhds, tendsto_const_nhds,
    ⟨fun x t ↦ rarefactionOneFan g h₁ u₁ (x / t), U, hU, hSW,
      fun t ht x _ ↦ hτ.trans_lt ht.1, hW_oo, hA_tend, hB_tend,
      fun hlt ↦ ?_⟩, ?_⟩
  · have hτ_pos : 0 < τ := by
      rcases eq_or_lt_of_le hτ with rfl | hpos
      · simp at hlt
      · exact hpos
    have hlr_lt : l < r := lt_of_mul_lt_mul_right hlt hτ
    exact ⟨fun _ _ ↦ hτ_pos, hW_tau hτ_pos hlr_lt⟩
  · have hcont_lin : ContinuousWithinAt (fun t ↦ t * C) (Ici τ) τ :=
      continuousWithinAt_id.mul_const C
    have hev : (fun t ↦ ∫ x in (l * t)..(r * t), swEnergy g b_bed (W x t)) =ᶠ[𝓝[≥] τ]
        fun t ↦ t * C := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds (lt_add_of_pos_right τ hδ)] with t ht_lt ht_ge
      exact hint_eq t ⟨ht_ge, ht_lt⟩
    exact hcont_lin.congr_of_eventuallyEq hev (hint_eq τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩)

private lemma rarefactionOneFan_left_eq_vec {g : ℝ} {V : Fin 2 → ℝ}
    (hg : 0 < g) (hV : 0 ≤ V 0) :
    rarefactionOneFan g (V 0) (V 1) (V 1 - Real.sqrt (g * V 0)) = V := by
  have heq := rarefactionOneFan_left_eq hg hV (u₁ := V 1)
  have hvec : ![V 0, V 1] = V := by ext i; fin_cases i <;> rfl
  exact heq.trans hvec

private lemma rarefactionOneFan_right_of_oneRarefaction' {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (hR1 : IsOneRarefaction g Vₗ V₀) :
    rarefactionOneFan g (Vₗ 0) (Vₗ 1) (V₀ 1 - Real.sqrt (g * V₀ 0)) = V₀ := by
  rcases hR1 with ⟨hh₀, _, hu₀⟩
  rw [oneRarefactionVelocity_def] at hu₀
  have hs₀ : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
  ext i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [rarefactionOneFan_zero]
    have hdiff : Vₗ 1 + 2 * Real.sqrt (g * Vₗ 0) - (V₀ 1 - Real.sqrt (g * V₀ 0)) =
        3 * Real.sqrt (g * V₀ 0) := by linarith
    rw [hdiff]
    have hsq : (3 * Real.sqrt (g * V₀ 0)) ^ 2 = 9 * (g * V₀ 0) := by
      calc (3 * Real.sqrt (g * V₀ 0)) ^ 2 = 9 * Real.sqrt (g * V₀ 0) ^ 2 := by ring
        _ = 9 * (g * V₀ 0) := by rw [Real.sq_sqrt (by positivity)]
    rw [hsq]
    field_simp [hg.ne']
  · rw [rarefactionOneFan_one]
    linarith

theorem isSWChain_rightVac {g b₁ τ δ L : ℝ} {V₁ : Fin 2 → ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    (hg : 0 < g) (hτ : 0 ≤ τ) (hδ : 0 < δ) (hL : 0 < L)
    (hvac : IsRightVacuumConnection g V₁)
    (hfront : ∀ t ∈ Ico τ (τ + δ), V₁ = ![0, 0] ∨ (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * t < L)
    (hW_eq : ∀ t ∈ Ico τ (τ + δ), ∀ x ∈ Ioo 0 L,
      W x t = rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x t) :
    ∃ segs_R : List WaveSeg,
      IsSWChain g b₁ τ δ W (fun _ ↦ 0) (fun _ ↦ L) (fun _ ↦ 0) (fun _ ↦ 0) V₁ ![0, 0] segs_R := by
  have h0_oo : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t :=
    fun t _ ↦ hasDerivAt_const t 0
  have hL_oo : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt (fun _ : ℝ ↦ L) 0 t :=
    fun t _ ↦ hasDerivAt_const t L
  have h0_tau : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ici τ) τ :=
    (hasDerivAt_const τ 0).hasDerivWithinAt
  have hL_tau : HasDerivWithinAt (fun _ : ℝ ↦ L) 0 (Ici τ) τ :=
    (hasDerivAt_const τ L).hasDerivWithinAt
  rcases hvac with rfl | hpos_vac
  · have hW0 : ∀ t ∈ Ico τ (τ + δ), ∀ x ∈ Ioo 0 L, W x t = ![0, 0] := by
      intro t ht x hx
      rw [hW_eq t ht x hx]
      rcases eq_or_lt_of_le (hτ.trans ht.1) with rfl | ht_pos
      · simp [rarefactionVacuumProfile_def]
      · simp [rarefactionVacuumProfile_def, ht_pos.not_ge, hx.1.not_gt]
    have hs := isSWStrip_const (g := g) (b_bed := b₁) hδ
      (le_rfl : (0 : ℝ) ≤ (![0, 0] : Fin 2 → ℝ) 0)
      (fun _ _ ↦ hL.le) h0_tau hL_tau h0_oo hL_oo continuousOn_const continuousOn_const
      tendsto_const_nhds tendsto_const_nhds
      (fun t ht ↦ hW0 t ⟨ht.1.le, ht.2⟩) (fun _ ↦ hW0 τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩)
    exact ⟨[], IsSWChain.nondeg hL hs⟩
  · rcases hpos_vac with ⟨hh₁, hu₁, hlam⟩
    let l₁ := PDE.ShallowWater.swEigenvalues g V₁ 0
    let r₁ := V₁ 1 + 2 * Real.sqrt (g * V₁ 0)
    have hl₁_def : l₁ = V₁ 1 - Real.sqrt (g * V₁ 0) := by
      simp [l₁, PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def]
    have hl₁_nonneg : 0 ≤ l₁ := hlam
    have hlt_lr : l₁ < r₁ := by
      rw [hl₁_def]
      have hsq : 0 < Real.sqrt (g * V₁ 0) := Real.sqrt_pos.mpr (mul_pos hg hh₁)
      dsimp [r₁]; linarith
    have hr₁_front : ∀ t ∈ Ico τ (τ + δ), r₁ * t < L := by
      intro t ht
      rcases hfront t ht with h0 | hr
      · exfalso
        have : V₁ 0 = 0 := by simpa using congrArg (fun V ↦ V 0) h0
        linarith
      · exact hr
    have hfan_l : rarefactionOneFan g (V₁ 0) (V₁ 1) l₁ = V₁ := by
      rw [hl₁_def]; exact rarefactionOneFan_left_eq_vec hg hh₁.le
    have hfan_r : rarefactionOneFan g (V₁ 0) (V₁ 1) r₁ = ![0, r₁] :=
      rarefactionOneFan_right_eq g (V₁ 0) (V₁ 1)
    have hW_fan_oo : ∀ t ∈ Ioo τ (τ + δ), ∀ x ∈ Ioo (l₁ * t) (r₁ * t),
        W x t = rarefactionOneFan g (V₁ 0) (V₁ 1) (x / t) := by
      intro t ht x hx
      have ht_pos : 0 < t := hτ.trans_lt ht.1
      have h0x : 0 < x := lt_of_le_of_lt (mul_nonneg hl₁_nonneg ht_pos.le) hx.1
      have hxL : x < L := hx.2.trans (hr₁_front t ⟨ht.1.le, ht.2⟩)
      rw [hW_eq t ⟨ht.1.le, ht.2⟩ x ⟨h0x, hxL⟩]
      have hnot_l : ¬ x < (V₁ 1 - Real.sqrt (g * V₁ 0)) * t := by rw [← hl₁_def]; exact hx.1.not_gt
      have hlt_r : x < (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * t := hx.2
      simp [rarefactionVacuumProfile_def, ht_pos.not_ge, hnot_l, hlt_r]
    have hW_fan_tau : 0 < τ → l₁ < r₁ → ∀ x ∈ Ioo (l₁ * τ) (r₁ * τ),
        W x τ = rarefactionOneFan g (V₁ 0) (V₁ 1) (x / τ) := by
      intro hτ_pos _ x hx
      have h0x : 0 < x := lt_of_le_of_lt (mul_nonneg hl₁_nonneg hτ_pos.le) hx.1
      have hxL : x < L := hx.2.trans (hr₁_front τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩)
      rw [hW_eq τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩ x ⟨h0x, hxL⟩]
      have hnot_l : ¬ x < (V₁ 1 - Real.sqrt (g * V₁ 0)) * τ := by rw [← hl₁_def]; exact hx.1.not_gt
      have hlt_r : x < (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * τ := hx.2
      simp [rarefactionVacuumProfile_def, hτ_pos.not_ge, hnot_l, hlt_r]
    have hstrip_fan := isSWStrip_raref1Fan (b_bed := b₁) hg hτ hδ hlt_lr.le hW_fan_oo hW_fan_tau
    have hstrip_fan' : IsSWStrip g b₁ τ δ W (fun t ↦ l₁ * t) (fun t ↦ r₁ * t)
        (fun _ ↦ l₁) (fun _ ↦ r₁) V₁ ![0, r₁] := by
      simpa only [hfan_l, hfan_r] using hstrip_fan
    have hchain_fan : ∃ segs_f : List WaveSeg,
        IsSWChain g b₁ τ δ W (fun t ↦ l₁ * t) (fun t ↦ r₁ * t)
          (fun _ ↦ l₁) (fun _ ↦ r₁) V₁ ![0, r₁] segs_f := by
      rcases eq_or_lt_of_le hτ with rfl | hτ_pos
      · refine ⟨[⟨.raref1Vac, V₁, ![0, 0], l₁, r₁⟩], IsSWChain.deg (by simp) ?_ hstrip_fan'⟩
        exact Or.inr (Or.inr (Or.inr ⟨⟨hh₁, hu₁, hlam⟩, by simp, rfl, rfl, rfl⟩))
      · exact ⟨[], IsSWChain.nondeg (mul_lt_mul_of_pos_right hlt_lr hτ_pos) hstrip_fan'⟩
    have hr_oo : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt (fun s ↦ r₁ * s) r₁ t := fun t _ ↦
      ((hasDerivAt_id t).const_mul r₁).congr_deriv (by simp)
    have hr_tau : HasDerivWithinAt (fun t ↦ r₁ * t) r₁ (Ici τ) τ :=
      (((hasDerivAt_id τ).const_mul r₁).congr_deriv (by simp)).hasDerivWithinAt
    have hW_vac_oo : ∀ t ∈ Ioo τ (τ + δ), ∀ x ∈ Ioo (r₁ * t) L, W x t = ![0, 0] := by
      intro t ht x hx
      have ht_pos : 0 < t := hτ.trans_lt ht.1
      have h0x : 0 < x := lt_of_le_of_lt (mul_nonneg (hl₁_nonneg.trans hlt_lr.le) ht_pos.le) hx.1
      rw [hW_eq t ⟨ht.1.le, ht.2⟩ x ⟨h0x, hx.2⟩]
      have hnot_r : ¬ x < (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * t := hx.1.not_gt
      have hnot_l : ¬ x < (V₁ 1 - Real.sqrt (g * V₁ 0)) * t := by
        rw [← hl₁_def]
        exact ((mul_le_mul_of_nonneg_right hlt_lr.le ht_pos.le).trans_lt hx.1).not_gt
      simp [rarefactionVacuumProfile_def, ht_pos.not_ge, hnot_l, hnot_r]
    have hW_vac_tau : r₁ * τ < L → ∀ x ∈ Ioo (r₁ * τ) L, W x τ = ![0, 0] := by
      intro _ x hx
      rcases eq_or_lt_of_le hτ with rfl | hτ_pos
      · rw [mul_zero] at hx
        rw [hW_eq 0 ⟨le_rfl, lt_add_of_pos_right 0 hδ⟩ x hx]
        simp [rarefactionVacuumProfile_def]
      · have h0x : 0 < x := lt_of_le_of_lt (mul_nonneg (hl₁_nonneg.trans hlt_lr.le) hτ_pos.le) hx.1
        rw [hW_eq τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩ x ⟨h0x, hx.2⟩]
        have hnot_r : ¬ x < (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * τ := hx.1.not_gt
        have hnot_l : ¬ x < (V₁ 1 - Real.sqrt (g * V₁ 0)) * τ := by
          rw [← hl₁_def]
          exact ((mul_le_mul_of_nonneg_right hlt_lr.le hτ_pos.le).trans_lt hx.1).not_gt
        simp [rarefactionVacuumProfile_def, hτ_pos.not_ge, hnot_l, hnot_r]
    have hstrip_vac := isSWStrip_const (g := g) (b_bed := b₁) hδ
      (le_rfl : (0 : ℝ) ≤ (![0, 0] : Fin 2 → ℝ) 0)
      (fun t ht ↦ (hr₁_front t ht).le) hr_tau hL_tau hr_oo hL_oo continuousOn_const
      continuousOn_const tendsto_const_nhds tendsto_const_nhds hW_vac_oo hW_vac_tau
    have hchain_vac : IsSWChain g b₁ τ δ W (fun t ↦ r₁ * t) (fun _ ↦ L)
        (fun _ ↦ r₁) (fun _ ↦ 0) ![0, 0] ![0, 0] [] :=
      IsSWChain.nondeg (hr₁_front τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩) hstrip_vac
    obtain ⟨segs_f, hc_f⟩ := hchain_fan
    have hchain_r := IsSWChain.join hc_f hchain_vac (Or.inr (Or.inl ⟨by simp, by simp, rfl⟩))
    rcases eq_or_lt_of_le hl₁_nonneg with hl0 | hl_pos
    · have hl_fun : (fun t ↦ l₁ * t) = (fun _ : ℝ ↦ (0 : ℝ)) := by ext t; simp [← hl0]
      have hl_der : (fun _ : ℝ ↦ l₁) = (fun _ : ℝ ↦ (0 : ℝ)) := by ext _; exact hl0.symm
      rw [hl_fun, hl_der] at hchain_r
      exact ⟨_, hchain_r⟩
    · have hl_oo : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt (fun s ↦ l₁ * s) l₁ t := fun t _ ↦
        ((hasDerivAt_id t).const_mul l₁).congr_deriv (by simp)
      have hl_tau : HasDerivWithinAt (fun t ↦ l₁ * t) l₁ (Ici τ) τ :=
        (((hasDerivAt_id τ).const_mul l₁).congr_deriv (by simp)).hasDerivWithinAt
      have hW_const_oo : ∀ t ∈ Ioo τ (τ + δ), ∀ x ∈ Ioo 0 (l₁ * t), W x t = V₁ := by
        intro t ht x hx
        have ht_pos : 0 < t := hτ.trans_lt ht.1
        have hxL : x < L := hx.2.trans
          ((mul_lt_mul_of_pos_right hlt_lr ht_pos).trans (hr₁_front t ⟨ht.1.le, ht.2⟩))
        rw [hW_eq t ⟨ht.1.le, ht.2⟩ x ⟨hx.1, hxL⟩]
        have hlt_l : x < (V₁ 1 - Real.sqrt (g * V₁ 0)) * t := by rw [← hl₁_def]; exact hx.2
        have hvec : ![V₁ 0, V₁ 1] = V₁ := by ext i; fin_cases i <;> rfl
        simp [rarefactionVacuumProfile_def, ht_pos.not_ge, hlt_l, hvec]
      have hW_const_tau : 0 < l₁ * τ → ∀ x ∈ Ioo 0 (l₁ * τ), W x τ = V₁ := by
        intro hpos x hx
        have hτ_pos : 0 < τ := pos_of_mul_pos_right hpos hl₁_nonneg
        have hxL : x < L := hx.2.trans ((mul_lt_mul_of_pos_right hlt_lr hτ_pos).trans
          (hr₁_front τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩))
        rw [hW_eq τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩ x ⟨hx.1, hxL⟩]
        have hlt_l : x < (V₁ 1 - Real.sqrt (g * V₁ 0)) * τ := by rw [← hl₁_def]; exact hx.2
        have hvec : ![V₁ 0, V₁ 1] = V₁ := by ext i; fin_cases i <;> rfl
        simp [rarefactionVacuumProfile_def, hτ_pos.not_ge, hlt_l, hvec]
      have hstrip_const := isSWStrip_const (g := g) (b_bed := b₁) hδ hh₁.le
        (fun t ht ↦ mul_nonneg hl₁_nonneg (hτ.trans ht.1)) h0_tau hl_tau h0_oo hl_oo
        continuousOn_const continuousOn_const tendsto_const_nhds tendsto_const_nhds
        hW_const_oo hW_const_tau
      have hchain_const : ∃ segs_c : List WaveSeg,
          IsSWChain g b₁ τ δ W (fun _ ↦ 0) (fun t ↦ l₁ * t) (fun _ ↦ 0) (fun _ ↦ l₁)
            V₁ V₁ segs_c := by
        rcases eq_or_lt_of_le hτ with rfl | hτ_pos
        · exact ⟨[⟨.const, V₁, V₁, 0, l₁⟩],
            IsSWChain.deg (by simp) (Or.inl ⟨rfl, hl₁_nonneg, rfl⟩) hstrip_const⟩
        · exact ⟨[], IsSWChain.nondeg (mul_pos hl_pos hτ_pos) hstrip_const⟩
      obtain ⟨segs_c, hc_c⟩ := hchain_const
      exact ⟨_, IsSWChain.join hc_c hchain_r (Or.inl ⟨rfl, rfl⟩)⟩

private lemma isSWChain_left_const {g b₀ τ δ L : ℝ} {Vₗ : Fin 2 → ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hhₗ : 0 < Vₗ 0)
    (hW_eq : ∀ t ∈ Ico τ (τ + δ), ∀ x ∈ Ioo (-L) 0, W x t = Vₗ) :
    ∃ segs_L : List WaveSeg,
      IsSWChain g b₀ τ δ W (fun _ ↦ -L) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) Vₗ Vₗ segs_L := by
  have hs := isSWStrip_const (g := g) (b_bed := b₀) hδ hhₗ.le (fun _ _ ↦ by linarith)
    ((hasDerivAt_const τ (-L)).hasDerivWithinAt) ((hasDerivAt_const τ 0).hasDerivWithinAt)
    (fun t _ ↦ hasDerivAt_const t (-L)) (fun t _ ↦ hasDerivAt_const t 0)
    continuousOn_const continuousOn_const tendsto_const_nhds tendsto_const_nhds
    (fun t ht ↦ hW_eq t ⟨ht.1.le, ht.2⟩) (fun _ ↦ hW_eq τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩)
  exact ⟨[], IsSWChain.nondeg (by linarith) hs⟩

private lemma isSWChain_left_shock {g b₀ τ δ L : ℝ} {Vₗ V₀ : Fin 2 → ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    (hg : 0 < g) (hτ : 0 ≤ τ) (hδ : 0 < δ) (hL : 0 < L)
    (hS1 : IsOneShock g Vₗ V₀) (hc1 : oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) ≤ 0)
    (hfront : ∀ t ∈ Ico τ (τ + δ), -L < oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * t)
    (hW_eq : ∀ t ∈ Ico τ (τ + δ), ∀ x ∈ Ioo (-L) 0,
      W x t = if t ≤ 0 then Vₗ
        else if x < oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * t then Vₗ else V₀) :
    ∃ segs_L : List WaveSeg,
      IsSWChain g b₀ τ δ W (fun _ ↦ -L) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) Vₗ V₀ segs_L := by
  set c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
  have hhₗ : 0 < Vₗ 0 := hS1.1
  have hh₀ : 0 < V₀ 0 := hS1.1.trans hS1.2.1
  have hnegL_oo : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt (fun _ : ℝ ↦ -L) 0 t :=
    fun t _ ↦ hasDerivAt_const t (-L)
  have h0_oo : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t :=
    fun t _ ↦ hasDerivAt_const t 0
  have hnegL_tau : HasDerivWithinAt (fun _ : ℝ ↦ -L) 0 (Ici τ) τ :=
    (hasDerivAt_const τ (-L)).hasDerivWithinAt
  have h0_tau : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ici τ) τ :=
    (hasDerivAt_const τ 0).hasDerivWithinAt
  have hLax : IsLaxShock g c₁ Vₗ V₀ := isOneShock_isLaxShock hg hS1
  rcases eq_or_lt_of_le hc1 with hc0 | hc_neg
  · have hW_l : ∀ t ∈ Ico τ (τ + δ), ∀ x ∈ Ioo (-L) 0, W x t = Vₗ := by
      intro t ht x hx
      rw [hW_eq t ht x hx]
      rcases le_or_gt t 0 with ht0 | ht_pos
      · simp [ht0]
      · simp [ht_pos.not_ge, hc0, hx.2]
    have hs1 := isSWStrip_const (g := g) (b_bed := b₀) hδ hhₗ.le (fun _ _ ↦ by linarith)
      hnegL_tau h0_tau hnegL_oo h0_oo continuousOn_const continuousOn_const
      tendsto_const_nhds tendsto_const_nhds
      (fun t ht ↦ hW_l t ⟨ht.1.le, ht.2⟩) (fun _ ↦ hW_l τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩)
    have hc1_chain : IsSWChain g b₀ τ δ W (fun _ ↦ -L) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        Vₗ Vₗ [] := IsSWChain.nondeg (by linarith) hs1
    have hs2 := isSWStrip_const (g := g) (b_bed := b₀) (W := W) hδ hh₀.le (fun _ _ ↦ le_rfl)
      h0_tau h0_tau h0_oo h0_oo continuousOn_const continuousOn_const
      tendsto_const_nhds tendsto_const_nhds
      (fun _ _ x hx ↦ absurd hx.1 (not_lt_of_ge hx.2.le))
      (fun hlt ↦ absurd hlt (lt_irrefl 0))
    have hc2_chain : IsSWChain g b₀ τ δ W (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        V₀ V₀ [⟨.const, V₀, V₀, 0, 0⟩] :=
      IsSWChain.deg rfl (Or.inl ⟨rfl, le_rfl, rfl⟩) hs2
    have hLax0 : IsLaxShock g 0 Vₗ V₀ := by simpa [hc0] using hLax
    exact ⟨_, IsSWChain.join hc1_chain hc2_chain (Or.inr (Or.inr ⟨hLax0, rfl⟩))⟩
  · have hc_oo : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt (fun s ↦ c₁ * s) c₁ t := fun t _ ↦
      ((hasDerivAt_id t).const_mul c₁).congr_deriv (by simp)
    have hc_tau : HasDerivWithinAt (fun t ↦ c₁ * t) c₁ (Ici τ) τ :=
      (((hasDerivAt_id τ).const_mul c₁).congr_deriv (by simp)).hasDerivWithinAt
    have hW1_oo : ∀ t ∈ Ioo τ (τ + δ), ∀ x ∈ Ioo (-L) (c₁ * t), W x t = Vₗ := by
      intro t ht x hx
      have ht_pos : 0 < t := hτ.trans_lt ht.1
      have hx0 : x < 0 := hx.2.trans_le (mul_nonpos_of_nonpos_of_nonneg hc_neg.le ht_pos.le)
      rw [hW_eq t ⟨ht.1.le, ht.2⟩ x ⟨hx.1, hx0⟩]
      simp [ht_pos.not_ge, hx.2]
    have hW1_tau : -L < c₁ * τ → ∀ x ∈ Ioo (-L) (c₁ * τ), W x τ = Vₗ := by
      intro _ x hx
      rcases eq_or_lt_of_le hτ with rfl | hτ_pos
      · rw [mul_zero] at hx
        rw [hW_eq 0 ⟨le_rfl, lt_add_of_pos_right 0 hδ⟩ x hx]
        simp
      · have hx0 : x < 0 := hx.2.trans_le (mul_nonpos_of_nonpos_of_nonneg hc_neg.le hτ_pos.le)
        rw [hW_eq τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩ x ⟨hx.1, hx0⟩]
        simp [hτ_pos.not_ge, hx.2]
    have hs1 := isSWStrip_const (g := g) (b_bed := b₀) hδ hhₗ.le
      (fun t ht ↦ (hfront t ht).le) hnegL_tau hc_tau hnegL_oo hc_oo
      continuousOn_const continuousOn_const tendsto_const_nhds tendsto_const_nhds hW1_oo hW1_tau
    have hc1_chain : IsSWChain g b₀ τ δ W (fun _ ↦ -L) (fun t ↦ c₁ * t)
        (fun _ ↦ 0) (fun _ ↦ c₁) Vₗ Vₗ [] :=
      IsSWChain.nondeg (hfront τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩) hs1
    have hW2_oo : ∀ t ∈ Ioo τ (τ + δ), ∀ x ∈ Ioo (c₁ * t) 0, W x t = V₀ := by
      intro t ht x hx
      have ht_pos : 0 < t := hτ.trans_lt ht.1
      have hxL : -L < x := (hfront t ⟨ht.1.le, ht.2⟩).trans hx.1
      rw [hW_eq t ⟨ht.1.le, ht.2⟩ x ⟨hxL, hx.2⟩]
      simp [ht_pos.not_ge, hx.1.not_gt]
    have hW2_tau : c₁ * τ < 0 → ∀ x ∈ Ioo (c₁ * τ) 0, W x τ = V₀ := by
      intro hlt x hx
      have hτ_pos : 0 < τ := by
        rcases eq_or_lt_of_le hτ with rfl | hpos
        · simp at hlt
        · exact hpos
      have hxL : -L < x := (hfront τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩).trans hx.1
      rw [hW_eq τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩ x ⟨hxL, hx.2⟩]
      simp [hτ_pos.not_ge, hx.1.not_gt]
    have hs2 := isSWStrip_const (g := g) (b_bed := b₀) hδ hh₀.le
      (fun t ht ↦ mul_nonpos_of_nonpos_of_nonneg hc_neg.le (hτ.trans ht.1))
      hc_tau h0_tau hc_oo h0_oo continuousOn_const continuousOn_const
      tendsto_const_nhds tendsto_const_nhds hW2_oo hW2_tau
    have hc2_chain : ∃ segs2, IsSWChain g b₀ τ δ W (fun t ↦ c₁ * t) (fun _ ↦ 0)
        (fun _ ↦ c₁) (fun _ ↦ 0) V₀ V₀ segs2 := by
      rcases eq_or_lt_of_le hτ with rfl | hτ_pos
      · exact ⟨[⟨.const, V₀, V₀, c₁, 0⟩],
          IsSWChain.deg (by simp) (Or.inl ⟨rfl, hc_neg.le, rfl⟩) hs2⟩
      · exact ⟨[], IsSWChain.nondeg (mul_neg_of_neg_of_pos hc_neg hτ_pos) hs2⟩
    obtain ⟨segs2, hc2⟩ := hc2_chain
    exact ⟨_, IsSWChain.join hc1_chain hc2 (Or.inr (Or.inr ⟨hLax, rfl⟩))⟩

theorem isSWChain_left_raref1 {g b₀ τ δ L : ℝ} {Vₗ V₀ : Fin 2 → ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    (hg : 0 < g) (hτ : 0 ≤ τ) (hδ : 0 < δ) (_hL : 0 < L)
    (hR1 : IsOneRarefaction g Vₗ V₀) (hr1 : V₀ 1 - Real.sqrt (g * V₀ 0) ≤ 0)
    (hfront : ∀ t ∈ Ico τ (τ + δ), -L < (Vₗ 1 - Real.sqrt (g * Vₗ 0)) * t)
    (hW_eq : ∀ t ∈ Ico τ (τ + δ), ∀ x ∈ Ioo (-L) 0,
      W x t = if t ≤ 0 then Vₗ
        else if x < (Vₗ 1 - Real.sqrt (g * Vₗ 0)) * t then Vₗ
        else if x < (V₀ 1 - Real.sqrt (g * V₀ 0)) * t then
          rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / t)
        else V₀) :
    ∃ segs_L : List WaveSeg,
      IsSWChain g b₀ τ δ W (fun _ ↦ -L) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) Vₗ V₀ segs_L := by
  let l₁ := Vₗ 1 - Real.sqrt (g * Vₗ 0)
  let r₁ := V₀ 1 - Real.sqrt (g * V₀ 0)
  have hh₀ : 0 < V₀ 0 := hR1.1
  have hhₗ : 0 < Vₗ 0 := hR1.1.trans hR1.2.1
  have hlt_lr : l₁ < r₁ := by
    have hu := hR1.2.2
    rw [oneRarefactionVelocity_def] at hu
    have hsq : Real.sqrt (g * V₀ 0) < Real.sqrt (g * Vₗ 0) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hR1.2.1])
    dsimp [l₁, r₁]; linarith
  have hl_neg : l₁ < 0 := hlt_lr.trans_le hr1
  have hnegL_oo : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt (fun _ : ℝ ↦ -L) 0 t :=
    fun t _ ↦ hasDerivAt_const t (-L)
  have h0_oo : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t :=
    fun t _ ↦ hasDerivAt_const t 0
  have hl_oo : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt (fun s ↦ l₁ * s) l₁ t := fun t _ ↦
    ((hasDerivAt_id t).const_mul l₁).congr_deriv (by simp)
  have hr_oo : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt (fun s ↦ r₁ * s) r₁ t := fun t _ ↦
    ((hasDerivAt_id t).const_mul r₁).congr_deriv (by simp)
  have hnegL_tau : HasDerivWithinAt (fun _ : ℝ ↦ -L) 0 (Ici τ) τ :=
    (hasDerivAt_const τ (-L)).hasDerivWithinAt
  have h0_tau : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ici τ) τ :=
    (hasDerivAt_const τ 0).hasDerivWithinAt
  have hl_tau : HasDerivWithinAt (fun t ↦ l₁ * t) l₁ (Ici τ) τ :=
    (((hasDerivAt_id τ).const_mul l₁).congr_deriv (by simp)).hasDerivWithinAt
  have hr_tau : HasDerivWithinAt (fun t ↦ r₁ * t) r₁ (Ici τ) τ :=
    (((hasDerivAt_id τ).const_mul r₁).congr_deriv (by simp)).hasDerivWithinAt
  have hW1_oo : ∀ t ∈ Ioo τ (τ + δ), ∀ x ∈ Ioo (-L) (l₁ * t), W x t = Vₗ := by
    intro t ht x hx
    have ht_pos : 0 < t := hτ.trans_lt ht.1
    have hx0 : x < 0 := hx.2.trans_le (mul_nonpos_of_nonpos_of_nonneg hl_neg.le ht_pos.le)
    rw [hW_eq t ⟨ht.1.le, ht.2⟩ x ⟨hx.1, hx0⟩]
    have hxl : x < (Vₗ 1 - Real.sqrt (g * Vₗ 0)) * t := hx.2
    simp [ht_pos.not_ge, hxl]
  have hW1_tau : -L < l₁ * τ → ∀ x ∈ Ioo (-L) (l₁ * τ), W x τ = Vₗ := by
    intro _ x hx
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · rw [mul_zero] at hx
      rw [hW_eq 0 ⟨le_rfl, lt_add_of_pos_right 0 hδ⟩ x hx]
      simp
    · have hx0 : x < 0 := hx.2.trans_le (mul_nonpos_of_nonpos_of_nonneg hl_neg.le hτ_pos.le)
      rw [hW_eq τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩ x ⟨hx.1, hx0⟩]
      have hxl : x < (Vₗ 1 - Real.sqrt (g * Vₗ 0)) * τ := hx.2
      simp [hτ_pos.not_ge, hxl]
  have hs1 := isSWStrip_const (g := g) (b_bed := b₀) hδ hhₗ.le
    (fun t ht ↦ (hfront t ht).le) hnegL_tau hl_tau hnegL_oo hl_oo
    continuousOn_const continuousOn_const tendsto_const_nhds tendsto_const_nhds hW1_oo hW1_tau
  have hc1_chain : IsSWChain g b₀ τ δ W (fun _ ↦ -L) (fun t ↦ l₁ * t)
      (fun _ ↦ 0) (fun _ ↦ l₁) Vₗ Vₗ [] :=
    IsSWChain.nondeg (hfront τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩) hs1
  have hfan_l : rarefactionOneFan g (Vₗ 0) (Vₗ 1) l₁ = Vₗ :=
    rarefactionOneFan_left_eq_vec hg hhₗ.le
  have hfan_r : rarefactionOneFan g (Vₗ 0) (Vₗ 1) r₁ = V₀ := by
    simpa [r₁] using rarefactionOneFan_right_of_oneRarefaction' hg hR1
  have hW2_oo : ∀ t ∈ Ioo τ (τ + δ), ∀ x ∈ Ioo (l₁ * t) (r₁ * t),
      W x t = rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / t) := by
    intro t ht x hx
    have ht_pos : 0 < t := hτ.trans_lt ht.1
    have hxL : -L < x := (hfront t ⟨ht.1.le, ht.2⟩).trans hx.1
    have hx0 : x < 0 := hx.2.trans_le (mul_nonpos_of_nonpos_of_nonneg hr1 ht_pos.le)
    rw [hW_eq t ⟨ht.1.le, ht.2⟩ x ⟨hxL, hx0⟩]
    have hnot_l : ¬ x < (Vₗ 1 - Real.sqrt (g * Vₗ 0)) * t := hx.1.not_gt
    have hlt_r : x < (V₀ 1 - Real.sqrt (g * V₀ 0)) * t := hx.2
    simp [ht_pos.not_ge, hnot_l, hlt_r]
  have hW2_tau : 0 < τ → l₁ < r₁ → ∀ x ∈ Ioo (l₁ * τ) (r₁ * τ),
      W x τ = rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / τ) := by
    intro hτ_pos _ x hx
    have hxL : -L < x := (hfront τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩).trans hx.1
    have hx0 : x < 0 := hx.2.trans_le (mul_nonpos_of_nonpos_of_nonneg hr1 hτ_pos.le)
    rw [hW_eq τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩ x ⟨hxL, hx0⟩]
    have hnot_l : ¬ x < (Vₗ 1 - Real.sqrt (g * Vₗ 0)) * τ := hx.1.not_gt
    have hlt_r : x < (V₀ 1 - Real.sqrt (g * V₀ 0)) * τ := hx.2
    simp [hτ_pos.not_ge, hnot_l, hlt_r]
  have hs2_raw := isSWStrip_raref1Fan (b_bed := b₀) hg hτ hδ hlt_lr.le hW2_oo hW2_tau
  have hs2 : IsSWStrip g b₀ τ δ W (fun t ↦ l₁ * t) (fun t ↦ r₁ * t)
      (fun _ ↦ l₁) (fun _ ↦ r₁) Vₗ V₀ := by
    simpa only [hfan_l, hfan_r] using hs2_raw
  have hc2_chain : ∃ segs2, IsSWChain g b₀ τ δ W (fun t ↦ l₁ * t) (fun t ↦ r₁ * t)
      (fun _ ↦ l₁) (fun _ ↦ r₁) Vₗ V₀ segs2 := by
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · refine ⟨[⟨.raref1, Vₗ, V₀, l₁, r₁⟩], IsSWChain.deg (by simp) ?_ hs2⟩
      refine Or.inr (Or.inl ⟨hR1, rfl, ?_, ?_⟩) <;>
        simp [l₁, r₁, PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def]
    · exact ⟨[], IsSWChain.nondeg (mul_lt_mul_of_pos_right hlt_lr hτ_pos) hs2⟩
  obtain ⟨segs2, hc2⟩ := hc2_chain
  rcases eq_or_lt_of_le hr1 with hr0 | hr_neg
  · have hr_fun : (fun t ↦ r₁ * t) = (fun _ : ℝ ↦ (0 : ℝ)) := by
      ext t; dsimp [r₁]; rw [hr0, zero_mul]
    have hr_der : (fun _ : ℝ ↦ r₁) = (fun _ : ℝ ↦ (0 : ℝ)) := by ext _; exact hr0
    rw [hr_fun, hr_der] at hc2
    exact ⟨_, IsSWChain.join hc1_chain hc2 (Or.inl ⟨rfl, rfl⟩)⟩
  · have hW3_oo : ∀ t ∈ Ioo τ (τ + δ), ∀ x ∈ Ioo (r₁ * t) 0, W x t = V₀ := by
      intro t ht x hx
      have ht_pos : 0 < t := hτ.trans_lt ht.1
      have hlt_lr_t : l₁ * t ≤ r₁ * t := mul_le_mul_of_nonneg_right hlt_lr.le ht_pos.le
      have hxL : -L < x := (hfront t ⟨ht.1.le, ht.2⟩).trans (hlt_lr_t.trans_lt hx.1)
      rw [hW_eq t ⟨ht.1.le, ht.2⟩ x ⟨hxL, hx.2⟩]
      have hnot_l : ¬ x < (Vₗ 1 - Real.sqrt (g * Vₗ 0)) * t :=
        not_lt_of_ge (hlt_lr_t.trans hx.1.le)
      have hnot_r : ¬ x < (V₀ 1 - Real.sqrt (g * V₀ 0)) * t := hx.1.not_gt
      simp [ht_pos.not_ge, hnot_l, hnot_r]
    have hW3_tau : r₁ * τ < 0 → ∀ x ∈ Ioo (r₁ * τ) 0, W x τ = V₀ := by
      intro hlt x hx
      have hτ_pos : 0 < τ := by
        rcases eq_or_lt_of_le hτ with rfl | hpos
        · simp at hlt
        · exact hpos
      have hlt_lr_t : l₁ * τ ≤ r₁ * τ := mul_le_mul_of_nonneg_right hlt_lr.le hτ_pos.le
      have hxL : -L < x :=
        (hfront τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩).trans (hlt_lr_t.trans_lt hx.1)
      rw [hW_eq τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩ x ⟨hxL, hx.2⟩]
      have hnot_l : ¬ x < (Vₗ 1 - Real.sqrt (g * Vₗ 0)) * τ :=
        not_lt_of_ge (hlt_lr_t.trans hx.1.le)
      have hnot_r : ¬ x < (V₀ 1 - Real.sqrt (g * V₀ 0)) * τ := hx.1.not_gt
      simp [hτ_pos.not_ge, hnot_l, hnot_r]
    have hs3 := isSWStrip_const (g := g) (b_bed := b₀) hδ hh₀.le
      (fun t ht ↦ mul_nonpos_of_nonpos_of_nonneg hr_neg.le (hτ.trans ht.1))
      hr_tau h0_tau hr_oo h0_oo continuousOn_const continuousOn_const
      tendsto_const_nhds tendsto_const_nhds hW3_oo hW3_tau
    have hc3_chain : ∃ segs3, IsSWChain g b₀ τ δ W (fun t ↦ r₁ * t) (fun _ ↦ 0)
        (fun _ ↦ r₁) (fun _ ↦ 0) V₀ V₀ segs3 := by
      rcases eq_or_lt_of_le hτ with rfl | hτ_pos
      · exact ⟨[⟨.const, V₀, V₀, r₁, 0⟩],
          IsSWChain.deg (by simp) (Or.inl ⟨rfl, hr_neg.le, rfl⟩) hs3⟩
      · exact ⟨[], IsSWChain.nondeg (mul_neg_of_neg_of_pos hr_neg hτ_pos) hs3⟩
    obtain ⟨segs3, hc3⟩ := hc3_chain
    exact ⟨_, IsSWChain.join hc1_chain (IsSWChain.join hc2 hc3 (Or.inl ⟨rfl, rfl⟩))
      (Or.inl ⟨rfl, rfl⟩)⟩

private lemma neg_ray_escape {s τ L r : ℝ} (hs : s < 0) (hτ : 0 < τ) (hL : 0 < L)
    (hr : 0 < r) (hle : s * τ ≤ -L) :
    ∃ x₀ ∈ Ioo (-L - r) (-L + r), x₀ < 0 ∧ ∃ t ∈ Ioo 0 τ, s * t < x₀ := by
  let x₀ := -L + min (r / 2) (L / 2)
  have hm_pos : 0 < min (r / 2) (L / 2) := lt_min (by positivity) (by positivity)
  have hx₀_neg : x₀ < 0 := by dsimp [x₀]; linarith [min_le_right (r / 2) (L / 2)]
  have hx₀_mem : x₀ ∈ Ioo (-L - r) (-L + r) := by
    dsimp [x₀]; constructor <;> linarith [min_le_left (r / 2) (L / 2), hm_pos]
  have hx₀_gt : s * τ < x₀ := by dsimp [x₀]; linarith
  let t := max (τ / 2) ((x₀ / s + τ) / 2)
  have hdiv : x₀ / s < τ := (div_lt_iff_of_neg hs).mpr (by rw [mul_comm]; exact hx₀_gt)
  have ht_lt : t < τ := by dsimp [t]; exact max_lt (by linarith) (by linarith)
  have ht_pos : 0 < t := lt_max_of_lt_left (by linarith)
  have hst : t * s < x₀ := (div_lt_iff_of_neg hs).mp (lt_max_of_lt_right (by linarith))
  exact ⟨x₀, hx₀_mem, hx₀_neg, t, ⟨ht_pos, ht_lt⟩, by linarith⟩

theorem continuousOn_intervalIntegral_split_zero {W W_L W_R : ℝ → ℝ → Fin 2 → ℝ} {T : ℝ}
    (hWL : ∀ t x, x < 0 → W x t = W_L x t)
    (hWR : ∀ t x, 0 ≤ x → W x t = W_R x t)
    (hiL : ∀ a b t, a ≤ b → b ≤ 0 → t ∈ Icc 0 T → ∀ i,
      IntervalIntegrable (fun x ↦ W_L x t i) volume a b)
    (hiR : ∀ a b t, a ≤ b → 0 ≤ a → t ∈ Icc 0 T → ∀ i,
      IntervalIntegrable (fun x ↦ W_R x t i) volume a b)
    (hcL : ∀ a b i, a ≤ b → b ≤ 0 →
      ContinuousOn (fun t ↦ ∫ x in a..b, W_L x t i) (Icc 0 T))
    (hcR : ∀ a b i, a ≤ b → 0 ≤ a →
      ContinuousOn (fun t ↦ ∫ x in a..b, W_R x t i) (Icc 0 T)) :
    ∀ a b : ℝ, ∀ i : Fin 2, ContinuousOn (fun t ↦ ∫ x in a..b, W x t i) (Icc 0 T) := by
  have hle : ∀ a b : ℝ, a ≤ b → ∀ i : Fin 2,
      ContinuousOn (fun t ↦ ∫ x in a..b, W x t i) (Icc 0 T) := by
    intro a b hab i
    by_cases hb0 : b ≤ 0
    · refine (hcL a b i hab hb0).congr fun t _ ↦ intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hab]; filter_upwards [ae_ne_real'' 0] with x hx0 hx_mem
      exact congrArg (fun V ↦ V i) (hWL t x (lt_of_le_of_ne (hx_mem.2.trans hb0) hx0))
    · have hb_pos : 0 < b := lt_of_not_ge hb0
      by_cases ha0 : 0 ≤ a
      · refine (hcR a b i hab ha0).congr fun t _ ↦ intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hab]; filter_upwards with x hx_mem
        exact congrArg (fun V ↦ V i) (hWR t x (ha0.trans hx_mem.1.le))
      · have ha_neg : a < 0 := lt_of_not_ge ha0
        refine ((hcL a 0 i ha_neg.le le_rfl).add (hcR 0 b i hb_pos.le le_rfl)).congr
          fun t ht ↦ ?_
        have h_aeL : ∀ᵐ x ∂volume, x ∈ uIoc a 0 → W x t i = W_L x t i := by
          rw [uIoc_of_le ha_neg.le]; filter_upwards [ae_ne_real'' 0] with x hx0 hx_mem
          exact congrArg (fun V ↦ V i) (hWL t x (lt_of_le_of_ne hx_mem.2 hx0))
        have h_aeR : ∀ᵐ x ∂volume, x ∈ uIoc 0 b → W x t i = W_R x t i := by
          rw [uIoc_of_le hb_pos.le]; filter_upwards with x hx_mem
          exact congrArg (fun V ↦ V i) (hWR t x hx_mem.1.le)
        have h1 := (hiL a 0 t ha_neg.le le_rfl ht i).congr_ae
          (((ae_restrict_iff' measurableSet_uIoc).mpr h_aeL).mono fun _ h ↦ h.symm)
        have h2 := (hiR 0 b t hb_pos.le le_rfl ht i).congr_ae
          (((ae_restrict_iff' measurableSet_uIoc).mpr h_aeR).mono fun _ h ↦ h.symm)
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
          intervalIntegral.integral_congr_ae h_aeL, intervalIntegral.integral_congr_ae h_aeR]
        rfl
  intro a b i
  rcases le_or_gt a b with hab | hba
  · exact hle a b hab i
  · refine (hle b a hba.le i).neg.congr fun t _ ↦ ?_
    dsimp; rw [intervalIntegral.integral_symm b a]

/-- Every admissible self-similar dam-break Riemann solution (`IsDamRiemannSolution`) belongs to
the genuine piecewise-smooth PDE weak solution class `IsWeakDamSolution`. -/
theorem isWeakDamSolution_of_isDamRiemannSolution {g b₀ b₁ T : ℝ} {Vₗ : Fin 2 → ℝ}
    {W : ℝ → ℝ → Fin 2 → ℝ}
    (hg : 0 < g) (hb : b₀ < b₁) (hhₗ : 0 < Vₗ 0) (huₗ : 0 ≤ Vₗ 1) (hT : 0 < T)
    (hsol : IsDamRiemannSolution g b₀ b₁ Vₗ W) :
    IsWeakDamSolution g b₀ b₁ T Vₗ W := by
  rcases hsol with ⟨V₀, V₁, hconn, hcases⟩
  have hgen := dam_connection_general_left_wave hg hhₗ huₗ hb hconn
  have hvac : IsRightVacuumConnection g V₁ := hconn.2.2.2
  have hvac_props : 0 ≤ V₁ 0 ∧ 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0) := by
    rcases hvac with hV1_0 | ⟨hh₁, _, hlam⟩
    · simp [hV1_0]
    · exact ⟨hh₁.le, by simpa [PDE.ShallowWater.swEigenvalues_zero,
        PDE.ShallowWater.waveSpeed_def] using hlam⟩
  have hh₀ : 0 < V₀ 0 := by
    rcases hgen.1 with ⟨hV, _⟩ | ⟨hS1, _⟩ | ⟨hR1, _, _⟩
    · rw [hV]; exact hhₗ
    · exact hS1.1.trans hS1.2.1
    · exact hR1.1
  refine ⟨hT, ?_, ?_, ?_⟩
  · intro x t ht
    rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact damWaveProfile_of_le_zero g Vₗ V₀ V₁ ht
    · exact damLeftRarefactionProfile_of_le_zero g Vₗ V₀ V₁ ht
  · rcases hcases with ⟨hleft_s, rfl⟩ | ⟨hR1, rfl⟩
    · set c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
      have hc1_nonpos : c₁ ≤ 0 := by
        rcases hleft_s with hV_eq | hS1
        · rcases hgen.1 with ⟨_, hc⟩ | ⟨hS1', _⟩ | ⟨hR1', _⟩
          · simp only [c₁, oneShockSpeed_def, hV_eq]
            have harg : g * (Vₗ 0 + Vₗ 0) * Vₗ 0 / (2 * Vₗ 0) = g * Vₗ 0 := by
              field_simp [hhₗ.ne']; ring
            rw [harg]
            linarith
          · exfalso; linarith [hS1'.2.1, congrArg (fun V ↦ V 0) hV_eq]
          · exfalso; linarith [hR1'.2.1, congrArg (fun V ↦ V 0) hV_eq]
        · rcases hgen.1 with ⟨hV, _⟩ | ⟨_, hc⟩ | ⟨hR1', _⟩
          · exfalso; linarith [hS1.2.1, congrArg (fun V ↦ V 0) hV]
          · exact hc
          · exfalso; linarith [hS1.2.1, hR1'.2.1]
      let W_L : ℝ → ℝ → Fin 2 → ℝ := fun x t ↦
        if t ≤ 0 then Vₗ else if x < c₁ * t then Vₗ else V₀
      let W_R : ℝ → ℝ → Fin 2 → ℝ := fun x t ↦ rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x t
      refine continuousOn_intervalIntegral_split_zero (W_L := W_L) (W_R := W_R) ?_ ?_ ?_ ?_ ?_ ?_
      · intro t x hx; simp [damWaveProfile_def, W_L, hx, c₁]
      · intro t x hx
        by_cases ht : t ≤ 0
        · simp [W_R, ht, not_lt_of_ge hx, rarefactionVacuumProfile_def]
        · simp [damWaveProfile_def, W_R, ht, not_lt_of_ge hx]
      · intro a b t hab hb0 _ i
        by_cases ht : t ≤ 0
        · refine (intervalIntegrable_const (c := Vₗ i)).congr_ae ?_
          filter_upwards with x; simp [W_L, ht]
        · have ht_pos : 0 < t := lt_of_not_ge ht
          let p := max a (min b (c₁ * t))
          have hi1 : IntervalIntegrable (fun x ↦ W_L x t i) volume a p := by
            refine (intervalIntegrable_const (c := Vₗ i)).congr_ae ?_
            rw [uIoc_of_le (le_max_left _ _), Filter.EventuallyEq,
              ae_restrict_iff' measurableSet_Ioc]
            filter_upwards [ae_ne_real'' p] with x hxp hx_mem
            simp [W_L, ht, lt_of_lt_clamp hx_mem.1 (lt_of_le_of_ne hx_mem.2 hxp)]
          have hi2 : IntervalIntegrable (fun x ↦ W_L x t i) volume p b := by
            refine (intervalIntegrable_const (c := V₀ i)).congr_ae ?_
            rw [uIoc_of_le (max_le hab (min_le_left _ _)),
              Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
            filter_upwards with x hx_mem
            simp [W_L, ht, not_lt_of_gt (lt_of_clamp_lt hx_mem.1 hx_mem.2)]
          exact hi1.trans hi2
      · intro a b t hab _ _ i
        exact intervalIntegrable_rightVac hab hvac_props.1 i
      · intro a b i hab hb0
        exact intervalIntegral_step_ray_continuousOn hab hb0 hc1_nonpos i
      · intro a b i hab ha0
        exact intervalIntegral_rightVac_continuousOn hg hvac_props.1 hab ha0 hvac_props.2 i
    · have hr1_nonpos : V₀ 1 - Real.sqrt (g * V₀ 0) ≤ 0 := by
        rcases hgen.1 with ⟨hV, _⟩ | ⟨hS1, _⟩ | ⟨_, hr, _⟩
        · exfalso; linarith [hR1.2.1, congrArg (fun V ↦ V 0) hV]
        · exfalso; linarith [hR1.2.1, hS1.2.1]
        · simpa [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def] using hr
      have hlr : Vₗ 1 - Real.sqrt (g * Vₗ 0) < V₀ 1 - Real.sqrt (g * V₀ 0) := by
        have hu := hR1.2.2
        rw [oneRarefactionVelocity_def] at hu
        have hsq : Real.sqrt (g * V₀ 0) < Real.sqrt (g * Vₗ 0) :=
          Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hR1.2.1])
        linarith
      let l₁ := Vₗ 1 - Real.sqrt (g * Vₗ 0)
      let r₁ := V₀ 1 - Real.sqrt (g * V₀ 0)
      let W_L : ℝ → ℝ → Fin 2 → ℝ := fun x t ↦
        if t ≤ 0 then Vₗ else if x < l₁ * t then Vₗ
          else if x < r₁ * t then rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / t) else V₀
      let W_R : ℝ → ℝ → Fin 2 → ℝ := fun x t ↦ rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x t
      refine continuousOn_intervalIntegral_split_zero (W_L := W_L) (W_R := W_R) ?_ ?_ ?_ ?_ ?_ ?_
      · intro t x hx; simp [damLeftRarefactionProfile_def, W_L, hx, l₁, r₁]
      · intro t x hx
        by_cases ht : t ≤ 0
        · simp [W_R, ht, not_lt_of_ge hx, rarefactionVacuumProfile_def]
        · simp [damLeftRarefactionProfile_def, W_R, ht, not_lt_of_ge hx]
      · intro a b t hab _ _ i
        exact intervalIntegrable_leftRaref hab hlr i
      · intro a b t hab _ _ i
        exact intervalIntegrable_rightVac hab hvac_props.1 i
      · intro a b i hab hb0
        exact intervalIntegral_leftRaref_continuousOn hg hab hb0 hlr hr1_nonpos i
      · intro a b i hab ha0
        exact intervalIntegral_rightVac_continuousOn hg hvac_props.1 hab ha0 hvac_props.2 i
  · let um := V₁ 1 + 2 * Real.sqrt (g * V₁ 0)
    have hfront_extend_right : ∀ {τ L : ℝ}, 0 ≤ τ → τ < T → 0 < L →
        (V₁ = ![0, 0] ∨ um * τ < L) →
        ∃ δ_R > 0, τ + δ_R ≤ T ∧ ∀ t ∈ Ico τ (τ + δ_R), V₁ = ![0, 0] ∨ um * t < L := by
      intro τ L hτ0 hτ_lt hL hr_R
      rcases hr_R with hV1_0 | hum_lt
      · exact ⟨T - τ, sub_pos.mpr hτ_lt, by linarith, fun _ _ ↦ Or.inl hV1_0⟩
      · rcases le_or_gt um 0 with hum_le | hum_pos
        · refine ⟨T - τ, sub_pos.mpr hτ_lt, by linarith, fun t ht ↦ Or.inr ?_⟩
          exact (mul_nonpos_of_nonpos_of_nonneg hum_le (hτ0.trans ht.1)).trans_lt hL
        · let δ1 := min (T - τ) ((L - um * τ) / (2 * um))
          have hδ1 : 0 < δ1 :=
            lt_min (sub_pos.mpr hτ_lt) (div_pos (sub_pos.mpr hum_lt) (by positivity))
          have hδ1_L : δ1 ≤ (L - um * τ) / (2 * um) := min_le_right _ _
          refine ⟨δ1, hδ1, by linarith [min_le_left (T - τ) ((L - um * τ) / (2 * um))],
            fun t ht ↦ Or.inr ?_⟩
          have ht_sub : t - τ < (L - um * τ) / (2 * um) := by linarith [ht.2, hδ1_L]
          have hmul : (t - τ) * (2 * um) < L - um * τ :=
            (lt_div_iff₀ (by positivity : 0 < 2 * um)).mp ht_sub
          linarith
    have hdam_from_front : ∀ {τ L : ℝ}, 0 ≤ τ → τ < T → 0 < L →
        (V₁ = ![0, 0] ∨ um * τ < L) →
        (IsOneShock g Vₗ V₀ → -L < oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * τ) →
        (IsOneRarefaction g Vₗ V₀ → -L < (Vₗ 1 - Real.sqrt (g * Vₗ 0)) * τ) →
        ∃ δ > 0, τ + δ ≤ T ∧ ∃ segs_L segs_R : List WaveSeg,
          IsSWChain g b₀ τ δ W (fun _ ↦ -L) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) Vₗ V₀ segs_L ∧
          IsSWChain g b₁ τ δ W (fun _ ↦ 0) (fun _ ↦ L) (fun _ ↦ 0) (fun _ ↦ 0) V₁ ![0, 0]
            segs_R := by
      intro τ L hτ0 hτ_lt hL hr_R hc1_τ hl1_τ
      obtain ⟨δ_R, hδ_R_pos, hδ_R_T, hfront_R_all⟩ :=
        hfront_extend_right hτ0 hτ_lt hL hr_R
      have hW_R_tau : ∀ δ' > 0, τ + δ' ≤ T → ∀ t ∈ Ico τ (τ + δ'), ∀ x ∈ Ioo 0 L,
          W x t = rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x t := by
        intro δ' _ _ t _ x hx
        rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · by_cases ht0 : t ≤ 0
          · simp [ht0, hx.1.not_gt, rarefactionVacuumProfile_def]
          · simp [damWaveProfile_def, ht0, hx.1.not_gt]
        · by_cases ht0 : t ≤ 0
          · simp [ht0, hx.1.not_gt, rarefactionVacuumProfile_def]
          · simp [damLeftRarefactionProfile_def, ht0, hx.1.not_gt]
      rcases hcases with ⟨hleft_s, rfl⟩ | ⟨hR1, rfl⟩
      · rcases hleft_s with hV_eq | hS1
        · refine ⟨δ_R, hδ_R_pos, hδ_R_T, ?_⟩
          obtain ⟨segs_L, hc_L⟩ := isSWChain_left_const (b₀ := b₀) hδ_R_pos hL hhₗ
            (W := damWaveProfile g Vₗ V₀ V₁) fun t _ x hx ↦ by
              by_cases ht0 : t ≤ 0 <;> simp [damWaveProfile_def, ht0, hx.2, hV_eq]
          have hc_L' : IsSWChain g b₀ τ δ_R (damWaveProfile g Vₗ V₀ V₁)
              (fun _ ↦ -L) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) Vₗ V₀ segs_L :=
            Eq.subst (motive := fun U ↦ IsSWChain g b₀ τ δ_R (damWaveProfile g Vₗ V₀ V₁)
              (fun _ ↦ -L) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) Vₗ U segs_L) hV_eq.symm hc_L
          obtain ⟨segs_R, hc_R⟩ := isSWChain_rightVac (b₁ := b₁) hg hτ0 hδ_R_pos hL hvac
            hfront_R_all (hW_R_tau δ_R hδ_R_pos hδ_R_T)
          exact ⟨segs_L, segs_R, hc_L', hc_R⟩
        · set c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
          have hc1_nonpos : c₁ ≤ 0 := by
            rcases hgen.1 with ⟨hV, _⟩ | ⟨_, hc⟩ | ⟨hR1', _⟩
            · exfalso; linarith [hS1.2.1, congrArg (fun V ↦ V 0) hV]
            · exact hc
            · exfalso; linarith [hS1.2.1, hR1'.2.1]
          have hc1_bound := hc1_τ hS1
          have hδ_L : ∃ δ_L > 0, τ + δ_L ≤ T ∧ ∀ t ∈ Ico τ (τ + δ_L), -L < c₁ * t := by
            rcases eq_or_lt_of_le hc1_nonpos with hc0 | hc_neg
            · exact ⟨T - τ, sub_pos.mpr hτ_lt, by linarith, fun _ _ ↦ by simpa [hc0] using hL⟩
            · have hneg_pos : 0 < -c₁ := neg_pos.mpr hc_neg
              let δ1 := min (T - τ) ((c₁ * τ + L) / (2 * (-c₁)))
              have hδ1 : 0 < δ1 :=
                lt_min (sub_pos.mpr hτ_lt) (div_pos (by linarith) (by positivity))
              have hδ1_L : δ1 ≤ (c₁ * τ + L) / (2 * (-c₁)) := min_le_right _ _
              refine ⟨δ1, hδ1, by linarith [min_le_left (T - τ) ((c₁ * τ + L) / (2 * (-c₁)))],
                fun t ht ↦ ?_⟩
              have ht_sub : t - τ < (c₁ * τ + L) / (2 * (-c₁)) := by linarith [ht.2, hδ1_L]
              have hmul : (t - τ) * (2 * (-c₁)) < c₁ * τ + L :=
                (lt_div_iff₀ (by positivity : 0 < 2 * (-c₁))).mp ht_sub
              linarith
          obtain ⟨δ_L, hδ_L_pos, _, hfront_L_all⟩ := hδ_L
          let δ := min δ_L δ_R
          have hδ : 0 < δ := lt_min hδ_L_pos hδ_R_pos
          have hδ_T : τ + δ ≤ T := by linarith [min_le_right δ_L δ_R]
          refine ⟨δ, hδ, hδ_T, ?_⟩
          obtain ⟨segs_L, hc_L⟩ := isSWChain_left_shock (b₀ := b₀)
            (W := damWaveProfile g Vₗ V₀ V₁) hg hτ0 hδ hL hS1 hc1_nonpos
            (fun t ht ↦ hfront_L_all t ⟨ht.1, by linarith [ht.2, min_le_left δ_L δ_R]⟩)
            fun t _ x hx ↦ by
              by_cases ht0 : t ≤ 0 <;> simp [damWaveProfile_def, ht0, hx.2]
          obtain ⟨segs_R, hc_R⟩ := isSWChain_rightVac (b₁ := b₁) hg hτ0 hδ hL hvac
            (fun t ht ↦ hfront_R_all t ⟨ht.1, by linarith [ht.2, min_le_right δ_L δ_R]⟩)
            (hW_R_tau δ hδ hδ_T)
          exact ⟨segs_L, segs_R, hc_L, hc_R⟩
      · have hr1_nonpos : V₀ 1 - Real.sqrt (g * V₀ 0) ≤ 0 := by
          rcases hgen.1 with ⟨hV, _⟩ | ⟨hS1, _⟩ | ⟨_, hr, _⟩
          · exfalso; linarith [hR1.2.1, congrArg (fun V ↦ V 0) hV]
          · exfalso; linarith [hR1.2.1, hS1.2.1]
          · simpa [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def] using hr
        let l₁ := Vₗ 1 - Real.sqrt (g * Vₗ 0)
        let r₁ := V₀ 1 - Real.sqrt (g * V₀ 0)
        have hlt_lr : l₁ < r₁ := by
          have hu := hR1.2.2
          rw [oneRarefactionVelocity_def] at hu
          have hsq : Real.sqrt (g * V₀ 0) < Real.sqrt (g * Vₗ 0) :=
            Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hR1.2.1])
          dsimp [l₁, r₁]; linarith
        have hl_neg : l₁ < 0 := hlt_lr.trans_le hr1_nonpos
        have hl1_bound := hl1_τ hR1
        have hneg_l_pos : 0 < -l₁ := neg_pos.mpr hl_neg
        let δ_L := min (T - τ) ((l₁ * τ + L) / (2 * (-l₁)))
        have hδ_L_pos : 0 < δ_L :=
          lt_min (sub_pos.mpr hτ_lt) (div_pos (by linarith) (by positivity))
        have hδ_L_bnd : δ_L ≤ (l₁ * τ + L) / (2 * (-l₁)) := min_le_right _ _
        have hfront_L_all : ∀ t ∈ Ico τ (τ + δ_L), -L < l₁ * t := by
          intro t ht
          have ht_sub : t - τ < (l₁ * τ + L) / (2 * (-l₁)) := by linarith [ht.2, hδ_L_bnd]
          have hmul : (t - τ) * (2 * (-l₁)) < l₁ * τ + L :=
            (lt_div_iff₀ (by positivity : 0 < 2 * (-l₁))).mp ht_sub
          linarith
        let δ := min δ_L δ_R
        have hδ : 0 < δ := lt_min hδ_L_pos hδ_R_pos
        have hδ_T : τ + δ ≤ T := by linarith [min_le_right δ_L δ_R]
        refine ⟨δ, hδ, hδ_T, ?_⟩
        obtain ⟨segs_L, hc_L⟩ := isSWChain_left_raref1 (b₀ := b₀)
          (W := damLeftRarefactionProfile g Vₗ V₀ V₁) hg hτ0 hδ hL hR1 hr1_nonpos
          (fun t ht ↦ hfront_L_all t ⟨ht.1, by linarith [ht.2, min_le_left δ_L δ_R]⟩)
          fun t _ x hx ↦ by
            by_cases ht0 : t ≤ 0 <;> simp [damLeftRarefactionProfile_def, ht0, hx.2]
        obtain ⟨segs_R, hc_R⟩ := isSWChain_rightVac (b₁ := b₁) hg hτ0 hδ hL hvac
          (fun t ht ↦ hfront_R_all t ⟨ht.1, by linarith [ht.2, min_le_right δ_L δ_R]⟩)
          (hW_R_tau δ hδ hδ_T)
        exact ⟨segs_L, segs_R, hc_L, hc_R⟩
    refine ⟨fun _ ↦ V₀, fun _ ↦ V₁, V₀, V₁, continuousOn_const, continuousOn_const,
      tendsto_const_nhds, tendsto_const_nhds,
      fun _ _ ↦ ⟨hh₀, hvac_props.1, hconn.2.1, hconn.2.2.1⟩,
      hh₀, hvac_props.1, hconn.2.1, hconn.2.2.1, ?_, ?_⟩
    · intro L hL
      obtain ⟨δ, hδ, hδT, segs_L, segs_R, hc_L, hc_R⟩ := hdam_from_front le_rfl hT hL
        (Or.inr (by simpa using hL)) (fun _ ↦ by simpa using hL) (fun _ ↦ by simpa using hL)
      exact ⟨δ, hδ, by linarith, segs_L, segs_R, hc_L, hc_R⟩
    · intro τ hτ L hL ⟨r, hr, hbd⟩
      have hr_R : V₁ = ![0, 0] ∨ um * τ < L := by
        rcases hvac with hV1_0 | ⟨hh₁, _, _⟩
        · exact Or.inl hV1_0
        · right
          have hum_pos : 0 < um := by dsimp [um]; linarith [Real.sqrt_nonneg (g * V₁ 0)]
          by_contra hnot
          have hL_le : L ≤ um * τ := not_lt.mp hnot
          let x₀ := L - min (r / 2) (L / 2)
          have hm_pos : 0 < min (r / 2) (L / 2) := lt_min (by positivity) (by positivity)
          have hx₀_pos : 0 < x₀ := by dsimp [x₀]; linarith [min_le_right (r / 2) (L / 2)]
          have hx₀_mem : x₀ ∈ Ioo (L - r) (L + r) := by
            dsimp [x₀]; constructor <;> linarith [min_le_left (r / 2) (L / 2), hm_pos]
          have hx₀_lt : x₀ < um * τ := by dsimp [x₀]; linarith
          have ht_ex : ∃ t ∈ Ioo 0 τ, x₀ < um * t := by
            let t := max (τ / 2) ((x₀ / um + τ) / 2)
            have hdiv : x₀ / um < τ := (div_lt_iff₀ hum_pos).mpr (by rw [mul_comm]; exact hx₀_lt)
            have ht_lt : t < τ := by dsimp [t]; exact max_lt (by linarith [hτ.1]) (by linarith)
            have ht_pos : 0 < t := lt_max_of_lt_left (by linarith [hτ.1])
            have h2 : x₀ < t * um := (div_lt_iff₀ hum_pos).mp (lt_max_of_lt_right (by linarith))
            exact ⟨t, ⟨ht_pos, ht_lt⟩, by linarith⟩
          obtain ⟨t, ht_oo, hx_umt⟩ := ht_ex
          have hW_eq0 : W x₀ t = ![0, 0] := (hbd t ⟨ht_oo.1.le, ht_oo.2⟩).2 x₀ hx₀_mem
          have hW_vac : W x₀ t = rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x₀ t := by
            rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · simp [damWaveProfile_def, ht_oo.1.not_ge, hx₀_pos.not_gt]
            · simp [damLeftRarefactionProfile_def, ht_oo.1.not_ge, hx₀_pos.not_gt]
          rw [hW_vac] at hW_eq0
          have hdepth_pos : 0 < rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x₀ t 0 := by
            by_cases hdiv_l : x₀ < (V₁ 1 - Real.sqrt (g * V₁ 0)) * t
            · simp [rarefactionVacuumProfile_def, ht_oo.1.not_ge, hdiv_l, hh₁]
            · simp only [rarefactionVacuumProfile_def, ht_oo.1.not_ge, ↓reduceIte, hdiv_l,
                show x₀ < (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * t from hx_umt,
                rarefactionOneFan_zero]
              have hdiv_lt : x₀ / t < um := (div_lt_iff₀ ht_oo.1).mpr hx_umt
              exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hdiv_lt.ne')) (by positivity)
          rw [hW_eq0] at hdepth_pos
          exact absurd hdepth_pos (by simp)
      have hc1_τ : IsOneShock g Vₗ V₀ → -L < oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * τ := by
        intro hS1
        set c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
        have hc1_nonpos : c₁ ≤ 0 := by
          rcases hgen.1 with ⟨hV, _⟩ | ⟨_, hc⟩ | ⟨hR1', _⟩
          · exfalso; linarith [hS1.2.1, congrArg (fun V ↦ V 0) hV]
          · exact hc
          · exfalso; linarith [hS1.2.1, hR1'.2.1]
        rcases eq_or_lt_of_le hc1_nonpos with hc0 | hc_neg
        · simpa [hc0] using hL
        · by_contra hnot
          obtain ⟨x₀, hx₀_mem, hx₀_neg, t, ht_oo, hc_t_lt⟩ :=
            neg_ray_escape hc_neg hτ.1 hL hr (not_lt.mp hnot)
          have hW_eq_l : W x₀ t = Vₗ := (hbd t ⟨ht_oo.1.le, ht_oo.2⟩).1 x₀ hx₀_mem
          rcases hcases with ⟨_, rfl⟩ | ⟨hR1_c, _⟩
          · have hW_eq_0 : damWaveProfile g Vₗ V₀ V₁ x₀ t = V₀ := by
              simp [damWaveProfile_def, ht_oo.1.not_ge, hx₀_neg, c₁, hc_t_lt.not_gt]
            have : Vₗ 0 = V₀ 0 := congrArg (fun V ↦ V 0) (hW_eq_l.symm.trans hW_eq_0)
            linarith [hS1.2.1]
          · exfalso; linarith [hS1.2.1, hR1_c.2.1]
      have hl1_τ : IsOneRarefaction g Vₗ V₀ → -L < (Vₗ 1 - Real.sqrt (g * Vₗ 0)) * τ := by
        intro hR1
        have hr1_nonpos : V₀ 1 - Real.sqrt (g * V₀ 0) ≤ 0 := by
          rcases hgen.1 with ⟨hV, _⟩ | ⟨hS1, _⟩ | ⟨_, hr, _⟩
          · exfalso; linarith [hR1.2.1, congrArg (fun V ↦ V 0) hV]
          · exfalso; linarith [hR1.2.1, hS1.2.1]
          · simpa [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def] using hr
        let l₁ := Vₗ 1 - Real.sqrt (g * Vₗ 0)
        let r₁ := V₀ 1 - Real.sqrt (g * V₀ 0)
        have hlt_lr : l₁ < r₁ := by
          have hu := hR1.2.2
          rw [oneRarefactionVelocity_def] at hu
          have hsq : Real.sqrt (g * V₀ 0) < Real.sqrt (g * Vₗ 0) :=
            Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hR1.2.1])
          dsimp [l₁, r₁]; linarith
        have hl_neg : l₁ < 0 := hlt_lr.trans_le hr1_nonpos
        by_contra hnot
        obtain ⟨x₀, hx₀_mem, hx₀_neg, t, ht_oo, hl_t_lt⟩ :=
          neg_ray_escape hl_neg hτ.1 hL hr (not_lt.mp hnot)
        have hW_eq_l : W x₀ t = Vₗ := (hbd t ⟨ht_oo.1.le, ht_oo.2⟩).1 x₀ hx₀_mem
        rcases hcases with ⟨hS1_c, _⟩ | ⟨_, rfl⟩
        · exfalso
          rcases hS1_c with hV_eq | hS1_c
          · linarith [hR1.2.1, congrArg (fun V ↦ V 0) hV_eq]
          · linarith [hR1.2.1, hS1_c.2.1]
        · have hW_depth_lt : damLeftRarefactionProfile g Vₗ V₀ V₁ x₀ t 0 < Vₗ 0 := by
            have hnot_l : ¬ x₀ < (Vₗ 1 - Real.sqrt (g * Vₗ 0)) * t := hl_t_lt.not_gt
            simp only [damLeftRarefactionProfile_def, ht_oo.1.not_ge, ↓reduceIte, hx₀_neg, hnot_l]
            by_cases hx_r : x₀ < (V₀ 1 - Real.sqrt (g * V₀ 0)) * t
            · simp only [hx_r, ↓reduceIte, rarefactionOneFan_zero]
              have hdiv_lt : x₀ / t < r₁ := (div_lt_iff₀ ht_oo.1).mpr hx_r
              have hdiv_gt : l₁ < x₀ / t := (lt_div_iff₀ ht_oo.1).mpr hl_t_lt
              have hA_r : 0 ≤ Vₗ 1 + 2 * Real.sqrt (g * Vₗ 0) - r₁ := by
                have hu := hR1.2.2; rw [oneRarefactionVelocity_def] at hu; dsimp [r₁]
                linarith [Real.sqrt_nonneg (g * V₀ 0)]
              have hsq_lt : (Vₗ 1 + 2 * Real.sqrt (g * Vₗ 0) - x₀ / t) ^ 2 <
                  (Vₗ 1 + 2 * Real.sqrt (g * Vₗ 0) - l₁) ^ 2 := by nlinarith
              have hVl_eq : (Vₗ 1 + 2 * Real.sqrt (g * Vₗ 0) - l₁) ^ 2 / (9 * g) = Vₗ 0 := by
                rw [show Vₗ 1 + 2 * Real.sqrt (g * Vₗ 0) - l₁ = 3 * Real.sqrt (g * Vₗ 0) by
                  dsimp [l₁]; ring, mul_pow, Real.sq_sqrt (by positivity)]
                field_simp [hg.ne']; ring
              exact (div_lt_div_of_pos_right hsq_lt (by positivity)).trans_eq hVl_eq
            · simp [hx_r, hR1.2.1]
          rw [hW_eq_l] at hW_depth_lt
          exact lt_irrefl _ hW_depth_lt
      exact hdam_from_front hτ.1.le hτ.2 hL hr_R hc1_τ hl1_τ

end RiemannEmbedding

end Papers.arxiv_2502_08329
