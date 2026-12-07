module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe Ngo, Christian Parkinson, Weinan
   Wang, "Optimal Control of an SIR Model with Noncompliance as a Social Contagion",
   arXiv:2509.09075 (v3), https://arxiv.org/abs/2509.09075. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09075.WellPosedness
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.Analysis.BoundedVariation.TotalVariation
import PaperLib.Analysis.BoundedVariation.EssentialVariation.Distributional
import PaperLib.Analysis.BoundedVariation.Helly.Selection
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Admissible BV Controls, Helly Selection, and Strong $L^2$ Closure

Admissible bounded-variation control class $\mathscr{U}_{\mathrm{ad}}$
(`\eqref{eq:admissibleControlFuncs}`, `\eqref{eq:TV}`), $L^p$ bounds, convexity, classical BV
representatives, strong $L^2$ sequential closure, and Helly subsequence extraction for Section 3.1
(`\label{sec:OptControl}`) of Ngo, Parkinson, and Wang (`arXiv:2509.09075v3`).

## Main declarations

* `Papers.«arxiv-2509.09075».admissibleControls`: admissible BV control set
  $\mathscr{U}_{\mathrm{ad}}$ (`\eqref{eq:admissibleControlFuncs}`, `\eqref{eq:TV}`).
* `Papers.«arxiv-2509.09075».convex_admissibleControls`,
  `Papers.«arxiv-2509.09075».exists_bv_rep_of_mem_admissibleControls`,
  `Papers.«arxiv-2509.09075».mem_admissibleControls_of_tendsto_L2`,
  `Papers.«arxiv-2509.09075».exists_subseq_ae_and_L2_of_admissibleControls`: convexity, classical
  BV representatives, strong $L^2$ closure, and Helly selection on $\mathscr{U}_{\mathrm{ad}}$.

## Source correspondence

* `Revised_Manuscript1_clean.tex`, Section 3
  (`\label{sec:OptControl}`), lines 324–344.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_09075

/-! ### 1. Admissible BV Control Class $\mathscr{U}_{\mathrm{ad}}$ and $L^p$ Bounds -/

/-- Admissible bounded-variation control functions $\mathscr{U}_{\mathrm{ad}}$
(`\eqref{eq:admissibleControlFuncs}` and `\eqref{eq:TV}`). -/
def admissibleControls (αMax ηMax μMax νMax M T : ℝ) :
    Set (ℝ → EuclideanSpace ℝ (Fin 4)) :=
  {u | 0 ≤ M ∧ IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u ∧
    ∀ i : Fin 4,
      TauCeti.totalVariationOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ u t i) ≤ ENNReal.ofReal M}

theorem admissibleControls_def (αMax ηMax μMax νMax M T : ℝ) :
    admissibleControls αMax ηMax μMax νMax M T =
      {u | 0 ≤ M ∧ IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u ∧
        ∀ i : Fin 4, TauCeti.totalVariationOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ u t i) ≤
          ENNReal.ofReal M} := by rfl

@[simp, grind =] theorem mem_admissibleControls_iff {αMax ηMax μMax νMax M T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 4)} :
    u ∈ admissibleControls αMax ηMax μMax νMax M T ↔
      0 ≤ M ∧ IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u ∧
        ∀ i : Fin 4, TauCeti.totalVariationOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ u t i) ≤
          ENNReal.ofReal M := by rfl

theorem constControl_mem_admissibleControls {αMax ηMax μMax νMax M : ℝ} (T : ℝ)
    (hM : 0 ≤ M) {c : EuclideanSpace ℝ (Fin 4)}
    (hc : c ∈ admissibleControlBox αMax ηMax μMax νMax) :
    (fun _ ↦ c) ∈ admissibleControls αMax ηMax μMax νMax M T := by
  refine ⟨hM, isMeasurableAdmissibleControl_const T hc, fun _ ↦ ?_⟩
  rw [TauCeti.totalVariationOn_const]; exact bot_le

theorem zero_mem_admissibleControls {αMax ηMax μMax νMax M : ℝ} (T : ℝ)
    (hα : 0 ≤ αMax) (hη : 0 ≤ ηMax) (hμ : 0 ≤ μMax) (hν : 0 ≤ νMax) (hM : 0 ≤ M) :
    (0 : ℝ → EuclideanSpace ℝ (Fin 4)) ∈ admissibleControls αMax ηMax μMax νMax M T :=
  constControl_mem_admissibleControls T hM (zero_mem_admissibleControlBox hα hη hμ hν)

theorem admissibleControls_congr_ae {αMax ηMax μMax νMax M T : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ admissibleControls αMax ηMax μMax νMax M T)
    (huv : u =ᵐ[volume.restrict (Icc 0 T)] v) :
    v ∈ admissibleControls αMax ηMax μMax νMax M T := by
  refine ⟨hu.1, hu.2.1.congr_ae huv, fun i ↦ ?_⟩
  have huv_Ioo : (fun t ↦ u t i) =ᵐ[volume.restrict (Ioo 0 T)] (fun t ↦ v t i) := by
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) huv] with t ht
    exact congrArg (fun z ↦ z i) ht
  rw [← TauCeti.totalVariationOn_congr_ae huv_Ioo]; exact hu.2.2 i

/-- Every measurable admissible control belongs to $L^p([0, T]; \mathbb{R}^4)$ for all `p : ℝ≥0∞`
(Section 3.1, line 332). -/
theorem IsMeasurableAdmissibleControl.memLp {αMax ηMax μMax νMax T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) (p : ℝ≥0∞) :
    MemLp u p (volume.restrict (Icc 0 T)) := by
  refine MemLp.of_bound hu.aestronglyMeasurable (max 0 (αMax + ηMax + μMax + νMax)) ?_
  filter_upwards [hu.ae_mem] with t ht
  exact (norm_le_of_mem_admissibleControlBox ht).trans (le_max_right _ _)

theorem IsMeasurableAdmissibleControl.integrableOn_coord {αMax ηMax μMax νMax T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) (i : Fin 4) :
    IntegrableOn (fun t ↦ u t i) (Icc 0 T) := by
  have hlp := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous
    |>.comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hconst : IntegrableOn (fun _ : ℝ ↦ max 0 (αMax + ηMax + μMax + νMax)) (Icc 0 T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  refine hconst.mono' hlp ?_
  filter_upwards [hu.ae_mem] with t ht
  exact (PiLp.norm_apply_le (u t) i).trans
    ((norm_le_of_mem_admissibleControlBox ht).trans (le_max_right _ _))

theorem memBV_coord_of_mem_admissibleControls {αMax ηMax μMax νMax M T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ admissibleControls αMax ηMax μMax νMax M T) (i : Fin 4) :
    TauCeti.MemBV volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ u t i) :=
  TauCeti.memBV_iff.mpr ⟨(hu.2.1.integrableOn_coord i).mono_set Ioo_subset_Icc_self,
    (hu.2.2 i).trans_lt ENNReal.ofReal_lt_top⟩

/-- Convexity of $\mathscr{U}_{\mathrm{ad}}$ (`Revised_Manuscript1_clean.tex`, line 343). -/
theorem convex_admissibleControls (αMax ηMax μMax νMax M T : ℝ) :
    Convex ℝ (admissibleControls αMax ηMax μMax νMax M T) := by
  intro u hu v hv a b ha hb hab
  refine ⟨hu.1, isMeasurableAdmissibleControl_iff.mpr
    ⟨(hu.2.1.aestronglyMeasurable.const_smul a).add (hv.2.1.aestronglyMeasurable.const_smul b),
      ?_⟩, fun i ↦ ?_⟩
  · filter_upwards [hu.2.1.ae_mem, hv.2.1.ae_mem] with t htu htv
    exact convex_admissibleControlBox αMax ηMax μMax νMax htu htv ha hb hab
  · have hloc : LocallyIntegrableOn (a • fun t ↦ u t i) (Ioo 0 T) volume :=
      IntegrableOn.locallyIntegrableOn
        (((hu.2.1.integrableOn_coord i).mono_set Ioo_subset_Icc_self).smul a)
    have hfun : (fun t ↦ (a • u + b • v) t i) = (a • fun t ↦ u t i) + (b • fun t ↦ v t i) := by
      ext t; simp [Pi.add_apply, Pi.smul_apply]
    rw [hfun]
    calc TauCeti.totalVariationOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
          ((a • fun t ↦ u t i) + (b • fun t ↦ v t i))
        ≤ TauCeti.totalVariationOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (a • fun t ↦ u t i) +
            TauCeti.totalVariationOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (b • fun t ↦ v t i) :=
          TauCeti.totalVariationOn_add_le hloc
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal M + ENNReal.ofReal b * ENNReal.ofReal M := by
          rw [TauCeti.totalVariationOn_smul_of_nonneg ha,
            TauCeti.totalVariationOn_smul_of_nonneg hb]
          exact add_le_add (mul_le_mul_right (hu.2.2 i) _) (mul_le_mul_right (hv.2.2 i) _)
      _ = ENNReal.ofReal M := by
          rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
            ← ENNReal.ofReal_add (mul_nonneg ha hu.1) (mul_nonneg hb hu.1), ← add_mul, hab, one_mul]

/-! ### 2. Classical BV Representatives, Helly Selection, and Strong $L^2$ Closure -/

private theorem sq_intervalIntegral_le_mul_sq {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 T) (hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume 0 T) :
    (∫ t in 0..T, g t) ^ 2 ≤ T * ∫ t in 0..T, g t ^ 2 := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp
  · let A : ℝ := (∫ t in 0..T, g t) / T
    have hnn : 0 ≤ ∫ t in 0..T, (g t ^ 2 - 2 * A * g t + A ^ 2) :=
      intervalIntegral.integral_nonneg hT fun t _ ↦ by nlinarith [sq_nonneg (g t - A)]
    rw [intervalIntegral.integral_add (hg2.sub (hg.const_mul (2 * A))) intervalIntegrable_const,
      intervalIntegral.integral_sub hg2 (hg.const_mul (2 * A)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnn
    have hTA : T * A = ∫ t in 0..T, g t := mul_div_cancel₀ _ hTpos.ne'
    nlinarith [mul_nonneg hTpos.le hnn]

private theorem eVariationOn_le_of_cluster {f g : ℝ → ℝ} {s t : Set ℝ}
    (hg : ∀ x ∈ t, MapClusterPt (g x) (𝓝[s] x) f) :
    eVariationOn g t ≤ eVariationOn f s := by
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨n, u, u_mono, u_mem⟩ ↦ le_of_forall_lt fun c hc ↦ ?_
  have hcont : Continuous (fun v : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, edist (v (i + 1)) (v i)) := by
    fun_prop
  have hval : ∀ᶠ b : ℕ → ℝ in 𝓝 (fun i ↦ g (u i)),
      c < ∑ i ∈ Finset.range n, edist (b (i + 1)) (b i) :=
    (tendsto_order.1 (hcont.continuousAt (x := fun i ↦ g (u i))).tendsto).1 c hc
  rw [nhds_pi] at hval; obtain ⟨I, _, V, V_mem, hV⟩ := mem_pi.1 hval
  have hord : ∀ᶠ b : ℕ → ℝ in 𝓝 u,
      ∀ p ∈ ((Finset.Iic n) ×ˢ (Finset.Iic n)).filter (fun p ↦ p.1 < p.2), b p.1 < b p.2 := by
    rw [Filter.eventually_all_finset]
    exact fun p _ ↦ IsOpen.mem_nhds (isOpen_lt (by fun_prop) (by fun_prop))
      (by grind [StrictMonoOn])
  rw [nhds_pi] at hord; obtain ⟨J, _, U, U_mem, hU⟩ := mem_pi.1 hord
  choose! v hv hvs using fun i (hi : i ∈ Iic n) ↦
    ((((mapClusterPt_iff_frequently.1 (hg (u i) (u_mem i hi)) (V i) (V_mem i))).and_eventually
      (mem_nhdsWithin_of_mem_nhds (U_mem i))).and_eventually self_mem_nhdsWithin).exists
  let f' : ℕ → ℝ := fun i ↦ if i ∈ Iic n then f (v i) else g (u i)
  have hc_lt : c < ∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i)) := by
    rw [show (∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i))) =
      ∑ i ∈ Finset.range n, edist (f' (i + 1)) (f' i) from Finset.sum_congr rfl fun _ _ ↦ by grind]
    exact hV fun i _ ↦ by have := mem_of_mem_nhds (V_mem i); grind
  have hv_mono : StrictMonoOn v (Iic n) := by
    let w : ℕ → ℝ := fun i ↦ if i ∈ Iic n then v i else u i
    have hw_mem : w ∈ J.pi U := by
      intro i _
      dsimp only [w]
      split_ifs with hin
      · exact (hv i hin).2
      · exact mem_of_mem_nhds (U_mem i)
    have hw_ord := hU hw_mem
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, and_imp,
      Prod.forall] at hw_ord
    intro i hi j hj hij
    have hi' : i ≤ n := Set.mem_Iic.mp hi
    have hj' : j ≤ n := Set.mem_Iic.mp hj
    simpa [w, hi', hj'] using hw_ord i j hi' hj' hij
  exact hc_lt.trans_le (eVariationOn.sum_le_of_monotoneOn_Iic hv_mono.monotoneOn hvs)

private theorem exists_ext_Icc_eVariationOn_le {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hbv : BoundedVariationOn g (Ioo a b)) :
    ∃ h : ℝ → ℝ, EqOn h g (Ioo a b) ∧ eVariationOn h (Icc a b) ≤ eVariationOn g (Ioo a b) := by
  obtain ⟨la, hla⟩ := hbv.exists_tendsto_right a
  obtain ⟨lb, hlb⟩ := hbv.exists_tendsto_left b
  let h : ℝ → ℝ := fun t ↦ if t ≤ a then la else if t < b then g t else lb
  refine ⟨h, fun t ht ↦ by simp [h, not_le.mpr ht.1, ht.2],
    eVariationOn_le_of_cluster fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with hxa | hax
  · subst hxa
    have hne : NeBot (𝓝[Ioo a b ∩ Ioi a] a) := by
      rw [nhdsWithin_neBot]; intro U hU
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
      have hm : a < min (a + r) b := lt_min (by linarith) hab
      refine ⟨(a + min (a + r) b) / 2, hball ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        linarith [min_le_left (a + r) b]
      · simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
        exact ⟨⟨by linarith, by linarith [min_le_right (a + r) b]⟩, by linarith⟩
    rw [show h a = la by simp [h]]
    exact hla.mapClusterPt.mono (nhdsWithin_mono a inter_subset_left)
  · rcases lt_or_eq_of_le hx.2 with hxb | hxb_eq
    · rw [show h x = g x by simp [h, not_le.mpr hax, hxb]]
      have hpure : Filter.map g (pure x) ≤ Filter.map g (𝓝[Ioo a b] x) :=
        Filter.map_mono (pure_le_nhdsWithin ⟨hax, hxb⟩)
      exact ClusterPt.mono (ClusterPt.of_le_nhds (by simp)) hpure
    · subst hxb_eq
      have hne : NeBot (𝓝[Ioo a x ∩ Iio x] x) := by
        rw [nhdsWithin_neBot]; intro U hU
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
        have hm : max (x - r) a < x := max_lt (by linarith) hax
        refine ⟨(max (x - r) a + x) / 2, hball ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
          linarith [le_max_left (x - r) a]
        · simp only [mem_inter_iff, mem_Ioo, mem_Iio]
          exact ⟨⟨by linarith [le_max_right (x - r) a], by linarith⟩, by linarith⟩
      rw [show h x = lb by simp [h, not_le.mpr hax]]
      exact hlb.mapClusterPt.mono (nhdsWithin_mono x inter_subset_left)

/-- Classical BV representative on `[0, T]` for `u ∈ admissibleControls` when `0 < T`. -/
theorem exists_bv_rep_of_mem_admissibleControls {αMax ηMax μMax νMax M T : ℝ}
    (hT : 0 < T) {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ admissibleControls αMax ηMax μMax νMax M T) :
    ∃ uRep : ℝ → EuclideanSpace ℝ (Fin 4),
      uRep =ᵐ[volume.restrict (Icc 0 T)] u ∧
      (∀ t, uRep t ∈ admissibleControlBox αMax ηMax μMax νMax) ∧
      ∀ i : Fin 4, eVariationOn (fun t ↦ uRep t i) (Icc 0 T) ≤ ENNReal.ofReal M := by
  have hne : (ae (volume.restrict (Icc 0 T))).NeBot := by
    rw [ae_neBot]; intro hz
    have hvol : volume (Icc 0 T) = 0 := by
      simpa [Measure.restrict_apply_univ] using congrArg (fun m ↦ m univ) hz
    rw [Real.volume_Icc] at hvol; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' hvol
  obtain ⟨_, hut₀⟩ := @Filter.Eventually.exists _ _ _ hne hu.2.1.ae_mem
  obtain ⟨hu0, hu1, hu2, hu3⟩ := mem_admissibleControlBox_iff.mp hut₀
  have hα : 0 ≤ αMax := hu0.1.trans hu0.2; have hη : 0 ≤ ηMax := hu1.1.trans hu1.2
  have hμ : 0 ≤ μMax := hu2.1.trans hu2.2; have hν : 0 ≤ νMax := hu3.1.trans hu3.2
  have hcoord (i : Fin 4) : ∃ h : ℝ → ℝ,
      h =ᵐ[volume.restrict (Icc 0 T)] (fun t ↦ u t i) ∧
      eVariationOn h (Icc 0 T) ≤ ENNReal.ofReal M := by
    have hmbv := memBV_coord_of_mem_admissibleControls hu i
    obtain ⟨g, hg_ae, -, hg_var⟩ := TauCeti.exists_ae_eq_rightContinuous_eVariationOn_Ioo hT
      hmbv.integrableOn.locallyIntegrableOn hmbv.totalVariationOn_lt_top
    obtain ⟨h, h_eq, h_var⟩ := exists_ext_Icc_eVariationOn_le hT
      ((hg_var.trans_le (hu.2.2 i) |>.trans_lt ENNReal.ofReal_lt_top).ne)
    have hh_Ioo : h =ᵐ[volume.restrict (Ioo 0 T)] (fun t ↦ u t i) :=
      EventuallyEq.trans (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using h_eq ht) hg_ae
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh_Ioo
    exact ⟨h, hh_Ioo, h_var.trans (hg_var.trans_le (hu.2.2 i))⟩
  choose h hh_ae hh_var using hcoord
  let raw : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ WithLp.toLp 2 (fun i ↦ h i t)
  let uRep : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ clampControl hα hη hμ hν (raw t)
  have hraw_ae : raw =ᵐ[volume.restrict (Icc 0 T)] u := by
    filter_upwards [hh_ae 0, hh_ae 1, hh_ae 2, hh_ae 3] with t h0 h1 h2 h3
    ext i; fin_cases i <;> assumption
  have huRep_ae : uRep =ᵐ[volume.restrict (Icc 0 T)] u := by
    filter_upwards [hraw_ae, hu.2.1.ae_mem] with t hrt hut
    dsimp [uRep]; rw [hrt, clampControl_eq_self hα hη hμ hν hut]
  have hlip_var {b : ℝ} (hb : 0 ≤ b) (j : Fin 4) :
      eVariationOn ((fun x : ℝ ↦ (Set.projIcc 0 b hb x : ℝ)) ∘ h j) (Icc 0 T) ≤
        ENNReal.ofReal M := by
    have hlip : LipschitzOnWith 1 (fun x : ℝ ↦ (Set.projIcc 0 b hb x : ℝ)) univ :=
      (LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [Subtype.dist_eq] using (LipschitzWith.projIcc hb).dist_le_mul x y).lipschitzOnWith
    calc eVariationOn ((fun x : ℝ ↦ (Set.projIcc 0 b hb x : ℝ)) ∘ h j) (Icc 0 T)
        ≤ ((1 : ℝ≥0) : ℝ≥0∞) * eVariationOn (h j) (Icc 0 T) :=
          hlip.comp_eVariationOn_le (mapsTo_univ (h j) (Icc 0 T))
      _ = eVariationOn (h j) (Icc 0 T) := one_mul _
      _ ≤ ENNReal.ofReal M := hh_var j
  have huRep_coord (t : ℝ) :
      uRep t 0 = (Set.projIcc 0 αMax hα (h 0 t) : ℝ) ∧
      uRep t 1 = (Set.projIcc 0 ηMax hη (h 1 t) : ℝ) ∧
      uRep t 2 = (Set.projIcc 0 μMax hμ (h 2 t) : ℝ) ∧
      uRep t 3 = (Set.projIcc 0 νMax hν (h 3 t) : ℝ) := by
    have hraw (j : Fin 4) : raw t j = h j t := rfl
    have hc : uRep t = WithLp.toLp 2 ![
        (Set.projIcc 0 αMax hα (raw t 0) : ℝ),
        (Set.projIcc 0 ηMax hη (raw t 1) : ℝ),
        (Set.projIcc 0 μMax hμ (raw t 2) : ℝ),
        (Set.projIcc 0 νMax hν (raw t 3) : ℝ)] := clampControl_def hα hη hμ hν (raw t)
    rw [hc, hraw 0, hraw 1, hraw 2, hraw 3]
    exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨uRep, huRep_ae, fun t ↦ clampControl_mem_admissibleControlBox hα hη hμ hν (raw t),
    fun i ↦ ?_⟩
  fin_cases i
  · change eVariationOn (fun t ↦ uRep t 0) (Icc 0 T) ≤ ENNReal.ofReal M
    rw [show (fun t ↦ uRep t 0) = ((fun x : ℝ ↦ (Set.projIcc 0 αMax hα x : ℝ)) ∘ h 0) from
      funext fun t ↦ (huRep_coord t).1]
    exact hlip_var hα 0
  · change eVariationOn (fun t ↦ uRep t 1) (Icc 0 T) ≤ ENNReal.ofReal M
    rw [show (fun t ↦ uRep t 1) = ((fun x : ℝ ↦ (Set.projIcc 0 ηMax hη x : ℝ)) ∘ h 1) from
      funext fun t ↦ (huRep_coord t).2.1]
    exact hlip_var hη 1
  · change eVariationOn (fun t ↦ uRep t 2) (Icc 0 T) ≤ ENNReal.ofReal M
    rw [show (fun t ↦ uRep t 2) = ((fun x : ℝ ↦ (Set.projIcc 0 μMax hμ x : ℝ)) ∘ h 2) from
      funext fun t ↦ (huRep_coord t).2.2.1]
    exact hlip_var hμ 2
  · change eVariationOn (fun t ↦ uRep t 3) (Icc 0 T) ≤ ENNReal.ofReal M
    rw [show (fun t ↦ uRep t 3) = ((fun x : ℝ ↦ (Set.projIcc 0 νMax hν x : ℝ)) ∘ h 3) from
      funext fun t ↦ (huRep_coord t).2.2.2]
    exact hlip_var hν 3

/-- **Strong $L^2([0, T]; \mathbb{R}^4)$ sequential closure of $\mathscr{U}_{\mathrm{ad}}$**
(`Revised_Manuscript1_clean.tex`, Step 1, line 343). -/
theorem mem_admissibleControls_of_tendsto_L2 {αMax ηMax μMax νMax M T : ℝ}
    (hT : 0 ≤ T) {u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 4)}
    {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu_seq : ∀ k, u_seq k ∈ admissibleControls αMax ηMax μMax νMax M T)
    (hu_lp : MemLp u 2 (volume.restrict (Icc 0 T)))
    (htend : Tendsto (fun k ↦ ∫ t in 0..T, ‖u_seq k t - u t‖ ^ 2) atTop (𝓝 0)) :
    u ∈ admissibleControls αMax ηMax μMax νMax M T := by
  have hM : 0 ≤ M := (mem_admissibleControls_iff.mp (hu_seq 0)).1
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have hvol0 : volume.restrict (Icc (0 : ℝ) 0) = 0 := by
      rw [Icc_self, Measure.restrict_eq_zero.mpr (measure_singleton 0)]
    refine ⟨hM, isMeasurableAdmissibleControl_iff.mpr
      ⟨hu_lp.aestronglyMeasurable, by rw [hvol0]; simp⟩, fun i ↦ ?_⟩
    have hae0 : (fun t ↦ u t i) =ᵐ[volume.restrict (⟨Ioo 0 0, isOpen_Ioo⟩ :
        TopologicalSpace.Opens ℝ)] 0 := by
      change (fun t ↦ u t i) =ᵐ[volume.restrict (Ioo 0 0)] 0
      rw [Ioo_self, Measure.restrict_empty]; rfl
    rw [TauCeti.totalVariationOn_congr_ae hae0, TauCeti.totalVariationOn_zero]; exact bot_le
  · let μ := volume.restrict (Icc 0 T)
    have huk_lp : ∀ k, MemLp (u_seq k) 2 μ :=
      fun k ↦ (mem_admissibleControls_iff.mp (hu_seq k)).2.1.memLp 2
    have hdiff_lp : ∀ k, MemLp (u_seq k - u) 2 μ := fun k ↦ (huk_lp k).sub hu_lp
    have hLp_tend : Tendsto (fun k ↦ (huk_lp k).toLp (u_seq k)) atTop (𝓝 (hu_lp.toLp u)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun k ↦ ‖(huk_lp k).toLp (u_seq k) - hu_lp.toLp u‖ ^ 2)
          atTop (𝓝 0) := by
        refine htend.congr' (Eventually.of_forall fun k ↦ ?_)
        dsimp only
        rw [← MemLp.toLp_sub (huk_lp k) hu_lp, ← Lp.integral_norm_sq_eq_norm_sq,
          intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
        refine integral_congr_ae ?_
        filter_upwards [(hdiff_lp k).coeFn_toLp] with t ht; simp [ht]
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr' (Eventually.of_forall fun _ ↦ Real.sqrt_sq (norm_nonneg _))
    obtain ⟨ns, -, hae_sub⟩ := (tendstoInMeasure_of_tendsto_Lp hLp_tend).exists_seq_tendsto_ae
    have hae_box : ∀ᵐ t ∂μ, u t ∈ admissibleControlBox αMax ηMax μMax νMax := by
      have hall_coe : ∀ᵐ t ∂μ, ∀ m, ((huk_lp (ns m)).toLp (u_seq (ns m))) t = u_seq (ns m) t :=
        ae_all_iff.mpr fun m ↦ (huk_lp (ns m)).coeFn_toLp
      have hall_mem : ∀ᵐ t ∂μ, ∀ m, u_seq (ns m) t ∈ admissibleControlBox αMax ηMax μMax νMax :=
        ae_all_iff.mpr fun m ↦ (mem_admissibleControls_iff.mp (hu_seq (ns m))).2.1.ae_mem
      filter_upwards [hae_sub, hu_lp.coeFn_toLp, hall_coe, hall_mem] with t ht hu_t hcoe hmem
      exact (isClosed_admissibleControlBox αMax ηMax μMax νMax).mem_of_tendsto
        (by simpa only [hcoe, hu_t] using ht) (Eventually.of_forall hmem)
    refine ⟨hM, isMeasurableAdmissibleControl_iff.mpr ⟨hu_lp.aestronglyMeasurable, hae_box⟩,
      fun i ↦ ?_⟩
    let Ω : TopologicalSpace.Opens ℝ := ⟨Ioo 0 T, isOpen_Ioo⟩
    have htv_lsc : TauCeti.totalVariationOn volume Ω (fun t ↦ u t i) ≤
        Filter.liminf (fun k ↦ TauCeti.totalVariationOn volume Ω (fun t ↦ u_seq k t i)) atTop := by
      refine TauCeti.totalVariationOn_le_liminf_of_tendsto_integral fun ψ ↦ ?_
      rw [Metric.tendsto_nhds]; intro ε hε
      let Cψ : ℝ := ‖(ψ : BoundedContinuousFunction ℝ ℝ)‖
      have hψ_le : ∀ t, |ψ t| ≤ Cψ := fun t ↦ by
        simpa [Real.norm_eq_abs] using (ψ : BoundedContinuousFunction ℝ ℝ).norm_coe_le_norm t
      have hbound : ∀ k, |(∫ t, ψ t * u_seq k t i) - (∫ t, ψ t * u t i)| ≤
          Cψ * Real.sqrt T * Real.sqrt (∫ t in 0..T, ‖u_seq k t - u t‖ ^ 2) := fun k ↦ by
        have hk_loc : LocallyIntegrableOn (fun t ↦ u_seq k t i) Ω volume :=
          (((mem_admissibleControls_iff.mp (hu_seq k)).2.1.integrableOn_coord i).mono_set
            Ioo_subset_Icc_self).locallyIntegrableOn
        have h1 : IntegrableOn u (Icc 0 T) :=
          memLp_one_iff_integrable.mp (hu_lp.mono_exponent one_le_two)
        have hu_loc : LocallyIntegrableOn (fun t ↦ u t i) Ω volume :=
          IntegrableOn.locallyIntegrableOn (IntegrableOn.mono_set
            ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).integrable_comp h1)
            Ioo_subset_Icc_self)
        have hdiff_eq : (∫ t, ψ t * u_seq k t i) - (∫ t, ψ t * u t i) =
            ∫ t in 0..T, ψ t * (u_seq k t i - u t i) := by
          rw [← integral_sub (by simpa [smul_eq_mul] using ψ.integrable_smul hk_loc)
            (by simpa [smul_eq_mul] using ψ.integrable_smul hu_loc),
            intervalIntegral.integral_of_le hT]
          symm
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).trans
            (integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))
          have h0 : (ψ : ℝ → ℝ) t = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦
            ht (Ioo_subset_Ioc_self (ψ.tsupport_subset hts))
          simp [h0]
        rw [hdiff_eq]
        let g : ℝ → ℝ := fun t ↦ ‖u_seq k t - u t‖
        have hg_int : IntervalIntegrable g volume 0 T :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
            (memLp_one_iff_integrable.mp ((hdiff_lp k).mono_exponent one_le_two)).norm
        have hg2_int : IntervalIntegrable (fun t ↦ g t ^ 2) volume 0 T :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
            ((hdiff_lp k).integrable_norm_pow two_ne_zero)
        have hle1 : |∫ t in 0..T, ψ t * (u_seq k t i - u t i)| ≤ ∫ t in 0..T, Cψ * g t := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le hT
            (Eventually.of_forall fun t _ ↦ ?_) (hg_int.const_mul Cψ)
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul (hψ_le t) ?_ (abs_nonneg _) (norm_nonneg _)
          have hi := PiLp.norm_apply_le (u_seq k t - u t) i
          rwa [Real.norm_eq_abs, PiLp.sub_apply] at hi
        rw [intervalIntegral.integral_const_mul] at hle1
        have hcs := Real.sqrt_le_sqrt (sq_intervalIntegral_le_mul_sq hT hg_int hg2_int)
        rw [Real.sqrt_sq (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _),
          Real.sqrt_mul hT] at hcs
        exact hle1.trans ((mul_le_mul_of_nonneg_left hcs (norm_nonneg _)).trans_eq (by ring))
      have hzero : Tendsto (fun k ↦ Cψ * Real.sqrt T *
          Real.sqrt (∫ t in 0..T, ‖u_seq k t - u t‖ ^ 2)) atTop (𝓝 0) := by
        simpa using ((Real.continuous_sqrt.tendsto 0).comp htend).const_mul (Cψ * Real.sqrt T)
      filter_upwards [(Metric.tendsto_nhds.mp hzero) ε hε] with k hk
      rw [Real.dist_eq] at hk ⊢
      rw [sub_zero, abs_of_nonneg (by positivity)] at hk
      exact (hbound k).trans_lt hk
    exact htv_lsc.trans (liminf_le_of_frequently_le'
      (Eventually.of_forall fun k ↦ (mem_admissibleControls_iff.mp (hu_seq k)).2.2 i).frequently)

/-- **Helly's selection theorem on $\mathscr{U}_{\mathrm{ad}}$**
(`Revised_Manuscript1_clean.tex`, Step 1, line 343). -/
theorem exists_subseq_ae_and_L2_of_admissibleControls {αMax ηMax μMax νMax M T : ℝ}
    (hT : 0 ≤ T) {u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu_seq : ∀ k, u_seq k ∈ admissibleControls αMax ηMax μMax νMax M T) :
    ∃ (φ : ℕ → ℕ) (uLim : ℝ → EuclideanSpace ℝ (Fin 4)),
      StrictMono φ ∧ uLim ∈ admissibleControls αMax ηMax μMax νMax M T ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), Tendsto (fun k ↦ u_seq (φ k) t) atTop (𝓝 (uLim t))) ∧
      Tendsto (fun k ↦ ∫ t in 0..T, ‖u_seq (φ k) t - uLim t‖ ^ 2) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have hvol0 : volume.restrict (Icc (0 : ℝ) 0) = 0 := by
      rw [Icc_self, Measure.restrict_eq_zero.mpr (measure_singleton 0)]
    exact ⟨id, u_seq 0, strictMono_id, hu_seq 0, by rw [hvol0]; simp, by simp⟩
  · choose v hv_ae hv_box hv_var using fun k ↦
      exists_bv_rep_of_mem_admissibleControls hTpos (hu_seq k)
    have hM : 0 ≤ M := (mem_admissibleControls_iff.mp (hu_seq 0)).1
    let Cbox : ℝ := max 0 (αMax + ηMax + μMax + νMax)
    let Vtot : ℝ≥0 := ⟨4 * M, by positivity⟩
    have hv_norm : ∀ k, ‖v k 0‖ ≤ Cbox := fun k ↦
      (norm_le_of_mem_admissibleControlBox (hv_box k 0)).trans (le_max_right _ _)
    have hv_eVar : ∀ k, eVariationOn (v k) (Icc 0 T) ≤ Vtot := fun k ↦ by
      have hsum : eVariationOn (v k) (Icc 0 T) ≤
          ∑ i : Fin 4, eVariationOn (fun t ↦ v k t i) (Icc 0 T) := by
        rw [eVariationOn]
        refine iSup_le fun ⟨m, p, hp_mono, hp_mem⟩ ↦ ?_
        calc ∑ l ∈ Finset.range m, edist (v k (p (l + 1))) (v k (p l))
            ≤ ∑ l ∈ Finset.range m, ∑ i : Fin 4, edist (v k (p (l + 1)) i) (v k (p l) i) := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              simp only [edist_dist, dist_eq_norm, Real.norm_eq_abs]
              rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [show v k (p (l + 1)) - v k (p l) = ∑ i : Fin 4,
                  (v k (p (l + 1)) i - v k (p l) i) • EuclideanSpace.single i (1 : ℝ) by
                ext j; simp [EuclideanSpace.single, Pi.single_apply]]
              refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
              rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single,
                norm_one, mul_one]
          _ = ∑ i : Fin 4, ∑ l ∈ Finset.range m, edist (v k (p (l + 1)) i) (v k (p l) i) :=
              Finset.sum_comm
          _ ≤ ∑ i : Fin 4, eVariationOn (fun t ↦ v k t i) (Icc 0 T) :=
              Finset.sum_le_sum fun i _ ↦ le_iSup
                (f := fun q : ℕ × {u : ℕ → ℝ // Monotone u ∧ ∀ j, u j ∈ Icc 0 T} ↦
                  ∑ l ∈ Finset.range q.1, edist (v k (q.2.1 (l + 1)) i) (v k (q.2.1 l) i))
                ⟨m, ⟨p, hp_mono, hp_mem⟩⟩
      calc eVariationOn (v k) (Icc 0 T)
          ≤ ∑ _i : Fin 4, ENNReal.ofReal M := hsum.trans (Finset.sum_le_sum fun i _ ↦ hv_var k i)
        _ = Vtot := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
          rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_eq_coe_nnreal (by positivity)
    obtain ⟨φ, uLim, hφ, -, hconv_pt, -, -⟩ :=
      BoundedVariationOn.exists_subseq_tendsto_Icc hv_norm hv_eVar
    have hae_conv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
        Tendsto (fun k ↦ u_seq (φ k) t) atTop (𝓝 (uLim t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_all_iff.mpr fun k ↦ hv_ae (φ k)] with t ht hvk
      simpa only [hvk] using hconv_pt t ht
    have huLim_meas : AEStronglyMeasurable uLim (volume.restrict (Icc 0 T)) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun k ↦ (mem_admissibleControls_iff.mp (hu_seq (φ k))).2.1.aestronglyMeasurable) hae_conv
    have huLim_box : ∀ t ∈ Icc 0 T, uLim t ∈ admissibleControlBox αMax ηMax μMax νMax :=
      fun t ht ↦ (isClosed_admissibleControlBox αMax ηMax μMax νMax).mem_of_tendsto
        (hconv_pt t ht) (Eventually.of_forall fun k ↦ hv_box (φ k) t)
    have huLim_lp : MemLp uLim 2 (volume.restrict (Icc 0 T)) := by
      refine MemLp.of_bound huLim_meas Cbox ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (norm_le_of_mem_admissibleControlBox (huLim_box t ht)).trans (le_max_right _ _)
    have hL2 : Tendsto (fun k ↦ ∫ t in 0..T, ‖u_seq (φ k) t - uLim t‖ ^ 2) atTop (𝓝 0) := by
      have hdom : IntegrableOn (fun _ : ℝ ↦ (2 * Cbox) ^ 2) (Icc 0 T) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hdct : Tendsto (fun k ↦ ∫ t in Icc 0 T, ‖u_seq (φ k) t - uLim t‖ ^ 2)
          atTop (𝓝 (∫ _t in Icc 0 T, (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * Cbox) ^ 2)
          (fun k ↦ (((mem_admissibleControls_iff.mp
            (hu_seq (φ k))).2.1.aestronglyMeasurable.sub huLim_meas).norm.pow 2))
          hdom (fun k ↦ ?_) ?_
        · filter_upwards [ae_restrict_mem measurableSet_Icc,
            (mem_admissibleControls_iff.mp (hu_seq (φ k))).2.1.ae_mem] with t ht hut
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hsub : ‖u_seq (φ k) t - uLim t‖ ≤ 2 * Cbox := by
            linarith [norm_sub_le (u_seq (φ k) t) (uLim t),
              (norm_le_of_mem_admissibleControlBox hut).trans (le_max_right 0 _),
              (norm_le_of_mem_admissibleControlBox (huLim_box t ht)).trans (le_max_right 0 _)]
          exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
        · filter_upwards [hae_conv] with t ht
          simpa using ((ht.sub_const (uLim t)).norm.pow 2)
      rw [MeasureTheory.integral_zero] at hdct
      refine hdct.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ⟨φ, uLim, hφ, mem_admissibleControls_of_tendsto_L2 hT (fun k ↦ hu_seq (φ k))
      huLim_lp hL2, hae_conv, hL2⟩

end Papers.arxiv_2509_09075
