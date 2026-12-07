module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hongliang Lai, Mengyu Luo, and Jie Zhang,
"When is the operation $\tau_{_{T,L}}$ a triangle function on $\Delta^+$?",
arXiv:2510.26439 (v2), https://arxiv.org/abs/2510.26439.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilisticMetric.Archimedean
public import PaperLib.Probability.ProbabilisticMetric.TriangleFunction

import PaperLib.Probability.ProbabilisticMetric.TriangleConvolution

/-!
# Sufficiency of Conditions for $\tau_{T, L}$ to Be a Triangle Function (`arXiv:2510.26439v2`)

This module formalizes the sufficiency direction of the characterization theorem in
Hongliang Lai, Mengyu Luo, and Jie Zhang, *"When is the operation $\tau_{_{T,L}}$ a triangle
function on $\Delta^+$?"* (`arXiv:2510.26439v2`, Section 3):
1. **Strict-level attainment lemma** (`exists_eq_and_tauOp_le_of_lt`): for any t-norm `T`, any
   continuous Archimedean t-conorm `L` on `[0, ∞]`, any `f, g ∈ Δ⁺`, and any `y < ∞` and
   `y < x`, there exist `u, v ∈ [0, ∞]` with `L u v = x` and `tauOp T L f g y ≤ T (f u) (g v)`.
2. **Sufficiency in the Archimedean / weakly left-continuous regime**
   (`mapsIntoDistanceDistribution_tauOp_of_isArchimedean`,
   `isRawTriangleFunction_tauOp_of_isArchimedean`): if `T` is a weakly left-continuous t-norm and
   `L` is a continuous Archimedean t-conorm, then `tauOp T L` maps `Δ⁺ × Δ⁺` into `Δ⁺` and defines
   a triangle function on `Δ⁺`.
3. **Combined repaired sufficiency theorem**
   (`isRawTriangleFunction_tauOp_of_archimedean_or_leftContinuous`): if `T` is a t-norm and `L` is
   a continuous t-conorm satisfying `(LCS)`, and either (`L` is Archimedean and `T` is weakly
   left-continuous) or (`L` is non-Archimedean and `T` is left-continuous), then `tauOp T L` is a
   raw triangle function on `Δ⁺`.
4. **Counterexample to the unguarded non-Archimedean statement without `(LCS)`**
   (`ordinalTruncAddMax`, `erratum_suff_proo_missing_lcs`): the continuous non-Archimedean t-conorm
   `L(u, v) = min(u + v, 1)` on `[0, 1]²` and `max(u, v)` elsewhere fails `(LCS)`, and even for the
   continuous (hence left-continuous) minimum t-norm `TNorm.godel`, `tauOp ⇑TNorm.godel
   ordinalTruncAddMax` fails left-continuity at `x = 1` on `(step (1/2), step (1/2))` and is not a
   triangle function.

## Main declarations

* `Papers.arxiv_2510_26439.exists_eq_and_tauOp_le_of_lt`: attainment of `tauOp T L f g y` at any
  strictly larger level `x > y` for every continuous Archimedean t-conorm `L` and t-norm `T`.
* `Papers.arxiv_2510_26439.mapsIntoDistanceDistribution_tauOp_of_isArchimedean`: closure of `Δ⁺`
  under `tauOp T L` for a weakly left-continuous t-norm `T` and a continuous Archimedean t-conorm
  `L`.
* `Papers.arxiv_2510_26439.isRawTriangleFunction_tauOp_of_isArchimedean`: sufficiency of weak
  left-continuity of `T` and the Archimedean property of continuous `L` for `tauOp T L` to be a
  raw triangle function on `Δ⁺`.
* `Papers.arxiv_2510_26439.isRawTriangleFunction_tauOp_of_archimedean_or_leftContinuous`:
  combined repaired sufficiency theorem under the `(LCS)` hypothesis on `L`.
* `Papers.arxiv_2510_26439.ordinalTruncAddMax`,
  `Papers.arxiv_2510_26439.isTConorm_ordinalTruncAddMax`,
  `Papers.arxiv_2510_26439.continuous_ordinalTruncAddMax`,
  `Papers.arxiv_2510_26439.not_isArchimedeanTConorm_ordinalTruncAddMax`,
  `Papers.arxiv_2510_26439.not_satisfiesLCS_ordinalTruncAddMax`,
  `Papers.arxiv_2510_26439.not_isRawTriangleFunction_tauOp_godel_ordinalTruncAddMax`,
  `Papers.arxiv_2510_26439.erratum_suff_proo_missing_lcs`: continuous non-Archimedean t-conorm
  failing `(LCS)` and witnessing that `(LCS)` cannot be omitted in the non-Archimedean sufficiency
  branch.

## Source correspondence

* Lemma 3.4 (`main.tex`, lines 997–1019):
  `Papers.arxiv_2510_26439.exists_eq_and_tauOp_le_of_lt`.
* Proposition 3.5 (`main.tex`, lines 1022–1126, Part I):
  `Papers.arxiv_2510_26439.mapsIntoDistanceDistribution_tauOp_of_isArchimedean`,
  `Papers.arxiv_2510_26439.isRawTriangleFunction_tauOp_of_isArchimedean`.
* Proposition 3.5 (`main.tex`, lines 1022–1126, combined with `(LCS)` restored):
  `Papers.arxiv_2510_26439.isRawTriangleFunction_tauOp_of_archimedean_or_leftContinuous`.

## Formalization Notes

* In `main.tex`, lines 1022–1024 (`arXiv:2510.26439v2`), the statement omits
  the hypothesis that `L` satisfies condition `(LCS)` (which holds automatically in the Archimedean
  branch by `satisfiesLCS_of_isArchimedeanTConorm`, and is used in the proof of Part II on line
  1125, where the final sentence also contains a slip writing "Archimedean" in place of
  "non-Archimedean with condition `(LCS)`"). Without `(LCS)`, the non-Archimedean branch does not
  hold: `ordinalTruncAddMax` is a continuous non-Archimedean t-conorm and `⇑TNorm.godel` is a
  left-continuous t-norm, yet `tauOp ⇑TNorm.godel ordinalTruncAddMax` does not map `Δ⁺ × Δ⁺` into
  `Δ⁺` (hence is not a triangle function); see
  `Papers.arxiv_2510_26439.erratum_suff_proo_missing_lcs`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2510_26439

open ProbabilityTheory ProbabilityTheory.DistanceDistributionFun

/-! ### 1. Strict-Level Attainment Lemma for Continuous Archimedean T-Conorms -/

/-- For a t-norm `T`, a continuous Archimedean t-conorm `L` on `ℝ≥0∞`, distributions `f, g ∈ Δ⁺`,
and `y < ⊤` with `y < x`, there exist `u, v ∈ ℝ≥0∞` such that `L u v = x` and
`tauOp T L f g y ≤ T (f u) (g v)`. -/
theorem exists_eq_and_tauOp_le_of_lt {T : I → I → I} (hT : IsTNorm T)
    {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L))
    (hArch : IsArchimedeanTConorm L) (f g : DistanceDistributionFun) {y x : ℝ≥0∞}
    (hytop : y < ⊤) (hyx : y < x) :
    ∃ u v : ℝ≥0∞, L u v = x ∧ tauOp T L f g y ≤ T (f u) (g v) := by
  have hT_pre := hT.toIsTNormPreOp
  by_cases hxtop : x = ⊤
  · subst hxtop
    refine ⟨⊤, ⊤, hL.top_left ⊤, ?_⟩
    rw [f.map_top, g.map_top, hT_pre.mul_one]
    exact unitInterval.le_one'
  set c : I := tauOp T L f g y
  by_cases hc0 : c = 0
  · refine ⟨0, x, hL.zero_left x, ?_⟩
    rw [hc0]; exact unitInterval.nonneg'
  have hc_pos : (0 : ℝ) < (c : ℝ) := unitInterval.pos_iff_ne_zero.mpr hc0
  have hex_approx : ∀ n : ℕ, ∃ u v : ℝ≥0∞, L u v = y ∧
      (c : ℝ) - 1 / ((n : ℝ) + 1) < (T (f u) (g v) : ℝ) := by
    intro n
    set r_val : ℝ := max 0 ((c : ℝ) - 1 / ((n : ℝ) + 1))
    have hr_lt_c : r_val < (c : ℝ) := max_lt hc_pos (sub_lt_self _ (by positivity))
    let r : I := ⟨r_val, le_max_left _ _, hr_lt_c.le.trans c.2.2⟩
    have hr_lt : r < c := Subtype.coe_lt_coe.mp hr_lt_c
    rw [show c = ⨆ (u : ℝ≥0∞) (v : ℝ≥0∞) (_ : L u v = y), T (f u) (g v) from
      tauOp_def T L f g y] at hr_lt
    obtain ⟨u, hu⟩ := lt_iSup_iff.mp hr_lt
    obtain ⟨v, hv⟩ := lt_iSup_iff.mp hu
    obtain ⟨huv, hlt⟩ := lt_iSup_iff.mp hv
    exact ⟨u, v, huv, (le_max_right 0 _).trans_lt (Subtype.coe_lt_coe.mpr hlt)⟩
  choose u_seq v_seq huv_seq hT_seq using hex_approx
  let p_seq : ℕ → ℝ≥0∞ × ℝ≥0∞ := fun n ↦ (u_seq n, v_seq n)
  have hp_mem : ∀ n : ℕ, p_seq n ∈ Icc (0 : ℝ≥0∞) y ×ˢ Icc (0 : ℝ≥0∞) y := fun n ↦
    ⟨⟨bot_le, (hL.le_left _ _).trans_eq (huv_seq n)⟩,
      ⟨bot_le, (hL.le_right _ _).trans_eq (huv_seq n)⟩⟩
  have hcomp : IsCompact (Icc (0 : ℝ≥0∞) y ×ˢ Icc (0 : ℝ≥0∞) y) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨u0, v0⟩, hp0_mem, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hp_mem
  have hφ_u_tend : Tendsto (fun k ↦ u_seq (φ k)) atTop (𝓝 u0) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hφ_v_tend : Tendsto (fun k ↦ v_seq (φ k)) atTop (𝓝 v0) :=
    continuous_snd.continuousAt.tendsto.comp hφ_tend
  have huv0_eq : L u0 v0 = y := by
    have hlimL : Tendsto (fun k ↦ L (u_seq (φ k)) (v_seq (φ k))) atTop (𝓝 (L u0 v0)) :=
      (hcL.tendsto (u0, v0)).comp hφ_tend
    have hconst : Tendsto (fun k ↦ L (u_seq (φ k)) (v_seq (φ k))) atTop (𝓝 y) := by
      simp_rw [huv_seq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlimL hconst
  have hbound_of_freq : ∀ ux vx : ℝ≥0∞,
      (∃ᶠ k in atTop, u_seq (φ k) ≤ ux ∧ v_seq (φ k) ≤ vx) → c ≤ T (f ux) (g vx) := by
    intro ux vx hfreq
    have hfreq_T : ∃ᶠ k in atTop,
        (c : ℝ) - 1 / ((φ k : ℝ) + 1) < (T (f ux) (g vx) : ℝ) := by
      refine hfreq.mono fun k hk ↦ (hT_seq (φ k)).trans_le ?_
      exact Subtype.coe_le_coe.mpr (hT_pre.mono (f.monotone hk.1) (g.monotone hk.2))
    have hlim_c : Tendsto (fun k : ℕ ↦ (c : ℝ) - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (c : ℝ)) := by
      have hden : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro B
        obtain ⟨N, hN⟩ := exists_nat_gt B
        refine ⟨N, fun k hk ↦ ?_⟩
        have h1 : (N : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hk.trans (hφ_mono.id_le k))
        linarith
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    have hle_r : (c : ℝ) ≤ (T (f ux) (g vx) : ℝ) := by
      by_contra hgt
      push Not at hgt
      have hev : ∀ᶠ k in atTop, (T (f ux) (g vx) : ℝ) < (c : ℝ) - 1 / ((φ k : ℝ) + 1) :=
        hlim_c.eventually (Ioi_mem_nhds hgt)
      obtain ⟨k, hk1, hk2⟩ := (hfreq_T.and_eventually hev).exists
      exact hk1.not_gt hk2
    exact Subtype.coe_le_coe.mp hle_r
  have hsplit : (∃ᶠ k in atTop, u_seq (φ k) ≤ u0) ∨ (∃ᶠ k in atTop, u0 ≤ u_seq (φ k)) := by
    rw [← frequently_or_distrib]
    exact Eventually.frequently (Eventually.of_forall fun k ↦ le_total (u_seq (φ k)) u0)
  rcases hsplit with hfreq_le | hfreq_ge
  · have hcont : ContinuousOn (fun t : ℝ≥0∞ ↦ L u0 t) (Icc v0 x) :=
      (hcL.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hv0_le_x : v0 ≤ x := hp0_mem.2.2.trans hyx.le
    have hx_mem : x ∈ Icc (L u0 v0) (L u0 x) := ⟨huv0_eq.le.trans hyx.le, hL.le_right u0 x⟩
    obtain ⟨vx, hvx_mem, hvx_eq⟩ := intermediate_value_Icc hv0_le_x hcont hx_mem
    dsimp only at hvx_eq
    have hv0_lt_vx : v0 < vx := lt_of_le_of_ne hvx_mem.1 fun heq ↦ by
      rw [← heq, huv0_eq] at hvx_eq; exact hyx.ne hvx_eq
    have hev_v : ∀ᶠ k in atTop, v_seq (φ k) ≤ vx :=
      (hφ_v_tend.eventually (Iio_mem_nhds hv0_lt_vx)).mono fun _ h ↦ h.le
    exact ⟨u0, vx, hvx_eq, hbound_of_freq u0 vx (hfreq_le.and_eventually hev_v)⟩
  · have hcont : ContinuousOn (fun t : ℝ≥0∞ ↦ L t v0) (Icc u0 x) :=
      (hcL.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hu0_le_x : u0 ≤ x := hp0_mem.1.2.trans hyx.le
    have hx_mem : x ∈ Icc (L u0 v0) (L x v0) := ⟨huv0_eq.le.trans hyx.le, hL.le_left x v0⟩
    obtain ⟨ux, hux_mem, hux_eq⟩ := intermediate_value_Icc hu0_le_x hcont hx_mem
    dsimp only at hux_eq
    have hu0_lt_ux : u0 < ux := lt_of_le_of_ne hux_mem.1 fun heq ↦ by
      rw [← heq, huv0_eq] at hux_eq; exact hyx.ne hux_eq
    have hfreq_v : ∃ᶠ k in atTop, v_seq (φ k) ≤ v0 := by
      refine hfreq_ge.mono fun k hk ↦ ?_
      by_contra hlt
      push Not at hlt
      have hbad : y < L (u_seq (φ k)) (v_seq (φ k)) := by
        rw [← huv0_eq]
        exact (hL.mono_left hk v0).trans_lt
          (hL.strictMono_right_of_lt_top hcL hArch hlt (by rw [huv_seq]; exact hytop))
      rw [huv_seq] at hbad
      exact hbad.false
    have hev_u : ∀ᶠ k in atTop, u_seq (φ k) ≤ ux :=
      (hφ_u_tend.eventually (Iio_mem_nhds hu0_lt_ux)).mono fun _ h ↦ h.le
    exact ⟨ux, v0, hux_eq,
      hbound_of_freq ux v0 ((hfreq_v.and_eventually hev_u).mono fun _ h ↦ ⟨h.2, h.1⟩)⟩

/-! ### 2. Sufficiency in the Archimedean / Weakly Left-Continuous Regime -/

/-- If `T` is a weakly left-continuous t-norm and `L` is a continuous Archimedean t-conorm on
`ℝ≥0∞`, then `tauOp T L` maps `Δ⁺ × Δ⁺` into `Δ⁺`. -/
theorem mapsIntoDistanceDistribution_tauOp_of_isArchimedean {T : I → I → I} (hT : IsTNorm T)
    (hwlc : IsWeaklyLeftContinuousOp T) {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L)
    (hcL : Continuous (Function.uncurry L)) (hArch : IsArchimedeanTConorm L) :
    MapsIntoDistanceDistribution (tauOp T L) := by
  have hT_pre := hT.toIsTNormPreOp
  have hL_pre := hL.isTConormPreOp_of_continuous hcL
  intro f g
  have hmono : Monotone (tauOp T L f g) := tauOp_monotone hT_pre hL_pre f g
  refine ⟨tauOp_zero_of_isTConorm hT_pre hL f g, tauOp_top hT_pre hL_pre f g, hmono,
    fun x hx0 hxtop ↦ ?_⟩
  rw [continuousWithinAt_Iio_iff_eq_iSup_lt hmono hx0 hxtop]
  refine le_antisymm ?_ (iSup₂_le fun z hz ↦ hmono hz.le)
  refine tauOp_le fun u v huv ↦ ?_
  by_cases hfu : f u = 0
  · rw [hfu, hT_pre.zero_mul]; exact unitInterval.nonneg'
  by_cases hgv : g v = 0
  · rw [hgv, hT_pre.mul_zero]; exact unitInterval.nonneg'
  have hu0 : 0 < u := pos_iff_ne_zero.mpr fun h0 ↦ hfu (by rw [h0, f.map_zero])
  have hv0 : 0 < v := pos_iff_ne_zero.mpr fun h0 ↦ hgv (by rw [h0, g.map_zero])
  have hutop : u < ⊤ := (hL.le_left u v).trans_lt (huv.symm ▸ hxtop)
  have hvtop : v < ⊤ := (hL.le_right u v).trans_lt (huv.symm ▸ hxtop)
  rw [isWeaklyLeftContinuousOp_iff.mp hwlc (f u) (g v)
    (unitInterval.pos_iff_ne_zero.mpr hfu) (unitInterval.pos_iff_ne_zero.mpr hgv)]
  refine iSup₂_le fun p hp ↦ ?_
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [g.apply_eq_iSup_lt hv0 hvtop] at h2
    obtain ⟨v', hv'_lt⟩ := lt_iSup_iff.mp h2
    obtain ⟨hv'v, hbv'⟩ := lt_iSup_iff.mp hv'_lt
    have hL_lt : L u v' < x := huv ▸ hL.strictMono_right_of_lt_top hcL hArch hv'v (huv.symm ▸ hxtop)
    exact (hT_pre.mono h1 hbv'.le).trans (le_iSup₂_of_le (L u v') hL_lt (le_tauOp rfl))
  · rw [f.apply_eq_iSup_lt hu0 hutop] at h1
    obtain ⟨u', hu'_lt⟩ := lt_iSup_iff.mp h1
    obtain ⟨hu'u, hau'⟩ := lt_iSup_iff.mp hu'_lt
    have hL_lt : L u' v < x := huv ▸ hL.strictMono_left_of_lt_top hcL hArch hu'u (huv.symm ▸ hxtop)
    exact (hT_pre.mono hau'.le h2).trans (le_iSup₂_of_le (L u' v) hL_lt (le_tauOp rfl))

private lemma tauOp_comm_of_isTNorm_isTConorm {T : I → I → I} (hT : IsTNorm T)
    {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) (f g : DistanceDistributionFun) (x : ℝ≥0∞) :
    tauOp T L f g x = tauOp T L g f x := by
  refine le_antisymm ?_ ?_ <;> refine tauOp_le fun u v huv ↦ ?_ <;>
    · rw [hT.comm]; exact le_tauOp ((hL.comm v u).trans huv)

private lemma tauOp_left_assoc_eq_triple {T : I → I → I} (hT : IsTNorm T)
    (hwlc : IsWeaklyLeftContinuousOp T) {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L)
    (hcL : Continuous (Function.uncurry L)) (hArch : IsArchimedeanTConorm L)
    (f g h : DistanceDistributionFun) {x : ℝ≥0∞} (hx0 : 0 < x) (hxtop : x < ⊤) :
    tauOp T L
      (toTriangleOp (tauOp T L)
        (mapsIntoDistanceDistribution_tauOp_of_isArchimedean hT hwlc hL hcL hArch) f g) h x =
      ⨆ (a : ℝ≥0∞) (b : ℝ≥0∞) (c : ℝ≥0∞) (_ : L (L a b) c = x), T (T (f a) (g b)) (h c) := by
  have hT_pre := hT.toIsTNormPreOp
  have hMaps := mapsIntoDistanceDistribution_tauOp_of_isArchimedean hT hwlc hL hcL hArch
  set fg : DistanceDistributionFun := toTriangleOp (tauOp T L) hMaps f g
  set fgh : DistanceDistributionFun := toTriangleOp (tauOp T L) hMaps fg h
  refine le_antisymm ?_ ?_
  · have hlc : tauOp T L fg h x = ⨆ (y : ℝ≥0∞) (_ : y < x), tauOp T L fg h y := by
      simpa only [fgh, toTriangleOp_apply] using fgh.apply_eq_iSup_lt hx0 hxtop
    rw [hlc]
    refine iSup₂_le fun y hy ↦ tauOp_le fun u v huv ↦ ?_
    by_cases hu0 : u = 0
    · subst hu0
      rw [fg.map_zero, hT_pre.zero_mul]
      exact unitInterval.nonneg'
    have hu_le_x : u ≤ x := ((hL.le_left u v).trans_eq huv).trans hy.le
    have hu_top : u < ⊤ := hu_le_x.trans_lt hxtop
    have hcont : ContinuousOn (fun t : ℝ≥0∞ ↦ L t v) (Icc u x) :=
      (hcL.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hx_mem : x ∈ Icc (L u v) (L x v) := ⟨huv.le.trans hy.le, hL.le_left x v⟩
    obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc hu_le_x hcont hx_mem
    dsimp only at hw_eq
    have hu_lt_w : u < w := lt_of_le_of_ne hw_mem.1 fun heq ↦ by
      rw [← heq, huv] at hw_eq; exact hy.ne hw_eq
    obtain ⟨a, b, hab_eq, hab_le⟩ :=
      exists_eq_and_tauOp_le_of_lt hT hL hcL hArch f g hu_top hu_lt_w
    have habv_eq : L (L a b) v = x := by rw [hab_eq]; exact hw_eq
    have hstep : T (fg u) (h v) ≤ T (T (f a) (g b)) (h v) :=
      hT_pre.mono_left (by simpa only [fg, toTriangleOp_apply] using hab_le) (h v)
    exact hstep.trans
      (le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le v (le_iSup_of_le habv_eq le_rfl))))
  · refine iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun c ↦ iSup_le fun habc ↦ ?_
    have hstep : T (T (f a) (g b)) (h c) ≤ T (fg (L a b)) (h c) :=
      hT_pre.mono_left (by simpa only [fg, toTriangleOp_apply] using le_tauOp (L := L) rfl) (h c)
    exact hstep.trans (le_tauOp habc)

/-- If `T` is a weakly left-continuous t-norm on `[0, 1]` and `L` is a continuous Archimedean
t-conorm on `ℝ≥0∞`, then `tauOp T L` is a raw triangle function on `Δ⁺`. -/
theorem isRawTriangleFunction_tauOp_of_isArchimedean {T : I → I → I} (hT : IsTNorm T)
    (hwlc : IsWeaklyLeftContinuousOp T) {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L)
    (hcL : Continuous (Function.uncurry L)) (hArch : IsArchimedeanTConorm L) :
    IsRawTriangleFunction (tauOp T L) := by
  have hT_pre := hT.toIsTNormPreOp
  have hMaps := mapsIntoDistanceDistribution_tauOp_of_isArchimedean hT hwlc hL hcL hArch
  rw [isRawTriangleFunction_iff_toTriangleOp hMaps]
  set τ := toTriangleOp (tauOp T L) hMaps
  refine ⟨fun f g ↦ ?_, fun f g h ↦ ?_, fun f₁ f₂ g₁ g₂ hf hg x ↦ ?_, fun f ↦ ?_⟩
  · apply DistanceDistributionFun.ext; intro x
    exact tauOp_comm_of_isTNorm_isTConorm hT hL f g x
  · apply DistanceDistributionFun.ext; intro x
    by_cases hx0 : x = 0
    · subst hx0; simp
    by_cases hxtop : x = ⊤
    · subst hxtop; simp
    have hx0' : 0 < x := pos_iff_ne_zero.mpr hx0
    have hxtop' : x < ⊤ := lt_top_iff_ne_top.mpr hxtop
    have hLHS : τ (τ f g) h x =
        ⨆ (a : ℝ≥0∞) (b : ℝ≥0∞) (c : ℝ≥0∞) (_ : L (L a b) c = x), T (T (f a) (g b)) (h c) :=
      tauOp_left_assoc_eq_triple hT hwlc hL hcL hArch f g h hx0' hxtop'
    have hcomm_gh : τ g h = τ h g :=
      DistanceDistributionFun.ext fun z ↦ tauOp_comm_of_isTNorm_isTConorm hT hL g h z
    have hRHS : τ f (τ g h) x =
        ⨆ (c : ℝ≥0∞) (b : ℝ≥0∞) (a : ℝ≥0∞) (_ : L (L c b) a = x), T (T (h c) (g b)) (f a) := by
      calc τ f (τ g h) x = τ (τ g h) f x := tauOp_comm_of_isTNorm_isTConorm hT hL f (τ g h) x
        _ = τ (τ h g) f x := by rw [hcomm_gh]
        _ = _ := tauOp_left_assoc_eq_triple hT hwlc hL hcL hArch h g f hx0' hxtop'
    rw [hLHS, hRHS]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun c ↦ iSup_le fun habc ↦ ?_
      have hL_eq : L (L c b) a = x := by
        rw [hL.comm c b, hL.comm (L b c) a, ← hL.assoc, hL.comm a b, hL.comm b a]
        exact habc
      have hT_eq : T (T (f a) (g b)) (h c) = T (T (h c) (g b)) (f a) := by
        rw [hT.assoc, hT.comm (f a), hT.comm (g b)]
      rw [hT_eq]
      exact le_iSup_of_le c (le_iSup_of_le b (le_iSup_of_le a (le_iSup_of_le hL_eq le_rfl)))
    · refine iSup_le fun c ↦ iSup_le fun b ↦ iSup_le fun a ↦ iSup_le fun hcba ↦ ?_
      have hL_eq : L (L a b) c = x := by
        rw [hL.assoc, hL.comm a (L b c), hL.comm b c]
        exact hcba
      have hT_eq : T (T (h c) (g b)) (f a) = T (T (f a) (g b)) (h c) := by
        rw [hT.comm (h c) (g b), hT.comm (T (g b) (h c)) (f a), ← hT.assoc]
      rw [hT_eq]
      exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le c (le_iSup_of_le hL_eq le_rfl)))
  · exact tauOp_mono_args hT_pre L hf hg x
  · apply DistanceDistributionFun.ext; intro x
    exact tauOp_step_zero_right hT_pre hL hcL f x

/-! ### 3. Combined Repaired Sufficiency Theorem -/

/-- **Combined sufficiency theorem (with `(LCS)` restored)**: for a t-norm `T` and a continuous
t-conorm `L` on `ℝ≥0∞` satisfying `(LCS)`, if either (`L` is Archimedean and `T` is weakly
left-continuous) or (`L` is non-Archimedean and `T` is left-continuous), then `tauOp T L` is a raw
triangle function on `Δ⁺`. -/
theorem isRawTriangleFunction_tauOp_of_archimedean_or_leftContinuous {T : I → I → I}
    (hT : IsTNorm T) {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L)
    (hcL : Continuous (Function.uncurry L)) (hLCS : SatisfiesLCS L)
    (hcond : (IsArchimedeanTConorm L ∧ IsWeaklyLeftContinuousOp T) ∨
      (¬ IsArchimedeanTConorm L ∧ IsLeftContinuousOp T)) :
    IsRawTriangleFunction (tauOp T L) := by
  rcases hcond with ⟨hArch, hwlc⟩ | ⟨_, hlc⟩
  · exact isRawTriangleFunction_tauOp_of_isArchimedean hT hwlc hL hcL hArch
  · exact isRawTriangleFunction_tauOp hT hlc hL hcL hLCS

/-! ### 4. Counterexample Showing `(LCS)` Cannot Be Omitted in the Non-Archimedean Branch -/

/-- The continuous non-Archimedean ordinal-sum t-conorm on `ℝ≥0∞` equal to `min (u + v) 1` when
`max u v ≤ 1` and `max u v` otherwise. It has the nontrivial idempotent `1` and fails `(LCS)` on
`[0, 1]²`. -/
def ordinalTruncAddMax (u v : ℝ≥0∞) : ℝ≥0∞ :=
  if max u v ≤ 1 then min (u + v) 1 else max u v

/-- Definitional unfolding of `ordinalTruncAddMax`. -/
theorem ordinalTruncAddMax_def (u v : ℝ≥0∞) :
    ordinalTruncAddMax u v = if max u v ≤ 1 then min (u + v) 1 else max u v := by
  rw [ordinalTruncAddMax]

@[simp]
theorem ordinalTruncAddMax_of_le_one {u v : ℝ≥0∞} (hu : u ≤ 1) (hv : v ≤ 1) :
    ordinalTruncAddMax u v = min (u + v) 1 := by
  rw [ordinalTruncAddMax_def, ite_eq_left (max_le hu hv)]

@[simp]
theorem ordinalTruncAddMax_of_one_lt_left {u v : ℝ≥0∞} (hu : 1 < u) :
    ordinalTruncAddMax u v = max u v := by
  rw [ordinalTruncAddMax_def, ite_eq_right (not_le.mpr (lt_max_of_lt_left hu))]

@[simp]
theorem ordinalTruncAddMax_of_one_lt_right {u v : ℝ≥0∞} (hv : 1 < v) :
    ordinalTruncAddMax u v = max u v := by
  rw [ordinalTruncAddMax_def, ite_eq_right (not_le.mpr (lt_max_of_lt_right hv))]

/-- On the upper region `1 ≤ max u v`, `ordinalTruncAddMax u v` agrees with `max u v`. -/
theorem ordinalTruncAddMax_of_one_le_max {u v : ℝ≥0∞} (h : 1 ≤ max u v) :
    ordinalTruncAddMax u v = max u v := by
  rw [ordinalTruncAddMax_def]
  split_ifs with hle
  · have hmax1 : max u v = 1 := le_antisymm hle h
    have hsum : 1 ≤ u + v := by
      rw [← hmax1]
      exact max_le le_self_add le_add_self
    rw [min_eq_right hsum, hmax1]
  · rfl

/-- `ordinalTruncAddMax` is a t-conorm on `ℝ≥0∞`. -/
theorem isTConorm_ordinalTruncAddMax : IsTConorm ordinalTruncAddMax := by
  rw [isTConorm_iff]
  have hcomm : ∀ u v : ℝ≥0∞, ordinalTruncAddMax u v = ordinalTruncAddMax v u := fun u v ↦ by
    simp only [ordinalTruncAddMax_def, max_comm, add_comm]
  refine ⟨?_, hcomm, ?_, ?_⟩
  · intro u v w
    rcases le_or_gt u 1 with hu | hu <;> rcases le_or_gt v 1 with hv | hv <;>
      rcases le_or_gt w 1 with hw | hw
    · rw [ordinalTruncAddMax_of_le_one hu hv, ordinalTruncAddMax_of_le_one (min_le_right _ _) hw,
        ordinalTruncAddMax_of_le_one hv hw, ordinalTruncAddMax_of_le_one hu (min_le_right _ _)]
      rcases le_total (u + v) 1 with huv | huv <;> rcases le_total (v + w) 1 with hvw | hvw
      · rw [min_eq_left huv, min_eq_left hvw, add_assoc]
      · rw [min_eq_left huv, min_eq_right hvw,
          min_eq_right (hvw.trans (by rw [add_assoc]; exact le_add_self)),
          min_eq_right (le_add_self : (1 : ℝ≥0∞) ≤ u + 1)]
      · rw [min_eq_right huv, min_eq_left hvw,
          min_eq_right (le_self_add : (1 : ℝ≥0∞) ≤ 1 + w),
          min_eq_right (huv.trans (by rw [← add_assoc]; exact le_self_add))]
      · rw [min_eq_right huv, min_eq_right hvw,
          min_eq_right (le_self_add : (1 : ℝ≥0∞) ≤ 1 + w),
          min_eq_right (le_add_self : (1 : ℝ≥0∞) ≤ u + 1)]
    · rw [ordinalTruncAddMax_of_le_one hu hv, ordinalTruncAddMax_of_one_lt_right hw,
        ordinalTruncAddMax_of_one_lt_right hw,
        ordinalTruncAddMax_of_one_lt_right (lt_max_of_lt_right hw),
        max_eq_right ((min_le_right _ _).trans hw.le), max_eq_right (hv.trans hw.le),
        max_eq_right (hu.trans hw.le)]
    · rw [ordinalTruncAddMax_of_one_lt_right hv, ordinalTruncAddMax_of_one_lt_left hv,
        max_eq_right (hu.trans hv.le), max_eq_left (hw.trans hv.le),
        ordinalTruncAddMax_of_one_lt_left hv, ordinalTruncAddMax_of_one_lt_right hv,
        max_eq_left (hw.trans hv.le), max_eq_right (hu.trans hv.le)]
    · rw [ordinalTruncAddMax_of_one_lt_right hv, ordinalTruncAddMax_of_one_lt_left hv,
        ordinalTruncAddMax_of_one_lt_left (lt_max_of_lt_right hv),
        ordinalTruncAddMax_of_one_lt_right (lt_max_of_lt_left hv), max_assoc]
    · rw [ordinalTruncAddMax_of_one_lt_left hu, ordinalTruncAddMax_of_le_one hv hw,
        ordinalTruncAddMax_of_one_lt_left (lt_max_of_lt_left hu),
        ordinalTruncAddMax_of_one_lt_left hu,
        max_eq_left (hv.trans hu.le), max_eq_left (hw.trans hu.le),
        max_eq_left ((min_le_right _ _).trans hu.le)]
    · rw [ordinalTruncAddMax_of_one_lt_left hu, ordinalTruncAddMax_of_one_lt_right hw,
        ordinalTruncAddMax_of_one_lt_right hw, ordinalTruncAddMax_of_one_lt_left hu, max_assoc]
    · rw [ordinalTruncAddMax_of_one_lt_left hu, ordinalTruncAddMax_of_one_lt_left hv,
        ordinalTruncAddMax_of_one_lt_left (lt_max_of_lt_left hu),
        ordinalTruncAddMax_of_one_lt_left hu, max_assoc]
    · rw [ordinalTruncAddMax_of_one_lt_left hu, ordinalTruncAddMax_of_one_lt_left hv,
        ordinalTruncAddMax_of_one_lt_left (lt_max_of_lt_left hu),
        ordinalTruncAddMax_of_one_lt_left hu, max_assoc]
  · intro u u' v v' hu hv
    rcases le_or_gt (max u v) 1 with huv | huv
    · have hu1 : u ≤ 1 := (le_max_left _ _).trans huv
      have hv1 : v ≤ 1 := (le_max_right _ _).trans huv
      rw [ordinalTruncAddMax_of_le_one hu1 hv1]
      rcases le_or_gt (max u' v') 1 with huv' | huv'
      · rw [ordinalTruncAddMax_of_le_one ((le_max_left _ _).trans huv')
          ((le_max_right _ _).trans huv')]
        exact min_le_min (add_le_add hu hv) le_rfl
      · rw [ordinalTruncAddMax_of_one_le_max huv'.le]
        exact (min_le_right _ _).trans huv'.le
    · have huv' : 1 < max u' v' := huv.trans_le (max_le_max hu hv)
      rw [ordinalTruncAddMax_of_one_le_max huv.le, ordinalTruncAddMax_of_one_le_max huv'.le]
      exact max_le_max hu hv
  · intro u
    rcases le_or_gt u 1 with hu | hu
    · rw [ordinalTruncAddMax_of_le_one zero_le_one hu, zero_add, min_eq_left hu]
    · rw [ordinalTruncAddMax_of_one_lt_right hu, max_eq_right zero_le]

/-- `ordinalTruncAddMax` is jointly continuous on `ℝ≥0∞ × ℝ≥0∞`. -/
@[continuity, fun_prop]
theorem continuous_ordinalTruncAddMax : Continuous (Function.uncurry ordinalTruncAddMax) := by
  let S₁ : Set (ℝ≥0∞ × ℝ≥0∞) := {p | max p.1 p.2 ≤ 1}
  let S₂ : Set (ℝ≥0∞ × ℝ≥0∞) := {p | 1 ≤ max p.1 p.2}
  have hmax_cont : Continuous (fun p : ℝ≥0∞ × ℝ≥0∞ ↦ max p.1 p.2) :=
    continuous_fst.max continuous_snd
  have hS₁_closed : IsClosed S₁ := isClosed_le hmax_cont continuous_const
  have hS₂_closed : IsClosed S₂ := isClosed_le continuous_const hmax_cont
  have hcover : S₁ ∪ S₂ = Set.univ := Set.ext fun p ↦
    ⟨fun _ ↦ trivial, fun _ ↦ le_total (max p.1 p.2) 1⟩
  have hcont₁ : ContinuousOn (Function.uncurry ordinalTruncAddMax) S₁ := by
    have hbase : Continuous (fun p : ℝ≥0∞ × ℝ≥0∞ ↦ min (p.1 + p.2) 1) :=
      (continuous_fst.add continuous_snd).min continuous_const
    refine hbase.continuousOn.congr fun p hp ↦ ?_
    exact ordinalTruncAddMax_of_le_one ((le_max_left _ _).trans hp) ((le_max_right _ _).trans hp)
  have hcont₂ : ContinuousOn (Function.uncurry ordinalTruncAddMax) S₂ := by
    refine hmax_cont.continuousOn.congr fun p hp ↦ ?_
    exact ordinalTruncAddMax_of_one_le_max hp
  rw [← continuousOn_univ, ← hcover]
  exact hcont₁.union_of_isClosed hcont₂ hS₁_closed hS₂_closed

/-- `ordinalTruncAddMax` is not Archimedean because `1 ∈ (0, ⊤)` is a nontrivial idempotent. -/
theorem not_isArchimedeanTConorm_ordinalTruncAddMax :
    ¬ IsArchimedeanTConorm ordinalTruncAddMax := by
  intro hArch
  have hno := (isArchimedeanTConorm_iff_forall_not_isIdempotentElem
    isTConorm_ordinalTruncAddMax continuous_ordinalTruncAddMax).mp hArch
  refine hno 1 zero_lt_one ENNReal.one_lt_top ?_
  rw [isIdempotentElem_iff, ordinalTruncAddMax_of_le_one le_rfl le_rfl,
    min_eq_right (le_self_add : (1 : ℝ≥0∞) ≤ 1 + 1)]

private lemma half_lt_three_quarters_enn : (1 : ℝ≥0∞) / 2 < (3 : ℝ≥0∞) / 4 := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

private lemma three_quarters_le_one_enn : (3 : ℝ≥0∞) / 4 ≤ 1 := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- `ordinalTruncAddMax` fails condition `(LCS)` on `[0, 1]²`. -/
theorem not_satisfiesLCS_ordinalTruncAddMax : ¬ SatisfiesLCS ordinalTruncAddMax := by
  intro hLCS
  have hhalf_lt := half_lt_three_quarters_enn
  have htq_le := three_quarters_le_one_enn
  have hhalf_le : (1 : ℝ≥0∞) / 2 ≤ 1 := hhalf_lt.le.trans htq_le
  have hsum_half : (1 : ℝ≥0∞) / 2 + 1 / 2 = 1 := ENNReal.add_halves 1
  have h1 : ordinalTruncAddMax (1 / 2) (1 / 2) = 1 := by
    rw [ordinalTruncAddMax_of_le_one hhalf_le hhalf_le, hsum_half, min_self]
  have h2 : ordinalTruncAddMax (3 / 4) (3 / 4) = 1 := by
    rw [ordinalTruncAddMax_of_le_one htq_le htq_le,
      min_eq_right (hsum_half.symm.le.trans (add_le_add hhalf_lt.le hhalf_lt.le))]
  have hbad := satisfiesLCS_iff.mp hLCS hhalf_lt hhalf_lt (h2.symm ▸ ENNReal.one_lt_top)
  rw [h1, h2] at hbad
  exact hbad.false

/-- `tauOp ⇑TNorm.godel ordinalTruncAddMax` is not a raw triangle function on `Δ⁺` (its output
on `(step (1 / 2), step (1 / 2))` vanishes on `[0, 1)` and equals `1` at `1`, failing
left-continuity). -/
theorem not_isRawTriangleFunction_tauOp_godel_ordinalTruncAddMax :
    ¬ IsRawTriangleFunction (tauOp ⇑TNorm.godel ordinalTruncAddMax) := by
  intro hRaw
  have hMaps := hRaw.mapsIntoDistanceDistribution
  set s : ℝ≥0∞ := (1 : ℝ≥0∞) / 2
  have hs_sum : s + s = 1 := ENNReal.add_halves 1
  have htq_gt : s < (3 : ℝ≥0∞) / 4 := half_lt_three_quarters_enn
  have htq_le : (3 : ℝ≥0∞) / 4 ≤ 1 := three_quarters_le_one_enn
  have hval_one : tauOp ⇑TNorm.godel ordinalTruncAddMax (step s) (step s) 1 = 1 := by
    refine le_antisymm unitInterval.le_one' ?_
    have hL : ordinalTruncAddMax (3 / 4) (3 / 4) = 1 := by
      rw [ordinalTruncAddMax_of_le_one htq_le htq_le,
        min_eq_right (hs_sum.symm.le.trans (add_le_add htq_gt.le htq_gt.le))]
    have hev : (1 : I) = TNorm.godel (step s (3 / 4)) (step s (3 / 4)) := by
      rw [step_apply_of_lt htq_gt, TNorm.godel_apply, min_self]
    exact hev.le.trans (le_tauOp hL)
  have hval_lt : ∀ z : ℝ≥0∞, z < 1 →
      tauOp ⇑TNorm.godel ordinalTruncAddMax (step s) (step s) z = 0 := by
    intro z hz
    refine le_antisymm (tauOp_le fun u v huv ↦ ?_) unitInterval.nonneg'
    have hL_lt : ordinalTruncAddMax u v < 1 := huv.symm ▸ hz
    have hu_lt : u < 1 := (isTConorm_ordinalTruncAddMax.le_left u v).trans_lt hL_lt
    have hv_lt : v < 1 := (isTConorm_ordinalTruncAddMax.le_right u v).trans_lt hL_lt
    have huv_add : u + v < 1 := by
      rw [ordinalTruncAddMax_of_le_one hu_lt.le hv_lt.le] at hL_lt
      exact (min_lt_iff.mp hL_lt).resolve_right (lt_irrefl 1)
    have hnot : ¬ (s < u ∧ s < v) := fun ⟨hsu, hsv⟩ ↦
      huv_add.not_ge (hs_sum.symm.le.trans (add_le_add hsu.le hsv.le))
    rw [not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hus | hvs
    · rw [step_apply_of_le hus (hu_lt.trans ENNReal.one_lt_top), TNorm.godel_apply,
        min_eq_left unitInterval.nonneg']
    · rw [step_apply_of_le hvs (hv_lt.trans ENNReal.one_lt_top), TNorm.godel_apply,
        min_eq_right unitInterval.nonneg']
  have hspec := mapsIntoDistanceDistribution_iff.mp hMaps (step s) (step s)
  have hlc := (continuousWithinAt_Iio_iff_eq_iSup_lt hspec.2.2.1 zero_lt_one
    ENNReal.one_lt_top).mp (hspec.2.2.2 1 zero_lt_one ENNReal.one_lt_top)
  rw [hval_one] at hlc
  have hsup0 : (⨆ (t : ℝ≥0∞) (_ : t < 1),
      tauOp ⇑TNorm.godel ordinalTruncAddMax (step s) (step s) t) = 0 :=
    le_antisymm (iSup₂_le fun t ht ↦ (hval_lt t ht).le) unitInterval.nonneg'
  rw [hsup0] at hlc
  exact one_ne_zero hlc

/-- Counterexample showing that the `(LCS)` hypothesis cannot be dropped from the non-Archimedean
branch of the sufficiency proposition: `ordinalTruncAddMax` is a continuous non-Archimedean
t-conorm and `⇑TNorm.godel` is a left-continuous t-norm, yet `tauOp ⇑TNorm.godel
ordinalTruncAddMax` is not a raw triangle function on `Δ⁺`. -/
theorem erratum_suff_proo_missing_lcs :
    IsTConorm ordinalTruncAddMax ∧
      Continuous (Function.uncurry ordinalTruncAddMax) ∧
      IsTNorm ⇑TNorm.godel ∧
      (¬ IsArchimedeanTConorm ordinalTruncAddMax ∧ IsLeftContinuousOp ⇑TNorm.godel) ∧
      ¬ IsRawTriangleFunction (tauOp ⇑TNorm.godel ordinalTruncAddMax) :=
  ⟨isTConorm_ordinalTruncAddMax,
    continuous_ordinalTruncAddMax,
    TNorm.godel.isTNorm,
    ⟨not_isArchimedeanTConorm_ordinalTruncAddMax,
      TNorm.godel.isTNorm.toIsTNormPreOp.isLeftContinuousOp_of_continuous TNorm.continuous_godel⟩,
    not_isRawTriangleFunction_tauOp_godel_ordinalTruncAddMax⟩

end Papers.arxiv_2510_26439

end
end
