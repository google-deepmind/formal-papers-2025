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

public import PaperLib.Probability.ProbabilisticMetric.TriangleConvolution

/-!
# Necessity of Conditions for $\tau_{T, L}$ to Be a Triangle Function (`arXiv:2510.26439v2`)

This module formalizes the necessity direction of the main characterization theorem from
Hongliang Lai, Mengyu Luo, and Jie Zhang, *"When is the operation $\tau_{_{T,L}}$ a triangle
function on $\Delta^+$?"* (`arXiv:2510.26439v2`, Section 3): whenever $T \in \mathcal{T}$
(`IsTNormPreOp T`), $L \in \mathcal{L}$ (`IsTConormPreOp L`), and the supremum convolution
$\tau_{T, L}$ (`tauOp T L`) defines a triangle function on $\Delta^+$ (`IsRawTriangleFunction`),
necessarily:
1. $L$ is a continuous triangular conorm satisfying condition `(LCS)`;
2. $T$ is a triangular norm on $[0, 1]$;
3. $T$ is weakly left-continuous, and left-continuous whenever $L$ admits a nontrivial interior
   idempotent $z_0 \in (0, \infty)$ (which holds whenever $L$ is non-Archimedean).

## Main declarations

* `Papers.arxiv_2510_26439.satisfiesLCS_of_isRawTriangleFunction_tauOp`: necessity of `(LCS)`
  for `L`.
* `Papers.arxiv_2510_26439.tauOp_step_step_of_isRawTriangleFunction`: unit-step monoid identity
  $\tau_{T, L}(\varepsilon_u, \varepsilon_v) = \varepsilon_{L(u, v)}$ for all
  $u, v \in [0, \infty]$.
* `Papers.arxiv_2510_26439.isTConorm_of_isRawTriangleFunction_tauOp`,
  `Papers.arxiv_2510_26439.continuous_of_isRawTriangleFunction_tauOp`,
  `Papers.arxiv_2510_26439.necessity_part_a`: necessity that `L` is a continuous t-conorm
  satisfying `(LCS)`.
* `Papers.arxiv_2510_26439.tauOp_constInterior_of_isRawTriangleFunction`,
  `Papers.arxiv_2510_26439.isTNorm_of_isRawTriangleFunction_tauOp`: necessity that `T` is a
  t-norm via the interior-constant embedding $p \mapsto V_p$.
* `Papers.arxiv_2510_26439.isWeaklyLeftContinuousOp_of_isRawTriangleFunction_tauOp`: necessity
  of weak left-continuity of `T` via piecewise-linear ramp distributions.
* `Papers.arxiv_2510_26439.isLeftContinuousOp_of_isRawTriangleFunction_tauOp_of_exists_idempotent`
  (necessity of left-continuity of `T` when `L` admits a nontrivial interior idempotent).
* `Papers.arxiv_2510_26439.necessity_of_isRawTriangleFunction_tauOp`: bundled necessity theorem
  combining parts (a), (b), and (c).

## Source correspondence

* Lemma 3.3 (`main.tex`, lines 803–811): strictly generalized by
  `ProbabilityTheory.tauOp_eq_iSup_lt_of_isRawTriangleFunction`, which requires only that
  `tauOp T L` defines a raw triangle function (without `IsTNormPreOp` or `IsTConormPreOp`).
* Theorem 3.1, necessity part (a) (`main.tex`, lines 815–876):
  `Papers.arxiv_2510_26439.satisfiesLCS_of_isRawTriangleFunction_tauOp`,
  `Papers.arxiv_2510_26439.tauOp_step_step_of_isRawTriangleFunction`,
  `Papers.arxiv_2510_26439.isTConorm_of_isRawTriangleFunction_tauOp`,
  `Papers.arxiv_2510_26439.continuous_of_isRawTriangleFunction_tauOp`,
  `Papers.arxiv_2510_26439.necessity_part_a`.
* Theorem 3.1, necessity part (b) (`main.tex`, lines 896–915):
  `Papers.arxiv_2510_26439.tauOp_constInterior_of_isRawTriangleFunction`,
  `Papers.arxiv_2510_26439.isTNorm_of_isRawTriangleFunction_tauOp`.
* Theorem 3.1, necessity part (c) (`main.tex`, lines 938–991):
  `Papers.arxiv_2510_26439.isWeaklyLeftContinuousOp_of_isRawTriangleFunction_tauOp` and
  `isLeftContinuousOp_of_isRawTriangleFunction_tauOp_of_exists_idempotent`.

## Formalization Notes

None.
-/

public section

open Set ProbabilityTheory ProbabilityTheory.DistanceDistributionFun
open scoped ENNReal unitInterval

namespace Papers.arxiv_2510_26439

/-! ### Part (a): Necessity that `L` is a continuous t-conorm satisfying `(LCS)` -/

private lemma tauOp_step_step_eq_zero_of_le {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    (hτ : IsRawTriangleFunction (tauOp T L)) {u v x : ℝ≥0∞}
    (hu : u < ⊤) (hv : v < ⊤) (hx0 : 0 < x) (hxtop : x < ⊤) (hxle : x ≤ L u v) :
    tauOp T L (step u) (step v) x = 0 := by
  rw [tauOp_eq_iSup_lt_of_isRawTriangleFunction hτ (step u) (step v) hx0 hxtop]
  refine le_antisymm (iSup_le fun r ↦ iSup_le fun s ↦ iSup_le fun hrs ↦ ?_) unitInterval.nonneg'
  have hlt : L r s < L u v := hrs.trans_le hxle
  have hnot : ¬ (u ≤ r ∧ v ≤ s) := fun ⟨hur, hvs⟩ ↦ hlt.not_ge (hL.mono hur hvs)
  rw [not_and_or, not_le, not_le] at hnot
  rcases hnot with hru | hsv
  · rw [step_apply_of_le hru.le (hru.trans hu), hT.zero_mul]
  · rw [step_apply_of_le hsv.le (hsv.trans hv), hT.mul_zero]

/-- Necessity of condition `(LCS)` for `L` when `tauOp T L` is a raw triangle function for
`T ∈ 𝒯` and `L ∈ ℒ`. -/
theorem satisfiesLCS_of_isRawTriangleFunction_tauOp {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    (hτ : IsRawTriangleFunction (tauOp T L)) : SatisfiesLCS L := by
  rw [satisfiesLCS_iff]
  intro u u' v v' hu hv hfin
  set x : ℝ≥0∞ := L u v
  set x' : ℝ≥0∞ := L u' v'
  have hutop : u < ⊤ := lt_of_lt_of_le hu le_top
  have hvtop : v < ⊤ := lt_of_lt_of_le hv le_top
  have hmaps :=
    mapsIntoDistanceDistribution_iff.mp hτ.mapsIntoDistanceDistribution (step u) (step v)
  have hmono_fn : Monotone (tauOp T L (step u) (step v)) := hmaps.2.2.1
  have h0_val : tauOp T L (step u) (step v) 0 = 0 := hmaps.1
  have hx'_one : tauOp T L (step u) (step v) x' = 1 := by
    refine le_antisymm unitInterval.le_one' ?_
    have hev : (1 : I) = T (step u u') (step v v') := by
      rw [step_apply_of_lt hu, step_apply_of_lt hv, hT.mul_one]
    exact hev.le.trans (le_tauOp rfl)
  have hx'_pos : 0 < x' := by
    by_contra hx'0
    have h0 : x' = 0 := le_antisymm (not_lt.mp hx'0) bot_le
    rw [h0, h0_val] at hx'_one
    exact zero_ne_one hx'_one
  by_cases hx0 : x = 0
  · rwa [hx0]
  · have hx_pos : 0 < x := pos_iff_ne_zero.mpr hx0
    have hx_top : x < ⊤ := (hL.mono hu.le hv.le).trans_lt hfin
    have hx_zero : tauOp T L (step u) (step v) x = 0 :=
      tauOp_step_step_eq_zero_of_le hT hL hτ hutop hvtop hx_pos hx_top le_rfl
    by_contra hnot
    have hx'le : x' ≤ x := not_lt.mp hnot
    have h10 : (1 : I) ≤ 0 :=
      hx'_one.symm.le.trans ((hmono_fn hx'le).trans_eq hx_zero)
    exact one_ne_zero (le_antisymm h10 unitInterval.nonneg')

private lemma tauOp_step_step_of_lt_top {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    (hτ : IsRawTriangleFunction (tauOp T L)) {u v : ℝ≥0∞}
    (hu : u < ⊤) (hv : v < ⊤) (x : ℝ≥0∞) :
    tauOp T L (step u) (step v) x = step (L u v) x := by
  have hmaps :=
    mapsIntoDistanceDistribution_iff.mp hτ.mapsIntoDistanceDistribution (step u) (step v)
  by_cases hx0 : x = 0
  · subst hx0; rw [hmaps.1, (step _).map_zero]
  by_cases hxtop : x = ⊤
  · subst hxtop; rw [hmaps.2.1, (step _).map_top]
  have hx0' : 0 < x := pos_iff_ne_zero.mpr hx0
  have hxtop' : x < ⊤ := lt_top_iff_ne_top.mpr hxtop
  by_cases hle : x ≤ L u v
  · rw [step_apply_of_le hle hxtop']
    exact tauOp_step_step_eq_zero_of_le hT hL hτ hu hv hx0' hxtop' hle
  · have hlt : L u v < x := lt_of_not_ge hle
    rw [step_apply_of_lt hlt]
    refine le_antisymm unitInterval.le_one' ?_
    have hne0top : ∀ t : ℝ≥0∞, (u + t, v + t) ≠ (0, ⊤) := by
      intro t ht
      have hvt : v + t = ⊤ := congrArg Prod.snd ht
      have hut : u + t = 0 := congrArg Prod.fst ht
      rcases ENNReal.add_eq_top.mp hvt with h | h
      · exact hv.ne h
      · rw [h, add_top] at hut; exact ENNReal.top_ne_zero hut
    have hnetop0 : ∀ t : ℝ≥0∞, (u + t, v + t) ≠ (⊤, 0) := by
      intro t ht
      have hut : u + t = ⊤ := congrArg Prod.fst ht
      have hvt : v + t = 0 := congrArg Prod.snd ht
      rcases ENNReal.add_eq_top.mp hut with h | h
      · exact hu.ne h
      · rw [h, add_top] at hvt; exact ENNReal.top_ne_zero hvt
    have hcont : ContinuousOn (fun t : ℝ≥0∞ ↦ L (u + t) (v + t)) (Icc 0 ⊤) := fun t _ ↦
      ((hL.continuousAt (hne0top t) (hnetop0 t)).comp
        (f := fun s : ℝ≥0∞ ↦ (u + s, v + s))
        ((continuousAt_const.add continuousAt_id).prodMk
          (continuousAt_const.add continuousAt_id))).continuousWithinAt
    have hx_mem : x ∈ Icc (L (u + 0) (v + 0)) (L (u + ⊤) (v + ⊤)) := by
      simp only [add_zero, add_top, hL.top_top]; exact ⟨hlt.le, le_top⟩
    obtain ⟨t, _, ht_eq⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0∞) ≤ ⊤) hcont hx_mem
    have ht0 : t ≠ 0 := fun h0 ↦ by
      dsimp only at ht_eq; rw [h0, add_zero, add_zero] at ht_eq; exact hlt.ne ht_eq
    have heval : (1 : I) = T (step u (u + t)) (step v (v + t)) := by
      rw [step_apply_of_lt (ENNReal.lt_add_right hu.ne ht0),
        step_apply_of_lt (ENNReal.lt_add_right hv.ne ht0), hT.mul_one]
    exact heval.le.trans (le_tauOp ht_eq)

private lemma zero_left_of_isRawTriangleFunction_tauOp {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    (hτ : IsRawTriangleFunction (tauOp T L)) (v : ℝ≥0∞) : L 0 v = v := by
  have hfin : ∀ w : ℝ≥0∞, w < ⊤ → L 0 w = w := fun w hw ↦ by
    have hlt := tauOp_step_step_of_lt_top hT hL hτ ENNReal.zero_lt_top hw
    obtain ⟨τ, hτ_tri, hτ_eq⟩ := hτ
    refine step_injective ?_
    ext x
    rw [← hlt x, ← hτ_eq, hτ_tri.step_zero_op (step w)]
  by_cases hv : v = ⊤
  · subst hv
    by_contra hne
    obtain ⟨w, hlw, hwtop⟩ := exists_between (lt_top_iff_ne_top.mpr hne)
    have hle : w ≤ L 0 ⊤ := (hfin w hwtop).symm.le.trans (hL.mono_right 0 le_top)
    exact hlw.not_ge hle
  · exact hfin v (lt_top_iff_ne_top.mpr hv)

private lemma zero_right_of_isRawTriangleFunction_tauOp {T : I → I → I}
    {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    (hτ : IsRawTriangleFunction (tauOp T L)) (u : ℝ≥0∞) : L u 0 = u := by
  have hfin : ∀ w : ℝ≥0∞, w < ⊤ → L w 0 = w := fun w hw ↦ by
    have hlt := tauOp_step_step_of_lt_top hT hL hτ hw ENNReal.zero_lt_top
    obtain ⟨τ, hτ_tri, hτ_eq⟩ := hτ
    refine step_injective ?_
    ext x
    rw [← hlt x, ← hτ_eq, hτ_tri.op_step_zero (step w)]
  by_cases hu : u = ⊤
  · subst hu
    by_contra hne
    obtain ⟨w, hlw, hwtop⟩ := exists_between (lt_top_iff_ne_top.mpr hne)
    have hle : w ≤ L ⊤ 0 := (hfin w hwtop).symm.le.trans (hL.mono_left le_top 0)
    exact hlw.not_ge hle
  · exact hfin u (lt_top_iff_ne_top.mpr hu)

private lemma top_right_of_isRawTriangleFunction_tauOp {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    (hτ : IsRawTriangleFunction (tauOp T L)) (u : ℝ≥0∞) : L u ⊤ = ⊤ :=
  top_unique ((zero_left_of_isRawTriangleFunction_tauOp hT hL hτ ⊤).symm.le.trans
    (hL.mono_left bot_le ⊤))

private lemma top_left_of_isRawTriangleFunction_tauOp {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    (hτ : IsRawTriangleFunction (tauOp T L)) (v : ℝ≥0∞) : L ⊤ v = ⊤ :=
  top_unique ((zero_right_of_isRawTriangleFunction_tauOp hT hL hτ ⊤).symm.le.trans
    (hL.mono_right ⊤ bot_le))

/-- The unit-step map `r ↦ step r` turns `tauOp T L` into `L` everywhere on `[0, ∞]`, whenever
`T ∈ 𝒯`, `L ∈ ℒ`, and `tauOp T L` is a raw triangle function. -/
theorem tauOp_step_step_of_isRawTriangleFunction {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    (hτ : IsRawTriangleFunction (tauOp T L)) (u v x : ℝ≥0∞) :
    tauOp T L (step u) (step v) x = step (L u v) x := by
  by_cases hu : u = ⊤
  · subst hu
    rw [top_left_of_isRawTriangleFunction_tauOp hT hL hτ v]
    by_cases hx : x = ⊤
    · subst hx; rw [tauOp_top hT hL, (step ⊤).map_top]
    · have hxtop : x < ⊤ := lt_top_iff_ne_top.mpr hx
      rw [step_top_apply hxtop]
      refine le_antisymm (tauOp_le fun r s hrs ↦ ?_) unitInterval.nonneg'
      have hrtop : r < ⊤ :=
        ((zero_right_of_isRawTriangleFunction_tauOp hT hL hτ r).symm.le.trans
          (hL.mono_right r bot_le)).trans_lt (hrs.symm ▸ hxtop)
      rw [step_top_apply hrtop, hT.zero_mul]
  by_cases hv : v = ⊤
  · subst hv
    rw [top_right_of_isRawTriangleFunction_tauOp hT hL hτ u]
    by_cases hx : x = ⊤
    · subst hx; rw [tauOp_top hT hL, (step ⊤).map_top]
    · have hxtop : x < ⊤ := lt_top_iff_ne_top.mpr hx
      rw [step_top_apply hxtop]
      refine le_antisymm (tauOp_le fun r s hrs ↦ ?_) unitInterval.nonneg'
      have hstop : s < ⊤ :=
        ((zero_left_of_isRawTriangleFunction_tauOp hT hL hτ s).symm.le.trans
          (hL.mono_left bot_le s)).trans_lt (hrs.symm ▸ hxtop)
      rw [step_top_apply hstop, hT.mul_zero]
  exact tauOp_step_step_of_lt_top hT hL hτ
    (lt_top_iff_ne_top.mpr hu) (lt_top_iff_ne_top.mpr hv) x

/-- Necessity that `L` is a t-conorm on `[0, ∞]` when `tauOp T L` is a raw triangle function
for `T ∈ 𝒯` and `L ∈ ℒ`. -/
theorem isTConorm_of_isRawTriangleFunction_tauOp {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    (hτ : IsRawTriangleFunction (tauOp T L)) : IsTConorm L := by
  have hstep := tauOp_step_step_of_isRawTriangleFunction hT hL hτ
  have h0l := zero_left_of_isRawTriangleFunction_tauOp hT hL hτ
  obtain ⟨τ, hτ_tri, hτ_eq⟩ := hτ
  have hτ_step : ∀ a b : ℝ≥0∞, τ (step a) (step b) = step (L a b) := fun a b ↦ by
    apply DistanceDistributionFun.ext; intro x
    rw [hτ_eq, hstep a b x]
  rw [isTConorm_iff]
  refine ⟨fun u v w ↦ step_injective ?_, fun u v ↦ step_injective ?_,
    fun _ _ _ _ hu hv ↦ hL.mono hu hv, h0l⟩
  · calc
      step (L (L u v) w) = τ (step (L u v)) (step w) := (hτ_step (L u v) w).symm
      _ = τ (τ (step u) (step v)) (step w) := by rw [hτ_step u v]
      _ = τ (step u) (τ (step v) (step w)) := hτ_tri.assoc _ _ _
      _ = τ (step u) (step (L v w)) := by rw [hτ_step v w]
      _ = step (L u (L v w)) := hτ_step u (L v w)
  · calc
      step (L u v) = τ (step u) (step v) := (hτ_step u v).symm
      _ = τ (step v) (step u) := hτ_tri.comm _ _
      _ = step (L v u) := hτ_step v u

/-- Necessity that `L` is jointly continuous on `[0, ∞]^2` when `tauOp T L` is a raw triangle
function for `T ∈ 𝒯` and `L ∈ ℒ`. -/
theorem continuous_of_isRawTriangleFunction_tauOp {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    (hτ : IsRawTriangleFunction (tauOp T L)) : Continuous (Function.uncurry L) :=
  continuous_of_isTConormPreOp_zero_id hL
    (zero_left_of_isRawTriangleFunction_tauOp hT hL hτ)
    (zero_right_of_isRawTriangleFunction_tauOp hT hL hτ)

/-- Necessity part (a): if `T ∈ 𝒯`, `L ∈ ℒ`, and `tauOp T L` is a raw triangle function, then
`L` is a continuous t-conorm satisfying condition `(LCS)`. -/
theorem necessity_part_a {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    (hτ : IsRawTriangleFunction (tauOp T L)) :
    IsTConorm L ∧ Continuous (Function.uncurry L) ∧ SatisfiesLCS L :=
  ⟨isTConorm_of_isRawTriangleFunction_tauOp hT hL hτ,
    continuous_of_isRawTriangleFunction_tauOp hT hL hτ,
    satisfiesLCS_of_isRawTriangleFunction_tauOp hT hL hτ⟩

/-! ### Part (b): Necessity that `T` is a t-norm on `[0, 1]` -/

/-- The interior-constant embedding `p ↦ constInterior p` turns `tauOp T L` into `T` whenever
`T ∈ 𝒯`, `L ∈ ℒ`, and `tauOp T L` is a raw triangle function. -/
theorem tauOp_constInterior_of_isRawTriangleFunction {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    (hτ : IsRawTriangleFunction (tauOp T L)) (p q : I) (x : ℝ≥0∞) :
    tauOp T L (constInterior p) (constInterior q) x = constInterior (T p q) x :=
  tauOp_constInterior hT
    (isTConorm_of_isRawTriangleFunction_tauOp hT hL hτ)
    (continuous_of_isRawTriangleFunction_tauOp hT hL hτ) p q x

/-- Necessity part (b): if `T ∈ 𝒯`, `L ∈ ℒ`, and `tauOp T L` is a raw triangle function, then
`T` is a t-norm on `[0, 1]`. -/
theorem isTNorm_of_isRawTriangleFunction_tauOp {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    (hτ : IsRawTriangleFunction (tauOp T L)) : IsTNorm T := by
  have hconst_eq := tauOp_constInterior_of_isRawTriangleFunction hT hL hτ
  obtain ⟨τ, hτ_tri, hτ_eq⟩ := hτ
  have hτ_const : ∀ p q : I, τ (constInterior p) (constInterior q) = constInterior (T p q) := by
    intro p q; apply DistanceDistributionFun.ext; intro x
    rw [hτ_eq, hconst_eq]
  refine IsTNorm.of_isTNormPreOp hT (fun p q ↦ constInterior_injective ?_)
    (fun p q r ↦ constInterior_injective ?_)
  · calc
      constInterior (T p q) = τ (constInterior p) (constInterior q) := (hτ_const p q).symm
      _ = τ (constInterior q) (constInterior p) := hτ_tri.comm _ _
      _ = constInterior (T q p) := hτ_const q p
  · calc
      constInterior (T (T p q) r) = τ (constInterior (T p q)) (constInterior r) :=
        (hτ_const (T p q) r).symm
      _ = τ (τ (constInterior p) (constInterior q)) (constInterior r) := by rw [hτ_const p q]
      _ = τ (constInterior p) (τ (constInterior q) (constInterior r)) := hτ_tri.assoc _ _ _
      _ = τ (constInterior p) (constInterior (T q r)) := by rw [hτ_const q r]
      _ = constInterior (T p (T q r)) := hτ_const p (T q r)

/-! ### Part (c): Necessity of weak left-continuity (and left-continuity for non-Archimedean `L`) -/

private lemma ramp_tauOp_eq_iSup_lt {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hLc : IsTConorm L)
    (hτ : IsRawTriangleFunction (tauOp T L)) {a z₀ : ℝ≥0∞}
    (ha0 : 0 < a) (hat : a < ⊤) (hz0 : 0 < z₀) (hzt : z₀ < ⊤) (hLaa : L a a = z₀)
    (x₀ y₀ : I) :
    T x₀ y₀ =
      ⨆ (u : ℝ≥0∞) (v : ℝ≥0∞) (_ : L u v < z₀),
        T (ramp a ha0 hat x₀ u) (ramp a ha0 hat y₀ v) := by
  let f := ramp a ha0 hat x₀
  let g := ramp a ha0 hat y₀
  have h_eq : T x₀ y₀ = tauOp T L f g z₀ := by
    refine le_antisymm ?_ ?_
    · have hev : T x₀ y₀ = T (f a) (g a) := by
        simp only [f, g, ramp_apply_self]
      exact hev.le.trans (le_tauOp hLaa)
    · refine tauOp_le fun u v huv ↦ ?_
      have hutop : u < ⊤ := (hLc.le_left u v).trans_lt (huv.symm ▸ hzt)
      have hvtop : v < ⊤ := (hLc.le_right u v).trans_lt (huv.symm ▸ hzt)
      exact hT.mono (ramp_apply_le_of_lt_top a ha0 hat x₀ hutop)
        (ramp_apply_le_of_lt_top a ha0 hat y₀ hvtop)
  rw [h_eq]
  exact tauOp_eq_iSup_lt_of_isRawTriangleFunction hτ f g hz0 hzt

/-- Necessity part (c), first half: if `T ∈ 𝒯`, `L ∈ ℒ`, and `tauOp T L` is a raw triangle
function, then `T` is weakly left-continuous on `(0, 1]^2`. -/
theorem isWeaklyLeftContinuousOp_of_isRawTriangleFunction_tauOp
    {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    (hτ : IsRawTriangleFunction (tauOp T L)) : IsWeaklyLeftContinuousOp T := by
  have hLc := isTConorm_of_isRawTriangleFunction_tauOp hT hL hτ
  have hcL := continuous_of_isRawTriangleFunction_tauOp hT hL hτ
  have hcont : ContinuousOn (fun t : ℝ≥0∞ ↦ L t t) (Icc 0 ⊤) :=
    (hcL.comp (continuous_id.prodMk continuous_id)).continuousOn
  have h1_mem : (1 : ℝ≥0∞) ∈ Icc (L 0 0) (L ⊤ ⊤) := by
    rw [hLc.zero_left, hLc.top_left]
    exact ⟨zero_le_one, le_top⟩
  obtain ⟨a, _, ha_eq⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0∞) ≤ ⊤) hcont h1_mem
  have ha0 : 0 < a := pos_iff_ne_zero.mpr fun h0 ↦ by
    dsimp only at ha_eq; rw [h0, hLc.zero_left] at ha_eq; exact zero_ne_one ha_eq
  have hat : a < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    dsimp only at ha_eq; rw [htop, hLc.top_left] at ha_eq; exact ENNReal.top_ne_one ha_eq
  rw [hT.isWeaklyLeftContinuousOp_iff_le]
  intro x₀ y₀ hx₀ hy₀
  rw [ramp_tauOp_eq_iSup_lt hT hLc hτ ha0 hat zero_lt_one ENNReal.one_lt_top ha_eq x₀ y₀]
  refine iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun huv ↦ ?_
  have hutop : u < ⊤ := (hLc.le_left u v).trans_lt (huv.trans ENNReal.one_lt_top)
  have hvtop : v < ⊤ := (hLc.le_right u v).trans_lt (huv.trans ENNReal.one_lt_top)
  have hfu_le : ramp a ha0 hat x₀ u ≤ x₀ := ramp_apply_le_of_lt_top a ha0 hat x₀ hutop
  have hgv_le : ramp a ha0 hat y₀ v ≤ y₀ := ramp_apply_le_of_lt_top a ha0 hat y₀ hvtop
  have hnot : ¬ (a ≤ u ∧ a ≤ v) := fun ⟨hau, hav⟩ ↦
    huv.not_ge (ha_eq.symm.le.trans (hLc.mono hau hav))
  rw [not_and_or, not_le, not_le] at hnot
  rcases hnot with hua | hva
  · exact le_iSup₂_of_le (ramp a ha0 hat x₀ u, ramp a ha0 hat y₀ v)
      (Or.inr ⟨ramp_apply_lt_of_lt a ha0 hat hx₀ hua, hgv_le⟩) le_rfl
  · exact le_iSup₂_of_le (ramp a ha0 hat x₀ u, ramp a ha0 hat y₀ v)
      (Or.inl ⟨hfu_le, ramp_apply_lt_of_lt a ha0 hat hy₀ hva⟩) le_rfl

/-- Necessity part (c), second half: if `T ∈ 𝒯`, `L ∈ ℒ`, `tauOp T L` is a raw triangle function,
and `L` admits a nontrivial interior idempotent `z₀ ∈ (0, ∞)` (as occurs whenever `L` is
non-Archimedean), then `T` is left-continuous on `(0, 1]^2`. -/
theorem isLeftContinuousOp_of_isRawTriangleFunction_tauOp_of_exists_idempotent
    {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    (hτ : IsRawTriangleFunction (tauOp T L))
    (hidemp : ∃ z₀ : ℝ≥0∞, 0 < z₀ ∧ z₀ < ⊤ ∧ L z₀ z₀ = z₀) : IsLeftContinuousOp T := by
  obtain ⟨z₀, hz0, hzt, hLz0⟩ := hidemp
  have hLc := isTConorm_of_isRawTriangleFunction_tauOp hT hL hτ
  rw [hT.isLeftContinuousOp_iff_le]
  intro x₀ y₀ hx₀ hy₀
  rw [ramp_tauOp_eq_iSup_lt hT hLc hτ hz0 hzt hz0 hzt hLz0 x₀ y₀]
  refine iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun huv ↦ ?_
  have huz : u < z₀ := (hLc.le_left u v).trans_lt huv
  have hvz : v < z₀ := (hLc.le_right u v).trans_lt huv
  exact le_iSup₂_of_le (ramp z₀ hz0 hzt x₀ u) (ramp_apply_lt_of_lt z₀ hz0 hzt hx₀ huz)
    (le_iSup₂_of_le (ramp z₀ hz0 hzt y₀ v) (ramp_apply_lt_of_lt z₀ hz0 hzt hy₀ hvz) le_rfl)

/-- Bundled necessity theorem: if `T ∈ 𝒯`, `L ∈ ℒ`, and `tauOp T L` is a raw triangle function
on `Δ⁺`, then `L` is a continuous t-conorm satisfying `(LCS)`, `T` is a weakly left-continuous
t-norm, and `T` is left-continuous whenever `L` admits a nontrivial interior idempotent. -/
theorem necessity_of_isRawTriangleFunction_tauOp {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    (hτ : IsRawTriangleFunction (tauOp T L)) :
    (IsTConorm L ∧ Continuous (Function.uncurry L) ∧ SatisfiesLCS L) ∧
      IsTNorm T ∧ IsWeaklyLeftContinuousOp T ∧
      ((∃ z₀ : ℝ≥0∞, 0 < z₀ ∧ z₀ < ⊤ ∧ L z₀ z₀ = z₀) → IsLeftContinuousOp T) :=
  ⟨necessity_part_a hT hL hτ,
    isTNorm_of_isRawTriangleFunction_tauOp hT hL hτ,
    isWeaklyLeftContinuousOp_of_isRawTriangleFunction_tauOp hT hL hτ,
    isLeftContinuousOp_of_isRawTriangleFunction_tauOp_of_exists_idempotent hT hL hτ⟩

end Papers.arxiv_2510_26439

end
