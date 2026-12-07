module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri, Thomas
   Kjær Rasmussen, Otto Anker Nielsen, "Travel Time Reliability in Stochastic Kinematic Flow
   Models", arXiv:2502.17359 (v2), https://arxiv.org/abs/2502.17359v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17359.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Monotonicity of the De-Normalization Residual Travel Time (Lemmas 3.21 and 3.22)

This module formalizes positive proofs of Lemma 3.21 and
Lemma 3.22 from Alexander Hammerl, Ravi Seshadri, Thomas Kjær
Rasmussen, and Otto Anker Nielsen, *Travel Time Reliability in Stochastic Kinematic Wave Models*
(`Reliability_KinematicFlow.tex:749-760`), under the paper's standing assumptions of a concave
fundamental diagram `Q`, aggressive driving (`v''(k) ≤ 0` on `(0, k_crit)`), positive
baseline flow `q_b > 0`, and the physical travel-time lower bound `τ ≥ k'(0) = 1 / v₀`
(`Reliability_KinematicFlow.tex:144`).

All results are proved with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2502_17359

noncomputable section

public section

open Filter Set Topology

/-- Exact algebraic simplification of the de-normalization residual travel-time function `Λ(q, τ)`
in Eq. (10) (`Reliability_KinematicFlow.tex:749`) whenever
`q + q_b ≠ 0`. -/
theorem denormResidual_eq (k k' : ℝ → ℝ) {qb q tau : ℝ} (hne : q + qb ≠ 0) :
    denormResidual k k' qb q tau = (k (q + qb) - k q + q * tau) / (q + qb) := by
  rw [denormResidual_apply, charFluxChangeInv_apply, charFluxChangeInv_apply]
  field_simp [hne]
  ring

/-- Monotonicity of `denormResidual` with respect to the travel time `τ` when `0 ≤ q` and
`0 < q_b`. -/
theorem denormResidual_mono_tau (k k' : ℝ → ℝ) {qb q tau₁ tau₂ : ℝ}
    (hq : 0 ≤ q) (hqb : 0 < qb) (htau : tau₁ ≤ tau₂) :
    denormResidual k k' qb q tau₁ ≤ denormResidual k k' qb q tau₂ := by
  have hpos : 0 < q + qb := by linarith
  rw [denormResidual_eq k k' hpos.ne', denormResidual_eq k k' hpos.ne']
  exact div_le_div_of_nonneg_right (by nlinarith) hpos.le

/-- Aggressive-driving characteristic curvature bound: if `v(k)` has `0 < v(k)`, `v'(k) ≤ 0`,
`v''(k) ≤ 0`, and `Q'(k) = v(k) + k v'(k) > 0` on `(0, k_crit)` with `lim_{k → 0⁺} v(k) = v₀ > 0`,
then `1 / Q'(k) - 1 / v₀ ≤ q * (-Q''(k) / Q'(k)^3)` where `q = k v(k)`. -/
theorem aggressive_driving_char_bound {v v' v'' : ℝ → ℝ} {v₀ kCrit : ℝ}
    (hv₀ : 0 < v₀)
    (hv : ∀ x ∈ Set.Ioo 0 kCrit, HasDerivAt v (v' x) x)
    (hv' : ∀ x ∈ Set.Ioo 0 kCrit, HasDerivAt v' (v'' x) x)
    (hv_pos : ∀ x ∈ Set.Ioo 0 kCrit, 0 < v x)
    (hv'_nonpos : ∀ x ∈ Set.Ioo 0 kCrit, v' x ≤ 0)
    (hv''_nonpos : ∀ x ∈ Set.Ioo 0 kCrit, v'' x ≤ 0)
    (hQ'_pos : ∀ x ∈ Set.Ioo 0 kCrit, 0 < v x + x * v' x)
    (htend : Tendsto v (𝓝[>] 0) (𝓝 v₀))
    {x : ℝ} (hx : x ∈ Set.Ioo 0 kCrit) :
    1 / (v x + x * v' x) - 1 / v₀ ≤
      (x * v x) * (-(2 * v' x + x * v'' x) / (v x + x * v' x) ^ 3) := by
  have hv_anti : AntitoneOn v (Set.Ioo 0 kCrit) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 kCrit) ?_ ?_ ?_
    · exact fun y hy ↦ (hv y hy).continuousAt.continuousWithinAt
    · exact fun y hy ↦ (hv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy0 := interior_subset hy
      rw [(hv y hy0).deriv]
      exact hv'_nonpos y hy0
  have hv'_anti : AntitoneOn v' (Set.Ioo 0 kCrit) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 kCrit) ?_ ?_ ?_
    · exact fun y hy ↦ (hv' y hy).continuousAt.continuousWithinAt
    · exact fun y hy ↦ (hv' y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy0 := interior_subset hy
      rw [(hv' y hy0).deriv]
      exact hv''_nonpos y hy0
  have hvx_le : v x ≤ v₀ := by
    have hle : ∀ᶠ ε in 𝓝[>] 0, v x ≤ v ε := by
      filter_upwards [Ioo_mem_nhdsGT hx.1] with ε hε
      exact hv_anti ⟨hε.1, hε.2.trans hx.2⟩ hx hε.2.le
    exact ge_of_tendsto htend hle
  have hdiff_le : v₀ - v x ≤ -x * v' x := by
    have hbound : ∀ᶠ ε in 𝓝[>] 0, v ε - v x ≤ -(x - ε) * v' x := by
      filter_upwards [Ioo_mem_nhdsGT hx.1] with ε hε
      have hsub : Set.Icc ε x ⊆ Set.Ioo 0 kCrit := fun t ht ↦
        ⟨hε.1.trans_le ht.1, ht.2.trans_lt hx.2⟩
      have hcont : ContinuousOn v (Set.Icc ε x) := fun t ht ↦
        (hv t (hsub ht)).continuousAt.continuousWithinAt
      have hdrv : ∀ t ∈ Set.Ioo ε x, HasDerivAt v (v' t) t := fun t ht ↦
        hv t (hsub ⟨ht.1.le, ht.2.le⟩)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope v v' hε.2 hcont hdrv
      have hc_mem : c ∈ Set.Ioo 0 kCrit := hsub ⟨hc.1.le, hc.2.le⟩
      have hv'c : v' x ≤ v' c := hv'_anti hc_mem hx hc.2.le
      have hxe : 0 < x - ε := sub_pos.mpr hε.2
      have hmul : (x - ε) * v' x ≤ (x - ε) * v' c := mul_le_mul_of_nonneg_left hv'c hxe.le
      rw [hslope, mul_div_cancel₀ _ hxe.ne'] at hmul
      linarith
    have hlim_lhs : Tendsto (fun ε ↦ v ε - v x) (𝓝[>] 0) (𝓝 (v₀ - v x)) :=
      htend.sub_const (v x)
    have hlim_rhs : Tendsto (fun ε ↦ -(x - ε) * v' x) (𝓝[>] 0) (𝓝 (-x * v' x)) := by
      have hct : ContinuousAt (fun ε : ℝ ↦ -(x - ε) * v' x) 0 := by fun_prop
      simpa using hct.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hbound
  have hvx_pos : 0 < v x := hv_pos x hx
  have hv'x : v' x ≤ 0 := hv'_nonpos x hx
  have hv''x : v'' x ≤ 0 := hv''_nonpos x hx
  have hQ'x : 0 < v x + x * v' x := hQ'_pos x hx
  have hQ'_le_vx : v x + x * v' x ≤ v x := by nlinarith [hx.1]
  have hQ'_le_v₀ : v x + x * v' x ≤ v₀ := hQ'_le_vx.trans hvx_le
  have hQ'_sq_le : (v x + x * v' x) ^ 2 ≤ v₀ * v x := by
    have h1 : (v x + x * v' x) * (v x + x * v' x) ≤ v₀ * v x :=
      mul_le_mul hQ'_le_v₀ hQ'_le_vx hQ'x.le hv₀.le
    linarith
  have hv₀_sub : v₀ - (v x + x * v' x) ≤ -2 * x * v' x := by linarith
  have hneg2 : 0 ≤ -2 * x * v' x := by nlinarith [hx.1]
  have hQ''_le : 2 * v' x + x * v'' x ≤ 2 * v' x := by nlinarith [hx.1]
  have hnum_le :
      (v₀ - (v x + x * v' x)) * (v x + x * v' x) ^ 2 ≤
        x * v x * -(2 * v' x + x * v'' x) * v₀ := by
    calc
      (v₀ - (v x + x * v' x)) * (v x + x * v' x) ^ 2
          ≤ (-2 * x * v' x) * (v x + x * v' x) ^ 2 :=
            mul_le_mul_of_nonneg_right hv₀_sub (sq_nonneg _)
      _ ≤ (-2 * x * v' x) * (v₀ * v x) := mul_le_mul_of_nonneg_left hQ'_sq_le hneg2
      _ = x * v x * -(2 * v' x) * v₀ := by ring
      _ ≤ x * v x * -(2 * v' x + x * v'' x) * v₀ := by
            have hxv : 0 ≤ x * v x := mul_nonneg hx.1.le hvx_pos.le
            have h1 : x * v x * -(2 * v' x) ≤ x * v x * -(2 * v' x + x * v'' x) :=
              mul_le_mul_of_nonneg_left (neg_le_neg hQ''_le) hxv
            exact mul_le_mul_of_nonneg_right h1 hv₀.le
  have hden_pos : 0 < v₀ * (v x + x * v' x) ^ 3 := mul_pos hv₀ (pow_pos hQ'x 3)
  have hdiv := div_le_div_of_nonneg_right hnum_le hden_pos.le
  have hlhs :
      1 / (v x + x * v' x) - 1 / v₀ =
        (v₀ - (v x + x * v' x)) * (v x + x * v' x) ^ 2 / (v₀ * (v x + x * v' x) ^ 3) := by
    field_simp [hv₀.ne', hQ'x.ne']
  have hrhs :
      x * v x * (-(2 * v' x + x * v'' x) / (v x + x * v' x) ^ 3) =
        x * v x * -(2 * v' x + x * v'' x) * v₀ / (v₀ * (v x + x * v' x) ^ 3) := by
    field_simp [hv₀.ne', hQ'x.ne']
  rw [hlhs, hrhs]
  exact hdiv

/-- Generic aggressive-driving form of Lemma 3.21: for an
uncongested inverse `k` of `Q(x) = x * v(x)` on `[0, qMax)` with derivative
`k'(q) = 1 / Q'(k(q))` on `(0, qMax)`, `0 < q_b`, and `1 / v₀ ≤ τ`, the residual travel-time
function `q ↦ Λ(q, τ)` is monotone increasing on `[0, qMax - q_b)`. -/
theorem lemma_3_21_lambda_incr_pre_of_aggressive
    {v v' v'' k k' : ℝ → ℝ} {v₀ kCrit qMax qb tau : ℝ}
    (hv₀ : 0 < v₀) (hqb : 0 < qb) (htau : 1 / v₀ ≤ tau)
    (hv : ∀ x ∈ Set.Ioo 0 kCrit, HasDerivAt v (v' x) x)
    (hv' : ∀ x ∈ Set.Ioo 0 kCrit, HasDerivAt v' (v'' x) x)
    (hv_pos : ∀ x ∈ Set.Ioo 0 kCrit, 0 < v x)
    (hv'_nonpos : ∀ x ∈ Set.Ioo 0 kCrit, v' x ≤ 0)
    (hv''_nonpos : ∀ x ∈ Set.Ioo 0 kCrit, v'' x ≤ 0)
    (hQ'_pos : ∀ x ∈ Set.Ioo 0 kCrit, 0 < v x + x * v' x)
    (htend : Tendsto v (𝓝[>] 0) (𝓝 v₀))
    (hk_cont : ContinuousOn k (Set.Ico 0 qMax))
    (hk_mem : ∀ q ∈ Set.Ioo 0 qMax, k q ∈ Set.Ioo 0 kCrit)
    (hk_inv : ∀ q ∈ Set.Ioo 0 qMax, k q * v (k q) = q)
    (hk_deriv : ∀ q ∈ Set.Ioo 0 qMax, HasDerivAt k (k' q) q)
    (hk'_eq : ∀ q ∈ Set.Ioo 0 qMax,
      k' q = 1 / (v (k q) + k q * v' (k q))) :
    MonotoneOn (fun q ↦ denormResidual k k' qb q tau) (Set.Ico 0 (qMax - qb)) := by
  let Q' : ℝ → ℝ := fun x ↦ v x + x * v' x
  let Q'' : ℝ → ℝ := fun x ↦ 2 * v' x + x * v'' x
  let k'' : ℝ → ℝ := fun y ↦ -Q'' (k y) / Q' (k y) ^ 3
  have hQ'_deriv : ∀ x ∈ Set.Ioo 0 kCrit, HasDerivAt Q' (Q'' x) x := by
    intro x hx
    have hmul : HasDerivAt (fun t ↦ t * v' t) (1 * v' x + x * v'' x) x :=
      (hasDerivAt_id x).fun_mul (hv' x hx)
    have hadd := (hv x hx).fun_add hmul
    have hval : v' x + (1 * v' x + x * v'' x) = Q'' x := by
      dsimp only [Q'']
      ring
    rwa [hval] at hadd
  have hk'_deriv : ∀ y ∈ Set.Ioo 0 qMax, HasDerivAt k' (k'' y) y := by
    intro y hy
    have hky := hk_mem y hy
    have hQ'y_ne : Q' (k y) ≠ 0 := ne_of_gt (hQ'_pos (k y) hky)
    have hcomp : HasDerivAt (fun z ↦ Q' (k z)) (Q'' (k y) * k' y) y :=
      (hQ'_deriv (k y) hky).comp y (hk_deriv y hy)
    have hinv : HasDerivAt (fun z ↦ 1 / Q' (k z)) (-(Q'' (k y) * k' y) / Q' (k y) ^ 2) y := by
      simpa only [one_div] using hcomp.fun_inv hQ'y_ne
    have hval : -(Q'' (k y) * k' y) / Q' (k y) ^ 2 = k'' y := by
      rw [hk'_eq y hy]
      dsimp only [Q', k'']
      field_simp [hQ'y_ne]
    rw [hval] at hinv
    have hev : ∀ᶠ z in 𝓝 y, k' z = 1 / Q' (k z) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun z hz ↦ hk'_eq z hz
    exact hinv.congr_of_eventuallyEq hev
  have hk'_mono : MonotoneOn k' (Set.Ioo 0 qMax) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 qMax) ?_ ?_ ?_
    · exact fun y hy ↦ (hk'_deriv y hy).continuousAt.continuousWithinAt
    · exact fun y hy ↦ (hk'_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy0 := interior_subset hy
      rw [(hk'_deriv y hy0).deriv]
      have hky := hk_mem y hy0
      have hQ''_np : Q'' (k y) ≤ 0 := by
        dsimp only [Q'']
        nlinarith [hky.1, hv'_nonpos (k y) hky, hv''_nonpos (k y) hky]
      have hden : 0 < Q' (k y) ^ 3 := pow_pos (hQ'_pos (k y) hky) 3
      exact div_nonneg (neg_nonneg.mpr hQ''_np) hden.le
  have hchar : ∀ y ∈ Set.Ioo 0 qMax, k' y - 1 / v₀ ≤ y * k'' y := by
    intro y hy
    have hbd := aggressive_driving_char_bound hv₀ hv hv' hv_pos hv'_nonpos hv''_nonpos hQ'_pos
      htend (hk_mem y hy)
    rw [← hk'_eq y hy, hk_inv y hy] at hbd
    exact hbd
  have hM_nonneg : ∀ q ∈ Set.Ioo 0 (qMax - qb),
      0 ≤ (q + qb) * (k' (q + qb) - k' q) - (k (q + qb) - k q) + qb * (1 / v₀) := by
    intro q hq
    let M : ℝ → ℝ := fun s ↦ (q + s) * (k' (q + s) - k' q) - (k (q + s) - k q) + s * (1 / v₀)
    have hM_deriv : ∀ s ∈ Set.Icc 0 qb,
        HasDerivAt M ((q + s) * k'' (q + s) - k' q + 1 / v₀) s := by
      intro s hs
      have hqs : q + s ∈ Set.Ioo 0 qMax := ⟨by linarith [hq.1, hs.1], by linarith [hq.2, hs.2]⟩
      have hadd : HasDerivAt (fun t : ℝ ↦ q + t) 1 s := by
        simpa using (hasDerivAt_id s).const_add q
      have hk's : HasDerivAt (fun t ↦ k' (q + t) - k' q) (k'' (q + s)) s := by
        have hc := (hk'_deriv (q + s) hqs).comp s hadd
        simpa using hc.sub_const (k' q)
      have hmul : HasDerivAt (fun t ↦ (q + t) * (k' (q + t) - k' q))
          (1 * (k' (q + s) - k' q) + (q + s) * k'' (q + s)) s :=
        hadd.fun_mul hk's
      have hks : HasDerivAt (fun t ↦ k (q + t) - k q) (k' (q + s)) s := by
        have hc := (hk_deriv (q + s) hqs).comp s hadd
        simpa using hc.sub_const (k q)
      have hlin : HasDerivAt (fun t : ℝ ↦ t * (1 / v₀)) (1 / v₀) s := by
        simpa using (hasDerivAt_id s).mul_const (1 / v₀)
      have htot := (hmul.fun_sub hks).fun_add hlin
      have hval :
          1 * (k' (q + s) - k' q) + (q + s) * k'' (q + s) - k' (q + s) + 1 / v₀ =
            (q + s) * k'' (q + s) - k' q + 1 / v₀ := by ring
      rwa [hval] at htot
    have hM_mono : MonotoneOn M (Set.Icc 0 qb) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 qb) ?_ ?_ ?_
      · exact fun s hs ↦ (hM_deriv s hs).continuousAt.continuousWithinAt
      · exact fun s hs ↦
          (hM_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs0 := interior_subset hs
        rw [(hM_deriv s hs0).deriv]
        have hq0 : q ∈ Set.Ioo 0 qMax := ⟨hq.1, by linarith [hq.2, hqb]⟩
        have hqs : q + s ∈ Set.Ioo 0 qMax := ⟨by linarith [hq.1, hs0.1], by linarith [hq.2, hs0.2]⟩
        have h1 := hchar (q + s) hqs
        have h2 := hk'_mono hq0 hqs (by linarith [hs0.1])
        linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 qb := ⟨le_rfl, hqb.le⟩
    have hqb_mem : qb ∈ Set.Icc 0 qb := ⟨hqb.le, le_rfl⟩
    have hM0 : M 0 = 0 := by simp [M]
    simpa [M, hM0] using hM_mono h0_mem hqb_mem hqb.le
  let g : ℝ → ℝ := fun q ↦ (k (q + qb) - k q + q * tau) / (q + qb)
  have heq : Set.EqOn (fun q ↦ denormResidual k k' qb q tau) g (Set.Ico 0 (qMax - qb)) := by
    intro q hq
    have hpos : q + qb ≠ 0 := by linarith [hq.1, hqb]
    exact denormResidual_eq k k' hpos
  refine MonotoneOn.congr ?_ heq.symm
  refine monotoneOn_of_deriv_nonneg (convex_Ico 0 (qMax - qb)) ?_ ?_ ?_
  · have hsub1 : Set.MapsTo (fun q : ℝ ↦ q + qb) (Set.Ico 0 (qMax - qb)) (Set.Ico 0 qMax) :=
      fun q hq ↦ ⟨by linarith [hq.1, hqb], by linarith [hq.2]⟩
    have hsub2 : Set.Ico 0 (qMax - qb) ⊆ Set.Ico 0 qMax :=
      fun q hq ↦ ⟨hq.1, by linarith [hq.2, hqb]⟩
    have hc1 : ContinuousOn (fun q ↦ k (q + qb)) (Set.Ico 0 (qMax - qb)) :=
      hk_cont.comp (continuousOn_id.add continuousOn_const) hsub1
    have hc2 : ContinuousOn k (Set.Ico 0 (qMax - qb)) := hk_cont.mono hsub2
    have hnum : ContinuousOn (fun q ↦ k (q + qb) - k q + q * tau) (Set.Ico 0 (qMax - qb)) :=
      (hc1.sub hc2).add (continuousOn_id.mul continuousOn_const)
    refine hnum.div (continuousOn_id.add continuousOn_const) fun q hq ↦ ?_
    linarith [hq.1, hqb]
  · intro q hq
    rw [interior_Ico] at hq
    have hq0 : q ∈ Set.Ioo 0 qMax := ⟨hq.1, by linarith [hq.2, hqb]⟩
    have hqb0 : q + qb ∈ Set.Ioo 0 qMax := ⟨by linarith [hq.1, hqb], by linarith [hq.2]⟩
    have hk1 : HasDerivAt (fun y ↦ k (y + qb)) (k' (q + qb)) q := by
      have hc := (hk_deriv (q + qb) hqb0).comp q ((hasDerivAt_id q).add_const qb)
      rw [mul_one] at hc
      exact hc
    have hnum : HasDerivAt (fun y ↦ k (y + qb) - k y + y * tau) (k' (q + qb) - k' q + tau) q := by
      have hlin : HasDerivAt (fun y : ℝ ↦ y * tau) tau q := by
        simpa using (hasDerivAt_id q).mul_const tau
      exact (hk1.fun_sub (hk_deriv q hq0)).fun_add hlin
    have hden : HasDerivAt (fun y : ℝ ↦ y + qb) 1 q := by
      simpa using (hasDerivAt_id q).add_const qb
    have hpos : q + qb ≠ 0 := by linarith [hq.1, hqb]
    exact (hnum.fun_div hden hpos).differentiableAt.differentiableWithinAt
  · intro q hq
    rw [interior_Ico] at hq
    have hq0 : q ∈ Set.Ioo 0 qMax := ⟨hq.1, by linarith [hq.2, hqb]⟩
    have hqb0 : q + qb ∈ Set.Ioo 0 qMax := ⟨by linarith [hq.1, hqb], by linarith [hq.2]⟩
    have hk1 : HasDerivAt (fun y ↦ k (y + qb)) (k' (q + qb)) q := by
      have hc := (hk_deriv (q + qb) hqb0).comp q ((hasDerivAt_id q).add_const qb)
      rw [mul_one] at hc
      exact hc
    have hnum : HasDerivAt (fun y ↦ k (y + qb) - k y + y * tau) (k' (q + qb) - k' q + tau) q := by
      have hlin : HasDerivAt (fun y : ℝ ↦ y * tau) tau q := by
        simpa using (hasDerivAt_id q).mul_const tau
      exact (hk1.fun_sub (hk_deriv q hq0)).fun_add hlin
    have hden : HasDerivAt (fun y : ℝ ↦ y + qb) 1 q := by
      simpa using (hasDerivAt_id q).add_const qb
    have hpos : 0 < q + qb := by linarith [hq.1, hqb]
    have hg := hnum.fun_div hden hpos.ne'
    rw [hg.deriv]
    have hval :
        ((k' (q + qb) - k' q + tau) * (q + qb) - (k (q + qb) - k q + q * tau) * 1) /
            (q + qb) ^ 2 =
          (((q + qb) * (k' (q + qb) - k' q) - (k (q + qb) - k q) + qb * (1 / v₀)) +
            qb * (tau - 1 / v₀)) / (q + qb) ^ 2 := by ring
    rw [hval]
    have hM := hM_nonneg q hq
    have htau_nn : 0 ≤ qb * (tau - 1 / v₀) := mul_nonneg hqb.le (sub_nonneg.mpr htau)
    exact div_nonneg (add_nonneg hM htau_nn) (sq_nonneg _)

/-! ### Automatic Fundamental-Diagram Infrastructure for Lemma 3.21 -/

private theorem avgSpeed_pos_of_mem_Ioo (D : FundamentalDiagramData)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 D.kCrit) : 0 < D.avgSpeed x := by
  have hx_full : x ∈ Set.Ioo 0 D.kj := ⟨hx.1, hx.2.trans D.kCrit_mem_Ioo.2⟩
  rw [FundamentalDiagramData.avgSpeed_def]
  exact div_pos (D.hk.pos_of_mem_Ioo hx_full) hx.1

private theorem avgSpeed_antitoneOn (D : FundamentalDiagramData) :
    AntitoneOn D.avgSpeed (Set.Ioo 0 D.kCrit) :=
  D.antitoneOn_avgSpeed.mono fun _ hx ↦ ⟨hx.1, hx.2.trans D.kCrit_mem_Ioo.2⟩

private theorem avgSpeed_hasDerivAt (D : FundamentalDiagramData) (hagg : IsAggressiveDriving D)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 D.kCrit) :
    HasDerivAt D.avgSpeed (deriv D.avgSpeed x) x := by
  have hcat : ContDiffAt ℝ 2 D.avgSpeed x := hagg.1.contDiffAt (isOpen_Ioo.mem_nhds hx)
  exact (hcat.differentiableAt (by norm_num)).hasDerivAt

private theorem deriv_avgSpeed_hasDerivAt (D : FundamentalDiagramData)
    (hagg : IsAggressiveDriving D) {x : ℝ} (hx : x ∈ Set.Ioo 0 D.kCrit) :
    HasDerivAt (deriv D.avgSpeed) (iteratedDeriv 2 D.avgSpeed x) x := by
  have hud : UniqueDiffOn ℝ (Set.Ioo 0 D.kCrit) := isOpen_Ioo.uniqueDiffOn
  have hcd1 : ContDiffOn ℝ 1 (iteratedDerivWithin 1 D.avgSpeed (Set.Ioo 0 D.kCrit))
      (Set.Ioo 0 D.kCrit) :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 1) hud).mp hagg.1).2
  have heq : Set.EqOn (iteratedDerivWithin 1 D.avgSpeed (Set.Ioo 0 D.kCrit))
      (deriv D.avgSpeed) (Set.Ioo 0 D.kCrit) := by
    intro y hy
    have hy_d := avgSpeed_hasDerivAt D hagg hy
    rw [iteratedDerivWithin_one, hy_d.hasDerivWithinAt.derivWithin (hud y hy)]
  have hcd_drv : ContDiffAt ℝ 1 (deriv D.avgSpeed) x :=
    (hcd1.congr heq.symm).contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hdiff : DifferentiableAt ℝ (deriv D.avgSpeed) x := hcd_drv.differentiableAt (by norm_num)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact hdiff.hasDerivAt

private theorem deriv_avgSpeed_nonpos (D : FundamentalDiagramData) (hagg : IsAggressiveDriving D)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 D.kCrit) :
    deriv D.avgSpeed x ≤ 0 := by
  have hanti := avgSpeed_antitoneOn D
  have hle : ∀ᶠ y in 𝓝[>] x, slope D.avgSpeed x y ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
    rw [slope_def_field]
    have hy_mem : y ∈ Set.Ioo 0 D.kCrit := ⟨hx.1.trans hy.1, hy.2⟩
    have hnum : D.avgSpeed y - D.avgSpeed x ≤ 0 := sub_nonpos.mpr (hanti hx hy_mem hy.1.le)
    exact div_nonpos_of_nonpos_of_nonneg hnum (sub_pos.mpr hy.1).le
  have htend : Tendsto (slope D.avgSpeed x) (𝓝[>] x) (𝓝 (deriv D.avgSpeed x)) :=
    (avgSpeed_hasDerivAt D hagg hx).tendsto_slope.mono_left
      (nhdsWithin_mono _ fun _ hy ↦ ne_of_gt hy)
  exact le_of_tendsto htend hle

private theorem flux_eq_mul_avgSpeed (D : FundamentalDiagramData) :
    Set.EqOn D.q (fun x ↦ x * D.avgSpeed x) (Set.Ioo 0 D.kCrit) := by
  intro x hx
  dsimp only
  rw [FundamentalDiagramData.avgSpeed_def]
  field_simp [hx.1.ne']

private theorem flux_contDiffOn (D : FundamentalDiagramData) (hagg : IsAggressiveDriving D) :
    ContDiffOn ℝ 2 D.q (Set.Ioo 0 D.kCrit) :=
  (contDiffOn_id.mul hagg.1).congr (flux_eq_mul_avgSpeed D)

private theorem flux_hasDerivAt_formula (D : FundamentalDiagramData)
    (hagg : IsAggressiveDriving D) {x : ℝ} (hx : x ∈ Set.Ioo 0 D.kCrit) :
    HasDerivAt D.q (D.avgSpeed x + x * deriv D.avgSpeed x) x := by
  have hmul : HasDerivAt (fun y ↦ y * D.avgSpeed y)
      (1 * D.avgSpeed x + x * deriv D.avgSpeed x) x :=
    (hasDerivAt_id x).fun_mul (avgSpeed_hasDerivAt D hagg hx)
  have hev : (fun y ↦ y * D.avgSpeed y) =ᶠ[𝓝 x] D.q :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (flux_eq_mul_avgSpeed D hy).symm
  have hq := hmul.congr_of_eventuallyEq hev.symm
  rwa [one_mul] at hq

private theorem flux_deriv_pos (D : FundamentalDiagramData) (hagg : IsAggressiveDriving D)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 D.kCrit) :
    0 < D.avgSpeed x + x * deriv D.avgSpeed x := by
  have hdrv := flux_hasDerivAt_formula D hagg hx
  have hconc : ConcaveOn ℝ (Set.Icc 0 D.kj) D.q := D.hk.concaveOn
  have hkc_mem : D.kCrit ∈ Set.Icc 0 D.kj := D.kCrit_mem_Icc
  have hx_full : x ∈ Set.Icc 0 D.kj := ⟨hx.1.le, (hx.2.trans D.kCrit_mem_Ioo.2).le⟩
  have hslope := hconc.slope_le_deriv hx_full hkc_mem hx.2 hdrv.differentiableAt
  rw [slope_def_field, hdrv.deriv] at hslope
  have hlt : D.q x < D.q D.kCrit :=
    D.strictMonoOn_freeFlow ⟨hx.1.le, hx.2.le⟩ ⟨D.kCrit_mem_Ioo.1.le, le_rfl⟩ hx.2
  have hpos : 0 < (D.q D.kCrit - D.q x) / (D.kCrit - x) :=
    div_pos (sub_pos.mpr hlt) (sub_pos.mpr hx.2)
  exact hpos.trans_le hslope

private theorem avgSpeed_tendsto_nhdsGT (D : FundamentalDiagramData) {v₀ : ℝ}
    (hv₀ : HasDerivAt D.q v₀ 0) :
    Tendsto D.avgSpeed (𝓝[>] 0) (𝓝 v₀) := by
  have ht := hv₀.tendsto_slope.mono_left (nhdsWithin_mono _ fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field, D.hk.map_zero, sub_zero, sub_zero, FundamentalDiagramData.avgSpeed_def]

private theorem freeFlowDensity_continuousOn (D : FundamentalDiagramData) :
    ContinuousOn D.freeFlowDensity (Set.Ico 0 D.qMax) := by
  have : CompactSpace (Set.Icc (0 : ℝ) D.kCrit) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hkc_mem := D.kCrit_mem_Icc
  let e : Set.Icc (0 : ℝ) D.kCrit ≃ Set.Icc (0 : ℝ) D.qMax :=
    { toFun := fun x ↦
        ⟨D.q x.1,
          D.hk.nonneg_of_mem_Icc ⟨x.2.1, x.2.2.trans hkc_mem.2⟩,
          D.le_qMax ⟨x.2.1, x.2.2.trans hkc_mem.2⟩⟩
      invFun := fun q ↦ ⟨D.freeFlowDensity q.1, D.freeFlowDensity_mem_Icc q.2⟩
      left_inv := fun x ↦ Subtype.ext (D.freeFlowDensity_apply x.2)
      right_inv := fun q ↦ Subtype.ext (D.apply_freeFlowDensity q.2) }
  have hcont_e : Continuous e := by
    refine Continuous.subtype_mk ?_ _
    have hc : ContinuousOn D.q (Set.Icc 0 D.kCrit) :=
      D.hk.continuousOn.mono fun x hx ↦ ⟨hx.1, hx.2.trans hkc_mem.2⟩
    exact hc.comp_continuous continuous_subtype_val fun x ↦ x.2
  have hcont_symm : Continuous e.symm := hcont_e.continuous_symm_of_equiv_compact_to_t2
  have hcont_icc : ContinuousOn D.freeFlowDensity (Set.Icc 0 D.qMax) :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hcont_symm)
  exact hcont_icc.mono Set.Ico_subset_Icc_self

private theorem freeFlowDensity_mem_Ioo (D : FundamentalDiagramData) {q : ℝ}
    (hq : q ∈ Set.Ioo 0 D.qMax) :
    D.freeFlowDensity q ∈ Set.Ioo 0 D.kCrit := by
  have hq_icc : q ∈ Set.Icc 0 D.qMax := ⟨hq.1.le, hq.2.le⟩
  have hk_icc := D.freeFlowDensity_mem_Icc hq_icc
  have hqk := D.apply_freeFlowDensity hq_icc
  refine ⟨lt_of_le_of_ne hk_icc.1 ?_, lt_of_le_of_ne hk_icc.2 ?_⟩
  · intro h0
    have h0' : q = 0 := by rw [← hqk, ← h0]; exact D.hk.map_zero
    linarith [hq.1]
  · intro hmax
    have hmax' : q = D.qMax := by rw [← hqk, hmax]; rfl
    linarith [hq.2]

private theorem freeFlowDensity_hasDerivAt (D : FundamentalDiagramData)
    (hagg : IsAggressiveDriving D) {q : ℝ} (hq : q ∈ Set.Ioo 0 D.qMax) :
    HasDerivAt D.freeFlowDensity
      (1 / (D.avgSpeed (D.freeFlowDensity q) +
        D.freeFlowDensity q * deriv D.avgSpeed (D.freeFlowDensity q))) q := by
  have hk_ioo := freeFlowDensity_mem_Ioo D hq
  have hqk : D.q (D.freeFlowDensity q) = q := D.apply_freeFlowDensity ⟨hq.1.le, hq.2.le⟩
  have hq_drv := flux_hasDerivAt_formula D hagg hk_ioo
  have hq_cd : ContDiffAt ℝ 2 D.q (D.freeFlowDensity q) :=
    (flux_contDiffOn D hagg).contDiffAt (isOpen_Ioo.mem_nhds hk_ioo)
  have hstrict : HasStrictDerivAt D.q
      (D.avgSpeed (D.freeFlowDensity q) +
        D.freeFlowDensity q * deriv D.avgSpeed (D.freeFlowDensity q))
      (D.freeFlowDensity q) :=
    hq_cd.hasStrictDerivAt hq_drv (by norm_num)
  have hne :
      D.avgSpeed (D.freeFlowDensity q) +
          D.freeFlowDensity q * deriv D.avgSpeed (D.freeFlowDensity q) ≠ 0 :=
    ne_of_gt (flux_deriv_pos D hagg hk_ioo)
  have hloc := hstrict.to_localInverse hne
  have hev : ∀ᶠ y in 𝓝 (D.q (D.freeFlowDensity q)),
      D.freeFlowDensity y =
        hstrict.localInverse D.q
          (D.avgSpeed (D.freeFlowDensity q) +
            D.freeFlowDensity q * deriv D.avgSpeed (D.freeFlowDensity q))
          (D.freeFlowDensity q) hne y := by
    refine HasStrictFDerivAt.localInverse_unique
      (hf := hstrict.hasStrictFDerivAt_equiv hne) ?_
    exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hk_ioo) fun x hx ↦
      D.freeFlowDensity_apply ⟨hx.1.le, hx.2.le⟩
  rw [hqk] at hloc hev
  simpa only [one_div] using (hloc.hasDerivAt.congr_of_eventuallyEq hev)

/-- Lemma 3.21 (`Reliability_KinematicFlow.tex:752-755`): under
concavity of `Q`, aggressive driving (`v''(k) ≤ 0`), `q_b > 0`, and the physical travel-time lower
bound `1 / v₀ ≤ τ`, the residual travel-time function `q ↦ Λ(q, τ)` is monotone increasing on
`[0, q_max - q_b)`. -/
theorem lemma_3_21_lambda_incr_pre (D : FundamentalDiagramData) {v₀ qb tau : ℝ}
    (hagg : IsAggressiveDriving D) (hv₀ : HasDerivAt D.q v₀ 0) (hv₀_pos : 0 < v₀)
    (hqb : 0 < qb) (htau : 1 / v₀ ≤ tau) :
    MonotoneOn (fun q ↦ denormResidual D.freeFlowDensity (deriv D.freeFlowDensity) qb q tau)
      (Set.Ico 0 (D.qMax - qb)) := by
  refine lemma_3_21_lambda_incr_pre_of_aggressive hv₀_pos hqb htau
    (fun _ hx ↦ avgSpeed_hasDerivAt D hagg hx)
    (fun _ hx ↦ deriv_avgSpeed_hasDerivAt D hagg hx)
    (fun _ hx ↦ avgSpeed_pos_of_mem_Ioo D hx)
    (fun _ hx ↦ deriv_avgSpeed_nonpos D hagg hx)
    hagg.2
    (fun _ hx ↦ flux_deriv_pos D hagg hx)
    (avgSpeed_tendsto_nhdsGT D hv₀)
    (freeFlowDensity_continuousOn D)
    (fun _ hq ↦ freeFlowDensity_mem_Ioo D hq)
    (fun q hq ↦ by
      have hk_ioo := freeFlowDensity_mem_Ioo D hq
      rw [FundamentalDiagramData.avgSpeed_def, mul_div_cancel₀ _ hk_ioo.1.ne']
      exact D.apply_freeFlowDensity ⟨hq.1.le, hq.2.le⟩)
    (fun q hq ↦ by
      have hd := freeFlowDensity_hasDerivAt D hagg hq
      exact hd.congr_deriv hd.deriv.symm)
    (fun q hq ↦ (freeFlowDensity_hasDerivAt D hagg hq).deriv)

/-- Lemma 3.22 (`Reliability_KinematicFlow.tex:757-760`): under
concavity of `Q`, aggressive driving (`v''(k) ≤ 0`), `q_b > 0`, and the physical free-flow travel
time lower bound `1 / v₀ ≤ τ_A`, the residual travel-time function `Λ(q, τ)` is jointly monotone
in `(q, τ)` for `0 ≤ q_A ≤ q_B` with `q_B + q_b < q_max` and `τ_A ≤ τ_B`. -/
theorem lemma_3_22_lambda_incr (D : FundamentalDiagramData) {v₀ qb qA qB tauA tauB : ℝ}
    (hagg : IsAggressiveDriving D) (hv₀ : HasDerivAt D.q v₀ 0) (hv₀_pos : 0 < v₀)
    (hqb : 0 < qb) (hqA : 0 ≤ qA) (hqAB : qA ≤ qB) (hqB_lt : qB + qb < D.qMax)
    (htauA : 1 / v₀ ≤ tauA) (htauAB : tauA ≤ tauB) :
    denormResidual D.freeFlowDensity (deriv D.freeFlowDensity) qb qA tauA ≤
      denormResidual D.freeFlowDensity (deriv D.freeFlowDensity) qb qB tauB := by
  have hmono_q := lemma_3_21_lambda_incr_pre D hagg hv₀ hv₀_pos hqb htauA
  have hqA_mem : qA ∈ Set.Ico 0 (D.qMax - qb) := ⟨hqA, by linarith⟩
  have hqB_mem : qB ∈ Set.Ico 0 (D.qMax - qb) := ⟨hqA.trans hqAB, by linarith⟩
  have h1 := hmono_q hqA_mem hqB_mem hqAB
  have h2 := denormResidual_mono_tau D.freeFlowDensity (deriv D.freeFlowDensity)
    (hqA.trans hqAB) hqb htauAB
  exact h1.trans h2

/-- Non-vacuous positive witness for Lemma 3.21 and Lemma 3.22 on the unit Greenshields diagram
`Q(k) = k(1 - k)` (`l = 1`, `v₀ = 1`, `1 / v₀ = 1`, `q_b = 27 / 784`, `q_A = 0`, `q_B = 10 / 49`,
`τ_A = 1`, `τ_B = 3 / 2`), verifying all hypotheses of `lemma_3_22_lambda_incr` together with the
strict inequality `Λ(0, 1) = 28 / 27 < 324 / 187 = Λ(10 / 49, 3 / 2)`. -/
theorem lemma_3_22_greenshields_witness :
    let D : FundamentalDiagramData :=
      { kj := 1
        q := TrafficNetwork.greenshieldsFlux 1 1
        hk := isConcaveDiagramFlux_of_isConcaveTrafficFlux
          (TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux zero_lt_one zero_lt_one)
        l := 1
        hl := zero_lt_one
        qbn := 1 / 4
        hqbn := by norm_num }
    IsAggressiveDriving D ∧
      HasDerivAt D.q 1 0 ∧
      (0 : ℝ) < 1 ∧
      (0 : ℝ) < 27 / 784 ∧
      (0 : ℝ) ≤ 0 ∧
      (0 : ℝ) ≤ 10 / 49 ∧
      (10 / 49 : ℝ) + 27 / 784 < D.qMax ∧
      (1 / (1 : ℝ) : ℝ) ≤ 1 ∧
      (1 : ℝ) ≤ 3 / 2 ∧
      denormResidual D.freeFlowDensity (deriv D.freeFlowDensity) (27 / 784) 0 1 = 28 / 27 ∧
      denormResidual D.freeFlowDensity (deriv D.freeFlowDensity) (27 / 784) (10 / 49) (3 / 2) =
        324 / 187 ∧
      denormResidual D.freeFlowDensity (deriv D.freeFlowDensity) (27 / 784) 0 1 <
        denormResidual D.freeFlowDensity (deriv D.freeFlowDensity) (27 / 784) (10 / 49) (3 / 2) :=
  by
  intro D
  have hkCrit : D.kCrit = 1 / 2 :=
    (D.kCrit_eq_fluxMaximizer
      (TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux zero_lt_one zero_lt_one)).trans
      (TrafficNetwork.fluxMaximizer_greenshieldsFlux zero_lt_one zero_lt_one)
  have hqMax : D.qMax = 1 / 4 := by
    rw [FundamentalDiagramData.qMax_def, hkCrit]
    simp [D, TrafficNetwork.greenshieldsFlux_apply]
    norm_num
  have hagg : IsAggressiveDriving D := by
    rw [isAggressiveDriving_iff, hkCrit]
    have heq : Set.EqOn D.avgSpeed (fun k : ℝ ↦ 1 - k) (Set.Ioo 0 (1 / 2)) := by
      intro k hk
      simp only [FundamentalDiagramData.avgSpeed_def, D, TrafficNetwork.greenshieldsFlux_apply]
      field_simp [hk.1.ne']
    refine ⟨(contDiff_const.sub contDiff_id).contDiffOn.congr heq, ?_⟩
    intro k hk
    have hev : D.avgSpeed =ᶠ[𝓝 k] fun x : ℝ ↦ 1 - x :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hk) heq
    have h1 : deriv (fun x : ℝ ↦ 1 - x) = fun _ : ℝ ↦ (-1 : ℝ) := by
      ext x
      simp
    rw [hev.iteratedDeriv_eq, iteratedDeriv_succ', iteratedDeriv_one, h1, deriv_const]
  have hv₀ : HasDerivAt D.q 1 0 := by
    have hfn : D.q = fun k : ℝ ↦ k - k ^ 2 := by
      ext k
      simp only [D, TrafficNetwork.greenshieldsFlux_apply]
      ring
    rw [hfn]
    have hd := (hasDerivAt_id (0 : ℝ)).fun_sub (hasDerivAt_pow 2 (0 : ℝ))
    norm_num at hd
    exact hd
  have hk_val : ∀ {q k : ℝ}, 0 ≤ k → k ≤ 1 / 2 → k * (1 - k) = q →
      D.freeFlowDensity q = k := by
    intro q k hk0 hk1 hqk
    have hk_mem : k ∈ Set.Icc 0 D.kCrit := ⟨hk0, by linarith⟩
    have happ := D.freeFlowDensity_apply hk_mem
    have hqk' : D.q k = q := by
      simp only [D, TrafficNetwork.greenshieldsFlux_apply]
      linarith
    rwa [hqk'] at happ
  have hk_0 : D.freeFlowDensity 0 = 0 := hk_val le_rfl (by norm_num) (by norm_num)
  have hk_qb : D.freeFlowDensity (27 / 784) = 1 / 28 :=
    hk_val (by norm_num) (by norm_num) (by norm_num)
  have hk_qB : D.freeFlowDensity (10 / 49) = 2 / 7 :=
    hk_val (by norm_num) (by norm_num) (by norm_num)
  have hk_qB_qb : D.freeFlowDensity (10 / 49 + 27 / 784) = 11 / 28 :=
    hk_val (by norm_num) (by norm_num) (by norm_num)
  have hvalA :
      denormResidual D.freeFlowDensity (deriv D.freeFlowDensity) (27 / 784) 0 1 = 28 / 27 := by
    rw [denormResidual_eq _ _ (by norm_num), zero_add, hk_qb, hk_0]
    norm_num
  have hvalB :
      denormResidual D.freeFlowDensity (deriv D.freeFlowDensity) (27 / 784) (10 / 49) (3 / 2) =
        324 / 187 := by
    rw [denormResidual_eq _ _ (by norm_num), hk_qB_qb, hk_qB]
    norm_num
  refine ⟨hagg, hv₀, zero_lt_one, by norm_num, le_rfl, by norm_num, by rw [hqMax]; norm_num,
    by norm_num, by norm_num, hvalA, hvalB, ?_⟩
  rw [hvalA, hvalB]
  norm_num

end

end

end Papers.arxiv_2502_17359
