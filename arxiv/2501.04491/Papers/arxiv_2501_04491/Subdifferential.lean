module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanan Zhao, Qiaoli Dong, Yufei Zhao,
   Chunlin Wu, "A fast iterative thresholding and support-and-scale shrinking algorithm (fits3)
   for non-lipschitz group sparse optimization (i): the case of least-squares fidelity",
   arXiv:2501.04491v1, https://arxiv.org/abs/2501.04491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2501_04491.Regularizer

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Exact Subdifferential Calculus for `ℓ_p` Norms, Group Regularizers, Objective, and Lyapunov

Exact Fréchet and Mordukhovich (limiting) subdifferential calculus for `FITS³`
(`FITS3-group.tex`, `arXiv:2501.04491v1`, submitted 2025-01-08):
* `ℓ_p` norm smoothness (`p > 1`, `lpNormGrad`), `ℓ₁` subdifferential, and positive scaling
  (`smul_mem_limitingSubdiff_const_mul_iff`);
* composite regularizer `MemRegLpSubdiff` (Remark 2.1(ii), Eq. (4));
* finite separable `Pi`-sum exactness, `objective` subdifferential and `IsStationaryPoint`
  (Eq. (1), Eq. (31)–(33));
* exact transfer and `L²`-product subgradient norm bound for `lyapunovH`/`lyapunovHWithLp`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set Topology VariationalAnalysis
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2501_04491

/-! ### `ℓ_p` Norm Gradients, Smoothness (`p > 1`), `ℓ₁` Subdifferential, and Positive Scaling -/

section LpSubdiff

/-- Explicit gradient `‖w‖_p^(1 - p) * |w_j|^(p - 1) * sign(w_j)` of `lpNorm p` for `p > 1`. -/
def lpNormGrad {ι : Type*} [Fintype ι] (p : ℝ) (w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ lpNorm p (fun k ↦ w k) ^ (1 - p) * |w j| ^ (p - 1) * Real.sign (w j))

/-- Definitional unfolding of `lpNormGrad`. -/
theorem lpNormGrad_def {ι : Type*} [Fintype ι] (p : ℝ) (w : EuclideanSpace ℝ ι) :
    lpNormGrad p w = WithLp.toLp 2
      (fun j ↦ lpNorm p (fun k ↦ w k) ^ (1 - p) * |w j| ^ (p - 1) * Real.sign (w j)) := by rfl

/-- Coordinatewise evaluation of `lpNormGrad`. -/
@[simp, grind =]
theorem lpNormGrad_apply {ι : Type*} [Fintype ι] (p : ℝ) (w : EuclideanSpace ℝ ι) (j : ι) :
    lpNormGrad p w j = lpNorm p (fun k ↦ w k) ^ (1 - p) * |w j| ^ (p - 1) * Real.sign (w j) := by
  rfl

private lemma abs_realSign_le_one (t : ℝ) : |Real.sign t| ≤ 1 := by
  rcases Real.sign_apply_eq t with h | h | h <;> rw [h] <;> norm_num
private lemma lpNorm_two_eq_norm {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    lpNorm 2 (fun j : ι ↦ u j) = ‖u‖ := by
  rw [lpNorm_two, EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]
private lemma fun_ne_zero_of_ne_zero {ι : Type*} {w : EuclideanSpace ℝ ι} (hw : w ≠ 0) :
    (fun j : ι ↦ w j) ≠ 0 := fun h0 ↦ hw (by ext j; simpa using congr_fun h0 j)
private lemma inner_euclidean_eq_sum {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ = ∑ j : ι, x j * y j := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
private lemma lpNorm_eq_comp_sum {ι : Type*} [Fintype ι] (p : ℝ) :
    ((fun t : ℝ ↦ t ^ (1 / p)) ∘ fun u : EuclideanSpace ℝ ι ↦ ∑ j : ι, |u j| ^ p) =
      fun u : EuclideanSpace ℝ ι ↦ lpNorm p (fun j ↦ u j) :=
  funext fun _ ↦ (lpNorm_def p _).symm
private lemma exists_dual_seq_tendsto {ι : Type*} [Fintype ι]
    {η : ℕ → EuclideanSpace ℝ ι →L[ℝ] ℝ} {g : EuclideanSpace ℝ ι}
    (hη : Tendsto η atTop (𝓝 (innerSL ℝ g))) :
    ∃ gn : ℕ → EuclideanSpace ℝ ι, (∀ n, innerSL ℝ (gn n) = η n) ∧ Tendsto gn atTop (𝓝 g) := by
  let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
  have hinner : ∀ ζ, innerSL ℝ (e ζ) = ζ := fun ζ ↦ by
    ext v; simp only [e, innerSL_apply_apply]; exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
  have hlim := (e.continuous.tendsto (innerSL ℝ g)).comp hη
  rw [(innerSL_inj (𝕜 := ℝ)).mp (hinner (innerSL ℝ g))] at hlim
  exact ⟨fun n ↦ e (η n), fun n ↦ hinner (η n), hlim⟩
private lemma coord_sign_box_of_tendsto {ι : Type*}
    {u gn : ℕ → EuclideanSpace ℝ ι} {c : ℕ → ℝ} {w g : EuclideanSpace ℝ ι} {c₀ : ℝ}
    (hu : Tendsto u atTop (𝓝 w)) (hgn : Tendsto gn atTop (𝓝 g))
    (hc : Tendsto c atTop (𝓝 c₀)) (hc_nonneg : ∀ᶠ n in atTop, 0 ≤ c n)
    (hmem : ∀ᶠ n in atTop, ∀ j : ι,
      (u n j ≠ 0 → gn n j = c n * Real.sign (u n j)) ∧ (u n j = 0 → |gn n j| ≤ c n)) :
    ∀ j : ι, (w j ≠ 0 → g j = c₀ * Real.sign (w j)) ∧ (w j = 0 → |g j| ≤ c₀) := fun j ↦ by
  have huj : Tendsto (fun n ↦ u n j) atTop (𝓝 (w j)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto w).comp hu
  have hgj : Tendsto (fun n ↦ gn n j) atTop (𝓝 (g j)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto g).comp hgn
  refine ⟨fun hwj ↦ ?_, fun _ ↦ le_of_tendsto_of_tendsto hgj.abs hc ?_⟩
  · have hsign : ∀ᶠ n in atTop, u n j ≠ 0 ∧ Real.sign (u n j) = Real.sign (w j) := by
      rcases hwj.lt_or_gt with hlt | hgt
      · exact (huj.eventually (Iio_mem_nhds hlt)).mono fun n hn ↦
          ⟨hn.ne, by rw [Real.sign_of_neg hn, Real.sign_of_neg hlt]⟩
      · exact (huj.eventually (Ioi_mem_nhds hgt)).mono fun n hn ↦
          ⟨hn.ne', by rw [Real.sign_of_pos hn, Real.sign_of_pos hgt]⟩
    refine tendsto_nhds_unique hgj ((hc.mul tendsto_const_nhds).congr' ?_)
    filter_upwards [hmem, hsign] with n hmc ⟨hn0, hns⟩; rw [(hmc j).1 hn0, hns]
  · filter_upwards [hmem, hc_nonneg] with n hmc hcn
    rcases eq_or_ne (u n j) 0 with h0 | h0
    · exact (hmc j).2 h0
    · change |gn n j| ≤ c n; rw [(hmc j).1 h0, abs_mul, abs_of_nonneg hcn]
      exact mul_le_of_le_one_right hcn (abs_realSign_le_one _)
private lemma scale_lpNorm_one_cond_iff {ι : Type*} {c : ℝ} (hc : 0 < c)
    {w g : EuclideanSpace ℝ ι} :
    (∀ j : ι, (w j ≠ 0 → (c⁻¹ • g) j = Real.sign (w j)) ∧ (w j = 0 → |(c⁻¹ • g) j| ≤ 1)) ↔
    (∀ j : ι, (w j ≠ 0 → g j = c * Real.sign (w j)) ∧ (w j = 0 → |g j| ≤ c)) :=
  forall_congr' fun j ↦ and_congr
    (imp_congr_right fun _ ↦ by rw [PiLp.smul_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hc.ne'])
    (imp_congr_right fun _ ↦ by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc,
        ← div_eq_inv_mul, div_le_one hc])

/-- Scalar derivative of `s ↦ |s| ^ p` for `1 < p`: `p * |t| ^ (p - 1) * Real.sign t`. -/
theorem hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * |t| ^ (p - 1) * Real.sign t) t := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (((Real.hasDerivAt_rpow_const (p := p) (Or.inl (neg_pos.mpr ht).ne')).comp t
        (hasDerivAt_id t).neg).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds ht) fun s hs ↦ by simp [abs_of_neg hs])).congr_deriv
        (by rw [abs_of_neg ht, Real.sign_of_neg ht])
  · rw [Real.sign_zero, mul_zero, hasDerivAt_iff_tendsto]
    refine (by simpa [Real.zero_rpow hp1.ne'] using
        (continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le).tendsto 0 :
      Tendsto (fun s : ℝ ↦ |s| ^ (p - 1)) (𝓝 0) (𝓝 0)).congr fun s ↦ ?_
    simp only [sub_zero, abs_zero, Real.zero_rpow hp0.ne', smul_zero, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) p)]
    rcases eq_or_ne s 0 with rfl | hs
    · simp [Real.zero_rpow hp1.ne']
    · rw [← Real.rpow_neg_one |s|, ← Real.rpow_add (abs_pos.mpr hs)]; congr 1; ring
  · refine ((Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ by simp [abs_of_pos hs])).congr_deriv
        (by rw [abs_of_pos ht, Real.sign_of_pos ht, mul_one])

/-- Global `C¹` smoothness of `t ↦ |t| ^ p` on `ℝ` for `1 < p`. -/
theorem contDiff_abs_rpow {p : ℝ} (hp : 1 < p) : ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ p) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_abs_rpow hp t).differentiableAt, ?_⟩
  rw [show deriv (fun s : ℝ ↦ |s| ^ p) = fun t ↦ p * |t| ^ (p - 1) * Real.sign t from
    funext fun t ↦ (hasDerivAt_abs_rpow hp t).deriv, continuous_iff_continuousAt]; intro t
  have hpow : Continuous (fun s : ℝ ↦ p * |s| ^ (p - 1)) :=
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact ((hpow.mul (continuous_const (y := (-1 : ℝ)))).continuousAt).congr
      (Eventually.mono (Iio_mem_nhds ht) fun s hs ↦ by simp [Real.sign_of_neg hs])
  · rw [ContinuousAt, Real.sign_zero, mul_zero]
    refine squeeze_zero_norm (a := fun s : ℝ ↦ |p * |s| ^ (p - 1)|) (fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_realSign_le_one s))
      (by simpa [Real.zero_rpow hp1.ne'] using hpow.abs.tendsto 0)
  · exact ((hpow.mul (continuous_const (y := (1 : ℝ)))).continuousAt).congr
      (Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ by simp [Real.sign_of_pos hs])

/-- Local `C¹` smoothness of `t ↦ |t| ^ p` at every `t : ℝ` for `1 < p`. -/
theorem contDiffAt_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    ContDiffAt ℝ 1 (fun s : ℝ ↦ |s| ^ p) t := (contDiff_abs_rpow hp).contDiffAt

/-- Fréchet derivative of `u ↦ lpNorm p (fun j ↦ u j)` at `w ≠ 0` for `1 < p`. -/
theorem hasFDerivAt_lpNorm {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 < p)
    {w : EuclideanSpace ℝ ι} (hw : w ≠ 0) :
    HasFDerivAt (fun u : EuclideanSpace ℝ ι ↦ lpNorm p (fun j ↦ u j))
      (innerSL ℝ (lpNormGrad p w)) w := by
  have hp0 : 0 < p := by linarith
  have hS : HasFDerivAt (fun u : EuclideanSpace ℝ ι ↦ ∑ j : ι, |u j| ^ p)
      (∑ j : ι, (p * |w j| ^ (p - 1) * Real.sign (w j)) • EuclideanSpace.proj (𝕜 := ℝ) j) w :=
    HasFDerivAt.fun_sum fun j _ ↦
      show HasFDerivAt ((fun s : ℝ ↦ |s| ^ p) ∘ EuclideanSpace.proj (𝕜 := ℝ) j) _ w from
        (hasDerivAt_abs_rpow hp (w j)).comp_hasFDerivAt w
          (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hlp_pos : 0 < lpNorm p (fun j ↦ w j) := (lpNorm_pos_iff hp0).mpr (fun_ne_zero_of_ne_zero hw)
  have hSw_eq : (∑ j : ι, |w j| ^ p) = lpNorm p (fun j ↦ w j) ^ p := (lpNorm_rpow hp0 _).symm
  have hcomp := (Real.hasDerivAt_rpow_const (p := 1 / p)
    (Or.inl (by rw [hSw_eq]; exact (Real.rpow_pos_of_pos hlp_pos p).ne'))).comp_hasFDerivAt w hS
  rw [lpNorm_eq_comp_sum] at hcomp; refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, sum_apply, smul_eq_mul, innerSL_apply_apply, inner_euclidean_eq_sum,
    lpNormGrad_apply]
  rw [show (∑ j : ι, |w j| ^ p) ^ (1 / p - 1) = lpNorm p (fun k ↦ w k) ^ (1 - p) by
      rw [hSw_eq, ← Real.rpow_mul hlp_pos.le]; congr 1; field_simp [hp0.ne'], Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by change 1 / p * _ * (_ * v j) = _; field_simp [hp0.ne']

/-- Local `C¹` smoothness of `u ↦ lpNorm p (fun j ↦ u j)` at `w ≠ 0` for `1 < p`. -/
theorem contDiffAt_lpNorm {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 < p)
    {w : EuclideanSpace ℝ ι} (hw : w ≠ 0) :
    ContDiffAt ℝ 1 (fun u : EuclideanSpace ℝ ι ↦ lpNorm p (fun j ↦ u j)) w := by
  have hp0 : 0 < p := by linarith
  have hS : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ ι ↦ ∑ j : ι, |u j| ^ p) :=
    ContDiff.sum fun j _ ↦ (contDiff_abs_rpow hp).comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hSw : (∑ j : ι, |w j| ^ p) ≠ 0 := by
    rw [← lpNorm_rpow hp0 (fun j ↦ w j)]
    exact (Real.rpow_pos_of_pos ((lpNorm_pos_iff hp0).mpr (fun_ne_zero_of_ne_zero hw)) p).ne'
  have hcomp := (Real.contDiffAt_rpow_const_of_ne (p := 1 / p) hSw).comp w hS.contDiffAt
  rwa [lpNorm_eq_comp_sum] at hcomp

/-- Singleton collapse of `limitingSubdiff` of `u ↦ lpNorm p u` at `w ≠ 0` for `1 < p`. -/
theorem limitingSubdiff_lpNorm_of_gt_one {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 < p)
    {w : EuclideanSpace ℝ ι} (hw : w ≠ 0) :
    limitingSubdiff (fun u : EuclideanSpace ℝ ι ↦ (lpNorm p (fun j ↦ u j) : EReal)) w =
      {innerSL ℝ (lpNormGrad p w)} := by
  rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (contDiffAt_lpNorm hp hw),
    (hasFDerivAt_lpNorm hp hw).fderiv]

private lemma frechetSubdiff_coe_eq_singleton_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hc : ContDiffAt ℝ 1 f x) (hf : HasFDerivAt f f' x) :
    frechetSubdiff (fun u ↦ (f u : EReal)) x = {f'} :=
  Set.Subset.antisymm (fun _ hξ ↦ by
      have h := frechetSubdiff_subset_limitingSubdiff _ _ hξ
      rwa [limitingSubdiff_coe_eq_singleton_of_contDiffAt hc, hf.fderiv] at h)
    (fun ξ hξ ↦ by
      rw [Set.mem_singleton_iff] at hξ; subst hξ; rw [mem_frechetSubdiff_coe_iff]
      exact fun ε hε ↦ (hf.isLittleO.bound hε).mono fun y hy ↦ by
        linarith [(neg_le_abs (f y - f x - ξ (y - x))).trans_eq (Real.norm_eq_abs _).symm])
private lemma abs_subdiff_coord {a b : ℝ}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ t : ℝ in 𝓝 0, t * b - ε * |t| ≤ |a + t| - |a|) :
    (a ≠ 0 → b = Real.sign a) ∧ (a = 0 → |b| ≤ 1) := by
  have hbd : ∀ (s c δ₀ : ℝ), (s = 1 ∨ s = -1) → 0 < δ₀ →
      (∀ r, 0 < r → r < δ₀ → |a + s * r| - |a| = c * r) → s * b ≤ c :=
    fun s c δ₀ hs hδ₀ heq ↦ le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h ε hε)
      let r : ℝ := min δ δ₀ / 2; have hr0 : 0 < r := half_pos (lt_min hδ hδ₀)
      have hsr : |s * r| = r := by rcases hs with rfl | rfl <;> simp [abs_of_pos hr0]
      have h1 := hball (by rw [Real.dist_0_eq_abs, hsr]; dsimp [r]; linarith [min_le_left δ δ₀])
      rw [hsr, heq r hr0 (by dsimp [r]; linarith [min_le_right δ δ₀])] at h1
      linarith [le_of_mul_le_mul_left (show r * (s * b - ε) ≤ r * c by linarith) hr0]
  have hpos : 0 ≤ a → b ≤ 1 := fun ha ↦ by
    simpa using hbd 1 1 1 (Or.inl rfl) zero_lt_one fun r _ _ ↦ by
      rw [one_mul, abs_of_nonneg (by linarith), abs_of_nonneg ha]; ring
  have hneg : a ≤ 0 → -1 ≤ b := fun ha ↦ by
    linarith [hbd (-1) 1 1 (Or.inr rfl) zero_lt_one fun r _ _ ↦ by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos ha]; ring]
  rcases lt_trichotomy a 0 with hlt | rfl | hgt
  · have h1 : b ≤ -1 := by
      simpa using hbd 1 (-1) (-a) (Or.inl rfl) (neg_pos.mpr hlt) fun r _ _ ↦ by
        rw [one_mul, abs_of_neg (by linarith), abs_of_neg hlt]; ring
    exact ⟨fun _ ↦ by rw [Real.sign_of_neg hlt]; exact le_antisymm h1 (hneg hlt.le),
      fun h0 ↦ absurd h0 hlt.ne⟩
  · exact ⟨fun h0 ↦ absurd rfl h0, fun _ ↦ abs_le.mpr ⟨hneg le_rfl, hpos le_rfl⟩⟩
  · have h1 : 1 ≤ b := by
      linarith [hbd (-1) (-1) a (Or.inr rfl) hgt fun r _ _ ↦ by
        rw [abs_of_pos (by linarith), abs_of_pos hgt]; ring]
    exact ⟨fun _ ↦ by rw [Real.sign_of_pos hgt]; exact le_antisymm (hpos hgt.le) h1,
      fun h0 ↦ absurd h0 hgt.ne'⟩

/-- Exact coordinatewise characterization of `frechetSubdiff` of `lpNorm 1` at any `w`. -/
theorem mem_frechetSubdiff_lpNorm_one_iff {ι : Type*} [Fintype ι] {w g : EuclideanSpace ℝ ι} :
    innerSL ℝ g ∈ frechetSubdiff
      (fun u : EuclideanSpace ℝ ι ↦ (lpNorm 1 (fun j ↦ u j) : EReal)) w ↔
    ∀ j : ι, (w j ≠ 0 → g j = Real.sign (w j)) ∧ (w j = 0 → |g j| ≤ 1) := by
  rw [mem_frechetSubdiff_coe_iff]
  refine ⟨fun h j ↦ by classical
    refine abs_subdiff_coord fun ε hε ↦ ?_
    let e : EuclideanSpace ℝ ι := EuclideanSpace.single j (1 : ℝ)
    have he_norm : ‖e‖ = 1 := EuclideanSpace.orthonormal_single.1 j
    have hcont : ContinuousAt (fun t : ℝ ↦ w + t • e) 0 :=
      (continuous_const.add (continuous_id'.smul continuous_const)).continuousAt
    filter_upwards [hcont.eventually (by dsimp only; rw [zero_smul, add_zero]; exact h ε hε)]
      with t ht
    have hinner : ⟪g, e⟫ = g j := by simp [e, EuclideanSpace.inner_single_right]
    simp only [innerSL_apply_apply, add_sub_cancel_left, inner_smul_right, hinner, norm_smul,
      Real.norm_eq_abs, he_norm, mul_one, lpNorm_one] at ht
    have hdiff : (∑ k : ι, |(w + t • e) k|) - ∑ k : ι, |w k| = |w j + t| - |w j| := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j
        (fun k _ hkj ↦ by simp [e, EuclideanSpace.single, hkj])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp [e, EuclideanSpace.single]
    linarith,
  fun hg ε hε ↦ Eventually.of_forall fun u ↦ by
    simp only [lpNorm_one, innerSL_apply_apply, inner_euclidean_eq_sum, PiLp.sub_apply]
    have hsum : ∑ j : ι, |w j| + ∑ j : ι, g j * (u j - w j) ≤ ∑ j : ι, |u j| := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rcases lt_trichotomy (w j) 0 with hlt | heq | hgt
      · rw [(hg j).1 hlt.ne, Real.sign_of_neg hlt, abs_of_neg hlt]; linarith [neg_le_abs (u j)]
      · rw [heq, abs_zero, zero_add, sub_zero]
        exact (le_abs_self _).trans (by rw [abs_mul]; nlinarith [(hg j).2 heq, abs_nonneg (u j)])
      · rw [(hg j).1 hgt.ne', Real.sign_of_pos hgt, abs_of_pos hgt]; linarith [le_abs_self (u j)]
    linarith [mul_nonneg hε.le (norm_nonneg (u - w))]⟩

/-- Exact coordinatewise characterization of `limitingSubdiff` of `lpNorm 1` at any `w`. -/
theorem mem_limitingSubdiff_lpNorm_one_iff {ι : Type*} [Fintype ι] {w g : EuclideanSpace ℝ ι} :
    innerSL ℝ g ∈ limitingSubdiff
      (fun u : EuclideanSpace ℝ ι ↦ (lpNorm 1 (fun j ↦ u j) : EReal)) w ↔
    ∀ j : ι, (w j ≠ 0 → g j = Real.sign (w j)) ∧ (w j = 0 → |g j| ≤ 1) := by
  refine ⟨fun ⟨_, _, u, η, hmem, hu, _, hη⟩ ↦ ?_, fun hg ↦
    frechetSubdiff_subset_limitingSubdiff _ _ (mem_frechetSubdiff_lpNorm_one_iff.mpr hg)⟩
  obtain ⟨gn, hinner, hgn⟩ := exists_dual_seq_tendsto hη
  simpa only [one_mul] using coord_sign_box_of_tendsto (c := fun _ ↦ (1 : ℝ)) (c₀ := 1)
    hu hgn tendsto_const_nhds (Eventually.of_forall fun _ ↦ zero_le_one)
    (Eventually.of_forall fun n ↦ by
      simpa only [one_mul] using
        mem_frechetSubdiff_lpNorm_one_iff.mp (by rw [hinner n]; exact hmem n))

section ConstMul
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive scalar-multiplication rule for `VariationalAnalysis.frechetSubdiff`. -/
theorem mem_frechetSubdiff_const_mul_iff {f : E → ℝ} {c : ℝ} (hc : 0 < c) {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ frechetSubdiff (fun u ↦ ((c * f u : ℝ) : EReal)) x ↔
      c⁻¹ • ξ ∈ frechetSubdiff (fun u ↦ (f u : EReal)) x := by
  rw [mem_frechetSubdiff_coe_iff, mem_frechetSubdiff_coe_iff]
  refine ⟨fun h ε hε ↦ (h (c * ε) (mul_pos hc hε)).mono fun y hy ↦ ?_,
    fun h ε hε ↦ (h (ε / c) (div_pos hε hc)).mono fun y hy ↦ ?_⟩
  · have hm := mul_le_mul_of_nonneg_left hy (inv_pos.mpr hc).le; simp only [smul_apply, smul_eq_mul]
    rwa [show c⁻¹ * (c * f x + ξ (y - x) - c * ε * ‖y - x‖) =
      f x + c⁻¹ * ξ (y - x) - ε * ‖y - x‖ by field_simp [hc.ne'], inv_mul_cancel_left₀ hc.ne'] at hm
  · have hm := mul_le_mul_of_nonneg_left hy hc.le; simp only [smul_apply, smul_eq_mul] at hm
    rwa [show c * (f x + c⁻¹ * ξ (y - x) - ε / c * ‖y - x‖) =
      c * f x + ξ (y - x) - ε * ‖y - x‖ by field_simp [hc.ne']] at hm

/-- Positive scalar-multiplication rule for `VariationalAnalysis.limitingSubdiff`. -/
theorem mem_limitingSubdiff_const_mul_iff {f : E → ℝ} {c : ℝ} (hc : 0 < c) {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ limitingSubdiff (fun u ↦ ((c * f u : ℝ) : EReal)) x ↔
      c⁻¹ • ξ ∈ limitingSubdiff (fun u ↦ (f u : EReal)) x := by
  have mp : ∀ {g : E → ℝ} {a : ℝ} (_ : 0 < a) {ζ : E →L[ℝ] ℝ},
      ζ ∈ limitingSubdiff (fun u ↦ ((a * g u : ℝ) : EReal)) x →
      a⁻¹ • ζ ∈ limitingSubdiff (fun u ↦ (g u : EReal)) x :=
    fun {g a} ha {ζ} ⟨_, _, u, η, hmem, hu, hval, hη⟩ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u,
      fun n ↦ a⁻¹ • η n, fun n ↦ (mem_frechetSubdiff_const_mul_iff ha).mp (hmem n), hu,
      by simpa only [EReal.toReal_coe, inv_mul_cancel_left₀ ha.ne'] using
        (by simpa only [EReal.toReal_coe] using hval :
          Tendsto (fun n ↦ a * g (u n)) atTop (𝓝 (a * g x))).const_mul a⁻¹, hη.const_smul a⁻¹⟩
  exact ⟨mp hc, fun h ↦ by
    have h' := mp (g := fun u ↦ c * f u) (inv_pos.mpr hc)
      (by simpa only [inv_mul_cancel_left₀ hc.ne'] using h)
    rwa [inv_inv, smul_inv_smul₀ hc.ne'] at h'⟩

/-- Positive scalar-multiplication equivalence `c • ξ ∈ ∂(c * f)(x) ↔ ξ ∈ ∂f(x)` for `c > 0`. -/
theorem smul_mem_limitingSubdiff_const_mul_iff {f : E → ℝ} {c : ℝ} (hc : 0 < c) {x : E}
    {ξ : E →L[ℝ] ℝ} :
    c • ξ ∈ limitingSubdiff (fun u ↦ ((c * f u : ℝ) : EReal)) x ↔
      ξ ∈ limitingSubdiff (fun u ↦ (f u : EReal)) x := by
  rw [mem_limitingSubdiff_const_mul_iff hc, inv_smul_smul₀ hc.ne']
end ConstMul

/-- Exact limiting subdifferential of `u ↦ c * lpNorm p u` at `w ≠ 0` for `c > 0`, `1 ≤ p`
(Eq. (31)–(33), `FITS3-group.tex`, lines 1234–1255). -/
theorem mem_limitingSubdiff_const_mul_lpNorm_iff {ι : Type*} [Fintype ι] {c p : ℝ}
    (hc : 0 < c) (hp : 1 ≤ p) {w g : EuclideanSpace ℝ ι} (hw : w ≠ 0) :
    innerSL ℝ g ∈ limitingSubdiff
      (fun u : EuclideanSpace ℝ ι ↦ ((c * lpNorm p (fun j ↦ u j) : ℝ) : EReal)) w ↔
    (1 < p ∧ g = c • lpNormGrad p w) ∨
      (p = 1 ∧ ∀ j : ι, (w j ≠ 0 → g j = c * Real.sign (w j)) ∧ (w j = 0 → |g j| ≤ c)) := by
  rw [mem_limitingSubdiff_const_mul_iff hc, ← map_smul]
  rcases lt_or_eq_of_le hp with hgt | rfl
  · rw [limitingSubdiff_lpNorm_of_gt_one hgt hw, Set.mem_singleton_iff, innerSL_inj]
    refine ⟨fun h ↦ Or.inl ⟨hgt, by rw [← smul_inv_smul₀ hc.ne' g, h]⟩, ?_⟩
    rintro (⟨_, rfl⟩ | ⟨heq, _⟩) <;> first | exact inv_smul_smul₀ hc.ne' _ | linarith
  · rw [mem_limitingSubdiff_lpNorm_one_iff, scale_lpNorm_one_cond_iff hc]; simp
end LpSubdiff

/-! ### Composite Regularizer Subdifferential -/

section RegLpSubdiff
variable {ι : Type*} [Fintype ι]

/-- Explicit coordinatewise predicate characterizing `∂(ψ ∘ ‖·‖_p)(w)`. -/
def MemRegLpSubdiff (p : ℝ) (ψ : ℝ → ℝ) (w g : EuclideanSpace ℝ ι) : Prop :=
  w = 0 ∨ (w ≠ 0 ∧ ((1 < p ∧ g = deriv ψ (lpNorm p (fun j ↦ w j)) • lpNormGrad p w) ∨
    (p = 1 ∧ ∀ j : ι, (w j ≠ 0 → g j = deriv ψ (lpNorm 1 (fun k ↦ w k)) * Real.sign (w j)) ∧
      (w j = 0 → |g j| ≤ deriv ψ (lpNorm 1 (fun k ↦ w k))))))

/-- Definitional unfolding of `MemRegLpSubdiff`. -/
theorem memRegLpSubdiff_def (p : ℝ) (ψ : ℝ → ℝ) (w g : EuclideanSpace ℝ ι) :
    MemRegLpSubdiff p ψ w g =
      (w = 0 ∨ (w ≠ 0 ∧ ((1 < p ∧ g = deriv ψ (lpNorm p (fun j ↦ w j)) • lpNormGrad p w) ∨
        (p = 1 ∧ ∀ j : ι, (w j ≠ 0 → g j = deriv ψ (lpNorm 1 (fun k ↦ w k)) * Real.sign (w j)) ∧
          (w j = 0 → |g j| ≤ deriv ψ (lpNorm 1 (fun k ↦ w k))))))) := by rfl

/-- Simplification equivalence for `MemRegLpSubdiff`. -/
@[simp, grind =]
theorem memRegLpSubdiff_iff {p : ℝ} {ψ : ℝ → ℝ} {w g : EuclideanSpace ℝ ι} :
    MemRegLpSubdiff p ψ w g ↔
      w = 0 ∨ (w ≠ 0 ∧ ((1 < p ∧ g = deriv ψ (lpNorm p (fun j ↦ w j)) • lpNormGrad p w) ∨
        (p = 1 ∧ ∀ j : ι, (w j ≠ 0 → g j = deriv ψ (lpNorm 1 (fun k ↦ w k)) * Real.sign (w j)) ∧
          (w j = 0 → |g j| ≤ deriv ψ (lpNorm 1 (fun k ↦ w k)))))) := by rfl

private lemma exists_pos_const_mul_norm_le_lpNorm {p : ℝ} (hp : 1 ≤ p) :
    ∃ c > (0 : ℝ), ∀ u : EuclideanSpace ℝ ι, c * ‖u‖ ≤ lpNorm p (fun j ↦ u j) := by
  have hp0 : 0 < p := by linarith
  rcases le_or_gt p 2 with hp2 | hp2
  · exact ⟨1, zero_lt_one, fun u ↦ by
      rw [one_mul, ← lpNorm_two_eq_norm]; exact lpNorm_le_of_le hp0 hp2 _⟩
  · rcases isEmpty_or_nonempty ι with _ | _
    · exact ⟨1, zero_lt_one, fun u ↦ by
        rw [Subsingleton.elim u 0]; simpa using lpNorm_nonneg p (fun _ : ι ↦ (0 : ℝ))⟩
    · let M : ℝ := (Fintype.card ι : ℝ) ^ (1 / 2 - 1 / p)
      have hM : 0 < M := Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _
      refine ⟨M⁻¹, inv_pos.mpr hM, fun u ↦ (mul_le_mul_of_nonneg_left
        (show ‖u‖ ≤ M * lpNorm p (fun j ↦ u j) by
          rw [← lpNorm_two_eq_norm]; exact lpNorm_le_card_rpow_mul (by norm_num) hp2.le _)
        (inv_pos.mpr hM).le).trans_eq (inv_mul_cancel_left₀ hM.ne' _)⟩
private lemma mem_frechetSubdiff_reg_lpNorm_zero {p : ℝ} (hp : 1 ≤ p)
    {ψ : ℝ → ℝ} (hψ : IsRegularizer ψ) (g : EuclideanSpace ℝ ι) :
    innerSL ℝ g ∈ frechetSubdiff
      (fun u : EuclideanSpace ℝ ι ↦ (ψ (lpNorm p (fun j ↦ u j)) : EReal)) 0 := by
  have hp0 : 0 < p := by linarith
  rw [mem_frechetSubdiff_coe_iff]; intro ε hε
  obtain ⟨c, hc, hcp⟩ := exists_pos_const_mul_norm_le_lpNorm (ι := ι) hp
  let K : ℝ := (‖g‖ + 1) / c
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (tendsto_atTop.mp hψ.deriv_tendsto_atTop K))
  have hlp_zero : lpNorm p (fun _ : ι ↦ (0 : ℝ)) = 0 := lpNorm_zero hp0
  filter_upwards [(((continuous_lpNorm hp0).comp
    (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))).continuousAt (x := 0)).eventually
      (show ∀ᶠ y : ℝ in 𝓝 (lpNorm p (fun j : ι ↦ (0 : EuclideanSpace ℝ ι) j)), y < δ by
        rw [show (fun j : ι ↦ (0 : EuclideanSpace ℝ ι) j) = 0 from rfl, lpNorm_zero hp0]
        exact Iio_mem_nhds hδ)] with u hu
  simp only [PiLp.zero_apply, hlp_zero, hψ.map_zero, zero_add, sub_zero, innerSL_apply_apply]
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [hlp_zero, hψ.map_zero]
  · let t : ℝ := lpNorm p (fun j ↦ u j)
    have ht_pos : 0 < t := (lpNorm_pos_iff hp0).mpr (fun_ne_zero_of_ne_zero hu0)
    have hK_le := hball (by rw [Real.dist_0_eq_abs, abs_of_pos ht_pos]; exact hu) ht_pos
    have htan := hψ.le_add_deriv_mul ht_pos (le_refl 0); rw [hψ.map_zero] at htan
    have hlb : (‖g‖ + 1) * ‖u‖ ≤ ψ t := calc
      (‖g‖ + 1) * ‖u‖ = K * (c * ‖u‖) := by dsimp [K]; field_simp [hc.ne']
      _ ≤ K * t := mul_le_mul_of_nonneg_left (hcp u) (by dsimp [K]; positivity)
      _ ≤ t * deriv ψ t := by rw [mul_comm K t]; exact mul_le_mul_of_nonneg_left hK_le ht_pos.le
      _ ≤ ψ t := by linarith
    linarith [real_inner_le_norm g u, mul_nonneg hε.le (norm_nonneg u), norm_nonneg u]
private lemma frechetSubdiff_reg_lpNorm_one_eq_mul {ψ : ℝ → ℝ} (hψ : IsRegularizer ψ)
    {w : EuclideanSpace ℝ ι} (hw : w ≠ 0) :
    frechetSubdiff (fun u : EuclideanSpace ℝ ι ↦ (ψ (lpNorm 1 (fun j ↦ u j)) : EReal)) w =
    frechetSubdiff (fun u : EuclideanSpace ℝ ι ↦
      ((deriv ψ (lpNorm 1 (fun j ↦ w j)) * lpNorm 1 (fun j ↦ u j) : ℝ) : EReal)) w := by
  let N : EuclideanSpace ℝ ι → ℝ := fun u ↦ lpNorm 1 (fun j ↦ u j)
  let t₀ : ℝ := N w; let c : ℝ := deriv ψ t₀; let L : ℝ := √(Fintype.card ι : ℝ) + 1
  have ht₀ : 0 < t₀ := (lpNorm_pos_iff zero_lt_one).mpr (fun_ne_zero_of_ne_zero hw)
  have hL : 0 < L := by positivity
  have hN_cont : Continuous N :=
    (continuous_lpNorm zero_lt_one).comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))
  have hN_lip : ∀ u : EuclideanSpace ℝ ι, |N u - N w| ≤ L * ‖u - w‖ := fun u ↦
    (abs_lpNorm_sub_le (p := 1) le_rfl (fun j ↦ u j) (fun j ↦ w j)).trans
      ((show lpNorm 1 (fun j ↦ (u - w) j) ≤ √(Fintype.card ι : ℝ) * ‖u - w‖ by
        simpa only [lpNorm_two_eq_norm] using lpNorm_one_le_sqrt_mul_lpNorm_two (fun j ↦ (u - w) j)
      ).trans (by dsimp [L]; nlinarith [norm_nonneg (u - w)]))
  have happrox : ∀ ε > (0 : ℝ), ∀ᶠ u in 𝓝 w, |ψ (N u) - ψ t₀ - c * (N u - t₀)| ≤ ε * ‖u - w‖ :=
    fun ε hε ↦ ((hN_cont.continuousAt (x := w)).eventually
      (((hψ.differentiableAt ht₀).hasDerivAt).isLittleO.bound (div_pos hε hL))).mono fun u hu ↦ by
        simp only [Real.norm_eq_abs, smul_eq_mul] at hu; rw [mul_comm (N u - t₀)] at hu
        exact hu.trans ((mul_le_mul_of_nonneg_left (hN_lip u) (div_pos hε hL).le).trans_eq
          (by field_simp [hL.ne']))
  ext ξ; rw [mem_frechetSubdiff_coe_iff, mem_frechetSubdiff_coe_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩ <;>
    filter_upwards [h (ε / 2) (half_pos hε), happrox (ε / 2) (half_pos hε)] with u hu ha <;>
    have hpair := abs_le.mp ha <;> dsimp only [N, t₀, c] at hpair ⊢ <;> linarith
private lemma reg_lpNorm_contDiffAt_hasFDerivAt {p : ℝ} (hp : 1 < p) {ψ : ℝ → ℝ}
    (hψ : IsRegularizer ψ) {w : EuclideanSpace ℝ ι} (hw : w ≠ 0) :
    ContDiffAt ℝ 1 (fun u : EuclideanSpace ℝ ι ↦ ψ (lpNorm p (fun j ↦ u j))) w ∧
      HasFDerivAt (fun u : EuclideanSpace ℝ ι ↦ ψ (lpNorm p (fun j ↦ u j)))
        (innerSL ℝ (deriv ψ (lpNorm p (fun j ↦ w j)) • lpNormGrad p w)) w := by
  have hlp_pos : 0 < lpNorm p (fun j ↦ w j) :=
    (lpNorm_pos_iff (by linarith)).mpr (fun_ne_zero_of_ne_zero hw)
  exact ⟨((hψ.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (Ioi_mem_nhds hlp_pos)).comp w (contDiffAt_lpNorm hp hw),
    (((hψ.differentiableAt hlp_pos).hasDerivAt).comp_hasFDerivAt w
      (hasFDerivAt_lpNorm hp hw)).congr_fderiv (map_smul (innerSL ℝ) _ _).symm⟩

/-- Exact characterization of `frechetSubdiff` of `u ↦ ψ (lpNorm p u)`. -/
theorem mem_frechetSubdiff_reg_lpNorm_iff {p : ℝ} (hp : 1 ≤ p) (ψ : ℝ → ℝ)
    (hψ : IsRegularizer ψ) {w g : EuclideanSpace ℝ ι} :
    innerSL ℝ g ∈ frechetSubdiff
      (fun u : EuclideanSpace ℝ ι ↦ (ψ (lpNorm p (fun j ↦ u j)) : EReal)) w ↔
    MemRegLpSubdiff p ψ w g := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [mem_frechetSubdiff_reg_lpNorm_zero hp hψ g]
  · rcases lt_or_eq_of_le hp with hgt | rfl
    · obtain ⟨hc, hf⟩ := reg_lpNorm_contDiffAt_hasFDerivAt hgt hψ hw
      rw [frechetSubdiff_coe_eq_singleton_of_contDiffAt hc hf, Set.mem_singleton_iff, innerSL_inj,
        memRegLpSubdiff_iff]; simp [hw, hgt, hgt.ne']
    · have hc_pos := hψ.deriv_pos ((lpNorm_pos_iff zero_lt_one).mpr (fun_ne_zero_of_ne_zero hw))
      rw [frechetSubdiff_reg_lpNorm_one_eq_mul hψ hw, mem_frechetSubdiff_const_mul_iff hc_pos,
        ← map_smul, mem_frechetSubdiff_lpNorm_one_iff, scale_lpNorm_one_cond_iff hc_pos,
        memRegLpSubdiff_iff]; simp [hw]

/-- Exact characterization of `limitingSubdiff` of `u ↦ ψ (lpNorm p u)`. -/
theorem mem_limitingSubdiff_reg_lpNorm_iff {p : ℝ} (hp : 1 ≤ p) (ψ : ℝ → ℝ)
    (hψ : IsRegularizer ψ) {w g : EuclideanSpace ℝ ι} :
    innerSL ℝ g ∈ limitingSubdiff
      (fun u : EuclideanSpace ℝ ι ↦ (ψ (lpNorm p (fun j ↦ u j)) : EReal)) w ↔
    MemRegLpSubdiff p ψ w g := by
  refine ⟨fun h ↦ ?_, fun h ↦ frechetSubdiff_subset_limitingSubdiff _ _
    ((mem_frechetSubdiff_reg_lpNorm_iff hp ψ hψ).mpr h)⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rcases lt_or_eq_of_le hp with hgt | rfl
    · obtain ⟨hc, hf⟩ := reg_lpNorm_contDiffAt_hasFDerivAt hgt hψ hw
      rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt hc, hf.fderiv,
        Set.mem_singleton_iff, innerSL_inj] at h
      exact memRegLpSubdiff_iff.mpr (Or.inr ⟨hw, Or.inl ⟨hgt, h⟩⟩)
    · rcases h with ⟨_, _, u, η, hmem, hu, _, hη⟩
      obtain ⟨gn, hinner, hgn⟩ := exists_dual_seq_tendsto hη
      have hderiv_lim : Tendsto (fun n ↦ deriv ψ (lpNorm 1 (fun k ↦ u n k))) atTop
          (𝓝 (deriv ψ (lpNorm 1 (fun k ↦ w k)))) :=
        ((hψ.continuousOn_deriv.continuousAt (Ioi_mem_nhds
          ((lpNorm_pos_iff zero_lt_one).mpr (fun_ne_zero_of_ne_zero hw)))).tendsto).comp
          ((((continuous_lpNorm zero_lt_one).comp
            (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))).tendsto w).comp hu)
      have hev_ne : ∀ᶠ n in atTop, u n ≠ 0 := hu.eventually (isOpen_ne.mem_nhds hw)
      refine memRegLpSubdiff_iff.mpr (Or.inr ⟨hw, Or.inr ⟨rfl,
        coord_sign_box_of_tendsto hu hgn hderiv_lim
          (hev_ne.mono fun n hun ↦ (hψ.deriv_pos
            ((lpNorm_pos_iff zero_lt_one).mpr (fun_ne_zero_of_ne_zero hun))).le)
          (hev_ne.mono fun n hun ↦ ?_)⟩⟩)
      rcases memRegLpSubdiff_iff.mp ((mem_frechetSubdiff_reg_lpNorm_iff le_rfl ψ hψ).mp
        (by rw [hinner n]; exact hmem n)) with h0 | ⟨_, ⟨hlt, _⟩ | ⟨_, hcoord⟩⟩ <;>
        first | exact absurd h0 hun | linarith | exact hcoord
end RegLpSubdiff

/-! ### Separable `Pi`-Sum Exactness, Objective Subdifferential, and Lyapunov Transfer -/

section PiSum
private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, EReal.coe_add, ih, Finset.sum_cons]
private lemma ereal_coe_sum_pi {ι : Type*} [Fintype ι] {F : ι → Type*} (f : ∀ i, F i → ℝ) :
    (fun y : ∀ i, F i ↦ ((∑ i : ι, f i (y i) : ℝ) : EReal)) =
      fun y : ∀ i, F i ↦ ∑ i : ι, (f i (y i) : EReal) :=
  funext fun y ↦ ereal_coe_finset_sum Finset.univ (fun i ↦ f i (y i))

variable {ι : Type*} [Fintype ι] {F : ι → Type*}
  [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

private lemma mem_frechetSubdiff_single_of_sum_pi [DecidableEq ι]
    {f : ∀ i, F i → ℝ} {x : ∀ i, F i} {ω : (∀ i, F i) →L[ℝ] ℝ}
    (h : ω ∈ frechetSubdiff (fun y : ∀ i, F i ↦ ((∑ i : ι, f i (y i) : ℝ) : EReal)) x) (i : ι) :
    ω.comp (ContinuousLinearMap.single ℝ F i) ∈ frechetSubdiff (fun v ↦ (f i v : EReal)) (x i) := by
  rw [mem_frechetSubdiff_coe_iff] at h ⊢; intro ε hε
  let upd : F i → (∀ j, F j) := Function.update x i
  have hupd_cont : Continuous upd := continuous_pi fun j ↦ by
    rcases eq_or_ne j i with rfl | hj
    · simpa only [upd, Function.update_self] using continuous_id'
    · simpa only [upd, Function.update_of_ne hj] using continuous_const
  filter_upwards [(hupd_cont.continuousAt (x := x i)).eventually
    (by dsimp only [upd]; rw [Function.update_eq_self]; exact h ε hε)] with v hv
  have hdiff : upd v - x = ContinuousLinearMap.single ℝ F i (v - x i) := by
    ext j; rcases eq_or_ne j i with rfl | hj <;> simp [upd, ContinuousLinearMap.single_apply, *]
  have hnorm : ‖upd v - x‖ = ‖v - x i‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
      rcases eq_or_ne j i with rfl | hj <;> simp [upd, *])
    (by simpa [upd] using norm_le_pi_norm (upd v - x) i)
  have hsum : (∑ j : ι, f j (upd v j)) - ∑ j : ι, f j (x j) = f i v - f i (x i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hji ↦ by simp [upd, hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [upd]
  rw [hnorm, hdiff] at hv
  change f i (x i) + ω (ContinuousLinearMap.single ℝ F i (v - x i)) - ε * ‖v - x i‖ ≤ f i v
  linarith
private lemma sum_proj_comp_single [DecidableEq ι] (ξ : ∀ i, F i →L[ℝ] ℝ) (i : ι) :
    (∑ j : ι, (ξ j).comp (ContinuousLinearMap.proj (R := ℝ) (φ := F) j)).comp
      (ContinuousLinearMap.single ℝ F i) = ξ i := by
  ext v; simp only [ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.single_apply]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp

/-- Exact separable `Pi`-sum rule for `VariationalAnalysis.frechetSubdiff` on `∀ i : ι, F i`. -/
theorem mem_frechetSubdiff_sum_pi_coe_iff {f : ∀ i, F i → ℝ} {x : ∀ i, F i}
    {ξ : ∀ i, F i →L[ℝ] ℝ} :
    (∑ i : ι, (ξ i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := F) i)) ∈
      frechetSubdiff (fun y : ∀ i, F i ↦ ((∑ i : ι, f i (y i) : ℝ) : EReal)) x ↔
    ∀ i : ι, ξ i ∈ frechetSubdiff (fun v ↦ (f i v : EReal)) (x i) :=
  ⟨fun h i ↦ by classical
      simpa only [sum_proj_comp_single] using mem_frechetSubdiff_single_of_sum_pi h i,
    fun h ↦ by rw [ereal_coe_sum_pi]; exact mem_frechetSubdiff_sum_pi h⟩

/-- Exact separable `Pi`-sum rule for `VariationalAnalysis.limitingSubdiff` of continuous
real-valued summands on `∀ i : ι, F i`. -/
theorem mem_limitingSubdiff_sum_pi_coe_iff {f : ∀ i, F i → ℝ} (hf : ∀ i, Continuous (f i))
    {x : ∀ i, F i} {ξ : ∀ i, F i →L[ℝ] ℝ} :
    (∑ i : ι, (ξ i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := F) i)) ∈
      limitingSubdiff (fun y : ∀ i, F i ↦ ((∑ i : ι, f i (y i) : ℝ) : EReal)) x ↔
    ∀ i : ι, ξ i ∈ limitingSubdiff (fun v ↦ (f i v : EReal)) (x i) :=
  ⟨fun ⟨_, _, u, η, hmem, hu, _, hη⟩ i ↦ by classical
    let s : F i →L[ℝ] (∀ k, F k) := ContinuousLinearMap.single ℝ F i
    have hcont : Continuous (fun ω : (∀ k, F k) →L[ℝ] ℝ ↦ ω.comp s) :=
      ((ContinuousLinearMap.compL ℝ (F i) (∀ k, F k) ℝ).flip s).continuous
    have hui : Tendsto (fun n ↦ u n i) atTop (𝓝 (x i)) := (tendsto_pi_nhds.mp hu) i
    have hηi : Tendsto (fun n ↦ (η n).comp s) atTop (𝓝 (ξ i)) := by
      have hlim := (hcont.tendsto
        (∑ j : ι, (ξ j).comp (ContinuousLinearMap.proj (R := ℝ) (φ := F) j))).comp hη
      rwa [sum_proj_comp_single ξ i] at hlim
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun n ↦ u n i, fun n ↦ (η n).comp s,
      fun n ↦ mem_frechetSubdiff_single_of_sum_pi (hmem n) i, hui,
      by simpa only [EReal.toReal_coe] using
        (show Tendsto (fun n ↦ f i (u n i)) atTop (𝓝 (f i (x i))) from
          ((hf i).tendsto (x i)).comp hui), hηi⟩,
    fun h ↦ by rw [ereal_coe_sum_pi]; exact mem_limitingSubdiff_sum_pi h⟩
end PiSum

section ObjectiveAndLyapunov
variable {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m))

/-- Exact coordinatewise characterization of `limitingSubdiff` of `objective`
(`FITS3-group.tex`, lines 392–398). -/
theorem mem_limitingSubdiff_objective_iff {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) {x ν : EuclideanSpace ℝ (Fin n)} :
    innerSL ℝ ν ∈ limitingSubdiff (fun u ↦ (objective G A b α p ψ u : EReal)) x ↔
    ∀ i : Fin r,
      MemRegLpSubdiff p ψ (G.restrictGroup i x)
        (α⁻¹ • G.restrictGroup i (ν - Aᵀ.toEuclideanLin (A.toEuclideanLin x - b))) := by
  have hp0 : 0 < p := by linarith
  rw [show (fun u ↦ (objective G A b α p ψ u : EReal)) =
      fun u ↦ ((α * ∑ i : Fin r, ψ (groupLpNorm G p u i) : ℝ) : EReal) +
        (((1 / 2 : ℝ) * ‖A.toEuclideanLin u - b‖ ^ 2 : ℝ) : EReal) from
      funext fun u ↦ by rw [objective_def, add_comm, EReal.coe_add],
    mem_limitingSubdiff_add_coe_iff_of_contDiffAt (contDiff_leastSquares (k := 1) A b).contDiffAt,
    (hasFDerivAt_leastSquares A b x).fderiv, ← map_sub, mem_limitingSubdiff_const_mul_iff hα,
    ← map_smul]
  let w : EuclideanSpace ℝ (Fin n) := α⁻¹ • (ν - Aᵀ.toEuclideanLin (A.toEuclideanLin x - b))
  let φ : (∀ i : Fin r, EuclideanSpace ℝ (G.group i)) → EReal :=
    fun y ↦ ((∑ i : Fin r, ψ (lpNorm p (fun j ↦ y i j)) : ℝ) : EReal)
  have hcomp_fun : (fun u : EuclideanSpace ℝ (Fin n) ↦
      ((∑ i : Fin r, ψ (groupLpNorm G p u i) : ℝ) : EReal)) = φ ∘ G.blockEquiv := funext fun u ↦ by
    dsimp only [Function.comp_apply, φ]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [groupLpNorm_def, G.blockEquiv_apply]; simp only [G.restrictGroup_apply]
  let ζ : (∀ i : Fin r, EuclideanSpace ℝ (G.group i)) →L[ℝ] ℝ :=
    ∑ i : Fin r, (innerSL ℝ (G.restrictGroup i w)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin r ↦ EuclideanSpace ℝ (G.group i)) i)
  have hζ_eq : ζ.comp (G.blockEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ]
      (∀ i : Fin r, EuclideanSpace ℝ (G.group i))) = innerSL ℝ w :=
    ContinuousLinearMap.ext fun v ↦ by
      simp only [ContinuousLinearMap.comp_apply, ζ, sum_apply, ContinuousLinearMap.proj_apply,
        innerSL_apply_apply, ContinuousLinearEquiv.coe_coe, G.blockEquiv_apply]
      exact (G.inner_eq_sum_group w v).symm
  rw [hcomp_fun, ← hζ_eq, mem_limitingSubdiff_comp_continuousLinearEquiv G.blockEquiv]
  change ζ ∈ limitingSubdiff φ (G.blockEquiv x) ↔ _
  rw [mem_limitingSubdiff_sum_pi_coe_iff
    (f := fun (i : Fin r) (v : EuclideanSpace ℝ (G.group i)) ↦ ψ (lpNorm p (fun j ↦ v j)))
    fun i ↦ hψ.continuousOn.comp_continuous
      ((continuous_lpNorm hp0).comp (PiLp.continuous_ofLp 2 (fun _ : G.group i ↦ ℝ)))
      (fun v ↦ lpNorm_nonneg p _)]
  exact forall_congr' fun i ↦ by
    rw [G.blockEquiv_apply, mem_limitingSubdiff_reg_lpNorm_iff hp ψ hψ]
    simp only [w, G.restrictGroup_smul]

/-- Constructor for limiting subgradients of `objective` from groupwise regularizer subgradients. -/
theorem mem_limitingSubdiff_objective_of_group {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) (ψ : ℝ → ℝ)
    (hψ : IsRegularizer ψ) {x : EuclideanSpace ℝ (Fin n)}
    {g : ∀ i : Fin r, EuclideanSpace ℝ (G.group i)}
    (hg : ∀ i : Fin r, MemRegLpSubdiff p ψ (G.restrictGroup i x) (g i)) :
    innerSL ℝ (Aᵀ.toEuclideanLin (A.toEuclideanLin x - b) + α • G.blockEquiv.symm g) ∈
      limitingSubdiff (fun u ↦ (objective G A b α p ψ u : EReal)) x := by
  rw [mem_limitingSubdiff_objective_iff G A b hα hp ψ hψ]; intro i
  rw [add_sub_cancel_left, G.restrictGroup_smul, inv_smul_smul₀ hα.ne',
    ← G.blockEquiv_apply (G.blockEquiv.symm g), G.blockEquiv.apply_symm_apply]; exact hg i

/-- First-order limiting-subdifferential stationarity `0 ∈ ∂ℰ(x)` of `objective`. -/
def IsStationaryPoint (α p : ℝ) (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∈
    limitingSubdiff (fun u ↦ (objective G A b α p ψ u : EReal)) x

/-- Definitional unfolding of `IsStationaryPoint`. -/
theorem isStationaryPoint_def (α p : ℝ) (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsStationaryPoint G A b α p ψ x = ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∈
      limitingSubdiff (fun u ↦ (objective G A b α p ψ u : EReal)) x) := by rfl

/-- Groupwise coordinate characterization of `IsStationaryPoint`. -/
theorem isStationaryPoint_iff_group {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) (ψ : ℝ → ℝ)
    (hψ : IsRegularizer ψ) {x : EuclideanSpace ℝ (Fin n)} :
    IsStationaryPoint G A b α p ψ x ↔
      ∀ i : Fin r, MemRegLpSubdiff p ψ (G.restrictGroup i x)
        ((-α⁻¹) • G.restrictGroup i (Aᵀ.toEuclideanLin (A.toEuclideanLin x - b))) := by
  rw [isStationaryPoint_def, ← map_zero (innerSL ℝ),
    mem_limitingSubdiff_objective_iff G A b hα hp ψ hψ]
  exact forall_congr' fun i ↦ by
    rw [G.restrictGroup_sub, G.restrictGroup_zero, zero_sub, smul_neg, neg_smul]

/-- Fermat necessary condition: every local minimizer of `objective` is a stationary point. -/
theorem isStationaryPoint_of_isLocalMin (α p : ℝ) (ψ : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hmin : IsLocalMin (objective G A b α p ψ) x) : IsStationaryPoint G A b α p ψ x :=
  zero_mem_limitingSubdiff_of_isLocalMin (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    (hmin.mono fun _ hu ↦ EReal.coe_le_coe_iff.mpr hu)

private lemma hasFDerivAt_lyapunovQuad (c : ℝ) (x u : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (c / 2) * ‖q.1 - q.2‖ ^ 2)
      ((innerSL ℝ (c • (x - u))).comp (.fst ℝ _ _) +
        (innerSL ℝ (-(c • (x - u)))).comp (.snd ℝ _ _)) (x, u) := by
  let E := EuclideanSpace ℝ (Fin n)
  refine ((((ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E).hasFDerivAt).norm_sq
    ).const_mul (c / 2)).congr_fderiv (ContinuousLinearMap.ext fun ⟨h₁, h₂⟩ ↦ by
      simp only [smul_apply, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_apply, innerSL_apply_apply,
        smul_eq_mul, inner_sub_right, inner_smul_left, inner_neg_left, conj_trivial]; ring)
private lemma contDiff_lyapunovQuad (c : ℝ) :
    ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (c / 2) * ‖q.1 - q.2‖ ^ 2) :=
  contDiff_const.mul ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) _ -
    ContinuousLinearMap.snd ℝ _ _).contDiff.norm_sq ℝ)

section Lyapunov
variable (α p : ℝ) (ψ : ℝ → ℝ) (β ε : ℝ)

/-- Exact limiting subdifferential characterization of `lyapunovH` on `ℝⁿ × ℝⁿ`. -/
theorem mem_limitingSubdiff_lyapunovH_iff {x u v_x v_u : EuclideanSpace ℝ (Fin n)} :
    (innerSL ℝ v_x).comp (.fst ℝ _ _) + (innerSL ℝ v_u).comp (.snd ℝ _ _) ∈
      limitingSubdiff (fun q ↦ (lyapunovH G A b α p ψ β ε q : EReal)) (x, u) ↔
    innerSL ℝ (v_x - (β * (1 - ε)) • (x - u)) ∈
      limitingSubdiff (fun z ↦ (objective G A b α p ψ z : EReal)) x ∧
      v_u = -((β * (1 - ε)) • (x - u)) := by
  let c : ℝ := β * (1 - ε)
  rw [show (fun q ↦ (lyapunovH G A b α p ψ β ε q : EReal)) =
      fun q ↦ (objective G A b α p ψ q.1 : EReal) + (((c / 2) * ‖q.1 - q.2‖ ^ 2 : ℝ) : EReal) from
      funext fun q ↦ by rw [lyapunovH_def, EReal.coe_add],
    mem_limitingSubdiff_add_coe_iff_of_contDiffAt (contDiff_lyapunovQuad c).contDiffAt,
    (hasFDerivAt_lyapunovQuad c x u).fderiv,
    mem_limitingSubdiff_comp_fst_iff (φ₁ := fun z ↦ (objective G A b α p ψ z : EReal))]
  let D := ((innerSL ℝ v_x).comp (.fst ℝ _ _) + (innerSL ℝ v_u).comp (.snd ℝ _ _)) -
    ((innerSL ℝ (c • (x - u))).comp (.fst ℝ _ _) + (innerSL ℝ (-(c • (x - u)))).comp (.snd ℝ _ _))
  change D.comp (.inl ℝ _ _) ∈ _ ∧ D.comp (.inr ℝ _ _) = 0 ↔ _
  rw [show D.comp (.inl ℝ _ _) = innerSL ℝ (v_x - c • (x - u)) by ext h; simp [D],
    show D.comp (.inr ℝ _ _) = innerSL ℝ (v_u - -(c • (x - u))) by ext h; simp [D],
    ← map_zero (innerSL ℝ), innerSL_inj, sub_eq_zero]

/-- Forward transfer of `ν ∈ ∂ℰ(x)` to `lyapunovH` at `(x, u)`. -/
theorem mem_limitingSubdiff_lyapunovH_of_objective {x u ν : EuclideanSpace ℝ (Fin n)}
    (hν : innerSL ℝ ν ∈ limitingSubdiff (fun z ↦ (objective G A b α p ψ z : EReal)) x) :
    (innerSL ℝ (ν + (β * (1 - ε)) • (x - u))).comp (.fst ℝ _ _) +
      (innerSL ℝ (-((β * (1 - ε)) • (x - u)))).comp (.snd ℝ _ _) ∈
      limitingSubdiff (fun q ↦ (lyapunovH G A b α p ψ β ε q : EReal)) (x, u) :=
  (mem_limitingSubdiff_lyapunovH_iff G A b α p ψ β ε).mpr
    ⟨by simpa only [add_sub_cancel_right] using hν, rfl⟩

/-- Exact limiting subdifferential characterization of `lyapunovHWithLp`. -/
theorem mem_limitingSubdiff_lyapunovHWithLp_iff {x u v_x v_u : EuclideanSpace ℝ (Fin n)} :
    innerSL ℝ (WithLp.toLp 2 (v_x, v_u)) ∈
      limitingSubdiff (fun q ↦ (lyapunovHWithLp G A b α p ψ β ε q : EReal))
        (WithLp.toLp 2 (x, u)) ↔
    innerSL ℝ (v_x - (β * (1 - ε)) • (x - u)) ∈
      limitingSubdiff (fun z ↦ (objective G A b α p ψ z : EReal)) x ∧
      v_u = -((β * (1 - ε)) • (x - u)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let e : WithLp 2 (E × E) ≃L[ℝ] E × E := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  have hlin : ((innerSL ℝ v_x).comp (.fst ℝ E E) + (innerSL ℝ v_u).comp (.snd ℝ E E)).comp
      (e : WithLp 2 (E × E) →L[ℝ] E × E) = innerSL ℝ (WithLp.toLp 2 (v_x, v_u)) :=
    ContinuousLinearMap.ext fun q ↦ by
      simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', innerSL_apply_apply, WithLp.prod_inner_apply]; rfl
  rw [show (fun q ↦ (lyapunovHWithLp G A b α p ψ β ε q : EReal)) =
      (fun q ↦ (lyapunovH G A b α p ψ β ε q : EReal)) ∘ e from
      funext fun q ↦ by rw [Function.comp_apply, lyapunovHWithLp_def]; rfl,
    ← hlin, mem_limitingSubdiff_comp_continuousLinearEquiv e]
  exact mem_limitingSubdiff_lyapunovH_iff G A b α p ψ β ε

/-- Forward transfer of `ν ∈ ∂ℰ(x)` to `lyapunovHWithLp`. -/
theorem mem_limitingSubdiff_lyapunovHWithLp_of_objective {x u ν : EuclideanSpace ℝ (Fin n)}
    (hν : innerSL ℝ ν ∈ limitingSubdiff (fun z ↦ (objective G A b α p ψ z : EReal)) x) :
    innerSL ℝ (WithLp.toLp 2 (ν + (β * (1 - ε)) • (x - u), -((β * (1 - ε)) • (x - u)))) ∈
      limitingSubdiff (fun q ↦ (lyapunovHWithLp G A b α p ψ β ε q : EReal))
        (WithLp.toLp 2 (x, u)) :=
  (mem_limitingSubdiff_lyapunovHWithLp_iff G A b α p ψ β ε).mpr
    ⟨by simpa only [add_sub_cancel_right] using hν, rfl⟩
end Lyapunov

/-- Euclidean `L²`-product norm bound `‖(ν + c • d, -(c • d))‖₂ ≤ ‖ν‖₂ + √2 * c * ‖d‖₂` for
`0 ≤ c` (`FITS3-group.tex`, lines 1513–1515). -/
theorem norm_lyapunovSubgrad_le {c : ℝ} (hc : 0 ≤ c) (ν d : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (ν + c • d, -(c • d))‖ ≤ ‖ν‖ + √2 * c * ‖d‖ := by
  rw [show WithLp.toLp 2 (ν + c • d, -(c • d)) =
      WithLp.toLp 2 (ν, (0 : EuclideanSpace ℝ (Fin n))) + WithLp.toLp 2 (c • d, -(c • d)) from
    WithLp.ofLp_injective 2 (by simp)]
  refine (norm_add_le _ _).trans_eq ?_
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  change √(‖ν‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2) +
    √(‖c • d‖ ^ 2 + ‖-(c • d)‖ ^ 2) = ‖ν‖ + √2 * c * ‖d‖
  rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg ν),
    show ‖c • d‖ ^ 2 + ‖-(c • d)‖ ^ 2 = 2 * (c * ‖d‖) ^ 2 by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hc]; ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_sq (mul_nonneg hc (norm_nonneg d)), mul_assoc]
end ObjectiveAndLyapunov

/-- Simplification equivalence for `IsStationaryPoint`. -/
@[simp, grind =]
theorem isStationaryPoint_iff {m n r : ℕ} {G : GroupPartition n r}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {α p : ℝ} {ψ : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsStationaryPoint G A b α p ψ x ↔ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∈
      limitingSubdiff (fun u ↦ (objective G A b α p ψ u : EReal)) x := by rfl

end Papers.arxiv_2501_04491
