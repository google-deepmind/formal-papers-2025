module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangyu Lin, Toshiyuki Ohtsuka, "A Gap
   Penalty Reformulation for Mathematical Programming with Complementarity Constraints:
   Convergence Analysis", arXiv:2503.05181, https://arxiv.org/abs/2503.05181. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05181.DGapProperties
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Directional Derivatives of $C^1$, $C^2$, and $LC^1$ Functions (`Proposition 3`)

Formalization of Section III.A (`Proposition 3`) of Kangyu Lin and Toshiyuki Ohtsuka, *"A Gap
Penalty Reformulation for Mathematical Programming with Complementarity Constraints: Convergence
Analysis"* (`arXiv:2503.05181`), proved under standard Lean axioms:

- First- and second-order directional derivatives of $C^1$ and $C^2$ functions
  (`hasFirstDirDeriv_of_differentiableAt`, `hasSecondDirDeriv_of_contDiffAt_two`).
- Second-order remainder expansion along `x + t d + t^2 p` (`tendsto_secondDirDeriv_remainder`,
  `root.tex`, eq. `(14)`).
- Linearity, sum, and continuous-linear-composition rules for first- and second-order directional
  derivatives (`HasFirstDirDeriv.add`, `HasSecondDirDeriv.add`, `HasSecondDirDeriv.comp_clm`, etc.).
- $LC^1$ regularity and explicit second-order directional derivative of `(max (g x) 0) ^ 2` for
  affine `g` (`isLC1_max_affine_sq`, `hasSecondDirDeriv_max_affine_sq`, `root.tex`, eq. `(15)`).

## Main declarations

- `Papers.arxiv_2503_05181.hasFirstDirDeriv_of_differentiableAt`
- `Papers.arxiv_2503_05181.hasSecondDirDeriv_of_contDiffAt_two`
- `Papers.arxiv_2503_05181.tendsto_secondDirDeriv_remainder`
- `Papers.arxiv_2503_05181.isLC1_max_affine_sq`
- `Papers.arxiv_2503_05181.hasSecondDirDeriv_max_affine_sq`

## Source correspondence

- `root.tex`, Proposition 3 (`root.tex:279-312`), eqs. `(12)`–`(15)`:
  `hasFirstDirDeriv_of_differentiableAt`, `hasSecondDirDeriv_of_contDiffAt_two`,
  `tendsto_secondDirDeriv_remainder`, `isLC1_max_affine_sq`, `hasSecondDirDeriv_max_affine_sq`.
-/

public section

open Filter Set
open scoped Topology BigOperators NNReal

namespace Papers.arxiv_2503_05181

/-! ### Properties of First- and Second-Order Directional Derivatives (`Proposition 3`) -/

section Prop3
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `Proposition 3`, Item 1: if `f` is Fréchet differentiable at `x`, then `D(f(x); d)` exists and
equals `fderiv ℝ f x d`. -/
theorem hasFirstDirDeriv_of_differentiableAt {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (d : E) :
    HasFirstDirDeriv f x d (fderiv ℝ f x d) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • d) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) (fderiv ℝ f x d) 0 :=
    hf0.comp_hasDerivAt 0 hline
  refine ((hasDerivAt_iff_tendsto_slope.1 hcomp).mono_left
    (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _
  simp [slope_def_field]

/-- Value of `firstDirDeriv f x d` when `DifferentiableAt ℝ f x`. -/
theorem firstDirDeriv_of_differentiableAt {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (d : E) :
    firstDirDeriv f x d = fderiv ℝ f x d :=
  (hasFirstDirDeriv_of_differentiableAt hf d).firstDirDeriv_eq

theorem hasFirstDirDeriv_zero (x d : E) : HasFirstDirDeriv (fun _ : E ↦ (0 : ℝ)) x d 0 := by
  simp [hasFirstDirDeriv_def]

theorem HasFirstDirDeriv.add {f₁ f₂ : E → ℝ} {x d : E} {v₁ v₂ : ℝ}
    (h₁ : HasFirstDirDeriv f₁ x d v₁) (h₂ : HasFirstDirDeriv f₂ x d v₂) :
    HasFirstDirDeriv (fun y ↦ f₁ y + f₂ y) x d (v₁ + v₂) := by
  rw [hasFirstDirDeriv_def] at h₁ h₂ ⊢
  simpa only [add_sub_add_comm, add_div] using Filter.Tendsto.add h₁ h₂

theorem HasFirstDirDeriv.const_mul {f : E → ℝ} {x d : E} {v : ℝ} (c : ℝ)
    (h : HasFirstDirDeriv f x d v) :
    HasFirstDirDeriv (fun y ↦ c * f y) x d (c * v) := by
  rw [hasFirstDirDeriv_def] at h ⊢
  have hcongr : (fun t : ℝ ↦ (c * f (x + t • d) - c * f x) / t) =
      fun t : ℝ ↦ c * ((f (x + t • d) - f x) / t) := by
    ext t; ring
  rw [hcongr]
  exact Filter.Tendsto.const_mul c h

theorem HasFirstDirDeriv.neg {f : E → ℝ} {x d : E} {v : ℝ}
    (h : HasFirstDirDeriv f x d v) :
    HasFirstDirDeriv (fun y ↦ -f y) x d (-v) := by
  simpa only [neg_one_mul] using h.const_mul (-1)

theorem HasFirstDirDeriv.sub {f₁ f₂ : E → ℝ} {x d : E} {v₁ v₂ : ℝ}
    (h₁ : HasFirstDirDeriv f₁ x d v₁) (h₂ : HasFirstDirDeriv f₂ x d v₂) :
    HasFirstDirDeriv (fun y ↦ f₁ y - f₂ y) x d (v₁ - v₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem HasFirstDirDeriv.sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x d : E} {v : ι → ℝ}
    (h : ∀ i ∈ s, HasFirstDirDeriv (f i) x d (v i)) :
    HasFirstDirDeriv (fun y ↦ ∑ i ∈ s, f i y) x d (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFirstDirDeriv_zero x d
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem HasFirstDirDeriv.comp_clm {φ : E → ℝ} (T : G →L[ℝ] E) {x d : G} {v : ℝ}
    (h : HasFirstDirDeriv φ (T x) (T d) v) :
    HasFirstDirDeriv (fun y ↦ φ (T y)) x d v := by
  rw [hasFirstDirDeriv_def] at h ⊢
  simpa only [map_add, map_smul] using h

theorem firstDirDeriv_add {f₁ f₂ : E → ℝ} {x d : E} {v₁ v₂ : ℝ}
    (h₁ : HasFirstDirDeriv f₁ x d v₁) (h₂ : HasFirstDirDeriv f₂ x d v₂) :
    firstDirDeriv (fun y ↦ f₁ y + f₂ y) x d = firstDirDeriv f₁ x d + firstDirDeriv f₂ x d := by
  rw [(h₁.add h₂).firstDirDeriv_eq, h₁.firstDirDeriv_eq, h₂.firstDirDeriv_eq]

theorem firstDirDeriv_const_mul {f : E → ℝ} {x d : E} {v : ℝ} (c : ℝ)
    (h : HasFirstDirDeriv f x d v) :
    firstDirDeriv (fun y ↦ c * f y) x d = c * firstDirDeriv f x d := by
  rw [(h.const_mul c).firstDirDeriv_eq, h.firstDirDeriv_eq]

theorem firstDirDeriv_sub {f₁ f₂ : E → ℝ} {x d : E} {v₁ v₂ : ℝ}
    (h₁ : HasFirstDirDeriv f₁ x d v₁) (h₂ : HasFirstDirDeriv f₂ x d v₂) :
    firstDirDeriv (fun y ↦ f₁ y - f₂ y) x d = firstDirDeriv f₁ x d - firstDirDeriv f₂ x d := by
  rw [(h₁.sub h₂).firstDirDeriv_eq, h₁.firstDirDeriv_eq, h₂.firstDirDeriv_eq]

theorem firstDirDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x d : E} {v : ι → ℝ}
    (h : ∀ i ∈ s, HasFirstDirDeriv (f i) x d (v i)) :
    firstDirDeriv (fun y ↦ ∑ i ∈ s, f i y) x d = ∑ i ∈ s, firstDirDeriv (f i) x d := by
  rw [(HasFirstDirDeriv.sum s h).firstDirDeriv_eq]
  exact Finset.sum_congr rfl fun i hi ↦ (h i hi).firstDirDeriv_eq.symm

/-- Second-order Taylor remainder bound for `C^2` functions at `x`. -/
theorem second_order_taylor_bound {f : E → ℝ} {x : E}
    (hdiff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z) (hdiff2 : DifferentiableAt ℝ (fderiv ℝ f) x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |f y - f x - fderiv ℝ f x (y - x) -
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (y - x) (y - x)| ≤ ε * ‖y - x‖ ^ 2 := by
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hdiff
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 hdiff2.hasFDerivAt.isLittleO hε)
  refine Metric.eventually_nhds_iff.2 ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy ↦ ?_⟩
  let v := y - x
  let H := fderiv ℝ (fderiv ℝ f) x
  have hvn : ‖v‖ < min r₁ r₂ := by rwa [dist_eq_norm] at hy
  let φ : ℝ → ℝ := fun t ↦ f (x + t • v) - f x - t * fderiv ℝ f x v - (t ^ 2 / 2) * H v v
  let φ' : ℝ → ℝ := fun t ↦ (fderiv ℝ f (x + t • v) - fderiv ℝ f x - H (t • v)) v
  have hdt : ∀ {t r : ℝ}, 0 ≤ t → t ≤ 1 → min r₁ r₂ ≤ r → dist (x + t • v) x < r := by
    intro t r h0 h1 hr
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg v) h1).trans_lt (hvn.trans_le hr)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    have hlin : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ f x v) (fderiv ℝ f x v) t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const (fderiv ℝ f x v)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).div_const 2 using 1
      · ext s; ring
      · ring
    exact ((((hb₁ (hdt ht.1 ht.2 (min_le_left _ _))).hasFDerivAt.comp_hasDerivAt t hline).sub_const
      (f x)).fun_sub hlin).fun_sub (hsq.mul_const (H v v)) |>.congr_deriv
      (by simp [φ', map_smul])
  have hmvi := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt)
    (fun t ht ↦ by
      have hbd : ‖fderiv ℝ f (x + t • v) - fderiv ℝ f x - H (t • v)‖ ≤ ε * ‖t • v‖ := by
        simpa only [add_sub_cancel_left] using hb₂ (hdt ht.1 ht.2 (min_le_right _ _))
      have htv : ‖t • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg v) ht.2
      calc ‖φ' t‖
          ≤ ‖fderiv ℝ f (x + t • v) - fderiv ℝ f x - H (t • v)‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (ε * ‖t • v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg v)
        _ ≤ (ε * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htv hε.le) (norm_nonneg v)
        _ = ε * ‖v‖ ^ 2 := by ring)
    (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hφ1 : φ 1 - φ 0 = f y - f x - fderiv ℝ f x v - (1 / 2 : ℝ) * H v v := by simp [φ, v]
  rw [hφ1, Real.norm_eq_abs, sub_zero, norm_one, mul_one] at hmvi
  exact hmvi

/-- Second-order Taylor expansion of a `C^2` function along a general parabolic arc
`γ(t) = x + t d + t^2 p + o(t^2)`. -/
theorem tendsto_second_order_taylor_arc {f : E → ℝ} {x d p : E}
    (hf : ContDiffAt ℝ 2 f x) {γ : ℝ → E}
    (hγ : Tendsto (fun t : ℝ ↦ ‖γ t - x - t • d - (t ^ 2) • p‖ / t ^ 2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ (f (γ t) - f x - t * fderiv ℝ f x d) / t ^ 2) (𝓝[>] 0)
      (𝓝 (fderiv ℝ f x p + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x d d)) := by
  let H := fderiv ℝ (fderiv ℝ f) x
  let r : ℝ → E := fun t ↦ γ t - x - t • d - (t ^ 2) • p
  let u : ℝ → E := fun t ↦ d + t • p + t⁻¹ • r t
  have hr_norm : Tendsto (fun t : ℝ ↦ ‖r t‖ / t ^ 2) (𝓝[>] 0) (𝓝 0) := hγ
  have ht_id : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id : ContinuousAt (fun t : ℝ ↦ t) 0)
  have htr : Tendsto (fun t : ℝ ↦ t⁻¹ • r t) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hmul : Tendsto (fun t : ℝ ↦ (‖r t‖ / t ^ 2) * t) (𝓝[>] 0) (𝓝 (0 * 0)) :=
      hr_norm.mul ht_id
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
    field_simp [ht0]
  have hu_tend : Tendsto u (𝓝[>] 0) (𝓝 d) := by
    have htp : Tendsto (fun t : ℝ ↦ t • p) (𝓝[>] 0) (𝓝 0) := by
      simpa using ht_id.smul_const p
    simpa only [u, add_zero] using (tendsto_const_nhds.add htp).add htr
  have hγ_tend : Tendsto γ (𝓝[>] 0) (𝓝 x) := by
    have hdiff : Tendsto (fun t : ℝ ↦ t • u t) (𝓝[>] 0) (𝓝 0) := by
      simpa using ht_id.smul hu_tend
    have hcongr : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t = x + t • u t := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      have ht0 : t ≠ 0 := ne_of_gt ht
      simp only [u, r, smul_add, smul_smul, mul_inv_cancel₀ ht0, one_smul]
      module
    simpa only [add_zero] using (tendsto_const_nhds.add hdiff).congr'
      (hcongr.mono fun _ h ↦ h.symm)
  have hrem_tend : Tendsto (fun t : ℝ ↦
      (f (γ t) - f x - fderiv ℝ f x (γ t - x) -
        (1 / 2 : ℝ) * H (γ t - x) (γ t - x)) / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let B : ℝ := (‖d‖ + 1) ^ 2 + 1
    have hB : 0 < B := by positivity
    have htail := hγ_tend.eventually <| second_order_taylor_bound
      ((hf.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      (div_pos hε hB)
    have hu_bd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖u t‖ ≤ ‖d‖ + 1 := by
      filter_upwards [Metric.tendsto_nhds.1 hu_tend 1 zero_lt_one] with t ht
      rw [dist_eq_norm] at ht
      linarith [norm_sub_norm_le (u t) d]
    filter_upwards [htail, hu_bd, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht hu ht0
    have ht0' : t ≠ 0 := ne_of_gt ht0
    have hγx : γ t - x = t • u t := by
      simp only [u, r, smul_add, smul_smul, mul_inv_cancel₀ ht0', one_smul]
      module
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht0),
      div_lt_iff₀ (sq_pos_of_pos ht0)]
    calc |f (γ t) - f x - fderiv ℝ f x (γ t - x) - (1 / 2 : ℝ) * H (γ t - x) (γ t - x)|
        ≤ (ε / B) * ‖γ t - x‖ ^ 2 := ht
      _ ≤ (ε / B) * ((‖d‖ + 1) ^ 2 * t ^ 2) := by
          gcongr
          rw [hγx, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow, mul_comm (t ^ 2)]
          have hsq : ‖u t‖ ^ 2 ≤ (‖d‖ + 1) ^ 2 := by nlinarith [norm_nonneg (u t)]
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg t)
      _ < (ε / B) * (B * t ^ 2) := by
          refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos ht0))
            (div_pos hε hB)
          simp [B]
      _ = ε * t ^ 2 := by field_simp [hB.ne']
  have ht2r : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ • r t) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine hr_norm.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (sq_pos_of_pos ht), div_eq_inv_mul]
  have hmain : Tendsto (fun t : ℝ ↦
      (f (γ t) - f x - fderiv ℝ f x (γ t - x) -
        (1 / 2 : ℝ) * H (γ t - x) (γ t - x)) / t ^ 2 +
      (fderiv ℝ f x p + fderiv ℝ f x ((t ^ 2)⁻¹ • r t)) +
      (1 / 2 : ℝ) * H (u t) (u t)) (𝓝[>] 0)
      (𝓝 (0 + (fderiv ℝ f x p + 0) + (1 / 2 : ℝ) * H d d)) := by
    have hfd_r : Tendsto (fun t : ℝ ↦ fderiv ℝ f x ((t ^ 2)⁻¹ • r t)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun v : E ↦ fderiv ℝ f x v) := (fderiv ℝ f x).continuous
      simpa only [Function.comp_def, map_zero] using (hcont.tendsto (0 : E)).comp ht2r
    have hbil : Continuous (fun v : E ↦ H v v) :=
      H.isBoundedBilinearMap.continuous.comp (continuous_id.prodMk continuous_id)
    have hH_u : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * H (u t) (u t)) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) * H d d)) :=
      tendsto_const_nhds.mul (Tendsto.comp (hbil.tendsto d) hu_tend)
    exact (hrem_tend.add (tendsto_const_nhds.add hfd_r)).add hH_u
  rw [zero_add, add_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hγx : γ t - x = t • d + (t ^ 2) • p + r t := by
    simp only [r]
    module
  have hγxu : γ t - x = t • u t := by
    simp only [u, r, smul_add, smul_smul, mul_inv_cancel₀ ht0, one_smul]
    module
  have hfd : fderiv ℝ f x (γ t - x) =
      t * fderiv ℝ f x d + t ^ 2 * (fderiv ℝ f x p + fderiv ℝ f x ((t ^ 2)⁻¹ • r t)) := by
    rw [hγx, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hr' : fderiv ℝ f x (r t) = t ^ 2 * fderiv ℝ f x ((t ^ 2)⁻¹ • r t) := by
      rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 ht0), one_mul]
    rw [hr']
    ring
  have hH : H (γ t - x) (γ t - x) = t ^ 2 * H (u t) (u t) := by
    rw [hγxu, map_smul, map_smul]
    change t * (t * H (u t) (u t)) = t ^ 2 * H (u t) (u t)
    ring
  rw [hfd, hH]
  field_simp [ht0]
  ring

/-- `Proposition 3`, Item 2: if `f` is `C^2` at `x`, then `D^2(f(x); d, p)` exists and equals
`f'(x)(p) + (1 / 2) * f''(x)(d, d)`. -/
theorem hasSecondDirDeriv_of_contDiffAt_two {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (d p : E) :
    HasSecondDirDeriv f x d p
      (fderiv ℝ f x p + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x d d) := by
  refine ⟨fderiv ℝ f x d,
    hasFirstDirDeriv_of_differentiableAt (hf.differentiableAt (by norm_num)) d, ?_⟩
  have h0 : (fun t : ℝ ↦ ‖x + t • d + (t ^ 2) • p - x - t • d - (t ^ 2) • p‖ / t ^ 2) =
      fun _ ↦ 0 := by
    ext t
    have hsub : x + t • d + (t ^ 2) • p - x - t • d - (t ^ 2) • p = 0 := by module
    simp [hsub]
  refine tendsto_second_order_taylor_arc hf ?_
  rw [h0]
  exact tendsto_const_nhds

/-- Value of `secondDirDeriv f x d p` when `ContDiffAt ℝ 2 f x`. -/
theorem secondDirDeriv_of_contDiffAt_two {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (d p : E) :
    secondDirDeriv f x d p =
      fderiv ℝ f x p + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x d d :=
  (hasSecondDirDeriv_of_contDiffAt_two hf d p).secondDirDeriv_eq

/-- `Proposition 3`, Item 3 (eq. `(14)`): second-order `o(t^2)` expansion along
`x + t d + t^2 p`. -/
theorem tendsto_secondDirDeriv_remainder {f : E → ℝ} {x d p : E} {v w : ℝ}
    (hv : HasFirstDirDeriv f x d v) (hw : HasSecondDirDeriv f x d p w) :
    Tendsto (fun t : ℝ ↦
      (f (x + t • d + (t ^ 2) • p) - f x - t * v - t ^ 2 * w) / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
  rcases hw with ⟨v', hv', hw'⟩
  obtain rfl : v = v' := hv.unique hv'
  have hsub : Tendsto (fun t : ℝ ↦
      (f (x + t • d + (t ^ 2) • p) - f x - t * v) / t ^ 2 - w) (𝓝[>] 0) (𝓝 (w - w)) :=
    hw'.sub (tendsto_const_nhds (x := w))
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  field_simp [ht0]

theorem hasSecondDirDeriv_zero (x d p : E) :
    HasSecondDirDeriv (fun _ : E ↦ (0 : ℝ)) x d p 0 := by
  refine ⟨0, hasFirstDirDeriv_zero x d, ?_⟩
  simp

theorem HasSecondDirDeriv.add {f₁ f₂ : E → ℝ} {x d p : E} {w₁ w₂ : ℝ}
    (h₁ : HasSecondDirDeriv f₁ x d p w₁) (h₂ : HasSecondDirDeriv f₂ x d p w₂) :
    HasSecondDirDeriv (fun y ↦ f₁ y + f₂ y) x d p (w₁ + w₂) := by
  rcases h₁ with ⟨v₁, hv₁, hw₁⟩
  rcases h₂ with ⟨v₂, hv₂, hw₂⟩
  refine ⟨v₁ + v₂, hv₁.add hv₂, ?_⟩
  have hcongr : (fun t : ℝ ↦
      ((f₁ (x + t • d + (t ^ 2) • p) + f₂ (x + t • d + (t ^ 2) • p)) -
        (f₁ x + f₂ x) - t * (v₁ + v₂)) / t ^ 2) =
      fun t : ℝ ↦
        (f₁ (x + t • d + (t ^ 2) • p) - f₁ x - t * v₁) / t ^ 2 +
        (f₂ (x + t • d + (t ^ 2) • p) - f₂ x - t * v₂) / t ^ 2 := by
    ext t; ring
  rw [hcongr]
  exact hw₁.add hw₂

theorem HasSecondDirDeriv.const_mul {f : E → ℝ} {x d p : E} {w : ℝ} (c : ℝ)
    (h : HasSecondDirDeriv f x d p w) :
    HasSecondDirDeriv (fun y ↦ c * f y) x d p (c * w) := by
  rcases h with ⟨v, hv, hw⟩
  refine ⟨c * v, hv.const_mul c, ?_⟩
  have hcongr : (fun t : ℝ ↦
      (c * f (x + t • d + (t ^ 2) • p) - c * f x - t * (c * v)) / t ^ 2) =
      fun t : ℝ ↦ c * ((f (x + t • d + (t ^ 2) • p) - f x - t * v) / t ^ 2) := by
    ext t; ring
  rw [hcongr]
  exact hw.const_mul c

theorem HasSecondDirDeriv.sub {f₁ f₂ : E → ℝ} {x d p : E} {w₁ w₂ : ℝ}
    (h₁ : HasSecondDirDeriv f₁ x d p w₁) (h₂ : HasSecondDirDeriv f₂ x d p w₂) :
    HasSecondDirDeriv (fun y ↦ f₁ y - f₂ y) x d p (w₁ - w₂) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using h₁.add (h₂.const_mul (-1))

theorem HasSecondDirDeriv.sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x d p : E} {w : ι → ℝ}
    (h : ∀ i ∈ s, HasSecondDirDeriv (f i) x d p (w i)) :
    HasSecondDirDeriv (fun y ↦ ∑ i ∈ s, f i y) x d p (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasSecondDirDeriv_zero x d p
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem HasSecondDirDeriv.comp_clm {φ : E → ℝ} (T : G →L[ℝ] E) {x d p : G} {w : ℝ}
    (h : HasSecondDirDeriv φ (T x) (T d) (T p) w) :
    HasSecondDirDeriv (fun y ↦ φ (T y)) x d p w := by
  rcases h with ⟨v, hv, hw⟩
  refine ⟨v, hv.comp_clm T, ?_⟩
  simpa only [map_add, map_smul] using hw

theorem secondDirDeriv_add {f₁ f₂ : E → ℝ} {x d p : E} {w₁ w₂ : ℝ}
    (h₁ : HasSecondDirDeriv f₁ x d p w₁) (h₂ : HasSecondDirDeriv f₂ x d p w₂) :
    secondDirDeriv (fun y ↦ f₁ y + f₂ y) x d p =
      secondDirDeriv f₁ x d p + secondDirDeriv f₂ x d p := by
  rw [(h₁.add h₂).secondDirDeriv_eq, h₁.secondDirDeriv_eq, h₂.secondDirDeriv_eq]

theorem secondDirDeriv_const_mul {f : E → ℝ} {x d p : E} {w : ℝ} (c : ℝ)
    (h : HasSecondDirDeriv f x d p w) :
    secondDirDeriv (fun y ↦ c * f y) x d p = c * secondDirDeriv f x d p := by
  rw [(h.const_mul c).secondDirDeriv_eq, h.secondDirDeriv_eq]

theorem secondDirDeriv_sub {f₁ f₂ : E → ℝ} {x d p : E} {w₁ w₂ : ℝ}
    (h₁ : HasSecondDirDeriv f₁ x d p w₁) (h₂ : HasSecondDirDeriv f₂ x d p w₂) :
    secondDirDeriv (fun y ↦ f₁ y - f₂ y) x d p =
      secondDirDeriv f₁ x d p - secondDirDeriv f₂ x d p := by
  rw [(h₁.sub h₂).secondDirDeriv_eq, h₁.secondDirDeriv_eq, h₂.secondDirDeriv_eq]

theorem secondDirDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x d p : E} {w : ι → ℝ}
    (h : ∀ i ∈ s, HasSecondDirDeriv (f i) x d p (w i)) :
    secondDirDeriv (fun y ↦ ∑ i ∈ s, f i y) x d p = ∑ i ∈ s, secondDirDeriv (f i) x d p := by
  rw [(HasSecondDirDeriv.sum s h).secondDirDeriv_eq]
  exact Finset.sum_congr rfl fun i hi ↦ (h i hi).secondDirDeriv_eq.symm

/-- `Proposition 3`, Item 4 (regularity): `f(x) = (max (g x) 0) ^ 2` is `LC^1` whenever `g` is
affine (`g y = L y + c`). -/
theorem isLC1_max_affine_sq (L : E →L[ℝ] ℝ) (c : ℝ) :
    IsLC1 (fun y : E ↦ (max (L y + c) (0 : ℝ)) ^ 2) := by
  have hfun : (fun y : E ↦ (max (L y + c) (0 : ℝ)) ^ 2) =
      fun y : E ↦ (2 : ℝ) * ((1 / 2 : ℝ) * (max (0 : ℝ) (L y + c)) ^ 2) := by
    ext y
    rw [max_comm]
    ring
  have hfd_point : ∀ y : E,
      HasFDerivAt (fun z : E ↦ (max (L z + c) (0 : ℝ)) ^ 2)
        ((2 * max (0 : ℝ) (L y + c)) • L) y := by
    intro y
    have hg : HasFDerivAt (fun z : E ↦ L z + c) L y := L.hasFDerivAt.add_const c
    have hd := ((hasDerivAt_half_max_zero_sq (L y + c)).comp_hasFDerivAt y hg).const_mul (2 : ℝ)
    change HasFDerivAt (fun z : E ↦ (2 : ℝ) * ((1 / 2 : ℝ) * (max (0 : ℝ) (L z + c)) ^ 2))
      ((2 : ℝ) • ((max (0 : ℝ) (L y + c)) • L)) y at hd
    rw [← hfun] at hd
    simpa [smul_smul, mul_assoc] using hd
  refine IsLC1.of_lipschitzWith (L := ‖L‖₊ * (2 * ‖L‖₊))
    (fun y ↦ (hfd_point y).differentiableAt) ?_
  have hfderiv : fderiv ℝ (fun y : E ↦ (max (L y + c) (0 : ℝ)) ^ 2) =
      fun y : E ↦ (2 * max (0 : ℝ) (L y + c)) • L :=
    funext fun y ↦ (hfd_point y).fderiv
  rw [hfderiv]
  rw [lipschitzWith_iff_dist_le_mul]
  intro y₁ y₂
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have h1 : |2 * max (0 : ℝ) (L y₁ + c) - 2 * max (0 : ℝ) (L y₂ + c)| ≤
      2 * |L y₁ - L y₂| := by
    have hm := lipschitzWith_max_zero.dist_le_mul (L y₁ + c) (L y₂ + c)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hm
    have hlin : (L y₁ + c) - (L y₂ + c) = L y₁ - L y₂ := by ring
    rw [hlin] at hm
    calc |2 * max (0 : ℝ) (L y₁ + c) - 2 * max (0 : ℝ) (L y₂ + c)|
        = 2 * |max (0 : ℝ) (L y₁ + c) - max (0 : ℝ) (L y₂ + c)| := by
          rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * |L y₁ - L y₂| := mul_le_mul_of_nonneg_left hm (by norm_num)
  have h2 : |L y₁ - L y₂| ≤ ‖L‖ * dist y₁ y₂ := by
    rw [← map_sub, ← Real.norm_eq_abs, dist_eq_norm]
    exact L.le_opNorm (y₁ - y₂)
  calc |2 * max (0 : ℝ) (L y₁ + c) - 2 * max (0 : ℝ) (L y₂ + c)| * ‖L‖
      ≤ (2 * (‖L‖ * dist y₁ y₂)) * ‖L‖ :=
        mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
          (norm_nonneg L)
    _ = ↑(‖L‖₊ * (2 * ‖L‖₊)) * dist y₁ y₂ := by
        push_cast
        ring

/-- `Proposition 3`, Item 4 (eq. `(15)`): explicit second-order directional derivative of
`f(x) = (max (g x) 0) ^ 2` for affine `g y = L y + c` along `(d, d)`. -/
theorem hasSecondDirDeriv_max_affine_sq (L : E →L[ℝ] ℝ) (c : ℝ) (x d : E) :
    HasSecondDirDeriv (fun y : E ↦ (max (L y + c) (0 : ℝ)) ^ 2) x d d
      (if 0 < L x + c then 2 * (L x + c) * L d + (L d) ^ 2
       else if L x + c = 0 then (max (0 : ℝ) (L d)) ^ 2
       else 0) := by
  have h1 : HasFirstDirDeriv (fun y : E ↦ (max (L y + c) (0 : ℝ)) ^ 2) x d
      (2 * max (0 : ℝ) (L x + c) * L d) := by
    have hval : fderiv ℝ (fun y : E ↦ (max (L y + c) (0 : ℝ)) ^ 2) x d =
        2 * max (0 : ℝ) (L x + c) * L d := by
      have hg : HasFDerivAt (fun z : E ↦ L z + c) L x := L.hasFDerivAt.add_const c
      have hd := ((hasDerivAt_half_max_zero_sq (L x + c)).comp_hasFDerivAt x hg).const_mul (2 : ℝ)
      change HasFDerivAt (fun z : E ↦ (2 : ℝ) * ((1 / 2 : ℝ) * (max (0 : ℝ) (L z + c)) ^ 2))
        ((2 : ℝ) • ((max (0 : ℝ) (L x + c)) • L)) x at hd
      have hfun : (fun y : E ↦ (max (L y + c) (0 : ℝ)) ^ 2) =
          fun y : E ↦ (2 : ℝ) * ((1 / 2 : ℝ) * (max (0 : ℝ) (L y + c)) ^ 2) := by
        ext y; rw [max_comm]; ring
      rw [hfun, hd.fderiv]
      simp [smul_eq_mul, mul_assoc]
    rw [← hval]
    exact hasFirstDirDeriv_of_differentiableAt ((isLC1_max_affine_sq L c).1 x) d
  refine ⟨2 * max (0 : ℝ) (L x + c) * L d, h1, ?_⟩
  rcases lt_trichotomy (L x + c) 0 with hneg | hzero | hpos
  · have hite : (if 0 < L x + c then 2 * (L x + c) * L d + (L d) ^ 2
        else if L x + c = 0 then (max (0 : ℝ) (L d)) ^ 2 else 0) = 0 := by
      split_ifs <;> linarith
    rw [hite, max_eq_left hneg.le]
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ((max (L (x + t • d + (t ^ 2) • d) + c) (0 : ℝ)) ^ 2 -
          (max (L x + c) (0 : ℝ)) ^ 2 - t * (2 * 0 * L d)) / t ^ 2 = 0 := by
      have ht_small : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), L (x + t • d + (t ^ 2) • d) + c < 0 := by
        have hcont : Continuous (fun t : ℝ ↦ L (x + t • d + (t ^ 2) • d) + c) := by fun_prop
        have h0 : L (x + (0 : ℝ) • d + ((0 : ℝ) ^ 2) • d) + c < 0 := by simpa using hneg
        exact nhdsWithin_le_nhds ((hcont.tendsto 0).eventually (Iio_mem_nhds h0))
      filter_upwards [ht_small] with t ht
      rw [max_eq_right ht.le, max_eq_right hneg.le]
      ring
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · have hite : (if 0 < L x + c then 2 * (L x + c) * L d + (L d) ^ 2
        else if L x + c = 0 then (max (0 : ℝ) (L d)) ^ 2 else 0) = (max (0 : ℝ) (L d)) ^ 2 := by
      split_ifs <;> linarith
    rw [hite, hzero, max_self]
    have hlim : Tendsto (fun t : ℝ ↦ (1 + t) ^ 2 * (max (0 : ℝ) (L d)) ^ 2) (𝓝[>] 0)
        (𝓝 ((1 + 0) ^ 2 * (max (0 : ℝ) (L d)) ^ 2)) := by
      have hcont : Continuous (fun t : ℝ ↦ (1 + t) ^ 2 * (max (0 : ℝ) (L d)) ^ 2) := by fun_prop
      exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
    simp only [add_zero, one_pow, one_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hpos_t : 0 ≤ t + t ^ 2 := add_nonneg ht.le (sq_nonneg t)
    have harg : L (x + t • d + (t ^ 2) • d) + c = (t + t ^ 2) * L d := by
      simp only [map_add, map_smul, smul_eq_mul]
      linarith
    have hmax : max ((t + t ^ 2) * L d) 0 = (t + t ^ 2) * max (L d) 0 := by
      rw [mul_comm (t + t ^ 2), ← zero_mul (t + t ^ 2),
        ← max_mul_of_nonneg _ _ hpos_t, zero_mul, mul_comm]
    rw [harg, hmax, max_comm (L d) 0, hzero, max_self]
    field_simp [ht0]
    ring
  · have hite : (if 0 < L x + c then 2 * (L x + c) * L d + (L d) ^ 2
        else if L x + c = 0 then (max (0 : ℝ) (L d)) ^ 2 else 0) =
        2 * (L x + c) * L d + (L d) ^ 2 := by
      split_ifs <;> linarith
    rw [hite, max_eq_right hpos.le]
    have hlim : Tendsto (fun t : ℝ ↦ 2 * (L x + c) * L d + (L d) ^ 2 +
        (2 * t + t ^ 2) * (L d) ^ 2) (𝓝[>] 0)
        (𝓝 (2 * (L x + c) * L d + (L d) ^ 2 + (2 * 0 + 0 ^ 2) * (L d) ^ 2)) := by
      have hcont : Continuous (fun t : ℝ ↦ 2 * (L x + c) * L d + (L d) ^ 2 +
          (2 * t + t ^ 2) * (L d) ^ 2) := by fun_prop
      exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      zero_mul] at hlim
    refine hlim.congr' ?_
    have ht_small : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < L (x + t • d + (t ^ 2) • d) + c := by
      have hcont : Continuous (fun t : ℝ ↦ L (x + t • d + (t ^ 2) • d) + c) := by fun_prop
      have h0 : 0 < L (x + (0 : ℝ) • d + ((0 : ℝ) ^ 2) • d) + c := by simpa using hpos
      exact nhdsWithin_le_nhds ((hcont.tendsto 0).eventually (Ioi_mem_nhds h0))
    filter_upwards [ht_small, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0_pos
    have ht0 : t ≠ 0 := ne_of_gt ht0_pos
    rw [max_eq_left ht.le, max_eq_left hpos.le]
    have harg : L (x + t • d + (t ^ 2) • d) + c = (L x + c) + (t + t ^ 2) * L d := by
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    rw [harg]
    field_simp [ht0]
    ring

/-- Explicit value of `secondDirDeriv (fun y ↦ (max (L y + c) 0) ^ 2) x d d`. -/
theorem secondDirDeriv_max_affine_sq (L : E →L[ℝ] ℝ) (c : ℝ) (x d : E) :
    secondDirDeriv (fun y : E ↦ (max (L y + c) (0 : ℝ)) ^ 2) x d d =
      if 0 < L x + c then 2 * (L x + c) * L d + (L d) ^ 2
      else if L x + c = 0 then (max (0 : ℝ) (L d)) ^ 2
      else 0 :=
  (hasSecondDirDeriv_max_affine_sq L c x d).secondDirDeriv_eq

end Prop3

end Papers.arxiv_2503_05181
