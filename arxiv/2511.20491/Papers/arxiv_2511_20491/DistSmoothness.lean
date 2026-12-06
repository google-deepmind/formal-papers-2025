module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. Sachkov, "Family of Riemannian problems
   on the Heisenberg group", arXiv:2511.20491, https://arxiv.org/abs/2511.20491. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20491.CutAndOptimality
public import Papers.arxiv_2511_20491.SlabDiffeomorph

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smoothness of the Riemannian Distance Function (Proposition 3(1))

Formalization of Proposition 3(1) in Section 8 (lines 350–368) of Yu. Sachkov, *"Family of
Riemannian problems on the Heisenberg group"* (`arXiv:2511.20491v1`), under standard Lean axioms:

- Coordinate Riemannian distance `distFromOrigin` and its `C^∞` expression via `cartLogTotal`
  away from `Cut_ε ∪ {0}` (`distFromOrigin_eq_sqrt_cartLogTotal`,
  `contDiffAt_distFromOrigin_of_not_mem`).
- Singularities of `distFromOrigin`: failure of differentiability at the origin `0`
  (`not_differentiableAt_distFromOrigin_zero`) and strictly inside the vertical cut rays
  `{x = y = 0, |z| > 2π ε²}` (`not_differentiableAt_distFromOrigin_of_gt`), and failure of `C^2`
  regularity at the cut-locus boundary endpoints `(0, 0, ±2π ε²)`
  (`not_contDiffAt_two_distFromOrigin_boundary`).
- Full coordinate and intrinsic manifold characterizations `contDiffAt_distFromOrigin_iff` and
  `contMDiffAt_dist_heisenbergSpace_zero_iff`.

## Main declarations

- `Papers.«arxiv-2511.20491».distFromOrigin`,
  `Papers.«arxiv-2511.20491».distFromOrigin_eq_sqrt_cartLogTotal`,
  `Papers.«arxiv-2511.20491».contDiffAt_distFromOrigin_of_not_mem`,
  `Papers.«arxiv-2511.20491».conjAxisAngle_spec`,
  `Papers.«arxiv-2511.20491».not_differentiableAt_distFromOrigin_zero`,
  `Papers.«arxiv-2511.20491».not_differentiableAt_distFromOrigin_of_gt`,
  `Papers.«arxiv-2511.20491».not_contDiffAt_two_distFromOrigin_boundary`,
  `Papers.«arxiv-2511.20491».contDiffAt_distFromOrigin_iff`,
  `Papers.«arxiv-2511.20491».contMDiffAt_dist_heisenbergSpace_zero_iff`.

## Source correspondence

- `riem_heis.tex`, Section 8 (Proposition 3(1) / *Предложение 3(1)*).
-/

public section

open Bundle Filter Function Manifold Metric Set TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2511_20491

/-! ### Proposition 3(1): Smoothness of the Riemannian Distance Function -/

/-- Coordinate Riemannian distance `d_ε(q) = d_ε(0, q)` from the origin in problem `P_ε`. -/
@[nolint defsWithUnderscore]
def distFromOrigin (ε : ℝ) (hε : 0 < ε) (q : ℝ × ℝ × ℝ) : ℝ :=
  dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q)

theorem distFromOrigin_def (ε : ℝ) (hε : 0 < ε) (q : ℝ × ℝ × ℝ) :
    distFromOrigin ε hε q = dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q) := by rfl

@[simp] theorem distFromOrigin_zero (ε : ℝ) (hε : 0 < ε) : distFromOrigin ε hε 0 = 0 := by
  rw [distFromOrigin_def, dist_self]

/-- On `cartSlabTargetSet ε`, `distFromOrigin ε hε` is the rescaled Euclidean norm of
`cartLogTotal ε hε`. -/
theorem distFromOrigin_eq_sqrt_cartLogTotal {ε : ℝ} (hε : 0 < ε) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ cartSlabTargetSet ε) :
    distFromOrigin ε hε q = Real.sqrt ((cartLogTotal ε hε q).1 ^ 2 +
      (cartLogTotal ε hε q).2.1 ^ 2 + ((cartLogTotal ε hε q).2.2 / ε) ^ 2) := by
  have hdist := dist_heisenbergSpace_cartExpEps_eq_sqrt_of_mem_cartSlabSet hε
    (cartLogTotal_mem_cartSlabSet (hε := hε) hq)
  rw [cartExpEps_cartLogTotal hq] at hdist
  rwa [distFromOrigin_def]

private lemma tangentQuad_pos_of_ne_zero {ε : ℝ} (hε : 0 < ε) {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    0 < v.1 ^ 2 + v.2.1 ^ 2 + (v.2.2 / ε) ^ 2 := by
  by_contra hle; push Not at hle
  have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg (v.2.2 / ε)]
  have hv2 : v.2.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg (v.2.2 / ε)]
  have hv3d : v.2.2 / ε = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg (v.2.2 / ε)]
  have hv3 : v.2.2 = 0 := (div_eq_zero_iff.mp hv3d).resolve_right hε.ne'
  exact hv (Prod.ext hv1 (Prod.ext hv2 hv3))

/-- Outside `cutSetFamily ε ∪ {0}`, `distFromOrigin ε hε` is `C^∞`. -/
theorem contDiffAt_distFromOrigin_of_not_mem {ε : ℝ} (hε : 0 < ε) {q : ℝ × ℝ × ℝ}
    (hq : q ∉ cutSetFamily ε ∪ {0}) : ContDiffAt ℝ ∞ (distFromOrigin ε hε) q := by
  have hq_slab : q ∈ cartSlabTargetSet ε := by
    rw [← compl_compl (cartSlabTargetSet ε), compl_cartSlabTargetSet_eq_cutSetFamily hε]
    exact fun hc ↦ hq (Or.inl hc)
  have hq_ne : q ≠ 0 := fun h0 ↦ hq (Or.inr h0)
  have hv_ne : cartLogTotal ε hε q ≠ 0 :=
    fun hv0 ↦ hq_ne ((cartLogTotal_eq_zero_iff (hε := hε) hq_slab).mp hv0)
  have hlog : ContDiffAt ℝ ∞ (cartLogTotal ε hε) q := contDiffAt_cartLogTotal hq_slab
  have hquad : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ ↦ (cartLogTotal ε hε z).1 ^ 2 +
      (cartLogTotal ε hε z).2.1 ^ 2 + ((cartLogTotal ε hε z).2.2 / ε) ^ 2) q := by
    have h1 : ContDiffAt ℝ ∞ (fun z ↦ (cartLogTotal ε hε z).1) q :=
      contDiff_fst.contDiffAt.comp q hlog
    have h2 : ContDiffAt ℝ ∞ (fun z ↦ (cartLogTotal ε hε z).2.1) q :=
      (contDiff_fst.comp contDiff_snd).contDiffAt.comp q hlog
    have h3 : ContDiffAt ℝ ∞ (fun z ↦ (cartLogTotal ε hε z).2.2 / ε) q :=
      ((contDiff_snd.comp contDiff_snd).contDiffAt.comp q hlog).div_const ε
    exact ((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)
  have hsqrt : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ ↦ Real.sqrt ((cartLogTotal ε hε z).1 ^ 2 +
      (cartLogTotal ε hε z).2.1 ^ 2 + ((cartLogTotal ε hε z).2.2 / ε) ^ 2)) q :=
    (Real.contDiffAt_sqrt (tangentQuad_pos_of_ne_zero hε hv_ne).ne').comp q hquad
  refine hsqrt.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_cartSlabTargetSet ε).mem_nhds hq_slab] with z hz
  exact distFromOrigin_eq_sqrt_cartLogTotal hε hz

/-- Non-differentiability of `distFromOrigin ε hε` at the origin `0`. -/
theorem not_differentiableAt_distFromOrigin_zero {ε : ℝ} (hε : 0 < ε) :
    ¬ DifferentiableAt ℝ (distFromOrigin ε hε) 0 := by
  intro hd
  let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (t, 0, 0)
  have hγ_diff : DifferentiableAt ℝ γ 0 :=
    differentiableAt_id.prodMk ((differentiableAt_const 0).prodMk (differentiableAt_const 0))
  have hcomp : DifferentiableAt ℝ (distFromOrigin ε hε ∘ γ) 0 :=
    (show DifferentiableAt ℝ (distFromOrigin ε hε) (γ 0) from hd).comp 0 hγ_diff
  have habs_eq : (distFromOrigin ε hε ∘ γ) = fun t : ℝ ↦ |t| := by
    funext t
    have hv_slab : ((t, 0, 0) : ℝ × ℝ × ℝ) ∈ cartSlabSet ε := by
      rw [mem_cartSlabSet_iff]; simp only [abs_zero]; positivity
    have hexp : cartExpEps ε (t, 0, 0) = (t, 0, 0) := by
      simpa using cartExpEps_smul_of_v3_eq_zero (ε := ε) (v := (1, 0, 0)) rfl t
    have h := dist_heisenbergSpace_cartExpEps_eq_sqrt_of_mem_cartSlabSet hε hv_slab
    rw [hexp] at h
    simpa [Function.comp_def, distFromOrigin_def, γ, Real.sqrt_sq_eq_abs] using h
  rw [habs_eq] at hcomp
  have hpos : HasDerivWithinAt (fun t : ℝ ↦ |t|) 1 (Ici 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).congr
      (fun t (ht : 0 ≤ t) ↦ (abs_of_nonneg ht : |t| = id t)) abs_zero
  have hneg : HasDerivWithinAt (fun t : ℝ ↦ |t|) (-1) (Iic 0) 0 :=
    ((hasDerivWithinAt_id (0 : ℝ) (Iic 0)).neg).congr
      (fun t (ht : t ≤ 0) ↦ by simp [abs_of_nonpos ht]) (by simp)
  have h1 : deriv (fun t : ℝ ↦ |t|) 0 = 1 :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
      (hcomp.hasDerivAt.hasDerivWithinAt) hpos
  have h2 : deriv (fun t : ℝ ↦ |t|) 0 = -1 :=
    (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _
      (hcomp.hasDerivAt.hasDerivWithinAt) hneg
  linarith

private lemma abs_sign_of_ne_zero' {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases lt_or_gt_of_ne hx with h | h <;> [rw [Real.sign_of_neg h]; rw [Real.sign_of_pos h]] <;>
    norm_num

/-- Radius and conjugate-angle parameters `(r₀, θ₀)` reaching `(0, 0, z₀)` when
`2π ε² < |z₀|`. -/
theorem conjAxisAngle_spec {ε z₀ : ℝ} (hε : 0 < ε) (hz₀ : 2 * Real.pi * ε ^ 2 < |z₀|) :
    let r₀ := Real.sqrt (4 * Real.pi * |z₀| - 4 * Real.pi ^ 2 * ε ^ 2)
    let θ₀ := Real.arcsin (Real.sign z₀ * (2 * Real.pi * ε / r₀))
    2 * Real.pi * ε < r₀ ∧
      θ₀ ∈ Ioo (-(Real.pi / 2)) 0 ∪ Ioo 0 (Real.pi / 2) ∧
      Real.sin θ₀ = Real.sign z₀ * (2 * Real.pi * ε / r₀) ∧
      0 < Real.cos θ₀ ∧
      r₀ * |Real.sin θ₀| = 2 * Real.pi * ε ∧
      ∀ φ : ℝ, expEps ε θ₀ φ r₀ = (0, 0, z₀) := by
  intro r₀ θ₀
  have hz₀_ne : z₀ ≠ 0 := abs_pos.mp (lt_trans (by positivity) hz₀)
  have hrad_gt : (2 * Real.pi * ε) ^ 2 < 4 * Real.pi * |z₀| - 4 * Real.pi ^ 2 * ε ^ 2 := by
    have hmul : 4 * Real.pi * (2 * Real.pi * ε ^ 2) < 4 * Real.pi * |z₀| :=
      mul_lt_mul_of_pos_left hz₀ (by positivity)
    linarith
  have hr₀_gt : 2 * Real.pi * ε < r₀ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi * ε)]
    exact Real.sqrt_lt_sqrt (by positivity) hrad_gt
  have hr₀_pos : 0 < r₀ := lt_trans (by positivity) hr₀_gt
  set u₀ := Real.sign z₀ * (2 * Real.pi * ε / r₀)
  have hu₀_abs : |u₀| = 2 * Real.pi * ε / r₀ := by
    dsimp [u₀]
    rw [abs_mul, abs_sign_of_ne_zero' hz₀_ne, one_mul, abs_of_pos (div_pos (by positivity) hr₀_pos)]
  have hu₀_lt_one : |u₀| < 1 := by rw [hu₀_abs, div_lt_one hr₀_pos]; exact hr₀_gt
  have hu₀_Ioo : u₀ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hu₀_lt_one
  have hsin_θ₀ : Real.sin θ₀ = u₀ := Real.sin_arcsin hu₀_Ioo.1.le hu₀_Ioo.2.le
  have hcos_θ₀ : 0 < Real.cos θ₀ := by
    dsimp [θ₀]; rw [Real.cos_arcsin]
    exact Real.sqrt_pos.mpr (by nlinarith [sq_abs u₀, hu₀_lt_one, abs_nonneg u₀])
  have hθ₀_Ioo : θ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by rw [← Real.arcsin_neg_one]; exact Real.arcsin_lt_arcsin le_rfl hu₀_Ioo.1 hu₀_Ioo.2.le,
      by rw [← Real.arcsin_one]; exact Real.arcsin_lt_arcsin hu₀_Ioo.1.le hu₀_Ioo.2 le_rfl⟩
  have hθ₀_mem : θ₀ ∈ Ioo (-(Real.pi / 2)) 0 ∪ Ioo 0 (Real.pi / 2) := by
    rcases lt_or_gt_of_ne hz₀_ne with hneg | hpos
    · refine Or.inl ⟨hθ₀_Ioo.1, ?_⟩
      have hu_neg : u₀ < 0 := by
        dsimp [u₀]; rw [Real.sign_of_neg hneg]
        linarith [div_pos (by positivity : 0 < 2 * Real.pi * ε) hr₀_pos]
      simpa [θ₀] using Real.arcsin_lt_zero.mpr hu_neg
    · refine Or.inr ⟨?_, hθ₀_Ioo.2⟩
      have hu_pos : 0 < u₀ := by
        dsimp [u₀]; rw [Real.sign_of_pos hpos]
        linarith [div_pos (by positivity : 0 < 2 * Real.pi * ε) hr₀_pos]
      simpa [θ₀] using Real.arcsin_pos.mpr hu_pos
  have hr_sin : r₀ * |Real.sin θ₀| = 2 * Real.pi * ε := by
    rw [hsin_θ₀, hu₀_abs, mul_div_cancel₀ _ hr₀_pos.ne']
  have hsin_ne : Real.sin θ₀ ≠ 0 := fun h0 ↦
    (div_pos (by positivity : 0 < 2 * Real.pi * ε) hr₀_pos).ne'
      (by rw [← hu₀_abs, ← hsin_θ₀, h0, abs_zero])
  refine ⟨hr₀_gt, hθ₀_mem, hsin_θ₀, hcos_θ₀, hr_sin, fun φ ↦ ?_⟩
  have hconj := expEpsCircle_conjTime hε hsin_ne (φ : AddCircle (2 * Real.pi))
  rw [expEpsCircle_coe, show 2 * Real.pi * ε / |Real.sin θ₀| = r₀ by
    rw [← hr_sin, mul_div_cancel_right₀ _ (abs_pos.mpr hsin_ne).ne']] at hconj
  rw [hconj]; refine Prod.ext rfl (Prod.ext rfl ?_)
  have hr₀_sq : r₀ ^ 2 = 4 * Real.pi * |z₀| - 4 * Real.pi ^ 2 * ε ^ 2 :=
    Real.sq_sqrt (by linarith [hrad_gt, sq_nonneg (2 * Real.pi * ε)])
  have hsin_sq : Real.sin θ₀ ^ 2 = 4 * Real.pi ^ 2 * ε ^ 2 / r₀ ^ 2 := by
    rw [← sq_abs, hsin_θ₀, hu₀_abs, div_pow]; ring
  have hmag : Real.pi * ε ^ 2 * ((1 + Real.sin θ₀ ^ 2) / Real.sin θ₀ ^ 2) = |z₀| := by
    rw [hsin_sq]
    have h4pi : (4 * Real.pi ^ 2 * ε ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [h4pi, hr₀_pos.ne']
    rw [hr₀_sq]; ring
  have hsign_eq : Real.sign (Real.sin θ₀) * |z₀| = z₀ := by
    rw [hsin_θ₀]; dsimp [u₀]
    have hc_pos : 0 < 2 * Real.pi * ε / r₀ := div_pos (by positivity) hr₀_pos
    rcases lt_or_gt_of_ne hz₀_ne with hn | hp
    · rw [Real.sign_of_neg hn, neg_one_mul, Real.sign_of_neg (neg_neg_of_pos hc_pos),
        abs_of_neg hn]; ring
    · rw [Real.sign_of_pos hp, one_mul, Real.sign_of_pos hc_pos, abs_of_pos hp]; ring
  rw [hmag, hsign_eq]

private lemma hasDerivAt_expEps_conjEnd {ε z₀ : ℝ} (hε : 0 < ε)
    (hz₀ : 2 * Real.pi * ε ^ 2 < |z₀|) (φ : ℝ) :
    let r₀ := Real.sqrt (4 * Real.pi * |z₀| - 4 * Real.pi ^ 2 * ε ^ 2)
    let θ₀ := Real.arcsin (Real.sign z₀ * (2 * Real.pi * ε / r₀))
    HasDerivAt (expEps ε θ₀ φ)
      (Real.cos θ₀ * Real.cos φ, Real.cos θ₀ * Real.sin φ, ε * Real.sin θ₀) r₀ := by
  intro r₀ θ₀
  obtain ⟨hr₀_gt, -, hsin_θ₀, -, -, hexp⟩ := conjAxisAngle_spec hε hz₀
  have hr₀_pos : 0 < r₀ := lt_trans (by positivity) hr₀_gt
  have hz₀_ne : z₀ ≠ 0 := abs_pos.mp (lt_trans (by positivity) hz₀)
  have hdiff : DifferentiableAt ℝ (expEps ε θ₀ φ) r₀ :=
    (contDiff_expEps ε θ₀ φ).differentiable (by simp) r₀
  have hadm : deriv (expEps ε θ₀ φ) r₀ =
      (expControl ε θ₀ φ r₀).1 • frameX₁ (expEps ε θ₀ φ r₀) +
        (expControl ε θ₀ φ r₀).2.1 • frameX₂ (expEps ε θ₀ φ r₀) +
        (ε * (expControl ε θ₀ φ r₀).2.2) • frameX₃ (expEps ε θ₀ φ r₀) :=
    (hasDerivAt_expEps_eq_frame hε.ne' θ₀ φ r₀).deriv
  rw [hexp φ] at hadm
  have hphase : Real.sin θ₀ / ε * r₀ = Real.sign z₀ * (2 * Real.pi) := by
    rw [hsin_θ₀, show Real.sqrt (4 * Real.pi * |z₀| - 4 * Real.pi ^ 2 * ε ^ 2) = r₀ from rfl]
    field_simp [hε.ne', hr₀_pos.ne']
  have htrig : Real.cos (φ + Real.sin θ₀ / ε * r₀) = Real.cos φ ∧
      Real.sin (φ + Real.sin θ₀ / ε * r₀) = Real.sin φ := by
    rw [hphase]
    rcases lt_or_gt_of_ne hz₀_ne with hn | hp
    · rw [Real.sign_of_neg hn, neg_one_mul, ← sub_eq_add_neg, Real.cos_sub_two_pi,
        Real.sin_sub_two_pi]; exact ⟨rfl, rfl⟩
    · rw [Real.sign_of_pos hp, one_mul, Real.cos_add_two_pi, Real.sin_add_two_pi]
      exact ⟨rfl, rfl⟩
  have hval : deriv (expEps ε θ₀ φ) r₀ =
      (Real.cos θ₀ * Real.cos φ, Real.cos θ₀ * Real.sin φ, ε * Real.sin θ₀) := by
    rw [hadm, expControl_fst, expControl_snd_fst, expControl_snd_snd, htrig.1, htrig.2,
      frameX₁_apply, frameX₂_apply, frameX₃_apply]
    ext <;> simp
  exact hval ▸ hdiff.hasDerivAt

/-- Non-differentiability of `distFromOrigin ε hε` strictly inside the cut-locus rays
`{x = y = 0, |z| > 2π ε²}`. -/
theorem not_differentiableAt_distFromOrigin_of_gt {ε : ℝ} (hε : 0 < ε) {q : ℝ × ℝ × ℝ}
    (hq1 : q.1 = 0) (hq2 : q.2.1 = 0) (hqz : 2 * Real.pi * ε ^ 2 < |q.2.2|) :
    ¬ DifferentiableAt ℝ (distFromOrigin ε hε) q := by
  intro hd
  set z₀ := q.2.2
  have hq_eq : q = (0, 0, z₀) := Prod.ext hq1 (Prod.ext hq2 rfl)
  have hz₀_ne : z₀ ≠ 0 := abs_pos.mp (lt_trans (by positivity) hqz)
  obtain ⟨hr₀_gt, -, hsin_θ₀, hcos_θ₀, hr_sin, hexp⟩ := conjAxisAngle_spec hε hqz
  set r₀ := Real.sqrt (4 * Real.pi * |z₀| - 4 * Real.pi ^ 2 * ε ^ 2)
  set θ₀ := Real.arcsin (Real.sign z₀ * (2 * Real.pi * ε / r₀))
  have hr₀_pos : 0 < r₀ := lt_trans (by positivity) hr₀_gt
  have hsin_ne : Real.sin θ₀ ≠ 0 := fun hs0 ↦
    (by positivity : (0 : ℝ) < 2 * Real.pi * ε).ne (by rwa [hs0, abs_zero, mul_zero] at hr_sin)
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ (distFromOrigin ε hε) q
  have hL_ray (φ : ℝ) :
      L (Real.cos θ₀ * Real.cos φ, Real.cos θ₀ * Real.sin φ, ε * Real.sin θ₀) = 1 := by
    have hγ_end : expEps ε θ₀ φ r₀ = q := (hexp φ).trans hq_eq.symm
    have hγ_d := hasDerivAt_expEps_conjEnd hε hqz φ
    have hfd : HasFDerivAt (distFromOrigin ε hε) L (expEps ε θ₀ φ r₀) := by
      rw [hγ_end]; exact hd.hasFDerivAt
    have hcomp : HasDerivWithinAt (distFromOrigin ε hε ∘ expEps ε θ₀ φ)
        (L (Real.cos θ₀ * Real.cos φ, Real.cos θ₀ * Real.sin φ, ε * Real.sin θ₀))
        (Icc 0 r₀) r₀ := (hfd.comp_hasDerivAt r₀ hγ_d).hasDerivWithinAt
    have hid : HasDerivWithinAt (distFromOrigin ε hε ∘ expEps ε θ₀ φ) 1 (Icc 0 r₀) r₀ := by
      refine (hasDerivWithinAt_id r₀ (Icc 0 r₀)).congr (fun t ht ↦ ?_) ?_
      · rw [Function.comp_apply, distFromOrigin_def, ← expEpsCircle_coe]
        exact (dist_heisenbergSpace_expEpsCircle_eq_self_iff_of_sin_ne_zero hε hsin_ne _ ht.1).mpr
          ((le_div_iff₀ (abs_pos.mpr hsin_ne)).mpr
            ((mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)).trans_eq hr_sin))
      · rw [Function.comp_apply, distFromOrigin_def, ← expEpsCircle_coe]
        exact (dist_heisenbergSpace_expEpsCircle_eq_self_iff_of_sin_ne_zero hε hsin_ne _
          hr₀_pos.le).mpr ((le_div_iff₀ (abs_pos.mpr hsin_ne)).mpr hr_sin.le)
    exact UniqueDiffWithinAt.eq_deriv _
      (uniqueDiffOn_Icc hr₀_pos r₀ (right_mem_Icc.mpr hr₀_pos.le)) hcomp hid
  have hL0 := hL_ray 0
  have hLpi := hL_ray Real.pi
  rw [Real.cos_zero, Real.sin_zero, mul_one, mul_zero] at hL0
  rw [Real.cos_pi, Real.sin_pi, mul_neg_one, mul_zero] at hLpi
  have hLz_inv : (2 * ε * Real.sin θ₀) * L (0, 0, 1) = 2 := by
    have hsum : ((2 * ε * Real.sin θ₀) • ((0, 0, 1) : ℝ × ℝ × ℝ)) =
        (Real.cos θ₀, 0, ε * Real.sin θ₀) + (-Real.cos θ₀, 0, ε * Real.sin θ₀) := by
      ext <;> simp; ring
    have := congrArg L hsum
    rwa [map_smul, smul_eq_mul, map_add, hL0, hLpi, show (1 : ℝ) + 1 = 2 by norm_num] at this
  let ζ : ℝ → ℝ × ℝ × ℝ := fun z ↦ (0, 0, z)
  have hζ_d : HasDerivAt ζ (0, 0, 1) z₀ :=
    (hasDerivAt_const z₀ (0 : ℝ)).prodMk ((hasDerivAt_const z₀ (0 : ℝ)).prodMk (hasDerivAt_id z₀))
  have hcomp_z : HasDerivAt (distFromOrigin ε hε ∘ ζ) (L (0, 0, 1)) z₀ := by
    have hfd : HasFDerivAt (distFromOrigin ε hε) L (ζ z₀) := by
      rw [show ζ z₀ = q from hq_eq.symm]; exact hd.hasFDerivAt
    exact hfd.comp_hasDerivAt z₀ hζ_d
  let fz : ℝ → ℝ := fun z ↦ Real.sqrt (4 * Real.pi * (Real.sign z₀ * z) - 4 * Real.pi ^ 2 * ε ^ 2)
  have hfz_eq : fz =ᶠ[𝓝 z₀] (distFromOrigin ε hε ∘ ζ) := by
    have hopen : IsOpen {z : ℝ | 2 * Real.pi * ε ^ 2 < |z| ∧ 0 < z₀ * z} :=
      (isOpen_lt continuous_const continuous_abs).inter
        (isOpen_lt continuous_const (continuous_const.mul continuous_id))
    filter_upwards [hopen.mem_nhds ⟨hqz, mul_self_pos.mpr hz₀_ne⟩] with z ⟨hz_gt, hz_mul⟩
    have habs_z : Real.sign z₀ * z = |z| := by
      rcases lt_or_gt_of_ne hz₀_ne with hn | hp
      · have hzn : z < 0 := by nlinarith
        rw [Real.sign_of_neg hn, abs_of_neg hzn]; ring
      · have hzp : 0 < z := by nlinarith
        rw [Real.sign_of_pos hp, abs_of_pos hzp]; ring
    dsimp [fz, ζ]; rw [distFromOrigin_def, dist_heisenbergSpace_vertical_of_ge hε hz_gt.le, habs_z]
  have hsign_z₀ : Real.sign z₀ * z₀ = |z₀| := by
    rcases lt_or_gt_of_ne hz₀_ne with hn | hp
    · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
    · rw [Real.sign_of_pos hp, abs_of_pos hp]; ring
  have hrad_ne : 4 * Real.pi * (Real.sign z₀ * z₀) - 4 * Real.pi ^ 2 * ε ^ 2 ≠ 0 := by
    rw [hsign_z₀,
      show 4 * Real.pi * |z₀| - 4 * Real.pi ^ 2 * ε ^ 2 = r₀ ^ 2 from
        (Real.sq_sqrt (by nlinarith [hqz, Real.pi_pos, sq_nonneg ε])).symm]
    exact (sq_pos_of_pos hr₀_pos).ne'
  have hfz_d : HasDerivAt fz (Real.sin θ₀ / ε) z₀ := by
    have hlin : HasDerivAt (fun z ↦ 4 * Real.pi * (Real.sign z₀ * z) - 4 * Real.pi ^ 2 * ε ^ 2)
        (4 * Real.pi * Real.sign z₀) z₀ := by
      simpa [mul_assoc] using
        (((hasDerivAt_id z₀).const_mul (Real.sign z₀)).const_mul (4 * Real.pi)).sub_const
          (4 * Real.pi ^ 2 * ε ^ 2)
    refine ((Real.hasDerivAt_sqrt hrad_ne).comp z₀ hlin).congr_deriv ?_
    rw [hsign_z₀, show Real.sqrt (4 * Real.pi * |z₀| - 4 * Real.pi ^ 2 * ε ^ 2) = r₀ from rfl,
      hsin_θ₀]
    field_simp [hε.ne', hr₀_pos.ne']; ring
  have hLz_val : L (0, 0, 1) = Real.sin θ₀ / ε :=
    hcomp_z.unique (hfz_d.congr_of_eventuallyEq hfz_eq.symm)
  rw [hLz_val] at hLz_inv
  have hsin_sq_one : Real.sin θ₀ ^ 2 = 1 := by field_simp [hε.ne'] at hLz_inv; linarith
  nlinarith [Real.cos_sq_add_sin_sq θ₀, sq_pos_of_pos hcos_θ₀, hsin_sq_one]

/-- Failure of `C^2` smoothness of `distFromOrigin ε hε` at the cut-locus boundary endpoints
`(0, 0, ±2π ε²)`. -/
theorem not_contDiffAt_two_distFromOrigin_boundary {ε : ℝ} (hε : 0 < ε) {q : ℝ × ℝ × ℝ}
    (hq1 : q.1 = 0) (hq2 : q.2.1 = 0) (hqz : |q.2.2| = 2 * Real.pi * ε ^ 2) :
    ¬ ContDiffAt ℝ 2 (distFromOrigin ε hε) q := by
  intro hcd
  set z₀ := q.2.2
  set s := Real.sign z₀
  set t₀ := 2 * Real.pi * ε ^ 2
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  have hz₀_ne : z₀ ≠ 0 := abs_pos.mp (hqz ▸ ht₀_pos)
  have hs_abs : |s| = 1 := abs_sign_of_ne_zero' hz₀_ne
  have hst₀ : s * t₀ = z₀ := by
    dsimp [s]; rw [← hqz]
    rcases lt_or_gt_of_ne hz₀_ne with hn | hp
    · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
    · rw [Real.sign_of_pos hp, abs_of_pos hp]; ring
  let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (0, 0, s * t)
  have hγ_t₀ : γ t₀ = q := Prod.ext hq1.symm (Prod.ext hq2.symm hst₀)
  have hγ_cd : ContDiffAt ℝ 2 γ t₀ :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_const.mul contDiffAt_id))
  let h : ℝ → ℝ := distFromOrigin ε hε ∘ γ
  have hh_cd : ContDiffAt ℝ 2 h t₀ := (show ContDiffAt ℝ 2 (distFromOrigin ε hε) (γ t₀) from
    hγ_t₀ ▸ hcd).comp t₀ hγ_cd
  have hdh_cd : ContDiffAt ℝ 1 (deriv h) t₀ := hh_cd.derivWithin (m := 1) (by norm_num)
  have hdh_diff : DifferentiableAt ℝ (deriv h) t₀ := hdh_cd.differentiableAt one_ne_zero
  have hdh_left : ∀ t ∈ Ioo 0 t₀, deriv h t = 1 / ε := fun t ht ↦ by
    have hev : h =ᶠ[𝓝 t] fun u ↦ u / ε := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      have habs : |s * u| = u := by rw [abs_mul, hs_abs, one_mul, abs_of_pos hu.1]
      dsimp [h, γ]
      rw [distFromOrigin_def, dist_heisenbergSpace_vertical_of_le hε (by rw [habs]; exact hu.2.le),
        habs]
    exact ((hev.hasDerivAt_iff).mpr (((hasDerivAt_id t).div_const ε))).deriv
  have hdh_t₀ : deriv h t₀ = 1 / ε := by
    have hcl : t₀ ∈ closure (Ioo 0 t₀) := by rw [closure_Ioo ht₀_pos.ne]; exact ⟨ht₀_pos.le, le_rfl⟩
    have : (𝓝[Ioo 0 t₀] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    refine tendsto_nhds_unique
      (hdh_diff.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo 0 t₀))) ?_
    exact tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hdh_left t ht).symm)
  have hd2_left : HasDerivWithinAt (deriv h) 0 (Ioc 0 t₀) t₀ := by
    refine (hasDerivWithinAt_const t₀ (Ioc 0 t₀) (1 / ε)).congr (fun t ht ↦ ?_) hdh_t₀
    rcases ht.2.lt_or_eq with hlt | rfl
    · exact hdh_left t ⟨ht.1, hlt⟩
    · exact hdh_t₀
  have hd2_eq_zero : deriv (deriv h) t₀ = 0 :=
    ((uniqueDiffOn_Ioc 0 t₀) t₀ ⟨ht₀_pos, le_rfl⟩).eq_deriv _
      (hdh_diff.hasDerivAt.hasDerivWithinAt) hd2_left
  let φ : ℝ → ℝ := fun t ↦ 2 * Real.pi / Real.sqrt (4 * Real.pi * t - 4 * Real.pi ^ 2 * ε ^ 2)
  have hdh_right : ∀ t ∈ Ici t₀, deriv h t = φ t := fun t (ht : t₀ ≤ t) ↦ by
    rcases ht.eq_or_lt with rfl | hlt
    · rw [hdh_t₀]; dsimp [φ, t₀]
      rw [show 4 * Real.pi * (2 * Real.pi * ε ^ 2) - 4 * Real.pi ^ 2 * ε ^ 2 =
          (2 * Real.pi * ε) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
      field_simp [hε.ne', Real.pi_pos.ne']
    · have ht_pos : 0 < t := lt_trans ht₀_pos hlt
      have hev : h =ᶠ[𝓝 t] fun u ↦ Real.sqrt (4 * Real.pi * u - 4 * Real.pi ^ 2 * ε ^ 2) := by
        filter_upwards [Ioi_mem_nhds hlt] with u (hu : t₀ < u)
        have hu_pos : 0 < u := lt_trans ht₀_pos hu
        have habs : |s * u| = u := by rw [abs_mul, hs_abs, one_mul, abs_of_pos hu_pos]
        dsimp [h, γ]
        rw [distFromOrigin_def, dist_heisenbergSpace_vertical_of_ge hε (by rw [habs]; exact hu.le),
          habs]
      have hrad_pos : 0 < 4 * Real.pi * t - 4 * Real.pi ^ 2 * ε ^ 2 := by
        dsimp [t₀] at hlt
        nlinarith [mul_lt_mul_of_pos_left hlt (by positivity : 0 < 4 * Real.pi)]
      have hd_sqrt : HasDerivAt (fun u ↦ Real.sqrt (4 * Real.pi * u - 4 * Real.pi ^ 2 * ε ^ 2))
          (φ t) t := by
        have hlin : HasDerivAt (fun u ↦ 4 * Real.pi * u - 4 * Real.pi ^ 2 * ε ^ 2)
            (4 * Real.pi) t := by
          simpa using
            ((hasDerivAt_id t).const_mul (4 * Real.pi)).sub_const (4 * Real.pi ^ 2 * ε ^ 2)
        refine ((Real.hasDerivAt_sqrt hrad_pos.ne').comp t hlin).congr_deriv ?_
        dsimp [φ]; field_simp [(Real.sqrt_pos.mpr hrad_pos).ne']; ring
      exact ((hev.hasDerivAt_iff).mpr hd_sqrt).deriv
  have hφ_deriv : HasDerivAt φ (-1 / (2 * Real.pi * ε ^ 3)) t₀ := by
    have hrad_t₀ : 4 * Real.pi * t₀ - 4 * Real.pi ^ 2 * ε ^ 2 = (2 * Real.pi * ε) ^ 2 := by
      dsimp [t₀]; ring
    have hrad_ne : 4 * Real.pi * t₀ - 4 * Real.pi ^ 2 * ε ^ 2 ≠ 0 := by
      rw [hrad_t₀]; positivity
    have hlin : HasDerivAt (fun u ↦ 4 * Real.pi * u - 4 * Real.pi ^ 2 * ε ^ 2)
        (4 * Real.pi) t₀ := by
      simpa using
        ((hasDerivAt_id t₀).const_mul (4 * Real.pi)).sub_const (4 * Real.pi ^ 2 * ε ^ 2)
    have hsq_d : HasDerivAt (fun u ↦ Real.sqrt (4 * Real.pi * u - 4 * Real.pi ^ 2 * ε ^ 2))
        (1 / (2 * Real.sqrt (4 * Real.pi * t₀ - 4 * Real.pi ^ 2 * ε ^ 2)) * (4 * Real.pi)) t₀ :=
      (Real.hasDerivAt_sqrt hrad_ne).comp t₀ hlin
    have hsqrt_t₀ : Real.sqrt (4 * Real.pi * t₀ - 4 * Real.pi ^ 2 * ε ^ 2) = 2 * Real.pi * ε := by
      rw [hrad_t₀, Real.sqrt_sq (by positivity)]
    refine ((hasDerivAt_const t₀ (2 * Real.pi)).div hsq_d
      (by rw [hsqrt_t₀]; positivity)).congr_deriv ?_
    rw [hsqrt_t₀]; field_simp [hε.ne', Real.pi_pos.ne']; ring
  have hd2_right : HasDerivWithinAt (deriv h) (-1 / (2 * Real.pi * ε ^ 3)) (Ici t₀) t₀ :=
    hφ_deriv.hasDerivWithinAt.congr hdh_right (hdh_right t₀ (mem_Ici.mpr le_rfl))
  have hd2_eq_neg : deriv (deriv h) t₀ = -1 / (2 * Real.pi * ε ^ 3) :=
    (uniqueDiffWithinAt_Ici t₀).eq_deriv _
      (hdh_diff.hasDerivAt.hasDerivWithinAt) hd2_right
  have hne : (-1 / (2 * Real.pi * ε ^ 3) : ℝ) ≠ 0 :=
    div_ne_zero (by norm_num) (by positivity)
  exact hne (hd2_eq_neg.symm.trans hd2_eq_zero)

/-- **Proposition 3(1), coordinate form** (lines 358–360 & 367 of `riem_heis.tex`):
`distFromOrigin ε hε` is `C^∞` at `q ∈ ℝ³` if and only if `q ∉ cutSetFamily ε ∪ {0}`. -/
theorem contDiffAt_distFromOrigin_iff {ε : ℝ} (hε : 0 < ε) (q : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ ∞ (distFromOrigin ε hε) q ↔ q ∉ cutSetFamily ε ∪ {0} := by
  refine ⟨fun hcd hmem ↦ ?_, contDiffAt_distFromOrigin_of_not_mem hε⟩
  rcases hmem with hcut | rfl
  · obtain ⟨hq1, hq2, hqz⟩ := (mem_cutSetFamily_of_ne_zero hε.ne').mp hcut
    rcases hqz.eq_or_lt with heq | hlt
    · exact not_contDiffAt_two_distFromOrigin_boundary hε hq1 hq2 heq.symm (hcd.of_le (by simp))
    · exact not_differentiableAt_distFromOrigin_of_gt hε hq1 hq2 hlt
        (hcd.differentiableAt (by simp))
  · exact not_differentiableAt_distFromOrigin_zero hε (hcd.differentiableAt (by simp))

/-- **Proposition 3(1), intrinsic manifold form** (lines 358–360 & 367 of `riem_heis.tex`):
the Riemannian distance `dist (toHeisenberg ε hε 0)` on `HeisenbergSpace ε hε` is `C^∞` at `p`
if and only if `p` belongs neither to `cutLocus 0` nor to `{0}`. -/
theorem contMDiffAt_dist_heisenbergSpace_zero_iff {ε : ℝ} (hε : 0 < ε)
    (p : HeisenbergSpace ε hε) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (dist (toHeisenberg ε hε 0)) p ↔
      p ∉ cutLocus 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0) ∪
        {toHeisenberg ε hε 0} := by
  let Φ := toHeisenbergDiffeomorph ε hε
  have hsmooth_iff : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (dist (toHeisenberg ε hε 0)) p ↔
      ContDiffAt ℝ ∞ (distFromOrigin ε hε) (ofHeisenberg ε hε p) := by
    refine ⟨fun hm ↦ ?_, fun hc ↦ ?_⟩
    · have hm' : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (dist (toHeisenberg ε hε 0))
          (Φ (ofHeisenberg ε hε p)) := by simpa [Φ] using hm
      have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
          (dist (toHeisenberg ε hε 0) ∘ Φ) (ofHeisenberg ε hε p) :=
        hm'.comp _ Φ.contMDiff.contMDiffAt
      exact contMDiffAt_iff_contDiffAt.mp
        (show ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (distFromOrigin ε hε) _ from hcomp)
    · have hm0 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (distFromOrigin ε hε) (Φ.symm p) :=
        contMDiffAt_iff_contDiffAt.mpr hc
      have hcomp := hm0.comp p Φ.symm.contMDiff.contMDiffAt
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
      simp [distFromOrigin_def, Φ]
  have hmem_iff : p ∈ cutLocus 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0) ∪
        {toHeisenberg ε hε 0} ↔ ofHeisenberg ε hε p ∈ cutSetFamily ε ∪ {0} := by
    rw [cutLocus_heisenbergSpace_zero hε]
    simp only [mem_union, mem_image, mem_singleton_iff]
    refine or_congr ⟨?_, ?_⟩ ⟨fun h ↦ by rw [h]; simp, fun h ↦ ?_⟩
    · rintro ⟨q, hq, rfl⟩; simpa using hq
    · intro hp; exact ⟨ofHeisenberg ε hε p, hp, toHeisenberg_ofHeisenberg p⟩
    · rw [← toHeisenberg_ofHeisenberg p, h]
  rw [hsmooth_iff, contDiffAt_distFromOrigin_iff hε, hmem_iff]

end Papers.arxiv_2511_20491
