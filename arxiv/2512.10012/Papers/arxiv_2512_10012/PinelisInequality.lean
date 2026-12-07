module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Christian Fiedler,
   "Fuk-Nagaev inequality in smooth Banach spaces: Optimum bounds for distributions of
   heavy-tailed martingales", arXiv:2512.10012v2, https://arxiv.org/abs/2512.10012v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.TwoSmooth

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth-Space Hyperbolic Cosine Increment Inequality (arXiv:2512.10012v2)

Formalization of Pinelis's deterministic `(2, D)`-smooth Banach space hyperbolic cosine
increment inequality (Pinelis 1994, proof of Theorem 3.1, backing Section 4.3 Lemma 4.1 of
Mollenhauer–Fiedler 2025, *"Fuk–Nagaev inequality in smooth Banach spaces"*, `arXiv:2512.10012v2`):

* `Papers.arxiv_2512_10012.sinhDivNorm`: radial derivative factor
  `t * Real.sinh (t * ‖x‖) / ‖x‖` (defaulting to `0` at `‖x‖ = 0`).
* `Papers.arxiv_2512_10012.sinhDivNorm_nonneg` and
  `Papers.arxiv_2512_10012.sinhDivNorm_mul_norm_le`: nonnegativity and upper bound for
  `sinhDivNorm`.
* `Papers.arxiv_2512_10012.cosh_norm_add_le_linear`: sharp linear-`D` bound in any
  `(2, D)`-smooth real normed space `E`,
  `Real.cosh (t * ‖x + y‖) ≤ Real.cosh (t * ‖x‖) + sinhDivNorm t x * f y +
  D * Real.cosh (t * ‖x‖) * (Real.exp (t * ‖y‖) - 1 - t * ‖y‖)`.
* `Papers.arxiv_2512_10012.cosh_norm_add_le`: the `D ^ 2` corollary of
  `cosh_norm_add_le_linear`.

## Source correspondence

* `main.tex` (Section 4.3, Lemma 4.1, lines 847–869, following
  Pinelis 1994, proof of Theorem 3.1).
-/

public section

namespace Papers.arxiv_2512_10012

open Filter MeasureTheory NormedSpace Set
open scoped Topology

/-! ### 1. Deterministic smooth-space hyperbolic cosine increment inequality -/

/-- Radial derivative factor `t * Real.sinh (t * ‖x‖) / ‖x‖` (defaulting to `0` at `‖x‖ = 0`). -/
@[expose]
noncomputable def sinhDivNorm {E : Type*} [SeminormedAddCommGroup E] (t : ℝ) (x : E) : ℝ :=
  if ‖x‖ = 0 then 0 else t * Real.sinh (t * ‖x‖) / ‖x‖

/-- Definitional equality for `Papers.arxiv_2512_10012.sinhDivNorm`. -/
lemma sinhDivNorm_def {E : Type*} [SeminormedAddCommGroup E] (t : ℝ) (x : E) :
    sinhDivNorm t x = if ‖x‖ = 0 then 0 else t * Real.sinh (t * ‖x‖) / ‖x‖ := rfl

/-- Nonnegativity of `Papers.arxiv_2512_10012.sinhDivNorm` for `0 ≤ t`. -/
theorem sinhDivNorm_nonneg {E : Type*} [SeminormedAddCommGroup E] {t : ℝ} (ht : 0 ≤ t) (x : E) :
    0 ≤ sinhDivNorm t x := by
  rw [sinhDivNorm_def]
  split_ifs with hx
  · exact le_rfl
  · exact div_nonneg (mul_nonneg ht (Real.sinh_nonneg_iff.mpr (mul_nonneg ht (norm_nonneg x))))
      (norm_nonneg x)

/-- Upper bound `sinhDivNorm t x * ‖x‖ ≤ t * Real.cosh (t * ‖x‖)` for `0 ≤ t`. -/
theorem sinhDivNorm_mul_norm_le {E : Type*} [SeminormedAddCommGroup E] {t : ℝ} (ht : 0 ≤ t)
    (x : E) : sinhDivNorm t x * ‖x‖ ≤ t * Real.cosh (t * ‖x‖) := by
  rw [sinhDivNorm_def]
  split_ifs with hx
  · simp only [zero_mul]
    exact mul_nonneg ht (Real.cosh_pos _).le
  · rw [div_mul_cancel₀ _ hx]
    refine mul_le_mul_of_nonneg_left ?_ ht
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-(t * ‖x‖))]

private lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  let f : ℝ → ℝ := fun s ↦ s * Real.cosh s - Real.sinh s
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt f (s * Real.sinh s) s := by
    intro s _
    have h1 : HasDerivAt (fun x ↦ x * Real.cosh x) (1 * Real.cosh s + s * Real.sinh s) s :=
      (hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)
    have h2 := h1.sub (Real.hasDerivAt_sinh s)
    convert h2 using 1; ring
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous f).continuousOn
      (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hderiv s (interior_subset hs)).deriv]
        have hs0 : 0 ≤ s := (interior_subset hs : s ∈ Set.Ici 0)
        exact mul_nonneg hs0 (Real.sinh_nonneg_iff.mpr hs0))
  have h0 : f 0 ≤ f u := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  dsimp [f] at h0
  simp only [zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

private lemma cosh_add_le_cosh_mul_exp (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Real.cosh (a + b) ≤ Real.cosh a * Real.exp b := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add, neg_add, Real.exp_add]
  have hexp_le : Real.exp (-b) ≤ Real.exp b := Real.exp_le_exp.mpr (by linarith)
  have hnonneg : 0 ≤ Real.exp (-a) := (Real.exp_pos (-a)).le
  nlinarith

private lemma cosh_mono_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.cosh u ≤ Real.cosh v := by
  rw [Real.cosh_le_cosh, abs_of_nonneg hu, abs_of_nonneg (hu.trans huv)]
  exact huv

private noncomputable def phiEps (t eps s : ℝ) : ℝ :=
  Real.cosh (t * Real.sqrt (s + eps ^ 2))

private noncomputable def dphiEps (t eps s : ℝ) : ℝ :=
  t * Real.sinh (t * Real.sqrt (s + eps ^ 2)) / (2 * Real.sqrt (s + eps ^ 2))

private noncomputable def ddphiEps (t eps s : ℝ) : ℝ :=
  t ^ 2 * Real.cosh (t * Real.sqrt (s + eps ^ 2)) / (4 * (s + eps ^ 2)) -
    t * Real.sinh (t * Real.sqrt (s + eps ^ 2)) / (4 * Real.sqrt (s + eps ^ 2) ^ 3)

private lemma continuousOn_phiEps (t eps : ℝ) : ContinuousOn (phiEps t eps) (Set.Ici 0) := by
  unfold phiEps; fun_prop

private lemma continuousOn_dphiEps {t eps : ℝ} (heps : 0 < eps) :
    ContinuousOn (dphiEps t eps) (Set.Ici 0) := by
  unfold dphiEps
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ?_
  have : 0 ≤ s := hs
  positivity

private lemma continuousOn_ddphiEps {t eps : ℝ} (heps : 0 < eps) :
    ContinuousOn (ddphiEps t eps) (Set.Ici 0) := by
  unfold ddphiEps
  refine ContinuousOn.sub ?_ ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ?_
    have : 0 ≤ s := hs
    positivity
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ?_
    have : 0 ≤ s := hs
    have hpos : 0 < s + eps ^ 2 := by positivity
    positivity

private lemma hasDerivAt_add_sq (eps s : ℝ) : HasDerivAt (fun u : ℝ ↦ u + eps ^ 2) 1 s := by
  simpa using (hasDerivAt_id s : HasDerivAt id 1 s).add_const (eps ^ 2)

private lemma hasDerivAt_phiEps {t eps s : ℝ} (heps : 0 < eps) (hs : 0 ≤ s) :
    HasDerivAt (phiEps t eps) (dphiEps t eps s) s := by
  have hpos : 0 < s + eps ^ 2 := by positivity
  have hsqrt : HasDerivAt (fun u ↦ Real.sqrt (u + eps ^ 2))
      (1 / (2 * Real.sqrt (s + eps ^ 2))) s := by
    simpa using HasDerivAt.sqrt (hasDerivAt_add_sq eps s) hpos.ne'
  have hmul := hsqrt.const_mul t
  have hcosh := (Real.hasDerivAt_cosh (t * Real.sqrt (s + eps ^ 2))).comp s hmul
  convert hcosh using 1
  · ext u; rfl
  · unfold dphiEps; ring

private lemma hasDerivAt_dphiEps {t eps s : ℝ} (heps : 0 < eps) (hs : 0 ≤ s) :
    HasDerivAt (dphiEps t eps) (ddphiEps t eps s) s := by
  have hpos : 0 < s + eps ^ 2 := by positivity
  have hr_pos : 0 < Real.sqrt (s + eps ^ 2) := Real.sqrt_pos.mpr hpos
  have hsqrt : HasDerivAt (fun u ↦ Real.sqrt (u + eps ^ 2))
      (1 / (2 * Real.sqrt (s + eps ^ 2))) s := by
    simpa using HasDerivAt.sqrt (hasDerivAt_add_sq eps s) hpos.ne'
  have hnum : HasDerivAt (fun u ↦ t * Real.sinh (t * Real.sqrt (u + eps ^ 2)))
      (t * (Real.cosh (t * Real.sqrt (s + eps ^ 2)) *
        (t * (1 / (2 * Real.sqrt (s + eps ^ 2)))))) s :=
    ((Real.hasDerivAt_sinh _).comp s (hsqrt.const_mul t)).const_mul t
  have hden : HasDerivAt (fun u ↦ 2 * Real.sqrt (u + eps ^ 2))
      (2 * (1 / (2 * Real.sqrt (s + eps ^ 2)))) s := hsqrt.const_mul 2
  have hdiv := hnum.div hden (by positivity)
  convert hdiv using 1
  · ext u; rfl
  · unfold ddphiEps
    have hsq : Real.sqrt (s + eps ^ 2) ^ 2 = s + eps ^ 2 := Real.sq_sqrt hpos.le
    have hcube : Real.sqrt (s + eps ^ 2) ^ 3 = (s + eps ^ 2) * Real.sqrt (s + eps ^ 2) := by
      calc Real.sqrt (s + eps ^ 2) ^ 3 = Real.sqrt (s + eps ^ 2) ^ 2 * Real.sqrt (s + eps ^ 2) := by
            ring
        _ = (s + eps ^ 2) * Real.sqrt (s + eps ^ 2) := by rw [hsq]
    rw [hcube]
    field_simp [hpos.ne', hr_pos.ne']
    rw [hsq]
    ring

private lemma dphiEps_nonneg {t eps s : ℝ} (ht : 0 ≤ t) (heps : 0 < eps) (hs : 0 ≤ s) :
    0 ≤ dphiEps t eps s := by
  have hpos : 0 < s + eps ^ 2 := by positivity
  have hr_nn : 0 ≤ Real.sqrt (s + eps ^ 2) := Real.sqrt_nonneg _
  unfold dphiEps
  exact div_nonneg (mul_nonneg ht (Real.sinh_nonneg_iff.mpr (mul_nonneg ht hr_nn))) (by positivity)

private lemma ddphiEps_nonneg {t eps s : ℝ} (ht : 0 ≤ t) (heps : 0 < eps) (hs : 0 ≤ s) :
    0 ≤ ddphiEps t eps s := by
  have hpos : 0 < s + eps ^ 2 := by positivity
  set r := Real.sqrt (s + eps ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = s + eps ^ 2 := Real.sq_sqrt hpos.le
  have hsinh := sinh_le_mul_cosh (mul_nonneg ht hr.le)
  unfold ddphiEps
  have hr3 : r ^ 3 = (s + eps ^ 2) * r := by
    calc r ^ 3 = r ^ 2 * r := by ring
      _ = (s + eps ^ 2) * r := by rw [hr2]
  change 0 ≤ t ^ 2 * Real.cosh (t * r) / (4 * (s + eps ^ 2)) - t * Real.sinh (t * r) / (4 * r ^ 3)
  rw [hr3]
  have hrew : t ^ 2 * Real.cosh (t * r) / (4 * (s + eps ^ 2)) -
      t * Real.sinh (t * r) / (4 * ((s + eps ^ 2) * r)) =
      t * (t * r * Real.cosh (t * r) - Real.sinh (t * r)) / (4 * (s + eps ^ 2) * r) := by
    field_simp [hpos.ne', hr.ne']
  rw [hrew]
  exact div_nonneg (mul_nonneg ht (by linarith)) (by positivity)

private lemma phiEps_mono {t eps u v : ℝ} (ht : 0 ≤ t) (heps : 0 < eps) (hu : 0 ≤ u) (huv : u ≤ v) :
    phiEps t eps u ≤ phiEps t eps v := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_phiEps t eps)
    (fun s hs ↦
      (hasDerivAt_phiEps heps (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ ?_) hu (hu.trans huv) huv
  have hs0 : 0 ≤ s := (interior_subset hs : s ∈ Set.Ici 0)
  rw [(hasDerivAt_phiEps heps hs0).deriv]
  exact dphiEps_nonneg ht heps hs0

private lemma two_mul_dphiEps_add_four_mul_ddphiEps_le {D t eps s : ℝ} (hD : 1 ≤ D)
    (ht : 0 ≤ t) (heps : 0 < eps) (hs : 0 ≤ s) :
    2 * D * dphiEps t eps s + 4 * s * ddphiEps t eps s ≤ D * t ^ 2 * phiEps t eps s := by
  have hpos : 0 < s + eps ^ 2 := by positivity
  set r := Real.sqrt (s + eps ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = s + eps ^ 2 := Real.sq_sqrt hpos.le
  have hdd := ddphiEps_nonneg ht heps hs
  have hs_le : s ≤ s + eps ^ 2 := by linarith [sq_nonneg eps]
  have hstep1 : 4 * s * ddphiEps t eps s ≤ 4 * (s + eps ^ 2) * ddphiEps t eps s :=
    mul_le_mul_of_nonneg_right (by linarith) hdd
  have hid : 2 * dphiEps t eps s + 4 * (s + eps ^ 2) * ddphiEps t eps s =
      t ^ 2 * phiEps t eps s := by
    unfold dphiEps ddphiEps phiEps
    change 2 * (t * Real.sinh (t * r) / (2 * r)) +
      4 * (s + eps ^ 2) * (t ^ 2 * Real.cosh (t * r) / (4 * (s + eps ^ 2)) -
        t * Real.sinh (t * r) / (4 * r ^ 3)) = t ^ 2 * Real.cosh (t * r)
    have hr3 : r ^ 3 = (s + eps ^ 2) * r := by
      calc r ^ 3 = r ^ 2 * r := by ring
        _ = (s + eps ^ 2) * r := by rw [hr2]
    rw [hr3]
    field_simp [hpos.ne', hr.ne']; ring
  have hD_step : 2 * dphiEps t eps s + 4 * (s + eps ^ 2) * ddphiEps t eps s ≤
      D * (2 * dphiEps t eps s + 4 * (s + eps ^ 2) * ddphiEps t eps s) := by
    have hnn : 0 ≤ 2 * dphiEps t eps s + 4 * (s + eps ^ 2) * ddphiEps t eps s := by
      rw [hid]; unfold phiEps; positivity
    nlinarith
  have hD_dd : 4 * (s + eps ^ 2) * ddphiEps t eps s ≤
      D * (4 * (s + eps ^ 2) * ddphiEps t eps s) := by
    have hnn : 0 ≤ 4 * (s + eps ^ 2) * ddphiEps t eps s := mul_nonneg (by positivity) hdd
    nlinarith
  have hD_phi : D * (2 * dphiEps t eps s + 4 * (s + eps ^ 2) * ddphiEps t eps s) =
      D * t ^ 2 * phiEps t eps s := by rw [hid]; ring
  linarith

private lemma dualitySet_apply_le_norm_sq_sub {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {x : E} (y : E) {φ : StrongDual ℝ E}
    (hφ : φ ∈ TauCeti.dualitySet ℝ x) :
    2 * φ y ≤ ‖x + y‖ ^ 2 - ‖x‖ ^ 2 := by
  obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hφ
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hfx
  have h1 : ‖x‖ ^ 2 + φ y ≤ ‖x‖ * ‖x + y‖ := by
    calc ‖x‖ ^ 2 + φ y = φ (x + y) := by rw [map_add, hfx]
      _ ≤ ‖φ (x + y)‖ := Real.le_norm_self _
      _ ≤ ‖φ‖ * ‖x + y‖ := φ.le_opNorm _
      _ = ‖x‖ * ‖x + y‖ := by rw [hfn]
  have h2 : 2 * (‖x‖ * ‖x + y‖) ≤ ‖x‖ ^ 2 + ‖x + y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖x + y‖)]
  linarith

private lemma phiEps_ray_bound {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {t eps : ℝ} (ht : 0 ≤ t) (x y : E) {θ : ℝ} (hθ0 : 0 ≤ θ) :
    phiEps t eps (‖x + θ • y‖ ^ 2) ≤ phiEps t eps (‖x‖ ^ 2) * Real.exp (t * θ * ‖y‖) := by
  have h1 : ‖x + θ • y‖ ≤ ‖x‖ + θ * ‖y‖ := by
    calc ‖x + θ • y‖ ≤ ‖x‖ + ‖θ • y‖ := norm_add_le _ _
      _ = ‖x‖ + θ * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hθ0]
  have hx_le_r : ‖x‖ ≤ Real.sqrt (‖x‖ ^ 2 + eps ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg x)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg eps])
  have hsq_le : ‖x + θ • y‖ ^ 2 + eps ^ 2 ≤
      (Real.sqrt (‖x‖ ^ 2 + eps ^ 2) + θ * ‖y‖) ^ 2 := by
    have hsq1 : ‖x + θ • y‖ ^ 2 ≤ (‖x‖ + θ * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq2 : (‖x‖ + θ * ‖y‖) ^ 2 + eps ^ 2 ≤
        (Real.sqrt (‖x‖ ^ 2 + eps ^ 2) + θ * ‖y‖) ^ 2 := by
      have hr2 : Real.sqrt (‖x‖ ^ 2 + eps ^ 2) ^ 2 = ‖x‖ ^ 2 + eps ^ 2 :=
        Real.sq_sqrt (by positivity)
      nlinarith [mul_nonneg hθ0 (norm_nonneg y)]
    linarith
  have hr_le : Real.sqrt (‖x + θ • y‖ ^ 2 + eps ^ 2) ≤
      Real.sqrt (‖x‖ ^ 2 + eps ^ 2) + θ * ‖y‖ :=
    (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
  unfold phiEps
  calc Real.cosh (t * Real.sqrt (‖x + θ • y‖ ^ 2 + eps ^ 2))
      ≤ Real.cosh (t * (Real.sqrt (‖x‖ ^ 2 + eps ^ 2) + θ * ‖y‖)) :=
        cosh_mono_nonneg (by positivity) (mul_le_mul_of_nonneg_left hr_le ht)
    _ = Real.cosh (t * Real.sqrt (‖x‖ ^ 2 + eps ^ 2) + t * θ * ‖y‖) := by ring_nf
    _ ≤ Real.cosh (t * Real.sqrt (‖x‖ ^ 2 + eps ^ 2)) * Real.exp (t * θ * ‖y‖) :=
        cosh_add_le_cosh_mul_exp _ (by positivity)

private lemma quad_increment_bounds {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} [IsTwoSmoothWith E D] (x y : E) (θ₀ u : ℝ) (hu0 : 0 ≤ u)
    {g₀ : StrongDual ℝ E} (hg₀ : g₀ ∈ TauCeti.dualitySet ℝ (x + θ₀ • y)) :
    2 * u * g₀ y ≤ ‖x + (θ₀ + u) • y‖ ^ 2 - ‖x + θ₀ • y‖ ^ 2 ∧
    ‖x + (θ₀ + u) • y‖ ^ 2 - ‖x + θ₀ • y‖ ^ 2 ≤ 2 * u * g₀ y + D * u ^ 2 * ‖y‖ ^ 2 := by
  have hrew : x + (θ₀ + u) • y = (x + θ₀ • y) + u • y := by rw [add_smul]; abel
  have hnorm_uy : ‖u • y‖ = u * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hu0]
  have hlow := dualitySet_apply_le_norm_sq_sub (u • y) hg₀
  have hhigh := IsTwoSmoothWith.norm_add_sq_le (D := D) (x + θ₀ • y) (u • y) hg₀
  rw [← hrew, map_smul, smul_eq_mul] at hlow hhigh
  rw [hnorm_uy] at hhigh
  constructor
  · linarith
  · have hsq : (u * ‖y‖) ^ 2 = u ^ 2 * ‖y‖ ^ 2 := by ring
    nlinarith [sq_nonneg D]

private lemma hasDerivAt_sq (u : ℝ) : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * u) u := by
  convert (hasDerivAt_id u : HasDerivAt id 1 u).mul (hasDerivAt_id u : HasDerivAt id 1 u) using 1
  · ext r; dsimp; ring
  · dsimp; ring

private lemma div_four_mul_add_one_le {δ a b : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    δ / (4 * (a + 1) * (b + 1)) * (a * b) ≤ δ / 4 := by
  have hnum : δ * (a * b) ≤ δ * ((a + 1) * (b + 1)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hδ
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma cosh_sqrt_p2_step {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} [IsTwoSmoothWith E D] {t eps δ : ℝ} (ht : 0 ≤ t) (heps : 0 < eps) (hδ : 0 < δ)
    (x y : E) {f : StrongDual ℝ E} {θ₀ h : ℝ} (hθ₀ : 0 ≤ θ₀) (hh_pos : 0 < h) (hθ₁ : θ₀ + h ≤ 1)
    {g₀ : StrongDual ℝ E} (hg₀ : g₀ ∈ TauCeti.dualitySet ℝ (x + θ₀ • y))
    (hs0_le : ‖x + θ₀ • y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2)
    (hg₀_abs : |g₀ y| ≤ (‖x‖ + ‖y‖) * ‖y‖)
    (hM₀ : dphiEps t eps (‖x + θ₀ • y‖ ^ 2) * (2 * g₀ y) ≤
      dphiEps t eps (‖x‖ ^ 2) * (2 * f y) +
        D * t * ‖y‖ * phiEps t eps (‖x‖ ^ 2) * (Real.exp (t * θ₀ * ‖y‖) - 1) + δ * θ₀)
    (hP2_0 : phiEps t eps (‖x + θ₀ • y‖ ^ 2) ≤
      phiEps t eps (‖x‖ ^ 2) + dphiEps t eps (‖x‖ ^ 2) * (2 * f y) * θ₀ +
        D * phiEps t eps (‖x‖ ^ 2) * (Real.exp (t * θ₀ * ‖y‖) - 1 - t * θ₀ * ‖y‖) +
        2 * δ * θ₀)
    {K₂' : ℝ} (hK₂'_nn : 0 ≤ K₂')
    (hK₂_bound : ∀ z ∈ Set.Icc (0 : ℝ) ((‖x‖ + 2 * ‖y‖) ^ 2 + D * ‖y‖ ^ 2 + 1),
      |ddphiEps t eps z| ≤ K₂')
    (hh_le_C₂ : h ≤ δ / (K₂' * (2 * ((‖x‖ + ‖y‖) * ‖y‖) + D * ‖y‖ ^ 2) *
      (2 * ((‖x‖ + ‖y‖) * ‖y‖) + 2 * D * ‖y‖ ^ 2) +
      dphiEps t eps (‖x + θ₀ • y‖ ^ 2) * (2 * D * ‖y‖ ^ 2) + 1)) :
    phiEps t eps (‖x + (θ₀ + h) • y‖ ^ 2) ≤
      phiEps t eps (‖x‖ ^ 2) + dphiEps t eps (‖x‖ ^ 2) * (2 * f y) * (θ₀ + h) +
        D * phiEps t eps (‖x‖ ^ 2) *
          (Real.exp (t * (θ₀ + h) * ‖y‖) - 1 - t * (θ₀ + h) * ‖y‖) +
        2 * δ * (θ₀ + h) := by
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const (E := E) (D := D)
  have hD_nn : 0 ≤ D := by linarith only [hD]
  have hθ₀_le_one : θ₀ ≤ 1 := by linarith only [hθ₁, hh_pos]
  set s₀ : ℝ := ‖x + θ₀ • y‖ ^ 2
  have hs₀_def : s₀ = ‖x + θ₀ • y‖ ^ 2 := rfl
  set M_g : ℝ := (‖x‖ + ‖y‖) * ‖y‖
  set C_s : ℝ := 2 * M_g + D * ‖y‖ ^ 2
  set C₂ : ℝ := K₂' * C_s * (2 * M_g + 2 * D * ‖y‖ ^ 2) +
    dphiEps t eps s₀ * (2 * D * ‖y‖ ^ 2)
  set M₀ : ℝ := dphiEps t eps (‖x‖ ^ 2) * (2 * f y) +
    D * t * ‖y‖ * phiEps t eps (‖x‖ ^ 2) * (Real.exp (t * θ₀ * ‖y‖) - 1) + δ * θ₀
  set B : ℝ := (‖x‖ + 2 * ‖y‖) ^ 2 + D * ‖y‖ ^ 2 + 1
  have hB_def : B = (‖x‖ + 2 * ‖y‖) ^ 2 + D * ‖y‖ ^ 2 + 1 := rfl
  have hd_nn : 0 ≤ dphiEps t eps s₀ := dphiEps_nonneg ht heps (sq_nonneg _)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let q : ℝ → ℝ := fun u ↦ s₀ + 2 * u * g₀ y + D * u ^ 2 * ‖y‖ ^ 2
  have hq_Icc : ∀ u ∈ Set.Icc (0 : ℝ) h, q u ∈ Set.Icc 0 B := by
    intro u hu
    have hu1 : u ≤ 1 := hu.2.trans (by linarith only [hθ₀, hθ₁])
    have hhigh := (quad_increment_bounds (D := D) x y θ₀ u hu.1 hg₀).2
    have h0_le : 0 ≤ q u := by
      dsimp only [q]
      rw [hs₀_def]
      have hs_nn : 0 ≤ ‖x + (θ₀ + u) • y‖ ^ 2 := sq_nonneg _
      have h1 : ‖x + (θ₀ + u) • y‖ ^ 2 ≤
          ‖x + θ₀ • y‖ ^ 2 + (2 * u * g₀ y + D * u ^ 2 * ‖y‖ ^ 2) := by
        calc ‖x + (θ₀ + u) • y‖ ^ 2
            = (‖x + (θ₀ + u) • y‖ ^ 2 - ‖x + θ₀ • y‖ ^ 2) + ‖x + θ₀ • y‖ ^ 2 :=
              (sub_add_cancel _ _).symm
          _ ≤ (2 * u * g₀ y + D * u ^ 2 * ‖y‖ ^ 2) + ‖x + θ₀ • y‖ ^ 2 :=
              add_le_add_left hhigh _
          _ = ‖x + θ₀ • y‖ ^ 2 + (2 * u * g₀ y + D * u ^ 2 * ‖y‖ ^ 2) := add_comm _ _
      exact hs_nn.trans (h1.trans_eq (by ring))
    have h_le_B : q u ≤ B := by
      dsimp only [q]
      have hgu : u * g₀ y ≤ 1 * M_g := by
        calc u * g₀ y ≤ u * |g₀ y| := mul_le_mul_of_nonneg_left (le_abs_self _) hu.1
          _ ≤ 1 * M_g := mul_le_mul hu1 hg₀_abs (abs_nonneg _) zero_le_one
      have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu.1, hu1]
      have hM_def : M_g = (‖x‖ + ‖y‖) * ‖y‖ := rfl
      rw [hs₀_def, hB_def]
      rw [hM_def] at hgu
      have hDu2 : D * u ^ 2 * ‖y‖ ^ 2 ≤ D * ‖y‖ ^ 2 := by
        calc D * u ^ 2 * ‖y‖ ^ 2 = (D * ‖y‖ ^ 2) * u ^ 2 := by ring
          _ ≤ (D * ‖y‖ ^ 2) * 1 := mul_le_mul_of_nonneg_left hu2 (by positivity)
          _ = D * ‖y‖ ^ 2 := mul_one _
      have hsq1 : (‖x‖ + ‖y‖) ^ 2 + 2 * ((‖x‖ + ‖y‖) * ‖y‖) ≤ (‖x‖ + 2 * ‖y‖) ^ 2 := by
        nlinarith only [sq_nonneg ‖y‖]
      linarith only [hs0_le, hgu, hDu2, hsq1]
    exact ⟨h0_le, h_le_B⟩
  have hd_lip : ∀ u ∈ Set.Icc (0 : ℝ) h,
      |dphiEps t eps (q u) - dphiEps t eps s₀| ≤ K₂' * (C_s * u) := by
    intro u hu
    have hq0 : q 0 = s₀ := by dsimp [q]; ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := dphiEps t eps) (f' := ddphiEps t eps) (s := Set.Icc 0 B) (C := K₂')
      (fun z hz ↦ (hasDerivAt_dphiEps heps hz.1).hasDerivWithinAt)
      (fun z hz ↦ (Real.norm_eq_abs _).le.trans (hK₂_bound z hz))
      (convex_Icc 0 B) (hq_Icc 0 ⟨le_rfl, hh_pos.le⟩) (hq_Icc u hu)
    rw [hq0, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hqu_diff : |q u - s₀| ≤ C_s * u := by
      dsimp [q, C_s]
      have hu1 : u ≤ 1 := hu.2.trans (by linarith)
      have hu2 : u ^ 2 ≤ u := by nlinarith [hu.1]
      have hterm1 : 2 * u * |g₀ y| ≤ 2 * u * M_g :=
        mul_le_mul_of_nonneg_left hg₀_abs (mul_nonneg two_pos.le hu.1)
      have hterm2 : D * u ^ 2 * ‖y‖ ^ 2 ≤ D * u * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 hD_nn) (sq_nonneg ‖y‖)
      calc |s₀ + 2 * u * g₀ y + D * u ^ 2 * ‖y‖ ^ 2 - s₀|
          = |2 * u * g₀ y + D * u ^ 2 * ‖y‖ ^ 2| := by ring_nf
        _ ≤ |2 * u * g₀ y| + |D * u ^ 2 * ‖y‖ ^ 2| := abs_add_le _ _
        _ = 2 * u * |g₀ y| + D * u ^ 2 * ‖y‖ ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hu.1,
              abs_of_nonneg (mul_nonneg (mul_nonneg hD_nn (sq_nonneg u)) (sq_nonneg ‖y‖))]
        _ ≤ 2 * u * M_g + D * u * ‖y‖ ^ 2 := add_le_add hterm1 hterm2
        _ = (2 * M_g + D * ‖y‖ ^ 2) * u := by ring
    exact hmvt.trans (mul_le_mul_of_nonneg_left hqu_diff hK₂'_nn)
  have hderiv_q : ∀ u ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt (fun r ↦ phiEps t eps (q r))
        (dphiEps t eps (q u) * (2 * g₀ y + 2 * D * u * ‖y‖ ^ 2)) u := by
    intro u hu
    have hq_d : HasDerivAt q (2 * g₀ y + 2 * D * u * ‖y‖ ^ 2) u := by
      dsimp [q]
      have h1 := ((hasDerivAt_const u s₀).add
        (((hasDerivAt_id u : HasDerivAt id 1 u).const_mul (2 : ℝ)).mul_const (g₀ y))).add
        (((hasDerivAt_sq u).const_mul D).mul_const (‖y‖ ^ 2))
      convert h1 using 1
      · ext r; simp only [Pi.add_apply, id_eq]
      · ring
    exact (hasDerivAt_phiEps heps (hq_Icc u hu).1).comp u hq_d
  have hq_contOn : ContinuousOn
      (fun u ↦ dphiEps t eps (q u) * (2 * g₀ y + 2 * D * u * ‖y‖ ^ 2)) (Set.Icc 0 h) := by
    refine ((continuousOn_dphiEps heps).comp ?_ (fun u hu ↦ (hq_Icc u hu).1)).mul
      (by fun_prop)
    dsimp [q]; fun_prop
  have hftc_q := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hderiv_q u (by rwa [Set.uIcc_of_le hh_pos.le] at hu))
    (hq_contOn.intervalIntegrable_of_Icc (μ := volume) hh_pos.le)
  have hq_int_le : ∫ u in (0 : ℝ)..h,
      dphiEps t eps (q u) * (2 * g₀ y + 2 * D * u * ‖y‖ ^ 2) ≤
      M₀ * h + C₂ * h ^ 2 / 2 := by
    have hpt : ∀ u ∈ Set.Icc (0 : ℝ) h,
        dphiEps t eps (q u) * (2 * g₀ y + 2 * D * u * ‖y‖ ^ 2) ≤ M₀ + C₂ * u := by
      intro u hu
      have hu1 : u ≤ 1 := hu.2.trans (by linarith)
      have hsplit : dphiEps t eps (q u) * (2 * g₀ y + 2 * D * u * ‖y‖ ^ 2) =
          (dphiEps t eps (q u) - dphiEps t eps s₀) * (2 * g₀ y + 2 * D * u * ‖y‖ ^ 2) +
            dphiEps t eps s₀ * (2 * g₀ y) +
            dphiEps t eps s₀ * (2 * D * ‖y‖ ^ 2) * u := by ring
      have habs_lin : |2 * g₀ y + 2 * D * u * ‖y‖ ^ 2| ≤ 2 * M_g + 2 * D * ‖y‖ ^ 2 := by
        have ht1 : 2 * |g₀ y| ≤ 2 * M_g := mul_le_mul_of_nonneg_left hg₀_abs two_pos.le
        have ht2 : 2 * D * u * ‖y‖ ^ 2 ≤ 2 * D * 1 * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu1 (mul_nonneg two_pos.le hD_nn)) (sq_nonneg ‖y‖)
        calc |2 * g₀ y + 2 * D * u * ‖y‖ ^ 2|
            ≤ |2 * g₀ y| + |2 * D * u * ‖y‖ ^ 2| := abs_add_le _ _
          _ = 2 * |g₀ y| + 2 * D * u * ‖y‖ ^ 2 := by
              rw [abs_mul, abs_of_pos two_pos,
                abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hD_nn) hu.1)
                  (sq_nonneg ‖y‖))]
          _ ≤ 2 * M_g + 2 * D * 1 * ‖y‖ ^ 2 := add_le_add ht1 ht2
          _ = 2 * M_g + 2 * D * ‖y‖ ^ 2 := by ring
      have hCs_nn : 0 ≤ C_s := by dsimp [C_s, M_g]; positivity
      have herr1 : (dphiEps t eps (q u) - dphiEps t eps s₀) *
          (2 * g₀ y + 2 * D * u * ‖y‖ ^ 2) ≤
          K₂' * C_s * (2 * M_g + 2 * D * ‖y‖ ^ 2) * u := by
        calc (dphiEps t eps (q u) - dphiEps t eps s₀) *
              (2 * g₀ y + 2 * D * u * ‖y‖ ^ 2)
            ≤ |dphiEps t eps (q u) - dphiEps t eps s₀| *
                |2 * g₀ y + 2 * D * u * ‖y‖ ^ 2| := by
              rw [← abs_mul]; exact le_abs_self _
          _ ≤ (K₂' * (C_s * u)) * (2 * M_g + 2 * D * ‖y‖ ^ 2) :=
              mul_le_mul (hd_lip u hu) habs_lin (abs_nonneg _)
                (mul_nonneg hK₂'_nn (mul_nonneg hCs_nn hu.1))
          _ = K₂' * C_s * (2 * M_g + 2 * D * ‖y‖ ^ 2) * u := by ring
      rw [hsplit]
      dsimp only [C₂]
      linarith only [herr1, hM₀]
    have hmono := intervalIntegral.integral_mono_on hh_pos.le
      (hq_contOn.intervalIntegrable_of_Icc (μ := volume) hh_pos.le)
      (Continuous.intervalIntegrable (by fun_prop) 0 h) hpt
    have hrhs_int : ∫ u in (0 : ℝ)..h, (M₀ + C₂ * u) = M₀ * h + C₂ * h ^ 2 / 2 := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) h,
          HasDerivAt (fun r ↦ M₀ * r + C₂ * r ^ 2 / 2) (M₀ + C₂ * u) u := fun u _ ↦ by
        have h1 := ((hasDerivAt_id u : HasDerivAt id 1 u).const_mul M₀).add
          (((hasDerivAt_sq u).const_mul C₂).div_const 2)
        convert h1 using 1
        · ext r; simp only [Pi.add_apply, id_eq]
        · ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 h)]
      ring
    exact hmono.trans_eq hrhs_int
  have hΦ_next_le : phiEps t eps (‖x + (θ₀ + h) • y‖ ^ 2) ≤
      phiEps t eps s₀ + M₀ * h + C₂ * h ^ 2 / 2 := by
    have hhigh := (quad_increment_bounds (D := D) x y θ₀ h hh_pos.le hg₀).2
    have hmono_q : phiEps t eps (‖x + (θ₀ + h) • y‖ ^ 2) ≤ phiEps t eps (q h) :=
      phiEps_mono ht heps (sq_nonneg _) (by dsimp [q]; linarith)
    have hq0_eq : phiEps t eps (q 0) = phiEps t eps s₀ := by
      dsimp [q]; congr 1; ring
    rw [hq0_eq] at hftc_q
    linarith
  let F_R : ℝ → ℝ := fun θ ↦
    phiEps t eps (‖x‖ ^ 2) + dphiEps t eps (‖x‖ ^ 2) * (2 * f y) * θ +
      D * phiEps t eps (‖x‖ ^ 2) * (Real.exp (t * θ * ‖y‖) - 1 - t * θ * ‖y‖) +
      2 * δ * θ
  let M_fn : ℝ → ℝ := fun θ ↦
    dphiEps t eps (‖x‖ ^ 2) * (2 * f y) +
      D * t * ‖y‖ * phiEps t eps (‖x‖ ^ 2) * (Real.exp (t * θ * ‖y‖) - 1) + δ * θ
  have hFR_deriv : ∀ θ ∈ Set.uIcc θ₀ (θ₀ + h),
      HasDerivAt F_R (M_fn θ + δ * (2 - θ)) θ := by
    intro θ _
    have hL_d : HasDerivAt
        (fun r ↦ phiEps t eps (‖x‖ ^ 2) + dphiEps t eps (‖x‖ ^ 2) * (2 * f y) * r)
        (dphiEps t eps (‖x‖ ^ 2) * (2 * f y)) θ := by
      convert (hasDerivAt_const θ (phiEps t eps (‖x‖ ^ 2))).add
        ((hasDerivAt_id θ : HasDerivAt id 1 θ).const_mul
          (dphiEps t eps (‖x‖ ^ 2) * (2 * f y))) using 1
      · ext r; simp only [Pi.add_apply, id_eq]
      · ring
    have hexp_d : HasDerivAt (fun r ↦ Real.exp (t * r * ‖y‖) - 1 - t * r * ‖y‖)
        (t * ‖y‖ * (Real.exp (t * θ * ‖y‖) - 1)) θ := by
      have h1 : HasDerivAt (fun r ↦ t * r * ‖y‖) (t * ‖y‖) θ := by
        have h0 := (hasDerivAt_id θ : HasDerivAt id 1 θ).const_mul (t * ‖y‖)
        convert h0 using 1
        · ext r; dsimp; ring
        · ring
      have h2 := (((Real.hasDerivAt_exp (t * θ * ‖y‖)).comp θ h1).sub_const (1 : ℝ)).sub h1
      convert h2 using 1
      · ext r; rfl
      · ring
    have hR_d : HasDerivAt
        (fun r ↦ D * phiEps t eps (‖x‖ ^ 2) * (Real.exp (t * r * ‖y‖) - 1 - t * r * ‖y‖))
        (D * t * ‖y‖ * phiEps t eps (‖x‖ ^ 2) * (Real.exp (t * θ * ‖y‖) - 1)) θ := by
      convert hexp_d.const_mul (D * phiEps t eps (‖x‖ ^ 2)) using 1; ring
    have hQ_d : HasDerivAt (fun r ↦ 2 * δ * r) (2 * δ) θ := by
      simpa using (hasDerivAt_id θ : HasDerivAt id 1 θ).const_mul (2 * δ)
    convert (hL_d.add hR_d).add hQ_d using 1
    dsimp [M_fn]; ring
  have hftc_FR := intervalIntegral.integral_eq_sub_of_hasDerivAt hFR_deriv
    (Continuous.intervalIntegrable (by dsimp [M_fn]; fun_prop) θ₀ (θ₀ + h))
  have hFR_int_ge : M₀ * h + δ * h ≤
      ∫ u in θ₀..(θ₀ + h), (M_fn u + δ * (2 - u)) := by
    have hpt : ∀ u ∈ Set.Icc θ₀ (θ₀ + h), M₀ + δ ≤ M_fn u + δ * (2 - u) := by
      intro u ⟨hθ₀u, _⟩
      have hΦ0_nn : 0 ≤ phiEps t eps (‖x‖ ^ 2) := by unfold phiEps; positivity
      have hexp_mono : Real.exp (t * θ₀ * ‖y‖) ≤ Real.exp (t * u * ‖y‖) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hθ₀u ht) (norm_nonneg y))
      have hM_term : 0 ≤ D * t * ‖y‖ * phiEps t eps (‖x‖ ^ 2) *
          (Real.exp (t * u * ‖y‖) - Real.exp (t * θ₀ * ‖y‖)) := by
        have h1 : 0 ≤ Real.exp (t * u * ‖y‖) - Real.exp (t * θ₀ * ‖y‖) := by
          linarith only [hexp_mono]
        positivity
      have hδ1θ₀ : 0 ≤ δ * (1 - θ₀) := mul_nonneg hδ.le (by linarith only [hθ₀_le_one])
      have halg : (M_fn u + δ * (2 - u)) - (M₀ + δ) =
          D * t * ‖y‖ * phiEps t eps (‖x‖ ^ 2) *
            (Real.exp (t * u * ‖y‖) - Real.exp (t * θ₀ * ‖y‖)) + δ * (1 - θ₀) := by
        dsimp only [M_fn, M₀]; ring
      linarith only [halg, hM_term, hδ1θ₀]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
      (Continuous.intervalIntegrable (by fun_prop) θ₀ (θ₀ + h))
      (Continuous.intervalIntegrable (by dsimp [M_fn]; fun_prop) θ₀ (θ₀ + h)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hmul_eq : ((θ₀ + h) - θ₀) * (M₀ + δ) = M₀ * h + δ * h := by ring
    rwa [hmul_eq] at hmono
  have hC₂_le_δ : C₂ * h ≤ δ := by
    have h1 : h * (C₂ + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp hh_le_C₂
    nlinarith only [h1, hC₂_nn, hh_pos]
  have hsq_le : C₂ * h ^ 2 / 2 ≤ δ * h := by
    have h3 : C₂ * h ^ 2 = (C₂ * h) * h := by ring
    have h4 : (C₂ * h) * h ≤ δ * h := mul_le_mul_of_nonneg_right hC₂_le_δ hh_pos.le
    linarith only [h3, h4, show 0 ≤ δ * h from mul_nonneg hδ.le hh_pos.le]
  have hP2_0' : phiEps t eps s₀ ≤ F_R θ₀ := hP2_0
  have hFR_eq : F_R (θ₀ + h) - F_R θ₀ =
      (phiEps t eps (‖x‖ ^ 2) + dphiEps t eps (‖x‖ ^ 2) * (2 * f y) * (θ₀ + h) +
        D * phiEps t eps (‖x‖ ^ 2) *
          (Real.exp (t * (θ₀ + h) * ‖y‖) - 1 - t * (θ₀ + h) * ‖y‖) +
        2 * δ * (θ₀ + h)) - F_R θ₀ := rfl
  rw [hFR_eq] at hftc_FR
  linarith only [hΦ_next_le, hftc_FR, hFR_int_ge, hsq_le, hP2_0']

private lemma cosh_sqrt_p1_step {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} [IsTwoSmoothWith E D] {t eps δ : ℝ} (ht : 0 ≤ t) (heps : 0 < eps) (hδ : 0 < δ)
    (x y : E) {f : StrongDual ℝ E} {θ₀ h : ℝ} (hθ₀ : 0 ≤ θ₀) (hh_pos : 0 < h) (hθ₁ : θ₀ + h ≤ 1)
    {g₀ gh : StrongDual ℝ E}
    (hg₀ : g₀ ∈ TauCeti.dualitySet ℝ (x + θ₀ • y))
    (hgh : gh ∈ TauCeti.dualitySet ℝ (x + (θ₀ + h) • y))
    (hg₀_abs : |g₀ y| ≤ (‖x‖ + ‖y‖) * ‖y‖)
    (hgh_abs : |gh y| ≤ (‖x‖ + ‖y‖) * ‖y‖)
    (hM₀ : dphiEps t eps (‖x + θ₀ • y‖ ^ 2) * (2 * g₀ y) ≤
      dphiEps t eps (‖x‖ ^ 2) * (2 * f y) +
        D * t * ‖y‖ * phiEps t eps (‖x‖ ^ 2) * (Real.exp (t * θ₀ * ‖y‖) - 1) + δ * θ₀)
    {r₁ : ℝ} (hr₁_pos : 0 < r₁)
    (hr₁ : ∀ ⦃z : ℝ⦄, z ∈ Set.Ici (0 : ℝ) → dist z (‖x + θ₀ • y‖ ^ 2) < r₁ →
      dist (ddphiEps t eps z) (ddphiEps t eps (‖x + θ₀ • y‖ ^ 2)) <
        δ / (4 * (2 * ((‖x‖ + ‖y‖) * ‖y‖) + D * ‖y‖ ^ 2 + 1) *
          (2 * ((‖x‖ + ‖y‖) * ‖y‖) + 1)))
    (hh_le_r₁ : h ≤ r₁ / (2 * (2 * ((‖x‖ + ‖y‖) * ‖y‖) + D * ‖y‖ ^ 2 + 1)))
    (hh_le_C₁ : h ≤ δ / (4 * (ddphiEps t eps (‖x + θ₀ • y‖ ^ 2) *
      (4 * ((‖x‖ + ‖y‖) * ‖y‖) * D * ‖y‖ ^ 2 +
        2 * ((‖x‖ + ‖y‖) * ‖y‖) * D * ‖y‖ ^ 2) + 1))) :
    dphiEps t eps (‖x + (θ₀ + h) • y‖ ^ 2) * (2 * gh y) ≤
      dphiEps t eps (‖x‖ ^ 2) * (2 * f y) +
        D * t * ‖y‖ * phiEps t eps (‖x‖ ^ 2) * (Real.exp (t * (θ₀ + h) * ‖y‖) - 1) +
        δ * (θ₀ + h) := by
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const (E := E) (D := D)
  set s₀ : ℝ := ‖x + θ₀ • y‖ ^ 2
  set s₁ : ℝ := ‖x + (θ₀ + h) • y‖ ^ 2
  set M_g : ℝ := (‖x‖ + ‖y‖) * ‖y‖
  set C_s : ℝ := 2 * M_g + D * ‖y‖ ^ 2
  set η : ℝ := δ / (4 * (C_s + 1) * (2 * M_g + 1))
  set C₁ : ℝ := ddphiEps t eps s₀ * (4 * M_g * D * ‖y‖ ^ 2 + 2 * M_g * D * ‖y‖ ^ 2)
  set M₀ : ℝ := dphiEps t eps (‖x‖ ^ 2) * (2 * f y) +
    D * t * ‖y‖ * phiEps t eps (‖x‖ ^ 2) * (Real.exp (t * θ₀ * ‖y‖) - 1) + δ * θ₀
  have hdd_nn : 0 ≤ ddphiEps t eps s₀ := ddphiEps_nonneg ht heps (sq_nonneg _)
  have hd_nn : 0 ≤ dphiEps t eps s₀ := dphiEps_nonneg ht heps (sq_nonneg _)
  have hη_pos : 0 < η := by positivity
  have hdiff_x : (x + (θ₀ + h) • y) - (x + θ₀ • y) = h • y := by rw [add_smul]; abel
  obtain ⟨hdu0, hdu1⟩ := IsTwoSmoothWith.dualitySet_sub_apply_le (D := D) hg₀ hgh
  rw [hdiff_x, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hdu0 hdu1
  rw [norm_smul, Real.norm_of_nonneg hh_pos.le] at hdu1
  have hgh_sub_le : gh y - g₀ y ≤ D * h * ‖y‖ ^ 2 := by
    have h1 : h * (gh y - g₀ y) ≤ h * (D * h * ‖y‖ ^ 2) := by
      calc h * (gh y - g₀ y) = h * gh y - h * g₀ y := by ring
        _ ≤ D * (h * ‖y‖) ^ 2 := hdu1
        _ = h * (D * h * ‖y‖ ^ 2) := by ring
    exact le_of_mul_le_mul_left h1 hh_pos
  have hg₀_sub_le : -(D * h * ‖y‖ ^ 2) ≤ gh y - g₀ y := by
    have h1 : 0 ≤ h * (gh y - g₀ y) := by
      calc (0 : ℝ) ≤ h * gh y - h * g₀ y := hdu0
        _ = h * (gh y - g₀ y) := by ring
    have h2 : 0 ≤ gh y - g₀ y := nonneg_of_mul_nonneg_right h1 hh_pos
    have h3 : 0 ≤ D * h * ‖y‖ ^ 2 := by positivity
    linarith only [h2, h3]
  have hgh_diff_abs : |gh y - g₀ y| ≤ D * h * ‖y‖ ^ 2 := abs_le.mpr ⟨hg₀_sub_le, hgh_sub_le⟩
  obtain ⟨hds_low, hds_high⟩ := quad_increment_bounds (D := D) x y θ₀ h hh_pos.le hg₀
  have hds_abs : |s₁ - s₀| ≤ C_s * h := by
    have hh1 : h ≤ 1 := by linarith
    have hh2 : h ^ 2 ≤ h := by nlinarith [hh_pos]
    dsimp [C_s, s₁, s₀] at hds_low hds_high ⊢
    rw [abs_le]
    constructor
    · have : -M_g ≤ g₀ y := (abs_le.mp hg₀_abs).1
      nlinarith [hh_pos]
    · have : g₀ y ≤ M_g := (abs_le.mp hg₀_abs).2
      nlinarith [hh_pos, sq_nonneg ‖y‖]
  have hds_lt_r₁ : |s₁ - s₀| < r₁ := by
    have h1 : h * (2 * (C_s + 1)) ≤ r₁ := (le_div_iff₀ (by positivity)).mp hh_le_r₁
    nlinarith [hh_pos, hr₁_pos]
  have hftc_d : dphiEps t eps s₁ - dphiEps t eps s₀ =
      ∫ u in s₀..s₁, ddphiEps t eps u :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hasDerivAt_dphiEps heps (by
        have hu_ge : min s₀ s₁ ≤ u := by rw [Set.uIcc] at hu; exact hu.1
        exact (le_min (sq_nonneg _) (sq_nonneg _)).trans hu_ge))
      ((continuousOn_ddphiEps heps).mono (fun u hu ↦ by
        have hu_ge : min s₀ s₁ ≤ u := by rw [Set.uIcc] at hu; exact hu.1
        exact (le_min (sq_nonneg _) (sq_nonneg _)).trans hu_ge)
        |>.intervalIntegrable)).symm
  have hdd_err : |(dphiEps t eps s₁ - dphiEps t eps s₀) -
      ddphiEps t eps s₀ * (s₁ - s₀)| ≤ η * (C_s * h) := by
    have hrew : (dphiEps t eps s₁ - dphiEps t eps s₀) -
        ddphiEps t eps s₀ * (s₁ - s₀) =
        ∫ u in s₀..s₁, (ddphiEps t eps u - ddphiEps t eps s₀) := by
      rw [hftc_d, intervalIntegral.integral_sub
        ((continuousOn_ddphiEps heps).mono (fun u hu ↦ by
          have hu_ge : min s₀ s₁ ≤ u := by rw [Set.uIcc] at hu; exact hu.1
          exact (le_min (sq_nonneg _) (sq_nonneg _)).trans hu_ge) |>.intervalIntegrable)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hrew]
    have hbound_u : ∀ u ∈ Set.uIcc s₀ s₁, ‖ddphiEps t eps u - ddphiEps t eps s₀‖ ≤ η := by
      intro u hu
      have hu_nn : 0 ≤ u := by
        have hu_ge : min s₀ s₁ ≤ u := by rw [Set.uIcc] at hu; exact hu.1
        exact (le_min (sq_nonneg _) (sq_nonneg _)).trans hu_ge
      have hdist_u : dist u s₀ < r₁ := by
        rw [Real.dist_eq]
        have h1 : |u - s₀| ≤ |s₁ - s₀| := by
          rcases le_total s₀ s₁ with hle | hle
          · rw [Set.uIcc_of_le hle] at hu
            rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hu.2]
          · rw [Set.uIcc_of_ge hle] at hu
            rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [hu.1]
        exact h1.trans_lt hds_lt_r₁
      exact (hr₁ hu_nn hdist_u).le
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u hu ↦ hbound_u u (Set.uIoc_subset_uIcc hu))).trans
      (mul_le_mul_of_nonneg_left hds_abs hη_pos.le)
  set rem : ℝ := (s₁ - s₀) - 2 * h * g₀ y
  have hrem_nn : 0 ≤ rem := sub_nonneg.mpr hds_low
  have hrem_le : rem ≤ D * h ^ 2 * ‖y‖ ^ 2 := by dsimp [rem, s₁, s₀] at hds_high ⊢; linarith
  have hquad_prod : (s₁ - s₀) * (2 * gh y) ≤
      (2 * g₀ y) ^ 2 * h + (4 * M_g * D * ‖y‖ ^ 2 + 2 * M_g * D * ‖y‖ ^ 2) * h ^ 2 := by
    have hdecomp : (s₁ - s₀) * (2 * gh y) =
        (2 * g₀ y) ^ 2 * h + 4 * g₀ y * (gh y - g₀ y) * h + rem * (2 * gh y) := by
      dsimp [rem]; ring
    have ht1 : 4 * g₀ y * (gh y - g₀ y) * h ≤ (4 * M_g * D * ‖y‖ ^ 2) * h ^ 2 := by
      have h1 : 4 * g₀ y * (gh y - g₀ y) ≤ 4 * |g₀ y| * |gh y - g₀ y| := by
        calc 4 * g₀ y * (gh y - g₀ y) ≤ |4 * g₀ y * (gh y - g₀ y)| := le_abs_self _
          _ = 4 * |g₀ y| * |gh y - g₀ y| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h2 : 4 * |g₀ y| * |gh y - g₀ y| ≤ 4 * M_g * (D * h * ‖y‖ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hg₀_abs (by norm_num)) hgh_diff_abs
          (abs_nonneg _) (by positivity)
      have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) hh_pos.le
      linarith [show 4 * M_g * (D * h * ‖y‖ ^ 2) * h =
        (4 * M_g * D * ‖y‖ ^ 2) * h ^ 2 by ring]
    have ht2 : rem * (2 * gh y) ≤ (2 * M_g * D * ‖y‖ ^ 2) * h ^ 2 := by
      have h1 : rem * (2 * gh y) ≤ rem * (2 * M_g) :=
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hgh_abs).2]) hrem_nn
      have h2 : rem * (2 * M_g) ≤ (D * h ^ 2 * ‖y‖ ^ 2) * (2 * M_g) :=
        mul_le_mul_of_nonneg_right hrem_le (by positivity)
      linarith [show (D * h ^ 2 * ‖y‖ ^ 2) * (2 * M_g) =
        (2 * M_g * D * ‖y‖ ^ 2) * h ^ 2 by ring]
    rw [hdecomp]
    linarith
  have hlin_bound : dphiEps t eps s₀ * (2 * D * ‖y‖ ^ 2) +
      ddphiEps t eps s₀ * (2 * g₀ y) ^ 2 ≤
      D * t ^ 2 * ‖y‖ ^ 2 * phiEps t eps (‖x‖ ^ 2) * Real.exp (t * θ₀ * ‖y‖) := by
    have hg₀_sq : (2 * g₀ y) ^ 2 ≤ 4 * s₀ * ‖y‖ ^ 2 := by
      obtain ⟨_, hgn⟩ := TauCeti.mem_dualitySet_iff.mp hg₀
      have h1 : |g₀ y| ≤ ‖x + θ₀ • y‖ * ‖y‖ := by
        calc |g₀ y| = ‖g₀ y‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖g₀‖ * ‖y‖ := g₀.le_opNorm y
          _ = ‖x + θ₀ • y‖ * ‖y‖ := by rw [hgn]
      have h2 : (g₀ y) ^ 2 ≤ (‖x + θ₀ • y‖ * ‖y‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hs₀_eq : s₀ = ‖x + θ₀ • y‖ ^ 2 := rfl
      nlinarith only [hs₀_eq, h2, sq_nonneg ‖y‖]
    have htwo := two_mul_dphiEps_add_four_mul_ddphiEps_le hD ht heps (s := s₀) (sq_nonneg _)
    have hmul_y : (2 * D * dphiEps t eps s₀ + 4 * s₀ * ddphiEps t eps s₀) * ‖y‖ ^ 2 ≤
        (D * t ^ 2 * phiEps t eps s₀) * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right htwo (sq_nonneg _)
    have hΦ_ray : phiEps t eps s₀ ≤ phiEps t eps (‖x‖ ^ 2) * Real.exp (t * θ₀ * ‖y‖) :=
      phiEps_ray_bound ht x y hθ₀
    have hΦ_t := mul_le_mul_of_nonneg_left hΦ_ray (show 0 ≤ D * t ^ 2 * ‖y‖ ^ 2 by positivity)
    have h1 : dphiEps t eps s₀ * (2 * D * ‖y‖ ^ 2) +
        ddphiEps t eps s₀ * (2 * g₀ y) ^ 2 ≤
        (2 * D * dphiEps t eps s₀ + 4 * s₀ * ddphiEps t eps s₀) * ‖y‖ ^ 2 := by
      nlinarith only [hg₀_sq, hd_nn, hdd_nn, sq_nonneg ‖y‖]
    have h2 : (D * t ^ 2 * phiEps t eps s₀) * ‖y‖ ^ 2 =
        D * t ^ 2 * ‖y‖ ^ 2 * phiEps t eps s₀ := by ring
    linarith only [h1, hmul_y, h2, hΦ_t]
  have herr_quad_le : C₁ * h ^ 2 ≤ (δ / 4) * h := by
    have h1 : h * (4 * (C₁ + 1)) ≤ δ := (le_div_iff₀ (by positivity)).mp hh_le_C₁
    have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁, M_g]; positivity
    have h2 : C₁ * h ≤ δ / 4 := by nlinarith only [h1, hC₁_nn, hh_pos]
    calc C₁ * h ^ 2 = (C₁ * h) * h := by ring
      _ ≤ (δ / 4) * h := mul_le_mul_of_nonneg_right h2 hh_pos.le
  have herr_eta_le : η * (C_s * h) * (2 * M_g) ≤ (δ / 4) * h := by
    dsimp only [η]
    have hCs_nn : 0 ≤ C_s := by dsimp [C_s, M_g]; positivity
    have hMg_nn : 0 ≤ M_g := by dsimp [M_g]; positivity
    calc δ / (4 * (C_s + 1) * (2 * M_g + 1)) * (C_s * h) * (2 * M_g)
        = (δ / (4 * (C_s + 1) * (2 * M_g + 1)) * (C_s * (2 * M_g))) * h := by ring
      _ ≤ (δ / 4) * h :=
          mul_le_mul_of_nonneg_right (div_four_mul_add_one_le hδ.le hCs_nn (by positivity))
            hh_pos.le
  have hdecomp_main : dphiEps t eps s₁ * (2 * gh y) =
      dphiEps t eps s₀ * (2 * g₀ y) +
      dphiEps t eps s₀ * (2 * (gh y - g₀ y)) +
      ddphiEps t eps s₀ * ((s₁ - s₀) * (2 * gh y)) +
      ((dphiEps t eps s₁ - dphiEps t eps s₀) -
        ddphiEps t eps s₀ * (s₁ - s₀)) * (2 * gh y) := by ring
  have ht_term2 : dphiEps t eps s₀ * (2 * (gh y - g₀ y)) ≤
      dphiEps t eps s₀ * (2 * D * ‖y‖ ^ 2) * h := by
    have h1 := mul_le_mul_of_nonneg_left (show 2 * (gh y - g₀ y) ≤ 2 * (D * h * ‖y‖ ^ 2)
      by linarith only [hgh_sub_le]) hd_nn
    have h2 : dphiEps t eps s₀ * (2 * (D * h * ‖y‖ ^ 2)) =
        dphiEps t eps s₀ * (2 * D * ‖y‖ ^ 2) * h := by ring
    linarith only [h1, h2]
  have ht_term3 : ddphiEps t eps s₀ * ((s₁ - s₀) * (2 * gh y)) ≤
      ddphiEps t eps s₀ * (2 * g₀ y) ^ 2 * h + C₁ * h ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hquad_prod hdd_nn
    dsimp only [C₁]
    have h2 : ddphiEps t eps s₀ * ((2 * g₀ y) ^ 2 * h +
        (4 * M_g * D * ‖y‖ ^ 2 + 2 * M_g * D * ‖y‖ ^ 2) * h ^ 2) =
        ddphiEps t eps s₀ * (2 * g₀ y) ^ 2 * h +
          ddphiEps t eps s₀ * (4 * M_g * D * ‖y‖ ^ 2 + 2 * M_g * D * ‖y‖ ^ 2) * h ^ 2 := by ring
    linarith only [h1, h2]
  have ht_term4 : ((dphiEps t eps s₁ - dphiEps t eps s₀) -
      ddphiEps t eps s₀ * (s₁ - s₀)) * (2 * gh y) ≤ (δ / 4) * h := by
    have h1 : ((dphiEps t eps s₁ - dphiEps t eps s₀) -
        ddphiEps t eps s₀ * (s₁ - s₀)) * (2 * gh y) ≤
        |((dphiEps t eps s₁ - dphiEps t eps s₀) -
          ddphiEps t eps s₀ * (s₁ - s₀))| * |2 * gh y| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |2 * gh y| ≤ 2 * M_g := by
      rw [abs_mul, abs_of_pos two_pos]
      linarith only [hgh_abs]
    exact (h1.trans (mul_le_mul hdd_err h2 (abs_nonneg _) (by positivity))).trans herr_eta_le
  have hM_step : M₀ + D * t ^ 2 * ‖y‖ ^ 2 * phiEps t eps (‖x‖ ^ 2) *
      Real.exp (t * θ₀ * ‖y‖) * h + δ * h ≤
      dphiEps t eps (‖x‖ ^ 2) * (2 * f y) +
        D * t * ‖y‖ * phiEps t eps (‖x‖ ^ 2) * (Real.exp (t * (θ₀ + h) * ‖y‖) - 1) +
        δ * (θ₀ + h) := by
    have hexp_diff : Real.exp (t * θ₀ * ‖y‖) * (t * h * ‖y‖) ≤
        Real.exp (t * (θ₀ + h) * ‖y‖) - Real.exp (t * θ₀ * ‖y‖) := by
      have h1 : t * h * ‖y‖ + 1 ≤ Real.exp (t * h * ‖y‖) := Real.add_one_le_exp _
      have h2 : Real.exp (t * (θ₀ + h) * ‖y‖) =
          Real.exp (t * θ₀ * ‖y‖) * Real.exp (t * h * ‖y‖) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (t * θ₀ * ‖y‖))
      rw [h2]
      linarith only [h3]
    have hΦ0_nn : 0 ≤ phiEps t eps (‖x‖ ^ 2) := by unfold phiEps; positivity
    have hmul_exp : D * t * ‖y‖ * phiEps t eps (‖x‖ ^ 2) *
        (Real.exp (t * θ₀ * ‖y‖) * (t * h * ‖y‖)) ≤
        D * t * ‖y‖ * phiEps t eps (‖x‖ ^ 2) *
          (Real.exp (t * (θ₀ + h) * ‖y‖) - Real.exp (t * θ₀ * ‖y‖)) :=
      mul_le_mul_of_nonneg_left hexp_diff (by positivity)
    have hid_exp : D * t * ‖y‖ * phiEps t eps (‖x‖ ^ 2) *
        (Real.exp (t * θ₀ * ‖y‖) * (t * h * ‖y‖)) =
        D * t ^ 2 * ‖y‖ ^ 2 * phiEps t eps (‖x‖ ^ 2) * Real.exp (t * θ₀ * ‖y‖) * h := by ring
    dsimp only [M₀]
    linarith only [hmul_exp, hid_exp]
  rw [hdecomp_main]
  have hlin_h : (dphiEps t eps s₀ * (2 * D * ‖y‖ ^ 2) +
      ddphiEps t eps s₀ * (2 * g₀ y) ^ 2) * h ≤
      D * t ^ 2 * ‖y‖ ^ 2 * phiEps t eps (‖x‖ ^ 2) * Real.exp (t * θ₀ * ‖y‖) * h :=
    mul_le_mul_of_nonneg_right hlin_bound hh_pos.le
  have hdist_h : (dphiEps t eps s₀ * (2 * D * ‖y‖ ^ 2) +
      ddphiEps t eps s₀ * (2 * g₀ y) ^ 2) * h =
      dphiEps t eps s₀ * (2 * D * ‖y‖ ^ 2) * h +
        ddphiEps t eps s₀ * (2 * g₀ y) ^ 2 * h := by ring
  have hquarter : (δ / 4) * h + (δ / 4) * h ≤ δ * h := by
    have : 0 ≤ δ * h := mul_nonneg hδ.le hh_pos.le
    linarith only [this]
  linarith only [hM₀, ht_term2, ht_term3, ht_term4, herr_quad_le, hlin_h, hdist_h,
    hquarter, hM_step]

private lemma cosh_sqrt_norm_sq_add_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} [IsTwoSmoothWith E D] {t : ℝ} (ht : 0 < t) (x y : E)
    {f : StrongDual ℝ E} (hf : f ∈ TauCeti.dualitySet ℝ x) {eps : ℝ} (heps : 0 < eps) :
    phiEps t eps (‖x + y‖ ^ 2) ≤
      phiEps t eps (‖x‖ ^ 2) + dphiEps t eps (‖x‖ ^ 2) * (2 * f y) +
        D * phiEps t eps (‖x‖ ^ 2) * (Real.exp (t * ‖y‖) - 1 - t * ‖y‖) := by
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const (E := E) (D := D)
  suffices hdelta : ∀ δ > 0, phiEps t eps (‖x + y‖ ^ 2) ≤
      phiEps t eps (‖x‖ ^ 2) + dphiEps t eps (‖x‖ ^ 2) * (2 * f y) +
        D * phiEps t eps (‖x‖ ^ 2) * (Real.exp (t * ‖y‖) - 1 - t * ‖y‖) + 2 * δ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h2 := hdelta (ε / 2) (half_pos hε)
    linarith
  intro δ hδ
  let s : ℝ → ℝ := fun θ ↦ ‖x + θ • y‖ ^ 2
  let Φ : ℝ → ℝ := fun θ ↦ phiEps t eps (s θ)
  let L : ℝ → ℝ := fun θ ↦ Φ 0 + dphiEps t eps (s 0) * (2 * f y) * θ
  let R : ℝ → ℝ := fun θ ↦ D * Φ 0 * (Real.exp (t * θ * ‖y‖) - 1 - t * θ * ‖y‖)
  let M : ℝ → ℝ := fun θ ↦
    dphiEps t eps (s 0) * (2 * f y) +
      D * t * ‖y‖ * Φ 0 * (Real.exp (t * θ * ‖y‖) - 1) + δ * θ
  let P1 : ℝ → Prop := fun θ ↦
    if θ = 0 then dphiEps t eps (s 0) * (2 * f y) ≤ M 0
    else ∀ g ∈ TauCeti.dualitySet ℝ (x + θ • y), dphiEps t eps (s θ) * (2 * g y) ≤ M θ
  let P2 : ℝ → Prop := fun θ ↦ Φ θ ≤ L θ + R θ + 2 * δ * θ
  let S : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) 1 | P1 θ ∧ P2 θ}
  have hs0 : s 0 = ‖x‖ ^ 2 := by simp [s]
  have hs1 : s 1 = ‖x + y‖ ^ 2 := by simp [s]
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨left_mem_Icc.mpr zero_le_one, ?_, ?_⟩
    · dsimp [P1, M]; simp
    · dsimp [P2, L, R]; simp
  have hSbdd : BddAbove S := ⟨1, fun _ h ↦ h.1.2⟩
  set θ₀ : ℝ := sSup S
  have hθ₀_ge : 0 ≤ θ₀ := le_csSup hSbdd h0S
  have hθ₀_le : θ₀ ≤ 1 := csSup_le ⟨0, h0S⟩ fun _ h ↦ h.1.2
  have hs_cont : Continuous s := by dsimp [s]; fun_prop
  have hΦ_cont : Continuous Φ := by dsimp [Φ, phiEps]; fun_prop
  have hdphi_s_cont : Continuous (fun θ ↦ dphiEps t eps (s θ)) :=
    (continuousOn_dphiEps heps).comp_continuous hs_cont fun _ ↦ sq_nonneg _
  have hM_cont : Continuous M := by dsimp [M]; fun_prop
  have hRHS_cont : Continuous (fun θ ↦ L θ + R θ + 2 * δ * θ) := by
    dsimp [L, R]; fun_prop
  have hθ₀_mem : θ₀ ∈ S := by
    by_cases hm : θ₀ ∈ S
    · exact hm
    · have hθ₀_ne : θ₀ ≠ 0 := fun h ↦ hm (h ▸ h0S)
      have hθ₀_pos : 0 < θ₀ := lt_of_le_of_ne hθ₀_ge (Ne.symm hθ₀_ne)
      obtain ⟨u, _, hu_lim, huS⟩ := exists_seq_tendsto_sSup ⟨0, h0S⟩ hSbdd
      have hu_lt : ∀ n, u n < θ₀ := fun n ↦
        lt_of_le_of_ne (le_csSup hSbdd (huS n)) fun heq ↦ hm (heq ▸ huS n)
      have hP2_0 : P2 θ₀ :=
        isClosed_le hΦ_cont hRHS_cont |>.mem_of_tendsto hu_lim
          (Eventually.of_forall fun n ↦ (huS n).2.2)
      have hP1_0 : P1 θ₀ := by
        dsimp [P1]; rw [ite_eq_right hθ₀_ne]
        intro g hg
        have hev_pos : ∀ᶠ n in atTop, 0 < u n := hu_lim.eventually (Ioi_mem_nhds hθ₀_pos)
        have hev_le : ∀ᶠ n in atTop,
            dphiEps t eps (s (u n)) * (2 * g y) ≤
              M (u n) + 2 * dphiEps t eps (s (u n)) * D * (θ₀ - u n) * ‖y‖ ^ 2 := by
          filter_upwards [hev_pos] with n hun
          obtain ⟨gn, hgn⟩ := TauCeti.dualitySet_nonempty ℝ (x + u n • y)
          have hP1_n := (huS n).2.1
          dsimp [P1] at hP1_n; rw [ite_eq_right hun.ne'] at hP1_n
          have hgn_bound : dphiEps t eps (s (u n)) * (2 * gn y) ≤ M (u n) := hP1_n gn hgn
          have hdiff_x : (x + θ₀ • y) - (x + u n • y) = (θ₀ - u n) • y := by
            rw [sub_smul]; abel
          have hdu := (IsTwoSmoothWith.dualitySet_sub_apply_le (D := D) hgn hg).2
          rw [hdiff_x, map_smul, map_smul, smul_eq_mul, smul_eq_mul, norm_smul,
            Real.norm_of_nonneg (sub_pos.mpr (hu_lt n)).le] at hdu
          have hsub_pos : 0 < θ₀ - u n := sub_pos.mpr (hu_lt n)
          have hgy : g y ≤ gn y + D * (θ₀ - u n) * ‖y‖ ^ 2 := by
            have h1 : (θ₀ - u n) * g y ≤ (θ₀ - u n) * (gn y + D * (θ₀ - u n) * ‖y‖ ^ 2) := by
              nlinarith only [hdu]
            exact le_of_mul_le_mul_left h1 hsub_pos
          have hd_nn : 0 ≤ dphiEps t eps (s (u n)) := dphiEps_nonneg ht.le heps (sq_nonneg _)
          have hmul := mul_le_mul_of_nonneg_left
            (show 2 * g y ≤ 2 * gn y + 2 * D * (θ₀ - u n) * ‖y‖ ^ 2 by linarith) hd_nn
          linarith
        have hlim_lhs : Tendsto (fun n ↦ dphiEps t eps (s (u n)) * (2 * g y)) atTop
            (nhds (dphiEps t eps (s θ₀) * (2 * g y))) :=
          (hdphi_s_cont.tendsto θ₀ |>.comp hu_lim).mul tendsto_const_nhds
        have hlim_rhs : Tendsto
            (fun n ↦ M (u n) + 2 * dphiEps t eps (s (u n)) * D * (θ₀ - u n) * ‖y‖ ^ 2)
            atTop (nhds (M θ₀)) := by
          have h0 : Tendsto
              (fun n ↦ M (u n) + 2 * dphiEps t eps (s (u n)) * D * (θ₀ - u n) * ‖y‖ ^ 2)
              atTop (nhds (M θ₀ + 2 * dphiEps t eps (s θ₀) * D * (θ₀ - θ₀) * ‖y‖ ^ 2)) :=
            (hM_cont.tendsto θ₀ |>.comp hu_lim).add
              ((((tendsto_const_nhds.mul (hdphi_s_cont.tendsto θ₀ |>.comp hu_lim)).mul
                tendsto_const_nhds).mul (tendsto_const_nhds.sub hu_lim)).mul tendsto_const_nhds)
          simpa using h0
        exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev_le
      exact ⟨⟨hθ₀_ge, hθ₀_le⟩, hP1_0, hP2_0⟩
  by_cases hθ₀_eq_one : θ₀ = 1
  · have hP2_1 := hθ₀_mem.2.2
    rw [hθ₀_eq_one] at hP2_1
    dsimp [P2, Φ, L, R] at hP2_1
    rw [hs0, hs1] at hP2_1
    simpa [mul_one] using hP2_1
  · exfalso
    have hθ₀_lt_one : θ₀ < 1 := lt_of_le_of_ne hθ₀_le hθ₀_eq_one
    have hg₀_ex : ∃ g₀ ∈ TauCeti.dualitySet ℝ (x + θ₀ • y),
        dphiEps t eps (s θ₀) * (2 * g₀ y) ≤ M θ₀ := by
      by_cases h0 : θ₀ = 0
      · refine ⟨f, by simpa [h0] using hf, ?_⟩
        have hP1_0 := hθ₀_mem.2.1
        dsimp [P1] at hP1_0; rw [ite_eq_left h0] at hP1_0; simpa [h0] using hP1_0
      · obtain ⟨g₀, hg₀⟩ := TauCeti.dualitySet_nonempty ℝ (x + θ₀ • y)
        have hP1_0 := hθ₀_mem.2.1
        dsimp [P1] at hP1_0; rw [ite_eq_right h0] at hP1_0
        exact ⟨g₀, hg₀, hP1_0 g₀ hg₀⟩
    obtain ⟨g₀, hg₀, hM₀⟩ := hg₀_ex
    have hnorm_bound : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖x + θ • y‖ ≤ ‖x‖ + ‖y‖ := by
      intro θ ⟨hθ0, hθ1⟩
      calc ‖x + θ • y‖ ≤ ‖x‖ + ‖θ • y‖ := norm_add_le _ _
        _ = ‖x‖ + θ * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hθ0]
        _ ≤ ‖x‖ + 1 * ‖y‖ := by nlinarith [norm_nonneg y]
        _ = ‖x‖ + ‖y‖ := by ring
    set M_g : ℝ := (‖x‖ + ‖y‖) * ‖y‖
    have hg_bound : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ g ∈ TauCeti.dualitySet ℝ (x + θ • y),
        |g y| ≤ M_g := by
      intro θ hθ g hg
      obtain ⟨_, hgn⟩ := TauCeti.mem_dualitySet_iff.mp hg
      calc |g y| = ‖g y‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖g‖ * ‖y‖ := g.le_opNorm y
        _ = ‖x + θ • y‖ * ‖y‖ := by rw [hgn]
        _ ≤ M_g := mul_le_mul_of_nonneg_right (hnorm_bound θ hθ) (norm_nonneg y)
    have hg₀_abs : |g₀ y| ≤ M_g := hg_bound θ₀ hθ₀_mem.1 g₀ hg₀
    have hs0_le : ‖x + θ₀ • y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hnorm_bound θ₀ hθ₀_mem.1) 2
    set B : ℝ := (‖x‖ + 2 * ‖y‖) ^ 2 + D * ‖y‖ ^ 2 + 1
    obtain ⟨K₂, hK₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_ddphiEps heps).mono (Set.Icc_subset_Ici_self))
    set K₂' : ℝ := max K₂ 0
    have hK₂'_nn : 0 ≤ K₂' := le_max_right _ _
    set C_s : ℝ := 2 * M_g + D * ‖y‖ ^ 2
    set C₂ : ℝ := K₂' * C_s * (2 * M_g + 2 * D * ‖y‖ ^ 2) +
      dphiEps t eps (‖x + θ₀ • y‖ ^ 2) * (2 * D * ‖y‖ ^ 2)
    set η : ℝ := δ / (4 * (C_s + 1) * (2 * M_g + 1))
    have hη_pos : 0 < η := by positivity
    obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
      Metric.continuousWithinAt_iff.mp
        ((continuousOn_ddphiEps heps).continuousWithinAt (sq_nonneg _)) η hη_pos
    set C₁ : ℝ := ddphiEps t eps (‖x + θ₀ • y‖ ^ 2) *
      (4 * M_g * D * ‖y‖ ^ 2 + 2 * M_g * D * ‖y‖ ^ 2)
    set h : ℝ := min ((1 - θ₀) / 2)
      (min (δ / (C₂ + 1)) (min (r₁ / (2 * (C_s + 1))) (δ / (4 * (C₁ + 1)))))
    have hh_pos : 0 < h := by
      have hd_nn : 0 ≤ dphiEps t eps (‖x + θ₀ • y‖ ^ 2) :=
        dphiEps_nonneg ht.le heps (sq_nonneg _)
      have hdd_nn : 0 ≤ ddphiEps t eps (‖x + θ₀ • y‖ ^ 2) :=
        ddphiEps_nonneg ht.le heps (sq_nonneg _)
      have h1 : 0 < (1 - θ₀) / 2 := by linarith
      have h2 : 0 < δ / (C₂ + 1) := by positivity
      have h3 : 0 < r₁ / (2 * (C_s + 1)) := by positivity
      have h4 : 0 < δ / (4 * (C₁ + 1)) := by positivity
      exact lt_min h1 (lt_min h2 (lt_min h3 h4))
    have hh_le_half : h ≤ (1 - θ₀) / 2 := min_le_left _ _
    have hh_le_C₂ : h ≤ δ / (C₂ + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have hh_le_r₁ : h ≤ r₁ / (2 * (C_s + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hh_le_C₁ : h ≤ δ / (4 * (C₁ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hθ₁_mem : θ₀ + h ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hP2_next : P2 (θ₀ + h) := by
      have hP2_0' := hθ₀_mem.2.2
      dsimp [P2, Φ, L, R] at hP2_0' ⊢
      rw [hs0] at hP2_0' ⊢
      have hM₀' : dphiEps t eps (‖x + θ₀ • y‖ ^ 2) * (2 * g₀ y) ≤
          dphiEps t eps (‖x‖ ^ 2) * (2 * f y) +
            D * t * ‖y‖ * phiEps t eps (‖x‖ ^ 2) * (Real.exp (t * θ₀ * ‖y‖) - 1) + δ * θ₀ := by
        dsimp [M, Φ] at hM₀; rw [hs0] at hM₀; exact hM₀
      exact cosh_sqrt_p2_step ht.le heps hδ x y hθ₀_ge hh_pos hθ₁_mem.2 hg₀ hs0_le hg₀_abs
        hM₀' hP2_0' hK₂'_nn
        (fun z hz ↦ (Real.norm_eq_abs _).le.trans ((hK₂ z hz).trans (le_max_left _ _)))
        hh_le_C₂
    have hP1_next : P1 (θ₀ + h) := by
      have hθ₁_ne : θ₀ + h ≠ 0 := by linarith
      dsimp [P1]; rw [ite_eq_right hθ₁_ne]
      intro gh hgh
      have hM₀' : dphiEps t eps (‖x + θ₀ • y‖ ^ 2) * (2 * g₀ y) ≤
          dphiEps t eps (‖x‖ ^ 2) * (2 * f y) +
            D * t * ‖y‖ * phiEps t eps (‖x‖ ^ 2) * (Real.exp (t * θ₀ * ‖y‖) - 1) + δ * θ₀ := by
        dsimp [M, Φ] at hM₀; rw [hs0] at hM₀; exact hM₀
      have hstep := cosh_sqrt_p1_step ht.le heps hδ x y hθ₀_ge hh_pos hθ₁_mem.2 hg₀ hgh
        hg₀_abs (hg_bound (θ₀ + h) hθ₁_mem gh hgh) hM₀' hr₁_pos hr₁ hh_le_r₁ hh_le_C₁
      dsimp [M, Φ]; rw [hs0]; exact hstep
    have hnext_mem : θ₀ + h ∈ S := ⟨hθ₁_mem, hP1_next, hP2_next⟩
    have hle_sup : θ₀ + h ≤ θ₀ := le_csSup hSbdd hnext_mem
    linarith

/-- Sharp linear-`D` Pinelis smooth-space hyperbolic cosine increment inequality:
in any `(2, D)`-smooth real normed space `E`, for `x, y : E`, `f ∈ TauCeti.dualitySet ℝ x`, and
`0 ≤ t`,
`Real.cosh (t * ‖x + y‖) ≤ Real.cosh (t * ‖x‖) + sinhDivNorm t x * f y +
D * Real.cosh (t * ‖x‖) * (Real.exp (t * ‖y‖) - 1 - t * ‖y‖)`. -/
theorem cosh_norm_add_le_linear {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} [IsTwoSmoothWith E D] {t : ℝ} (ht : 0 ≤ t) (x y : E)
    {f : StrongDual ℝ E} (hf : f ∈ TauCeti.dualitySet ℝ x) :
    Real.cosh (t * ‖x + y‖) ≤
      Real.cosh (t * ‖x‖) + sinhDivNorm t x * f y +
        D * Real.cosh (t * ‖x‖) * (Real.exp (t * ‖y‖) - 1 - t * ‖y‖) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [sinhDivNorm_def]
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have heps_pos : ∀ n, 0 < eps n := fun n ↦ by dsimp [eps]; positivity
  have heps_lim : Tendsto eps atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsq_lim : ∀ u : ℝ, Tendsto (fun n ↦ Real.sqrt (u ^ 2 + eps n ^ 2)) atTop (nhds |u|) := by
    intro u
    have h1 : Tendsto (fun n ↦ u ^ 2 + eps n ^ 2) atTop (nhds (u ^ 2 + 0 ^ 2)) :=
      tendsto_const_nhds.add (heps_lim.pow 2)
    have h2 : Tendsto (fun n ↦ Real.sqrt (u ^ 2 + eps n ^ 2)) atTop
        (nhds (Real.sqrt (u ^ 2 + 0 ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp h1
    simpa [Real.sqrt_sq_eq_abs] using h2
  have hcosh_lim : ∀ u : ℝ, 0 ≤ u →
      Tendsto (fun n ↦ phiEps t (eps n) (u ^ 2)) atTop (nhds (Real.cosh (t * u))) := by
    intro u hu
    unfold phiEps
    have h1 : Tendsto (fun n ↦ t * Real.sqrt (u ^ 2 + eps n ^ 2)) atTop (nhds (t * u)) := by
      simpa [abs_of_nonneg hu] using tendsto_const_nhds.mul (hsq_lim u)
    exact (Real.continuous_cosh.tendsto _).comp h1
  have hmid_lim : Tendsto (fun n ↦ dphiEps t (eps n) (‖x‖ ^ 2) * (2 * f y)) atTop
      (nhds (sinhDivNorm t x * f y)) := by
    by_cases hx0 : ‖x‖ = 0
    · obtain ⟨_, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
      rw [hx0] at hfn
      have hf0 : f = 0 := ContinuousLinearMap.ext fun v ↦ by
        have hle : ‖f v‖ ≤ 0 := by
          calc ‖f v‖ ≤ ‖f‖ * ‖v‖ := f.le_opNorm v
            _ = 0 * ‖v‖ := by rw [hfn]
            _ = 0 := zero_mul _
        simpa using norm_le_zero_iff.mp hle
      simp [sinhDivNorm_def, hx0, hf0]
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hr_lim : Tendsto (fun n ↦ Real.sqrt (‖x‖ ^ 2 + eps n ^ 2)) atTop (nhds ‖x‖) := by
        simpa [abs_of_nonneg hx_pos.le] using hsq_lim ‖x‖
      have hd_lim : Tendsto (fun n ↦ dphiEps t (eps n) (‖x‖ ^ 2) * (2 * f y)) atTop
          (nhds (t * Real.sinh (t * ‖x‖) / (2 * ‖x‖) * (2 * f y))) := by
        unfold dphiEps
        exact (((tendsto_const_nhds.mul
          ((Real.continuous_sinh.tendsto _).comp (tendsto_const_nhds.mul hr_lim))).div
          (tendsto_const_nhds.mul hr_lim) (by positivity)).mul tendsto_const_nhds)
      have heq : t * Real.sinh (t * ‖x‖) / (2 * ‖x‖) * (2 * f y) = sinhDivNorm t x * f y := by
        rw [sinhDivNorm_def, ite_eq_right hx0]
        field_simp [hx_pos.ne']
      rwa [heq] at hd_lim
  have hrhs_lim : Tendsto (fun n ↦
      phiEps t (eps n) (‖x‖ ^ 2) + dphiEps t (eps n) (‖x‖ ^ 2) * (2 * f y) +
        D * phiEps t (eps n) (‖x‖ ^ 2) * (Real.exp (t * ‖y‖) - 1 - t * ‖y‖)) atTop
      (nhds (Real.cosh (t * ‖x‖) + sinhDivNorm t x * f y +
        D * Real.cosh (t * ‖x‖) * (Real.exp (t * ‖y‖) - 1 - t * ‖y‖))) :=
    ((hcosh_lim ‖x‖ (norm_nonneg x)).add hmid_lim).add
      ((tendsto_const_nhds.mul (hcosh_lim ‖x‖ (norm_nonneg x))).mul tendsto_const_nhds)
  have hlhs_le : ∀ n, Real.cosh (t * ‖x + y‖) ≤ phiEps t (eps n) (‖x + y‖ ^ 2) := by
    intro n
    unfold phiEps
    have h1 : ‖x + y‖ ≤ Real.sqrt (‖x + y‖ ^ 2 + eps n ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (x + y))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (eps n)])
    exact cosh_mono_nonneg (by positivity) (mul_le_mul_of_nonneg_left h1 ht_pos.le)
  exact ge_of_tendsto' hrhs_lim fun n ↦
    (hlhs_le n).trans (cosh_sqrt_norm_sq_add_le ht_pos x y hf (heps_pos n))

/-- **Pinelis's smooth-space hyperbolic cosine increment inequality** (Pinelis 1994, proof of
Theorem 3.1; backing Section 4.3 Lemma 4.1):
in any `(2, D)`-smooth real normed space `E`, for `x, y : E`, `f ∈ TauCeti.dualitySet ℝ x`, and
`0 ≤ t`,
`Real.cosh (t * ‖x + y‖) ≤ Real.cosh (t * ‖x‖) + sinhDivNorm t x * f y +
D ^ 2 * Real.cosh (t * ‖x‖) * (Real.exp (t * ‖y‖) - 1 - t * ‖y‖)`. -/
theorem cosh_norm_add_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} [IsTwoSmoothWith E D] {t : ℝ} (ht : 0 ≤ t) (x y : E)
    {f : StrongDual ℝ E} (hf : f ∈ TauCeti.dualitySet ℝ x) :
    Real.cosh (t * ‖x + y‖) ≤
      Real.cosh (t * ‖x‖) + sinhDivNorm t x * f y +
        D ^ 2 * Real.cosh (t * ‖x‖) * (Real.exp (t * ‖y‖) - 1 - t * ‖y‖) := by
  have hlin := cosh_norm_add_le_linear (D := D) ht x y hf
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const (E := E) (D := D)
  have hD2 : D ≤ D ^ 2 := by nlinarith only [hD]
  have hexp : 0 ≤ Real.exp (t * ‖y‖) - 1 - t * ‖y‖ := by
    linarith [Real.add_one_le_exp (t * ‖y‖)]
  have hcosh : 0 ≤ Real.cosh (t * ‖x‖) := (Real.cosh_pos _).le
  have hmul : D * Real.cosh (t * ‖x‖) * (Real.exp (t * ‖y‖) - 1 - t * ‖y‖) ≤
      D ^ 2 * Real.cosh (t * ‖x‖) * (Real.exp (t * ‖y‖) - 1 - t * ‖y‖) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD2 hcosh) hexp
  linarith only [hlin, hmul]

end Papers.arxiv_2512_10012
