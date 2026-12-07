module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "The Schwarz lemma for
   holomorphic and minimal disks at the boundary", arXiv:2509.09471,
   https://arxiv.org/abs/2509.09471. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09471.MinimalImmersion
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Papers.arxiv_2509_09471.MinimalInfinitesimal
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle

/-!
# Schwarz–Pick Lemma, Rigidity, and Growth Bound for Conformal Minimal Disks

This file formalizes Section 3 (`\label{sec:minimal}`, up to Lemma `\ref{lem:minimal-growth}`) of
David Kalaj, *Boundary Schwarz lemmas for holomorphic and conformal minimal disks*,
`arXiv:2509.09471v4`, proving the Forstnerič–Kalaj distance-decreasing theorem
(`th:distance-decreasing`) and its Euclidean growth corollary (`lem:minimal-growth`)
unconditionally under standard Lean axioms.

## Main declarations

- `conformalMinimal_cayleyKleinDist_le_poincareDist`: Theorem `th:distance-decreasing`
  (Forstnerič–Kalaj 2024, Thm. 1.4), proving `cayleyKleinDist (F z) (F w) ≤ hyperbolicDist z w`.
- `conformalMinimal_eq_affine_disk_of_dist_eq`: sharp rigidity when equality holds at a distinct
  pair — `F` maps `𝔻` bijectively onto `A ∩ B^n` for a two-dimensional affine subspace `A`, and
  preserves distances from the unique preimage `zc` of the point of `A` closest to `0`.
- `flatDisk_dist_eq_and_strict_lt`: witness at `n = 3` (the flat equatorial disk) showing equality
  at `(0, 1/2)` and strict contraction at `(1/2, I/2)`.
- `conformalMinimal_norm_le`, `conformalMinimal_norm_le_of_map_zero`: Lemma `lem:minimal-growth`.

## Formalization Notes

The final clause of Theorem `th:distance-decreasing` (`main.tex:687`, asserting equality for all
pairs of points once equality holds for one distinct pair) does not hold for the Cayley–Klein
metric `eq:ck-distance` vs. the Poincaré disk metric; see `flatDisk_dist_eq_and_strict_lt` and
`conformalMinimal_eq_affine_disk_of_dist_eq` (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2509_09471

open Complex Metric Set InnerProductSpace
open scoped RealInnerProductSpace ComplexConjugate Topology

/-! ### Private Algebraic and Hyperbolic Helpers -/

private lemma norm_sq_ortho2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0) (x y : ℝ) :
    ‖x • e₁ + y • e₂‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, he₁, he₂, h12]
  simp [sq_abs]

private lemma norm_sq_ortho3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₁ e₂ p : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0)
    (hp₁ : ⟪p, e₁⟫_ℝ = 0) (hp₂ : ⟪p, e₂⟫_ℝ = 0) (x y : ℝ) :
    ‖x • e₁ + y • e₂ + p‖ ^ 2 = x ^ 2 + y ^ 2 + ‖p‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sq_ortho2 he₁ he₂ h12, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm p e₁, real_inner_comm p e₂, hp₁, hp₂]
  ring

private lemma complex_re_sq_add_im_sq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  have h := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply] at h
  linarith only [h, sq z.re, sq z.im]

private lemma real_mem_ball {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
  exact ht1

private lemma one_sub_norm_sq_pos {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (hx : x ∈ ball (0 : E) 1) : 0 < 1 - ‖x‖ ^ 2 := by
  nlinarith only [mem_ball_zero_iff.mp hx, norm_nonneg x]

private lemma harmonicAt_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → ℝ} {z : ℂ} (hf : HarmonicAt f z) (e : E) : HarmonicAt (fun u ↦ f u • e) z := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e
  rw [show (fun u ↦ f u • e) = L ∘ f from funext fun u ↦ by simp [L]]
  exact hf.comp_CLM L

private lemma hyperbolicDist_rot {ζ : ℂ} (hζ : ‖ζ‖ = 1) (z w : ℂ) :
    TauCeti.hyperbolicDist (ζ * z) (ζ * w) = TauCeti.hyperbolicDist z w := by
  rw [TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_def]; congr 1
  rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def, norm_div, norm_div]
  have hzz : conj ζ * ζ = 1 := by rw [mul_comm, Complex.mul_conj', hζ]; norm_num
  rw [show ‖ζ * z - ζ * w‖ = ‖z - w‖ by rw [← mul_sub, norm_mul, hζ, one_mul],
    show conj (ζ * w) * (ζ * z) = conj w * z by
      rw [map_mul]
      calc (conj ζ * conj w) * (ζ * z) = (conj ζ * ζ) * (conj w * z) := by ring
        _ = conj w * z := by rw [hzz, one_mul]]

/-! ### Lorentz Cauchy–Schwarz, Path Integration, and Global Rigidity -/

private lemma lorentz_cauchy_schwarz {n : ℕ} (p y v : EuclideanSpace ℝ (Fin n)) (hy : ‖y‖ < 1) :
    ((1 - ⟪p, y⟫_ℝ) * ⟪y, v⟫_ℝ - (1 - ‖y‖ ^ 2) * ⟪p, v⟫_ℝ) ^ 2 ≤
      ((1 - ⟪p, y⟫_ℝ) ^ 2 - (1 - ‖p‖ ^ 2) * (1 - ‖y‖ ^ 2)) *
        ((1 - ‖y‖ ^ 2) * ‖v‖ ^ 2 + ⟪y, v⟫_ℝ ^ 2) := by
  set A := 1 - ⟪p, y⟫_ℝ; set qy := 1 - ‖y‖ ^ 2; set qp := 1 - ‖p‖ ^ 2
  have hqy : 0 < qy := by nlinarith only [hy, norm_nonneg y]
  set u0 : ℝ := qy - A; set u1 : EuclideanSpace ℝ (Fin n) := qy • p - A • y
  set w0 : ℝ := ⟪y, v⟫_ℝ; set w1 : EuclideanSpace ℝ (Fin n) := qy • v + ⟪y, v⟫_ℝ • y
  have hu_orth : ⟪u1, y⟫_ℝ = u0 := by
    simp only [u1, u0, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, qy, A]
    ring
  have hw_orth : ⟪w1, y⟫_ℝ = w0 := by
    simp only [w1, w0, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, qy,
      real_inner_comm v y]
    ring
  have horth_nn : ∀ (z0 : ℝ) (z1 : EuclideanSpace ℝ (Fin n)),
      ⟪z1, y⟫_ℝ = z0 → 0 ≤ ‖z1‖ ^ 2 - z0 ^ 2 := fun z0 z1 hz ↦ by
    have hcs := real_inner_mul_inner_self_le z1 y
    rw [hz, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
    nlinarith only [hcs, show ‖y‖ ^ 2 ≤ 1 by nlinarith only [hy, norm_nonneg y], sq_nonneg ‖z1‖]
  have hpoly : ∀ t : ℝ, 0 ≤ (‖u1‖ ^ 2 - u0 ^ 2) * t ^ 2 + 2 * (⟪u1, w1⟫_ℝ - u0 * w0) * t +
      (‖w1‖ ^ 2 - w0 ^ 2) := fun t ↦ by
    have h := horth_nn (t * u0 + w0) (t • u1 + w1)
      (by rw [inner_add_left, real_inner_smul_left, hu_orth, hw_orth])
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left] at h
    linarith only [h]
  set α := ‖u1‖ ^ 2 - u0 ^ 2; set β := ⟪u1, w1⟫_ℝ - u0 * w0; set γ := ‖w1‖ ^ 2 - w0 ^ 2
  have hdisc : β ^ 2 ≤ α * γ := by
    by_cases hα : α = 0
    · have hβ : β = 0 := by
        by_contra hβ0; have h1 := hpoly (-(γ + 1) / (2 * β)); rw [hα, zero_mul, zero_add] at h1
        linarith only [h1, show 2 * β * (-(γ + 1) / (2 * β)) + γ = -1 by field_simp [hβ0]; ring]
      rw [hα, hβ]; simp
    · have hα_pos : 0 < α := lt_of_le_of_ne (horth_nn u0 u1 hu_orth) (Ne.symm hα)
      have h1 := hpoly (-β / α)
      rw [show α * (-β / α) ^ 2 + 2 * β * (-β / α) + γ = (α * γ - β ^ 2) / α by
        field_simp [hα_pos.ne']; ring, div_nonneg_iff] at h1
      rcases h1 with ⟨h1a, _⟩ | ⟨_, h1a⟩ <;> linarith only [h1a, hα_pos]
  rw [show α = qy * (A ^ 2 - qp * qy) by
      simp only [α, u1, u0, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_left,
        real_inner_smul_right, mul_pow, sq_abs, qy, qp, A]; ring,
    show γ = qy * (qy * ‖v‖ ^ 2 + ⟪y, v⟫_ℝ ^ 2) by
      simp only [γ, w1, w0, norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_left,
        real_inner_smul_right, mul_pow, sq_abs, qy, real_inner_comm v y]; ring,
    show β = qy * (qy * ⟪p, v⟫_ℝ - A * ⟪y, v⟫_ℝ) by
      simp only [β, u1, w1, u0, w0, inner_sub_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm y p, qy, A]; ring]
    at hdisc
  exact le_of_mul_le_mul_left (show qy ^ 2 * (A * ⟪y, v⟫_ℝ - qy * ⟪p, v⟫_ℝ) ^ 2 ≤
    qy ^ 2 * ((A ^ 2 - qp * qy) * (qy * ‖v‖ ^ 2 + ⟪y, v⟫_ℝ ^ 2)) by nlinarith only [hdisc])
    (by positivity)

private lemma hasDerivAt_cayleyKlein_along_ray {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hne : F (t : ℂ) ≠ F 0) :
    let d : ℝ → ℝ := fun s ↦ Real.arcosh
      ((1 - ⟪F 0, F (s : ℂ)⟫_ℝ) / Real.sqrt ((1 - ‖F 0‖ ^ 2) * (1 - ‖F (s : ℂ)‖ ^ 2)))
    ∃ d' : ℝ, HasDerivAt d d' t ∧
      d' ^ 2 ≤ TauCeti.kleinBallMetric (F (t : ℂ)) (fderiv ℝ F (t : ℂ) 1)
        (fderiv ℝ F (t : ℂ) 1) := by
  intro d; have ht_ball := real_mem_ball ht0.le ht1; have h0_ball : (0 : ℂ) ∈ ball 0 1 := by simp
  set p := F 0; set y := F (t : ℂ); set v := fderiv ℝ F (t : ℂ) 1
  have hp_mem := hmaps h0_ball; have hy_mem := hmaps ht_ball
  have hqp : 0 < 1 - ‖p‖ ^ 2 := one_sub_norm_sq_pos hp_mem
  have hqy : 0 < 1 - ‖y‖ ^ 2 := one_sub_norm_sq_pos hy_mem
  have hprod_pos : 0 < (1 - ‖p‖ ^ 2) * (1 - ‖y‖ ^ 2) := mul_pos hqp hqy
  have hsqrt_pos : 0 < Real.sqrt ((1 - ‖p‖ ^ 2) * (1 - ‖y‖ ^ 2)) := Real.sqrt_pos.mpr hprod_pos
  have hx_d : HasDerivAt (fun s : ℝ ↦ F (s : ℂ)) v t :=
    (hF.differentiableAt ht_ball).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (hasDerivAt_id t).ofReal_comp)
  have hnum_d : HasDerivAt (fun s : ℝ ↦ 1 - ⟪p, F (s : ℂ)⟫_ℝ) (-⟪p, v⟫_ℝ) t := by
    simpa [inner_zero_left] using (HasDerivAt.inner ℝ (hasDerivAt_const t p) hx_d).const_sub 1
  have hden_d : HasDerivAt (fun s : ℝ ↦ Real.sqrt ((1 - ‖p‖ ^ 2) * (1 - ‖F (s : ℂ)‖ ^ 2)))
      (((1 - ‖p‖ ^ 2) * -(2 * ⟪y, v⟫_ℝ)) / (2 * Real.sqrt ((1 - ‖p‖ ^ 2) * (1 - ‖y‖ ^ 2)))) t :=
    (((by simpa [y, real_inner_comm] using hx_d.norm_sq.const_sub 1 :
      HasDerivAt (fun s : ℝ ↦ 1 - ‖F (s : ℂ)‖ ^ 2) (-(2 * ⟪y, v⟫_ℝ)) t).const_mul
      (1 - ‖p‖ ^ 2))).sqrt hprod_pos.ne'
  set f : ℝ → ℝ := fun s ↦ (1 - ⟪p, F (s : ℂ)⟫_ℝ) /
    Real.sqrt ((1 - ‖p‖ ^ 2) * (1 - ‖F (s : ℂ)‖ ^ 2))
  have hf_gt_one : 1 < f t := by
    have hck_pos : 0 < cayleyKleinDist hp_mem hy_mem :=
      lt_of_le_of_ne (cayleyKleinDist_nonneg hp_mem hy_mem)
        (Ne.symm (mt (cayleyKleinDist_eq_zero_iff hp_mem hy_mem).mp hne.symm))
    simpa [f, p, y] using (cosh_cayleyKleinDist hp_mem hy_mem) ▸ Real.one_lt_cosh.mpr hck_pos.ne'
  have hd_deriv := (Real.hasDerivAt_arcosh hf_gt_one).comp t (hnum_d.div hden_d hsqrt_pos.ne')
  set N := (1 - ⟪p, y⟫_ℝ) ^ 2 - (1 - ‖p‖ ^ 2) * (1 - ‖y‖ ^ 2)
  have hsq_p : Real.sqrt ((1 - ‖p‖ ^ 2) * (1 - ‖y‖ ^ 2)) ^ 2 = (1 - ‖p‖ ^ 2) * (1 - ‖y‖ ^ 2) :=
    Real.sq_sqrt hprod_pos.le
  have hft_sq : (f t) ^ 2 = (1 - ⟪p, y⟫_ℝ) ^ 2 / ((1 - ‖p‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by
    change ((1 - ⟪p, y⟫_ℝ) / Real.sqrt ((1 - ‖p‖ ^ 2) * (1 - ‖y‖ ^ 2))) ^ 2 = _
    rw [div_pow, hsq_p]
  have hN_pos : 0 < N := by
    have h1 : 1 < (f t) ^ 2 := by nlinarith only [hf_gt_one]
    rw [hft_sq, one_lt_div hprod_pos] at h1
    linarith only [h1]
  have hsqrt_f : Real.sqrt ((f t) ^ 2 - 1) =
      Real.sqrt N / Real.sqrt ((1 - ‖p‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by
    rw [show (f t) ^ 2 - 1 = N / ((1 - ‖p‖ ^ 2) * (1 - ‖y‖ ^ 2)) by
      rw [hft_sq]; dsimp only [N]; field_simp [hprod_pos.ne'], Real.sqrt_div hN_pos.le]
  set d' := ((1 - ⟪p, y⟫_ℝ) * ⟪y, v⟫_ℝ - (1 - ‖y‖ ^ 2) * ⟪p, v⟫_ℝ) / ((1 - ‖y‖ ^ 2) * Real.sqrt N)
  rw [show (Real.sqrt ((f t) ^ 2 - 1))⁻¹ *
      ((-⟪p, v⟫_ℝ * Real.sqrt ((1 - ‖p‖ ^ 2) * (1 - ‖y‖ ^ 2)) -
        (1 - ⟪p, y⟫_ℝ) * (((1 - ‖p‖ ^ 2) * -(2 * ⟪y, v⟫_ℝ)) /
          (2 * Real.sqrt ((1 - ‖p‖ ^ 2) * (1 - ‖y‖ ^ 2))))) /
        Real.sqrt ((1 - ‖p‖ ^ 2) * (1 - ‖y‖ ^ 2)) ^ 2) = d' by
    rw [hsqrt_f, hsq_p]; dsimp only [d']
    field_simp [hsqrt_pos.ne', (Real.sqrt_pos.mpr hN_pos).ne', hqp.ne', hqy.ne']; rw [hsq_p]; ring]
    at hd_deriv
  refine ⟨d', hd_deriv, ?_⟩
  rw [TauCeti.kleinBallMetric_self,
    show d' ^ 2 = ((1 - ⟪p, y⟫_ℝ) * ⟪y, v⟫_ℝ - (1 - ‖y‖ ^ 2) * ⟪p, v⟫_ℝ) ^ 2 /
      ((1 - ‖y‖ ^ 2) ^ 2 * N) by simp only [d', div_pow, mul_pow, Real.sq_sqrt hN_pos.le],
    div_add_div _ _ hqy.ne' (pow_ne_zero 2 hqy.ne'),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left
    (lorentz_cauchy_schwarz p y v (mem_ball_zero_iff.mp hy_mem))
    (by positivity : 0 ≤ (1 - ‖y‖ ^ 2) ^ 2), hqy]

private lemma ckMetric_comp_scaledDiskAut_real {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) {t : ℝ} (ht_ball : (t : ℂ) ∈ ball (0 : ℂ) 1) :
    TauCeti.kleinBallMetric ((F ∘ Complex.scaledDiskAut 1 (t : ℂ)) 0)
        (fderiv ℝ (F ∘ Complex.scaledDiskAut 1 (t : ℂ)) 0 1)
        (fderiv ℝ (F ∘ Complex.scaledDiskAut 1 (t : ℂ)) 0 1) =
      (1 - t ^ 2) ^ 2 *
        TauCeti.kleinBallMetric (F (t : ℂ)) (fderiv ℝ F (t : ℂ) 1) (fderiv ℝ F (t : ℂ) 1) := by
  have hφ0 : Complex.scaledDiskAut 1 (t : ℂ) 0 = (t : ℂ) :=
    Complex.scaledDiskAut_zero one_ne_zero _
  have hφ_d : HasDerivAt (Complex.scaledDiskAut 1 (t : ℂ)) ((1 - t ^ 2 : ℝ) : ℂ) 0 := by
    convert Complex.hasDerivAt_scaledDiskAut 1 (t : ℂ) 0
      (Complex.add_conj_mul_ne_zero_of_mem_closedBall ht_ball (mem_closedBall_self zero_le_one))
      using 1
    simp [Complex.conj_ofReal, sq]
  have hF_d : HasFDerivAt F (fderiv ℝ F (t : ℂ)) (Complex.scaledDiskAut 1 (t : ℂ) 0) := by
    rw [hφ0]; exact (hF.differentiableAt ht_ball).hasFDerivAt
  have hfd : fderiv ℝ (F ∘ Complex.scaledDiskAut 1 (t : ℂ)) 0 1 =
      (1 - t ^ 2) • fderiv ℝ F (t : ℂ) 1 := by
    rw [(hF_d.comp 0 (hφ_d.hasFDerivAt.restrictScalars ℝ)).fderiv, ContinuousLinearMap.comp_apply,
      show (ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ ((1 - t ^ 2 : ℝ) : ℂ))) 1 =
          (1 - t ^ 2) • (1 : ℂ) by simp [Complex.real_smul], map_smul]
  rw [TauCeti.kleinBallMetric_self, TauCeti.kleinBallMetric_self, Function.comp_apply, hφ0, hfd,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  ring

private lemma path_integration_core {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1) (ht₀_mem : (t₀ : ℂ) ∈ ball (0 : ℂ) 1) :
    cayleyKleinDist (hmaps (by simp : (0 : ℂ) ∈ ball 0 1)) (hmaps ht₀_mem) ≤ Real.artanh t₀ ∧
    (cayleyKleinDist (hmaps (by simp : (0 : ℂ) ∈ ball 0 1)) (hmaps ht₀_mem) = Real.artanh t₀ →
      IsAffineDiskMap F) := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hartanh_pos : 0 < Real.artanh t₀ :=
    lt_of_le_of_ne (Real.artanh_nonneg ht₀0.le) (Ne.symm fun h0 ↦ by
      rcases Real.artanh_eq_zero_iff.mp h0 with h | h | h <;> linarith only [h, ht₀0, ht₀1])
  by_cases hFt₀ : F (t₀ : ℂ) = F 0
  · have hzero := (cayleyKleinDist_eq_zero_iff (hmaps h0_mem) (hmaps ht₀_mem)).mpr hFt₀.symm
    exact ⟨by linarith only [hzero, hartanh_pos],
      fun heq ↦ by linarith only [heq, hzero, hartanh_pos]⟩
  set S : Set ℝ := {t ∈ Icc 0 t₀ | F (t : ℂ) = F 0}
  have hF_ray : ContinuousOn (fun t : ℝ ↦ F (t : ℂ)) (Icc 0 t₀) :=
    hF.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun _ ht ↦ real_mem_ball ht.1 (ht.2.trans_lt ht₀1)
  have hS_cl : IsClosed S := by
    rw [show S = Icc 0 t₀ ∩ (fun t : ℝ ↦ F (t : ℂ)) ⁻¹' {F 0} by ext t; simp [S]]
    exact hF_ray.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS_bdd : BddAbove S := ⟨t₀, fun _ ht ↦ ht.1.2⟩; set t_star := sSup S
  have ht_star_mem : t_star ∈ S := hS_cl.csSup_mem ⟨0, ⟨⟨le_rfl, ht₀0.le⟩, by simp⟩⟩ hS_bdd
  have ht_star_lt : t_star < t₀ :=
    lt_of_le_of_ne ht_star_mem.1.2 fun h ↦ hFt₀ (h ▸ ht_star_mem.2)
  have hne_Ioo : ∀ t ∈ Ioo t_star t₀, F (t : ℂ) ≠ F 0 := fun t ht hEq ↦
    not_lt_of_ge (le_csSup hS_bdd ⟨⟨ht_star_mem.1.1.trans ht.1.le, ht.2.le⟩, hEq⟩) ht.1
  set d : ℝ → ℝ := fun t ↦ Real.arcosh
    ((1 - ⟪F 0, F (t : ℂ)⟫_ℝ) / Real.sqrt ((1 - ‖F 0‖ ^ 2) * (1 - ‖F (t : ℂ)‖ ^ 2)))
  set g : ℝ → ℝ := fun t ↦ Real.artanh t - d t
  have hd_ck : ∀ (t : ℝ) (ht : (t : ℂ) ∈ ball (0 : ℂ) 1),
      d t = cayleyKleinDist (hmaps h0_mem) (hmaps ht) :=
    fun t ht ↦ (cayleyKleinDist_eq_arcosh (hmaps h0_mem) (hmaps ht)).symm
  have hg_cont : ContinuousOn g (Icc t_star t₀) := by
    have hsub : Icc t_star t₀ ⊆ Icc 0 t₀ := fun _ ht ↦ ⟨ht_star_mem.1.1.trans ht.1, ht.2⟩
    have hFc := hF_ray.mono hsub
    have htb : ∀ t ∈ Icc t_star t₀, (t : ℂ) ∈ ball (0 : ℂ) 1 :=
      fun _ ht ↦ real_mem_ball (hsub ht).1 (ht.2.trans_lt ht₀1)
    refine ContinuousOn.sub (fun t ht ↦ (Real.hasDerivAt_artanh
        ⟨by linarith only [ht_star_mem.1.1, ht.1], ht.2.trans_lt ht₀1⟩).continuousAt
        |>.continuousWithinAt)
      (Real.continuousOn_arcosh.comp
        ((continuousOn_const.sub (continuousOn_const.inner hFc)).div
          (Real.continuous_sqrt.comp_continuousOn
            (continuousOn_const.mul (continuousOn_const.sub (hFc.norm.pow 2))))
          fun t ht ↦ (Real.sqrt_pos.mpr (mul_pos (one_sub_norm_sq_pos (hmaps h0_mem))
            (one_sub_norm_sq_pos (hmaps (htb t ht))))).ne')
        fun t ht ↦ by
          rw [mem_Ici, ← cosh_cayleyKleinDist (hmaps h0_mem) (hmaps (htb t ht))]
          exact Real.one_le_cosh _)
  have hg_deriv : ∀ t ∈ Ioo t_star t₀, ∃ d' : ℝ, HasDerivAt g ((1 - t ^ 2)⁻¹ - d') t ∧
      d' ≤ (1 - t ^ 2)⁻¹ ∧
      d' ^ 2 ≤ TauCeti.kleinBallMetric (F (t : ℂ)) (fderiv ℝ F (t : ℂ) 1)
        (fderiv ℝ F (t : ℂ) 1) := by
    intro t ht; have ht0 := ht_star_mem.1.1.trans_lt ht.1; have ht1 := ht.2.trans ht₀1
    have ht_b := real_mem_ball ht0.le ht1
    obtain ⟨d', hd', hd'_le⟩ := hasDerivAt_cayleyKlein_along_ray hF hmaps ht0 ht1 (hne_Ioo t ht)
    have hck : (1 - t ^ 2) ^ 2 *
        TauCeti.kleinBallMetric (F (t : ℂ)) (fderiv ℝ F (t : ℂ) 1) (fderiv ℝ F (t : ℂ) 1) ≤ 1 := by
      rw [← ckMetric_comp_scaledDiskAut_real hF ht_b]
      exact (infinitesimal_ck_at_zero (hF.comp_scaledDiskAut ht_b)
        (fun w hw ↦ hmaps (Complex.mapsTo_scaledDiskAut_ball ht_b hw)) (v := 1) norm_one).1
    have hd'_bd : d' ≤ (1 - t ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by nlinarith only [ht0, ht1])]
      nlinarith only [(mul_le_mul_of_nonneg_left hd'_le (by positivity)).trans hck,
        sq_nonneg (d' * (1 - t ^ 2) - 1),
        show (d' * (1 - t ^ 2)) ^ 2 = (1 - t ^ 2) ^ 2 * d' ^ 2 by ring]
    exact ⟨d', (Real.hasDerivAt_artanh ⟨by linarith only [ht0], ht1⟩).sub hd', hd'_bd, hd'_le⟩
  have hg_mono : MonotoneOn g (Icc t_star t₀) :=
    monotoneOn_of_deriv_nonneg (convex_Icc t_star t₀) hg_cont
      (by rw [interior_Icc]; intro t ht; exact (hg_deriv t ht).choose_spec.1.differentiableAt
        |>.differentiableWithinAt)
      (by rw [interior_Icc]; intro t ht; obtain ⟨d', hgd, hle, _⟩ := hg_deriv t ht
          rw [hgd.deriv]; linarith only [hle])
  have hgt_star : g t_star = Real.artanh t_star := by
    have hd0 : d t_star = 0 := by
      rw [hd_ck t_star (real_mem_ball ht_star_mem.1.1 (ht_star_lt.trans ht₀1)),
        cayleyKleinDist_eq_zero_iff]
      exact ht_star_mem.2.symm
    simp [g, hd0]
  have hmono_end : g t_star ≤ g t₀ :=
    hg_mono (left_mem_Icc.mpr ht_star_lt.le) (right_mem_Icc.mpr ht_star_lt.le) ht_star_lt.le
  refine ⟨?_, fun heq ↦ ?_⟩
  · rw [← hd_ck t₀ ht₀_mem]
    linarith only [hgt_star, hmono_end, show g t₀ = Real.artanh t₀ - d t₀ from rfl,
      Real.artanh_nonneg ht_star_mem.1.1]
  have hgt₀ : g t₀ = 0 := by
    change Real.artanh t₀ - d t₀ = 0; rw [hd_ck t₀ ht₀_mem, heq, sub_self]
  have ht_star_zero : t_star = 0 := by
    rcases Real.artanh_eq_zero_iff.mp (show Real.artanh t_star = 0 by
      linarith only [hgt_star, hmono_end, hgt₀, Real.artanh_nonneg ht_star_mem.1.1]) with h | h | h
    · linarith only [h, ht_star_mem.1.1]
    · exact h
    · linarith only [h, ht_star_lt, ht₀1]
  have hg_zero : ∀ t ∈ Icc t_star t₀, g t = 0 := fun t ht ↦ by
    have h1 := hg_mono (left_mem_Icc.mpr ht_star_lt.le) ht ht.1
    have h2 := hg_mono ht (right_mem_Icc.mpr ht_star_lt.le) ht.2
    rw [hgt_star, ht_star_zero, Real.artanh_zero] at h1
    linarith only [h1, h2, hgt₀]
  let s := t₀ / 2
  have hs0 : 0 < s := by dsimp [s]; linarith only [ht₀0]
  have hs1 : s < 1 := by dsimp [s]; linarith only [ht₀0, ht₀1]
  have hs_mem : s ∈ Ioo t_star t₀ := by
    rw [ht_star_zero]; exact ⟨hs0, by dsimp [s]; linarith only [ht₀0]⟩
  obtain ⟨d', hgd, _, hd'_le⟩ := hg_deriv s hs_mem
  have hd'_eq : d' = (1 - s ^ 2)⁻¹ := by
    linarith only [hgd.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs_mem) fun t ht ↦
        hg_zero t ⟨ht.1.le, ht.2.le⟩))]
  have hs_ball := real_mem_ball hs0.le hs1
  have hinf := infinitesimal_ck_at_zero (hF.comp_scaledDiskAut hs_ball)
    (fun w hw ↦ hmaps (Complex.mapsTo_scaledDiskAut_ball hs_ball hw)) (v := 1) norm_one
  have hck_eq :
      TauCeti.kleinBallMetric ((F ∘ Complex.scaledDiskAut 1 (s : ℂ)) 0)
        (fderiv ℝ (F ∘ Complex.scaledDiskAut 1 (s : ℂ)) 0 1)
        (fderiv ℝ (F ∘ Complex.scaledDiskAut 1 (s : ℂ)) 0 1) = 1 := by
    have h1 : (1 - s ^ 2) ^ 2 * d' ^ 2 = 1 := by
      rw [hd'_eq]; field_simp [(show 0 < 1 - s ^ 2 by nlinarith only [hs0, hs1]).ne']
    have hge := mul_le_mul_of_nonneg_left hd'_le (by positivity : 0 ≤ (1 - s ^ 2) ^ 2)
    have hle :
        TauCeti.kleinBallMetric ((F ∘ Complex.scaledDiskAut 1 (s : ℂ)) 0)
          (fderiv ℝ (F ∘ Complex.scaledDiskAut 1 (s : ℂ)) 0 1)
          (fderiv ℝ (F ∘ Complex.scaledDiskAut 1 (s : ℂ)) 0 1) ≤ 1 := hinf.1
    rw [ckMetric_comp_scaledDiskAut_real hF hs_ball] at hle ⊢
    linarith only [hle, hge, h1]
  obtain ⟨e₁, e₂, p_perp, β₀, he₁, he₂, he₁₂, hp₁, hp₂, hp_lt, hβ₀_bij, hβ₀_iso, hFs_eq⟩ :=
    isAffineDiskMap_iff.mp (hinf.2 hck_eq)
  have hnegs_ball : (-(s : ℂ)) ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hs_ball
  rw [isAffineDiskMap_iff]
  refine ⟨e₁, e₂, p_perp, β₀ ∘ Complex.scaledDiskAut 1 (-(s : ℂ)), he₁, he₂, he₁₂, hp₁, hp₂, hp_lt,
    hβ₀_bij.comp (Complex.bijOn_scaledDiskAut_ball hnegs_ball), fun z hz w hw ↦ by
      rw [Function.comp_apply, Function.comp_apply,
        hβ₀_iso _ (Complex.mapsTo_scaledDiskAut_ball hnegs_ball hz) _
          (Complex.mapsTo_scaledDiskAut_ball hnegs_ball hw),
        scaledDiskAut_one_hyperbolicDist hnegs_ball hz hw], fun z hz ↦ ?_⟩
  have h1 := hFs_eq (Complex.scaledDiskAut 1 (-(s : ℂ)) z)
    (Complex.mapsTo_scaledDiskAut_ball hnegs_ball hz)
  change F (Complex.scaledDiskAut 1 (s : ℂ) (Complex.scaledDiskAut 1 (-(s : ℂ)) z)) = _ at h1
  rwa [show Complex.scaledDiskAut 1 (s : ℂ) (Complex.scaledDiskAut 1 (-(s : ℂ)) z) = z by
    simpa only [neg_neg] using scaledDiskAut_one_leftInvOn hnegs_ball hz] at h1

private lemma exists_aut_zero_and_pos {z₀ w₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hw₀ : w₀ ∈ ball (0 : ℂ) 1) (hne : z₀ ≠ w₀) :
    ∃ (ψ ψ_inv : ℂ → ℂ) (t₀ : ℝ), 0 < t₀ ∧ t₀ < 1 ∧ ψ 0 = z₀ ∧ ψ (t₀ : ℂ) = w₀ ∧
      BijOn ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧ LeftInvOn ψ_inv ψ (ball (0 : ℂ) 1) ∧
      RightInvOn ψ_inv ψ (ball (0 : ℂ) 1) ∧ MapsTo ψ_inv (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
        TauCeti.hyperbolicDist (ψ z) (ψ w) = TauCeti.hyperbolicDist z w) ∧
      ∀ {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)},
        IsConformalMinimalImmersion F → IsConformalMinimalImmersion (F ∘ ψ) := by
  have hnegz₀ : -z₀ ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz₀
  set u := Complex.scaledDiskAut 1 (-z₀) w₀
  have hu_mem := Complex.mapsTo_scaledDiskAut_ball hnegz₀ hw₀
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have h1 := scaledDiskAut_one_leftInvOn hnegz₀ hw₀
    rw [neg_neg, show Complex.scaledDiskAut 1 (-z₀) w₀ = 0 from hu0] at h1
    exact hne (by simpa only [Complex.scaledDiskAut_zero one_ne_zero] using h1)
  set t₀ := ‖u‖; have ht₀0 : 0 < t₀ := norm_pos_iff.mpr hu_ne
  set ζ : ℂ := u / (t₀ : ℂ)
  have hζ : ‖ζ‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀0, div_self ht₀0.ne']
  have hζ0 : ζ ≠ 0 := by intro h; simp [h] at hζ
  set ψ : ℂ → ℂ := fun z ↦ Complex.scaledDiskAut 1 z₀ (ζ * z)
  set ψ_inv : ℂ → ℂ := fun w ↦ ζ⁻¹ * Complex.scaledDiskAut 1 (-z₀) w
  have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦
    Complex.mapsTo_scaledDiskAut_ball hz₀ (by simpa [mem_ball_zero_iff, norm_mul, hζ] using hz)
  have hψ_inv_maps : MapsTo ψ_inv (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    simpa [ψ_inv, mem_ball_zero_iff, norm_mul, norm_inv, hζ] using
      Complex.mapsTo_scaledDiskAut_ball hnegz₀ hw
  have hleft : LeftInvOn ψ_inv ψ (ball (0 : ℂ) 1) := fun z hz ↦ by
    dsimp only [ψ_inv, ψ]
    rw [scaledDiskAut_one_leftInvOn hz₀ (by simpa [mem_ball_zero_iff, norm_mul, hζ] using hz),
      inv_mul_cancel_left₀ hζ0]
  have hright : RightInvOn ψ_inv ψ (ball (0 : ℂ) 1) := fun w hw ↦ by
    simp only [ψ, ψ_inv, mul_inv_cancel_left₀ hζ0,
      show Complex.scaledDiskAut 1 z₀ (Complex.scaledDiskAut 1 (-z₀) w) = w by
        simpa only [neg_neg] using scaledDiskAut_one_leftInvOn hnegz₀ hw]
  refine ⟨ψ, ψ_inv, t₀, ht₀0, mem_ball_zero_iff.mp hu_mem,
    by simp [ψ],
    by dsimp only [ψ, ζ]; rw [div_mul_cancel₀ u (Complex.ofReal_ne_zero.mpr ht₀0.ne')]
       simpa only [u, neg_neg] using scaledDiskAut_one_leftInvOn hnegz₀ hw₀,
    ⟨hψ_maps, hleft.injOn, hright.surjOn hψ_inv_maps⟩, hleft, hright, hψ_inv_maps,
    fun z hz w hw ↦ by
      rw [scaledDiskAut_one_hyperbolicDist hz₀ (by simpa [mem_ball_zero_iff, norm_mul, hζ] using hz)
        (by simpa [mem_ball_zero_iff, norm_mul, hζ] using hw), hyperbolicDist_rot hζ],
    fun hF ↦ (hF.comp_scaledDiskAut hz₀).comp_rotation hζ⟩

/-! ### Theorem `th:distance-decreasing` and Lemma `lem:minimal-growth` -/

/-- **Theorem `th:distance-decreasing` (Forstnerič–Kalaj 2024, Thm. 1.4, `main.tex:681-688`)**:
every conformal minimal immersion `F : 𝔻 → B^n` is distance-decreasing from the Poincaré metric on
the open unit disk to the Cayley–Klein metric on the Euclidean unit ball. -/
theorem conformalMinimal_cayleyKleinDist_le_poincareDist {n : ℕ}
    {F : ℂ → EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    cayleyKleinDist (hmaps hz) (hmaps hw) ≤ TauCeti.hyperbolicDist z w := by
  by_cases hzw : z = w
  · subst hzw; simp
  obtain ⟨ψ, _, t₀, ht₀0, ht₀1, hψ0, hψt, hψ_bij, _, _, _, hψ_iso, hψ_cmi⟩ :=
    exists_aut_zero_and_pos hz hw hzw
  have ht₀_mem := real_mem_ball ht₀0.le ht₀1
  have hcore := (path_integration_core (hψ_cmi hF)
    (fun u hu ↦ hmaps (hψ_bij.1 hu)) ht₀0 ht₀1 ht₀_mem).1
  rw [show TauCeti.hyperbolicDist z w = Real.artanh t₀ by
    rw [← hψ0, ← hψt, hψ_iso 0 (by simp) (t₀ : ℂ) ht₀_mem, TauCeti.hyperbolicDist_comm,
      TauCeti.hyperbolicDist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀0]]
  convert hcore using 2 <;> simp [Function.comp_apply, hψ0, hψt]

/-- **Rigidity in Theorem `th:distance-decreasing` (`main.tex:687`, sharp repaired statement)**:
if a conformal minimal immersion `F : 𝔻 → B^n` attains `cayleyKleinDist (F z₀) (F w₀) =
hyperbolicDist z₀ w₀` for one pair of distinct points `z₀ ≠ w₀`, then `F` maps `𝔻` bijectively onto
a totally geodesic affine disk `A ∩ B^n` (where `A` is a two-dimensional affine subspace), and there
exists a center point `zc ∈ 𝔻` (mapped to the point of `A` closest to `0`) from which `F` preserves
distances to every point `w ∈ 𝔻`. All-pairs equality never holds because `(𝔻, hyperbolicDist)` has
curvature `-4` while `(A ∩ B^n, cayleyKleinDist)` has curvature `-1`; see
`flatDisk_dist_eq_and_strict_lt`. -/
theorem conformalMinimal_eq_affine_disk_of_dist_eq {n : ℕ}
    {F : ℂ → EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    {z₀ w₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hw₀ : w₀ ∈ ball (0 : ℂ) 1) (hne : z₀ ≠ w₀)
    (heq : cayleyKleinDist (hmaps hz₀) (hmaps hw₀) = TauCeti.hyperbolicDist z₀ w₀) :
    ∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ A.direction = 2 ∧
      BijOn F (ball (0 : ℂ) 1) ((A : Set _) ∩ ball 0 1) ∧
      ∃ (zc : ℂ) (hzc : zc ∈ ball (0 : ℂ) 1),
        ∀ w (hw : w ∈ ball (0 : ℂ) 1),
          cayleyKleinDist (hmaps hzc) (hmaps hw) = TauCeti.hyperbolicDist zc w := by
  obtain ⟨ψ, ψ_inv, t₀, ht₀0, ht₀1, hψ0, hψt, hψ_bij, hleft, hright, hψ_inv_maps, hψ_iso, hψ_cmi⟩ :=
    exists_aut_zero_and_pos hz₀ hw₀ hne
  have ht₀_mem := real_mem_ball ht₀0.le ht₀1
  have hmapsψ : MapsTo (F ∘ ψ) (ball (0 : ℂ) 1) (ball 0 1) := fun u hu ↦ hmaps (hψ_bij.1 hu)
  have heqψ : cayleyKleinDist (hmapsψ (by simp : (0 : ℂ) ∈ ball 0 1)) (hmapsψ ht₀_mem) =
      Real.artanh t₀ := by
    rw [← show TauCeti.hyperbolicDist z₀ w₀ = Real.artanh t₀ by
      rw [← hψ0, ← hψt, hψ_iso 0 (by simp) (t₀ : ℂ) ht₀_mem, TauCeti.hyperbolicDist_comm,
        TauCeti.hyperbolicDist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀0],
      ← heq]
    congr 2 <;> simp [Function.comp_apply, hψ0, hψt]
  obtain ⟨e₁, e₂, p_perp, β₀, he₁, he₂, he₁₂, hp₁, hp₂, hp_lt, hβ₀_bij, hβ₀_iso, hFψ_eq⟩ :=
    isAffineDiskMap_iff.mp
      ((path_integration_core (hψ_cmi hF) hmapsψ ht₀0 ht₀1 ht₀_mem).2 heqψ)
  have h1p : 0 < 1 - ‖p_perp‖ ^ 2 := by nlinarith only [hp_lt, norm_nonneg p_perp]
  set R := Real.sqrt (1 - ‖p_perp‖ ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr h1p
  have hR_sq : R ^ 2 = 1 - ‖p_perp‖ ^ 2 := Real.sq_sqrt h1p.le
  set β : ℂ → ℂ := β₀ ∘ ψ_inv
  have hβ_bij : BijOn β (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    hβ₀_bij.comp ⟨hψ_inv_maps, hright.injOn, hleft.surjOn hψ_bij.1⟩
  have hβ_iso : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      TauCeti.hyperbolicDist (β z) (β w) = TauCeti.hyperbolicDist z w := fun z hz w hw ↦ by
    have h1 := hψ_iso _ (hψ_inv_maps hz) _ (hψ_inv_maps hw)
    rw [hright hz, hright hw] at h1
    simp only [β, Function.comp_apply]
    rw [hβ₀_iso _ (hψ_inv_maps hz) _ (hψ_inv_maps hw), ← h1]
  have hF_eq : ∀ z ∈ ball (0 : ℂ) 1,
      F z = (R * (β z).re) • e₁ + (R * (β z).im) • e₂ + p_perp := fun z hz ↦ by
    simpa [Function.comp_apply, hright hz, β, R] using hFψ_eq (ψ_inv z) (hψ_inv_maps hz)
  set A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
    AffineSubspace.mk' p_perp (Submodule.span ℝ (Set.range ![e₁, e₂]))
  have hli : LinearIndependent ℝ ![e₁, e₂] :=
    linearIndependent_of_ne_zero_of_inner_eq_zero (fun i ↦ by fin_cases i <;> intro h <;> simp_all)
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]
  have he₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he₁₂]
  have hbij : BijOn F (ball (0 : ℂ) 1) ((A : Set _) ∩ ball 0 1) := by
    refine ⟨fun z hz ↦ ⟨?_, hmaps hz⟩, fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_, fun y ⟨hyA, hyB⟩ ↦ ?_⟩
    · simp only [A, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, hF_eq z hz,
        add_sub_cancel_right]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [hF_eq z₁ hz₁, hF_eq z₂ hz₂] at hEq
      have hre : (β z₁).re = (β z₂).re := by
        have h := congrArg (fun x ↦ ⟪x, e₁⟫_ℝ) hEq
        simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁, he₂₁,
          hp₁] at h
        nlinarith only [h, hR_pos]
      have him : (β z₁).im = (β z₂).im := by
        have h := congrArg (fun x ↦ ⟪x, e₂⟫_ℝ) hEq
        simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₂, he₁₂,
          hp₂] at h
        nlinarith only [h, hR_pos]
      exact hβ_bij.2.1 hz₁ hz₂ (Complex.ext hre him)
    · obtain ⟨t₁, t₂, ht⟩ := Submodule.mem_span_pair.mp (by
        have h1 : y - p_perp ∈ Submodule.span ℝ (Set.range ![e₁, e₂]) := by
          simpa only [A, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] using hyA
        rwa [show Set.range ![e₁, e₂] = {e₁, e₂} by ext x; simp; tauto] at h1)
      have hy_eq : y = t₁ • e₁ + t₂ • e₂ + p_perp := eq_add_of_sub_eq ht.symm
      set u : ℂ := ((t₁ / R : ℝ) : ℂ) + ((t₂ / R : ℝ) : ℂ) * I
      have hu_mem : u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        have hu_sq : ‖u‖ ^ 2 < 1 := by
          rw [show ‖u‖ ^ 2 = (t₁ ^ 2 + t₂ ^ 2) / R ^ 2 by
            rw [← complex_re_sq_add_im_sq]; simp [u]; field_simp [hR_pos.ne'],
            div_lt_one (by positivity)]
          nlinarith only [show ‖y‖ ^ 2 = t₁ ^ 2 + t₂ ^ 2 + ‖p_perp‖ ^ 2 by
            rw [hy_eq, norm_sq_ortho3 he₁ he₂ he₁₂ hp₁ hp₂], mem_ball_zero_iff.mp hyB,
            norm_nonneg y, hR_sq]
        nlinarith only [hu_sq, norm_nonneg u]
      obtain ⟨z, hz, hβz⟩ := hβ_bij.2.2 hu_mem
      exact ⟨z, hz, by rw [hF_eq z hz, hβz]; simp [u, mul_div_cancel₀ _ hR_pos.ne', hy_eq]⟩
  obtain ⟨zc, hzc, hβzc⟩ := hβ_bij.2.2 (by simp : (0 : ℂ) ∈ ball 0 1)
  refine ⟨A, by rw [AffineSubspace.direction_mk', finrank_span_eq_card hli, Fintype.card_fin],
    hbij, zc, hzc, fun w hw ↦ ?_⟩
  have hFzc : F zc = p_perp := by rw [hF_eq zc hzc, hβzc]; simp
  have hcosh : Real.cosh (cayleyKleinDist (hmaps hzc) (hmaps hw)) =
      Real.cosh (TauCeti.hyperbolicDist zc w) := by
    rw [cosh_cayleyKleinDist, ← hβ_iso zc hzc w hw, hβzc, TauCeti.hyperbolicDist_comm,
      TauCeti.cosh_hyperbolicDist_zero_right (mem_ball_zero_iff.mp (hβ_bij.1 hw)),
      show 1 - ⟪F zc, F w⟫_ℝ = R ^ 2 by
        rw [hFzc, hF_eq w hw]
        simp only [inner_add_right, real_inner_smul_right, hp₁, hp₂, real_inner_self_eq_norm_sq]
        linarith only [hR_sq],
      show 1 - ‖F w‖ ^ 2 = R ^ 2 * (1 - ‖β w‖ ^ 2) by
        rw [hF_eq w hw, norm_sq_ortho3 he₁ he₂ he₁₂ hp₁ hp₂]
        nlinarith only [hR_sq, complex_re_sq_add_im_sq (β w)], hFzc, ← hR_sq,
      show R ^ 2 * (R ^ 2 * (1 - ‖β w‖ ^ 2)) = (R ^ 2) ^ 2 * (1 - ‖β w‖ ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp [hR_pos.ne', (Real.sqrt_pos.mpr (one_sub_norm_sq_pos (hβ_bij.1 hw))).ne']
  rw [← Real.arcosh_cosh (cayleyKleinDist_nonneg (hmaps hzc) (hmaps hw)), hcosh,
    Real.arcosh_cosh (TauCeti.hyperbolicDist_nonneg zc w)]

/-- **Witness and counterexample at `n = 3`**: the flat equatorial conformal minimal disk
`F(z) = (Re z, Im z, 0) : 𝔻 → B³` attains equality `cayleyKleinDist (F 0) (F (1/2)) =
hyperbolicDist 0 (1/2)` at a pair of distinct points, yet strictly contracts the distance between
`1/2` and `I/2` (`arcosh(4/3) < arcosh(√17 / 3)`). This witnesses joint intended-domain
non-vacuity at `n = 3` and refutes the final all-pairs equality clause of Theorem
`th:distance-decreasing` (`main.tex:687`). -/
theorem flatDisk_dist_eq_and_strict_lt :
    ∃ (F : ℂ → EuclideanSpace ℝ (Fin 3)) (_ : IsConformalMinimalImmersion F)
      (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1)),
      (∃ z₀ w₀, ∃ (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hw₀ : w₀ ∈ ball (0 : ℂ) 1),
        z₀ ≠ w₀ ∧ cayleyKleinDist (hmaps hz₀) (hmaps hw₀) = TauCeti.hyperbolicDist z₀ w₀) ∧
      (∃ z₁ w₁, ∃ (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hw₁ : w₁ ∈ ball (0 : ℂ) 1),
        cayleyKleinDist (hmaps hz₁) (hmaps hw₁) < TauCeti.hyperbolicDist z₁ w₁) := by
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  let L : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun z ↦ z.re • b 0 + z.im • b 1
      map_add' := fun _ _ ↦ by simp [add_smul]; abel
      map_smul' := fun _ _ ↦ by simp [smul_add, smul_smul]
      norm_map' := fun z ↦ by
        change ‖z.re • b 0 + z.im • b 1‖ = ‖z‖
        have hsq : ‖z.re • b 0 + z.im • b 1‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [norm_sq_ortho2 (b.orthonormal.1 0) (b.orthonormal.1 1)
            (b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)), complex_re_sq_add_im_sq]
        nlinarith only [hsq, norm_nonneg (z.re • b 0 + z.im • b 1), norm_nonneg z] }
  have hF : IsConformalMinimalImmersion L := isConformalMinimalImmersion_iff.mpr
    ⟨fun _ _ ↦ (harmonicAt_smul_const analyticAt_id.harmonicAt_re (b 0)).add
        (harmonicAt_smul_const analyticAt_id.harmonicAt_im (b 1)),
      fun _ _ ↦ ⟨L.toContinuousLinearMap, L.toContinuousLinearMap.hasFDerivAt, L.isConformalMap⟩⟩
  have hmaps : MapsTo L (ball (0 : ℂ) 1) (ball 0 1) :=
    fun z hz ↦ by simpa [mem_ball_zero_iff, L.norm_map] using hz
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := real_mem_ball (by norm_num) (by norm_num)
  refine ⟨L, hF, hmaps, ⟨0, ((1 / 2 : ℝ) : ℂ), h0, hhalf, by norm_num, ?_⟩, ?_⟩
  · have hck_eq : cayleyKleinDist (hmaps h0) (hmaps hhalf) =
        cayleyKleinDist (hmaps hhalf) (by simp : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 1) := by
      rw [cayleyKleinDist_comm, cayleyKleinDist_eq_arcosh, cayleyKleinDist_eq_arcosh, map_zero]
    rw [hck_eq, cayleyKleinDist_zero_right, L.norm_map, TauCeti.hyperbolicDist_comm,
      TauCeti.hyperbolicDist_zero_right]
  · have hw1 : ((1 / 2 : ℝ) : ℂ) * I ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_I]; norm_num
    refine ⟨((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ) * I, hhalf, hw1, ?_⟩
    have hsqrt916 : Real.sqrt ((1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ) ^ 2)) = 3 / 4 := by
      rw [show (1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ) ^ 2) = (3 / 4) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hcosh_ck : Real.cosh (cayleyKleinDist (hmaps hhalf) (hmaps hw1)) = 4 / 3 := by
      rw [cosh_cayleyKleinDist, L.norm_map, L.norm_map,
        show ⟪L ((1 / 2 : ℝ) : ℂ), L (((1 / 2 : ℝ) : ℂ) * I)⟫_ℝ = 0 by
          simp [L, real_inner_smul_left, real_inner_smul_right,
            b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)],
        norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_one, hsqrt916]
      norm_num
    have hcosh_p : Real.cosh (TauCeti.hyperbolicDist ((1 / 2 : ℝ) : ℂ) (((1 / 2 : ℝ) : ℂ) * I)) =
        Real.sqrt 17 / 3 := by
      rw [TauCeti.cosh_hyperbolicDist (mem_ball_zero_iff.mp hhalf) (mem_ball_zero_iff.mp hw1),
        show ‖(1 : ℂ) - conj (((1 / 2 : ℝ) : ℂ) * I) * ((1 / 2 : ℝ) : ℂ)‖ = Real.sqrt 17 / 4 by
          have hsq : ‖(1 : ℂ) - conj (((1 / 2 : ℝ) : ℂ) * I) * ((1 / 2 : ℝ) : ℂ)‖ ^ 2 = 17 / 16 :=
            by rw [← complex_re_sq_add_im_sq]; simp [Complex.conj_I]; norm_num
          nlinarith only [hsq, show (Real.sqrt 17 / 4) ^ 2 = 17 / 16 by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
            norm_nonneg ((1 : ℂ) - conj (((1 / 2 : ℝ) : ℂ) * I) * ((1 / 2 : ℝ) : ℂ)),
            Real.sqrt_nonneg 17],
        norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_one, hsqrt916]
      ring
    rw [← Real.arcosh_cosh (cayleyKleinDist_nonneg (hmaps hhalf) (hmaps hw1)),
      ← Real.arcosh_cosh (TauCeti.hyperbolicDist_nonneg ((1 / 2 : ℝ) : ℂ) (((1 / 2 : ℝ) : ℂ) * I)),
      Real.arcosh_lt_arcosh (Real.cosh_pos _) (Real.cosh_pos _), hcosh_ck, hcosh_p]
    linarith only [show (4 : ℝ) < Real.sqrt 17 by rw [Real.lt_sqrt (by norm_num)]; norm_num]

/-- **Lemma `lem:minimal-growth` (`main.tex:696-738`)**: every conformal minimal immersion
`F : 𝔻 → B^n` satisfies `‖F z‖ ≤ (‖z‖ + ‖F 0‖) / (1 + ‖z‖ * ‖F 0‖)` for all `z ∈ 𝔻`. -/
theorem conformalMinimal_norm_le {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖F z‖ ≤ (‖z‖ + ‖F 0‖) / (1 + ‖z‖ * ‖F 0‖) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  set a := ‖F 0‖; set ρ := ‖z‖; set R := ‖F z‖
  have ha0 := norm_nonneg (F 0); have hρ0 := norm_nonneg z; have hR0 := norm_nonneg (F z)
  have ha1 : a < 1 := mem_ball_zero_iff.mp (hmaps h0)
  have hρ1 : ρ < 1 := mem_ball_zero_iff.mp hz; have hR1 : R < 1 := mem_ball_zero_iff.mp (hmaps hz)
  have hcosh_le : Real.cosh (cayleyKleinDist (hmaps hz) (hmaps h0)) ≤
      Real.cosh (TauCeti.hyperbolicDist z 0) := by
    have hdist := conformalMinimal_cayleyKleinDist_le_poincareDist hF hmaps hz h0
    rw [← Real.arcosh_cosh (cayleyKleinDist_nonneg (hmaps hz) (hmaps h0)),
      ← Real.arcosh_cosh (TauCeti.hyperbolicDist_nonneg z 0),
      Real.arcosh_le_arcosh (Real.cosh_pos _) (Real.cosh_pos _)] at hdist
    exact hdist
  rw [cosh_cayleyKleinDist, TauCeti.cosh_hyperbolicDist_zero_right hρ1] at hcosh_le
  have hden_pos := Real.sqrt_pos.mpr
    (mul_pos (one_sub_norm_sq_pos (hmaps hz)) (one_sub_norm_sq_pos (hmaps h0)))
  have hρ_pos := Real.sqrt_pos.mpr (one_sub_norm_sq_pos hz)
  have hstep : (1 - a * R) / Real.sqrt ((1 - R ^ 2) * (1 - a ^ 2)) ≤ 1 / Real.sqrt (1 - ρ ^ 2) :=
    (div_le_div_of_nonneg_right (by linarith only [real_inner_le_norm (F z) (F 0)])
      hden_pos.le).trans hcosh_le
  rw [div_le_div_iff₀ hden_pos hρ_pos, one_mul] at hstep
  have hfac : ((1 + a * ρ) * R - (a + ρ)) * ((1 - a * ρ) * R - (a - ρ)) ≤ 0 := by
    have hsq : (1 - a * R) ^ 2 * (1 - ρ ^ 2) ≤ (1 - R ^ 2) * (1 - a ^ 2) := by
      nlinarith only [mul_self_le_mul_self (mul_nonneg (by nlinarith only [ha0, ha1, hR0, hR1])
        hρ_pos.le) hstep, Real.sq_sqrt (one_sub_norm_sq_pos hz).le,
        Real.sq_sqrt (mul_pos (one_sub_norm_sq_pos (hmaps hz)) (one_sub_norm_sq_pos (hmaps h0))).le]
    linarith only [hsq, show ((1 + a * ρ) * R - (a + ρ)) * ((1 - a * ρ) * R - (a - ρ)) =
      (1 - a * R) ^ 2 * (1 - ρ ^ 2) - (1 - R ^ 2) * (1 - a ^ 2) by ring]
  by_contra hgt; push Not at hgt
  have h1 : 0 < (1 + a * ρ) * R - (a + ρ) := by
    nlinarith only [(div_lt_iff₀ (by positivity : 0 < 1 + ρ * a)).mp hgt]
  have h2 : 0 < (1 - a * ρ) * R - (a - ρ) := by
    nlinarith only [h1, show 0 < 1 - a * ρ by nlinarith only [ha0, ha1, hρ0, hρ1],
      show (a + ρ) * (1 - a * ρ) - (a - ρ) * (1 + a * ρ) = 2 * ρ * (1 - a ^ 2) by ring,
      mul_nonneg (mul_nonneg zero_le_two hρ0) (one_sub_norm_sq_pos (hmaps h0)).le,
      show 0 < 1 + a * ρ by positivity]
  nlinarith only [hfac, mul_pos h1 h2]

/-- **Centered Euclidean Schwarz lemma (`main.tex:703`, special case of `lem:minimal-growth`)**:
a centered conformal minimal immersion `F : 𝔻 → B^n` with `F 0 = 0` satisfies `‖F z‖ ≤ ‖z‖`. -/
theorem conformalMinimal_norm_le_of_map_zero {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    (hF0 : F 0 = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖F z‖ ≤ ‖z‖ := by
  simpa [hF0] using conformalMinimal_norm_le hF hmaps hz

end Papers.arxiv_2509_09471
