module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg I. Morozov, "Nonlocal conservation
   laws for the two-dimensional Euler equation in vorticity form", arXiv:2507.22578v1,
   https://arxiv.org/abs/2507.22578, DOI: https://doi.org/10.1016/j.geomphys.2025.105722.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22578.SpacetimeCalculus

/-!
# Canonical Conservation Law, Nonlocal Cosymmetry, and Covering Compatibility

This module formalizes the canonical conservation law, the nonlocal cosymmetry induced by the
three-parameter differential covering, and the Frobenius integrability compatibility of the
differential covering for the complex-rotated two-dimensional Euler vorticity equation:

* Horizontal flux components `canonicalK₁`, `canonicalK₂` and the canonical conservation 2-form
  `canonicalCL`, together with the off-shell Green/Noether exterior derivative identity
  `canonicalCL_extDeriv` and on-shell closure `canonicalCL_extDeriv_eq_zero_of_isWhitneySum` on the
  Whitney sum of the tangent and cotangent coverings.
* The nonlocal cosymmetry `nonlocalCosym`, the off-shell formal-adjoint operator identity
  `adjMainOp_nonlocalCosym`, on-shell cotangent covering membership
  `isCotangentCoveringSolutionOn_nonlocalCosym`, and the resulting nonlocal conservation law
  exterior derivative identity `canonicalCL_nonlocalCosym_extDeriv` and closure theorem
  `canonicalCL_nonlocalCosym_closed`.
* The off-shell Frobenius compatibility identity `covering_frobenius_compat` expressing the cross
  compatibility of the covering system residuals in terms of the rotated Euler equation operator.

## Main declarations

* `Papers.arxiv_2507_22578.EulerVorticity.canonicalK₁`,
  `Papers.arxiv_2507_22578.EulerVorticity.canonicalK₂`,
  `Papers.arxiv_2507_22578.EulerVorticity.canonicalCL`
* `Papers.arxiv_2507_22578.EulerVorticity.canonicalCL_extDeriv`,
  `Papers.arxiv_2507_22578.EulerVorticity.canonicalCL_extDeriv_eq_zero_of_isWhitneySum`
* `Papers.arxiv_2507_22578.EulerVorticity.nonlocalCosym`,
  `Papers.arxiv_2507_22578.EulerVorticity.adjMainOp_nonlocalCosym`,
  `Papers.arxiv_2507_22578.EulerVorticity.isCotangentCoveringSolutionOn_nonlocalCosym`
* `Papers.arxiv_2507_22578.EulerVorticity.canonicalCL_nonlocalCosym_extDeriv`,
  `Papers.arxiv_2507_22578.EulerVorticity.canonicalCL_nonlocalCosym_closed`
* `Papers.arxiv_2507_22578.EulerVorticity.eulerScale_jacobi`,
  `Papers.arxiv_2507_22578.EulerVorticity.covering_frobenius_compat`

## Source correspondence

* `\eqref{ncl_definition}` and Proposition 1 (`\eqref{CCL}`): `canonicalK₁`, `canonicalK₂`,
  `canonicalCL`, `canonicalCL_extDeriv`, `canonicalCL_extDeriv_eq_zero_of_isWhitneySum`.
* Proposition 2 (`p₀ = s - \lambda t x y - (\mu + 2 \varepsilon) t u`): `nonlocalCosym`,
  `adjMainOp_nonlocalCosym`, `isCotangentCoveringSolutionOn_nonlocalCosym`,
  `canonicalCL_nonlocalCosym_extDeriv`, `canonicalCL_nonlocalCosym_closed`.
* Compatibility of `\eqref{s_covering}` over `\eqref{main_eq}`: `covering_frobenius_compat`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_22578

namespace EulerVorticity

open ContinuousAlternatingMap Filter Set
open scoped ContDiff Topology

/-! ### Internal Calculus Helpers -/

private lemma dt_eq_pderiv (f : Spacetime → ℝ) : dt f = pderiv 0 f := rfl

private lemma dx_eq_pderiv (f : Spacetime → ℝ) : dx f = pderiv 1 f := rfl

private lemma dy_eq_pderiv (f : Spacetime → ℝ) : dy f = pderiv 2 f := rfl

private lemma contDiffAt_coord {n : ℕ∞ω} (i : Fin 3) (z : Spacetime) :
    ContDiffAt ℝ n (fun w : Spacetime ↦ w i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt

private lemma contDiffOn_coord {n : ℕ∞ω} (i : Fin 3) (U : Set Spacetime) :
    ContDiffOn ℝ n (fun w : Spacetime ↦ w i) U :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffOn

private lemma differentiableAt_coord (i : Fin 3) (z : Spacetime) :
    DifferentiableAt ℝ (fun w : Spacetime ↦ w i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt

private lemma diffAt_pderiv {n : ℕ∞ω} {f : Spacetime → ℝ} {z : Spacetime} (i : Fin 3)
    (hf : ContDiffAt ℝ n f z) (hn : 2 ≤ n) : DifferentiableAt ℝ (pderiv i f) z :=
  (contDiffAt_pderiv hf (m := 1)
    (by simpa [one_add_one_eq_two] using hn)).differentiableAt one_ne_zero

private lemma diffAt_dxy {n : ℕ∞ω} {f : Spacetime → ℝ} {z : Spacetime}
    (hf : ContDiffAt ℝ n f z) (hn : 3 ≤ n) : DifferentiableAt ℝ (dxy f) z :=
  (contDiffAt_dxy hf (m := 1)
    (by simpa [show (1 : ℕ∞ω) + 2 = 3 by norm_num] using hn)).differentiableAt one_ne_zero

private lemma dxy_congr_of_eventuallyEq {f g : Spacetime → ℝ} {z : Spacetime}
    (h : f =ᶠ[𝓝 z] g) : dxy f z = dxy g z := by
  have hy : dy f =ᶠ[𝓝 z] dy g := by
    filter_upwards [h.eventuallyEq_nhds] with w hw using pderiv_congr_of_eventuallyEq hw
  rw [dxy_def, dxy_def]
  exact pderiv_congr_of_eventuallyEq hy

private lemma dxy_zero_apply (z : Spacetime) : dxy (0 : Spacetime → ℝ) z = 0 := by
  have hy0 : dy (0 : Spacetime → ℝ) = (0 : Spacetime → ℝ) := by
    ext w; rw [dy_eq_pderiv, pderiv_zero]; rfl
  rw [dxy_def, hy0, dx_eq_pderiv, pderiv_zero]

/-! ### 1. Canonical Conservation Law -/

/-- First horizontal flux component `K₁` of the canonical conservation law for the rotated Euler
vorticity equation. -/
def canonicalK₁ (u q p : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  dy u z * (q z * dxy p z + dxy q z * p z) - dxy (dy u) z * q z * p z -
    (1 / 2 : ℝ) * dy (fun w ↦ dt q w * p w) z - dy q z * (dt p z - dx u z * dy p z) +
    dy (dy u) z * q z * dx p z

theorem canonicalK₁_def (u q p : Spacetime → ℝ) (z : Spacetime) :
    canonicalK₁ u q p z =
      dy u z * (q z * dxy p z + dxy q z * p z) - dxy (dy u) z * q z * p z -
        (1 / 2 : ℝ) * dy (fun w ↦ dt q w * p w) z - dy q z * (dt p z - dx u z * dy p z) +
        dy (dy u) z * q z * dx p z := rfl

/-- Second horizontal flux component `K₂` of the canonical conservation law for the rotated Euler
vorticity equation. -/
def canonicalK₂ (u q p : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  -dx u z * (q z * dxy p z + dxy q z * p z) + dxy (dx u) z * q z * p z +
    (1 / 2 : ℝ) * dx (fun w ↦ dt q w * p w) z + q z * (dx (dt p) z - dx (dx u) z * dy p z) -
    dy u z * dx q z * dx p z

theorem canonicalK₂_def (u q p : Spacetime → ℝ) (z : Spacetime) :
    canonicalK₂ u q p z =
      -dx u z * (q z * dxy p z + dxy q z * p z) + dxy (dx u) z * q z * p z +
        (1 / 2 : ℝ) * dx (fun w ↦ dt q w * p w) z + q z * (dx (dt p) z - dx (dx u) z * dy p z) -
        dy u z * dx q z * dx p z := rfl

/-- The canonical conservation 2-form `\Omega_{q,p} = \mathcal{D}(q) p dx \wedge dy +
K_1 dy \wedge dt + K_2 dt \wedge dx` of the rotated Euler vorticity equation. -/
def canonicalCL (u q p : Spacetime → ℝ) : Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  twoForm (fun z ↦ dxy q z * p z) (canonicalK₁ u q p) (canonicalK₂ u q p)

theorem canonicalCL_def (u q p : Spacetime → ℝ) :
    canonicalCL u q p =
      twoForm (fun z ↦ dxy q z * p z) (canonicalK₁ u q p) (canonicalK₂ u q p) := rfl

@[simp]
theorem canonicalCL_apply_e12 (u q p : Spacetime → ℝ) (z : Spacetime) :
    canonicalCL u q p z ![basisVec 1, basisVec 2] = dxy q z * p z := by
  simp [canonicalCL_def]

@[simp]
theorem canonicalCL_apply_e02 (u q p : Spacetime → ℝ) (z : Spacetime) :
    canonicalCL u q p z ![basisVec 0, basisVec 2] = -canonicalK₁ u q p z := by
  simp [canonicalCL_def]

@[simp]
theorem canonicalCL_apply_e01 (u q p : Spacetime → ℝ) (z : Spacetime) :
    canonicalCL u q p z ![basisVec 0, basisVec 1] = canonicalK₂ u q p z := by
  simp [canonicalCL_def]

/-- `C¹` regularity of `canonicalK₁` at a point from `C⁴` regularity in `u` and `C³` regularity in
`q` and `p`. -/
theorem contDiffAt_canonicalK₁ {u q p : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 4 u z) (hq : ContDiffAt ℝ 3 q z) (hp : ContDiffAt ℝ 3 p z) :
    ContDiffAt ℝ 1 (canonicalK₁ u q p) z := by
  have hq1 : ContDiffAt ℝ 1 q z := hq.of_le (by norm_num)
  have hp1 : ContDiffAt ℝ 1 p z := hp.of_le (by norm_num)
  have ht1 : ContDiffAt ℝ 1 (fun w ↦ dy u w * (q w * dxy p w + dxy q w * p w)) z :=
    (contDiffAt_pderiv hu (by norm_num)).mul
      ((hq1.mul (contDiffAt_dxy hp (by norm_num))).add ((contDiffAt_dxy hq (by norm_num)).mul hp1))
  have ht2 : ContDiffAt ℝ 1 (fun w ↦ dxy (dy u) w * q w * p w) z :=
    ((contDiffAt_dxy (contDiffAt_pderiv hu (m := 3) (by norm_num)) (by norm_num)).mul hq1).mul hp1
  have ht3 : ContDiffAt ℝ 1 (fun w ↦ (1 / 2 : ℝ) * dy (fun v ↦ dt q v * p v) w) z :=
    contDiffAt_const.mul
      (contDiffAt_pderiv ((contDiffAt_pderiv hq (m := 2) (by norm_num)).mul
        (hp.of_le (by norm_num))) (by norm_num))
  have ht4 : ContDiffAt ℝ 1 (fun w ↦ dy q w * (dt p w - dx u w * dy p w)) z :=
    (contDiffAt_pderiv hq (by norm_num)).mul
      ((contDiffAt_pderiv hp (by norm_num)).sub
        ((contDiffAt_pderiv hu (by norm_num)).mul (contDiffAt_pderiv hp (by norm_num))))
  have ht5 : ContDiffAt ℝ 1 (fun w ↦ dy (dy u) w * q w * dx p w) z :=
    ((contDiffAt_pderiv (contDiffAt_pderiv hu (m := 2) (by norm_num)) (by norm_num)).mul hq1).mul
      (contDiffAt_pderiv hp (by norm_num))
  exact (((ht1.sub ht2).sub ht3).sub ht4).add ht5

/-- `C¹` regularity of `canonicalK₂` at a point from `C⁴` regularity in `u` and `C³` regularity in
`q` and `p`. -/
theorem contDiffAt_canonicalK₂ {u q p : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 4 u z) (hq : ContDiffAt ℝ 3 q z) (hp : ContDiffAt ℝ 3 p z) :
    ContDiffAt ℝ 1 (canonicalK₂ u q p) z := by
  have hq1 : ContDiffAt ℝ 1 q z := hq.of_le (by norm_num)
  have hp1 : ContDiffAt ℝ 1 p z := hp.of_le (by norm_num)
  have ht1 : ContDiffAt ℝ 1 (fun w ↦ -dx u w * (q w * dxy p w + dxy q w * p w)) z :=
    (contDiffAt_pderiv hu (by norm_num)).neg.mul
      ((hq1.mul (contDiffAt_dxy hp (by norm_num))).add ((contDiffAt_dxy hq (by norm_num)).mul hp1))
  have ht2 : ContDiffAt ℝ 1 (fun w ↦ dxy (dx u) w * q w * p w) z :=
    ((contDiffAt_dxy (contDiffAt_pderiv hu (m := 3) (by norm_num)) (by norm_num)).mul hq1).mul hp1
  have ht3 : ContDiffAt ℝ 1 (fun w ↦ (1 / 2 : ℝ) * dx (fun v ↦ dt q v * p v) w) z :=
    contDiffAt_const.mul
      (contDiffAt_pderiv ((contDiffAt_pderiv hq (m := 2) (by norm_num)).mul
        (hp.of_le (by norm_num))) (by norm_num))
  have ht4 : ContDiffAt ℝ 1 (fun w ↦ q w * (dx (dt p) w - dx (dx u) w * dy p w)) z :=
    hq1.mul ((contDiffAt_pderiv (contDiffAt_pderiv hp (m := 2) (by norm_num)) (by norm_num)).sub
      ((contDiffAt_pderiv (contDiffAt_pderiv hu (m := 2) (by norm_num)) (by norm_num)).mul
        (contDiffAt_pderiv hp (by norm_num))))
  have ht5 : ContDiffAt ℝ 1 (fun w ↦ dy u w * dx q w * dx p w) z :=
    ((contDiffAt_pderiv hu (by norm_num)).mul (contDiffAt_pderiv hq (by norm_num))).mul
      (contDiffAt_pderiv hp (by norm_num))
  exact (((ht1.add ht2).add ht3).add ht4).sub ht5

/-- `C¹` regularity of `canonicalK₁` on an open set `U` from `C⁴` regularity in `u` and `C³`
regularity in `q` and `p`. -/
theorem contDiffOn_canonicalK₁ {u q p : Spacetime → ℝ} {U : Set Spacetime}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 4 u U) (hq : ContDiffOn ℝ 3 q U)
    (hp : ContDiffOn ℝ 3 p U) :
    ContDiffOn ℝ 1 (canonicalK₁ u q p) U :=
  fun _ hw ↦
    (contDiffAt_canonicalK₁ (hu.contDiffAt (hU.mem_nhds hw))
      (hq.contDiffAt (hU.mem_nhds hw)) (hp.contDiffAt (hU.mem_nhds hw))).contDiffWithinAt

/-- `C¹` regularity of `canonicalK₂` on an open set `U` from `C⁴` regularity in `u` and `C³`
regularity in `q` and `p`. -/
theorem contDiffOn_canonicalK₂ {u q p : Spacetime → ℝ} {U : Set Spacetime}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 4 u U) (hq : ContDiffOn ℝ 3 q U)
    (hp : ContDiffOn ℝ 3 p U) :
    ContDiffOn ℝ 1 (canonicalK₂ u q p) U :=
  fun _ hw ↦
    (contDiffAt_canonicalK₂ (hu.contDiffAt (hU.mem_nhds hw))
      (hq.contDiffAt (hU.mem_nhds hw)) (hp.contDiffAt (hU.mem_nhds hw))).contDiffWithinAt

private lemma adjMainOp_expand {u p : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 3 u z) (hp : ContDiffAt ℝ 3 p z) :
    adjMainOp u p z =
      -dxy (dt p) z + dx u z * dy (dxy p) z - dy u z * dx (dxy p) z +
        dx (dx u) z * dy (dy p) z - dy (dy u) z * dx (dx p) z := by
  have hp_dt : ContDiffAt ℝ 2 (dt p) z := contDiffAt_pderiv hp (by norm_num)
  have hup : ContDiffAt ℝ 2 (jacobi u p) z := contDiffAt_jacobi hu hp (by norm_num)
  have h_dy_up : dy (jacobi u p) =ᶠ[𝓝 z]
      fun w ↦ dxy u w * dy p w + dx u w * dy (dy p) w -
        dy (dy u) w * dx p w - dy u w * dxy p w := by
    filter_upwards [hu.eventually (by simp), hp.eventually (by simp)] with w huw hpw
    have huw2 : ContDiffAt ℝ 2 u w := huw.of_le (by norm_num)
    have hpw2 : ContDiffAt ℝ 2 p w := hpw.of_le (by norm_num)
    rw [show jacobi u p = fun v ↦ dx u v * dy p v - dy u v * dx p v from funext (jacobi_def u p),
      dy_eq_pderiv, pderiv_sub ((diffAt_pderiv 1 huw2 le_rfl).fun_mul
        (diffAt_pderiv 2 hpw2 le_rfl)) ((diffAt_pderiv 2 huw2 le_rfl).fun_mul
        (diffAt_pderiv 1 hpw2 le_rfl)),
      pderiv_mul (diffAt_pderiv 1 huw2 le_rfl) (diffAt_pderiv 2 hpw2 le_rfl),
      pderiv_mul (diffAt_pderiv 2 huw2 le_rfl) (diffAt_pderiv 1 hpw2 le_rfl)]
    simp only [← dx_eq_pderiv, ← dy_eq_pderiv]
    rw [(dxy_eq_dy_dx huw2).symm, (dxy_eq_dy_dx hpw2).symm]
    simp only [dy_eq_pderiv]; ring
  have hdu1 := diffAt_dxy hu le_rfl; have hdp1 := diffAt_dxy hp le_rfl
  have hux1 := diffAt_pderiv 1 hu (by norm_num); have huy1 := diffAt_pderiv 2 hu (by norm_num)
  have huyy1 := diffAt_pderiv 2 (contDiffAt_pderiv hu (i := 2) (m := 2) (by norm_num)) le_rfl
  have hpx1 := diffAt_pderiv 1 hp (by norm_num); have hpy1 := diffAt_pderiv 2 hp (by norm_num)
  have hpyy1 := diffAt_pderiv 2 (contDiffAt_pderiv hp (i := 2) (m := 2) (by norm_num)) le_rfl
  have hdxy_up : dxy (jacobi u p) z =
      dx (dxy u) z * dy p z + dxy u z * dxy p z + dx (dx u) z * dy (dy p) z +
        dx u z * dy (dxy p) z - dy (dxy u) z * dx p z - dy (dy u) z * dx (dx p) z -
        dxy u z * dxy p z - dy u z * dx (dxy p) z := by
    rw [dxy_def, dx_eq_pderiv, pderiv_congr_of_eventuallyEq h_dy_up,
      pderiv_sub (((hdu1.fun_mul hpy1).fun_add (hux1.fun_mul hpyy1)).fun_sub
        (huyy1.fun_mul hpx1)) (huy1.fun_mul hdp1),
      pderiv_sub ((hdu1.fun_mul hpy1).fun_add (hux1.fun_mul hpyy1)) (huyy1.fun_mul hpx1),
      pderiv_add (hdu1.fun_mul hpy1) (hux1.fun_mul hpyy1),
      pderiv_mul hdu1 hpy1, pderiv_mul hux1 hpyy1, pderiv_mul huyy1 hpx1, pderiv_mul huy1 hdp1]
    have h_pyy : pderiv 1 (dy (dy p)) z = dy (dxy p) z := by
      rw [← dx_eq_pderiv, ← dxy_def]; exact (dy_dxy_eq_dxy_dy hp).symm
    have h_uyy : pderiv 1 (dy (dy u)) z = dy (dxy u) z := by
      rw [← dx_eq_pderiv, ← dxy_def]; exact (dy_dxy_eq_dxy_dy hu).symm
    rw [h_pyy, h_uyy]; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; ring
  rw [adjMainOp_def, dxy_sub hp_dt hup, hdxy_up, jacobi_def]; ring

private lemma dx_canonicalK₁_expand {u q p : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 4 u z) (hq : ContDiffAt ℝ 3 q z) (hp : ContDiffAt ℝ 3 p z) :
    dx (canonicalK₁ u q p) z =
      dxy u z * (q z * dxy p z + dxy q z * p z) +
        dy u z * (dx q z * dxy p z + q z * dx (dxy p) z + dx (dxy q) z * p z + dxy q z * dx p z) -
        (dxy (dxy u) z * q z * p z + dy (dxy u) z * dx q z * p z +
          dy (dxy u) z * q z * dx p z) -
        (1 / 2 : ℝ) * (dxy (dt q) z * p z + dy (dt q) z * dx p z +
          dx (dt q) z * dy p z + dt q z * dxy p z) -
        (dxy q z * (dt p z - dx u z * dy p z) +
          dy q z * (dx (dt p) z - dx (dx u) z * dy p z - dx u z * dxy p z)) +
        (dy (dxy u) z * q z * dx p z + dy (dy u) z * dx q z * dx p z +
          dy (dy u) z * q z * dx (dx p) z) := by
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hq0 := hq.differentiableAt (by norm_num); have hp0 := hp.differentiableAt (by norm_num)
  have hqy := diffAt_pderiv 2 hq (by norm_num); have hqt := diffAt_pderiv 0 hq (by norm_num)
  have hqdxy := diffAt_dxy hq le_rfl
  have hqdt_y := diffAt_pderiv 2 (contDiffAt_pderiv hq (i := 0) (m := 2) (by norm_num)) le_rfl
  have hpx := diffAt_pderiv 1 hp (by norm_num); have hpy := diffAt_pderiv 2 hp (by norm_num)
  have hpt := diffAt_pderiv 0 hp (by norm_num); have hpdxy := diffAt_dxy hp le_rfl
  have hux := diffAt_pderiv 1 hu (by norm_num); have huy := diffAt_pderiv 2 hu (by norm_num)
  have huyy := diffAt_pderiv 2 (contDiffAt_pderiv hu (i := 2) (m := 2) (by norm_num)) le_rfl
  have hudxyy := diffAt_dxy (contDiffAt_pderiv hu (i := 2) (m := 3) (by norm_num)) le_rfl
  have h_dy_qtp : dy (fun w ↦ dt q w * p w) =ᶠ[𝓝 z]
      fun w ↦ dy (dt q) w * p w + dt q w * dy p w := by
    filter_upwards [hq.eventually (by simp), hp.eventually (by simp)] with w hqw hpw
    exact pderiv_mul (diffAt_pderiv 0 hqw (by norm_num)) (hpw.differentiableAt (by norm_num))
  have h_dx_qtp : dx (dy (fun w ↦ dt q w * p w)) z =
      dxy (dt q) z * p z + dy (dt q) z * dx p z + dx (dt q) z * dy p z + dt q z * dxy p z := by
    rw [dx_eq_pderiv, pderiv_congr_of_eventuallyEq h_dy_qtp,
      pderiv_add (hqdt_y.fun_mul hp0) (hqt.fun_mul hpy),
      pderiv_mul hqdt_y hp0, pderiv_mul hqt hpy]
    simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; ring
  have h_uxyy : dx (dxy (dy u)) z = dxy (dxy u) z := by
    have hev : dxy (dy u) =ᶠ[𝓝 z] dy (dxy u) := by
      filter_upwards [hu.eventually (by simp)] with w huw
      exact (dy_dxy_eq_dxy_dy (huw.of_le (by norm_num))).symm
    rw [dx_eq_pderiv, pderiv_congr_of_eventuallyEq hev, ← dx_eq_pderiv, ← dxy_def]
  have hd1 := huy.fun_mul ((hq0.fun_mul hpdxy).fun_add (hqdxy.fun_mul hp0))
  have hd2 := (hudxyy.fun_mul hq0).fun_mul hp0
  have hd_qtp := diffAt_pderiv 2
    ((contDiffAt_pderiv hq (i := 0) (m := 2) (by norm_num)).mul (hp.of_le (by norm_num))) le_rfl
  have hd3 := (differentiableAt_const (1 / 2 : ℝ)).fun_mul hd_qtp
  have hd4 := hqy.fun_mul (hpt.fun_sub (hux.fun_mul hpy))
  have hd5 := (huyy.fun_mul hq0).fun_mul hpx
  rw [show canonicalK₁ u q p = _ from funext (canonicalK₁_def u q p), dx_eq_pderiv,
    pderiv_add (((hd1.fun_sub hd2).fun_sub hd3).fun_sub hd4) hd5,
    pderiv_sub ((hd1.fun_sub hd2).fun_sub hd3) hd4, pderiv_sub (hd1.fun_sub hd2) hd3,
    pderiv_sub hd1 hd2, pderiv_mul huy ((hq0.fun_mul hpdxy).fun_add (hqdxy.fun_mul hp0)),
    pderiv_add (hq0.fun_mul hpdxy) (hqdxy.fun_mul hp0), pderiv_mul hq0 hpdxy, pderiv_mul hqdxy hp0,
    pderiv_mul (hudxyy.fun_mul hq0) hp0, pderiv_mul hudxyy hq0, pderiv_const_mul (1 / 2 : ℝ) hd_qtp,
    pderiv_mul hqy (hpt.fun_sub (hux.fun_mul hpy)), pderiv_sub hpt (hux.fun_mul hpy),
    pderiv_mul hux hpy, pderiv_mul (huyy.fun_mul hq0) hpx, pderiv_mul huyy hq0]
  simp only [← dx_eq_pderiv]
  have h_dx_uyy : dx (dy (dy u)) z = dy (dxy u) z := by
    rw [← dxy_def]; exact (dy_dxy_eq_dxy_dy hu3).symm
  rw [h_dx_qtp, h_uxyy, h_dx_uyy, (dy_dxy_eq_dxy_dy hu3).symm]
  simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; ring

private lemma dy_canonicalK₂_expand {u q p : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 4 u z) (hq : ContDiffAt ℝ 3 q z) (hp : ContDiffAt ℝ 3 p z) :
    dy (canonicalK₂ u q p) z =
      -dxy u z * (q z * dxy p z + dxy q z * p z) -
        dx u z * (dy q z * dxy p z + q z * dy (dxy p) z + dy (dxy q) z * p z + dxy q z * dy p z) +
        (dxy (dxy u) z * q z * p z + dx (dxy u) z * dy q z * p z +
          dx (dxy u) z * q z * dy p z) +
        (1 / 2 : ℝ) * (dxy (dt q) z * p z + dx (dt q) z * dy p z +
          dy (dt q) z * dx p z + dt q z * dxy p z) +
        (dy q z * (dx (dt p) z - dx (dx u) z * dy p z) +
          q z * (dxy (dt p) z - dx (dxy u) z * dy p z - dx (dx u) z * dy (dy p) z)) -
        (dy (dy u) z * dx q z * dx p z + dy u z * dxy q z * dx p z +
          dy u z * dx q z * dxy p z) := by
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hq2 : ContDiffAt ℝ 2 q z := hq.of_le (by norm_num)
  have hp2 : ContDiffAt ℝ 2 p z := hp.of_le (by norm_num)
  have hq0 := hq.differentiableAt (by norm_num); have hp0 := hp.differentiableAt (by norm_num)
  have hqx := diffAt_pderiv 1 hq (by norm_num); have hqt := diffAt_pderiv 0 hq (by norm_num)
  have hqdxy := diffAt_dxy hq le_rfl
  have hqdt_x := diffAt_pderiv 1 (contDiffAt_pderiv hq (i := 0) (m := 2) (by norm_num)) le_rfl
  have hpx := diffAt_pderiv 1 hp (by norm_num); have hpy := diffAt_pderiv 2 hp (by norm_num)
  have hpdxy := diffAt_dxy hp le_rfl
  have hpdt_x := diffAt_pderiv 1 (contDiffAt_pderiv hp (i := 0) (m := 2) (by norm_num)) le_rfl
  have hux := diffAt_pderiv 1 hu (by norm_num); have huy := diffAt_pderiv 2 hu (by norm_num)
  have huxx := diffAt_pderiv 1 (contDiffAt_pderiv hu (i := 1) (m := 2) (by norm_num)) le_rfl
  have hudxyx := diffAt_dxy (contDiffAt_pderiv hu (i := 1) (m := 3) (by norm_num)) le_rfl
  have h_dx_qtp : dx (fun w ↦ dt q w * p w) =ᶠ[𝓝 z]
      fun w ↦ dx (dt q) w * p w + dt q w * dx p w := by
    filter_upwards [hq.eventually (by simp), hp.eventually (by simp)] with w hqw hpw
    exact pderiv_mul (diffAt_pderiv 0 hqw (by norm_num)) (hpw.differentiableAt (by norm_num))
  have h_dy_qtp : dy (dx (fun w ↦ dt q w * p w)) z =
      dxy (dt q) z * p z + dx (dt q) z * dy p z + dy (dt q) z * dx p z + dt q z * dxy p z := by
    rw [dy_eq_pderiv, pderiv_congr_of_eventuallyEq h_dx_qtp,
      pderiv_add (hqdt_x.fun_mul hp0) (hqt.fun_mul hpx),
      pderiv_mul hqdt_x hp0, pderiv_mul hqt hpx]
    simp only [← dy_eq_pderiv]
    rw [(dxy_eq_dy_dx (contDiffAt_pderiv hq (i := 0) (by norm_num))).symm, (dxy_eq_dy_dx hp2).symm]
    simp only [dt_eq_pderiv]; ring
  have h_uxxy : dy (dxy (dx u)) z = dxy (dxy u) z := by
    have hev : dxy (dx u) =ᶠ[𝓝 z] dx (dxy u) := by
      filter_upwards [hu.eventually (by simp)] with w huw
      exact (dx_dxy_eq_dxy_dx (huw.of_le (by norm_num))).symm
    rw [dy_eq_pderiv, pderiv_congr_of_eventuallyEq hev, ← dy_eq_pderiv]
    exact (dxy_eq_dy_dx (contDiffAt_dxy hu (by norm_num))).symm
  have h_dy_uxx : dy (dx (dx u)) z = dx (dxy u) z := by
    rw [dy_eq_pderiv, dx_eq_pderiv (dx u), pderiv_comm (contDiffAt_pderiv hu (by norm_num)) 2 1,
      ← dx_eq_pderiv, ← dy_eq_pderiv]
    have hev : dy (dx u) =ᶠ[𝓝 z] dxy u := by
      filter_upwards [hu.eventually (by simp)] with w huw
      exact (dxy_eq_dy_dx (huw.of_le (by norm_num))).symm
    rw [dx_eq_pderiv]; exact pderiv_congr_of_eventuallyEq hev
  have hd1 := hux.fun_neg.fun_mul ((hq0.fun_mul hpdxy).fun_add (hqdxy.fun_mul hp0))
  have hd2 := (hudxyx.fun_mul hq0).fun_mul hp0
  have hd_qtp := diffAt_pderiv 1
    ((contDiffAt_pderiv hq (i := 0) (m := 2) (by norm_num)).mul (hp.of_le (by norm_num))) le_rfl
  have hd3 := (differentiableAt_const (1 / 2 : ℝ)).fun_mul hd_qtp
  have hd4 := hq0.fun_mul (hpdt_x.fun_sub (huxx.fun_mul hpy))
  have hd5 := (huy.fun_mul hqx).fun_mul hpx
  rw [show canonicalK₂ u q p = _ from funext (canonicalK₂_def u q p), dy_eq_pderiv,
    pderiv_sub (((hd1.fun_add hd2).fun_add hd3).fun_add hd4) hd5,
    pderiv_add ((hd1.fun_add hd2).fun_add hd3) hd4, pderiv_add (hd1.fun_add hd2) hd3,
    pderiv_add hd1 hd2, pderiv_mul hux.fun_neg ((hq0.fun_mul hpdxy).fun_add (hqdxy.fun_mul hp0)),
    pderiv_neg, pderiv_add (hq0.fun_mul hpdxy) (hqdxy.fun_mul hp0),
    pderiv_mul hq0 hpdxy, pderiv_mul hqdxy hp0, pderiv_mul (hudxyx.fun_mul hq0) hp0,
    pderiv_mul hudxyx hq0, pderiv_const_mul (1 / 2 : ℝ) hd_qtp,
    pderiv_mul hq0 (hpdt_x.fun_sub (huxx.fun_mul hpy)), pderiv_sub hpdt_x (huxx.fun_mul hpy),
    pderiv_mul huxx hpy, pderiv_mul (huy.fun_mul hqx) hpx, pderiv_mul huy hqx]
  simp only [← dy_eq_pderiv]
  rw [h_dy_qtp, h_uxxy, h_dy_uxx, (dx_dxy_eq_dxy_dx hu3).symm, (dxy_eq_dy_dx hu2).symm,
    (dxy_eq_dy_dx hq2).symm, (dxy_eq_dy_dx hp2).symm,
    (dxy_eq_dy_dx (contDiffAt_pderiv hp (i := 0) (by norm_num))).symm]
  simp only [dt_eq_pderiv, dx_eq_pderiv, dy_eq_pderiv, dxy_def]; ring

/-- Off-shell exterior derivative formula for the canonical conservation 2-form `canonicalCL`:
`d_h(\Omega_{q,p}) = (\ell_F(q) p - q \ell^*_F(p)) dt \wedge dx \wedge dy`. -/
theorem canonicalCL_extDeriv {u q p : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 4 u z) (hq : ContDiffAt ℝ 3 q z) (hp : ContDiffAt ℝ 3 p z) :
    extDeriv (canonicalCL u q p) z = (linMainOp u q z * p z - q z * adjMainOp u p z) • dtdxdy := by
  have hqdxy := diffAt_dxy hq le_rfl
  have hp0 : DifferentiableAt ℝ p z := hp.differentiableAt (by norm_num)
  have hA : DifferentiableAt ℝ (fun w ↦ dxy q w * p w) z := hqdxy.fun_mul hp0
  have hK₁ : DifferentiableAt ℝ (canonicalK₁ u q p) z :=
    (contDiffAt_canonicalK₁ hu hq hp).differentiableAt one_ne_zero
  have hK₂ : DifferentiableAt ℝ (canonicalK₂ u q p) z :=
    (contDiffAt_canonicalK₂ hu hq hp).differentiableAt one_ne_zero
  rw [canonicalCL_def, extDeriv_twoForm hA hK₁ hK₂]
  congr 1
  have hdtA : dt (fun w ↦ dxy q w * p w) z = dxy (dt q) z * p z + dxy q z * dt p z := by
    rw [dt_eq_pderiv, pderiv_mul hqdxy hp0, ← dt_eq_pderiv, dt_dxy_eq_dxy_dt hq]
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  rw [hdtA, dx_canonicalK₁_expand hu hq hp, dy_canonicalK₂_expand hu hq hp,
    linMainOp_def, adjMainOp_expand hu3 hp, jacobi_def, jacobi_def]
  simp only [dt_eq_pderiv, dx_eq_pderiv, dy_eq_pderiv, dxy_def]
  ring

/-- On-shell closure of `canonicalCL` on any solution `(u, q, p)` to the Whitney sum of the tangent
and cotangent coverings on `U`. -/
theorem canonicalCL_extDeriv_eq_zero_of_isWhitneySum {U : Set Spacetime} {u q p : Spacetime → ℝ}
    (h : IsWhitneySumSolutionOn U u q p) :
    ∀ z ∈ U, extDeriv (canonicalCL u q p) z = 0 := by
  rw [isWhitneySumSolutionOn_iff, isMainEqSolutionOn_iff,
    isTangentCoveringSolutionOn_iff, isCotangentCoveringSolutionOn_iff] at h
  rcases h with ⟨⟨hU, hu, _⟩, ⟨_, _, hq, hlin⟩, ⟨_, _, hp, hadj⟩⟩
  intro z hz
  have hu4 : ContDiffAt ℝ 4 u z := hu.contDiffAt (hU.mem_nhds hz)
  have hq3 : ContDiffAt ℝ 3 q z := (hq.contDiffAt (hU.mem_nhds hz)).of_le (by norm_num)
  have hp3 : ContDiffAt ℝ 3 p z := (hp.contDiffAt (hU.mem_nhds hz)).of_le (by norm_num)
  rw [canonicalCL_extDeriv hu4 hq3 hp3, hlin z hz, hadj z hz]
  simp

/-! ### 2. Nonlocal Cosymmetry and Resulting Nonlocal Conservation Laws -/

/-- The nonlocal cosymmetry `p_0 = s - \lambda t x y - (\mu + 2 \varepsilon) t u` associated with
a differential covering variable `s`. -/
def nonlocalCosym (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  s z - lam * z 0 * z 1 * z 2 - (mu + 2 * eps) * z 0 * u z

theorem nonlocalCosym_def (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    nonlocalCosym lam mu eps u s z =
      s z - lam * z 0 * z 1 * z 2 - (mu + 2 * eps) * z 0 * u z := rfl

/-- `ContDiffAt` regularity of `nonlocalCosym` from `ContDiffAt` regularity of `u` and `s`. -/
theorem contDiffAt_nonlocalCosym {n : ℕ∞ω} {lam mu eps : ℝ} {u s : Spacetime → ℝ}
    {z : Spacetime} (hu : ContDiffAt ℝ n u z) (hs : ContDiffAt ℝ n s z) :
    ContDiffAt ℝ n (nonlocalCosym lam mu eps u s) z := by
  have h1 : ContDiffAt ℝ n (fun w : Spacetime ↦ lam * w 0 * w 1 * w 2) z :=
    ((contDiffAt_const.mul (contDiffAt_coord 0 z)).mul (contDiffAt_coord 1 z)).mul
      (contDiffAt_coord 2 z)
  have h2 : ContDiffAt ℝ n (fun w : Spacetime ↦ (mu + 2 * eps) * w 0 * u w) z :=
    (contDiffAt_const.mul (contDiffAt_coord 0 z)).mul hu
  exact (hs.sub h1).sub h2

/-- `ContDiffOn` regularity of `nonlocalCosym` from `ContDiffOn` regularity of `u` and `s`. -/
theorem contDiffOn_nonlocalCosym {n : ℕ∞ω} {lam mu eps : ℝ} {u s : Spacetime → ℝ}
    {U : Set Spacetime} (hu : ContDiffOn ℝ n u U) (hs : ContDiffOn ℝ n s U) :
    ContDiffOn ℝ n (nonlocalCosym lam mu eps u s) U := by
  have h1 : ContDiffOn ℝ n (fun w : Spacetime ↦ lam * w 0 * w 1 * w 2) U :=
    ((contDiffOn_const.mul (contDiffOn_coord 0 U)).mul (contDiffOn_coord 1 U)).mul
      (contDiffOn_coord 2 U)
  have h2 : ContDiffOn ℝ n (fun w : Spacetime ↦ (mu + 2 * eps) * w 0 * u w) U :=
    (contDiffOn_const.mul (contDiffOn_coord 0 U)).mul hu
  exact (hs.sub h1).sub h2

private lemma pderiv_nonlocalCosym_eq {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (i : Fin 3) (hu : DifferentiableAt ℝ u z) (hs : DifferentiableAt ℝ s z) :
    pderiv i (nonlocalCosym lam mu eps u s) z =
      pderiv i s z -
        lam * (((if (0 : Fin 3) = i then 1 else 0) * z 1 +
          z 0 * (if (1 : Fin 3) = i then 1 else 0)) * z 2 +
          z 0 * z 1 * (if (2 : Fin 3) = i then 1 else 0)) -
        (mu + 2 * eps) * ((if (0 : Fin 3) = i then 1 else 0) * u z + z 0 * pderiv i u z) := by
  have hz0 := differentiableAt_coord 0 z
  have hz1 := differentiableAt_coord 1 z
  have hz2 := differentiableAt_coord 2 z
  have hlam := (((differentiableAt_const lam).fun_mul hz0).fun_mul hz1).fun_mul hz2
  have hc := ((differentiableAt_const (mu + 2 * eps)).fun_mul hz0).fun_mul hu
  have heq1 : (fun w : Spacetime ↦ lam * w 0 * w 1 * w 2) =
      fun w : Spacetime ↦ lam * (w 0 * w 1 * w 2) := by ext w; ring
  have heq2 : (fun w : Spacetime ↦ (mu + 2 * eps) * w 0 * u w) =
      fun w : Spacetime ↦ (mu + 2 * eps) * (w 0 * u w) := by ext w; ring
  rw [show nonlocalCosym lam mu eps u s = _ from funext (nonlocalCosym_def lam mu eps u s),
    pderiv_sub (hs.fun_sub hlam) hc, pderiv_sub hs hlam,
    heq1, pderiv_const_mul lam ((hz0.fun_mul hz1).fun_mul hz2),
    pderiv_mul (hz0.fun_mul hz1) hz2, pderiv_mul hz0 hz1,
    heq2, pderiv_const_mul (mu + 2 * eps) (hz0.fun_mul hu),
    pderiv_mul hz0 hu, pderiv_coord, pderiv_coord, pderiv_coord]

private lemma dt_nonlocalCosym {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : DifferentiableAt ℝ u z) (hs : DifferentiableAt ℝ s z) :
    dt (nonlocalCosym lam mu eps u s) z =
      dt s z - lam * z 1 * z 2 - (mu + 2 * eps) * u z - (mu + 2 * eps) * z 0 * dt u z := by
  rw [dt_eq_pderiv, pderiv_nonlocalCosym_eq 0 hu hs, ← dt_eq_pderiv, ← dt_eq_pderiv]
  norm_num; ring

private lemma dx_nonlocalCosym {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : DifferentiableAt ℝ u z) (hs : DifferentiableAt ℝ s z) :
    dx (nonlocalCosym lam mu eps u s) z =
      dx s z - lam * z 0 * z 2 - (mu + 2 * eps) * z 0 * dx u z := by
  rw [dx_eq_pderiv, pderiv_nonlocalCosym_eq 1 hu hs, ← dx_eq_pderiv, ← dx_eq_pderiv]
  norm_num; ring

private lemma dy_nonlocalCosym {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : DifferentiableAt ℝ u z) (hs : DifferentiableAt ℝ s z) :
    dy (nonlocalCosym lam mu eps u s) z =
      dy s z - lam * z 0 * z 1 - (mu + 2 * eps) * z 0 * dy u z := by
  rw [dy_eq_pderiv, pderiv_nonlocalCosym_eq 2 hu hs, ← dy_eq_pderiv, ← dy_eq_pderiv]
  norm_num; ring

private lemma dxy_coord_t_mul {f : Spacetime → ℝ} {z : Spacetime} (c : ℝ)
    (hf : ContDiffAt ℝ 2 f z) :
    dxy (fun w ↦ c * w 0 * f w) z = c * z 0 * dxy f z := by
  have hc0 : ContDiffAt ℝ 2 (fun w : Spacetime ↦ c * w 0) z :=
    contDiffAt_const.mul (contDiffAt_coord 0 z)
  have hdx0 : dx (fun w : Spacetime ↦ c * w 0) z = 0 := by
    rw [dx_eq_pderiv, pderiv_const_mul c (differentiableAt_coord 0 z), pderiv_coord]; norm_num
  have hdy0 : dy (fun w : Spacetime ↦ c * w 0) z = 0 := by
    rw [dy_eq_pderiv, pderiv_const_mul c (differentiableAt_coord 0 z), pderiv_coord]; norm_num
  have hdxy0 : dxy (fun w : Spacetime ↦ c * w 0) z = 0 := by
    have hev : dy (fun w : Spacetime ↦ c * w 0) = fun _ ↦ 0 := by
      ext w
      rw [dy_eq_pderiv, pderiv_const_mul c (differentiableAt_coord 0 w), pderiv_coord]; norm_num
    rw [dxy_def, hev, dx_eq_pderiv, pderiv_const]
  rw [show (fun w : Spacetime ↦ c * w 0 * f w) = fun w ↦ (c * w 0) * f w from rfl,
    dxy_mul hc0 hf, hdx0, hdy0, hdxy0]
  ring

private lemma dxy_spatial_rot_u {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 3 u z) :
    dxy (fun w ↦ w 1 * dx u w - w 2 * dy u w) z =
      z 1 * dx (dxy u) z - z 2 * dy (dxy u) z := by
  have hy_ev : dy (fun w ↦ w 1 * dx u w - w 2 * dy u w) =ᶠ[𝓝 z]
      fun w ↦ w 1 * dxy u w - dy u w - w 2 * dy (dy u) w := by
    filter_upwards [hu.eventually (by simp)] with w huw
    have huw2 : ContDiffAt ℝ 2 u w := huw.of_le (by norm_num)
    have hux := diffAt_pderiv 1 huw2 le_rfl
    have huy := diffAt_pderiv 2 huw2 le_rfl
    have hw1 := differentiableAt_coord 1 w
    have hw2 := differentiableAt_coord 2 w
    rw [dy_eq_pderiv, pderiv_sub (hw1.fun_mul hux) (hw2.fun_mul huy),
      pderiv_mul hw1 hux, pderiv_mul hw2 huy, pderiv_coord, pderiv_coord,
      ← dy_eq_pderiv, (dxy_eq_dy_dx huw2).symm]
    norm_num; ring
  have hz1 := differentiableAt_coord 1 z
  have hz2 := differentiableAt_coord 2 z
  have hdu := diffAt_dxy hu le_rfl
  have huy := diffAt_pderiv 2 hu (by norm_num)
  have huyy := diffAt_pderiv 2 (contDiffAt_pderiv hu (i := 2) (m := 2) (by norm_num)) le_rfl
  rw [dxy_def, dx_eq_pderiv, pderiv_congr_of_eventuallyEq hy_ev,
    pderiv_sub ((hz1.fun_mul hdu).fun_sub huy) (hz2.fun_mul huyy),
    pderiv_sub (hz1.fun_mul hdu) huy,
    pderiv_mul hz1 hdu, pderiv_mul hz2 huyy, pderiv_coord, pderiv_coord]
  have h_uyy : pderiv 1 (dy (dy u)) z = dy (dxy u) z := by
    rw [← dx_eq_pderiv, ← dxy_def]; exact (dy_dxy_eq_dxy_dy hu).symm
  rw [h_uyy]
  norm_num
  simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]
  ring

private lemma dxy_lam_xy (lam : ℝ) (z : Spacetime) :
    dxy (fun w : Spacetime ↦ lam * w 1 * w 2) z = lam := by
  have hy_eq : dy (fun w : Spacetime ↦ lam * w 1 * w 2) = fun w ↦ lam * w 1 := by
    ext w
    have hw1 := (differentiableAt_const lam).fun_mul (differentiableAt_coord 1 w)
    rw [dy_eq_pderiv, pderiv_mul hw1 (differentiableAt_coord 2 w),
      pderiv_const_mul lam (differentiableAt_coord 1 w), pderiv_coord, pderiv_coord]
    norm_num
  rw [dxy_def, hy_eq, dx_eq_pderiv, pderiv_const_mul lam (differentiableAt_coord 1 z), pderiv_coord]
  norm_num

/-- Off-shell formal-adjoint identity for the nonlocal cosymmetry `nonlocalCosym`:
`\ell^*_F(p_0) = (\mu + 2 \varepsilon) t F[u] - \mathcal{D}(G_1) - G_2`. -/
theorem adjMainOp_nonlocalCosym {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 3 u z) (hs : ContDiffAt ℝ 3 s z) :
    adjMainOp u (nonlocalCosym lam mu eps u s) z =
      (mu + 2 * eps) * z 0 * mainEqOp u z - dxy (coveringOp₁ eps u s) z -
        coveringOp₂ lam mu eps u s z := by
  let p₀ := nonlocalCosym lam mu eps u s
  have hev : (fun w ↦ dt p₀ w - jacobi u p₀ w) =ᶠ[𝓝 z]
      fun w ↦ coveringOp₁ eps u s w + eps * eulerScale u w - lam * w 1 * w 2 -
        (mu + 2 * eps) * u w - (mu + 2 * eps) * w 0 * dt u w +
        lam * w 0 * (w 1 * dx u w - w 2 * dy u w) := by
    filter_upwards [hu.eventually (by simp), hs.eventually (by simp)] with w huw hsw
    have hu0 : DifferentiableAt ℝ u w := huw.differentiableAt (by norm_num)
    have hs0 : DifferentiableAt ℝ s w := hsw.differentiableAt (by norm_num)
    rw [dt_nonlocalCosym hu0 hs0, jacobi_def, dx_nonlocalCosym hu0 hs0, dy_nonlocalCosym hu0 hs0,
      coveringOp₁_def, jacobi_def]
    ring
  have hcov1 : ContDiffAt ℝ 2 (coveringOp₁ eps u s) z :=
    ((contDiffAt_pderiv hs (by norm_num)).sub (contDiffAt_jacobi hu hs (by norm_num))).sub
      (contDiffAt_const.mul (contDiffAt_eulerScale hu (by norm_num)))
  have heul : ContDiffAt ℝ 2 (fun w ↦ eps * eulerScale u w) z :=
    contDiffAt_const.mul (contDiffAt_eulerScale hu (by norm_num))
  have hlam_xy : ContDiffAt ℝ 2 (fun w : Spacetime ↦ lam * w 1 * w 2) z :=
    (contDiffAt_const.mul (contDiffAt_coord 1 z)).mul (contDiffAt_coord 2 z)
  have hcu : ContDiffAt ℝ 2 (fun w ↦ (mu + 2 * eps) * u w) z :=
    contDiffAt_const.mul (hu.of_le (by norm_num))
  have hcut : ContDiffAt ℝ 2 (fun w ↦ (mu + 2 * eps) * w 0 * dt u w) z :=
    (contDiffAt_const.mul (contDiffAt_coord 0 z)).mul (contDiffAt_pderiv hu (by norm_num))
  have hrot : ContDiffAt ℝ 2 (fun w ↦ w 1 * dx u w - w 2 * dy u w) z :=
    ((contDiffAt_coord 1 z).mul (contDiffAt_pderiv hu (by norm_num))).sub
      ((contDiffAt_coord 2 z).mul (contDiffAt_pderiv hu (by norm_num)))
  have htrot : ContDiffAt ℝ 2 (fun w ↦ lam * w 0 * (w 1 * dx u w - w 2 * dy u w)) z :=
    (contDiffAt_const.mul (contDiffAt_coord 0 z)).mul hrot
  have hdxy_lhs : dxy (fun w ↦ dt p₀ w - jacobi u p₀ w) z =
      dxy (coveringOp₁ eps u s) z + eps * (eulerScale (dxy u) z + 2 * dxy u z) - lam -
        (mu + 2 * eps) * dxy u z - (mu + 2 * eps) * z 0 * dxy (dt u) z +
        lam * z 0 * (z 1 * dx (dxy u) z - z 2 * dy (dxy u) z) := by
    rw [dxy_congr_of_eventuallyEq hev,
      dxy_add (((((hcov1.add heul).sub hlam_xy).sub hcu).sub hcut)) htrot,
      dxy_sub (((hcov1.add heul).sub hlam_xy).sub hcu) hcut,
      dxy_sub ((hcov1.add heul).sub hlam_xy) hcu, dxy_sub (hcov1.add heul) hlam_xy,
      dxy_add hcov1 heul, dxy_const_mul eps (contDiffAt_eulerScale hu (by norm_num)),
        dxy_eulerScale hu,
      dxy_lam_xy lam z, dxy_const_mul (mu + 2 * eps) (hu.of_le (by norm_num)),
      dxy_coord_t_mul (mu + 2 * eps) (contDiffAt_pderiv hu (by norm_num)),
      dxy_coord_t_mul lam hrot, dxy_spatial_rot_u hu]
  have hu0 := hu.differentiableAt (by norm_num); have hs0 := hs.differentiableAt (by norm_num)
  rw [adjMainOp_def, hdxy_lhs, jacobi_def, dx_nonlocalCosym hu0 hs0, dy_nonlocalCosym hu0 hs0,
    mainEqOp_def, coveringOp₂_def, jacobi_def, jacobi_def]; ring

/-- On-shell membership of `nonlocalCosym` in the cotangent covering whenever `(u, s)` solves the
differential covering system on `U`. -/
theorem isCotangentCoveringSolutionOn_nonlocalCosym {U : Set Spacetime} {lam mu eps : ℝ}
    {u s : Spacetime → ℝ} (h : IsCoveringSolutionOn U lam mu eps u s) :
    IsCotangentCoveringSolutionOn U u (nonlocalCosym lam mu eps u s) := by
  rw [isCoveringSolutionOn_iff, isMainEqSolutionOn_iff] at h
  rcases h with ⟨⟨hU, hu, hmain⟩, hs, hcov⟩
  rw [isCotangentCoveringSolutionOn_iff]
  refine ⟨hU, hu, contDiffOn_nonlocalCosym hu hs, fun z hz ↦ ?_⟩
  have hu3 : ContDiffAt ℝ 3 u z := (hu.contDiffAt (hU.mem_nhds hz)).of_le (by norm_num)
  have hs3 : ContDiffAt ℝ 3 s z := (hs.contDiffAt (hU.mem_nhds hz)).of_le (by norm_num)
  have hdxy1 : dxy (coveringOp₁ eps u s) z = 0 := by
    rw [dxy_congrOn_of_isOpen hU (fun w hw ↦ (hcov w hw).1) hz]
    exact dxy_zero_apply z
  rw [adjMainOp_nonlocalCosym hu3 hs3, hmain z hz, hdxy1, (hcov z hz).2]
  ring

/-- Combined off-shell exterior derivative identity for the nonlocal conservation law obtained by
substituting `nonlocalCosym` into `canonicalCL`. -/
theorem canonicalCL_nonlocalCosym_extDeriv {lam mu eps : ℝ} {u q s : Spacetime → ℝ}
    {z : Spacetime} (hu : ContDiffAt ℝ 4 u z) (hq : ContDiffAt ℝ 3 q z)
    (hs : ContDiffAt ℝ 3 s z) :
    extDeriv (canonicalCL u q (nonlocalCosym lam mu eps u s)) z =
      (linMainOp u q z * nonlocalCosym lam mu eps u s z -
        q z * ((mu + 2 * eps) * z 0 * mainEqOp u z - dxy (coveringOp₁ eps u s) z -
          coveringOp₂ lam mu eps u s z)) • dtdxdy := by
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hp : ContDiffAt ℝ 3 (nonlocalCosym lam mu eps u s) z := contDiffAt_nonlocalCosym hu3 hs
  rw [canonicalCL_extDeriv hu hq hp, adjMainOp_nonlocalCosym hu3 hs]

/-- On-shell closure of the nonlocal conservation 2-form `canonicalCL u q (nonlocalCosym ...)` on
any covering solution `(u, s)` and tangent covering solution `q` on `U`. -/
theorem canonicalCL_nonlocalCosym_closed {U : Set Spacetime} {lam mu eps : ℝ}
    {u q s : Spacetime → ℝ} (hs : IsCoveringSolutionOn U lam mu eps u s)
    (hq : IsTangentCoveringSolutionOn U u q) :
    ∀ z ∈ U, extDeriv (canonicalCL u q (nonlocalCosym lam mu eps u s)) z = 0 :=
  canonicalCL_extDeriv_eq_zero_of_isWhitneySum
    (isWhitneySumSolutionOn_iff.2 ⟨hs.1, hq, isCotangentCoveringSolutionOn_nonlocalCosym hs⟩)

/-! ### 3. Frobenius Compatibility of the Differential Covering -/

private lemma pderiv_eulerScale_aux {f : Spacetime → ℝ} {z : Spacetime}
    (hf : ContDiffAt ℝ 2 f z) (i : Fin 3) :
    pderiv i (eulerScale f) z =
      (if (1 : Fin 3) = i then 1 else 0) * dx f z + z 1 * pderiv i (dx f) z +
        ((if (2 : Fin 3) = i then 1 else 0) * dy f z + z 2 * pderiv i (dy f) z) -
        2 * pderiv i f z := by
  have hfx := diffAt_pderiv 1 hf le_rfl
  have hfy := diffAt_pderiv 2 hf le_rfl
  have hf1 : DifferentiableAt ℝ f z := hf.differentiableAt (by norm_num)
  have hx := differentiableAt_coord 1 z
  have hy := differentiableAt_coord 2 z
  rw [show eulerScale f = fun v ↦ v 1 * dx f v + v 2 * dy f v - 2 * f v from
      funext (eulerScale_def f),
    pderiv_sub ((hx.fun_mul hfx).fun_add (hy.fun_mul hfy))
      ((differentiableAt_const 2).fun_mul hf1),
    pderiv_add (hx.fun_mul hfx) (hy.fun_mul hfy),
    pderiv_mul hx hfx, pderiv_mul hy hfy, pderiv_const_mul 2 hf1,
    pderiv_coord, pderiv_coord]

private lemma dx_eulerScale {f : Spacetime → ℝ} {z : Spacetime} (hf : ContDiffAt ℝ 2 f z) :
    dx (eulerScale f) z = z 1 * dx (dx f) z + z 2 * dxy f z - dx f z := by
  rw [dx_eq_pderiv, pderiv_eulerScale_aux hf 1]
  norm_num
  simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]
  ring

private lemma dy_eulerScale {f : Spacetime → ℝ} {z : Spacetime} (hf : ContDiffAt ℝ 2 f z) :
    dy (eulerScale f) z = z 1 * dxy f z + z 2 * dy (dy f) z - dy f z := by
  rw [dy_eq_pderiv, pderiv_eulerScale_aux hf 2, pderiv_comm hf 2 1]
  norm_num
  simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]
  ring

/-- The scaling operator `eulerScale` (`E(f) = x f_x + y f_y - 2 f`) is a derivation of the
spatial Jacobian bracket `jacobi`: `E(J(a, b)) = J(E(a), b) + J(a, E(b))`. -/
theorem eulerScale_jacobi {a b : Spacetime → ℝ} {z : Spacetime}
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z) :
    eulerScale (jacobi a b) z = jacobi (eulerScale a) b z + jacobi a (eulerScale b) z := by
  rw [eulerScale_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_jacobi ha hb 1, pderiv_jacobi ha hb 2]
  simp only [← dx_eq_pderiv, ← dy_eq_pderiv, jacobi_def,
    dx_eulerScale ha, dy_eulerScale ha, dx_eulerScale hb, dy_eulerScale hb,
    (dxy_eq_dy_dx ha).symm, (dxy_eq_dy_dx hb).symm]
  simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]
  ring

private lemma eulerScale_sub {a b : Spacetime → ℝ} {z : Spacetime}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    eulerScale (fun w ↦ a w - b w) z = eulerScale a z - eulerScale b z := by
  simp only [eulerScale_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_sub ha hb]
  ring

/-- Off-shell Frobenius compatibility identity of the differential covering over the rotated Euler
vorticity equation:
`D_t(G_2) - J(\mathcal{D}u, G_1) - J(u, G_2) - J(F[u], s) = -\mu F[u] + \varepsilon E(F[u])`. -/
theorem covering_frobenius_compat {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 4 u z) (hs : ContDiffAt ℝ 2 s z) :
    dt (coveringOp₂ lam mu eps u s) z - jacobi (dxy u) (coveringOp₁ eps u s) z -
      jacobi u (coveringOp₂ lam mu eps u s) z - jacobi (mainEqOp u) s z =
        -mu * mainEqOp u z + eps * eulerScale (mainEqOp u) z := by
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hdu2 : ContDiffAt ℝ 2 (dxy u) z := contDiffAt_dxy hu (by norm_num)
  have h_dt_dxy_ev : dt (dxy u) =ᶠ[𝓝 z] dxy (dt u) := by
    filter_upwards [hu.eventually (by simp)] with w huw
    exact dt_dxy_eq_dxy_dt (huw.of_le (by norm_num))
  have h_jac_dt : jacobi (dt (dxy u)) s z = jacobi (dxy (dt u)) s z := by
    simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_congr_of_eventuallyEq h_dt_dxy_ev]
  have h_eul_dt : eulerScale (dt (dxy u)) z = eulerScale (dxy (dt u)) z := by
    simp only [eulerScale_def, h_dt_dxy_ev.self_of_nhds, dx_eq_pderiv, dy_eq_pderiv,
      pderiv_congr_of_eventuallyEq h_dt_dxy_ev]
  have h1 := (contDiffAt_jacobi hdu2 hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 := hdu2.differentiableAt (by norm_num)
  have h3 := (contDiffAt_eulerScale hdu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_dt_cov2 : dt (coveringOp₂ lam mu eps u s) z =
      jacobi (dxy (dt u)) s z + jacobi (dxy u) (dt s) z -
        mu * dxy (dt u) z + eps * eulerScale (dxy (dt u)) z := by
    have hrhs := ((differentiableAt_const lam).fun_add
      ((differentiableAt_const mu).fun_mul h2)).fun_sub ((differentiableAt_const eps).fun_mul h3)
    rw [show coveringOp₂ lam mu eps u s = _ from funext (coveringOp₂_def lam mu eps u s),
      dt_eq_pderiv, pderiv_sub h1 hrhs, pderiv_jacobi hdu2 hs 0,
      pderiv_sub ((differentiableAt_const lam).fun_add ((differentiableAt_const mu).fun_mul h2))
        ((differentiableAt_const eps).fun_mul h3),
      pderiv_add (differentiableAt_const lam) ((differentiableAt_const mu).fun_mul h2),
      pderiv_const, pderiv_const_mul mu h2, pderiv_const_mul eps h3]
    simp only [← dt_eq_pderiv]
    rw [dt_eulerScale hdu2, dt_dxy_eq_dxy_dt (hu.of_le (by norm_num)), h_jac_dt, h_eul_dt]; ring
  have hd_st := diffAt_pderiv 0 hs le_rfl
  have hd_jus := (contDiffAt_jacobi hu2 hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd_eu := (contDiffAt_eulerScale hu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_jac_cov1 : jacobi (dxy u) (coveringOp₁ eps u s) z =
      jacobi (dxy u) (dt s) z - jacobi (dxy u) (jacobi u s) z -
        eps * jacobi (dxy u) (eulerScale u) z := by
    rw [show coveringOp₁ eps u s = _ from funext (coveringOp₁_def eps u s),
      jacobi_sub_right _ _ _ (hd_st.fun_sub hd_jus) ((differentiableAt_const eps).fun_mul hd_eu),
      jacobi_sub_right _ _ _ hd_st hd_jus, jacobi_const_mul_right eps _ _ hd_eu]
  have h_jac_cov2 : jacobi u (coveringOp₂ lam mu eps u s) z =
      jacobi u (jacobi (dxy u) s) z - mu * jacobi u (dxy u) z +
        eps * jacobi u (eulerScale (dxy u)) z := by
    have hc_part := ((differentiableAt_const lam).fun_add
      ((differentiableAt_const mu).fun_mul h2)).fun_sub ((differentiableAt_const eps).fun_mul h3)
    have hconst0 : jacobi u (fun _ ↦ lam) z = 0 := by
      simp [jacobi_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_const]
    rw [show coveringOp₂ lam mu eps u s = _ from funext (coveringOp₂_def lam mu eps u s),
      jacobi_sub_right _ _ _ h1 hc_part,
      jacobi_sub_right _ _ _
        ((differentiableAt_const lam).fun_add ((differentiableAt_const mu).fun_mul h2))
        ((differentiableAt_const eps).fun_mul h3),
      jacobi_add_right _ _ _ (differentiableAt_const lam) ((differentiableAt_const mu).fun_mul h2),
      hconst0, jacobi_const_mul_right mu _ _ h2, jacobi_const_mul_right eps _ _ h3]; ring
  have hd_dut := diffAt_dxy (contDiffAt_pderiv hu (i := 0) (m := 3) (by norm_num)) le_rfl
  have hd_judu := (contDiffAt_jacobi hu2 hdu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_jac_main : jacobi (mainEqOp u) s z =
      jacobi (dxy (dt u)) s z - jacobi (jacobi u (dxy u)) s z := by
    rw [show mainEqOp u = _ from funext (mainEqOp_def u), jacobi_sub_left _ _ _ hd_dut hd_judu]
  have h_jacobi_id := jacobi_identity hu2 hdu2 hs
  have ha1 : jacobi (dxy u) (jacobi u s) z = jacobi (jacobi s u) (dxy u) z := by
    have hneg : jacobi (fun w ↦ -jacobi s u w) (dxy u) z = -jacobi (jacobi s u) (dxy u) z := by
      rw [jacobi_def (fun w ↦ -jacobi s u w) (dxy u), jacobi_def (jacobi s u) (dxy u)]
      simp only [dx_eq_pderiv, dy_eq_pderiv, pderiv_neg]; ring
    rw [jacobi_antisymm (dxy u) (jacobi u s) z,
      show jacobi u s = fun w ↦ -jacobi s u w from funext fun w ↦ jacobi_antisymm u s w,
      hneg, neg_neg]
  have ha2 := jacobi_antisymm u (jacobi (dxy u) s) z
  have h_eul_main : eulerScale (mainEqOp u) z =
      eulerScale (dxy (dt u)) z - jacobi (eulerScale u) (dxy u) z -
        jacobi u (eulerScale (dxy u)) z := by
    rw [show mainEqOp u = _ from funext (mainEqOp_def u),
      eulerScale_sub hd_dut hd_judu, eulerScale_jacobi hu2 hdu2]; ring
  have h_anti_eu := jacobi_antisymm (dxy u) (eulerScale u) z
  rw [h_dt_cov2, h_jac_cov1, h_jac_cov2, h_jac_main, h_eul_main, mainEqOp_def, ha1, ha2, h_anti_eu]
  linear_combination h_jacobi_id

/-- Unconditional non-degenerate witness showing that `IsWhitneySumSolutionOn` is jointly
satisfied on `Set.univ` by smooth fields `(u, q, p)` with `q z ≠ 0`, `p z ≠ 0`,
`extDeriv (canonicalCL u q p) z = 0`, and `canonicalCL u q p z ≠ 0`. -/
theorem canonicalCL_whitneySum_witness :
    ∃ (U : Set Spacetime) (u q p : Spacetime → ℝ) (z : Spacetime),
      IsWhitneySumSolutionOn U u q p ∧ z ∈ U ∧ q z ≠ 0 ∧ p z ≠ 0 ∧
        extDeriv (canonicalCL u q p) z = 0 ∧ canonicalCL u q p z ≠ 0 := by
  let u : Spacetime → ℝ := fun w ↦ w 1 + w 2
  let q : Spacetime → ℝ := fun w ↦ (w 1 + w 2) ^ 2
  let z₀ : Spacetime := ![0, 1, 0]
  have hp_u : ∀ (i : Fin 3) (w : Spacetime),
      pderiv i u w = (if (1 : Fin 3) = i then 1 else 0) + (if (2 : Fin 3) = i then 1 else 0) :=
    fun i w ↦ by
      rw [pderiv_add (differentiableAt_coord 1 w) (differentiableAt_coord 2 w),
        pderiv_coord, pderiv_coord]
  have hp_q : ∀ (i : Fin 3) (w : Spacetime),
      pderiv i q w = 2 * (w 1 + w 2) *
        ((if (1 : Fin 3) = i then 1 else 0) + (if (2 : Fin 3) = i then 1 else 0)) :=
    fun i w ↦ by
      have hd := (differentiableAt_coord 1 w).fun_add (differentiableAt_coord 2 w)
      rw [show q = fun v ↦ (v 1 + v 2) * (v 1 + v 2) by ext v; simp [q]; ring,
        pderiv_mul hd hd, hp_u]; ring
  have hdt_u : dt u = fun _ ↦ 0 := by ext w; rw [dt_eq_pderiv, hp_u]; norm_num
  have hdx_u : dx u = fun _ ↦ 1 := by ext w; rw [dx_eq_pderiv, hp_u]; norm_num
  have hdy_u : dy u = fun _ ↦ 1 := by ext w; rw [dy_eq_pderiv, hp_u]; norm_num
  have hdxy_u : dxy u = fun _ ↦ 0 := by
    ext w; rw [dxy_def, hdy_u, dx_eq_pderiv, pderiv_const]
  have hdt_q : dt q = fun _ ↦ 0 := by ext w; rw [dt_eq_pderiv, hp_q]; norm_num
  have hdx_q : dx q = fun w ↦ 2 * (w 1 + w 2) := by ext w; rw [dx_eq_pderiv, hp_q]; norm_num
  have hdy_q : dy q = fun w ↦ 2 * (w 1 + w 2) := by ext w; rw [dy_eq_pderiv, hp_q]; norm_num
  have hdxy_q : dxy q = fun _ ↦ 2 := by
    ext w
    rw [dxy_def, hdy_q, dx_eq_pderiv,
      pderiv_const_mul 2 ((differentiableAt_coord 1 w).fun_add (differentiableAt_coord 2 w)), hp_u]
    norm_num
  have hu4 : ContDiffOn ℝ 4 u Set.univ :=
    (contDiffOn_coord 1 Set.univ).add (contDiffOn_coord 2 Set.univ)
  have hq4 : ContDiffOn ℝ 4 q Set.univ :=
    ((contDiffOn_coord 1 Set.univ).add (contDiffOn_coord 2 Set.univ)).pow 2
  have hmain : IsMainEqSolutionOn Set.univ u := by
    refine ⟨isOpen_univ, hu4, fun w _ ↦ ?_⟩
    rw [mainEqOp_def, hdt_u, hdxy_u, jacobi_def,
      show dxy (fun _ : Spacetime ↦ (0 : ℝ)) w = 0 from dxy_zero_apply w,
      dx_eq_pderiv (fun _ : Spacetime ↦ (0 : ℝ)), dy_eq_pderiv (fun _ : Spacetime ↦ (0 : ℝ)),
      pderiv_const, pderiv_const]
    ring
  have htan : IsTangentCoveringSolutionOn Set.univ u q := by
    refine ⟨isOpen_univ, hu4, hq4, fun w _ ↦ ?_⟩
    rw [linMainOp_def, hdt_q, hdxy_u, hdxy_q, jacobi_def, jacobi_def,
      show dxy (fun _ : Spacetime ↦ (0 : ℝ)) w = 0 from dxy_zero_apply w,
      dx_eq_pderiv (fun _ : Spacetime ↦ (0 : ℝ)), dy_eq_pderiv (fun _ : Spacetime ↦ (0 : ℝ)),
      dx_eq_pderiv (fun _ : Spacetime ↦ (2 : ℝ)), dy_eq_pderiv (fun _ : Spacetime ↦ (2 : ℝ)),
      pderiv_const, pderiv_const, pderiv_const, pderiv_const]
    ring
  have hcotan : IsCotangentCoveringSolutionOn Set.univ u q := by
    refine ⟨isOpen_univ, hu4, hq4, fun w _ ↦ ?_⟩
    have hsub0 : (fun v ↦ dt q v - jacobi u q v) = fun _ ↦ 0 := by
      ext v; rw [hdt_q, jacobi_def, hdx_u, hdy_u, hdx_q, hdy_q]; ring
    rw [adjMainOp_def, hsub0, hdxy_u, jacobi_def,
      show dxy (fun _ : Spacetime ↦ (0 : ℝ)) w = 0 from dxy_zero_apply w,
      dx_eq_pderiv (fun _ : Spacetime ↦ (0 : ℝ)), dy_eq_pderiv (fun _ : Spacetime ↦ (0 : ℝ)),
      pderiv_const, pderiv_const]
    ring
  have hws : IsWhitneySumSolutionOn Set.univ u q q := ⟨hmain, htan, hcotan⟩
  refine ⟨Set.univ, u, q, q, z₀, hws, mem_univ z₀, ?_, ?_,
    canonicalCL_extDeriv_eq_zero_of_isWhitneySum hws z₀ (mem_univ z₀), ?_⟩
  · simp [q, z₀]
  · simp [q, z₀]
  · intro h0
    have h1 := congrFun (congrArg DFunLike.coe h0) ![basisVec 1, basisVec 2]
    rw [canonicalCL_apply_e12, hdxy_q] at h1
    simp [q, z₀] at h1

end EulerVorticity

end Papers.arxiv_2507_22578

end
