module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hussein Nassar and Andrew Weber, "How periodic surfaces bend without stretching",
arXiv:2511.00223 (v1), https://arxiv.org/abs/2511.00223v1 (DOI: 10.3929/ethz-b-000728788;
Proceedings of the IASS 2024 Symposium). Copyright (c) 2024 by Hussein NASSAR and Andrew WEBER;
published in the Proceedings of the IASS Annual Symposium 2024 with permission; licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_00223.Defs

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Darboux Rotation Scalar and Linearized Gauss Curvature PDE

Darboux rotation scalar `P = u_y + f_x w_y` and the first variation of Gaussian curvature for
doubly periodic graph surfaces `x(x, y) = (x, y, f(x, y))` in `ℝ³` under infinitesimal isometric
deflections `dx(x, y) = (u(x, y), v(x, y), w(x, y))`.

## Main declarations

- **Darboux rotation scalar and `C²` partial derivatives**:
  `Papers.arxiv_2511_00223.darbouxRot`, `Papers.arxiv_2511_00223.darbouxRot_def`,
  `Papers.arxiv_2511_00223.darbouxRot_eq_neg`,
  `Papers.arxiv_2511_00223.contDiff_darbouxRot`,
  `Papers.arxiv_2511_00223.partialX_darbouxRot`,
  `Papers.arxiv_2511_00223.partialY_darbouxRot`.
- **Linearized Gauss curvature PDE and first variation**:
  `Papers.arxiv_2511_00223.hessianCofactorPairing`,
  `Papers.arxiv_2511_00223.hessianCofactorPairing_def`,
  `Papers.arxiv_2511_00223.hessianCofactorPairing_comm`,
  `Papers.arxiv_2511_00223.hessianCofactorPairing_eq_zero`,
  `Papers.arxiv_2511_00223.hasDerivAt_gaussCurvature_deflection_eq`,
  `Papers.arxiv_2511_00223.hasDerivAt_gaussCurvature_deflection`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.00223v1`, Section 2,
unnumbered linearized Gauss curvature equation at lines 152–175):
- `Papers.arxiv_2511_00223.darbouxRot`, `Papers.arxiv_2511_00223.darbouxRot_eq_neg`,
  `Papers.arxiv_2511_00223.partialX_darbouxRot`,
  `Papers.arxiv_2511_00223.partialY_darbouxRot`.
- `Papers.arxiv_2511_00223.hessianCofactorPairing`,
  `Papers.arxiv_2511_00223.hessianCofactorPairing_eq_zero`,
  `Papers.arxiv_2511_00223.hasDerivAt_gaussCurvature_deflection_eq`,
  `Papers.arxiv_2511_00223.hasDerivAt_gaussCurvature_deflection`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00223

open MinimalSurface Matrix
open scoped ContDiff InnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private calculus and partial-derivative helpers -/

private lemma contDiff_partialX {m n : ℕ} {g : ℝ² → ℝ} (hg : ContDiff ℝ n g)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (partialX g) := by
  rw [← contDiffOn_univ]
  exact (contDiffOn_partials_of_isOpen isOpen_univ hg.contDiffOn
    (by exact_mod_cast hmn)).1

private lemma contDiff_partialY {m n : ℕ} {g : ℝ² → ℝ} (hg : ContDiff ℝ n g)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (partialY g) := by
  rw [← contDiffOn_univ]
  exact (contDiffOn_partials_of_isOpen isOpen_univ hg.contDiffOn
    (by exact_mod_cast hmn)).2

private lemma diff_c1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ² → E} (hg : ContDiff ℝ 1 g) : Differentiable ℝ g :=
  hg.differentiable one_ne_zero

private lemma diff_c2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ² → E} (hg : ContDiff ℝ 2 g) : Differentiable ℝ g :=
  hg.differentiable (by norm_num)

private lemma partialX_mul {a b : ℝ² → ℝ} {p : ℝ²}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    partialX (fun q ↦ a q * b q) p = partialX a p * b p + a p * partialX b p := by
  rw [partialX_def, partialX_def, partialX_def, (ha.hasFDerivAt.fun_mul hb.hasFDerivAt).fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma partialY_mul {a b : ℝ² → ℝ} {p : ℝ²}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    partialY (fun q ↦ a q * b q) p = partialY a p * b p + a p * partialY b p := by
  rw [partialY_def, partialY_def, partialY_def, (ha.hasFDerivAt.fun_mul hb.hasFDerivAt).fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma contDiff_two_of_partials {g : ℝ² → ℝ} (hg : Differentiable ℝ g)
    (hx : ContDiff ℝ 1 (partialX g)) (hy : ContDiff ℝ 1 (partialY g)) :
    ContDiff ℝ 2 g := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv_apply]
  refine ⟨hg, fun h ↦ by simp at h, fun v ↦ ?_⟩
  rw [show (fun x ↦ fderiv ℝ g x v) = fun x ↦ v 0 * partialX g x + v 1 * partialY g x from
    funext fun x ↦ fderiv_apply_eq_partials g x v]
  exact (contDiff_const.mul hx).add (contDiff_const.mul hy)

private lemma inner_three_eq (a b : ℝ³) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_toLp_three (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(WithLp.toLp 2 ![a₀, a₁, a₂] : ℝ³), WithLp.toLp 2 ![b₀, b₁, b₂]⟫_ℝ =
      a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [inner_three_eq]; simp

private lemma inner_z_basis_left (c : ℝ) (v : ℝ³) :
    ⟪(WithLp.toLp 2 ![0, 0, c] : ℝ³), v⟫_ℝ = c * v 2 := by
  rw [inner_three_eq]; simp

private lemma cross_z (u₀ u₁ u₂ v₀ v₁ v₂ : ℝ) :
    (WithLp.ofLp (WithLp.toLp 2 ![u₀, u₁, u₂] : ℝ³) ⨯₃
      WithLp.ofLp (WithLp.toLp 2 ![v₀, v₁, v₂] : ℝ³)) 2 = u₀ * v₁ - u₁ * v₀ := by
  simp [cross_apply]

private lemma ext_three {u v : ℝ³} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext k; fin_cases k <;> [exact h0; exact h1; exact h2]

private lemma partialX_ux_eq {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} (hf : ContDiff ℝ 2 f)
    (hdx : ContDiff ℝ 2 dx) (hiso : IsIsometricDeflection f dx) :
    partialX (dispU dx) = fun q ↦ -(partialX f q * partialX (dispW dx) q) := by
  funext q
  obtain ⟨h11, _, _⟩ :=
    (isIsometricDeflection_iff_partials (diff_c2 hf) (diff_c2 hdx)).mp hiso q
  linarith

private lemma partialY_vy_eq {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} (hf : ContDiff ℝ 2 f)
    (hdx : ContDiff ℝ 2 dx) (hiso : IsIsometricDeflection f dx) :
    partialY (dispV dx) = fun q ↦ -(partialY f q * partialY (dispW dx) q) := by
  funext q
  obtain ⟨_, h22, _⟩ :=
    (isIsometricDeflection_iff_partials (diff_c2 hf) (diff_c2 hdx)).mp hiso q
  linarith

/-! ### Darboux rotation scalar and its `C²` partial derivatives -/

/-- Darboux rotation scalar `P(p) = u_y(p) + f_x(p) w_y(p)` associated with a surface `f` and
displacement field `dx = (u, v, w)`. -/
@[nolint defsWithUnderscore]
def darbouxRot (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  partialY (dispU dx) p + partialX f p * partialY (dispW dx) p

/-- Unfolding identity for `darbouxRot`. -/
theorem darbouxRot_def (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (p : ℝ²) :
    darbouxRot f dx p = partialY (dispU dx) p + partialX f p * partialY (dispW dx) p := by rfl

/-- Skew-symmetry of the Darboux rotation scalar for an infinitesimal isometric deflection:
`P(p) = -(v_x(p) + f_y(p) w_x(p))`. -/
theorem darbouxRot_eq_neg {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hf : Differentiable ℝ f) (hdx : Differentiable ℝ dx)
    (hiso : IsIsometricDeflection f dx) (p : ℝ²) :
    darbouxRot f dx p = -(partialX (dispV dx) p + partialY f p * partialX (dispW dx) p) := by
  obtain ⟨_, _, h12⟩ := (isIsometricDeflection_iff_partials hf hdx).mp hiso p
  rw [darbouxRot_def]
  linarith

/-- If `f` and `dx` are `C²`, then `darbouxRot f dx` is `C¹`. -/
theorem contDiff_darbouxRot {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hf : ContDiff ℝ 2 f) (hdx : ContDiff ℝ 2 dx) :
    ContDiff ℝ 1 (darbouxRot f dx) := by
  rw [show darbouxRot f dx =
      fun p ↦ partialY (dispU dx) p + partialX f p * partialY (dispW dx) p from
    funext (darbouxRot_def f dx)]
  exact (contDiff_partialY (contDiff_dispU hdx) le_rfl).add
    ((contDiff_partialX hf le_rfl).mul (contDiff_partialY (contDiff_dispW hdx) le_rfl))

/-- First `x`-partial derivative of the Darboux rotation scalar:
`∂_x P = f_{xx} w_y - f_{xy} w_x`. -/
theorem partialX_darbouxRot {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hf : ContDiff ℝ 2 f) (hdx : ContDiff ℝ 2 dx)
    (hiso : IsIsometricDeflection f dx) (p : ℝ²) :
    partialX (darbouxRot f dx) p =
      partialXX f p * partialY (dispW dx) p - partialXY f p * partialX (dispW dx) p := by
  have hfx := diff_c1 (contDiff_partialX hf le_rfl)
  have hwx := diff_c1 (contDiff_partialX (contDiff_dispW hdx) le_rfl)
  have hwy := diff_c1 (contDiff_partialY (contDiff_dispW hdx) le_rfl)
  have huy := diff_c1 (contDiff_partialY (contDiff_dispU hdx) le_rfl)
  have huyx : partialX (partialY (dispU dx)) p =
      -(partialXY f p * partialX (dispW dx) p + partialX f p * partialXY (dispW dx) p) := by
    rw [partialX_partialY_eq_partialXY (contDiff_dispU hdx).contDiffAt, partialXY_def,
      partialX_ux_eq hf hdx hiso]
    change partialY (-fun q ↦ partialX f q * partialX (dispW dx) q) p = _
    rw [partialY_neg, partialY_mul (hfx p) (hwx p), partialXY_def, partialXY_def]
  rw [show darbouxRot f dx =
      fun q ↦ partialY (dispU dx) q + partialX f q * partialY (dispW dx) q from
    funext (darbouxRot_def f dx)]
  rw [partialX_add (huy p) ((hfx p).fun_mul (hwy p)), partialX_mul (hfx p) (hwy p), huyx,
    partialX_partialY_eq_partialXY (contDiff_dispW hdx).contDiffAt, ← partialXX_def]
  ring

/-- First `y`-partial derivative of the Darboux rotation scalar:
`∂_y P = f_{xy} w_y - f_{yy} w_x`. -/
theorem partialY_darbouxRot {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hf : ContDiff ℝ 2 f) (hdx : ContDiff ℝ 2 dx)
    (hiso : IsIsometricDeflection f dx) (p : ℝ²) :
    partialY (darbouxRot f dx) p =
      partialXY f p * partialY (dispW dx) p - partialYY f p * partialX (dispW dx) p := by
  have hP : darbouxRot f dx =
      fun q ↦ -(partialX (dispV dx) q + partialY f q * partialX (dispW dx) q) :=
    funext (darbouxRot_eq_neg (diff_c2 hf) (diff_c2 hdx) hiso)
  have hfy := diff_c1 (contDiff_partialY hf le_rfl)
  have hwx := diff_c1 (contDiff_partialX (contDiff_dispW hdx) le_rfl)
  have hwy := diff_c1 (contDiff_partialY (contDiff_dispW hdx) le_rfl)
  have hvx := diff_c1 (contDiff_partialX (contDiff_dispV hdx) le_rfl)
  have hvxy : partialY (partialX (dispV dx)) p =
      -(partialXY f p * partialY (dispW dx) p +
        partialY f p * partialX (partialY (dispW dx)) p) := by
    rw [← partialXY_def, ← partialX_partialY_eq_partialXY (contDiff_dispV hdx).contDiffAt,
      partialY_vy_eq hf hdx hiso]
    change partialX (-fun q ↦ partialY f q * partialY (dispW dx) q) p = _
    rw [partialX_neg, partialX_mul (hfy p) (hwy p),
      partialX_partialY_eq_partialXY hf.contDiffAt]
  rw [hP]
  change partialY (-fun q ↦ partialX (dispV dx) q + partialY f q * partialX (dispW dx) q) p = _
  rw [partialY_neg, partialY_add (hvx p) ((hfy p).fun_mul (hwx p)),
    partialY_mul (hfy p) (hwx p), hvxy, ← partialYY_def, ← partialXY_def,
    ← partialX_partialY_eq_partialXY (contDiff_dispW hdx).contDiffAt]
  ring

/-! ### Linearized Gauss curvature PDE and extrinsic first variation -/

/-- Hessian cofactor pairing
`f_{yy} w_{xx} - 2 f_{xy} w_{xy} + f_{xx} w_{yy}` of two planar functions `f, w : ℝ² → ℝ`. -/
@[nolint defsWithUnderscore]
def hessianCofactorPairing (f w : ℝ² → ℝ) (p : ℝ²) : ℝ :=
  partialYY f p * partialXX w p - 2 * partialXY f p * partialXY w p +
    partialXX f p * partialYY w p

/-- Unfolding identity for `hessianCofactorPairing`. -/
theorem hessianCofactorPairing_def (f w : ℝ² → ℝ) (p : ℝ²) :
    hessianCofactorPairing f w p =
      partialYY f p * partialXX w p - 2 * partialXY f p * partialXY w p +
        partialXX f p * partialYY w p := by rfl

/-- Symmetry of the Hessian cofactor pairing in its two function arguments. -/
theorem hessianCofactorPairing_comm (f w : ℝ² → ℝ) (p : ℝ²) :
    hessianCofactorPairing f w p = hessianCofactorPairing w f p := by
  rw [hessianCofactorPairing_def, hessianCofactorPairing_def]
  ring

/-- Linearized Gauss curvature PDE: for a `C³` surface `f` and a `C²` infinitesimal isometric
deflection `dx`, the Hessian cofactor pairing of `f` and `dispW dx` vanishes everywhere. -/
theorem hessianCofactorPairing_eq_zero {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hf : ContDiff ℝ 3 f) (hdx : ContDiff ℝ 2 dx)
    (hiso : IsIsometricDeflection f dx) (p : ℝ²) :
    hessianCofactorPairing f (dispW dx) p = 0 := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hP1 : ContDiff ℝ 1 (darbouxRot f dx) := contDiff_darbouxRot hf2 hdx
  have hfxx_c1 : ContDiff ℝ 1 (partialXX f) := by
    rw [show partialXX f = partialX (partialX f) from funext (partialXX_def f)]
    exact contDiff_partialX (contDiff_partialX hf (by norm_num)) le_rfl
  have hfxy_c1 : ContDiff ℝ 1 (partialXY f) := by
    rw [show partialXY f = partialY (partialX f) from funext (partialXY_def f)]
    exact contDiff_partialY (contDiff_partialX hf (by norm_num)) le_rfl
  have hfyy_c1 : ContDiff ℝ 1 (partialYY f) := by
    rw [show partialYY f = partialY (partialY f) from funext (partialYY_def f)]
    exact contDiff_partialY (contDiff_partialY hf (by norm_num)) le_rfl
  have hwx_c1 := contDiff_partialX (contDiff_dispW hdx) le_rfl
  have hwy_c1 := contDiff_partialY (contDiff_dispW hdx) le_rfl
  have hPx_c1 : ContDiff ℝ 1 (partialX (darbouxRot f dx)) := by
    rw [show partialX (darbouxRot f dx) = fun q ↦
        partialXX f q * partialY (dispW dx) q - partialXY f q * partialX (dispW dx) q from
      funext (partialX_darbouxRot hf2 hdx hiso)]
    exact (hfxx_c1.mul hwy_c1).sub (hfxy_c1.mul hwx_c1)
  have hPy_c1 : ContDiff ℝ 1 (partialY (darbouxRot f dx)) := by
    rw [show partialY (darbouxRot f dx) = fun q ↦
        partialXY f q * partialY (dispW dx) q - partialYY f q * partialX (dispW dx) q from
      funext (partialY_darbouxRot hf2 hdx hiso)]
    exact (hfxy_c1.mul hwy_c1).sub (hfyy_c1.mul hwx_c1)
  have hP2 : ContDiff ℝ 2 (darbouxRot f dx) :=
    contDiff_two_of_partials (diff_c1 hP1) hPx_c1 hPy_c1
  have hschwarz_P := partialX_partialY_eq_partialXY hP2.contDiffAt (x := p)
  rw [partialXY_def] at hschwarz_P
  have hLHS : partialX (partialY (darbouxRot f dx)) p =
      (partialX (partialXY f) p * partialY (dispW dx) p +
        partialXY f p * partialX (partialY (dispW dx)) p) -
      (partialX (partialYY f) p * partialX (dispW dx) p +
        partialYY f p * partialXX (dispW dx) p) := by
    rw [show partialY (darbouxRot f dx) = fun q ↦
        partialXY f q * partialY (dispW dx) q - partialYY f q * partialX (dispW dx) q from
      funext (partialY_darbouxRot hf2 hdx hiso)]
    rw [partialX_sub ((diff_c1 hfxy_c1 p).fun_mul (diff_c1 hwy_c1 p))
        ((diff_c1 hfyy_c1 p).fun_mul (diff_c1 hwx_c1 p)),
      partialX_mul (diff_c1 hfxy_c1 p) (diff_c1 hwy_c1 p),
      partialX_mul (diff_c1 hfyy_c1 p) (diff_c1 hwx_c1 p), ← partialXX_def]
  have hRHS : partialY (partialX (darbouxRot f dx)) p =
      (partialY (partialXX f) p * partialY (dispW dx) p +
        partialXX f p * partialYY (dispW dx) p) -
      (partialY (partialXY f) p * partialX (dispW dx) p +
        partialXY f p * partialXY (dispW dx) p) := by
    rw [show partialX (darbouxRot f dx) = fun q ↦
        partialXX f q * partialY (dispW dx) q - partialXY f q * partialX (dispW dx) q from
      funext (partialX_darbouxRot hf2 hdx hiso)]
    rw [partialY_sub ((diff_c1 hfxx_c1 p).fun_mul (diff_c1 hwy_c1 p))
        ((diff_c1 hfxy_c1 p).fun_mul (diff_c1 hwx_c1 p)),
      partialY_mul (diff_c1 hfxx_c1 p) (diff_c1 hwy_c1 p),
      partialY_mul (diff_c1 hfxy_c1 p) (diff_c1 hwx_c1 p), ← partialYY_def, ← partialXY_def]
  have hfxxy : partialX (partialXY f) p = partialY (partialXX f) p := by
    rw [show partialXY f = partialY (partialX f) from funext (partialXY_def f),
      partialX_partialY_eq_partialXY (contDiff_partialX hf (by norm_num)).contDiffAt,
      partialXY_def, show partialXX f = partialX (partialX f) from funext (partialXX_def f)]
  have hfxyy : partialX (partialYY f) p = partialY (partialXY f) p := by
    rw [show partialYY f = partialY (partialY f) from funext (partialYY_def f),
      partialX_partialY_eq_partialXY (contDiff_partialY hf (by norm_num)).contDiffAt,
      partialXY_def,
      show partialX (partialY f) = partialXY f from
        funext fun q ↦ partialX_partialY_eq_partialXY hf2.contDiffAt]
  have hwxy := partialX_partialY_eq_partialXY (contDiff_dispW hdx).contDiffAt (x := p)
  rw [hLHS, hRHS, hfxxy, hfxyy, hwxy] at hschwarz_P
  rw [hessianCofactorPairing_def]
  linarith

private lemma paramTangent_deflection_add {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {q : ℝ²}
    (hf : DifferentiableAt ℝ f q) (hdx : DifferentiableAt ℝ dx q) (t : ℝ) (i : Fin 2) :
    ParametricSurface.paramTangent (fun r ↦ TauCeti.graphImmersion f r + t • dx r) q i =
      ParametricSurface.paramTangent (TauCeti.graphImmersion f) q i +
        t • ParametricSurface.paramTangent dx q i := by
  have hf_imm : DifferentiableAt ℝ (TauCeti.graphImmersion f) q := by
    rw [show TauCeti.graphImmersion f =
        fun r ↦ horizontalIncl.toContinuousLinearMap r +
          f r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from
      funext (graphImmersion_eq_horizontalIncl_add f)]
    exact horizontalIncl.toContinuousLinearMap.differentiableAt.add (hf.smul_const _)
  have hsum : HasFDerivAt (fun r ↦ TauCeti.graphImmersion f r + t • dx r)
      (fderiv ℝ (TauCeti.graphImmersion f) q + t • fderiv ℝ dx q) q :=
    hf_imm.hasFDerivAt.add (hdx.hasFDerivAt.const_smul t)
  rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def,
    ParametricSurface.paramTangent_def, hsum.fderiv]
  rfl

private lemma differentiableAt_paramTangent {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (j : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ ParametricSurface.paramTangent σ q j) p := by
  simpa only [ParametricSurface.paramTangent_def] using
    (hσ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)).differentiableAt

private lemma paramSecondDeriv_deflection_add {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {p : ℝ²}
    (hf : ContDiff ℝ 2 f) (hdx : ContDiff ℝ 2 dx) (t : ℝ) (i j : Fin 2) :
    ParametricSurface.paramSecondDeriv (fun r ↦ TauCeti.graphImmersion f r + t • dx r) p i j =
      ParametricSurface.paramSecondDeriv (TauCeti.graphImmersion f) p i j +
        t • ParametricSurface.paramSecondDeriv dx p i j := by
  have hfun : (fun q ↦
      ParametricSurface.paramTangent (fun r ↦ TauCeti.graphImmersion f r + t • dx r) q j) =
      fun q ↦ ParametricSurface.paramTangent (TauCeti.graphImmersion f) q j +
        t • ParametricSurface.paramTangent dx q j :=
    funext fun q ↦ paramTangent_deflection_add (diff_c2 hf q) (diff_c2 hdx q) t j
  have hda := differentiableAt_paramTangent (contDiffAt_graphImmersion (hf.contDiffAt (x := p))) j
  have hdb := differentiableAt_paramTangent (hdx.contDiffAt (x := p)) j
  have hsum : HasFDerivAt
      (fun q ↦ ParametricSurface.paramTangent (TauCeti.graphImmersion f) q j +
        t • ParametricSurface.paramTangent dx q j)
      (fderiv ℝ (fun q ↦ ParametricSurface.paramTangent (TauCeti.graphImmersion f) q j) p +
        t • fderiv ℝ (fun q ↦ ParametricSurface.paramTangent dx q j) p) p :=
    hda.hasFDerivAt.add (hdb.hasFDerivAt.const_smul t)
  rw [ParametricSurface.paramSecondDeriv_def, ParametricSurface.paramSecondDeriv_def,
    ParametricSurface.paramSecondDeriv_def, hfun, hsum.fderiv]
  rfl

private lemma paramSecondDeriv_coord_eq {g : ℝ² → ℝ³} {p : ℝ²}
    (hg : ContDiff ℝ 2 g) (k : Fin 3) (i j : Fin 2) :
    ParametricSurface.paramSecondDeriv g p i j k =
      fderiv ℝ (fun q ↦ ParametricSurface.paramTangent g q j k) p
        (EuclideanSpace.single i 1) := by
  have hd := differentiableAt_paramTangent (hg.contDiffAt (x := p)) j
  have hcomp : HasFDerivAt (fun q ↦ ParametricSurface.paramTangent g q j k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp
        (fderiv ℝ (fun q ↦ ParametricSurface.paramTangent g q j) p)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p hd.hasFDerivAt
  rw [ParametricSurface.paramSecondDeriv_def, hcomp.fderiv]
  rfl

private lemma paramSecondDeriv_graphImmersion_coords {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiff ℝ 2 f) :
    ParametricSurface.paramSecondDeriv (TauCeti.graphImmersion f) p 0 0 =
        WithLp.toLp 2 ![0, 0, partialXX f p] ∧
      ParametricSurface.paramSecondDeriv (TauCeti.graphImmersion f) p 0 1 =
        WithLp.toLp 2 ![0, 0, partialXY f p] ∧
      ParametricSurface.paramSecondDeriv (TauCeti.graphImmersion f) p 1 1 =
        WithLp.toLp 2 ![0, 0, partialYY f p] := by
  have htan0 : ∀ q, ParametricSurface.paramTangent (TauCeti.graphImmersion f) q 0 =
      WithLp.toLp 2 ![1, 0, partialX f q] :=
    fun q ↦ paramTangent_graphImmersion_zero (diff_c2 hf q)
  have htan1 : ∀ q, ParametricSurface.paramTangent (TauCeti.graphImmersion f) q 1 =
      WithLp.toLp 2 ![0, 1, partialY f q] :=
    fun q ↦ paramTangent_graphImmersion_one (diff_c2 hf q)
  have hcf : ContDiff ℝ 2 (TauCeti.graphImmersion f) := by
    rw [show TauCeti.graphImmersion f =
        fun q ↦ horizontalIncl.toContinuousLinearMap q +
          f q • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from
      funext (graphImmersion_eq_horizontalIncl_add f)]
    exact horizontalIncl.toContinuousLinearMap.contDiff.add (hf.smul contDiff_const)
  have hc00 : (fun q ↦ ParametricSurface.paramTangent (TauCeti.graphImmersion f) q 0 0) =
      fun _ ↦ 1 := funext fun q ↦ by rw [htan0]; rfl
  have hc01 : (fun q ↦ ParametricSurface.paramTangent (TauCeti.graphImmersion f) q 0 1) =
      fun _ ↦ 0 := funext fun q ↦ by rw [htan0]; rfl
  have hc02 : (fun q ↦ ParametricSurface.paramTangent (TauCeti.graphImmersion f) q 0 2) =
      partialX f := funext fun q ↦ by rw [htan0]; rfl
  have hc10 : (fun q ↦ ParametricSurface.paramTangent (TauCeti.graphImmersion f) q 1 0) =
      fun _ ↦ 0 := funext fun q ↦ by rw [htan1]; rfl
  have hc11 : (fun q ↦ ParametricSurface.paramTangent (TauCeti.graphImmersion f) q 1 1) =
      fun _ ↦ 1 := funext fun q ↦ by rw [htan1]; rfl
  have hc12 : (fun q ↦ ParametricSurface.paramTangent (TauCeti.graphImmersion f) q 1 2) =
      partialY f := funext fun q ↦ by rw [htan1]; rfl
  refine ⟨ext_three ?_ ?_ ?_, ext_three ?_ ?_ ?_, ext_three ?_ ?_ ?_⟩
  · rw [paramSecondDeriv_coord_eq hcf 0 0 0, hc00, ← partialX_def, partialX_const]; rfl
  · rw [paramSecondDeriv_coord_eq hcf 1 0 0, hc01, ← partialX_def, partialX_const]; rfl
  · rw [paramSecondDeriv_coord_eq hcf 2 0 0, hc02, ← partialX_def, ← partialXX_def]; rfl
  · rw [paramSecondDeriv_coord_eq hcf 0 0 1, hc10, ← partialX_def, partialX_const]; rfl
  · rw [paramSecondDeriv_coord_eq hcf 1 0 1, hc11, ← partialX_def, partialX_const]; rfl
  · rw [paramSecondDeriv_coord_eq hcf 2 0 1, hc12, ← partialX_def,
      partialX_partialY_eq_partialXY hf.contDiffAt]; rfl
  · rw [paramSecondDeriv_coord_eq hcf 0 1 1, hc10, ← partialY_def, partialY_const]; rfl
  · rw [paramSecondDeriv_coord_eq hcf 1 1 1, hc11, ← partialY_def, partialY_const]; rfl
  · rw [paramSecondDeriv_coord_eq hcf 2 1 1, hc12, ← partialY_def, ← partialYY_def]; rfl

private lemma paramSecondDeriv_dx_coords {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {p : ℝ²}
    (hf : ContDiff ℝ 2 f) (hdx : ContDiff ℝ 2 dx) (hiso : IsIsometricDeflection f dx) :
    let w := dispW dx
    (ParametricSurface.paramSecondDeriv dx p 0 0 = WithLp.toLp 2
      ![-(partialXX f p * partialX w p + partialX f p * partialXX w p),
        -(partialXX f p * partialY w p + partialY f p * partialXX w p), partialXX w p]) ∧
    (ParametricSurface.paramSecondDeriv dx p 0 1 = WithLp.toLp 2
      ![-(partialXY f p * partialX w p + partialX f p * partialXY w p),
        -(partialXY f p * partialY w p + partialY f p * partialXY w p), partialXY w p]) ∧
    (ParametricSurface.paramSecondDeriv dx p 1 1 = WithLp.toLp 2
      ![-(partialYY f p * partialX w p + partialX f p * partialYY w p),
        -(partialYY f p * partialY w p + partialY f p * partialYY w p), partialYY w p]) := by
  have htan0 : ∀ q, ParametricSurface.paramTangent dx q 0 =
      WithLp.toLp 2 ![partialX (dispU dx) q, partialX (dispV dx) q, partialX (dispW dx) q] :=
    fun q ↦ paramTangent_zero_eq_partials (diff_c2 hdx q)
  have htan1 : ∀ q, ParametricSurface.paramTangent dx q 1 =
      WithLp.toLp 2 ![partialY (dispU dx) q, partialY (dispV dx) q, partialY (dispW dx) q] :=
    fun q ↦ paramTangent_one_eq_partials (diff_c2 hdx q)
  have hc00 : (fun q ↦ ParametricSurface.paramTangent dx q 0 0) = partialX (dispU dx) :=
    funext fun q ↦ by rw [htan0]; rfl
  have hc01 : (fun q ↦ ParametricSurface.paramTangent dx q 0 1) = partialX (dispV dx) :=
    funext fun q ↦ by rw [htan0]; rfl
  have hc02 : (fun q ↦ ParametricSurface.paramTangent dx q 0 2) = partialX (dispW dx) :=
    funext fun q ↦ by rw [htan0]; rfl
  have hc10 : (fun q ↦ ParametricSurface.paramTangent dx q 1 0) = partialY (dispU dx) :=
    funext fun q ↦ by rw [htan1]; rfl
  have hc11 : (fun q ↦ ParametricSurface.paramTangent dx q 1 1) = partialY (dispV dx) :=
    funext fun q ↦ by rw [htan1]; rfl
  have hc12 : (fun q ↦ ParametricSurface.paramTangent dx q 1 2) = partialY (dispW dx) :=
    funext fun q ↦ by rw [htan1]; rfl
  have hfx := diff_c1 (contDiff_partialX hf le_rfl)
  have hfy := diff_c1 (contDiff_partialY hf le_rfl)
  have hwx := diff_c1 (contDiff_partialX (contDiff_dispW hdx) le_rfl)
  have hwy := diff_c1 (contDiff_partialY (contDiff_dispW hdx) le_rfl)
  have hux_eq := partialX_ux_eq hf hdx hiso
  have hvy_eq := partialY_vy_eq hf hdx hiso
  have huy_eq : partialY (dispU dx) =
      fun q ↦ darbouxRot f dx q - partialX f q * partialY (dispW dx) q := by
    funext q; rw [darbouxRot_def]; ring
  have hvx_eq : partialX (dispV dx) =
      fun q ↦ -darbouxRot f dx q - partialY f q * partialX (dispW dx) q := by
    funext q; rw [darbouxRot_eq_neg (diff_c2 hf) (diff_c2 hdx) hiso q]; ring
  have hP := diff_c1 (contDiff_darbouxRot hf hdx)
  have hPx := partialX_darbouxRot hf hdx hiso p
  have hPy := partialY_darbouxRot hf hdx hiso p
  have hwxy := partialX_partialY_eq_partialXY (contDiff_dispW hdx).contDiffAt (x := p)
  have hfxy := partialX_partialY_eq_partialXY hf.contDiffAt (x := p)
  refine ⟨ext_three ?_ ?_ ?_, ext_three ?_ ?_ ?_, ext_three ?_ ?_ ?_⟩
  · rw [paramSecondDeriv_coord_eq hdx 0 0 0, hc00, ← partialX_def, hux_eq]
    change partialX (-fun q ↦ partialX f q * partialX (dispW dx) q) p = _
    rw [partialX_neg, partialX_mul (hfx p) (hwx p), ← partialXX_def, ← partialXX_def]; rfl
  · rw [paramSecondDeriv_coord_eq hdx 1 0 0, hc01, ← partialX_def, hvx_eq]
    change partialX (fun q ↦ (-darbouxRot f dx q) - partialY f q * partialX (dispW dx) q) p = _
    rw [partialX_sub (hP p).fun_neg ((hfy p).fun_mul (hwx p)),
      show (fun q ↦ -darbouxRot f dx q) = -darbouxRot f dx from rfl,
      partialX_neg, hPx, partialX_mul (hfy p) (hwx p), hfxy, ← partialXX_def]; dsimp; ring
  · rw [paramSecondDeriv_coord_eq hdx 2 0 0, hc02, ← partialX_def, ← partialXX_def]; rfl
  · rw [paramSecondDeriv_coord_eq hdx 0 0 1, hc10, ← partialX_def, huy_eq]
    change partialX (fun q ↦ darbouxRot f dx q - partialX f q * partialY (dispW dx) q) p = _
    rw [partialX_sub (hP p) ((hfx p).fun_mul (hwy p)), hPx, partialX_mul (hfx p) (hwy p),
      ← partialXX_def, hwxy]; dsimp; ring
  · rw [paramSecondDeriv_coord_eq hdx 1 0 1, hc11, ← partialX_def, hvy_eq]
    change partialX (-fun q ↦ partialY f q * partialY (dispW dx) q) p = _
    rw [partialX_neg, partialX_mul (hfy p) (hwy p), hfxy, hwxy]; rfl
  · rw [paramSecondDeriv_coord_eq hdx 2 0 1, hc12, ← partialX_def, hwxy]; rfl
  · rw [paramSecondDeriv_coord_eq hdx 0 1 1, hc10, ← partialY_def, huy_eq]
    change partialY (fun q ↦ darbouxRot f dx q - partialX f q * partialY (dispW dx) q) p = _
    rw [partialY_sub (hP p) ((hfx p).fun_mul (hwy p)), hPy, partialY_mul (hfx p) (hwy p),
      ← partialXY_def, ← partialYY_def]; dsimp; ring
  · rw [paramSecondDeriv_coord_eq hdx 1 1 1, hc11, ← partialY_def, hvy_eq]
    change partialY (-fun q ↦ partialY f q * partialY (dispW dx) q) p = _
    rw [partialY_neg, partialY_mul (hfy p) (hwy p), ← partialYY_def, ← partialYY_def]; rfl
  · rw [paramSecondDeriv_coord_eq hdx 2 1 1, hc12, ← partialY_def, ← partialYY_def]; rfl

/-- First variation of Gaussian curvature under an arbitrary `C²` infinitesimal isometric
deflection `dx`: the derivative at `t = 0` of `K(X_f + t • dx)` equals
`hessianCofactorPairing f (dispW dx) p / (1 + graphGradSq f p)`. -/
theorem hasDerivAt_gaussCurvature_deflection_eq {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hf : ContDiff ℝ 2 f) (hdx : ContDiff ℝ 2 dx)
    (hiso : IsIsometricDeflection f dx) (p : ℝ²) :
    HasDerivAt
      (fun t : ℝ ↦
        ParametricSurface.gaussCurvature (fun q ↦ TauCeti.graphImmersion f q + t • dx q) p)
      (hessianCofactorPairing f (dispW dx) p / (1 + graphGradSq f p)) 0 := by
  let σ : ℝ → ℝ² → ℝ³ := fun t q ↦ TauCeti.graphImmersion f q + t • dx q
  let a₀ := ParametricSurface.paramTangent (TauCeti.graphImmersion f) p 0
  let a₁ := ParametricSurface.paramTangent (TauCeti.graphImmersion f) p 1
  let b₀ := ParametricSurface.paramTangent dx p 0
  let b₁ := ParametricSurface.paramTangent dx p 1
  let N₀ := ParametricSurface.normalCross (TauCeti.graphImmersion f) p
  let N₁ : ℝ³ := WithLp.toLp 2 (WithLp.ofLp a₀ ⨯₃ WithLp.ofLp b₁ + WithLp.ofLp b₀ ⨯₃ WithLp.ofLp a₁)
  let N₂ : ℝ³ := WithLp.toLp 2 (WithLp.ofLp b₀ ⨯₃ WithLp.ofLp b₁)
  have hnc_eq : ∀ t : ℝ, ParametricSurface.normalCross (σ t) p = N₀ + t • N₁ + t ^ 2 • N₂ := by
    intro t
    rw [ParametricSurface.normalCross_def,
      paramTangent_deflection_add (diff_c2 hf p) (diff_c2 hdx p) t 0,
      paramTangent_deflection_add (diff_c2 hf p) (diff_c2 hdx p) t 1]
    ext k; fin_cases k <;>
      dsimp only [N₀, N₁, N₂, ParametricSurface.normalCross_def, a₀, a₁, b₀, b₁] <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.add_apply,
        cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk] <;>
      ring
  have hnc_poly : HasDerivAt (fun t : ℝ ↦ ParametricSurface.normalCross (σ t) p) N₁ 0 := by
    rw [show (fun t : ℝ ↦ ParametricSurface.normalCross (σ t) p) =
        fun t ↦ N₀ + t • N₁ + t ^ 2 • N₂ from funext hnc_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ N₀ + t • N₁) N₁ 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const N₁).const_add N₀
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 • N₂) 0 0 := by
      convert (hasDerivAt_pow 2 (0 : ℝ)).smul_const N₂ using 1; norm_num
    simpa only [add_zero] using h1.fun_add h2
  have hnc_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ParametricSurface.normalCross (σ t) p ≠ 0 :=
    hnc_poly.continuousAt.eventually_ne (by
      simpa [σ, N₀] using normalCross_graphImmersion_ne_zero (diff_c2 hf p))
  let L : Fin 2 → Fin 2 → ℝ → ℝ := fun i j t ↦
    ⟪ParametricSurface.paramSecondDeriv (σ t) p i j, ParametricSurface.normalCross (σ t) p⟫_ℝ
  let D : ℝ → ℝ := fun t ↦ ‖ParametricSurface.normalCross (σ t) p‖ ^ 4
  have hL_deriv : ∀ i j : Fin 2,
      HasDerivAt (L i j)
        (⟪ParametricSurface.paramSecondDeriv dx p i j, N₀⟫_ℝ +
          ⟪ParametricSurface.paramSecondDeriv (TauCeti.graphImmersion f) p i j, N₁⟫_ℝ) 0 := by
    intro i j
    have hsd : HasDerivAt (fun t : ℝ ↦ ParametricSurface.paramSecondDeriv (σ t) p i j)
        (ParametricSurface.paramSecondDeriv dx p i j) 0 := by
      rw [show (fun t : ℝ ↦ ParametricSurface.paramSecondDeriv (σ t) p i j) =
          fun t ↦ ParametricSurface.paramSecondDeriv (TauCeti.graphImmersion f) p i j +
            t • ParametricSurface.paramSecondDeriv dx p i j from
        funext fun t ↦ paramSecondDeriv_deflection_add hf hdx t i j]
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const
          (ParametricSurface.paramSecondDeriv dx p i j)).const_add
          (ParametricSurface.paramSecondDeriv (TauCeti.graphImmersion f) p i j)
    have h0_sd : ParametricSurface.paramSecondDeriv (σ 0) p i j =
        ParametricSurface.paramSecondDeriv (TauCeti.graphImmersion f) p i j := by
      rw [paramSecondDeriv_deflection_add hf hdx 0 i j, zero_smul, add_zero]
    have h0_nc : ParametricSurface.normalCross (σ 0) p = N₀ := by rw [hnc_eq 0]; simp
    convert hsd.inner ℝ hnc_poly using 1
    rw [h0_sd, h0_nc, real_inner_comm]; ring
  have hD_deriv : HasDerivAt D 0 0 := by
    have hff : ∀ i j : Fin 2,
        HasDerivAt (fun t : ℝ ↦ ParametricSurface.firstFundForm (σ t) p i j) 0 0 := by
      intro i j
      have h := hasDerivAt_firstFundForm_deflection (diff_c2 hf p) (diff_c2 hdx p) i j
      obtain ⟨h11, h22, h12⟩ := (isIsometricDeflection_iff f dx).mp hiso p
      have hzero : 2 * infStrainMatrix f dx p i j = 0 := by
        fin_cases i <;> fin_cases j <;>
          simp only [infStrainMatrix_def, Fin.zero_eta, Fin.mk_one, symm2x2_zero_zero,
            symm2x2_zero_one, symm2x2_one_zero, symm2x2_one_one] <;> linarith
      rwa [hzero] at h
    have hdet : HasDerivAt (fun t : ℝ ↦ (ParametricSurface.firstFundForm (σ t) p).det) 0 0 := by
      simp_rw [Matrix.det_fin_two]
      simpa using ((hff 0 0).fun_mul (hff 1 1)).fun_sub ((hff 0 1).fun_mul (hff 1 0))
    rw [show D = fun t : ℝ ↦ (ParametricSurface.firstFundForm (σ t) p).det ^ 2 from
      funext fun t ↦ by
        dsimp only [D]; rw [ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross]; ring]
    simpa using hdet.fun_pow 2
  have hN₀ : N₀ = WithLp.toLp 2 ![-partialX f p, -partialY f p, 1] :=
    normalCross_graphImmersion (diff_c2 hf p)
  have hN₁_z : N₁ 2 = partialX (dispU dx) p + partialY (dispV dx) p := by
    have ha0 := paramTangent_graphImmersion_zero (diff_c2 hf p)
    have ha1 := paramTangent_graphImmersion_one (diff_c2 hf p)
    have hb0 := paramTangent_zero_eq_partials (diff_c2 hdx p)
    have hb1 := paramTangent_one_eq_partials (diff_c2 hdx p)
    change (WithLp.ofLp a₀ ⨯₃ WithLp.ofLp b₁) 2 + (WithLp.ofLp b₀ ⨯₃ WithLp.ofLp a₁) 2 = _
    dsimp only [a₀, a₁, b₀, b₁]
    rw [ha0, ha1, hb0, hb1, cross_z, cross_z]
    ring
  have hux := congrFun (partialX_ux_eq hf hdx hiso) p
  have hvy := congrFun (partialY_vy_eq hf hdx hiso) p
  have hsd_f := paramSecondDeriv_graphImmersion_coords hf (p := p)
  have hsd_dx := paramSecondDeriv_dx_coords hf hdx hiso (p := p)
  have hL0 : ∀ i j, L i j 0 =
      ⟪ParametricSurface.paramSecondDeriv (TauCeti.graphImmersion f) p i j, N₀⟫_ℝ := fun i j ↦ by
    dsimp only [L]
    rw [paramSecondDeriv_deflection_add hf hdx 0 i j, zero_smul, add_zero, hnc_eq 0, zero_smul,
      zero_pow two_ne_zero, zero_smul, add_zero, add_zero]
  have hL00_0 : L 0 0 0 = partialXX f p := by
    rw [hL0, hsd_f.1, hN₀, inner_toLp_three]; ring
  have hL01_0 : L 0 1 0 = partialXY f p := by
    rw [hL0, hsd_f.2.1, hN₀, inner_toLp_three]; ring
  have hL11_0 : L 1 1 0 = partialYY f p := by
    rw [hL0, hsd_f.2.2, hN₀, inner_toLp_three]; ring
  have hL00_d : HasDerivAt (L 0 0) ((1 + graphGradSq f p) * partialXX (dispW dx) p) 0 := by
    convert hL_deriv 0 0 using 1
    rw [hsd_dx.1, hsd_f.1, hN₀, inner_toLp_three, inner_z_basis_left, hN₁_z, hux, hvy,
      graphGradSq_def]; ring
  have hL01_d : HasDerivAt (L 0 1) ((1 + graphGradSq f p) * partialXY (dispW dx) p) 0 := by
    convert hL_deriv 0 1 using 1
    rw [hsd_dx.2.1, hsd_f.2.1, hN₀, inner_toLp_three, inner_z_basis_left, hN₁_z, hux, hvy,
      graphGradSq_def]; ring
  have hL11_d : HasDerivAt (L 1 1) ((1 + graphGradSq f p) * partialYY (dispW dx) p) 0 := by
    convert hL_deriv 1 1 using 1
    rw [hsd_dx.2.2, hsd_f.2.2, hN₀, inner_toLp_three, inner_z_basis_left, hN₁_z, hux, hvy,
      graphGradSq_def]; ring
  have hnum_d : HasDerivAt (fun t : ℝ ↦ L 0 0 t * L 1 1 t - L 0 1 t ^ 2)
      ((1 + graphGradSq f p) * hessianCofactorPairing f (dispW dx) p) 0 := by
    convert (hL00_d.mul hL11_d).sub (hL01_d.pow 2) using 1
    rw [hL00_0, hL01_0, hL11_0, hessianCofactorPairing_def]; ring
  have hD_0 : D 0 = (1 + graphGradSq f p) ^ 2 := by
    dsimp only [D]
    rw [show ParametricSurface.normalCross (σ 0) p = N₀ from by rw [hnc_eq 0]; simp,
      show ‖N₀‖ ^ 4 = (‖N₀‖ ^ 2) ^ 2 by ring,
      ← ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross,
      det_firstFundForm_graphImmersion (diff_c2 hf p)]
  have hG_pos : 0 < 1 + graphGradSq f p := by linarith [graphGradSq_nonneg f p]
  have hdiv : HasDerivAt (fun t : ℝ ↦ (L 0 0 t * L 1 1 t - L 0 1 t ^ 2) / D t)
      (hessianCofactorPairing f (dispW dx) p / (1 + graphGradSq f p)) 0 := by
    convert hnum_d.div hD_deriv (by rw [hD_0]; positivity) using 1
    rw [hD_0]; field_simp [hG_pos.ne']; ring
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [hnc_ev] with t ht
  have hσ_c2 : ContDiffAt ℝ 2 (σ t) p :=
    (contDiffAt_graphImmersion hf.contDiffAt).add (hdx.contDiffAt.const_smul t)
  have hL10 : L 1 0 t = L 0 1 t := by
    dsimp only [L]; rw [ParametricSurface.paramSecondDeriv_comm hσ_c2 1 0]
  have hII_det : (ParametricSurface.secondFundFormMat (σ t) p).det =
      (‖ParametricSurface.normalCross (σ t) p‖⁻¹) ^ 2 * (L 0 0 t * L 1 1 t - L 0 1 t ^ 2) := by
    rw [Matrix.det_fin_two]
    simp only [ParametricSurface.secondFundFormMat_apply, ParametricSurface.unitNormal_def,
      real_inner_smul_right]
    dsimp only [L] at hL10 ⊢; rw [hL10]; ring
  rw [ParametricSurface.gaussCurvature_eq_det_div ht, hII_det,
    ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross]
  have hn_ne : ‖ParametricSurface.normalCross (σ t) p‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  dsimp only [D]; field_simp [hn_ne]

/-- For a `C³` surface `f` and a `C²` infinitesimal isometric deflection `dx`, the first
variation of Gaussian curvature at `t = 0` vanishes everywhere. -/
theorem hasDerivAt_gaussCurvature_deflection {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hf : ContDiff ℝ 3 f) (hdx : ContDiff ℝ 2 dx)
    (hiso : IsIsometricDeflection f dx) (p : ℝ²) :
    HasDerivAt
      (fun t : ℝ ↦
        ParametricSurface.gaussCurvature (fun q ↦ TauCeti.graphImmersion f q + t • dx q) p)
      0 0 := by
  have h := hasDerivAt_gaussCurvature_deflection_eq (hf.of_le (by norm_num)) hdx hiso p
  rwa [hessianCofactorPairing_eq_zero hf hdx hiso p, zero_div] at h

end

end Papers.arxiv_2511_00223
