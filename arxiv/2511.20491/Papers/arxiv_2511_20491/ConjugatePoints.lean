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

public import PaperLib.Geometry.Riemannian.ConjugateIndex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2511_20491.ExponentialMap

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Conjugate Points of Left-Invariant Riemannian Metrics on the Heisenberg Group

Formalization of Section 4 (Proposition 1, lines 192–204) of Yu. Sachkov,
*"Family of Riemannian problems on the Heisenberg group"* (`arXiv:2511.20491v1`): Cartesian and
spherical Jacobian determinants of the Riemannian exponential map, non-degeneracy on
`cartSlabSet ε = {v | |v₃| < 2π ε²}`, and **Proposition 1** (*Предложение 1*) computing
`TauCeti.Manifold.firstConjugateTime` and the conjugate point `expEpsCircle_conjTime`.

## Main declarations

- `jacobianFactor`, `jacobianFactor_neg`, `fderiv_cartExpEps_apply`,
  `det_fderiv_cartExpEps_of_v3_eq_zero`, `det_fderiv_cartExpEps_of_horiz_eq_zero`,
  `det_fderiv_cartExpEps_of_v3_ne_zero`, `det_fderiv_expEps`.
- `cartSlabSet`, `det_fderiv_cartExpEps_pos_of_abs_lt`,
  `isLocalDiffeomorphOn_cartExpEps_cartSlabSet`,
  `injective_mfderiv_riemannianExp_heisenbergSpace_of_abs_lt`.
- `unitTangentVec`, `firstConjugateTime_prop_conj`,
  `firstConjugateTime_unitTangentVec_of_sin_ne_zero`, `firstConjugateTime_unitTangentVec_zero`,
  `firstConjugateTime_unitTangentVec_eq_div`, `expEpsCircle_conjTime`.

## Source correspondence

- `riem_heis.tex`, Section 4 (Proposition 1 / *Предложение 1*).

## Formalization notes

- The displayed spherical Jacobian prints `ε⁴ cos θ / sin⁴ θ` instead of `ε³ cos θ / sin⁴ θ`
  (`det_fderiv_expEps`, `spherical_jacobian_ne_eps_pow_four`); Proposition 1 omits `sign(sin θ)`
  on the conjugate `z`-coordinate for `θ ∈ (-π/2, 0)` (`expEpsCircle_conjTime`,
  `expEpsCircle_conjTime_ne_unsigned_of_neg`).
-/

public section

open Bundle Filter Function Manifold Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2511_20491

/-! ### 1. Jacobian Factor and Trigonometric Inequalities -/

/-- Dimensionless Jacobian factor `f(θ, τ) = 2(cos τ - 1) + τ sin τ cos² θ`. -/
@[nolint defsWithUnderscore]
def jacobianFactor (θ τ : ℝ) : ℝ := 2 * (Real.cos τ - 1) + τ * Real.sin τ * Real.cos θ ^ 2

theorem jacobianFactor_def (θ τ : ℝ) :
    jacobianFactor θ τ = 2 * (Real.cos τ - 1) + τ * Real.sin τ * Real.cos θ ^ 2 := by rfl

@[simp] theorem jacobianFactor_zero_right (θ : ℝ) : jacobianFactor θ 0 = 0 := by
  simp [jacobianFactor_def]

@[simp] theorem jacobianFactor_neg_right (θ τ : ℝ) :
    jacobianFactor θ (-τ) = jacobianFactor θ τ := by simp [jacobianFactor_def]

/-- Trigonometric bound `s * cos s < sin s` for all `s ∈ (0, π)`. -/
theorem mul_cos_lt_sin_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo 0 Real.pi) :
    s * Real.cos s < Real.sin s := by
  let g : ℝ → ℝ := fun u ↦ u * Real.cos u - Real.sin u
  have hg_deriv : ∀ u, HasDerivAt g (-u * Real.sin u) u := fun u ↦
    (((hasDerivAt_id u).mul (Real.hasDerivAt_cos u)).sub
      (Real.hasDerivAt_sin u)).congr_deriv (by dsimp only [id]; ring)
  have hanti : StrictAntiOn g (Icc 0 s) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 s) (by dsimp [g]; fun_prop) fun u hu ↦ ?_
    rw [interior_Icc] at hu; rw [(hg_deriv u).deriv]
    nlinarith [hu.1, Real.sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans hs.2)]
  have hlt := hanti (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1
  dsimp [g] at hlt; simp only [zero_mul, Real.sin_zero, sub_zero] at hlt; linarith

/-- Strict negativity `2(cos τ - 1) + τ sin τ < 0` on `0 < |τ| < 2π`. -/
theorem two_mul_cos_sub_one_add_mul_sin_neg {τ : ℝ} (hτ : |τ| ∈ Ioo 0 (2 * Real.pi)) :
    2 * (Real.cos τ - 1) + τ * Real.sin τ < 0 := by
  have heven : 2 * (Real.cos τ - 1) + τ * Real.sin τ =
      2 * (Real.cos |τ| - 1) + |τ| * Real.sin |τ| := by
    rcases le_or_gt 0 τ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.cos_neg, Real.sin_neg]; ring
  set s := |τ| / 2
  have hs : s ∈ Ioo 0 Real.pi := ⟨by dsimp [s]; linarith [hτ.1], by dsimp [s]; linarith [hτ.2]⟩
  have hsin_pos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  rw [heven, show |τ| = 2 * s by dsimp [s]; ring,
    show Real.cos (2 * s) - 1 = -2 * Real.sin s ^ 2 by
      linarith [Real.cos_two_mul' s, Real.cos_sq_add_sin_sq s], Real.sin_two_mul,
    show 2 * (-2 * Real.sin s ^ 2) + 2 * s * (2 * Real.sin s * Real.cos s) =
      4 * Real.sin s * (s * Real.cos s - Real.sin s) by ring]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (mul_cos_lt_sin_of_mem_Ioo hs))

/-- Strict negativity `jacobianFactor θ τ < 0` for all `θ : ℝ` and `0 < |τ| < 2π`. -/
theorem jacobianFactor_neg {θ τ : ℝ} (hτ : |τ| ∈ Ioo 0 (2 * Real.pi)) :
    jacobianFactor θ τ < 0 := by
  rw [jacobianFactor_def]
  set s := |τ| / 2
  have hs : s ∈ Ioo 0 Real.pi := ⟨by dsimp [s]; linarith [hτ.1], by dsimp [s]; linarith [hτ.2]⟩
  have hA : 2 * (Real.cos τ - 1) < 0 := by
    rw [← Real.cos_abs, show |τ| = 2 * s by dsimp [s]; ring,
      show Real.cos (2 * s) - 1 = -2 * Real.sin s ^ 2 by
        linarith [Real.cos_two_mul' s, Real.cos_sq_add_sin_sq s]]
    nlinarith [sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)]
  rw [show 2 * (Real.cos τ - 1) + τ * Real.sin τ * Real.cos θ ^ 2 =
      (1 - Real.cos θ ^ 2) * (2 * (Real.cos τ - 1)) +
        Real.cos θ ^ 2 * (2 * (Real.cos τ - 1) + τ * Real.sin τ) by ring]
  rcases eq_or_lt_of_le (sq_nonneg (Real.cos θ)) with hc_eq | hc_pos
  · rw [← hc_eq]; linarith
  · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.cos_sq_le_one θ)) hA.le,
      mul_neg_of_pos_of_neg hc_pos (two_mul_cos_sub_one_add_mul_sin_neg hτ)]

@[simp] theorem jacobianFactor_two_pi (θ : ℝ) : jacobianFactor θ (2 * Real.pi) = 0 := by
  simp [jacobianFactor_def]

/-- Vanishing of `jacobianFactor` at `τ = -2π`. -/
theorem jacobianFactor_neg_two_pi (θ : ℝ) : jacobianFactor θ (-2 * Real.pi) = 0 := by simp

/-! ### 2. Cartesian and Spherical Jacobian Determinants -/

private lemma deriv_sinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    deriv Real.sinc x = (x * Real.cos x - Real.sin x) / x ^ 2 := by
  have hev : Real.sinc =ᶠ[𝓝 x] fun y ↦ Real.sin y / y :=
    Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hx) fun y hy ↦ Real.sinc_of_ne_zero hy
  have hd : HasDerivAt (fun y : ℝ ↦ Real.sin y / y) _ x :=
    (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx
  rw [hev.deriv_eq, hd.deriv]; ring

private lemma deriv_cosSubOneDiv_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    deriv cosSubOneDiv x = (-x * Real.sin x - (Real.cos x - 1)) / x ^ 2 := by
  have hev : cosSubOneDiv =ᶠ[𝓝 x] fun y ↦ (Real.cos y - 1) / y :=
    Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hx) fun y hy ↦ cosSubOneDiv_of_ne_zero hy
  have hd : HasDerivAt (fun y : ℝ ↦ (Real.cos y - 1) / y) _ x :=
    ((Real.hasDerivAt_cos x).sub_const 1).div (hasDerivAt_id x) hx
  rw [hev.deriv_eq, hd.deriv]; ring

private lemma deriv_subSinDivSq_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    deriv subSinDivSq x = ((1 - Real.cos x) * x - 2 * (x - Real.sin x)) / x ^ 3 := by
  have hev : subSinDivSq =ᶠ[𝓝 x] fun y ↦ (y - Real.sin y) / y ^ 2 :=
    Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hx) fun y hy ↦ subSinDivSq_of_ne_zero hy
  have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hd : HasDerivAt (fun y : ℝ ↦ (y - Real.sin y) / y ^ 2) _ x :=
    ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).div hp2 (pow_ne_zero 2 hx)
  rw [hev.deriv_eq, hd.deriv]; dsimp only [Pi.sub_apply, id]; field_simp [hx]

private lemma cos_le_taylor_four {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let g : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24)
  have hg_anti : AntitoneOn g (Icc 0 x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x) (by dsimp [g]; fun_prop)
      (by dsimp [g]; exact Differentiable.differentiableOn (by fun_prop)) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt g (-Real.sin t - (0 - t + t ^ 3 / 6)) t :=
      (Real.hasDerivAt_cos t).sub (((hasDerivAt_const t (1 : ℝ)).sub
        (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))).add
        (((hasDerivAt_pow 4 t).div_const 24).congr_deriv (by ring)))
    rw [hd.deriv]; linarith [Real.sin_ge_sub_cube ht.1.le]
  have hle := hg_anti (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  dsimp [g] at hle; norm_num at hle; linarith

private lemma sub_sin_ge_taylor_five {x : ℝ} (hx : 0 ≤ x) :
    x ^ 3 / 6 - x ^ 5 / 120 ≤ x - Real.sin x := by
  let h : ℝ → ℝ := fun t ↦ (t - Real.sin t) - (t ^ 3 / 6 - t ^ 5 / 120)
  have hh_mono : MonotoneOn h (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (by dsimp [h]; fun_prop)
      (by dsimp [h]; exact Differentiable.differentiableOn (by fun_prop)) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt h ((1 - Real.cos t) - (t ^ 2 / 2 - t ^ 4 / 24)) t :=
      ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).sub
        ((((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)).sub
          (((hasDerivAt_pow 5 t).div_const 120).congr_deriv (by ring)))
    rw [hd.deriv]; linarith [cos_le_taylor_four ht.1.le]
  have hle := hh_mono (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  dsimp [h] at hle; norm_num at hle; linarith

private lemma deriv_subSinDivSq_zero : deriv subSinDivSq 0 = 1 / 6 := by
  have habs_eq : ∀ {x : ℝ}, x ≠ 0 → subSinDivSq x / x = (|x| - Real.sin |x|) / |x| ^ 3 := by
    intro x hx; rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · rw [abs_of_neg hneg, subSinDivSq_of_ne_zero hx, Real.sin_neg]; field_simp [hx]; ring
    · exact absurd rfl hx
    · rw [abs_of_pos hpos, subSinDivSq_of_ne_zero hx]; field_simp [hx]
  refine HasDerivAt.deriv (hasDerivAt_iff_tendsto_slope.mpr ?_)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun x : ℝ ↦ 1 / 6 - x ^ 2 / 120) (h := fun _ : ℝ ↦ (1 / 6 : ℝ))
    (by simpa using ((by fun_prop : Continuous fun x : ℝ ↦ 1 / 6 - x ^ 2 / 120).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
    (Filter.eventually_of_mem (self_mem_nhdsWithin (a := (0 : ℝ))) fun x hx ↦ ?_)
    (Filter.eventually_of_mem (self_mem_nhdsWithin (a := (0 : ℝ))) fun x hx ↦ ?_)
  · have hpos : 0 < |x| := abs_pos.mpr hx
    rw [slope_def_field, subSinDivSq_zero, sub_zero, sub_zero, habs_eq hx, ← sq_abs,
      le_div_iff₀ (pow_pos hpos 3)]
    linarith [sub_sin_ge_taylor_five hpos.le,
      show (1 / 6 - |x| ^ 2 / 120) * |x| ^ 3 = |x| ^ 3 / 6 - |x| ^ 5 / 120 by ring]
  · have hpos : 0 < |x| := abs_pos.mpr hx
    rw [slope_def_field, subSinDivSq_zero, sub_zero, sub_zero, habs_eq hx,
      div_le_iff₀ (pow_pos hpos 3)]
    linarith [Real.sin_ge_sub_cube hpos.le, show (1 / 6 : ℝ) * |x| ^ 3 = |x| ^ 3 / 6 by ring]

/-- Explicit Fréchet derivative of `cartExpEps ε` at any `v : ℝ × ℝ × ℝ` applied to `u`. -/
theorem fderiv_cartExpEps_apply (ε : ℝ) (v u : ℝ × ℝ × ℝ) :
    let freq := v.2.2 / ε ^ 2
    fderiv ℝ (cartExpEps ε) v u =
      (u.1 * Real.sinc freq + u.2.1 * cosSubOneDiv freq +
          (v.1 * deriv Real.sinc freq + v.2.1 * deriv cosSubOneDiv freq) * (u.2.2 / ε ^ 2),
        u.2.1 * Real.sinc freq - u.1 * cosSubOneDiv freq +
          (v.2.1 * deriv Real.sinc freq - v.1 * deriv cosSubOneDiv freq) * (u.2.2 / ε ^ 2),
        u.2.2 + (v.1 * u.1 + v.2.1 * u.2.1) * subSinDivSq freq +
          (v.1 ^ 2 + v.2.1 ^ 2) / 2 * deriv subSinDivSq freq * (u.2.2 / ε ^ 2)) := by
  intro freq
  have hd' : DifferentiableAt ℝ (cartExpEps ε) (v + (0 : ℝ) • u) := by
    simpa using (contDiff_cartExpEps ε).differentiable (by simp) v
  have hline : HasDerivAt (fun s : ℝ ↦ v + s • u) u 0 := by
    simpa [zero_smul, add_zero] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
  have hc := hd'.hasFDerivAt.comp_hasDerivAt 0 hline
  have hlin (a b : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hfreq : HasDerivAt (fun s : ℝ ↦ (v.2.2 + s * u.2.2) / ε ^ 2) (u.2.2 / ε ^ 2) 0 :=
    (hlin v.2.2 u.2.2).div_const (ε ^ 2)
  have hfreq0 : (v.2.2 + 0 * u.2.2) / ε ^ 2 = freq := by dsimp [freq]; ring
  have hcomp_an {g : ℝ → ℝ} (hg : AnalyticAt ℝ g freq) :
      HasDerivAt (fun s : ℝ ↦ g ((v.2.2 + s * u.2.2) / ε ^ 2))
        (deriv g freq * (u.2.2 / ε ^ 2)) 0 := by
    have ha : HasDerivAt g (deriv g freq) ((v.2.2 + 0 * u.2.2) / ε ^ 2) :=
      hfreq0 ▸ hg.differentiableAt.hasDerivAt
    simpa [Function.comp_def] using ha.comp 0 hfreq
  have hsinc := hcomp_an (analyticAt_sinc freq)
  have hcos := hcomp_an (analyticAt_cosSubOneDiv freq)
  have hsub := hcomp_an (analyticAt_subSinDivSq freq)
  have hx := (((hlin v.1 u.1).fun_mul hsinc).add ((hlin v.2.1 u.2.1).fun_mul hcos)).congr_deriv
    (show _ = u.1 * Real.sinc freq + u.2.1 * cosSubOneDiv freq +
      (v.1 * deriv Real.sinc freq + v.2.1 * deriv cosSubOneDiv freq) * (u.2.2 / ε ^ 2) by
      rw [hfreq0]; ring)
  have hy := (((hlin v.2.1 u.2.1).fun_mul hsinc).sub ((hlin v.1 u.1).fun_mul hcos)).congr_deriv
    (show _ = u.2.1 * Real.sinc freq - u.1 * cosSubOneDiv freq +
      (v.2.1 * deriv Real.sinc freq - v.1 * deriv cosSubOneDiv freq) * (u.2.2 / ε ^ 2) by
      rw [hfreq0]; ring)
  have hp (a b : ℝ) : HasDerivAt (fun s : ℝ ↦ (a + s * b) ^ 2) (2 * (a + 0 * b) * b) 0 := by
    simpa [Function.comp_def] using (hasDerivAt_pow 2 (a + 0 * b)).comp 0 (hlin a b)
  have hsq : HasDerivAt (fun s : ℝ ↦ ((v.1 + s * u.1) ^ 2 + (v.2.1 + s * u.2.1) ^ 2) / 2)
      (v.1 * u.1 + v.2.1 * u.2.1) 0 :=
    (((hp v.1 u.1).add (hp v.2.1 u.2.1)).div_const 2).congr_deriv (by ring)
  have hz := ((hlin v.2.2 u.2.2).add (hsq.fun_mul hsub)).congr_deriv
    (show _ = u.2.2 + (v.1 * u.1 + v.2.1 * u.2.1) * subSinDivSq freq +
      (v.1 ^ 2 + v.2.1 ^ 2) / 2 * deriv subSinDivSq freq * (u.2.2 / ε ^ 2) by rw [hfreq0]; ring)
  have hprod : HasDerivAt (cartExpEps ε ∘ fun s : ℝ ↦ v + s • u) _ 0 := hx.prodMk (hy.prodMk hz)
  simpa only [zero_smul, add_zero] using hc.unique hprod

private def prod3Equiv : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v.1, v.2.1, v.2.2]; invFun w := (w 0, w 1, w 2)
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv _ := by ext <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp

private lemma det_end_prod3_apply (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) :
    let c₀ := L (1, 0, 0); let c₁ := L (0, 1, 0); let c₂ := L (0, 0, 1)
    LinearMap.det L = c₀.1 * (c₁.2.1 * c₂.2.2 - c₂.2.1 * c₁.2.2) -
      c₁.1 * (c₀.2.1 * c₂.2.2 - c₂.2.1 * c₀.2.2) +
      c₂.1 * (c₀.2.1 * c₁.2.2 - c₁.2.1 * c₀.2.2) := by
  intro c₀ c₁ c₂
  let b : Module.Basis (Fin 3) ℝ (ℝ × ℝ × ℝ) := Module.Basis.ofEquivFun prod3Equiv
  rw [← LinearMap.det_toMatrix b L, Matrix.det_fin_three]
  have hb : ∀ i : Fin 3, b i = prod3Equiv.symm (Pi.single i 1) :=
    congrFun (Module.Basis.coe_ofEquivFun prod3Equiv)
  have hb0 : b 0 = (1, 0, 0) := by rw [hb 0]; ext <;> simp [prod3Equiv]
  have hb1 : b 1 = (0, 1, 0) := by rw [hb 1]; ext <;> simp [prod3Equiv]
  have hb2 : b 2 = (0, 0, 1) := by rw [hb 2]; ext <;> simp [prod3Equiv]
  have hrepr : ∀ v : ℝ × ℝ × ℝ, b.repr v = ![v.1, v.2.1, v.2.2] := fun _ ↦ rfl
  simp only [LinearMap.toMatrix_apply, hb0, hb1, hb2, show L (1, 0, 0) = c₀ from rfl,
    show L (0, 1, 0) = c₁ from rfl, show L (0, 0, 1) = c₂ from rfl, hrepr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

private lemma det_fderiv_cartExpEps_raw {ε : ℝ} (hε : ε ≠ 0) (v : ℝ × ℝ × ℝ) :
    let freq := v.2.2 / ε ^ 2
    let a := Real.sinc freq; let b := cosSubOneDiv freq; let c := subSinDivSq freq
    let a' := deriv Real.sinc freq; let b' := deriv cosSubOneDiv freq
    let c' := deriv subSinDivSq freq
    LinearMap.det (fderiv ℝ (cartExpEps ε) v).toLinearMap =
      (a ^ 2 + b ^ 2) + ((v.1 ^ 2 + v.2.1 ^ 2) / (2 * ε ^ 2)) *
        ((a ^ 2 + b ^ 2) * c' - 2 * c * (a * a' + b * b')) := by
  intro freq a b c a' b' c'
  rw [det_end_prod3_apply]; dsimp only [ContinuousLinearMap.coe_coe]
  rw [fderiv_cartExpEps_apply, fderiv_cartExpEps_apply, fderiv_cartExpEps_apply]
  dsimp only [a, b, c, a', b', c', freq]; field_simp [hε]; ring

/-- Horizontal Cartesian Jacobian determinant (`v₃ = 0`): `1 + (v₁² + v₂²) / (12 ε²)`. -/
theorem det_fderiv_cartExpEps_of_v3_eq_zero {ε : ℝ} (hε : ε ≠ 0) {v : ℝ × ℝ × ℝ}
    (hv3 : v.2.2 = 0) :
    LinearMap.det (fderiv ℝ (cartExpEps ε) v).toLinearMap =
      1 + (v.1 ^ 2 + v.2.1 ^ 2) / (12 * ε ^ 2) := by
  rw [det_fderiv_cartExpEps_raw hε v]
  simp only [hv3, zero_div, Real.sinc_zero, cosSubOneDiv_zero, subSinDivSq_zero,
    deriv_subSinDivSq_zero]; ring

/-- Vertical Cartesian Jacobian determinant (`v₁ = 0 ∧ v₂ = 0`): `sinc(v₃ / (2 ε²))²`. -/
theorem det_fderiv_cartExpEps_of_horiz_eq_zero {ε : ℝ} (hε : ε ≠ 0) {v : ℝ × ℝ × ℝ}
    (hv1 : v.1 = 0) (hv2 : v.2.1 = 0) :
    LinearMap.det (fderiv ℝ (cartExpEps ε) v).toLinearMap =
      Real.sinc (v.2.2 / (2 * ε ^ 2)) ^ 2 := by
  rw [det_fderiv_cartExpEps_raw hε v]
  simp only [hv1, hv2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    zero_div, zero_mul]
  rcases eq_or_ne v.2.2 0 with hv3 | hv3
  · simp [hv3]
  · set freq := v.2.2 / ε ^ 2
    have hfreq : freq ≠ 0 := div_ne_zero hv3 (pow_ne_zero 2 hε)
    rw [show v.2.2 / (2 * ε ^ 2) = freq / 2 by dsimp [freq]; ring,
      Real.sinc_of_ne_zero hfreq, cosSubOneDiv_of_ne_zero hfreq,
      Real.sinc_of_ne_zero (div_ne_zero hfreq two_ne_zero),
      show Real.cos freq = 1 - 2 * Real.sin (freq / 2) ^ 2 by
        have h1 := Real.cos_two_mul' (freq / 2); rw [show 2 * (freq / 2) = freq by ring] at h1
        linarith [Real.cos_sq_add_sin_sq (freq / 2)],
      show Real.sin freq = 2 * Real.sin (freq / 2) * Real.cos (freq / 2) by
        have h1 := Real.sin_two_mul (freq / 2); rwa [show 2 * (freq / 2) = freq by ring] at h1]
    field_simp [hfreq]; linear_combination 4 * Real.sin (freq / 2) ^ 2 * Real.cos_sq_add_sin_sq _

/-- General non-horizontal Cartesian Jacobian determinant (`v₃ ≠ 0`, `freq = v₃ / ε²`). -/
theorem det_fderiv_cartExpEps_of_v3_ne_zero {ε : ℝ} (hε : ε ≠ 0) {v : ℝ × ℝ × ℝ}
    (hv3 : v.2.2 ≠ 0) :
    let freq := v.2.2 / ε ^ 2
    LinearMap.det (fderiv ℝ (cartExpEps ε) v).toLinearMap =
      -2 * (Real.cos freq - 1) / freq ^ 2 - (v.1 ^ 2 + v.2.1 ^ 2) / (ε ^ 2 * freq ^ 4) *
        (2 * (Real.cos freq - 1) + freq * Real.sin freq) := by
  intro freq
  have hfreq : freq ≠ 0 := div_ne_zero hv3 (pow_ne_zero 2 hε)
  rw [det_fderiv_cartExpEps_raw hε v, show v.2.2 / ε ^ 2 = freq from rfl]
  generalize (freq : ℝ) = w at hfreq ⊢
  have hsc : Real.sin w ^ 2 + Real.cos w ^ 2 = 1 := Real.sin_sq_add_cos_sq w
  have ha2b2 : Real.sinc w ^ 2 + cosSubOneDiv w ^ 2 = -2 * (Real.cos w - 1) / w ^ 2 := by
    rw [Real.sinc_of_ne_zero hfreq, cosSubOneDiv_of_ne_zero hfreq]
    field_simp [hfreq]; linear_combination hsc
  have haabb : Real.sinc w * deriv Real.sinc w + cosSubOneDiv w * deriv cosSubOneDiv w =
      (w * Real.sin w + 2 * Real.cos w - 2) / w ^ 3 := by
    rw [Real.sinc_of_ne_zero hfreq, cosSubOneDiv_of_ne_zero hfreq,
      deriv_sinc_of_ne_zero hfreq, deriv_cosSubOneDiv_of_ne_zero hfreq]
    field_simp [hfreq]; linear_combination -hsc
  rw [ha2b2, haabb, subSinDivSq_of_ne_zero hfreq, deriv_subSinDivSq_of_ne_zero hfreq]
  field_simp [hε, hfreq]; linear_combination (v.1 ^ 2 + v.2.1 ^ 2) * w * hsc

/-- Cartesian Jacobian determinant along `t • unitTangent ε θ φ` (`sin θ ≠ 0`, `t ≠ 0`). -/
theorem det_fderiv_cartExpEps_smul_unitTangent {ε : ℝ} (hε : ε ≠ 0) {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (φ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    let τ := Real.sin θ / ε * t
    LinearMap.det (fderiv ℝ (cartExpEps ε) (t • unitTangent ε θ φ)).toLinearMap =
      -jacobianFactor θ τ / (τ ^ 2 * Real.sin θ ^ 2) := by
  intro τ
  have hv3 : (t • unitTangent ε θ φ).2.2 ≠ 0 := by
    simp only [Prod.smul_snd, smul_eq_mul, unitTangent_snd_snd]
    exact mul_ne_zero ht (mul_ne_zero hε hsin)
  rw [det_fderiv_cartExpEps_of_v3_ne_zero hε hv3]
  have hfreq : (t • unitTangent ε θ φ).2.2 / ε ^ 2 = τ := by
    simp only [Prod.smul_snd, smul_eq_mul, unitTangent_snd_snd, τ]; field_simp [hε]
  have hR : (t • unitTangent ε θ φ).1 ^ 2 + (t • unitTangent ε θ φ).2.1 ^ 2 =
      t ^ 2 * Real.cos θ ^ 2 := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, unitTangent_fst, unitTangent_snd_fst]
    linear_combination t ^ 2 * Real.cos θ ^ 2 * Real.cos_sq_add_sin_sq φ
  have hτ_ne : τ ≠ 0 := mul_ne_zero (div_ne_zero hsin hε) ht
  rw [hfreq, hR, show t ^ 2 = ε ^ 2 * τ ^ 2 / Real.sin θ ^ 2 by dsimp [τ]; field_simp [hε, hsin],
    jacobianFactor_def]
  generalize (τ : ℝ) = u at hτ_ne ⊢
  field_simp [hε, hsin, hτ_ne]
  linear_combination -2 * (Real.cos u - 1) * Real.cos_sq_add_sin_sq θ

private def sphericalTangentMap (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2.2 * (Real.cos p.1 * Real.cos p.2.1), p.2.2 * (Real.cos p.1 * Real.sin p.2.1),
    p.2.2 * (ε * Real.sin p.1))

private lemma det_fderiv_sphericalTangentMap (ε θ φ t : ℝ) :
    LinearMap.det (fderiv ℝ (sphericalTangentMap ε) (θ, φ, t)).toLinearMap =
      -ε * t ^ 2 * Real.cos θ := by
  have hf : ∀ p u : ℝ × ℝ × ℝ, fderiv ℝ (sphericalTangentMap ε) p u =
      (u.2.2 * (Real.cos p.1 * Real.cos p.2.1) - p.2.2 * Real.sin p.1 * Real.cos p.2.1 * u.1 -
          p.2.2 * Real.cos p.1 * Real.sin p.2.1 * u.2.1,
        u.2.2 * (Real.cos p.1 * Real.sin p.2.1) - p.2.2 * Real.sin p.1 * Real.sin p.2.1 * u.1 +
          p.2.2 * Real.cos p.1 * Real.cos p.2.1 * u.2.1,
        u.2.2 * (ε * Real.sin p.1) + p.2.2 * ε * Real.cos p.1 * u.1) := by
    intro p u
    have hd : DifferentiableAt ℝ (sphericalTangentMap ε) p := by
      unfold sphericalTangentMap; fun_prop
    have hd' : DifferentiableAt ℝ (sphericalTangentMap ε) (p + (0 : ℝ) • u) := by simpa using hd
    have hline : HasDerivAt (fun s : ℝ ↦ p + s • u) u 0 := by
      simpa [zero_smul, add_zero] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
    have hc := hd'.hasFDerivAt.comp_hasDerivAt 0 hline
    have hlin (a b : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    have hx := ((hlin p.2.2 u.2.2).fun_mul
      ((hlin p.1 u.1).cos.fun_mul (hlin p.2.1 u.2.1).cos)).congr_deriv
      (show _ = u.2.2 * (Real.cos p.1 * Real.cos p.2.1) -
        p.2.2 * Real.sin p.1 * Real.cos p.2.1 * u.1 -
        p.2.2 * Real.cos p.1 * Real.sin p.2.1 * u.2.1 by simp only [zero_mul, add_zero]; ring)
    have hy := ((hlin p.2.2 u.2.2).fun_mul
      ((hlin p.1 u.1).cos.fun_mul (hlin p.2.1 u.2.1).sin)).congr_deriv
      (show _ = u.2.2 * (Real.cos p.1 * Real.sin p.2.1) -
        p.2.2 * Real.sin p.1 * Real.sin p.2.1 * u.1 +
        p.2.2 * Real.cos p.1 * Real.cos p.2.1 * u.2.1 by simp only [zero_mul, add_zero]; ring)
    have hz := ((hlin p.2.2 u.2.2).fun_mul ((hlin p.1 u.1).sin.const_mul ε)).congr_deriv
      (show _ = u.2.2 * (ε * Real.sin p.1) + p.2.2 * ε * Real.cos p.1 * u.1 by
        simp only [zero_mul, add_zero]; ring)
    have hprod : HasDerivAt (sphericalTangentMap ε ∘ fun s : ℝ ↦ p + s • u) _ 0 :=
      hx.prodMk (hy.prodMk hz)
    simpa only [zero_smul, add_zero] using hc.unique hprod
  rw [det_end_prod3_apply]; dsimp only [ContinuousLinearMap.coe_coe]
  rw [hf, hf, hf]; ring_nf; simp only [Real.sin_sq]; ring

/-- Spherical Jacobian determinant `(ε³ cos θ / sin⁴ θ) f(θ, (sin θ / ε) t)` for `ε ≠ 0` and
`sin θ ≠ 0`. -/
theorem det_fderiv_expEps {ε : ℝ} (hε : ε ≠ 0) {θ : ℝ} (hsin : Real.sin θ ≠ 0) (φ t : ℝ) :
    LinearMap.det
        (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ expEps ε p.1 p.2.1 p.2.2) (θ, φ, t)).toLinearMap =
      (ε ^ 3 * Real.cos θ / Real.sin θ ^ 4) * jacobianFactor θ (Real.sin θ / ε * t) := by
  have hcomp_eq : (fun p : ℝ × ℝ × ℝ ↦ expEps ε p.1 p.2.1 p.2.2) =
      cartExpEps ε ∘ sphericalTangentMap ε := rfl
  have hd1 : DifferentiableAt ℝ (cartExpEps ε) (sphericalTangentMap ε (θ, φ, t)) :=
    (contDiff_cartExpEps ε).differentiable (by simp) _
  have hd2 : DifferentiableAt ℝ (sphericalTangentMap ε) (θ, φ, t) := by
    unfold sphericalTangentMap; fun_prop
  rw [hcomp_eq, fderiv_comp (θ, φ, t) hd1 hd2,
    show (fderiv ℝ (cartExpEps ε) (sphericalTangentMap ε (θ, φ, t)) ∘L
        fderiv ℝ (sphericalTangentMap ε) (θ, φ, t)).toLinearMap =
      (fderiv ℝ (cartExpEps ε) (sphericalTangentMap ε (θ, φ, t))).toLinearMap.comp
        (fderiv ℝ (sphericalTangentMap ε) (θ, φ, t)).toLinearMap from rfl,
    LinearMap.det_comp, det_fderiv_sphericalTangentMap]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · change LinearMap.det (fderiv ℝ (cartExpEps ε) (t • unitTangent ε θ φ)).toLinearMap *
        (-ε * t ^ 2 * Real.cos θ) = _
    rw [det_fderiv_cartExpEps_smul_unitTangent hε hsin φ ht]; field_simp [hε, hsin, ht]

/-- At `(2, π/6, 0, π)`, the spherical Jacobian determinant differs from an `ε⁴` prefactor. -/
theorem spherical_jacobian_ne_eps_pow_four :
    LinearMap.det
        (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ expEps 2 p.1 p.2.1 p.2.2)
          (Real.pi / 6, 0, Real.pi)).toLinearMap ≠
      (2 ^ 4 * Real.cos (Real.pi / 6) / Real.sin (Real.pi / 6) ^ 4) *
        jacobianFactor (Real.pi / 6) (Real.sin (Real.pi / 6) / 2 * Real.pi) := by
  have hs : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  rw [det_fderiv_expEps two_ne_zero (by rw [hs]; norm_num) 0 Real.pi]
  have hc : 0 < Real.cos (Real.pi / 6) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hj : jacobianFactor (Real.pi / 6) (Real.sin (Real.pi / 6) / 2 * Real.pi) < 0 :=
    jacobianFactor_neg (by
      rw [hs, show (1 / 2 : ℝ) / 2 * Real.pi = Real.pi / 4 by ring, abs_of_pos (by positivity)]
      exact ⟨by positivity, by linarith [Real.pi_pos]⟩)
  rw [hs] at hj ⊢; intro heq
  have h0 : Real.cos (Real.pi / 6) * jacobianFactor (Real.pi / 6) (1 / 2 / 2 * Real.pi) = 0 := by
    linear_combination -heq / 128
  linarith [mul_neg_of_pos_of_neg hc hj]

/-! ### 3. Non-Degeneracy on the Slab `|v₃| < 2π ε²` and First Conjugate Time -/

/-- The open Cartesian tangent slab `{v ∈ ℝ³ | |v₃| < 2π ε²}` before the first conjugate locus. -/
@[nolint defsWithUnderscore]
def cartSlabSet (ε : ℝ) : Set (ℝ × ℝ × ℝ) := {v | |v.2.2| < 2 * Real.pi * ε ^ 2}
theorem cartSlabSet_def (ε : ℝ) : cartSlabSet ε = {v | |v.2.2| < 2 * Real.pi * ε ^ 2} := by rfl
@[simp] theorem mem_cartSlabSet_iff {ε : ℝ} {v : ℝ × ℝ × ℝ} :
    v ∈ cartSlabSet ε ↔ |v.2.2| < 2 * Real.pi * ε ^ 2 := by rfl

/-- Openness of `cartSlabSet ε ⊆ ℝ³`. -/
theorem isOpen_cartSlabSet (ε : ℝ) : IsOpen (cartSlabSet ε) := by
  rw [cartSlabSet_def]; exact isOpen_lt (by fun_prop) continuous_const

/-- Helper equivalence `Injective L ↔ LinearMap.det L.toLinearMap ≠ 0` on `ℝ × ℝ × ℝ`. -/
theorem injective_iff_det_toLinearMap_ne_zero (L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) :
    Function.Injective L ↔ LinearMap.det L.toLinearMap ≠ 0 := by
  rw [← LinearMap.coe_ofClass, ← LinearMap.ker_eq_bot, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot,
    not_not]; rfl

/-- On `{v | |v₃| < 2π ε²}`, the Cartesian exponential Jacobian determinant is strictly positive. -/
theorem det_fderiv_cartExpEps_pos_of_abs_lt {ε : ℝ} (hε : 0 < ε) {v : ℝ × ℝ × ℝ}
    (hv : |v.2.2| < 2 * Real.pi * ε ^ 2) :
    0 < LinearMap.det (fderiv ℝ (cartExpEps ε) v).toLinearMap := by
  rcases eq_or_ne v.2.2 0 with hv3 | hv3
  · rw [det_fderiv_cartExpEps_of_v3_eq_zero hε.ne' hv3]; positivity
  · rw [det_fderiv_cartExpEps_of_v3_ne_zero hε.ne' hv3]
    set freq := v.2.2 / ε ^ 2
    have hfreq_pos : 0 < |freq| := abs_pos.mpr (div_ne_zero hv3 (pow_ne_zero 2 hε.ne'))
    have hIoo : |freq| ∈ Ioo 0 (2 * Real.pi) :=
      ⟨hfreq_pos, by
        dsimp [freq]; rwa [abs_div, abs_of_pos (sq_pos_of_pos hε), div_lt_iff₀ (sq_pos_of_pos hε)]⟩
    have hA : 2 * (Real.cos freq - 1) < 0 := by
      have hj := jacobianFactor_neg (θ := Real.pi / 2) hIoo
      rwa [jacobianFactor_def, Real.cos_pi_div_two, zero_pow two_ne_zero, mul_zero, add_zero] at hj
    linarith [div_pos (by linarith : 0 < -2 * (Real.cos freq - 1))
        (sq_pos_of_ne_zero (abs_pos.mp hfreq_pos)),
      mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (add_nonneg (sq_nonneg v.1) (sq_nonneg v.2.1))
          (by positivity : 0 ≤ ε ^ 2 * freq ^ 4))
        (two_mul_cos_sub_one_add_mul_sin_neg hIoo).le]

/-- On `{v | |v₃| < 2π ε²}`, `fderiv ℝ (cartExpEps ε) v` is injective. -/
theorem injective_fderiv_cartExpEps_of_abs_lt {ε : ℝ} (hε : 0 < ε) {v : ℝ × ℝ × ℝ}
    (hv : |v.2.2| < 2 * Real.pi * ε ^ 2) :
    Function.Injective (fderiv ℝ (cartExpEps ε) v) :=
  (injective_iff_det_toLinearMap_ne_zero _).mpr (det_fderiv_cartExpEps_pos_of_abs_lt hε hv).ne'

/-- On `{v | |v₃| < 2π ε²}`, `cartExpEps ε` is a smooth local diffeomorphism at `v`. -/
theorem isLocalDiffeomorphAt_cartExpEps_of_abs_lt {ε : ℝ} (hε : 0 < ε) {v : ℝ × ℝ × ℝ}
    (hv : |v.2.2| < 2 * Real.pi * ε ^ 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (cartExpEps ε) v := by
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (s := Set.univ)
    (((contDiff_cartExpEps ε).of_le le_top).contMDiff.contMDiffOn) isOpen_univ (mem_univ v)
    BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
  rw [mfderiv_eq_fderiv]; exact injective_fderiv_cartExpEps_of_abs_lt hε hv

/-- `cartExpEps ε` is a smooth local diffeomorphism on `cartSlabSet ε`. -/
theorem isLocalDiffeomorphOn_cartExpEps_cartSlabSet {ε : ℝ} (hε : 0 < ε) :
    IsLocalDiffeomorphOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (cartExpEps ε) (cartSlabSet ε) := by
  rw [isLocalDiffeomorphOn_iff]
  exact fun v ↦ isLocalDiffeomorphAt_cartExpEps_of_abs_lt hε (mem_cartSlabSet_iff.mp v.2)

/-- Identification of `mfderiv` of `TauCeti.Manifold.riemannianExp` at `0` in `HeisenbergSpace ε hε`
with `fderiv ℝ (cartExpEps ε)`. -/
theorem tangentSpaceCastModel_mfderiv_riemannianExp_heisenbergSpace {ε : ℝ} (hε : 0 < ε)
    (v : ℝ × ℝ × ℝ)
    (u : TangentSpace 𝓘(ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0))
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm v)) :
    let p₀ := toHeisenberg ε hε 0; let cast₀ := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p₀
    let w := cast₀.symm v
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ)
        (TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p₀ w)
        (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p₀) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p₀) w u) =
      fderiv ℝ (cartExpEps ε) v (cast₀ (NormedSpace.fromTangentSpace (𝕜 := ℝ) w u)) := by
  intro p₀ cast₀ w
  have hexp_eq : TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p₀ =
      toHeisenberg ε hε ∘ (cartExpEps ε ∘ cast₀) :=
    funext fun z ↦ by simpa [p₀, cast₀] using riemannianExp_heisenbergSpace_eq hε (cast₀ z)
  have hf_inner : HasFDerivAt (cartExpEps ε ∘ cast₀)
      ((fderiv ℝ (cartExpEps ε) (cast₀ w)).comp cast₀.toContinuousLinearMap) w :=
    (((contDiff_cartExpEps ε).differentiable (by simp) (cast₀ w)).hasFDerivAt).comp w
      cast₀.toContinuousLinearMap.hasFDerivAt
  have hm_outer : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε)
      (cartExpEps ε (cast₀ w))
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ)
        (toHeisenberg ε hε (cartExpEps ε (cast₀ w)))).symm.toContinuousLinearMap) :=
    (hasFDerivAt_id (cartExpEps ε (cast₀ w))).hasMFDerivAt
  have hm_comp : HasMFDerivAt 𝓘(ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p₀) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (toHeisenberg ε hε ∘ (cartExpEps ε ∘ cast₀)) w _ := hm_outer.comp w hf_inner.hasMFDerivAt
  rw [← hexp_eq] at hm_comp
  have hpt : TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p₀ w =
      toHeisenberg ε hε (cartExpEps ε (cast₀ w)) := by
    simpa [p₀, cast₀] using riemannianExp_heisenbergSpace_eq hε (cast₀ w)
  rw [hm_comp.mfderiv, hpt]; simp [w, cast₀]; rfl

/-- Equivalence between injectivity of `mfderiv (riemannianExp ...)` at `cast₀.symm v` and
injectivity of `fderiv ℝ (cartExpEps ε) v`. -/
theorem injective_mfderiv_riemannianExp_heisenbergSpace_iff {ε : ℝ} (hε : 0 < ε)
    (v : ℝ × ℝ × ℝ) :
    Function.Injective
      (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
          (toHeisenberg ε hε 0))
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm v)) ↔
      Function.Injective (fderiv ℝ (cartExpEps ε) v) := by
  let p₀ := toHeisenberg ε hε 0; let cast₀ := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p₀
  let w := cast₀.symm v
  let cast_q := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ)
    (TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p₀ w)
  let e_in : TangentSpace 𝓘(ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p₀) w ≃L[ℝ] (ℝ × ℝ × ℝ) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).trans cast₀
  have hcomp : (cast_q : _ → _) ∘
      mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p₀) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p₀) w =
      fderiv ℝ (cartExpEps ε) v ∘ e_in :=
    funext fun u ↦ tangentSpaceCastModel_mfderiv_riemannianExp_heisenbergSpace hε v u
  exact (cast_q.toEquiv.comp_injective _).symm.trans
    ((iff_of_eq (congrArg Function.Injective hcomp)).trans (e_in.toEquiv.injective_comp _))

/-- For `|v₃| < 2π ε²`, `mfderiv` of `riemannianExp` at `0` in `HeisenbergSpace ε hε` is
injective. -/
theorem injective_mfderiv_riemannianExp_heisenbergSpace_of_abs_lt {ε : ℝ} (hε : 0 < ε)
    {v : ℝ × ℝ × ℝ} (hv : |v.2.2| < 2 * Real.pi * ε ^ 2) :
    Function.Injective
      (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
          (toHeisenberg ε hε 0))
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm v)) :=
  (injective_mfderiv_riemannianExp_heisenbergSpace_iff hε v).mpr
    (injective_fderiv_cartExpEps_of_abs_lt hε hv)

/-- At `t = 2π ε / |sin θ|` (`sin θ ≠ 0`), `mfderiv` of `riemannianExp` is not injective. -/
theorem not_injective_mfderiv_riemannianExp_heisenbergSpace_conjTime {ε : ℝ} (hε : 0 < ε)
    {θ : ℝ} (hsin : Real.sin θ ≠ 0) (φ : ℝ) :
    ¬ Function.Injective
      (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
          (toHeisenberg ε hε 0))
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm
          ((2 * Real.pi * ε / |Real.sin θ|) • unitTangent ε θ φ))) := by
  rw [injective_mfderiv_riemannianExp_heisenbergSpace_iff hε, injective_iff_det_toLinearMap_ne_zero,
    not_not]
  set t_c := 2 * Real.pi * ε / |Real.sin θ|
  have ht_pos : 0 < t_c := div_pos (by positivity) (abs_pos.mpr hsin)
  rw [det_fderiv_cartExpEps_smul_unitTangent hε.ne' hsin φ ht_pos.ne']
  have hj : jacobianFactor θ (Real.sin θ / ε * t_c) = 0 := by
    rcases lt_or_gt_of_ne hsin with hneg | hpos
    · rw [show Real.sin θ / ε * t_c = -2 * Real.pi by
        dsimp [t_c]; rw [abs_of_neg hneg]; field_simp [hε.ne', hsin], jacobianFactor_neg_two_pi]
    · rw [show Real.sin θ / ε * t_c = 2 * Real.pi by
        dsimp [t_c]; rw [abs_of_pos hpos]; field_simp [hε.ne', hsin], jacobianFactor_two_pi]
  simp [hj]

/-- Unit tangent vector at `0` in `HeisenbergSpace ε hε` parameterized by `(θ, φ)`. -/
@[nolint defsWithUnderscore]
def unitTangentVec (ε : ℝ) (hε : 0 < ε) (θ : ℝ) (φ : AddCircle (2 * Real.pi)) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0) :=
  (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm (unitTangentCircle ε θ φ)

theorem unitTangentVec_def (ε : ℝ) (hε : 0 < ε) (θ : ℝ) (φ : AddCircle (2 * Real.pi)) :
    unitTangentVec ε hε θ φ =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm
        (unitTangentCircle ε θ φ) := by rfl

@[simp] theorem tangentSpaceCastModel_unitTangentVec (ε : ℝ) (hε : 0 < ε) (θ : ℝ)
    (φ : AddCircle (2 * Real.pi)) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0) (unitTangentVec ε hε θ φ) =
      unitTangentCircle ε θ φ := by
  rw [unitTangentVec_def, ContinuousLinearEquiv.apply_symm_apply]

@[simp] theorem norm_unitTangentVec (ε : ℝ) (hε : 0 < ε) (θ : ℝ)
    (φ : AddCircle (2 * Real.pi)) : ‖unitTangentVec ε hε θ φ‖ = 1 := by
  induction φ using QuotientAddGroup.induction_on with
  | H φ₀ =>
    have hsq : ‖unitTangentVec ε hε θ (φ₀ : AddCircle (2 * Real.pi))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, heisenbergSpace_inner_def]
      simp only [tangentSpaceCastModel_unitTangentVec, unitTangentCircle_coe,
        ofHeisenberg_toHeisenberg]
      exact heisenbergBilinearForm_unitTangent hε.ne' θ φ₀
    nlinarith [norm_nonneg (unitTangentVec ε hε θ (φ₀ : AddCircle (2 * Real.pi)))]

private lemma isConjugateOn_unitTangentVec_iff {ε : ℝ} (hε : 0 < ε) (θ : ℝ)
    (φ : AddCircle (2 * Real.pi)) {t : ℝ} (ht : 0 < t) :
    TauCeti.Manifold.IsConjugateOn 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun s ↦ TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
        (toHeisenberg ε hε 0) (s • unitTangentVec ε hε θ φ)) (Icc 0 t) 0 t ↔
    ¬ Function.Injective
      (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
          (toHeisenberg ε hε 0))
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm
          (t • unitTangentCircle ε θ φ))) := by
  let p₀ := toHeisenberg ε hε 0; let v := unitTangentVec ε hε θ φ
  have hgeo_univ : TauCeti.Manifold.geodesicInterval 𝓘(ℝ, ℝ × ℝ × ℝ)
      (HeisenbergSpace ε hε) p₀ v = Set.univ := by
    rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain,
      expDomain_heisenbergSpace_eq_univ, preimage_univ]
  have hγ : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun s ↦ TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p₀ (s • v))
      (Icc 0 t) :=
    ((TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic
      (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (p := p₀) (v := v)).isGeodesicCurveOn.congr
      (fun s _ ↦ TauCeti.Manifold.riemannianExp_smul p₀ v s)).mono
      (uniqueDiffOn_Icc ht) (hgeo_univ ▸ subset_univ _)
  have hsmul : t • v =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p₀).symm (t • unitTangentCircle ε θ φ) := by
    rw [show v = unitTangentVec ε hε θ φ from rfl, unitTangentVec_def, map_smul]
  rw [TauCeti.Manifold.isConjugateOn_iff_not_injective_mfderiv_riemannianExp hγ isPreconnected_Icc
    (hgeo_univ ▸ subset_univ _) (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.ne', hsmul]

/-- First conjugate time along `unitTangentVec ε hε θ φ` for every `θ` with `sin θ ≠ 0`. -/
theorem firstConjugateTime_unitTangentVec_of_sin_ne_zero {ε : ℝ} (hε : 0 < ε) {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (φ : AddCircle (2 * Real.pi)) :
    TauCeti.Manifold.firstConjugateTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
        (toHeisenberg ε hε 0) (unitTangentVec ε hε θ φ) =
      ENNReal.ofReal (2 * Real.pi * ε / |Real.sin θ|) := by
  induction φ using QuotientAddGroup.induction_on with
  | H φ₀ =>
    set t_c := 2 * Real.pi * ε / |Real.sin θ|
    have htc_pos : 0 < t_c := div_pos (by positivity) (abs_pos.mpr hsin)
    rw [TauCeti.Manifold.firstConjugateTime_def]
    refine le_antisymm ?_ ?_
    · refine iInf₂_le t_c ⟨htc_pos, ?_⟩
      rw [isConjugateOn_unitTangentVec_iff hε θ (φ₀ : AddCircle (2 * Real.pi)) htc_pos,
        unitTangentCircle_coe]
      exact not_injective_mfderiv_riemannianExp_heisenbergSpace_conjTime hε hsin φ₀
    · refine le_iInf₂ fun t ⟨ht_pos, hconj⟩ ↦ ENNReal.ofReal_le_ofReal ?_
      by_contra hlt; push Not at hlt
      rw [isConjugateOn_unitTangentVec_iff hε θ (φ₀ : AddCircle (2 * Real.pi)) ht_pos,
        unitTangentCircle_coe] at hconj
      refine hconj (injective_mfderiv_riemannianExp_heisenbergSpace_of_abs_lt hε ?_)
      simp only [Prod.smul_snd, smul_eq_mul, unitTangent_snd_snd]
      rw [abs_mul, abs_mul, abs_of_pos ht_pos, abs_of_pos hε]
      nlinarith [(lt_div_iff₀ (abs_pos.mpr hsin)).mp hlt]

/-- First conjugate time `2π ε / |sin θ|` along `unitTangentVec ε hε θ φ` for
`θ ∈ (-π/2, 0) ∪ (0, π/2)`. -/
theorem firstConjugateTime_prop_conj {ε : ℝ} (hε : 0 < ε) {θ : ℝ}
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) 0 ∪ Ioo 0 (Real.pi / 2)) (φ : AddCircle (2 * Real.pi)) :
    TauCeti.Manifold.firstConjugateTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
        (toHeisenberg ε hε 0) (unitTangentVec ε hε θ φ) =
      ENNReal.ofReal (2 * Real.pi * ε / |Real.sin θ|) := by
  refine firstConjugateTime_unitTangentVec_of_sin_ne_zero hε ?_ φ
  rcases hθ with hneg | hpos
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg.2 (by linarith [hneg.1, Real.pi_pos])).ne
  · exact (Real.sin_pos_of_pos_of_lt_pi hpos.1 (by linarith [hpos.2, Real.pi_pos])).ne'

/-- When `sin θ = 0`, no positive time along `unitTangentVec ε hε θ φ` is conjugate to `0`. -/
theorem firstConjugateTime_unitTangentVec_of_sin_eq_zero {ε : ℝ} (hε : 0 < ε) {θ : ℝ}
    (hsin : Real.sin θ = 0) (φ : AddCircle (2 * Real.pi)) :
    TauCeti.Manifold.firstConjugateTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
        (toHeisenberg ε hε 0) (unitTangentVec ε hε θ φ) = ⊤ := by
  induction φ using QuotientAddGroup.induction_on with
  | H φ₀ =>
    rw [TauCeti.Manifold.firstConjugateTime_def, iInf₂_eq_top]
    rintro t ⟨ht, hconj⟩
    rw [isConjugateOn_unitTangentVec_iff hε θ (φ₀ : AddCircle (2 * Real.pi)) ht,
      unitTangentCircle_coe] at hconj
    refine (hconj (injective_mfderiv_riemannianExp_heisenbergSpace_of_abs_lt hε ?_)).elim
    simp only [Prod.smul_snd, smul_eq_mul, unitTangent_snd_snd, hsin, mul_zero, abs_zero]
    positivity

/-- For `θ = 0` (horizontal geodesic), `firstConjugateTime` equals `⊤`. -/
@[simp] theorem firstConjugateTime_unitTangentVec_zero {ε : ℝ} (hε : 0 < ε)
    (φ : AddCircle (2 * Real.pi)) :
    TauCeti.Manifold.firstConjugateTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
        (toHeisenberg ε hε 0) (unitTangentVec ε hε 0 φ) = ⊤ :=
  firstConjugateTime_unitTangentVec_of_sin_eq_zero hε Real.sin_zero φ

/-- Unified `ℝ≥0∞` quotient formula `firstConjugateTime = ofReal (2π ε) / ofReal |sin θ|` valid
for **all** `θ : ℝ` (including `θ = 0`, where division by `0` in `ℝ≥0∞` evaluates to `⊤`). -/
theorem firstConjugateTime_unitTangentVec_eq_div {ε : ℝ} (hε : 0 < ε) (θ : ℝ)
    (φ : AddCircle (2 * Real.pi)) :
    TauCeti.Manifold.firstConjugateTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
        (toHeisenberg ε hε 0) (unitTangentVec ε hε θ φ) =
      ENNReal.ofReal (2 * Real.pi * ε) / ENNReal.ofReal |Real.sin θ| := by
  rcases eq_or_ne (Real.sin θ) 0 with hsin | hsin
  · rw [firstConjugateTime_unitTangentVec_of_sin_eq_zero hε hsin φ, hsin, abs_zero,
      ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne']
  · rw [firstConjugateTime_unitTangentVec_of_sin_ne_zero hε hsin φ,
      ENNReal.ofReal_div_of_pos (abs_pos.mpr hsin)]

/-- Conjugate point at `t = 2π ε / |sin θ|` (`ε > 0`, `sin θ ≠ 0`):
`(0, 0, sign(sin θ) * π ε² (1 + sin² θ) / sin² θ)`. -/
theorem expEpsCircle_conjTime {ε : ℝ} (hε : 0 < ε) {θ : ℝ} (hsin : Real.sin θ ≠ 0)
    (φ : AddCircle (2 * Real.pi)) :
    expEpsCircle ε θ φ (2 * Real.pi * ε / |Real.sin θ|) =
      (0, 0, Real.sign (Real.sin θ) *
        (Real.pi * ε ^ 2 * ((1 + Real.sin θ ^ 2) / Real.sin θ ^ 2))) := by
  induction φ using QuotientAddGroup.induction_on with
  | H φ₀ =>
    rw [expEpsCircle_coe, expEps_of_sin_ne_zero hε.ne' hsin]
    rcases lt_or_gt_of_ne hsin with hneg | hpos
    · rw [show Real.sin θ / ε * (2 * Real.pi * ε / |Real.sin θ|) = -(2 * Real.pi) by
        rw [abs_of_neg hneg]; field_simp [hε.ne', hsin],
        Real.sign_of_neg hneg, Real.sin_neg, Real.sin_two_pi, neg_zero, Real.cos_neg,
        Real.cos_two_pi]
      ext <;> dsimp only <;> field_simp [hε.ne', hsin] <;> ring
    · rw [show Real.sin θ / ε * (2 * Real.pi * ε / |Real.sin θ|) = 2 * Real.pi by
        rw [abs_of_pos hpos]; field_simp [hε.ne', hsin],
        Real.sign_of_pos hpos, Real.sin_two_pi, Real.cos_two_pi]
      ext <;> dsimp only <;> field_simp [hε.ne', hsin] <;> ring

/-- Specialization of `expEpsCircle_conjTime` to `θ ∈ (0, π/2)`, where `sign(sin θ) = 1`. -/
theorem expEpsCircle_conjTime_of_mem_Ioo {ε : ℝ} (hε : 0 < ε) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (φ : AddCircle (2 * Real.pi)) :
    expEpsCircle ε θ φ (2 * Real.pi * ε / |Real.sin θ|) =
      (0, 0, Real.pi * ε ^ 2 * ((1 + Real.sin θ ^ 2) / Real.sin θ ^ 2)) := by
  have hpos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  rw [expEpsCircle_conjTime hε hpos.ne' φ, Real.sign_of_pos hpos, one_mul]

/-- At `ε = 1`, `θ = -π / 4`, `φ = 0`, the conjugate point disagrees with the unsigned `z > 0`
expression. -/
theorem expEpsCircle_conjTime_ne_unsigned_of_neg :
    expEpsCircle 1 (-(Real.pi / 4)) 0 (2 * Real.pi * 1 / |Real.sin (-(Real.pi / 4))|) ≠
      (0, 0, Real.pi * 1 ^ 2 * ((1 + Real.sin (-(Real.pi / 4)) ^ 2) /
        Real.sin (-(Real.pi / 4)) ^ 2)) := by
  have hneg : Real.sin (-(Real.pi / 4)) < 0 := by
    rw [Real.sin_neg, Real.sin_pi_div_four]; linarith [Real.sqrt_pos.mpr (zero_lt_two' ℝ)]
  rw [expEpsCircle_conjTime zero_lt_one hneg.ne 0, Real.sign_of_neg hneg]
  intro heq
  have hz := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) heq; dsimp only at hz
  linarith [mul_pos (by positivity : 0 < Real.pi * 1 ^ 2)
    (div_pos (by positivity : 0 < 1 + Real.sin (-(Real.pi / 4)) ^ 2) (sq_pos_of_ne_zero hneg.ne))]

end Papers.arxiv_2511_20491
