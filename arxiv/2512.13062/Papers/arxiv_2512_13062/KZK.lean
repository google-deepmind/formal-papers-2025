module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willy Hereman, Rehana Naz, "Conservation
   laws of nonlinear PDEs arising in elasticity and acoustics in Cartesian, cylindrical, and
   spherical geometries", arXiv:2512.13062, https://arxiv.org/abs/2512.13062v2, DOI:
   https://doi.org/10.46298/ocnmp.17124. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13062.Defs

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Conservation Laws of the Khokhlov–Zabolotskaya–Kuznetsov (KZK) Equation

Formalizes Section 5 of Hereman and Naz (`arXiv:2512.13062`):
Cartesian KZK (`IsKZKOriginalSol`, `IsKZKSol`, `kzkMultiplier`, `IsKZKMultiplierCoeff`,
`derivXX2_add_derivYY2_eq_zero_of_harmonicAt`, `kzk_characteristic_identity`,
`kzk_conservationLaw`, `isKZKMultiplier_of_overdetermined`, `isKZKJetMultiplier_of_overdetermined`,
`kzkNonlinearWitness`, `isKZKSol_kzkNonlinearWitness`, `exists_infinite_kzk_conservationLaws`,
`exists_infinite_kzk_nonlinear_conservationLaws`) and cylindrical, spherical, and generalized
radial KZK (`IsKZKCylinderOriginalSol`, `IsKZKRadialSol`, `kzkRadialMultiplier`,
`IsKZKRadialMultiplierCoeff`, `kzkRadial_characteristic_identity`, `kzkRadial_conservationLaw`,
`kzkRadial_powerMode_conservationLaw`, `isKZKRadialMultiplier_of_overdetermined`,
`isKZKRadialJetMultiplier_of_overdetermined`, `kzkRadialPowerModePsi`, `kzkRadialNonlinearWitness`,
`isKZKRadialSol_kzkRadialNonlinearWitness`, `exists_infinite_kzkRadial_conservationLaws`,
`exists_infinite_kzkRadial_nonlinear_conservationLaws`).

## Source correspondence

* `arXiv:2512.13062`, Section 5, `(\ref{KZK-org})`–
  `(\ref{CL_KZK-density-flux})`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2512_13062

public section

/-! ### Private calculus helpers -/

private lemma deriv_add_cmul {a b : ℝ → ℝ} {t x : ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    deriv (fun u ↦ a u + t * b u) x = deriv a x + t * deriv b x :=
  (ha.hasDerivAt.fun_add (hb.hasDerivAt.const_mul t)).deriv

private lemma deriv_wron1D {P : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} (hP : IsSmoothRT 3 P) (t x : ℝ)
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) :
    deriv (fun u ↦ (a u + t * b u) * derivR P u t - P u t * (deriv a u + t * deriv b u)) x =
      (a x + t * b x) * derivRR P x t -
        P x t * (deriv (deriv a) x + t * deriv (deriv b) x) := by
  have h1 := (hP.differentiableAt_r (by decide) x t).hasDerivAt
  have h2 := ((hP.smooth_derivR (by decide : (1 : ℕ∞) + 1 ≤ 3)).differentiableAt_r
    le_rfl x t).hasDerivAt
  have h5 := (ha.differentiableAt (by decide)).hasDerivAt
  have h6 := (hb.differentiableAt (by decide)).hasDerivAt
  have h7 := ((ha.derivWithin (m := 1)
    (by exact_mod_cast (by decide : (1 : ℕ∞) + 1 ≤ 2))).differentiableAt (by decide)).hasDerivAt
  have h8 := ((hb.derivWithin (m := 1)
    (by exact_mod_cast (by decide : (1 : ℕ∞) + 1 ≤ 2))).differentiableAt (by decide)).hasDerivAt
  have hd := (((h5.fun_add (h6.const_mul t)).fun_mul h2).fun_sub
    (h1.fun_mul (h7.fun_add (h8.const_mul t)))).deriv
  rw [hd]; simp only [← derivRR_def, ← derivR_def]; ring

private lemma deriv_kzk_dens1D {F q pz : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hq : ContDiff ℝ 3 q)
    (hpz : ContDiff ℝ 1 pz) (a b δ βTilde c₀ t : ℝ) :
    deriv (fun s ↦ (a + s * b) * (δ * deriv (deriv q) s + βTilde * deriv F (q s) * deriv q s -
      2 * c₀ ^ 3 * pz s) - b * (δ * deriv q s + βTilde * F (q s))) t =
      b * (-2 * c₀ ^ 3 * pz t) + (a + t * b) * (δ * deriv (deriv (deriv q)) t +
        βTilde * (deriv (deriv F) (q t) * deriv q t ^ 2 + deriv F (q t) * deriv (deriv q) t) -
        2 * c₀ ^ 3 * deriv pz t) := by
  have hq' : ContDiff ℝ 2 (deriv q) := hq.deriv'
  have hq'' : ContDiff ℝ 1 (deriv (deriv q)) := hq'.deriv'
  have hF' : ContDiff ℝ 1 (deriv F) := hF.deriv'
  have h1 := ((hq.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
  have h2 := ((hq'.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
  have h3 := ((hq''.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
  have hpz1 := ((hpz.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
  have hFp : HasDerivAt (fun s ↦ F (q s)) (deriv F (q t) * deriv q t) t :=
    ((hF.differentiable (by decide)).differentiableAt.hasDerivAt).comp t h1
  have hdFp : HasDerivAt (fun s ↦ deriv F (q s)) (deriv (deriv F) (q t) * deriv q t) t :=
    ((hF'.differentiable (by decide)).differentiableAt.hasDerivAt).comp t h1
  have hlam : HasDerivAt (fun s ↦ a + s * b) b t := by
    simpa using ((hasDerivAt_id t).mul_const b).const_add a
  have hd := (hlam.fun_mul (((h3.const_mul δ).fun_add
    ((hdFp.fun_mul h2).const_mul βTilde)).fun_sub (hpz1.const_mul (2 * c₀ ^ 3)))).fun_sub
    (((h2.const_mul δ).fun_add (hFp.const_mul βTilde)).const_mul b) |>.deriv
  rw [show (fun s ↦ (a + s * b) * (δ * deriv (deriv q) s + βTilde * deriv F (q s) * deriv q s -
    2 * c₀ ^ 3 * pz s) - b * (δ * deriv q s + βTilde * F (q s))) =
    fun s ↦ (a + s * b) * (δ * deriv (deriv q) s + βTilde * (deriv F (q s) * deriv q s) -
      2 * c₀ ^ 3 * pz s) - b * (δ * deriv q s + βTilde * F (q s)) from funext fun _ ↦ by ring]
  rw [hd]; ring

private lemma derivTT3_sq_eq {p : ℝ → ℝ → ℝ → ℝ → ℝ} (hp : IsSmooth3DT 2 p) (x y z t : ℝ) :
    derivTT3 (fun x' y' z' t' ↦ p x' y' z' t' ^ 2) x y z t =
      2 * (derivT3 p x y z t ^ 2 + p x y z t * derivTT3 p x y z t) := by
  have hs : IsSmoothRT 2 (fun _ t' ↦ p x y z t') :=
    hp.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd)))
  have hsq : ContDiff ℝ 2 (fun u : ℝ ↦ u ^ 2) := contDiff_id.pow 2
  have h := derivTT_comp hsq hs 0 t
  have hdg : deriv (fun u : ℝ ↦ u ^ 2) = fun u : ℝ ↦ 2 * u := by ext u; simp [mul_comm]
  have hddg : deriv (fun u : ℝ ↦ 2 * u) = fun _ : ℝ ↦ 2 := by ext u; simp
  rw [hdg, hddg] at h
  simp only [derivTT_def, derivT_def] at h
  simp only [derivTT3_def, derivT3_def]
  linarith

private lemma derivTT2_comp_eq {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {p : ℝ → ℝ → ℝ → ℝ}
    (hp : IsSmooth2DT 2 p) (r z t : ℝ) :
    derivTT2 (fun r' z' t' ↦ F (p r' z' t')) r z t =
      deriv (deriv F) (p r z t) * derivT2 p r z t ^ 2 + deriv F (p r z t) * derivTT2 p r z t := by
  have hs : IsSmoothRT 2 (fun _ t' ↦ p r z t') :=
    hp.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd))
  simpa [derivTT2_def, derivT2_def, derivTT_def, derivT_def] using derivTT_comp hF hs 0 t

private lemma monomial_linearIndependent {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℝ (fun (k : ℕ) (z : ℝ) ↦ c * z ^ k) := by
  have hmono : LinearIndependent ℝ (fun (k : ℕ) (z : ℝ) ↦ z ^ k) := by
    refine linearIndependent_iff'.mpr fun s g hg i hi ↦ ?_
    let q : Polynomial ℝ := ∑ j ∈ s, Polynomial.C (g j) * Polynomial.X ^ j
    have hq0 : q = 0 := Polynomial.zero_of_eval_zero q fun z ↦ by
      have h1 := congrFun hg z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      simpa [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] using h1
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff i) hq0
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
    simpa [q, Polynomial.coeff_C_mul_X_pow, hi] using hc
  exact hmono.units_smul (fun _ ↦ Units.mk0 c hc)

private lemma derivT3_eq_fderiv {Λ : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hΛ : Differentiable ℝ (fun p : ℝ × ℝ × ℝ × ℝ ↦ Λ p.1 p.2.1 p.2.2.1 p.2.2.2))
    (x y z t : ℝ) :
    derivT3 Λ x y z t =
      fderiv ℝ (fun p : ℝ × ℝ × ℝ × ℝ ↦ Λ p.1 p.2.1 p.2.2.1 p.2.2.2) (x, y, z, t) (0, 0, 0, 1) := by
  have h1 : HasFDerivAt (fun t' : ℝ ↦ (x, y, z, t'))
      ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)))) t :=
    (hasFDerivAt_const x t).prodMk ((hasFDerivAt_const y t).prodMk
      ((hasFDerivAt_const z t).prodMk (hasFDerivAt_id t)))
  have h2 := ((hΛ (x, y, z, t)).hasFDerivAt.comp t h1).hasDerivAt
  simpa [derivT3_def, Function.comp_def] using h2.deriv

private lemma derivT2_eq_fderiv {Λ : ℝ → ℝ → ℝ → ℝ}
    (hΛ : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ Λ p.1 p.2.1 p.2.2)) (r z t : ℝ) :
    derivT2 Λ r z t =
      fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ Λ p.1 p.2.1 p.2.2) (r, z, t) (0, 0, 1) := by
  have h1 : HasFDerivAt (fun t' : ℝ ↦ (r, z, t'))
      ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) t :=
    (hasFDerivAt_const r t).prodMk ((hasFDerivAt_const z t).prodMk (hasFDerivAt_id t))
  have h2 := ((hΛ (r, z, t)).hasFDerivAt.comp t h1).hasDerivAt
  simpa [derivT2_def, Function.comp_def] using h2.deriv

private lemma affine_of_deriv_deriv_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h2 : ∀ t, deriv (deriv f) t = 0) (t : ℝ) :
    f t = f 0 + t * deriv f 0 := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hdf1 : Differentiable ℝ (deriv f) :=
    (hf.deriv' : ContDiff ℝ 1 (deriv f)).differentiable (by decide)
  have hconst : ∀ s, deriv f s = deriv f 0 := fun s ↦ is_const_of_deriv_eq_zero hdf1 h2 s 0
  let g : ℝ → ℝ := fun s ↦ f s - (f 0 + s * deriv f 0)
  have hg : Differentiable ℝ g :=
    hf1.sub ((differentiable_const _).add (differentiable_id.mul_const _))
  have hg' : ∀ s, deriv g s = 0 := fun s ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ f 0 + u * deriv f 0) (deriv f 0) s := by
      simpa using ((hasDerivAt_id s).mul_const (deriv f 0)).const_add (f 0)
    have hsub := ((hf1 s).hasDerivAt.sub hlin).deriv
    change deriv g s = _ at hsub
    rw [hsub, hconst s, sub_self]
  have hg0 := is_const_of_deriv_eq_zero hg hg' t 0
  simp only [g, zero_mul, add_zero, sub_self] at hg0
  linarith

/-! ### Subsection 5.1: Cartesian KZK equation and its conservation laws -/

/-- Original form of the `(3 + 1)`-dimensional Cartesian KZK equation for sound pressure `p`. -/
@[expose] noncomputable def IsKZKOriginalSol (c₀ δ β ρ₀ : ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : Prop :=
  derivZT3 p x y z t - (c₀ / 2) * (derivXX3 p x y z t + derivYY3 p x y z t) -
    (δ / (2 * c₀ ^ 3)) * derivTTT3 p x y z t -
    (β / (2 * ρ₀ * c₀ ^ 3)) * derivTT3 (fun x' y' z' t' ↦ p x' y' z' t' ^ 2) x y z t = 0

@[simp] theorem isKZKOriginalSol_iff (c₀ δ β ρ₀ : ℝ) (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    IsKZKOriginalSol c₀ δ β ρ₀ p x y z t ↔
      derivZT3 p x y z t - (c₀ / 2) * (derivXX3 p x y z t + derivYY3 p x y z t) -
        (δ / (2 * c₀ ^ 3)) * derivTTT3 p x y z t - (β / (2 * ρ₀ * c₀ ^ 3)) *
          derivTT3 (fun x' y' z' t' ↦ p x' y' z' t' ^ 2) x y z t = 0 := Iff.rfl

/-- Cleared-denominator form of the `(3 + 1)`-dimensional Cartesian KZK equation. -/
@[expose] noncomputable def IsKZKSol (δ βTilde c₀ : ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : Prop :=
  δ * derivTTT3 p x y z t + βTilde * derivTT3 (fun x' y' z' t' ↦ p x' y' z' t' ^ 2) x y z t -
    2 * c₀ ^ 3 * derivZT3 p x y z t + c₀ ^ 4 * (derivXX3 p x y z t + derivYY3 p x y z t) = 0

@[simp] theorem isKZKSol_iff (δ βTilde c₀ : ℝ) (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    IsKZKSol δ βTilde c₀ p x y z t ↔
      δ * derivTTT3 p x y z t + βTilde * derivTT3 (fun x' y' z' t' ↦ p x' y' z' t' ^ 2) x y z t -
        2 * c₀ ^ 3 * derivZT3 p x y z t +
        c₀ ^ 4 * (derivXX3 p x y z t + derivYY3 p x y z t) = 0 := Iff.rfl

/-- Equivalence between the original and cleared-denominator Cartesian KZK equations. -/
theorem isKZKOriginalSol_iff_isKZKSol {c₀ δ β ρ₀ βTilde : ℝ} (hc₀ : c₀ ≠ 0) (hρ₀ : ρ₀ ≠ 0)
    (hβ : βTilde = β / ρ₀) (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    IsKZKOriginalSol c₀ δ β ρ₀ p x y z t ↔ IsKZKSol δ βTilde c₀ p x y z t := by
  simp only [isKZKOriginalSol_iff, isKZKSol_iff, hβ]; constructor <;> intro h
  · have hmul := congrArg ((-2 * c₀ ^ 3) * ·) h
    simp only [mul_zero] at hmul; field_simp [hc₀, hρ₀] at hmul ⊢; linarith
  · field_simp [hc₀, hρ₀] at h ⊢; linarith

/-- Low-order multiplier `Λ(x, y, z, t) = ϕ(x, y, z) + t * ψ(x, y, z)` for Cartesian KZK. -/
@[expose] def kzkMultiplier (ϕ ψ : ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ := ϕ x y z + t * ψ x y z

theorem kzkMultiplier_def (ϕ ψ : ℝ → ℝ → ℝ → ℝ) :
    kzkMultiplier ϕ ψ = fun x y z t ↦ ϕ x y z + t * ψ x y z := rfl

@[simp] theorem kzkMultiplier_apply (ϕ ψ : ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    kzkMultiplier ϕ ψ x y z t = ϕ x y z + t * ψ x y z := rfl

/-- Coupled transverse Poisson/Laplace system for Cartesian KZK multiplier coefficients `(ϕ, ψ)`. -/
@[expose] noncomputable def IsKZKMultiplierCoeff (c₀ : ℝ)
    (ϕ ψ : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : Prop :=
  derivXX2 ϕ x y z + derivYY2 ϕ x y z = (2 / c₀) * derivT2 ψ x y z ∧
    derivXX2 ψ x y z + derivYY2 ψ x y z = 0

@[simp] theorem isKZKMultiplierCoeff_iff (c₀ : ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :
    IsKZKMultiplierCoeff c₀ ϕ ψ x y z ↔
      derivXX2 ϕ x y z + derivYY2 ϕ x y z = (2 / c₀) * derivT2 ψ x y z ∧
        derivXX2 ψ x y z + derivYY2 ψ x y z = 0 := Iff.rfl

/-- Planar harmonicity of `ψ(·, ·, z)` implies `ψ_{xx} + ψ_{yy} = 0`. -/
theorem derivXX2_add_derivYY2_eq_zero_of_harmonicAt {ψ : ℝ → ℝ → ℝ → ℝ} {x y z : ℝ}
    (hh : InnerProductSpace.HarmonicAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ ψ (w 0) (w 1) z) (WithLp.toLp 2 ![x, y])) :
    derivXX2 ψ x y z + derivYY2 ψ x y z = 0 := by
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ψ (w 0) (w 1) z
  set w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  have hdg1 := (hh.1.fderiv_right (m := (1 : ℕ∞)) (by decide)).differentiableAt (by decide)
  have hsum := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdg1
  rw [hh.2.self_of_nhds, Pi.zero_apply, Fin.sum_univ_two] at hsum
  set b0 := EuclideanSpace.basisFun (Fin 2) ℝ 0; set b1 := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hc0 : ∀ u v : ℝ, HasDerivAt (fun r : ℝ ↦ WithLp.toLp 2 ![u + r, v]) b0 0 := fun u v ↦ by
    have heq : (fun r : ℝ ↦ WithLp.toLp 2 ![u + r, v]) =
        fun r : ℝ ↦ WithLp.toLp 2 ![u, v] + r • b0 := funext fun r ↦ by
      ext i; fin_cases i <;> simp [b0, EuclideanSpace.basisFun_apply]
    rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b0).const_add (WithLp.toLp 2 ![u, v])
  have hc1 : ∀ u v : ℝ, HasDerivAt (fun r : ℝ ↦ WithLp.toLp 2 ![u, v + r]) b1 0 := fun u v ↦ by
    have heq : (fun r : ℝ ↦ WithLp.toLp 2 ![u, v + r]) =
        fun r : ℝ ↦ WithLp.toLp 2 ![u, v] + r • b1 := funext fun r ↦ by
      ext i; fin_cases i <;> simp [b1, EuclideanSpace.basisFun_apply]
    rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b1).const_add (WithLp.toLp 2 ![u, v])
  have hev : ∀ᶠ w in nhds w₀, DifferentiableAt ℝ g w := by
    have h2 := hh.1.eventually (by decide)
    filter_upwards [h2] with w hw; exact hw.differentiableAt (by decide)
  have hdir0 : ∀ᶠ s in nhds (0 : ℝ), fderiv ℝ g (w₀ + s • b0) b0 = derivX2 ψ (x + s) y z := by
    have heq : (fun s : ℝ ↦ WithLp.toLp 2 ![x + s, y]) = fun s : ℝ ↦ w₀ + s • b0 :=
      funext fun s ↦ by ext i; fin_cases i <;> simp [w₀, b0, EuclideanSpace.basisFun_apply]
    have hw : ContinuousAt (fun s : ℝ ↦ w₀ + s • b0) 0 := heq ▸ (hc0 x y).continuousAt
    change Filter.Tendsto (fun s : ℝ ↦ w₀ + s • b0) (nhds 0) (nhds (w₀ + (0 : ℝ) • b0)) at hw
    rw [zero_smul, add_zero] at hw
    filter_upwards [hw.eventually hev] with s hs
    have hxs : w₀ + s • b0 = WithLp.toLp 2 ![x + s + 0, y] := by
      ext i; fin_cases i <;> simp [w₀, b0, EuclideanSpace.basisFun_apply]
    rw [hxs] at hs
    have hd' := (hs.hasFDerivAt.comp_hasDerivAt 0 (hc0 (x + s) y)).deriv
    change deriv (fun r ↦ ψ (x + s + r) y z) 0 = _ at hd'
    rw [hxs, ← hd', deriv_comp_const_add (fun u ↦ ψ u y z) (x + s) 0, add_zero, ← derivX2_def]
  have hdir1 : ∀ᶠ s in nhds (0 : ℝ), fderiv ℝ g (w₀ + s • b1) b1 = derivY2 ψ x (y + s) z := by
    have heq : (fun s : ℝ ↦ WithLp.toLp 2 ![x, y + s]) = fun s : ℝ ↦ w₀ + s • b1 :=
      funext fun s ↦ by ext i; fin_cases i <;> simp [w₀, b1, EuclideanSpace.basisFun_apply]
    have hw : ContinuousAt (fun s : ℝ ↦ w₀ + s • b1) 0 := heq ▸ (hc1 x y).continuousAt
    change Filter.Tendsto (fun s : ℝ ↦ w₀ + s • b1) (nhds 0) (nhds (w₀ + (0 : ℝ) • b1)) at hw
    rw [zero_smul, add_zero] at hw
    filter_upwards [hw.eventually hev] with s hs
    have hys : w₀ + s • b1 = WithLp.toLp 2 ![x, y + s + 0] := by
      ext i; fin_cases i <;> simp [w₀, b1, EuclideanSpace.basisFun_apply]
    rw [hys] at hs
    have hd' := (hs.hasFDerivAt.comp_hasDerivAt 0 (hc1 x (y + s))).deriv
    change deriv (fun r ↦ ψ x (y + s + r) z) 0 = _ at hd'
    rw [hys, ← hd', deriv_comp_const_add (fun v ↦ ψ x v z) (y + s) 0, add_zero, ← derivY2_def]
  have hd0 : fderiv ℝ (fun w ↦ fderiv ℝ g w b0) w₀ b0 = derivXX2 ψ x y z := by
    have hdg0 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ g w b0) w₀ :=
      hdg1.clm_apply (differentiableAt_const b0)
    have hc0' : HasDerivAt (fun s : ℝ ↦ w₀ + s • b0) b0 (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b0).const_add w₀
    have hdg0' : DifferentiableAt ℝ (fun w ↦ fderiv ℝ g w b0) (w₀ + (0 : ℝ) • b0) := by
      simpa using hdg0
    have h2 : deriv (fun s : ℝ ↦ fderiv ℝ g (w₀ + s • b0) b0) (0 : ℝ) =
        fderiv ℝ (fun w ↦ fderiv ℝ g w b0) w₀ b0 := by
      simpa [Function.comp_def] using (hdg0'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc0').deriv
    rw [← h2, Filter.EventuallyEq.deriv_eq hdir0,
      deriv_comp_const_add (fun u ↦ derivX2 ψ u y z) x 0, add_zero, ← derivX2_def, ← derivXX2_def]
  have hd1 : fderiv ℝ (fun w ↦ fderiv ℝ g w b1) w₀ b1 = derivYY2 ψ x y z := by
    have hdg0 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ g w b1) w₀ :=
      hdg1.clm_apply (differentiableAt_const b1)
    have hc1' : HasDerivAt (fun s : ℝ ↦ w₀ + s • b1) b1 (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b1).const_add w₀
    have hdg0' : DifferentiableAt ℝ (fun w ↦ fderiv ℝ g w b1) (w₀ + (0 : ℝ) • b1) := by
      simpa using hdg0
    have h2 : deriv (fun s : ℝ ↦ fderiv ℝ g (w₀ + s • b1) b1) (0 : ℝ) =
        fderiv ℝ (fun w ↦ fderiv ℝ g w b1) w₀ b1 := by
      simpa [Function.comp_def] using (hdg0'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc1').deriv
    rw [← h2, Filter.EventuallyEq.deriv_eq hdir1,
      deriv_comp_const_add (fun v ↦ derivY2 ψ x v z) y 0, add_zero, ← derivY2_def, ← derivYY2_def]
  rw [hd0, hd1] at hsum; exact hsum.symm

/-- Second time derivative of `kzkMultiplier ϕ ψ` vanishes identically (`Λ_{tt} = 0`). -/
theorem kzkMultiplier_derivTT3 (ϕ ψ : ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    derivTT3 (kzkMultiplier ϕ ψ) x y z t = 0 := by
  have h1 : ∀ t', derivT3 (kzkMultiplier ϕ ψ) x y z t' = ψ x y z :=
    fun t' ↦ by simp [derivT3_def, kzkMultiplier_apply]
  rw [derivTT3_def, derivT3_def, funext h1, deriv_const]

/-- Mixed `(t, z)`-derivative of `kzkMultiplier ϕ ψ` equals `ψ_z`. -/
theorem kzkMultiplier_derivTZ3 {ϕ ψ : ℝ → ℝ → ℝ → ℝ} (hϕ : IsSmooth2DT 1 ϕ)
    (hψ : IsSmooth2DT 1 ψ) (x y z t : ℝ) :
    derivTZ3 (kzkMultiplier ϕ ψ) x y z t = derivT2 ψ x y z := by
  have h1 : ∀ z' t', derivZ3 (kzkMultiplier ϕ ψ) x y z' t' =
      derivT2 ϕ x y z' + t' * derivT2 ψ x y z' := fun z' t' ↦
    deriv_add_cmul
      ((hϕ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
        (by decide) |>.differentiableAt)
      ((hψ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
        (by decide) |>.differentiableAt)
  rw [derivTZ3_def, derivT3_def, funext (h1 z)]; simp [derivT2_def]

/-- Transverse Laplacian of `kzkMultiplier ϕ ψ` expands as `(ϕ_xx + ϕ_yy) + t (ψ_xx + ψ_yy)`. -/
theorem kzkMultiplier_laplacian {ϕ ψ : ℝ → ℝ → ℝ → ℝ} (hϕ : IsSmooth2DT 2 ϕ)
    (hψ : IsSmooth2DT 2 ψ) (x y z t : ℝ) :
    derivXX3 (kzkMultiplier ϕ ψ) x y z t + derivYY3 (kzkMultiplier ϕ ψ) x y z t =
      (derivXX2 ϕ x y z + derivYY2 ϕ x y z) + t * (derivXX2 ψ x y z + derivYY2 ψ x y z) := by
  have hϕx : IsSmoothRT 2 (fun x' _ ↦ ϕ x' y z) :=
    hϕ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_const))
  have hψx : IsSmoothRT 2 (fun x' _ ↦ ψ x' y z) :=
    hψ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_const))
  have hϕy : IsSmoothRT 2 (fun y' _ ↦ ϕ x y' z) :=
    hϕ.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_const))
  have hψy : IsSmoothRT 2 (fun y' _ ↦ ψ x y' z) :=
    hψ.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_const))
  have hx1 : ∀ x', derivX3 (kzkMultiplier ϕ ψ) x' y z t =
      derivX2 ϕ x' y z + t * derivX2 ψ x' y z := fun x' ↦
    deriv_add_cmul (hϕx.differentiableAt_r (by decide) x' 0)
      (hψx.differentiableAt_r (by decide) x' 0)
  have hy1 : ∀ y', derivY3 (kzkMultiplier ϕ ψ) x y' z t =
      derivY2 ϕ x y' z + t * derivY2 ψ x y' z := fun y' ↦
    deriv_add_cmul (hϕy.differentiableAt_r (by decide) y' 0)
      (hψy.differentiableAt_r (by decide) y' 0)
  have hx2 : derivXX3 (kzkMultiplier ϕ ψ) x y z t = derivXX2 ϕ x y z + t * derivXX2 ψ x y z := by
    rw [derivXX3_def, derivX3_def, funext hx1]
    exact deriv_add_cmul
      ((hϕx.smooth_derivR (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_r le_rfl x 0)
      ((hψx.smooth_derivR (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_r le_rfl x 0)
  have hy2 : derivYY3 (kzkMultiplier ϕ ψ) x y z t = derivYY2 ϕ x y z + t * derivYY2 ψ x y z := by
    rw [derivYY3_def, derivY3_def, funext hy1]
    exact deriv_add_cmul
      ((hϕy.smooth_derivR (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_r le_rfl y 0)
      ((hψy.smooth_derivR (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_r le_rfl y 0)
  rw [hx2, hy2]; ring

/-- Equivalence between the overdetermined multiplier PDE and coefficient system `(ϕ, ψ)`. -/
theorem kzkMultiplier_solves_overdetermined_iff {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    {ϕ ψ : ℝ → ℝ → ℝ → ℝ} (hϕ : IsSmooth2DT 2 ϕ) (hψ : IsSmooth2DT 2 ψ) (x y z : ℝ) :
    IsKZKMultiplierCoeff c₀ ϕ ψ x y z ↔
      ∀ t : ℝ, derivTZ3 (kzkMultiplier ϕ ψ) x y z t =
        (c₀ / 2) * (derivXX3 (kzkMultiplier ϕ ψ) x y z t +
          derivYY3 (kzkMultiplier ϕ ψ) x y z t) := by
  simp only [isKZKMultiplierCoeff_iff,
    kzkMultiplier_derivTZ3 (hϕ.of_le (by decide : (1 : ℕ∞) ≤ 2))
      (hψ.of_le (by decide : (1 : ℕ∞) ≤ 2)),
    kzkMultiplier_laplacian hϕ hψ]
  constructor
  · rintro ⟨h1, h2⟩ t; rw [h1, h2]; field_simp [hc₀]; ring
  · intro hall
    have h0 := hall 0; have h1 := hall 1; simp only [zero_mul, add_zero, one_mul] at h0 h1
    refine ⟨by field_simp [hc₀] at h0 ⊢; linarith, ?_⟩
    exact (mul_eq_zero.mp (by linarith :
      (c₀ / 2) * (derivXX2 ψ x y z + derivYY2 ψ x y z) = 0)).resolve_left
        (div_ne_zero hc₀ two_ne_zero)

/-- Conserved density `T^t` for the Cartesian KZK equation. -/
@[expose] noncomputable def kzkDensityT (δ βTilde c₀ : ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  (ϕ x y z + t * ψ x y z) * (δ * derivTT3 p x y z t +
    2 * βTilde * p x y z t * derivT3 p x y z t - 2 * c₀ ^ 3 * derivZ3 p x y z t) -
    ψ x y z * (δ * derivT3 p x y z t + βTilde * p x y z t ^ 2)

theorem kzkDensityT_def (δ βTilde c₀ : ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ → ℝ → ℝ) :
    kzkDensityT δ βTilde c₀ ϕ ψ p = fun x y z t ↦ (ϕ x y z + t * ψ x y z) *
      (δ * derivTT3 p x y z t + 2 * βTilde * p x y z t * derivT3 p x y z t -
        2 * c₀ ^ 3 * derivZ3 p x y z t) -
      ψ x y z * (δ * derivT3 p x y z t + βTilde * p x y z t ^ 2) := rfl

@[simp] theorem kzkDensityT_apply (δ βTilde c₀ : ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    kzkDensityT δ βTilde c₀ ϕ ψ p x y z t = (ϕ x y z + t * ψ x y z) *
      (δ * derivTT3 p x y z t + 2 * βTilde * p x y z t * derivT3 p x y z t -
        2 * c₀ ^ 3 * derivZ3 p x y z t) -
      ψ x y z * (δ * derivT3 p x y z t + βTilde * p x y z t ^ 2) := rfl

/-- Conserved `x`-flux `T^x` for the Cartesian KZK equation. -/
@[expose] noncomputable def kzkFluxX (c₀ : ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  c₀ ^ 4 * ((ϕ x y z + t * ψ x y z) * derivX3 p x y z t -
    p x y z t * (derivX2 ϕ x y z + t * derivX2 ψ x y z))

theorem kzkFluxX_def (c₀ : ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ → ℝ → ℝ) :
    kzkFluxX c₀ ϕ ψ p = fun x y z t ↦ c₀ ^ 4 * ((ϕ x y z + t * ψ x y z) * derivX3 p x y z t -
      p x y z t * (derivX2 ϕ x y z + t * derivX2 ψ x y z)) := rfl

@[simp] theorem kzkFluxX_apply (c₀ : ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    kzkFluxX c₀ ϕ ψ p x y z t = c₀ ^ 4 * ((ϕ x y z + t * ψ x y z) * derivX3 p x y z t -
      p x y z t * (derivX2 ϕ x y z + t * derivX2 ψ x y z)) := rfl

/-- Conserved `y`-flux `T^y` for the Cartesian KZK equation. -/
@[expose] noncomputable def kzkFluxY (c₀ : ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  c₀ ^ 4 * ((ϕ x y z + t * ψ x y z) * derivY3 p x y z t -
    p x y z t * (derivY2 ϕ x y z + t * derivY2 ψ x y z))

theorem kzkFluxY_def (c₀ : ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ → ℝ → ℝ) :
    kzkFluxY c₀ ϕ ψ p = fun x y z t ↦ c₀ ^ 4 * ((ϕ x y z + t * ψ x y z) * derivY3 p x y z t -
      p x y z t * (derivY2 ϕ x y z + t * derivY2 ψ x y z)) := rfl

@[simp] theorem kzkFluxY_apply (c₀ : ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    kzkFluxY c₀ ϕ ψ p x y z t = c₀ ^ 4 * ((ϕ x y z + t * ψ x y z) * derivY3 p x y z t -
      p x y z t * (derivY2 ϕ x y z + t * derivY2 ψ x y z)) := rfl

/-- Conserved `z`-flux `T^z` for the Cartesian KZK equation. -/
@[expose] def kzkFluxZ (c₀ : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ := 2 * c₀ ^ 3 * p x y z t * ψ x y z

theorem kzkFluxZ_def (c₀ : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ → ℝ → ℝ) :
    kzkFluxZ c₀ ψ p = fun x y z t ↦ 2 * c₀ ^ 3 * p x y z t * ψ x y z := rfl

@[simp] theorem kzkFluxZ_apply (c₀ : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    kzkFluxZ c₀ ψ p x y z t = 2 * c₀ ^ 3 * p x y z t * ψ x y z := rfl

/-- Off-shell characteristic divergence identity for the Cartesian KZK equation. -/
theorem kzk_characteristic_identity {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (δ βTilde : ℝ)
    {ϕ ψ : ℝ → ℝ → ℝ → ℝ} (hϕ : IsSmooth2DT 2 ϕ) (hψ : IsSmooth2DT 2 ψ)
    {p : ℝ → ℝ → ℝ → ℝ → ℝ} (hp : IsSmooth3DT 3 p) (x y z t : ℝ) :
    derivT3 (kzkDensityT δ βTilde c₀ ϕ ψ p) x y z t +
      derivX3 (kzkFluxX c₀ ϕ ψ p) x y z t +
      derivY3 (kzkFluxY c₀ ϕ ψ p) x y z t +
      derivZ3 (kzkFluxZ c₀ ψ p) x y z t =
    kzkMultiplier ϕ ψ x y z t *
      (δ * derivTTT3 p x y z t +
        βTilde * derivTT3 (fun x' y' z' t' ↦ p x' y' z' t' ^ 2) x y z t -
        2 * c₀ ^ 3 * derivZT3 p x y z t + c₀ ^ 4 * (derivXX3 p x y z t + derivYY3 p x y z t)) -
      c₀ ^ 4 * p x y z t *
        (derivXX3 (kzkMultiplier ϕ ψ) x y z t + derivYY3 (kzkMultiplier ϕ ψ) x y z t -
          (2 / c₀) * derivTZ3 (kzkMultiplier ϕ ψ) x y z t) := by
  have hpzt : IsSmoothRT 3 (fun z' t' ↦ p x y z' t') :=
    hp.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)))
  have hpx : IsSmoothRT 3 (fun x' _ ↦ p x' y z t) :=
    hp.comp (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const)))
  have hpy : IsSmoothRT 3 (fun y' _ ↦ p x y' z t) :=
    hp.comp (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_const)))
  have hpt : ContDiff ℝ 3 (fun t' ↦ p x y z t') :=
    hp.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
  have hpz1 : ContDiff ℝ 1 (fun t' ↦ derivZ3 p x y z t') :=
    ((hpzt.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)).comp
      (contDiff_const.prodMk contDiff_id)).of_le (by decide)
  have hdt_Tt : derivT3 (kzkDensityT δ βTilde c₀ ϕ ψ p) x y z t =
      ψ x y z * (-2 * c₀ ^ 3 * derivZ3 p x y z t) + (ϕ x y z + t * ψ x y z) *
        (δ * derivTTT3 p x y z t + βTilde * (2 * derivT3 p x y z t ^ 2 +
          2 * p x y z t * derivTT3 p x y z t) - 2 * c₀ ^ 3 * derivTZ3 p x y z t) := by
    have hsq : ContDiff ℝ 2 (fun u : ℝ ↦ u ^ 2) := contDiff_id.pow 2
    have hdg : deriv (fun u : ℝ ↦ u ^ 2) = fun u : ℝ ↦ 2 * u := by ext u; simp [mul_comm]
    have hddg : deriv (fun u : ℝ ↦ 2 * u) = fun _ : ℝ ↦ 2 := by ext u; simp
    have hd := deriv_kzk_dens1D hsq hpt hpz1 (ϕ x y z) (ψ x y z) δ βTilde c₀ t
    rw [hdg, hddg] at hd
    have hfun : (fun s ↦ (ϕ x y z + s * ψ x y z) * (δ * deriv (deriv (fun t' ↦ p x y z t')) s +
        βTilde * (2 * p x y z s) * deriv (fun t' ↦ p x y z t') s -
        2 * c₀ ^ 3 * derivZ3 p x y z s) -
        ψ x y z * (δ * deriv (fun t' ↦ p x y z t') s + βTilde * p x y z s ^ 2)) =
        fun s ↦ kzkDensityT δ βTilde c₀ ϕ ψ p x y z s := by
      ext s; simp only [kzkDensityT_apply, derivTT3_def, derivT3_def]; ring
    rw [hfun] at hd
    rw [derivT3_def, hd]
    simp only [derivTTT3_def, derivTT3_def, derivTZ3_def, derivT3_def]
  have hdx_Tx : derivX3 (kzkFluxX c₀ ϕ ψ p) x y z t =
      c₀ ^ 4 * ((ϕ x y z + t * ψ x y z) * derivXX3 p x y z t -
        p x y z t * (derivXX2 ϕ x y z + t * derivXX2 ψ x y z)) := by
    have hϕx : ContDiff ℝ 2 (fun x' ↦ ϕ x' y z) :=
      hϕ.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
    have hψx : ContDiff ℝ 2 (fun x' ↦ ψ x' y z) :=
      hψ.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
    have hd := deriv_wron1D hpx t x hϕx.contDiffAt hψx.contDiffAt
    have hcm := congrArg (c₀ ^ 4 * ·) hd
    rw [← deriv_const_mul_field (c₀ ^ 4)] at hcm
    simpa [derivXX3_def, derivX3_def, derivXX2_def, derivX2_def, derivRR_def, derivR_def,
      kzkFluxX_apply] using hcm
  have hdy_Ty : derivY3 (kzkFluxY c₀ ϕ ψ p) x y z t =
      c₀ ^ 4 * ((ϕ x y z + t * ψ x y z) * derivYY3 p x y z t -
        p x y z t * (derivYY2 ϕ x y z + t * derivYY2 ψ x y z)) := by
    have hϕy : ContDiff ℝ 2 (fun y' ↦ ϕ x y' z) :=
      hϕ.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
    have hψy : ContDiff ℝ 2 (fun y' ↦ ψ x y' z) :=
      hψ.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
    have hd := deriv_wron1D hpy t y hϕy.contDiffAt hψy.contDiffAt
    have hcm := congrArg (c₀ ^ 4 * ·) hd
    rw [← deriv_const_mul_field (c₀ ^ 4)] at hcm
    simpa [derivYY3_def, derivY3_def, derivYY2_def, derivY2_def, derivRR_def, derivR_def,
      kzkFluxY_apply] using hcm
  have hψz : IsSmoothRT 1 (fun z' _ ↦ ψ x y z') :=
    (hψ.of_le (by decide : (1 : ℕ∞) ≤ 2)).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_fst))
  have hdz_Tz : derivZ3 (kzkFluxZ c₀ ψ p) x y z t =
      (2 * c₀ ^ 3 * derivZ3 p x y z t) * ψ x y z + 2 * c₀ ^ 3 * p x y z t * derivT2 ψ x y z :=
    (((hpzt.differentiableAt_r (by decide) z t).hasDerivAt.const_mul (2 * c₀ ^ 3)).fun_mul
      (hψz.differentiableAt_r le_rfl z 0).hasDerivAt).deriv
  have hmix : derivTZ3 p x y z t = derivZT3 p x y z t :=
    ((hpzt.of_le (by decide : (2 : ℕ∞) ≤ 3)).derivRT_eq_derivTR le_rfl z t).symm
  rw [hdt_Tt, hdx_Tx, hdy_Ty, hdz_Tz, hmix,
    derivTT3_sq_eq (hp.of_le (by decide : (2 : ℕ∞) ≤ 3)),
    kzkMultiplier_apply, kzkMultiplier_laplacian hϕ hψ,
    kzkMultiplier_derivTZ3 (hϕ.of_le (by decide : (1 : ℕ∞) ≤ 2))
      (hψ.of_le (by decide : (1 : ℕ∞) ≤ 2))]
  field_simp [hc₀]; ring

/-- Local conservation law for solutions of the Cartesian KZK equation. -/
theorem kzk_conservationLaw {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (δ βTilde : ℝ)
    {ϕ ψ : ℝ → ℝ → ℝ → ℝ} (hϕ : IsSmooth2DT 2 ϕ) (hψ : IsSmooth2DT 2 ψ)
    {p : ℝ → ℝ → ℝ → ℝ → ℝ} (hp : IsSmooth3DT 3 p) (x y z t : ℝ)
    (hsol : IsKZKSol δ βTilde c₀ p x y z t) (hcoeff : IsKZKMultiplierCoeff c₀ ϕ ψ x y z) :
    IsConservationLaw3DT (kzkDensityT δ βTilde c₀ ϕ ψ p)
      (kzkFluxX c₀ ϕ ψ p) (kzkFluxY c₀ ϕ ψ p) (kzkFluxZ c₀ ψ p) x y z t := by
  rw [isKZKSol_iff] at hsol
  rw [isConservationLaw3DT_iff, kzk_characteristic_identity hc₀ δ βTilde hϕ hψ hp, hsol,
    (kzkMultiplier_solves_overdetermined_iff hc₀ hϕ hψ x y z).mp hcoeff t]
  field_simp [hc₀]; ring

/-- Polynomial family `ψ_k(x, y, z) = z ^ k` of transverse harmonic multiplier coefficients. -/
@[expose] def kzkFamilyPsi (k : ℕ) (_x _y z : ℝ) : ℝ := z ^ k

theorem kzkFamilyPsi_def (k : ℕ) : kzkFamilyPsi k = fun _ _ z ↦ z ^ k := rfl

@[simp] theorem kzkFamilyPsi_apply (k : ℕ) (x y z : ℝ) : kzkFamilyPsi k x y z = z ^ k := rfl

/-- Matching Poisson family `ϕ_k(x, y, z) = (k / (2 c₀)) z ^ (k - 1) (x ^ 2 + y ^ 2)`. -/
@[expose] noncomputable def kzkFamilyPhi (c₀ : ℝ) (k : ℕ) (x y z : ℝ) : ℝ :=
  ((k : ℝ) / (2 * c₀)) * z ^ (k - 1) * (x ^ 2 + y ^ 2)

theorem kzkFamilyPhi_def (c₀ : ℝ) (k : ℕ) :
    kzkFamilyPhi c₀ k = fun x y z ↦ ((k : ℝ) / (2 * c₀)) * z ^ (k - 1) * (x ^ 2 + y ^ 2) := rfl

@[simp] theorem kzkFamilyPhi_apply (c₀ : ℝ) (k : ℕ) (x y z : ℝ) :
    kzkFamilyPhi c₀ k x y z = ((k : ℝ) / (2 * c₀)) * z ^ (k - 1) * (x ^ 2 + y ^ 2) := rfl

/-- Every `(kzkFamilyPhi c₀ k, kzkFamilyPsi k)` solves the Cartesian KZK multiplier system. -/
theorem isKZKMultiplierCoeff_kzkFamily {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (k : ℕ) (x y z : ℝ) :
    IsKZKMultiplierCoeff c₀ (kzkFamilyPhi c₀ k) (kzkFamilyPsi k) x y z := by
  rw [isKZKMultiplierCoeff_iff]
  have hϕx : ∀ u, derivX2 (kzkFamilyPhi c₀ k) u y z =
      ((k : ℝ) / (2 * c₀)) * z ^ (k - 1) * (2 * u) := fun u ↦ by
    simp [derivX2_def, kzkFamilyPhi_apply]
  have hϕxx : derivXX2 (kzkFamilyPhi c₀ k) x y z = ((k : ℝ) / (2 * c₀)) * z ^ (k - 1) * 2 := by
    rw [derivXX2_def, derivX2_def, funext hϕx]; simp
  have hϕy : ∀ v, derivY2 (kzkFamilyPhi c₀ k) x v z =
      ((k : ℝ) / (2 * c₀)) * z ^ (k - 1) * (2 * v) := fun v ↦ by
    simp [derivY2_def, kzkFamilyPhi_apply]
  have hϕyy : derivYY2 (kzkFamilyPhi c₀ k) x y z = ((k : ℝ) / (2 * c₀)) * z ^ (k - 1) * 2 := by
    rw [derivYY2_def, derivY2_def, funext hϕy]; simp
  refine ⟨?_, by simp [derivXX2_def, derivYY2_def, derivX2_def, derivY2_def, kzkFamilyPsi_apply]⟩
  rw [hϕxx, hϕyy]; simp [derivT2_def, kzkFamilyPsi_apply]; field_simp [hc₀]; ring

/-- Existence of infinitely many linearly independent conservation laws for Cartesian KZK. -/
theorem exists_infinite_kzk_conservationLaws {δ βTilde c₀ : ℝ} (hc₀ : c₀ ≠ 0) :
    ∃ (p : ℝ → ℝ → ℝ → ℝ → ℝ) (ϕ ψ : ℕ → ℝ → ℝ → ℝ → ℝ),
      IsSmooth3DT 3 p ∧ (∀ x y z t, IsKZKSol δ βTilde c₀ p x y z t) ∧
      (∀ k, IsSmooth2DT 2 (ϕ k) ∧ IsSmooth2DT 2 (ψ k)) ∧
      (∀ k x y z, IsKZKMultiplierCoeff c₀ (ϕ k) (ψ k) x y z) ∧
      (∀ k x y z t, IsConservationLaw3DT (kzkDensityT δ βTilde c₀ (ϕ k) (ψ k) p)
        (kzkFluxX c₀ (ϕ k) (ψ k) p) (kzkFluxY c₀ (ϕ k) (ψ k) p) (kzkFluxZ c₀ (ψ k) p) x y z t) ∧
      LinearIndependent ℝ (fun k : ℕ ↦ fun z : ℝ ↦ kzkFluxZ c₀ (ψ k) p 1 0 z 0) := by
  have hp : IsSmooth3DT 3 (fun x' y' _ _ ↦ x' - y') :=
    (contDiff_fst : ContDiff ℝ 3 (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.1)).sub (contDiff_fst.comp contDiff_snd)
  have hsol : ∀ x y z t, IsKZKSol δ βTilde c₀ (fun x' y' _ _ ↦ x' - y') x y z t := fun x y z t ↦ by
    rw [isKZKSol_iff]
    simp [derivTTT3_def, derivTT3_def, derivZT3_def, derivZ3_def, derivXX3_def, derivYY3_def,
      derivX3_def, derivY3_def, derivT3_def]
  have hϕ : ∀ k, IsSmooth2DT 2 (kzkFamilyPhi c₀ k) := fun k ↦
    (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow (k - 1))).mul
      (((contDiff_fst : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ p.1)).pow 2).add
        ((contDiff_fst.comp contDiff_snd).pow 2))
  have hψ : ∀ k, IsSmooth2DT 2 (kzkFamilyPsi k) := fun k ↦ (contDiff_snd.comp contDiff_snd).pow k
  refine ⟨fun x y _ _ ↦ x - y, kzkFamilyPhi c₀, kzkFamilyPsi, hp, hsol, fun k ↦ ⟨hϕ k, hψ k⟩,
    isKZKMultiplierCoeff_kzkFamily hc₀, fun k x y z t ↦ kzk_conservationLaw hc₀ δ βTilde
      (hϕ k) (hψ k) hp x y z t (hsol x y z t) (isKZKMultiplierCoeff_kzkFamily hc₀ k x y z), ?_⟩
  have hflux : (fun k : ℕ ↦ fun z : ℝ ↦
        kzkFluxZ c₀ (kzkFamilyPsi k) (fun x' y' _ _ ↦ x' - y') 1 0 z 0) =
        fun k : ℕ ↦ fun z : ℝ ↦ (2 * c₀ ^ 3) * z ^ k := by
    ext k z; simp [kzkFluxZ_apply, kzkFamilyPsi_apply]
  rw [hflux]; exact monomial_linearIndependent (mul_ne_zero two_ne_zero (pow_ne_zero 3 hc₀))

/-- Full characterization of the Section 5.1 overdetermined multiplier PDE
`(\ref{overdetermined_system_multiplier_KZK})` for `(x, y, z, t)`-dependent multipliers `Λ`:
every `C³` solution of `Λ_{tt} = 0` and `Λ_{tz} = (c₀ / 2) * (Λ_{xx} + Λ_{yy})` equals
`kzkMultiplier ϕ ψ` with `ϕ x y z = Λ x y z 0`, `ψ x y z = derivT3 Λ x y z 0`, and `(ϕ, ψ)`
satisfying `IsKZKMultiplierCoeff c₀ ϕ ψ`. -/
theorem isKZKMultiplier_of_overdetermined {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    {Λ : ℝ → ℝ → ℝ → ℝ → ℝ} (hΛ : IsSmooth3DT 3 Λ)
    (htt : ∀ x y z t, derivTT3 Λ x y z t = 0)
    (htz : ∀ x y z t, derivTZ3 Λ x y z t =
      (c₀ / 2) * (derivXX3 Λ x y z t + derivYY3 Λ x y z t)) :
    IsSmooth2DT 2 (fun x y z ↦ Λ x y z 0) ∧
      IsSmooth2DT 2 (fun x y z ↦ derivT3 Λ x y z 0) ∧
      (∀ x y z t, Λ x y z t =
        kzkMultiplier (fun x y z ↦ Λ x y z 0) (fun x y z ↦ derivT3 Λ x y z 0) x y z t) ∧
      (∀ x y z, IsKZKMultiplierCoeff c₀
        (fun x y z ↦ Λ x y z 0) (fun x y z ↦ derivT3 Λ x y z 0) x y z) := by
  let ϕ : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ Λ x y z 0
  let ψ : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ derivT3 Λ x y z 0
  have hΛc : ContDiff ℝ 3 (fun q : ℝ × ℝ × ℝ × ℝ ↦ Λ q.1 q.2.1 q.2.2.1 q.2.2.2) := hΛ
  have hslice : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1, q.2.2, (0 : ℝ))) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const))
  have hϕ : IsSmooth2DT 2 ϕ := (hΛc.of_le (by decide)).comp hslice
  have hΛd : Differentiable ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ Λ q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    hΛc.differentiable (by decide)
  have hFd : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ ↦
      fderiv ℝ (fun p : ℝ × ℝ × ℝ × ℝ ↦ Λ p.1 p.2.1 p.2.2.1 p.2.2.2) q (0, 0, 0, 1)) :=
    (hΛc.fderiv_right (by exact_mod_cast (by decide : (2 : ℕ∞) + 1 ≤ 3))).clm_apply
      contDiff_const
  have hψ : IsSmooth2DT 2 ψ := by
    rw [isSmooth2DT_iff]
    have heq : (fun q : ℝ × ℝ × ℝ ↦ ψ q.1 q.2.1 q.2.2) =
        fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun p : ℝ × ℝ × ℝ × ℝ ↦ Λ p.1 p.2.1 p.2.2.1 p.2.2.2)
          (q.1, q.2.1, q.2.2, 0) (0, 0, 0, 1) :=
      funext fun q ↦ derivT3_eq_fderiv hΛd q.1 q.2.1 q.2.2 0
    rw [heq]
    exact hFd.comp hslice
  have heq : ∀ x y z t, Λ x y z t = kzkMultiplier ϕ ψ x y z t := fun x y z t ↦ by
    have ht : ContDiff ℝ 2 (fun s : ℝ ↦ Λ x y z s) :=
      (hΛc.of_le (by decide)).comp (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
    have h2 : ∀ s, deriv (deriv (fun t' ↦ Λ x y z t')) s = 0 := fun s ↦ by
      have hs := htt x y z s
      rw [derivTT3_def, derivT3_def] at hs
      change deriv (fun t' ↦ deriv (fun t'' ↦ Λ x y z t'') t') s = 0 at hs
      exact hs
    simpa [kzkMultiplier_apply, ϕ, ψ, derivT3_def] using affine_of_deriv_deriv_eq_zero ht h2 t
  have hΛeq : Λ = kzkMultiplier ϕ ψ :=
    funext fun x ↦ funext fun y ↦ funext fun z ↦ funext (heq x y z)
  refine ⟨hϕ, hψ, heq, fun x y z ↦ ?_⟩
  rw [kzkMultiplier_solves_overdetermined_iff hc₀ hϕ hψ x y z]
  intro t
  have h := htz x y z t
  rwa [hΛeq] at h

/-- Full jet-space characterization of `(\ref{overdetermined_system_multiplier_KZK})` for a
low-order multiplier `Λ(x, y, z, t, p, p_x, p_y, p_z, p_t)`: vanishing partial derivatives in
`(p, p_x, p_y, p_z, p_t)` together with `Λ_{tt} = 0` and `Λ_{tz} = (c₀ / 2) * (Λ_{xx} + Λ_{yy})`
imply that `Λ` is independent of the jet variables and has the exact form `kzkMultiplier ϕ ψ`
for `(ϕ, ψ)` satisfying `IsKZKMultiplierCoeff c₀`. -/
theorem isKZKJetMultiplier_of_overdetermined {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    {Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hΛ : ContDiff ℝ 3 (fun q : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ × ℝ) ↦
      Λ q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2))
    (hp : ∀ x y z t p px py pz pt, deriv (fun u ↦ Λ x y z t u px py pz pt) p = 0)
    (hpx : ∀ x y z t p px py pz pt, deriv (fun u ↦ Λ x y z t p u py pz pt) px = 0)
    (hpy : ∀ x y z t p px py pz pt, deriv (fun u ↦ Λ x y z t p px u pz pt) py = 0)
    (hpz : ∀ x y z t p px py pz pt, deriv (fun u ↦ Λ x y z t p px py u pt) pz = 0)
    (hpt : ∀ x y z t p px py pz pt, deriv (fun u ↦ Λ x y z t p px py pz u) pt = 0)
    (htt : ∀ x y z t p px py pz pt,
      derivTT3 (fun x' y' z' t' ↦ Λ x' y' z' t' p px py pz pt) x y z t = 0)
    (htz : ∀ x y z t p px py pz pt,
      derivTZ3 (fun x' y' z' t' ↦ Λ x' y' z' t' p px py pz pt) x y z t =
        (c₀ / 2) * (derivXX3 (fun x' y' z' t' ↦ Λ x' y' z' t' p px py pz pt) x y z t +
          derivYY3 (fun x' y' z' t' ↦ Λ x' y' z' t' p px py pz pt) x y z t)) :
    IsSmooth2DT 2 (fun x y z ↦ Λ x y z 0 0 0 0 0 0) ∧
      IsSmooth2DT 2 (fun x y z ↦ derivT3 (fun x' y' z' t' ↦ Λ x' y' z' t' 0 0 0 0 0) x y z 0) ∧
      (∀ x y z t p px py pz pt, Λ x y z t p px py pz pt =
        kzkMultiplier (fun x y z ↦ Λ x y z 0 0 0 0 0 0)
          (fun x y z ↦ derivT3 (fun x' y' z' t' ↦ Λ x' y' z' t' 0 0 0 0 0) x y z 0) x y z t) ∧
      (∀ x y z, IsKZKMultiplierCoeff c₀ (fun x y z ↦ Λ x y z 0 0 0 0 0 0)
        (fun x y z ↦ derivT3 (fun x' y' z' t' ↦ Λ x' y' z' t' 0 0 0 0 0) x y z 0) x y z) := by
  have hΛd : Differentiable ℝ (fun q : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ × ℝ) ↦
      Λ q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) :=
    hΛ.differentiable (by decide)
  have hindep : ∀ x y z t p px py pz pt, Λ x y z t p px py pz pt = Λ x y z t 0 0 0 0 0 := by
    intro x y z t p px py pz pt
    exact (is_const_of_deriv_eq_zero
        (hΛd.comp (f := fun u ↦ ((x, y, z, t), (p, px, py, pz, u))) (by fun_prop))
        (hpt x y z t p px py pz) pt 0).trans
      ((is_const_of_deriv_eq_zero
          (hΛd.comp (f := fun u ↦ ((x, y, z, t), (p, px, py, u, 0))) (by fun_prop))
          (fun u ↦ hpz x y z t p px py u 0) pz 0).trans
        ((is_const_of_deriv_eq_zero
            (hΛd.comp (f := fun u ↦ ((x, y, z, t), (p, px, u, 0, 0))) (by fun_prop))
            (fun u ↦ hpy x y z t p px u 0 0) py 0).trans
          ((is_const_of_deriv_eq_zero
              (hΛd.comp (f := fun u ↦ ((x, y, z, t), (p, u, 0, 0, 0))) (by fun_prop))
              (fun u ↦ hpx x y z t p u 0 0 0) px 0).trans
            (is_const_of_deriv_eq_zero
              (hΛd.comp (f := fun u ↦ ((x, y, z, t), (u, 0, 0, 0, 0))) (by fun_prop))
              (fun u ↦ hp x y z t u 0 0 0 0) p 0))))
  have hΛ₀ : IsSmooth3DT 3 (fun x y z t ↦ Λ x y z t 0 0 0 0 0) := by
    rw [isSmooth3DT_iff]
    exact hΛ.comp (contDiff_id.prodMk (contDiff_const (c := ((0 : ℝ), 0, 0, 0, 0))))
  have hres := isKZKMultiplier_of_overdetermined hc₀ hΛ₀
    (fun x y z t ↦ htt x y z t 0 0 0 0 0) (fun x y z t ↦ htz x y z t 0 0 0 0 0)
  exact ⟨hres.1, hres.2.1, fun x y z t p px py pz pt ↦
    (hindep x y z t p px py pz pt).trans (hres.2.2.1 x y z t), hres.2.2.2⟩

/-- Concrete smooth non-constant nonlinear solution witness
`p(x, y, z, t) = t - (βTilde / (2 * c₀ ^ 4)) * (x ^ 2 + y ^ 2)` to Cartesian KZK
with `p_t = 1 ≠ 0` and `(p ^ 2)_{tt} = 2 ≠ 0`. -/
@[expose] noncomputable def kzkNonlinearWitness (βTilde c₀ : ℝ) (x y _z t : ℝ) : ℝ :=
  t - (βTilde / (2 * c₀ ^ 4)) * (x ^ 2 + y ^ 2)

theorem kzkNonlinearWitness_def (βTilde c₀ : ℝ) :
    kzkNonlinearWitness βTilde c₀ =
      fun x y _ t ↦ t - (βTilde / (2 * c₀ ^ 4)) * (x ^ 2 + y ^ 2) := rfl

@[simp] theorem kzkNonlinearWitness_apply (βTilde c₀ x y z t : ℝ) :
    kzkNonlinearWitness βTilde c₀ x y z t = t - (βTilde / (2 * c₀ ^ 4)) * (x ^ 2 + y ^ 2) := rfl

theorem kzkNonlinearWitness_smooth (βTilde c₀ : ℝ) :
    IsSmooth3DT 3 (kzkNonlinearWitness βTilde c₀) := by
  rw [isSmooth3DT_iff]
  exact (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).sub
    (contDiff_const.mul ((contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)))

theorem kzkNonlinearWitness_derivT3 (βTilde c₀ x y z t : ℝ) :
    derivT3 (kzkNonlinearWitness βTilde c₀) x y z t = 1 := by
  rw [derivT3_def]; exact ((hasDerivAt_id t).sub_const _).deriv

theorem kzkNonlinearWitness_sq_derivTT3 (βTilde c₀ x y z t : ℝ) :
    derivTT3 (fun x' y' z' t' ↦ kzkNonlinearWitness βTilde c₀ x' y' z' t' ^ 2) x y z t = 2 := by
  have hp2 : IsSmooth3DT 2 (kzkNonlinearWitness βTilde c₀) :=
    (kzkNonlinearWitness_smooth βTilde c₀).of_le (by decide : (2 : ℕ∞) ≤ 3)
  have htt : derivTT3 (kzkNonlinearWitness βTilde c₀) x y z t = 0 := by
    rw [derivTT3_def, derivT3_def, funext fun t' ↦ kzkNonlinearWitness_derivT3 βTilde c₀ x y z t',
      deriv_const]
  rw [derivTT3_sq_eq hp2, kzkNonlinearWitness_derivT3, htt]; ring

theorem isKZKSol_kzkNonlinearWitness {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (δ βTilde x y z t : ℝ) :
    IsKZKSol δ βTilde c₀ (kzkNonlinearWitness βTilde c₀) x y z t := by
  rw [isKZKSol_iff]
  have h1t : ∀ t', derivT3 (kzkNonlinearWitness βTilde c₀) x y z t' = 1 :=
    fun t' ↦ kzkNonlinearWitness_derivT3 βTilde c₀ x y z t'
  have httt : derivTTT3 (kzkNonlinearWitness βTilde c₀) x y z t = 0 := by
    have h2 : ∀ t', derivTT3 (kzkNonlinearWitness βTilde c₀) x y z t' = 0 := fun t' ↦ by
      rw [derivTT3_def, derivT3_def, funext h1t, deriv_const]
    rw [derivTTT3_def, derivT3_def, funext h2, deriv_const]
  have hzt : derivZT3 (kzkNonlinearWitness βTilde c₀) x y z t = 0 := by
    rw [derivZT3_def, derivZ3_def, funext fun z' ↦ kzkNonlinearWitness_derivT3 βTilde c₀ x y z' t,
      deriv_const]
  have hx1 : ∀ x', derivX3 (kzkNonlinearWitness βTilde c₀) x' y z t =
      -(βTilde / c₀ ^ 4) * x' := fun x' ↦ by
    rw [derivX3_def]
    exact (((hasDerivAt_const x' t).sub ((((hasDerivAt_id x').pow 2).add_const (y ^ 2)).const_mul
      (βTilde / (2 * c₀ ^ 4)))).deriv).trans (by dsimp; ring)
  have hxx : derivXX3 (kzkNonlinearWitness βTilde c₀) x y z t = -(βTilde / c₀ ^ 4) := by
    rw [derivXX3_def, derivX3_def, funext hx1]
    exact (((hasDerivAt_id x).const_mul (-(βTilde / c₀ ^ 4))).deriv).trans (by ring)
  have hy1 : ∀ y', derivY3 (kzkNonlinearWitness βTilde c₀) x y' z t =
      -(βTilde / c₀ ^ 4) * y' := fun y' ↦ by
    rw [derivY3_def]
    exact (((hasDerivAt_const y' t).sub ((((hasDerivAt_id y').pow 2).const_add (x ^ 2)).const_mul
      (βTilde / (2 * c₀ ^ 4)))).deriv).trans (by dsimp; ring)
  have hyy : derivYY3 (kzkNonlinearWitness βTilde c₀) x y z t = -(βTilde / c₀ ^ 4) := by
    rw [derivYY3_def, derivY3_def, funext hy1]
    exact (((hasDerivAt_id y).const_mul (-(βTilde / c₀ ^ 4))).deriv).trans (by ring)
  rw [httt, kzkNonlinearWitness_sq_derivTT3, hzt, hxx, hyy]; field_simp [hc₀]; ring

/-- Infinite linearly independent family of conservation laws for the nontrivial nonlinear
Cartesian KZK solution `kzkNonlinearWitness βTilde c₀` (`p_t ≠ 0` and `(p ^ 2)_{tt} ≠ 0`). -/
theorem exists_infinite_kzk_nonlinear_conservationLaws (δ βTilde : ℝ) {c₀ : ℝ} (hc₀ : c₀ ≠ 0) :
    ∃ (p : ℝ → ℝ → ℝ → ℝ → ℝ) (ϕ ψ : ℕ → ℝ → ℝ → ℝ → ℝ),
      IsSmooth3DT 3 p ∧ (∀ x y z t, IsKZKSol δ βTilde c₀ p x y z t) ∧
      (∀ x y z t, derivT3 p x y z t ≠ 0) ∧
      (∀ x y z t, derivTT3 (fun x' y' z' t' ↦ p x' y' z' t' ^ 2) x y z t ≠ 0) ∧
      (∀ k, IsSmooth2DT 2 (ϕ k) ∧ IsSmooth2DT 2 (ψ k)) ∧
      (∀ k x y z, IsKZKMultiplierCoeff c₀ (ϕ k) (ψ k) x y z) ∧
      (∀ k x y z t, IsConservationLaw3DT (kzkDensityT δ βTilde c₀ (ϕ k) (ψ k) p)
        (kzkFluxX c₀ (ϕ k) (ψ k) p) (kzkFluxY c₀ (ϕ k) (ψ k) p) (kzkFluxZ c₀ (ψ k) p) x y z t) ∧
      LinearIndependent ℝ (fun k : ℕ ↦ fun z : ℝ ↦ kzkFluxZ c₀ (ψ k) p 0 0 z 1) := by
  let p := kzkNonlinearWitness βTilde c₀
  have hp : IsSmooth3DT 3 p := kzkNonlinearWitness_smooth βTilde c₀
  have hϕ : ∀ k, IsSmooth2DT 2 (kzkFamilyPhi c₀ k) := fun k ↦
    (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow (k - 1))).mul
      (((contDiff_fst : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ q.1)).pow 2).add
        ((contDiff_fst.comp contDiff_snd).pow 2))
  have hψ : ∀ k, IsSmooth2DT 2 (kzkFamilyPsi k) := fun k ↦ (contDiff_snd.comp contDiff_snd).pow k
  refine ⟨p, kzkFamilyPhi c₀, kzkFamilyPsi, hp,
    fun x y z t ↦ isKZKSol_kzkNonlinearWitness hc₀ δ βTilde x y z t,
    fun x y z t ↦ by rw [kzkNonlinearWitness_derivT3]; exact one_ne_zero,
    fun x y z t ↦ by rw [kzkNonlinearWitness_sq_derivTT3]; exact two_ne_zero,
    fun k ↦ ⟨hϕ k, hψ k⟩, isKZKMultiplierCoeff_kzkFamily hc₀,
    fun k x y z t ↦ kzk_conservationLaw hc₀ δ βTilde (hϕ k) (hψ k) hp x y z t
      (isKZKSol_kzkNonlinearWitness hc₀ δ βTilde x y z t)
      (isKZKMultiplierCoeff_kzkFamily hc₀ k x y z), ?_⟩
  have hflux : (fun k : ℕ ↦ fun z : ℝ ↦ kzkFluxZ c₀ (kzkFamilyPsi k) p 0 0 z 1) =
        fun k : ℕ ↦ fun z : ℝ ↦ (2 * c₀ ^ 3) * z ^ k := by
    ext k z; simp [p, kzkFluxZ_apply, kzkFamilyPsi_apply, kzkNonlinearWitness_apply]
  rw [hflux]; exact monomial_linearIndependent (mul_ne_zero two_ne_zero (pow_ne_zero 3 hc₀))

/-! ### Subsection 5.2: Cylindrical, spherical, and generalized radial KZK equation -/

/-- Mixed partial derivative `∂²f / (∂z ∂t)` on `(r, z, t)` domains (`ℝ → ℝ → ℝ → ℝ`). -/
@[expose] noncomputable def derivZT2 (f : ℝ → ℝ → ℝ → ℝ) (r z t : ℝ) : ℝ :=
  derivY2 (derivT2 f) r z t

theorem derivZT2_def (f : ℝ → ℝ → ℝ → ℝ) : derivZT2 f = fun r z t ↦ derivY2 (derivT2 f) r z t := rfl

@[simp] theorem derivZT2_apply (f : ℝ → ℝ → ℝ → ℝ) (r z t : ℝ) :
    derivZT2 f r z t = derivY2 (derivT2 f) r z t := rfl

/-- Original form of the cylindrical KZK equation on `(r, z, t)`. -/
@[expose] noncomputable def IsKZKCylinderOriginalSol (c₀ δ β ρ₀ : ℝ)
    (p : ℝ → ℝ → ℝ → ℝ) (r z t : ℝ) : Prop :=
  derivXX2 p r z t + derivX2 p r z t / r + (δ / c₀ ^ 4) * derivTTT2 p r z t +
    (β / (ρ₀ * c₀ ^ 4)) * derivTT2 (fun r' z' t' ↦ p r' z' t' ^ 2) r z t -
    (2 / c₀) * derivZT2 p r z t = 0

@[simp] theorem isKZKCylinderOriginalSol_iff (c₀ δ β ρ₀ : ℝ) (p : ℝ → ℝ → ℝ → ℝ) (r z t : ℝ) :
    IsKZKCylinderOriginalSol c₀ δ β ρ₀ p r z t ↔
      derivXX2 p r z t + derivX2 p r z t / r + (δ / c₀ ^ 4) * derivTTT2 p r z t +
        (β / (ρ₀ * c₀ ^ 4)) * derivTT2 (fun r' z' t' ↦ p r' z' t' ^ 2) r z t -
        (2 / c₀) * derivZT2 p r z t = 0 := Iff.rfl

/-- Generalized radial KZK equation unifying cylindrical (`m = 1/2`), spherical (`m = 1`),
and arbitrary nonlinear response `F(p)` on `(r, z, t)`. -/
@[expose] noncomputable def IsKZKRadialSol (c₀ δ βTilde m : ℝ) (F : ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ) (r z t : ℝ) : Prop :=
  c₀ ^ 4 * (derivXX2 p r z t + 2 * m * derivX2 p r z t / r) + δ * derivTTT2 p r z t +
    βTilde * derivTT2 (fun r' z' t' ↦ F (p r' z' t')) r z t - 2 * c₀ ^ 3 * derivZT2 p r z t = 0

@[simp] theorem isKZKRadialSol_iff (c₀ δ βTilde m : ℝ) (F : ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ) (r z t : ℝ) :
    IsKZKRadialSol c₀ δ βTilde m F p r z t ↔
      c₀ ^ 4 * (derivXX2 p r z t + 2 * m * derivX2 p r z t / r) + δ * derivTTT2 p r z t +
        βTilde * derivTT2 (fun r' z' t' ↦ F (p r' z' t')) r z t -
        2 * c₀ ^ 3 * derivZT2 p r z t = 0 := Iff.rfl

/-- Equivalence between the original cylindrical KZK equation and `m = 1/2`, `F(p) = p ^ 2`. -/
theorem isKZKCylinderOriginalSol_iff_isKZKRadialSol {c₀ δ β ρ₀ βTilde : ℝ}
    (hc₀ : c₀ ≠ 0) (hρ₀ : ρ₀ ≠ 0) (hβ : βTilde = β / ρ₀) (p : ℝ → ℝ → ℝ → ℝ) (r z t : ℝ) :
    IsKZKCylinderOriginalSol c₀ δ β ρ₀ p r z t ↔
      IsKZKRadialSol c₀ δ βTilde (1 / 2) (fun u ↦ u ^ 2) p r z t := by
  simp only [isKZKCylinderOriginalSol_iff, isKZKRadialSol_iff, hβ]; constructor <;> intro h
  · have hmul := congrArg (c₀ ^ 4 * ·) h
    simp only [mul_zero] at hmul; field_simp [hc₀, hρ₀] at hmul ⊢; linarith
  · field_simp [hc₀, hρ₀] at h ⊢; linarith

/-- Low-order multiplier `Λ(r, z, t) = ϕ(r, z) + t * ψ(r, z)` for radial KZK. -/
@[expose] def kzkRadialMultiplier (ϕ ψ : ℝ → ℝ → ℝ) (r z t : ℝ) : ℝ := ϕ r z + t * ψ r z

theorem kzkRadialMultiplier_def (ϕ ψ : ℝ → ℝ → ℝ) :
    kzkRadialMultiplier ϕ ψ = fun r z t ↦ ϕ r z + t * ψ r z := rfl

@[simp] theorem kzkRadialMultiplier_apply (ϕ ψ : ℝ → ℝ → ℝ) (r z t : ℝ) :
    kzkRadialMultiplier ϕ ψ r z t = ϕ r z + t * ψ r z := rfl

/-- Coefficient PDE system for radial KZK multiplier coefficients `(ϕ, ψ)` on `(r, z)`. -/
@[expose] noncomputable def IsKZKRadialMultiplierCoeff (c₀ m : ℝ)
    (ϕ ψ : ℝ → ℝ → ℝ) (r z : ℝ) : Prop :=
  derivRR ϕ r z - (2 * m / r) * derivR ϕ r z + (2 * m / r ^ 2) * ϕ r z =
    (2 / c₀) * derivT ψ r z ∧
  derivRR ψ r z - (2 * m / r) * derivR ψ r z + (2 * m / r ^ 2) * ψ r z = 0

@[simp] theorem isKZKRadialMultiplierCoeff_iff (c₀ m : ℝ) (ϕ ψ : ℝ → ℝ → ℝ) (r z : ℝ) :
    IsKZKRadialMultiplierCoeff c₀ m ϕ ψ r z ↔
      derivRR ϕ r z - (2 * m / r) * derivR ϕ r z + (2 * m / r ^ 2) * ϕ r z =
        (2 / c₀) * derivT ψ r z ∧
      derivRR ψ r z - (2 * m / r) * derivR ψ r z + (2 * m / r ^ 2) * ψ r z = 0 := Iff.rfl

private lemma eventually_contDiffAt_r {f : ℝ → ℝ → ℝ} {r z : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (r, z)) :
    ∀ᶠ r' in nhds r, ContDiffAt ℝ 2 (Function.uncurry f) (r', z) :=
  (continuous_id.prodMk continuous_const).continuousAt.eventually (hf.eventually (by simp))

private lemma kzkRadialMultiplier_derivX2 {ϕ ψ : ℝ → ℝ → ℝ} {r z : ℝ}
    (hϕ : ContDiffAt ℝ 2 (Function.uncurry ϕ) (r, z))
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (r, z)) (t : ℝ) :
    derivX2 (kzkRadialMultiplier ϕ ψ) r z t = derivR ϕ r z + t * derivR ψ r z := by
  have hϕr : DifferentiableAt ℝ (fun r' ↦ ϕ r' z) r :=
    (hϕ.comp r (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by decide)
  have hψr : DifferentiableAt ℝ (fun r' ↦ ψ r' z) r :=
    (hψ.comp r (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by decide)
  exact deriv_add_cmul hϕr hψr

private lemma kzkRadialMultiplier_derivXX2 {ϕ ψ : ℝ → ℝ → ℝ} {r z : ℝ}
    (hϕ : ContDiffAt ℝ 2 (Function.uncurry ϕ) (r, z))
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (r, z)) (t : ℝ) :
    derivXX2 (kzkRadialMultiplier ϕ ψ) r z t = derivRR ϕ r z + t * derivRR ψ r z := by
  have hev : (fun r' ↦ derivX2 (kzkRadialMultiplier ϕ ψ) r' z t) =ᶠ[nhds r]
      fun r' ↦ derivR ϕ r' z + t * derivR ψ r' z := by
    filter_upwards [eventually_contDiffAt_r hϕ, eventually_contDiffAt_r hψ] with r' hϕ' hψ'
    exact kzkRadialMultiplier_derivX2 hϕ' hψ' t
  have hϕr0 : ContDiffAt ℝ 2 (fun r' ↦ ϕ r' z) r :=
    hϕ.comp r (contDiff_id.prodMk contDiff_const).contDiffAt
  have hψr0 : ContDiffAt ℝ 2 (fun r' ↦ ψ r' z) r :=
    hψ.comp r (contDiff_id.prodMk contDiff_const).contDiffAt
  have hϕ1 : DifferentiableAt ℝ (fun r' ↦ derivR ϕ r' z) r := by
    simpa [derivR_def] using (hϕr0.derivWithin (m := 1)
      (by exact_mod_cast (by decide : (1 : ℕ∞) + 1 ≤ 2))).differentiableAt (by decide)
  have hψ1 : DifferentiableAt ℝ (fun r' ↦ derivR ψ r' z) r := by
    simpa [derivR_def] using (hψr0.derivWithin (m := 1)
      (by exact_mod_cast (by decide : (1 : ℕ∞) + 1 ≤ 2))).differentiableAt (by decide)
  rw [derivXX2_def, derivX2_def, hev.deriv_eq]
  exact deriv_add_cmul hϕ1 hψ1

private lemma kzkRadialMultiplier_derivTY2 {ϕ ψ : ℝ → ℝ → ℝ} {r z : ℝ}
    (hϕ : ContDiffAt ℝ 2 (Function.uncurry ϕ) (r, z))
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (r, z)) (t : ℝ) :
    derivTY2 (kzkRadialMultiplier ϕ ψ) r z t = derivT ψ r z := by
  have hϕz : DifferentiableAt ℝ (fun z' ↦ ϕ r z') z :=
    (hϕ.comp z (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by decide)
  have hψz : DifferentiableAt ℝ (fun z' ↦ ψ r z') z :=
    (hψ.comp z (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by decide)
  have h1 : ∀ t', derivY2 (kzkRadialMultiplier ϕ ψ) r z t' =
      derivT ϕ r z + t' * derivT ψ r z := fun t' ↦ deriv_add_cmul hϕz hψz
  rw [derivTY2_def, derivT2_def, funext h1]; simp

/-- Equivalence between the overdetermined radial multiplier PDE and `(ϕ, ψ)` PDEs. -/
theorem kzkRadialMultiplier_solves_overdetermined_iff {c₀ r : ℝ} (hc₀ : c₀ ≠ 0) (hr : r ≠ 0)
    (m : ℝ) {ϕ ψ : ℝ → ℝ → ℝ} (z : ℝ)
    (hϕ : ContDiffAt ℝ 2 (Function.uncurry ϕ) (r, z))
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (r, z)) :
    IsKZKRadialMultiplierCoeff c₀ m ϕ ψ r z ↔
      ∀ t : ℝ, derivXX2 (kzkRadialMultiplier ϕ ψ) r z t =
        (2 / c₀) * derivTY2 (kzkRadialMultiplier ϕ ψ) r z t + (2 * m / r ^ 2) *
          (r * derivX2 (kzkRadialMultiplier ϕ ψ) r z t - kzkRadialMultiplier ϕ ψ r z t) := by
  simp only [isKZKRadialMultiplierCoeff_iff, kzkRadialMultiplier_derivX2 hϕ hψ,
    kzkRadialMultiplier_derivXX2 hϕ hψ, kzkRadialMultiplier_derivTY2 hϕ hψ,
    kzkRadialMultiplier_apply]
  constructor
  · rintro ⟨h1, h2⟩ t; field_simp [hc₀, hr] at h1 h2 ⊢; linear_combination h1 + c₀ * t * h2
  · intro hall
    have h0 := hall 0; have h1 := hall 1; simp only [zero_mul, add_zero, one_mul] at h0 h1
    refine ⟨by field_simp [hc₀, hr] at h0 ⊢; linarith, ?_⟩
    have hsub : c₀ * (r * (r * derivRR ψ r z - 2 * m * derivR ψ r z) + 2 * m * ψ r z) = 0 := by
      field_simp [hc₀, hr] at h0 h1; linarith
    have hψeq := (mul_eq_zero.mp hsub).resolve_left hc₀; field_simp [hr]; linear_combination hψeq

/-- Conserved density `T^t` for the generalized radial KZK equation. -/
@[expose] noncomputable def kzkRadialDensityT (δ βTilde c₀ : ℝ) (F : ℝ → ℝ)
    (ϕ ψ : ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ → ℝ) (r z t : ℝ) : ℝ :=
  (ϕ r z + t * ψ r z) * (δ * derivTT2 p r z t +
    βTilde * deriv F (p r z t) * derivT2 p r z t - 2 * c₀ ^ 3 * derivY2 p r z t) -
    ψ r z * (δ * derivT2 p r z t + βTilde * F (p r z t))

theorem kzkRadialDensityT_def (δ βTilde c₀ : ℝ) (F : ℝ → ℝ)
    (ϕ ψ : ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ → ℝ) :
    kzkRadialDensityT δ βTilde c₀ F ϕ ψ p = fun r z t ↦ (ϕ r z + t * ψ r z) *
      (δ * derivTT2 p r z t + βTilde * deriv F (p r z t) * derivT2 p r z t -
        2 * c₀ ^ 3 * derivY2 p r z t) -
      ψ r z * (δ * derivT2 p r z t + βTilde * F (p r z t)) := rfl

@[simp] theorem kzkRadialDensityT_apply (δ βTilde c₀ : ℝ) (F : ℝ → ℝ)
    (ϕ ψ : ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ → ℝ) (r z t : ℝ) :
    kzkRadialDensityT δ βTilde c₀ F ϕ ψ p r z t = (ϕ r z + t * ψ r z) *
      (δ * derivTT2 p r z t + βTilde * deriv F (p r z t) * derivT2 p r z t -
        2 * c₀ ^ 3 * derivY2 p r z t) -
      ψ r z * (δ * derivT2 p r z t + βTilde * F (p r z t)) := rfl

/-- Conserved radial flux `T^r` for the generalized radial KZK equation. -/
@[expose] noncomputable def kzkRadialFluxR (c₀ m : ℝ) (ϕ ψ : ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ) (r z t : ℝ) : ℝ :=
  c₀ ^ 4 * ((ϕ r z + t * ψ r z) * (derivX2 p r z t + 2 * m * p r z t / r) -
    p r z t * (derivR ϕ r z + t * derivR ψ r z))

theorem kzkRadialFluxR_def (c₀ m : ℝ) (ϕ ψ : ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ → ℝ) :
    kzkRadialFluxR c₀ m ϕ ψ p = fun r z t ↦ c₀ ^ 4 *
      ((ϕ r z + t * ψ r z) * (derivX2 p r z t + 2 * m * p r z t / r) -
        p r z t * (derivR ϕ r z + t * derivR ψ r z)) := rfl

@[simp] theorem kzkRadialFluxR_apply (c₀ m : ℝ) (ϕ ψ : ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ) (r z t : ℝ) :
    kzkRadialFluxR c₀ m ϕ ψ p r z t = c₀ ^ 4 * ((ϕ r z + t * ψ r z) *
      (derivX2 p r z t + 2 * m * p r z t / r) -
      p r z t * (derivR ϕ r z + t * derivR ψ r z)) := rfl

/-- Conserved axial flux `T^z` for the generalized radial KZK equation. -/
@[expose] def kzkRadialFluxZ (c₀ : ℝ) (ψ : ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ) (r z t : ℝ) : ℝ := 2 * c₀ ^ 3 * p r z t * ψ r z

theorem kzkRadialFluxZ_def (c₀ : ℝ) (ψ : ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ → ℝ) :
    kzkRadialFluxZ c₀ ψ p = fun r z t ↦ 2 * c₀ ^ 3 * p r z t * ψ r z := rfl

@[simp] theorem kzkRadialFluxZ_apply (c₀ : ℝ) (ψ : ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ → ℝ) (r z t : ℝ) :
    kzkRadialFluxZ c₀ ψ p r z t = 2 * c₀ ^ 3 * p r z t * ψ r z := rfl

/-- Off-shell characteristic divergence identity for the generalized radial KZK equation. -/
theorem kzkRadial_characteristic_identity {c₀ r : ℝ} (hc₀ : c₀ ≠ 0) (hr : r ≠ 0)
    (δ βTilde m : ℝ) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {ϕ ψ : ℝ → ℝ → ℝ} (z : ℝ)
    (hϕ : ContDiffAt ℝ 2 (Function.uncurry ϕ) (r, z))
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (r, z))
    {p : ℝ → ℝ → ℝ → ℝ} (hp : IsSmooth2DT 3 p) (t : ℝ) :
    derivT2 (kzkRadialDensityT δ βTilde c₀ F ϕ ψ p) r z t +
      derivX2 (kzkRadialFluxR c₀ m ϕ ψ p) r z t +
      derivY2 (kzkRadialFluxZ c₀ ψ p) r z t =
    kzkRadialMultiplier ϕ ψ r z t *
      (c₀ ^ 4 * (derivXX2 p r z t + 2 * m * derivX2 p r z t / r) + δ * derivTTT2 p r z t +
        βTilde * derivTT2 (fun r' z' t' ↦ F (p r' z' t')) r z t - 2 * c₀ ^ 3 * derivZT2 p r z t) -
      c₀ ^ 4 * p r z t *
        (derivXX2 (kzkRadialMultiplier ϕ ψ) r z t -
          (2 * m / r) * derivX2 (kzkRadialMultiplier ϕ ψ) r z t +
          (2 * m / r ^ 2) * kzkRadialMultiplier ϕ ψ r z t -
          (2 / c₀) * derivTY2 (kzkRadialMultiplier ϕ ψ) r z t) := by
  have hp2 : IsSmooth2DT 2 p := hp.of_le (by decide : (2 : ℕ∞) ≤ 3)
  have hprt : IsSmoothRT 3 (fun r' t' ↦ p r' z t') :=
    hp.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hpzt : IsSmoothRT 3 (fun z' t' ↦ p r z' t') :=
    hp.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  have hpt : ContDiff ℝ 3 (fun t' ↦ p r z t') :=
    hp.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hpz1 : ContDiff ℝ 1 (fun t' ↦ derivY2 p r z t') :=
    ((hpzt.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)).comp
      (contDiff_const.prodMk contDiff_id)).of_le (by decide)
  have hdt_Tt : derivT2 (kzkRadialDensityT δ βTilde c₀ F ϕ ψ p) r z t =
      ψ r z * (-2 * c₀ ^ 3 * derivY2 p r z t) + (ϕ r z + t * ψ r z) *
        (δ * derivTTT2 p r z t + βTilde * (deriv (deriv F) (p r z t) * derivT2 p r z t ^ 2 +
          deriv F (p r z t) * derivTT2 p r z t) - 2 * c₀ ^ 3 * derivTY2 p r z t) := by
    have hd := deriv_kzk_dens1D hF hpt hpz1 (ϕ r z) (ψ r z) δ βTilde c₀ t
    have hfun : (fun s ↦ (ϕ r z + s * ψ r z) * (δ * deriv (deriv (fun t' ↦ p r z t')) s +
        βTilde * deriv F (p r z s) * deriv (fun t' ↦ p r z t') s -
        2 * c₀ ^ 3 * derivY2 p r z s) -
        ψ r z * (δ * deriv (fun t' ↦ p r z t') s + βTilde * F (p r z s))) =
        fun s ↦ kzkRadialDensityT δ βTilde c₀ F ϕ ψ p r z s := by
      ext s; simp only [kzkRadialDensityT_apply, derivTT2_def, derivT2_def]
    rw [hfun] at hd
    rw [derivT2_def, hd]
    simp only [derivTTT2_def, derivTT2_def, derivTY2_def, derivT2_def]
  have hϕr0 : ContDiffAt ℝ 2 (fun r' ↦ ϕ r' z) r :=
    hϕ.comp r (contDiff_id.prodMk contDiff_const).contDiffAt
  have hψr0 : ContDiffAt ℝ 2 (fun r' ↦ ψ r' z) r :=
    hψ.comp r (contDiff_id.prodMk contDiff_const).contDiffAt
  have hϕ_r := (hϕr0.differentiableAt (by decide)).hasDerivAt
  have hψ_r := (hψr0.differentiableAt (by decide)).hasDerivAt
  have hdr_p := (hprt.differentiableAt_r (by decide) r t).hasDerivAt
  have hdr_Tr : derivX2 (kzkRadialFluxR c₀ m ϕ ψ p) r z t =
      c₀ ^ 4 * ((ϕ r z + t * ψ r z) * derivXX2 p r z t -
        p r z t * (derivRR ϕ r z + t * derivRR ψ r z)) +
      (2 * m * c₀ ^ 4) * ((derivR ϕ r z + t * derivR ψ r z) * (p r z t * r⁻¹) +
        (ϕ r z + t * ψ r z) * (derivX2 p r z t * r⁻¹ + p r z t * -(r ^ 2)⁻¹)) := by
    have h1 := deriv_wron1D hprt t r hϕr0 hψr0
    have hpr := hprt.smooth_derivR (by decide : (1 : ℕ∞) + 1 ≤ 3)
    have hϕr := (hϕr0.derivWithin (m := 1)
      (by exact_mod_cast (by decide : (1 : ℕ∞) + 1 ≤ 2))).differentiableAt (by decide)
    have hψr := (hψr0.derivWithin (m := 1)
      (by exact_mod_cast (by decide : (1 : ℕ∞) + 1 ≤ 2))).differentiableAt (by decide)
    have hd1 : HasDerivAt (fun y ↦ (ϕ y z + t * ψ y z) * derivX2 p y z t -
        p y z t * (derivR ϕ y z + t * derivR ψ y z))
        ((ϕ r z + t * ψ r z) * derivXX2 p r z t -
          p r z t * (derivRR ϕ r z + t * derivRR ψ r z)) r := by
      have hd := (((hϕ_r.fun_add (hψ_r.const_mul t)).fun_mul
        (hpr.differentiableAt_r (by decide) r t).hasDerivAt).fun_sub
        (hdr_p.fun_mul (hϕr.hasDerivAt.fun_add (hψr.hasDerivAt.const_mul t))))
      exact hd.congr_deriv (hd.deriv.symm.trans (by
        simpa [derivR_def, derivRR_def, derivX2_def, derivXX2_def] using h1))
    have h2 := ((hϕ_r.fun_add (hψ_r.const_mul t)).fun_mul
      (hdr_p.fun_mul (hasDerivAt_inv hr))).const_mul (2 * m * c₀ ^ 4)
    have hsplit : (fun r' ↦ kzkRadialFluxR c₀ m ϕ ψ p r' z t) =
        (fun y ↦ c₀ ^ 4 * ((ϕ y z + t * ψ y z) * derivX2 p y z t -
          p y z t * (derivR ϕ y z + t * derivR ψ y z)) +
          2 * m * c₀ ^ 4 * ((ϕ y z + t * ψ y z) * (p y z t * y⁻¹))) := by
      ext r'; simp only [kzkRadialFluxR_apply, div_eq_mul_inv]; ring
    rw [derivX2_def, hsplit]
    exact ((hd1.const_mul (c₀ ^ 4)).fun_add h2).deriv.trans (by
      simp [derivXX2_def, derivX2_def, derivRR_def, derivR_def])
  have hψz : DifferentiableAt ℝ (fun z' ↦ ψ r z') z :=
    (hψ.comp z (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by decide)
  have hdz_Tz : derivY2 (kzkRadialFluxZ c₀ ψ p) r z t =
      (2 * c₀ ^ 3 * derivY2 p r z t) * ψ r z + 2 * c₀ ^ 3 * p r z t * derivT ψ r z :=
    (((hpzt.differentiableAt_r (by decide) z t).hasDerivAt.const_mul (2 * c₀ ^ 3)).fun_mul
      hψz.hasDerivAt).deriv
  have hmix : derivTY2 p r z t = derivZT2 p r z t :=
    ((hpzt.of_le (by decide : (2 : ℕ∞) ≤ 3)).derivRT_eq_derivTR le_rfl z t).symm
  rw [kzkRadialMultiplier_apply, kzkRadialMultiplier_derivX2 hϕ hψ,
    kzkRadialMultiplier_derivXX2 hϕ hψ, kzkRadialMultiplier_derivTY2 hϕ hψ,
    derivTT2_comp_eq hF hp2, hdt_Tt, hdr_Tr, hdz_Tz, hmix]
  field_simp [hc₀, hr]; ring

/-- Local conservation law for solutions of the generalized radial KZK equation. -/
theorem kzkRadial_conservationLaw {c₀ r : ℝ} (hc₀ : c₀ ≠ 0) (hr : r ≠ 0)
    (δ βTilde m : ℝ) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {ϕ ψ : ℝ → ℝ → ℝ} (z : ℝ)
    (hϕ : ContDiffAt ℝ 2 (Function.uncurry ϕ) (r, z))
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (r, z))
    {p : ℝ → ℝ → ℝ → ℝ} (hp : IsSmooth2DT 3 p) (t : ℝ)
    (hsol : IsKZKRadialSol c₀ δ βTilde m F p r z t)
    (hcoeff : IsKZKRadialMultiplierCoeff c₀ m ϕ ψ r z) :
    IsConservationLaw2DT (kzkRadialDensityT δ βTilde c₀ F ϕ ψ p)
      (kzkRadialFluxR c₀ m ϕ ψ p) (kzkRadialFluxZ c₀ ψ p) r z t := by
  rw [isKZKRadialSol_iff] at hsol
  rw [isConservationLaw2DT_iff,
    kzkRadial_characteristic_identity hc₀ hr δ βTilde m hF z hϕ hψ hp, hsol,
    (kzkRadialMultiplier_solves_overdetermined_iff hc₀ hr m z hϕ hψ).mp hcoeff t]
  field_simp [hc₀, hr]; ring

/-- Polynomial family `ψ_k(r, z) = r * z ^ k` solving the homogeneous radial multiplier PDE
for every dimension parameter `m`. -/
@[expose] def kzkRadialFamilyPsi (k : ℕ) (r z : ℝ) : ℝ := r * z ^ k

theorem kzkRadialFamilyPsi_def (k : ℕ) : kzkRadialFamilyPsi k = fun r z ↦ r * z ^ k := rfl

@[simp] theorem kzkRadialFamilyPsi_apply (k : ℕ) (r z : ℝ) :
    kzkRadialFamilyPsi k r z = r * z ^ k := rfl

/-- Matching particular family `ϕ_k(r, z) = (k / ((3 - 2 m) c₀)) r ^ 3 z ^ (k - 1)` for
`m ≠ 3/2` (covering both cylindrical `m = 1/2` and spherical `m = 1`). -/
@[expose] noncomputable def kzkRadialFamilyPhi (c₀ m : ℝ) (k : ℕ) (r z : ℝ) : ℝ :=
  ((k : ℝ) / ((3 - 2 * m) * c₀)) * r ^ 3 * z ^ (k - 1)

theorem kzkRadialFamilyPhi_def (c₀ m : ℝ) (k : ℕ) :
    kzkRadialFamilyPhi c₀ m k =
      fun r z ↦ ((k : ℝ) / ((3 - 2 * m) * c₀)) * r ^ 3 * z ^ (k - 1) := rfl

@[simp] theorem kzkRadialFamilyPhi_apply (c₀ m : ℝ) (k : ℕ) (r z : ℝ) :
    kzkRadialFamilyPhi c₀ m k r z = ((k : ℝ) / ((3 - 2 * m) * c₀)) * r ^ 3 * z ^ (k - 1) := rfl

/-- Power-law mode `ψ(r, z) = r ^ (2 m)` solving the homogeneous radial multiplier PDE for
every `m : ℝ` on `0 < r`. -/
@[expose] noncomputable def kzkRadialPowerModePsi (m : ℝ) (r _z : ℝ) : ℝ := r ^ (2 * m)

theorem kzkRadialPowerModePsi_def (m : ℝ) : kzkRadialPowerModePsi m = fun r _ ↦ r ^ (2 * m) := rfl

@[simp] theorem kzkRadialPowerModePsi_apply (m : ℝ) (r z : ℝ) :
    kzkRadialPowerModePsi m r z = r ^ (2 * m) := rfl

/-- `kzkRadialPowerModePsi m` with `ϕ = 0` solves `IsKZKRadialMultiplierCoeff c₀ m` for all
`m : ℝ` and `0 < r`. -/
theorem isKZKRadialMultiplierCoeff_powerMode {c₀ m r : ℝ} (hr : 0 < r) (z : ℝ) :
    IsKZKRadialMultiplierCoeff c₀ m (fun _ _ ↦ 0) (kzkRadialPowerModePsi m) r z := by
  rw [isKZKRadialMultiplierCoeff_iff]
  have h1 : ∀ u, 0 < u → derivR (kzkRadialPowerModePsi m) u z = (2 * m) * u ^ (2 * m - 1) :=
    fun u hu ↦ derivR_rpow_const hu
  have h2 : derivRR (kzkRadialPowerModePsi m) r z =
      (2 * m) * ((2 * m - 1) * r ^ (2 * m - 1 - 1)) := by
    have hev : (fun u ↦ derivR (kzkRadialPowerModePsi m) u z) =ᶠ[nhds r]
        fun u ↦ (2 * m) * u ^ (2 * m - 1) := by
      filter_upwards [eventually_gt_nhds hr] with u hu; exact h1 u hu
    rw [derivRR_def, derivR_def, hev.deriv_eq]
    simpa using
      ((Real.hasDerivAt_rpow_const (p := 2 * m - 1) (Or.inl hr.ne')).const_mul (2 * m)).deriv
  have hrp1 : r ^ (2 * m) = r ^ (2 * m - 1 - 1) * r ^ 2 := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]; ring_nf
  have hrp2 : r ^ (2 * m - 1) = r ^ (2 * m - 1 - 1) * r := by
    simpa using (Real.rpow_add hr (2 * m - 1 - 1) 1)
  refine ⟨by simp [derivRR_def, derivR_def, derivT_def, kzkRadialPowerModePsi_apply], ?_⟩
  rw [h2, h1 r hr]; simp only [kzkRadialPowerModePsi_apply]; rw [hrp1, hrp2]
  have hr0 : r ≠ 0 := hr.ne'; field_simp [hr0]; ring

/-- Conservation law for the power-law mode `kzkRadialPowerModePsi m` (`r ^ (2 * m)`) on `0 < r`
for arbitrary real `m : ℝ`. -/
theorem kzkRadial_powerMode_conservationLaw {c₀ r : ℝ} (hc₀ : c₀ ≠ 0) (hr : 0 < r)
    (δ βTilde m : ℝ) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {p : ℝ → ℝ → ℝ → ℝ} (hp : IsSmooth2DT 3 p) (z t : ℝ)
    (hsol : IsKZKRadialSol c₀ δ βTilde m F p r z t) :
    IsConservationLaw2DT
      (kzkRadialDensityT δ βTilde c₀ F (fun _ _ ↦ 0) (kzkRadialPowerModePsi m) p)
      (kzkRadialFluxR c₀ m (fun _ _ ↦ 0) (kzkRadialPowerModePsi m) p)
      (kzkRadialFluxZ c₀ (kzkRadialPowerModePsi m) p) r z t := by
  have hϕ : ContDiffAt ℝ 2 (Function.uncurry (fun _ _ : ℝ ↦ (0 : ℝ))) (r, z) :=
    contDiff_const.contDiffAt
  have hψ : ContDiffAt ℝ 2 (Function.uncurry (kzkRadialPowerModePsi m)) (r, z) :=
    (contDiff_fst.contDiffAt (x := (r, z))).rpow_const_of_ne hr.ne'
  exact kzkRadial_conservationLaw hc₀ hr.ne' δ βTilde m hF z hϕ hψ hp t hsol
    (isKZKRadialMultiplierCoeff_powerMode hr z)

/-- Every `(kzkRadialFamilyPhi c₀ m k, kzkRadialFamilyPsi k)` solves the radial KZK multiplier
system for `c₀ ≠ 0`, `m ≠ 3/2`, and `r ≠ 0`. -/
theorem isKZKRadialMultiplierCoeff_kzkRadialFamily {c₀ m r : ℝ} (hc₀ : c₀ ≠ 0)
    (hm : 3 - 2 * m ≠ 0) (hr : r ≠ 0) (k : ℕ) (z : ℝ) :
    IsKZKRadialMultiplierCoeff c₀ m (kzkRadialFamilyPhi c₀ m k) (kzkRadialFamilyPsi k) r z := by
  rw [isKZKRadialMultiplierCoeff_iff]
  have hψr : ∀ u, derivR (kzkRadialFamilyPsi k) u z = z ^ k := fun u ↦ by
    simp [derivR_def, kzkRadialFamilyPsi_apply]
  have hψrr : derivRR (kzkRadialFamilyPsi k) r z = 0 := by
    rw [derivRR_def, derivR_def, funext hψr, deriv_const]
  have hϕr : ∀ u, derivR (kzkRadialFamilyPhi c₀ m k) u z =
      ((k : ℝ) / ((3 - 2 * m) * c₀)) * (3 * u ^ 2) * z ^ (k - 1) := fun u ↦ by
    simp [derivR_def, kzkRadialFamilyPhi_apply]
  have hϕrr : derivRR (kzkRadialFamilyPhi c₀ m k) r z =
      ((k : ℝ) / ((3 - 2 * m) * c₀)) * (6 * r) * z ^ (k - 1) := by
    rw [derivRR_def, derivR_def, funext hϕr]
    have hd : HasDerivAt
        (fun s : ℝ ↦ ((k : ℝ) / ((3 - 2 * m) * c₀)) * (3 * s ^ 2) * z ^ (k - 1))
        (((k : ℝ) / ((3 - 2 * m) * c₀)) * (3 * (2 * r)) * z ^ (k - 1)) r := by
      simpa using ((((hasDerivAt_id r).pow 2).const_mul (3 : ℝ)).const_mul
        ((k : ℝ) / ((3 - 2 * m) * c₀))).mul_const (z ^ (k - 1))
    rw [hd.deriv]; ring
  refine ⟨?_, ?_⟩
  · rw [hϕrr, hϕr r]; simp [derivT_def, kzkRadialFamilyPsi_apply, kzkRadialFamilyPhi_apply]
    field_simp [hc₀, hm, hr]; ring
  · rw [hψrr, hψr r]; simp only [kzkRadialFamilyPsi_apply]; field_simp [hr]; ring

/-- Existence of infinitely many linearly independent conservation laws for the generalized
radial KZK equation (covering cylindrical `m = 1/2` and spherical `m = 1`). -/
theorem exists_infinite_kzkRadial_conservationLaws {c₀ δ βTilde m : ℝ} (hc₀ : c₀ ≠ 0)
    (hm : 3 - 2 * m ≠ 0) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    ∃ (p : ℝ → ℝ → ℝ → ℝ) (ϕ ψ : ℕ → ℝ → ℝ → ℝ),
      IsSmooth2DT 3 p ∧ (∀ r z t, r ≠ 0 → IsKZKRadialSol c₀ δ βTilde m F p r z t) ∧
      (∀ k, IsSmoothRT 2 (ϕ k) ∧ IsSmoothRT 2 (ψ k)) ∧
      (∀ k r z, r ≠ 0 → IsKZKRadialMultiplierCoeff c₀ m (ϕ k) (ψ k) r z) ∧
      (∀ k r z t, r ≠ 0 →
        IsConservationLaw2DT (kzkRadialDensityT δ βTilde c₀ F (ϕ k) (ψ k) p)
          (kzkRadialFluxR c₀ m (ϕ k) (ψ k) p) (kzkRadialFluxZ c₀ (ψ k) p) r z t) ∧
      LinearIndependent ℝ (fun k : ℕ ↦ fun z : ℝ ↦ kzkRadialFluxZ c₀ (ψ k) p 1 z 0) := by
  have hp : IsSmooth2DT 3 (fun _ _ _ ↦ (1 : ℝ)) := contDiff_const
  have hsol : ∀ r z t, r ≠ 0 → IsKZKRadialSol c₀ δ βTilde m F (fun _ _ _ ↦ 1) r z t :=
    fun r z t _ ↦ by
      simp [isKZKRadialSol_iff, derivXX2_def, derivX2_def, derivTTT2_def, derivTT2_def,
        derivZT2_apply, derivY2_def, derivT2_def]
  have hϕ : ∀ k, IsSmoothRT 2 (kzkRadialFamilyPhi c₀ m k) := fun k ↦
    (contDiff_const.mul (contDiff_fst.pow 3)).mul (contDiff_snd.pow (k - 1))
  have hψ : ∀ k, IsSmoothRT 2 (kzkRadialFamilyPsi k) := fun k ↦
    contDiff_fst.mul (contDiff_snd.pow k)
  refine ⟨fun _ _ _ ↦ 1, kzkRadialFamilyPhi c₀ m, kzkRadialFamilyPsi, hp, hsol,
    fun k ↦ ⟨hϕ k, hψ k⟩, fun k r z hr ↦ isKZKRadialMultiplierCoeff_kzkRadialFamily hc₀ hm hr k z,
    fun k r z t hr ↦ kzkRadial_conservationLaw hc₀ hr δ βTilde m hF z (hϕ k).contDiffAt
      (hψ k).contDiffAt hp t (hsol r z t hr)
      (isKZKRadialMultiplierCoeff_kzkRadialFamily hc₀ hm hr k z), ?_⟩
  have hflux : (fun k : ℕ ↦ fun z : ℝ ↦
        kzkRadialFluxZ c₀ (kzkRadialFamilyPsi k) (fun _ _ _ ↦ 1) 1 z 0) =
        fun k : ℕ ↦ fun z : ℝ ↦ (2 * c₀ ^ 3) * z ^ k := by
    ext k z; simp [kzkRadialFluxZ_apply, kzkRadialFamilyPsi_apply]
  rw [hflux]; exact monomial_linearIndependent (mul_ne_zero two_ne_zero (pow_ne_zero 3 hc₀))

/-- Full characterization of the Section 5.2 overdetermined radial multiplier PDE
`(\ref{overdetermined_system_multipliers_KZK_general})` for `(r, z, t)`-dependent multipliers `Λ`:
every `C³` solution on `{q | 0 < q.1}` of `Λ_{tt} = 0` and
`Λ_{rr} = (2 / c₀) * Λ_{tz} + (2 * m / r ^ 2) * (r * Λ_r - Λ)` on `0 < r` equals
`kzkRadialMultiplier ϕ ψ` with `ϕ r z = Λ r z 0` and `ψ r z = derivT2 Λ r z 0`, and `(ϕ, ψ)`
satisfies `IsKZKRadialMultiplierCoeff c₀ m ϕ ψ` on `0 < r`. -/
theorem isKZKRadialMultiplier_of_overdetermined {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (m : ℝ)
    {Λ : ℝ → ℝ → ℝ → ℝ}
    (hΛ : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ Λ q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (htt : ∀ r z t, 0 < r → derivTT2 Λ r z t = 0)
    (hrr : ∀ r z t, 0 < r → derivXX2 Λ r z t =
      (2 / c₀) * derivTY2 Λ r z t + (2 * m / r ^ 2) * (r * derivX2 Λ r z t - Λ r z t)) :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ Λ q.1 q.2 0) {q | 0 < q.1} ∧
      ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ derivT2 Λ q.1 q.2 0) {q | 0 < q.1} ∧
      (∀ r z t, 0 < r → Λ r z t =
        kzkRadialMultiplier (fun r z ↦ Λ r z 0) (fun r z ↦ derivT2 Λ r z 0) r z t) ∧
      (∀ r z, 0 < r → IsKZKRadialMultiplierCoeff c₀ m
        (fun r z ↦ Λ r z 0) (fun r z ↦ derivT2 Λ r z 0) r z) := by
  let dom3 : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1}
  have hdom3 : IsOpen dom3 := isOpen_lt continuous_const continuous_fst
  let dom2 : Set (ℝ × ℝ) := {q | 0 < q.1}
  have hdom2 : IsOpen dom2 := isOpen_lt continuous_const continuous_fst
  let ϕ : ℝ → ℝ → ℝ := fun r z ↦ Λ r z 0
  let ψ : ℝ → ℝ → ℝ := fun r z ↦ derivT2 Λ r z 0
  have hϕ : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ ϕ q.1 q.2) dom2 :=
    (hΛ.of_le (by decide)).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn (fun _ hq ↦ hq)
  have hψ : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ ψ q.1 q.2) dom2 := by
    intro q hq
    have hΛ_at : ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ Λ p.1 p.2.1 p.2.2) (q.1, q.2, 0) :=
      hΛ.contDiffAt (hdom3.mem_nhds hq)
    have hFd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦
        fderiv ℝ (fun p' : ℝ × ℝ × ℝ ↦ Λ p'.1 p'.2.1 p'.2.2) p (0, 0, 1)) (q.1, q.2, 0) :=
      (hΛ_at.fderiv_right (by exact_mod_cast (by decide : (2 : ℕ∞) + 1 ≤ 3))).clm_apply
        contDiffAt_const
    have hcomp : ContDiffAt ℝ 2 (fun q' : ℝ × ℝ ↦
        fderiv ℝ (fun p' : ℝ × ℝ × ℝ ↦ Λ p'.1 p'.2.1 p'.2.2) (q'.1, q'.2, 0) (0, 0, 1)) q :=
      hFd.comp q (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffAt
    have hev : (fun q' : ℝ × ℝ ↦ fderiv ℝ (fun p' : ℝ × ℝ × ℝ ↦ Λ p'.1 p'.2.1 p'.2.2)
          (q'.1, q'.2, 0) (0, 0, 1)) =ᶠ[nhds q] fun q' : ℝ × ℝ ↦ ψ q'.1 q'.2 := by
      filter_upwards [hdom2.mem_nhds hq] with q' hq'
      have hΛd : DifferentiableAt ℝ (fun p' : ℝ × ℝ × ℝ ↦ Λ p'.1 p'.2.1 p'.2.2)
          (q'.1, q'.2, 0) :=
        (hΛ.contDiffAt (hdom3.mem_nhds hq')).differentiableAt (by decide)
      have h1 : HasFDerivAt (fun t' : ℝ ↦ (q'.1, q'.2, t'))
          ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) 0 :=
        (hasFDerivAt_const q'.1 0).prodMk ((hasFDerivAt_const q'.2 0).prodMk (hasFDerivAt_id 0))
      have h2 := (hΛd.hasFDerivAt.comp 0 h1).hasDerivAt
      simpa [ψ, derivT2_def, Function.comp_def] using h2.deriv.symm
    exact (hcomp.congr_of_eventuallyEq hev.symm).contDiffWithinAt
  have heq : ∀ r z t, 0 < r → Λ r z t = kzkRadialMultiplier ϕ ψ r z t := fun r z t hr ↦ by
    have ht : ContDiff ℝ 2 (fun s : ℝ ↦ Λ r z s) := contDiffOn_univ.mp <|
      (hΛ.of_le (by decide)).comp
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn (fun _ _ ↦ hr)
    have h2 : ∀ s, deriv (deriv (fun t' ↦ Λ r z t')) s = 0 := fun s ↦ by
      have hs := htt r z s hr; rw [derivTT2_def, derivT2_def] at hs
      change deriv (fun t' ↦ deriv (fun t'' ↦ Λ r z t'') t') s = 0 at hs; exact hs
    simpa [kzkRadialMultiplier_apply, ϕ, ψ, derivT2_def] using
      affine_of_deriv_deriv_eq_zero ht h2 t
  refine ⟨hϕ, hψ, heq, fun r z hr ↦ ?_⟩
  have hϕ_at : ContDiffAt ℝ 2 (Function.uncurry ϕ) (r, z) := hϕ.contDiffAt (hdom2.mem_nhds hr)
  have hψ_at : ContDiffAt ℝ 2 (Function.uncurry ψ) (r, z) := hψ.contDiffAt (hdom2.mem_nhds hr)
  rw [kzkRadialMultiplier_solves_overdetermined_iff hc₀ hr.ne' m z hϕ_at hψ_at]
  intro t
  have hx_eq : ∀ r' t', 0 < r' → derivX2 Λ r' z t' = derivX2 (kzkRadialMultiplier ϕ ψ) r' z t' :=
    fun r' t' hr' ↦ by
      have hev : (fun x ↦ Λ x z t') =ᶠ[nhds r'] fun x ↦ kzkRadialMultiplier ϕ ψ x z t' := by
        filter_upwards [isOpen_Ioi.mem_nhds hr'] with x hx
        exact heq x z t' hx
      rw [derivX2_def, derivX2_def, hev.deriv_eq]
  have hxx_eq : derivXX2 Λ r z t = derivXX2 (kzkRadialMultiplier ϕ ψ) r z t := by
    have hev : (fun r' ↦ derivX2 Λ r' z t) =ᶠ[nhds r]
        fun r' ↦ derivX2 (kzkRadialMultiplier ϕ ψ) r' z t := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with r' hr'
      exact hx_eq r' t hr'
    rw [derivXX2_def, derivX2_def, derivXX2_def, derivX2_def, hev.deriv_eq]
  have hty_eq : derivTY2 Λ r z t = derivTY2 (kzkRadialMultiplier ϕ ψ) r z t := by
    have hfun : (fun z' t' ↦ Λ r z' t') = fun z' t' ↦ kzkRadialMultiplier ϕ ψ r z' t' := by
      ext z' t'; exact heq r z' t' hr
    simp only [derivTY2_def, derivT2_def, derivY2_def, hfun]
  have h := hrr r z t hr
  rwa [hx_eq r t hr, hxx_eq, hty_eq, heq r z t hr] at h

/-- Full jet-space characterization of `(\ref{overdetermined_system_multipliers_KZK_general})` for
a low-order multiplier `Λ(r, z, t, p, p_r, p_z, p_t)` on `{q | 0 < q.1.1}`: vanishing partial
derivatives in `(p, p_r, p_z, p_t)` together with `Λ_{tt} = 0` and
`Λ_{rr} = (2 / c₀) * Λ_{tz} + (2 * m / r ^ 2) * (r * Λ_r - Λ)` on `0 < r` imply that `Λ` is
independent of `(p, p_r, p_z, p_t)` and equals `kzkRadialMultiplier ϕ ψ` for `(ϕ, ψ)`
satisfying `IsKZKRadialMultiplierCoeff c₀ m` on `0 < r`. -/
theorem isKZKRadialJetMultiplier_of_overdetermined {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (m : ℝ)
    {Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hΛ : ContDiffOn ℝ 3 (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) ↦
      Λ q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) {q | 0 < q.1.1})
    (hp : ∀ r z t p pr pz pt, 0 < r → deriv (fun u ↦ Λ r z t u pr pz pt) p = 0)
    (hpr : ∀ r z t p pr pz pt, 0 < r → deriv (fun u ↦ Λ r z t p u pz pt) pr = 0)
    (hpz : ∀ r z t p pr pz pt, 0 < r → deriv (fun u ↦ Λ r z t p pr u pt) pz = 0)
    (hpt : ∀ r z t p pr pz pt, 0 < r → deriv (fun u ↦ Λ r z t p pr pz u) pt = 0)
    (htt : ∀ r z t p pr pz pt,
      0 < r → derivTT2 (fun r' z' t' ↦ Λ r' z' t' p pr pz pt) r z t = 0)
    (hrr : ∀ r z t p pr pz pt, 0 < r →
      derivXX2 (fun r' z' t' ↦ Λ r' z' t' p pr pz pt) r z t =
        (2 / c₀) * derivTY2 (fun r' z' t' ↦ Λ r' z' t' p pr pz pt) r z t +
          (2 * m / r ^ 2) * (r * derivX2 (fun r' z' t' ↦ Λ r' z' t' p pr pz pt) r z t -
            Λ r z t p pr pz pt)) :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ Λ q.1 q.2 0 0 0 0 0) {q | 0 < q.1} ∧
      ContDiffOn ℝ 2
        (fun q : ℝ × ℝ ↦ derivT2 (fun r' z' t' ↦ Λ r' z' t' 0 0 0 0) q.1 q.2 0) {q | 0 < q.1} ∧
      (∀ r z t p pr pz pt, 0 < r → Λ r z t p pr pz pt =
        kzkRadialMultiplier (fun r z ↦ Λ r z 0 0 0 0 0)
          (fun r z ↦ derivT2 (fun r' z' t' ↦ Λ r' z' t' 0 0 0 0) r z 0) r z t) ∧
      (∀ r z, 0 < r → IsKZKRadialMultiplierCoeff c₀ m (fun r z ↦ Λ r z 0 0 0 0 0)
        (fun r z ↦ derivT2 (fun r' z' t' ↦ Λ r' z' t' 0 0 0 0) r z 0) r z) := by
  have hindep : ∀ r z t p pr pz pt, 0 < r → Λ r z t p pr pz pt = Λ r z t 0 0 0 0 := by
    intro r z t p pr pz pt hr
    have hfiber : ContDiff ℝ 3 (fun u : ℝ × ℝ × ℝ × ℝ ↦
        Λ r z t u.1 u.2.1 u.2.2.1 u.2.2.2) := contDiffOn_univ.mp <|
      hΛ.comp (contDiff_const (c := (r, z, t)).prodMk contDiff_id).contDiffOn (fun _ _ ↦ hr)
    have hfd : Differentiable ℝ (fun u : ℝ × ℝ × ℝ × ℝ ↦
        Λ r z t u.1 u.2.1 u.2.2.1 u.2.2.2) := hfiber.differentiable (by decide)
    exact (is_const_of_deriv_eq_zero (hfd.comp (f := fun u ↦ (p, pr, pz, u)) (by fun_prop))
        (fun u ↦ hpt r z t p pr pz u hr) pt 0).trans
      ((is_const_of_deriv_eq_zero (hfd.comp (f := fun u ↦ (p, pr, u, 0)) (by fun_prop))
          (fun u ↦ hpz r z t p pr u 0 hr) pz 0).trans
        ((is_const_of_deriv_eq_zero (hfd.comp (f := fun u ↦ (p, u, 0, 0)) (by fun_prop))
            (fun u ↦ hpr r z t p u 0 0 hr) pr 0).trans
          (is_const_of_deriv_eq_zero (hfd.comp (f := fun u ↦ (u, 0, 0, 0)) (by fun_prop))
            (fun u ↦ hp r z t u 0 0 0 hr) p 0)))
  have hΛ₀ : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ Λ q.1 q.2.1 q.2.2 0 0 0 0) {q | 0 < q.1} :=
    hΛ.comp (contDiff_id.prodMk (contDiff_const (c := ((0 : ℝ), 0, 0, 0)))).contDiffOn
      (fun _ hq ↦ hq)
  have hres := isKZKRadialMultiplier_of_overdetermined hc₀ m hΛ₀
    (fun r z t hr ↦ htt r z t 0 0 0 0 hr) (fun r z t hr ↦ hrr r z t 0 0 0 0 hr)
  exact ⟨hres.1, hres.2.1, fun r z t p pr pz pt hr ↦
    (hindep r z t p pr pz pt hr).trans (hres.2.2.1 r z t hr), hres.2.2.2⟩

/-- Concrete smooth non-constant nonlinear solution witness
`p(r, z, t) = t - (βTilde / (c₀ ^ 4 * (1 + 2 * m))) * r ^ 2` to the generalized radial KZK
equation with `F(p) = p ^ 2`, `p_t = 1 ≠ 0`, and `(p ^ 2)_{tt} = 2 ≠ 0` when `1 + 2 * m ≠ 0`. -/
@[expose] noncomputable def kzkRadialNonlinearWitness (βTilde c₀ m : ℝ) (r _z t : ℝ) : ℝ :=
  t - (βTilde / (c₀ ^ 4 * (1 + 2 * m))) * r ^ 2

theorem kzkRadialNonlinearWitness_def (βTilde c₀ m : ℝ) :
    kzkRadialNonlinearWitness βTilde c₀ m =
      fun r _ t ↦ t - (βTilde / (c₀ ^ 4 * (1 + 2 * m))) * r ^ 2 := rfl

@[simp] theorem kzkRadialNonlinearWitness_apply (βTilde c₀ m r z t : ℝ) :
    kzkRadialNonlinearWitness βTilde c₀ m r z t =
      t - (βTilde / (c₀ ^ 4 * (1 + 2 * m))) * r ^ 2 := rfl

theorem kzkRadialNonlinearWitness_smooth (βTilde c₀ m : ℝ) :
    IsSmooth2DT 3 (kzkRadialNonlinearWitness βTilde c₀ m) := by
  rw [isSmooth2DT_iff]
  exact (contDiff_snd.comp contDiff_snd).sub (contDiff_const.mul (contDiff_fst.pow 2))

theorem kzkRadialNonlinearWitness_derivT2 (βTilde c₀ m r z t : ℝ) :
    derivT2 (kzkRadialNonlinearWitness βTilde c₀ m) r z t = 1 := by
  rw [derivT2_def]; exact ((hasDerivAt_id t).sub_const _).deriv

theorem kzkRadialNonlinearWitness_sq_derivTT2 (βTilde c₀ m r z t : ℝ) :
    derivTT2 (fun r' z' t' ↦ kzkRadialNonlinearWitness βTilde c₀ m r' z' t' ^ 2) r z t = 2 := by
  have hp2 : IsSmooth2DT 2 (kzkRadialNonlinearWitness βTilde c₀ m) :=
    (kzkRadialNonlinearWitness_smooth βTilde c₀ m).of_le (by decide : (2 : ℕ∞) ≤ 3)
  have hsq : ContDiff ℝ 2 (fun u : ℝ ↦ u ^ 2) := contDiff_id.pow 2
  have hd := derivTT2_comp_eq hsq hp2 r z t
  have hdg : deriv (fun u : ℝ ↦ u ^ 2) = fun u : ℝ ↦ 2 * u := by ext u; simp [mul_comm]
  have hddg : deriv (fun u : ℝ ↦ 2 * u) = fun _ : ℝ ↦ 2 := by ext u; simp
  have htt : derivTT2 (kzkRadialNonlinearWitness βTilde c₀ m) r z t = 0 := by
    rw [derivTT2_def, derivT2_def,
      funext fun t' ↦ kzkRadialNonlinearWitness_derivT2 βTilde c₀ m r z t', deriv_const]
  rw [hdg, hddg, kzkRadialNonlinearWitness_derivT2, htt] at hd; linarith

theorem isKZKRadialSol_kzkRadialNonlinearWitness {c₀ m r : ℝ} (hc₀ : c₀ ≠ 0)
    (hm : 1 + 2 * m ≠ 0) (hr : r ≠ 0) (δ βTilde z t : ℝ) :
    IsKZKRadialSol c₀ δ βTilde m (fun u ↦ u ^ 2)
      (kzkRadialNonlinearWitness βTilde c₀ m) r z t := by
  rw [isKZKRadialSol_iff]
  have h1t : ∀ t', derivT2 (kzkRadialNonlinearWitness βTilde c₀ m) r z t' = 1 :=
    fun t' ↦ kzkRadialNonlinearWitness_derivT2 βTilde c₀ m r z t'
  have httt : derivTTT2 (kzkRadialNonlinearWitness βTilde c₀ m) r z t = 0 := by
    have h2 : ∀ t', derivTT2 (kzkRadialNonlinearWitness βTilde c₀ m) r z t' = 0 := fun t' ↦ by
      rw [derivTT2_def, derivT2_def, funext h1t, deriv_const]
    rw [derivTTT2_def, derivT2_def, funext h2, deriv_const]
  have hzt : derivZT2 (kzkRadialNonlinearWitness βTilde c₀ m) r z t = 0 := by
    rw [derivZT2_apply, derivY2_def,
      funext fun z' ↦ kzkRadialNonlinearWitness_derivT2 βTilde c₀ m r z' t, deriv_const]
  have hr1 : ∀ r', derivX2 (kzkRadialNonlinearWitness βTilde c₀ m) r' z t =
      -(2 * βTilde / (c₀ ^ 4 * (1 + 2 * m))) * r' := fun r' ↦ by
    rw [derivX2_def]
    exact (((hasDerivAt_const r' t).sub (((hasDerivAt_id r').pow 2).const_mul
      (βTilde / (c₀ ^ 4 * (1 + 2 * m))))).deriv).trans (by dsimp; ring)
  have hrr : derivXX2 (kzkRadialNonlinearWitness βTilde c₀ m) r z t =
      -(2 * βTilde / (c₀ ^ 4 * (1 + 2 * m))) := by
    rw [derivXX2_def, derivX2_def, funext hr1]
    exact (((hasDerivAt_id r).const_mul (-(2 * βTilde / (c₀ ^ 4 * (1 + 2 * m))))).deriv).trans
      (by ring)
  rw [hr1 r, hrr, httt, kzkRadialNonlinearWitness_sq_derivTT2, hzt]; field_simp [hc₀, hm, hr]; ring

/-- Infinite linearly independent family of conservation laws for the nontrivial nonlinear
generalized radial KZK solution `kzkRadialNonlinearWitness βTilde c₀ m` (`F(p) = p ^ 2`,
`p_t ≠ 0`, and `(p ^ 2)_{tt} ≠ 0`, covering cylindrical `m = 1/2` and spherical `m = 1`). -/
theorem exists_infinite_kzkRadial_nonlinear_conservationLaws {c₀ δ βTilde m : ℝ}
    (hc₀ : c₀ ≠ 0) (hm1 : 1 + 2 * m ≠ 0) (hm3 : 3 - 2 * m ≠ 0) :
    ∃ (p : ℝ → ℝ → ℝ → ℝ) (ϕ ψ : ℕ → ℝ → ℝ → ℝ),
      IsSmooth2DT 3 p ∧ (∀ r z t, r ≠ 0 → IsKZKRadialSol c₀ δ βTilde m (fun u ↦ u ^ 2) p r z t) ∧
      (∀ r z t, derivT2 p r z t ≠ 0) ∧
      (∀ r z t, derivTT2 (fun r' z' t' ↦ p r' z' t' ^ 2) r z t ≠ 0) ∧
      (∀ k, IsSmoothRT 2 (ϕ k) ∧ IsSmoothRT 2 (ψ k)) ∧
      (∀ k r z, r ≠ 0 → IsKZKRadialMultiplierCoeff c₀ m (ϕ k) (ψ k) r z) ∧
      (∀ k r z t, r ≠ 0 →
        IsConservationLaw2DT (kzkRadialDensityT δ βTilde c₀ (fun u ↦ u ^ 2) (ϕ k) (ψ k) p)
          (kzkRadialFluxR c₀ m (ϕ k) (ψ k) p) (kzkRadialFluxZ c₀ (ψ k) p) r z t) ∧
      LinearIndependent ℝ (fun k : ℕ ↦ fun z : ℝ ↦
        kzkRadialFluxZ c₀ (ψ k) p 1 z (1 + βTilde / (c₀ ^ 4 * (1 + 2 * m)))) := by
  let p := kzkRadialNonlinearWitness βTilde c₀ m
  have hp : IsSmooth2DT 3 p := kzkRadialNonlinearWitness_smooth βTilde c₀ m
  have hF : ContDiff ℝ 2 (fun u : ℝ ↦ u ^ 2) := contDiff_id.pow 2
  have hϕ : ∀ k, IsSmoothRT 2 (kzkRadialFamilyPhi c₀ m k) := fun k ↦
    (contDiff_const.mul (contDiff_fst.pow 3)).mul (contDiff_snd.pow (k - 1))
  have hψ : ∀ k, IsSmoothRT 2 (kzkRadialFamilyPsi k) := fun k ↦
    contDiff_fst.mul (contDiff_snd.pow k)
  refine ⟨p, kzkRadialFamilyPhi c₀ m, kzkRadialFamilyPsi, hp,
    fun r z t hr ↦ isKZKRadialSol_kzkRadialNonlinearWitness hc₀ hm1 hr δ βTilde z t,
    fun r z t ↦ by rw [kzkRadialNonlinearWitness_derivT2]; exact one_ne_zero,
    fun r z t ↦ by rw [kzkRadialNonlinearWitness_sq_derivTT2]; exact two_ne_zero,
    fun k ↦ ⟨hϕ k, hψ k⟩, fun k r z hr ↦ isKZKRadialMultiplierCoeff_kzkRadialFamily hc₀ hm3 hr k z,
    fun k r z t hr ↦ kzkRadial_conservationLaw hc₀ hr δ βTilde m hF z (hϕ k).contDiffAt
      (hψ k).contDiffAt hp t (isKZKRadialSol_kzkRadialNonlinearWitness hc₀ hm1 hr δ βTilde z t)
      (isKZKRadialMultiplierCoeff_kzkRadialFamily hc₀ hm3 hr k z), ?_⟩
  have hflux : (fun k : ℕ ↦ fun z : ℝ ↦
        kzkRadialFluxZ c₀ (kzkRadialFamilyPsi k) p 1 z (1 + βTilde / (c₀ ^ 4 * (1 + 2 * m)))) =
        fun k : ℕ ↦ fun z : ℝ ↦ (2 * c₀ ^ 3) * z ^ k := by
    ext k z
    simp only [p, kzkRadialFluxZ_apply, kzkRadialFamilyPsi_apply, kzkRadialNonlinearWitness_apply]
    ring
  rw [hflux]; exact monomial_linearIndependent (mul_ne_zero two_ne_zero (pow_ne_zero 3 hc₀))

end

end Papers.arxiv_2512_13062
