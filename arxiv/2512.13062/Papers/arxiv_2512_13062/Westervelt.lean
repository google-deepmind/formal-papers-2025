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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Conservation Laws of Westervelt-Type Equations

Formalizes Section 6 of Hereman and Naz (`arXiv:2512.13062`),
establishing conservation laws via the multiplier method for Westervelt-type nonlinear wave
equations in Cartesian (`1D`, `2D`, `3D`, `nD`), cylindrical, and spherical geometries.

## Main declarations

* `Papers.arxiv_2512_13062.IsWesterveltNDSol`,
  `Papers.arxiv_2512_13062.laplacianXn_eq_sum_derivXXn`,
  `Papers.arxiv_2512_13062.westerveltNDMultiplier`,
  `Papers.arxiv_2512_13062.westerveltNDDensityT`,
  `Papers.arxiv_2512_13062.westerveltNDFluxX`,
  `Papers.arxiv_2512_13062.westerveltND_characteristic_identity`,
  `Papers.arxiv_2512_13062.westerveltND_conservationLaw`: `n`-dimensional Cartesian Westervelt
  PDE, divergence identity, and conservation laws for harmonic `ϕ, ψ`.
* `Papers.arxiv_2512_13062.deriv_deriv_eq_zero_of_harmonicAt_fin1`,
  `Papers.arxiv_2512_13062.exists_affine_of_forall_harmonicAt_fin1`: affine characterization of
  globally harmonic functions in `1` spatial dimension.
* `Papers.arxiv_2512_13062.IsWestervelt2DAcousticSol`,
  `Papers.arxiv_2512_13062.IsWestervelt2DSol`,
  `Papers.arxiv_2512_13062.isWestervelt2DAcousticSol_iff_isWestervelt2DSol`,
  `Papers.arxiv_2512_13062.westervelt2DDensityT`,
  `Papers.arxiv_2512_13062.westervelt2DFluxX`, `westervelt2DFluxY`,
  `Papers.arxiv_2512_13062.westervelt2D_characteristic_identity`,
  `Papers.arxiv_2512_13062.westervelt2D_conservationLaw`: `(2 + 1)`-dimensional reduction,
  characteristic identity, and conservation laws.
* `Papers.arxiv_2512_13062.IsWestervelt3DSol`,
  `Papers.arxiv_2512_13062.westervelt3DDensityT`,
  `Papers.arxiv_2512_13062.westervelt3DFluxX`, `westervelt3DFluxY`, `westervelt3DFluxZ`,
  `Papers.arxiv_2512_13062.westervelt3D_characteristic_identity`,
  `Papers.arxiv_2512_13062.westervelt3D_conservationLaw`: `(3 + 1)`-dimensional characteristic
  identity and conservation laws.
* `Papers.arxiv_2512_13062.IsRadialWesterveltSol`,
  `Papers.arxiv_2512_13062.IsRadialWesterveltFSol`,
  `Papers.arxiv_2512_13062.isRadialWesterveltSol_iff_isRadialWesterveltFSol`,
  `Papers.arxiv_2512_13062.isRadialWesterveltSol_zero_iff_isConservationLawRT`: radial
  Westervelt models, quadratic-to-`F` reduction, and `m = 0` planar conservation law.
* `Papers.arxiv_2512_13062.westerveltRadialF_cl_arbitrary_pow`–
  `westerveltRadialF_cl_cylindrical_rtlog` and
  `Papers.arxiv_2512_13062.westerveltRadial_cl_arbitrary_pow`–
  `westerveltRadial_cl_cylindrical_rtlog`: all 12 rows of Tables 6 and 5.

## Source correspondence

* `arXiv:2512.13062` (`Hereman-Naz-OCNMP-Bluman-Issue-paper-17124-Dec23-2025.tex`), Section 6:
  - Subsection 6.1: Equations
    `(\ref{westervelt-2D-general})`, `(\ref{Westervelt_2D})`,
    `(\ref{multiplier_Westervelt_2D})`–`(\ref{CL_Westervelt_2D-density-flux})`,
    `(\ref{Westervelt_3D})`,
    `(\ref{multiplier_Westervelt_3D})`–`(\ref{CL_Westervelt_3D-density-flux})`, and
    `(\ref{Westervelt_nD})`–`(\ref{conditions_Westervelt_ndim})`, plus the 1D harmonic reduction.
  - Subsection 6.2: Equations
    `(\ref{Westervelt_spherical-general})`, `(\ref{Westervelt_planar})`,
    `(\ref{Westervelt_spherical-general_F})`, Table 5,
    and Table 6.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2512_13062

open scoped Topology

public section

private lemma deriv_density1D {F q : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hq : ContDiff ℝ 3 q)
    (α a b t : ℝ) :
    deriv (fun s ↦ (a + s * b) * (deriv F (q s) * deriv q s - α * deriv (deriv q) s) -
      b * (F (q s) - α * deriv q s)) t =
    (a + t * b) * (deriv (fun s ↦ deriv F (q s) * deriv q s) t -
      α * deriv (fun s ↦ deriv (deriv q) s) t) := by
  have hF' : ContDiff ℝ 1 (deriv F) := hF.deriv'
  have hq' : ContDiff ℝ 2 (deriv q) := hq.deriv'
  have hq'' : ContDiff ℝ 1 (deriv (deriv q)) := hq'.deriv'
  have hq1 := ((hq.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
  have hq2 := ((hq'.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
  have hq3 := ((hq''.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
  have hdF := (((hF'.differentiable (by decide)).differentiableAt).hasDerivAt).comp t hq1
  have hF0 := (((hF.differentiable (by decide)).differentiableAt).hasDerivAt).comp t hq1
  have hd_lin : HasDerivAt (fun s ↦ a + s * b) b t := by
    simpa using ((hasDerivAt_id t).mul_const b).const_add a
  have hmul : HasDerivAt (fun s ↦ deriv F (q s) * deriv q s)
      (deriv (deriv F) (q t) * deriv q t * deriv q t + deriv F (q t) * deriv (deriv q) t) t :=
    hdF.mul hq2
  have hfull : HasDerivAt
      (fun s ↦ (a + s * b) * (deriv F (q s) * deriv q s - α * deriv (deriv q) s) -
        b * (F (q s) - α * deriv q s))
      (b * (deriv F (q t) * deriv q t - α * deriv (deriv q) t) +
        (a + t * b) * (deriv (deriv F) (q t) * deriv q t * deriv q t +
          deriv F (q t) * deriv (deriv q) t - α * deriv (deriv (deriv q)) t) -
        b * (deriv F (q t) * deriv q t - α * deriv (deriv q) t)) t :=
    (hd_lin.mul (hmul.sub (hq3.const_mul α))).sub ((hF0.sub (hq2.const_mul α)).const_mul b)
  rw [hfull.deriv, hmul.deriv]; ring

private lemma deriv_flux1D {P : ℝ → ℝ → ℝ} {Φ Ψ : ℝ → ℝ} (hP : IsSmoothRT 3 P)
    (hΦ : ContDiff ℝ 2 Φ) (hΨ : ContDiff ℝ 2 Ψ) (β c u t : ℝ) :
    deriv (fun s ↦ -c ^ 2 * ((Φ s + t * Ψ s) * derivR P s t -
        P s t * (deriv Φ s + t * deriv Ψ s)) -
      β * ((Φ s + t * Ψ s) * derivTR P s t -
        (deriv Φ s + t * deriv Ψ s) * derivT P s t)) u =
    -c ^ 2 * ((Φ u + t * Ψ u) * derivRR P u t -
        P u t * (deriv (deriv Φ) u + t * deriv (deriv Ψ) u)) -
      β * ((Φ u + t * Ψ u) * derivT (derivRR P) u t -
        (deriv (deriv Φ) u + t * deriv (deriv Ψ) u) * derivT P u t) := by
  have hΦ' : ContDiff ℝ 1 (deriv Φ) := hΦ.deriv'
  have hΨ' : ContDiff ℝ 1 (deriv Ψ) := hΨ.deriv'
  have h1 := (hP.differentiableAt_r (by decide) u t).hasDerivAt
  have h2 := ((hP.smooth_derivR (by decide : (1 : ℕ∞) + 1 ≤ 3)).differentiableAt_r
    le_rfl u t).hasDerivAt
  have h3 := ((hP.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 3)).differentiableAt_r
    le_rfl u t).hasDerivAt
  have h4 := (((hP.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)).smooth_derivT
    (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_r le_rfl u t).hasDerivAt
  have h5 := ((hΦ.differentiable (by decide)).differentiableAt (x := u)).hasDerivAt
  have h6 := ((hΨ.differentiable (by decide)).differentiableAt (x := u)).hasDerivAt
  have h7 := ((hΦ'.differentiable (by decide)).differentiableAt (x := u)).hasDerivAt
  have h8 := ((hΨ'.differentiable (by decide)).differentiableAt (x := u)).hasDerivAt
  have hA := h5.add (h6.const_mul t)
  have hB := h7.add (h8.const_mul t)
  have hd : HasDerivAt (fun s ↦ -c ^ 2 * ((Φ s + t * Ψ s) * derivR P s t -
      P s t * (deriv Φ s + t * deriv Ψ s)) -
    β * ((Φ s + t * Ψ s) * derivTR P s t -
      (deriv Φ s + t * deriv Ψ s) * derivT P s t)) _ u :=
    ((((hA.mul h2).sub (h1.mul hB)).const_mul (-c ^ 2)).sub
      (((hA.mul h4).sub (hB.mul h3)).const_mul β))
  have hcomm : derivR (derivTR P) u t = derivT (derivRR P) u t :=
    (hP.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)).derivRT_eq_derivTR le_rfl u t
  rw [hd.deriv]; change -c ^ 2 * ((deriv Φ u + t * deriv Ψ u) * derivR P u t +
      (Φ u + t * Ψ u) * derivRR P u t - (derivR P u t * (deriv Φ u + t * deriv Ψ u) +
      P u t * (deriv (deriv Φ) u + t * deriv (deriv Ψ) u))) -
    β * ((deriv Φ u + t * deriv Ψ u) * derivTR P u t +
      (Φ u + t * Ψ u) * derivR (derivTR P) u t -
      ((deriv (deriv Φ) u + t * deriv (deriv Ψ) u) * derivT P u t +
        (deriv Φ u + t * deriv Ψ u) * derivRT P u t)) = _
  rw [hcomm, hP.derivRT_eq_derivTR (by decide) u t]; ring

private lemma deriv_quad_sub_linear {p : ℝ → ℝ → ℝ} (hp : IsSmoothRT 2 p) (a b r t : ℝ) :
    derivTT (fun r' s' ↦ a * p r' s' - b * p r' s' ^ 2) r t =
      a * derivTT p r t - b * derivTT (fun r' s' ↦ p r' s' ^ 2) r t := by
  have h1 : ∀ t', derivT (fun r' s' ↦ a * p r' s' - b * p r' s' ^ 2) r t' =
      a * derivT p r t' - b * derivT (fun r' s' ↦ p r' s' ^ 2) r t' := fun t' ↦ by
    have hdp := (hp.differentiableAt_t (by decide) r t').hasDerivAt
    have hd : HasDerivAt (fun s' ↦ a * p r s' - b * p r s' ^ 2) _ t' :=
      (hdp.const_mul a).sub ((hdp.pow 2).const_mul b)
    have hsq : HasDerivAt (fun s' ↦ p r s' ^ 2) _ t' := hdp.pow 2
    rw [derivT_def, hd.deriv, derivT_def, ← hsq.deriv, derivT_def]
  have hp_sq : IsSmoothRT 2 (fun r' s' ↦ p r' s' ^ 2) := hp.pow 2
  have hdpt := ((hp.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t
    le_rfl r t).hasDerivAt
  have hdp2 := ((hp_sq.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t
    le_rfl r t).hasDerivAt
  have hd : HasDerivAt (fun t' ↦ a * derivT p r t' - b * derivT (fun r' s' ↦ p r' s' ^ 2) r t')
      _ t := (hdpt.const_mul a).sub (hdp2.const_mul b)
  rw [derivTT_def, derivT_def, funext h1, hd.deriv]; simp only [derivTT_def, derivT_def]

private lemma isSmoothNDT_slice_t {n : ℕ} {k : ℕ∞} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : IsSmoothNDT k f) (x : EuclideanSpace ℝ (Fin n)) : ContDiff ℝ k (fun t' ↦ f x t') :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma isSmoothNDT_slice_x {n : ℕ} {k : ℕ∞} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : IsSmoothNDT k f) (t : ℝ) : ContDiff ℝ k (fun y ↦ f y t) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma fderiv_uncurry_inr {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hd : Differentiable ℝ (Function.uncurry f)) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    derivTn f x t = fderiv ℝ (Function.uncurry f) (x, t) (0, 1) := by
  have h1 : HasFDerivAt (fun t' : ℝ ↦ (x, t'))
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n)).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
    (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
  simpa [derivTn_def, Function.comp_def] using
    ((hd (x, t)).hasFDerivAt.comp t h1).hasDerivAt.deriv

private lemma fderiv_uncurry_inl {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hd : Differentiable ℝ (Function.uncurry f)) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    derivXn i f x t = fderiv ℝ (Function.uncurry f) (x, t) (EuclideanSpace.single i 1, 0) := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have h2 := (hd (x, t)).hasFDerivAt.comp x h1
  change (fderiv ℝ (Function.uncurry f ∘ fun y ↦ (y, t)) x) (EuclideanSpace.single i 1) = _
  rw [h2.fderiv]; rfl

private lemma isSmoothNDT_smooth_derivTn {n : ℕ} {k m : ℕ∞} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : IsSmoothNDT k f) (hm : m + 1 ≤ k) : IsSmoothNDT m (derivTn f) := by
  have hd := hf.differentiable
    (by exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) (le_trans le_add_self hm)).ne')
  have heq : Function.uncurry (derivTn f) =
      fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ fderiv ℝ (Function.uncurry f) q (0, 1) :=
    funext fun ⟨x, t⟩ ↦ fderiv_uncurry_inr hd x t
  rw [isSmoothNDT_iff, heq]
  exact ((hf.of_le hm).fderiv_right le_rfl).clm_apply contDiff_const

private lemma isSmoothNDT_smooth_derivXn {n : ℕ} {k m : ℕ∞} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : IsSmoothNDT k f) (hm : m + 1 ≤ k) (i : Fin n) : IsSmoothNDT m (derivXn i f) := by
  have hd := hf.differentiable
    (by exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) (le_trans le_add_self hm)).ne')
  have heq : Function.uncurry (derivXn i f) = fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      fderiv ℝ (Function.uncurry f) q (EuclideanSpace.single i 1, 0) :=
    funext fun ⟨x, t⟩ ↦ fderiv_uncurry_inl hd i x t
  rw [isSmoothNDT_iff, heq]
  exact ((hf.of_le hm).fderiv_right le_rfl).clm_apply contDiff_const

private lemma isSmoothNDT_derivXTn_eq_derivTXn {n : ℕ} {k : ℕ∞}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : IsSmoothNDT k f) (hk : 2 ≤ k) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    derivXn i (derivTn f) x t = derivTXn i f x t := by
  have hd := hf.differentiable
    (by exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 2) hk).ne')
  have h11 : (1 : ℕ∞) + 1 ≤ k := le_trans (by decide : (1 : ℕ∞) + 1 ≤ 2) hk
  have heq1 : Function.uncurry (derivTn f) =
      fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ fderiv ℝ (Function.uncurry f) q (0, 1) :=
    funext fun ⟨y, s⟩ ↦ fderiv_uncurry_inr hd y s
  have heq2 : Function.uncurry (derivXn i f) = fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      fderiv ℝ (Function.uncurry f) q (EuclideanSpace.single i 1, 0) :=
    funext fun ⟨y, s⟩ ↦ fderiv_uncurry_inl hd i y s
  rw [fderiv_uncurry_inl ((isSmoothNDT_smooth_derivTn hf h11).differentiable (by decide)) i,
    derivTXn_def,
    fderiv_uncurry_inr ((isSmoothNDT_smooth_derivXn hf h11 i).differentiable (by decide)),
    heq1, heq2]
  have hmin : minSmoothness ℝ 2 ≤ (k : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr hk
  exact TauCeti.fderiv_fderiv_apply_comm hf.contDiffAt hmin (0, 1) (EuclideanSpace.single i 1, 0)

/-! ### Subsection 6.1: Westervelt equations in Cartesian coordinates (`nD`, `2D`, `3D`) -/

/-- General `n`-dimensional Westervelt equation `(\ref{Westervelt_nD})`. -/
@[expose] noncomputable def IsWesterveltNDSol {n : ℕ} (α β c : ℝ) (F : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Prop :=
  derivTTn (fun y s ↦ F (p y s)) x t - α * derivTTTn p x t -
    β * derivTn (laplacianXn p) x t = c ^ 2 * laplacianXn p x t

@[simp] theorem isWesterveltNDSol_iff {n : ℕ} (α β c : ℝ) (F : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    IsWesterveltNDSol α β c F p x t ↔
      derivTTn (fun y s ↦ F (p y s)) x t - α * derivTTTn p x t -
        β * derivTn (laplacianXn p) x t = c ^ 2 * laplacianXn p x t := Iff.rfl

/-- Expansion `(\ref{laplacian-nD})` of `laplacianXn p x t` as `∑ i, derivXXn i p x t`. -/
theorem laplacianXn_eq_sum_derivXXn {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hp : ContDiffAt ℝ 2 (fun y ↦ p y t) x) :
    laplacianXn p x t = ∑ i : Fin n, derivXXn i p x t := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ p y t)) x :=
    (hp.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide)
  have hb : ∀ i : Fin n, (EuclideanSpace.basisFun (Fin n) ℝ i : EuclideanSpace ℝ (Fin n)) =
      EuclideanSpace.single i 1 := fun i ↦ by
    ext j; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  simpa [laplacianXn_def, derivXXn_def, derivXn_def, hb] using
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hd

/-- Low-order multiplier `Λ(x, t) = ϕ(x) + t * ψ(x)` `(\ref{multiplier_Westervelt_nD})`. -/
@[expose] def westerveltNDMultiplier {n : ℕ} (ϕ ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ := ϕ x + t * ψ x

@[simp] theorem westerveltNDMultiplier_apply {n : ℕ} (ϕ ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    westerveltNDMultiplier ϕ ψ x t = ϕ x + t * ψ x := rfl

/-- Conserved density `T^t` in `(\ref{CLs_Westervelt_nD})`. -/
@[expose] noncomputable def westerveltNDDensityT {n : ℕ} (α : ℝ) (F : ℝ → ℝ)
    (ϕ ψ : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (ϕ x + t * ψ x) * (deriv F (p x t) * derivTn p x t - α * derivTTn p x t) -
    ψ x * (F (p x t) - α * derivTn p x t)

@[simp] theorem westerveltNDDensityT_apply {n : ℕ} (α : ℝ) (F : ℝ → ℝ)
    (ϕ ψ : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    westerveltNDDensityT α F ϕ ψ p x t =
      (ϕ x + t * ψ x) * (deriv F (p x t) * derivTn p x t - α * derivTTn p x t) -
        ψ x * (F (p x t) - α * derivTn p x t) := rfl

/-- Conserved spatial flux `T^{x^i}` in `(\ref{CLs_Westervelt_nD})`. -/
@[expose] noncomputable def westerveltNDFluxX {n : ℕ} (β c : ℝ)
    (ϕ ψ : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  -c ^ 2 * ((ϕ x + t * ψ x) * derivXn i p x t -
      p x t * (fderiv ℝ ϕ x (EuclideanSpace.single i 1) +
        t * fderiv ℝ ψ x (EuclideanSpace.single i 1))) -
    β * ((ϕ x + t * ψ x) * derivTXn i p x t -
      (fderiv ℝ ϕ x (EuclideanSpace.single i 1) +
        t * fderiv ℝ ψ x (EuclideanSpace.single i 1)) * derivTn p x t)

@[simp] theorem westerveltNDFluxX_apply {n : ℕ} (β c : ℝ)
    (ϕ ψ : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    westerveltNDFluxX β c ϕ ψ p i x t =
      -c ^ 2 * ((ϕ x + t * ψ x) * derivXn i p x t -
          p x t * (fderiv ℝ ϕ x (EuclideanSpace.single i 1) +
            t * fderiv ℝ ψ x (EuclideanSpace.single i 1))) -
        β * ((ϕ x + t * ψ x) * derivTXn i p x t -
          (fderiv ℝ ϕ x (EuclideanSpace.single i 1) +
            t * fderiv ℝ ψ x (EuclideanSpace.single i 1)) * derivTn p x t) := rfl

/-- Off-shell `n`-dimensional characteristic divergence identity for `(\ref{Westervelt_nD})`. -/
theorem westerveltND_characteristic_identity {n : ℕ} (α β c : ℝ) (F : ℝ → ℝ)
    (ϕ ψ : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hF : ContDiff ℝ 2 F) (hp : IsSmoothNDT 3 p) (hϕ : ContDiff ℝ 2 ϕ) (hψ : ContDiff ℝ 2 ψ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    derivTn (westerveltNDDensityT α F ϕ ψ p) x t +
      ∑ i : Fin n, derivXn i (westerveltNDFluxX β c ϕ ψ p i) x t =
      westerveltNDMultiplier ϕ ψ x t *
        (derivTTn (fun y s ↦ F (p y s)) x t - α * derivTTTn p x t -
          β * derivTn (laplacianXn p) x t - c ^ 2 * laplacianXn p x t) +
      (c ^ 2 * p x t + β * derivTn p x t) *
        (Laplacian.laplacian ϕ x + t * Laplacian.laplacian ψ x) := by
  have hTt : derivTn (westerveltNDDensityT α F ϕ ψ p) x t =
      (ϕ x + t * ψ x) * (derivTTn (fun y s ↦ F (p y s)) x t - α * derivTTTn p x t) := by
    have hcomp : (fun s ↦ derivTn (fun y u ↦ F (p y u)) x s) =
        fun s ↦ deriv F (p x s) * derivTn p x s := funext fun s ↦
      deriv_comp s ((hF.differentiable (by decide)).differentiableAt)
        (((isSmoothNDT_slice_t hp x).differentiable (by decide)).differentiableAt)
    have h1 := deriv_density1D hF (isSmoothNDT_slice_t hp x) α (ϕ x) (ψ x) t
    change deriv (fun s ↦ (ϕ x + s * ψ x) * (deriv F (p x s) * derivTn p x s -
      α * deriv (fun s' ↦ derivTn p x s') s) - ψ x * (F (p x s) - α * derivTn p x s)) t =
      (ϕ x + t * ψ x) * (deriv (fun s ↦ derivTn (fun y u ↦ F (p y u)) x s) t -
        α * deriv (fun s ↦ deriv (fun s' ↦ derivTn p x s') s) t)
    rw [hcomp]; exact h1
  have h23 : (2 : WithTop ℕ∞) ≤ (3 : WithTop ℕ∞) := by decide
  have hlap_p := laplacianXn_eq_sum_derivXXn (x := x)
    (((isSmoothNDT_slice_x hp t).of_le h23).contDiffAt)
  have hlap_pt : derivTn (laplacianXn p) x t = ∑ i : Fin n, derivTXXn i p x t := by
    have hfun : (fun s ↦ laplacianXn p x s) = fun s ↦ ∑ i : Fin n, derivXXn i p x s :=
      funext fun s ↦ laplacianXn_eq_sum_derivXXn (x := x)
        (((isSmoothNDT_slice_x hp s).of_le h23).contDiffAt)
    have hd : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun s ↦ derivXXn i p x s) (derivTXXn i p x t) t := fun i _ ↦
      ((isSmoothNDT_slice_t (isSmoothNDT_smooth_derivXn (isSmoothNDT_smooth_derivXn hp
        (by decide : (2 : ℕ∞) + 1 ≤ 3) i) (by decide : (1 : ℕ∞) + 1 ≤ 2) i) x).differentiable
        (by decide)).differentiableAt.hasDerivAt
    have hsum : (fun s ↦ ∑ i, derivXXn i p x s) = ∑ i, fun s ↦ derivXXn i p x s := by
      ext s; simp
    rw [derivTn_def, hfun, hsum, (HasDerivAt.sum hd).deriv]
  have hlap_ϕ : Laplacian.laplacian ϕ x = ∑ i : Fin n, derivXXn i (fun y _ ↦ ϕ y) x t := by
    simpa [laplacianXn_def] using
      laplacianXn_eq_sum_derivXXn (p := fun y _ ↦ ϕ y) (t := t) hϕ.contDiffAt
  have hlap_ψ : Laplacian.laplacian ψ x = ∑ i : Fin n, derivXXn i (fun y _ ↦ ψ y) x t := by
    simpa [laplacianXn_def] using
      laplacianXn_eq_sum_derivXXn (p := fun y _ ↦ ψ y) (t := t) hψ.contDiffAt
  have hTx : ∀ i : Fin n, derivXn i (westerveltNDFluxX β c ϕ ψ p i) x t =
      -c ^ 2 * ((ϕ x + t * ψ x) * derivXXn i p x t -
        p x t * (derivXXn i (fun y _ ↦ ϕ y) x t + t * derivXXn i (fun y _ ↦ ψ y) x t)) -
      β * ((ϕ x + t * ψ x) * derivTXXn i p x t -
        (derivXXn i (fun y _ ↦ ϕ y) x t + t * derivXXn i (fun y _ ↦ ψ y) x t) *
          derivTn p x t) := by
    intro i; set v := EuclideanSpace.single i (1 : ℝ)
    have hpx_s := isSmoothNDT_smooth_derivXn hp (by decide : (2 : ℕ∞) + 1 ≤ 3) i
    have hpt_s := isSmoothNDT_smooth_derivTn hp (by decide : (2 : ℕ∞) + 1 ≤ 3)
    have hptx_s := isSmoothNDT_smooth_derivTn hpx_s (by decide : (1 : ℕ∞) + 1 ≤ 2)
    have hdx_p : HasFDerivAt (fun y ↦ p y t) (fderiv ℝ (fun y ↦ p y t) x) x :=
      ((isSmoothNDT_slice_x hp t).differentiable (by decide)).differentiableAt.hasFDerivAt
    have hdx_px : HasFDerivAt (fun y ↦ derivXn i p y t)
        (fderiv ℝ (fun y ↦ derivXn i p y t) x) x :=
      ((isSmoothNDT_slice_x hpx_s t).differentiable (by decide)).differentiableAt.hasFDerivAt
    have hdx_pt : HasFDerivAt (fun y ↦ derivTn p y t) (fderiv ℝ (fun y ↦ derivTn p y t) x) x :=
      ((isSmoothNDT_slice_x hpt_s t).differentiable (by decide)).differentiableAt.hasFDerivAt
    have hdx_ptx : HasFDerivAt (fun y ↦ derivTXn i p y t)
        (fderiv ℝ (fun y ↦ derivTXn i p y t) x) x :=
      ((isSmoothNDT_slice_x hptx_s t).differentiable (by decide)).differentiableAt.hasFDerivAt
    have hdx_ϕ := ((hϕ.differentiable (by decide)).differentiableAt (x := x)).hasFDerivAt
    have hdx_ψ := ((hψ.differentiable (by decide)).differentiableAt (x := x)).hasFDerivAt
    have hdx_dϕ := ((((hϕ.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      (by decide)).differentiableAt (x := x)).clm_apply (differentiableAt_const v)).hasFDerivAt
    have hdx_dψ := ((((hψ.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      (by decide)).differentiableAt (x := x)).clm_apply (differentiableAt_const v)).hasFDerivAt
    have hf := (((((hdx_ϕ.fun_add (hdx_ψ.const_mul t)).fun_mul hdx_px).fun_sub
      (hdx_p.fun_mul (hdx_dϕ.fun_add (hdx_dψ.const_mul t)))).const_mul (-c ^ 2)).fun_sub
      ((((hdx_ϕ.fun_add (hdx_ψ.const_mul t)).fun_mul hdx_ptx).fun_sub
        ((hdx_dϕ.fun_add (hdx_dψ.const_mul t)).fun_mul hdx_pt)).const_mul β)).fderiv
    have heq : (fun y ↦ westerveltNDFluxX β c ϕ ψ p i y t) = fun y ↦
        -c ^ 2 * ((ϕ y + t * ψ y) * derivXn i p y t -
            p y t * (fderiv ℝ ϕ y v + t * fderiv ℝ ψ y v)) -
          β * ((ϕ y + t * ψ y) * derivTXn i p y t -
            (fderiv ℝ ϕ y v + t * fderiv ℝ ψ y v) * derivTn p y t) := rfl
    have hv1 : (fderiv ℝ (fun y ↦ derivXn i p y t) x) v = derivXXn i p x t := by
      rw [← derivXn_def, ← derivXXn_def]
    have hv2 : (fderiv ℝ (fun y ↦ p y t) x) v = derivXn i p x t := by
      rw [← derivXn_def]
    have hv3 : (fderiv ℝ (fun y ↦ derivTXn i p y t) x) v = derivTXXn i p x t := by
      have htx : derivTXn i p = derivTn (derivXn i p) := by
        ext y s; rw [derivTXn_def]
      have hfun : derivXn i (derivXn i p) = derivXXn i p := by
        ext y s; rw [derivXXn_def]
      rw [← derivXn_def, htx, isSmoothNDT_derivXTn_eq_derivTXn hpx_s le_rfl i x t, derivTXn_def,
        hfun, ← derivTXXn_def]
    have hv4 : (fderiv ℝ (fun y ↦ derivTn p y t) x) v = derivTXn i p x t := by
      rw [← derivXn_def, isSmoothNDT_derivXTn_eq_derivTXn hp (by decide) i x t]
    have hv5 : (fderiv ℝ (fun y ↦ (fderiv ℝ ϕ y) v) x) v = derivXXn i (fun y _ ↦ ϕ y) x t := by
      simp only [derivXXn_def, derivXn_def]; rfl
    have hv6 : (fderiv ℝ (fun y ↦ (fderiv ℝ ψ y) v) x) v = derivXXn i (fun y _ ↦ ψ y) x t := by
      simp only [derivXXn_def, derivXn_def]; rfl
    rw [derivXn_def, heq, hf]
    simp only [sub_apply, smul_apply, add_apply, smul_eq_mul]
    rw [show (EuclideanSpace.single i (1 : ℝ)) = v from rfl, hv1, hv2, hv3, hv4, hv5, hv6]
    ring
  have hTx' : ∀ i : Fin n, derivXn i (westerveltNDFluxX β c ϕ ψ p i) x t =
      (-c ^ 2 * (ϕ x + t * ψ x)) * derivXXn i p x t +
      (c ^ 2 * p x t) * derivXXn i (fun y _ ↦ ϕ y) x t +
      (t * c ^ 2 * p x t) * derivXXn i (fun y _ ↦ ψ y) x t +
      (-β * (ϕ x + t * ψ x)) * derivTXXn i p x t +
      (β * derivTn p x t) * derivXXn i (fun y _ ↦ ϕ y) x t +
      (t * β * derivTn p x t) * derivXXn i (fun y _ ↦ ψ y) x t := fun i ↦ by
    rw [hTx i]; ring
  rw [hTt, hlap_p, hlap_pt, hlap_ϕ, hlap_ψ, westerveltNDMultiplier_apply]
  simp only [hTx', Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- On-shell `n`-dimensional conservation law `(\ref{CLs_Westervelt_nD})` for harmonic `ϕ, ψ`
`(\ref{conditions_Westervelt_ndim})`. -/
theorem westerveltND_conservationLaw {n : ℕ} (α β c : ℝ) (F : ℝ → ℝ)
    (ϕ ψ : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hF : ContDiff ℝ 2 F) (hp : IsSmoothNDT 3 p) (hϕ : ContDiff ℝ 2 ϕ) (hψ : ContDiff ℝ 2 ψ)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hϕ_harm : InnerProductSpace.HarmonicAt ϕ x) (hψ_harm : InnerProductSpace.HarmonicAt ψ x)
    (hsol : IsWesterveltNDSol α β c F p x t) :
    IsConservationLawNDT (westerveltNDDensityT α F ϕ ψ p) (westerveltNDFluxX β c ϕ ψ p) x t := by
  rw [isConservationLawNDT_iff,
    westerveltND_characteristic_identity α β c F ϕ ψ p hF hp hϕ hψ x t]
  rw [isWesterveltNDSol_iff] at hsol
  have h1 : Laplacian.laplacian ϕ x = 0 := hϕ_harm.2.self_of_nhds
  have h2 : Laplacian.laplacian ψ x = 0 := hψ_harm.2.self_of_nhds
  rw [h1, h2, hsol]; ring

private lemma hasDerivAt_fin1Curve (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (WithLp.toLp 2 ![u] : EuclideanSpace ℝ (Fin 1)))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) s := by
  have heq : (fun u : ℝ ↦ (WithLp.toLp 2 ![u] : EuclideanSpace ℝ (Fin 1))) =
      fun u : ℝ ↦ u • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := funext fun u ↦ by
    ext i; fin_cases i; simp [EuclideanSpace.single]
  rw [heq]; simpa using (hasDerivAt_id s).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

/-- In `1` spatial dimension, `HarmonicAt ϕ x` implies the second coordinate derivative vanishes.
-/
theorem deriv_deriv_eq_zero_of_harmonicAt_fin1 {ϕ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hϕ : InnerProductSpace.HarmonicAt ϕ x) :
    deriv (deriv (fun s : ℝ ↦ ϕ (WithLp.toLp 2 ![s]))) (x 0) = 0 := by
  have hlap : Laplacian.laplacian ϕ x = 0 := hϕ.2.self_of_nhds
  have hsum : Laplacian.laplacian ϕ x = derivXXn 0 (fun y _ ↦ ϕ y) x 0 := by
    simpa [laplacianXn_def] using laplacianXn_eq_sum_derivXXn (p := fun y _ ↦ ϕ y) (t := 0) hϕ.1
  have hx_eq : (WithLp.toLp 2 ![x 0] : EuclideanSpace ℝ (Fin 1)) = x := by
    ext i; fin_cases i; rfl
  have hcont_nhds : ∀ᶠ s in 𝓝 (x 0), ContDiffAt ℝ 2 ϕ (WithLp.toLp 2 ![s]) := by
    have h1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 ϕ y := hϕ.1.eventually (by decide)
    rw [← hx_eq] at h1; exact (hasDerivAt_fin1Curve (x 0)).continuousAt.eventually h1
  have h1 : (fun s : ℝ ↦ derivXn 0 (fun y _ ↦ ϕ y) (WithLp.toLp 2 ![s]) 0) =ᶠ[𝓝 (x 0)]
      fun s ↦ deriv (fun u : ℝ ↦ ϕ (WithLp.toLp 2 ![u])) s :=
    hcont_nhds.mono fun s hs ↦ by
      have hd := (hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_fin1Curve s)
      change (fderiv ℝ ϕ (WithLp.toLp 2 ![s])) (EuclideanSpace.single 0 1) =
        deriv (fun u : ℝ ↦ ϕ (WithLp.toLp 2 ![u])) s
      exact hd.deriv.symm
  have hd2 : DifferentiableAt ℝ (fun y ↦ derivXn 0 (fun z _ ↦ ϕ z) y 0)
      (WithLp.toLp 2 ![x 0]) := by
    rw [hx_eq]
    exact (((hϕ.1.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by decide)).clm_apply (differentiableAt_const _))
  have h2 : derivXXn 0 (fun y _ ↦ ϕ y) x 0 =
      deriv (deriv (fun s : ℝ ↦ ϕ (WithLp.toLp 2 ![s]))) (x 0) := by
    have hcomp := (HasFDerivAt.comp_hasDerivAt (x 0) hd2.hasFDerivAt
      (hasDerivAt_fin1Curve (x 0))).deriv
    change deriv (fun u ↦ derivXn 0 (fun z _ ↦ ϕ z) (WithLp.toLp 2 ![u]) 0) (x 0) =
      (fderiv ℝ (fun y ↦ derivXn 0 (fun z _ ↦ ϕ z) y 0) (WithLp.toLp 2 ![x 0]))
        (EuclideanSpace.single 0 1) at hcomp
    rw [derivXXn_def, derivXn_def, ← hx_eq]
    change (fderiv ℝ (fun y ↦ derivXn 0 (fun z _ ↦ ϕ z) y 0) (WithLp.toLp 2 ![x 0]))
      (EuclideanSpace.single 0 1) = _
    rw [← hcomp]; exact h1.deriv_eq
  linarith

/-- In `1` spatial dimension, globally harmonic functions are affine: `ϕ x = a * x 0 + b`. -/
theorem exists_affine_of_forall_harmonicAt_fin1 {ϕ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hϕ : ∀ x : EuclideanSpace ℝ (Fin 1), InnerProductSpace.HarmonicAt ϕ x) :
    ∃ a b : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1), ϕ x = a * x 0 + b := by
  have hf_diff : Differentiable ℝ (fun s : ℝ ↦ ϕ (WithLp.toLp 2 ![s])) := fun s ↦
    ((hϕ (WithLp.toLp 2 ![s])).1.differentiableAt (by decide)).comp s
      (hasDerivAt_fin1Curve s).differentiableAt
  have hf'_diff : Differentiable ℝ (deriv (fun s : ℝ ↦ ϕ (WithLp.toLp 2 ![s]))) := fun s ↦ by
    have h1 : deriv (fun s : ℝ ↦ ϕ (WithLp.toLp 2 ![s])) =
        fun u ↦ fderiv ℝ ϕ (WithLp.toLp 2 ![u]) (EuclideanSpace.single 0 1) := funext fun u ↦
      (HasFDerivAt.comp_hasDerivAt u
        ((hϕ (WithLp.toLp 2 ![u])).1.differentiableAt (by decide)).hasFDerivAt
        (hasDerivAt_fin1Curve u)).deriv
    rw [h1]
    exact ((((hϕ (WithLp.toLp 2 ![s])).1.fderiv_right
      (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide)).clm_apply
      (differentiableAt_const _)).comp s (hasDerivAt_fin1Curve s).differentiableAt
  have hconst_deriv : ∀ s : ℝ, deriv (fun u : ℝ ↦ ϕ (WithLp.toLp 2 ![u])) s =
      deriv (fun u : ℝ ↦ ϕ (WithLp.toLp 2 ![u])) 0 := fun s ↦
    is_const_of_deriv_eq_zero hf'_diff
      (fun u ↦ deriv_deriv_eq_zero_of_harmonicAt_fin1 (hϕ (WithLp.toLp 2 ![u]))) s 0
  let c0 := deriv (fun u : ℝ ↦ ϕ (WithLp.toLp 2 ![u])) 0
  let d0 := ϕ (WithLp.toLp 2 ![0])
  refine ⟨c0, d0, fun x ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ ϕ (WithLp.toLp 2 ![s]) - (c0 * s + d0)
  have hg_diff : Differentiable ℝ g := fun u ↦
    (hf_diff u).sub ((differentiableAt_id.const_mul c0).add (differentiableAt_const d0))
  have hg_zero : g (x 0) = g 0 := is_const_of_deriv_eq_zero hg_diff
    (fun u ↦ by
      have hd := ((hf_diff u).hasDerivAt.sub
        (((hasDerivAt_id u).const_mul c0).add (hasDerivAt_const u d0))).deriv
      change deriv g u = _ at hd
      rw [hd, hconst_deriv u]; ring) (x 0) 0
  have hx_eq : (WithLp.toLp 2 ![x 0] : EuclideanSpace ℝ (Fin 1)) = x := by
    ext i; fin_cases i; rfl
  have hf_val : ϕ (WithLp.toLp 2 ![x 0]) = c0 * x 0 + d0 := by
    dsimp [g] at hg_zero; linarith
  simpa [hx_eq] using hf_val

/-! ### Subsection 6.1.1: Two-dimensional Cartesian Westervelt equation -/

/-- Original 2D acoustic Westervelt equation `(\ref{westervelt-2D-general})`. -/
@[expose] noncomputable def IsWestervelt2DAcousticSol (ρ₀ c₀ δ γ : ℝ)
    (p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Prop :=
  (derivXX2 p x y t + derivYY2 p x y t - (1 / c₀ ^ 2) * derivTT2 p x y t) +
    (δ / c₀ ^ 4) * derivTTT2 p x y t +
    (γ / (ρ₀ * c₀ ^ 4)) * derivTT2 (fun x' y' t' ↦ p x' y' t' ^ 2) x y t = 0

@[simp] theorem isWestervelt2DAcousticSol_iff (ρ₀ c₀ δ γ : ℝ) (p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    IsWestervelt2DAcousticSol ρ₀ c₀ δ γ p x y t ↔
      (derivXX2 p x y t + derivYY2 p x y t - (1 / c₀ ^ 2) * derivTT2 p x y t) +
        (δ / c₀ ^ 4) * derivTTT2 p x y t +
        (γ / (ρ₀ * c₀ ^ 4)) * derivTT2 (fun x' y' t' ↦ p x' y' t' ^ 2) x y t = 0 := Iff.rfl

/-- Generalized 2D Westervelt equation `(\ref{Westervelt_2D})`. -/
@[expose] noncomputable def IsWestervelt2DSol (α β c : ℝ) (F : ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Prop :=
  derivTT2 (fun x' y' t' ↦ F (p x' y' t')) x y t -
    c ^ 2 * (derivXX2 p x y t + derivYY2 p x y t) - α * derivTTT2 p x y t -
    β * derivT2 (fun x' y' t' ↦ derivXX2 p x' y' t' + derivYY2 p x' y' t') x y t = 0

@[simp] theorem isWestervelt2DSol_iff (α β c : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    IsWestervelt2DSol α β c F p x y t ↔
      derivTT2 (fun x' y' t' ↦ F (p x' y' t')) x y t -
        c ^ 2 * (derivXX2 p x y t + derivYY2 p x y t) - α * derivTTT2 p x y t -
        β * derivT2 (fun x' y' t' ↦ derivXX2 p x' y' t' + derivYY2 p x' y' t') x y t = 0 :=
  Iff.rfl

/-- Reduction from `(\ref{westervelt-2D-general})` to `(\ref{Westervelt_2D})`. -/
theorem isWestervelt2DAcousticSol_iff_isWestervelt2DSol {ρ₀ c₀ δ γ c : ℝ}
    (hρ₀ : ρ₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hc : c ^ 2 = ρ₀ * c₀ ^ 4)
    {p : ℝ → ℝ → ℝ → ℝ} (hp : IsSmooth2DT 2 p) (x y t : ℝ) :
    IsWestervelt2DAcousticSol ρ₀ c₀ δ γ p x y t ↔
      IsWestervelt2DSol (δ * ρ₀) 0 c (fun s ↦ ρ₀ * c₀ ^ 2 * s - γ * s ^ 2) p x y t := by
  have hp_rt : IsSmoothRT 2 (fun x' t' ↦ p x' y t') :=
    hp.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have h2 : derivTT2 (fun x' y' s' ↦ ρ₀ * c₀ ^ 2 * p x' y' s' - γ * p x' y' s' ^ 2) x y t =
      ρ₀ * c₀ ^ 2 * derivTT2 p x y t - γ * derivTT2 (fun x' y' s' ↦ p x' y' s' ^ 2) x y t :=
    deriv_quad_sub_linear hp_rt (ρ₀ * c₀ ^ 2) γ x t
  simp only [isWestervelt2DAcousticSol_iff, isWestervelt2DSol_iff, h2, hc, zero_mul, sub_zero]
  constructor <;> intro h
  · have hmul := congrArg (-(ρ₀ * c₀ ^ 4) * ·) h
    simp only [mul_zero] at hmul; field_simp [hρ₀, hc₀] at hmul ⊢; linarith
  · field_simp [hρ₀, hc₀] at h ⊢; linarith

/-- Conserved density `T^t` in `(\ref{CL_Westervelt_2D-density-flux})`. -/
@[expose] noncomputable def westervelt2DDensityT (α : ℝ) (F : ℝ → ℝ) (ϕ ψ : ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (ϕ x y + t * ψ x y) * (deriv F (p x y t) * derivT2 p x y t - α * derivTT2 p x y t) -
    ψ x y * (F (p x y t) - α * derivT2 p x y t)

@[simp] theorem westervelt2DDensityT_apply (α : ℝ) (F : ℝ → ℝ) (ϕ ψ : ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    westervelt2DDensityT α F ϕ ψ p x y t =
      (ϕ x y + t * ψ x y) * (deriv F (p x y t) * derivT2 p x y t - α * derivTT2 p x y t) -
        ψ x y * (F (p x y t) - α * derivT2 p x y t) := rfl

/-- Conserved `x`-flux `T^x` in `(\ref{CL_Westervelt_2D-density-flux})`. -/
@[expose] noncomputable def westervelt2DFluxX (β c : ℝ) (ϕ ψ : ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -c ^ 2 * ((ϕ x y + t * ψ x y) * derivX2 p x y t -
      p x y t * (derivR ϕ x y + t * derivR ψ x y)) -
    β * ((ϕ x y + t * ψ x y) * derivTX2 p x y t -
      (derivR ϕ x y + t * derivR ψ x y) * derivT2 p x y t)

@[simp] theorem westervelt2DFluxX_apply (β c : ℝ) (ϕ ψ : ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    westervelt2DFluxX β c ϕ ψ p x y t =
      -c ^ 2 * ((ϕ x y + t * ψ x y) * derivX2 p x y t -
          p x y t * (derivR ϕ x y + t * derivR ψ x y)) -
        β * ((ϕ x y + t * ψ x y) * derivTX2 p x y t -
          (derivR ϕ x y + t * derivR ψ x y) * derivT2 p x y t) := rfl

/-- Conserved `y`-flux `T^y` in `(\ref{CL_Westervelt_2D-density-flux})`. -/
@[expose] noncomputable def westervelt2DFluxY (β c : ℝ) (ϕ ψ : ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -c ^ 2 * ((ϕ x y + t * ψ x y) * derivY2 p x y t -
      p x y t * (derivT ϕ x y + t * derivT ψ x y)) -
    β * ((ϕ x y + t * ψ x y) * derivTY2 p x y t -
      (derivT ϕ x y + t * derivT ψ x y) * derivT2 p x y t)

@[simp] theorem westervelt2DFluxY_apply (β c : ℝ) (ϕ ψ : ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    westervelt2DFluxY β c ϕ ψ p x y t =
      -c ^ 2 * ((ϕ x y + t * ψ x y) * derivY2 p x y t -
          p x y t * (derivT ϕ x y + t * derivT ψ x y)) -
        β * ((ϕ x y + t * ψ x y) * derivTY2 p x y t -
          (derivT ϕ x y + t * derivT ψ x y) * derivT2 p x y t) := rfl

/-- Off-shell 2D characteristic divergence identity `(\ref{CL_char_Westervelt})`. -/
theorem westervelt2D_characteristic_identity (α β c : ℝ) (F : ℝ → ℝ) (ϕ ψ : ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ) (hF : ContDiff ℝ 2 F) (hp : IsSmooth2DT 3 p)
    (hϕ : IsSmoothRT 2 ϕ) (hψ : IsSmoothRT 2 ψ) (x y t : ℝ) :
    derivT2 (westervelt2DDensityT α F ϕ ψ p) x y t +
      derivX2 (westervelt2DFluxX β c ϕ ψ p) x y t +
      derivY2 (westervelt2DFluxY β c ϕ ψ p) x y t =
      (ϕ x y + t * ψ x y) *
        (derivTT2 (fun x' y' t' ↦ F (p x' y' t')) x y t -
          c ^ 2 * (derivXX2 p x y t + derivYY2 p x y t) - α * derivTTT2 p x y t -
          β * derivT2 (fun x' y' t' ↦ derivXX2 p x' y' t' + derivYY2 p x' y' t') x y t) +
      (p x y t * c ^ 2 + β * derivT2 p x y t) *
        (derivRR ϕ x y + derivTT ϕ x y + t * (derivRR ψ x y + derivTT ψ x y)) := by
  have hp_t : ContDiff ℝ 3 (fun t' ↦ p x y t') :=
    hp.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hTt : derivT2 (westervelt2DDensityT α F ϕ ψ p) x y t =
      (ϕ x y + t * ψ x y) *
        (derivTT2 (fun x' y' t' ↦ F (p x' y' t')) x y t - α * derivTTT2 p x y t) := by
    have hcomp : (fun u ↦ derivT2 (fun x' y' s' ↦ F (p x' y' s')) x y u) =
        fun u ↦ deriv F (p x y u) * derivT2 p x y u := funext fun u ↦
      deriv_comp u ((hF.differentiable (by decide)).differentiableAt)
        ((hp_t.differentiable (by decide)).differentiableAt)
    have h1 := deriv_density1D hF hp_t α (ϕ x y) (ψ x y) t
    change deriv (fun s ↦ (ϕ x y + s * ψ x y) * (deriv F (p x y s) * derivT2 p x y s -
      α * deriv (fun s' ↦ derivT2 p x y s') s) - ψ x y * (F (p x y s) - α * derivT2 p x y s)) t =
      (ϕ x y + t * ψ x y) * (deriv (fun s ↦ derivT2 (fun x' y' s' ↦ F (p x' y' s')) x y s) t -
        α * deriv (fun s ↦ deriv (fun s' ↦ derivT2 p x y s') s) t)
    rw [hcomp]; exact h1
  have hpxt : IsSmoothRT 3 (fun x' t' ↦ p x' y t') :=
    hp.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hpyt : IsSmoothRT 3 (fun y' t' ↦ p x y' t') :=
    hp.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  have hϕx : ContDiff ℝ 2 (fun x' ↦ ϕ x' y) := hϕ.comp (contDiff_id.prodMk contDiff_const)
  have hψx : ContDiff ℝ 2 (fun x' ↦ ψ x' y) := hψ.comp (contDiff_id.prodMk contDiff_const)
  have hϕy : ContDiff ℝ 2 (fun y' ↦ ϕ x y') := hϕ.comp (contDiff_const.prodMk contDiff_id)
  have hψy : ContDiff ℝ 2 (fun y' ↦ ψ x y') := hψ.comp (contDiff_const.prodMk contDiff_id)
  have hTx : derivX2 (westervelt2DFluxX β c ϕ ψ p) x y t =
      -c ^ 2 * ((ϕ x y + t * ψ x y) * derivXX2 p x y t -
          p x y t * (derivRR ϕ x y + t * derivRR ψ x y)) -
        β * ((ϕ x y + t * ψ x y) * derivTXX2 p x y t -
          (derivRR ϕ x y + t * derivRR ψ x y) * derivT2 p x y t) :=
    deriv_flux1D hpxt hϕx hψx β c x t
  have hTy : derivY2 (westervelt2DFluxY β c ϕ ψ p) x y t =
      -c ^ 2 * ((ϕ x y + t * ψ x y) * derivYY2 p x y t -
          p x y t * (derivTT ϕ x y + t * derivTT ψ x y)) -
        β * ((ϕ x y + t * ψ x y) * derivTYY2 p x y t -
          (derivTT ϕ x y + t * derivTT ψ x y) * derivT2 p x y t) :=
    deriv_flux1D hpyt hϕy hψy β c y t
  have hdt_lap : derivT2 (fun x' y' t' ↦ derivXX2 p x' y' t' + derivYY2 p x' y' t') x y t =
      derivTXX2 p x y t + derivTYY2 p x y t := by
    have hxx := ((hpxt.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)).smooth_derivR
      (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t le_rfl x t
    have hyy := ((hpyt.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)).smooth_derivR
      (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t le_rfl y t
    have hd := (hxx.hasDerivAt.add hyy.hasDerivAt).deriv
    change deriv (fun t' ↦ derivXX2 p x y t' + derivYY2 p x y t') t = _ at hd
    rw [derivT2_def, hd]; rfl
  rw [hTt, hTx, hTy, hdt_lap]; ring

/-- On-shell 2D conservation law `(\ref{CL_Westervelt_2D})` under
`(\ref{conditions_Westervelt_2D})`. -/
theorem westervelt2D_conservationLaw (α β c : ℝ) (F : ℝ → ℝ) (ϕ ψ : ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ) (hF : ContDiff ℝ 2 F) (hp : IsSmooth2DT 3 p)
    (hϕ : IsSmoothRT 2 ϕ) (hψ : IsSmoothRT 2 ψ) {x y t : ℝ}
    (hϕ_lap : derivRR ϕ x y + derivTT ϕ x y = 0)
    (hψ_lap : derivRR ψ x y + derivTT ψ x y = 0)
    (hsol : IsWestervelt2DSol α β c F p x y t) :
    IsConservationLaw2DT (westervelt2DDensityT α F ϕ ψ p)
      (westervelt2DFluxX β c ϕ ψ p) (westervelt2DFluxY β c ϕ ψ p) x y t := by
  rw [isConservationLaw2DT_iff,
    westervelt2D_characteristic_identity α β c F ϕ ψ p hF hp hϕ hψ x y t]
  rw [isWestervelt2DSol_iff] at hsol; rw [hϕ_lap, hψ_lap, hsol]; ring

/-! ### Subsection 6.1.2: Three-dimensional Cartesian Westervelt equation -/

/-- Three-dimensional Westervelt equation `(\ref{Westervelt_3D})`. -/
@[expose] noncomputable def IsWestervelt3DSol (α β c : ℝ) (F : ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : Prop :=
  derivTT3 (fun x' y' z' t' ↦ F (p x' y' z' t')) x y z t - α * derivTTT3 p x y z t -
    β * derivT3 (fun x' y' z' t' ↦
      derivXX3 p x' y' z' t' + derivYY3 p x' y' z' t' + derivZZ3 p x' y' z' t') x y z t =
    c ^ 2 * (derivXX3 p x y z t + derivYY3 p x y z t + derivZZ3 p x y z t)

@[simp] theorem isWestervelt3DSol_iff (α β c : ℝ) (F : ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    IsWestervelt3DSol α β c F p x y z t ↔
      derivTT3 (fun x' y' z' t' ↦ F (p x' y' z' t')) x y z t - α * derivTTT3 p x y z t -
        β * derivT3 (fun x' y' z' t' ↦
          derivXX3 p x' y' z' t' + derivYY3 p x' y' z' t' + derivZZ3 p x' y' z' t') x y z t =
        c ^ 2 * (derivXX3 p x y z t + derivYY3 p x y z t + derivZZ3 p x y z t) := Iff.rfl

/-- Conserved density `T^t` in `(\ref{CL_Westervelt_3D-density-flux})`. -/
@[expose] noncomputable def westervelt3DDensityT (α : ℝ) (F : ℝ → ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  (ϕ x y z + t * ψ x y z) *
      (deriv F (p x y z t) * derivT3 p x y z t - α * derivTT3 p x y z t) -
    ψ x y z * (F (p x y z t) - α * derivT3 p x y z t)

@[simp] theorem westervelt3DDensityT_apply (α : ℝ) (F : ℝ → ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    westervelt3DDensityT α F ϕ ψ p x y z t =
      (ϕ x y z + t * ψ x y z) *
          (deriv F (p x y z t) * derivT3 p x y z t - α * derivTT3 p x y z t) -
        ψ x y z * (F (p x y z t) - α * derivT3 p x y z t) := rfl

/-- Conserved `x`-flux `T^x` in `(\ref{CL_Westervelt_3D-density-flux})`. -/
@[expose] noncomputable def westervelt3DFluxX (β c : ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  -c ^ 2 * ((ϕ x y z + t * ψ x y z) * derivX3 p x y z t -
      p x y z t * (derivX2 ϕ x y z + t * derivX2 ψ x y z)) -
    β * ((ϕ x y z + t * ψ x y z) * derivTX3 p x y z t -
      (derivX2 ϕ x y z + t * derivX2 ψ x y z) * derivT3 p x y z t)

@[simp] theorem westervelt3DFluxX_apply (β c : ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    westervelt3DFluxX β c ϕ ψ p x y z t =
      -c ^ 2 * ((ϕ x y z + t * ψ x y z) * derivX3 p x y z t -
          p x y z t * (derivX2 ϕ x y z + t * derivX2 ψ x y z)) -
        β * ((ϕ x y z + t * ψ x y z) * derivTX3 p x y z t -
          (derivX2 ϕ x y z + t * derivX2 ψ x y z) * derivT3 p x y z t) := rfl

/-- Conserved `y`-flux `T^y` in `(\ref{CL_Westervelt_3D-density-flux})`. -/
@[expose] noncomputable def westervelt3DFluxY (β c : ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  -c ^ 2 * ((ϕ x y z + t * ψ x y z) * derivY3 p x y z t -
      p x y z t * (derivY2 ϕ x y z + t * derivY2 ψ x y z)) -
    β * ((ϕ x y z + t * ψ x y z) * derivTY3 p x y z t -
      (derivY2 ϕ x y z + t * derivY2 ψ x y z) * derivT3 p x y z t)

@[simp] theorem westervelt3DFluxY_apply (β c : ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    westervelt3DFluxY β c ϕ ψ p x y z t =
      -c ^ 2 * ((ϕ x y z + t * ψ x y z) * derivY3 p x y z t -
          p x y z t * (derivY2 ϕ x y z + t * derivY2 ψ x y z)) -
        β * ((ϕ x y z + t * ψ x y z) * derivTY3 p x y z t -
          (derivY2 ϕ x y z + t * derivY2 ψ x y z) * derivT3 p x y z t) := rfl

/-- Conserved `z`-flux `T^z` in `(\ref{CL_Westervelt_3D-density-flux})`. -/
@[expose] noncomputable def westervelt3DFluxZ (β c : ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  -c ^ 2 * ((ϕ x y z + t * ψ x y z) * derivZ3 p x y z t -
      p x y z t * (derivT2 ϕ x y z + t * derivT2 ψ x y z)) -
    β * ((ϕ x y z + t * ψ x y z) * derivTZ3 p x y z t -
      (derivT2 ϕ x y z + t * derivT2 ψ x y z) * derivT3 p x y z t)

@[simp] theorem westervelt3DFluxZ_apply (β c : ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    westervelt3DFluxZ β c ϕ ψ p x y z t =
      -c ^ 2 * ((ϕ x y z + t * ψ x y z) * derivZ3 p x y z t -
          p x y z t * (derivT2 ϕ x y z + t * derivT2 ψ x y z)) -
        β * ((ϕ x y z + t * ψ x y z) * derivTZ3 p x y z t -
          (derivT2 ϕ x y z + t * derivT2 ψ x y z) * derivT3 p x y z t) := rfl

/-- Off-shell 3D characteristic divergence identity for `(\ref{Westervelt_3D})`. -/
theorem westervelt3D_characteristic_identity (α β c : ℝ) (F : ℝ → ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (hF : ContDiff ℝ 2 F) (hp : IsSmooth3DT 3 p)
    (hϕ : IsSmooth2DT 2 ϕ) (hψ : IsSmooth2DT 2 ψ) (x y z t : ℝ) :
    derivT3 (westervelt3DDensityT α F ϕ ψ p) x y z t +
      derivX3 (westervelt3DFluxX β c ϕ ψ p) x y z t +
      derivY3 (westervelt3DFluxY β c ϕ ψ p) x y z t +
      derivZ3 (westervelt3DFluxZ β c ϕ ψ p) x y z t =
      (ϕ x y z + t * ψ x y z) *
        (derivTT3 (fun x' y' z' t' ↦ F (p x' y' z' t')) x y z t - α * derivTTT3 p x y z t -
          β * derivT3 (fun x' y' z' t' ↦
            derivXX3 p x' y' z' t' + derivYY3 p x' y' z' t' + derivZZ3 p x' y' z' t') x y z t -
          c ^ 2 * (derivXX3 p x y z t + derivYY3 p x y z t + derivZZ3 p x y z t)) +
      (c ^ 2 * p x y z t + β * derivT3 p x y z t) *
        ((derivXX2 ϕ x y z + derivYY2 ϕ x y z + derivTT2 ϕ x y z) +
          t * (derivXX2 ψ x y z + derivYY2 ψ x y z + derivTT2 ψ x y z)) := by
  have hp_t : ContDiff ℝ 3 (fun t' ↦ p x y z t') :=
    hp.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
  have hTt : derivT3 (westervelt3DDensityT α F ϕ ψ p) x y z t =
      (ϕ x y z + t * ψ x y z) *
        (derivTT3 (fun x' y' z' t' ↦ F (p x' y' z' t')) x y z t - α * derivTTT3 p x y z t) := by
    have hcomp : (fun u ↦ derivT3 (fun x' y' z' s' ↦ F (p x' y' z' s')) x y z u) =
        fun u ↦ deriv F (p x y z u) * derivT3 p x y z u := funext fun u ↦
      deriv_comp u ((hF.differentiable (by decide)).differentiableAt)
        ((hp_t.differentiable (by decide)).differentiableAt)
    have h1 := deriv_density1D hF hp_t α (ϕ x y z) (ψ x y z) t
    change deriv (fun s ↦ (ϕ x y z + s * ψ x y z) * (deriv F (p x y z s) * derivT3 p x y z s -
      α * deriv (fun s' ↦ derivT3 p x y z s') s) - ψ x y z *
        (F (p x y z s) - α * derivT3 p x y z s)) t =
      (ϕ x y z + t * ψ x y z) *
        (deriv (fun s ↦ derivT3 (fun x' y' z' s' ↦ F (p x' y' z' s')) x y z s) t -
          α * deriv (fun s ↦ deriv (fun s' ↦ derivT3 p x y z s') s) t)
    rw [hcomp]; exact h1
  have hpxt : IsSmoothRT 3 (fun x' t' ↦ p x' y z t') :=
    hp.comp (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd)))
  have hpyt : IsSmoothRT 3 (fun y' t' ↦ p x y' z t') :=
    hp.comp (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
  have hpzt : IsSmoothRT 3 (fun z' t' ↦ p x y z' t') :=
    hp.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)))
  have hϕx : ContDiff ℝ 2 (fun x' ↦ ϕ x' y z) :=
    hϕ.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  have hψx : ContDiff ℝ 2 (fun x' ↦ ψ x' y z) :=
    hψ.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  have hϕy : ContDiff ℝ 2 (fun y' ↦ ϕ x y' z) :=
    hϕ.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have hψy : ContDiff ℝ 2 (fun y' ↦ ψ x y' z) :=
    hψ.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have hϕz : ContDiff ℝ 2 (fun z' ↦ ϕ x y z') :=
    hϕ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hψz : ContDiff ℝ 2 (fun z' ↦ ψ x y z') :=
    hψ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hTx : derivX3 (westervelt3DFluxX β c ϕ ψ p) x y z t =
      -c ^ 2 * ((ϕ x y z + t * ψ x y z) * derivXX3 p x y z t -
          p x y z t * (derivXX2 ϕ x y z + t * derivXX2 ψ x y z)) -
        β * ((ϕ x y z + t * ψ x y z) * derivTXX3 p x y z t -
          (derivXX2 ϕ x y z + t * derivXX2 ψ x y z) * derivT3 p x y z t) :=
    deriv_flux1D hpxt hϕx hψx β c x t
  have hTy : derivY3 (westervelt3DFluxY β c ϕ ψ p) x y z t =
      -c ^ 2 * ((ϕ x y z + t * ψ x y z) * derivYY3 p x y z t -
          p x y z t * (derivYY2 ϕ x y z + t * derivYY2 ψ x y z)) -
        β * ((ϕ x y z + t * ψ x y z) * derivTYY3 p x y z t -
          (derivYY2 ϕ x y z + t * derivYY2 ψ x y z) * derivT3 p x y z t) :=
    deriv_flux1D hpyt hϕy hψy β c y t
  have hTz : derivZ3 (westervelt3DFluxZ β c ϕ ψ p) x y z t =
      -c ^ 2 * ((ϕ x y z + t * ψ x y z) * derivZZ3 p x y z t -
          p x y z t * (derivTT2 ϕ x y z + t * derivTT2 ψ x y z)) -
        β * ((ϕ x y z + t * ψ x y z) * derivTZZ3 p x y z t -
          (derivTT2 ϕ x y z + t * derivTT2 ψ x y z) * derivT3 p x y z t) :=
    deriv_flux1D hpzt hϕz hψz β c z t
  have hdt_lap : derivT3 (fun x' y' z' t' ↦
      derivXX3 p x' y' z' t' + derivYY3 p x' y' z' t' + derivZZ3 p x' y' z' t') x y z t =
      derivTXX3 p x y z t + derivTYY3 p x y z t + derivTZZ3 p x y z t := by
    have hxx := ((hpxt.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)).smooth_derivR
      (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t le_rfl x t
    have hyy := ((hpyt.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)).smooth_derivR
      (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t le_rfl y t
    have hzz := ((hpzt.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)).smooth_derivR
      (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t le_rfl z t
    have hd := ((hxx.hasDerivAt.add hyy.hasDerivAt).add hzz.hasDerivAt).deriv
    change deriv (fun t' ↦ derivXX3 p x y z t' + derivYY3 p x y z t' + derivZZ3 p x y z t') t = _
      at hd
    rw [derivT3_def, hd]; rfl
  rw [hTt, hTx, hTy, hTz, hdt_lap]; ring

/-- On-shell 3D conservation law `(\ref{CL_Westervelt_3D-density-flux})` under
`(\ref{conditions_Westervelt_3D})`. -/
theorem westervelt3D_conservationLaw (α β c : ℝ) (F : ℝ → ℝ) (ϕ ψ : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ → ℝ → ℝ) (hF : ContDiff ℝ 2 F) (hp : IsSmooth3DT 3 p)
    (hϕ : IsSmooth2DT 2 ϕ) (hψ : IsSmooth2DT 2 ψ) {x y z t : ℝ}
    (hϕ_lap : derivXX2 ϕ x y z + derivYY2 ϕ x y z + derivTT2 ϕ x y z = 0)
    (hψ_lap : derivXX2 ψ x y z + derivYY2 ψ x y z + derivTT2 ψ x y z = 0)
    (hsol : IsWestervelt3DSol α β c F p x y z t) :
    IsConservationLaw3DT (westervelt3DDensityT α F ϕ ψ p)
      (westervelt3DFluxX β c ϕ ψ p) (westervelt3DFluxY β c ϕ ψ p)
      (westervelt3DFluxZ β c ϕ ψ p) x y z t := by
  rw [isConservationLaw3DT_iff,
    westervelt3D_characteristic_identity α β c F ϕ ψ p hF hp hϕ hψ x y z t]
  rw [isWestervelt3DSol_iff] at hsol; rw [hϕ_lap, hψ_lap, hsol]; ring

/-! ### Subsection 6.2: Planar, cylindrical, and spherical Westervelt equations (Tables 5 & 6) -/

/-- Quadratic radial Westervelt equation `(\ref{Westervelt_spherical-general})`. -/
@[expose] noncomputable def IsRadialWesterveltSol (m α β γ : ℝ) (p : ℝ → ℝ → ℝ)
    (r t : ℝ) : Prop :=
  derivRR p r t + (2 * m / r) * derivR p r t - derivTT p r t +
    γ * derivTT (fun r' t' ↦ p r' t' ^ 2) r t + α * derivTTT p r t +
    β * derivT (fun r' t' ↦ derivRR p r' t' + (2 * m / r') * derivR p r' t') r t = 0

@[simp] theorem isRadialWesterveltSol_iff (m α β γ : ℝ) (p : ℝ → ℝ → ℝ) (r t : ℝ) :
    IsRadialWesterveltSol m α β γ p r t ↔
      derivRR p r t + (2 * m / r) * derivR p r t - derivTT p r t +
        γ * derivTT (fun r' t' ↦ p r' t' ^ 2) r t + α * derivTTT p r t +
        β * derivT (fun r' t' ↦ derivRR p r' t' + (2 * m / r') * derivR p r' t') r t = 0 :=
  Iff.rfl

/-- Generalized radial Westervelt equation `(\ref{Westervelt_spherical-general_F})`. -/
@[expose] noncomputable def IsRadialWesterveltFSol (m α β : ℝ) (F : ℝ → ℝ)
    (p : ℝ → ℝ → ℝ) (r t : ℝ) : Prop :=
  derivRR p r t + (2 * m / r) * derivR p r t +
    derivTT (fun r' t' ↦ F (p r' t')) r t + α * derivTTT p r t +
    β * derivT (fun r' t' ↦ derivRR p r' t' + (2 * m / r') * derivR p r' t') r t = 0

@[simp] theorem isRadialWesterveltFSol_iff (m α β : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ) (r t : ℝ) :
    IsRadialWesterveltFSol m α β F p r t ↔
      derivRR p r t + (2 * m / r) * derivR p r t +
        derivTT (fun r' t' ↦ F (p r' t')) r t + α * derivTTT p r t +
        β * derivT (fun r' t' ↦ derivRR p r' t' + (2 * m / r') * derivR p r' t') r t = 0 :=
  Iff.rfl

/-- Equivalence between `(\ref{Westervelt_spherical-general})` and
`(\ref{Westervelt_spherical-general_F})` for `F(p) = -p + γ p²`. -/
theorem isRadialWesterveltSol_iff_isRadialWesterveltFSol (m α β γ : ℝ)
    {p : ℝ → ℝ → ℝ} (hp : IsSmoothRT 2 p) (r t : ℝ) :
    IsRadialWesterveltSol m α β γ p r t ↔
      IsRadialWesterveltFSol m α β (fun s ↦ -s + γ * s ^ 2) p r t := by
  have h2 := deriv_quad_sub_linear hp (-1) (-γ) r t
  have h2' : derivTT (fun r' s' ↦ -p r' s' + γ * p r' s' ^ 2) r t =
      -derivTT p r t + γ * derivTT (fun r' s' ↦ p r' s' ^ 2) r t := by
    simpa [neg_one_mul, sub_neg_eq_add] using h2
  simp only [isRadialWesterveltSol_iff, isRadialWesterveltFSol_iff, h2']
  constructor <;> intro h <;> linarith

/-- Planar conservation-law form `(\ref{Westervelt_planar})` for `m = 0`. -/
theorem isRadialWesterveltSol_zero_iff_isConservationLawRT (α β γ : ℝ)
    {p : ℝ → ℝ → ℝ} (hp : IsSmoothRT 3 p) (x t : ℝ) :
    IsRadialWesterveltSol 0 α β γ p x t ↔
      IsConservationLawRT (fun x' t' ↦ -derivR p x' t')
        (fun x' t' ↦ derivT (fun r' s' ↦ p r' s' - γ * p r' s' ^ 2 - α * derivT p r' s') x' t' -
          β * derivRR p x' t') x t := by
  have hpt_s := hp.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)
  have h1 : ∀ t', derivT (fun r' s' ↦ p r' s' - γ * p r' s' ^ 2 - α * derivT p r' s') x t' =
      derivT p x t' - γ * derivT (fun r' s' ↦ p r' s' ^ 2) x t' - α * derivTT p x t' :=
    fun t' ↦ by
      have hdp := (hp.differentiableAt_t (by decide) x t').hasDerivAt
      have hdpt := (hpt_s.differentiableAt_t (by decide) x t').hasDerivAt
      have hd : HasDerivAt (fun s' ↦ p x s' - γ * p x s' ^ 2 - α * derivT p x s') _ t' :=
        (hdp.sub ((hdp.pow 2).const_mul γ)).sub (hdpt.const_mul α)
      have hsq : HasDerivAt (fun s' ↦ p x s' ^ 2) _ t' := hdp.pow 2
      rw [derivT_def, hd.deriv, derivT_def, ← hsq.deriv, derivT_def, derivTT_def, derivT_def]
  have hdpt := (hpt_s.differentiableAt_t (by decide) x t).hasDerivAt
  have hdptt := ((hpt_s.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t
    le_rfl x t).hasDerivAt
  have hp_sq : IsSmoothRT 3 (fun r' s' ↦ p r' s' ^ 2) := hp.pow 2
  have hdp2 := ((hp_sq.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 3)).differentiableAt_t
    le_rfl x t).hasDerivAt
  have hrr := (((hp.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)).smooth_derivR
    (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t le_rfl x t).hasDerivAt
  have h2 : derivT (fun x' t' ↦
      derivT (fun r' s' ↦ p r' s' - γ * p r' s' ^ 2 - α * derivT p r' s') x' t' -
        β * derivRR p x' t') x t =
      derivTT p x t - γ * derivTT (fun r' s' ↦ p r' s' ^ 2) x t - α * derivTTT p x t -
        β * derivT (derivRR p) x t := by
    have hd : HasDerivAt (fun t' ↦ derivT p x t' - γ * derivT (fun r' s' ↦ p r' s' ^ 2) x t' -
        α * derivTT p x t' - β * derivRR p x t') _ t :=
      ((hdpt.sub (hdp2.const_mul γ)).sub (hdptt.const_mul α)).sub (hrr.const_mul β)
    rw [derivT_def, show (fun t' ↦
        derivT (fun r' s' ↦ p r' s' - γ * p r' s' ^ 2 - α * derivT p r' s') x t' -
          β * derivRR p x t') =
        fun t' ↦ derivT p x t' - γ * derivT (fun r' s' ↦ p r' s' ^ 2) x t' - α * derivTT p x t' -
          β * derivRR p x t' from by simp_rw [h1], hd.deriv]
    simp only [derivTTT_def, derivTT_def, derivRR_def, derivT_def]
  have hTr : derivR (fun x' t' ↦ -derivR p x' t') x t = -derivRR p x t :=
    ((hp.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_r
      (by decide) x t).hasDerivAt.neg.deriv
  simp only [isRadialWesterveltSol_iff, isConservationLawRT_iff, mul_zero, zero_mul, add_zero,
    zero_div, h2, hTr]
  constructor <;> intro h <;> linarith

private lemma radial_master_cl_static (m α β c₀ : ℝ) (F : ℝ → ℝ) (μ : ℝ → ℝ)
    (p Tr : ℝ → ℝ → ℝ) (hF : ContDiff ℝ 2 F) (hp : IsSmoothRT 3 p)
    {r t : ℝ} (hr : 0 < r) (hμ_diff : DifferentiableAt ℝ μ r)
    (hμ_ode : deriv μ r - (2 * m / r) * μ r = c₀)
    (hTr : ∀ r' > 0, Tr r' t =
      c₀ * p r' t - μ r' * derivR p r' t + β * (c₀ * derivT p r' t - μ r' * derivRT p r' t))
    (hsol : IsRadialWesterveltFSol m α β F p r t) :
    IsConservationLawRT Tr
      (fun r' t' ↦ -μ r' * (deriv F (p r' t') * derivT p r' t' + α * derivTT p r' t')) r t := by
  have hpr_s := hp.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)
  have hpt_s := hp.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)
  have h1 := (hp.differentiableAt_r (by decide) r t).hasDerivAt
  have h2 := (hpr_s.differentiableAt_r (by decide) r t).hasDerivAt
  have h3 := (hpt_s.differentiableAt_r (by decide) r t).hasDerivAt
  have h4 := ((hpt_s.smooth_derivR (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_r
    le_rfl r t).hasDerivAt
  have hTr_eq : derivR Tr r t =
      (c₀ - deriv μ r) * (derivR p r t + β * derivRT p r t) -
        μ r * (derivRR p r t + β * derivR (derivRT p) r t) := by
    have hev : (fun r' ↦ Tr r' t) =ᶠ[𝓝 r] fun r' ↦
        c₀ * p r' t - μ r' * derivR p r' t + β * (c₀ * derivT p r' t - μ r' * derivRT p r' t) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hr) fun r' hr' ↦ hTr r' hr'
    have hd : HasDerivAt (fun r' ↦ c₀ * p r' t - μ r' * derivR p r' t +
        β * (c₀ * derivT p r' t - μ r' * derivRT p r' t)) _ r :=
      ((h1.const_mul c₀).sub (hμ_diff.hasDerivAt.mul h2)).add
        (((h3.const_mul c₀).sub (hμ_diff.hasDerivAt.mul h4)).const_mul β)
    rw [derivR_def, hev.deriv_eq, hd.deriv]
    change c₀ * derivR p r t - (deriv μ r * derivR p r t + μ r * derivRR p r t) +
      β * (c₀ * derivRT p r t - (deriv μ r * derivRT p r t + μ r * derivR (derivRT p) r t)) = _
    ring
  have hdt_p := hp.differentiableAt_t (by decide) r t
  have hdt_pt := (hpt_s.differentiableAt_t (by decide) r t).hasDerivAt
  have hdt_ptt := ((hpt_s.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t
    le_rfl r t).hasDerivAt
  have hF1 : ContDiff ℝ 1 (deriv F) := hF.deriv'
  have hdt_dF := (((hF1.differentiable (by decide)).differentiableAt).hasDerivAt).comp t
    hdt_p.hasDerivAt
  have hTt_eq : derivT
      (fun r' t' ↦ -μ r' * (deriv F (p r' t') * derivT p r' t' + α * derivTT p r' t')) r t =
      -μ r * (derivTT (fun r' t' ↦ F (p r' t')) r t + α * derivTTT p r t) := by
    have hd : HasDerivAt (fun t' ↦ -μ r * (deriv F (p r t') * derivT p r t' + α * derivTT p r t'))
        _ t := ((hdt_dF.mul hdt_pt).add (hdt_ptt.const_mul α)).const_mul (-μ r)
    have hmul : HasDerivAt (fun u ↦ deriv F (p r u) * derivT p r u) _ t := hdt_dF.mul hdt_pt
    have hcomp : (fun u ↦ derivT (fun r' s' ↦ F (p r' s')) r u) =
        fun u ↦ deriv F (p r u) * derivT p r u := funext fun u ↦
      deriv_comp u ((hF.differentiable (by decide)).differentiableAt)
        (hp.differentiableAt_t (by decide) r u)
    have hrhs : derivTT (fun r' t' ↦ F (p r' t')) r t =
        deriv (fun u ↦ deriv F (p r u) * derivT p r u) t := by
      rw [derivTT_def, derivT_def, hcomp]
    have httt : derivTTT p r t = deriv (fun t' ↦ derivT (derivT p) r t') t := by
      rw [derivTTT_def, derivT_def]; simp only [derivTT_def]
    rw [derivT_def, hd.deriv, ← hmul.deriv, hrhs, httt]
  have hcomm_rrt : derivR (derivRT p) r t =
      derivT (fun r' t' ↦ derivRR p r' t' + (2 * m / r') * derivR p r' t') r t -
        (2 * m / r) * derivRT p r t := by
    have hrr := ((hpr_s.smooth_derivR (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t
      le_rfl r t).hasDerivAt
    have hr_t := (hpr_s.differentiableAt_t (by decide) r t).hasDerivAt
    have hd : HasDerivAt (fun t' ↦ derivRR p r t' + (2 * m / r) * derivR p r t') _ t :=
      hrr.add (hr_t.const_mul (2 * m / r))
    have hmix : derivR (derivTR p) r t = derivT (derivRR p) r t :=
      hpr_s.derivRT_eq_derivTR le_rfl r t
    rw [derivT_def, hd.deriv, ← derivRRT_def, hp.derivRRT_eq_derivR_derivTR (by decide) r t, hmix,
      hp.derivRT_eq_derivTR (by decide) r t]
    change derivT (derivRR p) r t =
      (derivT (derivRR p) r t + (2 * m / r) * derivTR p r t) - (2 * m / r) * derivTR p r t
    ring
  rw [isConservationLawRT_iff, hTr_eq, hTt_eq, hcomm_rrt,
    show c₀ - deriv μ r = -(2 * m / r) * μ r by linarith]
  rw [isRadialWesterveltFSol_iff] at hsol
  calc
    -(2 * m / r) * μ r * (derivR p r t + β * derivRT p r t) -
        μ r * (derivRR p r t +
          β * (derivT (fun r' t' ↦ derivRR p r' t' + (2 * m / r') * derivR p r' t') r t -
            (2 * m / r) * derivRT p r t)) +
        -μ r * (derivTT (fun r' t' ↦ F (p r' t')) r t + α * derivTTT p r t) =
      -μ r * (derivRR p r t + (2 * m / r) * derivR p r t +
        derivTT (fun r' t' ↦ F (p r' t')) r t + α * derivTTT p r t +
        β * derivT (fun r' t' ↦ derivRR p r' t' + (2 * m / r') * derivR p r' t') r t) := by ring
    _ = 0 := by rw [hsol, mul_zero]

private lemma radial_master_cl_linear_t (m α β c₀ : ℝ) (F : ℝ → ℝ) (μ : ℝ → ℝ)
    (p Tr : ℝ → ℝ → ℝ) (hF : ContDiff ℝ 2 F) (hp : IsSmoothRT 3 p)
    {r t : ℝ} (hr : 0 < r) (hμ_diff : DifferentiableAt ℝ μ r)
    (hμ_ode : deriv μ r - (2 * m / r) * μ r = c₀)
    (hTr : ∀ r' > 0, Tr r' t = t *
      (c₀ * p r' t - μ r' * derivR p r' t + β * (c₀ * derivT p r' t - μ r' * derivRT p r' t)))
    (hsol : IsRadialWesterveltFSol m α β F p r t) :
    IsConservationLawRT Tr
      (fun r' t' ↦ -μ r' *
        (t' * (deriv F (p r' t') * derivT p r' t' + α * derivTT p r' t') -
          F (p r' t') - α * derivT p r' t')) r t := by
  let Tr₀ : ℝ → ℝ → ℝ := fun r' t' ↦
    c₀ * p r' t' - μ r' * derivR p r' t' + β * (c₀ * derivT p r' t' - μ r' * derivRT p r' t')
  have hcl₀ := radial_master_cl_static m α β c₀ F μ p Tr₀ hF hp hr hμ_diff hμ_ode
    (fun _ _ ↦ rfl) hsol
  rw [isConservationLawRT_iff] at hcl₀ ⊢
  have hev : (fun r' ↦ Tr r' t) =ᶠ[𝓝 r] fun r' ↦ t * Tr₀ r' t :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr) fun r' hr' ↦ hTr r' hr'
  have hTr_eq : derivR Tr r t = t * derivR Tr₀ r t := by
    rw [derivR_def, hev.deriv_eq, deriv_const_mul_field, derivR_def]
  have hpt_s := hp.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)
  have hdt_p := hp.differentiableAt_t (by decide) r t
  have hdt_pt := (hpt_s.differentiableAt_t (by decide) r t).hasDerivAt
  have hdt_ptt := ((hpt_s.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t
    le_rfl r t).hasDerivAt
  have hF1 : ContDiff ℝ 1 (deriv F) := hF.deriv'
  have hdt_dF := (((hF1.differentiable (by decide)).differentiableAt).hasDerivAt).comp t
    hdt_p.hasDerivAt
  have hdt_F := (((hF.differentiable (by decide)).differentiableAt).hasDerivAt).comp t
    hdt_p.hasDerivAt
  have hdt_inner := (hdt_dF.mul hdt_pt).add (hdt_ptt.const_mul α)
  have hd1 : HasDerivAt (fun t' ↦ -μ r *
      (t' * (deriv F (p r t') * derivT p r t' + α * derivTT p r t') -
        F (p r t') - α * derivT p r t')) _ t :=
    ((((hasDerivAt_id t).mul hdt_inner).sub hdt_F).sub (hdt_pt.const_mul α)).const_mul (-μ r)
  have hd2 : HasDerivAt (fun t' ↦ -μ r * (deriv F (p r t') * derivT p r t' + α * derivTT p r t'))
      _ t := hdt_inner.const_mul (-μ r)
  have hTt_eq : derivT
      (fun r' t' ↦ -μ r' *
        (t' * (deriv F (p r' t') * derivT p r' t' + α * derivTT p r' t') -
          F (p r' t') - α * derivT p r' t')) r t =
      t * derivT (fun r' t' ↦
        -μ r' * (deriv F (p r' t') * derivT p r' t' + α * derivTT p r' t')) r t := by
    have h2' : derivT (fun r' t' ↦
        -μ r' * (deriv F (p r' t') * derivT p r' t' + α * derivTT p r' t')) r t =
        -μ r * (deriv (deriv F) (p r t) * deriv (fun t' ↦ p r t') t * derivT p r t +
          (deriv F ∘ fun t' ↦ p r t') t * deriv (fun t' ↦ derivT p r t') t +
          α * deriv (fun t' ↦ derivT (derivT p) r t') t) := by
      rw [derivT_def, hd2.deriv]
    rw [derivT_def, hd1.deriv, h2']
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, id_eq, derivT_def]
    ring
  rw [hTr_eq, hTt_eq]
  calc
    t * derivR Tr₀ r t + t * derivT (fun r' t' ↦
        -μ r' * (deriv F (p r' t') * derivT p r' t' + α * derivTT p r' t')) r t =
      t * (derivR Tr₀ r t + derivT (fun r' t' ↦
        -μ r' * (deriv F (p r' t') * derivT p r' t' + α * derivTT p r' t')) r t) := by ring
    _ = 0 := by rw [hcl₀, mul_zero]

private lemma isConservationLawRT_congr {Tr₁ Tr₂ Tt₁ Tt₂ : ℝ → ℝ → ℝ} {r t : ℝ}
    (h : IsConservationLawRT Tr₁ Tt₁ r t) (h1 : ∀ r' t', Tr₁ r' t' = Tr₂ r' t')
    (h2 : ∀ r' t', Tt₁ r' t' = Tt₂ r' t') : IsConservationLawRT Tr₂ Tt₂ r t := by
  rwa [show Tr₁ = Tr₂ from funext fun r' ↦ funext (h1 r'),
    show Tt₁ = Tt₂ from funext fun r' ↦ funext (h2 r')] at h

/-! #### Table 6: arbitrary nonlinearity `F(p)` -/

/-- Table 6, row 1 (arbitrary `m`, `Λ = r^{2m}`). -/
theorem westerveltRadialF_cl_arbitrary_pow (m α β : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 F) (hp : IsSmoothRT 3 p) {r t : ℝ} (hr : 0 < r)
    (hsol : IsRadialWesterveltFSol m α β F p r t) :
    IsConservationLawRT (fun r' t' ↦ -r' ^ (2 * m) * (derivR p r' t' + β * derivRT p r' t'))
      (fun r' t' ↦ -r' ^ (2 * m) * (deriv F (p r' t') * derivT p r' t' + α * derivTT p r' t'))
      r t := by
  refine radial_master_cl_static m α β 0 F (fun r' ↦ r' ^ (2 * m)) p _ hF hp hr
    (Real.differentiableAt_rpow_const_of_ne (2 * m) hr.ne') ?_ (fun _ _ ↦ by ring) hsol
  have hrpow : r ^ (2 * m) = r ^ (2 * m - 1) * r := by
    simpa [sub_add_cancel] using Real.rpow_add_one hr.ne' (2 * m - 1)
  rw [(Real.hasDerivAt_rpow_const (Or.inl hr.ne')).deriv, hrpow]; field_simp [hr.ne']; ring

/-- Table 6, row 2 (arbitrary `m`, `Λ = r`). -/
theorem westerveltRadialF_cl_arbitrary_r (m α β : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 F) (hp : IsSmoothRT 3 p) {r t : ℝ} (hr : 0 < r)
    (hsol : IsRadialWesterveltFSol m α β F p r t) :
    IsConservationLawRT
      (fun r' t' ↦ (1 - 2 * m) * p r' t' - r' * derivR p r' t' +
        β * ((1 - 2 * m) * derivT p r' t' - r' * derivTR p r' t'))
      (fun r' t' ↦ -r' * (deriv F (p r' t') * derivT p r' t' + α * derivTT p r' t')) r t :=
  radial_master_cl_static m α β (1 - 2 * m) F id p _ hF hp hr differentiableAt_id
    (by simp only [deriv_id', id_eq]; field_simp [hr.ne'])
    (fun r' _ ↦ by rw [hp.derivRT_eq_derivTR (by decide) r' t]; rfl) hsol

/-- Table 6, row 3 (arbitrary `m`, `Λ = r^{2m} t`). -/
theorem westerveltRadialF_cl_arbitrary_pow_t (m α β : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 F) (hp : IsSmoothRT 3 p) {r t : ℝ} (hr : 0 < r)
    (hsol : IsRadialWesterveltFSol m α β F p r t) :
    IsConservationLawRT (fun r' t' ↦ -t' * r' ^ (2 * m) * (derivR p r' t' + β * derivRT p r' t'))
      (fun r' t' ↦ -r' ^ (2 * m) * (t' * (deriv F (p r' t') * derivT p r' t' +
        α * derivTT p r' t') - F (p r' t') - α * derivT p r' t')) r t := by
  refine radial_master_cl_linear_t m α β 0 F (fun r' ↦ r' ^ (2 * m)) p _ hF hp hr
    (Real.differentiableAt_rpow_const_of_ne (2 * m) hr.ne') ?_ (fun _ _ ↦ by ring) hsol
  have hrpow : r ^ (2 * m) = r ^ (2 * m - 1) * r := by
    simpa [sub_add_cancel] using Real.rpow_add_one hr.ne' (2 * m - 1)
  rw [(Real.hasDerivAt_rpow_const (Or.inl hr.ne')).deriv, hrpow]; field_simp [hr.ne']; ring

/-- Table 6, row 4 (arbitrary `m`, `Λ = r t`). -/
theorem westerveltRadialF_cl_arbitrary_rt (m α β : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 F) (hp : IsSmoothRT 3 p) {r t : ℝ} (hr : 0 < r)
    (hsol : IsRadialWesterveltFSol m α β F p r t) :
    IsConservationLawRT
      (fun r' t' ↦ t' * ((1 - 2 * m) * p r' t' - r' * derivR p r' t') +
        β * t' * ((1 - 2 * m) * derivT p r' t' - r' * derivRT p r' t'))
      (fun r' t' ↦ -r' * (t' * (deriv F (p r' t') * derivT p r' t' + α * derivTT p r' t') -
        F (p r' t') - α * derivT p r' t')) r t :=
  radial_master_cl_linear_t m α β (1 - 2 * m) F id p _ hF hp hr differentiableAt_id
    (by simp only [deriv_id', id_eq]; field_simp [hr.ne']) (fun _ _ ↦ by dsimp; ring) hsol

/-- Table 6, row 5 (spherical `m = 1`, `Λ = r²`). -/
theorem westerveltRadialF_cl_spherical_r2 (α β : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 F) (hp : IsSmoothRT 3 p) {r t : ℝ} (hr : 0 < r)
    (hsol : IsRadialWesterveltFSol 1 α β F p r t) :
    IsConservationLawRT (fun r' t' ↦ -r' ^ 2 * (derivR p r' t' + β * derivRT p r' t'))
      (fun r' t' ↦ -r' ^ 2 * (deriv F (p r' t') * derivT p r' t' + α * derivTT p r' t')) r t := by
  simpa [show (2 : ℝ) * 1 = (2 : ℕ) by norm_num] using
    westerveltRadialF_cl_arbitrary_pow 1 α β F p hF hp hr hsol

/-- Table 6, row 6 (spherical `m = 1`, `Λ = r`). -/
theorem westerveltRadialF_cl_spherical_r (α β : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 F) (hp : IsSmoothRT 3 p) {r t : ℝ} (hr : 0 < r)
    (hsol : IsRadialWesterveltFSol 1 α β F p r t) :
    IsConservationLawRT
      (fun r' t' ↦ -(p r' t' + r' * derivR p r' t') - β * (derivT p r' t' + r' * derivRT p r' t'))
      (fun r' t' ↦ -r' * (deriv F (p r' t') * derivT p r' t' + α * derivTT p r' t')) r t :=
  isConservationLawRT_congr (westerveltRadialF_cl_arbitrary_r 1 α β F p hF hp hr hsol)
    (fun r' t' ↦ by rw [hp.derivRT_eq_derivTR (by decide) r' t']; ring) (fun _ _ ↦ rfl)

/-- Table 6, row 7 (spherical `m = 1`, `Λ = r² t`). -/
theorem westerveltRadialF_cl_spherical_r2t (α β : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 F) (hp : IsSmoothRT 3 p) {r t : ℝ} (hr : 0 < r)
    (hsol : IsRadialWesterveltFSol 1 α β F p r t) :
    IsConservationLawRT (fun r' t' ↦ -r' ^ 2 * t' * (derivR p r' t' + β * derivTR p r' t'))
      (fun r' t' ↦ -r' ^ 2 * (t' * (deriv F (p r' t') * derivT p r' t' +
        α * derivTT p r' t') - F (p r' t') - α * derivT p r' t')) r t :=
  isConservationLawRT_congr (westerveltRadialF_cl_arbitrary_pow_t 1 α β F p hF hp hr hsol)
    (fun r' t' ↦ by
      rw [show (2 : ℝ) * 1 = (2 : ℕ) by norm_num, Real.rpow_natCast,
        hp.derivRT_eq_derivTR (by decide) r' t']; ring)
    (fun r' _ ↦ by rw [show (2 : ℝ) * 1 = (2 : ℕ) by norm_num, Real.rpow_natCast])

/-- Table 6, row 8 (spherical `m = 1`, `Λ = r t`). -/
theorem westerveltRadialF_cl_spherical_rt (α β : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 F) (hp : IsSmoothRT 3 p) {r t : ℝ} (hr : 0 < r)
    (hsol : IsRadialWesterveltFSol 1 α β F p r t) :
    IsConservationLawRT
      (fun r' t' ↦ -t' * (p r' t' + r' * derivR p r' t') -
        β * t' * (derivT p r' t' + r' * derivRT p r' t'))
      (fun r' t' ↦ -r' * (t' * (deriv F (p r' t') * derivT p r' t' + α * derivTT p r' t') -
        F (p r' t') - α * derivT p r' t')) r t :=
  isConservationLawRT_congr (westerveltRadialF_cl_arbitrary_rt 1 α β F p hF hp hr hsol)
    (fun _ _ ↦ by ring) (fun _ _ ↦ rfl)

/-- Table 6, row 9 (cylindrical `m = 1/2`, `Λ = r`). -/
theorem westerveltRadialF_cl_cylindrical_r (α β : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 F) (hp : IsSmoothRT 3 p) {r t : ℝ} (hr : 0 < r)
    (hsol : IsRadialWesterveltFSol (1 / 2) α β F p r t) :
    IsConservationLawRT (fun r' t' ↦ -r' * (derivR p r' t' + β * derivRT p r' t'))
      (fun r' t' ↦ -r' * (deriv F (p r' t') * derivT p r' t' + α * derivTT p r' t')) r t :=
  isConservationLawRT_congr (westerveltRadialF_cl_arbitrary_r (1 / 2) α β F p hF hp hr hsol)
    (fun r' t' ↦ by rw [hp.derivRT_eq_derivTR (by decide) r' t']; ring) (fun _ _ ↦ rfl)

/-- Table 6, row 10 (cylindrical `m = 1/2`, `Λ = r t`). -/
theorem westerveltRadialF_cl_cylindrical_rt (α β : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 F) (hp : IsSmoothRT 3 p) {r t : ℝ} (hr : 0 < r)
    (hsol : IsRadialWesterveltFSol (1 / 2) α β F p r t) :
    IsConservationLawRT (fun r' t' ↦ -r' * t' * (derivR p r' t' + β * derivRT p r' t'))
      (fun r' t' ↦ -r' * (t' * (deriv F (p r' t') * derivT p r' t' + α * derivTT p r' t') -
        F (p r' t') - α * derivT p r' t')) r t :=
  isConservationLawRT_congr (westerveltRadialF_cl_arbitrary_rt (1 / 2) α β F p hF hp hr hsol)
    (fun _ _ ↦ by ring) (fun _ _ ↦ rfl)

/-- Table 6, row 11 (cylindrical `m = 1/2`, `Λ = r ln r`). -/
theorem westerveltRadialF_cl_cylindrical_rlog (α β : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 F) (hp : IsSmoothRT 3 p) {r t : ℝ} (hr : 0 < r)
    (hsol : IsRadialWesterveltFSol (1 / 2) α β F p r t) :
    IsConservationLawRT
      (fun r' t' ↦ p r' t' - r' * derivR p r' t' * Real.log r' +
        β * (derivT p r' t' - r' * Real.log r' * derivTR p r' t'))
      (fun r' t' ↦ -r' * Real.log r' *
        (deriv F (p r' t') * derivT p r' t' + α * derivTT p r' t')) r t := by
  have hd := ((hasDerivAt_id r).mul (Real.hasDerivAt_log hr.ne')).deriv
  change deriv (fun r' ↦ r' * Real.log r') r = _ at hd
  simpa only [neg_mul] using radial_master_cl_static (1 / 2) α β 1 F (fun r' ↦ r' * Real.log r') p
    _ hF hp hr (differentiableAt_id.mul (Real.differentiableAt_log hr.ne'))
    (by rw [hd]; simp only [id_eq]; field_simp [hr.ne']; ring)
    (fun r' _ ↦ by rw [hp.derivRT_eq_derivTR (by decide) r' t]; ring) hsol

/-- Table 6, row 12 (cylindrical `m = 1/2`, `Λ = r t ln r`). -/
theorem westerveltRadialF_cl_cylindrical_rtlog (α β : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 F) (hp : IsSmoothRT 3 p) {r t : ℝ} (hr : 0 < r)
    (hsol : IsRadialWesterveltFSol (1 / 2) α β F p r t) :
    IsConservationLawRT
      (fun r' t' ↦ t' * (p r' t' - r' * derivR p r' t' * Real.log r' +
        β * (derivT p r' t' - r' * Real.log r' * derivTR p r' t')))
      (fun r' t' ↦ -r' * Real.log r' * (t' * (deriv F (p r' t') * derivT p r' t' +
        α * derivTT p r' t') - F (p r' t') - α * derivT p r' t')) r t := by
  have hd := ((hasDerivAt_id r).mul (Real.hasDerivAt_log hr.ne')).deriv
  change deriv (fun r' ↦ r' * Real.log r') r = _ at hd
  simpa only [neg_mul] using
    radial_master_cl_linear_t (1 / 2) α β 1 F (fun r' ↦ r' * Real.log r') p
      _ hF hp hr (differentiableAt_id.mul (Real.differentiableAt_log hr.ne'))
    (by rw [hd]; simp only [id_eq]; field_simp [hr.ne']; ring)
    (fun r' _ ↦ by rw [hp.derivRT_eq_derivTR (by decide) r' t]; ring) hsol

/-! #### Table 5: quadratic `F(p) = -p + γ p²` -/

private lemma contDiff_quad_westervelt (γ : ℝ) : ContDiff ℝ 2 (fun s : ℝ ↦ -s + γ * s ^ 2) :=
  contDiff_id.neg.add (contDiff_const.mul (contDiff_id.pow 2))

private lemma deriv_quad_westervelt (γ s : ℝ) :
    deriv (fun u : ℝ ↦ -u + γ * u ^ 2) s = -(1 - 2 * γ * s) := by
  have hd := ((hasDerivAt_id s).neg.add (((hasDerivAt_id s).pow 2).const_mul γ)).deriv
  change deriv (fun u : ℝ ↦ -u + γ * u ^ 2) s = _ at hd
  norm_num at hd; linarith

private lemma radial_quad_of_F {m α β γ : ℝ} {p : ℝ → ℝ → ℝ}
    {Tr₁ Tr₂ Tt₁ Tt₂ : ℝ → ℝ → ℝ} (hp : IsSmoothRT 3 p) {r t : ℝ}
    (hF : IsRadialWesterveltFSol m α β (fun s ↦ -s + γ * s ^ 2) p r t →
      IsConservationLawRT Tr₁ Tt₁ r t) (hsol : IsRadialWesterveltSol m α β γ p r t)
    (hTr : ∀ r' t', Tr₁ r' t' = Tr₂ r' t') (hTt : ∀ r' t', Tt₁ r' t' = Tt₂ r' t') :
    IsConservationLawRT Tr₂ Tt₂ r t :=
  isConservationLawRT_congr (hF ((isRadialWesterveltSol_iff_isRadialWesterveltFSol m α β γ
    (hp.of_le (by decide)) r t).mp hsol)) hTr hTt

/-- Table 5, row 1 (arbitrary `m`, `Λ = r^{2m}`). -/
theorem westerveltRadial_cl_arbitrary_pow (m α β γ : ℝ) (p : ℝ → ℝ → ℝ) (hp : IsSmoothRT 3 p)
    {r t : ℝ} (hr : 0 < r) (hsol : IsRadialWesterveltSol m α β γ p r t) :
    IsConservationLawRT (fun r' t' ↦ -r' ^ (2 * m) * (derivR p r' t' + β * derivRT p r' t'))
      (fun r' t' ↦ r' ^ (2 * m) * ((1 - 2 * γ * p r' t') * derivT p r' t' - α * derivTT p r' t'))
      r t :=
  radial_quad_of_F hp
    (westerveltRadialF_cl_arbitrary_pow m α β _ p (contDiff_quad_westervelt γ) hp hr)
    hsol (fun _ _ ↦ rfl) fun r' t' ↦ by simp only [deriv_quad_westervelt]; ring

/-- Table 5, row 2 (arbitrary `m`, `Λ = r`). -/
theorem westerveltRadial_cl_arbitrary_r (m α β γ : ℝ) (p : ℝ → ℝ → ℝ) (hp : IsSmoothRT 3 p)
    {r t : ℝ} (hr : 0 < r) (hsol : IsRadialWesterveltSol m α β γ p r t) :
    IsConservationLawRT
      (fun r' t' ↦ (1 - 2 * m) * p r' t' - r' * derivR p r' t' +
        β * ((1 - 2 * m) * derivT p r' t' - r' * derivTR p r' t'))
      (fun r' t' ↦ r' * ((1 - 2 * γ * p r' t') * derivT p r' t' - α * derivTT p r' t')) r t :=
  radial_quad_of_F hp
    (westerveltRadialF_cl_arbitrary_r m α β _ p (contDiff_quad_westervelt γ) hp hr)
    hsol (fun _ _ ↦ rfl) fun r' t' ↦ by simp only [deriv_quad_westervelt]; ring

/-- Table 5, row 3 (arbitrary `m`, `Λ = r^{2m} t`). -/
theorem westerveltRadial_cl_arbitrary_pow_t (m α β γ : ℝ) (p : ℝ → ℝ → ℝ) (hp : IsSmoothRT 3 p)
    {r t : ℝ} (hr : 0 < r) (hsol : IsRadialWesterveltSol m α β γ p r t) :
    IsConservationLawRT (fun r' t' ↦ -t' * r' ^ (2 * m) * (derivR p r' t' + β * derivRT p r' t'))
      (fun r' t' ↦ r' ^ (2 * m) * (t' * ((1 - 2 * γ * p r' t') * derivT p r' t' -
        α * derivTT p r' t') - (1 - γ * p r' t') * p r' t' + α * derivT p r' t')) r t :=
  radial_quad_of_F hp
    (westerveltRadialF_cl_arbitrary_pow_t m α β _ p (contDiff_quad_westervelt γ) hp hr)
    hsol (fun _ _ ↦ rfl) fun r' t' ↦ by simp only [deriv_quad_westervelt]; ring

/-- Table 5, row 4 (arbitrary `m`, `Λ = r t`). -/
theorem westerveltRadial_cl_arbitrary_rt (m α β γ : ℝ) (p : ℝ → ℝ → ℝ) (hp : IsSmoothRT 3 p)
    {r t : ℝ} (hr : 0 < r) (hsol : IsRadialWesterveltSol m α β γ p r t) :
    IsConservationLawRT
      (fun r' t' ↦ t' * ((1 - 2 * m) * p r' t' - r' * derivR p r' t') +
        β * t' * ((1 - 2 * m) * derivT p r' t' - r' * derivRT p r' t'))
      (fun r' t' ↦ r' * (t' * ((1 - 2 * γ * p r' t') * derivT p r' t' - α * derivTT p r' t') -
        (1 - γ * p r' t') * p r' t' + α * derivT p r' t')) r t :=
  radial_quad_of_F hp
    (westerveltRadialF_cl_arbitrary_rt m α β _ p (contDiff_quad_westervelt γ) hp hr)
    hsol (fun _ _ ↦ rfl) fun r' t' ↦ by simp only [deriv_quad_westervelt]; ring

/-- Table 5, row 5 (spherical `m = 1`, `Λ = r²`). -/
theorem westerveltRadial_cl_spherical_r2 (α β γ : ℝ) (p : ℝ → ℝ → ℝ) (hp : IsSmoothRT 3 p)
    {r t : ℝ} (hr : 0 < r) (hsol : IsRadialWesterveltSol 1 α β γ p r t) :
    IsConservationLawRT (fun r' t' ↦ -r' ^ 2 * (derivR p r' t' + β * derivRT p r' t'))
      (fun r' t' ↦ r' ^ 2 * ((1 - 2 * γ * p r' t') * derivT p r' t' - α * derivTT p r' t'))
      r t :=
  radial_quad_of_F hp
    (westerveltRadialF_cl_spherical_r2 α β _ p (contDiff_quad_westervelt γ) hp hr)
    hsol (fun _ _ ↦ rfl) fun r' t' ↦ by simp only [deriv_quad_westervelt]; ring

/-- Table 5, row 6 (spherical `m = 1`, `Λ = r`). -/
theorem westerveltRadial_cl_spherical_r (α β γ : ℝ) (p : ℝ → ℝ → ℝ) (hp : IsSmoothRT 3 p)
    {r t : ℝ} (hr : 0 < r) (hsol : IsRadialWesterveltSol 1 α β γ p r t) :
    IsConservationLawRT
      (fun r' t' ↦ -(p r' t' + r' * derivR p r' t') - β * (derivT p r' t' + r' * derivRT p r' t'))
      (fun r' t' ↦ r' * ((1 - 2 * γ * p r' t') * derivT p r' t' - α * derivTT p r' t')) r t :=
  radial_quad_of_F hp
    (westerveltRadialF_cl_spherical_r α β _ p (contDiff_quad_westervelt γ) hp hr)
    hsol (fun _ _ ↦ rfl) fun r' t' ↦ by simp only [deriv_quad_westervelt]; ring

/-- Table 5, row 7 (spherical `m = 1`, `Λ = r² t`). -/
theorem westerveltRadial_cl_spherical_r2t (α β γ : ℝ) (p : ℝ → ℝ → ℝ) (hp : IsSmoothRT 3 p)
    {r t : ℝ} (hr : 0 < r) (hsol : IsRadialWesterveltSol 1 α β γ p r t) :
    IsConservationLawRT (fun r' t' ↦ -r' ^ 2 * t' * (derivR p r' t' + β * derivTR p r' t'))
      (fun r' t' ↦ r' ^ 2 * (t' * ((1 - 2 * γ * p r' t') * derivT p r' t' -
        α * derivTT p r' t') - (1 - γ * p r' t') * p r' t' + α * derivT p r' t')) r t :=
  radial_quad_of_F hp
    (westerveltRadialF_cl_spherical_r2t α β _ p (contDiff_quad_westervelt γ) hp hr)
    hsol (fun _ _ ↦ rfl) fun r' t' ↦ by simp only [deriv_quad_westervelt]; ring

/-- Table 5, row 8 (spherical `m = 1`, `Λ = r t`). -/
theorem westerveltRadial_cl_spherical_rt (α β γ : ℝ) (p : ℝ → ℝ → ℝ) (hp : IsSmoothRT 3 p)
    {r t : ℝ} (hr : 0 < r) (hsol : IsRadialWesterveltSol 1 α β γ p r t) :
    IsConservationLawRT
      (fun r' t' ↦ -t' * (p r' t' + r' * derivR p r' t') -
        β * t' * (derivT p r' t' + r' * derivRT p r' t'))
      (fun r' t' ↦ r' * (t' * ((1 - 2 * γ * p r' t') * derivT p r' t' - α * derivTT p r' t') -
        (1 - γ * p r' t') * p r' t' + α * derivT p r' t')) r t :=
  radial_quad_of_F hp
    (westerveltRadialF_cl_spherical_rt α β _ p (contDiff_quad_westervelt γ) hp hr)
    hsol (fun _ _ ↦ rfl) fun r' t' ↦ by simp only [deriv_quad_westervelt]; ring

/-- Table 5, row 9 (cylindrical `m = 1/2`, `Λ = r`). -/
theorem westerveltRadial_cl_cylindrical_r (α β γ : ℝ) (p : ℝ → ℝ → ℝ) (hp : IsSmoothRT 3 p)
    {r t : ℝ} (hr : 0 < r) (hsol : IsRadialWesterveltSol (1 / 2) α β γ p r t) :
    IsConservationLawRT (fun r' t' ↦ -r' * (derivR p r' t' + β * derivRT p r' t'))
      (fun r' t' ↦ r' * ((1 - 2 * γ * p r' t') * derivT p r' t' - α * derivTT p r' t')) r t :=
  radial_quad_of_F hp
    (westerveltRadialF_cl_cylindrical_r α β _ p (contDiff_quad_westervelt γ) hp hr)
    hsol (fun _ _ ↦ rfl) fun r' t' ↦ by simp only [deriv_quad_westervelt]; ring

/-- Table 5, row 10 (cylindrical `m = 1/2`, `Λ = r t`). -/
theorem westerveltRadial_cl_cylindrical_rt (α β γ : ℝ) (p : ℝ → ℝ → ℝ) (hp : IsSmoothRT 3 p)
    {r t : ℝ} (hr : 0 < r) (hsol : IsRadialWesterveltSol (1 / 2) α β γ p r t) :
    IsConservationLawRT (fun r' t' ↦ -r' * t' * (derivR p r' t' + β * derivRT p r' t'))
      (fun r' t' ↦ r' * (t' * ((1 - 2 * γ * p r' t') * derivT p r' t' - α * derivTT p r' t') -
        (1 - γ * p r' t') * p r' t' + α * derivT p r' t')) r t :=
  radial_quad_of_F hp
    (westerveltRadialF_cl_cylindrical_rt α β _ p (contDiff_quad_westervelt γ) hp hr)
    hsol (fun _ _ ↦ rfl) fun r' t' ↦ by simp only [deriv_quad_westervelt]; ring

/-- Table 5, row 11 (cylindrical `m = 1/2`, `Λ = r ln r`). -/
theorem westerveltRadial_cl_cylindrical_rlog (α β γ : ℝ) (p : ℝ → ℝ → ℝ) (hp : IsSmoothRT 3 p)
    {r t : ℝ} (hr : 0 < r) (hsol : IsRadialWesterveltSol (1 / 2) α β γ p r t) :
    IsConservationLawRT
      (fun r' t' ↦ p r' t' - r' * derivR p r' t' * Real.log r' +
        β * (derivT p r' t' - r' * Real.log r' * derivTR p r' t'))
      (fun r' t' ↦ r' * Real.log r' *
        ((1 - 2 * γ * p r' t') * derivT p r' t' - α * derivTT p r' t')) r t :=
  radial_quad_of_F hp
    (westerveltRadialF_cl_cylindrical_rlog α β _ p (contDiff_quad_westervelt γ) hp hr)
    hsol (fun _ _ ↦ rfl) fun r' t' ↦ by simp only [deriv_quad_westervelt]; ring

/-- Table 5, row 12 (cylindrical `m = 1/2`, `Λ = r t ln r`). -/
theorem westerveltRadial_cl_cylindrical_rtlog (α β γ : ℝ) (p : ℝ → ℝ → ℝ) (hp : IsSmoothRT 3 p)
    {r t : ℝ} (hr : 0 < r) (hsol : IsRadialWesterveltSol (1 / 2) α β γ p r t) :
    IsConservationLawRT
      (fun r' t' ↦ t' * (p r' t' - r' * derivR p r' t' * Real.log r') +
        β * t' * (derivT p r' t' - r' * Real.log r' * derivTR p r' t'))
      (fun r' t' ↦ r' * Real.log r' * (t' * ((1 - 2 * γ * p r' t') * derivT p r' t' -
        α * derivTT p r' t') - (1 - γ * p r' t') * p r' t' + α * derivT p r' t')) r t :=
  radial_quad_of_F hp
    (westerveltRadialF_cl_cylindrical_rtlog α β _ p (contDiff_quad_westervelt γ) hp hr)
    hsol (fun _ _ ↦ by ring) fun r' t' ↦ by simp only [deriv_quad_westervelt]; ring

end

end Papers.arxiv_2512_13062
