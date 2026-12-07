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

public import Papers.arxiv_2512_13062.Westervelt
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Multiplier Classification and Infinite Conservation-Law Families for Westervelt Equations

Formalizes the remaining structural results from Section 6 of Hereman and Naz (`arXiv:2512.13062`):
1. The overdetermined multiplier determining systems `(\ref{system_multipliers_Westervelt_2D})`
   and `(\ref{system_multipliers_Westervelt_3D})`, together with converse uniqueness theorems
   showing every `C²` solution has the form `ϕ + t ψ` for harmonic `ϕ, ψ`.
2. The 1D finite-dimensionality vs `n ≥ 2` infinite-dimensionality dichotomy (`lines 2020–2033`):
   `1D` harmonic multipliers span at most `{1, x, t, t x}`, whereas `2D`, `3D`, and `nD` (`n ≥ 2`)
   admit infinite linearly independent families of conserved densities via harmonic polynomials
   `Re((x + i y)^k)`.
3. Joint non-vacuity witnesses for genuine nonlinear (`F'' ≠ 0`) 2D acoustic
   `(\ref{westervelt-2D-general})`, 2D/3D/`nD` extended `(\ref{Westervelt_2D})`–
   `(\ref{Westervelt_nD})`, and radial `(m = 0, 1/2, 1)` `(\ref{Westervelt_spherical-general})`–
   `(\ref{Westervelt_spherical-general_F})` Westervelt equations.

## Main declarations

* `Papers.arxiv_2512_13062.IsWestervelt2DMultiplierSystem`,
  `Papers.arxiv_2512_13062.isWestervelt2DMultiplier_of_overdetermined`: 2D multiplier determining
  system `(\ref{system_multipliers_Westervelt_2D})` and classification.
* `Papers.arxiv_2512_13062.IsWestervelt3DMultiplierSystem`,
  `Papers.arxiv_2512_13062.isWestervelt3DMultiplier_of_overdetermined`: 3D multiplier determining
  system `(\ref{system_multipliers_Westervelt_3D})` and classification.
* `Papers.arxiv_2512_13062.westervelt1D_multiplier_affine_basis`: 1D affine finite-dimensionality.
* `Papers.arxiv_2512_13062.harmonicPoly2D`, `harmonicPolyND`,
  `harmonicPoly2D_laplacian_eq_zero`, `harmonicAt_harmonicPolyND`: infinite harmonic polynomial
  families.
* `Papers.arxiv_2512_13062.westervelt2DNonlinearWitness`,
  `Papers.arxiv_2512_13062.exists_infinite_westervelt2D_nonlinear_conservationLaws`,
  `Papers.arxiv_2512_13062.exists_infinite_westervelt3D_nonlinear_conservationLaws`,
  `Papers.arxiv_2512_13062.exists_infinite_westerveltND_nonlinear_conservationLaws`,
  `Papers.arxiv_2512_13062.exists_nontrivial_westerveltRadialSol`: non-vacuous nonlinear
  solutions and infinite linearly independent conservation-law families.

## Source correspondence

* `arXiv:2512.13062` (`Hereman-Naz-OCNMP-Bluman-Issue-paper-17124-Dec23-2025.tex`), Section 6,
  `(\ref{westervelt-2D-general})`, `(\ref{Westervelt_2D})`,
  `(\ref{system_multipliers_Westervelt_2D})`–`(\ref{conditions_Westervelt_2D})`,
  `(\ref{Westervelt_3D})`, `(\ref{system_multipliers_Westervelt_3D})`–
  `(\ref{conditions_Westervelt_3D})`, `(\ref{Westervelt_nD})`–`(\ref{conditions_Westervelt_ndim})`,
  and `(\ref{Westervelt_spherical-general})`–`(\ref{Westervelt_spherical-general_F})`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2512_13062

open scoped Topology

public section

/-! ### Overdetermined multiplier determining systems in 2D and 3D -/

/-- Overdetermined determining system `(\ref{system_multipliers_Westervelt_2D})` for a 2D
Westervelt multiplier `Λ(x, y, t, p, p_x, p_y, p_t)`. -/
@[expose] noncomputable def IsWestervelt2DMultiplierSystem
    (Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x y t p px py pt : ℝ) : Prop :=
  deriv (fun t' ↦ deriv (fun t'' ↦ Λ x y t'' p px py pt) t') t = 0 ∧
  deriv (fun p' ↦ Λ x y t p' px py pt) p = 0 ∧
  deriv (fun px' ↦ Λ x y t p px' py pt) px = 0 ∧
  deriv (fun py' ↦ Λ x y t p px py' pt) py = 0 ∧
  deriv (fun pt' ↦ Λ x y t p px py pt') pt = 0 ∧
  deriv (fun x' ↦ deriv (fun x'' ↦ Λ x'' y t p px py pt) x') x +
    deriv (fun y' ↦ deriv (fun y'' ↦ Λ x y'' t p px py pt) y') y = 0

theorem isWestervelt2DMultiplierSystem_iff
    (Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x y t p px py pt : ℝ) :
    IsWestervelt2DMultiplierSystem Λ x y t p px py pt ↔
      deriv (fun t' ↦ deriv (fun t'' ↦ Λ x y t'' p px py pt) t') t = 0 ∧
      deriv (fun p' ↦ Λ x y t p' px py pt) p = 0 ∧
      deriv (fun px' ↦ Λ x y t p px' py pt) px = 0 ∧
      deriv (fun py' ↦ Λ x y t p px py' pt) py = 0 ∧
      deriv (fun pt' ↦ Λ x y t p px py pt') pt = 0 ∧
      deriv (fun x' ↦ deriv (fun x'' ↦ Λ x'' y t p px py pt) x') x +
        deriv (fun y' ↦ deriv (fun y'' ↦ Λ x y'' t p px py pt) y') y = 0 :=
  Iff.rfl

/-- Forward direction for `(\ref{system_multipliers_Westervelt_2D})`: any `ϕ(x, y) + t ψ(x, y)`
solving `(\ref{conditions_Westervelt_2D})` solves `IsWestervelt2DMultiplierSystem`. -/
theorem westervelt2D_multiplier_satisfies_system {ϕ ψ : ℝ → ℝ → ℝ}
    (hϕ : IsSmoothRT 2 ϕ) (hψ : IsSmoothRT 2 ψ)
    (hϕ_lap : ∀ x y, derivRR ϕ x y + derivTT ϕ x y = 0)
    (hψ_lap : ∀ x y, derivRR ψ x y + derivTT ψ x y = 0) (x y t p px py pt : ℝ) :
    IsWestervelt2DMultiplierSystem (fun x' y' t' _ _ _ _ ↦ ϕ x' y' + t' * ψ x' y')
      x y t p px py pt := by
  rw [isWestervelt2DMultiplierSystem_iff]
  have htt : deriv (fun t' ↦ deriv (fun t'' ↦ ϕ x y + t'' * ψ x y) t') t = 0 := by
    have h1 : ∀ t', deriv (fun t'' ↦ ϕ x y + t'' * ψ x y) t' = ψ x y := fun t' ↦ by
      have hd := ((hasDerivAt_id' t').mul_const (ψ x y)).const_add (ϕ x y)
      rw [hd.deriv, one_mul]
    simp_rw [h1]; exact deriv_const t _
  have hϕr_s := hϕ.smooth_derivR (by decide : (1 : ℕ∞) + 1 ≤ 2)
  have hψr_s := hψ.smooth_derivR (by decide : (1 : ℕ∞) + 1 ≤ 2)
  have hϕt_s := hϕ.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)
  have hψt_s := hψ.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)
  have hxx : deriv (fun x' ↦ deriv (fun x'' ↦ ϕ x'' y + t * ψ x'' y) x') x =
      derivRR ϕ x y + t * derivRR ψ x y := by
    have h1 : ∀ x', deriv (fun x'' ↦ ϕ x'' y + t * ψ x'' y) x' =
        derivR ϕ x' y + t * derivR ψ x' y := fun x' ↦ by
      have hd := (hϕ.differentiableAt_r (by decide) x' y).hasDerivAt.fun_add
        ((hψ.differentiableAt_r (by decide) x' y).hasDerivAt.const_mul t)
      rw [hd.deriv, ← derivR_def, ← derivR_def]
    simp_rw [h1]
    have hd2 := (hϕr_s.differentiableAt_r le_rfl x y).hasDerivAt.fun_add
      ((hψr_s.differentiableAt_r le_rfl x y).hasDerivAt.const_mul t)
    rw [hd2.deriv, ← derivR_def, ← derivR_def, ← derivRR_def, ← derivRR_def]
  have hyy : deriv (fun y' ↦ deriv (fun y'' ↦ ϕ x y'' + t * ψ x y'') y') y =
      derivTT ϕ x y + t * derivTT ψ x y := by
    have h1 : ∀ y', deriv (fun y'' ↦ ϕ x y'' + t * ψ x y'') y' =
        derivT ϕ x y' + t * derivT ψ x y' := fun y' ↦ by
      have hd := (hϕ.differentiableAt_t (by decide) x y').hasDerivAt.fun_add
        ((hψ.differentiableAt_t (by decide) x y').hasDerivAt.const_mul t)
      rw [hd.deriv, ← derivT_def, ← derivT_def]
    simp_rw [h1]
    have hd2 := (hϕt_s.differentiableAt_t le_rfl x y).hasDerivAt.fun_add
      ((hψt_s.differentiableAt_t le_rfl x y).hasDerivAt.const_mul t)
    rw [hd2.deriv, ← derivT_def, ← derivT_def, ← derivTT_def, ← derivTT_def]
  refine ⟨htt, deriv_const p _, deriv_const px _, deriv_const py _, deriv_const pt _, ?_⟩
  rw [hxx, hyy]
  have h1 := hϕ_lap x y
  have h2 := hψ_lap x y
  linear_combination h1 + t * h2

/-- Completeness/uniqueness for `(\ref{system_multipliers_Westervelt_2D})`: any `C²` multiplier
solving `IsWestervelt2DMultiplierSystem` everywhere equals `ϕ(x, y) + t ψ(x, y)` for `C²`
harmonic `ϕ, ψ` solving `(\ref{conditions_Westervelt_2D})`. -/
theorem isWestervelt2DMultiplier_of_overdetermined
    {Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hΛ : ContDiff ℝ 2
      (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        Λ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2))
    (hdet : ∀ x y t p px py pt, IsWestervelt2DMultiplierSystem Λ x y t p px py pt) :
    ∃ ϕ ψ : ℝ → ℝ → ℝ,
      IsSmoothRT 2 ϕ ∧ IsSmoothRT 2 ψ ∧
      (∀ x y, derivRR ϕ x y + derivTT ϕ x y = 0) ∧
      (∀ x y, derivRR ψ x y + derivTT ψ x y = 0) ∧
      (∀ x y t p px py pt, Λ x y t p px py pt = ϕ x y + t * ψ x y) := by
  let ϕ : ℝ → ℝ → ℝ := fun x y ↦ Λ x y 0 0 0 0 0
  let ψ : ℝ → ℝ → ℝ := fun x y ↦ Λ x y 1 0 0 0 0 - Λ x y 0 0 0 0 0
  have hϕ_sm : IsSmoothRT 2 ϕ := by
    rw [isSmoothRT_iff]
    exact hΛ.comp (contDiff_fst.prodMk (contDiff_snd.prodMk
      (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))))
  have hψ_sm : IsSmoothRT 2 ψ := by
    rw [isSmoothRT_iff]
    have h1 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Λ q.1 q.2 1 0 0 0 0) :=
      hΛ.comp (contDiff_fst.prodMk (contDiff_snd.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))))
    exact h1.sub (by rw [isSmoothRT_iff] at hϕ_sm; exact hϕ_sm)
  have hdrop : ∀ x y t p px py pt, Λ x y t p px py pt = Λ x y t 0 0 0 0 := by
    intro x y t p px py pt
    have hd_pt : Differentiable ℝ (fun z ↦ Λ x y t p px py z) :=
      (hΛ.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))))))
        ).differentiable (by decide)
    have h1 := is_const_of_deriv_eq_zero hd_pt
      (fun z ↦ (hdet x y t p px py z).2.2.2.2.1) pt 0
    have hd_py : Differentiable ℝ (fun z ↦ Λ x y t p px z 0) :=
      (hΛ.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))))))
        ).differentiable (by decide)
    have h2 := is_const_of_deriv_eq_zero hd_py
      (fun z ↦ (hdet x y t p px z 0).2.2.2.1) py 0
    have hd_px : Differentiable ℝ (fun z ↦ Λ x y t p z 0 0) :=
      (hΛ.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))))))
        ).differentiable (by decide)
    have h3 := is_const_of_deriv_eq_zero hd_px
      (fun z ↦ (hdet x y t p z 0 0).2.2.1) px 0
    have hd_p : Differentiable ℝ (fun z ↦ Λ x y t z 0 0 0) :=
      (hΛ.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_id.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))))
        ).differentiable (by decide)
    have h4 := is_const_of_deriv_eq_zero hd_p
      (fun z ↦ (hdet x y t z 0 0 0).2.1) p 0
    rw [h1, h2, h3, h4]
  have haff : ∀ x y t, Λ x y t 0 0 0 0 = ϕ x y + t * ψ x y := by
    intro x y t
    have ht_cd : ContDiff ℝ 2 (fun s ↦ Λ x y s 0 0 0 0) :=
      hΛ.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))))
    have hd1c : ContDiff ℝ 1 (deriv (fun s ↦ Λ x y s 0 0 0 0)) := ht_cd.deriv'
    have hd1 : Differentiable ℝ (deriv (fun s ↦ Λ x y s 0 0 0 0)) :=
      hd1c.differentiable (by decide)
    have hslope : ∀ s, deriv (fun u ↦ Λ x y u 0 0 0 0) s =
        deriv (fun u ↦ Λ x y u 0 0 0 0) 0 := fun s ↦
      is_const_of_deriv_eq_zero hd1 (fun u ↦ (hdet x y u 0 0 0 0).1) s 0
    let m := deriv (fun u ↦ Λ x y u 0 0 0 0) 0
    have hlin : ∀ s, Λ x y s 0 0 0 0 = ϕ x y + s * m := fun s ↦ by
      have hd : Differentiable ℝ (fun u ↦ Λ x y u 0 0 0 0 - u * m) :=
        (ht_cd.differentiable (by decide)).sub (differentiable_id.mul_const m)
      have hd0 : ∀ u, deriv (fun v ↦ Λ x y v 0 0 0 0 - v * m) u = 0 := fun u ↦ by
        have hsub := (ht_cd.differentiable (by decide) u).hasDerivAt.fun_sub
          ((hasDerivAt_id' u).mul_const m)
        rw [hsub.deriv, one_mul, hslope u, sub_self]
      have hc := is_const_of_deriv_eq_zero hd hd0 s 0
      simp only [zero_mul, sub_zero] at hc; dsimp [ϕ]; linarith
    have hm : m = ψ x y := by have h1 := hlin 1; dsimp [ψ]; linarith
    rw [hlin t, hm]
  have hϕ_lap : ∀ x y, derivRR ϕ x y + derivTT ϕ x y = 0 := fun x y ↦ by
    simpa [derivRR_def, derivR_def, derivTT_def, derivT_def, ϕ] using (hdet x y 0 0 0 0 0).2.2.2.2.2
  have h1_lap : ∀ x y, derivRR (fun x' y' ↦ Λ x' y' 1 0 0 0 0) x y +
      derivTT (fun x' y' ↦ Λ x' y' 1 0 0 0 0) x y = 0 := fun x y ↦ by
    simpa [derivRR_def, derivR_def, derivTT_def, derivT_def] using (hdet x y 1 0 0 0 0).2.2.2.2.2
  have hψ_lap : ∀ x y, derivRR ψ x y + derivTT ψ x y = 0 := by
    intro x y
    have hΛ1 : IsSmoothRT 2 (fun x' y' ↦ Λ x' y' 1 0 0 0 0) := by
      rw [isSmoothRT_iff]
      exact hΛ.comp (contDiff_fst.prodMk (contDiff_snd.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))))
    have hΛ1r := hΛ1.smooth_derivR (by decide : (1 : ℕ∞) + 1 ≤ 2)
    have hϕr := hϕ_sm.smooth_derivR (by decide : (1 : ℕ∞) + 1 ≤ 2)
    have hΛ1t := hΛ1.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)
    have hϕt := hϕ_sm.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)
    have hrr : derivRR ψ x y = derivRR (fun x' y' ↦ Λ x' y' 1 0 0 0 0) x y - derivRR ϕ x y := by
      have h1 : derivR ψ = fun x' y' ↦ derivR (fun u v ↦ Λ u v 1 0 0 0 0) x' y' - derivR ϕ x' y' :=
        funext fun x' ↦ funext fun y' ↦ derivR_sub
          (hΛ1.differentiableAt_r (by decide) x' y') (hϕ_sm.differentiableAt_r (by decide) x' y')
      rw [derivRR_def, h1, derivR_sub (hΛ1r.differentiableAt_r le_rfl x y)
        (hϕr.differentiableAt_r le_rfl x y), ← derivRR_def, ← derivRR_def]
    have htt : derivTT ψ x y = derivTT (fun x' y' ↦ Λ x' y' 1 0 0 0 0) x y - derivTT ϕ x y := by
      have h1 : derivT ψ = fun x' y' ↦ derivT (fun u v ↦ Λ u v 1 0 0 0 0) x' y' - derivT ϕ x' y' :=
        funext fun x' ↦ funext fun y' ↦ derivT_sub
          (hΛ1.differentiableAt_t (by decide) x' y') (hϕ_sm.differentiableAt_t (by decide) x' y')
      rw [derivTT_def, h1, derivT_sub (hΛ1t.differentiableAt_t le_rfl x y)
        (hϕt.differentiableAt_t le_rfl x y), ← derivTT_def, ← derivTT_def]
    rw [hrr, htt]; linarith [h1_lap x y, hϕ_lap x y]
  exact ⟨ϕ, ψ, hϕ_sm, hψ_sm, hϕ_lap, hψ_lap, fun x y t p px py pt ↦ by rw [hdrop, haff]⟩

/-- Overdetermined determining system `(\ref{system_multipliers_Westervelt_3D})` for a 3D
Westervelt multiplier `Λ(x, y, z, t, p, p_x, p_y, p_z, p_t)`. -/
@[expose] noncomputable def IsWestervelt3DMultiplierSystem
    (Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t p px py pz pt : ℝ) : Prop :=
  deriv (fun t' ↦ deriv (fun t'' ↦ Λ x y z t'' p px py pz pt) t') t = 0 ∧
  deriv (fun p' ↦ Λ x y z t p' px py pz pt) p = 0 ∧
  deriv (fun px' ↦ Λ x y z t p px' py pz pt) px = 0 ∧
  deriv (fun py' ↦ Λ x y z t p px py' pz pt) py = 0 ∧
  deriv (fun pz' ↦ Λ x y z t p px py pz' pt) pz = 0 ∧
  deriv (fun pt' ↦ Λ x y z t p px py pz pt') pt = 0 ∧
  deriv (fun x' ↦ deriv (fun x'' ↦ Λ x'' y z t p px py pz pt) x') x +
    deriv (fun y' ↦ deriv (fun y'' ↦ Λ x y'' z t p px py pz pt) y') y +
    deriv (fun z' ↦ deriv (fun z'' ↦ Λ x y z'' t p px py pz pt) z') z = 0

theorem isWestervelt3DMultiplierSystem_iff
    (Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t p px py pz pt : ℝ) :
    IsWestervelt3DMultiplierSystem Λ x y z t p px py pz pt ↔
      deriv (fun t' ↦ deriv (fun t'' ↦ Λ x y z t'' p px py pz pt) t') t = 0 ∧
      deriv (fun p' ↦ Λ x y z t p' px py pz pt) p = 0 ∧
      deriv (fun px' ↦ Λ x y z t p px' py pz pt) px = 0 ∧
      deriv (fun py' ↦ Λ x y z t p px py' pz pt) py = 0 ∧
      deriv (fun pz' ↦ Λ x y z t p px py pz' pt) pz = 0 ∧
      deriv (fun pt' ↦ Λ x y z t p px py pz pt') pt = 0 ∧
      deriv (fun x' ↦ deriv (fun x'' ↦ Λ x'' y z t p px py pz pt) x') x +
        deriv (fun y' ↦ deriv (fun y'' ↦ Λ x y'' z t p px py pz pt) y') y +
        deriv (fun z' ↦ deriv (fun z'' ↦ Λ x y z'' t p px py pz pt) z') z = 0 :=
  Iff.rfl

/-- Completeness/uniqueness for `(\ref{system_multipliers_Westervelt_3D})`: any `C²` multiplier
solving `IsWestervelt3DMultiplierSystem` everywhere equals `ϕ(x, y, z) + t ψ(x, y, z)` for `C²`
harmonic `ϕ, ψ` solving `(\ref{conditions_Westervelt_3D})`. -/
theorem isWestervelt3DMultiplier_of_overdetermined
    {Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hΛ : ContDiff ℝ 2
      (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        Λ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1
          q.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2))
    (hdet : ∀ x y z t p px py pz pt, IsWestervelt3DMultiplierSystem Λ x y z t p px py pz pt) :
    ∃ ϕ ψ : ℝ → ℝ → ℝ → ℝ,
      IsSmooth2DT 2 ϕ ∧ IsSmooth2DT 2 ψ ∧
      (∀ x y z, derivXX2 ϕ x y z + derivYY2 ϕ x y z + derivTT2 ϕ x y z = 0) ∧
      (∀ x y z, derivXX2 ψ x y z + derivYY2 ψ x y z + derivTT2 ψ x y z = 0) ∧
      (∀ x y z t p px py pz pt, Λ x y z t p px py pz pt = ϕ x y z + t * ψ x y z) := by
  let ϕ : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ Λ x y z 0 0 0 0 0 0
  let ψ : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ Λ x y z 1 0 0 0 0 0 - Λ x y z 0 0 0 0 0 0
  have hϕ_sm : IsSmooth2DT 2 ϕ := by
    rw [isSmooth2DT_iff]
    exact hΛ.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_snd.snd.prodMk
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))))))
  have hψ_sm : IsSmooth2DT 2 ψ := by
    rw [isSmooth2DT_iff]
    have h1 : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ Λ q.1 q.2.1 q.2.2 1 0 0 0 0 0) :=
      hΛ.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_snd.snd.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))))))
    exact h1.sub (by rw [isSmooth2DT_iff] at hϕ_sm; exact hϕ_sm)
  have hdrop : ∀ x y z t p px py pz pt, Λ x y z t p px py pz pt = Λ x y z t 0 0 0 0 0 := by
    intro x y z t p px py pz pt
    have hd_pt : Differentiable ℝ (fun w ↦ Λ x y z t p px py pz w) :=
      (hΛ.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))))))))
        ).differentiable (by decide)
    have h1 := is_const_of_deriv_eq_zero hd_pt
      (fun w ↦ (hdet x y z t p px py pz w).2.2.2.2.2.1) pt 0
    have hd_pz : Differentiable ℝ (fun w ↦ Λ x y z t p px py w 0) :=
      (hΛ.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
          (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))))))))
        ).differentiable (by decide)
    have h2 := is_const_of_deriv_eq_zero hd_pz
      (fun w ↦ (hdet x y z t p px py w 0).2.2.2.2.1) pz 0
    have hd_py : Differentiable ℝ (fun w ↦ Λ x y z t p px w 0 0) :=
      (hΛ.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
          (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))))))))
        ).differentiable (by decide)
    have h3 := is_const_of_deriv_eq_zero hd_py
      (fun w ↦ (hdet x y z t p px w 0 0).2.2.2.1) py 0
    have hd_px : Differentiable ℝ (fun w ↦ Λ x y z t p w 0 0 0) :=
      (hΛ.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.prodMk
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))))))
        ).differentiable (by decide)
    have h4 := is_const_of_deriv_eq_zero hd_px
      (fun w ↦ (hdet x y z t p w 0 0 0).2.2.1) px 0
    have hd_p : Differentiable ℝ (fun w ↦ Λ x y z t w 0 0 0 0) :=
      (hΛ.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))))))
        ).differentiable (by decide)
    have h5 := is_const_of_deriv_eq_zero hd_p
      (fun w ↦ (hdet x y z t w 0 0 0 0).2.1) p 0
    rw [h1, h2, h3, h4, h5]
  have haff : ∀ x y z t, Λ x y z t 0 0 0 0 0 = ϕ x y z + t * ψ x y z := by
    intro x y z t
    have ht_cd : ContDiff ℝ 2 (fun s ↦ Λ x y z s 0 0 0 0 0) :=
      hΛ.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_id.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))))))
    have hd1c : ContDiff ℝ 1 (deriv (fun s ↦ Λ x y z s 0 0 0 0 0)) := ht_cd.deriv'
    have hd1 : Differentiable ℝ (deriv (fun s ↦ Λ x y z s 0 0 0 0 0)) :=
      hd1c.differentiable (by decide)
    have hslope : ∀ s, deriv (fun u ↦ Λ x y z u 0 0 0 0 0) s =
        deriv (fun u ↦ Λ x y z u 0 0 0 0 0) 0 := fun s ↦
      is_const_of_deriv_eq_zero hd1 (fun u ↦ (hdet x y z u 0 0 0 0 0).1) s 0
    let m := deriv (fun u ↦ Λ x y z u 0 0 0 0 0) 0
    have hlin : ∀ s, Λ x y z s 0 0 0 0 0 = ϕ x y z + s * m := fun s ↦ by
      have hd : Differentiable ℝ (fun u ↦ Λ x y z u 0 0 0 0 0 - u * m) :=
        (ht_cd.differentiable (by decide)).sub (differentiable_id.mul_const m)
      have hd0 : ∀ u, deriv (fun v ↦ Λ x y z v 0 0 0 0 0 - v * m) u = 0 := fun u ↦ by
        have hsub := (ht_cd.differentiable (by decide) u).hasDerivAt.fun_sub
          ((hasDerivAt_id' u).mul_const m)
        rw [hsub.deriv, one_mul, hslope u, sub_self]
      have hc := is_const_of_deriv_eq_zero hd hd0 s 0
      simp only [zero_mul, sub_zero] at hc; dsimp [ϕ]; linarith
    have hm : m = ψ x y z := by have h1 := hlin 1; dsimp [ψ]; linarith
    rw [hlin t, hm]
  have hϕ_lap : ∀ x y z, derivXX2 ϕ x y z + derivYY2 ϕ x y z + derivTT2 ϕ x y z = 0 :=
    fun x y z ↦ by
      simpa [derivXX2_def, derivX2_def, derivYY2_def, derivY2_def, derivTT2_def, derivT2_def, ϕ]
        using (hdet x y z 0 0 0 0 0 0).2.2.2.2.2.2
  have h1_lap : ∀ x y z,
      derivXX2 (fun x' y' z' ↦ Λ x' y' z' 1 0 0 0 0 0) x y z +
        derivYY2 (fun x' y' z' ↦ Λ x' y' z' 1 0 0 0 0 0) x y z +
        derivTT2 (fun x' y' z' ↦ Λ x' y' z' 1 0 0 0 0 0) x y z = 0 := fun x y z ↦ by
    simpa [derivXX2_def, derivX2_def, derivYY2_def, derivY2_def, derivTT2_def, derivT2_def]
      using (hdet x y z 1 0 0 0 0 0).2.2.2.2.2.2
  have hψ_lap : ∀ x y z, derivXX2 ψ x y z + derivYY2 ψ x y z + derivTT2 ψ x y z = 0 := by
    intro x y z
    have hΛ1x : ContDiff ℝ 2 (fun x' ↦ Λ x' y z 1 0 0 0 0 0) :=
      hΛ.comp (contDiff_id.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))))))
    have hϕx : ContDiff ℝ 2 (fun x' ↦ ϕ x' y z) := by
      rw [isSmooth2DT_iff] at hϕ_sm
      exact hϕ_sm.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
    have hΛ1y : ContDiff ℝ 2 (fun y' ↦ Λ x y' z 1 0 0 0 0 0) :=
      hΛ.comp (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))))))
    have hϕy : ContDiff ℝ 2 (fun y' ↦ ϕ x y' z) := by
      rw [isSmooth2DT_iff] at hϕ_sm
      exact hϕ_sm.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
    have hΛ1z : ContDiff ℝ 2 (fun z' ↦ Λ x y z' 1 0 0 0 0 0) :=
      hΛ.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))))))
    have hϕz : ContDiff ℝ 2 (fun z' ↦ ϕ x y z') := by
      rw [isSmooth2DT_iff] at hϕ_sm
      exact hϕ_sm.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have hΛ1x' : ContDiff ℝ 1 (deriv (fun x' ↦ Λ x' y z 1 0 0 0 0 0)) := hΛ1x.deriv'
    have hϕx' : ContDiff ℝ 1 (deriv (fun x' ↦ ϕ x' y z)) := hϕx.deriv'
    have hΛ1y' : ContDiff ℝ 1 (deriv (fun y' ↦ Λ x y' z 1 0 0 0 0 0)) := hΛ1y.deriv'
    have hϕy' : ContDiff ℝ 1 (deriv (fun y' ↦ ϕ x y' z)) := hϕy.deriv'
    have hΛ1z' : ContDiff ℝ 1 (deriv (fun z' ↦ Λ x y z' 1 0 0 0 0 0)) := hΛ1z.deriv'
    have hϕz' : ContDiff ℝ 1 (deriv (fun z' ↦ ϕ x y z')) := hϕz.deriv'
    have hxx : derivXX2 ψ x y z =
        derivXX2 (fun x' y' z' ↦ Λ x' y' z' 1 0 0 0 0 0) x y z - derivXX2 ϕ x y z := by
      have hd1 : (fun x' ↦ derivX2 ψ x' y z) = fun x' ↦
          deriv (fun u ↦ Λ u y z 1 0 0 0 0 0) x' - deriv (fun u ↦ ϕ u y z) x' := funext fun x' ↦ by
        rw [derivX2_def]
        exact deriv_fun_sub
          (hΛ1x.differentiable (by decide) x') (hϕx.differentiable (by decide) x')
      rw [derivXX2_def, derivX2_def, hd1, deriv_fun_sub
        (hΛ1x'.differentiable (by decide) x) (hϕx'.differentiable (by decide) x)]
      rfl
    have hyy : derivYY2 ψ x y z =
        derivYY2 (fun x' y' z' ↦ Λ x' y' z' 1 0 0 0 0 0) x y z - derivYY2 ϕ x y z := by
      have hd1 : (fun y' ↦ derivY2 ψ x y' z) = fun y' ↦
          deriv (fun u ↦ Λ x u z 1 0 0 0 0 0) y' - deriv (fun u ↦ ϕ x u z) y' := funext fun y' ↦ by
        rw [derivY2_def]
        exact deriv_fun_sub
          (hΛ1y.differentiable (by decide) y') (hϕy.differentiable (by decide) y')
      rw [derivYY2_def, derivY2_def, hd1, deriv_fun_sub
        (hΛ1y'.differentiable (by decide) y) (hϕy'.differentiable (by decide) y)]
      rfl
    have hzz : derivTT2 ψ x y z =
        derivTT2 (fun x' y' z' ↦ Λ x' y' z' 1 0 0 0 0 0) x y z - derivTT2 ϕ x y z := by
      have hd1 : (fun z' ↦ derivT2 ψ x y z') = fun z' ↦
          deriv (fun u ↦ Λ x y u 1 0 0 0 0 0) z' - deriv (fun u ↦ ϕ x y u) z' := funext fun z' ↦ by
        rw [derivT2_def]
        exact deriv_fun_sub
          (hΛ1z.differentiable (by decide) z') (hϕz.differentiable (by decide) z')
      rw [derivTT2_def, derivT2_def, hd1, deriv_fun_sub
        (hΛ1z'.differentiable (by decide) z) (hϕz'.differentiable (by decide) z)]
      rfl
    rw [hxx, hyy, hzz]; linarith [h1_lap x y z, hϕ_lap x y z]
  exact ⟨ϕ, ψ, hϕ_sm, hψ_sm, hϕ_lap, hψ_lap, fun x y z t p px py pz pt ↦ by rw [hdrop, haff]⟩

/-! ### 1D finite-dimensionality vs `n ≥ 2` harmonic polynomial families -/

/-- In `1` spatial dimension, any globally harmonic pair `(ϕ, ψ)` produces a multiplier
`westerveltNDMultiplier ϕ ψ` lying in the 4-dimensional affine span `{1, x₀, t, t x₀}`
(lines 2020–2033). -/
theorem westervelt1D_multiplier_affine_basis {ϕ ψ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hϕ : ∀ x : EuclideanSpace ℝ (Fin 1), InnerProductSpace.HarmonicAt ϕ x)
    (hψ : ∀ x : EuclideanSpace ℝ (Fin 1), InnerProductSpace.HarmonicAt ψ x) :
    ∃ a₀ a₁ b₀ b₁ : ℝ, ∀ (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ),
      westerveltNDMultiplier ϕ ψ x t = a₀ + a₁ * x 0 + b₀ * t + b₁ * (t * x 0) := by
  rcases exists_affine_of_forall_harmonicAt_fin1 hϕ with ⟨a₁, a₀, ha⟩
  rcases exists_affine_of_forall_harmonicAt_fin1 hψ with ⟨b₁, b₀, hb⟩
  refine ⟨a₀, a₁, b₀, b₁, fun x t ↦ ?_⟩
  rw [westerveltNDMultiplier_apply, ha x, hb x]; ring

/-- Harmonic polynomial of degree `k` in `(x, y)`: `H_k(x, y) = Re((x + i y)^k)`. -/
@[expose] noncomputable def harmonicPoly2D (k : ℕ) (x y : ℝ) : ℝ :=
  (((x : ℂ) + Complex.I * (y : ℂ)) ^ k).re

theorem harmonicPoly2D_apply (k : ℕ) (x y : ℝ) :
    harmonicPoly2D k x y = (((x : ℂ) + Complex.I * (y : ℂ)) ^ k).re := rfl

theorem harmonicPoly2D_zero_y (k : ℕ) (x : ℝ) : harmonicPoly2D k x 0 = x ^ k := by
  rw [harmonicPoly2D_apply]
  simp [← Complex.ofReal_pow]

/-- Smoothness `IsSmoothRT 2` of `harmonicPoly2D k`. -/
theorem isSmoothRT_harmonicPoly2D (k : ℕ) : IsSmoothRT 2 (harmonicPoly2D k) := by
  rw [isSmoothRT_iff]
  have hz : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + Complex.I * (q.2 : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
  exact Complex.reCLM.contDiff.comp (hz.pow k)

/-- Laplace equation `∂²H_k/∂x² + ∂²H_k/∂y² = 0` for all `k : ℕ` and `(x, y) : ℝ × ℝ`. -/
theorem harmonicPoly2D_laplacian_eq_zero (k : ℕ) (x y : ℝ) :
    derivRR (harmonicPoly2D k) x y + derivTT (harmonicPoly2D k) x y = 0 := by
  cases k with
  | zero =>
    have hfun : harmonicPoly2D 0 = fun _ _ ↦ (1 : ℝ) :=
      funext fun _ ↦ funext fun _ ↦ by simp [harmonicPoly2D_apply]
    have h1 : derivR (fun _ _ : ℝ ↦ (1 : ℝ)) = fun _ _ ↦ 0 :=
      funext fun x' ↦ funext fun y' ↦ by rw [derivR_def, deriv_const]
    have h2 : derivT (fun _ _ : ℝ ↦ (1 : ℝ)) = fun _ _ ↦ 0 :=
      funext fun x' ↦ funext fun y' ↦ by rw [derivT_def, deriv_const]
    rw [hfun, derivRR_def, derivTT_def, h1, h2, derivR_def, derivT_def,
      deriv_const, deriv_const, add_zero]
  | succ k =>
    cases k with
    | zero =>
      have hfun : harmonicPoly2D 1 = fun x' _ ↦ x' :=
        funext fun x' ↦ funext fun y' ↦ by simp [harmonicPoly2D_apply]
      rw [hfun, derivRR_def, derivTT_def]
      have h1 : derivR (fun x' _ ↦ x') = fun _ _ ↦ (1 : ℝ) :=
        funext fun _ ↦ funext fun _ ↦ derivR_id_r _ _
      have h2 : derivT (fun x' _ ↦ x') = fun _ _ ↦ (0 : ℝ) :=
        funext fun _ ↦ funext fun _ ↦ derivT_id_r _ _
      rw [h1, h2, derivR_const, derivT_const, add_zero]
    | succ m =>
      let z : ℝ → ℝ → ℂ := fun x' y' ↦ (x' : ℂ) + Complex.I * (y' : ℂ)
      have hz_x : ∀ x' y', HasDerivAt (fun u : ℝ ↦ z u y') (1 : ℂ) x' := fun x' y' ↦ by
        have hd := (Complex.ofRealCLM.hasFDerivAt (x := x')).comp_hasDerivAt x'
          (hasDerivAt_id' x')
        simpa [z] using hd.add_const (Complex.I * (y' : ℂ))
      have hz_y : ∀ x' y', HasDerivAt (fun v : ℝ ↦ z x' v) Complex.I y' := fun x' y' ↦ by
        have hd := (Complex.ofRealCLM.hasFDerivAt (x := y')).comp_hasDerivAt y'
          (hasDerivAt_id' y')
        simpa [z, mul_one] using (hd.const_mul Complex.I).const_add (x' : ℂ)
      have hx1 : ∀ x', derivR (harmonicPoly2D (m + 2)) x' y =
          (((m + 2 : ℕ) : ℂ) * z x' y ^ (m + 1)).re := fun x' ↦ by
        have hp : HasDerivAt (fun u : ℝ ↦ z u y ^ (m + 2))
            (((m + 2 : ℕ) : ℂ) * z x' y ^ (m + 1) * 1) x' := by
          simpa using (hz_x x' y).fun_pow (m + 2)
        have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x' hp
        change HasDerivAt (fun u ↦ harmonicPoly2D (m + 2) u y) _ x' at hre
        rw [derivR_def, hre.deriv]; simp
      have hx2 : derivRR (harmonicPoly2D (m + 2)) x y =
          (((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * z x y ^ m).re := by
        have hfun : (fun x' ↦ derivR (harmonicPoly2D (m + 2)) x' y) =
            fun x' ↦ (((m + 2 : ℕ) : ℂ) * z x' y ^ (m + 1)).re := funext hx1
        have hp : HasDerivAt (fun u : ℝ ↦ ((m + 2 : ℕ) : ℂ) * z u y ^ (m + 1))
            (((m + 2 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) * z x y ^ m * 1)) x := by
          simpa using ((hz_x x y).fun_pow (m + 1)).const_mul ((m + 2 : ℕ) : ℂ)
        have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hp
        change HasDerivAt (fun u ↦ (((m + 2 : ℕ) : ℂ) * z u y ^ (m + 1)).re) _ x at hre
        rw [derivRR_def, derivR_def, hfun, hre.deriv]; simp [mul_assoc]
      have hy1 : ∀ y', derivT (harmonicPoly2D (m + 2)) x y' =
          (Complex.I * ((m + 2 : ℕ) : ℂ) * z x y' ^ (m + 1)).re := fun y' ↦ by
        have hp : HasDerivAt (fun v : ℝ ↦ z x v ^ (m + 2))
            (((m + 2 : ℕ) : ℂ) * z x y' ^ (m + 1) * Complex.I) y' := by
          simpa using (hz_y x y').fun_pow (m + 2)
        have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y' hp
        change HasDerivAt (fun v ↦ harmonicPoly2D (m + 2) x v) _ y' at hre
        rw [derivT_def, hre.deriv]; simp [mul_comm Complex.I]
      have hy2 : derivTT (harmonicPoly2D (m + 2)) x y =
          (-(((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * z x y ^ m)).re := by
        have hfun : (fun y' ↦ derivT (harmonicPoly2D (m + 2)) x y') =
            fun y' ↦ (Complex.I * ((m + 2 : ℕ) : ℂ) * z x y' ^ (m + 1)).re := funext hy1
        have hp : HasDerivAt (fun v : ℝ ↦ Complex.I * ((m + 2 : ℕ) : ℂ) * z x v ^ (m + 1))
            (Complex.I * ((m + 2 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) * z x y ^ m * Complex.I)) y := by
          simpa [mul_assoc] using
            ((hz_y x y).pow (m + 1)).const_mul (Complex.I * ((m + 2 : ℕ) : ℂ))
        have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hp
        change HasDerivAt
          (fun v ↦ (Complex.I * ((m + 2 : ℕ) : ℂ) * z x v ^ (m + 1)).re) _ y at hre
        rw [derivTT_def, derivT_def, hfun, hre.deriv]
        have hI : Complex.I * ((m + 2 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) * z x y ^ m * Complex.I) =
            -(((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * z x y ^ m) := by
          calc
            Complex.I * ((m + 2 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) * z x y ^ m * Complex.I) =
                (Complex.I * Complex.I) * (((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * z x y ^ m) := by
                  ring
            _ = -(((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * z x y ^ m) := by
                  rw [Complex.I_mul_I]; ring
        rw [hI, Complex.reCLM_apply]
      rw [hx2, hy2, Complex.neg_re, add_neg_cancel]

private lemma linearIndependent_fin_pow_helper (s : Finset ℕ) (c : ℕ → ℝ)
    (h : ∀ x : ℝ, ∑ k ∈ s, c k * x ^ k = 0) : ∀ k ∈ s, c k = 0 := by
  let P : Polynomial ℝ := ∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ k
  have hP0 : P = 0 := Polynomial.zero_of_eval_zero P fun z ↦ by
    have h1 := h z
    simpa [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using h1
  intro k hk
  have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff k) hP0
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
  simpa [P, Polynomial.coeff_C_mul_X_pow, hk] using hc

/-- Linear independence of the harmonic polynomials `{harmonicPoly2D k | k : ℕ}` over `ℝ`. -/
theorem harmonicPoly2D_linearIndependent : LinearIndependent ℝ harmonicPoly2D := by
  rw [linearIndependent_iff']
  intro s c hsum k hk
  refine linearIndependent_fin_pow_helper s c (fun x ↦ ?_) k hk
  have hpt := congrFun (congrFun hsum x) 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    harmonicPoly2D_zero_y] at hpt
  exact hpt

/-- Lift of `harmonicPoly2D k` to 3D: `H_k(x, y, z) = harmonicPoly2D k x y`. -/
@[expose] noncomputable def harmonicPoly3D (k : ℕ) (x y _z : ℝ) : ℝ := harmonicPoly2D k x y

theorem isSmooth2DT_harmonicPoly3D (k : ℕ) : IsSmooth2DT 2 (harmonicPoly3D k) := by
  rw [isSmooth2DT_iff]
  have h2 := isSmoothRT_harmonicPoly2D k
  rw [isSmoothRT_iff] at h2
  exact h2.comp (contDiff_fst.prodMk contDiff_snd.fst)

theorem harmonicPoly3D_laplacian_eq_zero (k : ℕ) (x y z : ℝ) :
    derivXX2 (harmonicPoly3D k) x y z + derivYY2 (harmonicPoly3D k) x y z +
      derivTT2 (harmonicPoly3D k) x y z = 0 := by
  have hx : derivXX2 (harmonicPoly3D k) x y z = derivRR (harmonicPoly2D k) x y := by
    simp only [derivXX2_def, derivX2_def, derivRR_def, derivR_def, harmonicPoly3D]
  have hy : derivYY2 (harmonicPoly3D k) x y z = derivTT (harmonicPoly2D k) x y := by
    simp only [derivYY2_def, derivY2_def, derivTT_def, derivT_def, harmonicPoly3D]
  have hz : derivTT2 (harmonicPoly3D k) x y z = 0 := by
    have h1 : ∀ z', derivT2 (harmonicPoly3D k) x y z' = 0 := fun z' ↦ by
      rw [derivT2_def]; exact deriv_const z' _
    rw [derivTT2_def, derivT2_def]; simp_rw [h1]; exact deriv_const z _
  rw [hx, hy, hz, add_zero]; exact harmonicPoly2D_laplacian_eq_zero k x y

/-- Lift of `harmonicPoly2D k` to `EuclideanSpace ℝ (Fin n)` for `2 ≤ n`. -/
@[expose] noncomputable def harmonicPolyND {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  harmonicPoly2D k (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)

theorem contDiff_harmonicPolyND {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ContDiff ℝ 2 (harmonicPolyND hn k) := by
  have h2 := isSmoothRT_harmonicPoly2D k
  rw [isSmoothRT_iff] at h2
  have hc0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, by omega⟩) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin n)).contDiff
  have hc1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨1, by omega⟩) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨1, by omega⟩ : Fin n)).contDiff
  exact h2.comp (hc0.prodMk hc1)

/-- Every `harmonicPolyND hn k` is globally harmonic on `EuclideanSpace ℝ (Fin n)` for `2 ≤ n`. -/
theorem harmonicAt_harmonicPolyND {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.HarmonicAt (harmonicPolyND hn k) x := by
  have hcd : ContDiff ℝ 2 (harmonicPolyND hn k) := contDiff_harmonicPolyND hn k
  have hlap : ∀ y : EuclideanSpace ℝ (Fin n),
      Laplacian.laplacian (harmonicPolyND hn k) y = 0 := by
    intro y
    have hexp : Laplacian.laplacian (harmonicPolyND hn k) y =
        ∑ i : Fin n, derivXXn i (fun z _ ↦ harmonicPolyND hn k z) y 0 := by
      simpa [laplacianXn_def] using
        laplacianXn_eq_sum_derivXXn (p := fun z _ ↦ harmonicPolyND hn k z) (t := 0) hcd.contDiffAt
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hcurve0 : ∀ y' : EuclideanSpace ℝ (Fin n),
        derivXn i₀ (fun z _ ↦ harmonicPolyND hn k z) y' 0 =
          derivR (harmonicPoly2D k) (y' i₀) (y' i₁) := by
      intro y'
      have hc : HasDerivAt (fun s : ℝ ↦ y' + s • EuclideanSpace.single i₀ (1 : ℝ))
          (EuclideanSpace.single i₀ (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
          (EuclideanSpace.single i₀ (1 : ℝ))).const_add y'
      have hf := ((hcd.differentiable (by decide)
          (y' + (0 : ℝ) • EuclideanSpace.single i₀ (1 : ℝ))).hasFDerivAt).comp_hasDerivAt 0 hc
      simp only [zero_smul, add_zero] at hf
      have heval : (fun s : ℝ ↦ harmonicPolyND hn k (y' + s • EuclideanSpace.single i₀ 1)) =
          fun s : ℝ ↦ harmonicPoly2D k (y' i₀ + s) (y' i₁) := by
        ext s; simp [harmonicPolyND, i₀, i₁, Fin.ext_iff]
      rw [derivXn_def, ← hf.deriv]
      change deriv (fun s : ℝ ↦ harmonicPolyND hn k (y' + s • EuclideanSpace.single i₀ 1)) 0 = _
      rw [heval, derivR_def]
      have hshift : HasDerivAt (fun s : ℝ ↦ y' i₀ + s) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (y' i₀)
      have h2 := isSmoothRT_harmonicPoly2D k
      have hd := ((h2.differentiableAt_r (by decide) (y' i₀ + 0) (y' i₁)).hasDerivAt).comp 0
        hshift
      simpa [Function.comp_def, add_zero] using hd.deriv
    have hcurve1 : ∀ y' : EuclideanSpace ℝ (Fin n),
        derivXn i₁ (fun z _ ↦ harmonicPolyND hn k z) y' 0 =
          derivT (harmonicPoly2D k) (y' i₀) (y' i₁) := by
      intro y'
      have hc : HasDerivAt (fun s : ℝ ↦ y' + s • EuclideanSpace.single i₁ (1 : ℝ))
          (EuclideanSpace.single i₁ (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
          (EuclideanSpace.single i₁ (1 : ℝ))).const_add y'
      have hf := ((hcd.differentiable (by decide)
          (y' + (0 : ℝ) • EuclideanSpace.single i₁ (1 : ℝ))).hasFDerivAt).comp_hasDerivAt 0 hc
      simp only [zero_smul, add_zero] at hf
      have heval : (fun s : ℝ ↦ harmonicPolyND hn k (y' + s • EuclideanSpace.single i₁ 1)) =
          fun s : ℝ ↦ harmonicPoly2D k (y' i₀) (y' i₁ + s) := by
        ext s; simp [harmonicPolyND, i₀, i₁, Fin.ext_iff]
      rw [derivXn_def, ← hf.deriv]
      change deriv (fun s : ℝ ↦ harmonicPolyND hn k (y' + s • EuclideanSpace.single i₁ 1)) 0 = _
      rw [heval, derivT_def]
      have hshift : HasDerivAt (fun s : ℝ ↦ y' i₁ + s) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (y' i₁)
      have h2 := isSmoothRT_harmonicPoly2D k
      have hd := ((h2.differentiableAt_t (by decide) (y' i₀) (y' i₁ + 0)).hasDerivAt).comp 0
        hshift
      simpa [Function.comp_def, add_zero] using hd.deriv
    have hxx0 : derivXXn i₀ (fun z _ ↦ harmonicPolyND hn k z) y 0 =
        derivRR (harmonicPoly2D k) (y i₀) (y i₁) := by
      have hsm : IsSmoothRT 1 (derivR (harmonicPoly2D k)) :=
        (isSmoothRT_harmonicPoly2D k).smooth_derivR (by decide : (1 : ℕ∞) + 1 ≤ 2)
      have hc : HasDerivAt (fun s : ℝ ↦ y + s • EuclideanSpace.single i₀ (1 : ℝ))
          (EuclideanSpace.single i₀ (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
          (EuclideanSpace.single i₀ (1 : ℝ))).const_add y
      have hd_y : DifferentiableAt ℝ (fun z ↦ derivXn i₀ (fun w _ ↦ harmonicPolyND hn k w) z 0)
          (y + (0 : ℝ) • EuclideanSpace.single i₀ (1 : ℝ)) :=
        ((hcd.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
          (by decide) (y + (0 : ℝ) • EuclideanSpace.single i₀ (1 : ℝ))).clm_apply
          (differentiableAt_const _)
      have hf := hd_y.hasFDerivAt.comp_hasDerivAt 0 hc
      simp only [zero_smul, add_zero] at hf
      have heval : (fun s : ℝ ↦ derivXn i₀ (fun w _ ↦ harmonicPolyND hn k w)
          (y + s • EuclideanSpace.single i₀ 1) 0) =
          fun s : ℝ ↦ derivR (harmonicPoly2D k) (y i₀ + s) (y i₁) := by
        ext s; rw [hcurve0]; simp [i₀, i₁, Fin.ext_iff]
      rw [derivXXn_def, derivXn_def, ← hf.deriv]
      change deriv (fun s : ℝ ↦ derivXn i₀ (fun w _ ↦ harmonicPolyND hn k w)
        (y + s • EuclideanSpace.single i₀ 1) 0) 0 = _
      rw [heval, derivRR_def, derivR_def]
      have hshift : HasDerivAt (fun s : ℝ ↦ y i₀ + s) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (y i₀)
      have hd := ((hsm.differentiableAt_r le_rfl (y i₀ + 0) (y i₁)).hasDerivAt).comp 0 hshift
      simpa [Function.comp_def, add_zero] using hd.deriv
    have hxx1 : derivXXn i₁ (fun z _ ↦ harmonicPolyND hn k z) y 0 =
        derivTT (harmonicPoly2D k) (y i₀) (y i₁) := by
      have hsm : IsSmoothRT 1 (derivT (harmonicPoly2D k)) :=
        (isSmoothRT_harmonicPoly2D k).smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)
      have hc : HasDerivAt (fun s : ℝ ↦ y + s • EuclideanSpace.single i₁ (1 : ℝ))
          (EuclideanSpace.single i₁ (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
          (EuclideanSpace.single i₁ (1 : ℝ))).const_add y
      have hd_y : DifferentiableAt ℝ (fun z ↦ derivXn i₁ (fun w _ ↦ harmonicPolyND hn k w) z 0)
          (y + (0 : ℝ) • EuclideanSpace.single i₁ (1 : ℝ)) :=
        ((hcd.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
          (by decide) (y + (0 : ℝ) • EuclideanSpace.single i₁ (1 : ℝ))).clm_apply
          (differentiableAt_const _)
      have hf := hd_y.hasFDerivAt.comp_hasDerivAt 0 hc
      simp only [zero_smul, add_zero] at hf
      have heval : (fun s : ℝ ↦ derivXn i₁ (fun w _ ↦ harmonicPolyND hn k w)
          (y + s • EuclideanSpace.single i₁ 1) 0) =
          fun s : ℝ ↦ derivT (harmonicPoly2D k) (y i₀) (y i₁ + s) := by
        ext s; rw [hcurve1]; simp [i₀, i₁, Fin.ext_iff]
      rw [derivXXn_def, derivXn_def, ← hf.deriv]
      change deriv (fun s : ℝ ↦ derivXn i₁ (fun w _ ↦ harmonicPolyND hn k w)
        (y + s • EuclideanSpace.single i₁ 1) 0) 0 = _
      rw [heval, derivTT_def, derivT_def]
      have hshift : HasDerivAt (fun s : ℝ ↦ y i₁ + s) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (y i₁)
      have hd := ((hsm.differentiableAt_t le_rfl (y i₀) (y i₁ + 0)).hasDerivAt).comp 0 hshift
      simpa [Function.comp_def, add_zero] using hd.deriv
    have hother : ∀ i : Fin n, i ≠ i₀ → i ≠ i₁ →
        derivXXn i (fun z _ ↦ harmonicPolyND hn k z) y 0 = 0 := by
      intro i hi0 hi1
      have h1 : ∀ y' : EuclideanSpace ℝ (Fin n),
          derivXn i (fun z _ ↦ harmonicPolyND hn k z) y' 0 = 0 := fun y' ↦ by
        have hc : HasDerivAt (fun s : ℝ ↦ y' + s • EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
            (EuclideanSpace.single i (1 : ℝ))).const_add y'
        have hf := ((hcd.differentiable (by decide)
            (y' + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ))).hasFDerivAt).comp_hasDerivAt 0 hc
        simp only [zero_smul, add_zero] at hf
        have heval : (fun s : ℝ ↦ harmonicPolyND hn k (y' + s • EuclideanSpace.single i 1)) =
            fun _ ↦ harmonicPolyND hn k y' := by
          ext s
          simp [harmonicPolyND,
            show (⟨0, by omega⟩ : Fin n) ≠ i from hi0.symm,
            show (⟨1, by omega⟩ : Fin n) ≠ i from hi1.symm]
        rw [derivXn_def, ← hf.deriv]
        change deriv (fun s : ℝ ↦ harmonicPolyND hn k (y' + s • EuclideanSpace.single i 1)) 0 = 0
        rw [heval, deriv_const]
      rw [derivXXn_def, derivXn_def]
      simp_rw [h1]
      simp
    rw [hexp, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
        derivXXn i (fun z _ ↦ harmonicPolyND hn k z) y 0 = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        hother i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
    rw [hrest, add_zero, hxx0, hxx1, harmonicPoly2D_laplacian_eq_zero]
  exact ⟨hcd.contDiffAt, Filter.Eventually.of_forall hlap⟩

/-! ### Joint non-vacuous nonlinear solutions and infinite linearly independent laws -/

/-- Smooth traveling-wave witness `(1 + exp (x + y - t))⁻¹` for 2D Westervelt equations. -/
@[expose] noncomputable def westervelt2DNonlinearWitness (x y t : ℝ) : ℝ :=
  (1 + Real.exp (x + y - t))⁻¹

private lemma logistic_pos (s : ℝ) : 0 < 1 + Real.exp s := by positivity

private lemma quadratic_deriv_deriv_ne_zero (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    deriv (deriv (fun s : ℝ ↦ a * s - b * s ^ 2)) 0 ≠ 0 := by
  have hd1 : deriv (fun s : ℝ ↦ a * s - b * s ^ 2) = fun s ↦ a - 2 * b * s := funext fun s ↦
    (((hasDerivAt_id s).const_mul a).sub ((hasDerivAt_pow 2 s).const_mul b)).deriv.trans
      (by dsimp; ring)
  rw [hd1]
  exact (((hasDerivAt_const (0 : ℝ) a).sub
    ((hasDerivAt_id (0 : ℝ)).const_mul (2 * b))).deriv).trans_ne (by simp [hb])

private lemma hasDerivAt_logistic (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 + Real.exp u)⁻¹)
      (-((1 + Real.exp s)⁻¹ - (1 + Real.exp s)⁻¹ ^ 2)) s := by
  have hd : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp u) (Real.exp s) s :=
    (Real.hasDerivAt_exp s).const_add 1
  have hinv := hd.inv (logistic_pos s).ne'
  convert hinv using 1
  have hne := (logistic_pos s).ne'
  field_simp [hne]; ring

private lemma deriv_logistic_second (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -((1 + Real.exp u)⁻¹ - (1 + Real.exp u)⁻¹ ^ 2))
      ((1 - 2 * (1 + Real.exp s)⁻¹) * ((1 + Real.exp s)⁻¹ - (1 + Real.exp s)⁻¹ ^ 2)) s := by
  have h1 := hasDerivAt_logistic s
  have h2 := h1.pow 2
  convert (h1.sub h2).neg using 1
  ring

private lemma logistic_contDiff (k : ℕ∞) : ContDiff ℝ k (fun s : ℝ ↦ (1 + Real.exp s)⁻¹) :=
  (contDiff_const.add Real.contDiff_exp).inv fun s ↦ (logistic_pos s).ne'

/-- The 2D nonlinear witness `westervelt2DNonlinearWitness` is `C³`, has non-vanishing spatial
Laplacian at `(1, 0, 0)`, `p_t`, and `p_{ttt}`, and solves `(\ref{Westervelt_2D})` with
`α = 1, β = 1, c = 1` and nonlinear `F(s) = 5 s - 3 s²` everywhere. -/
theorem isWestervelt2DSol_nonlinearWitness :
    IsSmooth2DT 3 westervelt2DNonlinearWitness ∧
    derivT2 westervelt2DNonlinearWitness 0 0 0 ≠ 0 ∧
    derivTTT2 westervelt2DNonlinearWitness 0 0 0 ≠ 0 ∧
    derivXX2 westervelt2DNonlinearWitness 1 0 0 +
      derivYY2 westervelt2DNonlinearWitness 1 0 0 ≠ 0 ∧
    ∀ x y t, IsWestervelt2DSol 1 1 1 (fun s ↦ 5 * s - 3 * s ^ 2)
      westervelt2DNonlinearWitness x y t := by
  let p := westervelt2DNonlinearWitness
  have hp : IsSmooth2DT 3 p := by
    rw [isSmooth2DT_iff]
    exact (logistic_contDiff 3).comp
      ((contDiff_fst.add contDiff_snd.fst).sub contDiff_snd.snd)
  have hpt : ∀ x y t, derivT2 p x y t = p x y t - p x y t ^ 2 := fun x y t ↦ by
    have hlin : HasDerivAt (fun t' : ℝ ↦ x + y - t') (-1) t := by
      simpa using (hasDerivAt_const t (x + y)).fun_sub (hasDerivAt_id' t)
    have hd : HasDerivAt (fun t' ↦ (1 + Real.exp (x + y - t'))⁻¹)
        (-((1 + Real.exp (x + y - t))⁻¹ - (1 + Real.exp (x + y - t))⁻¹ ^ 2) * -1) t :=
      (hasDerivAt_logistic (x + y - t)).comp t hlin
    rw [derivT2_def]
    change deriv (fun t' ↦ (1 + Real.exp (x + y - t'))⁻¹) t = _
    rw [hd.deriv]; dsimp [p, westervelt2DNonlinearWitness]; ring
  have hpx : ∀ x y t, derivX2 p x y t = -(p x y t - p x y t ^ 2) := fun x y t ↦ by
    have hlin : HasDerivAt (fun x' : ℝ ↦ x' + y - t) 1 x := by
      simpa using ((hasDerivAt_id' x).add_const y).sub_const t
    have hd := (hasDerivAt_logistic (x + y - t)).comp x hlin
    change HasDerivAt (fun x' ↦ (1 + Real.exp (x' + y - t))⁻¹) _ x at hd
    rw [derivX2_def]
    change deriv (fun x' ↦ (1 + Real.exp (x' + y - t))⁻¹) x = _
    rw [hd.deriv]; dsimp [p, westervelt2DNonlinearWitness]; ring
  have hpy : ∀ x y t, derivY2 p x y t = -(p x y t - p x y t ^ 2) := fun x y t ↦ by
    have hlin : HasDerivAt (fun y' : ℝ ↦ x + y' - t) 1 y := by
      simpa using ((hasDerivAt_id' y).const_add x).sub_const t
    have hd := (hasDerivAt_logistic (x + y - t)).comp y hlin
    change HasDerivAt (fun y' ↦ (1 + Real.exp (x + y' - t))⁻¹) _ y at hd
    rw [derivY2_def]
    change deriv (fun y' ↦ (1 + Real.exp (x + y' - t))⁻¹) y = _
    rw [hd.deriv]; dsimp [p, westervelt2DNonlinearWitness]; ring
  have hpt_eq : derivT2 p = fun x y t ↦ p x y t - p x y t ^ 2 :=
    funext fun x ↦ funext fun y ↦ funext (hpt x y)
  have hpx_eq : derivX2 p = fun x y t ↦ -(p x y t - p x y t ^ 2) :=
    funext fun x ↦ funext fun y ↦ funext (hpx x y)
  have hpy_eq : derivY2 p = fun x y t ↦ -(p x y t - p x y t ^ 2) :=
    funext fun x ↦ funext fun y ↦ funext (hpy x y)
  have hptt : ∀ x y t, derivTT2 p x y t = (1 - 2 * p x y t) * derivT2 p x y t := fun x y t ↦ by
    have hpt_at : HasDerivAt (fun t' ↦ p x y t') (derivT2 p x y t) t := by
      have hd : DifferentiableAt ℝ (fun t' ↦ p x y t') t :=
        (hp.comp ((contDiff_const (c := x)).prodMk
          ((contDiff_const (c := y)).prodMk contDiff_id))).differentiable (by decide) t
      rw [derivT2_def]; exact hd.hasDerivAt
    have hd := hpt_at.fun_sub (hpt_at.pow 2)
    change HasDerivAt (fun t' ↦ p x y t' - p x y t' ^ 2) _ t at hd
    rw [derivTT2_def, hpt_eq, derivT2_def, hd.deriv, hpt]; ring
  have hpxx : ∀ x y t, derivXX2 p x y t = derivTT2 p x y t := fun x y t ↦ by
    have hpx_at : HasDerivAt (fun x' ↦ p x' y t) (derivX2 p x y t) x := by
      have hd := (hp.comp (contDiff_id.prodMk ((contDiff_const (c := y)).prodMk
        (contDiff_const (c := t))))).differentiable (by decide) x
      rw [derivX2_def]; exact hd.hasDerivAt
    have hd := (hpx_at.fun_sub (hpx_at.pow 2)).fun_neg
    change HasDerivAt (fun x' ↦ -(p x' y t - p x' y t ^ 2)) _ x at hd
    rw [derivXX2_def, hpx_eq, derivX2_def, hd.deriv, hpx, hptt, hpt]; ring
  have hpyy : ∀ x y t, derivYY2 p x y t = derivTT2 p x y t := fun x y t ↦ by
    have hpy_at : HasDerivAt (fun y' ↦ p x y' t) (derivY2 p x y t) y := by
      have hd := (hp.comp ((contDiff_const (c := x)).prodMk (contDiff_id.prodMk
        (contDiff_const (c := t))))).differentiable (by decide) y
      rw [derivY2_def]; exact hd.hasDerivAt
    have hd := (hpy_at.fun_sub (hpy_at.pow 2)).fun_neg
    change HasDerivAt (fun y' ↦ -(p x y' t - p x y' t ^ 2)) _ y at hd
    rw [derivYY2_def, hpy_eq, derivY2_def, hd.deriv, hpy, hptt, hpt]; ring
  have hp0 : p 0 0 0 = 1 / 2 := by
    simp [p, westervelt2DNonlinearWitness]; norm_num
  have hpt0 : derivT2 p 0 0 0 = 1 / 4 := by rw [hpt, hp0]; norm_num
  have hptt_fn : derivTT2 p = fun x y t ↦ (1 - 2 * p x y t) * (p x y t - p x y t ^ 2) :=
    funext fun x ↦ funext fun y ↦ funext fun t ↦ by rw [hptt, hpt]
  have hpttt : ∀ x y t, derivTTT2 p x y t =
      (-2 * (p x y t - p x y t ^ 2) + (1 - 2 * p x y t) ^ 2) * (p x y t - p x y t ^ 2) := by
    intro x y t
    have hpt_at : HasDerivAt (fun t' ↦ p x y t') (p x y t - p x y t ^ 2) t := by
      have hd := (hp.comp ((contDiff_const (c := x)).prodMk ((contDiff_const (c := y)).prodMk
        contDiff_id))).differentiable (by decide) t
      rw [← hpt x y t, derivT2_def]; exact hd.hasDerivAt
    have h1 : HasDerivAt (fun t' ↦ 1 - 2 * p x y t') (-2 * (p x y t - p x y t ^ 2)) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hpt_at.const_mul 2)
    have h2 : HasDerivAt (fun t' ↦ p x y t' - p x y t' ^ 2)
        ((1 - 2 * p x y t) * (p x y t - p x y t ^ 2)) t := by
      convert hpt_at.fun_sub (hpt_at.pow 2) using 1; ring
    rw [derivTTT2_def, hptt_fn, derivT2_def, (h1.fun_mul h2).deriv]; ring
  have hsol : ∀ x y t,
      IsWestervelt2DSol 1 1 1 (fun s ↦ 5 * s - 3 * s ^ 2) p x y t := by
    intro x y t
    rw [isWestervelt2DSol_iff]
    have hFp : (fun x' y' t' ↦ 5 * p x' y' t' - 3 * p x' y' t' ^ 2) =
        fun x' y' t' ↦ 2 * p x' y' t' + 3 * derivT2 p x' y' t' := funext fun x' ↦ funext fun y' ↦
      funext fun t' ↦ by rw [hpt]; ring
    have hFtt : derivTT2 (fun x' y' t' ↦ 5 * p x' y' t' - 3 * p x' y' t' ^ 2) x y t =
        2 * derivTT2 p x y t + 3 * derivTTT2 p x y t := by
      have hp_t : IsSmoothRT 3 (fun _ t' ↦ p x y t') := by
        rw [isSmoothRT_iff]
        exact (logistic_contDiff 3).comp ((contDiff_const.add contDiff_const).sub contDiff_snd)
      have h1 : ∀ t', derivT2 (fun x' y' s' ↦ 2 * p x' y' s' + 3 * derivT2 p x' y' s') x y t' =
          2 * derivT2 p x y t' + 3 * derivTT2 p x y t' := fun t' ↦ by
        have hd1 := hp_t.differentiableAt_t (by decide) 0 t'
        have hd2 := (hp_t.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_t
          (by decide) 0 t'
        have h' := (hd1.hasDerivAt.const_mul 2).fun_add (hd2.hasDerivAt.const_mul 3)
        change HasDerivAt (fun s' ↦ 2 * p x y s' + 3 * derivT2 p x y s')
          (2 * derivT2 p x y t' + 3 * derivTT2 p x y t') t' at h'
        rw [derivT2_def, h'.deriv]
      have hfun : (fun t' ↦ derivT2 (fun x' y' s' ↦ 2 * p x' y' s' + 3 * derivT2 p x' y' s')
          x y t') = fun t' ↦ 2 * derivT2 p x y t' + 3 * derivTT2 p x y t' := funext h1
      have hd2 := (hp_t.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_t
        (by decide) 0 t
      have hd3 := ((hp_t.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).smooth_derivT
        (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t le_rfl 0 t
      have h'' := (hd2.hasDerivAt.const_mul 2).fun_add (hd3.hasDerivAt.const_mul 3)
      change HasDerivAt (fun t' ↦ 2 * derivT2 p x y t' + 3 * derivTT2 p x y t')
        (2 * derivTT2 p x y t + 3 * derivTTT2 p x y t) t at h''
      rw [hFp, derivTT2_def, derivT2_def, hfun, h''.deriv]
    have hlap : (fun x' y' t' ↦ derivXX2 p x' y' t' + derivYY2 p x' y' t') =
        fun x' y' t' ↦ 2 * derivTT2 p x' y' t' := funext fun x' ↦ funext fun y' ↦
      funext fun t' ↦ by rw [hpxx, hpyy]; ring
    have hdlap : derivT2 (fun x' y' t' ↦ 2 * derivTT2 p x' y' t') x y t =
        2 * derivTTT2 p x y t := by
      rw [derivT2_def, deriv_const_mul_field]; rfl
    rw [hFtt, hpxx, hpyy, hlap, hdlap]; ring
  refine ⟨hp, ?_, ?_, ?_, hsol⟩
  · rw [hpt0]; norm_num
  · rw [hpttt, hp0]; norm_num
  · rw [hpxx, hpyy, hptt, hpt]
    have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have hp_pos : 0 < p 1 0 0 := inv_pos.mpr (logistic_pos _)
    have hp_lt : p 1 0 0 < 1 / 2 := by
      dsimp [p, westervelt2DNonlinearWitness]
      rw [show (1 : ℝ) + 0 - 0 = 1 by ring, inv_lt_comm₀ (by linarith) (by norm_num)]
      norm_num; linarith
    have h1 : 0 < 1 - 2 * p 1 0 0 := by linarith
    have h2 : 0 < 1 - p 1 0 0 := by linarith
    have hprod : 0 < (1 - 2 * p 1 0 0) * (p 1 0 0 * (1 - p 1 0 0)) :=
      mul_pos h1 (mul_pos hp_pos h2)
    linarith [show (1 - 2 * p 1 0 0) * (p 1 0 0 - p 1 0 0 ^ 2) =
      (1 - 2 * p 1 0 0) * (p 1 0 0 * (1 - p 1 0 0)) by ring]

/-- Joint non-vacuous physical acoustic 2D solution `(\ref{westervelt-2D-general})` with strictly
positive parameters `ρ₀ = 1, c₀ = 1/2, δ = 3/16, γ = 3/16` and `p(x, y, t) = (1 + exp(x - t))⁻¹`.
-/
theorem isWestervelt2DAcousticSol_nonlinearWitness :
    ∃ (ρ₀ c₀ δ γ : ℝ) (p : ℝ → ℝ → ℝ → ℝ),
      0 < ρ₀ ∧ 0 < c₀ ∧ 0 < δ ∧ 0 < γ ∧ IsSmooth2DT 3 p ∧
      derivT2 p 0 0 0 ≠ 0 ∧ derivTTT2 p 0 0 0 ≠ 0 ∧
      (∀ x y t, IsWestervelt2DAcousticSol ρ₀ c₀ δ γ p x y t) := by
  let p : ℝ → ℝ → ℝ → ℝ := fun x _ t ↦ (1 + Real.exp (x - t))⁻¹
  have hp : IsSmooth2DT 3 p := by
    rw [isSmooth2DT_iff]
    exact (logistic_contDiff 3).comp (contDiff_fst.sub contDiff_snd.snd)
  have hpt : ∀ x y t, derivT2 p x y t = p x y t - p x y t ^ 2 := fun x y t ↦ by
    have hlin : HasDerivAt (fun t' : ℝ ↦ x - t') (-1) t := by
      simpa using (hasDerivAt_const t x).fun_sub (hasDerivAt_id' t)
    have hd : HasDerivAt (fun t' ↦ (1 + Real.exp (x - t'))⁻¹)
        (-((1 + Real.exp (x - t))⁻¹ - (1 + Real.exp (x - t))⁻¹ ^ 2) * -1) t :=
      (hasDerivAt_logistic (x - t)).comp t hlin
    rw [derivT2_def]
    change deriv (fun t' ↦ (1 + Real.exp (x - t'))⁻¹) t = _
    rw [hd.deriv]; dsimp [p]; ring
  have hpx : ∀ x y t, derivX2 p x y t = -(p x y t - p x y t ^ 2) := fun x y t ↦ by
    have hlin : HasDerivAt (fun x' : ℝ ↦ x' - t) 1 x := by
      simpa using (hasDerivAt_id' x).sub_const t
    have hd := (hasDerivAt_logistic (x - t)).comp x hlin
    change HasDerivAt (fun x' ↦ (1 + Real.exp (x' - t))⁻¹) _ x at hd
    rw [derivX2_def]
    change deriv (fun x' ↦ (1 + Real.exp (x' - t))⁻¹) x = _
    rw [hd.deriv]; dsimp [p]; ring
  have hpt_eq : derivT2 p = fun x y t ↦ p x y t - p x y t ^ 2 :=
    funext fun x ↦ funext fun y ↦ funext (hpt x y)
  have hpx_eq : derivX2 p = fun x y t ↦ -(p x y t - p x y t ^ 2) :=
    funext fun x ↦ funext fun y ↦ funext (hpx x y)
  have hptt : ∀ x y t, derivTT2 p x y t = (1 - 2 * p x y t) * derivT2 p x y t := fun x y t ↦ by
    have hpt_at : HasDerivAt (fun t' ↦ p x y t') (derivT2 p x y t) t := by
      have hd : DifferentiableAt ℝ (fun t' ↦ p x y t') t :=
        ((logistic_contDiff 3).comp ((contDiff_const (c := x)).sub contDiff_id)).differentiable
          (by decide) t
      rw [derivT2_def]; exact hd.hasDerivAt
    have hd := hpt_at.fun_sub (hpt_at.pow 2)
    change HasDerivAt (fun t' ↦ p x y t' - p x y t' ^ 2) _ t at hd
    rw [derivTT2_def, hpt_eq, derivT2_def, hd.deriv, hpt]; ring
  have hpxx : ∀ x y t, derivXX2 p x y t = derivTT2 p x y t := fun x y t ↦ by
    have hpx_at : HasDerivAt (fun x' ↦ p x' y t) (derivX2 p x y t) x := by
      have hd : DifferentiableAt ℝ (fun x' ↦ p x' y t) x :=
        ((logistic_contDiff 3).comp (contDiff_id.sub (contDiff_const (c := t)))).differentiable
          (by decide) x
      rw [derivX2_def]; exact hd.hasDerivAt
    have hd := (hpx_at.fun_sub (hpx_at.pow 2)).fun_neg
    change HasDerivAt (fun x' ↦ -(p x' y t - p x' y t ^ 2)) _ x at hd
    rw [derivXX2_def, hpx_eq, derivX2_def, hd.deriv, hpx, hptt, hpt]; ring
  have hpyy : ∀ x y t, derivYY2 p x y t = 0 := fun x y t ↦ by
    have h1 : ∀ y', derivY2 p x y' t = 0 := fun y' ↦ by
      rw [derivY2_def]; exact deriv_const y' _
    rw [derivYY2_def, derivY2_def]; simp_rw [h1]; exact deriv_const y _
  have hpt0 : derivT2 p 0 0 0 = 1 / 4 := by
    rw [hpt]; simp [p]; norm_num
  have hptt_fn : derivTT2 p = fun x y t ↦ (1 - 2 * p x y t) * (p x y t - p x y t ^ 2) :=
    funext fun x ↦ funext fun y ↦ funext fun t ↦ by rw [hptt, hpt]
  have hpttt0 : derivTTT2 p 0 0 0 = -(1 / 8) := by
    have hpt_at : HasDerivAt (fun t' ↦ p 0 0 t') (p 0 0 0 - p 0 0 0 ^ 2) 0 := by
      have hd : DifferentiableAt ℝ (fun t' ↦ p 0 0 t') 0 :=
        ((logistic_contDiff 3).comp ((contDiff_const (c := (0 : ℝ))).sub contDiff_id)
          ).differentiable (by decide) 0
      rw [← hpt 0 0 0, derivT2_def]; exact hd.hasDerivAt
    have h1 : HasDerivAt (fun t' ↦ 1 - 2 * p 0 0 t') (-2 * (p 0 0 0 - p 0 0 0 ^ 2)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hpt_at.const_mul 2)
    have h2 : HasDerivAt (fun t' ↦ p 0 0 t' - p 0 0 t' ^ 2)
        ((1 - 2 * p 0 0 0) * (p 0 0 0 - p 0 0 0 ^ 2)) 0 := by
      convert hpt_at.fun_sub (hpt_at.pow 2) using 1; ring
    rw [derivTTT2_def, hptt_fn, derivT2_def, (h1.fun_mul h2).deriv]
    simp [p]; norm_num
  refine ⟨1, 1 / 2, 3 / 16, 3 / 16, p, by norm_num, by norm_num, by norm_num, by norm_num, hp,
    by rw [hpt0]; norm_num, by rw [hpttt0]; norm_num, fun x y t ↦ ?_⟩
  rw [isWestervelt2DAcousticSol_iff_isWestervelt2DSol (c := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (hp.of_le (by decide)) x y t, isWestervelt2DSol_iff]
  have hp_t : IsSmoothRT 3 (fun _ t' ↦ p x y t') := by
    rw [isSmoothRT_iff]
    exact (logistic_contDiff 3).comp (contDiff_const.sub contDiff_snd)
  have hFp : (fun x' y' t' ↦ 1 * (1 / 2 : ℝ) ^ 2 * p x' y' t' - (3 / 16) * p x' y' t' ^ 2) =
      fun x' y' t' ↦ (1 / 16) * p x' y' t' + (3 / 16) * derivT2 p x' y' t' :=
    funext fun x' ↦ funext fun y' ↦ funext fun t' ↦ by rw [hpt]; ring
  have hFtt : derivTT2 (fun x' y' t' ↦
      1 * (1 / 2 : ℝ) ^ 2 * p x' y' t' - (3 / 16) * p x' y' t' ^ 2) x y t =
      (1 / 16) * derivTT2 p x y t + (3 / 16) * derivTTT2 p x y t := by
    have h1 : ∀ t', derivT2 (fun x' y' s' ↦
        (1 / 16) * p x' y' s' + (3 / 16) * derivT2 p x' y' s') x y t' =
        (1 / 16) * derivT2 p x y t' + (3 / 16) * derivTT2 p x y t' := fun t' ↦ by
      have hd1 := hp_t.differentiableAt_t (by decide) 0 t'
      have hd2 := (hp_t.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_t
        (by decide) 0 t'
      have h' := (hd1.hasDerivAt.const_mul (1 / 16 : ℝ)).fun_add
        (hd2.hasDerivAt.const_mul (3 / 16 : ℝ))
      change HasDerivAt (fun s' ↦ (1 / 16) * p x y s' + (3 / 16) * derivT2 p x y s')
        ((1 / 16) * derivT2 p x y t' + (3 / 16) * derivTT2 p x y t') t' at h'
      rw [derivT2_def, h'.deriv]
    have hfun : (fun t' ↦ derivT2 (fun x' y' s' ↦
        (1 / 16) * p x' y' s' + (3 / 16) * derivT2 p x' y' s') x y t') =
        fun t' ↦ (1 / 16) * derivT2 p x y t' + (3 / 16) * derivTT2 p x y t' := funext h1
    have hd2 := (hp_t.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_t
      (by decide) 0 t
    have hd3 := ((hp_t.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).smooth_derivT
      (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t le_rfl 0 t
    have h'' := (hd2.hasDerivAt.const_mul (1 / 16 : ℝ)).fun_add
      (hd3.hasDerivAt.const_mul (3 / 16 : ℝ))
    change HasDerivAt (fun t' ↦ (1 / 16) * derivT2 p x y t' + (3 / 16) * derivTT2 p x y t')
      ((1 / 16) * derivTT2 p x y t + (3 / 16) * derivTTT2 p x y t) t at h''
    rw [hFp, derivTT2_def, derivT2_def, hfun, h''.deriv]
  rw [hFtt, hpxx, hpyy]; norm_num

/-- Infinite linearly independent conservation-law family on the 2D nonlinear Westervelt witness
`westervelt2DNonlinearWitness` (`(\ref{Westervelt_2D})`). -/
theorem exists_infinite_westervelt2D_nonlinear_conservationLaws :
    ∃ (α β c : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ → ℝ) (ϕ ψ : ℕ → ℝ → ℝ → ℝ),
      α ≠ 0 ∧ β ≠ 0 ∧ c ≠ 0 ∧
      ContDiff ℝ 2 F ∧ deriv (deriv F) 0 ≠ 0 ∧ IsSmooth2DT 3 p ∧ derivT2 p 0 0 0 ≠ 0 ∧
      (∀ k, IsSmoothRT 2 (ϕ k) ∧ IsSmoothRT 2 (ψ k)) ∧
      (∀ k x y, derivRR (ϕ k) x y + derivTT (ϕ k) x y = 0 ∧
        derivRR (ψ k) x y + derivTT (ψ k) x y = 0) ∧
      (∀ x y t, IsWestervelt2DSol α β c F p x y t) ∧
      (∀ k x y t, IsConservationLaw2DT (westervelt2DDensityT α F (ϕ k) (ψ k) p)
        (westervelt2DFluxX β c (ϕ k) (ψ k) p) (westervelt2DFluxY β c (ϕ k) (ψ k) p) x y t) ∧
      LinearIndependent ℝ (fun k : ℕ ↦ westervelt2DDensityT α F (ϕ k) (ψ k) p) := by
  have hw := isWestervelt2DSol_nonlinearWitness
  let F : ℝ → ℝ := fun s ↦ 5 * s - 3 * s ^ 2
  have hF : ContDiff ℝ 2 F :=
    (contDiff_const.mul contDiff_id).sub (contDiff_const.mul (contDiff_id.pow 2))
  have hϕs : IsSmoothRT 2 (fun _ _ ↦ (0 : ℝ)) := by rw [isSmoothRT_iff]; exact contDiff_const
  have hϕh : ∀ x y, derivRR (fun _ _ ↦ (0 : ℝ)) x y + derivTT (fun _ _ ↦ (0 : ℝ)) x y = 0 :=
    fun _ _ ↦ by simp [derivRR_def, derivR_def, derivTT_def, derivT_def]
  refine ⟨1, 1, 1, F, westervelt2DNonlinearWitness, fun _ _ _ ↦ 0, harmonicPoly2D,
    one_ne_zero, one_ne_zero, one_ne_zero, hF,
    quadratic_deriv_deriv_ne_zero 5 (by norm_num), hw.1, hw.2.1,
    fun k ↦ ⟨hϕs, isSmoothRT_harmonicPoly2D k⟩,
    fun k x y ↦ ⟨hϕh x y, harmonicPoly2D_laplacian_eq_zero k x y⟩, hw.2.2.2.2,
    fun k x y t ↦ westervelt2D_conservationLaw 1 1 1 F (fun _ _ ↦ 0) (harmonicPoly2D k)
      westervelt2DNonlinearWitness hF hw.1 hϕs (isSmoothRT_harmonicPoly2D k)
      (hϕh x y) (harmonicPoly2D_laplacian_eq_zero k x y) (hw.2.2.2.2 x y t), ?_⟩
  rw [linearIndependent_iff']
  intro s c hsum k hk
  have hpt_val : ∀ x y, westervelt2DNonlinearWitness x y 0 -
      westervelt2DNonlinearWitness x y 0 ^ 2 = derivT2 westervelt2DNonlinearWitness x y 0 :=
    fun x y ↦ by
      have hlin : HasDerivAt (fun t' : ℝ ↦ x + y - t') (-1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (x + y)).fun_sub (hasDerivAt_id' 0)
      have hd := (hasDerivAt_logistic (x + y - 0)).comp 0 hlin
      symm; rw [derivT2_def]
      exact hd.deriv.trans (by dsimp [westervelt2DNonlinearWitness]; ring)
  have hfac : ∀ x, 2 * westervelt2DNonlinearWitness x 0 0 *
      (2 - westervelt2DNonlinearWitness x 0 0) ≠ 0 := fun x ↦ by
    have hpos : 0 < westervelt2DNonlinearWitness x 0 0 := inv_pos.mpr (logistic_pos (x + 0 - 0))
    have hlt : westervelt2DNonlinearWitness x 0 0 < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (x + 0 - 0)])
    nlinarith
  refine linearIndependent_fin_pow_helper s c (fun x ↦ ?_) k hk
  have h0 := congrFun (congrFun (congrFun hsum x) 0) 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    westervelt2DDensityT_apply, zero_add, zero_mul, harmonicPoly2D_zero_y] at h0
  have hprod : -(2 * westervelt2DNonlinearWitness x 0 0 *
      (2 - westervelt2DNonlinearWitness x 0 0)) * ∑ j ∈ s, c j * x ^ j = 0 := by
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h0
    rw [zero_sub, ← hpt_val x 0]; dsimp [F]; ring
  exact (mul_eq_zero.mp hprod).resolve_left (neg_ne_zero.mpr (hfac x))

/-- `n`-dimensional nonlinear traveling-wave witness `(1 + exp (x 0 - t))⁻¹` for `1 ≤ n`. -/
@[expose] noncomputable def westerveltNDNonlinearWitness {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (1 + Real.exp (x ⟨0, hn⟩ - t))⁻¹

/-- Infinite linearly independent conservation-law family on `westerveltNDNonlinearWitness` for
all `n ≥ 2` (`(\ref{Westervelt_nD})`, `(\ref{CLs_Westervelt_nD})`). -/
theorem exists_infinite_westerveltND_nonlinear_conservationLaws {n : ℕ} (hn : 2 ≤ n) :
    ∃ (α β c : ℝ) (F : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
      (ϕ ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      α ≠ 0 ∧ β ≠ 0 ∧ c ≠ 0 ∧
      ContDiff ℝ 2 F ∧ deriv (deriv F) 0 ≠ 0 ∧ IsSmoothNDT 3 p ∧
      derivTn p 0 0 ≠ 0 ∧ derivTTTn p 0 0 ≠ 0 ∧
      (∀ k, ContDiff ℝ 2 (ϕ k) ∧ ContDiff ℝ 2 (ψ k)) ∧
      (∀ k x, InnerProductSpace.HarmonicAt (ϕ k) x ∧ InnerProductSpace.HarmonicAt (ψ k) x) ∧
      (∀ x t, IsWesterveltNDSol α β c F p x t) ∧
      (∀ k x t, IsConservationLawNDT (westerveltNDDensityT α F (ϕ k) (ψ k) p)
        (westerveltNDFluxX β c (ϕ k) (ψ k) p) x t) ∧
      LinearIndependent ℝ (fun k : ℕ ↦ westerveltNDDensityT α F (ϕ k) (ψ k) p) := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  let i₀ : Fin n := ⟨0, hn1⟩
  let p := westerveltNDNonlinearWitness hn1
  let F : ℝ → ℝ := fun s ↦ 3 * s - 2 * s ^ 2
  have hF : ContDiff ℝ 2 F :=
    (contDiff_const.mul contDiff_id).sub (contDiff_const.mul (contDiff_id.pow 2))
  have hp : IsSmoothNDT 3 p := by
    rw [isSmoothNDT_iff]
    exact (logistic_contDiff 3).comp
      (((EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff.comp contDiff_fst).sub contDiff_snd)
  have hpt : ∀ x t, derivTn p x t = p x t - p x t ^ 2 := fun x t ↦ by
    have hlin : HasDerivAt (fun t' : ℝ ↦ x i₀ - t') (-1) t := by
      simpa using (hasDerivAt_const t (x i₀)).fun_sub (hasDerivAt_id' t)
    have hd := (hasDerivAt_logistic (x i₀ - t)).comp t hlin
    rw [derivTn_def]; exact hd.deriv.trans (by dsimp [p, westerveltNDNonlinearWitness]; ring)
  have hpt_eq : derivTn p = fun x t ↦ p x t - p x t ^ 2 := funext fun x ↦ funext (hpt x)
  have hptt : ∀ x t, derivTTn p x t = (1 - 2 * p x t) * derivTn p x t := fun x t ↦ by
    have hp_t : DifferentiableAt ℝ (fun t' ↦ p x t') t :=
      (hp.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) t
    have hd := hp_t.hasDerivAt.fun_sub (hp_t.hasDerivAt.pow 2)
    change HasDerivAt (fun t' ↦ p x t' - p x t' ^ 2) _ t at hd
    rw [derivTTn_def, hpt_eq, derivTn_def, hd.deriv, ← derivTn_def, hpt]; ring
  have hptt_fn : derivTTn p = fun x t ↦ (1 - 2 * p x t) * (p x t - p x t ^ 2) :=
    funext fun x ↦ funext fun t ↦ by rw [hptt, hpt]
  have hpttt0 : derivTTTn p 0 0 = -(1 / 8) := by
    have hpt_at : HasDerivAt (fun t' ↦ p 0 t') (p 0 0 - p 0 0 ^ 2) 0 := by
      have hd : DifferentiableAt ℝ (fun t' ↦ p 0 t') 0 :=
        ((logistic_contDiff 3).comp ((contDiff_const (c := (0 : ℝ))).sub contDiff_id)
          ).differentiable (by decide) 0
      rw [← hpt 0 0, derivTn_def]; exact hd.hasDerivAt
    have h1 : HasDerivAt (fun t' ↦ 1 - 2 * p 0 t') (-2 * (p 0 0 - p 0 0 ^ 2)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hpt_at.const_mul 2)
    have h2 : HasDerivAt (fun t' ↦ p 0 t' - p 0 t' ^ 2)
        ((1 - 2 * p 0 0) * (p 0 0 - p 0 0 ^ 2)) 0 := by
      convert hpt_at.fun_sub (hpt_at.pow 2) using 1; ring
    rw [derivTTTn_def, hptt_fn, derivTn_def, (h1.fun_mul h2).deriv]
    simp [p, westerveltNDNonlinearWitness]; norm_num
  have hpx : ∀ i : Fin n, ∀ x t,
      derivXn i p x t = if i = i₀ then -(p x t - p x t ^ 2) else 0 := fun i x t ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add x
    have hp_x : DifferentiableAt ℝ (fun y ↦ p y t)
        (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) :=
      (hp.comp (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable (by decide) _
    have hf := hp_x.hasFDerivAt.comp_hasDerivAt 0 hc
    simp only [zero_smul, add_zero] at hf
    rw [derivXn_def, ← hf.deriv]
    change deriv (fun s : ℝ ↦ p (x + s • EuclideanSpace.single i 1) t) 0 = _
    split_ifs with hi
    · have heval : (fun s : ℝ ↦ p (x + s • EuclideanSpace.single i 1) t) =
          fun s : ℝ ↦ (1 + Real.exp (x i₀ + s - t))⁻¹ := by
        ext s; simp [p, westerveltNDNonlinearWitness, i₀, hi]
      have hlin : HasDerivAt (fun s : ℝ ↦ x i₀ + s - t) 1 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x i₀)).sub_const t
      have hd_log := (hasDerivAt_logistic (x i₀ + 0 - t)).comp 0 hlin
      change HasDerivAt (fun s : ℝ ↦ (1 + Real.exp (x i₀ + s - t))⁻¹) _ 0 at hd_log
      rw [heval, hd_log.deriv]; simp [p, westerveltNDNonlinearWitness, i₀]
    · have heval : (fun s : ℝ ↦ p (x + s • EuclideanSpace.single i 1) t) = fun _ ↦ p x t := by
        ext s; simp [p, westerveltNDNonlinearWitness, (Ne.symm hi : (⟨0, hn1⟩ : Fin n) ≠ i)]
      rw [heval, deriv_const]
  have hpxx : ∀ i : Fin n, ∀ x t,
      derivXXn i p x t = if i = i₀ then derivTTn p x t else 0 := fun i x t ↦ by
    rw [derivXXn_def]
    split_ifs with hi
    · have hpx_eq : derivXn i p = fun y s ↦ -(p y s - p y s ^ 2) :=
        funext fun y ↦ funext fun s ↦ by simp [hpx, hi]
      have hc : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_add x
      have hdiff : DifferentiableAt ℝ (fun y ↦ -(p y t - p y t ^ 2))
          (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
        have hp_x : DifferentiableAt ℝ (fun y ↦ p y t)
            (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) :=
          (hp.comp (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable (by decide) _
        exact (hp_x.sub (hp_x.pow 2)).neg
      have hf := hdiff.hasFDerivAt.comp_hasDerivAt 0 hc
      simp only [zero_smul, add_zero] at hf
      have heval : (fun s : ℝ ↦ -(p (x + s • EuclideanSpace.single i 1) t -
            p (x + s • EuclideanSpace.single i 1) t ^ 2)) =
          fun s : ℝ ↦ -((1 + Real.exp (x i₀ + s - t))⁻¹ -
            (1 + Real.exp (x i₀ + s - t))⁻¹ ^ 2) := by
        ext s; simp [p, westerveltNDNonlinearWitness, i₀, hi]
      have hlin : HasDerivAt (fun s : ℝ ↦ x i₀ + s - t) 1 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x i₀)).sub_const t
      have hd2 := (deriv_logistic_second (x i₀ + 0 - t)).comp 0 hlin
      change HasDerivAt (fun s : ℝ ↦ -((1 + Real.exp (x i₀ + s - t))⁻¹ -
        (1 + Real.exp (x i₀ + s - t))⁻¹ ^ 2)) _ 0 at hd2
      rw [hpx_eq, derivXn_def, ← hf.deriv]
      change deriv (fun s : ℝ ↦ -(p (x + s • EuclideanSpace.single i 1) t -
        p (x + s • EuclideanSpace.single i 1) t ^ 2)) 0 = _
      rw [heval, hd2.deriv, hptt, hpt]; simp [p, westerveltNDNonlinearWitness, i₀]
    · have hpx_eq : derivXn i p = fun _ _ ↦ 0 := funext fun y ↦ funext fun s ↦ by simp [hpx, hi]
      rw [hpx_eq, derivXn_def]; simp
  have hlap : ∀ x t, laplacianXn p x t = derivTTn p x t := fun x t ↦ by
    have hx : ContDiff ℝ 2 (fun y ↦ p y t) :=
      (hp.comp (contDiff_id.prodMk contDiff_const)).of_le (by decide)
    rw [laplacianXn_eq_sum_derivXXn hx.contDiffAt]
    simp only [hpxx, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hlap_eq : laplacianXn p = derivTTn p := funext fun x ↦ funext (hlap x)
  have hsol : ∀ x t, IsWesterveltNDSol 1 1 1 F p x t := fun x t ↦ by
    rw [isWesterveltNDSol_iff, hlap, hlap_eq, ← derivTTTn_def]
    have hFp : (fun y s ↦ F (p y s)) = fun y s ↦ p y s + 2 * derivTn p y s :=
      funext fun y ↦ funext fun s ↦ by rw [hpt]; dsimp [F]; ring
    have hp_t : IsSmoothRT 3 (fun _ t' ↦ p x t') := by
      rw [isSmoothRT_iff]; exact (logistic_contDiff 3).comp (contDiff_const.sub contDiff_snd)
    have h1 : ∀ s, derivTn (fun y u ↦ p y u + 2 * derivTn p y u) x s =
        derivTn p x s + 2 * derivTTn p x s := fun s ↦ by
      have hd1 := hp_t.differentiableAt_t (by decide) 0 s
      have hd2 := (hp_t.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_t
        (by decide) 0 s
      have h' := hd1.hasDerivAt.fun_add (hd2.hasDerivAt.const_mul 2)
      change HasDerivAt (fun t' ↦ p x t' + 2 * derivTn p x t')
        (derivTn p x s + 2 * derivTTn p x s) s at h'
      rw [derivTn_def, h'.deriv]
    have hfun : (fun s ↦ derivTn (fun y u ↦ p y u + 2 * derivTn p y u) x s) =
        fun s ↦ derivTn p x s + 2 * derivTTn p x s := funext h1
    have hd2 := (hp_t.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_t
      (by decide) 0 t
    have hd3 := ((hp_t.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).smooth_derivT
      (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t le_rfl 0 t
    have h'' := hd2.hasDerivAt.fun_add (hd3.hasDerivAt.const_mul 2)
    change HasDerivAt (fun s ↦ derivTn p x s + 2 * derivTTn p x s)
      (derivTTn p x t + 2 * derivTTTn p x t) t at h''
    rw [hFp, derivTTn_def, derivTn_def, hfun, h''.deriv]; ring
  refine ⟨1, 1, 1, F, p, fun _ _ ↦ 0, harmonicPolyND hn,
    one_ne_zero, one_ne_zero, one_ne_zero, hF,
    quadratic_deriv_deriv_ne_zero 3 two_ne_zero, hp,
    by rw [hpt]; simp [p, westerveltNDNonlinearWitness]; norm_num,
    by rw [hpttt0]; norm_num,
    fun k ↦ ⟨contDiff_const, contDiff_harmonicPolyND hn k⟩,
    fun k x ↦ ⟨InnerProductSpace.harmonicAt_const (0 : ℝ), harmonicAt_harmonicPolyND hn k x⟩,
    hsol, fun k x t ↦ westerveltND_conservationLaw 1 1 1 F (fun _ ↦ 0) (harmonicPolyND hn k) p hF
      hp contDiff_const (contDiff_harmonicPolyND hn k) (InnerProductSpace.harmonicAt_const (0 : ℝ))
      (harmonicAt_harmonicPolyND hn k x) (hsol x t), ?_⟩
  rw [linearIndependent_iff']
  intro s c hsum k hk
  refine linearIndependent_fin_pow_helper s c (fun x ↦ ?_) k hk
  let vx : EuclideanSpace ℝ (Fin n) := x • EuclideanSpace.single i₀ (1 : ℝ)
  have hvx0 : vx ⟨0, by omega⟩ = x := by simp [vx, i₀]
  have hvx1 : vx ⟨1, by omega⟩ = 0 := by
    simp [vx, i₀, show (⟨1, by omega⟩ : Fin n) ≠ ⟨0, hn1⟩ by simp [Fin.ext_iff]]
  have h0 := congrFun (congrFun hsum vx) 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    westerveltNDDensityT_apply, zero_add, zero_mul, harmonicPolyND, hvx0, hvx1,
    harmonicPoly2D_zero_y] at h0
  have hfac : p vx 0 * (2 - p vx 0) ≠ 0 := by
    have hpos : 0 < p vx 0 := inv_pos.mpr (logistic_pos _)
    have hlt : p vx 0 < 1 := inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (vx i₀ - 0)])
    nlinarith
  have hprod : -(p vx 0 * (2 - p vx 0)) * ∑ j ∈ s, c j * x ^ j = 0 := by
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h0
    rw [hpt vx 0]; dsimp [F]; ring
  exact (mul_eq_zero.mp hprod).resolve_left (neg_ne_zero.mpr hfac)

/-- Infinite linearly independent conservation-law family on a 3D nonlinear Westervelt witness
`(\ref{Westervelt_3D})`. -/
theorem exists_infinite_westervelt3D_nonlinear_conservationLaws :
    ∃ (α β c : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ → ℝ → ℝ) (ϕ ψ : ℕ → ℝ → ℝ → ℝ → ℝ),
      α ≠ 0 ∧ β ≠ 0 ∧ c ≠ 0 ∧
      ContDiff ℝ 2 F ∧ deriv (deriv F) 0 ≠ 0 ∧ IsSmooth3DT 3 p ∧ derivT3 p 0 0 0 0 ≠ 0 ∧
      (∀ k, IsSmooth2DT 2 (ϕ k) ∧ IsSmooth2DT 2 (ψ k)) ∧
      (∀ k x y z, derivXX2 (ϕ k) x y z + derivYY2 (ϕ k) x y z + derivTT2 (ϕ k) x y z = 0 ∧
        derivXX2 (ψ k) x y z + derivYY2 (ψ k) x y z + derivTT2 (ψ k) x y z = 0) ∧
      (∀ x y z t, IsWestervelt3DSol α β c F p x y z t) ∧
      (∀ k x y z t, IsConservationLaw3DT (westervelt3DDensityT α F (ϕ k) (ψ k) p)
        (westervelt3DFluxX β c (ϕ k) (ψ k) p) (westervelt3DFluxY β c (ϕ k) (ψ k) p)
        (westervelt3DFluxZ β c (ϕ k) (ψ k) p) x y z t) ∧
      LinearIndependent ℝ (fun k : ℕ ↦ westervelt3DDensityT α F (ϕ k) (ψ k) p) := by
  let p : ℝ → ℝ → ℝ → ℝ → ℝ := fun x _ _ t ↦ (1 + Real.exp (x - t))⁻¹
  let F : ℝ → ℝ := fun s ↦ 3 * s - 2 * s ^ 2
  have hF : ContDiff ℝ 2 F :=
    (contDiff_const.mul contDiff_id).sub (contDiff_const.mul (contDiff_id.pow 2))
  have hp : IsSmooth3DT 3 p := by
    rw [isSmooth3DT_iff]; exact (logistic_contDiff 3).comp (contDiff_fst.sub contDiff_snd.snd.snd)
  have hpt : ∀ x y z t, derivT3 p x y z t = p x y z t - p x y z t ^ 2 := fun x y z t ↦ by
    have hlin : HasDerivAt (fun t' : ℝ ↦ x - t') (-1) t := by
      simpa using (hasDerivAt_const t x).fun_sub (hasDerivAt_id' t)
    have hd := (hasDerivAt_logistic (x - t)).comp t hlin
    rw [derivT3_def]; exact hd.deriv.trans (by dsimp [p]; ring)
  have hpx : ∀ x y z t, derivX3 p x y z t = -(p x y z t - p x y z t ^ 2) := fun x y z t ↦ by
    have hlin : HasDerivAt (fun x' : ℝ ↦ x' - t) 1 x := by
      simpa using (hasDerivAt_id' x).sub_const t
    have hd := (hasDerivAt_logistic (x - t)).comp x hlin
    change HasDerivAt (fun x' ↦ (1 + Real.exp (x' - t))⁻¹) _ x at hd
    rw [derivX3_def]
    change deriv (fun x' ↦ (1 + Real.exp (x' - t))⁻¹) x = _
    rw [hd.deriv]; dsimp [p]; ring
  have hptt : ∀ x y z t, derivTT3 p x y z t = (1 - 2 * p x y z t) * derivT3 p x y z t :=
    fun x y z t ↦ by
      have hp_t : DifferentiableAt ℝ (fun t' ↦ p x y z t') t :=
        ((logistic_contDiff 3).comp (contDiff_const.sub contDiff_id)).differentiable (by decide) t
      have hpt_eq : derivT3 p = fun x' y' z' t' ↦ p x' y' z' t' - p x' y' z' t' ^ 2 :=
        funext fun x' ↦ funext fun y' ↦ funext fun z' ↦ funext (hpt x' y' z')
      have hd := hp_t.hasDerivAt.fun_sub (hp_t.hasDerivAt.pow 2)
      change HasDerivAt (fun t' ↦ p x y z t' - p x y z t' ^ 2) _ t at hd
      rw [derivTT3_def, hpt_eq, derivT3_def, hd.deriv, ← derivT3_def, hpt]; ring
  have hpxx : ∀ x y z t, derivXX3 p x y z t = derivTT3 p x y z t := fun x y z t ↦ by
    have hp_x : DifferentiableAt ℝ (fun x' ↦ p x' y z t) x :=
      ((logistic_contDiff 3).comp (contDiff_id.sub contDiff_const)).differentiable (by decide) x
    have hpx_eq : derivX3 p = fun x' y' z' t' ↦ -(p x' y' z' t' - p x' y' z' t' ^ 2) :=
      funext fun x' ↦ funext fun y' ↦ funext fun z' ↦ funext (hpx x' y' z')
    have hd := (hp_x.hasDerivAt.fun_sub (hp_x.hasDerivAt.pow 2)).fun_neg
    change HasDerivAt (fun x' ↦ -(p x' y z t - p x' y z t ^ 2)) _ x at hd
    rw [derivXX3_def, hpx_eq, derivX3_def, hd.deriv, ← derivX3_def, hpx, hptt, hpt]; ring
  have hpyy : ∀ x y z t, derivYY3 p x y z t = 0 :=
    fun x y z t ↦ by simp [derivYY3_def, derivY3_def, p]
  have hpzz : ∀ x y z t, derivZZ3 p x y z t = 0 :=
    fun x y z t ↦ by simp [derivZZ3_def, derivZ3_def, p]
  have hsol : ∀ x y z t, IsWestervelt3DSol 1 1 1 F p x y z t := fun x y z t ↦ by
    rw [isWestervelt3DSol_iff]
    have hlap : (fun x' y' z' t' ↦
        derivXX3 p x' y' z' t' + derivYY3 p x' y' z' t' + derivZZ3 p x' y' z' t') =
        derivTT3 p := funext fun x' ↦ funext fun y' ↦ funext fun z' ↦ funext fun t' ↦ by
      rw [hpxx, hpyy, hpzz, add_zero, add_zero]
    have hFp : (fun x' y' z' t' ↦ F (p x' y' z' t')) =
        fun x' y' z' t' ↦ p x' y' z' t' + 2 * derivT3 p x' y' z' t' :=
      funext fun x' ↦ funext fun y' ↦ funext fun z' ↦ funext fun t' ↦ by rw [hpt]; dsimp [F]; ring
    have hp_t : IsSmoothRT 3 (fun _ t' ↦ p x y z t') := by
      rw [isSmoothRT_iff]; exact (logistic_contDiff 3).comp (contDiff_const.sub contDiff_snd)
    have h1 : ∀ t', derivT3 (fun x' y' z' s' ↦ p x' y' z' s' + 2 * derivT3 p x' y' z' s')
        x y z t' = derivT3 p x y z t' + 2 * derivTT3 p x y z t' := fun t' ↦ by
      have hd1 := hp_t.differentiableAt_t (by decide) 0 t'
      have hd2 := (hp_t.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_t
        (by decide) 0 t'
      have h' := hd1.hasDerivAt.fun_add (hd2.hasDerivAt.const_mul 2)
      change HasDerivAt (fun s' ↦ p x y z s' + 2 * derivT3 p x y z s')
        (derivT3 p x y z t' + 2 * derivTT3 p x y z t') t' at h'
      rw [derivT3_def, h'.deriv]
    have hfun : (fun t' ↦ derivT3 (fun x' y' z' s' ↦ p x' y' z' s' + 2 * derivT3 p x' y' z' s')
        x y z t') = fun t' ↦ derivT3 p x y z t' + 2 * derivTT3 p x y z t' := funext h1
    have hd2 := (hp_t.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_t
      (by decide) 0 t
    have hd3 := ((hp_t.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).smooth_derivT
      (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t le_rfl 0 t
    have h'' := hd2.hasDerivAt.fun_add (hd3.hasDerivAt.const_mul 2)
    change HasDerivAt (fun t' ↦ derivT3 p x y z t' + 2 * derivTT3 p x y z t')
      (derivTT3 p x y z t + 2 * derivTTT3 p x y z t) t at h''
    rw [hFp, hlap, ← derivTTT3_def, hpxx, hpyy, hpzz, derivTT3_def, derivT3_def, hfun, h''.deriv]
    ring
  have hϕs : IsSmooth2DT 2 (fun _ _ _ ↦ (0 : ℝ)) := by rw [isSmooth2DT_iff]; exact contDiff_const
  have hϕh : ∀ x y z, derivXX2 (fun _ _ _ ↦ (0 : ℝ)) x y z +
      derivYY2 (fun _ _ _ ↦ (0 : ℝ)) x y z + derivTT2 (fun _ _ _ ↦ (0 : ℝ)) x y z = 0 :=
    fun _ _ _ ↦ by simp [derivXX2_def, derivX2_def, derivYY2_def, derivY2_def, derivTT2_def,
      derivT2_def]
  refine ⟨1, 1, 1, F, p, fun _ _ _ _ ↦ 0, harmonicPoly3D,
    one_ne_zero, one_ne_zero, one_ne_zero, hF,
    quadratic_deriv_deriv_ne_zero 3 two_ne_zero, hp, by rw [hpt]; simp [p]; norm_num,
    fun k ↦ ⟨hϕs, isSmooth2DT_harmonicPoly3D k⟩,
    fun k x y z ↦ ⟨hϕh x y z, harmonicPoly3D_laplacian_eq_zero k x y z⟩, hsol,
    fun k x y z t ↦ westervelt3D_conservationLaw 1 1 1 F (fun _ _ _ ↦ 0) (harmonicPoly3D k) p hF hp
      hϕs (isSmooth2DT_harmonicPoly3D k) (hϕh x y z) (harmonicPoly3D_laplacian_eq_zero k x y z)
      (hsol x y z t), ?_⟩
  rw [linearIndependent_iff']
  intro s c hsum k hk
  refine linearIndependent_fin_pow_helper s c (fun x ↦ ?_) k hk
  have h0 := congrFun (congrFun (congrFun (congrFun hsum x) 0) 0) 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    westervelt3DDensityT_apply, zero_add, zero_mul, harmonicPoly3D, harmonicPoly2D_zero_y] at h0
  have hfac : p x 0 0 0 * (2 - p x 0 0 0) ≠ 0 := by
    have hpos : 0 < p x 0 0 0 := inv_pos.mpr (logistic_pos _)
    have hlt : p x 0 0 0 < 1 := inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (x - 0)])
    nlinarith
  have hprod : -(p x 0 0 0 * (2 - p x 0 0 0)) * ∑ j ∈ s, c j * x ^ j = 0 := by
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h0
    rw [hpt x 0 0 0]; dsimp [F]; ring
  exact (mul_eq_zero.mp hprod).resolve_left (neg_ne_zero.mpr hfac)

/-- Polynomial joint non-vacuity witness `p(r, t) = t - (1 / (1 + 2 m)) r²` solving BOTH radial
Westervelt formulations `IsRadialWesterveltSol m 1 1 1` (`(\ref{Westervelt_spherical-general})`,
Table 5) and `IsRadialWesterveltFSol m 1 1 (fun s ↦ -s + s²)`
(`(\ref{Westervelt_spherical-general_F})`, Table 6) for every `m` with `1 + 2 m ≠ 0` (covering
planar `m = 0`, cylindrical `m = 1/2`, and spherical `m = 1` geometries simultaneously). -/
theorem exists_nontrivial_westerveltRadialSol (m : ℝ) (hm : 1 + 2 * m ≠ 0) :
    ∃ p : ℝ → ℝ → ℝ,
      IsSmoothRT 3 p ∧ derivR p 1 1 ≠ 0 ∧ derivT p 1 1 ≠ 0 ∧
      (∀ r t, 0 < r → IsRadialWesterveltSol m 1 1 1 p r t) ∧
      (∀ r t, 0 < r → IsRadialWesterveltFSol m 1 1 (fun s ↦ -s + s ^ 2) p r t) := by
  let p : ℝ → ℝ → ℝ := fun r t ↦ t - (1 / (1 + 2 * m)) * r ^ 2
  have hp : IsSmoothRT 3 p := by
    rw [isSmoothRT_iff]
    exact contDiff_snd.sub (contDiff_const.mul (contDiff_fst.pow 2))
  have hpr : ∀ r t, derivR p r t = -(2 / (1 + 2 * m)) * r := fun r t ↦ by
    rw [derivR_def]
    exact (((hasDerivAt_const r t).sub ((hasDerivAt_pow 2 r).const_mul
      (1 / (1 + 2 * m)))).deriv).trans (by dsimp; ring)
  have hprr : ∀ r t, derivRR p r t = -(2 / (1 + 2 * m)) := fun r t ↦ by
    rw [derivRR_def, derivR_def, (funext fun r' ↦ hpr r' t)]
    exact (((hasDerivAt_id' r).const_mul (-(2 / (1 + 2 * m)))).deriv).trans (by ring)
  have hpt : ∀ r t, derivT p r t = 1 := fun r t ↦ by
    rw [derivT_def]; exact ((hasDerivAt_id' t).sub_const ((1 / (1 + 2 * m)) * r ^ 2)).deriv
  have hptt : ∀ r t, derivTT p r t = 0 := fun r t ↦ by
    rw [derivTT_def, derivT_def, (funext (hpt r) : derivT p r = fun _ ↦ 1), deriv_const]
  have hpttt : ∀ r t, derivTTT p r t = 0 := fun r t ↦ by simp [derivTTT_def, derivT_def, hptt]
  have hp2t : ∀ r t, derivT (fun r' t' ↦ p r' t' ^ 2) r t = 2 * p r t := fun r t ↦ by
    rw [derivT_def]
    exact (((hasDerivAt_id' t).sub_const ((1 / (1 + 2 * m)) * r ^ 2)).pow 2).deriv.trans
      (by simp [p])
  have hp2tt : ∀ r t, derivTT (fun r' t' ↦ p r' t' ^ 2) r t = 2 := fun r t ↦ by
    rw [derivTT_def, derivT_def, (funext (hp2t r))]
    exact (((hasDerivAt_id' t).sub_const ((1 / (1 + 2 * m)) * r ^ 2)).const_mul 2).deriv.trans
      (by ring)
  have hlap_t : ∀ r t, derivT (fun r' t' ↦ derivRR p r' t' + (2 * m / r') * derivR p r' t') r t =
      0 := fun r t ↦ by simp [derivT_def, hprr, hpr]
  have hsol : ∀ r t, 0 < r → IsRadialWesterveltSol m 1 1 1 p r t := fun r t hr ↦ by
    rw [isRadialWesterveltSol_iff, hprr, hpr, hptt, hp2tt, hpttt, hlap_t]
    field_simp [hr.ne', hm]; ring
  refine ⟨p, hp, ?_, ?_, hsol, fun r t hr ↦ ?_⟩
  · rw [hpr]; exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero two_ne_zero hm)) one_ne_zero
  · rw [hpt]; exact one_ne_zero
  · simpa [one_mul] using
      (isRadialWesterveltSol_iff_isRadialWesterveltFSol m 1 1 1 (hp.of_le (by decide)) r t).mp
        (hsol r t hr)

end

end Papers.arxiv_2512_13062
