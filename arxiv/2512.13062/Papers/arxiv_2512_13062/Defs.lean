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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Partial Derivative Operators and Conservation-Law Predicates

Defines partial derivative operators, `ContDiff`-based smoothness predicates, mixed-partial
symmetry theorems, and local conservation-law predicates for `(1 + 1)`-dimensional `(r, t)`,
`(2 + 1)`-dimensional `(x, y, t)`, `(3 + 1)`-dimensional `(x, y, z, t)`, and
`(n + 1)`-dimensional `EuclideanSpace ℝ (Fin n) × ℝ` domains.

## Main declarations

* `Papers.arxiv_2512_13062.derivR`, `derivT`, `derivRR`, `derivRT`, `derivTR`, `derivTT`,
  `derivTTT`, `derivRRT`, `derivRTT`, `derivTTR`: partial derivatives on `ℝ → ℝ → ℝ`.
* `Papers.arxiv_2512_13062.IsSmoothRT`: joint `ContDiff ℝ k` regularity on `ℝ × ℝ`.
* `Papers.arxiv_2512_13062.IsConservationLawRT`: local conservation law
  `derivR Tr r t + derivT Tt r t = 0`.
* `Papers.arxiv_2512_13062.derivX2`, `derivY2`, `derivT2`, `IsSmooth2DT`, `IsConservationLaw2DT`:
  `(2 + 1)`-dimensional operators and conservation laws.
* `Papers.arxiv_2512_13062.derivX3`, `derivY3`, `derivZ3`, `derivT3`, `IsSmooth3DT`,
  `IsConservationLaw3DT`: `(3 + 1)`-dimensional operators and conservation laws.
* `Papers.arxiv_2512_13062.derivTn`, `derivXn`, `laplacianXn`, `IsSmoothNDT`,
  `IsConservationLawNDT`: `(n + 1)`-dimensional operators and conservation laws.

## Source correspondence

* `arXiv:2512.13062` (`Hereman-Naz-OCNMP-Bluman-Issue-paper-17124-Dec23-2025.tex`), Equations
  `(\ref{conslaw})`, `(\ref{Dr-operator})`, `(\ref{Dt-operator})`,
  `(\ref{characteristics_equation_KZK})`, `(\ref{characteristics_equation_Westervelt_2D})`,
  `(\ref{Westervelt_3D})`, `(\ref{Westervelt_nD})`, `(\ref{laplacian-nD})`, and
  `(\ref{conditions_Westervelt_ndim})`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2512_13062

public section

/-! ### `(1 + 1)`-dimensional `(r, t)` partial derivatives and conservation laws -/

/-- First partial derivative `∂f / ∂r` on `ℝ × ℝ`. -/
@[expose] noncomputable def derivR (f : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun r' ↦ f r' t) r

/-- First partial derivative `∂f / ∂t` on `ℝ × ℝ`. -/
@[expose] noncomputable def derivT (f : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun t' ↦ f r t') t

/-- Second partial derivative `∂²f / ∂r²`. -/
@[expose] noncomputable def derivRR (f : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  derivR (derivR f) r t

/-- Mixed second partial derivative `∂²f / (∂r ∂t)`. -/
@[expose] noncomputable def derivRT (f : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  derivR (derivT f) r t

/-- Mixed second partial derivative `∂²f / (∂t ∂r)`. -/
@[expose] noncomputable def derivTR (f : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  derivT (derivR f) r t

/-- Second partial derivative `∂²f / ∂t²`. -/
@[expose] noncomputable def derivTT (f : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  derivT (derivT f) r t

/-- Third partial derivative `∂³f / ∂t³`. -/
@[expose] noncomputable def derivTTT (f : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  derivT (derivTT f) r t

/-- Mixed third partial derivative `∂³f / (∂r² ∂t)`. -/
@[expose] noncomputable def derivRRT (f : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  derivR (derivRT f) r t

/-- Mixed third partial derivative `∂³f / (∂r ∂t²)`. -/
@[expose] noncomputable def derivRTT (f : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  derivR (derivTT f) r t

/-- Mixed third partial derivative `∂³f / (∂t² ∂r)`. -/
@[expose] noncomputable def derivTTR (f : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  derivT (derivTR f) r t

theorem derivR_def (f : ℝ → ℝ → ℝ) (r t : ℝ) : derivR f r t = deriv (fun r' ↦ f r' t) r := rfl
theorem derivT_def (f : ℝ → ℝ → ℝ) (r t : ℝ) : derivT f r t = deriv (fun t' ↦ f r t') t := rfl
theorem derivRR_def (f : ℝ → ℝ → ℝ) (r t : ℝ) : derivRR f r t = derivR (derivR f) r t := rfl
theorem derivRT_def (f : ℝ → ℝ → ℝ) (r t : ℝ) : derivRT f r t = derivR (derivT f) r t := rfl
theorem derivTR_def (f : ℝ → ℝ → ℝ) (r t : ℝ) : derivTR f r t = derivT (derivR f) r t := rfl
theorem derivTT_def (f : ℝ → ℝ → ℝ) (r t : ℝ) : derivTT f r t = derivT (derivT f) r t := rfl
theorem derivTTT_def (f : ℝ → ℝ → ℝ) (r t : ℝ) : derivTTT f r t = derivT (derivTT f) r t := rfl
theorem derivRRT_def (f : ℝ → ℝ → ℝ) (r t : ℝ) : derivRRT f r t = derivR (derivRT f) r t := rfl
theorem derivRTT_def (f : ℝ → ℝ → ℝ) (r t : ℝ) : derivRTT f r t = derivR (derivTT f) r t := rfl
theorem derivTTR_def (f : ℝ → ℝ → ℝ) (r t : ℝ) : derivTTR f r t = derivT (derivTR f) r t := rfl

/-- Joint `ContDiff ℝ k` regularity of an `(r, t)`-dependent scalar field. -/
@[expose] def IsSmoothRT (k : ℕ∞) (f : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ k (Function.uncurry f)

theorem isSmoothRT_iff (k : ℕ∞) (f : ℝ → ℝ → ℝ) :
    IsSmoothRT k f ↔ ContDiff ℝ k (Function.uncurry f) :=
  Iff.rfl

theorem IsSmoothRT.of_le {k m : ℕ∞} {f : ℝ → ℝ → ℝ} (hf : IsSmoothRT k f) (hm : m ≤ k) :
    IsSmoothRT m f :=
  ContDiff.of_le hf (WithTop.coe_le_coe.mpr hm)

/-- Local conservation law `derivR Tr r t + derivT Tt r t = 0` at `(r, t)`. -/
@[expose] def IsConservationLawRT (Tr Tt : ℝ → ℝ → ℝ) (r t : ℝ) : Prop :=
  derivR Tr r t + derivT Tt r t = 0

@[simp]
theorem isConservationLawRT_iff (Tr Tt : ℝ → ℝ → ℝ) (r t : ℝ) :
    IsConservationLawRT Tr Tt r t ↔ derivR Tr r t + derivT Tt r t = 0 :=
  Iff.rfl

private lemma deriv_eq_fderiv_inl {f : ℝ → ℝ → ℝ} (hf : Differentiable ℝ (Function.uncurry f))
    (r t : ℝ) : derivR f r t = fderiv ℝ (Function.uncurry f) (r, t) (1, 0) := by
  have h1 : HasFDerivAt (fun r' : ℝ ↦ (r', t))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) r :=
    (hasFDerivAt_id r).prodMk (hasFDerivAt_const t r)
  have h2 : HasFDerivAt ((Function.uncurry f) ∘ fun r' : ℝ ↦ (r', t))
      ((fderiv ℝ (Function.uncurry f) (r, t)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) r :=
    (hf (r, t)).hasFDerivAt.comp r h1
  simpa [derivR_def, Function.comp_def] using h2.hasDerivAt.deriv

private lemma deriv_eq_fderiv_inr {f : ℝ → ℝ → ℝ} (hf : Differentiable ℝ (Function.uncurry f))
    (r t : ℝ) : derivT f r t = fderiv ℝ (Function.uncurry f) (r, t) (0, 1) := by
  have h1 : HasFDerivAt (fun t' : ℝ ↦ (r, t'))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
    (hasFDerivAt_const r t).prodMk (hasFDerivAt_id t)
  have h2 : HasFDerivAt ((Function.uncurry f) ∘ fun t' : ℝ ↦ (r, t'))
      ((fderiv ℝ (Function.uncurry f) (r, t)).comp
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) t :=
    (hf (r, t)).hasFDerivAt.comp t h1
  simpa [derivT_def, Function.comp_def] using h2.hasDerivAt.deriv

theorem IsSmoothRT.differentiableAt_r {k : ℕ∞} {f : ℝ → ℝ → ℝ} (hf : IsSmoothRT k f)
    (hk : 1 ≤ k) (r t : ℝ) : DifferentiableAt ℝ (fun r' ↦ f r' t) r := by
  have hd : Differentiable ℝ (Function.uncurry f) :=
    hf.differentiable (by exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hk).ne')
  exact (hd.comp (differentiable_id.prodMk (differentiable_const t))).differentiableAt

theorem IsSmoothRT.differentiableAt_t {k : ℕ∞} {f : ℝ → ℝ → ℝ} (hf : IsSmoothRT k f)
    (hk : 1 ≤ k) (r t : ℝ) : DifferentiableAt ℝ (fun t' ↦ f r t') t := by
  have hd : Differentiable ℝ (Function.uncurry f) :=
    hf.differentiable (by exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hk).ne')
  exact (hd.comp ((differentiable_const r).prodMk differentiable_id)).differentiableAt

theorem IsSmoothRT.smooth_derivR {k m : ℕ∞} {f : ℝ → ℝ → ℝ} (hf : IsSmoothRT k f)
    (hm : m + 1 ≤ k) : IsSmoothRT m (derivR f) := by
  have hk1 : 1 ≤ k := le_trans le_add_self hm
  have hd : Differentiable ℝ (Function.uncurry f) :=
    hf.differentiable (by exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hk1).ne')
  have heq : Function.uncurry (derivR f) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0) := by
    ext ⟨r, t⟩
    exact deriv_eq_fderiv_inl hd r t
  rw [isSmoothRT_iff, heq]
  exact ((hf.of_le (by exact_mod_cast hm)).fderiv_right le_rfl).clm_apply contDiff_const

theorem IsSmoothRT.smooth_derivT {k m : ℕ∞} {f : ℝ → ℝ → ℝ} (hf : IsSmoothRT k f)
    (hm : m + 1 ≤ k) : IsSmoothRT m (derivT f) := by
  have hk1 : 1 ≤ k := le_trans le_add_self hm
  have hd : Differentiable ℝ (Function.uncurry f) :=
    hf.differentiable (by exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hk1).ne')
  have heq : Function.uncurry (derivT f) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext ⟨r, t⟩
    exact deriv_eq_fderiv_inr hd r t
  rw [isSmoothRT_iff, heq]
  exact ((hf.of_le (by exact_mod_cast hm)).fderiv_right le_rfl).clm_apply contDiff_const

/-- Equality of mixed partial derivatives `derivRT f = derivTR f` for `C²` functions. -/
theorem IsSmoothRT.derivRT_eq_derivTR {k : ℕ∞} {f : ℝ → ℝ → ℝ} (hf : IsSmoothRT k f) (hk : 2 ≤ k)
    (r t : ℝ) : derivRT f r t = derivTR f r t := by
  have hd : Differentiable ℝ (Function.uncurry f) :=
    hf.differentiable (by exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 2) hk).ne')
  have h11 : (1 : ℕ∞) + 1 ≤ k := le_trans (by decide : (1 : ℕ∞) + 1 ≤ 2) hk
  have hdt : Differentiable ℝ (Function.uncurry (derivT f)) :=
    (hf.smooth_derivT h11).differentiable (by decide)
  have hdr : Differentiable ℝ (Function.uncurry (derivR f)) :=
    (hf.smooth_derivR h11).differentiable (by decide)
  rw [derivRT_def, deriv_eq_fderiv_inl hdt, derivTR_def, deriv_eq_fderiv_inr hdr]
  have heq1 : Function.uncurry (derivT f) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext ⟨r', t'⟩; exact deriv_eq_fderiv_inr hd r' t'
  have heq2 : Function.uncurry (derivR f) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0) := by
    ext ⟨r', t'⟩; exact deriv_eq_fderiv_inl hd r' t'
  rw [heq1, heq2]
  have hmin : minSmoothness ℝ 2 ≤ (k : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr hk
  exact TauCeti.fderiv_fderiv_apply_comm hf.contDiffAt hmin (0, 1) (1, 0)

/-- Equality of mixed third partials `derivRRT f = derivR (derivTR f)` for `C³` functions. -/
theorem IsSmoothRT.derivRRT_eq_derivR_derivTR {k : ℕ∞} {f : ℝ → ℝ → ℝ} (hf : IsSmoothRT k f)
    (hk : 3 ≤ k) (r t : ℝ) : derivRRT f r t = derivR (derivTR f) r t := by
  have hfun : derivRT f = derivTR f := by
    ext r' t'; exact hf.derivRT_eq_derivTR (le_trans (by decide : (2 : ℕ∞) ≤ 3) hk) r' t'
  rw [derivRRT_def, hfun]

/-- Equality of mixed third partials `derivRTT f = derivTTR f` for `C³` functions. -/
theorem IsSmoothRT.derivRTT_eq_derivTTR {k : ℕ∞} {f : ℝ → ℝ → ℝ} (hf : IsSmoothRT k f)
    (hk : 3 ≤ k) (r t : ℝ) : derivRTT f r t = derivTTR f r t := by
  have hft : IsSmoothRT 2 (derivT f) :=
    hf.smooth_derivT (le_trans (by decide : (2 : ℕ∞) + 1 ≤ 3) hk)
  have hfun : derivRT f = derivTR f := by
    ext r' t'; exact hf.derivRT_eq_derivTR (le_trans (by decide : (2 : ℕ∞) ≤ 3) hk) r' t'
  calc
    derivRTT f r t = derivRT (derivT f) r t := rfl
    _ = derivTR (derivT f) r t := hft.derivRT_eq_derivTR le_rfl r t
    _ = derivT (derivRT f) r t := rfl
    _ = derivTTR f r t := by rw [hfun, derivTTR_def]

/-! ### Algebraic and chain-rule identities for `derivR` and `derivT` -/

theorem derivR_const (c r t : ℝ) : derivR (fun _ _ ↦ c) r t = 0 := deriv_const r c
theorem derivR_id_r (r t : ℝ) : derivR (fun r' _ ↦ r') r t = 1 := deriv_id r
theorem derivR_id_t (r t : ℝ) : derivR (fun _ t' ↦ t') r t = 0 := deriv_const r t
theorem derivT_const (c r t : ℝ) : derivT (fun _ _ ↦ c) r t = 0 := deriv_const t c
theorem derivT_id_r (r t : ℝ) : derivT (fun r' _ ↦ r') r t = 0 := deriv_const t r
theorem derivT_id_t (r t : ℝ) : derivT (fun _ t' ↦ t') r t = 1 := deriv_id t

theorem derivR_add {f g : ℝ → ℝ → ℝ} {r t : ℝ} (hf : DifferentiableAt ℝ (fun r' ↦ f r' t) r)
    (hg : DifferentiableAt ℝ (fun r' ↦ g r' t) r) :
    derivR (fun r' t' ↦ f r' t' + g r' t') r t = derivR f r t + derivR g r t :=
  deriv_add hf hg

theorem derivR_sub {f g : ℝ → ℝ → ℝ} {r t : ℝ} (hf : DifferentiableAt ℝ (fun r' ↦ f r' t) r)
    (hg : DifferentiableAt ℝ (fun r' ↦ g r' t) r) :
    derivR (fun r' t' ↦ f r' t' - g r' t') r t = derivR f r t - derivR g r t :=
  deriv_sub hf hg

theorem derivR_neg (f : ℝ → ℝ → ℝ) (r t : ℝ) :
    derivR (fun r' t' ↦ -f r' t') r t = -derivR f r t :=
  deriv.neg

theorem derivR_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) (r t : ℝ) :
    derivR (fun r' t' ↦ c * f r' t') r t = c * derivR f r t :=
  deriv_const_mul_field c

theorem derivR_mul {f g : ℝ → ℝ → ℝ} {r t : ℝ} (hf : DifferentiableAt ℝ (fun r' ↦ f r' t) r)
    (hg : DifferentiableAt ℝ (fun r' ↦ g r' t) r) :
    derivR (fun r' t' ↦ f r' t' * g r' t') r t = derivR f r t * g r t + f r t * derivR g r t :=
  deriv_mul hf hg

theorem derivR_pow {f : ℝ → ℝ → ℝ} {r t : ℝ} (hf : DifferentiableAt ℝ (fun r' ↦ f r' t) r)
    (n : ℕ) : derivR (fun r' t' ↦ f r' t' ^ n) r t = (n : ℝ) * f r t ^ (n - 1) * derivR f r t :=
  (hf.hasDerivAt.pow n).deriv

theorem derivT_add {f g : ℝ → ℝ → ℝ} {r t : ℝ} (hf : DifferentiableAt ℝ (fun t' ↦ f r t') t)
    (hg : DifferentiableAt ℝ (fun t' ↦ g r t') t) :
    derivT (fun r' t' ↦ f r' t' + g r' t') r t = derivT f r t + derivT g r t :=
  deriv_add hf hg

theorem derivT_sub {f g : ℝ → ℝ → ℝ} {r t : ℝ} (hf : DifferentiableAt ℝ (fun t' ↦ f r t') t)
    (hg : DifferentiableAt ℝ (fun t' ↦ g r t') t) :
    derivT (fun r' t' ↦ f r' t' - g r' t') r t = derivT f r t - derivT g r t :=
  deriv_sub hf hg

theorem derivT_neg (f : ℝ → ℝ → ℝ) (r t : ℝ) :
    derivT (fun r' t' ↦ -f r' t') r t = -derivT f r t :=
  deriv.neg

theorem derivT_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) (r t : ℝ) :
    derivT (fun r' t' ↦ c * f r' t') r t = c * derivT f r t :=
  deriv_const_mul_field c

theorem derivT_mul {f g : ℝ → ℝ → ℝ} {r t : ℝ} (hf : DifferentiableAt ℝ (fun t' ↦ f r t') t)
    (hg : DifferentiableAt ℝ (fun t' ↦ g r t') t) :
    derivT (fun r' t' ↦ f r' t' * g r' t') r t = derivT f r t * g r t + f r t * derivT g r t :=
  deriv_mul hf hg

theorem derivT_pow {f : ℝ → ℝ → ℝ} {r t : ℝ} (hf : DifferentiableAt ℝ (fun t' ↦ f r t') t)
    (n : ℕ) : derivT (fun r' t' ↦ f r' t' ^ n) r t = (n : ℝ) * f r t ^ (n - 1) * derivT f r t :=
  (hf.hasDerivAt.pow n).deriv

theorem derivT_comp {g : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {r t : ℝ}
    (hg : DifferentiableAt ℝ g (f r t)) (hf : DifferentiableAt ℝ (fun t' ↦ f r t') t) :
    derivT (fun r' t' ↦ g (f r' t')) r t = deriv g (f r t) * derivT f r t :=
  deriv_comp t hg hf

theorem derivR_comp {g : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {r t : ℝ}
    (hg : DifferentiableAt ℝ g (f r t)) (hf : DifferentiableAt ℝ (fun r' ↦ f r' t) r) :
    derivR (fun r' t' ↦ g (f r' t')) r t = deriv g (f r t) * derivR f r t :=
  deriv_comp r hg hf

theorem derivR_rpow_const {r t a : ℝ} (hr : 0 < r) :
    derivR (fun r' _ ↦ r' ^ a) r t = a * r ^ (a - 1) := by
  rw [derivR_def]
  exact (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).deriv

theorem derivT_rpow_const {f : ℝ → ℝ → ℝ} {r t a : ℝ}
    (hf : DifferentiableAt ℝ (fun t' ↦ f r t') t) (hpos : 0 < f r t) :
    derivT (fun r' t' ↦ f r' t' ^ a) r t = a * f r t ^ (a - 1) * derivT f r t := by
  rw [derivT_def]
  exact ((Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp t hf.hasDerivAt).deriv

theorem derivR_log {r t : ℝ} (hr : r ≠ 0) :
    derivR (fun r' _ ↦ Real.log r') r t = r⁻¹ := by
  rw [derivR_def]
  exact (Real.hasDerivAt_log hr).deriv

theorem derivTT_comp {g : ℝ → ℝ} {f : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hf : IsSmoothRT 2 f)
    (r t : ℝ) :
    derivTT (fun r' t' ↦ g (f r' t')) r t =
      deriv (deriv g) (f r t) * derivT f r t ^ 2 + deriv g (f r t) * derivTT f r t := by
  have h1 : ∀ t', derivT (fun r' s ↦ g (f r' s)) r t' =
      deriv g (f r t') * derivT f r t' := fun t' ↦
    derivT_comp ((hg.differentiable (by decide)).differentiableAt)
      (hf.differentiableAt_t (by decide) r t')
  have hfun : (fun t' ↦ derivT (fun r' s ↦ g (f r' s)) r t') =
      fun t' ↦ deriv g (f r t') * derivT f r t' := funext h1
  rw [derivTT_def, derivT_def, hfun]
  have hg1 : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hdg : DifferentiableAt ℝ (fun t' ↦ deriv g (f r t')) t :=
    ((hg1.differentiable (by decide)).differentiableAt).comp t
      (hf.differentiableAt_t (by decide) r t)
  have hft : IsSmoothRT 1 (derivT f) :=
    hf.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)
  have hdft : DifferentiableAt ℝ (fun t' ↦ derivT f r t') t := hft.differentiableAt_t le_rfl r t
  have hcomp : deriv (fun t' ↦ deriv g (f r t')) t = deriv (deriv g) (f r t) * derivT f r t :=
    (((hg1.differentiable (by decide)).differentiableAt.hasDerivAt).comp t
      (hf.differentiableAt_t (by decide) r t).hasDerivAt).deriv
  rw [deriv_fun_mul hdg hdft, hcomp]
  change deriv (deriv g) (f r t) * derivT f r t * derivT f r t +
    deriv g (f r t) * derivTT f r t = _
  ring

/-! ### `(2 + 1)`-dimensional `(x, y, t)` operators and conservation laws -/

/-- Partial derivative `∂f / ∂x` on `ℝ × ℝ × ℝ`. -/
@[expose] noncomputable def derivX2 (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun x' ↦ f x' y t) x

/-- Partial derivative `∂f / ∂y` on `ℝ × ℝ × ℝ`. -/
@[expose] noncomputable def derivY2 (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun y' ↦ f x y' t) y

/-- Partial derivative `∂f / ∂t` on `ℝ × ℝ × ℝ`. -/
@[expose] noncomputable def derivT2 (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun t' ↦ f x y t') t

/-- Second partial `∂²f / ∂x²`. -/
@[expose] noncomputable def derivXX2 (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  derivX2 (derivX2 f) x y t

/-- Second partial `∂²f / ∂y²`. -/
@[expose] noncomputable def derivYY2 (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  derivY2 (derivY2 f) x y t

/-- Second partial `∂²f / ∂t²`. -/
@[expose] noncomputable def derivTT2 (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  derivT2 (derivT2 f) x y t

/-- Third partial `∂³f / ∂t³`. -/
@[expose] noncomputable def derivTTT2 (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  derivT2 (derivTT2 f) x y t

/-- Mixed partial `∂²f / (∂t ∂x)`. -/
@[expose] noncomputable def derivTX2 (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  derivT2 (derivX2 f) x y t

/-- Mixed partial `∂²f / (∂t ∂y)`. -/
@[expose] noncomputable def derivTY2 (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  derivT2 (derivY2 f) x y t

/-- Mixed partial `∂³f / (∂t ∂x²)`. -/
@[expose] noncomputable def derivTXX2 (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  derivT2 (derivXX2 f) x y t

/-- Mixed partial `∂³f / (∂t ∂y²)`. -/
@[expose] noncomputable def derivTYY2 (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  derivT2 (derivYY2 f) x y t

/-- Joint `ContDiff ℝ k` regularity on `(x, y, t)`. -/
@[expose] def IsSmooth2DT (k : ℕ∞) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ k (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)

/-- Local conservation law `derivT2 Tt + derivX2 Tx + derivY2 Ty = 0` in 2+1D. -/
@[expose] def IsConservationLaw2DT (Tt Tx Ty : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Prop :=
  derivT2 Tt x y t + derivX2 Tx x y t + derivY2 Ty x y t = 0

@[simp]
theorem isConservationLaw2DT_iff (Tt Tx Ty : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    IsConservationLaw2DT Tt Tx Ty x y t ↔
      derivT2 Tt x y t + derivX2 Tx x y t + derivY2 Ty x y t = 0 :=
  Iff.rfl

/-! ### `(3 + 1)`-dimensional `(x, y, z, t)` operators and conservation laws -/

/-- Partial derivative `∂f / ∂x` on `ℝ × ℝ × ℝ × ℝ`. -/
@[expose] noncomputable def derivX3 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  deriv (fun x' ↦ f x' y z t) x

/-- Partial derivative `∂f / ∂y` on `ℝ × ℝ × ℝ × ℝ`. -/
@[expose] noncomputable def derivY3 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  deriv (fun y' ↦ f x y' z t) y

/-- Partial derivative `∂f / ∂z` on `ℝ × ℝ × ℝ × ℝ`. -/
@[expose] noncomputable def derivZ3 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  deriv (fun z' ↦ f x y z' t) z

/-- Partial derivative `∂f / ∂t` on `ℝ × ℝ × ℝ × ℝ`. -/
@[expose] noncomputable def derivT3 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  deriv (fun t' ↦ f x y z t') t

/-- Second partial `∂²f / ∂x²`. -/
@[expose] noncomputable def derivXX3 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  derivX3 (derivX3 f) x y z t

/-- Second partial `∂²f / ∂y²`. -/
@[expose] noncomputable def derivYY3 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  derivY3 (derivY3 f) x y z t

/-- Second partial `∂²f / ∂z²`. -/
@[expose] noncomputable def derivZZ3 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  derivZ3 (derivZ3 f) x y z t

/-- Second partial `∂²f / ∂t²`. -/
@[expose] noncomputable def derivTT3 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  derivT3 (derivT3 f) x y z t

/-- Third partial `∂³f / ∂t³`. -/
@[expose] noncomputable def derivTTT3 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  derivT3 (derivTT3 f) x y z t

/-- Mixed partial `∂²f / (∂z ∂t)`. -/
@[expose] noncomputable def derivZT3 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  derivZ3 (derivT3 f) x y z t

/-- Mixed partial `∂²f / (∂t ∂z)`. -/
@[expose] noncomputable def derivTZ3 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  derivT3 (derivZ3 f) x y z t

/-- Mixed partial `∂²f / (∂t ∂x)`. -/
@[expose] noncomputable def derivTX3 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  derivT3 (derivX3 f) x y z t

/-- Mixed partial `∂²f / (∂t ∂y)`. -/
@[expose] noncomputable def derivTY3 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  derivT3 (derivY3 f) x y z t

/-- Mixed partial `∂³f / (∂t ∂x²)`. -/
@[expose] noncomputable def derivTXX3 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  derivT3 (derivXX3 f) x y z t

/-- Mixed partial `∂³f / (∂t ∂y²)`. -/
@[expose] noncomputable def derivTYY3 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  derivT3 (derivYY3 f) x y z t

/-- Mixed partial `∂³f / (∂t ∂z²)`. -/
@[expose] noncomputable def derivTZZ3 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  derivT3 (derivZZ3 f) x y z t

/-- Joint `ContDiff ℝ k` regularity on `(x, y, z, t)`. -/
@[expose] def IsSmooth3DT (k : ℕ∞) (f : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ k (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- Local conservation law `derivT3 Tt + derivX3 Tx + derivY3 Ty + derivZ3 Tz = 0` in 3+1D. -/
@[expose] def IsConservationLaw3DT (Tt Tx Ty Tz : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : Prop :=
  derivT3 Tt x y z t + derivX3 Tx x y z t + derivY3 Ty x y z t + derivZ3 Tz x y z t = 0

@[simp]
theorem isConservationLaw3DT_iff (Tt Tx Ty Tz : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    IsConservationLaw3DT Tt Tx Ty Tz x y z t ↔
      derivT3 Tt x y z t + derivX3 Tx x y z t + derivY3 Ty x y z t + derivZ3 Tz x y z t = 0 :=
  Iff.rfl

/-! ### `(n + 1)`-dimensional Euclidean operators and conservation laws -/

/-- Time derivative `∂f / ∂t` on `EuclideanSpace ℝ (Fin n) × ℝ`. -/
@[expose] noncomputable def derivTn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  deriv (fun t' ↦ f x t') t

/-- Second time derivative `∂²f / ∂t²` on `EuclideanSpace ℝ (Fin n) × ℝ`. -/
@[expose] noncomputable def derivTTn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  derivTn (derivTn f) x t

/-- Third time derivative `∂³f / ∂t³` on `EuclideanSpace ℝ (Fin n) × ℝ`. -/
@[expose] noncomputable def derivTTTn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  derivTn (derivTTn f) x t

/-- Directional coordinate derivative `∂f / ∂xᵢ` along the `i`-th standard basis vector. -/
@[expose] noncomputable def derivXn {n : ℕ} (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  fderiv ℝ (fun y ↦ f y t) x (EuclideanSpace.single i 1)

/-- Second coordinate derivative `∂²f / ∂xᵢ²`. -/
@[expose] noncomputable def derivXXn {n : ℕ} (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  derivXn i (derivXn i f) x t

/-- Mixed partial derivative `∂²f / (∂t ∂xᵢ)`. -/
@[expose] noncomputable def derivTXn {n : ℕ} (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  derivTn (derivXn i f) x t

/-- Mixed third partial `∂³f / (∂t ∂xᵢ²)`. -/
@[expose] noncomputable def derivTXXn {n : ℕ} (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  derivTn (derivXXn i f) x t

/-- Spatial Laplacian `Δₓ f(x, t)` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def laplacianXn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  Laplacian.laplacian (fun y ↦ f y t) x

/-- Joint `ContDiff ℝ k` regularity on `EuclideanSpace ℝ (Fin n) × ℝ`. -/
@[expose] def IsSmoothNDT {n : ℕ} (k : ℕ∞) (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ContDiff ℝ k (Function.uncurry f)

/-- Local conservation law `derivTn Tt + ∑ᵢ derivXn i (Tx i) = 0` in `n` spatial dimensions. -/
@[expose] def IsConservationLawNDT {n : ℕ} (Tt : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Tx : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Prop :=
  derivTn Tt x t + ∑ i : Fin n, derivXn i (Tx i) x t = 0

@[simp]
theorem isConservationLawNDT_iff {n : ℕ} (Tt : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Tx : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    IsConservationLawNDT Tt Tx x t ↔ derivTn Tt x t + ∑ i : Fin n, derivXn i (Tx i) x t = 0 :=
  Iff.rfl

theorem laplacianXn_eq_zero_of_harmonicAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hf : InnerProductSpace.HarmonicAt (fun y ↦ f y t) x) :
    laplacianXn f x t = 0 :=
  hf.2.self_of_nhds

/-! ### Definitional and regularity API for 2D, 3D, and nD operators -/

theorem derivX2_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    derivX2 f x y t = deriv (fun x' ↦ f x' y t) x := rfl
theorem derivY2_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    derivY2 f x y t = deriv (fun y' ↦ f x y' t) y := rfl
theorem derivT2_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    derivT2 f x y t = deriv (fun t' ↦ f x y t') t := rfl
theorem derivXX2_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    derivXX2 f x y t = derivX2 (derivX2 f) x y t := rfl
theorem derivYY2_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    derivYY2 f x y t = derivY2 (derivY2 f) x y t := rfl
theorem derivTT2_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    derivTT2 f x y t = derivT2 (derivT2 f) x y t := rfl
theorem derivTTT2_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    derivTTT2 f x y t = derivT2 (derivTT2 f) x y t := rfl
theorem derivTX2_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    derivTX2 f x y t = derivT2 (derivX2 f) x y t := rfl
theorem derivTY2_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    derivTY2 f x y t = derivT2 (derivY2 f) x y t := rfl
theorem derivTXX2_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    derivTXX2 f x y t = derivT2 (derivXX2 f) x y t := rfl
theorem derivTYY2_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    derivTYY2 f x y t = derivT2 (derivYY2 f) x y t := rfl

theorem isSmooth2DT_iff (k : ℕ∞) (f : ℝ → ℝ → ℝ → ℝ) :
    IsSmooth2DT k f ↔ ContDiff ℝ k (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) :=
  Iff.rfl

theorem IsSmooth2DT.of_le {k m : ℕ∞} {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth2DT k f) (hm : m ≤ k) :
    IsSmooth2DT m f :=
  ContDiff.of_le hf (WithTop.coe_le_coe.mpr hm)

theorem derivX3_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    derivX3 f x y z t = deriv (fun x' ↦ f x' y z t) x := rfl
theorem derivY3_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    derivY3 f x y z t = deriv (fun y' ↦ f x y' z t) y := rfl
theorem derivZ3_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    derivZ3 f x y z t = deriv (fun z' ↦ f x y z' t) z := rfl
theorem derivT3_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    derivT3 f x y z t = deriv (fun t' ↦ f x y z t') t := rfl
theorem derivXX3_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    derivXX3 f x y z t = derivX3 (derivX3 f) x y z t := rfl
theorem derivYY3_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    derivYY3 f x y z t = derivY3 (derivY3 f) x y z t := rfl
theorem derivZZ3_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    derivZZ3 f x y z t = derivZ3 (derivZ3 f) x y z t := rfl
theorem derivTT3_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    derivTT3 f x y z t = derivT3 (derivT3 f) x y z t := rfl
theorem derivTTT3_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    derivTTT3 f x y z t = derivT3 (derivTT3 f) x y z t := rfl
theorem derivZT3_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    derivZT3 f x y z t = derivZ3 (derivT3 f) x y z t := rfl
theorem derivTZ3_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    derivTZ3 f x y z t = derivT3 (derivZ3 f) x y z t := rfl
theorem derivTX3_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    derivTX3 f x y z t = derivT3 (derivX3 f) x y z t := rfl
theorem derivTY3_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    derivTY3 f x y z t = derivT3 (derivY3 f) x y z t := rfl
theorem derivTXX3_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    derivTXX3 f x y z t = derivT3 (derivXX3 f) x y z t := rfl
theorem derivTYY3_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    derivTYY3 f x y z t = derivT3 (derivYY3 f) x y z t := rfl
theorem derivTZZ3_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    derivTZZ3 f x y z t = derivT3 (derivZZ3 f) x y z t := rfl

theorem isSmooth3DT_iff (k : ℕ∞) (f : ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsSmooth3DT k f ↔ ContDiff ℝ k (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  Iff.rfl

theorem IsSmooth3DT.of_le {k m : ℕ∞} {f : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3DT k f)
    (hm : m ≤ k) : IsSmooth3DT m f :=
  ContDiff.of_le hf (WithTop.coe_le_coe.mpr hm)

theorem derivTn_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    derivTn f x t = deriv (fun t' ↦ f x t') t := rfl
theorem derivTTn_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    derivTTn f x t = derivTn (derivTn f) x t := rfl
theorem derivTTTn_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    derivTTTn f x t = derivTn (derivTTn f) x t := rfl
theorem derivXn_def {n : ℕ} (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    derivXn i f x t = fderiv ℝ (fun y ↦ f y t) x (EuclideanSpace.single i 1) := rfl
theorem derivXXn_def {n : ℕ} (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    derivXXn i f x t = derivXn i (derivXn i f) x t := rfl
theorem derivTXn_def {n : ℕ} (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    derivTXn i f x t = derivTn (derivXn i f) x t := rfl
theorem derivTXXn_def {n : ℕ} (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    derivTXXn i f x t = derivTn (derivXXn i f) x t := rfl
theorem laplacianXn_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    laplacianXn f x t = Laplacian.laplacian (fun y ↦ f y t) x := rfl

theorem isSmoothNDT_iff {n : ℕ} (k : ℕ∞) (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsSmoothNDT k f ↔ ContDiff ℝ k (Function.uncurry f) :=
  Iff.rfl

theorem IsSmoothNDT.of_le {n : ℕ} {k m : ℕ∞} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : IsSmoothNDT k f) (hm : m ≤ k) : IsSmoothNDT m f :=
  ContDiff.of_le hf (WithTop.coe_le_coe.mpr hm)

end

end Papers.arxiv_2512_13062
