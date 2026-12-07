module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.YukawaTheory
public import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# 4D Yukawa Star-Triangle Uniqueness

Formalizes the orthonormal Euclidean gamma-matrix basis and the 4D Clifford-valued Yukawa
star-triangle uniqueness identity from Section 11 of `arXiv:2504.05850v2` (`gft2.tex:1954--1965`,
`2008--2015`, `fig:yukawaphi4`, `Yukawaphi4.pdf`):

* **Gamma basis** (`gammaMat`, `diracSlash_eq_sum_gammaMat`, `spinHalfPropagator_eq_sum_gammaMat`,
  `gammaMat_mul_self`, `gammaMat_anticomm`): expansion of the Dirac slash and spin-1/2 propagator
  in the Clifford algebra `CliffordAlgebra (TauCeti.realCliffordForm D 0)`.
* **4D Clifford integration and conformal inversion**: basis-coordinate integration
  `cliffIntegral` on `CliffordAlgebra (TauCeti.realCliffordForm 4 0)`, 4D inversion change of
  variables with Jacobian `‖w‖ ^ (-8)`, and regularized scalar chain convolution via dominated
  convergence.
* **4D Yukawa star-triangle uniqueness** (`yukawaStarIntegral`, `yukawaStarIntegrand_eq_sum`,
  `yukawa_starTriangle_identity`):
  $\pi^{-2} \int_{\mathbb{R}^4} Q^\emptyset_1(x_3, y)\, S_{3/2}(y, x_1)\, S_{3/2}(x_2, y)\,
  \mathrm{d}y = Q^\emptyset_1(x_1, x_2)\, S_{1/2}(x_3, x_1)\, S_{1/2}(x_2, x_3)$.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 11
(lines 1954--1965, 2008--2015), and source figure `Yukawaphi4.pdf`.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open MeasureTheory Set
open scoped RealInnerProductSpace BigOperators

/-! ### 1. Orthonormal Clifford gamma-matrix basis -/

/-- Orthonormal Euclidean gamma matrices $\gamma^i = \hat e_i\!\!\!/$ in the real Clifford algebra
`CliffordAlgebra (TauCeti.realCliffordForm D 0)` (`gft2.tex:2008--2014`). -/
def gammaMat (D : ℕ) (i : Fin D) : CliffordAlgebra (TauCeti.realCliffordForm D 0) :=
  diracSlash D (EuclideanSpace.single i 1)

theorem gammaMat_def (D : ℕ) (i : Fin D) :
    gammaMat D i = diracSlash D (EuclideanSpace.single i 1) := by
  unfold gammaMat; rfl

private lemma diracSlash_sum {ι : Type*} (D : ℕ) (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin D)) :
    diracSlash D (∑ i ∈ s, f i) = ∑ i ∈ s, diracSlash D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diracSlash_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, diracSlash_add, ih, Finset.sum_insert ha]

/-- Decomposition of the Dirac slash $x\!\!\!/ = \sum_{i=1}^D x_i \gamma^i$ in the gamma basis. -/
theorem diracSlash_eq_sum_gammaMat (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    diracSlash D x = ∑ i : Fin D, x i • gammaMat D i := by
  have hx : x = ∑ i : Fin D, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [diracSlash_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diracSlash_smul, gammaMat_def]

/-- Expansion of `spinHalfPropagator D ν y x` in the gamma basis:
$S_\nu(y, x) = \sum_{i=1}^D Q_\nu^{\{i\}}(x, y)\, \gamma^i$. -/
theorem spinHalfPropagator_eq_sum_gammaMat (D : ℕ) (ν : ℝ)
    (x y : EuclideanSpace ℝ (Fin D)) :
    spinHalfPropagator D ν y x = ∑ i : Fin D, numPropagator D ν ![i] x y • gammaMat D i := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [spinHalfPropagator_def]; simp
  · rw [spinHalfPropagator_def, ← diracSlash_sub, diracSlash_eq_sum_gammaMat, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [numPropagator_of_ne D ν ![i] hxy, Fin.prod_univ_one, Matrix.cons_val_zero,
      Nat.cast_one, smul_smul, mul_comm]
    rfl

/-- Gamma matrices square to the identity: $(\gamma^i)^2 = 1$. -/
theorem gammaMat_mul_self (D : ℕ) (i : Fin D) : gammaMat D i * gammaMat D i = 1 := by
  rw [gammaMat_def, diracSlash_sq]
  have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by simp
  rw [h1, map_one]

/-- Distinct gamma matrices anticommute: $\gamma^i \gamma^j = -\gamma^j \gamma^i$ for $i \ne j$. -/
theorem gammaMat_anticomm (D : ℕ) {i j : Fin D} (hij : i ≠ j) :
    gammaMat D i * gammaMat D j = -(gammaMat D j * gammaMat D i) := by
  have hadd := diracSlash_sq D (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ))
  rw [diracSlash_add] at hadd
  have hnorm : ‖EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
    rw [norm_add_sq_real]
    have hinner :
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = 0 := by
      rw [EuclideanSpace.inner_single_left]
      simp [hij]
    simp [hinner]
    norm_num
  rw [hnorm, ← gammaMat_def, ← gammaMat_def] at hadd
  have hexp :
      (gammaMat D i + gammaMat D j) * (gammaMat D i + gammaMat D j) =
        gammaMat D i * gammaMat D i + gammaMat D j * gammaMat D j +
          (gammaMat D i * gammaMat D j + gammaMat D j * gammaMat D i) := by
    noncomm_ring
  rw [hexp, gammaMat_mul_self, gammaMat_mul_self] at hadd
  have h2 : (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm D 0))) 2 = 1 + 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]
  rw [h2] at hadd
  have hzero : gammaMat D i * gammaMat D j + gammaMat D j * gammaMat D i = 0 := by
    have := congrArg (fun z ↦ z - (1 + 1)) hadd
    simpa [add_sub_cancel_left] using this
  exact eq_neg_of_add_eq_zero_left hzero

/-! ### 2. 4D Clifford integration, inversion Jacobian, and regularized chain convolution -/

/-- Real Euclidean Clifford algebra in four dimensions (`gft2.tex:2008--2015`). -/
abbrev Cl4 := CliffordAlgebra (TauCeti.realCliffordForm 4 0)

/-- Standard real basis of the 4D Euclidean Clifford algebra indexed by `Finset (Fin 4)`. -/
def cl4Basis : Module.Basis (Finset (Fin 4)) ℝ Cl4 :=
  CliffordAlgebra.basis (TauCeti.realCliffordForm 4 0) (Pi.basisFun ℝ (Fin 4))

/-- Coordinatewise Bochner integral of a `Cl4`-valued function on `ℝ⁴` in `cl4Basis`. -/
def cliffIntegral (F : EuclideanSpace ℝ (Fin 4) → Cl4) : Cl4 :=
  ∑ s : Finset (Fin 4), (∫ y : EuclideanSpace ℝ (Fin 4), cl4Basis.repr (F y) s) • cl4Basis s

theorem cliffIntegral_def (F : EuclideanSpace ℝ (Fin 4) → Cl4) :
    cliffIntegral F =
      ∑ s : Finset (Fin 4),
        (∫ y : EuclideanSpace ℝ (Fin 4), cl4Basis.repr (F y) s) • cl4Basis s := by
  unfold cliffIntegral; rfl

theorem cliffIntegral_congr_ae {F G : EuclideanSpace ℝ (Fin 4) → Cl4}
    (h : F =ᵐ[volume] G) : cliffIntegral F = cliffIntegral G := by
  unfold cliffIntegral
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (· • cl4Basis s) (integral_congr_ae ?_)
  filter_upwards [h] with y hy using by rw [hy]

theorem cliffIntegral_smul (c : ℝ) (F : EuclideanSpace ℝ (Fin 4) → Cl4) :
    cliffIntegral (fun y ↦ c • F y) = c • cliffIntegral F := by
  unfold cliffIntegral
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul, smul_smul]

theorem cliffIntegral_add_right (F : EuclideanSpace ℝ (Fin 4) → Cl4)
    (c : EuclideanSpace ℝ (Fin 4)) :
    cliffIntegral (fun y ↦ F (y + c)) = cliffIntegral F := by
  unfold cliffIntegral
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (· • cl4Basis s) ?_
  exact integral_add_right_eq_self (fun y ↦ cl4Basis.repr (F y) s) c

private lemma cl4Basis_repr_finset_sum {ι : Type*} (t : Finset ι) (g : ι → Cl4)
    (s : Finset (Fin 4)) :
    cl4Basis.repr (∑ a ∈ t, g a) s = ∑ a ∈ t, cl4Basis.repr (g a) s := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a t _ _ => simp [map_add]

theorem cliffIntegral_map_linear (L : Cl4 →ₗ[ℝ] Cl4)
    (F : EuclideanSpace ℝ (Fin 4) → Cl4)
    (hF : ∀ s, Integrable (fun y ↦ cl4Basis.repr (F y) s)) :
    cliffIntegral (fun y ↦ L (F y)) = L (cliffIntegral F) := by
  unfold cliffIntegral
  rw [map_sum]
  have hcomp : ∀ y : EuclideanSpace ℝ (Fin 4),
      L (F y) = ∑ t : Finset (Fin 4), (cl4Basis.repr (F y) t) • L (cl4Basis t) := fun y ↦ by
    conv_lhs => rw [← cl4Basis.sum_repr (F y)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ map_smul L _ _
  have hrhs : ∀ s : Finset (Fin 4),
      ∫ y, cl4Basis.repr (L (F y)) s =
        ∑ t : Finset (Fin 4),
          (∫ y, cl4Basis.repr (F y) t) * cl4Basis.repr (L (cl4Basis t)) s := by
    intro s
    have hfun : (fun y ↦ cl4Basis.repr (L (F y)) s) =
        fun y ↦ ∑ t : Finset (Fin 4),
          cl4Basis.repr (F y) t * cl4Basis.repr (L (cl4Basis t)) s := by
      ext y; rw [hcomp y, cl4Basis_repr_finset_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by
        simp [map_smul, smul_eq_mul]
    rw [hfun, MeasureTheory.integral_finsetSum]
    · exact Finset.sum_congr rfl fun t _ ↦ integral_mul_const _ _
    · exact fun t _ ↦ (hF t).mul_const _
  simp_rw [hrhs, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [LinearMap.map_smul]
  conv_rhs => rw [← cl4Basis.sum_repr (L (cl4Basis t))]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ by rw [smul_smul]

theorem sum_integral_smul_eq_cliffIntegral {ι : Type*} [Fintype ι]
    (f : ι → EuclideanSpace ℝ (Fin 4) → ℝ) (v : ι → Cl4)
    (hf : ∀ a, Integrable (f a)) :
    ∑ a, (∫ y, f a y) • v a = cliffIntegral (fun y ↦ ∑ a, f a y • v a) := by
  unfold cliffIntegral
  have hrepr : ∀ s : Finset (Fin 4),
      ∫ y, cl4Basis.repr (∑ a, f a y • v a) s =
        ∑ a, (∫ y, f a y) * cl4Basis.repr (v a) s := by
    intro s
    have hfun : (fun y ↦ cl4Basis.repr (∑ a, f a y • v a) s) =
        fun y ↦ ∑ a, f a y * cl4Basis.repr (v a) s := by
      ext y
      rw [cl4Basis_repr_finset_sum]
      refine Finset.sum_congr rfl fun a _ ↦ by simp [map_smul, smul_eq_mul]
    rw [hfun, MeasureTheory.integral_finsetSum _ fun a _ ↦ (hf a).mul_const _]
    exact Finset.sum_congr rfl fun a _ ↦ integral_mul_const _ _
  simp_rw [hrepr, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  conv_lhs => rw [← cl4Basis.sum_repr (v a)]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_smul]

theorem integrable_cl4_repr_sum {ι : Type*} [Fintype ι]
    (f : ι → EuclideanSpace ℝ (Fin 4) → ℝ) (v : ι → Cl4)
    (hf : ∀ a, Integrable (f a)) (s : Finset (Fin 4)) :
    Integrable (fun y ↦ cl4Basis.repr (∑ a, f a y • v a) s) := by
  have hfun : (fun y ↦ cl4Basis.repr (∑ a, f a y • v a) s) =
      fun y ↦ ∑ a, f a y * cl4Basis.repr (v a) s := by
    ext y; rw [cl4Basis_repr_finset_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [map_smul, smul_eq_mul]
  rw [hfun]
  exact MeasureTheory.integrable_finsetSum _ fun a _ ↦ (hf a).mul_const _

private lemma sum_sum_integral_smul_eq_cliffIntegral
    (f : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ) (v : Fin 4 → Fin 4 → Cl4)
    (hf : ∀ i j, Integrable (f i j)) :
    ∑ i : Fin 4, ∑ j : Fin 4, (∫ y, f i j y) • v i j =
      cliffIntegral (fun y ↦ ∑ i : Fin 4, ∑ j : Fin 4, f i j y • v i j) := by
  unfold cliffIntegral
  have hrepr : ∀ s : Finset (Fin 4),
      ∫ y, cl4Basis.repr (∑ i : Fin 4, ∑ j : Fin 4, f i j y • v i j) s =
        ∑ i : Fin 4, ∑ j : Fin 4, (∫ y, f i j y) * cl4Basis.repr (v i j) s := by
    intro s
    have hfun : (fun y ↦ cl4Basis.repr (∑ i : Fin 4, ∑ j : Fin 4, f i j y • v i j) s) =
        fun y ↦ ∑ i : Fin 4, ∑ j : Fin 4, f i j y * cl4Basis.repr (v i j) s := by
      ext y
      rw [cl4Basis_repr_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cl4Basis_repr_finset_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [map_smul, smul_eq_mul]
    rw [hfun, MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hf i j).mul_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hf i j).mul_const _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
  simp_rw [hrepr, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [← cl4Basis.sum_repr (v i j)]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_smul]

private lemma integrable_cl4_repr_sum_sum
    (f : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ) (v : Fin 4 → Fin 4 → Cl4)
    (hf : ∀ i j, Integrable (f i j)) (s : Finset (Fin 4)) :
    Integrable (fun y ↦ cl4Basis.repr (∑ i : Fin 4, ∑ j : Fin 4, f i j y • v i j) s) := by
  have hfun : (fun y ↦ cl4Basis.repr (∑ i : Fin 4, ∑ j : Fin 4, f i j y • v i j) s) =
      fun y ↦ ∑ i : Fin 4, ∑ j : Fin 4, f i j y * cl4Basis.repr (v i j) s := by
    ext y
    rw [cl4Basis_repr_finset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cl4Basis_repr_finset_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [map_smul, smul_eq_mul]
  rw [hfun]
  exact MeasureTheory.integrable_finsetSum _ fun i _ ↦
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hf i j).mul_const _

theorem ae_ne_fin4 (x : EuclideanSpace ℝ (Fin 4)) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin 4), y ≠ x := by
  rw [ae_iff]
  have h : {y : EuclideanSpace ℝ (Fin 4) | ¬y ≠ x} = {x} := by ext y; simp
  rw [h, ← (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage
    (measurableSet_singleton x).nullMeasurableSet]
  have hpre : (WithLp.toLp 2 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4)) ⁻¹' {x} = {x.ofLp} := by
    ext u; simp [WithLp.ext_iff]
  rw [hpre, measure_singleton]

private lemma euclidInversion_zero :
    euclidInversion (0 : EuclideanSpace ℝ (Fin 4)) = 0 := by
  rw [euclidInversion_def]; simp

private lemma measurable_euclidInversion4 : Measurable (euclidInversion (D := 4)) := by
  have h : (euclidInversion (D := 4)) = fun x ↦ (‖x‖ ^ 2)⁻¹ • x := by
    funext x; exact euclidInversion_def x
  rw [h]
  fun_prop

theorem measurable_numPropagator4_pair (ν : ℝ) {k : ℕ} (α : Fin k → Fin 4) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      numPropagator 4 ν α p.1 p.2) := by
  have h : (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      numPropagator 4 ν α p.1 p.2) =
      fun p ↦ if p.1 = p.2 then 0
        else (∏ i, (p.2 (α i) - p.1 (α i))) * ‖p.2 - p.1‖ ^ (-(2 * lambdaDim 4 * ν + k)) := by
    ext p; exact numPropagator_def 4 ν α p.1 p.2
  rw [h]
  refine Measurable.ite (isClosed_diagonal.measurableSet) measurable_const ?_
  refine Measurable.mul ?_ ?_
  · refine Finset.measurable_prod _ fun i _ ↦ ?_
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) (α i)).measurable.comp
        measurable_snd).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) (α i)).measurable.comp measurable_fst)
  · exact (continuous_norm.measurable.comp (measurable_snd.sub measurable_fst)).pow_const _

private lemma inv_rpow_jacobian4 {ρ : ℝ} (hρ : 0 < ρ) :
    |-(ρ ^ 2)⁻¹| * (ρ⁻¹ ^ 3) = ρ ^ 3 * ρ ^ (-(8 : ℝ)) := by
  rw [abs_neg, abs_inv, abs_of_pos (pow_pos hρ 2), ← Real.rpow_natCast ρ 2,
    ← Real.rpow_neg hρ.le, ← Real.rpow_natCast ρ⁻¹ 3, Real.inv_rpow hρ.le,
    ← Real.rpow_neg hρ.le, ← Real.rpow_add hρ, ← Real.rpow_natCast ρ 3, ← Real.rpow_add hρ]
  congr 1; norm_num

private lemma image_inv_Ioi_real : (Inv.inv '' Ioi (0 : ℝ)) = Ioi (0 : ℝ) := by
  ext x; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ inv_pos.mpr hy, fun hx ↦ ⟨x⁻¹, inv_pos.mpr hx, inv_inv x⟩⟩

private lemma euclidInversion_smul_sphere {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {r : ℝ} (hr : 0 < r) :
    euclidInversion (r • (u : EuclideanSpace ℝ (Fin 4))) =
      r⁻¹ • (u : EuclideanSpace ℝ (Fin 4)) := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  rw [euclidInversion_def, norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one, smul_smul]
  congr 1; field_simp [hr.ne']

private lemma lintegral_euclidInversion4 {f : EuclideanSpace ℝ (Fin 4) → ENNReal}
    (hf : Measurable f) :
    ∫⁻ u : EuclideanSpace ℝ (Fin 4), f u =
      ∫⁻ w : EuclideanSpace ℝ (Fin 4),
        ENNReal.ofReal (‖w‖ ^ (-(8 : ℝ))) * f (euclidInversion w) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hf2 : Measurable (fun w : EuclideanSpace ℝ (Fin 4) ↦
      ENNReal.ofReal (‖w‖ ^ (-(8 : ℝ))) * f (euclidInversion w)) :=
    (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const _)).mul
      (hf.comp measurable_euclidInversion4)
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf2, hfin]
  refine lintegral_congr fun u ↦ ?_
  have hu : ‖(u : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  have himg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun r hr ↦ (hasDerivAt_inv (mem_Ioi.mp hr).ne').hasDerivWithinAt)
    inv_injective.injOn
    (fun r ↦ ENNReal.ofReal (r ^ (4 - 1)) * f (r • (u : EuclideanSpace ℝ (Fin 4))))
  rw [image_inv_Ioi_real] at himg
  rw [himg]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hrpos : 0 < r := mem_Ioi.mp hr
  rw [euclidInversion_smul_sphere hrpos, norm_smul, Real.norm_of_nonneg hrpos.le, hu, mul_one,
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
    ← ENNReal.ofReal_mul (pow_nonneg hrpos.le _), inv_rpow_jacobian4 hrpos]

private lemma integrable_euclidInversion4_iff {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hf : Measurable f) :
    Integrable f ↔ Integrable (fun w : EuclideanSpace ℝ (Fin 4) ↦
      ‖w‖ ^ (-(8 : ℝ)) * f (euclidInversion w)) := by
  have hf2 : Measurable (fun w : EuclideanSpace ℝ (Fin 4) ↦
      ‖w‖ ^ (-(8 : ℝ)) * f (euclidInversion w)) :=
    (continuous_norm.measurable.pow_const _).mul (hf.comp measurable_euclidInversion4)
  constructor <;> intro h
  · refine ⟨hf2.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hl := lintegral_euclidInversion4 (f := fun u ↦ ‖f u‖ₑ) hf.eNorm
    have heq : (∫⁻ w : EuclideanSpace ℝ (Fin 4),
          ‖‖w‖ ^ (-(8 : ℝ)) * f (euclidInversion w)‖ₑ) =
        ∫⁻ u : EuclideanSpace ℝ (Fin 4), ‖f u‖ₑ := by
      rw [hl]
      refine lintegral_congr fun w ↦ ?_
      rw [eNorm_mul, Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg w) _)]
    rw [heq]; exact h.2
  · refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hl := lintegral_euclidInversion4 (f := fun u ↦ ‖f u‖ₑ) hf.eNorm
    rw [hl]
    have heq : (∫⁻ w : EuclideanSpace ℝ (Fin 4),
          ENNReal.ofReal (‖w‖ ^ (-(8 : ℝ))) * ‖f (euclidInversion w)‖ₑ) =
        ∫⁻ w : EuclideanSpace ℝ (Fin 4), ‖‖w‖ ^ (-(8 : ℝ)) * f (euclidInversion w)‖ₑ := by
      refine lintegral_congr fun w ↦ ?_
      rw [eNorm_mul, Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg w) _)]
    rw [heq]; exact h.2

private lemma integral_euclidInversion4 {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hf : Measurable f) (hint : Integrable f) :
    ∫ u : EuclideanSpace ℝ (Fin 4), f u =
      ∫ w : EuclideanSpace ℝ (Fin 4), ‖w‖ ^ (-(8 : ℝ)) * f (euclidInversion w) := by
  have hint2 := (integrable_euclidInversion4_iff hf).mp hint
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi f hint,
    TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint2, hfin]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hu : ‖(u : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  have himg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r hr ↦ (hasDerivAt_inv (mem_Ioi.mp hr).ne').hasDerivWithinAt)
    inv_injective.injOn (fun r ↦ r ^ (4 - 1) • f (r • (u : EuclideanSpace ℝ (Fin 4))))
  rw [image_inv_Ioi_real] at himg
  rw [himg]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hrpos : 0 < r := mem_Ioi.mp hr
  simp only [smul_eq_mul]
  rw [euclidInversion_smul_sphere hrpos, norm_smul, Real.norm_of_nonneg hrpos.le, hu, mul_one,
    ← mul_assoc, ← mul_assoc, inv_rpow_jacobian4 hrpos]

private lemma cliffIntegral_euclidInversion4 (F : EuclideanSpace ℝ (Fin 4) → Cl4)
    (hFm : ∀ s, Measurable (fun u ↦ cl4Basis.repr (F u) s))
    (hFi : ∀ s, Integrable (fun u ↦ cl4Basis.repr (F u) s)) :
    cliffIntegral F =
      cliffIntegral (fun w ↦ ‖w‖ ^ (-(8 : ℝ)) • F (euclidInversion w)) := by
  unfold cliffIntegral
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (· • cl4Basis s) ?_
  rw [integral_euclidInversion4 (hFm s) (hFi s)]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp [map_smul, smul_eq_mul]

theorem numPropagator4_spin1_abs_le (ν : ℝ) (i : Fin 4)
    (x y : EuclideanSpace ℝ (Fin 4)) :
    |numPropagator 4 ν ![i] x y| ≤ numPropagator 4 ν Fin.elim0 x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · rw [numPropagator_of_ne 4 ν ![i] hxy, numPropagator_of_ne 4 ν Fin.elim0 hxy,
      Fin.prod_univ_one, Matrix.cons_val_zero, Fin.prod_univ_zero, one_mul,
      Nat.cast_one, Nat.cast_zero, add_zero, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hnyx : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hxy.symm
    have hcoord : |y i - x i| ≤ ‖y - x‖ := by
      have := PiLp.norm_apply_le (y - x) i
      simpa [Real.norm_eq_abs] using this
    calc
      |y i - x i| * ‖y - x‖ ^ (-(2 * lambdaDim 4 * ν + 1))
        ≤ ‖y - x‖ * ‖y - x‖ ^ (-(2 * lambdaDim 4 * ν + 1)) := by
          gcongr
      _ = ‖y - x‖ ^ (-(2 * lambdaDim 4 * ν)) := by
          conv_lhs => arg 1; rw [← Real.rpow_one ‖y - x‖]
          rw [← Real.rpow_add hnyx]; congr 1; ring

theorem star_scalar_dom_integrable_and_integral
    {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 4)} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
        numPropagator 4 (3 / 2) Fin.elim0 x₁ y *
          numPropagator 4 (3 / 2) Fin.elim0 y x₂ *
          numPropagator 4 1 Fin.elim0 x₃ y) ∧
      ∫ y : EuclideanSpace ℝ (Fin 4),
          numPropagator 4 (3 / 2) Fin.elim0 x₁ y *
            numPropagator 4 (3 / 2) Fin.elim0 y x₂ *
            numPropagator 4 1 Fin.elim0 x₃ y =
        ((Real.pi : ℝ) ^ (2 : ℝ) * chainConvolutionCoeff (lambdaDim 4) (3 / 2) (3 / 2) 0 0) *
          (‖x₁ - x₃‖⁻¹ * ‖x₂ - x₃‖⁻¹ * ‖x₂ - x₁‖ ^ (-(2 : ℝ))) := by
  set a := x₁ - x₃
  set b := x₂ - x₃
  have ha : a ≠ 0 := sub_ne_zero.mpr h13
  have hb : b ≠ 0 := sub_ne_zero.mpr h23
  have hab : a ≠ b := fun h ↦ h12 (sub_left_inj.mp h)
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hta : euclidInversion a ≠ 0 := fun h ↦
    ha (by simpa [euclidInversion_involutive, euclidInversion_zero]
      using congrArg euclidInversion h)
  have htb : euclidInversion b ≠ 0 := fun h ↦
    hb (by simpa [euclidInversion_involutive, euclidInversion_zero]
      using congrArg euclidInversion h)
  have htab : euclidInversion a ≠ euclidInversion b := fun h ↦
    hab (by simpa [euclidInversion_involutive] using congrArg euclidInversion h)
  set f : EuclideanSpace ℝ (Fin 4) → ℝ := fun u ↦
    numPropagator 4 (3 / 2) Fin.elim0 a u * numPropagator 4 (3 / 2) Fin.elim0 u b *
      numPropagator 4 1 Fin.elim0 0 u
  have hshift : (fun y : EuclideanSpace ℝ (Fin 4) ↦
      numPropagator 4 (3 / 2) Fin.elim0 x₁ y * numPropagator 4 (3 / 2) Fin.elim0 y x₂ *
        numPropagator 4 1 Fin.elim0 x₃ y) = fun y ↦ f (y - x₃) := by
    ext y
    simp only [f, a, b, numPropagator_def, Fin.prod_univ_zero]
    have e1 : (x₁ = y) ↔ (x₁ - x₃ = y - x₃) := by simp
    have e2 : (y = x₂) ↔ (y - x₃ = x₂ - x₃) := by simp
    have e3 : (x₃ = y) ↔ (0 = y - x₃) := by simp [sub_eq_zero, eq_comm]
    simp only [e1, e2, e3, sub_sub_sub_cancel_right, sub_zero]
  have hfm : Measurable f :=
    (((measurable_numPropagator4_pair (3 / 2) Fin.elim0).comp
        (measurable_const.prodMk measurable_id)).mul
      ((measurable_numPropagator4_pair (3 / 2) Fin.elim0).comp
        (measurable_id.prodMk measurable_const))).mul
      ((measurable_numPropagator4_pair 1 Fin.elim0).comp (measurable_const.prodMk measurable_id))
  have hinv_ae : ∀ᵐ w : EuclideanSpace ℝ (Fin 4),
      ‖w‖ ^ (-(8 : ℝ)) * f (euclidInversion w) =
        (‖a‖ ^ (-(3 : ℝ)) * ‖b‖ ^ (-(3 : ℝ))) *
          (numPropagator 4 (3 / 2) Fin.elim0 (euclidInversion a) w *
            numPropagator 4 (3 / 2) Fin.elim0 w (euclidInversion b)) := by
    filter_upwards [ae_ne_fin4 0] with w hw
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h1 := numPropagator_euclidInversion_spin0 4 (3 / 2) hta hw
    have h2 := numPropagator_euclidInversion_spin0 4 (3 / 2) hw htb
    rw [euclidInversion_involutive] at h1 h2
    have hlam : lambdaDim 4 = 1 := by rw [lambdaDim_def]; norm_num
    have h3 : numPropagator 4 1 Fin.elim0 0 (euclidInversion w) = ‖w‖ ^ (2 : ℝ) := by
      have hw' : (0 : EuclideanSpace ℝ (Fin 4)) ≠ euclidInversion w := fun h ↦
        hw (by simpa [euclidInversion_involutive, euclidInversion_zero]
          using congrArg euclidInversion h.symm)
      rw [numPropagator_of_ne 4 1 Fin.elim0 hw', Fin.prod_univ_zero, one_mul,
        Nat.cast_zero, add_zero, sub_zero, norm_euclidInversion, hlam,
        Real.inv_rpow hnw.le, ← Real.rpow_neg hnw.le]
      congr 1; norm_num
    simp only [f, h1, h2, h3, hlam, norm_euclidInversion]
    have ha3 : (‖a‖⁻¹) ^ (2 * 1 * ((3 : ℝ) / 2)) = ‖a‖ ^ (-(3 : ℝ)) := by
      rw [Real.inv_rpow hna.le, ← Real.rpow_neg hna.le]; congr 1; norm_num
    have hb3 : (‖b‖⁻¹) ^ (2 * 1 * ((3 : ℝ) / 2)) = ‖b‖ ^ (-(3 : ℝ)) := by
      rw [Real.inv_rpow hnb.le, ← Real.rpow_neg hnb.le]; congr 1; norm_num
    have hw0 : ‖w‖ ^ (-(8 : ℝ)) * ‖w‖ ^ (2 * 1 * ((3 : ℝ) / 2)) *
        ‖w‖ ^ (2 * 1 * ((3 : ℝ) / 2)) * ‖w‖ ^ (2 : ℝ) = 1 := by
      rw [← Real.rpow_add hnw, ← Real.rpow_add hnw, ← Real.rpow_add hnw]
      have : -(8 : ℝ) + 2 * 1 * (3 / 2) + 2 * 1 * (3 / 2) + 2 = 0 := by norm_num
      rw [this, Real.rpow_zero]
    rw [ha3, hb3]
    calc
      ‖w‖ ^ (-(8 : ℝ)) *
          (‖a‖ ^ (-(3 : ℝ)) * numPropagator 4 (3 / 2) Fin.elim0 (euclidInversion a) w *
              ‖w‖ ^ (2 * 1 * ((3 : ℝ) / 2)) *
            (‖w‖ ^ (2 * 1 * ((3 : ℝ) / 2)) *
              numPropagator 4 (3 / 2) Fin.elim0 w (euclidInversion b) * ‖b‖ ^ (-(3 : ℝ))) *
            ‖w‖ ^ (2 : ℝ))
        = (‖w‖ ^ (-(8 : ℝ)) * ‖w‖ ^ (2 * 1 * ((3 : ℝ) / 2)) *
            ‖w‖ ^ (2 * 1 * ((3 : ℝ) / 2)) * ‖w‖ ^ (2 : ℝ)) *
          ((‖a‖ ^ (-(3 : ℝ)) * ‖b‖ ^ (-(3 : ℝ))) *
            (numPropagator 4 (3 / 2) Fin.elim0 (euclidInversion a) w *
              numPropagator 4 (3 / 2) Fin.elim0 w (euclidInversion b))) := by ring
      _ = _ := by rw [hw0, one_mul]
  have hlam : lambdaDim 4 = 1 := by rw [lambdaDim_def]; norm_num
  have hconv_int : Integrable (fun w : EuclideanSpace ℝ (Fin 4) ↦
      numPropagator 4 (3 / 2) Fin.elim0 (euclidInversion a) w *
        numPropagator 4 (3 / 2) Fin.elim0 w (euclidInversion b)) :=
    integrable_scalar_chain_convolution (by omega : 3 ≤ 4) (by norm_num) (by norm_num)
      (by rw [hlam]; norm_num) (by rw [hlam]; norm_num) (by rw [hlam]; norm_num) htab
  have hf_int : Integrable f :=
    (integrable_euclidInversion4_iff hfm).mpr
      ((hconv_int.const_mul _).congr (hinv_ae.mono fun _ h ↦ h.symm))
  refine ⟨?_, ?_⟩
  · rw [hshift]; exact hf_int.comp_sub_right x₃
  · rw [hshift, integral_sub_right_eq_self f x₃, integral_euclidInversion4 hfm hf_int,
      integral_congr_ae hinv_ae, integral_const_mul]
    have hconv := integral_scalar_chain_convolution (by omega : 3 ≤ 4) (ν := 3 / 2) (μ := 3 / 2)
      (by norm_num) (by norm_num) (by rw [hlam]; norm_num) (by rw [hlam]; norm_num)
      (by rw [hlam]; norm_num) htab
    have hint_eq : ∫ w : EuclideanSpace ℝ (Fin 4),
        numPropagator 4 (3 / 2) Fin.elim0 (euclidInversion a) w *
          numPropagator 4 (3 / 2) Fin.elim0 w (euclidInversion b) =
        (Real.pi : ℝ) ^ (2 : ℝ) * chainConvolutionCoeff (lambdaDim 4) (3 / 2) (3 / 2) 0 0 *
          numPropagator 4 1 Fin.elim0 (euclidInversion a) (euclidInversion b) := by
      have hconv' := congrArg ((Real.pi : ℝ) ^ (2 : ℝ) * ·) hconv
      simp only [← mul_assoc] at hconv'
      have hpi' : (Real.pi : ℝ) ^ (2 : ℝ) * (Real.pi : ℝ) ^ (-((4 : ℕ) : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add Real.pi_pos]; norm_num
      rw [hpi', one_mul] at hconv'
      rw [hconv']
      congr 2; rw [hlam]; norm_num
    rw [hint_eq, numPropagator_of_ne 4 1 Fin.elim0 htab, Fin.prod_univ_zero, one_mul,
      Nat.cast_zero, add_zero, hlam, norm_sub_rev (euclidInversion b),
      norm_sub_euclidInversion ha hb, norm_sub_rev a b]
    have hba : 0 < ‖b - a‖ := norm_sub_pos_iff.mpr hab.symm
    have hab_eq : b - a = x₂ - x₁ := by simp [a, b]
    rw [hab_eq] at hba ⊢
    rw [Real.rpow_neg (div_nonneg hba.le (mul_nonneg hna.le hnb.le)),
      Real.div_rpow hba.le (mul_nonneg hna.le hnb.le), inv_div,
      Real.mul_rpow hna.le hnb.le, div_eq_mul_inv (‖a‖ ^ _ * ‖b‖ ^ _),
      ← Real.rpow_neg hba.le]
    have ha1 : ‖a‖ ^ (-(3 : ℝ)) * ‖a‖ ^ (2 * 1 * (1 : ℝ)) = ‖a‖⁻¹ := by
      rw [← Real.rpow_add hna, show -(3 : ℝ) + 2 * 1 * 1 = -1 by norm_num, Real.rpow_neg_one]
    have hb1 : ‖b‖ ^ (-(3 : ℝ)) * ‖b‖ ^ (2 * 1 * (1 : ℝ)) = ‖b‖⁻¹ := by
      rw [← Real.rpow_add hnb, show -(3 : ℝ) + 2 * 1 * 1 = -1 by norm_num, Real.rpow_neg_one]
    calc
      _ = ((Real.pi : ℝ) ^ (2 : ℝ) * chainConvolutionCoeff 1 (3 / 2) (3 / 2) 0 0) *
          ((‖a‖ ^ (-(3 : ℝ)) * ‖a‖ ^ (2 * 1 * (1 : ℝ))) *
            (‖b‖ ^ (-(3 : ℝ)) * ‖b‖ ^ (2 * 1 * (1 : ℝ))) *
            ‖x₂ - x₁‖ ^ (-(2 * 1 * (1 : ℝ)))) := by ring
      _ = _ := by rw [ha1, hb1]; norm_num

theorem integrable_yukawaStar_comp {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 4)}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) (i j : Fin 4) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
      numPropagator 4 (3 / 2) ![i] x₁ y * numPropagator 4 (3 / 2) ![j] y x₂ *
        numPropagator 4 1 Fin.elim0 x₃ y) := by
  have hdom := (star_scalar_dom_integrable_and_integral h12 h13 h23).1
  refine hdom.mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · exact ((((measurable_numPropagator4_pair (3 / 2) ![i]).comp
        (measurable_const.prodMk measurable_id)).mul
      ((measurable_numPropagator4_pair (3 / 2) ![j]).comp
        (measurable_id.prodMk measurable_const))).mul
      ((measurable_numPropagator4_pair 1 Fin.elim0).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h3 : 0 ≤ numPropagator 4 1 Fin.elim0 x₃ y := by
      rw [numPropagator_def]; split_ifs <;> positivity
    rw [abs_of_nonneg h3]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (numPropagator4_spin1_abs_le _ _ _ _) (numPropagator4_spin1_abs_le _ _ _ _)
        (abs_nonneg _) (by rw [numPropagator_def]; split_ifs <;> positivity)) h3

private lemma continuousAt_real_Gamma {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x := by
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc : ContinuousAt (fun t : ℝ ↦ (Complex.Gamma (t : ℂ)).re) x :=
    Complex.continuous_re.continuousAt.comp
      ((Complex.continuousAt_Gamma (x : ℂ) hne).comp Complex.continuous_ofReal.continuousAt)
  exact hc

private lemma integral_inner_chain_reg {r : EuclideanSpace ℝ (Fin 4)} (hr : r ≠ 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    (Real.pi : ℝ) ^ (-(2 : ℝ)) *
        ∫ w : EuclideanSpace ℝ (Fin 4),
          inner ℝ w (r - w) * ‖w‖ ^ (-(4 - 2 * δ)) * ‖w - r‖ ^ (-(4 - 2 * δ)) =
      -(Real.Gamma (1 + δ) ^ 2 * Real.Gamma (1 - 2 * δ) /
        (Real.Gamma (1 + 2 * δ) * Real.Gamma (2 - δ) ^ 2)) * ‖r‖ ^ (-(2 - 4 * δ)) := by
  have hlam : lambdaDim 4 = 1 := by rw [lambdaDim_def]; norm_num
  have hnr : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have h0r : (0 : EuclideanSpace ℝ (Fin 4)) ≠ r := hr.symm
  have h1i := integrable_scalar_chain_convolution (by omega : 3 ≤ 4) (ν := 2 - δ) (μ := 2 - δ)
    (by linarith) (by linarith) (by rw [hlam]; linarith) (by rw [hlam]; linarith)
    (by rw [hlam]; linarith) h0r
  have h2i := integrable_scalar_chain_convolution (by omega : 3 ≤ 4) (ν := 1 - δ) (μ := 2 - δ)
    (by linarith) (by linarith) (by rw [hlam]; linarith) (by rw [hlam]; linarith)
    (by rw [hlam]; linarith) h0r
  have h3i := integrable_scalar_chain_convolution (by omega : 3 ≤ 4) (ν := 2 - δ) (μ := 1 - δ)
    (by linarith) (by linarith) (by rw [hlam]; linarith) (by rw [hlam]; linarith)
    (by rw [hlam]; linarith) h0r
  have hae : ∀ᵐ w : EuclideanSpace ℝ (Fin 4),
      inner ℝ w (r - w) * ‖w‖ ^ (-(4 - 2 * δ)) * ‖w - r‖ ^ (-(4 - 2 * δ)) =
        (1 / 2 : ℝ) *
          (‖r‖ ^ 2 * (numPropagator 4 (2 - δ) Fin.elim0 0 w *
              numPropagator 4 (2 - δ) Fin.elim0 w r) -
            numPropagator 4 (1 - δ) Fin.elim0 0 w * numPropagator 4 (2 - δ) Fin.elim0 w r -
            numPropagator 4 (2 - δ) Fin.elim0 0 w * numPropagator 4 (1 - δ) Fin.elim0 w r) := by
    filter_upwards [ae_ne_fin4 0, ae_ne_fin4 r] with w hw0 hwr
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hnwr : 0 < ‖w - r‖ := norm_sub_pos_iff.mpr hwr
    have hinner : inner ℝ w (r - w) = (1 / 2 : ℝ) * (‖r‖ ^ 2 - ‖w‖ ^ 2 - ‖w - r‖ ^ 2) := by
      have := norm_sub_sq_real w r
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      linarith
    have hq : ∀ (ν : ℝ), numPropagator 4 ν Fin.elim0 0 w = ‖w‖ ^ (-(2 * ν)) := fun ν ↦ by
      rw [numPropagator_of_ne 4 ν Fin.elim0 hw0.symm, Fin.prod_univ_zero, one_mul,
        Nat.cast_zero, add_zero, sub_zero, hlam]; ring_nf
    have hqr : ∀ (ν : ℝ), numPropagator 4 ν Fin.elim0 w r = ‖w - r‖ ^ (-(2 * ν)) := fun ν ↦ by
      rw [numPropagator_of_ne 4 ν Fin.elim0 hwr, Fin.prod_univ_zero, one_mul,
        Nat.cast_zero, add_zero, norm_sub_rev r w, hlam]; ring_nf
    rw [hq, hq, hqr, hqr, hinner]
    have hw2 : ‖w‖ ^ 2 * ‖w‖ ^ (-(4 - 2 * δ)) = ‖w‖ ^ (-(2 * (1 - δ))) := by
      rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_add hnw]; congr 1; norm_num; ring
    have hwr2 : ‖w - r‖ ^ 2 * ‖w - r‖ ^ (-(4 - 2 * δ)) = ‖w - r‖ ^ (-(2 * (1 - δ))) := by
      rw [← Real.rpow_natCast ‖w - r‖ 2, ← Real.rpow_add hnwr]; congr 1; norm_num; ring
    have he1 : -(2 * (2 - δ)) = -(4 - 2 * δ) := by ring
    rw [he1]
    calc
      1 / 2 * (‖r‖ ^ 2 - ‖w‖ ^ 2 - ‖w - r‖ ^ 2) * ‖w‖ ^ (-(4 - 2 * δ)) *
          ‖w - r‖ ^ (-(4 - 2 * δ))
        = 1 / 2 * (‖r‖ ^ 2 * (‖w‖ ^ (-(4 - 2 * δ)) * ‖w - r‖ ^ (-(4 - 2 * δ))) -
            (‖w‖ ^ 2 * ‖w‖ ^ (-(4 - 2 * δ))) * ‖w - r‖ ^ (-(4 - 2 * δ)) -
            ‖w‖ ^ (-(4 - 2 * δ)) * (‖w - r‖ ^ 2 * ‖w - r‖ ^ (-(4 - 2 * δ)))) := by ring
      _ = _ := by rw [hw2, hwr2]
  rw [integral_congr_ae hae, integral_const_mul]
  have hsub1 :
      ∫ a, (‖r‖ ^ 2 * (numPropagator 4 (2 - δ) Fin.elim0 0 a *
            numPropagator 4 (2 - δ) Fin.elim0 a r) -
          numPropagator 4 (1 - δ) Fin.elim0 0 a * numPropagator 4 (2 - δ) Fin.elim0 a r -
          numPropagator 4 (2 - δ) Fin.elim0 0 a * numPropagator 4 (1 - δ) Fin.elim0 a r) =
      (∫ a, (‖r‖ ^ 2 * (numPropagator 4 (2 - δ) Fin.elim0 0 a *
            numPropagator 4 (2 - δ) Fin.elim0 a r) -
          numPropagator 4 (1 - δ) Fin.elim0 0 a * numPropagator 4 (2 - δ) Fin.elim0 a r)) -
        ∫ a, numPropagator 4 (2 - δ) Fin.elim0 0 a * numPropagator 4 (1 - δ) Fin.elim0 a r :=
    integral_sub ((h1i.const_mul _).sub h2i) h3i
  have hsub2 :
      ∫ a, (‖r‖ ^ 2 * (numPropagator 4 (2 - δ) Fin.elim0 0 a *
            numPropagator 4 (2 - δ) Fin.elim0 a r) -
          numPropagator 4 (1 - δ) Fin.elim0 0 a * numPropagator 4 (2 - δ) Fin.elim0 a r) =
      (∫ a, ‖r‖ ^ 2 * (numPropagator 4 (2 - δ) Fin.elim0 0 a *
            numPropagator 4 (2 - δ) Fin.elim0 a r)) -
        ∫ a, numPropagator 4 (1 - δ) Fin.elim0 0 a * numPropagator 4 (2 - δ) Fin.elim0 a r :=
    integral_sub (h1i.const_mul _) h2i
  rw [hsub1, hsub2, integral_const_mul]
  have hc1 := integral_scalar_chain_convolution (by omega : 3 ≤ 4) (ν := 2 - δ) (μ := 2 - δ)
    (by linarith) (by linarith) (by rw [hlam]; linarith) (by rw [hlam]; linarith)
    (by rw [hlam]; linarith) h0r
  have hc2 := integral_scalar_chain_convolution (by omega : 3 ≤ 4) (ν := 1 - δ) (μ := 2 - δ)
    (by linarith) (by linarith) (by rw [hlam]; linarith) (by rw [hlam]; linarith)
    (by rw [hlam]; linarith) h0r
  have hc3 := integral_scalar_chain_convolution (by omega : 3 ≤ 4) (ν := 2 - δ) (μ := 1 - δ)
    (by linarith) (by linarith) (by rw [hlam]; linarith) (by rw [hlam]; linarith)
    (by rw [hlam]; linarith) h0r
  have hpi4 : (Real.pi : ℝ) ^ (-((4 : ℕ) : ℝ) / 2) = (Real.pi : ℝ) ^ (-(2 : ℝ)) := by
    congr 1; norm_num
  rw [hpi4] at hc1 hc2 hc3
  have hcomb :
      (Real.pi : ℝ) ^ (-(2 : ℝ)) *
          ((1 / 2 : ℝ) * (((‖r‖ ^ 2 * ∫ w, numPropagator 4 (2 - δ) Fin.elim0 0 w *
              numPropagator 4 (2 - δ) Fin.elim0 w r) -
            ∫ w, numPropagator 4 (1 - δ) Fin.elim0 0 w *
              numPropagator 4 (2 - δ) Fin.elim0 w r) -
            ∫ w, numPropagator 4 (2 - δ) Fin.elim0 0 w *
              numPropagator 4 (1 - δ) Fin.elim0 w r)) =
        (1 / 2 : ℝ) *
          (‖r‖ ^ 2 * ((Real.pi : ℝ) ^ (-(2 : ℝ)) * ∫ w, numPropagator 4 (2 - δ) Fin.elim0 0 w *
              numPropagator 4 (2 - δ) Fin.elim0 w r) -
            ((Real.pi : ℝ) ^ (-(2 : ℝ)) * ∫ w, numPropagator 4 (1 - δ) Fin.elim0 0 w *
              numPropagator 4 (2 - δ) Fin.elim0 w r) -
            ((Real.pi : ℝ) ^ (-(2 : ℝ)) * ∫ w, numPropagator 4 (2 - δ) Fin.elim0 0 w *
              numPropagator 4 (1 - δ) Fin.elim0 w r)) := by ring
  rw [hcomb, hc1, hc2, hc3]
  have hqr1 : ‖r‖ ^ 2 * numPropagator 4 (2 - δ + (2 - δ) - 1 - 1 / lambdaDim 4) Fin.elim0 0 r =
      ‖r‖ ^ (-(2 - 4 * δ)) := by
    rw [numPropagator_of_ne 4 _ Fin.elim0 h0r, Fin.prod_univ_zero, one_mul, Nat.cast_zero,
      add_zero, sub_zero, hlam, ← Real.rpow_natCast ‖r‖ 2, ← Real.rpow_add hnr]
    congr 1; norm_num; ring
  have hqr2 : numPropagator 4 (1 - δ + (2 - δ) - 1 - 1 / lambdaDim 4) Fin.elim0 0 r =
      ‖r‖ ^ (-(2 - 4 * δ)) := by
    rw [numPropagator_of_ne 4 _ Fin.elim0 h0r, Fin.prod_univ_zero, one_mul, Nat.cast_zero,
      add_zero, sub_zero, hlam]
    congr 1; ring
  have hqr3 : numPropagator 4 (2 - δ + (1 - δ) - 1 - 1 / lambdaDim 4) Fin.elim0 0 r =
      ‖r‖ ^ (-(2 - 4 * δ)) := by
    rw [numPropagator_of_ne 4 _ Fin.elim0 h0r, Fin.prod_univ_zero, one_mul, Nat.cast_zero,
      add_zero, sub_zero, hlam]
    congr 1; ring
  have hfac :
      (1 / 2 : ℝ) *
          (‖r‖ ^ 2 * (chainConvolutionCoeff (lambdaDim 4) (2 - δ) (2 - δ) 0 0 *
              numPropagator 4 (2 - δ + (2 - δ) - 1 - 1 / lambdaDim 4) Fin.elim0 0 r) -
            chainConvolutionCoeff (lambdaDim 4) (1 - δ) (2 - δ) 0 0 *
              numPropagator 4 (1 - δ + (2 - δ) - 1 - 1 / lambdaDim 4) Fin.elim0 0 r -
            chainConvolutionCoeff (lambdaDim 4) (2 - δ) (1 - δ) 0 0 *
              numPropagator 4 (2 - δ + (1 - δ) - 1 - 1 / lambdaDim 4) Fin.elim0 0 r) =
        ((1 / 2 : ℝ) * (chainConvolutionCoeff 1 (2 - δ) (2 - δ) 0 0 -
            chainConvolutionCoeff 1 (1 - δ) (2 - δ) 0 0 -
            chainConvolutionCoeff 1 (2 - δ) (1 - δ) 0 0)) * ‖r‖ ^ (-(2 - 4 * δ)) := by
    rw [← mul_assoc (‖r‖ ^ 2), mul_comm (‖r‖ ^ 2), mul_assoc, hqr1, hqr2, hqr3, hlam]; ring
  rw [hfac]
  congr 1
  simp only [chainConvolutionCoeff_def, Nat.cast_zero, zero_div, add_zero, sub_zero, one_mul]
  have hG1 : Real.Gamma (1 + δ) = δ * Real.Gamma δ := by
    rw [add_comm]; exact Real.Gamma_add_one hδ0.ne'
  have hG2 : Real.Gamma (1 + 2 * δ) = (2 * δ) * Real.Gamma (2 * δ) := by
    rw [add_comm]; exact Real.Gamma_add_one (by linarith)
  have hG3 : Real.Gamma (2 - 2 * δ) = (1 - 2 * δ) * Real.Gamma (1 - 2 * δ) := by
    rw [show (2 - 2 * δ : ℝ) = (1 - 2 * δ) + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  have hG4 : Real.Gamma (2 - δ) = (1 - δ) * Real.Gamma (1 - δ) := by
    rw [show (2 - δ : ℝ) = (1 - δ) + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  have hg_d : Real.Gamma δ ≠ 0 := (Real.Gamma_pos_of_pos hδ0).ne'
  have hg_2d : Real.Gamma (2 * δ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg_1md : Real.Gamma (1 - δ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg_2md : Real.Gamma (2 - δ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg_1p2d : Real.Gamma (1 + 2 * δ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hne_d : δ ≠ 0 := hδ0.ne'
  have hne_1md : (1 - δ : ℝ) ≠ 0 := by linarith
  have h1s : (1 + (1 - (2 - δ)) : ℝ) = δ := by ring
  have h2s : (1 + (1 - (1 - δ)) : ℝ) = 1 + δ := by ring
  have h3s : (2 - δ + (2 - δ) - 1 - 1 : ℝ) = 2 - 2 * δ := by ring
  have h4s : (2 + (2 - (2 - δ) - (2 - δ)) : ℝ) = 2 * δ := by ring
  have h5s : (1 - δ + (2 - δ) - 1 - 1 : ℝ) = 1 - 2 * δ := by ring
  have h6s : (2 + (2 - (1 - δ) - (2 - δ)) : ℝ) = 1 + 2 * δ := by ring
  have h7s : (2 - δ + (1 - δ) - 1 - 1 : ℝ) = 1 - 2 * δ := by ring
  have h8s : (2 + (2 - (2 - δ) - (1 - δ)) : ℝ) = 1 + 2 * δ := by ring
  rw [h1s, h2s, h3s, h4s, h5s, h6s, h7s, h8s, hG1, hG2, hG3, hG4]
  field_simp [hg_d, hg_2d, hg_1md, hg_2md, hg_1p2d, hne_d, hne_1md]
  ring

private lemma integral_inner_chain_4d {r : EuclideanSpace ℝ (Fin 4)} (hr : r ≠ 0) :
    (Real.pi : ℝ) ^ (-(2 : ℝ)) *
        ∫ w : EuclideanSpace ℝ (Fin 4),
          inner ℝ w (r - w) * ‖w‖ ^ (-(4 : ℝ)) * ‖w - r‖ ^ (-(4 : ℝ)) =
      -(‖r‖ ^ (-(2 : ℝ))) := by
  have hlam : lambdaDim 4 = 1 := by rw [lambdaDim_def]; norm_num
  have hnr : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have h0r : (0 : EuclideanSpace ℝ (Fin 4)) ≠ r := hr.symm
  let F : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ := fun δ w ↦
    inner ℝ w (r - w) * ‖w‖ ^ (-(4 - 2 * δ)) * ‖w - r‖ ^ (-(4 - 2 * δ))
  let bound : EuclideanSpace ℝ (Fin 4) → ℝ := fun w ↦
    numPropagator 4 (3 / 2) Fin.elim0 0 w * numPropagator 4 (3 / 2) Fin.elim0 w r +
    numPropagator 4 (3 / 2) Fin.elim0 0 w * numPropagator 4 (5 / 4) Fin.elim0 w r +
    numPropagator 4 (5 / 4) Fin.elim0 0 w * numPropagator 4 (3 / 2) Fin.elim0 w r +
    numPropagator 4 (5 / 4) Fin.elim0 0 w * numPropagator 4 (5 / 4) Fin.elim0 w r
  have hbound_int : Integrable bound :=
    (((integrable_scalar_chain_convolution (by omega : 3 ≤ 4) (by norm_num) (by norm_num)
        (by rw [hlam]; norm_num) (by rw [hlam]; norm_num) (by rw [hlam]; norm_num) h0r).add
      (integrable_scalar_chain_convolution (by omega : 3 ≤ 4) (by norm_num) (by norm_num)
        (by rw [hlam]; norm_num) (by rw [hlam]; norm_num) (by rw [hlam]; norm_num) h0r)).add
      (integrable_scalar_chain_convolution (by omega : 3 ≤ 4) (by norm_num) (by norm_num)
        (by rw [hlam]; norm_num) (by rw [hlam]; norm_num) (by rw [hlam]; norm_num) h0r)).add
      (integrable_scalar_chain_convolution (by omega : 3 ≤ 4) (by norm_num) (by norm_num)
        (by rw [hlam]; norm_num) (by rw [hlam]; norm_num) (by rw [hlam]; norm_num) h0r)
  have hpow_le : ∀ {t δ : ℝ}, 0 < t → 0 < δ → δ < 1 / 4 →
      t ^ (-(3 - 2 * δ)) ≤ t ^ (-(3 : ℝ)) + t ^ (-(5 / 2 : ℝ)) := by
    intro t δ ht hδ0 hδ4
    rcases le_or_gt t 1 with ht1 | ht1
    · have h1 : t ^ (-(3 - 2 * δ)) ≤ t ^ (-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
      linarith [Real.rpow_nonneg ht.le (-(5 / 2 : ℝ))]
    · have h2 : t ^ (-(3 - 2 * δ)) ≤ t ^ (-(5 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      linarith [Real.rpow_nonneg ht.le (-(3 : ℝ))]
  have hF_meas : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), AEStronglyMeasurable (F δ) volume := by
    refine Filter.Eventually.of_forall fun δ ↦ ?_
    have hm : Measurable (F δ) :=
      (((continuous_id.inner (continuous_const.sub continuous_id)).measurable).mul
        (continuous_norm.measurable.pow_const _)).mul
        ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const _)
    exact hm.aestronglyMeasurable
  have hF_bound : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ᵐ w : EuclideanSpace ℝ (Fin 4), ‖F δ w‖ ≤ bound w := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with δ ⟨hδ0, hδ4⟩
    filter_upwards [ae_ne_fin4 0, ae_ne_fin4 r] with w hw0 hwr
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hnwr : 0 < ‖w - r‖ := norm_sub_pos_iff.mpr hwr
    have hcs : |inner ℝ w (r - w)| ≤ ‖w‖ * ‖w - r‖ := by
      rw [← norm_sub_rev r w]; exact abs_real_inner_le_norm w (r - w)
    have hFabs : ‖F δ w‖ ≤ ‖w‖ ^ (-(3 - 2 * δ)) * ‖w - r‖ ^ (-(3 - 2 * δ)) := by
      simp only [F, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      calc
        |inner ℝ w (r - w)| * ‖w‖ ^ (-(4 - 2 * δ)) * ‖w - r‖ ^ (-(4 - 2 * δ))
          ≤ (‖w‖ * ‖w - r‖) * ‖w‖ ^ (-(4 - 2 * δ)) * ‖w - r‖ ^ (-(4 - 2 * δ)) := by gcongr
        _ = (‖w‖ * ‖w‖ ^ (-(4 - 2 * δ))) * (‖w - r‖ * ‖w - r‖ ^ (-(4 - 2 * δ))) := by ring
        _ = ‖w‖ ^ (-(3 - 2 * δ)) * ‖w - r‖ ^ (-(3 - 2 * δ)) := by
          conv_lhs =>
            arg 1; arg 1; rw [← Real.rpow_one ‖w‖]
          conv_lhs =>
            arg 2; arg 1; rw [← Real.rpow_one ‖w - r‖]
          rw [← Real.rpow_add hnw, ← Real.rpow_add hnwr]
          congr 2 <;> ring
    have hb_eq : bound w =
        (‖w‖ ^ (-(3 : ℝ)) + ‖w‖ ^ (-(5 / 2 : ℝ))) *
          (‖w - r‖ ^ (-(3 : ℝ)) + ‖w - r‖ ^ (-(5 / 2 : ℝ))) := by
      simp only [bound, numPropagator_of_ne 4 _ Fin.elim0 hw0.symm,
        numPropagator_of_ne 4 _ Fin.elim0 hwr, Fin.prod_univ_zero, one_mul, Nat.cast_zero,
        add_zero, sub_zero, norm_sub_rev r w, hlam]
      norm_num; ring
    rw [hb_eq]
    exact hFabs.trans (mul_le_mul (hpow_le hnw hδ0 hδ4) (hpow_le hnwr hδ0 hδ4)
      (Real.rpow_nonneg hnwr.le _) (by positivity))
  have hF_lim : ∀ᵐ w : EuclideanSpace ℝ (Fin 4),
      Filter.Tendsto (fun δ ↦ F δ w) (nhdsWithin (0 : ℝ) (Ioi 0))
        (nhds (inner ℝ w (r - w) * ‖w‖ ^ (-(4 : ℝ)) * ‖w - r‖ ^ (-(4 : ℝ)))) := by
    filter_upwards [ae_ne_fin4 0, ae_ne_fin4 r] with w hw0 hwr
    have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have hnwr : ‖w - r‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwr)
    have h1 : Filter.Tendsto (fun δ : ℝ ↦ -(4 - 2 * δ)) (nhdsWithin 0 (Ioi 0))
        (nhds (-(4 : ℝ))) := by
      have hc : Continuous (fun δ : ℝ ↦ -(4 - 2 * δ)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h2 : Filter.Tendsto (fun δ : ℝ ↦ ‖w‖ ^ (-(4 - 2 * δ))) (nhdsWithin 0 (Ioi 0))
        (nhds (‖w‖ ^ (-(4 : ℝ)))) :=
      Filter.Tendsto.rpow tendsto_const_nhds h1 (Or.inl hnw)
    have h3 : Filter.Tendsto (fun δ : ℝ ↦ ‖w - r‖ ^ (-(4 - 2 * δ))) (nhdsWithin 0 (Ioi 0))
        (nhds (‖w - r‖ ^ (-(4 : ℝ)))) :=
      Filter.Tendsto.rpow tendsto_const_nhds h1 (Or.inl hnwr)
    exact (tendsto_const_nhds.mul h2).mul h3
  have ht_lhs : Filter.Tendsto (fun δ ↦ (Real.pi : ℝ) ^ (-(2 : ℝ)) * ∫ w, F δ w)
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds ((Real.pi : ℝ) ^ (-(2 : ℝ)) *
        ∫ w, inner ℝ w (r - w) * ‖w‖ ^ (-(4 : ℝ)) * ‖w - r‖ ^ (-(4 : ℝ)))) :=
    tendsto_const_nhds.mul
      (tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int hF_lim)
  have ht_rhs : Filter.Tendsto
      (fun δ : ℝ ↦ -(Real.Gamma (1 + δ) ^ 2 * Real.Gamma (1 - 2 * δ) /
        (Real.Gamma (1 + 2 * δ) * Real.Gamma (2 - δ) ^ 2)) * ‖r‖ ^ (-(2 - 4 * δ)))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (-(‖r‖ ^ (-(2 : ℝ))))) := by
    have ht1 : Filter.Tendsto (fun δ : ℝ ↦ Real.Gamma (1 + δ))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hc : Continuous (fun δ : ℝ ↦ 1 + δ) := by fun_prop
      have h0 : Filter.Tendsto (fun δ : ℝ ↦ 1 + δ) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [Function.comp_def, Real.Gamma_one] using
        (continuousAt_real_Gamma (by norm_num : (0 : ℝ) < 1)).tendsto.comp h0
    have ht2 : Filter.Tendsto (fun δ : ℝ ↦ Real.Gamma (1 - 2 * δ))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hc : Continuous (fun δ : ℝ ↦ 1 - 2 * δ) := by fun_prop
      have h0 : Filter.Tendsto (fun δ : ℝ ↦ 1 - 2 * δ) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [Function.comp_def, Real.Gamma_one] using
        (continuousAt_real_Gamma (by norm_num : (0 : ℝ) < 1)).tendsto.comp h0
    have ht3 : Filter.Tendsto (fun δ : ℝ ↦ Real.Gamma (1 + 2 * δ))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hc : Continuous (fun δ : ℝ ↦ 1 + 2 * δ) := by fun_prop
      have h0 : Filter.Tendsto (fun δ : ℝ ↦ 1 + 2 * δ) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [Function.comp_def, Real.Gamma_one] using
        (continuousAt_real_Gamma (by norm_num : (0 : ℝ) < 1)).tendsto.comp h0
    have ht4 : Filter.Tendsto (fun δ : ℝ ↦ Real.Gamma (2 - δ))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hc : Continuous (fun δ : ℝ ↦ 2 - δ) := by fun_prop
      have h0 : Filter.Tendsto (fun δ : ℝ ↦ 2 - δ) (nhdsWithin 0 (Ioi 0)) (nhds 2) := by
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [Function.comp_def, Real.Gamma_two] using
        (continuousAt_real_Gamma (by norm_num : (0 : ℝ) < 2)).tendsto.comp h0
    have ht5 : Filter.Tendsto (fun δ : ℝ ↦ ‖r‖ ^ (-(2 - 4 * δ)))
        (nhdsWithin 0 (Ioi 0)) (nhds (‖r‖ ^ (-(2 : ℝ)))) := by
      have hc : Continuous (fun δ : ℝ ↦ -(2 - 4 * δ)) := by fun_prop
      have h0 : Filter.Tendsto (fun δ : ℝ ↦ -(2 - 4 * δ)) (nhdsWithin 0 (Ioi 0))
          (nhds (-(2 : ℝ))) := by
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      exact Filter.Tendsto.rpow tendsto_const_nhds h0 (Or.inl hnr.ne')
    have hcoeff : Filter.Tendsto
        (fun δ : ℝ ↦ -(Real.Gamma (1 + δ) ^ 2 * Real.Gamma (1 - 2 * δ) /
          (Real.Gamma (1 + 2 * δ) * Real.Gamma (2 - δ) ^ 2)))
        (nhdsWithin 0 (Ioi 0)) (nhds (-1 : ℝ)) := by
      have := (((ht1.pow 2).mul ht2).div (ht3.mul (ht4.pow 2)) (by norm_num)).neg
      simpa using this
    simpa using hcoeff.mul ht5
  have heq_ev : (fun δ ↦ (Real.pi : ℝ) ^ (-(2 : ℝ)) * ∫ w, F δ w) =ᶠ[nhdsWithin (0 : ℝ) (Ioi 0)]
      (fun δ ↦ -(Real.Gamma (1 + δ) ^ 2 * Real.Gamma (1 - 2 * δ) /
        (Real.Gamma (1 + 2 * δ) * Real.Gamma (2 - δ) ^ 2)) * ‖r‖ ^ (-(2 - 4 * δ))) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with δ ⟨hδ0, hδ4⟩
    exact integral_inner_chain_reg hr hδ0 hδ4
  exact tendsto_nhds_unique ht_lhs (ht_rhs.congr' heq_ev.symm)

private lemma cliffIntegral_spinHalf_chain {p q : EuclideanSpace ℝ (Fin 4)} (hpq : p ≠ q) :
    (Real.pi : ℝ) ^ (-(2 : ℝ)) •
        cliffIntegral (fun w : EuclideanSpace ℝ (Fin 4) ↦
          spinHalfPropagator 4 (3 / 2) w p * spinHalfPropagator 4 (3 / 2) q w) =
      -(‖q - p‖ ^ (-(2 : ℝ))) • (1 : Cl4) := by
  have hlam : lambdaDim 4 = 1 := by rw [lambdaDim_def]; norm_num
  have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin 4) ↦
      numPropagator 4 (3 / 2) Fin.elim0 p w * numPropagator 4 (3 / 2) Fin.elim0 w q) :=
    integrable_scalar_chain_convolution (by omega : 3 ≤ 4) (by norm_num) (by norm_num)
      (by rw [hlam]; norm_num) (by rw [hlam]; norm_num) (by rw [hlam]; norm_num) hpq
  have hint_ij : ∀ i j : Fin 4,
      Integrable (fun w : EuclideanSpace ℝ (Fin 4) ↦
        numPropagator 4 (3 / 2) ![i] p w * numPropagator 4 (3 / 2) ![j] w q) := by
    intro i j
    refine hdom.mono' ?_ (ae_of_all _ fun w ↦ ?_)
    · exact (((measurable_numPropagator4_pair (3 / 2) ![i]).comp
          (measurable_const.prodMk measurable_id)).mul
        ((measurable_numPropagator4_pair (3 / 2) ![j]).comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (numPropagator4_spin1_abs_le _ _ _ _) (numPropagator4_spin1_abs_le _ _ _ _)
        (abs_nonneg _) (by rw [numPropagator_def]; split_ifs <;> positivity)
  have hexp : (fun w : EuclideanSpace ℝ (Fin 4) ↦
      spinHalfPropagator 4 (3 / 2) w p * spinHalfPropagator 4 (3 / 2) q w) =
      fun w ↦ ∑ i : Fin 4, ∑ j : Fin 4,
        (numPropagator 4 (3 / 2) ![i] p w * numPropagator 4 (3 / 2) ![j] w q) •
          (gammaMat 4 i * gammaMat 4 j) := by
    ext w
    rw [spinHalfPropagator_eq_sum_gammaMat, spinHalfPropagator_eq_sum_gammaMat, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mul_smul_comm]
  rw [hexp, ← sum_sum_integral_smul_eq_cliffIntegral _ _ hint_ij]
  have hsymm : ∀ i j : Fin 4,
      (∫ w : EuclideanSpace ℝ (Fin 4),
        numPropagator 4 (3 / 2) ![i] p w * numPropagator 4 (3 / 2) ![j] w q) =
      ∫ w : EuclideanSpace ℝ (Fin 4),
        numPropagator 4 (3 / 2) ![j] p w * numPropagator 4 (3 / 2) ![i] w q := by
    intro i j
    rw [← integral_sub_left_eq_self (fun w ↦
      numPropagator 4 (3 / 2) ![i] p w * numPropagator 4 (3 / 2) ![j] w q) volume (p + q)]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [numPropagator_def]
    have e1 : (p = p + q - w) ↔ (w = q) := by
      rw [eq_sub_iff_add_eq, add_left_cancel_iff]
    have e2 : (p + q - w = q) ↔ (p = w) := by
      rw [sub_eq_iff_eq_add, add_comm p q, add_left_cancel_iff]
    have hsub1 : p + q - w - p = q - w := by abel
    have hsub2 : q - (p + q - w) = w - p := by abel
    simp only [e1, e2, hsub1, hsub2]
    split_ifs
    · ring
    · ring
    · ring
    · simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
      have c1 : (p + q - w) i - p i = q i - w i := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v i) hsub1; simpa using this
      have c2 : q j - (p + q - w) j = w j - p j := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v j) hsub2; simpa using this
      rw [c1, c2]; ring
  set I : Fin 4 → Fin 4 → ℝ := fun i j ↦
    ∫ w : EuclideanSpace ℝ (Fin 4),
      numPropagator 4 (3 / 2) ![i] p w * numPropagator 4 (3 / 2) ![j] w q
  have hoff : ∑ i : Fin 4, ∑ j : Fin 4,
      (if i = j then (0 : Cl4) else I i j • (gammaMat 4 i * gammaMat 4 j)) = 0 := by
    have hneg :
        (∑ i : Fin 4, ∑ j : Fin 4,
          if i = j then (0 : Cl4) else I i j • (gammaMat 4 i * gammaMat 4 j)) =
        -(∑ i : Fin 4, ∑ j : Fin 4,
          if i = j then (0 : Cl4) else I i j • (gammaMat 4 i * gammaMat 4 j)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte, gammaMat_anticomm 4 hji, smul_neg]
        dsimp only [I]
        rw [hsymm j i]
    have htwo : (2 : ℝ) •
        (∑ i : Fin 4, ∑ j : Fin 4,
          if i = j then (0 : Cl4) else I i j • (gammaMat 4 i * gammaMat 4 j)) = 0 := by
      rw [two_smul]; conv_rhs => rw [← add_neg_cancel
        (∑ i : Fin 4, ∑ j : Fin 4,
          if i = j then (0 : Cl4) else I i j • (gammaMat 4 i * gammaMat 4 j))]
      nth_rw 2 [hneg]
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hsplit : (∑ i : Fin 4, ∑ j : Fin 4, I i j • (gammaMat 4 i * gammaMat 4 j)) =
      (∑ i : Fin 4, I i i) • (1 : Cl4) := by
    have hdecomp : (∑ i : Fin 4, ∑ j : Fin 4, I i j • (gammaMat 4 i * gammaMat 4 j)) =
        (∑ i : Fin 4, ∑ j : Fin 4,
          if i = j then I i j • (gammaMat 4 i * gammaMat 4 j) else 0) +
        (∑ i : Fin 4, ∑ j : Fin 4,
          if i = j then 0 else I i j • (gammaMat 4 i * gammaMat 4 j)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hdecomp, hoff]
    simp only [add_zero, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [gammaMat_mul_self]
  change (Real.pi : ℝ) ^ (-(2 : ℝ)) •
    (∑ i : Fin 4, ∑ j : Fin 4, I i j • (gammaMat 4 i * gammaMat 4 j)) = _
  rw [hsplit, smul_smul]
  congr 1
  have hsum_int : ∑ i : Fin 4, I i i =
      ∫ w : EuclideanSpace ℝ (Fin 4),
        inner ℝ w ((q - p) - w) * ‖w‖ ^ (-(4 : ℝ)) * ‖w - (q - p)‖ ^ (-(4 : ℝ)) := by
    rw [← MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_ij i i,
      ← integral_add_right_eq_self _ p]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_fin4 0, ae_ne_fin4 (q - p)] with w hw0 hwqp
    have hpw : p ≠ w + p := fun h ↦ hw0 (by simpa using h.symm)
    have hwq : w + p ≠ q := fun h ↦ hwqp (eq_sub_of_add_eq h)
    have h1 : w + p - p = w := by abel
    have h2 : q - (w + p) = (q - p) - w := by abel
    have h3 : ‖(q - p) - w‖ = ‖w - (q - p)‖ := norm_sub_rev _ _
    have hsum_inner : ∑ i : Fin 4, ((w + p) i - p i) * (q i - (w + p) i) =
        inner ℝ w ((q - p) - w) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.add_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
      ring
    simp only [numPropagator_of_ne 4 (3 / 2) _ hpw, numPropagator_of_ne 4 (3 / 2) _ hwq,
      Fin.prod_univ_one, Matrix.cons_val_zero, Nat.cast_one, hlam, h1, h2, h3]
    have hpow4 : -(2 * (1 : ℝ) * (3 / 2) + 1) = -4 := by norm_num
    rw [hpow4]
    calc
      ∑ i : Fin 4, ((w + p) i - p i) * ‖w‖ ^ (-(4 : ℝ)) *
          ((q i - (w + p) i) * ‖w - (q - p)‖ ^ (-(4 : ℝ)))
        = (∑ i : Fin 4, ((w + p) i - p i) * (q i - (w + p) i)) *
          ‖w‖ ^ (-(4 : ℝ)) * ‖w - (q - p)‖ ^ (-(4 : ℝ)) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by rw [hsum_inner]
  rw [hsum_int]
  exact integral_inner_chain_4d (sub_ne_zero.mpr hpq.symm)

private lemma unitDiracSlash_mul_spinHalfPropagator_comm (D : ℕ) (ν : ℝ)
    {x y : EuclideanSpace ℝ (Fin D)} (_hx : x ≠ 0) (_hy : y ≠ 0) :
    unitDiracSlash D y * spinHalfPropagator D ν x y * unitDiracSlash D x =
      unitDiracSlash D x * spinHalfPropagator D ν x y * unitDiracSlash D y := by
  rw [spinHalfPropagator_def, unitDiracSlash_def, unitDiracSlash_def]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
  congr 1
  · ring
  · have h1 : diracSlash D y * (diracSlash D x - diracSlash D y) * diracSlash D x =
        diracSlash D y * (diracSlash D x * diracSlash D x) -
          (diracSlash D y * diracSlash D y) * diracSlash D x := by noncomm_ring
    have h2 : diracSlash D x * (diracSlash D x - diracSlash D y) * diracSlash D y =
        (diracSlash D x * diracSlash D x) * diracSlash D y -
          diracSlash D x * (diracSlash D y * diracSlash D y) := by noncomm_ring
    rw [h1, h2, diracSlash_sq, diracSlash_sq,
      Algebra.commutes (‖x‖ ^ 2) (diracSlash D y),
      Algebra.commutes (‖y‖ ^ 2) (diracSlash D x)]

private lemma unitDiracSlash_euclidInversion (D : ℕ) {x : EuclideanSpace ℝ (Fin D)} (hx : x ≠ 0) :
    unitDiracSlash D (euclidInversion x) = unitDiracSlash D x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [unitDiracSlash_def, unitDiracSlash_def, norm_euclidInversion, inv_inv, euclidInversion_def,
    diracSlash_smul, smul_smul]
  congr 1; field_simp [hnx.ne']

/-! ### 3. 4D Yukawa star integral and uniqueness identity (`fig:yukawaphi4`) -/

/-- The 4D Clifford-valued Yukawa star integral (`fig:yukawaphi4`, `Yukawaphi4.pdf`,
`gft2.tex:1954--1965`):
$\pi^{-2} \int_{\mathbb{R}^4} Q^\emptyset_1(x_3, y)\, S_{3/2}(y, x_1)\, S_{3/2}(x_2, y)\,
\mathrm{d}y$, expanded in the orthonormal gamma-matrix basis. -/
def yukawaStarIntegral (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 4)) :
    CliffordAlgebra (TauCeti.realCliffordForm 4 0) :=
  (Real.pi : ℝ) ^ (-(2 : ℝ)) •
    ∑ i : Fin 4, ∑ j : Fin 4,
      (∫ y : EuclideanSpace ℝ (Fin 4),
        numPropagator 4 (3 / 2) ![i] x₁ y *
          numPropagator 4 (3 / 2) ![j] y x₂ *
          numPropagator 4 1 Fin.elim0 x₃ y) •
      (gammaMat 4 i * gammaMat 4 j)

theorem yukawaStarIntegral_def (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 4)) :
    yukawaStarIntegral x₁ x₂ x₃ =
      (Real.pi : ℝ) ^ (-(2 : ℝ)) •
        ∑ i : Fin 4, ∑ j : Fin 4,
          (∫ y : EuclideanSpace ℝ (Fin 4),
            numPropagator 4 (3 / 2) ![i] x₁ y *
              numPropagator 4 (3 / 2) ![j] y x₂ *
              numPropagator 4 1 Fin.elim0 x₃ y) •
          (gammaMat 4 i * gammaMat 4 j) := by
  unfold yukawaStarIntegral; rfl

/-- Pointwise identification of the gamma-basis integrand of `yukawaStarIntegral` with the
Clifford product $Q^\emptyset_1(x_3, y) \cdot S_{3/2}(y, x_1) S_{3/2}(x_2, y)$. -/
theorem yukawaStarIntegrand_eq_sum (x₁ x₂ x₃ y : EuclideanSpace ℝ (Fin 4)) :
    ∑ i : Fin 4, ∑ j : Fin 4,
      (numPropagator 4 (3 / 2) ![i] x₁ y *
        numPropagator 4 (3 / 2) ![j] y x₂ *
        numPropagator 4 1 Fin.elim0 x₃ y) •
      (gammaMat 4 i * gammaMat 4 j) =
      numPropagator 4 1 Fin.elim0 x₃ y •
        (spinHalfPropagator 4 (3 / 2) y x₁ * spinHalfPropagator 4 (3 / 2) x₂ y) := by
  rw [spinHalfPropagator_eq_sum_gammaMat, spinHalfPropagator_eq_sum_gammaMat,
    Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_smul_comm, smul_smul]
  congr 1; ring

/-- 4D Yukawa star-triangle uniqueness identity (`fig:yukawaphi4`, `Yukawaphi4.pdf`,
`gft2.tex:1954--1965`): for pairwise distinct $x_1, x_2, x_3 \in \mathbb{R}^4$,
$\pi^{-2} \int_{\mathbb{R}^4} Q^\emptyset_1(x_3, y)\, S_{3/2}(y, x_1)\, S_{3/2}(x_2, y)\,
\mathrm{d}y = Q^\emptyset_1(x_1, x_2)\, S_{1/2}(x_3, x_1)\, S_{1/2}(x_2, x_3)$. -/
theorem yukawa_starTriangle_identity {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 4)}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    yukawaStarIntegral x₁ x₂ x₃ =
      numPropagator 4 1 Fin.elim0 x₁ x₂ •
        (spinHalfPropagator 4 (1 / 2) x₃ x₁ * spinHalfPropagator 4 (1 / 2) x₂ x₃) := by
  set a := x₁ - x₃
  set b := x₂ - x₃
  have ha : a ≠ 0 := sub_ne_zero.mpr h13
  have hb : b ≠ 0 := sub_ne_zero.mpr h23
  have hab : a ≠ b := fun h ↦ h12 (sub_left_inj.mp h)
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hta : euclidInversion a ≠ 0 := fun h ↦
    ha (by simpa [euclidInversion_involutive, euclidInversion_zero]
      using congrArg euclidInversion h)
  have htb : euclidInversion b ≠ 0 := fun h ↦
    hb (by simpa [euclidInversion_involutive, euclidInversion_zero]
      using congrArg euclidInversion h)
  have htab : euclidInversion a ≠ euclidInversion b := fun h ↦
    hab (by simpa [euclidInversion_involutive] using congrArg euclidInversion h)
  have hlam : lambdaDim 4 = 1 := by rw [lambdaDim_def]; norm_num
  have hstar_cliff : yukawaStarIntegral x₁ x₂ x₃ =
      (Real.pi : ℝ) ^ (-(2 : ℝ)) •
        cliffIntegral (fun y ↦ numPropagator 4 1 Fin.elim0 x₃ y •
          (spinHalfPropagator 4 (3 / 2) y x₁ * spinHalfPropagator 4 (3 / 2) x₂ y)) := by
    rw [yukawaStarIntegral_def]
    congr 1
    rw [sum_sum_integral_smul_eq_cliffIntegral _ _
      (fun i j ↦ integrable_yukawaStar_comp h12 h13 h23 i j)]
    exact cliffIntegral_congr_ae (ae_of_all _ fun y ↦ yukawaStarIntegrand_eq_sum x₁ x₂ x₃ y)
  set G : EuclideanSpace ℝ (Fin 4) → Cl4 := fun u ↦
    numPropagator 4 1 Fin.elim0 0 u •
      (spinHalfPropagator 4 (3 / 2) u a * spinHalfPropagator 4 (3 / 2) b u)
  have hG_shift : (fun u ↦ numPropagator 4 1 Fin.elim0 x₃ (u + x₃) •
      (spinHalfPropagator 4 (3 / 2) (u + x₃) x₁ *
        spinHalfPropagator 4 (3 / 2) x₂ (u + x₃))) = G := by
    ext u
    simp only [G, a, b, numPropagator_def, spinHalfPropagator_def, Fin.prod_univ_zero]
    have e3 : (x₃ = u + x₃) ↔ ((0 : EuclideanSpace ℝ (Fin 4)) = u) := by
      simp [eq_comm]
    have h1 : u + x₃ - x₁ = u - (x₁ - x₃) := by abel
    have h2 : x₂ - (u + x₃) = (x₂ - x₃) - u := by abel
    have h3 : u + x₃ - x₃ = u := by abel
    simp only [e3, h3, sub_zero]
    rw [← diracSlash_sub, ← diracSlash_sub, ← diracSlash_sub, ← diracSlash_sub, h1, h2]
  have hGm : ∀ s, Measurable (fun u ↦ cl4Basis.repr (G u) s) := fun s ↦ by
    have hfun : (fun u ↦ cl4Basis.repr (G u) s) = fun u ↦
        ∑ i : Fin 4, ∑ j : Fin 4,
          (numPropagator 4 (3 / 2) ![i] a u * numPropagator 4 (3 / 2) ![j] u b *
            numPropagator 4 1 Fin.elim0 0 u) *
            cl4Basis.repr (gammaMat 4 i * gammaMat 4 j) s := by
      ext u
      dsimp only [G]
      rw [← yukawaStarIntegrand_eq_sum a b 0 u, cl4Basis_repr_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cl4Basis_repr_finset_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [map_smul, smul_eq_mul]
    rw [hfun]
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    exact ((((measurable_numPropagator4_pair (3 / 2) ![i]).comp
          (measurable_const.prodMk measurable_id)).mul
        ((measurable_numPropagator4_pair (3 / 2) ![j]).comp
          (measurable_id.prodMk measurable_const))).mul
        ((measurable_numPropagator4_pair 1 Fin.elim0).comp
          (measurable_const.prodMk measurable_id))).mul_const _
  have hGi : ∀ s, Integrable (fun u ↦ cl4Basis.repr (G u) s) := fun s ↦ by
    have hfun : (fun u ↦ cl4Basis.repr (G u) s) = fun u ↦
        cl4Basis.repr (∑ i : Fin 4, ∑ j : Fin 4,
          (numPropagator 4 (3 / 2) ![i] a u * numPropagator 4 (3 / 2) ![j] u b *
            numPropagator 4 1 Fin.elim0 0 u) • (gammaMat 4 i * gammaMat 4 j)) s := by
      ext u
      exact congrArg (fun x ↦ cl4Basis.repr x s) (yukawaStarIntegrand_eq_sum a b 0 u).symm
    rw [hfun]
    exact integrable_cl4_repr_sum_sum _ _ (fun i j ↦ integrable_yukawaStar_comp hab ha hb i j) s
  have hinv_ae : ∀ᵐ w : EuclideanSpace ℝ (Fin 4),
      ‖w‖ ^ (-(8 : ℝ)) • G (euclidInversion w) =
        (‖a‖ ^ (-(3 : ℝ)) * ‖b‖ ^ (-(3 : ℝ))) •
          (unitDiracSlash 4 a *
            (spinHalfPropagator 4 (3 / 2) w (euclidInversion a) *
              spinHalfPropagator 4 (3 / 2) (euclidInversion b) w) *
            unitDiracSlash 4 b) := by
    filter_upwards [ae_ne_fin4 0] with w hw
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h1 := spinHalfPropagator_euclidInversion 4 (3 / 2) hw hta
    have h2 := spinHalfPropagator_euclidInversion 4 (3 / 2) htb hw
    rw [euclidInversion_involutive] at h1 h2
    rw [← unitDiracSlash_mul_spinHalfPropagator_comm 4 (3 / 2) hw hta] at h1
    rw [← unitDiracSlash_mul_spinHalfPropagator_comm 4 (3 / 2) htb hw] at h2
    rw [unitDiracSlash_euclidInversion 4 ha] at h1
    rw [unitDiracSlash_euclidInversion 4 hb] at h2
    have h3 : numPropagator 4 1 Fin.elim0 0 (euclidInversion w) = ‖w‖ ^ (2 : ℝ) := by
      have hw' : (0 : EuclideanSpace ℝ (Fin 4)) ≠ euclidInversion w := fun h ↦
        hw (by simpa [euclidInversion_involutive, euclidInversion_zero]
          using congrArg euclidInversion h.symm)
      rw [numPropagator_of_ne 4 1 Fin.elim0 hw', Fin.prod_univ_zero, one_mul,
        Nat.cast_zero, add_zero, sub_zero, norm_euclidInversion, hlam,
        Real.inv_rpow hnw.le, ← Real.rpow_neg hnw.le]
      congr 1; norm_num
    simp only [G, h1, h2, h3, hlam, norm_euclidInversion]
    simp only [neg_mul, mul_neg, neg_neg, smul_neg,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    have hprod_alg :
        unitDiracSlash 4 a * spinHalfPropagator 4 (3 / 2) w (euclidInversion a) *
            unitDiracSlash 4 w *
          (unitDiracSlash 4 w * spinHalfPropagator 4 (3 / 2) (euclidInversion b) w *
            unitDiracSlash 4 b) =
        unitDiracSlash 4 a *
          (spinHalfPropagator 4 (3 / 2) w (euclidInversion a) *
            spinHalfPropagator 4 (3 / 2) (euclidInversion b) w) *
          unitDiracSlash 4 b := by
      have hsq := unitDiracSlash_sq hw
      calc
        unitDiracSlash 4 a * spinHalfPropagator 4 (3 / 2) w (euclidInversion a) *
            unitDiracSlash 4 w *
          (unitDiracSlash 4 w * spinHalfPropagator 4 (3 / 2) (euclidInversion b) w *
            unitDiracSlash 4 b)
          = unitDiracSlash 4 a * spinHalfPropagator 4 (3 / 2) w (euclidInversion a) *
              (unitDiracSlash 4 w * unitDiracSlash 4 w) *
              spinHalfPropagator 4 (3 / 2) (euclidInversion b) w * unitDiracSlash 4 b := by
                simp only [mul_assoc]
        _ = _ := by rw [hsq, mul_one]; simp only [mul_assoc]
    rw [hprod_alg]
    congr 1
    have ha3 : (‖a‖⁻¹) ^ (2 * 1 * ((3 : ℝ) / 2)) = ‖a‖ ^ (-(3 : ℝ)) := by
      rw [Real.inv_rpow hna.le, ← Real.rpow_neg hna.le]; congr 1; norm_num
    have hb3 : (‖b‖⁻¹) ^ (2 * 1 * ((3 : ℝ) / 2)) = ‖b‖ ^ (-(3 : ℝ)) := by
      rw [Real.inv_rpow hnb.le, ← Real.rpow_neg hnb.le]; congr 1; norm_num
    have hw0 : ‖w‖ ^ (-(8 : ℝ)) * ‖w‖ ^ (2 : ℝ) * ‖w‖ ^ (2 * 1 * ((3 : ℝ) / 2)) *
        ‖w‖ ^ (2 * 1 * ((3 : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add hnw, ← Real.rpow_add hnw, ← Real.rpow_add hnw]
      have : -(8 : ℝ) + 2 + 2 * 1 * (3 / 2) + 2 * 1 * (3 / 2) = 0 := by norm_num
      rw [this, Real.rpow_zero]
    rw [ha3, hb3]
    calc
      _ = (‖w‖ ^ (-(8 : ℝ)) * ‖w‖ ^ (2 : ℝ) * ‖w‖ ^ (2 * 1 * ((3 : ℝ) / 2)) *
            ‖w‖ ^ (2 * 1 * ((3 : ℝ) / 2))) * (‖a‖ ^ (-(3 : ℝ)) * ‖b‖ ^ (-(3 : ℝ))) := by ring
      _ = _ := by rw [hw0, one_mul]
  have hchain_i : ∀ s, Integrable (fun w : EuclideanSpace ℝ (Fin 4) ↦
      cl4Basis.repr (spinHalfPropagator 4 (3 / 2) w (euclidInversion a) *
        spinHalfPropagator 4 (3 / 2) (euclidInversion b) w) s) := by
    have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin 4) ↦
        numPropagator 4 (3 / 2) Fin.elim0 (euclidInversion a) w *
          numPropagator 4 (3 / 2) Fin.elim0 w (euclidInversion b)) :=
      integrable_scalar_chain_convolution (by omega : 3 ≤ 4) (by norm_num) (by norm_num)
        (by rw [hlam]; norm_num) (by rw [hlam]; norm_num) (by rw [hlam]; norm_num) htab
    have hint_c : ∀ i j : Fin 4, Integrable (fun w : EuclideanSpace ℝ (Fin 4) ↦
        numPropagator 4 (3 / 2) ![i] (euclidInversion a) w *
          numPropagator 4 (3 / 2) ![j] w (euclidInversion b)) := fun i j ↦
      hdom.mono'
        ((((measurable_numPropagator4_pair (3 / 2) ![i]).comp
            (measurable_const.prodMk measurable_id)).mul
          ((measurable_numPropagator4_pair (3 / 2) ![j]).comp
            (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (numPropagator4_spin1_abs_le _ _ _ _)
            (numPropagator4_spin1_abs_le _ _ _ _) (abs_nonneg _)
            (by rw [numPropagator_def]; split_ifs <;> positivity))
    intro s
    have hfun : (fun w ↦ cl4Basis.repr (spinHalfPropagator 4 (3 / 2) w (euclidInversion a) *
        spinHalfPropagator 4 (3 / 2) (euclidInversion b) w) s) =
        fun w ↦ cl4Basis.repr (∑ i : Fin 4, ∑ j : Fin 4,
          (numPropagator 4 (3 / 2) ![i] (euclidInversion a) w *
            numPropagator 4 (3 / 2) ![j] w (euclidInversion b)) •
            (gammaMat 4 i * gammaMat 4 j)) s := by
      ext w
      refine congrArg (fun x ↦ cl4Basis.repr x s) ?_
      rw [spinHalfPropagator_eq_sum_gammaMat, spinHalfPropagator_eq_sum_gammaMat, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mul_smul_comm]
    rw [hfun]
    exact integrable_cl4_repr_sum_sum _ _ hint_c s
  let L : Cl4 →ₗ[ℝ] Cl4 := (LinearMap.mulRight ℝ (unitDiracSlash 4 b)).comp
    (LinearMap.mulLeft ℝ (unitDiracSlash 4 a))
  have hstepB : yukawaStarIntegral x₁ x₂ x₃ =
      (‖a‖ ^ (-(3 : ℝ)) * ‖b‖ ^ (-(3 : ℝ))) •
        (unitDiracSlash 4 a *
          ((Real.pi : ℝ) ^ (-(2 : ℝ)) •
            cliffIntegral (fun w ↦ spinHalfPropagator 4 (3 / 2) w (euclidInversion a) *
              spinHalfPropagator 4 (3 / 2) (euclidInversion b) w)) *
          unitDiracSlash 4 b) := by
    rw [hstar_cliff, ← cliffIntegral_add_right _ x₃, hG_shift,
      cliffIntegral_euclidInversion4 G hGm hGi, cliffIntegral_congr_ae hinv_ae,
      cliffIntegral_smul]
    have hL := cliffIntegral_map_linear L _ hchain_i
    simp only [L, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply] at hL
    rw [hL]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1; ring
  rw [hstepB, cliffIntegral_spinHalf_chain htab]
  simp only [mul_smul_comm, smul_mul_assoc, mul_one, smul_smul]
  have hba : 0 < ‖b - a‖ := norm_sub_pos_iff.mpr hab.symm
  have hba_eq : b - a = x₂ - x₁ := by simp [a, b]
  rw [norm_sub_rev (euclidInversion b), norm_sub_euclidInversion ha hb, norm_sub_rev a b, hba_eq,
    Real.rpow_neg (div_nonneg (by rw [← hba_eq]; exact hba.le) (mul_nonneg hna.le hnb.le)),
    Real.div_rpow (by rw [← hba_eq]; exact hba.le) (mul_nonneg hna.le hnb.le), inv_div,
    Real.mul_rpow hna.le hnb.le, div_eq_mul_inv (‖a‖ ^ _ * ‖b‖ ^ _),
    ← Real.rpow_neg (by rw [← hba_eq]; exact hba.le)]
  rw [unitDiracSlash_def, unitDiracSlash_def, spinHalfPropagator_def, spinHalfPropagator_def]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [numPropagator_of_ne 4 1 Fin.elim0 h12, Fin.prod_univ_zero, one_mul]
  simp only [Nat.cast_zero, add_zero, hlam]
  have hsl1 : diracSlash 4 x₃ - diracSlash 4 x₁ = -diracSlash 4 a := by
    rw [← diracSlash_sub, show x₃ - x₁ = (-1 : ℝ) • a by simp [a], diracSlash_smul]; simp
  have hsl2 : diracSlash 4 x₂ - diracSlash 4 x₃ = diracSlash 4 b := (diracSlash_sub 4 x₂ x₃).symm
  rw [hsl1, hsl2, neg_mul, smul_neg, ← neg_smul, norm_sub_rev x₃ x₁]
  congr 1
  have ha_pow :
      ‖a‖ ^ (-(3 : ℝ)) * ‖a‖ ^ (2 : ℝ) * ‖a‖⁻¹ = ‖a‖ ^ (-(2 * 1 * ((1 : ℝ) / 2) + 1)) := by
    rw [← Real.rpow_neg_one ‖a‖, ← Real.rpow_add hna, ← Real.rpow_add hna]
    congr 1; norm_num
  have hb_pow :
      ‖b‖ ^ (-(3 : ℝ)) * ‖b‖ ^ (2 : ℝ) * ‖b‖⁻¹ = ‖b‖ ^ (-(2 * 1 * ((1 : ℝ) / 2) + 1)) := by
    rw [← Real.rpow_neg_one ‖b‖, ← Real.rpow_add hnb, ← Real.rpow_add hnb]
    congr 1; norm_num
  have h12_pow : ‖x₂ - x₁‖ ^ (-(2 : ℝ)) = ‖x₂ - x₁‖ ^ (-(2 * 1 * (1 : ℝ))) := by
    congr 1; norm_num
  calc
    _ = -(‖x₂ - x₁‖ ^ (-(2 : ℝ)) *
          ((‖a‖ ^ (-(3 : ℝ)) * ‖a‖ ^ (2 : ℝ) * ‖a‖⁻¹) *
            (‖b‖ ^ (-(3 : ℝ)) * ‖b‖ ^ (2 : ℝ) * ‖b‖⁻¹))) := by ring
    _ = _ := by rw [ha_pow, hb_pow, h12_pow]; ring

end Papers.arxiv_2504_05850
end
