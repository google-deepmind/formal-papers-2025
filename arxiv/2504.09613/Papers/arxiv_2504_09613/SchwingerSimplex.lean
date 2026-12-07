module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Mathijs Fraaije,
   "Tropical sampling from Feynman measures", arXiv:2504.09613 (v2),
   https://arxiv.org/abs/2504.09613, DOI: https://doi.org/10.1016/j.cpc.2025.109846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09613.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Schwinger Identity and Open-Simplex Coordinate Transformation

Formalizes the scalar and product Schwinger parametrizations (`Sec 2.6`, `feynsamp.tex:258-265`)
and the change of variables from `(0, ∞)^{n+1}` to `(0, ∞) × openSimplex n` (`feynsamp.tex:267-269`)
under standard Lean axioms:

## Main declarations

- `Papers.«arxiv-2504.09613».schwinger_rpow_inv_eq`,
  `Papers.«arxiv-2504.09613».schwinger_ofReal_rpow_inv_eq`,
  `Papers.«arxiv-2504.09613».prod_rpow_inv_eq_lintegral`,
  `Papers.«arxiv-2504.09613».prod_propagator_rpow_inv_eq_lintegral`.
- `Papers.«arxiv-2504.09613».openSimplex`, `Papers.«arxiv-2504.09613».simplexLift`,
  `Papers.«arxiv-2504.09613».schwingerMap`, `Papers.«arxiv-2504.09613».injOn_schwingerMap`,
  `Papers.«arxiv-2504.09613».abs_det_fderiv_schwingerMap_eq`,
  `Papers.«arxiv-2504.09613».lintegral_Ioi_pi_eq_simplex`,
  `Papers.«arxiv-2504.09613».lintegral_Ioi_pi_schwinger_kernel_eq_simplex`.

## Source correspondence

- Section 2.6 (`feynsamp.tex:257-269`, Eqs. (20)-(23)): Schwinger parametrization and simplex
  reduction of the `(0, ∞)^{n+1}` Schwinger parameter integral.
-/

public section

namespace Papers.arxiv_2504_09613

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Schwinger Identity and Product Form -/

section SchwingerIdentity

/-- Scalar Schwinger identity (`feynsamp.tex:258`): `a ^ (-ν) = Γ(ν)⁻¹ ∫₀^∞ x^(ν-1) e^{-xa} dx`. -/
theorem schwinger_rpow_inv_eq {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) :
    a ^ (-ν) = (Real.Gamma ν)⁻¹ *
      ∫ x in Set.Ioi (0 : ℝ), x ^ (ν - 1) * Real.exp (-(x * a)) := by
  rw [show (fun x : ℝ ↦ x ^ (ν - 1) * Real.exp (-(x * a))) =
      fun x : ℝ ↦ x ^ (ν - 1) * Real.exp (-(a * x)) from funext fun x ↦ by rw [mul_comm x a],
    Real.integral_rpow_mul_exp_neg_mul_Ioi hν ha, one_div, Real.inv_rpow ha.le,
    ← Real.rpow_neg ha.le]
  field_simp [(Real.Gamma_pos_of_pos hν).ne']

/-- `ℝ≥0∞`-valued Lebesgue-integral Schwinger identity for `0 < a` and `0 < ν`. -/
theorem schwinger_ofReal_rpow_inv_eq {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) :
    ENNReal.ofReal (a ^ (-ν)) = ENNReal.ofReal (Real.Gamma ν)⁻¹ *
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ (ν - 1) * Real.exp (-(x * a))) := by
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (ν - 1) * Real.exp (-(x * a))) (Set.Ioi 0) := by
    have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hν ha
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gammaMeasure ν a) := integrable_const (1 : ℝ)
    rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hν ha] at h1
    have hc : a ^ ν / Real.Gamma ν ≠ 0 :=
      div_ne_zero (Real.rpow_pos_of_pos ha ν).ne' (Real.Gamma_pos_of_pos hν).ne'
    refine IntegrableOn.congr_fun (h1.const_mul (a ^ ν / Real.Gamma ν)⁻¹)
      (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, mul_one, mul_comm x a]; field_simp [hc]
  have hnn : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      0 ≤ x ^ (ν - 1) * Real.exp (-(x * a)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hx).le _) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.Gamma_pos_of_pos hν).le),
    ← schwinger_rpow_inv_eq ha hν]

/-- Finite-product Schwinger parametrization (`feynsamp.tex:265`) for positive `a`, `ν`. -/
theorem prod_rpow_inv_eq_lintegral {E : Type*} [Fintype E] {a ν : E → ℝ}
    (ha : ∀ e, 0 < a e) (hν : ∀ e, 0 < ν e) :
    ENNReal.ofReal (∏ e : E, (a e) ^ (ν e))⁻¹ =
      (∏ e : E, ENNReal.ofReal (Real.Gamma (ν e))⁻¹) *
        ∫⁻ x' in Set.univ.pi (fun _ : E ↦ Set.Ioi (0 : ℝ)),
          ∏ e : E, ENNReal.ofReal (x' e ^ (ν e - 1) * Real.exp (-(x' e * a e))) := by
  have hprod : (∏ e : E, (a e) ^ (ν e))⁻¹ = ∏ e : E, (a e) ^ (-ν e) := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun e _ ↦ (Real.rpow_neg (ha e).le _).symm
  rw [hprod, ENNReal.ofReal_prod_of_nonneg fun e _ ↦ Real.rpow_nonneg (ha e).le _]
  simp_rw [schwinger_ofReal_rpow_inv_eq (ha _) (hν _), Finset.prod_mul_distrib]
  congr 1; rw [volume_pi, Measure.restrict_pi_pi]
  exact (TauCeti.lintegral_fintype_prod_eq_prod
    (fun _ : E ↦ (volume : Measure ℝ).restrict (Set.Ioi 0))
    (f := fun e x ↦ ENNReal.ofReal (x ^ (ν e - 1) * Real.exp (-(x * a e))))
    fun e ↦ by fun_prop).symm

/-- Product Schwinger parametrization applied to Euclidean propagators (`feynsamp.tex:265`). -/
theorem prod_propagator_rpow_inv_eq_lintegral {ι E : Type*} [Fintype ι] [Fintype E] {D : ℕ}
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ)
    (k : ι → EuclideanSpace ℝ (Fin D)) (hD : ∀ e, 0 < propagator M p m e k)
    (hν : ∀ e, 0 < ν e) :
    ENNReal.ofReal (∏ e : E, (propagator M p m e k) ^ (ν e))⁻¹ =
      (∏ e : E, ENNReal.ofReal (Real.Gamma (ν e))⁻¹) *
        ∫⁻ x' in Set.univ.pi (fun _ : E ↦ Set.Ioi (0 : ℝ)),
          ∏ e : E, ENNReal.ofReal (x' e ^ (ν e - 1) *
            Real.exp (-(x' e * propagator M p m e k))) :=
  prod_rpow_inv_eq_lintegral hD hν

end SchwingerIdentity

/-! ### 2. Schwinger-to-Simplex Coordinate Change -/

section SimplexChangeOfVariables

/-- The open standard `n`-simplex `{y : Fin n → ℝ | (∀ i, 0 < y i) ∧ ∑ i, y i < 1}`. -/
def openSimplex (n : ℕ) : Set (Fin n → ℝ) := {y | (∀ i, 0 < y i) ∧ ∑ i, y i < 1}

/-- Unfolding characterization of `openSimplex`. -/
theorem openSimplex_def (n : ℕ) :
    openSimplex n = {y : Fin n → ℝ | (∀ i, 0 < y i) ∧ ∑ i, y i < 1} := by rw [openSimplex]

/-- Membership characterization for `openSimplex`. -/
@[simp] theorem mem_openSimplex_iff (n : ℕ) (y : Fin n → ℝ) :
    y ∈ openSimplex n ↔ (∀ i, 0 < y i) ∧ ∑ i, y i < 1 := by rw [openSimplex_def]; rfl

/-- `openSimplex n` is open in `Fin n → ℝ`. -/
theorem isOpen_openSimplex (n : ℕ) : IsOpen (openSimplex n) := by
  rw [openSimplex_def, Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i) continuous_const)

/-- `openSimplex n` is measurable. -/
theorem measurableSet_openSimplex (n : ℕ) :
    MeasurableSet (openSimplex n) := (isOpen_openSimplex n).measurableSet

/-- Lifting `y : Fin n → ℝ` to `(1 - ∑ i, y i, y 0, ..., y (n - 1))` in `Fin (n + 1) → ℝ`. -/
def simplexLift {n : ℕ} (y : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons (1 - ∑ i, y i) y

/-- Unfolding characterization of `simplexLift`. -/
theorem simplexLift_def {n : ℕ} (y : Fin n → ℝ) :
    simplexLift y = Fin.cons (1 - ∑ i, y i) y := by rw [simplexLift]

/-- Zeroth coordinate of `simplexLift`. -/
@[simp] theorem simplexLift_zero {n : ℕ} (y : Fin n → ℝ) :
    simplexLift y 0 = 1 - ∑ i, y i := by rw [simplexLift_def, Fin.cons_zero]

/-- Successor coordinates of `simplexLift`. -/
@[simp] theorem simplexLift_succ {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    simplexLift y (Fin.succ i) = y i := by rw [simplexLift_def, Fin.cons_succ]

/-- The lifted simplex coordinates sum to `1`. -/
@[simp] theorem sum_simplexLift {n : ℕ} (y : Fin n → ℝ) :
    ∑ e : Fin (n + 1), simplexLift y e = 1 := by
  rw [Fin.sum_univ_succ, simplexLift_zero]; simp_rw [simplexLift_succ]; ring

/-- Every coordinate of `simplexLift y` is strictly positive on `openSimplex n`. -/
theorem simplexLift_pos_of_mem {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    (e : Fin (n + 1)) : 0 < simplexLift y e := by
  rw [mem_openSimplex_iff] at hy
  exact Fin.cases (by rw [simplexLift_zero]; linarith [hy.2])
    (fun i ↦ by rw [simplexLift_succ]; exact hy.1 i) e

/-- `simplexLift` is continuous. -/
theorem continuous_simplexLift (n : ℕ) : Continuous (simplexLift (n := n)) :=
  continuous_pi_iff.mpr <| Fin.cases (by
    simp_rw [simplexLift_zero]; exact continuous_const.sub (by fun_prop))
    fun i ↦ by simp_rw [simplexLift_succ]; exact continuous_apply i

/-- `simplexLift` is measurable. -/
theorem measurable_simplexLift (n : ℕ) :
    Measurable (simplexLift (n := n)) := (continuous_simplexLift n).measurable

/-- The Schwinger-to-Feynman coordinate map `(t, y) ↦ t • simplexLift y` (`feynsamp.tex:267`). -/
def schwingerMap {n : ℕ} (p : ℝ × (Fin n → ℝ)) : Fin (n + 1) → ℝ :=
  fun e ↦ p.1 * simplexLift p.2 e

/-- Unfolding characterization of `schwingerMap`. -/
theorem schwingerMap_def {n : ℕ} (p : ℝ × (Fin n → ℝ)) :
    schwingerMap p = fun e ↦ p.1 * simplexLift p.2 e := funext fun _ ↦ by rw [schwingerMap]

/-- Pointwise evaluation of `schwingerMap`. -/
@[simp] theorem schwingerMap_apply {n : ℕ} (p : ℝ × (Fin n → ℝ)) (e : Fin (n + 1)) :
    schwingerMap p e = p.1 * simplexLift p.2 e := by rw [schwingerMap_def]

/-- The sum of the coordinates of `schwingerMap (t, y)` equals `t`. -/
theorem sum_schwingerMap {n : ℕ} (p : ℝ × (Fin n → ℝ)) :
    ∑ e : Fin (n + 1), schwingerMap p e = p.1 := by
  simp_rw [schwingerMap_apply, ← Finset.mul_sum, sum_simplexLift, mul_one]

/-- `schwingerMap` is continuous. -/
theorem continuous_schwingerMap (n : ℕ) : Continuous (schwingerMap (n := n)) :=
  continuous_pi_iff.mpr fun e ↦ by
    simp_rw [schwingerMap_apply]
    exact continuous_fst.mul
      ((continuous_apply e).comp ((continuous_simplexLift n).comp continuous_snd))

/-- `schwingerMap` is measurable. -/
theorem measurable_schwingerMap (n : ℕ) :
    Measurable (schwingerMap (n := n)) := (continuous_schwingerMap n).measurable

/-- `schwingerMap` is injective on `(0, ∞) × openSimplex n`. -/
theorem injOn_schwingerMap (n : ℕ) :
    Set.InjOn (schwingerMap (n := n)) (Set.Ioi (0 : ℝ) ×ˢ openSimplex n) := by
  rintro ⟨t₁, y₁⟩ ⟨ht₁, _⟩ ⟨t₂, y₂⟩ ⟨_, _⟩ h
  have ht_eq : t₁ = t₂ := by
    simpa only [sum_schwingerMap] using congr_arg (Finset.sum Finset.univ) h
  subst ht_eq; ext
  · rfl
  · rename_i i; have hi := congr_fun h (Fin.succ i)
    simp only [schwingerMap_apply, simplexLift_succ] at hi
    exact mul_left_cancel₀ (mem_Ioi.mp ht₁).ne' hi

/-- The image of `(0, ∞) × openSimplex n` under `schwingerMap` is `(0, ∞)^{n+1}`. -/
theorem image_schwingerMap (n : ℕ) :
    schwingerMap (n := n) '' (Set.Ioi (0 : ℝ) ×ˢ openSimplex n) =
      Set.univ.pi (fun _ : Fin (n + 1) ↦ Set.Ioi (0 : ℝ)) := by
  ext x; simp only [mem_image, mem_prod, mem_Ioi, mem_univ_pi]
  refine ⟨fun ⟨⟨t, y⟩, ⟨ht, hy⟩, h⟩ e ↦ (by
    rw [← h, schwingerMap_apply]; exact mul_pos ht (simplexLift_pos_of_mem hy e)), fun hx ↦ ?_⟩
  let t : ℝ := ∑ e : Fin (n + 1), x e
  have ht : 0 < t := lt_of_lt_of_le (hx 0)
    (Finset.single_le_sum (fun e _ ↦ (hx e).le) (Finset.mem_univ 0))
  refine ⟨(t, fun i ↦ x (Fin.succ i) / t), ⟨ht, (mem_openSimplex_iff n _).mpr
    ⟨fun i ↦ div_pos (hx (Fin.succ i)) ht, ?_⟩⟩, ?_⟩
  · rw [← Finset.sum_div, div_lt_one ht]; linarith [hx 0, Fin.sum_univ_succ x]
  · ext e; refine Fin.cases ?_ (fun i ↦ ?_) e
    · simp only [schwingerMap_apply, simplexLift_zero, ← Finset.sum_div]
      field_simp [ht.ne']; linarith [Fin.sum_univ_succ x]
    · simp only [schwingerMap_apply, simplexLift_succ]; exact mul_div_cancel₀ _ ht.ne'

/-- The Fréchet derivative of `schwingerMap` at `(t, y)`. -/
noncomputable def schwingerMapFDeriv {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    (ℝ × (Fin n → ℝ)) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun e ↦ Fin.cases
    ((1 - ∑ i, y i) • ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ) -
      t • (∑ i : Fin n, ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)))
    (fun i ↦ (y i) • ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ) +
      t • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))) e

/-- Pointwise evaluation of `schwingerMapFDeriv`. -/
@[simp] theorem schwingerMapFDeriv_apply {n : ℕ} (t : ℝ) (y : Fin n → ℝ)
    (v : ℝ × (Fin n → ℝ)) (e : Fin (n + 1)) :
    schwingerMapFDeriv t y v e =
      v.1 * simplexLift y e + t * (Fin.cons (- ∑ i, v.2 i) v.2 : Fin (n + 1) → ℝ) e := by
  refine Fin.cases ?_ (fun i ↦ ?_) e <;> simp [schwingerMapFDeriv] <;> ring

/-- Fréchet differentiability of `schwingerMap` at any `(t, y)`. -/
theorem hasFDerivAt_schwingerMap {n : ℕ} (p : ℝ × (Fin n → ℝ)) :
    HasFDerivAt (schwingerMap (n := n)) (schwingerMapFDeriv p.1 p.2) p := by
  rw [show schwingerMap (n := n) = fun q e ↦ q.1 * simplexLift q.2 e from
    funext fun q ↦ schwingerMap_def q, schwingerMapFDeriv, hasFDerivAt_pi]
  let pr : Fin n → (ℝ × (Fin n → ℝ)) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))
  refine Fin.cases ?_ (fun i ↦ ?_)
  · let Lsum : (ℝ × (Fin n → ℝ)) →L[ℝ] ℝ :=
      (∑ i : Fin n, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))
    have h1 : HasFDerivAt (fun q : ℝ × (Fin n → ℝ) ↦ 1 - ∑ i : Fin n, q.2 i) (-Lsum) p :=
      (((hasFDerivAt_const (1 : ℝ) p).sub Lsum.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by simp [Lsum, sum_apply])).congr_fderiv
        (zero_sub Lsum)
    refine ((hasFDerivAt_fst.mul h1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by simp [simplexLift_zero])).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v; simp [Fin.cases_zero, Lsum, sum_apply]; ring
  · have hproj : HasFDerivAt (fun q : ℝ × (Fin n → ℝ) ↦ q.2 i) (pr i) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp
        p hasFDerivAt_snd
    refine ((hasFDerivAt_fst.mul hproj).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by simp [simplexLift_succ])).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v; simp [Fin.cases_succ, pr]; ring

/-- Endomorphism version of `schwingerMap` on `Fin (n + 1) → ℝ`. -/
def schwingerEndo (n : ℕ) (z : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  schwingerMap (z 0, Fin.tail z)

/-- Unfolding characterization of `schwingerEndo`. -/
theorem schwingerEndo_def (n : ℕ) (z : Fin (n + 1) → ℝ) :
    schwingerEndo n z = schwingerMap (z 0, Fin.tail z) := by rw [schwingerEndo]

/-- Linear equivalence `(Fin (n + 1) → ℝ) ≃L[ℝ] (ℝ × (Fin n → ℝ))` splitting head and tail. -/
noncomputable def finSuccEquivProd (n : ℕ) : (Fin (n + 1) → ℝ) ≃L[ℝ] (ℝ × (Fin n → ℝ)) where
  toFun z := (z 0, Fin.tail z); invFun p := Fin.cons p.1 p.2; left_inv z := Fin.cons_self_tail z
  right_inv p := by ext <;> simp [Fin.tail]
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
  continuous_invFun := continuous_pi_iff.mpr <|
    Fin.cases (by simpa using continuous_fst) fun i ↦ (continuous_apply i).comp continuous_snd

/-- Fréchet derivative of `schwingerEndo n` at any `z : Fin (n + 1) → ℝ`. -/
theorem hasFDerivAt_schwingerEndo (n : ℕ) (z : Fin (n + 1) → ℝ) :
    HasFDerivAt (schwingerEndo n)
      ((schwingerMapFDeriv (z 0) (Fin.tail z)).comp (finSuccEquivProd n).toContinuousLinearMap)
      z := by
  rw [show schwingerEndo n = fun w ↦ schwingerMap (finSuccEquivProd n w) from
    funext fun w ↦ schwingerEndo_def n w]
  exact (hasFDerivAt_schwingerMap (z 0, Fin.tail z)).comp z (finSuccEquivProd n).hasFDerivAt

/-- Exact determinant of the derivative of `schwingerEndo n` at any `z`: `(z 0) ^ n`. -/
theorem det_fderiv_schwingerEndo (n : ℕ) (z : Fin (n + 1) → ℝ) :
    (fderiv ℝ (schwingerEndo n) z).det = (z 0) ^ n := by
  rw [(hasFDerivAt_schwingerEndo n z).fderiv]
  let A : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    ((schwingerMapFDeriv (z 0) (Fin.tail z)).comp (finSuccEquivProd n).toContinuousLinearMap :
      (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ))
  change LinearMap.det A = (z 0) ^ n; rw [← LinearMap.det_toMatrix' A]
  let B := LinearMap.toMatrix' A
  let E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then 1 else 0
  have hB : ∀ i j : Fin (n + 1), B i j =
      (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) 0 * simplexLift (Fin.tail z) i +
        z 0 * (Fin.cons (- ∑ l : Fin n, Fin.tail (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) l)
          (Fin.tail (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ)) : Fin (n + 1) → ℝ) i :=
    fun i j ↦ by simp only [B, A, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, finSuccEquivProd,
      schwingerMapFDeriv_apply]; rfl
  have hBss : ∀ l m : Fin n, B (Fin.succ l) (Fin.succ m) = if l = m then z 0 else 0 :=
    fun l m ↦ by rw [hB]; simp [Fin.tail, Pi.single_apply, Fin.succ_inj, eq_comm]
  have hE_succ : ∀ k l, E (Fin.succ k) l = if Fin.succ k = l then 1 else 0 := fun _ _ ↦ by
    simp [E, Fin.succ_ne_zero]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun i j (hji : j < i) ↦ by
      simp [E, hji.ne', (lt_of_le_of_lt (Fin.zero_le j) hji).ne']]
    exact Finset.prod_eq_one fun i _ ↦ by simp [E]
  have hEB_lower : (E * B).IsLowerTriangular := fun i j hij ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨m, rfl⟩
    · exact absurd hij (lt_irrefl _)
    · rw [Matrix.mul_apply, Fin.sum_univ_succ, show E 0 0 = 1 from by simp [E], one_mul,
        show B 0 (Fin.succ m) = - z 0 from by
          rw [hB]; simp [Fin.tail, Pi.single_apply, Fin.succ_inj],
        Finset.sum_congr rfl fun l _ ↦ show E 0 (Fin.succ l) * B (Fin.succ l) (Fin.succ m) =
          if l = m then z 0 else 0 from by simp [E, (Fin.succ_ne_zero l).symm, hBss l m],
        Finset.sum_ite_eq' Finset.univ m (fun _ ↦ z 0),
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ m) h]; ring
    · exact absurd hij (Fin.not_lt_zero _)
    · rw [Matrix.mul_apply]; simp_rw [hE_succ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h, hBss k m]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_lt_succ_iff.mp hij).ne
  have hEB_diag0 : (E * B) 0 0 = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ, show E 0 0 = 1 from by simp [E], one_mul,
      show B 0 0 = 1 - ∑ l : Fin n, z (Fin.succ l) from by rw [hB]; simp [Fin.tail]]
    simp_rw [show ∀ l : Fin n, E 0 (Fin.succ l) = 1 from fun l ↦ by
      simp [E, (Fin.succ_ne_zero l).symm], one_mul,
      show ∀ l : Fin n, B (Fin.succ l) 0 = z (Fin.succ l) from fun l ↦ by
        rw [hB]; simp [Fin.tail]]
    ring
  rw [show B.det = (E * B).det from by rw [Matrix.det_mul, hE_det, one_mul],
    Matrix.det_of_isLowerTriangular (E * B) hEB_lower, Fin.prod_univ_succ, hEB_diag0, one_mul]
  simp_rw [show ∀ k : Fin n, (E * B) (Fin.succ k) (Fin.succ k) = z 0 from fun k ↦ by
    rw [Matrix.mul_apply]; simp_rw [hE_succ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h, hBss k k]; simp,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Absolute Jacobian determinant of the Schwinger-to-simplex map (`feynsamp.tex:267-269`). -/
theorem abs_det_fderiv_schwingerMap_eq (n : ℕ) {t : ℝ} {y : Fin n → ℝ}
    (ht : t ∈ Set.Ioi (0 : ℝ)) (_hy : y ∈ openSimplex n) :
    |(fderiv ℝ (fun z : Fin (n + 1) → ℝ ↦ schwingerMap (z 0, Fin.tail z))
        (Fin.cons t y)).det| = t ^ n := by
  rw [show (fun z : Fin (n + 1) → ℝ ↦ schwingerMap (z 0, Fin.tail z)) = schwingerEndo n from
    funext fun z ↦ (schwingerEndo_def n z).symm, det_fderiv_schwingerEndo n (Fin.cons t y),
    Fin.cons_zero, abs_of_pos (pow_pos (mem_Ioi.mp ht) n)]

/-- Equivalent formulation of `abs_det_fderiv_schwingerMap_eq` via `fderiv ℝ schwingerMap`. -/
theorem abs_det_fderiv_schwingerMap_comp_eq (n : ℕ) {t : ℝ} {y : Fin n → ℝ}
    (ht : t ∈ Set.Ioi (0 : ℝ)) (hy : y ∈ openSimplex n) :
    |((fderiv ℝ (schwingerMap (n := n)) (t, y)).comp
      (finSuccEquivProd n).toContinuousLinearMap).det| = t ^ n := by
  rw [show (fderiv ℝ (schwingerMap (n := n)) (t, y)).comp
      (finSuccEquivProd n).toContinuousLinearMap = fderiv ℝ (schwingerEndo n) (Fin.cons t y) by
    rw [(hasFDerivAt_schwingerMap (t, y)).fderiv,
      (hasFDerivAt_schwingerEndo n (Fin.cons t y)).fderiv]
    simp [finSuccEquivProd, Fin.tail_cons]]
  exact abs_det_fderiv_schwingerMap_eq n ht hy

/-- Change of variables from `(0, ∞)^{n+1}` to `(0, ∞) × openSimplex n` (`feynsamp.tex:267`). -/
theorem lintegral_Ioi_pi_eq_simplex (n : ℕ) {g : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x' in Set.univ.pi (fun _ : Fin (n + 1) ↦ Set.Ioi (0 : ℝ)), g x' =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ n) *
        ∫⁻ y in openSimplex n, g (schwingerMap (t, y)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  let S := e ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ openSimplex n)
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ioi.prod (measurableSet_openSimplex n)).preimage e.measurable
  have himg_S : schwingerEndo n '' S = Set.univ.pi (fun _ : Fin (n + 1) ↦ Set.Ioi (0 : ℝ)) := by
    rw [← image_schwingerMap n]; ext x; simp only [mem_image, mem_preimage, S]
    refine ⟨fun ⟨z, hz, h⟩ ↦ ⟨e z, hz, h ▸ (schwingerEndo_def n z).symm⟩, ?_⟩
    rintro ⟨⟨t, y⟩, hty, rfl⟩
    exact ⟨Fin.cons t y, by simpa [e, Fin.tail_cons] using hty,
      by rw [schwingerEndo_def, Fin.cons_zero, Fin.tail_cons]⟩
  rw [← himg_S, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas
    (fun z _ ↦ (hasFDerivAt_schwingerEndo n z).hasFDerivWithinAt)
    (fun z₁ hz₁ z₂ hz₂ h ↦ by
      rw [schwingerEndo_def, schwingerEndo_def] at h
      exact e.injective (injOn_schwingerMap n hz₁ hz₂ h)) g,
    setLIntegral_congr_fun hS_meas fun z hz ↦ by
      rw [← (hasFDerivAt_schwingerEndo n z).fderiv, det_fderiv_schwingerEndo n z,
        abs_of_pos (pow_pos (show 0 < z 0 from hz.1) n), schwingerEndo_def],
    show (∫⁻ z in S, ENNReal.ofReal (z 0 ^ n) * g (schwingerMap (z 0, Fin.tail z))) =
      ∫⁻ z in S, ENNReal.ofReal ((e z).1 ^ n) * g (schwingerMap (e z)) from rfl,
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      ).setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin n → ℝ) ↦ ENNReal.ofReal (p.1 ^ n) * g (schwingerMap p))
      (Set.Ioi (0 : ℝ) ×ˢ openSimplex n), Measure.volume_eq_prod, setLIntegral_prod]
  · exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ lintegral_const_mul
      (ENNReal.ofReal (t ^ n))
      (hg.comp ((measurable_schwingerMap n).comp (measurable_const.prodMk measurable_id)))
  · exact ((measurable_fst.pow_const n).ennreal_ofReal.mul
      (hg.comp (measurable_schwingerMap n))).aemeasurable

/-- Schwinger-to-simplex reduction for the Schwinger propagator kernel (`feynsamp.tex:269`). -/
theorem lintegral_Ioi_pi_schwinger_kernel_eq_simplex (n : ℕ) (a ν : Fin (n + 1) → ℝ) :
    (∫⁻ x' in Set.univ.pi (fun _ : Fin (n + 1) ↦ Set.Ioi (0 : ℝ)),
        ∏ e : Fin (n + 1), ENNReal.ofReal (x' e ^ (ν e - 1) * Real.exp (-(x' e * a e)))) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ y in openSimplex n,
        ENNReal.ofReal (t ^ ((∑ e : Fin (n + 1), ν e) - 1) *
          (∏ e : Fin (n + 1), (simplexLift y e) ^ (ν e - 1)) *
          Real.exp (-(t * ∑ e : Fin (n + 1), simplexLift y e * a e))) := by
  have hg : Measurable fun x' : Fin (n + 1) → ℝ ↦
      ∏ e : Fin (n + 1), ENNReal.ofReal (x' e ^ (ν e - 1) * Real.exp (-(x' e * a e))) := by
    fun_prop
  rw [lintegral_Ioi_pi_eq_simplex n hg]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have htpos : 0 < t := mem_Ioi.mp ht
  have hmeas_y : Measurable fun y : Fin n → ℝ ↦ ∏ e : Fin (n + 1), ENNReal.ofReal
      (schwingerMap (t, y) e ^ (ν e - 1) * Real.exp (-(schwingerMap (t, y) e * a e))) :=
    hg.comp ((measurable_schwingerMap n).comp (measurable_const.prodMk measurable_id))
  rw [← lintegral_const_mul (ENNReal.ofReal (t ^ n)) hmeas_y]
  refine setLIntegral_congr_fun (measurableSet_openSimplex n) fun y hy ↦ ?_
  simp_rw [schwingerMap_apply]
  rw [← ENNReal.ofReal_prod_of_nonneg fun e _ ↦ mul_nonneg
      (Real.rpow_nonneg (mul_pos htpos (simplexLift_pos_of_mem hy e)).le _) (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (pow_nonneg htpos.le n)]; congr 1
  have hpow : ∀ e : Fin (n + 1), (t * simplexLift y e) ^ (ν e - 1) =
      t ^ (ν e - 1) * (simplexLift y e) ^ (ν e - 1) :=
    fun e ↦ Real.mul_rpow htpos.le (simplexLift_pos_of_mem hy e).le
  rw [Finset.prod_mul_distrib]; simp_rw [hpow, Finset.prod_mul_distrib, ← Real.exp_sum]
  rw [show ∏ e : Fin (n + 1), t ^ (ν e - 1) = t ^ ((∑ e : Fin (n + 1), ν e) - (n + 1 : ℝ)) from by
      rw [← Real.rpow_sum_of_pos htpos, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one],
    show ∑ e : Fin (n + 1), -(t * simplexLift y e * a e) =
        -(t * ∑ e : Fin (n + 1), simplexLift y e * a e) from by
      rw [Finset.sum_neg_distrib, Finset.mul_sum]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by ring),
    ← mul_assoc (t ^ n), ← mul_assoc (t ^ n),
    show t ^ n * t ^ ((∑ e : Fin (n + 1), ν e) - (n + 1 : ℝ)) =
      t ^ ((∑ e : Fin (n + 1), ν e) - 1) from by
      rw [← Real.rpow_natCast t n, ← Real.rpow_add htpos]; congr 1; ring]

end SimplexChangeOfVariables

end Papers.arxiv_2504_09613
