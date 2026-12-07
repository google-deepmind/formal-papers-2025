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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Projective Simplex Coordinates and Cheng–Wu Gauge Invariance

Formalizes the projective change of variables between the positive orthant and weighted Feynman
simplices (`Sec 2.6`, `feynsamp.tex:363-374`; `App A`, `feynsamp.tex:1074-1093`) and proves the
Cheng–Wu theorem for homogeneous integrands of degree `-(m + 1)` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2504.09613».posOrthant`, `Papers.«arxiv-2504.09613».unitOpenSimplex`,
  `Papers.«arxiv-2504.09613».unitSimplexLift`, `Papers.«arxiv-2504.09613».weightedSimplex`,
  `Papers.«arxiv-2504.09613».weightedSimplexLift`, `Papers.«arxiv-2504.09613».weightedProjMap`,
  `Papers.«arxiv-2504.09613».projSimplexMap`.
- `Papers.«arxiv-2504.09613».hasFDerivAt_weightedProjMap`,
  `Papers.«arxiv-2504.09613».det_fderiv_weightedProjMap`,
  `Papers.«arxiv-2504.09613».det_fderiv_projSimplexMap`.
- `Papers.«arxiv-2504.09613».lintegral_weightedSimplex_weightedProjMap`,
  `Papers.«arxiv-2504.09613».lintegral_unitOpenSimplex_projSimplexMap`,
  `Papers.«arxiv-2504.09613».integral_unitOpenSimplex_projSimplexMap`,
  `Papers.«arxiv-2504.09613».chengWu_weightedSimplex_eq_posOrthant`,
  `Papers.«arxiv-2504.09613».chengWu_unitOpenSimplex_eq_posOrthant`,
  `Papers.«arxiv-2504.09613».chengWu_weightedSimplex_eq_unitOpenSimplex`.

## Source correspondence

- Section 2.6 (`feynsamp.tex:374`) and Appendix A (`feynsamp.tex:1074-1093`, Eq. (43)):
  positive projective space parameterization, Jacobian determinant of `weightedProjMap`, and the
  Cheng–Wu projective gauge invariance theorem.
-/

public section

namespace Papers.arxiv_2504_09613

open Set MeasureTheory
open scoped ENNReal

/-! ### Projective Simplex Coordinates and Cheng–Wu Gauge Invariance -/

section ProjectiveSimplex

/-- Positive orthant `{y : Fin m → ℝ | ∀ i, 0 < y i}`. -/
def posOrthant (m : ℕ) : Set (Fin m → ℝ) := {y | ∀ i, 0 < y i}

/-- Unfolding characterization of `posOrthant`. -/
theorem posOrthant_def (m : ℕ) : posOrthant m = {y | ∀ i, 0 < y i} := by rw [posOrthant]

/-- Membership characterization for `posOrthant`. -/
@[simp] theorem mem_posOrthant_iff (m : ℕ) (y : Fin m → ℝ) :
    y ∈ posOrthant m ↔ ∀ i, 0 < y i := by rw [posOrthant_def]; rfl

/-- `posOrthant m` is measurable. -/
theorem measurableSet_posOrthant (m : ℕ) : MeasurableSet (posOrthant m) := by
  rw [show posOrthant m = ⋂ i : Fin m, {y | 0 < y i} from by ext y; simp]
  exact MeasurableSet.iInter fun i ↦
    (isOpen_lt continuous_const (continuous_apply i)).measurableSet

/-- Open unit simplex `{z : Fin m → ℝ | (∀ i, 0 < z i) ∧ ∑ i, z i < 1}`. -/
def unitOpenSimplex (m : ℕ) : Set (Fin m → ℝ) := {z | (∀ i, 0 < z i) ∧ ∑ i, z i < 1}

/-- Unfolding characterization of `unitOpenSimplex`. -/
theorem unitOpenSimplex_def (m : ℕ) :
    unitOpenSimplex m = {z | (∀ i, 0 < z i) ∧ ∑ i, z i < 1} := by rw [unitOpenSimplex]

/-- Membership characterization for `unitOpenSimplex`. -/
@[simp] theorem mem_unitOpenSimplex_iff (m : ℕ) (z : Fin m → ℝ) :
    z ∈ unitOpenSimplex m ↔ (∀ i, 0 < z i) ∧ ∑ i, z i < 1 := by rw [unitOpenSimplex_def]; rfl

/-- `unitOpenSimplex m` is measurable. -/
theorem measurableSet_unitOpenSimplex (m : ℕ) : MeasurableSet (unitOpenSimplex m) := by
  rw [show unitOpenSimplex m = (⋂ i : Fin m, {z | 0 < z i}) ∩ {z | ∑ i, z i < 1} from by
    ext z; simp]
  exact (MeasurableSet.iInter fun i ↦
      (isOpen_lt continuous_const (continuous_apply i)).measurableSet).inter
    (isOpen_lt (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
      continuous_const).measurableSet

/-- Lift `z : Fin m → ℝ` onto the unit hyperplane `∑ w = 1` in `Fin (m + 1) → ℝ`. -/
def unitSimplexLift {m : ℕ} (z : Fin m → ℝ) : Fin (m + 1) → ℝ := Fin.cons (1 - ∑ i, z i) z

/-- Unfolding characterization of `unitSimplexLift`. -/
theorem unitSimplexLift_def {m : ℕ} (z : Fin m → ℝ) :
    unitSimplexLift z = Fin.cons (1 - ∑ i, z i) z := by rw [unitSimplexLift]

/-- Zero-coordinate evaluation of `unitSimplexLift`. -/
@[simp] theorem unitSimplexLift_zero {m : ℕ} (z : Fin m → ℝ) :
    unitSimplexLift z 0 = 1 - ∑ i, z i := by rw [unitSimplexLift_def, Fin.cons_zero]

/-- Successor-coordinate evaluation of `unitSimplexLift`. -/
@[simp] theorem unitSimplexLift_succ {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    unitSimplexLift z i.succ = z i := by rw [unitSimplexLift_def, Fin.cons_succ]

/-- Positivity of every coordinate of `unitSimplexLift z` for `z ∈ unitOpenSimplex m`. -/
theorem unitSimplexLift_pos {m : ℕ} {z : Fin m → ℝ} (hz : z ∈ unitOpenSimplex m)
    (i : Fin (m + 1)) : 0 < unitSimplexLift z i := by
  have hz' := (mem_unitOpenSimplex_iff m z).mp hz
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [hz'.1, sub_pos.mpr hz'.2]

/-- Total sum of `unitSimplexLift z` equals `1`. -/
theorem sum_unitSimplexLift_eq_one {m : ℕ} (z : Fin m → ℝ) : ∑ i, unitSimplexLift z i = 1 := by
  rw [Fin.sum_univ_succ, unitSimplexLift_zero]; simp only [unitSimplexLift_succ, sub_add_cancel]

/-- Weighted open simplex `{z : Fin m → ℝ | (∀ i, 0 < z i) ∧ ∑ i, c i * z i < 1}`. -/
def weightedSimplex {m : ℕ} (c : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {z | (∀ i, 0 < z i) ∧ ∑ i, c i * z i < 1}

/-- Unfolding characterization of `weightedSimplex`. -/
theorem weightedSimplex_def {m : ℕ} (c : Fin m → ℝ) :
    weightedSimplex c = {z | (∀ i, 0 < z i) ∧ ∑ i, c i * z i < 1} := by rw [weightedSimplex]

/-- Membership characterization for `weightedSimplex`. -/
@[simp] theorem mem_weightedSimplex_iff {m : ℕ} (c z : Fin m → ℝ) :
    z ∈ weightedSimplex c ↔ (∀ i, 0 < z i) ∧ ∑ i, c i * z i < 1 := by
  rw [weightedSimplex_def]; rfl

/-- `weightedSimplex c` is measurable. -/
theorem measurableSet_weightedSimplex {m : ℕ} (c : Fin m → ℝ) :
    MeasurableSet (weightedSimplex c) := by
  rw [show weightedSimplex c = (⋂ i : Fin m, {z | 0 < z i}) ∩ {z | ∑ i, c i * z i < 1} from by
    ext z; simp]
  exact (MeasurableSet.iInter fun i ↦
      (isOpen_lt continuous_const (continuous_apply i)).measurableSet).inter
    (isOpen_lt (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (continuous_apply i)) continuous_const).measurableSet

/-- Unit-weight specialization `weightedSimplex (fun _ ↦ 1) = unitOpenSimplex m`. -/
@[simp] theorem weightedSimplex_ones (m : ℕ) :
    weightedSimplex (fun _ : Fin m ↦ (1 : ℝ)) = unitOpenSimplex m := by ext z; simp

/-- Lift `z` to the weighted Cheng-Wu hyperplane `c₀ * x₀ + ∑ c_k * x_{k+1} = 1`. -/
noncomputable def weightedSimplexLift {m : ℕ} (c₀ : ℝ) (c z : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (c₀⁻¹ * (1 - ∑ i, c i * z i)) z

/-- Unfolding characterization of `weightedSimplexLift`. -/
theorem weightedSimplexLift_def {m : ℕ} (c₀ : ℝ) (c z : Fin m → ℝ) :
    weightedSimplexLift c₀ c z = Fin.cons (c₀⁻¹ * (1 - ∑ i, c i * z i)) z := by
  rw [weightedSimplexLift]

/-- Zero-coordinate evaluation of `weightedSimplexLift`. -/
@[simp] theorem weightedSimplexLift_zero {m : ℕ} (c₀ : ℝ) (c z : Fin m → ℝ) :
    weightedSimplexLift c₀ c z 0 = c₀⁻¹ * (1 - ∑ i, c i * z i) := by
  rw [weightedSimplexLift_def, Fin.cons_zero]

/-- Successor-coordinate evaluation of `weightedSimplexLift`. -/
@[simp] theorem weightedSimplexLift_succ {m : ℕ} (c₀ : ℝ) (c z : Fin m → ℝ) (i : Fin m) :
    weightedSimplexLift c₀ c z i.succ = z i := by rw [weightedSimplexLift_def, Fin.cons_succ]

/-- Unit-weight specialization `weightedSimplexLift 1 (fun _ ↦ 1) = unitSimplexLift`. -/
@[simp] theorem weightedSimplexLift_ones {m : ℕ} :
    weightedSimplexLift (1 : ℝ) (fun _ : Fin m ↦ (1 : ℝ)) = unitSimplexLift := by
  ext z i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- Projective coordinate map `y ↦ (c₀ + ∑ k, c k * y k)⁻¹ • y`. -/
noncomputable def weightedProjMap {m : ℕ} (c₀ : ℝ) (c y : Fin m → ℝ) : Fin m → ℝ :=
  (c₀ + ∑ k, c k * y k)⁻¹ • y

/-- Unfolding characterization of `weightedProjMap`. -/
theorem weightedProjMap_def {m : ℕ} (c₀ : ℝ) (c y : Fin m → ℝ) :
    weightedProjMap c₀ c y = (c₀ + ∑ k, c k * y k)⁻¹ • y := by rw [weightedProjMap]

/-- Pointwise evaluation of `weightedProjMap`. -/
@[simp] theorem weightedProjMap_apply {m : ℕ} (c₀ : ℝ) (c y : Fin m → ℝ) (i : Fin m) :
    weightedProjMap c₀ c y i = (c₀ + ∑ k, c k * y k)⁻¹ * y i := by
  rw [weightedProjMap_def, Pi.smul_apply, smul_eq_mul]

/-- `weightedProjMap c₀ c` maps `posOrthant m` into `weightedSimplex c`. -/
theorem weightedProjMap_mem {m : ℕ} {c₀ : ℝ} {c y : Fin m → ℝ} (hc₀ : 0 < c₀)
    (hc : ∀ k, 0 ≤ c k) (hy : y ∈ posOrthant m) :
    weightedProjMap c₀ c y ∈ weightedSimplex c := by
  have hy' := (mem_posOrthant_iff m y).mp hy
  have hs : 0 < c₀ + ∑ k, c k * y k := by
    have : 0 ≤ ∑ k, c k * y k := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k) (hy' k).le
    linarith
  refine (mem_weightedSimplex_iff c _).mpr ⟨fun i ↦ mul_pos (inv_pos.mpr hs) (hy' i), ?_⟩
  simp_rw [weightedProjMap_apply, mul_left_comm (c _), ← Finset.mul_sum]
  rw [inv_mul_lt_one₀ hs]; linarith

/-- Lifting identity `weightedSimplexLift c₀ c (weightedProjMap c₀ c y) = s⁻¹ • Fin.cons 1 y`. -/
theorem weightedSimplexLift_weightedProjMap {m : ℕ} {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (c y : Fin m → ℝ)
    (hs : c₀ + ∑ k, c k * y k ≠ 0) :
    weightedSimplexLift c₀ c (weightedProjMap c₀ c y) =
      (c₀ + ∑ k, c k * y k)⁻¹ • Fin.cons (α := fun _ ↦ ℝ) 1 y := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [weightedSimplexLift_zero, weightedProjMap_apply, Pi.smul_apply, Fin.cons_zero,
      smul_eq_mul, mul_one]; simp_rw [mul_left_comm (c _), ← Finset.mul_sum]
    field_simp [hc₀, hs]; ring
  · simp [weightedSimplexLift_succ, weightedProjMap_apply]

/-- Standard projective simplex map `y ↦ (1 + ∑ k, y k)⁻¹ • y`. -/
noncomputable def projSimplexMap {m : ℕ} (y : Fin m → ℝ) : Fin m → ℝ :=
  weightedProjMap 1 (fun _ ↦ 1) y

/-- Unfolding characterization of `projSimplexMap`. -/
theorem projSimplexMap_def {m : ℕ} (y : Fin m → ℝ) :
    projSimplexMap y = weightedProjMap 1 (fun _ ↦ 1) y := by rw [projSimplexMap]

/-- Pointwise evaluation of `projSimplexMap`. -/
@[simp] theorem projSimplexMap_apply {m : ℕ} (y : Fin m → ℝ) (i : Fin m) :
    projSimplexMap y i = (1 + ∑ k, y k)⁻¹ * y i := by
  rw [projSimplexMap_def, weightedProjMap_apply]; simp

/-- `projSimplexMap` maps `posOrthant m` into `unitOpenSimplex m`. -/
theorem projSimplexMap_mem {m : ℕ} {y : Fin m → ℝ} (hy : y ∈ posOrthant m) :
    projSimplexMap y ∈ unitOpenSimplex m := by
  rw [projSimplexMap_def, ← weightedSimplex_ones m]
  exact weightedProjMap_mem one_pos (fun _ ↦ zero_le_one) hy

/-- Lifting identity for `projSimplexMap`. -/
theorem unitSimplexLift_projSimplexMap {m : ℕ} (y : Fin m → ℝ) (hs : 1 + ∑ k, y k ≠ 0) :
    unitSimplexLift (projSimplexMap y) = (1 + ∑ k, y k)⁻¹ • Fin.cons (α := fun _ ↦ ℝ) 1 y := by
  rw [← weightedSimplexLift_ones, projSimplexMap_def]
  simpa only [one_mul] using weightedSimplexLift_weightedProjMap one_ne_zero (fun _ ↦ 1) y
    (by simpa only [one_mul] using hs)

private noncomputable def weightedUnprojMap {m : ℕ} (c₀ : ℝ) (c z : Fin m → ℝ) : Fin m → ℝ :=
  (c₀ / (1 - ∑ k, c k * z k)) • z

private theorem weightedUnprojMap_right_inv {m : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) (c : Fin m → ℝ)
    {z : Fin m → ℝ} (hz : z ∈ weightedSimplex c) :
    weightedUnprojMap c₀ c z ∈ posOrthant m ∧
      weightedProjMap c₀ c (weightedUnprojMap c₀ c z) = z := by
  have h1 : 0 < 1 - ∑ k, c k * z k := sub_pos.mpr ((mem_weightedSimplex_iff c z).mp hz).2
  refine ⟨fun i ↦ mul_pos (div_pos hc₀ h1) (((mem_weightedSimplex_iff c z).mp hz).1 i), ?_⟩
  ext i; simp only [weightedProjMap_apply, weightedUnprojMap, Pi.smul_apply, smul_eq_mul]
  have hs : c₀ + ∑ k, c k * (c₀ / (1 - ∑ j, c j * z j) * z k) = c₀ / (1 - ∑ j, c j * z j) :=
    by simp_rw [mul_left_comm (c _), ← Finset.mul_sum]; field_simp [h1.ne']; ring
  rw [hs, inv_mul_cancel_left₀ (div_pos hc₀ h1).ne']

private theorem weightedUnprojMap_left_inv {m : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) {c : Fin m → ℝ}
    (hc : ∀ k, 0 ≤ c k) {y : Fin m → ℝ} (hy : y ∈ posOrthant m) :
    weightedUnprojMap c₀ c (weightedProjMap c₀ c y) = y := by
  have hs : 0 < c₀ + ∑ k, c k * y k := by
    have : 0 ≤ ∑ k, c k * y k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k) (((mem_posOrthant_iff m y).mp hy) k).le
    linarith
  ext i; simp only [weightedUnprojMap, weightedProjMap_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : 1 - ∑ k, c k * ((c₀ + ∑ j, c j * y j)⁻¹ * y k) = c₀ / (c₀ + ∑ j, c j * y j) := by
    simp_rw [mul_left_comm (c _), ← Finset.mul_sum]; field_simp [hs.ne']; ring
  rw [h1]; field_simp [hc₀.ne', hs.ne']

private theorem image_weightedProjMap_eq_weightedSimplex {m : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    {c : Fin m → ℝ} (hc : ∀ k, 0 ≤ c k) :
    weightedProjMap c₀ c '' posOrthant m = weightedSimplex c := by
  ext z; exact ⟨fun ⟨y, hy, heq⟩ ↦ heq ▸ weightedProjMap_mem hc₀ hc hy, fun hz ↦
    ⟨weightedUnprojMap c₀ c z, (weightedUnprojMap_right_inv hc₀ c hz).1,
      (weightedUnprojMap_right_inv hc₀ c hz).2⟩⟩

private theorem injOn_weightedProjMap {m : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) {c : Fin m → ℝ}
    (hc : ∀ k, 0 ≤ c k) : Set.InjOn (weightedProjMap c₀ c) (posOrthant m) :=
  fun _ h₁ _ h₂ heq ↦ by
    rw [← weightedUnprojMap_left_inv hc₀ hc h₁, heq, weightedUnprojMap_left_inv hc₀ hc h₂]

/-- Derivative linear map of `weightedProjMap c₀ c` at `y`. -/
noncomputable def weightedProjMapFDeriv {m : ℕ} (c₀ : ℝ) (c y : Fin m → ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  let s := c₀ + ∑ k, c k * y k
  let Lc : (Fin m → ℝ) →L[ℝ] ℝ := ∑ k : Fin m, c k • ContinuousLinearMap.proj k
  s⁻¹ • ContinuousLinearMap.id ℝ (Fin m → ℝ) + (-(s ^ 2)⁻¹ • Lc).smulRight y

/-- Fréchet differentiability of `weightedProjMap c₀ c` at `y` whenever `c₀ + ∑ c k * y k ≠ 0`. -/
theorem hasFDerivAt_weightedProjMap {m : ℕ} (c₀ : ℝ) (c y : Fin m → ℝ)
    (hs : c₀ + ∑ k, c k * y k ≠ 0) :
    HasFDerivAt (weightedProjMap c₀ c) (weightedProjMapFDeriv c₀ c y) y := by
  have hterm (k : Fin m) : HasFDerivAt (fun x : Fin m → ℝ ↦ c k • x k)
      (c k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) y :=
    (hasFDerivAt_apply k y).const_smul (c k)
  have hsum : HasFDerivAt (fun x : Fin m → ℝ ↦ ∑ k, c k * x k)
      (∑ k : Fin m, c k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) y := by
    simpa only [smul_eq_mul] using
      HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ hterm k)
  rw [show weightedProjMap c₀ c = (fun x : Fin m → ℝ ↦ (c₀ + ∑ k, c k * x k)⁻¹ • x) from
    funext fun x ↦ weightedProjMap_def c₀ c x]
  exact ((hasDerivAt_inv hs).comp_hasFDerivAt y (hsum.const_add c₀)).smul (hasFDerivAt_id y)

/-- Jacobian determinant of `weightedProjMap c₀ c` at `y`. -/
theorem det_fderiv_weightedProjMap {m : ℕ} {c₀ : ℝ} {c y : Fin m → ℝ}
    (hs : 0 < c₀ + ∑ k, c k * y k) :
    (weightedProjMapFDeriv c₀ c y).det = c₀ * (c₀ + ∑ k, c k * y k) ^ (-((m + 1 : ℕ) : ℝ)) := by
  let s := c₀ + ∑ k, c k * y k
  let M : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' (weightedProjMapFDeriv c₀ c y)
  have hM : M = s⁻¹ • ((1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.vecMulVec ((-s⁻¹) • y) c) := by
    ext i j; simp only [M, LinearMap.toMatrix'_apply, weightedProjMapFDeriv,
      ContinuousLinearMap.coe_coe, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, sum_apply, ContinuousLinearMap.proj_apply,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, s]
    by_cases hij : i = j <;> simp [hij, sq] <;> ring
  change LinearMap.det (weightedProjMapFDeriv c₀ c y : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = _
  rw [← LinearMap.det_toMatrix',
    show LinearMap.toMatrix' (weightedProjMapFDeriv c₀ c y) = M from rfl, hM, Matrix.det_smul,
    Matrix.det_add_vecMulVec, Matrix.adjugate_one, Matrix.det_one, Fintype.card_fin]
  have hsum : ∑ i : Fin m, ∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) j i *
      ((-s⁻¹ • y) i) * c j = -(s⁻¹ * ∑ i : Fin m, c i * y i) := by
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, show (1 : ℝ) + -(s⁻¹ * ∑ i : Fin m, c i * y i) = s⁻¹ * c₀ from by
      dsimp [s]; field_simp [hs.ne']; ring,
    Real.rpow_neg hs.le, Real.rpow_natCast, ← inv_pow, pow_succ']; ring

/-- Jacobian determinant of `projSimplexMap` at `y`. -/
theorem det_fderiv_projSimplexMap {m : ℕ} {y : Fin m → ℝ} (hs : 0 < 1 + ∑ k, y k) :
    (weightedProjMapFDeriv 1 (fun _ ↦ 1) y).det = (1 + ∑ k, y k) ^ (-((m + 1 : ℕ) : ℝ)) := by
  simpa only [one_mul] using
    det_fderiv_weightedProjMap (c₀ := 1) (c := fun _ ↦ 1) (by simpa only [one_mul] using hs)

/-- Change-of-variables Lebesgue integral from `weightedSimplex c` to `posOrthant m`. -/
theorem lintegral_weightedSimplex_weightedProjMap {m : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    {c : Fin m → ℝ} (hc : ∀ k, 0 ≤ c k) (g : (Fin m → ℝ) → ℝ≥0∞) :
    ∫⁻ z in weightedSimplex c, g z = ∫⁻ y in posOrthant m,
      ENNReal.ofReal (c₀ * (c₀ + ∑ k, c k * y k) ^ (-((m + 1 : ℕ) : ℝ))) *
        g (weightedProjMap c₀ c y) := by
  have hs : ∀ y ∈ posOrthant m, 0 < c₀ + ∑ k, c k * y k := fun y hy ↦ by
    have : 0 ≤ ∑ k, c k * y k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k) (((mem_posOrthant_iff m y).mp hy) k).le
    linarith
  rw [← image_weightedProjMap_eq_weightedSimplex hc₀ hc,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_posOrthant m)
      (fun y hy ↦ (hasFDerivAt_weightedProjMap c₀ c y (hs y hy).ne').hasFDerivWithinAt)
      (injOn_weightedProjMap hc₀ hc)]
  refine setLIntegral_congr_fun (measurableSet_posOrthant m) fun y hy ↦ ?_
  rw [det_fderiv_weightedProjMap (hs y hy),
    abs_of_pos (mul_pos hc₀ (Real.rpow_pos_of_pos (hs y hy) _))]

/-- Change-of-variables Lebesgue integral from `unitOpenSimplex m` to `posOrthant m`. -/
theorem lintegral_unitOpenSimplex_projSimplexMap {m : ℕ} (g : (Fin m → ℝ) → ℝ≥0∞) :
    ∫⁻ z in unitOpenSimplex m, g z = ∫⁻ y in posOrthant m,
      ENNReal.ofReal ((1 + ∑ k, y k) ^ (-((m + 1 : ℕ) : ℝ))) * g (projSimplexMap y) := by
  simpa [projSimplexMap_def] using
    lintegral_weightedSimplex_weightedProjMap (m := m) one_pos (fun _ ↦ zero_le_one) g

/-- Change-of-variables Bochner integral from `unitOpenSimplex m` to `posOrthant m`. -/
theorem integral_unitOpenSimplex_projSimplexMap {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : (Fin m → ℝ) → F) :
    ∫ z in unitOpenSimplex m, g z = ∫ y in posOrthant m,
      ((1 + ∑ k, y k) ^ (-((m + 1 : ℕ) : ℝ))) • g (projSimplexMap y) := by
  have hs : ∀ y ∈ posOrthant m, 0 < (1 : ℝ) + ∑ k, (1 : ℝ) * y k := fun y hy ↦ by
    have : 0 ≤ ∑ k, y k := Finset.sum_nonneg fun k _ ↦ (((mem_posOrthant_iff m y).mp hy) k).le
    simpa only [one_mul] using (by linarith : 0 < 1 + ∑ k, y k)
  rw [← weightedSimplex_ones m,
    ← image_weightedProjMap_eq_weightedSimplex (m := m) one_pos (fun _ ↦ zero_le_one),
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_posOrthant m)
      (fun y hy ↦ (hasFDerivAt_weightedProjMap 1 (fun _ ↦ 1) y
        (hs y hy).ne').hasFDerivWithinAt)
      (injOn_weightedProjMap one_pos fun _ ↦ zero_le_one)]
  refine setIntegral_congr_fun (measurableSet_posOrthant m) fun y hy ↦ ?_
  have h1 : 0 < 1 + ∑ k, y k := by simpa only [one_mul] using hs y hy
  rw [det_fderiv_projSimplexMap h1, abs_of_pos (Real.rpow_pos_of_pos h1 _), projSimplexMap_def]

/-- Cheng-Wu reduction from `weightedSimplex c` to `posOrthant m` for degree `-(m + 1)`. -/
theorem chengWu_weightedSimplex_eq_posOrthant {m : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    {c : Fin m → ℝ} (hc : ∀ k, 0 ≤ c k) (f : (Fin (m + 1) → ℝ) → ℝ≥0∞)
    (hf : ∀ (t : ℝ), 0 < t → ∀ u, f (t • u) = ENNReal.ofReal (t ^ (-((m + 1 : ℕ) : ℝ))) * f u) :
    (ENNReal.ofReal c₀)⁻¹ * ∫⁻ z in weightedSimplex c, f (weightedSimplexLift c₀ c z) =
      ∫⁻ y in posOrthant m, f (Fin.cons 1 y) := by
  rw [lintegral_weightedSimplex_weightedProjMap hc₀ hc,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc₀).ne')]
  refine setLIntegral_congr_fun (measurableSet_posOrthant m) fun y hy ↦ ?_
  have hs : 0 < c₀ + ∑ k, c k * y k := by
    have : 0 ≤ ∑ k, c k * y k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k) (((mem_posOrthant_iff m y).mp hy) k).le
    linarith
  rw [weightedSimplexLift_weightedProjMap hc₀.ne' c y hs.ne', hf _ (inv_pos.mpr hs), ← mul_assoc,
    ← mul_assoc, ← ENNReal.ofReal_inv_of_pos hc₀, ← ENNReal.ofReal_mul (inv_pos.mpr hc₀).le,
    ← ENNReal.ofReal_mul (mul_nonneg (inv_pos.mpr hc₀).le (mul_nonneg hc₀.le
      (Real.rpow_nonneg hs.le _))), Real.inv_rpow hs.le, Real.rpow_neg hs.le, inv_inv,
    Real.rpow_natCast, inv_mul_cancel_left₀ hc₀.ne', inv_mul_cancel₀ (pow_pos hs (m + 1)).ne',
    ENNReal.ofReal_one, one_mul]

/-- Unit-simplex reduction to `posOrthant m` for homogeneous functions of degree `-(m + 1)`. -/
theorem chengWu_unitOpenSimplex_eq_posOrthant {m : ℕ} (f : (Fin (m + 1) → ℝ) → ℝ≥0∞)
    (hf : ∀ (t : ℝ), 0 < t → ∀ u, f (t • u) = ENNReal.ofReal (t ^ (-((m + 1 : ℕ) : ℝ))) * f u) :
    ∫⁻ z in unitOpenSimplex m, f (unitSimplexLift z) =
      ∫⁻ y in posOrthant m, f (Fin.cons 1 y) := by
  simpa [weightedSimplex_ones, weightedSimplexLift_ones] using
    chengWu_weightedSimplex_eq_posOrthant (m := m) one_pos (fun _ ↦ zero_le_one) f hf

/-- **Cheng-Wu Theorem** on `weightedSimplex c` vs `unitOpenSimplex m`. -/
theorem chengWu_weightedSimplex_eq_unitOpenSimplex {m : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    {c : Fin m → ℝ} (hc : ∀ k, 0 ≤ c k) (f : (Fin (m + 1) → ℝ) → ℝ≥0∞)
    (hf : ∀ (t : ℝ), 0 < t → ∀ u, f (t • u) = ENNReal.ofReal (t ^ (-((m + 1 : ℕ) : ℝ))) * f u) :
    (ENNReal.ofReal c₀)⁻¹ * ∫⁻ z in weightedSimplex c, f (weightedSimplexLift c₀ c z) =
      ∫⁻ z in unitOpenSimplex m, f (unitSimplexLift z) := by
  rw [chengWu_weightedSimplex_eq_posOrthant hc₀ hc f hf,
    chengWu_unitOpenSimplex_eq_posOrthant f hf]

end ProjectiveSimplex

end Papers.arxiv_2504_09613
