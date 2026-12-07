module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Fadel, Henrique N. Sá Earp, Tomás S. R. Silva, "The exterior derivative and the mean value
equality in \mathbb{R}^n", arXiv:2510.00999v3 (dated 2026-03-24), https://arxiv.org/abs/2510.00999.
Original paper copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_00999.FluxCompatibility

import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Numerical Exterior Derivative, Convergence, and Examples in $\mathbb{R}^3$

Formalizes the black-box sampler, the centered $(k + 1)$-cube block and face centers, the
numerical exterior derivative, convergence as $\varepsilon \to 0^+$ at differentiable points,
exactness on all affine forms, and worked examples in $\mathbb{R}^3$.

## Main declarations

- `coordWedgeForm_basisFun_of_ne`, `sampleForm`, `sampleForm_def`, `sampleForm_basisFun`,
  `sampleForm_eq_self`, `sampleForm_eq_iff`: black-box antisymmetrized sampler.
- `centeredCubeBox`, `boxVolume_centeredCubeBox`, `centeredCubeMap`, `centeredCubeBlock`,
  `centeredCubeFaceCenter`: centered cube $[-\varepsilon, \varepsilon]^{k + 1}$ and face centers.
- `numericalExtDerivCoeff`, `numericalExtDerivCoeff_eq_centeredDiff`,
  `numericalExtDerivCoeff_eq_faceCenter_quadrature`, `numericalExtDeriv`: numerical exterior
  derivative and face-center quadrature derivation.
- `tendsto_numericalExtDerivCoeff_of_differentiableAt`,
  `tendsto_numericalExtDeriv_of_differentiableAt`, `numericalExtDeriv_eq_extDeriv_of_affine`:
  convergence and exactness on affine forms.
- `numericalExtDerivCoeff_oneForm`, `numericalExtDerivCoeff_twoForm_R3`,
  `example_radial_oneForm_R3`, `example_twoForm_R3`: low-degree formulas and $\mathbb{R}^3$
  examples.

## Source correspondence

Corresponds to `sections/numerical_exterior_derivative.tex`:
- Algorithm 1 (`sections/numerical_exterior_derivative.tex:12–26`): `sampleForm`,
  `sampleForm_basisFun`, `sampleForm_eq_self`, `sampleForm_eq_iff`.
- Centered cube and face-center quadrature (Eq. (14)–Eq. (15),
  `sections/numerical_exterior_derivative.tex:28–64`): `centeredCubeBox`, `centeredCubeMap`,
  `centeredCubeBlock`, `centeredCubeFaceCenter`, `numericalExtDerivCoeff`,
  `numericalExtDerivCoeff_eq_faceCenter_quadrature`.
- Algorithm 2 (`sections/numerical_exterior_derivative.tex:67–118`): `numericalExtDeriv`,
  `tendsto_numericalExtDeriv_of_differentiableAt`, `numericalExtDeriv_eq_extDeriv_of_affine`.
- Example 3 and Table 1 (`sections/numerical_exterior_derivative.tex:122–161`):
  `numericalExtDerivCoeff_oneForm`, `example_radial_oneForm_R3`.
- Example 4 and Table 2 (`sections/numerical_exterior_derivative.tex:163–236`):
  `numericalExtDerivCoeff_twoForm_R3`, `example_twoForm_R3`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Finset
open scoped NNReal ENNReal Topology BoxIntegral

namespace Papers.arxiv_2510_00999

/-! ### Black-Box Sampler -/

section BlackBoxSampler

/-- Evaluating `coordWedgeForm I` on the basis tuple of a distinct multi-index `J ≠ I` gives `0`. -/
theorem coordWedgeForm_basisFun_of_ne {n k : ℕ} {I J : Fin k ↪o Fin n} (h : I ≠ J) :
    coordWedgeForm I (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (J r)) = 0 := by
  classical
  have hex : ∃ r : Fin k, ∀ s : Fin k, J r ≠ I s := by
    by_contra hall; push Not at hall
    have hsub : Finset.univ.image J ⊆ Finset.univ.image I := fun a ha ↦ by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨s, hs⟩ := hall r; exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs.symm⟩
    have hcard : (Finset.univ.image I).card ≤ (Finset.univ.image J).card := by
      rw [Finset.card_image_of_injective _ I.injective,
        Finset.card_image_of_injective _ J.injective]
    have hrange : Set.range I = Set.range J := by
      simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
        congrArg (fun s : Finset (Fin n) ↦ (s : Set (Fin n)))
          (Finset.eq_of_subset_of_card_le hsub hcard).symm
    exact h (RelEmbedding.ext fun r ↦
      congrFun ((StrictMono.range_inj_of_wellFoundedLT I.strictMono J.strictMono).mp hrange) r)
  obtain ⟨r, hr⟩ := hex
  rw [coordWedgeForm_apply]
  refine Matrix.det_eq_zero_of_row_eq_zero r fun s ↦ ?_
  simp only [Matrix.of_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply, ite_eq_right_iff]
  exact fun heq ↦ absurd heq.symm (hr s)

/-- Black-box antisymmetrized `k`-form reconstructed from sampled scalar values on all strictly
increasing multi-indices `I : Fin k ↪o Fin n`. -/
def sampleForm {n k : ℕ} (a : (Fin k ↪o Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ :=
  ∑ I : Fin k ↪o Fin n, a I • coordWedgeForm I

/-- Unfolding formula for `sampleForm`. -/
theorem sampleForm_def {n k : ℕ} (a : (Fin k ↪o Fin n) → ℝ) :
    sampleForm a = ∑ I : Fin k ↪o Fin n, a I • coordWedgeForm I := by rfl

/-- Evaluating `sampleForm a` on the increasing basis tuple `J` recovers `a J`. -/
theorem sampleForm_basisFun {n k : ℕ} (a : (Fin k ↪o Fin n) → ℝ) (J : Fin k ↪o Fin n) :
    sampleForm a (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (J r)) = a J := by
  rw [sampleForm_def]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single J (fun I _ hIJ ↦ by rw [coordWedgeForm_basisFun_of_ne hIJ, mul_zero])
    (fun hJ ↦ absurd (Finset.mem_univ J) hJ), coordWedgeForm_basisFun_self, mul_one]

/-- Sampling `η` on all increasing standard basis tuples and applying `sampleForm` recovers `η`. -/
theorem sampleForm_eq_self {n k : ℕ} (η : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    sampleForm (fun I ↦ η (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (I r))) = η :=
  (form_eq_sum_coordWedgeForm η).symm

/-- `sampleForm a = η` iff `a` matches the increasing standard basis evaluations of `η`. -/
theorem sampleForm_eq_iff {n k : ℕ} {a : (Fin k ↪o Fin n) → ℝ}
    {η : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ} : sampleForm a = η ↔
      ∀ I : Fin k ↪o Fin n, a I = η (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (I r)) :=
  ⟨fun h I ↦ by rw [← h, sampleForm_basisFun],
    fun h ↦ by rw [← sampleForm_eq_self η]; exact congrArg sampleForm (funext h)⟩

end BlackBoxSampler

/-! ### Centered $(k + 1)$-Cube Block and Face Centers -/

section CenteredCubeBlock

/-- The centered `(k + 1)`-cube box `[-ε, ε]^{k + 1}` in `ℝ^{k + 1}`. -/
def centeredCubeBox (k : ℕ) (ε : ℝ) (hε : 0 < ε) : BoxIntegral.Box (Fin (k + 1)) where
  lower _ := -ε; upper _ := ε; lower_lt_upper _ := by linarith

/-- Lower coordinate bound of `centeredCubeBox`. -/
@[simp] theorem centeredCubeBox_lower (k : ℕ) (ε : ℝ) (hε : 0 < ε) (i : Fin (k + 1)) :
    (centeredCubeBox k ε hε).lower i = -ε := by rfl

/-- Upper coordinate bound of `centeredCubeBox`. -/
@[simp] theorem centeredCubeBox_upper (k : ℕ) (ε : ℝ) (hε : 0 < ε) (i : Fin (k + 1)) :
    (centeredCubeBox k ε hε).upper i = ε := by rfl

/-- The Euclidean volume of `centeredCubeBox k ε hε` is `(2 * ε) ^ (k + 1)`. -/
theorem boxVolume_centeredCubeBox (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    boxVolume (centeredCubeBox k ε hε) = (2 * ε) ^ (k + 1) := by simp [boxVolume_def, two_mul]

/-- The Euclidean volume of each `k`-dimensional face of `centeredCubeBox` is `(2 * ε) ^ k`. -/
theorem boxVolume_centeredCubeBox_face (k : ℕ) (ε : ℝ) (hε : 0 < ε) (i : Fin (k + 1)) :
    boxVolume ((centeredCubeBox k ε hε).face i) = (2 * ε) ^ k := by
  simp [boxVolume_def, BoxIntegral.Box.face, two_mul]

/-- Affine parametrization `t ↦ x + ∑ i, t i • e_{Q i}` of the centered `(k + 1)`-cube at `x`. -/
def centeredCubeMap {n k : ℕ} (x : EuclideanSpace ℝ (Fin n)) (Q : Fin (k + 1) ↪o Fin n)
    (t : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin n) :=
  x + ∑ i : Fin (k + 1), t i • EuclideanSpace.basisFun (Fin n) ℝ (Q i)

private def centeredCubeLinear {n k : ℕ} (Q : Fin (k + 1) ↪o Fin n) :
    EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin (k + 1), (EuclideanSpace.proj i).smulRight (EuclideanSpace.basisFun (Fin n) ℝ (Q i))

private lemma centeredCubeMap_eq_add_linear {n k : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (Q : Fin (k + 1) ↪o Fin n) : centeredCubeMap x Q = fun t ↦ x + centeredCubeLinear Q t :=
  funext fun t ↦ by simp [centeredCubeMap, centeredCubeLinear]

/-- The Fréchet derivative of `centeredCubeMap x Q` maps `e_i` of `ℝ^{k + 1}` to `e_{Q i}`. -/
theorem fderiv_centeredCubeMap_basisFun {n k : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (Q : Fin (k + 1) ↪o Fin n) (t : EuclideanSpace ℝ (Fin (k + 1))) (i : Fin (k + 1)) :
    fderiv ℝ (centeredCubeMap x Q) t (EuclideanSpace.basisFun (Fin (k + 1)) ℝ i) =
      EuclideanSpace.basisFun (Fin n) ℝ (Q i) := by
  have hfd : HasFDerivAt (centeredCubeMap x Q) (centeredCubeLinear Q) t := by
    rw [centeredCubeMap_eq_add_linear]; exact (centeredCubeLinear Q).hasFDerivAt.const_add x
  rw [hfd.fderiv]
  simp only [centeredCubeLinear, sum_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.basisFun_apply]
  rw [Finset.sum_eq_single i (fun _ _ hm ↦ by simp [hm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp

/-- `centeredCubeMap x Q` is smooth of every order `r`. -/
theorem contDiff_centeredCubeMap {n k : ℕ} {r : WithTop ℕ∞} (x : EuclideanSpace ℝ (Fin n))
    (Q : Fin (k + 1) ↪o Fin n) : ContDiff ℝ r (centeredCubeMap x Q) := by
  rw [centeredCubeMap_eq_add_linear]; exact contDiff_const.add (centeredCubeLinear Q).contDiff

/-- The centered singular `(k + 1)`-block on `[-ε, ε]^{k + 1}` at `x` along `Q`. -/
def centeredCubeBlock {n k : ℕ} (x : EuclideanSpace ℝ (Fin n)) (Q : Fin (k + 1) ↪o Fin n)
    (ε : ℝ) (hε : 0 < ε) :
    SingularBlock (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (k + 1) where
  box := centeredCubeBox k ε hε; toFun := centeredCubeMap x Q; mapsTo' := mapsTo_univ _ _
  isC1' := IsClassCOn.of_contDiff (contDiff_centeredCubeMap x Q) _

/-- Evaluating `centeredCubeMap x Q` at the center `0` of face `(i, j)` of `centeredCubeBox`
yields `x_{ij} = x + ((-1)^(j + 1) * ε) • e_{Q i}`. -/
theorem centeredCubeFaceCenter {n k : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (Q : Fin (k + 1) ↪o Fin n) (ε : ℝ) (hε : 0 < ε) (i : Fin (k + 1)) (j : Fin 2) :
    centeredCubeMap x Q (faceInsertionMap (centeredCubeBox k ε hε) i j 0) =
      x + ((-1 : ℝ) ^ (j.val + 1) * ε) • EuclideanSpace.basisFun (Fin n) ℝ (Q i) := by
  dsimp only [centeredCubeMap]; congr 1
  rw [Finset.sum_eq_single i]
  · congr 1; rw [faceInsertionMap_def]
    simp only [Fin.insertNth_apply_same, centeredCubeBox_lower, centeredCubeBox_upper]
    fin_cases j <;> simp
  · intro m _ hm; rw [show faceInsertionMap (centeredCubeBox k ε hε) i j 0 m = 0 by
      rw [faceInsertionMap_def]; induction m using i.succAboveCases with
      | x => exact absurd rfl hm | p r => simp, zero_smul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Evaluating the `(i, j)`-th boundary face of `centeredCubeBlock` at `0` yields `x_{ij}`. -/
theorem centeredCubeBlock_face_zero {n k : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (Q : Fin (k + 1) ↪o Fin n) (ε : ℝ) (hε : 0 < ε) (i : Fin (k + 1)) (j : Fin 2) :
    ((centeredCubeBlock x Q ε hε).face i j).toFun 0 =
      x + ((-1 : ℝ) ^ (j.val + 1) * ε) • EuclideanSpace.basisFun (Fin n) ℝ (Q i) := by
  rw [SingularBlock.face_toFun]; exact centeredCubeFaceCenter x Q ε hε i j

end CenteredCubeBlock

/-! ### Numerical Exterior Derivative -/

section NumericalExtDeriv

/-- Numerical approximation of `(dω)_x(e_{Q 0}, ..., e_{Q k})` from face-center evaluations of `ω`
with step size `ε`. -/
def numericalExtDerivCoeff {n k : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (Q : Fin (k + 1) ↪o Fin n) : ℝ :=
  (2 * ε)⁻¹ * ∑ i : Fin (k + 1), ∑ j : Fin 2, ((-1 : ℝ) ^ (i.val + 1 + j.val)) *
    ω (x + ((-1 : ℝ) ^ (j.val + 1) * ε) • EuclideanSpace.basisFun (Fin n) ℝ (Q i))
      (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (Q (i.succAbove r)))

/-- Unfolding formula for `numericalExtDerivCoeff`. -/
theorem numericalExtDerivCoeff_def {n k : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (Q : Fin (k + 1) ↪o Fin n) :
    numericalExtDerivCoeff ω x ε Q = (2 * ε)⁻¹ * ∑ i : Fin (k + 1), ∑ j : Fin 2,
      ((-1 : ℝ) ^ (i.val + 1 + j.val)) *
        ω (x + ((-1 : ℝ) ^ (j.val + 1) * ε) • EuclideanSpace.basisFun (Fin n) ℝ (Q i))
          (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (Q (i.succAbove r))) := by rfl

/-- Summing opposite faces `j = 0, 1` yields the alternating sum of centered difference quotients
matching `extDeriv_apply`. -/
theorem numericalExtDerivCoeff_eq_centeredDiff {n k : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (Q : Fin (k + 1) ↪o Fin n) :
    numericalExtDerivCoeff ω x ε Q = ∑ i : Fin (k + 1), (-1 : ℝ) ^ i.val * ((2 * ε)⁻¹ *
      (ω (x + ε • EuclideanSpace.basisFun (Fin n) ℝ (Q i))
         (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (Q (i.succAbove r))) -
       ω (x - ε • EuclideanSpace.basisFun (Fin n) ℝ (Q i))
         (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (Q (i.succAbove r))))) := by
  rw [numericalExtDerivCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one]
  rw [show x + ((-1 : ℝ) ^ (0 + 1) * ε) • EuclideanSpace.basisFun (Fin n) ℝ (Q i) =
      x - ε • EuclideanSpace.basisFun (Fin n) ℝ (Q i) by simp [sub_eq_add_neg],
    show x + ((-1 : ℝ) ^ (1 + 1) * ε) • EuclideanSpace.basisFun (Fin n) ℝ (Q i) =
      x + ε • EuclideanSpace.basisFun (Fin n) ℝ (Q i) by simp]
  simp only [pow_succ]; ring

/-- Face-center quadrature derivation of `numericalExtDerivCoeff` from `centeredCubeBlock`:
normalizing the alternating sum of face-center values scaled by face volumes `(2 * ε)^k` over cube
volume `(2 * ε)^(k + 1)` yields `numericalExtDerivCoeff`. -/
theorem numericalExtDerivCoeff_eq_faceCenter_quadrature {n k : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (Q : Fin (k + 1) ↪o Fin n) (ε : ℝ) (hε : 0 < ε) :
    (boxVolume (centeredCubeBox k ε hε))⁻¹ *
      ∑ i : Fin (k + 1), ∑ j : Fin 2, ((-1 : ℝ) ^ (i.val + 1 + j.val)) *
        (boxVolume ((centeredCubeBox k ε hε).face i) *
          eucTopFormCoeff (formPullback (faceInsertionMap (centeredCubeBox k ε hε) i j)
            (formPullback (centeredCubeMap x Q) ω)) 0) =
      numericalExtDerivCoeff ω x ε Q := by
  rw [numericalExtDerivCoeff_def, boxVolume_centeredCubeBox, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoeff : eucTopFormCoeff (formPullback (faceInsertionMap (centeredCubeBox k ε hε) i j)
        (formPullback (centeredCubeMap x Q) ω)) 0 =
      ω (x + ((-1 : ℝ) ^ (j.val + 1) * ε) • EuclideanSpace.basisFun (Fin n) ℝ (Q i))
        (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (Q (i.succAbove r))) := by
    rw [eucTopFormCoeff_apply, formPullback_apply, formPullback_apply,
      show WithLp.toLp 2 (0 : Fin k → ℝ) = (0 : EuclideanSpace ℝ (Fin k)) from rfl,
      centeredCubeFaceCenter]; congr 1; funext r
    rw [(hasFDerivAt_faceInsertionMap (centeredCubeBox k ε hε) i j 0).fderiv,
      faceInsertionDeriv_basisFun, fderiv_centeredCubeMap_basisFun]
  rw [hcoeff, boxVolume_centeredCubeBox_face, pow_succ]
  have h2ε : (2 * ε) ≠ 0 := by positivity
  field_simp [h2ε]

/-- Numerical exterior derivative `(k + 1)`-form reconstructed via `sampleForm`. -/
def numericalExtDeriv {n k : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  sampleForm (numericalExtDerivCoeff ω x ε)

/-- Unfolding formula for `numericalExtDeriv`. -/
theorem numericalExtDeriv_def {n k : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    numericalExtDeriv ω x ε = sampleForm (numericalExtDerivCoeff ω x ε) := by rfl

/-- Evaluating `numericalExtDeriv ω x ε` on `Q` gives `numericalExtDerivCoeff ω x ε Q`. -/
theorem numericalExtDeriv_basisFun {n k : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (Q : Fin (k + 1) ↪o Fin n) :
    numericalExtDeriv ω x ε (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (Q r)) =
      numericalExtDerivCoeff ω x ε Q := sampleForm_basisFun (numericalExtDerivCoeff ω x ε) Q

end NumericalExtDeriv

/-! ### Convergence and Exactness for Affine Forms -/

section ConvergenceAndExactness

private lemma tendsto_centeredDiff_of_differentiableAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (u : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ε : ℝ ↦ (2 * ε)⁻¹ * (f (x + ε • u) - f (x - ε • u))) (𝓝[>] 0)
      (𝓝 (fderiv ℝ f x u)) := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • u)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hslope : Tendsto (slope g 0) (𝓝[≠] 0) (𝓝 (fderiv ℝ f x u)) :=
    hasDerivAt_iff_tendsto_slope.mp
      ((by simpa using hf.hasFDerivAt : HasFDerivAt f _ (x + (0 : ℝ) • u)).comp_hasDerivAt 0 hline)
  have hpos : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (fderiv ℝ f x u)) :=
    hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hneg : Tendsto (fun t ↦ slope g 0 (-t)) (𝓝[>] 0) (𝓝 (fderiv ℝ f x u)) :=
    hslope.comp <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ neg_ne_zero.mpr ht.ne')
  have havg : Tendsto (fun t ↦ (2 : ℝ)⁻¹ * (slope g 0 t + slope g 0 (-t))) (𝓝[>] 0)
      (𝓝 (fderiv ℝ f x u)) := by
    simpa [show (2 : ℝ)⁻¹ * (fderiv ℝ f x u + fderiv ℝ f x u) = fderiv ℝ f x u by ring] using
      (hpos.add hneg).const_mul (2 : ℝ)⁻¹
  refine havg.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
  have hε0 : ε ≠ 0 := hε.ne'
  simp only [slope_def_field, g, sub_zero, neg_smul, ← sub_eq_add_neg]; field_simp [hε0]; ring

/-- Componentwise convergence: if `ω` is Fréchet differentiable at `x`, then
`numericalExtDerivCoeff ω x ε Q → extDeriv ω x (e_{Q 0}, ..., e_{Q k})` as `ε → 0⁺`. -/
theorem tendsto_numericalExtDerivCoeff_of_differentiableAt {n k : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hω : DifferentiableAt ℝ ω x) (Q : Fin (k + 1) ↪o Fin n) :
    Tendsto (fun ε ↦ numericalExtDerivCoeff ω x ε Q) (𝓝[>] 0)
      (𝓝 (extDeriv ω x (fun i ↦ EuclideanSpace.basisFun (Fin n) ℝ (Q i)))) := by
  rw [show (fun ε ↦ numericalExtDerivCoeff ω x ε Q) = _ from
      funext fun ε ↦ numericalExtDerivCoeff_eq_centeredDiff ω x ε Q,
    extDeriv_apply hω (fun i ↦ EuclideanSpace.basisFun (Fin n) ℝ (Q i))]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  have hcomp_diff : DifferentiableAt ℝ
      (fun y ↦ ω y (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (Q (i.succAbove r)))) x :=
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (Q (i.succAbove r)))).differentiableAt.comp x hω
  rw [show i.removeNth (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (Q r)) =
      fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (Q (i.succAbove r)) from rfl]
  simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
    (tendsto_centeredDiff_of_differentiableAt hcomp_diff
      (EuclideanSpace.basisFun (Fin n) ℝ (Q i))).const_mul ((-1 : ℝ) ^ i.val)

/-- Form convergence: if `ω` is Fréchet differentiable at `x`, then
`numericalExtDeriv ω x ε → extDeriv ω x` as `ε → 0⁺`. -/
theorem tendsto_numericalExtDeriv_of_differentiableAt {n k : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hω : DifferentiableAt ℝ ω x) :
    Tendsto (fun ε ↦ numericalExtDeriv ω x ε) (𝓝[>] 0) (𝓝 (extDeriv ω x)) := by
  rw [form_eq_sum_coordWedgeForm (extDeriv ω x)]
  exact tendsto_finsetSum Finset.univ fun Q _ ↦
    (tendsto_numericalExtDerivCoeff_of_differentiableAt hω Q).smul_const (coordWedgeForm Q)

/-- Exactness for affine forms: for any affine `k`-form `ω y = η₀ + L y` (`L` continuous linear),
`numericalExtDeriv ω x ε = extDeriv ω x` for every `x` and every `ε ≠ 0`. -/
theorem numericalExtDeriv_eq_extDeriv_of_affine {n k : ℕ}
    (η₀ : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ))
    (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : ε ≠ 0) :
    numericalExtDeriv (fun y ↦ η₀ + L y) x ε = extDeriv (fun y ↦ η₀ + L y) x := by
  rw [numericalExtDeriv_def, sampleForm_eq_iff]; intro Q
  have hω : HasFDerivAt (fun y ↦ η₀ + L y) L x := L.hasFDerivAt.const_add η₀
  rw [numericalExtDerivCoeff_eq_centeredDiff,
    extDeriv_apply hω.differentiableAt (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (Q r))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let u := EuclideanSpace.basisFun (Fin n) ℝ (Q i)
  let w : Fin k → EuclideanSpace ℝ (Fin n) :=
    fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (Q (i.succAbove r))
  have hder : fderiv ℝ (fun y ↦ (η₀ + L y) w) x u = L u w := by
    have heval := (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ w).hasFDerivAt
      |>.comp x hω
    change fderiv ℝ ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ w) ∘
      fun y ↦ η₀ + L y) x u = _; rw [heval.fderiv]; rfl
  have hdiff : (η₀ + L (x + ε • u)) w - (η₀ + L (x - ε • u)) w = (2 * ε) * L u w := by
    simp only [map_add, map_sub, map_smul, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring
  change (-1 : ℝ) ^ i.val * ((2 * ε)⁻¹ * ((η₀ + L (x + ε • u)) w - (η₀ + L (x - ε • u)) w)) =
    (-1 : ℤ) ^ i.val • fderiv ℝ (fun y ↦ (η₀ + L y) w) x u
  rw [hdiff, hder, zsmul_eq_mul]; push_cast
  have h2ε : 2 * ε ≠ 0 := mul_ne_zero two_ne_zero hε
  field_simp [h2ε]

end ConvergenceAndExactness

/-! ### Worked Examples in $\mathbb{R}^3$ -/

section ExamplesR3

/-- Canonical `1`-index order embedding `Fin 1 ↪o Fin n` selecting coordinate `a`. -/
def singletonOrderEmb {n : ℕ} (a : Fin n) : Fin 1 ↪o Fin n where
  toFun _ := a; inj' _ _ _ := Subsingleton.elim _ _
  map_rel_iff' {i j} := by simp [Fin.eq_zero i, Fin.eq_zero j]

/-- Strictly increasing `2`-index order embedding `Fin 2 ↪o Fin n` selecting `a < b`. -/
def pairOrderEmb {n : ℕ} {a b : Fin n} (hab : a < b) : Fin 2 ↪o Fin n where
  toFun := ![a, b]
  inj' := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [ne_of_lt hab, ne_of_gt hab]
  map_rel_iff' {i j} := by
    change ![a, b] i ≤ ![a, b] j ↔ i ≤ j
    fin_cases i <;> fin_cases j <;> simp [hab.le, not_le_of_gt hab]

/-- Four-point formula for `numericalExtDerivCoeff` of a `1`-form along `pairOrderEmb hab`. -/
theorem numericalExtDerivCoeff_oneForm {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) {a b : Fin n} (hab : a < b) :
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    numericalExtDerivCoeff ω x ε (pairOrderEmb hab) =
      (2 * ε)⁻¹ * (ω (x - ε • e b) ![e a] + ω (x + ε • e a) ![e b] -
        ω (x + ε • e b) ![e a] - ω (x - ε • e a) ![e b]) := by
  intro e; rw [numericalExtDerivCoeff_eq_centeredDiff, Fin.sum_univ_two,
    show pairOrderEmb hab (0 : Fin (1 + 1)) = a from rfl,
    show pairOrderEmb hab (1 : Fin (1 + 1)) = b from rfl,
    show (fun r : Fin 1 ↦ e (pairOrderEmb hab ((0 : Fin 2).succAbove r))) = ![e b] from
      funext fun r ↦ by rw [Fin.eq_zero r]; rfl,
    show (fun r : Fin 1 ↦ e (pairOrderEmb hab ((1 : Fin 2).succAbove r))) = ![e a] from
      funext fun r ↦ by rw [Fin.eq_zero r]; rfl]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]; ring

/-- Six-point formula for `numericalExtDerivCoeff` of a `2`-form in `ℝ³`. -/
theorem numericalExtDerivCoeff_twoForm_R3
    (ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    numericalExtDerivCoeff ω x ε (OrderEmbedding.id (Fin 3)) =
      (2 * ε)⁻¹ * (ω (x + ε • e 0) ![e 1, e 2] - ω (x - ε • e 0) ![e 1, e 2] -
        ω (x + ε • e 1) ![e 0, e 2] + ω (x - ε • e 1) ![e 0, e 2] +
        ω (x + ε • e 2) ![e 0, e 1] - ω (x - ε • e 2) ![e 0, e 1]) := by
  intro e; rw [numericalExtDerivCoeff_eq_centeredDiff, Fin.sum_univ_three]
  simp only [OrderEmbedding.coe_id, id_eq]
  rw [show (fun r : Fin 2 ↦ e ((0 : Fin 3).succAbove r)) = ![e 1, e 2] from
      funext fun r ↦ by fin_cases r <;> rfl,
    show (fun r : Fin 2 ↦ e ((1 : Fin 3).succAbove r)) = ![e 0, e 2] from
      funext fun r ↦ by fin_cases r <;> rfl,
    show (fun r : Fin 2 ↦ e ((2 : Fin 3).succAbove r)) = ![e 0, e 1] from
      funext fun r ↦ by fin_cases r <;> rfl]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]; ring

/-- Worked radial `1`-form example in `ℝ³`: for `x = (1, 1, 1)`, `ε = 1 / 100`, and
`ω(p) = p₀ dx⁰ + p₁ dx¹ + p₂ dx²`, verifies all six sample evaluations at `x ± ε eᵢ`,
`numericalExtDeriv ω x (1 / 100) = 0`, `extDeriv ω x = 0`, and `HasFluxExtDerivAt Set.univ ω 0 x`.
-/
theorem example_radial_oneForm_R3 :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let ε : ℝ := 1 / 100
    let ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ := fun p ↦
      p 0 • coordWedgeForm (singletonOrderEmb 0) + p 1 • coordWedgeForm (singletonOrderEmb 1) +
      p 2 • coordWedgeForm (singletonOrderEmb 2)
    (fun r : Fin 3 ↦ ω (x + ε • e 0) (fun _ ↦ e r)) = ![101 / 100, 1, 1] ∧
    (fun r : Fin 3 ↦ ω (x - ε • e 0) (fun _ ↦ e r)) = ![99 / 100, 1, 1] ∧
    (fun r : Fin 3 ↦ ω (x + ε • e 1) (fun _ ↦ e r)) = ![1, 101 / 100, 1] ∧
    (fun r : Fin 3 ↦ ω (x - ε • e 1) (fun _ ↦ e r)) = ![1, 99 / 100, 1] ∧
    (fun r : Fin 3 ↦ ω (x + ε • e 2) (fun _ ↦ e r)) = ![1, 1, 101 / 100] ∧
    (fun r : Fin 3 ↦ ω (x - ε • e 2) (fun _ ↦ e r)) = ![1, 1, 99 / 100] ∧
    numericalExtDeriv ω x ε = 0 ∧ extDeriv ω x = 0 ∧ HasFluxExtDerivAt Set.univ ω 0 x := by
  intro e x ε ω
  have hω_basis (p : EuclideanSpace ℝ (Fin 3)) (r : Fin 3) : ω p (fun _ ↦ e r) = p r := by
    rw [show ω p (fun _ ↦ e r) = p 0 * e r 0 + p 1 * e r 1 + p 2 * e r 2 by simp [ω]; rfl]
    fin_cases r <;> simp [e, EuclideanSpace.basisFun_apply]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ) :=
    ∑ a : Fin 3, (EuclideanSpace.proj a).smulRight (coordWedgeForm (singletonOrderEmb a))
  have hL_eq : ω = fun p ↦ (0 : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ) + L p :=
    funext fun p ↦ by simp [ω, L, Fin.sum_univ_three, add_assoc]
  have hω_fd : HasFDerivAt ω L x := by rw [hL_eq]; exact L.hasFDerivAt.const_add 0
  have hext : extDeriv ω x = 0 := by
    ext v; rw [extDeriv_apply hω_fd.differentiableAt v, Fin.sum_univ_two]
    have hder (u w : EuclideanSpace ℝ (Fin 3)) :
        fderiv ℝ (fun y ↦ ω y (fun _ ↦ w)) x u = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
      have hfd := (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
        (fun _ ↦ w)).hasFDerivAt.comp x hω_fd
      change fderiv ℝ ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
        (fun _ ↦ w)) ∘ ω) x u = _
      rw [hfd.fderiv]; change L u (fun _ ↦ w) = _; simp [L, Fin.sum_univ_three]; rfl
    rw [show (0 : Fin 2).removeNth v = fun _ ↦ v 1 from funext fun r ↦ by rw [Fin.eq_zero r]; rfl,
      show (1 : Fin 2).removeNth v = fun _ ↦ v 0 from funext fun r ↦ by rw [Fin.eq_zero r]; rfl,
      hder (v 0) (v 1), hder (v 1) (v 0)]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_zsmul,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply]; ring
  have hnum : numericalExtDeriv ω x ε = 0 := by
    rw [show numericalExtDeriv ω x ε = extDeriv ω x by
      rw [hL_eq]; exact numericalExtDeriv_eq_extDeriv_of_affine 0 L x (by norm_num [ε]), hext]
  have hflux : HasFluxExtDerivAt Set.univ ω 0 x := hext ▸
    hasFluxExtDerivAt_of_continuousOn_of_differentiableAt
      (by rw [hL_eq]; exact (continuous_const.add L.continuous).continuousOn) hω_fd.differentiableAt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hnum, hext, hflux⟩ <;>
    · ext r; rw [hω_basis]; fin_cases r <;> norm_num [x, ε, e, EuclideanSpace.basisFun_apply]

/-- Worked `2`-form example in `ℝ³`: for `x' = (1, 2, 3)`, `ε = 1 / 100`, and
`ω'(p) = p₀ (dx¹ ∧ dx²)`, verifies all six `3 × 3` skew-symmetric sample matrices at `x' ± ε eᵢ`,
`numericalExtDeriv ω' x' (1 / 100) = dx⁰ ∧ dx¹ ∧ dx²`, `extDeriv ω' x' = dx⁰ ∧ dx¹ ∧ dx²`, and
`HasFluxExtDerivAt Set.univ ω' (dx⁰ ∧ dx¹ ∧ dx²) x'`. -/
theorem example_twoForm_R3 :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    let x' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 3]
    let ε : ℝ := 1 / 100
    let pair12 : Fin 2 ↪o Fin 3 := pairOrderEmb (by decide : (1 : Fin 3) < 2)
    let ω' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ :=
      fun p ↦ p 0 • coordWedgeForm pair12
    (Matrix.of fun a b : Fin 3 ↦ ω' (x' + ε • e 0) ![e a, e b]) =
      Matrix.of ![![0, 0, 0], ![0, 0, 101 / 100], ![0, -(101 / 100), 0]] ∧
    (Matrix.of fun a b : Fin 3 ↦ ω' (x' - ε • e 0) ![e a, e b]) =
      Matrix.of ![![0, 0, 0], ![0, 0, 99 / 100], ![0, -(99 / 100), 0]] ∧
    (Matrix.of fun a b : Fin 3 ↦ ω' (x' + ε • e 1) ![e a, e b]) =
      Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]] ∧
    (Matrix.of fun a b : Fin 3 ↦ ω' (x' - ε • e 1) ![e a, e b]) =
      Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]] ∧
    (Matrix.of fun a b : Fin 3 ↦ ω' (x' + ε • e 2) ![e a, e b]) =
      Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]] ∧
    (Matrix.of fun a b : Fin 3 ↦ ω' (x' - ε • e 2) ![e a, e b]) =
      Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]] ∧
    numericalExtDeriv ω' x' ε = coordWedgeForm (OrderEmbedding.id (Fin 3)) ∧
    extDeriv ω' x' = coordWedgeForm (OrderEmbedding.id (Fin 3)) ∧
    HasFluxExtDerivAt Set.univ ω' (coordWedgeForm (OrderEmbedding.id (Fin 3))) x' := by
  intro e x' ε pair12 ω'
  have hmat (p : EuclideanSpace ℝ (Fin 3)) :
      (Matrix.of fun a b : Fin 3 ↦ ω' p ![e a, e b]) =
        Matrix.of ![![0, 0, 0], ![0, 0, p 0], ![0, -(p 0), 0]] := by
    ext a b
    have hdet : coordWedgeForm pair12 ![e a, e b] = e a 1 * e b 2 - e a 2 * e b 1 := by
      rw [coordWedgeForm_apply, Matrix.det_fin_two]; rfl
    simp only [Matrix.of_apply, ω', ContinuousAlternatingMap.smul_apply, smul_eq_mul, hdet]
    fin_cases a <;> fin_cases b <;> simp [e, EuclideanSpace.basisFun_apply]
  let L' : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) :=
    (EuclideanSpace.proj (0 : Fin 3)).smulRight (coordWedgeForm pair12)
  have hL'_eq : ω' = fun p ↦ (0 : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) + L' p :=
    funext fun p ↦ by simp [ω', L']
  have hω'_fd : HasFDerivAt ω' L' x' := by rw [hL'_eq]; exact L'.hasFDerivAt.const_add 0
  have hext : extDeriv ω' x' = coordWedgeForm (OrderEmbedding.id (Fin 3)) := by
    ext v; rw [extDeriv_apply hω'_fd.differentiableAt v]
    have hterm (i : Fin 3) :
        (-1 : ℤ) ^ i.val • fderiv ℝ (fun y ↦ ω' y (i.removeNth v)) x' (v i) =
          (-1 : ℝ) ^ i.val * v i 0 * coordWedgeForm pair12 (i.removeNth v) := by
      have hfd := (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
        (i.removeNth v)).hasFDerivAt.comp x' hω'_fd
      change (-1 : ℤ) ^ i.val • fderiv ℝ ((ContinuousAlternatingMap.apply ℝ
        (EuclideanSpace ℝ (Fin 3)) ℝ (i.removeNth v)) ∘ ω') x' (v i) = _
      rw [hfd.fderiv, zsmul_eq_mul]; push_cast
      change (-1 : ℝ) ^ i.val * (L' (v i) (i.removeNth v)) = _; simp [L', mul_assoc]
    simp_rw [hterm]
    rw [← det_coordWedge_cons (0 : Fin 3) pair12 v, coordWedgeForm_apply, ← Matrix.det_transpose]
    congr 1; ext r s; fin_cases s <;> rfl
  have hnum : numericalExtDeriv ω' x' ε = coordWedgeForm (OrderEmbedding.id (Fin 3)) := by
    rw [show numericalExtDeriv ω' x' ε = extDeriv ω' x' by
      rw [hL'_eq]; exact numericalExtDeriv_eq_extDeriv_of_affine 0 L' x' (by norm_num [ε]), hext]
  have hflux : HasFluxExtDerivAt Set.univ ω' (coordWedgeForm (OrderEmbedding.id (Fin 3))) x' :=
    hext ▸ hasFluxExtDerivAt_of_continuousOn_of_differentiableAt
      (by rw [hL'_eq]; exact (continuous_const.add L'.continuous).continuousOn)
      hω'_fd.differentiableAt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hnum, hext, hflux⟩ <;>
    · rw [hmat]; ext a b; fin_cases a <;> fin_cases b <;>
        norm_num [x', ε, e, EuclideanSpace.basisFun_apply]

end ExamplesR3

end Papers.arxiv_2510_00999

end
