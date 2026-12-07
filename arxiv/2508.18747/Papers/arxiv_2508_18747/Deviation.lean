module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Babenko, V. Kolesnyk, O. Kovalenko,
   "Some optimal recovery problems for operators on classes of L-space valued functions",
   arXiv:2508.18747 (v1), https://arxiv.org/abs/2508.18747v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18747.FunctionSpaces
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Deviation From a Single Measurement

Sharp upper and lower bounds in `Papers.arxiv_2508_18747` for the deviation of $\lambda(f(t))$
from a single normalized $(\lambda, \varphi)$-measurement $(\varphi(\chi))^{-1} \Lambda(\chi f)$ on
the Hölder class $H^\omega(T, X)$ (`arXiv:2508.18747v1`). Semi-isotropy (`IsLSpace X`) already
suffices for sharpness without requiring full translation invariance (`IsIsotropicLSpace X`).

## Main declarations
* `IsLambdaExtremalSeq`, `isLambdaExtremalSeq_const_of_convexifying`,
  `exists_convex_unit_of_ne_zero`, `exists_invertible_convex_unit_of_ne_zero`.
* `omegaDistProfile`, `measuring_device_deviation_le`, `edist_measuring_device_deviation_le`,
  `sSup_measuring_device_deviation_eq`, `iSup_edist_measuring_device_deviation_eq`.

## Source correspondence
* Section 3: `IsLambdaExtremalSeq`,
  `isLambdaExtremalSeq_const_of_convexifying`, `exists_convex_unit_of_ne_zero`.
* Section 3: `omegaDistProfile`,
  `measuring_device_deviation_le`, `sSup_measuring_device_deviation_eq`,
  `iSup_edist_measuring_device_deviation_eq`.

## Formalization Notes
None.
-/

public section

open Filter TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_18747

/-! ### 1. $\lambda$-Extremal Sequences and Unit-Sphere Convex Witnesses -/

section ExtremalSeq

variable {X Y : Type*} [PseudoMetricSpace X] [Zero X] [PseudoMetricSpace Y] [Zero Y]

/-- A sequence `x : ℕ → X` is `lam`-extremal if `dist (x n) 0 = 1` for every `n : ℕ` and
`dist (lam (x n)) 0 → 1` as `n → ∞`. -/
def IsLambdaExtremalSeq (lam : X → Y) (x : ℕ → X) : Prop :=
  (∀ n, dist (x n) 0 = 1) ∧ Tendsto (fun n ↦ dist (lam (x n)) 0) atTop (nhds 1)

theorem isLambdaExtremalSeq_iff {lam : X → Y} {x : ℕ → X} :
    IsLambdaExtremalSeq lam x ↔
      (∀ n, dist (x n) 0 = 1) ∧ Tendsto (fun n ↦ dist (lam (x n)) 0) atTop (nhds 1) :=
  Iff.rfl

/-- Every term of a `lam`-extremal sequence lies at unit distance from `0`. -/
theorem IsLambdaExtremalSeq.dist_eq_one {lam : X → Y} {x : ℕ → X}
    (hx : IsLambdaExtremalSeq lam x) (n : ℕ) : dist (x n) 0 = 1 :=
  hx.1 n

/-- Along a `lam`-extremal sequence, `dist (lam (x n)) 0` converges to `1`. -/
theorem IsLambdaExtremalSeq.tendsto_dist {lam : X → Y} {x : ℕ → X}
    (hx : IsLambdaExtremalSeq lam x) :
    Tendsto (fun n ↦ dist (lam (x n)) 0) atTop (nhds 1) :=
  hx.2

/-- A constant sequence at `x` with `dist x 0 = 1` and `dist (lam x) 0 = 1` is `lam`-extremal. -/
theorem isLambdaExtremalSeq_const {lam : X → Y} {x : X} (hx : dist x 0 = 1)
    (hlam : dist (lam x) 0 = 1) : IsLambdaExtremalSeq lam (fun _ : ℕ ↦ x) :=
  ⟨fun _ ↦ hx, by simp [hlam]⟩

end ExtremalSeq

section UnitConvex

variable {X : Type*} [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X]

/-- For a convexifying operator `P` and `x ∈ X^c` with `dist x 0 = 1`, the constant sequence
`fun _ ↦ x` is `P`-extremal. -/
theorem isLambdaExtremalSeq_const_of_convexifying (P : ConvexifyingOperator X) {x : X}
    (hx : IsConvexElem x) (hdist : dist x 0 = 1) :
    IsLambdaExtremalSeq P (fun _ : ℕ ↦ x) :=
  isLambdaExtremalSeq_const hdist (by rw [P.apply_eq_self_of_isConvexElem hx, hdist])

variable [IsLSpace X]

/-- Scaling any nonzero convex element `x ∈ X^c` in an $L$-space by `(dist x 0)⁻¹` produces a
convex element `y` at unit distance from `0` that preserves invertibility of `x`. -/
theorem exists_convex_unit_of_ne_zero {x : X} (hx : IsConvexElem x) (hne : x ≠ 0) :
    ∃ y : X, IsConvexElem y ∧ dist y 0 = 1 ∧ (IsInvertibleElem x → IsInvertibleElem y) := by
  have hpos : 0 < dist x 0 := dist_pos.mpr hne
  refine ⟨(dist x 0)⁻¹ • x, hx.smul _, ?_, fun hinv ↦ hinv.smul _⟩
  rw [dist_smul_zero_of_isLSpace, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- Scaling any nonzero element of `X^inv ∩ X^c` in an $L$-space yields a unit element of
`X^inv ∩ X^c`. -/
theorem exists_invertible_convex_unit_of_ne_zero {x : X} (hinv : IsInvertibleElem x)
    (hx : IsConvexElem x) (hne : x ≠ 0) :
    ∃ y : X, IsInvertibleElem y ∧ IsConvexElem y ∧ dist y 0 = 1 := by
  rcases exists_convex_unit_of_ne_zero hx hne with ⟨y, hyc, hyd, hyinv⟩
  exact ⟨y, hyinv hinv, hyc, hyd⟩

end UnitConvex

/-! ### 2. Bounded Measurable Multiplication, Signed-Lift Scaling, and Distance Profile -/

namespace BoundedMeasurableFun

section RealMul

variable {T : Type*} [MeasurableSpace T]

/-- Pointwise multiplication on `B(T, ℝ)` is commutative. -/
theorem mul_comm (u v : BoundedMeasurableFun T ℝ) : u * v = v * u :=
  ext fun t ↦ by simpa [mul_apply] using _root_.mul_comm (u t) (v t)

/-- Positive part commutes with multiplication by a nonnegative `χ ∈ B(T, ℝ)`. -/
theorem posPart_mul_of_nonneg {u χ : BoundedMeasurableFun T ℝ} (hχ : ∀ s, 0 ≤ χ s) :
    (u * χ).posPart = u.posPart * χ :=
  ext fun s ↦ by
    simp only [posPart_apply, mul_apply]
    rw [_root_.mul_comm (u s) (χ s), Papers.arxiv_2508_18747.posPart_mul_of_nonneg (hχ s),
      _root_.mul_comm]

/-- Negative part commutes with multiplication by a nonnegative `χ ∈ B(T, ℝ)`. -/
theorem negPart_mul_of_nonneg {u χ : BoundedMeasurableFun T ℝ} (hχ : ∀ s, 0 ≤ χ s) :
    (u * χ).negPart = u.negPart * χ :=
  ext fun s ↦ by
    simp only [negPart_apply, mul_apply]
    rw [_root_.mul_comm (u s) (χ s), Papers.arxiv_2508_18747.negPart_mul_of_nonneg (hχ s),
      _root_.mul_comm]

variable {X : Type*} [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]

@[simp, grind =]
theorem smulFun_zero (u : BoundedMeasurableFun T ℝ) :
    u.smulFun (0 : BoundedMeasurableFun T X) = 0 :=
  ext fun t ↦ by
    rw [u.smulFun_apply (0 : BoundedMeasurableFun T X) t, zero_apply, smul_zero]

/-- Multiplying `u.signedLift x` pointwise by a nonnegative `χ ∈ B(T, ℝ)` equals
`(u * χ).signedLift x`. -/
theorem smulFun_signedLift_of_nonneg {u χ : BoundedMeasurableFun T ℝ} (hχ : ∀ s, 0 ≤ χ s)
    (x : X) : χ.smulFun (u.signedLift x) = (u * χ).signedLift x :=
  ext fun s ↦ by
    simp only [smulFun_apply, signedLift_apply, Papers.arxiv_2508_18747.signedLift_apply,
      mul_apply, smul_add, smul_smul]
    rw [← Papers.arxiv_2508_18747.posPart_mul_of_nonneg (hχ s),
      ← Papers.arxiv_2508_18747.negPart_mul_of_nonneg (hχ s), _root_.mul_comm (χ s) (u s)]

end RealMul

end BoundedMeasurableFun

section OmegaDistProfile

variable {T : Type*} [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]

/-- Bundled modulus-of-continuity distance profile `s ↦ ω (dist t s)` in `B(T, ℝ)`. -/
def omegaDistProfile (ω : ModulusOfContinuity) (t : T) : BoundedMeasurableFun T ℝ :=
  BoundedMeasurableFun.ofHoelder (dist_point_mem_hoelderClass (ω := ω) t)

theorem omegaDistProfile_def (ω : ModulusOfContinuity) (t : T) :
    omegaDistProfile ω t =
      BoundedMeasurableFun.ofHoelder (dist_point_mem_hoelderClass (ω := ω) t) := by
  rfl

@[simp, grind =]
theorem omegaDistProfile_apply (ω : ModulusOfContinuity) (t s : T) :
    omegaDistProfile ω t s = ω (dist t s) := by
  simp [omegaDistProfile_def]

/-- At the basepoint `t`, `omegaDistProfile ω t t` vanishes. -/
theorem omegaDistProfile_apply_self (ω : ModulusOfContinuity) (t : T) :
    omegaDistProfile ω t t = 0 := by
  simp

/-- The distance profile `omegaDistProfile ω t` is pointwise nonnegative. -/
theorem omegaDistProfile_nonneg (ω : ModulusOfContinuity) (t s : T) :
    0 ≤ omegaDistProfile ω t s := by
  rw [omegaDistProfile_apply]; exact ω.apply_nonneg dist_nonneg

/-- Coerced to `T → ℝ`, `omegaDistProfile ω t` belongs to `H^ω(T, ℝ)`. -/
theorem omegaDistProfile_mem_hoelderClass (ω : ModulusOfContinuity) (t : T) :
    (omegaDistProfile ω t : T → ℝ) ∈ hoelderClass ω T ℝ := by
  simpa only [mem_hoelderClass_iff, omegaDistProfile_apply] using
    mem_hoelderClass_iff.mp (dist_point_mem_hoelderClass t)

end OmegaDistProfile

/-! ### 3. Deviation From a Single Measurement -/

section NonemptyMeasuringDeviceDeviation

variable {T X Y : Type*}
  [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
  [PseudoMetricSpace Y] [SMul ℝ Y]

/-- The set of single-measurement deviations over `f ∈ H^ω(T, X)` is nonempty. -/
theorem nonempty_measuring_device_deviation (ω : ModulusOfContinuity) (lam : X → Y)
    (φ : BoundedMeasurableFun T ℝ → ℝ) (Λ : BoundedMeasurableFun T X → Y)
    (χ : BoundedMeasurableFun T ℝ) (t : T) :
    {r : ℝ | ∃ (f : T → X) (hf : f ∈ hoelderClass ω T X),
      r = dist (lam (f t))
        ((φ χ)⁻¹ • Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf)))}.Nonempty :=
  ⟨_, fun _ ↦ 0, const_mem_hoelderClass 0, rfl⟩

end NonemptyMeasuringDeviceDeviation

section MeasuringDeviceDeviation

variable {T X Y : Type*}
  [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
  [MetricSpace Y] [AddCommMonoid Y] [DistribMulAction ℝ Y] [IsLSpace Y]
  {ω : ModulusOfContinuity} {lam : X → Y} {φ : BoundedMeasurableFun T ℝ → ℝ}
  {Λ : BoundedMeasurableFun T X → Y}

/-- Upper bound on the deviation between `lam (f t)` and the normalized `(lam, φ)`-measurement
`(φ χ)⁻¹ • Λ (χ.smulFun f)` for any `f ∈ H^ω(T, X)`. -/
theorem measuring_device_deviation_le (hΛ : IsLambdaPhiOperator lam φ Λ)
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (t : T)
    {f : T → X} (hf : f ∈ hoelderClass ω T X) :
    dist (lam (f t)) ((φ χ)⁻¹ • Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf))) ≤
      (φ χ)⁻¹ * φ (χ * omegaDistProfile ω t) := by
  have hconst : (φ χ)⁻¹ • Λ (χ.smulConst (f t)) = lam (f t) := by
    rw [hΛ.map_smulConst χ hχ_nonneg (f t), smul_smul, inv_mul_cancel₀ hχ_pos.ne', one_smul]
  have hinv_nonneg : 0 ≤ (φ χ)⁻¹ := inv_nonneg.mpr hχ_pos.le
  rw [← hconst, IsLSpace.dist_smul_eq, abs_of_nonneg hinv_nonneg]
  refine mul_le_mul_of_nonneg_left ((hΛ.dist_map_le _ _).trans ?_) hinv_nonneg
  refine isMonotoneFunctional_iff.mp hΛ.monotoneFunctional
    (fun _ ↦ by rw [BoundedMeasurableFun.distFun_apply]; exact dist_nonneg) fun s ↦ ?_
  simp only [BoundedMeasurableFun.distFun_apply, BoundedMeasurableFun.compNonexpansive_apply,
    BoundedMeasurableFun.smulConst_apply, BoundedMeasurableFun.smulFun_apply,
    BoundedMeasurableFun.ofHoelder_apply, BoundedMeasurableFun.mul_apply, omegaDistProfile_apply]
  have hhom := isPosHomogeneous_iff.mp hΛ.homogeneousLipschitz.isPosHomogeneous (hχ_nonneg s)
  rw [hhom (f t), hhom (f s), IsLSpace.dist_smul_eq, abs_of_nonneg (hχ_nonneg s)]
  refine mul_le_mul_of_nonneg_left ?_ (hχ_nonneg s)
  exact (isNonexpansiveMap_iff.mp hΛ.homogeneousLipschitz.isNonexpansiveMap (f t) (f s)).trans
    (dist_comm (f t) (f s) ▸ mem_hoelderClass_iff.mp hf t s)

/-- Commuted-product form of `measuring_device_deviation_le` with `omegaDistProfile ω t * χ`. -/
theorem measuring_device_deviation_le' (hΛ : IsLambdaPhiOperator lam φ Λ)
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (t : T)
    {f : T → X} (hf : f ∈ hoelderClass ω T X) :
    dist (lam (f t)) ((φ χ)⁻¹ • Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf))) ≤
      (φ χ)⁻¹ * φ (omegaDistProfile ω t * χ) := by
  rw [BoundedMeasurableFun.mul_comm]
  exact measuring_device_deviation_le hΛ hχ_nonneg hχ_pos t hf

/-- Extended-metric (`edist`) form of `measuring_device_deviation_le`. -/
theorem edist_measuring_device_deviation_le (hΛ : IsLambdaPhiOperator lam φ Λ)
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (t : T)
    {f : T → X} (hf : f ∈ hoelderClass ω T X) :
    edist (lam (f t)) ((φ χ)⁻¹ • Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf))) ≤
      ENNReal.ofReal ((φ χ)⁻¹ * φ (χ * omegaDistProfile ω t)) := by
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (measuring_device_deviation_le hΛ hχ_nonneg hχ_pos t hf)

/-- The set of single-measurement deviations over `f ∈ H^ω(T, X)` is bounded above. -/
theorem bddAbove_measuring_device_deviation (hΛ : IsLambdaPhiOperator lam φ Λ)
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (t : T) :
    BddAbove {r : ℝ | ∃ (f : T → X) (hf : f ∈ hoelderClass ω T X),
      r = dist (lam (f t)) ((φ χ)⁻¹ • Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf)))} := by
  refine ⟨(φ χ)⁻¹ * φ (χ * omegaDistProfile ω t), ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact measuring_device_deviation_le hΛ hχ_nonneg hχ_pos t hf

/-- Supremum form of the single-measurement deviation upper bound over `H^ω(T, X)`. -/
theorem sSup_measuring_device_deviation_le (hΛ : IsLambdaPhiOperator lam φ Λ)
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (t : T) :
    sSup {r : ℝ | ∃ (f : T → X) (hf : f ∈ hoelderClass ω T X),
      r = dist (lam (f t)) ((φ χ)⁻¹ • Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf)))} ≤
      (φ χ)⁻¹ * φ (χ * omegaDistProfile ω t) := by
  refine csSup_le (nonempty_measuring_device_deviation ω lam φ Λ χ t) ?_
  rintro _ ⟨f, hf, rfl⟩
  exact measuring_device_deviation_le hΛ hχ_nonneg hχ_pos t hf

/-- Extended-metric `⨆` form of the single-measurement deviation upper bound over `H^ω(T, X)`. -/
theorem iSup_edist_measuring_device_deviation_le (hΛ : IsLambdaPhiOperator lam φ Λ)
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (t : T) :
    (⨆ (f : T → X) (hf : f ∈ hoelderClass ω T X),
      edist (lam (f t)) ((φ χ)⁻¹ • Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf)))) ≤
      ENNReal.ofReal ((φ χ)⁻¹ * φ (χ * omegaDistProfile ω t)) :=
  iSup₂_le fun _ hf ↦ edist_measuring_device_deviation_le hΛ hχ_nonneg hχ_pos t hf

/-- Pointwise nonnegativity of `χ * omegaDistProfile ω t` when `χ ≥ 0`. -/
theorem chi_mul_omegaDistProfile_nonneg {χ : BoundedMeasurableFun T ℝ}
    (hχ_nonneg : ∀ s, 0 ≤ χ s) (ω : ModulusOfContinuity) (t s : T) :
    0 ≤ (χ * omegaDistProfile ω t) s := by
  rw [BoundedMeasurableFun.mul_apply]
  exact mul_nonneg (hχ_nonneg s) (omegaDistProfile_nonneg ω t s)

/-- Nonnegativity of the single-measurement deviation upper bound
`(φ χ)⁻¹ * φ (χ * ω(dist t ·))`. -/
theorem deviation_bound_nonneg (hΛ : IsLambdaPhiOperator lam φ Λ)
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (t : T) :
    0 ≤ (φ χ)⁻¹ * φ (χ * omegaDistProfile ω t) :=
  mul_nonneg (inv_nonneg.mpr hχ_pos.le)
    (hΛ.apply_nonneg_of_nonneg (chi_mul_omegaDistProfile_nonneg hχ_nonneg ω t))

private lemma exists_hoelder_witness_measuring_device_deviation
    (hΛ : IsLambdaPhiOperator lam φ Λ) {χ : BoundedMeasurableFun T ℝ}
    (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (t : T) {x : X}
    (hxc : IsConvexElem x) (hx1 : dist x 0 ≤ 1) :
    ∃ (f : T → X) (hf : f ∈ hoelderClass ω T X),
      dist (lam (f t)) ((φ χ)⁻¹ • Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf))) =
        ((φ χ)⁻¹ * φ (χ * omegaDistProfile ω t)) * dist (lam x) 0 := by
  let f : T → X := fun s ↦ ω (dist t s) • x
  have hf : f ∈ hoelderClass ω T X :=
    nonneg_smul_mem_hoelderClass (dist_point_mem_hoelderClass t)
      (fun _ ↦ ω.apply_nonneg dist_nonneg) hxc hx1
  refine ⟨f, hf, ?_⟩
  have hft : lam (f t) = 0 := by
    simp [f, hΛ.homogeneousLipschitz.isPosHomogeneous.map_zero]
  have hsmul : χ.smulFun (BoundedMeasurableFun.ofHoelder hf) =
      (χ * omegaDistProfile ω t).smulConst x :=
    BoundedMeasurableFun.ext fun s ↦ by simp [f, smul_smul]
  have hC : 0 ≤ (φ χ)⁻¹ * φ (χ * omegaDistProfile ω t) :=
    deviation_bound_nonneg hΛ hχ_nonneg hχ_pos t
  rw [hft, hsmul,
    hΛ.map_smulConst _ (chi_mul_omegaDistProfile_nonneg hχ_nonneg ω t) x,
    smul_smul, dist_comm, dist_smul_zero_of_isLSpace, abs_of_nonneg hC]

/-- Sharpness of the single-measurement deviation bound in `ℝ` whenever `X^c` admits a
`lam`-extremal sequence (holding in any semi-isotropic $L$-space `X`). -/
theorem sSup_measuring_device_deviation_eq (hΛ : IsLambdaPhiOperator lam φ Λ)
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (t : T)
    (hex : ∃ x : ℕ → X, (∀ n, IsConvexElem (x n)) ∧ IsLambdaExtremalSeq lam x) :
    sSup {r : ℝ | ∃ (f : T → X) (hf : f ∈ hoelderClass ω T X),
      r = dist (lam (f t)) ((φ χ)⁻¹ • Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf)))} =
      (φ χ)⁻¹ * φ (χ * omegaDistProfile ω t) := by
  refine le_antisymm (sSup_measuring_device_deviation_le hΛ hχ_nonneg hχ_pos t) ?_
  rcases hex with ⟨x, hxc, hx_ext⟩
  let C : ℝ := (φ χ)⁻¹ * φ (χ * omegaDistProfile ω t)
  have hlim : Tendsto (fun n ↦ C * dist (lam (x n)) 0) atTop (nhds C) := by
    simpa [mul_one] using hx_ext.tendsto_dist.const_mul C
  refine le_of_tendsto' hlim fun n ↦ ?_
  rcases exists_hoelder_witness_measuring_device_deviation (ω := ω) hΛ hχ_nonneg hχ_pos t
      (hxc n) (hx_ext.dist_eq_one n).le with ⟨f, hf, hval⟩
  exact le_csSup (bddAbove_measuring_device_deviation hΛ hχ_nonneg hχ_pos t) ⟨f, hf, hval.symm⟩

/-- Sharpness of the single-measurement deviation bound in `ℝ≥0∞` whenever `X^c` admits a
`lam`-extremal sequence (holding in any semi-isotropic $L$-space `X`). -/
theorem iSup_edist_measuring_device_deviation_eq (hΛ : IsLambdaPhiOperator lam φ Λ)
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (t : T)
    (hex : ∃ x : ℕ → X, (∀ n, IsConvexElem (x n)) ∧ IsLambdaExtremalSeq lam x) :
    (⨆ (f : T → X) (hf : f ∈ hoelderClass ω T X),
      edist (lam (f t)) ((φ χ)⁻¹ • Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf)))) =
      ENNReal.ofReal ((φ χ)⁻¹ * φ (χ * omegaDistProfile ω t)) := by
  refine le_antisymm (iSup_edist_measuring_device_deviation_le hΛ hχ_nonneg hχ_pos t) ?_
  rcases hex with ⟨x, hxc, hx_ext⟩
  let C : ℝ := (φ χ)⁻¹ * φ (χ * omegaDistProfile ω t)
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (C * dist (lam (x n)) 0)) atTop
      (nhds (ENNReal.ofReal C)) :=
    ENNReal.tendsto_ofReal (by simpa [mul_one] using hx_ext.tendsto_dist.const_mul C)
  refine le_of_tendsto' hlim fun n ↦ ?_
  rcases exists_hoelder_witness_measuring_device_deviation (ω := ω) hΛ hχ_nonneg hχ_pos t
      (hxc n) (hx_ext.dist_eq_one n).le with ⟨f, hf, hval⟩
  rw [← hval, ← edist_dist]
  exact le_iSup₂ (f := fun (g : T → X) (hg : g ∈ hoelderClass ω T X) ↦
    edist (lam (g t)) ((φ χ)⁻¹ • Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hg)))) f hf

end MeasuringDeviceDeviation

end Papers.arxiv_2508_18747
