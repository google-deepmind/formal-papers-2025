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

public import Papers.arxiv_2508_18747.Deviation
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # $\chi$-Averaging Functionals and Dual Zero-Measurement Deviation

Centered distance profiles, $\chi$-averaging functionals, dual extremal carriers $\tilde{X}$,
and sharp upper and lower bounds for the dual zero-measurement deviation problem in
`Papers.arxiv_2508_18747` (`arXiv:2508.18747v1`).

## Main declarations
* `centeredProfile`, `IsChiAveraging`, `centeredProfile_omegaDistProfile_mem_hoelderClass`,
  `SatisfiesSignedDecomp`, `dualExtremalSet`, `invElem_mem_dualExtremalSet`,
  `convexifying_mem_dualExtremalSet`.
* `map_smulFun_signedLift_centeredProfile_eq_zero`, `dual_measuring_device_deviation_le`,
  `sSup_dual_measuring_device_deviation_le`, `sSup_dual_measuring_device_deviation_eq`,
  `iSup_edist_dual_measuring_device_deviation_le`, `iSup_edist_dual_measuring_device_deviation_eq`.

## Source correspondence
* Section 3: `centeredProfile`, `IsChiAveraging`,
  `centeredProfile_omegaDistProfile_mem_hoelderClass`, `SatisfiesSignedDecomp`, `dualExtremalSet`,
  `convexifying_mem_dualExtremalSet`, `sSup_dual_measuring_device_deviation_le`,
  `sSup_dual_measuring_device_deviation_eq`, `iSup_edist_dual_measuring_device_deviation_eq`.

## Formalization Notes
None.
-/

public section

open Filter TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_18747

/-! ### 1. $\chi$-Averaging Functionals, Centered Profile, and Dual Extremal Set -/

section ChiAveraging

variable {T : Type*} [MeasurableSpace T]

/-- Centered scalar profile `ψ^χ = u - (φ χ)⁻¹ • const (φ (u * χ))` in `B(T, ℝ)`. -/
noncomputable def centeredProfile (φ : BoundedMeasurableFun T ℝ → ℝ)
    (χ u : BoundedMeasurableFun T ℝ) : BoundedMeasurableFun T ℝ :=
  u - (φ χ)⁻¹ • BoundedMeasurableFun.const T (φ (u * χ))

theorem centeredProfile_def (φ : BoundedMeasurableFun T ℝ → ℝ)
    (χ u : BoundedMeasurableFun T ℝ) :
    centeredProfile φ χ u = u - (φ χ)⁻¹ • BoundedMeasurableFun.const T (φ (u * χ)) := by
  rfl

@[simp, grind =]
theorem centeredProfile_apply (φ : BoundedMeasurableFun T ℝ → ℝ)
    (χ u : BoundedMeasurableFun T ℝ) (s : T) :
    centeredProfile φ χ u s = u s - (φ χ)⁻¹ * φ (u * χ) := by
  simp [centeredProfile]

/-- A functional `φ : B(T, ℝ) → ℝ` is `χ`-averaging if `φ χ ≠ 0` and for every nonnegative
`u ∈ B(T, ℝ)`, `φ ((centeredProfile φ χ u).posPart * χ) = φ ((centeredProfile φ χ u).negPart * χ)`.
-/
def IsChiAveraging (φ : BoundedMeasurableFun T ℝ → ℝ) (χ : BoundedMeasurableFun T ℝ) : Prop :=
  φ χ ≠ 0 ∧ ∀ u : BoundedMeasurableFun T ℝ, (∀ s, 0 ≤ u s) →
    φ ((centeredProfile φ χ u).posPart * χ) = φ ((centeredProfile φ χ u).negPart * χ)

theorem isChiAveraging_iff {φ : BoundedMeasurableFun T ℝ → ℝ}
    {χ : BoundedMeasurableFun T ℝ} :
    IsChiAveraging φ χ ↔
      φ χ ≠ 0 ∧ ∀ u : BoundedMeasurableFun T ℝ, (∀ s, 0 ≤ u s) →
        φ ((centeredProfile φ χ u).posPart * χ) = φ ((centeredProfile φ χ u).negPart * χ) :=
  Iff.rfl

theorem IsChiAveraging.ne_zero {φ : BoundedMeasurableFun T ℝ → ℝ}
    {χ : BoundedMeasurableFun T ℝ} (h : IsChiAveraging φ χ) : φ χ ≠ 0 :=
  h.1

/-- Balancing identity `φ (ψ^χ_+ * χ) = φ (ψ^χ_- * χ)` for a `χ`-averaging functional `φ` on
nonnegative `u ∈ B(T, ℝ)`. -/
theorem IsChiAveraging.map_posPart_mul_eq {φ : BoundedMeasurableFun T ℝ → ℝ}
    {χ : BoundedMeasurableFun T ℝ} (h : IsChiAveraging φ χ) {u : BoundedMeasurableFun T ℝ}
    (hu : ∀ s, 0 ≤ u s) :
    φ ((centeredProfile φ χ u).posPart * χ) = φ ((centeredProfile φ χ u).negPart * χ) :=
  h.2 u hu

end ChiAveraging

section CenteredProfileHoelder

variable {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T]

/-- Centering any `u ∈ B(T, ℝ)` whose underlying map belongs to `H^ω(T, ℝ)` preserves
membership in `H^ω(T, ℝ)`. -/
theorem centeredProfile_mem_hoelderClass {ω : ModulusOfContinuity}
    (φ : BoundedMeasurableFun T ℝ → ℝ) (χ : BoundedMeasurableFun T ℝ)
    {u : BoundedMeasurableFun T ℝ} (hu : (u : T → ℝ) ∈ hoelderClass ω T ℝ) :
    (centeredProfile φ χ u : T → ℝ) ∈ hoelderClass ω T ℝ := by
  have heq : (centeredProfile φ χ u : T → ℝ) = fun s ↦ u s - (φ χ)⁻¹ * φ (u * χ) :=
    funext (centeredProfile_apply φ χ u)
  rw [heq]
  exact sub_const_mem_hoelderClass hu ((φ χ)⁻¹ * φ (u * χ))

end CenteredProfileHoelder

section CenteredOmegaProfile

variable {T : Type*} [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]

/-- The centered modulus-of-continuity profile `centeredProfile φ χ (omegaDistProfile ω t)`
belongs to `H^ω(T, ℝ)`. -/
theorem centeredProfile_omegaDistProfile_mem_hoelderClass
    (φ : BoundedMeasurableFun T ℝ → ℝ) (χ : BoundedMeasurableFun T ℝ)
    (ω : ModulusOfContinuity) (t : T) :
    (centeredProfile φ χ (omegaDistProfile ω t) : T → ℝ) ∈ hoelderClass ω T ℝ :=
  centeredProfile_mem_hoelderClass φ χ (omegaDistProfile_mem_hoelderClass ω t)

/-- At the basepoint `t`, `centeredProfile φ χ (omegaDistProfile ω t) t` equals
`-( (φ χ)⁻¹ * φ (omegaDistProfile ω t * χ) )`. -/
theorem centeredProfile_omegaDistProfile_apply_self
    (φ : BoundedMeasurableFun T ℝ → ℝ) (χ : BoundedMeasurableFun T ℝ)
    (ω : ModulusOfContinuity) (t : T) :
    centeredProfile φ χ (omegaDistProfile ω t) t =
      -((φ χ)⁻¹ * φ (omegaDistProfile ω t * χ)) := by
  simp

end CenteredOmegaProfile

section DualStructures

/-- Signed-lift decomposition property
`Λ (u.signedLift x) = φ u.posPart • lam x + φ u.negPart • lam (invElem x)` for all
`x ∈ X^c ∩ X^inv` and `u ∈ B(T, ℝ)`. -/
def SatisfiesSignedDecomp {T X Y : Type*} [MeasurableSpace T]
    [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
    [AddCommMonoid Y] [SMul ℝ Y]
    (lam : X → Y) (φ : BoundedMeasurableFun T ℝ → ℝ) (Λ : BoundedMeasurableFun T X → Y) : Prop :=
  ∀ x : X, IsConvexElem x → IsInvertibleElem x → ∀ u : BoundedMeasurableFun T ℝ,
    Λ (u.signedLift x) = φ u.posPart • lam x + φ u.negPart • lam (invElem x)

theorem satisfiesSignedDecomp_iff {T X Y : Type*} [MeasurableSpace T]
    [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
    [AddCommMonoid Y] [SMul ℝ Y]
    {lam : X → Y} {φ : BoundedMeasurableFun T ℝ → ℝ} {Λ : BoundedMeasurableFun T X → Y} :
    SatisfiesSignedDecomp lam φ Λ ↔
      ∀ x : X, IsConvexElem x → IsInvertibleElem x → ∀ u : BoundedMeasurableFun T ℝ,
        Λ (u.signedLift x) = φ u.posPart • lam x + φ u.negPart • lam (invElem x) :=
  Iff.rfl

/-- Dual extremal carrier
`X̃ = {x ∈ X^inv ∩ X^c | lam x ∈ Y^inv ∩ Y^c ∧ lam (invElem x) = invElem (lam x)}`. -/
def dualExtremalSet {X Y : Type*} [AddCommMonoid X] [SMul ℝ X] [AddCommMonoid Y] [SMul ℝ Y]
    (lam : X → Y) : Set X :=
  {x : X | IsInvertibleElem x ∧ IsConvexElem x ∧ IsInvertibleElem (lam x) ∧
    IsConvexElem (lam x) ∧ lam (invElem x) = invElem (lam x)}

@[simp, grind =]
theorem mem_dualExtremalSet_iff {X Y : Type*} [AddCommMonoid X] [SMul ℝ X]
    [AddCommMonoid Y] [SMul ℝ Y] {lam : X → Y} {x : X} :
    x ∈ dualExtremalSet lam ↔
      IsInvertibleElem x ∧ IsConvexElem x ∧ IsInvertibleElem (lam x) ∧
        IsConvexElem (lam x) ∧ lam (invElem x) = invElem (lam x) :=
  Iff.rfl

/-- The set `dualExtremalSet lam` is closed under additive inversion `invElem`. -/
theorem invElem_mem_dualExtremalSet {X Y : Type*}
    [AddCommMonoid X] [DistribMulAction ℝ X] [AddCommMonoid Y] [DistribMulAction ℝ Y]
    {lam : X → Y} {x : X} (hx : x ∈ dualExtremalSet lam) :
    invElem x ∈ dualExtremalSet lam := by
  rcases mem_dualExtremalSet_iff.mp hx with ⟨hxi, hxc, hli, hlc, hmap⟩
  refine mem_dualExtremalSet_iff.mpr ⟨hxi.invElem, (hxi.isConvexElem_invElem hxc).2,
    hmap ▸ hli.invElem, hmap ▸ (hli.isConvexElem_invElem hlc).2, ?_⟩
  rw [invElem_invElem hxi, hmap, invElem_invElem hli]

/-- For any convexifying operator `P` on a semilinear metric space `X`, every element of
`X^inv ∩ X^c` belongs to `dualExtremalSet P`. -/
theorem convexifying_mem_dualExtremalSet {X : Type*} [MetricSpace X] [AddCommMonoid X]
    [DistribMulAction ℝ X] [IsSemilinearSpace X] (P : ConvexifyingOperator X) :
    {x : X | IsInvertibleElem x ∧ IsConvexElem x} ⊆ dualExtremalSet P :=
  fun x ⟨hxi, hxc⟩ ↦ mem_dualExtremalSet_iff.mpr
    ⟨hxi, hxc, P.isInvertibleElem_apply hxi, P.isConvexElem_apply x, P.map_invElem hxi⟩

/-- Any nonzero `x ∈ X^c` in an $L$-space yields a `P`-extremal constant sequence in `X^c`. -/
theorem ConvexifyingOperator.exists_isLambdaExtremalSeq_of_ne_zero {X : Type*} [MetricSpace X]
    [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X] (P : ConvexifyingOperator X)
    {x : X} (hx : IsConvexElem x) (hne : x ≠ 0) :
    ∃ seq : ℕ → X, (∀ n, IsConvexElem (seq n)) ∧ IsLambdaExtremalSeq P seq := by
  rcases exists_convex_unit_of_ne_zero hx hne with ⟨y, hyc, hyd, _⟩
  exact ⟨fun _ ↦ y, fun _ ↦ hyc, isLambdaExtremalSeq_const_of_convexifying P hyc hyd⟩

/-- Any nonzero `x ∈ X^inv ∩ X^c` in an $L$-space yields a `P`-extremal constant sequence in
`dualExtremalSet P`. -/
theorem ConvexifyingOperator.exists_dualExtremal_seq_of_ne_zero {X : Type*} [MetricSpace X]
    [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X] (P : ConvexifyingOperator X)
    {x : X} (hinv : IsInvertibleElem x) (hx : IsConvexElem x) (hne : x ≠ 0) :
    ∃ seq : ℕ → X, (∀ n, seq n ∈ dualExtremalSet P) ∧ IsLambdaExtremalSeq P seq := by
  rcases exists_invertible_convex_unit_of_ne_zero hinv hx hne with ⟨y, hyi, hyc, hyd⟩
  exact ⟨fun _ ↦ y, fun _ ↦ convexifying_mem_dualExtremalSet P ⟨hyi, hyc⟩,
    isLambdaExtremalSeq_const_of_convexifying P hyc hyd⟩

end DualStructures

/-! ### 2. Dual Zero-Measurement Helpers and Dual Deviation Theorem -/

section DualHelpers

variable {T X Y : Type*} [MeasurableSpace T]
  [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
  [AddCommMonoid Y] [DistribMulAction ℝ Y]

/-- For a `χ`-averaging functional `φ`, an operator `Λ` satisfying `SatisfiesSignedDecomp`, a
nonnegative `u ∈ B(T, ℝ)`, and `x ∈ dualExtremalSet lam`, the `χ`-weighted measurement of
`(centeredProfile φ χ u).signedLift x` vanishes. -/
theorem map_smulFun_signedLift_centeredProfile_eq_zero
    {lam : X → Y} {φ : BoundedMeasurableFun T ℝ → ℝ} {Λ : BoundedMeasurableFun T X → Y}
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (havg : IsChiAveraging φ χ)
    (hdecomp : SatisfiesSignedDecomp lam φ Λ) {u : BoundedMeasurableFun T ℝ}
    (hu : ∀ s, 0 ≤ u s) {x : X} (hx : x ∈ dualExtremalSet lam) :
    Λ (χ.smulFun ((centeredProfile φ χ u).signedLift x)) = 0 := by
  rcases mem_dualExtremalSet_iff.mp hx with ⟨hxi, hxc, hli, _, hmap⟩
  rw [BoundedMeasurableFun.smulFun_signedLift_of_nonneg hχ_nonneg,
    satisfiesSignedDecomp_iff.mp hdecomp x hxc hxi,
    BoundedMeasurableFun.posPart_mul_of_nonneg hχ_nonneg,
    BoundedMeasurableFun.negPart_mul_of_nonneg hχ_nonneg,
    ← havg.map_posPart_mul_eq hu, hmap, ← smul_add, add_invElem hli, smul_zero]

end DualHelpers

section DualOmegaHelper

variable {T X Y : Type*}
  [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
  [AddCommMonoid Y] [DistribMulAction ℝ Y]

/-- Specialization of `map_smulFun_signedLift_centeredProfile_eq_zero` to `omegaDistProfile ω t`.
-/
theorem map_smulFun_signedLift_centeredOmegaProfile_eq_zero
    {lam : X → Y} {φ : BoundedMeasurableFun T ℝ → ℝ} {Λ : BoundedMeasurableFun T X → Y}
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (havg : IsChiAveraging φ χ)
    (hdecomp : SatisfiesSignedDecomp lam φ Λ) (ω : ModulusOfContinuity) (t : T)
    {x : X} (hx : x ∈ dualExtremalSet lam) :
    Λ (χ.smulFun ((centeredProfile φ χ (omegaDistProfile ω t)).signedLift x)) = 0 :=
  map_smulFun_signedLift_centeredProfile_eq_zero hχ_nonneg havg hdecomp
    (omegaDistProfile_nonneg ω t) hx

end DualOmegaHelper

section DualMeasuringDeviceDeviation

variable {T X Y : Type*}
  [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
  [MetricSpace Y] [AddCommMonoid Y] [DistribMulAction ℝ Y] [IsLSpace Y]
  {ω : ModulusOfContinuity} {lam : X → Y} {φ : BoundedMeasurableFun T ℝ → ℝ}
  {Λ : BoundedMeasurableFun T X → Y}

/-- At the basepoint `t`, `centeredProfile φ χ (omegaDistProfile ω t) t ≤ 0`. -/
theorem centeredProfile_omegaDistProfile_apply_self_nonpos
    (hΛ : IsLambdaPhiOperator lam φ Λ) {χ : BoundedMeasurableFun T ℝ}
    (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (ω : ModulusOfContinuity) (t : T) :
    centeredProfile φ χ (omegaDistProfile ω t) t ≤ 0 := by
  rw [centeredProfile_omegaDistProfile_apply_self, BoundedMeasurableFun.mul_comm]
  exact neg_nonpos.mpr (deviation_bound_nonneg hΛ hχ_nonneg hχ_pos t)

/-- Evaluating `((centeredProfile φ χ (omegaDistProfile ω t)).signedLift x) t` yields
`((φ χ)⁻¹ * φ (omegaDistProfile ω t * χ)) • invElem x`. -/
theorem signedLift_centeredProfile_omegaDistProfile_apply_self
    (hΛ : IsLambdaPhiOperator lam φ Λ) {χ : BoundedMeasurableFun T ℝ}
    (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (ω : ModulusOfContinuity) (t : T) (x : X) :
    ((centeredProfile φ χ (omegaDistProfile ω t)).signedLift x) t =
      ((φ χ)⁻¹ * φ (omegaDistProfile ω t * χ)) • invElem x := by
  rw [BoundedMeasurableFun.signedLift_apply,
    signedLift_of_nonpos
      (centeredProfile_omegaDistProfile_apply_self_nonpos hΛ hχ_nonneg hχ_pos ω t),
    centeredProfile_omegaDistProfile_apply_self, neg_neg]

/-- Pointwise dual deviation bound: if `f ∈ H^ω(T, X)` satisfies `Λ (χ • f) = 0`, then
`dist (lam (f t)) 0 ≤ (φ χ)⁻¹ * φ (χ * omegaDistProfile ω t)`. -/
theorem dual_measuring_device_deviation_le (hΛ : IsLambdaPhiOperator lam φ Λ)
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (t : T)
    {f : T → X} (hf : f ∈ hoelderClass ω T X)
    (hzero : Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf)) = 0) :
    dist (lam (f t)) 0 ≤ (φ χ)⁻¹ * φ (χ * omegaDistProfile ω t) := by
  simpa [hzero] using measuring_device_deviation_le hΛ hχ_nonneg hχ_pos t hf

/-- Extended-metric (`edist`) form of `dual_measuring_device_deviation_le`. -/
theorem edist_dual_measuring_device_deviation_le (hΛ : IsLambdaPhiOperator lam φ Λ)
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (t : T)
    {f : T → X} (hf : f ∈ hoelderClass ω T X)
    (hzero : Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf)) = 0) :
    edist (lam (f t)) 0 ≤ ENNReal.ofReal ((φ χ)⁻¹ * φ (χ * omegaDistProfile ω t)) := by
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (dual_measuring_device_deviation_le hΛ hχ_nonneg hχ_pos t hf hzero)

/-- The set of dual deviations `{dist (lam (f t)) 0 | f ∈ H^ω(T, X), Λ (χ • f) = 0}` is nonempty
(witnessed by `f = 0`). -/
theorem nonempty_dual_measuring_device_deviation (hΛ : IsLambdaPhiOperator lam φ Λ)
    (ω : ModulusOfContinuity) (χ : BoundedMeasurableFun T ℝ) (t : T) :
    {r : ℝ | ∃ (f : T → X) (hf : f ∈ hoelderClass ω T X),
      Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf)) = 0 ∧ r = dist (lam (f t)) 0}.Nonempty := by
  have hf0 : (fun _ : T ↦ (0 : X)) ∈ hoelderClass ω T X := const_mem_hoelderClass 0
  have hof0 : BoundedMeasurableFun.ofHoelder hf0 = 0 := BoundedMeasurableFun.ext fun _ ↦ by simp
  exact ⟨_, fun _ ↦ 0, hf0, by rw [hof0, BoundedMeasurableFun.smulFun_zero, hΛ.map_zero], rfl⟩

/-- The set of dual deviations `{dist (lam (f t)) 0 | f ∈ H^ω(T, X), Λ (χ • f) = 0}` is bounded
above. -/
theorem bddAbove_dual_measuring_device_deviation (hΛ : IsLambdaPhiOperator lam φ Λ)
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (t : T) :
    BddAbove {r : ℝ | ∃ (f : T → X) (hf : f ∈ hoelderClass ω T X),
      Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf)) = 0 ∧ r = dist (lam (f t)) 0} := by
  refine ⟨(φ χ)⁻¹ * φ (χ * omegaDistProfile ω t), ?_⟩
  rintro _ ⟨f, hf, hzero, rfl⟩
  exact dual_measuring_device_deviation_le hΛ hχ_nonneg hχ_pos t hf hzero

/-- Upper bound on the supremum of `dist (lam (f t)) 0` over `f ∈ H^ω(T, X)` with vanishing
measurement `Λ (χ • f) = 0`. -/
theorem sSup_dual_measuring_device_deviation_le (hΛ : IsLambdaPhiOperator lam φ Λ)
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (t : T) :
    sSup {r : ℝ | ∃ (f : T → X) (hf : f ∈ hoelderClass ω T X),
      Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf)) = 0 ∧ r = dist (lam (f t)) 0} ≤
      (φ χ)⁻¹ * φ (χ * omegaDistProfile ω t) := by
  refine csSup_le (nonempty_dual_measuring_device_deviation hΛ ω χ t) ?_
  rintro _ ⟨f, hf, hzero, rfl⟩
  exact dual_measuring_device_deviation_le hΛ hχ_nonneg hχ_pos t hf hzero

/-- Extended-metric `⨆` upper bound on `edist (lam (f t)) 0` over `f ∈ H^ω(T, X)` with vanishing
measurement `Λ (χ • f) = 0`. -/
theorem iSup_edist_dual_measuring_device_deviation_le (hΛ : IsLambdaPhiOperator lam φ Λ)
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (t : T) :
    (⨆ (f : T → X) (hf : f ∈ hoelderClass ω T X)
      (_ : Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf)) = 0),
      edist (lam (f t)) 0) ≤
      ENNReal.ofReal ((φ χ)⁻¹ * φ (χ * omegaDistProfile ω t)) :=
  iSup₂_le fun _ hf ↦ iSup_le fun hzero ↦
    edist_dual_measuring_device_deviation_le hΛ hχ_nonneg hχ_pos t hf hzero

/-- Witness construction for the dual deviation lower bound from `x ∈ dualExtremalSet lam`. -/
theorem exists_hoelder_witness_dual_deviation
    (hΛ : IsLambdaPhiOperator lam φ Λ) {χ : BoundedMeasurableFun T ℝ}
    (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ) (havg : IsChiAveraging φ χ)
    (hdecomp : SatisfiesSignedDecomp lam φ Λ) (t : T) {x : X}
    (hx : x ∈ dualExtremalSet lam) (hx1 : dist x 0 ≤ 1) :
    ∃ (f : T → X) (hf : f ∈ hoelderClass ω T X),
      Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf)) = 0 ∧
        dist (lam (f t)) 0 = ((φ χ)⁻¹ * φ (χ * omegaDistProfile ω t)) * dist (lam x) 0 := by
  rcases mem_dualExtremalSet_iff.mp hx with ⟨hxi, hxc, hli, _, hmap⟩
  let ψ : BoundedMeasurableFun T ℝ := centeredProfile φ χ (omegaDistProfile ω t)
  let f : T → X := ψ.signedLift x
  have hfeq : f = signedLift ψ x := funext fun s ↦ BoundedMeasurableFun.signedLift_apply ψ x s
  have hf : f ∈ hoelderClass ω T X := hfeq ▸
    signedLift_mem_hoelderClass (centeredProfile_omegaDistProfile_mem_hoelderClass φ χ ω t)
      hxi hxc hx1
  have hof : BoundedMeasurableFun.ofHoelder hf = ψ.signedLift x :=
    BoundedMeasurableFun.ext fun _ ↦ by simp [f]
  have hzero : Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf)) = 0 := by
    rw [hof]
    exact map_smulFun_signedLift_centeredProfile_eq_zero hχ_nonneg havg hdecomp
      (omegaDistProfile_nonneg ω t) hx
  refine ⟨f, hf, hzero, ?_⟩
  have hft : f t = ((φ χ)⁻¹ * φ (χ * omegaDistProfile ω t)) • invElem x := by
    simpa [f, ψ, BoundedMeasurableFun.mul_comm] using
      signedLift_centeredProfile_omegaDistProfile_apply_self hΛ hχ_nonneg hχ_pos ω t x
  have hC : 0 ≤ (φ χ)⁻¹ * φ (χ * omegaDistProfile ω t) :=
    deviation_bound_nonneg hΛ hχ_nonneg hχ_pos t
  rw [hft, isPosHomogeneous_iff.mp hΛ.homogeneousLipschitz.isPosHomogeneous hC,
    dist_smul_zero_of_isLSpace, abs_of_nonneg hC, hmap, dist_invElem_zero hli]

/-- Exact dual deviation formula in `ℝ` when `φ` is `χ`-averaging, `Λ` satisfies
`SatisfiesSignedDecomp`, and `dualExtremalSet lam` admits a `lam`-extremal sequence (holding in
any semi-isotropic $L$-space `X`). -/
theorem sSup_dual_measuring_device_deviation_eq (hΛ : IsLambdaPhiOperator lam φ Λ)
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ)
    (havg : IsChiAveraging φ χ) (hdecomp : SatisfiesSignedDecomp lam φ Λ) (t : T)
    (hex : ∃ x : ℕ → X, (∀ n, x n ∈ dualExtremalSet lam) ∧ IsLambdaExtremalSeq lam x) :
    sSup {r : ℝ | ∃ (f : T → X) (hf : f ∈ hoelderClass ω T X),
      Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf)) = 0 ∧ r = dist (lam (f t)) 0} =
      (φ χ)⁻¹ * φ (χ * omegaDistProfile ω t) := by
  refine le_antisymm (sSup_dual_measuring_device_deviation_le hΛ hχ_nonneg hχ_pos t) ?_
  rcases hex with ⟨x, hxd, hx_ext⟩
  let C : ℝ := (φ χ)⁻¹ * φ (χ * omegaDistProfile ω t)
  have hlim : Tendsto (fun n ↦ C * dist (lam (x n)) 0) atTop (nhds C) := by
    simpa [mul_one] using hx_ext.tendsto_dist.const_mul C
  refine le_of_tendsto' hlim fun n ↦ ?_
  rcases exists_hoelder_witness_dual_deviation (ω := ω) hΛ hχ_nonneg hχ_pos havg hdecomp t
      (hxd n) (hx_ext.dist_eq_one n).le with ⟨f, hf, hzero, hval⟩
  exact le_csSup (bddAbove_dual_measuring_device_deviation hΛ hχ_nonneg hχ_pos t)
    ⟨f, hf, hzero, hval.symm⟩

/-- Exact dual deviation formula in `ℝ≥0∞` when `φ` is `χ`-averaging, `Λ` satisfies
`SatisfiesSignedDecomp`, and `dualExtremalSet lam` admits a `lam`-extremal sequence (holding in
any semi-isotropic $L$-space `X`). -/
theorem iSup_edist_dual_measuring_device_deviation_eq (hΛ : IsLambdaPhiOperator lam φ Λ)
    {χ : BoundedMeasurableFun T ℝ} (hχ_nonneg : ∀ s, 0 ≤ χ s) (hχ_pos : 0 < φ χ)
    (havg : IsChiAveraging φ χ) (hdecomp : SatisfiesSignedDecomp lam φ Λ) (t : T)
    (hex : ∃ x : ℕ → X, (∀ n, x n ∈ dualExtremalSet lam) ∧ IsLambdaExtremalSeq lam x) :
    (⨆ (f : T → X) (hf : f ∈ hoelderClass ω T X)
      (_ : Λ (χ.smulFun (BoundedMeasurableFun.ofHoelder hf)) = 0),
      edist (lam (f t)) 0) =
      ENNReal.ofReal ((φ χ)⁻¹ * φ (χ * omegaDistProfile ω t)) := by
  refine le_antisymm (iSup_edist_dual_measuring_device_deviation_le hΛ hχ_nonneg hχ_pos t) ?_
  rcases hex with ⟨x, hxd, hx_ext⟩
  let C : ℝ := (φ χ)⁻¹ * φ (χ * omegaDistProfile ω t)
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (C * dist (lam (x n)) 0)) atTop
      (nhds (ENNReal.ofReal C)) :=
    ENNReal.tendsto_ofReal (by simpa [mul_one] using hx_ext.tendsto_dist.const_mul C)
  refine le_of_tendsto' hlim fun n ↦ ?_
  rcases exists_hoelder_witness_dual_deviation (ω := ω) hΛ hχ_nonneg hχ_pos havg hdecomp t
      (hxd n) (hx_ext.dist_eq_one n).le with ⟨f, hf, hzero, hval⟩
  rw [← hval, ← edist_dist]
  exact le_iSup₂_of_le f hf (le_iSup_of_le hzero le_rfl)

end DualMeasuringDeviceDeviation

end Papers.arxiv_2508_18747
