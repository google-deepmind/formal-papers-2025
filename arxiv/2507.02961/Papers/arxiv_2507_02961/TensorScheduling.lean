module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuesong Zhou, Taehooie Kim, Mostafa Ameli,
   Henan Zhu, Yudai Honma, Ram M. Pendyala, "Flow-Through Tensors: A Unified Computational Graph
   Architecture for Multi-Layer Transportation Network Optimization", arXiv:2507.02961v2,
   https://arxiv.org/abs/2507.02961v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.LinearAlgebra.TensorProduct.RealTensor

/-!
# Multi-Dimensional Transportation Tensors, CP/Tucker Decompositions, and Rotation Schedules

This module formalizes Section 3.2 ("Multi-Dimensional Tensor Representation and Management
Strategies") of Zhou, Kim, Ameli, Zhu, Honma, and Pendyala, *Flow-Through Tensors: A Unified
Computational Graph Architecture for Multi-Layer Transportation Network Optimization*
(`arXiv:2507.02961`), on top of the coordinate-tensor and `RealTensor` APIs in `PaperLib`,
under standard Lean axioms.

## Main declarations

* `TrafficAxis`, `trafficAxisEquiv`, `TrafficTensor`, `trafficTensorToEuclidean`,
  `trafficAxisToTensorEquiv`: 8-mode transportation tensor representation bridging semantic axes
  to `TrafficTensor dims` and isometrically to `RealTensor 8 dims`.
* `cpSynthesis`, `isCPDecomp_cpSynthesis`, `cpRank_cpSynthesis_le`,
  `sq_frobeniusNorm_sub_cpSynthesis`, `frobeniusNorm_cpSynthesis_le`: weighted CP tensor synthesis,
  rank bounds, exact Frobenius approximation error identity, and norm upper bounds.
* `morningPeakWeights`, `morningPeakDims`, `morningPeakFactors`, `morningPeakTensor`,
  `cpRank_morningPeakTensor`, `orthogonalRank_morningPeakTensor`: concrete 3-component morning-peak
  traffic tensor witness on `![2, 2, 2, 2, 2, 2, 2, 4]` with weights `![0.50, 0.30, 0.20]` and
  exact CP and orthogonal rank `3`.
* `componentDayFlow`, `factorGuidedRotation`, `componentDayFlow_bounds`,
  `sum_componentDayFlow_eq`, `horizonSavings_eq`, `fourWeekSchoolSchedule`,
  `sum_fourWeekSchoolSchedule`, `fourWeekSchoolSchedule_savings_eq`: factor-guided daily rotation
  flows, convex-combination bounds, total horizon savings identities, and 4-week schedule.
* `tuckerSynthesis`, `tuckerSynthesis_eq_seqModeProd`,
  `frobeniusNorm_tuckerSynthesis_of_isOrthonormalCols`, `sq_frobeniusNorm_sub_tuckerSynthesis_proj`,
  `exists_orthogonalTucker_of_cpSynthesis`, `trafficTuckerWitness`: Tucker synthesis via
  `Matrix.TuckerDecomp.eval`, sequential mode-`n` equality, CP-to-orthogonal-Tucker conversion,
  and a non-vacuous `3 × 2 × 2` transportation Tucker witness.

## Source correspondence

Corresponds to Section 3.2 (`\label{eq:tensor}`–`\label{eq:tucker}`, lines 848–915) of
`main.tex` (`arXiv:2507.02961`):
* Eq. `\eqref{eq:tensor}` (line 856): `TrafficAxis`, `trafficAxisEquiv`, `TrafficTensor`,
  `trafficTensorToEuclidean`, `trafficAxisToTensorEquiv`.
* Eq. `\eqref{eq:cp}` (line 863): `cpSynthesis`, `isCPDecomp_cpSynthesis`,
  `cpRank_cpSynthesis_le`, `sq_frobeniusNorm_sub_cpSynthesis`, `frobeniusNorm_cpSynthesis_le`.
* Eq. `\eqref{eq:lambda}` (lines 868–874): `morningPeakWeights`, `morningPeakTensor`,
  `cpRank_morningPeakTensor`.
* Eq. `\eqref{eq:rotation_tensor}` (lines 878–884): `factorGuidedRotation`,
  `componentDayFlow_factorGuidedRotation`.
* Eq. `\eqref{eq:day_flow}` (line 891): `componentDayFlow`, `componentDayFlow_bounds`,
  `sum_componentDayFlow_eq`, `horizonSavings_eq`.
* Eq. `\eqref{eq:rotation_schedule}` (lines 898–904): `fourWeekSchoolSchedule`,
  `sum_fourWeekSchoolSchedule`, `fourWeekSchoolSchedule_horizon_eq`,
  `fourWeekSchoolSchedule_savings_eq`.
* Eq. `\eqref{eq:tucker}` (line 909): `tuckerSynthesis`, `tuckerSynthesis_eq_seqModeProd`,
  `exists_orthogonalTucker_of_cpSynthesis`, `trafficTuckerWitness`.
-/

@[expose] public section

namespace Papers.arxiv_2507_02961

open scoped InnerProductSpace Matrix

/-! ### 1. Eight-mode transportation demand and flow tensor -/

section EightModeTensor

/-- The eight semantic modes of a multi-dimensional transportation demand and flow tensor:
user class, vehicle type, mobility tour, trip purpose, time of day, day of week, route, and
planning day. -/
inductive TrafficAxis : Type
  | userClass | vehicleType | tour | purpose | tod | dow | route | day
  deriving DecidableEq, Repr

/-- Equivalence identifying the eight semantic transportation axes with `Fin 8` in canonical
order `(userClass, vehicleType, tour, purpose, tod, dow, route, day)`. -/
def trafficAxisEquiv : TrafficAxis ≃ Fin 8 where
  toFun
    | .userClass => 0
    | .vehicleType => 1
    | .tour => 2
    | .purpose => 3
    | .tod => 4
    | .dow => 5
    | .route => 6
    | .day => 7
  invFun i := match i with
    | ⟨0, _⟩ => .userClass | ⟨1, _⟩ => .vehicleType | ⟨2, _⟩ => .tour | ⟨3, _⟩ => .purpose
    | ⟨4, _⟩ => .tod | ⟨5, _⟩ => .dow | ⟨6, _⟩ => .route | ⟨7, _⟩ => .day
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Definitional expansion of `trafficAxisEquiv`. -/
theorem trafficAxisEquiv_def :
    trafficAxisEquiv.toFun = fun a ↦ match a with
      | .userClass => 0 | .vehicleType => 1 | .tour => 2 | .purpose => 3
      | .tod => 4 | .dow => 5 | .route => 6 | .day => 7 := rfl

instance : Fintype TrafficAxis := Fintype.ofEquiv (Fin 8) trafficAxisEquiv.symm

/-- `TrafficAxis` has cardinality `8`. -/
@[simp, grind =] theorem card_trafficAxis : Fintype.card TrafficAxis = 8 := by
  simpa using Fintype.card_congr trafficAxisEquiv

/-- Coordinate value of `trafficAxisEquiv` on `TrafficAxis.userClass`. -/
@[simp, grind =] theorem trafficAxisEquiv_userClass : trafficAxisEquiv .userClass = 0 := rfl
/-- Coordinate value of `trafficAxisEquiv` on `TrafficAxis.vehicleType`. -/
@[simp, grind =] theorem trafficAxisEquiv_vehicleType : trafficAxisEquiv .vehicleType = 1 := rfl
/-- Coordinate value of `trafficAxisEquiv` on `TrafficAxis.tour`. -/
@[simp, grind =] theorem trafficAxisEquiv_tour : trafficAxisEquiv .tour = 2 := rfl
/-- Coordinate value of `trafficAxisEquiv` on `TrafficAxis.purpose`. -/
@[simp, grind =] theorem trafficAxisEquiv_purpose : trafficAxisEquiv .purpose = 3 := rfl
/-- Coordinate value of `trafficAxisEquiv` on `TrafficAxis.tod`. -/
@[simp, grind =] theorem trafficAxisEquiv_tod : trafficAxisEquiv .tod = 4 := rfl
/-- Coordinate value of `trafficAxisEquiv` on `TrafficAxis.dow`. -/
@[simp, grind =] theorem trafficAxisEquiv_dow : trafficAxisEquiv .dow = 5 := rfl
/-- Coordinate value of `trafficAxisEquiv` on `TrafficAxis.route`. -/
@[simp, grind =] theorem trafficAxisEquiv_route : trafficAxisEquiv .route = 6 := rfl
/-- Coordinate value of `trafficAxisEquiv` on `TrafficAxis.day`. -/
@[simp, grind =] theorem trafficAxisEquiv_day : trafficAxisEquiv .day = 7 := rfl

/-- An 8-mode real transportation demand or flow tensor indexed by `dims : Fin 8 → ℕ`. -/
abbrev TrafficTensor (dims : Fin 8 → ℕ) : Type := ((k : Fin 8) → Fin (dims k)) → ℝ

/-- Isometric `ℝ`-linear equivalence embedding `TrafficTensor dims` into
`EuclideanSpace ℝ ((k : Fin 8) → Fin (dims k))` via `Matrix.tensorEuclideanEquiv`. -/
def trafficTensorToEuclidean (dims : Fin 8 → ℕ) :
    TrafficTensor dims ≃ₗ[ℝ] EuclideanSpace ℝ ((k : Fin 8) → Fin (dims k)) :=
  Matrix.tensorEuclideanEquiv

/-- Definitional expansion of `trafficTensorToEuclidean`. -/
theorem trafficTensorToEuclidean_def (dims : Fin 8 → ℕ) :
    trafficTensorToEuclidean dims = Matrix.tensorEuclideanEquiv := rfl

/-- Entrywise evaluation of `trafficTensorToEuclidean dims X`. -/
@[simp, grind =] theorem trafficTensorToEuclidean_apply (dims : Fin 8 → ℕ)
    (X : TrafficTensor dims) (i : (k : Fin 8) → Fin (dims k)) :
    (trafficTensorToEuclidean dims X).ofLp i = X i :=
  Matrix.ofLp_tensorEuclideanEquiv X i

/-- Entrywise evaluation of `(trafficTensorToEuclidean dims).symm`. -/
@[simp, grind =] theorem trafficTensorToEuclidean_symm_apply (dims : Fin 8 → ℕ)
    (X : EuclideanSpace ℝ ((k : Fin 8) → Fin (dims k))) (i : (k : Fin 8) → Fin (dims k)) :
    (trafficTensorToEuclidean dims).symm X i = X.ofLp i :=
  Matrix.tensorEuclideanEquiv_symm_apply X i

/-- `trafficTensorToEuclidean` identifies the coordinate Frobenius inner product with the
`EuclideanSpace` Hilbert inner product. -/
theorem frobeniusInner_eq_inner_trafficTensorToEuclidean (dims : Fin 8 → ℕ)
    (X Y : TrafficTensor dims) :
    Matrix.frobeniusInner X Y =
      ⟪trafficTensorToEuclidean dims X, trafficTensorToEuclidean dims Y⟫_ℝ :=
  Matrix.frobeniusInner_eq_inner X Y

/-- `trafficTensorToEuclidean` is an isometry identifying `Matrix.frobeniusNorm` with the
`EuclideanSpace` Euclidean norm. -/
theorem frobeniusNorm_eq_norm_trafficTensorToEuclidean (dims : Fin 8 → ℕ)
    (X : TrafficTensor dims) :
    Matrix.frobeniusNorm X = ‖trafficTensorToEuclidean dims X‖ :=
  Matrix.frobeniusNorm_eq_norm X

/-- `trafficTensorToEuclidean` preserves Frobenius distances between 8-mode traffic tensors. -/
theorem frobeniusNorm_sub_eq_norm_sub_trafficTensorToEuclidean (dims : Fin 8 → ℕ)
    (X Y : TrafficTensor dims) :
    Matrix.frobeniusNorm (X - Y) =
      ‖(trafficTensorToEuclidean dims X : EuclideanSpace ℝ ((k : Fin 8) → Fin (dims k))) -
        (trafficTensorToEuclidean dims Y : EuclideanSpace ℝ ((k : Fin 8) → Fin (dims k)))‖ := by
  rw [frobeniusNorm_eq_norm_trafficTensorToEuclidean, map_sub]

/-- Linear equivalence transporting `TrafficAxis`-indexed multiway arrays to `TrafficTensor`
along `trafficAxisEquiv.symm`. -/
def trafficAxisToTensorEquiv (dims : TrafficAxis → ℕ) :
    (((a : TrafficAxis) → Fin (dims a)) → ℝ) ≃ₗ[ℝ]
      TrafficTensor (fun k ↦ dims (trafficAxisEquiv.symm k)) :=
  Matrix.permuteModes ℝ trafficAxisEquiv.symm

/-- `trafficAxisToTensorEquiv` preserves `Matrix.frobeniusNorm`. -/
@[simp, grind =] theorem frobeniusNorm_trafficAxisToTensorEquiv (dims : TrafficAxis → ℕ)
    (X : ((a : TrafficAxis) → Fin (dims a)) → ℝ) :
    Matrix.frobeniusNorm (trafficAxisToTensorEquiv dims X) = Matrix.frobeniusNorm X :=
  Matrix.frobeniusNorm_permuteModes trafficAxisEquiv.symm X

end EightModeTensor

/-! ### 2. Canonical polyadic (CP) decomposition bridge -/

section CPDecomposition

/-- Canonical polyadic (CP) synthesis of a `d`-mode real coordinate tensor as a weighted sum
of `R` rank-one outer products `∑ r, lam r • Matrix.outerProd (factors r)`. -/
def cpSynthesis {d R : ℕ} {n : Fin d → ℕ} (lam : Fin R → ℝ)
    (factors : Fin R → (k : Fin d) → Fin (n k) → ℝ) :
    ((k : Fin d) → Fin (n k)) → ℝ :=
  ∑ r : Fin R, lam r • Matrix.outerProd (factors r)

/-- Definitional expansion of `cpSynthesis`. -/
theorem cpSynthesis_def {d R : ℕ} {n : Fin d → ℕ} (lam : Fin R → ℝ)
    (factors : Fin R → (k : Fin d) → Fin (n k) → ℝ) :
    cpSynthesis lam factors = ∑ r : Fin R, lam r • Matrix.outerProd (factors r) := rfl

/-- Coordinatewise evaluation of `cpSynthesis` at a multi-index `i`. -/
@[simp, grind =] theorem cpSynthesis_apply {d R : ℕ} {n : Fin d → ℕ} (lam : Fin R → ℝ)
    (factors : Fin R → (k : Fin d) → Fin (n k) → ℝ) (i : (k : Fin d) → Fin (n k)) :
    cpSynthesis lam factors i = ∑ r : Fin R, lam r * ∏ k : Fin d, factors r k (i k) := by
  simp [cpSynthesis_def, Matrix.outerProd_apply]

/-- Every `R`-component CP synthesis satisfies `Matrix.IsCPDecomp _ R`. -/
theorem isCPDecomp_cpSynthesis {d R : ℕ} {n : Fin d → ℕ} (lam : Fin R → ℝ)
    (factors : Fin R → (k : Fin d) → Fin (n k) → ℝ) :
    Matrix.IsCPDecomp (cpSynthesis lam factors) R :=
  ⟨lam, factors, rfl⟩

/-- An `R`-component CP synthesis has `Matrix.cpRank` at most `R`. -/
theorem cpRank_cpSynthesis_le {d R : ℕ} {n : Fin d → ℕ} (lam : Fin R → ℝ)
    (factors : Fin R → (k : Fin d) → Fin (n k) → ℝ) :
    Matrix.cpRank (cpSynthesis lam factors) ≤ R :=
  Matrix.cpRank_le_of_isCPDecomp (isCPDecomp_cpSynthesis lam factors)

/-- `Matrix.tensorEuclideanEquiv` carries `cpSynthesis` to the corresponding weighted sum of
embedded `Matrix.outerProd` terms in `RealTensor`. -/
theorem tensorEuclideanEquiv_cpSynthesis {d R : ℕ} {n : Fin d → ℕ} (lam : Fin R → ℝ)
    (factors : Fin R → (k : Fin d) → Fin (n k) → ℝ) :
    Matrix.tensorEuclideanEquiv (cpSynthesis lam factors) =
      ∑ r : Fin R, lam r • Matrix.tensorEuclideanEquiv (Matrix.outerProd (factors r)) := by
  rw [cpSynthesis_def, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ map_smul _ _ _

/-- Squared Frobenius norm of `cpSynthesis lam factors` expressed via factor dot products. -/
theorem sq_frobeniusNorm_cpSynthesis {d R : ℕ} {n : Fin d → ℕ} (lam : Fin R → ℝ)
    (factors : Fin R → (k : Fin d) → Fin (n k) → ℝ) :
    Matrix.frobeniusNorm (cpSynthesis lam factors) ^ 2 =
      ∑ r : Fin R, ∑ r' : Fin R,
        lam r * lam r' * ∏ k : Fin d, (factors r k ⬝ᵥ factors r' k) := by
  rw [Matrix.sq_frobeniusNorm, cpSynthesis_def, Matrix.frobeniusInner_sum_left]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.frobeniusInner_sum_right]
  refine Finset.sum_congr rfl fun r' _ ↦ ?_
  rw [Matrix.frobeniusInner_smul_left, Matrix.frobeniusInner_smul_right,
    Matrix.frobeniusInner_outerProd]
  ring

/-- Frobenius approximation error identity for approximating `X` by `cpSynthesis lam factors`. -/
theorem sq_frobeniusNorm_sub_cpSynthesis {d R : ℕ} {n : Fin d → ℕ}
    (X : ((k : Fin d) → Fin (n k)) → ℝ) (lam : Fin R → ℝ)
    (factors : Fin R → (k : Fin d) → Fin (n k) → ℝ) :
    Matrix.frobeniusNorm (X - cpSynthesis lam factors) ^ 2 =
      Matrix.frobeniusNorm X ^ 2 -
        2 * ∑ r : Fin R, lam r * Matrix.frobeniusInner X (Matrix.outerProd (factors r)) +
        Matrix.frobeniusNorm (cpSynthesis lam factors) ^ 2 := by
  have hinner : Matrix.frobeniusInner X (cpSynthesis lam factors) =
      ∑ r : Fin R, lam r * Matrix.frobeniusInner X (Matrix.outerProd (factors r)) := by
    rw [cpSynthesis_def, Matrix.frobeniusInner_sum_right]
    exact Finset.sum_congr rfl fun r _ ↦ Matrix.frobeniusInner_smul_right ..
  rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_sub_left, Matrix.frobeniusInner_sub_right,
    Matrix.frobeniusInner_sub_right, Matrix.frobeniusInner_comm (cpSynthesis lam factors) X,
    hinner, ← Matrix.sq_frobeniusNorm, ← Matrix.sq_frobeniusNorm]
  ring

/-- For normalized pairwise Frobenius-orthogonal CP factors, the Frobenius norm squared of
`cpSynthesis lam factors` equals `∑ r, (lam r)^2`. -/
theorem sq_frobeniusNorm_cpSynthesis_orthogonal {d R : ℕ} {n : Fin d → ℕ} (lam : Fin R → ℝ)
    (factors : Fin R → (k : Fin d) → Fin (n k) → ℝ)
    (hunit : ∀ r k, factors r k ⬝ᵥ factors r k = 1)
    (horth : Pairwise fun i j ↦
      Matrix.frobeniusInner (Matrix.outerProd (factors i)) (Matrix.outerProd (factors j)) = 0) :
    Matrix.frobeniusNorm (cpSynthesis lam factors) ^ 2 = ∑ r : Fin R, lam r ^ 2 :=
  Matrix.sq_frobeniusNorm_sum_of_normalized_orthogonal lam factors hunit horth

/-- Frobenius norm triangle upper bound on `cpSynthesis lam factors` in terms of the mode
vector Euclidean norms `Real.sqrt (factors r k ⬝ᵥ factors r k)`. -/
theorem frobeniusNorm_cpSynthesis_le {d R : ℕ} {n : Fin d → ℕ} (lam : Fin R → ℝ)
    (factors : Fin R → (k : Fin d) → Fin (n k) → ℝ) :
    Matrix.frobeniusNorm (cpSynthesis lam factors) ≤
      ∑ r : Fin R, |lam r| * ∏ k : Fin d, Real.sqrt (factors r k ⬝ᵥ factors r k) := by
  rw [Matrix.frobeniusNorm_eq_norm, cpSynthesis_def, map_sum]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [Matrix.norm_tensorEuclideanEquiv, Matrix.frobeniusNorm_smul, Matrix.frobeniusNorm_outerProd]

/-- Frobenius norm triangle upper bound on `cpSynthesis lam factors` expressed using
`EuclideanSpace` norms on each mode vector. -/
theorem frobeniusNorm_cpSynthesis_le_euclidean {d R : ℕ} {n : Fin d → ℕ} (lam : Fin R → ℝ)
    (factors : Fin R → (k : Fin d) → Fin (n k) → ℝ) :
    Matrix.frobeniusNorm (cpSynthesis lam factors) ≤
      ∑ r : Fin R, |lam r| *
        ∏ k : Fin d, ‖(WithLp.toLp 2 (factors r k) : EuclideanSpace ℝ (Fin (n k)))‖ := by
  refine (frobeniusNorm_cpSynthesis_le lam factors).trans_eq ?_
  refine Finset.sum_congr rfl fun r _ ↦ congrArg (|lam r| * ·) (Finset.prod_congr rfl fun k _ ↦ ?_)
  have hsq : Real.sqrt (factors r k ⬝ᵥ factors r k) ^ 2 =
      ‖(WithLp.toLp 2 (factors r k) : EuclideanSpace ℝ (Fin (n k)))‖ ^ 2 := by
    have hnn : 0 ≤ factors r k ⬝ᵥ factors r k :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (factors r k i)
    rw [Real.sq_sqrt hnn, EuclideanSpace.norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Real.norm_eq_abs, sq]
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp hsq

end CPDecomposition

/-! ### 3. Morning-peak latent patterns, factor-guided rotation, and 4-week schedule -/

section MorningPeakAndRotation

/-- Weekday morning-peak latent component weights `[0.50, 0.30, 0.20]` representing work
commuters in single-occupancy vehicles, school drop-offs, and medical or personal appointments. -/
def morningPeakWeights : Fin 3 → ℝ := ![0.50, 0.30, 0.20]

/-- Definitional expansion of `morningPeakWeights`. -/
theorem morningPeakWeights_def : morningPeakWeights = ![0.50, 0.30, 0.20] := rfl

/-- All three morning-peak latent component weights are strictly positive. -/
theorem morningPeakWeights_pos (r : Fin 3) : 0 < morningPeakWeights r := by
  fin_cases r <;> norm_num [morningPeakWeights]

/-- The morning-peak latent component weights lie in `[0, 1]`. -/
theorem morningPeakWeights_mem_Icc (r : Fin 3) : morningPeakWeights r ∈ Set.Icc 0 1 := by
  fin_cases r <;> norm_num [morningPeakWeights]

/-- The three morning-peak latent component weights sum to `1`. -/
theorem sum_morningPeakWeights : ∑ r : Fin 3, morningPeakWeights r = 1 := by
  simp [morningPeakWeights, Fin.sum_univ_three]; norm_num

/-- Mode dimensions `![2, 2, 2, 2, 2, 2, 2, 4]` for the 8-mode morning-peak traffic tensor
witness. -/
def morningPeakDims : Fin 8 → ℕ := ![2, 2, 2, 2, 2, 2, 2, 4]

/-- Concrete 8-mode factor profiles for the 3 weekday morning-peak latent travel components
(work commuters in SOV, school drop-offs, and medical/personal appointments) across modes
`(userClass, vehicleType, tour, purpose, tod, dow, route, day)`. -/
def morningPeakFactors (r : Fin 3) (k : Fin 8) (a : Fin (morningPeakDims k)) : ℝ :=
  if k.1 = 7 then
    if r.1 = 0 then (if a.1 = 0 ∨ a.1 = 2 then 1 else 0)
    else if r.1 = 1 then (if a.1 = 1 ∨ a.1 = 3 then 1 else 0)
    else (if a.1 = 2 ∨ a.1 = 3 then 1 else 0)
  else if r.1 = 0 then (if a.1 = 0 then 1 else 0)
  else if r.1 = 1 then
    if k.1 = 0 ∨ k.1 = 4 ∨ k.1 = 5 then (if a.1 = 0 then 1 else 0)
    else (if a.1 = 1 then 1 else 0)
  else
    if k.1 = 1 ∨ k.1 = 3 ∨ k.1 = 6 then (if a.1 = 0 then 1 else 0)
    else (if a.1 = 1 then 1 else 0)

/-- The 8-mode 3-component morning-peak traffic tensor witness on `morningPeakDims`. -/
def morningPeakTensor : TrafficTensor morningPeakDims :=
  cpSynthesis morningPeakWeights morningPeakFactors

private lemma morningPeakDims_pos (j : Fin 8) : 0 < morningPeakDims j := by
  fin_cases j <;> decide

private lemma one_lt_morningPeakDims (j : Fin 8) : 1 < morningPeakDims j := by
  fin_cases j <;> decide

private lemma lt_morningPeakDims_seven (i : Fin 3) : i.1 < morningPeakDims 7 := by
  simp [morningPeakDims]; omega

private def morningPeakRestIdx (s : Fin 3)
    (j : {j : Fin 8 // j ≠ 7}) : Fin (morningPeakDims j.1) :=
  if s.1 = 0 then ⟨0, morningPeakDims_pos j.1⟩
  else if s.1 = 1 then
    if j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 6 then ⟨1, one_lt_morningPeakDims j.1⟩
    else ⟨0, morningPeakDims_pos j.1⟩
  else
    if j.1 = 0 ∨ j.1 = 2 ∨ j.1 = 4 ∨ j.1 = 5 then ⟨1, one_lt_morningPeakDims j.1⟩
    else ⟨0, morningPeakDims_pos j.1⟩

private lemma morningPeak_prod_rest (r s : Fin 3) :
    (∏ j : Fin 8,
        if h : j = 7 then (1 : ℝ)
        else morningPeakFactors r j (morningPeakRestIdx s ⟨j, h⟩)) =
      if r = s then 1 else 0 := by
  fin_cases r <;> fin_cases s <;>
    simp [Fin.prod_univ_eight, morningPeakFactors, morningPeakRestIdx]

private lemma morningPeak_modeUnfold_rank_ge_three :
    3 ≤ (Matrix.modeUnfold (7 : Fin 8) morningPeakTensor).rank := by
  let P : Matrix (Fin 3) (Fin (morningPeakDims 7)) ℝ :=
    Matrix.of fun i l ↦ if i.1 = l.1 then 1 else 0
  let Q : Matrix ((j : {j : Fin 8 // j ≠ 7}) → Fin (morningPeakDims j.1)) (Fin 3) ℝ :=
    Matrix.of fun col s ↦ if col = morningPeakRestIdx s then 1 else 0
  let S : Matrix (Fin 3) (Fin 3) ℝ := P * (Matrix.modeUnfold (7 : Fin 8) morningPeakTensor * Q)
  have hS : ∀ i s : Fin 3,
      S i s = morningPeakWeights s * morningPeakFactors s 7 ⟨i.1, lt_morningPeakDims_seven i⟩ := by
    intro i s
    simp only [S, Matrix.mul_apply, P, Q, Matrix.of_apply, Matrix.modeUnfold_apply]
    rw [Finset.sum_eq_single ⟨i.1, lt_morningPeakDims_seven i⟩
      (fun l _ hl ↦ by
        have hne : i.1 ≠ l.1 := fun heq ↦ hl (Fin.ext heq.symm)
        simp [hne])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single (morningPeakRestIdx s)
      (fun col _ hne ↦ by simp [hne])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [↓reduceIte, mul_one, morningPeakTensor, cpSynthesis_apply]
    have hterm : ∀ r : Fin 3,
        (∏ k : Fin 8, morningPeakFactors r k
          (if h : k = 7 then h ▸ ⟨i.1, lt_morningPeakDims_seven i⟩
           else morningPeakRestIdx s ⟨k, h⟩)) =
          morningPeakFactors r 7 ⟨i.1, lt_morningPeakDims_seven i⟩ *
            (∏ k : Fin 8,
              if h : k = 7 then (1 : ℝ)
              else morningPeakFactors r k (morningPeakRestIdx s ⟨k, h⟩)) := fun r ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (7 : Fin 8)),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (7 : Fin 8))]
      simp only [↓reduceDIte, one_mul]
      exact congrArg _ (Finset.prod_congr rfl fun k hk ↦ by
        simp [Finset.ne_of_mem_erase hk])
    simp_rw [hterm, morningPeak_prod_rest]
    rw [Finset.sum_eq_single s
      (fun r _ hr ↦ by simp [hr])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp
  have hS_inj : Function.Injective S.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 := congr_fun hv 0; have h1 := congr_fun hv 1; have h2 := congr_fun hv 2
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Pi.zero_apply, hS, morningPeakWeights, morningPeakFactors] at h0 h1 h2
    norm_num at h0 h1 h2
    have hv0 : v 0 = 0 := by linarith
    have hv1 : v 1 = 0 := by linarith
    have hv2 : v 2 = 0 := by linarith
    ext k; fin_cases k <;> assumption
  have hrankS : S.rank = 3 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hS_inj, Module.finrank_fin_fun]
  have hle : S.rank ≤ (Matrix.modeUnfold (7 : Fin 8) morningPeakTensor).rank :=
    (Matrix.rank_mul_le_right P _).trans (Matrix.rank_mul_le_left _ Q)
  omega

/-- The 3-component morning-peak traffic tensor has exact CP rank `3`. -/
theorem cpRank_morningPeakTensor : Matrix.cpRank morningPeakTensor = 3 := by
  have hge : 3 ≤ Matrix.cpRank morningPeakTensor :=
    morningPeak_modeUnfold_rank_ge_three.trans
      (Matrix.rank_modeUnfold_le_cpRank (7 : Fin 8) morningPeakTensor)
  have hle : Matrix.cpRank morningPeakTensor ≤ 3 :=
    cpRank_cpSynthesis_le morningPeakWeights morningPeakFactors
  omega

/-- The 3-component morning-peak traffic tensor has strictly positive CP rank `1 ≤ cpRank`. -/
theorem one_le_cpRank_morningPeakTensor : 1 ≤ Matrix.cpRank morningPeakTensor := by
  rw [cpRank_morningPeakTensor]; omega

/-- The 3-component morning-peak traffic tensor has CP rank at most `3`. -/
theorem cpRank_morningPeakTensor_le : Matrix.cpRank morningPeakTensor ≤ 3 := by
  rw [cpRank_morningPeakTensor]

/-- The 3-component morning-peak traffic tensor admits an orthogonal CP decomposition of length
`3`, and therefore has exact orthogonal CP rank `3`. -/
theorem orthogonalRank_morningPeakTensor : Matrix.orthogonalRank morningPeakTensor = 3 := by
  have hge : 3 ≤ Matrix.orthogonalRank morningPeakTensor := by
    have hle := Matrix.cpRank_le_orthogonalRank morningPeakTensor
    rwa [cpRank_morningPeakTensor] at hle
  have horth : Matrix.IsOrthogonalCPDecomp morningPeakTensor 3 := by
    refine ⟨morningPeakWeights, morningPeakFactors, rfl, fun i j hij ↦ ?_⟩
    dsimp only
    rw [Matrix.frobeniusInner_smul_left, Matrix.frobeniusInner_smul_right,
      (Matrix.frobeniusInner_outerProd_eq_zero_iff (morningPeakFactors i)
        (morningPeakFactors j)).mpr ?_,
      mul_zero, mul_zero]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨1, by rw [dotProduct]; erw [Fin.sum_univ_two]; simp [morningPeakFactors]⟩
    · exact ⟨0, by rw [dotProduct]; erw [Fin.sum_univ_two]; simp [morningPeakFactors]⟩
    · exact ⟨1, by rw [dotProduct]; erw [Fin.sum_univ_two]; simp [morningPeakFactors]⟩
    · exact absurd rfl hij
    · exact ⟨0, by rw [dotProduct]; erw [Fin.sum_univ_two]; simp [morningPeakFactors]⟩
    · exact ⟨0, by rw [dotProduct]; erw [Fin.sum_univ_two]; simp [morningPeakFactors]⟩
    · exact ⟨0, by rw [dotProduct]; erw [Fin.sum_univ_two]; simp [morningPeakFactors]⟩
    · exact absurd rfl hij
  have hle : Matrix.orthogonalRank morningPeakTensor ≤ 3 :=
    Matrix.orthogonalRank_le_of_isOrthogonalCPDecomp horth
  omega

/-- Factor-guided rotation matrix assigning daily participation/rotation schedules to users
`i : Fin I` according to their latent component assignment `clusterOf i : Fin rCount`. -/
def factorGuidedRotation {I rCount D : ℕ} (clusterOf : Fin I → Fin rCount)
    (patterns : Fin rCount → Fin D → ℝ) : Matrix (Fin I) (Fin D) ℝ :=
  Matrix.of fun i d ↦ patterns (clusterOf i) d

/-- Definitional expansion of `factorGuidedRotation`. -/
theorem factorGuidedRotation_def {I rCount D : ℕ} (clusterOf : Fin I → Fin rCount)
    (patterns : Fin rCount → Fin D → ℝ) :
    factorGuidedRotation clusterOf patterns = Matrix.of fun i d ↦ patterns (clusterOf i) d := rfl

/-- Entrywise evaluation of `factorGuidedRotation`. -/
@[simp, grind =] theorem factorGuidedRotation_apply {I rCount D : ℕ}
    (clusterOf : Fin I → Fin rCount) (patterns : Fin rCount → Fin D → ℝ)
    (i : Fin I) (d : Fin D) :
    factorGuidedRotation clusterOf patterns i d = patterns (clusterOf i) d := rfl

/-- Factor-guided aggregated daily flow across `rCount` latent components on day `d`:
`∑ r, (R r d * xSO r + (1 - R r d) * xUE r)`. -/
def componentDayFlow {rCount D : ℕ} (R : Matrix (Fin rCount) (Fin D) ℝ)
    (xSO xUE : Fin rCount → ℝ) (d : Fin D) : ℝ :=
  ∑ r : Fin rCount, (R r d * xSO r + (1 - R r d) * xUE r)

/-- Definitional expansion of `componentDayFlow`. -/
theorem componentDayFlow_def {rCount D : ℕ} (R : Matrix (Fin rCount) (Fin D) ℝ)
    (xSO xUE : Fin rCount → ℝ) (d : Fin D) :
    componentDayFlow R xSO xUE d = ∑ r : Fin rCount, (R r d * xSO r + (1 - R r d) * xUE r) := rfl

/-- When all users share component-determined patterns via `factorGuidedRotation`, summing user
flows collapses to `componentDayFlow` over the latent components. -/
theorem componentDayFlow_factorGuidedRotation {I rCount D : ℕ} (clusterOf : Fin I → Fin rCount)
    (patterns : Fin rCount → Fin D → ℝ) (uSO uUE : Fin I → ℝ) (d : Fin D) :
    componentDayFlow (factorGuidedRotation clusterOf patterns) uSO uUE d =
      componentDayFlow (Matrix.of patterns)
        (fun r ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ clusterOf i = r), uSO i)
        (fun r ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ clusterOf i = r), uUE i) d := by
  simp only [componentDayFlow_def, factorGuidedRotation_apply, Matrix.of_apply,
    Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin I)) clusterOf
      (fun i ↦ patterns (clusterOf i) d * uSO i)]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2]
  · rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin I)) clusterOf
      (fun i ↦ (1 - patterns (clusterOf i) d) * uUE i)]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2]

/-- Difference representation of `componentDayFlow` relative to the uncoordinated UE baseline. -/
theorem componentDayFlow_eq_sub {rCount D : ℕ} (R : Matrix (Fin rCount) (Fin D) ℝ)
    (xSO xUE : Fin rCount → ℝ) (d : Fin D) :
    componentDayFlow R xSO xUE d =
      (∑ r : Fin rCount, xUE r) - ∑ r : Fin rCount, R r d * (xUE r - xSO r) := by
  rw [componentDayFlow_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Difference representation of `componentDayFlow` relative to the full SO baseline. -/
theorem componentDayFlow_eq_add {rCount D : ℕ} (R : Matrix (Fin rCount) (Fin D) ℝ)
    (xSO xUE : Fin rCount → ℝ) (d : Fin D) :
    componentDayFlow R xSO xUE d =
      (∑ r : Fin rCount, xSO r) + ∑ r : Fin rCount, (1 - R r d) * (xUE r - xSO r) := by
  rw [componentDayFlow_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- When every component follows UE (`R r d = 0`), `componentDayFlow` equals `∑ r, xUE r`. -/
theorem componentDayFlow_zero {rCount D : ℕ} (R : Matrix (Fin rCount) (Fin D) ℝ)
    (xSO xUE : Fin rCount → ℝ) (d : Fin D) (hR : ∀ r, R r d = 0) :
    componentDayFlow R xSO xUE d = ∑ r : Fin rCount, xUE r := by
  simp [componentDayFlow_eq_sub, hR]

/-- When every component follows SO (`R r d = 1`), `componentDayFlow` equals `∑ r, xSO r`. -/
theorem componentDayFlow_one {rCount D : ℕ} (R : Matrix (Fin rCount) (Fin D) ℝ)
    (xSO xUE : Fin rCount → ℝ) (d : Fin D) (hR : ∀ r, R r d = 1) :
    componentDayFlow R xSO xUE d = ∑ r : Fin rCount, xSO r := by
  simp [componentDayFlow_eq_add, hR]

/-- Convex-combination bounds for `componentDayFlow` on day `d`: whenever `R r d ∈ [0, 1]` and
`xSO r ≤ xUE r` for all `r`, `∑ r, xSO r ≤ componentDayFlow R xSO xUE d ≤ ∑ r, xUE r`. -/
theorem componentDayFlow_bounds {rCount D : ℕ} (R : Matrix (Fin rCount) (Fin D) ℝ)
    (xSO xUE : Fin rCount → ℝ) (d : Fin D)
    (hR : ∀ r : Fin rCount, R r d ∈ Set.Icc 0 1) (hx : ∀ r : Fin rCount, xSO r ≤ xUE r) :
    ∑ r : Fin rCount, xSO r ≤ componentDayFlow R xSO xUE d ∧
      componentDayFlow R xSO xUE d ≤ ∑ r : Fin rCount, xUE r := by
  constructor <;> refine Finset.sum_le_sum fun r _ ↦ ?_ <;>
    have hr := hR r <;> have hxr := hx r <;> nlinarith [hr.1, hr.2]

/-- Global convex-combination bounds across all days `d : Fin D` when `R r d ∈ [0, 1]`
everywhere. -/
theorem componentDayFlow_bounds_forall {rCount D : ℕ} (R : Matrix (Fin rCount) (Fin D) ℝ)
    (xSO xUE : Fin rCount → ℝ)
    (hR : ∀ (r : Fin rCount) (d : Fin D), R r d ∈ Set.Icc 0 1)
    (hx : ∀ r : Fin rCount, xSO r ≤ xUE r) (d : Fin D) :
    ∑ r : Fin rCount, xSO r ≤ componentDayFlow R xSO xUE d ∧
      componentDayFlow R xSO xUE d ≤ ∑ r : Fin rCount, xUE r :=
  componentDayFlow_bounds R xSO xUE d (fun r ↦ hR r d) hx

/-- Increasing component participation (`R₁ r d ≤ R₂ r d`) monotonically reduces daily flow or
cost whenever `xSO r ≤ xUE r`. -/
theorem componentDayFlow_anti {rCount D : ℕ} {R₁ R₂ : Matrix (Fin rCount) (Fin D) ℝ}
    {xSO xUE : Fin rCount → ℝ} {d : Fin D} (hR : ∀ r, R₁ r d ≤ R₂ r d)
    (hx : ∀ r, xSO r ≤ xUE r) :
    componentDayFlow R₂ xSO xUE d ≤ componentDayFlow R₁ xSO xUE d := by
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hr := hR r; have hxr := hx r; nlinarith

/-- Total horizon flow identity over `D` days, expressing `∑ d, componentDayFlow R xSO xUE d` in
terms of the per-component active day counts `∑ d, R r d`. -/
theorem sum_componentDayFlow_eq {rCount D : ℕ} (R : Matrix (Fin rCount) (Fin D) ℝ)
    (xSO xUE : Fin rCount → ℝ) :
    ∑ d : Fin D, componentDayFlow R xSO xUE d =
      ∑ r : Fin rCount,
        ((∑ d : Fin D, R r d) * xSO r + ((D : ℝ) - ∑ d : Fin D, R r d) * xUE r) := by
  simp only [componentDayFlow_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  congr 2; simp [Finset.sum_sub_distrib]

/-- Total horizon flow expressed as `D * ∑ r, xUE r` minus total participation savings. -/
theorem sum_componentDayFlow_eq_sub {rCount D : ℕ} (R : Matrix (Fin rCount) (Fin D) ℝ)
    (xSO xUE : Fin rCount → ℝ) :
    ∑ d : Fin D, componentDayFlow R xSO xUE d =
      (D : ℝ) * ∑ r : Fin rCount, xUE r -
        ∑ r : Fin rCount, (∑ d : Fin D, R r d) * (xUE r - xSO r) := by
  rw [sum_componentDayFlow_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Total horizon savings relative to the all-UE baseline over `D` days. -/
theorem horizonSavings_eq {rCount D : ℕ} (R : Matrix (Fin rCount) (Fin D) ℝ)
    (xSO xUE : Fin rCount → ℝ) :
    (D : ℝ) * ∑ r : Fin rCount, xUE r - ∑ d : Fin D, componentDayFlow R xSO xUE d =
      ∑ r : Fin rCount, (∑ d : Fin D, R r d) * (xUE r - xSO r) := by
  rw [sum_componentDayFlow_eq_sub]; ring

/-- Componentwise linear horizon cost identity for unit costs `c : Fin rCount → ℝ`. -/
theorem sum_mul_componentDayFlow_eq {rCount D : ℕ} (R : Matrix (Fin rCount) (Fin D) ℝ)
    (c xSO xUE : Fin rCount → ℝ) :
    ∑ d : Fin D, ∑ r : Fin rCount, c r * (R r d * xSO r + (1 - R r d) * xUE r) =
      (D : ℝ) * ∑ r : Fin rCount, c r * xUE r -
        ∑ r : Fin rCount, (∑ d : Fin D, R r d) * (c r * xUE r - c r * xSO r) := by
  have hrewrite :
      (∑ d : Fin D, ∑ r : Fin rCount, c r * (R r d * xSO r + (1 - R r d) * xUE r)) =
        ∑ d : Fin D, componentDayFlow R (fun r ↦ c r * xSO r) (fun r ↦ c r * xUE r) d :=
    Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hrewrite, sum_componentDayFlow_eq_sub]

/-- Four-week 20-day school drop-off rotation schedule: `1` on 0-indexed days `{0, 5, 10, 15}`
(corresponding to 1-indexed Mondays `{1, 6, 11, 16}` of the 4 five-day workweeks) and `0`
otherwise. -/
def fourWeekSchoolSchedule : Fin 20 → ℝ :=
  fun d ↦ if d.1 = 0 ∨ d.1 = 5 ∨ d.1 = 10 ∨ d.1 = 15 then 1 else 0

/-- Definitional expansion of `fourWeekSchoolSchedule`. -/
theorem fourWeekSchoolSchedule_def (d : Fin 20) :
    fourWeekSchoolSchedule d = if d.1 = 0 ∨ d.1 = 5 ∨ d.1 = 10 ∨ d.1 = 15 then 1 else 0 := rfl

/-- Equivalently, `fourWeekSchoolSchedule` activates whenever `d.1 % 5 = 0`. -/
theorem fourWeekSchoolSchedule_eq_mod (d : Fin 20) :
    fourWeekSchoolSchedule d = if d.1 % 5 = 0 then 1 else 0 := by
  fin_cases d <;> simp [fourWeekSchoolSchedule]

/-- Every entry of `fourWeekSchoolSchedule` lies in `[0, 1]`. -/
theorem fourWeekSchoolSchedule_mem_Icc (d : Fin 20) :
    fourWeekSchoolSchedule d ∈ Set.Icc 0 1 := by
  fin_cases d <;> norm_num [fourWeekSchoolSchedule]

/-- The 4-week 20-day school drop-off schedule has exactly `4` active SO days. -/
theorem sum_fourWeekSchoolSchedule : ∑ d : Fin 20, fourWeekSchoolSchedule d = 4 := by
  rw [Finset.sum_congr rfl fun d _ ↦ fourWeekSchoolSchedule_def d, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilter :
      (Finset.univ.filter fun d : Fin 20 ↦ d.1 = 0 ∨ d.1 = 5 ∨ d.1 = 10 ∨ d.1 = 15).card = 4 := by
    decide
  rw [hfilter]; norm_num

/-- Total 20-day horizon flow under `fourWeekSchoolSchedule` equals `4 * xSO + 16 * xUE`. -/
theorem fourWeekSchoolSchedule_horizon_eq (xSO xUE : ℝ) :
    ∑ d : Fin 20,
        componentDayFlow (Matrix.of fun (_ : Fin 1) ↦ fourWeekSchoolSchedule)
          (fun _ ↦ xSO) (fun _ ↦ xUE) d =
      4 * xSO + 16 * xUE := by
  rw [sum_componentDayFlow_eq]
  simp [sum_fourWeekSchoolSchedule]; norm_num

/-- Exact 20-day horizon savings under `fourWeekSchoolSchedule` relative to pure UE equals
`4 * (xUE - xSO)`. -/
theorem fourWeekSchoolSchedule_savings_eq (xSO xUE : ℝ) :
    20 * xUE -
        ∑ d : Fin 20,
          componentDayFlow (Matrix.of fun (_ : Fin 1) ↦ fourWeekSchoolSchedule)
            (fun _ ↦ xSO) (fun _ ↦ xUE) d =
      4 * (xUE - xSO) := by
  rw [fourWeekSchoolSchedule_horizon_eq]; ring

/-- Concrete 3-component 20-day rotation matrix where Component 2 (0-indexed `1`, school drop-offs)
follows `fourWeekSchoolSchedule` while components `0` and `2` follow arbitrary schedules
`p₀, p₂`. -/
def morningPeakFourWeekMatrix (p₀ p₂ : Fin 20 → ℝ) : Matrix (Fin 3) (Fin 20) ℝ :=
  Matrix.of fun r d ↦ match r with
    | ⟨0, _⟩ => p₀ d
    | ⟨1, _⟩ => fourWeekSchoolSchedule d
    | ⟨2, _⟩ => p₂ d

/-- Total 20-day savings of `morningPeakFourWeekMatrix` decomposes into the component-wise savings
with exact contribution `4 * (xUE 1 - xSO 1)` from the school drop-off schedule. -/
theorem morningPeakFourWeekMatrix_savings_eq (p₀ p₂ : Fin 20 → ℝ) (xSO xUE : Fin 3 → ℝ) :
    20 * ∑ r : Fin 3, xUE r -
        ∑ d : Fin 20, componentDayFlow (morningPeakFourWeekMatrix p₀ p₂) xSO xUE d =
      (∑ d : Fin 20, p₀ d) * (xUE 0 - xSO 0) +
        4 * (xUE 1 - xSO 1) +
        (∑ d : Fin 20, p₂ d) * (xUE 2 - xSO 2) := by
  have h := horizonSavings_eq (morningPeakFourWeekMatrix p₀ p₂) xSO xUE
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
  have h0 : (∑ d : Fin 20, morningPeakFourWeekMatrix p₀ p₂ 0 d) = ∑ d : Fin 20, p₀ d := rfl
  have h1 : (∑ d : Fin 20, morningPeakFourWeekMatrix p₀ p₂ 1 d) = 4 := sum_fourWeekSchoolSchedule
  have h2 : (∑ d : Fin 20, morningPeakFourWeekMatrix p₀ p₂ 2 d) = ∑ d : Fin 20, p₂ d := rfl
  rw [h0, h1, h2] at h
  rwa [Fin.sum_univ_three]

end MorningPeakAndRotation

/-! ### 4. Tucker decomposition and mode-n product bridge -/

section TuckerDecomposition

/-- Synthesizes a `d`-mode real tensor from a core tensor `core` of shape `r : Fin d → ℕ` and
mode factor matrices `factors k : Matrix (Fin (n k)) (Fin (r k)) ℝ` via
`Matrix.TuckerDecomp.eval`. -/
def tuckerSynthesis {d : ℕ} {n r : Fin d → ℕ} (core : ((k : Fin d) → Fin (r k)) → ℝ)
    (factors : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ) :
    ((k : Fin d) → Fin (n k)) → ℝ :=
  Matrix.TuckerDecomp.eval ⟨core, factors⟩

/-- Definitional expansion of `tuckerSynthesis`. -/
theorem tuckerSynthesis_def {d : ℕ} {n r : Fin d → ℕ}
    (core : ((k : Fin d) → Fin (r k)) → ℝ)
    (factors : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ) :
    tuckerSynthesis core factors = Matrix.TuckerDecomp.eval ⟨core, factors⟩ := rfl

/-- Coordinate evaluation of `tuckerSynthesis` at multi-index `i`. -/
@[simp, grind =] theorem tuckerSynthesis_apply {d : ℕ} {n r : Fin d → ℕ}
    (core : ((k : Fin d) → Fin (r k)) → ℝ)
    (factors : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (i : (k : Fin d) → Fin (n k)) :
    tuckerSynthesis core factors i =
      ∑ idx : (k : Fin d) → Fin (r k),
        (∏ k : Fin d, factors k (i k) (idx k)) * core idx :=
  Matrix.TuckerDecomp.eval_apply ⟨core, factors⟩ i

/-- Bundled `Matrix.TuckerDecomp.eval` coincides with `tuckerSynthesis`. -/
theorem tuckerDecomp_eval_eq_tuckerSynthesis {d : ℕ} {n r : Fin d → ℕ}
    (T : Matrix.TuckerDecomp d n r ℝ) :
    T.eval = tuckerSynthesis T.core T.factors := rfl

/-- Tucker synthesis equals the sequential mode-`n` tensor-matrix product `Matrix.seqModeProd`
across all `d` modes. -/
theorem tuckerSynthesis_eq_seqModeProd {d : ℕ} {n r : Fin d → ℕ}
    (core : ((k : Fin d) → Fin (r k)) → ℝ)
    (factors : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ) :
    tuckerSynthesis core factors =
      Matrix.castDimTensor (Matrix.seqModeProdDim_self r n)
        (Matrix.seqModeProd factors core d le_rfl) :=
  Matrix.TuckerDecomp.eval_eq_seqModeProd ⟨core, factors⟩

/-- When all Tucker factor matrices have orthonormal columns, `tuckerSynthesis` preserves the
Frobenius norm of the core tensor. -/
theorem frobeniusNorm_tuckerSynthesis_of_isOrthonormalCols {d : ℕ} {n r : Fin d → ℕ}
    (core : ((k : Fin d) → Fin (r k)) → ℝ)
    (factors : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (hU : ∀ k : Fin d, (factors k).IsOrthonormalCols) :
    Matrix.frobeniusNorm (tuckerSynthesis core factors) = Matrix.frobeniusNorm core :=
  Matrix.TuckerDecomp.frobeniusNorm_eval_eq_frobeniusNorm_core (T := ⟨core, factors⟩) hU

/-- Orthogonal Tucker projection Pythagorean identity: when `factors k` all have orthonormal
columns and `core = Matrix.multilinearContract (fun k ↦ (factors k)ᵀ) X`, the squared Frobenius
norm splits orthogonally as `‖X‖_F^2 = ‖core‖_F^2 + ‖X - tuckerSynthesis core factors‖_F^2`. -/
theorem sq_frobeniusNorm_sub_tuckerSynthesis_proj {d : ℕ} {n r : Fin d → ℕ}
    (X : ((k : Fin d) → Fin (n k)) → ℝ)
    (factors : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (hU : ∀ k : Fin d, (factors k).IsOrthonormalCols) :
    let core := Matrix.multilinearContract (fun k ↦ (factors k)ᵀ) X
    Matrix.frobeniusNorm X ^ 2 =
      Matrix.frobeniusNorm core ^ 2 +
        Matrix.frobeniusNorm (X - tuckerSynthesis core factors) ^ 2 := by
  intro core
  have hnorm : Matrix.frobeniusNorm (tuckerSynthesis core factors) = Matrix.frobeniusNorm core :=
    frobeniusNorm_tuckerSynthesis_of_isOrthonormalCols core factors hU
  have hinner : Matrix.frobeniusInner (tuckerSynthesis core factors) X =
      Matrix.frobeniusNorm core ^ 2 := by
    rw [tuckerSynthesis_def, Matrix.TuckerDecomp.eval_def,
      Matrix.frobeniusInner_multilinearContract_left, ← Matrix.sq_frobeniusNorm]
  have horth : Matrix.frobeniusInner (tuckerSynthesis core factors)
      (X - tuckerSynthesis core factors) = 0 := by
    rw [Matrix.frobeniusInner_sub_right, hinner, ← Matrix.sq_frobeniusNorm, hnorm, sub_self]
  have hsplit : X = tuckerSynthesis core factors + (X - tuckerSynthesis core factors) :=
    (add_sub_cancel _ _).symm
  calc Matrix.frobeniusNorm X ^ 2
      = Matrix.frobeniusInner
          (tuckerSynthesis core factors + (X - tuckerSynthesis core factors))
          (tuckerSynthesis core factors + (X - tuckerSynthesis core factors)) := by
        rw [← hsplit, Matrix.sq_frobeniusNorm]
    _ = Matrix.frobeniusNorm (tuckerSynthesis core factors) ^ 2 +
          2 * Matrix.frobeniusInner (tuckerSynthesis core factors)
            (X - tuckerSynthesis core factors) +
          Matrix.frobeniusNorm (X - tuckerSynthesis core factors) ^ 2 := by
        rw [Matrix.frobeniusInner_add_left, Matrix.frobeniusInner_add_right,
          Matrix.frobeniusInner_add_right,
          Matrix.frobeniusInner_comm (X - tuckerSynthesis core factors)
            (tuckerSynthesis core factors),
          ← Matrix.sq_frobeniusNorm, ← Matrix.sq_frobeniusNorm]
        ring
    _ = Matrix.frobeniusNorm core ^ 2 +
          Matrix.frobeniusNorm (X - tuckerSynthesis core factors) ^ 2 := by
        rw [horth, hnorm]; ring

/-- Every `R`-component CP synthesis admits an orthogonal Tucker decomposition with mode ranks
`min (n k) R`, upper-trapezoidal core sparsity, and the same Frobenius norm as its core. -/
theorem exists_orthogonalTucker_of_cpSynthesis {d R : ℕ} {n : Fin d → ℕ} (lam : Fin R → ℝ)
    (factors : Fin R → (k : Fin d) → Fin (n k) → ℝ) :
    ∃ T : Matrix.TuckerDecomp d n (fun k ↦ min (n k) R) ℝ,
      T.IsOrthogonal ∧
      T.eval = cpSynthesis lam factors ∧
      Matrix.frobeniusNorm (cpSynthesis lam factors) = Matrix.frobeniusNorm T.core ∧
      ∀ idx, T.core idx ≠ 0 → ∃ r : Fin R, lam r ≠ 0 ∧ ∀ k : Fin d, (idx k : ℕ) ≤ r.1 := by
  obtain ⟨T, horth, heval, hsparse⟩ :=
    Matrix.exists_orthogonalTucker_of_sum_outerProd lam factors
  rw [← cpSynthesis_def] at heval
  refine ⟨T, horth, heval, ?_, hsparse⟩
  rw [← heval]
  exact T.frobeniusNorm_eval_eq_frobeniusNorm_core horth

/-- Every `R`-component CP synthesis admits an orthogonal Tucker decomposition whose mode-`k`
core dimension equals the exact column rank `(Matrix.stackedModeMatrix factors k).rank`. -/
theorem exists_rankOrthogonalTucker_of_cpSynthesis {d R : ℕ} {n : Fin d → ℕ} (lam : Fin R → ℝ)
    (factors : Fin R → (k : Fin d) → Fin (n k) → ℝ) :
    ∃ T : Matrix.TuckerDecomp d n (fun k ↦ (Matrix.stackedModeMatrix factors k).rank) ℝ,
      T.IsOrthogonal ∧
      T.eval = cpSynthesis lam factors ∧
      Matrix.frobeniusNorm (cpSynthesis lam factors) = Matrix.frobeniusNorm T.core := by
  obtain ⟨T, horth, heval⟩ := Matrix.exists_rankOrthogonalTucker_of_sum_outerProd lam factors
  rw [← cpSynthesis_def] at heval
  refine ⟨T, horth, heval, ?_⟩
  rw [← heval]
  exact T.frobeniusNorm_eval_eq_frobeniusNorm_core horth

/-- Specialization of CP-to-orthogonal-Tucker conversion to 8-mode `TrafficTensor`s. -/
theorem exists_orthogonalTucker_trafficTensor {R : ℕ} {dims : Fin 8 → ℕ} (lam : Fin R → ℝ)
    (factors : Fin R → (k : Fin 8) → Fin (dims k) → ℝ) :
    ∃ T : Matrix.TuckerDecomp 8 dims (fun k ↦ min (dims k) R) ℝ,
      T.IsOrthogonal ∧
      tuckerSynthesis T.core T.factors = cpSynthesis lam factors ∧
      Matrix.frobeniusNorm (cpSynthesis lam factors) = Matrix.frobeniusNorm T.core := by
  obtain ⟨T, horth, heval, hnorm, -⟩ := exists_orthogonalTucker_of_cpSynthesis lam factors
  exact ⟨T, horth, heval, hnorm⟩

/-- Rectangular `3 × 2` mode-0 factor matrix with orthonormal columns for the 3-mode
transportation Tucker witness. -/
noncomputable def trafficTuckerMode0 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 3 / 5
    else if i.1 = 1 ∧ j.1 = 0 then 4 / 5
    else if i.1 = 2 ∧ j.1 = 1 then 1
    else 0

/-- `trafficTuckerMode0` has orthonormal columns (`Qᵀ * Q = 1`). -/
theorem isOrthonormalCols_trafficTuckerMode0 : trafficTuckerMode0.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply, trafficTuckerMode0, Matrix.of_apply]
  (fin_cases i <;> fin_cases j <;> simp); norm_num

/-- `2 × 2 × 2` core tensor capturing higher-order interactions across user class, vehicle type,
and time-of-day modes, with squared Frobenius norm `4^2 + 2^2 + 2^2 + 1^2 = 25`. -/
def trafficTuckerCore (idx : (k : Fin 3) → Fin (![2, 2, 2] k)) : ℝ :=
  if (idx 0 : ℕ) = 0 ∧ (idx 1 : ℕ) = 0 ∧ (idx 2 : ℕ) = 0 then 4
  else if (idx 0 : ℕ) = 0 ∧ (idx 1 : ℕ) = 1 ∧ (idx 2 : ℕ) = 1 then 2
  else if (idx 0 : ℕ) = 1 ∧ (idx 1 : ℕ) = 0 ∧ (idx 2 : ℕ) = 1 then 2
  else if (idx 0 : ℕ) = 1 ∧ (idx 1 : ℕ) = 1 ∧ (idx 2 : ℕ) = 0 then 1
  else 0

/-- Concrete non-vacuous `3 × 2 × 2` orthogonal Tucker decomposition modeling a 3-mode
transportation tensor with `2 × 2 × 2` interaction core. -/
noncomputable def trafficTuckerWitness : Matrix.TuckerDecomp 3 ![3, 2, 2] ![2, 2, 2] ℝ where
  core := trafficTuckerCore
  factors k := match k with
    | ⟨0, _⟩ => trafficTuckerMode0
    | ⟨1, _⟩ => Matrix.givensFinTwo
    | ⟨2, _⟩ => Matrix.givensFinTwo

/-- `trafficTuckerWitness` satisfies `Matrix.TuckerDecomp.IsOrthogonal`. -/
theorem trafficTuckerWitness_isOrthogonal : trafficTuckerWitness.IsOrthogonal := by
  intro k
  fin_cases k
  · exact isOrthonormalCols_trafficTuckerMode0
  · exact Matrix.isOrthonormalCols_givensFinTwo
  · exact Matrix.isOrthonormalCols_givensFinTwo

private def finTwoCubeEquiv :
    (Fin 2 × Fin 2 × Fin 2) ≃ ((k : Fin 3) → Fin (![2, 2, 2] k)) where
  toFun p := Fin.cons p.1 (Fin.cons p.2.1 (Fin.cons p.2.2 finZeroElim))
  invFun idx := (idx 0, idx 1, idx 2)
  left_inv _ := rfl
  right_inv _ := funext fun k ↦ match k with | 0 | 1 | 2 => rfl

@[simp] private lemma finTwoCubeEquiv_zero (a b c : Fin 2) :
    finTwoCubeEquiv (a, b, c) 0 = a := rfl

@[simp] private lemma finTwoCubeEquiv_one (a b c : Fin 2) :
    finTwoCubeEquiv (a, b, c) 1 = b := rfl

@[simp] private lemma finTwoCubeEquiv_two (a b c : Fin 2) :
    finTwoCubeEquiv (a, b, c) 2 = c := rfl

/-- Exact Frobenius norm `‖trafficTuckerCore‖_F = 5`. -/
theorem frobeniusNorm_trafficTuckerCore : Matrix.frobeniusNorm trafficTuckerCore = 5 := by
  have hinner : Matrix.frobeniusInner trafficTuckerCore trafficTuckerCore = 25 := by
    rw [Matrix.frobeniusInner_def, ← Fintype.sum_equiv finTwoCubeEquiv
      (fun p ↦ trafficTuckerCore (finTwoCubeEquiv p) * trafficTuckerCore (finTwoCubeEquiv p))
      (fun idx ↦ trafficTuckerCore idx * trafficTuckerCore idx) (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, trafficTuckerCore,
      finTwoCubeEquiv_zero, finTwoCubeEquiv_one, finTwoCubeEquiv_two]
    norm_num
  rw [Matrix.frobeniusNorm_def, hinner, show (25 : ℝ) = 5 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- `trafficTuckerWitness.eval` has exact Frobenius norm `5`, matching its core tensor. -/
theorem frobeniusNorm_trafficTuckerWitness_eval :
    Matrix.frobeniusNorm trafficTuckerWitness.eval = 5 := by
  rw [trafficTuckerWitness.frobeniusNorm_eval_eq_frobeniusNorm_core
    trafficTuckerWitness_isOrthogonal]
  exact frobeniusNorm_trafficTuckerCore

/-- `trafficTuckerWitness` evaluates to a nonzero `3 × 2 × 2` transportation tensor. -/
theorem trafficTuckerWitness_eval_ne_zero : trafficTuckerWitness.eval ≠ 0 := by
  intro hzero
  have h := frobeniusNorm_trafficTuckerWitness_eval
  rw [hzero, Matrix.frobeniusNorm_zero] at h
  norm_num at h

/-- `trafficTuckerWitness.eval` coincides with sequential mode-`n` tensor-matrix contraction
`Matrix.seqModeProd`. -/
theorem trafficTuckerWitness_eval_eq_seqModeProd :
    trafficTuckerWitness.eval =
      Matrix.castDimTensor (Matrix.seqModeProdDim_self ![2, 2, 2] ![3, 2, 2])
        (Matrix.seqModeProd trafficTuckerWitness.factors trafficTuckerWitness.core 3 le_rfl) :=
  trafficTuckerWitness.eval_eq_seqModeProd

end TuckerDecomposition

end Papers.arxiv_2507_02961
