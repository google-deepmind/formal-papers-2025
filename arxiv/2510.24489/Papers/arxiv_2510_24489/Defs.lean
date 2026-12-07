module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqian Qin, Yuchao Tang, Jigen Peng,
   "Nonlinear forward-backward-half forward splitting with momentum for monotone inclusions",
   arXiv:2510.24489 (arXiv:2510.24489v2), https://arxiv.org/abs/2510.24489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Metric Operators, Cocoercivity, Warped Resolvents, and Deterministic Setup

Formalizes the foundational operator-theoretic definitions, preliminary lemmas, and deterministic
algorithmic setup of Qin, Tang, and Peng (`arXiv:2510.24489v2`, Sections 1, 2, and 3.0):

- Metric operators `S ∈ 𝒫(ℋ)` (`IsStronglyPositiveSelfAdjoint`, `metricOperatorSet`), inverse
  metric operator `S⁻¹ ∈ 𝒫(ℋ)` (`metricInv`), `S`-inner product (`metricInner`), norm equivalence,
  generalized Cauchy–Schwarz inequality (eq. (5)), and three-point `S`-norm identity (eq. (6)).
- Parallel-sum primal-dual equivalence (Section 1, eqs. (2)–(3)).
- Definitions 2.1–2.3: maximal monotonicity characterization, `L`-Lipschitz continuity and
  `β⁻¹`-cocoercivity with respect to `S`, strong monotonicity with respect to `S`, and proximity
  operator characterization on `VariationalAnalysis.proximalOp`.
- Lemma 2.1, Lemma 2.2, and Opial's Lemma 2.3.
- Assumption 3.1, Proposition 3.1 (warped kernel Lipschitzness, strong
  monotonicity, maximal monotonicity, and global single-valuedness of `(M_k + A)⁻¹`), maximal
  monotonicity of `A + B + C`, and Algorithm 3.1.
-/

public section

namespace Papers.arxiv_2510_24489

open Bornology Filter Set Topology MonotoneOperator VariationalAnalysis
open scoped InnerProductSpace NNReal

/-! ### Metric Operators `𝒫(ℋ)`, Inverse `S⁻¹`, and Weighted Inner-Product Identities -/

section MetricSpacePreliminaries

/-- The class `𝒫(ℋ)` of bounded linear, self-adjoint, strongly positive operators on `H`
(Section 2, eq. (4) & L249). -/
def IsStronglyPositiveSelfAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H) : Prop :=
  S.toLinearMap.IsSymmetric ∧ ∃ m : ℝ, 0 < m ∧ ∀ x : H, m * ‖x‖ ^ 2 ≤ ⟪S x, x⟫_ℝ

/-- Set `𝒫(ℋ)` of bounded linear, self-adjoint, strongly positive operators on `H`
(Section 2, L249). -/
def metricOperatorSet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Set (H →L[ℝ] H) :=
  {S | IsStronglyPositiveSelfAdjoint S}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Definitional unfolding of `IsStronglyPositiveSelfAdjoint`. -/
theorem isStronglyPositiveSelfAdjoint_def (S : H →L[ℝ] H) :
    IsStronglyPositiveSelfAdjoint S ↔
      S.toLinearMap.IsSymmetric ∧ ∃ m : ℝ, 0 < m ∧ ∀ x : H, m * ‖x‖ ^ 2 ≤ ⟪S x, x⟫_ℝ := by
  rfl

/-- Unfolding equivalence of `IsStronglyPositiveSelfAdjoint`. -/
theorem isStronglyPositiveSelfAdjoint_iff {S : H →L[ℝ] H} :
    IsStronglyPositiveSelfAdjoint S ↔
      S.toLinearMap.IsSymmetric ∧ ∃ m : ℝ, 0 < m ∧ ∀ x : H, m * ‖x‖ ^ 2 ≤ ⟪S x, x⟫_ℝ := by
  rfl

/-- Definitional unfolding of `metricOperatorSet`. -/
theorem metricOperatorSet_def :
    metricOperatorSet H = {S | IsStronglyPositiveSelfAdjoint S} := by
  rfl

/-- Membership in `metricOperatorSet H` (`S ∈ 𝒫(ℋ)`). -/
@[simp] theorem mem_metricOperatorSet_iff {S : H →L[ℝ] H} :
    S ∈ metricOperatorSet H ↔ IsStronglyPositiveSelfAdjoint S := by
  rfl

/-- Every `IsMetricOperator` belongs to `𝒫(ℋ)`. -/
theorem IsStronglyPositiveSelfAdjoint.of_isMetricOperator {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) : IsStronglyPositiveSelfAdjoint S :=
  ⟨hS.isSymmetric, lMin, hS.pos_lower, fun x ↦ by simpa [real_inner_comm] using hS.lower_le x⟩

/-- Every `S ∈ 𝒫(ℋ)` is an `IsMetricOperator` with explicit spectral bounds `(m, max m ‖S‖)`. -/
theorem IsStronglyPositiveSelfAdjoint.exists_isMetricOperator {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) :
    ∃ lMin lMax : ℝ, 0 < lMin ∧ lMin ≤ lMax ∧ IsMetricOperator S lMin lMax := by
  rcases hS with ⟨hsym, m, hm, hlow⟩
  refine ⟨m, max m ‖S‖, hm, le_max_left m ‖S‖, ⟨hsym, hm, ?_, ?_⟩⟩
  · intro x
    simpa [real_inner_comm] using hlow x
  · intro x
    calc
      ⟪x, S x⟫_ℝ ≤ ‖x‖ * ‖S x‖ := real_inner_le_norm x (S x)
      _ ≤ ‖x‖ * (‖S‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (S.le_opNorm x) (norm_nonneg x)
      _ = ‖S‖ * ‖x‖ ^ 2 := by ring
      _ ≤ max m ‖S‖ * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right m ‖S‖) (sq_nonneg ‖x‖)

/-- Equivalence between `IsStronglyPositiveSelfAdjoint` and existence of `IsMetricOperator`
bounds. -/
theorem isStronglyPositiveSelfAdjoint_iff_exists_isMetricOperator {S : H →L[ℝ] H} :
    IsStronglyPositiveSelfAdjoint S ↔ ∃ lMin lMax : ℝ, IsMetricOperator S lMin lMax :=
  ⟨fun h ↦ let ⟨lMin, lMax, _, _, hM⟩ := h.exists_isMetricOperator; ⟨lMin, lMax, hM⟩,
   fun ⟨_, _, hM⟩ ↦ IsStronglyPositiveSelfAdjoint.of_isMetricOperator hM⟩

/-- The identity operator belongs to `𝒫(ℋ)`. -/
theorem isStronglyPositiveSelfAdjoint_id :
    IsStronglyPositiveSelfAdjoint (ContinuousLinearMap.id ℝ H) :=
  IsStronglyPositiveSelfAdjoint.of_isMetricOperator isMetricOperator_id

/-- Symmetry of `S ∈ 𝒫(ℋ)` inside the real inner product. -/
theorem IsStronglyPositiveSelfAdjoint.inner_symm {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) (x y : H) : ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ :=
  hS.1 x y

/-- Nonnegativity of `⟪x, S x⟫_ℝ` for `S ∈ 𝒫(ℋ)`. -/
theorem IsStronglyPositiveSelfAdjoint.inner_nonneg {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) (x : H) : 0 ≤ ⟪x, S x⟫_ℝ := by
  obtain ⟨lMin, lMax, _, _, hM⟩ := hS.exists_isMetricOperator
  exact hM.inner_nonneg x

/-- The `S`-induced inner product `⟨x, y⟩_S := ⟨S x, y⟩` (Section 2, L250). -/
def metricInner (S : H →L[ℝ] H) (x y : H) : ℝ := ⟪S x, y⟫_ℝ

/-- Definitional unfolding of `metricInner`. -/
theorem metricInner_def (S : H →L[ℝ] H) (x y : H) : metricInner S x y = ⟪S x, y⟫_ℝ := by rfl

/-- Evaluation of `metricInner`. -/
@[simp] theorem metricInner_apply (S : H →L[ℝ] H) (x y : H) :
    metricInner S x y = ⟪S x, y⟫_ℝ := by rfl

/-- Symmetry of `⟨·, ·⟩_S` for `S ∈ 𝒫(ℋ)`. -/
theorem IsStronglyPositiveSelfAdjoint.metricInner_comm {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) (x y : H) :
    metricInner S x y = metricInner S y x := by
  rw [metricInner_def, metricInner_def, hS.inner_symm, real_inner_comm]

/-- Squared `S`-norm equals `⟨x, S x⟩` for `S ∈ 𝒫(ℋ)`. -/
theorem IsStronglyPositiveSelfAdjoint.metricNorm_sq {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) (x : H) :
    metricNorm S x ^ 2 = ⟪x, S x⟫_ℝ := by
  obtain ⟨lMin, lMax, _, _, hM⟩ := hS.exists_isMetricOperator
  exact MonotoneOperator.metricNorm_sq hM x

/-- Expansion of `‖a - b‖_S^2` for `S ∈ 𝒫(ℋ)`. -/
theorem IsStronglyPositiveSelfAdjoint.metricNorm_sub_sq {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) (a b : H) :
    metricNorm S (a - b) ^ 2 = metricNorm S a ^ 2 - 2 * ⟪a, S b⟫_ℝ + metricNorm S b ^ 2 := by
  obtain ⟨lMin, lMax, _, _, hM⟩ := hS.exists_isMetricOperator
  exact MonotoneOperator.metricNorm_sub_sq hM a b

/-- Expansion of `‖a + b‖_S^2` for `S ∈ 𝒫(ℋ)`. -/
theorem IsStronglyPositiveSelfAdjoint.metricNorm_add_sq {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) (a b : H) :
    metricNorm S (a + b) ^ 2 = metricNorm S a ^ 2 + 2 * ⟪a, S b⟫_ℝ + metricNorm S b ^ 2 := by
  obtain ⟨lMin, lMax, _, _, hM⟩ := hS.exists_isMetricOperator
  exact MonotoneOperator.metricNorm_add_sq hM a b

/-- Triangle inequality for `metricNorm S` when `S ∈ 𝒫(ℋ)`. -/
theorem IsStronglyPositiveSelfAdjoint.metricNorm_add_le {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) (x y : H) :
    metricNorm S (x + y) ≤ metricNorm S x + metricNorm S y := by
  obtain ⟨lMin, lMax, _, _, hM⟩ := hS.exists_isMetricOperator
  exact MonotoneOperator.metricNorm_add_le hM x y

/-- Symmetry `‖x - y‖_S = ‖y - x‖_S`. -/
theorem metricNorm_sub_comm (S : H →L[ℝ] H) (x y : H) :
    metricNorm S (x - y) = metricNorm S (y - x) := by
  rw [← neg_sub y x, metricNorm_neg]

/-- Zero characterization of `metricNorm S` for `S ∈ 𝒫(ℋ)`. -/
theorem IsStronglyPositiveSelfAdjoint.metricNorm_eq_zero_iff {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {x : H} :
    metricNorm S x = 0 ↔ x = 0 := by
  obtain ⟨lMin, lMax, _, _, hM⟩ := hS.exists_isMetricOperator
  exact MonotoneOperator.metricNorm_eq_zero_iff hM

/-- Standard norm equals `metricNorm (id)`. -/
@[simp] theorem metricNorm_id (x : H) :
    metricNorm (ContinuousLinearMap.id ℝ H) x = ‖x‖ := by
  rw [metricNorm_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg x)]

/-- Equivalence of `‖·‖_S` and `‖·‖` on `H` (Section 2, L250): there exist `C₁, C₂ > 0` such that
`C₂ * ‖x‖ ≤ ‖x‖_S ≤ C₁ * ‖x‖` for all `x ∈ H`. -/
theorem IsStronglyPositiveSelfAdjoint.norm_equiv {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ x : H, C₂ * ‖x‖ ≤ metricNorm S x ∧ metricNorm S x ≤ C₁ * ‖x‖ := by
  obtain ⟨lMin, lMax, hlMin, hlLe, hM⟩ := hS.exists_isMetricOperator
  have hlMax : 0 < lMax := hlMin.trans_le hlLe
  refine ⟨Real.sqrt lMax, Real.sqrt lMin, Real.sqrt_pos.mpr hlMax, Real.sqrt_pos.mpr hlMin,
    fun x ↦ ⟨MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM x,
      MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM x⟩⟩

/-- Three-point polarization identity for `‖·‖_S` (Section 2, eq. (6), L258):
`2 ⟨x - y, y - z⟩_S = ‖x - z‖_S^2 - ‖x - y‖_S^2 - ‖y - z‖_S^2`. -/
theorem IsStronglyPositiveSelfAdjoint.two_mul_metricInner_sub {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) (x y z : H) :
    2 * metricInner S (x - y) (y - z) =
      metricNorm S (x - z) ^ 2 - metricNorm S (x - y) ^ 2 - metricNorm S (y - z) ^ 2 := by
  have hxz : x - z = (x - y) + (y - z) := (sub_add_sub_cancel x y z).symm
  rw [hxz, hS.metricNorm_add_sq (x - y) (y - z), metricInner_def, hS.inner_symm]
  ring

/-- Convexity of the squared `S`-norm:
`‖λ u + (1 - λ) v‖_S^2 ≤ λ ‖u‖_S^2 + (1 - λ) ‖v‖_S^2` for `λ ∈ [0, 1]`. -/
theorem IsStronglyPositiveSelfAdjoint.metricNorm_combo_sq_le {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (u v : H) :
    metricNorm S (lam • u + (1 - lam) • v) ^ 2 ≤
      lam * metricNorm S u ^ 2 + (1 - lam) * metricNorm S v ^ 2 := by
  have h10 : 0 ≤ 1 - lam := sub_nonneg.mpr h1
  have hid : metricNorm S (lam • u + (1 - lam) • v) ^ 2 =
      lam * metricNorm S u ^ 2 + (1 - lam) * metricNorm S v ^ 2 -
        lam * (1 - lam) * metricNorm S (u - v) ^ 2 := by
    rw [hS.metricNorm_add_sq, metricNorm_smul, metricNorm_smul, abs_of_nonneg h0,
      abs_of_nonneg h10, hS.metricNorm_sub_sq]
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hid]
  have hnn : 0 ≤ lam * (1 - lam) * metricNorm S (u - v) ^ 2 :=
    mul_nonneg (mul_nonneg h0 h10) (sq_nonneg _)
  linarith

/-- Continuous linear equivalence induced by `S ∈ 𝒫(ℋ)` on a complete real Hilbert space. -/
noncomputable def IsStronglyPositiveSelfAdjoint.toContinuousLinearEquiv [CompleteSpace H]
    {S : H →L[ℝ] H} (hS : IsStronglyPositiveSelfAdjoint S) : H ≃L[ℝ] H :=
  (Classical.choose_spec (Classical.choose_spec
    hS.exists_isMetricOperator)).2.2.toContinuousLinearEquiv

/-- Forward evaluation of `IsStronglyPositiveSelfAdjoint.toContinuousLinearEquiv`. -/
@[simp] theorem IsStronglyPositiveSelfAdjoint.toContinuousLinearEquiv_apply [CompleteSpace H]
    {S : H →L[ℝ] H} (hS : IsStronglyPositiveSelfAdjoint S) (x : H) :
    hS.toContinuousLinearEquiv x = S x := by
  unfold IsStronglyPositiveSelfAdjoint.toContinuousLinearEquiv
  exact IsMetricOperator.toContinuousLinearEquiv_apply _ x

/-- The inverse metric operator `S⁻¹ : H →L[ℝ] H` of `S ∈ 𝒫(ℋ)` on a complete real Hilbert space
(totalized to `0` outside `𝒫(ℋ)`). -/
noncomputable def metricInv [CompleteSpace H] (S : H →L[ℝ] H) : H →L[ℝ] H := by
  classical
  exact if hS : IsStronglyPositiveSelfAdjoint S then
    hS.toContinuousLinearEquiv.symm.toContinuousLinearMap
  else 0

/-- Definitional characterization of `metricInv` on `S ∈ 𝒫(ℋ)`. -/
theorem metricInv_eq_symm [CompleteSpace H] {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) :
    metricInv S = hS.toContinuousLinearEquiv.symm.toContinuousLinearMap := by
  unfold metricInv
  exact dite_eq_left_of_eq_true (eq_true hS)

/-- Left-inverse identity `S⁻¹ (S x) = x` for `S ∈ 𝒫(ℋ)`. -/
@[simp] theorem metricInv_apply_self [CompleteSpace H] {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) (x : H) :
    metricInv S (S x) = x := by
  rw [metricInv_eq_symm hS]
  exact hS.toContinuousLinearEquiv.symm_apply_apply x

/-- Right-inverse identity `S (S⁻¹ x) = x` for `S ∈ 𝒫(ℋ)`. -/
@[simp] theorem apply_metricInv_self [CompleteSpace H] {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) (x : H) :
    S (metricInv S x) = x := by
  rw [metricInv_eq_symm hS]
  exact hS.toContinuousLinearEquiv.apply_symm_apply x

/-- The inverse of the identity operator in `𝒫(ℋ)` is the identity operator. -/
@[simp] theorem metricInv_id [CompleteSpace H] :
    metricInv (ContinuousLinearMap.id ℝ H) = ContinuousLinearMap.id ℝ H := by
  ext x
  exact metricInv_apply_self isStronglyPositiveSelfAdjoint_id x

/-- For any `S ∈ 𝒫(ℋ)` on a complete Hilbert space, `S⁻¹ ∈ 𝒫(ℋ)` (Section 2, L249). -/
theorem IsStronglyPositiveSelfAdjoint.metricInv [CompleteSpace H] {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) :
    IsStronglyPositiveSelfAdjoint (Papers.arxiv_2510_24489.metricInv S) := by
  obtain ⟨m, hm, hlow⟩ := hS.2
  refine ⟨?_, m / max 1 ‖S‖ ^ 2, div_pos hm (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one
    (le_max_left 1 ‖S‖))), ?_⟩
  · intro x y
    calc
      ⟪Papers.arxiv_2510_24489.metricInv S x, y⟫_ℝ
          = ⟪Papers.arxiv_2510_24489.metricInv S x,
              S (Papers.arxiv_2510_24489.metricInv S y)⟫_ℝ := by
            rw [apply_metricInv_self hS]
      _ = ⟪S (Papers.arxiv_2510_24489.metricInv S x),
            Papers.arxiv_2510_24489.metricInv S y⟫_ℝ := (hS.inner_symm _ _).symm
      _ = ⟪x, Papers.arxiv_2510_24489.metricInv S y⟫_ℝ := by rw [apply_metricInv_self hS]
  · intro y
    set x := Papers.arxiv_2510_24489.metricInv S y
    have hy : S x = y := apply_metricInv_self hS y
    set B : ℝ := max 1 ‖S‖
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖S‖)
    have hnorm : ‖y‖ ^ 2 ≤ B ^ 2 * ‖x‖ ^ 2 := by
      have hle : ‖y‖ ≤ B * ‖x‖ := by
        calc
          ‖y‖ = ‖S x‖ := by rw [hy]
          _ ≤ ‖S‖ * ‖x‖ := S.le_opNorm x
          _ ≤ B * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_right 1 ‖S‖) (norm_nonneg x)
      nlinarith [norm_nonneg y, norm_nonneg x]
    calc
      m / B ^ 2 * ‖y‖ ^ 2 ≤ m / B ^ 2 * (B ^ 2 * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm (div_nonneg hm.le (sq_nonneg B))
      _ = m * ‖x‖ ^ 2 := by field_simp [hB_pos.ne']
      _ ≤ ⟪S x, x⟫_ℝ := hlow x
      _ = ⟪x, y⟫_ℝ := by rw [hy, real_inner_comm]

/-- Duality between `‖·‖_{S⁻¹}` and `‖·‖_S`: `‖S x‖_{S⁻¹} = ‖x‖_S`. -/
@[simp] theorem metricNorm_metricInv_apply [CompleteSpace H] {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) (x : H) :
    metricNorm (metricInv S) (S x) = metricNorm S x := by
  rw [metricNorm_def, metricNorm_def, metricInv_apply_self hS, hS.inner_symm, real_inner_comm]

/-- Duality between `‖·‖_S` and `‖·‖_{S⁻¹}`: `‖S⁻¹ x‖_S = ‖x‖_{S⁻¹}`. -/
@[simp] theorem metricNorm_apply_metricInv [CompleteSpace H] {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) (x : H) :
    metricNorm S (metricInv S x) = metricNorm (metricInv S) x := by
  rw [metricNorm_def, metricNorm_def, apply_metricInv_self hS, real_inner_comm]

/-- Generalized Cauchy–Schwarz inequality for `S` and `S⁻¹` (Section 2, eq. (5), L254):
`|⟨x, u⟩| ≤ ‖x‖_{S⁻¹} ‖u‖_S` for all `x, u ∈ H`. -/
theorem abs_inner_le_metricNorm_metricInv_mul_metricNorm [CompleteSpace H] {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) (x u : H) :
    |⟪x, u⟫_ℝ| ≤ metricNorm (metricInv S) x * metricNorm S u := by
  obtain ⟨lMin, lMax, _, _, hM⟩ := hS.exists_isMetricOperator
  calc
    |⟪x, u⟫_ℝ| = |⟪S (metricInv S x), u⟫_ℝ| := by rw [apply_metricInv_self hS]
    _ = |⟪metricInv S x, S u⟫_ℝ| := by rw [hS.inner_symm]
    _ ≤ metricNorm S (metricInv S x) * metricNorm S u :=
      MonotoneOperator.abs_inner_metric_le hM (metricInv S x) u
    _ = metricNorm (metricInv S) x * metricNorm S u := by rw [metricNorm_apply_metricInv hS]

end MetricSpacePreliminaries

/-! ### Section 1 Parallel-Sum Primal-Dual Formulation -/

section ParallelSumFormulation

/-- Three-operator parallel sum `B □ D □ E := (B⁻¹ + D⁻¹ + E⁻¹)⁻¹` (Section 1, L88). -/
def parallelSum3 {G : Type*} [Add G] (B D E : G → Set G) : G → Set G :=
  opInv (opAdd (opAdd (opInv B) (opInv D)) (opInv E))

/-- Definitional unfolding of `parallelSum3`. -/
theorem parallelSum3_def {G : Type*} [Add G] (B D E : G → Set G) :
    parallelSum3 B D E = opInv (opAdd (opAdd (opInv B) (opInv D)) (opInv E)) := by
  rfl

/-- Membership characterization for `parallelSum3`. -/
@[simp] theorem mem_parallelSum3_iff {G : Type*} [AddSemigroup G]
    {B D E : G → Set G} {z y : G} :
    y ∈ parallelSum3 B D E z ↔
      ∃ z₁ ∈ opInv B y, ∃ z₂ ∈ opInv D y, ∃ z₃ ∈ opInv E y, z₁ + z₂ + z₃ = z := by
  simp [parallelSum3_def, add_assoc]

/-- Primal-dual equivalence of the parallel-sum monotone inclusion (Section 1, eqs. (85)–(126)):
`0 ∈ A x + L^*((B □ D □ E)(L x)) + C x` holds if and only if there exists `y ∈ G` satisfying the
structured three-operator inclusion on `WithLp 2 (H × G)` with single-valued `D⁻¹` and `E⁻¹`. -/
theorem mem_zeroSet_parallelSum3_iff {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace H] [CompleteSpace G]
    (A : H → Set H) (C : H → H) (L : H →L[ℝ] G)
    (B : G → Set G) (invD invE : G → G) (x : H) :
    (0 : H) ∈ opAdd (opAdd A (fun x' ↦ L.adjoint '' parallelSum3 B (opInv (ofFun invD))
        (opInv (ofFun invE)) (L x'))) (ofFun C) x ↔
      ∃ y : G,
        (0 : WithLp 2 (H × G)) ∈
          opAdd
            (opAdd (prodPairOp A (opInv B))
              (ofFun fun p : WithLp 2 (H × G) ↦
                WithLp.toLp 2 (L.adjoint p.ofLp.2, -L p.ofLp.1 + invD p.ofLp.2)))
            (ofFun fun p : WithLp 2 (H × G) ↦
              WithLp.toLp 2 (C p.ofLp.1, invE p.ofLp.2))
            (WithLp.toLp 2 (x, y)) := by
  constructor
  · rintro ⟨_, ⟨u, hu, _, ⟨y, hy, rfl⟩, rfl⟩, _, rfl, hsum⟩
    rcases mem_parallelSum3_iff.mp hy with ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, hz⟩
    simp only [opInv_def, mem_ofFun_iff] at hz₂ hz₃
    subst hz₂; subst hz₃
    refine ⟨y, _, ⟨WithLp.toLp 2 (u, z₁), ⟨hu, hz₁⟩, _, rfl, rfl⟩, _, rfl, ?_⟩
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simpa using hsum
    · simp only [WithLp.ofLp_add, Prod.snd_add, WithLp.ofLp_zero, Prod.snd_zero]
      calc
        z₁ + (-L x + invD y) + invE y = (z₁ + invD y + invE y) - L x := by abel
        _ = L x - L x := by rw [hz]
        _ = 0 := sub_self (L x)
  · rintro ⟨y, _, ⟨w, ⟨hu, hz₁⟩, _, rfl, rfl⟩, _, rfl, hzero⟩
    have h1 : w.ofLp.1 + L.adjoint y + C x = 0 := by
      simpa using congrArg (fun p : WithLp 2 (H × G) ↦ p.ofLp.1) hzero
    have h2 : w.ofLp.2 + (-L x + invD y) + invE y = 0 := by
      simpa using congrArg (fun p : WithLp 2 (H × G) ↦ p.ofLp.2) hzero
    have hz : w.ofLp.2 + invD y + invE y = L x := by
      calc
        w.ofLp.2 + invD y + invE y = (w.ofLp.2 + (-L x + invD y) + invE y) + L x := by abel
        _ = 0 + L x := by rw [h2]
        _ = L x := zero_add (L x)
    refine ⟨w.ofLp.1 + L.adjoint y, ⟨w.ofLp.1, hu, L.adjoint y, ⟨y, ?_, rfl⟩, rfl⟩, C x, rfl, h1⟩
    exact mem_parallelSum3_iff.mpr ⟨w.ofLp.2, hz₁, invD y, rfl, invE y, rfl, hz⟩

end ParallelSumFormulation

/-! ### Definitions 2.1–2.3 and Preliminary Lemmas 2.1–2.3 -/

section PreliminaryDefinitionsAndLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Definition 2.1(ii) characterization (L266–269): a monotone operator `A` is maximally monotone
if and only if `(x, u) ∈ gra(A) ↔ ∀ (y, v) ∈ gra(A), ⟨u - v, x - y⟩ ≥ 0`. -/
theorem isMaximalMonotone_iff_graph_characterization {A : H → Set H} (hmono : IsSetMonotone A) :
    IsMaximalMonotone A ↔
      ∀ x u : H, (x, u) ∈ graph A ↔ ∀ y v : H, (y, v) ∈ graph A → 0 ≤ ⟪u - v, x - y⟫_ℝ := by
  constructor
  · intro hA x u
    refine ⟨fun hxu y v hyv ↦ ?_, fun hall ↦ ?_⟩
    · simpa [real_inner_comm] using hA.isSetMonotone hxu hyv
    · exact hA.mem_of_monotone fun y v hyv ↦ by simpa [real_inner_comm] using hall y v hyv
  · intro hchar
    refine ⟨hmono, fun x u hall ↦ ?_⟩
    exact (hchar x u).mpr fun y v hyv ↦ by
      simpa [real_inner_comm] using hall hyv

/-- Definition 2.2(i) (L277–280): `T : H → H` is `L`-Lipschitz continuous with respect to `S` if
`0 ≤ L` and `‖T x - T y‖_{S⁻¹} ≤ L * ‖x - y‖_S` for all `x, y ∈ H` (including `L = 0` as used in
Assumption 3.1(v) and Remark 3.1). -/
def IsMetricLipschitz [CompleteSpace H] (S : H →L[ℝ] H) (L : ℝ) (T : H → H) : Prop :=
  0 ≤ L ∧ ∀ x y : H, metricNorm (metricInv S) (T x - T y) ≤ L * metricNorm S (x - y)

/-- Definitional unfolding of `IsMetricLipschitz`. -/
theorem isMetricLipschitz_def [CompleteSpace H] (S : H →L[ℝ] H) (L : ℝ) (T : H → H) :
    IsMetricLipschitz S L T ↔
      0 ≤ L ∧ ∀ x y : H, metricNorm (metricInv S) (T x - T y) ≤ L * metricNorm S (x - y) := by
  rfl

/-- Unfolding equivalence of `IsMetricLipschitz`. -/
theorem isMetricLipschitz_iff [CompleteSpace H] {S : H →L[ℝ] H} {L : ℝ} {T : H → H} :
    IsMetricLipschitz S L T ↔
      0 ≤ L ∧ ∀ x y : H, metricNorm (metricInv S) (T x - T y) ≤ L * metricNorm S (x - y) := by
  rfl

/-- Monotonicity of the Lipschitz constant in `IsMetricLipschitz`. -/
theorem IsMetricLipschitz.mono [CompleteSpace H] {S : H →L[ℝ] H} {L₁ L₂ : ℝ} {T : H → H}
    (hT : IsMetricLipschitz S L₁ T) (hle : L₁ ≤ L₂) : IsMetricLipschitz S L₂ T :=
  ⟨hT.1.trans hle, fun x y ↦ (hT.2 x y).trans
    (mul_le_mul_of_nonneg_right hle (metricNorm_nonneg S (x - y)))⟩

/-- Sum of two `S`-Lipschitz operators is `(L₁ + L₂)`-Lipschitz with respect to `S`. -/
theorem IsMetricLipschitz.add [CompleteSpace H] {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {L₁ L₂ : ℝ} {T₁ T₂ : H → H}
    (h₁ : IsMetricLipschitz S L₁ T₁) (h₂ : IsMetricLipschitz S L₂ T₂) :
    IsMetricLipschitz S (L₁ + L₂) (fun x ↦ T₁ x + T₂ x) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun x y ↦ ?_⟩
  have hsub : (T₁ x + T₂ x) - (T₁ y + T₂ y) = (T₁ x - T₁ y) + (T₂ x - T₂ y) := by abel
  calc
    metricNorm (metricInv S) ((T₁ x + T₂ x) - (T₁ y + T₂ y))
        = metricNorm (metricInv S) ((T₁ x - T₁ y) + (T₂ x - T₂ y)) := by rw [hsub]
    _ ≤ metricNorm (metricInv S) (T₁ x - T₁ y) + metricNorm (metricInv S) (T₂ x - T₂ y) :=
      hS.metricInv.metricNorm_add_le _ _
    _ ≤ L₁ * metricNorm S (x - y) + L₂ * metricNorm S (x - y) := add_le_add (h₁.2 x y) (h₂.2 x y)
    _ = (L₁ + L₂) * metricNorm S (x - y) := by ring

/-- Every `S`-Lipschitz operator on a complete Hilbert space is Lipschitz in the standard Hilbert
norm. -/
theorem IsMetricLipschitz.exists_lipschitzWith [CompleteSpace H] {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {L : ℝ} {T : H → H}
    (hT : IsMetricLipschitz S L T) :
    ∃ K : ℝ≥0, LipschitzWith K T := by
  obtain ⟨C₁, _, hC₁, _, hEqS⟩ := hS.norm_equiv
  obtain ⟨_, C₂, _, hC₂, hEqInv⟩ := hS.metricInv.norm_equiv
  set K : ℝ≥0 := ⟨L * C₁ / C₂, div_nonneg (mul_nonneg hT.1 hC₁.le) hC₂.le⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [dist_eq_norm]
  change ‖T x - T y‖ ≤ (L * C₁ / C₂) * ‖x - y‖
  have h1 : C₂ * ‖T x - T y‖ ≤ metricNorm (metricInv S) (T x - T y) := (hEqInv (T x - T y)).1
  have h2 : metricNorm S (x - y) ≤ C₁ * ‖x - y‖ := (hEqS (x - y)).2
  have h3 : C₂ * ‖T x - T y‖ ≤ L * (C₁ * ‖x - y‖) :=
    h1.trans ((hT.2 x y).trans (mul_le_mul_of_nonneg_left h2 hT.1))
  rw [div_mul_eq_mul_div, le_div_iff₀ hC₂]
  linarith

/-- Definition 2.2(ii) (L281–285): `T : H → H` is `β⁻¹`-cocoercive with respect to `S` if `β > 0`
and `⟨T x - T y, x - y⟩ ≥ β⁻¹ * ‖T x - T y‖_{S⁻¹}^2` for all `x, y ∈ H`. -/
def IsMetricCocoercive [CompleteSpace H] (S : H →L[ℝ] H) (β : ℝ) (T : H → H) : Prop :=
  0 < β ∧ ∀ x y : H, β⁻¹ * metricNorm (metricInv S) (T x - T y) ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ

/-- Definitional unfolding of `IsMetricCocoercive`. -/
theorem isMetricCocoercive_def [CompleteSpace H] (S : H →L[ℝ] H) (β : ℝ) (T : H → H) :
    IsMetricCocoercive S β T ↔
      0 < β ∧ ∀ x y : H, β⁻¹ * metricNorm (metricInv S) (T x - T y) ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ := by
  rfl

/-- Unfolding equivalence of `IsMetricCocoercive`. -/
theorem isMetricCocoercive_iff [CompleteSpace H] {S : H →L[ℝ] H} {β : ℝ} {T : H → H} :
    IsMetricCocoercive S β T ↔
      0 < β ∧ ∀ x y : H, β⁻¹ * metricNorm (metricInv S) (T x - T y) ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ := by
  rfl

/-- Every `β⁻¹`-cocoercive operator with respect to `S` is monotone. -/
theorem IsMetricCocoercive.isMonotoneOperator [CompleteSpace H] {S : H →L[ℝ] H} {β : ℝ}
    {T : H → H} (hT : IsMetricCocoercive S β T) : IsMonotoneOperator T := by
  intro x y
  exact (mul_nonneg (inv_nonneg.mpr hT.1.le) (sq_nonneg _)).trans (hT.2 x y)

/-- Definition 2.2(ii) consequence (L286): a `β⁻¹`-cocoercive operator with respect to `S ∈ 𝒫(ℋ)`
is `β`-Lipschitz continuous with respect to `S`. -/
theorem IsMetricCocoercive.isMetricLipschitz [CompleteSpace H] {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {β : ℝ} {T : H → H}
    (hT : IsMetricCocoercive S β T) : IsMetricLipschitz S β T := by
  refine ⟨hT.1.le, fun x y ↦ ?_⟩
  set a := metricNorm (metricInv S) (T x - T y)
  set b := metricNorm S (x - y)
  have ha : 0 ≤ a := metricNorm_nonneg _ _
  have hcs : ⟪T x - T y, x - y⟫_ℝ ≤ a * b :=
    (le_abs_self _).trans (abs_inner_le_metricNorm_metricInv_mul_metricNorm hS (T x - T y) (x - y))
  have hco : β⁻¹ * a ^ 2 ≤ a * b := (hT.2 x y).trans hcs
  by_cases ha0 : a = 0
  · rw [ha0]
    exact mul_nonneg hT.1.le (metricNorm_nonneg S (x - y))
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hmul : a * a ≤ a * (β * b) := by
      have h1 : a ^ 2 ≤ β * (a * b) := (inv_mul_le_iff₀ hT.1).mp hco
      linarith
    exact le_of_mul_le_mul_left hmul hapos

/-- Strong monotonicity with respect to `S` (Section 3.2, eq. (16), L558–560): `A` is `ρ`-strongly
monotone with respect to `S` if `ρ > 0` and `⟨u - v, x - y⟩ ≥ ρ * ‖x - y‖_S^2` on `gra(A)`. -/
def IsStronglyMonotoneWrt (S : H →L[ℝ] H) (ρ : ℝ) (A : H → Set H) : Prop :=
  0 < ρ ∧ ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ρ * metricNorm S (x - y) ^ 2 ≤ ⟪u - v, x - y⟫_ℝ

/-- Definitional unfolding of `IsStronglyMonotoneWrt`. -/
theorem isStronglyMonotoneWrt_def (S : H →L[ℝ] H) (ρ : ℝ) (A : H → Set H) :
    IsStronglyMonotoneWrt S ρ A ↔
      0 < ρ ∧ ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y →
        ρ * metricNorm S (x - y) ^ 2 ≤ ⟪u - v, x - y⟫_ℝ := by
  rfl

/-- Unfolding equivalence of `IsStronglyMonotoneWrt`. -/
theorem isStronglyMonotoneWrt_iff {S : H →L[ℝ] H} {ρ : ℝ} {A : H → Set H} :
    IsStronglyMonotoneWrt S ρ A ↔
      0 < ρ ∧ ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y →
        ρ * metricNorm S (x - y) ^ 2 ≤ ⟪u - v, x - y⟫_ℝ := by
  rfl

/-- Every operator `ρ`-strongly monotone with respect to `S` is monotone. -/
theorem IsStronglyMonotoneWrt.isSetMonotone {S : H →L[ℝ] H} {ρ : ℝ} {A : H → Set H}
    (hA : IsStronglyMonotoneWrt S ρ A) : IsSetMonotone A := by
  intro x y u v hu hv
  rw [real_inner_comm]
  exact (mul_nonneg hA.1.le (sq_nonneg _)).trans (hA.2 hu hv)

/-- Every operator `ρ`-strongly monotone with respect to `S ∈ 𝒫(ℋ)` is strongly monotone in the
standard Hilbert norm (`IsSetStronglyMonotone (ρ * m)`). -/
theorem IsStronglyMonotoneWrt.exists_isSetStronglyMonotone {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {ρ : ℝ} {A : H → Set H}
    (hA : IsStronglyMonotoneWrt S ρ A) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ IsSetStronglyMonotone μ₀ A := by
  obtain ⟨m, hm, hlow⟩ := hS.2
  refine ⟨ρ * m, mul_pos hA.1 hm, fun x y u v hu hv ↦ ?_⟩
  rw [real_inner_comm]
  calc
    ρ * m * ‖x - y‖ ^ 2 = ρ * (m * ‖x - y‖ ^ 2) := by ring
    _ ≤ ρ * ⟪S (x - y), x - y⟫_ℝ := mul_le_mul_of_nonneg_left (hlow (x - y)) hA.1.le
    _ = ρ * metricNorm S (x - y) ^ 2 := by rw [hS.metricNorm_sq, real_inner_comm]
    _ ≤ ⟪u - v, x - y⟫_ℝ := hA.2 hu hv

/-- Every operator `ρ`-strongly monotone with respect to `S ∈ 𝒫(ℋ)` has at most one zero. -/
theorem IsStronglyMonotoneWrt.subsingleton_zeroSet {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {ρ : ℝ} {A : H → Set H}
    (hA : IsStronglyMonotoneWrt S ρ A) : (zeroSet A).Subsingleton := by
  intro x hx y hy
  have hle : ρ * metricNorm S (x - y) ^ 2 ≤ 0 := by
    simpa using hA.2 hx hy
  have hsq : metricNorm S (x - y) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hA.1
  have hzero : metricNorm S (x - y) = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact sub_eq_zero.mp (hS.metricNorm_eq_zero_iff.mp hzero)

/-- Definition 2.3 (L291–297): variational characterization of `prox_{γ f}(x)` via
`VariationalAnalysis.proximalOp` for proper convex lower semicontinuous `f : H → EReal` and step
size `γ > 0`. -/
theorem mem_proximalOp_iff_argmin [CompleteSpace H] {f : H → EReal}
    (hf : IsProperPotential f) (hconv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous f) {γ : ℝ≥0} (hγ : 0 < γ) (x p : H) :
    p = proximalOp f γ x ↔ p ∈ TauCeti.moreauYosidaResolvent f γ x :=
  VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent hf hconv hlsc hγ

/-- Lemma 2.1 (`\label{lem0}`, L301–306): if `C` is `β⁻¹`-cocoercive with respect to `S ∈ 𝒫(ℋ)`,
then `⟨C x - C y, z - y⟩ ≥ -(β / 4) * ‖z - x‖_S^2` for all `x, y, z ∈ H`. -/
theorem cocoercive_three_point_ineq [CompleteSpace H] {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {β : ℝ} {C : H → H}
    (hC : IsMetricCocoercive S β C) (x y z : H) :
    -(β / 4) * metricNorm S (z - x) ^ 2 ≤ ⟪C x - C y, z - y⟫_ℝ := by
  have hsplit : z - y = (x - y) + (z - x) := by abel
  rw [hsplit, inner_add_right]
  have hco : β⁻¹ * metricNorm (metricInv S) (C x - C y) ^ 2 ≤ ⟪C x - C y, x - y⟫_ℝ := hC.2 x y
  have hcs : -metricNorm (metricInv S) (C x - C y) * metricNorm S (z - x) ≤
      ⟪C x - C y, z - x⟫_ℝ := by
    have habs := abs_inner_le_metricNorm_metricInv_mul_metricNorm hS (C x - C y) (z - x)
    linarith [abs_le.mp habs]
  set a := metricNorm (metricInv S) (C x - C y)
  set b := metricNorm S (z - x)
  have hβ : 0 < β := hC.1
  have hsq : 0 ≤ β⁻¹ * (a - β / 2 * b) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hβ.le) (sq_nonneg _)
  have hid : β⁻¹ * a ^ 2 - a * b = β⁻¹ * (a - β / 2 * b) ^ 2 - β / 4 * b ^ 2 := by
    field_simp [hβ.ne']
    ring
  linarith

/-- Lemma 2.2 (`\label{lem3}`, L308–310): if `A` is maximally monotone, then `gra(A)` is
sequentially closed in `H^{weak} × H^{strong}`. -/
theorem graph_weak_strong_seq_closed {A : H → Set H} (hA : IsMaximalMonotone A)
    {x y : ℕ → H} {xBar yBar : H} (hmem : ∀ k, (x k, y k) ∈ graph A)
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)))
    (hy : Tendsto y atTop (𝓝 yBar)) :
    (xBar, yBar) ∈ graph A :=
  hA.mem_of_tendsto_toWeakSpace_of_tendsto hx hy hmem

/-- `S`-metric Opial weak convergence lemma: if `S ∈ 𝒫(ℋ)`, `D ⊆ H` is nonempty,
`lim_{k → ∞} ‖x_k - z‖_S` exists for every `z ∈ D`, and every weak sequential cluster point of
`{x_k}` lies in `D`, then `{x_k}` converges weakly to a point in `D`. -/
theorem opial_weak_convergence_metricNorm [CompleteSpace H] {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {D : Set H} (hD : D.Nonempty) {x : ℕ → H}
    (hlim : ∀ z ∈ D, ∃ l : ℝ, Tendsto (fun k ↦ metricNorm S (x k - z)) atTop (𝓝 l))
    (hcluster : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ D) :
    ∃ xBar ∈ D, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  obtain ⟨z₀, hz₀⟩ := hD
  obtain ⟨l₀, hl₀⟩ := hlim z₀ hz₀
  obtain ⟨_, C₂, _, hC₂, hEqS⟩ := hS.norm_equiv
  have hbdd_S : IsBounded (Set.range fun k ↦ metricNorm S (x k - z₀)) :=
    Metric.isBounded_range_of_tendsto _ hl₀
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hbdd_S
  have hbdd : IsBounded (Set.range x) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨M₀ / C₂ + ‖z₀‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk_S : metricNorm S (x k - z₀) ≤ M₀ :=
      (le_abs_self _).trans (by simpa using hM₀ (metricNorm S (x k - z₀)) (mem_range_self k))
    have hk_norm : ‖x k - z₀‖ ≤ M₀ / C₂ :=
      (le_div_iff₀ hC₂).mpr (by linarith [(hEqS (x k - z₀)).1])
    calc
      ‖x k‖ = ‖(x k - z₀) + z₀‖ := by abel_nf
      _ ≤ ‖x k - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ M₀ / C₂ + ‖z₀‖ := add_le_add_left hk_norm _
  have huniq_cl : ∀ {φ ψ : ℕ → ℕ}, StrictMono φ → StrictMono ψ →
      ∀ {z₁ z₂ : H}, z₁ ∈ D → z₂ ∈ D →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)) →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂)) →
      z₁ = z₂ := fun {φ ψ} hφ hψ {z₁ z₂} hz₁ hz₂ hlim₁ hlim₂ ↦ by
    obtain ⟨l₁, hl₁⟩ := hlim z₁ hz₁
    obtain ⟨l₂, hl₂⟩ := hlim z₂ hz₂
    have hdiff : Tendsto (fun n ↦ metricNorm S (x n - z₁) ^ 2 - metricNorm S (x n - z₂) ^ 2)
        atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
      (hl₁.pow 2).sub (hl₂.pow 2)
    have hid : ∀ w : H, metricNorm S (w - z₁) ^ 2 - metricNorm S (w - z₂) ^ 2 =
        metricNorm S z₁ ^ 2 - metricNorm S z₂ ^ 2 - 2 * ⟪S (z₁ - z₂), w⟫_ℝ := fun w ↦ by
      rw [hS.metricNorm_sub_sq w z₁, hS.metricNorm_sub_sq w z₂]
      have hi : ⟪w, S z₁⟫_ℝ - ⟪w, S z₂⟫_ℝ = ⟪S (z₁ - z₂), w⟫_ℝ := by
        rw [← inner_sub_right, ← map_sub, real_inner_comm]
      linarith
    have hφ_in : Tendsto (fun k ↦ ⟪S (z₁ - z₂), x (φ k)⟫_ℝ) atTop (𝓝 ⟪S (z₁ - z₂), z₁⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (S (z₁ - z₂)))
    have hψ_in : Tendsto (fun k ↦ ⟪S (z₁ - z₂), x (ψ k)⟫_ℝ) atTop (𝓝 ⟪S (z₁ - z₂), z₂⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (S (z₁ - z₂)))
    have heq₁ : l₁ ^ 2 - l₂ ^ 2 =
        metricNorm S z₁ ^ 2 - metricNorm S z₂ ^ 2 - 2 * ⟪S (z₁ - z₂), z₁⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop)
        ((tendsto_const_nhds.sub (hφ_in.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm)
    have heq₂ : l₁ ^ 2 - l₂ ^ 2 =
        metricNorm S z₁ ^ 2 - metricNorm S z₂ ^ 2 - 2 * ⟪S (z₁ - z₂), z₂⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hψ.tendsto_atTop)
        ((tendsto_const_nhds.sub (hψ_in.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm)
    have hzero : metricNorm S (z₁ - z₂) ^ 2 = 0 := by
      rw [hS.metricNorm_sq, real_inner_comm]
      have hsub_in : ⟪S (z₁ - z₂), z₁ - z₂⟫_ℝ =
          ⟪S (z₁ - z₂), z₁⟫_ℝ - ⟪S (z₁ - z₂), z₂⟫_ℝ := inner_sub_right _ _ _
      linarith
    exact sub_eq_zero.mp (hS.metricNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hzero))
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨xBar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hxBar_mem : xBar ∈ D := hcluster φ₀ hφ₀ xBar hlim₀
  refine ⟨xBar, hxBar_mem, tendsto_of_subseq_tendsto fun ν hν ↦ ?_⟩
  obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
  obtain ⟨z, τ, hτ, hlim_z⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
      (u := fun k ↦ x (ν (σ k))) fun k ↦ mem_range_self _
  have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
  have hz_mem : z ∈ D := hcluster _ hψ z hlim_z
  have hz_eq : z = xBar := huniq_cl hψ hφ₀ hz_mem hxBar_mem hlim_z hlim₀
  exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩

/-- Lemma 2.3 (`\label{lem1}`, Opial's weak convergence lemma, L311–319): if `D ⊆ H` is nonempty,
`lim_{k → ∞} ‖x_k - z‖` exists for every `z ∈ D`, and every weak sequential cluster point of
`{x_k}` belongs to `D`, then `{x_k}` converges weakly to a point in `D`. -/
theorem opial_weak_convergence [CompleteSpace H] {D : Set H} (hD : D.Nonempty) {x : ℕ → H}
    (hlim : ∀ z ∈ D, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 l))
    (hcluster : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ D) :
    ∃ xBar ∈ D, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  refine opial_weak_convergence_metricNorm isStronglyPositiveSelfAdjoint_id hD ?_ hcluster
  intro z hz
  simpa only [metricNorm_id] using hlim z hz

end PreliminaryDefinitionsAndLemmas

end Papers.arxiv_2510_24489
