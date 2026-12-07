module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Reza Rastegar, "Growing Avoiders from the Right: An Operator-Theoretic Approach",
   arXiv:2511.06118, https://arxiv.org/abs/2511.06118v4. Original paper copyright (c) 2025 Reza
   Rastegar, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.Analysis.Fredholm.EssentialSpectralRadius
public import Papers.arxiv_2511_06118.RightInsertion
public import Papers.arxiv_2511_06118.WeightedBanach
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Right-Visible Growth Systems, Two-Parameter Weights, and Transfer Operators

This module formalizes Sections 3 and 4.1–4.3 of `arXiv:2511.06118` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- `RightVisibleSystem` (`def:RV-system`): countable state space with root, length, monotone
  complexity, finite sublevel sets (RV1), unit length steps (RV2), monotone complexity (RV3),
  and at most linear branching `|A(x)| ≤ C₀ + C₁ s(x)` with real `C₀, C₁ ≥ 0` (RV4).
- Two-parameter weights `w(x) = θ^{m(x)} κ^{s(x)^2}` (`def:two-parameter`), geometric-linear
  branching factor `branchingTerm` and supremum `branchingSup` (`M(κ)`), boundedness of the
  transfer operator `(T_z f)(x) = ∑_{r ∈ A(x)} z f(Φ(x, r))` for all `0 < θ < 1` and `0 < κ < 1`
  (`lem:Tvz-bounded`), core/tail splitting `T_z = K_{C,z} + L_{C,z}`, tail contraction
  `‖L_{C,z}‖ < 1` (`lem:tail`), finite rank of `K_{C,z}`, essential spectral radius bound,
  quasi-compactness `T_z.IsQuasiCompactOperator` (`prop:quasi`), the concrete all-permutations
  witness `allPermGrowthSystem`, and non-continuity of the counting functional on `ℓ¹(X, w)`
  (`rem:noncontinuous-count`).

## Source correspondence

- `main6_fixed_continuity_issue.tex`:
  - `def:RV-system`: `RightVisibleSystem`.
  - `def:two-parameter`, `lem:Tvz-bounded`: `RightVisibleSystem.weight`, `branchingTerm`,
    `branchingSup`, `rvTransferOp`, `exists_radius_norm_rvTransferOp_le`,
    `exists_kappa_norm_rvTransferOp_le`.
  - `lem:tail`: `coreProj`, `tailProj`, `tailBlock`, `exists_cutoff_norm_tailBlock_lt_one`.
  - `prop:quasi`: `corePerturbation`, `hasFiniteRange_corePerturbation`,
    `isCompactOperator_corePerturbation`, `essentialSpectralRadiusReal_rvTransferOp_le`,
    `isQuasiCompactOperator_rvTransferOp`.
  - `rem:noncontinuous-count`: `allPermGrowthSystem`, `rightVisibleSystem_witness`,
    `not_exists_continuous_counting_functional`,
    `not_exists_continuous_counting_functional_allPerm`.
-/

@[expose] public section

namespace Papers.arxiv_2511_06118

open scoped Topology
open Filter Set

section RightVisibleSystem

/-- **Definition `def:RV-system`**: an abstract right-visible growth system consisting of a
countable state space `State`, distinguished root `root`, length `length`, complexity `complexity`,
finite sets of admissible extensions `Ext x`, and transition map `step`, satisfying `(RV1)`–`(RV4)`.
-/
structure RightVisibleSystem where
  /-- Underlying countable state space `X`. -/
  State : Type
  /-- Countability of the state space `X`. -/
  [countableState : Countable State]
  /-- Decidable equality on the state space `X`. -/
  [decidableEqState : DecidableEq State]
  /-- Distinguished root state `x_∅`. -/
  root : State
  /-- Length function `s : X → ℕ`. -/
  length : State → ℕ
  /-- Complexity function `m : X → ℕ`. -/
  complexity : State → ℕ
  /-- Finite type of admissible extensions `A(x)` at state `x`. -/
  Ext : State → Type
  /-- Finiteness of the admissible extension set `A(x)` at each state `x`. -/
  [fintypeExt : ∀ x, Fintype (Ext x)]
  /-- Decidable equality on the admissible extension set `A(x)` at each state `x`. -/
  [decidableEqExt : ∀ x, DecidableEq (Ext x)]
  /-- Legal right-extension map `Φ(x, r)`. -/
  step : ∀ x : State, Ext x → State
  /-- `(RV1)` Finite width at fixed length: `{x | s(x) ≤ L}` is finite for all `L`. -/
  finite_length_le : ∀ L : ℕ, {x : State | length x ≤ L}.Finite
  /-- `(RV2)` Unit length growth: `s(Φ(x, r)) = s(x) + 1`. -/
  length_step : ∀ (x : State) (r : Ext x), length (step x r) = length x + 1
  /-- `(RV3)` Monotone complexity: `m(Φ(x, r)) ≥ m(x)`. -/
  complexity_le_step : ∀ (x : State) (r : Ext x), complexity x ≤ complexity (step x r)
  /-- Intercept `C₀ ≥ 0` in the linear branching bound `(RV4)`. -/
  branchingConst₀ : ℝ
  /-- Slope `C₁ ≥ 0` in the linear branching bound `(RV4)`. -/
  branchingConst₁ : ℝ
  /-- Nonnegativity `0 ≤ C₀` in `(RV4)`. -/
  branchingConst₀_nonneg : 0 ≤ branchingConst₀
  /-- Nonnegativity `0 ≤ C₁` in `(RV4)`. -/
  branchingConst₁_nonneg : 0 ≤ branchingConst₁
  /-- `(RV4)` At most linear branching: `|A(x)| ≤ C₀ + C₁ s(x)`. -/
  card_ext_le : ∀ x : State,
    (Fintype.card (Ext x) : ℝ) ≤ branchingConst₀ + branchingConst₁ * length x

attribute [scoped instance] RightVisibleSystem.countableState RightVisibleSystem.decidableEqState
  RightVisibleSystem.fintypeExt RightVisibleSystem.decidableEqExt

namespace RightVisibleSystem

/-- Two-parameter weight `w(x) = θ^{m(x)} κ^{s(x)^2}` (`def:two-parameter`, `thm:RV-abstract`). -/
def weight (sys : RightVisibleSystem) (θ κ : ℝ) (x : sys.State) : ℝ :=
  θ ^ sys.complexity x * κ ^ (sys.length x ^ 2)

/-- Positivity of the two-parameter weight `sys.weight θ κ x` for `0 < θ` and `0 < κ`. -/
theorem weight_pos (sys : RightVisibleSystem) {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    (x : sys.State) : 0 < sys.weight θ κ x :=
  mul_pos (pow_pos hθ _) (pow_pos hκ _)

/-- Normalization `w(x_∅) = 1` when `s(x_∅) = 0` and `m(x_∅) = 0`. -/
theorem weight_root (sys : RightVisibleSystem) (θ κ : ℝ)
    (hlen : sys.length sys.root = 0) (hcomp : sys.complexity sys.root = 0) :
    sys.weight θ κ sys.root = 1 := by
  simp [weight, hlen, hcomp]

/-- One-step weight decay bound `w(Φ(x, r)) ≤ w(x) κ^{2 s(x) + 1}` for `0 < θ ≤ 1` and `0 < κ`. -/
theorem weight_step_le (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hκ₀ : 0 < κ) (x : sys.State) (r : sys.Ext x) :
    sys.weight θ κ (sys.step x r) ≤ sys.weight θ κ x * κ ^ (2 * sys.length x + 1) := by
  have hpow_θ : θ ^ sys.complexity (sys.step x r) ≤ θ ^ sys.complexity x :=
    pow_le_pow_of_le_one hθ₀.le hθ₁ (sys.complexity_le_step x r)
  have hsq : sys.length (sys.step x r) ^ 2 = sys.length x ^ 2 + (2 * sys.length x + 1) := by
    rw [sys.length_step x r]; ring
  calc
    sys.weight θ κ (sys.step x r)
        = θ ^ sys.complexity (sys.step x r) * κ ^ (sys.length x ^ 2 + (2 * sys.length x + 1)) := by
            simp only [weight, hsq]
      _ ≤ θ ^ sys.complexity x * κ ^ (sys.length x ^ 2 + (2 * sys.length x + 1)) :=
            mul_le_mul_of_nonneg_right hpow_θ (pow_nonneg hκ₀.le _)
      _ = sys.weight θ κ x * κ ^ (2 * sys.length x + 1) := by simp only [weight, pow_add]; ring

end RightVisibleSystem

end RightVisibleSystem

section BranchingSupremum

/-- Linear-branching geometric decay term `(C₀ + C₁ s) κ^{2s + 1}` (`lem:Tvz-bounded`). -/
def branchingTerm (C₀ C₁ κ : ℝ) (s : ℕ) : ℝ :=
  (C₀ + C₁ * s) * κ ^ (2 * s + 1)

/-- Nonnegativity of `branchingTerm C₀ C₁ κ s` for `0 ≤ C₀`, `0 ≤ C₁`, and `0 ≤ κ`. -/
theorem branchingTerm_nonneg {C₀ C₁ κ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hκ₀ : 0 ≤ κ)
    (s : ℕ) : 0 ≤ branchingTerm C₀ C₁ κ s :=
  mul_nonneg (add_nonneg hC₀ (mul_nonneg hC₁ (Nat.cast_nonneg s))) (pow_nonneg hκ₀ _)

/-- Summability of `s ↦ (C₀ + C₁ s) κ^{2s + 1}` for all `0 < κ < 1`. -/
theorem summable_branchingTerm (C₀ C₁ : ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    Summable (branchingTerm C₀ C₁ κ) := by
  have hκsq_lt_one : κ ^ 2 < 1 := pow_lt_one₀ hκ₀.le hκ₁ (by decide)
  have hκsq_norm : ‖κ ^ 2‖ < 1 := by rwa [Real.norm_of_nonneg (sq_nonneg κ)]
  have hgeom := summable_geometric_of_lt_one (sq_nonneg κ) hκsq_lt_one
  have hlin : Summable (fun s : ℕ ↦ (s : ℝ) * (κ ^ 2) ^ s) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hκsq_norm
  refine ((hgeom.mul_left (C₀ * κ)).add (hlin.mul_left (C₁ * κ))).congr fun s ↦ ?_
  simp only [branchingTerm, pow_succ', pow_mul]; ring

/-- Convergence `branchingTerm C₀ C₁ κ s → 0` as `s → ∞` for all `0 < κ < 1` (`lem:tail`). -/
theorem tendsto_branchingTerm_atTop (C₀ C₁ : ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    Tendsto (branchingTerm C₀ C₁ κ) atTop (𝓝 0) :=
  (summable_branchingTerm C₀ C₁ hκ₀ hκ₁).tendsto_atTop_zero

/-- Uniform upper boundedness of `s ↦ branchingTerm C₀ C₁ κ s` for all `0 < κ < 1`. -/
theorem bddAbove_range_branchingTerm (C₀ C₁ : ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    BddAbove (Set.range (branchingTerm C₀ C₁ κ)) :=
  (tendsto_branchingTerm_atTop C₀ C₁ hκ₀ hκ₁).bddAbove_range

/-- Supremum `M(κ) := sup_{s ≥ 0} (C₀ + C₁ s) κ^{2s + 1}` (`lem:Tvz-bounded`). -/
noncomputable def branchingSup (C₀ C₁ κ : ℝ) : ℝ :=
  ⨆ s : ℕ, branchingTerm C₀ C₁ κ s

/-- Nonnegativity of `branchingSup C₀ C₁ κ` for `0 ≤ C₀`, `0 ≤ C₁`, and `0 ≤ κ`. -/
theorem branchingSup_nonneg {C₀ C₁ κ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hκ₀ : 0 ≤ κ) :
    0 ≤ branchingSup C₀ C₁ κ :=
  Real.iSup_nonneg (branchingTerm_nonneg hC₀ hC₁ hκ₀)

/-- Every term `branchingTerm C₀ C₁ κ s` is bounded above by `branchingSup C₀ C₁ κ`. -/
theorem branchingTerm_le_branchingSup (C₀ C₁ : ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (s : ℕ) : branchingTerm C₀ C₁ κ s ≤ branchingSup C₀ C₁ κ :=
  le_ciSup (bddAbove_range_branchingTerm C₀ C₁ hκ₀ hκ₁) s

/-- Quantitative bound `M(κ) ≤ (C₀ + C₁) κ` when `0 < κ ≤ 1 / 2`. -/
theorem branchingSup_le_mul_of_le_half {C₀ C₁ κ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hκ₀ : 0 < κ) (hκ_half : κ ≤ 1 / 2) :
    branchingSup C₀ C₁ κ ≤ (C₀ + C₁) * κ := by
  refine ciSup_le fun s ↦ ?_
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast Nat.one_le_two_pow
  have hs : (s : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  have hlin : C₀ + C₁ * (s : ℝ) ≤ (C₀ + C₁) * (2 : ℝ) ^ s := by
    calc
      C₀ + C₁ * (s : ℝ) = C₀ * 1 + C₁ * (s : ℝ) := by ring
      _ ≤ C₀ * (2 : ℝ) ^ s + C₁ * (2 : ℝ) ^ s :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hC₀) (mul_le_mul_of_nonneg_left hs hC₁)
      _ = (C₀ + C₁) * (2 : ℝ) ^ s := by ring
  have hbase : 2 * κ ^ 2 ≤ 1 := by nlinarith
  have hpow : (2 : ℝ) ^ s * κ ^ (2 * s + 1) ≤ κ := by
    calc
      (2 : ℝ) ^ s * κ ^ (2 * s + 1) = κ * ((2 * κ ^ 2) ^ s) := by
            rw [pow_succ', pow_mul, mul_pow]; ring
      _ ≤ κ * (1 : ℝ) ^ s :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase s) hκ₀.le
      _ = κ := by ring
  calc
    branchingTerm C₀ C₁ κ s = (C₀ + C₁ * (s : ℝ)) * κ ^ (2 * s + 1) := rfl
    _ ≤ ((C₀ + C₁) * (2 : ℝ) ^ s) * κ ^ (2 * s + 1) :=
          mul_le_mul_of_nonneg_right hlin (pow_nonneg hκ₀.le _)
    _ = (C₀ + C₁) * ((2 : ℝ) ^ s * κ ^ (2 * s + 1)) := by ring
    _ ≤ (C₀ + C₁) * κ := mul_le_mul_of_nonneg_left hpow (add_nonneg hC₀ hC₁)

end BranchingSupremum

section TransferOperator

/-- Raw transfer operator `(T_z f)(x) = ∑ r : sys.Ext x, z * f (sys.step x r)`. -/
def rvTransferFun (sys : RightVisibleSystem) (z : ℂ) (f : sys.State → ℂ) (x : sys.State) : ℂ :=
  ∑ r : sys.Ext x, z * f (sys.step x r)

/-- Pointwise weighted decay estimate for `rvTransferFun` along state length `sys.length x`. -/
theorem rvTransferFun_pointwise_bound (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ)
    (z : ℂ) (f : WeightedLInf (sys.weight_pos hθ₀ hκ₀)) (x : sys.State) :
    (sys.weight θ κ x)⁻¹ * ‖rvTransferFun sys z f x‖ ≤
      ‖z‖ * branchingTerm sys.branchingConst₀ sys.branchingConst₁ κ (sys.length x) * ‖f‖ := by
  have hw_pos := sys.weight_pos hθ₀ hκ₀ x
  have hsum_norm : ‖rvTransferFun sys z f x‖ ≤
      ∑ r : sys.Ext x, ‖z‖ * (‖f‖ * sys.weight θ κ (sys.step x r)) :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun r _ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_apply_le_mul_weight f (sys.step x r)) (norm_nonneg z)
  have hstep_sum :
      (∑ r : sys.Ext x, ‖z‖ * (‖f‖ * sys.weight θ κ (sys.step x r))) ≤
        (Fintype.card (sys.Ext x) : ℝ) *
          (‖z‖ * (‖f‖ * (sys.weight θ κ x * κ ^ (2 * sys.length x + 1)))) :=
    (Finset.sum_le_sum (g := fun _ : sys.Ext x ↦
      ‖z‖ * (‖f‖ * (sys.weight θ κ x * κ ^ (2 * sys.length x + 1)))) fun r _ ↦ by
        have := sys.weight_step_le hθ₀ hθ₁.le hκ₀ x r; gcongr).trans_eq (by simp)
  have hcard := sys.card_ext_le x
  calc
    (sys.weight θ κ x)⁻¹ * ‖rvTransferFun sys z f x‖
        ≤ (sys.weight θ κ x)⁻¹ * ((Fintype.card (sys.Ext x) : ℝ) *
            (‖z‖ * (‖f‖ * (sys.weight θ κ x * κ ^ (2 * sys.length x + 1))))) :=
          mul_le_mul_of_nonneg_left (hsum_norm.trans hstep_sum) (inv_nonneg.mpr hw_pos.le)
    _ = ‖z‖ * ((Fintype.card (sys.Ext x) : ℝ) * κ ^ (2 * sys.length x + 1)) * ‖f‖ := by
          field_simp [hw_pos.ne']
    _ ≤ ‖z‖ * ((sys.branchingConst₀ + sys.branchingConst₁ * sys.length x) *
          κ ^ (2 * sys.length x + 1)) * ‖f‖ := by gcongr
    _ = ‖z‖ * branchingTerm sys.branchingConst₀ sys.branchingConst₁ κ (sys.length x) * ‖f‖ := rfl

/-- Uniform pointwise weighted bound for `rvTransferFun` across all states `x : sys.State`. -/
theorem rvTransferFun_unif_bound (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (z : ℂ) (f : WeightedLInf (sys.weight_pos hθ₀ hκ₀)) (x : sys.State) :
    (sys.weight θ κ x)⁻¹ * ‖rvTransferFun sys z f x‖ ≤
      ‖z‖ * branchingSup sys.branchingConst₀ sys.branchingConst₁ κ * ‖f‖ := by
  refine (rvTransferFun_pointwise_bound sys hθ₀ hθ₁ hκ₀ z f x).trans ?_
  have hsup := branchingTerm_le_branchingSup sys.branchingConst₀ sys.branchingConst₁
    hκ₀ hκ₁ (sys.length x)
  gcongr

/-- Uniform pointwise weighted bound for `rvTransferFun` written with `invWeight`. -/
theorem rvTransferFun_unif_bound_invWeight (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (z : ℂ) (f : WeightedLInf (sys.weight_pos hθ₀ hκ₀)) (x : sys.State) :
    invWeight (sys.weight θ κ) x * ‖rvTransferFun sys z f x‖ ≤
      ‖z‖ * branchingSup sys.branchingConst₀ sys.branchingConst₁ κ * ‖f‖ :=
  rvTransferFun_unif_bound sys hθ₀ hθ₁ hκ₀ hκ₁ z f x

/-- Bounded transfer operator `T_z` on `WeightedLInf (sys.weight_pos hθ₀ hκ₀)` for all `0 < θ < 1`
and `0 < κ < 1` (`def:two-parameter`, `lem:Tvz-bounded`, `thm:RV-abstract`). -/
noncomputable def rvTransferOp (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (z : ℂ) :
    WeightedLInf (sys.weight_pos hθ₀ hκ₀) →L[ℂ] WeightedLInf (sys.weight_pos hθ₀ hκ₀) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ SequenceSpace.WeightedLp.ofForallMulLe
        (rvTransferFun sys z f) (rvTransferFun_unif_bound_invWeight sys hθ₀ hθ₁ hκ₀ hκ₁ z f)
      map_add' := fun f g ↦ SequenceSpace.WeightedLp.ext fun x ↦ by
        simp [SequenceSpace.WeightedLp.ofForallMulLe_apply, SequenceSpace.WeightedLp.add_apply,
          rvTransferFun, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ SequenceSpace.WeightedLp.ext fun x ↦ by
        simp only [SequenceSpace.WeightedLp.ofForallMulLe_apply, RingHom.id_apply,
          SequenceSpace.WeightedLp.smul_apply, rvTransferFun, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring }
    (‖z‖ * branchingSup sys.branchingConst₀ sys.branchingConst₁ κ)
    (fun f ↦ by
      have hM := branchingSup_nonneg sys.branchingConst₀_nonneg sys.branchingConst₁_nonneg hκ₀.le
      refine norm_weightedLInf_le _ (by positivity) fun x ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, SequenceSpace.WeightedLp.ofForallMulLe_apply]
      exact rvTransferFun_unif_bound sys hθ₀ hθ₁ hκ₀ hκ₁ z f x)

/-- Coordinate evaluation of `rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z f`. -/
@[simp] theorem rvTransferOp_apply (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (z : ℂ) (f : WeightedLInf (sys.weight_pos hθ₀ hκ₀)) (x : sys.State) :
    rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z f x = ∑ r : sys.Ext x, z * f (sys.step x r) := by
  simp only [rvTransferOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    SequenceSpace.WeightedLp.ofForallMulLe_apply, rvTransferFun]

/-- Operator norm bound `‖T_z‖ ≤ ‖z‖ M(κ)` for all `0 < θ < 1` and `0 < κ < 1`. -/
theorem norm_rvTransferOp_le (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (z : ℂ) :
    ‖rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z‖ ≤
      ‖z‖ * branchingSup sys.branchingConst₀ sys.branchingConst₁ κ := by
  have hM := branchingSup_nonneg sys.branchingConst₀_nonneg sys.branchingConst₁_nonneg hκ₀.le
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- **Lemma `lem:Tvz-bounded` (first part)**: for every `0 < θ < 1` and `0 < κ < 1`, there exists
`r₀ > 0` such that `‖T_z‖ ≤ 1` for all `‖z‖ ≤ r₀`. -/
theorem exists_radius_norm_rvTransferOp_le (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ z : ℂ, ‖z‖ ≤ r₀ →
      ‖rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z‖ ≤ 1 := by
  let M : ℝ := branchingSup sys.branchingConst₀ sys.branchingConst₁ κ
  have hM : 0 ≤ M :=
    branchingSup_nonneg sys.branchingConst₀_nonneg sys.branchingConst₁_nonneg hκ₀.le
  refine ⟨1 / (M + 1), by positivity, fun z hz ↦ ?_⟩
  calc
    ‖rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z‖ ≤ ‖z‖ * M :=
      norm_rvTransferOp_le sys hθ₀ hθ₁ hκ₀ hκ₁ z
    _ ≤ (1 / (M + 1)) * M := by gcongr
    _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith

/-- **Lemma `lem:Tvz-bounded` (second part)**: for every `0 < θ < 1`, there exist `0 < κ < 1`
and `r₀ ≥ 1` such that `‖T_z‖ ≤ 1` for all `‖z‖ ≤ r₀` (and in particular `‖T_1‖ ≤ 1`). -/
theorem exists_kappa_norm_rvTransferOp_le (sys : RightVisibleSystem) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ (κ r₀ : ℝ) (hκ₀ : 0 < κ) (hκ₁ : κ < 1),
      1 ≤ r₀ ∧ ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z‖ ≤ 1 := by
  have hC₀ := sys.branchingConst₀_nonneg
  have hC₁ := sys.branchingConst₁_nonneg
  let B : ℝ := sys.branchingConst₀ + sys.branchingConst₁ + 1
  have hB_pos : 0 < B := by positivity
  let κ : ℝ := 1 / (2 * B)
  have hκ₀ : 0 < κ := by positivity
  have hκ_half : κ ≤ 1 / 2 := by
    dsimp [κ, B]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hκ₁ : κ < 1 := lt_of_le_of_lt hκ_half (by norm_num)
  refine ⟨κ, 1, hκ₀, hκ₁, le_rfl, fun z hz ↦ ?_⟩
  calc
    ‖rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z‖
        ≤ ‖z‖ * branchingSup sys.branchingConst₀ sys.branchingConst₁ κ :=
          norm_rvTransferOp_le sys hθ₀ hθ₁ hκ₀ hκ₁ z
    _ ≤ 1 * ((sys.branchingConst₀ + sys.branchingConst₁) * κ) := by
          have hsup := branchingSup_le_mul_of_le_half hC₀ hC₁ hκ₀ hκ_half
          have hnonneg : 0 ≤ branchingSup sys.branchingConst₀ sys.branchingConst₁ κ :=
            branchingSup_nonneg hC₀ hC₁ hκ₀.le
          gcongr
    _ ≤ 1 * (B * κ) := by
          have hleB : sys.branchingConst₀ + sys.branchingConst₁ ≤ B := by dsimp [B]; linarith
          gcongr
    _ ≤ 1 := by
          have hmul : B * κ = 1 / 2 := by dsimp [κ]; field_simp [hB_pos.ne']
          linarith

end TransferOperator

section QuasiCompactness

/-- Pointwise weighted norm bound for `x ↦ if sys.length x ≤ C then f x else 0`. -/
theorem coreProj_pointwise_bound (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hκ₀ : 0 < κ) (C : ℕ) (f : WeightedLInf (sys.weight_pos hθ₀ hκ₀))
    (x : sys.State) :
    (sys.weight θ κ x)⁻¹ * ‖if sys.length x ≤ C then f x else 0‖ ≤ ‖f‖ := by
  split_ifs with hx
  · exact inv_weight_mul_norm_apply_le f x
  · simp [norm_nonneg f]

/-- Pointwise weighted norm bound for the core truncation written with `invWeight`. -/
theorem coreProj_pointwise_bound_invWeight (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hκ₀ : 0 < κ) (C : ℕ) (f : WeightedLInf (sys.weight_pos hθ₀ hκ₀))
    (x : sys.State) :
    invWeight (sys.weight θ κ) x * ‖if sys.length x ≤ C then f x else 0‖ ≤ ‖f‖ :=
  coreProj_pointwise_bound sys hθ₀ hκ₀ C f x

/-- Core projection `P_C` cutting off states of length `> C` (`sec:quasicompact`). -/
noncomputable def coreProj (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hκ₀ : 0 < κ) (C : ℕ) :
    WeightedLInf (sys.weight_pos hθ₀ hκ₀) →L[ℂ] WeightedLInf (sys.weight_pos hθ₀ hκ₀) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ SequenceSpace.WeightedLp.ofForallMulLe
        (fun x ↦ if sys.length x ≤ C then f x else 0)
        (coreProj_pointwise_bound_invWeight sys hθ₀ hκ₀ C f)
      map_add' := fun f g ↦ SequenceSpace.WeightedLp.ext fun x ↦ by
        simp only [SequenceSpace.WeightedLp.ofForallMulLe_apply,
          SequenceSpace.WeightedLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c f ↦ SequenceSpace.WeightedLp.ext fun x ↦ by
        simp only [SequenceSpace.WeightedLp.ofForallMulLe_apply, RingHom.id_apply,
          SequenceSpace.WeightedLp.smul_apply]
        split_ifs <;> simp }
    1
    (fun f ↦ by
      rw [one_mul]
      refine norm_weightedLInf_le _ (norm_nonneg f) fun x ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, SequenceSpace.WeightedLp.ofForallMulLe_apply]
      exact coreProj_pointwise_bound sys hθ₀ hκ₀ C f x)

/-- Coordinate evaluation of the core projection `coreProj`. -/
@[simp] theorem coreProj_apply (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hκ₀ : 0 < κ) (C : ℕ)
    (f : WeightedLInf (sys.weight_pos hθ₀ hκ₀)) (x : sys.State) :
    coreProj sys hθ₀ hκ₀ C f x = if sys.length x ≤ C then f x else 0 := by
  simp only [coreProj, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    SequenceSpace.WeightedLp.ofForallMulLe_apply]

/-- Tail projection `P_C^> = I - P_C` supported on states of length `> C` (`sec:quasicompact`). -/
noncomputable def tailProj (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hκ₀ : 0 < κ) (C : ℕ) :
    WeightedLInf (sys.weight_pos hθ₀ hκ₀) →L[ℂ] WeightedLInf (sys.weight_pos hθ₀ hκ₀) :=
  ContinuousLinearMap.id ℂ _ - coreProj sys hθ₀ hκ₀ C

/-- Coordinate evaluation of the tail projection `tailProj`. -/
@[simp] theorem tailProj_apply (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hκ₀ : 0 < κ) (C : ℕ)
    (f : WeightedLInf (sys.weight_pos hθ₀ hκ₀)) (x : sys.State) :
    tailProj sys hθ₀ hκ₀ C f x = if C < sys.length x then f x else 0 := by
  simp only [tailProj, sub_apply, ContinuousLinearMap.id_apply,
    SequenceSpace.WeightedLp.sub_apply, coreProj_apply]
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · omega

/-- Operator norm bound `‖P_C^>‖ ≤ 1`. -/
theorem norm_tailProj_le_one (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hκ₀ : 0 < κ) (C : ℕ) :
    ‖tailProj sys hθ₀ hκ₀ C‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  refine norm_weightedLInf_le _ (norm_nonneg f) fun x ↦ ?_
  rw [tailProj_apply]
  split_ifs with hx
  · exact inv_weight_mul_norm_apply_le f x
  · simp [norm_nonneg f]

/-- Tail-tail block `L_{C,z} := P_C^> T_z P_C^>` (`lem:tail`). -/
noncomputable def tailBlock (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (C : ℕ) (z : ℂ) :
    WeightedLInf (sys.weight_pos hθ₀ hκ₀) →L[ℂ] WeightedLInf (sys.weight_pos hθ₀ hκ₀) :=
  (tailProj sys hθ₀ hκ₀ C).comp
    ((rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z).comp (tailProj sys hθ₀ hκ₀ C))

/-- Finite-rank core perturbation `K_{C,z} := T_z - L_{C,z}` (`prop:quasi`). -/
noncomputable def corePerturbation (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (C : ℕ) (z : ℂ) :
    WeightedLInf (sys.weight_pos hθ₀ hκ₀) →L[ℂ] WeightedLInf (sys.weight_pos hθ₀ hκ₀) :=
  rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z - tailBlock sys hθ₀ hθ₁ hκ₀ hκ₁ C z

/-- Decomposition `K_{C,z} = T_z P_C + P_C T_z P_C^>`. -/
theorem corePerturbation_eq_decomp (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (C : ℕ) (z : ℂ) :
    corePerturbation sys hθ₀ hθ₁ hκ₀ hκ₁ C z =
      (rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z).comp (coreProj sys hθ₀ hκ₀ C) +
        (coreProj sys hθ₀ hκ₀ C).comp
          ((rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z).comp (tailProj sys hθ₀ hκ₀ C)) := by
  ext f
  simp only [corePerturbation, tailBlock, tailProj, sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub,
    SequenceSpace.WeightedLp.sub_apply, SequenceSpace.WeightedLp.add_apply]
  ring

/-- Every function in the range of `K_{C,z}` vanishes outside `{x | sys.length x ≤ C + 1}`. -/
theorem corePerturbation_apply_eq_zero_of_gt (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (C : ℕ) (z : ℂ)
    (f : WeightedLInf (sys.weight_pos hθ₀ hκ₀)) {x : sys.State} (hx : C + 1 < sys.length x) :
    corePerturbation sys hθ₀ hθ₁ hκ₀ hκ₁ C z f x = 0 := by
  rw [corePerturbation_eq_decomp]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    SequenceSpace.WeightedLp.add_apply, rvTransferOp_apply, coreProj_apply]
  have hx_not_le_C : ¬ sys.length x ≤ C := by omega
  have hsum_zero :
      (∑ r : sys.Ext x, z * (if sys.length (sys.step x r) ≤ C then f (sys.step x r) else 0)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      have hstep_len := sys.length_step x r
      have hnot : ¬ sys.length (sys.step x r) ≤ C := by omega
      simp [hnot]
  rw [hsum_zero]; simp [hx_not_le_C]

/-- **Proposition `prop:quasi` (finite rank)**: `K_{C,z}` has finite-dimensional range, hence is a
compact operator (`IsCompactOperator`). -/
theorem hasFiniteRange_corePerturbation (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (C : ℕ) (z : ℂ) :
    ((corePerturbation sys hθ₀ hθ₁ hκ₀ hκ₁ C z :
      WeightedLInf (sys.weight_pos hθ₀ hκ₀) →ₗ[ℂ]
        WeightedLInf (sys.weight_pos hθ₀ hκ₀))).HasFiniteRange := by
  classical
  let S : Finset sys.State := (sys.finite_length_le (C + 1)).toFinset
  let gen : Finset (WeightedLInf (sys.weight_pos hθ₀ hκ₀)) :=
    S.image fun x₀ ↦ (c0Single (sys.weight_pos hθ₀ hκ₀) x₀ 1).toWeightedLp
  have hle : LinearMap.range
      (corePerturbation sys hθ₀ hθ₁ hκ₀ hκ₁ C z :
        WeightedLInf (sys.weight_pos hθ₀ hκ₀) →ₗ[ℂ]
          WeightedLInf (sys.weight_pos hθ₀ hκ₀)) ≤
      Submodule.span ℂ (gen : Set (WeightedLInf (sys.weight_pos hθ₀ hκ₀))) := by
    rintro _ ⟨f, rfl⟩
    change corePerturbation sys hθ₀ hθ₁ hκ₀ hκ₁ C z f ∈
      Submodule.span ℂ (gen : Set (WeightedLInf (sys.weight_pos hθ₀ hκ₀)))
    have hrepr : corePerturbation sys hθ₀ hθ₁ hκ₀ hκ₁ C z f =
        ∑ x₀ ∈ S, (corePerturbation sys hθ₀ hθ₁ hκ₀ hκ₁ C z f x₀) •
          (c0Single (sys.weight_pos hθ₀ hκ₀) x₀ 1).toWeightedLp := by
      apply SequenceSpace.WeightedLp.ext; intro x
      rw [SequenceSpace.WeightedLp.sum_apply]
      simp only [SequenceSpace.WeightedLp.smul_apply,
        SequenceSpace.WeightedC0.toWeightedLp_apply, c0Single_apply, smul_eq_mul]
      have hterm : ∀ x₀ ∈ S,
          corePerturbation sys hθ₀ hθ₁ hκ₀ hκ₁ C z f x₀ * (if x = x₀ then (1 : ℂ) else 0) =
          if x₀ = x then corePerturbation sys hθ₀ hθ₁ hκ₀ hκ₁ C z f x₀ else 0 := by
        intro x₀ _
        by_cases hxx₀ : x₀ = x
        · subst hxx₀; simp
        · simp [hxx₀, Ne.symm hxx₀]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hxS : x ∈ S
      · simp [hxS]
      · have hgt : C + 1 < sys.length x := by
          have : ¬ sys.length x ≤ C + 1 := fun hle ↦
            hxS ((sys.finite_length_le (C + 1)).mem_toFinset.mpr hle)
          omega
        simp [hxS, corePerturbation_apply_eq_zero_of_gt sys hθ₀ hθ₁ hκ₀ hκ₁ C z f hgt]
    rw [hrepr]
    exact Submodule.sum_mem _ fun x₀ hx₀ ↦ Submodule.smul_mem _ _ <|
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx₀))
  exact (Submodule.fg_span (Finset.finite_toSet gen)).of_le hle

/-- Compactness of the finite-rank core perturbation `K_{C,z}` (`prop:quasi`). -/
theorem isCompactOperator_corePerturbation (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (C : ℕ) (z : ℂ) :
    IsCompactOperator (corePerturbation sys hθ₀ hθ₁ hκ₀ hκ₁ C z) :=
  (hasFiniteRange_corePerturbation sys hθ₀ hθ₁ hκ₀ hκ₁ C z).isCompactOperator

/-- **Lemma `lem:tail`**: for all `0 < θ < 1` and `0 < κ < 1`, there exists a length cutoff `C`
such that `‖L_{C,z}‖ ≤ 1 / 2 < 1` uniformly for all `‖z‖ ≤ 1`. -/
theorem exists_cutoff_norm_tailBlock_lt_one (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    ∃ C : ℕ, ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖tailBlock sys hθ₀ hθ₁ hκ₀ hκ₁ C z‖ ≤ 1 / 2 ∧
        ‖tailBlock sys hθ₀ hθ₁ hκ₀ hκ₁ C z‖ < 1 := by
  have htends := tendsto_branchingTerm_atTop sys.branchingConst₀ sys.branchingConst₁ hκ₀ hκ₁
  obtain ⟨C, hC⟩ := Metric.tendsto_atTop.mp htends (1 / 2) (by norm_num)
  refine ⟨C, fun z hz ↦ ?_⟩
  have hnorm_le : ‖tailBlock sys hθ₀ hθ₁ hκ₀ hκ₁ C z‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦ ?_
    refine norm_weightedLInf_le _ (by positivity) fun x ↦ ?_
    simp only [tailBlock, ContinuousLinearMap.comp_apply, tailProj_apply]
    split_ifs with hx
    · have hpt : (sys.weight θ κ x)⁻¹ *
          ‖rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z (tailProj sys hθ₀ hκ₀ C f) x‖ ≤
          ‖z‖ * branchingTerm sys.branchingConst₀ sys.branchingConst₁ κ (sys.length x) *
            ‖tailProj sys hθ₀ hκ₀ C f‖ := by
        rw [rvTransferOp_apply]
        exact rvTransferFun_pointwise_bound sys hθ₀ hθ₁ hκ₀ z (tailProj sys hθ₀ hκ₀ C f) x
      have htg : ‖tailProj sys hθ₀ hκ₀ C f‖ ≤ ‖f‖ := by
        simpa using (ContinuousLinearMap.le_opNorm (tailProj sys hθ₀ hκ₀ C) f).trans
          (mul_le_mul_of_nonneg_right (norm_tailProj_le_one sys hθ₀ hκ₀ C) (norm_nonneg f))
      have hnn := branchingTerm_nonneg sys.branchingConst₀_nonneg sys.branchingConst₁_nonneg
        hκ₀.le (sys.length x)
      have hsmall :
          branchingTerm sys.branchingConst₀ sys.branchingConst₁ κ (sys.length x) ≤ 1 / 2 := by
        have hdist := hC (sys.length x) (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
        exact hdist.le
      calc
        (sys.weight θ κ x)⁻¹ * ‖rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z (tailProj sys hθ₀ hκ₀ C f) x‖
            ≤ ‖z‖ * branchingTerm sys.branchingConst₀ sys.branchingConst₁ κ (sys.length x) *
                ‖tailProj sys hθ₀ hκ₀ C f‖ := hpt
        _ ≤ 1 * (1 / 2) * ‖f‖ := by gcongr
        _ = 1 / 2 * ‖f‖ := by ring
    · simp [norm_nonneg f]
  exact ⟨hnorm_le, lt_of_le_of_lt hnorm_le (by norm_num)⟩

/-- **Proposition `prop:quasi` (essential spectral radius and quasi-compactness)**: whenever
`‖L_{C,z}‖ < 1`, `T_z` is quasi-compact (`T_z.IsQuasiCompactOperator`) and its essential spectral
radius is bounded by `‖L_{C,z}‖ < 1`. -/
theorem essentialSpectralRadiusReal_rvTransferOp_le (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (C : ℕ) (z : ℂ) :
    (rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z).essentialSpectralRadiusReal ≤
      ‖tailBlock sys hθ₀ hθ₁ hκ₀ hκ₁ C z‖ := by
  have hdecomp : rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z =
      tailBlock sys hθ₀ hθ₁ hκ₀ hκ₁ C z +
        corePerturbation sys hθ₀ hθ₁ hκ₀ hκ₁ C z := by simp [corePerturbation]
  rw [hdecomp, ContinuousLinearMap.essentialSpectralRadiusReal_add_of_isCompactOperator _
    (isCompactOperator_corePerturbation sys hθ₀ hθ₁ hκ₀ hκ₁ C z)]
  exact ContinuousLinearMap.essentialSpectralRadiusReal_le_opNorm _

/-- **Proposition `prop:quasi` (quasi-compactness)**: for all `0 < θ < 1`, `0 < κ < 1`, and
`‖z‖ ≤ 1`, the transfer operator `T_z` is quasi-compact. -/
theorem isQuasiCompactOperator_rvTransferOp (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z).IsQuasiCompactOperator := by
  obtain ⟨C, hC⟩ := exists_cutoff_norm_tailBlock_lt_one sys hθ₀ hθ₁ hκ₀ hκ₁
  exact ContinuousLinearMap.IsQuasiCompactOperator.of_le_lt_one
    (essentialSpectralRadiusReal_rvTransferOp_le sys hθ₀ hθ₁ hκ₀ hκ₁ C z) (hC z hz).2

end QuasiCompactness

section Witness

/-- Concrete "all permutations" right-visible growth system (`rem:noncontinuous-count`), with
states `Σ n : ℕ, Equiv.Perm (Fin n)`, zero complexity, and `n + 1` legal right insertions at
length `n`. -/
noncomputable def allPermGrowthSystem : RightVisibleSystem where
  State := Σ n : ℕ, Equiv.Perm (Fin n)
  root := ⟨0, 1⟩
  length x := x.1
  complexity := fun _ ↦ 0
  Ext x := Fin (x.1 + 1)
  step x r := ⟨x.1 + 1, rightInsert x.2 r⟩
  finite_length_le L :=
    Set.Finite.ofFinset ((Finset.range (L + 1)).sigma fun _ ↦ Finset.univ) fun x ↦ by simp
  length_step _ _ := rfl
  complexity_le_step _ _ := le_rfl
  branchingConst₀ := 1
  branchingConst₁ := 1
  branchingConst₀_nonneg := zero_le_one
  branchingConst₁_nonneg := zero_le_one
  card_ext_le x := by simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, one_mul]; linarith

/-- Non-degeneracy witness for `RightVisibleSystem`: `allPermGrowthSystem` exhibits strict linear
branching (`3` admissible extensions at length `2`) and a non-zero transfer operator `T_1` for all
`0 < θ < 1` and `0 < κ < 1`. -/
theorem rightVisibleSystem_witness {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    ∃ x : allPermGrowthSystem.State,
      allPermGrowthSystem.length x = 2 ∧
        Fintype.card (allPermGrowthSystem.Ext x) = 3 ∧
        rvTransferOp allPermGrowthSystem hθ₀ hθ₁ hκ₀ hκ₁ 1 ≠ 0 := by
  refine ⟨⟨2, 1⟩, rfl, Fintype.card_fin 3, fun hop ↦ ?_⟩
  let y := allPermGrowthSystem.step allPermGrowthSystem.root (0 : Fin 1)
  let f : WeightedLInf (allPermGrowthSystem.weight_pos hθ₀ hκ₀) :=
    (c0Single (allPermGrowthSystem.weight_pos hθ₀ hκ₀) y 1).toWeightedLp
  have heval : rvTransferOp allPermGrowthSystem hθ₀ hθ₁ hκ₀ hκ₁ 1 f
      allPermGrowthSystem.root = 1 := by
    rw [rvTransferOp_apply]
    change ∑ r : Fin 1, (1 : ℂ) * f (allPermGrowthSystem.step allPermGrowthSystem.root r) = 1
    rw [Finset.univ_unique, Finset.sum_singleton]
    simp [f, y, SequenceSpace.WeightedC0.toWeightedLp_apply, c0Single_apply]
  have hzero : rvTransferOp allPermGrowthSystem hθ₀ hθ₁ hκ₀ hκ₁ 1 f
      allPermGrowthSystem.root = 0 := by rw [hop]; simp
  rw [heval] at hzero
  exact one_ne_zero hzero

/-- **Remark `rem:noncontinuous-count`**: for any right-visible growth system admitting states of
arbitrarily large length and any `0 < θ < 1`, `0 < κ < 1`, there is no continuous linear functional
`Λ` on `ℓ¹(X, w)` evaluating to `1` on every Dirac point mass `δ_x`. -/
theorem not_exists_continuous_counting_functional (sys : RightVisibleSystem)
    (hunb : ∀ N : ℕ, ∃ x : sys.State, N ≤ sys.length x) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    ¬ ∃ Λ : StrongDual ℂ (WeightedL1 (sys.weight_pos hθ₀ hκ₀)),
      ∀ x : sys.State, Λ (dirac (sys.weight_pos hθ₀ hκ₀) x) = 1 := by
  rintro ⟨Λ, hΛ⟩
  have hbound : ∀ N : ℕ, (1 : ℝ) ≤ ‖Λ‖ * κ ^ N := by
    intro N
    obtain ⟨x, hx⟩ := hunb N
    have hθ_pow : θ ^ sys.complexity x ≤ 1 := pow_le_one₀ hθ₀.le hθ₁.le
    have hN_le : N ≤ sys.length x ^ 2 :=
      hx.trans ((Nat.le_mul_self (sys.length x)).trans_eq (sq (sys.length x)).symm)
    have hκ_pow : κ ^ (sys.length x ^ 2) ≤ κ ^ N :=
      pow_le_pow_of_le_one hκ₀.le hκ₁.le hN_le
    have hw_le : sys.weight θ κ x ≤ κ ^ N := by
      calc
        sys.weight θ κ x = θ ^ sys.complexity x * κ ^ (sys.length x ^ 2) := rfl
        _ ≤ 1 * κ ^ N := mul_le_mul hθ_pow hκ_pow (pow_nonneg hκ₀.le _) zero_le_one
        _ = κ ^ N := one_mul _
    calc
      (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖Λ (dirac (sys.weight_pos hθ₀ hκ₀) x)‖ := by rw [hΛ x]
      _ ≤ ‖Λ‖ * ‖dirac (sys.weight_pos hθ₀ hκ₀) x‖ := Λ.le_opNorm _
      _ = ‖Λ‖ * sys.weight θ κ x := by rw [norm_dirac]
      _ ≤ ‖Λ‖ * κ ^ N := mul_le_mul_of_nonneg_left hw_le (norm_nonneg Λ)
  have htend : Tendsto (fun N : ℕ ↦ ‖Λ‖ * κ ^ N) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ‖Λ‖)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hκ₀.le hκ₁)
    rwa [mul_zero] at h
  have hle0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound
  norm_num at hle0

/-- **Remark `rem:noncontinuous-count` (all permutations)**: on `allPermGrowthSystem`, no
continuous linear functional on `ℓ¹(X, w)` evaluates to `1` on every Dirac point mass `δ_x` for
any `0 < θ < 1` and `0 < κ < 1`. -/
theorem not_exists_continuous_counting_functional_allPerm {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    ¬ ∃ Λ : StrongDual ℂ (WeightedL1 (allPermGrowthSystem.weight_pos hθ₀ hκ₀)),
      ∀ x : allPermGrowthSystem.State,
        Λ (dirac (allPermGrowthSystem.weight_pos hθ₀ hκ₀) x) = 1 :=
  not_exists_continuous_counting_functional allPermGrowthSystem
    (fun N ↦ ⟨⟨N, 1⟩, le_rfl⟩) hθ₀ hθ₁ hκ₀ hκ₁

end Witness

end Papers.arxiv_2511_06118
