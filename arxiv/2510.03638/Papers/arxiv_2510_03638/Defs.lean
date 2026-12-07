module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Liu, Lisang Ding, Stanley Osher,
   Wotao Yin, "Expressive Power of Implicit Models: Rich Equilibria and Test-Time Scaling",
   arXiv:2510.03638 (v4), https://arxiv.org/abs/2510.03638. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Core Definitions: Implicit Operators, Picard Iteration, and Regularity

This module formalizes the foundational definitions and motivating constructions from Sections 1
and 2 of Jialin Liu, Lisang Ding, Stanley Osher, and Wotao Yin, *"Expressive Power of Implicit
Models: Rich Equilibria and Test-Time Scaling"* (`arXiv:2510.03638v4`):

* `implicitIterate`: Picard fixed-point iteration `y_{t+1}(x) = G(y_t(x), x)`
  (`eq:implicit-iterate`), together with first-iterate Lipschitz equivalence and asymptotic
  difference-quotient scaling.
* `naiveImplicitOp`: the averaging implicit operator `G(y, x) = (1 - η) y + η F(x)` (`eq:naive`),
  whose `x`-Lipschitzness on `X` is equivalent to global Lipschitzness of `F` on `X`.
* Equivalence bridges between Definition 2.1 (`def:lip`) and Assumption 2.2 (`asmp:f`) and
  canonical `LipschitzOnWith`, `ContractingWith`, and `LocallyLipschitzOn` predicates on
  `EuclideanSpace ℝ (Fin d)` (`lipschitzOnWith_iff_norm_sub_le`,
  `contractingWith_iff_norm_sub_le`, `locallyLipschitzOn_iff_forall_ball_pos`).
* `IsRegularImplicitOp`: Definition 2.3 (`def:regular-g`) of a regular implicit operator, together
  with Banach fixed-point existence and uniqueness (`implicitFixedPoint`), geometric iterate
  convergence (`tendsto_implicitIterate_implicitFixedPoint`), and global/local Lipschitz bounds
  for all finite iterates.
* `recipStepOp`: the singularity-free implicit update `G(y, x) = y - η(x)(x y - 1)` realizing
  `1 / x` via iteration, with closed-form iterates, derivative scaling, and verified regularity.

## Source correspondence

* Section 1 (`eq:implicit-iterate`): `implicitIterate`, `lipschitzOnWith_implicitIterate_one_iff`,
  `tendsto_norm_implicitIterate_sub_div`.
* Section 2 (`eq:naive`, `def:lip`, `asmp:f`, `def:regular-g`): `naiveImplicitOp`,
  `lipschitzModulus`, `IsLocallyLipschitzTarget`, `IsRegularImplicitOp`,
  `isRegularImplicitOp_iff_linearGrowth_and_pos_contraction`, `implicitFixedPoint`, `recipStepOp`,
  `isRegularImplicitOp_recipEuclideanOp`.
-/

@[expose] public section

open Filter Topology Metric Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_03638

/-! ### 1. Picard Iteration (`eq:implicit-iterate`) -/

/-- Picard fixed-point iteration `y_0(x) = y₀`, `y_{t+1}(x) = G(y_t(x), x)`. -/
def implicitIterate {Y X : Type*} (G : Y → X → Y) (y₀ : Y) (x : X) : ℕ → Y
  | 0 => y₀
  | t + 1 => G (implicitIterate G y₀ x t) x

@[simp]
theorem implicitIterate_zero {Y X : Type*} (G : Y → X → Y) (y₀ : Y) (x : X) :
    implicitIterate G y₀ x 0 = y₀ :=
  rfl

@[simp]
theorem implicitIterate_succ {Y X : Type*} (G : Y → X → Y) (y₀ : Y) (x : X) (t : ℕ) :
    implicitIterate G y₀ x (t + 1) = G (implicitIterate G y₀ x t) x :=
  rfl

theorem implicitIterate_one {Y X : Type*} (G : Y → X → Y) (y₀ : Y) (x : X) :
    implicitIterate G y₀ x 1 = G y₀ x :=
  rfl

/-- `implicitIterate G y₀ x t` coincides with `t`-fold function iteration of `y ↦ G y x`. -/
theorem implicitIterate_eq_iterate {Y X : Type*} (G : Y → X → Y) (y₀ : Y) (x : X) (t : ℕ) :
    implicitIterate G y₀ x t = (fun y ↦ G y x)^[t] y₀ := by
  induction t with
  | zero => rfl
  | succ t ih => simp [Function.iterate_succ_apply', ih]

/-- Starting at a fixed point `yStar` of `y ↦ G y x` leaves every Picard iterate at `yStar`. -/
theorem implicitIterate_of_fixedPt {Y X : Type*} {G : Y → X → Y} {yStar : Y} {x : X}
    (h : G yStar x = yStar) (t : ℕ) :
    implicitIterate G yStar x t = yStar := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih, h]

/-- First-iterate Lipschitz identity (`y₁(x) = G(y₀, x)`): the first iterate has the exact same
Lipschitz moduli on `S` as `x ↦ G y₀ x`. -/
theorem lipschitzOnWith_implicitIterate_one_iff {Y X : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] (G : Y → X → Y) (y₀ : Y) (S : Set X) (L : ℝ≥0) :
    LipschitzOnWith L (fun x ↦ implicitIterate G y₀ x 1) S ↔
      LipschitzOnWith L (fun x ↦ G y₀ x) S :=
  Iff.rfl

/-- Asymptotic secant-slope identity: whenever `y_t(x) → F(x)` and `y_t(x') → F(x')` as
`t → ∞`, the finite-iterate difference quotient converges to `‖F x - F x'‖ / ‖x - x'‖`. -/
theorem tendsto_norm_implicitIterate_sub_div {Y X : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {G : Y → X → Y} {F : X → Y} {y₀ : Y} {x x' : X}
    (hx : Tendsto (implicitIterate G y₀ x) atTop (𝓝 (F x)))
    (hx' : Tendsto (implicitIterate G y₀ x') atTop (𝓝 (F x'))) :
    Tendsto (fun t ↦ ‖implicitIterate G y₀ x t - implicitIterate G y₀ x' t‖ / ‖x - x'‖)
      atTop (𝓝 (‖F x - F x'‖ / ‖x - x'‖)) :=
  (hx.sub hx').norm.div_const ‖x - x'‖

/-! ### 2. Naive Implicit Operator (`eq:naive`) -/

/-- The naive averaging implicit operator `G(y, x) = (1 - η) • y + η • F(x)`. -/
def naiveImplicitOp {Y X : Type*} [AddCommGroup Y] [Module ℝ Y]
    (η : ℝ) (F : X → Y) (y : Y) (x : X) : Y :=
  (1 - η) • y + η • F x

@[simp]
theorem naiveImplicitOp_apply {Y X : Type*} [AddCommGroup Y] [Module ℝ Y]
    (η : ℝ) (F : X → Y) (y : Y) (x : X) :
    naiveImplicitOp η F y x = (1 - η) • y + η • F x :=
  rfl

theorem naiveImplicitOp_one {Y X : Type*} [AddCommGroup Y] [Module ℝ Y]
    (F : X → Y) (y : Y) (x : X) :
    naiveImplicitOp 1 F y x = F x := by
  simp

theorem implicitIterate_naiveImplicitOp_one {Y X : Type*} [AddCommGroup Y] [Module ℝ Y]
    (F : X → Y) (y₀ : Y) (x : X) (t : ℕ) :
    implicitIterate (naiveImplicitOp 1 F) y₀ x (t + 1) = F x := by
  simp

/-- Exact error geometric progression `y_t(x) - F(x) = (1 - η)^t • (y₀ - F(x))` for
`naiveImplicitOp η F`. -/
theorem implicitIterate_naiveImplicitOp_sub {Y X : Type*} [AddCommGroup Y] [Module ℝ Y]
    (η : ℝ) (F : X → Y) (y₀ : Y) (x : X) (t : ℕ) :
    implicitIterate (naiveImplicitOp η F) y₀ x t - F x = (1 - η) ^ t • (y₀ - F x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      implicitIterate (naiveImplicitOp η F) y₀ x (t + 1) - F x
          = (1 - η) • implicitIterate (naiveImplicitOp η F) y₀ x t + η • F x - F x := rfl
      _ = (1 - η) • (implicitIterate (naiveImplicitOp η F) y₀ x t - F x) := by
        simp only [smul_sub, sub_smul, one_smul]
        abel
      _ = (1 - η) ^ (t + 1) • (y₀ - F x) := by
        rw [ih, smul_smul, pow_succ']

/-- For `0 < η ≤ 1`, `y ↦ naiveImplicitOp η F y x` is `(1 - η)`-contractive (`0`-contractive at
`η = 1`). -/
theorem contractingWith_naiveImplicitOp {Y X : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) (F : X → Y) (x : X) :
    ContractingWith (Real.toNNReal (1 - η)) (fun y ↦ naiveImplicitOp η F y x) := by
  have hnonneg : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  · rw [← NNReal.coe_lt_one, Real.coe_toNNReal _ hnonneg]
    linarith
  · rw [Real.coe_toNNReal _ hnonneg, dist_eq_norm, dist_eq_norm]
    have hsub : naiveImplicitOp η F y₁ x - naiveImplicitOp η F y₂ x = (1 - η) • (y₁ - y₂) := by
      simp only [naiveImplicitOp_apply, smul_sub]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hnonneg]

/-- For `0 < η ≤ 1`, Picard iterates of `naiveImplicitOp η F` converge to `F x` from any `y₀`. -/
theorem tendsto_implicitIterate_naiveImplicitOp {Y X : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) (F : X → Y) (y₀ : Y) (x : X) :
    Tendsto (implicitIterate (naiveImplicitOp η F) y₀ x) atTop (𝓝 (F x)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  simp_rw [implicitIterate_naiveImplicitOp_sub]
  have hpow : Tendsto (fun t : ℕ ↦ (1 - η) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  simpa using hpow.smul_const (y₀ - F x)

/-- Why the naive implicit operator offers no regularity gain: for `η ≠ 0` and any `y`,
`x ↦ naiveImplicitOp η F y x` is globally Lipschitz on `S` iff `F` itself is globally Lipschitz
on `S`. -/
theorem exists_lipschitzOnWith_naiveImplicitOp_iff {Y X : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {η : ℝ} (hη : η ≠ 0) (F : X → Y) (y : Y) (S : Set X) :
    (∃ L : ℝ≥0, LipschitzOnWith L (fun x ↦ naiveImplicitOp η F y x) S) ↔
      ∃ L : ℝ≥0, LipschitzOnWith L F S := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨‖η⁻¹‖₊ * L, LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    have hF : F x₁ - F x₂ = η⁻¹ • (naiveImplicitOp η F y x₁ - naiveImplicitOp η F y x₂) := by
      simp only [naiveImplicitOp_apply, add_sub_add_left_eq_sub, ← smul_sub, smul_smul,
        inv_mul_cancel₀ hη, one_smul]
    rw [dist_eq_norm, hF, norm_smul, ← dist_eq_norm, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL.dist_le_mul x₁ hx₁ x₂ hx₂) (norm_nonneg _)
  · rintro ⟨L, hL⟩
    refine ⟨‖η‖₊ * L, LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    have hG : naiveImplicitOp η F y x₁ - naiveImplicitOp η F y x₂ = η • (F x₁ - F x₂) := by
      simp only [naiveImplicitOp_apply, add_sub_add_left_eq_sub, ← smul_sub]
    rw [dist_eq_norm, hG, norm_smul, ← dist_eq_norm, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL.dist_le_mul x₁ hx₁ x₂ hx₂) (norm_nonneg _)

/-! ### 3. Definition 2.1 (`def:lip`) and Assumption 2.2 (`asmp:f`) Bridges -/

/-- Norm characterization of `LipschitzOnWith` between seminormed spaces. -/
theorem lipschitzOnWith_iff_norm_sub_le {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {L : ℝ≥0} {Q : E → F} {S : Set E} :
    LipschitzOnWith L Q S ↔ ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖Q x₁ - Q x₂‖ ≤ (L : ℝ) * ‖x₁ - x₂‖ := by
  simp [lipschitzOnWith_iff_dist_le_mul, dist_eq_norm]

/-- Exact Lipschitz modulus `Lip(Q)` on `S`, defined as the infimum in `ℝ≥0∞` of all Lipschitz
constants `L : ℝ≥0` of `Q` on `S`. -/
noncomputable def lipschitzModulus {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (S : Set E) (Q : E → F) : ℝ≥0∞ :=
  sInf (Set.image (fun L : ℝ≥0 ↦ (L : ℝ≥0∞)) {L : ℝ≥0 | LipschitzOnWith L Q S})

/-- First-iterate Lipschitz modulus identity equating `lipschitzModulus S` of
`x ↦ implicitIterate G y₀ x 1` and `x ↦ G y₀ x`. -/
@[simp]
theorem lipschitzModulus_implicitIterate_one {Y X : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (G : Y → X → Y) (y₀ : Y) (S : Set X) :
    lipschitzModulus S (fun x ↦ implicitIterate G y₀ x 1) =
      lipschitzModulus S (fun x ↦ G y₀ x) :=
  rfl

/-- Equivalence between existence of an `ℝ≥0` Lipschitz constant and existence of a strictly
positive real Lipschitz constant `L > 0`. -/
theorem exists_lipschitzOnWith_iff_exists_pos {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {Q : E → F} {S : Set E} :
    (∃ L : ℝ≥0, LipschitzOnWith L Q S) ↔
      ∃ L : ℝ, 0 < L ∧ ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖Q x₁ - Q x₂‖ ≤ L * ‖x₁ - x₂‖ := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨(L : ℝ) + 1, by positivity, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    calc
      ‖Q x₁ - Q x₂‖ ≤ (L : ℝ) * ‖x₁ - x₂‖ :=
        lipschitzOnWith_iff_norm_sub_le.mp hL x₁ hx₁ x₂ hx₂
      _ ≤ ((L : ℝ) + 1) * ‖x₁ - x₂‖ := by
        gcongr
        linarith
  · rintro ⟨L, _, hL⟩
    exact ⟨Real.toNNReal L, LipschitzOnWith.of_dist_le' fun x₁ hx₁ x₂ hx₂ ↦ by
      simpa only [dist_eq_norm] using hL x₁ hx₁ x₂ hx₂⟩

/-- Norm characterization of `ContractingWith` on a normed additive commutative group. -/
theorem contractingWith_iff_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    {K : ℝ≥0} {f : E → E} :
    ContractingWith K f ↔ (K : ℝ) < 1 ∧ ∀ y₁ y₂ : E, ‖f y₁ - f y₂‖ ≤ (K : ℝ) * ‖y₁ - y₂‖ := by
  simp [ContractingWith, lipschitzWith_iff_dist_le_mul, dist_eq_norm]

/-- Open-ball characterization of `LocallyLipschitzOn` on a pseudometric space. -/
theorem locallyLipschitzOn_iff_forall_ball {E F : Type*}
    [PseudoMetricSpace E] [PseudoEMetricSpace F] {S : Set E} {Q : E → F} :
    LocallyLipschitzOn S Q ↔
      ∀ x ∈ S, ∃ δ > 0, ∃ L : ℝ≥0, LipschitzOnWith L Q (S ∩ Metric.ball x δ) := by
  constructor
  · intro hQ x hx
    obtain ⟨L, t, ht, hLt⟩ := hQ hx
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp ht
    exact ⟨δ, hδ, L, hLt.mono (by simpa [Set.inter_comm] using hball)⟩
  · intro hQ x hx
    obtain ⟨δ, hδ, L, hL⟩ := hQ x hx
    exact ⟨L, S ∩ Metric.ball x δ,
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)), hL⟩

/-- Open-ball and strictly positive real local Lipschitz constant characterization of
`LocallyLipschitzOn` between seminormed spaces. -/
theorem locallyLipschitzOn_iff_forall_ball_pos {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {S : Set E} {Q : E → F} :
    LocallyLipschitzOn S Q ↔
      ∀ x ∈ S, ∃ δ > 0, ∃ L : ℝ, 0 < L ∧
        ∀ x₁ ∈ S ∩ Metric.ball x δ, ∀ x₂ ∈ S ∩ Metric.ball x δ,
          ‖Q x₁ - Q x₂‖ ≤ L * ‖x₁ - x₂‖ := by
  rw [locallyLipschitzOn_iff_forall_ball]
  congrm ∀ x ∈ S, ∃ δ > 0, ?_
  exact exists_lipschitzOnWith_iff_exists_pos

/-- Predicate expressing that a target mapping `F : ℝ^d → ℝ^n` is locally Lipschitz on `X`. -/
def IsLocallyLipschitzTarget {d n : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) : Prop :=
  LocallyLipschitzOn X F

@[simp]
theorem isLocallyLipschitzTarget_iff {d n : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    IsLocallyLipschitzTarget X F ↔ LocallyLipschitzOn X F :=
  Iff.rfl

/-! ### 4. Regular Implicit Operators — Definition 2.3 (`def:regular-g`) -/

/-- An implicit operator `G : ℝ^n → ℝ^d → ℝ^n` is *regular* on `X ⊆ ℝ^d` if:
1. (`exists_lipschitz_x`) for every fixed `y ∈ ℝ^n`, `x ↦ G y x` is globally Lipschitz on `X` with
   a Lipschitz modulus `L₁ + L₂ * ‖y‖₊` growing at most linearly in `‖y‖`; and
2. (`exists_contraction_y`) there exists a continuous contraction modulus `μ : ℝ^d → ℝ` on `X`
   with `0 ≤ μ x < 1` such that `y ↦ G y x` is `μ x`-contractive on `ℝ^n` for every `x ∈ X`. -/
structure IsRegularImplicitOp {d n : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    Prop where
  exists_lipschitz_x : ∃ L₁ L₂ : ℝ≥0, ∀ y : EuclideanSpace ℝ (Fin n),
    LipschitzOnWith (L₁ + L₂ * ‖y‖₊) (fun x ↦ G y x) X
  exists_contraction_y : ∃ μ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContinuousOn μ X ∧
    (∀ x ∈ X, 0 ≤ μ x ∧ μ x < 1) ∧
    (∀ x ∈ X, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ‖G y₁ x - G y₂ x‖ ≤ μ x * ‖y₁ - y₂‖)

theorem isRegularImplicitOp_iff {d n : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} :
    IsRegularImplicitOp X G ↔
      (∃ L₁ L₂ : ℝ≥0, ∀ y : EuclideanSpace ℝ (Fin n),
        LipschitzOnWith (L₁ + L₂ * ‖y‖₊) (fun x ↦ G y x) X) ∧
      (∃ μ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContinuousOn μ X ∧
        (∀ x ∈ X, 0 ≤ μ x ∧ μ x < 1) ∧
        (∀ x ∈ X, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ‖G y₁ x - G y₂ x‖ ≤ μ x * ‖y₁ - y₂‖)) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Equivalence between `IsRegularImplicitOp X G` and pointwise Lipschitz constants
`L(y) ≤ C₁ + C₂ ‖y‖` paired with a strictly positive continuous contraction factor `μ(x) ∈ (0, 1)`.
-/
theorem isRegularImplicitOp_iff_linearGrowth_and_pos_contraction {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} :
    IsRegularImplicitOp X G ↔
      (∃ L : EuclideanSpace ℝ (Fin n) → ℝ≥0,
        (∀ y, LipschitzOnWith (L y) (fun x ↦ G y x) X) ∧
        ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ y, (L y : ℝ) ≤ C₁ + C₂ * ‖y‖) ∧
      (∃ μ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContinuousOn μ X ∧
        (∀ x ∈ X, 0 < μ x ∧ μ x < 1) ∧
        (∀ x ∈ X, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ‖G y₁ x - G y₂ x‖ ≤ μ x * ‖y₁ - y₂‖)) := by
  constructor
  · rintro ⟨⟨L₁, L₂, hL⟩, ⟨μ₀, hμ₀_cont, hμ₀_bdd, hμ₀_lip⟩⟩
    refine ⟨⟨fun y ↦ L₁ + L₂ * ‖y‖₊, hL, L₁, L₂, L₁.coe_nonneg, L₂.coe_nonneg, fun y ↦ ?_⟩,
      ⟨fun x ↦ (μ₀ x + 1) / 2, (hμ₀_cont.add continuousOn_const).div_const 2,
        fun x hx ↦ ⟨by linarith [(hμ₀_bdd x hx).1], by linarith [(hμ₀_bdd x hx).2]⟩,
        fun x hx y₁ y₂ ↦ ?_⟩⟩
    · simp
    · calc
        ‖G y₁ x - G y₂ x‖ ≤ μ₀ x * ‖y₁ - y₂‖ := hμ₀_lip x hx y₁ y₂
        _ ≤ (μ₀ x + 1) / 2 * ‖y₁ - y₂‖ := by
          gcongr
          linarith [(hμ₀_bdd x hx).2]
  · rintro ⟨⟨L, hL, C₁, C₂, hC₁, hC₂, hLin⟩, ⟨μ, hμ_cont, hμ_bdd, hμ_lip⟩⟩
    refine ⟨⟨Real.toNNReal C₁, Real.toNNReal C₂, fun y ↦ (hL y).weaken ?_⟩,
      ⟨μ, hμ_cont, fun x hx ↦ ⟨(hμ_bdd x hx).1.le, (hμ_bdd x hx).2⟩, hμ_lip⟩⟩
    rw [← NNReal.coe_le_coe]
    simp [Real.coe_toNNReal C₁ hC₁, Real.coe_toNNReal C₂ hC₂, hLin y]

/-- Restricting a regular implicit operator to a subset `X' ⊆ X` preserves regularity. -/
theorem IsRegularImplicitOp.mono {d n : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) (hsub : X' ⊆ X) :
    IsRegularImplicitOp X' G := by
  obtain ⟨⟨L₁, L₂, hL⟩, ⟨μ, hμ_cont, hμ_bdd, hμ_lip⟩⟩ := hG
  exact ⟨⟨L₁, L₂, fun y ↦ (hL y).mono hsub⟩,
    ⟨μ, hμ_cont.mono hsub, fun x hx ↦ hμ_bdd x (hsub hx), fun x hx ↦ hμ_lip x (hsub hx)⟩⟩

/-- Constructor for `IsRegularImplicitOp` when `x ↦ G y x` has a uniform `y`-independent Lipschitz
constant `L` on `X`. -/
theorem IsRegularImplicitOp.of_uniform_lipschitz_x {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (L : ℝ≥0) (hLx : ∀ y : EuclideanSpace ℝ (Fin n), LipschitzOnWith L (fun x ↦ G y x) X)
    (hCy : ∃ μ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContinuousOn μ X ∧
      (∀ x ∈ X, 0 ≤ μ x ∧ μ x < 1) ∧
      (∀ x ∈ X, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ‖G y₁ x - G y₂ x‖ ≤ μ x * ‖y₁ - y₂‖)) :
    IsRegularImplicitOp X G :=
  ⟨⟨L, 0, fun y ↦ by simpa using hLx y⟩, hCy⟩

/-- Constructor for `IsRegularImplicitOp` when `x ↦ G y x` is uniformly `L`-Lipschitz on `X` and
`y ↦ G y x` is uniformly `K`-contractive (`K < 1`) across `X`. -/
theorem IsRegularImplicitOp.of_uniform {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (L K : ℝ≥0) (hK : (K : ℝ) < 1)
    (hLx : ∀ y : EuclideanSpace ℝ (Fin n), LipschitzOnWith L (fun x ↦ G y x) X)
    (hCy : ∀ x ∈ X, ContractingWith K (fun y ↦ G y x)) :
    IsRegularImplicitOp X G :=
  IsRegularImplicitOp.of_uniform_lipschitz_x L hLx
    ⟨fun _ ↦ (K : ℝ), continuousOn_const,
      fun _ _ ↦ ⟨K.coe_nonneg, hK⟩,
      fun x hx y₁ y₂ ↦ (contractingWith_iff_norm_sub_le.mp (hCy x hx)).2 y₁ y₂⟩

/-- For every `x ∈ X`, a regular implicit operator is a strict contraction in `y`. -/
theorem IsRegularImplicitOp.exists_contractingWith {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    ∃ K : ℝ≥0, ContractingWith K (fun y ↦ G y x) := by
  obtain ⟨μ, _, hμ_bdd, hμ_lip⟩ := hG.exists_contraction_y
  refine ⟨Real.toNNReal (μ x), ?_⟩
  rw [contractingWith_iff_norm_sub_le, Real.coe_toNNReal _ (hμ_bdd x hx).1]
  exact ⟨(hμ_bdd x hx).2, hμ_lip x hx⟩

/-- The unique Banach fixed-point mapping `y_*(x)` associated to a regular implicit operator `G`
on `X` (extended by `0` outside `X`). -/
noncomputable def implicitFixedPoint {d n : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if hx : x ∈ X then
    (hG.exists_contractingWith hx).choose_spec.fixedPoint (fun y ↦ G y x)
  else
    0

/-- For every `x ∈ X`, `implicitFixedPoint hG x` is a fixed point of `y ↦ G y x`. -/
theorem implicitFixedPoint_eq {d n : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    G (implicitFixedPoint hG x) x = implicitFixedPoint hG x := by
  simp only [implicitFixedPoint, dite_eq_left_of_eq_true (eq_true hx)]
  exact (hG.exists_contractingWith hx).choose_spec.fixedPoint_isFixedPt

theorem isFixedPt_implicitFixedPoint {d n : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    Function.IsFixedPt (fun y ↦ G y x) (implicitFixedPoint hG x) :=
  implicitFixedPoint_eq hG hx

/-- Uniqueness of the fixed point of `y ↦ G y x` for `x ∈ X`. -/
theorem eq_implicitFixedPoint_of_fixedPt {d n : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X)
    {y : EuclideanSpace ℝ (Fin n)} (hy : G y x = y) :
    y = implicitFixedPoint hG x := by
  simp only [implicitFixedPoint, dite_eq_left_of_eq_true (eq_true hx)]
  exact (hG.exists_contractingWith hx).choose_spec.fixedPoint_unique hy

theorem fixedPt_iff_eq_implicitFixedPoint {d n : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X)
    {y : EuclideanSpace ℝ (Fin n)} :
    G y x = y ↔ y = implicitFixedPoint hG x :=
  ⟨eq_implicitFixedPoint_of_fixedPt hG hx, fun hy ↦ hy ▸ implicitFixedPoint_eq hG hx⟩

/-- Banach global convergence: for every `x ∈ X` and every initial state `y₀ ∈ ℝ^n`, the Picard
iterates `implicitIterate G y₀ x t` converge to `implicitFixedPoint hG x` as `t → ∞`. -/
theorem tendsto_implicitIterate_implicitFixedPoint {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (implicitIterate G y₀ x) atTop (𝓝 (implicitFixedPoint hG x)) := by
  rw [show implicitIterate G y₀ x = fun t ↦ (fun y ↦ G y x)^[t] y₀ from
    funext (implicitIterate_eq_iterate G y₀ x)]
  rw [implicitFixedPoint, dite_eq_left_of_eq_true (eq_true hx)]
  exact (hG.exists_contractingWith hx).choose_spec.tendsto_iterate_fixedPoint y₀

/-- Geometric a priori error bound for `implicitIterate` when `y ↦ G y x` has contraction factor
`μ ∈ [0, 1)`. -/
theorem norm_implicitIterate_sub_implicitFixedPoint_le {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X)
    {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hcontr : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ‖G y₁ x - G y₂ x‖ ≤ μ * ‖y₁ - y₂‖)
    (y₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖implicitIterate G y₀ x t - implicitFixedPoint hG x‖ ≤
      ‖y₀ - G y₀ x‖ * μ ^ t / (1 - μ) := by
  have hK : ContractingWith (Real.toNNReal μ) (fun y ↦ G y x) := by
    rw [contractingWith_iff_norm_sub_le (E := EuclideanSpace ℝ (Fin n)),
      Real.coe_toNNReal _ hμ₀]
    exact ⟨hμ₁, hcontr⟩
  have hfp : hK.fixedPoint (fun y ↦ G y x) = implicitFixedPoint hG x :=
    eq_implicitFixedPoint_of_fixedPt hG hx hK.fixedPoint_isFixedPt
  have hapriori := hK.apriori_dist_iterate_fixedPoint_le y₀ t
  simpa only [implicitIterate_eq_iterate, hfp, dist_eq_norm, Real.coe_toNNReal _ hμ₀]
    using hapriori

/-- The `0`-th iterate `x ↦ y₀` is `0`-Lipschitz on any domain `X`. -/
theorem lipschitzOnWith_implicitIterate_zero {d n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    LipschitzOnWith 0 (fun x ↦ implicitIterate G y₀ x 0) X :=
  LipschitzWith.const y₀ |>.lipschitzOnWith

/-- For any regular implicit operator `G` on any domain `X` (bounded or unbounded), the first
Picard iterate `x ↦ implicitIterate G y₀ x 1` is globally Lipschitz on `X`. -/
theorem IsRegularImplicitOp.exists_lipschitzOnWith_implicitIterate_one {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) (y₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x ↦ implicitIterate G y₀ x 1) X := by
  obtain ⟨L₁, L₂, hL⟩ := hG.exists_lipschitz_x
  exact ⟨L₁ + L₂ * ‖y₀‖₊, hL y₀⟩

/-- On any bounded domain `X`, every finite Picard iterate `x ↦ implicitIterate G y₀ x t` of a
regular implicit operator is globally Lipschitz and norm-bounded on `X` (even when the equilibrium
map `implicitFixedPoint hG` has singularities at the boundary of `X`). -/
theorem IsRegularImplicitOp.exists_lipschitzOnWith_implicitIterate_of_isBounded {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) (hX : Bornology.IsBounded X)
    (y₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ∃ (K : ℝ≥0) (M : ℝ), 0 ≤ M ∧
      LipschitzOnWith K (fun x ↦ implicitIterate G y₀ x t) X ∧
      (∀ x ∈ X, ‖implicitIterate G y₀ x t‖ ≤ M) := by
  obtain ⟨L₁, L₂, hLx⟩ := hG.exists_lipschitz_x
  obtain ⟨μ, _, hμ_bdd, hμ_lip⟩ := hG.exists_contraction_y
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hX
  induction t with
  | zero =>
    exact ⟨0, ‖y₀‖, norm_nonneg _, LipschitzWith.const y₀ |>.lipschitzOnWith,
      fun _ _ ↦ le_rfl⟩
  | succ t ih =>
    obtain ⟨Kt, Mt, hMt_nonneg, hKt, hMt⟩ := ih
    let Knext : ℝ≥0 := Kt + L₁ + L₂ * Real.toNNReal Mt
    have hLip_next : LipschitzOnWith Knext (fun x ↦ implicitIterate G y₀ x (t + 1)) X := by
      refine lipschitzOnWith_iff_norm_sub_le.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
      calc
        ‖G (implicitIterate G y₀ x₁ t) x₁ - G (implicitIterate G y₀ x₂ t) x₂‖
            ≤ ‖G (implicitIterate G y₀ x₁ t) x₁ - G (implicitIterate G y₀ x₂ t) x₁‖ +
              ‖G (implicitIterate G y₀ x₂ t) x₁ - G (implicitIterate G y₀ x₂ t) x₂‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ μ x₁ * ‖implicitIterate G y₀ x₁ t - implicitIterate G y₀ x₂ t‖ +
              ((L₁ + L₂ * ‖implicitIterate G y₀ x₂ t‖₊ : ℝ≥0) : ℝ) * ‖x₁ - x₂‖ := by
          gcongr
          · exact hμ_lip x₁ hx₁ _ _
          · exact lipschitzOnWith_iff_norm_sub_le.mp (hLx _) x₁ hx₁ x₂ hx₂
        _ ≤ 1 * ((Kt : ℝ) * ‖x₁ - x₂‖) +
              ((L₁ : ℝ) + (L₂ : ℝ) * Mt) * ‖x₁ - x₂‖ := by
          have hμ₁ : μ x₁ ≤ 1 := (hμ_bdd x₁ hx₁).2.le
          have hKt_le := lipschitzOnWith_iff_norm_sub_le.mp hKt x₁ hx₁ x₂ hx₂
          have hterm₁ : μ x₁ * ‖implicitIterate G y₀ x₁ t - implicitIterate G y₀ x₂ t‖ ≤
              1 * ((Kt : ℝ) * ‖x₁ - x₂‖) :=
            mul_le_mul hμ₁ hKt_le (norm_nonneg _) zero_le_one
          have hterm₂ : ((L₁ + L₂ * ‖implicitIterate G y₀ x₂ t‖₊ : ℝ≥0) : ℝ) * ‖x₁ - x₂‖ ≤
              ((L₁ : ℝ) + (L₂ : ℝ) * Mt) * ‖x₁ - x₂‖ := by
            push_cast
            gcongr
            exact hMt x₂ hx₂
          exact add_le_add hterm₁ hterm₂
        _ = (Knext : ℝ) * ‖x₁ - x₂‖ := by
          simp only [Knext, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal Mt hMt_nonneg]
          ring
    rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨Knext, 0, le_rfl, hLip_next, fun _ hx ↦ False.elim hx⟩
    · have hD_nonneg : 0 ≤ D := (dist_nonneg (x := x₀) (y := x₀)).trans (hD hx₀ hx₀)
      refine ⟨Knext, ‖implicitIterate G y₀ x₀ (t + 1)‖ + (Knext : ℝ) * D, by positivity,
        hLip_next, fun x hx ↦ ?_⟩
      calc
        ‖implicitIterate G y₀ x (t + 1)‖
            ≤ ‖implicitIterate G y₀ x₀ (t + 1)‖ +
              ‖implicitIterate G y₀ x (t + 1) - implicitIterate G y₀ x₀ (t + 1)‖ := by
          simpa [sub_eq_add_neg, add_comm] using
            norm_add_le (implicitIterate G y₀ x₀ (t + 1))
              (implicitIterate G y₀ x (t + 1) - implicitIterate G y₀ x₀ (t + 1))
        _ ≤ ‖implicitIterate G y₀ x₀ (t + 1)‖ + (Knext : ℝ) * ‖x - x₀‖ := by
          gcongr
          exact lipschitzOnWith_iff_norm_sub_le.mp hLip_next x hx x₀ hx₀
        _ ≤ ‖implicitIterate G y₀ x₀ (t + 1)‖ + (Knext : ℝ) * D := by
          gcongr
          simpa [dist_eq_norm] using hD hx hx₀

/-- On any (possibly unbounded) domain `X`, every finite Picard iterate `implicitIterate G y₀ · t`
of a regular implicit operator is locally Lipschitz on `X`. -/
theorem IsRegularImplicitOp.locallyLipschitzOn_implicitIterate {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) (y₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    LocallyLipschitzOn X (fun x ↦ implicitIterate G y₀ x t) := by
  rw [locallyLipschitzOn_iff_forall_ball]
  intro x hx
  have hball_bdd : Bornology.IsBounded (X ∩ Metric.ball x 1) :=
    Metric.isBounded_ball.subset Set.inter_subset_right
  obtain ⟨K, _, _, hK, _⟩ :=
    (hG.mono Set.inter_subset_left).exists_lipschitzOnWith_implicitIterate_of_isBounded
      hball_bdd y₀ t
  exact ⟨1, zero_lt_one, K, hK⟩

/-! ### 5. Illustrative `1 / x` Implicit Operator (`recipStepOp`) -/

/-- The singularity-free implicit update `G(y, x) = y - η(x) (x y - 1)` solving `x y - 1 = 0`.
-/
def recipStepOp (η : ℝ → ℝ) (y x : ℝ) : ℝ :=
  y - η x * (x * y - 1)

@[simp]
theorem recipStepOp_apply (η : ℝ → ℝ) (y x : ℝ) :
    recipStepOp η y x = y - η x * (x * y - 1) :=
  rfl

/-- One-step error contraction identity `G(y, x) - x⁻¹ = (1 - x η(x)) (y - x⁻¹)` for `x ≠ 0`. -/
theorem recipStepOp_sub_inv (η : ℝ → ℝ) (y : ℝ) {x : ℝ} (hx : x ≠ 0) :
    recipStepOp η y x - x⁻¹ = (1 - x * η x) * (y - x⁻¹) := by
  simp only [recipStepOp_apply]
  field_simp [hx]
  ring

/-- Closed-form `t`-step error `y_t(x) - x⁻¹ = (1 - x η(x))^t (y₀ - x⁻¹)` for `x ≠ 0`. -/
theorem implicitIterate_recipStepOp_sub_inv (η : ℝ → ℝ) (y₀ : ℝ) {x : ℝ} (hx : x ≠ 0) (t : ℕ) :
    implicitIterate (recipStepOp η) y₀ x t - x⁻¹ = (1 - x * η x) ^ t * (y₀ - x⁻¹) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [implicitIterate_succ, recipStepOp_sub_inv η _ hx, ih, pow_succ']
    ring

/-- Closed-form `t`-th Picard iterate from `y₀ = 0`:
`y_t(x) = (1 - (1 - x η(x))^t) * x⁻¹` for `x ≠ 0`. -/
theorem implicitIterate_recipStepOp_zero (η : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) (t : ℕ) :
    implicitIterate (recipStepOp η) 0 x t = (1 - (1 - x * η x) ^ t) * x⁻¹ := by
  have h := implicitIterate_recipStepOp_sub_inv η 0 hx t
  linarith

/-- Whenever `x ≠ 0` and `|1 - x η(x)| < 1`, Picard iterates of `recipStepOp η` converge to `x⁻¹`
from every initial guess `y₀ : ℝ`. -/
theorem tendsto_implicitIterate_recipStepOp {η : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hcontr : |1 - x * η x| < 1) (y₀ : ℝ) :
    Tendsto (implicitIterate (recipStepOp η) y₀ x) atTop (𝓝 x⁻¹) := by
  rw [← tendsto_sub_nhds_zero_iff]
  simp_rw [implicitIterate_recipStepOp_sub_inv η y₀ hx]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hcontr).mul_const (y₀ - x⁻¹)

/-- Exact derivative of the `t`-th Picard iterate `y_t(x) = (1 - (1 - η x)^t) / x` for constant
step size `η` at `x ≠ 0` (`t ≥ 1`), showing smoothness of each finite iterate and convergence of
slopes `y_t'(x) → -1 / x^2` as `t → ∞` when `|1 - η x| < 1`. -/
theorem hasDerivAt_implicitIterate_recipStepOp_const (η : ℝ) {x : ℝ} (hx : x ≠ 0)
    {t : ℕ} (ht : 1 ≤ t) :
    HasDerivAt (fun z ↦ implicitIterate (recipStepOp (fun _ ↦ η)) 0 z t)
      ((↑t * η * x * (1 - η * x) ^ (t - 1) - (1 - (1 - η * x) ^ t)) / x ^ 2) x := by
  have hcongr : (fun z ↦ implicitIterate (recipStepOp (fun _ ↦ η)) 0 z t) =ᶠ[𝓝 x]
      fun z ↦ (1 - (1 - z * η) ^ t) * z⁻¹ := by
    filter_upwards [eventually_ne_nhds hx] with z hz
    exact implicitIterate_recipStepOp_zero (fun _ ↦ η) hz t
  refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
  have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z * η) (-η) x := by
    simpa using (hasDerivAt_id x |>.mul_const η).const_sub 1
  have h2 : HasDerivAt (fun z : ℝ ↦ 1 - (1 - z * η) ^ t)
      (↑t * η * (1 - η * x) ^ (t - 1)) x := by
    convert (h1.pow t).const_sub 1 using 1
    ring
  have h3 := h2.mul (hasDerivAt_inv hx)
  convert h3 using 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel]
  field_simp [hx]
  ring

/-- For `0 < η < 1` and `x ∈ (0, 1]`, the finite-iterate derivatives `y_t'(x)` converge to the
singular target derivative `-1 / x^2` as `t → ∞`. -/
theorem tendsto_deriv_implicitIterate_recipStepOp_const {η x : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hx₀ : 0 < x) (hx₁ : x ≤ 1) :
    Tendsto
      (fun t : ℕ ↦ ((↑t * η * x * (1 - η * x) ^ (t - 1) - (1 - (1 - η * x) ^ t)) / x ^ 2))
      atTop (𝓝 (-(1 / x ^ 2))) := by
  set r : ℝ := 1 - η * x
  have hr₀ : 0 < r := by
    have : η * x ≤ η * 1 := mul_le_mul_of_nonneg_left hx₁ hη₀.le
    linarith
  have hr₁ : r < 1 := by
    have : 0 < η * x := mul_pos hη₀ hx₀
    linarith
  have hpow : Tendsto (fun t : ℕ ↦ r ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁
  have hlinpow : Tendsto (fun t : ℕ ↦ (t : ℝ) * r ^ t) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hr₀.le hr₁
  have hterm₁ : Tendsto (fun t : ℕ ↦ ↑t * η * x * r ^ (t - 1)) atTop (𝓝 0) := by
    have hshift : (fun t : ℕ ↦ ↑t * η * x * r ^ (t - 1)) =ᶠ[atTop]
        fun t : ℕ ↦ (η * x * r⁻¹) * ((t : ℝ) * r ^ t) := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hr₀.ne']
    rw [tendsto_congr' hshift]
    simpa using hlinpow.const_mul (η * x * r⁻¹)
  have hnum : Tendsto (fun t : ℕ ↦ ↑t * η * x * r ^ (t - 1) - (1 - r ^ t))
      atTop (𝓝 (-1)) := by
    simpa using hterm₁.sub (tendsto_const_nhds.sub hpow)
  simpa [neg_div] using hnum.div_const (x ^ 2)

/-- Lifting `recipStepOp` with constant step `0 < η < 1` to `EuclideanSpace ℝ (Fin 1)` on
`(0, 1]`. -/
noncomputable def recipEuclideanOp (η : ℝ)
    (y x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ recipStepOp (fun _ ↦ η) (y 0) (x 0)

/-- For `0 < η < 1`, the Euclidean scalar update `recipEuclideanOp η` (`G(y, x) = y - η(x y - 1)`)
is a regular implicit operator on `{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioc 0 1}`. -/
theorem isRegularImplicitOp_recipEuclideanOp {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    IsRegularImplicitOp {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioc 0 1}
      (recipEuclideanOp η) := by
  have hnorm1 : ∀ a : ℝ,
      ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ a)‖ = |a| := by
    intro a
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  refine ⟨⟨0, Real.toNNReal η, fun y ↦ ?_⟩,
    ⟨fun x ↦ 1 - η * x 0, ?_, ?_, ?_⟩⟩
  · refine lipschitzOnWith_iff_norm_sub_le.mpr fun x₁ _ x₂ _ ↦ ?_
    have hdiff : recipEuclideanOp η y x₁ - recipEuclideanOp η y x₂ =
        (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ -η * y 0 * (x₁ 0 - x₂ 0)) := by
      ext i
      fin_cases i
      simp only [recipEuclideanOp, PiLp.sub_apply, EuclideanSpace.equiv,
        PiLp.coe_symm_continuousLinearEquiv, recipStepOp_apply]
      ring
    rw [hdiff, hnorm1, abs_mul, abs_mul, abs_neg, abs_of_pos hη₀]
    have hy : |y 0| = ‖y‖ := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    have hx : |x₁ 0 - x₂ 0| = ‖x₁ - x₂‖ := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    rw [hy, hx]
    simp [Real.coe_toNNReal _ hη₀.le]
  · exact continuousOn_const.sub (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).continuousOn
  · rintro x ⟨hx₀, hx₁⟩
    have hle : η * x 0 ≤ η * 1 := mul_le_mul_of_nonneg_left hx₁ hη₀.le
    have hpos : 0 < η * x 0 := mul_pos hη₀ hx₀
    exact ⟨by linarith, by linarith⟩
  · rintro x ⟨hx₀, hx₁⟩ y₁ y₂
    have hdiff : recipEuclideanOp η y₁ x - recipEuclideanOp η y₂ x =
        (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (1 - η * x 0) * (y₁ 0 - y₂ 0)) := by
      ext i
      fin_cases i
      simp only [recipEuclideanOp, PiLp.sub_apply, EuclideanSpace.equiv,
        PiLp.coe_symm_continuousLinearEquiv, recipStepOp_apply]
      ring
    have hle : η * x 0 ≤ η * 1 := mul_le_mul_of_nonneg_left hx₁ hη₀.le
    have hnonneg : 0 ≤ 1 - η * x 0 := by linarith
    rw [hdiff, hnorm1, abs_mul, abs_of_nonneg hnonneg]
    have hy : |y₁ 0 - y₂ 0| = ‖y₁ - y₂‖ := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    rw [hy]

/-- The reciprocal map `x ↦ 1 / x` on `(0, 1]` is *not* globally Lipschitz, witnessing the strict
separation between `IsRegularImplicitOp` update complexity and equilibrium complexity. -/
theorem not_exists_lipschitzOnWith_inv_Ioc :
    ¬ ∃ L : ℝ≥0, LipschitzOnWith L
      (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (x 0)⁻¹))
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioc 0 1} := by
  rintro ⟨L, hL⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((L : ℝ) + 1)
  have hm_pos : (0 : ℝ) < m + 2 := by positivity
  let x₁ : EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ ((m : ℝ) + 2)⁻¹)
  let x₂ : EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (2 * ((m : ℝ) + 2))⁻¹)
  have hx₁0 : x₁ 0 = ((m : ℝ) + 2)⁻¹ := by simp [x₁]
  have hx₂0 : x₂ 0 = (2 * ((m : ℝ) + 2))⁻¹ := by simp [x₂]
  have hx₁ : x₁ ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioc 0 1} := by
    simp only [Set.mem_ofPred_eq, hx₁0, Set.mem_Ioc]
    exact ⟨inv_pos.mpr hm_pos, inv_le_one_of_one_le₀ (by linarith)⟩
  have hx₂ : x₂ ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioc 0 1} := by
    simp only [Set.mem_ofPred_eq, hx₂0, Set.mem_Ioc]
    exact ⟨inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ (by linarith)⟩
  have hineq := lipschitzOnWith_iff_norm_sub_le.mp hL x₁ hx₁ x₂ hx₂
  have hcoord :
      |(x₁ 0)⁻¹ - (x₂ 0)⁻¹| ≤ (L : ℝ) * |x₁ 0 - x₂ 0| := by
    simpa [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using hineq
  rw [hx₁0, hx₂0, inv_inv, inv_inv] at hcoord
  have hleft : |((m : ℝ) + 2) - 2 * ((m : ℝ) + 2)| = (m : ℝ) + 2 := by
    rw [show ((m : ℝ) + 2) - 2 * ((m : ℝ) + 2) = -((m : ℝ) + 2) by ring, abs_neg,
      abs_of_pos hm_pos]
  have hright : |((m : ℝ) + 2)⁻¹ - (2 * ((m : ℝ) + 2))⁻¹| = (2 * ((m : ℝ) + 2))⁻¹ := by
    have hdiff : ((m : ℝ) + 2)⁻¹ - (2 * ((m : ℝ) + 2))⁻¹ = (2 * ((m : ℝ) + 2))⁻¹ := by
      field_simp [hm_pos.ne']
      ring
    rw [hdiff, abs_of_pos (by positivity)]
  rw [hleft, hright] at hcoord
  have hmul : 2 * ((m : ℝ) + 2) ^ 2 ≤ (L : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hcoord (by positivity : 0 ≤ 2 * ((m : ℝ) + 2))
    have hcancel : (L : ℝ) * (2 * ((m : ℝ) + 2))⁻¹ * (2 * ((m : ℝ) + 2)) = (L : ℝ) := by
      field_simp [hm_pos.ne']
    nlinarith
  have hm_ge : (m : ℝ) < 2 * ((m : ℝ) + 2) ^ 2 := by nlinarith
  linarith

end Papers.arxiv_2510_03638
