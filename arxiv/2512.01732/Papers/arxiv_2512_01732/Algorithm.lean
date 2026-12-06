module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Huang, Jinming Xu, Jiming Chen, Karl
   Henrik Johansson, "Beyond Scaffold: A Unified Spatio-Temporal Gradient Tracking Method",
   arXiv:2512.01732 (v1), https://arxiv.org/abs/2512.01732v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01732.NetworkDefs

/-!
# Spatio-Temporal Gradient Tracking (ST-GT) Algorithm and Algebraic Invariants

Formalization of the Spatio-Temporal Gradient Tracking (`ST-GT`) update rules (`IsSTGTSeq`),
constructive trajectory recursion (`stgtStep`, `stgtPair`, `stgtX`, `stgtY`), residual quantities
(`noiseSum`, `upsilon`, `driftSum`), and exact deterministic algebraic round invariants for Yan
Huang, Jinming Xu, Jiming Chen, and Karl Henrik Johansson, *Beyond Scaffold: A Unified
Spatio-Temporal Gradient Tracking Method* (`arXiv:2512.01732v1`).
-/

public section

open Filter Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2512_01732

open Matrix (IsBalancedConsensus agentMean completeConsensus)
open Optimization (consensusVec)

/-! ### 1. The ST-GT Algorithm and Constructive Trajectory -/

section STGTAlgorithm

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spatio-Temporal Gradient Tracking (`ST-GT`) trajectory predicate. -/
@[expose] def IsSTGTSeq (τ : ℕ) (γ : ℝ) (W : ℕ → Matrix ι ι ℝ)
    (X Y G : ℕ → PiLp 2 fun _ : ι ↦ E) : Prop :=
  Y 0 = G 0 ∧
  (∀ r t, t + 1 < τ →
    X (r * τ + t + 1) = X (r * τ + t) - γ • Y (r * τ + t) ∧
    Y (r * τ + t + 1) = Y (r * τ + t) + G (r * τ + t + 1) - G (r * τ + t)) ∧
  (∀ r, let Z := (γ * (τ : ℝ))⁻¹ • (X (r * τ) - X (r * τ + τ - 1) + γ • Y (r * τ + τ - 1))
    X ((r + 1) * τ) = Matrix.kronIdMap (W r) (X (r * τ) - ((τ : ℝ) * γ) • Z) ∧
    Y ((r + 1) * τ) = Matrix.kronIdMap (W r) Z + G ((r + 1) * τ) -
      (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t))

/-- Definitional formula for `IsSTGTSeq`. -/
theorem isSTGTSeq_def (τ : ℕ) (γ : ℝ) (W : ℕ → Matrix ι ι ℝ)
    (X Y G : ℕ → PiLp 2 fun _ : ι ↦ E) :
    IsSTGTSeq τ γ W X Y G = (Y 0 = G 0 ∧
      (∀ r t, t + 1 < τ →
        X (r * τ + t + 1) = X (r * τ + t) - γ • Y (r * τ + t) ∧
        Y (r * τ + t + 1) = Y (r * τ + t) + G (r * τ + t + 1) - G (r * τ + t)) ∧
      (∀ r, let Z := (γ * (τ : ℝ))⁻¹ • (X (r * τ) - X (r * τ + τ - 1) + γ • Y (r * τ + τ - 1))
        X ((r + 1) * τ) = Matrix.kronIdMap (W r) (X (r * τ) - ((τ : ℝ) * γ) • Z) ∧
        Y ((r + 1) * τ) = Matrix.kronIdMap (W r) Z + G ((r + 1) * τ) -
          (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t))) := rfl

/-- Characterization of `IsSTGTSeq`. -/
@[simp, grind =] theorem isSTGTSeq_iff {τ : ℕ} {γ : ℝ} {W : ℕ → Matrix ι ι ℝ}
    {X Y G : ℕ → PiLp 2 fun _ : ι ↦ E} :
    IsSTGTSeq τ γ W X Y G ↔ Y 0 = G 0 ∧
      (∀ r t, t + 1 < τ →
        X (r * τ + t + 1) = X (r * τ + t) - γ • Y (r * τ + t) ∧
        Y (r * τ + t + 1) = Y (r * τ + t) + G (r * τ + t + 1) - G (r * τ + t)) ∧
      (∀ r, let Z := (γ * (τ : ℝ))⁻¹ • (X (r * τ) - X (r * τ + τ - 1) + γ • Y (r * τ + τ - 1))
        X ((r + 1) * τ) = Matrix.kronIdMap (W r) (X (r * τ) - ((τ : ℝ) * γ) • Z) ∧
        Y ((r + 1) * τ) = Matrix.kronIdMap (W r) Z + G ((r + 1) * τ) -
          (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t)) := Iff.rfl

/-- Initial equality `Y 0 = G 0` for an `ST-GT` sequence. -/
theorem IsSTGTSeq.init_eq {τ : ℕ} {γ : ℝ} {W : ℕ → Matrix ι ι ℝ}
    {X Y G : ℕ → PiLp 2 fun _ : ι ↦ E} (h : IsSTGTSeq τ γ W X Y G) : Y 0 = G 0 := h.1

/-- Local update relation within round `r` for an `ST-GT` sequence. -/
theorem IsSTGTSeq.local_step {τ : ℕ} {γ : ℝ} {W : ℕ → Matrix ι ι ℝ}
    {X Y G : ℕ → PiLp 2 fun _ : ι ↦ E} (h : IsSTGTSeq τ γ W X Y G)
    {r t : ℕ} (ht : t + 1 < τ) :
    X (r * τ + t + 1) = X (r * τ + t) - γ • Y (r * τ + t) ∧
      Y (r * τ + t + 1) = Y (r * τ + t) + G (r * τ + t + 1) - G (r * τ + t) :=
  h.2.1 r t ht

/-- Communication-round boundary update for an `ST-GT` sequence. -/
theorem IsSTGTSeq.round_step {τ : ℕ} {γ : ℝ} {W : ℕ → Matrix ι ι ℝ}
    {X Y G : ℕ → PiLp 2 fun _ : ι ↦ E} (h : IsSTGTSeq τ γ W X Y G) (r : ℕ) :
    let Z := (γ * (τ : ℝ))⁻¹ • (X (r * τ) - X (r * τ + τ - 1) + γ • Y (r * τ + τ - 1))
    X ((r + 1) * τ) = Matrix.kronIdMap (W r) (X (r * τ) - ((τ : ℝ) * γ) • Z) ∧
      Y ((r + 1) * τ) = Matrix.kronIdMap (W r) Z + G ((r + 1) * τ) -
        (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t) :=
  h.2.2 r

/-- One transition step of the constructive `ST-GT` recursion from iteration `k` to `k + 1`. -/
@[expose] noncomputable def stgtStep (τ : ℕ) (γ : ℝ) (W : ℕ → Matrix ι ι ℝ)
    (G : ℕ → PiLp 2 fun _ : ι ↦ E) (k : ℕ)
    (prev roundStart : (PiLp 2 fun _ : ι ↦ E) × (PiLp 2 fun _ : ι ↦ E)) :
    (PiLp 2 fun _ : ι ↦ E) × (PiLp 2 fun _ : ι ↦ E) :=
  if (k + 1) % τ = 0 then
    let r := k / τ; let Z := (γ * (τ : ℝ))⁻¹ • (roundStart.1 - prev.1 + γ • prev.2)
    (Matrix.kronIdMap (W r) (roundStart.1 - ((τ : ℝ) * γ) • Z),
     Matrix.kronIdMap (W r) Z + G (k + 1) - (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t))
  else (prev.1 - γ • prev.2, prev.2 + G (k + 1) - G k)

/-- Definitional formula for `stgtStep`. -/
theorem stgtStep_def (τ : ℕ) (γ : ℝ) (W : ℕ → Matrix ι ι ℝ) (G : ℕ → PiLp 2 fun _ : ι ↦ E)
    (k : ℕ) (prev roundStart : (PiLp 2 fun _ : ι ↦ E) × (PiLp 2 fun _ : ι ↦ E)) :
    stgtStep τ γ W G k prev roundStart = if (k + 1) % τ = 0 then
      let r := k / τ; let Z := (γ * (τ : ℝ))⁻¹ • (roundStart.1 - prev.1 + γ • prev.2)
      (Matrix.kronIdMap (W r) (roundStart.1 - ((τ : ℝ) * γ) • Z),
       Matrix.kronIdMap (W r) Z + G (k + 1) - (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t))
    else (prev.1 - γ • prev.2, prev.2 + G (k + 1) - G k) := rfl

/-- Constructive pair recursion `(X_k, Y_k)` for `ST-GT`. -/
noncomputable def stgtPair (τ : ℕ) (γ : ℝ) (W : ℕ → Matrix ι ι ℝ)
    (X₀ : PiLp 2 fun _ : ι ↦ E) (G : ℕ → PiLp 2 fun _ : ι ↦ E) :
    ℕ → (PiLp 2 fun _ : ι ↦ E) × (PiLp 2 fun _ : ι ↦ E)
  | 0 => (X₀, G 0)
  | k + 1 => stgtStep τ γ W G k (stgtPair τ γ W X₀ G k) (stgtPair τ γ W X₀ G (k / τ * τ))
termination_by k => k
decreasing_by
  · exact Nat.lt_succ_self k
  · exact Nat.lt_succ_of_le (Nat.div_mul_le_self k τ)

/-- Constructive `ST-GT` state sequence `X_k` generated from `X₀`, `W`, and `G`. -/
noncomputable def stgtX (τ : ℕ) (γ : ℝ) (W : ℕ → Matrix ι ι ℝ)
    (X₀ : PiLp 2 fun _ : ι ↦ E) (G : ℕ → PiLp 2 fun _ : ι ↦ E) (k : ℕ) :
    PiLp 2 fun _ : ι ↦ E := (stgtPair τ γ W X₀ G k).1

/-- Constructive `ST-GT` gradient-tracking sequence `Y_k` generated from `X₀`, `W`, and `G`. -/
noncomputable def stgtY (τ : ℕ) (γ : ℝ) (W : ℕ → Matrix ι ι ℝ)
    (X₀ : PiLp 2 fun _ : ι ↦ E) (G : ℕ → PiLp 2 fun _ : ι ↦ E) (k : ℕ) :
    PiLp 2 fun _ : ι ↦ E := (stgtPair τ γ W X₀ G k).2

/-- Initial value of `stgtX`. -/
@[simp, grind =] theorem stgtX_zero (τ : ℕ) (γ : ℝ) (W : ℕ → Matrix ι ι ℝ)
    (X₀ : PiLp 2 fun _ : ι ↦ E) (G : ℕ → PiLp 2 fun _ : ι ↦ E) :
    stgtX τ γ W X₀ G 0 = X₀ := by simp [stgtX, stgtPair]

/-- Initial value of `stgtY`. -/
@[simp, grind =] theorem stgtY_zero (τ : ℕ) (γ : ℝ) (W : ℕ → Matrix ι ι ℝ)
    (X₀ : PiLp 2 fun _ : ι ↦ E) (G : ℕ → PiLp 2 fun _ : ι ↦ E) :
    stgtY τ γ W X₀ G 0 = G 0 := by simp [stgtY, stgtPair]

/-- One-step recursion for `(stgtX, stgtY)`. -/
theorem stgtPair_succ (τ : ℕ) (γ : ℝ) (W : ℕ → Matrix ι ι ℝ)
    (X₀ : PiLp 2 fun _ : ι ↦ E) (G : ℕ → PiLp 2 fun _ : ι ↦ E) (k : ℕ) :
    (stgtX τ γ W X₀ G (k + 1), stgtY τ γ W X₀ G (k + 1)) = stgtStep τ γ W G k
      (stgtX τ γ W X₀ G k, stgtY τ γ W X₀ G k)
      (stgtX τ γ W X₀ G (k / τ * τ), stgtY τ γ W X₀ G (k / τ * τ)) := by
  change stgtPair τ γ W X₀ G (k + 1) =
    stgtStep τ γ W G k (stgtPair τ γ W X₀ G k) (stgtPair τ γ W X₀ G (k / τ * τ))
  rw [stgtPair]

/-- The constructive recursion `(stgtX, stgtY)` satisfies `IsSTGTSeq` for every `1 ≤ τ`. -/
theorem isSTGTSeq_stgtRec {τ : ℕ} (hτ : 1 ≤ τ) (γ : ℝ) (W : ℕ → Matrix ι ι ℝ)
    (X₀ : PiLp 2 fun _ : ι ↦ E) (G : ℕ → PiLp 2 fun _ : ι ↦ E) :
    IsSTGTSeq τ γ W (stgtX τ γ W X₀ G) (stgtY τ γ W X₀ G) G := by
  refine isSTGTSeq_iff.mpr ⟨stgtY_zero τ γ W X₀ G, fun r t ht ↦ ?_, fun r ↦ ?_⟩
  · have hmod : (r * τ + t + 1) % τ ≠ 0 := by
      rw [show r * τ + t + 1 = (t + 1) + τ * r by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ht]
      exact Nat.succ_ne_zero t
    have hpair := stgtPair_succ τ γ W X₀ G (r * τ + t)
    rw [stgtStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h hmod] at hpair
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  · have hsucc : r * τ + τ - 1 + 1 = (r + 1) * τ := by rw [Nat.succ_mul]; omega
    have hdiv : (r * τ + τ - 1) / τ = r := by
      have h1 : r * τ + τ - 1 = (τ - 1) + τ * r := by rw [Nat.mul_comm]; omega
      rw [h1, Nat.add_mul_div_left _ _ hτ, Nat.div_eq_of_lt (by omega), zero_add]
    have hmod : (r * τ + τ - 1 + 1) % τ = 0 := by rw [hsucc]; exact Nat.mul_mod_left (r + 1) τ
    have hpair := stgtPair_succ τ γ W X₀ G (r * τ + τ - 1)
    rw [stgtStep_def, ite_eq_left_iff.mpr fun h ↦ absurd hmod h, hsucc, hdiv] at hpair
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

end STGTAlgorithm

/-! ### 2. Residuals and Exact Deterministic Round Algebra -/

section Invariants

section Residuals

variable {ι E : Type*}

/-- Stochastic gradient noise sum within round `r`: `∑ t < τ, (G_{rτ+t} - ∇F(X_{rτ+t}))`. -/
@[expose] def noiseSum [NormedAddCommGroup E] (gradF : ι → E → E)
    (X G : ℕ → PiLp 2 fun _ : ι ↦ E) (r τ : ℕ) : PiLp 2 fun _ : ι ↦ E :=
  ∑ t ∈ Finset.range τ, (G (r * τ + t) - stackedGrad gradF (X (r * τ + t)))

/-- Definitional formula for `noiseSum`. -/
theorem noiseSum_def [NormedAddCommGroup E] (gradF : ι → E → E)
    (X G : ℕ → PiLp 2 fun _ : ι ↦ E) (r τ : ℕ) : noiseSum gradF X G r τ =
      ∑ t ∈ Finset.range τ, (G (r * τ + t) - stackedGrad gradF (X (r * τ + t))) := rfl

/-- Coordinate evaluation of `noiseSum`. -/
@[simp, grind =] theorem noiseSum_apply [NormedAddCommGroup E] (gradF : ι → E → E)
    (X G : ℕ → PiLp 2 fun _ : ι ↦ E) (r τ : ℕ) (i : ι) : noiseSum gradF X G r τ i =
      ∑ t ∈ Finset.range τ, (G (r * τ + t) i - gradF i (X (r * τ + t) i)) := by
  simp [noiseSum_def, WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply, stackedGrad_apply]

variable [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gradient-tracking error `Υ = Y - G - consensusVec ι (globalGrad gradF (agentMean X)) +
stackedGrad gradF (consensusVec ι (agentMean X))`. -/
@[expose] noncomputable def upsilon (gradF : ι → E → E) (X Y G : PiLp 2 fun _ : ι ↦ E) :
    PiLp 2 fun _ : ι ↦ E :=
  Y - G - consensusVec ι (globalGrad gradF (agentMean X)) +
    stackedGrad gradF (consensusVec ι (agentMean X))

/-- Definitional formula for `upsilon`. -/
theorem upsilon_def (gradF : ι → E → E) (X Y G : PiLp 2 fun _ : ι ↦ E) :
    upsilon gradF X Y G = Y - G - consensusVec ι (globalGrad gradF (agentMean X)) +
      stackedGrad gradF (consensusVec ι (agentMean X)) := rfl

/-- Coordinate evaluation for `upsilon`. -/
@[simp, grind =] theorem upsilon_apply (gradF : ι → E → E) (X Y G : PiLp 2 fun _ : ι ↦ E)
    (i : ι) : upsilon gradF X Y G i =
      Y i - G i - globalGrad gradF (agentMean X) + gradF i (agentMean X) := rfl

/-- Local gradient drift sum within round `r`. -/
@[expose] noncomputable def driftSum (gradF : ι → E → E) (X : ℕ → PiLp 2 fun _ : ι ↦ E)
    (r τ : ℕ) : PiLp 2 fun _ : ι ↦ E :=
  ∑ t ∈ Finset.range τ, (stackedGrad gradF (X (r * τ + t)) -
    stackedGrad gradF (consensusVec ι (agentMean (X (r * τ)))))

/-- Definitional formula for `driftSum`. -/
theorem driftSum_def (gradF : ι → E → E) (X : ℕ → PiLp 2 fun _ : ι ↦ E) (r τ : ℕ) :
    driftSum gradF X r τ = ∑ t ∈ Finset.range τ, (stackedGrad gradF (X (r * τ + t)) -
      stackedGrad gradF (consensusVec ι (agentMean (X (r * τ))))) := rfl

/-- Coordinate evaluation of `driftSum`. -/
@[simp, grind =] theorem driftSum_apply (gradF : ι → E → E) (X : ℕ → PiLp 2 fun _ : ι ↦ E)
    (r τ : ℕ) (i : ι) : driftSum gradF X r τ i =
      ∑ t ∈ Finset.range τ, (gradF i (X (r * τ + t) i) - gradF i (agentMean (X (r * τ)))) := by
  simp [driftSum_def, WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply, stackedGrad_apply,
    Optimization.consensusVec_apply]

/-- Mean of `upsilon` vanishes whenever `agentMean (Y k) = agentMean (G k)`. -/
theorem agentMean_upsilon_eq_zero [Nonempty ι] (gradF : ι → E → E)
    (X Y G : ℕ → PiLp 2 fun _ : ι ↦ E) (k : ℕ) (hmean : agentMean (Y k) = agentMean (G k)) :
    agentMean (upsilon gradF (X k) (Y k) (G k)) = 0 := by
  rw [upsilon_def, agentMean_add, agentMean_sub, agentMean_sub, hmean, sub_self, zero_sub,
    Optimization.consensusVec_def, Matrix.agentMean_replicate, agentMean_stackedGrad_consensusVec,
    neg_add_cancel]

end Residuals

section RoundAlgebra

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Consensus-projector representation of `upsilon`. -/
theorem upsilon_eq_sub_add_kronIdMap [DecidableEq ι]
    (gradF : ι → E → E) (X Y G : PiLp 2 fun _ : ι ↦ E) :
    upsilon gradF X Y G = Y - G + Matrix.kronIdMap (Matrix.consensusProjMatrix ι)
      (stackedGrad gradF (consensusVec ι (agentMean X))) := by
  rw [upsilon_def, Matrix.kronIdMap_consensusProjMatrix_eq, ← Optimization.consensusVec_def,
    agentMean_stackedGrad_consensusVec]
  abel

/-- Local gradient-tracking telescoping formula within round `r`. -/
theorem Y_local_eq {τ : ℕ} {γ : ℝ} {W : ℕ → Matrix ι ι ℝ}
    {X Y G : ℕ → PiLp 2 fun _ : ι ↦ E} (hstgt : IsSTGTSeq τ γ W X Y G)
    (r : ℕ) : ∀ t, t < τ → Y (r * τ + t) = Y (r * τ) + G (r * τ + t) - G (r * τ) := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show r * τ + (t + 1) = r * τ + t + 1 by ring, (hstgt.local_step ht).2,
      ih (Nat.lt_of_succ_lt ht)]
    abel

/-- Local iterate accumulation formula within round `r`. -/
theorem X_local_eq {τ : ℕ} {γ : ℝ} {W : ℕ → Matrix ι ι ℝ}
    {X Y G : ℕ → PiLp 2 fun _ : ι ↦ E} (hstgt : IsSTGTSeq τ γ W X Y G)
    (r : ℕ) : ∀ t, t < τ →
      X (r * τ + t) = X (r * τ) - γ • ∑ s ∈ Finset.range t, Y (r * τ + s) := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show r * τ + (t + 1) = r * τ + t + 1 by ring, (hstgt.local_step ht).1,
      ih (Nat.lt_of_succ_lt ht), Finset.sum_range_succ, smul_add]
    abel

/-- Temporal tracker `Z` equals the round average of local tracking variables `Y`. -/
theorem Z_eq_avg_Y {τ : ℕ} (hτ : 1 ≤ τ) {γ : ℝ} (hγ : γ ≠ 0) {W : ℕ → Matrix ι ι ℝ}
    {X Y G : ℕ → PiLp 2 fun _ : ι ↦ E} (hstgt : IsSTGTSeq τ γ W X Y G) (r : ℕ) :
    (γ * (τ : ℝ))⁻¹ • (X (r * τ) - X (r * τ + τ - 1) + γ • Y (r * τ + τ - 1)) =
      (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, Y (r * τ + t) := by
  have hloc := X_local_eq hstgt r (τ - 1) (by omega)
  have hsum : ∑ t ∈ Finset.range τ, Y (r * τ + t) =
      (∑ s ∈ Finset.range (τ - 1), Y (r * τ + s)) + Y (r * τ + (τ - 1)) := by
    rw [← Finset.sum_range_succ (fun s ↦ Y (r * τ + s)) (τ - 1), show τ - 1 + 1 = τ by omega]
  rw [show r * τ + τ - 1 = r * τ + (τ - 1) by omega, hloc]
  have hinner : X (r * τ) - (X (r * τ) - γ • ∑ s ∈ Finset.range (τ - 1), Y (r * τ + s)) +
      γ • Y (r * τ + (τ - 1)) = γ • ∑ t ∈ Finset.range τ, Y (r * τ + t) := by
    rw [hsum, smul_add]; abel
  rw [hinner, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hγ, mul_one]

/-- Decomposition of temporal tracker `Z` in terms of `Y (r * τ) - G (r * τ)` and mean `G`. -/
theorem Z_eq_Y_sub_G_add_avg_G {τ : ℕ} (hτ : 1 ≤ τ) {γ : ℝ} (hγ : γ ≠ 0)
    {W : ℕ → Matrix ι ι ℝ} {X Y G : ℕ → PiLp 2 fun _ : ι ↦ E}
    (hstgt : IsSTGTSeq τ γ W X Y G) (r : ℕ) :
    (γ * (τ : ℝ))⁻¹ • (X (r * τ) - X (r * τ + τ - 1) + γ • Y (r * τ + τ - 1)) =
      (Y (r * τ) - G (r * τ)) + (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t) := by
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Z_eq_avg_Y hτ hγ hstgt r]
  have hsum : ∑ t ∈ Finset.range τ, Y (r * τ + t) =
      (τ : ℝ) • (Y (r * τ) - G (r * τ)) + ∑ t ∈ Finset.range τ, G (r * τ + t) := by
    rw [Finset.sum_congr rfl fun t ht ↦
        show Y (r * τ + t) = (Y (r * τ) - G (r * τ)) + G (r * τ + t) by
          rw [Y_local_eq hstgt r t (Finset.mem_range.mp ht)]; abel,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul ℝ]
  rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ hτ0, one_smul]

/-- Decomposition of `∑ t ∈ range τ, G (r * τ + t)` into `noiseSum`, `driftSum`, and consensus
full gradient. -/
theorem sum_G_round_eq (gradF : ι → E → E) (X G : ℕ → PiLp 2 fun _ : ι ↦ E) (r τ : ℕ) :
    ∑ t ∈ Finset.range τ, G (r * τ + t) = noiseSum gradF X G r τ + driftSum gradF X r τ +
      (τ : ℝ) • stackedGrad gradF (consensusVec ι (agentMean (X (r * τ)))) := by
  rw [noiseSum_def, driftSum_def, ← Finset.sum_add_distrib]
  have hcongr : ∑ t ∈ Finset.range τ, (G (r * τ + t) - stackedGrad gradF (X (r * τ + t)) +
      (stackedGrad gradF (X (r * τ + t)) -
        stackedGrad gradF (consensusVec ι (agentMean (X (r * τ)))))) =
      ∑ t ∈ Finset.range τ, (G (r * τ + t) -
        stackedGrad gradF (consensusVec ι (agentMean (X (r * τ))))) :=
    Finset.sum_congr rfl fun t _ ↦ by abel
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    Nat.cast_smul_eq_nsmul ℝ]
  abel

variable [Nonempty ι]

omit [Nonempty ι] in
/-- `agentMean (Y (r * τ)) = agentMean (G (r * τ))` at every communication round `r`. -/
theorem agentMean_Y_round {τ : ℕ} (hτ : 1 ≤ τ) {γ : ℝ} (hγ : γ ≠ 0)
    {W : ℕ → Matrix ι ι ℝ} (hW : ∀ r, IsBalancedConsensus (W r))
    {X Y G : ℕ → PiLp 2 fun _ : ι ↦ E} (hstgt : IsSTGTSeq τ γ W X Y G) :
    ∀ r, agentMean (Y (r * τ)) = agentMean (G (r * τ)) := by
  intro r
  induction r with
  | zero => simp [hstgt.init_eq]
  | succ r ih =>
    have hY := (hstgt.round_step r).2
    rw [Z_eq_avg_Y hτ hγ hstgt r] at hY
    rw [hY, agentMean_sub, agentMean_add, agentMean_kronIdMap_of_isBalancedConsensus (hW r),
      agentMean_smul, agentMean_sum,
      Finset.sum_congr rfl fun t ht ↦ show agentMean (Y (r * τ + t)) = agentMean (G (r * τ + t)) by
        rw [Y_local_eq hstgt r t (Finset.mem_range.mp ht), agentMean_sub, agentMean_add, ih]
        abel,
      ← agentMean_sum, ← agentMean_smul]
    abel

omit [Nonempty ι] in
/-- `agentMean (Y k) = agentMean (G k)` for every iteration `k`. -/
theorem agentMean_Y {τ : ℕ} (hτ : 1 ≤ τ) {γ : ℝ} (hγ : γ ≠ 0)
    {W : ℕ → Matrix ι ι ℝ} (hW : ∀ r, IsBalancedConsensus (W r))
    {X Y G : ℕ → PiLp 2 fun _ : ι ↦ E} (hstgt : IsSTGTSeq τ γ W X Y G) (k : ℕ) :
    agentMean (Y k) = agentMean (G k) := by
  have hk : k = (k / τ) * τ + k % τ := by rw [mul_comm, Nat.div_add_mod k τ]
  rw [hk, Y_local_eq hstgt (k / τ) (k % τ) (Nat.mod_lt k hτ), agentMean_sub, agentMean_add,
    agentMean_Y_round hτ hγ hW hstgt (k / τ)]
  abel

omit [Nonempty ι] in
/-- Single local step evolution of `agentMean X` within round `r`. -/
theorem agentMean_X_succ {τ : ℕ} (hτ : 1 ≤ τ) {γ : ℝ} (hγ : γ ≠ 0)
    {W : ℕ → Matrix ι ι ℝ} (hW : ∀ r, IsBalancedConsensus (W r))
    {X Y G : ℕ → PiLp 2 fun _ : ι ↦ E} (hstgt : IsSTGTSeq τ γ W X Y G)
    {r t : ℕ} (ht : t + 1 < τ) :
    agentMean (X (r * τ + t + 1)) = agentMean (X (r * τ + t)) - γ • agentMean (G (r * τ + t)) := by
  rw [(hstgt.local_step ht).1, agentMean_sub, agentMean_smul,
    agentMean_Y hτ hγ hW hstgt (r * τ + t)]

omit [Nonempty ι] in
/-- Round evolution of `agentMean X` from `r * τ` to `(r + 1) * τ`. -/
theorem agentMean_X_round {τ : ℕ} (hτ : 1 ≤ τ) {γ : ℝ} (hγ : γ ≠ 0)
    {W : ℕ → Matrix ι ι ℝ} (hW : ∀ r, IsBalancedConsensus (W r))
    {X Y G : ℕ → PiLp 2 fun _ : ι ↦ E} (hstgt : IsSTGTSeq τ γ W X Y G) (r : ℕ) :
    agentMean (X ((r + 1) * τ)) =
      agentMean (X (r * τ)) - γ • ∑ t ∈ Finset.range τ, agentMean (G (r * τ + t)) := by
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hX := (hstgt.round_step r).1
  rw [Z_eq_avg_Y hτ hγ hstgt r] at hX
  rw [hX, agentMean_kronIdMap_of_isBalancedConsensus (hW r), agentMean_sub, agentMean_smul,
    agentMean_smul, agentMean_sum, smul_smul, show ((τ : ℝ) * γ) * (τ : ℝ)⁻¹ = γ by
      field_simp [hτ0]]
  congr 2; exact Finset.sum_congr rfl fun t _ ↦ agentMean_Y hτ hγ hW hstgt (r * τ + t)

omit [Nonempty ι] in
/-- Running-average gradient tracking identity for the mean of `Z` over round `r`. -/
theorem agentMean_Z_eq {τ : ℕ} (hτ : 1 ≤ τ) {γ : ℝ} (hγ : γ ≠ 0)
    {W : ℕ → Matrix ι ι ℝ} (hW : ∀ r, IsBalancedConsensus (W r))
    {X Y G : ℕ → PiLp 2 fun _ : ι ↦ E} (hstgt : IsSTGTSeq τ γ W X Y G) (r : ℕ) :
    let Z := (γ * (τ : ℝ))⁻¹ • (X (r * τ) - X (r * τ + τ - 1) + γ • Y (r * τ + τ - 1))
    agentMean Z = (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, agentMean (Y (r * τ + t)) ∧
      (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, agentMean (Y (r * τ + t)) =
        (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, agentMean (G (r * τ + t)) := by
  refine ⟨by rw [Z_eq_avg_Y hτ hγ hstgt r, agentMean_smul, agentMean_sum], ?_⟩
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ agentMean_Y hτ hγ hW hstgt (r * τ + t)

omit [Nonempty ι] in
/-- Uniform single-iteration mean evolution
`agentMean (X (k + 1)) = agentMean (X k) - γ • agentMean (G k)` across both local and
communication steps. -/
theorem agentMean_X_step {τ : ℕ} (hτ : 1 ≤ τ) {γ : ℝ} (hγ : γ ≠ 0)
    {W : ℕ → Matrix ι ι ℝ} (hW : ∀ r, IsBalancedConsensus (W r))
    {X Y G : ℕ → PiLp 2 fun _ : ι ↦ E} (hstgt : IsSTGTSeq τ γ W X Y G) (k : ℕ) :
    agentMean (X (k + 1)) = agentMean (X k) - γ • agentMean (G k) := by
  let r := k / τ
  let t := k % τ
  have hk : k = r * τ + t := by dsimp only [r, t]; rw [mul_comm, Nat.div_add_mod k τ]
  have ht_lt : t < τ := Nat.mod_lt k hτ
  by_cases ht1 : t + 1 < τ
  · rw [hk, show r * τ + t + 1 = r * τ + t + 1 from rfl]
    exact agentMean_X_succ hτ hγ hW hstgt ht1
  · have ht_eq : t = τ - 1 := by omega
    have hk1 : k + 1 = (r + 1) * τ := by rw [hk, ht_eq, Nat.succ_mul]; omega
    have hloc := X_local_eq hstgt r (τ - 1) (by omega)
    have hmean_loc : agentMean (X k) =
        agentMean (X (r * τ)) - γ • ∑ s ∈ Finset.range (τ - 1), agentMean (G (r * τ + s)) := by
      rw [hk, ht_eq, hloc, agentMean_sub, agentMean_smul, agentMean_sum]
      congr 2
      exact Finset.sum_congr rfl fun s _ ↦ agentMean_Y hτ hγ hW hstgt (r * τ + s)
    have hsplit := Finset.sum_range_succ (fun s ↦ agentMean (G (r * τ + s))) (τ - 1)
    rw [show τ - 1 + 1 = τ by omega, show r * τ + (τ - 1) = k by omega] at hsplit
    rw [hk1, agentMean_X_round hτ hγ hW hstgt r, hsplit, smul_add, hmean_loc]
    abel

/-- Exact round recurrence for `X ((r + 1) * τ) - consensusVec ι (agentMean _)`. -/
theorem X_round_sub_constAgent {τ : ℕ} (hτ : 1 ≤ τ) {γ : ℝ} (hγ : γ ≠ 0)
    {W : ℕ → Matrix ι ι ℝ} (hW : ∀ r, IsBalancedConsensus (W r)) (gradF : ι → E → E)
    {X Y G : ℕ → PiLp 2 fun _ : ι ↦ E} (hstgt : IsSTGTSeq τ γ W X Y G) (r : ℕ) :
    X ((r + 1) * τ) - consensusVec ι (agentMean (X ((r + 1) * τ))) =
      Matrix.kronIdMap (W r - completeConsensus ι)
        (X (r * τ) - consensusVec ι (agentMean (X (r * τ))) -
          ((τ : ℝ) * γ) • upsilon gradF (X (r * τ)) (Y (r * τ)) (G (r * τ)) -
          γ • driftSum gradF X r τ - γ • noiseSum gradF X G r τ) := by
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hX := (hstgt.round_step r).1
  rw [Z_eq_Y_sub_G_add_avg_G hτ hγ hstgt r, smul_add, smul_smul,
    show ((τ : ℝ) * γ) * (τ : ℝ)⁻¹ = γ by field_simp [hτ0]] at hX
  rw [hX, agentMean_kronIdMap_of_isBalancedConsensus (hW r),
    ← kronIdMap_completeConsensus_eq_consensusVec, ← LinearMap.sub_apply, ← Matrix.kronIdMap_sub]
  have hYG : Y (r * τ) - G (r * τ) = upsilon gradF (X (r * τ)) (Y (r * τ)) (G (r * τ)) +
      consensusVec ι (globalGrad gradF (agentMean (X (r * τ)))) -
      stackedGrad gradF (consensusVec ι (agentMean (X (r * τ)))) := by rw [upsilon_def]; abel
  have hU : X (r * τ) - (((τ : ℝ) * γ) • (Y (r * τ) - G (r * τ)) +
        γ • ∑ t ∈ Finset.range τ, G (r * τ + t)) =
      (X (r * τ) - consensusVec ι (agentMean (X (r * τ))) -
          ((τ : ℝ) * γ) • upsilon gradF (X (r * τ)) (Y (r * τ)) (G (r * τ)) -
          γ • driftSum gradF X r τ - γ • noiseSum gradF X G r τ) +
        (consensusVec ι (agentMean (X (r * τ))) -
          ((τ : ℝ) * γ) • consensusVec ι (globalGrad gradF (agentMean (X (r * τ))))) := by
    rw [hYG, sum_G_round_eq gradF X G r τ]
    simp only [smul_add, smul_sub, smul_smul, mul_comm γ (τ : ℝ)]; abel
  have hzero : Matrix.kronIdMap (W r - completeConsensus ι)
      (consensusVec ι (agentMean (X (r * τ))) -
        ((τ : ℝ) * γ) • consensusVec ι (globalGrad gradF (agentMean (X (r * τ))))) = 0 := by
    rw [map_sub, map_smul, kronIdMap_sub_completeConsensus_consensusVec (hW r),
      kronIdMap_sub_completeConsensus_consensusVec (hW r), smul_zero, sub_self]
  rw [hU, map_add, hzero, add_zero]

/-- Exact round recurrence for the gradient-tracking residual `upsilon` at `(r + 1) * τ`. -/
theorem upsilon_round_eq [DecidableEq ι] {τ : ℕ} (hτ : 1 ≤ τ) {γ : ℝ} (hγ : γ ≠ 0)
    {W : ℕ → Matrix ι ι ℝ} (hW : ∀ r, IsBalancedConsensus (W r)) (gradF : ι → E → E)
    {X Y G : ℕ → PiLp 2 fun _ : ι ↦ E} (hstgt : IsSTGTSeq τ γ W X Y G) (r : ℕ) :
    upsilon gradF (X ((r + 1) * τ)) (Y ((r + 1) * τ)) (G ((r + 1) * τ)) =
      Matrix.kronIdMap (W r - completeConsensus ι)
        (upsilon gradF (X (r * τ)) (Y (r * τ)) (G (r * τ))) +
      Matrix.kronIdMap (W r - 1) ((τ : ℝ)⁻¹ • (driftSum gradF X r τ + noiseSum gradF X G r τ)) +
      Matrix.kronIdMap (Matrix.consensusProjMatrix ι)
        (stackedGrad gradF (consensusVec ι (agentMean (X ((r + 1) * τ)))) -
          stackedGrad gradF (consensusVec ι (agentMean (X (r * τ))))) := by
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hY := (hstgt.round_step r).2
  rw [Z_eq_Y_sub_G_add_avg_G hτ hγ hstgt r] at hY
  set Υr := upsilon gradF (X (r * τ)) (Y (r * τ)) (G (r * τ))
  set Sr := stackedGrad gradF (consensusVec ι (agentMean (X (r * τ))))
  set Sr1 := stackedGrad gradF (consensusVec ι (agentMean (X ((r + 1) * τ))))
  have hJΥ : Matrix.kronIdMap (completeConsensus ι) Υr = 0 := by
    rw [kronIdMap_completeConsensus_eq_consensusVec, agentMean_upsilon_eq_zero gradF X Y G (r * τ)
      (agentMean_Y hτ hγ hW hstgt (r * τ))]
    ext i; simp [Optimization.consensusVec_apply]
  have hWP : W r * Matrix.consensusProjMatrix ι = W r - completeConsensus ι := by
    rw [Matrix.consensusProjMatrix_eq_one_sub_completeConsensus, Matrix.mul_sub, Matrix.mul_one,
      Matrix.IsBalancedConsensus.mul_completeConsensus (hW r)]
  have hYG_sub : Y (r * τ) - G (r * τ) =
      Υr - Matrix.kronIdMap (Matrix.consensusProjMatrix ι) Sr := by
    rw [show Υr = upsilon gradF (X (r * τ)) (Y (r * τ)) (G (r * τ)) from rfl,
      upsilon_eq_sub_add_kronIdMap]; abel
  have havgG : (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t) =
      (τ : ℝ)⁻¹ • (driftSum gradF X r τ + noiseSum gradF X G r τ) + Sr := by
    rw [sum_G_round_eq gradF X G r τ, smul_add, smul_add, smul_smul, inv_mul_cancel₀ hτ0, one_smul]
    dsimp only [Sr]; rw [smul_add]; abel
  rw [upsilon_eq_sub_add_kronIdMap, hY]
  have hYG1 : Matrix.kronIdMap (W r)
        (Y (r * τ) - G (r * τ) + (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t)) +
      G ((r + 1) * τ) - (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t) - G ((r + 1) * τ) =
      Matrix.kronIdMap (W r) (Y (r * τ) - G (r * τ)) +
        Matrix.kronIdMap (W r - 1) ((τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t)) := by
    rw [map_add, Matrix.kronIdMap_sub, Matrix.kronIdMap_id, LinearMap.sub_apply, LinearMap.id_apply]
    abel
  rw [hYG1, hYG_sub, havgG, map_sub, map_add, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, hWP,
    show Matrix.kronIdMap (W r) Υr = Matrix.kronIdMap (W r - completeConsensus ι) Υr by
      rw [Matrix.kronIdMap_sub, LinearMap.sub_apply, hJΥ, sub_zero],
    show Matrix.kronIdMap (Matrix.consensusProjMatrix ι) Sr1 =
      Matrix.kronIdMap (Matrix.consensusProjMatrix ι) (Sr1 - Sr) +
        Matrix.kronIdMap (Matrix.consensusProjMatrix ι) Sr by rw [← map_add, sub_add_cancel]]
  have hcancel : -Matrix.kronIdMap (W r - completeConsensus ι) Sr +
      Matrix.kronIdMap (W r - 1) Sr + Matrix.kronIdMap (Matrix.consensusProjMatrix ι) Sr = 0 := by
    rw [Matrix.kronIdMap_sub, Matrix.kronIdMap_sub, Matrix.kronIdMap_id,
      Matrix.consensusProjMatrix_eq_one_sub_completeConsensus, Matrix.kronIdMap_sub,
      Matrix.kronIdMap_id]
    simp only [LinearMap.sub_apply, LinearMap.id_apply]; abel
  calc _ = Matrix.kronIdMap (W r - completeConsensus ι) Υr +
        Matrix.kronIdMap (W r - 1) ((τ : ℝ)⁻¹ • (driftSum gradF X r τ + noiseSum gradF X G r τ)) +
        Matrix.kronIdMap (Matrix.consensusProjMatrix ι) (Sr1 - Sr) +
        (-Matrix.kronIdMap (W r - completeConsensus ι) Sr + Matrix.kronIdMap (W r - 1) Sr +
          Matrix.kronIdMap (Matrix.consensusProjMatrix ι) Sr) := by abel
    _ = _ := by rw [hcancel, add_zero]

end RoundAlgebra

end Invariants

end Papers.arxiv_2512_01732
