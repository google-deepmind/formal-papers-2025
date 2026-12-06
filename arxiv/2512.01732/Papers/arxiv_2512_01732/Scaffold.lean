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

public import Papers.arxiv_2512_01732.Algorithm

/-!
# Extended Scaffold (`Scaffold⁺`), Problem Equivalence, and `ST-GT` Reformulation

Formalization of the consensus optimization reformulation, the `τ = 1` `DSGT` specialization of
`ST-GT`, the extended server–worker `Scaffold⁺` algorithm (`IsScaffoldPlusSeq` and constructive
trajectory), and its spatio-temporal gradient tracking reformulation (`prop_reform_scaffold`)
under standard Lean axioms for Yan Huang, Jinming Xu, Jiming Chen, and Karl Henrik Johansson,
*Beyond Scaffold: A Unified Spatio-Temporal Gradient Tracking Method* (`arXiv:2512.01732v1`).
-/

public section

open Filter Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2512_01732

open Matrix (IsBalancedConsensus agentMean completeConsensus)
open Optimization (consensusVec)

/-! ### 1. Consensus Optimization Equivalence and `DSGT` (`τ = 1`) Specialization -/

section ProblemEquivalence

/-- Stacked distributed objective `F(X) = (card ι)⁻¹ * ∑ i, f_i(x_i)` on `PiLp 2 (ι → E)`. -/
@[expose] noncomputable def consensusObj {ι E : Type*} [Fintype ι] (f : ι → E → ℝ)
    (X : PiLp 2 fun _ : ι ↦ E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i (X i)

/-- Definitional formula for `consensusObj`. -/
theorem consensusObj_def {ι E : Type*} [Fintype ι] (f : ι → E → ℝ)
    (X : PiLp 2 fun _ : ι ↦ E) :
    consensusObj f X = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i (X i) := rfl

/-- Evaluation formula for `consensusObj`. -/
@[simp, grind =] theorem consensusObj_apply {ι E : Type*} [Fintype ι] (f : ι → E → ℝ)
    (X : PiLp 2 fun _ : ι ↦ E) :
    consensusObj f X = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i (X i) := rfl

/-- Evaluating `consensusObj` on a consensus vector `consensusVec ι x` recovers `globalObj f x`. -/
theorem consensusObj_constAgent {ι E : Type*} [Fintype ι] (f : ι → E → ℝ) (x : E) :
    consensusObj f (consensusVec ι x) = globalObj f x := rfl

/-- Consensus feasible subspace `{X | ∀ i j, X i = X j}` on `PiLp 2 (ι → E)`. -/
@[expose] def consensusSet (ι E : Type*) : Set (PiLp 2 fun _ : ι ↦ E) :=
  {X | ∀ i j : ι, X i = X j}

/-- Definitional formula for `consensusSet`. -/
theorem consensusSet_def (ι E : Type*) :
    consensusSet ι E = {X : PiLp 2 fun _ : ι ↦ E | ∀ i j : ι, X i = X j} := rfl

/-- Membership characterization for `consensusSet`. -/
@[simp, grind =] theorem mem_consensusSet {ι E : Type*} {X : PiLp 2 fun _ : ι ↦ E} :
    X ∈ consensusSet ι E ↔ ∀ i j : ι, X i = X j := Iff.rfl

/-- Every `consensusVec ι x` lies in `consensusSet ι E`. -/
theorem constAgent_mem_consensusSet (ι : Type*) {E : Type*} (x : E) :
    consensusVec ι x ∈ consensusSet ι E := fun _ _ ↦ rfl

/-- On a nonempty node set, `X ∈ consensusSet ι E` iff `X = consensusVec ι x` for some `x`. -/
theorem mem_consensusSet_iff_exists_constAgent {ι E : Type*} [Nonempty ι]
    {X : PiLp 2 fun _ : ι ↦ E} :
    X ∈ consensusSet ι E ↔ ∃ x : E, X = consensusVec ι x := by
  constructor
  · intro hX
    refine ⟨X (Classical.arbitrary ι), ?_⟩
    ext i
    exact hX i (Classical.arbitrary ι)
  · rintro ⟨x, rfl⟩
    exact constAgent_mem_consensusSet ι x

/-- Minimizing `consensusObj f` over `consensusSet ι E` at `consensusVec ι x` is equivalent to
minimizing `globalObj f` on `univ` at `x`. -/
theorem isMinOn_consensusObj_constAgent_iff {ι E : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → E → ℝ) (x : E) :
    IsMinOn (consensusObj f) (consensusSet ι E) (consensusVec ι x) ↔
      IsMinOn (globalObj f) univ x := by
  simp only [isMinOn_iff, mem_univ, forall_true_left]
  constructor
  · intro hmin y
    simpa only [consensusObj_constAgent] using
      hmin (consensusVec ι y) (constAgent_mem_consensusSet ι y)
  · intro hmin Y hY
    rcases mem_consensusSet_iff_exists_constAgent.mp hY with ⟨y, rfl⟩
    simpa only [consensusObj_constAgent] using hmin y

/-- Equivalence between consensus-constrained distributed optimization (`consensusObj` over
`consensusSet`) and unconstrained global optimization (`globalObj` over `univ`). -/
theorem consensus_min_iff_global_min {ι E : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → E → ℝ) (X : PiLp 2 fun _ : ι ↦ E) :
    (X ∈ consensusSet ι E ∧ IsMinOn (consensusObj f) (consensusSet ι E) X) ↔
      ∃ x : E, X = consensusVec ι x ∧ IsMinOn (globalObj f) univ x := by
  constructor
  · rintro ⟨hX, hmin⟩
    rcases mem_consensusSet_iff_exists_constAgent.mp hX with ⟨x, rfl⟩
    exact ⟨x, rfl, (isMinOn_consensusObj_constAgent_iff f x).mp hmin⟩
  · rintro ⟨x, rfl, hmin⟩
    exact ⟨constAgent_mem_consensusSet ι x,
      (isMinOn_consensusObj_constAgent_iff f x).mpr hmin⟩

/-- When `τ = 1` and `γ ≠ 0`, `IsSTGTSeq` reduces to the single-step `DSGT` recursion
`X_{r+1} = W_r (X_r - γ Y_r)` and `Y_{r+1} = W_r Y_r + G_{r+1} - G_r`. -/
theorem isSTGTSeq_one_iff {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ} (hγ : γ ≠ 0) (W : ℕ → Matrix ι ι ℝ)
    (X Y G : ℕ → PiLp 2 fun _ : ι ↦ E) :
    IsSTGTSeq 1 γ W X Y G ↔
      Y 0 = G 0 ∧
      ∀ r, X (r + 1) = Matrix.kronIdMap (W r) (X r - γ • Y r) ∧
        Y (r + 1) = Matrix.kronIdMap (W r) (Y r) + G (r + 1) - G r := by
  rw [isSTGTSeq_iff]
  constructor
  · rintro ⟨h0, _, hround⟩
    refine ⟨h0, fun r ↦ ?_⟩
    have hr := hround r
    simp only [mul_one, add_tsub_cancel_right, sub_self, zero_add, Nat.cast_one, one_mul,
      inv_smul_smul₀ hγ, Finset.range_one, Finset.sum_singleton, add_zero, inv_one,
      one_smul] at hr
    exact hr
  · rintro ⟨h0, hstep⟩
    refine ⟨h0, fun _ _ ht ↦ by omega, fun r ↦ ?_⟩
    simp only [mul_one, add_tsub_cancel_right, sub_self, zero_add, Nat.cast_one, one_mul,
      inv_smul_smul₀ hγ, Finset.range_one, Finset.sum_singleton, add_zero, inv_one, one_smul]
    exact hstep r

end ProblemEquivalence

/-! ### 2. Extended `Scaffold⁺` Algorithm and Constructive Trajectory -/

section ScaffoldPlusAlgorithm

variable {ι : Type*} [DecidableEq ι]

/-- Iteration index `(r' + 1) * τ` at the end of the most recent round `r' < r` in which node `i`
was sampled (`0` if `i` was never sampled prior to round `r`). -/
def lastSampledTime (S : ℕ → Finset ι) (τ : ℕ) (i : ι) : ℕ → ℕ
  | 0 => 0
  | r + 1 => if i ∈ S r then (r + 1) * τ else lastSampledTime S τ i r

/-- Initial value `lastSampledTime S τ i 0 = 0`. -/
@[simp, grind =] theorem lastSampledTime_zero (S : ℕ → Finset ι) (τ : ℕ) (i : ι) :
    lastSampledTime S τ i 0 = 0 := by rw [lastSampledTime]

/-- Step recursion for `lastSampledTime`. -/
@[simp, grind =] theorem lastSampledTime_succ (S : ℕ → Finset ι) (τ : ℕ) (i : ι) (r : ℕ) :
    lastSampledTime S τ i (r + 1) =
      if i ∈ S r then (r + 1) * τ else lastSampledTime S τ i r := by rw [lastSampledTime]

/-- `lastSampledTime S τ i r ≤ r * τ` for every round `r`. -/
theorem lastSampledTime_le (S : ℕ → Finset ι) (τ : ℕ) (i : ι) (r : ℕ) :
    lastSampledTime S τ i r ≤ r * τ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [lastSampledTime_succ]; split_ifs
    · exact le_rfl
    · exact ih.trans (Nat.mul_le_mul_right τ (Nat.le_succ r))

/-- Explicit characterization of `lastSampledTime S τ i r` as `(r' + 1) * τ` for the largest
`r' < r` with `i ∈ S r'`, or `0` if none exists. -/
theorem lastSampledTime_spec (S : ℕ → Finset ι) (τ : ℕ) (i : ι) (r : ℕ) :
    ((∀ r' < r, i ∉ S r') ∧ lastSampledTime S τ i r = 0) ∨
      ∃ r' < r, i ∈ S r' ∧ (∀ r'', r' < r'' → r'' < r → i ∉ S r'') ∧
        lastSampledTime S τ i r = (r' + 1) * τ := by
  induction r with
  | zero => left; simp
  | succ r ih =>
    by_cases hi : i ∈ S r
    · exact Or.inr ⟨r, Nat.lt_succ_self r, hi, fun _ h1 h2 ↦ by omega, by simp [hi]⟩
    · rcases ih with ⟨hnone, h0⟩ | ⟨r', hr', hmem, hmax, heq⟩
      · exact Or.inl ⟨fun r' hr' ↦ (Nat.lt_succ_iff_lt_or_eq.mp hr').elim (hnone r')
          (fun h ↦ h ▸ hi), by simp [hi, h0]⟩
      · exact Or.inr ⟨r', Nat.lt_succ_of_lt hr', hmem, fun r'' h1 h2 ↦
          (Nat.lt_succ_iff_lt_or_eq.mp h2).elim (hmax r'' h1) (fun h ↦ h ▸ hi), by simp [hi, heq]⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [DecidableEq ι] in
/-- End-of-round local half-step `x_{i, k+1/2} = x_{i, k} - γ_l (c_k + g_{i, k} - c_{i, k})` at
`k = r * τ + τ - 1`. -/
@[expose] def scaffoldHalfStep (xLoc : ℕ → ι → E) (cSrv : ℕ → E) (cLoc g : ℕ → ι → E)
    (γ_l : ℝ) (τ r : ℕ) (i : ι) : E :=
  let k := r * τ + τ - 1; xLoc k i - γ_l • (cSrv k + g k i - cLoc k i)

omit [DecidableEq ι] in
/-- Definitional formula for `scaffoldHalfStep`. -/
theorem scaffoldHalfStep_def (xLoc : ℕ → ι → E) (cSrv : ℕ → E) (cLoc g : ℕ → ι → E)
    (γ_l : ℝ) (τ r : ℕ) : scaffoldHalfStep xLoc cSrv cLoc g γ_l τ r = fun i ↦
      let k := r * τ + τ - 1; xLoc k i - γ_l • (cSrv k + g k i - cLoc k i) := rfl

omit [DecidableEq ι] in
/-- Evaluation formula for `scaffoldHalfStep`. -/
@[simp, grind =] theorem scaffoldHalfStep_apply (xLoc : ℕ → ι → E) (cSrv : ℕ → E)
    (cLoc g : ℕ → ι → E) (γ_l : ℝ) (τ r : ℕ) (i : ι) :
    scaffoldHalfStep xLoc cSrv cLoc g γ_l τ r i = xLoc (r * τ + τ - 1) i -
      γ_l • (cSrv (r * τ + τ - 1) + g (r * τ + τ - 1) i - cLoc (r * τ + τ - 1) i) := rfl

/-- Pre-broadcast local model at the end of round `r`: `scaffoldHalfStep` on sampled nodes
`i ∈ S r`, and unchanged `xLoc (r * τ + τ - 1) i` on unsampled nodes `i ∉ S r`. -/
@[expose] def scaffoldEndX (S : ℕ → Finset ι) (xLoc : ℕ → ι → E) (cSrv : ℕ → E)
    (cLoc g : ℕ → ι → E) (γ_l : ℝ) (τ r : ℕ) (i : ι) : E :=
  if i ∈ S r then scaffoldHalfStep xLoc cSrv cLoc g γ_l τ r i else xLoc (r * τ + τ - 1) i

/-- Definitional formula for `scaffoldEndX`. -/
theorem scaffoldEndX_def (S : ℕ → Finset ι) (xLoc : ℕ → ι → E) (cSrv : ℕ → E)
    (cLoc g : ℕ → ι → E) (γ_l : ℝ) (τ r : ℕ) : scaffoldEndX S xLoc cSrv cLoc g γ_l τ r = fun i ↦
      if i ∈ S r then scaffoldHalfStep xLoc cSrv cLoc g γ_l τ r i
      else xLoc (r * τ + τ - 1) i := rfl

/-- Evaluation formula for `scaffoldEndX`. -/
@[simp, grind =] theorem scaffoldEndX_apply (S : ℕ → Finset ι) (xLoc : ℕ → ι → E) (cSrv : ℕ → E)
    (cLoc g : ℕ → ι → E) (γ_l : ℝ) (τ r : ℕ) (i : ι) :
    scaffoldEndX S xLoc cSrv cLoc g γ_l τ r i =
      if i ∈ S r then scaffoldHalfStep xLoc cSrv cLoc g γ_l τ r i
      else xLoc (r * τ + τ - 1) i := rfl

/-- Trajectory predicate for the extended server–worker `Scaffold⁺` algorithm with tunable server
step sizes `γ_g` and `γ_c`, local step size `γ_l`, period `τ`, sampled worker sets `S r`, server
variables `(xSrv, cSrv)`, worker variables `(xLoc, cLoc)`, tracking variable `y`, and stochastic
gradients `g`. -/
@[expose] def IsScaffoldPlusSeq (τ : ℕ) (γ_g γ_l γ_c : ℝ) (S : ℕ → Finset ι)
    (xSrv cSrv : ℕ → E) (xLoc cLoc y g : ℕ → ι → E) : Prop :=
  (∀ r i, i ∈ S r → xLoc (r * τ) i = xSrv (r * τ) ∧
    ∀ t, t < τ → y (r * τ + t) i = cSrv (r * τ + t) + g (r * τ + t) i - cLoc (r * τ + t) i) ∧
  (∀ r t, t + 1 < τ → let k := r * τ + t
    xSrv (k + 1) = xSrv k ∧ cSrv (k + 1) = cSrv k ∧ (∀ i, cLoc (k + 1) i = cLoc k i) ∧
      (∀ i, i ∈ S r → xLoc (k + 1) i = xLoc k i - γ_l • (cSrv k + g k i - cLoc k i)) ∧
      (∀ i, i ∉ S r → xLoc (k + 1) i = xLoc k i ∧ y (k + 1) i = y k i)) ∧
  (∀ r, let k := r * τ + τ - 1; let xHalf := scaffoldHalfStep xLoc cSrv cLoc g γ_l τ r
    (∀ i, cLoc ((r + 1) * τ) i = if i ∈ S r then
        cLoc k i - cSrv k + ((τ : ℝ) * γ_l)⁻¹ • (xSrv k - xHalf i) else cLoc k i) ∧
    xSrv ((r + 1) * τ) = xSrv k + (γ_g / ((S r).card : ℝ)) • ∑ j ∈ S r, (xHalf j - xSrv k) ∧
    cSrv ((r + 1) * τ) =
      cSrv k + (γ_c / ((S r).card : ℝ)) • ∑ j ∈ S r, (cLoc ((r + 1) * τ) j - cLoc k j) ∧
    (∀ i, i ∉ S (r + 1) → xLoc ((r + 1) * τ) i = scaffoldEndX S xLoc cSrv cLoc g γ_l τ r i ∧
      y ((r + 1) * τ) i = y k i))

/-- Definitional formula for `IsScaffoldPlusSeq`. -/
theorem isScaffoldPlusSeq_def (τ : ℕ) (γ_g γ_l γ_c : ℝ) (S : ℕ → Finset ι)
    (xSrv cSrv : ℕ → E) (xLoc cLoc y g : ℕ → ι → E) :
    IsScaffoldPlusSeq τ γ_g γ_l γ_c S xSrv cSrv xLoc cLoc y g =
      ((∀ r i, i ∈ S r → xLoc (r * τ) i = xSrv (r * τ) ∧
        ∀ t, t < τ → y (r * τ + t) i = cSrv (r * τ + t) + g (r * τ + t) i - cLoc (r * τ + t) i) ∧
      (∀ r t, t + 1 < τ → let k := r * τ + t
        xSrv (k + 1) = xSrv k ∧ cSrv (k + 1) = cSrv k ∧ (∀ i, cLoc (k + 1) i = cLoc k i) ∧
          (∀ i, i ∈ S r → xLoc (k + 1) i = xLoc k i - γ_l • (cSrv k + g k i - cLoc k i)) ∧
          (∀ i, i ∉ S r → xLoc (k + 1) i = xLoc k i ∧ y (k + 1) i = y k i)) ∧
      (∀ r, let k := r * τ + τ - 1; let xHalf := scaffoldHalfStep xLoc cSrv cLoc g γ_l τ r
        (∀ i, cLoc ((r + 1) * τ) i = if i ∈ S r then
            cLoc k i - cSrv k + ((τ : ℝ) * γ_l)⁻¹ • (xSrv k - xHalf i) else cLoc k i) ∧
        xSrv ((r + 1) * τ) = xSrv k + (γ_g / ((S r).card : ℝ)) • ∑ j ∈ S r, (xHalf j - xSrv k) ∧
        cSrv ((r + 1) * τ) =
          cSrv k + (γ_c / ((S r).card : ℝ)) • ∑ j ∈ S r, (cLoc ((r + 1) * τ) j - cLoc k j) ∧
        (∀ i, i ∉ S (r + 1) → xLoc ((r + 1) * τ) i = scaffoldEndX S xLoc cSrv cLoc g γ_l τ r i ∧
          y ((r + 1) * τ) i = y k i))) := rfl

/-- Characterization of `IsScaffoldPlusSeq`. -/
@[simp, grind =] theorem isScaffoldPlusSeq_iff {τ : ℕ} {γ_g γ_l γ_c : ℝ} {S : ℕ → Finset ι}
    {xSrv cSrv : ℕ → E} {xLoc cLoc y g : ℕ → ι → E} :
    IsScaffoldPlusSeq τ γ_g γ_l γ_c S xSrv cSrv xLoc cLoc y g ↔
      (∀ r i, i ∈ S r → xLoc (r * τ) i = xSrv (r * τ) ∧
        ∀ t, t < τ → y (r * τ + t) i = cSrv (r * τ + t) + g (r * τ + t) i - cLoc (r * τ + t) i) ∧
      (∀ r t, t + 1 < τ → let k := r * τ + t
        xSrv (k + 1) = xSrv k ∧ cSrv (k + 1) = cSrv k ∧ (∀ i, cLoc (k + 1) i = cLoc k i) ∧
          (∀ i, i ∈ S r → xLoc (k + 1) i = xLoc k i - γ_l • (cSrv k + g k i - cLoc k i)) ∧
          (∀ i, i ∉ S r → xLoc (k + 1) i = xLoc k i ∧ y (k + 1) i = y k i)) ∧
      (∀ r, let k := r * τ + τ - 1; let xHalf := scaffoldHalfStep xLoc cSrv cLoc g γ_l τ r
        (∀ i, cLoc ((r + 1) * τ) i = if i ∈ S r then
            cLoc k i - cSrv k + ((τ : ℝ) * γ_l)⁻¹ • (xSrv k - xHalf i) else cLoc k i) ∧
        xSrv ((r + 1) * τ) = xSrv k + (γ_g / ((S r).card : ℝ)) • ∑ j ∈ S r, (xHalf j - xSrv k) ∧
        cSrv ((r + 1) * τ) =
          cSrv k + (γ_c / ((S r).card : ℝ)) • ∑ j ∈ S r, (cLoc ((r + 1) * τ) j - cLoc k j) ∧
        (∀ i, i ∉ S (r + 1) → xLoc ((r + 1) * τ) i = scaffoldEndX S xLoc cSrv cLoc g γ_l τ r i ∧
          y ((r + 1) * τ) i = y k i)) := Iff.rfl

private def scaffoldLocalX (Sr : Finset ι) (γ_l : ℝ) (τ r : ℕ) (cs : E)
    (xl cl : ι → E) (g : ℕ → ι → E) : ℕ → ι → E
  | 0 => xl
  | t + 1 => fun i ↦ if i ∈ Sr then
      scaffoldLocalX Sr γ_l τ r cs xl cl g t i - γ_l • (cs + g (r * τ + t) i - cl i)
    else scaffoldLocalX Sr γ_l τ r cs xl cl g t i

private noncomputable def scaffoldRoundState (τ : ℕ) (γ_g γ_l γ_c : ℝ) (S : ℕ → Finset ι)
    (xSrv₀ cSrv₀ : E) (xLoc₀ cLoc₀ : ι → E) (g : ℕ → ι → E) :
    ℕ → E × E × (ι → E) × (ι → E) × (ι → E)
  | 0 => (xSrv₀, cSrv₀, fun i ↦ if i ∈ S 0 then xSrv₀ else xLoc₀ i, cLoc₀,
      fun i ↦ cSrv₀ + g 0 i - cLoc₀ i)
  | r + 1 =>
    let (xs, cs, xl, cl, yl) := scaffoldRoundState τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g r
    let xEnd := scaffoldLocalX (S r) γ_l τ r cs xl cl g τ
    let cl' : ι → E := fun i ↦
      if i ∈ S r then cl i - cs + ((τ : ℝ) * γ_l)⁻¹ • (xs - xEnd i) else cl i
    let xs' := xs + (γ_g / ((S r).card : ℝ)) • ∑ j ∈ S r, (xEnd j - xs)
    let cs' := cs + (γ_c / ((S r).card : ℝ)) • ∑ j ∈ S r, (cl' j - cl j)
    let yLast : ι → E := fun i ↦ if i ∈ S r then cs + g (r * τ + (τ - 1)) i - cl i else yl i
    (xs', cs', fun i ↦ if i ∈ S (r + 1) then xs' else xEnd i, cl',
      fun i ↦ if i ∈ S (r + 1) then cs' + g ((r + 1) * τ) i - cl' i else yLast i)

/-- Constructive `Scaffold⁺` server model trajectory `x_k`. -/
noncomputable def scaffoldXSrv (τ : ℕ) (γ_g γ_l γ_c : ℝ) (S : ℕ → Finset ι)
    (xSrv₀ cSrv₀ : E) (xLoc₀ cLoc₀ : ι → E) (g : ℕ → ι → E) (k : ℕ) : E :=
  (scaffoldRoundState τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g (k / τ)).1

/-- Constructive `Scaffold⁺` server control trajectory `c_k`. -/
noncomputable def scaffoldCSrv (τ : ℕ) (γ_g γ_l γ_c : ℝ) (S : ℕ → Finset ι)
    (xSrv₀ cSrv₀ : E) (xLoc₀ cLoc₀ : ι → E) (g : ℕ → ι → E) (k : ℕ) : E :=
  (scaffoldRoundState τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g (k / τ)).2.1

/-- Constructive `Scaffold⁺` worker model trajectory `x_{i, k}`. -/
noncomputable def scaffoldXLoc (τ : ℕ) (γ_g γ_l γ_c : ℝ) (S : ℕ → Finset ι)
    (xSrv₀ cSrv₀ : E) (xLoc₀ cLoc₀ : ι → E) (g : ℕ → ι → E) (k : ℕ) : ι → E :=
  let r := k / τ; let st := scaffoldRoundState τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g r
  scaffoldLocalX (S r) γ_l τ r st.2.1 st.2.2.1 st.2.2.2.1 g (k % τ)

/-- Constructive `Scaffold⁺` worker control trajectory `c_{i, k}`. -/
noncomputable def scaffoldCLoc (τ : ℕ) (γ_g γ_l γ_c : ℝ) (S : ℕ → Finset ι)
    (xSrv₀ cSrv₀ : E) (xLoc₀ cLoc₀ : ι → E) (g : ℕ → ι → E) (k : ℕ) : ι → E :=
  (scaffoldRoundState τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g (k / τ)).2.2.2.1

/-- Constructive `Scaffold⁺` gradient-tracking trajectory `y_{i, k}`. -/
noncomputable def scaffoldY (τ : ℕ) (γ_g γ_l γ_c : ℝ) (S : ℕ → Finset ι)
    (xSrv₀ cSrv₀ : E) (xLoc₀ cLoc₀ : ι → E) (g : ℕ → ι → E) (k : ℕ) : ι → E :=
  let r := k / τ; let st := scaffoldRoundState τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g r
  fun i ↦ if i ∈ S r then st.2.1 + g k i - st.2.2.2.1 i else st.2.2.2.2 i

/-- Initial server model `scaffoldXSrv ... 0 = xSrv₀`. -/
@[simp, grind =] theorem scaffoldXSrv_zero (τ : ℕ) (γ_g γ_l γ_c : ℝ) (S : ℕ → Finset ι)
    (xSrv₀ cSrv₀ : E) (xLoc₀ cLoc₀ : ι → E) (g : ℕ → ι → E) :
    scaffoldXSrv τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g 0 = xSrv₀ := by
  simp [scaffoldXSrv, scaffoldRoundState]

/-- Initial server control `scaffoldCSrv ... 0 = cSrv₀`. -/
@[simp, grind =] theorem scaffoldCSrv_zero (τ : ℕ) (γ_g γ_l γ_c : ℝ) (S : ℕ → Finset ι)
    (xSrv₀ cSrv₀ : E) (xLoc₀ cLoc₀ : ι → E) (g : ℕ → ι → E) :
    scaffoldCSrv τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g 0 = cSrv₀ := by
  simp [scaffoldCSrv, scaffoldRoundState]

/-- Initial worker control `scaffoldCLoc ... 0 = cLoc₀`. -/
@[simp, grind =] theorem scaffoldCLoc_zero (τ : ℕ) (γ_g γ_l γ_c : ℝ) (S : ℕ → Finset ι)
    (xSrv₀ cSrv₀ : E) (xLoc₀ cLoc₀ : ι → E) (g : ℕ → ι → E) :
    scaffoldCLoc τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g 0 = cLoc₀ := by
  simp [scaffoldCLoc, scaffoldRoundState]

/-- Initial worker model `scaffoldXLoc ... 0 i = if i ∈ S 0 then xSrv₀ else xLoc₀ i`. -/
@[simp, grind =] theorem scaffoldXLoc_zero (τ : ℕ) (γ_g γ_l γ_c : ℝ) (S : ℕ → Finset ι)
    (xSrv₀ cSrv₀ : E) (xLoc₀ cLoc₀ : ι → E) (g : ℕ → ι → E) (i : ι) :
    scaffoldXLoc τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g 0 i =
      if i ∈ S 0 then xSrv₀ else xLoc₀ i := by
  simp [scaffoldXLoc, scaffoldRoundState, scaffoldLocalX]

private lemma div_mod_round_offset (τ r t : ℕ) (ht : t < τ) :
    (r * τ + t) / τ = r ∧ (r * τ + t) % τ = t := by
  have hτ : 0 < τ := Nat.lt_of_le_of_lt (Nat.zero_le t) ht
  rw [show r * τ + t = t + τ * r by ring, Nat.add_mul_div_left _ _ hτ, Nat.div_eq_of_lt ht,
    zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  exact ⟨rfl, rfl⟩

/-- The constructive `Scaffold⁺` trajectories satisfy `IsScaffoldPlusSeq` for every `1 ≤ τ`. -/
theorem isScaffoldPlusSeq_scaffoldRec {τ : ℕ} (hτ : 1 ≤ τ) (γ_g γ_l γ_c : ℝ)
    (S : ℕ → Finset ι) (xSrv₀ cSrv₀ : E) (xLoc₀ cLoc₀ : ι → E) (g : ℕ → ι → E) :
    IsScaffoldPlusSeq τ γ_g γ_l γ_c S
      (scaffoldXSrv τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g)
      (scaffoldCSrv τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g)
      (scaffoldXLoc τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g)
      (scaffoldCLoc τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g)
      (scaffoldY τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g) g := by
  refine isScaffoldPlusSeq_iff.mpr ⟨fun r i hi ↦ ?_, fun r t ht ↦ ?_, fun r ↦ ?_⟩
  · obtain ⟨hd0, hm0⟩ := div_mod_round_offset τ r 0 hτ
    rw [add_zero] at hd0 hm0
    refine ⟨?_, fun t ht ↦ ?_⟩
    · cases r <;>
        simp [scaffoldXLoc, scaffoldXSrv, hd0, hm0, scaffoldRoundState, scaffoldLocalX, hi]
    · obtain ⟨hd, _⟩ := div_mod_round_offset τ r t ht
      simp [scaffoldY, scaffoldCSrv, scaffoldCLoc, hd, hi]
  · obtain ⟨hd, hm⟩ := div_mod_round_offset τ r t (Nat.lt_of_succ_lt ht)
    obtain ⟨hd1, hm1⟩ := div_mod_round_offset τ r (t + 1) ht
    have hadd : r * τ + t + 1 = r * τ + (t + 1) := by ring
    refine ⟨by simp [scaffoldXSrv, hadd, hd, hd1], by simp [scaffoldCSrv, hadd, hd, hd1],
      fun i ↦ by simp [scaffoldCLoc, hadd, hd, hd1],
      fun i hi ↦ by simp [scaffoldXLoc, scaffoldCSrv, scaffoldCLoc, hadd, hd, hm, hd1, hm1,
        scaffoldLocalX, hi],
      fun i hi ↦ ⟨by simp [scaffoldXLoc, hadd, hd, hm, hd1, hm1, scaffoldLocalX, hi],
        by simp [scaffoldY, hadd, hd, hd1, hi]⟩⟩
  · have hk_eq : r * τ + τ - 1 = r * τ + (τ - 1) := by omega
    obtain ⟨hd_last, hm_last⟩ := div_mod_round_offset τ r (τ - 1) (by omega)
    obtain ⟨hd_next, hm_next⟩ := div_mod_round_offset τ (r + 1) 0 hτ
    rw [add_zero] at hd_next hm_next
    have hEnd : scaffoldEndX S (scaffoldXLoc τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g)
        (scaffoldCSrv τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g)
        (scaffoldCLoc τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g) g γ_l τ r =
        let st := scaffoldRoundState τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g r
        scaffoldLocalX (S r) γ_l τ r st.2.1 st.2.2.1 st.2.2.2.1 g τ := by
      ext i
      have hstep : ∀ st : E × E × (ι → E) × (ι → E) × (ι → E),
          scaffoldLocalX (S r) γ_l τ r st.2.1 st.2.2.1 st.2.2.2.1 g τ i =
            if i ∈ S r then
              scaffoldLocalX (S r) γ_l τ r st.2.1 st.2.2.1 st.2.2.2.1 g (τ - 1) i -
                γ_l • (st.2.1 + g (r * τ + (τ - 1)) i - st.2.2.2.1 i)
            else scaffoldLocalX (S r) γ_l τ r st.2.1 st.2.2.1 st.2.2.2.1 g (τ - 1) i := by
        intro st; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : τ ≠ 0); rfl
      rw [hstep]
      simp [scaffoldEndX_apply, scaffoldHalfStep_apply, scaffoldXLoc, scaffoldCSrv,
        scaffoldCLoc, hk_eq, hd_last, hm_last]
    have hHalf_mem : ∀ j ∈ S r, scaffoldHalfStep
        (scaffoldXLoc τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g)
        (scaffoldCSrv τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g)
        (scaffoldCLoc τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g) g γ_l τ r j =
        (let st := scaffoldRoundState τ γ_g γ_l γ_c S xSrv₀ cSrv₀ xLoc₀ cLoc₀ g r
         scaffoldLocalX (S r) γ_l τ r st.2.1 st.2.2.1 st.2.2.2.1 g τ j) := fun j hj ↦ by
      simpa [scaffoldEndX_apply, hj] using congrFun hEnd j
    refine ⟨fun j ↦ ?_, ?_, ?_, fun i hi ↦ ⟨?_, ?_⟩⟩
    · by_cases hj : j ∈ S r
      · rw [ite_eq_left_iff.mpr fun hnj ↦ absurd hj hnj, hHalf_mem j hj]
        simp [scaffoldCLoc, scaffoldCSrv, scaffoldXSrv, hk_eq, hd_last, hd_next,
          scaffoldRoundState, hj]
      · simp [scaffoldCLoc, hk_eq, hd_last, hd_next, scaffoldRoundState, hj]
    · simp only [scaffoldXSrv, hk_eq, hd_last, hd_next, scaffoldRoundState]
      congr 2; exact Finset.sum_congr rfl fun j hj ↦ (hHalf_mem j hj).symm ▸ rfl
    · simp only [scaffoldCSrv, scaffoldCLoc, hk_eq, hd_last, hd_next, scaffoldRoundState]
    · rw [hEnd]; simp [scaffoldXLoc, hd_next, hm_next, scaffoldRoundState, scaffoldLocalX, hi]
    · simp [scaffoldY, hk_eq, hd_last, hd_next, scaffoldRoundState, hi]

end ScaffoldPlusAlgorithm

/-! ### 3. Spatio-Temporal Gradient Tracking Reformulation (`prop_reform_scaffold`) -/

section PropReformScaffold

variable {ι E : Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

/-- Within any round `r`, `xSrv`, `cSrv`, and `cLoc` remain constant across all `t < τ`. -/
theorem IsScaffoldPlusSeq.server_and_cLoc_const {τ : ℕ} {γ_g γ_l γ_c : ℝ} {S : ℕ → Finset ι}
    {xSrv cSrv : ℕ → E} {xLoc cLoc y g : ℕ → ι → E}
    (h : IsScaffoldPlusSeq τ γ_g γ_l γ_c S xSrv cSrv xLoc cLoc y g)
    (r : ℕ) {t : ℕ} (ht : t < τ) :
    xSrv (r * τ + t) = xSrv (r * τ) ∧
      cSrv (r * τ + t) = cSrv (r * τ) ∧
      ∀ i, cLoc (r * τ + t) i = cLoc (r * τ) i := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨ihx, ihc, ihcl⟩ := ih (Nat.lt_of_succ_lt ht)
    obtain ⟨hx, hc, hcl, _, _⟩ := h.2.1 r t ht
    rw [show r * τ + (t + 1) = r * τ + t + 1 by ring]
    exact ⟨hx.trans ihx, hc.trans ihc, fun i ↦ (hcl i).trans (ihcl i)⟩

/-- At the start of round `r`, every worker's control variable `cLoc (r * τ) i` equals its value
at `lastSampledTime S τ i r`. -/
theorem IsScaffoldPlusSeq.cLoc_round_eq_lastSampledTime {τ : ℕ} (hτ : 1 ≤ τ)
    {γ_g γ_l γ_c : ℝ} {S : ℕ → Finset ι} {xSrv cSrv : ℕ → E} {xLoc cLoc y g : ℕ → ι → E}
    (h : IsScaffoldPlusSeq τ γ_g γ_l γ_c S xSrv cSrv xLoc cLoc y g) (r : ℕ) (i : ι) :
    cLoc (r * τ) i = cLoc (lastSampledTime S τ i r) i := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases hi : i ∈ S r
    · simp [hi]
    · have hcl := (h.2.2 r).1 i
      have hk : r * τ + τ - 1 = r * τ + (τ - 1) := by omega
      have hconst := (h.server_and_cLoc_const r (t := τ - 1) (by omega)).2.2 i
      rw [lastSampledTime_succ, ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hi,
        hcl, ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hi, hk, hconst, ih]

/-- Local step equations for sampled nodes `i ∈ S r` during `t + 1 < τ`. -/
theorem IsScaffoldPlusSeq.sampled_local_step {τ : ℕ} {γ_g γ_l γ_c : ℝ} {S : ℕ → Finset ι}
    {xSrv cSrv : ℕ → E} {xLoc cLoc y g : ℕ → ι → E}
    (h : IsScaffoldPlusSeq τ γ_g γ_l γ_c S xSrv cSrv xLoc cLoc y g)
    {r t : ℕ} (ht : t + 1 < τ) {i : ι} (hi : i ∈ S r) :
    xLoc (r * τ + t + 1) i = xLoc (r * τ + t) i - γ_l • y (r * τ + t) i ∧
      y (r * τ + t + 1) i = y (r * τ + t) i + g (r * τ + t + 1) i - g (r * τ + t) i := by
  have hy0 := (h.1 r i hi).2 t (Nat.lt_of_succ_lt ht)
  have hy1 := (h.1 r i hi).2 (t + 1) ht
  obtain ⟨_, hc, hcl, hx, _⟩ := h.2.1 r t ht
  refine ⟨by rw [hx i hi, hy0], ?_⟩
  rw [show r * τ + t + 1 = r * τ + (t + 1) by ring] at hc hcl ⊢
  rw [hy1, hc, hcl i, hy0]
  abel

/-- Accumulated local model formula for sampled nodes `i ∈ S r` within round `r`. -/
theorem IsScaffoldPlusSeq.sampled_xLoc_eq {τ : ℕ} {γ_g γ_l γ_c : ℝ} {S : ℕ → Finset ι}
    {xSrv cSrv : ℕ → E} {xLoc cLoc y g : ℕ → ι → E}
    (h : IsScaffoldPlusSeq τ γ_g γ_l γ_c S xSrv cSrv xLoc cLoc y g)
    {r t : ℕ} (ht : t < τ) {i : ι} (hi : i ∈ S r) :
    xLoc (r * τ + t) i = xLoc (r * τ) i - γ_l • ∑ s ∈ Finset.range t, y (r * τ + s) i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show r * τ + (t + 1) = r * τ + t + 1 by ring, (h.sampled_local_step ht hi).1,
      ih (Nat.lt_of_succ_lt ht), Finset.sum_range_succ, smul_add]
    abel

/-- End-of-round half-step `scaffoldHalfStep` equals
`xLoc (r * τ) i - γ_l • ∑ t < τ, y (r * τ + t) i` for every sampled node `i ∈ S r`. -/
theorem IsScaffoldPlusSeq.scaffoldHalfStep_eq {τ : ℕ} (hτ : 1 ≤ τ)
    {γ_g γ_l γ_c : ℝ} {S : ℕ → Finset ι} {xSrv cSrv : ℕ → E} {xLoc cLoc y g : ℕ → ι → E}
    (h : IsScaffoldPlusSeq τ γ_g γ_l γ_c S xSrv cSrv xLoc cLoc y g)
    {r : ℕ} {i : ι} (hi : i ∈ S r) :
    scaffoldHalfStep xLoc cSrv cLoc g γ_l τ r i =
      xLoc (r * τ) i - γ_l • ∑ t ∈ Finset.range τ, y (r * τ + t) i := by
  have hk : r * τ + τ - 1 = r * τ + (τ - 1) := by omega
  have hx := h.sampled_xLoc_eq (t := τ - 1) (by omega) hi
  have hy := (h.1 r i hi).2 (τ - 1) (by omega)
  have hsum := Finset.sum_range_succ (fun s ↦ y (r * τ + s) i) (τ - 1)
  rw [show τ - 1 + 1 = τ by omega] at hsum
  rw [scaffoldHalfStep_apply, hk, hx, ← hy, hsum, smul_add]
  abel

private lemma sum_range_sub_eq_sum_range_add {M : Type*} [AddCommMonoid M]
    (τ r : ℕ) (φ : ℕ → M) :
    ∑ t ∈ Finset.range τ, φ ((r * τ + τ - 1) - t) =
      ∑ t ∈ Finset.range τ, φ (r * τ + t) := by
  have hcongr : ∑ t ∈ Finset.range τ, φ ((r * τ + τ - 1) - t) =
      ∑ t ∈ Finset.range τ, φ (r * τ + (τ - 1 - t)) :=
    Finset.sum_congr rfl fun t ht ↦ by
      have hlt := Finset.mem_range.mp ht
      congr 1; omega
  rw [hcongr, Finset.sum_range_reflect (fun t ↦ φ (r * τ + t)) τ]

/-- End-of-round local control variable identity `c_{i, (r+1)τ} = τ⁻¹ • ∑ t < τ, g_{i, rτ + t}`
for every sampled node `i ∈ S r`. -/
theorem IsScaffoldPlusSeq.sampled_cLoc_next_round {τ : ℕ} (hτ : 1 ≤ τ)
    {γ_g γ_l γ_c : ℝ} (hγl : γ_l ≠ 0) {S : ℕ → Finset ι}
    {xSrv cSrv : ℕ → E} {xLoc cLoc y g : ℕ → ι → E}
    (h : IsScaffoldPlusSeq τ γ_g γ_l γ_c S xSrv cSrv xLoc cLoc y g)
    {r : ℕ} {i : ι} (hi : i ∈ S r) :
    cLoc ((r + 1) * τ) i = (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, g (r * τ + t) i := by
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk : r * τ + τ - 1 = r * τ + (τ - 1) := by omega
  obtain ⟨hxs_const, hcs_const, hcl_const⟩ := h.server_and_cLoc_const r (t := τ - 1) (by omega)
  have hcl_upd := (h.2.2 r).1 i
  rw [ite_eq_left_iff.mpr fun hni ↦ absurd hi hni, h.scaffoldHalfStep_eq hτ hi, hk,
    hxs_const, hcs_const, hcl_const i, ← (h.1 r i hi).1] at hcl_upd
  have hcancel : xLoc (r * τ) i - (xLoc (r * τ) i - γ_l • ∑ t ∈ Finset.range τ, y (r * τ + t) i) =
      γ_l • ∑ t ∈ Finset.range τ, y (r * τ + t) i := by abel
  rw [hcancel, smul_smul, show ((τ : ℝ) * γ_l)⁻¹ * γ_l = (τ : ℝ)⁻¹ by field_simp [hγl]] at hcl_upd
  have hconst_sum : cLoc (r * τ) i - cSrv (r * τ) =
      (τ : ℝ)⁻¹ • ∑ _t ∈ Finset.range τ, (cLoc (r * τ) i - cSrv (r * τ)) := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hτ0, one_smul]
  rw [hcl_upd, hconst_sum, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hlt := Finset.mem_range.mp ht
  obtain ⟨_, hcs_t, hcl_t⟩ := h.server_and_cLoc_const r hlt
  rw [← hcs_t, ← hcl_t i, (h.1 r i hi).2 t hlt]
  abel

/-- Server control update identity `c_{(r+1)τ} = (1 - γ_c) c_{rτ} + (γ_c / |S_r|) ∑_{j ∈ S_r}
τ⁻¹ ∑_{t < τ} y_{j, rτ + t}` whenever `S_r` is nonempty. -/
theorem IsScaffoldPlusSeq.cSrv_next_round_eq {τ : ℕ} (hτ : 1 ≤ τ)
    {γ_g γ_l γ_c : ℝ} (hγl : γ_l ≠ 0) {S : ℕ → Finset ι}
    {xSrv cSrv : ℕ → E} {xLoc cLoc y g : ℕ → ι → E}
    (h : IsScaffoldPlusSeq τ γ_g γ_l γ_c S xSrv cSrv xLoc cLoc y g)
    {r : ℕ} (hSr : (S r).Nonempty) :
    cSrv ((r + 1) * τ) = (1 - γ_c) • cSrv (r * τ) +
      (γ_c / ((S r).card : ℝ)) • ∑ j ∈ S r, (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y (r * τ + t) j := by
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hScard : ((S r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSr.card_pos.ne'
  have hk : r * τ + τ - 1 = r * τ + (τ - 1) := by omega
  obtain ⟨_, hcs_const, hcl_const⟩ := h.server_and_cLoc_const r (t := τ - 1) (by omega)
  have hcs_upd := (h.2.2 r).2.2.1
  rw [hk, hcs_const] at hcs_upd
  have hdiff : ∀ j ∈ S r, cLoc ((r + 1) * τ) j - cLoc (r * τ + (τ - 1)) j =
      ((τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y (r * τ + t) j) - cSrv (r * τ) := by
    intro j hj
    rw [hcl_const j, h.sampled_cLoc_next_round hτ hγl hj]
    have hcl_avg : cLoc (r * τ) j = (τ : ℝ)⁻¹ • ∑ _t ∈ Finset.range τ, cLoc (r * τ) j := by
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hτ0, one_smul]
    have hcs_avg : cSrv (r * τ) = (τ : ℝ)⁻¹ • ∑ _t ∈ Finset.range τ, cSrv (r * τ) := by
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hτ0, one_smul]
    rw [hcl_avg, hcs_avg, ← smul_sub, ← Finset.sum_sub_distrib]
    have hcongr : ∑ x ∈ Finset.range τ, (g (r * τ + x) j - cLoc (r * τ) j) =
        ∑ x ∈ Finset.range τ, (y (r * τ + x) j - cSrv (r * τ)) :=
      Finset.sum_congr rfl fun t ht ↦ by
        have hlt := Finset.mem_range.mp ht
        obtain ⟨_, hcs_t, hcl_t⟩ := h.server_and_cLoc_const r hlt
        rw [← hcs_t, ← hcl_t j, (h.1 r j hj).2 t hlt]; abel
    rw [hcongr, Finset.sum_sub_distrib, smul_sub]
  rw [hcs_upd, Finset.sum_congr rfl hdiff, Finset.sum_sub_distrib, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, div_mul_cancel₀ γ_c hScard, sub_smul,
    one_smul]
  abel

/-- Server model update identity `x_{(r+1)τ} = (1 - γ_g) x_{rτ} + (γ_g / |S_r|) ∑_{j ∈ S_r}
(x_{j, rτ} - γ_l ∑_{t < τ} y_{j, rτ + t})` and simplified form `|S_r|⁻¹ ∑_{j ∈ S_r} (x_{j, rτ} -
γ_g γ_l ∑_{t < τ} y_{j, rτ + t})` whenever `S_r` is nonempty. -/
theorem IsScaffoldPlusSeq.xSrv_next_round_eq {τ : ℕ} (hτ : 1 ≤ τ)
    {γ_g γ_l γ_c : ℝ} {S : ℕ → Finset ι}
    {xSrv cSrv : ℕ → E} {xLoc cLoc y g : ℕ → ι → E}
    (h : IsScaffoldPlusSeq τ γ_g γ_l γ_c S xSrv cSrv xLoc cLoc y g)
    {r : ℕ} (hSr : (S r).Nonempty) :
    xSrv ((r + 1) * τ) = (1 - γ_g) • xSrv (r * τ) +
      (γ_g / ((S r).card : ℝ)) •
        ∑ j ∈ S r, (xLoc (r * τ) j - γ_l • ∑ t ∈ Finset.range τ, y (r * τ + t) j) ∧
    xSrv ((r + 1) * τ) = ((S r).card : ℝ)⁻¹ •
      ∑ j ∈ S r, (xLoc (r * τ) j - (γ_g * γ_l) • ∑ t ∈ Finset.range τ, y (r * τ + t) j) := by
  have hScard : ((S r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSr.card_pos.ne'
  have hk : r * τ + τ - 1 = r * τ + (τ - 1) := by omega
  have hxs_const := (h.server_and_cLoc_const r (t := τ - 1) (by omega)).1
  have hxs_upd := (h.2.2 r).2.1
  rw [hk, hxs_const] at hxs_upd
  have h1 : xSrv ((r + 1) * τ) = (1 - γ_g) • xSrv (r * τ) +
      (γ_g / ((S r).card : ℝ)) •
        ∑ j ∈ S r, (xLoc (r * τ) j - γ_l • ∑ t ∈ Finset.range τ, y (r * τ + t) j) := by
    rw [hxs_upd, Finset.sum_congr rfl fun j hj ↦ by rw [h.scaffoldHalfStep_eq hτ hj],
      Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
      div_mul_cancel₀ γ_g hScard, sub_smul, one_smul]
    abel
  refine ⟨h1, ?_⟩
  have hxs_avg : (1 - γ_g) • xSrv (r * τ) =
      ((1 - γ_g) / ((S r).card : ℝ)) • ∑ j ∈ S r, xLoc (r * τ) j := by
    rw [Finset.sum_congr rfl fun j hj ↦ (h.1 r j hj).1, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_mul_cancel₀ (1 - γ_g) hScard]
  rw [h1, hxs_avg, Finset.sum_sub_distrib, smul_sub, ← add_sub_assoc, ← add_smul,
    show (1 - γ_g) / ((S r).card : ℝ) + γ_g / ((S r).card : ℝ) = ((S r).card : ℝ)⁻¹ by
      rw [← add_div, sub_add_cancel, one_div],
    div_eq_inv_mul, mul_smul, ← Finset.smul_sum, ← smul_sub, smul_smul, Finset.smul_sum,
    ← Finset.sum_sub_distrib]

/-- For unsampled nodes `i ∉ S r`, all associated worker variables `(xLoc, cLoc, y)` remain
unchanged throughout round `r` (and `cLoc ((r + 1) * τ) i = cLoc (r * τ) i`). -/
theorem IsScaffoldPlusSeq.unsampled_const {τ : ℕ} (hτ : 1 ≤ τ)
    {γ_g γ_l γ_c : ℝ} {S : ℕ → Finset ι}
    {xSrv cSrv : ℕ → E} {xLoc cLoc y g : ℕ → ι → E}
    (h : IsScaffoldPlusSeq τ γ_g γ_l γ_c S xSrv cSrv xLoc cLoc y g)
    {r : ℕ} {i : ι} (hi : i ∉ S r) :
    (∀ t < τ, xLoc (r * τ + t) i = xLoc (r * τ) i ∧
      cLoc (r * τ + t) i = cLoc (r * τ) i ∧
      y (r * τ + t) i = y (r * τ) i) ∧
    cLoc ((r + 1) * τ) i = cLoc (r * τ) i ∧
    scaffoldEndX S xLoc cSrv cLoc g γ_l τ r i = xLoc (r * τ) i := by
  have hloc : ∀ t < τ, xLoc (r * τ + t) i = xLoc (r * τ) i ∧
      cLoc (r * τ + t) i = cLoc (r * τ) i ∧
      y (r * τ + t) i = y (r * τ) i := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨ihx, ihc, ihy⟩ := ih (Nat.lt_of_succ_lt ht)
      obtain ⟨_, _, hcl, _, huns⟩ := h.2.1 r t ht
      obtain ⟨hux, huy⟩ := huns i hi
      rw [show r * τ + (t + 1) = r * τ + t + 1 by ring]
      exact ⟨hux.trans ihx, (hcl i).trans ihc, huy.trans ihy⟩
  have hk : r * τ + τ - 1 = r * τ + (τ - 1) := by omega
  obtain ⟨hx_last, hcl_last, _⟩ := hloc (τ - 1) (by omega)
  refine ⟨hloc, ?_, ?_⟩
  · have hcl_next := (h.2.2 r).1 i
    rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hi, hk, hcl_last] at hcl_next
    exact hcl_next
  · simp [scaffoldEndX_apply, hi, hk, hx_last]

/-- Complete `ST-GT` reformulation of `Scaffold⁺`: round-boundary updates for `(xLoc, y)` (both
the `γ_g` convex-combination form and the simplified server-broadcast form), local `ST-GT` steps
within each round, running-average gradient formula for `cLoc ((r + 1) * τ)`, and invariance of
unsampled nodes `i ∉ S r`. -/
theorem prop_reform_scaffold {τ : ℕ} (hτ : 1 ≤ τ) {γ_g γ_l γ_c : ℝ} (hγl : γ_l ≠ 0)
    {S : ℕ → Finset ι} {xSrv cSrv : ℕ → E} {xLoc cLoc y g : ℕ → ι → E}
    (h : IsScaffoldPlusSeq τ γ_g γ_l γ_c S xSrv cSrv xLoc cLoc y g) :
    (∀ r i, i ∈ S r →
      xLoc (r * τ) i = xSrv (r * τ) ∧
        cLoc (r * τ) i = cLoc (lastSampledTime S τ i r) i) ∧
    (∀ r, 1 ≤ r → (S (r - 1)).Nonempty → ∀ i ∈ S r,
      let k := r * τ - 1
      xLoc (r * τ) i = (1 - γ_g) • xSrv ((r - 1) * τ) +
        (γ_g / ((S (r - 1)).card : ℝ)) •
          ∑ j ∈ S (r - 1), (xLoc ((r - 1) * τ) j - γ_l • ∑ t ∈ Finset.range τ, y (k - t) j) ∧
      xLoc (r * τ) i = ((S (r - 1)).card : ℝ)⁻¹ •
        ∑ j ∈ S (r - 1),
          (xLoc ((r - 1) * τ) j - (γ_g * γ_l) • ∑ t ∈ Finset.range τ, y (k - t) j) ∧
      y (r * τ) i = (1 - γ_c) • cSrv ((r - 1) * τ) +
        (γ_c / ((S (r - 1)).card : ℝ)) •
          ∑ j ∈ S (r - 1), (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y (k - t) j +
        g (r * τ) i - cLoc (lastSampledTime S τ i r) i) ∧
    (∀ r t, t + 1 < τ → ∀ i ∈ S r,
      xLoc (r * τ + t + 1) i = xLoc (r * τ + t) i - γ_l • y (r * τ + t) i ∧
        y (r * τ + t + 1) i = y (r * τ + t) i + g (r * τ + t + 1) i - g (r * τ + t) i) ∧
    (∀ r, ∀ i ∈ S r,
      cLoc ((r + 1) * τ) i = (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, g (r * τ + t) i) ∧
    (∀ r i, i ∉ S r →
      (∀ t < τ, xLoc (r * τ + t) i = xLoc (r * τ) i ∧
        cLoc (r * τ + t) i = cLoc (r * τ) i ∧
        y (r * τ + t) i = y (r * τ) i) ∧
      cLoc ((r + 1) * τ) i = cLoc (r * τ) i ∧
      (1 ≤ r → xLoc (r * τ) i = scaffoldEndX S xLoc cSrv cLoc g γ_l τ (r - 1) i ∧
        y (r * τ) i = y (r * τ - 1) i ∧
        (i ∉ S (r - 1) →
          xLoc (r * τ) i = xLoc ((r - 1) * τ) i ∧
            cLoc (r * τ) i = cLoc ((r - 1) * τ) i ∧
            y (r * τ) i = y ((r - 1) * τ) i))) := by
  refine ⟨fun r i hi ↦ ⟨(h.1 r i hi).1, h.cLoc_round_eq_lastSampledTime hτ r i⟩,
    fun r hr hSr i hi ↦ ?_, fun r t ht i hi ↦ h.sampled_local_step ht hi,
    fun r i hi ↦ h.sampled_cLoc_next_round hτ hγl hi, fun r i hi ↦ ?_⟩
  · have hr_eq : (r - 1 + 1) * τ = r * τ := by rw [Nat.sub_add_cancel hr]
    have hk_eq : r * τ - 1 = (r - 1) * τ + τ - 1 := by
      have : r * τ = (r - 1) * τ + τ := by
        calc r * τ = (r - 1 + 1) * τ := by rw [Nat.sub_add_cancel hr]
          _ = (r - 1) * τ + τ := by rw [Nat.succ_mul]
      omega
    obtain ⟨hxs1, hxs2⟩ := h.xSrv_next_round_eq hτ hSr
    have hcs := h.cSrv_next_round_eq hτ hγl hSr
    rw [hr_eq] at hxs1 hxs2 hcs
    have hx_init := (h.1 r i hi).1
    have hy_init := (h.1 r i hi).2 0 hτ
    rw [add_zero] at hy_init
    have hsum_y : ∀ j, ∑ t ∈ Finset.range τ, y ((r * τ - 1) - t) j =
        ∑ t ∈ Finset.range τ, y ((r - 1) * τ + t) j := fun j ↦ by
      rw [hk_eq]
      exact sum_range_sub_eq_sum_range_add τ (r - 1) (fun m ↦ y m j)
    refine ⟨?_, ?_, ?_⟩
    · rw [hx_init, hxs1]
      congr 2
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hsum_y j]
    · rw [hx_init, hxs2]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hsum_y j]
    · rw [hy_init, hcs, h.cLoc_round_eq_lastSampledTime hτ r i]
      congr 2
      congr 2
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hsum_y j]
  · obtain ⟨hloc, hcl_next, _⟩ := h.unsampled_const hτ hi
    refine ⟨hloc, hcl_next, fun hr ↦ ?_⟩
    have hr_eq : r - 1 + 1 = r := Nat.sub_add_cancel hr
    have hk_eq : (r - 1) * τ + τ - 1 = r * τ - 1 := by
      have : r * τ = (r - 1) * τ + τ := by
        calc r * τ = (r - 1 + 1) * τ := by rw [hr_eq]
          _ = (r - 1) * τ + τ := by rw [Nat.succ_mul]
      omega
    have hbnd := (h.2.2 (r - 1)).2.2.2 i (by rwa [hr_eq])
    rw [hr_eq, hk_eq] at hbnd
    refine ⟨hbnd.1, hbnd.2, fun hi_prev ↦ ?_⟩
    obtain ⟨hloc_prev, hcl_prev, hend_prev⟩ := h.unsampled_const hτ hi_prev
    rw [hr_eq] at hcl_prev
    have hy_prev := (hloc_prev (τ - 1) (by omega)).2.2
    rw [show (r - 1) * τ + (τ - 1) = r * τ - 1 by omega] at hy_prev
    exact ⟨hbnd.1.trans hend_prev, hcl_prev, hbnd.2.trans hy_prev⟩

end PropReformScaffold

end Papers.arxiv_2512_01732
