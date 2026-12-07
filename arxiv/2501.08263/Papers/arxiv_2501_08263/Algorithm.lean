module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Sayantan Choudhury, Nicolas
   Loizou, "Multiplayer Federated Learning: Reaching Equilibrium with Less Communication",
   arXiv:2501.08263 (v1), https://arxiv.org/abs/2501.08263. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08263.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# PEARL-SGD Algorithm, Stochastic Variance Assumption, and Adaptedness

This module formalizes deterministic and stochastic `PEARL-SGD` (Algorithm 1 of
Yoon–Choudhury–Loizou, `arXiv:2501.08263v2`), the bounded-variance oracle assumption `(BV)` along
a discrete filtration `ℱ`, and the adaptedness and `L²`-integrability of `PEARL-SGD` iterates.

## Main declarations

- `Papers.arxiv_2501_08263.pearlDetState`, `Papers.arxiv_2501_08263.pearlDet`:
  deterministic (full-batch) `PEARL-SGD` iterates.
- `Papers.arxiv_2501_08263.pearlStochState`, `Papers.arxiv_2501_08263.pearlStoch`:
  stochastic `PEARL-SGD` iterates.
- `Papers.arxiv_2501_08263.HasStochBV`, `Papers.arxiv_2501_08263.totalVariance`:
  assumption `(BV)` (`assumption:noise`) and aggregate variance bound `σ² = ∑ σ_i²`.
- `Papers.arxiv_2501_08263.pearlStoch_stronglyMeasurable_memLp`: adaptedness (`ℱ k`-strong
  measurability) and `L²(P)` integrability of `pearlStoch` iterates.
- `Papers.arxiv_2501_08263.pearlDet_eq_pearlStoch_punit`: reduction of deterministic
  `pearlDet` to stochastic `pearlStoch` over `PUnit` with zero oracle variance.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2501_08263

section Algorithm1

variable {ι : Type*} {E : ι → Type*}

/-- State pair `(xSync, xCurr)` of **Deterministic `PEARL-SGD`** (`alg:playerwise-local-gradient`,
`1_arxiv.tex:356-374`), where `xSync` holds the most recent broadcast strategy `x_{τ * (k / τ)}`
and `xCurr` is the current iterate `x_k`. -/
noncomputable def pearlDetState [DecidableEq ι] [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (G : MpFLGame ι E) (γ : ℕ → ℝ) (τ : ℕ) (x₀ : PiLp 2 E) : ℕ → PiLp 2 E × PiLp 2 E
  | 0 => (x₀, x₀)
  | k + 1 =>
    let st := pearlDetState G γ τ x₀ k
    let xNext := WithLp.toLp 2 fun i ↦
      st.2.ofLp i - γ k • G.grad i (updatePlayer st.1 i (st.2.ofLp i))
    (if (k + 1) % τ = 0 then xNext else st.1, xNext)

/-- Iterate sequence of **Deterministic `PEARL-SGD`** (`alg:playerwise-local-gradient`,
`1_arxiv.tex:356-374`). -/
noncomputable def pearlDet [DecidableEq ι] [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (G : MpFLGame ι E) (γ : ℕ → ℝ) (τ : ℕ) (x₀ : PiLp 2 E) (k : ℕ) : PiLp 2 E :=
  (pearlDetState G γ τ x₀ k).2

/-- Base case `pearlDet G γ τ x₀ 0 = x₀`. -/
@[simp]
theorem pearlDet_zero [DecidableEq ι] [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (G : MpFLGame ι E) (γ : ℕ → ℝ) (τ : ℕ) (x₀ : PiLp 2 E) :
    pearlDet G γ τ x₀ 0 = x₀ := by
  simp [pearlDet, pearlDetState]

/-- Synchronization invariant for `pearlDetState`: for `0 < τ`, the anchor component at step `k`
equals `pearlDet G γ τ x₀ (τ * (k / τ))`. -/
theorem pearlDetState_fst_eq [DecidableEq ι] [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (G : MpFLGame ι E) (γ : ℕ → ℝ) {τ : ℕ} (hτ : 0 < τ) (x₀ : PiLp 2 E) :
    ∀ k : ℕ, (pearlDetState G γ τ x₀ k).1 = pearlDet G γ τ x₀ (τ * (k / τ))
  | 0 => by simp [pearlDet, pearlDetState]
  | k + 1 => by
    have ih := pearlDetState_fst_eq G γ hτ x₀ k
    simp only [pearlDetState]
    by_cases hmod : (k + 1) % τ = 0
    · have hdiv : τ * ((k + 1) / τ) = k + 1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      simp only [hmod, ↓reduceIte, hdiv]
      simp [pearlDet, pearlDetState]
    · have hdiv_eq : (k + 1) / τ = k / τ := by
        have hk : k + 1 = τ * ((k + 1) / τ) + (k + 1) % τ := (Nat.div_add_mod (k + 1) τ).symm
        have hm_pos : 0 < (k + 1) % τ := Nat.pos_of_ne_zero hmod
        have hk' : k = τ * ((k + 1) / τ) + ((k + 1) % τ - 1) := by omega
        have hrem : (k + 1) % τ - 1 < τ :=
          lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt (k + 1) hτ)
        conv_rhs => rw [hk', Nat.mul_add_div hτ, Nat.div_eq_of_lt hrem, add_zero]
      simp only [hmod, ↓reduceIte, hdiv_eq, ih]

/-- Step formula matching Algorithm 1 (`1_arxiv.tex:367-368`) for `0 < τ`. -/
theorem pearlDet_succ [DecidableEq ι] [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (G : MpFLGame ι E) (γ : ℕ → ℝ) {τ : ℕ} (hτ : 0 < τ) (x₀ : PiLp 2 E) (k : ℕ) :
    pearlDet G γ τ x₀ (k + 1) =
      WithLp.toLp 2 fun i ↦
        (pearlDet G γ τ x₀ k).ofLp i -
          γ k • G.grad i (updatePlayer (pearlDet G γ τ x₀ (τ * (k / τ))) i
            ((pearlDet G γ τ x₀ k).ofLp i)) := by
  simp only [pearlDet, pearlDetState, pearlDetState_fst_eq G γ hτ x₀ k]

/-- Coordinate step identity inside round `p` (`k = τ * p + t`, `t < τ`) for `pearlDet`. -/
theorem pearlDet_round_step [DecidableEq ι] [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (G : MpFLGame ι E) (γ : ℕ → ℝ) {τ : ℕ} (x₀ : PiLp 2 E) (p t : ℕ) (ht : t < τ) (i : ι) :
    (pearlDet G γ τ x₀ (τ * p + t + 1)).ofLp i =
      (pearlDet G γ τ x₀ (τ * p + t)).ofLp i -
        γ (τ * p + t) • G.grad i
          (updatePlayer (pearlDet G γ τ x₀ (τ * p)) i
            ((pearlDet G γ τ x₀ (τ * p + t)).ofLp i)) := by
  have hτ : 0 < τ := Nat.zero_lt_of_lt ht
  have hdiv : (τ * p + t) / τ = p := by
    rw [Nat.mul_add_div hτ, Nat.div_eq_of_lt ht, add_zero]
  rw [pearlDet_succ G γ hτ x₀ (τ * p + t), hdiv]

/-- State pair `(xSync, xCurr)` of **Stochastic `PEARL-SGD`** (`alg:playerwise-local-gradient`,
`1_arxiv.tex:356-374`). -/
noncomputable def pearlStochState {Ω : Type*} [DecidableEq ι]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i)
    (γ : ℕ → ℝ) (τ : ℕ) (x₀ : Ω → PiLp 2 E) : ℕ → Ω → PiLp 2 E × PiLp 2 E
  | 0, ω => (x₀ ω, x₀ ω)
  | k + 1, ω =>
    let st := pearlStochState gStoch γ τ x₀ k ω
    let xNext := WithLp.toLp 2 fun i ↦
      st.2.ofLp i - γ k • gStoch i k ω (updatePlayer st.1 i (st.2.ofLp i))
    (if (k + 1) % τ = 0 then xNext else st.1, xNext)

/-- Iterate sequence of **Stochastic `PEARL-SGD`** (`alg:playerwise-local-gradient`,
`1_arxiv.tex:356-374`). -/
noncomputable def pearlStoch {Ω : Type*} [DecidableEq ι]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i)
    (γ : ℕ → ℝ) (τ : ℕ) (x₀ : Ω → PiLp 2 E) (k : ℕ) (ω : Ω) : PiLp 2 E :=
  (pearlStochState gStoch γ τ x₀ k ω).2

/-- Base case `pearlStoch gStoch γ τ x₀ 0 = x₀`. -/
@[simp]
theorem pearlStoch_zero {Ω : Type*} [DecidableEq ι]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i) (γ : ℕ → ℝ) (τ : ℕ) (x₀ : Ω → PiLp 2 E) :
    pearlStoch gStoch γ τ x₀ 0 = x₀ := by
  ext ω i
  simp [pearlStoch, pearlStochState]

/-- Synchronization invariant for `pearlStochState` when `0 < τ`. -/
theorem pearlStochState_fst_eq {Ω : Type*} [DecidableEq ι]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i) (γ : ℕ → ℝ) {τ : ℕ} (hτ : 0 < τ)
    (x₀ : Ω → PiLp 2 E) :
    ∀ (k : ℕ) (ω : Ω),
      (pearlStochState gStoch γ τ x₀ k ω).1 = pearlStoch gStoch γ τ x₀ (τ * (k / τ)) ω
  | 0, ω => by simp [pearlStoch, pearlStochState]
  | k + 1, ω => by
    have ih := pearlStochState_fst_eq gStoch γ hτ x₀ k ω
    simp only [pearlStochState]
    by_cases hmod : (k + 1) % τ = 0
    · have hdiv : τ * ((k + 1) / τ) = k + 1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      simp only [hmod, ↓reduceIte, hdiv]
      simp [pearlStoch, pearlStochState]
    · have hdiv_eq : (k + 1) / τ = k / τ := by
        have hk : k + 1 = τ * ((k + 1) / τ) + (k + 1) % τ := (Nat.div_add_mod (k + 1) τ).symm
        have hm_pos : 0 < (k + 1) % τ := Nat.pos_of_ne_zero hmod
        have hk' : k = τ * ((k + 1) / τ) + ((k + 1) % τ - 1) := by omega
        have hrem : (k + 1) % τ - 1 < τ :=
          lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt (k + 1) hτ)
        conv_rhs => rw [hk', Nat.mul_add_div hτ, Nat.div_eq_of_lt hrem, add_zero]
      simp only [hmod, ↓reduceIte, hdiv_eq, ih]

/-- Step formula matching Algorithm 1 (`1_arxiv.tex:367-368`) for `pearlStoch` with `0 < τ`. -/
theorem pearlStoch_succ {Ω : Type*} [DecidableEq ι]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i) (γ : ℕ → ℝ) {τ : ℕ} (hτ : 0 < τ)
    (x₀ : Ω → PiLp 2 E) (k : ℕ) (ω : Ω) :
    pearlStoch gStoch γ τ x₀ (k + 1) ω =
      WithLp.toLp 2 fun i ↦
        (pearlStoch gStoch γ τ x₀ k ω).ofLp i -
          γ k • gStoch i k ω
            (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * (k / τ)) ω) i
              ((pearlStoch gStoch γ τ x₀ k ω).ofLp i)) := by
  simp only [pearlStoch, pearlStochState, pearlStochState_fst_eq gStoch γ hτ x₀ k ω]

/-- Coordinate step identity inside round `p` (`k = τ * p + t`, `t < τ`) for `pearlStoch`. -/
theorem pearlStoch_round_step {Ω : Type*} [DecidableEq ι]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i) (γ : ℕ → ℝ) {τ : ℕ} (x₀ : Ω → PiLp 2 E)
    (p t : ℕ) (ht : t < τ) (ω : Ω) (i : ι) :
    (pearlStoch gStoch γ τ x₀ (τ * p + t + 1) ω).ofLp i =
      (pearlStoch gStoch γ τ x₀ (τ * p + t) ω).ofLp i -
        γ (τ * p + t) • gStoch i (τ * p + t) ω
          (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω) i
            ((pearlStoch gStoch γ τ x₀ (τ * p + t) ω).ofLp i)) := by
  have hτ : 0 < τ := Nat.zero_lt_of_lt ht
  have hdiv : (τ * p + t) / τ = p := by
    rw [Nat.mul_add_div hτ, Nat.div_eq_of_lt ht, add_zero]
  rw [pearlStoch_succ gStoch γ hτ x₀ (τ * p + t) ω, hdiv]

/-- Deterministic `pearlDet` equals `pearlStoch` over `PUnit` with oracle
`fun i _ _ y ↦ G.grad i y`. -/
theorem pearlDet_eq_pearlStoch_punit [DecidableEq ι] [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℝ (E i)] (G : MpFLGame ι E) (γ : ℕ → ℝ) (τ : ℕ) (x₀ : PiLp 2 E) (k : ℕ) :
    pearlDet G γ τ x₀ k =
      pearlStoch (fun i _ (_ : PUnit) y ↦ G.grad i y) γ τ (fun _ ↦ x₀) k () := by
  change (pearlDetState G γ τ x₀ k).2 =
    (pearlStochState (fun i _ (_ : PUnit) y ↦ G.grad i y) γ τ (fun _ ↦ x₀) k ()).2
  suffices h : pearlDetState G γ τ x₀ k =
      pearlStochState (fun i _ (_ : PUnit) y ↦ G.grad i y) γ τ (fun _ ↦ x₀) k () by
    rw [h]
  induction k with
  | zero => rfl
  | succ k ih => simp [pearlDetState, pearlStochState, ih]

end Algorithm1

section StochasticAssumptions

variable {ι : Type*} {E : ι → Type*}

/-- Assumption **(BV)** (`assumption:noise`, `1_arxiv.tex:286-292`) formulated along a discrete
filtration `ℱ : Filtration ℕ m₀` on a probability space `(Ω, m₀, P)`: at every step `k`, for any
`ℱ k`-measurable `L²` query `Y : Ω → PiLp 2 E`, the stochastic gradient oracle `gStoch i k · (Y ·)`
is `ℱ (k + 1)`-strongly measurable, `L²`-integrable, unbiased given `ℱ k` with mean
`G.grad i (Y ·)`, and has conditional variance bounded a.e. by `(σ i)^2`. -/
structure HasStochBV {Ω : Type*} {m₀ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)]
    (P : Measure[m₀] Ω) (ℱ : MeasureTheory.Filtration ℕ m₀)
    (G : MpFLGame ι E) (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i) (σ : ι → ℝ) : Prop where
  /-- Nonnegativity of playerwise noise standard-deviation bounds `σ i`. -/
  sigma_nonneg : ∀ i, 0 ≤ σ i
  /-- Composition with `G.grad i` preserves strong measurability with respect to any sub-σ-algebra
  `m` (automatically satisfied whenever `G.grad i` is continuous). -/
  grad_stronglyMeasurable : ∀ (i : ι) (m : MeasurableSpace Ω) (Y : Ω → PiLp 2 E),
    StronglyMeasurable[m] Y → StronglyMeasurable[m] (fun ω ↦ G.grad i (Y ω))
  /-- `ℱ (k + 1)`-strong measurability and `L²(P)` integrability of oracle evaluations on `ℱ k`
  queries. -/
  oracle_memLp : ∀ (i : ι) (k : ℕ) (Y : Ω → PiLp 2 E),
    StronglyMeasurable[ℱ k] Y → MemLp Y 2 P →
      StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ gStoch i k ω (Y ω)) ∧
        MemLp (fun ω ↦ gStoch i k ω (Y ω)) 2 P
  /-- Unbiasedness of player `i`'s stochastic gradient conditioned on `ℱ k`. -/
  unbiased : ∀ (i : ι) (k : ℕ) (Y : Ω → PiLp 2 E),
    StronglyMeasurable[ℱ k] Y → MemLp Y 2 P →
      P[fun ω ↦ gStoch i k ω (Y ω) | ℱ k] =ᵐ[P] fun ω ↦ G.grad i (Y ω)
  /-- Conditional bounded variance `(BV)` (`1_arxiv.tex:290`):
  `𝔼[‖gStoch i k (Y) - ∇f_i(Y)‖² | ℱ_k] ≤ σ_i²`. -/
  var_le : ∀ (i : ι) (k : ℕ) (Y : Ω → PiLp 2 E),
    StronglyMeasurable[ℱ k] Y → MemLp Y 2 P →
      P[fun ω ↦ ‖gStoch i k ω (Y ω) - G.grad i (Y ω)‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ (σ i) ^ 2

/-- Sum of squared player noise parameters `σ² = ∑_{i=1}^n σ_i²` (`1_arxiv.tex:460`). -/
@[expose] def totalVariance [Fintype ι] (σ : ι → ℝ) : ℝ := ∑ i : ι, σ i ^ 2

/-- Definitional formula for `totalVariance`. -/
theorem totalVariance_def [Fintype ι] (σ : ι → ℝ) : totalVariance σ = ∑ i : ι, σ i ^ 2 := rfl

/-- Nonnegativity of `totalVariance σ`. -/
theorem totalVariance_nonneg [Fintype ι] (σ : ι → ℝ) : 0 ≤ totalVariance σ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end StochasticAssumptions

section Adaptedness

variable {ι Ω : Type*} {E : ι → Type*} {m₀ : MeasurableSpace Ω}

private lemma continuous_singleLp [DecidableEq ι] [∀ i, TopologicalSpace (E i)]
    [∀ i, Zero (E i)] (i : ι) :
    Continuous (fun y : E i ↦ WithLp.toLp 2 (Pi.single i y)) := by
  refine (PiLp.continuous_toLp 2 E).comp (continuous_pi fun j ↦ ?_)
  by_cases h : j = i
  · subst h
    simp only [Pi.single_eq_same]
    exact continuous_id
  · simp only [Pi.single_eq_of_ne h]
    exact continuous_const

private lemma toLp_eq_sum_singleLp [Fintype ι] [DecidableEq ι]
    [∀ i, AddCommGroup (E i)] (z : ∀ i, E i) :
    WithLp.toLp 2 z = ∑ i : ι, WithLp.toLp 2 (Pi.single i (z i)) := by
  ext j
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact Pi.single_eq_of_ne (Ne.symm hij) _
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Coordinate projection `x ↦ x.ofLp i` on `PiLp 2 E` preserves `m`-strong measurability. -/
theorem stronglyMeasurable_ofLp [∀ i, TopologicalSpace (E i)]
    {m : MeasurableSpace Ω} {X : Ω → PiLp 2 E}
    (hX : StronglyMeasurable[m] X) (i : ι) :
    StronglyMeasurable[m] (fun ω ↦ (X ω).ofLp i) :=
  (PiLp.continuous_apply 2 E i).comp_stronglyMeasurable hX

/-- Assembling `PiLp 2 E` from `m`-strongly measurable coordinate maps preserves `m`-strong
measurability. -/
theorem stronglyMeasurable_toLp [Finite ι] [∀ i, NormedAddCommGroup (E i)]
    {m : MeasurableSpace Ω} {Z : ∀ i : ι, Ω → E i}
    (hZ : ∀ i, StronglyMeasurable[m] (Z i)) :
    StronglyMeasurable[m] (fun ω ↦ WithLp.toLp 2 (fun i ↦ Z i ω)) := by
  classical
  let _ := Fintype.ofFinite ι
  have heq : (fun ω ↦ WithLp.toLp 2 (fun i ↦ Z i ω)) =
      ∑ i : ι, fun ω ↦ WithLp.toLp 2 (Pi.single i (Z i ω)) := by
    ext ω j
    simp only [Finset.sum_apply]
    exact congrArg (fun x : PiLp 2 E ↦ x.ofLp j) (toLp_eq_sum_singleLp (E := E) fun i ↦ Z i ω)
  rw [heq]
  refine Finset.sum_induction _ (fun g ↦ StronglyMeasurable[m] g)
    (fun _ _ hg hh ↦ hg.add hh) stronglyMeasurable_const fun i _ ↦ ?_
  exact (continuous_singleLp (E := E) i).comp_stronglyMeasurable (hZ i)

/-- Updating player `i` preserves `m`-strong measurability. -/
theorem stronglyMeasurable_updatePlayer [DecidableEq ι] [∀ j, TopologicalSpace (E j)]
    {m : MeasurableSpace Ω} {X : Ω → PiLp 2 E} (i : ι) {Y : Ω → E i}
    (hX : StronglyMeasurable[m] X) (hY : StronglyMeasurable[m] Y) :
    StronglyMeasurable[m] (fun ω ↦ updatePlayer (X ω) i (Y ω)) :=
  (continuous_updatePlayer_prod (E := E) i).comp_stronglyMeasurable (hX.prodMk hY)

/-- Coordinate projection `x ↦ x.ofLp i` preserves `L²(P)` membership. -/
theorem memLp_ofLp [Fintype ι] [∀ i, NormedAddCommGroup (E i)]
    {P : Measure[m₀] Ω} {X : Ω → PiLp 2 E}
    (hX : MemLp X 2 P) (i : ι) :
    MemLp (fun ω ↦ (X ω).ofLp i) 2 P := by
  have hcont : Continuous (fun x : PiLp 2 E ↦ x.ofLp i) := PiLp.continuous_apply 2 E i
  have hsm : AEStronglyMeasurable (fun ω ↦ (X ω).ofLp i) P :=
    hcont.comp_aestronglyMeasurable hX.aestronglyMeasurable
  refine hX.mono hsm (ae_of_all P fun ω ↦ ?_)
  have hsq : ‖(X ω).ofLp i‖ ^ 2 ≤ ‖X ω‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 E]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(X ω).ofLp j‖) (Finset.mem_univ i)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Finite assembly into `PiLp 2 E` preserves `L²(P)` membership. -/
theorem memLp_toLp [Fintype ι] [∀ i, NormedAddCommGroup (E i)]
    {P : Measure[m₀] Ω} {Z : ∀ i : ι, Ω → E i}
    (hZ : ∀ i, MemLp (Z i) 2 P) :
    MemLp (fun ω ↦ WithLp.toLp 2 (fun i ↦ Z i ω)) 2 P := by
  classical
  have heq : (fun ω ↦ WithLp.toLp 2 (fun i ↦ Z i ω)) =
      ∑ i : ι, fun ω ↦ WithLp.toLp 2 (Pi.single i (Z i ω)) := by
    ext ω j
    simp only [Finset.sum_apply]
    exact congrArg (fun x : PiLp 2 E ↦ x.ofLp j) (toLp_eq_sum_singleLp (E := E) fun i ↦ Z i ω)
  rw [heq]
  refine Finset.sum_induction _ (fun g ↦ MemLp g 2 P)
    (fun _ _ hg hh ↦ hg.add hh) (MemLp.zero (p := 2)) fun i _ ↦ ?_
  have hsm : AEStronglyMeasurable (fun ω ↦ WithLp.toLp 2 (Pi.single i (Z i ω))) P :=
    (continuous_singleLp (E := E) i).comp_aestronglyMeasurable (hZ i).aestronglyMeasurable
  refine (hZ i).mono hsm (ae_of_all P fun ω ↦ ?_)
  have hsq : ‖WithLp.toLp 2 (Pi.single i (Z i ω))‖ ^ 2 = ‖Z i ω‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 E, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le

/-- Updating player `i` preserves `L²(P)` membership. -/
theorem memLp_updatePlayer [Fintype ι] [DecidableEq ι] [∀ j, NormedAddCommGroup (E j)]
    {P : Measure[m₀] Ω} {X : Ω → PiLp 2 E} (i : ι) {Y : Ω → E i}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    MemLp (fun ω ↦ updatePlayer (X ω) i (Y ω)) 2 P := by
  refine memLp_toLp (E := E) fun j ↦ ?_
  by_cases hj : j = i
  · subst hj
    simpa [updatePlayer_apply] using hY
  · simpa [updatePlayer_apply, Function.update_of_ne hj] using memLp_ofLp hX j

/-- Stochastic `PEARL-SGD` iterates are `ℱ k`-strongly measurable and `L²(P)`-integrable for every
step `k`, and their synchronization anchor `(pearlStochState ... k ·).1` is `ℱ k`-strongly
measurable and `L²(P)`-integrable. -/
theorem pearlStoch_stronglyMeasurable_memLp [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {P : Measure[m₀] Ω} {ℱ : MeasureTheory.Filtration ℕ m₀} {G : MpFLGame ι E}
    {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {σ : ι → ℝ}
    (hbv : HasStochBV P ℱ G gStoch σ) (γ : ℕ → ℝ) (τ : ℕ)
    {x₀ : Ω → PiLp 2 E} (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P) :
    ∀ k : ℕ,
      StronglyMeasurable[ℱ k] (fun ω ↦ (pearlStochState gStoch γ τ x₀ k ω).1) ∧
      MemLp (fun ω ↦ (pearlStochState gStoch γ τ x₀ k ω).1) 2 P ∧
      StronglyMeasurable[ℱ k] (pearlStoch gStoch γ τ x₀ k) ∧
      MemLp (pearlStoch gStoch γ τ x₀ k) 2 P
  | 0 => ⟨hx₀m, hx₀lp, hx₀m, hx₀lp⟩
  | k + 1 => by
    obtain ⟨h1m, h1lp, h2m, h2lp⟩ :=
      pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp k
    have hq : ∀ i : ι,
        StronglyMeasurable[ℱ k]
          (fun ω ↦ updatePlayer (pearlStochState gStoch γ τ x₀ k ω).1 i
            ((pearlStoch gStoch γ τ x₀ k ω).ofLp i)) ∧
        MemLp
          (fun ω ↦ updatePlayer (pearlStochState gStoch γ τ x₀ k ω).1 i
            ((pearlStoch gStoch γ τ x₀ k ω).ofLp i)) 2 P := fun i ↦
      ⟨stronglyMeasurable_updatePlayer i h1m (stronglyMeasurable_ofLp h2m i),
       memLp_updatePlayer i h1lp (memLp_ofLp h2lp i)⟩
    have hg : ∀ i : ι,
        StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ gStoch i k ω
          (updatePlayer (pearlStochState gStoch γ τ x₀ k ω).1 i
            ((pearlStoch gStoch γ τ x₀ k ω).ofLp i))) ∧
        MemLp (fun ω ↦ gStoch i k ω
          (updatePlayer (pearlStochState gStoch γ τ x₀ k ω).1 i
            ((pearlStoch gStoch γ τ x₀ k ω).ofLp i))) 2 P := fun i ↦
      hbv.oracle_memLp i k _ (hq i).1 (hq i).2
    have h2m' : StronglyMeasurable[ℱ (k + 1)] (pearlStoch gStoch γ τ x₀ k) :=
      h2m.mono (ℱ.mono (Nat.le_succ k))
    have h1m' : StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ (pearlStochState gStoch γ τ x₀ k ω).1) :=
      h1m.mono (ℱ.mono (Nat.le_succ k))
    let xNext : Ω → PiLp 2 E := fun ω ↦ WithLp.toLp 2 fun i ↦
      (pearlStochState gStoch γ τ x₀ k ω).2.ofLp i -
        γ k • gStoch i k ω
          (updatePlayer (pearlStochState gStoch γ τ x₀ k ω).1 i
            ((pearlStochState gStoch γ τ x₀ k ω).2.ofLp i))
    have hnextm : StronglyMeasurable[ℱ (k + 1)] xNext := by
      refine stronglyMeasurable_toLp fun i ↦ ?_
      exact (stronglyMeasurable_ofLp h2m' i).sub ((hg i).1.const_smul (γ k))
    have hnextlp : MemLp xNext 2 P := by
      refine memLp_toLp (E := E) fun i ↦ ?_
      exact (memLp_ofLp h2lp i).sub ((hg i).2.const_smul (γ k))
    refine ⟨?_, ?_, hnextm, hnextlp⟩
    · by_cases hmod : (k + 1) % τ = 0
      · simpa only [pearlStochState, hmod, ↓reduceIte] using hnextm
      · simpa only [pearlStochState, hmod, ↓reduceIte] using h1m'
    · by_cases hmod : (k + 1) % τ = 0
      · simpa only [pearlStochState, hmod, ↓reduceIte] using hnextlp
      · simpa only [pearlStochState, hmod, ↓reduceIte] using h1lp

/-- Deterministic `HasStochBV` witness on `PUnit` for `gStoch := fun i _ _ y ↦ G.grad i y`
and `σ ≡ 0`. -/
theorem hasStochBV_punit_det [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (G : MpFLGame ι E) :
    HasStochBV (Measure.dirac () : Measure PUnit)
      (MeasureTheory.Filtration.const ℕ (inferInstance : MeasurableSpace PUnit) le_rfl)
      G (fun i _ _ y ↦ G.grad i y) (fun _ ↦ 0) where
  sigma_nonneg _ := le_rfl
  grad_stronglyMeasurable i _ Y _ := by
    have hc : (fun u : PUnit ↦ G.grad i (Y u)) = fun _ ↦ G.grad i (Y ()) := rfl
    rw [hc]
    exact stronglyMeasurable_const
  oracle_memLp i _ Y _ _ := by
    have hc : (fun u : PUnit ↦ G.grad i (Y u)) = fun _ ↦ G.grad i (Y ()) := rfl
    rw [hc]
    exact ⟨stronglyMeasurable_const, memLp_const _⟩
  unbiased i _ Y _ _ := by
    have hc : (fun u : PUnit ↦ G.grad i (Y u)) = fun _ ↦ G.grad i (Y ()) := rfl
    rw [hc]
    refine ae_of_all _ fun u ↦ ?_
    rw [MeasureTheory.Filtration.const_apply,
      condExp_of_stronglyMeasurable le_rfl stronglyMeasurable_const (integrable_const _)]
  var_le _ _ _ _ _ := by
    refine ae_of_all _ fun u ↦ ?_
    simp

end Adaptedness

end Papers.arxiv_2501_08263

end
