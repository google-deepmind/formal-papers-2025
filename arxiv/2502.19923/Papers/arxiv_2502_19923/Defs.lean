module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Varonka, Kazuki Watanabe, "On
   Piecewise Affine Reachability with Bellman Operators", arXiv:2502.19923 (v3),
   https://arxiv.org/abs/2502.19923v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Topology.PL.Map

/-!
# Markov Decision Processes, Bellman Operators, and Sign Abstractions

Core definitions and basic operator properties for finite rational Markov decision processes (MDPs)
with distinguished target and failure sink states, their maximum and minimum reachability Bellman
operators on $[0, 1]^d$, end components, componentwise vector comparability, $\ell^\infty$ norms,
tight and leaking actions, and three-valued sign abstractions.

## Main declarations

- `Papers.arxiv_2502_19923.ReachMDP`: finite rational-transition MDP with distinguished sink
  states `target` and `fail`, plus `ReachMDP.NonSink`.
- `Papers.arxiv_2502_19923.ValidPath`, `Papers.arxiv_2502_19923.Scheduler`,
  `Papers.arxiv_2502_19923.PositionalScheduler`, `Papers.arxiv_2502_19923.pathProb`,
  `Papers.arxiv_2502_19923.reachProb`, `Papers.arxiv_2502_19923.maxReachProb`,
  `Papers.arxiv_2502_19923.minReachProb`: finite paths, history-dependent and positional
  schedulers, and reachability probabilities.
- `Papers.arxiv_2502_19923.actionVal`, `Papers.arxiv_2502_19923.maxBellmanOp`,
  `Papers.arxiv_2502_19923.minBellmanOp`, `Papers.arxiv_2502_19923.BellmanKind`,
  `Papers.arxiv_2502_19923.bellmanOp`: action linear polynomials and Bellman operators over
  $\mathbb{R}$ and $\mathbb{Q}$.
- `Papers.arxiv_2502_19923.IsEndComponent`, `Papers.arxiv_2502_19923.HasNoEndComponents`:
  end components and the no-end-components condition.
- `Papers.arxiv_2502_19923.bellmanOp_isPiecewiseAffineOn`,
  `Papers.arxiv_2502_19923.bellmanOp_continuousOn_unitCube`,
  `Papers.arxiv_2502_19923.VecComparable`, `Papers.arxiv_2502_19923.VecIncomparable`,
  `Papers.arxiv_2502_19923.IsTightAction`, `Papers.arxiv_2502_19923.IsLeakingAction`,
  `Papers.arxiv_2502_19923.Sign3`, `Papers.arxiv_2502_19923.signAbstraction`: piecewise affine
  property on $[0, 1]^d$ (via `TauCeti.IsPiecewiseAffineOn`), comparability, tight/leaking
  classification, and sign abstraction.

## Source correspondence

Corresponds to `intro.tex` and
`main.tex`:
- `main.tex:63-66` (Definition of MDP): `ReachMDP`.
- `main.tex:82-99` (Paths, schedulers, reachability probability): `ValidPath`, `Scheduler`,
  `PositionalScheduler`, `pathProb`, `reachProb`, `maxReachProb`, `minReachProb`.
- `main.tex:112-120` (Linear polynomials and Bellman operators): `actionVal`, `maxBellmanOp`,
  `minBellmanOp`, `bellmanOp`.
- `main.tex:163-167` (Definition of end component): `IsEndComponent`, `HasNoEndComponents`.
- `intro.tex:11-16`, `main.tex:186-203` (Piecewise affinity of Bellman operators & Problem BOR):
  `bellmanOp_isPiecewiseAffineOn`, `bellmanOp_continuousOn_unitCube`, `IsBORYes`.
- `main.tex:318-336` (Tight/leaking actions & sign abstraction): `IsTightAction`,
  `IsLeakingAction`, `Sign3`, `signAbstraction`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_19923

/-! ### Finite Rational Markov Decision Processes -/

/-- A finite rational-transition Markov decision process with distinguished target sink `target`
and failure sink `fail`. Non-sink states are those distinct from `target` and `fail`. -/
structure ReachMDP (S : Type*) (Act : S → Type*) [Fintype S] [DecidableEq S]
    [∀ s, Fintype (Act s)] where
  /-- Distinguished target sink state. -/
  target : S
  /-- Distinguished non-target sink state (`s_-`). -/
  fail : S
  /-- The target and failure sink states are distinct. -/
  target_ne_fail : target ≠ fail
  /-- Rational transition probability `ℙ(s, α, s')`. -/
  prob : ∀ s, Act s → S → ℚ
  /-- All transition probabilities are nonnegative. -/
  prob_nonneg : ∀ s a s', 0 ≤ prob s a s'
  /-- For every state and available action, transition probabilities sum to `1`. -/
  prob_sum_one : ∀ s a, ∑ s' : S, prob s a s' = 1
  /-- The target state is a sink with no available actions. -/
  act_target_empty : IsEmpty (Act target)
  /-- The failure state is a sink with no available actions. -/
  act_fail_empty : IsEmpty (Act fail)
  /-- Every non-sink state has at least one available action. -/
  act_nonempty : ∀ s, s ≠ target → s ≠ fail → Nonempty (Act s)

section MDPBasic
variable {S : Type*} {Act : S → Type*} [Fintype S] [DecidableEq S] [∀ s, Fintype (Act s)]

/-- The finite subtype `S_d = S \ {target, fail}` of non-sink states of an MDP. -/
abbrev ReachMDP.NonSink (M : ReachMDP S Act) : Type _ :=
  {s : S // s ≠ M.target ∧ s ≠ M.fail}

/-- Every non-sink state has a nonempty action type. -/
theorem ReachMDP.nonemptyActNonSink (M : ReachMDP S Act) (s : M.NonSink) :
    Nonempty (Act s.1) :=
  M.act_nonempty s.1 s.2.1 s.2.2

/-- Scoped `Nonempty (Act s.1)` instance inside `Papers.arxiv_2502_19923`. -/
scoped instance instNonemptyActNonSink (M : ReachMDP S Act) (s : M.NonSink) :
    Nonempty (Act s.1) :=
  M.nonemptyActNonSink s

/-- Every transition probability in `M` is at most `1`. -/
lemma ReachMDP.prob_le_one (M : ReachMDP S Act) (s : S) (a : Act s) (s' : S) :
    M.prob s a s' ≤ 1 := by
  calc
    M.prob s a s' ≤ ∑ u : S, M.prob s a u :=
      Finset.single_le_sum (fun u _ ↦ M.prob_nonneg s a u) (Finset.mem_univ s')
    _ = 1 := M.prob_sum_one s a

/-- The sum of transition probabilities into non-sink states is at most `1`. -/
lemma ReachMDP.sum_nonSink_prob_le_one (M : ReachMDP S Act) (s : S) (a : Act s) :
    ∑ s' : M.NonSink, M.prob s a s'.1 ≤ 1 := by
  let nonSinkSet : Finset S := Finset.univ.filter (fun u : S ↦ u ≠ M.target ∧ u ≠ M.fail)
  calc
    ∑ s' : M.NonSink, M.prob s a s'.1
      = ∑ u ∈ nonSinkSet, M.prob s a u := by
        rw [← Finset.sum_subtype nonSinkSet (fun u ↦ by simp [nonSinkSet]) (fun u ↦ M.prob s a u)]
    _ ≤ ∑ u : S, M.prob s a u :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun u _ _ ↦ M.prob_nonneg s a u)
    _ = 1 := M.prob_sum_one s a

/-- Partition of total transition probability out of `(s, a)` into non-sink states, `target`,
and `fail`. -/
lemma ReachMDP.sum_nonSink_prob_add_sinks (M : ReachMDP S Act) (s : S) (a : Act s) :
    ∑ s' : M.NonSink, M.prob s a s'.1 + M.prob s a M.target + M.prob s a M.fail = 1 := by
  let nonSinkSet : Finset S := Finset.univ.filter (fun u : S ↦ u ≠ M.target ∧ u ≠ M.fail)
  have hpart :
      ∑ u : S, M.prob s a u =
        ∑ u ∈ nonSinkSet, M.prob s a u + M.prob s a M.target + M.prob s a M.fail := by
    have h1 := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset S))
      (p := fun u : S ↦ u ≠ M.target ∧ u ≠ M.fail) (f := fun u ↦ M.prob s a u)
    have hcomp :
        Finset.univ.filter (fun u : S ↦ ¬ (u ≠ M.target ∧ u ≠ M.fail)) =
          {M.target, M.fail} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, ne_eq, not_not,
        Finset.mem_insert, Finset.mem_singleton]
    rw [hcomp, Finset.sum_pair M.target_ne_fail] at h1
    linarith
  rw [← M.prob_sum_one s a, hpart,
    Finset.sum_subtype nonSinkSet (p := fun u : S ↦ u ≠ M.target ∧ u ≠ M.fail)
      (fun u ↦ by simp [nonSinkSet]) (fun u ↦ M.prob s a u)]

/-- The support of the transition distribution `M.prob s a` as a `Finset S`. -/
def ReachMDP.support (M : ReachMDP S Act) (s : S) (a : Act s) : Finset S :=
  Finset.univ.filter (fun s' ↦ M.prob s a s' ≠ 0)

/-- Definitional unfolding of `ReachMDP.support`. -/
lemma ReachMDP.support_def (M : ReachMDP S Act) (s : S) (a : Act s) :
    M.support s a = Finset.univ.filter (fun s' ↦ M.prob s a s' ≠ 0) := (rfl)

/-- Membership characterization for `ReachMDP.support`. -/
@[simp, grind =]
lemma ReachMDP.mem_support_iff (M : ReachMDP S Act) (s : S) (a : Act s) (s' : S) :
    s' ∈ M.support s a ↔ M.prob s a s' ≠ 0 := by
  simp [support]

/-- The non-sink successor set `succ(α) = supp(s, α) ∩ S_d`. -/
def ReachMDP.nonSinkSucc (M : ReachMDP S Act) (s : M.NonSink) (a : Act s.1) :
    Finset M.NonSink :=
  Finset.univ.filter (fun s' : M.NonSink ↦ M.prob s.1 a s'.1 ≠ 0)

/-- Membership characterization for `ReachMDP.nonSinkSucc`. -/
@[simp, grind =]
lemma ReachMDP.mem_nonSinkSucc_iff (M : ReachMDP S Act) (s : M.NonSink) (a : Act s.1)
    (s' : M.NonSink) :
    s' ∈ M.nonSinkSucc s a ↔ M.prob s.1 a s'.1 ≠ 0 := by
  simp [nonSinkSucc]

/-! ### Paths, Schedulers, and Reachability Probabilities -/

/-- A finite path `(s_0, ..., s_len)` from `s` to `s'` whose proper prefixes avoid `M.target`. -/
structure ValidPath (M : ReachMDP S Act) (s s' : S) where
  /-- Number of transitions along the path. -/
  len : ℕ
  /-- Sequence of visited states. -/
  states : Fin (len + 1) → S
  /-- Initial state constraint. -/
  head_eq : states 0 = s
  /-- Terminal state constraint. -/
  last_eq : states (Fin.last len) = s'
  /-- No intermediate state is already the target sink. -/
  no_early_target : ∀ i : Fin len, states i.castSucc ≠ M.target

/-- A history-dependent deterministic scheduler selecting an action in `Act s` for every finite
non-empty history ending at a non-sink state `s`. -/
abbrev Scheduler (M : ReachMDP S Act) : Type _ :=
  ∀ (_hist : List S) (s : M.NonSink), Act s.1

/-- A positional (memoryless) deterministic scheduler selecting an action in `Act s` for every
non-sink state `s`. -/
abbrev PositionalScheduler (M : ReachMDP S Act) : Type _ :=
  ∀ s : M.NonSink, Act s.1

/-- Embed a positional scheduler as a history-dependent scheduler. -/
def PositionalScheduler.toScheduler {M : ReachMDP S Act} (π : PositionalScheduler M) :
    Scheduler M :=
  fun _ s ↦ π s

/-- Evaluation of `PositionalScheduler.toScheduler`. -/
@[simp, grind =]
lemma PositionalScheduler.toScheduler_apply {M : ReachMDP S Act} (π : PositionalScheduler M)
    (hist : List S) (s : M.NonSink) :
    π.toScheduler hist s = π s := (rfl)

/-- A scheduler `σ` is positional if its chosen action depends only on the current state. -/
def IsPositional {M : ReachMDP S Act} (σ : Scheduler M) : Prop :=
  ∀ (h₁ h₂ : List S) (s : M.NonSink), σ h₁ s = σ h₂ s

/-- Characterization of `IsPositional`. -/
lemma isPositional_iff {M : ReachMDP S Act} (σ : Scheduler M) :
    IsPositional σ ↔ ∀ (h₁ h₂ : List S) (s : M.NonSink), σ h₁ s = σ h₂ s := Iff.rfl

/-- Every `PositionalScheduler.toScheduler π` satisfies `IsPositional`. -/
lemma PositionalScheduler.isPositional_toScheduler {M : ReachMDP S Act}
    (π : PositionalScheduler M) : IsPositional π.toScheduler :=
  fun _ _ _ ↦ rfl

/-- Single-step rational transition probability under scheduler `σ` after prefix `hist` from `u`
to `v` (zero if `u` is a sink state). -/
def stepProb (M : ReachMDP S Act) (σ : Scheduler M) (hist : List S) (u v : S) : ℚ :=
  if hu : u ≠ M.target ∧ u ≠ M.fail then
    M.prob u (σ hist ⟨u, hu⟩) v
  else
    0

/-- Definitional unfolding of `stepProb`. -/
lemma stepProb_def (M : ReachMDP S Act) (σ : Scheduler M) (hist : List S) (u v : S) :
    stepProb M σ hist u v =
      if hu : u ≠ M.target ∧ u ≠ M.fail then
        M.prob u (σ hist ⟨u, hu⟩) v
      else
        0 := (rfl)

/-- Rational probability of a finite path `π` under scheduler `σ`. -/
def pathProb (M : ReachMDP S Act) (σ : Scheduler M) {s s' : S} (π : ValidPath M s s') : ℚ :=
  ∏ i : Fin π.len,
    stepProb M σ ((List.ofFn (fun j : Fin i.1 ↦ π.states ⟨j.1, Nat.lt_succ_of_lt
      (Nat.lt_trans j.2 i.2)⟩))) (π.states i.castSucc) (π.states i.succ)

/-- Definitional unfolding of `pathProb`. -/
lemma pathProb_def (M : ReachMDP S Act) (σ : Scheduler M) {s s' : S} (π : ValidPath M s s') :
    pathProb M σ π =
      ∏ i : Fin π.len,
        stepProb M σ ((List.ofFn (fun j : Fin i.1 ↦ π.states ⟨j.1, Nat.lt_succ_of_lt
          (Nat.lt_trans j.2 i.2)⟩))) (π.states i.castSucc) (π.states i.succ) := (rfl)

/-- Every path probability is nonnegative. -/
lemma pathProb_nonneg (M : ReachMDP S Act) (σ : Scheduler M) {s s' : S}
    (π : ValidPath M s s') : 0 ≤ pathProb M σ π := by
  refine Finset.prod_nonneg fun i _ ↦ ?_
  unfold stepProb
  split_ifs with hu
  · exact M.prob_nonneg _ _ _
  · exact le_rfl

/-- Reachability probability `ℙ^σ(s ⊨ ◇ target)` as the infinite sum over all finite paths from
`s` to `M.target`. -/
noncomputable def reachProb (M : ReachMDP S Act) (σ : Scheduler M) (s : S) : ℝ :=
  ∑' π : ValidPath M s M.target, (pathProb M σ π : ℝ)

/-- Definitional unfolding of `reachProb`. -/
lemma reachProb_def (M : ReachMDP S Act) (σ : Scheduler M) (s : S) :
    reachProb M σ s = ∑' π : ValidPath M s M.target, (pathProb M σ π : ℝ) := (rfl)

/-- Maximum reachability probability `p^{max}_s = sup_{σ ∈ Σ} ℙ^σ(s ⊨ ◇ target)`. -/
noncomputable def maxReachProb (M : ReachMDP S Act) (s : S) : ℝ :=
  ⨆ σ : Scheduler M, reachProb M σ s

/-- Definitional unfolding of `maxReachProb`. -/
lemma maxReachProb_def (M : ReachMDP S Act) (s : S) :
    maxReachProb M s = ⨆ σ : Scheduler M, reachProb M σ s := (rfl)

/-- Minimum reachability probability `p^{min}_s = inf_{σ ∈ Σ} ℙ^σ(s ⊨ ◇ target)`. -/
noncomputable def minReachProb (M : ReachMDP S Act) (s : S) : ℝ :=
  ⨅ σ : Scheduler M, reachProb M σ s

/-- Definitional unfolding of `minReachProb`. -/
lemma minReachProb_def (M : ReachMDP S Act) (s : S) :
    minReachProb M s = ⨅ σ : Scheduler M, reachProb M σ s := (rfl)

/-! ### Action Linear Polynomials and Bellman Operators -/

/-- The affine action evaluation `L_α(x) = ∑_{s' ∈ S_d} ℙ(s, α, s') x_{s'} + ℙ(s, α, target)` over
`ℝ`. -/
def actionVal (M : ReachMDP S Act) (s : M.NonSink) (a : Act s.1) (x : M.NonSink → ℝ) : ℝ :=
  ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * x s' + (M.prob s.1 a M.target : ℝ)

/-- Definitional unfolding of `actionVal`. -/
lemma actionVal_def (M : ReachMDP S Act) (s : M.NonSink) (a : Act s.1) (x : M.NonSink → ℝ) :
    actionVal M s a x =
      ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * x s' + (M.prob s.1 a M.target : ℝ) := (rfl)

/-- Rational version of the affine action evaluation `L_α(x)` over `ℚ`. -/
def actionValRat (M : ReachMDP S Act) (s : M.NonSink) (a : Act s.1) (x : M.NonSink → ℚ) : ℚ :=
  ∑ s' : M.NonSink, M.prob s.1 a s'.1 * x s' + M.prob s.1 a M.target

/-- Definitional unfolding of `actionValRat`. -/
lemma actionValRat_def (M : ReachMDP S Act) (s : M.NonSink) (a : Act s.1) (x : M.NonSink → ℚ) :
    actionValRat M s a x =
      ∑ s' : M.NonSink, M.prob s.1 a s'.1 * x s' + M.prob s.1 a M.target := (rfl)

/-- Casting a rational vector `x : M.NonSink → ℚ` to `M.NonSink → ℝ`. -/
def toRealVec {ι : Type*} (x : ι → ℚ) : ι → ℝ :=
  fun i ↦ (x i : ℝ)

/-- Evaluation lemma for `toRealVec`. -/
@[simp, grind =]
lemma toRealVec_apply {ι : Type*} (x : ι → ℚ) (i : ι) : toRealVec x i = (x i : ℝ) := (rfl)

/-- `actionVal` commutes with `toRealVec`. -/
@[simp, grind =]
lemma actionVal_toRealVec (M : ReachMDP S Act) (s : M.NonSink) (a : Act s.1)
    (x : M.NonSink → ℚ) :
    actionVal M s a (toRealVec x) = (actionValRat M s a x : ℝ) := by
  simp only [actionVal_def, actionValRat_def, toRealVec_apply]
  change ∑ s' : M.NonSink, (Rat.castHom ℝ) (M.prob s.1 a s'.1) * (Rat.castHom ℝ) (x s') +
      (Rat.castHom ℝ) (M.prob s.1 a M.target) =
    (Rat.castHom ℝ) (∑ s' : M.NonSink, M.prob s.1 a s'.1 * x s' + M.prob s.1 a M.target)
  rw [map_add, map_sum]
  simp only [map_mul]

/-- `actionVal` is monotone in `x`. -/
lemma actionVal_mono (M : ReachMDP S Act) (s : M.NonSink) (a : Act s.1)
    {x y : M.NonSink → ℝ} (hxy : x ≤ y) :
    actionVal M s a x ≤ actionVal M s a y := by
  rw [actionVal_def, actionVal_def]
  gcongr with s'
  · exact Rat.cast_nonneg.mpr (M.prob_nonneg s.1 a s'.1)
  · exact hxy s'

/-- `actionVal` maps `[0, 1]^d` into `[0, 1]`. -/
lemma actionVal_mem_Icc (M : ReachMDP S Act) (s : M.NonSink) (a : Act s.1)
    {x : M.NonSink → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    actionVal M s a x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [actionVal_def]
    refine add_nonneg (Finset.sum_nonneg fun s' _ ↦ ?_) (Rat.cast_nonneg.mpr (M.prob_nonneg _ _ _))
    exact mul_nonneg (Rat.cast_nonneg.mpr (M.prob_nonneg _ _ _)) (hx0 s')
  · rw [actionVal_def]
    have hsum1 :
        ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) +
          (M.prob s.1 a M.target : ℝ) + (M.prob s.1 a M.fail : ℝ) = 1 := by
      have hq := congrArg (Rat.castHom ℝ) (M.sum_nonSink_prob_add_sinks s.1 a)
      simpa [map_add, map_sum] using hq
    calc
      ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * x s' + (M.prob s.1 a M.target : ℝ)
        ≤ ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * 1 + (M.prob s.1 a M.target : ℝ) := by
          gcongr with s'
          · exact Rat.cast_nonneg.mpr (M.prob_nonneg _ _ _)
          · exact hx1 s'
      _ ≤ ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) +
            (M.prob s.1 a M.target : ℝ) + (M.prob s.1 a M.fail : ℝ) := by
          simp only [mul_one]
          linarith [show (0 : ℝ) ≤ (M.prob s.1 a M.fail : ℝ) from
            Rat.cast_nonneg.mpr (M.prob_nonneg _ _ _)]
      _ = 1 := hsum1

/-- Maximum reachability Bellman operator `Φ_max(x)_s = max_{α ∈ Act_s} L_α(x)`. -/
def maxBellmanOp (M : ReachMDP S Act) (x : M.NonSink → ℝ) (s : M.NonSink) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a : Act s.1 ↦ actionVal M s a x)

/-- Definitional unfolding of `maxBellmanOp`. -/
lemma maxBellmanOp_def (M : ReachMDP S Act) (x : M.NonSink → ℝ) :
    maxBellmanOp M x =
      fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun a : Act s.1 ↦ actionVal M s a x) := (rfl)

/-- Componentwise evaluation of `maxBellmanOp`. -/
@[simp, grind =]
lemma maxBellmanOp_apply (M : ReachMDP S Act) (x : M.NonSink → ℝ) (s : M.NonSink) :
    maxBellmanOp M x s =
      Finset.univ.sup' Finset.univ_nonempty (fun a : Act s.1 ↦ actionVal M s a x) := (rfl)

/-- Minimum reachability Bellman operator `Φ_min(x)_s = min_{α ∈ Act_s} L_α(x)`. -/
def minBellmanOp (M : ReachMDP S Act) (x : M.NonSink → ℝ) (s : M.NonSink) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a : Act s.1 ↦ actionVal M s a x)

/-- Definitional unfolding of `minBellmanOp`. -/
lemma minBellmanOp_def (M : ReachMDP S Act) (x : M.NonSink → ℝ) :
    minBellmanOp M x =
      fun s ↦ Finset.univ.inf' Finset.univ_nonempty (fun a : Act s.1 ↦ actionVal M s a x) := (rfl)

/-- Componentwise evaluation of `minBellmanOp`. -/
@[simp, grind =]
lemma minBellmanOp_apply (M : ReachMDP S Act) (x : M.NonSink → ℝ) (s : M.NonSink) :
    minBellmanOp M x s =
      Finset.univ.inf' Finset.univ_nonempty (fun a : Act s.1 ↦ actionVal M s a x) := (rfl)

/-- Choice between maximum and minimum Bellman objectives (`Φ ∈ {Φ_max, Φ_min}`). -/
inductive BellmanKind : Type
  | max
  | min
  deriving DecidableEq, Repr

/-- The Bellman operator `Φ` for objective `kind ∈ {.max, .min}` over `ℝ`. -/
def bellmanOp (M : ReachMDP S Act) (kind : BellmanKind) (x : M.NonSink → ℝ) :
    M.NonSink → ℝ :=
  match kind with
  | .max => maxBellmanOp M x
  | .min => minBellmanOp M x

/-- Rational Bellman operator over `ℚ`. -/
def bellmanOpRat (M : ReachMDP S Act) (kind : BellmanKind) (x : M.NonSink → ℚ)
    (s : M.NonSink) : ℚ :=
  match kind with
  | .max => Finset.univ.sup' Finset.univ_nonempty (fun a : Act s.1 ↦ actionValRat M s a x)
  | .min => Finset.univ.inf' Finset.univ_nonempty (fun a : Act s.1 ↦ actionValRat M s a x)

/-- `bellmanOp` for `.max` reduces to `maxBellmanOp`. -/
@[simp, grind =]
lemma bellmanOp_max (M : ReachMDP S Act) (x : M.NonSink → ℝ) :
    bellmanOp M .max x = maxBellmanOp M x := (rfl)

/-- `bellmanOp` for `.min` reduces to `minBellmanOp`. -/
@[simp, grind =]
lemma bellmanOp_min (M : ReachMDP S Act) (x : M.NonSink → ℝ) :
    bellmanOp M .min x = minBellmanOp M x := (rfl)

/-- `bellmanOpRat` for `.max` reduces to `Finset.univ.sup'` over `actionValRat`. -/
@[simp, grind =]
lemma bellmanOpRat_max (M : ReachMDP S Act) (x : M.NonSink → ℚ) (s : M.NonSink) :
    bellmanOpRat M .max x s =
      Finset.univ.sup' Finset.univ_nonempty (fun a : Act s.1 ↦ actionValRat M s a x) := (rfl)

/-- `bellmanOpRat` for `.min` reduces to `Finset.univ.inf'` over `actionValRat`. -/
@[simp, grind =]
lemma bellmanOpRat_min (M : ReachMDP S Act) (x : M.NonSink → ℚ) (s : M.NonSink) :
    bellmanOpRat M .min x s =
      Finset.univ.inf' Finset.univ_nonempty (fun a : Act s.1 ↦ actionValRat M s a x) := (rfl)

/-- `bellmanOp` commutes with `toRealVec`. -/
@[simp, grind =]
lemma bellmanOp_toRealVec (M : ReachMDP S Act) (kind : BellmanKind) (x : M.NonSink → ℚ) :
    bellmanOp M kind (toRealVec x) = toRealVec (bellmanOpRat M kind x) := by
  ext s
  cases kind
  · simp only [bellmanOp_max, maxBellmanOp_apply, bellmanOpRat, toRealVec_apply]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      rw [actionVal_toRealVec]
      exact Rat.cast_mono (Finset.le_sup' (fun b ↦ actionValRat M s b x) (Finset.mem_univ a))
    · obtain ⟨a, _, ha⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun b : Act s.1 ↦ actionValRat M s b x)
      rw [ha, ← actionVal_toRealVec]
      exact Finset.le_sup' (fun b ↦ actionVal M s b (toRealVec x)) (Finset.mem_univ a)
  · simp only [bellmanOp_min, minBellmanOp_apply, bellmanOpRat, toRealVec_apply]
    refine le_antisymm ?_ ?_
    · obtain ⟨a, _, ha⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun b : Act s.1 ↦ actionValRat M s b x)
      rw [ha, ← actionVal_toRealVec]
      exact Finset.inf'_le (fun b ↦ actionVal M s b (toRealVec x)) (Finset.mem_univ a)
    · refine Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_
      rw [actionVal_toRealVec]
      exact Rat.cast_mono (Finset.inf'_le (fun b ↦ actionValRat M s b x) (Finset.mem_univ a))

/-- `bellmanOp M kind` is monotone with respect to the componentwise order on `M.NonSink → ℝ`. -/
lemma bellmanOp_mono (M : ReachMDP S Act) (kind : BellmanKind) :
    Monotone (bellmanOp M kind) := by
  intro x y hxy s
  cases kind
  · simp only [bellmanOp_max, maxBellmanOp_apply, Finset.sup'_le_iff, Finset.mem_univ,
      forall_true_left]
    intro a
    exact (actionVal_mono M s a hxy).trans
      (Finset.le_sup' (fun b ↦ actionVal M s b y) (Finset.mem_univ a))
  · simp only [bellmanOp_min, minBellmanOp_apply, Finset.le_inf'_iff, Finset.mem_univ,
      forall_true_left]
    intro a
    exact (Finset.inf'_le (fun b ↦ actionVal M s b x) (Finset.mem_univ a)).trans
      (actionVal_mono M s a hxy)

/-- The unit hypercube `[0, 1]^{S_d}` as a set of vectors. -/
def unitCube (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Membership characterization for `unitCube`. -/
@[simp, grind =]
lemma mem_unitCube_iff {ι : Type*} (x : ι → ℝ) :
    x ∈ unitCube ι ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- `bellmanOp M kind` maps `unitCube M.NonSink` into `unitCube M.NonSink`. -/
lemma bellmanOp_mapsTo_unitCube (M : ReachMDP S Act) (kind : BellmanKind) :
    Set.MapsTo (bellmanOp M kind) (unitCube M.NonSink) (unitCube M.NonSink) := by
  intro x hx s
  have hx0 : ∀ i, 0 ≤ x i := fun i ↦ (hx i).1
  have hx1 : ∀ i, x i ≤ 1 := fun i ↦ (hx i).2
  cases kind
  · simp only [bellmanOp_max, maxBellmanOp_apply]
    obtain ⟨a₀⟩ := M.nonemptyActNonSink s
    exact ⟨(actionVal_mem_Icc M s a₀ hx0 hx1).1.trans
        (Finset.le_sup' (fun a ↦ actionVal M s a x) (Finset.mem_univ a₀)),
      Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ (actionVal_mem_Icc M s a hx0 hx1).2⟩
  · simp only [bellmanOp_min, minBellmanOp_apply]
    obtain ⟨a₀⟩ := M.nonemptyActNonSink s
    exact ⟨Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ (actionVal_mem_Icc M s a hx0 hx1).1,
      (Finset.inf'_le (fun a ↦ actionVal M s a x) (Finset.mem_univ a₀)).trans
        (actionVal_mem_Icc M s a₀ hx0 hx1).2⟩

/-- For every state `s` and vector `x`, there exists an action `a ∈ Act s` achieving
`bellmanOp M kind x s`. -/
lemma exists_actionVal_eq_bellmanOp (M : ReachMDP S Act) (kind : BellmanKind)
    (x : M.NonSink → ℝ) (s : M.NonSink) :
    ∃ a : Act s.1, actionVal M s a x = bellmanOp M kind x s := by
  cases kind
  · obtain ⟨a, _, ha⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : Act s.1 ↦ actionVal M s a x)
    exact ⟨a, ha.symm⟩
  · obtain ⟨a, _, ha⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a : Act s.1 ↦ actionVal M s a x)
    exact ⟨a, ha.symm⟩

/-! ### End Components -/

/-- A pair `(S', Act')` is an end component of `M` if `S'` is nonempty, `Act'` is nonempty on
`S'`, transitions from `(s, a)` with `s ∈ S'` and `a ∈ Act' s` remain in `S'`, and the induced
directed graph on `S'` is strongly connected. -/
def IsEndComponent (M : ReachMDP S Act) (S' : Set S) (Act' : ∀ s, Set (Act s)) : Prop :=
  S'.Nonempty ∧
  (∃ s ∈ S', (Act' s).Nonempty) ∧
  (∀ s ∈ S', ∀ a ∈ Act' s, ∀ s', M.prob s a s' ≠ 0 → s' ∈ S') ∧
  (∀ u ∈ S', ∀ v ∈ S',
    Relation.ReflTransGen
      (fun x y ↦ ∃ (_hx : x ∈ S') (a : Act x), a ∈ Act' x ∧ M.prob x a y ≠ 0) u v)

/-- Characterization of `IsEndComponent`. -/
lemma isEndComponent_iff (M : ReachMDP S Act) (S' : Set S) (Act' : ∀ s, Set (Act s)) :
    IsEndComponent M S' Act' ↔
      S'.Nonempty ∧
      (∃ s ∈ S', (Act' s).Nonempty) ∧
      (∀ s ∈ S', ∀ a ∈ Act' s, ∀ s', M.prob s a s' ≠ 0 → s' ∈ S') ∧
      (∀ u ∈ S', ∀ v ∈ S',
        Relation.ReflTransGen
          (fun x y ↦ ∃ (_hx : x ∈ S') (a : Act x), a ∈ Act' x ∧ M.prob x a y ≠ 0) u v) :=
  Iff.rfl

/-- `M` has no end components. -/
def HasNoEndComponents (M : ReachMDP S Act) : Prop :=
  ∀ S' Act', ¬ IsEndComponent M S' Act'

/-- Characterization of `HasNoEndComponents`. -/
lemma hasNoEndComponents_iff (M : ReachMDP S Act) :
    HasNoEndComponents M ↔ ∀ S' Act', ¬ IsEndComponent M S' Act' := Iff.rfl

/-- Every end component is disjoint from `M.target` and `M.fail`, since sink states have empty
action sets and transitions cannot leave `S'`. -/
lemma IsEndComponent.subset_nonSink {M : ReachMDP S Act} {S' : Set S} {Act' : ∀ s, Set (Act s)}
    (hec : IsEndComponent M S' Act') {u : S} (hu : u ∈ S') :
    u ≠ M.target ∧ u ≠ M.fail := by
  rcases hec with ⟨_, ⟨s₀, hs₀, a₀, _⟩, _, hsc⟩
  rcases Relation.ReflTransGen.cases_head (hsc u hu s₀ hs₀) with rfl | ⟨y, ⟨_, a, _, _⟩, _⟩
  · exact ⟨fun h ↦ M.act_target_empty.elim (h ▸ a₀), fun h ↦ M.act_fail_empty.elim (h ▸ a₀)⟩
  · exact ⟨fun h ↦ M.act_target_empty.elim (h ▸ a), fun h ↦ M.act_fail_empty.elim (h ▸ a)⟩

/-! ### Piecewise Affinity, Comparability, Tight/Leaking Actions, and Sign Abstraction -/

private noncomputable def actionAffineMap (M : ReachMDP S Act) (s : M.NonSink)
    (a : Act s.1) : (M.NonSink → ℝ) →ᴬ[ℝ] ℝ :=
  (∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M.NonSink ↦ ℝ) s').toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (M.NonSink → ℝ) (M.prob s.1 a M.target : ℝ)

private lemma actionAffineMap_apply (M : ReachMDP S Act) (s : M.NonSink) (a : Act s.1)
    (x : M.NonSink → ℝ) :
    actionAffineMap M s a x = actionVal M s a x := by
  simp [actionAffineMap, actionVal_def]

private noncomputable def schedulerAffineMap (M : ReachMDP S Act) (π : PositionalScheduler M) :
    (M.NonSink → ℝ) →ᴬ[ℝ] (M.NonSink → ℝ) :=
  (ContinuousLinearMap.pi fun s : M.NonSink ↦
    ∑ s' : M.NonSink, (M.prob s.1 (π s) s'.1 : ℝ) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M.NonSink ↦ ℝ) s').toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (M.NonSink → ℝ) (fun s ↦ (M.prob s.1 (π s) M.target : ℝ))

private lemma schedulerAffineMap_apply (M : ReachMDP S Act) (π : PositionalScheduler M)
    (x : M.NonSink → ℝ) (s : M.NonSink) :
    schedulerAffineMap M π x s = actionVal M s (π s) x := by
  simp [schedulerAffineMap, actionVal_def]

/-- The unit hypercube `[0, 1]^ι` is a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
lemma unitCube_isConvexPolyhedron (ι : Type*) [Finite ι] :
    TauCeti.IsConvexPolyhedron (unitCube ι) := by
  let coord : ι → (ι → ℝ) →ᴬ[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).toContinuousAffineMap
  let g : ι ⊕ ι → (ι → ℝ) →ᴬ[ℝ] ℝ
    | .inl j => -coord j
    | .inr j => coord j - ContinuousAffineMap.const ℝ (ι → ℝ) 1
  have hset : unitCube ι = {x : ι → ℝ | ∀ m, g m x ≤ 0} := by
    ext x
    simp only [mem_unitCube_iff, Set.mem_Icc, Set.mem_ofPred_eq, Sum.forall, g, coord]
    constructor
    · intro hx
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · simpa using (hx j).1
      · simpa [sub_nonpos] using (hx j).2
    · rintro ⟨h0, h1⟩ j
      refine ⟨?_, ?_⟩
      · simpa using h0 j
      · simpa [sub_nonpos] using h1 j
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Every Bellman operator `bellmanOp M kind` is a piecewise affine map on the whole space
`M.NonSink → ℝ` (`TauCeti.IsPiecewiseAffineOn`). -/
theorem bellmanOp_isPiecewiseAffineOn_univ (M : ReachMDP S Act) (kind : BellmanKind) :
    TauCeti.IsPiecewiseAffineOn (bellmanOp M kind) (Set.univ : Set (M.NonSink → ℝ)) := by
  let pieceIneq : PositionalScheduler M → (Σ s : M.NonSink, Act s.1) →
      (M.NonSink → ℝ) →ᴬ[ℝ] ℝ := fun π sa ↦
    match kind with
    | .max => actionAffineMap M sa.1 sa.2 - actionAffineMap M sa.1 (π sa.1)
    | .min => actionAffineMap M sa.1 (π sa.1) - actionAffineMap M sa.1 sa.2
  let C : PositionalScheduler M → Set (M.NonSink → ℝ) :=
    fun π ↦ {x | ∀ sa : Σ s : M.NonSink, Act s.1, pieceIneq π sa x ≤ 0}
  refine TauCeti.isPiecewiseAffineOn_of_finite (C := C) (A := schedulerAffineMap M) ?_ ?_ ?_
  · intro π
    exact TauCeti.isConvexPolyhedron_setOf_forall (pieceIneq π)
  · intro x _
    choose π hπ using fun s : M.NonSink ↦ exists_actionVal_eq_bellmanOp M kind x s
    refine Set.mem_iUnion.mpr ⟨π, fun sa ↦ ?_⟩
    cases kind <;> simp only [pieceIneq, ContinuousAffineMap.sub_apply, actionAffineMap_apply,
      sub_nonpos]
    · rw [hπ sa.1, bellmanOp_max, maxBellmanOp_apply]
      exact Finset.le_sup' (fun a ↦ actionVal M sa.1 a x) (Finset.mem_univ sa.2)
    · rw [hπ sa.1, bellmanOp_min, minBellmanOp_apply]
      exact Finset.inf'_le (fun a ↦ actionVal M sa.1 a x) (Finset.mem_univ sa.2)
  · intro π x hx
    ext s
    rw [schedulerAffineMap_apply]
    have hxC : x ∈ C π := hx.2
    cases kind
    · simp only [bellmanOp_max, maxBellmanOp_apply]
      refine le_antisymm ?_ (Finset.le_sup' (fun a ↦ actionVal M s a x) (Finset.mem_univ (π s)))
      refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      have hle := hxC ⟨s, a⟩
      simpa [pieceIneq, actionAffineMap_apply, sub_nonpos] using hle
    · simp only [bellmanOp_min, minBellmanOp_apply]
      refine le_antisymm (Finset.inf'_le (fun a ↦ actionVal M s a x) (Finset.mem_univ (π s))) ?_
      refine Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_
      have hle := hxC ⟨s, a⟩
      simpa [pieceIneq, actionAffineMap_apply, sub_nonpos] using hle

/-- Every Bellman operator `bellmanOp M kind` is a piecewise affine map on `[0, 1]^{S_d}`
(`intro.tex:11-16`, `main.tex:186-195`). -/
theorem bellmanOp_isPiecewiseAffineOn (M : ReachMDP S Act) (kind : BellmanKind) :
    TauCeti.IsPiecewiseAffineOn (bellmanOp M kind) (unitCube M.NonSink) :=
  (bellmanOp_isPiecewiseAffineOn_univ M kind).mono (Set.subset_univ _)

/-- Every Bellman operator `bellmanOp M kind` is continuous on `[0, 1]^{S_d}`. -/
theorem bellmanOp_continuousOn_unitCube (M : ReachMDP S Act) (kind : BellmanKind) :
    ContinuousOn (bellmanOp M kind) (unitCube M.NonSink) :=
  (bellmanOp_isPiecewiseAffineOn M kind).continuousOn

/-- Two vectors `u, v : ι → α` are comparable if `u ≤ v` or `v ≤ u`. -/
def VecComparable {ι α : Type*} [LE α] (u v : ι → α) : Prop :=
  u ≤ v ∨ v ≤ u

/-- Characterization of `VecComparable`. -/
lemma vecComparable_iff {ι α : Type*} [LE α] (u v : ι → α) :
    VecComparable u v ↔ u ≤ v ∨ v ≤ u := Iff.rfl

/-- Two vectors `u, v : ι → α` are incomparable (`u ⋈ v`) if neither `u ≤ v` nor `v ≤ u`. -/
def VecIncomparable {ι α : Type*} [LE α] (u v : ι → α) : Prop :=
  ¬ VecComparable u v

/-- Characterization of `VecIncomparable`. -/
lemma vecIncomparable_iff {ι α : Type*} [LE α] (u v : ι → α) :
    VecIncomparable u v ↔ ¬ VecComparable u v := Iff.rfl

/-- `VecComparable` is symmetric. -/
lemma VecComparable.symm {ι α : Type*} [LE α] {u v : ι → α} (h : VecComparable u v) :
    VecComparable v u :=
  Or.symm h

/-- `VecComparable` is reflexive. -/
lemma vecComparable_refl {ι α : Type*} [Preorder α] (u : ι → α) : VecComparable u u :=
  Or.inl le_rfl

/-- Decidable instance for `VecComparable` on finite domains with decidable order. -/
instance instDecidableVecComparable {ι α : Type*} [Fintype ι] [LE α]
    [DecidableRel (α := α) (· ≤ ·)] (u v : ι → α) :
    Decidable (VecComparable u v) :=
  inferInstanceAs (Decidable ((∀ i, u i ≤ v i) ∨ (∀ i, v i ≤ u i)))

/-- Reachability predicate for the Bellman Operator Reachability (BOR) problem: does there exist
`n : ℕ` such that `Φ^[n] s = t`? -/
def IsBORYes (M : ReachMDP S Act) (kind : BellmanKind) (s t : M.NonSink → ℚ) : Prop :=
  ∃ n : ℕ, ((bellmanOp M kind)^[n]) (toRealVec s) = toRealVec t

/-- Characterization of `IsBORYes`. -/
lemma isBORYes_iff (M : ReachMDP S Act) (kind : BellmanKind) (s t : M.NonSink → ℚ) :
    IsBORYes M kind s t ↔ ∃ n : ℕ, ((bellmanOp M kind)^[n]) (toRealVec s) = toRealVec t :=
  Iff.rfl

/-- Tightness of action `a ∈ Act s` with respect to fixed point `t`: `L_a(t) = t_s`. -/
def IsTightAction (M : ReachMDP S Act) (t : M.NonSink → ℝ) (s : M.NonSink) (a : Act s.1) : Prop :=
  actionVal M s a t = t s

/-- Characterization of `IsTightAction`. -/
lemma isTightAction_iff (M : ReachMDP S Act) (t : M.NonSink → ℝ) (s : M.NonSink) (a : Act s.1) :
    IsTightAction M t s a ↔ actionVal M s a t = t s := Iff.rfl

/-- An action is leaking if it is not tight. -/
def IsLeakingAction (M : ReachMDP S Act) (t : M.NonSink → ℝ) (s : M.NonSink) (a : Act s.1) :
    Prop :=
  ¬ IsTightAction M t s a

/-- Characterization of `IsLeakingAction`. -/
lemma isLeakingAction_iff (M : ReachMDP S Act) (t : M.NonSink → ℝ) (s : M.NonSink) (a : Act s.1) :
    IsLeakingAction M t s a ↔ ¬ IsTightAction M t s a := Iff.rfl

/-- Rational tightness predicate on `tRat : M.NonSink → ℚ`. -/
def IsTightActionRat (M : ReachMDP S Act) (tRat : M.NonSink → ℚ) (s : M.NonSink)
    (a : Act s.1) : Prop :=
  actionValRat M s a tRat = tRat s

/-- Characterization of `IsTightActionRat`. -/
lemma isTightActionRat_iff (M : ReachMDP S Act) (tRat : M.NonSink → ℚ) (s : M.NonSink)
    (a : Act s.1) :
    IsTightActionRat M tRat s a ↔ actionValRat M s a tRat = tRat s := Iff.rfl

/-- Rational tightness is decidable and agrees with `IsTightAction` after casting to `ℝ`. -/
@[simp, grind =]
lemma isTightAction_toRealVec_iff (M : ReachMDP S Act) (tRat : M.NonSink → ℚ)
    (s : M.NonSink) (a : Act s.1) :
    IsTightAction M (toRealVec tRat) s a ↔ IsTightActionRat M tRat s a := by
  simp only [IsTightAction, IsTightActionRat, actionVal_toRealVec, toRealVec_apply, Rat.cast_inj]

/-- Computable decidability of `IsTightActionRat M tRat s a`. -/
instance instDecidableIsTightActionRat (M : ReachMDP S Act) (tRat : M.NonSink → ℚ)
    (s : M.NonSink) (a : Act s.1) : Decidable (IsTightActionRat M tRat s a) :=
  decidable_of_iff (actionValRat M s a tRat = tRat s) (isTightActionRat_iff M tRat s a).symm

/-- Three-valued sign domain `{-1, 0, 1}` ordered by `neg < zero < pos`. -/
inductive Sign3 : Type
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

/-- Linear order on `Sign3` corresponding to `-1 < 0 < 1`. -/
def Sign3.toInt : Sign3 → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1

/-- Value of `Sign3.toInt` on `.neg`. -/
@[simp, grind =] lemma Sign3.toInt_neg : Sign3.neg.toInt = -1 := (rfl)

/-- Value of `Sign3.toInt` on `.zero`. -/
@[simp, grind =] lemma Sign3.toInt_zero : Sign3.zero.toInt = 0 := (rfl)

/-- Value of `Sign3.toInt` on `.pos`. -/
@[simp, grind =] lemma Sign3.toInt_pos : Sign3.pos.toInt = 1 := (rfl)

instance : LinearOrder Sign3 :=
  LinearOrder.lift' Sign3.toInt (by intro a b h; cases a <;> cases b <;> simp [Sign3.toInt] at h ⊢)

/-- Characterization of `≤` on `Sign3` via `Sign3.toInt`. -/
lemma Sign3.le_iff_toInt_le (a b : Sign3) : a ≤ b ↔ a.toInt ≤ b.toInt := Iff.rfl

instance : Fintype Sign3 where
  elems := {.neg, .zero, .pos}
  complete x := by cases x <;> simp

/-- Componentwise sign abstraction `f_t(x) ∈ {-1, 0, 1}^d` relative to target vector `t`. -/
noncomputable def signAbstraction {ι : Type*} (t x : ι → ℝ) (i : ι) : Sign3 :=
  if t i < x i then .pos else if x i < t i then .neg else .zero

/-- Rational sign abstraction relative to `tRat`. -/
def signAbstractionRat {ι : Type*} (tRat xRat : ι → ℚ) (i : ι) : Sign3 :=
  if tRat i < xRat i then .pos else if xRat i < tRat i then .neg else .zero

/-- Definitional unfolding of `signAbstractionRat`. -/
lemma signAbstractionRat_def {ι : Type*} (tRat xRat : ι → ℚ) (i : ι) :
    signAbstractionRat tRat xRat i =
      if tRat i < xRat i then .pos else if xRat i < tRat i then .neg else .zero := (rfl)

/-- `signAbstraction` commutes with `toRealVec`. -/
@[simp, grind =]
lemma signAbstraction_toRealVec {ι : Type*} (tRat xRat : ι → ℚ) :
    signAbstraction (toRealVec tRat) (toRealVec xRat) = signAbstractionRat tRat xRat := by
  ext i
  simp [signAbstraction, signAbstractionRat, toRealVec]

/-- Characterization of `signAbstraction t x i = .pos`. -/
@[simp, grind =]
lemma signAbstraction_eq_pos_iff {ι : Type*} (t x : ι → ℝ) (i : ι) :
    signAbstraction t x i = .pos ↔ t i < x i := by
  unfold signAbstraction
  split_ifs <;> simp_all

/-- Characterization of `signAbstraction t x i = .neg`. -/
@[simp, grind =]
lemma signAbstraction_eq_neg_iff {ι : Type*} (t x : ι → ℝ) (i : ι) :
    signAbstraction t x i = .neg ↔ x i < t i := by
  unfold signAbstraction
  split_ifs with h1 h2
  · simp [lt_asymm h1]
  · simp [h2]
  · simp [h2]

/-- Characterization of `signAbstraction t x i = .zero`. -/
@[simp, grind =]
lemma signAbstraction_eq_zero_iff {ι : Type*} (t x : ι → ℝ) (i : ι) :
    signAbstraction t x i = .zero ↔ x i = t i := by
  unfold signAbstraction
  split_ifs with h1 h2
  · simp [ne_of_gt h1]
  · simp [ne_of_lt h2]
  · simp [le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)]

/-- `signAbstraction t x` is identically `.zero` iff `x = t`. -/
lemma signAbstraction_eq_const_zero_iff {ι : Type*} (t x : ι → ℝ) :
    signAbstraction t x = (fun _ ↦ .zero) ↔ x = t := by
  simp [funext_iff]

/-- For `x ≤ t`, `signAbstraction t x i` is never `.pos`. -/
lemma signAbstraction_ne_pos_of_le {ι : Type*} {t x : ι → ℝ} (hx : x ≤ t) (i : ι) :
    signAbstraction t x i ≠ .pos := by
  simp [not_lt.mpr (hx i)]

/-- For `t ≤ x`, `signAbstraction t x i` is never `.neg`. -/
lemma signAbstraction_ne_neg_of_ge {ι : Type*} {t x : ι → ℝ} (hx : t ≤ x) (i : ι) :
    signAbstraction t x i ≠ .neg := by
  simp [not_lt.mpr (hx i)]

end MDPBasic

end Papers.arxiv_2502_19923
