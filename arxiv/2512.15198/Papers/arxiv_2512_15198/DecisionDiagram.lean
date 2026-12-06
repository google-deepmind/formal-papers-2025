module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Nafar, Michael Römer, Lin Xie, "A
   Clustering-Based Variable Ordering Framework for Relaxed Decision Diagrams for Maximum
   Weighted Independent Set Problem", arXiv:2512.15198 (v1), https://arxiv.org/abs/2512.15198v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15198.Defs

/-!
# Exact and Approximate Decision Diagrams and Dynamic Programming Compilation

Formalizes Section 2 of Nafar, Römer, and Xie (`arXiv:2512.15198v1`) on canonical
`Optimization.DecisionDiagram.MDD` and `Optimization.RecursiveFormulation` carriers:

- Maximization bounds (`isExact_isRestricted`, `isExact_isRelaxed`, `isRestricted_primal_bound`,
  `isRelaxed_dual_bound`, `isExact_optimal_iff`, `isExact_shortestValue_eq_probOptVal`).
- Prefix/suffix DP evaluation (`DPFormulation.mem_feasibleSet_iff_isFeasibleBits`,
  `DPFormulation.objectiveFn_eq_sum`), state equivalence and reduced layers (Definition 1:
  `IsEquivalentStatesAt`, `IsEquivalentStatesAt.{refl,symm,trans}`,
  `isEquivalentStatesAt_of_feasibleDominatesAt`, `IsReducedLayer`, `IsReducedLayer.injective`),
  stepwise dominance (`StepDominatesAt.{refl,trans,step}`, `StepDominatesAt.dominatesAt`,
  `stepDominatesAt_last`, `FeasibleDominatesAt`,
  `stepDominatesAt_of_feasibleDominatesAt_of_reward_eq`,
  `ValidMergeOperator.foldl_stepDominatesAt`).
- Top-down layer compilation and MDD bridges (`compileTopDownStates_card_le`,
  `compileTopDownStates_eq_unrelaxed_of_card_le`, `ValidRelaxedLayers.toMDD`,
  `ValidRelaxedLayers.toSingleTargetMDD`, `ValidRelaxedLayers.toMDDWith`,
  `ValidRelaxedLayers.ofCompileTopDown`, `exactLayers`, `ValidRelaxedLayers.isExact_of_eq`,
  `exactMDD`, `restrictMDD`, `restrictMDD_isExact_of_card_le`).
-/

public section

namespace Papers.arxiv_2512_15198

open Optimization Optimization.DecisionDiagram

/-! ### Canonical `MDD` Maximization Bounds (`OrderDual`) -/

section MaximizationBounds
variable {n : ℕ} {R : Type*} [AddCommMonoid R]

/-- Every exact binary MDD for maximization is a restricted MDD. -/
theorem isExact_isRestricted [Preorder R] {M : MDD n Bool Rᵒᵈ} {feasible : Set (Fin n → Bool)}
    {obj : (Fin n → Bool) → R} (h : M.IsExact feasible (OrderDual.toDual ∘ obj)) :
    M.IsRestricted feasible (OrderDual.toDual ∘ obj) := h.isRestricted

/-- Every exact binary MDD for maximization is a relaxed MDD. -/
theorem isExact_isRelaxed [Preorder R] {M : MDD n Bool Rᵒᵈ} {feasible : Set (Fin n → Bool)}
    {obj : (Fin n → Bool) → R} (h : M.IsExact feasible (OrderDual.toDual ∘ obj)) :
    M.IsRelaxed feasible (OrderDual.toDual ∘ obj) := h.isRelaxed

section Ordered
variable [LinearOrder R] {M : MDD n Bool Rᵒᵈ}
  {feasible : Set (Fin n → Bool)} {obj : (Fin n → Bool) → R}

/-- Primal lower bound for maximization on a restricted `MDD n Bool Rᵒᵈ`. -/
theorem isRestricted_primal_bound [IsOrderedAddMonoid R]
    (h : M.IsRestricted feasible (OrderDual.toDual ∘ obj)) :
    (∀ p : Quiver.Path M.rootNode M.termNode, M.pathAssign h.isFull p ∈ feasible ∧
      OrderDual.ofDual (p.addWeight M.arcWeight) ≤ obj (M.pathAssign h.isFull p)) ∧
      probOptVal feasible (OrderDual.toDual ∘ obj) ≤ M.shortestValue :=
  ⟨fun p ↦ let ⟨hm, hle⟩ := h.2 h.isFull p; ⟨hm, OrderDual.toDual_le.mp hle⟩,
    h.probOptVal_le_shortestValue_of_finite (Set.toFinite feasible)⟩

/-- Dual upper bound for maximization on a relaxed `MDD n Bool Rᵒᵈ`. -/
theorem isRelaxed_dual_bound [IsOrderedAddMonoid R]
    (h : M.IsRelaxed feasible (OrderDual.toDual ∘ obj)) :
    (∀ x ∈ feasible, ∃ p : Quiver.Path M.rootNode M.termNode,
      M.pathAssign h.isFull p = x ∧ obj x ≤ OrderDual.ofDual (p.addWeight M.arcWeight)) ∧
      M.shortestValue ≤ probOptVal feasible (OrderDual.toDual ∘ obj) ∧
      (feasible.Nonempty → ∃ p : Quiver.Path M.rootNode M.termNode,
        ((p.addWeight M.arcWeight : Rᵒᵈ) : WithTop Rᵒᵈ) = M.shortestValue) :=
  ⟨fun x hx ↦ let ⟨p, hp, hle⟩ := h.2 h.isFull x hx; ⟨p, hp, OrderDual.le_toDual.mp hle⟩,
    h.shortestValue_le_probOptVal_of_finite (Set.toFinite feasible),
    fun ⟨x, hx⟩ ↦ let ⟨p, _, _⟩ := h.2 h.isFull x hx
      M.exists_path_addWeight_eq_shortestValue ⟨p⟩⟩

/-- A path `pStar` in an exact `MDD n Bool Rᵒᵈ` maximizes path weight iff
`M.pathAssign h.isFull pStar` maximizes `obj` over `feasible`. -/
theorem isExact_optimal_iff (h : M.IsExact feasible (OrderDual.toDual ∘ obj))
    (pStar : Quiver.Path M.rootNode M.termNode) :
    (∀ p : Quiver.Path M.rootNode M.termNode,
      OrderDual.ofDual (p.addWeight M.arcWeight) ≤
        OrderDual.ofDual (pStar.addWeight M.arcWeight)) ↔
      (M.pathAssign h.isFull pStar ∈ feasible ∧
        ∀ x ∈ feasible, obj x ≤ obj (M.pathAssign h.isFull pStar)) :=
  let ⟨h1, h2⟩ := h.2 h.isFull
  have hw (p : Quiver.Path M.rootNode M.termNode) :
      OrderDual.ofDual (p.addWeight M.arcWeight) = obj (M.pathAssign h.isFull p) :=
    congrArg OrderDual.ofDual (h1 p).2
  ⟨fun hm ↦ ⟨(h1 pStar).1, fun x hx ↦ by
      obtain ⟨p, rfl, -⟩ := h2 x hx; rw [← hw p, ← hw pStar]; exact hm p⟩,
    fun ⟨_, ho⟩ p ↦ by rw [hw p, hw pStar]; exact ho _ (h1 p).1⟩

/-- In an exact `MDD n Bool Rᵒᵈ`,
`M.shortestValue = probOptVal feasible (OrderDual.toDual ∘ obj)`. -/
theorem isExact_shortestValue_eq_probOptVal [IsOrderedAddMonoid R]
    (h : M.IsExact feasible (OrderDual.toDual ∘ obj)) :
    M.shortestValue = probOptVal feasible (OrderDual.toDual ∘ obj) :=
  h.shortestValue_eq_probOptVal_of_finite (Set.toFinite feasible)

end Ordered
end MaximizationBounds

/-! ### Dynamic Programming Prefix Evaluation and Stepwise Dominance -/

namespace DPFormulation
section DPTheory
variable {n : ℕ} {State R : Type*} [AddCommMonoid R] (dp : DPFormulation n State R)

private lemma runPrefix_congr {m₁ m₂ : ℕ} (hm : m₁ = m₂) (h₁ : m₁ ≤ n) (h₂ : m₂ ≤ n)
    (x₁ : Fin m₁ → Bool) (x₂ : Fin m₂ → Bool)
    (hx : ∀ (i : ℕ) (hi₁ : i < m₁) (hi₂ : i < m₂), x₁ ⟨i, hi₁⟩ = x₂ ⟨i, hi₂⟩) :
    dp.runPrefix m₁ h₁ x₁ = dp.runPrefix m₂ h₂ x₂ := by
  subst hm; congr 1; ext i; exact hx i.1 i.2 i.2

private lemma runPrefix_state_eq_stateAt (x : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    (dp.runPrefix k hk (fun i ↦ x ⟨i.1, lt_of_lt_of_le i.2 hk⟩)).1 =
      dp.stateAt x ⟨k, Nat.lt_succ_of_le hk⟩ := by
  induction k with
  | zero => rw [runPrefix_zero]; exact (dp.stateAt_zero x).symm
  | succ k ih =>
      rw [runPrefix_succ]
      change dp.transition ⟨k, hk⟩ (dp.runPrefix k (Nat.le_of_succ_le hk)
        (fun i ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩)).1 (x ⟨k, hk⟩) = _
      rw [ih (Nat.le_of_succ_le hk)]; exact (dp.stateAt_succ x ⟨k, hk⟩).symm

/-- Feasible binary assignments of `dp` coincide with `RecursiveFormulation.IsFeasibleBits`. -/
theorem mem_feasibleSet_iff_isFeasibleBits (x : Fin n → Bool) :
    x ∈ dp.feasibleSet ↔ dp.IsFeasibleBits x := by
  rw [mem_feasibleSet_iff, RecursiveFormulation.isFeasibleBits_iff_forall]
  have hf : ∀ (k : ℕ) (hk : k ≤ n),
      (dp.runPrefix k hk (fun i ↦ x ⟨i.1, lt_of_lt_of_le i.2 hk⟩)).2.2 ↔
        ∀ i : Fin n, i.1 < k → x i ∈ dp.feasibleActions i (dp.stateAt x i.castSucc) := by
    intro k; induction k with
    | zero => intro _; rw [runPrefix_zero]
              exact ⟨fun _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ ↦ trivial⟩
    | succ k ih =>
        intro hk; rw [runPrefix_succ]; dsimp only
        rw [show (fun i : Fin k ↦ x ⟨i.castSucc.1, lt_of_lt_of_le i.castSucc.2 hk⟩) =
            (fun i : Fin k ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) from rfl,
          ih (Nat.le_of_succ_le hk), runPrefix_state_eq_stateAt]
        refine ⟨fun ⟨hp, hl⟩ i hi ↦ ?_, fun ha ↦ ⟨fun i hi ↦ ha i (Nat.lt_succ_of_lt hi),
          ha ⟨k, hk⟩ (Nat.lt_succ_self k)⟩⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        exacts [hp i hlt, (Fin.ext heq : i = ⟨k, hk⟩) ▸ hl]
  have h := hf n le_rfl
  rw [show (fun i : Fin n ↦ x ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩) = x from rfl] at h
  exact h.trans ⟨fun a i ↦ a i i.isLt, fun a i _ ↦ a i⟩

/-- Trajectory sum formula for `dp.objectiveFn`. -/
theorem objectiveFn_eq_sum (x : Fin n → Bool) :
    dp.objectiveFn x = ∑ i : Fin n, dp.reward i (dp.stateAt x i.castSucc) (x i) := by
  rw [objectiveFn_def]
  have hsum : ∀ (k : ℕ) (hk : k ≤ n),
      (dp.runPrefix k hk (fun i : Fin k ↦ x ⟨i.1, lt_of_lt_of_le i.2 hk⟩)).2.1 =
        ∑ i : Fin k, dp.reward ⟨i.1, lt_of_lt_of_le i.2 hk⟩
          (dp.stateAt x ⟨i.1, Nat.lt_succ_of_le (le_of_lt (lt_of_lt_of_le i.2 hk))⟩)
          (x ⟨i.1, lt_of_lt_of_le i.2 hk⟩) := by
    intro k; induction k with
    | zero => intro _; simp [runPrefix_zero]
    | succ k ih =>
        intro hk; rw [runPrefix_succ, Fin.sum_univ_castSucc]; dsimp only
        rw [show (fun i : Fin k ↦ x ⟨i.castSucc.1, lt_of_lt_of_le i.castSucc.2 hk⟩) =
            (fun i : Fin k ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) from rfl,
          ih (Nat.le_of_succ_le hk), runPrefix_state_eq_stateAt]; rfl
  have h := hsum n le_rfl
  rwa [show (fun i : Fin n ↦ x ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩) = x from rfl] at h

/-- Suffix feasibility dominance at layer `k`. -/
def FeasibleDominatesAt (k : ℕ) (s₁ s₂ : State) : Prop :=
  ∀ (rem : ℕ) (hkr : k + rem ≤ n) (y : Fin rem → Bool),
    (dp.runSuffix k rem hkr s₁ y).2.2 → (dp.runSuffix k rem hkr s₂ y).2.2

/-- Characterization of `FeasibleDominatesAt`. -/
lemma feasibleDominatesAt_iff (k : ℕ) (s₁ s₂ : State) :
    dp.FeasibleDominatesAt k s₁ s₂ ↔
      ∀ (rem : ℕ) (hkr : k + rem ≤ n) (y : Fin rem → Bool),
        (dp.runSuffix k rem hkr s₁ y).2.2 → (dp.runSuffix k rem hkr s₂ y).2.2 := Iff.rfl

/-- Two states `s₁` and `s₂` at layer `k` are equivalent if they admit the same feasible suffix
completions over the remaining `n - k` variables (Definition 1). -/
def IsEquivalentStatesAt (k : ℕ) (hk : k ≤ n) (s₁ s₂ : State) : Prop :=
  ∀ y : Fin (n - k) → Bool,
    (dp.runSuffix k (n - k) (Nat.add_sub_of_le hk).le s₁ y).2.2 ↔
      (dp.runSuffix k (n - k) (Nat.add_sub_of_le hk).le s₂ y).2.2

/-- Characterization of `IsEquivalentStatesAt`. -/
lemma isEquivalentStatesAt_iff (k : ℕ) (hk : k ≤ n) (s₁ s₂ : State) :
    dp.IsEquivalentStatesAt k hk s₁ s₂ ↔
      ∀ y : Fin (n - k) → Bool,
        (dp.runSuffix k (n - k) (Nat.add_sub_of_le hk).le s₁ y).2.2 ↔
          (dp.runSuffix k (n - k) (Nat.add_sub_of_le hk).le s₂ y).2.2 := Iff.rfl

/-- A layer with node index type `α` and state assignment `stateOf` is reduced at depth `k` if
no two distinct nodes carry equivalent states (Definition 1). -/
def IsReducedLayer (k : ℕ) (hk : k ≤ n) {α : Type*} (stateOf : α → State) : Prop :=
  ∀ u v : α, dp.IsEquivalentStatesAt k hk (stateOf u) (stateOf v) → u = v

/-- Characterization of `IsReducedLayer`. -/
lemma isReducedLayer_iff (k : ℕ) (hk : k ≤ n) {α : Type*} (stateOf : α → State) :
    dp.IsReducedLayer k hk stateOf ↔
      ∀ u v : α, dp.IsEquivalentStatesAt k hk (stateOf u) (stateOf v) → u = v := Iff.rfl

section EquivLayers
variable {dp}

/-- Reflexivity of state equivalence `IsEquivalentStatesAt`. -/
theorem IsEquivalentStatesAt.refl (dp : DPFormulation n State R) (k : ℕ) (hk : k ≤ n)
    (s : State) : dp.IsEquivalentStatesAt k hk s s := by
  rw [isEquivalentStatesAt_iff]; exact fun _ ↦ Iff.rfl

/-- Symmetry of state equivalence `IsEquivalentStatesAt`. -/
theorem IsEquivalentStatesAt.symm {k : ℕ} {hk : k ≤ n} {s₁ s₂ : State}
    (h : dp.IsEquivalentStatesAt k hk s₁ s₂) : dp.IsEquivalentStatesAt k hk s₂ s₁ := by
  rw [isEquivalentStatesAt_iff] at h ⊢; exact fun y ↦ (h y).symm

/-- Transitivity of state equivalence `IsEquivalentStatesAt`. -/
theorem IsEquivalentStatesAt.trans {k : ℕ} {hk : k ≤ n} {s₁ s₂ s₃ : State}
    (h12 : dp.IsEquivalentStatesAt k hk s₁ s₂) (h23 : dp.IsEquivalentStatesAt k hk s₂ s₃) :
    dp.IsEquivalentStatesAt k hk s₁ s₃ := by
  rw [isEquivalentStatesAt_iff] at h12 h23 ⊢; exact fun y ↦ (h12 y).trans (h23 y)

/-- Mutual suffix feasibility dominance implies state equivalence `IsEquivalentStatesAt`. -/
theorem isEquivalentStatesAt_of_feasibleDominatesAt {k : ℕ} (hk : k ≤ n) {s₁ s₂ : State}
    (h12 : dp.FeasibleDominatesAt k s₁ s₂) (h21 : dp.FeasibleDominatesAt k s₂ s₁) :
    dp.IsEquivalentStatesAt k hk s₁ s₂ := by
  rw [isEquivalentStatesAt_iff]
  rw [feasibleDominatesAt_iff] at h12 h21
  exact fun y ↦ ⟨h12 (n - k) (Nat.add_sub_of_le hk).le y,
    h21 (n - k) (Nat.add_sub_of_le hk).le y⟩

/-- In a reduced layer, distinct nodes map to distinct DP states. -/
theorem IsReducedLayer.injective {k : ℕ} {hk : k ≤ n} {α : Type*} {stateOf : α → State}
    (hred : dp.IsReducedLayer k hk stateOf) : Function.Injective stateOf := by
  rw [isReducedLayer_iff] at hred
  intro u v huv
  exact hred u v (by rw [huv]; exact IsEquivalentStatesAt.refl dp k hk (stateOf v))

end EquivLayers

section Dominance
variable [Preorder R] {dp}

/-- Reflexivity of stepwise state dominance `StepDominatesAt`. -/
theorem StepDominatesAt.refl (dp : DPFormulation n State R) (k : ℕ) (s : State) :
    dp.StepDominatesAt k s s := by rw [stepDominatesAt_iff]; exact fun _ _ _ h ↦ ⟨h, fun _ ↦ le_rfl⟩

/-- Transitivity of stepwise state dominance `StepDominatesAt`. -/
theorem StepDominatesAt.trans {k : ℕ} {s₁ s₂ s₃ : State}
    (h12 : dp.StepDominatesAt k s₁ s₂) (h23 : dp.StepDominatesAt k s₂ s₃) :
    dp.StepDominatesAt k s₁ s₃ := by
  rw [stepDominatesAt_iff] at h12 h23 ⊢; intro rem hkr y hf1
  obtain ⟨hf2, r12⟩ := h12 rem hkr y hf1; obtain ⟨hf3, r23⟩ := h23 rem hkr y hf2
  exact ⟨hf3, fun j ↦ (r12 j).trans (r23 j)⟩

/-- One-step preservation under `StepDominatesAt`. -/
theorem StepDominatesAt.step {k : ℕ} (hk : k < n) {s₁ s₂ : State}
    (hdom : dp.StepDominatesAt k s₁ s₂) {d : Bool}
    (hd : d ∈ dp.feasibleActions ⟨k, hk⟩ s₁) :
    d ∈ dp.feasibleActions ⟨k, hk⟩ s₂ ∧
      dp.reward ⟨k, hk⟩ s₁ d ≤ dp.reward ⟨k, hk⟩ s₂ d ∧
      dp.StepDominatesAt (k + 1) (dp.transition ⟨k, hk⟩ s₁ d) (dp.transition ⟨k, hk⟩ s₂ d) := by
  rw [stepDominatesAt_iff] at hdom ⊢
  have h1 := hdom 1 hk (fun _ ↦ d) (by rw [runSuffix_succ]; exact ⟨hd, trivial⟩)
  refine ⟨by simpa [runSuffix_succ] using h1.1, by simpa [runSuffix_zero] using h1.2 0,
    fun rem hkr y hy ↦ ?_⟩
  have hsuff := hdom (rem + 1) (by omega) (Fin.cons d y) (by rw [runSuffix_succ]; exact ⟨hd, hy⟩)
  refine ⟨by have hs := hsuff.1; rw [runSuffix_succ] at hs; exact hs.2, fun j ↦ ?_⟩
  have hrewj := hsuff.2 j.succ; dsimp only at hrewj ⊢
  have hidx : (⟨k + j.succ.1, by omega⟩ : Fin n) = ⟨(k + 1) + j.1, by omega⟩ :=
    Fin.ext (Nat.add_right_comm k j.1 1)
  have hpref (s : State) : (dp.runSuffix k j.succ.1 (by omega) s
      (fun i ↦ Fin.cons (α := fun _ ↦ Bool) d y ⟨i.1, lt_trans i.2 j.succ.2⟩)).1 =
      (dp.runSuffix (k + 1) j.1 (by omega) (dp.transition ⟨k, hk⟩ s d)
        (fun i ↦ y ⟨i.1, lt_trans i.2 j.2⟩)).1 := by
    change (dp.runSuffix k (j.1 + 1) (by omega) s _).1 = _; rw [runSuffix_succ]; rfl
  rwa [hidx, Fin.cons_succ, hpref s₁, hpref s₂] at hrewj

/-- Stepwise dominance `StepDominatesAt` implies aggregate suffix dominance `DominatesAt`. -/
theorem StepDominatesAt.dominatesAt [AddLeftMono R] [AddRightMono R] {k : ℕ} {s₁ s₂ : State}
    (h : dp.StepDominatesAt k s₁ s₂) : dp.DominatesAt k s₁ s₂ := by
  rw [dominatesAt_iff]; intro rem hkr y hy
  induction rem generalizing k s₁ s₂ with
  | zero => rw [runSuffix_zero, runSuffix_zero]; exact ⟨trivial, le_rfl⟩
  | succ rem ih =>
      rw [runSuffix_succ] at hy ⊢
      obtain ⟨hf2, hrew_le, hstep⟩ := h.step (by omega) hy.1
      obtain ⟨hs2, hs_le⟩ := ih hstep (by omega) (fun i ↦ y i.succ) hy.2
      exact ⟨⟨hf2, hs2⟩, add_le_add hrew_le hs_le⟩

/-- At the terminal layer `k = n`, every state step-dominates every other state. -/
theorem stepDominatesAt_last (dp : DPFormulation n State R) (s₁ s₂ : State) :
    dp.StepDominatesAt n s₁ s₂ := by
  rw [stepDominatesAt_iff]; intro rem hkr _ _; obtain rfl : rem = 0 := by omega
  rw [runSuffix_zero]; exact ⟨trivial, fun j ↦ Fin.elim0 j⟩

/-- State-independent stage rewards lift suffix feasibility dominance to `StepDominatesAt`. -/
theorem stepDominatesAt_of_feasibleDominatesAt_of_reward_eq
    (hrew : ∀ (k : Fin n) (s₁ s₂ : State) (d : Bool), dp.reward k s₁ d = dp.reward k s₂ d)
    {k : ℕ} {s₁ s₂ : State} (hfeas : dp.FeasibleDominatesAt k s₁ s₂) :
    dp.StepDominatesAt k s₁ s₂ := by
  rw [stepDominatesAt_iff]; intro rem hkr y hy
  exact ⟨hfeas rem hkr y hy, fun _ ↦ le_of_eq (hrew _ _ _ _)⟩

/-- Folding a valid merge operator over `s :: rest` step-dominates every element at layer `k`. -/
theorem ValidMergeOperator.foldl_stepDominatesAt {merge : State → State → State}
    (hmerge : dp.ValidMergeOperator merge) (k : ℕ) (s : State) (rest : List State) :
    ∀ u ∈ s :: rest, dp.StepDominatesAt k u (rest.foldl merge s) := by
  rw [validMergeOperator_iff] at hmerge
  induction rest generalizing s with
  | nil =>
      intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact StepDominatesAt.refl dp k u
  | cons t rest ih =>
      intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
      · exact (hmerge k u t).1.trans (ih (merge u t) _ List.mem_cons_self)
      · rcases List.mem_cons.mp hu' with rfl | hu''
        · exact (hmerge k s u).2.trans (ih (merge s u) _ List.mem_cons_self)
        · exact ih (merge s t) u (List.mem_cons_of_mem _ hu'')

end Dominance
end DPTheory

/-! ### Top-Down Layer Compilation and `buildMDD` -/

section CompileAndBuild
variable {n : ℕ} {State R : Type*} (dp : DPFormulation n State R)

/-- Each state in `L` generates at most `2` successor states in `dp.rawNextStates k L`. -/
theorem card_rawNextStates_le_two_mul [DecidableEq State] (k : Fin n) (L : Finset State) :
    (dp.rawNextStates k L).card ≤ 2 * L.card := by
  rw [RecursiveFormulation.rawNextStates_def]
  calc (L.biUnion fun s ↦ (dp.feasibleActions k s).image (dp.transition k s)).card
      ≤ ∑ s ∈ L, ((dp.feasibleActions k s).image (dp.transition k s)).card := Finset.card_biUnion_le
    _ ≤ ∑ s ∈ L, (dp.feasibleActions k s).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ ≤ ∑ _ ∈ L, 2 := Finset.sum_le_sum fun s _ ↦ (Finset.card_le_univ _).trans (by simp)
    _ = 2 * L.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

private lemma buildLayerStates_unfold [DecidableEq State] (W : ℕ)
    (reduce : Finset State → Finset State) (k : Fin n) (L : Finset State) :
    dp.buildLayerStates W reduce k L =
      if W < (dp.rawNextStates k L).card then reduce (dp.rawNextStates k L)
      else dp.rawNextStates k L := rfl

/-- Width bound for `compileTopDownStates` when `1 ≤ W` and `reduce` caps layer size at `W`. -/
theorem compileTopDownStates_card_le [DecidableEq State] (W : ℕ) (hW : 1 ≤ W)
    (reduce : Finset State → Finset State) (hreduce : ∀ L, (reduce L).card ≤ W)
    (m : ℕ) (hm : m ≤ n) : (dp.compileTopDownStates W reduce m hm).card ≤ W := by
  cases m with
  | zero => rw [compileTopDownStates_zero, Finset.card_singleton]; exact hW
  | succ m =>
      rw [compileTopDownStates_succ, buildLayerStates_unfold]; split_ifs
      exacts [hreduce _, Nat.not_lt.mp ‹_›]

/-- Exactness criterion: when unrelaxed layers never exceed `W`, `compileTopDownStates W reduce`
agrees with `compileTopDownStates W id`. -/
theorem compileTopDownStates_eq_unrelaxed_of_card_le [DecidableEq State] (W : ℕ)
    (reduce : Finset State → Finset State)
    (hbound : ∀ (m : ℕ) (hm : m < n),
      (dp.rawNextStates ⟨m, hm⟩ (dp.compileTopDownStates W id m (Nat.le_of_lt hm))).card ≤ W)
    (m : ℕ) (hm : m ≤ n) :
    dp.compileTopDownStates W reduce m hm = dp.compileTopDownStates W id m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [compileTopDownStates_succ, buildLayerStates_unfold, ih (Nat.le_of_succ_le hm)]
      have hnot : ¬ W < (dp.rawNextStates ⟨m, hm⟩
          (dp.compileTopDownStates W id m (Nat.le_of_succ_le hm))).card :=
        Nat.not_lt.mpr (hbound m hm)
      simp only [ite_eq_right (fun h ↦ False.elim (hnot h))]

section BuildMDDDefs
variable [DecidableEq R]

/-- Constructs an `MDD n Bool Rᵒᵈ` from layers, terminal state, node numbering, and arc filter. -/
@[expose] def buildMDD (layers : Fin (n + 1) → Finset State) (termState : State)
    (nodeId : Fin (n + 1) → State → ℕ) (arcCond : Fin n → State → Bool → State → Bool) :
    MDD n Bool Rᵒᵈ where
  rootLayer := 0
  termLayer := Fin.last n
  root := nodeId 0 dp.initState
  terminal := nodeId (Fin.last n) termState
  nodes i := (layers i).image (nodeId i)
  arcs k :=
    (layers k.castSucc).biUnion fun s ↦ (dp.feasibleActions k s).biUnion fun d ↦
      ((layers k.succ).filter (fun s' ↦ arcCond k s d s')).image fun s' ↦
        ⟨nodeId k.castSucc s, nodeId k.succ s', d, OrderDual.toDual (dp.reward k s d)⟩

@[simp] lemma buildMDD_rootLayer (ls : Fin (n + 1) → Finset State) (ts : State)
    (nid : Fin (n + 1) → State → ℕ) (ac : Fin n → State → Bool → State → Bool) :
    (dp.buildMDD ls ts nid ac).rootLayer = 0 := rfl

@[simp] lemma buildMDD_termLayer (ls : Fin (n + 1) → Finset State) (ts : State)
    (nid : Fin (n + 1) → State → ℕ) (ac : Fin n → State → Bool → State → Bool) :
    (dp.buildMDD ls ts nid ac).termLayer = Fin.last n := rfl

@[simp] lemma buildMDD_nodes (ls : Fin (n + 1) → Finset State) (ts : State)
    (nid : Fin (n + 1) → State → ℕ) (ac : Fin n → State → Bool → State → Bool) (i : Fin (n + 1)) :
    (dp.buildMDD ls ts nid ac).nodes i = (ls i).image (nid i) := rfl

lemma mem_buildMDD_arcs_iff (ls : Fin (n + 1) → Finset State) (ts : State)
    (nid : Fin (n + 1) → State → ℕ) (ac : Fin n → State → Bool → State → Bool)
    (k : Fin n) (a : MDArc Bool Rᵒᵈ) :
    a ∈ (dp.buildMDD ls ts nid ac).arcs k ↔
      ∃ s ∈ ls k.castSucc, ∃ d ∈ dp.feasibleActions k s, ∃ s' ∈ ls k.succ,
        ac k s d s' = true ∧
          ⟨nid k.castSucc s, nid k.succ s', d, OrderDual.toDual (dp.reward k s d)⟩ = a := by
  simp only [buildMDD, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
  exact ⟨fun ⟨s, hs, d, hd, s', ⟨hs', hc⟩, heq⟩ ↦ ⟨s, hs, d, hd, s', hs', hc, heq⟩,
    fun ⟨s, hs, d, hd, s', hs', hc, heq⟩ ↦ ⟨s, hs, d, hd, s', ⟨hs', hc⟩, heq⟩⟩

end BuildMDDDefs
end CompileAndBuild
end DPFormulation

section BuildMDDTheory
variable {n : ℕ} {State R : Type*}

private lemma list_idxOf_injOn [DecidableEq State] (s : Finset State) :
    Set.InjOn (fun a ↦ s.toList.idxOf a) (s : Set State) := fun a ha b hb heq ↦ by
  have hga := List.getElem_idxOf (List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr ha))
  have hgb := List.getElem_idxOf (List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hb))
  rw [← hga, ← hgb]; simp only [heq]

section Helpers
variable [DecidableEq R] (dp : DPFormulation n State R)
  {layers : Fin (n + 1) → Finset State} {termState : State}
  (nodeId : Fin (n + 1) → State → ℕ) (arcCond : Fin n → State → Bool → State → Bool)

private lemma buildMDD_isFull (hRoot : layers 0 = {dp.initState})
    (hTerm : layers (Fin.last n) = {termState}) :
    (dp.buildMDD layers termState nodeId arcCond).IsFull := by
  refine ⟨⟨Fin.zero_le _, by simp [DPFormulation.buildMDD, hRoot],
    by simp [DPFormulation.buildMDD, hTerm], fun i hi ↦ ?_, fun k a ha ↦ ?_⟩, rfl, rfl⟩
  · rcases hi with hlt | hgt
    exacts [absurd hlt (Fin.not_lt_zero i), absurd hgt (not_lt_of_ge (Fin.le_last i))]
  · obtain ⟨s, hs, _, _, s', hs', _, rfl⟩ :=
      (dp.mem_buildMDD_arcs_iff layers termState nodeId arcCond k a).mp ha
    exact ⟨Finset.mem_image_of_mem _ hs, Finset.mem_image_of_mem _ hs'⟩

private lemma buildMDD_width_le {W : ℕ} (hcard : ∀ i : Fin (n + 1), (layers i).card ≤ W) :
    (dp.buildMDD layers termState nodeId arcCond).width ≤ W := by
  rw [MDD.width_def]; refine Finset.sup_le fun i _ ↦ ?_
  rw [MDD.layerWidth_def, DPFormulation.buildMDD_nodes]; exact Finset.card_image_le.trans (hcard i)

private lemma buildMDD_idxOf_injOn [DecidableEq State] (ls : Fin (n + 1) → Finset State)
    (i : Fin (n + 1)) : Set.InjOn (fun s ↦ (ls i).toList.idxOf s) (ls i) :=
  list_idxOf_injOn (ls i)

omit [DecidableEq R] in
private lemma width_le_of_layer_card {W : ℕ} (hW : 1 ≤ W)
    (f : (m : ℕ) → m ≤ n → Finset State) (hf0 : f 0 (Nat.zero_le n) = {dp.initState})
    (hfs : ∀ (m : ℕ) (hm : m + 1 ≤ n), (f (m + 1) hm).card ≤ W) (i : Fin (n + 1)) :
    (f i.1 (Nat.le_of_lt_succ i.isLt)).card ≤ W := by
  rcases Nat.eq_zero_or_pos i.1 with h0 | hipos
  · rw [show f i.1 (Nat.le_of_lt_succ i.isLt) = f 0 (Nat.zero_le n) by congr 1, hf0,
      Finset.card_singleton]; exact hW
  · obtain ⟨m, _⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hipos)
    have hm : m + 1 ≤ n := by have := i.isLt; omega
    rw [show f i.1 (Nat.le_of_lt_succ i.isLt) = f (m + 1) hm by congr 1]; exact hfs m hm

private lemma buildMDD_path_exact [AddCommMonoid R] {nodeId : Fin (n + 1) → State → ℕ}
    {arcCond : Fin n → State → Bool → State → Bool} (hRoot : layers 0 = {dp.initState})
    (hTerm : layers (Fin.last n) = {termState})
    (hInj : ∀ i : Fin (n + 1), Set.InjOn (nodeId i) (layers i))
    (hNoExtra : ∀ (k : Fin n), k.1 + 1 < n →
      ∀ s ∈ layers k.castSucc, ∀ d ∈ dp.feasibleActions k s,
        ∀ s' ∈ layers k.succ, arcCond k s d s' = true → s' = dp.transition k s d) :
    let M := dp.buildMDD layers termState nodeId arcCond
    let hFull : M.IsFull := buildMDD_isFull dp nodeId arcCond hRoot hTerm
    ∀ p : Quiver.Path M.rootNode M.termNode, M.pathAssign hFull p ∈ dp.feasibleSet ∧
      p.addWeight M.arcWeight = OrderDual.toDual (dp.objectiveFn (M.pathAssign hFull p)) := by
  intro M hFull p
  have hlen {u : M.Vertex} (q : Quiver.Path M.rootNode u) : (M.pathLabels q).length = u.1.1.1 := by
    rw [M.pathLabels_length, M.rootNode_val, DPFormulation.buildMDD_rootLayer, Fin.val_zero,
      Nat.sub_zero]
  have haux : ∀ {u : M.Vertex} (q : Quiver.Path M.rootNode u),
      let k := u.1.1.1; let hk : k ≤ n := Nat.le_of_lt_succ u.1.1.isLt
      let xP : Fin k → Bool := fun i ↦ (M.pathLabels q)[i.1]'(by rw [hlen]; exact i.isLt)
      (∃ s ∈ layers u.1.1, u.1.2 = nodeId u.1.1 s ∧ (k < n → s = (dp.runPrefix k hk xP).1)) ∧
        (dp.runPrefix k hk xP).2.2 ∧
        OrderDual.ofDual (q.addWeight M.arcWeight) = (dp.runPrefix k hk xP).2.1 := by
    intro u q; induction q with
    | nil =>
        refine ⟨⟨dp.initState, ?_, rfl, fun _ ↦ rfl⟩, trivial,
          by simp [Quiver.Path.addWeight_nil]; rfl⟩
        rw [M.rootNode_val, DPFormulation.buildMDD_rootLayer,
          hRoot]; exact Finset.mem_singleton_self _
    | @cons u v q e ih =>
        rcases ih with ⟨⟨s₀, hs₀, hu_eq, hs₀_pref⟩, hfq, hwq⟩
        let i : Fin n := M.arrowStep e
        have hcast : i.castSucc = u.1.1 := congrArg Prod.fst (M.arrow_castSucc_src e)
        have hsucc : i.succ = v.1.1 := congrArg Prod.fst (M.arrow_succ_dst e)
        have hu_val : u.1.1.1 = i.1 := by rw [← hcast, Fin.val_castSucc]
        have hv_val : v.1.1.1 = i.1 + 1 := by rw [← hsucc, Fin.val_succ]
        have hs₀_eq := hs₀_pref (by rw [← hcast]; exact i.isLt)
        obtain ⟨s, hs, d, hd, s', hs', hc, harc⟩ :=
          (dp.mem_buildMDD_arcs_iff layers termState nodeId arcCond i (M.arrowArc e)).mp
            (M.arrowArc_mem e)
        obtain rfl : s = s₀ := hInj i.castSucc hs (hcast ▸ hs₀) (by
          have h1 : nodeId i.castSucc s = u.1.2 := by
            have h1' := congrArg Prod.snd (M.arrow_castSucc_src e)
            rw [← harc] at h1'; exact h1'
          rw [h1, hu_eq, hcast])
        have hl_e : M.arrowLabel e = d := by change (M.arrowArc e).label = d; rw [← harc]
        have hw_e : M.arcWeight e = OrderDual.toDual (dp.reward i s d) := by
          change (M.arrowArc e).val = OrderDual.toDual (dp.reward i s d); rw [← harc]
        let xQ : Fin i.1 → Bool :=
          fun j ↦ (M.pathLabels q)[j.1]'(by rw [hlen, hu_val]; exact j.isLt)
        let xQE : Fin (i.1 + 1) → Bool := fun j ↦
          (M.pathLabels (q.cons e))[j.1]'(by rw [hlen, hv_val]; exact j.isLt)
        have hcast_eq : (fun j : Fin i.1 ↦ xQE j.castSucc) = xQ := by
          ext j; simp only [xQE, xQ, M.pathLabels_cons]
          exact List.getElem_append_left (by rw [hlen, hu_val]; exact j.isLt)
        have hlast_eq : xQE (Fin.last i.1) = d := by
          simp only [xQE, M.pathLabels_cons, Fin.val_last]
          rw [List.getElem_append_right (by rw [hlen, hu_val])]; simp [hlen, hu_val, hl_e]
        have hpc := DPFormulation.runPrefix_congr dp hu_val (Nat.le_of_lt_succ u.1.1.isLt)
          (Nat.le_of_lt i.isLt) (fun j ↦ (M.pathLabels q)[j.1]'(by rw [hlen]; exact j.isLt))
          xQ (fun _ _ _ ↦ rfl)
        have hrc := DPFormulation.runPrefix_congr dp hv_val (Nat.le_of_lt_succ v.1.1.isLt) i.isLt
          (fun j ↦ (M.pathLabels (q.cons e))[j.1]'(by rw [hlen]; exact j.isLt))
          xQE (fun _ _ _ ↦ rfl)
        rw [hpc] at hs₀_eq hfq hwq
        change (∃ s ∈ layers v.1.1, v.1.2 = nodeId v.1.1 s ∧ (v.1.1.1 < n → s = _)) ∧
          (dp.runPrefix v.1.1.1 (Nat.le_of_lt_succ v.1.1.isLt) _).2.2 ∧
          OrderDual.ofDual ((q.cons e).addWeight M.arcWeight) =
            (dp.runPrefix v.1.1.1 (Nat.le_of_lt_succ v.1.1.isLt) _).2.1
        rw [hrc, DPFormulation.runPrefix_succ, hcast_eq, hlast_eq]; dsimp only; rw [← hs₀_eq]
        have hdst : nodeId i.succ s' = v.1.2 := by
          have h1 := congrArg Prod.snd (M.arrow_succ_dst e); rwa [← harc] at h1
        refine ⟨⟨s', hsucc ▸ hs', by rw [← hdst, hsucc],
          fun hvlt ↦ hNoExtra i (hv_val ▸ hvlt) s (hcast ▸ hs₀) d hd s' hs' hc⟩,
          ⟨hfq, hd⟩, by rw [Quiver.Path.addWeight_cons, hw_e, ← hwq]; rfl⟩
  obtain ⟨_, hfeas, hwt⟩ := haux p
  have hcongr := DPFormulation.runPrefix_congr dp
    (by rw [M.termNode_val, DPFormulation.buildMDD_termLayer, Fin.val_last])
    (Nat.le_of_lt_succ M.termNode.1.1.isLt) le_rfl
    (fun i ↦ (M.pathLabels p)[i.1]'(by rw [hlen]; exact i.isLt))
    (M.pathAssign hFull p) (fun _ _ _ ↦ rfl)
  rw [hcongr] at hfeas hwt
  exact ⟨(dp.mem_feasibleSet_iff _).mpr hfeas,
    by rw [DPFormulation.objectiveFn_def]; exact congrArg OrderDual.toDual hwt⟩
end Helpers
end BuildMDDTheory

/-! ### `ValidRelaxedLayers` → Canonical and Computable `MDD`s, Exactness, and Restriction -/

namespace ValidRelaxedLayers
section VRLSection
variable {n : ℕ} {State R : Type*} [AddCommMonoid R] [Preorder R] [DecidableEq State]
  {dp : DPFormulation n State R}

/-- Computable MDD construction from `ValidRelaxedLayers`. -/
@[expose] def toMDDWith [DecidableEq R] (VRL : ValidRelaxedLayers dp)
    (nodeId : Fin (n + 1) → State → ℕ) (dom : Fin n → State → State → Bool) : MDD n Bool Rᵒᵈ :=
  dp.buildMDD VRL.layers VRL.terminalState nodeId (fun k s d s' ↦ dom k (dp.transition k s d) s')

lemma mem_toMDDWith_arcs_iff [DecidableEq R] (VRL : ValidRelaxedLayers dp)
    (nodeId : Fin (n + 1) → State → ℕ) (dom : Fin n → State → State → Bool)
    (k : Fin n) (a : MDArc Bool Rᵒᵈ) :
    a ∈ (VRL.toMDDWith nodeId dom).arcs k ↔
      ∃ s ∈ VRL.layers k.castSucc, ∃ d ∈ dp.feasibleActions k s, ∃ s' ∈ VRL.layers k.succ,
        dom k (dp.transition k s d) s' = true ∧
          ⟨nodeId k.castSucc s, nodeId k.succ s', d, OrderDual.toDual (dp.reward k s d)⟩ = a :=
  dp.mem_buildMDD_arcs_iff VRL.layers VRL.terminalState nodeId _ k a

/-- Every `VRL.toMDDWith nodeId dom` is a full-span MDD. -/
theorem toMDDWith_isFull [DecidableEq R] (VRL : ValidRelaxedLayers dp)
    (nodeId : Fin (n + 1) → State → ℕ) (dom : Fin n → State → State → Bool) :
    (VRL.toMDDWith nodeId dom).IsFull :=
  buildMDD_isFull dp nodeId _ VRL.root_eq VRL.terminal_eq

/-- Layer width of `VRL.toMDDWith nodeId dom` equals `(VRL.layers i).card` when `nodeId i` is
injective on `VRL.layers i`. -/
theorem toMDDWith_layerWidth_eq [DecidableEq R] (VRL : ValidRelaxedLayers dp)
    (nodeId : Fin (n + 1) → State → ℕ) (dom : Fin n → State → State → Bool)
    (hInj : ∀ i : Fin (n + 1), Set.InjOn (nodeId i) (VRL.layers i)) (i : Fin (n + 1)) :
    (VRL.toMDDWith nodeId dom).layerWidth i = (VRL.layers i).card := by
  rw [MDD.layerWidth_def, toMDDWith, DPFormulation.buildMDD_nodes]
  exact Finset.card_image_of_injOn (s := VRL.layers i) (hInj i)

/-- Width bound for `VRL.toMDDWith`. -/
theorem toMDDWith_width_le [DecidableEq R] (VRL : ValidRelaxedLayers dp)
    (nodeId : Fin (n + 1) → State → ℕ) (dom : Fin n → State → State → Bool) {W : ℕ}
    (hcard : ∀ i : Fin (n + 1), (VRL.layers i).card ≤ W) : (VRL.toMDDWith nodeId dom).width ≤ W :=
  buildMDD_width_le dp (layers := VRL.layers) nodeId _ hcard

/-- Soundness of `VRL.toMDDWith` as a relaxed MDD when `dom` implies `StepDominatesAt` and covers
every feasible transition in `VRL`. -/
theorem toMDDWith_isRelaxed [AddLeftMono R] [AddRightMono R] [DecidableEq R]
    (VRL : ValidRelaxedLayers dp) (nodeId : Fin (n + 1) → State → ℕ)
    (dom : Fin n → State → State → Bool)
    (hDom : ∀ (k : Fin n) (t s' : State), dom k t s' = true → dp.StepDominatesAt (k.1 + 1) t s')
    (hStep : ∀ (k : Fin n) (s : State), s ∈ VRL.layers k.castSucc →
      ∀ d ∈ dp.feasibleActions k s,
        ∃ s' ∈ VRL.layers k.succ, dom k (dp.transition k s d) s' = true) :
    (VRL.toMDDWith nodeId dom).IsRelaxed dp.feasibleSet (OrderDual.toDual ∘ dp.objectiveFn) := by
  let M := VRL.toMDDWith nodeId dom; have hFull := VRL.toMDDWith_isFull nodeId dom
  refine ⟨hFull, fun _ x hx ↦ ?_⟩
  have hx' := (dp.isFeasibleBits_iff_forall x).mp ((dp.mem_feasibleSet_iff_isFeasibleBits x).mp hx)
  have hbuild : ∀ (k : ℕ) (hk : k ≤ n),
      ∃ (u : M.Vertex) (q : Quiver.Path M.rootNode u) (s : State),
        u.1 = (⟨k, Nat.lt_succ_of_le hk⟩, nodeId ⟨k, Nat.lt_succ_of_le hk⟩ s) ∧
        s ∈ VRL.layers ⟨k, Nat.lt_succ_of_le hk⟩ ∧
        M.pathLabels q = List.ofFn (fun i : Fin k ↦ x ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ∧
        dp.StepDominatesAt k
          (dp.runPrefix k hk (fun i : Fin k ↦ x ⟨i.1, lt_of_lt_of_le i.2 hk⟩)).1 s ∧
        (dp.runPrefix k hk (fun i : Fin k ↦ x ⟨i.1, lt_of_lt_of_le i.2 hk⟩)).2.1 ≤
          OrderDual.ofDual (q.addWeight M.arcWeight) := by
    intro k; induction k with
    | zero =>
        intro _; refine ⟨M.rootNode, Quiver.Path.nil, dp.initState, rfl, ?_, by simp,
          DPFormulation.StepDominatesAt.refl dp 0 _, by simp [Quiver.Path.addWeight_nil]⟩
        change dp.initState ∈ VRL.layers 0; rw [VRL.root_eq]; exact Finset.mem_singleton_self _
    | succ k ih =>
        intro hk
        obtain ⟨u, q, s, hu_val, hs_mem, hlabels, hdom_k, hwt_k⟩ := ih (Nat.le_of_succ_le hk)
        let idx : Fin n := ⟨k, hk⟩
        have hact_star : x idx ∈ dp.feasibleActions idx
            (dp.runPrefix k (Nat.le_of_succ_le hk)
              (fun i ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩)).1 := by
          rw [DPFormulation.runPrefix_state_eq_stateAt]; exact hx' idx
        obtain ⟨hact_s, hrew_le, hdom_next⟩ := hdom_k.step hk hact_star
        obtain ⟨s', hs'_mem, hdom_bool⟩ := hStep idx s hs_mem (x idx) hact_s
        let a : MDArc Bool Rᵒᵈ := ⟨nodeId idx.castSucc s, nodeId idx.succ s', x idx,
          OrderDual.toDual (dp.reward idx s (x idx))⟩
        have ha_mem : a ∈ M.arcs idx := (VRL.mem_toMDDWith_arcs_iff nodeId dom idx a).mpr
          ⟨s, hs_mem, x idx, hact_s, s', hs'_mem, hdom_bool, rfl⟩
        let v : M.Vertex := ⟨(idx.succ, nodeId idx.succ s'), M.arc_dst_mem_vertexFinset ha_mem⟩
        refine ⟨v, q.cons (MDD.Arrow.mk' idx a ha_mem hu_val.symm rfl), s', rfl, hs'_mem, ?_,
          by rw [DPFormulation.runPrefix_succ]; exact hdom_next.trans (hDom idx _ s' hdom_bool),
          by rw [DPFormulation.runPrefix_succ, Quiver.Path.addWeight_cons]
             exact add_le_add hwt_k hrew_le⟩
        rw [M.pathLabels_cons, hlabels, List.ofFn_succ', M.arrowLabel_mk']
        refine List.ext_getElem (by simp) fun j hj1 _ ↦ ?_
        simp only [List.length_append, List.length_ofFn, List.length_singleton] at hj1
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj1) with hlt | heq
        · simp [List.getElem_append_left, List.concat_eq_append, hlt]
        · subst heq; simp [List.concat_eq_append, a, idx]
  obtain ⟨u, q, s, hu_val, hs_mem, hlabels, _, hwt⟩ := hbuild n le_rfl
  obtain rfl : s = VRL.terminalState := by
    have h := hs_mem; change s ∈ VRL.layers (Fin.last n) at h
    rwa [VRL.terminal_eq, Finset.mem_singleton] at h
  obtain rfl : u = M.termNode := Subtype.ext hu_val
  have hwt_p : dp.objectiveFn x ≤ OrderDual.ofDual (q.addWeight M.arcWeight) := by
    simpa [DPFormulation.objectiveFn_def] using hwt
  exact ⟨q, List.ofFn_injective (by rw [M.ofFn_pathAssign hFull q, hlabels]),
    OrderDual.le_toDual.mp hwt_p⟩

/-- Every `r-t` path `p` in `VRL.toMDDWith nodeId dom` whose assignment lies in `dp.feasibleSet`
has path weight at least `dp.objectiveFn (pathAssign p)`. -/
theorem toMDDWith_path_reward_ge [AddLeftMono R] [AddRightMono R] [DecidableEq R]
    (VRL : ValidRelaxedLayers dp) (nodeId : Fin (n + 1) → State → ℕ)
    (dom : Fin n → State → State → Bool)
    (hInj : ∀ i : Fin (n + 1), Set.InjOn (nodeId i) (VRL.layers i))
    (hDom : ∀ (k : Fin n) (t s' : State), dom k t s' = true → dp.StepDominatesAt (k.1 + 1) t s')
    (p : Quiver.Path (VRL.toMDDWith nodeId dom).rootNode (VRL.toMDDWith nodeId dom).termNode)
    (hx : (VRL.toMDDWith nodeId dom).pathAssign (VRL.toMDDWith_isFull nodeId dom) p ∈
      dp.feasibleSet) :
    dp.objectiveFn ((VRL.toMDDWith nodeId dom).pathAssign (VRL.toMDDWith_isFull nodeId dom) p) ≤
      OrderDual.ofDual (p.addWeight (VRL.toMDDWith nodeId dom).arcWeight) := by
  let M := VRL.toMDDWith nodeId dom
  have hFull := VRL.toMDDWith_isFull nodeId dom
  have hlen {u : M.Vertex} (q : Quiver.Path M.rootNode u) : (M.pathLabels q).length = u.1.1.1 := by
    rw [M.pathLabels_length, M.rootNode_val]; dsimp only [M, toMDDWith]
    rw [DPFormulation.buildMDD_rootLayer, Fin.val_zero, Nat.sub_zero]
  have haux : ∀ {u : M.Vertex} (q : Quiver.Path M.rootNode u),
      let k := u.1.1.1
      let hk : k ≤ n := Nat.le_of_lt_succ u.1.1.isLt
      let xP : Fin k → Bool := fun i ↦ (M.pathLabels q)[i.1]'(by rw [hlen]; exact i.isLt)
      ∃ s ∈ VRL.layers u.1.1, u.1.2 = nodeId u.1.1 s ∧
        ((dp.runPrefix k hk xP).2.2 →
          dp.StepDominatesAt k (dp.runPrefix k hk xP).1 s ∧
          (dp.runPrefix k hk xP).2.1 ≤ OrderDual.ofDual (q.addWeight M.arcWeight)) := by
    intro u q
    induction q with
    | nil =>
        refine ⟨dp.initState, ?_, rfl, fun _ ↦
          ⟨DPFormulation.StepDominatesAt.refl dp 0 _, ?_⟩⟩
        · change dp.initState ∈ VRL.layers 0; rw [VRL.root_eq]; exact Finset.mem_singleton_self _
        · simp [Quiver.Path.addWeight_nil]; rfl
    | @cons u v q e ih =>
        rcases ih with ⟨s₀, hs₀, hu_eq, hstep⟩
        let i : Fin n := M.arrowStep e
        have hcast : i.castSucc = u.1.1 := congrArg Prod.fst (M.arrow_castSucc_src e)
        have hsucc : i.succ = v.1.1 := congrArg Prod.fst (M.arrow_succ_dst e)
        have hu_val : u.1.1.1 = i.1 := by rw [← hcast, Fin.val_castSucc]
        have hv_val : v.1.1.1 = i.1 + 1 := by rw [← hsucc, Fin.val_succ]
        obtain ⟨s, hs, d, _, s', hs', hdom_b, harc⟩ :=
          (VRL.mem_toMDDWith_arcs_iff nodeId dom i (M.arrowArc e)).mp (M.arrowArc_mem e)
        obtain rfl : s = s₀ := hInj i.castSucc hs (hcast ▸ hs₀) (by
          have h1 : nodeId i.castSucc s = u.1.2 := by
            have h1' := congrArg Prod.snd (M.arrow_castSucc_src e)
            rw [← harc] at h1'; exact h1'
          rw [h1, hu_eq, hcast])
        have hl_e : M.arrowLabel e = d := by change (M.arrowArc e).label = d; rw [← harc]
        have hw_e : M.arcWeight e = OrderDual.toDual (dp.reward i s d) := by
          change (M.arrowArc e).val = OrderDual.toDual (dp.reward i s d); rw [← harc]
        let xQ : Fin i.1 → Bool :=
          fun j ↦ (M.pathLabels q)[j.1]'(by rw [hlen, hu_val]; exact j.isLt)
        let xQE : Fin (i.1 + 1) → Bool := fun j ↦
          (M.pathLabels (q.cons e))[j.1]'(by rw [hlen, hv_val]; exact j.isLt)
        have hcast_eq : (fun j : Fin i.1 ↦ xQE j.castSucc) = xQ := by
          ext j; simp only [xQE, xQ, M.pathLabels_cons]
          exact List.getElem_append_left (by rw [hlen, hu_val]; exact j.isLt)
        have hlast_eq : xQE (Fin.last i.1) = d := by
          simp only [xQE, M.pathLabels_cons, Fin.val_last]
          rw [List.getElem_append_right (by rw [hlen, hu_val])]; simp [hlen, hu_val, hl_e]
        have hpc := DPFormulation.runPrefix_congr dp hu_val (Nat.le_of_lt_succ u.1.1.isLt)
          (Nat.le_of_lt i.isLt) (fun j ↦ (M.pathLabels q)[j.1]'(by rw [hlen]; exact j.isLt))
          xQ (fun _ _ _ ↦ rfl)
        have hrc := DPFormulation.runPrefix_congr dp hv_val (Nat.le_of_lt_succ v.1.1.isLt) i.isLt
          (fun j ↦ (M.pathLabels (q.cons e))[j.1]'(by rw [hlen]; exact j.isLt))
          xQE (fun _ _ _ ↦ rfl)
        have hdst : nodeId i.succ s' = v.1.2 := by
          have h1 := congrArg Prod.snd (M.arrow_succ_dst e); rwa [← harc] at h1
        refine ⟨s', hsucc ▸ hs', by rw [← hdst, hsucc], fun hfeas ↦ ?_⟩
        rw [hrc, DPFormulation.runPrefix_succ, hcast_eq, hlast_eq] at hfeas ⊢
        dsimp only at hfeas ⊢
        rw [hpc] at hstep
        obtain ⟨hdom_k, hwt_k⟩ := hstep hfeas.1
        rw [hu_val] at hdom_k
        obtain ⟨_, hrew_le, hdom_next⟩ := hdom_k.step i.isLt hfeas.2
        refine ⟨hv_val ▸ hdom_next.trans (hDom i _ s' hdom_b), ?_⟩
        rw [Quiver.Path.addWeight_cons, hw_e]
        exact add_le_add hwt_k hrew_le
  obtain ⟨_, _, _, hres⟩ := haux p
  have hcongr := DPFormulation.runPrefix_congr dp
    (by rw [M.termNode_val]; dsimp only [M, toMDDWith]; rw [DPFormulation.buildMDD_termLayer,
      Fin.val_last])
    (Nat.le_of_lt_succ M.termNode.1.1.isLt) le_rfl
    (fun i ↦ (M.pathLabels p)[i.1]'(by rw [hlen]; exact i.isLt))
    (M.pathAssign hFull p) (fun _ _ _ ↦ rfl)
  rw [hcongr] at hres
  rw [DPFormulation.objectiveFn_def]
  exact (hres ((dp.mem_feasibleSet_iff _).mp hx)).2

/-- Canonical relational relaxed MDD compiled from `VRL` using `idxOf` node IDs, connecting each
transition `t` to all step-dominating states in `VRL.layers k.succ`. See `toSingleTargetMDD` for
single-target merged-node arc redirection. -/
@[expose] noncomputable def toMDD (VRL : ValidRelaxedLayers dp) : MDD n Bool Rᵒᵈ :=
  @ValidRelaxedLayers.toMDDWith n State R _ _ _ dp (Classical.typeDecidableEq R) VRL
    (fun i s ↦ (VRL.layers i).toList.idxOf s)
    (fun k t s' ↦ @decide (dp.StepDominatesAt (k.1 + 1) t s') (Classical.propDecidable _))

/-- `VRL.toMDD` is a full-span MDD. -/
theorem toMDD_isFull (VRL : ValidRelaxedLayers dp) : VRL.toMDD.IsFull :=
  @ValidRelaxedLayers.toMDDWith_isFull n State R _ _ _ dp (Classical.typeDecidableEq R) VRL _ _

/-- Layer width of `VRL.toMDD` equals `(VRL.layers i).card`. -/
theorem toMDD_layerWidth_eq (VRL : ValidRelaxedLayers dp) (i : Fin (n + 1)) :
    VRL.toMDD.layerWidth i = (VRL.layers i).card :=
  @ValidRelaxedLayers.toMDDWith_layerWidth_eq n State R _ _ _ dp (Classical.typeDecidableEq R) VRL
    _ _ (buildMDD_idxOf_injOn VRL.layers) i

/-- Width bound for `VRL.toMDD`. -/
theorem toMDD_width_le (VRL : ValidRelaxedLayers dp) {W : ℕ}
    (hcard : ∀ i : Fin (n + 1), (VRL.layers i).card ≤ W) : VRL.toMDD.width ≤ W :=
  @ValidRelaxedLayers.toMDDWith_width_le n State R _ _ _ dp (Classical.typeDecidableEq R) VRL
    _ _ W hcard

/-- Soundness of `VRL.toMDD` as a relaxed MDD for `dp`. -/
theorem isRelaxed [AddLeftMono R] [AddRightMono R] (VRL : ValidRelaxedLayers dp) :
    VRL.toMDD.IsRelaxed dp.feasibleSet (OrderDual.toDual ∘ dp.objectiveFn) :=
  @ValidRelaxedLayers.toMDDWith_isRelaxed n State R _ _ _ dp _ _
    (Classical.typeDecidableEq R) VRL _ _
    (fun _ _ _ h ↦ @of_decide_eq_true _ (Classical.propDecidable _) h)
    fun k s hs d hd ↦ let ⟨s', hs', hdom⟩ := VRL.step_valid k s hs d hd
      ⟨s', hs', @decide_eq_true _ (Classical.propDecidable _) hdom⟩

/-- Every `r-t` path `p` in `VRL.toMDD` whose assignment lies in `dp.feasibleSet` has path
weight at least `dp.objectiveFn (pathAssign p)`. -/
theorem toMDD_path_reward_ge [AddLeftMono R] [AddRightMono R] (VRL : ValidRelaxedLayers dp)
    (p : Quiver.Path VRL.toMDD.rootNode VRL.toMDD.termNode)
    (hx : VRL.toMDD.pathAssign VRL.toMDD_isFull p ∈ dp.feasibleSet) :
    dp.objectiveFn (VRL.toMDD.pathAssign VRL.toMDD_isFull p) ≤
      OrderDual.ofDual (p.addWeight VRL.toMDD.arcWeight) :=
  @ValidRelaxedLayers.toMDDWith_path_reward_ge n State R _ _ _ dp _ _
    (Classical.typeDecidableEq R) VRL _ _ (buildMDD_idxOf_injOn VRL.layers)
    (fun _ _ _ h ↦ @of_decide_eq_true _ (Classical.propDecidable _) h) p hx

/-- Deterministic single-target state selector for `VRL` at layer transition `k`: preserves `t`
verbatim whenever `t ∈ VRL.layers k.succ` (no spurious redirection for unmerged states), and
otherwise selects a single step-dominating state in `VRL.layers k.succ`. -/
noncomputable def singleTarget (VRL : ValidRelaxedLayers dp) (k : Fin n) (t : State) :
    Option State :=
  if t ∈ VRL.layers k.succ then some t
  else @dite (Option State)
    (∃ s' ∈ VRL.layers k.succ, dp.StepDominatesAt (k.1 + 1) t s')
    (Classical.propDecidable _) (fun h ↦ some (Classical.choose h)) (fun _ ↦ none)

private lemma singleTarget_mem_and_stepDom (VRL : ValidRelaxedLayers dp) (k : Fin n)
    {t s' : State} (ht : VRL.singleTarget k t = some s') :
    s' ∈ VRL.layers k.succ ∧ dp.StepDominatesAt (k.1 + 1) t s' := by
  dsimp only [singleTarget] at ht
  by_cases hmem : t ∈ VRL.layers k.succ
  · rw [ite_eq_left hmem] at ht; cases ht
    exact ⟨hmem, DPFormulation.StepDominatesAt.refl dp _ _⟩
  · rw [ite_eq_right hmem] at ht
    by_cases hex : ∃ s'' ∈ VRL.layers k.succ, dp.StepDominatesAt (k.1 + 1) t s''
    · rw [dite_eq_left hex] at ht; cases ht; exact Classical.choose_spec hex
    · rw [dite_eq_right hex] at ht; cases ht

private lemma exists_singleTarget (VRL : ValidRelaxedLayers dp) (k : Fin n)
    {s : State} (hs : s ∈ VRL.layers k.castSucc) {d : Bool} (hd : d ∈ dp.feasibleActions k s) :
    ∃ s' ∈ VRL.layers k.succ, VRL.singleTarget k (dp.transition k s d) = some s' := by
  dsimp only [singleTarget]
  by_cases hmem : dp.transition k s d ∈ VRL.layers k.succ
  · exact ⟨dp.transition k s d, hmem, ite_eq_left hmem⟩
  · have hex : ∃ s' ∈ VRL.layers k.succ, dp.StepDominatesAt (k.1 + 1) (dp.transition k s d) s' :=
      VRL.step_valid k s hs d hd
    rw [ite_eq_right hmem, dite_eq_left hex]
    exact ⟨Classical.choose hex, (Classical.choose_spec hex).1, rfl⟩

/-- Single-target relaxed `MDD` compiled from `VRL`: redirects every feasible transition from
layer `k` to a unique target state `VRL.singleTarget k (dp.transition k s d)` in
`VRL.layers k.succ` (retaining unmerged transitions verbatim and redirecting merged nodes to a
single target node, matching Algorithm 1 and Section 2). -/
@[expose] noncomputable def toSingleTargetMDD (VRL : ValidRelaxedLayers dp) : MDD n Bool Rᵒᵈ :=
  @ValidRelaxedLayers.toMDDWith n State R _ _ _ dp (Classical.typeDecidableEq R) VRL
    (fun i s ↦ (VRL.layers i).toList.idxOf s)
    (fun k t s' ↦ @decide (VRL.singleTarget k t = some s') (Classical.propDecidable _))

/-- `VRL.toSingleTargetMDD` is a full-span MDD. -/
theorem toSingleTargetMDD_isFull (VRL : ValidRelaxedLayers dp) : VRL.toSingleTargetMDD.IsFull :=
  @ValidRelaxedLayers.toMDDWith_isFull n State R _ _ _ dp (Classical.typeDecidableEq R) VRL _ _

/-- Layer width of `VRL.toSingleTargetMDD` equals `(VRL.layers i).card`. -/
theorem toSingleTargetMDD_layerWidth_eq (VRL : ValidRelaxedLayers dp) (i : Fin (n + 1)) :
    VRL.toSingleTargetMDD.layerWidth i = (VRL.layers i).card :=
  @ValidRelaxedLayers.toMDDWith_layerWidth_eq n State R _ _ _ dp (Classical.typeDecidableEq R) VRL
    _ _ (buildMDD_idxOf_injOn VRL.layers) i

/-- Width bound for `VRL.toSingleTargetMDD`. -/
theorem toSingleTargetMDD_width_le (VRL : ValidRelaxedLayers dp) {W : ℕ}
    (hcard : ∀ i : Fin (n + 1), (VRL.layers i).card ≤ W) : VRL.toSingleTargetMDD.width ≤ W :=
  @ValidRelaxedLayers.toMDDWith_width_le n State R _ _ _ dp (Classical.typeDecidableEq R) VRL
    _ _ W hcard

/-- Soundness of `VRL.toSingleTargetMDD` as a relaxed MDD for `dp`. -/
theorem toSingleTargetMDD_isRelaxed [AddLeftMono R] [AddRightMono R] (VRL : ValidRelaxedLayers dp) :
    VRL.toSingleTargetMDD.IsRelaxed dp.feasibleSet (OrderDual.toDual ∘ dp.objectiveFn) :=
  @ValidRelaxedLayers.toMDDWith_isRelaxed n State R _ _ _ dp _ _
    (Classical.typeDecidableEq R) VRL _ _
    (fun _ _ _ h ↦ (VRL.singleTarget_mem_and_stepDom _
      (@of_decide_eq_true _ (Classical.propDecidable _) h)).2)
    fun k _ hs _ hd ↦ let ⟨s', hs', htar⟩ := VRL.exists_singleTarget k hs hd
      ⟨s', hs', @decide_eq_true _ (Classical.propDecidable _) htar⟩

/-- Every `r-t` path `p` in `VRL.toSingleTargetMDD` whose assignment lies in `dp.feasibleSet`
has path weight at least `dp.objectiveFn (pathAssign p)`. -/
theorem toSingleTargetMDD_path_reward_ge [AddLeftMono R] [AddRightMono R]
    (VRL : ValidRelaxedLayers dp)
    (p : Quiver.Path VRL.toSingleTargetMDD.rootNode VRL.toSingleTargetMDD.termNode)
    (hx : VRL.toSingleTargetMDD.pathAssign VRL.toSingleTargetMDD_isFull p ∈ dp.feasibleSet) :
    dp.objectiveFn (VRL.toSingleTargetMDD.pathAssign VRL.toSingleTargetMDD_isFull p) ≤
      OrderDual.ofDual (p.addWeight VRL.toSingleTargetMDD.arcWeight) :=
  @ValidRelaxedLayers.toMDDWith_path_reward_ge n State R _ _ _ dp _ _
    (Classical.typeDecidableEq R) VRL _ _ (buildMDD_idxOf_injOn VRL.layers)
    (fun _ _ _ h ↦ (VRL.singleTarget_mem_and_stepDom _
      (@of_decide_eq_true _ (Classical.propDecidable _) h)).2) p hx

/-- Single-target arc uniqueness: from any node in `VRL.toSingleTargetMDD`, each decision label
has at most one outgoing arc (no multi-target branching on the same `(src, label)`). -/
theorem toSingleTargetMDD_arcs_functional (VRL : ValidRelaxedLayers dp) (k : Fin n)
    {a₁ a₂ : MDArc Bool Rᵒᵈ} (h₁ : a₁ ∈ VRL.toSingleTargetMDD.arcs k)
    (h₂ : a₂ ∈ VRL.toSingleTargetMDD.arcs k)
    (hsrc : a₁.src = a₂.src) (hlab : a₁.label = a₂.label) : a₁ = a₂ := by
  rcases (@ValidRelaxedLayers.mem_toMDDWith_arcs_iff n State R _ _ _ dp
    (Classical.typeDecidableEq R) VRL _ _ k a₁).mp h₁ with
    ⟨s₁, hs₁, d₁, _, s'₁, _, htar₁, rfl⟩
  rcases (@ValidRelaxedLayers.mem_toMDDWith_arcs_iff n State R _ _ _ dp
    (Classical.typeDecidableEq R) VRL _ _ k a₂).mp h₂ with
    ⟨s₂, hs₂, d₂, _, s'₂, _, htar₂, rfl⟩
  have hs_eq : s₁ = s₂ := buildMDD_idxOf_injOn VRL.layers k.castSucc hs₁ hs₂ hsrc
  have hd_eq : d₁ = d₂ := hlab
  subst hs_eq; subst hd_eq
  have ht₁ := @of_decide_eq_true _ (Classical.propDecidable _) htar₁
  have ht₂ := @of_decide_eq_true _ (Classical.propDecidable _) htar₂
  have hs'_eq : s'₁ = s'₂ := Option.some.inj (ht₁.symm.trans ht₂)
  subst hs'_eq; rfl

/-- Exact transition preservation: whenever `dp.transition k s d ∈ VRL.layers k.succ`, the unique
outgoing arc in `VRL.toSingleTargetMDD` from `s` on label `d` targets `dp.transition k s d`. -/
theorem toSingleTargetMDD_exact_transition_arc (VRL : ValidRelaxedLayers dp) (k : Fin n)
    {s : State} (hs : s ∈ VRL.layers k.castSucc) {d : Bool} (hd : d ∈ dp.feasibleActions k s)
    (hmem : dp.transition k s d ∈ VRL.layers k.succ) :
    ⟨(VRL.layers k.castSucc).toList.idxOf s,
      (VRL.layers k.succ).toList.idxOf (dp.transition k s d),
      d, OrderDual.toDual (dp.reward k s d)⟩ ∈ VRL.toSingleTargetMDD.arcs k := by
  refine (@ValidRelaxedLayers.mem_toMDDWith_arcs_iff n State R _ _ _ dp
    (Classical.typeDecidableEq R) VRL _ _ k _).mpr
    ⟨s, hs, d, hd, dp.transition k s d, hmem, ?_, rfl⟩
  exact @decide_eq_true _ (Classical.propDecidable _)
    (by dsimp only [singleTarget]; rw [ite_eq_left hmem])

/-- Exactness of `VRL.toMDDWith` when no non-exact transition arcs are added at intermediate
layers. -/
theorem isExact_of_eq [AddLeftMono R] [AddRightMono R] [DecidableEq R]
    (VRL : ValidRelaxedLayers dp) (nodeId : Fin (n + 1) → State → ℕ)
    (dom : Fin n → State → State → Bool)
    (hInj : ∀ i : Fin (n + 1), Set.InjOn (nodeId i) (VRL.layers i))
    (hDom : ∀ (k : Fin n) (t s' : State), dom k t s' = true → dp.StepDominatesAt (k.1 + 1) t s')
    (hStep : ∀ (k : Fin n) (s : State), s ∈ VRL.layers k.castSucc →
      ∀ d ∈ dp.feasibleActions k s,
        ∃ s' ∈ VRL.layers k.succ, dom k (dp.transition k s d) s' = true)
    (hNoExtra : ∀ (k : Fin n), k.1 + 1 < n →
      ∀ s ∈ VRL.layers k.castSucc, ∀ d ∈ dp.feasibleActions k s,
        ∀ s' ∈ VRL.layers k.succ, dom k (dp.transition k s d) s' = true →
          s' = dp.transition k s d) :
    (VRL.toMDDWith nodeId dom).IsExact dp.feasibleSet (OrderDual.toDual ∘ dp.objectiveFn) :=
  let hFull := VRL.toMDDWith_isFull nodeId dom
  let hExact := buildMDD_path_exact dp VRL.root_eq VRL.terminal_eq hInj hNoExtra
  ⟨hFull, fun _ ↦ ⟨hExact, fun x hx ↦
    let ⟨p, hp, _⟩ := (VRL.toMDDWith_isRelaxed nodeId dom hDom hStep).2 hFull x hx
    ⟨p, hp, hp ▸ (hExact p).2⟩⟩⟩
end VRLSection

section CompileTopDownVRL
variable {n : ℕ} {State R : Type*} [AddCommMonoid R] [Preorder R] [DecidableEq State]
  (dp : DPFormulation n State R) (W : ℕ) (relax : Finset State → Finset State)
  (hstep : ∀ (k : Fin n) (L : Finset State) (s : State), s ∈ L →
    ∃ s' ∈ (if W < L.card then relax L else L), dp.StepDominatesAt (k.1 + 1) s s')
  (terminalState : State)

/-- Constructs `ValidRelaxedLayers dp` from `dp.compileTopDownStates W relax`. -/
@[expose] noncomputable def ofCompileTopDown : ValidRelaxedLayers dp where
  layers m := if hlt : m.1 < n then dp.compileTopDownStates W relax m.1 (Nat.le_of_lt hlt)
    else {if n = 0 then dp.initState else terminalState}
  terminalState := if n = 0 then dp.initState else terminalState
  root_eq := by
    by_cases hn : 0 < n
    · simp only [Fin.val_zero, hn, ↓reduceDIte, DPFormulation.compileTopDownStates_zero]
    · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
      simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, ite_true]
  terminal_eq := by simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
  step_valid k s hs d hd := by
    have hs' : s ∈ dp.compileTopDownStates W relax k.1 (Nat.le_of_lt k.isLt) := by
      simpa [k.isLt] using hs
    by_cases hlt : k.1 + 1 < n
    · obtain ⟨s', hs'_mem, hdom⟩ := hstep k _ (dp.transition k s d)
        (RecursiveFormulation.mem_rawNextStates_iff.mpr ⟨s, hs', d, hd, rfl⟩)
      refine ⟨s', ?_, hdom⟩
      rw [dite_eq_left (by simp only [Fin.val_succ]; exact hlt)]
      change s' ∈ dp.compileTopDownStates W relax (k.1 + 1) (Nat.le_of_lt hlt)
      rw [DPFormulation.compileTopDownStates_succ]; exact hs'_mem
    · have hsucc_eq : k.succ = Fin.last n :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; have hk := k.isLt; omega)
      refine ⟨if n = 0 then dp.initState else terminalState,
        by rw [hsucc_eq, dite_eq_right (by simp)]; exact Finset.mem_singleton_self _, ?_⟩
      rw [show k.1 + 1 = n by have hk := k.isLt; omega]
      exact DPFormulation.stepDominatesAt_last dp _ _

/-- `ofCompileTopDown` induces a relaxed MDD for `dp`. -/
theorem ofCompileTopDown_isRelaxed [AddLeftMono R] [AddRightMono R] :
    (ofCompileTopDown dp W relax hstep terminalState).toMDD.IsRelaxed
      dp.feasibleSet (OrderDual.toDual ∘ dp.objectiveFn) :=
  (ofCompileTopDown dp W relax hstep terminalState).isRelaxed

/-- Width bound for `ValidRelaxedLayers.ofCompileTopDown`. -/
theorem ofCompileTopDown_width_le (hW : 1 ≤ W) (hcard : ∀ L, (relax L).card ≤ W) :
    (ofCompileTopDown dp W relax hstep terminalState).toMDD.width ≤ W := by
  refine toMDD_width_le _ fun i ↦ ?_; dsimp only [ofCompileTopDown]
  by_cases hlt : i.1 < n
  · rw [dite_eq_left hlt]
    exact dp.compileTopDownStates_card_le W hW relax hcard i.1 (Nat.le_of_lt hlt)
  · rw [dite_eq_right hlt, Finset.card_singleton]; exact hW

omit [DecidableEq State] in
/-- A valid merge operator `merge` satisfies `ofCompileTopDown`'s step-dominance hypothesis
whenever every element of an oversized layer `L` either remains in `relax L` or belongs to a
nonempty list of elements of `L` whose `merge`-fold lies in `relax L`. -/
theorem step_valid_of_validMergeOperator (merge : State → State → State)
    (hmerge : dp.ValidMergeOperator merge)
    (hrelax : ∀ (L : Finset State), W < L.card → ∀ s ∈ L,
      s ∈ relax L ∨ ∃ (u : State) (rest : List State),
        (∀ t ∈ u :: rest, t ∈ L) ∧ s ∈ u :: rest ∧ rest.foldl merge u ∈ relax L)
    (k : Fin n) (L : Finset State) (s : State) (hs : s ∈ L) :
    ∃ s' ∈ (if W < L.card then relax L else L), dp.StepDominatesAt (k.1 + 1) s s' := by
  split_ifs with hgt
  · rcases hrelax L hgt s hs with hs_mem | ⟨u, rest, _, hsu, hfold⟩
    · exact ⟨s, hs_mem, DPFormulation.StepDominatesAt.refl dp _ _⟩
    · exact ⟨rest.foldl merge u, hfold, hmerge.foldl_stepDominatesAt (k.1 + 1) u rest s hsu⟩
  · exact ⟨s, hs, DPFormulation.StepDominatesAt.refl dp _ _⟩

/-- Soundness and width bound for `ofCompileTopDown` driven by a valid merge operator `merge`
and layer relaxation `relax` capping layer width at `W` (`1 ≤ W`). -/
theorem ofCompileTopDown_isRelaxed_and_width_le_of_merge [AddLeftMono R] [AddRightMono R]
    (hW : 1 ≤ W) (merge : State → State → State) (hmerge : dp.ValidMergeOperator merge)
    (hrelax : ∀ (L : Finset State), W < L.card → ∀ s ∈ L,
      s ∈ relax L ∨ ∃ (u : State) (rest : List State),
        (∀ t ∈ u :: rest, t ∈ L) ∧ s ∈ u :: rest ∧ rest.foldl merge u ∈ relax L)
    (hcard : ∀ L, (relax L).card ≤ W) :
    let hstep := step_valid_of_validMergeOperator dp W relax merge hmerge hrelax
    (ofCompileTopDown dp W relax hstep terminalState).toMDD.IsRelaxed
        dp.feasibleSet (OrderDual.toDual ∘ dp.objectiveFn) ∧
      (ofCompileTopDown dp W relax hstep terminalState).toMDD.width ≤ W :=
  ⟨ofCompileTopDown_isRelaxed dp W relax _ terminalState,
    ofCompileTopDown_width_le dp W relax _ terminalState hW hcard⟩

/-- `ofCompileTopDown` induces a single-target relaxed MDD for `dp`. -/
theorem ofCompileTopDown_toSingleTargetMDD_isRelaxed [AddLeftMono R] [AddRightMono R] :
    (ofCompileTopDown dp W relax hstep terminalState).toSingleTargetMDD.IsRelaxed
      dp.feasibleSet (OrderDual.toDual ∘ dp.objectiveFn) :=
  (ofCompileTopDown dp W relax hstep terminalState).toSingleTargetMDD_isRelaxed

/-- Width bound for `(ofCompileTopDown ...).toSingleTargetMDD`. -/
theorem ofCompileTopDown_toSingleTargetMDD_width_le (hW : 1 ≤ W)
    (hcard : ∀ L, (relax L).card ≤ W) :
    (ofCompileTopDown dp W relax hstep terminalState).toSingleTargetMDD.width ≤ W := by
  refine toSingleTargetMDD_width_le _ fun i ↦ ?_; dsimp only [ofCompileTopDown]
  by_cases hlt : i.1 < n
  · rw [dite_eq_left hlt]
    exact dp.compileTopDownStates_card_le W hW relax hcard i.1 (Nat.le_of_lt hlt)
  · rw [dite_eq_right hlt, Finset.card_singleton]; exact hW

/-- Soundness, width bound, and single-target arc uniqueness for
`(ofCompileTopDown ...).toSingleTargetMDD` driven by a valid merge operator `merge`. -/
theorem ofCompileTopDown_toSingleTargetMDD_isRelaxed_and_width_le_of_merge
    [AddLeftMono R] [AddRightMono R] (hW : 1 ≤ W) (merge : State → State → State)
    (hmerge : dp.ValidMergeOperator merge)
    (hrelax : ∀ (L : Finset State), W < L.card → ∀ s ∈ L,
      s ∈ relax L ∨ ∃ (u : State) (rest : List State),
        (∀ t ∈ u :: rest, t ∈ L) ∧ s ∈ u :: rest ∧ rest.foldl merge u ∈ relax L)
    (hcard : ∀ L, (relax L).card ≤ W) :
    let hstep := step_valid_of_validMergeOperator dp W relax merge hmerge hrelax
    (ofCompileTopDown dp W relax hstep terminalState).toSingleTargetMDD.IsRelaxed
        dp.feasibleSet (OrderDual.toDual ∘ dp.objectiveFn) ∧
      (ofCompileTopDown dp W relax hstep terminalState).toSingleTargetMDD.width ≤ W :=
  ⟨ofCompileTopDown_toSingleTargetMDD_isRelaxed dp W relax _ terminalState,
    ofCompileTopDown_toSingleTargetMDD_width_le dp W relax _ terminalState hW hcard⟩
end CompileTopDownVRL
end ValidRelaxedLayers

namespace DPFormulation
section ExactAndRestricted
variable {n : ℕ} {State R : Type*} [DecidableEq State]

section ExactMDD
variable [AddCommMonoid R] [Preorder R] (dp : DPFormulation n State R)

/-- Unrelaxed top-down `ValidRelaxedLayers` compilation. -/
@[expose] noncomputable def exactLayers : ValidRelaxedLayers dp :=
  ValidRelaxedLayers.ofCompileTopDown dp 0 id
    (fun k _ s hs ↦ ⟨s, by split_ifs <;> exact hs, StepDominatesAt.refl dp (k.1 + 1) s⟩)
    dp.initState

lemma exactLayers_layers_eq (m : Fin (n + 1)) :
    dp.exactLayers.layers m =
      if hlt : m.1 < n then dp.compileTopDownStates 0 id m.1 (Nat.le_of_lt hlt)
      else {dp.initState} := by
  dsimp only [exactLayers, ValidRelaxedLayers.ofCompileTopDown]
  split_ifs <;> rfl

/-- Exact MDD compiled from `dp.exactLayers` using `idxOf` node IDs. -/
@[expose] noncomputable def exactMDD : MDD n Bool Rᵒᵈ :=
  @ValidRelaxedLayers.toMDDWith n State R _ _ _ dp (Classical.typeDecidableEq R) dp.exactLayers
    (fun i s ↦ ((dp.exactLayers).layers i).toList.idxOf s)
    (fun k t s' ↦ if k.1 + 1 < n then decide (t = s') else true)

/-- `dp.exactMDD` is an exact MDD for `dp`. -/
theorem exactMDD_isExact [AddLeftMono R] [AddRightMono R] :
    dp.exactMDD.IsExact dp.feasibleSet (OrderDual.toDual ∘ dp.objectiveFn) := by
  refine @ValidRelaxedLayers.isExact_of_eq n State R _ _ _ dp _ _
    (Classical.typeDecidableEq R) dp.exactLayers _ _ (buildMDD_idxOf_injOn _) ?_ ?_ ?_
  · intro k t s' h; by_cases hlt : k.1 + 1 < n
    · rw [ite_eq_left hlt, decide_eq_true_eq] at h; subst h; exact StepDominatesAt.refl dp _ _
    · rw [show k.1 + 1 = n by have := k.isLt; omega]; exact stepDominatesAt_last dp _ _
  · intro k s hs d hd; by_cases hlt : k.1 + 1 < n
    · refine ⟨dp.transition k s d, ?_, by rw [ite_eq_left hlt, decide_eq_true_eq]⟩
      have hmem : dp.transition k s d ∈ dp.rawNextStates k ((dp.exactLayers).layers k.castSucc) :=
        RecursiveFormulation.mem_rawNextStates_iff.mpr ⟨s, hs, d, hd, rfl⟩
      dsimp only [exactLayers, ValidRelaxedLayers.ofCompileTopDown]
      rw [dite_eq_left (by simp only [Fin.val_succ]; exact hlt)]
      change dp.transition k s d ∈ dp.compileTopDownStates 0 id (k.1 + 1) (Nat.le_of_lt hlt)
      rw [compileTopDownStates_succ, buildLayerStates_unfold]
      split_ifs <;> simpa [exactLayers, ValidRelaxedLayers.ofCompileTopDown, k.isLt] using hmem
    · have hsucc : k.succ = Fin.last n :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; have := k.isLt; omega)
      exact ⟨dp.exactLayers.terminalState,
        by rw [hsucc, (dp.exactLayers).terminal_eq]; exact Finset.mem_singleton_self _,
        by rw [ite_eq_right hlt]⟩
  · intro k hlt _ _ _ _ _ _ h; rw [ite_eq_left hlt, decide_eq_true_eq] at h; exact h.symm

/-- Width bound for `dp.exactMDD` when unrelaxed layers never exceed width `W`. -/
theorem exactMDD_width_le {W : ℕ} (hW : 1 ≤ W)
    (hbound : ∀ (m : ℕ) (hm : m < n),
      (dp.rawNextStates ⟨m, hm⟩ (dp.compileTopDownStates W id m (Nat.le_of_lt hm))).card ≤ W) :
    dp.exactMDD.width ≤ W := by
  have hcomp : ∀ (m : ℕ) (hm : m ≤ n),
      dp.compileTopDownStates 0 id m hm = dp.compileTopDownStates W id m hm := by
    intro m hm; induction m with
    | zero => rfl
    | succ m ih =>
        simp only [compileTopDownStates_succ, buildLayerStates_unfold, ih (Nat.le_of_succ_le hm)]
        split_ifs <;> rfl
  refine @ValidRelaxedLayers.toMDDWith_width_le n State R _ _ _ dp
    (Classical.typeDecidableEq R) dp.exactLayers _ _ W fun i ↦ ?_
  dsimp only [exactLayers, ValidRelaxedLayers.ofCompileTopDown]
  by_cases hlt : i.1 < n
  · rw [dite_eq_left hlt, hcomp i.1 (Nat.le_of_lt hlt)]
    exact width_le_of_layer_card dp hW (dp.compileTopDownStates W id) rfl
      (fun m hm ↦ by
        rw [compileTopDownStates_succ, buildLayerStates_unfold]
        split_ifs <;> exact hbound m hm)
      ⟨i.1, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩
  · rw [dite_eq_right hlt, Finset.card_singleton]; exact hW
end ExactMDD

section RestrictMDD
/-- Top-down restricted layer-state compilation with per-layer node removal `restrict`. -/
@[expose] def restrictLayers (dp : DPFormulation n State R) (W : ℕ)
    (restrict : Fin n → Finset State → Finset State) : (m : ℕ) → m ≤ n → Finset State
  | 0, _ => {dp.initState}
  | m + 1, hm =>
      if m + 1 < n then
        let next := dp.rawNextStates ⟨m, hm⟩ (restrictLayers dp W restrict m (Nat.le_of_succ_le hm))
        if W < next.card then restrict ⟨m, hm⟩ next else next
      else {dp.initState}

private lemma restrictLayers_last (dp : DPFormulation n State R) (W : ℕ)
    (restrict : Fin n → Finset State → Finset State) :
    dp.restrictLayers W restrict n le_rfl = {dp.initState} := by
  cases n with
  | zero => rfl
  | succ m =>
      change (if m + 1 < m + 1 then _ else {dp.initState}) = _
      rw [ite_eq_right (lt_irrefl _)]

/-- Restricted MDD compiled via `BuildLayer` with node removal `restrict`. -/
@[expose] noncomputable def restrictMDD (dp : DPFormulation n State R) (W : ℕ)
    (restrict : Fin n → Finset State → Finset State) : MDD n Bool Rᵒᵈ :=
  let layers : Fin (n + 1) → Finset State :=
    fun i ↦ dp.restrictLayers W restrict i.1 (Nat.le_of_lt_succ i.isLt)
  @DPFormulation.buildMDD n State R dp (Classical.typeDecidableEq R) layers dp.initState
    (fun i s ↦ (layers i).toList.idxOf s)
    (fun k s d s' ↦ if k.1 + 1 < n then decide (dp.transition k s d = s') else true)

/-- Every `dp.restrictMDD W restrict` is a full-span MDD. -/
theorem restrictMDD_isFull (dp : DPFormulation n State R) (W : ℕ)
    (restrict : Fin n → Finset State → Finset State) : (dp.restrictMDD W restrict).IsFull :=
  @buildMDD_isFull n State R (Classical.typeDecidableEq R) dp _ dp.initState _ _ rfl
    (dp.restrictLayers_last W restrict)

/-- Width bound for `dp.restrictMDD W restrict` when `1 ≤ W` and `restrict` caps size at `W`. -/
theorem restrictMDD_width_le (dp : DPFormulation n State R) {W : ℕ} (hW : 1 ≤ W)
    (restrict : Fin n → Finset State → Finset State)
    (hcard : ∀ (k : Fin n) (L : Finset State), (restrict k L).card ≤ W) :
    (dp.restrictMDD W restrict).width ≤ W :=
  @buildMDD_width_le n State R (Classical.typeDecidableEq R) dp _ dp.initState _ _ W
    (width_le_of_layer_card dp hW (dp.restrictLayers W restrict) rfl fun m hm ↦ by
      dsimp only [restrictLayers]; split_ifs
      exacts [hcard ⟨m, hm⟩ _, Nat.not_lt.mp ‹_›, by rw [Finset.card_singleton]; exact hW])

/-- Soundness of `dp.restrictMDD W restrict` as a restricted MDD for `dp`. -/
theorem restrictMDD_isRestricted [AddCommMonoid R] [Preorder R] (dp : DPFormulation n State R)
    (W : ℕ) (restrict : Fin n → Finset State → Finset State) :
    (dp.restrictMDD W restrict).IsRestricted dp.feasibleSet
      (OrderDual.toDual ∘ dp.objectiveFn) :=
  let hFull := dp.restrictMDD_isFull W restrict
  ⟨hFull, fun _ p ↦
    let hExact := @buildMDD_path_exact n State R (Classical.typeDecidableEq R) dp _ dp.initState
      _ _ _ rfl (dp.restrictLayers_last W restrict) (buildMDD_idxOf_injOn _)
      (fun k hlt _ _ _ _ _ _ h ↦ by rw [ite_eq_left hlt, decide_eq_true_eq] at h; exact h.symm) p
    ⟨hExact.1, hExact.2.symm.le⟩⟩

/-- Exactness of `dp.restrictMDD W restrict` when every intermediate unrelaxed layer has width at
most `W`. -/
theorem restrictMDD_isExact_of_card_le [AddCommMonoid R]
    (dp : DPFormulation n State R) (W : ℕ)
    (restrict : Fin n → Finset State → Finset State)
    (hbound : ∀ (m : ℕ) (hm : m + 1 < n),
      (dp.rawNextStates ⟨m, Nat.lt_of_succ_lt hm⟩
        (dp.compileTopDownStates W id m (Nat.le_of_lt (Nat.lt_of_succ_lt hm)))).card ≤ W) :
    (dp.restrictMDD W restrict).IsExact dp.feasibleSet (OrderDual.toDual ∘ dp.objectiveFn) := by
  let layers : Fin (n + 1) → Finset State :=
    fun i ↦ dp.restrictLayers W restrict i.1 (Nat.le_of_lt_succ i.isLt)
  let nodeId : Fin (n + 1) → State → ℕ := fun i s ↦ (layers i).toList.idxOf s
  let arcCond : Fin n → State → Bool → State → Bool :=
    fun k s d s' ↦ if k.1 + 1 < n then decide (dp.transition k s d = s') else true
  let M : MDD n Bool Rᵒᵈ := dp.restrictMDD W restrict
  have hM_def : M = @DPFormulation.buildMDD n State R dp (Classical.typeDecidableEq R)
      layers dp.initState nodeId arcCond := rfl
  have hFull : M.IsFull := dp.restrictMDD_isFull W restrict
  have hExactPath := @buildMDD_path_exact n State R (Classical.typeDecidableEq R) dp layers
    dp.initState _ nodeId arcCond rfl (dp.restrictLayers_last W restrict)
    (buildMDD_idxOf_injOn _) fun k hlt _ _ _ _ _ _ h ↦ by
      dsimp only [arcCond] at h; rw [ite_eq_left hlt, decide_eq_true_eq] at h; exact h.symm
  have hlayers_eq : ∀ (m : ℕ) (hm : m ≤ n), m < n →
      dp.restrictLayers W restrict m hm = dp.compileTopDownStates W id m hm := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
        intro hm hlt
        dsimp only [restrictLayers]
        rw [ite_eq_left hlt, ih (Nat.le_of_succ_le hm) (Nat.lt_of_succ_lt hlt)]
        rw [compileTopDownStates_succ, buildLayerStates_unfold]
        have hnot : ¬ W < (dp.rawNextStates ⟨m, hm⟩
            (dp.compileTopDownStates W id m (Nat.le_of_succ_le hm))).card :=
          Nat.not_lt.mpr (hbound m hlt)
        simp only [ite_eq_right (fun h ↦ False.elim (hnot h))]
  refine ⟨hFull, fun _ ↦ ⟨hExactPath, fun x hx ↦ ?_⟩⟩
  have hx' := (dp.isFeasibleBits_iff_forall x).mp ((dp.mem_feasibleSet_iff_isFeasibleBits x).mp hx)
  have hbuild : ∀ (k : ℕ) (hk : k ≤ n),
      ∃ (u : M.Vertex) (q : Quiver.Path M.rootNode u) (s : State),
        u.1 = (⟨k, Nat.lt_succ_of_le hk⟩, nodeId ⟨k, Nat.lt_succ_of_le hk⟩ s) ∧
        s ∈ layers ⟨k, Nat.lt_succ_of_le hk⟩ ∧
        M.pathLabels q = List.ofFn (fun i : Fin k ↦ x ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ∧
        (∀ hkLt : k < n,
          s = (dp.runPrefix k hk (fun i : Fin k ↦ x ⟨i.1, lt_of_lt_of_le i.2 hk⟩)).1) ∧
        OrderDual.ofDual (q.addWeight M.arcWeight) =
          (dp.runPrefix k hk (fun i : Fin k ↦ x ⟨i.1, lt_of_lt_of_le i.2 hk⟩)).2.1 := by
    intro k; induction k with
    | zero =>
        intro _
        refine ⟨M.rootNode, Quiver.Path.nil, dp.initState, rfl, Finset.mem_singleton_self _,
          by simp, fun _ ↦ rfl, by simp [Quiver.Path.addWeight_nil]⟩
    | succ k ih =>
        intro hk
        obtain ⟨u, q, s, hu_val, hs_mem, hlabels, hs_pref, hwt_k⟩ := ih (Nat.le_of_succ_le hk)
        let idx : Fin n := ⟨k, hk⟩
        have hs_eq : s = (dp.runPrefix k (Nat.le_of_succ_le hk)
            (fun i ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩)).1 := hs_pref hk
        have hact_s : x idx ∈ dp.feasibleActions idx s := by
          rw [hs_eq, DPFormulation.runPrefix_state_eq_stateAt]; exact hx' idx
        let s' : State := if k + 1 < n then dp.transition idx s (x idx) else dp.initState
        have hs'_mem : s' ∈ layers idx.succ := by
          by_cases hlt : k + 1 < n
          · have hs'_eq : s' = dp.transition idx s (x idx) := ite_eq_left hlt
            rw [hs'_eq]
            change dp.transition idx s (x idx) ∈
              dp.restrictLayers W restrict (k + 1) (Nat.le_of_lt hlt)
            rw [hlayers_eq (k + 1) (Nat.le_of_lt hlt) hlt, compileTopDownStates_succ,
              buildLayerStates_unfold]
            have hnot : ¬ W < (dp.rawNextStates idx
                (dp.compileTopDownStates W id k (Nat.le_of_succ_le hk))).card :=
              Nat.not_lt.mpr (hbound k hlt)
            rw [ite_eq_right (fun h ↦ False.elim (hnot h)),
              ← hlayers_eq k (Nat.le_of_succ_le hk) hk]
            exact RecursiveFormulation.mem_rawNextStates_iff.mpr ⟨s, hs_mem, x idx, hact_s, rfl⟩
          · have hs'_eq : s' = dp.initState := ite_eq_right hlt
            have hsucc_eq : idx.succ = Fin.last n :=
              Fin.ext (by simp only [Fin.val_succ, Fin.val_last, idx]; omega)
            rw [hs'_eq, hsucc_eq]
            change dp.initState ∈ dp.restrictLayers W restrict n le_rfl
            rw [dp.restrictLayers_last W restrict]
            exact Finset.mem_singleton_self _
        have harc_cond : arcCond idx s (x idx) s' = true := by
          dsimp only [arcCond]
          by_cases hlt : k + 1 < n
          · rw [ite_eq_left hlt, decide_eq_true_eq]
            exact (ite_eq_left hlt).symm
          · exact ite_eq_right hlt
        let a : MDArc Bool Rᵒᵈ := ⟨nodeId idx.castSucc s, nodeId idx.succ s', x idx,
          OrderDual.toDual (dp.reward idx s (x idx))⟩
        have ha_mem : a ∈ M.arcs idx := by
          rw [hM_def]
          rw [@DPFormulation.mem_buildMDD_arcs_iff n State R _ (Classical.typeDecidableEq R)]
          exact ⟨s, hs_mem, x idx, hact_s, s', hs'_mem, harc_cond, rfl⟩
        let v : M.Vertex := ⟨(idx.succ, nodeId idx.succ s'), M.arc_dst_mem_vertexFinset ha_mem⟩
        have hcast_pref :
            dp.runPrefix k (Nat.le_of_succ_le hk)
              (fun i : Fin k ↦ x ⟨i.castSucc.1, lt_of_lt_of_le i.castSucc.2 hk⟩) =
            dp.runPrefix k (Nat.le_of_succ_le hk)
              (fun i : Fin k ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) := rfl
        refine ⟨v, q.cons (MDD.Arrow.mk' idx a ha_mem hu_val.symm rfl), s', rfl, hs'_mem, ?_,
          fun hlt ↦ ?_, ?_⟩
        · rw [M.pathLabels_cons, hlabels, List.ofFn_succ', M.arrowLabel_mk']
          refine List.ext_getElem (by simp) fun j hj1 _ ↦ ?_
          simp only [List.length_append, List.length_ofFn, List.length_singleton] at hj1
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj1) with hlt | heq
          · simp [List.getElem_append_left, List.concat_eq_append, hlt]
          · subst heq; simp [List.concat_eq_append, a, idx]
        · rw [DPFormulation.runPrefix_succ]; dsimp only
          rw [hcast_pref, ← hs_eq]; exact ite_eq_left hlt
        · rw [DPFormulation.runPrefix_succ, Quiver.Path.addWeight_cons, M.arcWeight_mk']
          dsimp only; rw [hcast_pref, ← hs_eq, ← hwt_k]; rfl
  obtain ⟨u, q, s, hu_val, hs_mem, hlabels, _, _⟩ := hbuild n le_rfl
  obtain rfl : s = dp.initState := by
    have h := hs_mem; change s ∈ layers (Fin.last n) at h
    have hlast : layers (Fin.last n) = {dp.initState} := dp.restrictLayers_last W restrict
    rwa [hlast, Finset.mem_singleton] at h
  obtain rfl : u = M.termNode := Subtype.ext hu_val
  have hp_eq : M.pathAssign hFull q = x :=
    List.ofFn_injective (by rw [M.ofFn_pathAssign hFull q, hlabels])
  exact ⟨q, hp_eq, hp_eq ▸ (hExactPath q).2⟩
end RestrictMDD
end ExactAndRestricted
end DPFormulation
end Papers.arxiv_2512_15198
