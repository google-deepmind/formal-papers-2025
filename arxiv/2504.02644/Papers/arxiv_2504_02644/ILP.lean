module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirko Stappert, Bernhard Lutz, Janis Brammer, and Dirk Neumann, "Solving the Paint Shop Problem
with Flexible Management of Multi-Lane Buffers Using Reinforcement Learning and Action Masking",
arXiv:2504.02644 (v2), https://arxiv.org/abs/2504.02644v2 (DOI: 10.1016/j.ejor.2025.12.017).
Original paper copyright (c) 2026 Mirko Stappert, Bernhard Lutz, Janis Brammer, and Dirk Neumann,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2504_02644.Dynamics

import Mathlib.Tactic.Linarith

/-!
# Paint Shop Integer Linear Program and Schedule Equivalence

Formalization of the integer linear programming (ILP) formulation for the paint shop problem with
flexible storage and retrieval and its exact equivalence to complete valid multi-lane buffer
episodes from Section 3.1 of Stappert, Lutz, Brammer, and Neumann (`arXiv:2504.02644v2`).

## Main declarations

- **ILP feasibility**: `IsFeasibleILP`, `isFeasibleILP_def`
  (in `namespace Papers.arxiv_2504_02644`).
- **Schedule--ILP translations and equivalence**: `isCompleteEpisode_of_length_eq_two_mul`,
  `actionsAt`, `scheduleOfILP`, `ilpOfSchedule`, `scheduleOfILP_ilpOfSchedule`,
  `isFeasibleILP_ilpOfSchedule`, `isCompleteEpisode_scheduleOfILP`,
  `exists_isFeasibleILP_ilpColorChanges_le_iff`, `isEpisodeOptimal_scheduleOfILP_of_minimal`,
  `exists_isFeasibleILP_of_pos`.

## Source correspondence

Corresponds to `ps_ejor_arxiv_2.tex` (`arXiv:2504.02644v2`):
- Section 3.1 (`tbl:optim_problem`, Equations (1)--(20) ILP objective and constraints).

## Formalization Notes

- Equation (13) (`eqn: Buffer_Update_x_rightmost2`) writes `B_{t+1,i,W} = B_{t+1,i,W}` instead of
  preserving `B_{t,i,W}`; Equation (14) (`eqn: Buffer_Update_x_4`) tests
  `B_{t,i,j} ≠ 0 ∧ B_{t,i,j+1} = 0` rather than `B_{t,i,j} ≠ 0 ∨ B_{t,i,j+1} = 0`; Equations
  (18)--(19) (`eqn: currentcolor_update0`, `eqn: currentcolor_update1`) truncate `t` to `2..N`;
  and Equation (20) (`eqn: Definition_colorchange`) omits `p_t ≠ 0`. `IsFeasibleILP` incorporates
  these repairs; counterexamples to the unguarded literal system are proved in
  `Papers.arxiv_2504_02644.Linearization`.
-/

@[expose] public section

namespace Papers.arxiv_2504_02644

/-! ### ILP feasibility -/

/-- Feasibility predicate for the flexible paint shop integer linear program: bounded state
variables `0 ≤ B, e, p ≤ C`, binary `x, y, z`, one-hot step-operation sums, initial conditions at
step `0`, upstream left-shifts and empty-upstream storage guards, untouched-lane preservation,
rightmost-empty-slot storage updates with non-inserted slot preservation, right-shift retrieval
updates, lane-capacity and lane-nonemptiness validity guards, current-color updates across all
`2 * N` steps, and guarded color-change inequalities
`p t.castSucc ≠ 0 → |p t.succ - p t.castSucc| ≤ C * z t`. -/
def IsFeasibleILP {C L W N : ℕ} (c : Fin N → Fin C) (sol : PaintShopILP C L W N) : Prop :=
  (∀ t i j, 0 ≤ sol.B t i j ∧ sol.B t i j ≤ (C : ℤ)) ∧
  (∀ t n, 0 ≤ sol.e t n ∧ sol.e t n ≤ (C : ℤ)) ∧ (∀ t, 0 ≤ sol.p t ∧ sol.p t ≤ (C : ℤ)) ∧
  (∀ t i, sol.x t i = 0 ∨ sol.x t i = 1) ∧ (∀ t i, sol.y t i = 0 ∨ sol.y t i = 1) ∧
  (∀ t, sol.z t = 0 ∨ sol.z t = 1) ∧
  (∀ t : Fin (2 * N), ∑ i : Fin L, (sol.x t i + sol.y t i) = 1) ∧
  (∀ n : Fin N, sol.e 0 n = ((c n).succ.val : ℤ)) ∧
  (∀ i : Fin L, ∀ j : Fin W, sol.B 0 i j = 0) ∧ sol.p 0 = 0 ∧
  (∀ t : Fin (2 * N), (∑ i : Fin L, sol.x t i) = 1 →
    (∀ n : Fin N, ∀ hn : n.val + 1 < N, sol.e t.succ n = sol.e t.castSucc ⟨n.val + 1, hn⟩) ∧
    (∀ hN : 0 < N, sol.e t.succ ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = 0)) ∧
  (∀ t : Fin (2 * N), (∑ i : Fin L, sol.x t i) = 0 →
    ∀ n : Fin N, sol.e t.succ n = sol.e t.castSucc n) ∧
  (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ hN : 0 < N, sol.e t.castSucc ⟨0, hN⟩ = 0 → sol.x t i = 0) ∧
  (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ j : Fin W,
    sol.x t i + sol.y t i = 0 → sol.B t.succ i j = sol.B t.castSucc i j) ∧
  (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ hW : 0 < W, ∀ hN : 0 < N, sol.x t i = 1 →
    sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ = 0 →
    sol.B t.succ i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ = sol.e t.castSucc ⟨0, hN⟩) ∧
  (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ j : Fin W, ∀ hj : j.val + 1 < W, ∀ hN : 0 < N,
    sol.x t i = 1 → sol.B t.castSucc i j = 0 → sol.B t.castSucc i ⟨j.val + 1, hj⟩ ≠ 0 →
    sol.B t.succ i j = sol.e t.castSucc ⟨0, hN⟩) ∧
  (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ hW : 0 < W, sol.x t i = 1 →
    sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ ≠ 0 →
    sol.B t.succ i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ =
      sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩) ∧
  (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ j : Fin W, ∀ hj : j.val + 1 < W, sol.x t i = 1 →
    (sol.B t.castSucc i j ≠ 0 ∨ sol.B t.castSucc i ⟨j.val + 1, hj⟩ = 0) →
    sol.B t.succ i j = sol.B t.castSucc i j) ∧
  (∀ t : Fin (2 * N), ∀ i : Fin L, sol.y t i = 1 →
    (∀ hW : 0 < W, sol.B t.succ i ⟨0, hW⟩ = 0) ∧
    (∀ j : Fin W, ∀ hj : j.val + 1 < W, sol.B t.succ i ⟨j.val + 1, hj⟩ = sol.B t.castSucc i j)) ∧
  (∀ t : Fin (2 * N), ∀ i : Fin L, sol.x t i = 1 →
    ∃ hW : 0 < W, sol.B t.castSucc i ⟨0, hW⟩ = 0) ∧
  (∀ t : Fin (2 * N), ∀ i : Fin L, sol.y t i = 1 →
    ∃ hW : 0 < W, sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ ≠ 0) ∧
  (∀ t : Fin (2 * N), (∑ i : Fin L, sol.y t i) = 0 → sol.p t.succ = sol.p t.castSucc) ∧
  (∀ t : Fin (2 * N), ∀ i : Fin L, sol.y t i = 1 → ∀ hW : 0 < W,
    sol.p t.succ = sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩) ∧
  (∀ t : Fin (2 * N), sol.p t.castSucc ≠ 0 →
    |sol.p t.succ - sol.p t.castSucc| ≤ (C : ℤ) * sol.z t)

lemma isFeasibleILP_def {C L W N : ℕ} (c : Fin N → Fin C) (sol : PaintShopILP C L W N) :
    IsFeasibleILP c sol =
      ((∀ t i j, 0 ≤ sol.B t i j ∧ sol.B t i j ≤ (C : ℤ)) ∧
       (∀ t n, 0 ≤ sol.e t n ∧ sol.e t n ≤ (C : ℤ)) ∧ (∀ t, 0 ≤ sol.p t ∧ sol.p t ≤ (C : ℤ)) ∧
       (∀ t i, sol.x t i = 0 ∨ sol.x t i = 1) ∧ (∀ t i, sol.y t i = 0 ∨ sol.y t i = 1) ∧
       (∀ t, sol.z t = 0 ∨ sol.z t = 1) ∧
       (∀ t : Fin (2 * N), ∑ i : Fin L, (sol.x t i + sol.y t i) = 1) ∧
       (∀ n : Fin N, sol.e 0 n = ((c n).succ.val : ℤ)) ∧
       (∀ i : Fin L, ∀ j : Fin W, sol.B 0 i j = 0) ∧ sol.p 0 = 0 ∧
       (∀ t : Fin (2 * N), (∑ i : Fin L, sol.x t i) = 1 →
         (∀ n : Fin N, ∀ hn : n.val + 1 < N,
           sol.e t.succ n = sol.e t.castSucc ⟨n.val + 1, hn⟩) ∧
         (∀ hN : 0 < N, sol.e t.succ ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = 0)) ∧
       (∀ t : Fin (2 * N), (∑ i : Fin L, sol.x t i) = 0 →
         ∀ n : Fin N, sol.e t.succ n = sol.e t.castSucc n) ∧
       (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ hN : 0 < N,
         sol.e t.castSucc ⟨0, hN⟩ = 0 → sol.x t i = 0) ∧
       (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ j : Fin W,
         sol.x t i + sol.y t i = 0 → sol.B t.succ i j = sol.B t.castSucc i j) ∧
       (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ hW : 0 < W, ∀ hN : 0 < N, sol.x t i = 1 →
         sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ = 0 →
         sol.B t.succ i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ = sol.e t.castSucc ⟨0, hN⟩) ∧
       (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ j : Fin W, ∀ hj : j.val + 1 < W, ∀ hN : 0 < N,
         sol.x t i = 1 → sol.B t.castSucc i j = 0 → sol.B t.castSucc i ⟨j.val + 1, hj⟩ ≠ 0 →
         sol.B t.succ i j = sol.e t.castSucc ⟨0, hN⟩) ∧
       (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ hW : 0 < W, sol.x t i = 1 →
         sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ ≠ 0 →
         sol.B t.succ i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ =
           sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩) ∧
       (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ j : Fin W, ∀ hj : j.val + 1 < W, sol.x t i = 1 →
         (sol.B t.castSucc i j ≠ 0 ∨ sol.B t.castSucc i ⟨j.val + 1, hj⟩ = 0) →
         sol.B t.succ i j = sol.B t.castSucc i j) ∧
       (∀ t : Fin (2 * N), ∀ i : Fin L, sol.y t i = 1 →
         (∀ hW : 0 < W, sol.B t.succ i ⟨0, hW⟩ = 0) ∧
         (∀ j : Fin W, ∀ hj : j.val + 1 < W,
           sol.B t.succ i ⟨j.val + 1, hj⟩ = sol.B t.castSucc i j)) ∧
       (∀ t : Fin (2 * N), ∀ i : Fin L, sol.x t i = 1 →
         ∃ hW : 0 < W, sol.B t.castSucc i ⟨0, hW⟩ = 0) ∧
       (∀ t : Fin (2 * N), ∀ i : Fin L, sol.y t i = 1 →
         ∃ hW : 0 < W, sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ ≠ 0) ∧
       (∀ t : Fin (2 * N), (∑ i : Fin L, sol.y t i) = 0 → sol.p t.succ = sol.p t.castSucc) ∧
       (∀ t : Fin (2 * N), ∀ i : Fin L, sol.y t i = 1 → ∀ hW : 0 < W,
         sol.p t.succ = sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩) ∧
       (∀ t : Fin (2 * N), sol.p t.castSucc ≠ 0 →
         |sol.p t.succ - sol.p t.castSucc| ≤ (C : ℤ) * sol.z t)) := rfl

/-! ### Complete episodes of length `2 * N` -/

private lemma retrieveCount_eq_length_downstreamSeq_aux {C L W N : ℕ}
    {s : PaintShopState C L W N} {acts : List (Action L)} (hv : IsValidSchedule s acts) :
    retrieveCount acts = (downstreamSeq s acts).length := by
  induction acts generalizing s with
  | nil => simp
  | cons a as ih =>
    rw [isValidSchedule_cons] at hv
    cases a with
    | retrieve i =>
      have hi : isValidRetrieve s i := hv.1
      simp only [retrieveCount_cons_retrieve, downstreamSeq_cons_retrieve, hi, ↓reduceIte,
        List.length_cons]
      exact congrArg (· + 1) (ih hv.2)
    | store i =>
      have hi : isValidStore s i := hv.1
      simp only [retrieveCount_cons_store, downstreamSeq_cons_store, hi, ↓reduceIte]
      exact ih hv.2

private lemma length_upstreamList_run_add_storeCount_aux {C L W N : ℕ}
    {s : PaintShopState C L W N} (hs : IsWellFormed s) {acts : List (Action L)}
    (hv : IsValidSchedule s acts) :
    (upstreamList (run s acts).upstream).length + storeCount acts =
      (upstreamList s.upstream).length := by
  induction acts generalizing s with
  | nil => simp
  | cons a as ih =>
    rw [isValidSchedule_cons] at hv
    cases a with
    | retrieve i =>
      have hi : isValidRetrieve s i := hv.1
      have hst : (step s (.retrieve i)).upstream = s.upstream := by rw [step_retrieve_valid hi]
      have ih' := ih (isWellFormed_step hs (.retrieve i)) hv.2
      rw [hst] at ih'; rw [run_cons, storeCount_cons_retrieve]; exact ih'
    | store i =>
      have hi : isValidStore s i := hv.1
      have hup : upstreamList s.upstream =
          headUpstream s.upstream :: upstreamList (shiftUpstream s.upstream) := by
        rw [upstreamList_shiftUpstream hs.2, ← headD_upstreamList_of_isLeftAligned hs.2]
        have hne : upstreamList s.upstream ≠ [] := by
          rw [ne_eq, upstreamList_eq_nil_iff_headUpstream hs.2]; exact hi.2.2
        cases hL : upstreamList s.upstream with
        | nil => exact absurd hL hne
        | cons hd tl => simp
      have hst : (step s (.store i)).upstream = shiftUpstream s.upstream := by
        rw [step_store_valid hi]
      have ih' := ih (isWellFormed_step hs (.store i)) hv.2
      rw [hst] at ih'; rw [run_cons, hup, List.length_cons, storeCount_cons_store]; omega

/-- Any valid schedule of length `2 * N` starting from `initState C L W N c` is a complete
episode. -/
theorem isCompleteEpisode_of_length_eq_two_mul {C L W N : ℕ} (c : Fin N → Fin C)
    {acts : List (Action L)} (hv : IsValidSchedule (initState C L W N c) acts)
    (hlen : acts.length = 2 * N) :
    IsCompleteEpisode (initState C L W N c) acts := by
  have hs := isWellFormed_initState C L W N c
  have hup_init : (upstreamList (initState C L W N c).upstream).length = N := by
    have hrem := remainingCars_initState C L W N c
    rw [remainingCars_def] at hrem
    have hbuf : ∀ i : Fin L, (fifoList ((initState C L W N c).buffer i)).length = 0 := fun i ↦ by
      have hnil : fifoList ((initState C L W N c).buffer i) = [] :=
        (fifoList_eq_nil_iff _).mpr fun _ ↦ rfl
      simp [hnil]
    simpa [hbuf] using hrem
  have hup := length_upstreamList_run_add_storeCount_aux hs hv
  rw [hup_init] at hup
  have hret := retrieveCount_eq_length_downstreamSeq_aux hv
  have hlen_rem := length_downstreamSeq_add_remainingCars hs acts
  rw [remainingCars_initState] at hlen_rem
  have hsum := storeCount_add_retrieveCount acts
  rw [hlen] at hsum
  exact (isCompleteEpisode_def _ _).mpr ⟨hv, by omega⟩

/-! ### Equivalence between complete episodes and feasible ILP solutions -/

/-- List of actions indicated at step `t` of an ILP assignment (`[a]` when one-hot feasible). -/
def actionsAt {C L W N : ℕ} (sol : PaintShopILP C L W N) (t : Fin (2 * N)) : List (Action L) :=
  ((List.finRange L).filterMap fun i ↦ if sol.x t i = 1 then some (Action.store i) else none) ++
  ((List.finRange L).filterMap fun i ↦ if sol.y t i = 1 then some (Action.retrieve i) else none)

lemma actionsAt_def {C L W N : ℕ} (sol : PaintShopILP C L W N) (t : Fin (2 * N)) :
    actionsAt sol t =
      ((List.finRange L).filterMap fun i ↦
        if sol.x t i = 1 then some (Action.store i) else none) ++
      ((List.finRange L).filterMap fun i ↦
        if sol.y t i = 1 then some (Action.retrieve i) else none) :=
  rfl

/-- Decode an ILP assignment into a schedule of paint shop actions. -/
def scheduleOfILP {C L W N : ℕ} (sol : PaintShopILP C L W N) : List (Action L) :=
  (List.finRange (2 * N)).flatMap (actionsAt sol)

lemma scheduleOfILP_def {C L W N : ℕ} (sol : PaintShopILP C L W N) :
    scheduleOfILP sol = (List.finRange (2 * N)).flatMap (actionsAt sol) := rfl

/-- Encode a schedule `acts` starting from `initState C L W N c` as a `PaintShopILP C L W N`. -/
def ilpOfSchedule (C L W N : ℕ) (c : Fin N → Fin C) (acts : List (Action L)) :
    PaintShopILP C L W N where
  x t i :=
    if h : t.val < acts.length then
      match acts[t.val] with
      | .store k => if k = i then 1 else 0
      | .retrieve _ => 0
    else 0
  y t i :=
    if h : t.val < acts.length then
      match acts[t.val] with
      | .retrieve k => if k = i then 1 else 0
      | .store _ => 0
    else 0
  B t i j := ((run (initState C L W N c) (acts.take t.val)).buffer i j).val
  e t n := ((run (initState C L W N c) (acts.take t.val)).upstream n).val
  p t := ((run (initState C L W N c) (acts.take t.val)).currentColor).val
  z t :=
    let p0 := (run (initState C L W N c) (acts.take t.val)).currentColor
    let p1 := (run (initState C L W N c) (acts.take (t.val + 1))).currentColor
    if p0 ≠ 0 ∧ p1 ≠ p0 then 1 else 0

@[simp]
lemma ilpOfSchedule_x (C L W N : ℕ) (c : Fin N → Fin C) (acts : List (Action L))
    (t : Fin (2 * N)) (i : Fin L) :
    (ilpOfSchedule C L W N c acts).x t i =
      if h : t.val < acts.length then
        match acts[t.val] with
        | .store k => if k = i then 1 else 0
        | .retrieve _ => 0
      else 0 := rfl

@[simp]
lemma ilpOfSchedule_y (C L W N : ℕ) (c : Fin N → Fin C) (acts : List (Action L))
    (t : Fin (2 * N)) (i : Fin L) :
    (ilpOfSchedule C L W N c acts).y t i =
      if h : t.val < acts.length then
        match acts[t.val] with
        | .retrieve k => if k = i then 1 else 0
        | .store _ => 0
      else 0 := rfl

@[simp]
lemma ilpOfSchedule_B (C L W N : ℕ) (c : Fin N → Fin C) (acts : List (Action L))
    (t : Fin (2 * N + 1)) (i : Fin L) (j : Fin W) :
    (ilpOfSchedule C L W N c acts).B t i j =
      ((run (initState C L W N c) (acts.take t.val)).buffer i j).val := rfl

@[simp]
lemma ilpOfSchedule_e (C L W N : ℕ) (c : Fin N → Fin C) (acts : List (Action L))
    (t : Fin (2 * N + 1)) (n : Fin N) :
    (ilpOfSchedule C L W N c acts).e t n =
      ((run (initState C L W N c) (acts.take t.val)).upstream n).val := rfl

@[simp]
lemma ilpOfSchedule_p (C L W N : ℕ) (c : Fin N → Fin C) (acts : List (Action L))
    (t : Fin (2 * N + 1)) :
    (ilpOfSchedule C L W N c acts).p t =
      ((run (initState C L W N c) (acts.take t.val)).currentColor).val := rfl

@[simp]
lemma ilpOfSchedule_z (C L W N : ℕ) (c : Fin N → Fin C) (acts : List (Action L))
    (t : Fin (2 * N)) :
    (ilpOfSchedule C L W N c acts).z t =
      if (run (initState C L W N c) (acts.take t.val)).currentColor ≠ 0 ∧
         (run (initState C L W N c) (acts.take (t.val + 1))).currentColor ≠
           (run (initState C L W N c) (acts.take t.val)).currentColor
      then 1 else 0 := rfl

private lemma filterMap_eq_nil_of_forall {α β : Type*} (f : α → Option β) (l : List α)
    (h : ∀ a ∈ l, f a = none) : l.filterMap f = [] := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

private lemma filterMap_eq_singleton_of_nodup {α β : Type*} {f : α → Option β} {l : List α}
    (hl : l.Nodup) {i : α} (hi : i ∈ l) {b : β} (hfi : f i = some b)
    (hne : ∀ j ∈ l, j ≠ i → f j = none) : l.filterMap f = [b] := by
  induction l with
  | nil => simp at hi
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hi with rfl | hmem
    · have hnil : as.filterMap f = [] :=
        filterMap_eq_nil_of_forall f as fun j hj ↦
          hne j (List.mem_cons_of_mem _ hj) fun heq ↦ hl.1 (heq ▸ hj)
      simp [hfi, hnil]
    · have ha_ne : a ≠ i := fun heq ↦ hl.1 (heq ▸ hmem)
      simp [hne a List.mem_cons_self ha_ne,
        ih hl.2 hmem fun j hj hjne ↦ hne j (List.mem_cons_of_mem _ hj) hjne]

private lemma list_flatMap_eq_map_of_singleton {α β : Type*} (l : List α)
    (f : α → List β) (g : α → β) (h : ∀ a ∈ l, f a = [g a]) :
    l.flatMap f = l.map g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

private lemma list_map_finRange_eq_self {α : Type*} {M : ℕ} (acts : List α)
    (hlen : acts.length = M) :
    (List.finRange M).map (fun t : Fin M ↦ acts[t.val]'(by omega)) = acts := by
  apply List.ext_getElem
  · simp [hlen]
  · intro k hk1 hk2
    simp

private lemma fin_eq_zero_of_int {C : ℕ} {a : Fin (C + 1)} (h : (a.val : ℤ) = 0) : a = 0 :=
  Fin.ext (by simp only [Fin.val_zero]; omega)

private lemma fin_ne_zero_of_int {C : ℕ} {a : Fin (C + 1)} (h : (a.val : ℤ) ≠ 0) : a ≠ 0 :=
  fun ha ↦ h (by simp [ha])

private lemma int_eq_zero_of_fin {C : ℕ} {a : Fin (C + 1)} (h : a = 0) : (a.val : ℤ) = 0 := by
  simp [h]

private lemma int_ne_zero_of_fin {C : ℕ} {a : Fin (C + 1)} (h : a ≠ 0) : (a.val : ℤ) ≠ 0 :=
  fun h0 ↦ h (fin_eq_zero_of_int h0)

private lemma finset_sum_nonneg {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ ∑ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have ih0 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    omega

private lemma finset_single_le_sum {α : Type*} {s : Finset α} (f : α → ℤ)
    (hf : ∀ a ∈ s, 0 ≤ f a) {a : α} (ha : a ∈ s) : f a ≤ ∑ b ∈ s, f b := by
  classical
  rw [← Finset.add_sum_erase s f ha]
  have hrest := finset_sum_nonneg (s.erase a) f fun b hb ↦ hf b (Finset.mem_of_mem_erase hb)
  omega

private lemma finset_sum_le_sum {α : Type*} (s : Finset α) (f g : α → ℤ)
    (h : ∀ a ∈ s, f a ≤ g a) : ∑ a ∈ s, f a ≤ ∑ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_le := h a (Finset.mem_insert_self a s)
    have ih_le := ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)
    omega

private lemma exists_unique_action_of_oneHot {L : ℕ} {x y : Fin L → ℤ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) (hy : ∀ i, y i = 0 ∨ y i = 1)
    (hsum : ∑ i : Fin L, (x i + y i) = 1) :
    (∃ i : Fin L, x i = 1 ∧ y i = 0 ∧ ∀ j ≠ i, x j = 0 ∧ y j = 0) ∨
    (∃ i : Fin L, y i = 1 ∧ x i = 0 ∧ ∀ j ≠ i, x j = 0 ∧ y j = 0) := by
  have hnonneg : ∀ i : Fin L, 0 ≤ x i + y i := fun i ↦ by
    rcases hx i with hxi | hxi <;> rcases hy i with hyi | hyi <;> omega
  have hnot_all0 : ¬ ∀ i : Fin L, x i + y i = 0 := by
    intro hall
    have h0 : ∑ i : Fin L, (x i + y i) = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    omega
  push Not at hnot_all0
  rcases hnot_all0 with ⟨i, hi_ne⟩
  have hi_le : x i + y i ≤ ∑ k : Fin L, (x k + y k) :=
    finset_single_le_sum (fun k ↦ x k + y k) (fun k _ ↦ hnonneg k) (Finset.mem_univ i)
  have hi1 : x i + y i = 1 := by
    rcases hx i with hxi | hxi <;> rcases hy i with hyi | hyi <;> omega
  have hj0 : ∀ j ≠ i, x j = 0 ∧ y j = 0 := by
    intro j hji
    have hsplit : (x i + y i) + ∑ k ∈ Finset.univ.erase i, (x k + y k) = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun k ↦ x k + y k) (Finset.mem_univ i)]
      exact hsum
    have hrest0 : ∑ k ∈ Finset.univ.erase i, (x k + y k) = 0 := by omega
    have hj_le : x j + y j ≤ ∑ k ∈ Finset.univ.erase i, (x k + y k) :=
      finset_single_le_sum (fun k ↦ x k + y k) (fun k _ ↦ hnonneg k)
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    have hgj : x j + y j = 0 := by
      have hjnn := hnonneg j
      omega
    rcases hx j with hxj | hxj <;> rcases hy j with hyj | hyj <;> omega
  rcases hx i with hxi | hxi
  · right
    exact ⟨i, by omega, hxi, hj0⟩
  · left
    exact ⟨i, hxi, by omega, hj0⟩

/-- Decoding an encoded schedule of length `2 * N` recovers the original schedule. -/
theorem scheduleOfILP_ilpOfSchedule {C L W N : ℕ} (c : Fin N → Fin C)
    {acts : List (Action L)} (hlen : acts.length = 2 * N) :
    scheduleOfILP (ilpOfSchedule C L W N c acts) = acts := by
  rw [scheduleOfILP_def]
  have hmap :
      (List.finRange (2 * N)).flatMap (actionsAt (ilpOfSchedule C L W N c acts)) =
        (List.finRange (2 * N)).map (fun t : Fin (2 * N) ↦ acts[t.val]'(by omega)) := by
    refine list_flatMap_eq_map_of_singleton (List.finRange (2 * N)) _ _ fun t _ ↦ ?_
    rw [actionsAt_def]
    have ht : t.val < acts.length := by omega
    cases ha : acts[t.val]'ht with
    | store k =>
      have h1 := filterMap_eq_singleton_of_nodup (List.nodup_finRange L) (List.mem_finRange k)
        (f := fun i ↦
          if (ilpOfSchedule C L W N c acts).x t i = 1 then some (Action.store i) else none)
        (b := .store k) (by simp [ht, ha]) (fun j _ hjk ↦ by simp [ht, ha, Ne.symm hjk])
      have h2 := filterMap_eq_nil_of_forall
        (fun i ↦
          if (ilpOfSchedule C L W N c acts).y t i = 1 then some (Action.retrieve i) else none)
        (List.finRange L) fun j _ ↦ by simp [ht, ha]
      rw [h1, h2, List.append_nil]
    | retrieve k =>
      have h1 := filterMap_eq_nil_of_forall
        (fun i ↦
          if (ilpOfSchedule C L W N c acts).x t i = 1 then some (Action.store i) else none)
        (List.finRange L) fun j _ ↦ by simp [ht, ha]
      have h2 := filterMap_eq_singleton_of_nodup (List.nodup_finRange L) (List.mem_finRange k)
        (f := fun i ↦
          if (ilpOfSchedule C L W N c acts).y t i = 1 then some (Action.retrieve i) else none)
        (b := .retrieve k) (by simp [ht, ha]) (fun j _ hjk ↦ by simp [ht, ha, Ne.symm hjk])
      rw [h1, h2, List.nil_append]
  rw [hmap]
  exact list_map_finRange_eq_self acts hlen

private def zStep {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : ℤ :=
  if s.currentColor ≠ 0 ∧ (step s a).currentColor ≠ s.currentColor then 1 else 0

private def sumZStep {C L W N : ℕ} (s : PaintShopState C L W N) : List (Action L) → ℤ
  | [] => 0
  | a :: as => zStep s a + sumZStep (step s a) as

private lemma sumZStep_eq_colorChanges {C L W N : ℕ} (s : PaintShopState C L W N)
    {acts : List (Action L)} (hv : IsValidSchedule s acts) :
    sumZStep s acts =
      if s.currentColor = 0 then (colorChanges (downstreamSeq s acts) : ℤ)
      else (colorChanges (s.currentColor :: downstreamSeq s acts) : ℤ) := by
  induction acts generalizing s with
  | nil =>
    simp only [sumZStep, downstreamSeq_nil, colorChanges_nil, colorChanges_singleton]
    split_ifs <;> rfl
  | cons a as ih =>
    rw [isValidSchedule_cons] at hv
    cases a with
    | store i =>
      have hi : isValidStore s i := hv.1
      have hcur : (step s (.store i)).currentColor = s.currentColor := by rw [step_store_valid hi]
      have hz0 : zStep s (.store i) = 0 := by simp [zStep, hcur]
      have ih' := ih (step s (.store i)) hv.2
      simp only [sumZStep, hz0, zero_add, downstreamSeq_cons_store, hi, ↓reduceIte, hcur] at ih' ⊢
      exact ih'
    | retrieve i =>
      have hi : isValidRetrieve s i := hv.1
      have hhead : laneHead (s.buffer i) ≠ 0 := by rwa [← isValidRetrieve_def]
      have hcur : (step s (.retrieve i)).currentColor = laneHead (s.buffer i) := by
        rw [step_retrieve_valid hi]
      have ih' := ih (step s (.retrieve i)) hv.2
      simp only [hcur, hhead, ↓reduceIte] at ih'
      simp only [sumZStep, zStep, hcur, downstreamSeq_cons_retrieve, hi, ↓reduceIte]
      rw [ih']
      by_cases hs0 : s.currentColor = 0
      · simp [hs0]
      · simp only [hs0, ↓reduceIte, ne_eq, not_false_eq_true, true_and, colorChanges_cons_cons,
          Nat.cast_add]
        by_cases heq : s.currentColor = laneHead (s.buffer i) <;> simp [heq, Ne.symm]

private lemma sumZStep_eq_sum_fin {C L W N : ℕ} (s : PaintShopState C L W N) :
    ∀ (M : ℕ) (acts : List (Action L)), acts.length = M →
      sumZStep s acts =
        ∑ t : Fin M,
          if (run s (acts.take t.val)).currentColor ≠ 0 ∧
             (run s (acts.take (t.val + 1))).currentColor ≠
               (run s (acts.take t.val)).currentColor
          then (1 : ℤ) else 0 := by
  intro M
  induction M generalizing s with
  | zero => intro acts hlen; cases acts with | nil => simp [sumZStep] | cons _ _ => simp at hlen
  | succ M ih =>
    intro acts hlen; cases acts with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [sumZStep, ih (step s a) as hlen, Fin.sum_univ_succ]
      refine congrArg₂ (· + ·) (by simp [zStep]) ?_
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [Fin.val_succ, run_cons, List.take_succ_cons]; rfl

private lemma isValidAction_at_take {C L W N : ℕ} {s : PaintShopState C L W N}
    {acts : List (Action L)} (hv : IsValidSchedule s acts) {k : ℕ} (hk : k < acts.length) :
    isValidAction (run s (acts.take k)) (acts[k]'hk) := by
  have hsplit : acts = acts.take k ++ acts[k]'hk :: acts.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k acts]; rw [List.drop_eq_getElem_cons hk]
  have hv' := hv
  rw [hsplit, isValidSchedule_append, isValidSchedule_cons] at hv'
  exact hv'.2.1

private lemma take_add_one_of_lt {α : Type*} (l : List α) {k : ℕ} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]'hk] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl

private lemma storeSlot_of_isRightAligned_last_zero {C W : ℕ} {lane : Fin W → Fin (C + 1)}
    (hW : 0 < W) (hlast : lane ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ = 0) :
    storeSlot lane = some ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ := by
  rw [storeSlot_eq_some_iff]
  refine ⟨hlast, fun j hj ↦ ?_⟩
  exfalso; rw [Fin.lt_def] at hj; dsimp only at hj; omega

private lemma storeSlot_of_isRightAligned_mid {C W : ℕ} {lane : Fin W → Fin (C + 1)}
    (hl : IsRightAligned lane) {j : Fin W} (hj : j.val + 1 < W)
    (hj0 : lane j = 0) (hj1 : lane ⟨j.val + 1, hj⟩ ≠ 0) :
    storeSlot lane = some j := by
  rw [storeSlot_eq_some_iff]
  refine ⟨hj0, fun k hk ↦ ?_⟩
  exact hl ⟨j.val + 1, hj⟩ k (Fin.le_def.mpr (Fin.lt_def.mp hk)) hj1

/-- Every complete valid episode from `initState C L W N c` maps via `ilpOfSchedule` to a
feasible ILP solution with identical color-change count. -/
theorem isFeasibleILP_ilpOfSchedule {C L W N : ℕ} (c : Fin N → Fin C)
    {acts : List (Action L)} (hc : IsCompleteEpisode (initState C L W N c) acts) :
    IsFeasibleILP c (ilpOfSchedule C L W N c acts) ∧
      ilpColorChanges (ilpOfSchedule C L W N c acts) =
        (colorChanges (downstreamSeq (initState C L W N c) acts) : ℤ) := by
  have hv : IsValidSchedule (initState C L W N c) acts := (isCompleteEpisode_def _ _).mp hc |>.1
  have hlen : acts.length = 2 * N := length_eq_two_mul_of_isCompleteEpisode c hc
  have hfin_lt : ∀ {C' : ℕ} (a : Fin (C' + 1)), (0 : ℤ) ≤ a.val ∧ (a.val : ℤ) ≤ C' := fun a ↦
    ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.lt_succ_iff.mp a.isLt)⟩
  have hstep_at : ∀ {t : Fin (2 * N)} {a : Action L} (ht : t.val < acts.length),
      acts[t.val]'ht = a →
      isValidAction (run (initState C L W N c) (acts.take t.val)) a ∧
      run (initState C L W N c) (acts.take (t.val + 1)) =
        step (run (initState C L W N c) (acts.take t.val)) a := by
    intro t a ht ha
    have hva := isValidAction_at_take hv ht
    rw [ha] at hva
    exact ⟨hva, by rw [take_add_one_of_lt acts ht, ha, run_append, run_cons, run_nil]⟩
  have hstore_of_x : ∀ {t : Fin (2 * N)} {i : Fin L},
      (ilpOfSchedule C L W N c acts).x t i = 1 →
      isValidStore (run (initState C L W N c) (acts.take t.val)) i ∧
      run (initState C L W N c) (acts.take (t.val + 1)) =
        step (run (initState C L W N c) (acts.take t.val)) (.store i) := by
    intro t i hxi
    have ht : t.val < acts.length := by omega
    cases ha : acts[t.val]'ht with
    | retrieve _ => simp [ht, ha] at hxi
    | store k =>
      have hki : k = i := by
        simp only [ilpOfSchedule_x, ht, ↓reduceDIte, ha] at hxi
        by_contra hne; simp [hne] at hxi
      subst hki
      exact hstep_at ht ha
  have hret_of_y : ∀ {t : Fin (2 * N)} {i : Fin L},
      (ilpOfSchedule C L W N c acts).y t i = 1 →
      isValidRetrieve (run (initState C L W N c) (acts.take t.val)) i ∧
      run (initState C L W N c) (acts.take (t.val + 1)) =
        step (run (initState C L W N c) (acts.take t.val)) (.retrieve i) := by
    intro t i hyi
    have ht : t.val < acts.length := by omega
    cases ha : acts[t.val]'ht with
    | store _ => simp [ht, ha] at hyi
    | retrieve k =>
      have hki : k = i := by
        simp only [ilpOfSchedule_y, ht, ↓reduceDIte, ha] at hyi
        by_contra hne; simp [hne] at hyi
      subst hki
      exact hstep_at ht ha
  have hfeas : IsFeasibleILP c (ilpOfSchedule C L W N c acts) := by
    rw [isFeasibleILP_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · intro t i j; exact hfin_lt _
    · intro t n; exact hfin_lt _
    · intro t; exact hfin_lt _
    · intro t i
      have ht : t.val < acts.length := by omega
      simp only [ilpOfSchedule_x, ht, ↓reduceDIte]
      cases acts[t.val]'ht with
      | store k => by_cases hki : k = i <;> simp [hki]
      | retrieve _ => simp
    · intro t i
      have ht : t.val < acts.length := by omega
      simp only [ilpOfSchedule_y, ht, ↓reduceDIte]
      cases acts[t.val]'ht with
      | retrieve k => by_cases hki : k = i <;> simp [hki]
      | store _ => simp
    · intro t; simp only [ilpOfSchedule_z]; split_ifs <;> simp
    · intro t
      have ht : t.val < acts.length := by omega
      cases ha : acts[t.val]'ht with
      | store k => rw [Finset.sum_add_distrib]; simp [ht, ha]
      | retrieve k => rw [Finset.sum_add_distrib]; simp [ht, ha]
    · intro n; simp [initState_upstream]
    · intro i j; simp [initState_buffer]
    · simp [initState_currentColor]
    · intro t hsum
      have ht : t.val < acts.length := by omega
      cases ha : acts[t.val]'ht with
      | retrieve k => simp [ht, ha] at hsum
      | store k =>
        obtain ⟨hk, hstep⟩ := hstep_at ht ha
        refine ⟨fun n hn ↦ ?_, fun hN ↦ ?_⟩
        · simp only [ilpOfSchedule_e, Fin.val_succ, Fin.val_castSucc]
          rw [hstep, step_store_valid hk]
          dsimp only
          rw [shiftUpstream_apply]
          simp only [hn, ↓reduceDIte]
        · simp only [ilpOfSchedule_e, Fin.val_succ]
          have hnot : ¬ (N - 1 + 1 < N) := by omega
          rw [hstep, step_store_valid hk]
          dsimp only
          rw [shiftUpstream_apply]
          simp only [hnot, ↓reduceDIte]; rfl
    · intro t hsum n
      have ht : t.val < acts.length := by omega
      cases ha : acts[t.val]'ht with
      | store k => simp [ht, ha] at hsum
      | retrieve k =>
        obtain ⟨hk, hstep⟩ := hstep_at ht ha
        simp only [ilpOfSchedule_e, Fin.val_succ, Fin.val_castSucc]
        rw [hstep, step_retrieve_valid hk]
    · intro t i hN he0
      have ht : t.val < acts.length := by omega
      cases ha : acts[t.val]'ht with
      | retrieve k => simp [ht, ha]
      | store k =>
        obtain ⟨hk, _⟩ := hstep_at ht ha
        have hhd := hk.2.2
        rw [headUpstream_pos _ hN] at hhd
        simp only [ilpOfSchedule_e, Fin.val_castSucc] at he0
        exact absurd (fin_eq_zero_of_int he0) hhd
    · intro t i j hsum
      have ht : t.val < acts.length := by omega
      cases ha : acts[t.val]'ht with
      | store k =>
        have hki : k ≠ i := fun heq ↦ by subst heq; simp [ht, ha] at hsum
        obtain ⟨hk, hstep⟩ := hstep_at ht ha
        simp only [ilpOfSchedule_B, Fin.val_succ, Fin.val_castSucc]
        rw [hstep, step_store_valid hk]
        dsimp only
        rw [Function.update_of_ne hki.symm]
      | retrieve k =>
        have hki : k ≠ i := fun heq ↦ by subst heq; simp [ht, ha] at hsum
        obtain ⟨hk, hstep⟩ := hstep_at ht ha
        simp only [ilpOfSchedule_B, Fin.val_succ, Fin.val_castSucc]
        rw [hstep, step_retrieve_valid hk]
        dsimp only
        rw [Function.update_of_ne hki.symm]
    · intro t i hW hN hxi hlast
      obtain ⟨hk, hstep⟩ := hstore_of_x hxi
      have hlast' :
          (run (initState C L W N c) (acts.take t.val)).buffer i
              ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ =
            0 := by
        simp only [ilpOfSchedule_B, Fin.val_castSucc] at hlast
        exact fin_eq_zero_of_int hlast
      have hslot := storeSlot_of_isRightAligned_last_zero hW hlast'
      simp only [ilpOfSchedule_B, ilpOfSchedule_e, Fin.val_succ, Fin.val_castSucc]
      rw [hstep, step_store_valid hk]
      dsimp only
      rw [Function.update_self, pushLane_def, hslot]
      dsimp only
      rw [Function.update_self, headUpstream_pos _ hN]
    · intro t i j hj hN hxi hj0 hj1
      obtain ⟨hk, hstep⟩ := hstore_of_x hxi
      have hwf := (isWellFormed_run (isWellFormed_initState C L W N c) (acts.take t.val)).1 i
      have hj0' : (run (initState C L W N c) (acts.take t.val)).buffer i j = 0 := by
        simp only [ilpOfSchedule_B, Fin.val_castSucc] at hj0
        exact fin_eq_zero_of_int hj0
      have hj1' :
          (run (initState C L W N c) (acts.take t.val)).buffer i ⟨j.val + 1, hj⟩ ≠ 0 := by
        simp only [ilpOfSchedule_B, Fin.val_castSucc] at hj1
        exact fin_ne_zero_of_int hj1
      have hslot := storeSlot_of_isRightAligned_mid hwf hj hj0' hj1'
      simp only [ilpOfSchedule_B, ilpOfSchedule_e, Fin.val_succ, Fin.val_castSucc]
      rw [hstep, step_store_valid hk]
      dsimp only
      rw [Function.update_self, pushLane_def, hslot]
      dsimp only
      rw [Function.update_self, headUpstream_pos _ hN]
    · intro t i hW hxi hlast
      obtain ⟨hk, hstep⟩ := hstore_of_x hxi
      have hlast' :
          (run (initState C L W N c) (acts.take t.val)).buffer i
              ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ ≠
            0 := by
        simp only [ilpOfSchedule_B, Fin.val_castSucc] at hlast
        exact fin_ne_zero_of_int hlast
      simp only [ilpOfSchedule_B, Fin.val_succ, Fin.val_castSucc]
      rw [hstep, step_store_valid hk]
      dsimp only
      rw [Function.update_self, pushLane_def]
      cases hslot : storeSlot ((run (initState C L W N c) (acts.take t.val)).buffer i) with
      | none => rfl
      | some jStar =>
        have hspec := (storeSlot_eq_some_iff _ jStar).mp hslot
        have hne : ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ ≠ jStar := fun heq ↦
          hlast' (heq ▸ hspec.1)
        simp [Function.update_of_ne hne]
    · intro t i j hj hxi hcond
      obtain ⟨hk, hstep⟩ := hstore_of_x hxi
      simp only [ilpOfSchedule_B, Fin.val_succ, Fin.val_castSucc]
      rw [hstep, step_store_valid hk]
      dsimp only
      rw [Function.update_self, pushLane_def]
      cases hslot : storeSlot ((run (initState C L W N c) (acts.take t.val)).buffer i) with
      | none => rfl
      | some jStar =>
        have hspec := (storeSlot_eq_some_iff _ jStar).mp hslot
        have hne : j ≠ jStar := by
          intro heq; subst heq
          rcases hcond with hnz | hnext0
          · apply hnz; simp [hspec.1]
          · have hnext_ne := hspec.2 ⟨j.val + 1, hj⟩ (Fin.lt_def.mpr (by simp))
            simp only [ilpOfSchedule_B, Fin.val_castSucc] at hnext0
            exact hnext_ne (fin_eq_zero_of_int hnext0)
        simp [Function.update_of_ne hne]
    · intro t i hyi
      obtain ⟨hk, hstep⟩ := hret_of_y hyi
      refine ⟨fun hW ↦ ?_, fun j hj ↦ ?_⟩
      · simp only [ilpOfSchedule_B, Fin.val_succ]
        rw [hstep, step_retrieve_valid hk]
        simp [shiftLaneRight_apply]
      · simp only [ilpOfSchedule_B, Fin.val_succ, Fin.val_castSucc]
        rw [hstep, step_retrieve_valid hk]
        simp [shiftLaneRight_apply]
    · intro t i hxi
      obtain ⟨hk, _⟩ := hstore_of_x hxi
      refine ⟨hk.1, ?_⟩
      have hback := hk.2.1
      rw [laneBack_pos _ hk.1] at hback
      simp only [ilpOfSchedule_B, Fin.val_castSucc]
      exact int_eq_zero_of_fin hback
    · intro t i hyi
      obtain ⟨hk, _⟩ := hret_of_y hyi
      have hW : 0 < W := by
        by_contra hW0
        have hW_eq : W = 0 := by omega
        subst hW_eq
        rw [isValidRetrieve_def, laneHead_zero] at hk
        exact hk rfl
      refine ⟨hW, ?_⟩
      rw [isValidRetrieve_def, laneHead_pos _ hW] at hk
      simp only [ilpOfSchedule_B, Fin.val_castSucc]
      exact int_ne_zero_of_fin hk
    · intro t hsum
      have ht : t.val < acts.length := by omega
      cases ha : acts[t.val]'ht with
      | retrieve k => simp [ht, ha] at hsum
      | store k =>
        obtain ⟨hk, hstep⟩ := hstep_at ht ha
        simp only [ilpOfSchedule_p, Fin.val_succ, Fin.val_castSucc]
        rw [hstep, step_store_valid hk]
    · intro t i hyi hW
      obtain ⟨hk, hstep⟩ := hret_of_y hyi
      simp only [ilpOfSchedule_p, ilpOfSchedule_B, Fin.val_succ, Fin.val_castSucc]
      rw [hstep, step_retrieve_valid hk, laneHead_pos _ hW]
    · intro t hp0
      simp only [ilpOfSchedule_p, ilpOfSchedule_z, Fin.val_succ, Fin.val_castSucc] at hp0 ⊢
      have hp0' : (run (initState C L W N c) (acts.take t.val)).currentColor ≠ 0 :=
        fin_ne_zero_of_int hp0
      by_cases hpeq :
          (run (initState C L W N c) (acts.take (t.val + 1))).currentColor =
            (run (initState C L W N c) (acts.take t.val)).currentColor
      · simp [hpeq]
      · simp only [hp0', hpeq, ne_eq, not_false_eq_true, and_self, ↓reduceIte, mul_one]
        have hb1 := hfin_lt (run (initState C L W N c) (acts.take t.val)).currentColor
        have hb2 := hfin_lt (run (initState C L W N c) (acts.take (t.val + 1))).currentColor
        rw [abs_le]
        constructor <;> omega
  refine ⟨hfeas, ?_⟩
  rw [ilpColorChanges_def]
  have hsum := sumZStep_eq_sum_fin (initState C L W N c) (2 * N) acts hlen
  have hcc := sumZStep_eq_colorChanges (initState C L W N c) hv
  rw [initState_currentColor] at hcc
  simp only [↓reduceIte] at hcc
  rw [← hcc, hsum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [ilpOfSchedule_z]

private lemma acts_eq_map_of_feasible {C L W N : ℕ} {c : Fin N → Fin C}
    {sol : PaintShopILP C L W N} (hfeas : IsFeasibleILP c sol) :
    ∃ actAt : Fin (2 * N) → Action L,
      scheduleOfILP sol = (List.finRange (2 * N)).map actAt ∧
      ∀ t : Fin (2 * N),
        (∃ i : Fin L, actAt t = Action.store i ∧ sol.x t i = 1 ∧
          (∑ k : Fin L, sol.x t k) = 1 ∧ (∑ k : Fin L, sol.y t k) = 0 ∧
          ∀ j ≠ i, sol.x t j + sol.y t j = 0) ∨
        (∃ i : Fin L, actAt t = Action.retrieve i ∧ sol.y t i = 1 ∧
          (∑ k : Fin L, sol.x t k) = 0 ∧ (∑ k : Fin L, sol.y t k) = 1 ∧
          ∀ j ≠ i, sol.x t j + sol.y t j = 0) := by
  rw [isFeasibleILP_def] at hfeas
  rcases hfeas with ⟨_, _, _, hx, hy, _, hsum, _⟩
  have hchoice : ∀ t : Fin (2 * N),
      ∃ a : Action L, actionsAt sol t = [a] ∧
        ((∃ i : Fin L, a = Action.store i ∧ sol.x t i = 1 ∧
            (∑ k : Fin L, sol.x t k) = 1 ∧ (∑ k : Fin L, sol.y t k) = 0 ∧
            ∀ j ≠ i, sol.x t j + sol.y t j = 0) ∨
         (∃ i : Fin L, a = Action.retrieve i ∧ sol.y t i = 1 ∧
            (∑ k : Fin L, sol.x t k) = 0 ∧ (∑ k : Fin L, sol.y t k) = 1 ∧
            ∀ j ≠ i, sol.x t j + sol.y t j = 0)) := by
    intro t
    rcases exists_unique_action_of_oneHot (hx t) (hy t) (hsum t) with
      ⟨i, hxi, hyi, hj0⟩ | ⟨i, hyi, hxi, hj0⟩
    · refine ⟨Action.store i, ?_, Or.inl ⟨i, rfl, hxi, ?_, ?_, fun j hji ↦ ?_⟩⟩
      · rw [actionsAt_def]
        have h1 := filterMap_eq_singleton_of_nodup (List.nodup_finRange L) (List.mem_finRange i)
          (f := fun k ↦ if sol.x t k = 1 then some (Action.store k) else none)
          (b := Action.store i) (by simp [hxi]) (fun j _ hji ↦ by simp [(hj0 j hji).1])
        have h2 := filterMap_eq_nil_of_forall
          (fun k ↦ if sol.y t k = 1 then some (Action.retrieve k) else none) (List.finRange L)
          fun j _ ↦ if hji : j = i then by simp [hji, hyi] else by simp [(hj0 j hji).2]
        rw [h1, h2, List.append_nil]
      · rw [← Finset.add_sum_erase Finset.univ (sol.x t) (Finset.mem_univ i), hxi,
          Finset.sum_eq_zero fun j hj ↦ (hj0 j (Finset.mem_erase.mp hj).1).1, add_zero]
      · exact Finset.sum_eq_zero fun j _ ↦ if hji : j = i then hji ▸ hyi else (hj0 j hji).2
      · rw [(hj0 j hji).1, (hj0 j hji).2]; rfl
    · refine ⟨Action.retrieve i, ?_, Or.inr ⟨i, rfl, hyi, ?_, ?_, fun j hji ↦ ?_⟩⟩
      · rw [actionsAt_def]
        have h1 := filterMap_eq_nil_of_forall
          (fun k ↦ if sol.x t k = 1 then some (Action.store k) else none) (List.finRange L)
          fun j _ ↦ if hji : j = i then by simp [hji, hxi] else by simp [(hj0 j hji).1]
        have h2 := filterMap_eq_singleton_of_nodup (List.nodup_finRange L) (List.mem_finRange i)
          (f := fun k ↦ if sol.y t k = 1 then some (Action.retrieve k) else none)
          (b := Action.retrieve i) (by simp [hyi]) (fun j _ hji ↦ by simp [(hj0 j hji).2])
        rw [h1, h2, List.nil_append]
      · exact Finset.sum_eq_zero fun j _ ↦ if hji : j = i then hji ▸ hxi else (hj0 j hji).1
      · rw [← Finset.add_sum_erase Finset.univ (sol.y t) (Finset.mem_univ i), hyi,
          Finset.sum_eq_zero fun j hj ↦ (hj0 j (Finset.mem_erase.mp hj).1).2, add_zero]
      · rw [(hj0 j hji).1, (hj0 j hji).2]; rfl
  choose actAt hact hspec using hchoice
  refine ⟨actAt, ?_, hspec⟩
  rw [scheduleOfILP_def]
  exact list_flatMap_eq_map_of_singleton (List.finRange (2 * N)) (actionsAt sol) actAt
    fun t _ ↦ hact t

/-- Every feasible ILP solution decodes to a complete valid episode whose color-change count is at
most `ilpColorChanges sol`. -/
theorem isCompleteEpisode_scheduleOfILP {C L W N : ℕ} (c : Fin N → Fin C)
    {sol : PaintShopILP C L W N} (hfeas : IsFeasibleILP c sol) :
    IsCompleteEpisode (initState C L W N c) (scheduleOfILP sol) ∧
      (colorChanges (downstreamSeq (initState C L W N c) (scheduleOfILP sol)) : ℤ) ≤
        ilpColorChanges sol := by
  obtain ⟨actAt, hsched, hact⟩ := acts_eq_map_of_feasible hfeas
  have hfeas' := hfeas
  rw [isFeasibleILP_def] at hfeas'
  rcases hfeas' with ⟨_, _, _, _, _, hz, _, he0, hB0, hp0, he_shift, he_stay, hno_st, hB_stay,
    hB_last0, hB_mid0, hB_lastnz, hB_mid_keep, hB_ret, hval_st, hval_ret, hp_stay, hp_ret, hcc⟩
  have hlen : (scheduleOfILP sol).length = 2 * N := by rw [hsched]; simp
  let s0 := initState C L W N c
  have hinv : ∀ (k : ℕ) (hk : k ≤ 2 * N),
      IsValidSchedule s0 ((scheduleOfILP sol).take k) ∧
      (∀ i j, ((run s0 ((scheduleOfILP sol).take k)).buffer i j).val =
        sol.B ⟨k, Nat.lt_succ_of_le hk⟩ i j) ∧
      (∀ n, ((run s0 ((scheduleOfILP sol).take k)).upstream n).val =
        sol.e ⟨k, Nat.lt_succ_of_le hk⟩ n) ∧
      ((run s0 ((scheduleOfILP sol).take k)).currentColor).val =
        sol.p ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨trivial, fun i j ↦ by simp [s0, initState_buffer, hB0 i j],
        fun n ↦ by simp [s0, initState_upstream, he0 n], by simp [s0, initState_currentColor, hp0]⟩
    | succ k ih =>
      intro hk
      have hk_le : k ≤ 2 * N := Nat.le_of_succ_le hk
      have hk_lt : k < 2 * N := hk
      have ht_len : k < (scheduleOfILP sol).length := by omega
      have htake : (scheduleOfILP sol).take (k + 1) =
          (scheduleOfILP sol).take k ++ [(scheduleOfILP sol)[k]'ht_len] :=
        take_add_one_of_lt (scheduleOfILP sol) ht_len
      let t : Fin (2 * N) := ⟨k, hk_lt⟩
      have hget : (scheduleOfILP sol)[k]'ht_len = actAt t := by simp [hsched, t]
      obtain ⟨hv_k, hBk, hek, hpk⟩ := ih hk_le
      let sk := run s0 ((scheduleOfILP sol).take k)
      have hwf_k : IsWellFormed sk := isWellFormed_run (isWellFormed_initState C L W N c) _
      change IsValidSchedule s0 ((scheduleOfILP sol).take (k + 1)) ∧
        (∀ i j, ((run s0 ((scheduleOfILP sol).take (k + 1))).buffer i j).val =
          sol.B t.succ i j) ∧
        (∀ n, ((run s0 ((scheduleOfILP sol).take (k + 1))).upstream n).val = sol.e t.succ n) ∧
        ((run s0 ((scheduleOfILP sol).take (k + 1))).currentColor).val = sol.p t.succ
      have hBk' : ∀ i j, ((sk.buffer i j).val : ℤ) = sol.B t.castSucc i j := hBk
      have hek' : ∀ n, ((sk.upstream n).val : ℤ) = sol.e t.castSucc n := hek
      have hpk' : ((sk.currentColor).val : ℤ) = sol.p t.castSucc := hpk
      rcases hact t with ⟨i, ha_eq, hxi, hxsum, hysum, hother⟩ |
        ⟨i, ha_eq, hyi, hxsum, hysum, hother⟩
      · obtain ⟨hW, hback0⟩ := hval_st t i hxi
        have hN : 0 < N := by omega
        have hback_sk : laneBack (sk.buffer i) = 0 := by
          rw [laneBack_pos _ hW]; exact fin_eq_zero_of_int ((hBk' i ⟨0, hW⟩).trans hback0)
        have hhead_sk : headUpstream sk.upstream ≠ 0 := by
          rw [headUpstream_pos _ hN]
          intro heq
          have he0_k : sol.e t.castSucc ⟨0, hN⟩ = 0 := by
            rw [← hek' ⟨0, hN⟩]; exact int_eq_zero_of_fin heq
          have hx0 := hno_st t i hN he0_k; omega
        have hval : isValidStore sk i := ⟨hW, hback_sk, hhead_sk⟩
        have hv_succ : IsValidSchedule s0 ((scheduleOfILP sol).take (k + 1)) := by
          rw [htake, isValidSchedule_append, isValidSchedule_cons, hget, ha_eq]
          exact ⟨hv_k, (isValidAction_store sk i).mpr hval, trivial⟩
        have hrun_succ : run s0 ((scheduleOfILP sol).take (k + 1)) = step sk (.store i) := by
          rw [htake, hget, ha_eq, run_append, run_cons, run_nil]
        refine ⟨hv_succ, fun l j ↦ ?_, fun n ↦ ?_, ?_⟩
        · rw [hrun_succ, step_store_valid hval]; dsimp only
          by_cases hli : l = i
          · subst hli
            rw [Function.update_self, pushLane_def]
            obtain ⟨j0, hj0⟩ := (laneBack_eq_zero_iff_of_isRightAligned (hwf_k.1 l) hW).mp hback_sk
            have hsome := (isSome_storeSlot_iff (sk.buffer l)).mpr ⟨j0, hj0⟩
            cases hslot : storeSlot (sk.buffer l) with
            | none => simp [hslot] at hsome
            | some jStar =>
              have hspec := (storeSlot_eq_some_iff (sk.buffer l) jStar).mp hslot
              dsimp only
              by_cases hj_eq : j = jStar
              · subst hj_eq
                rw [Function.update_self, headUpstream_pos _ hN, hek' ⟨0, hN⟩]
                by_cases hj_lt : j.val + 1 < W
                · have hBj0 : sol.B t.castSucc l j = 0 := by
                    rw [← hBk' l j]; exact int_eq_zero_of_fin hspec.1
                  have hBnext : sol.B t.castSucc l ⟨j.val + 1, hj_lt⟩ ≠ 0 := by
                    rw [← hBk' l ⟨j.val + 1, hj_lt⟩]
                    exact int_ne_zero_of_fin (hspec.2 ⟨j.val + 1, hj_lt⟩ (Fin.lt_def.mpr (by simp)))
                  exact (hB_mid0 t l j hj_lt hN hxi hBj0 hBnext).symm
                · have hj_last : j = ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ := by
                    ext; dsimp only; omega
                  have hBlast0 :
                      sol.B t.castSucc l ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ = 0 := by
                    rw [← hBk' l ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩, ← hj_last]
                    exact int_eq_zero_of_fin hspec.1
                  rw [hj_last]; exact (hB_last0 t l hW hN hxi hBlast0).symm
              · rw [Function.update_of_ne hj_eq, hBk' l j]
                by_cases hj_lt : j.val + 1 < W
                · have hcond :
                      sol.B t.castSucc l j ≠ 0 ∨ sol.B t.castSucc l ⟨j.val + 1, hj_lt⟩ = 0 := by
                    by_cases hBj0 : sk.buffer l j = 0
                    · right; by_contra hnext_nz
                      have hnext_sk : sk.buffer l ⟨j.val + 1, hj_lt⟩ ≠ 0 := by
                        rw [← hBk' l ⟨j.val + 1, hj_lt⟩] at hnext_nz
                        exact fin_ne_zero_of_int hnext_nz
                      have hj_lt_star : j < jStar := by
                        by_contra hnot
                        exact hspec.2 j (lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hj_eq)) hBj0
                      have hle_star : ⟨j.val + 1, hj_lt⟩ ≤ jStar := by
                        rw [Fin.le_def]; exact Fin.lt_def.mp hj_lt_star
                      exact absurd hspec.1 (hwf_k.1 l ⟨j.val + 1, hj_lt⟩ jStar hle_star hnext_sk)
                    · left; rw [← hBk' l j]; exact int_ne_zero_of_fin hBj0
                  exact (hB_mid_keep t l j hj_lt hxi hcond).symm
                · have hj_last : j = ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ := by
                    ext; dsimp only; omega
                  have hBlast_nz :
                      sol.B t.castSucc l ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ ≠ 0 := by
                    have hlt_last : jStar < ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ :=
                      lt_of_le_of_ne (Fin.le_def.mpr (Nat.le_pred_of_lt jStar.isLt))
                        (fun heq ↦ hj_eq (hj_last.trans heq.symm))
                    have hne := hspec.2 ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ hlt_last
                    rw [← hBk' l ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩]
                    exact int_ne_zero_of_fin hne
                  rw [hj_last]; exact (hB_lastnz t l hW hxi hBlast_nz).symm
          · rw [Function.update_of_ne hli, hBk' l j]
            exact (hB_stay t l j (hother l hli)).symm
        · rw [hrun_succ, step_store_valid hval]; dsimp only
          rw [shiftUpstream_apply]
          split_ifs with hn
          · rw [hek' ⟨n.val + 1, hn⟩]; exact ((he_shift t hxsum).1 n hn).symm
          · have hn_last : n = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
              ext; dsimp only; omega
            rw [hn_last, (he_shift t hxsum).2 hN]; rfl
        · rw [hrun_succ, step_store_valid hval]; dsimp only
          rw [hpk']; exact (hp_stay t hysum).symm
      · obtain ⟨hW, hlast_nz⟩ := hval_ret t i hyi
        have hhead_sk : isValidRetrieve sk i := by
          rw [isValidRetrieve_def, laneHead_pos _ hW]
          intro heq; apply hlast_nz
          rw [← hBk' i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩]; exact int_eq_zero_of_fin heq
        have hv_succ : IsValidSchedule s0 ((scheduleOfILP sol).take (k + 1)) := by
          rw [htake, isValidSchedule_append, isValidSchedule_cons, hget, ha_eq]
          exact ⟨hv_k, (isValidAction_retrieve sk i).mpr hhead_sk, trivial⟩
        have hrun_succ : run s0 ((scheduleOfILP sol).take (k + 1)) = step sk (.retrieve i) := by
          rw [htake, hget, ha_eq, run_append, run_cons, run_nil]
        refine ⟨hv_succ, fun l j ↦ ?_, fun n ↦ ?_, ?_⟩
        · rw [hrun_succ, step_retrieve_valid hhead_sk]; dsimp only
          by_cases hli : l = i
          · subst hli
            rw [Function.update_self, shiftLaneRight_apply]
            split_ifs with hj0
            · have hj_prev_lt : j.val - 1 + 1 < W := by omega
              have hshift := (hB_ret t l hyi).2 ⟨j.val - 1, by omega⟩ hj_prev_lt
              have hj_eq : (⟨j.val - 1 + 1, hj_prev_lt⟩ : Fin W) = j := by
                ext; dsimp only; omega
              rw [hj_eq] at hshift
              rw [hshift, hBk' l ⟨j.val - 1, by omega⟩]
            · have hj_zero : j = ⟨0, hW⟩ := by ext; dsimp only; omega
              rw [hj_zero, (hB_ret t l hyi).1 hW]; rfl
          · rw [Function.update_of_ne hli, hBk' l j]
            exact (hB_stay t l j (hother l hli)).symm
        · rw [hrun_succ, step_retrieve_valid hhead_sk]; dsimp only
          rw [hek' n]; exact (he_stay t hxsum n).symm
        · rw [hrun_succ, step_retrieve_valid hhead_sk]; dsimp only
          rw [laneHead_pos _ hW, hBk' i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩]
          exact (hp_ret t i hyi hW).symm
  have hv_all : IsValidSchedule s0 (scheduleOfILP sol) := by
    have h := (hinv (2 * N) le_rfl).1
    rwa [← hlen, List.take_length] at h
  refine ⟨isCompleteEpisode_of_length_eq_two_mul c hv_all hlen, ?_⟩
  have hsum := sumZStep_eq_sum_fin s0 (2 * N) (scheduleOfILP sol) hlen
  have hcc_eq := sumZStep_eq_colorChanges s0 hv_all
  rw [initState_currentColor] at hcc_eq
  simp only [↓reduceIte] at hcc_eq
  rw [← hcc_eq, hsum, ilpColorChanges_def]
  refine finset_sum_le_sum Finset.univ _ _ fun t _ ↦ ?_
  have hpt0 :
      ((run s0 ((scheduleOfILP sol).take t.val)).currentColor.val : ℤ) = sol.p t.castSucc :=
    (hinv t.val (Nat.le_of_lt t.isLt)).2.2.2
  have hpt1 :
      ((run s0 ((scheduleOfILP sol).take (t.val + 1))).currentColor.val : ℤ) = sol.p t.succ :=
    (hinv (t.val + 1) t.isLt).2.2.2
  split_ifs with hdiff
  · have hp_cast_nz : sol.p t.castSucc ≠ 0 := by rw [← hpt0]; exact int_ne_zero_of_fin hdiff.1
    have hdiff_p : sol.p t.succ ≠ sol.p t.castSucc := fun heq ↦ hdiff.2 (Fin.ext (by omega))
    have hle := hcc t hp_cast_nz
    have hpos : (1 : ℤ) ≤ |sol.p t.succ - sol.p t.castSucc| := by
      have hne : sol.p t.succ - sol.p t.castSucc ≠ 0 := sub_ne_zero.mpr hdiff_p
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_of_neg hlt]; omega
      · rw [abs_of_pos hgt]; omega
    rcases hz t with hzt0 | hzt1
    · rw [hzt0, mul_zero] at hle; omega
    · rw [hzt1]
  · rcases hz t with hzt0 | hzt1 <;> [rw [hzt0]; (rw [hzt1]; omega)]

/-- Exact threshold equivalence between feasible ILP objective values and complete valid episodes:
a feasible ILP assignment with at most `k` color changes exists if and only if a complete valid
episode from `initState C L W N c` with at most `k` color changes exists. -/
theorem exists_isFeasibleILP_ilpColorChanges_le_iff {C L W N : ℕ} (c : Fin N → Fin C) (k : ℕ) :
    (∃ sol : PaintShopILP C L W N, IsFeasibleILP c sol ∧ ilpColorChanges sol ≤ (k : ℤ)) ↔
      ∃ acts : List (Action L), IsCompleteEpisode (initState C L W N c) acts ∧
        colorChanges (downstreamSeq (initState C L W N c) acts) ≤ k := by
  constructor
  · rintro ⟨sol, hfeas, hle⟩
    obtain ⟨hcomp, hcc⟩ := isCompleteEpisode_scheduleOfILP c hfeas
    exact ⟨scheduleOfILP sol, hcomp, Int.ofNat_le.mp (le_trans hcc hle)⟩
  · rintro ⟨acts, hcomp, hle⟩
    obtain ⟨hfeas, hcc⟩ := isFeasibleILP_ilpOfSchedule c hcomp
    exact ⟨ilpOfSchedule C L W N c acts, hfeas, hcc.le.trans (Int.ofNat_le.mpr hle)⟩

/-- Any objective-minimizing feasible ILP solution decodes to a complete episode that minimizes
color changes and achieves maximum cumulative reward across all complete episodes. -/
theorem isEpisodeOptimal_scheduleOfILP_of_minimal {C L W N : ℕ} (c : Fin N → Fin C)
    {sol : PaintShopILP C L W N} (hfeas : IsFeasibleILP c sol)
    (hmin : ∀ sol' : PaintShopILP C L W N, IsFeasibleILP c sol' →
      ilpColorChanges sol ≤ ilpColorChanges sol') :
    IsCompleteEpisode (initState C L W N c) (scheduleOfILP sol) ∧
      (∀ acts : List (Action L), IsCompleteEpisode (initState C L W N c) acts →
        colorChanges (downstreamSeq (initState C L W N c) (scheduleOfILP sol)) ≤
          colorChanges (downstreamSeq (initState C L W N c) acts)) ∧
      (∀ acts : List (Action L), IsCompleteEpisode (initState C L W N c) acts →
        cumReward (initState C L W N c) acts ≤
          cumReward (initState C L W N c) (scheduleOfILP sol)) := by
  let s0 := initState C L W N c
  obtain ⟨hcomp, hcc_le⟩ := isCompleteEpisode_scheduleOfILP c hfeas
  have hcc_min : ∀ acts : List (Action L), IsCompleteEpisode s0 acts →
      colorChanges (downstreamSeq s0 (scheduleOfILP sol)) ≤ colorChanges (downstreamSeq s0 acts) :=
    fun acts hacts ↦ by
      obtain ⟨hfeas', hcc_eq⟩ := isFeasibleILP_ilpOfSchedule c hacts
      exact Int.ofNat_le.mp (le_trans hcc_le ((hmin _ hfeas').trans hcc_eq.le))
  refine ⟨hcomp, hcc_min, fun acts hacts ↦ ?_⟩
  by_cases hN : 0 < N
  · have hd1 := cumReward_add_colorChanges_of_isCompleteEpisode hN c hcomp
    have hd2 := cumReward_add_colorChanges_of_isCompleteEpisode hN c hacts
    have hle_int :
        (colorChanges (downstreamSeq s0 (scheduleOfILP sol)) : ℤ) ≤
          (colorChanges (downstreamSeq s0 acts) : ℤ) :=
      Int.ofNat_le.mpr (hcc_min acts hacts)
    linarith
  · have hlen1 := length_eq_two_mul_of_isCompleteEpisode c hcomp
    have hlen2 := length_eq_two_mul_of_isCompleteEpisode c hacts
    have h0_1 : (scheduleOfILP sol).length = 0 := by omega
    have h0_2 : acts.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp h0_1, List.length_eq_zero_iff.mp h0_2]

/-- Whenever `0 < L` and `0 < W`, `IsFeasibleILP c` is inhabited. -/
theorem exists_isFeasibleILP_of_pos {C L W N : ℕ} (hL : 0 < L) (hW : 0 < W)
    (c : Fin N → Fin C) :
    ∃ sol : PaintShopILP C L W N, IsFeasibleILP c sol := by
  obtain ⟨acts, hacts⟩ := exists_isCompleteEpisode_initState (C := C) hL hW c
  exact ⟨ilpOfSchedule C L W N c acts, (isFeasibleILP_ilpOfSchedule c hacts).1⟩

end Papers.arxiv_2504_02644
