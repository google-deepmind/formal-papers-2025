module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Ceccarello, Andrea Pietracaprina,
   Geppino Pucci, Francesco VisonÃ, "Fair Center Clustering in Sliding Windows",
   arXiv:2503.05260, https://arxiv.org/abs/2503.05260. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05260.CoresetAndSequential
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Sliding-Window Fair Center Algorithms (`Update`, `Cleanup`, `Query`)

Formalizes Algorithms 1 (`Update`), 2 (`Cleanup`), and 3 (`Query`) from Section 3.1
(`sec-algorithm`) of Ceccarello, Pietracaprina, Pucci, and Visonà,
*"Fair Center Clustering in Sliding Windows"* (`arXiv:2503.05260`), together with exact
operation-counting cost functions directly tracking the loops executed by `Update` and `Query`.

## Main definitions

* `Papers.arxiv_2503_05260.GuessState`: per-guess data structure maintaining `AV_γ`, `RV_γ`,
  `repV_γ`, `A_γ`, `R_γ`, and `repsC_γ`.
* `Papers.arxiv_2503_05260.cleanupState`: Algorithm 2 (`Cleanup`).
* `Papers.arxiv_2503_05260.expireState`, `updateValidationStep`, `updateCoresetStep`,
  `updateGuessStep`, and `runGuess`: Algorithm 1 (`Update`) for a single guess `γ`.
* `Papers.arxiv_2503_05260.queryGreedyCluster`, `querySelectExp`, and `querySolution`:
  Algorithm 3 (`Query`) iterating over increasing `γ ∈ Γ`.

## Main results

* `updateGuessStep_cost_le`: exact linear-in-memory bound on `updateGuessStep`'s step count.
* `queryGreedyCluster_pairwise`, `queryGreedyCluster_subset`, `queryGreedyCluster_cost_le`,
  `queryGreedyCluster_card_le_one`: correctness and `O(k^2)` comparison count of the greedy loop
  inside `Query`.
* `querySelectExp_spec` and `querySelectExp_cost_le`: soundness and cost bound for guess
  selection in `Query`.
-/

public section

namespace Papers.arxiv_2503_05260

/-! ### Per-guess data structure and Algorithm 2 (`Cleanup`) -/

/-- Per-guess state maintained by Algorithms 1–3 for a fixed radius guess `γ ∈ Γ`.
Arrival events are indexed by their positive arrival timestamps `ℕ`. -/
@[ext] structure GuessState where
  /-- Active `v`-attractors `AV_γ`. -/
  av : Finset ℕ
  /-- Active `v`-representatives `RV_γ` (including surviving orphans of expired/evicted
  `v`-attractors). -/
  rv : Finset ℕ
  /-- Current `v`-representative `repV_γ(v)` for each active `v`-attractor `v ∈ av`. -/
  repV : ℕ → Option ℕ
  /-- Active `c`-attractors `A_γ`. -/
  a : Finset ℕ
  /-- Active `c`-representatives `R_γ` (including surviving orphans `O_γ`). -/
  r : Finset ℕ
  /-- Current `c`-representative set `repsC_γ(a)` for each active `c`-attractor `a ∈ a`. -/
  repsC : ℕ → Finset ℕ

attribute [nolint defsWithUnderscore]
  GuessState.av GuessState.rv GuessState.repV GuessState.a GuessState.r GuessState.repsC

namespace GuessState

/-- Initial empty state at time `t = 0`. -/
@[expose, nolint defsWithUnderscore] def empty : GuessState where
  av := ∅
  rv := ∅
  repV := fun _ ↦ none
  a := ∅
  r := ∅
  repsC := fun _ ↦ ∅

/-- Number of points stored in the four sets `AV_γ`, `RV_γ`, `A_γ`, `R_γ` for a single guess. -/
@[expose, nolint defsWithUnderscore] def memSize (st : GuessState) : ℕ :=
  st.av.card + st.rv.card + st.a.card + st.r.card

/-- `GuessState.empty` has no active `v`-attractors. -/
@[simp] theorem empty_av : empty.av = ∅ := rfl

/-- `GuessState.empty` has no `v`-representatives. -/
@[simp] theorem empty_rv : empty.rv = ∅ := rfl

/-- `GuessState.empty` has no `v`-representative pointers. -/
@[simp] theorem empty_repV (v : ℕ) : empty.repV v = none := rfl

/-- `GuessState.empty` has no active `c`-attractors. -/
@[simp] theorem empty_a : empty.a = ∅ := rfl

/-- `GuessState.empty` has no `c`-representatives. -/
@[simp] theorem empty_r : empty.r = ∅ := rfl

/-- `GuessState.empty` has empty `c`-representative sets. -/
@[simp] theorem empty_repsC (a : ℕ) : empty.repsC a = ∅ := rfl

/-- Cardinality-sum expansion of `GuessState.memSize`. -/
theorem memSize_eq_card_sum (st : GuessState) :
    st.memSize = st.av.card + st.rv.card + st.a.card + st.r.card := rfl

/-- The coreset representative set `r` has size at most `memSize`. -/
theorem card_r_le_memSize (st : GuessState) : st.r.card ≤ st.memSize :=
  Nat.le_add_left _ _

end GuessState

/-- Result of executing Algorithm 1 (`Update`) for a single guess `γ` at arrival time `t`. -/
structure UpdateStepResult where
  /-- Updated per-guess state after processing arrival `t`. -/
  state : GuessState
  /-- Assigned `v`-attractor `ψ_γ(t)` (analysis-only, not stored in `GuessState`). -/
  psiVal : ℕ
  /-- Assigned `c`-attractor `φ_γ(t)` (analysis-only, not stored in `GuessState`). -/
  phiVal : ℕ
  /-- Exact count of elementary set scans and distance/TTL comparisons executed in this step. -/
  stepCost : ℕ

attribute [nolint defsWithUnderscore]
  UpdateStepResult.state UpdateStepResult.psiVal UpdateStepResult.phiVal UpdateStepResult.stepCost

/-- **Algorithm 2 (`Cleanup`)**: if `|AV_γ| = k + 2`, evicts the oldest `v`-attractor
`v_old = argmin TTL` (equivalently `min'`); then if `|AV_γ| = k + 1`, removes all points with
timestamp `< min AV_γ` (equivalently `TTL < t_min`) from `A_γ`, `RV_γ`, `R_γ`, and `repsC_γ`.
Returns the cleaned state and exact scan cost. -/
@[nolint defsWithUnderscore]
def cleanupState (k : ℕ) (st : GuessState) : GuessState × ℕ :=
  let step1 :=
    if h2 : st.av.card = k + 2 then
      have hne : st.av.Nonempty := Finset.card_pos.mp (by omega)
      let vOld := st.av.min' hne
      ({ st with
          av := st.av.erase vOld
          repV := Function.update st.repV vOld none }, st.av.card)
    else
      (st, 0)
  let st1 := step1.1
  let c1 := step1.2
  if h1 : st1.av.card = k + 1 then
    have hne : st1.av.Nonempty := Finset.card_pos.mp (by omega)
    let tMin := st1.av.min' hne
    let st2 : GuessState :=
      { av := st1.av
        rv := st1.rv.filter fun q ↦ tMin ≤ q
        repV := st1.repV
        a := st1.a.filter fun q ↦ tMin ≤ q
        r := st1.r.filter fun q ↦ tMin ≤ q
        repsC := fun u ↦ if tMin ≤ u then (st1.repsC u).filter fun q ↦ tMin ≤ q else ∅ }
    (st2, c1 + st1.av.card + st1.a.card + st1.rv.card + st1.r.card)
  else
    (st1, c1)

/-- Elementary expiration pass (Algorithm 1, Line 313): removes the expired timestamp
`x = expiredPoint n t` from `AV_γ`, `A_γ`, `RV_γ`, `R_γ`, `repV_γ`, and `repsC_γ`. -/
@[nolint defsWithUnderscore]
def expireState (n t : ℕ) (st : GuessState) : GuessState × ℕ :=
  let x := expiredPoint n t
  let st' : GuessState :=
    { av := st.av.erase x
      rv := st.rv.erase x
      repV := fun v ↦
        if v = x then none
        else match st.repV v with
          | some u => if u = x then none else some u
          | none => none
      a := st.a.erase x
      r := st.r.erase x
      repsC := fun u ↦ if u = x then ∅ else (st.repsC u).erase x }
  (st', st.av.card + st.rv.card + st.a.card + st.r.card)

/-- Deterministic selection of `argmin_{a ∈ eSet} |repsC_γ^i(a)|` (Algorithm 1, Line 340): picks
the oldest element of `eSet` attaining the minimum color-`i` representative count. -/
@[nolint defsWithUnderscore]
noncomputable def pickMinColorAttractor {ι : Type*} (col : ℕ → ι) (repsC : ℕ → Finset ℕ)
    (eSet : Finset ℕ) (hE : eSet.Nonempty) (i : ι) : ℕ := by
  classical
  let sz : ℕ → ℕ := fun a ↦ ((repsC a).filter fun q ↦ col q = i).card
  let m := (eSet.image sz).min' (hE.image sz)
  have hminNe : (eSet.filter fun a ↦ sz a = m).Nonempty := by
    obtain ⟨a, haE, haEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hE.image sz))
    exact ⟨a, Finset.mem_filter.mpr ⟨haE, haEq⟩⟩
  exact (eSet.filter fun a ↦ sz a = m).min' hminNe

/-- `pickMinColorAttractor` belongs to `eSet` and minimizes the color-`i` representative count. -/
theorem pickMinColorAttractor_spec {ι : Type*} [DecidableEq ι] (col : ℕ → ι)
    (repsC : ℕ → Finset ℕ) (eSet : Finset ℕ) (hE : eSet.Nonempty) (i : ι) :
    let a := pickMinColorAttractor col repsC eSet hE i
    a ∈ eSet ∧
      ∀ b ∈ eSet, ((repsC a).filter fun q ↦ col q = i).card ≤
        ((repsC b).filter fun q ↦ col q = i).card := by
  dsimp only [pickMinColorAttractor]
  set sz : ℕ → ℕ := fun a ↦ @Finset.card ℕ (@Finset.filter ℕ (fun q ↦ col q = i)
    (fun q ↦ Classical.propDecidable _) (repsC a))
  have hsz_eq : ∀ a, ((repsC a).filter fun q ↦ col q = i).card = sz a := fun a ↦
    congrArg Finset.card (by ext q; simp)
  set m := (eSet.image sz).min' (hE.image sz)
  have hmem := Finset.min'_mem (eSet.filter fun a ↦ sz a = m)
    (by
      obtain ⟨a, haE, haEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hE.image sz))
      exact ⟨a, Finset.mem_filter.mpr ⟨haE, haEq⟩⟩)
  obtain ⟨haE, haEq⟩ := Finset.mem_filter.mp hmem
  refine ⟨haE, fun b hbE ↦ ?_⟩
  rw [hsz_eq, hsz_eq]
  exact haEq.le.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem sz hbE))

/-- Stage 2 of Algorithm 1 (`Update`, Lines 316, 320–330): assigns `t` to a `v`-attractor
`ψ_γ(t)` and updates `AV_γ`, `RV_γ`, `repV_γ` (calling `cleanupState` when `EV = ∅`).
Returns `(nextState, psiVal, stageCost)`. -/
@[nolint defsWithUnderscore]
noncomputable def updateValidationStep (d : ℕ → ℕ → ℝ) (k : ℕ) (γ : ℝ)
    (st1 : GuessState) (t : ℕ) : GuessState × ℕ × ℕ := by
  classical
  let ev := st1.av.filter fun v ↦ d t v ≤ 2 * γ
  exact if hEV : ev.Nonempty then
    let v := ev.min' hEV
    let rvBase := match st1.repV v with
      | some old => st1.rv.erase old
      | none => st1.rv
    ({ st1 with
        rv := insert t rvBase
        repV := Function.update st1.repV v (some t) }, v, st1.av.card + 1)
  else
    let stAdd : GuessState :=
      { st1 with
          av := insert t st1.av
          rv := insert t st1.rv
          repV := Function.update st1.repV t (some t) }
    let clRes := cleanupState k stAdd
    (clRes.1, t, st1.av.card + 1 + clRes.2)

/-- Stage 3 of Algorithm 1 (`Update`, Lines 333–352; prose Lines 382–391): assigns `t` to a
`c`-attractor `φ_γ(t)` via `argmin_{a ∈ E} |repsC_γ^i(a)|` and updates `A_γ`, `R_γ`, `repsC_γ`.
Returns `(nextState, phiVal, stageCost)`. -/
@[nolint defsWithUnderscore]
noncomputable def updateCoresetStep {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (δ γ : ℝ) (st2 : GuessState) (t : ℕ) : GuessState × ℕ × ℕ := by
  classical
  let eSet := st2.a.filter fun a ↦ d t a ≤ δ * γ / 2
  let i := col t
  exact if hE : eSet.Nonempty then
    let aStar := pickMinColorAttractor col st2.repsC eSet hE i
    let newReps := insert t (st2.repsC aStar)
    let colorBucket := newReps.filter fun q ↦ col q = i
    if hOv : cap i < colorBucket.card then
      have hBne : colorBucket.Nonempty := Finset.card_pos.mp (by omega)
      let oRem := colorBucket.min' hBne
      ({ st2 with
          r := (insert t st2.r).erase oRem
          repsC := Function.update st2.repsC aStar (newReps.erase oRem) },
        aStar, st2.a.card + eSet.card + colorBucket.card)
    else
      ({ st2 with
          r := insert t st2.r
          repsC := Function.update st2.repsC aStar newReps },
        aStar, st2.a.card + eSet.card + colorBucket.card)
  else
    ({ st2 with
        a := insert t st2.a
        r := insert t st2.r
        repsC := Function.update st2.repsC t {t} },
      t, st2.a.card + 1)

/-- **Algorithm 1 (`Update`)** for a single guess `γ` upon arrival of point `t`:
composes `expireState`, `updateValidationStep`, and `updateCoresetStep`. -/
@[nolint defsWithUnderscore]
noncomputable def updateGuessStep {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (δ γ : ℝ) (st : GuessState) (t : ℕ) : UpdateStepResult :=
  let expRes := expireState n t st
  let valRes := updateValidationStep d k γ expRes.1 t
  let corRes := updateCoresetStep d col cap δ γ valRes.1 t
  { state := corRes.1
    psiVal := valRes.2.1
    phiVal := corRes.2.1
    stepCost := expRes.2 + valRes.2.2 + corRes.2.2 }

/-- State of a single guess `γ` after processing arrivals `1, 2, ..., t`. -/
@[nolint defsWithUnderscore]
noncomputable def runGuess {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (δ γ : ℝ) : ℕ → GuessState
  | 0 => GuessState.empty
  | t + 1 => (updateGuessStep d col cap n k δ γ (runGuess d col cap n k δ γ t) (t + 1)).state

/-- Analysis-only `v`-attractor assignment `ψ_γ(s)` computed upon arrival `s ≥ 1`. -/
@[nolint defsWithUnderscore]
noncomputable def psiAt {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (δ γ : ℝ) (s : ℕ) : ℕ :=
  (updateGuessStep d col cap n k δ γ (runGuess d col cap n k δ γ (s - 1)) s).psiVal

/-- Analysis-only `c`-attractor assignment `φ_γ(s)` computed upon arrival `s ≥ 1`. -/
@[nolint defsWithUnderscore]
noncomputable def phiAt {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (δ γ : ℝ) (s : ℕ) : ℕ :=
  (updateGuessStep d col cap n k δ γ (runGuess d col cap n k δ γ (s - 1)) s).phiVal

/-- Step cost of `Update` on a single guess `γ` at arrival time `t ≥ 1`. -/
@[nolint defsWithUnderscore]
noncomputable def updateGuessCostAt {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (δ γ : ℝ) (t : ℕ) : ℕ :=
  (updateGuessStep d col cap n k δ γ (runGuess d col cap n k δ γ (t - 1)) t).stepCost

/-- Exact step equations for `runGuess`, `psiAt`, `phiAt`, `expireState`, `cleanupState`,
`updateValidationStep`, and `updateCoresetStep`. -/
@[simp] theorem runGuess_zero {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (δ γ : ℝ) :
    runGuess d col cap n k δ γ 0 = GuessState.empty := by rfl

/-- One-step recurrence for `runGuess`. -/
theorem runGuess_succ {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (δ γ : ℝ) (t : ℕ) :
    runGuess d col cap n k δ γ (t + 1) =
      (updateCoresetStep d col cap δ γ
        (updateValidationStep d k γ
          (expireState n (t + 1) (runGuess d col cap n k δ γ t)).1 (t + 1)).1 (t + 1)).1 := by rfl

/-- Characterization of `psiAt` at `t + 1`. -/
theorem psiAt_succ {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (δ γ : ℝ) (t : ℕ) :
    psiAt d col cap n k δ γ (t + 1) =
      (updateValidationStep d k γ
        (expireState n (t + 1) (runGuess d col cap n k δ γ t)).1 (t + 1)).2.1 := by rfl

/-- Characterization of `phiAt` at `t + 1`. -/
theorem phiAt_succ {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (δ γ : ℝ) (t : ℕ) :
    phiAt d col cap n k δ γ (t + 1) =
      (updateCoresetStep d col cap δ γ
        (updateValidationStep d k γ
          (expireState n (t + 1) (runGuess d col cap n k δ γ t)).1 (t + 1)).1 (t + 1)).2.1 := by
  rfl

/-- Characterization of `updateGuessCostAt` at `t + 1`. -/
theorem updateGuessCostAt_succ {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (δ γ : ℝ) (t : ℕ) :
    updateGuessCostAt d col cap n k δ γ (t + 1) =
      (updateGuessStep d col cap n k δ γ (runGuess d col cap n k δ γ t) (t + 1)).stepCost := by
  rfl

/-- Fieldwise equations for `expireState`. -/
theorem expireState_fields (n t : ℕ) (st : GuessState) :
    let x := expiredPoint n t
    (expireState n t st).1.av = st.av.erase x ∧
    (expireState n t st).1.rv = st.rv.erase x ∧
    (expireState n t st).1.a = st.a.erase x ∧
    (expireState n t st).1.r = st.r.erase x ∧
    (∀ v, (expireState n t st).1.repV v =
      if v = x then none
      else match st.repV v with
        | some u => if u = x then none else some u
        | none => none) ∧
    (∀ u, (expireState n t st).1.repsC u = if u = x then ∅ else (st.repsC u).erase x) := by
  exact ⟨rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `updateCoresetStep` leaves `av`, `rv`, and `repV` unchanged. -/
theorem updateCoresetStep_preserves_val {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι)
    (cap : ι → ℕ) (δ γ : ℝ) (st2 : GuessState) (t : ℕ) :
    (updateCoresetStep d col cap δ γ st2 t).1.av = st2.av ∧
    (updateCoresetStep d col cap δ γ st2 t).1.rv = st2.rv ∧
    (updateCoresetStep d col cap δ γ st2 t).1.repV = st2.repV := by
  classical
  simp only [updateCoresetStep]
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- Branch equation for `updateValidationStep` when `EV = {v ∈ st1.av | d t v ≤ 2γ}` is nonempty. -/
theorem updateValidationStep_of_nonempty (d : ℕ → ℕ → ℝ) (k : ℕ) (γ : ℝ)
    (st1 : GuessState) (t : ℕ)
    (hEV : @Finset.Nonempty ℕ (@Finset.filter ℕ (fun v ↦ d t v ≤ 2 * γ)
      (fun _ ↦ Classical.propDecidable _) st1.av)) :
    let ev := @Finset.filter ℕ (fun v ↦ d t v ≤ 2 * γ) (fun _ ↦ Classical.propDecidable _) st1.av
    let v := ev.min' hEV
    let rvBase := match st1.repV v with
      | some old => st1.rv.erase old
      | none => st1.rv
    (updateValidationStep d k γ st1 t).1 =
      { st1 with rv := insert t rvBase, repV := Function.update st1.repV v (some t) } ∧
    (updateValidationStep d k γ st1 t).2.1 = v := by
  simp only [updateValidationStep, hEV, ↓reduceDIte]
  exact ⟨rfl, trivial⟩

/-- Branch equation for `updateValidationStep` when `EV` is empty. -/
theorem updateValidationStep_of_empty (d : ℕ → ℕ → ℝ) (k : ℕ) (γ : ℝ)
    (st1 : GuessState) (t : ℕ)
    (hEV : ¬ @Finset.Nonempty ℕ (@Finset.filter ℕ (fun v ↦ d t v ≤ 2 * γ)
      (fun _ ↦ Classical.propDecidable _) st1.av)) :
    let stAdd : GuessState :=
      { st1 with
          av := insert t st1.av
          rv := insert t st1.rv
          repV := Function.update st1.repV t (some t) }
    (updateValidationStep d k γ st1 t).1 = (cleanupState k stAdd).1 ∧
    (updateValidationStep d k γ st1 t).2.1 = t := by
  simp only [updateValidationStep, hEV, ↓reduceDIte, and_self]

/-- Branch equations for `updateCoresetStep` when `E = {a ∈ st2.a | d t a ≤ δγ/2}` is nonempty. -/
theorem updateCoresetStep_of_nonempty {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (δ γ : ℝ) (st2 : GuessState) (t : ℕ)
    (hE : @Finset.Nonempty ℕ (@Finset.filter ℕ (fun a ↦ d t a ≤ δ * γ / 2)
      (fun _ ↦ Classical.propDecidable _) st2.a)) :
    let eSet := @Finset.filter ℕ (fun a ↦ d t a ≤ δ * γ / 2)
      (fun _ ↦ Classical.propDecidable _) st2.a
    let i := col t
    let aStar := pickMinColorAttractor col st2.repsC eSet hE i
    let newReps := insert t (st2.repsC aStar)
    let colorBucket := @Finset.filter ℕ (fun q ↦ col q = i)
      (fun _ ↦ Classical.propDecidable _) newReps
    (updateCoresetStep d col cap δ γ st2 t).2.1 = aStar ∧
    (updateCoresetStep d col cap δ γ st2 t).1.a = st2.a ∧
    (∀ hOv : cap i < colorBucket.card,
      let oRem := colorBucket.min' (Finset.card_pos.mp (by omega))
      (updateCoresetStep d col cap δ γ st2 t).1.r = (insert t st2.r).erase oRem ∧
      (updateCoresetStep d col cap δ γ st2 t).1.repsC =
        Function.update st2.repsC aStar (newReps.erase oRem)) ∧
    (¬ cap i < colorBucket.card →
      (updateCoresetStep d col cap δ γ st2 t).1.r = insert t st2.r ∧
      (updateCoresetStep d col cap δ γ st2 t).1.repsC =
        Function.update st2.repsC aStar newReps) := by
  simp only [updateCoresetStep, hE, ↓reduceDIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · intro hOv
    simp only [hOv, ↓reduceDIte, and_self]
  · intro hOv
    simp only [hOv, ↓reduceDIte, and_self]

/-- Branch equation for `updateCoresetStep` when `E` is empty. -/
theorem updateCoresetStep_of_empty {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (δ γ : ℝ) (st2 : GuessState) (t : ℕ)
    (hE : ¬ @Finset.Nonempty ℕ (@Finset.filter ℕ (fun a ↦ d t a ≤ δ * γ / 2)
      (fun _ ↦ Classical.propDecidable _) st2.a)) :
    (updateCoresetStep d col cap δ γ st2 t).1 =
      { st2 with
          a := insert t st2.a
          r := insert t st2.r
          repsC := Function.update st2.repsC t {t} } ∧
    (updateCoresetStep d col cap δ γ st2 t).2.1 = t := by
  simp only [updateCoresetStep, hE, ↓reduceDIte, and_self]

/-- Branch characterization of `cleanupState k st` when `st.av.card ≤ k + 2`. -/
theorem cleanupState_cases (k : ℕ) (st : GuessState) :
    let step1 : GuessState :=
      if h2 : st.av.card = k + 2 then
        let vOld := st.av.min' (Finset.card_pos.mp (by omega))
        { st with av := st.av.erase vOld, repV := Function.update st.repV vOld none }
      else st
    (cleanupState k st).1 =
      if h1 : step1.av.card = k + 1 then
        let tMin := step1.av.min' (Finset.card_pos.mp (by omega))
        { av := step1.av
          rv := step1.rv.filter fun q ↦ tMin ≤ q
          repV := step1.repV
          a := step1.a.filter fun q ↦ tMin ≤ q
          r := step1.r.filter fun q ↦ tMin ≤ q
          repsC := fun u ↦ if tMin ≤ u then (step1.repsC u).filter fun q ↦ tMin ≤ q else ∅ }
      else step1 := by
  simp only [cleanupState]
  split_ifs <;> rfl

private theorem cleanupState_cost_and_sub (k : ℕ) (s : GuessState)
    (hs : ∀ a ∈ s.a, s.repsC a ⊆ s.r) :
    let res := cleanupState k s
    res.1.a.card ≤ s.a.card ∧ res.1.r.card ≤ s.r.card ∧
      (∀ a ∈ res.1.a, res.1.repsC a ⊆ res.1.r) ∧
      res.2 ≤ 2 * s.av.card + s.a.card + s.rv.card + s.r.card := by
  simp only [cleanupState]
  split_ifs with h2 h1
  · refine ⟨Finset.card_filter_le _ _, Finset.card_filter_le _ _, ?_, ?_⟩
    · intro a ha
      obtain ⟨haS, haMin⟩ := Finset.mem_filter.mp ha
      simp only [haMin, ↓reduceIte]
      exact Finset.filter_subset_filter _ (hs a haS)
    · dsimp only at h1 ⊢
      omega
  · refine ⟨le_rfl, le_rfl, hs, by dsimp only; omega⟩
  · refine ⟨Finset.card_filter_le _ _, Finset.card_filter_le _ _, ?_, by dsimp only; omega⟩
    intro a ha
    obtain ⟨haS, haMin⟩ := Finset.mem_filter.mp ha
    simp only [haMin, ↓reduceIte]
    exact Finset.filter_subset_filter _ (hs a haS)
  · exact ⟨le_rfl, le_rfl, hs, by dsimp only; omega⟩

private theorem updateValidationStep_cost_and_sub (d : ℕ → ℕ → ℝ) (k : ℕ) (γ : ℝ)
    (st1 : GuessState) (t : ℕ) (hreps1 : ∀ a ∈ st1.a, st1.repsC a ⊆ st1.r) :
    let res := updateValidationStep d k γ st1 t
    res.1.a.card ≤ st1.a.card ∧ res.1.r.card ≤ st1.r.card ∧
      (∀ a ∈ res.1.a, res.1.repsC a ⊆ res.1.r) ∧
      res.2.2 ≤ 3 * st1.memSize + 5 := by
  classical
  simp only [updateValidationStep]
  split_ifs with hEV
  · refine ⟨le_rfl, le_rfl, hreps1, ?_⟩
    simp only [GuessState.memSize]
    omega
  · have hcl := cleanupState_cost_and_sub k
      { st1 with
          av := insert t st1.av
          rv := insert t st1.rv
          repV := Function.update st1.repV t (some t) } hreps1
    have hav_ins : (insert t st1.av).card ≤ st1.av.card + 1 := Finset.card_insert_le _ _
    have hrv_ins : (insert t st1.rv).card ≤ st1.rv.card + 1 := Finset.card_insert_le _ _
    refine ⟨hcl.1, hcl.2.1, hcl.2.2.1, ?_⟩
    simp only [GuessState.memSize] at *
    omega

private theorem updateCoresetStep_cost_le {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (δ γ : ℝ) (st2 : GuessState) (t : ℕ) (hreps2 : ∀ a ∈ st2.a, st2.repsC a ⊆ st2.r) :
    (updateCoresetStep d col cap δ γ st2 t).2.2 ≤ 2 * st2.a.card + st2.r.card + 1 := by
  classical
  simp only [updateCoresetStep]
  split_ifs with hE hOv
  · have heCard : ({a ∈ st2.a | d t a ≤ δ * γ / 2}).card ≤ st2.a.card :=
      Finset.card_filter_le _ _
    have haMem := (pickMinColorAttractor_spec col st2.repsC _ hE (col t)).1
    have haInA : pickMinColorAttractor col st2.repsC _ hE (col t) ∈ st2.a :=
      (Finset.mem_filter.mp haMem).1
    have hsub := Finset.card_le_card (hreps2 _ haInA)
    have hbucket :
        ((insert t (st2.repsC (pickMinColorAttractor col st2.repsC _ hE (col t)))).filter
          fun q ↦ col q = col t).card ≤ st2.r.card + 1 :=
      (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans (by omega))
    dsimp only
    omega
  · have heCard : ({a ∈ st2.a | d t a ≤ δ * γ / 2}).card ≤ st2.a.card :=
      Finset.card_filter_le _ _
    have haMem := (pickMinColorAttractor_spec col st2.repsC _ hE (col t)).1
    have haInA : pickMinColorAttractor col st2.repsC _ hE (col t) ∈ st2.a :=
      (Finset.mem_filter.mp haMem).1
    have hsub := Finset.card_le_card (hreps2 _ haInA)
    have hbucket :
        ((insert t (st2.repsC (pickMinColorAttractor col st2.repsC _ hE (col t)))).filter
          fun q ↦ col q = col t).card ≤ st2.r.card + 1 :=
      (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans (by omega))
    dsimp only
    omega
  · dsimp only
    omega

/-- Exact linear-in-memory bound on `updateGuessStep`'s step cost when `repsC a ⊆ r` for all
active `a ∈ st.a`. -/
theorem updateGuessStep_cost_le {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (δ γ : ℝ) (st : GuessState) (t : ℕ)
    (hrepsSub : ∀ a ∈ st.a, st.repsC a ⊆ st.r) :
    (updateGuessStep d col cap n k δ γ st t).stepCost ≤ 6 * st.memSize + 6 := by
  let expRes := expireState n t st
  have hst1_mem : expRes.1.memSize ≤ st.memSize := by
    simp only [GuessState.memSize, expRes, expireState]
    have h1 : (st.av.erase (expiredPoint n t)).card ≤ st.av.card := Finset.card_erase_le
    have h2 : (st.rv.erase (expiredPoint n t)).card ≤ st.rv.card := Finset.card_erase_le
    have h3 : (st.a.erase (expiredPoint n t)).card ≤ st.a.card := Finset.card_erase_le
    have h4 : (st.r.erase (expiredPoint n t)).card ≤ st.r.card := Finset.card_erase_le
    omega
  have hreps1 : ∀ a ∈ expRes.1.a, expRes.1.repsC a ⊆ expRes.1.r := by
    intro a ha
    have ha_ne : a ≠ expiredPoint n t := (Finset.mem_erase.mp ha).1
    have ha_old : a ∈ st.a := (Finset.mem_erase.mp ha).2
    simp only [expRes, expireState, ha_ne, ↓reduceIte]
    exact Finset.erase_subset_erase _ (hrepsSub a ha_old)
  have hval := updateValidationStep_cost_and_sub d k γ expRes.1 t hreps1
  have hcor := updateCoresetStep_cost_le d col cap δ γ
    (updateValidationStep d k γ expRes.1 t).1 t hval.2.2.1
  have ha1 : expRes.1.a.card ≤ st.a.card := Finset.card_erase_le
  have hr1 : expRes.1.r.card ≤ st.r.card := Finset.card_erase_le
  change expRes.2 + (updateValidationStep d k γ expRes.1 t).2.2 +
      (updateCoresetStep d col cap δ γ (updateValidationStep d k γ expRes.1 t).1 t).2.2 ≤
    6 * st.memSize + 6
  have hcExp : expRes.2 = st.memSize := rfl
  simp only [GuessState.memSize] at *
  omega

/-! ### Algorithm 3 (`Query`) and greedy `2γ`-clustering loop -/

/-- Inner greedy `2γ`-clustering loop of Algorithm 3 (`Query`, Lines 402–409): traverses a list
of representatives, adding `q` to `C` whenever `C = ∅` or `d(q, C) > 2γ`, stopping early as soon
as `|C| > k`, and counting exact distance comparisons. -/
@[nolint defsWithUnderscore]
noncomputable def queryGreedyCluster (d : ℕ → ℕ → ℝ) (k : ℕ) (γ : ℝ) :
    List ℕ → Finset ℕ → Finset ℕ × ℕ
  | [], C => (C, 0)
  | q :: qs, C =>
    if k < C.card then (C, 0)
    else
      let costHere := C.card + 1
      let C' : Finset ℕ := by
        classical
        exact if C = ∅ ∨ ∀ c ∈ C, 2 * γ < d q c then insert q C else C
      if k < C'.card then (C', costHere)
      else
        let res := queryGreedyCluster d k γ qs C'
        (res.1, costHere + res.2)

/-- Every center output by `queryGreedyCluster` came from `C` or the input list `L`. -/
theorem queryGreedyCluster_subset {d : ℕ → ℕ → ℝ} {k : ℕ} {γ : ℝ} {L : List ℕ} {C : Finset ℕ}
    {x : ℕ} (hx : x ∈ (queryGreedyCluster d k γ L C).1) : x ∈ C ∨ x ∈ L := by
  induction L generalizing C with
  | nil => exact Or.inl hx
  | cons q qs ih =>
    simp only [queryGreedyCluster] at hx
    split_ifs at hx with h1 h2 h3
    · exact Or.inl hx
    · rcases Finset.mem_insert.mp hx with rfl | hxC
      · exact Or.inr List.mem_cons_self
      · exact Or.inl hxC
    · rcases ih hx with hxC' | hxqs
      · rcases Finset.mem_insert.mp hxC' with rfl | hxC
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hxC
      · exact Or.inr (List.mem_cons_of_mem q hxqs)
    · rcases ih hx with hxC | hxqs
      · exact Or.inl hxC
      · exact Or.inr (List.mem_cons_of_mem q hxqs)

/-- Distinct points in the output of `queryGreedyCluster` are pairwise farther than `2 * γ`
apart (assuming the same for the accumulator `C` and symmetry of `d`). -/
theorem queryGreedyCluster_pairwise {d : ℕ → ℕ → ℝ} (hsymm : ∀ x y, d x y = d y x)
    {k : ℕ} {γ : ℝ} {L : List ℕ} {C : Finset ℕ}
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * γ < d x y) :
    ∀ x ∈ (queryGreedyCluster d k γ L C).1, ∀ y ∈ (queryGreedyCluster d k γ L C).1,
      x ≠ y → 2 * γ < d x y := by
  have hins : ∀ (q : ℕ) (S : Finset ℕ),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * γ < d x y) →
      (S = ∅ ∨ ∀ c ∈ S, 2 * γ < d q c) →
      ∀ x ∈ insert q S, ∀ y ∈ insert q S, x ≠ y → 2 * γ < d x y := by
    intro q S hS hq x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxS <;>
      rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact absurd rfl hxy
    · rcases hq with rfl | hgt
      · simp at hyS
      · exact hgt y hyS
    · rcases hq with rfl | hgt
      · simp at hxS
      · rw [hsymm]; exact hgt x hxS
    · exact hS x hxS y hyS hxy
  induction L generalizing C with
  | nil => exact hC
  | cons q qs ih =>
    simp only [queryGreedyCluster]
    split_ifs with h1 h2 h3
    · exact hC
    · exact hins q C hC h2
    · exact ih (hins q C hC h2)
    · exact ih hC

/-- Exact comparison cost bound of `queryGreedyCluster`: at most `L.length * (k + 1)`. -/
theorem queryGreedyCluster_cost_le {d : ℕ → ℕ → ℝ} {k : ℕ} {γ : ℝ} (L : List ℕ) (C : Finset ℕ) :
    (queryGreedyCluster d k γ L C).2 ≤ L.length * (k + 1) := by
  induction L generalizing C with
  | nil => simp [queryGreedyCluster]
  | cons q qs ih =>
    simp only [queryGreedyCluster, List.length_cons]
    split_ifs with h1 h2 h3
    · omega
    · have : C.card ≤ k := Nat.le_of_not_lt h1
      nlinarith
    · have hC : C.card ≤ k := Nat.le_of_not_lt h1
      have hrec := ih (insert q C)
      nlinarith
    · have hC : C.card ≤ k := Nat.le_of_not_lt h1
      have hrec := ih C
      nlinarith

/-- If every pair of points in `L` is at distance `≤ 2 * γ`, `queryGreedyCluster` starting from
`∅` produces at most `1` center. -/
theorem queryGreedyCluster_card_le_one {d : ℕ → ℕ → ℝ} (hsymm : ∀ x y, d x y = d y x)
    {k : ℕ} {γ : ℝ} {L : List ℕ} (hbound : ∀ x ∈ L, ∀ y ∈ L, d x y ≤ 2 * γ) :
    (queryGreedyCluster d k γ L ∅).1.card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
  have hgt_dist := queryGreedyCluster_pairwise hsymm (by simp) x hx y hy hxy
  have hxL : x ∈ L := (queryGreedyCluster_subset hx).resolve_left (by simp)
  have hyL : y ∈ L := (queryGreedyCluster_subset hy).resolve_left (by simp)
  linarith [hbound x hxL y hyL]

/-- Guess selection loop of Algorithm 3 (`Query`, Lines 401–415): traverses a list of candidate
exponents `exps` in order, testing `|AV_γ| ≤ k` and `|queryGreedyCluster| ≤ k`, returning the
first passing exponent (if any) together with the total validation scan cost. -/
@[nolint defsWithUnderscore]
noncomputable def querySelectExp (d : ℕ → ℕ → ℝ) (k : ℕ) (β : ℝ) (stOf : ℤ → GuessState) :
    List ℤ → Option ℤ × ℕ
  | [] => (none, 0)
  | i :: is =>
    let st := stOf i
    if st.av.card ≤ k then
      let γ := guessVal β i
      let res := queryGreedyCluster d k γ (st.rv.sort (· ≤ ·)) ∅
      if res.1.card ≤ k then
        (some i, 1 + res.2)
      else
        let next := querySelectExp d k β stOf is
        (next.1, 1 + res.2 + next.2)
    else
      let next := querySelectExp d k β stOf is
      (next.1, 1 + next.2)

/-- Predicate asserting that guess exponent `i` passes the validation checks of `Query`. -/
@[nolint defsWithUnderscore]
def guessPassesQuery (d : ℕ → ℕ → ℝ) (k : ℕ) (β : ℝ) (stOf : ℤ → GuessState) (i : ℤ) : Prop :=
  (stOf i).av.card ≤ k ∧
    (queryGreedyCluster d k (guessVal β i) ((stOf i).rv.sort (· ≤ ·)) ∅).1.card ≤ k

/-- Characterization of `guessPassesQuery`. -/
theorem guessPassesQuery_iff {d : ℕ → ℕ → ℝ} {k : ℕ} {β : ℝ} {stOf : ℤ → GuessState} {i : ℤ} :
    guessPassesQuery d k β stOf i ↔
      (stOf i).av.card ≤ k ∧
      (queryGreedyCluster d k (guessVal β i) ((stOf i).rv.sort (· ≤ ·)) ∅).1.card ≤ k :=
  Iff.rfl

/-- Specification of `querySelectExp`:
if some `i ∈ exps` passes `guessPassesQuery`, `querySelectExp` returns `some iHat` with
`iHat ∈ exps`, `guessPassesQuery ... iHat`, and every earlier `j` before `iHat` in `exps`
fails `guessPassesQuery`. -/
theorem querySelectExp_spec {d : ℕ → ℕ → ℝ} {k : ℕ} {β : ℝ} {stOf : ℤ → GuessState}
    {exps : List ℤ} (hex : ∃ i ∈ exps, guessPassesQuery d k β stOf i) :
    ∃ iHat ∈ exps,
      (querySelectExp d k β stOf exps).1 = some iHat ∧
      guessPassesQuery d k β stOf iHat ∧
      ∀ j ∈ exps, (exps.Pairwise (· < ·)) → j < iHat → ¬ guessPassesQuery d k β stOf j := by
  induction exps with
  | nil =>
    obtain ⟨_, hi, _⟩ := hex
    simp at hi
  | cons i is ih =>
    simp only [querySelectExp]
    by_cases hav : (stOf i).av.card ≤ k
    · simp only [hav, ↓reduceIte]
      by_cases hC : (queryGreedyCluster d k (guessVal β i) ((stOf i).rv.sort (· ≤ ·)) ∅).1.card ≤ k
      · simp only [hC, ↓reduceIte]
        refine ⟨i, List.mem_cons_self, rfl, ⟨hav, hC⟩, fun j hj hpair hlt ↦ ?_⟩
        rcases List.mem_cons.mp hj with rfl | hjis
        · exact (lt_irrefl _ hlt).elim
        · have hgt := (List.pairwise_cons.mp hpair).1 j hjis
          omega
      · simp only [hC, ↓reduceIte]
        have hex' : ∃ j ∈ is, guessPassesQuery d k β stOf j := by
          obtain ⟨j, hj, hpass⟩ := hex
          rcases List.mem_cons.mp hj with rfl | hjis
          · exact absurd hpass.2 hC
          · exact ⟨j, hjis, hpass⟩
        obtain ⟨iHat, hiHat, hEq, hPass, hPrev⟩ := ih hex'
        refine ⟨iHat, List.mem_cons_of_mem i hiHat, hEq, hPass, fun j hj hpair hlt ↦ ?_⟩
        rcases List.mem_cons.mp hj with rfl | hjis
        · exact fun hp ↦ hC hp.2
        · exact hPrev j hjis (List.pairwise_cons.mp hpair).2 hlt
    · simp only [hav, ↓reduceIte]
      have hex' : ∃ j ∈ is, guessPassesQuery d k β stOf j := by
        obtain ⟨j, hj, hpass⟩ := hex
        rcases List.mem_cons.mp hj with rfl | hjis
        · exact absurd hpass.1 hav
        · exact ⟨j, hjis, hpass⟩
      obtain ⟨iHat, hiHat, hEq, hPass, hPrev⟩ := ih hex'
      refine ⟨iHat, List.mem_cons_of_mem i hiHat, hEq, hPass, fun j hj hpair hlt ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hjis
      · exact fun hp ↦ hav hp.1
      · exact hPrev j hjis (List.pairwise_cons.mp hpair).2 hlt

/-- Cost bound for `querySelectExp`: if every `i ∈ exps` has `|(stOf i).rv| ≤ M`, then the
selection cost is at most `exps.length * (1 + M * (k + 1))`. -/
theorem querySelectExp_cost_le {d : ℕ → ℕ → ℝ} {k M : ℕ} {β : ℝ} {stOf : ℤ → GuessState}
    {exps : List ℤ} (hM : ∀ i ∈ exps, (stOf i).rv.card ≤ M) :
    (querySelectExp d k β stOf exps).2 ≤ exps.length * (1 + M * (k + 1)) := by
  induction exps with
  | nil => simp [querySelectExp]
  | cons i is ih =>
    simp only [querySelectExp, List.length_cons]
    have hMi : (stOf i).rv.card ≤ M := hM i List.mem_cons_self
    have hrec := ih fun j hj ↦ hM j (List.mem_cons_of_mem i hj)
    have hgreed :
        (queryGreedyCluster d k (guessVal β i) ((stOf i).rv.sort (· ≤ ·)) ∅).2 ≤
          M * (k + 1) := by
      have h1 := queryGreedyCluster_cost_le (d := d) (k := k) (γ := guessVal β i)
        ((stOf i).rv.sort (· ≤ ·)) ∅
      rw [Finset.length_sort] at h1
      exact h1.trans (Nat.mul_le_mul_right (k + 1) hMi)
    split_ifs <;> nlinarith

/-- Full **Algorithm 3 (`Query`)**: selects the smallest passing guess `γ̂ ∈ Γ` via
`querySelectExp` and invokes the sequential fair center algorithm `alg` on `R_{γ̂}`. -/
@[nolint defsWithUnderscore]
noncomputable def querySolution (d : ℕ → ℕ → ℝ) (k : ℕ) (dmin dmax β : ℝ)
    (stOf : ℤ → GuessState) (alg : Finset ℕ → Finset ℕ) : Finset ℕ :=
  let exps := (guessExponents dmin dmax β).sort (· ≤ ·)
  match (querySelectExp d k β stOf exps).1 with
  | some iHat => alg (stOf iHat).r
  | none => ∅

/-- When `querySelectExp` selects `some iHat`, `querySolution` equals `alg (stOf iHat).r`. -/
theorem querySolution_eq_of_select {d : ℕ → ℕ → ℝ} {k : ℕ} {dmin dmax β : ℝ}
    {stOf : ℤ → GuessState} {alg : Finset ℕ → Finset ℕ} {iHat : ℤ}
    (h : (querySelectExp d k β stOf ((guessExponents dmin dmax β).sort (· ≤ ·))).1 = some iHat) :
    querySolution d k dmin dmax β stOf alg = alg (stOf iHat).r := by
  simp only [querySolution, h]

/-- Total operation cost of **Algorithm 3 (`Query`)**, parameterized by the sequential
algorithm's running-time bound `T_alg : ℕ → ℕ` evaluated on the actual coreset size `|R_{γ̂}|`. -/
@[nolint defsWithUnderscore]
noncomputable def queryTotalCost (d : ℕ → ℕ → ℝ) (k : ℕ) (dmin dmax β : ℝ)
    (stOf : ℤ → GuessState) (T_alg : ℕ → ℕ) : ℕ :=
  let exps := (guessExponents dmin dmax β).sort (· ≤ ·)
  let res := querySelectExp d k β stOf exps
  match res.1 with
  | some iHat => res.2 + T_alg (stOf iHat).r.card
  | none => res.2

/-- When `querySelectExp` selects `some iHat`, `queryTotalCost` splits into selection cost plus
`T_alg (stOf iHat).r.card`. -/
theorem queryTotalCost_eq_of_select {d : ℕ → ℕ → ℝ} {k : ℕ} {dmin dmax β : ℝ}
    {stOf : ℤ → GuessState} {T_alg : ℕ → ℕ} {iHat : ℤ}
    (h : (querySelectExp d k β stOf ((guessExponents dmin dmax β).sort (· ≤ ·))).1 = some iHat) :
    queryTotalCost d k dmin dmax β stOf T_alg =
      (querySelectExp d k β stOf ((guessExponents dmin dmax β).sort (· ≤ ·))).2 +
        T_alg (stOf iHat).r.card := by
  simp only [queryTotalCost, h]

/-- When `querySelectExp` returns `none`, `queryTotalCost` equals the selection scan cost. -/
theorem queryTotalCost_eq_of_none {d : ℕ → ℕ → ℝ} {k : ℕ} {dmin dmax β : ℝ}
    {stOf : ℤ → GuessState} {T_alg : ℕ → ℕ}
    (h : (querySelectExp d k β stOf ((guessExponents dmin dmax β).sort (· ≤ ·))).1 = none) :
    queryTotalCost d k dmin dmax β stOf T_alg =
      (querySelectExp d k β stOf ((guessExponents dmin dmax β).sort (· ≤ ·))).2 := by
  simp only [queryTotalCost, h]

/-- Total working memory across all guesses `γ ∈ Γ` at time `t`. -/
@[nolint defsWithUnderscore]
noncomputable def totalWorkingMemory {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (dmin dmax β δ : ℝ) (t : ℕ) : ℕ :=
  ∑ i ∈ guessExponents dmin dmax β,
    (runGuess d col cap n k δ (guessVal β i) t).memSize

/-- Sum expansion for `totalWorkingMemory`. -/
theorem totalWorkingMemory_eq_sum {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (dmin dmax β δ : ℝ) (t : ℕ) :
    totalWorkingMemory d col cap n k dmin dmax β δ t =
      ∑ i ∈ guessExponents dmin dmax β,
        (runGuess d col cap n k δ (guessVal β i) t).memSize := by rfl

/-- Total update step cost across all guesses `γ ∈ Γ` at arrival time `t ≥ 1`. -/
@[nolint defsWithUnderscore]
noncomputable def totalUpdateCost {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (dmin dmax β δ : ℝ) (t : ℕ) : ℕ :=
  ∑ i ∈ guessExponents dmin dmax β,
    updateGuessCostAt d col cap n k δ (guessVal β i) t

/-- Sum expansion for `totalUpdateCost`. -/
theorem totalUpdateCost_eq_sum {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (dmin dmax β δ : ℝ) (t : ℕ) :
    totalUpdateCost d col cap n k dmin dmax β δ t =
      ∑ i ∈ guessExponents dmin dmax β,
        updateGuessCostAt d col cap n k δ (guessVal β i) t := by rfl

end Papers.arxiv_2503_05260
