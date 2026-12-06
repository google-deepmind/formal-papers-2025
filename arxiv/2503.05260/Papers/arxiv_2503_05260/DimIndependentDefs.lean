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

public import Papers.arxiv_2503_05260.SpaceAndTime
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Dimensionality-Independent Variant: Definitions and Inductive Invariants

Defines the modified `Update'`, `Cleanup'`, and `Query'` procedures for Corollary 2 (`cor:gen`,
`main.tex:641-650`) of Ceccarello, Pietracaprina, Pucci, and Visonà, *"Fair Center Clustering in
Sliding Windows"* (`arXiv:2503.05260`), and proves their coupling with the original validation
state and their color-stratified top-`k_i` inductive invariant.

## Main definitions

* `DimIndepState`, `DimIndepStepResult`: per-guess working-memory state eliminating `A_γ`, `R_γ`,
  and `repsC_γ` while maintaining `rvLatest` (`≤ 2(k + 1)`) and color-stratified `rvFair` / `repsV`.
* `cleanupDimIndep`, `expireDimIndep`, `updateDimIndepStep`, `runDimIndep`, `dimIndepPsiAt`,
  `dimIndepUpdateCostAt`: modified `Update'` and `Cleanup'` procedures.
* `queryDimIndepSelectExp`, `queryDimIndepSolution`, `queryDimIndepTotalCost`,
  `totalDimIndepMemory`, `totalDimIndepUpdateCost`: modified `Query'` and aggregate space/time.
* `DimRelevant`, `DimFairInv`: relevance predicate and inductive invariant for `runDimIndep`.

## Main results

* `dimIndep_val_matches`: exact coupling between `runDimIndep` (`av`, `rvLatest`, `repVLatest`,
  `dimIndepPsiAt`) and `runGuess` (`av`, `rv`, `repV`, `psiAt`).
* `runDimIndep_fair_inv`: inductive top-`k_i`, relevance, and eviction-dominance invariant for
  `rvFair` and `repsV`.
* `dimIndep_stepCost_le`: exact linear-in-memory step cost bound `≤ 4 * memSize + 6`.
-/

public section

namespace Papers.arxiv_2503_05260

/-! ### Modified dimensionality-independent state and procedures -/

/-- Per-guess working-memory state for the dimensionality-independent variant (Corollary 2),
eliminating `A_γ`, `R_γ`, and `repsC_γ` while maintaining both `rvLatest` (`≤ 2(k + 1)` points
for `O(k^2)` greedy checks) and the color-stratified `rvFair` (`≤ 2 k (k + 1)` points). -/
structure DimIndepState where
  /-- Active validation attractors `AV_γ`. -/
  av : Finset ℕ
  /-- Single most recent representative per `v`-attractor (active or orphaned), for `O(k^2)`
  greedy validation checks in `Query'`. -/
  rvLatest : Finset ℕ
  /-- Pointer from each active `v ∈ av` to its latest representative in `rvLatest`. -/
  repVLatest : ℕ → Option ℕ
  /-- Color-stratified `v`-representatives `RV_γ` (union of `repsV v` over active and orphaned
  `v`-attractors), passed to the sequential fair center algorithm `alg`. -/
  rvFair : Finset ℕ
  /-- Active per-attractor color-stratified representative set `repsV_γ(v)`. -/
  repsV : ℕ → Finset ℕ

namespace DimIndepState

/-- Initial empty state at `t = 0`. -/
@[expose, nolint defsWithUnderscore] def empty : DimIndepState :=
  { av := ∅
    rvLatest := ∅
    repVLatest := fun _ ↦ none
    rvFair := ∅
    repsV := fun _ ↦ ∅ }

/-- Total number of stored timestamps in a single guess state. -/
@[expose, nolint defsWithUnderscore] def memSize (st : DimIndepState) : ℕ :=
  st.av.card + st.rvLatest.card + st.rvFair.card

/-- Cardinality-sum expansion of `DimIndepState.memSize`. -/
theorem memSize_eq_card_sum (st : DimIndepState) :
    st.memSize = st.av.card + st.rvLatest.card + st.rvFair.card := rfl

end DimIndepState

/-- Result of executing the modified `Update'` step for a single guess `γ` at arrival `t`. -/
structure DimIndepStepResult where
  /-- Updated per-guess state. -/
  state : DimIndepState
  /-- Assigned `v`-attractor `ψ_γ(t)`. -/
  psiVal : ℕ
  /-- Exact count of elementary scans and comparisons in this step. -/
  stepCost : ℕ

/-- Modified `Cleanup'` procedure for Corollary 2. -/
def cleanupDimIndep (k : ℕ) (st : DimIndepState) : DimIndepState × ℕ :=
  let step1 :=
    if h2 : st.av.card = k + 2 then
      have hne : st.av.Nonempty := Finset.card_pos.mp (by omega)
      let vOld := st.av.min' hne
      ({ st with
          av := st.av.erase vOld
          repVLatest := Function.update st.repVLatest vOld none
          repsV := Function.update st.repsV vOld ∅ }, st.av.card)
    else
      (st, 0)
  let st1 := step1.1
  let c1 := step1.2
  if h1 : st1.av.card = k + 1 then
    have hne : st1.av.Nonempty := Finset.card_pos.mp (by omega)
    let tMin := st1.av.min' hne
    let st2 : DimIndepState :=
      { av := st1.av
        rvLatest := st1.rvLatest.filter fun q ↦ tMin ≤ q
        repVLatest := st1.repVLatest
        rvFair := st1.rvFair.filter fun q ↦ tMin ≤ q
        repsV := fun u ↦ if tMin ≤ u then (st1.repsV u).filter fun q ↦ tMin ≤ q else ∅ }
    (st2, c1 + st1.av.card + st1.rvLatest.card + st1.rvFair.card)
  else
    (st1, c1)

/-- Elementary expiration pass for the dimensionality-independent variant. -/
def expireDimIndep (n t : ℕ) (st : DimIndepState) : DimIndepState × ℕ :=
  let x := expiredPoint n t
  let st' : DimIndepState :=
    { av := st.av.erase x
      rvLatest := st.rvLatest.erase x
      repVLatest := fun v ↦
        if v = x then none
        else match st.repVLatest v with
          | some u => if u = x then none else some u
          | none => none
      rvFair := st.rvFair.erase x
      repsV := fun u ↦ if u = x then ∅ else (st.repsV u).erase x }
  (st', st.av.card + st.rvLatest.card + st.rvFair.card)

/-- Modified `Update'` step for a single guess `γ` at arrival `t` (Corollary 2):
maintains `av`, `rvLatest`, and color-stratified `repsV`/`rvFair` with radius threshold `2γ`. -/
noncomputable def updateDimIndepStep {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (γ : ℝ) (st : DimIndepState) (t : ℕ) : DimIndepStepResult := by
  classical
  let expRes := expireDimIndep n t st
  let st1 := expRes.1
  let ev := st1.av.filter fun v ↦ d t v ≤ 2 * γ
  exact if hEV : ev.Nonempty then
    let v := ev.min' hEV
    let rvBase := match st1.repVLatest v with
      | some old => st1.rvLatest.erase old
      | none => st1.rvLatest
    let newReps := insert t (st1.repsV v)
    let i := col t
    let bucket := newReps.filter fun q ↦ col q = i
    if hOv : cap i < bucket.card then
      have hBne : bucket.Nonempty := Finset.card_pos.mp (by omega)
      let oRem := bucket.min' hBne
      { state :=
          { av := st1.av
            rvLatest := insert t rvBase
            repVLatest := Function.update st1.repVLatest v (some t)
            rvFair := (insert t st1.rvFair).erase oRem
            repsV := Function.update st1.repsV v (newReps.erase oRem) }
        psiVal := v
        stepCost := expRes.2 + st1.av.card + 1 + bucket.card }
    else
      { state :=
          { av := st1.av
            rvLatest := insert t rvBase
            repVLatest := Function.update st1.repVLatest v (some t)
            rvFair := insert t st1.rvFair
            repsV := Function.update st1.repsV v newReps }
        psiVal := v
        stepCost := expRes.2 + st1.av.card + 1 + bucket.card }
  else
    let stAdd : DimIndepState :=
      { av := insert t st1.av
        rvLatest := insert t st1.rvLatest
        repVLatest := Function.update st1.repVLatest t (some t)
        rvFair := insert t st1.rvFair
        repsV := Function.update st1.repsV t {t} }
    let clRes := cleanupDimIndep k stAdd
    { state := clRes.1
      psiVal := t
      stepCost := expRes.2 + st1.av.card + 1 + clRes.2 }

private lemma updateDimIndepStep_of_nonempty {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι)
    (cap : ι → ℕ) (n k : ℕ) (γ : ℝ) (st : DimIndepState) (t : ℕ)
    (hEV : (@Finset.filter ℕ (fun v ↦ d t v ≤ 2 * γ)
      (fun _ ↦ Classical.propDecidable _) (expireDimIndep n t st).1.av).Nonempty) :
    let st1 := (expireDimIndep n t st).1
    let v := (@Finset.filter ℕ (fun v ↦ d t v ≤ 2 * γ)
      (fun _ ↦ Classical.propDecidable _) st1.av).min' hEV
    let rvBase := match st1.repVLatest v with
      | some old => st1.rvLatest.erase old
      | none => st1.rvLatest
    let newReps := insert t (st1.repsV v)
    let bucket := @Finset.filter ℕ (fun q ↦ col q = col t)
      (fun _ ↦ Classical.propDecidable _) newReps
    (updateDimIndepStep d col cap n k γ st t).state.av = st1.av ∧
    (updateDimIndepStep d col cap n k γ st t).state.rvLatest = insert t rvBase ∧
    (updateDimIndepStep d col cap n k γ st t).state.repVLatest =
      Function.update st1.repVLatest v (some t) ∧
    (updateDimIndepStep d col cap n k γ st t).psiVal = v ∧
    (cap (col t) < bucket.card →
      ∃ hB : bucket.Nonempty,
        (updateDimIndepStep d col cap n k γ st t).state.rvFair =
          (insert t st1.rvFair).erase (bucket.min' hB) ∧
        (updateDimIndepStep d col cap n k γ st t).state.repsV =
          Function.update st1.repsV v (newReps.erase (bucket.min' hB))) ∧
    (¬ cap (col t) < bucket.card →
      (updateDimIndepStep d col cap n k γ st t).state.rvFair = insert t st1.rvFair ∧
      (updateDimIndepStep d col cap n k γ st t).state.repsV =
        Function.update st1.repsV v newReps) := by
  classical
  simp only [updateDimIndepStep, hEV, ↓reduceDIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · intro hOv
    refine ⟨Finset.card_pos.mp (by omega), ?_, ?_⟩ <;> simp only [hOv, ↓reduceDIte]
  · intro hNo; simp only [hNo, ↓reduceDIte, and_self]

private lemma updateDimIndepStep_of_empty {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι)
    (cap : ι → ℕ) (n k : ℕ) (γ : ℝ) (st : DimIndepState) (t : ℕ)
    (hEV : ¬ (@Finset.filter ℕ (fun v ↦ d t v ≤ 2 * γ)
      (fun _ ↦ Classical.propDecidable _) (expireDimIndep n t st).1.av).Nonempty) :
    let st1 := (expireDimIndep n t st).1
    let stAdd : DimIndepState :=
      { av := insert t st1.av
        rvLatest := insert t st1.rvLatest
        repVLatest := Function.update st1.repVLatest t (some t)
        rvFair := insert t st1.rvFair
        repsV := Function.update st1.repsV t {t} }
    (updateDimIndepStep d col cap n k γ st t).state = (cleanupDimIndep k stAdd).1 ∧
    (updateDimIndepStep d col cap n k γ st t).psiVal = t := by
  classical
  simp only [updateDimIndepStep, hEV, ↓reduceDIte, and_self]

/-- State of the dimensionality-independent algorithm for guess `γ` after `t` arrivals. -/
noncomputable def runDimIndep {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (γ : ℝ) : ℕ → DimIndepState
  | 0 => DimIndepState.empty
  | t + 1 => (updateDimIndepStep d col cap n k γ (runDimIndep d col cap n k γ t) (t + 1)).state

/-- Assigned `v`-attractor `ψ_γ(s)` in the dimensionality-independent algorithm at arrival `s`. -/
noncomputable def dimIndepPsiAt {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (γ : ℝ) (s : ℕ) : ℕ :=
  (updateDimIndepStep d col cap n k γ (runDimIndep d col cap n k γ (s - 1)) s).psiVal

/-- Single-guess step cost of `Update'` at arrival time `t ≥ 1`. -/
noncomputable def dimIndepUpdateCostAt {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (γ : ℝ) (t : ℕ) : ℕ :=
  (updateDimIndepStep d col cap n k γ (runDimIndep d col cap n k γ (t - 1)) t).stepCost

/-- Aggregate working memory of the dimensionality-independent algorithm across all guesses
`γ ∈ Γ` (with `β = ε`). -/
noncomputable def totalDimIndepMemory {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (dmin dmax ε : ℝ) (t : ℕ) : ℕ :=
  ∑ i ∈ guessExponents dmin dmax ε,
    (runDimIndep d col cap n k (guessVal ε i) t).memSize

/-- Sum expansion for `totalDimIndepMemory`. -/
theorem totalDimIndepMemory_eq_sum {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (dmin dmax ε : ℝ) (t : ℕ) :
    totalDimIndepMemory d col cap n k dmin dmax ε t =
      ∑ i ∈ guessExponents dmin dmax ε,
        (runDimIndep d col cap n k (guessVal ε i) t).memSize := by rfl

/-- Aggregate update cost of the dimensionality-independent algorithm across all guesses `γ ∈ Γ`. -/
noncomputable def totalDimIndepUpdateCost {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (dmin dmax ε : ℝ) (t : ℕ) : ℕ :=
  ∑ i ∈ guessExponents dmin dmax ε,
    dimIndepUpdateCostAt d col cap n k (guessVal ε i) t

/-- Sum expansion for `totalDimIndepUpdateCost`. -/
theorem totalDimIndepUpdateCost_eq_sum {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (dmin dmax ε : ℝ) (t : ℕ) :
    totalDimIndepUpdateCost d col cap n k dmin dmax ε t =
      ∑ i ∈ guessExponents dmin dmax ε,
        dimIndepUpdateCostAt d col cap n k (guessVal ε i) t := by rfl

/-- Characterization of `dimIndepUpdateCostAt` at `t + 1`. -/
theorem dimIndepUpdateCostAt_succ {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (γ : ℝ) (t : ℕ) :
    dimIndepUpdateCostAt d col cap n k γ (t + 1) =
      (updateDimIndepStep d col cap n k γ (runDimIndep d col cap n k γ t) (t + 1)).stepCost := by
  rfl

/-- Modified `Query'` guess-selection loop: runs the `2γ`-greedy check on `rvLatest` (`O(k^2)`
per guess). -/
noncomputable def queryDimIndepSelectExp (d : ℕ → ℕ → ℝ) (k : ℕ) (ε : ℝ)
    (stOf : ℤ → DimIndepState) : List ℤ → Option ℤ × ℕ
  | [] => (none, 0)
  | i :: is =>
    if (stOf i).av.card ≤ k then
      let res := queryGreedyCluster d k (guessVal ε i) ((stOf i).rvLatest.sort (· ≤ ·)) ∅
      if res.1.card ≤ k then (some i, 1 + res.2)
      else
        let recRes := queryDimIndepSelectExp d k ε stOf is
        (recRes.1, 1 + res.2 + recRes.2)
    else
      let recRes := queryDimIndepSelectExp d k ε stOf is
      (recRes.1, 1 + recRes.2)

/-- Modified `Query'` solution: selects `γ̂` via `queryDimIndepSelectExp` and applies `alg` to
`(stOf iHat).rvFair`. -/
noncomputable def queryDimIndepSolution (d : ℕ → ℕ → ℝ) (k : ℕ) (dmin dmax ε : ℝ)
    (stOf : ℤ → DimIndepState) (alg : Finset ℕ → Finset ℕ) : Finset ℕ :=
  let exps := (guessExponents dmin dmax ε).sort (· ≤ ·)
  match (queryDimIndepSelectExp d k ε stOf exps).1 with
  | some iHat => alg (stOf iHat).rvFair
  | none => ∅

/-- When `queryDimIndepSelectExp` selects `some iHat`, `queryDimIndepSolution` invokes `alg` on
`(stOf iHat).rvFair`. -/
theorem queryDimIndepSolution_eq_of_select {d : ℕ → ℕ → ℝ} {k : ℕ} {dmin dmax ε : ℝ}
    {stOf : ℤ → DimIndepState} {alg : Finset ℕ → Finset ℕ} {iHat : ℤ}
    (h : (queryDimIndepSelectExp d k ε stOf ((guessExponents dmin dmax ε).sort (· ≤ ·))).1 =
      some iHat) :
    queryDimIndepSolution d k dmin dmax ε stOf alg = alg (stOf iHat).rvFair := by
  simp only [queryDimIndepSolution, h]

/-- Total operation cost of modified `Query'`, parameterized by `T_alg : ℕ → ℕ`. -/
noncomputable def queryDimIndepTotalCost (d : ℕ → ℕ → ℝ) (k : ℕ) (dmin dmax ε : ℝ)
    (stOf : ℤ → DimIndepState) (T_alg : ℕ → ℕ) : ℕ :=
  let exps := (guessExponents dmin dmax ε).sort (· ≤ ·)
  let res := queryDimIndepSelectExp d k ε stOf exps
  match res.1 with
  | some iHat => res.2 + T_alg (stOf iHat).rvFair.card
  | none => res.2

/-- When `queryDimIndepSelectExp` selects `some iHat`, `queryDimIndepTotalCost` splits into
selection cost plus `T_alg (stOf iHat).rvFair.card`. -/
theorem queryDimIndepTotalCost_eq_of_select {d : ℕ → ℕ → ℝ} {k : ℕ} {dmin dmax ε : ℝ}
    {stOf : ℤ → DimIndepState} {T_alg : ℕ → ℕ} {iHat : ℤ}
    (h : (queryDimIndepSelectExp d k ε stOf ((guessExponents dmin dmax ε).sort (· ≤ ·))).1 =
      some iHat) :
    queryDimIndepTotalCost d k dmin dmax ε stOf T_alg =
      (queryDimIndepSelectExp d k ε stOf ((guessExponents dmin dmax ε).sort (· ≤ ·))).2 +
        T_alg (stOf iHat).rvFair.card := by
  simp only [queryDimIndepTotalCost, h]

/-- When `queryDimIndepSelectExp` returns `none`, `queryDimIndepTotalCost` equals the selection
scan cost. -/
theorem queryDimIndepTotalCost_eq_of_none {d : ℕ → ℕ → ℝ} {k : ℕ} {dmin dmax ε : ℝ}
    {stOf : ℤ → DimIndepState} {T_alg : ℕ → ℕ}
    (h : (queryDimIndepSelectExp d k ε stOf ((guessExponents dmin dmax ε).sort (· ≤ ·))).1 =
      none) :
    queryDimIndepTotalCost d k dmin dmax ε stOf T_alg =
      (queryDimIndepSelectExp d k ε stOf ((guessExponents dmin dmax ε).sort (· ≤ ·))).2 := by
  simp only [queryDimIndepTotalCost, h]

/-! ### Exact coupling with original validation state -/

/-- Exact coupling: `av`, `rvLatest`, `repVLatest`, and `dimIndepPsiAt` in `runDimIndep` agree
identically with `av`, `rv`, `repV`, and `psiAt` in `runGuess` (at `δ = 0`). -/
theorem dimIndep_val_matches {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (γ : ℝ) :
    ∀ t,
      (runDimIndep d col cap n k γ t).av = (runGuess d col cap n k 0 γ t).av ∧
      (runDimIndep d col cap n k γ t).rvLatest = (runGuess d col cap n k 0 γ t).rv ∧
      (runDimIndep d col cap n k γ t).repVLatest = (runGuess d col cap n k 0 γ t).repV ∧
      (∀ s, 1 ≤ s → s ≤ t →
        dimIndepPsiAt d col cap n k γ s = psiAt d col cap n k 0 γ s) := by
  classical
  intro t
  induction t with
  | zero =>
    refine ⟨by simp [runDimIndep, DimIndepState.empty], by simp [runDimIndep, DimIndepState.empty],
      by funext v; simp [runDimIndep, DimIndepState.empty], fun s h1 h0 ↦ by omega⟩
  | succ t ih =>
    obtain ⟨hav_ih, hrv_ih, hrep_ih, hpsi_ih⟩ := ih
    set dSt := runDimIndep d col cap n k γ t
    set gSt := runGuess d col cap n k 0 γ t
    set dExp := (expireDimIndep n (t + 1) dSt).1
    set gExp := (expireState n (t + 1) gSt).1
    have hexp_av : dExp.av = gExp.av := by
      rw [(expireState_fields n (t + 1) gSt).1]
      exact congrArg (fun S ↦ S.erase (expiredPoint n (t + 1))) hav_ih
    have hexp_rv : dExp.rvLatest = gExp.rv := by
      rw [(expireState_fields n (t + 1) gSt).2.1]
      exact congrArg (fun S ↦ S.erase (expiredPoint n (t + 1))) hrv_ih
    have hexp_rep : dExp.repVLatest = gExp.repV := by
      funext v
      rw [(expireState_fields n (t + 1) gSt).2.2.2.2.1 v]
      change (if v = expiredPoint n (t + 1) then none else match dSt.repVLatest v with
        | some u => if u = expiredPoint n (t + 1) then none else some u
        | none => none) = _
      rw [hrep_ih]
      cases gSt.repV v <;> split_ifs <;> rfl
    have hrun_g : (runGuess d col cap n k 0 γ (t + 1)).av =
        (updateValidationStep d k γ gExp (t + 1)).1.av ∧
        (runGuess d col cap n k 0 γ (t + 1)).rv =
        (updateValidationStep d k γ gExp (t + 1)).1.rv ∧
        (runGuess d col cap n k 0 γ (t + 1)).repV =
        (updateValidationStep d k γ gExp (t + 1)).1.repV := by
      rw [runGuess_succ]
      exact updateCoresetStep_preserves_val d col cap 0 γ _ (t + 1)
    have hpsi_g : psiAt d col cap n k 0 γ (t + 1) =
        (updateValidationStep d k γ gExp (t + 1)).2.1 := psiAt_succ d col cap n k 0 γ t
    have hstep_match :
        (updateDimIndepStep d col cap n k γ dSt (t + 1)).state.av =
          (updateValidationStep d k γ gExp (t + 1)).1.av ∧
        (updateDimIndepStep d col cap n k γ dSt (t + 1)).state.rvLatest =
          (updateValidationStep d k γ gExp (t + 1)).1.rv ∧
        (updateDimIndepStep d col cap n k γ dSt (t + 1)).state.repVLatest =
          (updateValidationStep d k γ gExp (t + 1)).1.repV ∧
        (updateDimIndepStep d col cap n k γ dSt (t + 1)).psiVal =
          (updateValidationStep d k γ gExp (t + 1)).2.1 := by
      have hev_eq : (@Finset.filter ℕ (fun v ↦ d (t + 1) v ≤ 2 * γ)
          (fun _ ↦ Classical.propDecidable _) dExp.av) =
          (@Finset.filter ℕ (fun v ↦ d (t + 1) v ≤ 2 * γ)
          (fun _ ↦ Classical.propDecidable _) gExp.av) := by rw [hexp_av]
      by_cases hEV : (@Finset.filter ℕ (fun v ↦ d (t + 1) v ≤ 2 * γ)
          (fun _ ↦ Classical.propDecidable _) gExp.av).Nonempty
      · have hEVd : (@Finset.filter ℕ (fun v ↦ d (t + 1) v ≤ 2 * γ)
            (fun _ ↦ Classical.propDecidable _) dExp.av).Nonempty := hev_eq.symm ▸ hEV
        obtain ⟨hg1, hg2⟩ := updateValidationStep_of_nonempty d k γ gExp (t + 1) hEV
        obtain ⟨hd1, hd2, hd3, hd4, _, _⟩ :=
          updateDimIndepStep_of_nonempty d col cap n k γ dSt (t + 1) hEVd
        have hv_eq : (@Finset.filter ℕ (fun v ↦ d (t + 1) v ≤ 2 * γ)
            (fun _ ↦ Classical.propDecidable _) dExp.av).min' hEVd =
            (@Finset.filter ℕ (fun v ↦ d (t + 1) v ≤ 2 * γ)
            (fun _ ↦ Classical.propDecidable _) gExp.av).min' hEV := by
          congr 1
        change (updateDimIndepStep d col cap n k γ dSt (t + 1)).state.av = dExp.av at hd1
        change (updateDimIndepStep d col cap n k γ dSt (t + 1)).state.rvLatest =
          insert (t + 1) (match dExp.repVLatest ((@Finset.filter ℕ (fun v ↦ d (t + 1) v ≤ 2 * γ)
            (fun _ ↦ Classical.propDecidable _) dExp.av).min' hEVd) with
            | some old => dExp.rvLatest.erase old
            | none => dExp.rvLatest) at hd2
        change (updateDimIndepStep d col cap n k γ dSt (t + 1)).state.repVLatest =
          Function.update dExp.repVLatest ((@Finset.filter ℕ (fun v ↦ d (t + 1) v ≤ 2 * γ)
            (fun _ ↦ Classical.propDecidable _) dExp.av).min' hEVd) (some (t + 1)) at hd3
        change (updateDimIndepStep d col cap n k γ dSt (t + 1)).psiVal =
          (@Finset.filter ℕ (fun v ↦ d (t + 1) v ≤ 2 * γ)
            (fun _ ↦ Classical.propDecidable _) dExp.av).min' hEVd at hd4
        rw [hd1, hd2, hd3, hd4, hg1, hg2]
        dsimp only
        refine ⟨hexp_av, ?_, ?_, hv_eq⟩
        · rw [hexp_rv, hexp_rep, hv_eq]
          cases gExp.repV _ <;> ext x <;> simp
        · simp only [hexp_rep, hv_eq]
      · have hEVd : ¬ (@Finset.filter ℕ (fun v ↦ d (t + 1) v ≤ 2 * γ)
            (fun _ ↦ Classical.propDecidable _) dExp.av).Nonempty := by rwa [hev_eq]
        obtain ⟨hg1, hg2⟩ := updateValidationStep_of_empty d k γ gExp (t + 1) hEV
        obtain ⟨hd1, hd2⟩ := updateDimIndepStep_of_empty d col cap n k γ dSt (t + 1) hEVd
        rw [hd1, hd2, hg1, hg2]
        let gAdd : GuessState :=
          { gExp with
              av := insert (t + 1) gExp.av
              rv := insert (t + 1) gExp.rv
              repV := Function.update gExp.repV (t + 1) (some (t + 1)) }
        let dAdd : DimIndepState :=
          { av := insert (t + 1) dExp.av
            rvLatest := insert (t + 1) dExp.rvLatest
            repVLatest := Function.update dExp.repVLatest (t + 1) (some (t + 1))
            rvFair := insert (t + 1) dExp.rvFair
            repsV := Function.update dExp.repsV (t + 1) {t + 1} }
        have hadd_av : dAdd.av = gAdd.av := congrArg (insert (t + 1)) hexp_av
        have hadd_rv : dAdd.rvLatest = gAdd.rv := congrArg (insert (t + 1)) hexp_rv
        have hadd_rep : dAdd.repVLatest = gAdd.repV :=
          congrArg (fun f ↦ Function.update f (t + 1) (some (t + 1))) hexp_rep
        change (cleanupDimIndep k dAdd).1.av = (cleanupState k gAdd).1.av ∧
          (cleanupDimIndep k dAdd).1.rvLatest = (cleanupState k gAdd).1.rv ∧
          (cleanupDimIndep k dAdd).1.repVLatest = (cleanupState k gAdd).1.repV ∧
          t + 1 = t + 1
        have hcl_g := cleanupState_cases k gAdd
        dsimp only at hcl_g
        rw [hcl_g]
        by_cases h2 : gAdd.av.card = k + 2
        · have h2d : dAdd.av.card = k + 2 := hadd_av.symm ▸ h2
          simp only [cleanupDimIndep, h2, h2d, ↓reduceDIte]
          have hne2g : gAdd.av.Nonempty := Finset.card_pos.mp (by omega)
          have hne2d : dAdd.av.Nonempty := Finset.card_pos.mp (by omega)
          have hmin2 : dAdd.av.min' hne2d = gAdd.av.min' hne2g := by congr 1
          have hc1g : (gAdd.av.erase (gAdd.av.min' hne2g)).card = k + 1 := by
            rw [Finset.card_erase_of_mem (Finset.min'_mem _ hne2g)]; omega
          have hc1d : (dAdd.av.erase (dAdd.av.min' hne2d)).card = k + 1 := by
            rw [Finset.card_erase_of_mem (Finset.min'_mem _ hne2d)]; omega
          simp only [hc1g, hc1d, ↓reduceDIte]
          have herase : dAdd.av.erase (dAdd.av.min' hne2d) =
              gAdd.av.erase (gAdd.av.min' hne2g) := by
            ext x; simp only [Finset.mem_erase, hadd_av]
          have hmin1 : (dAdd.av.erase (dAdd.av.min' hne2d)).min' (Finset.card_pos.mp (by omega)) =
              (gAdd.av.erase (gAdd.av.min' hne2g)).min' (Finset.card_pos.mp (by omega)) := by
            congr 1
          refine ⟨herase, ?_, ?_, trivial⟩
          · ext x; simp only [Finset.mem_filter, hadd_rv, hmin1]
          · rw [hadd_rep, hmin2]
        · have h2d : ¬ dAdd.av.card = k + 2 := fun h ↦ h2 (hadd_av ▸ h)
          simp only [cleanupDimIndep, h2, h2d, ↓reduceDIte]
          by_cases h1 : gAdd.av.card = k + 1
          · have h1d : dAdd.av.card = k + 1 := hadd_av.symm ▸ h1
            simp only [h1, h1d, ↓reduceDIte]
            have hmin1 : dAdd.av.min' (Finset.card_pos.mp (by omega)) =
                gAdd.av.min' (Finset.card_pos.mp (by omega)) := by congr 1
            refine ⟨hadd_av, ?_, hadd_rep, trivial⟩
            ext x; simp only [Finset.mem_filter, hadd_rv, hmin1]
          · have h1d : ¬ dAdd.av.card = k + 1 := fun h ↦ h1 (hadd_av ▸ h)
            simp only [h1, h1d, ↓reduceDIte]
            exact ⟨hadd_av, hadd_rv, hadd_rep, trivial⟩
    refine ⟨hstep_match.1.trans hrun_g.1.symm, hstep_match.2.1.trans hrun_g.2.1.symm,
      hstep_match.2.2.1.trans hrun_g.2.2.symm, fun s hs1 hst1 ↦ ?_⟩
    by_cases hs : s = t + 1
    · subst hs; exact hstep_match.2.2.2.trans hpsi_g.symm
    · exact hpsi_ih s hs1 (by omega)

/-- Specification of `queryDimIndepSelectExp` coupled to `guessPassesQuery` of `runGuess` at
`δ = 0`: if some `i ∈ exps` passes `guessPassesQuery`, `queryDimIndepSelectExp` returns
`some iHat` with `iHat ∈ exps`, passing `guessPassesQuery`, and minimal among passing indices. -/
theorem queryDimIndepSelectExp_spec {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (ε : ℝ) (t : ℕ) {exps : List ℤ}
    (hex : ∃ i ∈ exps,
      guessPassesQuery d k ε (fun j ↦ runGuess d col cap n k 0 (guessVal ε j) t) i) :
    let stOf : ℤ → DimIndepState := fun j ↦ runDimIndep d col cap n k (guessVal ε j) t
    let gStOf : ℤ → GuessState := fun j ↦ runGuess d col cap n k 0 (guessVal ε j) t
    ∃ iHat ∈ exps,
      (queryDimIndepSelectExp d k ε stOf exps).1 = some iHat ∧
      guessPassesQuery d k ε gStOf iHat ∧
      ∀ j ∈ exps, exps.Pairwise (· < ·) → j < iHat → ¬ guessPassesQuery d k ε gStOf j := by
  dsimp only
  induction exps with
  | nil =>
    obtain ⟨_, hi, _⟩ := hex
    simp at hi
  | cons i is ih =>
    have hm := dimIndep_val_matches d col cap n k (guessVal ε i) t
    simp only [queryDimIndepSelectExp, hm.1, hm.2.1]
    by_cases hav : (runGuess d col cap n k 0 (guessVal ε i) t).av.card ≤ k
    · simp only [hav, ↓reduceIte]
      by_cases hC : (queryGreedyCluster d k (guessVal ε i)
          ((runGuess d col cap n k 0 (guessVal ε i) t).rv.sort (· ≤ ·)) ∅).1.card ≤ k
      · simp only [hC, ↓reduceIte]
        refine ⟨i, List.mem_cons_self, rfl, guessPassesQuery_iff.mpr ⟨hav, hC⟩,
          fun j hj hpair hlt ↦ ?_⟩
        rcases List.mem_cons.mp hj with rfl | hjis
        · exact (lt_irrefl _ hlt).elim
        · have hgt := (List.pairwise_cons.mp hpair).1 j hjis; omega
      · simp only [hC, ↓reduceIte]
        have hex' : ∃ j ∈ is,
            guessPassesQuery d k ε (fun m ↦ runGuess d col cap n k 0 (guessVal ε m) t) j := by
          obtain ⟨j, hj, hpass⟩ := hex
          rcases List.mem_cons.mp hj with rfl | hjis
          · exact absurd (guessPassesQuery_iff.mp hpass).2 hC
          · exact ⟨j, hjis, hpass⟩
        obtain ⟨iHat, hiHat, hEq, hPass, hPrev⟩ := ih hex'
        refine ⟨iHat, List.mem_cons_of_mem i hiHat, hEq, hPass, fun j hj hpair hlt ↦ ?_⟩
        rcases List.mem_cons.mp hj with rfl | hjis
        · exact fun hp ↦ hC (guessPassesQuery_iff.mp hp).2
        · exact hPrev j hjis (List.pairwise_cons.mp hpair).2 hlt
    · simp only [hav, ↓reduceIte]
      have hex' : ∃ j ∈ is,
          guessPassesQuery d k ε (fun m ↦ runGuess d col cap n k 0 (guessVal ε m) t) j := by
        obtain ⟨j, hj, hpass⟩ := hex
        rcases List.mem_cons.mp hj with rfl | hjis
        · exact absurd (guessPassesQuery_iff.mp hpass).1 hav
        · exact ⟨j, hjis, hpass⟩
      obtain ⟨iHat, hiHat, hEq, hPass, hPrev⟩ := ih hex'
      refine ⟨iHat, List.mem_cons_of_mem i hiHat, hEq, hPass, fun j hj hpair hlt ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hjis
      · exact fun hp ↦ hav (guessPassesQuery_iff.mp hp).1
      · exact hPrev j hjis (List.pairwise_cons.mp hpair).2 hlt

/-- Cost bound for `queryDimIndepSelectExp`: if every `i ∈ exps` has `|(stOf i).rvLatest| ≤ M`,
then the selection cost is at most `exps.length * (1 + M * (k + 1))`. -/
theorem queryDimIndepSelectExp_cost_le {d : ℕ → ℕ → ℝ} {k M : ℕ} {ε : ℝ}
    {stOf : ℤ → DimIndepState} {exps : List ℤ}
    (hM : ∀ i ∈ exps, (stOf i).rvLatest.card ≤ M) :
    (queryDimIndepSelectExp d k ε stOf exps).2 ≤ exps.length * (1 + M * (k + 1)) := by
  induction exps with
  | nil => simp [queryDimIndepSelectExp]
  | cons i is ih =>
    simp only [queryDimIndepSelectExp, List.length_cons]
    have hMi : (stOf i).rvLatest.card ≤ M := hM i List.mem_cons_self
    have hrec := ih fun j hj ↦ hM j (List.mem_cons_of_mem i hj)
    have hgreed :
        (queryGreedyCluster d k (guessVal ε i) ((stOf i).rvLatest.sort (· ≤ ·)) ∅).2 ≤
          M * (k + 1) := by
      have h1 := queryGreedyCluster_cost_le (d := d) (k := k) (γ := guessVal ε i)
        ((stOf i).rvLatest.sort (· ≤ ·)) ∅
      rw [Finset.length_sort] at h1
      exact h1.trans (Nat.mul_le_mul_right (k + 1) hMi)
    split_ifs <;> nlinarith

/-- Linear-in-memory step cost bound for `updateDimIndepStep`: at most `4 * st.memSize + 6`. -/
theorem dimIndep_stepCost_le {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (γ : ℝ) (st : DimIndepState) (t : ℕ)
    (hrepsSub : ∀ v ∈ st.av, st.repsV v ⊆ st.rvFair) :
    (updateDimIndepStep d col cap n k γ st t).stepCost ≤ 4 * st.memSize + 6 := by
  classical
  simp only [updateDimIndepStep]
  have hexp_cost : (expireDimIndep n t st).2 = st.memSize := rfl
  have hexp_av : (expireDimIndep n t st).1.av.card ≤ st.av.card := Finset.card_erase_le
  have hexp_rvL : (expireDimIndep n t st).1.rvLatest.card ≤ st.rvLatest.card := Finset.card_erase_le
  have hexp_rvF : (expireDimIndep n t st).1.rvFair.card ≤ st.rvFair.card := Finset.card_erase_le
  split_ifs with hEV hOv
  · let v := (@Finset.filter ℕ (fun v ↦ d t v ≤ 2 * γ) (fun _ ↦ Classical.propDecidable _)
      (expireDimIndep n t st).1.av).min' hEV
    have hv_mem : v ∈ (expireDimIndep n t st).1.av :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hEV)).1
    have hv_old : v ∈ st.av := Finset.erase_subset _ _ hv_mem
    have hsub : (expireDimIndep n t st).1.repsV v ⊆ st.rvFair := by
      change (if v = expiredPoint n t then ∅ else (st.repsV v).erase (expiredPoint n t)) ⊆ st.rvFair
      split_ifs
      · exact Finset.empty_subset _
      · exact (Finset.erase_subset _ _).trans (hrepsSub v hv_old)
    have hbuck : (@Finset.filter ℕ (fun q ↦ col q = col t) (fun _ ↦ Classical.propDecidable _)
        (insert t ((expireDimIndep n t st).1.repsV v))).card ≤ st.rvFair.card + 1 :=
      (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_le_card hsub) 1))
    dsimp only [v] at hbuck; dsimp only; rw [hexp_cost]; simp only [DimIndepState.memSize] at *
    omega
  · let v := (@Finset.filter ℕ (fun v ↦ d t v ≤ 2 * γ) (fun _ ↦ Classical.propDecidable _)
      (expireDimIndep n t st).1.av).min' hEV
    have hv_mem : v ∈ (expireDimIndep n t st).1.av :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hEV)).1
    have hv_old : v ∈ st.av := Finset.erase_subset _ _ hv_mem
    have hsub : (expireDimIndep n t st).1.repsV v ⊆ st.rvFair := by
      change (if v = expiredPoint n t then ∅ else (st.repsV v).erase (expiredPoint n t)) ⊆ st.rvFair
      split_ifs
      · exact Finset.empty_subset _
      · exact (Finset.erase_subset _ _).trans (hrepsSub v hv_old)
    have hbuck : (@Finset.filter ℕ (fun q ↦ col q = col t) (fun _ ↦ Classical.propDecidable _)
        (insert t ((expireDimIndep n t st).1.repsV v))).card ≤ st.rvFair.card + 1 :=
      (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_le_card hsub) 1))
    dsimp only [v] at hbuck; dsimp only; rw [hexp_cost]; simp only [DimIndepState.memSize] at *
    omega
  · have hcl_cost : ∀ s : DimIndepState,
        (cleanupDimIndep k s).2 ≤ 2 * s.av.card + s.rvLatest.card + s.rvFair.card := by
      intro s
      simp only [cleanupDimIndep]
      split_ifs with h2 h1 h1'
      · have hne : s.av.Nonempty := Finset.card_pos.mp (by omega)
        have : (s.av.erase (s.av.min' hne)).card ≤ s.av.card := Finset.card_erase_le
        dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
    have hcl := hcl_cost
      { av := insert t (expireDimIndep n t st).1.av
        rvLatest := insert t (expireDimIndep n t st).1.rvLatest
        repVLatest := Function.update (expireDimIndep n t st).1.repVLatest t (some t)
        rvFair := insert t (expireDimIndep n t st).1.rvFair
        repsV := Function.update (expireDimIndep n t st).1.repsV t {t} }
    have hi1 : (insert t (expireDimIndep n t st).1.av).card ≤ st.av.card + 1 :=
      (Finset.card_insert_le _ _).trans (by omega)
    have hi2 : (insert t (expireDimIndep n t st).1.rvLatest).card ≤ st.rvLatest.card + 1 :=
      (Finset.card_insert_le _ _).trans (by omega)
    have hi3 : (insert t (expireDimIndep n t st).1.rvFair).card ≤ st.rvFair.card + 1 :=
      (Finset.card_insert_le _ _).trans (by omega)
    dsimp only at hcl ⊢
    rw [hexp_cost]; simp only [DimIndepState.memSize] at *; omega

/-! ### Color-stratified inductive invariant for `runDimIndep` -/

/-- Relevance predicate for `DimIndepState`. -/
def DimRelevant (k : ℕ) (st : DimIndepState) (n t q : ℕ) : Prop :=
  q ∈ window n t ∧ (st.av.card ≤ k ∨ ∃ v ∈ st.av, v ≤ q)

/-- Characterization of `DimRelevant`. -/
theorem dimRelevant_iff {k n t q : ℕ} {st : DimIndepState} :
    DimRelevant k st n t q ↔ q ∈ window n t ∧ (st.av.card ≤ k ∨ ∃ v ∈ st.av, v ≤ q) := by rfl

/-- Color-`i` subset of `S` assigned to `v`-attractor `v` by `dimIndepPsiAt`. -/
noncomputable def dimIndepColorBucket {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (γ : ℝ) (S : Finset ℕ) (v : ℕ) (i : ι) : Finset ℕ := by
  classical
  exact S.filter fun x ↦ dimIndepPsiAt d col cap n k γ x = v ∧ col x = i

/-- Membership characterization for `dimIndepColorBucket`. -/
theorem mem_dimIndepColorBucket {ι : Type*} {d : ℕ → ℕ → ℝ} {col : ℕ → ι} {cap : ι → ℕ}
    {n k : ℕ} {γ : ℝ} {S : Finset ℕ} {v x : ℕ} {i : ι} :
    x ∈ dimIndepColorBucket d col cap n k γ S v i ↔
      x ∈ S ∧ dimIndepPsiAt d col cap n k γ x = v ∧ col x = i := by
  classical
  simp [dimIndepColorBucket]

/-- Monotonicity of `dimIndepColorBucket` in the ground set `S`. -/
theorem dimIndepColorBucket_mono {ι : Type*} {d : ℕ → ℕ → ℝ} {col : ℕ → ι} {cap : ι → ℕ}
    {n k : ℕ} {γ : ℝ} {S₁ S₂ : Finset ℕ} {v : ℕ} {i : ι} (h : S₁ ⊆ S₂) :
    dimIndepColorBucket d col cap n k γ S₁ v i ⊆ dimIndepColorBucket d col cap n k γ S₂ v i := by
  intro x hx
  rw [mem_dimIndepColorBucket] at hx ⊢
  exact ⟨h hx.1, hx.2⟩

/-- Complete inductive invariant on `rvFair` and `repsV` maintained by `runDimIndep`. -/
structure DimFairInv {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (γ : ℝ) (t : ℕ) : Prop where
  /-- All color-stratified representatives lie in `W_t`. -/
  rvFair_sub : (runDimIndep d col cap n k γ t).rvFair ⊆ window n t
  /-- Every point in `rvFair` is relevant. -/
  rvFair_rel : ∀ q ∈ (runDimIndep d col cap n k γ t).rvFair,
    DimRelevant k (runDimIndep d col cap n k γ t) n t q
  /-- For active `v ∈ av`, `repsV v = {x ∈ rvFair | ψ x = v}`. -/
  repsV_eq : ∀ v ∈ (runDimIndep d col cap n k γ t).av, ∀ x,
    x ∈ (runDimIndep d col cap n k γ t).repsV v ↔
      x ∈ (runDimIndep d col cap n k γ t).rvFair ∧ dimIndepPsiAt d col cap n k γ x = v
  /-- Eviction dominance: evicted `v`-attractors are strictly older than every point in `rvFair`. -/
  av_evict_lt_fair : ∀ v, 1 ≤ v → v ≤ t → dimIndepPsiAt d col cap n k γ v = v →
    v ∉ (runDimIndep d col cap n k γ t).av →
    ∀ x ∈ (runDimIndep d col cap n k γ t).rvFair, v < x
  /-- Top-`k_i` invariant on `rvFair` for every `v`-attractor `v` and color `i`. -/
  rvFair_top_ki : ∀ v, 1 ≤ v → v ≤ t → ∀ i : ι,
    (dimIndepColorBucket d col cap n k γ (runDimIndep d col cap n k γ t).rvFair v i).card ≤
      cap i ∧
    (∀ x ∈ (runDimIndep d col cap n k γ t).rvFair,
      dimIndepPsiAt d col cap n k γ x = v → col x = i →
      ∀ y, DimRelevant k (runDimIndep d col cap n k γ t) n t y →
        dimIndepPsiAt d col cap n k γ y = v → col y = i → x ≤ y →
        y ∈ (runDimIndep d col cap n k γ t).rvFair) ∧
    ((dimIndepColorBucket d col cap n k γ (runDimIndep d col cap n k γ t).rvFair v i).card <
        cap i →
      ∀ y, DimRelevant k (runDimIndep d col cap n k γ t) n t y →
        dimIndepPsiAt d col cap n k γ y = v → col y = i →
        y ∈ (runDimIndep d col cap n k γ t).rvFair)

private lemma runDimIndep_fair_inv_nonempty {ι : Type*} {d : ℕ → ℕ → ℝ}
    (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n : ℕ} (hn : 0 < n) (k : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ)
    (ih : DimFairInv d col cap n k γ t)
    (hEV : (@Finset.filter ℕ (fun v ↦ d (t + 1) v ≤ 2 * γ)
      (fun _ ↦ Classical.propDecidable _)
      (expireDimIndep n (t + 1) (runDimIndep d col cap n k γ t)).1.av).Nonempty) :
    DimFairInv d col cap n k γ (t + 1) := by
  classical
  set st := runDimIndep d col cap n k γ t
  set st1 := (expireDimIndep n (t + 1) st).1
  set res := updateDimIndepStep d col cap n k γ st (t + 1)
  set st' := res.state
  have hrun : runDimIndep d col cap n k γ (t + 1) = st' := rfl
  have hpsi_t1 : dimIndepPsiAt d col cap n k γ (t + 1) = res.psiVal := rfl
  have hmatch := dimIndep_val_matches d col cap n k γ t
  have hmatch1 := dimIndep_val_matches d col cap n k γ (t + 1)
  have hinv_g := runGuess_invariant hself hsymm col cap hcap hn k le_rfl hγ t
  have hinv_g1 := runGuess_invariant hself hsymm col cap hcap hn k le_rfl hγ (t + 1)
  have hwin_t1 : t + 1 ∈ window n (t + 1) := self_mem_window hn (Nat.succ_pos t)
  have hsub_win : ∀ S ⊆ window n t, S.erase (expiredPoint n (t + 1)) ⊆ window n (t + 1) := by
    intro S hS q hq; rw [window_succ hn]
    exact Finset.mem_insert_of_mem (Finset.erase_subset_erase _ hS hq)
  have hav_sub : st.av ⊆ window n t := hmatch.1.symm ▸ hinv_g.av_sub
  have hav_card : st.av.card ≤ k + 1 := hmatch.1.symm ▸ hinv_g.av_card_le
  have hpsi_spec : ∀ s, 1 ≤ s → s ≤ t + 1 →
      1 ≤ dimIndepPsiAt d col cap n k γ s ∧ dimIndepPsiAt d col cap n k γ s ≤ s := by
    intro s hs1 hst1
    have hsp := hinv_g1.psi_spec s hs1 hst1
    rw [hmatch1.2.2.2 s hs1 hst1]; exact ⟨hsp.1, hsp.2.1⟩
  have hst1_av_def : st1.av = st.av.erase (expiredPoint n (t + 1)) := rfl
  have hst1_fair_sub : st1.rvFair ⊆ window n (t + 1) := hsub_win st.rvFair ih.rvFair_sub
  have hst1_repsV_eq : ∀ v ∈ st1.av, ∀ x, x ∈ st1.repsV v ↔
      x ∈ st1.rvFair ∧ dimIndepPsiAt d col cap n k γ x = v := by
    intro v hv x
    obtain ⟨hv_ne, hv_old⟩ := Finset.mem_erase.mp hv
    have hih : x ∈ st.repsV v ↔ x ∈ st.rvFair ∧ dimIndepPsiAt d col cap n k γ x = v :=
      ih.repsV_eq v hv_old x
    change x ∈ (if v = expiredPoint n (t + 1) then ∅
        else (st.repsV v).erase (expiredPoint n (t + 1))) ↔
      x ∈ st.rvFair.erase (expiredPoint n (t + 1)) ∧ dimIndepPsiAt d col cap n k γ x = v
    simp only [hv_ne, ↓reduceIte, Finset.mem_erase, hih]; tauto
  set ev := @Finset.filter ℕ (fun v ↦ d (t + 1) v ≤ 2 * γ)
    (fun _ ↦ Classical.propDecidable _) st1.av
  set v := ev.min' hEV
  have hv_av1 : v ∈ st1.av := (Finset.mem_filter.mp (Finset.min'_mem ev hEV)).1
  have hv_old : v ∈ st.av := Finset.erase_subset _ _ hv_av1
  have hv_le_t : v ≤ t := (mem_window_iff.mp (hav_sub hv_old)).2
  obtain ⟨hst'_av, _, _, hpsi_step, hst'_ov, hst'_no⟩ :=
    updateDimIndepStep_of_nonempty d col cap n k γ st (t + 1) hEV
  change st'.av = st1.av at hst'_av
  have hpsi_val : dimIndepPsiAt d col cap n k γ (t + 1) = v := hpsi_t1.trans hpsi_step
  have hrel_back : ∀ q, DimRelevant k st' n (t + 1) q → q ≤ t → DimRelevant k st n t q := by
    intro q hq hqt
    refine ⟨mem_window_of_mem_window_succ hq.1 hqt, ?_⟩
    by_cases hcard : st.av.card ≤ k
    · exact Or.inl hcard
    · right
      rcases hq.2 with hle | ⟨w, hw, hwq⟩
      · have hlt : st1.av.card < st.av.card := by rw [← hst'_av]; omega
        have hx_mem : expiredPoint n (t + 1) ∈ st.av := by
          by_contra hnot
          have : st1.av = st.av := hst1_av_def.trans (Finset.erase_eq_of_notMem hnot)
          rw [this] at hlt; omega
        exact ⟨expiredPoint n (t + 1), hx_mem, (expiredPoint_lt_of_mem_window_succ hq.1).le⟩
      · exact ⟨w, Finset.erase_subset _ _ (hst'_av ▸ hw), hwq⟩
  have hrel_fwd : ∀ q ∈ st1.rvFair, DimRelevant k st' n (t + 1) q := by
    intro q hq1
    have hqW1 : q ∈ window n (t + 1) := hst1_fair_sub hq1
    by_cases hcard : st'.av.card ≤ k
    · exact ⟨hqW1, Or.inl hcard⟩
    · have hav_eq : st'.av = st.av :=
        Finset.eq_of_subset_of_card_le (hst'_av.symm ▸ Finset.erase_subset _ _) (by omega)
      have hrel_old := ih.rvFair_rel q (Finset.erase_subset _ _ hq1)
      rcases hrel_old.2 with hle | ⟨w, hw, hwq⟩
      · exact ⟨hqW1, Or.inl (hav_eq.symm ▸ hle)⟩
      · exact ⟨hqW1, Or.inr ⟨w, hav_eq.symm ▸ hw, hwq⟩⟩
  have hrel_t1 : DimRelevant k st' n (t + 1) (t + 1) := by
    by_cases hcard : st'.av.card ≤ k
    · exact ⟨hwin_t1, Or.inl hcard⟩
    · exact ⟨hwin_t1, Or.inr ⟨v, hst'_av.symm ▸ hv_av1, by omega⟩⟩
  set newReps := insert (t + 1) (st1.repsV v)
  set i0 := col (t + 1)
  set bucket := @Finset.filter ℕ (fun q ↦ col q = i0)
    (fun _ ↦ Classical.propDecidable _) newReps
  have hst'_fair_cases :
      (cap i0 < bucket.card →
        ∃ hB : bucket.Nonempty,
          st'.rvFair = (insert (t + 1) st1.rvFair).erase (bucket.min' hB) ∧
          st'.repsV = Function.update st1.repsV v (newReps.erase (bucket.min' hB))) ∧
      (¬ cap i0 < bucket.card →
        st'.rvFair = insert (t + 1) st1.rvFair ∧
        st'.repsV = Function.update st1.repsV v newReps) := ⟨hst'_ov, hst'_no⟩
  have hst'_sub_ins : st'.rvFair ⊆ insert (t + 1) st1.rvFair := by
    by_cases hOv : cap i0 < bucket.card
    · obtain ⟨_, hrf, _⟩ := hst'_fair_cases.1 hOv; rw [hrf]; exact Finset.erase_subset _ _
    · rw [(hst'_fair_cases.2 hOv).1]
  have hst'_fair_sub : st'.rvFair ⊆ window n (t + 1) :=
    hst'_sub_ins.trans (Finset.insert_subset hwin_t1 hst1_fair_sub)
  have hst'_fair_rel : ∀ q ∈ st'.rvFair, DimRelevant k st' n (t + 1) q := by
    intro q hq
    rcases Finset.mem_insert.mp (hst'_sub_ins hq) with rfl | hq1
    · exact hrel_t1
    · exact hrel_fwd q hq1
  have hst'_repsV_eq : ∀ u ∈ st'.av, ∀ x,
      x ∈ st'.repsV u ↔ x ∈ st'.rvFair ∧ dimIndepPsiAt d col cap n k γ x = u := by
    intro u hu x
    have hu1 : u ∈ st1.av := hst'_av ▸ hu
    by_cases hOv : cap i0 < bucket.card
    · obtain ⟨hB, hrf, hrep⟩ := hst'_fair_cases.1 hOv
      set oRem := bucket.min' hB
      have hoRem_new : oRem ∈ newReps :=
        @Finset.filter_subset ℕ (fun q ↦ col q = i0) (fun _ ↦ Classical.propDecidable _)
          _ _ (Finset.min'_mem bucket hB)
      have hoRem_psi : dimIndepPsiAt d col cap n k γ oRem = v := by
        rcases Finset.mem_insert.mp hoRem_new with hEq | hmem
        · rw [hEq]; exact hpsi_val
        · exact ((hst1_repsV_eq v hv_av1 oRem).mp hmem).2
      rw [hrep, hrf]
      by_cases huv : u = v
      · rw [huv, Function.update_self]
        simp only [Finset.mem_erase, newReps, Finset.mem_insert, hst1_repsV_eq v hv_av1 x]
        constructor
        · rintro ⟨hne, rfl | ⟨hx1, hpx⟩⟩
          · exact ⟨⟨hne, Or.inl rfl⟩, hpsi_val⟩
          · exact ⟨⟨hne, Or.inr hx1⟩, hpx⟩
        · rintro ⟨⟨hne, rfl | hx1⟩, hpx⟩
          · exact ⟨hne, Or.inl rfl⟩
          · exact ⟨hne, Or.inr ⟨hx1, hpx⟩⟩
      · rw [Function.update_of_ne huv, hst1_repsV_eq u hu1 x]
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hx1, hpx⟩
          exact ⟨⟨fun hEq ↦ huv (hpx.symm.trans (hEq ▸ hoRem_psi)), Or.inr hx1⟩, hpx⟩
        · rintro ⟨⟨_, rfl | hx1⟩, hpx⟩
          · exact absurd (hpsi_val.symm.trans hpx) (Ne.symm huv)
          · exact ⟨hx1, hpx⟩
    · obtain ⟨hrf, hrep⟩ := hst'_fair_cases.2 hOv
      rw [hrep, hrf]
      by_cases huv : u = v
      · rw [huv, Function.update_self]
        simp only [newReps, Finset.mem_insert, hst1_repsV_eq v hv_av1 x]
        constructor
        · rintro (rfl | ⟨hx1, hpx⟩)
          · exact ⟨Or.inl rfl, hpsi_val⟩
          · exact ⟨Or.inr hx1, hpx⟩
        · rintro ⟨rfl | hx1, hpx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx1, hpx⟩
      · rw [Function.update_of_ne huv, hst1_repsV_eq u hu1 x]
        simp only [Finset.mem_insert]
        constructor
        · rintro ⟨hx1, hpx⟩; exact ⟨Or.inr hx1, hpx⟩
        · rintro ⟨rfl | hx1, hpx⟩
          · exact absurd (hpsi_val.symm.trans hpx) (Ne.symm huv)
          · exact ⟨hx1, hpx⟩
  have hst'_evict : ∀ w, 1 ≤ w → w ≤ t + 1 → dimIndepPsiAt d col cap n k γ w = w →
      w ∉ st'.av → ∀ x ∈ st'.rvFair, w < x := by
    intro w hw1 hwt1 hpsiw hw_not x hx
    have hw_ne_t1 : w ≠ t + 1 := by intro hEq; subst hEq; rw [hpsi_val] at hpsiw; omega
    by_cases hw_old : w ∈ st.av
    · have hw_exp : w = expiredPoint n (t + 1) := by
        by_contra hne; exact hw_not (hst'_av.symm ▸ Finset.mem_erase.mpr ⟨hne, hw_old⟩)
      rw [hw_exp]; exact expiredPoint_lt_of_mem_window_succ (hst'_fair_sub hx)
    · rcases Finset.mem_insert.mp (hst'_sub_ins hx) with rfl | hx1
      · omega
      · exact ih.av_evict_lt_fair w hw1 (by omega) hpsiw hw_old x (Finset.erase_subset _ _ hx1)
  have hst1_top : ∀ u, 1 ≤ u → u ≤ t → ∀ i : ι,
      (dimIndepColorBucket d col cap n k γ st1.rvFair u i).card ≤ cap i ∧
      (∀ x ∈ st1.rvFair, dimIndepPsiAt d col cap n k γ x = u → col x = i →
        ∀ y, DimRelevant k st' n (t + 1) y → y ≤ t →
          dimIndepPsiAt d col cap n k γ y = u → col y = i → x ≤ y → y ∈ st1.rvFair) ∧
      ((dimIndepColorBucket d col cap n k γ st1.rvFair u i).card < cap i →
        ∀ y, DimRelevant k st' n (t + 1) y → y ≤ t →
          dimIndepPsiAt d col cap n k γ y = u → col y = i → y ∈ st1.rvFair) := by
    intro u hu1 hut i
    obtain ⟨hcap_o, hup_o, hmax_o⟩ := ih.rvFair_top_ki u hu1 hut i
    change (dimIndepColorBucket d col cap n k γ st.rvFair u i).card ≤ cap i at hcap_o
    have hsub_f : st1.rvFair ⊆ st.rvFair := Finset.erase_subset _ _
    have hkeep : ∀ y, DimRelevant k st' n (t + 1) y → y ∈ st.rvFair → y ∈ st1.rvFair := by
      intro y hyrel hyo
      exact Finset.mem_erase.mpr ⟨(expiredPoint_lt_of_mem_window_succ hyrel.1).ne', hyo⟩
    refine ⟨(Finset.card_le_card (dimIndepColorBucket_mono hsub_f)).trans hcap_o,
      fun x hx1 hxu hxi y hyrel hyt hyu hyi hxy ↦
        hkeep y hyrel (hup_o x (hsub_f hx1) hxu hxi y (hrel_back y hyrel hyt) hyu hyi hxy),
      fun hlt y hyrel hyt hyu hyi ↦ ?_⟩
    by_contra hy_not
    have hy_not_o : y ∉ st.rvFair := fun h ↦ hy_not (hkeep y hyrel h)
    have hcard_o_eq : (dimIndepColorBucket d col cap n k γ st.rvFair u i).card = cap i := by
      by_contra hne
      have hlt_o : (dimIndepColorBucket d col cap n k γ st.rvFair u i).card < cap i := by omega
      exact hy_not_o (hmax_o hlt_o y (hrel_back y hyrel hyt) hyu hyi)
    have hss : dimIndepColorBucket d col cap n k γ st1.rvFair u i ⊂
        dimIndepColorBucket d col cap n k γ st.rvFair u i :=
      Finset.ssubset_iff_subset_ne.mpr ⟨dimIndepColorBucket_mono hsub_f,
        fun hEq ↦ by rw [hEq, hcard_o_eq] at hlt; exact lt_irrefl _ hlt⟩
    obtain ⟨x, hxO, hxN⟩ := Finset.exists_of_ssubset hss
    obtain ⟨hxro, hxu, hxi⟩ := mem_dimIndepColorBucket.mp hxO
    have hx1_not : x ∉ st1.rvFair := fun h ↦ hxN (mem_dimIndepColorBucket.mpr ⟨h, hxu, hxi⟩)
    have hx_exp : x = expiredPoint n (t + 1) := by
      by_contra hne; exact hx1_not (Finset.mem_erase.mpr ⟨hne, hxro⟩)
    have hy_gt_x : x < y := hx_exp ▸ expiredPoint_lt_of_mem_window_succ hyrel.1
    exact hy_not_o (hup_o x hxro hxu hxi y (hrel_back y hyrel hyt) hyu hyi hy_gt_x.le)
  have hst'_top : ∀ u, 1 ≤ u → u ≤ t + 1 → ∀ i : ι,
      (dimIndepColorBucket d col cap n k γ st'.rvFair u i).card ≤ cap i ∧
      (∀ x ∈ st'.rvFair, dimIndepPsiAt d col cap n k γ x = u → col x = i →
        ∀ y, DimRelevant k st' n (t + 1) y →
          dimIndepPsiAt d col cap n k γ y = u → col y = i → x ≤ y → y ∈ st'.rvFair) ∧
      ((dimIndepColorBucket d col cap n k γ st'.rvFair u i).card < cap i →
        ∀ y, DimRelevant k st' n (t + 1) y →
          dimIndepPsiAt d col cap n k γ y = u → col y = i → y ∈ st'.rvFair) := by
    intro u hu1 hut1 i
    by_cases hut1_eq : u = t + 1
    · subst hut1_eq
      have hnone : ∀ y ∈ window n (t + 1), dimIndepPsiAt d col cap n k γ y ≠ t + 1 := by
        intro y hyW hEq
        have hyle := (mem_window_iff.mp hyW).2
        by_cases hyt1 : y = t + 1
        · subst hyt1; rw [hpsi_val] at hEq; omega
        · have := (hpsi_spec y (pos_of_mem_window hyW) hyle).2; omega
      have hemp : dimIndepColorBucket d col cap n k γ st'.rvFair (t + 1) i = ∅ := by
        ext x; simp only [mem_dimIndepColorBucket, Finset.notMem_empty, iff_false, not_and]
        intro hx hEq; exact absurd hEq (hnone x (hst'_fair_sub hx))
      rw [hemp]
      exact ⟨Nat.zero_le _, fun _ _ _ _ y hyrel hyu _ _ ↦ absurd hyu (hnone y hyrel.1),
        fun _ y hyrel hyu _ ↦ absurd hyu (hnone y hyrel.1)⟩
    · have hut : u ≤ t := by omega
      obtain ⟨hcap1, hup1, hmax1⟩ := hst1_top u hu1 hut i
      have hbucket_eq : bucket =
          insert (t + 1) (dimIndepColorBucket d col cap n k γ st1.rvFair v i0) := by
        ext x
        simp only [bucket, newReps, Finset.mem_filter, Finset.mem_insert, mem_dimIndepColorBucket,
          hst1_repsV_eq v hv_av1]
        constructor
        · rintro ⟨rfl | ⟨hx1, hxv⟩, hxi⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx1, hxv, hxi⟩
        · rintro (rfl | ⟨hx1, hxv, hxi⟩)
          · exact ⟨Or.inl rfl, rfl⟩
          · exact ⟨Or.inr ⟨hx1, hxv⟩, hxi⟩
      have ht1_not_st1 : t + 1 ∉ st1.rvFair := by
        intro hmem; have := (mem_window_iff.mp (ih.rvFair_sub (Finset.erase_subset _ _ hmem))).2
        omega
      by_cases hmatch_ui : u = v ∧ i = i0
      · obtain ⟨rfl, rfl⟩ := hmatch_ui
        by_cases hOv : cap i0 < bucket.card
        · obtain ⟨hB, hrf, _⟩ := hst'_fair_cases.1 hOv
          set oRem := bucket.min' hB
          have hfilt_eq : dimIndepColorBucket d col cap n k γ st'.rvFair v i0 =
              bucket.erase oRem := by
            ext x
            rw [mem_dimIndepColorBucket, hrf, Finset.mem_erase, Finset.mem_insert,
              Finset.mem_erase, hbucket_eq, Finset.mem_insert, mem_dimIndepColorBucket]
            constructor
            · rintro ⟨⟨hne, rfl | hx1⟩, hxu, hxi⟩
              · exact ⟨hne, Or.inl rfl⟩
              · exact ⟨hne, Or.inr ⟨hx1, hxu, hxi⟩⟩
            · rintro ⟨hne, rfl | ⟨hx1, hxu, hxi⟩⟩
              · exact ⟨⟨hne, Or.inl rfl⟩, hpsi_val, rfl⟩
              · exact ⟨⟨hne, Or.inr hx1⟩, hxu, hxi⟩
          have hcard_b : bucket.card = cap i0 + 1 := by
            have hnot_f : t + 1 ∉ dimIndepColorBucket d col cap n k γ st1.rvFair v i0 := fun h ↦
              ht1_not_st1 (mem_dimIndepColorBucket.mp h).1
            rw [hbucket_eq, Finset.card_insert_of_notMem hnot_f] at hOv ⊢; omega
          have hcard_eq : (dimIndepColorBucket d col cap n k γ st'.rvFair v i0).card = cap i0 := by
            rw [hfilt_eq, Finset.card_erase_of_mem (Finset.min'_mem bucket hB), hcard_b]; omega
          have hoRem_ne_t1 : oRem ≠ t + 1 := by
            have hne_old : (dimIndepColorBucket d col cap n k γ st1.rvFair v i0).Nonempty := by
              have hcap_pos : 0 < cap i0 := hcap i0
              have hnot_f : t + 1 ∉ dimIndepColorBucket d col cap n k γ st1.rvFair v i0 := fun h ↦
                ht1_not_st1 (mem_dimIndepColorBucket.mp h).1
              rw [hbucket_eq, Finset.card_insert_of_notMem hnot_f] at hcard_b
              exact Finset.card_pos.mp (by omega)
            obtain ⟨z, hz⟩ := hne_old
            have hz_le : z ≤ t :=
              (mem_window_iff.mp (ih.rvFair_sub (Finset.erase_subset _ _
                (mem_dimIndepColorBucket.mp hz).1))).2
            have hmin_le := Finset.min'_le bucket z (hbucket_eq.symm ▸ Finset.mem_insert_of_mem hz)
            omega
          refine ⟨hcard_eq.le, fun x hxr hxu hxi y hyrel hyu hyi hxy ↦ ?_, fun hlt ↦ by omega⟩
          by_cases hyt1 : y = t + 1
          · subst hyt1; rw [hrf]
            exact Finset.mem_erase.mpr ⟨hoRem_ne_t1.symm, Finset.mem_insert_self _ _⟩
          · have hy_le : y ≤ t + 1 := (mem_window_iff.mp hyrel.1).2
            have hx_ne_t1 : x ≠ t + 1 := by omega
            have hxr1 : x ∈ st1.rvFair :=
              (Finset.mem_insert.mp (Finset.mem_erase.mp (hrf ▸ hxr)).2).resolve_left hx_ne_t1
            have hy1 : y ∈ st1.rvFair := hup1 x hxr1 hxu hxi y hyrel (by omega) hyu hyi hxy
            have hx_ne_rem : x ≠ oRem := (Finset.mem_erase.mp (hrf ▸ hxr)).1
            have hx_ge_rem : oRem ≤ x := Finset.min'_le bucket x
              (hbucket_eq.symm ▸
                Finset.mem_insert_of_mem (mem_dimIndepColorBucket.mpr ⟨hxr1, hxu, hxi⟩))
            rw [hrf]; exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_insert_of_mem hy1⟩
        · obtain ⟨hrf, _⟩ := hst'_fair_cases.2 hOv
          have hfilt_eq : dimIndepColorBucket d col cap n k γ st'.rvFair v i0 = bucket := by
            ext x
            rw [mem_dimIndepColorBucket, hrf, Finset.mem_insert, hbucket_eq, Finset.mem_insert,
              mem_dimIndepColorBucket]
            constructor
            · rintro ⟨rfl | hx1, hxu, hxi⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hx1, hxu, hxi⟩
            · rintro (rfl | ⟨hx1, hxu, hxi⟩)
              · exact ⟨Or.inl rfl, hpsi_val, rfl⟩
              · exact ⟨Or.inr hx1, hxu, hxi⟩
          refine ⟨by rw [hfilt_eq]; omega, fun x hxr hxu hxi y hyrel hyu hyi hxy ↦ ?_,
            fun hlt y hyrel hyu hyi ↦ ?_⟩
          · by_cases hyt1 : y = t + 1
            · subst hyt1; rw [hrf]; exact Finset.mem_insert_self _ _
            · have hy_le : y ≤ t + 1 := (mem_window_iff.mp hyrel.1).2
              have hx_ne_t1 : x ≠ t + 1 := by omega
              have hxr1 : x ∈ st1.rvFair := (Finset.mem_insert.mp (hrf ▸ hxr)).resolve_left hx_ne_t1
              rw [hrf]
              exact Finset.mem_insert_of_mem (hup1 x hxr1 hxu hxi y hyrel (by omega) hyu hyi hxy)
          · by_cases hyt1 : y = t + 1
            · subst hyt1; rw [hrf]; exact Finset.mem_insert_self _ _
            · have hy_le : y ≤ t + 1 := (mem_window_iff.mp hyrel.1).2
              have hlt1 : (dimIndepColorBucket d col cap n k γ st1.rvFair v i0).card < cap i0 := by
                have hsub := dimIndepColorBucket_mono (d := d) (col := col) (cap := cap) (n := n)
                  (k := k) (γ := γ) (v := v) (i := i0)
                  (show st1.rvFair ⊆ st'.rvFair by rw [hrf]; exact Finset.subset_insert _ _)
                exact lt_of_le_of_lt (Finset.card_le_card hsub) hlt
              rw [hrf]
              exact Finset.mem_insert_of_mem (hmax1 hlt1 y hyrel (by omega) hyu hyi)
      · have hfilt_eq : dimIndepColorBucket d col cap n k γ st'.rvFair u i =
            dimIndepColorBucket d col cap n k γ st1.rvFair u i := by
          ext x
          simp only [mem_dimIndepColorBucket]
          by_cases hOv : cap i0 < bucket.card
          · obtain ⟨hB, hrf, _⟩ := hst'_fair_cases.1 hOv
            set oRem := bucket.min' hB
            have hoRem_mem : oRem ∈
                insert (t + 1) (dimIndepColorBucket d col cap n k γ st1.rvFair v i0) :=
              hbucket_eq ▸ Finset.min'_mem bucket hB
            have hoRem_prop : dimIndepPsiAt d col cap n k γ oRem = v ∧ col oRem = i0 := by
              rcases Finset.mem_insert.mp hoRem_mem with hEq | hmem
              · rw [hEq]; exact ⟨hpsi_val, rfl⟩
              · exact (mem_dimIndepColorBucket.mp hmem).2
            rw [hrf, Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨⟨_, rfl | hx1⟩, hxu, hxi⟩
              · exact absurd ⟨hxu.symm.trans hpsi_val, hxi.symm⟩ hmatch_ui
              · exact ⟨hx1, hxu, hxi⟩
            · rintro ⟨hx1, hxu, hxi⟩
              exact ⟨⟨fun hEq ↦ hmatch_ui ⟨hxu.symm.trans (hEq ▸ hoRem_prop.1),
                hxi.symm.trans (hEq ▸ hoRem_prop.2)⟩, Or.inr hx1⟩, hxu, hxi⟩
          · obtain ⟨hrf, _⟩ := hst'_fair_cases.2 hOv
            rw [hrf, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx1, hxu, hxi⟩
              · exact absurd ⟨hxu.symm.trans hpsi_val, hxi.symm⟩ hmatch_ui
              · exact ⟨hx1, hxu, hxi⟩
            · rintro ⟨hx1, hxu, hxi⟩; exact ⟨Or.inr hx1, hxu, hxi⟩
        refine ⟨by rw [hfilt_eq]; exact hcap1, fun x hxr hxu hxi y hyrel hyu hyi hxy ↦ ?_,
          fun hlt y hyrel hyu hyi ↦ ?_⟩
        · have hy_ne : y ≠ t + 1 := fun hEq ↦
            hmatch_ui ⟨hyu.symm.trans (hEq ▸ hpsi_val), hyi.symm.trans (by subst hEq; rfl)⟩
          have hx1 : x ∈ st1.rvFair :=
            (mem_dimIndepColorBucket.mp (hfilt_eq ▸ mem_dimIndepColorBucket.mpr ⟨hxr, hxu, hxi⟩)).1
          have hy1 := hup1 x hx1 hxu hxi y hyrel
            (by have := (mem_window_iff.mp hyrel.1).2; omega) hyu hyi hxy
          exact (mem_dimIndepColorBucket.mp
            (hfilt_eq.symm ▸ mem_dimIndepColorBucket.mpr ⟨hy1, hyu, hyi⟩)).1
        · rw [hfilt_eq] at hlt
          have hy_ne : y ≠ t + 1 := fun hEq ↦
            hmatch_ui ⟨hyu.symm.trans (hEq ▸ hpsi_val), hyi.symm.trans (by subst hEq; rfl)⟩
          have hy1 := hmax1 hlt y hyrel
            (by have := (mem_window_iff.mp hyrel.1).2; omega) hyu hyi
          exact (mem_dimIndepColorBucket.mp
            (hfilt_eq.symm ▸ mem_dimIndepColorBucket.mpr ⟨hy1, hyu, hyi⟩)).1
  exact ⟨hrun.symm ▸ hst'_fair_sub, hrun.symm ▸ hst'_fair_rel,
    hrun.symm ▸ hst'_repsV_eq, hrun.symm ▸ hst'_evict, hrun.symm ▸ hst'_top⟩

private lemma cleanupDimIndep_spec (n k t : ℕ) (st : DimIndepState)
    (hav_sub : st.av ⊆ window n t) (hav_card : st.av.card ≤ k + 1)
    (hwin_t1 : t + 1 ∈ window n (t + 1))
    (hst1_fair_sub : (expireDimIndep n (t + 1) st).1.rvFair ⊆ window n (t + 1))
    (hst1_reps_sub : ∀ v ∈ (expireDimIndep n (t + 1) st).1.av,
      (expireDimIndep n (t + 1) st).1.repsV v ⊆ (expireDimIndep n (t + 1) st).1.rvFair) :
    let st1 := (expireDimIndep n (t + 1) st).1
    let stAdd : DimIndepState :=
      { av := insert (t + 1) st1.av
        rvLatest := insert (t + 1) st1.rvLatest
        repVLatest := Function.update st1.repVLatest (t + 1) (some (t + 1))
        rvFair := insert (t + 1) st1.rvFair
        repsV := Function.update st1.repsV (t + 1) {t + 1} }
    let st' := (cleanupDimIndep k stAdd).1
    st'.av ⊆ stAdd.av ∧ st'.rvFair ⊆ stAdd.rvFair ∧
    (∀ q ∈ st'.rvFair, DimRelevant k st' n (t + 1) q) ∧
    (∀ q, DimRelevant k st' n (t + 1) q → q ∈ stAdd.rvFair → q ∈ st'.rvFair) ∧
    (∀ u ∈ st'.av, ∀ x, x ∈ st'.repsV u ↔
      x ∈ stAdd.repsV u ∧ DimRelevant k st' n (t + 1) x) ∧
    (∀ q, DimRelevant k st' n (t + 1) q → q ≤ t → DimRelevant k st n t q) ∧
    (∀ v ∈ st1.av, v ∉ st'.av → ∀ x ∈ st'.rvFair, v < x) ∧
    (t + 1 ∈ st'.av) := by
  classical
  dsimp only
  set st1 := (expireDimIndep n (t + 1) st).1
  let stAdd : DimIndepState :=
    { av := insert (t + 1) st1.av
      rvLatest := insert (t + 1) st1.rvLatest
      repVLatest := Function.update st1.repVLatest (t + 1) (some (t + 1))
      rvFair := insert (t + 1) st1.rvFair
      repsV := Function.update st1.repsV (t + 1) {t + 1} }
  set st' := (cleanupDimIndep k stAdd).1
  have hst1_av_def : st1.av = st.av.erase (expiredPoint n (t + 1)) := rfl
  have hstAdd_fair_sub : stAdd.rvFair ⊆ window n (t + 1) :=
    Finset.insert_subset hwin_t1 hst1_fair_sub
  have hstAdd_av_card : stAdd.av.card ≤ k + 2 :=
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_erase_le.trans hav_card) 1)
  have ht1_not_st1_av : t + 1 ∉ st1.av := by
    intro hmem; have := (mem_window_iff.mp (hav_sub (Finset.erase_subset _ _ hmem))).2; omega
  have hst'_unfold : st' = (cleanupDimIndep k stAdd).1 := rfl
  simp only [cleanupDimIndep] at hst'_unfold
  by_cases h2 : stAdd.av.card = k + 2
  · simp only [h2, ↓reduceDIte] at hst'_unfold
    have hne2 : stAdd.av.Nonempty := Finset.card_pos.mp (by omega)
    let vOld := stAdd.av.min' hne2
    have hcard1 : (stAdd.av.erase (stAdd.av.min' hne2)).card = k + 1 := by
      rw [Finset.card_erase_of_mem (Finset.min'_mem _ hne2)]; omega
    simp only [hcard1, ↓reduceDIte] at hst'_unfold
    have hne1 : (stAdd.av.erase vOld).Nonempty := Finset.card_pos.mp (by
      change 0 < (stAdd.av.erase (stAdd.av.min' hne2)).card; omega)
    let tMin := (stAdd.av.erase vOld).min' hne1
    have hvOld_lt : vOld < tMin := by
      have hmem := Finset.min'_mem _ hne1
      exact lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_erase.mp hmem).2)
        (Finset.mem_erase.mp hmem).1.symm
    have hav_eq : st'.av = stAdd.av.erase vOld := by rw [hst'_unfold]
    have hfair_eq : st'.rvFair = stAdd.rvFair.filter fun q ↦ tMin ≤ q := by rw [hst'_unfold]
    have hreps_eq : st'.repsV = fun u ↦
        if tMin ≤ u then (Function.update stAdd.repsV vOld ∅ u).filter fun q ↦ tMin ≤ q
        else ∅ := by rw [hst'_unfold]
    have hrel_iff : ∀ q, DimRelevant k st' n (t + 1) q ↔ q ∈ window n (t + 1) ∧ tMin ≤ q := by
      intro q
      rw [DimRelevant, hav_eq, show (stAdd.av.erase vOld).card = k + 1 from hcard1]
      constructor
      · rintro ⟨hqW, hle | ⟨w, hw, hwq⟩⟩
        · omega
        · exact ⟨hqW, (Finset.min'_le _ w hw).trans hwq⟩
      · rintro ⟨hqW, hqt⟩
        exact ⟨hqW, Or.inr ⟨tMin, Finset.min'_mem _ hne1, hqt⟩⟩
    have ht1_mem : t + 1 ∈ st'.av := by
      rw [hav_eq]
      have hne' : t + 1 ≠ vOld := by
        intro hEq
        have hne1' : st1.av.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have : stAdd.av.card = 1 := by change (insert (t + 1) st1.av).card = 1; simp [hemp]
          omega
        obtain ⟨w, hw⟩ := hne1'
        have hw_le : w ≤ t := (mem_window_iff.mp (hav_sub (Finset.erase_subset _ _ hw))).2
        have := Finset.min'_le stAdd.av w (Finset.mem_insert_of_mem hw); omega
      exact Finset.mem_erase.mpr ⟨hne', Finset.mem_insert_self _ _⟩
    refine ⟨hav_eq.symm ▸ Finset.erase_subset _ _, hfair_eq.symm ▸ Finset.filter_subset _ _,
      fun q hq ↦ (hrel_iff q).mpr ⟨hstAdd_fair_sub (Finset.mem_filter.mp (hfair_eq ▸ hq)).1,
        (Finset.mem_filter.mp (hfair_eq ▸ hq)).2⟩,
      fun q hq hqAdd ↦ hfair_eq.symm ▸ Finset.mem_filter.mpr ⟨hqAdd, ((hrel_iff q).mp hq).2⟩,
      fun u hu x ↦ ?_, fun q hq hqt ↦ ?_, fun v hv hnot x hx ↦ ?_, ht1_mem⟩
    · have hu_min : tMin ≤ u := Finset.min'_le _ u (hav_eq ▸ hu)
      have hu_ne : u ≠ vOld := (Finset.mem_erase.mp (hav_eq ▸ hu)).1
      rw [hreps_eq]; simp only [hu_min, ↓reduceIte, Function.update_of_ne hu_ne,
        Finset.mem_filter, hrel_iff]
      constructor
      · rintro ⟨hxAdd, hxt⟩
        have hxW : x ∈ window n (t + 1) := by
          by_cases hut1 : u = t + 1
          · subst hut1; simp only [stAdd, Function.update_self, Finset.mem_singleton] at hxAdd
            rw [hxAdd]; exact hwin_t1
          · simp only [stAdd, Function.update_of_ne hut1] at hxAdd
            have hu_ins : u ∈ insert (t + 1) st1.av := Finset.erase_subset _ _ (hav_eq ▸ hu)
            have hu1 : u ∈ st1.av := (Finset.mem_insert.mp hu_ins).resolve_left hut1
            exact hst1_fair_sub (hst1_reps_sub u hu1 hxAdd)
        exact ⟨hxAdd, hxW, hxt⟩
      · rintro ⟨hxAdd, _, hxt⟩; exact ⟨hxAdd, hxt⟩
    · refine ⟨mem_window_of_mem_window_succ hq.1 hqt, ?_⟩
      have hq_min : tMin ≤ q := ((hrel_iff q).mp hq).2
      have hvOld_st1 : vOld ∈ st1.av := by
        have hmem := Finset.min'_mem _ hne2
        have hv_ne : vOld ≠ t + 1 := by
          intro hEq; have := Finset.min'_le _ (t + 1) (hav_eq ▸ ht1_mem); omega
        exact (Finset.mem_insert.mp hmem).resolve_left hv_ne
      exact Or.inr ⟨vOld, Finset.erase_subset _ _ hvOld_st1, by omega⟩
    · have hv_eq : v = vOld := by
        by_contra hne
        exact hnot (hav_eq.symm ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_insert_of_mem hv⟩)
      have hxt : tMin ≤ x := (Finset.mem_filter.mp (hfair_eq ▸ hx)).2
      omega
  · simp only [h2, ↓reduceDIte] at hst'_unfold
    by_cases h1 : stAdd.av.card = k + 1
    · simp only [h1, ↓reduceDIte] at hst'_unfold
      have hne1 : stAdd.av.Nonempty := Finset.card_pos.mp (by omega)
      let tMin := stAdd.av.min' hne1
      have hav_eq : st'.av = stAdd.av := by rw [hst'_unfold]
      have hfair_eq : st'.rvFair = stAdd.rvFair.filter fun q ↦ tMin ≤ q := by rw [hst'_unfold]
      have hreps_eq : st'.repsV = fun u ↦
          if tMin ≤ u then (stAdd.repsV u).filter fun q ↦ tMin ≤ q else ∅ := by
        rw [hst'_unfold]
      have hrel_iff : ∀ q, DimRelevant k st' n (t + 1) q ↔ q ∈ window n (t + 1) ∧ tMin ≤ q :=
        fun q ↦ by
          rw [DimRelevant, hav_eq, h1]
          constructor
          · rintro ⟨hqW, hle | ⟨w, hw, hwq⟩⟩
            · omega
            · exact ⟨hqW, (Finset.min'_le _ w hw).trans hwq⟩
          · rintro ⟨hqW, hqt⟩
            exact ⟨hqW, Or.inr ⟨tMin, Finset.min'_mem _ hne1, hqt⟩⟩
      refine ⟨hav_eq.subset, hfair_eq.symm ▸ Finset.filter_subset _ _,
        fun q hq ↦ (hrel_iff q).mpr ⟨hstAdd_fair_sub (Finset.mem_filter.mp (hfair_eq ▸ hq)).1,
          (Finset.mem_filter.mp (hfair_eq ▸ hq)).2⟩,
        fun q hq hqAdd ↦ hfair_eq.symm ▸ Finset.mem_filter.mpr ⟨hqAdd, ((hrel_iff q).mp hq).2⟩,
        fun u hu x ↦ ?_, fun q hq hqt ↦ ?_,
        fun v hv hnot ↦ absurd (hav_eq.symm ▸ Finset.mem_insert_of_mem hv) hnot,
        hav_eq.symm ▸ Finset.mem_insert_self _ _⟩
      · have hu_min : tMin ≤ u := Finset.min'_le _ u (hav_eq ▸ hu)
        rw [hreps_eq]; simp only [hu_min, ↓reduceIte, Finset.mem_filter, hrel_iff]
        constructor
        · rintro ⟨hxAdd, hxt⟩
          have hxW : x ∈ window n (t + 1) := by
            by_cases hut1 : u = t + 1
            · subst hut1; simp only [stAdd, Function.update_self, Finset.mem_singleton] at hxAdd
              rw [hxAdd]; exact hwin_t1
            · simp only [stAdd, Function.update_of_ne hut1] at hxAdd
              have hu_add : u ∈ stAdd.av := hav_eq ▸ hu
              have hu1 : u ∈ st1.av := (Finset.mem_insert.mp hu_add).resolve_left hut1
              exact hst1_fair_sub (hst1_reps_sub u hu1 hxAdd)
          exact ⟨hxAdd, hxW, hxt⟩
        · rintro ⟨hxAdd, _, hxt⟩; exact ⟨hxAdd, hxt⟩
      · refine ⟨mem_window_of_mem_window_succ hq.1 hqt, ?_⟩
        by_cases hst_le : st.av.card ≤ k
        · exact Or.inl hst_le
        · have hst1_eq : st1.av.card = k := by
            have : stAdd.av.card = st1.av.card + 1 := Finset.card_insert_of_notMem ht1_not_st1_av
            omega
          have hx_mem : expiredPoint n (t + 1) ∈ st.av := by
            by_contra hnot
            have : st1.av = st.av := hst1_av_def.trans (Finset.erase_eq_of_notMem hnot)
            rw [this] at hst1_eq; omega
          exact Or.inr ⟨expiredPoint n (t + 1), hx_mem,
            (expiredPoint_lt_of_mem_window_succ hq.1).le⟩
    · simp only [h1, ↓reduceDIte] at hst'_unfold
      have hav_eq : st'.av = stAdd.av := by rw [hst'_unfold]
      have hfair_eq : st'.rvFair = stAdd.rvFair := by rw [hst'_unfold]
      have hreps_eq : st'.repsV = stAdd.repsV := by rw [hst'_unfold]
      have hcard_le : st'.av.card ≤ k := by rw [hav_eq]; omega
      refine ⟨hav_eq.subset, hfair_eq.subset,
        fun q hq ↦ ⟨hstAdd_fair_sub (hfair_eq ▸ hq), Or.inl hcard_le⟩,
        fun _ _ hqAdd ↦ hfair_eq.symm ▸ hqAdd,
        fun u hu x ↦ ?_, fun q hq hqt ↦ ?_,
        fun v hv hnot ↦ absurd (hav_eq.symm ▸ Finset.mem_insert_of_mem hv) hnot,
        hav_eq.symm ▸ Finset.mem_insert_self _ _⟩
      · rw [hreps_eq]
        constructor
        · intro hxAdd
          have hxW : x ∈ window n (t + 1) := by
            by_cases hut1 : u = t + 1
            · subst hut1; simp only [stAdd, Function.update_self, Finset.mem_singleton] at hxAdd
              rw [hxAdd]; exact hwin_t1
            · simp only [stAdd, Function.update_of_ne hut1] at hxAdd
              have hu_add : u ∈ stAdd.av := hav_eq ▸ hu
              have hu1 : u ∈ st1.av := (Finset.mem_insert.mp hu_add).resolve_left hut1
              exact hst1_fair_sub (hst1_reps_sub u hu1 hxAdd)
          exact ⟨hxAdd, hxW, Or.inl hcard_le⟩
        · exact fun h ↦ h.1
      · refine ⟨mem_window_of_mem_window_succ hq.1 hqt, ?_⟩
        have hst1_lt : st1.av.card + 1 ≤ k := by
          have : stAdd.av.card = st1.av.card + 1 := Finset.card_insert_of_notMem ht1_not_st1_av
          omega
        have hst_le : st.av.card ≤ k := by
          have hpred := Finset.pred_card_le_card_erase (s := st.av) (a := expiredPoint n (t + 1))
          rw [← hst1_av_def] at hpred; omega
        exact Or.inl hst_le

private lemma runDimIndep_fair_inv_empty {ι : Type*} {d : ℕ → ℕ → ℝ}
    (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n : ℕ} (hn : 0 < n) (k : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ)
    (ih : DimFairInv d col cap n k γ t)
    (hEV : ¬ (@Finset.filter ℕ (fun v ↦ d (t + 1) v ≤ 2 * γ)
      (fun _ ↦ Classical.propDecidable _)
      (expireDimIndep n (t + 1) (runDimIndep d col cap n k γ t)).1.av).Nonempty) :
    DimFairInv d col cap n k γ (t + 1) := by
  classical
  set st := runDimIndep d col cap n k γ t
  set st1 := (expireDimIndep n (t + 1) st).1
  set res := updateDimIndepStep d col cap n k γ st (t + 1)
  set st' := res.state
  have hrun : runDimIndep d col cap n k γ (t + 1) = st' := rfl
  have hpsi_t1 : dimIndepPsiAt d col cap n k γ (t + 1) = res.psiVal := rfl
  have hmatch := dimIndep_val_matches d col cap n k γ t
  have hmatch1 := dimIndep_val_matches d col cap n k γ (t + 1)
  have hinv_g := runGuess_invariant hself hsymm col cap hcap hn k le_rfl hγ t
  have hinv_g1 := runGuess_invariant hself hsymm col cap hcap hn k le_rfl hγ (t + 1)
  have hwin_t1 : t + 1 ∈ window n (t + 1) := self_mem_window hn (Nat.succ_pos t)
  have hsub_win : ∀ S ⊆ window n t, S.erase (expiredPoint n (t + 1)) ⊆ window n (t + 1) := by
    intro S hS q hq; rw [window_succ hn]
    exact Finset.mem_insert_of_mem (Finset.erase_subset_erase _ hS hq)
  have hav_sub : st.av ⊆ window n t := hmatch.1.symm ▸ hinv_g.av_sub
  have hav_card : st.av.card ≤ k + 1 := hmatch.1.symm ▸ hinv_g.av_card_le
  have hpsi_spec : ∀ s, 1 ≤ s → s ≤ t + 1 →
      1 ≤ dimIndepPsiAt d col cap n k γ s ∧ dimIndepPsiAt d col cap n k γ s ≤ s := by
    intro s hs1 hst1
    have hsp := hinv_g1.psi_spec s hs1 hst1
    rw [hmatch1.2.2.2 s hs1 hst1]; exact ⟨hsp.1, hsp.2.1⟩
  have hst1_fair_sub : st1.rvFair ⊆ window n (t + 1) := hsub_win st.rvFair ih.rvFair_sub
  have hst1_repsV_eq : ∀ v ∈ st1.av, ∀ x, x ∈ st1.repsV v ↔
      x ∈ st1.rvFair ∧ dimIndepPsiAt d col cap n k γ x = v := by
    intro v hv x
    obtain ⟨hv_ne, hv_old⟩ := Finset.mem_erase.mp hv
    have hih : x ∈ st.repsV v ↔ x ∈ st.rvFair ∧ dimIndepPsiAt d col cap n k γ x = v :=
      ih.repsV_eq v hv_old x
    change x ∈ (if v = expiredPoint n (t + 1) then ∅
        else (st.repsV v).erase (expiredPoint n (t + 1))) ↔
      x ∈ st.rvFair.erase (expiredPoint n (t + 1)) ∧ dimIndepPsiAt d col cap n k γ x = v
    simp only [hv_ne, ↓reduceIte, Finset.mem_erase, hih]; tauto
  let stAdd : DimIndepState :=
    { av := insert (t + 1) st1.av
      rvLatest := insert (t + 1) st1.rvLatest
      repVLatest := Function.update st1.repVLatest (t + 1) (some (t + 1))
      rvFair := insert (t + 1) st1.rvFair
      repsV := Function.update st1.repsV (t + 1) {t + 1} }
  obtain ⟨hst'_eq, hpsi_step⟩ := updateDimIndepStep_of_empty d col cap n k γ st (t + 1) hEV
  have hpsi_val : dimIndepPsiAt d col cap n k γ (t + 1) = t + 1 := hpsi_t1.trans hpsi_step
  have hstAdd_fair_sub : stAdd.rvFair ⊆ window n (t + 1) :=
    Finset.insert_subset hwin_t1 hst1_fair_sub
  have hcl_spec := cleanupDimIndep_spec n k t st hav_sub hav_card hwin_t1 hst1_fair_sub
    (fun v hv x hx ↦ ((hst1_repsV_eq v hv x).mp hx).1)
  dsimp only at hcl_spec
  rw [← hst'_eq] at hcl_spec
  obtain ⟨hcl_av_sub, hcl_fair_sub, hcl_fair_rel, hcl_fair_keep, hcl_reps, hrel_back,
    hcl_evict, ht1_av⟩ := hcl_spec
  have hst'_fair_sub : st'.rvFair ⊆ window n (t + 1) := hcl_fair_sub.trans hstAdd_fair_sub
  have hst'_repsV_eq : ∀ u ∈ st'.av, ∀ x,
      x ∈ st'.repsV u ↔ x ∈ st'.rvFair ∧ dimIndepPsiAt d col cap n k γ x = u := by
    intro u hu x
    rw [hcl_reps u hu x]
    by_cases hut1 : u = t + 1
    · subst hut1; simp only [Function.update_self, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, hrel⟩
        exact ⟨hcl_fair_keep (t + 1) hrel (Finset.mem_insert_self _ _), hpsi_val⟩
      · rintro ⟨hx, hpx⟩
        have hx_le : x ≤ t + 1 := (mem_window_iff.mp (hst'_fair_sub hx)).2
        have hx_eq : x = t + 1 := by
          by_contra hne
          have := (hpsi_spec x (pos_of_mem_window (hst'_fair_sub hx)) hx_le).2; omega
        subst hx_eq; exact ⟨rfl, hcl_fair_rel (t + 1) hx⟩
    · simp only [Function.update_of_ne hut1]
      have hu1 : u ∈ st1.av := (Finset.mem_insert.mp (hcl_av_sub hu)).resolve_left hut1
      rw [hst1_repsV_eq u hu1 x]
      constructor
      · rintro ⟨⟨hx1, hpx⟩, hrel⟩
        exact ⟨hcl_fair_keep x hrel (Finset.mem_insert_of_mem hx1), hpx⟩
      · rintro ⟨hx, hpx⟩
        have hx_ne : x ≠ t + 1 := fun hEq ↦ hut1 (hpx.symm.trans (hEq ▸ hpsi_val))
        have hx1 : x ∈ st1.rvFair := (Finset.mem_insert.mp (hcl_fair_sub hx)).resolve_left hx_ne
        exact ⟨⟨hx1, hpx⟩, hcl_fair_rel x hx⟩
  have hst'_evict : ∀ w, 1 ≤ w → w ≤ t + 1 → dimIndepPsiAt d col cap n k γ w = w →
      w ∉ st'.av → ∀ x ∈ st'.rvFair, w < x := by
    intro w hw1 hwt1 hpsiw hw_not x hx
    have hw_ne : w ≠ t + 1 := fun hEq ↦ hw_not (hEq ▸ ht1_av)
    by_cases hw_old : w ∈ st.av
    · by_cases hw1' : w ∈ st1.av
      · exact hcl_evict w hw1' hw_not x hx
      · have hw_exp : w = expiredPoint n (t + 1) := by
          by_contra hne; exact hw1' (Finset.mem_erase.mpr ⟨hne, hw_old⟩)
        rw [hw_exp]; exact expiredPoint_lt_of_mem_window_succ (hst'_fair_sub hx)
    · rcases Finset.mem_insert.mp (hcl_fair_sub hx) with rfl | hx1
      · omega
      · exact ih.av_evict_lt_fair w hw1 (by omega) hpsiw hw_old x (Finset.erase_subset _ _ hx1)
  have hst'_top : ∀ u, 1 ≤ u → u ≤ t + 1 → ∀ i : ι,
      (dimIndepColorBucket d col cap n k γ st'.rvFair u i).card ≤ cap i ∧
      (∀ x ∈ st'.rvFair, dimIndepPsiAt d col cap n k γ x = u → col x = i →
        ∀ y, DimRelevant k st' n (t + 1) y →
          dimIndepPsiAt d col cap n k γ y = u → col y = i → x ≤ y → y ∈ st'.rvFair) ∧
      ((dimIndepColorBucket d col cap n k γ st'.rvFair u i).card < cap i →
        ∀ y, DimRelevant k st' n (t + 1) y →
          dimIndepPsiAt d col cap n k γ y = u → col y = i → y ∈ st'.rvFair) := by
    intro u hu1 hut1 i
    by_cases hut1_eq : u = t + 1
    · subst hut1_eq
      have honly : ∀ y ∈ window n (t + 1), dimIndepPsiAt d col cap n k γ y = t + 1 → y = t + 1 := by
        intro y hyW hEq
        have hyle := (mem_window_iff.mp hyW).2
        by_contra hne; have := (hpsi_spec y (pos_of_mem_window hyW) hyle).2; omega
      have hsub_sing : dimIndepColorBucket d col cap n k γ st'.rvFair (t + 1) i ⊆ {t + 1} := by
        intro x hx; obtain ⟨hxr, hxu, _⟩ := mem_dimIndepColorBucket.mp hx
        exact Finset.mem_singleton.mpr (honly x (hst'_fair_sub hxr) hxu)
      have hcard_le : (dimIndepColorBucket d col cap n k γ st'.rvFair (t + 1) i).card ≤ cap i :=
        (Finset.card_le_card hsub_sing).trans (by have := hcap i; simp; omega)
      refine ⟨hcard_le, fun _ _ _ _ y hyrel hyu _ _ ↦ ?_, fun _ y hyrel hyu _ ↦ ?_⟩
      · have hy_eq := honly y hyrel.1 hyu
        rw [hy_eq] at hyrel ⊢
        exact hcl_fair_keep (t + 1) hyrel (Finset.mem_insert_self _ _)
      · have hy_eq := honly y hyrel.1 hyu
        rw [hy_eq] at hyrel ⊢
        exact hcl_fair_keep (t + 1) hyrel (Finset.mem_insert_self _ _)
    · have hut : u ≤ t := by omega
      obtain ⟨hcap_o, hup_o, hmax_o⟩ := ih.rvFair_top_ki u hu1 hut i
      change (dimIndepColorBucket d col cap n k γ st.rvFair u i).card ≤ cap i at hcap_o
      have hfilt_sub : dimIndepColorBucket d col cap n k γ st'.rvFair u i ⊆
          dimIndepColorBucket d col cap n k γ st.rvFair u i := by
        intro x hx; obtain ⟨hxr, hxu, hxi⟩ := mem_dimIndepColorBucket.mp hx
        have hx_ne : x ≠ t + 1 := fun hEq ↦ hut1_eq (hxu.symm.trans (hEq ▸ hpsi_val))
        have hx1 : x ∈ st1.rvFair := (Finset.mem_insert.mp (hcl_fair_sub hxr)).resolve_left hx_ne
        exact mem_dimIndepColorBucket.mpr ⟨Finset.erase_subset _ _ hx1, hxu, hxi⟩
      have hkeep : ∀ y, DimRelevant k st' n (t + 1) y → y ∈ st.rvFair → y ∈ st'.rvFair := by
        intro y hyrel hyo
        have hy1 : y ∈ st1.rvFair :=
          Finset.mem_erase.mpr ⟨(expiredPoint_lt_of_mem_window_succ hyrel.1).ne', hyo⟩
        exact hcl_fair_keep y hyrel (Finset.mem_insert_of_mem hy1)
      refine ⟨(Finset.card_le_card hfilt_sub).trans hcap_o,
        fun x hxr hxu hxi y hyrel hyu hyi hxy ↦ ?_, fun hlt y hyrel hyu hyi ↦ ?_⟩
      · have hy_ne : y ≠ t + 1 := fun hEq ↦ hut1_eq (hyu.symm.trans (hEq ▸ hpsi_val))
        have hyt : y ≤ t := by have := (mem_window_iff.mp hyrel.1).2; omega
        have hxo : x ∈ st.rvFair :=
          (mem_dimIndepColorBucket.mp (hfilt_sub (mem_dimIndepColorBucket.mpr ⟨hxr, hxu, hxi⟩))).1
        exact hkeep y hyrel (hup_o x hxo hxu hxi y (hrel_back y hyrel hyt) hyu hyi hxy)
      · have hy_ne : y ≠ t + 1 := fun hEq ↦ hut1_eq (hyu.symm.trans (hEq ▸ hpsi_val))
        have hyt : y ≤ t := by have := (mem_window_iff.mp hyrel.1).2; omega
        by_contra hy_not
        have hy_not_o : y ∉ st.rvFair := fun h ↦ hy_not (hkeep y hyrel h)
        have hcard_o_eq : (dimIndepColorBucket d col cap n k γ st.rvFair u i).card = cap i := by
          by_contra hne
          have hlt_o : (dimIndepColorBucket d col cap n k γ st.rvFair u i).card < cap i := by omega
          exact hy_not_o (hmax_o hlt_o y (hrel_back y hyrel hyt) hyu hyi)
        have hss : dimIndepColorBucket d col cap n k γ st'.rvFair u i ⊂
            dimIndepColorBucket d col cap n k γ st.rvFair u i :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hfilt_sub,
            fun hEq ↦ by rw [hEq, hcard_o_eq] at hlt; exact lt_irrefl _ hlt⟩
        obtain ⟨x, hxO, hxN⟩ := Finset.exists_of_ssubset hss
        obtain ⟨hxro, hxu, hxi⟩ := mem_dimIndepColorBucket.mp hxO
        have hxr_not : x ∉ st'.rvFair := fun h ↦ hxN (mem_dimIndepColorBucket.mpr ⟨h, hxu, hxi⟩)
        have hy_lt_x : y < x := by
          by_contra hle; push Not at hle
          exact hy_not_o (hup_o x hxro hxu hxi y (hrel_back y hyrel hyt) hyu hyi hle)
        have hxW : x ∈ window n (t + 1) := by
          have hyW := mem_window_iff.mp hyrel.1
          have hxW0 := mem_window_iff.mp (ih.rvFair_sub hxro)
          rw [mem_window_iff]; omega
        have hxrel : DimRelevant k st' n (t + 1) x := by
          rcases hyrel.2 with hle | ⟨w, hw, hwy⟩
          · exact ⟨hxW, Or.inl hle⟩
          · exact ⟨hxW, Or.inr ⟨w, hw, hwy.trans hy_lt_x.le⟩⟩
        exact hxr_not (hkeep x hxrel hxro)
  exact ⟨hrun.symm ▸ hst'_fair_sub, hrun.symm ▸ hcl_fair_rel,
    hrun.symm ▸ hst'_repsV_eq, hrun.symm ▸ hst'_evict, hrun.symm ▸ hst'_top⟩

/-- **Inductive invariant for the dimensionality-independent algorithm**: `DimFairInv` holds at
every discrete time `t : ℕ`. -/
theorem runDimIndep_fair_inv {ι : Type*} {d : ℕ → ℕ → ℝ}
    (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n : ℕ} (hn : 0 < n) (k : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) :
    DimFairInv d col cap n k γ t := by
  classical
  induction t with
  | zero =>
    refine ⟨by simp [runDimIndep, DimIndepState.empty],
      by simp [runDimIndep, DimIndepState.empty],
      by simp [runDimIndep, DimIndepState.empty],
      fun _ _ h0 _ _ ↦ by omega, fun _ _ h0 _ ↦ by omega⟩
  | succ t ih =>
    by_cases hEV : (@Finset.filter ℕ (fun v ↦ d (t + 1) v ≤ 2 * γ)
      (fun _ ↦ Classical.propDecidable _)
      (expireDimIndep n (t + 1) (runDimIndep d col cap n k γ t)).1.av).Nonempty
    · exact runDimIndep_fair_inv_nonempty hself hsymm col cap hcap hn k hγ t ih hEV
    · exact runDimIndep_fair_inv_empty hself hsymm col cap hcap hn k hγ t ih hEV
attribute [nolint defsWithUnderscore] DimIndepState.av DimIndepState.rvLatest
  DimIndepState.repVLatest DimIndepState.rvFair DimIndepState.repsV DimIndepStepResult.state
  DimIndepStepResult.psiVal DimIndepStepResult.stepCost cleanupDimIndep expireDimIndep
  updateDimIndepStep runDimIndep dimIndepPsiAt dimIndepUpdateCostAt totalDimIndepMemory
  totalDimIndepUpdateCost queryDimIndepSelectExp queryDimIndepSolution queryDimIndepTotalCost
  DimRelevant dimIndepColorBucket
end Papers.arxiv_2503_05260
