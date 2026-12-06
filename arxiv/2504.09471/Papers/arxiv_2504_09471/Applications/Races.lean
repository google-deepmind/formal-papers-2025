module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyuan. Li, Yanlei. Gong, Lei. Yu, Yue.
   Cao, Bo. Yin, "Optional Intervals Event and Two n-ary Finitary Operations: An Algebraic
   Framework for Unifying Parallel-Serial Execution and Axiomatizing Simultaneity from an
   Epistemological Perspective", arXiv:2504.09471 (v8), https://arxiv.org/abs/2504.09471.
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09471.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Speed Competition Applications: 100-Meter Dash and Downhill Skiing

This module formalizes the two speed-competition case studies illustrating ending-timestamp
projection and the orbit-space fit rules: the concurrent 8-athlete 100-meter dash modeled via
complete sequential addition (`⊕|_{1736253600}^{1736253620}`), and the sequential 8-skier
downhill race modeled via complete sequential multiplication (`⊗`). Both models reduce champion
determination to the permutation-invariant `n`-ary minimum operation `raceMinOp`.

## Main declarations

- `raceMinOp`, `raceMinOp_permInvariant`, `raceBinMin_assoc`, `raceBinMin_comm`: the `n`-ary
  minimum operation on `ℝ` and its semigroup and permutation-invariance laws.
- `dashStartTs`, `dashEndTs`, `dashIntervals`, `dashAtomOIE`, `oie100Dash`: the 8-athlete
  100-meter dash model, natural bounds, non-voidness, permutational equivalence across lane
  assignments, order-set bounds `[8, 8!]`, and order-independent winner determination.
- `skiStartTs`, `skiEndTs`, `skiMinDur`, `skiMaxDur`, `skiIntervals`, `skiAtomOIE`,
  `oieDownhill`: the 8-skier downhill race model, non-voidness, singleton projected order
  `{π}`, and start-order-independent winner determination via `raceMinOp`.

## Source correspondence

- `sections/7app_and_comp/7_1_0cs_app.tex` (arXiv:2504.09471v8): binary/n-ary `min`.
- `sections/7app_and_comp/7_1_1hundred.tex` (arXiv:2504.09471v8): 100-meter dash model.
- `sections/7app_and_comp/7_1_2downhill.tex` (arXiv:2504.09471v8): downhill skiing model.
- `sections/7app_and_comp/7_1_3unify.tex` (arXiv:2504.09471v8): unified conclusion.
-/

public section

namespace Papers.arxiv_2504_09471

section RaceMinOperation

/-- The `n`-ary minimum operation on real competition times (`0 < n`), returning the smallest
time among all `n` participants. -/
def raceMinOp (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x

lemma raceMinOp_def (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) :
    raceMinOp n hn x = Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by rfl

/-- `raceMinOp` is at most each individual participant's time. -/
lemma raceMinOp_le (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) :
    raceMinOp n hn x ≤ x i :=
  Finset.inf'_le x (Finset.mem_univ i)

/-- Any lower bound on all participants' times is at most `raceMinOp`. -/
lemma le_raceMinOp (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) {r : ℝ} (h : ∀ i : Fin n, r ≤ x i) :
    r ≤ raceMinOp n hn x :=
  Finset.le_inf' _ _ fun i _ ↦ h i

/-- `raceMinOp` satisfies permutation invariance (`IsPermInvariantOp`). -/
theorem raceMinOp_permInvariant (n : ℕ) (hn : 0 < n) : IsPermInvariantOp (raceMinOp n hn) := by
  intro σ x
  apply le_antisymm
  · exact le_raceMinOp n hn x fun i ↦ by simpa using raceMinOp_le n hn (x ∘ σ) (σ.symm i)
  · exact le_raceMinOp n hn (x ∘ σ) fun i ↦ raceMinOp_le n hn x (σ i)

/-- The underlying binary minimum operation `min : ℝ → ℝ → ℝ` is associative. -/
theorem raceBinMin_assoc (a b c : ℝ) : min (min a b) c = min a (min b c) :=
  min_assoc a b c

/-- The underlying binary minimum operation `min : ℝ → ℝ → ℝ` is commutative. -/
theorem raceBinMin_comm (a b : ℝ) : min a b = min b a :=
  min_comm a b

/-- On two participants, `raceMinOp 2` agrees with the binary minimum `min`. -/
theorem raceMinOp_two (a b : ℝ) : raceMinOp 2 (by decide) ![a, b] = min a b := by
  apply le_antisymm
  · exact le_min (raceMinOp_le 2 (by decide) ![a, b] 0) (raceMinOp_le 2 (by decide) ![a, b] 1)
  · apply le_raceMinOp
    intro i
    fin_cases i
    · exact min_le_left a b
    · exact min_le_right a b

end RaceMinOperation

section HundredMeterDash

/-- Official starting-gun Unix timestamp (`10:00:00` Beijing Time, January 7, 2026) for the
100-meter dash model. -/
def dashStartTs : ℝ := 1736253600

/-- Latest allowed finish timestamp (`+20` seconds) for the 100-meter dash model. -/
def dashEndTs : ℝ := 1736253620

/-- Set of feasible execution intervals `(ts, te)` for each 100-meter dash athlete: within
`[dashStartTs, dashEndTs]` and with duration `te - ts ∈ [9.4, 20]`. -/
def dashIntervals : Set (ℝ × ℝ) :=
  { p | dashStartTs ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ dashEndTs ∧
    (9.4 : ℝ) ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ 20 }

lemma mem_dashIntervals (p : ℝ × ℝ) :
    p ∈ dashIntervals ↔
      dashStartTs ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ dashEndTs ∧
        (9.4 : ℝ) ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ 20 := Iff.rfl

/-- The full-window interval `(dashStartTs, dashEndTs)` is feasible for the 100-meter dash. -/
lemma dashBounds_mem_dashIntervals : (dashStartTs, dashEndTs) ∈ dashIntervals := by
  rw [mem_dashIntervals, dashStartTs, dashEndTs]
  norm_num

/-- Canonical atom label for the `i`-th 100-meter dash athlete. -/
def dashAtomLabel : Fin 8 → String
  | 0 => "athlete_1"
  | 1 => "athlete_2"
  | 2 => "athlete_3"
  | 3 => "athlete_4"
  | 4 => "athlete_5"
  | 5 => "athlete_6"
  | 6 => "athlete_7"
  | 7 => "athlete_8"

/-- Atomic `OIE` representing athlete `i` (`i : Fin 8`) in the 100-meter dash. -/
def dashAtomOIE (i : Fin 8) : OIE ℝ String :=
  OIE.mk [] { l | ∃ p ∈ dashIntervals, l = [p] } dashIntervals { dashAtomLabel i }

/-- Each `dashAtomOIE i` is atomic. -/
theorem dashAtomOIE_isAtom (i : Fin 8) : IsAtomOIE (dashAtomOIE i) := by
  refine ⟨rfl, fun l hl ↦ ?_, Set.encard_singleton _⟩
  rcases hl with ⟨p, _, rfl⟩
  rfl

/-- Each `dashAtomOIE i` satisfies interval consistency. -/
theorem dashAtomOIE_consistent (i : Fin 8) : HasIntervalConsistency (dashAtomOIE i) := by
  rw [hasIntervalConsistency_def]
  ext p
  simp only [dashAtomOIE, OIE.intervals_mk, OIE.details_mk, Set.mem_ofPred_eq]
  constructor
  · intro hp
    exact ⟨[p], ⟨p, hp, rfl⟩, List.cons_ne_nil p [], bound2tuple_singleton p⟩
  · rintro ⟨l, ⟨q, hq, rfl⟩, _, rfl⟩
    simpa [bound2tuple_singleton] using hq

/-- Each `dashAtomOIE i` is well-formed. -/
theorem dashAtomOIE_wellFormed (i : Fin 8) : IsWellFormedOIE (dashAtomOIE i) := by
  refine ⟨dashAtomOIE_consistent i, fun l hl ↦ ?_, fun _ l hl ↦ ?_, fun hc ↦ absurd rfl hc⟩
  · rcases hl with ⟨p, hp, rfl⟩
    refine ⟨List.cons_ne_nil p [], fun q hq ↦ ?_⟩
    rw [List.mem_singleton] at hq
    subst hq
    exact hp.2.1
  · rcases hl with ⟨p, _, rfl⟩
    rfl

/-- Each `dashAtomOIE i` has natural bounds `(dashStartTs, dashEndTs)`. -/
theorem dashAtomOIE_naturalBounds (i : Fin 8) :
    HasNaturalBounds (dashAtomOIE i) dashStartTs dashEndTs := by
  refine ⟨fun hvoid ↦ ?_, ⟨⟨(dashStartTs, dashEndTs), dashBounds_mem_dashIntervals, rfl⟩, ?_⟩,
    ⟨⟨(dashStartTs, dashEndTs), dashBounds_mem_dashIntervals, rfl⟩, ?_⟩⟩
  · have ha : dashAtomLabel i ∈ (OIE.oieVoid : OIE ℝ String).atoms := by
      rw [← hvoid]; exact Set.mem_singleton _
    simp at ha
  · rintro x ⟨p, hp, rfl⟩
    exact hp.1
  · rintro y ⟨p, hp, rfl⟩
    exact hp.2.2.1

/-- No two distinct 100-meter dash athletes share an atom. -/
theorem dashAtomOIE_not_hasAtomConflict : ¬ HasAtomConflict dashAtomOIE := by
  have hne : ∀ i j : Fin 8, i ≠ j → dashAtomLabel i ≠ dashAtomLabel j := by decide
  rw [hasAtomConflict_iff]
  rintro ⟨i, j, hij, hnd⟩
  exact hnd (Set.disjoint_singleton.mpr (hne i j hij))

/-- No 100-meter dash athlete has a void `OIE`. -/
theorem dashAtomOIE_not_hasVoidOperand : ¬ HasVoidOperand dashAtomOIE := by
  rintro ⟨k, hk⟩
  have ha : dashAtomLabel k ∈ (OIE.oieVoid : OIE ℝ String).atoms := by
    rw [← hk]; exact Set.mem_singleton _
  simp at ha

/-- The eight 100-meter dash `OIE` operands are mutually independent under `infeas = ∅`. -/
theorem dashAtomOIE_mutuallyIndependent : IsMutuallyIndependent dashAtomOIE ∅ := by
  refine ⟨by decide, fun i hvoid ↦ dashAtomOIE_not_hasVoidOperand ⟨i, hvoid⟩, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro l ⟨_, _, hinf⟩
  exact hinf

/-- Complete sequential addition model `oie_{100dash}` of the 8-athlete 100-meter dash under
lane permutation `π`. -/
noncomputable def oie100Dash (π : IdxTuple 8) : OIE ℝ String :=
  completeSeqAdd dashAtomOIE ∅ π dashStartTs dashEndTs

/-- `oie100Dash π` coincides with natural complete sequential addition. -/
theorem oie100Dash_eq_natCompleteSeqAdd (π : IdxTuple 8) :
    oie100Dash π = natCompleteSeqAdd dashAtomOIE ∅ π :=
  (natCompleteSeqAdd_eq_completeSeqAdd (by decide) ∅ π
    (fun i ↦ dashAtomOIE_naturalBounds i)).symm

/-- For every lane assignment `π`, `oie100Dash π` is non-void. -/
theorem oie100Dash_nonvoid (π : IdxTuple 8) : oie100Dash π ≠ OIE.oieVoid := by
  let l₀ : List (ℝ × ℝ) := List.ofFn (fun _ : Fin 8 ↦ (dashStartTs, dashEndTs))
  have hl₀_fs : l₀ ∈ feasibleTuples dashAtomOIE ∅ π := by
    refine ⟨?_, by rintro ⟨_, _, hinf⟩; exact hinf⟩
    rw [natIsoCP_mem_iff]
    refine ⟨by decide, List.length_ofFn, fun k ↦ ?_⟩
    dsimp only [l₀]
    rw [List.getElem_ofFn]
    exact dashBounds_mem_dashIntervals
  have hl₀_bd : ∀ p ∈ l₀, dashStartTs ≤ p.1 ∧ p.2 ≤ dashEndTs := fun p hp ↦ by
    rw [List.mem_ofFn] at hp
    rcases hp with ⟨_, rfl⟩
    exact ⟨le_rfl, le_rfl⟩
  have hl₀_dom : l₀ ∈ domainFilteredSubset 8 dashStartTs dashEndTs
      (feasibleTuples dashAtomOIE ∅ π) := by
    rw [domainFilteredSubset_mem_iff]
    exact ⟨by decide, hl₀_fs, List.length_ofFn, hl₀_bd,
      fun k ↦ ⟨l₀, ⟨hl₀_fs, List.length_ofFn, hl₀_bd⟩, List.length_ofFn, by
        dsimp only [l₀]; rw [List.getElem_ofFn]⟩,
      fun k ↦ ⟨l₀, ⟨hl₀_fs, List.length_ofFn, hl₀_bd⟩, List.length_ofFn, by
        dsimp only [l₀]; rw [List.getElem_ofFn]⟩⟩
  rw [oie100Dash, ne_eq, completeSeqAdd_eq_void_iff]
  push Not
  exact ⟨by decide, dashAtomOIE_not_hasAtomConflict, dashAtomOIE_not_hasVoidOperand,
    ⟨l₀, hl₀_fs⟩, ⟨l₀, hl₀_dom⟩⟩

/-- Any two lane assignments `π₁, π₂` produce permutationally equivalent 100-meter dash `OIE`s. -/
theorem oie100Dash_permEquiv (π₁ π₂ : IdxTuple 8) :
    PermEquiv (oie100Dash π₁) (oie100Dash π₂) :=
  completeSeqAdd_permEquiv dashAtomOIE ∅ π₁ π₂ dashStartTs dashEndTs

/-- The number of admissible finish-timestamp orderings in `oie100Dash π` lies in `[8, 8!]`. -/
theorem oie100Dash_projectedOrder_bounds (π : IdxTuple 8) :
    8 ≤ (projectedOrderFinset π (oie100Dash π)).card ∧
      (projectedOrderFinset π (oie100Dash π)).card ≤ Nat.factorial 8 :=
  projectedOrderFinset_add_bounds dashAtomOIE ∅ π dashStartTs dashEndTs (oie100Dash_nonvoid π)

/-- Under any lane assignment `π` and any athlete duration tuple `durations`, every projected
winner-selection expression in `oie100Dash π` equals `raceMinOp 8 _ durations`, and this
singleton set is invariant across all lane assignments in the orbit space. -/
theorem oie100Dash_unique_winner (π : IdxTuple 8) (durations : Fin 8 → ℝ) :
    projectedOpSet π (oie100Dash π) (raceMinOp 8 (by decide)) durations =
      {raceMinOp 8 (by decide) durations} ∧
    (∀ π' : IdxTuple 8,
      projectedOpSet π' (oie100Dash π') (raceMinOp 8 (by decide)) durations =
        projectedOpSet π (oie100Dash π) (raceMinOp 8 (by decide)) durations) := by
  refine ⟨(fit_add_of_permInvariant dashAtomOIE ∅ π dashStartTs dashEndTs
      (raceMinOp_permInvariant 8 (by decide)) durations).2 (oie100Dash_nonvoid π),
    fun π' ↦ projectedOpSet_completeSeqAdd_perm dashAtomOIE ∅ π' π dashStartTs dashEndTs
      (raceMinOp 8 (by decide)) durations⟩

end HundredMeterDash

section DownhillSkiing

/-- Official start Unix timestamp (`10:00:00` Beijing Time, January 7, 2026) for the downhill
skiing model. -/
def skiStartTs : ℝ := 1736253600

/-- Latest allowed finish timestamp (`+1200` seconds = 20 minutes) for downhill skiing. -/
def skiEndTs : ℝ := 1736254800

/-- Minimum per-skier run duration (`90` seconds). -/
def skiMinDur : ℝ := 90

/-- Maximum per-skier run duration (`120` seconds). -/
def skiMaxDur : ℝ := 120

/-- Set of feasible execution intervals `(ts, te)` for each downhill skier: within
`[skiStartTs, skiEndTs]` and with duration `te - ts ∈ [90, 120]`. -/
def skiIntervals : Set (ℝ × ℝ) :=
  { p | skiStartTs ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ skiEndTs ∧
    skiMinDur ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ skiMaxDur }

lemma mem_skiIntervals (p : ℝ × ℝ) :
    p ∈ skiIntervals ↔
      skiStartTs ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ skiEndTs ∧
        skiMinDur ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ skiMaxDur := Iff.rfl

/-- Canonical atom label for the `i`-th downhill skier. -/
def skiAtomLabel : Fin 8 → String
  | 0 => "skier_1"
  | 1 => "skier_2"
  | 2 => "skier_3"
  | 3 => "skier_4"
  | 4 => "skier_5"
  | 5 => "skier_6"
  | 6 => "skier_7"
  | 7 => "skier_8"

/-- Atomic `OIE` representing skier `i` (`i : Fin 8`) in the downhill skiing model. -/
def skiAtomOIE (i : Fin 8) : OIE ℝ String :=
  OIE.mk [] { l | ∃ p ∈ skiIntervals, l = [p] } skiIntervals { skiAtomLabel i }

/-- Each `skiAtomOIE i` is atomic. -/
theorem skiAtomOIE_isAtom (i : Fin 8) : IsAtomOIE (skiAtomOIE i) := by
  refine ⟨rfl, fun l hl ↦ ?_, Set.encard_singleton _⟩
  rcases hl with ⟨p, _, rfl⟩
  rfl

/-- Each `skiAtomOIE i` satisfies interval consistency. -/
theorem skiAtomOIE_consistent (i : Fin 8) : HasIntervalConsistency (skiAtomOIE i) := by
  rw [hasIntervalConsistency_def]
  ext p
  simp only [skiAtomOIE, OIE.intervals_mk, OIE.details_mk, Set.mem_ofPred_eq]
  constructor
  · intro hp
    exact ⟨[p], ⟨p, hp, rfl⟩, List.cons_ne_nil p [], bound2tuple_singleton p⟩
  · rintro ⟨l, ⟨q, hq, rfl⟩, _, rfl⟩
    simpa [bound2tuple_singleton] using hq

/-- Each `skiAtomOIE i` is well-formed. -/
theorem skiAtomOIE_wellFormed (i : Fin 8) : IsWellFormedOIE (skiAtomOIE i) := by
  refine ⟨skiAtomOIE_consistent i, fun l hl ↦ ?_, fun _ l hl ↦ ?_, fun hc ↦ absurd rfl hc⟩
  · rcases hl with ⟨p, hp, rfl⟩
    refine ⟨List.cons_ne_nil p [], fun q hq ↦ ?_⟩
    rw [List.mem_singleton] at hq
    subst hq
    exact hp.2.1
  · rcases hl with ⟨p, _, rfl⟩
    rfl

/-- No two distinct downhill skiers share an atom. -/
theorem skiAtomOIE_not_hasAtomConflict : ¬ HasAtomConflict skiAtomOIE := by
  have hne : ∀ i j : Fin 8, i ≠ j → skiAtomLabel i ≠ skiAtomLabel j := by decide
  rw [hasAtomConflict_iff]
  rintro ⟨i, j, hij, hnd⟩
  exact hnd (Set.disjoint_singleton.mpr (hne i j hij))

/-- No downhill skier has a void `OIE`. -/
theorem skiAtomOIE_not_hasVoidOperand : ¬ HasVoidOperand skiAtomOIE := by
  rintro ⟨k, hk⟩
  have ha : skiAtomLabel k ∈ (OIE.oieVoid : OIE ℝ String).atoms := by
    rw [← hk]; exact Set.mem_singleton _
  simp at ha

/-- The eight downhill skier `OIE` operands are mutually independent under `infeas = ∅`. -/
theorem skiAtomOIE_mutuallyIndependent : IsMutuallyIndependent skiAtomOIE ∅ := by
  refine ⟨by decide, fun i hvoid ↦ skiAtomOIE_not_hasVoidOperand ⟨i, hvoid⟩, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro l ⟨_, _, hinf⟩
  exact hinf

/-- Complete sequential multiplication model `oie_{downhill}` of the 8-skier downhill race
under start-order permutation `π`. -/
noncomputable def oieDownhill (π : IdxTuple 8) : OIE ℝ String :=
  completeSeqMul skiAtomOIE ∅ π

/-- For every start order `π`, `oieDownhill π` is non-void (witnessed by consecutive 100-second
slots `[1736253600 + 100k, 1736253600 + 100(k + 1))`). -/
theorem oieDownhill_nonvoid (π : IdxTuple 8) : oieDownhill π ≠ OIE.oieVoid := by
  let f : Fin 8 → ℝ × ℝ := fun k ↦
    (skiStartTs + (k.1 : ℝ) * 100, skiStartTs + ((k.1 : ℝ) + 1) * 100)
  let l₀ : List (ℝ × ℝ) := List.ofFn f
  have hf_mem : ∀ k : Fin 8, f k ∈ skiIntervals := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
    have hk7 : (k.1 : ℝ) ≤ 7 := by exact_mod_cast Nat.le_pred_of_lt k.2
    rw [mem_skiIntervals]
    dsimp only [f]
    refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
    · rw [skiStartTs, skiEndTs]; linarith
    · rw [skiMinDur]; linarith
    · rw [skiMaxDur]; linarith
  have hl₀_fs : l₀ ∈ feasibleTuples skiAtomOIE ∅ π := by
    refine ⟨?_, by rintro ⟨_, _, hinf⟩; exact hinf⟩
    rw [natIsoCP_mem_iff]
    refine ⟨by decide, List.length_ofFn, fun k ↦ ?_⟩
    dsimp only [l₀]
    rw [List.getElem_ofFn]
    exact hf_mem k
  have hl₀_asc : l₀ ∈ ascOrderFilteredSubset (feasibleTuples skiAtomOIE ∅ π) := by
    refine ⟨hl₀_fs, ?_, ?_⟩
    · exact List.ne_nil_of_length_pos (by simp [l₀])
    · refine List.pairwise_ofFn.mpr fun i j hij ↦ ?_
      have hij_nat : i.1 + 1 ≤ j.1 := hij
      have hij_real : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hij_nat
      dsimp only [f]
      linarith
  rw [oieDownhill, ne_eq, completeSeqMul_eq_void_iff]
  push Not
  exact ⟨by decide, skiAtomOIE_not_hasAtomConflict, skiAtomOIE_not_hasVoidOperand,
    ⟨l₀, hl₀_fs⟩, ⟨l₀, hl₀_asc⟩⟩

/-- For every start order `π`, `oieDownhill π` determines a unique projected operand order `{π}`
of cardinality `1`. -/
theorem oieDownhill_projectedOrder_singleton (π : IdxTuple 8) :
    projectedOrderSet π (oieDownhill π) = {π} ∧
      (projectedOrderFinset π (oieDownhill π)).card = 1 :=
  projectedOrderFinset_mul_eq_singleton skiAtomOIE ∅ π (oieDownhill_nonvoid π)
    (fun _ _ hp ↦ hp.2.1)

/-- For every start order `π` and operand vector `opr`, `projectedOpTuples` for `oieDownhill π`
is the singleton ordered strictly by `π`. -/
theorem oieDownhill_projectedOpTuples_singleton {Ω : Type*} (π : IdxTuple 8) (opr : Fin 8 → Ω) :
    projectedOpTuples π (oieDownhill π) opr = {fun k : Fin 8 ↦ opr (π k)} := by
  have hsing := (oieDownhill_projectedOrder_singleton π).1
  ext x
  simp [hsing, eq_comm]

/-- For every start order `π` and every skier duration tuple `durations`, the projected operation
set for `oieDownhill π` under `raceMinOp 8` is the singleton `{raceMinOp 8 _ durations}` and is
invariant across all start orders `π'`. -/
theorem oieDownhill_unique_winner (π : IdxTuple 8) (durations : Fin 8 → ℝ) :
    projectedOpSet π (oieDownhill π) (raceMinOp 8 (by decide)) durations =
      {raceMinOp 8 (by decide) durations} ∧
    (∀ π' : IdxTuple 8,
      projectedOpSet π' (oieDownhill π') (raceMinOp 8 (by decide)) durations =
        projectedOpSet π (oieDownhill π) (raceMinOp 8 (by decide)) durations) := by
  have hsing : ∀ τ : IdxTuple 8,
      projectedOpSet τ (oieDownhill τ) (raceMinOp 8 (by decide)) durations =
        {raceMinOp 8 (by decide) durations} := fun τ ↦ by
    rw [oieDownhill, fit_mul_unique skiAtomOIE ∅ τ (oieDownhill_nonvoid τ)
      (fun _ _ hp ↦ hp.2.1) (raceMinOp 8 (by decide)) durations]
    exact congrArg singleton (raceMinOp_permInvariant 8 (by decide) τ durations)
  refine ⟨hsing π, fun π' ↦ (hsing π').trans (hsing π).symm⟩

end DownhillSkiing

end Papers.arxiv_2504_09471
