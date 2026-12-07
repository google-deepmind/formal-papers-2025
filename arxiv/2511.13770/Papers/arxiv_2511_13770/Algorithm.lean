module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehan Im, Daniel Delahaye, David
   Fridovich-Keil, Ufuk Topcu, "Game-theoretic Regulated Decentralized Coordination for Airspace
   Sector Overload Mitigation", arXiv:2511.13770 (v3), https://arxiv.org/abs/2511.13770.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13770.Convergence

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Decentralized Overload Mitigation Algorithm

This module formalizes Algorithm 1 and the local admissible best-response optimization problem
(Eq. (17)) from Section 5 of Im, Delahaye, Fridovich-Keil, and Topcu (`arXiv:2511.13770v3`),
together with proofs of finite-step termination and equilibrium / feasibility soundness.

## Main declarations

- `Papers.arxiv_2511_13770.AirspaceOverloadModel.chooseAdmissibleBestResponse`: existence and
  selection of an optimal admissible best response (`IsAdmissibleBestResponse`) for agent `i` at
  any feasible profile `x ∈ A^n` (Eq. (17)).
- `Papers.arxiv_2511_13770.AirspaceOverloadModel.SweepState`,
  `Papers.arxiv_2511_13770.AirspaceOverloadModel.domAgentStep`,
  `Papers.arxiv_2511_13770.AirspaceOverloadModel.domSweep`,
  `Papers.arxiv_2511_13770.AirspaceOverloadModel.runDOM`: sequential round-robin best-response
  sweep with early feasibility termination and bounded-round execution of Algorithm 1.
- `Papers.arxiv_2511_13770.AirspaceOverloadModel.runDOM_sound_and_terminates`: proof that
  Algorithm 1 terminates within at most `(|M| * |T| + 1) * |A|^|F| + 1` sweeps and returns a
  feasible schedule `x_out ∈ A^n` that does not introduce new overloads (`O(x_out) ⊆ O(x₀)`) and
  is either overload-free (`IsFeasible`) or a pure Nash equilibrium with respect to the admissible
  action set induced by Definition 4 (`IsAdmissibleNashEquilibrium`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.13770v3`):

- Equation (17) (`main.tex`):
  `chooseAdmissibleBestResponse`, `chooseAdmissibleBestResponse_spec`.
- Algorithm 1 and Sections 5.1–5.3 (`main.tex`):
  `SweepState`, `domAgentStep`, `domSweep`, `runDOM`, `domSweep_spec`,
  `runDOM_sound_and_terminates`.
-/

public section

namespace Papers.arxiv_2511_13770

namespace AirspaceOverloadModel

variable {M F T : Type*} [Fintype M] [DecidableEq M] [Fintype F] [Fintype T]

/-- Noncomputable solver for the local best-response subproblem (Eq. (17)):
selects a minimum-cost admissible action for agent `i` at `x ∈ A^n`. -/
@[nolint defsWithUnderscore]
noncomputable def chooseAdmissibleBestResponse (m : AirspaceOverloadModel M F T) (κ : ℝ)
    {x : F → ℝ} (hx : x ∈ m.jointFeasibleSet) (i : M) : AgentAction m.owner i :=
  (Finset.exists_min_image (m.admissibleActionFinset x i)
    (fun a ↦ m.agentCost κ i (unilateralUpdate m.owner x i a))
    (m.admissibleActionFinset_nonempty hx i)).choose

/-- Specification of `chooseAdmissibleBestResponse`: the chosen action solves Equation (17)
(`IsAdmissibleBestResponse`). -/
theorem chooseAdmissibleBestResponse_spec (m : AirspaceOverloadModel M F T) (κ : ℝ)
    {x : F → ℝ} (hx : x ∈ m.jointFeasibleSet) (i : M) :
    m.IsAdmissibleBestResponse κ x i (m.chooseAdmissibleBestResponse κ hx i) := by
  have hspec := (Finset.exists_min_image (m.admissibleActionFinset x i)
    (fun a ↦ m.agentCost κ i (unilateralUpdate m.owner x i a))
    (m.admissibleActionFinset_nonempty hx i)).choose_spec
  rw [isAdmissibleBestResponse_def]
  exact ⟨(m.mem_admissibleActionFinset_iff).mp hspec.1,
    fun b hb ↦ hspec.2 b ((m.mem_admissibleActionFinset_iff).mpr hb)⟩

/-- Internal loop state for one sequential pass of Algorithm 1: current
joint schedule `profile`, whether any agent strictly improved its cost during the pass
(`improved`), and whether an overload-free feasible schedule was reached (`earlyStopped`). -/
structure SweepState (F : Type*) where
  /-- Current joint departure-delay profile `x^(t)`. -/
  profile : F → ℝ
  /-- True if at least one agent performed a strict cost-improving update in the current sweep. -/
  improved : Bool
  /-- True if `IsFeasible` triggered early termination during the current sweep. -/
  earlyStopped : Bool

attribute [nolint defsWithUnderscore]
  SweepState.profile SweepState.improved SweepState.earlyStopped

/-- Single inner-loop step for agent `i` in Algorithm 1 (lines 7–14). -/
@[nolint defsWithUnderscore]
noncomputable def domAgentStep (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (st : SweepState F) (i : M) : SweepState F :=
  by classical
  exact if st.earlyStopped then st
  else
    if hx : st.profile ∈ m.jointFeasibleSet then
      let aCand := m.chooseAdmissibleBestResponse κ hx i
      let xCand := unilateralUpdate m.owner st.profile i aCand
      let st' : SweepState F :=
        if m.agentCost κ i xCand < m.agentCost κ i st.profile then
          { profile := xCand, improved := true, earlyStopped := false }
        else
          st
      if m.IsFeasible st'.profile then
        { st' with earlyStopped := true }
      else
        st'
    else
      st

/-- One full sequential sweep over `order : List M` (lines 5–15 of Algorithm 1). -/
@[nolint defsWithUnderscore]
noncomputable def domSweep (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (order : List M) (x : F → ℝ) : SweepState F :=
  order.foldl (m.domAgentStep κ) { profile := x, improved := false, earlyStopped := false }

/-- Multi-round execution of Algorithm 1 up to `fuel` outer sweeps. -/
@[nolint defsWithUnderscore]
noncomputable def runDOM (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (order : List M) : ℕ → (F → ℝ) → SweepState F
  | 0, x => { profile := x, improved := false, earlyStopped := false }
  | fuel + 1, x =>
    let st := m.domSweep κ order x
    if st.earlyStopped || !st.improved then st
    else m.runDOM κ order fuel st.profile

private lemma domAgentStep_earlyStopped_mono (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (st : SweepState F) (i : M) :
    st.earlyStopped = true → (m.domAgentStep κ st i).earlyStopped = true := by
  intro h
  classical
  simp only [domAgentStep, h, ↓reduceIte]

private lemma domAgentStep_improved_mono (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (st : SweepState F) (i : M) :
    st.improved = true → (m.domAgentStep κ st i).improved = true := by
  intro h
  classical
  simp only [domAgentStep]
  split_ifs <;> simp [h]

private lemma foldl_earlyStopped_mono (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (order : List M) (st : SweepState F) :
    st.earlyStopped = true → (order.foldl (m.domAgentStep κ) st).earlyStopped = true := by
  induction order generalizing st with
  | nil => exact id
  | cons i rest ih =>
    intro h
    simp only [List.foldl_cons]
    exact ih _ (m.domAgentStep_earlyStopped_mono κ st i h)

private lemma foldl_improved_mono (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (order : List M) (st : SweepState F) :
    st.improved = true → (order.foldl (m.domAgentStep κ) st).improved = true := by
  induction order generalizing st with
  | nil => exact id
  | cons i rest ih =>
    intro h
    simp only [List.foldl_cons]
    exact ih _ (m.domAgentStep_improved_mono κ st i h)

/-- Single-step invariant for `domAgentStep`: preserves `jointFeasibleSet`, shrinks or preserves
`overloadedPairs`, validates `earlyStopped`, either keeps `profile` fixed (with `improved`
unchanged) or takes a `RestrictedBestResponseStep` (setting `improved = true`), and certifies
local optimality when `improved` stays `false`. -/
private lemma domAgentStep_invariant (m : AirspaceOverloadModel M F T) (κ : ℝ)
    {st : SweepState F} (hx : st.profile ∈ m.jointFeasibleSet)
    (hfeas0 : st.earlyStopped = true → m.IsFeasible st.profile) (i : M) :
    (m.domAgentStep κ st i).profile ∈ m.jointFeasibleSet ∧
      m.overloadedPairs (m.domAgentStep κ st i).profile ⊆ m.overloadedPairs st.profile ∧
      ((m.domAgentStep κ st i).earlyStopped = true →
        m.IsFeasible (m.domAgentStep κ st i).profile) ∧
      (((m.domAgentStep κ st i).profile = st.profile ∧
          (m.domAgentStep κ st i).improved = st.improved) ∨
        (m.RestrictedBestResponseStep κ st.profile (m.domAgentStep κ st i).profile ∧
          (m.domAgentStep κ st i).improved = true)) ∧
      (st.earlyStopped = false → (m.domAgentStep κ st i).earlyStopped = false →
        (m.domAgentStep κ st i).improved = false →
        ∀ b ∈ m.admissibleActionSet st.profile i,
          m.agentCost κ i st.profile ≤
            m.agentCost κ i (unilateralUpdate m.owner st.profile i b)) := by
  classical
  rw [domAgentStep]
  split_ifs with hstop
  · exact ⟨hx, Finset.Subset.refl _, fun _ ↦ hfeas0 hstop, Or.inl ⟨rfl, rfl⟩,
      fun hf _ _ ↦ absurd (hstop.symm.trans hf) (by decide)⟩
  · dsimp only
    split_ifs with hcost hfeas hfeas'
    · have hbr := m.chooseAdmissibleBestResponse_spec κ hx i
      have hstep : m.RestrictedBestResponseStep κ st.profile
          (unilateralUpdate m.owner st.profile i (m.chooseAdmissibleBestResponse κ hx i)) := by
        rw [restrictedBestResponseStep_def]
        exact ⟨hx, i, _, hbr, rfl, hcost⟩
      refine ⟨hstep.right_mem, m.overloadedPairs_subset_of_isNoNewOverload hbr.isNoNewOverload,
        fun _ ↦ hfeas, Or.inr ⟨hstep, rfl⟩, fun _ hstop' _ ↦ absurd hstop' (by decide)⟩
    · have hbr := m.chooseAdmissibleBestResponse_spec κ hx i
      have hstep : m.RestrictedBestResponseStep κ st.profile
          (unilateralUpdate m.owner st.profile i (m.chooseAdmissibleBestResponse κ hx i)) := by
        rw [restrictedBestResponseStep_def]
        exact ⟨hx, i, _, hbr, rfl, hcost⟩
      refine ⟨hstep.right_mem, m.overloadedPairs_subset_of_isNoNewOverload hbr.isNoNewOverload,
        fun h ↦ False.elim h, Or.inr ⟨hstep, rfl⟩,
        fun _ _ himp ↦ absurd himp (by decide)⟩
    · exact ⟨hx, Finset.Subset.refl _, fun _ ↦ hfeas', Or.inl ⟨rfl, rfl⟩,
        fun _ hstop' _ ↦ absurd hstop' (by decide)⟩
    · have hbr := m.chooseAdmissibleBestResponse_spec κ hx i
      refine ⟨hx, Finset.Subset.refl _, fun h ↦ absurd h hstop,
        Or.inl ⟨rfl, rfl⟩, fun _ _ _ b hb ↦ (le_of_not_gt hcost).trans (hbr.le hb)⟩

/-- Reachability by zero or more `RestrictedBestResponseStep`s from `x` to `y`. -/
@[nolint defsWithUnderscore]
def ReachableRestrictedBR (m : AirspaceOverloadModel M F T) (κ : ℝ) (x y : F → ℝ) : Prop :=
  ∃ (k : ℕ) (path : Fin (k + 1) → F → ℝ),
    path 0 = x ∧ path (Fin.last k) = y ∧ m.IsRestrictedBestResponsePath κ path

/-- Definitional equality for `ReachableRestrictedBR`. -/
theorem reachableRestrictedBR_def (m : AirspaceOverloadModel M F T) (κ : ℝ) (x y : F → ℝ) :
    m.ReachableRestrictedBR κ x y =
      (∃ (k : ℕ) (path : Fin (k + 1) → F → ℝ),
        path 0 = x ∧ path (Fin.last k) = y ∧ m.IsRestrictedBestResponsePath κ path) := by rfl

private lemma isRestrictedBestResponsePath_snoc (m : AirspaceOverloadModel M F T) (κ : ℝ) {k : ℕ}
    {path : Fin (k + 1) → F → ℝ} (hpath : m.IsRestrictedBestResponsePath κ path) {z : F → ℝ}
    (hyz : m.RestrictedBestResponseStep κ (path (Fin.last k)) z) :
    m.IsRestrictedBestResponsePath κ (Fin.snoc path z) := by
  rw [isRestrictedBestResponsePath_def] at hpath ⊢
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun s ↦ ?_) t
    · simpa only [Fin.snoc_last] using hyz.right_mem
    · simpa only [Fin.snoc_castSucc] using hpath.1 s
  · refine Fin.lastCases ?_ (fun s ↦ ?_) t
    · have hlast_succ : (Fin.last k).succ = Fin.last (k + 1) := rfl
      simp only [hlast_succ, Fin.snoc_last, Fin.snoc_castSucc]
      exact hyz
    · have hsucc : s.castSucc.succ = s.succ.castSucc := Fin.castSucc_succ s
      simp only [hsucc, Fin.snoc_castSucc]
      exact hpath.2 s

private lemma reachableRestrictedBR_refl (m : AirspaceOverloadModel M F T) (κ : ℝ)
    {x : F → ℝ} (hx : x ∈ m.jointFeasibleSet) :
    m.ReachableRestrictedBR κ x x := by
  refine ⟨0, fun _ ↦ x, rfl, rfl, ?_⟩
  rw [isRestrictedBestResponsePath_def]
  exact ⟨fun _ ↦ hx, fun t ↦ Fin.elim0 t⟩

private lemma reachableRestrictedBR_snoc (m : AirspaceOverloadModel M F T) (κ : ℝ)
    {x y z : F → ℝ} (hxy : m.ReachableRestrictedBR κ x y)
    (hyz : m.RestrictedBestResponseStep κ y z) :
    m.ReachableRestrictedBR κ x z := by
  rcases hxy with ⟨k, path, h0, hlast, hpath⟩
  refine ⟨k + 1, Fin.snoc path z, ?_, by simp,
    m.isRestrictedBestResponsePath_snoc κ hpath (hlast ▸ hyz)⟩
  have hzero : (0 : Fin (k + 1 + 1)) = (0 : Fin (k + 1)).castSucc := rfl
  simp only [hzero, Fin.snoc_castSucc, h0]

private lemma reachableRestrictedBR_trans (m : AirspaceOverloadModel M F T) (κ : ℝ)
    {x y z : F → ℝ} (hxy : m.ReachableRestrictedBR κ x y)
    (hyz : m.ReachableRestrictedBR κ y z) :
    m.ReachableRestrictedBR κ x z := by
  rcases hyz with ⟨k, path, h0, hlast, hpath⟩
  subst h0 hlast
  induction k with
  | zero =>
    have heq : path (Fin.last 0) = path 0 := rfl
    rw [heq]
    exact hxy
  | succ k ih =>
    rw [isRestrictedBestResponsePath_def] at hpath
    let prefixPath : Fin (k + 1) → F → ℝ := fun t ↦ path t.castSucc
    have hprefix : m.IsRestrictedBestResponsePath κ prefixPath := by
      rw [isRestrictedBestResponsePath_def]
      exact ⟨fun t ↦ hpath.1 t.castSucc, fun t ↦ hpath.2 t.castSucc⟩
    have hstep_last : m.RestrictedBestResponseStep κ (path (Fin.last k).castSucc)
        (path (Fin.last (k + 1))) :=
      hpath.2 (Fin.last k)
    exact m.reachableRestrictedBR_snoc κ (ih prefixPath hprefix hxy) hstep_last

private lemma reachableRestrictedBR_concat_exact (m : AirspaceOverloadModel M F T) (κ : ℝ)
    {x y z : F → ℝ} {k₁ k₂ : ℕ}
    {p₁ : Fin (k₁ + 1) → F → ℝ} (hp₁0 : p₁ 0 = x) (hp₁l : p₁ (Fin.last k₁) = y)
    (hp₁ : m.IsRestrictedBestResponsePath κ p₁)
    {p₂ : Fin (k₂ + 1) → F → ℝ} (hp₂0 : p₂ 0 = y) (hp₂l : p₂ (Fin.last k₂) = z)
    (hp₂ : m.IsRestrictedBestResponsePath κ p₂) :
    ∃ (path : Fin (k₁ + k₂ + 1) → F → ℝ),
      path 0 = x ∧ path (Fin.last (k₁ + k₂)) = z ∧ m.IsRestrictedBestResponsePath κ path := by
  induction k₂ generalizing z with
  | zero =>
    have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
    have hyz : y = z := hp₂0.symm.trans (h0 ▸ hp₂l)
    subst hyz
    exact ⟨p₁, hp₁0, hp₁l, hp₁⟩
  | succ k₂ ih =>
    rw [isRestrictedBestResponsePath_def] at hp₂
    let pref : Fin (k₂ + 1) → F → ℝ := fun t ↦ p₂ t.castSucc
    have hpref : m.IsRestrictedBestResponsePath κ pref := by
      rw [isRestrictedBestResponsePath_def]
      exact ⟨fun t ↦ hp₂.1 t.castSucc, fun t ↦ hp₂.2 t.castSucc⟩
    rcases ih hp₂0 rfl hpref with ⟨p', hp'0, hp'l, hp'⟩
    have hstep : m.RestrictedBestResponseStep κ (p' (Fin.last (k₁ + k₂))) z := by
      have hs := hp₂.2 (Fin.last k₂)
      have hlast_succ : (Fin.last k₂).succ = Fin.last (k₂ + 1) := rfl
      rw [hlast_succ, hp₂l] at hs
      simpa only [hp'l] using hs
    refine ⟨Fin.snoc p' z, ?_, by simp, m.isRestrictedBestResponsePath_snoc κ hp' hstep⟩
    have hzero : (0 : Fin ((k₁ + k₂) + 1 + 1)) = (0 : Fin ((k₁ + k₂) + 1)).castSucc := rfl
    simp only [hzero, Fin.snoc_castSucc, hp'0]

private lemma reachableRestrictedBR_cons_step (m : AirspaceOverloadModel M F T) (κ : ℝ)
    {x y z : F → ℝ} (hxy : m.RestrictedBestResponseStep κ x y)
    (hyz : m.ReachableRestrictedBR κ y z) :
    ∃ (k : ℕ) (path : Fin (k + 1) → F → ℝ),
      0 < k ∧ path 0 = x ∧ path (Fin.last k) = z ∧ m.IsRestrictedBestResponsePath κ path := by
  let p₁ : Fin (1 + 1) → F → ℝ := fun t ↦ if t.1 = 0 then x else y
  have hp₁ : m.IsRestrictedBestResponsePath κ p₁ := by
    rw [isRestrictedBestResponsePath_def]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · fin_cases t
      · simpa [p₁] using hxy.toRestrictedStep.left_mem
      · simpa [p₁] using hxy.right_mem
    · fin_cases t
      simpa [p₁] using hxy
  rcases hyz with ⟨k, p₂, hp₂0, hp₂l, hp₂⟩
  rcases m.reachableRestrictedBR_concat_exact κ
      (show p₁ 0 = x by simp [p₁]) (show p₁ (Fin.last 1) = y by simp [p₁]) hp₁
      hp₂0 hp₂l hp₂ with ⟨path, h0, hlast, hpath⟩
  exact ⟨1 + k, path, (Nat.zero_lt_succ k).trans_eq (Nat.add_comm k 1), h0, hlast, hpath⟩

/-- Sweep-level invariant across `order.foldl (m.domAgentStep κ) st`. -/
private lemma foldl_domAgentStep_invariant (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (order : List M) {st : SweepState F} (hx : st.profile ∈ m.jointFeasibleSet)
    (hfeas0 : st.earlyStopped = true → m.IsFeasible st.profile) :
    let st' := order.foldl (m.domAgentStep κ) st
    st'.profile ∈ m.jointFeasibleSet ∧
      m.overloadedPairs st'.profile ⊆ m.overloadedPairs st.profile ∧
      (st'.earlyStopped = true → m.IsFeasible st'.profile) ∧
      m.ReachableRestrictedBR κ st.profile st'.profile ∧
      (st.improved = false → st'.improved = true →
        ∃ (k : ℕ) (path : Fin (k + 1) → F → ℝ),
          0 < k ∧ path 0 = st.profile ∧ path (Fin.last k) = st'.profile ∧
            m.IsRestrictedBestResponsePath κ path) ∧
      (st.earlyStopped = false → st'.earlyStopped = false → st'.improved = false →
        st'.profile = st.profile ∧
          ∀ i ∈ order, ∀ b ∈ m.admissibleActionSet st.profile i,
            m.agentCost κ i st.profile ≤
              m.agentCost κ i (unilateralUpdate m.owner st.profile i b)) := by
  induction order generalizing st with
  | nil =>
    simp only [List.foldl_nil]
    refine ⟨hx, Finset.Subset.refl _, hfeas0,
      m.reachableRestrictedBR_refl κ hx,
      fun hf ht ↦ by rw [hf] at ht; exact absurd ht Bool.false_ne_true,
      fun _ _ _ ↦ ⟨trivial, fun i hi ↦ by simp at hi⟩⟩
  | cons i rest ih =>
    simp only [List.foldl_cons]
    have h1 := m.domAgentStep_invariant κ hx hfeas0 i
    have h2 := ih h1.1 h1.2.2.1
    refine ⟨h2.1, h2.2.1.trans h1.2.1, h2.2.2.1, ?_, ?_, ?_⟩
    · rcases h1.2.2.2.1 with ⟨heq, -⟩ | ⟨hstep, -⟩
      · simpa only [heq] using h2.2.2.2.1
      · exact m.reachableRestrictedBR_trans κ
          (m.reachableRestrictedBR_snoc κ (m.reachableRestrictedBR_refl κ hx) hstep)
          h2.2.2.2.1
    · intro himp0 himp2
      rcases h1.2.2.2.1 with ⟨hprof1, himp1⟩ | ⟨hstep1, -⟩
      · have hpath2 := h2.2.2.2.2.1 (himp1.trans himp0) himp2
        simpa only [hprof1] using hpath2
      · exact m.reachableRestrictedBR_cons_step κ hstep1 h2.2.2.2.1
    · intro hstop0 hstop2 himp2
      have hstop1 : (m.domAgentStep κ st i).earlyStopped = false := by
        cases h : (m.domAgentStep κ st i).earlyStopped
        · rfl
        · exfalso
          have hst2 := m.foldl_earlyStopped_mono κ rest (m.domAgentStep κ st i) h
          rw [hstop2] at hst2
          exact Bool.false_ne_true hst2
      have himp1 : (m.domAgentStep κ st i).improved = false := by
        cases h : (m.domAgentStep κ st i).improved
        · rfl
        · exfalso
          have him2 := m.foldl_improved_mono κ rest (m.domAgentStep κ st i) h
          rw [himp2] at him2
          exact Bool.false_ne_true him2
      rcases h1.2.2.2.1 with ⟨hprof1, -⟩ | ⟨-, himp1_t⟩
      · rcases h2.2.2.2.2.2 hstop1 hstop2 himp2 with ⟨hprof2, hall_rest⟩
        have hall_i := h1.2.2.2.2 hstop0 hstop1 himp1
        refine ⟨hprof2.trans hprof1, fun j hj b hb ↦ ?_⟩
        rcases List.mem_cons.mp hj with rfl | hmem
        · exact hall_i b hb
        · rw [← hprof1] at hb
          have hle := hall_rest j hmem b hb
          rwa [hprof1] at hle
      · rw [himp1] at himp1_t
        exact absurd himp1_t Bool.false_ne_true

/-- Properties of a single sweep `domSweep m κ order x` when `order` covers all agents `M`. -/
theorem domSweep_spec (m : AirspaceOverloadModel M F T) (κ : ℝ)
    {order : List M} (hcover : ∀ i : M, i ∈ order)
    {x : F → ℝ} (hx : x ∈ m.jointFeasibleSet) :
    let st := m.domSweep κ order x
    st.profile ∈ m.jointFeasibleSet ∧
      m.overloadedPairs st.profile ⊆ m.overloadedPairs x ∧
      (st.earlyStopped = true → m.IsFeasible st.profile) ∧
      (st.earlyStopped = false → st.improved = false →
        m.IsAdmissibleNashEquilibrium κ st.profile) ∧
      m.ReachableRestrictedBR κ x st.profile ∧
      (st.improved = true →
        ∃ (k : ℕ) (path : Fin (k + 1) → F → ℝ),
          0 < k ∧ path 0 = x ∧ path (Fin.last k) = st.profile ∧
            m.IsRestrictedBestResponsePath κ path) := by
  dsimp only [domSweep]
  have hinv := m.foldl_domAgentStep_invariant κ order
    (st := { profile := x, improved := false, earlyStopped := false }) hx
    (fun h ↦ absurd h Bool.false_ne_true)
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, ?_, hinv.2.2.2.1, hinv.2.2.2.2.1 rfl⟩
  intro hstop himp
  rcases hinv.2.2.2.2.2 rfl hstop himp with ⟨hprof, hall⟩
  rw [isAdmissibleNashEquilibrium_def]
  refine ⟨hinv.1, fun i a ha ↦ ?_⟩
  rw [hprof] at ha ⊢
  exact hall i (hcover i) a ha

/-- Soundness and finite-time termination of Algorithm 1: with fuel
`N = (|M| * |T| + 1) * |A|^|F| + 1` and any agent ordering `order` covering `M`, `runDOM`
terminates early (either via `earlyStopped = true` or `improved = false`) and outputs a feasible
profile `x_out ∈ A^n` that does not introduce any new overloads (`O(x_out) ⊆ O(x₀)`) and is either
overload-free (`IsFeasible m x_out`) or a pure Nash equilibrium with respect to the admissible
action set induced by Definition 4 (`IsAdmissibleNashEquilibrium m κ x_out`). -/
theorem runDOM_sound_and_terminates (m : AirspaceOverloadModel M F T) (κ : ℝ)
    {order : List M} (hcover : ∀ i : M, i ∈ order)
    {x₀ : F → ℝ} (hx₀ : x₀ ∈ m.jointFeasibleSet) :
    let N := (Fintype.card M * Fintype.card T + 1) * m.actionSet.card ^ Fintype.card F + 1
    let st := m.runDOM κ order N x₀
    (st.earlyStopped = true ∨ st.improved = false) ∧
      st.profile ∈ m.jointFeasibleSet ∧
      m.overloadedPairs st.profile ⊆ m.overloadedPairs x₀ ∧
      (m.IsFeasible st.profile ∨ m.IsAdmissibleNashEquilibrium κ st.profile) := by
  let B := (Fintype.card M * Fintype.card T + 1) * m.actionSet.card ^ Fintype.card F
  have haux : ∀ (fuel : ℕ) (x : F → ℝ) (k : ℕ) (path : Fin (k + 1) → F → ℝ),
      x ∈ m.jointFeasibleSet → path 0 = x₀ → path (Fin.last k) = x →
      m.IsRestrictedBestResponsePath κ path → B + 1 - k ≤ fuel →
      let st := m.runDOM κ order fuel x
      (st.earlyStopped = true ∨ st.improved = false) ∧
        st.profile ∈ m.jointFeasibleSet ∧
        m.overloadedPairs st.profile ⊆ m.overloadedPairs x ∧
        (m.IsFeasible st.profile ∨ m.IsAdmissibleNashEquilibrium κ st.profile) := by
    intro fuel
    induction fuel with
    | zero =>
      intro x k path _ _ _ hpath hfuel
      have hk_lt : k < B := m.restrictedBestResponsePath_length_lt κ hpath
      omega
    | succ fuel ih =>
      intro x k path hx h0 hlast hpath hfuel
      simp only [runDOM]
      have hsw := m.domSweep_spec κ hcover hx
      set st := m.domSweep κ order x
      by_cases hterm : (st.earlyStopped || !st.improved) = true
      · simp only [hterm, ↓reduceIte]
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hterm
        refine ⟨hterm, hsw.1, hsw.2.1, ?_⟩
        rcases hterm with hstop | himp
        · exact Or.inl (hsw.2.2.1 hstop)
        · cases hs : st.earlyStopped
          · exact Or.inr (hsw.2.2.2.1 hs himp)
          · exact Or.inl (hsw.2.2.1 hs)
      · simp only [hterm]
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true,
          Bool.not_eq_false] at hterm
        rcases hsw.2.2.2.2.2 hterm.2 with ⟨ks, ps, hks_pos, hps0, hpslast, hps⟩
        rcases m.reachableRestrictedBR_concat_exact κ h0 hlast hpath hps0 hpslast hps with
          ⟨path', h0', hlast', hpath'⟩
        have hk'_lt : k + ks < B := m.restrictedBestResponsePath_length_lt κ hpath'
        have hrec := ih st.profile (k + ks) path' hsw.1 h0' hlast' hpath' (by omega)
        exact ⟨hrec.1, hrec.2.1, hrec.2.2.1.trans hsw.2.1, hrec.2.2.2⟩
  refine haux (B + 1) x₀ 0 (fun _ ↦ x₀) hx₀ rfl rfl ?_ (Nat.sub_le _ 0)
  rw [isRestrictedBestResponsePath_def]
  exact ⟨fun _ ↦ hx₀, fun t ↦ Fin.elim0 t⟩

/-- Non-vacuous algorithm execution witness on `twoSectorWitnessModel`: starting from the
overloaded initial profile `fun _ ↦ 0` with `κ = 1 / 2` and order `[0, 1]`, `runDOM` terminates,
moves strictly away from the infeasible starting schedule, preserves `jointFeasibleSet`, and
outputs a schedule that is either overload-free (`IsFeasible`) or an admissible pure Nash
equilibrium. -/
theorem twoSectorWitness_runDOM_sound :
    let order : List (Fin 2) := [0, 1]
    let N := (Fintype.card (Fin 2) * Fintype.card (Fin 2) + 1) *
      twoSectorWitnessModel.actionSet.card ^ Fintype.card (Fin 2) + 1
    let st := twoSectorWitnessModel.runDOM (1 / 2) order N (fun _ ↦ 0)
    (st.earlyStopped = true ∨ st.improved = false) ∧
      st.profile ∈ twoSectorWitnessModel.jointFeasibleSet ∧
      st.profile ≠ (fun _ ↦ 0) ∧
      (twoSectorWitnessModel.IsFeasible st.profile ∨
        twoSectorWitnessModel.IsAdmissibleNashEquilibrium (1 / 2) st.profile) := by
  have hcover : ∀ i : Fin 2, i ∈ ([0, 1] : List (Fin 2)) := fun i ↦ by fin_cases i <;> simp
  obtain ⟨hterm, hmem, _, hres⟩ :=
    twoSectorWitnessModel.runDOM_sound_and_terminates (1 / 2) hcover
      twoSectorWitness_zero_mem_jointFeasibleSet
  refine ⟨hterm, hmem, ?_, hres⟩
  intro heq
  rw [heq] at hres
  rcases hres with hfeas | hne
  · exact twoSectorWitness_initial_not_isFeasible hfeas
  · exact twoSectorWitness_zero_not_isAdmissibleNashEquilibrium (1 / 2) hne

end AirspaceOverloadModel

end Papers.arxiv_2511_13770
