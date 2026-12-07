module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fisac, "Markov's conjecture on
   integral necklaces", arXiv:2501.15550, https://arxiv.org/abs/2501.15550v3, DOI:
   https://doi.org/10.1112/blms.70178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2501_15550.MatrixWords

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Combinatorial Trace Formula and Real Necklace Function

This module formalizes the combinatorial trace formula for block-word matrices
`L (L R)^{n_1} R ⋯ L (L R)^{n_k} R` in `SL(2, ℤ)` and the real-valued necklace function `Phi`
from David Fisac, "Markov's conjecture on integral necklaces" (`arXiv:2501.15550`).

We define the quadratic irrational constants `xi = 3 + √5` and `xiBar = 3 - √5`, maximal cyclic
runs of subsets of `Fin k`, the cyclic run-count function `runCount` together with its
adjacent-agreement characterization, the diagonalization of `L R` and `L (L R)^n R`, the trace
expansion over subsets of `Fin k`, and the induced list and cycle functionals `phiRealList` and
`phiRealCycle`.

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_15550

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

public section

/-! ### Quadratic irrational constants `xi` and `xiBar` -/

/-- The quadratic irrational constant `ξ = 3 + √5`. -/
noncomputable def xi : ℝ := 3 + Real.sqrt 5

/-- Defining equation for `xi`. -/
theorem xi_def : xi = 3 + Real.sqrt 5 := by rw [xi]

/-- The conjugate quadratic irrational constant `ξ̄ = 3 - √5`. -/
noncomputable def xiBar : ℝ := 3 - Real.sqrt 5

/-- Defining equation for `xiBar`. -/
theorem xiBar_def : xiBar = 3 - Real.sqrt 5 := by rw [xiBar]

/-- Sum of `xi` and `xiBar`. -/
theorem xi_add_xiBar : xi + xiBar = 6 := by
  rw [xi_def, xiBar_def]
  ring

/-- Product of `xi` and `xiBar`. -/
theorem xi_mul_xiBar : xi * xiBar = 4 := by
  rw [xi_def, xiBar_def]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Quadratic relation satisfied by `xi`. -/
theorem xi_sq : xi ^ 2 = 6 * xi - 4 := by
  rw [xi_def]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Quadratic relation satisfied by `xiBar`. -/
theorem xiBar_sq : xiBar ^ 2 = 6 * xiBar - 4 := by
  rw [xiBar_def]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-! ### Cyclic runs and the run-count function `runCount` -/

/-- A subset `s` of `Fin k` is a maximal cyclic run of `S` if either `s = S = univ` (nonempty),
or `s` is a nonempty cyclically consecutive interval of length `< k` contained in `S` whose
immediate cyclic predecessor and successor lie outside `S`. -/
def IsCyclicRun {k : ℕ} (S s : Finset (Fin k)) : Prop :=
  (s.Nonempty ∧ s = Finset.univ ∧ S = Finset.univ) ∨
  ∃ (a len : Fin k),
    1 ≤ len.1 ∧
    s = (Finset.range len.1).image
      (fun t ↦ (⟨(a.1 + t) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ : Fin k)) ∧
    s ⊆ S ∧
    (⟨(a.1 + k - 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ : Fin k) ∉ S ∧
    (⟨(a.1 + len.1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ : Fin k) ∉ S

/-- Defining equivalence for `IsCyclicRun`. -/
theorem IsCyclicRun_def {k : ℕ} (S s : Finset (Fin k)) :
    IsCyclicRun S s ↔
      (s.Nonempty ∧ s = Finset.univ ∧ S = Finset.univ) ∨
      ∃ (a len : Fin k),
        1 ≤ len.1 ∧
        s = (Finset.range len.1).image
          (fun t ↦ (⟨(a.1 + t) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ : Fin k)) ∧
        s ⊆ S ∧
        (⟨(a.1 + k - 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ : Fin k) ∉ S ∧
        (⟨(a.1 + len.1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ : Fin k) ∉ S := by
  rw [IsCyclicRun]

/-- Decidability of `IsCyclicRun`. -/
instance instDecidableIsCyclicRun {k : ℕ} (S s : Finset (Fin k)) :
    Decidable (IsCyclicRun S s) :=
  decidable_of_iff _ (IsCyclicRun_def S s).symm

/-- The finite set of all maximal cyclic runs of `S` in `Fin k`. -/
def cyclicRuns (k : ℕ) (S : Finset (Fin k)) : Finset (Finset (Fin k)) :=
  S.powerset.filter (IsCyclicRun S)

/-- Defining equation for `cyclicRuns`. -/
theorem cyclicRuns_def (k : ℕ) (S : Finset (Fin k)) :
    cyclicRuns k S = S.powerset.filter (IsCyclicRun S) := by
  rw [cyclicRuns]

/-- Membership characterization for `cyclicRuns`. -/
@[simp]
theorem mem_cyclicRuns {k : ℕ} {S s : Finset (Fin k)} :
    s ∈ cyclicRuns k S ↔ IsCyclicRun S s := by
  rw [cyclicRuns_def, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact And.right
  · intro hs
    refine ⟨?_, hs⟩
    rcases (IsCyclicRun_def S s).mp hs with ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, hsub, _, _⟩
    · exact Finset.Subset.refl _
    · exact hsub

/-- The cyclic run-count function `r(S)`: equals `k` when `S` is empty or `univ`, and otherwise
equals the sum of `|s| - 1` over all maximal cyclic runs `s` of `S` and `Sᶜ`. -/
def runCount (k : ℕ) (S : Finset (Fin k)) : ℕ :=
  if S = ∅ ∨ S = Finset.univ then k
  else (∑ s ∈ cyclicRuns k S, (s.card - 1)) + (∑ s ∈ cyclicRuns k Sᶜ, (s.card - 1))

/-- Defining equation for `runCount`. -/
theorem runCount_def (k : ℕ) (S : Finset (Fin k)) :
    runCount k S =
      if S = ∅ ∨ S = Finset.univ then k
      else (∑ s ∈ cyclicRuns k S, (s.card - 1)) + (∑ s ∈ cyclicRuns k Sᶜ, (s.card - 1)) := by
  rw [runCount]

/-- Cyclic shift by `d` on `Fin k` is injective when `0 < k`. -/
theorem cycShift_injective {k : ℕ} (hk : 0 < k) (d : ℕ) :
    Function.Injective (fun i : Fin k ↦ (⟨(i.1 + d) % k, Nat.mod_lt _ hk⟩ : Fin k)) := by
  intro i j hij
  have hmod : (i.1 + d) % k = (j.1 + d) % k := congrArg Fin.val hij
  have hme : i.1 ≡ j.1 [MOD k] := Nat.ModEq.add_right_cancel' d hmod
  exact Fin.ext (by rw [← Nat.mod_eq_of_lt i.isLt, ← Nat.mod_eq_of_lt j.isLt]; exact hme)

private def cycShift {k : ℕ} (hk : 0 < k) (d : ℕ) (i : Fin k) : Fin k :=
  ⟨(i.1 + d) % k, Nat.mod_lt _ hk⟩

private def cycNext {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  cycShift hk 1 i

private def cycPrev {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  cycShift hk (k - 1) i

private theorem cycShift_zero {k : ℕ} (hk : 0 < k) (i : Fin k) : cycShift hk 0 i = i := by
  ext
  simp [cycShift, Nat.mod_eq_of_lt i.isLt]

private theorem cycShift_add {k : ℕ} (hk : 0 < k) (d₁ d₂ : ℕ) (i : Fin k) :
    cycShift hk d₂ (cycShift hk d₁ i) = cycShift hk (d₁ + d₂) i := by
  ext
  dsimp [cycShift]
  rw [Nat.mod_add_mod, add_assoc]

private theorem cycShift_mul_k {k : ℕ} (hk : 0 < k) (m : ℕ) (i : Fin k) :
    cycShift hk (m * k) i = i := by
  ext
  simp [cycShift, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

private theorem cycPrev_cycNext {k : ℕ} (hk : 0 < k) (i : Fin k) :
    cycPrev hk (cycNext hk i) = i := by
  rw [cycPrev, cycNext, cycShift_add]
  have h1 : 1 + (k - 1) = 1 * k := by omega
  rw [h1, cycShift_mul_k]

private theorem cycNext_cycPrev {k : ℕ} (hk : 0 < k) (i : Fin k) :
    cycNext hk (cycPrev hk i) = i := by
  rw [cycPrev, cycNext, cycShift_add]
  have h1 : (k - 1) + 1 = 1 * k := by omega
  rw [h1, cycShift_mul_k]

private theorem cycPrev_cycShift_succ {k : ℕ} (hk : 0 < k) (t : ℕ) (i : Fin k) :
    cycPrev hk (cycShift hk (t + 1) i) = cycShift hk t i := by
  rw [cycPrev, cycShift_add]
  have h1 : t + 1 + (k - 1) = t + 1 * k := by omega
  rw [h1, ← cycShift_add, cycShift_mul_k]

private theorem cycPrev_eq_sub_one {k : ℕ} (hk : 0 < k) (i : Fin k) :
    cycPrev hk i = ⟨(i.1 + k - 1) % k, Nat.mod_lt _ hk⟩ := by
  ext
  have h1 : i.1 + (k - 1) = i.1 + k - 1 := by omega
  simp [cycPrev, cycShift, h1]

private theorem cycShift_eq_of_lt {k : ℕ} (hk : 0 < k) (a : Fin k) {t₁ t₂ : ℕ}
    (ht₁ : t₁ < k) (ht₂ : t₂ < k) (h : cycShift hk t₁ a = cycShift hk t₂ a) : t₁ = t₂ := by
  have hmod : (a.1 + t₁) % k = (a.1 + t₂) % k := congrArg Fin.val h
  have hme : t₁ ≡ t₂ [MOD k] := Nat.ModEq.add_left_cancel' a.1 hmod
  rw [← Nat.mod_eq_of_lt ht₁, ← Nat.mod_eq_of_lt ht₂]
  exact hme

private theorem exists_cycShift_eq {k : ℕ} (hk : 0 < k) (a b : Fin k) :
    ∃ d < k, cycShift hk d a = b := by
  refine ⟨(k - a.1 + b.1) % k, Nat.mod_lt _ hk, ?_⟩
  ext
  have ha : a.1 ≤ k := Nat.le_of_lt a.isLt
  have hsum : a.1 + (k - a.1 + b.1) = b.1 + 1 * k := by omega
  simp only [cycShift, Nat.add_mod_mod, hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]

private def cycShiftEquiv {k : ℕ} (hk : 0 < k) (d : ℕ) : Fin k ≃ Fin k where
  toFun := cycShift hk d
  invFun := cycShift hk (d * (k - 1))
  left_inv i := by
    rw [cycShift_add]
    have hmul : d + d * (k - 1) = d * k := by
      have hk1 : 1 + (k - 1) = k := by omega
      calc d + d * (k - 1) = d * (1 + (k - 1)) := by ring
      _ = d * k := by rw [hk1]
    rw [hmul, cycShift_mul_k]
  right_inv i := by
    rw [cycShift_add]
    have hmul : d * (k - 1) + d = d * k := by
      have hk1 : (k - 1) + 1 = k := by omega
      calc d * (k - 1) + d = d * ((k - 1) + 1) := by ring
      _ = d * k := by rw [hk1]
    rw [hmul, cycShift_mul_k]

private def runStarts {k : ℕ} (hk : 0 < k) (S : Finset (Fin k)) : Finset (Fin k) :=
  S.filter (fun a ↦ cycPrev hk a ∉ S)

private theorem exists_exit_pos {k : ℕ} (hk : 0 < k) {S : Finset (Fin k)}
    (hnu : S ≠ Finset.univ) (a : Fin k) :
    ∃ d, 1 ≤ d ∧ cycShift hk d a ∉ S := by
  have hb : ∃ b : Fin k, b ∉ S := by
    by_contra h
    push Not at h
    exact hnu (Finset.eq_univ_of_forall h)
  obtain ⟨b, hb⟩ := hb
  obtain ⟨d, _, hd⟩ := exists_cycShift_eq hk a b
  by_cases hd0 : d = 0
  · refine ⟨k, hk, ?_⟩
    rw [hd0, cycShift_zero] at hd
    have hkk : cycShift hk (1 * k) a = a := cycShift_mul_k hk 1 a
    rw [one_mul] at hkk
    rw [hkk, hd]
    exact hb
  · exact ⟨d, Nat.pos_of_ne_zero hd0, hd.symm ▸ hb⟩

private def runLen {k : ℕ} (hk : 0 < k) {S : Finset (Fin k)}
    (hnu : S ≠ Finset.univ) (a : Fin k) : ℕ :=
  Nat.find (exists_exit_pos hk hnu a)

private theorem one_le_runLen {k : ℕ} (hk : 0 < k) {S : Finset (Fin k)}
    (hnu : S ≠ Finset.univ) (a : Fin k) : 1 ≤ runLen hk hnu a :=
  (Nat.find_spec (exists_exit_pos hk hnu a)).1

private theorem cycShift_runLen_not_mem {k : ℕ} (hk : 0 < k) {S : Finset (Fin k)}
    (hnu : S ≠ Finset.univ) (a : Fin k) : cycShift hk (runLen hk hnu a) a ∉ S :=
  (Nat.find_spec (exists_exit_pos hk hnu a)).2

private theorem runLen_lt {k : ℕ} (hk : 0 < k) {S : Finset (Fin k)}
    (hnu : S ≠ Finset.univ) {a : Fin k} (ha : a ∈ S) : runLen hk hnu a < k := by
  have hb : ∃ b : Fin k, b ∉ S := by
    by_contra h
    push Not at h
    exact hnu (Finset.eq_univ_of_forall h)
  obtain ⟨b, hb⟩ := hb
  obtain ⟨d, hdk, hd⟩ := exists_cycShift_eq hk a b
  have hd0 : d ≠ 0 := fun h0 ↦ by rw [h0, cycShift_zero] at hd; exact hb (hd ▸ ha)
  exact lt_of_le_of_lt
    (Nat.find_min' (exists_exit_pos hk hnu a) ⟨Nat.pos_of_ne_zero hd0, hd.symm ▸ hb⟩) hdk

private theorem cycShift_mem_of_lt_runLen {k : ℕ} (hk : 0 < k) {S : Finset (Fin k)}
    (hnu : S ≠ Finset.univ) {a : Fin k} (ha : a ∈ S) {t : ℕ} (ht : t < runLen hk hnu a) :
    cycShift hk t a ∈ S := by
  by_cases ht0 : t = 0
  · rw [ht0, cycShift_zero]; exact ha
  · by_contra hnot
    exact Nat.find_min (exists_exit_pos hk hnu a) ht ⟨Nat.pos_of_ne_zero ht0, hnot⟩

private def runFinset {k : ℕ} (hk : 0 < k) {S : Finset (Fin k)}
    (hnu : S ≠ Finset.univ) (a : Fin k) : Finset (Fin k) :=
  (Finset.range (runLen hk hnu a)).image (fun t ↦ cycShift hk t a)

private theorem card_runFinset {k : ℕ} (hk : 0 < k) {S : Finset (Fin k)}
    (hnu : S ≠ Finset.univ) {a : Fin k} (ha : a ∈ S) :
    (runFinset hk hnu a).card = runLen hk hnu a := by
  rw [runFinset, Finset.card_image_of_injOn, Finset.card_range]
  intro t₁ ht₁ t₂ ht₂ h
  simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
  exact cycShift_eq_of_lt hk a (lt_trans ht₁ (runLen_lt hk hnu ha))
    (lt_trans ht₂ (runLen_lt hk hnu ha)) h

private theorem runFinset_subset {k : ℕ} (hk : 0 < k) {S : Finset (Fin k)}
    (hnu : S ≠ Finset.univ) {a : Fin k} (ha : a ∈ S) : runFinset hk hnu a ⊆ S := by
  intro x hx
  rw [runFinset, Finset.mem_image] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  exact cycShift_mem_of_lt_runLen hk hnu ha (Finset.mem_range.mp ht)

private theorem isCyclicRun_runFinset {k : ℕ} (hk : 0 < k) {S : Finset (Fin k)}
    (hnu : S ≠ Finset.univ) {a : Fin k} (ha : a ∈ runStarts hk S) :
    IsCyclicRun S (runFinset hk hnu a) := by
  rw [runStarts, Finset.mem_filter] at ha
  rw [IsCyclicRun_def]
  right
  refine ⟨a, ⟨runLen hk hnu a, runLen_lt hk hnu ha.1⟩, one_le_runLen hk hnu a, rfl,
    runFinset_subset hk hnu ha.1, ?_, cycShift_runLen_not_mem hk hnu a⟩
  rw [← cycPrev_eq_sub_one hk a]
  exact ha.2

private theorem eq_runFinset_of_isCyclicRun {k : ℕ} (hk : 0 < k) {S s : Finset (Fin k)}
    (hnu : S ≠ Finset.univ) (hs : IsCyclicRun S s) :
    ∃ a ∈ runStarts hk S, runFinset hk hnu a = s := by
  rw [IsCyclicRun_def] at hs
  rcases hs with ⟨_, _, hSu⟩ | ⟨a, len, hlen1, hs_eq, hsub, hprev, hexit⟩
  · exact absurd hSu hnu
  · have haS : a ∈ S := by
      apply hsub
      rw [hs_eq, Finset.mem_image]
      exact ⟨0, Finset.mem_range.mpr (by omega), cycShift_zero hk a⟩
    have ha : a ∈ runStarts hk S := by
      rw [runStarts, Finset.mem_filter]
      exact ⟨haS, by rw [cycPrev_eq_sub_one hk a]; exact hprev⟩
    have hlen_eq : len.1 = runLen hk hnu a := by
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        have hmem : cycShift hk (runLen hk hnu a) a ∈ s := by
          rw [hs_eq, Finset.mem_image]
          exact ⟨runLen hk hnu a, Finset.mem_range.mpr hlt, rfl⟩
        exact cycShift_runLen_not_mem hk hnu a (hsub hmem)
      · exact Nat.find_min' (exists_exit_pos hk hnu a) ⟨hlen1, hexit⟩
    refine ⟨a, ha, ?_⟩
    rw [hs_eq, runFinset, hlen_eq]
    rfl

private theorem runStart_unique_of_mem {k : ℕ} (hk : 0 < k) {S : Finset (Fin k)}
    (hnu : S ≠ Finset.univ) {a₁ a₂ x : Fin k}
    (ha₁ : a₁ ∈ runStarts hk S) (ha₂ : a₂ ∈ runStarts hk S)
    (hx₁ : x ∈ runFinset hk hnu a₁) (hx₂ : x ∈ runFinset hk hnu a₂) : a₁ = a₂ := by
  rw [runStarts, Finset.mem_filter] at ha₁ ha₂
  rw [runFinset, Finset.mem_image] at hx₁ hx₂
  obtain ⟨t₁, ht₁, hx₁⟩ := hx₁
  obtain ⟨t₂, ht₂, hx₂⟩ := hx₂
  rw [Finset.mem_range] at ht₁ ht₂
  have heq : cycShift hk t₁ a₁ = cycShift hk t₂ a₂ := hx₁.trans hx₂.symm
  have hnotlt : ∀ {b₁ b₂ : Fin k} {u₁ u₂ : ℕ},
      b₁ ∈ S → cycPrev hk b₁ ∉ S → b₂ ∈ S → u₂ < runLen hk hnu b₂ →
      cycShift hk u₁ b₁ = cycShift hk u₂ b₂ → ¬ u₁ < u₂ := by
    intro b₁ b₂ u₁ u₂ _ hpb₁ hb₂ hu₂ hsh hlt
    have hdiff : u₂ = (u₂ - u₁) + u₁ := by omega
    rw [hdiff, ← cycShift_add] at hsh
    have hb1_eq : b₁ = cycShift hk (u₂ - u₁) b₂ := cycShift_injective hk u₁ hsh
    have hm : u₂ - u₁ = (u₂ - u₁ - 1) + 1 := by omega
    rw [hb1_eq, hm, cycPrev_cycShift_succ] at hpb₁
    exact hpb₁ (cycShift_mem_of_lt_runLen hk hnu hb₂ (by omega))
  have ht12 : t₁ = t₂ := by
    rcases lt_trichotomy t₁ t₂ with h | h | h
    · exact absurd h (hnotlt ha₁.1 ha₁.2 ha₂.1 ht₂ heq)
    · exact h
    · exact absurd h (hnotlt ha₂.1 ha₂.2 ha₁.1 ht₁ heq.symm)
  rw [ht12] at heq
  exact cycShift_injective hk t₂ heq

private theorem runFinset_biUnion_eq {k : ℕ} (hk : 0 < k) {S : Finset (Fin k)}
    (hnu : S ≠ Finset.univ) :
    (runStarts hk S).biUnion (runFinset hk hnu) = S := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, hx⟩
    exact runFinset_subset hk hnu (Finset.mem_filter.mp ha).1 hx
  · intro hx
    have hex : ∃ d, cycShift hk (d * (k - 1)) x ∉ S := by
      have hb : ∃ b : Fin k, b ∉ S := by
        by_contra h
        push Not at h
        exact hnu (Finset.eq_univ_of_forall h)
      obtain ⟨b, hb⟩ := hb
      obtain ⟨r, _, hr⟩ := exists_cycShift_eq hk b x
      refine ⟨r, ?_⟩
      rw [← hr, cycShift_add]
      have hmul : r + r * (k - 1) = r * k := by
        have hk1 : 1 + (k - 1) = k := by omega
        calc r + r * (k - 1) = r * (1 + (k - 1)) := by ring
        _ = r * k := by rw [hk1]
      rw [hmul, cycShift_mul_k]
      exact hb
    let d := Nat.find hex
    have hd_spec : cycShift hk (d * (k - 1)) x ∉ S := Nat.find_spec hex
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0, zero_mul, cycShift_zero] at hd_spec
      exact hd_spec hx
    let t := d - 1
    let a := cycShift hk (t * (k - 1)) x
    have hshift_back : ∀ j ≤ t, cycShift hk j a = cycShift hk ((t - j) * (k - 1)) x := by
      intro j hj
      dsimp only [a]
      rw [cycShift_add]
      have hmul : t * (k - 1) + j = (t - j) * (k - 1) + j * k := by
        have hk1 : (k - 1) + 1 = k := by omega
        have ht : t = (t - j) + j := (Nat.sub_add_cancel hj).symm
        calc
          t * (k - 1) + j = ((t - j) + j) * (k - 1) + j := by rw [← ht]
          _ = (t - j) * (k - 1) + j * ((k - 1) + 1) := by ring
          _ = (t - j) * (k - 1) + j * k := by rw [hk1]
      rw [hmul, ← cycShift_add, cycShift_mul_k]
    have ha_mem : a ∈ S := by
      by_contra hnot
      exact Nat.find_min hex (show t < d by omega) hnot
    have ha_start : a ∈ runStarts hk S := by
      rw [runStarts, Finset.mem_filter]
      refine ⟨ha_mem, ?_⟩
      dsimp only [a]
      rw [cycPrev, cycShift_add]
      have hstep : t * (k - 1) + (k - 1) = d * (k - 1) := by
        have ht1 : t + 1 = d := by omega
        calc t * (k - 1) + (k - 1) = (t + 1) * (k - 1) := by ring
        _ = d * (k - 1) := by rw [ht1]
      rw [hstep]
      exact hd_spec
    have ht_lt : t < runLen hk hnu a := by
      by_contra hge
      push Not at hge
      have hmem : cycShift hk (runLen hk hnu a) a ∈ S := by
        rw [hshift_back (runLen hk hnu a) hge]
        by_contra hnot
        exact Nat.find_min hex (show t - runLen hk hnu a < d by omega) hnot
      exact cycShift_runLen_not_mem hk hnu a hmem
    refine ⟨a, ha_start, ?_⟩
    rw [runFinset, Finset.mem_image]
    refine ⟨t, Finset.mem_range.mpr ht_lt, ?_⟩
    rw [hshift_back t (le_refl t), Nat.sub_self, zero_mul, cycShift_zero]

private theorem sum_cyclicRuns_card_sub_one {k : ℕ} (hk : 0 < k) {S : Finset (Fin k)}
    (hnu : S ≠ Finset.univ) :
    ∑ s ∈ cyclicRuns k S, (s.card - 1) =
      (S.filter (fun a ↦ cycPrev hk a ∈ S)).card := by
  have hcr : cyclicRuns k S = (runStarts hk S).image (runFinset hk hnu) := by
    ext s
    rw [mem_cyclicRuns, Finset.mem_image]
    exact ⟨eq_runFinset_of_isCyclicRun hk hnu, fun ⟨a, ha, h⟩ ↦ h ▸ isCyclicRun_runFinset hk hnu ha⟩
  have hinj : Set.InjOn (runFinset hk hnu) (runStarts hk S) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have ha1_mem : a₁ ∈ runFinset hk hnu a₁ :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (one_le_runLen hk hnu a₁), cycShift_zero hk a₁⟩
    exact runStart_unique_of_mem hk hnu ha₁ ha₂ ha1_mem (heq ▸ ha1_mem)
  have hdisj : Set.PairwiseDisjoint (runStarts hk S : Set (Fin k)) (runFinset hk hnu) := by
    intro a₁ ha₁ a₂ ha₂ hne
    change Disjoint (runFinset hk hnu a₁) (runFinset hk hnu a₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne (runStart_unique_of_mem hk hnu ha₁ ha₂ hx₁ hx₂)
  have hsum_card : ∑ s ∈ cyclicRuns k S, s.card = S.card := by
    rw [hcr, Finset.sum_image (fun a₁ ha₁ a₂ ha₂ h ↦ hinj ha₁ ha₂ h),
      ← Finset.card_biUnion hdisj, runFinset_biUnion_eq hk hnu]
  have hcard_cr : (cyclicRuns k S).card = (runStarts hk S).card := by
    rw [hcr, Finset.card_image_of_injOn hinj]
  have hadd_one :
      (∑ s ∈ cyclicRuns k S, (s.card - 1)) + (cyclicRuns k S).card =
        ∑ s ∈ cyclicRuns k S, s.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [hcr, Finset.mem_image] at hs
    obtain ⟨a, ha, rfl⟩ := hs
    rw [card_runFinset hk hnu (Finset.mem_filter.mp ha).1]
    exact Nat.sub_add_cancel (one_le_runLen hk hnu a)
  have hsplit :
      (S.filter (fun a ↦ cycPrev hk a ∈ S)).card + (runStarts hk S).card = S.card := by
    rw [runStarts]
    exact Finset.card_filter_add_card_filter_not (fun a ↦ cycPrev hk a ∈ S)
  omega

/-- Key characterization of `runCount`: for `0 < k`, `runCount k S` equals the number of indices
`i : Fin k` whose membership in `S` agrees with that of their cyclic successor `(i + 1) mod k`. -/
theorem runCount_eq_card_same_adj {k : ℕ} (hk : 0 < k) (S : Finset (Fin k)) :
    runCount k S =
      (Finset.univ.filter fun i : Fin k ↦
        (i ∈ S ↔ (⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) ∈ S)).card := by
  rw [runCount_def]
  split_ifs with h
  · rcases h with rfl | rfl <;> simp
  · push Not at h
    have hnu : S ≠ Finset.univ := h.2
    have hcnu : Sᶜ ≠ Finset.univ := by
      intro hc
      exact (Finset.nonempty_iff_ne_empty.mp h.1) (by rw [← compl_compl S, hc, Finset.compl_univ])
    rw [sum_cyclicRuns_card_sub_one hk hnu, sum_cyclicRuns_card_sub_one hk hcnu]
    have hdisj : Disjoint (S.filter (fun a ↦ cycPrev hk a ∈ S))
        (Sᶜ.filter (fun a ↦ cycPrev hk a ∈ Sᶜ)) := by
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp ha₂).1) (Finset.mem_filter.mp ha₁).1
    have hunion :
        (S.filter (fun a ↦ cycPrev hk a ∈ S)) ∪ (Sᶜ.filter (fun a ↦ cycPrev hk a ∈ Sᶜ)) =
          Finset.univ.filter (fun a : Fin k ↦ (a ∈ S ↔ cycPrev hk a ∈ S)) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    refine Finset.card_bij (fun a _ ↦ cycPrev hk a) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change cycPrev hk a ∈ S ↔ cycNext hk (cycPrev hk a) ∈ S
      rw [cycNext_cycPrev]
      exact ha.2.symm
    · intro a₁ _ a₂ _ heq
      exact cycShift_injective hk (k - 1) heq
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨cycNext hk b, ?_, cycPrev_cycNext hk b⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [cycPrev_cycNext]; exact hb.2.symm⟩

/-- `runCount k S` is always at most `k`. -/
theorem runCount_le (k : ℕ) (S : Finset (Fin k)) : runCount k S ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [runCount_def]
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    simp [hS]
  · rw [runCount_eq_card_same_adj hk S]
    calc
      (Finset.univ.filter fun i : Fin k ↦
          (i ∈ S ↔ (⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) ∈ S)).card
        ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
      _ = k := by simp

/-- The empty subset has `runCount k ∅ = k`. -/
theorem runCount_empty (k : ℕ) : runCount k ∅ = k := by
  rw [runCount_def]
  simp

/-- The full subset has `runCount k univ = k`. -/
theorem runCount_univ (k : ℕ) : runCount k Finset.univ = k := by
  rw [runCount_def]
  simp

/-- Taking complements preserves `runCount`. -/
theorem runCount_compl {k : ℕ} (hk : 0 < k) (S : Finset (Fin k)) :
    runCount k Sᶜ = runCount k S := by
  rw [runCount_eq_card_same_adj hk, runCount_eq_card_same_adj hk]
  congr 1
  ext i
  simp [Finset.mem_compl, not_iff_not]

/-- Cyclic shifting preserves `runCount`. -/
theorem runCount_shift {k : ℕ} (hk : 0 < k) (S : Finset (Fin k)) (d : ℕ) :
    runCount k (S.map ⟨fun i ↦ ⟨(i.1 + d) % k, Nat.mod_lt _ hk⟩, cycShift_injective hk d⟩) =
      runCount k S := by
  rw [runCount_eq_card_same_adj hk, runCount_eq_card_same_adj hk]
  let e : Fin k ≃ Fin k := cycShiftEquiv hk d
  have hcomm : ∀ j : Fin k, cycNext hk (e j) = e (cycNext hk j) := by
    intro j
    simp only [e, cycShiftEquiv, Equiv.coe_fn_mk, cycNext, cycShift_add, add_comm]
  have hmem : ∀ j : Fin k,
      e j ∈ S.map ⟨fun i ↦ ⟨(i.1 + d) % k, Nat.mod_lt _ hk⟩, cycShift_injective hk d⟩ ↔
        j ∈ S := fun j ↦ Finset.mem_map' e.toEmbedding
  refine Finset.card_bij (fun i _ ↦ e.symm i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : e (e.symm i) = i := e.apply_symm_apply i
    have h2 : e (cycNext hk (e.symm i)) = cycNext hk i := by rw [← hcomm, h1]
    have hm1 := hmem (e.symm i)
    have hm2 := hmem (cycNext hk (e.symm i))
    rw [h1] at hm1
    rw [h2] at hm2
    exact hm1.symm.trans (hi.2.trans hm2)
  · intro a₁ _ a₂ _ heq
    exact e.symm.injective heq
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨e j, ?_, e.symm_apply_apply j⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change e j ∈ _ ↔ cycNext hk (e j) ∈ _
    rw [hcomm]
    exact (hmem j).trans (hj.2.trans (hmem (cycNext hk j)).symm)

/-- Sanity witness: for `k = 2` and `S = {0}`, `runCount 2 {0} = 0`. -/
theorem runCount_finTwo_singleton : runCount 2 ({(0 : Fin 2)} : Finset (Fin 2)) = 0 := by
  rw [runCount_eq_card_same_adj (by norm_num), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  fin_cases i <;> simp

/-! ### Diagonalization of `L R` and `L (L R)^n R` -/

private noncomputable def castMat : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℝ :=
  (Int.castRingHom ℝ).mapMatrix

private theorem castMat_trace (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (castMat A).trace = (A.trace : ℝ) := by
  simp [castMat, Matrix.trace_fin_two]

private theorem castMat_matL :
    castMat (matL : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![(1 : ℝ), 1], ![0, 1]] := by
  rw [coe_matL]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [castMat]

private theorem castMat_matR :
    castMat (matR : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![(1 : ℝ), 0], ![1, 1]] := by
  rw [coe_matR]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [castMat]

private theorem castMat_matLR :
    castMat (matLR : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![(2 : ℝ), 1], ![1, 1]] := by
  rw [coe_matLR]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [castMat]

private theorem castMat_matLR_pow (n : ℕ) :
    castMat ((matLR ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      (castMat (matLR : Matrix (Fin 2) (Fin 2) ℤ)) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, SpecialLinearGroup.coe_mul, map_mul, ih]

private theorem castMat_wordMatrixLR (ns : List ℕ) :
    castMat (wordMatrixLR ns : Matrix (Fin 2) (Fin 2) ℤ) =
      (ns.map fun m ↦ castMat (blockLR m : Matrix (Fin 2) (Fin 2) ℤ)).prod := by
  induction ns with
  | nil => simp [wordMatrixLR_nil]
  | cons n ns ih =>
    rw [wordMatrixLR_cons, List.map_cons, List.prod_cons, SpecialLinearGroup.coe_mul, map_mul, ih]

private noncomputable def matP : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • Matrix.of ![![xiBar - 2, xi - 2], ![2, 2]]

private noncomputable def matPInv : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 10 : ℝ) • Matrix.of ![![2 * (xiBar - 3), xi + 2], ![2 * (xi - 3), xiBar + 2]]

private noncomputable def matPtilde : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • Matrix.of ![![xiBar, xi], ![2, 2]]

private noncomputable def matPttilde : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 10 : ℝ) • Matrix.of ![![xiBar + 2, xi + 2], ![xi + 2, xiBar + 2]]

private noncomputable def diagMat (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![xiBar ^ n, xi ^ n]

private noncomputable def matM : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 * (xiBar + 2), 2 * (xi + 2)], ![2 * (xiBar + 2), 3 * (xi + 2)]]

private noncomputable def matA (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  matM * diagMat n

private noncomputable def coeffC (i₁ i₂ : Fin 2) : ℝ :=
  if i₁ = i₂ then 3 else 2

private noncomputable def coeffD (n : ℕ) (i₂ : Fin 2) : ℝ :=
  if i₂ = 0 then (xiBar + 2) * xiBar ^ n else (xi + 2) * xi ^ n

private theorem matP_mul_matPInv : matP * matPInv = 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matP, matPInv, Matrix.mul_apply, Fin.sum_univ_two, xi_def, xiBar_def,
      Fin.zero_eta, Fin.mk_one] <;>
    nlinarith

private theorem matPInv_mul_matP : matPInv * matP = 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matP, matPInv, Matrix.mul_apply, Fin.sum_univ_two, xi_def, xiBar_def,
      Fin.zero_eta, Fin.mk_one] <;>
    nlinarith

private theorem castMat_matLR_eq_diag :
    castMat (matLR : Matrix (Fin 2) (Fin 2) ℤ) =
      (1 / 2 : ℝ) • (matP * diagMat 1 * matPInv) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [castMat_matLR]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, matP, matPInv,
      diagMat, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      xi_def, xiBar_def, Fin.zero_eta, Fin.mk_one, pow_one, Fin.isValue, ite_true] <;>
    norm_num <;>
    nlinarith

private theorem diagMat_mul (m n : ℕ) : diagMat m * diagMat n = diagMat (m + n) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagMat, Matrix.mul_apply, Fin.sum_univ_two, pow_add]

private theorem castMat_matLR_pow_eq (n : ℕ) :
    castMat ((matLR ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      (1 / (2 : ℝ) ^ n) • (matP * diagMat n * matPInv) := by
  rw [castMat_matLR_pow]
  induction n with
  | zero =>
    have hdiag0 : diagMat 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagMat]
    simp [hdiag0, matP_mul_matPInv]
  | succ m ih =>
    rw [pow_succ, ih, castMat_matLR_eq_diag, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsc : (1 / (2 : ℝ) ^ m) * (1 / 2) = 1 / (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ]; ring
    rw [hsc]
    congr 1
    calc
      matP * diagMat m * matPInv * (matP * diagMat 1 * matPInv)
        = matP * diagMat m * (matPInv * matP) * diagMat 1 * matPInv := by
            simp only [Matrix.mul_assoc]
      _ = matP * (diagMat m * diagMat 1) * matPInv := by
            rw [matPInv_mul_matP, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = matP * diagMat (m + 1) * matPInv := by
            rw [diagMat_mul]

private theorem castMat_matL_mul_matP :
    castMat (matL : Matrix (Fin 2) (Fin 2) ℤ) * matP = matPtilde := by
  rw [castMat_matL]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matP, matPtilde, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one] <;>
    ring

private theorem matPInv_mul_castMat_matR :
    matPInv * castMat (matR : Matrix (Fin 2) (Fin 2) ℤ) = matPttilde := by
  rw [castMat_matR]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matPInv, matPttilde, Matrix.mul_apply, Fin.sum_univ_two, xi_def, xiBar_def,
      Fin.zero_eta, Fin.mk_one] <;>
    ring

private theorem castMat_blockLR_eq (n : ℕ) :
    castMat (blockLR n : Matrix (Fin 2) (Fin 2) ℤ) =
      (1 / (2 : ℝ) ^ n) • (matPtilde * diagMat n * matPttilde) := by
  rw [blockLR_def, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, map_mul, map_mul,
    castMat_matLR_pow_eq, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc
    castMat (matL : Matrix (Fin 2) (Fin 2) ℤ) * (matP * diagMat n * matPInv) *
        castMat (matR : Matrix (Fin 2) (Fin 2) ℤ)
      = (castMat (matL : Matrix (Fin 2) (Fin 2) ℤ) * matP) * diagMat n *
          (matPInv * castMat (matR : Matrix (Fin 2) (Fin 2) ℤ)) := by
          simp only [Matrix.mul_assoc]
    _ = matPtilde * diagMat n * matPttilde := by
          rw [castMat_matL_mul_matP, matPInv_mul_castMat_matR]

private theorem ten_smul_matPttilde_mul_matPtilde :
    (10 : ℝ) • (matPttilde * matPtilde) = matM := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, matPttilde,
      matPtilde, matM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, xi_def,
      xiBar_def, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    nlinarith

private theorem matPttilde_mul_matPtilde :
    matPttilde * matPtilde = (1 / 10 : ℝ) • matM := by
  rw [← ten_smul_matPttilde_mul_matPtilde, smul_smul]
  norm_num

private theorem matA_apply (n : ℕ) (i₁ i₂ : Fin 2) :
    matA n i₁ i₂ = coeffC i₁ i₂ * coeffD n i₂ := by
  fin_cases i₁ <;> fin_cases i₂ <;>
    simp [matA, matM, diagMat, coeffC, coeffD, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one] <;>
    ring

private theorem prod_map_smul {α : Type*} (ns : List α) (c : α → ℝ)
    (B : α → Matrix (Fin 2) (Fin 2) ℝ) :
    (ns.map fun m ↦ c m • B m).prod = (ns.map c).prod • (ns.map B).prod := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem prod_map_inv_two_pow (ns : List ℕ) :
    (ns.map fun m ↦ (1 / (2 : ℝ) ^ m)).prod = 1 / (2 : ℝ) ^ ns.sum := by
  induction ns with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
    ring

private theorem matPttilde_mul_prod_blocks (ns : List ℕ) :
    matPttilde * (ns.map fun m ↦ matPtilde * diagMat m * matPttilde).prod =
      (ns.map fun m ↦ (matPttilde * matPtilde) * diagMat m).prod * matPttilde := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    simp only [List.map_cons, List.prod_cons]
    calc
      matPttilde * (matPtilde * diagMat n * matPttilde *
          (ns.map fun m ↦ matPtilde * diagMat m * matPttilde).prod)
        = (matPttilde * matPtilde) * diagMat n *
            (matPttilde * (ns.map fun m ↦ matPtilde * diagMat m * matPttilde).prod) := by
            simp only [Matrix.mul_assoc]
      _ = (matPttilde * matPtilde) * diagMat n *
            ((ns.map fun m ↦ (matPttilde * matPtilde) * diagMat m).prod * matPttilde) := by
            rw [ih]
      _ = (matPttilde * matPtilde) * diagMat n *
            (ns.map fun m ↦ (matPttilde * matPtilde) * diagMat m).prod * matPttilde := by
            simp only [Matrix.mul_assoc]

private theorem wordTraceLR_eq_scaled_trace_matA {ns : List ℕ} (hne : ns ≠ []) :
    (wordTraceLR ns : ℝ) =
      (1 / ((10 : ℝ) ^ ns.length * (2 : ℝ) ^ ns.sum)) * ((ns.map matA).prod).trace := by
  rw [wordTraceLR_def, ← castMat_trace, castMat_wordMatrixLR]
  have hblk :
      (ns.map fun m ↦ castMat (blockLR m : Matrix (Fin 2) (Fin 2) ℤ)) =
        ns.map fun m ↦ (1 / (2 : ℝ) ^ m) • (matPtilde * diagMat m * matPttilde) :=
    List.map_congr_left fun m _ ↦ castMat_blockLR_eq m
  rw [hblk, prod_map_smul, Matrix.trace_smul, smul_eq_mul, prod_map_inv_two_pow]
  cases ns with
  | nil => exact absurd rfl hne
  | cons n₀ ms =>
    have htr :
        (((n₀ :: ms).map fun m ↦ matPtilde * diagMat m * matPttilde).prod).trace =
          (((n₀ :: ms).map fun m ↦ (matPttilde * matPtilde) * diagMat m).prod).trace := by
      simp only [List.map_cons, List.prod_cons]
      have hre :
          matPtilde * diagMat n₀ * matPttilde *
              (ms.map fun m ↦ matPtilde * diagMat m * matPttilde).prod =
            (matPtilde * diagMat n₀ *
              (ms.map fun m ↦ (matPttilde * matPtilde) * diagMat m).prod) * matPttilde := by
        calc
          matPtilde * diagMat n₀ * matPttilde *
              (ms.map fun m ↦ matPtilde * diagMat m * matPttilde).prod
            = matPtilde * diagMat n₀ *
                (matPttilde * (ms.map fun m ↦ matPtilde * diagMat m * matPttilde).prod) := by
                simp only [Matrix.mul_assoc]
          _ = matPtilde * diagMat n₀ *
                ((ms.map fun m ↦ (matPttilde * matPtilde) * diagMat m).prod * matPttilde) := by
                rw [matPttilde_mul_prod_blocks]
          _ = (matPtilde * diagMat n₀ *
                (ms.map fun m ↦ (matPttilde * matPtilde) * diagMat m).prod) * matPttilde := by
                simp only [Matrix.mul_assoc]
      rw [hre, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [htr]
    have hmapA :
        ((n₀ :: ms).map fun m ↦ (matPttilde * matPtilde) * diagMat m) =
          (n₀ :: ms).map fun m ↦ (1 / 10 : ℝ) • matA m := by
      refine List.map_congr_left fun m _ ↦ ?_
      rw [matPttilde_mul_matPtilde, Matrix.smul_mul, matA]
    rw [hmapA, prod_map_smul, Matrix.trace_smul, smul_eq_mul]
    have hprod10 : ((n₀ :: ms).map fun _ ↦ (1 / 10 : ℝ)).prod =
        1 / (10 : ℝ) ^ (n₀ :: ms).length := by
      rw [List.map_const', List.prod_replicate, one_div, inv_pow, one_div]
    rw [hprod10]
    ring

/-! ### Trace expansion and subset correspondence -/

private theorem list_ofFn_prod_apply {m : ℕ} (B : Fin m → Matrix (Fin 2) (Fin 2) ℝ)
    (a b : Fin 2) :
    ((List.ofFn B).prod) a b =
      ∑ p ∈ (Finset.univ : Finset (Fin (m + 1) → Fin 2)).filter
          (fun p ↦ p 0 = a ∧ p (Fin.last m) = b),
        ∏ i : Fin m, B i (p i.castSucc) (p i.succ) := by
  induction m generalizing a b with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, Fin.last_zero, Finset.univ_eq_empty,
      Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hab : a = b
    · subst hab
      have hcard :
          ((Finset.univ : Finset (Fin 1 → Fin 2)).filter (fun p ↦ p 0 = a ∧ p 0 = a)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨fun _ ↦ a, ?_⟩
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, and_self]
        exact ⟨fun hp ↦ funext fun x ↦ by fin_cases x; exact hp, fun h ↦ by subst h; rfl⟩
      rw [Matrix.one_apply_eq, hcard, Nat.cast_one]
    · have hempty :
          (Finset.univ : Finset (Fin 1 → Fin 2)).filter (fun p ↦ p 0 = a ∧ p 0 = b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _ ⟨h1, h2⟩
        exact hab (h1.symm.trans h2)
      rw [Matrix.one_apply_ne hab, hempty, Finset.card_empty, Nat.cast_zero]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih (fun i ↦ B i.succ), Finset.mul_sum]
    have hcollapse :
        ∑ c : Fin 2,
            ∑ q ∈ (Finset.univ : Finset (Fin (m + 1) → Fin 2)).filter
              (fun q ↦ q 0 = c ∧ q (Fin.last m) = b),
              B 0 a c * ∏ i : Fin m, B i.succ (q i.castSucc) (q i.succ) =
          ∑ q ∈ (Finset.univ : Finset (Fin (m + 1) → Fin 2)).filter
            (fun q ↦ q (Fin.last m) = b),
            B 0 a (q 0) * ∏ i : Fin m, B i.succ (q i.castSucc) (q i.succ) := by
      have hpart :
          ∑ c : Fin 2,
              ∑ q ∈ (Finset.univ : Finset (Fin (m + 1) → Fin 2)).filter
                (fun q ↦ q 0 = c ∧ q (Fin.last m) = b),
                B 0 a c * ∏ i : Fin m, B i.succ (q i.castSucc) (q i.succ) =
            ∑ c : Fin 2,
              ∑ q ∈ (Finset.univ : Finset (Fin (m + 1) → Fin 2)).filter
                (fun q ↦ q (Fin.last m) = b),
                if q 0 = c then B 0 a (q 0) * ∏ i : Fin m, B i.succ (q i.castSucc) (q i.succ)
                else 0 := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun q hq ↦ ?_
        · ext q; simp [and_comm]
        · rw [Finset.mem_filter] at hq
          rw [hq.2]
      rw [hpart, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ by simp
    rw [hcollapse]
    refine Finset.sum_bij (fun q _ ↦ Fin.cons a q) ?_ ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_univ _, by simp, ?_⟩
      rw [← Fin.succ_last, Fin.cons_succ]
      exact hq.2
    · intro q₁ _ q₂ _ heq
      have htail := congrArg Fin.tail heq
      simpa using htail
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨Fin.tail p, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [Fin.tail, Fin.succ_last] using hp.2.2
      · rw [← hp.2.1]
        exact Fin.cons_self_tail p
    · intro q _
      rw [Fin.prod_univ_succ]
      simp

private theorem trace_list_ofFn_prod {k : ℕ} (hk : 0 < k)
    (B : Fin k → Matrix (Fin 2) (Fin 2) ℝ) :
    ((List.ofFn B).prod).trace =
      ∑ j : Fin k → Fin 2,
        ∏ l : Fin k, B l (j l) (j (cycNext hk l)) := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, list_ofFn_prod_apply]
  have hdiag :
      ∑ a : Fin 2,
          ∑ p ∈ (Finset.univ : Finset (Fin (k + 1) → Fin 2)).filter
            (fun p ↦ p 0 = a ∧ p (Fin.last k) = a),
            ∏ i : Fin k, B i (p i.castSucc) (p i.succ) =
        ∑ p ∈ (Finset.univ : Finset (Fin (k + 1) → Fin 2)).filter
          (fun p ↦ p (Fin.last k) = p 0),
          ∏ i : Fin k, B i (p i.castSucc) (p i.succ) := by
    have hpart :
        ∑ a : Fin 2,
            ∑ p ∈ (Finset.univ : Finset (Fin (k + 1) → Fin 2)).filter
              (fun p ↦ p 0 = a ∧ p (Fin.last k) = a),
              ∏ i : Fin k, B i (p i.castSucc) (p i.succ) =
          ∑ a : Fin 2,
            ∑ p ∈ (Finset.univ : Finset (Fin (k + 1) → Fin 2)).filter
              (fun p ↦ p (Fin.last k) = p 0),
              if p 0 = a then ∏ i : Fin k, B i (p i.castSucc) (p i.succ) else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.trans h1.symm, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1.trans h2⟩⟩
    rw [hpart, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ by simp
  rw [hdiag]
  symm
  refine Finset.sum_bij (fun j _ ↦ Fin.snoc j (j ⟨0, hk⟩)) ?_ ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h0 : (0 : Fin (k + 1)) = (⟨0, hk⟩ : Fin k).castSucc := rfl
    rw [Fin.snoc_last, h0, Fin.snoc_castSucc]
  · intro j₁ _ j₂ _ heq
    funext l
    have hl := congrFun heq l.castSucc
    simpa using hl
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine ⟨fun l : Fin k ↦ p l.castSucc, Finset.mem_univ _, ?_⟩
    funext i
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last]
      exact hp.2.symm
    · intro l
      rw [Fin.snoc_castSucc]
  · intro j _
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [Fin.snoc_castSucc]
    congr 1
    by_cases hlt : l.1 + 1 < k
    · have hsucc : l.succ = (⟨l.1 + 1, hlt⟩ : Fin k).castSucc := by ext; rfl
      have hnxt : cycNext hk l = ⟨l.1 + 1, hlt⟩ := by
        ext; simp [cycNext, cycShift, Nat.mod_eq_of_lt hlt]
      rw [hsucc, Fin.snoc_castSucc, hnxt]
    · have heq : l.1 + 1 = k := by omega
      have hsucc : l.succ = Fin.last k := by ext; exact heq
      have hnxt : cycNext hk l = ⟨0, hk⟩ := by ext; simp [cycNext, cycShift, heq]
      rw [hsucc, Fin.snoc_last, hnxt]

private def subsetToFin2 {k : ℕ} : Finset (Fin k) ≃ (Fin k → Fin 2) where
  toFun S i := if i ∈ S then 0 else 1
  invFun j := Finset.univ.filter (fun i ↦ j i = 0)
  left_inv S := by
    ext i
    by_cases h : i ∈ S <;> simp [h]
  right_inv j := by
    funext i
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (j i) with h | h <;> simp [h]

private def cycPrevEquiv {k : ℕ} (hk : 0 < k) : Fin k ≃ Fin k where
  toFun := cycPrev hk
  invFun := cycNext hk
  left_inv := cycNext_cycPrev hk
  right_inv := cycPrev_cycNext hk

private def cycComplShiftEquiv {k : ℕ} (hk : 0 < k) :
    Finset (Fin k) ≃ Finset (Fin k) where
  toFun S := Sᶜ.map (cycPrevEquiv hk).toEmbedding
  invFun T := (T.map (cycPrevEquiv hk).symm.toEmbedding)ᶜ
  left_inv S := by
    ext i
    simp [cycPrevEquiv, cycNext_cycPrev]
  right_inv T := by
    ext i
    simp [cycPrevEquiv, cycPrev_cycNext]

private theorem trace_prod_matA_eq_sum {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ) :
    ((List.ofFn fun l : Fin k ↦ matA (n l)).prod).trace =
      ∑ S : Finset (Fin k),
        (3 : ℝ) ^ runCount k S * (2 : ℝ) ^ (k - runCount k S) *
          (xi + 2) ^ S.card * (xiBar + 2) ^ Sᶜ.card *
          xi ^ (∑ i ∈ S, n i) * xiBar ^ (∑ i ∈ Sᶜ, n i) := by
  rw [trace_list_ofFn_prod hk, ← Equiv.sum_comp subsetToFin2]
  have hstep1 :
      ∑ S : Finset (Fin k),
          ∏ l : Fin k, matA (n l) (subsetToFin2 S l) (subsetToFin2 S (cycNext hk l)) =
        ∑ S : Finset (Fin k),
          (3 : ℝ) ^ runCount k S * (2 : ℝ) ^ (k - runCount k S) *
            (xi + 2) ^ Sᶜ.card * (xiBar + 2) ^ S.card *
            xi ^ (∑ i ∈ Sᶜ, n (cycPrev hk i)) * xiBar ^ (∑ i ∈ S, n (cycPrev hk i)) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp_rw [matA_apply, Finset.prod_mul_distrib]
    have hc :
        ∏ l : Fin k, coeffC (subsetToFin2 S l) (subsetToFin2 S (cycNext hk l)) =
          (3 : ℝ) ^ runCount k S * (2 : ℝ) ^ (k - runCount k S) := by
      have hite :
          ∀ l : Fin k,
            coeffC (subsetToFin2 S l) (subsetToFin2 S (cycNext hk l)) =
              if (l ∈ S ↔ cycNext hk l ∈ S) then (3 : ℝ) else 2 := by
        intro l
        by_cases h1 : l ∈ S <;> by_cases h2 : cycNext hk l ∈ S <;>
          simp [coeffC, subsetToFin2, h1, h2]
      simp_rw [hite, Finset.prod_ite, Finset.prod_const]
      have hcard1 :
          (Finset.univ.filter fun l : Fin k ↦ (l ∈ S ↔ cycNext hk l ∈ S)).card =
            runCount k S :=
        (runCount_eq_card_same_adj hk S).symm
      have hcard2 :
          (Finset.univ.filter fun l : Fin k ↦ ¬ (l ∈ S ↔ cycNext hk l ∈ S)).card =
            k - runCount k S := by
        have htot :=
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
            (fun l : Fin k ↦ (l ∈ S ↔ cycNext hk l ∈ S))
        rw [Finset.card_univ, Fintype.card_fin, hcard1] at htot
        omega
      rw [hcard1, hcard2]
    have hd :
        ∏ l : Fin k, coeffD (n l) (subsetToFin2 S (cycNext hk l)) =
          (xi + 2) ^ Sᶜ.card * (xiBar + 2) ^ S.card *
            xi ^ (∑ i ∈ Sᶜ, n (cycPrev hk i)) * xiBar ^ (∑ i ∈ S, n (cycPrev hk i)) := by
      have hre :
          ∏ l : Fin k, coeffD (n l) (subsetToFin2 S (cycNext hk l)) =
            ∏ i : Fin k, coeffD (n (cycPrev hk i)) (subsetToFin2 S i) := by
        rw [← Equiv.prod_comp (cycPrevEquiv hk)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [cycPrevEquiv, cycNext_cycPrev]
      rw [hre, ← Finset.prod_mul_prod_compl S]
      have hS :
          ∏ i ∈ S, coeffD (n (cycPrev hk i)) (subsetToFin2 S i) =
            (xiBar + 2) ^ S.card * xiBar ^ (∑ i ∈ S, n (cycPrev hk i)) := by
        have heq :
            ∏ i ∈ S, coeffD (n (cycPrev hk i)) (subsetToFin2 S i) =
              ∏ i ∈ S, ((xiBar + 2) * xiBar ^ (n (cycPrev hk i))) :=
          Finset.prod_congr rfl fun i hi ↦ by simp [coeffD, subsetToFin2, hi]
        rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      have hSc :
          ∏ i ∈ Sᶜ, coeffD (n (cycPrev hk i)) (subsetToFin2 S i) =
            (xi + 2) ^ Sᶜ.card * xi ^ (∑ i ∈ Sᶜ, n (cycPrev hk i)) := by
        have heq :
            ∏ i ∈ Sᶜ, coeffD (n (cycPrev hk i)) (subsetToFin2 S i) =
              ∏ i ∈ Sᶜ, ((xi + 2) * xi ^ (n (cycPrev hk i))) :=
          Finset.prod_congr rfl fun i hi ↦ by
            simp [coeffD, subsetToFin2, Finset.mem_compl.mp hi]
        rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      rw [hS, hSc]
      ring
    rw [hc, hd]
    ring
  rw [hstep1]
  symm
  rw [← Equiv.sum_comp (cycComplShiftEquiv hk)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hT_compl : (cycComplShiftEquiv hk S)ᶜ = S.map (cycPrevEquiv hk).toEmbedding := by
    ext x
    simp only [cycComplShiftEquiv, Equiv.coe_fn_mk, Finset.mem_compl, Finset.mem_map,
      Equiv.toEmbedding_apply, cycPrevEquiv]
    constructor
    · intro hx
      refine ⟨cycNext hk x, ?_, cycPrev_cycNext hk x⟩
      by_contra hnot
      exact hx ⟨cycNext hk x, hnot, cycPrev_cycNext hk x⟩
    · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      exact hb (cycShift_injective hk (k - 1) hba ▸ ha)
  have hrun : runCount k (cycComplShiftEquiv hk S) = runCount k S := by
    change runCount k (Sᶜ.map ⟨fun i ↦ ⟨(i.1 + (k - 1)) % k, Nat.mod_lt _ hk⟩,
      cycShift_injective hk (k - 1)⟩) = runCount k S
    rw [runCount_shift hk Sᶜ (k - 1), runCount_compl hk S]
  have hcard1 : (cycComplShiftEquiv hk S).card = Sᶜ.card := by
    simp [cycComplShiftEquiv]
  have hcard2 : (cycComplShiftEquiv hk S)ᶜ.card = S.card := by
    rw [hT_compl, Finset.card_map]
  have hsum1 : ∑ i ∈ cycComplShiftEquiv hk S, n i = ∑ i ∈ Sᶜ, n (cycPrev hk i) := by
    simp [cycComplShiftEquiv, cycPrevEquiv]
  have hsum2 : ∑ i ∈ (cycComplShiftEquiv hk S)ᶜ, n i = ∑ i ∈ S, n (cycPrev hk i) := by
    rw [hT_compl, Finset.sum_map]
    rfl
  rw [hrun, hcard1, hcard2, hsum1, hsum2]

/-! ### Main combinatorial trace formula and real necklace functional `Phi` -/

/-- The right-hand side of the combinatorial trace formula for
`L (L R)^{n_1} R ⋯ L (L R)^{n_k} R`. -/
noncomputable def traceFormulaRHS {k : ℕ} (n : Fin k → ℕ) : ℝ :=
  (1 / ((10 : ℝ) ^ k * (2 : ℝ) ^ (∑ i, n i))) *
    ∑ S : Finset (Fin k),
      (3 : ℝ) ^ runCount k S * (2 : ℝ) ^ (k - runCount k S) *
        (xi + 2) ^ S.card * (xiBar + 2) ^ Sᶜ.card *
        xi ^ (∑ i ∈ S, n i) * xiBar ^ (∑ i ∈ Sᶜ, n i)

/-- Defining equation for `traceFormulaRHS`. -/
theorem traceFormulaRHS_def {k : ℕ} (n : Fin k → ℕ) :
    traceFormulaRHS n =
      (1 / ((10 : ℝ) ^ k * (2 : ℝ) ^ (∑ i, n i))) *
        ∑ S : Finset (Fin k),
          (3 : ℝ) ^ runCount k S * (2 : ℝ) ^ (k - runCount k S) *
            (xi + 2) ^ S.card * (xiBar + 2) ^ Sᶜ.card *
            xi ^ (∑ i ∈ S, n i) * xiBar ^ (∑ i ∈ Sᶜ, n i) := by
  rw [traceFormulaRHS]

/-- The real-valued combinatorial necklace formula `Φ(n_1, …, n_k)` with integer exponent
`r(S) - 1` on `3` (accounting for subsets with `r(S) = 0`). -/
noncomputable def phiFormulaReal {k : ℕ} (n : Fin k → ℕ) : ℝ :=
  (1 / ((10 : ℝ) ^ k * (2 : ℝ) ^ (∑ i, n i))) *
    ∑ S : Finset (Fin k),
      (3 : ℝ) ^ ((runCount k S : ℤ) - 1) * (2 : ℝ) ^ (k - runCount k S) *
        (xi + 2) ^ S.card * (xiBar + 2) ^ Sᶜ.card *
        xi ^ (∑ i ∈ S, n i) * xiBar ^ (∑ i ∈ Sᶜ, n i)

/-- Defining equation for `phiFormulaReal`. -/
theorem phiFormulaReal_def {k : ℕ} (n : Fin k → ℕ) :
    phiFormulaReal n =
      (1 / ((10 : ℝ) ^ k * (2 : ℝ) ^ (∑ i, n i))) *
        ∑ S : Finset (Fin k),
          (3 : ℝ) ^ ((runCount k S : ℤ) - 1) * (2 : ℝ) ^ (k - runCount k S) *
            (xi + 2) ^ S.card * (xiBar + 2) ^ Sᶜ.card *
            xi ^ (∑ i ∈ S, n i) * xiBar ^ (∑ i ∈ Sᶜ, n i) := by
  rw [phiFormulaReal]

/-- The real combinatorial formula `phiFormulaReal` equals one third of `traceFormulaRHS`. -/
theorem phiFormulaReal_eq_div_three {k : ℕ} (n : Fin k → ℕ) :
    phiFormulaReal n = traceFormulaRHS n / 3 := by
  rw [phiFormulaReal_def, traceFormulaRHS_def, mul_div_assoc,
    div_eq_mul_inv (∑ S : Finset (Fin k), _), Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h3 : (3 : ℝ) ^ ((runCount k S : ℤ) - 1) = (3 : ℝ) ^ runCount k S * (3 : ℝ)⁻¹ := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, zpow_one, div_eq_mul_inv]
  rw [h3]
  ring

/-- Combinatorial trace formula: for `0 < k` and any `n : Fin k → ℕ`, the trace of
`L (L R)^{n_0} R ⋯ L (L R)^{n_{k-1}} R` equals `traceFormulaRHS n`. -/
theorem wordTraceLR_eq_traceFormulaRHS {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ) :
    (wordTraceLR (List.ofFn n) : ℝ) = traceFormulaRHS n := by
  have hne : List.ofFn n ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp at hlen
    omega
  rw [wordTraceLR_eq_scaled_trace_matA hne, traceFormulaRHS_def, List.length_ofFn,
    List.sum_ofFn, List.map_ofFn]
  congr 1
  exact trace_prod_matA_eq_sum hk n

/-- The real necklace functional `phiFormulaReal n` equals one third of
`wordTraceLR (List.ofFn n)`. -/
theorem phiFormulaReal_eq_wordTraceLR_div_three {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ) :
    phiFormulaReal n = (wordTraceLR (List.ofFn n) : ℝ) / 3 := by
  rw [phiFormulaReal_eq_div_three, wordTraceLR_eq_traceFormulaRHS hk]

/-- Evaluation of the real necklace formula `Φ` on an exponent list. -/
noncomputable def phiRealList (ns : List ℕ) : ℝ :=
  phiFormulaReal (fun i : Fin ns.length ↦ ns[i])

/-- Defining equation for `phiRealList`. -/
theorem phiRealList_def (ns : List ℕ) :
    phiRealList ns = phiFormulaReal (fun i : Fin ns.length ↦ ns[i]) := by
  rw [phiRealList]

/-- On every nonempty exponent list, `phiRealList ns` equals `(wordTraceLR ns : ℝ) / 3`. -/
theorem phiRealList_eq_wordTraceLR_div_three {ns : List ℕ} (hne : ns ≠ []) :
    phiRealList ns = (wordTraceLR ns : ℝ) / 3 := by
  rw [phiRealList_def, phiFormulaReal_eq_wordTraceLR_div_three (List.length_pos_iff.mpr hne)]
  have hof : List.ofFn (fun i : Fin ns.length ↦ ns[i]) = ns :=
    List.ext_getElem (by simp) (fun i hi _ ↦ by simp)
  rw [hof]

/-- `phiRealList` is invariant under cyclic rotations of the exponent list. -/
theorem phiRealList_eq_of_isRotated {ns ms : List ℕ} (h : ns ~r ms) :
    phiRealList ns = phiRealList ms := by
  obtain ⟨r, rfl⟩ := h
  by_cases hns : ns = []
  · subst hns; rfl
  · have hrot : ns.rotate r ≠ [] := by
      intro hr
      have hlen := congrArg List.length hr
      rw [List.length_rotate, List.length_nil] at hlen
      exact hns (List.length_eq_zero_iff.mp hlen)
    rw [phiRealList_eq_wordTraceLR_div_three hns, phiRealList_eq_wordTraceLR_div_three hrot,
      wordTraceLR_rotate]

/-- The real-valued combinatorial necklace function `Φ` descended to `Cycle ℕ`. -/
noncomputable def phiRealCycle (c : Cycle ℕ) : ℝ :=
  Quotient.liftOn' c phiRealList (fun _ _ h ↦ phiRealList_eq_of_isRotated h)

/-- Defining equation for `phiRealCycle`. -/
theorem phiRealCycle_def (c : Cycle ℕ) :
    phiRealCycle c =
      Quotient.liftOn' c phiRealList (fun _ _ h ↦ phiRealList_eq_of_isRotated h) := by
  rw [phiRealCycle]

/-- Evaluation of `phiRealCycle` on a list coerced to `Cycle ℕ`. -/
@[simp]
theorem phiRealCycle_ofList (ns : List ℕ) : phiRealCycle (ns : Cycle ℕ) = phiRealList ns := by
  rw [phiRealCycle_def]
  rfl

/-- On every nonempty cycle, `phiRealCycle` equals one third of `cycleTraceLR`. -/
theorem phiRealCycle_eq_cycleTraceLR_div_three {ns : List ℕ} (hne : ns ≠ []) :
    phiRealCycle (ns : Cycle ℕ) = (cycleTraceLR (ns : Cycle ℕ) : ℝ) / 3 := by
  rw [phiRealCycle_ofList, cycleTraceLR_ofList, phiRealList_eq_wordTraceLR_div_three hne]

/-! ### Concrete evaluations of `phiRealList` -/

/-- Concrete evaluation: `phiRealList [0] = 1`. -/
theorem phiRealList_singleton_zero : phiRealList [0] = 1 := by
  rw [phiRealList_eq_wordTraceLR_div_three (by simp), wordTraceLR_singleton_zero]
  norm_num

/-- Concrete evaluation: `phiRealList [1] = 2`. -/
theorem phiRealList_singleton_one : phiRealList [1] = 2 := by
  rw [phiRealList_eq_wordTraceLR_div_three (by simp), wordTraceLR_singleton_one]
  norm_num

/-- Concrete evaluation: `phiRealList [2] = 5`. -/
theorem phiRealList_singleton_two : phiRealList [2] = 5 := by
  rw [phiRealList_eq_wordTraceLR_div_three (by simp), wordTraceLR_singleton_two]
  norm_num

/-- Concrete evaluation: `phiRealList [1, 2] = 29`. -/
theorem phiRealList_pair_one_two : phiRealList [1, 2] = 29 := by
  rw [phiRealList_eq_wordTraceLR_div_three (by simp), wordTraceLR_pair_one_two]
  norm_num

end

end Papers.arxiv_2501_15550
