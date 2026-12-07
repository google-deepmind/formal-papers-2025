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

public import Papers.arxiv_2502_19923.Contraction
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Optimal Positional Schedulers for Reachability Bellman Operators

Formalization of finite-horizon reachability decompositions, monotone convergence of value
iteration from `0` to `maxReachProb` and `minReachProb` (`main.tex:158-160`), existence of
optimal positional schedulers for arbitrary finite MDPs (`Proposition \ref{vi-positional}`), and
identification of `maxReachProb` and `minReachProb` on non-sink states with `uniqueFixedPoint M
.max` and `uniqueFixedPoint M .min` in finite rational MDPs without end components.

## Main declarations

- `Papers.arxiv_2502_19923.tendsto_iterate_bellmanOp_zero_maxReachProb`,
  `Papers.arxiv_2502_19923.tendsto_iterate_bellmanOp_zero_minReachProb`: convergence of
  `((bellmanOp M kind)^[n]) 0` to `maxReachProb` and `minReachProb` without assuming no end
  components (`main.tex:158-160`).
- `Papers.arxiv_2502_19923.exists_optimal_positional_schedulers`: existence of positional
  schedulers `π_max` and `π_min` achieving `maxReachProb M s` and `minReachProb M s` for all
  `s : S` in an arbitrary finite MDP (`Proposition \ref{vi-positional}`).
- `Papers.arxiv_2502_19923.maxReachProb_eq_uniqueFixedPoint`,
  `Papers.arxiv_2502_19923.minReachProb_eq_uniqueFixedPoint`,
  `Papers.arxiv_2502_19923.exists_optimal_positional_schedulers_eq_fixedPoint`: equality of
  optimal reachability probabilities and `uniqueFixedPoint` under `HasNoEndComponents M`.

## Source correspondence

Corresponds to `main.tex`:
- `main.tex:102-107` (`Proposition \ref{vi-positional}`): `exists_optimal_positional_schedulers`,
  `exists_optimal_positional_schedulers_eq_fixedPoint`.
- `main.tex:158-160` (Monotone VI convergence to optimal reachability probabilities):
  `tendsto_iterate_bellmanOp_zero_maxReachProb`, `tendsto_iterate_bellmanOp_zero_minReachProb`,
  `maxReachProb_eq_uniqueFixedPoint`, `minReachProb_eq_uniqueFixedPoint`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix NNReal Topology
open Filter

namespace Papers.arxiv_2502_19923

/-! ### Optimal Positional Schedulers (`Proposition \ref{vi-positional}`) -/

section PositionalOpt

variable {S : Type*} {Act : S → Type*} [Fintype S] [DecidableEq S] [∀ s, Fintype (Act s)]

private abbrev ValidPathLen (M : ReachMDP S Act) (s s' : S) (k : ℕ) : Type _ :=
  {π : ValidPath M s s' // π.len = k}

private noncomputable instance instFintypeValidPathLen (M : ReachMDP S Act) (s s' : S) (k : ℕ) :
    Fintype (ValidPathLen M s s' k) :=
  Fintype.ofInjective (fun π : ValidPathLen M s s' k ↦ fun j : Fin (k + 1) ↦
    π.1.states (j.cast (congrArg (· + 1) π.2.symm))) fun π₁ π₂ h ↦ by
    apply Subtype.ext
    rcases π₁ with ⟨⟨l₁, st₁, hhead₁, hlast₁, hno₁⟩, hl₁⟩
    rcases π₂ with ⟨⟨l₂, st₂, hhead₂, hlast₂, hno₂⟩, hl₂⟩
    dsimp only at hl₁ hl₂
    subst hl₁ hl₂
    have hst : st₁ = st₂ := funext fun j ↦ congrFun h j
    subst hst
    rfl

private noncomputable def reachProbAt (M : ReachMDP S Act) (σ : Scheduler M) (s : S) (k : ℕ) : ℝ :=
  ∑ π : ValidPathLen M s M.target k, (pathProb M σ π.1 : ℝ)

private noncomputable def reachProbLe (M : ReachMDP S Act) (σ : Scheduler M) (s : S) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), reachProbAt M σ s k

private def shiftScheduler {M : ReachMDP S Act} (σ : Scheduler M) (s₀ : S) : Scheduler M :=
  fun hist v ↦ σ (s₀ :: hist) v

private lemma shiftScheduler_toScheduler {M : ReachMDP S Act} (π : PositionalScheduler M)
    (s₀ : S) :
    shiftScheduler (PositionalScheduler.toScheduler π) s₀ =
      PositionalScheduler.toScheduler π := by
  funext hist v
  simp [shiftScheduler]

private lemma reachProbAt_target_zero (M : ReachMDP S Act) (σ : Scheduler M) :
    reachProbAt M σ M.target 0 = 1 := by
  let π₀ : ValidPathLen M M.target M.target 0 :=
    ⟨⟨0, fun _ ↦ M.target, rfl, rfl, fun i ↦ i.elim0⟩, rfl⟩
  rw [reachProbAt, Finset.sum_eq_single π₀]
  · simp [π₀, pathProb_def]
  · intro π _ hne
    exfalso
    apply hne
    apply Subtype.ext
    rcases π with ⟨⟨l, st, hhead, hlast, hno⟩, hl⟩
    dsimp only at hl
    subst hl
    have hst : st = fun _ ↦ M.target := funext fun j ↦ by
      have hj : j = 0 := Fin.eq_zero j
      rw [hj, hhead]
    subst hst
    rfl
  · intro h
    exact absurd (Finset.mem_univ π₀) h

private lemma reachProbAt_target_succ (M : ReachMDP S Act) (σ : Scheduler M) (k : ℕ) :
    reachProbAt M σ M.target (k + 1) = 0 := by
  have hemp : IsEmpty (ValidPathLen M M.target M.target (k + 1)) :=
    ⟨fun π ↦ by
      have h0 := π.1.no_early_target ⟨0, by omega⟩
      exact h0 π.1.head_eq⟩
  simp [reachProbAt]

private lemma reachProbLe_target (M : ReachMDP S Act) (σ : Scheduler M) (n : ℕ) :
    reachProbLe M σ M.target n = 1 := by
  rw [reachProbLe, Finset.sum_range_succ']
  simp [reachProbAt_target_zero, reachProbAt_target_succ]

private lemma reachProbAt_fail (M : ReachMDP S Act) (σ : Scheduler M) (k : ℕ) :
    reachProbAt M σ M.fail k = 0 := by
  cases k with
  | zero =>
    have hemp : IsEmpty (ValidPathLen M M.fail M.target 0) :=
      ⟨fun π ↦ M.target_ne_fail.symm (by
        rcases π with ⟨⟨l, st, hhead, hlast, _⟩, hl⟩
        dsimp only at hl
        subst hl
        exact hhead.symm.trans hlast)⟩
    simp [reachProbAt]
  | succ k =>
    simp only [reachProbAt]
    refine Finset.sum_eq_zero fun π _ ↦ ?_
    have hp0 : pathProb M σ π.1 = 0 := by
      rw [pathProb_def]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) ?_
      rw [stepProb_def, dite_eq_right]
      intro h
      have h0 : (⟨0, by omega⟩ : Fin π.1.len).castSucc = 0 := rfl
      exact h.2 (h0 ▸ π.1.head_eq)
    simp [hp0]

private lemma reachProbLe_fail (M : ReachMDP S Act) (σ : Scheduler M) (n : ℕ) :
    reachProbLe M σ M.fail n = 0 := by
  simp [reachProbLe, reachProbAt_fail]

private lemma reachProbAt_nonSink_zero (M : ReachMDP S Act) (σ : Scheduler M) (s : M.NonSink) :
    reachProbAt M σ s.1 0 = 0 := by
  have hemp : IsEmpty (ValidPathLen M s.1 M.target 0) :=
    ⟨fun π ↦ s.2.1 (by
      rcases π with ⟨⟨l, st, hhead, hlast, _⟩, hl⟩
      dsimp only at hl
      subst hl
      exact hhead.symm.trans hlast)⟩
  simp [reachProbAt]

private def validPathLenSuccEquiv (M : ReachMDP S Act) (s : M.NonSink) (k : ℕ) :
    ValidPathLen M s.1 M.target (k + 1) ≃ Σ u : S, ValidPathLen M u M.target k where
  toFun π :=
    ⟨π.1.states (Fin.succ ⟨0, by omega⟩),
      ⟨⟨k, fun j ↦ π.1.states ((j.cast π.2.symm).succ), rfl,
        by
          have hl : ((Fin.last k).cast π.2.symm).succ = Fin.last π.1.len := by
            ext
            simp [π.2]
          rw [hl]
          exact π.1.last_eq,
        fun i ↦ by
          have hc : ((i.castSucc.cast π.2.symm).succ) = ((i.succ.cast π.2.symm).castSucc) := by
            ext
            rfl
          rw [hc]
          exact π.1.no_early_target (i.succ.cast π.2.symm)⟩, rfl⟩⟩
  invFun uπ :=
    ⟨⟨k + 1, Fin.cases s.1 (fun j ↦ uπ.2.1.states (j.cast (congrArg (· + 1) uπ.2.2.symm))),
      by simp,
      by
        rw [← Fin.succ_last, Fin.cases_succ]
        have hl : (Fin.last k).cast (congrArg (· + 1) uπ.2.2.symm) = Fin.last uπ.2.1.len := by
          ext
          simp [uπ.2.2]
        rw [hl]
        exact uπ.2.1.last_eq,
      fun i ↦ by
        refine Fin.cases ?_ ?_ i
        · simp [s.2.1]
        · intro j
          have hc : (j.succ).castSucc = (j.castSucc).succ := rfl
          rw [hc, Fin.cases_succ]
          have hjc :
              (j.castSucc).cast (congrArg (· + 1) uπ.2.2.symm) =
                (j.cast uπ.2.2.symm).castSucc := by
            ext
            rfl
          rw [hjc]
          exact uπ.2.1.no_early_target (j.cast uπ.2.2.symm)⟩, rfl⟩
  left_inv π := by
    apply Subtype.ext
    rcases π with ⟨⟨l, st, hhead, hlast, hno⟩, hl⟩
    dsimp only at hl
    subst hl
    have hst : Fin.cases s.1 (fun j : Fin (k + 1) ↦ st j.succ) = st := by
      funext j
      refine Fin.cases ?_ ?_ j
      · simpa using hhead.symm
      · intro i
        simp
    dsimp only [Fin.cast_refl]
    congr 1
  right_inv uπ := by
    rcases uπ with ⟨u, ⟨⟨l, st, hhead, hlast, hno⟩, hl⟩⟩
    dsimp only at hl
    subst hl
    have hu : Fin.cases s.1 (fun j : Fin (l + 1) ↦ st (j.cast rfl)) (0 : Fin (l + 1)).succ = u := by
      rw [Fin.cases_succ]
      exact hhead
    refine Sigma.ext hu ?_
    cases hu
    rfl

private lemma reachProbAt_nonSink_succ (M : ReachMDP S Act) (σ : Scheduler M) (s : M.NonSink)
    (k : ℕ) :
    reachProbAt M σ s.1 (k + 1) =
      ∑ u : S, (M.prob s.1 (σ [] s) u : ℝ) * reachProbAt M (shiftScheduler σ s.1) u k := by
  rw [reachProbAt, ← Equiv.sum_comp (validPathLenSuccEquiv M s k).symm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [reachProbAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [← Rat.cast_mul, Rat.cast_inj]
  rcases π with ⟨⟨l, st, hhead, hlast, hno⟩, hl⟩
  dsimp only at hl
  subst hl
  rw [pathProb_def, pathProb_def]
  change
    (∏ i : Fin (l + 1),
      stepProb M σ (List.ofFn fun j : Fin i.1 ↦
        (Fin.cases s.1 st : Fin (l + 2) → S)
          ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_trans j.2 i.2)⟩)
        ((Fin.cases s.1 st : Fin (l + 2) → S) i.castSucc)
        ((Fin.cases s.1 st : Fin (l + 2) → S) i.succ)) =
    M.prob s.1 (σ [] s) u *
      ∏ i : Fin l,
        stepProb M (shiftScheduler σ s.1) (List.ofFn fun j : Fin i.1 ↦
          st ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_trans j.2 i.2)⟩)
          (st i.castSucc) (st i.succ)
  rw [Fin.prod_univ_succ]
  congr 1
  · simp only [stepProb_def, Fin.castSucc_zero, Fin.cases_zero]
    split_ifs with hu
    · rw [Fin.cases_succ]
      simp [hhead]
    · exact absurd s.2 hu
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hhist :
        List.ofFn (fun j : Fin i.succ.1 ↦
          (Fin.cases s.1 st : Fin (l + 2) → S)
            ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_trans j.2 i.succ.2)⟩) =
        s.1 :: List.ofFn (fun j : Fin i.1 ↦
          st ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_trans j.2 i.2)⟩) := by
      rw [List.ofFn_succ]
      rfl
    have hidx : i.succ.castSucc = i.castSucc.succ := rfl
    dsimp only
    rw [hidx, Fin.cases_succ, Fin.cases_succ, hhist, stepProb_def, stepProb_def]
    simp only [shiftScheduler]

private lemma reachProbLe_nonSink_succ (M : ReachMDP S Act) (σ : Scheduler M) (s : M.NonSink)
    (n : ℕ) :
    reachProbLe M σ s.1 (n + 1) =
      actionVal M s (σ [] s) (fun u : M.NonSink ↦ reachProbLe M (shiftScheduler σ s.1) u.1 n) := by
  rw [reachProbLe, Finset.sum_range_succ', reachProbAt_nonSink_zero, add_zero]
  simp_rw [reachProbAt_nonSink_succ]
  rw [Finset.sum_comm]
  have hpart :
      ∑ u : S, ∑ m ∈ Finset.range (n + 1),
          (M.prob s.1 (σ [] s) u : ℝ) * reachProbAt M (shiftScheduler σ s.1) u m =
        (∑ u : M.NonSink, ∑ m ∈ Finset.range (n + 1),
          (M.prob s.1 (σ [] s) u.1 : ℝ) * reachProbAt M (shiftScheduler σ s.1) u.1 m) +
        (∑ m ∈ Finset.range (n + 1),
          (M.prob s.1 (σ [] s) M.target : ℝ) * reachProbAt M (shiftScheduler σ s.1) M.target m) +
        (∑ m ∈ Finset.range (n + 1),
          (M.prob s.1 (σ [] s) M.fail : ℝ) * reachProbAt M (shiftScheduler σ s.1) M.fail m) := by
    let nonSinkSet : Finset S := Finset.univ.filter fun u : S ↦ u ≠ M.target ∧ u ≠ M.fail
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset S))
      (p := fun u : S ↦ u ≠ M.target ∧ u ≠ M.fail)
      (f := fun u : S ↦ ∑ m ∈ Finset.range (n + 1),
        (M.prob s.1 (σ [] s) u : ℝ) * reachProbAt M (shiftScheduler σ s.1) u m)
    have hcomp :
        Finset.univ.filter (fun u : S ↦ ¬ (u ≠ M.target ∧ u ≠ M.fail)) = {M.target, M.fail} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, ne_eq, not_not,
        Finset.mem_insert, Finset.mem_singleton]
    rw [hcomp, Finset.sum_pair M.target_ne_fail] at hsplit
    rw [← hsplit, add_assoc]
    congr 1
    exact Finset.sum_subtype nonSinkSet (fun u ↦ by simp [nonSinkSet]) _
  rw [hpart, actionVal_def]
  have ht :
      ∑ m ∈ Finset.range (n + 1),
        (M.prob s.1 (σ [] s) M.target : ℝ) * reachProbAt M (shiftScheduler σ s.1) M.target m =
      (M.prob s.1 (σ [] s) M.target : ℝ) := by
    rw [← Finset.mul_sum, ← reachProbLe, reachProbLe_target, mul_one]
  have hf :
      ∑ m ∈ Finset.range (n + 1),
        (M.prob s.1 (σ [] s) M.fail : ℝ) * reachProbAt M (shiftScheduler σ s.1) M.fail m = 0 := by
    rw [← Finset.mul_sum, ← reachProbLe, reachProbLe_fail, mul_zero]
  rw [ht, hf, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.mul_sum, reachProbLe]

private lemma reachProbLe_le_iterate_max (M : ReachMDP S Act) (σ : Scheduler M) :
    ∀ (n : ℕ) (s : M.NonSink), reachProbLe M σ s.1 n ≤ ((bellmanOp M .max)^[n]) 0 s
  | 0, s => by
    simp [reachProbLe, reachProbAt_nonSink_zero]
  | n + 1, s => by
    rw [reachProbLe_nonSink_succ, Function.iterate_succ_apply', bellmanOp_max, maxBellmanOp_apply]
    refine (actionVal_mono M s (σ [] s) fun u ↦ reachProbLe_le_iterate_max M
      (shiftScheduler σ s.1) n u).trans ?_
    exact Finset.le_sup' (fun a ↦ actionVal M s a (((bellmanOp M .max)^[n]) 0))
      (Finset.mem_univ (σ [] s))

private lemma iterate_min_le_reachProbLe (M : ReachMDP S Act) (σ : Scheduler M) :
    ∀ (n : ℕ) (s : M.NonSink), ((bellmanOp M .min)^[n]) 0 s ≤ reachProbLe M σ s.1 n
  | 0, s => by
    simp [reachProbLe, reachProbAt_nonSink_zero]
  | n + 1, s => by
    rw [reachProbLe_nonSink_succ, Function.iterate_succ_apply', bellmanOp_min, minBellmanOp_apply]
    refine (Finset.inf'_le (fun a ↦ actionVal M s a (((bellmanOp M .min)^[n]) 0))
      (Finset.mem_univ (σ [] s))).trans ?_
    exact actionVal_mono M s (σ [] s) fun u ↦ iterate_min_le_reachProbLe M
      (shiftScheduler σ s.1) n u

private lemma reachProbLe_le_one (M : ReachMDP S Act) (σ : Scheduler M) (s : S) (n : ℕ) :
    reachProbLe M σ s n ≤ 1 := by
  by_cases hst : s = M.target
  · subst hst; rw [reachProbLe_target]
  · by_cases hsf : s = M.fail
    · subst hsf; rw [reachProbLe_fail]; exact zero_le_one
    · have h0 : (0 : M.NonSink → ℝ) ∈ unitCube M.NonSink := by
        rw [mem_unitCube_iff]; intro _; exact ⟨le_rfl, zero_le_one⟩
      have hn := (bellmanOp_mapsTo_unitCube M .max).iterate n h0
      rw [mem_unitCube_iff] at hn
      exact (reachProbLe_le_iterate_max M σ n ⟨s, hst, hsf⟩).trans (hn ⟨s, hst, hsf⟩).2

private lemma summable_reachProb (M : ReachMDP S Act) (σ : Scheduler M) (s : S) :
    Summable (fun π : ValidPath M s M.target ↦ (pathProb M σ π : ℝ)) := by
  have hsum_k : Summable (fun k : ℕ ↦ reachProbAt M σ s k) := by
    refine summable_of_sum_range_le (c := 1) (fun k ↦ Finset.sum_nonneg fun π _ ↦
      Rat.cast_nonneg.mpr (pathProb_nonneg M σ π.1)) fun n ↦ ?_
    calc
      ∑ k ∈ Finset.range n, reachProbAt M σ s k
        ≤ ∑ k ∈ Finset.range (n + 1), reachProbAt M σ s k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n)) fun k _ _ ↦
            Finset.sum_nonneg fun π _ ↦ Rat.cast_nonneg.mpr (pathProb_nonneg M σ π.1)
      _ = reachProbLe M σ s n := rfl
      _ ≤ 1 := reachProbLe_le_one M σ s n
  rw [← (Equiv.sigmaFiberEquiv (ValidPath.len : ValidPath M s M.target → ℕ)).summable_iff]
  refine (summable_sigma_of_nonneg
    (fun p : Σ k : ℕ, ValidPathLen M s M.target k ↦
      Rat.cast_nonneg.mpr (pathProb_nonneg M σ p.2.1))).mpr ?_
  refine ⟨fun k ↦ (hasSum_fintype _).summable, ?_⟩
  simpa only [reachProbAt, tsum_fintype] using hsum_k

private lemma tendsto_reachProbLe (M : ReachMDP S Act) (σ : Scheduler M) (s : S) :
    Tendsto (fun n ↦ reachProbLe M σ s n) atTop (nhds (reachProb M σ s)) := by
  have hsum := summable_reachProb M σ s
  have hsigma :=
    (Equiv.sigmaFiberEquiv (ValidPath.len : ValidPath M s M.target → ℕ)).summable_iff.mpr hsum
  have htsum_sigma := hsigma.tsum_sigma' (fun k ↦ (hasSum_fintype _).summable)
  dsimp only [Function.comp_apply] at htsum_sigma
  have htsum_eq : reachProb M σ s = ∑' k : ℕ, reachProbAt M σ s k := by
    rw [reachProb_def,
      ← (Equiv.sigmaFiberEquiv (ValidPath.len : ValidPath M s M.target → ℕ)).tsum_eq,
      htsum_sigma]
    simp only [tsum_fintype, reachProbAt, Equiv.sigmaFiberEquiv_apply]
  have hsum_k : Summable (fun k : ℕ ↦ reachProbAt M σ s k) := by
    have h2 := hsigma.sigma
    simp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply, tsum_fintype] at h2
    exact h2
  rw [htsum_eq]
  exact hsum_k.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private lemma reachProb_target (M : ReachMDP S Act) (σ : Scheduler M) :
    reachProb M σ M.target = 1 := by
  refine tendsto_nhds_unique (tendsto_reachProbLe M σ M.target) ?_
  simp [reachProbLe_target]

private lemma reachProb_fail (M : ReachMDP S Act) (σ : Scheduler M) :
    reachProb M σ M.fail = 0 := by
  refine tendsto_nhds_unique (tendsto_reachProbLe M σ M.fail) ?_
  simp [reachProbLe_fail]

private lemma reachProb_nonneg (M : ReachMDP S Act) (σ : Scheduler M) (s : S) :
    0 ≤ reachProb M σ s := by
  rw [reachProb_def]
  exact tsum_nonneg fun π ↦ Rat.cast_nonneg.mpr (pathProb_nonneg M σ π)

private lemma reachProb_le_one (M : ReachMDP S Act) (σ : Scheduler M) (s : S) :
    reachProb M σ s ≤ 1 :=
  le_of_tendsto (tendsto_reachProbLe M σ s) (Eventually.of_forall (reachProbLe_le_one M σ s))

private lemma reachProbLe_positional_eq_iterate (M : ReachMDP S Act) (π : PositionalScheduler M) :
    ∀ (n : ℕ) (s : M.NonSink),
      reachProbLe M (PositionalScheduler.toScheduler π) s.1 n =
        ((fun v : M.NonSink → ℝ ↦ fun u ↦ actionVal M u (π u) v)^[n]) 0 s
  | 0, s => by
    simp [reachProbLe, reachProbAt_nonSink_zero]
  | n + 1, s => by
    rw [reachProbLe_nonSink_succ, PositionalScheduler.toScheduler_apply,
      shiftScheduler_toScheduler, Function.iterate_succ_apply']
    congr 1
    funext u
    exact reachProbLe_positional_eq_iterate M π n u

private lemma reachProbLe_mono (M : ReachMDP S Act) (σ : Scheduler M) (s : S) :
    Monotone (reachProbLe M σ s) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [reachProbLe, reachProbLe]
    nth_rw 2 [Finset.sum_range_succ]
    rw [reachProbAt]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun (π : ValidPathLen M s M.target (n + 1)) _ ↦
        (Rat.cast_nonneg (K := ℝ)).mpr (pathProb_nonneg M σ π.1))

private lemma reachProbLe_le_reachProb (M : ReachMDP S Act) (σ : Scheduler M) (s : S) (n : ℕ) :
    reachProbLe M σ s n ≤ reachProb M σ s :=
  ge_of_tendsto (tendsto_reachProbLe M σ s)
    (Filter.eventually_atTop.mpr ⟨n, fun _ hm ↦ reachProbLe_mono M σ s hm⟩)

private lemma continuous_bellmanOp (M : ReachMDP S Act) (kind : BellmanKind) :
    Continuous (bellmanOp M kind) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [← linfDist_eq_dist] at hy ⊢
  exact (linfDist_bellmanOp_le M kind y x).trans_lt hy

private lemma exists_tendsto_iterate_bellmanOp_zero (M : ReachMDP S Act) (kind : BellmanKind) :
    ∃ x : M.NonSink → ℝ,
      x ∈ unitCube M.NonSink ∧
      Tendsto (fun n ↦ ((bellmanOp M kind)^[n]) 0) atTop (nhds x) ∧
      bellmanOp M kind x = x := by
  have h0 : (0 : M.NonSink → ℝ) ∈ unitCube M.NonSink := by
    rw [mem_unitCube_iff]; intro _; exact ⟨le_rfl, zero_le_one⟩
  have hcube : ∀ n : ℕ, ((bellmanOp M kind)^[n]) 0 ∈ unitCube M.NonSink :=
    fun n ↦ (bellmanOp_mapsTo_unitCube M kind).iterate n h0
  have hlim : ∀ s : M.NonSink, ∃ l : ℝ,
      Tendsto (fun n ↦ ((bellmanOp M kind)^[n]) 0 s) atTop (nhds l) := by
    intro s
    have hmono : Monotone (fun n ↦ ((bellmanOp M kind)^[n]) 0 s) :=
      fun m n hmn ↦ monotone_iterate_bellmanOp_zero M kind hmn s
    have hbdd : BddAbove (Set.range fun n ↦ ((bellmanOp M kind)^[n]) 0 s) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; exact ((mem_unitCube_iff _).mp (hcube n) s).2⟩
    exact ⟨_, tendsto_atTop_ciSup hmono hbdd⟩
  choose x hx using hlim
  have htend : Tendsto (fun n ↦ ((bellmanOp M kind)^[n]) 0) atTop (nhds x) :=
    tendsto_pi_nhds.mpr hx
  have hxcube : x ∈ unitCube M.NonSink := by
    rw [mem_unitCube_iff]
    intro s
    exact isClosed_Icc.mem_of_tendsto (hx s) (Eventually.of_forall fun n ↦
      (mem_unitCube_iff _).mp (hcube n) s)
  have hfp : bellmanOp M kind x = x := by
    have h1 : Tendsto (fun n ↦ bellmanOp M kind (((bellmanOp M kind)^[n]) 0)) atTop
        (nhds (bellmanOp M kind x)) :=
      ((continuous_bellmanOp M kind).tendsto x).comp htend
    have h2 : Tendsto (fun n ↦ bellmanOp M kind (((bellmanOp M kind)^[n]) 0)) atTop (nhds x) := by
      have hshift := htend.comp (tendsto_add_atTop_nat 1)
      exact hshift.congr fun n ↦ by simp [Function.iterate_succ_apply']
    exact tendsto_nhds_unique h1 h2
  exact ⟨x, hxcube, htend, hfp⟩

private lemma abs_actionVal_sub_le (M : ReachMDP S Act) (s : M.NonSink) (a : Act s.1)
    (u v : M.NonSink → ℝ) :
    |actionVal M s a u - actionVal M s a v| ≤ linfDist u v := by
  have hdiff : actionVal M s a u - actionVal M s a v =
      ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * (u s' - v s') := by
    simp only [actionVal_def, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  calc
    |∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * (u s' - v s')|
      ≤ ∑ s' : M.NonSink, |(M.prob s.1 a s'.1 : ℝ) * (u s' - v s')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * |u s' - v s'| := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (Rat.cast_nonneg.mpr (M.prob_nonneg s.1 a s'.1))]
    _ ≤ ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * linfDist u v := by
        refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
          (abs_sub_le_linfDist u v s') (Rat.cast_nonneg.mpr (M.prob_nonneg s.1 a s'.1))
    _ = (∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ)) * linfDist u v := by rw [← Finset.sum_mul]
    _ ≤ 1 * linfDist u v := by
        refine mul_le_mul_of_nonneg_right ?_ (linfDist_nonneg u v)
        have hq := Rat.cast_mono (K := ℝ) (M.sum_nonSink_prob_le_one s.1 a)
        simpa only [Rat.cast_sum, Rat.cast_one] using hq
    _ = linfDist u v := one_mul _

private lemma exists_optimal_positional_min (M : ReachMDP S Act) :
    ∃ (π_min : PositionalScheduler M),
      (∀ s : S, reachProb M π_min.toScheduler s = minReachProb M s) ∧
      Tendsto (fun n ↦ ((bellmanOp M .min)^[n]) 0) atTop
        (nhds fun s : M.NonSink ↦ minReachProb M s.1) := by
  obtain ⟨x, hxcube, htend, hfp⟩ := exists_tendsto_iterate_bellmanOp_zero M .min
  choose π_min_fn hπ_min using fun s : M.NonSink ↦ exists_actionVal_eq_bellmanOp M .min x s
  let π_min : PositionalScheduler M := π_min_fn
  let T : (M.NonSink → ℝ) → (M.NonSink → ℝ) := fun v u ↦ actionVal M u (π_min u) v
  have hTx : T x = x := funext fun s ↦ (hπ_min s).trans (congrFun hfp s)
  have hT_le : ∀ n : ℕ, (T^[n]) 0 ≤ x := by
    intro n
    induction n with
    | zero => exact fun s ↦ ((mem_unitCube_iff _).mp hxcube s).1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc
        T ((T^[n]) 0) ≤ T x := fun s ↦ actionVal_mono M s (π_min s) ih
        _ = x := hTx
  have hreach_le : ∀ s : M.NonSink, reachProb M π_min.toScheduler s.1 ≤ x s := by
    intro s
    exact le_of_tendsto (tendsto_reachProbLe M π_min.toScheduler s.1)
      (Eventually.of_forall fun n ↦ by
        rw [reachProbLe_positional_eq_iterate]
        exact hT_le n s)
  have hx_le_sched : ∀ (σ : Scheduler M) (s : M.NonSink), x s ≤ reachProb M σ s.1 := by
    intro σ s
    exact le_of_tendsto_of_tendsto ((continuous_apply s).tendsto _ |>.comp htend)
      (tendsto_reachProbLe M σ s.1)
      (Eventually.of_forall fun n ↦ iterate_min_le_reachProbLe M σ n s)
  have hinst : Nonempty (Scheduler M) := ⟨π_min.toScheduler⟩
  have hnonSink_eq : ∀ s : M.NonSink,
      reachProb M π_min.toScheduler s.1 = minReachProb M s.1 ∧ minReachProb M s.1 = x s := by
    intro s
    have hbdd : BddBelow (Set.range fun σ : Scheduler M ↦ reachProb M σ s.1) :=
      ⟨0, by rintro _ ⟨σ, rfl⟩; exact reachProb_nonneg M σ s.1⟩
    have hinf_le : minReachProb M s.1 ≤ reachProb M π_min.toScheduler s.1 := by
      rw [minReachProb_def]
      exact ciInf_le hbdd π_min.toScheduler
    have hx_le_inf : x s ≤ minReachProb M s.1 := by
      rw [minReachProb_def]
      exact le_ciInf fun σ ↦ hx_le_sched σ s
    have heq1 : minReachProb M s.1 = x s := le_antisymm (hinf_le.trans (hreach_le s)) hx_le_inf
    have heq2 : reachProb M π_min.toScheduler s.1 = x s :=
      le_antisymm (hreach_le s) (hx_le_inf.trans hinf_le)
    exact ⟨heq2.trans heq1.symm, heq1⟩
  refine ⟨π_min, fun s ↦ ?_, ?_⟩
  · by_cases hst : s = M.target
    · subst hst
      have hbdd : BddBelow (Set.range fun σ : Scheduler M ↦ reachProb M σ M.target) :=
        ⟨0, by rintro _ ⟨σ, rfl⟩; exact reachProb_nonneg M σ M.target⟩
      have hinf : minReachProb M M.target = 1 := by
        rw [minReachProb_def]
        exact le_antisymm (by rw [← reachProb_target M π_min.toScheduler]; exact ciInf_le hbdd _)
          (le_ciInf fun σ ↦ (reachProb_target M σ).ge)
      exact (reachProb_target M _).trans hinf.symm
    · by_cases hsf : s = M.fail
      · subst hsf
        have hbdd : BddBelow (Set.range fun σ : Scheduler M ↦ reachProb M σ M.fail) :=
          ⟨0, by rintro _ ⟨σ, rfl⟩; exact reachProb_nonneg M σ M.fail⟩
        have hinf : minReachProb M M.fail = 0 := by
          rw [minReachProb_def]
          exact le_antisymm (by rw [← reachProb_fail M π_min.toScheduler]; exact ciInf_le hbdd _)
            (le_ciInf fun σ ↦ reachProb_nonneg M σ M.fail)
        exact (reachProb_fail M _).trans hinf.symm
      · exact (hnonSink_eq ⟨s, hst, hsf⟩).1
  · have hx_eq : (fun s : M.NonSink ↦ minReachProb M s.1) = x :=
      funext fun s ↦ (hnonSink_eq s).2
    rwa [hx_eq]

private lemma exists_discounted_positional_max (M : ReachMDP S Act) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ π : PositionalScheduler M, ∀ (n : ℕ) (s : M.NonSink),
      γ ^ n * (((bellmanOp M .max)^[n]) 0 s) ≤ reachProb M π.toScheduler s.1 := by
  let K : NNReal := ⟨γ, hγ0.le⟩
  have hK : K < 1 := hγ1
  let D : (M.NonSink → ℝ) → (M.NonSink → ℝ) := fun v s ↦ γ * maxBellmanOp M v s
  have hD_contr : ContractingWith K D := by
    refine ⟨hK, fun u v ↦ ?_⟩
    rw [edist_dist, edist_dist]
    have hdist : dist (D u) (D v) ≤ (K : ℝ) * dist u v := by
      rw [← linfDist_eq_dist, ← linfDist_eq_dist]
      refine linfDist_le_of_forall (mul_nonneg hγ0.le (linfDist_nonneg u v)) fun s ↦ ?_
      have hmul : |D u s - D v s| = γ * |maxBellmanOp M u s - maxBellmanOp M v s| := by
        dsimp only [D]
        rw [← mul_sub, abs_mul, abs_of_pos hγ0]
      rw [hmul, ← bellmanOp_max M u, ← bellmanOp_max M v]
      exact mul_le_mul_of_nonneg_left
        ((abs_sub_le_linfDist (bellmanOp M .max u) (bellmanOp M .max v) s).trans
          (linfDist_bellmanOp_le M .max u v)) hγ0.le
    exact (ENNReal.ofReal_le_ofReal hdist).trans_eq
      ((ENNReal.ofReal_mul (NNReal.coe_nonneg K)).trans (by simp [ENNReal.ofReal_coe_nnreal]))
  let v := hD_contr.fixedPoint D
  have hv_fp : D v = v := hD_contr.fixedPoint_isFixedPt
  have hD_maps : Set.MapsTo D (unitCube M.NonSink) (unitCube M.NonSink) := by
    intro u hu
    rw [mem_unitCube_iff]
    intro s
    have hmem := (mem_unitCube_iff _).mp (bellmanOp_mapsTo_unitCube M .max hu) s
    rw [bellmanOp_max] at hmem
    dsimp only [D]
    exact ⟨mul_nonneg hγ0.le hmem.1,
      (mul_le_mul_of_nonneg_left hmem.2 hγ0.le).trans (by simpa only [mul_one] using hγ1.le)⟩
  have hv_cube : v ∈ unitCube M.NonSink := by
    rw [mem_unitCube_iff]
    intro s
    have h0 : (0 : M.NonSink → ℝ) ∈ unitCube M.NonSink := by
      rw [mem_unitCube_iff]; intro _; exact ⟨le_rfl, zero_le_one⟩
    have ht : Tendsto (fun k ↦ (D^[k]) 0 s) atTop (nhds (v s)) :=
      (continuous_apply s).tendsto v |>.comp (hD_contr.tendsto_iterate_fixedPoint 0)
    exact isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall fun k ↦
      (mem_unitCube_iff _).mp (hD_maps.iterate k h0) s)
  have hlow : ∀ (n : ℕ) (s : M.NonSink),
      γ ^ n * (((bellmanOp M .max)^[n]) 0 s) ≤ v s := by
    intro n
    induction n with
    | zero =>
      intro s
      simpa using ((mem_unitCube_iff _).mp hv_cube s).1
    | succ n ih =>
      intro s
      rw [Function.iterate_succ_apply', bellmanOp_max, maxBellmanOp_apply]
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun a : Act s.1 ↦ actionVal M s a (((bellmanOp M .max)^[n]) 0))
      rw [ha]
      have h1 : γ ^ (n + 1) * actionVal M s a (((bellmanOp M .max)^[n]) 0) =
          γ * (∑ s' : M.NonSink,
              (M.prob s.1 a s'.1 : ℝ) * (γ ^ n * ((bellmanOp M .max)^[n]) 0 s') +
            γ ^ n * (M.prob s.1 a M.target : ℝ)) := by
        simp only [actionVal_def, pow_succ', mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun s' _ ↦ ?_
          ring
        · ring
      have h2 : ∑ s' : M.NonSink,
            (M.prob s.1 a s'.1 : ℝ) * (γ ^ n * ((bellmanOp M .max)^[n]) 0 s') +
          γ ^ n * (M.prob s.1 a M.target : ℝ) ≤ actionVal M s a v := by
        rw [actionVal_def]
        refine add_le_add (Finset.sum_le_sum fun s' _ ↦ ?_) ?_
        · exact mul_le_mul_of_nonneg_left (ih s') (Rat.cast_nonneg.mpr (M.prob_nonneg _ _ _))
        · have hpow : γ ^ n ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hpow (Rat.cast_nonneg.mpr (M.prob_nonneg _ _ _))
      have hle_max : actionVal M s a v ≤ maxBellmanOp M v s := by
        rw [maxBellmanOp_apply]
        exact Finset.le_sup' (fun b ↦ actionVal M s b v) (Finset.mem_univ a)
      calc
        γ ^ (n + 1) * actionVal M s a (((bellmanOp M .max)^[n]) 0)
          ≤ γ * actionVal M s a v := h1 ▸ mul_le_mul_of_nonneg_left h2 hγ0.le
        _ ≤ γ * maxBellmanOp M v s := mul_le_mul_of_nonneg_left hle_max hγ0.le
        _ = v s := congrFun hv_fp s
  choose π_fn hπ using fun s : M.NonSink ↦ exists_actionVal_eq_bellmanOp M .max v s
  let π : PositionalScheduler M := π_fn
  let T : (M.NonSink → ℝ) → (M.NonSink → ℝ) := fun w s ↦ actionVal M s (π s) w
  let Tγ : (M.NonSink → ℝ) → (M.NonSink → ℝ) := fun w s ↦ γ * T w s
  have hTγ_contr : ContractingWith K Tγ := by
    refine ⟨hK, fun u w ↦ ?_⟩
    rw [edist_dist, edist_dist]
    have hdist : dist (Tγ u) (Tγ w) ≤ (K : ℝ) * dist u w := by
      rw [← linfDist_eq_dist, ← linfDist_eq_dist]
      refine linfDist_le_of_forall (mul_nonneg hγ0.le (linfDist_nonneg u w)) fun s ↦ ?_
      have hmul : |Tγ u s - Tγ w s| = γ * |T u s - T w s| := by
        dsimp only [Tγ]
        rw [← mul_sub, abs_mul, abs_of_pos hγ0]
      rw [hmul]
      exact mul_le_mul_of_nonneg_left (abs_actionVal_sub_le M s (π s) u w) hγ0.le
    exact (ENNReal.ofReal_le_ofReal hdist).trans_eq
      ((ENNReal.ofReal_mul (NNReal.coe_nonneg K)).trans (by simp [ENNReal.ofReal_coe_nnreal]))
  have hTγ_fp : Tγ v = v := funext fun s ↦ by
    dsimp only [Tγ, T]
    rw [hπ s, bellmanOp_max]
    exact congrFun hv_fp s
  have hv_eq_fp : hTγ_contr.fixedPoint Tγ = v := (hTγ_contr.fixedPoint_unique hTγ_fp).symm
  have htend_Tγ : Tendsto (fun k ↦ (Tγ^[k]) 0) atTop (nhds v) := by
    rw [← hv_eq_fp]
    exact hTγ_contr.tendsto_iterate_fixedPoint 0
  have hTγ_le_T : ∀ k : ℕ, 0 ≤ (T^[k]) 0 ∧ (Tγ^[k]) 0 ≤ (T^[k]) 0 := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hT_nonneg : 0 ≤ T ((T^[k]) 0) := fun s ↦ by
        dsimp only [T]
        rw [actionVal_def]
        refine add_nonneg (Finset.sum_nonneg fun s' _ ↦
          mul_nonneg (Rat.cast_nonneg.mpr (M.prob_nonneg _ _ _)) (ih.1 s'))
          (Rat.cast_nonneg.mpr (M.prob_nonneg _ _ _))
      refine ⟨hT_nonneg, fun s ↦ ?_⟩
      dsimp only [Tγ]
      have hmono : T ((Tγ^[k]) 0) s ≤ T ((T^[k]) 0) s := actionVal_mono M s (π s) ih.2
      calc
        γ * T ((Tγ^[k]) 0) s ≤ γ * T ((T^[k]) 0) s := mul_le_mul_of_nonneg_left hmono hγ0.le
        _ ≤ 1 * T ((T^[k]) 0) s := mul_le_mul_of_nonneg_right hγ1.le (hT_nonneg s)
        _ = T ((T^[k]) 0) s := one_mul _
  refine ⟨π, fun n s ↦ (hlow n s).trans ?_⟩
  exact le_of_tendsto ((continuous_apply s).tendsto v |>.comp htend_Tγ)
    (Eventually.of_forall fun k ↦ by
      have h1 := (hTγ_le_T k).2 s
      rw [← reachProbLe_positional_eq_iterate M π k s] at h1
      exact h1.trans (reachProbLe_le_reachProb M π.toScheduler s.1 k))

private lemma exists_optimal_positional_max (M : ReachMDP S Act) :
    ∃ (π_max : PositionalScheduler M),
      (∀ s : S, reachProb M π_max.toScheduler s = maxReachProb M s) ∧
      Tendsto (fun n ↦ ((bellmanOp M .max)^[n]) 0) atTop
        (nhds fun s : M.NonSink ↦ maxReachProb M s.1) := by
  obtain ⟨x, _, htend, _⟩ := exists_tendsto_iterate_bellmanOp_zero M .max
  let γ : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hγ0 : ∀ m : ℕ, 0 < γ m := fun m ↦ by
    dsimp only [γ]
    have hm : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have : 1 / ((m : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hγ1 : ∀ m : ℕ, γ m < 1 := fun m ↦ by
    dsimp only [γ]
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith [one_div_pos.mpr hm]
  choose π_seq hπ_seq using fun m : ℕ ↦
    exists_discounted_positional_max M (hγ0 m) (hγ1 m)
  obtain ⟨π_max, hinf⟩ := Finite.exists_infinite_fiber π_seq
  have hfreq : ∃ᶠ m in atTop, π_seq m = π_max := by
    rw [Filter.frequently_atTop]
    intro K
    obtain ⟨m, hm_mem, hm_ge⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt K
    exact ⟨m, hm_ge.le, hm_mem⟩
  have hγ_tend : Tendsto γ atTop (nhds 1) := by
    have hdiv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [γ] using tendsto_const_nhds.sub hdiv
  have hiter_le : ∀ (n : ℕ) (s : M.NonSink),
      ((bellmanOp M .max)^[n]) 0 s ≤ reachProb M π_max.toScheduler s.1 := by
    intro n s
    have hlim : Tendsto (fun m ↦ γ m ^ n * (((bellmanOp M .max)^[n]) 0 s)) atTop
        (nhds (((bellmanOp M .max)^[n]) 0 s)) := by
      simpa using (hγ_tend.pow n).mul_const (((bellmanOp M .max)^[n]) 0 s)
    have hfreq_le : ∃ᶠ m in atTop,
        γ m ^ n * (((bellmanOp M .max)^[n]) 0 s) ≤ reachProb M π_max.toScheduler s.1 :=
      hfreq.mono fun m hm ↦ hm ▸ hπ_seq m n s
    by_contra hlt
    push Not at hlt
    obtain ⟨m, hm1, hm2⟩ := (hfreq_le.and_eventually (hlim (Ioi_mem_nhds hlt))).exists
    rw [Set.mem_Ioi] at hm2
    linarith
  have hx_le : ∀ s : M.NonSink, x s ≤ reachProb M π_max.toScheduler s.1 := fun s ↦
    le_of_tendsto ((continuous_apply s).tendsto _ |>.comp htend) (Eventually.of_forall fun n ↦
      hiter_le n s)
  have hsched_le_x : ∀ (σ : Scheduler M) (s : M.NonSink), reachProb M σ s.1 ≤ x s := fun σ s ↦
    le_of_tendsto_of_tendsto (tendsto_reachProbLe M σ s.1)
      ((continuous_apply s).tendsto _ |>.comp htend)
      (Eventually.of_forall fun n ↦ reachProbLe_le_iterate_max M σ n s)
  have hnonSink_eq : ∀ s : M.NonSink,
      reachProb M π_max.toScheduler s.1 = maxReachProb M s.1 ∧ maxReachProb M s.1 = x s := by
    intro s
    have hbdd : BddAbove (Set.range fun σ : Scheduler M ↦ reachProb M σ s.1) :=
      ⟨1, by rintro _ ⟨σ, rfl⟩; exact reachProb_le_one M σ s.1⟩
    have hle_sup : reachProb M π_max.toScheduler s.1 ≤ maxReachProb M s.1 := by
      rw [maxReachProb_def]
      exact le_ciSup hbdd π_max.toScheduler
    have hsup_le : maxReachProb M s.1 ≤ x s := by
      have : Nonempty (Scheduler M) := ⟨π_max.toScheduler⟩
      rw [maxReachProb_def]
      exact ciSup_le fun σ ↦ hsched_le_x σ s
    have heq1 : maxReachProb M s.1 = x s := le_antisymm hsup_le ((hx_le s).trans hle_sup)
    have heq2 : reachProb M π_max.toScheduler s.1 = x s :=
      le_antisymm (hle_sup.trans hsup_le) (hx_le s)
    exact ⟨heq2.trans heq1.symm, heq1⟩
  refine ⟨π_max, fun s ↦ ?_, ?_⟩
  · by_cases hst : s = M.target
    · subst hst
      have hbdd : BddAbove (Set.range fun σ : Scheduler M ↦ reachProb M σ M.target) :=
        ⟨1, by rintro _ ⟨σ, rfl⟩; exact reachProb_le_one M σ M.target⟩
      have : Nonempty (Scheduler M) := ⟨π_max.toScheduler⟩
      have hsup : maxReachProb M M.target = 1 := by
        rw [maxReachProb_def]
        exact le_antisymm (ciSup_le fun σ ↦ (reachProb_target M σ).le)
          (by rw [← reachProb_target M π_max.toScheduler]; exact le_ciSup hbdd _)
      exact (reachProb_target M _).trans hsup.symm
    · by_cases hsf : s = M.fail
      · subst hsf
        have hbdd : BddAbove (Set.range fun σ : Scheduler M ↦ reachProb M σ M.fail) :=
          ⟨1, by rintro _ ⟨σ, rfl⟩; exact reachProb_le_one M σ M.fail⟩
        have : Nonempty (Scheduler M) := ⟨π_max.toScheduler⟩
        have hsup : maxReachProb M M.fail = 0 := by
          rw [maxReachProb_def]
          exact le_antisymm (ciSup_le fun σ ↦ (reachProb_fail M σ).le)
            (by rw [← reachProb_fail M π_max.toScheduler]; exact le_ciSup hbdd _)
        exact (reachProb_fail M _).trans hsup.symm
      · exact (hnonSink_eq ⟨s, hst, hsf⟩).1
  · have hx_eq : (fun s : M.NonSink ↦ maxReachProb M s.1) = x :=
      funext fun s ↦ (hnonSink_eq s).2
    rwa [hx_eq]

/-- `Proposition` (`main.tex:158-160`): for an arbitrary finite MDP `M`, value iteration
`((bellmanOp M .max)^[n]) 0` converges to the maximum reachability probability vector
`fun s ↦ maxReachProb M s.1` on non-sink states (and is monotone by
`monotone_iterate_bellmanOp_zero`). -/
theorem tendsto_iterate_bellmanOp_zero_maxReachProb (M : ReachMDP S Act) :
    Tendsto (fun n ↦ ((bellmanOp M .max)^[n]) 0) atTop
      (nhds fun s : M.NonSink ↦ maxReachProb M s.1) :=
  (exists_optimal_positional_max M).choose_spec.2

/-- `Proposition` (`main.tex:158-160`): for an arbitrary finite MDP `M`, value iteration
`((bellmanOp M .min)^[n]) 0` converges to the minimum reachability probability vector
`fun s ↦ minReachProb M s.1` on non-sink states (and is monotone by
`monotone_iterate_bellmanOp_zero`). -/
theorem tendsto_iterate_bellmanOp_zero_minReachProb (M : ReachMDP S Act) :
    Tendsto (fun n ↦ ((bellmanOp M .min)^[n]) 0) atTop
      (nhds fun s : M.NonSink ↦ minReachProb M s.1) :=
  (exists_optimal_positional_min M).choose_spec.2

/-- `Proposition \ref{vi-positional}` (`main.tex:102-107`): for an arbitrary finite MDP `M`,
there exist positional schedulers `π_max` and `π_min` achieving `maxReachProb M s` and
`minReachProb M s` at every state `s : S`. -/
theorem exists_optimal_positional_schedulers (M : ReachMDP S Act) :
    ∃ (π_max π_min : PositionalScheduler M),
      (∀ s : S, reachProb M (PositionalScheduler.toScheduler π_max) s = maxReachProb M s) ∧
      (∀ s : S, reachProb M (PositionalScheduler.toScheduler π_min) s = minReachProb M s) := by
  obtain ⟨π_max, hmax, _⟩ := exists_optimal_positional_max M
  obtain ⟨π_min, hmin, _⟩ := exists_optimal_positional_min M
  exact ⟨π_max, π_min, hmax, hmin⟩

/-- For any MDP without end components and any non-sink state `s`, the maximum reachability
probability `maxReachProb M s.1` agrees with `uniqueFixedPoint M .max s`. -/
theorem maxReachProb_eq_uniqueFixedPoint (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (s : M.NonSink) :
    maxReachProb M s.1 = uniqueFixedPoint M .max s := by
  have ht1 := (continuous_apply s).tendsto _ |>.comp (tendsto_iterate_bellmanOp_zero_maxReachProb M)
  have ht2 := (continuous_apply s).tendsto _ |>.comp (tendsto_iterate_bellmanOp_zero M hnec .max)
  exact tendsto_nhds_unique ht1 ht2

/-- For any MDP without end components and any non-sink state `s`, the minimum reachability
probability `minReachProb M s.1` agrees with `uniqueFixedPoint M .min s`. -/
theorem minReachProb_eq_uniqueFixedPoint (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (s : M.NonSink) :
    minReachProb M s.1 = uniqueFixedPoint M .min s := by
  have ht1 := (continuous_apply s).tendsto _ |>.comp (tendsto_iterate_bellmanOp_zero_minReachProb M)
  have ht2 := (continuous_apply s).tendsto _ |>.comp (tendsto_iterate_bellmanOp_zero M hnec .min)
  exact tendsto_nhds_unique ht1 ht2

/-- Combined characterization for MDPs without end components: optimal positional schedulers
exist whose reachability probabilities match `maxReachProb`, `minReachProb`, and the unique
fixed points `uniqueFixedPoint M .max` and `uniqueFixedPoint M .min` on non-sink states (with
value `1` at `M.target` and `0` at `M.fail`). -/
theorem exists_optimal_positional_schedulers_eq_fixedPoint (M : ReachMDP S Act)
    (hnec : HasNoEndComponents M) :
    ∃ (π_max π_min : PositionalScheduler M),
      (∀ s : M.NonSink,
        reachProb M (PositionalScheduler.toScheduler π_max) s.1 = maxReachProb M s.1 ∧
          maxReachProb M s.1 = uniqueFixedPoint M .max s) ∧
      (∀ s : M.NonSink,
        reachProb M (PositionalScheduler.toScheduler π_min) s.1 = minReachProb M s.1 ∧
          minReachProb M s.1 = uniqueFixedPoint M .min s) ∧
      (reachProb M (PositionalScheduler.toScheduler π_max) M.target = 1 ∧
        maxReachProb M M.target = 1 ∧
        reachProb M (PositionalScheduler.toScheduler π_min) M.target = 1 ∧
        minReachProb M M.target = 1) ∧
      (reachProb M (PositionalScheduler.toScheduler π_max) M.fail = 0 ∧
        maxReachProb M M.fail = 0 ∧
        reachProb M (PositionalScheduler.toScheduler π_min) M.fail = 0 ∧
        minReachProb M M.fail = 0) := by
  obtain ⟨π_max, π_min, hmax, hmin⟩ := exists_optimal_positional_schedulers M
  refine ⟨π_max, π_min,
    fun s ↦ ⟨hmax s.1, maxReachProb_eq_uniqueFixedPoint M hnec s⟩,
    fun s ↦ ⟨hmin s.1, minReachProb_eq_uniqueFixedPoint M hnec s⟩,
    ?_, ?_⟩
  · have ht1 := reachProb_target M (PositionalScheduler.toScheduler π_max)
    have ht2 := reachProb_target M (PositionalScheduler.toScheduler π_min)
    refine ⟨ht1, (hmax M.target).symm.trans ht1, ht2, (hmin M.target).symm.trans ht2⟩
  · have hf1 := reachProb_fail M (PositionalScheduler.toScheduler π_max)
    have hf2 := reachProb_fail M (PositionalScheduler.toScheduler π_min)
    refine ⟨hf1, (hmax M.fail).symm.trans hf1, hf2, (hmin M.fail).symm.trans hf2⟩

end PositionalOpt

end Papers.arxiv_2502_19923
