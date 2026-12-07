module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koppány István Encz, Monaldo Mastrolilli,
   Eleonora Vercesi, "Branch-and-Bound Algorithms as Polynomial-time Approximation Schemes",
   arXiv:2504.15885 (v3), https://arxiv.org/abs/2504.15885. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Papers.arxiv_2504_15885.SchedulingPolytope
public import Papers.arxiv_2504_15885.UnrelatedSchedulingLP
public import Papers.arxiv_2504_15885.UniformLongestFrac
public import Papers.arxiv_2504_15885.UniformVertexChar

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniform Scheduling Rescaling, Profiles, Similarity Bounds, and Knapsack Pivots

Formalization in Lean with standard axioms of rescaling normalization (`const_norm`), continuous
subproblem LP infima (`unprunedRealLB`, `partialRealLB`), longest-job pivot lifting
(`exists_extremePoint_subproblem_longest_frac`), the $\varepsilon$-similar profile packing bound
(`card_pairwise_not_simProfile_le`), the repaired similarity lower-bound lemma (`similar_lb`) with
an explicit upper-bound counterexample (`similar_lb_ub_counterexample`), and single-knapsack pivot
monotonicity (`singleKnapCrit?`, `singleKnapCrit?_def`, `singleKnapPivot_mono`,
`singleKnapPivot_mono_witness`) from `arXiv:2504.15885v3`, Section 4.

## Formalization Notes

In `js_fptas_proof.tex` (`arXiv:2504.15885v3`, Lemma 8 /
`\label{similar_lb}`), $|UB(u) - UB(v)| \le i \varepsilon / n$ fails even when $\Pi(u) = \Pi(v)$:
on identical machines ($n = 5, m = 2, \bm{p} = (4,4,3,2,2), T'_0 = 8, i = 2$), one vertex at
$T' = 1$ admits matchings rounding to $UB_1 = 9/8$ and $UB_2 = 1$
(`similar_lb_ub_counterexample`). Theorem 3 uses only the `LB` inequality.
-/

public section

namespace Papers.arxiv_2504_15885

open Finset

/-! ### Rescaled Uniform Instances and Constant Optimal Makespan Bounds -/

private lemma natCast_div_of_dvd {a b : ℕ} (hb : 0 < b) (h : b ∣ a) :
    ((a / b : ℕ) : ℝ) = (a : ℝ) / (b : ℝ) := by
  obtain ⟨k, rfl⟩ := h; rw [Nat.mul_div_cancel_left _ hb]; push_cast
  have : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'; field_simp

/-- Natural-number uniform processing time matrix `p j / s i`. -/
def uniformNatProc {n m : ℕ} (p : Fin n → ℕ) (s : Fin m → ℕ) : Fin n → Fin m → ℕ :=
  fun j i => p j / s i
/-- Definitional unfolding of `uniformNatProc`. -/
theorem uniformNatProc_def {n m : ℕ} (p : Fin n → ℕ) (s : Fin m → ℕ) :
    uniformNatProc p s = fun j i => p j / s i := by rfl
/-- Coordinate evaluation of `uniformNatProc`. -/
@[simp, grind =] theorem uniformNatProc_apply {n m : ℕ} (p : Fin n → ℕ) (s : Fin m → ℕ)
    (j : Fin n) (i : Fin m) : uniformNatProc p s j i = p j / s i := by rfl

/-- Compatibility between `uniformMatrix` on real casts and `castProc (uniformNatProc p s)`. -/
theorem uniformMatrix_nat_eq_castProc {n m : ℕ} (p : Fin n → ℕ) (s : Fin m → ℕ)
    (hs : ∀ i, 0 < s i) (hdiv : ∀ j i, s i ∣ p j) :
    uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ)) = castProc (uniformNatProc p s) := by
  ext j i; rw [uniformMatrix_apply]
  change (p j : ℝ) / (s i : ℝ) = ((uniformNatProc p s j i : ℕ) : ℝ)
  rw [uniformNatProc_apply]; exact (natCast_div_of_dvd (hs i) (hdiv j i)).symm

/-- Processing time matrix rescaled by a reference threshold `T₀ : ℕ`. -/
noncomputable def rescaledProc {n m : ℕ} (P : Fin n → Fin m → ℕ) (T₀ : ℕ) : Fin n → Fin m → ℝ :=
  fun j i => (P j i : ℝ) / (T₀ : ℝ)
/-- Definitional unfolding of `rescaledProc`. -/
theorem rescaledProc_def {n m : ℕ} (P : Fin n → Fin m → ℕ) (T₀ : ℕ) :
    rescaledProc P T₀ = fun j i => (P j i : ℝ) / (T₀ : ℝ) := by rfl
/-- Coordinate evaluation of `rescaledProc`. -/
@[simp, grind =] theorem rescaledProc_apply {n m : ℕ} (P : Fin n → Fin m → ℕ) (T₀ : ℕ)
    (j : Fin n) (i : Fin m) : rescaledProc P T₀ j i = (P j i : ℝ) / (T₀ : ℝ) := by rfl
/-- Rescaled processing times are entrywise nonnegative. -/
theorem rescaledProc_nonneg {n m : ℕ} (P : Fin n → Fin m → ℕ) (T₀ : ℕ) (j : Fin n) (i : Fin m) :
    0 ≤ rescaledProc P T₀ j i := by rw [rescaledProc_apply]; positivity

/-- Job processing requirements rescaled by a reference threshold `T₀ : ℕ`. -/
noncomputable def rescaledReq {n : ℕ} (p : Fin n → ℕ) (T₀ : ℕ) : Fin n → ℝ :=
  fun j => (p j : ℝ) / (T₀ : ℝ)
/-- Definitional unfolding of `rescaledReq`. -/
theorem rescaledReq_def {n : ℕ} (p : Fin n → ℕ) (T₀ : ℕ) :
    rescaledReq p T₀ = fun j => (p j : ℝ) / (T₀ : ℝ) := by rfl
/-- Coordinate evaluation of `rescaledReq`. -/
@[simp, grind =] theorem rescaledReq_apply {n : ℕ} (p : Fin n → ℕ) (T₀ : ℕ) (j : Fin n) :
    rescaledReq p T₀ j = (p j : ℝ) / (T₀ : ℝ) := by rfl
/-- Rescaled job requirements are positive when `0 < p j` and `0 < T₀`. -/
theorem rescaledReq_pos {n : ℕ} {p : Fin n → ℕ} (hp : ∀ j, 0 < p j) {T₀ : ℕ} (hT : 0 < T₀)
    (j : Fin n) : 0 < rescaledReq p T₀ j := by
  rw [rescaledReq_apply]; exact div_pos (Nat.cast_pos.mpr (hp j)) (Nat.cast_pos.mpr hT)

/-- Rescaled uniform matrix compatibility. -/
theorem uniformMatrix_rescaledReq_eq_rescaledProc {n m : ℕ} (p : Fin n → ℕ) (s : Fin m → ℕ)
    (hs : ∀ i, 0 < s i) (hdiv : ∀ j i, s i ∣ p j) (T₀ : ℕ) :
    uniformMatrix (rescaledReq p T₀) (fun i => (s i : ℝ)) =
      rescaledProc (uniformNatProc p s) T₀ := by
  ext j i; rw [uniformMatrix_apply, rescaledReq_apply, rescaledProc_apply, uniformNatProc_apply,
    div_right_comm, ← natCast_div_of_dvd (hs i) (hdiv j i)]

/-- Scaling processing times and overheads by `c : ℝ` scales `machineLoad` by `1 / c`. -/
theorem machineLoad_div {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) (c : ℝ)
    (σ : Schedule n m) (i : Fin m) :
    machineLoad (fun j i' => P j i' / c) (fun i' => t i' / c) σ i =
      machineLoad P t σ i / c := by
  rw [machineLoad_def, machineLoad_def]; simp only [div_eq_mul_inv, add_mul, Finset.sum_mul]
  exact congr_arg (t i * c⁻¹ + ·) (Finset.sum_congr rfl fun j _ => by split_ifs <;> simp)

/-- Scaling processing times and overheads by `c > 0` scales `makespan` by `1 / c`. -/
theorem makespan_div_pos {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) {c : ℝ} (hc : 0 < c)
    (σ : Schedule n m) :
    makespan (fun j i => P j i / c) (fun i => t i / c) σ = makespan P t σ / c := by
  rw [makespan_def, makespan_def]; split_ifs with hm
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    rw [Finset.apply_sup'_eq_sup'_comp hne (· / c) (fun _ _ => Monotone.map_max
      fun _ _ h => div_le_div_of_nonneg_right h hc.le) (f := machineLoad P t σ)]
    exact Finset.sup'_congr hne rfl fun i _ => machineLoad_div P t c σ i
  · simp

/-- Scaling processing times and overheads by `c > 0` scales `optMakespan` by `1 / c`. -/
theorem optMakespan_div_pos {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) {c : ℝ}
    (hc : 0 < c) :
    optMakespan (fun j i => P j i / c) (fun i => t i / c) = optMakespan P t / c := by
  rw [optMakespan_def, optMakespan_def]; split_ifs with hm
  · have hne : (Finset.univ : Finset (Schedule n m)).Nonempty :=
      ⟨fun _ => ⟨0, hm⟩, Finset.mem_univ _⟩
    rw [Finset.apply_inf'_eq_inf'_comp hne (· / c) (fun _ _ => Monotone.map_min
      fun _ _ h => div_le_div_of_nonneg_right h hc.le) (f := makespan P t)]
    exact Finset.inf'_congr hne rfl fun σ _ => makespan_div_pos P t hc σ
  · simp

/-- Rescaling by `0 < T₀` scales schedule makespans by `1 / T₀`. -/
theorem makespan_rescaledProc {n m : ℕ} (P : Fin n → Fin m → ℕ) {T₀ : ℕ} (hT : 0 < T₀)
    (σ : Schedule n m) :
    makespan (rescaledProc P T₀) 0 σ = makespan (castProc P) 0 σ / (T₀ : ℝ) := by
  have h := makespan_div_pos (castProc P) 0 (Nat.cast_pos.mpr hT) σ
  rwa [show (fun j i => castProc P j i / (T₀ : ℝ)) = rescaledProc P T₀ from rfl,
    show (fun i : Fin m => (0 : Fin m → ℝ) i / (T₀ : ℝ)) = 0 from funext fun _ => zero_div _] at h

/-- Rescaling by `0 < T₀` scales optimal makespan by `1 / T₀`. -/
theorem optMakespan_rescaledProc {n m : ℕ} (P : Fin n → Fin m → ℕ) {T₀ : ℕ} (hT : 0 < T₀) :
    optMakespan (rescaledProc P T₀) 0 = optMakespan (castProc P) 0 / (T₀ : ℝ) := by
  have h := optMakespan_div_pos (castProc P) 0 (Nat.cast_pos.mpr hT)
  rwa [show (fun j i => castProc P j i / (T₀ : ℝ)) = rescaledProc P T₀ from rfl,
    show (fun i : Fin m => (0 : Fin m → ℝ) i / (T₀ : ℝ)) = 0 from funext fun _ => zero_div _] at h

/-- Rescaling by `0 < T₀` preserves schedule optimality. -/
theorem makespan_rescaledProc_eq_opt_iff {n m : ℕ} (P : Fin n → Fin m → ℕ) {T₀ : ℕ} (hT : 0 < T₀)
    (σ : Schedule n m) : makespan (rescaledProc P T₀) 0 σ = optMakespan (rescaledProc P T₀) 0 ↔
      makespan (castProc P) 0 σ = optMakespan (castProc P) 0 := by
  rw [makespan_rescaledProc P hT σ, optMakespan_rescaledProc P hT]
  exact div_left_inj₀ (Nat.cast_ne_zero.mpr hT.ne')

private lemma subProcTime_empty {n m : ℕ} (P : Fin n → Fin m → ℕ) : subProcTime P ∅ = P := by
  ext j i; rw [subProcTime_def]; simp

private lemma pathOverhead_nil {n m : ℕ} (P : Fin n → Fin m → ℕ) : pathOverhead P [] = 0 := rfl

/-- Root threshold `subproblemLB P ∅ 0` lower-bounds `optMakespan`. -/
theorem subproblemLB_root_le_optMakespan {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) :
    (subproblemLB P ∅ 0 : ℝ) ≤ optMakespan (castProc P) 0 := by
  obtain ⟨σ_opt, hopt⟩ := exists_optSchedule (castProc P) 0; rw [← hopt]
  simpa [subProcTime_empty, pathOverhead_nil] using
    subproblemLB_le_of_consistent P [] (by simp) fun _ hp => by simp at hp

/-- `optMakespan` is at most twice `subproblemLB P ∅ 0`. -/
theorem optMakespan_le_two_mul_subproblemLB_root {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) :
    optMakespan (castProc P) 0 ≤ 2 * (subproblemLB P ∅ 0 : ℝ) := by
  have hne := subproblemLB_nonempty P ∅ 0; rw [subProcTime_empty] at hne
  obtain ⟨x, hx⟩ := exists_extremePoint_of_nonempty hne
  obtain ⟨σ, _, hσ⟩ := exists_lstRounding_of_extremePoint hx
    (fun _ _ => Nat.cast_nonneg _) (fun _ => by simp)
  rw [show castOverhead (0 : Fin m → ℕ) = (0 : Fin m → ℝ) by ext; simp] at hσ
  exact (optMakespan_le (castProc P) 0 σ).trans hσ

/-- Equation `\eqref{const_norm}`: when `0 < subproblemLB P ∅ 0`,
rescaled `optMakespan ∈ [1, 2]`. -/
theorem optMakespan_rescaledProc_bounds {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (hT : 0 < subproblemLB P ∅ 0) :
    1 ≤ optMakespan (rescaledProc P (subproblemLB P ∅ 0)) 0 ∧
      optMakespan (rescaledProc P (subproblemLB P ∅ 0)) 0 ≤ 2 := by
  have hT_pos : (0 : ℝ) < (subproblemLB P ∅ 0 : ℝ) := Nat.cast_pos.mpr hT
  rw [optMakespan_rescaledProc P hT]
  exact ⟨(one_le_div hT_pos).mpr (subproblemLB_root_le_optMakespan P),
    (div_le_iff₀ hT_pos).mpr (optMakespan_le_two_mul_subproblemLB_root P)⟩

/-- When `subproblemLB P ∅ 0 = 0`, the optimal makespan is `0`. -/
theorem optMakespan_eq_zero_of_subproblemLB_root_eq_zero {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (hT : subproblemLB P ∅ 0 = 0) : optMakespan (castProc P) 0 = 0 := by
  have hle := optMakespan_le_two_mul_subproblemLB_root P; rw [hT, Nat.cast_zero, mul_zero] at hle
  exact le_antisymm hle (optMakespan_nonneg (fun _ _ => Nat.cast_nonneg _) (fun _ => by simp))

/-! ### Continuous Subproblem LP Infima (`unprunedRealLB`, `partialRealLB`) and Pivot Lift -/

/-- Real-valued subproblem processing time matrix obtained by zeroing fixed jobs. -/
def subProcMatrix {n m : ℕ} (P : Fin n → Fin m → ℝ) (fixed : Finset (Fin n)) :
    Fin n → Fin m → ℝ := fun j i => if j ∈ fixed then 0 else P j i
/-- Definitional unfolding of `subProcMatrix`. -/
theorem subProcMatrix_def {n m : ℕ} (P : Fin n → Fin m → ℝ) (fixed : Finset (Fin n)) :
    subProcMatrix P fixed = fun j i => if j ∈ fixed then 0 else P j i := by rfl
/-- Coordinate evaluation of `subProcMatrix`. -/
@[simp, grind =] theorem subProcMatrix_apply {n m : ℕ} (P : Fin n → Fin m → ℝ)
    (fixed : Finset (Fin n)) (j : Fin n) (i : Fin m) :
    subProcMatrix P fixed j i = if j ∈ fixed then 0 else P j i := by rfl

/-- `subProcMatrix` on `castProc P` equals `castProc (subProcTime P fixed)`. -/
theorem subProcMatrix_castProc {n m : ℕ} (P : Fin n → Fin m → ℕ) (fixed : Finset (Fin n)) :
    subProcMatrix (castProc P) fixed = castProc (subProcTime P fixed) := by
  ext j i; rw [subProcMatrix_apply]
  change (if j ∈ fixed then (0 : ℝ) else (P j i : ℝ)) = ((subProcTime P fixed j i : ℕ) : ℝ)
  rw [subProcTime_def]; split_ifs <;> simp

/-- `subProcMatrix` preserves entrywise nonnegativity. -/
theorem subProcMatrix_nonneg {n m : ℕ} {P : Fin n → Fin m → ℝ} (hP : ∀ j i, 0 ≤ P j i)
    (fixed : Finset (Fin n)) (j : Fin n) (i : Fin m) : 0 ≤ subProcMatrix P fixed j i := by
  rw [subProcMatrix_apply]; split_ifs <;> [exact le_rfl; exact hP j i]

/-- Real-valued machine overhead vector accumulated along `fixedList`. -/
def pathRealOverhead {n m : ℕ} (P : Fin n → Fin m → ℝ) (fixedList : List (Fin n × Fin m))
    (i : Fin m) : ℝ := (fixedList.map (fun p => if p.2 = i then P p.1 p.2 else 0)).sum
/-- Definitional unfolding of `pathRealOverhead`. -/
theorem pathRealOverhead_def {n m : ℕ} (P : Fin n → Fin m → ℝ)
    (fixedList : List (Fin n × Fin m)) (i : Fin m) : pathRealOverhead P fixedList i =
      (fixedList.map (fun p => if p.2 = i then P p.1 p.2 else 0)).sum := by rfl
/-- Empty-path real overhead is zero. -/
@[simp] theorem pathRealOverhead_nil {n m : ℕ} (P : Fin n → Fin m → ℝ) :
    pathRealOverhead P [] = 0 := by ext i; simp [pathRealOverhead]
/-- Prepending `(j, i₀)` increases machine `i₀`'s overhead by `P j i₀`. -/
@[simp] theorem pathRealOverhead_cons {n m : ℕ} (P : Fin n → Fin m → ℝ) (j : Fin n) (i₀ : Fin m)
    (rest : List (Fin n × Fin m)) (i : Fin m) : pathRealOverhead P ((j, i₀) :: rest) i =
      pathRealOverhead P rest i + if i = i₀ then P j i₀ else 0 := by
  simp only [pathRealOverhead, List.map_cons, List.sum_cons, add_comm]
  congr 1; by_cases h : i = i₀ <;> simp [h, Ne.symm]

/-- `pathRealOverhead` is nonnegative when `P` is nonnegative. -/
theorem pathRealOverhead_nonneg {n m : ℕ} {P : Fin n → Fin m → ℝ} (hP : ∀ j i, 0 ≤ P j i)
    (fixedList : List (Fin n × Fin m)) (i : Fin m) : 0 ≤ pathRealOverhead P fixedList i := by
  rw [pathRealOverhead_def]; refine List.sum_nonneg fun r hr => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr; split_ifs <;> [exact hP p.1 p.2; exact le_rfl]

private lemma pathOverhead_cons {n m : ℕ} (P : Fin n → Fin m → ℕ) (p : Fin n × Fin m)
    (rest : List (Fin n × Fin m)) (i : Fin m) : pathOverhead P (p :: rest) i =
      (if p.2 = i then P p.1 p.2 else 0) + pathOverhead P rest i := rfl

/-- `pathRealOverhead` on `castProc P` equals `castOverhead (pathOverhead P fixedList)`. -/
theorem pathRealOverhead_castProc {n m : ℕ} (P : Fin n → Fin m → ℕ)
    (fixedList : List (Fin n × Fin m)) :
    pathRealOverhead (castProc P) fixedList = castOverhead (pathOverhead P fixedList) := by
  ext i; induction fixedList with
  | nil =>
    rw [pathRealOverhead_nil, pathOverhead_nil]
    change (0 : ℝ) = (((0 : Fin m → ℕ) i : ℕ) : ℝ); simp
  | cons p rest ih =>
    rw [pathRealOverhead_cons, ih]
    change ((pathOverhead P rest i : ℕ) : ℝ) + (if i = p.2 then (P p.1 p.2 : ℝ) else 0) =
      ((pathOverhead P (p :: rest) i : ℕ) : ℝ)
    rw [pathOverhead_cons, Nat.cast_add, add_comm]
    congr 1; by_cases h : i = p.2 <;> simp [h, Ne.symm]

/-- Continuous optimal threshold `sInf { T | (unprunedLPMS P t T).Nonempty }`. -/
noncomputable def unprunedRealLB {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) : ℝ :=
  sInf { T : ℝ | (unprunedLPMS P t T).Nonempty }
/-- Definitional unfolding of `unprunedRealLB`. -/
theorem unprunedRealLB_def {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) :
    unprunedRealLB P t = sInf { T : ℝ | (unprunedLPMS P t T).Nonempty } := by rfl

/-- Continuous optimal threshold `sInf { T | (partialLPMS P t T).Nonempty }`. -/
noncomputable def partialRealLB {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) : ℝ :=
  sInf { T : ℝ | (partialLPMS P t T).Nonempty }
/-- Definitional unfolding of `partialRealLB`. -/
theorem partialRealLB_def {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) :
    partialRealLB P t = sInf { T : ℝ | (partialLPMS P t T).Nonempty } := by rfl

private noncomputable def lpPoly (pruned : Bool) {n m : ℕ} (P : Fin n → Fin m → ℝ)
    (t : Fin m → ℝ) (T : ℝ) : Set (Fin n → Fin m → ℝ) :=
  if pruned then partialLPMS P t T else unprunedLPMS P t T

private noncomputable def lpRealLB (pruned : Bool) {n m : ℕ} (P : Fin n → Fin m → ℝ)
    (t : Fin m → ℝ) : ℝ := sInf { T : ℝ | (lpPoly pruned P t T).Nonempty }

private lemma partialLPMS_nonempty_set {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (t : Fin m → ℝ) : { T : ℝ | (partialLPMS P t T).Nonempty }.Nonempty := by
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩; let σ : Schedule n m := fun _ => i₀
  let BP : ℝ := ∑ p : Fin n × Fin m, |P p.1 p.2|
  let Bt : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩ (fun i => max (t i) 0)
  have hBt : ∀ i, t i ≤ Bt := fun i =>
    (le_max_left _ _).trans (Finset.le_sup' (fun i' => max (t i') 0) (Finset.mem_univ i))
  have hBt0 : 0 ≤ Bt :=
    (le_max_right _ _).trans (Finset.le_sup' (fun i' => max (t i') 0) (Finset.mem_univ i₀))
  refine ⟨Bt + BP, scheduleToLP σ, scheduleToLP_nonneg σ, fun j i hgt => ?_,
    sum_scheduleToLP σ, fun i => ?_⟩
  · have := (le_abs_self (P j i)).trans (Finset.single_le_sum
      (f := fun p : Fin n × Fin m => |P p.1 p.2|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (j, i)))
    linarith
  · have hsum : ∑ j : Fin n, P j i * scheduleToLP σ j i ≤ ∑ j : Fin n, |P j i| :=
      Finset.sum_le_sum fun j _ => by
        rw [scheduleToLP_apply]; split_ifs <;> [simpa using le_abs_self (P j i); simp]
    have hcol : ∑ j : Fin n, |P j i| ≤ BP := by
      change ∑ j : Fin n, |P j i| ≤ ∑ p : Fin n × Fin m, |P p.1 p.2|
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.single_le_sum (f := fun i' : Fin m => ∑ j : Fin n, |P j i'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [hBt i]

private lemma lpPoly_nonempty_set (pruned : Bool) {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (t : Fin m → ℝ) : { T : ℝ | (lpPoly pruned P t T).Nonempty }.Nonempty := by
  obtain ⟨T, x, hx⟩ := partialLPMS_nonempty_set P t
  cases pruned
  · exact ⟨T, x, by simpa [lpPoly] using partialLPMS_subset_unprunedLPMS P t T hx⟩
  · exact ⟨T, x, by simpa [lpPoly] using hx⟩

/-- The set of feasible thresholds for `unprunedLPMS P t` is nonempty when `m ≠ 0`. -/
theorem unprunedLPMS_nonempty_set {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (t : Fin m → ℝ) : { T : ℝ | (unprunedLPMS P t T).Nonempty }.Nonempty :=
  lpPoly_nonempty_set false P t

/-- The set of feasible thresholds for `unprunedLPMS P t` is bounded below when `m ≠ 0`. -/
theorem unprunedLPMS_bddBelow {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) :
    BddBelow { T : ℝ | (unprunedLPMS P t T).Nonempty } := by
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩; refine ⟨t i₀ - ∑ j : Fin n, |P j i₀|, ?_⟩
  rintro T ⟨x, hx⟩; rw [mem_unprunedLPMS] at hx
  have h2 : -(∑ j : Fin n, |P j i₀|) ≤ ∑ j : Fin n, P j i₀ * x j i₀ := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j _ => ?_
    have hx01 : |x j i₀| ≤ 1 := (abs_of_nonneg (hx.1 j i₀)).symm ▸
      (Finset.single_le_sum (fun i' _ => hx.1 j i') (Finset.mem_univ i₀)).trans_eq (hx.2.1 j)
    linarith [neg_abs_le (P j i₀ * x j i₀),
      (abs_mul (P j i₀) (x j i₀)).trans_le (mul_le_of_le_one_right (abs_nonneg _) hx01)]
  linarith [hx.2.2 i₀]

/-- The set of feasible thresholds for `partialLPMS P t` is bounded below when `m ≠ 0`. -/
theorem partialLPMS_bddBelow {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) :
    BddBelow { T : ℝ | (partialLPMS P t T).Nonempty } :=
  (unprunedLPMS_bddBelow P t).mono fun _ h => by
    rcases h with ⟨x, hx⟩; exact ⟨x, partialLPMS_subset_unprunedLPMS P t _ hx⟩

private lemma lpPoly_bddBelow (pruned : Bool) {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (t : Fin m → ℝ) : BddBelow { T : ℝ | (lpPoly pruned P t T).Nonempty } := by
  cases pruned; exacts [unprunedLPMS_bddBelow P t, partialLPMS_bddBelow P t]

/-- Any feasible threshold `T` for `unprunedLPMS P t` upper-bounds `unprunedRealLB P t`. -/
theorem unprunedRealLB_le {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ}
    {T : ℝ} (hne : (unprunedLPMS P t T).Nonempty) : unprunedRealLB P t ≤ T :=
  csInf_le (unprunedLPMS_bddBelow P t) hne

/-- Any feasible threshold `T` for `partialLPMS P t` upper-bounds `partialRealLB P t`. -/
theorem partialRealLB_le {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ}
    {T : ℝ} (hne : (partialLPMS P t T).Nonempty) : partialRealLB P t ≤ T :=
  csInf_le (partialLPMS_bddBelow P t) hne

/-- `unprunedRealLB P t ≤ partialRealLB P t`. -/
theorem unprunedRealLB_le_partialRealLB {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (t : Fin m → ℝ) : unprunedRealLB P t ≤ partialRealLB P t :=
  csInf_le_csInf (unprunedLPMS_bddBelow P t) (partialLPMS_nonempty_set P t)
    fun _ ⟨x, hx⟩ => ⟨x, partialLPMS_subset_unprunedLPMS P t _ hx⟩

private lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_singleton_self a)
    · rw [show (fun x => (insert a s).sup' hs (fun i => f i x)) =
          fun x => max (f a x) (s.sup' hs' (fun i => f i x)) from
        funext fun x => Finset.sup'_insert hs' (fun i => f i x)]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hs' fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma exists_mem_lpPoly_lpRealLB (pruned : Bool) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) :
    (lpPoly pruned P t (lpRealLB pruned P t)).Nonempty := by
  classical
  let T₀ := lpRealLB pruned P t
  let A : Finset ℝ :=
    (Finset.univ : Finset (Fin n × Fin m)).image (fun p => P p.1 p.2) |>.filter (T₀ < ·)
  let δ : ℝ := if hA : A.Nonempty then (A.inf' hA (fun x => x) - T₀) / 2 else 1
  have hδ : 0 < δ := by
    dsimp only [δ]; split_ifs with hA
    · linarith [(Finset.lt_inf'_iff hA).mpr fun a ha => (Finset.mem_filter.mp ha).2]
    · exact zero_lt_one
  have hprune : ∀ {T : ℝ}, T < T₀ + δ → ∀ j i, P j i > T₀ → P j i > T := fun {T} hT j i hgt => by
    by_contra! hle
    have hnot : P j i ∉ A := fun hm => by
      have hA : A.Nonempty := ⟨P j i, hm⟩
      have := Finset.inf'_le (fun x : ℝ => x) hm; rw [show δ = (A.inf' hA (fun x => x) - T₀) / 2
        by simp [δ, hA]] at hT; linarith
    simp only [A, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      not_and, not_lt] at hnot
    exact absurd hgt (not_lt.mpr (hnot ⟨(j, i), rfl⟩))
  obtain ⟨T₁, ⟨x₁, hx₁⟩, hT₁_lt⟩ := Real.lt_sInf_add_pos (lpPoly_nonempty_set pruned P t) hδ
  let D : Set (Fin n → Fin m → ℝ) := { x | (∀ j i, 0 ≤ x j i) ∧
    (∀ j i, pruned = true → P j i > T₀ → x j i = 0) ∧ (∀ j, ∑ i, x j i = 1) }
  have hD_compact : IsCompact D := by
    have hsub : D ⊆ Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 :=
      fun x hx j _ i _ => ⟨hx.1 j i,
        (Finset.single_le_sum (fun i' _ => hx.1 j i') (Finset.mem_univ i)).trans_eq (hx.2.2 j)⟩
    have hc : ∀ j i, Continuous fun x : Fin n → Fin m → ℝ => x j i :=
      fun j i => (continuous_apply i).comp (continuous_apply j)
    have h1 : IsClosed (⋂ j : Fin n, ⋂ i : Fin m, { x : Fin n → Fin m → ℝ | 0 ≤ x j i }) :=
      isClosed_iInter fun j => isClosed_iInter fun i => isClosed_le continuous_const (hc j i)
    have h2 : IsClosed (⋂ j : Fin n, ⋂ i : Fin m,
        { x : Fin n → Fin m → ℝ | pruned = true → P j i > T₀ → x j i = 0 }) :=
      isClosed_iInter fun j => isClosed_iInter fun i => by
        by_cases h : pruned = true ∧ P j i > T₀
        · simp only [h.1, h.2, true_implies]; exact isClosed_eq (hc j i) continuous_const
        · rw [show { x : Fin n → Fin m → ℝ | pruned = true → P j i > T₀ → x j i = 0 } =
            Set.univ from by ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; tauto]
          exact isClosed_univ
    have h3 : IsClosed (⋂ j : Fin n, { x : Fin n → Fin m → ℝ | ∑ i, x j i = 1 }) :=
      isClosed_iInter fun j =>
        isClosed_eq (continuous_finsetSum Finset.univ fun i _ => hc j i) continuous_const
    have heq : D = (⋂ j, ⋂ i, { x : Fin n → Fin m → ℝ | 0 ≤ x j i }) ∩
        (⋂ j, ⋂ i, { x | pruned = true → P j i > T₀ → x j i = 0 }) ∩
        (⋂ j, { x | ∑ i, x j i = 1 }) := by
      ext x; simp only [D, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
    exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
      (heq ▸ (h1.inter h2).inter h3) hsub
  have memD : ∀ {T x}, T < T₀ + δ → x ∈ lpPoly pruned P t T → x ∈ D := fun {T x} hT hx => by
    cases pruned
    · rw [show lpPoly false P t T = unprunedLPMS P t T from rfl, mem_unprunedLPMS] at hx
      exact ⟨hx.1, fun _ _ h => Bool.noConfusion h, hx.2.1⟩
    · rw [show lpPoly true P t T = partialLPMS P t T from rfl, mem_partialLPMS] at hx
      exact ⟨hx.1, fun j i _ hgt => hx.2.1 j i (hprune hT j i hgt), hx.2.2.1⟩
  let f : (Fin n → Fin m → ℝ) → ℝ := fun x =>
    Finset.univ.sup' ⟨⟨0, NeZero.pos m⟩, Finset.mem_univ _⟩ (fun i => fracCompletion P t x i)
  have hf_cont : Continuous f :=
    continuous_finset_sup' ⟨⟨0, NeZero.pos m⟩, Finset.mem_univ _⟩
      (fun i x => fracCompletion P t x i) fun i _ => by
        simp_rw [fracCompletion_def]
        exact Continuous.add continuous_const
          (continuous_finsetSum Finset.univ fun j _ =>
            continuous_const.mul ((continuous_apply i).comp (continuous_apply j)))
  obtain ⟨xStar, hxStar_D, hxStar_min⟩ :=
    hD_compact.exists_isMinOn ⟨x₁, memD hT₁_lt hx₁⟩ hf_cont.continuousOn
  have hfx_le : f xStar ≤ T₀ := by
    by_contra! hgt
    obtain ⟨T₂, ⟨x₂, hx₂⟩, hT₂_lt⟩ :=
      Real.lt_sInf_add_pos (lpPoly_nonempty_set pruned P t) (lt_min hδ (sub_pos.mpr hgt))
    change T₂ < T₀ + min δ (f xStar - T₀) at hT₂_lt
    have hx₂_D := memD (hT₂_lt.trans_le (by linarith [min_le_left δ (f xStar - T₀)])) hx₂
    have hfx₂ : f x₂ ≤ T₂ := Finset.sup'_le _ _ fun i _ => by
      cases pruned
      · exact (mem_unprunedLPMS.mp hx₂).2.2 i
      · exact (mem_partialLPMS.mp hx₂).2.2.2 i
    have hmin : f xStar ≤ f x₂ := hxStar_min hx₂_D
    linarith [min_le_right δ (f xStar - T₀)]
  cases pruned
  · exact ⟨xStar, by rw [show lpPoly false P t (lpRealLB false P t) =
      unprunedLPMS P t (lpRealLB false P t) from rfl, mem_unprunedLPMS]; exact ⟨hxStar_D.1,
      hxStar_D.2.2, fun i => (Finset.le_sup' (fun i' => fracCompletion P t xStar i')
        (Finset.mem_univ i)).trans hfx_le⟩⟩
  · exact ⟨xStar, by rw [show lpPoly true P t (lpRealLB true P t) =
      partialLPMS P t (lpRealLB true P t) from rfl, mem_partialLPMS]; exact ⟨hxStar_D.1,
      fun j i h => hxStar_D.2.1 j i rfl h, hxStar_D.2.2, fun i => (Finset.le_sup'
        (fun i' => fracCompletion P t xStar i') (Finset.mem_univ i)).trans hfx_le⟩⟩

/-- Attainment of `unprunedRealLB`: `unprunedLPMS P t (unprunedRealLB P t)` is nonempty. -/
theorem exists_mem_unprunedLPMS_unprunedRealLB {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (t : Fin m → ℝ) : (unprunedLPMS P t (unprunedRealLB P t)).Nonempty :=
  exists_mem_lpPoly_lpRealLB false P t

/-- Every nonempty `unprunedLPMS` at `unprunedRealLB P t` possesses an extreme point. -/
theorem exists_extremePoint_unprunedLPMS_unprunedRealLB {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) :
    (Set.extremePoints ℝ (unprunedLPMS P t (unprunedRealLB P t))).Nonempty :=
  exists_extremePoint_unprunedLPMS_of_nonempty (exists_mem_unprunedLPMS_unprunedRealLB P t)

/-- Attainment of `partialRealLB`: `partialLPMS P t (partialRealLB P t)` is nonempty. -/
theorem exists_mem_partialLPMS_partialRealLB {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (t : Fin m → ℝ) : (partialLPMS P t (partialRealLB P t)).Nonempty :=
  exists_mem_lpPoly_lpRealLB true P t

/-- Overhead lower bound on `unprunedRealLB` when `P` is nonnegative. -/
theorem le_unprunedRealLB_of_nonneg {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) (t : Fin m → ℝ) (i : Fin m) : t i ≤ unprunedRealLB P t := by
  obtain ⟨x, hx⟩ := exists_mem_unprunedLPMS_unprunedRealLB P t; rw [mem_unprunedLPMS] at hx
  have hsum : 0 ≤ ∑ j : Fin n, P j i * x j i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hP j i) (hx.1 j i)
  linarith [hx.2.2 i]

/-- Nonnegativity of `unprunedRealLB` when `P` and `t` are nonnegative. -/
theorem unprunedRealLB_nonneg {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) : 0 ≤ unprunedRealLB P t :=
  (ht ⟨0, NeZero.pos m⟩).trans (le_unprunedRealLB_of_nonneg hP t ⟨0, NeZero.pos m⟩)

private lemma lpRealLB_div_pos (pruned : Bool) {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (t : Fin m → ℝ) {c : ℝ} (hc : 0 < c) :
    lpRealLB pruned (fun j i => P j i / c) (fun i => t i / c) = lpRealLB pruned P t / c := by
  have hmul : ∀ (x : Fin n → Fin m → ℝ) (i : Fin m),
      t i / c + ∑ j : Fin n, (P j i / c) * x j i = (t i + ∑ j : Fin n, P j i * x j i) / c :=
    fun x i => by
      simp only [div_eq_mul_inv, Finset.sum_mul, add_mul]
      exact congr_arg (t i * c⁻¹ + ·) (Finset.sum_congr rfl fun j _ => by ring)
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx⟩ := exists_mem_lpPoly_lpRealLB pruned P t
    refine csInf_le (lpPoly_bddBelow pruned _ _) ⟨x, ?_⟩
    cases pruned
    · rw [show lpPoly false _ _ _ = unprunedLPMS _ _ _ from rfl, mem_unprunedLPMS] at hx ⊢
      exact ⟨hx.1, hx.2.1, fun i => by rw [hmul]; exact div_le_div_of_nonneg_right (hx.2.2 i) hc.le⟩
    · rw [show lpPoly true _ _ _ = partialLPMS _ _ _ from rfl, mem_partialLPMS] at hx ⊢
      exact ⟨hx.1, fun j i h => hx.2.1 j i ((div_lt_div_iff_of_pos_right hc).mp h), hx.2.2.1,
        fun i => by rw [hmul]; exact div_le_div_of_nonneg_right (hx.2.2.2 i) hc.le⟩
  · obtain ⟨x, hx⟩ := exists_mem_lpPoly_lpRealLB pruned (fun j i => P j i / c) (fun i => t i / c)
    refine (div_le_iff₀ hc).mpr (csInf_le (lpPoly_bddBelow pruned P t) ⟨x, ?_⟩)
    cases pruned
    · rw [show lpPoly false _ _ _ = unprunedLPMS _ _ _ from rfl, mem_unprunedLPMS] at hx ⊢
      exact ⟨hx.1, hx.2.1, fun i => by
        rw [← div_le_iff₀ hc, ← hmul]; exact hx.2.2 i⟩
    · rw [show lpPoly true _ _ _ = partialLPMS _ _ _ from rfl, mem_partialLPMS] at hx ⊢
      exact ⟨hx.1, fun j i h => hx.2.1 j i ((lt_div_iff₀ hc).mpr h), hx.2.2.1,
        fun i => by rw [← div_le_iff₀ hc, ← hmul]; exact hx.2.2.2 i⟩

/-- Scaling `P` and `t` by `0 < c` scales `unprunedRealLB` by `1 / c`. -/
theorem unprunedRealLB_div_pos {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ)
    {c : ℝ} (hc : 0 < c) :
    unprunedRealLB (fun j i => P j i / c) (fun i => t i / c) = unprunedRealLB P t / c :=
  lpRealLB_div_pos false P t hc
/-- Scaling `P` and `t` by `0 < c` scales `partialRealLB` by `1 / c`. -/
theorem partialRealLB_div_pos {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ)
    {c : ℝ} (hc : 0 < c) :
    partialRealLB (fun j i => P j i / c) (fun i => t i / c) = partialRealLB P t / c :=
  lpRealLB_div_pos true P t hc

/-- Bounds on `partialRealLB` relative to `optMakespan` and rescaling `const_norm`. -/
theorem partialRealLB_rescaled_bounds {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) :
    partialRealLB P 0 ≤ optMakespan P 0 ∧ optMakespan P 0 ≤ 2 * partialRealLB P 0 ∧
      (0 < partialRealLB P 0 →
        let T := partialRealLB P 0
        partialRealLB (fun j i => P j i / T) 0 = 1 ∧
        1 ≤ optMakespan (fun j i => P j i / T) 0 ∧
        optMakespan (fun j i => P j i / T) 0 ≤ 2) := by
  have ht : ∀ i : Fin m, 0 ≤ (0 : Fin m → ℝ) i := fun _ => le_rfl
  have h1 : partialRealLB P 0 ≤ optMakespan P 0 := by
    obtain ⟨σ, hopt⟩ := exists_optSchedule P 0; rw [← hopt]
    exact partialRealLB_le ⟨scheduleToLP σ, scheduleToLP_mem_partialLPMS hP ht le_rfl⟩
  have h2 : optMakespan P 0 ≤ 2 * partialRealLB P 0 := by
    obtain ⟨x, hx⟩ := exists_extremePoint_of_nonempty (exists_mem_partialLPMS_partialRealLB P 0)
    obtain ⟨σ, _, hσ⟩ := exists_lstRounding_of_extremePoint hx hP ht
    exact (optMakespan_le P 0 σ).trans hσ
  refine ⟨h1, h2, fun hpos => ?_⟩
  have hz : (fun i : Fin m => (0 : Fin m → ℝ) i / partialRealLB P 0) = 0 := by ext; simp
  have hpdiv := partialRealLB_div_pos P 0 hpos; have hodiv := optMakespan_div_pos P 0 hpos
  rw [hz] at hpdiv hodiv
  exact ⟨hpdiv.trans (div_self hpos.ne'), hodiv ▸ (one_le_div hpos).mpr h1,
    hodiv ▸ (div_le_iff₀ hpos).mpr h2⟩

/-- `unprunedRealLB` on natural-number subproblems is at most `(subproblemLB P fixed t : ℝ)`. -/
theorem unprunedRealLB_le_subproblemLB {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (fixed : Finset (Fin n)) (t : Fin m → ℕ) :
    unprunedRealLB (castProc (subProcTime P fixed)) (castOverhead t) ≤
      (subproblemLB P fixed t : ℝ) := by
  obtain ⟨x, hx⟩ := subproblemLB_nonempty P fixed t
  exact unprunedRealLB_le ⟨x, partialLPMS_subset_unprunedLPMS _ _ _ hx⟩

private lemma pathRealOverhead_eq_sum_consistent {n m : ℕ} (P : Fin n → Fin m → ℝ)
    {σ : Schedule n m} (l : List (Fin n × Fin m)) (hl : (l.map Prod.fst).Nodup)
    (hcl : ConsistentWith σ l) (i : Fin m) :
    pathRealOverhead P l i = ∑ j ∈ fixedJobSet l, if σ j = i then P j i else 0 := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hl
    rw [pathRealOverhead_cons, ih hl.2 (fun q hq => hcl q (List.mem_cons_of_mem _ hq)),
      fixedJobSet_cons, Finset.sum_insert (by simpa using hl.1), hcl p List.mem_cons_self, add_comm]
    congr 1; by_cases h : p.2 = i <;> simp [h, Ne.symm]

/-- Any schedule `σ` consistent with `fixedList` has makespan at least `unprunedRealLB`. -/
theorem unprunedRealLB_le_of_consistent {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (fixedList : List (Fin n × Fin m)) (hnodup : (fixedList.map Prod.fst).Nodup)
    {σ : Schedule n m} (hcons : ConsistentWith σ fixedList) :
    unprunedRealLB (subProcMatrix P (fixedJobSet fixedList)) (pathRealOverhead P fixedList) ≤
      makespan P 0 σ := by
  refine unprunedRealLB_le ⟨scheduleToLP σ,
    mem_unprunedLPMS.mpr ⟨scheduleToLP_nonneg σ, sum_scheduleToLP σ, fun i => ?_⟩⟩
  have hsplit : (∑ j : Fin n, if σ j = i then P j i else 0) =
      (∑ j ∈ fixedJobSet fixedList, if σ j = i then P j i else 0) +
      (∑ j ∈ Finset.univ.filter (· ∉ fixedJobSet fixedList),
        if σ j = i then P j i else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ fixedJobSet fixedList)]
    congr 1; exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl
  have hpart1 := pathRealOverhead_eq_sum_consistent P fixedList hnodup hcons i
  have hpart2 : (∑ j : Fin n, subProcMatrix P (fixedJobSet fixedList) j i * scheduleToLP σ j i) =
      ∑ j ∈ Finset.univ.filter (· ∉ fixedJobSet fixedList), if σ j = i then P j i else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ fixedJobSet fixedList),
      Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2], zero_add]
    refine Finset.sum_congr (by ext j; simp) fun j hj => ?_
    rw [scheduleToLP_apply, subProcMatrix_apply,
      ite_eq_right_iff.mpr fun h => absurd h (by simpa using hj)]
    split_ifs <;> simp
  have hload : (∑ j : Fin n, if σ j = i then P j i else 0) ≤ makespan P 0 σ := by
    simpa [machineLoad_def] using machineLoad_le_makespan P 0 σ i
  linarith

/-- At a complete leaf (`fixedJobSet fixedList = Finset.univ`),
`unprunedRealLB` equals `makespan`. -/
theorem unprunedRealLB_eq_makespan_of_fixed_univ {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℝ) (fixedList : List (Fin n × Fin m))
    (hnodup : (fixedList.map Prod.fst).Nodup) (huniv : fixedJobSet fixedList = Finset.univ)
    {σ : Schedule n m} (hcons : ConsistentWith σ fixedList) :
    unprunedRealLB (subProcMatrix P (fixedJobSet fixedList)) (pathRealOverhead P fixedList) =
      makespan P 0 σ := by
  refine le_antisymm (unprunedRealLB_le_of_consistent P fixedList hnodup hcons) ?_
  obtain ⟨x, hx⟩ := exists_mem_unprunedLPMS_unprunedRealLB
    (subProcMatrix P (fixedJobSet fixedList)) (pathRealOverhead P fixedList)
  rw [mem_unprunedLPMS] at hx; refine makespan_le_of_forall_le fun i => ?_
  have hload : machineLoad P 0 σ i = pathRealOverhead P fixedList i := by
    rw [machineLoad_def, pathRealOverhead_eq_sum_consistent P fixedList hnodup hcons i, huniv]; simp
  have hsum0 : ∑ j : Fin n, subProcMatrix P (fixedJobSet fixedList) j i * x j i = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [huniv]
  linarith [hx.2.2 i]

/-- Monotonicity of `unprunedRealLB` when fixing an additional unfixed job `jStar` to `i₀`. -/
theorem unprunedRealLB_child_le {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (fixed : Finset (Fin n)) (t : Fin m → ℝ) (jStar : Fin n) (hjStar : jStar ∉ fixed)
    (i₀ : Fin m) :
    unprunedRealLB (subProcMatrix P fixed) t ≤
      unprunedRealLB (subProcMatrix P (insert jStar fixed))
        (fun i => t i + if i = i₀ then P jStar i₀ else 0) := by
  let t' : Fin m → ℝ := fun i => t i + if i = i₀ then P jStar i₀ else 0
  obtain ⟨y, hy⟩ :=
    exists_mem_unprunedLPMS_unprunedRealLB (subProcMatrix P (insert jStar fixed)) t'
  rw [mem_unprunedLPMS] at hy
  let x : Fin n → Fin m → ℝ := fun j i => if j = jStar then (if i = i₀ then 1 else 0) else y j i
  refine unprunedRealLB_le ⟨x, mem_unprunedLPMS.mpr ⟨fun j i => ?_, fun j => ?_, fun i => ?_⟩⟩
  · dsimp only [x]; split_ifs <;> [exact zero_le_one; exact le_rfl; exact hy.1 j i]
  · dsimp only [x]; split_ifs <;> [simp; exact hy.2.1 j]
  · have hsplit := (Finset.add_sum_erase Finset.univ (fun j => subProcMatrix P fixed j i * x j i)
      (Finset.mem_univ jStar)).symm
    have hhead : t i + subProcMatrix P fixed jStar i * x jStar i = t' i := by
      simp only [x, ↓reduceIte, subProcMatrix_apply, hjStar, t']
      split_ifs with h <;> [subst h; skip] <;> simp
    have htail : (∑ j ∈ Finset.univ.erase jStar, subProcMatrix P fixed j i * x j i) =
        ∑ j : Fin n, subProcMatrix P (insert jStar fixed) j i * y j i := by
      rw [← Finset.add_sum_erase _ (fun j => subProcMatrix P (insert jStar fixed) j i * y j i)
        (Finset.mem_univ jStar), show subProcMatrix P (insert jStar fixed) jStar i * y jStar i = 0
        by simp, zero_add]
      exact Finset.sum_congr rfl fun j hj => by simp [x, Finset.ne_of_mem_erase hj]
    linarith [hy.2.2 i]

private lemma not_mem_fracJobs_of_zero_row {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ}
    {T' : ℝ} {x : Fin n → Fin m → ℝ} (hx : x ∈ Set.extremePoints ℝ (unprunedLPMS P t T'))
    {j : Fin n} (hzero : ∀ i : Fin m, P j i = 0) : j ∉ fracJobs x := by
  classical
  intro hj_frac; have hx_m := mem_unprunedLPMS.mp (extremePoints_subset hx)
  obtain ⟨i₁, hi1_0, _⟩ := mem_fracJobs.mp hj_frac
  have hex2 : ∃ i₂ : Fin m, i₂ ≠ i₁ ∧ 0 < x j i₂ := by
    by_contra! hall
    have hsum : ∑ i : Fin m, x j i = x j i₁ := Finset.sum_eq_single i₁
      (fun i _ hne => le_antisymm (hall i hne) (hx_m.1 j i)) (fun h => absurd (Finset.mem_univ _) h)
    linarith [hx_m.2.1 j]
  obtain ⟨i₂, hne, hi2_0⟩ := hex2; let c : ℝ := min (x j i₁) (x j i₂)
  let δ : Fin n → Fin m → ℝ := fun j' i' =>
    if j' = j then (if i' = i₁ then c else if i' = i₂ then -c else 0) else 0
  have hmem_pm : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → x + sgn • δ ∈ unprunedLPMS P t T' := by
    intro sgn hsgn; refine mem_unprunedLPMS.mpr ⟨fun j' i' => ?_, fun j' => ?_, fun i' => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, δ]
      by_cases hj' : j' = j
      · by_cases hi1 : i' = i₁
        · simp only [hj', ↓reduceIte, hi1]
          have : -c ≤ sgn * c := by rcases hsgn with rfl | rfl <;> linarith [lt_min hi1_0 hi2_0]
          linarith [min_le_left (x j i₁) (x j i₂)]
        · by_cases hi2 : i' = i₂
          · simp only [hj', ↓reduceIte, hi2, hne]
            have : -c ≤ sgn * -c := by rcases hsgn with rfl | rfl <;> linarith [lt_min hi1_0 hi2_0]
            linarith [min_le_right (x j i₁) (x j i₂)]
          · simp only [hj', ↓reduceIte, hi1, hi2, mul_zero, add_zero]; exact hx_m.1 j i'
      · simp [hj', hx_m.1 j' i']
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, hx_m.2.1 j']
      by_cases hj' : j' = j
      · rw [show (∑ i' : Fin m, sgn * δ j' i') = (∑ i' : Fin m, if i' = i₁ then sgn * c else 0) +
          ∑ i' : Fin m, if i' = i₂ then sgn * -c else 0 from by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i' _ => by
              dsimp only [δ]; by_cases h1 : i' = i₁ <;> by_cases h2 : i' = i₂ <;> simp_all]
        simp
      · simp [δ, hj']
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      have hz : ∑ j' : Fin n, P j' i' * (sgn * δ j' i') = 0 := Finset.sum_eq_zero fun j' _ => by
        by_cases hj' : j' = j <;> [rw [hj', hzero i', zero_mul]; simp [δ, hj']]
      rw [hz, add_zero]; exact hx_m.2.2 i'
  have hseg : x ∈ openSegment ℝ (x + (1 : ℝ) • δ) (x + (-1 : ℝ) • δ) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      by ext j' i'; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have heq := ((mem_extremePoints.mp hx).2 _ (hmem_pm 1 (Or.inl rfl)) _
    (hmem_pm (-1) (Or.inr rfl)) hseg).1
  have hji1 := congr_fun (congr_fun heq j) i₁; simp [δ] at hji1; linarith [lt_min hi1_0 hi2_0]

private lemma cex_eq_of_zero_one {a b x₁ x₂ f : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx1_0 : 0 ≤ x₁) (hx1_1 : x₁ ≤ 1) (hx2_0 : 0 ≤ x₂) (hx2_1 : x₂ ≤ 1)
    (hcomb : a * x₁ + b * x₂ = f) (hf : f = 0 ∨ f = 1) : x₁ = f ∧ x₂ = f := by
  rcases hf with rfl | rfl <;> constructor <;> nlinarith

/-- Lifting `UniformLongestFrac.exists_extremePoint_longest_frac_unpruned` to unpruned uniform
subproblems with fixed jobs `fixed`. -/
theorem exists_extremePoint_subproblem_longest_frac {n m : ℕ}
    {p : Fin n → ℝ} (hp : ∀ j, 0 < p j) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {t : Fin m → ℝ} {T' : ℝ} (fixed : Finset (Fin n)) {jMax : Fin n} (hjMax_nmem : jMax ∉ fixed)
    (hjMax_max : ∀ j ∉ fixed, p j ≤ p jMax) {xStar : Fin n → Fin m → ℝ}
    (hxStar : xStar ∈ Set.extremePoints ℝ
      (unprunedLPMS (subProcMatrix (uniformMatrix p s) fixed) t T'))
    (hfrac : (fracJobs xStar).Nonempty) : ∃ xHat ∈ Set.extremePoints ℝ
      (unprunedLPMS (subProcMatrix (uniformMatrix p s) fixed) t T'),
      jMax ∈ fracJobs xHat ∧ ∀ j ∈ fixed, xHat j = xStar j := by
  classical
  let U : Finset (Fin n) := Finset.univ \ fixed; let k : ℕ := U.card
  let e : Fin k ≃ { j : Fin n // j ∈ U } := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let p_rem : Fin k → ℝ := fun r => p (e r).1
  have hjMax_U : jMax ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjMax_nmem⟩
  let rMax : Fin k := e.symm ⟨jMax, hjMax_U⟩
  have hrMax_max : ∀ r : Fin k, p_rem r ≤ p_rem rMax := fun r => by
    dsimp only [p_rem, rMax]; rw [Equiv.apply_symm_apply]
    exact hjMax_max (e r).1 (Finset.mem_sdiff.mp (e r).2).2
  have hx_sum_eq : ∀ (x : Fin n → Fin m → ℝ) (i : Fin m),
      ∑ r : Fin k, uniformMatrix p_rem s r i * x (e r).1 i =
        ∑ j : Fin n, subProcMatrix (uniformMatrix p s) fixed j i * x j i := fun x i => by
    simp_rw [show ∀ r : Fin k, uniformMatrix p_rem s r i = uniformMatrix p s (e r).1 i from
      fun r => by simp [uniformMatrix_apply, p_rem]]
    have h1 := (Equiv.sum_comp e fun j : { j // j ∈ U } =>
      uniformMatrix p s j.1 i * x j.1 i).trans
      (Finset.sum_coe_sort U fun j => uniformMatrix p s j i * x j i)
    have hsub := Finset.sum_subset (Finset.subset_univ U)
      (f := fun j => subProcMatrix (uniformMatrix p s) fixed j i * x j i)
      fun j _ hj => by simp [show j ∈ fixed by rw [Finset.mem_sdiff] at hj; tauto]
    rw [h1, ← hsub]; exact Finset.sum_congr rfl fun j hj => by
      rw [subProcMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_sdiff.mp hj).2]
  have hxStar_fixed : ∀ j ∈ fixed, j ∉ fracJobs xStar := fun j hj =>
    not_mem_fracJobs_of_zero_row hxStar fun i => by simp [hj]
  let restrict : (Fin n → Fin m → ℝ) → (Fin k → Fin m → ℝ) := fun x r i => x (e r).1 i
  have h_restrict_mem : ∀ x ∈ unprunedLPMS (subProcMatrix (uniformMatrix p s) fixed) t T',
      restrict x ∈ unprunedLPMS (uniformMatrix p_rem s) t T' := fun x hx =>
    have hm := mem_unprunedLPMS.mp hx
    mem_unprunedLPMS.mpr ⟨fun r i => hm.1 (e r).1 i, fun r => hm.2.1 (e r).1,
      fun i => (hx_sum_eq x i).symm ▸ hm.2.2 i⟩
  let lift : (Fin k → Fin m → ℝ) → (Fin n → Fin m → ℝ) := fun y j i =>
    if hj : j ∈ U then y (e.symm ⟨j, hj⟩) i else xStar j i
  have hsum_lift : ∀ (y : Fin k → Fin m → ℝ) (i : Fin m),
      ∑ j : Fin n, subProcMatrix (uniformMatrix p s) fixed j i * lift y j i =
        ∑ r : Fin k, uniformMatrix p_rem s r i * y r i := fun y i => by
    rw [← hx_sum_eq (lift y) i]; exact Finset.sum_congr rfl fun r _ => by simp [lift, (e r).2]
  have hxStar_mem := extremePoints_subset hxStar; have hxStar_m := mem_unprunedLPMS.mp hxStar_mem
  have h_lift_mem : ∀ y ∈ unprunedLPMS (uniformMatrix p_rem s) t T',
      lift y ∈ unprunedLPMS (subProcMatrix (uniformMatrix p s) fixed) t T' := fun y hy => by
    rw [mem_unprunedLPMS] at hy ⊢; refine ⟨fun j i => ?_, fun j => ?_, fun i => ?_⟩
    · dsimp only [lift]; split_ifs <;> [exact hy.1 _ i; exact hxStar_m.1 j i]
    · dsimp only [lift]; split_ifs <;> [exact hy.2.1 _; exact hxStar_m.2.1 j]
    · rw [hsum_lift]; exact hy.2.2 i
  have hyStar_ext :
      restrict xStar ∈ Set.extremePoints ℝ (unprunedLPMS (uniformMatrix p_rem s) t T') := by
    rw [mem_extremePoints]
    refine ⟨h_restrict_mem xStar hxStar_mem, fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hcomb⟩ => ?_⟩
    have hseg : xStar ∈ openSegment ℝ (lift y₁) (lift y₂) := ⟨a, b, ha, hb, hab, by
      ext j i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lift]
      by_cases hj : j ∈ U
      · simp only [hj, ↓reduceDIte]
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, restrict,
          Equiv.apply_symm_apply] using congr_fun (congr_fun hcomb (e.symm ⟨j, hj⟩)) i
      · simp only [hj, ↓reduceDIte]; rw [← add_mul, hab, one_mul]⟩
    have heq := (mem_extremePoints.mp hxStar).2 _ (h_lift_mem y₁ hy₁) _ (h_lift_mem y₂ hy₂) hseg
    exact ⟨by ext r i; simpa [lift, (e r).2, restrict] using congr_fun (congr_fun heq.1 (e r).1) i,
      by ext r i; simpa [lift, (e r).2, restrict] using congr_fun (congr_fun heq.2 (e r).1) i⟩
  have hyStar_frac : (fracJobs (restrict xStar)).Nonempty := by
    obtain ⟨j, hj⟩ := hfrac
    have hjU : j ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hxStar_fixed j h hj⟩
    obtain ⟨i, hi⟩ := mem_fracJobs.mp hj
    exact ⟨e.symm ⟨j, hjU⟩, mem_fracJobs.mpr ⟨i, by simpa [restrict] using hi⟩⟩
  obtain ⟨yHat, hyHat_ext, hrMax_frac⟩ := exists_extremePoint_longest_frac_unpruned
    (fun r => hp (e r).1) hs hrMax_max hyStar_ext hyStar_frac
  refine ⟨lift yHat, ?_, ?_, fun j hj => by ext i; simp [lift, show j ∉ U by simp [U, hj]]⟩
  · rw [mem_extremePoints]
    refine ⟨h_lift_mem yHat (extremePoints_subset hyHat_ext),
      fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ => ?_⟩
    have hx₁_m := mem_unprunedLPMS.mp hx₁; have hx₂_m := mem_unprunedLPMS.mp hx₂
    obtain ⟨hy1_eq, hy2_eq⟩ := (mem_extremePoints.mp hyHat_ext).2 _ (h_restrict_mem x₁ hx₁) _
      (h_restrict_mem x₂ hx₂) ⟨a, b, ha, hb, hab, by
        ext r i; simpa [lift, (e r).2, restrict] using congr_fun (congr_fun hcomb (e r).1) i⟩
    have hfixed_eq : ∀ j ∈ fixed, ∀ i, x₁ j i = xStar j i ∧ x₂ j i = xStar j i := fun j hj i => by
      have hn : ¬ (0 < xStar j i ∧ xStar j i < 1) :=
        fun h => hxStar_fixed j hj (mem_fracJobs.mpr ⟨i, h⟩)
      rw [not_and_or, not_lt, not_lt] at hn
      have h01 : xStar j i = 0 ∨ xStar j i = 1 :=
        hn.elim (fun h => Or.inl (le_antisymm h (hxStar_m.1 j i)))
          (fun h => Or.inr (le_antisymm (le_one_of_mem_unprunedLPMS hxStar_mem j i) h))
      exact cex_eq_of_zero_one ha hb hab (hx₁_m.1 j i) (le_one_of_mem_unprunedLPMS hx₁ j i)
        (hx₂_m.1 j i) (le_one_of_mem_unprunedLPMS hx₂ j i)
        (by simpa [lift, show j ∉ U by simp [U, hj]] using congr_fun (congr_fun hcomb j) i) h01
    have hmem : ∀ {j}, j ∉ U → j ∈ fixed := fun {j} hj => by
      rw [Finset.mem_sdiff] at hj; exact not_not.mp fun hn => hj ⟨Finset.mem_univ j, hn⟩
    refine ⟨?_, ?_⟩
    · ext j i; by_cases hj : j ∈ U
      · simp only [lift, hj, ↓reduceDIte]
        simpa [restrict] using congr_fun (congr_fun hy1_eq (e.symm ⟨j, hj⟩)) i
      · simp only [lift, hj, ↓reduceDIte]; exact (hfixed_eq j (hmem hj) i).1
    · ext j i; by_cases hj : j ∈ U
      · simp only [lift, hj, ↓reduceDIte]
        simpa [restrict] using congr_fun (congr_fun hy2_eq (e.symm ⟨j, hj⟩)) i
      · simp only [lift, hj, ↓reduceDIte]; exact (hfixed_eq j (hmem hj) i).2
  · obtain ⟨i, hi⟩ := mem_fracJobs.mp hrMax_frac
    exact mem_fracJobs.mpr ⟨i, by simpa [lift, hjMax_U, rMax] using hi⟩

/-! ### Profiles, $\varepsilon$-Similarity, and Grid Packing Bound -/

/-- A machine completion-time profile in `ℝ^m`. -/
abbrev Profile (m : ℕ) := Fin m → ℝ

/-- Two profiles `u` and `v` are `ε`-similar (relative to `n` jobs) when `|u i - v i| ≤ ε / n`
for every machine `i`. -/
def SimProfile {m : ℕ} (n : ℕ) (ε : ℝ) (u v : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, |u i - v i| ≤ ε / (n : ℝ)
/-- Definitional unfolding of `SimProfile`. -/
theorem simProfile_def {m : ℕ} (n : ℕ) (ε : ℝ) (u v : Fin m → ℝ) :
    SimProfile n ε u v = ∀ i : Fin m, |u i - v i| ≤ ε / (n : ℝ) := by rfl
/-- Coordinatewise characterization of `SimProfile`. -/
@[simp, grind =] theorem simProfile_iff {m : ℕ} (n : ℕ) (ε : ℝ) (u v : Fin m → ℝ) :
    SimProfile n ε u v ↔ ∀ i : Fin m, |u i - v i| ≤ ε / (n : ℝ) := by rfl

/-- Reflexivity of `SimProfile` for nonnegative `ε`. -/
theorem simProfile_refl {m : ℕ} (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (u : Fin m → ℝ) :
    SimProfile n ε u u := fun _ => by
  rw [sub_self, abs_zero]; exact div_nonneg hε (Nat.cast_nonneg n)

/-- Symmetry of `SimProfile`. -/
theorem simProfile_symm {m : ℕ} {n : ℕ} {ε : ℝ} {u v : Fin m → ℝ}
    (h : SimProfile n ε u v) : SimProfile n ε v u := fun i => by rw [abs_sub_comm]; exact h i

/-- Triangle inequality for `SimProfile` adding tolerances `ε₁ + ε₂`. -/
theorem simProfile_trans_add {m : ℕ} {n : ℕ} {ε₁ ε₂ : ℝ} {u v w : Fin m → ℝ}
    (h12 : SimProfile n ε₁ u v) (h23 : SimProfile n ε₂ v w) :
    SimProfile n (ε₁ + ε₂) u w := fun i => by
  have := abs_sub_le (u i) (v i) (w i); rw [add_div]; linarith [h12 i, h23 i]

/-- Triangle inequality for `SimProfile` with scaled tolerances `i₁ * ε` and `i₂ * ε`. -/
theorem simProfile_mul_trans {m : ℕ} {n : ℕ} {i₁ i₂ ε : ℝ} {u v w : Fin m → ℝ}
    (h12 : SimProfile n (i₁ * ε) u v) (h23 : SimProfile n (i₂ * ε) v w) :
    SimProfile n ((i₁ + i₂) * ε) u w := by rw [add_mul]; exact simProfile_trans_add h12 h23

/-- Adding the same vector `d` on the right preserves `SimProfile`. -/
theorem simProfile_add {m : ℕ} {n : ℕ} {ε : ℝ} {u v : Fin m → ℝ} (d : Fin m → ℝ)
    (h : SimProfile n ε u v) : SimProfile n ε (fun i => u i + d i) (fun i => v i + d i) :=
  fun i => by rw [show (u i + d i) - (v i + d i) = u i - v i by ring]; exact h i

/-- Monotonicity of `SimProfile` in the tolerance `ε`. -/
theorem simProfile_mono {m : ℕ} {n : ℕ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {u v : Fin m → ℝ}
    (h : SimProfile n ε₁ u v) : SimProfile n ε₂ u v := fun i =>
  (h i).trans (div_le_div_of_nonneg_right hε (Nat.cast_nonneg n))

/-- Grid cardinality upper bound `(3 * n * (1 + ε)^2 / ε)^m`. -/
noncomputable def gridCardBound (n m : ℕ) (ε : ℝ) : ℝ := (3 * (n : ℝ) * (1 + ε) ^ 2 / ε) ^ m
/-- Definitional unfolding of `gridCardBound`. -/
theorem gridCardBound_def (n m : ℕ) (ε : ℝ) :
    gridCardBound n m ε = (3 * (n : ℝ) * (1 + ε) ^ 2 / ε) ^ m := by rfl

/-- Exact natural-number grid packing bound for pairwise non-`ε`-similar profiles. -/
theorem card_pairwise_not_simProfile_nat_le {n m : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (S : Finset (Fin m → ℝ)) (hbound : ∀ u ∈ S, ∀ i : Fin m, 0 ≤ u i ∧ u i ≤ 2 * (1 + ε) ^ 2)
    (hnot : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ SimProfile n ε u v) :
    S.card ≤ (Nat.floor (2 * (n : ℝ) * (1 + ε) ^ 2 / ε) + 1) ^ m := by
  let δ : ℝ := ε / (n : ℝ); have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ_pos : 0 < δ := div_pos hε hn_pos
  let K : ℕ := Nat.floor (2 * (n : ℝ) * (1 + ε) ^ 2 / ε)
  let cell : (Fin m → ℝ) → (Fin m → Fin (K + 1)) := fun u i =>
    ⟨min (Nat.floor (u i / δ)) K, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hcell : ∀ u ∈ S, ∀ i : Fin m, (cell u i : ℕ) = Nat.floor (u i / δ) := fun u hu i =>
    min_eq_left (Nat.floor_mono ((div_le_div_of_nonneg_right (hbound u hu i).2 hδ_pos.le).trans_eq
      (by dsimp only [δ]; field_simp [hn_pos.ne', hε.ne'])))
  have hinj : Set.InjOn cell (S : Set (Fin m → ℝ)) := by
    intro u hu v hv heq; by_contra hne; refine hnot u hu v hv hne fun i => ?_
    have hi_eq : Nat.floor (u i / δ) = Nat.floor (v i / δ) := by
      have hc := congrArg (fun f : Fin m → Fin (K + 1) => (f i : ℕ)) heq
      rwa [hcell u hu i, hcell v hv i] at hc
    let k : ℕ := Nat.floor (u i / δ)
    have hk_u_lo := Nat.floor_le (div_nonneg (hbound u hu i).1 hδ_pos.le)
    have hk_u_hi := Nat.lt_floor_add_one (u i / δ)
    have hk_v_lo : (k : ℝ) ≤ v i / δ := by
      dsimp only [k]; rw [hi_eq]; exact Nat.floor_le (div_nonneg (hbound v hv i).1 hδ_pos.le)
    have hk_v_hi : v i / δ < (k : ℝ) + 1 := by
      dsimp only [k]; rw [hi_eq]; exact Nat.lt_floor_add_one (v i / δ)
    rw [show u i - v i = (u i / δ - v i / δ) * δ by field_simp [hδ_pos.ne'], abs_mul,
      abs_of_pos hδ_pos]
    exact mul_le_of_le_one_left hδ_pos.le (abs_le.mpr ⟨by linarith, by linarith⟩)
  calc S.card ≤ (Finset.univ : Finset (Fin m → Fin (K + 1))).card :=
        Finset.card_le_card_of_injOn cell (fun _ _ => Finset.mem_univ _) hinj
    _ = (K + 1) ^ m := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Grid packing theorem (`js_fptas_proof.tex:16`): any finite set `S` of profiles in
`[0, 2(1 + ε)^2]^m` without two `ε`-similar elements has cardinality ≤ `gridCardBound n m ε`. -/
theorem card_pairwise_not_simProfile_le {n m : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (S : Finset (Fin m → ℝ)) (hbound : ∀ u ∈ S, ∀ i : Fin m, 0 ≤ u i ∧ u i ≤ 2 * (1 + ε) ^ 2)
    (hnot : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ SimProfile n ε u v) :
    (S.card : ℝ) ≤ gridCardBound n m ε := by
  have hnat : (S.card : ℝ) ≤ ((Nat.floor (2 * (n : ℝ) * (1 + ε) ^ 2 / ε) + 1 : ℕ) : ℝ) ^ m := by
    exact_mod_cast card_pairwise_not_simProfile_nat_le hn hε S hbound hnot
  have hfl := Nat.floor_le (show 0 ≤ 2 * (n : ℝ) * (1 + ε) ^ 2 / ε by positivity)
  have h1 : 1 ≤ (n : ℝ) * (1 + ε) ^ 2 / ε :=
    (one_le_div hε).mpr ((by nlinarith : ε ≤ (1 + ε) ^ 2).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn)))
  have hbase : ((Nat.floor (2 * (n : ℝ) * (1 + ε) ^ 2 / ε) + 1 : ℕ) : ℝ) ≤
      3 * (n : ℝ) * (1 + ε) ^ 2 / ε := by
    push_cast
    have hsum : 2 * (n : ℝ) * (1 + ε) ^ 2 / ε + (n : ℝ) * (1 + ε) ^ 2 / ε =
        3 * (n : ℝ) * (1 + ε) ^ 2 / ε := by ring
    linarith
  exact hnat.trans (pow_le_pow_left₀ (by positivity) hbase m)

private lemma mem_pairwise_ne {α : Type*} {R : α → α → Prop} (hsym : ∀ a b, R a b → R b a) :
    ∀ {L : List α}, L.Pairwise R → ∀ a ∈ L, ∀ b ∈ L, a ≠ b → R a b
  | [], _, _, ha, _, _, _ => by simp at ha
  | _ :: _, hp, a, ha, b, hb, hne => by
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp ha with rfl | hay <;> rcases List.mem_cons.mp hb with rfl | hby
    · exact absurd rfl hne
    · exact hy b hby
    · exact hsym _ _ (hy a hay)
    · exact mem_pairwise_ne hsym hys a hay b hby hne

/-- List version of `card_pairwise_not_simProfile_le`. -/
theorem length_pairwise_not_simProfile_le {n m : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (L : List (Fin m → ℝ)) (hbound : ∀ u ∈ L, ∀ i : Fin m, 0 ≤ u i ∧ u i ≤ 2 * (1 + ε) ^ 2)
    (hpair : L.Pairwise (fun u v => ¬ SimProfile n ε u v)) :
    (L.length : ℝ) ≤ gridCardBound n m ε := by
  classical
  have hnodup : L.Nodup :=
    hpair.imp (fun {u v} huv => fun heq => huv (heq ▸ simProfile_refl n hε.le u))
  rw [← show (L.toFinset.card : ℝ) = (L.length : ℝ) from
    by exact_mod_cast List.toFinset_card_of_nodup hnodup]
  refine card_pairwise_not_simProfile_le hn hε L.toFinset
    (fun u hu => hbound u (List.mem_toFinset.mp hu)) fun u hu v hv hne hsim => ?_
  rw [List.mem_toFinset] at hu hv
  exact mem_pairwise_ne (fun a b hab hba => hab (simProfile_symm hba)) hpair u hu v hv hne hsim

/-! ### Lemma 8 (`similar_lb`): Repaired `LB` Bounds and Explicit `UB` Counterexample -/

private lemma abs_lpRealLB_sub_le (pruned : Bool) {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    {u v : Fin m → ℝ} {δ : ℝ} (huv : ∀ k : Fin m, |u k - v k| ≤ δ) :
    |lpRealLB pruned P u - lpRealLB pruned P v| ≤ δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (huv ⟨0, NeZero.pos m⟩)
  have hone : ∀ a b : Fin m → ℝ, (∀ k : Fin m, b k ≤ a k + δ) →
      lpRealLB pruned P b ≤ lpRealLB pruned P a + δ := fun a b hab => by
    obtain ⟨x, hx⟩ := exists_mem_lpPoly_lpRealLB pruned P a
    refine csInf_le (lpPoly_bddBelow pruned P b) ⟨x, ?_⟩
    cases pruned
    · rw [show lpPoly false _ _ _ = unprunedLPMS _ _ _ from rfl, mem_unprunedLPMS] at hx ⊢
      exact ⟨hx.1, hx.2.1, fun k => by linarith [hab k, hx.2.2 k]⟩
    · rw [show lpPoly true _ _ _ = partialLPMS _ _ _ from rfl, mem_partialLPMS] at hx ⊢
      exact ⟨hx.1, fun j k hgt => hx.2.1 j k (by linarith [hδ]), hx.2.2.1,
        fun k => by linarith [hab k, hx.2.2.2 k]⟩
  have h1 := hone u v fun k => by linarith [(abs_le.mp (huv k)).1]
  have h2 := hone v u fun k => by linarith [(abs_le.mp (huv k)).2]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Perturbation stability for `unprunedRealLB`. -/
theorem abs_unprunedRealLB_sub_le {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    {u v : Fin m → ℝ} {δ : ℝ} (huv : ∀ k : Fin m, |u k - v k| ≤ δ) :
    |unprunedRealLB P u - unprunedRealLB P v| ≤ δ := abs_lpRealLB_sub_le false P huv
/-- Repaired Lemma 8 for `unprunedRealLB`. -/
theorem abs_unprunedRealLB_sub_le_of_simProfile {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    {i : ℕ} {ε : ℝ} {u v : Fin m → ℝ} (hsim : SimProfile n ((i : ℝ) * ε) u v) :
    |unprunedRealLB P u - unprunedRealLB P v| ≤ (i : ℝ) * ε / (n : ℝ) :=
  abs_unprunedRealLB_sub_le P hsim

/-- Perturbation stability for `partialRealLB`. -/
theorem abs_partialRealLB_sub_le {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    {u v : Fin m → ℝ} {δ : ℝ} (huv : ∀ k : Fin m, |u k - v k| ≤ δ) :
    |partialRealLB P u - partialRealLB P v| ≤ δ := abs_lpRealLB_sub_le true P huv
/-- Repaired Lemma 8 for `partialRealLB`. -/
theorem abs_partialRealLB_sub_le_of_simProfile {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    {i : ℕ} {ε : ℝ} {u v : Fin m → ℝ} (hsim : SimProfile n ((i : ℝ) * ε) u v) :
    |partialRealLB P u - partialRealLB P v| ≤ (i : ℝ) * ε / (n : ℝ) :=
  abs_partialRealLB_sub_le P hsim

/-- Discretized `T₀`-grid perturbation stability for `subproblemLB`. -/
theorem abs_subproblemLB_div_sub_le {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (fixed : Finset (Fin n)) {T₀ : ℕ} (hT : 0 < T₀) {t₁ t₂ : Fin m → ℕ} {δ : ℝ}
    (hdiff : ∀ k : Fin m, |(t₁ k : ℝ) / (T₀ : ℝ) - (t₂ k : ℝ) / (T₀ : ℝ)| ≤ δ) :
    |(subproblemLB P fixed t₁ : ℝ) / (T₀ : ℝ) - (subproblemLB P fixed t₂ : ℝ) / (T₀ : ℝ)| ≤
      δ := by
  have hT_pos : (0 : ℝ) < (T₀ : ℝ) := Nat.cast_pos.mpr hT
  let D : ℕ := Nat.floor ((T₀ : ℝ) * δ)
  have hD_le : (D : ℝ) ≤ (T₀ : ℝ) * δ :=
    Nat.floor_le (mul_nonneg hT_pos.le ((abs_nonneg _).trans (hdiff ⟨0, NeZero.pos m⟩)))
  have hone : ∀ a b : Fin m → ℕ,
      (∀ k : Fin m, |(a k : ℝ) / (T₀ : ℝ) - (b k : ℝ) / (T₀ : ℝ)| ≤ δ) →
      (subproblemLB P fixed b : ℝ) / (T₀ : ℝ) ≤ (subproblemLB P fixed a : ℝ) / (T₀ : ℝ) + δ := by
    intro a b hab
    have hb_le : ∀ k : Fin m, b k ≤ a k + D := fun k => by
      by_cases hba : b k ≤ a k
      · omega
      · have hlt := Nat.lt_of_not_le hba
        have h2 : ((b k : ℝ) - (a k : ℝ)) / (T₀ : ℝ) ≤ δ := by
          rw [sub_div]; linarith [(abs_le.mp (hab k)).1]
        have := Nat.le_floor (n := b k - a k) (a := (T₀ : ℝ) * δ)
          (by rw [Nat.cast_sub hlt.le]; linarith [(div_le_iff₀ hT_pos).mp h2])
        omega
    have hLB : subproblemLB P fixed b ≤ subproblemLB P fixed a + D := by
      by_contra! hlt; apply subproblemLB_min P fixed b hlt
      obtain ⟨x, hx⟩ := subproblemLB_nonempty P fixed a; rw [mem_partialLPMS] at hx
      refine ⟨x, hx.1, fun j k hgt => hx.2.1 j k (by push_cast at hgt ⊢; linarith), hx.2.2.1,
        fun k => ?_⟩
      have hbk : (castOverhead b k : ℝ) ≤ (castOverhead a k : ℝ) + (D : ℝ) := by
        exact_mod_cast hb_le k
      push_cast; linarith [hx.2.2.2 k]
    have hLB_r : (subproblemLB P fixed b : ℝ) ≤ (subproblemLB P fixed a : ℝ) + (D : ℝ) := by
      exact_mod_cast hLB
    have hDT : (D : ℝ) / (T₀ : ℝ) ≤ δ := (div_le_iff₀ hT_pos).mpr (by linarith)
    rw [← div_le_div_iff_of_pos_right hT_pos] at hLB_r
    linarith [add_div (subproblemLB P fixed a : ℝ) (D : ℝ) (T₀ : ℝ)]
  have h1 := hone t₁ t₂ hdiff; have h2 := hone t₂ t₁ fun k => by rw [abs_sub_comm]; exact hdiff k
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Repaired Lemma 8 for discretized `subproblemLB / T₀`. -/
theorem abs_subproblemLB_div_sub_le_of_simProfile {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (fixed : Finset (Fin n)) {T₀ : ℕ} (hT : 0 < T₀) {t₁ t₂ : Fin m → ℕ} {i : ℕ} {ε : ℝ}
    (hsim : SimProfile n ((i : ℝ) * ε) (fun k => (t₁ k : ℝ) / (T₀ : ℝ))
      (fun k => (t₂ k : ℝ) / (T₀ : ℝ))) :
    |(subproblemLB P fixed t₁ : ℝ) / (T₀ : ℝ) - (subproblemLB P fixed t₂ : ℝ) / (T₀ : ℝ)| ≤
      (i : ℝ) * ε / (n : ℝ) :=
  abs_subproblemLB_div_sub_le P fixed hT hsim

/-- Explicit counterexample refuting `|UB(u) - UB(v)| ≤ i * ε / n` of Lemma 8 at exact
continuous LP minimum `T' = 1`: on `m = 2, n = 5`,
`p = ![6, 6, 4, 3, 3]`, `s = ![1, 1]`, `T₀ = 11`, depth-2 nodes `listU = [(1, 1), (0, 0)]` and
`listV = [(1, 0), (0, 1)]` have identical profiles `![6 / 11, 6 / 11]` and exact subproblem LP
minimum `partialRealLB P_sub t_sub = 1 < 12 / 11 = optMakespan P' 0`, yet extreme point `xStar`
at `T' = 1` admits valid rounded extensions `σ₁` (consistent with `listU`) of makespan `13 / 11`
and `σ₂` (consistent with `listV`) of makespan `12 / 11`. -/
theorem similar_lb_ub_counterexample :
    let p : Fin 5 → ℕ := ![6, 6, 4, 3, 3]; let s : Fin 2 → ℕ := ![1, 1]
    let P := uniformNatProc p s; let P' := rescaledProc P 11
    let listU : List (Fin 5 × Fin 2) := [(1, 1), (0, 0)]
    let listV : List (Fin 5 × Fin 2) := [(1, 0), (0, 1)]
    let fixed : Finset (Fin 5) := {0, 1}
    let P_sub := subProcMatrix P' fixed; let t_sub : Fin 2 → ℝ := ![6 / 11, 6 / 11]
    let xStar : Fin 5 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1, 0], ![0, 1], ![1 / 3, 2 / 3]]
    let φ₁ : Fin 5 → Fin 2 := fun _ => 0; let φ₂ : Fin 5 → Fin 2 := fun _ => 1
    let σ₁ : Schedule 5 2 := ![0, 1, 0, 1, 0]; let σ₂ : Schedule 5 2 := ![1, 0, 0, 1, 1]
    (subproblemLB P ∅ 0 = 11 ∧ partialRealLB (castProc P) 0 = 11 ∧
      optMakespan P' 0 = 12 / 11) ∧
    (fixedJobSet listU = fixed ∧ fixedJobSet listV = fixed) ∧
    (pathRealOverhead P' listU = t_sub ∧ pathRealOverhead P' listV = t_sub) ∧
    (∀ ε : ℝ, 0 ≤ ε → SimProfile 5 ((2 : ℝ) * ε)
      (pathRealOverhead P' listU) (pathRealOverhead P' listV)) ∧
    (partialRealLB P_sub t_sub = 1 ∧ partialRealLB P_sub t_sub < optMakespan P' 0) ∧
    (xStar ∈ Set.extremePoints ℝ (partialLPMS P_sub t_sub 1) ∧
      xStar ∈ Set.extremePoints ℝ (unprunedLPMS P_sub t_sub 1)) ∧
    (Set.InjOn φ₁ (fracJobs xStar) ∧
      ∀ j ∈ fracJobs xStar, 0 < xStar j (φ₁ j) ∧ xStar j (φ₁ j) < 1) ∧
    (Set.InjOn φ₂ (fracJobs xStar) ∧
      ∀ j ∈ fracJobs xStar, 0 < xStar j (φ₂ j) ∧ xStar j (φ₂ j) < 1) ∧
    ((∀ j ∉ fixed, j ∉ fracJobs xStar → ∀ i, xStar j i = 1 → σ₁ j = i) ∧
      (∀ j ∈ fracJobs xStar, σ₁ j = φ₁ j) ∧ ConsistentWith σ₁ listU) ∧
    ((∀ j ∉ fixed, j ∉ fracJobs xStar → ∀ i, xStar j i = 1 → σ₂ j = i) ∧
      (∀ j ∈ fracJobs xStar, σ₂ j = φ₂ j) ∧ ConsistentWith σ₂ listV) ∧
    (makespan P' 0 σ₁ = 13 / 11 ∧ makespan P' 0 σ₂ = 12 / 11 ∧
      ∀ ε : ℝ, 0 ≤ ε → ε < 5 / 22 →
        (2 : ℝ) * ε / 5 < |makespan P' 0 σ₁ - makespan P' 0 σ₂|) := by
  intro p s P P' listU listV fixed P_sub t_sub xStar φ₁ φ₂ σ₁ σ₂
  have ht0 : ∀ i : Fin 2, castOverhead (0 : Fin 2 → ℕ) i = 0 := fun _ => by simp
  have hcast : ∀ j i, castProc P j i = (P j i : ℝ) := fun _ _ => rfl
  have hx_root : xStar ∈ partialLPMS (castProc P) 0 11 := by
    refine mem_partialLPMS.mpr ⟨fun j i => ?_, fun j i hgt => ?_, fun j => ?_, fun i => ?_⟩
    · fin_cases j <;> fin_cases i <;> norm_num [xStar]
    · fin_cases j <;> fin_cases i <;>
        exact absurd hgt (by norm_num [hcast, P, uniformNatProc, p, s])
    · fin_cases j <;> (simp only [Fin.sum_univ_two, xStar]; norm_num)
    · fin_cases i <;> (simp only [Fin.sum_univ_five, Pi.zero_apply, zero_add, hcast, P,
        uniformNatProc, p, s, xStar]; norm_num)
  have hroot_ge : ∀ T : ℝ, (partialLPMS (castProc P) 0 T).Nonempty → 11 ≤ T := by
    rintro T ⟨x, hx⟩; rw [mem_partialLPMS] at hx
    have hm0 := hx.2.2.2 0; have hm1 := hx.2.2.2 1
    simp only [Pi.zero_apply, zero_add, Fin.sum_univ_five, hcast, P, uniformNatProc, p, s]
      at hm0 hm1
    have hs0 := hx.2.2.1 0; have hs1 := hx.2.2.1 1; have hs2 := hx.2.2.1 2
    have hs3 := hx.2.2.1 3; have hs4 := hx.2.2.1 4
    rw [Fin.sum_univ_two] at hs0 hs1 hs2 hs3 hs4; norm_num at hm0 hm1; linarith
  have hT₀ : subproblemLB P ∅ 0 = 11 := by
    refine le_antisymm ?_ ?_
    · by_contra! hlt; apply subproblemLB_min P ∅ 0 hlt
      rw [subProcTime_empty, show castOverhead (0 : Fin 2 → ℕ) = 0 from funext ht0]
      exact ⟨xStar, hx_root⟩
    · by_contra! hlt; obtain ⟨x, hx⟩ := subproblemLB_nonempty P ∅ 0
      rw [subProcTime_empty, show castOverhead (0 : Fin 2 → ℕ) = 0 from funext ht0] at hx
      have h11 := hroot_ge _ ⟨x, hx⟩
      have h10 : (subproblemLB P ∅ 0 : ℝ) ≤ 10 := by exact_mod_cast Nat.le_of_lt_succ hlt
      linarith
  have hreal_root : partialRealLB (castProc P) 0 = 11 :=
    le_antisymm (partialRealLB_le ⟨xStar, hx_root⟩)
      (hroot_ge _ (exists_mem_partialLPMS_partialRealLB (castProc P) 0))
  have hm1 : makespan P' 0 σ₁ = 13 / 11 := by
    refine le_antisymm (makespan_le_of_forall_le fun i => by
      simp only [machineLoad_def, Fin.sum_univ_five, P', rescaledProc, P, uniformNatProc,
        p, s, σ₁]
      fin_cases i <;> norm_num) ?_
    exact le_trans (by simp [machineLoad_def, Fin.sum_univ_five, P', rescaledProc, P,
      uniformNatProc, p, s, σ₁]; norm_num) (machineLoad_le_makespan P' 0 σ₁ 0)
  have hm2 : makespan P' 0 σ₂ = 12 / 11 := by
    refine le_antisymm (makespan_le_of_forall_le fun i => by
      simp only [machineLoad_def, Fin.sum_univ_five, P', rescaledProc, P, uniformNatProc,
        p, s, σ₂]
      fin_cases i <;> norm_num) ?_
    exact le_trans (by simp [machineLoad_def, Fin.sum_univ_five, P', rescaledProc, P,
      uniformNatProc, p, s, σ₂]; norm_num) (machineLoad_le_makespan P' 0 σ₂ 1)
  have hopt : optMakespan P' 0 = 12 / 11 := by
    refine le_antisymm (hm2 ▸ optMakespan_le P' 0 σ₂) (le_optMakespan_iff.mpr fun σ => ?_)
    let b : Fin 5 → ℕ := fun j => if σ j = 0 then 1 else 0
    have hb : ∀ j : Fin 5, b j ≤ 1 := fun j => by dsimp only [b]; split_ifs <;> omega
    let S : ℕ := 6 * b 0 + 6 * b 1 + 4 * b 2 + 3 * b 3 + 3 * b 4
    have hS_ne : S ≠ 11 := by
      have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4
      dsimp only [S]; omega
    have hL0 : machineLoad P' 0 σ 0 = (S : ℝ) / 11 := by
      simp only [machineLoad_def, Pi.zero_apply, zero_add, Fin.sum_univ_five, P', rescaledProc,
        P, uniformNatProc, p, s, S, b]
      push_cast; norm_num; split_ifs <;> ring
    have hfin : ∀ a : Fin 2, a = 1 ↔ a ≠ 0 := by decide
    have hL1 : machineLoad P' 0 σ 1 = (22 - (S : ℝ)) / 11 := by
      simp only [machineLoad_def, Pi.zero_apply, zero_add, Fin.sum_univ_five, P', rescaledProc,
        P, uniformNatProc, p, s, S, b, hfin]
      push_cast; norm_num; split_ifs <;> ring
    have h0 := machineLoad_le_makespan P' 0 σ 0
    have h1 := machineLoad_le_makespan P' 0 σ 1
    rw [hL0] at h0; rw [hL1] at h1
    rcases lt_or_gt_of_ne hS_ne with hlt | hgt
    · have hS10 : (S : ℝ) ≤ 10 := by exact_mod_cast Nat.le_of_lt_succ hlt
      linarith
    · have hS12 : (12 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hgt
      linarith
  have hfixed_eq : fixedJobSet listU = fixed ∧ fixedJobSet listV = fixed :=
    ⟨by ext j; fin_cases j <;> simp [listU, fixed], by ext j; fin_cases j <;> simp [listV, fixed]⟩
  have hov_eq : pathRealOverhead P' listU = t_sub ∧ pathRealOverhead P' listV = t_sub :=
    ⟨by ext i; fin_cases i <;>
        norm_num [pathRealOverhead, listU, P', rescaledProc, P, uniformNatProc, p, s, t_sub],
     by ext i; fin_cases i <;>
        norm_num [pathRealOverhead, listV, P', rescaledProc, P, uniformNatProc, p, s, t_sub]⟩
  have hx_mem_p : xStar ∈ partialLPMS P_sub t_sub 1 := by
    refine mem_partialLPMS.mpr ⟨fun j i => ?_, fun j i hgt => ?_, fun j => ?_, fun i => ?_⟩
    · fin_cases j <;> fin_cases i <;> norm_num [xStar]
    · fin_cases j <;> fin_cases i <;> exact absurd hgt (by norm_num [P_sub, subProcMatrix, fixed,
        P', rescaledProc, P, uniformNatProc, p, s])
    · fin_cases j <;> (simp only [Fin.sum_univ_two, xStar]; norm_num)
    · fin_cases i <;> (simp only [Fin.sum_univ_five, P_sub, subProcMatrix, fixed, P',
        rescaledProc, P, uniformNatProc, p, s, t_sub, xStar]; norm_num)
  have hsub_lb : partialRealLB P_sub t_sub = 1 := by
    refine le_antisymm (partialRealLB_le ⟨xStar, hx_mem_p⟩) ?_
    obtain ⟨x, hx⟩ := exists_mem_partialLPMS_partialRealLB P_sub t_sub
    rw [mem_partialLPMS] at hx
    have hm0 := hx.2.2.2 0; have hm1 := hx.2.2.2 1
    simp only [Fin.sum_univ_five, P_sub, subProcMatrix, fixed, P', rescaledProc, P,
      uniformNatProc, p, s, t_sub] at hm0 hm1
    have hs2 := hx.2.2.1 2; have hs3 := hx.2.2.1 3; have hs4 := hx.2.2.1 4
    rw [Fin.sum_univ_two] at hs2 hs3 hs4; norm_num at hm0 hm1; linarith
  have hx_ext_unpruned : xStar ∈ Set.extremePoints ℝ (unprunedLPMS P_sub t_sub 1) := by
    rw [mem_extremePoints]
    refine ⟨partialLPMS_subset_unprunedLPMS _ _ _ hx_mem_p,
      fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ => ?_⟩
    have h01 : ∀ j i, xStar j i = 0 ∨ xStar j i = 1 → x₁ j i = xStar j i ∧ x₂ j i = xStar j i :=
      fun j i h => cex_eq_of_zero_one ha hb hab ((mem_unprunedLPMS.mp hx₁).1 j i)
        (le_one_of_mem_unprunedLPMS hx₁ j i) ((mem_unprunedLPMS.mp hx₂).1 j i)
        (le_one_of_mem_unprunedLPMS hx₂ j i)
        (by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          congr_fun (congr_fun hcomb j) i) h
    have hle40 : ∀ y : Fin 5 → Fin 2 → ℝ,
        (∀ j i, xStar j i = 0 ∨ xStar j i = 1 → y j i = xStar j i) →
        y ∈ unprunedLPMS P_sub t_sub 1 → y 4 0 ≤ 1 / 3 := fun y hy hy_mem => by
      have hm := (mem_unprunedLPMS.mp hy_mem).2.2 0; rw [Fin.sum_univ_five] at hm
      rw [hy 2 0 (by simp [xStar]), hy 3 0 (by simp [xStar])] at hm
      simp only [P_sub, subProcMatrix, fixed, P', rescaledProc, P, uniformNatProc, p, s, t_sub,
        xStar] at hm; norm_num at hm; linarith
    have h1_le := hle40 x₁ (fun j i h => (h01 j i h).1) hx₁
    have h2_le := hle40 x₂ (fun j i h => (h01 j i h).2) hx₂
    have hc40 : a * x₁ 4 0 + b * x₂ 4 0 = 1 / 3 := by
      simpa [xStar] using congr_fun (congr_fun hcomb 4) 0
    have h40_1 : x₁ 4 0 = 1 / 3 := by nlinarith
    have h40_2 : x₂ 4 0 = 1 / 3 := by nlinarith
    have h41_1 : x₁ 4 1 = 2 / 3 := by
      have s1 := (mem_unprunedLPMS.mp hx₁).2.1 4; rw [Fin.sum_univ_two] at s1; linarith
    have h41_2 : x₂ 4 1 = 2 / 3 := by
      have s2 := (mem_unprunedLPMS.mp hx₂).2.1 4; rw [Fin.sum_univ_two] at s2; linarith
    have hother : ∀ j : Fin 5, j ≠ 4 → ∀ i : Fin 2, xStar j i = 0 ∨ xStar j i = 1 :=
      fun j hj i => by fin_cases j <;> fin_cases i <;> simp_all [xStar]
    refine ⟨?_, ?_⟩
    · ext j i; by_cases hj : j = 4
      · subst hj; fin_cases i <;> simp [xStar, h40_1, h41_1]
      · exact (h01 j i (hother j hj i)).1
    · ext j i; by_cases hj : j = 4
      · subst hj; fin_cases i <;> simp [xStar, h40_2, h41_2]
      · exact (h01 j i (hother j hj i)).2
  have hx_ext_partial : xStar ∈ Set.extremePoints ℝ (partialLPMS P_sub t_sub 1) := by
    rw [mem_extremePoints]
    exact ⟨hx_mem_p, fun x₁ hx₁ x₂ hx₂ hseg => (mem_extremePoints.mp hx_ext_unpruned).2 _
      (partialLPMS_subset_unprunedLPMS _ _ _ hx₁) _ (partialLPMS_subset_unprunedLPMS _ _ _ hx₂)
      hseg⟩
  have hfrac_eq : fracJobs xStar = {4} := by
    ext j; rw [mem_fracJobs, Finset.mem_singleton]
    exact ⟨fun ⟨i, h0, h1⟩ => by fin_cases j <;> fin_cases i <;> simp_all [xStar],
      fun h => h ▸ ⟨0, by norm_num [xStar]⟩⟩
  refine ⟨⟨hT₀, hreal_root, hopt⟩, hfixed_eq, hov_eq, fun ε _ => ?_,
    ⟨hsub_lb, by rw [hsub_lb, hopt]; norm_num⟩, ⟨hx_ext_partial, hx_ext_unpruned⟩, ?_, ?_,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, hm1, hm2, fun ε _ hε_lt => by rw [hm1, hm2]; norm_num; linarith⟩
  · rw [hov_eq.1, hov_eq.2]; exact simProfile_refl 5 (by linarith) t_sub
  · exact ⟨fun j₁ hj₁ j₂ hj₂ _ => by rw [hfrac_eq] at hj₁ hj₂; simp_all, fun j hj => by
      rw [hfrac_eq, Finset.mem_singleton] at hj; subst hj; norm_num [xStar, φ₁]⟩
  · exact ⟨fun j₁ hj₁ j₂ hj₂ _ => by rw [hfrac_eq] at hj₁ hj₂; simp_all, fun j hj => by
      rw [hfrac_eq, Finset.mem_singleton] at hj; subst hj; norm_num [xStar, φ₂]⟩
  · intro j hj_nf hj i hi; fin_cases j <;> fin_cases i <;> simp_all [fixed, xStar, σ₁]
  · intro j hj; rw [hfrac_eq, Finset.mem_singleton] at hj; subst hj; rfl
  · intro q hq; rcases List.mem_cons.mp hq with rfl | hq <;>
      [rfl; (rcases List.mem_singleton.mp hq with rfl; rfl)]
  · intro j hj_nf hj i hi; fin_cases j <;> fin_cases i <;> simp_all [fixed, xStar, σ₂]
  · intro j hj; rw [hfrac_eq, Finset.mem_singleton] at hj; subst hj; rfl
  · intro q hq; rcases List.mem_cons.mp hq with rfl | hq <;>
      [rfl; (rcases List.mem_singleton.mp hq with rfl; rfl)]

/-! ### Lemma 9: Single-Knapsack Pivot Monotonicity -/

/-- Critical (pivot) item for a single knapsack with weights `w`, active subset `S`, and capacity
`cap`. -/
def singleKnapCrit? {n : ℕ} (w : Fin n → ℕ) (S : Finset (Fin n)) (cap : ℕ) : Option (Fin n) :=
  (List.finRange n).find? fun j => decide (j ∈ S ∧ cap < ∑ l ∈ S.filter (· ≤ j), w l)
/-- Definitional unfolding of `singleKnapCrit?`. -/
theorem singleKnapCrit?_def {n : ℕ} (w : Fin n → ℕ) (S : Finset (Fin n)) (cap : ℕ) :
    singleKnapCrit? w S cap =
      (List.finRange n).find? fun j => decide (j ∈ S ∧ cap < ∑ l ∈ S.filter (· ≤ j), w l) := by
  rfl

/-- Characterization of `singleKnapCrit? w S cap = some j`. -/
theorem singleKnapCrit?_eq_some_iff {n : ℕ} (w : Fin n → ℕ) (S : Finset (Fin n)) (cap : ℕ)
    (j : Fin n) : singleKnapCrit? w S cap = some j ↔
      j ∈ S ∧ cap < ∑ l ∈ S.filter (· ≤ j), w l ∧
        ∀ k ∈ S, k < j → ∑ l ∈ S.filter (· ≤ k), w l ≤ cap := by
  rw [singleKnapCrit?_def, List.find?_eq_some_iff_getElem]
  simp only [List.length_finRange, List.getElem_finRange, Fin.cast_mk, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_and, not_lt]
  refine ⟨fun ⟨⟨h1, h2⟩, i, hi, hij, hprev⟩ => ⟨h1, h2, fun k hk hkj => ?_⟩,
    fun ⟨h1, h2, hprev⟩ => ⟨⟨h1, h2⟩, j.1, j.2, Fin.ext rfl, fun l hl => ?_⟩⟩
  · subst hij; exact hprev k.1 hkj hk
  · exact fun hm => hprev ⟨l, hl.trans j.2⟩ hm hl

/-- Characterization of `singleKnapCrit? w S cap = none`. -/
theorem singleKnapCrit?_eq_none_iff {n : ℕ} (w : Fin n → ℕ) (S : Finset (Fin n)) (cap : ℕ) :
    singleKnapCrit? w S cap = none ↔ ∀ j ∈ S, ∑ l ∈ S.filter (· ≤ j), w l ≤ cap := by
  rw [singleKnapCrit?_def, List.find?_eq_none]
  simp only [List.mem_finRange, decide_eq_true_eq, not_and, not_lt, forall_const]

/-- Lemma 9 (unlabelled `\begin{lmm}`, `js_fptas_proof.tex:102–104`): single-knapsack pivot
monotonicity `j₁ < jStar < j₂`. -/
theorem singleKnapPivot_mono {n : ℕ} {w : Fin n → ℕ} {C : ℕ} {jStar j₁ j₂ : Fin n}
    (hStar : singleKnapCrit? w Finset.univ C = some jStar) (hwStar : w jStar ≤ C)
    (h1 : singleKnapCrit? w (Finset.univ.erase jStar) (C - w jStar) = some j₁)
    (h2 : singleKnapCrit? w (Finset.univ.erase jStar) C = some j₂) :
    j₁ < jStar ∧ jStar < j₂ := by
  obtain ⟨_, hStar_gt, hStar_prev⟩ := (singleKnapCrit?_eq_some_iff w Finset.univ C jStar).mp hStar
  obtain ⟨_, _, hj1_prev⟩ :=
    (singleKnapCrit?_eq_some_iff w (Finset.univ.erase jStar) (C - w jStar) j₁).mp h1
  obtain ⟨hj2_mem, hj2_gt, _⟩ :=
    (singleKnapCrit?_eq_some_iff w (Finset.univ.erase jStar) C j₂).mp h2
  have hj1_lt : j₁ < jStar := by
    have hsplit : Finset.univ.filter (· ≤ jStar) =
        insert jStar (Finset.univ.filter (· < jStar)) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h => (lt_or_eq_of_le h).elim Or.inr Or.inl, fun h => h.elim le_of_eq le_of_lt⟩
    have hsum_lt : ∑ l ∈ Finset.univ.filter (· < jStar), w l > C - w jStar := by
      rw [hsplit, Finset.sum_insert (by simp)] at hStar_gt; omega
    have hjStar_pos : 0 < (jStar : ℕ) := by
      by_contra h0; have hj0 : (jStar : ℕ) = 0 := Nat.eq_zero_of_not_pos h0
      have hemp : Finset.univ.filter (· < jStar) = ∅ := by ext l; simp [Fin.lt_def, hj0]
      rw [hemp, Finset.sum_empty] at hsum_lt; omega
    let k : Fin n := ⟨(jStar : ℕ) - 1, by omega⟩
    have hk_lt : k < jStar := Fin.mk_lt_mk.mpr (by omega)
    have hfilt_eq :
        (Finset.univ.erase jStar).filter (· ≤ k) = Finset.univ.filter (· < jStar) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
        Fin.le_def, Fin.lt_def]
      exact ⟨fun ⟨_, hl⟩ => lt_of_le_of_lt hl (by dsimp [k]; omega),
        fun hl => ⟨ne_of_lt hl, by dsimp [k]; omega⟩⟩
    by_contra! hge
    have hk_le := hj1_prev k (Finset.mem_erase.mpr ⟨hk_lt.ne, Finset.mem_univ _⟩)
      (lt_of_lt_of_le hk_lt hge)
    rw [hfilt_eq] at hk_le; omega
  have hj2_gt_star : jStar < j₂ := by
    by_contra! hle
    have hj2_lt : j₂ < jStar := lt_of_le_of_ne hle (Finset.mem_erase.mp hj2_mem).1
    have hfilt_eq : (Finset.univ.erase jStar).filter (· ≤ j₂) = Finset.univ.filter (· ≤ j₂) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h => h.2, fun hl => ⟨(lt_of_le_of_lt hl hj2_lt).ne, hl⟩⟩
    rw [hfilt_eq] at hj2_gt; have hle_star := hStar_prev j₂ (Finset.mem_univ _) hj2_lt; omega
  exact ⟨hj1_lt, hj2_gt_star⟩

/-- Non-degenerate 3-item concrete witness verifying all hypotheses of `singleKnapPivot_mono`. -/
theorem singleKnapPivot_mono_witness :
    let w : Fin 3 → ℕ := ![3, 4, 5]; let p : Fin 3 → ℕ := ![7, 9, 10]; let C : ℕ := 5
    (∀ j₁ j₂ : Fin 3, j₁ < j₂ → (p j₂ : ℝ) * w j₁ < (p j₁ : ℝ) * w j₂) ∧
    singleKnapCrit? w Finset.univ C = some 1 ∧ w 1 ≤ C ∧
    singleKnapCrit? w (Finset.univ.erase 1) (C - w 1) = some 0 ∧
    singleKnapCrit? w (Finset.univ.erase 1) C = some 2 ∧
    ((0 : Fin 3) < 1 ∧ (1 : Fin 3) < 2) := by
  intro w p C
  refine ⟨fun j₁ j₂ hij => ?_, ?_, by decide, ?_, ?_, by decide⟩
  · fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd hij (by decide) | norm_num [p, w]
  · rw [singleKnapCrit?_eq_some_iff]; refine ⟨Finset.mem_univ _, by decide, fun k _ hlt => ?_⟩
    fin_cases k <;> first | exact absurd hlt (by decide) | decide
  · rw [singleKnapCrit?_eq_some_iff]; refine ⟨by decide, by decide, fun k _ hlt => ?_⟩
    fin_cases k <;> exact absurd hlt (by decide)
  · rw [singleKnapCrit?_eq_some_iff]; refine ⟨by decide, by decide, fun k hk hlt => ?_⟩
    fin_cases k <;> first | exact absurd hk (by decide) | exact absurd hlt (by decide) | decide

end Papers.arxiv_2504_15885
