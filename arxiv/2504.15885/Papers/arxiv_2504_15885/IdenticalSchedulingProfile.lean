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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2504_15885.SchedulingPolytope
public import Papers.arxiv_2504_15885.UniformLongestFrac
public import Papers.arxiv_2504_15885.UniformVertexChar
public import Papers.arxiv_2504_15885.UnrelatedSchedulingState

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Multiset.Count
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Geometric Rounding, Count-Vector Profiles, and Equivalent Subproblem Bounds

Formalization in Lean with standard axioms of geometric-grid rounding (`IsBigJob`, `geomRound`,
`geomRoundLoad`), Lemma 10 counterexamples and repaired constant
grid `identRoundedValues`, count-vector `ProfileEquiv`, and Lemma 12
repaired `LB` bounds and `UB` counterexample for $P \parallel C_{\max}$ (`arXiv:2504.15885v3`,
Section 5).

## Formalization Notes

1. **Lemma 10**: Claimed bound fails at $\varepsilon = 1$ ($8$ vs.
   $\ge 9$) and for strictly positive loads at $\varepsilon = 9/10$ ($< 12$ vs. $\ge 15$);
   replaced by `identGridValBound ε = (geomMultCap ε) ^ (geomExpCap ε)`.
2. **Profile cardinality**: Counts lie in $\{0, \dots, m\}$, giving $\le (m + 1)^{f(\varepsilon)}$
   profiles (and $m^{2 f(\varepsilon)}$ for $m \ge 2$).
3. **Lemma 12**: `LB` transfers within $(1+\varepsilon)$, while `UB` fails
   even on identical machines at `ε = 1/20` (`UB₁ = 13/11`, `UB₂ = 12/11`).
-/

public section

namespace Papers.arxiv_2504_15885

open Finset

/-! ### Big vs Small Jobs and Geometric Rounding -/

/-- A job with processing time `p` is big relative to `ε` when `ε ≤ p`. -/
def IsBigJob (ε p : ℝ) : Prop := ε ≤ p
/-- Definitional unfolding of `IsBigJob`. -/
theorem isBigJob_def (ε p : ℝ) : IsBigJob ε p = (ε ≤ p) := by rfl
/-- Characterization of `IsBigJob`. -/
@[simp] theorem isBigJob_iff (ε p : ℝ) : IsBigJob ε p ↔ ε ≤ p := by exact Iff.rfl
/-- A job with processing time `p` is small relative to `ε` when `p < ε`. -/
def IsSmallJob (ε p : ℝ) : Prop := p < ε
/-- Definitional unfolding of `IsSmallJob`. -/
theorem isSmallJob_def (ε p : ℝ) : IsSmallJob ε p = (p < ε) := by rfl
/-- Characterization of `IsSmallJob`. -/
@[simp] theorem isSmallJob_iff (ε p : ℝ) : IsSmallJob ε p ↔ p < ε := by exact Iff.rfl
/-- Negation of `IsBigJob` is equivalent to `IsSmallJob`. -/
theorem not_isBigJob_iff_isSmallJob (ε p : ℝ) : ¬ IsBigJob ε p ↔ IsSmallJob ε p := by
  rw [isBigJob_iff, isSmallJob_iff, not_le]

/-- Geometric rounding operator `sup { ε * (1 + ε)^k | k ∈ ℕ, ε * (1 + ε)^k ≤ x }`. -/
noncomputable def geomRound (ε x : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ k : ℕ, y = ε * (1 + ε) ^ k ∧ y ≤ x }
/-- Definitional unfolding of `geomRound`. -/
theorem geomRound_def (ε x : ℝ) :
    geomRound ε x = sSup { y : ℝ | ∃ k : ℕ, y = ε * (1 + ε) ^ k ∧ y ≤ x } := by rfl

private lemma exists_max_geomExp {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) :
    ∃ k : ℕ, ε * (1 + ε) ^ k ≤ x ∧ x < ε * (1 + ε) ^ (k + 1) := by
  classical
  have hex : ∃ N : ℕ, x < ε * (1 + ε) ^ N :=
    let ⟨N, hN⟩ := pow_unbounded_of_one_lt (x / ε) (by linarith : 1 < 1 + ε)
    ⟨N, by rwa [div_lt_iff₀ hε, mul_comm ((1 + ε) ^ N) ε] at hN⟩
  cases hN₀ : Nat.find hex with
  | zero => have h0 := hN₀ ▸ Nat.find_spec hex; rw [pow_zero, mul_one] at h0; linarith
  | succ k =>
    exact ⟨k, not_lt.mp (Nat.find_min hex (hN₀ ▸ Nat.lt_succ_self k)), hN₀ ▸ Nat.find_spec hex⟩

/-- For `0 < ε` and `ε ≤ x`, `geomRound ε x` is attained at `k` with
`ε * (1 + ε)^k ≤ x < ε * (1 + ε)^(k + 1)`. -/
theorem geomRound_eq_pow_of_le {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) :
    ∃ k : ℕ, geomRound ε x = ε * (1 + ε) ^ k ∧
      ε * (1 + ε) ^ k ≤ x ∧ x < ε * (1 + ε) ^ (k + 1) := by
  obtain ⟨k, hk_le, hk_lt⟩ := exists_max_geomExp hε hx
  let S : Set ℝ := { y : ℝ | ∃ k' : ℕ, y = ε * (1 + ε) ^ k' ∧ y ≤ x }
  have hmem : ε * (1 + ε) ^ k ∈ S := ⟨k, rfl, hk_le⟩
  have hle : ∀ y ∈ S, y ≤ ε * (1 + ε) ^ k := by
    rintro y ⟨k', rfl, hyx⟩; have h1 : 1 < 1 + ε := by linarith
    have hk' : k' < k + 1 := by
      by_contra! hge; linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le hge) hε.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp hk')) hε.le
  rw [geomRound_def]
  exact ⟨k, le_antisymm (csSup_le ⟨_, hmem⟩ hle) (le_csSup ⟨_, hle⟩ hmem), hk_le, hk_lt⟩

/-- For `0 < ε` and `ε ≤ x`, `geomRound ε x` equals `ε * (1 + ε)^k` for some `k : ℕ`. -/
theorem exists_eq_geomRound {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) :
    ∃ k : ℕ, geomRound ε x = ε * (1 + ε) ^ k :=
  let ⟨k, hk, _, _⟩ := geomRound_eq_pow_of_le hε hx; ⟨k, hk⟩
/-- Lower bound `ε ≤ geomRound ε x` when `0 < ε` and `ε ≤ x`. -/
theorem le_geomRound {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) : ε ≤ geomRound ε x :=
  let ⟨_, hk, _, _⟩ := geomRound_eq_pow_of_le hε hx
  hk ▸ le_mul_of_one_le_right hε.le (one_le_pow₀ (by linarith))
/-- Positivity of `geomRound ε x` when `0 < ε` and `ε ≤ x`. -/
theorem geomRound_pos {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) : 0 < geomRound ε x :=
  lt_of_lt_of_le hε (le_geomRound hε hx)
/-- Upper bound `geomRound ε x ≤ x` when `0 < ε` and `ε ≤ x`. -/
theorem geomRound_le {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) : geomRound ε x ≤ x :=
  let ⟨_, hk, hk_le, _⟩ := geomRound_eq_pow_of_le hε hx; hk ▸ hk_le
/-- Multiplicative bound `x ≤ (1 + ε) * geomRound ε x` when `0 < ε` and `ε ≤ x`. -/
theorem le_mul_geomRound {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) :
    x ≤ (1 + ε) * geomRound ε x := by
  obtain ⟨k, hk, _, hk_lt⟩ := geomRound_eq_pow_of_le hε hx
  have hpow : (1 + ε) * (ε * (1 + ε) ^ k) = ε * (1 + ε) ^ (k + 1) := by rw [pow_succ']; ring
  rw [hk]; linarith
/-- Monotonicity of `geomRound ε` on `[ε, ∞)`. -/
theorem geomRound_mono {ε x y : ℝ} (hx : ε ≤ x) (hxy : x ≤ y) :
    geomRound ε x ≤ geomRound ε y := by
  rw [geomRound_def, geomRound_def]
  exact csSup_le_csSup ⟨y, by rintro z ⟨_, rfl, hzy⟩; exact hzy⟩ ⟨ε, 0, by simp, hx⟩
    fun z ⟨k, hzk, hzx⟩ => ⟨k, hzk, hzx.trans hxy⟩

/-- Rounded machine overhead on machine `i` from fixed `(job, machine)` pairs. -/
noncomputable def geomRoundLoad {n m : ℕ} (ε : ℝ) (p : Fin n → ℝ)
    (fixed : List (Fin n × Fin m)) (i : Fin m) : ℝ :=
  (fixed.map fun pair => if pair.2 = i then geomRound ε (p pair.1) else 0).sum
/-- Definitional unfolding of `geomRoundLoad`. -/
theorem geomRoundLoad_def {n m : ℕ} (ε : ℝ) (p : Fin n → ℝ)
    (fixed : List (Fin n × Fin m)) (i : Fin m) : geomRoundLoad ε p fixed i =
    (fixed.map fun pair => if pair.2 = i then geomRound ε (p pair.1) else 0).sum := by rfl
/-- Empty-list simplification for `geomRoundLoad`. -/
@[simp] theorem geomRoundLoad_nil {n m : ℕ} (ε : ℝ) (p : Fin n → ℝ) (i : Fin m) :
    geomRoundLoad ε p [] i = 0 := by rfl
/-- Cons simplification for `geomRoundLoad`. -/
@[simp] theorem geomRoundLoad_cons {n m : ℕ} (ε : ℝ) (p : Fin n → ℝ) (pair : Fin n × Fin m)
    (rest : List (Fin n × Fin m)) (i : Fin m) : geomRoundLoad ε p (pair :: rest) i =
    (if pair.2 = i then geomRound ε (p pair.1) else 0) + geomRoundLoad ε p rest i := by rfl

/-- Exact machine overhead on machine `i` from fixed `(job, machine)` pairs. -/
def exactLoad {n m : ℕ} (p : Fin n → ℝ) (fixed : List (Fin n × Fin m)) (i : Fin m) : ℝ :=
  (fixed.map fun pair => if pair.2 = i then p pair.1 else 0).sum
/-- Definitional unfolding of `exactLoad`. -/
theorem exactLoad_def {n m : ℕ} (p : Fin n → ℝ) (fixed : List (Fin n × Fin m)) (i : Fin m) :
    exactLoad p fixed i = (fixed.map fun pair => if pair.2 = i then p pair.1 else 0).sum := by rfl
/-- Empty-list simplification for `exactLoad`. -/
@[simp] theorem exactLoad_nil {n m : ℕ} (p : Fin n → ℝ) (i : Fin m) :
    exactLoad p [] i = 0 := by rfl
/-- Cons simplification for `exactLoad`. -/
@[simp] theorem exactLoad_cons {n m : ℕ} (p : Fin n → ℝ) (pair : Fin n × Fin m)
    (rest : List (Fin n × Fin m)) (i : Fin m) : exactLoad p (pair :: rest) i =
    (if pair.2 = i then p pair.1 else 0) + exactLoad p rest i := by rfl

/-- Nonnegativity of `geomRoundLoad` when all fixed jobs are big and `0 < ε`. -/
theorem geomRoundLoad_nonneg {n m : ℕ} {ε : ℝ} (hε : 0 < ε) (p : Fin n → ℝ)
    (fixed : List (Fin n × Fin m)) (hbig : ∀ pair ∈ fixed, IsBigJob ε (p pair.1)) (i : Fin m) :
    0 ≤ geomRoundLoad ε p fixed i := List.sum_nonneg fun x hx => by
  obtain ⟨pair, hm, rfl⟩ := List.mem_map.mp hx
  split_ifs; exacts [(geomRound_pos hε (hbig pair hm)).le, le_rfl]

/-- Nonnegativity of `exactLoad` when all fixed job processing times are nonnegative. -/
theorem exactLoad_nonneg {n m : ℕ} (p : Fin n → ℝ) (fixed : List (Fin n × Fin m))
    (hp : ∀ pair ∈ fixed, 0 ≤ p pair.1) (i : Fin m) : 0 ≤ exactLoad p fixed i :=
  List.sum_nonneg fun x hx => by
    obtain ⟨pair, hm, rfl⟩ := List.mem_map.mp hx; split_ifs; exacts [hp pair hm, le_rfl]

/-- Exact overhead lies within `[1, 1 + ε]` times rounded overhead for big jobs (`0 < ε`). -/
theorem geomRoundLoad_le_exactLoad_le_mul {n m : ℕ} {ε : ℝ} (hε : 0 < ε) (p : Fin n → ℝ)
    (fixed : List (Fin n × Fin m)) (hbig : ∀ pair ∈ fixed, IsBigJob ε (p pair.1)) (i : Fin m) :
    geomRoundLoad ε p fixed i ≤ exactLoad p fixed i ∧
      exactLoad p fixed i ≤ (1 + ε) * geomRoundLoad ε p fixed i := by
  induction fixed with
  | nil => simp
  | cons pair rest ih =>
    have hp_big : ε ≤ p pair.1 := (isBigJob_iff _ _).mp (hbig pair List.mem_cons_self)
    obtain ⟨ih1, ih2⟩ := ih fun q hq => hbig q (List.mem_cons_of_mem _ hq)
    rw [geomRoundLoad_cons, exactLoad_cons]; split_ifs
    · exact ⟨add_le_add (geomRound_le hε hp_big) ih1,
        by rw [mul_add]; exact add_le_add (le_mul_geomRound hε hp_big) ih2⟩
    · simp only [zero_add]; exact ⟨ih1, ih2⟩

/-! ### Geometric Grid Set, Repaired Finiteness Bound, and Lemma 10 Counterexamples -/

/-- All possible rounded machine completion times at most `2 * (1 + ε)^2`. -/
def roundedLoadSet (ε : ℝ) : Set ℝ :=
  { t : ℝ | (∃ (k : ℕ) (h : Fin k → ℕ), t = ∑ r : Fin k, ε * (1 + ε) ^ h r) ∧
    t ≤ 2 * (1 + ε) ^ 2 }
/-- Definitional unfolding of `roundedLoadSet`. -/
theorem roundedLoadSet_def (ε : ℝ) : roundedLoadSet ε =
    { t : ℝ | (∃ (k : ℕ) (h : Fin k → ℕ), t = ∑ r : Fin k, ε * (1 + ε) ^ h r) ∧
      t ≤ 2 * (1 + ε) ^ 2 } := by rfl
/-- Membership characterization for `roundedLoadSet`. -/
theorem mem_roundedLoadSet {ε t : ℝ} : t ∈ roundedLoadSet ε ↔
    (∃ (k : ℕ) (h : Fin k → ℕ), t = ∑ r : Fin k, ε * (1 + ε) ^ h r) ∧
    t ≤ 2 * (1 + ε) ^ 2 := by exact Iff.rfl

/-- Subset of strictly positive completion times in `roundedLoadSet ε`. -/
def roundedLoadSetPos (ε : ℝ) : Set ℝ := roundedLoadSet ε ∩ { t : ℝ | 0 < t }
/-- Definitional unfolding of `roundedLoadSetPos`. -/
theorem roundedLoadSetPos_def (ε : ℝ) :
    roundedLoadSetPos ε = roundedLoadSet ε ∩ { t : ℝ | 0 < t } := by rfl
/-- Membership characterization for `roundedLoadSetPos`. -/
@[simp] theorem mem_roundedLoadSetPos {ε t : ℝ} :
    t ∈ roundedLoadSetPos ε ↔ t ∈ roundedLoadSet ε ∧ 0 < t := by exact Iff.rfl

/-- Claimed upper-bound formula `8 * (1 / ε) ^ logb (1 + ε) (2 * (1 + ε)^2 / ε)` from Lemma 10
of the source paper. -/
noncomputable def sourceGridFormula (ε : ℝ) : ℝ :=
  8 * (1 / ε) ^ Real.logb (1 + ε) (2 * (1 + ε) ^ 2 / ε)
/-- Definitional unfolding of `sourceGridFormula`. -/
theorem sourceGridFormula_def (ε : ℝ) :
    sourceGridFormula ε = 8 * (1 / ε) ^ Real.logb (1 + ε) (2 * (1 + ε) ^ 2 / ε) := by rfl

/-- Least exponent `K : ℕ` with `2 * (1 + ε)^2 < ε * (1 + ε)^K` for `ε > 0`, and `0` else. -/
noncomputable def geomExpCap (ε : ℝ) : ℕ :=
  if hε : 0 < ε then Nat.find (p := fun K => 2 * (1 + ε) ^ 2 < ε * (1 + ε) ^ K)
    (let ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 * (1 + ε) ^ 2 / ε) (by linarith : 1 < 1 + ε)
    ⟨K, by rw [div_lt_iff₀ hε, mul_comm ((1 + ε) ^ K) ε] at hK; exact hK⟩)
  else 0
/-- Multiplicity cap `⌊2 * (1 + ε)^2 / ε⌋ + 1` on any single exponent in a machine load. -/
noncomputable def geomMultCap (ε : ℝ) : ℕ := Nat.floor (2 * (1 + ε) ^ 2 / ε) + 1
/-- Definitional unfolding of `geomMultCap`. -/
theorem geomMultCap_def (ε : ℝ) :
    geomMultCap ε = Nat.floor (2 * (1 + ε) ^ 2 / ε) + 1 := by rfl
/-- Explicit finite upper bound `(geomMultCap ε) ^ (geomExpCap ε)` on `roundedLoadSet ε`. -/
noncomputable def identGridValBound (ε : ℝ) : ℕ := (geomMultCap ε) ^ (geomExpCap ε)
/-- Definitional unfolding of `identGridValBound`. -/
theorem identGridValBound_def (ε : ℝ) :
    identGridValBound ε = (geomMultCap ε) ^ (geomExpCap ε) := by rfl
/-- Positivity of `geomMultCap ε`. -/
theorem geomMultCap_pos (ε : ℝ) : 0 < geomMultCap ε := by
  rw [geomMultCap_def]; exact Nat.succ_pos _
/-- Positivity of `identGridValBound ε`. -/
theorem identGridValBound_pos (ε : ℝ) : 0 < identGridValBound ε := by
  rw [identGridValBound_def]; exact pow_pos (geomMultCap_pos ε) _

private lemma lt_mul_pow_geomExpCap {ε : ℝ} (hε : 0 < ε) :
    2 * (1 + ε) ^ 2 < ε * (1 + ε) ^ geomExpCap ε := by
  dsimp only [geomExpCap]; rw [dite_eq_left hε]
  exact @Nat.find_spec (fun K => 2 * (1 + ε) ^ 2 < ε * (1 + ε) ^ K) (Classical.decPred _) _

private lemma lt_geomExpCap_of_mul_pow_le {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : ε * (1 + ε) ^ k ≤ 2 * (1 + ε) ^ 2) : k < geomExpCap ε := by
  by_contra! hge; have h1 : 1 ≤ 1 + ε := by linarith
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hge) hε.le, lt_mul_pow_geomExpCap hε]

/-- Explicit finite enumeration of `roundedLoadSet ε` when `0 < ε` (and `∅` otherwise). -/
noncomputable def identRoundedValues (ε : ℝ) : Finset ℝ :=
  if 0 < ε then
    @Finset.filter ℝ (fun t => t ≤ 2 * (1 + ε) ^ 2) (Classical.decPred _)
      ((Finset.univ : Finset (Fin (geomExpCap ε) → Fin (geomMultCap ε))).image
        fun c => ∑ e : Fin (geomExpCap ε), ((c e).1 : ℝ) * (ε * (1 + ε) ^ e.1))
  else ∅
/-- Definitional unfolding of `identRoundedValues`. -/
theorem identRoundedValues_def (ε : ℝ) : identRoundedValues ε = if 0 < ε then
    @Finset.filter ℝ (fun t => t ≤ 2 * (1 + ε) ^ 2) (Classical.decPred _)
      ((Finset.univ : Finset (Fin (geomExpCap ε) → Fin (geomMultCap ε))).image
        fun c => ∑ e : Fin (geomExpCap ε), ((c e).1 : ℝ) * (ε * (1 + ε) ^ e.1))
  else ∅ := by rfl

private lemma exists_fin_sum_of_list (L : List ℕ) (f : ℕ → ℝ) :
    ∃ (k : ℕ) (h : Fin k → ℕ), (L.map f).sum = ∑ r : Fin k, f (h r) := by
  induction L with
  | nil => exact ⟨0, Fin.elim0, by simp⟩
  | cons a L ih =>
    obtain ⟨k, h, hs⟩ := ih; exact ⟨k + 1, Fin.cons a h, by simp [Fin.sum_univ_succ, hs]⟩

private lemma sum_map_replicate_key {α β : Type*} (l : List α) (count : α → ℕ)
    (key : α → β) (val : β → ℝ) :
    ((l.flatMap fun a => List.replicate (count a) (key a)).map val).sum =
      (l.map fun a => (count a : ℝ) * val (key a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_replicate, nsmul_eq_mul, ih]

/-- Cardinality of `identRoundedValues ε` is at most `identGridValBound ε`. -/
theorem card_identRoundedValues_le (ε : ℝ) :
    (identRoundedValues ε).card ≤ identGridValBound ε := by
  classical
  rw [identRoundedValues_def]; split_ifs
  · exact (Finset.card_filter_le _ _).trans
      (Finset.card_image_le.trans (by simp [identGridValBound_def]))
  · simp

/-- When `0 < ε`, `t ∈ identRoundedValues ε ↔ t ∈ roundedLoadSet ε`. -/
theorem mem_identRoundedValues {ε : ℝ} (hε : 0 < ε) {t : ℝ} :
    t ∈ identRoundedValues ε ↔ t ∈ roundedLoadSet ε := by
  classical
  rw [identRoundedValues_def, ite_eq_left_iff.mpr fun h => absurd hε h]
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, mem_roundedLoadSet]
  constructor
  · rintro ⟨⟨c, rfl⟩, hle⟩
    let L := (List.finRange (geomExpCap ε)).flatMap fun e => List.replicate (c e).1 e.1
    obtain ⟨k, h, hsum⟩ := exists_fin_sum_of_list L (fun e => ε * (1 + ε) ^ e)
    exact ⟨⟨k, h, hsum ▸ by dsimp only [L]; rw [Fin.sum_univ_def, sum_map_replicate_key]⟩, hle⟩
  · rintro ⟨⟨k, h, rfl⟩, hle⟩; refine ⟨?_, hle⟩
    have hexp : ∀ r : Fin k, h r < geomExpCap ε := fun r => lt_geomExpCap_of_mul_pow_le hε
      ((Finset.single_le_sum (fun r' _ => by positivity) (Finset.mem_univ r)).trans hle)
    let count : Fin (geomExpCap ε) → ℕ :=
      fun e => (Finset.univ.filter (fun r : Fin k => h r = e.1)).card
    have hsum_eq : ∑ e : Fin (geomExpCap ε), (count e : ℝ) * (ε * (1 + ε) ^ e.1) =
        ∑ r : Fin k, ε * (1 + ε) ^ h r := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin (geomExpCap ε))))
        (g := fun r : Fin k => (⟨h r, hexp r⟩ : Fin (geomExpCap ε)))
        (fun _ _ => Finset.mem_univ _) (fun r => ε * (1 + ε) ^ h r)]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hs : Finset.univ.filter (fun r : Fin k => (⟨h r, hexp r⟩ : Fin _) = e) =
          Finset.univ.filter (fun r : Fin k => h r = e.1) := by ext r; simp [Fin.ext_iff]
      rw [Finset.sum_congr hs (fun r hr => by rw [(Finset.mem_filter.mp hr).2]),
        Finset.sum_const, nsmul_eq_mul]
    have hmult : ∀ e : Fin (geomExpCap ε), count e < geomMultCap ε := fun e => by
      have hs := Finset.single_le_sum (f := fun e' : Fin (geomExpCap ε) =>
        (count e' : ℝ) * (ε * (1 + ε) ^ e'.1)) (fun _ _ => by positivity) (Finset.mem_univ e)
      have hm : (count e : ℝ) * ε ≤ (count e : ℝ) * (ε * (1 + ε) ^ e.1) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hε.le (one_le_pow₀ (by linarith)))
          (Nat.cast_nonneg _)
      rw [geomMultCap_def]
      exact Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hε).mpr (hm.trans (hs.trans
        (hsum_eq.le.trans hle)))))
    exact ⟨fun e => ⟨count e, hmult e⟩, hsum_eq⟩

/-- When `0 < ε`, `0 ∈ identRoundedValues ε`. -/
theorem zero_mem_identRoundedValues {ε : ℝ} (hε : 0 < ε) : (0 : ℝ) ∈ identRoundedValues ε :=
  (mem_identRoundedValues hε).mpr ⟨⟨0, Fin.elim0, by simp⟩, by positivity⟩
/-- When `0 < ε`, `identRoundedValues ε` has cardinality at least `1`. -/
theorem one_le_card_identRoundedValues {ε : ℝ} (hε : 0 < ε) : 1 ≤ (identRoundedValues ε).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_identRoundedValues hε⟩
/-- Every element of `identRoundedValues ε` is nonnegative when `0 < ε`. -/
theorem nonneg_of_mem_identRoundedValues {ε t : ℝ} (hε : 0 < ε)
    (ht : t ∈ identRoundedValues ε) : 0 ≤ t := by
  rcases (mem_identRoundedValues hε).mp ht with ⟨⟨k, h, rfl⟩, _⟩
  exact Finset.sum_nonneg fun r _ => by positivity
/-- Every element of `identRoundedValues ε` is at most `2 * (1 + ε)^2` when `0 < ε`. -/
theorem le_of_mem_identRoundedValues {ε t : ℝ} (hε : 0 < ε) (ht : t ∈ identRoundedValues ε) :
    t ≤ 2 * (1 + ε) ^ 2 := ((mem_identRoundedValues hε).mp ht).2
/-- When `0 < ε`, `roundedLoadSet ε` is finite. -/
theorem finite_roundedLoadSet {ε : ℝ} (hε : 0 < ε) : (roundedLoadSet ε).Finite :=
  (show roundedLoadSet ε = (identRoundedValues ε : Set ℝ) from
    Set.ext fun _ => (mem_identRoundedValues hε).symm) ▸ Finset.finite_toSet _
/-- Repaired Lemma 10:
`(roundedLoadSet ε).ncard ≤ identGridValBound ε`, strictly independent of `m` and `n`. -/
theorem ncard_roundedLoadSet_le {ε : ℝ} (hε : 0 < ε) :
    (roundedLoadSet ε).ncard ≤ identGridValBound ε := by
  rw [show roundedLoadSet ε = (identRoundedValues ε : Set ℝ) from
    Set.ext fun _ => (mem_identRoundedValues hε).symm, Set.ncard_coe_finset]
  exact card_identRoundedValues_le ε

/-- Any rounded load `geomRoundLoad ε p fixed i ≤ 2 * (1 + ε)^2` of big jobs lies in
`roundedLoadSet ε`. -/
theorem geomRoundLoad_mem_roundedLoadSet {n m : ℕ} {ε : ℝ} (hε : 0 < ε) (p : Fin n → ℝ)
    (fixed : List (Fin n × Fin m)) (hbig : ∀ pair ∈ fixed, IsBigJob ε (p pair.1)) (i : Fin m)
    (hle : geomRoundLoad ε p fixed i ≤ 2 * (1 + ε) ^ 2) :
    geomRoundLoad ε p fixed i ∈ roundedLoadSet ε := by
  refine ⟨?_, hle⟩
  induction fixed with
  | nil => exact ⟨0, Fin.elim0, by simp⟩
  | cons pair rest ih =>
    have hp : ε ≤ p pair.1 := (isBigJob_iff _ _).mp (hbig pair List.mem_cons_self)
    have hrest : ∀ q ∈ rest, IsBigJob ε (p q.1) := fun q hq => hbig q (List.mem_cons_of_mem _ hq)
    rw [geomRoundLoad_cons] at hle ⊢; split_ifs at hle ⊢
    · obtain ⟨kr, hr, hs⟩ := ih hrest (by linarith [(geomRound_pos hε hp).le])
      obtain ⟨k0, hk0⟩ := exists_eq_geomRound hε hp
      exact ⟨kr + 1, Fin.cons k0 hr, by simp [Fin.sum_univ_succ, hk0, hs]⟩
    · rw [zero_add] at hle ⊢; exact ih hrest hle

/-- Any rounded load `geomRoundLoad ε p fixed i ≤ 2 * (1 + ε)^2` of big jobs lies in
`identRoundedValues ε`. -/
theorem geomRoundLoad_mem_identRoundedValues {n m : ℕ} {ε : ℝ} (hε : 0 < ε) (p : Fin n → ℝ)
    (fixed : List (Fin n × Fin m)) (hbig : ∀ pair ∈ fixed, IsBigJob ε (p pair.1)) (i : Fin m)
    (hle : geomRoundLoad ε p fixed i ≤ 2 * (1 + ε) ^ 2) :
    geomRoundLoad ε p fixed i ∈ identRoundedValues ε :=
  (mem_identRoundedValues hε).mpr (geomRoundLoad_mem_roundedLoadSet hε p fixed hbig i hle)

private def cex1Sched : Fin 36 → Fin 9
  | ⟨k, _⟩ => if k < 1 then 1 else if k < 3 then 2 else if k < 6 then 3 else if k < 10 then 4
    else if k < 15 then 5 else if k < 21 then 6 else if k < 28 then 7 else 8

/-- Counterexample 1 to Lemma 10 at `ε = 1`: `sourceGridFormula 1 = 8`,
yet `{0, 1, ..., 8} ⊆ roundedLoadSet 1` (realized by a 9-machine partial schedule). -/
theorem varepsilonGrid_counterexample_one :
    sourceGridFormula 1 = 8 ∧ (∀ a : ℕ, a ≤ 8 → (a : ℝ) ∈ roundedLoadSet 1) ∧
    (∃ (p : Fin 36 → ℝ) (fixed : List (Fin 36 × Fin 9)),
      (∀ j, IsBigJob 1 (p j)) ∧ (fixed.map Prod.fst).Nodup ∧
      (∀ i : Fin 9, geomRoundLoad 1 p fixed i = (i.1 : ℝ)) ∧
      (∀ i : Fin 9, geomRoundLoad 1 p fixed i ∈ roundedLoadSet 1)) ∧
    9 ≤ (roundedLoadSet 1).ncard ∧ sourceGridFormula 1 < ((roundedLoadSet 1).ncard : ℝ) := by
  have ha_mem : ∀ a : ℕ, a ≤ 8 → (a : ℝ) ∈ roundedLoadSet 1 := fun a ha =>
    ⟨⟨a, fun _ => 0, by simp⟩, (by exact_mod_cast ha : (a : ℝ) ≤ 8).trans (by norm_num)⟩
  let p : Fin 36 → ℝ := fun _ => 1
  let fixed : List (Fin 36 × Fin 9) := (List.finRange 36).map fun j => (j, cex1Sched j)
  have hr1 : geomRound 1 1 = 1 :=
    le_antisymm (geomRound_le zero_lt_one le_rfl) (le_geomRound zero_lt_one le_rfl)
  have hload : ∀ i : Fin 9, geomRoundLoad 1 p fixed i = (i.1 : ℝ) := fun i => by
    have hc : (Finset.univ.filter fun j : Fin 36 => cex1Sched j = i).card = i.1 := by
      fin_cases i <;> decide
    rw [geomRoundLoad_def]; simp only [fixed, List.map_map, Function.comp_def, p, hr1]
    rw [← Fin.sum_univ_def, Finset.sum_boole, hc]
  have hcard9 : 9 ≤ (roundedLoadSet 1).ncard := by
    have hS9 : ((Finset.range 9).image (Nat.cast : ℕ → ℝ) : Set ℝ) ⊆ roundedLoadSet 1 := by
      intro t ht; simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at ht
      rcases ht with ⟨a, ha, rfl⟩; exact ha_mem a (Nat.lt_succ_iff.mp ha)
    have hnc := Set.ncard_le_ncard hS9 (finite_roundedLoadSet zero_lt_one)
    rwa [Set.ncard_coe_finset, Finset.card_image_of_injective _ Nat.cast_injective,
      Finset.card_range] at hnc
  have hformula : sourceGridFormula 1 = 8 := by rw [sourceGridFormula_def]; norm_num
  have h9r : (9 : ℝ) ≤ (roundedLoadSet 1).ncard := by exact_mod_cast hcard9
  exact ⟨hformula, ha_mem, ⟨p, fixed, fun _ => (isBigJob_iff _ _).mpr le_rfl,
    by simp [fixed, Function.comp_def, List.nodup_finRange], hload,
    fun i => hload i ▸ ha_mem i.1 (Nat.lt_succ_iff.mp i.2)⟩, hcard9, by linarith⟩

/-- Counterexample 2 to Lemma 10 at `ε = 9 / 10 < 1`: even excluding
`0`, `sourceGridFormula (9 / 10) < 12` whereas `roundedLoadSetPos (9 / 10)` has `≥ 15` values. -/
theorem varepsilonGrid_counterexample_nine_tenths :
    sourceGridFormula (9 / 10) < 12 ∧ 15 ≤ (roundedLoadSetPos (9 / 10)).ncard ∧
    sourceGridFormula (9 / 10) < ((roundedLoadSetPos (9 / 10)).ncard : ℝ) := by
  have hε : (0 : ℝ) < 9 / 10 := by norm_num
  have hsq : ∀ x : ℝ, 0 ≤ x → (x ^ ((7 : ℝ) / 2)) ^ 2 = x ^ (7 : ℕ) := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hlog : Real.logb (19 / 10) (361 / 45) < (7 : ℝ) / 2 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num),
      ← sq_lt_sq₀ (by norm_num) (by positivity : 0 ≤ (19 / 10 : ℝ) ^ ((7 : ℝ) / 2)),
      hsq _ (by norm_num)]; norm_num
  have hrpow : (10 / 9 : ℝ) ^ Real.logb (19 / 10) (361 / 45) < 3 / 2 :=
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 10 / 9) hlog).trans <| by
      rw [← sq_lt_sq₀ (by positivity : 0 ≤ (10 / 9 : ℝ) ^ ((7 : ℝ) / 2)) (by norm_num),
        hsq _ (by norm_num)]; norm_num
  have hformula : sourceGridFormula (9 / 10) < 12 := by
    rw [sourceGridFormula_def, show (1 : ℝ) / (9 / 10) = 10 / 9 by norm_num,
      show (1 : ℝ) + 9 / 10 = 19 / 10 by norm_num,
      show 2 * (19 / 10 : ℝ) ^ 2 / (9 / 10) = 361 / 45 by norm_num]; linarith
  let A : Finset ℝ := (Finset.Icc 1 8).image fun a : ℕ => (a : ℝ) * (9 / 10)
  let B : Finset ℝ := (Finset.range 7).image fun a : ℕ => (a : ℝ) * (9 / 10) + 171 / 100
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hxA hxB => by
    simp only [A, B, Finset.mem_image, Finset.mem_Icc, Finset.mem_range] at hxA hxB
    rcases hxA with ⟨a, _, rfl⟩; rcases hxB with ⟨b, _, hb_eq⟩
    have : 90 * a = 90 * b + 171 := by exact_mod_cast (by linarith : (90 * a : ℝ) = 90 * b + 171)
    omega
  have hAB : ((A ∪ B : Finset ℝ) : Set ℝ) ⊆ roundedLoadSetPos (9 / 10) := by
    intro t ht; rw [Finset.mem_coe, Finset.mem_union] at ht; rw [mem_roundedLoadSetPos]
    rcases ht with htA | htB
    · simp only [A, Finset.mem_image, Finset.mem_Icc] at htA; rcases htA with ⟨a, ⟨h1, h8⟩, rfl⟩
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast h1
      have ha8 : (a : ℝ) ≤ 8 := by exact_mod_cast h8
      exact ⟨⟨⟨a, fun _ => 0, by simp⟩, by linarith⟩, by linarith⟩
    · simp only [B, Finset.mem_image, Finset.mem_range] at htB; rcases htB with ⟨a, ha7, rfl⟩
      have h0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have h6 : (a : ℝ) ≤ 6 := by exact_mod_cast Nat.lt_succ_iff.mp ha7
      refine ⟨⟨⟨a + 1, Fin.cons 1 (fun _ => 0), ?_⟩, by linarith⟩, by linarith⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_one, pow_zero, mul_one,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hcard15 : 15 ≤ (roundedLoadSetPos (9 / 10)).ncard := by
    have hnc := Set.ncard_le_ncard hAB ((finite_roundedLoadSet hε).subset Set.inter_subset_left)
    have hAc : A.card = 8 := by rw [Finset.card_image_of_injective _ fun a b h =>
      Nat.cast_injective (mul_right_cancel₀ (by norm_num) h)]; norm_num
    have hBc : B.card = 7 := by rw [Finset.card_image_of_injective _ fun a b h =>
      Nat.cast_injective (mul_right_cancel₀ (by norm_num) (add_right_cancel h))]; norm_num
    rwa [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, hAc, hBc] at hnc
  have h15r : (15 : ℝ) ≤ (roundedLoadSetPos (9 / 10)).ncard := by exact_mod_cast hcard15
  exact ⟨hformula, hcard15, by linarith⟩

/-! ### Count-Vector Equivalence and Permutation Characterization -/

/-- Count vector `Π_new(load)`: counts machines whose rounded load equals `v.1`. -/
noncomputable def profileCountVec {m : ℕ} (ε : ℝ) (load : Fin m → ℝ)
    (v : identRoundedValues ε) : ℕ :=
  @Finset.card (Fin m)
    (@Finset.filter (Fin m) (fun i => load i = v.1) (Classical.decPred _) Finset.univ)
/-- Definitional unfolding of `profileCountVec`. -/
theorem profileCountVec_def {m : ℕ} (ε : ℝ) (load : Fin m → ℝ) (v : identRoundedValues ε) :
    profileCountVec ε load v = @Finset.card (Fin m)
      (@Finset.filter (Fin m) (fun i => load i = v.1) (Classical.decPred _) Finset.univ) := by
  rfl
/-- Every coordinate of `profileCountVec ε load` is at most `m`. -/
theorem profileCountVec_le {m : ℕ} (ε : ℝ) (load : Fin m → ℝ) (v : identRoundedValues ε) :
    profileCountVec ε load v ≤ m := by
  classical
  rw [profileCountVec_def]
  exact (Finset.card_filter_le (Finset.univ : Finset (Fin m)) _).trans_eq (Finset.card_fin m)

/-- Two machine rounded-load profiles are `ε`-equivalent (`load₁ ≃_ε load₂`) when their count
vectors `profileCountVec ε` coincide coordinate-wise. -/
def ProfileEquiv {m : ℕ} (ε : ℝ) (load₁ load₂ : Fin m → ℝ) : Prop :=
  profileCountVec ε load₁ = profileCountVec ε load₂
/-- Definitional unfolding of `ProfileEquiv`. -/
theorem profileEquiv_def {m : ℕ} (ε : ℝ) (load₁ load₂ : Fin m → ℝ) :
    ProfileEquiv ε load₁ load₂ = (profileCountVec ε load₁ = profileCountVec ε load₂) := by rfl
/-- Characterization of `ProfileEquiv`. -/
@[simp] theorem profileEquiv_iff {m : ℕ} (ε : ℝ) (load₁ load₂ : Fin m → ℝ) :
    ProfileEquiv ε load₁ load₂ ↔ profileCountVec ε load₁ = profileCountVec ε load₂ := by
  exact Iff.rfl
/-- Reflexivity of `ProfileEquiv`. -/
theorem profileEquiv_refl {m : ℕ} (ε : ℝ) (load : Fin m → ℝ) : ProfileEquiv ε load load := by rfl
/-- Symmetry of `ProfileEquiv`. -/
theorem profileEquiv_symm {m : ℕ} {ε : ℝ} {load₁ load₂ : Fin m → ℝ}
    (h : ProfileEquiv ε load₁ load₂) : ProfileEquiv ε load₂ load₁ := h.symm
/-- Transitivity of `ProfileEquiv`. -/
theorem profileEquiv_trans {m : ℕ} {ε : ℝ} {load₁ load₂ load₃ : Fin m → ℝ}
    (h12 : ProfileEquiv ε load₁ load₂) (h23 : ProfileEquiv ε load₂ load₃) :
    ProfileEquiv ε load₁ load₃ := h12.trans h23
/-- `ProfileEquiv` is an equivalence relation on `Fin m → ℝ`. -/
theorem profileEquiv_equivalence {m : ℕ} (ε : ℝ) : Equivalence (ProfileEquiv (m := m) ε) :=
  ⟨profileEquiv_refl ε, profileEquiv_symm, profileEquiv_trans⟩

private lemma multiset_count_map_univ {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Fin m → α) (r : α) :
    Multiset.count r (Multiset.map f Finset.univ.val) =
      (Finset.univ.filter fun i : Fin m => f i = r).card := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1; exact Multiset.filter_congr fun _ _ => eq_comm

/-- For rounded load vectors in `identRoundedValues ε`, `ProfileEquiv` equals multiset
equality. -/
theorem profileEquiv_iff_multiset_map_eq {m : ℕ} {ε : ℝ} {load₁ load₂ : Fin m → ℝ}
    (h₁ : ∀ i, load₁ i ∈ identRoundedValues ε) (h₂ : ∀ i, load₂ i ∈ identRoundedValues ε) :
    ProfileEquiv ε load₁ load₂ ↔
      Multiset.map load₁ Finset.univ.val = Multiset.map load₂ Finset.univ.val := by
  classical
  rw [profileEquiv_iff, Multiset.ext]; constructor
  · intro hcount r; rw [multiset_count_map_univ, multiset_count_map_univ]
    by_cases hr : r ∈ identRoundedValues ε
    · have hc := congr_fun hcount ⟨r, hr⟩
      rw [profileCountVec_def, profileCountVec_def] at hc; exact hc
    · have hf : ∀ f : Fin m → ℝ, (∀ i, f i ∈ identRoundedValues ε) →
          Finset.univ.filter (fun i : Fin m => f i = r) = ∅ := fun f hf =>
        Finset.filter_eq_empty_iff.mpr fun i _ hEq => hr (hEq ▸ hf i)
      rw [hf load₁ h₁, hf load₂ h₂]
  · intro hmult; funext v; have hc := hmult v.1
    rw [multiset_count_map_univ, multiset_count_map_univ] at hc; simp [profileCountVec_def, hc]

/-- Two vectors on `Fin m` induce the same multiset iff they differ by a permutation `π`. -/
theorem multiset_map_eq_iff_exists_perm {α : Type*} {m : ℕ} (load₁ load₂ : Fin m → α) :
    Multiset.map load₁ Finset.univ.val = Multiset.map load₂ Finset.univ.val ↔
      ∃ π : Equiv.Perm (Fin m), ∀ i, load₁ i = load₂ (π i) := by
  classical
  constructor
  · intro hmult
    have hcard : ∀ v : α, Fintype.card { i : Fin m // load₁ i = v } =
        Fintype.card { j : Fin m // load₂ j = v } := fun v => by
      have hc := congrArg (Multiset.count v) hmult
      rw [multiset_count_map_univ, multiset_count_map_univ] at hc; simp [Fintype.card_subtype, hc]
    let em : (Σ v : α, { i : Fin m // load₁ i = v }) ≃
        (Σ v : α, { j : Fin m // load₂ j = v }) :=
      Equiv.sigmaCongrRight fun v => Fintype.equivOfCardEq (hcard v)
    exact ⟨(Equiv.sigmaFiberEquiv load₁).symm.trans (em.trans (Equiv.sigmaFiberEquiv load₂)),
      fun i => (em ⟨load₁ i, ⟨i, rfl⟩⟩).2.2.symm⟩
  · rintro ⟨π, hπ⟩
    have hperm : Multiset.map (π : Fin m → Fin m) Finset.univ.val = Finset.univ.val := by
      have h := congrArg Finset.val (Finset.map_univ_equiv π)
      simp only [Finset.map_val, Equiv.coe_toEmbedding] at h; exact h
    rw [show load₁ = load₂ ∘ π from funext hπ, ← Multiset.map_map, hperm]

/-- Permutation characterization: for rounded load vectors in `identRoundedValues ε`,
`load₁ ≃_ε load₂` iff `load₁ = load₂ ∘ π` for some `π : Equiv.Perm (Fin m)`. -/
theorem profileEquiv_iff_exists_perm {m : ℕ} {ε : ℝ} {load₁ load₂ : Fin m → ℝ}
    (h₁ : ∀ i, load₁ i ∈ identRoundedValues ε) (h₂ : ∀ i, load₂ i ∈ identRoundedValues ε) :
    ProfileEquiv ε load₁ load₂ ↔ ∃ π : Equiv.Perm (Fin m), ∀ i, load₁ i = load₂ (π i) :=
  (profileEquiv_iff_multiset_map_eq h₁ h₂).trans (multiset_map_eq_iff_exists_perm load₁ load₂)

/-- Any machine permutation preserves `ProfileEquiv`. -/
theorem profileEquiv_of_exists_perm {m : ℕ} {ε : ℝ} {load₁ load₂ : Fin m → ℝ}
    (h : ∃ π : Equiv.Perm (Fin m), ∀ i, load₁ i = load₂ (π i)) : ProfileEquiv ε load₁ load₂ := by
  classical
  have hm := (multiset_map_eq_iff_exists_perm load₁ load₂).mpr h
  rw [profileEquiv_iff]; funext v; have hc := congrArg (Multiset.count v.1) hm
  rw [multiset_count_map_univ, multiset_count_map_univ] at hc; simp [profileCountVec_def, hc]

/-- Fixing job `j` on `k` in `fixed₁` and on `π k` in `fixed₂` preserves `ProfileEquiv`. -/
theorem profileEquiv_cons_of_perm {n m : ℕ} {ε : ℝ} {p : Fin n → ℝ}
    {fixed₁ fixed₂ : List (Fin n × Fin m)} {π : Equiv.Perm (Fin m)}
    (hπ : ∀ i, geomRoundLoad ε p fixed₁ i = geomRoundLoad ε p fixed₂ (π i))
    (j : Fin n) (k : Fin m) :
    ProfileEquiv ε (geomRoundLoad ε p ((j, k) :: fixed₁))
      (geomRoundLoad ε p ((j, π k) :: fixed₂)) := by
  refine profileEquiv_of_exists_perm ⟨π, fun i => ?_⟩; simp only [geomRoundLoad_cons]
  by_cases hik : k = i
  · subst hik; simp [hπ k]
  · simp [hik, hπ i]

/-- Inductive branching helper: given `fixed₁ ≃_ε fixed₂` (with rounded loads in
`identRoundedValues ε`) and `(j, k) :: fixed₁`, there exists `l` with
`(j, k) :: fixed₁ ≃_ε (j, l) :: fixed₂`. -/
theorem exists_machine_profileEquiv_cons {n m : ℕ} {ε : ℝ} {p : Fin n → ℝ}
    {fixed₁ fixed₂ : List (Fin n × Fin m)}
    (h₁ : ∀ i, geomRoundLoad ε p fixed₁ i ∈ identRoundedValues ε)
    (h₂ : ∀ i, geomRoundLoad ε p fixed₂ i ∈ identRoundedValues ε)
    (hequiv : ProfileEquiv ε (geomRoundLoad ε p fixed₁) (geomRoundLoad ε p fixed₂))
    (j : Fin n) (k : Fin m) : ∃ l : Fin m,
      ProfileEquiv ε (geomRoundLoad ε p ((j, k) :: fixed₁))
        (geomRoundLoad ε p ((j, l) :: fixed₂)) :=
  let ⟨π, hπ⟩ := (profileEquiv_iff_exists_perm h₁ h₂).mp hequiv
  ⟨π k, profileEquiv_cons_of_perm hπ j k⟩

private noncomputable def profileCountFinVec {m : ℕ} (ε : ℝ) (load : Fin m → ℝ) :
    identRoundedValues ε → Fin (m + 1) :=
  fun v => ⟨profileCountVec ε load v, Nat.lt_succ_of_le (profileCountVec_le ε load v)⟩

/-- Any finite set `S` with pairwise non-`ProfileEquiv` rounded load vectors has cardinality at
most `(m + 1) ^ (identRoundedValues ε).card`. -/
theorem card_non_profileEquiv_le {α : Type*} {m : ℕ} {ε : ℝ}
    (S : Finset α) (loadOf : α → Fin m → ℝ)
    (hpw : Set.Pairwise (S : Set α) (fun u v => ¬ ProfileEquiv ε (loadOf u) (loadOf v))) :
    S.card ≤ (m + 1) ^ (identRoundedValues ε).card := by
  classical
  let f : α → (identRoundedValues ε → Fin (m + 1)) := fun u => profileCountFinVec ε (loadOf u)
  have hinj : Set.InjOn f (S : Set α) := fun u hu v hv hfeq => by
    by_contra hne; exact hpw hu hv hne ((profileEquiv_iff _ _ _).mpr
      (funext fun w => congrArg Fin.val (congr_fun hfeq w)))
  simpa using Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj

/-- For `2 ≤ m`, any finite set `S` with pairwise non-`ProfileEquiv` rounded load vectors has
cardinality at most `m ^ (2 * (identRoundedValues ε).card)`. -/
theorem card_non_profileEquiv_le_pow_two {α : Type*} {m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (S : Finset α) (loadOf : α → Fin m → ℝ)
    (hpw : Set.Pairwise (S : Set α) (fun u v => ¬ ProfileEquiv ε (loadOf u) (loadOf v))) :
    S.card ≤ m ^ (2 * (identRoundedValues ε).card) := by
  have hpow := Nat.pow_le_pow_left (show m + 1 ≤ m ^ 2 by nlinarith) (identRoundedValues ε).card
  rw [← pow_mul] at hpow; exact (card_non_profileEquiv_le S loadOf hpw).trans hpow

/-! ### Continuous Subproblem LP Thresholds and Lemma 12 -/

/-- Continuous minimal feasible makespan threshold `inf { T | partialLPMS P t T is nonempty }`. -/
noncomputable def subproblemRealLB {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) : ℝ :=
  sInf { T : ℝ | (partialLPMS P t T).Nonempty }
/-- Definitional unfolding of `subproblemRealLB`. -/
theorem subproblemRealLB_def {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) :
    subproblemRealLB P t = sInf { T : ℝ | (partialLPMS P t T).Nonempty } := by rfl

/-- Unpruned continuous minimal feasible makespan threshold
`inf { T | unprunedLPMS P t T is nonempty }`. -/
noncomputable def subproblemUnprunedRealLB {n m : ℕ} (P : Fin n → Fin m → ℝ)
    (t : Fin m → ℝ) : ℝ :=
  sInf { T : ℝ | (unprunedLPMS P t T).Nonempty }
/-- Definitional unfolding of `subproblemUnprunedRealLB`. -/
theorem subproblemUnprunedRealLB_def {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) :
    subproblemUnprunedRealLB P t = sInf { T : ℝ | (unprunedLPMS P t T).Nonempty } := by rfl

private lemma zero_le_of_unprunedLPMS {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) {T : ℝ}
    (hT : (unprunedLPMS P t T).Nonempty) : 0 ≤ T := by
  obtain ⟨x, hx⟩ := hT; rw [mem_unprunedLPMS] at hx; let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  have hsum : 0 ≤ ∑ j : Fin n, P j i₀ * x j i₀ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hP j i₀) (hx.1 j i₀)
  linarith [ht i₀, hx.2.2 i₀]

private lemma bddBelow_partialLPMS_nonempty {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) :
    BddBelow { T : ℝ | (partialLPMS P t T).Nonempty } :=
  ⟨0, fun T ⟨x, hx⟩ =>
    zero_le_of_unprunedLPMS hP ht ⟨x, partialLPMS_subset_unprunedLPMS P t T hx⟩⟩

private lemma bddBelow_unprunedLPMS_nonempty {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) :
    BddBelow { T : ℝ | (unprunedLPMS P t T).Nonempty } :=
  ⟨0, fun _ hT => zero_le_of_unprunedLPMS hP ht hT⟩

private lemma nonempty_partialLPMS_set_of_neZero {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) :
    { T : ℝ | (partialLPMS P t T).Nonempty }.Nonempty :=
  let σ : Schedule n m := fun _ => ⟨0, NeZero.pos m⟩
  ⟨makespan P t σ, scheduleToLP σ, scheduleToLP_mem_partialLPMS hP ht le_rfl⟩

private lemma nonempty_unprunedLPMS_set_of_neZero {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) :
    { T : ℝ | (unprunedLPMS P t T).Nonempty }.Nonempty :=
  let ⟨T, x, hx⟩ := nonempty_partialLPMS_set_of_neZero hP ht
  ⟨T, x, partialLPMS_subset_unprunedLPMS P t T hx⟩

/-- Nonnegativity of `subproblemRealLB` when `m > 0`, `P ≥ 0`, and `t ≥ 0`. -/
theorem subproblemRealLB_nonneg {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) : 0 ≤ subproblemRealLB P t :=
  le_csInf (nonempty_partialLPMS_set_of_neZero hP ht) fun T ⟨x, hx⟩ =>
    zero_le_of_unprunedLPMS hP ht ⟨x, partialLPMS_subset_unprunedLPMS P t T hx⟩
/-- Nonnegativity of `subproblemUnprunedRealLB` when `m > 0`, `P ≥ 0`, and `t ≥ 0`. -/
theorem subproblemUnprunedRealLB_nonneg {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) :
    0 ≤ subproblemUnprunedRealLB P t :=
  le_csInf (nonempty_unprunedLPMS_set_of_neZero hP ht) fun _ => zero_le_of_unprunedLPMS hP ht
/-- Any feasible threshold `T` for `partialLPMS P t T` bounds `subproblemRealLB P t ≤ T`. -/
theorem subproblemRealLB_le_of_nonempty {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) {T : ℝ}
    (hne : (partialLPMS P t T).Nonempty) : subproblemRealLB P t ≤ T :=
  csInf_le (bddBelow_partialLPMS_nonempty hP ht) hne
/-- Any feasible threshold `T` for `unprunedLPMS P t T` bounds
`subproblemUnprunedRealLB P t ≤ T`. -/
theorem subproblemUnprunedRealLB_le_of_nonempty {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) {T : ℝ}
    (hne : (unprunedLPMS P t T).Nonempty) : subproblemUnprunedRealLB P t ≤ T :=
  csInf_le (bddBelow_unprunedLPMS_nonempty hP ht) hne
/-- The unpruned continuous LP optimum is at most the pruned continuous LP threshold. -/
theorem subproblemUnprunedRealLB_le_subproblemRealLB {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) :
    subproblemUnprunedRealLB P t ≤ subproblemRealLB P t :=
  le_csInf (nonempty_partialLPMS_set_of_neZero hP ht) fun T ⟨x, hx⟩ =>
    csInf_le (bddBelow_unprunedLPMS_nonempty hP ht) ⟨x, partialLPMS_subset_unprunedLPMS P t T hx⟩
/-- Every schedule `σ` satisfies `subproblemRealLB P t ≤ makespan P t σ`. -/
theorem subproblemRealLB_le_of_schedule {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) (σ : Schedule n m) :
    subproblemRealLB P t ≤ makespan P t σ :=
  subproblemRealLB_le_of_nonempty hP ht
    ⟨scheduleToLP σ, scheduleToLP_mem_partialLPMS hP ht le_rfl⟩

/-- Compactness attainment: `partialLPMS P t (subproblemRealLB P t)` is nonempty when `m > 0`,
`P ≥ 0`, and `t ≥ 0`. -/
theorem nonempty_partialLPMS_subproblemRealLB {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) :
    (partialLPMS P t (subproblemRealLB P t)).Nonempty := by
  classical
  let T₀ := subproblemRealLB P t
  have hT₀ : 0 ≤ T₀ := subproblemRealLB_nonneg hP ht
  let A := Finset.univ.filter fun q : Fin n × Fin m => T₀ < P q.1 q.2
  let δ : ℝ := if hA : A.Nonempty then (A.inf' hA (fun q => P q.1 q.2) - T₀) / 2 else 1
  have hδ : 0 < δ := by
    dsimp only [δ]; split_ifs with hA
    · have hgt : T₀ < A.inf' hA (fun q => P q.1 q.2) :=
        (Finset.lt_inf'_iff hA).mpr fun q hq => (Finset.mem_filter.mp hq).2
      linarith
    · exact zero_lt_one
  have hprune : ∀ {T : ℝ}, T < T₀ + δ → ∀ j i, P j i > T₀ → P j i > T := fun hT j i hgt => by
    have hm : (j, i) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
    have hinf := Finset.inf'_le (fun q : Fin n × Fin m => P q.1 q.2) hm
    have hδeq : δ = (A.inf' ⟨(j, i), hm⟩ (fun q => P q.1 q.2) - T₀) / 2 :=
      by dsimp only [δ]; exact dite_eq_left ⟨(j, i), hm⟩
    linarith
  let P_zero : Fin n → Fin m → ℝ := fun j i => if P j i > T₀ then T₀ + 1 else 0
  let D : Set (Fin n → Fin m → ℝ) := partialLPMS P_zero 0 T₀
  have mem_D : ∀ {T : ℝ} {x : Fin n → Fin m → ℝ},
      T < T₀ + δ → x ∈ partialLPMS P t T → x ∈ D := fun {T x} hT hx => by
    rw [mem_partialLPMS]; refine ⟨hx.1, fun j i hP0 => ?_, hx.2.2.1, fun i => ?_⟩
    · have hgt : P j i > T₀ := by
        by_contra hng; simp only [P_zero, hng, ↓reduceIte] at hP0; linarith
      exact hx.2.1 j i (hprune hT j i hgt)
    · have hsum0 : ∑ j : Fin n, P_zero j i * x j i = 0 := Finset.sum_eq_zero fun j _ => by
        dsimp only [P_zero]; split_ifs with hgt
        · rw [hx.2.1 j i (hprune hT j i hgt), mul_zero]
        · rw [zero_mul]
      rw [Pi.zero_apply, zero_add, hsum0]; exact hT₀
  obtain ⟨T₁, ⟨x₁, hx₁⟩, hT₁⟩ := exists_lt_of_csInf_lt
    (nonempty_partialLPMS_set_of_neZero hP ht) (by change T₀ < T₀ + δ; linarith)
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, NeZero.pos m⟩, Finset.mem_univ _⟩
  let f : (Fin n → Fin m → ℝ) → ℝ :=
    fun x => Finset.univ.sup' hne (fun i => fracCompletion P t x i)
  have hf_cont : Continuous f :=
    (show f = Finset.univ.sup' hne (fun i x => fracCompletion P t x i) from funext fun x =>
      (Finset.sup'_apply hne (fun i x => fracCompletion P t x i) x).symm) ▸
    Continuous.finset_sup' _ fun i _ => continuous_const.add
      (continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul ((continuous_apply i).comp (continuous_apply j)))
  obtain ⟨xStar, hxStar_D, hxStar_min⟩ :=
    (isCompact_partialLPMS P_zero 0 T₀).exists_isMinOn ⟨x₁, mem_D hT₁ hx₁⟩ hf_cont.continuousOn
  have hfx_le : f xStar ≤ T₀ := by
    by_contra! hgt
    obtain ⟨T₂, ⟨x₂, hx₂⟩, hT₂⟩ := exists_lt_of_csInf_lt
      (nonempty_partialLPMS_set_of_neZero hP ht)
      (by change T₀ < T₀ + min δ (f xStar - T₀); linarith [lt_min hδ (sub_pos.mpr hgt)])
    have hfx₂ : f x₂ ≤ T₂ := Finset.sup'_le _ _ fun i _ => hx₂.2.2.2 i
    have hmin : f xStar ≤ f x₂ := hxStar_min
      (mem_D (hT₂.trans_le (by linarith [min_le_left δ (f xStar - T₀)])) hx₂)
    linarith [min_le_right δ (f xStar - T₀)]
  refine ⟨xStar, hxStar_D.1, fun j i hgt => hxStar_D.2.1 j i ?_, hxStar_D.2.2.1, fun i => ?_⟩
  · dsimp only [P_zero]; rw [ite_eq_left_iff.mpr fun h => absurd hgt h]; linarith
  · exact (Finset.le_sup' (fun i => fracCompletion P t xStar i) (Finset.mem_univ i)).trans hfx_le

private lemma perm_machine_load_le {n m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {p_rem : Fin n → ℝ} (hp_rem : ∀ j, 0 ≤ p_rem j)
    {P_rem : Fin n → Fin m → ℝ} (hP : ∀ j i, P_rem j i = p_rem j)
    {t₁ t₂ : Fin m → ℝ} (π : Equiv.Perm (Fin m)) (hperm : ∀ i, t₂ (π i) ≤ (1 + ε) * t₁ i)
    {x : Fin n → Fin m → ℝ} (hx1 : ∀ j i, 0 ≤ x j i)
    {T : ℝ} (hx2 : ∀ i, t₁ i + ∑ j, P_rem j i * x j i ≤ T) (i' : Fin m) :
    t₂ i' + ∑ j, P_rem j i' * x j (π.symm i') ≤ (1 + ε) * T := by
  let i := π.symm i'
  have hload : ∑ j, P_rem j i' * x j i = ∑ j, P_rem j i * x j i :=
    Finset.sum_congr rfl fun j _ => by rw [hP j i', hP j i]
  have hmul := mul_le_mul_of_nonneg_left (hx2 i) (by linarith : 0 ≤ 1 + ε)
  have hsum : 0 ≤ ∑ j, P_rem j i * x j i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hP j i ▸ hp_rem j) (hx1 j i)
  have h1 := π.apply_symm_apply i' ▸ hperm i; nlinarith

private lemma identLP_symm_mul_of_profileEquiv {n₀ n m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {p : Fin n₀ → ℝ} {fixed₁ fixed₂ : List (Fin n₀ × Fin m)}
    (hbig₁ : ∀ pair ∈ fixed₁, IsBigJob ε (p pair.1))
    (hbig₂ : ∀ pair ∈ fixed₂, IsBigJob ε (p pair.1))
    (hbound₁ : ∀ i, geomRoundLoad ε p fixed₁ i ≤ 2 * (1 + ε) ^ 2)
    (hbound₂ : ∀ i, geomRoundLoad ε p fixed₂ i ≤ 2 * (1 + ε) ^ 2)
    (hequiv : ProfileEquiv ε (geomRoundLoad ε p fixed₁) (geomRoundLoad ε p fixed₂))
    {S : (Fin m → ℝ) → ℝ → Set (Fin n → Fin m → ℝ)}
    (hne : ∀ t, (∀ i, 0 ≤ t i) → { T | (S t T).Nonempty }.Nonempty)
    (hbdd : ∀ t, (∀ i, 0 ≤ t i) → BddBelow { T | (S t T).Nonempty })
    (hscale : ∀ (t₁ t₂ : Fin m → ℝ) (π : Equiv.Perm (Fin m)), (∀ i, 0 ≤ t₁ i) →
      (∀ i, t₂ (π i) ≤ (1 + ε) * t₁ i) →
      ∀ T, (S t₁ T).Nonempty → (S t₂ ((1 + ε) * T)).Nonempty) :
    sInf { T | (S (exactLoad p fixed₂) T).Nonempty } ≤
      (1 + ε) * sInf { T | (S (exactLoad p fixed₁) T).Nonempty } ∧
    sInf { T | (S (exactLoad p fixed₁) T).Nonempty } ≤
      (1 + ε) * sInf { T | (S (exactLoad p fixed₂) T).Nonempty } := by
  obtain ⟨π, hπ⟩ := (profileEquiv_iff_exists_perm
    (fun i => geomRoundLoad_mem_identRoundedValues hε p fixed₁ hbig₁ i (hbound₁ i))
    (fun i => geomRoundLoad_mem_identRoundedValues hε p fixed₂ hbig₂ i (hbound₂ i))).mp hequiv
  have hπ₂₁ : ∀ i, exactLoad p fixed₂ (π i) ≤ (1 + ε) * exactLoad p fixed₁ i := fun i => by
    have hl1 := (geomRoundLoad_le_exactLoad_le_mul hε p fixed₁ hbig₁ i).1
    have hr2 := (geomRoundLoad_le_exactLoad_le_mul hε p fixed₂ hbig₂ (π i)).2
    rw [← hπ i] at hr2; exact hr2.trans (mul_le_mul_of_nonneg_left hl1 (by linarith))
  have hπ₁₂ : ∀ i, exactLoad p fixed₁ (π.symm i) ≤ (1 + ε) * exactLoad p fixed₂ i := fun i => by
    have hr1 := (geomRoundLoad_le_exactLoad_le_mul hε p fixed₁ hbig₁ (π.symm i)).2
    have hl2 := (geomRoundLoad_le_exactLoad_le_mul hε p fixed₂ hbig₂ i).1
    have hp := hπ (π.symm i); rw [π.apply_symm_apply] at hp
    rw [hp] at hr1; exact hr1.trans (mul_le_mul_of_nonneg_left hl2 (by linarith))
  have ht₁ := exactLoad_nonneg p fixed₁ fun pair hp => hε.le.trans (hbig₁ pair hp)
  have ht₂ := exactLoad_nonneg p fixed₂ fun pair hp => hε.le.trans (hbig₂ pair hp)
  have hpos : 0 < 1 + ε := by linarith
  exact ⟨(div_le_iff₀' hpos).mp (le_csInf (hne _ ht₁) fun T hT =>
      (div_le_iff₀' hpos).mpr (csInf_le (hbdd _ ht₂) (hscale _ _ π ht₁ hπ₂₁ T hT))),
    (div_le_iff₀' hpos).mp (le_csInf (hne _ ht₂) fun T hT =>
      (div_le_iff₀' hpos).mpr (csInf_le (hbdd _ ht₁) (hscale _ _ π.symm ht₂ hπ₁₂ T hT)))⟩

/-- Repaired Lemma 12 for `partialLPMS` real thresholds: when two partial
schedules of big jobs have `ε`-equivalent rounded profiles, their subproblem LP thresholds on any
identical-machine remaining jobs `P_rem` lie within a multiplicative factor of `1 + ε`. -/
theorem subproblemRealLB_le_mul_of_profileEquiv {n₀ n m : ℕ} [NeZero m]
    {ε : ℝ} (hε : 0 < ε) {p : Fin n₀ → ℝ} {fixed₁ fixed₂ : List (Fin n₀ × Fin m)}
    (hbig₁ : ∀ pair ∈ fixed₁, IsBigJob ε (p pair.1))
    (hbig₂ : ∀ pair ∈ fixed₂, IsBigJob ε (p pair.1))
    (hbound₁ : ∀ i, geomRoundLoad ε p fixed₁ i ≤ 2 * (1 + ε) ^ 2)
    (hbound₂ : ∀ i, geomRoundLoad ε p fixed₂ i ≤ 2 * (1 + ε) ^ 2)
    (hequiv : ProfileEquiv ε (geomRoundLoad ε p fixed₁) (geomRoundLoad ε p fixed₂))
    {p_rem : Fin n → ℝ} (hp_rem : ∀ j, 0 ≤ p_rem j)
    {P_rem : Fin n → Fin m → ℝ} (hP_ident : ∀ j i, P_rem j i = p_rem j) :
    subproblemRealLB P_rem (exactLoad p fixed₂) ≤
      (1 + ε) * subproblemRealLB P_rem (exactLoad p fixed₁) ∧
    subproblemRealLB P_rem (exactLoad p fixed₁) ≤
      (1 + ε) * subproblemRealLB P_rem (exactLoad p fixed₂) := by
  have hP_nn : ∀ j i, 0 ≤ P_rem j i := fun j i => hP_ident j i ▸ hp_rem j
  refine identLP_symm_mul_of_profileEquiv hε hbig₁ hbig₂ hbound₁ hbound₂ hequiv
    (fun _ => nonempty_partialLPMS_set_of_neZero hP_nn)
    (fun _ => bddBelow_partialLPMS_nonempty hP_nn)
    fun t₁ t₂ π ht₁ hperm T ⟨x, hx⟩ => ?_
  have hT := zero_le_of_unprunedLPMS hP_nn ht₁
    ⟨x, partialLPMS_subset_unprunedLPMS P_rem t₁ T hx⟩
  refine ⟨fun j i' => x j (π.symm i'), fun j i' => hx.1 j (π.symm i'), fun j i' hgt => ?_,
    fun j => (Equiv.sum_comp π.symm (x j)).trans (hx.2.2.1 j),
    perm_machine_load_le hε.le hp_rem hP_ident π hperm hx.1 hx.2.2.2⟩
  have hT_le : T ≤ (1 + ε) * T := le_mul_of_one_le_left hT (by linarith)
  exact hx.2.1 j (π.symm i') (by rw [hP_ident j (π.symm i'), ← hP_ident j i']; linarith)

/-- Repaired Lemma 12 for `unprunedLPMS` continuous LP optima. -/
theorem subproblemUnprunedRealLB_le_mul_of_profileEquiv {n₀ n m : ℕ} [NeZero m]
    {ε : ℝ} (hε : 0 < ε) {p : Fin n₀ → ℝ} {fixed₁ fixed₂ : List (Fin n₀ × Fin m)}
    (hbig₁ : ∀ pair ∈ fixed₁, IsBigJob ε (p pair.1))
    (hbig₂ : ∀ pair ∈ fixed₂, IsBigJob ε (p pair.1))
    (hbound₁ : ∀ i, geomRoundLoad ε p fixed₁ i ≤ 2 * (1 + ε) ^ 2)
    (hbound₂ : ∀ i, geomRoundLoad ε p fixed₂ i ≤ 2 * (1 + ε) ^ 2)
    (hequiv : ProfileEquiv ε (geomRoundLoad ε p fixed₁) (geomRoundLoad ε p fixed₂))
    {p_rem : Fin n → ℝ} (hp_rem : ∀ j, 0 ≤ p_rem j)
    {P_rem : Fin n → Fin m → ℝ} (hP_ident : ∀ j i, P_rem j i = p_rem j) :
    subproblemUnprunedRealLB P_rem (exactLoad p fixed₂) ≤
      (1 + ε) * subproblemUnprunedRealLB P_rem (exactLoad p fixed₁) ∧
    subproblemUnprunedRealLB P_rem (exactLoad p fixed₁) ≤
      (1 + ε) * subproblemUnprunedRealLB P_rem (exactLoad p fixed₂) := by
  have hP_nn : ∀ j i, 0 ≤ P_rem j i := fun j i => hP_ident j i ▸ hp_rem j
  refine identLP_symm_mul_of_profileEquiv hε hbig₁ hbig₂ hbound₁ hbound₂ hequiv
    (fun _ => nonempty_unprunedLPMS_set_of_neZero hP_nn)
    (fun _ => bddBelow_unprunedLPMS_nonempty hP_nn)
    fun t₁ t₂ π _ hperm T ⟨x, hx⟩ => ?_
  rw [mem_unprunedLPMS] at hx
  exact ⟨fun j i' => x j (π.symm i'), mem_unprunedLPMS.mpr
    ⟨fun j i' => hx.1 j (π.symm i'), fun j => (Equiv.sum_comp π.symm (x j)).trans (hx.2.1 j),
      perm_machine_load_le hε.le hp_rem hP_ident π hperm hx.1 hx.2.2⟩⟩

private lemma cex_makespan_fin2 {n : ℕ} (P : Fin n → Fin 2 → ℝ) (σ : Schedule n 2)
    {a b : ℝ} (ha : machineLoad P 0 σ 0 = a) (hb : machineLoad P 0 σ 1 = b) :
    makespan P 0 σ = max a b := by
  rw [makespan_def]; split_ifs with hm
  · refine le_antisymm (Finset.sup'_le _ _ fun i _ => by
      fin_cases i; exacts [ha.le.trans (le_max_left a b), hb.le.trans (le_max_right a b)])
      (max_le (ha ▸ Finset.le_sup' (machineLoad P 0 σ) (Finset.mem_univ (0 : Fin 2)))
        (hb ▸ Finset.le_sup' (machineLoad P 0 σ) (Finset.mem_univ (1 : Fin 2))))
  · exact absurd (by norm_num) hm

private lemma ident_total_load_le {n m : ℕ} {q : Fin n → ℝ} {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, P j i = q j) {t : Fin m → ℝ} {T : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : x ∈ partialLPMS P t T) : (∑ i, t i) + ∑ j, q j ≤ (m : ℝ) * T := by
  have h1 : ∑ i : Fin m, (t i + ∑ j : Fin n, P j i * x j i) ≤ ∑ _i : Fin m, T :=
    Finset.sum_le_sum fun i _ => hx.2.2.2 i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
  have h2 : ∑ i : Fin m, ∑ j : Fin n, P j i * x j i = ∑ j : Fin n, q j := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [hP j, ← Finset.mul_sum, hx.2.2.1 j, mul_one]
  linarith

private lemma cex_root_real_lb :
    let pNat : Fin 5 → ℝ := ![6, 6, 4, 3, 3]
    let P_nat := uniformMatrix pNat ![1, 1]
    subproblemRealLB P_nat 0 = 11 := by
  intro pNat P_nat
  have hP_nn : ∀ j i, 0 ≤ P_nat j i := fun j i => by
    fin_cases j <;> fin_cases i <;> norm_num [P_nat, uniformMatrix_apply, pNat]
  refine le_antisymm (subproblemRealLB_le_of_nonempty hP_nn (fun _ => le_rfl)
    ⟨![![1, 0], ![0, 1], ![1, 0], ![0, 1], ![1 / 3, 2 / 3]], ?_⟩) ?_
  · rw [mem_partialLPMS]; refine ⟨?_, ?_, ?_, ?_⟩
    · intro j i; fin_cases j <;> fin_cases i <;> norm_num
    · intro j i hgt; fin_cases j <;> fin_cases i <;>
        exact absurd hgt (by norm_num [P_nat, uniformMatrix_apply, pNat])
    · intro j; fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num)
    · intro i; fin_cases i <;>
        (simp only [Fin.sum_univ_five, P_nat, uniformMatrix_apply, pNat]; norm_num)
  · rw [subproblemRealLB_def]
    refine le_csInf (nonempty_partialLPMS_set_of_neZero hP_nn (fun _ => le_rfl)) ?_
    rintro T ⟨x, hx⟩
    have htot := ident_total_load_le (q := pNat) (fun j i => by
      fin_cases i <;> simp [P_nat, uniformMatrix_apply]) hx
    have hsumq : ∑ j : Fin 5, pNat j = 22 := by simp [Fin.sum_univ_five, pNat]; norm_num
    simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add, hsumq] at htot
    norm_num at htot; linarith

/-- Explicit counterexample to the `UB` inequality in Lemma 12: on
`pNat = ![6, 6, 4, 3, 3]`, `s = ![1, 1]`, `T'_0 = 11`, `ε = 1 / 20`, two depth-2 nodes
`u = [(1, 1), (0, 0)]` and `v = [(1, 0), (0, 1)]` with `u ≃_ε v` and exact continuous LP minimum
`subproblemRealLB P_rem t_u = 1 < 12 / 11 = optMakespan P_full 0` admit extreme point `x*` at
`T' = 1` with two valid rounded extensions `σ₁` (consistent with `u`, makespan `13 / 11`) and `σ₂`
(consistent with `v`, makespan `12 / 11`), violating `UB₁ ≤ (1 + 1 / 20) * UB₂`. -/
theorem equal_lb_ub_counterexample :
    let pNat : Fin 5 → ℝ := ![6, 6, 4, 3, 3]
    let p : Fin 5 → ℝ := fun j => pNat j / 11
    let P_full := uniformMatrix p ![1, 1]
    let u : List (Fin 5 × Fin 2) := [(1, 1), (0, 0)]
    let v : List (Fin 5 × Fin 2) := [(1, 0), (0, 1)]
    let fixed : Finset (Fin 5) := {0, 1}
    let P_rem : Fin 5 → Fin 2 → ℝ := fun j i => if j = 0 ∨ j = 1 then 0 else P_full j i
    let t_u := exactLoad p u
    let xStar : Fin 5 → Fin 2 → ℝ :=
      ![![1, 0], ![0, 1], ![1, 0], ![0, 1], ![1 / 3, 2 / 3]]
    let φ₁ : Fin 5 → Fin 2 := fun _ => 0
    let φ₂ : Fin 5 → Fin 2 := fun _ => 1
    let σ₁ : Schedule 5 2 := ![0, 1, 0, 1, 0]
    let σ₂ : Schedule 5 2 := ![1, 0, 0, 1, 1]
    (∀ j, IsBigJob (1 / 20) (p j)) ∧
    (subproblemRealLB (uniformMatrix pNat ![1, 1]) 0 = 11 ∧ optMakespan P_full 0 = 12 / 11) ∧
    (exactLoad p u = exactLoad p v ∧
      ProfileEquiv (1 / 20) (geomRoundLoad (1 / 20) p u) (geomRoundLoad (1 / 20) p v)) ∧
    (subproblemRealLB P_rem t_u = 1 ∧ subproblemRealLB P_rem t_u < optMakespan P_full 0) ∧
    xStar ∈ Set.extremePoints ℝ (partialLPMS P_rem t_u 1) ∧
    (Set.InjOn φ₁ (fracJobs xStar) ∧
      ∀ j ∈ fracJobs xStar, 0 < xStar j (φ₁ j) ∧ xStar j (φ₁ j) < 1) ∧
    (Set.InjOn φ₂ (fracJobs xStar) ∧
      ∀ j ∈ fracJobs xStar, 0 < xStar j (φ₂ j) ∧ xStar j (φ₂ j) < 1) ∧
    (ConsistentWith σ₁ u ∧ ConsistentWith σ₂ v) ∧
    (∀ j, j ∉ fixed → j ∉ fracJobs xStar → ∀ i, xStar j i = 1 → σ₁ j = i ∧ σ₂ j = i) ∧
    (∀ j ∈ fracJobs xStar, σ₁ j = φ₁ j ∧ σ₂ j = φ₂ j) ∧
    makespan P_full 0 σ₁ = 13 / 11 ∧ makespan P_full 0 σ₂ = 12 / 11 ∧
    (1 + 1 / 20 : ℝ) * makespan P_full 0 σ₂ < makespan P_full 0 σ₁ := by
  intro pNat p P_full u v fixed P_rem t_u xStar φ₁ φ₂ σ₁ σ₂
  have hbig : ∀ j, IsBigJob (1 / 20) (p j) := fun j => by
    rw [isBigJob_iff]; fin_cases j <;> (dsimp only [p, pNat]; norm_num)
  have ht_eq : exactLoad p u = exactLoad p v := by
    ext i; fin_cases i <;> simp [u, v, exactLoad_cons, exactLoad_nil, p, pNat]
  have hprof : ProfileEquiv (1 / 20) (geomRoundLoad (1 / 20) p u)
      (geomRoundLoad (1 / 20) p v) := by
    refine profileEquiv_of_exists_perm ⟨Equiv.swap 0 1, fun i => ?_⟩
    fin_cases i <;> simp [u, v, geomRoundLoad_cons, p, pNat]
  have hmk1 : makespan P_full 0 σ₁ = 13 / 11 := by
    rw [cex_makespan_fin2 _ _ (a := 13 / 11) (b := 9 / 11)
      (by simp [machineLoad_def, Fin.sum_univ_five, P_full, p, pNat, σ₁]; norm_num)
      (by simp [machineLoad_def, Fin.sum_univ_five, P_full, p, pNat, σ₁]; norm_num)]
    norm_num
  have hmk2 : makespan P_full 0 σ₂ = 12 / 11 := by
    rw [cex_makespan_fin2 _ _ (a := 10 / 11) (b := 12 / 11)
      (by simp [machineLoad_def, Fin.sum_univ_five, P_full, p, pNat, σ₂]; norm_num)
      (by simp [machineLoad_def, Fin.sum_univ_five, P_full, p, pNat, σ₂]; norm_num)]
    norm_num
  have hopt : optMakespan P_full 0 = 12 / 11 := by
    refine le_antisymm (hmk2 ▸ optMakespan_le P_full 0 σ₂) (le_optMakespan_iff.mpr fun σ => ?_)
    let b : Fin 5 → ℕ := fun j => if σ j = 0 then 1 else 0
    have hb : ∀ j : Fin 5, b j ≤ 1 := fun j => by dsimp only [b]; split_ifs <;> omega
    let S : ℕ := 6 * b 0 + 6 * b 1 + 4 * b 2 + 3 * b 3 + 3 * b 4
    have hS_ne : S ≠ 11 := by
      have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4
      dsimp only [S]; omega
    have hL0 : machineLoad P_full 0 σ 0 = (S : ℝ) / 11 := by
      simp only [machineLoad_def, Pi.zero_apply, zero_add, Fin.sum_univ_five, P_full,
        uniformMatrix_apply, p, pNat, S, b]
      push_cast; norm_num; split_ifs <;> ring
    have hfin : ∀ a : Fin 2, a = 1 ↔ a ≠ 0 := by decide
    have hL1 : machineLoad P_full 0 σ 1 = (22 - (S : ℝ)) / 11 := by
      simp only [machineLoad_def, Pi.zero_apply, zero_add, Fin.sum_univ_five, P_full,
        uniformMatrix_apply, p, pNat, S, b, hfin]
      push_cast; norm_num; split_ifs <;> ring
    have h0 := machineLoad_le_makespan P_full 0 σ 0
    have h1 := machineLoad_le_makespan P_full 0 σ 1
    rw [hL0] at h0; rw [hL1] at h1
    rcases lt_or_gt_of_ne hS_ne with hlt | hgt
    · have hS10 : (S : ℝ) ≤ 10 := by exact_mod_cast Nat.le_of_lt_succ hlt
      linarith
    · have hS12 : (12 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hgt
      linarith
  have hx_mem : xStar ∈ partialLPMS P_rem t_u 1 := by
    rw [mem_partialLPMS]; refine ⟨?_, ?_, ?_, ?_⟩
    · intro j i; fin_cases j <;> fin_cases i <;> norm_num [xStar]
    · intro j i hgt; fin_cases j <;> fin_cases i <;>
        exact absurd hgt (by norm_num [P_rem, P_full, uniformMatrix_apply, p, pNat])
    · intro j; fin_cases j <;> (simp only [Fin.sum_univ_two, xStar]; norm_num)
    · intro i; fin_cases i <;> (simp only [Fin.sum_univ_five, t_u, exactLoad_cons,
        exactLoad_nil, P_rem, P_full, uniformMatrix_apply, p, pNat, u, xStar]; norm_num)
  have hsub_lb : subproblemRealLB P_rem t_u = 1 := by
    have hP_nn : ∀ j i, 0 ≤ P_rem j i := fun j i => by
      fin_cases j <;> fin_cases i <;> norm_num [P_rem, P_full, uniformMatrix_apply, p, pNat]
    have ht_nn : ∀ i, 0 ≤ t_u i := fun i => by
      fin_cases i <;> norm_num [t_u, exactLoad_cons, exactLoad_nil, u, p, pNat]
    refine le_antisymm (subproblemRealLB_le_of_nonempty hP_nn ht_nn ⟨xStar, hx_mem⟩) ?_
    rw [subproblemRealLB_def]
    refine le_csInf (nonempty_partialLPMS_set_of_neZero hP_nn ht_nn) ?_
    rintro T ⟨x, hx⟩
    let q : Fin 5 → ℝ := fun j => if j = 0 ∨ j = 1 then 0 else p j
    have htot := ident_total_load_le (q := q) (fun j i => by
      dsimp only [q, P_rem]; split_ifs <;> (fin_cases i <;> simp [P_full, uniformMatrix_apply])) hx
    have hsumq : ∑ j : Fin 5, q j = 10 / 11 := by
      simp [Fin.sum_univ_five, q, p, pNat]; norm_num
    have hsumt : ∑ i : Fin 2, t_u i = 12 / 11 := by
      simp [t_u, exactLoad_cons, exactLoad_nil, u, p, pNat]; norm_num
    rw [hsumt, hsumq] at htot; norm_num at htot; linarith
  have hx_ext : xStar ∈ Set.extremePoints ℝ (partialLPMS P_rem t_u 1) := by
    refine ⟨hx_mem, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ => ?_⟩
    have hz : ∀ j i, xStar j i = 0 → x₁ j i = 0 ∧ x₂ j i = 0 := fun j i h0 =>
      have h1 := mul_nonneg ha.le (hx₁.1 j i); have h2 := mul_nonneg hb.le (hx₂.1 j i)
      have hc : a * x₁ j i + b * x₂ j i = 0 := by simpa [h0] using congr_fun (congr_fun hcomb j) i
      ⟨(mul_eq_zero.mp (by linarith)).resolve_left ha.ne',
       (mul_eq_zero.mp (by linarith)).resolve_left hb.ne'⟩
    obtain ⟨h01, _⟩ := hz 0 1 rfl; obtain ⟨h10, _⟩ := hz 1 0 rfl
    obtain ⟨h21, h21'⟩ := hz 2 1 rfl; obtain ⟨h30, h30'⟩ := hz 3 0 rfl
    have hs1 := fun j => (Fin.sum_univ_two (f := x₁ j)).symm.trans (hx₁.2.2.1 j)
    have hs2 := fun j => (Fin.sum_univ_two (f := x₂ j)).symm.trans (hx₂.2.2.1 j)
    have h00 : x₁ 0 0 = 1 := by linarith [hs1 0]
    have h11 : x₁ 1 1 = 1 := by linarith [hs1 1]
    have h20 : x₁ 2 0 = 1 := by linarith [hs1 2]
    have h20' : x₂ 2 0 = 1 := by linarith [hs2 2]
    have h31 : x₁ 3 1 = 1 := by linarith [hs1 3]
    have hm_le : ∀ {y : Fin 5 → Fin 2 → ℝ}, y ∈ partialLPMS P_rem t_u 1 →
        y 2 0 = 1 → y 3 0 = 0 → y 4 0 ≤ 1 / 3 := fun hy hy2 hy3 => by
      have hm := hy.2.2.2 0
      simp only [Fin.sum_univ_five, t_u, exactLoad_cons, exactLoad_nil, P_rem, P_full,
        uniformMatrix_apply, p, pNat, u, hy2, hy3] at hm; norm_num at hm; linarith
    have h40_le1 := hm_le hx₁ h20 h30; have h40_le2 := hm_le hx₂ h20' h30'
    have hc40 : a * x₁ 4 0 + b * x₂ 4 0 = 1 / 3 := by
      simpa [xStar] using congr_fun (congr_fun hcomb 4) 0
    have h40 : x₁ 4 0 = 1 / 3 := by nlinarith
    have h41 : x₁ 4 1 = 2 / 3 := by linarith [hs1 4]
    ext j i; fin_cases j <;> fin_cases i <;>
      simp [xStar, h00, h01, h10, h11, h20, h21, h30, h31, h40, h41]
  have hfrac_set : ∀ j, j ∈ fracJobs xStar ↔ j = 4 := fun j => by
    rw [mem_fracJobs]; fin_cases j <;> simp [xStar]; norm_num
  refine ⟨hbig, ⟨cex_root_real_lb, hopt⟩, ⟨ht_eq, hprof⟩,
    ⟨hsub_lb, by rw [hsub_lb, hopt]; norm_num⟩, hx_ext,
    ⟨fun j₁ hj₁ j₂ hj₂ _ => by
      rw [Finset.mem_coe, hfrac_set] at hj₁ hj₂; exact hj₁.trans hj₂.symm,
      fun j hj => by rw [hfrac_set j] at hj; subst hj; norm_num [xStar, φ₁]⟩,
    ⟨fun j₁ hj₁ j₂ hj₂ _ => by
      rw [Finset.mem_coe, hfrac_set] at hj₁ hj₂; exact hj₁.trans hj₂.symm,
      fun j hj => by rw [hfrac_set j] at hj; subst hj; norm_num [xStar, φ₂]⟩,
    ⟨fun q hq => by rcases List.mem_cons.mp hq with rfl | hq <;>
        [rfl; (rcases List.mem_singleton.mp hq with rfl; rfl)],
     fun q hq => by rcases List.mem_cons.mp hq with rfl | hq <;>
        [rfl; (rcases List.mem_singleton.mp hq with rfl; rfl)]⟩,
    fun j hj_nf hj i hxi => by rw [hfrac_set j] at hj; fin_cases j <;> fin_cases i <;>
      simp_all [fixed, xStar, σ₁, σ₂],
    fun j hj => by rw [hfrac_set j] at hj; subst hj; simp [σ₁, σ₂, φ₁, φ₂],
    hmk1, hmk2, by rw [hmk1, hmk2]; norm_num⟩

end Papers.arxiv_2504_15885
