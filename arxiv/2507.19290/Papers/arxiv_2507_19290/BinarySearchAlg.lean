module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19290.TwoSidedSimulation
public import Papers.arxiv_2507_19290.CoarseSketching

import all Papers.arxiv_2507_19290.CoarseSketching
import all Papers.arxiv_2507_19290.HutchinsonSketching
import all Papers.arxiv_2507_19290.QueryModel
import all Papers.arxiv_2507_19290.TwoSidedSimAlg
import all Papers.arxiv_2507_19290.TwoSidedSimParams
import all Papers.arxiv_2507_19290.TwoSidedSimulation
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Binary Search Algorithm over `M` and Joint Measurability

Formalizes the adaptive algorithm and schedule parameters of `\label{alg:binary_search}`
(`main.tex` L704–730):

1. **Schedule parameters**: `binSearchEps` (`ε / 48`), `binSearchMaxIdx`
   (`⌈log (6 |F|) / log (1 + ε / 12)⌉ + 1`), `binSearchIters` (`⌊log₂ (R_hi + 1)⌋ + 1`),
   `binSearchDelta` (`δ / (4 (R_hi + 1))`), `binSearchCheckCols`, and `binSearchQueries`.
2. **Discretized initial threshold (`binSearchInitKey`, `binSearchBound`)**: rounds positive
   `M_init` to a countable `ℤ`-indexed power of `(1 + ε / 12)`, avoiding continuous-parameter
   measurability issues while preserving `M_0 ≤ OPT ≤ M_{R_hi}` and step ratio `1 + ε / 12`.
3. **Algorithm and measurability**: defines `binSearchAlg` (returning the unique element in `0`
   queries when `|F| ≤ 1` and running `binSearchCoreAlg` for `2 ≤ |F|`) and proves
   `isMeasurable_binSearchAlg`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2507_19290

/-! ### 1. Binary Search Parameters and Randomness Space -/

section Params

/-- Subroutine accuracy `ε' = ε / 48` (fixing the `ε / 24` erratum in L742/746/763). -/
def binSearchEps (ε : ℝ) : ℝ := ε / 48

/-- Definitional unfolding of `binSearchEps`. -/
lemma binSearchEps_def (ε : ℝ) : binSearchEps ε = ε / 48 := by rfl

/-- Maximum binary-search index `R_hi = ⌈log (6 |F|) / log (1 + ε / 12)⌉ + 1`. -/
def binSearchMaxIdx {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (6 * (F.card : ℝ)) / Real.log (1 + ε / 12)) + 1

/-- Definitional unfolding of `binSearchMaxIdx`. -/
lemma binSearchMaxIdx_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε : ℝ) :
    binSearchMaxIdx F ε =
      Nat.ceil (Real.log (6 * (F.card : ℝ)) / Real.log (1 + ε / 12)) + 1 := by rfl

/-- Positivity of `binSearchMaxIdx`. -/
lemma binSearchMaxIdx_pos {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε : ℝ) :
    0 < binSearchMaxIdx F ε := Nat.succ_pos _

/-- Binary-search iteration budget `K = Nat.log 2 (R_hi + 1) + 1` (ensuring termination). -/
def binSearchIters {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε : ℝ) : ℕ :=
  Nat.log 2 (binSearchMaxIdx F ε + 1) + 1

/-- Definitional unfolding of `binSearchIters`. -/
lemma binSearchIters_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε : ℝ) :
    binSearchIters F ε = Nat.log 2 (binSearchMaxIdx F ε + 1) + 1 := by rfl

/-- Subroutine failure probability `δ' = δ / (4 * (R_hi + 1))`. -/
def binSearchDelta {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) : ℝ :=
  δ / (4 * ((binSearchMaxIdx F ε : ℝ) + 1))

/-- Definitional unfolding of `binSearchDelta`. -/
lemma binSearchDelta_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    binSearchDelta F ε δ = δ / (4 * ((binSearchMaxIdx F ε : ℝ) + 1)) := by rfl

/-- Columns `ℓ` of the Rademacher checking sketch in `\label{alg:binary_search}` (L712). -/
def binSearchCheckCols {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (41 * Real.log (2 / binSearchDelta F ε δ) / (binSearchEps ε) ^ 2))

/-- Definitional unfolding of `binSearchCheckCols`. -/
lemma binSearchCheckCols_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    binSearchCheckCols F ε δ =
      max 1 (Nat.ceil (41 * Real.log (2 / binSearchDelta F ε δ) / (binSearchEps ε) ^ 2)) := by
  rfl

/-- Positivity of `binSearchCheckCols`. -/
lemma binSearchCheckCols_pos {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    0 < binSearchCheckCols F ε δ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)

/-- Total adaptive matvec query budget of `binSearchAlg`. -/
def binSearchQueries {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) : ℕ :=
  if F.card ≤ 1 then 0
  else coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
    binSearchIters F ε * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)

/-- Definitional unfolding of `binSearchQueries`. -/
lemma binSearchQueries_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    binSearchQueries F ε δ =
      if F.card ≤ 1 then 0
      else coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
        binSearchIters F ε * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) := by
  rfl

/-- Randomness space for `binSearchAlg`, separating coarse estimator, error-checking sketch,
and per-candidate `twoSidedSimAlg` executions. -/
abbrev BinarySearchSpace {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :=
  (Fin (coarseOptRounds (δ / 2)) → Matrix (Fin n) (Fin 2) ℝ) ×
    (Fin (binSearchCheckCols F ε δ) × Fin n → ℝ) ×
    (Fin (binSearchMaxIdx F ε + 1) → TwoSidedSimSpace F (binSearchEps ε) (binSearchDelta F ε δ))

/-- Product probability measure on `BinarySearchSpace`. -/
def binSearchMeasure {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    Measure (BinarySearchSpace F ε δ) :=
  (coarseOptMeasure n (δ / 2)).prod
    ((rademacherSketchMeasure n (binSearchCheckCols F ε δ)).prod
      (Measure.pi fun _ : Fin (binSearchMaxIdx F ε + 1) ↦
        twoSidedSimMeasure F (binSearchEps ε) (binSearchDelta F ε δ)))

/-- Definitional unfolding of `binSearchMeasure`. -/
lemma binSearchMeasure_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    binSearchMeasure F ε δ =
      (coarseOptMeasure n (δ / 2)).prod
        ((rademacherSketchMeasure n (binSearchCheckCols F ε δ)).prod
          (Measure.pi fun _ : Fin (binSearchMaxIdx F ε + 1) ↦
            twoSidedSimMeasure F (binSearchEps ε) (binSearchDelta F ε δ))) := by
  rfl

instance instIsProbabilityMeasure_binSearchMeasure {n : ℕ}
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    IsProbabilityMeasure (binSearchMeasure F ε δ) := by
  rw [binSearchMeasure_def]; infer_instance

/-- Discretized key `(isPos, kz) : Bool × ℤ` rounding `M_init > 0` up to `(1 + ε / 12)^kz`. -/
def binSearchInitKey (ε M_init : ℝ) : Bool × ℤ :=
  if M_init ≤ 0 then (false, 0)
  else (true, Int.ceil (Real.log M_init / Real.log (1 + ε / 12)))

/-- Definitional unfolding of `binSearchInitKey`. -/
lemma binSearchInitKey_def (ε M_init : ℝ) :
    binSearchInitKey ε M_init =
      if M_init ≤ 0 then (false, 0)
      else (true, Int.ceil (Real.log M_init / Real.log (1 + ε / 12))) := by rfl

/-- Candidate bound `M_z` determined by the countable key `k : Bool × ℤ` and index `z`. -/
def binSearchBound {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε : ℝ)
    (k : Bool × ℤ) (z : ℕ) : ℝ :=
  if k.1 then (1 + ε / 12) ^ (k.2 + (z : ℤ) - 1) / (6 * (F.card : ℝ)) else 0

/-- Definitional unfolding of `binSearchBound`. -/
lemma binSearchBound_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε : ℝ)
    (k : Bool × ℤ) (z : ℕ) :
    binSearchBound F ε k z =
      if k.1 then (1 + ε / 12) ^ (k.2 + (z : ℤ) - 1) / (6 * (F.card : ℝ)) else 0 := by rfl

/-- Midpoint candidate index `min ((L + R) / 2) R_hi` in `Fin (R_hi + 1)`. -/
def binSearchMid (L R R_hi : ℕ) : Fin (R_hi + 1) :=
  ⟨min ((L + R) / 2) R_hi, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Underlying natural number value of `binSearchMid`. -/
lemma binSearchMid_val (L R R_hi : ℕ) :
    (binSearchMid L R R_hi).1 = min ((L + R) / 2) R_hi := by rfl

/-- Window transition on `(active, L, R) : Bool × ℕ × ℕ` given pass boolean `ok`. -/
def binSearchNextWin (R_hi : ℕ) (w : Bool × ℕ × ℕ) (ok : Bool) : Bool × ℕ × ℕ :=
  if !w.1 then w
  else
    let z := (binSearchMid w.2.1 w.2.2 R_hi).1
    if ok then
      if w.2.1 < z then (true, w.2.1, z - 1) else (false, 0, 0)
    else
      if z < w.2.2 then (true, z + 1, w.2.2) else (false, 0, 0)

/-- Definitional unfolding of `binSearchNextWin`. -/
lemma binSearchNextWin_def (R_hi : ℕ) (w : Bool × ℕ × ℕ) (ok : Bool) :
    binSearchNextWin R_hi w ok =
      if !w.1 then w
      else
        let z := (binSearchMid w.2.1 w.2.2 R_hi).1
        if ok then
          if w.2.1 < z then (true, w.2.1, z - 1) else (false, 0, 0)
        else
          if z < w.2.2 then (true, z + 1, w.2.2) else (false, 0, 0) := by rfl

end Params

/-! ### 2. Binary Search Algorithm and Measurability -/

section Algorithm

/-- Extracts a contiguous length-`m` sub-array starting at offset `off`. -/
def extractSub {k m : ℕ} {α : Type*} (off : ℕ) (hm : off + m ≤ k) (f : Fin k → α) :
    Fin m → α :=
  fun i ↦ f ⟨off + i.1, lt_of_lt_of_le (Nat.add_lt_add_left i.isLt off) hm⟩

/-- Entrywise formula for `extractSub`. -/
lemma extractSub_apply {k m : ℕ} {α : Type*} (off : ℕ) (hm : off + m ≤ k) (f : Fin k → α)
    (i : Fin m) :
    extractSub off hm f i =
      f ⟨off + i.1, lt_of_lt_of_le (Nat.add_lt_add_left i.isLt off) hm⟩ := by rfl

private lemma measurable_extractSub {k m : ℕ} {α : Type*} [MeasurableSpace α]
    (off : ℕ) (hm : off + m ≤ k) : Measurable (extractSub (α := α) off hm) :=
  measurable_pi_iff.mpr fun j ↦
    measurable_pi_apply (⟨off + j.1, lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hm⟩ : Fin k)

/-- Single binary-search window update step given key `k_init` and active window `w`. -/
def binSearchWinStep {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (ε δ : ℝ) (k_init : Bool × ℤ) (w : Bool × ℕ × ℕ)
    (sketch : Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (W_chk : Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (ω_z : TwoSidedSimSpace F (binSearchEps ε) (binSearchDelta F ε δ))
    (ans_t : Fin (twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)) → Fin n → ℝ) :
    Bool × ℕ × ℕ :=
  if !w.1 then w
  else
    let z := binSearchMid w.2.1 w.2.2 (binSearchMaxIdx F ε)
    let M_z := binSearchBound F ε k_init z.1
    let B_z := (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z).output ω_z ans_t
    let ok : Bool := by
      classical
      exact decide ((open scoped Matrix.Norms.Frobenius in ‖W_chk - B_z * sketch‖) ≤
        (3 + ε / 6) * M_z)
    binSearchNextWin (binSearchMaxIdx F ε) w ok

/-- Definitional unfolding of `binSearchWinStep`. -/
lemma binSearchWinStep_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (ε δ : ℝ) (k_init : Bool × ℤ) (w : Bool × ℕ × ℕ)
    (sketch : Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (W_chk : Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (ω_z : TwoSidedSimSpace F (binSearchEps ε) (binSearchDelta F ε δ))
    (ans_t : Fin (twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)) → Fin n → ℝ) :
    binSearchWinStep F hF ε δ k_init w sketch W_chk ω_z ans_t =
      if !w.1 then w
      else
        let z := binSearchMid w.2.1 w.2.2 (binSearchMaxIdx F ε)
        let M_z := binSearchBound F ε k_init z.1
        let B_z :=
          (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z).output ω_z ans_t
        let ok : Bool := by
          classical
          exact decide ((open scoped Matrix.Norms.Frobenius in ‖W_chk - B_z * sketch‖) ≤
            (3 + ε / 6) * M_z)
        binSearchNextWin (binSearchMaxIdx F ε) w ok := by rfl

/-- Single binary-search full state `(window, best)` update step given `k_init` and `w₀`. -/
def binSearchFullStep {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (ε δ : ℝ) (k_init : Bool × ℤ) (w₀ : Bool × ℕ × ℕ)
    (best : Bool × Matrix (Fin n) (Fin n) ℝ)
    (sketch : Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (W_chk : Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (ω_z : TwoSidedSimSpace F (binSearchEps ε) (binSearchDelta F ε δ))
    (ans_t : Fin (twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)) → Fin n → ℝ) :
    (Bool × ℕ × ℕ) × (Bool × Matrix (Fin n) (Fin n) ℝ) :=
  if !w₀.1 then (w₀, best)
  else
    let z := binSearchMid w₀.2.1 w₀.2.2 (binSearchMaxIdx F ε)
    let M_z := binSearchBound F ε k_init z.1
    let B_z := (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z).output ω_z ans_t
    let ok : Bool := by
      classical
      exact decide ((open scoped Matrix.Norms.Frobenius in ‖W_chk - B_z * sketch‖) ≤
        (3 + ε / 6) * M_z)
    let best' : Bool × Matrix (Fin n) (Fin n) ℝ :=
      if ok then
        if !best.1 then (true, B_z)
        else if (open scoped Matrix.Norms.Frobenius in ‖W_chk - B_z * sketch‖) <
            (open scoped Matrix.Norms.Frobenius in ‖W_chk - best.2 * sketch‖) then
          (true, B_z)
        else best
      else best
    (binSearchNextWin (binSearchMaxIdx F ε) w₀ ok, best')

/-- Definitional unfolding of `binSearchFullStep`. -/
lemma binSearchFullStep_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (ε δ : ℝ) (k_init : Bool × ℤ) (w₀ : Bool × ℕ × ℕ)
    (best : Bool × Matrix (Fin n) (Fin n) ℝ)
    (sketch : Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (W_chk : Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (ω_z : TwoSidedSimSpace F (binSearchEps ε) (binSearchDelta F ε δ))
    (ans_t : Fin (twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)) → Fin n → ℝ) :
    binSearchFullStep F hF ε δ k_init w₀ best sketch W_chk ω_z ans_t =
      if !w₀.1 then (w₀, best)
      else
        let z := binSearchMid w₀.2.1 w₀.2.2 (binSearchMaxIdx F ε)
        let M_z := binSearchBound F ε k_init z.1
        let B_z :=
          (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z).output ω_z ans_t
        let ok : Bool := by
          classical
          exact decide ((open scoped Matrix.Norms.Frobenius in ‖W_chk - B_z * sketch‖) ≤
            (3 + ε / 6) * M_z)
        let best' : Bool × Matrix (Fin n) (Fin n) ℝ :=
          if ok then
            if !best.1 then (true, B_z)
            else if (open scoped Matrix.Norms.Frobenius in ‖W_chk - B_z * sketch‖) <
                (open scoped Matrix.Norms.Frobenius in ‖W_chk - best.2 * sketch‖) then
              (true, B_z)
            else best
          else best
        (binSearchNextWin (binSearchMaxIdx F ε) w₀ ok, best') := by rfl

/-- Active binary-search window `(active, L, R)` computed after `t` query slots from prefix `prev`.
-/
def binSearchWindowAt {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) (ω : BinarySearchSpace F ε δ)
    (k_init : Bool × ℤ) (W_chk : Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    {k : ℕ} (hk0 : coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ ≤ k)
    (prev : Fin k → Fin n → ℝ) :
    (t : ℕ) → coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
      t * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) ≤ k → Bool × ℕ × ℕ
  | 0, _ => (true, 0, binSearchMaxIdx F ε)
  | t + 1, ht =>
    let q₀ := coarseOptQueries (δ / 2)
    let ℓ := binSearchCheckCols F ε δ
    let q_sim := twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)
    have ht0 : q₀ + ℓ + t * q_sim ≤ k := by
      calc q₀ + ℓ + t * q_sim ≤ q₀ + ℓ + (t + 1) * q_sim := by nlinarith
        _ ≤ k := ht
    let w := binSearchWindowAt F hF ε δ ω k_init W_chk hk0 prev t ht0
    let z := binSearchMid w.2.1 w.2.2 (binSearchMaxIdx F ε)
    let ans_t : Fin q_sim → Fin n → ℝ := fun j ↦
      prev ⟨q₀ + ℓ + t * q_sim + j.1, by
        calc q₀ + ℓ + t * q_sim + j.1 < q₀ + ℓ + t * q_sim + q_sim := Nat.add_lt_add_left j.isLt _
          _ = q₀ + ℓ + (t + 1) * q_sim := by ring
          _ ≤ k := ht⟩
    let sketch := scaledRademacherSketch n ℓ fun c r ↦ ω.2.1 (c, r)
    binSearchWinStep F hF ε δ k_init w sketch W_chk (ω.2.2 z) ans_t

/-- Step unfolding `t + 1` of `binSearchWindowAt`. -/
lemma binSearchWindowAt_succ {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) (ω : BinarySearchSpace F ε δ)
    (k_init : Bool × ℤ) (W_chk : Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    {k : ℕ} (hk0 : coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ ≤ k)
    (prev : Fin k → Fin n → ℝ) (t : ℕ)
    (ht : coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
      (t + 1) * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) ≤ k) :
    binSearchWindowAt F hF ε δ ω k_init W_chk hk0 prev (t + 1) ht =
      let q₀ := coarseOptQueries (δ / 2)
      let ℓ := binSearchCheckCols F ε δ
      let q_sim := twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)
      have ht0 : q₀ + ℓ + t * q_sim ≤ k := by
        calc q₀ + ℓ + t * q_sim ≤ q₀ + ℓ + (t + 1) * q_sim := by nlinarith
          _ ≤ k := ht
      let w := binSearchWindowAt F hF ε δ ω k_init W_chk hk0 prev t ht0
      let z := binSearchMid w.2.1 w.2.2 (binSearchMaxIdx F ε)
      let ans_t : Fin q_sim → Fin n → ℝ := fun j ↦
        prev ⟨q₀ + ℓ + t * q_sim + j.1, by
          calc q₀ + ℓ + t * q_sim + j.1 < q₀ + ℓ + t * q_sim + q_sim := Nat.add_lt_add_left j.isLt _
            _ = q₀ + ℓ + (t + 1) * q_sim := by ring
            _ ≤ k := ht⟩
      let sketch := scaledRademacherSketch n ℓ fun c r ↦ ω.2.1 (c, r)
      binSearchWinStep F hF ε δ k_init w sketch W_chk (ω.2.2 z) ans_t := by rfl

/-- Full binary-search state `(window, hasBest, bestMat)` after `t` loop iterations over `answers`.
-/
def binSearchFinalLoop {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) (ω : BinarySearchSpace F ε δ)
    (k_init : Bool × ℤ) (W_chk : Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (answers : Fin (coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
      binSearchIters F ε * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)) →
        Fin n → ℝ) :
    (t : ℕ) → t ≤ binSearchIters F ε → (Bool × ℕ × ℕ) × (Bool × Matrix (Fin n) (Fin n) ℝ)
  | 0, _ => ((true, 0, binSearchMaxIdx F ε), (false, 0))
  | t + 1, ht =>
    let q₀ := coarseOptQueries (δ / 2)
    let ℓ := binSearchCheckCols F ε δ
    let q_sim := twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)
    let st := binSearchFinalLoop F hF ε δ ω k_init W_chk answers t (Nat.le_of_succ_le ht)
    let z := binSearchMid st.1.2.1 st.1.2.2 (binSearchMaxIdx F ε)
    let ans_t : Fin q_sim → Fin n → ℝ := fun j ↦
      answers ⟨q₀ + ℓ + t * q_sim + j.1, by
        calc q₀ + ℓ + t * q_sim + j.1 < q₀ + ℓ + t * q_sim + q_sim := Nat.add_lt_add_left j.isLt _
          _ = q₀ + ℓ + (t + 1) * q_sim := by ring
          _ ≤ q₀ + ℓ + binSearchIters F ε * q_sim :=
              Nat.add_le_add_left (Nat.mul_le_mul_right q_sim ht) _⟩
    let sketch := scaledRademacherSketch n ℓ fun c r ↦ ω.2.1 (c, r)
    binSearchFullStep F hF ε δ k_init st.1 st.2 sketch W_chk (ω.2.2 z) ans_t

/-- Step unfolding `t + 1` of `binSearchFinalLoop`. -/
lemma binSearchFinalLoop_succ {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) (ω : BinarySearchSpace F ε δ)
    (k_init : Bool × ℤ) (W_chk : Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (answers : Fin (coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
      binSearchIters F ε * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)) →
        Fin n → ℝ)
    (t : ℕ) (ht : t + 1 ≤ binSearchIters F ε) :
    binSearchFinalLoop F hF ε δ ω k_init W_chk answers (t + 1) ht =
      let q₀ := coarseOptQueries (δ / 2)
      let ℓ := binSearchCheckCols F ε δ
      let q_sim := twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)
      let st := binSearchFinalLoop F hF ε δ ω k_init W_chk answers t (Nat.le_of_succ_le ht)
      let z := binSearchMid st.1.2.1 st.1.2.2 (binSearchMaxIdx F ε)
      let ans_t : Fin q_sim → Fin n → ℝ := fun j ↦
        answers ⟨q₀ + ℓ + t * q_sim + j.1, by
          calc q₀ + ℓ + t * q_sim + j.1 < q₀ + ℓ + t * q_sim + q_sim := Nat.add_lt_add_left j.isLt _
            _ = q₀ + ℓ + (t + 1) * q_sim := by ring
            _ ≤ q₀ + ℓ + binSearchIters F ε * q_sim :=
                Nat.add_le_add_left (Nat.mul_le_mul_right q_sim ht) _⟩
      let sketch := scaledRademacherSketch n ℓ fun c r ↦ ω.2.1 (c, r)
      binSearchFullStep F hF ε δ k_init st.1 st.2 sketch W_chk (ω.2.2 z) ans_t := by rfl

/-- Core three-stage adaptive binary-search matvec algorithm for `2 ≤ |F|`. -/
def binSearchCoreAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) :
    AdaptiveMatvecAlg n
      (coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
        binSearchIters F ε * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ))
      (BinarySearchSpace F ε δ) (Matrix (Fin n) (Fin n) ℝ) where
  step k ω prev :=
    let q₀ := coarseOptQueries (δ / 2)
    let ℓ := binSearchCheckCols F ε δ
    let q_sim := twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)
    if hk0 : k.1 < q₀ then
      (coarseOptAlg F hF (δ / 2)).step ⟨k.1, hk0⟩ ω.1 (fun j ↦ prev ⟨j.1, j.isLt⟩)
    else if hk1 : k.1 < q₀ + ℓ then
      (false, fun row ↦ ω.2.1 (⟨k.1 - q₀, by omega⟩, row) / √(ℓ : ℝ))
    else
      have hq_pos : 0 < q_sim := by
        by_contra h0
        have hq0 : q_sim = 0 := by omega
        have hk : k.1 < q₀ + ℓ + binSearchIters F ε * q_sim := k.isLt
        rw [hq0, mul_zero, add_zero] at hk
        exact hk1 hk
      have hk_ge : q₀ + ℓ ≤ k.1 := by omega
      let t := (k.1 - (q₀ + ℓ)) / q_sim
      let j := (k.1 - (q₀ + ℓ)) % q_sim
      have hdiv_eq : t * q_sim + j = k.1 - (q₀ + ℓ) := by
        dsimp only [t, j]
        rw [mul_comm]; exact Nat.div_add_mod _ _
      have ht_bnd : q₀ + ℓ + t * q_sim ≤ k.1 := by omega
      have hj_lt : j < q_sim := Nat.mod_lt _ hq_pos
      let ans₀ := extractSub (off := 0) (by omega) prev
      let M_init := (coarseOptAlg F hF (δ / 2)).output ω.1 ans₀
      let k_init := binSearchInitKey ε M_init
      let ans₁ := extractSub (off := q₀) hk_ge prev
      let W_chk := matFromCols ans₁
      let w := binSearchWindowAt F hF ε δ ω k_init W_chk hk_ge prev t ht_bnd
      if !w.1 then (false, 0)
      else
        let z := binSearchMid w.2.1 w.2.2 (binSearchMaxIdx F ε)
        let M_z := binSearchBound F ε k_init z.1
        let subPrev : Fin j → Fin n → ℝ := fun a ↦
          prev ⟨q₀ + ℓ + t * q_sim + a.1, by omega⟩
        (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z).step ⟨j, hj_lt⟩
          (ω.2.2 z) subPrev
  output ω answers :=
    let q₀ := coarseOptQueries (δ / 2)
    let ans₀ := extractSub (off := 0) (by omega) answers
    let M_init := (coarseOptAlg F hF (δ / 2)).output ω.1 ans₀
    let k_init := binSearchInitKey ε M_init
    let ans₁ := extractSub (off := q₀) (by omega) answers
    let W_chk := matFromCols ans₁
    let st := binSearchFinalLoop F hF ε δ ω k_init W_chk answers (binSearchIters F ε) le_rfl
    if st.2.1 then st.2.2 else (finsetIdx F ⟨0, hF.card_pos⟩).1

/-- Stage-0 (coarse opt estimation) step unfolding of `binSearchCoreAlg`. -/
lemma binSearchCoreAlg_step_phase0 {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ)
    (k : Fin (coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
      binSearchIters F ε * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)))
    (hk0 : k.1 < coarseOptQueries (δ / 2)) (ω : BinarySearchSpace F ε δ)
    (prev : Fin k.1 → Fin n → ℝ) :
    (binSearchCoreAlg F hF ε δ).step k ω prev =
      (coarseOptAlg F hF (δ / 2)).step ⟨k.1, hk0⟩ ω.1 (fun j ↦ prev ⟨j.1, j.isLt⟩) := by
  dsimp only [binSearchCoreAlg]
  rw [dite_eq_left_of_eq_true (eq_true hk0)]

/-- Stage-1 (error-checking sketch) step unfolding of `binSearchCoreAlg`. -/
lemma binSearchCoreAlg_step_phase1 {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ)
    (k : Fin (coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
      binSearchIters F ε * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)))
    (hk0 : ¬ k.1 < coarseOptQueries (δ / 2))
    (hk1 : k.1 < coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ)
    (ω : BinarySearchSpace F ε δ) (prev : Fin k.1 → Fin n → ℝ) :
    (binSearchCoreAlg F hF ε δ).step k ω prev =
      (false, fun row ↦ ω.2.1
        (⟨k.1 - coarseOptQueries (δ / 2), by omega⟩, row) / √(binSearchCheckCols F ε δ : ℝ)) := by
  dsimp only [binSearchCoreAlg]
  rw [dite_eq_right_of_eq_false (eq_false hk0), dite_eq_left_of_eq_true (eq_true hk1)]

/-- Stage-2 (binary-search simulation) step unfolding of `binSearchCoreAlg`. -/
lemma binSearchCoreAlg_step_phase2_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) (ω : BinarySearchSpace F ε δ)
    (k : Fin (coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
      binSearchIters F ε * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)))
    (prev : Fin k.1 → Fin n → ℝ)
    (hk0 : ¬ k.1 < coarseOptQueries (δ / 2))
    (hk1 : ¬ k.1 < coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ) :
    let q₀ := coarseOptQueries (δ / 2)
    let ℓ := binSearchCheckCols F ε δ
    let q_sim := twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)
    have hq_pos : 0 < q_sim := by
      by_contra h0
      have hq0 : q_sim = 0 := by omega
      have hk : k.1 < q₀ + ℓ := calc
        k.1 < q₀ + ℓ + binSearchIters F ε * q_sim := k.isLt
        _ = q₀ + ℓ := by rw [hq0, mul_zero, add_zero]
      exact hk1 hk
    have hk_ge : q₀ + ℓ ≤ k.1 := by omega
    let t := (k.1 - (q₀ + ℓ)) / q_sim
    let j := (k.1 - (q₀ + ℓ)) % q_sim
    have hdiv_eq : t * q_sim + j = k.1 - (q₀ + ℓ) := by
      dsimp only [t, j]; rw [mul_comm]; exact Nat.div_add_mod _ _
    have ht_bnd : q₀ + ℓ + t * q_sim ≤ k.1 := by omega
    have hj_lt : j < q_sim := Nat.mod_lt _ hq_pos
    let k_init := binSearchInitKey ε
      ((coarseOptAlg F hF (δ / 2)).output ω.1 (extractSub (m := q₀) 0 (by omega) prev))
    let W_chk := matFromCols (extractSub (m := ℓ) q₀ hk_ge prev)
    let w := binSearchWindowAt F hF ε δ ω k_init W_chk hk_ge prev t ht_bnd
    (binSearchCoreAlg F hF ε δ).step k ω prev =
      if !w.1 then (false, 0)
      else
        let z := binSearchMid w.2.1 w.2.2 (binSearchMaxIdx F ε)
        let M_z := binSearchBound F ε k_init z.1
        (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z).step ⟨j, hj_lt⟩
          (ω.2.2 z) (fun a : Fin j ↦ prev ⟨q₀ + ℓ + t * q_sim + a.1, by omega⟩) := by
  dsimp only [binSearchCoreAlg]
  rw [dite_eq_right_of_eq_false (eq_false hk0), dite_eq_right_of_eq_false (eq_false hk1)]

/-- Full binary-search adaptive matvec algorithm (`\label{alg:binary_search}`, `main.tex` L704),
returning the unique element in `0` queries when `|F| ≤ 1` and running `binSearchCoreAlg` for
`2 ≤ |F|`. -/
def binSearchAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (ε δ : ℝ) :
    AdaptiveMatvecAlg n (binSearchQueries F ε δ)
      (BinarySearchSpace F ε δ) (Matrix (Fin n) (Fin n) ℝ) :=
  if h1 : F.card ≤ 1 then
    AdaptiveMatvecAlg.castQueries (by simp [binSearchQueries_def, h1])
      ⟨fun k _ _ ↦ Fin.elim0 k, fun _ _ ↦ (finsetIdx F ⟨0, hF.card_pos⟩).1⟩
  else
    AdaptiveMatvecAlg.castQueries (by simp [binSearchQueries_def, h1])
      (binSearchCoreAlg F hF ε δ)

/-- `binSearchAlg` when `|F| ≤ 1`. -/
lemma binSearchAlg_of_card_le_one {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) (h1 : F.card ≤ 1) :
    binSearchAlg F hF ε δ =
      AdaptiveMatvecAlg.castQueries (by simp [binSearchQueries_def, h1])
        ⟨fun k _ _ ↦ Fin.elim0 k, fun _ _ ↦ (finsetIdx F ⟨0, hF.card_pos⟩).1⟩ := by
  simp only [binSearchAlg, h1, ↓reduceDIte]

/-- `binSearchAlg` when `2 ≤ |F|`. -/
lemma binSearchAlg_of_one_lt_card {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) (h1 : ¬ F.card ≤ 1) :
    binSearchAlg F hF ε δ =
      AdaptiveMatvecAlg.castQueries (by simp [binSearchQueries_def, h1])
        (binSearchCoreAlg F hF ε δ) := by
  simp only [binSearchAlg, h1, ↓reduceDIte]

private lemma measurable_alg_step_comp {n m : ℕ} {Ω Out α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Out] [MeasurableSpace α]
    {alg : AdaptiveMatvecAlg n m Ω Out} (halg : alg.IsMeasurable) (k : Fin m)
    {f : α → Ω} (hf : Measurable f) {g : α → Fin k.1 → Fin n → ℝ} (hg : Measurable g) :
    Measurable fun x ↦ alg.step k (f x) (g x) :=
  (halg.step_measurable k).comp (hf.prodMk hg)

private lemma measurable_alg_output_comp {n m : ℕ} {Ω Out α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Out] [MeasurableSpace α]
    {alg : AdaptiveMatvecAlg n m Ω Out} (halg : alg.IsMeasurable)
    {f : α → Ω} (hf : Measurable f) {g : α → Fin m → Fin n → ℝ} (hg : Measurable g) :
    Measurable fun x ↦ alg.output (f x) (g x) :=
  halg.output_measurable.comp (hf.prodMk hg)

private lemma measurable_binSearchInitKey (ε : ℝ) {α : Type*} [MeasurableSpace α]
    {f : α → ℝ} (hf : Measurable f) :
    Measurable fun x ↦ binSearchInitKey ε (f x) := by
  refine Measurable.ite (measurableSet_le hf measurable_const) measurable_const ?_
  refine Measurable.prodMk measurable_const ?_
  intro s _
  have heq : (fun x ↦ Int.ceil (Real.log (f x) / Real.log (1 + ε / 12))) ⁻¹' s =
      ⋃ z ∈ s, {x | (z : ℝ) - 1 < Real.log (f x) / Real.log (1 + ε / 12) ∧
        Real.log (f x) / Real.log (1 + ε / 12) ≤ z} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨_, hx, Int.ceil_eq_iff.mp rfl⟩,
      fun ⟨z, hz, hlt, hle⟩ ↦ (Int.ceil_eq_iff.mpr ⟨hlt, hle⟩).symm ▸ hz⟩
  rw [heq]
  refine MeasurableSet.iUnion fun z ↦ MeasurableSet.iUnion fun _ ↦ ?_
  have hlog : Measurable fun x ↦ Real.log (f x) / Real.log (1 + ε / 12) :=
    (Real.measurable_log.comp hf).div_const _
  exact (measurableSet_lt measurable_const hlog).inter (measurableSet_le hlog measurable_const)

private lemma measurable_mat_mul_bs {α : Type*} [MeasurableSpace α] {a b c : Type*}
    [Fintype b] (M₁ : α → Matrix a b ℝ) (M₂ : α → Matrix b c ℝ)
    (h1 : ∀ i j, Measurable fun x ↦ M₁ x i j) (h2 : ∀ i j, Measurable fun x ↦ M₂ x i j)
    (i : a) (j : c) : Measurable fun x ↦ (M₁ x * M₂ x) i j := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun l _ ↦ (h1 i l).mul (h2 l j)

private lemma measurable_binSearchWinStep {n : ℕ} {α : Type*} [MeasurableSpace α]
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty) (ε δ : ℝ)
    (k₀ : Bool × ℤ) (w₀ : Bool × ℕ × ℕ)
    (sketch : α → Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (hsk : ∀ a b, Measurable fun x ↦ sketch x a b)
    (W_chk : α → Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (hW : ∀ a b, Measurable fun x ↦ W_chk x a b)
    (ω_z : α → TwoSidedSimSpace F (binSearchEps ε) (binSearchDelta F ε δ))
    (hω : Measurable ω_z)
    (ans_t : α → Fin (twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)) →
      Fin n → ℝ)
    (hans : Measurable ans_t) :
    Measurable fun x ↦
      binSearchWinStep F hF ε δ k₀ w₀ (sketch x) (W_chk x) (ω_z x) (ans_t x) := by
  classical
  rcases w₀ with ⟨b, L, R⟩
  cases b
  · simp only [binSearchWinStep, Bool.not_false, ↓reduceIte]
    exact measurable_const
  · dsimp only [binSearchWinStep]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let z := binSearchMid L R (binSearchMaxIdx F ε)
    let M_z := binSearchBound F ε k₀ z.1
    have hB : Measurable fun x ↦
        (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z).output
          (ω_z x) (ans_t x) :=
      measurable_alg_output_comp
        (isMeasurable_twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z) hω hans
    have hnorm : Measurable fun x ↦
        open scoped Matrix.Norms.Frobenius in
          ‖W_chk x -
            ((twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z).output
              (ω_z x) (ans_t x)) * sketch x‖ :=
      measurable_frobeniusNorm _ fun r c ↦ (hW r c).sub (measurable_mat_mul_bs _ sketch
        (fun a b ↦ (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hB)) hsk r c)
    have hok : MeasurableSet {x |
        (open scoped Matrix.Norms.Frobenius in
          ‖W_chk x -
            ((twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z).output
              (ω_z x) (ans_t x)) * sketch x‖) ≤ (3 + ε / 6) * M_z} :=
      measurableSet_le hnorm measurable_const
    exact measurable_apply_of_countable (β := Bool) (γ := Bool × ℕ × ℕ)
      (measurable_decide_set hok)
      (g := fun ok _ ↦ binSearchNextWin (binSearchMaxIdx F ε) (true, L, R) ok)
      fun _ ↦ measurable_const

private lemma measurable_binSearchFullStep {n : ℕ} {α : Type*} [MeasurableSpace α]
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty) (ε δ : ℝ)
    (k₀ : Bool × ℤ) (w₀ : Bool × ℕ × ℕ)
    (best : α → Bool × Matrix (Fin n) (Fin n) ℝ) (hbest : Measurable best)
    (sketch : α → Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (hsk : ∀ a b, Measurable fun x ↦ sketch x a b)
    (W_chk : α → Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (hW : ∀ a b, Measurable fun x ↦ W_chk x a b)
    (ω_z : α → TwoSidedSimSpace F (binSearchEps ε) (binSearchDelta F ε δ))
    (hω : Measurable ω_z)
    (ans_t : α → Fin (twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)) →
      Fin n → ℝ)
    (hans : Measurable ans_t) :
    Measurable fun x ↦
      binSearchFullStep F hF ε δ k₀ w₀ (best x) (sketch x) (W_chk x) (ω_z x) (ans_t x) := by
  classical
  rcases w₀ with ⟨b, L, R⟩
  cases b
  · simp only [binSearchFullStep, Bool.not_false, ↓reduceIte]
    exact measurable_const.prodMk hbest
  · dsimp only [binSearchFullStep]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let z := binSearchMid L R (binSearchMaxIdx F ε)
    let M_z := binSearchBound F ε k₀ z.1
    have hB : Measurable fun x ↦
        (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z).output
          (ω_z x) (ans_t x) :=
      measurable_alg_output_comp
        (isMeasurable_twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z) hω hans
    have hnormB : Measurable fun x ↦
        open scoped Matrix.Norms.Frobenius in
          ‖W_chk x -
            ((twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z).output
              (ω_z x) (ans_t x)) * sketch x‖ :=
      measurable_frobeniusNorm _ fun r c ↦ (hW r c).sub (measurable_mat_mul_bs _ sketch
        (fun a b ↦ (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hB)) hsk r c)
    have hbest2 : Measurable fun x ↦ (best x).2 := measurable_snd.comp hbest
    have hnormBest : Measurable fun x ↦
        open scoped Matrix.Norms.Frobenius in ‖W_chk x - (best x).2 * sketch x‖ :=
      measurable_frobeniusNorm _ fun r c ↦ (hW r c).sub (measurable_mat_mul_bs _ sketch
        (fun a b ↦ (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hbest2)) hsk r c)
    have hok_pred : MeasurableSet {x |
        (open scoped Matrix.Norms.Frobenius in
          ‖W_chk x -
            ((twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z).output
              (ω_z x) (ans_t x)) * sketch x‖) ≤ (3 + ε / 6) * M_z} :=
      measurableSet_le hnormB measurable_const
    have hok : MeasurableSet {x |
        decide ((open scoped Matrix.Norms.Frobenius in
          ‖W_chk x -
            ((twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z).output
              (ω_z x) (ans_t x)) * sketch x‖) ≤ (3 + ε / 6) * M_z) = true} :=
      (measurable_decide_set hok_pred) (measurableSet_singleton true)
    have hnb : MeasurableSet {x | (!(best x).1) = true} := by
      rw [show {x | (!(best x).1) = true} = (fun x ↦ (best x).1) ⁻¹' {false} by
        ext x; simp]
      exact (measurable_fst.comp hbest) (measurableSet_singleton false)
    refine Measurable.prodMk
      (measurable_apply_of_countable (β := Bool) (γ := Bool × ℕ × ℕ)
        (measurable_decide_set hok_pred)
        (g := fun ok _ ↦ binSearchNextWin (binSearchMaxIdx F ε) (true, L, R) ok)
        fun _ ↦ measurable_const) ?_
    refine Measurable.ite hok ?_ hbest
    refine Measurable.ite hnb (measurable_const.prodMk hB) ?_
    exact Measurable.ite (measurableSet_lt hnormB hnormBest) (measurable_const.prodMk hB) hbest

private lemma measurable_binSearchWindowAt {n : ℕ} {α : Type*} [MeasurableSpace α]
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty) (ε δ : ℝ) {k : ℕ}
    (hk0 : coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ ≤ k)
    (ω : α → BinarySearchSpace F ε δ) (hω : Measurable ω)
    (k_init : α → Bool × ℤ) (hk_init : Measurable k_init)
    (W_chk : α → Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (hW : ∀ a b, Measurable fun x ↦ W_chk x a b)
    (prev : α → Fin k → Fin n → ℝ) (hprev : Measurable prev) :
    ∀ (t : ℕ) (ht : coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
      t * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) ≤ k),
      Measurable fun x ↦
        binSearchWindowAt F hF ε δ (ω x) (k_init x) (W_chk x) hk0 (prev x) t ht
  | 0, _ => measurable_const
  | t + 1, ht => by
    let q₀ := coarseOptQueries (δ / 2); let ℓ := binSearchCheckCols F ε δ
    let q_sim := twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)
    have ht0 : q₀ + ℓ + t * q_sim ≤ k := ht.trans' (by nlinarith)
    have ih := measurable_binSearchWindowAt F hF ε δ hk0 ω hω k_init hk_init W_chk hW prev hprev
      t ht0
    have hidx : ∀ j : Fin q_sim, q₀ + ℓ + t * q_sim + j.1 < k := fun j ↦ by
      calc q₀ + ℓ + t * q_sim + j.1 < q₀ + ℓ + t * q_sim + q_sim := Nat.add_lt_add_left j.isLt _
        _ = q₀ + ℓ + (t + 1) * q_sim := by ring
        _ ≤ k := ht
    dsimp only [binSearchWindowAt]
    refine measurable_apply_of_countable (β := (Bool × ℤ) × (Bool × ℕ × ℕ)) (γ := Bool × ℕ × ℕ)
      (hk_init.prodMk ih)
      (g := fun key x ↦
        binSearchWinStep F hF ε δ key.1 key.2
          (scaledRademacherSketch n ℓ fun c r ↦ (ω x).2.1 (c, r))
          (W_chk x)
          ((ω x).2.2 (binSearchMid key.2.2.1 key.2.2.2 (binSearchMaxIdx F ε)))
          (fun j ↦ prev x ⟨q₀ + ℓ + t * q_sim + j.1, hidx j⟩))
      fun ⟨k₀, w₀⟩ ↦ measurable_binSearchWinStep F hF ε δ k₀ w₀
        (fun x ↦ scaledRademacherSketch n ℓ fun c r ↦ (ω x).2.1 (c, r))
        (fun a b ↦ by
          simp only [scaledRademacherSketch_apply]
          exact ((measurable_pi_apply (b, a)).comp (measurable_fst.comp (measurable_snd.comp
            hω))).div_const _)
        W_chk hW
        (fun x ↦ (ω x).2.2 (binSearchMid w₀.2.1 w₀.2.2 (binSearchMaxIdx F ε)))
        ((measurable_pi_apply _).comp (measurable_snd.comp (measurable_snd.comp hω)))
        (fun x j ↦ prev x ⟨q₀ + ℓ + t * q_sim + j.1, hidx j⟩)
        (measurable_pi_iff.mpr fun j ↦
          (measurable_pi_apply (⟨q₀ + ℓ + t * q_sim + j.1, hidx j⟩ : Fin k)).comp hprev)

private lemma measurable_binSearchFinalLoop {n : ℕ} {α : Type*} [MeasurableSpace α]
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty) (ε δ : ℝ)
    (ω : α → BinarySearchSpace F ε δ) (hω : Measurable ω)
    (k_init : α → Bool × ℤ) (hk_init : Measurable k_init)
    (W_chk : α → Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (hW : ∀ a b, Measurable fun x ↦ W_chk x a b)
    (answers : α → Fin (coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
      binSearchIters F ε * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)) →
        Fin n → ℝ)
    (hans : Measurable answers) :
    ∀ (t : ℕ) (ht : t ≤ binSearchIters F ε),
      Measurable fun x ↦
        binSearchFinalLoop F hF ε δ (ω x) (k_init x) (W_chk x) (answers x) t ht
  | 0, _ => measurable_const
  | t + 1, ht => by
    let q₀ := coarseOptQueries (δ / 2); let ℓ := binSearchCheckCols F ε δ
    let q_sim := twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)
    let m := q₀ + ℓ + binSearchIters F ε * q_sim
    have ih := measurable_binSearchFinalLoop F hF ε δ ω hω k_init hk_init W_chk hW answers hans
      t (Nat.le_of_succ_le ht)
    have hidx : ∀ j : Fin q_sim, q₀ + ℓ + t * q_sim + j.1 < m := fun j ↦ by
      calc q₀ + ℓ + t * q_sim + j.1 < q₀ + ℓ + t * q_sim + q_sim := Nat.add_lt_add_left j.isLt _
        _ = q₀ + ℓ + (t + 1) * q_sim := by ring
        _ ≤ m := Nat.add_le_add_left (Nat.mul_le_mul_right q_sim ht) _
    dsimp only [binSearchFinalLoop]
    refine measurable_apply_of_countable (β := (Bool × ℤ) × (Bool × ℕ × ℕ))
      (γ := (Bool × ℕ × ℕ) × (Bool × Matrix (Fin n) (Fin n) ℝ))
      (hk_init.prodMk (measurable_fst.comp ih))
      (g := fun key x ↦
        binSearchFullStep F hF ε δ key.1 key.2
          (binSearchFinalLoop F hF ε δ (ω x) (k_init x) (W_chk x) (answers x) t
            (Nat.le_of_succ_le ht)).2
          (scaledRademacherSketch n ℓ fun c r ↦ (ω x).2.1 (c, r)) (W_chk x)
          ((ω x).2.2 (binSearchMid key.2.2.1 key.2.2.2 (binSearchMaxIdx F ε)))
          (fun j ↦ answers x ⟨q₀ + ℓ + t * q_sim + j.1, hidx j⟩))
      fun ⟨k₀, w₀⟩ ↦ measurable_binSearchFullStep F hF ε δ k₀ w₀
        (fun x ↦ (binSearchFinalLoop F hF ε δ (ω x) (k_init x) (W_chk x) (answers x) t
          (Nat.le_of_succ_le ht)).2)
        (measurable_snd.comp ih)
        (fun x ↦ scaledRademacherSketch n ℓ fun c r ↦ (ω x).2.1 (c, r))
        (fun a b ↦ by
          simp only [scaledRademacherSketch_apply]
          exact ((measurable_pi_apply (b, a)).comp (measurable_fst.comp (measurable_snd.comp
            hω))).div_const _)
        W_chk hW
        (fun x ↦ (ω x).2.2 (binSearchMid w₀.2.1 w₀.2.2 (binSearchMaxIdx F ε)))
        ((measurable_pi_apply _).comp (measurable_snd.comp (measurable_snd.comp hω)))
        (fun x j ↦ answers x ⟨q₀ + ℓ + t * q_sim + j.1, hidx j⟩)
        (measurable_pi_iff.mpr fun j ↦
          (measurable_pi_apply (⟨q₀ + ℓ + t * q_sim + j.1, hidx j⟩ : Fin m)).comp hans)

private lemma isMeasurable_binSearchCoreAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) : (binSearchCoreAlg F hF ε δ).IsMeasurable := by
  classical
  let q₀ := coarseOptQueries (δ / 2); let ℓ := binSearchCheckCols F ε δ
  let q_sim := twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)
  let m := q₀ + ℓ + binSearchIters F ε * q_sim
  refine ⟨fun k ↦ ?_, ?_⟩
  · dsimp only [binSearchCoreAlg]
    split_ifs with hk0 hk1
    · exact measurable_alg_step_comp (isMeasurable_coarseOptAlg F hF (δ / 2)) ⟨k.1, hk0⟩
        (measurable_fst.comp measurable_fst)
        (measurable_pi_iff.mpr fun j ↦
          (measurable_pi_apply (⟨j.1, j.isLt⟩ : Fin k.1)).comp measurable_snd)
    · refine Measurable.prodMk measurable_const (measurable_pi_iff.mpr fun row ↦ ?_)
      exact (((measurable_pi_apply _).comp (measurable_fst.comp (measurable_snd.comp
        measurable_fst))).div_const _)
    · have hk_ge : q₀ + ℓ ≤ k.1 := by omega
      have hq_pos : 0 < q_sim := by
        by_contra h0
        have hq0 : q_sim = 0 := by omega
        have hk : k.1 < q₀ + ℓ + binSearchIters F ε * q_sim := k.isLt
        rw [hq0, mul_zero, add_zero] at hk
        exact hk1 hk
      let t := (k.1 - (q₀ + ℓ)) / q_sim; let j := (k.1 - (q₀ + ℓ)) % q_sim
      have hdiv_eq : t * q_sim + j = k.1 - (q₀ + ℓ) := by
        dsimp only [t, j]
        rw [mul_comm]; exact Nat.div_add_mod _ _
      have ht_bnd : q₀ + ℓ + t * q_sim ≤ k.1 := by omega
      have hj_lt : j < q_sim := Nat.mod_lt _ hq_pos
      have hk_init : Measurable fun p : BinarySearchSpace F ε δ × (Fin k.1 → Fin n → ℝ) ↦
          binSearchInitKey ε ((coarseOptAlg F hF (δ / 2)).output p.1.1
            (extractSub 0 (by omega) p.2)) :=
        measurable_binSearchInitKey ε
          (measurable_alg_output_comp (isMeasurable_coarseOptAlg F hF (δ / 2))
            (measurable_fst.comp measurable_fst)
            ((measurable_extractSub 0 _).comp measurable_snd))
      have hW (a : Fin n) (b : Fin ℓ) :
          Measurable fun p : BinarySearchSpace F ε δ × (Fin k.1 → Fin n → ℝ) ↦
            matFromCols (extractSub q₀ hk_ge p.2) a b := by
        simp only [matFromCols_apply, extractSub]
        exact (measurable_pi_apply a).comp ((measurable_pi_apply _).comp measurable_snd)
      have hw := measurable_binSearchWindowAt F hF ε δ hk_ge Prod.fst measurable_fst _ hk_init
        _ hW Prod.snd measurable_snd t ht_bnd
      refine measurable_apply_of_countable (β := (Bool × ℤ) × (Bool × ℕ × ℕ))
        (γ := Bool × (Fin n → ℝ)) (hk_init.prodMk hw)
        (g := fun key p ↦
          if !key.2.1 then (false, 0)
          else
            let z := binSearchMid key.2.2.1 key.2.2.2 (binSearchMaxIdx F ε)
            let M_z := binSearchBound F ε key.1 z.1
            let subPrev : Fin j → Fin n → ℝ := fun a ↦ p.2 ⟨q₀ + ℓ + t * q_sim + a.1, by omega⟩
            (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z).step ⟨j, hj_lt⟩
              (p.1.2.2 z) subPrev) fun ⟨k₀, w₀⟩ ↦ ?_
      rcases w₀ with ⟨b, L, R⟩
      cases b
      · exact measurable_const
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        let z := binSearchMid L R (binSearchMaxIdx F ε)
        let M_z := binSearchBound F ε k₀ z.1
        exact measurable_alg_step_comp
          (isMeasurable_twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z)
          ⟨j, hj_lt⟩
          ((measurable_pi_apply z).comp (measurable_snd.comp (measurable_snd.comp
            measurable_fst)))
          (measurable_pi_iff.mpr fun a ↦
            (measurable_pi_apply (⟨q₀ + ℓ + t * q_sim + a.1, by omega⟩ : Fin k.1)).comp
              measurable_snd)
  · have hk_init : Measurable fun p : BinarySearchSpace F ε δ × (Fin m → Fin n → ℝ) ↦
        binSearchInitKey ε ((coarseOptAlg F hF (δ / 2)).output p.1.1
          (extractSub 0 (by dsimp only [q₀, ℓ, m]; omega) p.2)) :=
      measurable_binSearchInitKey ε
        (measurable_alg_output_comp (isMeasurable_coarseOptAlg F hF (δ / 2))
          (measurable_fst.comp measurable_fst) ((measurable_extractSub 0 _).comp measurable_snd))
    have hW (a : Fin n) (b : Fin ℓ) :
        Measurable fun p : BinarySearchSpace F ε δ × (Fin m → Fin n → ℝ) ↦
          matFromCols (extractSub q₀ (by dsimp only [q₀, ℓ, m]; omega) p.2) a b := by
      simp only [matFromCols_apply, extractSub]
      exact (measurable_pi_apply a).comp ((measurable_pi_apply _).comp measurable_snd)
    have hloop := measurable_binSearchFinalLoop F hF ε δ Prod.fst measurable_fst _ hk_init
      _ hW Prod.snd measurable_snd (binSearchIters F ε) le_rfl
    dsimp only [binSearchCoreAlg]
    exact Measurable.ite ((measurable_fst.comp (measurable_snd.comp hloop))
      (measurableSet_singleton true)) (measurable_snd.comp (measurable_snd.comp hloop))
      measurable_const

/-- `binSearchAlg` is jointly measurable. -/
theorem isMeasurable_binSearchAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) : (binSearchAlg F hF ε δ).IsMeasurable := by
  dsimp only [binSearchAlg]
  split_ifs with h1
  · exact AdaptiveMatvecAlg.isMeasurable_castQueries _ ⟨fun k ↦ Fin.elim0 k, measurable_const⟩
  · exact AdaptiveMatvecAlg.isMeasurable_castQueries _ (isMeasurable_binSearchCoreAlg F hF ε δ)

end Algorithm

end Papers.arxiv_2507_19290
