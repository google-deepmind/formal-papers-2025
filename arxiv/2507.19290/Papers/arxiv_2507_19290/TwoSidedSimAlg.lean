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


public import Papers.arxiv_2507_19290.TwoSidedSimParams

import all Papers.arxiv_2507_19290.HutchinsonSketching
import all Papers.arxiv_2507_19290.QueryModel
import all Papers.arxiv_2507_19290.TwoSidedSimParams

/-!
# Two-Sided Iterative Candidate Refinement Algorithm

Formalizes the adaptive two-sided algorithm (`\label{alg:two_sided_simulation}`,
`main.tex` L443–483): `twoSidedCoreAlg`, `twoSidedSimAlg`,
its product probability measure `twoSidedSimMeasure`, joint measurability
`isMeasurable_twoSidedSimAlg`, and membership `twoSidedSimAlg_run_mem`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2507_19290

/-! ### 3. Two-Sided Simulation Algorithm and Measurability -/

section Algorithm

/-- Independent right-sketch randomness space `Π^{i, j}` for `16 ≤ |F|`. -/
abbrev TwoSidedCoreRightSpace {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :=
  Fin (twoSidedCoreRounds F + 1) × Fin (twoSidedCoreRightSketches F) →
    Fin (twoSidedCoreRightCols F ε δ) × Fin n → ℝ

/-- Representative-sampling randomness space across all `s + 1` outer rounds. -/
abbrev TwoSidedCoreSampleSpace {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (δ : ℝ) :=
  Fin (twoSidedCoreRounds F + 1) → Fin (twoSidedCoreSampleSize F δ) → Fin F.card.factorial

/-- Left-sketch randomness space `Ψ` for `16 ≤ |F|`. -/
abbrev TwoSidedCoreLeftSpace {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :=
  Fin (twoSidedCoreLeftCols F ε δ) × Fin n → ℝ

/-- Combined randomness space for the `16 ≤ |F|` two-sided simulation core. -/
abbrev TwoSidedCoreSpace {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :=
  (TwoSidedCoreRightSpace F ε δ × TwoSidedCoreSampleSpace F δ) ×
    TwoSidedCoreLeftSpace F ε δ

/-- Joint randomness space for `twoSidedSimAlg`. -/
abbrev TwoSidedSimSpace {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :=
  (Fin (oneSidedHutchQueries F ε δ) × Fin n → ℝ) × TwoSidedCoreSpace F ε δ

/-- Product Rademacher measure on `TwoSidedCoreRightSpace F ε δ`. -/
def twoSidedCoreRightMeasure {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    Measure (TwoSidedCoreRightSpace F ε δ) :=
  Measure.pi fun _ ↦ rademacherSketchMeasure n (twoSidedCoreRightCols F ε δ)

/-- Definitional unfolding of `twoSidedCoreRightMeasure`. -/
lemma twoSidedCoreRightMeasure_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    twoSidedCoreRightMeasure F ε δ =
      Measure.pi fun _ ↦ rademacherSketchMeasure n (twoSidedCoreRightCols F ε δ) := by rfl

instance instIsProbabilityMeasure_twoSidedCoreRightMeasure {n : ℕ}
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    IsProbabilityMeasure (twoSidedCoreRightMeasure F ε δ) := by
  dsimp only [twoSidedCoreRightMeasure]; infer_instance

/-- Uniform i.i.d. sampling measure on `TwoSidedCoreSampleSpace F δ`. -/
def twoSidedCoreSampleMeasure {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (δ : ℝ) :
    Measure (TwoSidedCoreSampleSpace F δ) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin F.card.factorial))

/-- Definitional unfolding of `twoSidedCoreSampleMeasure`. -/
lemma twoSidedCoreSampleMeasure_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (δ : ℝ) :
    twoSidedCoreSampleMeasure F δ =
      Measure.pi fun _ ↦ Measure.pi fun _ ↦
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin F.card.factorial)) := by rfl

instance instIsProbabilityMeasure_twoSidedCoreSampleMeasure {n : ℕ}
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (δ : ℝ) :
    IsProbabilityMeasure (twoSidedCoreSampleMeasure F δ) := by
  dsimp only [twoSidedCoreSampleMeasure]
  let _ : Nonempty (Fin F.card.factorial) := ⟨⟨0, Nat.factorial_pos F.card⟩⟩
  have : IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin F.card.factorial))) :=
    ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  infer_instance

/-- Product probability measure for the `16 ≤ |F|` two-sided simulation core. -/
def twoSidedCoreMeasure {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    Measure (TwoSidedCoreSpace F ε δ) :=
  ((twoSidedCoreRightMeasure F ε δ).prod (twoSidedCoreSampleMeasure F δ)).prod
    (rademacherSketchMeasure n (twoSidedCoreLeftCols F ε δ))

/-- Definitional unfolding of `twoSidedCoreMeasure`. -/
lemma twoSidedCoreMeasure_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    twoSidedCoreMeasure F ε δ =
      ((twoSidedCoreRightMeasure F ε δ).prod (twoSidedCoreSampleMeasure F δ)).prod
        (rademacherSketchMeasure n (twoSidedCoreLeftCols F ε δ)) := by rfl

instance instIsProbabilityMeasure_twoSidedCoreMeasure {n : ℕ}
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    IsProbabilityMeasure (twoSidedCoreMeasure F ε δ) := by
  rw [twoSidedCoreMeasure_def]; infer_instance

/-- Canonical probability measure for `twoSidedSimAlg` across all family sizes. -/
def twoSidedSimMeasure {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    Measure (TwoSidedSimSpace F ε δ) :=
  (rademacherSketchMeasure n (oneSidedHutchQueries F ε δ)).prod (twoSidedCoreMeasure F ε δ)

/-- Definitional unfolding of `twoSidedSimMeasure`. -/
lemma twoSidedSimMeasure_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    twoSidedSimMeasure F ε δ =
      (rademacherSketchMeasure n (oneSidedHutchQueries F ε δ)).prod
        (twoSidedCoreMeasure F ε δ) := by rfl

instance instIsProbabilityMeasure_twoSidedSimMeasure {n : ℕ}
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    IsProbabilityMeasure (twoSidedSimMeasure F ε δ) := by
  rw [twoSidedSimMeasure_def]; infer_instance

/-- Positivity of `twoSidedCoreRightSketches F`. -/
lemma twoSidedCoreRightSketches_pos {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) :
    0 < twoSidedCoreRightSketches F := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)

/-- Positivity of `twoSidedCoreRightCols F ε δ`. -/
lemma twoSidedCoreRightCols_pos {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (ε δ : ℝ) : 0 < twoSidedCoreRightCols F ε δ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)

/-- Positivity of `twoSidedCoreSampleSize F δ`. -/
lemma twoSidedCoreSampleSize_pos {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (δ : ℝ) : 0 < twoSidedCoreSampleSize F δ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)

/-- Positivity of `twoSidedCoreLeftCols F ε δ`. -/
lemma twoSidedCoreLeftCols_pos {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (ε δ : ℝ) : 0 < twoSidedCoreLeftCols F ε δ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)

/-- `(i, j)`-th right scaled Rademacher sketch `Π^{i, j}`. -/
def coreRightSketch {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ)
    (ωR : TwoSidedCoreRightSpace F ε δ) (i : Fin (twoSidedCoreRounds F + 1))
    (j : Fin (twoSidedCoreRightSketches F)) :
    Matrix (Fin n) (Fin (twoSidedCoreRightCols F ε δ)) ℝ :=
  scaledRademacherSketch n (twoSidedCoreRightCols F ε δ) fun col row ↦ ωR (i, j) (col, row)

/-- Entry formula for `coreRightSketch`. -/
lemma coreRightSketch_apply {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ)
    (ωR : TwoSidedCoreRightSpace F ε δ) (i : Fin (twoSidedCoreRounds F + 1))
    (j : Fin (twoSidedCoreRightSketches F)) (row : Fin n)
    (col : Fin (twoSidedCoreRightCols F ε δ)) :
    coreRightSketch F ε δ ωR i j row col =
      ωR (i, j) (col, row) / √(twoSidedCoreRightCols F ε δ : ℝ) := by
  simp only [coreRightSketch, scaledRademacherSketch_apply]

/-- Left scaled Rademacher sketch `Ψ`. -/
def coreLeftSketch {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ)
    (ωL : TwoSidedCoreLeftSpace F ε δ) :
    Matrix (Fin n) (Fin (twoSidedCoreLeftCols F ε δ)) ℝ :=
  scaledRademacherSketch n (twoSidedCoreLeftCols F ε δ) fun col row ↦ ωL (col, row)

/-- Entry formula for `coreLeftSketch`. -/
lemma coreLeftSketch_apply {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ)
    (ωL : TwoSidedCoreLeftSpace F ε δ) (row : Fin n)
    (col : Fin (twoSidedCoreLeftCols F ε δ)) :
    coreLeftSketch F ε δ ωL row col = ωL (col, row) / √(twoSidedCoreLeftCols F ε δ : ℝ) := by
  simp only [coreLeftSketch, scaledRademacherSketch_apply]

/-- Best sampled representative `(E_{i, j}, R^{i, j})` for sketch `Rj`. -/
def coreRepPair {n K q m ℓ : ℕ} (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (mask : Fin K → Bool)
    (W : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin m) ℝ)
    (Rj : Matrix (Fin n) (Fin ℓ) ℝ) (u : Fin q → Fin K.factorial) : ℝ × Fin K :=
  finArgminPair q hq
    (fun t ↦ open scoped Matrix.Norms.Frobenius in
      ‖W * Rj - Ψᵀ * mat (maskSampleIdx hK mask (u t)) * Rj‖)
    (fun t ↦ maskSampleIdx hK mask (u t))

/-- Selects an active sketch index `j*` with `E_{i, j*} > (1 + ε/6) M`. -/
def corePickJStar {n K r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ) (mask : Fin K → Bool)
    (W : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin m) ℝ)
    (Rmat : Fin r → Matrix (Fin n) (Fin ℓ) ℝ) (u : Fin q → Fin K.factorial) : Bool × Fin r :=
  let badMask (j : Fin r) : Bool := by
    classical exact decide ((1 + ε / 6) * M < (coreRepPair hq hK mat mask W Ψ (Rmat j) u).1)
  by classical
  exact if ∃ j : Fin r, badMask j = true then (true, finPickFirstTrue r hr badMask)
  else (false, ⟨0, hr⟩)

/-- Definitional unfolding of `corePickJStar`. -/
lemma corePickJStar_def {n K r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ) (mask : Fin K → Bool)
    (W : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin m) ℝ)
    (Rmat : Fin r → Matrix (Fin n) (Fin ℓ) ℝ) (u : Fin q → Fin K.factorial) :
    corePickJStar hr hq hK mat ε M mask W Ψ Rmat u =
      let badMask (j : Fin r) : Bool := by
        classical exact decide ((1 + ε / 6) * M < (coreRepPair hq hK mat mask W Ψ (Rmat j) u).1)
      (by
        classical
        exact if ∃ j : Fin r, badMask j = true then (true, finPickFirstTrue r hr badMask)
        else (false, ⟨0, hr⟩)) := by rfl

/-- Selects final candidate `B̃` minimizing `max_j ‖R^{i, j} Π^{i, j} - B Π^{i, j}‖_F`. -/
def coreBestIdx {n K r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (mask : Fin K → Bool)
    (W : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin m) ℝ)
    (Rmat : Fin r → Matrix (Fin n) (Fin ℓ) ℝ) (u : Fin q → Fin K.factorial) : Fin K :=
  let rep (j : Fin r) := coreRepPair hq hK mat mask W Ψ (Rmat j) u
  maskBestIdx hK mask fun idx ↦ finMax r hr fun j ↦
    open scoped Matrix.Norms.Frobenius in ‖mat (rep j).2 * Rmat j - mat idx * Rmat j‖

/-- Single adaptive round transition of the two-sided simulation loop. -/
def coreNextState {n K r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (st : Bool × Fin K × (Fin K → Bool)) (W : Matrix (Fin m) (Fin n) ℝ)
    (Ψ : Matrix (Fin n) (Fin m) ℝ) (Rmat : Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    (u : Fin q → Fin K.factorial) (Z_fn : Fin r → Matrix (Fin n) (Fin ℓ) ℝ) :
    Bool × Fin K × (Fin K → Bool) :=
  if st.1 then st
  else let pick := corePickJStar hr hq hK mat ε M st.2.2 W Ψ Rmat u
    if pick.1 then
      (false, st.2.1, fun idx ↦ st.2.2 idx && by
        classical exact decide ((open scoped Matrix.Norms.Frobenius in
          ‖Z_fn pick.2 - mat idx * Rmat pick.2‖) ≤ (1 + ε / 12) * M))
    else (true, coreBestIdx hr hq hK mat st.2.2 W Ψ Rmat u, st.2.2)

/-- Definitional unfolding of `coreNextState`. -/
lemma coreNextState_def {n K r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (st : Bool × Fin K × (Fin K → Bool)) (W : Matrix (Fin m) (Fin n) ℝ)
    (Ψ : Matrix (Fin n) (Fin m) ℝ) (Rmat : Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    (u : Fin q → Fin K.factorial) (Z_fn : Fin r → Matrix (Fin n) (Fin ℓ) ℝ) :
    coreNextState hr hq hK mat ε M st W Ψ Rmat u Z_fn =
      if st.1 then st
      else let pick := corePickJStar hr hq hK mat ε M st.2.2 W Ψ Rmat u
        if pick.1 then
          (false, st.2.1, fun idx ↦ st.2.2 idx && by
            classical exact decide ((open scoped Matrix.Norms.Frobenius in
              ‖Z_fn pick.2 - mat idx * Rmat pick.2‖) ≤ (1 + ε / 12) * M))
        else (true, coreBestIdx hr hq hK mat st.2.2 W Ψ Rmat u, st.2.2) := by rfl

/-- Iterates `coreNextState` for `t ≤ s + 1` rounds. -/
def coreRunRounds {n K s r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin m) ℝ)
    (Rmat : Fin (s + 1) → Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    (u : Fin (s + 1) → Fin q → Fin K.factorial)
    (Z_fn : Fin (s + 1) → Fin r → Matrix (Fin n) (Fin ℓ) ℝ) :
    (t : ℕ) → t ≤ s + 1 → Bool × Fin K × (Fin K → Bool)
  | 0, _ => (false, ⟨0, hK⟩, fun _ ↦ true)
  | t + 1, ht =>
    let prev := coreRunRounds hr hq hK mat ε M W Ψ Rmat u Z_fn t (Nat.le_of_succ_le ht)
    let i : Fin (s + 1) := ⟨t, ht⟩
    coreNextState hr hq hK mat ε M prev W Ψ (Rmat i) (u i) (Z_fn i)

/-- Base case `t = 0` of `coreRunRounds`. -/
lemma coreRunRounds_zero {n K s r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin m) ℝ)
    (Rmat : Fin (s + 1) → Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    (u : Fin (s + 1) → Fin q → Fin K.factorial)
    (Z_fn : Fin (s + 1) → Fin r → Matrix (Fin n) (Fin ℓ) ℝ) :
    coreRunRounds hr hq hK mat ε M W Ψ Rmat u Z_fn 0 (Nat.zero_le _) =
      (false, ⟨0, hK⟩, fun _ ↦ true) := by rfl

/-- Step case `t + 1` of `coreRunRounds`. -/
lemma coreRunRounds_succ {n K s r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin m) ℝ)
    (Rmat : Fin (s + 1) → Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    (u : Fin (s + 1) → Fin q → Fin K.factorial)
    (Z_fn : Fin (s + 1) → Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    (t : ℕ) (ht : t + 1 ≤ s + 1) :
    coreRunRounds hr hq hK mat ε M W Ψ Rmat u Z_fn (t + 1) ht =
      coreNextState hr hq hK mat ε M
        (coreRunRounds hr hq hK mat ε M W Ψ Rmat u Z_fn t (Nat.le_of_succ_le ht))
        W Ψ (Rmat ⟨t, ht⟩) (u ⟨t, ht⟩) (Z_fn ⟨t, ht⟩) := by rfl

/-- Extracts the left sketch response matrix `W = Ψᵀ A` from query history. -/
def extractW {k m n : ℕ} (hm : m ≤ k) (prev : Fin k → Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (matFromCols fun a : Fin m ↦ prev ⟨a.1, lt_of_lt_of_le a.isLt hm⟩)ᵀ

/-- Entry formula for `extractW`. -/
lemma extractW_apply {k m n : ℕ} (hm : m ≤ k) (prev : Fin k → Fin n → ℝ)
    (a : Fin m) (b : Fin n) :
    extractW hm prev a b = prev ⟨a.1, lt_of_lt_of_le a.isLt hm⟩ b := by
  simp only [extractW, Matrix.transpose_apply, matFromCols_apply]

/-- Extracts the round-`t` right sketch response `Z_t = A Π^{t, j*}` from query history. -/
def extractZ {k n : ℕ} (m ℓ s : ℕ) (prev : Fin k → Fin n → ℝ) (t : Fin (s + 1)) :
    Matrix (Fin n) (Fin ℓ) ℝ :=
  matFromCols fun col : Fin ℓ ↦
    if h : m + t.1 * ℓ + col.1 < k then prev ⟨m + t.1 * ℓ + col.1, h⟩ else 0

/-- Entry formula for `extractZ`. -/
lemma extractZ_apply {k n : ℕ} (m ℓ s : ℕ) (prev : Fin k → Fin n → ℝ) (t : Fin (s + 1))
    (row : Fin n) (col : Fin ℓ) :
    extractZ m ℓ s prev t row col =
      if h : m + t.1 * ℓ + col.1 < k then prev ⟨m + t.1 * ℓ + col.1, h⟩ row else 0 := by
  simp only [extractZ, matFromCols_apply]
  split_ifs <;> rfl

/-- Core two-sided adaptive simulation algorithm (`\label{alg:two_sided_simulation}`, L443) for
`16 ≤ |F|`, precomputing `W = Ψᵀ A` via `m` left queries and running `s + 1` adaptive rounds. -/
def twoSidedCoreAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (ε δ M : ℝ) :
    AdaptiveMatvecAlg n (twoSidedCoreQueries F ε δ)
      (TwoSidedCoreSpace F ε δ) (Matrix (Fin n) (Fin n) ℝ) where
  step k ω prev :=
    let mat : Fin F.card → Matrix (Fin n) (Fin n) ℝ := fun idx ↦ (finsetIdx F idx).1
    let hr := twoSidedCoreRightSketches_pos F; let hℓ := twoSidedCoreRightCols_pos F ε δ
    let hq := twoSidedCoreSampleSize_pos F δ
    if hk : k.1 < twoSidedCoreLeftCols F ε δ then
      (true, fun row ↦ ω.2 (⟨k.1, hk⟩, row) / √(twoSidedCoreLeftCols F ε δ : ℝ))
    else
      have hkm : k.1 < twoSidedCoreLeftCols F ε δ +
          (twoSidedCoreRounds F + 1) * twoSidedCoreRightCols F ε δ := by
        simpa [twoSidedCoreQueries_def] using k.isLt
      have hdiv : (k.1 - twoSidedCoreLeftCols F ε δ) / twoSidedCoreRightCols F ε δ <
          twoSidedCoreRounds F + 1 := (Nat.div_lt_iff_lt_mul hℓ).mpr (by omega)
      let i : Fin (twoSidedCoreRounds F + 1) :=
        ⟨(k.1 - twoSidedCoreLeftCols F ε δ) / twoSidedCoreRightCols F ε δ, hdiv⟩
      let col : Fin (twoSidedCoreRightCols F ε δ) :=
        ⟨(k.1 - twoSidedCoreLeftCols F ε δ) % twoSidedCoreRightCols F ε δ, Nat.mod_lt _ hℓ⟩
      let W := extractW (Nat.le_of_not_lt hk) prev
      let st := coreRunRounds hr hq hF.card_pos mat ε M W (coreLeftSketch F ε δ ω.2)
        (fun t j ↦ coreRightSketch F ε δ ω.1.1 t j) ω.1.2
        (fun t _ ↦ extractZ (twoSidedCoreLeftCols F ε δ) (twoSidedCoreRightCols F ε δ)
          (twoSidedCoreRounds F) prev t) i.1 i.isLt.le
      if st.1 then (false, 0)
      else
        let pick := corePickJStar hr hq hF.card_pos mat ε M st.2.2 W (coreLeftSketch F ε δ ω.2)
          (fun j ↦ coreRightSketch F ε δ ω.1.1 i j) (ω.1.2 i)
        if pick.1 then (false, fun row ↦ ω.1.1 (i, pick.2) (col, row) /
          √(twoSidedCoreRightCols F ε δ : ℝ))
        else (false, 0)
  output ω answers :=
    let mat : Fin F.card → Matrix (Fin n) (Fin n) ℝ := fun idx ↦ (finsetIdx F idx).1
    let st := coreRunRounds (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
      hF.card_pos mat ε M (extractW (Nat.le_add_right _ _) answers) (coreLeftSketch F ε δ ω.2)
      (fun t j ↦ coreRightSketch F ε δ ω.1.1 t j) ω.1.2
      (fun t _ ↦ extractZ (twoSidedCoreLeftCols F ε δ) (twoSidedCoreRightCols F ε δ)
        (twoSidedCoreRounds F) answers t) (twoSidedCoreRounds F + 1) le_rfl
    if st.1 then mat st.2.1 else mat ⟨0, hF.card_pos⟩

/-- Left-phase step formula for `twoSidedCoreAlg`. -/
lemma twoSidedCoreAlg_step_left {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (ε δ M : ℝ) (k : Fin (twoSidedCoreQueries F ε δ)) (hk : k.1 < twoSidedCoreLeftCols F ε δ)
    (ω : TwoSidedCoreSpace F ε δ) (prev : Fin k.1 → Fin n → ℝ) :
    (twoSidedCoreAlg F hF ε δ M).step k ω prev =
      (true, fun row ↦ ω.2 (⟨k.1, hk⟩, row) / √(twoSidedCoreLeftCols F ε δ : ℝ)) := by
  dsimp only [twoSidedCoreAlg]; simp only [hk, ↓reduceDIte]

/-- Right-phase step formula for `twoSidedCoreAlg`. -/
lemma twoSidedCoreAlg_step_right_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ M : ℝ) (k : Fin (twoSidedCoreQueries F ε δ))
    (hk : ¬k.1 < twoSidedCoreLeftCols F ε δ) (ω : TwoSidedCoreSpace F ε δ)
    (prev : Fin k.1 → Fin n → ℝ) :
    (twoSidedCoreAlg F hF ε δ M).step k ω prev =
      let mat : Fin F.card → Matrix (Fin n) (Fin n) ℝ := fun idx ↦ (finsetIdx F idx).1
      let Ψ := coreLeftSketch F ε δ ω.2
      let Rsk := fun t j ↦ coreRightSketch F ε δ ω.1.1 t j
      let hℓ := twoSidedCoreRightCols_pos F ε δ
      have hkm : k.1 < twoSidedCoreLeftCols F ε δ +
          (twoSidedCoreRounds F + 1) * twoSidedCoreRightCols F ε δ := by
        simpa [twoSidedCoreQueries_def] using k.isLt
      let i : Fin (twoSidedCoreRounds F + 1) :=
        ⟨(k.1 - twoSidedCoreLeftCols F ε δ) / twoSidedCoreRightCols F ε δ,
          (Nat.div_lt_iff_lt_mul hℓ).mpr (by omega)⟩
      let col : Fin (twoSidedCoreRightCols F ε δ) :=
        ⟨(k.1 - twoSidedCoreLeftCols F ε δ) % twoSidedCoreRightCols F ε δ, Nat.mod_lt _ hℓ⟩
      let W := extractW (Nat.le_of_not_lt hk) prev
      let st := coreRunRounds (twoSidedCoreRightSketches_pos F)
        (twoSidedCoreSampleSize_pos F δ) hF.card_pos mat ε M W Ψ Rsk ω.1.2
        (fun t _ ↦ extractZ (twoSidedCoreLeftCols F ε δ) (twoSidedCoreRightCols F ε δ)
          (twoSidedCoreRounds F) prev t) i.1 i.isLt.le
      if st.1 then (false, 0)
      else
        let pick := corePickJStar (twoSidedCoreRightSketches_pos F)
          (twoSidedCoreSampleSize_pos F δ) hF.card_pos mat ε M st.2.2 W Ψ (Rsk i) (ω.1.2 i)
        if pick.1 then (false, fun row ↦ Rsk i pick.2 row col) else (false, 0) := by
  dsimp only [twoSidedCoreAlg]; simp only [hk, ↓reduceDIte]; rfl

/-- Output unfolding of `twoSidedCoreAlg`. -/
lemma twoSidedCoreAlg_output_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (ε δ M : ℝ) (ω : TwoSidedCoreSpace F ε δ)
    (answers : Fin (twoSidedCoreQueries F ε δ) → Fin n → ℝ) :
    (twoSidedCoreAlg F hF ε δ M).output ω answers =
      let mat : Fin F.card → Matrix (Fin n) (Fin n) ℝ := fun idx ↦ (finsetIdx F idx).1
      let st := coreRunRounds (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
        hF.card_pos mat ε M
        (extractW ((Nat.le_add_right _ _).trans_eq (twoSidedCoreQueries_def F ε δ).symm) answers)
        (coreLeftSketch F ε δ ω.2) (fun t j ↦ coreRightSketch F ε δ ω.1.1 t j) ω.1.2
        (fun t _ ↦ extractZ (twoSidedCoreLeftCols F ε δ) (twoSidedCoreRightCols F ε δ)
          (twoSidedCoreRounds F) answers t) (twoSidedCoreRounds F + 1) le_rfl
      if st.1 then mat st.2.1 else mat ⟨0, hF.card_pos⟩ := by rfl

private lemma measurable_mat_mul_entry {α : Type*} [MeasurableSpace α] {a b c : Type*}
    [Fintype b] (M₁ : α → Matrix a b ℝ) (M₂ : α → Matrix b c ℝ)
    (h1 : ∀ i j, Measurable fun x ↦ M₁ x i j) (h2 : ∀ i j, Measurable fun x ↦ M₂ x i j)
    (i : a) (j : c) : Measurable fun x ↦ (M₁ x * M₂ x) i j := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ (h1 i k).mul (h2 k j)

private lemma measurable_coreRepPair {α : Type*} [MeasurableSpace α] {n K q m ℓ : ℕ}
    (hq : 0 < q) (hK : 0 < K) (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (mask : Fin K → Bool)
    (W : α → Matrix (Fin m) (Fin n) ℝ) (hW : ∀ a b, Measurable fun x ↦ W x a b)
    (Ψ : α → Matrix (Fin n) (Fin m) ℝ) (hΨ : ∀ a b, Measurable fun x ↦ Ψ x a b)
    (Rj : α → Matrix (Fin n) (Fin ℓ) ℝ) (hRj : ∀ a b, Measurable fun x ↦ Rj x a b)
    (u : Fin q → Fin K.factorial) :
    Measurable fun x ↦ coreRepPair hq hK mat mask (W x) (Ψ x) (Rj x) u :=
  measurable_finArgminPair q hq _ _ (fun t ↦ measurable_frobeniusNorm _ fun row col ↦
    (measurable_mat_mul_entry W Rj hW hRj row col).sub (measurable_mat_mul_entry
      (fun x ↦ (Ψ x)ᵀ * mat (maskSampleIdx hK mask (u t))) Rj
      (fun a b ↦ measurable_mat_mul_entry (fun x ↦ (Ψ x)ᵀ) (fun _ ↦ mat _)
        (fun p q ↦ hΨ q p) (fun _ _ ↦ measurable_const) a b) hRj row col))
    fun _ ↦ measurable_const

private lemma measurable_corePickJStar {α : Type*} [MeasurableSpace α] {n K r ℓ q m : ℕ}
    (hr : 0 < r) (hq : 0 < q) (hK : 0 < K) (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (mask : α → Fin K → Bool) (hmask : Measurable mask)
    (W : α → Matrix (Fin m) (Fin n) ℝ) (hW : ∀ a b, Measurable fun x ↦ W x a b)
    (Ψ : α → Matrix (Fin n) (Fin m) ℝ) (hΨ : ∀ a b, Measurable fun x ↦ Ψ x a b)
    (Rmat : Fin r → α → Matrix (Fin n) (Fin ℓ) ℝ)
    (hRmat : ∀ j a b, Measurable fun x ↦ Rmat j x a b)
    (u : α → Fin q → Fin K.factorial) (hu : Measurable u) :
    Measurable fun x ↦
      corePickJStar hr hq hK mat ε M (mask x) (W x) (Ψ x) (fun j ↦ Rmat j x) (u x) := by
  classical
  refine measurable_apply_of_countable (β := (Fin K → Bool) × (Fin q → Fin K.factorial))
    (γ := Bool × Fin r) (hmask.prodMk hu)
    (g := fun p x ↦ corePickJStar hr hq hK mat ε M p.1 (W x) (Ψ x) (fun j ↦ Rmat j x) p.2)
    fun ⟨mask₀, uv⟩ ↦ measurable_apply_of_countable (β := Fin r → Bool) (γ := Bool × Fin r)
      (measurable_pi_iff.mpr fun j ↦ measurable_decide_set (measurableSet_lt measurable_const
        (measurable_fst.comp (measurable_coreRepPair hq hK mat mask₀ W hW Ψ hΨ
          (Rmat j) (hRmat j) uv))))
      (g := fun bm _ ↦ if ∃ j : Fin r, bm j = true then (true, finPickFirstTrue r hr bm)
        else (false, ⟨0, hr⟩)) fun _ ↦ measurable_const

private lemma measurable_coreNextState {α : Type*} [MeasurableSpace α] {n K r ℓ q m : ℕ}
    (hr : 0 < r) (hq : 0 < q) (hK : 0 < K) (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (st : α → Bool × Fin K × (Fin K → Bool)) (hst : Measurable st)
    (W : α → Matrix (Fin m) (Fin n) ℝ) (hW : ∀ a b, Measurable fun x ↦ W x a b)
    (Ψ : α → Matrix (Fin n) (Fin m) ℝ) (hΨ : ∀ a b, Measurable fun x ↦ Ψ x a b)
    (Rmat : Fin r → α → Matrix (Fin n) (Fin ℓ) ℝ)
    (hRmat : ∀ j a b, Measurable fun x ↦ Rmat j x a b)
    (u : α → Fin q → Fin K.factorial) (hu : Measurable u)
    (Z_fn : Fin r → α → Matrix (Fin n) (Fin ℓ) ℝ) (hZ : ∀ j a b, Measurable fun x ↦ Z_fn j x a b) :
    Measurable fun x ↦ coreNextState hr hq hK mat ε M (st x) (W x) (Ψ x) (fun j ↦ Rmat j x)
      (u x) (fun j ↦ Z_fn j x) := by
  classical
  have hmask : Measurable fun x ↦ (st x).2.2 := measurable_snd.comp (measurable_snd.comp hst)
  have hpick := measurable_corePickJStar hr hq hK mat ε M _ hmask W hW Ψ hΨ Rmat hRmat u hu
  have hbest : Measurable fun x ↦ coreBestIdx hr hq hK mat (st x).2.2 (W x) (Ψ x)
      (fun j ↦ Rmat j x) (u x) := by
    refine measurable_apply_of_countable (β := (Fin K → Bool) × (Fin q → Fin K.factorial))
      (γ := Fin K) (hmask.prodMk hu)
      (g := fun p x ↦ coreBestIdx hr hq hK mat p.1 (W x) (Ψ x) (fun j ↦ Rmat j x) p.2)
      fun ⟨mask₀, uv⟩ ↦ measurable_apply_of_countable (β := Fin r → Fin K) (γ := Fin K)
        (measurable_pi_iff.mpr fun j ↦ measurable_snd.comp
          (measurable_coreRepPair hq hK mat mask₀ W hW Ψ hΨ (Rmat j) (hRmat j) uv))
        (g := fun ridx x ↦ maskBestIdx hK mask₀ fun idx ↦ finMax r hr fun j ↦
          open scoped Matrix.Norms.Frobenius in ‖mat (ridx j) * Rmat j x - mat idx * Rmat j x‖)
        fun _ ↦ by
          simp_rw [maskBestIdx_def]; split_ifs
          · exact measurable_snd.comp (measurable_finArgminPair _ _ _ _ (fun _ ↦
              measurable_finMax r hr _ fun j ↦ measurable_frobeniusNorm _ fun row col ↦
                ((measurable_mat_mul_entry (fun _ ↦ mat _) (Rmat j) (fun _ _ ↦ measurable_const)
                  (hRmat j) row col).sub (measurable_mat_mul_entry (fun _ ↦ mat _) (Rmat j)
                  (fun _ _ ↦ measurable_const) (hRmat j) row col))) (fun _ ↦ measurable_const))
          · exact measurable_const
  refine measurable_apply_of_countable
    (β := (Bool × Fin K × (Fin K → Bool)) × (Bool × Fin r) × Fin K)
    (γ := Bool × Fin K × (Fin K → Bool)) (hst.prodMk (hpick.prodMk hbest))
    (g := fun q0 x ↦ if q0.1.1 then q0.1 else if q0.2.1.1 then
      (false, q0.1.2.1, fun idx ↦ q0.1.2.2 idx && decide ((open scoped Matrix.Norms.Frobenius in
        ‖Z_fn q0.2.1.2 x - mat idx * Rmat q0.2.1.2 x‖) ≤ (1 + ε / 12) * M))
      else (true, q0.2.2, q0.1.2.2)) fun ⟨s0, p0, _⟩ ↦ ?_
  cases s0.1 <;> [cases p0.1; exact measurable_const]
  · exact measurable_const
  · refine measurable_const.prodMk (measurable_const.prodMk (measurable_pi_iff.mpr fun idx ↦ ?_))
    cases s0.2.2 idx
    · exact measurable_const
    · simp only [Bool.true_and]
      exact measurable_decide_set (measurableSet_le (measurable_frobeniusNorm _ fun row col ↦
        (hZ p0.2 row col).sub (measurable_mat_mul_entry (fun _ ↦ mat idx) (Rmat p0.2)
          (fun _ _ ↦ measurable_const) (hRmat p0.2) row col)) measurable_const)

private lemma measurable_coreRunRounds {α : Type*} [MeasurableSpace α] {n K s r ℓ q m : ℕ}
    (hr : 0 < r) (hq : 0 < q) (hK : 0 < K) (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (W : α → Matrix (Fin m) (Fin n) ℝ) (hW : ∀ a b, Measurable fun x ↦ W x a b)
    (Ψ : α → Matrix (Fin n) (Fin m) ℝ) (hΨ : ∀ a b, Measurable fun x ↦ Ψ x a b)
    (Rmat : Fin (s + 1) → Fin r → α → Matrix (Fin n) (Fin ℓ) ℝ)
    (hRmat : ∀ t j a b, Measurable fun x ↦ Rmat t j x a b)
    (u : Fin (s + 1) → α → Fin q → Fin K.factorial) (hu : ∀ t, Measurable (u t))
    (Z_fn : Fin (s + 1) → Fin r → α → Matrix (Fin n) (Fin ℓ) ℝ)
    (hZ : ∀ t j a b, Measurable fun x ↦ Z_fn t j x a b) :
    ∀ (t : ℕ) (ht : t ≤ s + 1),
      Measurable fun x ↦ coreRunRounds hr hq hK mat ε M (W x) (Ψ x) (fun a b ↦ Rmat a b x)
        (fun a ↦ u a x) (fun a b ↦ Z_fn a b x) t ht
  | 0, _ => measurable_const
  | t + 1, ht =>
    measurable_coreNextState hr hq hK mat ε M _
      (measurable_coreRunRounds hr hq hK mat ε M W hW Ψ hΨ Rmat hRmat u hu Z_fn hZ t
        (Nat.le_of_succ_le ht))
      W hW Ψ hΨ (Rmat ⟨t, ht⟩) (hRmat ⟨t, ht⟩) (u ⟨t, ht⟩) (hu ⟨t, ht⟩)
      (Z_fn ⟨t, ht⟩) (hZ ⟨t, ht⟩)

private lemma measurable_coreLeftSketch_entry {n : ℕ}
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) (a b) :
    Measurable fun ωL : TwoSidedCoreLeftSpace F ε δ ↦ coreLeftSketch F ε δ ωL a b := by
  simp only [coreLeftSketch, scaledRademacherSketch_apply]
  exact (measurable_pi_apply (b, a)).div_const _

private lemma measurable_coreRightSketch_entry {n : ℕ}
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) (t j a b) :
    Measurable fun ωR : TwoSidedCoreRightSpace F ε δ ↦ coreRightSketch F ε δ ωR t j a b := by
  simp only [coreRightSketch, scaledRademacherSketch_apply]
  exact ((measurable_pi_apply (b, a)).comp (measurable_pi_apply (t, j))).div_const _

private lemma measurable_extractW_entry {k m n : ℕ} (hm : m ≤ k) (a : Fin m) (b : Fin n) :
    Measurable fun prev : Fin k → Fin n → ℝ ↦ extractW hm prev a b := by
  simp only [extractW, Matrix.transpose_apply, matFromCols_apply]
  exact (measurable_pi_apply b).comp (measurable_pi_apply _)

private lemma measurable_coreRunRounds_prefix {n : ℕ}
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty) (ε δ M : ℝ) {k : ℕ}
    (hm : twoSidedCoreLeftCols F ε δ ≤ k) (t : ℕ) (ht : t ≤ twoSidedCoreRounds F + 1) :
    Measurable fun p : TwoSidedCoreSpace F ε δ × (Fin k → Fin n → ℝ) ↦
      coreRunRounds (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
        hF.card_pos (fun idx ↦ (finsetIdx F idx).1) ε M (extractW hm p.2)
        (coreLeftSketch F ε δ p.1.2) (fun a b ↦ coreRightSketch F ε δ p.1.1.1 a b)
        p.1.1.2 (fun a _ ↦ extractZ (twoSidedCoreLeftCols F ε δ)
          (twoSidedCoreRightCols F ε δ) (twoSidedCoreRounds F) p.2 a) t ht := by
  refine measurable_coreRunRounds (twoSidedCoreRightSketches_pos F)
    (twoSidedCoreSampleSize_pos F δ) hF.card_pos _ ε M
    (W := fun p : TwoSidedCoreSpace F ε δ × (Fin k → Fin n → ℝ) ↦ extractW hm p.2)
    (fun a b ↦ (measurable_extractW_entry hm a b).comp measurable_snd)
    (Ψ := fun p ↦ coreLeftSketch F ε δ p.1.2)
    (fun a b ↦ (measurable_coreLeftSketch_entry F ε δ a b).comp
      (measurable_snd.comp measurable_fst))
    (Rmat := fun a b p ↦ coreRightSketch F ε δ p.1.1.1 a b)
    (fun a b c d ↦ (measurable_coreRightSketch_entry F ε δ a b c d).comp
      (measurable_fst.comp (measurable_fst.comp measurable_fst)))
    (u := fun a p ↦ p.1.1.2 a)
    (fun a ↦ (measurable_pi_apply a).comp
      (measurable_snd.comp (measurable_fst.comp measurable_fst)))
    (Z_fn := fun a _ p ↦ extractZ (twoSidedCoreLeftCols F ε δ) (twoSidedCoreRightCols F ε δ)
      (twoSidedCoreRounds F) p.2 a)
    (fun a _ c d ↦ by
      simp only [extractZ, matFromCols_apply]; split_ifs
      · exact (measurable_pi_apply c).comp ((measurable_pi_apply _).comp measurable_snd)
      · exact measurable_const) t ht

/-- `twoSidedCoreAlg` is jointly measurable. -/
theorem isMeasurable_twoSidedCoreAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ M : ℝ) : (twoSidedCoreAlg F hF ε δ M).IsMeasurable := by
  classical
  let s := twoSidedCoreRounds F; let r := twoSidedCoreRightSketches F
  let ℓ := twoSidedCoreRightCols F ε δ; let m := twoSidedCoreLeftCols F ε δ
  let mat : Fin F.card → Matrix (Fin n) (Fin n) ℝ := fun idx ↦ (finsetIdx F idx).1
  refine ⟨fun k ↦ ?_, measurable_apply_of_countable (β := Bool × Fin F.card × (Fin F.card → Bool))
      (γ := Matrix (Fin n) (Fin n) ℝ)
      (measurable_coreRunRounds_prefix F hF ε δ M (Nat.le_add_right m _) (s + 1) le_rfl)
      (g := fun st0 _ ↦ if st0.1 then mat st0.2.1 else mat ⟨0, hF.card_pos⟩)
      fun _ ↦ measurable_const⟩
  dsimp only [twoSidedCoreAlg]; split_ifs with hk
  · exact Measurable.prodMk measurable_const (measurable_pi_iff.mpr fun row ↦
      ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)).div_const _)
  · have hkm : k.1 < m + (s + 1) * ℓ := by simpa [twoSidedCoreQueries_def] using k.isLt
    have hdiv : (k.1 - m) / ℓ < s + 1 :=
      (Nat.div_lt_iff_lt_mul (twoSidedCoreRightCols_pos F ε δ)).mpr
        (by dsimp only [m, s, ℓ] at hkm hk ⊢; omega)
    let i : Fin (s + 1) := ⟨(k.1 - m) / ℓ, hdiv⟩
    let col : Fin ℓ := ⟨(k.1 - m) % ℓ, Nat.mod_lt _ (twoSidedCoreRightCols_pos F ε δ)⟩
    have hm_le : m ≤ k.1 := Nat.le_of_not_lt hk
    have hst := measurable_coreRunRounds_prefix F hF ε δ M hm_le i.1 i.isLt.le
    have hpick := measurable_corePickJStar (twoSidedCoreRightSketches_pos F)
      (twoSidedCoreSampleSize_pos F δ) hF.card_pos mat ε M _
      (measurable_snd.comp (measurable_snd.comp hst))
      (W := fun p : TwoSidedCoreSpace F ε δ × (Fin k.1 → Fin n → ℝ) ↦ extractW hm_le p.2)
      (fun a b ↦ (measurable_extractW_entry hm_le a b).comp measurable_snd)
      (Ψ := fun p ↦ coreLeftSketch F ε δ p.1.2)
      (fun a b ↦ (measurable_coreLeftSketch_entry F ε δ a b).comp
        (measurable_snd.comp measurable_fst))
      (Rmat := fun j p ↦ coreRightSketch F ε δ p.1.1.1 i j)
      (fun j c d ↦ (measurable_coreRightSketch_entry F ε δ i j c d).comp
        (measurable_fst.comp (measurable_fst.comp measurable_fst)))
      (u := fun p ↦ p.1.1.2 i) ((measurable_pi_apply i).comp
        (measurable_snd.comp (measurable_fst.comp measurable_fst)))
    refine measurable_apply_of_countable
      (β := (Bool × Fin F.card × (Fin F.card → Bool)) × (Bool × Fin r))
      (γ := Bool × (Fin n → ℝ)) (hst.prodMk hpick)
      (g := fun q0 p ↦ if q0.1.1 then (false, 0) else if q0.2.1 then
        (false, fun row ↦ p.1.1.1 (i, q0.2.2) (col, row) / √(ℓ : ℝ)) else (false, 0))
      fun ⟨st0, p0⟩ ↦ ?_
    cases st0.1 <;> [cases p0.1; exact measurable_const]
    · exact measurable_const
    · exact Measurable.prodMk measurable_const (measurable_pi_iff.mpr fun row ↦
        ((measurable_pi_apply (col, row)).comp ((measurable_pi_apply (i, p0.2)).comp
          (measurable_fst.comp (measurable_fst.comp measurable_fst)))).div_const _)

/-- Every execution of `twoSidedCoreAlg` returns an element of `F`. -/
theorem twoSidedCoreAlg_run_mem {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (ε δ M : ℝ) (ω : TwoSidedCoreSpace F ε δ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (twoSidedCoreAlg F hF ε δ M).run ω A ∈ F := by
  rw [AdaptiveMatvecAlg.run_def]; dsimp only [twoSidedCoreAlg]
  split_ifs <;> exact (finsetIdx F _).2

/-- Full adaptive two-sided simulation algorithm (`\label{alg:two_sided_simulation}`, L443)
dispatching `|F| ≤ 1` (`0` queries), `2 ≤ |F| < 16` (`oneSidedHutchAlg`), and `16 ≤ |F|`
(`twoSidedCoreAlg`). -/
def twoSidedSimAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (ε δ M : ℝ) :
    AdaptiveMatvecAlg n (twoSidedSimQueries F ε δ)
      (TwoSidedSimSpace F ε δ) (Matrix (Fin n) (Fin n) ℝ) :=
  if h1 : F.card ≤ 1 then
    AdaptiveMatvecAlg.castQueries (by simp [twoSidedSimQueries_def, h1])
      ⟨fun k _ _ ↦ Fin.elim0 k, fun _ _ ↦ (finsetIdx F ⟨0, hF.card_pos⟩).1⟩
  else if h16 : F.card < 16 then
    AdaptiveMatvecAlg.castQueries (by simp [twoSidedSimQueries_def, h1, h16])
      ((oneSidedHutchAlg F hF ε δ).comap Prod.fst)
  else
    AdaptiveMatvecAlg.castQueries (by simp [twoSidedSimQueries_def, h1, h16])
      ((twoSidedCoreAlg F hF ε δ M).comap Prod.snd)

/-- `twoSidedSimAlg` is jointly measurable. -/
theorem isMeasurable_twoSidedSimAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ M : ℝ) : (twoSidedSimAlg F hF ε δ M).IsMeasurable := by
  dsimp only [twoSidedSimAlg]
  split_ifs with h1 h16
  · exact AdaptiveMatvecAlg.isMeasurable_castQueries _
      ⟨fun k ↦ Fin.elim0 k, measurable_const⟩
  · exact AdaptiveMatvecAlg.isMeasurable_castQueries _
      (AdaptiveMatvecAlg.isMeasurable_comap measurable_fst (isMeasurable_oneSidedHutchAlg F hF ε δ))
  · exact AdaptiveMatvecAlg.isMeasurable_castQueries _
      (AdaptiveMatvecAlg.isMeasurable_comap measurable_snd
        (isMeasurable_twoSidedCoreAlg F hF ε δ M))

/-- Every execution of `twoSidedSimAlg` returns an element of `F`. -/
theorem twoSidedSimAlg_run_mem {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (ε δ M : ℝ) (ω : TwoSidedSimSpace F ε δ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (twoSidedSimAlg F hF ε δ M).run ω A ∈ F := by
  dsimp only [twoSidedSimAlg]
  split_ifs with h1 h16
  · rw [AdaptiveMatvecAlg.run_castQueries, AdaptiveMatvecAlg.run_def]
    exact (finsetIdx F ⟨0, hF.card_pos⟩).2
  · rw [AdaptiveMatvecAlg.run_castQueries, AdaptiveMatvecAlg.run_comap]
    exact oneSidedHutchAlg_run_mem F hF ε δ ω.1 A
  · rw [AdaptiveMatvecAlg.run_castQueries, AdaptiveMatvecAlg.run_comap]
    exact twoSidedCoreAlg_run_mem F hF ε δ M ω.2 A

/-- Branch reduction of `twoSidedSimAlg` for `|F| ≤ 1`. -/
lemma twoSidedSimAlg_of_card_le_one {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ M : ℝ) (h1 : F.card ≤ 1) :
    twoSidedSimAlg F hF ε δ M =
      AdaptiveMatvecAlg.castQueries (by simp [twoSidedSimQueries_def, h1])
        ⟨fun k _ _ ↦ Fin.elim0 k, fun _ _ ↦ (finsetIdx F ⟨0, hF.card_pos⟩).1⟩ := by
  dsimp only [twoSidedSimAlg]; simp only [h1, ↓reduceDIte]

/-- Branch reduction of `twoSidedSimAlg` for `1 < |F| < 16`. -/
lemma twoSidedSimAlg_of_card_lt_sixteen {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ M : ℝ) (h1 : ¬ F.card ≤ 1) (h16 : F.card < 16) :
    twoSidedSimAlg F hF ε δ M =
      AdaptiveMatvecAlg.castQueries (by simp [twoSidedSimQueries_def, h1, h16])
        ((oneSidedHutchAlg F hF ε δ).comap Prod.fst) := by
  dsimp only [twoSidedSimAlg]; simp only [h1, h16, ↓reduceDIte]

/-- Branch reduction of `twoSidedSimAlg` for `16 ≤ |F|`. -/
lemma twoSidedSimAlg_of_sixteen_le_card {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ M : ℝ) (h16 : 16 ≤ F.card) :
    twoSidedSimAlg F hF ε δ M =
      AdaptiveMatvecAlg.castQueries
        (by simp [twoSidedSimQueries_def, show ¬ F.card ≤ 1 by omega, show ¬ F.card < 16 by omega])
        ((twoSidedCoreAlg F hF ε δ M).comap Prod.snd) := by
  have h1 : ¬ F.card ≤ 1 := by omega
  have h16' : ¬ F.card < 16 := by omega
  dsimp only [twoSidedSimAlg]; simp only [h1, h16', ↓reduceDIte]

end Algorithm

end Papers.arxiv_2507_19290
