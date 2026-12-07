module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Lafargue, Adriana Laurindo
   Monteiro, Emmanuelle Claeys, Laurent Risser, Jean-Michel Loubes, "Exposing the Illusion of
   Fairness: Auditing Vulnerabilities to Distributional Manipulation Attacks", arXiv:2507.20708
   (v3), https://arxiv.org/abs/2507.20708. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20708.Defs

/-!
# Replace Algorithms, Deterministic Oversampling, and Constrained Matching

Four-bin contingency table transitions, `Replace(S, Yhat)` greedy termination and overshoot
bounds, deterministic `k`-fold oversampling (`app:eq:change_1`..`4`), constrained matching
`W₂²` bounds, and Equality of Odds reduction (`arXiv:2507.20708v3`).

Note (`card_offDiagonal_binMoves` = 12 off-diagonal moves; `Alteration.tex` vs
`app:alg:DI_W_miti`, `main_all.tex:1321`): `Alteration.tex` draws `(0,0)→(0,1)`, `(0,0)→(1,0)`,
`(1,1)→(0,1)` (solid) and `(1,1)→(1,0)` (dashed); `app:alg:DI_W_miti` uses the 3 solid arrows.
Errata: `main_all.tex:1268, 1274` (`n_2 ↦ n_0`, `change3_n2_typo_ne`) and `1347` (`(0,1)→(1,0)`).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_20708

/-! ### 1. Four-bin contingency table and `Replace` move combinatorics -/
section FourBinTable

/-- Total count `n_s = b s false + b s true` in protected group `s : Bool`. -/
def binGroupCount (b : Bool → Bool → ℕ) (s : Bool) : ℕ := b s false + b s true
/-- Definitional equation for `binGroupCount`. -/
theorem binGroupCount_def (b : Bool → Bool → ℕ) (s : Bool) :
    binGroupCount b s = b s false + b s true := by rfl

/-- Positive outcome count `λ_s = b s true` in protected group `s : Bool`. -/
def binPosCount (b : Bool → Bool → ℕ) (s : Bool) : ℕ := b s true
/-- Definitional equation for `binPosCount`. -/
theorem binPosCount_def (b : Bool → Bool → ℕ) (s : Bool) : binPosCount b s = b s true := by rfl

/-- Total sample count `n = n₀ + n₁` of a four-bin contingency table `b`. -/
def binTotal (b : Bool → Bool → ℕ) : ℕ := binGroupCount b false + binGroupCount b true
/-- Definitional equation for `binTotal`. -/
theorem binTotal_def (b : Bool → Bool → ℕ) :
    binTotal b = binGroupCount b false + binGroupCount b true := by rfl

/-- Unbounded Disparate Impact `DI₂ = (λ₀ * n₁) / (λ₁ * n₀)` for a four-bin table `b`. -/
def binDI2 (b : Bool → Bool → ℕ) : ℝ :=
  ((binPosCount b false : ℝ) * (binGroupCount b true : ℝ)) /
    ((binPosCount b true : ℝ) * (binGroupCount b false : ℝ))
/-- Definitional equation for `binDI2`. -/
theorem binDI2_def (b : Bool → Bool → ℕ) : binDI2 b =
    ((binPosCount b false : ℝ) * (binGroupCount b true : ℝ)) /
      ((binPosCount b true : ℝ) * (binGroupCount b false : ℝ)) := by rfl

/-- Bounded Disparate Impact `DI` for a four-bin contingency table `b`. -/
def binDI (b : Bool → Bool → ℕ) : ℝ :=
  min ((binPosCount b false : ℝ) / (binGroupCount b false : ℝ))
    ((binPosCount b true : ℝ) / (binGroupCount b true : ℝ)) / max ((binPosCount b false : ℝ) /
    (binGroupCount b false : ℝ)) ((binPosCount b true : ℝ) / (binGroupCount b true : ℝ))
/-- Definitional equation for `binDI`. -/
theorem binDI_def (b : Bool → Bool → ℕ) : binDI b = min ((binPosCount b false : ℝ) /
    (binGroupCount b false : ℝ)) ((binPosCount b true : ℝ) / (binGroupCount b true : ℝ)) / max
    ((binPosCount b false : ℝ) / (binGroupCount b false : ℝ))
    ((binPosCount b true : ℝ) / (binGroupCount b true : ℝ)) := by rfl

/-- `binDI2` is always nonnegative. -/
theorem binDI2_nonneg (b : Bool → Bool → ℕ) : 0 ≤ binDI2 b := by rw [binDI2_def]; positivity

/-- Four-bin contingency table extracted from empirical samples `S Yhat : Fin n → Bool`. -/
def binCountsOfSample {n : ℕ} (S Yhat : Fin n → Bool) (s ŷ : Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ S i = s ∧ Yhat i = ŷ).card
/-- Definitional equation for `binCountsOfSample`. -/
theorem binCountsOfSample_def {n : ℕ} (S Yhat : Fin n → Bool) (s ŷ : Bool) :
    binCountsOfSample S Yhat s ŷ =
      (Finset.univ.filter fun i ↦ S i = s ∧ Yhat i = ŷ).card := by rfl

/-- Group counts of `binCountsOfSample S Yhat` agree with `groupCount S`. -/
theorem binGroupCount_binCountsOfSample {n : ℕ} (S Yhat : Fin n → Bool) (s : Bool) :
    binGroupCount (binCountsOfSample S Yhat) s = groupCount S s := by
  rw [binGroupCount_def, binCountsOfSample_def, binCountsOfSample_def, groupCount_def]
  have hp := Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ Yhat i = true)
    (s := Finset.univ.filter fun i ↦ S i = s)
  simp only [Finset.filter_filter, Bool.not_eq_true] at hp; rw [add_comm]; exact hp

/-- Positive counts of `binCountsOfSample S Yhat` agree with `posGroupCount S Yhat`. -/
theorem binPosCount_binCountsOfSample {n : ℕ} (S Yhat : Fin n → Bool) (s : Bool) :
    binPosCount (binCountsOfSample S Yhat) s = posGroupCount S Yhat s := by
  rw [binPosCount_def, binCountsOfSample_def, posGroupCount_def]; congr 1; ext i; simp [and_comm]

/-- Empirical `unboundedDisparateImpact` equals `binDI2` of the sample contingency table. -/
theorem unboundedDisparateImpact_uniformProbMeasure_eq_binDI2 {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (Z : Fin n → Ω) {S Yhat : Ω → Bool}
    (hS : Measurable S) : unboundedDisparateImpact (uniformProbMeasure Z) S Yhat =
      binDI2 (binCountsOfSample (S ∘ Z) (Yhat ∘ Z)) := by
  rw [unboundedDisparateImpact_uniformProbMeasure Z hS, binDI2_def, binPosCount_binCountsOfSample,
    binPosCount_binCountsOfSample, binGroupCount_binCountsOfSample, binGroupCount_binCountsOfSample]

/-- Empirical `disparateImpact` equals `binDI` of the sample contingency table. -/
theorem disparateImpact_uniformProbMeasure_eq_binDI {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (Z : Fin n → Ω) {S Yhat : Ω → Bool}
    (hS : Measurable S) : disparateImpact (uniformProbMeasure Z) S Yhat =
      binDI (binCountsOfSample (S ∘ Z) (Yhat ∘ Z)) := by
  rw [disparateImpact_def, binDI_def, posRate_uniformProbMeasure Z hS false,
    posRate_uniformProbMeasure Z hS true, binPosCount_binCountsOfSample,
    binPosCount_binCountsOfSample, binGroupCount_binCountsOfSample, binGroupCount_binCountsOfSample]

/-- Move `k` individuals from bin `src` to bin `dst` (`b` is unchanged if `src = dst`). -/
def moveBin (b : Bool → Bool → ℕ) (src dst : Bool × Bool) (k : ℕ) (s ŷ : Bool) : ℕ :=
  if src = dst then b s ŷ else if (s, ŷ) = src then b s ŷ - k
  else if (s, ŷ) = dst then b s ŷ + k else b s ŷ
/-- Definitional equation for `moveBin`. -/
theorem moveBin_def (b : Bool → Bool → ℕ) (src dst : Bool × Bool) (k : ℕ) (s ŷ : Bool) :
    moveBin b src dst k s ŷ = if src = dst then b s ŷ else if (s, ŷ) = src then b s ŷ - k
      else if (s, ŷ) = dst then b s ŷ + k else b s ŷ := by rfl

/-- Total count `binTotal` is invariant under valid moves (`k ≤ b src.1 src.2`). -/
theorem binTotal_moveBin (b : Bool → Bool → ℕ) {src dst : Bool × Bool} {k : ℕ}
    (hk : k ≤ b src.1 src.2) : binTotal (moveBin b src dst k) = binTotal b := by
  rcases src with ⟨s₁, y₁⟩; rcases dst with ⟨s₂, y₂⟩
  cases s₁ <;> cases y₁ <;> cases s₂ <;> cases y₂ <;>
    simp [binTotal_def, binGroupCount_def, moveBin_def] at hk ⊢ <;> omega

/-- There are exactly `4 * (4 - 1) = 12` off-diagonal moves between the 4 bins. -/
theorem card_offDiagonal_binMoves : ((Finset.univ : Finset ((Bool × Bool) ×
    (Bool × Bool))).filter fun p ↦ p.1 ≠ p.2).card = 12 := by decide

/-- Strict decrease for `(false, true) → (false, false)` under positivity. -/
theorem binDI2_moveBin_false_true_to_false_false_lt (b : Bool → Bool → ℕ)
    (h01 : 0 < b false true) (h11 : 0 < binPosCount b true) :
    binDI2 (moveBin b (false, true) (false, false) 1) < binDI2 b := by
  simp only [binDI2_def, binPosCount_def, binGroupCount_def, moveBin_def] at h01 h11 ⊢; norm_num
  rw [Nat.cast_sub h01]; push_cast
  rw [show (b false false : ℝ) + 1 + (b false true - 1) = b false false + b false true by ring]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) (by positivity))
    (by positivity)

/-- Moving `(false, true) → (false, false)` never increases `binDI2`. -/
theorem binDI2_moveBin_false_true_to_false_false_le (b : Bool → Bool → ℕ) :
    binDI2 (moveBin b (false, true) (false, false) 1) ≤ binDI2 b := by
  rcases Nat.eq_zero_or_pos (b false true) with h01 | h01
  · simp [binDI2_def, binPosCount_def, moveBin_def, h01]
  · rcases Nat.eq_zero_or_pos (binPosCount b true) with h11 | h11
    · rw [binPosCount_def] at h11; simp [binDI2_def, binPosCount_def, moveBin_def, h11]
    · exact (binDI2_moveBin_false_true_to_false_false_lt b h01 h11).le

/-- Strict decrease for `(true, false) → (true, true)` under positivity. -/
theorem binDI2_moveBin_true_false_to_true_true_lt (b : Bool → Bool → ℕ) (h10 : 1 ≤ b true false)
    (h01 : 0 < binPosCount b false) (h11 : 0 < binPosCount b true)
    (h0 : 0 < binGroupCount b false) :
    binDI2 (moveBin b (true, false) (true, true) 1) < binDI2 b := by
  simp only [binDI2_def, binPosCount_def, binGroupCount_def, moveBin_def] at h01 h11 h0 ⊢; norm_num
  rw [Nat.cast_sub h10]; push_cast
  have : (0 : ℝ) < (b false false : ℝ) + b false true := by exact_mod_cast h0
  rw [show (b true false : ℝ) - 1 + (b true true + 1) = b true false + b true true by ring]
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (mul_lt_mul_of_pos_right (by linarith) (by positivity))

/-- Moving `(true, false) → (true, true)` never increases `binDI2`. -/
theorem binDI2_moveBin_true_false_to_true_true_le (b : Bool → Bool → ℕ)
    (h10 : 1 ≤ b true false) (h11 : 0 < binPosCount b true) :
    binDI2 (moveBin b (true, false) (true, true) 1) ≤ binDI2 b := by
  rcases Nat.eq_zero_or_pos (binPosCount b false) with h01 | h01
  · rw [binPosCount_def] at h01; simp [binDI2_def, binPosCount_def, moveBin_def, h01]
  · rcases Nat.eq_zero_or_pos (binGroupCount b false) with h0 | h0
    · rw [binGroupCount_def] at h0; simp [binDI2_def, binGroupCount_def, moveBin_def, h0]
    · exact (binDI2_moveBin_true_false_to_true_true_lt b h10 h01 h11 h0).le

/-- **Counterexample to `main_all.tex:1347`**: `(false, true) → (true, false)` can strictly
increase both `binDI2` and `binDI` (from `15/16` to `1`) with all bins positive. -/
theorem not_binDI2_moveBin_false_true_to_true_false_le_witness :
    let b : Bool → Bool → ℕ := fun s ŷ ↦
      match s, ŷ with | false, false => 1 | false, true => 3 | true, false => 1 | true, true => 4
    let b' := moveBin b (false, true) (true, false) 1
    (∀ s ŷ, 0 < b s ŷ) ∧ binDI2 b = 15 / 16 ∧ binDI b = 15 / 16 ∧
      binDI2 b' = 1 ∧ binDI b' = 1 ∧ binDI2 b < binDI2 b' ∧ binDI b < binDI b' := by
  intro b b'; refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [b, b', binDI2_def, binDI_def,
    binPosCount_def, binGroupCount_def, moveBin_def] <;> norm_num

/-- Sharp characterization of `(false, true) → (true, false)` (repairing `main_all.tex:1347`). -/
theorem binDI2_moveBin_false_true_to_true_false_le_iff (b : Bool → Bool → ℕ)
    (h01 : 1 ≤ b false true) (hn0 : 1 < binGroupCount b false) (h11 : 0 < binPosCount b true) :
    binDI2 (moveBin b (false, true) (true, false) 1) ≤ binDI2 b ↔
      binPosCount b false * (binGroupCount b false + binGroupCount b true) ≤
        binGroupCount b false * (binGroupCount b true + 1) := by
  simp only [binDI2_def, binPosCount_def, binGroupCount_def, moveBin_def] at hn0 h11 ⊢; norm_num
  have : 0 < (b false false : ℝ) + ↑(b false true - 1) := by exact_mod_cast (by omega : 0 < _)
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_sub h01, ← sub_nonneg]; push_cast
  have hf : (b false true : ℝ) * ((b true false : ℝ) + b true true) *
      ((b true true : ℝ) * ((b false false : ℝ) + ((b false true : ℝ) - 1))) -
      ((b false true : ℝ) - 1) * ((b true false : ℝ) + 1 + b true true) *
        ((b true true : ℝ) * ((b false false : ℝ) + b false true)) =
      (b true true : ℝ) * (((b false false : ℝ) + b false true) *
        ((b true false : ℝ) + b true true + 1) - (b false true : ℝ) *
          ((b false false : ℝ) + b false true + ((b true false : ℝ) + b true true))) := by ring
  rw [hf, mul_nonneg_iff_of_pos_left (by exact_mod_cast h11), sub_nonneg]; norm_cast

/-- `(false, false) → (false, true)` (`app:eq:change_1`) always strictly increases `binDI2`. -/
theorem binDI2_lt_moveBin_change1 (b : Bool → Bool → ℕ)
    (h00 : 0 < b false false) (h11 : 0 < binPosCount b true) :
    binDI2 b < binDI2 (moveBin b (false, false) (false, true) 1) := by
  simp only [binDI2_def, binPosCount_def, binGroupCount_def, moveBin_def] at h11 ⊢; norm_num
  rw [Nat.cast_sub h00]; push_cast
  have : 0 < (b false false : ℝ) + b false true := by exact_mod_cast (by omega : 0 < _)
  have hn1 : 0 < (b true false : ℝ) + b true true := by exact_mod_cast (by omega : 0 < _)
  rw [show (b false false : ℝ) - 1 + (b false true + 1) = b false false + b false true by ring]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hn1) (by positivity)

/-- `(true, true) → (true, false)` (`app:eq:change_2`) strictly increases `binDI2`. -/
theorem binDI2_lt_moveBin_change2 (b : Bool → Bool → ℕ)
    (h11 : 1 < b true true) (h01 : 0 < binPosCount b false) (hn0 : 0 < binGroupCount b false) :
    binDI2 b < binDI2 (moveBin b (true, true) (true, false) 1) := by
  simp only [binDI2_def, binPosCount_def, binGroupCount_def, moveBin_def] at h01 hn0 ⊢; norm_num
  rw [Nat.cast_sub (by omega : 1 ≤ b true true)]; push_cast
  have : (0 : ℝ) < (b true true : ℝ) - 1 := sub_pos.2 (by exact_mod_cast h11)
  have hn0' : 0 < (b false false : ℝ) + b false true := by exact_mod_cast hn0
  rw [show (b true false : ℝ) + 1 + (b true true - 1) = b true false + b true true by ring]
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (mul_lt_mul_of_pos_right (by linarith) hn0')

/-- Edge case for `app:eq:change_2`: when `b true true = 1`, `λ₁` drops to `0` so `binDI2 = 0`. -/
theorem binDI2_moveBin_change2_eq_zero_of_one (b : Bool → Bool → ℕ) (h11 : b true true = 1) :
    binDI2 (moveBin b (true, true) (true, false) 1) = 0 := by
  simp [binDI2_def, binPosCount_def, moveBin_def, h11]

/-- `(true, false) → (false, true)` (`app:eq:change_3`) strictly increases `binDI2` iff
`n₁ * n₀ - λ₀ * (n₁ + n₀) - n₀ > 0`. -/
theorem binDI2_lt_moveBin_change3_iff (b : Bool → Bool → ℕ) (h10 : 1 ≤ b true false)
    (h11 : 0 < binPosCount b true) (hn0 : 0 < binGroupCount b false) :
    binDI2 b < binDI2 (moveBin b (true, false) (false, true) 1) ↔
      (0 : ℝ) < (binGroupCount b true : ℝ) * binGroupCount b false -
        (binPosCount b false : ℝ) * (binGroupCount b true + binGroupCount b false) -
        binGroupCount b false := by
  simp only [binDI2_def, binPosCount_def, binGroupCount_def, moveBin_def] at h11 hn0 ⊢; norm_num
  have : 0 < (b false false : ℝ) + b false true := by exact_mod_cast hn0
  rw [div_lt_div_iff₀ (by positivity) (by positivity), Nat.cast_sub h10, ← sub_pos]; push_cast
  rw [show ((b false true : ℝ) + 1) * ((b true false : ℝ) - 1 + b true true) * ((b true true : ℝ) *
      ((b false false : ℝ) + b false true)) - (b false true : ℝ) * ((b true false : ℝ) +
      b true true) * ((b true true : ℝ) * ((b false false : ℝ) + ((b false true : ℝ) + 1))) =
      (b true true : ℝ) * (((b true false : ℝ) + b true true) * ((b false false : ℝ) +
      b false true) - (b false true : ℝ) * ((b true false : ℝ) + b true true + ((b false false : ℝ)
      + b false true)) - ((b false false : ℝ) + b false true)) by ring,
    mul_pos_iff_of_pos_left (by exact_mod_cast h11)]; exact sub_pos

/-- `(true, true) → (false, true)` (`app:eq:change_4`) strictly increases `binDI2` when
`λ₀ < n₀` and `1 < λ₁`. -/
theorem binDI2_lt_moveBin_change4 (b : Bool → Bool → ℕ)
    (h00 : binPosCount b false < binGroupCount b false) (h11 : 1 < binPosCount b true) :
    binDI2 b < binDI2 (moveBin b (true, true) (false, true) 1) := by
  simp only [binDI2_def, binPosCount_def, binGroupCount_def, moveBin_def] at h00 h11 ⊢; norm_num
  obtain ⟨_, _, _⟩ : (0 : ℝ) < b false false ∧ (0 : ℝ) < b true true ∧
      (0 : ℝ) < (b true true : ℝ) - 1 := ⟨by exact_mod_cast (by omega : 0 < b false false),
    by exact_mod_cast (by omega : 0 < b true true), sub_pos.2 (by exact_mod_cast h11)⟩
  rw [Nat.cast_sub (by omega : 1 ≤ b true true)]; push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos, show ((b false true : ℝ) + 1) *
      ((b true false : ℝ) + ((b true true : ℝ) - 1)) * ((b true true : ℝ) * ((b false false : ℝ) +
      b false true)) - (b false true : ℝ) * ((b true false : ℝ) + b true true) *
      (((b true true : ℝ) - 1) * ((b false false : ℝ) + ((b false true : ℝ) + 1))) =
      (b false false : ℝ) * b true true * ((b true true : ℝ) - 1) + (b true false : ℝ) *
      ((b false false : ℝ) * b true true + (b false true : ℝ) * ((b false false : ℝ) +
      b false true + 1)) by ring]
  positivity

end FourBinTable

/-! ### 2. `app:alg:DI_W_miti` greedy transition, termination, and overshoot lemma -/
section ReplaceAlgorithm

/-- The three solid-arrow moves of `app:alg:DI_W_miti` (`main_all.tex:1321`). -/
def admissibleReplaceMoves : List ((Bool × Bool) × (Bool × Bool)) :=
  [((false, false), (false, true)), ((false, false), (true, false)), ((true, true), (false, true))]
/-- Definitional equation for `admissibleReplaceMoves`. -/
theorem admissibleReplaceMoves_def : admissibleReplaceMoves = [((false, false), (false, true)),
    ((false, false), (true, false)), ((true, true), (false, true))] := by rfl

/-- Termination potential `b false false + b true true` for `app:alg:DI_W_miti`. -/
def replacePotential (b : Bool → Bool → ℕ) : ℕ := b false false + b true true
/-- Definitional equation for `replacePotential`. -/
theorem replacePotential_def (b : Bool → Bool → ℕ) :
    replacePotential b = b false false + b true true := by rfl

/-- Every feasible move in `admissibleReplaceMoves` decreases `replacePotential` by `k`. -/
theorem replacePotential_moveBin (b : Bool → Bool → ℕ) {m : (Bool × Bool) × (Bool × Bool)}
    (hm : m ∈ admissibleReplaceMoves) {k : ℕ} (hk : k ≤ b m.1.1 m.1.2) :
    replacePotential (moveBin b m.1 m.2 k) = replacePotential b - k := by
  rw [admissibleReplaceMoves_def] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;>
    simp only [replacePotential_def, moveBin_def] at hk ⊢ <;> norm_num <;> omega

private lemma foldl_optMax_some {α : Type*} (score : α → ℝ) (l : List α) (y m : α)
    (h : l.foldl (fun acc x ↦ acc.elim (some x) fun y ↦
      if score y ≤ score x then some x else some y) (some y) = some m) :
    (m = y ∨ m ∈ l) ∧ score y ≤ score m ∧ ∀ x ∈ l, score x ≤ score m := by
  induction l generalizing y with
  | nil => simp only [List.foldl_nil, Option.some.injEq] at h; subst h; simp
  | cons a t ih =>
      simp only [List.foldl_cons, Option.elim_some] at h; split_ifs at h with hle
      · obtain ⟨hm, ha, ht⟩ := ih a h
        exact ⟨hm.elim (fun e ↦ Or.inr (e ▸ List.mem_cons_self)) (Or.inr ∘ List.mem_cons_of_mem _),
          hle.trans ha, fun x hx ↦ (List.mem_cons.1 hx).elim (fun e ↦ e ▸ ha) (ht x)⟩
      · obtain ⟨hm, hy, ht⟩ := ih y h
        exact ⟨hm.elim Or.inl (Or.inr ∘ List.mem_cons_of_mem _), hy, fun x hx ↦
          (List.mem_cons.1 hx).elim (fun e ↦ e ▸ (lt_of_not_ge hle).le.trans hy) (ht x)⟩

private lemma foldl_optMax_none {α : Type*} (score : α → ℝ) (l : List α) :
    l.foldl (fun acc x ↦ acc.elim (some x) fun y ↦
      if score y ≤ score x then some x else some y) none = none ↔ l = [] := by
  cases l with | nil => simp | cons a t =>
    simp only [List.foldl_cons, Option.elim_none, List.cons_ne_nil, iff_false]
    induction t generalizing a with
    | nil => simp
    | cons _ _ ih => simp only [List.foldl_cons, Option.elim_some]; split_ifs <;> exact ih _

/-- One step of the greedy `app:alg:DI_W_miti` transition with step size `speed`. -/
def greedyReplaceStep (speed : ℕ) (threshold : ℝ) (b : Bool → Bool → ℕ) :
    Option (Bool → Bool → ℕ) := if threshold ≤ binDI2 b then none
  else ((admissibleReplaceMoves.filter fun m ↦ decide (1 ≤ speed ∧ speed ≤ b m.1.1 m.1.2 ∧
      binDI2 b < binDI2 (moveBin b m.1 m.2 speed))).foldl (fun acc m ↦ acc.elim (some m) fun m' ↦
    if binDI2 (moveBin b m'.1 m'.2 speed) ≤ binDI2 (moveBin b m.1 m.2 speed) then some m
    else some m') none).map fun m ↦ moveBin b m.1 m.2 speed
/-- Definitional equation for `greedyReplaceStep`. -/
theorem greedyReplaceStep_def (speed : ℕ) (threshold : ℝ) (b : Bool → Bool → ℕ) :
    greedyReplaceStep speed threshold b = (if threshold ≤ binDI2 b then none
      else ((admissibleReplaceMoves.filter fun m ↦ decide (1 ≤ speed ∧ speed ≤ b m.1.1 m.1.2 ∧
          binDI2 b < binDI2 (moveBin b m.1 m.2 speed))).foldl (fun acc m ↦ acc.elim (some m)
        fun m' ↦ if binDI2 (moveBin b m'.1 m'.2 speed) ≤ binDI2 (moveBin b m.1 m.2 speed)
        then some m else some m') none).map fun m ↦ moveBin b m.1 m.2 speed) := by rfl

/-- Characterization of a successful greedy step. -/
theorem greedyReplaceStep_some_spec {speed : ℕ} {threshold : ℝ} {b b' : Bool → Bool → ℕ}
    (h : greedyReplaceStep speed threshold b = some b') :
    binDI2 b < threshold ∧ 1 ≤ speed ∧ binDI2 b < binDI2 b' ∧
      replacePotential b' + speed = replacePotential b ∧
      ∃ m ∈ admissibleReplaceMoves, speed ≤ b m.1.1 m.1.2 ∧ b' = moveBin b m.1 m.2 speed ∧
        ∀ m' ∈ admissibleReplaceMoves, speed ≤ b m'.1.1 m'.1.2 →
          binDI2 b < binDI2 (moveBin b m'.1 m'.2 speed) →
            binDI2 (moveBin b m'.1 m'.2 speed) ≤ binDI2 b' := by
  rw [greedyReplaceStep_def] at h; by_cases hth : threshold ≤ binDI2 b; · simp [hth] at h
  simp only [hth, ↓reduceIte] at h; rcases Option.map_eq_some_iff.1 h with ⟨m, hm_fold, rfl⟩
  let p : (Bool × Bool) × (Bool × Bool) → Bool := fun m ↦
    decide (1 ≤ speed ∧ speed ≤ b m.1.1 m.1.2 ∧ binDI2 b < binDI2 (moveBin b m.1 m.2 speed))
  have ⟨hm_cands, hm_max⟩ : m ∈ admissibleReplaceMoves.filter p ∧
      ∀ m' ∈ admissibleReplaceMoves.filter p,
        binDI2 (moveBin b m'.1 m'.2 speed) ≤ binDI2 (moveBin b m.1 m.2 speed) := by
    cases hflt : admissibleReplaceMoves.filter p with
    | nil => dsimp only [p] at hflt; rw [hflt] at hm_fold; simp at hm_fold
    | cons a t =>
        dsimp only [p] at hflt; rw [hflt, List.foldl_cons, Option.elim_none] at hm_fold
        obtain ⟨hm, ha, ht⟩ := foldl_optMax_some
          (fun m : (Bool × Bool) × (Bool × Bool) ↦ binDI2 (moveBin b m.1 m.2 speed)) t a m
          hm_fold
        exact ⟨hm.elim (fun e ↦ e ▸ List.mem_cons_self) (List.mem_cons_of_mem _),
          fun x hx ↦ (List.mem_cons.1 hx).elim (fun e ↦ e ▸ ha) (ht x)⟩
  rw [List.mem_filter, decide_eq_true_eq] at hm_cands
  rcases hm_cands with ⟨hm_adm, hsp1, hsp_le, hlt⟩
  have hpot : replacePotential (moveBin b m.1 m.2 speed) + speed = replacePotential b := by
    rw [replacePotential_moveBin b hm_adm hsp_le, Nat.sub_add_cancel]
    simp only [admissibleReplaceMoves_def, List.mem_cons, List.not_mem_nil, or_false] at hm_adm
    rcases hm_adm with rfl | rfl | rfl <;> exact hsp_le.trans (by simp [replacePotential_def])
  exact ⟨lt_of_not_ge hth, hsp1, hlt, hpot, m, hm_adm, hsp_le, rfl,
    fun m' hm' hle hlt' ↦ hm_max m' (List.mem_filter.2 ⟨hm', decide_eq_true ⟨hsp1, hle, hlt'⟩⟩)⟩

/-- Characterization of when `greedyReplaceStep` halts (`none`). -/
theorem greedyReplaceStep_eq_none_iff (speed : ℕ) (threshold : ℝ) (b : Bool → Bool → ℕ) :
    greedyReplaceStep speed threshold b = none ↔ threshold ≤ binDI2 b ∨
      ∀ m ∈ admissibleReplaceMoves, 1 ≤ speed → speed ≤ b m.1.1 m.1.2 →
        binDI2 (moveBin b m.1 m.2 speed) ≤ binDI2 b := by
  rw [greedyReplaceStep_def]; split_ifs with hth; · simp [hth]
  rw [Option.map_eq_none_iff]
  refine ((foldl_optMax_none (fun m : (Bool × Bool) × (Bool × Bool) ↦
    binDI2 (moveBin b m.1 m.2 speed)) (admissibleReplaceMoves.filter fun m ↦ decide
      (1 ≤ speed ∧ speed ≤ b m.1.1 m.1.2 ∧ binDI2 b < binDI2 (moveBin b m.1 m.2 speed)))).trans
    List.filter_eq_nil_iff).trans ?_
  simp only [decide_eq_true_eq, not_and, not_lt, hth, false_or, iff_self]

/-- Well-founded execution of `app:alg:DI_W_miti` terminating via `replacePotential b`. -/
def runReplace (speed : ℕ) (threshold : ℝ) (b : Bool → Bool → ℕ) : Bool → Bool → ℕ :=
  match h : greedyReplaceStep speed threshold b with
  | none => have _ := h; b | some b' => runReplace speed threshold b'
termination_by replacePotential b
decreasing_by obtain ⟨_, _, _, hpot, _⟩ := greedyReplaceStep_some_spec h; omega

/-- Number of greedy transitions taken by `runReplace`. -/
def runReplaceSteps (speed : ℕ) (threshold : ℝ) (b : Bool → Bool → ℕ) : ℕ :=
  match h : greedyReplaceStep speed threshold b with
  | none => have _ := h; 0 | some b' => 1 + runReplaceSteps speed threshold b'
termination_by replacePotential b
decreasing_by obtain ⟨_, _, _, hpot, _⟩ := greedyReplaceStep_some_spec h; omega

/-- Linear step bound: `speed * runReplaceSteps speed threshold b ≤ replacePotential b`. -/
theorem speed_mul_runReplaceSteps_le (speed : ℕ) (threshold : ℝ) (b : Bool → Bool → ℕ) :
    speed * runReplaceSteps speed threshold b ≤ replacePotential b := by
  induction b using (WellFounded.induction (measure replacePotential).wf) with | h b ih =>
    rw [runReplaceSteps.eq_1]; split; · simp
    next b' h =>
      obtain ⟨_, hsp, _, hpot, _⟩ := greedyReplaceStep_some_spec h
      have := ih b' (show replacePotential b' < replacePotential b by omega)
      rw [mul_add, mul_one]; omega

/-- Explicit upper bound `runReplaceSteps ≤ (b false false + b true true) / speed`. -/
theorem runReplaceSteps_le_div {speed : ℕ} (hspeed : 0 < speed) (threshold : ℝ)
    (b : Bool → Bool → ℕ) :
    runReplaceSteps speed threshold b ≤ (b false false + b true true) / speed := by
  rw [Nat.le_div_iff_mul_le hspeed, mul_comm]; exact speed_mul_runReplaceSteps_le speed threshold b

/-- `binDI2` never decreases along `runReplace`. -/
theorem binDI2_le_runReplace (speed : ℕ) (threshold : ℝ) (b : Bool → Bool → ℕ) :
    binDI2 b ≤ binDI2 (runReplace speed threshold b) := by
  induction b using (WellFounded.induction (measure replacePotential).wf) with | h b ih =>
    rw [runReplace.eq_1]; split; · exact le_rfl
    next b' h =>
      obtain ⟨_, _, hlt, hpot, _⟩ := greedyReplaceStep_some_spec h
      exact hlt.le.trans (ih b' (show replacePotential b' < replacePotential b by omega))

/-- Post-condition at termination: `runReplace` halts at a fixed point of `greedyReplaceStep`. -/
theorem runReplace_postcondition (speed : ℕ) (threshold : ℝ) (b : Bool → Bool → ℕ) :
    greedyReplaceStep speed threshold (runReplace speed threshold b) = none ∧
      (threshold ≤ binDI2 (runReplace speed threshold b) ∨
        ∀ m ∈ admissibleReplaceMoves, 1 ≤ speed →
          speed ≤ (runReplace speed threshold b) m.1.1 m.1.2 →
            binDI2 (moveBin (runReplace speed threshold b) m.1 m.2 speed) ≤
              binDI2 (runReplace speed threshold b)) := by
  have hnone : greedyReplaceStep speed threshold (runReplace speed threshold b) = none := by
    induction b using (WellFounded.induction (measure replacePotential).wf) with | h b ih =>
      rw [runReplace.eq_1]; split; · next h => exact h
      next b' h =>
        obtain ⟨_, _, _, hpot, _⟩ := greedyReplaceStep_some_spec h
        exact ih b' (show replacePotential b' < replacePotential b by omega)
  exact ⟨hnone, (greedyReplaceStep_eq_none_iff speed threshold _).1 hnone⟩

private lemma greedyReplaceStep_one_preserves_pos {threshold : ℝ} {b b' : Bool → Bool → ℕ}
    (hstep : greedyReplaceStep 1 threshold b = some b') (h11 : 0 < binPosCount b true) :
    0 < binPosCount b' true ∧ 0 < binGroupCount b' false := by
  obtain ⟨_, _, hlt, _, m, hm, hle, rfl, _⟩ := greedyReplaceStep_some_spec hstep
  rw [admissibleReplaceMoves_def] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> dsimp only at hle ⊢
  · exact ⟨by simpa [binPosCount_def, moveBin_def] using h11,
      by simp only [binGroupCount_def, moveBin_def]; norm_num⟩
  · refine ⟨by simpa [binPosCount_def, moveBin_def] using h11, by_contra fun h0 ↦ ?_⟩
    have h0' : binGroupCount (moveBin b (false, false) (true, false) 1) false = 0 := by omega
    have hdi : binDI2 (moveBin b (false, false) (true, false) 1) = 0 := by simp [binDI2_def, h0']
    rw [hdi] at hlt; linarith [binDI2_nonneg b]
  · refine ⟨by_contra fun h0 ↦ ?_, by simp only [binGroupCount_def, moveBin_def]; norm_num⟩
    have h0' : binPosCount (moveBin b (true, true) (false, true) 1) true = 0 := by omega
    have hdi : binDI2 (moveBin b (true, true) (false, true) 1) = 0 := by simp [binDI2_def, h0']
    rw [hdi] at hlt; linarith [binDI2_nonneg b]

/-- At `speed = 1`, if `threshold < 1`, `0 < λ₁`, and `0 < n₀`, then `runReplace 1 threshold b`
unconditionally achieves `threshold ≤ binDI2 (runReplace 1 threshold b)`. -/
theorem threshold_le_binDI2_runReplace_unit {threshold : ℝ} (hth : threshold < 1)
    (b : Bool → Bool → ℕ) (h11 : 0 < binPosCount b true) (hn0 : 0 < binGroupCount b false) :
    threshold ≤ binDI2 (runReplace 1 threshold b) := by
  induction b using (WellFounded.induction (measure replacePotential).wf) with | h b ih =>
    rw [runReplace.eq_1]; split
    · next h =>
        rcases (greedyReplaceStep_eq_none_iff 1 threshold b).1 h with hge | hno; · exact hge
        by_cases h00 : 0 < b false false
        · linarith [binDI2_lt_moveBin_change1 b h00 h11, hno ((false, false), (false, true))
            (by simp [admissibleReplaceMoves_def]) le_rfl h00]
        · refine hth.le.trans ?_
          rw [binDI2_def, show binPosCount b false = binGroupCount b false by
            simp [binPosCount_def, binGroupCount_def, show b false false = 0 by omega]]
          have : (0 : ℝ) < binGroupCount b false := Nat.cast_pos.2 hn0
          have : (0 : ℝ) < binPosCount b true := Nat.cast_pos.2 h11
          rw [mul_comm (binPosCount b true : ℝ)]
          exact (one_le_div (by positivity)).2 (mul_le_mul_of_nonneg_left
            (Nat.cast_le.2 (by simp [binPosCount_def, binGroupCount_def])) (by positivity))
    · next b' h =>
        obtain ⟨_, _, _, hpot, _⟩ := greedyReplaceStep_some_spec h
        obtain ⟨h11', hn0'⟩ := greedyReplaceStep_one_preserves_pos h h11
        exact ih b' (show replacePotential b' < replacePotential b by omega) h11' hn0'

/-- Relation `binDI b = min (binDI2 b) (binDI2 b)⁻¹` when both group rates are positive. -/
theorem binDI_eq_min_inv (b : Bool → Bool → ℕ) (h01 : 0 < binPosCount b false)
    (h11 : 0 < binPosCount b true) (hn0 : 0 < binGroupCount b false)
    (hn1 : 0 < binGroupCount b true) : binDI b = min (binDI2 b) (binDI2 b)⁻¹ := by
  rw [binDI_def, binDI2_def, show ((binPosCount b false : ℝ) * binGroupCount b true) /
      ((binPosCount b true : ℝ) * binGroupCount b false) = ((binPosCount b false : ℝ) /
      binGroupCount b false) / ((binPosCount b true : ℝ) / binGroupCount b true) by
      rw [div_div_div_eq]; ring, inv_div]
  rcases le_total ((binPosCount b false : ℝ) / binGroupCount b false)
      ((binPosCount b true : ℝ) / binGroupCount b true) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, min_eq_left ((div_le_div_iff₀ (by positivity)
      (by positivity)).2 (mul_self_le_mul_self (by positivity) hle))]
  · rw [min_eq_right hle, max_eq_left hle, min_eq_right ((div_le_div_iff₀ (by positivity)
      (by positivity)).2 (mul_self_le_mul_self (by positivity) hle))]

/-- **Overshoot lemma (`main_all.tex:1190-1195`)**: if `threshold ≤ binDI2 b` and
`binDI2 b ≤ threshold⁻¹` (`0 < threshold`), then `threshold ≤ binDI b`. -/
theorem threshold_le_binDI_of_le_binDI2_of_le_inv {threshold : ℝ} (hth : 0 < threshold)
    {b : Bool → Bool → ℕ} (h01 : 0 < binPosCount b false) (h11 : 0 < binPosCount b true)
    (hn0 : 0 < binGroupCount b false) (hn1 : 0 < binGroupCount b true)
    (hle1 : threshold ≤ binDI2 b) (hle2 : binDI2 b ≤ threshold⁻¹) : threshold ≤ binDI b := by
  rw [binDI_eq_min_inv b h01 h11 hn0 hn1]
  exact le_min hle1 ((le_inv_comm₀ hth (hth.trans_le hle1)).2 hle2)

/-- Specialization of `threshold_le_binDI_of_le_binDI2_of_le_inv` when `binDI2 b ≤ 1`. -/
theorem threshold_le_binDI_of_le_binDI2_of_le_one {threshold : ℝ} (hth0 : 0 < threshold)
    (hth1 : threshold ≤ 1) {b : Bool → Bool → ℕ} (h01 : 0 < binPosCount b false)
    (h11 : 0 < binPosCount b true) (hn0 : 0 < binGroupCount b false)
    (hn1 : 0 < binGroupCount b true) (hle1 : threshold ≤ binDI2 b) (hle2 : binDI2 b ≤ 1) :
    threshold ≤ binDI b := threshold_le_binDI_of_le_binDI2_of_le_inv hth0 h01 h11 hn0 hn1 hle1
  (hle2.trans ((one_le_inv₀ hth0).2 hth1))

end ReplaceAlgorithm

/-! ### 3. Deterministic oversampling exact variations and `1/k` scaling -/
section Oversampling

/-- Deterministic `k`-fold oversampling of a four-bin contingency table `b`. -/
def oversampleBin (k : ℕ) (b : Bool → Bool → ℕ) (s ŷ : Bool) : ℕ := k * b s ŷ
/-- Definitional equation for `oversampleBin`. -/
theorem oversampleBin_def (k : ℕ) (b : Bool → Bool → ℕ) (s ŷ : Bool) :
    oversampleBin k b s ŷ = k * b s ŷ := by rfl

private lemma oversampleBin_one (b : Bool → Bool → ℕ) : oversampleBin 1 b = b := by
  ext s ŷ; simp [oversampleBin_def]

/-- `binDI2` is exactly invariant under `k`-fold oversampling (`0 < k`). -/
theorem binDI2_oversample {k : ℕ} (hk : 0 < k) (b : Bool → Bool → ℕ) :
    binDI2 (oversampleBin k b) = binDI2 b := by
  simp only [binDI2_def, binPosCount_def, binGroupCount_def, oversampleBin_def]; push_cast
  rw [show ((k : ℝ) * b false true) * ((k : ℝ) * b true false + (k : ℝ) * b true true) =
      (k : ℝ) ^ 2 * ((b false true : ℝ) * (b true false + b true true)) by ring,
    show ((k : ℝ) * b true true) * ((k : ℝ) * b false false + (k : ℝ) * b false true) =
      (k : ℝ) ^ 2 * ((b true true : ℝ) * (b false false + b false true)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 (by exact_mod_cast hk.ne'))]

/-- Variation `app:eq:change_1` (`(0,0) → (0,1)`) under `k`-fold oversampling (`Δ_k = Δ₁ / k`). -/
theorem binDI2_moveBin_change1_oversample {k : ℕ} (hk : 0 < k) (b : Bool → Bool → ℕ)
    (h00 : 1 ≤ b false false) (h11 : 0 < binPosCount b true) (hn0 : 0 < binGroupCount b false) :
    binDI2 (moveBin (oversampleBin k b) (false, false) (false, true) 1) - binDI2 b =
      (binGroupCount b true : ℝ) / ((k : ℝ) * binPosCount b true * binGroupCount b false) := by
  rw [← binDI2_oversample hk b]
  simp only [binDI2_def, binPosCount_def, binGroupCount_def, moveBin_def, oversampleBin_def]
    at h11 hn0 ⊢; norm_num
  rw [Nat.cast_sub (Nat.mul_pos hk h00)]; push_cast
  obtain ⟨_, _, _⟩ : (0 : ℝ) < k ∧ (0 : ℝ) < b true true ∧
      (0 : ℝ) < (b false false : ℝ) + b false true :=
    ⟨by exact_mod_cast hk, by exact_mod_cast h11, by exact_mod_cast hn0⟩
  rw [show (k : ℝ) * b false false - 1 + ((k : ℝ) * b false true + 1) =
    (k : ℝ) * (b false false + b false true) by ring, ← mul_add (k : ℝ)]
  field_simp; ring

/-- `k = 1` and `k = 10` exact `app:eq:change_1` formulas (`main_all.tex:1211, 1230`). -/
theorem binDI2_moveBin_change1_one_and_ten (b : Bool → Bool → ℕ) (h00 : 1 ≤ b false false)
    (h11 : 0 < binPosCount b true) (hn0 : 0 < binGroupCount b false) :
    binDI2 (moveBin b (false, false) (false, true) 1) - binDI2 b =
      (binGroupCount b true : ℝ) / ((binPosCount b true : ℝ) * binGroupCount b false) ∧
    binDI2 (moveBin (oversampleBin 10 b) (false, false) (false, true) 1) - binDI2 b =
      (binDI2 (moveBin b (false, false) (false, true) 1) - binDI2 b) / 10 := by
  have h1 := binDI2_moveBin_change1_oversample one_pos b h00 h11 hn0
  have h10 := binDI2_moveBin_change1_oversample (by norm_num : 0 < 10) b h00 h11 hn0
  rw [oversampleBin_one, Nat.cast_one, one_mul] at h1
  exact ⟨h1, by rw [h10, h1]; push_cast; ring⟩

/-- Variation `app:eq:change_2` (`(1,1) → (1,0)`) under `k`-fold oversampling. -/
theorem binDI2_moveBin_change2_oversample {k : ℕ} (hk : 0 < k) (b : Bool → Bool → ℕ)
    (h11_ge : 1 ≤ b true true) (hk11 : 1 < k * binPosCount b true)
    (hn0 : 0 < binGroupCount b false) :
    binDI2 (moveBin (oversampleBin k b) (true, true) (true, false) 1) - binDI2 b =
      ((binPosCount b false : ℝ) * binGroupCount b true) / ((binGroupCount b false : ℝ) *
        binPosCount b true * ((k : ℝ) * binPosCount b true - 1)) := by
  rw [← binDI2_oversample hk b]
  simp only [binDI2_def, binPosCount_def, binGroupCount_def, moveBin_def, oversampleBin_def]
    at hk11 hn0 ⊢; norm_num
  rw [Nat.cast_sub (Nat.mul_pos hk h11_ge)]; push_cast
  obtain ⟨_, _, _, _⟩ : (0 : ℝ) < k ∧ (0 : ℝ) < b true true ∧
      (0 : ℝ) < (k : ℝ) * b true true - 1 ∧ (0 : ℝ) < (b false false : ℝ) + b false true :=
    ⟨by exact_mod_cast hk, by exact_mod_cast (by omega : 0 < b true true),
      sub_pos.2 (by exact_mod_cast hk11), by exact_mod_cast hn0⟩
  rw [show (k : ℝ) * b true false + 1 + ((k : ℝ) * b true true - 1) =
    (k : ℝ) * (b true false + b true true) by ring, ← mul_add (k : ℝ)]
  field_simp; ring

/-- `1/k` scaling bound and exact ratio for `app:eq:change_2`. -/
theorem binDI2_moveBin_change2_ratio_and_bound {k : ℕ} (hk : 1 ≤ k) (b : Bool → Bool → ℕ)
    (h01 : 0 < binPosCount b false) (h11 : 1 < binPosCount b true)
    (hn0 : 0 < binGroupCount b false) :
    let d1 := binDI2 (moveBin b (true, true) (true, false) 1) - binDI2 b
    let dk := binDI2 (moveBin (oversampleBin k b) (true, true) (true, false) 1) - binDI2 b
    (k : ℝ) * dk ≤ d1 ∧
      dk / d1 = ((binPosCount b true : ℝ) - 1) / ((k : ℝ) * binPosCount b true - 1) := by
  intro d1 dk
  have hk11 : 1 < k * binPosCount b true := lt_of_lt_of_le h11 (Nat.le_mul_of_pos_left _ hk)
  have h1 := binDI2_moveBin_change2_oversample one_pos b h11.le (by simpa using h11) hn0
  rw [oversampleBin_one, Nat.cast_one, one_mul] at h1
  have hk_eq := binDI2_moveBin_change2_oversample hk b h11.le hk11 hn0
  change dk = _ at hk_eq; change d1 = _ at h1
  obtain ⟨_, _, _, _, _, _⟩ : (1 : ℝ) ≤ k ∧ 0 < (k : ℝ) * binPosCount b true - 1 ∧
      0 < (binPosCount b true : ℝ) - 1 ∧ (0 : ℝ) < binGroupCount b false ∧
      (0 : ℝ) < binPosCount b false ∧ (0 : ℝ) < binGroupCount b true :=
    ⟨by exact_mod_cast hk, sub_pos.2 (by exact_mod_cast hk11), sub_pos.2 (by exact_mod_cast h11),
      by exact_mod_cast hn0, by exact_mod_cast h01,
      by exact_mod_cast (by rw [binGroupCount_def]; rw [binPosCount_def] at h11; omega : 0 < _)⟩
  refine ⟨?_, by rw [hk_eq, h1]; field_simp⟩; rw [hk_eq, h1]
  rw [show (k : ℝ) * (((binPosCount b false : ℝ) * binGroupCount b true) /
      ((binGroupCount b false : ℝ) * binPosCount b true * ((k : ℝ) * binPosCount b true - 1))) =
      ((binPosCount b false : ℝ) * binGroupCount b true) / ((binGroupCount b false : ℝ) *
        binPosCount b true * (binPosCount b true - 1 / k)) by field_simp]
  have : (1 : ℝ) / k ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- Variation `app:eq:change_3` (`(1,0) → (0,1)`) under `k`-fold oversampling with `n₂ ↦ n₀`
repaired (`main_all.tex:1268, 1274`). -/
theorem binDI2_moveBin_change3_oversample {k : ℕ} (hk : 0 < k) (b : Bool → Bool → ℕ)
    (h10 : 1 ≤ b true false) (h11 : 0 < binPosCount b true) (hn0 : 0 < binGroupCount b false) :
    binDI2 (moveBin (oversampleBin k b) (true, false) (false, true) 1) - binDI2 b =
      ((k : ℝ) * binGroupCount b true * binGroupCount b false - (k : ℝ) * binPosCount b false *
        (binGroupCount b true + binGroupCount b false) - binGroupCount b false) /
        ((k : ℝ) * binPosCount b true * binGroupCount b false *
          ((k : ℝ) * binGroupCount b false + 1)) := by
  rw [← binDI2_oversample hk b]
  simp only [binDI2_def, binPosCount_def, binGroupCount_def, moveBin_def, oversampleBin_def]
    at h11 hn0 ⊢; norm_num
  rw [Nat.cast_sub (Nat.mul_pos hk h10)]; push_cast
  obtain ⟨_, _, _⟩ : (0 : ℝ) < k ∧ (0 : ℝ) < b true true ∧
      (0 : ℝ) < (b false false : ℝ) + b false true :=
    ⟨by exact_mod_cast hk, by exact_mod_cast h11, by exact_mod_cast hn0⟩
  rw [← mul_add (k : ℝ) (b false false : ℝ) (b false true : ℝ)]
  have : (k : ℝ) * (b false false : ℝ) + ((k : ℝ) * b false true + 1) ≠ 0 := by positivity
  field_simp; ring

/-- `k = 10` specialization of `binDI2_moveBin_change3_oversample` (`n₂ ↦ n₀`). -/
theorem binDI2_moveBin_change3_ten (b : Bool → Bool → ℕ) (h10 : 1 ≤ b true false)
    (h11 : 0 < binPosCount b true) (hn0 : 0 < binGroupCount b false) :
    binDI2 (moveBin (oversampleBin 10 b) (true, false) (false, true) 1) - binDI2 b =
      ((binGroupCount b true : ℝ) * binGroupCount b false - (binPosCount b false : ℝ) *
        (binGroupCount b true + binGroupCount b false) - (binGroupCount b false : ℝ) / 10) /
        ((binPosCount b true : ℝ) * binGroupCount b false *
          (10 * (binGroupCount b false : ℝ) + 1)) := by
  rw [binDI2_moveBin_change3_oversample (by norm_num : 0 < 10) b h10 h11 hn0]; push_cast
  have : (0 : ℝ) < binPosCount b true := Nat.cast_pos.2 h11
  have : (0 : ℝ) < binGroupCount b false := Nat.cast_pos.2 hn0; field_simp

/-- **Refutation of the `n₂` typo in `app:eq:change_3`** (`main_all.tex:1268`). -/
theorem change3_n2_typo_ne (b : Bool → Bool → ℕ) (h10 : 1 ≤ b true false)
    (h01 : 0 < binPosCount b false) (h11 : 0 < binPosCount b true)
    (hn0 : 0 < binGroupCount b false) {n₂ : ℝ} (hne : n₂ ≠ (binGroupCount b false : ℝ)) :
    binDI2 (moveBin b (true, false) (false, true) 1) - binDI2 b ≠
      ((binGroupCount b true : ℝ) * binGroupCount b false -
          (binPosCount b false : ℝ) * (binGroupCount b true + n₂) - binGroupCount b false) /
        ((binPosCount b true : ℝ) * binGroupCount b false * (binGroupCount b false + 1)) := by
  have h1 := binDI2_moveBin_change3_oversample one_pos b h10 h11 hn0
  simp only [oversampleBin_one, Nat.cast_one, one_mul] at h1; rw [h1]; intro heq
  have : (0 : ℝ) < binPosCount b true := Nat.cast_pos.2 h11
  have : (0 : ℝ) < binGroupCount b false := Nat.cast_pos.2 hn0
  have hden : (binPosCount b true : ℝ) * binGroupCount b false *
      (binGroupCount b false + 1) ≠ 0 := by positivity
  have hdiff : (binPosCount b false : ℝ) * (n₂ - binGroupCount b false) = 0 := by
    linarith [mul_right_cancel₀ hden ((div_eq_div_iff hden hden).1 heq)]
  exact (mul_eq_zero.1 hdiff).elim (absurd · (by exact_mod_cast h01.ne')) (hne ∘ sub_eq_zero.1)

/-- Variation `app:eq:change_4` (`(1,1) → (0,1)`) under `k`-fold oversampling. -/
theorem binDI2_moveBin_change4_oversample {k : ℕ} (hk : 0 < k) (b : Bool → Bool → ℕ)
    (h11_ge : 1 ≤ b true true) (hk11 : 1 < k * binPosCount b true)
    (hn0 : 0 < binGroupCount b false) :
    binDI2 (moveBin (oversampleBin k b) (true, true) (false, true) 1) - binDI2 b =
      ((-(k : ℝ) * binPosCount b false * binPosCount b true * binGroupCount b false +
        (k : ℝ) * binGroupCount b true * binPosCount b true * binGroupCount b false -
        (binPosCount b true : ℝ) * binGroupCount b false) -
        ((k : ℝ) * binPosCount b false * binGroupCount b true * binPosCount b true -
        (k : ℝ) * binPosCount b false * binGroupCount b true * binGroupCount b false -
        (binPosCount b false : ℝ) * binGroupCount b true)) / ((binPosCount b true : ℝ) *
        binGroupCount b false * ((k : ℝ) * binPosCount b true - 1) *
        ((k : ℝ) * binGroupCount b false + 1)) := by
  rw [← binDI2_oversample hk b]
  simp only [binDI2_def, binPosCount_def, binGroupCount_def, moveBin_def, oversampleBin_def]
    at hk11 hn0 ⊢; norm_num
  rw [Nat.cast_sub (Nat.mul_pos hk h11_ge)]; push_cast
  obtain ⟨_, _, _, _⟩ : (0 : ℝ) < k ∧ (0 : ℝ) < b true true ∧
      (0 : ℝ) < (k : ℝ) * b true true - 1 ∧ (0 : ℝ) < (b false false : ℝ) + b false true :=
    ⟨by exact_mod_cast hk, by exact_mod_cast (by omega : 0 < b true true),
      sub_pos.2 (by exact_mod_cast hk11), by exact_mod_cast hn0⟩
  rw [← mul_add (k : ℝ) (b false false : ℝ) (b false true : ℝ)]
  have : (k : ℝ) * (b false false : ℝ) + ((k : ℝ) * b false true + 1) ≠ 0 := by positivity
  field_simp; ring

/-- `k = 10` specialization of `binDI2_moveBin_change4_oversample` (`main_all.tex:1291`). -/
theorem binDI2_moveBin_change4_ten (b : Bool → Bool → ℕ)
    (h11 : 1 ≤ b true true) (hn0 : 0 < binGroupCount b false) :
    binDI2 (moveBin (oversampleBin 10 b) (true, true) (false, true) 1) - binDI2 b =
      ((-10 * (binPosCount b false : ℝ) * binPosCount b true * binGroupCount b false +
        10 * (binGroupCount b true : ℝ) * binPosCount b true * binGroupCount b false -
        (binPosCount b true : ℝ) * binGroupCount b false) -
        (10 * (binPosCount b false : ℝ) * binGroupCount b true * binPosCount b true -
        10 * (binPosCount b false : ℝ) * binGroupCount b true * binGroupCount b false -
        (binPosCount b false : ℝ) * binGroupCount b true)) / ((binPosCount b true : ℝ) *
        binGroupCount b false * (10 * (binPosCount b true : ℝ) - 1) *
        (10 * (binGroupCount b false : ℝ) + 1)) := by
  simpa only [Nat.cast_ofNat] using binDI2_moveBin_change4_oversample
    (by norm_num : 0 < 10) b h11 (by rw [binPosCount_def]; omega) hn0

end Oversampling

/-! ### 4. Constrained matching `M_{W(X, S, Ŷ)}` and Equality of Odds reduction -/
section ConstrainedMatching

/-- Single-point replacement `τ_{i₀}(Z)` replacing sample `i₀` by `Z k` (`main_all.tex:351`). -/
def replaceSampleAt {α : Type*} {n : ℕ} (Z : Fin n → α) (i₀ k : Fin n) (i : Fin n) : α :=
  if i = i₀ then Z k else Z i
/-- Definitional equation for `replaceSampleAt`. -/
theorem replaceSampleAt_def {α : Type*} {n : ℕ} (Z : Fin n → α) (i₀ k i : Fin n) :
    replaceSampleAt Z i₀ k i = if i = i₀ then Z k else Z i := by rfl

/-- Evaluation of `replaceSampleAt` at `i₀`. -/
@[simp] theorem replaceSampleAt_apply_self {α : Type*} {n : ℕ} (Z : Fin n → α) (i₀ k : Fin n) :
    replaceSampleAt Z i₀ k i₀ = Z k := by simp [replaceSampleAt_def]

/-- **Quadratic Wasserstein bound for constrained matching**: replacing one point `i₀` by `Z k`
shifts `W₂²` by at most `n⁻¹ * dist (Z i₀) (Z k) ^ 2`. -/
theorem wassersteinEDist_two_uniformProbMeasure_replaceSampleAt_le {α : Type*} {n : ℕ}
    [PseudoMetricSpace α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (Z : Fin n → α) (i₀ k : Fin n) :
    (TauCeti.wassersteinEDist 2 (uniformProbMeasure (replaceSampleAt Z i₀ k))
        (uniformProbMeasure Z)).toReal ^ 2 ≤ (n : ℝ)⁻¹ * dist (Z i₀) (Z k) ^ 2 := by
  rw [uniformProbMeasure_def, uniformProbMeasure_def]
  refine (MeasureTheory.wassersteinEDist_two_finiteProbMeasure_toReal_sq_le_sum
    (replaceSampleAt Z i₀ k) Z (w := fun _ : Fin n ↦ (Fintype.card (Fin n) : ℝ)⁻¹)
    (fun _ ↦ by positivity)).trans_eq ?_
  rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [replaceSampleAt_def, hne])
    (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]; simp [Fintype.card_fin, dist_comm]

/-- Normalized greedy score `(DI(Z') - DI(Z)) / d(Z_{i₀}, Z_k)` (`main_all.tex:353`). -/
def matchingScoreDI {α : Type*} {n : ℕ} [PseudoMetricSpace α] [MeasurableSpace α]
    (Z : Fin n → α) (S Yhat : α → Bool) (i₀ k : Fin n) : ℝ :=
  (disparateImpact (uniformProbMeasure (replaceSampleAt Z i₀ k)) S Yhat -
      disparateImpact (uniformProbMeasure Z) S Yhat) / dist (Z i₀) (Z k)
/-- Definitional equation for `matchingScoreDI`. -/
theorem matchingScoreDI_def {α : Type*} {n : ℕ} [PseudoMetricSpace α] [MeasurableSpace α]
    (Z : Fin n → α) (S Yhat : α → Bool) (i₀ k : Fin n) :
    matchingScoreDI Z S Yhat i₀ k =
      (disparateImpact (uniformProbMeasure (replaceSampleAt Z i₀ k)) S Yhat -
          disparateImpact (uniformProbMeasure Z) S Yhat) / dist (Z i₀) (Z k) := by rfl

/-- Normalized greedy score `-(EoO(Z') - EoO(Z)) / d(Z_{i₀}, Z_k)` (`main_all.tex:761`). -/
def matchingScoreEoO {α : Type*} {n : ℕ} [PseudoMetricSpace α] [MeasurableSpace α]
    (Z : Fin n → α) (S Yhat Y : α → Bool) (i₀ k : Fin n) : ℝ :=
  -(equalityOfOddsGap (uniformProbMeasure (replaceSampleAt Z i₀ k)) S Yhat Y -
      equalityOfOddsGap (uniformProbMeasure Z) S Yhat Y) / dist (Z i₀) (Z k)
/-- Definitional equation for `matchingScoreEoO`. -/
theorem matchingScoreEoO_def {α : Type*} {n : ℕ} [PseudoMetricSpace α] [MeasurableSpace α]
    (Z : Fin n → α) (S Yhat Y : α → Bool) (i₀ k : Fin n) :
    matchingScoreEoO Z S Yhat Y i₀ k =
      -(equalityOfOddsGap (uniformProbMeasure (replaceSampleAt Z i₀ k)) S Yhat Y -
          equalityOfOddsGap (uniformProbMeasure Z) S Yhat Y) / dist (Z i₀) (Z k) := by rfl

/-- Multiplicative Equality of Odds ratio on `{Y = 1}` (`main_all.tex:749`). -/
def multEqualityOfOdds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S Yhat Y : Ω → Bool) : ℝ :=
  min (condPosRate P S Yhat Y false) (condPosRate P S Yhat Y true) /
    max (condPosRate P S Yhat Y false) (condPosRate P S Yhat Y true)
/-- Definitional equation for `multEqualityOfOdds`. -/
theorem multEqualityOfOdds_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S Yhat Y : Ω → Bool) : multEqualityOfOdds P S Yhat Y =
      min (condPosRate P S Yhat Y false) (condPosRate P S Yhat Y true) /
        max (condPosRate P S Yhat Y false) (condPosRate P S Yhat Y true) := by rfl

/-- Conditioning on `{ω | Y ω = true}` reduces `posRate` to `condPosRate`. -/
theorem posRate_cond_eq_condPosRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {S Yhat Y : Ω → Bool} (hS : Measurable S) (hY : Measurable Y)
    (s : Bool) : posRate (P[|{ω | Y ω = true}]) S Yhat s = condPosRate P S Yhat Y s := by
  rw [posRate_def, condPosRate_def, ProbabilityTheory.cond_cond_eq_cond_inter
    (s := {ω | Y ω = true}) (t := {ω | S ω = s}) (hY (measurableSet_singleton true))
    (hS (measurableSet_singleton s)),
    show {ω | Y ω = true} ∩ {ω | S ω = s} = {ω | S ω = s ∧ Y ω = true} by ext ω; simp [and_comm]]

/-- **Appendix A reduction (`main_all.tex:749`)**: multiplicative Equality of Odds on `P` equals
`disparateImpact` on the conditional distribution `P[|{ω | Y ω = true}]`. -/
theorem disparateImpact_cond_eq_multEqualityOfOdds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {S Yhat Y : Ω → Bool} (hS : Measurable S) (hY : Measurable Y) :
    disparateImpact (P[|{ω | Y ω = true}]) S Yhat = multEqualityOfOdds P S Yhat Y := by
  rw [disparateImpact_def, multEqualityOfOdds_def,
    posRate_cond_eq_condPosRate P hS hY false, posRate_cond_eq_condPosRate P hS hY true]

/-- Additive `equalityOfOddsGap` on `P` equals `demographicParityGap` on `P[|{ω | Y ω = true}]`. -/
theorem demographicParityGap_cond_eq_equalityOfOddsGap {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {S Yhat Y : Ω → Bool}
    (hS : Measurable S) (hY : Measurable Y) :
    demographicParityGap (P[|{ω | Y ω = true}]) S Yhat = equalityOfOddsGap P S Yhat Y := by
  rw [demographicParityGap_def, equalityOfOddsGap_def,
    posRate_cond_eq_condPosRate P hS hY true, posRate_cond_eq_condPosRate P hS hY false]

end ConstrainedMatching
end Papers.arxiv_2507_20708
