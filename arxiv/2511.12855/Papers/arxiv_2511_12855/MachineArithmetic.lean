module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stromberg, "Compact Schemes for
   $A^+B$, $A^+AB$ and $AA^+B$", arXiv:2511.12855, https://arxiv.org/abs/2511.12855. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import Papers.arxiv_2511_12855.BinadeDotBounds
public import Papers.arxiv_2511_12855.LUFactorization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Pivot Criteria and Rounding Error Analysis

This module formalizes Appendix A ("Note on machine arithmetic") of Stromberg's paper on compact
in-place $LU$ rank factorization and pseudoinverse schemes under standard Lean axioms:

1. **Simple threshold & Jeannerod–Rump bound `(A.16)`**: `simplePivotAccepted`, `BinadeDotTree`,
   `evalBinadeDotTree`, `flBinadeDot`, `jeannerod_rump_binade_dot_bound`, and the `flDot` bridge
   `flBinadeDot_eq_flDot` / `flBinadeDot_higham_bound`.
2. **Nonzeroness criterion `(A.17)` & $K$-sparsity refinement**: `phiBound`,
   `dot_ne_zero_of_fl_gt`, `nonzeroPairCount`, and `dot_ne_zero_of_sparse_fl_gt`.
3. **Real fine method `(A.18)`**: `luElimExact`, `real_fine_method_ne_zero`, and
   `real_fine_method_full_ne_zero`.
4. **Complex inner-product bounds `(A.19)`–`(A.20)`**: `jeannerod_rump_complex_binade_dot_bound` and
   `complex_dot_ne_zero_of_fl_gt`.
5. **Complex fine method `(A.21)` (repaired & counterexample)**: `complex_fine_method_ne_zero`
   (indexed by pivot columns $\gamma_k$) and `exists_verbatim_complex_fine_counterexample`
   ($2 \times 3$ counterexample for unpermuted index $k$ reachable via Algorithm A.1).
6. **Real and complex coarse methods `(A.22)`–`(A.23)`**: `luKappa`, `maxAbsEntry`, `maxReEntry`,
   `maxImEntry`, `real_coarse_method_implies_fine`, `real_coarse_method_ne_zero`,
   `complex_coarse_method_implies_fine`, and `complex_coarse_method_ne_zero`.

## Source correspondence

- Appendix A (`compact.tex`, lines 535–573): simple threshold (line 535), `(A.16)`
  (lines 536–537), `(A.17)` (lines 538–540), `(A.18)` (lines 541–544), `(A.19)`–`(A.20)`
  (lines 545–550), `(A.21)` (lines 552–558), and `(A.22)`–`(A.23)` (lines 560–569).
-/

public section

open scoped ComplexOrder Matrix
open FloatingPoint

namespace Papers.arxiv_2511_12855

/-! ### Simple Threshold Method and Relative Error Multiplier $\phi(a)$ -/

/-- Acceptance predicate for the simple pivot threshold test `ε < c`. -/
@[nolint defsWithUnderscore]
def simplePivotAccepted (ε c : ℝ) : Prop := ε < c
/-- Definitional unfolding of `simplePivotAccepted`. -/
theorem simplePivotAccepted_def (ε c : ℝ) : simplePivotAccepted ε c = (ε < c) := by rfl
/-- Characterization of `simplePivotAccepted`. -/
@[simp, grind =] theorem simplePivotAccepted_iff (ε c : ℝ) : simplePivotAccepted ε c ↔ ε < c :=
  Iff.rfl
/-- With threshold `ε = 0`, `simplePivotAccepted 0 c` coincides with `0 < c`. -/
theorem simplePivotAccepted_zero_iff (c : ℝ) : simplePivotAccepted 0 c ↔ 0 < c := Iff.rfl

/-- Relative error amplification factor $\phi(a) = au / (1 - au)$ used in Appendix A. -/
@[nolint defsWithUnderscore]
noncomputable def phiBound (a u : ℝ) : ℝ := a * u / (1 - a * u)
/-- Definitional unfolding of `phiBound`. -/
theorem phiBound_def (a u : ℝ) : phiBound a u = a * u / (1 - a * u) := by rfl
/-- Evaluation of `phiBound a u`. -/
@[simp, grind =] theorem phiBound_apply (a u : ℝ) : phiBound a u = a * u / (1 - a * u) := by rfl

/-- `phiBound a u` is nonnegative whenever `0 ≤ a`, `0 ≤ u`, and `a * u < 1`. -/
theorem phiBound_nonneg {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hau : a * u < 1) : 0 ≤ phiBound a u :=
  div_nonneg (mul_nonneg ha hu) (sub_pos.mpr hau).le

/-- Monotonicity of `phiBound a u` in `a` on `[0, 1 / u)` when `0 ≤ u`. -/
theorem phiBound_mono_left {a b u : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hu : 0 ≤ u) (hbu : b * u < 1) :
    phiBound a u ≤ phiBound b u := by
  have hau : a * u < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hab hu) hbu
  rw [phiBound_def, phiBound_def, div_le_div_iff₀ (sub_pos.mpr hau) (sub_pos.mpr hbu)]
  have hmul : a * u ≤ b * u := mul_le_mul_of_nonneg_right hab hu
  have hnn : 0 ≤ a * u := mul_nonneg ha hu
  nlinarith

/-- Higham's classical $\gamma_n = nu / (1 - nu)$ upper bound on $(1 + u)^n - 1$ for `0 ≤ u` and
`n * u < 1`. -/
theorem one_add_pow_sub_one_le_phiBound (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) :
    (1 + u) ^ n - 1 ≤ phiBound n u := by
  rw [phiBound_def, le_div_iff₀ (sub_pos.mpr hnu)]
  induction n with
  | zero => simp
  | succ k ih =>
      have hk_u : (k : ℝ) * u < 1 := lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hu) hnu
      have ih' := ih hk_u
      have hpow_ge : 1 ≤ (1 + u) ^ k := one_le_pow₀ (by linarith)
      rw [pow_succ, Nat.cast_succ]
      have hnn : 0 ≤ u * ((1 + u) ^ k * (((k : ℝ) + 1) * u)) :=
        mul_nonneg hu (mul_nonneg (le_trans zero_le_one hpow_ge) (by positivity))
      nlinarith

/-! ### Nonzeroness Criterion `(A.17)` and $K$-Sparsity Refinement -/

section NonzeronessCriterion

/-- General nonzeroness certification from a forward error bound `a * u * M` and an approximate
magnitude sum `M_hat`. -/
theorem ne_zero_of_phiBound_lt {s s_hat M M_hat a u : ℝ}
    (hau_nn : 0 ≤ a * u) (hau_lt : a * u < 1)
    (hs : |s_hat - s| ≤ a * u * M) (hM_hat : |M_hat - M| ≤ a * u * M)
    (hgt : phiBound a u * M_hat < |s_hat|) : s ≠ 0 := by
  intro hs0; rw [hs0, sub_zero] at hs
  have hden : 0 < 1 - a * u := sub_pos.mpr hau_lt
  have hM_lo : (1 - a * u) * M ≤ M_hat := by
    have : M - M_hat ≤ |M_hat - M| := by rw [abs_sub_comm]; exact le_abs_self (M - M_hat)
    linarith
  have hprod : a * u * M ≤ phiBound a u * M_hat := by
    calc a * u * M = phiBound a u * ((1 - a * u) * M) := by rw [phiBound_def]; field_simp [hden.ne']
      _ ≤ phiBound a u * M_hat := mul_le_mul_of_nonneg_left hM_lo (div_nonneg hau_nn hden.le)
  linarith

/-- **Nonzeroness criterion `(A.17)`**: if `0 ≤ u`, `n * u < 1`,
`nu_hat` approximates `x^T y` within `n * u * |x|^T |y|`, `nu_a` approximates `|x|^T |y|` within
`n * u * |x|^T |y|`, and `phiBound n u * nu_a < |nu_hat|`, then `x^T y ≠ 0`. -/
theorem dot_ne_zero_of_fl_gt {n : ℕ} (x y : Fin n → ℝ) {u nu_hat nu_a : ℝ}
    (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1)
    (h_dot : |nu_hat - ∑ i : Fin n, x i * y i| ≤ (n : ℝ) * u * ∑ i : Fin n, |x i| * |y i|)
    (h_abs : |nu_a - (∑ i : Fin n, |x i| * |y i|)| ≤ (n : ℝ) * u * ∑ i : Fin n, |x i| * |y i|)
    (hgt : phiBound n u * nu_a < |nu_hat|) : ∑ i : Fin n, x i * y i ≠ 0 :=
  ne_zero_of_phiBound_lt (mul_nonneg (Nat.cast_nonneg n) hu) hnu h_dot h_abs hgt

/-- Number of index positions `i : Fin n` where both `x i ≠ 0` and `y i ≠ 0`. -/
@[nolint defsWithUnderscore]
noncomputable def nonzeroPairCount {n : ℕ} (x y : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 ∧ y i ≠ 0).card
/-- Definitional unfolding of `nonzeroPairCount`. -/
theorem nonzeroPairCount_def {n : ℕ} (x y : Fin n → ℝ) :
    nonzeroPairCount x y = (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 ∧ y i ≠ 0).card := by rfl
/-- `nonzeroPairCount x y ≤ n`. -/
theorem nonzeroPairCount_le {n : ℕ} (x y : Fin n → ℝ) : nonzeroPairCount x y ≤ n := by
  rw [nonzeroPairCount_def]; exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- Exact inner product restricts to indices where both `x i ≠ 0` and `y i ≠ 0`. -/
theorem sum_mul_eq_sum_nonzeroPairs {n : ℕ} (x y : Fin n → ℝ) : ∑ i : Fin n, x i * y i =
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0 ∧ y i ≠ 0), x i * y i := by
  symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_ne_iff] at hi
  rcases hi with h | h <;> simp [h]

/-- Sum of absolute products restricts to indices where both `x i ≠ 0` and `y i ≠ 0`. -/
theorem sum_abs_mul_eq_sum_nonzeroPairs {n : ℕ} (x y : Fin n → ℝ) : ∑ i : Fin n, |x i| * |y i| =
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0 ∧ y i ≠ 0), |x i| * |y i| := by
  symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_ne_iff] at hi
  rcases hi with h | h <;> simp [h]

/-- **$K$-sparsity Jeannerod–Rump bound**: evaluating over the `K = nonzeroPairCount x y` nonzero
product pairs yields forward error at most `K * unitRoundoff p * |x|^T |y|`. -/
theorem jeannerod_rump_sparse_binade_dot_bound {n : ℕ} {p : ℕ} (hp : 1 ≤ p)
    {x y : Fin n → ℝ} (hx : ∀ i, IsBinaryFloat p (x i)) (hy : ∀ i, IsBinaryFloat p (y i))
    (t : BinadeDotTree n) (ht : t.Valid)
    (hidx : t.indices = Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 ∧ y i ≠ 0) :
    |evalBinadeDotTree p x y t - ∑ i : Fin n, x i * y i| ≤
      (nonzeroPairCount x y : ℝ) * unitRoundoff p * ∑ i : Fin n, |x i| * |y i| := by
  have h := jeannerod_rump_binade_dot_subset_bound hp hx hy t ht
  rwa [hidx, ← nonzeroPairCount_def, ← sum_mul_eq_sum_nonzeroPairs,
    ← sum_abs_mul_eq_sum_nonzeroPairs] at h

/-- **$K$-sparsity nonzeroness refinement**: if zero-product pairs are omitted and
`K = nonzeroPairCount x y` satisfies `K * u < 1` and `phiBound K u * nu_a < |nu_hat|`, then
`x^T y ≠ 0`. -/
theorem dot_ne_zero_of_sparse_fl_gt {n : ℕ} (x y : Fin n → ℝ) {u nu_hat nu_a : ℝ}
    (hu : 0 ≤ u) (hKu : (nonzeroPairCount x y : ℝ) * u < 1)
    (h_dot : |nu_hat - ∑ i : Fin n, x i * y i| ≤
      (nonzeroPairCount x y : ℝ) * u * ∑ i : Fin n, |x i| * |y i|)
    (h_abs : |nu_a - (∑ i : Fin n, |x i| * |y i|)| ≤
      (nonzeroPairCount x y : ℝ) * u * ∑ i : Fin n, |x i| * |y i|)
    (hgt : phiBound (nonzeroPairCount x y) u * nu_a < |nu_hat|) : ∑ i : Fin n, x i * y i ≠ 0 :=
  ne_zero_of_phiBound_lt (mul_nonneg (Nat.cast_nonneg _) hu) hKu h_dot h_abs hgt

end NonzeronessCriterion

/-! ### Real Fine Method `(A.18)` -/

section RealFineMethod

/-- Exact arithmetic value of the right-hand side of the elimination assignment `(A.3)`:
`A (ρ i) ℓ - ∑ k : Fin r, A (ρ i) (γ k) * A (ρ k) ℓ`. -/
@[nolint defsWithUnderscore]
def luElimExact {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin m) (Fin n) 𝕜)
    (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr : r ≤ m) (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) : 𝕜 :=
  A (ρ i) ℓ - ∑ k : Fin r, A (ρ i) (γ k) * A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ
/-- Definitional unfolding of `luElimExact`. -/
theorem luElimExact_def {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin m) (Fin n) 𝕜)
    (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr : r ≤ m) (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) :
    luElimExact A ρ hr γ i ℓ =
      A (ρ i) ℓ - ∑ k : Fin r, A (ρ i) (γ k) * A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ := by rfl
/-- Evaluation of `luElimExact`. -/
@[simp, grind =] theorem luElimExact_apply {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr : r ≤ m)
    (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) : luElimExact A ρ hr γ i ℓ =
      A (ρ i) ℓ - ∑ k : Fin r, A (ρ i) (γ k) * A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ := by rfl

/-- Left vector of length `r + 1` representing `luElimExact` as an inner product. -/
@[nolint defsWithUnderscore]
def luElimLeftVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : Equiv.Perm (Fin m))
    {r : ℕ} (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) : Fin (r + 1) → ℝ :=
  Fin.cases (A (ρ i) ℓ) (fun k ↦ A (ρ i) (γ k))

/-- Definitional unfolding of `luElimLeftVec`. -/
theorem luElimLeftVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : Equiv.Perm (Fin m))
    {r : ℕ} (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) :
    luElimLeftVec A ρ γ i ℓ = Fin.cases (A (ρ i) ℓ) (fun k ↦ A (ρ i) (γ k)) := by rfl

/-- Right vector of length `r + 1` representing `luElimExact` as an inner product. -/
@[nolint defsWithUnderscore]
def luElimRightVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : Equiv.Perm (Fin m))
    {r : ℕ} (hr : r ≤ m) (ℓ : Fin n) : Fin (r + 1) → ℝ :=
  Fin.cases 1 (fun k ↦ -A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ)

/-- Definitional unfolding of `luElimRightVec`. -/
theorem luElimRightVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : Equiv.Perm (Fin m))
    {r : ℕ} (hr : r ≤ m) (ℓ : Fin n) :
    luElimRightVec A ρ hr ℓ =
      Fin.cases 1 (fun k ↦ -A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ) := by rfl

/-- `luElimExact` equals the length-`(r + 1)` inner product of `luElimLeftVec` and
`luElimRightVec`. -/
theorem luElimExact_eq_dot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : Equiv.Perm (Fin m))
    {r : ℕ} (hr : r ≤ m) (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) : luElimExact A ρ hr γ i ℓ =
      ∑ j : Fin (r + 1), luElimLeftVec A ρ γ i ℓ j * luElimRightVec A ρ hr ℓ j := by
  rw [Fin.sum_univ_succ, luElimExact_apply]; simp [luElimLeftVec, luElimRightVec, sub_eq_add_neg]

/-- The absolute inner product of `luElimLeftVec` and `luElimRightVec` equals
`|A (ρ i) ℓ| + ∑ k : Fin r, |A (ρ i) (γ k)| * |A (ρ k) ℓ|`. -/
theorem luElimAbsSum_eq_dot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : Equiv.Perm (Fin m))
    {r : ℕ} (hr : r ≤ m) (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) :
    |A (ρ i) ℓ| + ∑ k : Fin r, |A (ρ i) (γ k)| * |A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ| =
      ∑ j : Fin (r + 1), |luElimLeftVec A ρ γ i ℓ j| * |luElimRightVec A ρ hr ℓ j| := by
  rw [Fin.sum_univ_succ]; simp [luElimLeftVec, luElimRightVec]

/-- Active operation count `K` in `(A.18)`. -/
@[nolint defsWithUnderscore]
noncomputable def luElimRealNonzeroCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr : r ≤ m) (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) : ℕ :=
  (if A (ρ i) ℓ ≠ 0 then 1 else 0) + (Finset.univ.filter fun k : Fin r ↦
    A (ρ i) (γ k) ≠ 0 ∧ A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ ≠ 0).card

/-- Definitional unfolding of `luElimRealNonzeroCount`. -/
theorem luElimRealNonzeroCount_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr : r ≤ m) (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) :
    luElimRealNonzeroCount A ρ hr γ i ℓ =
      (if A (ρ i) ℓ ≠ 0 then 1 else 0) + (Finset.univ.filter fun k : Fin r ↦
        A (ρ i) (γ k) ≠ 0 ∧ A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ ≠ 0).card := by rfl

/-- `luElimRealNonzeroCount` equals `nonzeroPairCount` on `luElimLeftVec` and `luElimRightVec`. -/
theorem luElimRealNonzeroCount_eq_nonzeroPairCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr : r ≤ m) (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) :
    luElimRealNonzeroCount A ρ hr γ i ℓ =
      nonzeroPairCount (luElimLeftVec A ρ γ i ℓ) (luElimRightVec A ρ hr ℓ) := by
  rw [luElimRealNonzeroCount, nonzeroPairCount_def, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_succ]
  simp [luElimLeftVec, luElimRightVec]

/-- `luElimRealNonzeroCount ≤ r + 1`. -/
theorem luElimRealNonzeroCount_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr : r ≤ m) (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) :
    luElimRealNonzeroCount A ρ hr γ i ℓ ≤ r + 1 := by
  rw [luElimRealNonzeroCount_eq_nonzeroPairCount]; exact nonzeroPairCount_le _ _

/-- **Real fine method `(A.18)`**: if `0 ≤ u`, `K * u < 1` where
`K = luElimRealNonzeroCount A ρ hr γ i ℓ`, `a_hat` and `s_hat` satisfy the `K * u` forward error
bounds, and `phiBound K u * s_hat < |a_hat|`, then `luElimExact A ρ hr γ i ℓ ≠ 0`. -/
theorem real_fine_method_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : Equiv.Perm (Fin m))
    {r : ℕ} (hr : r ≤ m) (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) {u a_hat s_hat : ℝ}
    (hu : 0 ≤ u) (hKu : (luElimRealNonzeroCount A ρ hr γ i ℓ : ℝ) * u < 1)
    (ha_err : |a_hat - luElimExact A ρ hr γ i ℓ| ≤ (luElimRealNonzeroCount A ρ hr γ i ℓ : ℝ) * u *
      (|A (ρ i) ℓ| + ∑ k : Fin r, |A (ρ i) (γ k)| * |A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ|))
    (hs_err : |s_hat - (|A (ρ i) ℓ| + ∑ k : Fin r,
        |A (ρ i) (γ k)| * |A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ|)| ≤
      (luElimRealNonzeroCount A ρ hr γ i ℓ : ℝ) * u *
        (|A (ρ i) ℓ| + ∑ k : Fin r, |A (ρ i) (γ k)| * |A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ|))
    (hgt : phiBound (luElimRealNonzeroCount A ρ hr γ i ℓ) u * s_hat < |a_hat|) :
    luElimExact A ρ hr γ i ℓ ≠ 0 := by
  rw [luElimExact_eq_dot]
  refine dot_ne_zero_of_sparse_fl_gt (luElimLeftVec A ρ γ i ℓ) (luElimRightVec A ρ hr ℓ)
    (nu_hat := a_hat) (nu_a := s_hat) hu (by rwa [← luElimRealNonzeroCount_eq_nonzeroPairCount])
    ?_ ?_ (by rwa [← luElimRealNonzeroCount_eq_nonzeroPairCount])
  · rwa [← luElimRealNonzeroCount_eq_nonzeroPairCount, ← luElimExact_eq_dot, ← luElimAbsSum_eq_dot]
  · rwa [← luElimRealNonzeroCount_eq_nonzeroPairCount, ← luElimAbsSum_eq_dot]

/-- Unsparsified real fine method with `r + 1` in place of `K`. -/
theorem real_fine_method_full_ne_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr : r ≤ m)
    (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) {u a_hat s_hat : ℝ}
    (hu : 0 ≤ u) (hru : ((r + 1 : ℕ) : ℝ) * u < 1)
    (ha_err : |a_hat - luElimExact A ρ hr γ i ℓ| ≤ ((r + 1 : ℕ) : ℝ) * u *
      (|A (ρ i) ℓ| + ∑ k : Fin r, |A (ρ i) (γ k)| * |A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ|))
    (hs_err : |s_hat - (|A (ρ i) ℓ| + ∑ k : Fin r,
        |A (ρ i) (γ k)| * |A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ|)| ≤
      ((r + 1 : ℕ) : ℝ) * u *
        (|A (ρ i) ℓ| + ∑ k : Fin r, |A (ρ i) (γ k)| * |A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ|))
    (hgt : phiBound (r + 1) u * s_hat < |a_hat|) : luElimExact A ρ hr γ i ℓ ≠ 0 := by
  rw [luElimExact_eq_dot]
  refine dot_ne_zero_of_fl_gt (luElimLeftVec A ρ γ i ℓ) (luElimRightVec A ρ hr ℓ)
    (nu_hat := a_hat) (nu_a := s_hat) hu hru
    (by rwa [← luElimExact_eq_dot, ← luElimAbsSum_eq_dot])
    (by rwa [← luElimAbsSum_eq_dot]) (by convert hgt using 2; push_cast; ring)

end RealFineMethod

/-! ### Complex Inner-Product Bounds `(A.19)`–`(A.20)` -/

section ComplexDotBounds

/-- Length-`2n` real vector `(x_R, x_I)` for the real part of `x^* y`. -/
@[nolint defsWithUnderscore]
def complexDotReLeft {n : ℕ} (x : Fin n → ℂ) : Fin (n + n) → ℝ :=
  Fin.append (fun i ↦ (x i).re) (fun i ↦ (x i).im)
/-- Definitional unfolding of `complexDotReLeft`. -/
theorem complexDotReLeft_def {n : ℕ} (x : Fin n → ℂ) :
    complexDotReLeft x = Fin.append (fun i ↦ (x i).re) (fun i ↦ (x i).im) := by rfl

/-- Length-`2n` real vector `(y_R, y_I)` for the real part of `x^* y`. -/
@[nolint defsWithUnderscore]
def complexDotReRight {n : ℕ} (y : Fin n → ℂ) : Fin (n + n) → ℝ :=
  Fin.append (fun i ↦ (y i).re) (fun i ↦ (y i).im)
/-- Definitional unfolding of `complexDotReRight`. -/
theorem complexDotReRight_def {n : ℕ} (y : Fin n → ℂ) :
    complexDotReRight y = Fin.append (fun i ↦ (y i).re) (fun i ↦ (y i).im) := by rfl

/-- Length-`2n` real vector `(x_R, -x_I)` for the imaginary part of `x^* y`. -/
@[nolint defsWithUnderscore]
def complexDotImLeft {n : ℕ} (x : Fin n → ℂ) : Fin (n + n) → ℝ :=
  Fin.append (fun i ↦ (x i).re) (fun i ↦ -(x i).im)
/-- Definitional unfolding of `complexDotImLeft`. -/
theorem complexDotImLeft_def {n : ℕ} (x : Fin n → ℂ) :
    complexDotImLeft x = Fin.append (fun i ↦ (x i).re) (fun i ↦ -(x i).im) := by rfl

/-- Length-`2n` real vector `(y_I, y_R)` for the imaginary part of `x^* y`. -/
@[nolint defsWithUnderscore]
def complexDotImRight {n : ℕ} (y : Fin n → ℂ) : Fin (n + n) → ℝ :=
  Fin.append (fun i ↦ (y i).im) (fun i ↦ (y i).re)
/-- Definitional unfolding of `complexDotImRight`. -/
theorem complexDotImRight_def {n : ℕ} (y : Fin n → ℂ) :
    complexDotImRight y = Fin.append (fun i ↦ (y i).im) (fun i ↦ (y i).re) := by rfl

/-- Exact real-part identity `Re (∑ i, star (x i) * y i) = (x_R, x_I)^T (y_R, y_I)`. -/
theorem complex_dot_re_eq {n : ℕ} (x y : Fin n → ℂ) : (∑ i : Fin n, star (x i) * y i).re =
    ∑ j : Fin (n + n), complexDotReLeft x j * complexDotReRight y j := by
  rw [Complex.re_sum, Fin.sum_univ_add]
  simp only [complexDotReLeft, complexDotReRight, Fin.append_left, Fin.append_right,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add,
    Finset.sum_add_distrib]

/-- Exact imaginary-part identity `Im (∑ i, star (x i) * y i) = (x_R, -x_I)^T (y_I, y_R)`. -/
theorem complex_dot_im_eq {n : ℕ} (x y : Fin n → ℂ) : (∑ i : Fin n, star (x i) * y i).im =
    ∑ j : Fin (n + n), complexDotImLeft x j * complexDotImRight y j := by
  rw [Complex.im_sum, Fin.sum_univ_add]
  simp only [complexDotImLeft, complexDotImRight, Fin.append_left, Fin.append_right,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul,
    Finset.sum_add_distrib]

/-- Absolute inner product `( |x_R|, |x_I| )^T ( |y_R|, |y_I| )`. -/
theorem complex_dot_re_abs_eq {n : ℕ} (x y : Fin n → ℂ) :
    ∑ j : Fin (n + n), |complexDotReLeft x j| * |complexDotReRight y j| =
      ∑ i : Fin n, (|(x i).re| * |(y i).re| + |(x i).im| * |(y i).im|) := by
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  simp only [complexDotReLeft, complexDotReRight, Fin.append_left, Fin.append_right]

/-- Absolute inner product `( |x_R|, |x_I| )^T ( |y_I|, |y_R| )`. -/
theorem complex_dot_im_abs_eq {n : ℕ} (x y : Fin n → ℂ) :
    ∑ j : Fin (n + n), |complexDotImLeft x j| * |complexDotImRight y j| =
      ∑ i : Fin n, (|(x i).re| * |(y i).im| + |(x i).im| * |(y i).re|) := by
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  simp only [complexDotImLeft, complexDotImRight, Fin.append_left, Fin.append_right, abs_neg]

private lemma isBinaryFloat_complexDotReLeft {n p : ℕ} {x : Fin n → ℂ}
    (hx : ∀ i, IsBinaryFloat p (x i).re ∧ IsBinaryFloat p (x i).im) (j : Fin (n + n)) :
    IsBinaryFloat p (complexDotReLeft x j) :=
  Fin.addCases (fun i ↦ by rw [complexDotReLeft, Fin.append_left]; exact (hx i).1)
    (fun i ↦ by rw [complexDotReLeft, Fin.append_right]; exact (hx i).2) j
private lemma isBinaryFloat_complexDotReRight {n p : ℕ} {y : Fin n → ℂ}
    (hy : ∀ i, IsBinaryFloat p (y i).re ∧ IsBinaryFloat p (y i).im) (j : Fin (n + n)) :
    IsBinaryFloat p (complexDotReRight y j) :=
  Fin.addCases (fun i ↦ by rw [complexDotReRight, Fin.append_left]; exact (hy i).1)
    (fun i ↦ by rw [complexDotReRight, Fin.append_right]; exact (hy i).2) j
private lemma isBinaryFloat_complexDotImLeft {n p : ℕ} {x : Fin n → ℂ}
    (hx : ∀ i, IsBinaryFloat p (x i).re ∧ IsBinaryFloat p (x i).im) (j : Fin (n + n)) :
    IsBinaryFloat p (complexDotImLeft x j) :=
  Fin.addCases (fun i ↦ by rw [complexDotImLeft, Fin.append_left]; exact (hx i).1)
    (fun i ↦ by rw [complexDotImLeft, Fin.append_right]; exact (hx i).2.neg) j
private lemma isBinaryFloat_complexDotImRight {n p : ℕ} {y : Fin n → ℂ}
    (hy : ∀ i, IsBinaryFloat p (y i).re ∧ IsBinaryFloat p (y i).im) (j : Fin (n + n)) :
    IsBinaryFloat p (complexDotImRight y j) :=
  Fin.addCases (fun i ↦ by rw [complexDotImRight, Fin.append_left]; exact (hy i).2)
    (fun i ↦ by rw [complexDotImRight, Fin.append_right]; exact (hy i).1) j

/-- **Complex Jeannerod–Rump bounds `(A.19)`**: for any `1 ≤ p`, complex
vectors `x y : Fin n → ℂ` with precision-`p` binary float components, and valid trees
`t_re, t_im` on `Fin (n + n)`, the real and imaginary evaluation errors are bounded by
`2 * n * unitRoundoff p` times the componentwise absolute inner products. -/
theorem jeannerod_rump_complex_binade_dot_bound {n : ℕ} {p : ℕ} (hp : 1 ≤ p) {x y : Fin n → ℂ}
    (hx : ∀ i, IsBinaryFloat p (x i).re ∧ IsBinaryFloat p (x i).im)
    (hy : ∀ i, IsBinaryFloat p (y i).re ∧ IsBinaryFloat p (y i).im)
    (t_re t_im : BinadeDotTree (n + n)) (ht_re : t_re.Valid) (huniv_re : t_re.indices = Finset.univ)
    (ht_im : t_im.Valid) (huniv_im : t_im.indices = Finset.univ) :
    |evalBinadeDotTree p (complexDotReLeft x) (complexDotReRight y) t_re -
        (∑ i : Fin n, star (x i) * y i).re| ≤ 2 * (n : ℝ) * unitRoundoff p *
      ∑ i : Fin n, (|(x i).re| * |(y i).re| + |(x i).im| * |(y i).im|) ∧
    |evalBinadeDotTree p (complexDotImLeft x) (complexDotImRight y) t_im -
        (∑ i : Fin n, star (x i) * y i).im| ≤ 2 * (n : ℝ) * unitRoundoff p *
      ∑ i : Fin n, (|(x i).re| * |(y i).im| + |(x i).im| * |(y i).re|) := by
  have hcast : ((n + n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  refine ⟨?_, ?_⟩
  · have h := jeannerod_rump_binade_dot_bound hp
      (isBinaryFloat_complexDotReLeft hx) (isBinaryFloat_complexDotReRight hy) t_re ht_re huniv_re
    rwa [← complex_dot_re_eq, complex_dot_re_abs_eq, hcast] at h
  · have h := jeannerod_rump_binade_dot_bound hp
      (isBinaryFloat_complexDotImLeft hx) (isBinaryFloat_complexDotImRight hy) t_im ht_im huniv_im
    rwa [← complex_dot_im_eq, complex_dot_im_abs_eq, hcast] at h

/-- **Complex nonzeroness criterion `(A.20)`**: if `0 ≤ u`, `2 * n * u < 1`,
`nu_hat` approximates `x^* y` componentwise within `2 * n * u` times the real and imaginary
absolute bounds, `nu_R` and `nu_I` approximate those bounds within `2 * n * u`, and either
`phiBound (2 * n) u * nu_R < |nu_hat.re|` or `phiBound (2 * n) u * nu_I < |nu_hat.im|`, then
`∑ i, star (x i) * y i ≠ 0`. -/
theorem complex_dot_ne_zero_of_fl_gt {n : ℕ} (x y : Fin n → ℂ) {u nu_R nu_I : ℝ} {nu_hat : ℂ}
    (hu : 0 ≤ u) (h2nu : 2 * (n : ℝ) * u < 1)
    (h_re : |(nu_hat - ∑ i : Fin n, star (x i) * y i).re| ≤
      2 * (n : ℝ) * u * ∑ i : Fin n, (|(x i).re| * |(y i).re| + |(x i).im| * |(y i).im|))
    (h_im : |(nu_hat - ∑ i : Fin n, star (x i) * y i).im| ≤
      2 * (n : ℝ) * u * ∑ i : Fin n, (|(x i).re| * |(y i).im| + |(x i).im| * |(y i).re|))
    (h_nuR : |nu_R - ∑ i : Fin n, (|(x i).re| * |(y i).re| + |(x i).im| * |(y i).im|)| ≤
      2 * (n : ℝ) * u * ∑ i : Fin n, (|(x i).re| * |(y i).re| + |(x i).im| * |(y i).im|))
    (h_nuI : |nu_I - ∑ i : Fin n, (|(x i).re| * |(y i).im| + |(x i).im| * |(y i).re|)| ≤
      2 * (n : ℝ) * u * ∑ i : Fin n, (|(x i).re| * |(y i).im| + |(x i).im| * |(y i).re|))
    (hgt : phiBound (2 * n) u * nu_R < |nu_hat.re| ∨ phiBound (2 * n) u * nu_I < |nu_hat.im|) :
    ∑ i : Fin n, star (x i) * y i ≠ 0 := by
  have h2n_nn : 0 ≤ 2 * (n : ℝ) * u :=
    mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg n)) hu
  rcases hgt with hgtR | hgtI
  · exact fun h0 ↦ ne_zero_of_phiBound_lt h2n_nn h2nu h_re h_nuR hgtR (by rw [h0, Complex.zero_re])
  · exact fun h0 ↦ ne_zero_of_phiBound_lt h2n_nn h2nu h_im h_nuI hgtI (by rw [h0, Complex.zero_im])

end ComplexDotBounds

/-! ### Complex Fine Method `(A.21)` (Repaired Criterion and Verbatim Counterexample) -/

section ComplexFineMethod

/-- Real-part absolute inner-product bound for the complex elimination step `(A.3)`. -/
@[nolint defsWithUnderscore]
def luElimComplexReAbsSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (ρ : Equiv.Perm (Fin m))
    {r : ℕ} (hr : r ≤ m) (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) : ℝ :=
  |(A (ρ i) ℓ).re| + ∑ k : Fin r,
    (|(A (ρ i) (γ k)).re| * |(A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ).re| +
     |(A (ρ i) (γ k)).im| * |(A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ).im|)

/-- Definitional unfolding of `luElimComplexReAbsSum`. -/
theorem luElimComplexReAbsSum_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr : r ≤ m) (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) :
    luElimComplexReAbsSum A ρ hr γ i ℓ =
      |(A (ρ i) ℓ).re| + ∑ k : Fin r,
        (|(A (ρ i) (γ k)).re| * |(A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ).re| +
         |(A (ρ i) (γ k)).im| * |(A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ).im|) := by rfl

/-- Imaginary-part absolute inner-product bound for the complex elimination step `(A.3)`. -/
@[nolint defsWithUnderscore]
def luElimComplexImAbsSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (ρ : Equiv.Perm (Fin m))
    {r : ℕ} (hr : r ≤ m) (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) : ℝ :=
  |(A (ρ i) ℓ).im| + ∑ k : Fin r,
    (|(A (ρ i) (γ k)).re| * |(A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ).im| +
     |(A (ρ i) (γ k)).im| * |(A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ).re|)

/-- Definitional unfolding of `luElimComplexImAbsSum`. -/
theorem luElimComplexImAbsSum_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr : r ≤ m) (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) :
    luElimComplexImAbsSum A ρ hr γ i ℓ =
      |(A (ρ i) ℓ).im| + ∑ k : Fin r,
        (|(A (ρ i) (γ k)).re| * |(A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ).im| +
         |(A (ρ i) (γ k)).im| * |(A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ).re|) := by rfl

/-- `luElimComplexReAbsSum` is nonnegative. -/
theorem luElimComplexReAbsSum_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr : r ≤ m) (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) :
    0 ≤ luElimComplexReAbsSum A ρ hr γ i ℓ :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- `luElimComplexImAbsSum` is nonnegative. -/
theorem luElimComplexImAbsSum_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr : r ≤ m) (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n) :
    0 ≤ luElimComplexImAbsSum A ρ hr γ i ℓ :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- **Repaired complex fine method `(A.21)`**: indexing by the pivot columns
`γ k` (`A (ρ i) (γ k)`), if `0 ≤ u`, `(2 * r + 1) * u < 1`, `a_hat` and `s_re, s_im` satisfy the
`(2 * r + 1) * u` error bounds, and either `phiBound (2 * r + 1) u * s_re < |a_hat.re|` or
`phiBound (2 * r + 1) u * s_im < |a_hat.im|`, then `luElimExact A ρ hr γ i ℓ ≠ 0`. -/
theorem complex_fine_method_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr : r ≤ m) (γ : Fin r → Fin n) (i : Fin m) (ℓ : Fin n)
    {u s_re s_im : ℝ} {a_hat : ℂ} (hu : 0 ≤ u) (hru : ((2 * r + 1 : ℕ) : ℝ) * u < 1)
    (ha_re : |(a_hat - luElimExact A ρ hr γ i ℓ).re| ≤
      ((2 * r + 1 : ℕ) : ℝ) * u * luElimComplexReAbsSum A ρ hr γ i ℓ)
    (ha_im : |(a_hat - luElimExact A ρ hr γ i ℓ).im| ≤
      ((2 * r + 1 : ℕ) : ℝ) * u * luElimComplexImAbsSum A ρ hr γ i ℓ)
    (hs_re : |s_re - luElimComplexReAbsSum A ρ hr γ i ℓ| ≤
      ((2 * r + 1 : ℕ) : ℝ) * u * luElimComplexReAbsSum A ρ hr γ i ℓ)
    (hs_im : |s_im - luElimComplexImAbsSum A ρ hr γ i ℓ| ≤
      ((2 * r + 1 : ℕ) : ℝ) * u * luElimComplexImAbsSum A ρ hr γ i ℓ)
    (hgt : phiBound (2 * r + 1) u * s_re < |a_hat.re| ∨
      phiBound (2 * r + 1) u * s_im < |a_hat.im|) : luElimExact A ρ hr γ i ℓ ≠ 0 := by
  have h2ru_nn : 0 ≤ ((2 * r + 1 : ℕ) : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
  have hcast : ((2 * r + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + 1 := by push_cast; ring
  rcases hgt with hgtR | hgtI
  · exact fun h0 ↦ ne_zero_of_phiBound_lt h2ru_nn hru ha_re hs_re (by rwa [hcast])
      (by rw [h0, Complex.zero_re])
  · exact fun h0 ↦ ne_zero_of_phiBound_lt h2ru_nn hru ha_im hs_im (by rwa [hcast])
      (by rw [h0, Complex.zero_im])

/-- Verbatim (unpermuted column index `k`) real-part bound expression written in `(A.21)`
(`compact.tex`, line 554). -/
@[nolint defsWithUnderscore]
noncomputable def verbatimComplexFineReRhs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n) (i : Fin m) (ℓ : Fin n)
    (u : ℝ) : ℝ := phiBound (2 * r + 1) u * (|(A (ρ i) ℓ).re| + ∑ k : Fin r,
  (|(A (ρ i) ⟨k.1, lt_of_lt_of_le k.2 hr_n⟩).re| * |(A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr_m⟩) ℓ).re| +
   |(A (ρ i) ⟨k.1, lt_of_lt_of_le k.2 hr_n⟩).im| * |(A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr_m⟩) ℓ).im|))

/-- Definitional unfolding of `verbatimComplexFineReRhs`. -/
theorem verbatimComplexFineReRhs_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n) (i : Fin m) (ℓ : Fin n)
    (u : ℝ) :
    verbatimComplexFineReRhs A ρ hr_m hr_n i ℓ u =
      phiBound (2 * r + 1) u * (|(A (ρ i) ℓ).re| + ∑ k : Fin r,
        (|(A (ρ i) ⟨k.1, lt_of_lt_of_le k.2 hr_n⟩).re| *
           |(A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr_m⟩) ℓ).re| +
         |(A (ρ i) ⟨k.1, lt_of_lt_of_le k.2 hr_n⟩).im| *
           |(A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr_m⟩) ℓ).im|)) := by rfl

/-- **Counterexample to verbatim `(A.21)` (`compact.tex`, line 554)**: running Algorithm A.1
(`luRunSteps (supRowNorm 3 ℂ)`) on $A_0 = \begin{pmatrix} 0 & 1 & 1 \\ 0 & 1 & 1 \end{pmatrix}$
to outer column $\ell = 2$ reaches a state `st` with `rankCount = 1`, `γ 0 = 1 < ℓ`, and inner row
$i = 1 \ge 1$ (`0 < supRowNorm 3 ℂ (A₀ (ρ i))`), where for $u = 1/12$ and $\hat{a} = 1/2$,
the verbatim `(A.21)` test accepts (`phiBound 3 u * 1 = 1/3 < 1/2 = |a_hat.re|`) even though
`luElimExact A ρ hr_m γ 1 2 = 0`. -/
theorem exists_verbatim_complex_fine_counterexample :
    ∃ (A₀ A : Matrix (Fin 2) (Fin 3) ℂ) (ρ : Equiv.Perm (Fin 2)) (hr_m : 1 ≤ 2) (hr_n : 1 ≤ 3)
      (γ : Fin 1 → Fin 3) (i : Fin 2) (ℓ : Fin 3) (u : ℝ) (a_hat : ℂ),
      let st := luRunSteps (supRowNorm 3 ℂ) A₀ ℓ.1
      st.rankCount = 1 ∧ A = st.mat ∧ ρ = st.rho ∧ (γ 0).1 = st.gamma 0 ∧
      StrictMono γ ∧ (∀ k : Fin 1, γ k < ℓ) ∧ 1 ≤ i.1 ∧
      0 < supRowNorm 3 ℂ (A₀ (ρ i)) ∧
      0 < u ∧ ((2 * 1 + 1 : ℕ) : ℝ) * u < 1 ∧
      |(a_hat - luElimExact A ρ hr_m γ i ℓ).re| ≤
        ((2 * 1 + 1 : ℕ) : ℝ) * u * luElimComplexReAbsSum A ρ hr_m γ i ℓ ∧
      |(a_hat - luElimExact A ρ hr_m γ i ℓ).im| ≤
        ((2 * 1 + 1 : ℕ) : ℝ) * u * luElimComplexImAbsSum A ρ hr_m γ i ℓ ∧
      verbatimComplexFineReRhs A ρ hr_m hr_n i ℓ u < |a_hat.re| ∧
      luElimExact A ρ hr_m γ i ℓ = 0 := by
  let A₀ : Matrix (Fin 2) (Fin 3) ℂ := Matrix.of fun _ q ↦ if q.1 = 0 then 0 else 1
  let ℓ : Fin 3 := 2
  let st₀ := luRunSteps (supRowNorm 3 ℂ) A₀ 0
  let st₁ := luRunSteps (supRowNorm 3 ℂ) A₀ 1
  let st₂ := luRunSteps (supRowNorm 3 ℂ) A₀ 2
  have hst₀_rc : st₀.rankCount = 0 := by simp [st₀, luRunSteps_zero, luInitState_rankCount]
  have hst₁_step : st₁ = luStep (supRowNorm 3 ℂ) A₀ st₀ 0 :=
    luRunSteps_succ_of_lt (supRowNorm 3 ℂ) A₀ (by decide : 0 < 3)
  have hst₂_step : st₂ = luStep (supRowNorm 3 ℂ) A₀ st₁ 1 :=
    luRunSteps_succ_of_lt (supRowNorm 3 ℂ) A₀ (by decide : 1 < 3)
  have hst₁_props := (luStep_of_rankCount_zero (supRowNorm 3 ℂ) A₀ st₀ hst₀_rc 0).1 fun p _ ↦ by
    simp [st₀, luRunSteps_zero, luInitState_mat, A₀]
  rw [← hst₁_step] at hst₁_props
  obtain ⟨hst₁_mat, _, _, hst₁_rc⟩ := hst₁_props
  have hnorm0 : 0 < supRowNorm 3 ℂ (A₀ (st₁.rho 0)) :=
    (rowNorm_pos_iff (supRowNorm 3 ℂ) _).mpr fun h ↦ by simpa [A₀] using congrFun h 1
  have hnz0 : st₁.mat (st₁.rho 0) 1 ≠ 0 := by
    simp [hst₁_mat, st₀, luRunSteps_zero, luInitState_mat, A₀]
  have hst₂_props := (luStep_of_rankCount_zero (supRowNorm 3 ℂ) A₀ st₁ hst₁_rc 1).2
    ⟨0, hnorm0, hnz0⟩
  rw [← hst₂_step] at hst₂_props
  obtain ⟨hst₂_rc, hst₂_γ, hst₂_row1, hst₂_row0⟩ := hst₂_props
  have hmat_row1 : ∀ j : Fin 3, st₂.mat (st₂.rho 1) j = if j.1 = 0 then 0 else 1 := by
    intro j; rw [hst₂_row1 1 (by decide) j, hst₁_mat]
    simp [st₀, luRunSteps_zero, luInitState_mat, A₀]
  have hmat_row0 : st₂.mat (st₂.rho 0) 2 = 1 := by
    change st₂.mat (st₂.rho ⟨0, by decide⟩) 2 = 1
    rw [hst₂_row0 (by decide) 2 (by decide), hst₁_mat]
    simp [st₀, luRunSteps_zero, luInitState_mat, A₀]
  let γ : Fin 1 → Fin 3 := fun _ ↦ 1
  have hex : luElimExact st₂.mat st₂.rho (by omega : 1 ≤ 2) γ 1 ℓ = 0 := by
    rw [luElimExact_apply, Fin.sum_univ_one]
    simp [hmat_row1, hmat_row0, γ, ℓ]
  have hsum_re : luElimComplexReAbsSum st₂.mat st₂.rho (by omega : 1 ≤ 2) γ 1 ℓ = 2 := by
    rw [luElimComplexReAbsSum_def, Fin.sum_univ_one]
    simp [hmat_row1, hmat_row0, γ, ℓ]
    norm_num
  have hsum_im : luElimComplexImAbsSum st₂.mat st₂.rho (by omega : 1 ≤ 2) γ 1 ℓ = 0 := by
    rw [luElimComplexImAbsSum_def, Fin.sum_univ_one]
    simp [hmat_row1, hmat_row0, γ, ℓ]
  have hrhs : verbatimComplexFineReRhs st₂.mat st₂.rho (by omega : 1 ≤ 2)
      (by omega : 1 ≤ 3) 1 ℓ (1 / 12) = 1 / 3 := by
    rw [verbatimComplexFineReRhs_def, Fin.sum_univ_one]
    simp [hmat_row1, hmat_row0, ℓ]
    norm_num
  refine ⟨A₀, st₂.mat, st₂.rho, by omega, by omega, γ, 1, ℓ, 1 / 12, (1 / 2 : ℝ),
    hst₂_rc, rfl, rfl, ?_, fun a b hab ↦ absurd hab (by omega), fun k ↦ by decide, by omega,
    (rowNorm_pos_iff (supRowNorm 3 ℂ) _).mpr fun h ↦ by simpa [A₀] using congrFun h 1,
    by norm_num, by norm_num, ?_, ?_, ?_, hex⟩
  · exact (hst₂_γ (by decide : 0 < 3)).symm
  · rw [hex, hsum_re]; norm_num
  · rw [hex, hsum_im]; simp
  · rw [hrhs]; norm_num

end ComplexFineMethod

/-! ### Real and Complex Coarse Methods `(A.22)`–`(A.23)` -/

section CoarseMethods

private lemma sSup_range_nonneg {α : Type*} [Finite α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ sSup (Set.range f) := by
  by_cases hne : Nonempty α
  · obtain ⟨a⟩ := hne; exact le_trans (hf a) (le_csSup (Set.finite_range _).bddAbove ⟨a, rfl⟩)
  · rw [not_nonempty_iff] at hne; rw [Set.range_eq_empty, Real.sSup_empty]

private lemma sum_prod_le_mul {r : ℕ} (f g : Fin r → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ a) (hg : ∀ k, 0 ≤ g k ∧ g k ≤ b) :
    ∑ k : Fin r, f k * g k ≤ (r : ℝ) * (a * b) := by
  calc ∑ k : Fin r, f k * g k ≤ ∑ _ : Fin r, (a * b) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul (hf k).2 (hg k).2 (hg k).1 ha
    _ = (r : ℝ) * (a * b) := by simp

/-- Dimension bound $\kappa = \min\{m, n\}$ from Appendix A (`compact.tex`, line 561). -/
@[expose, nolint defsWithUnderscore] def luKappa (m n : ℕ) : ℕ := min m n
/-- Definitional unfolding of `luKappa`. -/
theorem luKappa_def (m n : ℕ) : luKappa m n = min m n := rfl
/-- `luKappa m n ≤ m`. -/
theorem luKappa_le_left (m n : ℕ) : luKappa m n ≤ m := Nat.min_le_left m n
/-- `luKappa m n ≤ n`. -/
theorem luKappa_le_right (m n : ℕ) : luKappa m n ≤ n := Nat.min_le_right m n

/-- Maximum entry magnitude $\mu = \max_{i,j} |A_{ij}|$. -/
@[expose, nolint defsWithUnderscore] noncomputable def maxAbsEntry {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) : ℝ := sSup (Set.range fun p : Fin m × Fin n ↦ ‖A p.1 p.2‖)
/-- Definitional unfolding of `maxAbsEntry`. -/
theorem maxAbsEntry_def {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin m) (Fin n) 𝕜) :
    maxAbsEntry A = sSup (Set.range fun p : Fin m × Fin n ↦ ‖A p.1 p.2‖) := rfl
/-- Every entry norm is bounded by `maxAbsEntry A`. -/
theorem norm_apply_le_maxAbsEntry {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) (j : Fin n) : ‖A i j‖ ≤ maxAbsEntry A :=
  le_csSup (Set.finite_range _).bddAbove ⟨(i, j), rfl⟩
/-- `maxAbsEntry A` is nonnegative. -/
theorem maxAbsEntry_nonneg {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin m) (Fin n) 𝕜) :
    0 ≤ maxAbsEntry A := sSup_range_nonneg _ fun _ ↦ norm_nonneg _

/-- Maximum real-part magnitude $\mu_R = \max_{i,j} |\Re A_{ij}|$ for a complex matrix `A`. -/
@[expose, nolint defsWithUnderscore] noncomputable def maxReEntry {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  sSup (Set.range fun p : Fin m × Fin n ↦ |(A p.1 p.2).re|)
/-- Definitional unfolding of `maxReEntry`. -/
theorem maxReEntry_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    maxReEntry A = sSup (Set.range fun p : Fin m × Fin n ↦ |(A p.1 p.2).re|) := rfl
/-- Every entry real-part magnitude is bounded by `maxReEntry A`. -/
theorem abs_re_apply_le_maxReEntry {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) : |(A i j).re| ≤ maxReEntry A :=
  le_csSup (Set.finite_range _).bddAbove ⟨(i, j), rfl⟩
/-- `maxReEntry A` is nonnegative. -/
theorem maxReEntry_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : 0 ≤ maxReEntry A :=
  sSup_range_nonneg _ fun _ ↦ abs_nonneg _

/-- Maximum imaginary-part magnitude $\mu_I = \max_{i,j} |\Im A_{ij}|$ for a complex matrix `A`. -/
@[expose, nolint defsWithUnderscore] noncomputable def maxImEntry {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  sSup (Set.range fun p : Fin m × Fin n ↦ |(A p.1 p.2).im|)
/-- Definitional unfolding of `maxImEntry`. -/
theorem maxImEntry_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    maxImEntry A = sSup (Set.range fun p : Fin m × Fin n ↦ |(A p.1 p.2).im|) := rfl
/-- Every entry imaginary-part magnitude is bounded by `maxImEntry A`. -/
theorem abs_im_apply_le_maxImEntry {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) : |(A i j).im| ≤ maxImEntry A :=
  le_csSup (Set.finite_range _).bddAbove ⟨(i, j), rfl⟩
/-- `maxImEntry A` is nonnegative. -/
theorem maxImEntry_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : 0 ≤ maxImEntry A :=
  sSup_range_nonneg _ fun _ ↦ abs_nonneg _

/-- **Real coarse method `(A.22)` implies the real fine method `(A.18)`**. -/
theorem real_coarse_method_implies_fine {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr_kap : r ≤ luKappa m n) (γ : Fin r → Fin n)
    (i : Fin m) (ℓ : Fin n) {u μ : ℝ} (hu : 0 ≤ u) (hkap_u : ((luKappa m n + 1 : ℕ) : ℝ) * u < 1)
    (hμ_nn : 0 ≤ μ) (hμ : ∀ p q, |A p q| ≤ μ) :
    let hr : r ≤ m := le_trans hr_kap (luKappa_le_left m n)
    phiBound (r + 1) u *
      (|A (ρ i) ℓ| + ∑ k : Fin r, |A (ρ i) (γ k)| * |A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ|) ≤
      phiBound (luKappa m n + 1) u * (μ + (luKappa m n : ℝ) * μ ^ 2) := by
  intro hr
  have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ ((luKappa m n + 1 : ℕ) : ℝ) :=
    by exact_mod_cast Nat.succ_le_succ hr_kap
  have hphi_le := phiBound_mono_left (Nat.cast_nonneg _) hr1_le hu hkap_u
  have hphi_nn := phiBound_nonneg (Nat.cast_nonneg _) hu
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr1_le hu) hkap_u)
  have hr_le : (r : ℝ) ≤ (luKappa m n : ℝ) := by exact_mod_cast hr_kap
  have h1 := sum_prod_le_mul (fun k ↦ |A (ρ i) (γ k)|)
    (fun k ↦ |A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ|) hμ_nn
    (fun k ↦ ⟨abs_nonneg _, hμ _ _⟩) (fun k ↦ ⟨abs_nonneg _, hμ _ _⟩)
  have hsum_le : |A (ρ i) ℓ| + ∑ k : Fin r,
      |A (ρ i) (γ k)| * |A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ| ≤ μ + (luKappa m n : ℝ) * μ ^ 2 := by
    nlinarith [hμ (ρ i) ℓ, sq_nonneg μ]
  push_cast at hphi_le hphi_nn
  exact mul_le_mul hphi_le hsum_le (by positivity) (le_trans hphi_nn hphi_le)

/-- **Real coarse method `(A.22)` nonzeroness corollary**. -/
theorem real_coarse_method_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr_kap : r ≤ luKappa m n) (γ : Fin r → Fin n)
    (i : Fin m) (ℓ : Fin n) {u μ a_hat : ℝ} (hu : 0 ≤ u)
    (hkap_u : ((luKappa m n + 1 : ℕ) : ℝ) * u < 1) (hμ_nn : 0 ≤ μ) (hμ : ∀ p q, |A p q| ≤ μ)
    (ha_err : let hr : r ≤ m := le_trans hr_kap (luKappa_le_left m n)
      |a_hat - luElimExact A ρ hr γ i ℓ| ≤ ((r + 1 : ℕ) : ℝ) * u *
        (|A (ρ i) ℓ| + ∑ k : Fin r, |A (ρ i) (γ k)| * |A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ|))
    (hgt : phiBound (luKappa m n + 1) u * (μ + (luKappa m n : ℝ) * μ ^ 2) < |a_hat|) :
    let hr : r ≤ m := le_trans hr_kap (luKappa_le_left m n)
    luElimExact A ρ hr γ i ℓ ≠ 0 := by
  intro hr
  refine real_fine_method_full_ne_zero A ρ hr γ i ℓ hu
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hr_kap) hu)
      hkap_u) ha_err (by rw [sub_self, abs_zero]; positivity)
    (lt_of_le_of_lt (real_coarse_method_implies_fine A ρ hr_kap γ i ℓ hu hkap_u hμ_nn hμ) hgt)

/-- **Complex coarse method `(A.23)` implies the repaired complex fine method
`(A.21)`**. -/
theorem complex_coarse_method_implies_fine {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr_kap : r ≤ luKappa m n) (γ : Fin r → Fin n)
    (i : Fin m) (ℓ : Fin n) {u μ_R μ_I : ℝ} (hu : 0 ≤ u)
    (hkap_u : ((2 * luKappa m n + 1 : ℕ) : ℝ) * u < 1) (hμR_nn : 0 ≤ μ_R) (hμI_nn : 0 ≤ μ_I)
    (hμR : ∀ p q, |(A p q).re| ≤ μ_R) (hμI : ∀ p q, |(A p q).im| ≤ μ_I) :
    let hr : r ≤ m := le_trans hr_kap (luKappa_le_left m n)
    phiBound (2 * r + 1) u * luElimComplexReAbsSum A ρ hr γ i ℓ ≤
      phiBound (2 * luKappa m n + 1) u *
        (μ_R + (luKappa m n : ℝ) * μ_R ^ 2 + (luKappa m n : ℝ) * μ_I ^ 2) ∧
    phiBound (2 * r + 1) u * luElimComplexImAbsSum A ρ hr γ i ℓ ≤
      phiBound (2 * luKappa m n + 1) u * (μ_I + 2 * (luKappa m n : ℝ) * μ_I * μ_R) := by
  intro hr
  have hr1_le : ((2 * r + 1 : ℕ) : ℝ) ≤ ((2 * luKappa m n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.mul_le_mul_left 2 hr_kap)
  have hphi_le := phiBound_mono_left (Nat.cast_nonneg _) hr1_le hu hkap_u
  have hphi_nn := phiBound_nonneg (Nat.cast_nonneg _) hu
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr1_le hu) hkap_u)
  have hr_le : (r : ℝ) ≤ (luKappa m n : ℝ) := by exact_mod_cast hr_kap
  have hRR := sum_prod_le_mul (fun k ↦ |(A (ρ i) (γ k)).re|)
    (fun k ↦ |(A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ).re|) hμR_nn
    (fun k ↦ ⟨abs_nonneg _, hμR _ _⟩) (fun k ↦ ⟨abs_nonneg _, hμR _ _⟩)
  have hII := sum_prod_le_mul (fun k ↦ |(A (ρ i) (γ k)).im|)
    (fun k ↦ |(A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ).im|) hμI_nn
    (fun k ↦ ⟨abs_nonneg _, hμI _ _⟩) (fun k ↦ ⟨abs_nonneg _, hμI _ _⟩)
  have hRI := sum_prod_le_mul (fun k ↦ |(A (ρ i) (γ k)).re|)
    (fun k ↦ |(A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ).im|) hμR_nn
    (fun k ↦ ⟨abs_nonneg _, hμR _ _⟩) (fun k ↦ ⟨abs_nonneg _, hμI _ _⟩)
  have hIR := sum_prod_le_mul (fun k ↦ |(A (ρ i) (γ k)).im|)
    (fun k ↦ |(A (ρ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) ℓ).re|) hμI_nn
    (fun k ↦ ⟨abs_nonneg _, hμI _ _⟩) (fun k ↦ ⟨abs_nonneg _, hμR _ _⟩)
  push_cast at hphi_le hphi_nn
  refine ⟨mul_le_mul hphi_le ?_ (luElimComplexReAbsSum_nonneg ..) (le_trans hphi_nn hphi_le),
    mul_le_mul hphi_le ?_ (luElimComplexImAbsSum_nonneg ..) (le_trans hphi_nn hphi_le)⟩
  · rw [luElimComplexReAbsSum, Finset.sum_add_distrib]
    nlinarith [hμR (ρ i) ℓ, sq_nonneg μ_R, sq_nonneg μ_I]
  · rw [luElimComplexImAbsSum, Finset.sum_add_distrib]
    nlinarith [hμI (ρ i) ℓ, mul_nonneg hμI_nn hμR_nn]

/-- **Complex coarse method `(A.23)` nonzeroness corollary**. -/
theorem complex_coarse_method_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (ρ : Equiv.Perm (Fin m)) {r : ℕ} (hr_kap : r ≤ luKappa m n) (γ : Fin r → Fin n)
    (i : Fin m) (ℓ : Fin n) {u μ_R μ_I : ℝ} {a_hat : ℂ} (hu : 0 ≤ u)
    (hkap_u : ((2 * luKappa m n + 1 : ℕ) : ℝ) * u < 1) (hμR_nn : 0 ≤ μ_R) (hμI_nn : 0 ≤ μ_I)
    (hμR : ∀ p q, |(A p q).re| ≤ μ_R) (hμI : ∀ p q, |(A p q).im| ≤ μ_I)
    (ha_re : let hr : r ≤ m := le_trans hr_kap (luKappa_le_left m n)
      |(a_hat - luElimExact A ρ hr γ i ℓ).re| ≤
        ((2 * r + 1 : ℕ) : ℝ) * u * luElimComplexReAbsSum A ρ hr γ i ℓ)
    (ha_im : let hr : r ≤ m := le_trans hr_kap (luKappa_le_left m n)
      |(a_hat - luElimExact A ρ hr γ i ℓ).im| ≤
        ((2 * r + 1 : ℕ) : ℝ) * u * luElimComplexImAbsSum A ρ hr γ i ℓ)
    (hgt : phiBound (2 * luKappa m n + 1) u *
        (μ_R + (luKappa m n : ℝ) * μ_R ^ 2 + (luKappa m n : ℝ) * μ_I ^ 2) < |a_hat.re| ∨
      phiBound (2 * luKappa m n + 1) u * (μ_I + 2 * (luKappa m n : ℝ) * μ_I * μ_R) < |a_hat.im|) :
    let hr : r ≤ m := le_trans hr_kap (luKappa_le_left m n)
    luElimExact A ρ hr γ i ℓ ≠ 0 := by
  intro hr
  have hru : ((2 * r + 1 : ℕ) : ℝ) * u < 1 := by
    have : ((2 * r + 1 : ℕ) : ℝ) ≤ ((2 * luKappa m n + 1 : ℕ) : ℝ) :=
      by exact_mod_cast Nat.succ_le_succ (Nat.mul_le_mul_left 2 hr_kap)
    nlinarith
  obtain ⟨hdomR, hdomI⟩ :=
    complex_coarse_method_implies_fine A ρ hr_kap γ i ℓ hu hkap_u hμR_nn hμI_nn hμR hμI
  refine complex_fine_method_ne_zero A ρ hr γ i ℓ hu hru ha_re ha_im
    (by rw [sub_self, abs_zero]; exact mul_nonneg (by positivity) (luElimComplexReAbsSum_nonneg ..))
    (by rw [sub_self, abs_zero]; exact mul_nonneg (by positivity) (luElimComplexImAbsSum_nonneg ..))
    (hgt.imp (lt_of_le_of_lt hdomR) (lt_of_le_of_lt hdomI))

end CoarseMethods

end Papers.arxiv_2511_12855
