module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Ohad Elishco, Ryan
   Gabrys, Anina Gruica, Itzhak Tamo, Eitan Yaakobi, "Making It to First: The Random Access
   Problem in DNA Storage", arXiv:2501.12274, https://arxiv.org/abs/2501.12274, DOI:
   https://doi.org/10.1109/tit.2026.3699871. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2501_12274.Defs
public import Papers.arxiv_2501_12274.GeneralTreeBound
public import Papers.arxiv_2501_12274.GkConstruction
public import Papers.arxiv_2501_12274.ThreeStrands
public import Papers.arxiv_2501_12274.TwoStrands

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Papers.arxiv_2501_12274.GeneralStrands
import Papers.arxiv_2501_12274.TwoStrandsOpt

/-!
# Concrete Disproofs and Repairs for Literal Statement Discrepancies

Formalizes concrete, non-vacuous disproofs (with companion repaired identities and witnesses) for
five literal discrepancies in `main.tex` (`arXiv:2501.12274v2`):

1. **Literal Lemma 4** (`main.tex:673`): at `k = 2, x = 2`, `⌈log₂(x * C(k, 2) - 1)⌉ = 0`, giving
   `q = 2^(0 * 2) = 1` (no field `F_q`), and at `k = 2, x = 1`, `x * C(k, 2) - 1 = 0` (`log₂(0)`
   is undefined as a real logarithm); `max 1 ⌈log₂(...)⌉` gives `t = 1`, and for all
   `3 ≤ x * C(k, 2)` the literal `t = ⌈log₂(x * C(k, 2) - 1)⌉ = Nat.clog 2 (x * C(k, 2) - 1)`
   already satisfies `1 ≤ t`.
2. **Literal Corollary 2** (`main.tex:784`): without `lim_{x → ∞}`,
   `T_max(G_3(x, 0.834 x)) ≤ 2.645` fails at `x = 500, y = 417` (`T_max > 2.645`).
3. **Literal Lemma 3 proof display** (`main.tex:375`): the stated equality omits the positive
   denominator `(x - a_i)(x - a_j)(2x - a_i - a_j)`, refuted algebraically and over `ZMod 3`.
4. **Literal Theorem 3 `k = 4, α = 0.95` evaluation** (`main.tex:1071`): substituting
   `k = 4, α = 0.95` into Theorem 3 yields `≈ 0.86375429 * 4 > 0.86375 * 4` (`0.863755 * 4` is a
   valid upper bound).
5. **Literal Appendix A limit display** (`main.tex:1708`): `1 + α^2` replaces `(1 + α)^2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Lemma 4 disproofs, bridge & witness: `disproof_literal_lemma4_ceil_eq_zero`,
  `disproof_literal_lemma4_no_field`, `disproof_literal_lemma4_k2_x1`,
  `natClog_two_eq_ceil_logb`, `exists_gkMatrix_isRecoveryComplete_ceil_logb`,
  `exists_recoveryComplete_g2Rep_2_1`
* Corollary 2 counterexample: `disproof_literal_corollary2_toReal`,
  `disproof_literal_corollary2`, `exists_recoveryComplete_g3Rep_500_417`
* Lemma 3 display disproof & `ZMod 3` counterexample: `lemma3_diff_identity_repaired`,
  `disproof_literal_lemma3_proof_algebra`, `disproof_literal_lemma3_proof_algebra_nat`,
  `lemma3CounterexampleG`, `lemma3CounterexampleG'`, `disproof_literal_lemma3_proof_matrix`
* Theorem 3 `k = 4, α = 0.95` evaluation check: `disproof_literal_theorem3_k4_alpha095`
* Appendix A typo disproof: `disproof_literal_appendixA_limit_typo`,
  `disproof_literal_appendixA_vs_blllrs`
-/

public section

namespace Papers.arxiv_2501_12274

open scoped ENNReal

/-! ### Unguarded exponent evaluation (`k = 2`, `x ≤ 2`), `ceil(log₂)` bridge, and witness -/

/-- At `k = 2` and `x = 2`, the unguarded ceiling expression `⌈log₂(2 * C(2, 2) - 1)⌉` evaluates
to `0`. -/
theorem disproof_literal_lemma4_ceil_eq_zero :
    Nat.ceil (Real.logb 2 (((2 * Nat.choose 2 2 : ℕ) : ℝ) - 1)) = 0 := by
  rw [show Nat.choose 2 2 = 1 by decide]
  norm_num [Real.logb_one]

/-- When `k = 2` and `x = 2`, setting `t = ⌈log₂(2 * C(2, 2) - 1)⌉` produces `2 ^ (t * 2) = 1`,
which is not a prime power and cannot be the cardinality of any finite field. -/
theorem disproof_literal_lemma4_no_field :
    let t := Nat.ceil (Real.logb 2 (((2 * Nat.choose 2 2 : ℕ) : ℝ) - 1))
    ¬ IsPrimePow (2 ^ (t * 2)) ∧
      ∀ (F : Type*) [Field F] [Fintype F], Fintype.card F = 2 ^ (t * 2) → False := by
  intro t
  have ht : t = 0 := disproof_literal_lemma4_ceil_eq_zero
  rw [show 2 ^ (t * 2) = 1 by rw [ht]; norm_num]
  exact ⟨not_isPrimePow_one, fun F _ _ hcard ↦ by
    have := Fintype.one_lt_card (α := F); omega⟩

/-- At `k = 2` and `x = 1`, `x * C(k, 2) - 1 = 0` (the argument of `log₂` vanishes), so
Mathlib's totalized `⌈log₂(0)⌉` evaluates to `0`, again yielding `2 ^ (t * 2) = 1` (neither a
prime power nor a field cardinality). -/
theorem disproof_literal_lemma4_k2_x1 :
    let arg : ℝ := ((1 * Nat.choose 2 2 : ℕ) : ℝ) - 1
    let t := Nat.ceil (Real.logb 2 arg)
    arg = 0 ∧ t = 0 ∧ ¬ IsPrimePow (2 ^ (t * 2)) ∧
      ∀ (F : Type*) [Field F] [Fintype F], Fintype.card F = 2 ^ (t * 2) → False := by
  intro arg t
  have harg : arg = 0 := by dsimp only [arg]; norm_num [Nat.choose_self]
  have ht : t = 0 := by dsimp only [t]; rw [harg, Real.logb_zero, Nat.ceil_zero]
  refine ⟨harg, ht, ?_⟩
  rw [show 2 ^ (t * 2) = 1 by rw [ht]; norm_num]
  exact ⟨not_isPrimePow_one, fun F _ _ hcard ↦ by
    have := Fintype.one_lt_card (α := F); omega⟩

/-- For every `1 ≤ m`, `Nat.clog 2 m` equals the real ceiling `⌈log₂ m⌉`. -/
theorem natClog_two_eq_ceil_logb {m : ℕ} (hm : 1 ≤ m) :
    Nat.clog 2 m = Nat.ceil (Real.logb 2 (m : ℝ)) := by
  symm
  rcases Nat.eq_zero_or_pos (Nat.clog 2 m) with h0 | hpos
  · have hm1 : m = 1 := by
      have : m ≤ 2 ^ 0 := h0 ▸ Nat.le_pow_clog (by norm_num) m
      omega
    subst hm1
    rw [h0]
    norm_num [Real.logb_one]
  · rw [Nat.ceil_eq_iff hpos.ne']
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hle : (m : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 m := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) m
    have hupper : Real.logb 2 (m : ℝ) ≤ Nat.clog 2 m :=
      (Real.logb_le_iff_le_rpow (by norm_num) hm_pos).mpr (by simpa using hle)
    have hlt_nat : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (Nat.sub_lt hpos zero_lt_one)
    have hlt : (2 : ℝ) ^ (Nat.clog 2 m - 1 : ℕ) < (m : ℝ) := by exact_mod_cast hlt_nat
    have hlower : ((Nat.clog 2 m - 1 : ℕ) : ℝ) < Real.logb 2 (m : ℝ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) hm_pos, Real.rpow_natCast]
      exact hlt
    exact ⟨hlower, hupper⟩

/-- Unmodified literal-exponent Lemma 4 (`main.tex:673`) using `t = ⌈log₂(x * C(k, 2) - 1)⌉` for
all `2 ≤ k` and `3 ≤ x * C(k, 2)` (covering every parameter pair outside `k = 2, x ≤ 2` and
`x = 0`). -/
theorem exists_gkMatrix_isRecoveryComplete_ceil_logb {k x : ℕ}
    (hk : 2 ≤ k) (hx : 3 ≤ x * k.choose 2) :
    let t := Nat.ceil (Real.logb 2 (((x * k.choose 2 : ℕ) : ℝ) - 1))
    1 ≤ t ∧ ∃ (β : (GaloisField 2 (t * k))ˣ) (exps : PairIdx k × Fin x → ℕ),
      IsRecoveryComplete (gkMatrix (β : GaloisField 2 (t * k)) exps) := by
  intro t
  have hcast : (((x * k.choose 2 : ℕ) : ℝ) - 1) = ((x * k.choose 2 - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have ht_eq : t = Nat.clog 2 (x * k.choose 2 - 1) := by
    dsimp only [t]; rw [hcast, ← natClog_two_eq_ceil_logb (by omega)]
  rw [ht_eq]
  exact exists_gkMatrix_isRecoveryComplete_literal hk hx

/-- Non-vacuity witness for the guarded exponent `t = max 1 (Nat.clog 2 (x * k.choose 2 - 1))`
at `k = 2`, `x = 2`, and `y = 1`: we obtain `t = 1`, `IsPrimePow (2 ^ (t * 2))`, and a
recovery-complete `2 × 4` generator matrix over `GaloisField 2 (t * 2)`. -/
theorem exists_recoveryComplete_g2Rep_2_1 :
    let t := max 1 (Nat.clog 2 (2 * Nat.choose 2 2 - 1))
    t = 1 ∧ IsPrimePow (2 ^ (t * 2)) ∧
      ∃ (β : (GaloisField 2 (t * 2))ˣ) (exps : PairIdx 2 × Fin 2 → ℕ),
        IsRecoveryComplete (gkRepMatrix (β : GaloisField 2 (t * 2)) exps 1) := by
  intro t
  have ht : t = 1 := by
    dsimp only [t]
    rw [show 2 * Nat.choose 2 2 - 1 = 1 by decide, Nat.clog_one_right, max_eq_left (by omega)]
  refine ⟨ht, ?_, exists_gkRepMatrix_isRecoveryComplete_clog (k := 2) (x := 2) (y := 1)
    (by omega) (by omega)⟩
  rw [ht]
  exact Nat.prime_two.isPrimePow.pow (by omega)

/-! ### Finite-`x` counterexample (`x = 500`, `y = 417`) to the literal `2.645` inequality -/

/-- Over any field `F`, any recovery-complete `G_3(500, 417)` generator matrix with `β ≠ 0` has
real worst-case expected stopping time strictly greater than `2.645`. -/
theorem disproof_literal_corollary2_toReal {F : Type*} [Field F] {β : F} (hβ : β ≠ 0)
    {exps : PairIdx 3 × Fin 500 → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps 417)) :
    (2.645 : ℝ) < (TmaxMatrix (gkRepMatrix β exps 417)).toReal := by
  rw [toReal_TmaxMatrix_g3Rep hβ hrc (by omega) (by omega)]
  norm_num [Nat.choose_two_right]

/-- Extended nonnegative real form of the strict violation `ENNReal.ofReal 2.645 < TmaxMatrix`
at `x = 500` and `y = 417 = 0.834 * 500`. -/
theorem disproof_literal_corollary2 {F : Type*} [Field F] {β : F} (hβ : β ≠ 0)
    {exps : PairIdx 3 × Fin 500 → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps 417)) :
    ENNReal.ofReal 2.645 < TmaxMatrix (gkRepMatrix β exps 417) := by
  have hlt := disproof_literal_corollary2_toReal hβ hrc
  rw [← ENNReal.ofReal_toReal (TmaxMatrix_ne_top_of_rank_eq hrc.rank_eq)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt

/-- Non-vacuity witness at `x = 500`, `y = 417`: there exists `t ≥ 1` and a recovery-complete
`G_3(500, 417)` matrix over `GaloisField 2 (t * 3)` satisfying `417 = 0.834 * 500` and
`ENNReal.ofReal 2.645 < TmaxMatrix`. -/
theorem exists_recoveryComplete_g3Rep_500_417 :
    ∃ (t : ℕ) (_ : 1 ≤ t) (β : (GaloisField 2 (t * 3))ˣ) (exps : PairIdx 3 × Fin 500 → ℕ),
      IsRecoveryComplete (gkRepMatrix (β : GaloisField 2 (t * 3)) exps 417) ∧
        (417 : ℝ) = 0.834 * 500 ∧
        ENNReal.ofReal 2.645 < TmaxMatrix (gkRepMatrix (β : GaloisField 2 (t * 3)) exps 417) := by
  obtain ⟨β, exps, hrc⟩ := exists_gkRepMatrix_isRecoveryComplete_clog
    (k := 3) (x := 500) (y := 417) (by omega) (by omega)
  exact ⟨_, le_max_left 1 _, β, exps, hrc, by norm_num, disproof_literal_corollary2 β.ne_zero hrc⟩

/-! ### Algebraic and matrix counterexamples for the omitted symmetrizing denominator -/

/-- Repaired algebraic difference identity for equalizing two projective-slope counts `a_i` and
`a_j` out of `x` total columns when all three denominators are nonzero. -/
theorem lemma3_diff_identity_repaired {x a_i a_j : ℝ}
    (hxi : x - a_i ≠ 0) (hxj : x - a_j ≠ 0) (hxij : 2 * x - a_i - a_j ≠ 0) :
    (2 * a_i + 2 * a_j) / (2 * x - a_i - a_j) - a_i / (x - a_i) - a_j / (x - a_j) =
      x * (-a_i ^ 2 - a_j ^ 2 + 2 * a_i * a_j) /
        ((x - a_i) * (x - a_j) * (2 * x - a_i - a_j)) := by
  field_simp [hxi, hxj, hxij]; ring

/-- Algebraic characterization and concrete refutation: the repaired identity holds whenever the
denominators are nonzero, whereas omitting the denominator fails at `x = 3`, `a_i = 0`, `a_j = 1`
(since `-1 / 10 ≠ -3`). -/
theorem disproof_literal_lemma3_proof_algebra :
    (∀ {x a_i a_j : ℝ}, x - a_i ≠ 0 → x - a_j ≠ 0 → 2 * x - a_i - a_j ≠ 0 →
      (2 * a_i + 2 * a_j) / (2 * x - a_i - a_j) - a_i / (x - a_i) - a_j / (x - a_j) =
        x * (-a_i ^ 2 - a_j ^ 2 + 2 * a_i * a_j) /
          ((x - a_i) * (x - a_j) * (2 * x - a_i - a_j))) ∧
      (∀ {x a_i a_j : ℝ}, x = 3 → a_i = 0 → a_j = 1 →
        (2 * a_i + 2 * a_j) / (2 * x - a_i - a_j) - a_i / (x - a_i) - a_j / (x - a_j) ≠
          x * (-a_i ^ 2 - a_j ^ 2 + 2 * a_i * a_j)) :=
  ⟨fun hxi hxj hxij ↦ lemma3_diff_identity_repaired hxi hxj hxij,
    fun hx hi hj ↦ by subst hx hi hj; norm_num⟩

/-- For any natural numbers `a_i < a_j < x`, omitting the positive denominator
`(x - a_i)(x - a_j)(2x - a_i - a_j) ≥ 6` yields a strictly false equality. -/
theorem disproof_literal_lemma3_proof_algebra_nat {x a_i a_j : ℕ}
    (hij : a_i < a_j) (hjx : a_j < x) :
    (2 * (a_i : ℝ) + 2 * a_j) / (2 * x - a_i - a_j) - a_i / (x - a_i) - a_j / (x - a_j) ≠
      x * (-(a_i : ℝ) ^ 2 - a_j ^ 2 + 2 * a_i * a_j) := by
  have hle : (a_i : ℝ) + 2 ≤ x ∧ (a_j : ℝ) + 1 ≤ x ∧ (a_i : ℝ) + a_j + 3 ≤ 2 * x := by
    refine ⟨?_, ?_, ?_⟩ <;> exact_mod_cast (by omega)
  rw [lemma3_diff_identity_repaired (by linarith) (by linarith) (by linarith)]
  have hnum_neg : (x : ℝ) * (-(a_i : ℝ) ^ 2 - a_j ^ 2 + 2 * a_i * a_j) < 0 := by
    have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hsq : -(a_i : ℝ) ^ 2 - a_j ^ 2 + 2 * a_i * a_j = -((a_j : ℝ) - a_i) ^ 2 := by ring
    have hij_r : (a_i : ℝ) < a_j := Nat.cast_lt.mpr hij
    rw [hsq]; nlinarith [sq_pos_of_ne_zero (by linarith : (a_j : ℝ) - a_i ≠ 0)]
  have hden_12 : (2 : ℝ) ≤ ((x : ℝ) - a_i) * ((x : ℝ) - a_j) := by nlinarith
  have hden_gt : (1 : ℝ) < ((x : ℝ) - a_i) * ((x : ℝ) - a_j) * (2 * (x : ℝ) - a_i - a_j) := by
    nlinarith
  intro heq
  nlinarith [(div_eq_iff (by linarith : ((x : ℝ) - a_i) * ((x : ℝ) - a_j) *
    (2 * (x : ℝ) - a_i - a_j) ≠ 0)).mp heq]

/-- Explicit `2 × 3` rank-2 matrix over `ZMod 3` with columns
`(1, 0)^T`, `(0, 1)^T`, `(1, 2)^T`. -/
def lemma3CounterexampleG : Matrix (Fin 2) (Fin 3) (ZMod 3) :=
  Matrix.of fun r j ↦
    if j = 0 then (if r = 0 then 1 else 0)
    else if j = 1 then (if r = 0 then 0 else 1) else (if r = 0 then 1 else 2)

theorem lemma3CounterexampleG_def :
    lemma3CounterexampleG = Matrix.of fun r j ↦
      if j = 0 then (if r = 0 then 1 else 0)
      else if j = 1 then (if r = 0 then 0 else 1) else (if r = 0 then 1 else 2) := by rfl

@[simp]
theorem lemma3CounterexampleG_apply (r : Fin 2) (j : Fin 3) :
    lemma3CounterexampleG r j =
      if j = 0 then (if r = 0 then 1 else 0)
      else if j = 1 then (if r = 0 then 0 else 1) else (if r = 0 then 1 else 2) := by rfl

/-- Explicit `2 × 6` symmetrized matrix over `ZMod 3` appending
`(1, 0)^T`, `(0, 1)^T`, `(1, 1)^T`. -/
def lemma3CounterexampleG' : Matrix (Fin 2) (Fin 6) (ZMod 3) :=
  Matrix.of fun r j ↦
    if j = 0 ∨ j = 3 then (if r = 0 then 1 else 0)
    else if j = 1 ∨ j = 4 then (if r = 0 then 0 else 1)
    else if j = 2 then (if r = 0 then 1 else 2) else 1

theorem lemma3CounterexampleG'_def :
    lemma3CounterexampleG' = Matrix.of fun r j ↦
      if j = 0 ∨ j = 3 then (if r = 0 then 1 else 0)
      else if j = 1 ∨ j = 4 then (if r = 0 then 0 else 1)
      else if j = 2 then (if r = 0 then 1 else 2) else 1 := by rfl

@[simp]
theorem lemma3CounterexampleG'_apply (r : Fin 2) (j : Fin 6) :
    lemma3CounterexampleG' r j =
      if j = 0 ∨ j = 3 then (if r = 0 then 1 else 0)
      else if j = 1 ∨ j = 4 then (if r = 0 then 0 else 1)
      else if j = 2 then (if r = 0 then 1 else 2) else 1 := by rfl

private lemma fin2_eq (r : Fin 2) : r = 0 ∨ r = 1 := by
  obtain ⟨_ | _ | k, hk⟩ := r <;> [exact Or.inl rfl; exact Or.inr rfl; omega]

private lemma rank_two_of_cols_single {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin 2) (Fin n) F)
    (h0 : ∃ j : Fin n, M.col j = Pi.single 0 1)
    (h1 : ∃ j : Fin n, M.col j = Pi.single 1 1) : M.rank = 2 := by
  have hspan : Submodule.span F (Set.range M.col) = ⊤ := by
    refine eq_top_iff.mpr fun v _ ↦ ?_
    have hs : ∀ i : Fin 2,
        (Pi.single i (1 : F) : Fin 2 → F) ∈ Submodule.span F (Set.range M.col) :=
      fun i ↦ Submodule.subset_span (by
        rcases fin2_eq i with rfl | rfl
        · rcases h0 with ⟨j, hj⟩; exact ⟨j, hj⟩
        · rcases h1 with ⟨j, hj⟩; exact ⟨j, hj⟩)
    have hv : v = v 0 • (Pi.single 0 (1 : F) : Fin 2 → F) +
        v 1 • (Pi.single 1 (1 : F) : Fin 2 → F) := by
      ext r; rcases fin2_eq r with rfl | rfl <;> simp
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hs 0)) (Submodule.smul_mem _ _ (hs 1))
  rw [Matrix.rank_eq_finrank_span_cols, hspan, finrank_top, Module.finrank_fin_fun]

private lemma col_ne_zero_of_entry {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin 2) (Fin n) F) (h : ∀ j : Fin n, M 0 j ≠ 0 ∨ M 1 j ≠ 0) :
    ∀ j : Fin n, M.col j ≠ 0 := fun j hj ↦
  (h j).elim (fun h0 ↦ h0 (congrFun hj 0)) (fun h1 ↦ h1 (congrFun hj 1))

private lemma zmod3_units_eq (c : (ZMod 3)ˣ) : c = 1 ∨ c = -1 := by
  have hall : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = -1 := by decide
  exact (hall (c : ZMod 3) c.ne_zero).imp Units.ext Units.ext

/-- Matrix counterexample over `ZMod 3` (`x = 3` columns with slope counts `a₁ = 0` at slope `1`
and `a₂ = 1` at slope `-1 = 2`, symmetrized to `G'` of length `6`): `G` and `G'` are rank-2 with
nonzero columns, `slopeCount G 1 < slopeCount G (-1)`, `slopeCount G' 1 = slopeCount G' (-1)`,
`TmaxMatrix G' < TmaxMatrix G`, and
`(TmaxMatrix G').toReal - (TmaxMatrix G).toReal = -1 / 10 ≠ -3`. -/
theorem disproof_literal_lemma3_proof_matrix :
    let G := lemma3CounterexampleG
    let G' := lemma3CounterexampleG'
    G.rank = 2 ∧
      (∀ j : Fin 3, G.col j ≠ 0) ∧
      G'.rank = 2 ∧
      (∀ j : Fin 6, G'.col j ≠ 0) ∧
      slopeCount G (1 : (ZMod 3)ˣ) = 0 ∧
      slopeCount G (-1 : (ZMod 3)ˣ) = 1 ∧
      slopeCount G (1 : (ZMod 3)ˣ) < slopeCount G (-1 : (ZMod 3)ˣ) ∧
      slopeCount G' (1 : (ZMod 3)ˣ) = slopeCount G' (-1 : (ZMod 3)ˣ) ∧
      TmaxMatrix G' < TmaxMatrix G ∧
      (TmaxMatrix G').toReal - (TmaxMatrix G).toReal = -1 / 10 ∧
      (3 : ℝ) * (-(0 : ℝ) ^ 2 - 1 ^ 2 + 2 * 0 * 1) = -3 ∧
      (TmaxMatrix G').toReal - (TmaxMatrix G).toReal ≠
        (3 : ℝ) * (-(0 : ℝ) ^ 2 - 1 ^ 2 + 2 * 0 * 1) := by
  intro G G'
  have hG : G.rank = 2 := rank_two_of_cols_single G
    ⟨0, by ext r; rcases fin2_eq r with rfl | rfl <;> simp [G]⟩
    ⟨1, by ext r; rcases fin2_eq r with rfl | rfl <;> simp [G]⟩
  have hG' : G'.rank = 2 := rank_two_of_cols_single G'
    ⟨0, by ext r; rcases fin2_eq r with rfl | rfl <;> simp [G']⟩
    ⟨1, by ext r; rcases fin2_eq r with rfl | rfl <;> simp [G']⟩
  have hcol : ∀ j : Fin 3, G.col j ≠ 0 :=
    col_ne_zero_of_entry G (by simp only [G, lemma3CounterexampleG_apply]; decide)
  have hcol' : ∀ j : Fin 6, G'.col j ≠ 0 :=
    col_ne_zero_of_entry G' (by simp only [G', lemma3CounterexampleG'_apply]; decide)
  have hx1 : x1Count G = 1 := by
    rw [x1Count_eq_card_filter_of_col_ne_zero hcol]
    simp only [G, lemma3CounterexampleG_apply]; decide
  have hx2 : x2Count G = 1 := by
    rw [x2Count_eq_card_filter_of_col_ne_zero hcol]
    simp only [G, lemma3CounterexampleG_apply]; decide
  have hsc1 : slopeCount G (1 : (ZMod 3)ˣ) = 0 := by
    rw [slopeCount_eq_card_filter_of_col_ne_zero hcol]
    simp only [G, lemma3CounterexampleG_apply, Units.val_one, one_mul]; decide
  have hsc2 : slopeCount G (-1 : (ZMod 3)ˣ) = 1 := by
    rw [slopeCount_eq_card_filter_of_col_ne_zero hcol]
    simp only [G, lemma3CounterexampleG_apply, Units.val_neg, Units.val_one]; decide
  have hx1' : x1Count G' = 2 := by
    rw [x1Count_eq_card_filter_of_col_ne_zero hcol']
    simp only [G', lemma3CounterexampleG'_apply]; decide
  have hx2' : x2Count G' = 2 := by
    rw [x2Count_eq_card_filter_of_col_ne_zero hcol']
    simp only [G', lemma3CounterexampleG'_apply]; decide
  have hsc1' : slopeCount G' (1 : (ZMod 3)ˣ) = 1 := by
    rw [slopeCount_eq_card_filter_of_col_ne_zero hcol']
    simp only [G', lemma3CounterexampleG'_apply, Units.val_one, one_mul]; decide
  have hsc2' : slopeCount G' (-1 : (ZMod 3)ˣ) = 1 := by
    rw [slopeCount_eq_card_filter_of_col_ne_zero hcol']
    simp only [G', lemma3CounterexampleG'_apply, Units.val_neg, Units.val_one]; decide
  have hsc'_all : ∀ c : (ZMod 3)ˣ, slopeCount G' c = 1 := fun c ↦ by
    rcases zmod3_units_eq c with rfl | rfl <;> assumption
  have huniv_units : (Finset.univ : Finset (ZMod 3)ˣ) = {1, -1} := by
    ext c; simp [zmod3_units_eq c]
  have h1ne : (1 : (ZMod 3)ˣ) ≠ -1 := fun h ↦ by
    have hv := congrArg Units.val h; revert hv; decide
  have htau0 : (tauExpMatrix G 0).toReal = 2 := by
    rw [toReal_tauExpMatrix_zero_eq hG hcol, hx2, huniv_units, Finset.sum_pair h1ne, hsc1, hsc2]
    norm_num
  have htau1 : (tauExpMatrix G 1).toReal = 2 := by
    rw [toReal_tauExpMatrix_one_eq hG hcol, hx1, huniv_units, Finset.sum_pair h1ne, hsc1, hsc2]
    norm_num
  have hTmaxG : (TmaxMatrix G).toReal = 2 := by
    rw [toReal_TmaxMatrix_eq_sup hG]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rcases fin2_eq i with rfl | rfl <;> [rw [htau0]; rw [htau1]]
    · exact htau0.symm.le.trans (Finset.le_sup' (fun i ↦ (tauExpMatrix G i).toReal)
        (Finset.mem_univ 0))
  have hTmaxG' : (TmaxMatrix G').toReal = 19 / 10 := by
    rw [toReal_TmaxMatrix_symmetric hG' hcol' (hx1'.trans hx2'.symm) hsc'_all, hx1', ZMod.card]
    norm_num
  have hTmax_lt : TmaxMatrix G' < TmaxMatrix G := by
    rw [← ENNReal.toReal_lt_toReal (TmaxMatrix_ne_top_of_rank_eq hG')
      (TmaxMatrix_ne_top_of_rank_eq hG), hTmaxG', hTmaxG]
    norm_num
  exact ⟨hG, hcol, hG', hcol', hsc1, hsc2, by omega, hsc1'.trans hsc2'.symm, hTmax_lt,
    by rw [hTmaxG', hTmaxG]; norm_num, by norm_num, by rw [hTmaxG', hTmaxG]; norm_num⟩

/-! ### Denominator typo `(1 + α^2)` vs `(1 + α)^2` in the limiting tail formula -/

/-- At `α = 1`, replacing `(1 + α) ^ 2` by `1 + α ^ 2` in the denominator of the limiting
remainder term yields a strictly different real number (`16 / 225 ≠ 8 / 225`). -/
theorem disproof_literal_appendixA_limit_typo :
    (2 * (1 : ℝ) ^ 2 * (9 + 7 * 1)) / (9 * (1 + 1 ^ 2) * (3 + 2 * 1) ^ 2) ≠
      (2 * (1 : ℝ) ^ 2 * (9 + 7 * 1)) / (9 * (1 + 1) ^ 2 * (3 + 2 * 1) ^ 2) := by
  norm_num

/-- Substituting the `1 + α ^ 2` denominator expression into the five-term bound at `α = 1`
produces a value strictly exceeding the true asymptotic limit `threeStrandBLLLRS 1`. -/
theorem disproof_literal_appendixA_vs_blllrs :
    3 - (1 : ℝ) / (3 + 3 * 1) - (2 + 10 * 1 + 5 * 1 ^ 2) / (9 * (1 + 1) ^ 2) +
        (1 + 2 * 1) ^ 3 / (9 * (1 + 1) ^ 2 * (2 + 1)) +
        (2 * (1 : ℝ) ^ 2 * (9 + 7 * 1)) / (9 * (1 + 1 ^ 2) * (3 + 2 * 1) ^ 2) ≠
      threeStrandBLLLRS 1 := by
  rw [threeStrandBLLLRS_def]
  norm_num

/-! ### Truncated evaluation `0.86375 * 4` at `k = 4`, `α = 0.95` (`main.tex:1071`) -/

/-- Disproof and sharp repair for the prose evaluation of Theorem 3 at `k = 4, α = 0.95`
(`main.tex:1071`): `generalStrandBound 4 (1 / (4 * 0.95 + 6)) (0.95 / (4 * 0.95 + 6))` strictly
exceeds `0.86375 * 4` (`≈ 0.86375429 * 4`), while remaining strictly below `0.863755 * 4`, yielding
`TAsymp 4 ≤ ENNReal.ofReal (0.863755 * 4)`. -/
theorem disproof_literal_theorem3_k4_alpha095 :
    0.86375 * 4 < generalStrandBound 4 (1 / (4 * 0.95 + 6)) (0.95 / (4 * 0.95 + 6)) ∧
      generalStrandBound 4 (1 / (4 * 0.95 + 6)) (0.95 / (4 * 0.95 + 6)) < 0.863755 * 4 ∧
      TAsymp 4 ≤ ENNReal.ofReal (0.863755 * 4) :=
  ⟨four_mul_086375_lt_generalStrandBound_four_095,
    generalStrandBound_four_095_lt,
    TAsymp_four_le_0863755⟩

end Papers.arxiv_2501_12274
