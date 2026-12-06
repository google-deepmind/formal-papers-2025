module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruhan Habib, "Simple Quantum Algorithm for
   Approximate $k$-Mismatch Problem", arXiv:2510.02399 (v1), https://arxiv.org/abs/2510.02399.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02399.AmplitudeAmplification
public import Papers.arxiv_2510_02399.QFTCircuit
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Counting (`Count(f, M)`)

This module proves Theorem `thm:qae_counting` (Brassard–Høyer–Mosca–Tapp 2002;
`main.tex:422-437`) unconditionally under standard Lean axioms, constructing an explicit
gate-level quantum counting circuit `countCircuit` using `binaryPowCircuit` and `invQftCircuit`.

## Main definitions

- `Papers.arxiv_2510_02399.countCircuit`: general gate-level quantum counting circuit on
  `p` phase qubits and `n` search qubits parameterized by a controlled phase oracle `ctrlSfAt`.
- `Papers.arxiv_2510_02399.countEstimate`: counting estimate `t'(y) = N · sin²(π y / 2^p)`.
- `Papers.arxiv_2510_02399.countCircuitOfXor`: specialization to a coherent XOR oracle
  `xorQuery` for `f : (Fin n → Bool) → Bool`.

## Main results

- `Papers.arxiv_2510_02399.measureProb_countCircuit_good`: for any `k > 1`, the measurement
  outcome `y` satisfies `|t'(y) - t| ≤ 2πk √(t(N - t)) / 2^p + π²k² N / (2^p)²` with
  probability strictly greater than `1 - 1 / (2(k - 1))`.
- `Papers.arxiv_2510_02399.quantumCounting`: Theorem `thm:qae_counting` (`main.tex:422-437`)
  with exact `Θ(M)` oracle queries to `f` and `O(M n + log² M)` total circuit size.
-/

public section

namespace Papers.arxiv_2510_02399

open Cslib Cslib.Quantum Finset Real

/-! ### Dirichlet kernel and finite tail bound -/

/-- Distance from a real number `x` to the nearest integer: `|x - round x| ∈ [0, 1/2]`. -/
noncomputable def circDist (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- `circDist x` is nonnegative. -/
theorem circDist_nonneg (x : ℝ) : 0 ≤ circDist x := abs_nonneg _

/-- `circDist x ≤ 1 / 2`. -/
theorem circDist_le_half (x : ℝ) : circDist x ≤ 1 / 2 := abs_sub_round x

/-- `circDist` is even: `circDist (-x) = circDist x`. -/
theorem circDist_neg (x : ℝ) : circDist (-x) = circDist x := by
  unfold circDist
  have hmin (y : ℝ) (n : ℤ) : |y - (round y : ℝ)| ≤ |y - (n : ℝ)| := by
    by_cases h : n = round y
    · rw [h]
    · have h1 : (1 : ℝ) ≤ |(round y : ℝ) - (n : ℝ)| := by
        have : (1 : ℤ) ≤ |round y - n| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm h))
        exact_mod_cast this
      have htri : |(round y : ℝ) - (n : ℝ)| ≤ |y - (round y : ℝ)| + |y - (n : ℝ)| := by
        calc |(round y : ℝ) - (n : ℝ)| = |((round y : ℝ) - y) + (y - (n : ℝ))| := by ring_nf
          _ ≤ |(round y : ℝ) - y| + |y - (n : ℝ)| := abs_add_le _ _
          _ = |y - (round y : ℝ)| + |y - (n : ℝ)| := by rw [abs_sub_comm]
      linarith [abs_sub_round y]
  have h1 : |-x - (round (-x) : ℝ)| ≤ |-x - (-(round x) : ℤ)| := hmin (-x) (-(round x))
  have h2 : |x - (round x : ℝ)| ≤ |x - (-(round (-x)) : ℤ)| := hmin x (-(round (-x)))
  have heq1 : |-x - (-(round x : ℝ))| = |x - (round x : ℝ)| := by
    rw [← abs_neg]; congr 1; ring
  have heq2 : |x - (-(round (-x) : ℝ))| = |-x - (round (-x) : ℝ)| := by
    rw [← abs_neg]; congr 1; ring
  simp only [Int.cast_neg] at h1 h2
  linarith

/-- Normalized squared Dirichlet kernel `|(1/M') ∑_{j < M'} exp(2πi j α)|²`. -/
noncomputable def dirichletSq (M' : ℕ) (α : ℝ) : ℝ :=
  ‖(∑ j ∈ range M', Complex.exp (2 * π * Complex.I * (j : ℂ) * (α : ℂ))) / (M' : ℂ)‖ ^ 2

/-- `dirichletSq` is invariant under negation of `α`. -/
theorem dirichletSq_neg (M' : ℕ) (α : ℝ) : dirichletSq M' (-α) = dirichletSq M' α := by
  unfold dirichletSq
  have hconj :
      (∑ j ∈ range M', Complex.exp (2 * π * Complex.I * (j : ℂ) * ((-α : ℝ) : ℂ))) / (M' : ℂ) =
      starRingEnd ℂ
        ((∑ j ∈ range M', Complex.exp (2 * π * Complex.I * (j : ℂ) * (α : ℂ))) / (M' : ℂ)) := by
    rw [map_div₀, map_natCast, map_sum]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast,
      Complex.ofReal_neg]
    ring
  rw [hconj, Complex.norm_conj]

/-- Norm of `exp(i φ) - 1` equals `2 * |sin (φ / 2)|`. -/
theorem norm_exp_I_sub_one (φ : ℝ) :
    ‖Complex.exp (Complex.I * (φ : ℂ)) - 1‖ = 2 * |Real.sin (φ / 2)| := by
  have hsq : ‖Complex.exp (Complex.I * (φ : ℂ)) - 1‖ ^ 2 = (2 * |Real.sin (φ / 2)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (Complex.exp (Complex.I * (φ : ℂ)) - 1).re = Real.cos φ - 1 := by
      rw [Complex.sub_re, Complex.one_re, mul_comm, Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp (Complex.I * (φ : ℂ)) - 1).im = Real.sin φ := by
      rw [Complex.sub_im, Complex.one_im, mul_comm, Complex.exp_ofReal_mul_I_im, sub_zero]
    rw [hre, him, mul_pow, sq_abs]
    have hcos : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at h2
      nlinarith [Real.sin_sq_add_cos_sq (φ / 2)]
    nlinarith [Real.sin_sq_add_cos_sq φ, hcos]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Dirichlet kernel upper bound: if `circDist α > 0` and `M' > 0`, then
`dirichletSq M' α ≤ 1 / (4 * M'^2 * circDist α ^ 2)`. -/
theorem dirichletSq_le {M' : ℕ} (hM : 0 < M') {α : ℝ} (hα : 0 < circDist α) :
    dirichletSq M' α ≤ 1 / (4 * (M' : ℝ) ^ 2 * circDist α ^ 2) := by
  unfold dirichletSq
  set ζ : ℂ := Complex.exp (2 * π * Complex.I * (α : ℂ))
  have hζ_pow (j : ℕ) : Complex.exp (2 * π * Complex.I * (j : ℂ) * (α : ℂ)) = ζ ^ j := by
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hζ_pow]
  have hsin_eq : |Real.sin (π * α)| = Real.sin (π * circDist α) := by
    have hshift : π * α = π * (α - (round α : ℝ)) + (round α : ℝ) * π := by ring
    rw [hshift, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hpi : 0 < π := Real.pi_pos
    rcases le_or_gt 0 (α - (round α : ℝ)) with h | h
    · have hc : circDist α = α - (round α : ℝ) := abs_of_nonneg h
      rw [hc, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [circDist_le_half α])
    · have hc : circDist α = -(α - (round α : ℝ)) := abs_of_neg h
      rw [show π * (α - (round α : ℝ)) = -(π * circDist α) by rw [hc]; ring,
        Real.sin_neg, abs_neg, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [circDist_le_half α])
  have hsin_lb : 2 * circDist α ≤ Real.sin (π * circDist α) := by
    have hle := Real.mul_le_sin (x := π * circDist α) (by positivity)
      (by nlinarith [circDist_le_half α, Real.pi_pos])
    have hpi : π ≠ 0 := Real.pi_pos.ne'
    have hsimp : 2 / π * (π * circDist α) = 2 * circDist α := by field_simp
    linarith
  have hsin_pos : 0 < |Real.sin (π * α)| := by rw [hsin_eq]; linarith
  have hnorm_sub : ‖ζ - 1‖ = 2 * |Real.sin (π * α)| := by
    have h1 := norm_exp_I_sub_one (2 * π * α)
    have h2 : Complex.I * ((2 * π * α : ℝ) : ℂ) = 2 * π * Complex.I * (α : ℂ) := by
      push_cast; ring
    have h3 : 2 * π * α / 2 = π * α := by ring
    rw [h2, h3] at h1
    exact h1
  have hζ_ne : ζ ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hnorm_sub
    linarith
  have hgeom : (∑ j ∈ range M', ζ ^ j) * (ζ - 1) = ζ ^ M' - 1 := geom_sum_mul ζ M'
  have hnorm_num : ‖ζ ^ M' - 1‖ ≤ 2 := by
    have hnormζ : ‖ζ‖ = 1 := by
      change ‖Complex.exp (2 * π * Complex.I * (α : ℂ))‖ = 1
      rw [show 2 * π * Complex.I * (α : ℂ) = ((2 * π * α : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    calc ‖ζ ^ M' - 1‖ ≤ ‖ζ ^ M'‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 ^ M' + 1 := by rw [norm_pow, hnormζ, norm_one]
      _ = 2 := by norm_num
  have hsum_norm : ‖∑ j ∈ range M', ζ ^ j‖ ≤ 1 / (2 * circDist α) := by
    have hmul : ‖∑ j ∈ range M', ζ ^ j‖ * ‖ζ - 1‖ ≤ 2 := by
      rw [← norm_mul, hgeom]; exact hnorm_num
    rw [hnorm_sub] at hmul
    have hle1 : ‖∑ j ∈ range M', ζ ^ j‖ ≤ 1 / |Real.sin (π * α)| := by
      rw [le_div_iff₀ hsin_pos]; linarith
    have hle2 : 1 / |Real.sin (π * α)| ≤ 1 / (2 * circDist α) := by
      rw [hsin_eq]
      exact one_div_le_one_div_of_le (by positivity) hsin_lb
    exact hle1.trans hle2
  have hM' : (0 : ℝ) < M' := Nat.cast_pos.mpr hM
  rw [norm_div, Complex.norm_natCast, div_pow]
  have hsq : ‖∑ j ∈ range M', ζ ^ j‖ ^ 2 ≤ (1 / (2 * circDist α)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2
  calc ‖∑ j ∈ range M', ζ ^ j‖ ^ 2 / (M' : ℝ) ^ 2
      ≤ (1 / (2 * circDist α)) ^ 2 / (M' : ℝ) ^ 2 := by gcongr
    _ = 1 / (4 * (M' : ℝ) ^ 2 * circDist α ^ 2) := by field_simp; ring

/-- Finite telescoping sum bound: for any `k ≥ 2` and `S ⊆ Finset.Icc k R`,
`∑ r ∈ S, 1 / r² < 1 / (k - 1)`. -/
private theorem sum_inv_sq_lt {k R : ℕ} (hk : 2 ≤ k) (S : Finset ℕ) (hS : S ⊆ Icc k R) :
    ∑ r ∈ S, (1 : ℝ) / (r : ℝ) ^ 2 < 1 / ((k : ℝ) - 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [hk1]
  · have hstep : ∀ r ∈ S, (1 : ℝ) / (r : ℝ) ^ 2 < 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) := by
      intro r hr
      have hrk : k ≤ r := (mem_Icc.mp (hS hr)).1
      have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hk.trans hrk
      have hr0 : (0 : ℝ) < r := by linarith
      have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
      rw [div_sub_div _ _ hr1.ne' hr0.ne', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hlt := sum_lt_sum_of_nonempty hne hstep
    have hmono :
        ∑ r ∈ S, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) ≤
          ∑ r ∈ Icc k R, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) := by
      refine sum_le_sum_of_subset_of_nonneg hS fun r hr _ ↦ ?_
      have hrk : k ≤ r := (mem_Icc.mp hr).1
      have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hk.trans hrk
      have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
      have hr0 : (0 : ℝ) < r := by linarith
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hr1 (by linarith)
    have htele :
        ∑ r ∈ Icc k R, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) ≤ 1 / ((k : ℝ) - 1) := by
      rcases lt_or_ge R k with hlt' | hge
      · have hemp : Icc k R = ∅ := Icc_eq_empty_of_lt hlt'
        rw [hemp, sum_empty]
        positivity
      · have hsub : Icc k R = (range (R + 1 - k)).map ⟨(· + k), add_left_injective k⟩ := by
          ext r; simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨r - k, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [hsub, sum_map]
        simp only [Function.Embedding.coeFn_mk]
        have hsum_t (m : ℕ) :
            ∑ j ∈ range m, (1 / (((j + k : ℕ) : ℝ) - 1) - 1 / ((j + k : ℕ) : ℝ)) =
              if m = 0 then 0 else 1 / ((k : ℝ) - 1) - 1 / ((m + k - 1 : ℕ) : ℝ) := by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [sum_range_succ, ih]
            cases m with
            | zero => simp
            | succ m =>
              simp only [Nat.succ_ne_zero, ↓reduceIte]
              have heq1 : (((m + 1 + k : ℕ) : ℝ) - 1) = ((m + 1 + k - 1 : ℕ) : ℝ) := by
                rw [Nat.cast_sub (by omega)]; push_cast; ring
              have heq2 : ((m + 1 + 1 + k - 1 : ℕ) : ℝ) = ((m + 1 + k : ℕ) : ℝ) := by
                rw [Nat.cast_sub (by omega)]; push_cast; ring
              rw [heq1, heq2]; ring
        rw [hsum_t (R + 1 - k)]
        split_ifs with hm
        · positivity
        · have hpos : (0 : ℝ) ≤ 1 / ((R + 1 - k + k - 1 : ℕ) : ℝ) := by positivity
          linarith
    exact lt_of_lt_of_le (lt_of_lt_of_le hlt hmono) htele

/-- Exact tail bound for the Dirichlet kernel over `y : Fin M'`: for any `M' > 0`, `ω : ℝ`,
and integer `k ≥ 2`, the total probability of outcomes `y` with `k < M' * circDist (y/M' - ω)`
is strictly less than `1 / (2 * (k - 1))`. -/
theorem sum_dirichletSq_tail_lt {M' k : ℕ} (hM : 0 < M') (hk : 2 ≤ k) (ω : ℝ) :
    ∑ y ∈ univ.filter (fun y : Fin M' ↦ (k : ℝ) < (M' : ℝ) * circDist ((y : ℝ) / M' - ω)),
      dirichletSq M' (ω - (y : ℝ) / M') < 1 / (2 * ((k : ℝ) - 1)) := by
  classical
  let d : Fin M' → ℝ := fun y ↦ (y : ℝ) / M' - ω - (round ((y : ℝ) / M' - ω) : ℝ)
  have hcd (y : Fin M') : circDist ((y : ℝ) / M' - ω) = |d y| := rfl
  let B := univ.filter fun y : Fin M' ↦ (k : ℝ) < (M' : ℝ) * circDist ((y : ℝ) / M' - ω)
  let Bpos := B.filter fun y ↦ 0 ≤ d y
  let Bneg := B.filter fun y ↦ ¬(0 ≤ d y)
  have hsplit : ∑ y ∈ B, dirichletSq M' (ω - (y : ℝ) / M') =
      ∑ y ∈ Bpos, dirichletSq M' (ω - (y : ℝ) / M') +
      ∑ y ∈ Bneg, dirichletSq M' (ω - (y : ℝ) / M') :=
    (sum_filter_add_sum_filter_not B (fun y ↦ 0 ≤ d y) _).symm
  -- Helper: bound either half (`Bpos` or `Bneg`) by `1 / (4 * (k - 1))`
  have hhalf (S : Finset (Fin M')) (hSB : S ⊆ B)
      (hsign : (∀ y ∈ S, 0 ≤ d y) ∨ (∀ y ∈ S, d y < 0)) :
      ∑ y ∈ S, dirichletSq M' (ω - (y : ℝ) / M') < 1 / (4 * ((k : ℝ) - 1)) := by
    let fl : Fin M' → ℕ := fun y ↦ Nat.floor ((M' : ℝ) * circDist ((y : ℝ) / M' - ω))
    have hfl_mem (y : Fin M') (hy : y ∈ S) : fl y ∈ Icc k M' := by
      have hyB : (k : ℝ) < (M' : ℝ) * circDist ((y : ℝ) / M' - ω) := (mem_filter.mp (hSB hy)).2
      rw [mem_Icc]
      refine ⟨Nat.le_floor hyB.le, ?_⟩
      have hle : (M' : ℝ) * circDist ((y : ℝ) / M' - ω) ≤ M' := by
        nlinarith [circDist_le_half ((y : ℝ) / M' - ω), Nat.cast_nonneg (α := ℝ) M']
      exact Nat.floor_le_of_le (by exact_mod_cast hle)
    have hfl_inj : Set.InjOn fl (↑S) := by
      intro y₁ hy₁ y₂ hy₂ hfl_eq
      have hbd (y : Fin M') :
          (fl y : ℝ) ≤ (M' : ℝ) * circDist ((y : ℝ) / M' - ω) ∧
            (M' : ℝ) * circDist ((y : ℝ) / M' - ω) < (fl y : ℝ) + 1 :=
        ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (circDist_nonneg _)),
          Nat.lt_floor_add_one _⟩
      have hdiff_lt : |(M' : ℝ) * d y₁ - (M' : ℝ) * d y₂| < 1 := by
        have h1 := hbd y₁
        have h2 := hbd y₂
        rw [hfl_eq] at h1
        rcases hsign with hp | hn
        · rw [hcd, abs_of_nonneg (hp y₁ hy₁)] at h1
          rw [hcd, abs_of_nonneg (hp y₂ hy₂)] at h2
          rw [abs_lt]; constructor <;> linarith
        · rw [hcd, abs_of_neg (hn y₁ hy₁)] at h1
          rw [hcd, abs_of_neg (hn y₂ hy₂)] at h2
          rw [abs_lt]; constructor <;> linarith
      -- `(M' : ℝ) * d y₁ - (M' : ℝ) * d y₂` is an integer!
      have hM0 : (M' : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
      have hint : (M' : ℝ) * d y₁ - (M' : ℝ) * d y₂ =
          (((y₁ : ℤ) - (y₂ : ℤ) -
            (M' : ℤ) * (round ((y₁ : ℝ) / M' - ω) - round ((y₂ : ℝ) / M' - ω)) : ℤ) : ℝ) := by
        simp only [d, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        field_simp [hM0]; ring
      rw [hint] at hdiff_lt
      have hzero_int : (y₁ : ℤ) - (y₂ : ℤ) -
          (M' : ℤ) * (round ((y₁ : ℝ) / M' - ω) - round ((y₂ : ℝ) / M' - ω)) = 0 := by
        have hlt1 : |((y₁ : ℤ) - (y₂ : ℤ) -
            (M' : ℤ) * (round ((y₁ : ℝ) / M' - ω) - round ((y₂ : ℝ) / M' - ω)))| < 1 := by
          exact_mod_cast hdiff_lt
        rw [abs_lt] at hlt1
        omega
      have hdvd : (M' : ℤ) ∣ ((y₁ : ℤ) - (y₂ : ℤ)) :=
        ⟨round ((y₁ : ℝ) / M' - ω) - round ((y₂ : ℝ) / M' - ω), by omega⟩
      have hbd1 : -(M' : ℤ) < (y₁ : ℤ) - (y₂ : ℤ) := by omega
      have hbd2 : (y₁ : ℤ) - (y₂ : ℤ) < (M' : ℤ) := by omega
      obtain ⟨q, hq⟩ := hdvd
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq
      have hy_eq : (y₁ : ℕ) = (y₂ : ℕ) := by omega
      exact Fin.ext hy_eq
    have hterm_le : ∀ y ∈ S,
        dirichletSq M' (ω - (y : ℝ) / M') ≤ (1 / 4 : ℝ) * ((1 : ℝ) / (fl y : ℝ) ^ 2) := by
      intro y hy
      have hyB : (k : ℝ) < (M' : ℝ) * circDist ((y : ℝ) / M' - ω) := (mem_filter.mp (hSB hy)).2
      have hcd_symm : circDist (ω - (y : ℝ) / M') = circDist ((y : ℝ) / M' - ω) := by
        rw [← circDist_neg]; congr 1; ring
      have hcd_pos : 0 < circDist (ω - (y : ℝ) / M') := by
        rw [hcd_symm]
        have hM_pos : (0 : ℝ) < M' := Nat.cast_pos.mpr hM
        have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      have hdir := dirichletSq_le hM hcd_pos
      rw [hcd_symm] at hdir
      have hfl_pos : (0 : ℝ) < fl y := by
        have hk2 : 2 ≤ fl y := hk.trans (Nat.le_floor hyB.le)
        exact_mod_cast (by omega : 0 < fl y)
      have hfl_le : (fl y : ℝ) ≤ (M' : ℝ) * circDist ((y : ℝ) / M' - ω) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (circDist_nonneg _))
      have hsq_le : (fl y : ℝ) ^ 2 ≤ ((M' : ℝ) * circDist ((y : ℝ) / M' - ω)) ^ 2 :=
        pow_le_pow_left₀ hfl_pos.le hfl_le 2
      have hinv_le : 1 / ((M' : ℝ) * circDist ((y : ℝ) / M' - ω)) ^ 2 ≤ 1 / (fl y : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) hsq_le
      calc dirichletSq M' (ω - (y : ℝ) / M')
          ≤ 1 / (4 * (M' : ℝ) ^ 2 * circDist ((y : ℝ) / M' - ω) ^ 2) := hdir
        _ = (1 / 4 : ℝ) * (1 / ((M' : ℝ) * circDist ((y : ℝ) / M' - ω)) ^ 2) := by ring
        _ ≤ (1 / 4 : ℝ) * (1 / (fl y : ℝ) ^ 2) := by gcongr
    have himg_sub : S.image fl ⊆ Icc k M' := fun r hr ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hr
      exact hfl_mem y hy
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    calc ∑ y ∈ S, dirichletSq M' (ω - (y : ℝ) / M')
        ≤ ∑ y ∈ S, (1 / 4 : ℝ) * ((1 : ℝ) / (fl y : ℝ) ^ 2) := sum_le_sum hterm_le
      _ = (1 / 4 : ℝ) * ∑ y ∈ S, (1 : ℝ) / (fl y : ℝ) ^ 2 := (mul_sum _ _ _).symm
      _ = (1 / 4 : ℝ) * ∑ r ∈ S.image fl, (1 : ℝ) / (r : ℝ) ^ 2 := by
          rw [sum_image hfl_inj]
      _ < (1 / 4 : ℝ) * (1 / ((k : ℝ) - 1)) := by
          exact mul_lt_mul_of_pos_left (sum_inv_sq_lt hk (S.image fl) himg_sub) (by norm_num)
      _ = 1 / (4 * ((k : ℝ) - 1)) := by field_simp [hk1_ne]
  have h1 := hhalf Bpos (filter_subset _ _) (Or.inl fun y hy ↦ (mem_filter.mp hy).2)
  have h2 := hhalf Bneg (filter_subset _ _) (Or.inr fun y hy ↦ not_le.mp (mem_filter.mp hy).2)
  have hsum_eq : (1 : ℝ) / (4 * ((k : ℝ) - 1)) + 1 / (4 * ((k : ℝ) - 1)) =
      1 / (2 * ((k : ℝ) - 1)) := by
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    field_simp [hk1_ne]; ring
  rw [hsplit]
  linarith

/-! ### Trigonometric accuracy bound for `countEstimate` -/

/-- Quantum counting estimate `t'(y) = N · sin²(π · y / M')`. -/
@[expose] noncomputable def countEstimate (N M' y : ℕ) : ℝ :=
  (N : ℝ) * Real.sin (π * (y : ℝ) / (M' : ℝ)) ^ 2

/-- Trigonometric formula for `countEstimate`. -/
theorem countEstimate_eq_sin_sq (N M' y : ℕ) :
    countEstimate N M' y = (N : ℝ) * Real.sin (π * (y : ℝ) / (M' : ℝ)) ^ 2 := rfl

/-- If `y` is within circular distance `k / M'` of `ω = θ / π` or `-ω` (where
`sin² θ = t / N`), then `|countEstimate N M' y - t| ≤ 2πk √(t(N-t)) / M' + π²k² N / M'²`. -/
theorem abs_countEstimate_sub_le {N M' t k y : ℕ} (hN : 0 < N) (hM : 0 < M') (ht : t ≤ N)
    (hclose : (M' : ℝ) * circDist ((y : ℝ) / M' - searchAngle N t / π) ≤ k ∨
      (M' : ℝ) * circDist ((y : ℝ) / M' + searchAngle N t / π) ≤ k) :
    |countEstimate N M' y - (t : ℝ)| ≤
      2 * π * (k : ℝ) * Real.sqrt ((t : ℝ) * ((N : ℝ) - (t : ℝ))) / (M' : ℝ) +
        π ^ 2 * (k : ℝ) ^ 2 * (N : ℝ) / (M' : ℝ) ^ 2 := by
  set θ := searchAngle N t
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hMpos : (0 : ℝ) < M' := Nat.cast_pos.mpr hM
  have hpi : 0 < π := Real.pi_pos
  have hsin_sq : Real.sin θ ^ 2 = (t : ℝ) / (N : ℝ) := by
    rw [sin_searchAngle ht, Real.sq_sqrt (by positivity)]
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sqrt ((t : ℝ) * ((N : ℝ) - (t : ℝ))) / (N : ℝ) := by
    rw [Real.sin_two_mul, sin_searchAngle ht, cos_searchAngle]
    have h1 : (1 : ℝ) - (t : ℝ) / (N : ℝ) = ((N : ℝ) - (t : ℝ)) / (N : ℝ) := by field_simp
    have hsub_nn : (0 : ℝ) ≤ (N : ℝ) - (t : ℝ) := by
      have : (t : ℝ) ≤ N := by exact_mod_cast ht
      linarith
    rw [h1, Real.sqrt_div (Nat.cast_nonneg t), Real.sqrt_div hsub_nn,
      Real.sqrt_mul (Nat.cast_nonneg t)]
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = N := Real.mul_self_sqrt hNpos.le
    calc 2 * (Real.sqrt (t : ℝ) / Real.sqrt (N : ℝ)) *
            (Real.sqrt ((N : ℝ) - (t : ℝ)) / Real.sqrt (N : ℝ))
        = 2 * (Real.sqrt (t : ℝ) * Real.sqrt ((N : ℝ) - (t : ℝ))) /
            (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = 2 * (Real.sqrt (t : ℝ) * Real.sqrt ((N : ℝ) - (t : ℝ))) / (N : ℝ) := by rw [hsqN]
  have hsin2_nn : 0 ≤ Real.sin (2 * θ) := by rw [hsin2]; positivity
  -- Obtain `η : ℝ` with `|η| ≤ π * k / M'` and `sin(π y / M')² = sin(θ + η)²`
  have hsign_sq (m : ℤ) : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
  have hη : ∃ η : ℝ, |η| ≤ π * (k : ℝ) / (M' : ℝ) ∧
      Real.sin (π * (y : ℝ) / (M' : ℝ)) ^ 2 = Real.sin (θ + η) ^ 2 := by
    rcases hclose with h1 | h2
    · let m : ℤ := round ((y : ℝ) / M' - θ / π)
      let η : ℝ := π * (((y : ℝ) / M' - θ / π) - (m : ℝ))
      refine ⟨η, ?_, ?_⟩
      · have habs : |η| = π * circDist ((y : ℝ) / M' - θ / π) := by
          rw [abs_mul, abs_of_pos hpi]; rfl
        rw [habs, le_div_iff₀ hMpos]
        have : π * circDist ((y : ℝ) / M' - θ / π) * (M' : ℝ) =
            π * ((M' : ℝ) * circDist ((y : ℝ) / M' - θ / π)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left h1 hpi.le
      · have harg : π * (y : ℝ) / (M' : ℝ) = (θ + η) + (m : ℝ) * π := by
          simp only [η]; field_simp [hpi.ne']; ring
        rw [harg, Real.sin_add_int_mul_pi, mul_pow, hsign_sq, one_mul]
    · let m : ℤ := round ((y : ℝ) / M' + θ / π)
      let η : ℝ := -(π * (((y : ℝ) / M' + θ / π) - (m : ℝ)))
      refine ⟨η, ?_, ?_⟩
      · have habs : |η| = π * circDist ((y : ℝ) / M' + θ / π) := by
          rw [abs_neg, abs_mul, abs_of_pos hpi]; rfl
        rw [habs, le_div_iff₀ hMpos]
        have : π * circDist ((y : ℝ) / M' + θ / π) * (M' : ℝ) =
            π * ((M' : ℝ) * circDist ((y : ℝ) / M' + θ / π)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left h2 hpi.le
      · have harg : π * (y : ℝ) / (M' : ℝ) = -(θ + η) + (m : ℝ) * π := by
          simp only [η]; field_simp [hpi.ne']; ring
        rw [harg, Real.sin_add_int_mul_pi, Real.sin_neg, mul_pow, neg_sq, hsign_sq, one_mul]
  obtain ⟨η, hη_le, hsin_eq⟩ := hη
  have htrig : |Real.sin (θ + η) ^ 2 - Real.sin θ ^ 2| ≤ |η| * Real.sin (2 * θ) + η ^ 2 := by
    have hid : Real.sin (θ + η) ^ 2 - Real.sin θ ^ 2 = Real.sin η * Real.sin (2 * θ + η) := by
      rw [Real.sin_add, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq η]
    rw [hid, abs_mul, Real.sin_add]
    have h1 : |Real.sin η| ≤ |η| := Real.abs_sin_le_abs
    have h2 : |Real.sin (2 * θ) * Real.cos η + Real.cos (2 * θ) * Real.sin η| ≤
        Real.sin (2 * θ) + |η| := by
      calc |Real.sin (2 * θ) * Real.cos η + Real.cos (2 * θ) * Real.sin η|
          ≤ |Real.sin (2 * θ) * Real.cos η| + |Real.cos (2 * θ) * Real.sin η| := abs_add_le _ _
        _ = |Real.sin (2 * θ)| * |Real.cos η| + |Real.cos (2 * θ)| * |Real.sin η| := by
            rw [abs_mul, abs_mul]
        _ ≤ Real.sin (2 * θ) * 1 + 1 * |η| := by
            rw [abs_of_nonneg hsin2_nn]
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_cos_le_one _
        _ = Real.sin (2 * θ) + |η| := by ring
    calc |Real.sin η| * |Real.sin (2 * θ) * Real.cos η + Real.cos (2 * θ) * Real.sin η|
        ≤ |η| * (Real.sin (2 * θ) + |η|) := mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
      _ = |η| * Real.sin (2 * θ) + η ^ 2 := by rw [mul_add, ← sq, sq_abs]
  have hNmul : countEstimate N M' y - (t : ℝ) =
      (N : ℝ) * (Real.sin (θ + η) ^ 2 - Real.sin θ ^ 2) := by
    unfold countEstimate
    rw [hsin_eq, hsin_sq]
    field_simp [hNpos.ne']
  rw [hNmul, abs_mul, abs_of_pos hNpos]
  have hη2 : η ^ 2 ≤ (π * (k : ℝ) / (M' : ℝ)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hη_le 2
  calc (N : ℝ) * |Real.sin (θ + η) ^ 2 - Real.sin θ ^ 2|
      ≤ (N : ℝ) * (|η| * Real.sin (2 * θ) + η ^ 2) := by gcongr
    _ ≤ (N : ℝ) * ((π * (k : ℝ) / (M' : ℝ)) * Real.sin (2 * θ) +
          (π * (k : ℝ) / (M' : ℝ)) ^ 2) := by gcongr
    _ = 2 * π * (k : ℝ) * Real.sqrt ((t : ℝ) * ((N : ℝ) - (t : ℝ))) / (M' : ℝ) +
          π ^ 2 * (k : ℝ) ^ 2 * (N : ℝ) / (M' : ℝ) ^ 2 := by
        rw [hsin2]; field_simp [hNpos.ne', hMpos.ne']

/-! ### Gate-level Quantum Counting circuit (`countCircuit`) -/

/-- Qubit layout of `countCircuit`: `p` phase qubits + `n` search qubits + `n` reflection
ancillas + `ancF` oracle ancillas (`trialWidth p n ancF`). -/
abbrev countWidth (p n ancF : ℕ) : ℕ := trialWidth p n ancF

/-- `countWidth` equals `trialWidth`. -/
theorem countWidth_eq_trialWidth (p n ancF : ℕ) :
    countWidth p n ancF = trialWidth p n ancF := rfl

/-- The `n`-qubit uniform-superposition circuit `H^{⊗ n}` (prepares `|s⟩`). -/
noncomputable def uniformCircuit (n : ℕ) : Circuit n :=
  hadamardLayer (Equiv.refl (Fin n)).toEmbedding

/-- Length of `uniformCircuit n` is `n`. -/
@[simp] theorem length_uniformCircuit (n : ℕ) : (uniformCircuit n).length = n :=
  length_hadamardLayer _

/-- Every gate in `uniformCircuit n` belongs to `ElementaryGateSet`. -/
theorem isOver_uniformCircuit (n : ℕ) : (uniformCircuit n).IsOver ElementaryGateSet :=
  isOver_hadamardLayer _

/-- Gate-level Quantum Counting circuit: runs `qsearchTrialCircuit (uniformCircuit n) ctrlSfAt`
followed by `(invQftCircuit p).mapWires (trialRegK p n ancF)`. -/
@[expose] noncomputable def countCircuit {p n ancF : ℕ}
    (ctrlSfAt : Fin p → Circuit (countWidth p n ancF)) : Circuit (countWidth p n ancF) :=
  qsearchTrialCircuit (uniformCircuit n) ctrlSfAt ++
    (invQftCircuit p).mapWires (trialRegK p n ancF)

/-- Decomposition of `countCircuit` into the trial stage followed by inverse QFT on the
phase register. -/
theorem countCircuit_eq_append {p n ancF : ℕ}
    (ctrlSfAt : Fin p → Circuit (countWidth p n ancF)) :
    countCircuit ctrlSfAt =
      qsearchTrialCircuit (uniformCircuit n) ctrlSfAt ++
        (invQftCircuit p).mapWires (trialRegK p n ancF) := rfl

/-- Exact gate count bound for `countCircuit`. -/
theorem length_countCircuit_le {p n ancF sF : ℕ}
    (ctrlSfAt : Fin p → Circuit (countWidth p n ancF))
    (hsF : ∀ r, (ctrlSfAt r).length = sF) :
    (countCircuit ctrlSfAt).length ≤
      p + n + (2 ^ p - 1) * (sF + 6 * n + 2) + (p ^ 2 + p) := by
  unfold countCircuit
  rw [List.length_append, length_qsearchTrialCircuit (uniformCircuit n) ctrlSfAt hsF,
    length_uniformCircuit, length_mapWires]
  have hq := length_invQftCircuit_le p
  have h6 : sF + 2 * n + 4 * n + 2 = sF + 6 * n + 2 := by omega
  rw [h6]
  omega

/-- Exact marginal measurement probability of outcome `y : Fin p → Bool` on the phase register
`trialRegK p n ancF` of `countCircuit`: equals
`(1/2) * dirichletSq (2^p) (θ/π - y/2^p) + (1/2) * dirichletSq (2^p) (-θ/π - y/2^p)`
where `θ = searchAngle (2^n) t` and `t = |f⁻¹(1)|`. -/
theorem measureProb_countCircuit_outcome {p n ancF : ℕ}
    (f : (Fin n → Bool) → Bool)
    (ctrlSfAt : Fin p → Circuit (countWidth p n ancF))
    (hSf : ∀ (r : Fin p) (k : Fin p → Bool) (z : Fin n → Bool),
      Circuit.eval (ctrlSfAt r)
        (ket (glue (trialRegA p n ancF) z
          (glue (trialRegK p n ancF) k (zeroBits (countWidth p n ancF))))) =
      (if k r && f z then (-1 : ℂ) else 1) •
        ket (glue (trialRegA p n ancF) z
          (glue (trialRegK p n ancF) k (zeroBits (countWidth p n ancF)))))
    (y : Fin p → Bool) :
    let t := (goodSet f).card
    let θ := searchAngle (2 ^ n) t
    measureProb (Circuit.run (countCircuit ctrlSfAt) (zeroBits (countWidth p n ancF)))
        (univ.filter fun w ↦ w ∘ trialRegK p n ancF = y) =
      (1 / 2 : ℝ) * dirichletSq (2 ^ p) (θ / π - (BitString.equivFin p y : ℕ) / (2 ^ p : ℝ)) +
      (1 / 2 : ℝ) *
        dirichletSq (2 ^ p) (-(θ / π) - (BitString.equivFin p y : ℕ) / (2 ^ p : ℝ)) := by
  intro t θ
  let W := countWidth p n ancF
  let regK := trialRegK p n ancF
  let regX := trialRegA p n ancF
  let A := uniformCircuit n
  let Q := amplitudeAmpOp (Circuit.eval A) f
  let ψ₀ := Circuit.eval A (ket (zeroBits n))
  have hKX (r : Fin p) (i : Fin n) : regK r ≠ regX i := by
    intro h; have := congrArg Fin.val h; simp [regK, regX] at this; omega
  -- Check `ψ₀` is the uniform superposition and its success probability is `t / 2^n`
  have hψ0_coord (z : Fin n → Bool) : ψ₀.ofLp z = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by
    have hev : ψ₀ = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) •
        ∑ x : Fin n → Bool, ket (glue (Equiv.refl (Fin n)).toEmbedding x (zeroBits n)) :=
      eval_hadamardLayer_ket_zero (Equiv.refl (Fin n)).toEmbedding (x := zeroBits n) (fun _ ↦ rfl)
    have hgl (x : Fin n → Bool) : glue (Equiv.refl (Fin n)).toEmbedding x (zeroBits n) = x := by
      ext i; exact glue_apply_emb (Equiv.refl (Fin n)).toEmbedding x (zeroBits n) i
    simp_rw [hgl] at hev
    rw [hev, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      sum_eq_single z]
    · simp
    · intro z' _ hz'; simp [ket_apply, hz'.symm]
    · intro h; exact absurd (mem_univ _) h
  have ha_eq : measureProb ψ₀ (goodSet f) = (t : ℝ) / (2 ^ n : ℝ) := by
    rw [measureProb]
    have hterm : ∀ z ∈ goodSet f, ‖ψ₀.ofLp z‖ ^ 2 = (2 ^ n : ℝ)⁻¹ := fun z _ ↦ by
      rw [hψ0_coord z, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by positivity)]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hθ_eq : ampAngle (Circuit.eval A) f = θ := by
    simp only [ampAngle_eq_arcsin, θ, searchAngle]
    change Real.arcsin (Real.sqrt (measureProb ψ₀ (goodSet f))) =
      Real.arcsin (Real.sqrt ((t : ℝ) / ((2 ^ n : ℕ) : ℝ)))
    rw [ha_eq]; push_cast; rfl
  -- Step 1: exact final state after `invQftCircuit p`
  have hstate :
      Circuit.run (countCircuit ctrlSfAt) (zeroBits W) =
        (((Real.sqrt (2 ^ p))⁻¹ : ℝ) : ℂ) •
          ∑ k : Fin p → Bool,
            ∑ z : Fin n → Bool,
              ((Q ^ (BitString.equivFin p k : ℕ)) ψ₀).ofLp z •
                embedKet regK (glue regX z (zeroBits W))
                  (Circuit.eval (invQftCircuit p) (ket k)) := by
    rw [Circuit.run, countCircuit, Circuit.eval_append,
      eval_qsearchTrialCircuit_zero A f ctrlSfAt hSf, map_smul, map_sum]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [embedKet_eq_sum, map_sum, map_smul]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [eval_mapWires_ket]
    have hcompK : glue regX z (glue regK k (zeroBits W)) ∘ regK = k := by
      ext r
      change glue regX z (glue regK k (zeroBits W)) (regK r) = k r
      rw [glue_of_not regX _ _ (fun i h ↦ hKX r i h.symm), glue_apply_emb]
    have hcomm :
        embedKet regK (glue regX z (glue regK k (zeroBits W)))
          (Circuit.eval (invQftCircuit p) (ket k)) =
        embedKet regK (glue regX z (zeroBits W))
          (Circuit.eval (invQftCircuit p) (ket k)) := by
      ext w
      rw [embedKet_apply, embedKet_apply]
      have hiff : AgreeOff regK w (glue regX z (glue regK k (zeroBits W))) ↔
          AgreeOff regK w (glue regX z (zeroBits W)) := by
        refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
        · have hj' := h j hj
          by_cases hjX : ∃ i, regX i = j
          · obtain ⟨i, rfl⟩ := hjX; simpa [glue_apply_emb] using hj'
          · rw [glue_of_not regX _ _ (forall_not_of_not_exists hjX),
              glue_of_not regK _ _ hj] at hj'
            rw [glue_of_not regX _ _ (forall_not_of_not_exists hjX)]; exact hj'
        · have hj' := h j hj
          by_cases hjX : ∃ i, regX i = j
          · obtain ⟨i, rfl⟩ := hjX; simpa [glue_apply_emb] using hj'
          · rw [glue_of_not regX _ _ (forall_not_of_not_exists hjX)] at hj'
            rw [glue_of_not regX _ _ (forall_not_of_not_exists hjX),
              glue_of_not regK _ _ hj]; exact hj'
      rw [if_congr hiff rfl rfl]
    rw [hcompK, hcomm]
    rfl
  -- Step 2: compute `measureProb` on `{w | w ∘ regK = y}` = `‖φ_y‖²` where `φ_y : Qubits n`
  let φy : Qubits n :=
    (((2 ^ p : ℝ)⁻¹ : ℝ) : ℂ) •
      ∑ k : Fin p → Bool,
        Complex.exp (-(2 * π * Complex.I * ((BitString.equivFin p y : ℕ) : ℂ) *
          ((BitString.equivFin p k : ℕ) : ℂ) / ((2 ^ p : ℕ) : ℂ))) •
        ((Q ^ (BitString.equivFin p k : ℕ)) ψ₀)
  have hprob_eq_norm_sq :
      measureProb (Circuit.run (countCircuit ctrlSfAt) (zeroBits W))
        (univ.filter fun w ↦ w ∘ regK = y) = ‖φy‖ ^ 2 := by
    rw [hstate, measureProb, EuclideanSpace.norm_sq_eq]
    let pack : (Fin n → Bool) → (Fin W → Bool) := fun z ↦ glue regK y (glue regX z (zeroBits W))
    have hpack_K (z : Fin n → Bool) : pack z ∘ regK = y := glue_comp regK y _
    have hpack_X (z : Fin n → Bool) : pack z ∘ regX = z := by
      ext i
      change glue regK y (glue regX z (zeroBits W)) (regX i) = z i
      rw [glue_of_not regK _ _ (fun r h ↦ hKX r i h), glue_apply_emb]
    let offZero : (Fin W → Bool) → Prop :=
      fun w ↦ ∀ j, (∀ r, regK r ≠ j) → (∀ i, regX i ≠ j) → w j = false
    have hcoord (w : Fin W → Bool) (hwK : w ∘ regK = y) :
        ((((Real.sqrt (2 ^ p))⁻¹ : ℝ) : ℂ) •
          ∑ k : Fin p → Bool, ∑ z : Fin n → Bool,
            ((Q ^ (BitString.equivFin p k : ℕ)) ψ₀).ofLp z •
              embedKet regK (glue regX z (zeroBits W))
                (Circuit.eval (invQftCircuit p) (ket k))).ofLp w =
        if offZero w then φy.ofLp (w ∘ regX) else 0 := by
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply,
        embedKet_apply, smul_eq_mul]
      by_cases hoff : offZero w
      · simp only [hoff, ↓reduceIte]
        have hinner (k : Fin p → Bool) :
            (∑ z : Fin n → Bool,
              ((Q ^ (BitString.equivFin p k : ℕ)) ψ₀).ofLp z *
                if AgreeOff regK w (glue regX z (zeroBits W)) then
                  (Circuit.eval (invQftCircuit p) (ket k)).ofLp (w ∘ regK)
                else 0) =
            ((Q ^ (BitString.equivFin p k : ℕ)) ψ₀).ofLp (w ∘ regX) *
              (Circuit.eval (invQftCircuit p) (ket k)).ofLp y := by
          rw [sum_eq_single (w ∘ regX)]
          · have hAg : AgreeOff regK w (glue regX (w ∘ regX) (zeroBits W)) := by
              intro j hjK
              by_cases hjX : ∃ i, regX i = j
              · obtain ⟨i, rfl⟩ := hjX; simp [glue_apply_emb]
              · rw [glue_of_not regX _ _ (forall_not_of_not_exists hjX)]
                exact hoff j hjK (forall_not_of_not_exists hjX)
            simp only [hAg, ↓reduceIte, hwK]
          · intro z _ hz
            have hnot : ¬AgreeOff regK w (glue regX z (zeroBits W)) := fun hAg ↦
              hz (funext fun i ↦ by
                have := hAg (regX i) (fun r h ↦ hKX r i h)
                simpa [glue_apply_emb] using this.symm)
            simp only [hnot, ↓reduceIte, mul_zero]
          · intro h; exact absurd (mem_univ _) h
        simp_rw [hinner, eval_invQftCircuit_ket_apply]
        simp only [φy, WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, div_eq_mul_inv]
        have hsq : (((Real.sqrt (2 ^ p))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (2 ^ p) : ℝ) : ℂ)⁻¹ =
            (((2 ^ p : ℝ)⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
            Real.mul_self_sqrt (by positivity)]
        rw [← hsq, mul_sum, mul_assoc, mul_sum]
        refine sum_congr rfl fun k _ ↦ by ring
      · simp only [hoff, ↓reduceIte]
        refine mul_eq_zero_of_right _ (sum_eq_zero fun k _ ↦ sum_eq_zero fun z _ ↦ ?_)
        have hnot : ¬AgreeOff regK w (glue regX z (zeroBits W)) := fun hAg ↦
          hoff fun j hjK hjX ↦ by
            have := hAg j hjK
            rwa [glue_of_not regX z (zeroBits W) hjX] at this
        simp only [hnot, ↓reduceIte, mul_zero]
    classical
    have hfilt :
        ∑ w ∈ univ.filter (fun w : Fin W → Bool ↦ w ∘ regK = y),
          ‖((((Real.sqrt (2 ^ p))⁻¹ : ℝ) : ℂ) •
            ∑ k : Fin p → Bool, ∑ z : Fin n → Bool,
              ((Q ^ (BitString.equivFin p k : ℕ)) ψ₀).ofLp z •
                embedKet regK (glue regX z (zeroBits W))
                  (Circuit.eval (invQftCircuit p) (ket k))).ofLp w‖ ^ 2 =
        ∑ w ∈ (univ.filter fun w : Fin W → Bool ↦ w ∘ regK = y).filter offZero,
          ‖φy.ofLp (w ∘ regX)‖ ^ 2 := by
      conv_rhs => rw [sum_filter]
      refine sum_congr rfl fun w hw ↦ ?_
      rw [hcoord w (mem_filter.mp hw).2]
      change ‖if offZero w then φy.ofLp (w ∘ regX) else 0‖ ^ 2 =
        if offZero w then ‖φy.ofLp (w ∘ regX)‖ ^ 2 else 0
      by_cases hoff : offZero w <;>
        simp only [hoff, ↓reduceIte, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    rw [hfilt]
    symm
    refine sum_nbij' pack (fun w ↦ w ∘ regX) ?_ (fun _ _ ↦ mem_univ _) (fun z _ ↦ hpack_X z) ?_ ?_
    · intro z _
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpack_K z⟩, fun j hjK hjX ↦ ?_⟩
      dsimp only [pack]
      rw [glue_of_not regK _ _ hjK, glue_of_not regX _ _ hjX]; rfl
    · intro w hw
      have hwK : w ∘ regK = y := (mem_filter.mp (mem_filter.mp hw).1).2
      have hw0 : offZero w := (mem_filter.mp hw).2
      ext j
      by_cases hjK : ∃ r, regK r = j
      · obtain ⟨r, rfl⟩ := hjK; simp [pack, glue_apply_emb, ← hwK]
      · dsimp only [pack]
        rw [glue_of_not regK _ _ (forall_not_of_not_exists hjK)]
        by_cases hjX : ∃ i, regX i = j
        · obtain ⟨i, rfl⟩ := hjX; simp [glue_apply_emb]
        · rw [glue_of_not regX _ _ (forall_not_of_not_exists hjX)]
          exact (hw0 j (forall_not_of_not_exists hjK) (forall_not_of_not_exists hjX)).symm
    · intro z _; rw [hpack_X]
  -- Step 3: evaluate `‖φy‖²` via spectral decomposition of `Q`
  rw [hprob_eq_norm_sq]
  have hφy_range :
      φy = (((2 ^ p : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ j ∈ range (2 ^ p),
          Complex.exp (-(2 * π * Complex.I * ((BitString.equivFin p y : ℕ) : ℂ) *
            (j : ℂ) / ((2 ^ p : ℕ) : ℂ))) • ((Q ^ j) ψ₀) := by
    dsimp only [φy]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv (BitString.equivFin p) _ _ (fun _ ↦ rfl)
  rw [hφy_range]
  set yVal : ℕ := (BitString.equivFin p y).val
  set M' : ℕ := 2 ^ p
  have hM'_pos : (0 : ℝ) < M' := by positivity
  have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have ht_le : t ≤ 2 ^ n := by
    calc t ≤ (univ : Finset (Fin n → Bool)).card := card_le_univ _
      _ = 2 ^ n := by simp
  have hψ0_norm : ‖ψ₀‖ = 1 := by rw [A.eval.norm_map, norm_ket]
  have hM'r : (M' : ℝ) = (2 ^ p : ℝ) := by simp [M']
  rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
  · -- Case `t = 0`: `θ = 0`, `Q^j ψ₀ = ψ₀`
    have ha0 : measureProb ψ₀ (goodSet f) = 0 := by rw [ha_eq, ht0]; simp
    have hθ0 : θ = 0 := by simp [θ, ht0, searchAngle_zero]
    have hQ : ∀ j, (Q ^ j) ψ₀ = ψ₀ := fun j ↦ iter_amplitudeAmpOp_of_zero _ f ha0 j
    simp_rw [hQ, ← sum_smul, smul_smul, norm_smul, hψ0_norm, mul_one]
    have hdir : dirichletSq M' (0 / π - (yVal : ℝ) / (M' : ℝ)) =
        ‖(((M' : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ j ∈ range M',
            Complex.exp (-(2 * π * Complex.I * (yVal : ℂ) * (j : ℂ) / (M' : ℂ)))‖ ^ 2 := by
      unfold dirichletSq
      rw [div_eq_inv_mul]
      congr 3
      · push_cast; rfl
      · refine sum_congr rfl fun j _ ↦ congrArg Complex.exp ?_
        push_cast; field_simp; ring
    rw [hθ0, zero_div, neg_zero, ← hM'r, show (0 : ℝ) - (yVal : ℝ) / (M' : ℝ) =
      0 / π - (yVal : ℝ) / (M' : ℝ) by rw [zero_div], hdir]
    ring
  · rcases lt_or_eq_of_le ht_le with ht_lt | ht_full
    · -- Case `0 < t < 2^n`: orthonormal eigenbasis `v₊, v₋`
      have ha_pos : 0 < measureProb ψ₀ (goodSet f) := by rw [ha_eq]; positivity
      have ha_lt1 : measureProb ψ₀ (goodSet f) < 1 := by
        rw [ha_eq, div_lt_one (by positivity)]; exact_mod_cast ht_lt
      let u₁ : Qubits n := (((Real.sqrt (measureProb ψ₀ (goodSet f)))⁻¹ : ℝ) : ℂ) • goodProj f ψ₀
      let u₀ : Qubits n :=
        (((Real.sqrt (1 - measureProb ψ₀ (goodSet f)))⁻¹ : ℝ) : ℂ) • badProj f ψ₀
      have hu1_norm : ‖u₁‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hn : ‖goodProj f ψ₀‖ = Real.sqrt (measureProb ψ₀ (goodSet f)) := by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_goodProj]
        rw [hn, inv_mul_cancel₀ (Real.sqrt_pos.mpr ha_pos).ne']
      have hu0_norm : ‖u₀‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hn : ‖badProj f ψ₀‖ = Real.sqrt (1 - measureProb ψ₀ (goodSet f)) := by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_badProj, hψ0_norm, one_pow]
        rw [hn, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne']
      have hu_orth : inner ℂ u₁ u₀ = 0 := by
        dsimp only [u₁, u₀]
        rw [inner_smul_left, inner_smul_right, inner_goodProj_badProj, mul_zero, mul_zero]
      let vPlus : Qubits n := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (u₀ + Complex.I • u₁)
      let vMinus : Qubits n := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (u₀ - Complex.I • u₁)
      have hv_norm_plus : ‖vPlus‖ ^ 2 = 1 := by
        have h : inner ℂ vPlus vPlus = (1 : ℂ) := by
          simp only [vPlus, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
            hu_orth, show inner ℂ u₀ u₁ = 0 by rw [← inner_conj_symm, hu_orth, map_zero]]
          rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu0_norm, hu1_norm]
          simp only [Complex.conj_ofReal, Complex.conj_I, RCLike.ofReal_one, one_pow]
          have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
            rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
          linear_combination (2 : ℂ) * h2 - ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) * Complex.I_sq
        rw [inner_self_eq_norm_sq_to_K] at h
        exact Complex.ofReal_inj.mp (by simpa using h)
      have hv_norm_minus : ‖vMinus‖ ^ 2 = 1 := by
        have h : inner ℂ vMinus vMinus = (1 : ℂ) := by
          simp only [vMinus, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
            hu_orth, show inner ℂ u₀ u₁ = 0 by rw [← inner_conj_symm, hu_orth, map_zero]]
          rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu0_norm, hu1_norm]
          simp only [Complex.conj_ofReal, Complex.conj_I, RCLike.ofReal_one, one_pow]
          have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
            rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
          linear_combination (2 : ℂ) * h2 - ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) * Complex.I_sq
        rw [inner_self_eq_norm_sq_to_K] at h
        exact Complex.ofReal_inj.mp (by simpa using h)
      have hv_orth : inner ℂ vPlus vMinus = 0 := by
        simp only [vPlus, vMinus, inner_smul_left, inner_smul_right, inner_add_left,
          inner_sub_right, hu_orth,
          show inner ℂ u₀ u₁ = 0 by rw [← inner_conj_symm, hu_orth, map_zero]]
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu0_norm, hu1_norm]
        simp only [Complex.conj_ofReal, Complex.conj_I, RCLike.ofReal_one, one_pow]
        linear_combination ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) * Complex.I_sq
      have hQ_decomp (j : ℕ) :
          (Q ^ j) ψ₀ =
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((2 * (j : ℝ) + 1) * θ : ℝ))) • vMinus +
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              Complex.exp (-(Complex.I * ((2 * (j : ℝ) + 1) * θ : ℝ)))) • vPlus := by
        rw [iter_amplitudeAmpOp_of_pos_lt_one (Circuit.eval A) f ha_pos ha_lt1 j, hθ_eq]
        have h1 : ((Real.sin ((2 * (j : ℝ) + 1) * θ) /
            Real.sqrt (measureProb ψ₀ (goodSet f)) : ℝ) : ℂ) • goodProj f ψ₀ =
            (Real.sin ((2 * (j : ℝ) + 1) * θ) : ℂ) • u₁ := by
          simp only [u₁, smul_smul, div_eq_mul_inv, Complex.ofReal_mul]
        have h0 : ((Real.cos ((2 * (j : ℝ) + 1) * θ) /
            Real.sqrt (1 - measureProb ψ₀ (goodSet f)) : ℝ) : ℂ) • badProj f ψ₀ =
            (Real.cos ((2 * (j : ℝ) + 1) * θ) : ℂ) • u₀ := by
          simp only [u₀, smul_smul, div_eq_mul_inv, Complex.ofReal_mul]
        rw [h1, h0]
        set φ : ℝ := (2 * (j : ℝ) + 1) * θ
        have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
        have hcos : (Real.cos φ : ℂ) =
            2⁻¹ * (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-(Complex.I * (φ : ℂ)))) := by
          rw [Complex.ofReal_cos, Complex.cos, mul_comm Complex.I (φ : ℂ),
            show -((φ : ℂ) * Complex.I) = -(φ : ℂ) * Complex.I by ring]
          ring
        have hsin : (Real.sin φ : ℂ) =
            2⁻¹ * (-Complex.I * Complex.exp (Complex.I * (φ : ℂ)) +
              Complex.I * Complex.exp (-(Complex.I * (φ : ℂ)))) := by
          rw [Complex.ofReal_sin, Complex.sin, mul_comm Complex.I (φ : ℂ),
            show -((φ : ℂ) * Complex.I) = -(φ : ℂ) * Complex.I by ring]
          ring
        have hmul (z : ℂ) :
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (z * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 2⁻¹ * z := by
          linear_combination z * h2
        have hmulI (z : ℂ) :
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (z * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I)) =
              2⁻¹ * Complex.I * z := by
          linear_combination (z * Complex.I) * h2
        simp only [vMinus, vPlus, smul_smul, smul_sub, smul_add, mul_assoc]
        rw [hmul, hmul, hmulI, hmulI, hcos, hsin]
        module
      -- Pull sums into coefficients of `vMinus` and `vPlus`
      let cMinus : ℂ :=
        (((M' : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ)) *
          ∑ j ∈ range M', Complex.exp (2 * π * Complex.I * (j : ℂ) *
            ((θ / π - (yVal : ℝ) / (M' : ℝ) : ℝ) : ℂ))
      let cPlus : ℂ :=
        (((M' : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (θ : ℂ))) *
          ∑ j ∈ range M', Complex.exp (2 * π * Complex.I * (j : ℂ) *
            ((-(θ / π) - (yVal : ℝ) / (M' : ℝ) : ℝ) : ℂ))
      have hlin :
          (((M' : ℝ)⁻¹ : ℝ) : ℂ) •
            ∑ j ∈ range M',
              Complex.exp (-(2 * π * Complex.I * (yVal : ℂ) * (j : ℂ) / (M' : ℂ))) •
                ((Q ^ j) ψ₀) =
          cMinus • vMinus + cPlus • vPlus := by
        simp_rw [hQ_decomp, smul_add, sum_add_distrib, smul_add, smul_smul, ← sum_smul, smul_smul]
        congr 1
        · congr 1
          simp only [cMinus, mul_sum, mul_assoc]
          refine sum_congr rfl fun j _ ↦ ?_
          congr 1
          rw [mul_left_comm]
          congr 1
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          push_cast; field_simp [hpi0, (Nat.cast_pos.mpr (Nat.pow_pos (by decide) : 0 < M')).ne']
          ring
        · congr 1
          simp only [cPlus, mul_sum, mul_assoc]
          refine sum_congr rfl fun j _ ↦ ?_
          congr 1
          rw [mul_left_comm]
          congr 1
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          push_cast; field_simp [hpi0, (Nat.cast_pos.mpr (Nat.pow_pos (by decide) : 0 < M')).ne']
          ring
      rw [← hM'r, hlin]
      have hpyth : ‖cMinus • vMinus + cPlus • vPlus‖ ^ 2 = ‖cMinus‖ ^ 2 + ‖cPlus‖ ^ 2 := by
        have horth' : inner ℂ (cMinus • vMinus) (cPlus • vPlus) = 0 := by
          rw [inner_smul_left, inner_smul_right,
            show inner ℂ vMinus vPlus = 0 by rw [← inner_conj_symm, hv_orth, map_zero],
            mul_zero, mul_zero]
        rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth', ← sq, ← sq,
          norm_smul cMinus vMinus, norm_smul cPlus vPlus, mul_pow, mul_pow,
          hv_norm_minus, hv_norm_plus, mul_one, mul_one]
      rw [hpyth]
      have hnorm_e (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hnorm_eneg (r : ℝ) : ‖Complex.exp (-(Complex.I * (r : ℂ)))‖ = 1 := by
        rw [show -(Complex.I * (r : ℂ)) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hcM : ‖cMinus‖ ^ 2 =
          (1 / 2 : ℝ) * dirichletSq M' (θ / π - (yVal : ℝ) / (M' : ℝ)) := by
        simp only [cMinus, dirichletSq, norm_mul, mul_pow, hnorm_e, mul_one,
          norm_div, Complex.norm_natCast, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      have hcP : ‖cPlus‖ ^ 2 =
          (1 / 2 : ℝ) * dirichletSq M' (-(θ / π) - (yVal : ℝ) / (M' : ℝ)) := by
        simp only [cPlus, dirichletSq, norm_mul, mul_pow, hnorm_eneg, mul_one,
          norm_div, Complex.norm_natCast, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [hcM, hcP, hM'r]
    · -- Case `t = 2^n`: `θ = π / 2`, `Q^j ψ₀ = (-1)^j ψ₀`
      have ha1 : measureProb ψ₀ (goodSet f) = 1 := by
        rw [ha_eq, ht_full, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
      have hθpi : θ = π / 2 := by
        simp only [θ, ht_full]
        exact searchAngle_self (Nat.pow_pos (by decide))
      have hQ : ∀ j, (Q ^ j) ψ₀ = ((-1 : ℂ) ^ j) • ψ₀ := fun j ↦
        iter_amplitudeAmpOp_of_one _ f ha1 j
      simp_rw [hQ, smul_smul, ← sum_smul, smul_smul, norm_smul, hψ0_norm, mul_one]
      have hneg1 (j : ℕ) : (-1 : ℂ) ^ j = Complex.exp (π * Complex.I * (j : ℂ)) := by
        rw [show π * Complex.I * (j : ℂ) = (j : ℂ) * (π * Complex.I) by ring,
          Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      have hneg1' (j : ℕ) : (-1 : ℂ) ^ j = Complex.exp (-(π * Complex.I * (j : ℂ))) := by
        rw [show -(π * Complex.I * (j : ℂ)) = (j : ℂ) * (-(π * Complex.I)) by ring,
          Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      have hdir1 :
          dirichletSq M' (θ / π - (yVal : ℝ) / (M' : ℝ)) =
          ‖(((M' : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ j ∈ range M',
              Complex.exp (-(2 * π * Complex.I * (yVal : ℂ) * (j : ℂ) / (M' : ℂ))) *
                (-1 : ℂ) ^ j‖ ^ 2 := by
        unfold dirichletSq
        rw [div_eq_inv_mul]
        congr 3
        · push_cast; rfl
        · refine sum_congr rfl fun j _ ↦ ?_
          rw [hneg1 j, ← Complex.exp_add]
          congr 1
          rw [hθpi]; push_cast
          field_simp [hpi0, (Nat.cast_pos.mpr (Nat.pow_pos (by decide) : 0 < M')).ne']
          ring
      have hdir2 :
          dirichletSq M' (-(θ / π) - (yVal : ℝ) / (M' : ℝ)) =
          ‖(((M' : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ j ∈ range M',
              Complex.exp (-(2 * π * Complex.I * (yVal : ℂ) * (j : ℂ) / (M' : ℂ))) *
                (-1 : ℂ) ^ j‖ ^ 2 := by
        unfold dirichletSq
        rw [div_eq_inv_mul]
        congr 3
        · push_cast; rfl
        · refine sum_congr rfl fun j _ ↦ ?_
          rw [hneg1' j, ← Complex.exp_add]
          congr 1
          rw [hθpi]; push_cast
          field_simp [hpi0, (Nat.cast_pos.mpr (Nat.pow_pos (by decide) : 0 < M')).ne']
          ring
      rw [← hM'r, hdir1, hdir2]; ring

/-- Main accuracy theorem for `countCircuit`: for every `k ≥ 2`, the measured outcome `y` on
`trialRegK` produces `countEstimate (2^n) (2^p) (equivFin p y)` within
`2πk √(t(2^n - t)) / 2^p + π²k² 2^n / (2^p)²` of `t = |f⁻¹(1)|` with probability strictly
greater than `1 - 1 / (2 * (k - 1))`. -/
theorem measureProb_countCircuit_good {p n ancF k : ℕ} (hk : 2 ≤ k)
    (f : (Fin n → Bool) → Bool)
    (ctrlSfAt : Fin p → Circuit (countWidth p n ancF))
    (hSf : ∀ (r : Fin p) (j : Fin p → Bool) (z : Fin n → Bool),
      Circuit.eval (ctrlSfAt r)
        (ket (glue (trialRegA p n ancF) z
          (glue (trialRegK p n ancF) j (zeroBits (countWidth p n ancF))))) =
      (if j r && f z then (-1 : ℂ) else 1) •
        ket (glue (trialRegA p n ancF) z
          (glue (trialRegK p n ancF) j (zeroBits (countWidth p n ancF))))) :
    let t := (goodSet f).card
    let N := 2 ^ n
    let M' := 2 ^ p
    1 - 1 / (2 * ((k : ℝ) - 1)) <
      measureProb (Circuit.run (countCircuit ctrlSfAt) (zeroBits (countWidth p n ancF)))
        (univ.filter fun w ↦
          |countEstimate N M' (BitString.equivFin p (w ∘ trialRegK p n ancF)) - (t : ℝ)| ≤
            2 * π * (k : ℝ) * Real.sqrt ((t : ℝ) * ((N : ℝ) - (t : ℝ))) / (M' : ℝ) +
              π ^ 2 * (k : ℝ) ^ 2 * (N : ℝ) / (M' : ℝ) ^ 2) := by
  intro t N M'
  let W := countWidth p n ancF
  let regK := trialRegK p n ancF
  let ψ := Circuit.run (countCircuit ctrlSfAt) (zeroBits W)
  let goodY : Finset (Fin p → Bool) := univ.filter fun y ↦
    |countEstimate N M' (BitString.equivFin p y) - (t : ℝ)| ≤
      2 * π * (k : ℝ) * Real.sqrt ((t : ℝ) * ((N : ℝ) - (t : ℝ))) / (M' : ℝ) +
        π ^ 2 * (k : ℝ) ^ 2 * (N : ℝ) / (M' : ℝ) ^ 2
  have hpart :
      measureProb ψ (univ.filter fun w ↦ w ∘ regK ∈ goodY) =
        ∑ y ∈ goodY, measureProb ψ (univ.filter fun w ↦ w ∘ regK = y) := by
    simp only [measureProb]
    rw [← sum_biUnion]
    · congr 1; ext w; simp
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro w _ h1 h2; exact hne (h1.symm.trans h2)
  have hcompl_part :
      measureProb ψ (univ.filter fun w ↦ w ∘ regK ∈ goodYᶜ) =
        ∑ y ∈ goodYᶜ, measureProb ψ (univ.filter fun w ↦ w ∘ regK = y) := by
    simp only [measureProb]
    rw [← sum_biUnion]
    · congr 1; ext w; simp
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro w _ h1 h2; exact hne (h1.symm.trans h2)
  have hcompl :
      measureProb ψ (univ.filter fun w ↦ w ∘ regK ∈ goodY) =
        1 - measureProb ψ (univ.filter fun w ↦ w ∘ regK ∈ goodYᶜ) := by
    have hc := measureProb_compl ψ (univ.filter fun w ↦ w ∘ regK ∈ goodY)
    rw [Circuit.norm_run, one_pow] at hc
    have hset : (univ.filter fun w : Fin W → Bool ↦ w ∘ regK ∈ goodY)ᶜ =
        univ.filter fun w : Fin W → Bool ↦ w ∘ regK ∈ goodYᶜ := by ext w; simp
    rw [hset] at hc; linarith
  have hbad_lt :
      measureProb ψ (univ.filter fun w ↦ w ∘ regK ∈ goodYᶜ) < 1 / (2 * ((k : ℝ) - 1)) := by
    rw [hcompl_part]
    have hout (y : Fin p → Bool) :
        measureProb ψ (univ.filter fun w ↦ w ∘ regK = y) =
          (1 / 2 : ℝ) * dirichletSq M'
            (searchAngle N t / π - (BitString.equivFin p y : ℕ) / (M' : ℝ)) +
          (1 / 2 : ℝ) * dirichletSq M'
            (-(searchAngle N t / π) - (BitString.equivFin p y : ℕ) / (M' : ℝ)) := by
      simpa [M', N, W, regK, ψ] using measureProb_countCircuit_outcome f ctrlSfAt hSf y
    simp_rw [hout]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    set θ := searchAngle N t
    have hM'_pos : 0 < M' := Nat.pow_pos (by decide)
    have hN_pos : 0 < N := Nat.pow_pos (by decide)
    have ht_le : t ≤ N := by
      calc t ≤ (univ : Finset (Fin n → Bool)).card := card_le_univ _
        _ = N := by simp [N]
    let badFin1 : Finset (Fin M') :=
      univ.filter fun y : Fin M' ↦ (k : ℝ) < (M' : ℝ) * circDist ((y : ℝ) / M' - θ / π)
    let badFin2 : Finset (Fin M') :=
      univ.filter fun y : Fin M' ↦ (k : ℝ) < (M' : ℝ) * circDist ((y : ℝ) / M' - (-(θ / π)))
    have hsub1 : goodYᶜ.image (BitString.equivFin p) ⊆ badFin1 := by
      intro y hy
      obtain ⟨yBits, hyBits, rfl⟩ := mem_image.mp hy
      rw [mem_compl] at hyBits
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hle
      exact hyBits (mem_filter.mpr ⟨mem_univ _,
        abs_countEstimate_sub_le hN_pos hM'_pos ht_le (Or.inl (not_lt.mp hle))⟩)
    have hsub2 : goodYᶜ.image (BitString.equivFin p) ⊆ badFin2 := by
      intro y hy
      obtain ⟨yBits, hyBits, rfl⟩ := mem_image.mp hy
      rw [mem_compl] at hyBits
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hle
      have hle' : (M' : ℝ) * circDist ((BitString.equivFin p yBits : ℝ) / M' + θ / π) ≤ k := by
        simpa [sub_neg_eq_add] using not_lt.mp hle
      exact hyBits (mem_filter.mpr ⟨mem_univ _,
        abs_countEstimate_sub_le hN_pos hM'_pos ht_le (Or.inr hle')⟩)
    have hsum1 :
        ∑ y ∈ goodYᶜ, dirichletSq M' (θ / π - (BitString.equivFin p y : ℕ) / (M' : ℝ)) <
          1 / (2 * ((k : ℝ) - 1)) := by
      have himg :
          ∑ y ∈ goodYᶜ, dirichletSq M' (θ / π - (BitString.equivFin p y : ℕ) / (M' : ℝ)) =
          ∑ y ∈ goodYᶜ.image (BitString.equivFin p),
            dirichletSq M' (θ / π - (y : ℝ) / (M' : ℝ)) := by
        rw [sum_image (fun _ _ _ _ h ↦ (BitString.equivFin p).injective h)]
      rw [himg]
      exact lt_of_le_of_lt
        (sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ by unfold dirichletSq; positivity)
        (sum_dirichletSq_tail_lt hM'_pos hk (θ / π))
    have hsum2 :
        ∑ y ∈ goodYᶜ, dirichletSq M' (-(θ / π) - (BitString.equivFin p y : ℕ) / (M' : ℝ)) <
          1 / (2 * ((k : ℝ) - 1)) := by
      have himg :
          ∑ y ∈ goodYᶜ, dirichletSq M' (-(θ / π) - (BitString.equivFin p y : ℕ) / (M' : ℝ)) =
          ∑ y ∈ goodYᶜ.image (BitString.equivFin p),
            dirichletSq M' (-(θ / π) - (y : ℝ) / (M' : ℝ)) := by
        rw [sum_image (fun _ _ _ _ h ↦ (BitString.equivFin p).injective h)]
      rw [himg]
      exact lt_of_le_of_lt
        (sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ by unfold dirichletSq; positivity)
        (sum_dirichletSq_tail_lt hM'_pos hk (-(θ / π)))
    linarith
  have heq_set :
      (univ.filter fun w : Fin W → Bool ↦ w ∘ regK ∈ goodY) =
      univ.filter fun w : Fin W → Bool ↦
        |countEstimate N M' (BitString.equivFin p (w ∘ regK)) - (t : ℝ)| ≤
          2 * π * (k : ℝ) * Real.sqrt ((t : ℝ) * ((N : ℝ) - (t : ℝ))) / (M' : ℝ) +
            π ^ 2 * (k : ℝ) ^ 2 * (N : ℝ) / (M' : ℝ) ^ 2 := by
    ext w; simp [goodY]
  rw [← heq_set, hcompl]
  linarith

/-! ### Theorem `thm:qae_counting` (`main.tex:422-437`) -/

/-- Controlled phase oracle for a Boolean function `f : (Fin n → Bool) → Bool` via `xorQuery`. -/
noncomputable def countCtrlSfXor (p n : ℕ) (f : (Fin n → Bool) → Bool) (r : Fin p) :
    Circuit (countWidth p n 1) :=
  ctrlSchiOfXor f (trialRegK p n 1 r) (trialRegA p n 1) (trialRegAncChi p n 1 0)
    (by intro h; have := congrArg Fin.val h; simp at this; omega)
    (fun i h ↦ by have := congrArg Fin.val h; simp at this; omega)

/-- Quantum counting circuit `Count(f, M)` for a coherent XOR oracle `f : (Fin n → Bool) → Bool`,
using `M' = nextPow2 M` phase steps plus 2 canceling pad queries (so query count is exactly
`2 * M' ∈ [2M, 4M] = Θ(M)` for every `M ≥ 1`). -/
noncomputable def countCircuitOfXor (n : ℕ) (f : (Fin n → Bool) → Bool) (M : ℕ) :
    Circuit (countWidth (nextPow2Exp M) n 1) :=
  let p := nextPow2Exp M
  let eQ : Fin (n + 1) ↪ Fin (countWidth p n 1) :=
    appendEmb (trialRegA p n 1) (wire1 (trialRegAncChi p n 1 0))
      (fun i _ h ↦ by have := congrArg Fin.val h; simp at this; omega)
  let H : (Fin n → Bool) → Fin 1 → Bool := fun x _ ↦ f x
  countCircuit (countCtrlSfXor p n f) ++ [xorQuery H eQ, xorQuery H eQ]

private noncomputable def countOpsOfXor (n : ℕ) (f : (Fin n → Bool) → Bool) (M : ℕ) :
    List (QueryOp (countWidth (nextPow2Exp M) n 1) QSearchOp) :=
  let p := nextPow2Exp M
  let eQ : Fin (n + 1) ↪ Fin (countWidth p n 1) :=
    appendEmb (trialRegA p n 1) (wire1 (trialRegAncChi p n 1 0))
      (fun i _ h ↦ by have := congrArg Fin.val h; simp at this; omega)
  let H : (Fin n → Bool) → Fin 1 → Bool := fun x _ ↦ f x
  qsearchTrialOps (QueryOp.ofElemCircuit (uniformCircuit n)) QSearchOp.inv
    (fun r ↦ ctrlSchiOfXorOps f (trialRegK p n 1 r) (trialRegA p n 1) (trialRegAncChi p n 1 0)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)
      (fun i h ↦ by have := congrArg Fin.val h; simp at this; omega)) ++
    QueryOp.ofElemCircuit ((invQftCircuit p).mapWires (trialRegK p n 1)) ++
    [.call .queryChi [xorQuery H eQ], .call .queryChi [xorQuery H eQ]]

/-- **Theorem `thm:qae_counting` (Quantum Counting, Brassard et al. 2002; `main.tex:422-437`)**:
Given `n : ℕ`, `N = 2^n`, positive integers `M ≥ 1` and `k > 1`, and a Boolean function
`f : (Fin n → Bool) → Bool` accessed via coherent XOR oracle, `countCircuitOfXor n f M`
outputs an estimate `t' = countEstimate N (nextPow2 M) y` to `t = |f⁻¹(1)|` satisfying
`|t' - t| ≤ 2πk √(t(N - t)) / M + π²k² N / M²` with probability strictly greater than
`1 - 1 / (2(k - 1))`, using `2 * nextPow2 M ∈ [2M, 4M] = Θ(M)` oracle queries to `f` and
`O(M n + log² M)` total circuit size. -/
theorem quantumCounting {n M k : ℕ} (hM : 1 ≤ M) (hk : 2 ≤ k)
    (f : (Fin n → Bool) → Bool) :
    let p := nextPow2Exp M
    let N := 2 ^ n
    let M' := nextPow2 M
    let t := (goodSet f).card
    let C := countCircuitOfXor n f M
    -- (1) Accuracy guarantee with probability strictly greater than `1 - 1 / (2 * (k - 1))`
    1 - 1 / (2 * ((k : ℝ) - 1)) <
      measureProb (Circuit.run C (zeroBits (countWidth p n 1)))
        (univ.filter fun w ↦
          |countEstimate N M' (BitString.equivFin p (w ∘ trialRegK p n 1)) - (t : ℝ)| ≤
            2 * π * (k : ℝ) * Real.sqrt ((t : ℝ) * ((N : ℝ) - (t : ℝ))) / (M : ℝ) +
              π ^ 2 * (k : ℝ) ^ 2 * (N : ℝ) / (M : ℝ) ^ 2) ∧
    -- (2) Exact `Θ(M)` oracle query bound (`2 * M ≤ 2 * M' ≤ 4 * M`) wired to `C`
    ((2 * M ≤ 2 * M' ∧ 2 * M' ≤ 4 * M) ∧
      ∃ ops : List (QueryOp (countWidth p n 1) QSearchOp),
        QueryOp.toCircuit ops = C ∧
        QueryOp.AllElemOver ElementaryGateSet ops ∧
        QueryOp.AllCallsSat (fun tag sub ↦
          tag = .queryChi ∧ IsXorQueryCall (fun x (_ : Fin 1) ↦ f x) sub) ops ∧
        QueryOp.callCount .queryChi ops = 2 * M') ∧
    -- (3) Circuit size bound `O(M * n + log² M)`
    C.length ≤ 2 * M * (6 * n + 5) + p ^ 2 + 2 * p + n + 2 := by
  intro p N M' t C
  have hSf : ∀ (r : Fin p) (j : Fin p → Bool) (z : Fin n → Bool),
      Circuit.eval (countCtrlSfXor p n f r)
        (ket (glue (trialRegA p n 1) z
          (glue (trialRegK p n 1) j (zeroBits (countWidth p n 1))))) =
      (if j r && f z then (-1 : ℂ) else 1) •
        ket (glue (trialRegA p n 1) z
          (glue (trialRegK p n 1) j (zeroBits (countWidth p n 1)))) := by
    intro r j z
    have hrc (i : Fin n) : trialRegA p n 1 i ≠ trialRegK p n 1 r := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hanc : glue (trialRegA p n 1) z (glue (trialRegK p n 1) j (zeroBits (countWidth p n 1)))
        (trialRegAncChi p n 1 0) = false := by
      rw [glue_of_not _ _ _ (fun i h ↦ by
          have := congrArg Fin.val h; simp at this; omega),
        glue_of_not _ _ _ (fun i h ↦ by
          have := congrArg Fin.val h; simp at this; omega)]
      rfl
    have hctrl : glue (trialRegA p n 1) z (glue (trialRegK p n 1) j (zeroBits (countWidth p n 1)))
        (trialRegK p n 1 r) = j r := by
      rw [glue_of_not _ _ _ hrc, glue_apply_emb]
    rw [countCtrlSfXor, eval_ctrlSchiOfXor_ket f _ _ _ _ _ hanc, hctrl, glue_comp]
  have hrun_eq :
      Circuit.run C (zeroBits (countWidth p n 1)) =
        Circuit.run (countCircuit (countCtrlSfXor p n f)) (zeroBits (countWidth p n 1)) := by
    simp only [C, countCircuitOfXor, Circuit.run, Circuit.eval_append, Circuit.eval_cons,
      Circuit.eval_nil, xorQuery_eval_twice]
    rfl
  have hMM' : M ≤ M' := le_nextPow2 M
  have hM'2 : M' ≤ 2 * M := nextPow2_le_two_mul hM
  refine ⟨?_, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
  · rw [hrun_eq]
    have hgood := measureProb_countCircuit_good hk f (countCtrlSfXor p n f) hSf
    refine lt_of_lt_of_le hgood (measureProb_mono _ fun w hw ↦ ?_)
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    change |countEstimate N M' (BitString.equivFin p (w ∘ trialRegK p n 1)) - (t : ℝ)| ≤
      2 * π * (k : ℝ) * Real.sqrt ((t : ℝ) * ((N : ℝ) - (t : ℝ))) / (M' : ℝ) +
        π ^ 2 * (k : ℝ) ^ 2 * (N : ℝ) / (M' : ℝ) ^ 2 at hw
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hM'_ge : (M : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hMM'
    have h1 : 2 * π * (k : ℝ) * Real.sqrt ((t : ℝ) * ((N : ℝ) - (t : ℝ))) / (M' : ℝ) ≤
        2 * π * (k : ℝ) * Real.sqrt ((t : ℝ) * ((N : ℝ) - (t : ℝ))) / (M : ℝ) := by
      gcongr
    have h2 : π ^ 2 * (k : ℝ) ^ 2 * (N : ℝ) / (M' : ℝ) ^ 2 ≤
        π ^ 2 * (k : ℝ) ^ 2 * (N : ℝ) / (M : ℝ) ^ 2 := by
      gcongr
    linarith
  · refine ⟨countOpsOfXor n f M, ?_, ?_, ?_, ?_⟩
    · simp only [countOpsOfXor, C, countCircuitOfXor, countCircuit_eq_append,
        QueryOp.toCircuit_append, QueryOp.toCircuit_ofElemCircuit]
      rw [toCircuit_qsearchTrialOps (QueryOp.toCircuit_ofElemCircuit _) QSearchOp.inv
        (fun r ↦ toCircuit_ctrlSchiOfXorOps f _ _ _ _ _)]
      rfl
    · simp only [countOpsOfXor, QueryOp.allElemOver_append, QueryOp.allElemOver_cons_call,
        QueryOp.allElemOver_nil]
      refine ⟨⟨allElemOver_qsearchTrialOps
          (QueryOp.allElemOver_ofElemCircuit (isOver_uniformCircuit n)) QSearchOp.inv
          (fun r ↦ allElemOver_ctrlSchiOfXorOps f _ _ _ _ _),
        QueryOp.allElemOver_ofElemCircuit (isOver_mapWires (isOver_invQftCircuit p))⟩,
        trivial⟩
    · simp only [countOpsOfXor, QueryOp.allCallsSat_append]
      refine ⟨⟨allCallsSat_qsearchTrialOps (P_A := fun _ _ ↦ False) QSearchOp.inv
          (fun _ _ h ↦ h.elim) (fun _ _ h ↦ h.elim)
          (QueryOp.allCallsSat_ofElemCircuit _ _)
          (fun r ↦ QueryOp.allCallsSat_mono (fun _ _ ⟨ht, hc⟩ ↦ ⟨ht, hc⟩)
            (allCallsSat_ctrlSchiOfXorOps f _ _ _ _ _)),
        QueryOp.allCallsSat_ofElemCircuit _ _⟩,
        ⟨⟨rfl, isXorQueryCall_singleton _ _⟩, ⟨rfl, isXorQueryCall_singleton _ _⟩, trivial⟩⟩
    · rw [QueryOp.callCount_eq_callCountPred]
      simp only [countOpsOfXor, QueryOp.callCountPred_append, QueryOp.callCountPred_ofElemCircuit]
      rw [callCountPred_qsearchTrialOps (fun t ↦ decide (t = .queryChi))
        (QueryOp.ofElemCircuit (uniformCircuit n)) QSearchOp.inv _ (sChi := 2)
        (fun r ↦ callCountPred_ctrlSchiOfXorOps _ f _ _ _ _ _)]
      simp only [QueryOp.callCountPred_ofElemCircuit, zero_add, add_zero,
        QueryOp.callCountPred_cons_call, QueryOp.callCountPred_nil]
      have h1 : 1 ≤ M' := Nat.one_le_two_pow
      change (2 ^ p - 1) * 2 + 2 = 2 * M'
      have hM'def : M' = 2 ^ p := nextPow2_eq_two_pow M
      omega
  · simp only [C, countCircuitOfXor, List.length_append, List.length_cons, List.length_nil]
    have hlen := length_countCircuit_le (countCtrlSfXor p n f) (sF := 3)
      (fun r ↦ length_ctrlSchiOfXor f _ _ _ _ _)
    have hM'sub : 2 ^ p - 1 ≤ 2 * M := by change M' - 1 ≤ 2 * M; omega
    nlinarith

end Papers.arxiv_2510_02399
