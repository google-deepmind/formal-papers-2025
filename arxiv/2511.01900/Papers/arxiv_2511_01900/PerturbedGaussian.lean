module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Boris Zilber (B. Zilber), "Dirac - von Neumann axioms in the setting of Continuous
Model Theory", arXiv:2511.01900, https://arxiv.org/abs/2511.01900. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumberTheory.GaussSum.LandsbergSchaar

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Perturbed Gaussian States and Anharmonic Oscillator (`arXiv:2511.01900`)

This module formalizes the perturbed Gaussian / discrete anharmonic oscillator analysis in
Subsection `\label{beyond}` of Boris Zilber, *Dirac - von Neumann axioms in the setting of
Continuous Model Theory* (`afterDaxioms.tex`, lines 929–996,
`arXiv:2511.01900`) under standard Lean axioms: discrete anharmonic state evaluations, exact
evaluation of the leading quadratic Gauss sum via half-period Landsberg–Schaar reciprocity,
explicit perturbative bounds on the quartic remainder and relative error, and counterexamples
documenting statement discrepancies in the source text.

## Main declarations

- `Papers.arxiv_2511_01900.anharmonicPlanck`,
  `Papers.arxiv_2511_01900.anharmonicCoupling`,
  `Papers.arxiv_2511_01900.anharmonicState`, `Papers.arxiv_2511_01900.anharmonicSum`,
  `Papers.arxiv_2511_01900.gaussianLeadingSum`,
  `Papers.arxiv_2511_01900.anharmonicRemainder`,
  `Papers.arxiv_2511_01900.anharmonicRelError`: discrete anharmonic Planck constant
  $\mathbf{h} = (2\pi H)^{-1}$, coupling $\lambda = n / L$, state $\psi(k)$, global sum, leading
  quadratic Gauss sum, remainder, and relative perturbation error.
- `Papers.arxiv_2511_01900.anharmonicState_eq_continuum`,
  `Papers.arxiv_2511_01900.anharmonicState_neg`:
  continuum rescaling $x = k / \sqrt{n}$ and parity symmetry $\psi(-k) = \psi(k)$.
- `Papers.arxiv_2511_01900.gaussianLeadingSum_eq`: exact evaluation of the unperturbed quadratic
  sum for $n = 2 H M$ via `GaussSum.halfPeriodGaussSum_landsberg_schaar` and
  `GaussSum.conj_halfPeriodGaussSum`.
- `Papers.arxiv_2511_01900.norm_anharmonicRemainder_le`,
  `Papers.arxiv_2511_01900.anharmonicSum_asymptotic_repr`,
  `Papers.arxiv_2511_01900.norm_anharmonicRelError_le`,
  `Papers.arxiv_2511_01900.norm_anharmonicRelError_le_of_ratio_le`: explicit remainder bound and
  asymptotic representation $\Sigma = \sqrt{2\pi \mathbf{h}}\,e^{-\pi i / 4}\,(1 + I(\mathbf{h}))$.
- `Papers.arxiv_2511_01900.not_anharmonicSum_eq_sqrt_two_div`,
  `Papers.arxiv_2511_01900.gaussianLeadingSum_ne_pos_phase`,
  `Papers.arxiv_2511_01900.exists_tendsto_anharmonicPlanck_zero_ratio_atTop`: counterexamples to
  the source folding identity, positive phase $e^{+\pi i / 4}$, and
  $\mathbf{h} \to 0 \iff n/H = O(1)$.

## Source correspondence

`afterDaxioms.tex` (`\label{beyond}`, lines 929–996):
- Lines 936–947: `anharmonicPlanck`, `anharmonicCoupling`, `anharmonicState`,
  `anharmonicState_eq_continuum`.
- Lines 954–958: `anharmonicSum`, `anharmonicState_neg`, `anharmonicSum_sub_two_div_sqrt`,
  `not_anharmonicSum_eq_sqrt_two_div`.
- Lines 969–973: `gaussianLeadingSum`, `anharmonicRemainder`, `gaussianLeadingSum_eq`.
- Lines 975–995: `anharmonicRelError`, `norm_anharmonicRemainder_le`,
  `anharmonicSum_asymptotic_repr`, `norm_anharmonicRelError_le`,
  `norm_anharmonicRelError_le_of_ratio_le`, `gaussianLeadingSum_ne_pos_phase`,
  `exists_tendsto_anharmonicPlanck_zero_ratio_atTop`.

## Formalization Notes

Statement discrepancies in `\label{beyond}` (`afterDaxioms.tex`, lines 929–996):
- Line 936 writes `2\nn` in the denominator of `\psi(k)`, whereas lines 947, 957, 969, 970, 975
  use `\nn` (matching `x = k/\sqrt{n}`, `\lambda = n/L`, `\mathbf{h} = (2\pi H)^{-1}`); similarly
  line 967 (`2\nn`) and the second sum of line 970 (`2\nn`, `H2`) carry stray factors of `2`.
- Line 957 claims `\sqrt{1/n}\sum_{-n/(2H)\le k<n/(2H)} \psi(k) = \sqrt{2/n}\sum_{0\le k<n/(2H)}`,
  pulling `2` under the square root and omitting the boundary/origin difference
  `(\psi(-M) - \psi(0))/\sqrt{n}` (counterexample at `n = 4, H = 1, L = 8` in
  `not_anharmonicSum_eq_sqrt_two_div`).
- Lines 969–970 omit `\sqrt{2\pi}` when writing `\mathbf{h}^{1/2}(T_0(\mathbf{h})+T_\phi)` and
  later reinsert it in line 992; line 985 drops norm bars on `T_\phi(\mathbf{h})` and omits
  factors of `2\pi` and `1/16` (captured explicitly by `(\pi^2/8)(n/H)^{5/2} \lambda \mathbf{h}`).
- Line 988 asserts `\mathbf{h} \to 0 \iff n/H = O(1)`, whereas `\mathbf{h} \to 0` (`H \to \infty`)
  does not bound `n/H` (counterexample `H k = k + 1`, `n k = 2(k + 1)^2` in
  `exists_tendsto_anharmonicPlanck_zero_ratio_atTop`).
- Line 992 writes `e^{+\pi i / 4}` instead of `e^{-\pi i / 4}` (contradicting line 972 and the
  minus sign in `\psi(k)`, refuted in `gaussianLeadingSum_ne_pos_phase`).
-/

@[expose] public section

namespace Papers.arxiv_2511_01900

open Complex Finset Filter
open scoped Real

/-! ### Definitions and basic algebraic identities -/

section Definitions

/-- Discrete Planck parameter $\mathbf{h} := (2 \pi H)^{-1}$ for an asymptotic period
$H \in \mathbb{N}$. -/
noncomputable def anharmonicPlanck (H : ℕ) : ℝ := (2 * π * (H : ℝ))⁻¹

/-- Defining formula for `Papers.arxiv_2511_01900.anharmonicPlanck`. -/
theorem anharmonicPlanck_def (H : ℕ) : anharmonicPlanck H = (2 * π * (H : ℝ))⁻¹ := rfl

/-- Positivity of `Papers.arxiv_2511_01900.anharmonicPlanck` for every
positive integer $H > 0$. -/
theorem anharmonicPlanck_pos {H : ℕ} (hH : 0 < H) : 0 < anharmonicPlanck H := by
  rw [anharmonicPlanck]; positivity

/-- Quartic anharmonic coupling $\lambda := n / L$ for lattice size $n$ and scale $L$. -/
noncomputable def anharmonicCoupling (n L : ℕ) : ℝ := (n : ℝ) / (L : ℝ)

/-- Defining formula for `Papers.arxiv_2511_01900.anharmonicCoupling`. -/
theorem anharmonicCoupling_def (n L : ℕ) : anharmonicCoupling n L = (n : ℝ) / (L : ℝ) := rfl

/-- Nonnegativity of `Papers.arxiv_2511_01900.anharmonicCoupling`. -/
theorem anharmonicCoupling_nonneg (n L : ℕ) : 0 ≤ anharmonicCoupling n L := by
  rw [anharmonicCoupling]; positivity

/-- Discrete perturbed Gaussian (anharmonic oscillator) state
$\psi(k) := \exp(-\pi i H (k^2 + k^4 / L) / n)$. -/
noncomputable def anharmonicState (n H L : ℕ) (k : ℤ) : ℂ :=
  exp (-π * I * (H : ℂ) * ((k : ℂ) ^ 2 + (k : ℂ) ^ 4 / (L : ℂ)) / (n : ℂ))

/-- Defining formula for `Papers.arxiv_2511_01900.anharmonicState`. -/
theorem anharmonicState_def (n H L : ℕ) (k : ℤ) :
    anharmonicState n H L k =
      exp (-π * I * (H : ℂ) * ((k : ℂ) ^ 2 + (k : ℂ) ^ 4 / (L : ℂ)) / (n : ℂ)) := rfl

/-- Evaluation of `Papers.arxiv_2511_01900.anharmonicState` at $k = 0$: $\psi(0) = 1$. -/
@[simp, grind =]
theorem anharmonicState_zero (n H L : ℕ) : anharmonicState n H L 0 = 1 := by
  simp [anharmonicState]

/-- Every value of `Papers.arxiv_2511_01900.anharmonicState` lies on the unit
circle: $\|\psi(k)\| = 1$. -/
@[simp, grind =]
theorem norm_anharmonicState (n H L : ℕ) (k : ℤ) : ‖anharmonicState n H L k‖ = 1 := by
  rw [anharmonicState, show -π * I * (H : ℂ) * ((k : ℂ) ^ 2 + (k : ℂ) ^ 4 / (L : ℂ)) / (n : ℂ) =
    ((-(π * (H : ℝ) * ((k : ℝ) ^ 2 + (k : ℝ) ^ 4 / (L : ℝ)) / (n : ℝ)) : ℝ) : ℂ) * I by
      push_cast; ring,
    norm_exp_ofReal_mul_I]

/-- Even parity of `Papers.arxiv_2511_01900.anharmonicState`: $\psi(-k) = \psi(k)$. -/
theorem anharmonicState_neg (n H L : ℕ) (k : ℤ) :
    anharmonicState n H L (-k) = anharmonicState n H L k := by
  simp only [anharmonicState, Int.cast_neg, neg_sq, show (-(k : ℂ)) ^ 4 = (k : ℂ) ^ 4 by ring]

/-- Discrete global quantifier sum of the perturbed Gaussian state over
$-\lfloor n / (2 H) \rfloor \le k < \lfloor n / (2 H) \rfloor$. -/
noncomputable def anharmonicSum (n H L : ℕ) : ℂ :=
  (Real.sqrt (n : ℝ) : ℂ)⁻¹ *
    ∑ k ∈ Finset.Ico (-((n : ℤ) / (2 * H))) ((n : ℤ) / (2 * H)), anharmonicState n H L k

/-- Defining formula for `Papers.arxiv_2511_01900.anharmonicSum`. -/
theorem anharmonicSum_def (n H L : ℕ) :
    anharmonicSum n H L = (Real.sqrt (n : ℝ) : ℂ)⁻¹ *
      ∑ k ∈ Finset.Ico (-((n : ℤ) / (2 * H))) ((n : ℤ) / (2 * H)),
        anharmonicState n H L k := rfl

/-- Unperturbed quadratic Gauss sum over the same half-period window
$-\lfloor n / (2 H) \rfloor \le k < \lfloor n / (2 H) \rfloor$. -/
noncomputable def gaussianLeadingSum (n H : ℕ) : ℂ :=
  (Real.sqrt (n : ℝ) : ℂ)⁻¹ *
    ∑ k ∈ Finset.Ico (-((n : ℤ) / (2 * H))) ((n : ℤ) / (2 * H)),
      exp (-π * I * (H : ℂ) * (k : ℂ) ^ 2 / (n : ℂ))

/-- Defining formula for `Papers.arxiv_2511_01900.gaussianLeadingSum`. -/
theorem gaussianLeadingSum_def (n H : ℕ) :
    gaussianLeadingSum n H = (Real.sqrt (n : ℝ) : ℂ)⁻¹ *
      ∑ k ∈ Finset.Ico (-((n : ℤ) / (2 * H))) ((n : ℤ) / (2 * H)),
        exp (-π * I * (H : ℂ) * (k : ℂ) ^ 2 / (n : ℂ)) := rfl

/-- Perturbative remainder between the anharmonic global sum and the leading quadratic sum. -/
noncomputable def anharmonicRemainder (n H L : ℕ) : ℂ :=
  anharmonicSum n H L - gaussianLeadingSum n H

/-- Defining formula for `Papers.arxiv_2511_01900.anharmonicRemainder`. -/
theorem anharmonicRemainder_def (n H L : ℕ) :
    anharmonicRemainder n H L = anharmonicSum n H L - gaussianLeadingSum n H := rfl

/-- Normalized relative perturbative error $I(\mathbf{h})$ satisfying
$\Sigma = \sqrt{2\pi \mathbf{h}}\,e^{-\pi i / 4}\,(1 + I(\mathbf{h}))$. -/
noncomputable def anharmonicRelError (n H L : ℕ) : ℂ :=
  (exp (π * I / 4) / (Real.sqrt (2 * π * anharmonicPlanck H) : ℂ)) * anharmonicRemainder n H L

/-- Defining formula for `Papers.arxiv_2511_01900.anharmonicRelError`. -/
theorem anharmonicRelError_def (n H L : ℕ) :
    anharmonicRelError n H L =
      (exp (π * I / 4) / (Real.sqrt (2 * π * anharmonicPlanck H) : ℂ)) *
        anharmonicRemainder n H L := rfl

/-- Continuum rescaling identity: for $n, H, L > 0$ and $x = k / \sqrt{n}$,
$\psi(k) = \exp\!\left(-i \frac{x^2 + \lambda x^4}{2 \mathbf{h}}\right)$. -/
theorem anharmonicState_eq_continuum {n H L : ℕ} (hn : 0 < n) (hH : 0 < H) (hL : 0 < L)
    (k : ℤ) :
    let x : ℝ := (k : ℝ) / Real.sqrt (n : ℝ)
    anharmonicState n H L k = exp (-I * ((x : ℂ) ^ 2 +
      (anharmonicCoupling n L : ℂ) * (x : ℂ) ^ 4) / (2 * (anharmonicPlanck H : ℂ))) := by
  dsimp only
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hHC : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have hLC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hsqrt : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn))
  have hsq : (Real.sqrt (n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
  rw [anharmonicState, anharmonicCoupling, anharmonicPlanck]
  congr 1
  push_cast
  field_simp
  rw [show (Real.sqrt (n : ℝ) : ℂ) ^ 4 = ((Real.sqrt (n : ℝ) : ℂ) ^ 2) ^ 2 by ring, hsq]
  ring

end Definitions

/-! ### Exact leading evaluation and perturbative bounds -/

section Asymptotics

private lemma two_mul_pi_mul_anharmonicPlanck {H : ℕ} (hH : 0 < H) :
    2 * π * anharmonicPlanck H = (H : ℝ)⁻¹ := by
  have hHR : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  rw [anharmonicPlanck]
  field_simp

private lemma real_sqrt_two_pi_anharmonicPlanck {H : ℕ} (hH : 0 < H) :
    Real.sqrt (2 * π * anharmonicPlanck H) = (Real.sqrt (H : ℝ))⁻¹ := by
  rw [two_mul_pi_mul_anharmonicPlanck hH, Real.sqrt_inv]

private lemma ediv_two_mul_eq_of_eq {n H M : ℕ} (hH : 0 < H) (hn : n = 2 * H * M) :
    (n : ℤ) / (2 * (H : ℤ)) = (M : ℤ) := by
  rw [hn]; push_cast; rw [Int.mul_ediv_cancel_left _ (by omega)]

private lemma sum_Ico_consecutive_int (f : ℤ → ℂ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ k ∈ Finset.Ico a b, f k) + ∑ k ∈ Finset.Ico b c, f k = ∑ k ∈ Finset.Ico a c, f k := by
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c),
    Finset.Ico_union_Ico_eq_Ico hab hbc]

private lemma sum_Ico_neg_eq_range_of_periodic {M : ℕ} (g : ℤ → ℂ)
    (hper : ∀ k : ℤ, g (k + ((2 * M : ℕ) : ℤ)) = g k) :
    ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g k = ∑ j ∈ Finset.range (2 * M), g (j : ℤ) := by
  have hsplit := sum_Ico_consecutive_int g (by omega : -(M : ℤ) ≤ 0) (by omega : (0 : ℤ) ≤ M)
  have hshift : ∑ k ∈ Finset.Ico (-(M : ℤ)) 0, g k =
      ∑ k ∈ Finset.Ico (M : ℤ) ((2 * M : ℕ) : ℤ), g k := by
    refine Finset.sum_bij (fun k _ ↦ k + ((2 * M : ℕ) : ℤ)) ?_ (fun _ _ _ _ h ↦ by omega) ?_
      (fun k _ ↦ (hper k).symm)
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; push_cast; omega
    · intro j hj; rw [Finset.mem_Ico] at hj
      exact ⟨j - ((2 * M : ℕ) : ℤ),
        Finset.mem_Ico.mpr ⟨by push_cast; omega, by push_cast; omega⟩, by ring⟩
  rw [← hsplit, hshift, add_comm,
    sum_Ico_consecutive_int g (by omega : (0 : ℤ) ≤ M) (by push_cast; omega)]
  refine Finset.sum_bij (fun k _ ↦ k.toNat) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
  · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨(j : ℤ), Finset.mem_Ico.mpr ⟨by omega, by push_cast; omega⟩, Int.toNat_natCast j⟩
  · intro k hk; rw [Finset.mem_Ico] at hk; rw [Int.toNat_of_nonneg hk.1]

/-- Exact evaluation of the leading quadratic sum `Papers.arxiv_2511_01900.gaussianLeadingSum` for
$n = 2 H M$ ($H, M > 0$) via half-period Landsberg–Schaar reciprocity:
`gaussianLeadingSum n H = Real.sqrt (2 * π * anharmonicPlanck H) * exp (-π * I / 4)`. -/
theorem gaussianLeadingSum_eq {n H M : ℕ} (hH : 0 < H) (hM : 0 < M) (hn : n = 2 * H * M) :
    gaussianLeadingSum n H =
      (Real.sqrt (2 * π * anharmonicPlanck H) : ℂ) * exp (-π * I / 4) := by
  have hHC : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [gaussianLeadingSum, show (n : ℤ) / (2 * H) = (M : ℤ) from ediv_two_mul_eq_of_eq hH hn]
  let g : ℤ → ℂ := fun k ↦ exp (π * I * ((-1 * k ^ 2 + 0 * k : ℤ) : ℂ) / ((2 * M : ℕ) : ℂ))
  have hsummand : ∀ k : ℤ, exp (-π * I * (H : ℂ) * (k : ℂ) ^ 2 / (n : ℂ)) = g k := fun k ↦ by
    dsimp only [g]; congr 1; rw [hn]; push_cast; field_simp; ring
  have hper : ∀ k : ℤ, g (k + ((2 * M : ℕ) : ℤ)) = g k := fun k ↦ by
    dsimp only [g]
    rw [show π * I * ((-1 * (k + ((2 * M : ℕ) : ℤ)) ^ 2 +
          0 * (k + ((2 * M : ℕ) : ℤ)) : ℤ) : ℂ) / ((2 * M : ℕ) : ℂ) =
        π * I * ((-1 * k ^ 2 + 0 * k : ℤ) : ℂ) / ((2 * M : ℕ) : ℂ) +
          ((-(k + (M : ℤ)) : ℤ) : ℂ) * (2 * π * I) by push_cast; field_simp; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [Finset.sum_congr rfl fun k _ ↦ hsummand k, sum_Ico_neg_eq_range_of_periodic g hper]
  change (Real.sqrt (n : ℝ) : ℂ)⁻¹ * GaussSum.halfPeriodGaussSum (-1) 0 (2 * M) = _
  have hls := GaussSum.halfPeriodGaussSum_landsberg_schaar (A := 1) (C := 2 * M)
    one_pos (Nat.mul_pos two_pos hM) (B := 0) ⟨(M : ℤ), by push_cast; ring⟩
  simp only [Nat.cast_one, Int.cast_zero, zero_pow two_ne_zero, mul_zero, zero_div, neg_zero,
    exp_zero, mul_one, div_one, GaussSum.halfPeriodGaussSum_one_right] at hls
  have hconj := GaussSum.conj_halfPeriodGaussSum 1 0 (2 * M)
  rw [neg_zero] at hconj
  have hhalf : GaussSum.halfPeriodGaussSum (-1) 0 (2 * M) =
      (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ) * exp (-π * I / 4) := by
    rw [← hconj, hls, map_mul, conj_ofReal, ← exp_conj,
      show (starRingEnd ℂ) (π * I / 4) = -π * I / 4 by
        simp only [map_div₀, map_mul, conj_ofReal, conj_I, map_ofNat]; ring]
  rw [hhalf, hn, show 2 * H * M = H * (2 * M) by ring, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg H), ofReal_mul, mul_inv, mul_assoc,
    ← mul_assoc (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ)⁻¹,
    inv_mul_cancel₀ (ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
      (Nat.cast_pos.mpr (Nat.mul_pos two_pos hM)))),
    one_mul, real_sqrt_two_pi_anharmonicPlanck hH, ofReal_inv]

private lemma rpow_five_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((5 : ℝ) / 2) = x ^ 2 * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · norm_num
  · rw [show (5 : ℝ) / 2 = ((2 : ℕ) : ℝ) + (1 : ℝ) / 2 by norm_num,
      Real.rpow_add hx_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]

/-- Explicit upper bound on the perturbative remainder norm `‖anharmonicRemainder n H L‖` for
$n = 2 H M$ ($H, L, M > 0$):
$\|\Delta\| \le \frac{\pi^2}{8}\left(\frac{n}{H}\right)^{5/2}\lambda\mathbf{h}
\sqrt{2\pi\mathbf{h}}$. -/
theorem norm_anharmonicRemainder_le {n H L M : ℕ} (hH : 0 < H) (hL : 0 < L) (hM : 0 < M)
    (hn : n = 2 * H * M) :
    ‖anharmonicRemainder n H L‖ ≤
      (π ^ 2 / 8) * ((n : ℝ) / (H : ℝ)) ^ ((5 : ℝ) / 2) * anharmonicCoupling n L *
        anharmonicPlanck H * Real.sqrt (2 * π * anharmonicPlanck H) := by
  have hn_pos : 0 < n := by rw [hn]; positivity
  have hrem : anharmonicRemainder n H L = (Real.sqrt (n : ℝ) : ℂ)⁻¹ *
      ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
        (anharmonicState n H L k - exp (-π * I * (H : ℂ) * (k : ℂ) ^ 2 / (n : ℂ))) := by
    rw [anharmonicRemainder_def, anharmonicSum_def, gaussianLeadingSum_def,
      show (n : ℤ) / (2 * H) = (M : ℤ) from ediv_two_mul_eq_of_eq hH hn,
      ← mul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
      ‖anharmonicState n H L k - exp (-π * I * (H : ℂ) * (k : ℂ) ^ 2 / (n : ℂ))‖ ≤
        π * (H : ℝ) * (M : ℝ) ^ 4 / ((L : ℝ) * (n : ℝ)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hsplit : anharmonicState n H L k - exp (-π * I * (H : ℂ) * (k : ℂ) ^ 2 / (n : ℂ)) =
        exp (-π * I * (H : ℂ) * (k : ℂ) ^ 2 / (n : ℂ)) *
          (exp (I * ((-(π * (H : ℝ) * (k : ℝ) ^ 4 / ((L : ℝ) * (n : ℝ))) : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← exp_add, anharmonicState_def]
      congr 2
      have hLC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      push_cast; field_simp; ring
    have hunit : ‖exp (-π * I * (H : ℂ) * (k : ℂ) ^ 2 / (n : ℂ))‖ = 1 := by
      rw [show -π * I * (H : ℂ) * (k : ℂ) ^ 2 / (n : ℂ) =
        ((-(π * (H : ℝ) * (k : ℝ) ^ 2 / (n : ℝ)) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I]
    rw [hsplit, norm_mul, hunit, one_mul]
    calc
      ‖exp (I * ((-(π * (H : ℝ) * (k : ℝ) ^ 4 / ((L : ℝ) * (n : ℝ))) : ℝ) : ℂ)) - 1‖
          ≤ ‖-(π * (H : ℝ) * (k : ℝ) ^ 4 / ((L : ℝ) * (n : ℝ)))‖ :=
        Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = π * (H : ℝ) * (k : ℝ) ^ 4 / ((L : ℝ) * (n : ℝ)) := by
        rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      _ ≤ π * (H : ℝ) * (M : ℝ) ^ 4 / ((L : ℝ) * (n : ℝ)) := by
        have habs : |(k : ℝ)| ≤ (M : ℝ) :=
          abs_le.mpr ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2.le⟩
        have hk2 : (k : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := sq_le_sq.mpr (habs.trans (le_abs_self _))
        have hk4 : (k : ℝ) ^ 4 ≤ (M : ℝ) ^ 4 := by
          rw [show (k : ℝ) ^ 4 = ((k : ℝ) ^ 2) ^ 2 by ring,
            show (M : ℝ) ^ 4 = ((M : ℝ) ^ 2) ^ 2 by ring]
          gcongr
        gcongr
  have hsum : ‖anharmonicRemainder n H L‖ ≤
      (Real.sqrt (n : ℝ))⁻¹ * (((2 * M : ℕ) : ℝ) *
        (π * (H : ℝ) * (M : ℝ) ^ 4 / ((L : ℝ) * (n : ℝ)))) := by
    rw [hrem, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    calc
      ‖∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
          (anharmonicState n H L k - exp (-π * I * (H : ℂ) * (k : ℂ) ^ 2 / (n : ℂ)))‖
          ≤ ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
              ‖anharmonicState n H L k - exp (-π * I * (H : ℂ) * (k : ℂ) ^ 2 / (n : ℂ))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
            (π * (H : ℝ) * (M : ℝ) ^ 4 / ((L : ℝ) * (n : ℝ))) := Finset.sum_le_sum hterm
      _ = ((2 * M : ℕ) : ℝ) * (π * (H : ℝ) * (M : ℝ) ^ 4 / ((L : ℝ) * (n : ℝ))) := by
        rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul,
          show ((M : ℤ) - -(M : ℤ)).toNat = 2 * M by omega]
  have heq : (Real.sqrt (n : ℝ))⁻¹ * (((2 * M : ℕ) : ℝ) *
        (π * (H : ℝ) * (M : ℝ) ^ 4 / ((L : ℝ) * (n : ℝ)))) =
      (π ^ 2 / 8) * ((n : ℝ) / (H : ℝ)) ^ ((5 : ℝ) / 2) * anharmonicCoupling n L *
        anharmonicPlanck H * Real.sqrt (2 * π * anharmonicPlanck H) := by
    rw [rpow_five_halves (by positivity), real_sqrt_two_pi_anharmonicPlanck hH,
      anharmonicCoupling_def, anharmonicPlanck_def, Real.sqrt_div (Nat.cast_nonneg n)]
    have hHR : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
    have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hMR : (M : ℝ) = (n : ℝ) / (2 * (H : ℝ)) := by
      have hnR' : (n : ℝ) = 2 * (H : ℝ) * (M : ℝ) := by exact_mod_cast hn
      field_simp; linarith
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn_pos)
    have hsH : Real.sqrt (H : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hH)
    push_cast; rw [hMR]; field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg H)]; ring
  exact hsum.trans_eq heq

/-- Exact asymptotic representation of the discrete anharmonic sum for $n = 2 H M$ ($H, M > 0$):
$\Sigma = \sqrt{2\pi \mathbf{h}}\,e^{-\pi i / 4}\,(1 + I(\mathbf{h}))$. -/
theorem anharmonicSum_asymptotic_repr {n H L M : ℕ} (hH : 0 < H) (hM : 0 < M)
    (hn : n = 2 * H * M) :
    anharmonicSum n H L =
      (Real.sqrt (2 * π * anharmonicPlanck H) : ℂ) * exp (-π * I / 4) *
        (1 + anharmonicRelError n H L) := by
  have hsqrt_ne : (Real.sqrt (2 * π * anharmonicPlanck H) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (mul_pos (by positivity) (anharmonicPlanck_pos hH)))
  have hexp_mul : exp (-π * I / 4) * exp (π * I / 4) = 1 := by
    rw [← exp_add, show -π * I / 4 + π * I / 4 = 0 by ring, exp_zero]
  rw [mul_add, mul_one]
  calc
    anharmonicSum n H L = gaussianLeadingSum n H + anharmonicRemainder n H L := by
      rw [anharmonicRemainder_def]; ring
    _ = (Real.sqrt (2 * π * anharmonicPlanck H) : ℂ) * exp (-π * I / 4) +
          (Real.sqrt (2 * π * anharmonicPlanck H) : ℂ) * exp (-π * I / 4) *
            anharmonicRelError n H L := by
      rw [gaussianLeadingSum_eq hH hM hn, anharmonicRelError_def]
      congr 1
      rw [← mul_assoc,
        show (Real.sqrt (2 * π * anharmonicPlanck H) : ℂ) * exp (-π * I / 4) *
            (exp (π * I / 4) / (Real.sqrt (2 * π * anharmonicPlanck H) : ℂ)) =
          ((Real.sqrt (2 * π * anharmonicPlanck H) : ℂ) /
            (Real.sqrt (2 * π * anharmonicPlanck H) : ℂ)) *
            (exp (-π * I / 4) * exp (π * I / 4)) by ring,
        div_self hsqrt_ne, hexp_mul, one_mul, one_mul]

/-- Exact ratio bound on the relative perturbation error
`Papers.arxiv_2511_01900.anharmonicRelError` when $n = 2 H M$ ($H, L, M > 0$):
$\|I(\mathbf{h})\| \le \frac{\pi^2}{8}\left(\frac{n}{H}\right)^{5/2}\lambda\mathbf{h}$. -/
theorem norm_anharmonicRelError_le {n H L M : ℕ}
    (hH : 0 < H) (hL : 0 < L) (hM : 0 < M) (hn : n = 2 * H * M) :
    ‖anharmonicRelError n H L‖ ≤
      (π ^ 2 / 8) * ((n : ℝ) / (H : ℝ)) ^ ((5 : ℝ) / 2) *
        anharmonicCoupling n L * anharmonicPlanck H := by
  have hsq_pos : 0 < Real.sqrt (2 * π * anharmonicPlanck H) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (anharmonicPlanck_pos hH))
  have hexp_norm : ‖exp (π * I / 4)‖ = 1 := by
    rw [show π * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have hnorm_rel : ‖anharmonicRelError n H L‖ =
      (Real.sqrt (2 * π * anharmonicPlanck H))⁻¹ * ‖anharmonicRemainder n H L‖ := by
    rw [anharmonicRelError_def, norm_mul, norm_div, hexp_norm, Complex.norm_real,
      Real.norm_of_nonneg hsq_pos.le, one_div]
  calc
    ‖anharmonicRelError n H L‖
        = (Real.sqrt (2 * π * anharmonicPlanck H))⁻¹ * ‖anharmonicRemainder n H L‖ := hnorm_rel
    _ ≤ (Real.sqrt (2 * π * anharmonicPlanck H))⁻¹ *
          ((π ^ 2 / 8) * ((n : ℝ) / (H : ℝ)) ^ ((5 : ℝ) / 2) * anharmonicCoupling n L *
            anharmonicPlanck H * Real.sqrt (2 * π * anharmonicPlanck H)) :=
        mul_le_mul_of_nonneg_left (norm_anharmonicRemainder_le hH hL hM hn)
          (inv_nonneg.mpr hsq_pos.le)
    _ = (π ^ 2 / 8) * ((n : ℝ) / (H : ℝ)) ^ ((5 : ℝ) / 2) * anharmonicCoupling n L *
          anharmonicPlanck H := by field_simp [hsq_pos.ne']

/-- Uniform bound on the relative perturbation error
`Papers.arxiv_2511_01900.anharmonicRelError` when $n = 2 H M$ ($H, L, M > 0$) and $n / H \le C$:
$\|I(\mathbf{h})\| \le \frac{\pi^2}{8} C^{5/2} \lambda \mathbf{h}$. -/
theorem norm_anharmonicRelError_le_of_ratio_le {n H L M : ℕ} {C : ℝ}
    (hH : 0 < H) (hL : 0 < L) (hM : 0 < M) (hn : n = 2 * H * M)
    (hC : (n : ℝ) / (H : ℝ) ≤ C) :
    ‖anharmonicRelError n H L‖ ≤
      (π ^ 2 / 8) * C ^ ((5 : ℝ) / 2) * anharmonicCoupling n L * anharmonicPlanck H := by
  have hrpow : ((n : ℝ) / (H : ℝ)) ^ ((5 : ℝ) / 2) ≤ C ^ ((5 : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) hC (by norm_num)
  have hplanck := (anharmonicPlanck_pos hH).le
  have hcoupling := anharmonicCoupling_nonneg n L
  exact (norm_anharmonicRelError_le hH hL hM hn).trans (by gcongr)

end Asymptotics

/-! ### Source discrepancy counterexamples -/

section ErrataCounterexamples

/-- Exact folding discrepancy between `Papers.arxiv_2511_01900.anharmonicSum` and the doubled
half-sum over $0 \le k < M$ when $n = 2 H M$ ($H, M > 0$). -/
theorem anharmonicSum_sub_two_div_sqrt {n H L M : ℕ} (hH : 0 < H) (hM : 0 < M)
    (hn : n = 2 * H * M) :
    anharmonicSum n H L - (2 / (Real.sqrt (n : ℝ) : ℂ)) *
        ∑ k ∈ Finset.Ico 0 ((n : ℤ) / (2 * H)), anharmonicState n H L k =
      (anharmonicState n H L (-(M : ℤ)) - anharmonicState n H L 0) / (Real.sqrt (n : ℝ) : ℂ) := by
  have hico_single (a : ℤ) : Finset.Ico a (a + 1) = {a} := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  have hsplit_full := sum_Ico_consecutive_int (fun k ↦ anharmonicState n H L k)
    (by omega : -(M : ℤ) ≤ 0) (by omega : (0 : ℤ) ≤ M)
  have hsplit_neg := sum_Ico_consecutive_int (fun k ↦ anharmonicState n H L k)
    (by omega : -(M : ℤ) ≤ -(M : ℤ) + 1) (by omega : -(M : ℤ) + 1 ≤ 0)
  have hsplit_pos := sum_Ico_consecutive_int (fun k ↦ anharmonicState n H L k)
    (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) ≤ M)
  have hsing_neg : ∑ k ∈ Finset.Ico (-(M : ℤ)) (-(M : ℤ) + 1), anharmonicState n H L k =
      anharmonicState n H L (-(M : ℤ)) := by rw [hico_single, Finset.sum_singleton]
  have hsing_zero : ∑ k ∈ Finset.Ico (0 : ℤ) 1, anharmonicState n H L k =
      anharmonicState n H L 0 := by
    rw [show (1 : ℤ) = 0 + 1 from rfl, hico_single, Finset.sum_singleton]
  have hflip : ∑ k ∈ Finset.Ico (-(M : ℤ) + 1) 0, anharmonicState n H L k =
      ∑ k ∈ Finset.Ico 1 (M : ℤ), anharmonicState n H L k := by
    refine Finset.sum_bij (fun k _ ↦ -k) ?_ (fun _ _ _ _ h ↦ by omega) ?_
      (fun k _ ↦ (anharmonicState_neg n H L k).symm)
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro j hj; rw [Finset.mem_Ico] at hj
      exact ⟨-j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, neg_neg j⟩
  have hsum_rel : ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), anharmonicState n H L k =
      2 * ∑ k ∈ Finset.Ico 0 (M : ℤ), anharmonicState n H L k +
        (anharmonicState n H L (-(M : ℤ)) - anharmonicState n H L 0) := by
    rw [← hsplit_full, ← hsplit_neg, hsing_neg, hflip, ← hsplit_pos, hsing_zero]; ring
  rw [anharmonicSum_def, show (n : ℤ) / (2 * H) = (M : ℤ) from ediv_two_mul_eq_of_eq hH hn,
    hsum_rel]
  ring

/-- Counterexample refuting the half-sum folding formula: at $n = 4, H = 1, L = 8$, neither
$\sqrt{2 / n} \sum_{0 \le k < n/(2H)} \psi(k)$ nor
$\frac{2}{\sqrt{n}} \sum_{0 \le k < n/(2H)} \psi(k)$ equals `anharmonicSum 4 1 8`, and the
difference from the doubled half-sum is $(\psi(-2) - \psi(0)) / \sqrt{4} \ne 0$. -/
theorem not_anharmonicSum_eq_sqrt_two_div :
    (Real.sqrt ((2 : ℝ) / 4) : ℂ) *
        ∑ k ∈ Finset.Ico 0 ((4 : ℤ) / (2 * (1 : ℕ))), anharmonicState 4 1 8 k ≠
      anharmonicSum 4 1 8 ∧
    (2 / (Real.sqrt (4 : ℝ) : ℂ)) *
        ∑ k ∈ Finset.Ico 0 ((4 : ℤ) / (2 * (1 : ℕ))), anharmonicState 4 1 8 k ≠
      anharmonicSum 4 1 8 ∧
    anharmonicSum 4 1 8 - (2 / (Real.sqrt (4 : ℝ) : ℂ)) *
        ∑ k ∈ Finset.Ico 0 ((4 : ℤ) / (2 * (1 : ℕ))), anharmonicState 4 1 8 k =
      (anharmonicState 4 1 8 (-2) - anharmonicState 4 1 8 0) / (Real.sqrt (4 : ℝ) : ℂ) ∧
    (anharmonicState 4 1 8 (-2) - anharmonicState 4 1 8 0) / (Real.sqrt (4 : ℝ) : ℂ) ≠ 0 := by
  have hn : (4 : ℕ) = 2 * 1 * 2 := by norm_num
  have hsub : anharmonicSum 4 1 8 - (2 / (Real.sqrt (4 : ℝ) : ℂ)) *
      ∑ k ∈ Finset.Ico 0 ((4 : ℤ) / (2 * (1 : ℕ))), anharmonicState 4 1 8 k =
      (anharmonicState 4 1 8 (-2) - anharmonicState 4 1 8 0) / (Real.sqrt (4 : ℝ) : ℂ) := by
    simpa using anharmonicSum_sub_two_div_sqrt (n := 4) (H := 1) (L := 8) (M := 2)
      one_pos two_pos hn
  have hpsi_neg2 : anharmonicState 4 1 8 (-2) = I := by
    rw [anharmonicState_def,
      show -π * I * ((1 : ℕ) : ℂ) * ((((-2 : ℤ) : ℂ) ^ 2 + ((-2 : ℤ) : ℂ) ^ 4 / (8 : ℕ))) /
          (4 : ℕ) = π / 2 * I + (-1 : ℤ) * (2 * π * I) by norm_num; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_pi_div_two_mul_I]
  have hsqrt4 : (Real.sqrt (4 : ℝ) : ℂ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num
  have hdiff_ne : (anharmonicState 4 1 8 (-2) - anharmonicState 4 1 8 0) /
      (Real.sqrt (4 : ℝ) : ℂ) ≠ 0 := by
    rw [hpsi_neg2, anharmonicState_zero, hsqrt4]
    intro h0; have him := congrArg Complex.im h0; simp at him
  have hne_two : (2 / (Real.sqrt (4 : ℝ) : ℂ)) *
      ∑ k ∈ Finset.Ico 0 ((4 : ℤ) / (2 * (1 : ℕ))), anharmonicState 4 1 8 k ≠
      anharmonicSum 4 1 8 := by
    intro heq; apply hdiff_ne; rw [← hsub, heq, sub_self]
  have hne_sqrt : (Real.sqrt ((2 : ℝ) / 4) : ℂ) *
      ∑ k ∈ Finset.Ico 0 ((4 : ℤ) / (2 * (1 : ℕ))), anharmonicState 4 1 8 k ≠
      anharmonicSum 4 1 8 := by
    intro heq
    have hhalf_sum : ∑ k ∈ Finset.Ico 0 ((4 : ℤ) / (2 * (1 : ℕ))), anharmonicState 4 1 8 k =
        1 + anharmonicState 4 1 8 1 := by
      have hico : Finset.Ico 0 ((4 : ℤ) / (2 * (1 : ℕ))) = {0, 1} := by decide
      rw [hico, Finset.sum_pair (by decide), anharmonicState_zero]
    have hsum4 : anharmonicSum 4 1 8 = (I + 1) / 2 + anharmonicState 4 1 8 1 := by
      have heq_sub : anharmonicSum 4 1 8 =
          (2 / (Real.sqrt (4 : ℝ) : ℂ)) *
            ∑ k ∈ Finset.Ico 0 ((4 : ℤ) / (2 * (1 : ℕ))), anharmonicState 4 1 8 k +
          (anharmonicState 4 1 8 (-2) - anharmonicState 4 1 8 0) / (Real.sqrt (4 : ℝ) : ℂ) := by
        linear_combination hsub
      rw [heq_sub, hhalf_sum, hpsi_neg2, anharmonicState_zero, hsqrt4]; ring
    have hsqrt_half : (Real.sqrt ((2 : ℝ) / 4) : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [show (2 : ℝ) / 4 = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv, ofReal_inv]
    rw [hhalf_sum, hsum4, hsqrt_half] at heq
    have hbal : (1 - (Real.sqrt 2 : ℂ)⁻¹) * anharmonicState 4 1 8 1 =
        (Real.sqrt 2 : ℂ)⁻¹ - (1 + I) / 2 := by linear_combination -heq
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hbal
    have hs2_gt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hs2_inv_lt : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs2_gt
    have hs2_inv_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (zero_lt_one.trans hs2_gt)
    have hLHS : ‖(1 - (Real.sqrt 2 : ℂ)⁻¹) * anharmonicState 4 1 8 1‖ ^ 2 =
        (1 - (Real.sqrt 2)⁻¹) ^ 2 := by
      rw [norm_mul, norm_anharmonicState, mul_one,
        show (1 - (Real.sqrt 2 : ℂ)⁻¹) = (((1 - (Real.sqrt 2)⁻¹ : ℝ) : ℂ)) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs2_inv_lt.le)]
    have hRHS : ‖(Real.sqrt 2 : ℂ)⁻¹ - (1 + I) / 2‖ ^ 2 = 1 - (Real.sqrt 2)⁻¹ := by
      rw [show (Real.sqrt 2 : ℂ)⁻¹ - (1 + I) / 2 =
          (((Real.sqrt 2)⁻¹ - 1 / 2 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.sq_norm, Complex.normSq_add_mul_I]
      ring_nf; rw [inv_pow, Real.sq_sqrt zero_le_two]; ring
    rw [hLHS, hRHS] at hnorm
    nlinarith
  exact ⟨hne_sqrt, hne_two, hsub, hdiff_ne⟩

/-- Refutation of the positive phase $e^{+\pi i / 4}$ for the unperturbed quadratic Gauss sum:
for $n = 2 H M$ ($H, M > 0$), `gaussianLeadingSum n H` equals the $e^{-\pi i / 4}$ factor and
never equals $\sqrt{2\pi \mathbf{h}}\,e^{+\pi i / 4}$. -/
theorem gaussianLeadingSum_ne_pos_phase {n H M : ℕ} (hH : 0 < H) (hM : 0 < M)
    (hn : n = 2 * H * M) :
    gaussianLeadingSum n H ≠
      (Real.sqrt (2 * π * anharmonicPlanck H) : ℂ) * exp (π * I / 4) := by
  intro heq
  rw [gaussianLeadingSum_eq hH hM hn] at heq
  have hsqrt_ne : (Real.sqrt (2 * π * anharmonicPlanck H) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (mul_pos (by positivity) (anharmonicPlanck_pos hH)))
  have hexp_eq := mul_left_cancel₀ hsqrt_ne heq
  have him := congrArg Complex.im hexp_eq
  rw [show -π * I / 4 = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
    show π * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring,
    exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_four] at him
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  linarith

/-- Counterexample refuting the equivalence $\mathbf{h} \to 0 \iff n / H = O(1)$: along
$H_k = k + 1$ and $n_k = 2 (k + 1)^2$ (with $M_k = k + 1 > 0$ so $n_k = 2 H_k M_k$),
$\mathbf{h}(H_k) \to 0$ while $n_k / H_k \to +\infty$. -/
theorem exists_tendsto_anharmonicPlanck_zero_ratio_atTop :
    ∃ H n : ℕ → ℕ,
      (∀ k, 0 < H k ∧ ∃ M, 0 < M ∧ n k = 2 * H k * M) ∧
      Tendsto (fun k ↦ anharmonicPlanck (H k)) atTop (nhds 0) ∧
      Tendsto (fun k ↦ (n k : ℝ) / (H k : ℝ)) atTop atTop := by
  have hcast : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  refine ⟨fun k ↦ k + 1, fun k ↦ 2 * (k + 1) ^ 2, fun k ↦ ⟨Nat.succ_pos k, k + 1,
    Nat.succ_pos k, by ring⟩,
    (hcast.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π)).inv_tendsto_atTop, ?_⟩
  have hdiv : (fun k : ℕ ↦ ((2 * (k + 1) ^ 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) =
      fun k : ℕ ↦ 2 * ((k + 1 : ℕ) : ℝ) := by
    ext k; have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    push_cast; field_simp
  rw [hdiv]
  exact hcast.const_mul_atTop two_pos

end ErrataCounterexamples

end Papers.arxiv_2511_01900
