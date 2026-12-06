module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazim I. Mahmudov, "Explicit solution of
   second-order delayed discrete equations", arXiv:2502.19814, https://arxiv.org/abs/2502.19814.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2502_19814.DelayedTrig
public import PaperLib.Analysis.ZTransform.BasicExt

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.DiscreteGronwall

/-!
# Discrete Gronwall Inequality, Exponential Boundedness, and $\mathcal{Z}$-Transform Resolvent
(`arXiv:2502.19814v1`)

This module formalizes the analytical and $\mathcal{Z}$-transform lemmas from Section 2 of
Nazim I. Mahmudov, *Explicit solution of second-order delayed discrete equations*
(`arXiv:2502.19814v1`, `main.tex`):

1. **Discrete Gronwall inequality** (Lemma 4, lines 450–465): `discrete_gronwall_sum` (with the
   corrected product factor `\prod_{i=j+1}^{t-1} (1 + a(i) f(i))`) and a compiling counterexample
   `not_discrete_gronwall_paper` to the source's `(1 + a(j) f(i))` index.
2. **Discrete Volterra representation & exponential boundedness of solutions** (Lemma 7, lines
642–827): `isDelayedDiscreteSol_volterra_eq` and
   `IsDelayedDiscreteSol.isExpBounded`.
3. **Noncommutative polynomial & resolvent $\mathcal{Z}$-transform identities** (Lemma 5, lines
467–498): `add_zPow_inv_smul_pow`, `delayShiftOp`,
   `delayShiftOp_iterate_eq_sum_determiningMatrix`, counterexamples
   `not_delayShiftOp_trunc_paper`, `not_zTransform_choose_zero`, and
   `not_polynomial_trunc_paper`, exponential boundedness of delayed sine/cosine sequences
   (`isExpBounded_delayedSin_sub_one`, `isExpBounded_delayedSin_sub_nat`,
   `isExpBounded_delayedSin_nat`, `isExpBounded_delayedCos_nat`), invertibility of the
   characteristic polynomial `characteristicPoly` for large `z` (`isUnit_characteristicPoly`),
   and the four resolvent identities (`characteristicPoly_mul_zTransform_delayedSin_sub_one`,
   `characteristicPoly_mul_zTransform_delayedSin_sub_nat`,
   `characteristicPoly_mul_zTransform_delayedSin_nat`,
   `characteristicPoly_mul_zTransform_delayedCos_nat`).

## Main declarations

- `Papers.arxiv_2502_19814.discrete_gronwall_sum`,
  `Papers.arxiv_2502_19814.not_discrete_gronwall_paper`.
- `Papers.arxiv_2502_19814.isDelayedDiscreteSol_volterra_eq`,
  `Papers.arxiv_2502_19814.IsDelayedDiscreteSol.isExpBounded`.
- `Papers.arxiv_2502_19814.add_zPow_inv_smul_pow`,
  `Papers.arxiv_2502_19814.delayShiftOp`,
  `Papers.arxiv_2502_19814.delayShiftOp_def`,
  `Papers.arxiv_2502_19814.delayShiftOp_iterate_eq_sum_determiningMatrix`,
  `Papers.arxiv_2502_19814.not_delayShiftOp_trunc_paper`,
  `Papers.arxiv_2502_19814.not_zTransform_choose_zero`,
  `Papers.arxiv_2502_19814.not_polynomial_trunc_paper`,
  `Papers.arxiv_2502_19814.isExpBounded_delayedSin_sub_one`,
  `Papers.arxiv_2502_19814.isExpBounded_delayedSin_sub_nat`,
  `Papers.arxiv_2502_19814.isExpBounded_delayedSin_nat`,
  `Papers.arxiv_2502_19814.isExpBounded_delayedCos_nat`.
- `Papers.arxiv_2502_19814.characteristicPoly`,
  `Papers.arxiv_2502_19814.characteristicPoly_def`,
  `Papers.arxiv_2502_19814.isUnit_characteristicPoly`,
  `Papers.arxiv_2502_19814.characteristicPoly_mul_zTransform_delayedSin_sub_one`,
  `Papers.arxiv_2502_19814.characteristicPoly_mul_zTransform_delayedSin_sub_nat`,
  `Papers.arxiv_2502_19814.characteristicPoly_mul_zTransform_delayedSin_nat`,
  `Papers.arxiv_2502_19814.characteristicPoly_mul_zTransform_delayedCos_nat`,
  `Papers.arxiv_2502_19814.zTransform_delayedSin_sub_one_eq_inverse`,
  `Papers.arxiv_2502_19814.zTransform_delayedSin_sub_nat_eq_inverse`,
  `Papers.arxiv_2502_19814.zTransform_delayedCos_nat_eq_inverse`.

## Source correspondence

Anchored to compiled `main.tex`:
- Section 2 Lemma 2(5) (lines 238–245): `not_zTransform_choose_zero` (together with
  `Analysis.zTransform_choose_sub_one` in `PaperLib.Analysis.ZTransform.BasicExt`).
- Section 2 Lemma 4 (lines 450–465): `discrete_gronwall_sum`, `not_discrete_gronwall_paper`.
- Section 2 Lemma 5 (lines 467–498): `add_zPow_inv_smul_pow`,
  `delayShiftOp_iterate_eq_sum_determiningMatrix`, `not_delayShiftOp_trunc_paper`,
  `not_polynomial_trunc_paper`, and the resolvent $\mathcal{Z}$-transform identities.
- Section 2 Lemma 7 (lines 642–827): `isDelayedDiscreteSol_volterra_eq`,
  `IsDelayedDiscreteSol.isExpBounded`.

## Formalization Notes

- Section 2, Lemma 2(5) (lines 238–245): the formula `\mathcal{Z}^{-1}\{(z - 1)^{-l}\}(t) =
  \binom{t - 1}{l - 1}\sigma(t - l)` fails at `l = 0` (`not_zTransform_choose_zero`), where the
  true inverse transform is `\delta(0, t)`.
- Section 2, Lemma 4 (lines 450–465): the product factor is written `\prod_{i=j+1}^{t-1}
  (1 + a(j) f(i))` instead of `\prod_{i=j+1}^{t-1} (1 + a(i) f(i))` (counterexample in
  `not_discrete_gronwall_paper`), and nonnegativity `0 ≤ a t`, `0 ≤ f t` is implicitly assumed
  (required for the inequality and satisfied in Lemma 7).
- Section 2, Lemma 5 (lines 471–474): the summation restriction `i(m + 1) \le t` prematurely
  truncates both `(A + B \sigma^{-m})^t` (alongside the `Q(t + 1 - im; i)` index typo) and
  `(A + B z^{-m})^t = \sum_{i=0}^t z^{-im} Q(t + 1; i)` (counterexamples in
  `not_delayShiftOp_trunc_paper` and `not_polynomial_trunc_paper`; the proof on line 524 uses
  `0 \le i \le t`). Identities (3)–(5) are formalized both multiplicatively
  (`characteristicPoly_mul_zTransform_*`) and via `Ring.inverse` (`zTransform_*_eq_inverse`).
- Section 2, Lemma 7 proof (lines 701–716): the intermediate discrete Volterra summation weight
  written `(t - j)` in `main.tex` is `(t - 1 - j)` (`isDelayedDiscreteSol_volterra_eq`).
-/

public section

namespace Papers.arxiv_2502_19814

open scoped BigOperators Matrix.Norms.L2Operator

open Finset

section DiscreteGronwall

/-- **Lemma 4 (discrete Gronwall inequality)**: if `0 ≤ a t`, `0 ≤ f t`, and
`y t ≤ b t + a t * ∑ j ∈ Finset.range t, f j * y j` for all `t : ℕ`, then
`y t ≤ b t + a t * ∑ j ∈ Finset.range t, b j * f j * ∏ i ∈ Finset.Ico (j + 1) t, (1 + a i * f i)`.
-/
theorem discrete_gronwall_sum {y b a f : ℕ → ℝ} (ha : ∀ t, 0 ≤ a t) (hf : ∀ t, 0 ≤ f t)
    (hy : ∀ t, y t ≤ b t + a t * ∑ j ∈ Finset.range t, f j * y j) (t : ℕ) :
    y t ≤ b t + a t * ∑ j ∈ Finset.range t,
      b j * f j * ∏ i ∈ Finset.Ico (j + 1) t, (1 + a i * f i) := by
  let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, f j * y j
  have hS0 : S 0 = 0 := by simp [S]
  have hS_step : ∀ n ≥ 0, S (n + 1) ≤ (1 + a n * f n) * S n + b n * f n := by
    intro n _
    have hfn : 0 ≤ f n := hf n
    have hyn : y n ≤ b n + a n * S n := hy n
    calc
      S (n + 1) = S n + f n * y n := Finset.sum_range_succ _ n
      _ ≤ S n + f n * (b n + a n * S n) := by gcongr
      _ = (1 + a n * f n) * S n + b n * f n := by ring
  have hS_bound : S t ≤ ∑ j ∈ Finset.range t,
      b j * f j * ∏ i ∈ Finset.Ico (j + 1) t, (1 + a i * f i) := by
    have hg := discrete_gronwall_prod_general hS_step
      (fun n _ ↦ by nlinarith [ha n, hf n]) (Nat.zero_le t)
    simp only [S, hS0] at hg
    rw [zero_mul, zero_add] at hg
    dsimp only [S]
    simpa only [Finset.range_eq_Ico] using hg
  have hat : 0 ≤ a t := ha t
  calc
    y t ≤ b t + a t * S t := hy t
    _ ≤ b t + a t * ∑ j ∈ Finset.range t,
          b j * f j * ∏ i ∈ Finset.Ico (j + 1) t, (1 + a i * f i) := by gcongr

/-- Counterexample to Lemma 4 (lines 450–465): using `1 + a j * f i` instead of `1 + a i * f i`
underestimates `y 2 = 30` by `20` when `a = ![1, 2, 10]`, `b = ![1, 0, 0]`, `f = 1`,
and `y = ![1, 2, 30]`. -/
theorem not_discrete_gronwall_paper :
    ∃ (y b a f : ℕ → ℝ) (t : ℕ),
      (∀ n, 0 ≤ a n) ∧ (∀ n, 0 ≤ f n) ∧
        (∀ n, y n ≤ b n + a n * ∑ j ∈ Finset.range n, f j * y j) ∧
        ¬ (y t ≤ b t + a t * ∑ j ∈ Finset.range t,
          b j * f j * ∏ i ∈ Finset.Ico (j + 1) t, (1 + a j * f i)) := by
  let y : ℕ → ℝ := fun n ↦ match n with | 0 => 1 | 1 => 2 | _ => 30
  let b : ℕ → ℝ := fun n ↦ match n with | 0 => 1 | _ => 0
  let a : ℕ → ℝ := fun n ↦ match n with | 0 => 1 | 1 => 2 | _ => 10
  let f : ℕ → ℝ := fun _ ↦ 1
  refine ⟨y, b, a, f, 2, ?_, ?_, ?_, ?_⟩
  · intro n; rcases n with _ | _ | n <;> norm_num [a]
  · intro _; norm_num [f]
  · intro n
    rcases n with _ | _ | n
    · norm_num [y, b, a, f]
    · norm_num [y, b, a, f]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hsum : 0 ≤ ∑ x ∈ Finset.range n, f (x + 2) * y (x + 2) :=
        Finset.sum_nonneg fun x _ ↦ by norm_num [f, y]
      have hy2 : y (n + 1 + 1) = 30 := rfl
      have hb2 : b (n + 1 + 1) = 0 := rfl
      have ha2 : a (n + 1 + 1) = 10 := rfl
      have h0 : f 0 * y 0 = 1 := by norm_num [f, y]
      have h1 : f 1 * y 1 = 2 := by norm_num [f, y]
      rw [hy2, hb2, ha2, h0, h1]
      linarith
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.Ico_succ_singleton,
      Finset.prod_singleton, Finset.Ico_self, Finset.prod_empty, y, b, a, f]
    norm_num

end DiscreteGronwall

section ExponentialBoundedness

variable {d : ℕ}

/-- Discrete Volterra summation equation satisfied by any solution `y` of the second-order
delayed IVP (Lemma 7, lines 701–716):
`y t = φ 0 + t • Δφ 0 - ∑_{j=0}^{t-1} (t - 1 - j) • A (y j) -
  ∑_{j=0}^{t-1} (t - 1 - j) • B (y (j - m)) + ∑_{j=0}^{t-1} (t - 1 - j) • f j`. -/
theorem isDelayedDiscreteSol_volterra_eq {A B : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    {φ : ℤ → EuclideanSpace ℝ (Fin d)} {f : ℕ → EuclideanSpace ℝ (Fin d)}
    {y : ℤ → EuclideanSpace ℝ (Fin d)} (hy : IsDelayedDiscreteSol A B m φ f y) (t : ℕ) :
    y t = φ 0 + (t : ℝ) • fwdDiff φ 0 -
      ∑ j ∈ Finset.range t,
        ((t - 1 - j : ℕ) : ℝ) • ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y j)) -
      ∑ j ∈ Finset.range t,
        ((t - 1 - j : ℕ) : ℝ) •
          ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((j : ℤ) - m))) +
      ∑ j ∈ Finset.range t, ((t - 1 - j : ℕ) : ℝ) • f j := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | k
    · have h0 := hy.2 0 (by omega) (by omega)
      simpa using h0
    · simp only [Nat.zero_add, Nat.cast_one, one_smul, Finset.sum_range_one, tsub_self,
        Nat.cast_zero, zero_smul, sub_zero, add_zero, fwdDiff_def, add_sub_cancel]
      exact hy.2 1 (by omega) (by omega)
    · have hstep := hy.1 k
      rw [fwdDiffSq_eq_sub_two_smul_add] at hstep
      have hcast2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
      have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      have hyk2 : y (k + 2 : ℕ) = (2 : ℝ) • y (k + 1 : ℕ) - y k -
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y k) -
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((k : ℤ) - m)) + f k := by
        rw [hcast2, ← hstep, hcast1]
        norm_num [two_smul]
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hcomb : ∀ g : ℕ → EuclideanSpace ℝ (Fin d),
          (2 : ℝ) • (∑ j ∈ Finset.range (k + 1), ((k + 1 - 1 - j : ℕ) : ℝ) • g j) -
            (∑ j ∈ Finset.range k, ((k - 1 - j : ℕ) : ℝ) • g j) + g k =
          ∑ j ∈ Finset.range (k + 2), ((k + 2 - 1 - j : ℕ) : ℝ) • g j := by
        intro g
        have hLHS1 : (∑ j ∈ Finset.range (k + 1), ((k + 1 - 1 - j : ℕ) : ℝ) • g j) =
            (∑ j ∈ Finset.range k, ((k + 1 - 1 - j : ℕ) : ℝ) • g j) +
              ((k + 1 - 1 - k : ℕ) : ℝ) • g k :=
          Finset.sum_range_succ _ k
        have hRHS1 : (∑ j ∈ Finset.range (k + 2), ((k + 2 - 1 - j : ℕ) : ℝ) • g j) =
            ((∑ j ∈ Finset.range k, ((k + 2 - 1 - j : ℕ) : ℝ) • g j) +
              ((k + 2 - 1 - k : ℕ) : ℝ) • g k) +
              ((k + 2 - 1 - (k + 1) : ℕ) : ℝ) • g (k + 1) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
        rw [hLHS1, hRHS1, smul_add, Finset.smul_sum]
        have hsub_sum : (∑ x ∈ Finset.range k, (2 : ℝ) • ((k + 1 - 1 - x : ℕ) : ℝ) • g x) -
            (∑ j ∈ Finset.range k, ((k - 1 - j : ℕ) : ℝ) • g j) =
            ∑ x ∈ Finset.range k,
              ((2 : ℝ) • ((k + 1 - 1 - x : ℕ) : ℝ) • g x - ((k - 1 - x : ℕ) : ℝ) • g x) :=
          (Finset.sum_sub_distrib _ _).symm
        have hsum_eq : (∑ x ∈ Finset.range k,
            ((2 : ℝ) • ((k + 1 - 1 - x : ℕ) : ℝ) • g x - ((k - 1 - x : ℕ) : ℝ) • g x)) =
            ∑ x ∈ Finset.range k, ((k + 2 - 1 - x : ℕ) : ℝ) • g x := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxk : x + 1 ≤ k := Finset.mem_range.mp hx
          have hc1 : ((k + 1 - 1 - x : ℕ) : ℝ) = (k : ℝ) - (x : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hc0 : ((k - 1 - x : ℕ) : ℝ) = (k : ℝ) - 1 - (x : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          have hc2 : ((k + 2 - 1 - x : ℕ) : ℝ) = (k : ℝ) + 1 - (x : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [smul_smul, hc1, hc0, hc2, ← sub_smul]
          congr 1
          ring
        calc
          (∑ x ∈ Finset.range k, (2 : ℝ) • ((k + 1 - 1 - x : ℕ) : ℝ) • g x) +
              (2 : ℝ) • ((k + 1 - 1 - k : ℕ) : ℝ) • g k -
              (∑ j ∈ Finset.range k, ((k - 1 - j : ℕ) : ℝ) • g j) + g k
              = ((∑ x ∈ Finset.range k, (2 : ℝ) • ((k + 1 - 1 - x : ℕ) : ℝ) • g x) -
                  (∑ j ∈ Finset.range k, ((k - 1 - j : ℕ) : ℝ) • g j)) +
                  (2 : ℝ) • ((k + 1 - 1 - k : ℕ) : ℝ) • g k + g k := by abel
          _ = (∑ x ∈ Finset.range k, ((k + 2 - 1 - x : ℕ) : ℝ) • g x) +
                (2 : ℝ) • ((k + 1 - 1 - k : ℕ) : ℝ) • g k + g k := by rw [hsub_sum, hsum_eq]
          _ = ((∑ j ∈ Finset.range k, ((k + 2 - 1 - j : ℕ) : ℝ) • g j) +
                ((k + 2 - 1 - k : ℕ) : ℝ) • g k) +
                ((k + 2 - 1 - (k + 1) : ℕ) : ℝ) • g (k + 1) := by
              simp only [show k + 1 - 1 - k = 0 by omega,
                show k + 2 - 1 - k = 1 by omega,
                show k + 2 - 1 - (k + 1) = 0 by omega,
                Nat.cast_zero, zero_smul, smul_zero, add_zero, Nat.cast_one, one_smul]
      have h21 : (2 : ℝ) • y (k + 1 : ℕ) - y k =
          (2 : ℝ) • (φ 0 + ((k + 1 : ℕ) : ℝ) • fwdDiff φ 0 -
              ∑ j ∈ Finset.range (k + 1),
                ((k + 1 - 1 - j : ℕ) : ℝ) •
                  ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y j)) -
              ∑ j ∈ Finset.range (k + 1),
                ((k + 1 - 1 - j : ℕ) : ℝ) •
                  ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((j : ℤ) - m))) +
              ∑ j ∈ Finset.range (k + 1), ((k + 1 - 1 - j : ℕ) : ℝ) • f j) -
            (φ 0 + (k : ℝ) • fwdDiff φ 0 -
              ∑ j ∈ Finset.range k,
                ((k - 1 - j : ℕ) : ℝ) •
                  ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y j)) -
              ∑ j ∈ Finset.range k,
                ((k - 1 - j : ℕ) : ℝ) •
                  ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((j : ℤ) - m))) +
              ∑ j ∈ Finset.range k, ((k - 1 - j : ℕ) : ℝ) • f j) := by
        rw [ih1, ih0]
      rw [hyk2, h21]
      have hA := hcomb (fun j ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y j))
      have hB := hcomb (fun j ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((j : ℤ) - m)))
      have hf := hcomb f
      have hk_lin : (2 : ℝ) • (φ 0 + ((k + 1 : ℕ) : ℝ) • fwdDiff φ 0) -
          (φ 0 + (k : ℝ) • fwdDiff φ 0) = φ 0 + ((k + 2 : ℕ) : ℝ) • fwdDiff φ 0 := by
        push_cast
        simp only [add_smul, one_smul, two_smul ℝ]
        abel
      calc
        (2 : ℝ) • (φ 0 + ((k + 1 : ℕ) : ℝ) • fwdDiff φ 0 -
              ∑ j ∈ Finset.range (k + 1),
                ((k + 1 - 1 - j : ℕ) : ℝ) •
                  ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y j)) -
              ∑ j ∈ Finset.range (k + 1),
                ((k + 1 - 1 - j : ℕ) : ℝ) •
                  ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((j : ℤ) - m))) +
              ∑ j ∈ Finset.range (k + 1), ((k + 1 - 1 - j : ℕ) : ℝ) • f j) -
            (φ 0 + (k : ℝ) • fwdDiff φ 0 -
              ∑ j ∈ Finset.range k,
                ((k - 1 - j : ℕ) : ℝ) •
                  ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y j)) -
              ∑ j ∈ Finset.range k,
                ((k - 1 - j : ℕ) : ℝ) •
                  ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((j : ℤ) - m))) +
              ∑ j ∈ Finset.range k, ((k - 1 - j : ℕ) : ℝ) • f j) -
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y k) -
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((k : ℤ) - m)) + f k
          = ((2 : ℝ) • (φ 0 + ((k + 1 : ℕ) : ℝ) • fwdDiff φ 0) - (φ 0 + (k : ℝ) • fwdDiff φ 0)) -
              ((2 : ℝ) • (∑ j ∈ Finset.range (k + 1),
                  ((k + 1 - 1 - j : ℕ) : ℝ) •
                    ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y j))) -
                (∑ j ∈ Finset.range k,
                  ((k - 1 - j : ℕ) : ℝ) •
                    ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y j))) +
                (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y k)) -
              ((2 : ℝ) • (∑ j ∈ Finset.range (k + 1),
                  ((k + 1 - 1 - j : ℕ) : ℝ) •
                    ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((j : ℤ) - m)))) -
                (∑ j ∈ Finset.range k,
                  ((k - 1 - j : ℕ) : ℝ) •
                    ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((j : ℤ) - m)))) +
                (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((k : ℤ) - m))) +
              ((2 : ℝ) • (∑ j ∈ Finset.range (k + 1), ((k + 1 - 1 - j : ℕ) : ℝ) • f j) -
                (∑ j ∈ Finset.range k, ((k - 1 - j : ℕ) : ℝ) • f j) + f k) := by
              simp only [smul_add, smul_sub]
              abel
        _ = φ 0 + ((k + 2 : ℕ) : ℝ) • fwdDiff φ 0 -
              ∑ j ∈ Finset.range (k + 2),
                ((k + 2 - 1 - j : ℕ) : ℝ) •
                  ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y j)) -
              ∑ j ∈ Finset.range (k + 2),
                ((k + 2 - 1 - j : ℕ) : ℝ) •
                  ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((j : ℤ) - m))) +
              ∑ j ∈ Finset.range (k + 2), ((k + 2 - 1 - j : ℕ) : ℝ) • f j := by
              rw [hk_lin, hA, hB, hf]

/-- **Lemma 7**: if `f : ℕ → EuclideanSpace ℝ (Fin d)` is exponentially
bounded, then any solution `y` of the second-order delayed IVP is exponentially bounded on `ℕ`. -/
theorem IsDelayedDiscreteSol.isExpBounded {A B : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    {φ : ℤ → EuclideanSpace ℝ (Fin d)} {f : ℕ → EuclideanSpace ℝ (Fin d)}
    {y : ℤ → EuclideanSpace ℝ (Fin d)} (hy : IsDelayedDiscreteSol A B m φ f y)
    (hf : Analysis.IsExpBounded f) :
    Analysis.IsExpBounded (fun t : ℕ ↦ y t) := by
  rcases hf with ⟨b₁, hb₁, b₂, hb₂, hfb⟩
  let H : ℝ := ∑ k ∈ Finset.range m, ‖φ ((k : ℤ) - m)‖
  let M : ℝ := max (b₁ + 1) (max (‖φ 0‖ + ‖φ 1‖ + 1) (H + 1))
  let r : ℝ := max (max b₂ 1) (4 + ‖A‖ + ‖B‖)
  have hM_pos : 0 < M := by positivity
  have hr1 : 1 ≤ r := (le_max_right _ _).trans (le_max_left _ _)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  refine ⟨M, hM_pos, r, hr_pos, fun t ↦ ?_⟩
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | k
    · dsimp only
      have h0 := hy.2 0 (by omega) (by omega)
      rw [Nat.cast_zero, h0, pow_zero, mul_one]
      have hle : ‖φ 0‖ ≤ ‖φ 0‖ + ‖φ 1‖ + 1 := by linarith [norm_nonneg (φ 1)]
      exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))
    · dsimp only
      have h1 := hy.2 1 (by omega) (by omega)
      rw [Nat.cast_one, h1, pow_one]
      have hle1 : ‖φ 1‖ ≤ M := by
        have hle : ‖φ 1‖ ≤ ‖φ 0‖ + ‖φ 1‖ + 1 := by linarith [norm_nonneg (φ 0)]
        exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))
      calc
        ‖φ 1‖ ≤ M := hle1
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * r := mul_le_mul_of_nonneg_left hr1 hM_pos.le
    · have hstep := hy.1 k
      rw [fwdDiffSq_eq_sub_two_smul_add] at hstep
      have hcast2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
      have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      have hyk2 : y ((k + 2 : ℕ) : ℤ) = (2 : ℕ) • y ((k + 1 : ℕ) : ℤ) - y k -
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y k) -
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((k : ℤ) - m)) + f k := by
        rw [hcast2, ← hstep, hcast1]
        abel
      have hpow_le : ∀ s ≤ k + 1, M * r ^ s ≤ M * r ^ (k + 1) := fun s hs ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 hs) hM_pos.le
      have hy1 : ‖y ((k + 1 : ℕ) : ℤ)‖ ≤ M * r ^ (k + 1) := ih (k + 1) (by omega)
      have hy0 : ‖y k‖ ≤ M * r ^ (k + 1) :=
        (ih k (by omega)).trans (hpow_le k (by omega))
      have hydel : ‖y ((k : ℤ) - m)‖ ≤ M * r ^ (k + 1) := by
        by_cases hmk : m ≤ k
        · have heq : (k : ℤ) - m = ((k - m : ℕ) : ℤ) := by omega
          rw [heq]
          exact (ih (k - m) (by omega)).trans (hpow_le (k - m) (by omega))
        · have hkm : k < m := not_le.mp hmk
          have heq : y ((k : ℤ) - m) = φ ((k : ℤ) - m) := hy.2 _ (by omega) (by omega)
          have hmem : k ∈ Finset.range m := Finset.mem_range.mpr hkm
          have hleH : ‖φ ((k : ℤ) - m)‖ ≤ H :=
            Finset.single_le_sum (f := fun j : ℕ ↦ ‖φ ((j : ℤ) - m)‖)
              (fun _ _ ↦ norm_nonneg _) hmem
          have hleM : ‖φ ((k : ℤ) - m)‖ ≤ M :=
            hleH.trans ((by linarith : H ≤ H + 1).trans
              ((le_max_right _ _).trans (le_max_right _ _)))
          rw [heq]
          exact hleM.trans (by simpa using hpow_le 0 (Nat.zero_le _))
      have hfk : ‖f k‖ ≤ M * r ^ (k + 1) := by
        have hb1M : b₁ ≤ M := (by linarith : b₁ ≤ b₁ + 1).trans (le_max_left _ _)
        have hb2r : b₂ ≤ r := (le_max_left _ _).trans (le_max_left _ _)
        calc
          ‖f k‖ ≤ b₁ * b₂ ^ k := hfb k
          _ ≤ M * r ^ k :=
              mul_le_mul hb1M (pow_le_pow_left₀ hb₂.le hb2r k) (by positivity) hM_pos.le
          _ ≤ M * r ^ (k + 1) := hpow_le k (by omega)
      have hA_op : ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y k)‖ ≤
          ‖A‖ * (M * r ^ (k + 1)) := by
        rw [← matActionCLM_apply]
        exact (norm_matActionCLM_le A (y k)).trans
          (mul_le_mul_of_nonneg_left hy0 (norm_nonneg A))
      have hB_op : ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((k : ℤ) - m))‖ ≤
          ‖B‖ * (M * r ^ (k + 1)) := by
        rw [← matActionCLM_apply]
        exact (norm_matActionCLM_le B (y ((k : ℤ) - m))).trans
          (mul_le_mul_of_nonneg_left hydel (norm_nonneg B))
      have hr4 : 4 + ‖A‖ + ‖B‖ ≤ r := le_max_right _ _
      calc
        ‖y ((k + 2 : ℕ) : ℤ)‖
            ≤ ‖(2 : ℕ) • y ((k + 1 : ℕ) : ℤ) - y k -
                (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y k) -
                (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((k : ℤ) - m))‖ +
              ‖f k‖ := by rw [hyk2]; exact norm_add_le _ _
        _ ≤ ‖(2 : ℕ) • y ((k + 1 : ℕ) : ℤ) - y k -
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y k)‖ +
            ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((k : ℤ) - m))‖ + ‖f k‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ‖(2 : ℕ) • y ((k + 1 : ℕ) : ℤ) - y k‖ +
            ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y k)‖ +
            ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((k : ℤ) - m))‖ + ‖f k‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ‖(2 : ℕ) • y ((k + 1 : ℕ) : ℤ)‖ + ‖y k‖ +
            ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y k)‖ +
            ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((k : ℤ) - m))‖ + ‖f k‖ := by
            gcongr; exact norm_sub_le _ _
        _ = 2 * ‖y ((k + 1 : ℕ) : ℤ)‖ + ‖y k‖ +
            ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y k)‖ +
            ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((k : ℤ) - m))‖ + ‖f k‖ := by
            rw [← Nat.cast_smul_eq_nsmul ℝ 2, norm_smul, Real.norm_natCast]
            norm_num
        _ ≤ 2 * (M * r ^ (k + 1)) + M * r ^ (k + 1) + ‖A‖ * (M * r ^ (k + 1)) +
            ‖B‖ * (M * r ^ (k + 1)) + M * r ^ (k + 1) := by
            gcongr
        _ = (4 + ‖A‖ + ‖B‖) * (M * r ^ (k + 1)) := by ring
        _ ≤ r * (M * r ^ (k + 1)) :=
            mul_le_mul_of_nonneg_right hr4 (by positivity)
        _ = M * r ^ (k + 2) := by rw [pow_succ']; ring

end ExponentialBoundedness

section ResolventIdentities

/-- **Lemma 5 (noncommutative polynomial expansion)**:
`(A + (z ^ m)⁻¹ • B) ^ t = ∑ i ∈ Finset.range (t + 1), (z ^ (i * m))⁻¹ • Q(t + 1; i)`. -/
theorem add_zPow_inv_smul_pow {𝕜 R : Type*} [Field 𝕜] [Ring R] [Algebra 𝕜 R]
    (z : 𝕜) (A B : R) (m t : ℕ) :
    (A + (z ^ m)⁻¹ • B) ^ t =
      ∑ i ∈ Finset.range (t + 1), (z ^ (i * m))⁻¹ • determiningMatrix A B (t + 1) i := by
  rw [add_smul_pow_eq_sum_determiningMatrix (z ^ m)⁻¹ A B t]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inv_pow, ← pow_mul, mul_comm m i, inv_pow]

/-- One-step delayed linear operator `(L_{A, B, m} x)(s) = A • x(s) + B • x(s - m)` on `ℤ → E`
(Lemma 5, identity 1). -/
@[expose]
def delayShiftOp {R E : Type*} [Semiring R] [AddCommGroup E] [Module R E]
    (A B : R) (m : ℕ) (x : ℤ → E) (s : ℤ) : E :=
  A • x s + B • x (s - m)

/-- Definitional unfolding of `delayShiftOp`. -/
theorem delayShiftOp_def {R E : Type*} [Semiring R] [AddCommGroup E] [Module R E]
    (A B : R) (m : ℕ) (x : ℤ → E) (s : ℤ) :
    delayShiftOp A B m x s = A • x s + B • x (s - m) :=
  rfl

/-- **Lemma 5, identity (1) (repaired)**: the `t`-fold iterate of `delayShiftOp A B m` expands
over `0 ≤ i ≤ t` with coefficients `Q(t + 1; i)` and delays `i * m`. -/
theorem delayShiftOp_iterate_eq_sum_determiningMatrix {R E : Type*} [Ring R]
    [AddCommGroup E] [Module R E] (A B : R) (m t : ℕ) (x : ℤ → E) (s : ℤ) :
    (delayShiftOp A B m)^[t] x s =
      ∑ i ∈ Finset.range (t + 1), determiningMatrix A B (t + 1) i • x (s - (i : ℤ) * m) := by
  induction t generalizing x s with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', delayShiftOp_def, ih, ih,
      Finset.smul_sum, Finset.smul_sum]
    have hA : (∑ i ∈ Finset.range (t + 1),
        A • (determiningMatrix A B (t + 1) (i : ℤ) • x (s - (i : ℤ) * m))) =
        ∑ i ∈ Finset.range (t + 2),
          (A * determiningMatrix A B (t + 1) (i : ℤ)) • x (s - (i : ℤ) * m) := by
      conv_rhs => rw [Finset.sum_range_succ]
      rw [determiningMatrix_eq_zero_of_le A B (t + 1) (le_refl ((t + 1 : ℕ) : ℤ)), mul_zero,
        zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
    have hB : (∑ i ∈ Finset.range (t + 1),
        B • (determiningMatrix A B (t + 1) (i : ℤ) • x (s - (m : ℤ) - (i : ℤ) * m))) =
        ∑ i ∈ Finset.range (t + 2),
          (B * determiningMatrix A B (t + 1) ((i : ℤ) - 1)) • x (s - (i : ℤ) * m) := by
      conv_rhs => rw [Finset.sum_range_succ']
      rw [Nat.cast_zero, zero_sub, determiningMatrix_eq_zero_of_neg A B (t + 1) (by omega),
        mul_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by omega
      have harg : s - (m : ℤ) - (i : ℤ) * m = s - ((i + 1 : ℕ) : ℤ) * m := by push_cast; ring
      rw [hsub, harg, smul_smul]
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [determiningMatrix_succ_succ, add_smul]

/-- Counterexample to Lemma 5(1)'s `i(m + 1) ≤ t` and `Q(t + 1 - im; i)` formula (line 471):
for `d = 1, A = 1, B = 1, m = 1, t = 1, x(s) = 1`, `(L_{1,1,1}^{[1]} x)(0) = 2 ≠ 1`. -/
theorem not_delayShiftOp_trunc_paper :
    ∃ (A B : Matrix (Fin 1) (Fin 1) ℝ) (m t : ℕ)
      (x : ℤ → EuclideanSpace ℝ (Fin 1)) (s : ℤ),
      (delayShiftOp (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) A)
          (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) B) m)^[t] x s ≠
        ∑ i ∈ (Finset.range (t + 1)).filter (fun i ↦ i * (m + 1) ≤ t),
          (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)
            (determiningMatrix A B (t + 1 - i * m) i)) (x (s - (i : ℤ) * m)) := by
  let x : ℤ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
  refine ⟨1, 1, 1, 1, x, 0, ?_⟩
  have hsum : (∑ i ∈ (Finset.range (1 + 1)).filter (fun i ↦ i * (1 + 1) ≤ 1),
      (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)
        (determiningMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (1 + 1 - i * 1) i))
        (x (0 - (i : ℤ) * 1))) = EuclideanSpace.single 0 1 := by
    rw [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_one]
    simp [determiningMatrix_succ_zero, x]
  rw [hsum]
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  simp [delayShiftOp_def, x] at h0

/-- Counterexample to Lemma 2(5) at `l = 0` (lines 238–245): at `l = 0`, the binomial sequence
`t ↦ \binom{t - 1}{-1} \sigma(t)` is identically zero, whereas `(z - 1)^{-0} = 1`. -/
theorem not_zTransform_choose_zero :
    ∃ z : ℝ, 1 < z ∧
      Analysis.zTransform
        (fun t : ℕ ↦ if 0 ≤ (t : ℤ) then (0 : ℝ) else 0) z ≠ (z - 1)⁻¹ ^ (0 : ℕ) := by
  refine ⟨2, by norm_num, ?_⟩
  simp [Analysis.zTransform_def]

/-- Counterexample to Lemma 5's `i(m + 1) ≤ t` truncation (lines 471–474):
at `t = 1, m = 1, z = 2`, `(A + z^{-1} B)^1 = A + \frac{1}{2} B ≠ A`
(the `i = 1` summand satisfies `1 \cdot (1 + 1) = 2 > 1`). -/
theorem not_polynomial_trunc_paper :
    ∃ (A B : Matrix (Fin 1) (Fin 1) ℝ) (z : ℝ) (m t : ℕ),
      0 < z ∧
        (A + (z ^ m)⁻¹ • B) ^ t ≠
          ∑ i ∈ (Finset.range (t + 1)).filter (fun i ↦ i * (m + 1) ≤ t),
            (z ^ (i * m))⁻¹ • determiningMatrix A B (t + 1) i := by
  refine ⟨0, 1, 2, 1, 1, by norm_num, ?_⟩
  have hsum : (∑ i ∈ (Finset.range (1 + 1)).filter (fun i ↦ i * (1 + 1) ≤ 1),
      ((2 : ℝ) ^ (i * 1))⁻¹ •
        determiningMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 (1 + 1) i) = 0 := by
    rw [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_one]
    simp [determiningMatrix_succ_zero]
  rw [hsum]
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp at h00

variable {R : Type*} [NormedRing R] [NormOneClass R]

private lemma norm_delayedSin_sub_one_le_pow (A B : R) (m t : ℕ) :
    ‖delayedSin A B m ((t : ℤ) - 1)‖ ≤ 1 * (4 * (1 + ‖A‖ + ‖B‖)) ^ t := by
  rcases t with _ | t
  · simp
  · have hsub : (((t + 1 : ℕ) : ℤ) - 1) = (t : ℤ) := by omega
    simp only [hsub, one_mul]
    refine ((norm_delayedSin_le A B m t).trans (delayedSinBound_le_pow A B m t)).trans ?_
    exact pow_le_pow_right₀ (by have := norm_nonneg A; have := norm_nonneg B; linarith)
      (Nat.le_succ t)

private lemma norm_delayedSin_sub_nat_le_pow (A B : R) (m k t : ℕ) :
    ‖delayedSin A B m ((t : ℤ) - k - 1)‖ ≤ 1 * (4 * (1 + ‖A‖ + ‖B‖)) ^ t := by
  by_cases htk : k + 1 ≤ t
  · have hsub : (t : ℤ) - (k : ℤ) - 1 = (((t - k : ℕ) : ℤ) - 1) := by omega
    rw [hsub]
    calc
      ‖delayedSin A B m (((t - k : ℕ) : ℤ) - 1)‖ ≤ 1 * (4 * (1 + ‖A‖ + ‖B‖)) ^ (t - k) :=
        norm_delayedSin_sub_one_le_pow A B m (t - k)
      _ ≤ 1 * (4 * (1 + ‖A‖ + ‖B‖)) ^ t := by
        gcongr
        · have := norm_nonneg A; have := norm_nonneg B; linarith
        · exact Nat.sub_le t k
  · rw [delayedSin_of_nonpos A B m (by omega), norm_zero]
    positivity

omit [NormOneClass R] in
private lemma four_mul_one_add_norm_nonneg (A B : R) :
    0 ≤ 4 * (1 + ‖A‖ + ‖B‖) := by
  have := norm_nonneg A
  have := norm_nonneg B
  positivity

omit [NormOneClass R] in
private lemma four_mul_one_add_norm_lt_norm (A B : R) {z : ℝ}
    (hz : max 2 (4 * (1 + ‖A‖ + ‖B‖)) < z) :
    4 * (1 + ‖A‖ + ‖B‖) < ‖z‖ := by
  have hzr : 4 * (1 + ‖A‖ + ‖B‖) < z := (le_max_right _ _).trans_lt hz
  have hz2 : 2 < z := (le_max_left _ _).trans_lt hz
  rw [Real.norm_of_nonneg (by linarith)]
  exact hzr

/-- Exponential boundedness of `t ↦ delayedSin A B m ((t : ℤ) - 1)` on `ℕ`. -/
theorem isExpBounded_delayedSin_sub_one (A B : R) (m : ℕ) :
    Analysis.IsExpBounded (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - 1)) :=
  Analysis.IsExpBounded.of_norm_le_mul_pow zero_le_one
    (four_mul_one_add_norm_nonneg A B)
    (norm_delayedSin_sub_one_le_pow A B m)

/-- Exponential boundedness of `t ↦ delayedSin A B m ((t : ℤ) - k - 1)` on `ℕ`. -/
theorem isExpBounded_delayedSin_sub_nat (A B : R) (m k : ℕ) :
    Analysis.IsExpBounded (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - k - 1)) :=
  Analysis.IsExpBounded.of_norm_le_mul_pow zero_le_one
    (four_mul_one_add_norm_nonneg A B)
    (norm_delayedSin_sub_nat_le_pow A B m k)

/-- Exponential boundedness of `t ↦ delayedSin A B m t` on `ℕ`. -/
theorem isExpBounded_delayedSin_nat (A B : R) (m : ℕ) :
    Analysis.IsExpBounded (fun t : ℕ ↦ delayedSin A B m t) := by
  simpa using (isExpBounded_delayedSin_sub_one A B m).shift 1

/-- Exponential boundedness of `t ↦ delayedCos A B m t` on `ℕ`. -/
theorem isExpBounded_delayedCos_nat (A B : R) (m : ℕ) :
    Analysis.IsExpBounded (fun t : ℕ ↦ delayedCos A B m t) := by
  refine Analysis.IsExpBounded.of_norm_le_mul_pow zero_le_one
    (four_mul_one_add_norm_nonneg A B) fun t ↦ ?_
  rw [one_mul]
  exact (norm_delayedCos_le A B m t).trans (delayedCosBound_le_pow A B m t)

/-- Characteristic matrix polynomial `(z - 1)^2 I + A + z^{-m} B` in a normed `ℝ`-algebra. -/
@[expose]
noncomputable def characteristicPoly [NormedAlgebra ℝ R] (A B : R) (m : ℕ) (z : ℝ) : R :=
  ((z - 1) ^ 2) • (1 : R) + A + (z ^ m)⁻¹ • B

omit [NormOneClass R] in
/-- Definitional unfolding of `characteristicPoly`. -/
theorem characteristicPoly_def [NormedAlgebra ℝ R] (A B : R) (m : ℕ) (z : ℝ) :
    characteristicPoly A B m z = ((z - 1) ^ 2) • (1 : R) + A + (z ^ m)⁻¹ • B :=
  rfl

omit [NormOneClass R] in
/-- In a complete normed `ℝ`-algebra, `characteristicPoly A B m z` is invertible (`IsUnit`)
whenever `max 2 (2 + ‖A‖ + ‖B‖) < z`. -/
theorem isUnit_characteristicPoly [NormedAlgebra ℝ R] [CompleteSpace R] (A B : R) (m : ℕ)
    {z : ℝ} (hz : max 2 (2 + ‖A‖ + ‖B‖) < z) :
    IsUnit (characteristicPoly A B m z) := by
  have hz2 : 2 < z := (le_max_left _ _).trans_lt hz
  have hzAB : 2 + ‖A‖ + ‖B‖ < z := (le_max_right _ _).trans_lt hz
  have hz1_pos : 0 < z - 1 := by linarith
  have hz_pos : 0 < z := by linarith
  have hsq_pos : 0 < (z - 1) ^ 2 := sq_pos_of_pos hz1_pos
  have hsq_gt : 1 + ‖A‖ + ‖B‖ < (z - 1) ^ 2 := by nlinarith
  let C : R := -(((z - 1) ^ 2)⁻¹ • (A + (z ^ m)⁻¹ • B))
  have hC_norm : ‖C‖ < 1 := by
    have hzm1 : 1 ≤ z ^ m := one_le_pow₀ (by linarith)
    have hzm_inv : |(z ^ m)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ hzm1
    calc
      ‖C‖ = ((z - 1) ^ 2)⁻¹ * ‖A + (z ^ m)⁻¹ • B‖ := by
        simp only [C, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsq_pos]
      _ ≤ ((z - 1) ^ 2)⁻¹ * (‖A‖ + ‖(z ^ m)⁻¹ • B‖) := by gcongr; exact norm_add_le _ _
      _ = ((z - 1) ^ 2)⁻¹ * (‖A‖ + |(z ^ m)⁻¹| * ‖B‖) := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ((z - 1) ^ 2)⁻¹ * (‖A‖ + 1 * ‖B‖) := by gcongr
      _ < ((z - 1) ^ 2)⁻¹ * (z - 1) ^ 2 := by
        refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hsq_pos)
        linarith
      _ = 1 := inv_mul_cancel₀ hsq_pos.ne'
  have hfac : characteristicPoly A B m z = ((z - 1) ^ 2) • (1 - C) := by
    simp only [characteristicPoly_def, C, sub_neg_eq_add, smul_add]
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hsq_pos.ne', one_smul, one_smul, add_assoc]
  have hzsq : IsUnit ((z - 1) ^ 2) := hsq_pos.ne'.isUnit
  let u := hzsq.unit • (Units.oneSub C hC_norm)
  exact ⟨u, by simp [u, Units.smul_def, IsUnit.unit_spec, hfac]⟩

/-- **Lemma 5, identity (3)**: for `1 ≤ m` and `max 2 (4 * (1 + ‖A‖ + ‖B‖)) < z`,
`characteristicPoly A B m z * \mathcal{Z}\{t \mapsto \mathrm{Sin}^{A,B}(t - 1)\}(z) = 1`. -/
theorem characteristicPoly_mul_zTransform_delayedSin_sub_one [NormedAlgebra ℝ R] [CompleteSpace R]
    (A B : R) {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : max 2 (4 * (1 + ‖A‖ + ‖B‖)) < z) :
    characteristicPoly A B m z *
      Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - 1)) z = 1 := by
  let r : ℝ := 4 * (1 + ‖A‖ + ‖B‖)
  have hr_nonneg : 0 ≤ r := four_mul_one_add_norm_nonneg A B
  have hzr_norm : r < ‖z‖ := four_mul_one_add_norm_lt_norm A B hz
  let S : ℕ → R := fun t ↦ delayedSin A B m ((t : ℤ) - 1)
  have hS_bound : ∀ t : ℕ, ‖S t‖ ≤ 1 * r ^ t := norm_delayedSin_sub_one_le_pow A B m
  have hS0 : S 0 = 0 := by simp [S]
  have hS1 : S 1 = 0 := by simp [S]
  have hS2 : S 2 = 1 := by simp [S]
  have hrec : ∀ t : ℕ,
      S (t + 2) - (2 : ℝ) • S (t + 1) + S t + A * S t +
        B * delayedSin A B m ((t : ℤ) - 1 - m) =
        if t = 0 then (1 : R) else 0 := by
    intro t
    rcases t with _ | k
    · simp only [zero_add, hS2, hS1, hS0, smul_zero, sub_zero, add_zero, mul_zero,
        Nat.cast_zero, zero_sub, ↓reduceIte]
      have hneg : -(1 : ℤ) - (m : ℤ) ≤ 0 := by omega
      rw [delayedSin_of_nonpos A B m hneg, mul_zero, add_zero]
    · have hk_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne]
      have hdiff := fwdDiffSq_delayedSin A B m (t := (k : ℤ)) (Nat.cast_nonneg k)
      rw [fwdDiffSq_eq_sub_two_smul_add] at hdiff
      have h2 : S (k + 1 + 2) = delayedSin A B m ((k : ℤ) + 2) := by
        simp only [S]; congr 1; omega
      have h1 : S (k + 1 + 1) = delayedSin A B m ((k : ℤ) + 1) := by
        simp only [S]; congr 1; omega
      have h0 : S (k + 1) = delayedSin A B m (k : ℤ) := by
        simp only [S]; congr 1; omega
      have hm_arg : ((k + 1 : ℕ) : ℤ) - 1 - (m : ℤ) = (k : ℤ) - m := by omega
      rw [h2, h1, h0, hm_arg, two_smul ℝ, ← two_nsmul]
      calc
        delayedSin A B m ((k : ℤ) + 2) - 2 • delayedSin A B m ((k : ℤ) + 1) +
            delayedSin A B m (k : ℤ) + A * delayedSin A B m (k : ℤ) +
            B * delayedSin A B m ((k : ℤ) - m)
            = -(A * delayedSin A B m (k : ℤ)) - B * delayedSin A B m ((k : ℤ) - m) +
                A * delayedSin A B m (k : ℤ) + B * delayedSin A B m ((k : ℤ) - m) := by
              rw [hdiff]
        _ = 0 := by abel
  have hzt_eq : Analysis.zTransform (fun t : ℕ ↦
      S (t + 2) - (2 : ℝ) • S (t + 1) + S t + A * S t +
        B * delayedSin A B m ((t : ℤ) - 1 - m)) z = 1 := by
    have hfun : (fun t : ℕ ↦
        S (t + 2) - (2 : ℝ) • S (t + 1) + S t + A * S t +
          B * delayedSin A B m ((t : ℤ) - 1 - m)) =
        fun t : ℕ ↦ if t = 0 then (1 : R) else 0 := funext hrec
    rw [hfun, Analysis.zTransform_single 0 (1 : R) z]
    simp
  have hS_shift2 : Analysis.zTransform (fun t : ℕ ↦ S (t + 2)) z =
      (z ^ 2) • Analysis.zTransform S z := by
    rw [Analysis.zTransform_shift zero_le_one hr_nonneg hS_bound 2 hzr_norm]
    simp [Finset.sum_range_succ, hS0, hS1]
  have hS_shift1 : Analysis.zTransform (fun t : ℕ ↦ S (t + 1)) z = z • Analysis.zTransform S z := by
    rw [Analysis.zTransform_shift zero_le_one hr_nonneg hS_bound 1 hzr_norm]
    simp [hS0]
  have hS_del : Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - 1 - m)) z =
      (z ^ m)⁻¹ • Analysis.zTransform S z := by
    have hsub_eq : (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - 1 - m)) =
        fun t : ℕ ↦ delayedSin A B m (((t : ℤ) - m) - 1) := by
      funext t; congr 1; ring
    rw [hsub_eq, Analysis.zTransform_int_sub (fun k : ℤ ↦ delayedSin A B m (k - 1))
      zero_le_one hr_nonneg hS_bound m hzr_norm]
    have hhist : (∑ k ∈ Finset.Icc 1 m, z ^ k • delayedSin A B m (-(k : ℤ) - 1)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [delayedSin_of_nonpos A B m (by omega), smul_zero]
    rw [hhist, add_zero]
  have hS_del_bound : ∀ t : ℕ, ‖delayedSin A B m ((t : ℤ) - 1 - m)‖ ≤ 1 * r ^ t := by
    intro t
    have heq : (t : ℤ) - 1 - (m : ℤ) = (t : ℤ) - (m : ℤ) - 1 := by ring
    rw [heq]
    exact norm_delayedSin_sub_nat_le_pow A B m m t
  have hS1_bound : ∀ t : ℕ, ‖S (t + 1)‖ ≤ (1 * r ^ 1) * r ^ t := fun t ↦ by
    calc
      ‖S (t + 1)‖ ≤ 1 * r ^ (t + 1) := hS_bound (t + 1)
      _ = (1 * r ^ 1) * r ^ t := by rw [pow_add]; ring
  have hS2_bound : ∀ t : ℕ, ‖S (t + 2)‖ ≤ (1 * r ^ 2) * r ^ t := fun t ↦ by
    calc
      ‖S (t + 2)‖ ≤ 1 * r ^ (t + 2) := hS_bound (t + 2)
      _ = (1 * r ^ 2) * r ^ t := by rw [pow_add]; ring
  have hlin1 : Analysis.zTransform (fun t : ℕ ↦ S (t + 2) - (2 : ℝ) • S (t + 1)) z =
      (z ^ 2 - 2 * z) • Analysis.zTransform S z := by
    have hsub := Analysis.zTransform_linear (1 : ℝ) (-2 : ℝ)
      (by positivity) hr_nonneg hS2_bound (by positivity) hr_nonneg hS1_bound
      hzr_norm hzr_norm
    have hfun : (fun t : ℕ ↦ (1 : ℝ) • S (t + 2) + (-2 : ℝ) • S (t + 1)) =
        fun t : ℕ ↦ S (t + 2) - (2 : ℝ) • S (t + 1) := by
      funext t; simp [sub_eq_add_neg]
    rw [← hfun, hsub, hS_shift2, hS_shift1, one_smul, smul_smul, ← add_smul]
    congr 1
    ring
  have h12_bound : ∀ t : ℕ,
      ‖S (t + 2) - (2 : ℝ) • S (t + 1)‖ ≤ (r ^ 2 + 2 * r) * r ^ t := fun t ↦ by
    calc
      ‖S (t + 2) - (2 : ℝ) • S (t + 1)‖ ≤ ‖S (t + 2)‖ + ‖(2 : ℝ) • S (t + 1)‖ := norm_sub_le _ _
      _ = ‖S (t + 2)‖ + 2 * ‖S (t + 1)‖ := by rw [norm_smul, Real.norm_ofNat]
      _ ≤ 1 * r ^ (t + 2) + 2 * (1 * r ^ (t + 1)) := add_le_add (hS_bound _)
          (mul_le_mul_of_nonneg_left (hS_bound _) zero_le_two)
      _ = (r ^ 2 + 2 * r) * r ^ t := by rw [pow_add, pow_add]; ring
  have hlin2 : Analysis.zTransform (fun t : ℕ ↦ S (t + 2) - (2 : ℝ) • S (t + 1) + S t) z =
      ((z - 1) ^ 2) • Analysis.zTransform S z := by
    rw [Analysis.zTransform_add (by positivity) hr_nonneg h12_bound zero_le_one hr_nonneg hS_bound
      hzr_norm hzr_norm, hlin1]
    calc
      (z ^ 2 - 2 * z) • Analysis.zTransform S z + Analysis.zTransform S z
          = (z ^ 2 - 2 * z) • Analysis.zTransform S z + (1 : ℝ) • Analysis.zTransform S z := by
              rw [one_smul]
      _ = (z ^ 2 - 2 * z + 1) • Analysis.zTransform S z := (add_smul _ _ _).symm
      _ = ((z - 1) ^ 2) • Analysis.zTransform S z := by congr 1; ring
  have h123_bound : ∀ t : ℕ, ‖S (t + 2) - (2 : ℝ) • S (t + 1) + S t‖ ≤
      (r ^ 2 + 2 * r + 1) * r ^ t := fun t ↦ by
    calc
      ‖S (t + 2) - (2 : ℝ) • S (t + 1) + S t‖
          ≤ ‖S (t + 2) - (2 : ℝ) • S (t + 1)‖ + ‖S t‖ := norm_add_le _ _
      _ ≤ (r ^ 2 + 2 * r) * r ^ t + 1 * r ^ t := add_le_add (h12_bound t) (hS_bound t)
      _ = (r ^ 2 + 2 * r + 1) * r ^ t := by ring
  have hAS_bound : ∀ t : ℕ, ‖A * S t‖ ≤ ‖A‖ * r ^ t := fun t ↦ by
    calc
      ‖A * S t‖ ≤ ‖A‖ * ‖S t‖ := norm_mul_le _ _
      _ ≤ ‖A‖ * (1 * r ^ t) := mul_le_mul_of_nonneg_left (hS_bound t) (norm_nonneg A)
      _ = ‖A‖ * r ^ t := by ring
  have hlin3 : Analysis.zTransform (fun t : ℕ ↦
      S (t + 2) - (2 : ℝ) • S (t + 1) + S t + A * S t) z =
      (((z - 1) ^ 2) • (1 : R) + A) * Analysis.zTransform S z := by
    rw [Analysis.zTransform_add (by positivity) hr_nonneg h123_bound (norm_nonneg A) hr_nonneg
      hAS_bound hzr_norm hzr_norm, hlin2,
      Analysis.zTransform_mul_left A zero_le_one hr_nonneg hS_bound hzr_norm,
      add_mul, smul_mul_assoc, one_mul]
  have h1234_bound : ∀ t : ℕ, ‖S (t + 2) - (2 : ℝ) • S (t + 1) + S t + A * S t‖ ≤
      (r ^ 2 + 2 * r + 1 + ‖A‖) * r ^ t := fun t ↦ by
    calc
      ‖S (t + 2) - (2 : ℝ) • S (t + 1) + S t + A * S t‖
          ≤ ‖S (t + 2) - (2 : ℝ) • S (t + 1) + S t‖ + ‖A * S t‖ := norm_add_le _ _
      _ ≤ (r ^ 2 + 2 * r + 1) * r ^ t + ‖A‖ * r ^ t := add_le_add (h123_bound t) (hAS_bound t)
      _ = (r ^ 2 + 2 * r + 1 + ‖A‖) * r ^ t := by ring
  have hB_bound : ∀ t : ℕ, ‖B * delayedSin A B m ((t : ℤ) - 1 - m)‖ ≤ ‖B‖ * r ^ t := fun t ↦ by
    calc
      ‖B * delayedSin A B m ((t : ℤ) - 1 - m)‖ ≤ ‖B‖ * ‖delayedSin A B m ((t : ℤ) - 1 - m)‖ :=
        norm_mul_le _ _
      _ ≤ ‖B‖ * (1 * r ^ t) := mul_le_mul_of_nonneg_left (hS_del_bound t) (norm_nonneg B)
      _ = ‖B‖ * r ^ t := by ring
  have hlin4 : Analysis.zTransform (fun t : ℕ ↦
      S (t + 2) - (2 : ℝ) • S (t + 1) + S t + A * S t +
        B * delayedSin A B m ((t : ℤ) - 1 - m)) z =
      characteristicPoly A B m z * Analysis.zTransform S z := by
    rw [Analysis.zTransform_add (by positivity) hr_nonneg h1234_bound (norm_nonneg B) hr_nonneg
      hB_bound hzr_norm hzr_norm, hlin3,
      Analysis.zTransform_mul_left B zero_le_one hr_nonneg hS_del_bound hzr_norm,
      hS_del, characteristicPoly_def, add_mul, add_mul, mul_smul_comm, ← smul_mul_assoc,
      ← add_mul]
  exact hlin4.symm.trans hzt_eq

/-- **Lemma 5, identity (4)**: for `1 ≤ m`, `k : ℕ`, and `max 2 (4 * (1 + ‖A‖ + ‖B‖)) < z`,
`characteristicPoly A B m z * \mathcal{Z}\{t \mapsto \mathrm{Sin}^{A,B}(t - k - 1)\}(z) =
  (z^k)^{-1} 1`. -/
theorem characteristicPoly_mul_zTransform_delayedSin_sub_nat
    [NormedAlgebra ℝ R] [CompleteSpace R]
    (A B : R) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {z : ℝ} (hz : max 2 (4 * (1 + ‖A‖ + ‖B‖)) < z) :
    characteristicPoly A B m z *
      Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - k - 1)) z =
      (z ^ k)⁻¹ • (1 : R) := by
  have hshift : Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - k - 1)) z =
      (z ^ k)⁻¹ • Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - 1)) z := by
    have hsub_eq : (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - k - 1)) =
        fun t : ℕ ↦ delayedSin A B m (((t : ℤ) - k) - 1) := by
      funext t; congr 1
    rw [hsub_eq, Analysis.zTransform_int_sub (fun n : ℤ ↦ delayedSin A B m (n - 1))
      zero_le_one (four_mul_one_add_norm_nonneg A B) (norm_delayedSin_sub_one_le_pow A B m) k
      (four_mul_one_add_norm_lt_norm A B hz)]
    have hhist : (∑ j ∈ Finset.Icc 1 k, z ^ j • delayedSin A B m (-(j : ℤ) - 1)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [delayedSin_of_nonpos A B m (by omega), smul_zero]
    rw [hhist, add_zero]
  rw [hshift, mul_smul_comm,
    characteristicPoly_mul_zTransform_delayedSin_sub_one A B hm hz]

/-- **Lemma 5, unshifted sine resolvent**: for `1 ≤ m` and `max 2 (4 * (1 + ‖A‖ + ‖B‖)) < z`,
`characteristicPoly A B m z * \mathcal{Z}\{t \mapsto \mathrm{Sin}^{A,B}(t)\}(z) = z \cdot 1`. -/
theorem characteristicPoly_mul_zTransform_delayedSin_nat [NormedAlgebra ℝ R] [CompleteSpace R]
    (A B : R) {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : max 2 (4 * (1 + ‖A‖ + ‖B‖)) < z) :
    characteristicPoly A B m z *
      Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m t) z = z • (1 : R) := by
  have hshift : Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m t) z =
      z • Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - 1)) z := by
    have hfun : (fun t : ℕ ↦ delayedSin A B m t) =
        fun t : ℕ ↦ delayedSin A B m (((t + 1 : ℕ) : ℤ) - 1) := by
      funext t; congr 1; omega
    rw [hfun, Analysis.zTransform_shift zero_le_one (four_mul_one_add_norm_nonneg A B)
      (norm_delayedSin_sub_one_le_pow A B m) 1 (four_mul_one_add_norm_lt_norm A B hz)]
    simp
  rw [hshift, mul_smul_comm,
    characteristicPoly_mul_zTransform_delayedSin_sub_one A B hm hz]

/-- **Lemma 5, identity (5)**: for `1 ≤ m` and `max 2 (4 * (1 + ‖A‖ + ‖B‖)) < z`,
`characteristicPoly A B m z * \mathcal{Z}\{t \mapsto \mathrm{Cos}^{A,B}(t)\}(z) =
  (z (z - 1)) \cdot 1`. -/
theorem characteristicPoly_mul_zTransform_delayedCos_nat
    [NormedAlgebra ℝ R] [CompleteSpace R]
    (A B : R) {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : max 2 (4 * (1 + ‖A‖ + ‖B‖)) < z) :
    characteristicPoly A B m z *
      Analysis.zTransform (fun t : ℕ ↦ delayedCos A B m t) z = (z * (z - 1)) • (1 : R) := by
  let r : ℝ := 4 * (1 + ‖A‖ + ‖B‖)
  have hr_nonneg : 0 ≤ r := four_mul_one_add_norm_nonneg A B
  have hzr_norm : r < ‖z‖ := four_mul_one_add_norm_lt_norm A B hz
  have hsin_bound : ∀ t : ℕ, ‖delayedSin A B m t‖ ≤ 1 * r ^ t := fun t ↦ by
    rw [one_mul]
    exact (norm_delayedSin_le A B m t).trans (delayedSinBound_le_pow A B m t)
  have hsin1_bound : ∀ t : ℕ,
      ‖delayedSin A B m ((t : ℤ) + 1)‖ ≤ (1 * r ^ 1) * r ^ t := fun t ↦ by
    have heq : (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) := by omega
    rw [heq]
    calc
      ‖delayedSin A B m (t + 1)‖ ≤ 1 * r ^ (t + 1) := hsin_bound (t + 1)
      _ = (1 * r ^ 1) * r ^ t := by rw [pow_add]; ring
  have hcos_eq : Analysis.zTransform (fun t : ℕ ↦ delayedCos A B m t) z =
      (z - 1) • Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m t) z := by
    have hfun : (fun t : ℕ ↦ delayedCos A B m t) =
        fun t : ℕ ↦ (1 : ℝ) • delayedSin A B m ((t : ℤ) + 1) + (-1 : ℝ) • delayedSin A B m t := by
      funext t
      rw [← fwdDiff_delayedSin A B m t, fwdDiff_def]
      simp [sub_eq_add_neg]
    have hshift1 : Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) + 1)) z =
        z • Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m t) z := by
      have hf1 : (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) + 1)) =
          fun t : ℕ ↦ delayedSin A B m ((t + 1 : ℕ) : ℤ) := by
        funext t; congr 1
      rw [hf1, Analysis.zTransform_shift zero_le_one hr_nonneg hsin_bound 1 hzr_norm]
      simp
    rw [hfun, Analysis.zTransform_linear (1 : ℝ) (-1 : ℝ)
      (by positivity) hr_nonneg hsin1_bound zero_le_one hr_nonneg hsin_bound
      hzr_norm hzr_norm, hshift1, one_smul, ← add_smul]
    congr 1
  rw [hcos_eq, mul_smul_comm,
    characteristicPoly_mul_zTransform_delayedSin_nat A B hm hz, smul_smul, mul_comm (z - 1) z]

omit [NormOneClass R] in
private lemma isUnit_characteristicPoly_of_four_lt [NormedAlgebra ℝ R] [CompleteSpace R]
    (A B : R) (m : ℕ) {z : ℝ} (hz : max 2 (4 * (1 + ‖A‖ + ‖B‖)) < z) :
    IsUnit (characteristicPoly A B m z) := by
  refine isUnit_characteristicPoly A B m ?_
  have hle : max 2 (2 + ‖A‖ + ‖B‖) ≤ max 2 (4 * (1 + ‖A‖ + ‖B‖)) :=
    max_le_max_left 2 (by linarith [norm_nonneg A, norm_nonneg B])
  exact hle.trans_lt hz

/-- **Lemma 5, identity (3) (inverse form)**: for `1 ≤ m` and `max 2 (4 * (1 + ‖A‖ + ‖B‖)) < z`,
`\mathcal{Z}\{t \mapsto \mathrm{Sin}^{A,B}(t - 1)\}(z) = (characteristicPoly A B m z)⁻¹`. -/
theorem zTransform_delayedSin_sub_one_eq_inverse [NormedAlgebra ℝ R] [CompleteSpace R]
    (A B : R) {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : max 2 (4 * (1 + ‖A‖ + ‖B‖)) < z) :
    Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - 1)) z =
      Ring.inverse (characteristicPoly A B m z) := by
  rcases isUnit_characteristicPoly_of_four_lt A B m hz with ⟨u, hu_eq⟩
  have hinv : Ring.inverse (characteristicPoly A B m z) * characteristicPoly A B m z = 1 := by
    rw [← hu_eq, Ring.inverse_unit, Units.inv_mul]
  have hmul := characteristicPoly_mul_zTransform_delayedSin_sub_one A B hm hz
  calc
    Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - 1)) z
        = 1 * Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - 1)) z :=
          (one_mul _).symm
    _ = (Ring.inverse (characteristicPoly A B m z) * characteristicPoly A B m z) *
          Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - 1)) z := by rw [hinv]
    _ = Ring.inverse (characteristicPoly A B m z) *
          (characteristicPoly A B m z *
            Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - 1)) z) :=
          mul_assoc _ _ _
    _ = Ring.inverse (characteristicPoly A B m z) := by rw [hmul, mul_one]

/-- **Lemma 5, identity (4) (inverse form)**: for `1 ≤ m`, `k : ℕ`, and
`max 2 (4 * (1 + ‖A‖ + ‖B‖)) < z`,
`\mathcal{Z}\{t \mapsto \mathrm{Sin}^{A,B}(t - k - 1)\}(z) =
  (z ^ k)⁻¹ • (characteristicPoly A B m z)⁻¹`. -/
theorem zTransform_delayedSin_sub_nat_eq_inverse [NormedAlgebra ℝ R] [CompleteSpace R]
    (A B : R) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {z : ℝ} (hz : max 2 (4 * (1 + ‖A‖ + ‖B‖)) < z) :
    Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - k - 1)) z =
      (z ^ k)⁻¹ • Ring.inverse (characteristicPoly A B m z) := by
  rcases isUnit_characteristicPoly_of_four_lt A B m hz with ⟨u, hu_eq⟩
  have hinv : Ring.inverse (characteristicPoly A B m z) * characteristicPoly A B m z = 1 := by
    rw [← hu_eq, Ring.inverse_unit, Units.inv_mul]
  have hmul := characteristicPoly_mul_zTransform_delayedSin_sub_nat A B hm k hz
  calc
    Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - k - 1)) z
        = 1 * Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - k - 1)) z :=
          (one_mul _).symm
    _ = (Ring.inverse (characteristicPoly A B m z) * characteristicPoly A B m z) *
          Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - k - 1)) z := by rw [hinv]
    _ = Ring.inverse (characteristicPoly A B m z) *
          (characteristicPoly A B m z *
            Analysis.zTransform (fun t : ℕ ↦ delayedSin A B m ((t : ℤ) - k - 1)) z) :=
          mul_assoc _ _ _
    _ = (z ^ k)⁻¹ • Ring.inverse (characteristicPoly A B m z) := by
          rw [hmul, mul_smul_comm, mul_one]

/-- **Lemma 5, identity (5) (inverse form)**: for `1 ≤ m` and `max 2 (4 * (1 + ‖A‖ + ‖B‖)) < z`,
`\mathcal{Z}\{t \mapsto \mathrm{Cos}^{A,B}(t)\}(z) =
  (z * (z - 1)) • (characteristicPoly A B m z)⁻¹`. -/
theorem zTransform_delayedCos_nat_eq_inverse [NormedAlgebra ℝ R] [CompleteSpace R]
    (A B : R) {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : max 2 (4 * (1 + ‖A‖ + ‖B‖)) < z) :
    Analysis.zTransform (fun t : ℕ ↦ delayedCos A B m t) z =
      (z * (z - 1)) • Ring.inverse (characteristicPoly A B m z) := by
  rcases isUnit_characteristicPoly_of_four_lt A B m hz with ⟨u, hu_eq⟩
  have hinv : Ring.inverse (characteristicPoly A B m z) * characteristicPoly A B m z = 1 := by
    rw [← hu_eq, Ring.inverse_unit, Units.inv_mul]
  have hmul := characteristicPoly_mul_zTransform_delayedCos_nat A B hm hz
  calc
    Analysis.zTransform (fun t : ℕ ↦ delayedCos A B m t) z
        = 1 * Analysis.zTransform (fun t : ℕ ↦ delayedCos A B m t) z := (one_mul _).symm
    _ = (Ring.inverse (characteristicPoly A B m z) * characteristicPoly A B m z) *
          Analysis.zTransform (fun t : ℕ ↦ delayedCos A B m t) z := by rw [hinv]
    _ = Ring.inverse (characteristicPoly A B m z) *
          (characteristicPoly A B m z *
            Analysis.zTransform (fun t : ℕ ↦ delayedCos A B m t) z) :=
          mul_assoc _ _ _
    _ = (z * (z - 1)) • Ring.inverse (characteristicPoly A B m z) := by
          rw [hmul, mul_smul_comm, mul_one]

end ResolventIdentities

end Papers.arxiv_2502_19814
