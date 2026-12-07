module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Fuchs, "The Fejér-Dirichlet Lift:
   Entire Functions and $ζ$-Factorization Identities", arXiv:2509.12297 (v1),
   https://arxiv.org/abs/2509.12297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import PaperLib.Analysis.Fourier.Summability.Kernels

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Analytic.OfScalars

/-!
# The Fejér Kernel, Divisor Filter, and Strip Bounds

This module formalizes the Fejér divisor-filter kernel $F(z, i)$, its normalized version
$\phi_i(z) = F(z, i) / i^2$, and the baseline kernel $\phi_\infty(z) = (\mathrm{sinc}(\pi z))^2$
from `arXiv:2509.12297v1` (`fejer_kernel_lift.tex`), together with
closed-form trigonometric identities, integer divisor filtering, the dyadic cosine cascade, and
vertical strip bounds.

## Main declarations

* `Papers.arxiv_2509_12297.fejerKernel`: the exponential/cosine Fejér kernel $F(z, i)$.
* `Papers.arxiv_2509_12297.fejerTerm`: the normalized filter $\phi_i(z) = F(z, i) / i^2$.
* `Papers.arxiv_2509_12297.fejerInf`: the baseline kernel
  $\phi_\infty(z) = (\mathrm{sinc}(\pi z))^2$.
* `Papers.arxiv_2509_12297.fejerKernel_eq_cosine_sum`: cosine sum for $F(z, i)$.
* `Papers.arxiv_2509_12297.fejerKernel_eq_sin_div_sq`: closed-form sine quotient for $F(z, i)$.
* `Papers.arxiv_2509_12297.fejerKernel_int_mul`: integer-multiple evaluation $F(i m, i) = i^2$.
* `Papers.arxiv_2509_12297.fejerTerm_intCast`: divisor-filter evaluation
  $\phi_i(n) = \mathbf{1}_{i \mid n}$.
* `Papers.arxiv_2509_12297.fejerTerm_two_mul`: dyadic cosine cascade.
* `Papers.arxiv_2509_12297.norm_fejerKernel_le`,
  `Papers.arxiv_2509_12297.norm_fejerTerm_le`: vertical strip bounds.

## Source correspondence (`arXiv:2509.12297v1`)

* Section 2, `prop:fejer-closed`, Remark (classical Fejér kernel), Convention $F(z, 1) := 1$.
* Appendix C (`app:fdlift-proofs`, `lem:trig-sums`), Section 6.2 (`lem:dyadic-cascade`),
  and Section 3.1 (`lem:growth-type` kernel strip bound).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_12297

open Complex Real Finset Filter
open scoped Topology

/-! ### Definitions and Basic Identities -/

/-- The Fejér divisor-filter kernel $F(z, i) = \sum_{|k| < i} (i - |k|) e^{2\pi i k z / i}$,
yielding `0` at `i = 0`, `1` at `i = 1`, and $i + 2\sum_{k=1}^{i-1} (i - k)\cos(2\pi k z / i)$
for $i \ge 2$. -/
@[expose] noncomputable def fejerKernel (z : ℂ) (i : ℕ) : ℂ :=
  ∑ k ∈ Finset.Ioo (-(i : ℤ)) i,
    (((i - k.natAbs : ℕ) : ℝ) : ℂ) * Complex.exp (2 * (π : ℂ) * I * (k : ℂ) * z / (i : ℂ))

/-- Definitional unfolding of `fejerKernel`. -/
theorem fejerKernel_def (z : ℂ) (i : ℕ) :
    fejerKernel z i =
      ∑ k ∈ Finset.Ioo (-(i : ℤ)) i,
        (((i - k.natAbs : ℕ) : ℝ) : ℂ) *
          Complex.exp (2 * (π : ℂ) * I * (k : ℂ) * z / (i : ℂ)) := rfl

/-- The normalized Fejér divisor filter $\phi_i(z) = F(z, i) / i^2$ (taking value `0` at
`i = 0` and `1` at `i = 1`). -/
@[expose] noncomputable def fejerTerm (z : ℂ) (i : ℕ) : ℂ :=
  fejerKernel z i / (i : ℂ) ^ 2

/-- Definitional unfolding of `fejerTerm`. -/
theorem fejerTerm_def (z : ℂ) (i : ℕ) :
    fejerTerm z i = fejerKernel z i / (i : ℂ) ^ 2 := rfl

/-- The limiting baseline kernel $\phi_\infty(z) = (\mathrm{sinc}(\pi z))^2$, with
$\phi_\infty(0) = 1$. -/
@[expose] noncomputable def fejerInf (z : ℂ) : ℂ :=
  (PaperLib.Complex.sinc ((π : ℂ) * z)) ^ 2

/-- Definitional unfolding of `fejerInf`. -/
theorem fejerInf_def (z : ℂ) : fejerInf z = (PaperLib.Complex.sinc ((π : ℂ) * z)) ^ 2 := rfl

private lemma sum_Ioo_split (f : ℤ → ℂ) {i : ℕ} (hi : 1 ≤ i) :
    ∑ k ∈ Finset.Ioo (-(i : ℤ)) i, f k =
      f 0 + ∑ k ∈ Finset.Icc 1 (i - 1), (f k + f (-k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [Nat.add_sub_cancel]
  induction m with
  | zero =>
    have hset : Finset.Ioo (-1 : ℤ) 1 = {0} := by
      ext k; simp only [Finset.mem_Ioo, Finset.mem_singleton]; omega
    simp [hset]
  | succ m ih =>
    have hset : Finset.Ioo (-((m + 1 + 1 : ℕ) : ℤ)) (m + 1 + 1 : ℕ) =
        insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ)
          (Finset.Ioo (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ))) := by
      ext k; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hm1 : (-((m + 1 : ℕ) : ℤ)) ∉
        insert ((m + 1 : ℕ) : ℤ) (Finset.Ioo (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
    have hm2 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Ioo (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ) := by
      simp only [Finset.mem_Ioo]; omega
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm3 : m + 1 ∉ Finset.Icc 1 m := by simp [Finset.mem_Icc]
    rw [hset, Finset.sum_insert hm1, Finset.sum_insert hm2, ih (by omega), hIcc,
      Finset.sum_insert hm3]
    push_cast
    ring

@[simp, grind =] theorem fejerKernel_zero_right (z : ℂ) : fejerKernel z 0 = 0 := by
  simp [fejerKernel]

@[simp, grind =] theorem fejerTerm_zero_right (z : ℂ) : fejerTerm z 0 = 0 := by
  simp [fejerTerm]

@[simp, grind =] theorem fejerKernel_one_right (z : ℂ) : fejerKernel z 1 = 1 := by
  have hset : Finset.Ioo (-((1 : ℕ) : ℤ)) (1 : ℕ) = {0} := by
    ext k; simp only [Finset.mem_Ioo, Finset.mem_singleton]; omega
  rw [fejerKernel, hset]; simp

@[simp, grind =] theorem fejerTerm_one_right (z : ℂ) : fejerTerm z 1 = 1 := by
  simp [fejerTerm]

@[simp, grind =] theorem fejerKernel_zero_left (i : ℕ) : fejerKernel 0 i = (i : ℂ) ^ 2 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [fejerKernel_def, sum_Ioo_split _ hi]
    simp only [mul_zero, zero_div, Complex.exp_zero, mul_one, Int.natAbs_zero, Nat.sub_zero,
      Complex.ofReal_natCast, Int.natAbs_natCast, Int.natAbs_neg]
    have hsumR : ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k : ℕ) : ℝ) = (i * (i - 1) : ℕ) / 2 := by
      have h2 : 2 * ∑ k ∈ Finset.Icc 1 (i - 1), (i - k : ℕ) = i * (i - 1) := by
        have hinv : ∑ k ∈ Finset.Icc 1 (i - 1), (i - k) = ∑ k ∈ Finset.Icc 1 (i - 1), k := by
          refine Finset.sum_nbij' (fun k ↦ i - k) (fun k ↦ i - k)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega)
            (fun _ _ ↦ rfl)
        have hadd : 2 * ∑ k ∈ Finset.Icc 1 (i - 1), (i - k) =
            ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k) + k) := by
          rw [Finset.sum_add_distrib, hinv, two_mul]
        have hsum_i : ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k) + k) =
            ∑ _k ∈ Finset.Icc 1 (i - 1), i :=
          Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega
        rw [hadd, hsum_i, Finset.sum_const, Nat.card_Icc]
        have hcard : i - 1 + 1 - 1 = i - 1 := by omega
        simp only [smul_eq_mul, hcard, mul_comm]
      have hcast2 : (2 : ℝ) * ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k : ℕ) : ℝ) =
          ((i * (i - 1) : ℕ) : ℝ) := by
        exact_mod_cast h2
      linarith
    have hsumC : ∑ k ∈ Finset.Icc 1 (i - 1), (((i - k : ℕ) : ℂ) + ((i - k : ℕ) : ℂ)) =
        ((i * (i - 1) : ℕ) : ℂ) := by
      rw [Finset.sum_add_distrib, ← two_mul]
      have hC : (2 : ℂ) * ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k : ℕ) : ℂ) =
          ((2 * ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hC, hsumR]
      push_cast; ring
    rw [hsumC, Nat.cast_mul, Nat.cast_sub hi]
    ring

@[simp, grind =] theorem fejerTerm_zero_left {i : ℕ} (hi : 1 ≤ i) : fejerTerm 0 i = 1 := by
  rw [fejerTerm_def, fejerKernel_zero_left]
  have hi0 : (i : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  exact div_self hi0

@[simp, grind =] theorem fejerInf_zero : fejerInf 0 = 1 := by
  simp [fejerInf]

@[simp] theorem fejerInf_intCast {n : ℤ} (hn : n ≠ 0) : fejerInf (n : ℂ) = 0 := by
  have hpi : (π : ℂ) * (n : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
  rw [fejerInf_def, PaperLib.Complex.sinc_of_ne_zero hpi]
  have hsin : Complex.sin ((π : ℂ) * (n : ℂ)) = 0 := by
    rw [mul_comm]; exact Complex.sin_int_mul_pi n
  simp [hsin]

/-- Entireness of `fejerKernel · i`. -/
@[fun_prop] theorem differentiable_fejerKernel (i : ℕ) :
    Differentiable ℂ (fun z ↦ fejerKernel z i) := by
  unfold fejerKernel
  fun_prop

/-- Entireness of `fejerTerm · i`. -/
@[fun_prop] theorem differentiable_fejerTerm (i : ℕ) :
    Differentiable ℂ (fun z ↦ fejerTerm z i) := by
  unfold fejerTerm
  exact (differentiable_fejerKernel i).div_const _

/-- Entireness of `fejerInf`. -/
@[fun_prop] theorem differentiable_fejerInf : Differentiable ℂ fejerInf := by
  unfold fejerInf
  exact (PaperLib.Complex.differentiable_sinc.comp
    (differentiable_const _ |>.mul differentiable_id)).pow 2

/-- Cosine-sum representation of $F(z, i)$ for $i \ge 1$. -/
theorem fejerKernel_eq_cosine_sum (z : ℂ) {i : ℕ} (hi : 1 ≤ i) :
    fejerKernel z i = (i : ℂ) +
      2 * ∑ k ∈ Finset.Icc 1 (i - 1),
        (((i - k : ℕ) : ℝ) : ℂ) * Complex.cos (2 * (π : ℂ) * (k : ℂ) * z / (i : ℂ)) := by
  rw [fejerKernel_def, sum_Ioo_split _ hi]
  simp only [Int.natAbs_zero, Nat.sub_zero, Complex.ofReal_natCast, Int.cast_zero, mul_zero,
    zero_mul, zero_div, Complex.exp_zero, mul_one, Int.natAbs_natCast, Int.natAbs_neg,
    Int.cast_natCast, Int.cast_neg]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcos : 2 * Complex.cos (2 * (π : ℂ) * (k : ℂ) * z / (i : ℂ)) =
      Complex.exp (2 * (π : ℂ) * I * (k : ℂ) * z / (i : ℂ)) +
        Complex.exp (2 * (π : ℂ) * I * (-(k : ℂ)) * z / (i : ℂ)) := by
    rw [Complex.cos]
    have he1 : 2 * (π : ℂ) * I * (k : ℂ) * z / (i : ℂ) =
        (2 * (π : ℂ) * (k : ℂ) * z / (i : ℂ)) * I := by ring
    have he2 : 2 * (π : ℂ) * I * (-(k : ℂ)) * z / (i : ℂ) =
        -(2 * (π : ℂ) * (k : ℂ) * z / (i : ℂ)) * I := by ring
    rw [he1, he2]
    ring
  calc ((i - k : ℕ) : ℂ) * Complex.exp (2 * (π : ℂ) * I * (k : ℂ) * z / (i : ℂ)) +
        ((i - k : ℕ) : ℂ) * Complex.exp (2 * (π : ℂ) * I * (-(k : ℂ)) * z / (i : ℂ))
      = ((i - k : ℕ) : ℂ) *
          (Complex.exp (2 * (π : ℂ) * I * (k : ℂ) * z / (i : ℂ)) +
            Complex.exp (2 * (π : ℂ) * I * (-(k : ℂ)) * z / (i : ℂ))) := by ring
    _ = ((i - k : ℕ) : ℂ) * (2 * Complex.cos (2 * (π : ℂ) * (k : ℂ) * z / (i : ℂ))) := by
        rw [hcos]
    _ = 2 * (((i - k : ℕ) : ℂ) * Complex.cos (2 * (π : ℂ) * (k : ℂ) * z / (i : ℂ))) := by ring

/-- Symmetry $F(-z, i) = F(z, i)$ on $\mathbb{C}$. -/
@[simp] theorem fejerKernel_neg (z : ℂ) (i : ℕ) : fejerKernel (-z) i = fejerKernel z i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [fejerKernel_eq_cosine_sum (-z) hi, fejerKernel_eq_cosine_sum z hi]
    refine congrArg ((i : ℂ) + 2 * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [show 2 * (π : ℂ) * (k : ℂ) * (-z) / (i : ℂ) = -(2 * (π : ℂ) * (k : ℂ) * z / (i : ℂ)) by
      ring, Complex.cos_neg]

/-- Symmetry $\phi_i(-z) = \phi_i(z)$ on $\mathbb{C}$. -/
@[simp] theorem fejerTerm_neg (z : ℂ) (i : ℕ) : fejerTerm (-z) i = fejerTerm z i := by
  simp [fejerTerm]

/-- Conjugation symmetry $\overline{F(\overline{z}, i)} = F(z, i)$. -/
@[simp] theorem conj_fejerKernel_conj (z : ℂ) (i : ℕ) :
    starRingEnd ℂ (fejerKernel (starRingEnd ℂ z) i) = fejerKernel z i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [fejerKernel_eq_cosine_sum _ hi, fejerKernel_eq_cosine_sum _ hi]
    have harg : ∀ k : ℕ,
        starRingEnd ℂ (Complex.cos (2 * (π : ℂ) * (k : ℂ) * starRingEnd ℂ z / (i : ℂ))) =
          Complex.cos (2 * (π : ℂ) * (k : ℂ) * z / (i : ℂ)) := fun k ↦ by
      rw [← Complex.cos_conj]
      congr 1
      simp [map_div₀, map_ofNat]
    simp only [map_add, map_natCast, map_mul, map_ofNat, map_sum, Complex.conj_ofReal, harg]

/-- Reflection symmetry $\overline{F(-\overline{z}, i)} = F(z, i)$. -/
theorem conj_fejerKernel_neg_conj (z : ℂ) (i : ℕ) :
    starRingEnd ℂ (fejerKernel (-starRingEnd ℂ z) i) = fejerKernel z i := by
  rw [fejerKernel_neg, conj_fejerKernel_conj]

/-- Bridge between `fejerKernel` on $\mathbb{R}$ and `AddCircle.circleFejerKernel` on
`AddCircle (1 : ℝ)`. -/
theorem fejerKernel_ofReal_eq_circleFejerKernel (x : ℝ) (i : ℕ) :
    fejerKernel (x : ℂ) i =
      (i : ℂ) * AddCircle.circleFejerKernel (T := (1 : ℝ)) i (x / i : ℝ) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · have hi0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [fejerKernel_def, AddCircle.circleFejerKernel_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    have hk_le : k.natAbs ≤ i := by omega
    rw [_root_.fourier_coe_apply]
    have hcoe : ((1 - |(k : ℝ)| / (i : ℝ) : ℝ) : ℂ) = 1 - (k.natAbs : ℂ) / (i : ℂ) := by
      have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
        calc |(k : ℝ)| = ((|k| : ℤ) : ℝ) := by rw [Int.cast_abs]
          _ = (k.natAbs : ℝ) := by rw [Int.abs_eq_natAbs]; simp
      rw [habs]; push_cast; rfl
    have hexp : 2 * (π : ℂ) * I * (k : ℂ) * ((x / (i : ℝ) : ℝ) : ℂ) / (1 : ℝ) =
        2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ) / (i : ℂ) := by
      push_cast; ring
    rw [hcoe, hexp]
    have hcancel : (i : ℂ) * ((1 - (k.natAbs : ℂ) / (i : ℂ)) *
        Complex.exp (2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ) / (i : ℂ))) =
        (((i - k.natAbs : ℕ) : ℝ) : ℂ) *
          Complex.exp (2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ) / (i : ℂ)) := by
      rw [Complex.ofReal_natCast, Nat.cast_sub hk_le]
      field_simp [hi0]
    exact hcancel.symm

/-! ### Closed Form, Trigonometric Sums, Divisor Filter, and Dyadic Cascade -/

/-- Periodicity $F(z + i m, i) = F(z, i)$ for integers $m \in \mathbb{Z}$. -/
theorem fejerKernel_add_mul_int (z : ℂ) (i : ℕ) (m : ℤ) :
    fejerKernel (z + (i : ℂ) * (m : ℂ)) i = fejerKernel z i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · have hi0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [fejerKernel_def, fejerKernel_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hexp : 2 * (π : ℂ) * I * (k : ℂ) * (z + (i : ℂ) * (m : ℂ)) / (i : ℂ) =
        2 * (π : ℂ) * I * (k : ℂ) * z / (i : ℂ) +
          ((k * m : ℤ) : ℂ) * (2 * (π : ℂ) * I) := by
      push_cast; field_simp [hi0]
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Integer-multiple evaluation $F(i m, i) = i^2$ for all $i \in \mathbb{N}$ and
$m \in \mathbb{Z}$. -/
@[simp] theorem fejerKernel_int_mul (i : ℕ) (m : ℤ) :
    fejerKernel ((i : ℂ) * (m : ℂ)) i = (i : ℂ) ^ 2 := by
  simpa using fejerKernel_add_mul_int 0 i m

/-- Cleared-denominator Fejér kernel identity $\sin(\pi z / i)^2 F(z, i) = \sin(\pi z)^2$
for all $z \in \mathbb{C}$ and $i \ge 1$. -/
theorem sin_sq_mul_fejerKernel (z : ℂ) {i : ℕ} (hi : 1 ≤ i) :
    Complex.sin ((π : ℂ) * z / (i : ℂ)) ^ 2 * fejerKernel z i =
      Complex.sin ((π : ℂ) * z) ^ 2 := by
  let g : ℂ → ℂ := fun w ↦
    Complex.sin ((π : ℂ) * w / (i : ℂ)) ^ 2 * fejerKernel w i -
      Complex.sin ((π : ℂ) * w) ^ 2
  have hg_diff : Differentiable ℂ g := by
    dsimp [g]
    exact ((Complex.differentiable_sin.comp
      ((differentiable_const _ |>.mul differentiable_id).div_const _)).pow 2 |>.mul
      (differentiable_fejerKernel i)).sub
      ((Complex.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id)).pow 2)
  have hg_real : ∀ x : ℝ, g (x : ℂ) = 0 := fun x ↦ by
    dsimp [g]
    rw [fejerKernel_ofReal_eq_circleFejerKernel]
    have hcirc := AddCircle.mul_sin_sq_circleFejerKernel_coe (T := (1 : ℝ)) i (x / i : ℝ)
    have hmul : (((i : ℝ) * Real.sin (π * (x / (i : ℝ)) / 1) ^ 2 : ℝ) : ℂ) *
        AddCircle.circleFejerKernel (T := (1 : ℝ)) i (x / i : ℝ) =
        Complex.sin ((π : ℂ) * (x : ℂ) / (i : ℂ)) ^ 2 *
          ((i : ℂ) * AddCircle.circleFejerKernel (T := (1 : ℝ)) i (x / i : ℝ)) := by
      simp only [div_one]; push_cast; simp only [mul_div_assoc']; ring
    have hrhs : ((Real.sin ((i : ℝ) * π * (x / (i : ℝ)) / 1) ^ 2 : ℝ) : ℂ) =
        Complex.sin ((π : ℂ) * (x : ℂ)) ^ 2 := by
      have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (i : ℝ) * π * (x / (i : ℝ)) / 1 = π * x := by field_simp [hi0]
      rw [harg]
      push_cast; rfl
    rw [← hmul, hcirc, hrhs, sub_self]
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), g w = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, h0V, hVU⟩ := hU
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    refine ⟨((min (r / 2) 1 : ℝ) : ℂ), hVU ⟨hr_ball ?_, ?_⟩, hg_real _⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_min (half_pos hr_pos) zero_lt_one))
  have hg_an : AnalyticOnNhd ℂ g Set.univ := fun w _ ↦ hg_diff.analyticAt w
  exact sub_eq_zero.mp (hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 0) hfreq (Set.mem_univ z))

/-- Closed-form quotient representation $F(z, i) = (\sin(\pi z)/\sin(\pi z/i))^2$ away from
$\sin(\pi z / i) = 0$. -/
theorem fejerKernel_eq_sin_div_sq {z : ℂ} {i : ℕ} (hi : 1 ≤ i)
    (hsin : Complex.sin ((π : ℂ) * z / (i : ℂ)) ≠ 0) :
    fejerKernel z i =
      (Complex.sin ((π : ℂ) * z) / Complex.sin ((π : ℂ) * z / (i : ℂ))) ^ 2 := by
  have hsq : Complex.sin ((π : ℂ) * z / (i : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  apply mul_left_cancel₀ hsq
  rw [sin_sq_mul_fejerKernel z hi, div_pow, mul_div_cancel₀ _ hsq]

/-- Helper trigonometric sum (`lem:trig-sums` part 1): $\sum_{k=1}^{m-1} \cos(2\pi k n / m) = -1$
for $m \ge 2$ and $m \nmid n$. -/
theorem sum_cos_eq_neg_one {m : ℕ} (hm : 2 ≤ m) {n : ℤ} (hdvd : ¬ (m : ℤ) ∣ n) :
    ∑ k ∈ Finset.Icc 1 (m - 1), Real.cos (2 * π * (k : ℝ) * (n : ℝ) / (m : ℝ)) = -1 := by
  let ω : ℂ := Complex.exp (2 * (π : ℂ) * I * (n : ℂ) / (m : ℂ))
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hω_ne : ω ≠ 1 := by
    intro h1
    rcases Complex.exp_eq_one_iff.mp h1 with ⟨r, hr⟩
    have h2piI : 2 * (π : ℂ) * I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hrat : (n : ℂ) / (m : ℂ) = (r : ℂ) := by
      apply mul_left_cancel₀ h2piI
      linear_combination hr
    have hnm : n = (m : ℤ) * r := by
      have hC : (n : ℂ) = ((m : ℤ) : ℂ) * (r : ℂ) := by
        calc (n : ℂ) = (m : ℂ) * ((n : ℂ) / (m : ℂ)) := by field_simp [hm0]
          _ = (m : ℂ) * (r : ℂ) := by rw [hrat]
          _ = ((m : ℤ) : ℂ) * (r : ℂ) := by push_cast; rfl
      exact_mod_cast hC
    exact hdvd ⟨r, hnm⟩
  have hω_pow : ω ^ m = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have hexp : (m : ℂ) * (2 * (π : ℂ) * I * (n : ℂ) / (m : ℂ)) =
        (n : ℂ) * (2 * (π : ℂ) * I) := by
      field_simp [hm0]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hgeom : ∑ k ∈ Finset.range m, ω ^ k = 0 := by
    rw [geom_sum_eq hω_ne, hω_pow, sub_self, zero_div]
  have hsplit : ∑ k ∈ Finset.range m, ω ^ k = 1 + ∑ k ∈ Finset.Icc 1 (m - 1), ω ^ k := by
    have hr : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp), pow_zero]
  rw [hsplit] at hgeom
  have hsum_neg : ∑ k ∈ Finset.Icc 1 (m - 1), ω ^ k = -1 := eq_neg_of_add_eq_zero_right hgeom
  have hre := congrArg Complex.re hsum_neg
  rw [Complex.re_sum, Complex.neg_re, Complex.one_re] at hre
  refine hre.symm ▸ Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [ω]
  rw [← Complex.exp_nat_mul]
  have heq : (k : ℂ) * (2 * (π : ℂ) * I * (n : ℂ) / (m : ℂ)) =
      ((2 * π * (k : ℝ) * (n : ℝ) / (m : ℝ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I_re]

/-- Helper trigonometric sum (`lem:trig-sums` part 2):
$\sum_{k=1}^{m-1} k\cos(2\pi k n / m) = -m / 2$ for $m \ge 2$ and $m \nmid n$. -/
theorem sum_nat_mul_cos_eq_neg_half {m : ℕ} (hm : 2 ≤ m) {n : ℤ} (hdvd : ¬ (m : ℤ) ∣ n) :
    ∑ k ∈ Finset.Icc 1 (m - 1), (k : ℝ) * Real.cos (2 * π * (k : ℝ) * (n : ℝ) / (m : ℝ)) =
      -(m : ℝ) / 2 := by
  let S : ℝ := ∑ k ∈ Finset.Icc 1 (m - 1),
    (k : ℝ) * Real.cos (2 * π * (k : ℝ) * (n : ℝ) / (m : ℝ))
  have hsymm : ∀ k ∈ Finset.Icc 1 (m - 1),
      Real.cos (2 * π * ((m - k : ℕ) : ℝ) * (n : ℝ) / (m : ℝ)) =
        Real.cos (2 * π * (k : ℝ) * (n : ℝ) / (m : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega : k ≤ m)]
    have harg : 2 * π * ((m : ℝ) - (k : ℝ)) * (n : ℝ) / (m : ℝ) =
        -(2 * π * (k : ℝ) * (n : ℝ) / (m : ℝ)) + (n : ℤ) * (2 * π) := by
      field_simp [hm0]; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have hinv : ∑ k ∈ Finset.Icc 1 (m - 1),
        (k : ℝ) * Real.cos (2 * π * (k : ℝ) * (n : ℝ) / (m : ℝ)) =
      ∑ k ∈ Finset.Icc 1 (m - 1),
        ((m - k : ℕ) : ℝ) * Real.cos (2 * π * ((m - k : ℕ) : ℝ) * (n : ℝ) / (m : ℝ)) := by
    refine Finset.sum_nbij' (fun k ↦ m - k) (fun k ↦ m - k)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Nat.sub_sub_self (by omega : k ≤ m)])
  have hS : S = ∑ k ∈ Finset.Icc 1 (m - 1),
      ((m - k : ℕ) : ℝ) * Real.cos (2 * π * (k : ℝ) * (n : ℝ) / (m : ℝ)) := by
    dsimp [S]
    rw [hinv]
    refine Finset.sum_congr rfl fun k hk ↦ by rw [hsymm k hk]
  have h2S : 2 * S = (m : ℝ) * (-1 : ℝ) := by
    have hadd : S + S = ∑ k ∈ Finset.Icc 1 (m - 1),
        (m : ℝ) * Real.cos (2 * π * (k : ℝ) * (n : ℝ) / (m : ℝ)) := by
      conv_lhs => rhs; rw [hS]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [Nat.cast_sub (by omega : k ≤ m)]
      ring
    rw [two_mul, hadd, ← Finset.mul_sum, sum_cos_eq_neg_one hm hdvd]
  linarith

/-- Integer divisor-filter property of $\phi_i(n) = F(n, i) / i^2$ for $n \in \mathbb{Z}$. -/
@[simp] theorem fejerTerm_intCast (n : ℤ) (i : ℕ) :
    fejerTerm (n : ℂ) i = if i ≠ 0 ∧ (i : ℤ) ∣ n then 1 else 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · have hi_ne : i ≠ 0 := by omega
    by_cases hdvd : (i : ℤ) ∣ n
    · simp only [ne_eq, hi_ne, not_false_eq_true, hdvd, and_self, ↓reduceIte]
      rcases hdvd with ⟨m, rfl⟩
      rw [fejerTerm_def, Int.cast_mul, Int.cast_natCast, fejerKernel_int_mul]
      exact div_self (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hi_ne))
    · simp only [ne_eq, hi_ne, not_false_eq_true, hdvd, true_and, ↓reduceIte]
      have hm2 : 2 ≤ i := by
        by_contra hlt
        have hi1 : i = 1 := by omega
        subst hi1
        exact hdvd (one_dvd n)
      rw [fejerTerm_def, fejerKernel_eq_cosine_sum (n : ℂ) hi]
      have hsum : ∑ k ∈ Finset.Icc 1 (i - 1),
          (((i - k : ℕ) : ℝ) : ℂ) * Complex.cos (2 * (π : ℂ) * (k : ℂ) * (n : ℂ) / (i : ℂ)) =
          ((-(i : ℝ) / 2 : ℝ) : ℂ) := by
        have hR : ∑ k ∈ Finset.Icc 1 (i - 1),
            ((i - k : ℕ) : ℝ) * Real.cos (2 * π * (k : ℝ) * (n : ℝ) / (i : ℝ)) =
            -(i : ℝ) / 2 := by
          have hrew : ∀ k ∈ Finset.Icc 1 (i - 1),
              ((i - k : ℕ) : ℝ) * Real.cos (2 * π * (k : ℝ) * (n : ℝ) / (i : ℝ)) =
                (i : ℝ) * Real.cos (2 * π * (k : ℝ) * (n : ℝ) / (i : ℝ)) -
                  (k : ℝ) * Real.cos (2 * π * (k : ℝ) * (n : ℝ) / (i : ℝ)) := fun k hk ↦ by
            rw [Finset.mem_Icc] at hk; rw [Nat.cast_sub (by omega : k ≤ i)]; ring
          rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum,
            sum_cos_eq_neg_one hm2 hdvd, sum_nat_mul_cos_eq_neg_half hm2 hdvd]
          ring
        have hC := congrArg Complex.ofReal hR
        rw [Complex.ofReal_sum] at hC
        refine Eq.trans ?_ hC
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_div,
          Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_ofNat]
      rw [hsum]
      push_cast
      have hnum : (i : ℂ) + 2 * (-(i : ℂ) / 2) = 0 := by ring
      rw [hnum, zero_div]

/-- Natural-number specialization of the divisor filter: $\phi_i(n) = \mathbf{1}_{i \mid n}$
for $i \ge 1$ and $n \in \mathbb{N}$. -/
@[simp] theorem fejerTerm_natCast (n : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    fejerTerm (n : ℂ) i = if i ∣ n then 1 else 0 := by
  have h := fejerTerm_intCast (n : ℤ) i
  have hi0 : i ≠ 0 := by omega
  have hdvd : ((i : ℤ) ∣ (n : ℤ)) ↔ i ∣ n := Int.ofNat_dvd
  simpa [hi0, hdvd] using h

/-- Dyadic cosine cascade (`lem:dyadic-cascade`):
$\phi_{2m}(z) = \phi_m(z) \cos^2(\pi z / (2m))$ for all $m \ge 1$ and $z \in \mathbb{C}$. -/
theorem fejerTerm_two_mul (z : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    fejerTerm z (2 * m) = fejerTerm z m * Complex.cos ((π : ℂ) * z / (2 * m : ℂ)) ^ 2 := by
  let g : ℂ → ℂ := fun w ↦
    fejerTerm w (2 * m) - fejerTerm w m * Complex.cos ((π : ℂ) * w / (2 * m : ℂ)) ^ 2
  have hg_diff : Differentiable ℂ g := by
    dsimp [g]
    exact (differentiable_fejerTerm (2 * m)).sub
      ((differentiable_fejerTerm m).mul
        ((Complex.differentiable_cos.comp
          ((differentiable_const _ |>.mul differentiable_id).div_const _)).pow 2))
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2m0 : (2 * m : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hm0
  have h2m_cast : ((2 * m : ℕ) : ℂ) = 2 * (m : ℂ) := by push_cast; rfl
  have hsin_ne : ∀ {u : ℂ}, u ≠ 0 → ‖u‖ < π → Complex.sin u ≠ 0 := fun {u} hu0 hu hsin ↦ by
    rcases Complex.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
    have hkn : k ≠ 0 := by rintro rfl; simp only [Int.cast_zero, zero_mul] at hk; exact hu0 hk
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkn
    have hnorm_u : ‖u‖ = |(k : ℝ)| * π := by
      rw [hk, norm_mul, Complex.norm_intCast, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    nlinarith [Real.pi_pos]
  have hg_small : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 / 2 → g w = 0 := fun w hw0 hw ↦ by
    dsimp [g]
    have hnorm1 : ‖(π : ℂ) * w / (2 * m : ℂ)‖ < π := by
      have hm1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_ofNat, Complex.norm_natCast]
      have h1 : π * ‖w‖ / (2 * (m : ℝ)) ≤ π * ‖w‖ := div_le_self (by positivity) hm1
      nlinarith [Real.pi_pos]
    have hnorm2 : ‖(π : ℂ) * w / (m : ℂ)‖ < π := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_natCast]
      have h1 : π * ‖w‖ / m ≤ π * ‖w‖ := div_le_self (by positivity) hm1
      nlinarith [Real.pi_pos]
    have hpiw_ne : (π : ℂ) * w ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hw0
    have hw2m_ne : (π : ℂ) * w / (2 * m : ℂ) ≠ 0 := div_ne_zero hpiw_ne h2m0
    have hwm_ne : (π : ℂ) * w / (m : ℂ) ≠ 0 := div_ne_zero hpiw_ne hm0
    have hsin2m : Complex.sin ((π : ℂ) * w / (2 * m : ℂ)) ≠ 0 := hsin_ne hw2m_ne hnorm1
    have hsinm : Complex.sin ((π : ℂ) * w / (m : ℂ)) ≠ 0 := hsin_ne hwm_ne hnorm2
    have hsin2m' : Complex.sin ((π : ℂ) * w / ((2 * m : ℕ) : ℂ)) ≠ 0 := by
      simpa [h2m_cast] using hsin2m
    rw [fejerTerm_def, fejerTerm_def, fejerKernel_eq_sin_div_sq (by omega) hsin2m',
      fejerKernel_eq_sin_div_sq hm hsinm, h2m_cast]
    have hdbl : Complex.sin ((π : ℂ) * w / (m : ℂ)) =
        2 * Complex.sin ((π : ℂ) * w / (2 * m : ℂ)) *
          Complex.cos ((π : ℂ) * w / (2 * m : ℂ)) := by
      have h2 := Complex.sin_two_mul ((π : ℂ) * w / (2 * m : ℂ))
      have harg : 2 * ((π : ℂ) * w / (2 * m : ℂ)) = (π : ℂ) * w / (m : ℂ) := by
        field_simp [hm0]
      rwa [harg] at h2
    rw [hdbl]
    have hsq1 : (Complex.sin ((π : ℂ) * w) / Complex.sin ((π : ℂ) * w / (2 * m : ℂ))) ^ 2 /
          (2 * (m : ℂ)) ^ 2 =
        Complex.sin ((π : ℂ) * w) ^ 2 /
          (4 * (m : ℂ) ^ 2 * Complex.sin ((π : ℂ) * w / (2 * m : ℂ)) ^ 2) := by
      ring
    have hsq2 : (Complex.sin ((π : ℂ) * w) /
          (2 * Complex.sin ((π : ℂ) * w / (2 * m : ℂ)) *
            Complex.cos ((π : ℂ) * w / (2 * m : ℂ)))) ^ 2 / (m : ℂ) ^ 2 *
          Complex.cos ((π : ℂ) * w / (2 * m : ℂ)) ^ 2 =
        Complex.sin ((π : ℂ) * w) ^ 2 /
          (4 * (m : ℂ) ^ 2 * Complex.sin ((π : ℂ) * w / (2 * m : ℂ)) ^ 2) := by
      have hcos_ne : Complex.cos ((π : ℂ) * w / (2 * m : ℂ)) ≠ 0 := by
        intro hc
        apply hsinm
        rw [hdbl, hc, mul_zero]
      field_simp [hsin2m, hcos_ne, hm0]
      ring
    rw [hsq1, hsq2, sub_self]
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), g w = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, h0V, hVU⟩ := hU
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    let w : ℂ := ((min (r / 2) (1 / 4) : ℝ) : ℂ)
    have hmin_pos : 0 < min (r / 2) (1 / 4) := lt_min (half_pos hr_pos) (by norm_num)
    have hw0 : w ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hmin_pos)
    have hwr : w ∈ V := hr_ball (by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg hmin_pos.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
    have hw_half : ‖w‖ < 1 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hmin_pos.le]
      exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    exact ⟨w, hVU ⟨hwr, hw0⟩, hg_small w hw0 hw_half⟩
  have hg_an : AnalyticOnNhd ℂ g Set.univ := fun w _ ↦ hg_diff.analyticAt w
  exact sub_eq_zero.mp (hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 0) hfreq (Set.mem_univ z))

/-! ### Vertical Strip Bounds -/

/-- Strip bound `lem:growth-type` for $F(z, i)$:
$|F(x + \mathrm{i} y, i)| \le i^2 \cosh(2\pi |y|)$. -/
theorem norm_fejerKernel_le (z : ℂ) (i : ℕ) :
    ‖fejerKernel z i‖ ≤ (i : ℝ) ^ 2 * Real.cosh (2 * π * |z.im|) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [fejerKernel_eq_cosine_sum z hi]
    have h0 : ‖(i : ℂ)‖ = (i : ℝ) := Complex.norm_natCast i
    have hcos : ∀ k ∈ Finset.Icc 1 (i - 1),
        ‖(((i - k : ℕ) : ℝ) : ℂ) * Complex.cos (2 * (π : ℂ) * (k : ℂ) * z / (i : ℂ))‖ ≤
          ((i - k : ℕ) : ℝ) * Real.cosh (2 * π * |z.im|) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine (PaperLib.Complex.norm_cos_le_cosh_im _).trans ?_
      have him : (2 * (π : ℂ) * (k : ℂ) * z / (i : ℂ)).im =
          (2 * π * (k : ℝ) / (i : ℝ)) * z.im := by
        have hcast : 2 * (π : ℂ) * (k : ℂ) / (i : ℂ) =
            ((2 * π * (k : ℝ) / (i : ℝ) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [mul_div_right_comm, hcast, Complex.im_ofReal_mul]
      rw [him, Real.cosh_le_cosh, abs_mul,
        abs_of_nonneg (show 0 ≤ 2 * π * (k : ℝ) / (i : ℝ) by positivity),
        abs_of_nonneg (show 0 ≤ 2 * π * |z.im| by positivity)]
      have hratio : 2 * π * (k : ℝ) / (i : ℝ) ≤ 2 * π := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hi)]
        have hk_le : (k : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : k ≤ i)
        nlinarith [Real.pi_pos]
      exact mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
    have hsumR : ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k : ℕ) : ℝ) = (i * (i - 1) : ℕ) / 2 := by
      have h2 : 2 * ∑ k ∈ Finset.Icc 1 (i - 1), (i - k : ℕ) = i * (i - 1) := by
        have hinv : ∑ k ∈ Finset.Icc 1 (i - 1), (i - k) = ∑ k ∈ Finset.Icc 1 (i - 1), k := by
          refine Finset.sum_nbij' (fun k ↦ i - k) (fun k ↦ i - k)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega)
            (fun _ _ ↦ rfl)
        have hadd : 2 * ∑ k ∈ Finset.Icc 1 (i - 1), (i - k) =
            ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k) + k) := by
          rw [Finset.sum_add_distrib, hinv, two_mul]
        have hsum_i : ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k) + k) =
            ∑ _k ∈ Finset.Icc 1 (i - 1), i :=
          Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega
        rw [hadd, hsum_i, Finset.sum_const, Nat.card_Icc]
        have hcard : i - 1 + 1 - 1 = i - 1 := by omega
        simp only [smul_eq_mul, hcard, mul_comm]
      have hcast2 : (2 : ℝ) * ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k : ℕ) : ℝ) =
          ((i * (i - 1) : ℕ) : ℝ) := by
        exact_mod_cast h2
      linarith
    have h1 : (1 : ℝ) ≤ Real.cosh (2 * π * |z.im|) := Real.one_le_cosh _
    calc ‖(i : ℂ) + 2 * ∑ k ∈ Finset.Icc 1 (i - 1),
            (((i - k : ℕ) : ℝ) : ℂ) * Complex.cos (2 * (π : ℂ) * (k : ℂ) * z / (i : ℂ))‖
      _ ≤ ‖(i : ℂ)‖ + ‖(2 : ℂ)‖ * ‖∑ k ∈ Finset.Icc 1 (i - 1),
            (((i - k : ℕ) : ℝ) : ℂ) * Complex.cos (2 * (π : ℂ) * (k : ℂ) * z / (i : ℂ))‖ := by
          exact (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ (i : ℝ) + 2 * ∑ k ∈ Finset.Icc 1 (i - 1),
            ((i - k : ℕ) : ℝ) * Real.cosh (2 * π * |z.im|) := by
          rw [h0, Complex.norm_ofNat]
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum hcos)
      _ = (i : ℝ) + 2 * ((i * (i - 1) : ℕ) / 2) * Real.cosh (2 * π * |z.im|) := by
          rw [← Finset.sum_mul, hsumR]; ring
      _ ≤ (i : ℝ) * Real.cosh (2 * π * |z.im|) +
            ((i * (i - 1) : ℕ) : ℝ) * Real.cosh (2 * π * |z.im|) := by
          nlinarith [Real.cosh_pos (2 * π * |z.im|)]
      _ = (i : ℝ) ^ 2 * Real.cosh (2 * π * |z.im|) := by
          rw [Nat.cast_mul, Nat.cast_sub hi]; ring

/-- Strip bound for the normalized filter: $|\phi_i(x + \mathrm{i} y)| \le \cosh(2\pi |y|)$. -/
theorem norm_fejerTerm_le (z : ℂ) (i : ℕ) :
    ‖fejerTerm z i‖ ≤ Real.cosh (2 * π * |z.im|) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [Real.cosh_pos _ |>.le]
  · rw [fejerTerm_def, norm_div, norm_pow, Complex.norm_natCast]
    exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hi) 2)).mpr
      (by simpa [mul_comm] using norm_fejerKernel_le z i)

end Papers.arxiv_2509_12297
