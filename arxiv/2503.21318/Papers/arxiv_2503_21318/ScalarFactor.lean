module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabia Bayer, Remco I. Leine, "Explicit
   error bounds and guaranteed convergence of the Koopman-Hill projection stability method for
   linear time-periodic dynamics", arXiv:2503.21318v2, https://arxiv.org/abs/2503.21318, DOI:
   https://doi.org/10.1007/s00332-026-10287-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2503_21318.Combinatorics

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Scalar Factor $\xi_{\mathbf{p}}(t)$ for Koopman-Hill Error Bounds

Formalizes the scalar factor $\xi_{\mathbf{p}}(t)$ appearing in the Taylor-Fourier series
expansion of the fundamental solution matrix (`arXiv:2503.21318v2`), including its partial-sum
coefficients, absolute summability and fiber decomposition, recursive ODE differentiation formula,
sharp polynomial norm bound, and finite-support Fourier periodicity criterion.

## Main declarations

* **Partial sums**:
  `partialSum`, `partialSum_def`, `partialSum_eq_sum_Iic`, `partialSum_zero`, `partialSum_succ`,
  `partialSum_cons`, `abs_partialSum_le`.
* **Series terms, fibers, and scalar factor (`\label{eq:lem:proof:xi_p:xi}`,
  `\label{lem:proof:xi_p}`)**:
  `xiTerm`, `xiTerm_def`, `xiFiber`, `xiFiber_def`, `xiFiber_eq_mul_sum`, `xiFiber_zero_time`,
  `scalarFactor`, `scalarFactor_def`, `scalarFactor_zero_time`, `summable_norm_xiTerm`,
  `summable_xiTerm`, `scalarFactor_eq_tsum_xiFiber`, `norm_xiFiber_le`, `summable_norm_xiFiber`,
  `tsum_norm_xiTerm_le`.
* **Derivative recursion (`\label{lem:proof:xi_p:deriv}`)**:
  `hasDerivAt_scalarFactor_one`, `hasDerivAt_scalarFactor_succ`, `continuous_scalarFactor`.
* **Sharp polynomial bound (`\label{eq:lem:xi_p:bound}`, `\label{lem:proof:xi_p}`)**:
  `norm_scalarFactor_le`.
* **Periodicity and Fourier coefficients (`\label{sec:app:periodicity}`)**:
  `scalarFactorFourierCoeff`, `scalarFactorFourierCoeff_zero`, `scalarFactorFourierCoeff_one`,
  `scalarFactorFourierCoeff_succ_succ`, `scalarFactorFourierCoeff_support`,
  `scalarFactor_eq_sum_fourierCoeff`, `periodic_scalarFactor`.

## Source correspondence

* `main.tex`:
  `\label{thm:proof:Phi_series:xi}` (L367--L382),
  `\label{lem:proof:xi_p}` and `\label{lem:proof:xi_p:deriv}` (L840--L950),
  and `\label{sec:app:periodicity}` (L1467--L1505).

-/

@[expose] public section

namespace Papers.arxiv_2503_21318

open MeasureTheory
open scoped Finset Topology

/-! ### Partial sums of integer index tuples -/

/-- Partial sum $\sum_{l = 0}^{k} q_l$ of the prefix `0 ≤ l ≤ k` of `q : Fin m → ℤ`. -/
def partialSum {m : ℕ} (q : Fin m → ℤ) (k : Fin m) : ℤ :=
  ∑ l : Fin m, if l ≤ k then q l else 0

/-- Definitional unfolding of `partialSum`. -/
theorem partialSum_def {m : ℕ} (q : Fin m → ℤ) (k : Fin m) :
    partialSum q k = ∑ l : Fin m, if l ≤ k then q l else 0 :=
  rfl

/-- Express `partialSum q k` as a sum over `Finset.Iic k`. -/
theorem partialSum_eq_sum_Iic {m : ℕ} (q : Fin m → ℤ) (k : Fin m) :
    partialSum q k = ∑ l ∈ Finset.Iic k, q l := by
  rw [partialSum_def, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l; simp [Finset.mem_Iic]

/-- The `0`-th partial sum of `q : Fin (m + 1) → ℤ` equals `q 0`. -/
@[simp, grind =]
theorem partialSum_zero {m : ℕ} (q : Fin (m + 1) → ℤ) : partialSum q 0 = q 0 := by
  rw [partialSum_def, Fin.sum_univ_succ]
  have htail (l : Fin m) : ¬ l.succ ≤ 0 := not_le_of_gt (Fin.succ_pos l)
  simp [htail]

/-- Recursive decomposition of `partialSum q k.succ` via `q 0` and `Fin.tail q`. -/
@[simp, grind =]
theorem partialSum_succ {m : ℕ} (q : Fin (m + 1) → ℤ) (k : Fin m) :
    partialSum q k.succ = q 0 + partialSum (Fin.tail q) k := by
  rw [partialSum_def, Fin.sum_univ_succ, partialSum_def]
  simp [Fin.succ_le_succ_iff, Fin.tail_def]

/-- Partial sum of `Fin.cons q0 q` at `k.succ`. -/
theorem partialSum_cons {m : ℕ} (q0 : ℤ) (q : Fin m → ℤ) (k : Fin m) :
    partialSum (Fin.cons q0 q) k.succ = q0 + partialSum q k := by
  rw [partialSum_succ, Fin.cons_zero, Fin.tail_cons]

/-- Bound the real absolute value of `partialSum q k` by the $\ell^1$-norm of `q`. -/
theorem abs_partialSum_le {m : ℕ} (q : Fin m → ℤ) (k : Fin m) :
    |(partialSum q k : ℝ)| ≤ ∑ j, |(q j : ℝ)| := by
  rw [partialSum_eq_sum_Iic, Int.cast_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _)

private lemma abs_partialSum_int_le {m : ℕ} (q : Fin m → ℤ) (k : Fin m) :
    |partialSum q k| ≤ ∑ j : Fin m, ((q j).natAbs : ℤ) := by
  rw [partialSum_eq_sum_Iic]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ ↦ abs_nonneg _)).trans_eq (Finset.sum_congr rfl fun j _ ↦ Int.abs_eq_natAbs (q j))

/-! ### Series terms, fibers, and absolute summability -/

/-- The `α`-th multi-index summand in the series definition of $\xi_{\mathbf{p}}(t)$. -/
noncomputable def xiTerm (m : ℕ) (ω t : ℝ) (q : Fin m → ℤ) (α : Fin m → ℕ) : ℂ :=
  ((t : ℂ) ^ (m + ∑ k, α k) / ((m + ∑ k, α k).factorial : ℂ)) *
    (Complex.I * (ω : ℂ)) ^ (∑ k, α k) * ∏ k : Fin m, (partialSum q k : ℂ) ^ α k

/-- Definitional unfolding of `xiTerm`. -/
theorem xiTerm_def (m : ℕ) (ω t : ℝ) (q : Fin m → ℤ) (α : Fin m → ℕ) :
    xiTerm m ω t q α =
      ((t : ℂ) ^ (m + ∑ k, α k) / ((m + ∑ k, α k).factorial : ℂ)) *
        (Complex.I * (ω : ℂ)) ^ (∑ k, α k) * ∏ k : Fin m, (partialSum q k : ℂ) ^ α k :=
  rfl

/-- Sum of `xiTerm m ω t q α` over all multi-indices `α` of $\ell^1$-norm `L`. -/
noncomputable def xiFiber (m : ℕ) (ω t : ℝ) (q : Fin m → ℤ) (L : ℕ) : ℂ :=
  ∑ α ∈ natIndexFinset m L, xiTerm m ω t q α

/-- Definitional unfolding of `xiFiber`. -/
theorem xiFiber_def (m : ℕ) (ω t : ℝ) (q : Fin m → ℤ) (L : ℕ) :
    xiFiber m ω t q L = ∑ α ∈ natIndexFinset m L, xiTerm m ω t q α :=
  rfl

/-- Factor out the homogeneous degree-`L` scalar prefactor from `xiFiber`. -/
theorem xiFiber_eq_mul_sum (m : ℕ) (ω t : ℝ) (q : Fin m → ℤ) (L : ℕ) :
    xiFiber m ω t q L =
      ((t : ℂ) ^ (m + L) / ((m + L).factorial : ℂ)) * (Complex.I * (ω : ℂ)) ^ L *
        ∑ α ∈ natIndexFinset m L, ∏ k : Fin m, (partialSum q k : ℂ) ^ α k := by
  rw [xiFiber_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α hα ↦ by rw [xiTerm_def, mem_natIndexFinset.1 hα]

/-- Every fiber of length `m + 1` vanishes at `t = 0`. -/
@[simp, grind =]
theorem xiFiber_zero_time (m : ℕ) (ω : ℝ) (q : Fin (m + 1) → ℤ) (L : ℕ) :
    xiFiber (m + 1) ω 0 q L = 0 := by
  rw [xiFiber_eq_mul_sum, Complex.ofReal_zero, zero_pow (by omega), zero_div, zero_mul, zero_mul]

/-- The scalar Taylor-Fourier factor $\xi_{\mathbf{p}}(t)$. -/
noncomputable def scalarFactor (m : ℕ) (ω t : ℝ) (q : Fin m → ℤ) : ℂ :=
  ∑' α : Fin m → ℕ, xiTerm m ω t q α

/-- Definitional unfolding of `scalarFactor`. -/
theorem scalarFactor_def (m : ℕ) (ω t : ℝ) (q : Fin m → ℤ) :
    scalarFactor m ω t q = ∑' α : Fin m → ℕ, xiTerm m ω t q α :=
  rfl

/-- For `m + 1 ≥ 1`, the scalar factor vanishes at `t = 0`. -/
@[simp, grind =]
theorem scalarFactor_zero_time (m : ℕ) (ω : ℝ) (q : Fin (m + 1) → ℤ) :
    scalarFactor (m + 1) ω 0 q = 0 := by
  have hzero (α : Fin (m + 1) → ℕ) : xiTerm (m + 1) ω 0 q α = 0 := by
    simp [xiTerm_def, zero_pow (by omega : m + 1 + ∑ k, α k ≠ 0)]
  simp [scalarFactor_def, hzero]

private def natIndexSigmaEquiv (m : ℕ) :
    (Fin m → ℕ) ≃ Σ L : ℕ, ↥(natIndexFinset m L) where
  toFun α := ⟨∑ k, α k, ⟨α, mem_natIndexFinset.2 rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨L, ⟨α, hα⟩⟩
    have hsum : ∑ k, α k = L := mem_natIndexFinset.1 hα
    subst hsum; rfl

private lemma summable_sigma_natIndex {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {m : ℕ} (f : (Fin m → ℕ) → α) :
    Summable (fun p : Σ L : ℕ, ↥(natIndexFinset m L) ↦ f p.2.1) ↔ Summable f := by
  rw [← (natIndexSigmaEquiv m).summable_iff (f := fun p ↦ f p.2.1)]; rfl

private lemma tsum_eq_sigma_natIndex {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {m : ℕ} (f : (Fin m → ℕ) → α) :
    ∑' x : Fin m → ℕ, f x = ∑' p : Σ L : ℕ, ↥(natIndexFinset m L), f p.2.1 :=
  (natIndexSigmaEquiv m).tsum_eq (f := fun p ↦ f p.2.1)

private noncomputable def xiMajorant (m : ℕ) (ω t : ℝ) (q : Fin m → ℤ) (L : ℕ) : ℝ :=
  (|t| ^ m / (m.factorial : ℝ)) * (((∑ k, |(q k : ℝ)|) * |ω * t|) ^ L / (L.factorial : ℝ))

private lemma hasSum_exp_bound (A B : ℝ) :
    HasSum (fun L : ℕ ↦ A * (B ^ L / (L.factorial : ℝ))) (A * Real.exp B) := by
  simpa only [← Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp B).mul_left A

private lemma prod_abs_partialSum_le {m L : ℕ} (q : Fin m → ℤ) {α : Fin m → ℕ}
    (hα : α ∈ natIndexFinset m L) :
    ∏ k : Fin m, |(partialSum q k : ℝ)| ^ α k ≤ (∑ k, |(q k : ℝ)|) ^ L := by
  calc
    ∏ k : Fin m, |(partialSum q k : ℝ)| ^ α k
      ≤ ∏ k : Fin m, (∑ j, |(q j : ℝ)|) ^ α k := by gcongr with k; exact abs_partialSum_le q k
    _ = (∑ j, |(q j : ℝ)|) ^ (∑ k, α k) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = (∑ j, |(q j : ℝ)|) ^ L := by rw [mem_natIndexFinset.1 hα]

private lemma choose_div_factorial_succ_le (m' L : ℕ) :
    (((L + m').choose m' : ℝ) / ((m' + 1 + L).factorial : ℝ)) ≤
      1 / (((m' + 1).factorial : ℝ) * (L.factorial : ℝ)) := by
  have hch : (L + m').choose m' * m'.factorial * L.factorial = (L + m').factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m' L)
    rwa [Nat.add_sub_cancel] at h
  have hle_nat : (m' + 1) * (L + m').factorial ≤ (m' + 1 + L).factorial := by
    rw [show m' + 1 + L = (L + m') + 1 by omega, Nat.factorial_succ]
    exact Nat.mul_le_mul_right _ (by omega)
  have hfac_succ : ((m' + 1).factorial : ℝ) = ((m' + 1 : ℕ) : ℝ) * (m'.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ m'
  have hmul : ((L + m').choose m' : ℝ) * (((m' + 1).factorial : ℝ) * (L.factorial : ℝ)) ≤
      ((m' + 1 + L).factorial : ℝ) := by
    calc
      ((L + m').choose m' : ℝ) * (((m' + 1).factorial : ℝ) * (L.factorial : ℝ))
        = ((m' + 1 : ℕ) : ℝ) * (((L + m').choose m' * m'.factorial * L.factorial : ℕ) : ℝ) := by
          rw [hfac_succ]; push_cast; ring
      _ = (((m' + 1) * (L + m').factorial : ℕ) : ℝ) := by rw [hch]; push_cast; ring
      _ ≤ ((m' + 1 + L).factorial : ℝ) := by exact_mod_cast hle_nat
  have hpos1 : (0 : ℝ) < ((m' + 1 + L).factorial : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ((m' + 1).factorial : ℝ) * (L.factorial : ℝ) := by positivity
  rw [div_le_div_iff₀ hpos1 hpos2, one_mul]; exact hmul

private lemma sum_natIndexFinset_norm_xiTerm_le (m' L : ℕ) (ω t : ℝ) (q : Fin (m' + 1) → ℤ) :
    ∑ α ∈ natIndexFinset (m' + 1) L, ‖xiTerm (m' + 1) ω t q α‖ ≤
      xiMajorant (m' + 1) ω t q L := by
  have hpt {α : Fin (m' + 1) → ℕ} (hα : α ∈ natIndexFinset (m' + 1) L) :
      ‖xiTerm (m' + 1) ω t q α‖ ≤
        (|t| ^ (m' + 1) / ((m' + 1 + L).factorial : ℝ)) *
          ((∑ k, |(q k : ℝ)|) * |ω * t|) ^ L := by
    have hL : ∑ k, α k = L := mem_natIndexFinset.1 hα
    have hnorm : ‖xiTerm (m' + 1) ω t q α‖ =
        (|t| ^ (m' + 1 + L) / ((m' + 1 + L).factorial : ℝ)) * |ω| ^ L *
          ∏ k : Fin (m' + 1), |(partialSum q k : ℝ)| ^ α k := by
      simp only [xiTerm_def, hL, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast, Complex.norm_I, one_mul, norm_prod, Complex.norm_intCast]
    rw [hnorm]
    refine (mul_le_mul_of_nonneg_left (prod_abs_partialSum_le q hα) (by positivity)).trans_eq ?_
    rw [pow_add, abs_mul, mul_pow, mul_pow]; ring
  calc
    ∑ α ∈ natIndexFinset (m' + 1) L, ‖xiTerm (m' + 1) ω t q α‖
      ≤ ∑ _α ∈ natIndexFinset (m' + 1) L,
          (|t| ^ (m' + 1) / ((m' + 1 + L).factorial : ℝ)) *
            ((∑ k, |(q k : ℝ)|) * |ω * t|) ^ L := Finset.sum_le_sum fun α hα ↦ hpt hα
    _ = ((L + m').choose m' : ℝ) / ((m' + 1 + L).factorial : ℝ) *
          (|t| ^ (m' + 1) * ((∑ k, |(q k : ℝ)|) * |ω * t|) ^ L) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_natIndexFinset_eq_choose (by omega) L,
          show L + (m' + 1) - 1 = L + m' by omega, show m' + 1 - 1 = m' by omega]; ring
    _ ≤ (1 / (((m' + 1).factorial : ℝ) * (L.factorial : ℝ))) *
          (|t| ^ (m' + 1) * ((∑ k, |(q k : ℝ)|) * |ω * t|) ^ L) :=
        mul_le_mul_of_nonneg_right (choose_div_factorial_succ_le m' L) (by positivity)
    _ = xiMajorant (m' + 1) ω t q L := by rw [xiMajorant]; ring

/-- Absolute summability of the series defining `scalarFactor`. -/
theorem summable_norm_xiTerm (m : ℕ) (ω t : ℝ) (q : Fin m → ℤ) :
    Summable fun α ↦ ‖xiTerm m ω t q α‖ := by
  cases m with
  | zero => exact Summable.of_finite
  | succ m' =>
    have hg : Summable (xiMajorant (m' + 1) ω t q) :=
      (hasSum_exp_bound _ _).summable
    have htsum_le (L : ℕ) :
        (∑' α : ↥(natIndexFinset (m' + 1) L), ‖xiTerm (m' + 1) ω t q α.1‖) ≤
          xiMajorant (m' + 1) ω t q L := by
      rw [tsum_fintype,
        Finset.sum_coe_sort (natIndexFinset (m' + 1) L) (fun α ↦ ‖xiTerm (m' + 1) ω t q α‖)]
      exact sum_natIndexFinset_norm_xiTerm_le m' L ω t q
    have hsig : Summable fun p : Σ L : ℕ, ↥(natIndexFinset (m' + 1) L) ↦
        ‖xiTerm (m' + 1) ω t q p.2.1‖ :=
      (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨fun _ ↦ Summable.of_finite,
        Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) htsum_le hg⟩
    exact (summable_sigma_natIndex (fun α ↦ ‖xiTerm (m' + 1) ω t q α‖)).1 hsig

/-- Summability of the series defining `scalarFactor`. -/
theorem summable_xiTerm (m : ℕ) (ω t : ℝ) (q : Fin m → ℤ) :
    Summable (xiTerm m ω t q) :=
  (summable_norm_xiTerm m ω t q).of_norm

/-- Decomposition of `scalarFactor` as a `ℕ`-indexed sum of homogeneous fibers `xiFiber`. -/
theorem scalarFactor_eq_tsum_xiFiber (m : ℕ) (ω t : ℝ) (q : Fin m → ℤ) :
    scalarFactor m ω t q = ∑' L : ℕ, xiFiber m ω t q L := by
  rw [scalarFactor_def]
  have hsig : Summable fun p : Σ L : ℕ, ↥(natIndexFinset m L) ↦ xiTerm m ω t q p.2.1 :=
    (summable_sigma_natIndex (xiTerm m ω t q)).2 (summable_xiTerm m ω t q)
  rw [tsum_eq_sigma_natIndex (xiTerm m ω t q), hsig.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  refine tsum_congr fun L ↦ ?_
  rw [tsum_fintype, Finset.sum_coe_sort (natIndexFinset m L) (fun α ↦ xiTerm m ω t q α),
    xiFiber_def]

/-- Norm bound on the degree-`L` fiber `xiFiber m ω t q L` for `1 ≤ m`. -/
theorem norm_xiFiber_le {m : ℕ} (hm : 1 ≤ m) (ω t : ℝ) (q : Fin m → ℤ) (L : ℕ) :
    ‖xiFiber m ω t q L‖ ≤
      (|t| ^ m / (m.factorial : ℝ)) * (((∑ k, |(q k : ℝ)|) * |ω * t|) ^ L / (L.factorial : ℝ)) := by
  cases m with
  | zero => exact absurd hm (by decide)
  | succ m' =>
    rw [xiFiber_def]
    exact (norm_sum_le _ _).trans (sum_natIndexFinset_norm_xiTerm_le m' L ω t q)

/-- Absolute summability of the fiber series `∑' L, xiFiber m ω t q L` for `1 ≤ m`. -/
theorem summable_norm_xiFiber {m : ℕ} (hm : 1 ≤ m) (ω t : ℝ) (q : Fin m → ℤ) :
    Summable fun L : ℕ ↦ ‖xiFiber m ω t q L‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_xiFiber_le hm ω t q)
    (hasSum_exp_bound (|t| ^ m / (m.factorial : ℝ)) ((∑ k, |(q k : ℝ)|) * |ω * t|)).summable

/-- Coarse absolute series bound `∑' α, ‖xiTerm m ω t q α‖ ≤ (|t| ^ m / m!) * exp(‖q‖₁ * |ω * t|)`
for `1 ≤ m`. -/
theorem tsum_norm_xiTerm_le {m : ℕ} (hm : 1 ≤ m) (ω t : ℝ) (q : Fin m → ℤ) :
    (∑' α, ‖xiTerm m ω t q α‖) ≤
      (|t| ^ m / (m.factorial : ℝ)) * Real.exp ((∑ k, |(q k : ℝ)|) * |ω * t|) := by
  cases m with
  | zero => exact absurd hm (by decide)
  | succ m' =>
    have hg : HasSum (xiMajorant (m' + 1) ω t q)
        ((|t| ^ (m' + 1) / ((m' + 1).factorial : ℝ)) * Real.exp ((∑ k, |(q k : ℝ)|) * |ω * t|)) :=
      hasSum_exp_bound _ _
    have hsig : Summable fun p : Σ L : ℕ, ↥(natIndexFinset (m' + 1) L) ↦
        ‖xiTerm (m' + 1) ω t q p.2.1‖ :=
      (summable_sigma_natIndex (fun α ↦ ‖xiTerm (m' + 1) ω t q α‖)).2
        (summable_norm_xiTerm (m' + 1) ω t q)
    have hfsum : Summable fun L : ℕ ↦
        ∑ α ∈ natIndexFinset (m' + 1) L, ‖xiTerm (m' + 1) ω t q α‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (fun L ↦ sum_natIndexFinset_norm_xiTerm_le m' L ω t q) hg.summable
    calc
      ∑' α, ‖xiTerm (m' + 1) ω t q α‖
        = ∑' L : ℕ, ∑ α ∈ natIndexFinset (m' + 1) L, ‖xiTerm (m' + 1) ω t q α‖ := by
          rw [tsum_eq_sigma_natIndex (fun α ↦ ‖xiTerm (m' + 1) ω t q α‖),
            hsig.tsum_sigma' (fun _ ↦ Summable.of_finite)]
          refine tsum_congr fun L ↦ ?_
          rw [tsum_fintype,
            Finset.sum_coe_sort (natIndexFinset (m' + 1) L) (fun α ↦ ‖xiTerm (m' + 1) ω t q α‖)]
      _ ≤ ∑' L : ℕ, xiMajorant (m' + 1) ω t q L :=
          hfsum.tsum_le_tsum (fun L ↦ sum_natIndexFinset_norm_xiTerm_le m' L ω t q) hg.summable
      _ = _ := hg.tsum_eq

/-! ### Derivative recursion for $\xi_{\mathbf{p}}(t)$ -/

private noncomputable def xiFiberDeriv (m : ℕ) (ω s : ℝ) (q : Fin (m + 1) → ℤ) (L : ℕ) : ℂ :=
  ((s : ℂ) ^ (m + L) / ((m + L).factorial : ℂ)) * (Complex.I * (ω : ℂ)) ^ L *
    ∑ α ∈ natIndexFinset (m + 1) L, ∏ k : Fin (m + 1), (partialSum q k : ℂ) ^ α k

private lemma hasDerivAt_xiFiber (m : ℕ) (ω s : ℝ) (q : Fin (m + 1) → ℤ) (L : ℕ) :
    HasDerivAt (fun x : ℝ ↦ xiFiber (m + 1) ω x q L) (xiFiberDeriv m ω s q L) s := by
  let c : ℂ := (Complex.I * (ω : ℂ)) ^ L *
    ∑ α ∈ natIndexFinset (m + 1) L, ∏ k : Fin (m + 1), (partialSum q k : ℂ) ^ α k
  have hfun : (fun x : ℝ ↦ xiFiber (m + 1) ω x q L) =
      fun x : ℝ ↦ ((x : ℂ) ^ (m + 1 + L) / ((m + 1 + L).factorial : ℂ)) * c := by
    ext x; rw [xiFiber_eq_mul_sum, mul_assoc]
  rw [hfun]
  have hpow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (m + 1 + L))
      (((m + 1 + L : ℕ) : ℂ) * (s : ℂ) ^ (m + L)) s := by
    simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (m + 1 + L) (s : ℂ)).comp_ofReal
  refine ((hpow.div_const ((m + 1 + L).factorial : ℂ)).mul_const c).congr_deriv ?_
  have hfacC : ((m + 1 + L).factorial : ℂ) = ((m + 1 + L : ℕ) : ℂ) * ((m + L).factorial : ℂ) := by
    exact_mod_cast (by rw [show m + 1 + L = (m + L) + 1 by omega, Nat.factorial_succ] :
      (m + 1 + L).factorial = (m + 1 + L) * (m + L).factorial)
  have hne1 : ((m + 1 + L : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [xiFiberDeriv, hfacC, mul_div_mul_left _ _ hne1, mul_assoc]

private lemma norm_xiFiberDeriv_le_of_mem_ball {m : ℕ} {R : ℝ} (ω : ℝ) (q : Fin (m + 1) → ℤ)
    (L : ℕ) {s : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) R) :
    ‖xiFiberDeriv m ω s q L‖ ≤
      (R ^ m / (m.factorial : ℝ)) * (((∑ k, |(q k : ℝ)|) * |ω| * R) ^ L / (L.factorial : ℝ)) := by
  have hsR : |s| ≤ R := le_of_lt (by simpa [Real.dist_eq] using hs)
  have hR_nonneg : 0 ≤ R := (abs_nonneg s).trans hsR
  let C : ℝ := ∑ k : Fin (m + 1), |(q k : ℝ)|
  have hsum_norm :
      ‖∑ α ∈ natIndexFinset (m + 1) L, ∏ k : Fin (m + 1), (partialSum q k : ℂ) ^ α k‖ ≤
        ((L + m).choose m : ℝ) * C ^ L := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ α ∈ natIndexFinset (m + 1) L, ‖∏ k : Fin (m + 1), (partialSum q k : ℂ) ^ α k‖
        ≤ ∑ _α ∈ natIndexFinset (m + 1) L, C ^ L := Finset.sum_le_sum fun α hα ↦ by
          rw [norm_prod]
          exact (Finset.prod_congr rfl fun k _ ↦ by
            rw [norm_pow, Complex.norm_intCast]).trans_le (prod_abs_partialSum_le q hα)
      _ = ((L + m).choose m : ℝ) * C ^ L := by
          rw [Finset.sum_const, nsmul_eq_mul, card_natIndexFinset_eq_choose (by omega) L,
            show L + (m + 1) - 1 = L + m by omega, show m + 1 - 1 = m by omega]
  have hch : ((L + m).choose m : ℝ) / ((m + L).factorial : ℝ) =
      1 / ((m.factorial : ℝ) * (L.factorial : ℝ)) := by
    have hnat : (L + m).choose m * (m.factorial * L.factorial) = (m + L).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m L)
      rw [Nat.add_sub_cancel] at h
      rw [← mul_assoc, h, Nat.add_comm]
    rw [div_eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) (by positivity), one_mul]
    exact_mod_cast hnat
  have hnorm : ‖xiFiberDeriv m ω s q L‖ =
      (|s| ^ (m + L) / ((m + L).factorial : ℝ)) * |ω| ^ L *
        ‖∑ α ∈ natIndexFinset (m + 1) L, ∏ k : Fin (m + 1), (partialSum q k : ℂ) ^ α k‖ := by
    simp only [xiFiberDeriv, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast, Complex.norm_I, one_mul]
  rw [hnorm]
  calc
    (|s| ^ (m + L) / ((m + L).factorial : ℝ)) * |ω| ^ L *
        ‖∑ α ∈ natIndexFinset (m + 1) L, ∏ k : Fin (m + 1), (partialSum q k : ℂ) ^ α k‖
      ≤ (R ^ (m + L) / ((m + L).factorial : ℝ)) * |ω| ^ L * (((L + m).choose m : ℝ) * C ^ L) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg s) hsR _) (Nat.cast_nonneg _))
          (pow_nonneg (abs_nonneg ω) _))
          hsum_norm (norm_nonneg _) (by positivity)
    _ = (((L + m).choose m : ℝ) / ((m + L).factorial : ℝ)) * (R ^ (m + L) * (C * |ω|) ^ L) := by
        rw [mul_pow]; ring
    _ = (R ^ m / (m.factorial : ℝ)) * ((C * |ω| * R) ^ L / (L.factorial : ℝ)) := by
        rw [hch, pow_add, mul_pow, mul_pow]; ring

private lemma hasDerivAt_scalarFactor_tsum_deriv (m : ℕ) (ω t : ℝ) (q : Fin (m + 1) → ℤ) :
    HasDerivAt (fun x : ℝ ↦ scalarFactor (m + 1) ω x q) (∑' L : ℕ, xiFiberDeriv m ω t q L) t := by
  let R : ℝ := |t| + 1
  have hR : 0 < R := by positivity
  have hu : Summable fun L : ℕ ↦
      (R ^ m / (m.factorial : ℝ)) * (((∑ k, |(q k : ℝ)|) * |ω| * R) ^ L / (L.factorial : ℝ)) :=
    (hasSum_exp_bound _ _).summable
  have hg0 : Summable fun L : ℕ ↦ xiFiber (m + 1) ω 0 q L := by
    simp only [xiFiber_zero_time]; exact summable_zero
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected (fun L y _ ↦ hasDerivAt_xiFiber m ω y q L)
    (fun L y hy ↦ norm_xiFiberDeriv_le_of_mem_ball ω q L hy) (Metric.mem_ball_self hR) hg0
    (show t ∈ Metric.ball (0 : ℝ) R by simp [R])
  rwa [show (fun x : ℝ ↦ ∑' L : ℕ, xiFiber (m + 1) ω x q L) =
      fun x : ℝ ↦ scalarFactor (m + 1) ω x q from
    funext fun x ↦ (scalarFactor_eq_tsum_xiFiber (m + 1) ω x q).symm] at hderiv

private lemma hasSum_complex_exp (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
  simpa only [← Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp z

/-- Base-case derivative of `scalarFactor` at `m = 1`:
$\frac{d}{dt}\xi_{[p]}(t) = \exp(i p \omega t)$. -/
theorem hasDerivAt_scalarFactor_one (ω t : ℝ) (q : Fin 1 → ℤ) :
    HasDerivAt (fun s : ℝ ↦ scalarFactor 1 ω s q)
      (Complex.exp (Complex.I * (q 0 : ℂ) * (ω : ℂ) * (t : ℂ))) t := by
  refine (hasDerivAt_scalarFactor_tsum_deriv 0 ω t q).congr_deriv ?_
  have h1 (L : ℕ) : natIndexFinset 1 L = {fun _ : Fin 1 ↦ L} := by
    ext α; rw [mem_natIndexFinset, Finset.mem_singleton, funext_iff, Fin.forall_fin_one]; simp
  have hterm (L : ℕ) : xiFiberDeriv 0 ω t q L =
      (Complex.I * (q 0 : ℂ) * (ω : ℂ) * (t : ℂ)) ^ L / (L.factorial : ℂ) := by
    rw [xiFiberDeriv, h1, Finset.sum_singleton, Fin.prod_univ_one, partialSum_zero, Nat.zero_add]
    ring
  simp_rw [hterm]
  exact (hasSum_complex_exp _).tsum_eq

/-- Recursive derivative identity for `scalarFactor`: for `1 ≤ m`,
$\frac{d}{dt}\xi_{\mathbf{p}}(t) = \xi_{\mathrm{tail}(\mathbf{p})}(t) \exp(i p_0 \omega t)$. -/
theorem hasDerivAt_scalarFactor_succ {m : ℕ} (hm : 1 ≤ m) (ω t : ℝ) (q : Fin (m + 1) → ℤ) :
    HasDerivAt (fun s : ℝ ↦ scalarFactor (m + 1) ω s q)
      (scalarFactor m ω t (Fin.tail q) *
        Complex.exp (Complex.I * (q 0 : ℂ) * (ω : ℂ) * (t : ℂ))) t := by
  refine (hasDerivAt_scalarFactor_tsum_deriv m ω t q).congr_deriv ?_
  let z : ℂ := Complex.I * (q 0 : ℂ) * (ω : ℂ) * (t : ℂ)
  let b : Fin m → ℂ := fun k ↦ (partialSum (Fin.tail q) k : ℂ)
  have hterm (L : ℕ) : xiFiberDeriv m ω t q L = ∑ R ∈ Finset.range (L + 1),
      xiFiber m ω t (Fin.tail q) R * (z ^ (L - R) / ((L - R).factorial : ℂ)) := by
    have hsplit : ∑ α ∈ natIndexFinset (m + 1) L, ∏ k : Fin (m + 1), (partialSum q k : ℂ) ^ α k =
        ∑ α ∈ natIndexFinset (m + 1) L,
          (q 0 : ℂ) ^ α 0 * ∏ k : Fin m, ((q 0 : ℂ) + b k) ^ α k.succ :=
      Finset.sum_congr rfl fun α _ ↦ by
        rw [Fin.prod_univ_succ, partialSum_zero]
        exact congrArg _ (Finset.prod_congr rfl fun k _ ↦ by rw [partialSum_succ, Int.cast_add])
    have hrew : xiFiberDeriv m ω t q L =
        ((t : ℂ) ^ (m + L) * (Complex.I * (ω : ℂ)) ^ L) *
          ((∑ α ∈ natIndexFinset (m + 1) L,
            (q 0 : ℂ) ^ α 0 * ∏ k : Fin m, ((q 0 : ℂ) + b k) ^ α k.succ) /
            ((m + L).factorial : ℂ)) := by
      rw [xiFiberDeriv, hsplit]; ring
    rw [hrew, sum_natIndexFinset_mul_add_pow_div_factorial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    have hRL : R ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hR)
    have ht_pow : (t : ℂ) ^ (m + L) = (t : ℂ) ^ (m + R) * (t : ℂ) ^ (L - R) := by
      rw [← pow_add, show m + R + (L - R) = m + L by omega]
    have hw_pow : (Complex.I * (ω : ℂ)) ^ L =
        (Complex.I * (ω : ℂ)) ^ R * (Complex.I * (ω : ℂ)) ^ (L - R) := by
      rw [← pow_add, show R + (L - R) = L by omega]
    rw [xiFiber_eq_mul_sum, ht_pow, hw_pow]
    dsimp only [z, b]; rw [mul_pow, mul_pow, mul_pow]; ring
  simp_rw [hterm]
  have hg : Summable fun n : ℕ ↦ ‖z ^ n / (n.factorial : ℂ)‖ := by
    simpa only [norm_div, norm_pow, Complex.norm_natCast] using
      (NormedSpace.expSeries_div_hasSum_exp ‖z‖).summable
  rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (summable_norm_xiFiber hm ω t _) hg,
    ← scalarFactor_eq_tsum_xiFiber, (hasSum_complex_exp z).tsum_eq]

/-- Continuity of `t ↦ scalarFactor m ω t q` for all `m : ℕ`. -/
theorem continuous_scalarFactor (m : ℕ) (ω : ℝ) (q : Fin m → ℤ) :
    Continuous fun t ↦ scalarFactor m ω t q := by
  cases m with
  | zero =>
    have hconst : (fun t : ℝ ↦ scalarFactor 0 ω t q) = fun _ ↦ 1 := by
      ext t; rw [scalarFactor_def, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      simp [xiTerm_def]
    rw [hconst]; exact continuous_const
  | succ m' => cases m' with
    | zero => exact continuous_iff_continuousAt.2 fun t ↦
        (hasDerivAt_scalarFactor_one ω t q).continuousAt
    | succ m'' => exact continuous_iff_continuousAt.2 fun t ↦
        (hasDerivAt_scalarFactor_succ (Nat.succ_le_succ (Nat.zero_le m'')) ω t q).continuousAt

/-! ### Sharp polynomial norm bound -/

private lemma norm_exp_I_int_mul_ofReal (k : ℤ) (ω s : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (s : ℂ))‖ = 1 := by
  have harg : Complex.I * (k : ℂ) * (ω : ℂ) * (s : ℂ) =
      (((k : ℝ) * ω * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Sharp polynomial bound $\|\xi_{\mathbf{p}}(t)\| \le |t|^m / m!$ for all $1 \le m$. -/
theorem norm_scalarFactor_le {m : ℕ} (hm : 1 ≤ m) (ω t : ℝ) (q : Fin m → ℤ) :
    ‖scalarFactor m ω t q‖ ≤ |t| ^ m / (m.factorial : ℝ) := by
  induction m generalizing t with
  | zero => exact absurd hm (by decide)
  | succ m' ih =>
    cases m' with
    | zero =>
      have hint : IntervalIntegrable
          (fun s : ℝ ↦ Complex.exp (Complex.I * (q 0 : ℂ) * (ω : ℂ) * (s : ℂ))) volume (0 : ℝ) t :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 t
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_scalarFactor_one ω s q) hint
      rw [scalarFactor_zero_time, sub_zero] at heq; rw [← heq]
      calc
        ‖∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * (q 0 : ℂ) * (ω : ℂ) * (s : ℂ))‖
          ≤ |∫ _s in (0 : ℝ)..t, (1 : ℝ)| := by
            refine intervalIntegral.norm_integral_le_abs_of_norm_le
              (Filter.Eventually.of_forall fun (s : ℝ) ↦ ?_)
              (continuous_const.intervalIntegrable 0 t)
            rw [norm_exp_I_int_mul_ofReal]
        _ = |t| ^ 1 / ((1 : ℕ).factorial : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
            norm_num
    | succ m'' =>
      have hm' : 1 ≤ m'' + 1 := Nat.succ_le_succ (Nat.zero_le m'')
      have hint : IntervalIntegrable
          (fun s : ℝ ↦ scalarFactor (m'' + 1) ω s (Fin.tail q) *
            Complex.exp (Complex.I * (q 0 : ℂ) * (ω : ℂ) * (s : ℂ))) volume (0 : ℝ) t :=
        ((continuous_scalarFactor (m'' + 1) ω (Fin.tail q)).mul
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 t
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_scalarFactor_succ hm' ω s q) hint
      rw [scalarFactor_zero_time, sub_zero] at heq; rw [← heq]
      let g : ℝ → ℝ := fun s ↦ |s - 0| ^ (m'' + 1) / ((m'' + 1).factorial : ℝ)
      have hfac : ((m'' + 2).factorial : ℝ) =
          ((m'' + 2 : ℕ) : ℝ) * ((m'' + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (m'' + 1)
      calc
        ‖∫ s in (0 : ℝ)..t, scalarFactor (m'' + 1) ω s (Fin.tail q) *
            Complex.exp (Complex.I * (q 0 : ℂ) * (ω : ℂ) * (s : ℂ))‖
          ≤ |∫ s in (0 : ℝ)..t, g s| := by
            refine intervalIntegral.norm_integral_le_abs_of_norm_le
              (Filter.Eventually.of_forall fun (s : ℝ) ↦ ?_)
              ((((continuous_id.sub continuous_const).abs).pow (m'' + 1)).div_const
                _ |>.intervalIntegrable 0 t)
            rw [norm_mul, norm_exp_I_int_mul_ofReal, mul_one]
            simpa [g, sub_zero] using ih hm' s (Fin.tail q)
        _ = |t| ^ (m'' + 2) / ((m'' + 2).factorial : ℝ) := by
            rw [intervalIntegral.abs_intervalIntegral_eq]
            dsimp only [g]
            rw [MeasureTheory.integral_div, integral_pow_abs_sub_uIoc, sub_zero,
              abs_of_nonneg (by positivity), show m'' + 1 + 1 = m'' + 2 by omega, hfac]
            push_cast; rw [div_div, show (m'' : ℝ) + 1 + 1 = (m'' : ℝ) + 2 by ring]

/-! ### Periodicity and finite-support Fourier expansion -/

/-- Recursive Fourier coefficients $\xi_{\mathbf{p}}^{(k)}$ for the finite-support Fourier
representation of `scalarFactor`. -/
noncomputable def scalarFactorFourierCoeff : (m : ℕ) → ℝ → (Fin m → ℤ) → ℤ → ℂ
  | 0, _, _, _ => 0
  | 1, ω, q, k =>
    if k = q 0 then 1 / (Complex.I * (ω : ℂ) * (q 0 : ℂ))
    else if k = 0 then -1 / (Complex.I * (ω : ℂ) * (q 0 : ℂ))
    else 0
  | m + 2, ω, q, k =>
    if k = 0 then
      let B : ℤ := ∑ i : Fin (m + 2), ((q i).natAbs : ℤ)
      ∑ j ∈ Finset.Icc (-B) B,
        (-1 / (Complex.I * (ω : ℂ) * ((j : ℂ) + (q 0 : ℂ)))) *
          scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) j
    else
      (1 / (Complex.I * (ω : ℂ) * (k : ℂ))) *
        scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) (k - q 0)

/-- Evaluation of `scalarFactorFourierCoeff` at `m = 0`. -/
@[simp, grind =]
theorem scalarFactorFourierCoeff_zero (ω : ℝ) (q : Fin 0 → ℤ) (k : ℤ) :
    scalarFactorFourierCoeff 0 ω q k = 0 :=
  rfl

/-- Evaluation of `scalarFactorFourierCoeff` at `m = 1`. -/
theorem scalarFactorFourierCoeff_one (ω : ℝ) (q : Fin 1 → ℤ) (k : ℤ) :
    scalarFactorFourierCoeff 1 ω q k =
      if k = q 0 then 1 / (Complex.I * (ω : ℂ) * (q 0 : ℂ))
      else if k = 0 then -1 / (Complex.I * (ω : ℂ) * (q 0 : ℂ))
      else 0 :=
  rfl

/-- Recursive equation for `scalarFactorFourierCoeff` at `m + 2`. -/
theorem scalarFactorFourierCoeff_succ_succ (m : ℕ) (ω : ℝ) (q : Fin (m + 2) → ℤ) (k : ℤ) :
    scalarFactorFourierCoeff (m + 2) ω q k =
      if k = 0 then
        let B : ℤ := ∑ i : Fin (m + 2), ((q i).natAbs : ℤ)
        ∑ j ∈ Finset.Icc (-B) B,
          (-1 / (Complex.I * (ω : ℂ) * ((j : ℂ) + (q 0 : ℂ)))) *
            scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) j
      else
        (1 / (Complex.I * (ω : ℂ) * (k : ℂ))) *
          scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) (k - q 0) :=
  rfl

/-- Support characterization of `scalarFactorFourierCoeff`: nonzero coefficients occur only at
`k = 0` or at a partial sum `partialSum q w`. -/
theorem scalarFactorFourierCoeff_support (m : ℕ) (ω : ℝ) (q : Fin m → ℤ) (k : ℤ) :
    scalarFactorFourierCoeff m ω q k ≠ 0 → k = 0 ∨ ∃ w : Fin m, k = partialSum q w := by
  induction m generalizing k with
  | zero => simp
  | succ m' ih => cases m' with
    | zero =>
      rw [scalarFactorFourierCoeff_one]
      intro hne
      by_cases h1 : k = q 0
      · exact Or.inr ⟨0, by rw [h1, partialSum_zero]⟩
      · by_cases h2 : k = 0
        · exact Or.inl h2
        · simp [h1, h2] at hne
    | succ m'' =>
      rw [scalarFactorFourierCoeff_succ_succ]
      intro hne
      by_cases hk : k = 0
      · exact Or.inl hk
      · simp only [hk, ↓reduceIte, mul_ne_zero_iff] at hne
        rcases ih (Fin.tail q) (k - q 0) hne.2 with h0 | ⟨w, hw⟩
        · exact Or.inr ⟨0, by rw [partialSum_zero]; omega⟩
        · exact Or.inr ⟨w.succ, by rw [partialSum_succ, ← hw]; ring⟩

private def fourierBound {m : ℕ} (q : Fin m → ℤ) : ℤ :=
  ∑ j : Fin m, ((q j).natAbs : ℤ)

private lemma fourierBound_nonneg {m : ℕ} (q : Fin m → ℤ) : 0 ≤ fourierBound q :=
  Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _

private lemma mem_Icc_fourierBound_of_ne_zero {m : ℕ} (ω : ℝ) (q : Fin m → ℤ) {k : ℤ}
    (hk : scalarFactorFourierCoeff m ω q k ≠ 0) :
    k ∈ Finset.Icc (-fourierBound q) (fourierBound q) := by
  rcases scalarFactorFourierCoeff_support m ω q k hk with rfl | ⟨w, rfl⟩
  · exact Finset.mem_Icc.2 ⟨by linarith [fourierBound_nonneg q], fourierBound_nonneg q⟩
  · exact Finset.mem_Icc.2 (abs_le.1 (abs_partialSum_int_le q w))

private lemma sum_Iic_tail_eq_Icc {m : ℕ} (q : Fin (m + 1) → ℤ)
    (hsum : ∀ v w : Fin (m + 1), v ≤ w → ∑ l ∈ Finset.Icc v w, q l ≠ 0)
    (v w : Fin m) (hvw : v ≤ w) :
    ∑ l ∈ Finset.Icc v w, Fin.tail q l ≠ 0 := by
  have hsub : (Finset.Icc v w).image Fin.succ = Finset.Icc v.succ w.succ := by
    ext x; simp only [Finset.mem_image, Finset.mem_Icc]
    refine ⟨?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
    · rintro ⟨l, ⟨hl1, hl2⟩, rfl⟩
      exact ⟨Fin.succ_le_succ_iff.2 hl1, Fin.succ_le_succ_iff.2 hl2⟩
    · obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero
        (Fin.ne_zero_of_lt (lt_of_lt_of_le (Fin.succ_pos v) hx1))
      exact ⟨l, ⟨Fin.succ_le_succ_iff.1 hx1, Fin.succ_le_succ_iff.1 hx2⟩, rfl⟩
  have heq : ∑ l ∈ Finset.Icc v w, Fin.tail q l = ∑ l ∈ Finset.Icc v.succ w.succ, q l := by
    rw [← hsub, Finset.sum_image fun a _ b _ hab ↦ Fin.succ_injective _ hab]; rfl
  rw [heq]; exact hsum v.succ w.succ (Fin.succ_le_succ_iff.2 hvw)

private lemma coeff_tail_neg_head_eq_zero {m : ℕ} (ω : ℝ) (q : Fin (m + 2) → ℤ)
    (hsum : ∀ v w : Fin (m + 2), v ≤ w → ∑ l ∈ Finset.Icc v w, q l ≠ 0) :
    scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) (-q 0) = 0 := by
  by_contra hne
  rcases scalarFactorFourierCoeff_support (m + 1) ω (Fin.tail q) (-q 0) hne with h0 | ⟨w, hw⟩
  · have hq0 := hsum 0 0 le_rfl; simp only [Finset.Icc_self, Finset.sum_singleton] at hq0; omega
  · have hzw := hsum 0 w.succ (Fin.zero_le _)
    have hps : ∑ l ∈ Finset.Icc 0 w.succ, q l = partialSum q w.succ := by
      rw [partialSum_eq_sum_Iic]; rfl
    rw [hps, partialSum_succ, ← hw, add_neg_cancel] at hzw; exact hzw rfl

private lemma sum_shift_tail_coeff {m : ℕ} (ω : ℝ) (q : Fin (m + 2) → ℤ)
    (h0 : scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) (-q 0) = 0) (f : ℤ → ℂ) :
    ∑ k ∈ (Finset.Icc (-fourierBound q) (fourierBound q)).erase 0,
        scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) (k - q 0) * f k =
      ∑ j ∈ Finset.Icc (-fourierBound (Fin.tail q)) (fourierBound (Fin.tail q)),
        scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) j * f (j + q 0) := by
  let S₁ := (Finset.Icc (-fourierBound q) (fourierBound q)).erase 0
  let S₂ := Finset.Icc (-fourierBound (Fin.tail q)) (fourierBound (Fin.tail q))
  have h1 : ∑ k ∈ S₁, scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) (k - q 0) * f k =
      ∑ k ∈ S₁.filter (fun k ↦ k - q 0 ∈ S₂),
        scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) (k - q 0) * f k := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_).symm
    have hnot : k - q 0 ∉ S₂ := fun hmem ↦ hk (Finset.mem_filter.2 ⟨‹_›, hmem⟩)
    have hzero : scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) (k - q 0) = 0 := by
      by_contra hne; exact hnot (mem_Icc_fourierBound_of_ne_zero ω (Fin.tail q) hne)
    rw [hzero, zero_mul]
  have h2 : ∑ j ∈ S₂, scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) j * f (j + q 0) =
      ∑ j ∈ S₂.filter (fun j ↦ j + q 0 ≠ 0),
        scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) j * f (j + q 0) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
    have hjeq : j = -q 0 := by
      have hne : ¬ j + q 0 ≠ 0 := fun hnz ↦ hj (Finset.mem_filter.2 ⟨‹_›, hnz⟩); omega
    rw [hjeq, h0, zero_mul]
  rw [h1, h2]
  refine Finset.sum_bij' (fun k _ ↦ k - q 0) (fun j _ ↦ j + q 0) ?_ ?_ (fun _ _ ↦ by omega)
    (fun _ _ ↦ by omega) (fun k _ ↦ by rw [sub_add_cancel])
  · intro k hk; rcases Finset.mem_filter.1 hk with ⟨hkS, hkS2⟩
    exact Finset.mem_filter.2 ⟨hkS2, by have := (Finset.mem_erase.1 hkS).1; omega⟩
  · intro j hj; rcases Finset.mem_filter.1 hj with ⟨hjS2, hjnz⟩
    have hj_icc := Finset.mem_Icc.1 hjS2
    have hfb : fourierBound q = ((q 0).natAbs : ℤ) + fourierBound (Fin.tail q) := by
      rw [fourierBound, Fin.sum_univ_succ, fourierBound]; rfl
    have hq0_abs : -((q 0).natAbs : ℤ) ≤ q 0 ∧ q 0 ≤ ((q 0).natAbs : ℤ) :=
      abs_le.1 (Int.abs_eq_natAbs (q 0)).le
    refine Finset.mem_filter.2
      ⟨Finset.mem_erase.2 ⟨hjnz, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, ?_⟩
    simp only [S₂, add_sub_cancel_right] at hjS2 ⊢; exact hjS2

private noncomputable def scalarFourierSum (m : ℕ) (ω : ℝ) (q : Fin m → ℤ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-fourierBound q) (fourierBound q),
    scalarFactorFourierCoeff m ω q k * Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ))

private lemma hasDerivAt_exp_I_int_mul (k : ℤ) (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (s : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) *
        (Complex.I * (k : ℂ) * (ω : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (k : ℂ) * (ω : ℂ) * (s : ℂ))
      (Complex.I * (k : ℂ) * (ω : ℂ) * 1) t :=
    Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (k : ℂ) * (ω : ℂ))
  simpa only [Function.comp_def, mul_one] using (Complex.hasDerivAt_exp _).comp t hlin

private lemma scalarFourierSum_succ_succ_zero {m : ℕ} {ω : ℝ} (q : Fin (m + 2) → ℤ)
    (hsum : ∀ v w : Fin (m + 2), v ≤ w → ∑ l ∈ Finset.Icc v w, q l ≠ 0) :
    scalarFourierSum (m + 2) ω q 0 = 0 := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-fourierBound q) (fourierBound q) :=
    Finset.mem_Icc.2 ⟨by linarith [fourierBound_nonneg q], fourierBound_nonneg q⟩
  rw [scalarFourierSum]; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [← Finset.add_sum_erase _ _ h0_mem]
  have hhead : scalarFactorFourierCoeff (m + 2) ω q 0 =
      ∑ j ∈ Finset.Icc (-fourierBound (Fin.tail q)) (fourierBound (Fin.tail q)),
        scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) j *
          (-1 / (Complex.I * (ω : ℂ) * ((j : ℂ) + (q 0 : ℂ)))) := by
    simp only [scalarFactorFourierCoeff_succ_succ, ↓reduceIte]
    change ∑ j ∈ Finset.Icc (-fourierBound q) (fourierBound q), _ = _
    have hsub : Finset.Icc (-fourierBound (Fin.tail q)) (fourierBound (Fin.tail q)) ⊆
        Finset.Icc (-fourierBound q) (fourierBound q) := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj ⊢
      have hfb : fourierBound q = ((q 0).natAbs : ℤ) + fourierBound (Fin.tail q) := by
        rw [fourierBound, Fin.sum_univ_succ, fourierBound]; rfl
      omega
    rw [← Finset.sum_subset hsub fun j _ hj ↦ by
      have hcz : scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) j = 0 := by
        by_contra hne; exact hj (mem_Icc_fourierBound_of_ne_zero ω (Fin.tail q) hne)
      rw [hcz, mul_zero]]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have htail : ∑ k ∈ (Finset.Icc (-fourierBound q) (fourierBound q)).erase 0,
        scalarFactorFourierCoeff (m + 2) ω q k =
      ∑ j ∈ Finset.Icc (-fourierBound (Fin.tail q)) (fourierBound (Fin.tail q)),
        scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) j *
          (1 / (Complex.I * (ω : ℂ) * ((j : ℂ) + (q 0 : ℂ)))) := by
    have hcongr : ∑ k ∈ (Finset.Icc (-fourierBound q) (fourierBound q)).erase 0,
          scalarFactorFourierCoeff (m + 2) ω q k =
        ∑ k ∈ (Finset.Icc (-fourierBound q) (fourierBound q)).erase 0,
          scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) (k - q 0) *
            (1 / (Complex.I * (ω : ℂ) * (k : ℂ))) :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp only [scalarFactorFourierCoeff_succ_succ, (Finset.mem_erase.1 hk).1, ↓reduceIte,
          mul_comm]
    rw [hcongr, sum_shift_tail_coeff ω q (coeff_tail_neg_head_eq_zero ω q hsum)]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl
  rw [hhead, htail, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ by ring

private lemma hasDerivAt_scalarFourierSum_succ_succ {m : ℕ} {ω : ℝ} (hω : ω ≠ 0)
    (q : Fin (m + 2) → ℤ)
    (hsum : ∀ v w : Fin (m + 2), v ≤ w → ∑ l ∈ Finset.Icc v w, q l ≠ 0) (t : ℝ) :
    HasDerivAt (scalarFourierSum (m + 2) ω q)
      (scalarFourierSum (m + 1) ω (Fin.tail q) t *
        Complex.exp (Complex.I * (q 0 : ℂ) * (ω : ℂ) * (t : ℂ))) t := by
  refine (HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_exp_I_int_mul k ω t).const_mul _).congr_deriv ?_
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-fourierBound q) (fourierBound q) :=
    Finset.mem_Icc.2 ⟨by linarith [fourierBound_nonneg q], fourierBound_nonneg q⟩
  rw [← Finset.add_sum_erase _ _ h0_mem,
    show scalarFactorFourierCoeff (m + 2) ω q 0 *
      (Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ)) *
        (Complex.I * ((0 : ℤ) : ℂ) * (ω : ℂ))) = 0 by simp, zero_add]
  have hcongr : ∑ k ∈ (Finset.Icc (-fourierBound q) (fourierBound q)).erase 0,
        scalarFactorFourierCoeff (m + 2) ω q k *
          (Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) *
            (Complex.I * (k : ℂ) * (ω : ℂ))) =
      ∑ k ∈ (Finset.Icc (-fourierBound q) (fourierBound q)).erase 0,
        scalarFactorFourierCoeff (m + 1) ω (Fin.tail q) (k - q 0) *
          Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkne : k ≠ 0 := (Finset.mem_erase.1 hk).1
    have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hkne
    simp only [scalarFactorFourierCoeff_succ_succ, hkne, ↓reduceIte]
    field_simp [Complex.I_ne_zero, hωC, hkC]
  rw [hcongr, sum_shift_tail_coeff ω q (coeff_tail_neg_head_eq_zero ω q hsum), scalarFourierSum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : Complex.exp (Complex.I * ((j + q 0 : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * (j : ℂ) * (ω : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (q 0 : ℂ) * (ω : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- Finite-support Fourier expansion of `scalarFactor` under the non-vanishing subinterval-sum
criterion. -/
theorem scalarFactor_eq_sum_fourierCoeff {m : ℕ} (hm : 1 ≤ m) {ω : ℝ} (hω : ω ≠ 0)
    {q : Fin m → ℤ} (hsum : ∀ v w : Fin m, v ≤ w → ∑ l ∈ Finset.Icc v w, q l ≠ 0) (t : ℝ) :
    scalarFactor m ω t q =
      ∑ k ∈ Finset.Icc (-(∑ j, ((q j).natAbs : ℤ))) (∑ j, ((q j).natAbs : ℤ)),
        scalarFactorFourierCoeff m ω q k *
          Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) := by
  change scalarFactor m ω t q = scalarFourierSum m ω q t
  induction m generalizing t with
  | zero => exact absurd hm (by decide)
  | succ m' ih => cases m' with
    | zero =>
      have hq0_ne : q 0 ≠ 0 := by
        simpa only [Finset.Icc_self, Finset.sum_singleton] using hsum 0 0 le_rfl
      have hF_eval (s : ℝ) : scalarFourierSum 1 ω q s =
          (1 / (Complex.I * (ω : ℂ) * (q 0 : ℂ))) *
            (Complex.exp (Complex.I * (q 0 : ℂ) * (ω : ℂ) * (s : ℂ)) - 1) := by
        rw [scalarFourierSum]
        have hfb : fourierBound q = ((q 0).natAbs : ℤ) := by rw [fourierBound, Fin.sum_univ_one]
        have hq0_mem : q 0 ∈ Finset.Icc (-fourierBound q) (fourierBound q) := by
          rw [hfb, Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs]
        have h0_mem : (0 : ℤ) ∈ (Finset.Icc (-fourierBound q) (fourierBound q)).erase (q 0) :=
          Finset.mem_erase.2 ⟨hq0_ne.symm, Finset.mem_Icc.2
            ⟨by linarith [fourierBound_nonneg q], fourierBound_nonneg q⟩⟩
        rw [← Finset.add_sum_erase _ _ hq0_mem, ← Finset.add_sum_erase _ _ h0_mem,
          Finset.sum_eq_zero fun k hk ↦ by
            simp only [scalarFactorFourierCoeff_one,
              (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1,
              (Finset.mem_erase.1 hk).1, ↓reduceIte, zero_mul],
          add_zero]
        simp only [scalarFactorFourierCoeff_one, hq0_ne.symm, ↓reduceIte,
          Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]; ring
      have hderiv (s : ℝ) :
          HasDerivAt (fun x : ℝ ↦ scalarFactor 1 ω x q - scalarFourierSum 1 ω q x) 0 s := by
        have hdF : HasDerivAt (scalarFourierSum 1 ω q)
            (Complex.exp (Complex.I * (q 0 : ℂ) * (ω : ℂ) * (s : ℂ))) s := by
          rw [show scalarFourierSum 1 ω q = fun x : ℝ ↦ (1 / (Complex.I * (ω : ℂ) * (q 0 : ℂ))) *
              (Complex.exp (Complex.I * (q 0 : ℂ) * (ω : ℂ) * (x : ℂ)) - 1) from funext hF_eval]
          refine (((hasDerivAt_exp_I_int_mul (q 0) ω s).sub_const 1).const_mul _).congr_deriv ?_
          have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω
          have hqC : (q 0 : ℂ) ≠ 0 := Int.cast_ne_zero.2 hq0_ne
          field_simp [Complex.I_ne_zero, hωC, hqC]
        simpa only [sub_self] using (hasDerivAt_scalarFactor_one ω s q).fun_sub hdF
      have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
        (fun s ↦ (hderiv s).deriv) t 0
      exact sub_eq_zero.1 (hconst.trans (by rw [scalarFactor_zero_time, hF_eval 0]; simp))
    | succ m'' =>
      have hm' : 1 ≤ m'' + 1 := Nat.succ_le_succ (Nat.zero_le m'')
      have hderiv (s : ℝ) :
          HasDerivAt (fun x : ℝ ↦ scalarFactor (m'' + 2) ω x q - scalarFourierSum (m'' + 2) ω q x)
            0 s := by
        have hdF := hasDerivAt_scalarFourierSum_succ_succ hω q hsum s
        rw [← ih hm' (sum_Iic_tail_eq_Icc q hsum) s] at hdF
        simpa only [sub_self] using (hasDerivAt_scalarFactor_succ hm' ω s q).fun_sub hdF
      have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
        (fun s ↦ (hderiv s).deriv) t 0
      exact sub_eq_zero.1 (hconst.trans (by
        rw [scalarFactor_zero_time, scalarFourierSum_succ_succ_zero q hsum, sub_self]))

/-- Sufficiency criterion for `T`-periodicity of `t ↦ scalarFactor m ω t q` when `ω * T = 2 * π`
and every nonempty contiguous subinterval sum of `q` is nonzero. -/
theorem periodic_scalarFactor {m : ℕ} (hm : 1 ≤ m) {ω T : ℝ} (hT : ω * T = 2 * Real.pi)
    {q : Fin m → ℤ} (hsum : ∀ v w : Fin m, v ≤ w → ∑ l ∈ Finset.Icc v w, q l ≠ 0) :
    Function.Periodic (fun t ↦ scalarFactor m ω t q) T := by
  have hω : ω ≠ 0 := left_ne_zero_of_mul (by linarith [Real.pi_pos] : ω * T ≠ 0)
  intro t; dsimp only
  rw [scalarFactor_eq_sum_fourierCoeff hm hω hsum (t + T),
    scalarFactor_eq_sum_fourierCoeff hm hω hsum t]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
  have hTC : (ω : ℂ) * (T : ℂ) = 2 * (Real.pi : ℂ) := by exact_mod_cast hT
  rw [show Complex.I * (k : ℂ) * (ω : ℂ) * ((t + T : ℝ) : ℂ) =
      Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
    calc Complex.I * (k : ℂ) * (ω : ℂ) * ((t + T : ℝ) : ℂ)
        = Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ) +
            (k : ℂ) * ((ω : ℂ) * (T : ℂ) * Complex.I) := by push_cast; ring
      _ = _ := by rw [hTC]]
  exact Complex.exp_periodic.int_mul k _

end Papers.arxiv_2503_21318
