module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nachiket Karve, Nathan Rose, David
   Campbell, "Diffusion as a Signature of Chaos", arXiv:2507.18617 (v2),
   https://arxiv.org/abs/2507.18617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18617.Defs
public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The 0-1 Test for Chaos and Mean-Squared Displacement Asymptotics

Formalization of Appendix D (`\label{app_01Test}`, `main.tex:872–907`) and Section 3
(`main.tex:290–299`) of Karve, Rose, and Campbell on `zeroOneMSD`.

## Main declarations

- `zeroOneAutocorrelation`, `zeroOneAutocorrelation_def`, `zeroOneAutocorrelation_eq_of_tendsto`:
  empirical autocorrelation $C_{\phi,\phi}(j)$ (`main.tex:886`).
- `zeroOneMSD_zero`, `zeroOneMSD_eq_sum_autocorr`, `zeroOneMSD_eq_signed_sum_autocorr`:
  exact MSD-autocorrelation expansions (`main.tex:882`).
- `zeroOneMSD_quasiPeriodic_exact`, `zeroOneMSD_quasiPeriodic_bounded`:
  quasi-periodic Fejér closed form and uniform boundedness (`main.tex:896`).
- `zeroOneMSD_exp_decay_tendsto`: exponential decay limit (`main.tex:902`).
- `zeroOneMSD_poly_decay_tendsto_of_one_lt`, `zeroOneMSD_poly_decay_tendsto_of_pos`,
  `sin_half_ne_zero_of_mem_Ioo`: polynomial decay asymptotics (`main.tex:907`).

## Source correspondence

- `main.tex`, Section 3 (`main.tex:290–299`) and Appendix D
  (`\label{app_01Test}`, `main.tex:859–910`, `main.tex:872–907`).
-/

open Filter Topology

namespace Papers.arxiv_2507_18617

public section

/-! ### Time-Series Autocorrelation and Exact MSD Expansion -/

/-- Time-series autocorrelation
$C_{\phi,\phi}(j) = \lim_{N \to \infty} \frac{1}{N} \sum_{n=1}^N \phi(n+j)\phi(n)$. -/
noncomputable def zeroOneAutocorrelation (φ : ℕ → ℝ) (j : ℕ) : ℝ :=
  limUnder atTop (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, φ (n + j) * φ n)

theorem zeroOneAutocorrelation_def (φ : ℕ → ℝ) (j : ℕ) : zeroOneAutocorrelation φ j =
    limUnder atTop (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, φ (n + j) * φ n) := by
  rfl

/-- If the empirical lag-$j$ correlation averages converge to `L`, then
`zeroOneAutocorrelation φ j = L`. -/
theorem zeroOneAutocorrelation_eq_of_tendsto {φ : ℕ → ℝ} {j : ℕ} {L : ℝ}
    (h : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, φ (n + j) * φ n)
      atTop (𝓝 L)) : zeroOneAutocorrelation φ j = L := h.limUnder_eq

/-- At lag `0`, the 0-1 test mean-squared displacement vanishes identically. -/
@[simp]
theorem zeroOneMSD_zero (φ : ℕ → ℝ) (c : ℝ) : zeroOneMSD φ c 0 = 0 := by
  rw [zeroOneMSD_def, show (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 N,
      ((zeroOneStepP φ c (j + 0) - zeroOneStepP φ c j) ^ 2 +
        (zeroOneStepQ φ c (j + 0) - zeroOneStepQ φ c j) ^ 2)) = fun _ ↦ 0 by ext; simp]
  exact tendsto_const_nhds.limUnder_eq

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, f j = ∑ j ∈ Finset.range K, f (j + 1) := by
  induction K with | zero => simp | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

private lemma sum_Icc_int_even (g : ℤ → ℝ) (hg : ∀ r : ℤ, g (-r) = g r) (M : ℕ) :
    ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g r = g 0 + 2 * ∑ r ∈ Finset.Icc 1 M, g (r : ℤ) := by
  induction M with | zero => simp | succ M ih =>
    rw [show Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) = insert (-((M + 1 : ℕ) : ℤ))
          (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ))) by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      Finset.sum_Icc_succ_top (by omega), hg]; ring

private lemma sum_range_sum_Icc_eq (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 k, a j =
      ∑ j ∈ Finset.Icc 1 (n - 1), ((n : ℝ) - (j : ℝ)) * a j := by
  induction n with | zero => simp | succ n ih =>
    rcases n with _ | m; · simp
    rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel, Nat.add_sub_cancel,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ← add_assoc, ← Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by push_cast; ring)
      (by push_cast; ring)

private lemma zeroOneStep_sq_diff_eq (φ : ℕ → ℝ) (c : ℝ) (i n : ℕ) :
    (zeroOneStepP φ c (i + n) - zeroOneStepP φ c i) ^ 2 +
        (zeroOneStepQ φ c (i + n) - zeroOneStepQ φ c i) ^ 2 =
      ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        φ (i + a) * φ (i + b) * Real.cos (c * ((a : ℝ) - (b : ℝ))) := by
  have htele (S w : ℕ → ℝ) (hs : ∀ k, S (k + 1) = S k + φ k * w k) :
      S (i + n) - S i = ∑ a ∈ Finset.range n, φ (i + a) * w (i + a) := by
    induction n with | zero => simp | succ n ih =>
      rw [← add_assoc, hs, Finset.sum_range_succ, add_sub_right_comm, ih]
  rw [htele _ _ (zeroOneStepP_succ φ c), htele _ _ (zeroOneStepQ_succ φ c), sq, sq,
    Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hcos := congrArg Real.cos (show c * ((i + a : ℕ) : ℝ) - c * ((i + b : ℕ) : ℝ) =
    c * ((a : ℝ) - (b : ℝ)) by push_cast; ring)
  rw [Real.cos_sub] at hcos; linear_combination (φ (i + a) * φ (i + b)) * hcos

private lemma double_sum_cos_eq (f : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        f a * f b * Real.cos (c * ((a : ℝ) - (b : ℝ))) =
      ∑ a ∈ Finset.range n, f a ^ 2 + 2 * ∑ j ∈ Finset.Icc 1 (n - 1),
        Real.cos (c * (j : ℝ)) * ∑ b ∈ Finset.range (n - j), f (b + j) * f b := by
  induction n with | zero => simp | succ n ih =>
    have h2 : ∑ j ∈ Finset.Icc 1 n, Real.cos (c * (j : ℝ)) * (f n * f (n - j)) =
        ∑ a ∈ Finset.range n, f n * f a * Real.cos (c * ((n : ℝ) - (a : ℝ))) := by
      rw [sum_Icc_one_eq_sum_range, ← Finset.sum_range_reflect
        (fun a ↦ f n * f a * Real.cos (c * ((n : ℝ) - (a : ℝ)))) n]
      refine Finset.sum_congr rfl fun k hk ↦ ?_; have hk' := Finset.mem_range.mp hk
      rw [show n - 1 - k = n - (k + 1) by omega, Nat.cast_sub (by omega : k + 1 ≤ n),
        show (n : ℝ) - ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) by ring]; ring
    have hsplit : ∑ j ∈ Finset.Icc 1 n,
          Real.cos (c * (j : ℝ)) * ∑ b ∈ Finset.range (n + 1 - j), f (b + j) * f b =
        (∑ j ∈ Finset.Icc 1 (n - 1),
          Real.cos (c * (j : ℝ)) * ∑ b ∈ Finset.range (n - j), f (b + j) * f b) +
        ∑ j ∈ Finset.Icc 1 n, Real.cos (c * (j : ℝ)) * (f n * f (n - j)) := by
      rw [show (∑ j ∈ Finset.Icc 1 (n - 1),
            Real.cos (c * (j : ℝ)) * ∑ b ∈ Finset.range (n - j), f (b + j) * f b) =
          ∑ j ∈ Finset.Icc 1 n, Real.cos (c * (j : ℝ)) * ∑ b ∈ Finset.range (n - j),
            f (b + j) * f b by
        cases n with | zero => simp | succ m => rw [Finset.sum_Icc_succ_top (by omega)]; simp,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; have := Finset.mem_Icc.mp hj
      rw [show n + 1 - j = n - j + 1 by omega, Finset.sum_range_succ,
        show n - j + j = n by omega, mul_comm (f n), mul_add]
    conv_lhs => rw [Finset.sum_range_succ]; simp only [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib, show ∑ a ∈ Finset.range n,
          f a * f n * Real.cos (c * ((a : ℝ) - (n : ℝ))) =
        ∑ a ∈ Finset.range n, f n * f a * Real.cos (c * ((n : ℝ) - (a : ℝ))) from
      Finset.sum_congr rfl fun a _ ↦ by
        rw [show c * ((a : ℝ) - (n : ℝ)) = -(c * ((n : ℝ) - (a : ℝ))) by ring, Real.cos_neg]
        ring,
      show f n * f n * Real.cos (c * ((n : ℝ) - (n : ℝ))) = f n ^ 2 by simp [sq], ih,
      Finset.sum_range_succ, Nat.add_sub_cancel, hsplit, h2]; ring

private lemma tendsto_sq_div_zero_of_cesaro {φ : ℕ → ℝ} {C₀ : ℝ}
    (h0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ i * φ i) atTop (𝓝 C₀))
    (k : ℕ) : Tendsto (fun N : ℕ ↦ φ (N + k) ^ 2 / (N : ℝ)) atTop (𝓝 0) := by
  have hrat1 : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using tendsto_natCast_div_add_atTop (1 : ℝ)
  have hbase : Tendsto (fun N : ℕ ↦ φ N ^ 2 / (N : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).mp <| Tendsto.congr' ?_
      (by simpa using (h0.comp (tendsto_add_atTop_nat 1)).sub (hrat1.mul h0))
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Finset.sum_Icc_succ_top (by omega)]; push_cast
    field_simp [(by positivity : (N : ℝ) ≠ 0)]; ring
  have hratk : Tendsto (fun N : ℕ ↦ ((N + k : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    simpa [Nat.cast_add, inv_div] using (tendsto_natCast_div_add_atTop (k : ℝ)).inv₀ one_ne_zero
  refine Tendsto.congr' ?_ (by simpa using hratk.mul (hbase.comp (tendsto_add_atTop_nat k)))
  filter_upwards [eventually_ge_atTop 1] with N _
  field_simp [(by positivity : (N : ℝ) ≠ 0), (by positivity : ((N + k : ℕ) : ℝ) ≠ 0)]

private lemma tendsto_shifted_autocorr {φ : ℕ → ℝ} {C₀ Cj : ℝ}
    (h0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ i * φ i) atTop (𝓝 C₀))
    {j : ℕ} (hj : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ (i + j) * φ i)
      atTop (𝓝 Cj)) (b : ℕ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ (i + b + j) * φ (i + b))
      atTop (𝓝 Cj) := by
  have hsq := tendsto_sq_div_zero_of_cesaro h0
  induction b with | zero => simpa using hj | succ b ih =>
    let u : ℕ → ℝ := fun i ↦ φ (i + b + j) * φ (i + b)
    have hterm : Tendsto (fun N : ℕ ↦ u (N + 1) / (N : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun N : ℕ ↦
          (φ (N + (1 + (b + j))) ^ 2 / (N : ℝ) + φ (N + (1 + b)) ^ 2 / (N : ℝ)) / 2) ?_
        (by simpa using ((hsq (1 + (b + j))).add (hsq (1 + b))).div_const 2)
      filter_upwards [eventually_ge_atTop 1] with N _
      have ham : |u (N + 1)| ≤ (φ (N + (1 + (b + j))) ^ 2 + φ (N + (1 + b)) ^ 2) / 2 := by
        dsimp [u]; simp only [add_assoc]
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg (φ (N + (1 + (b + j))) + φ (N + (1 + b)))],
          by nlinarith [sq_nonneg (φ (N + (1 + (b + j))) - φ (N + (1 + b)))]⟩
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
      exact (div_le_div_of_nonneg_right ham (Nat.cast_nonneg N)).trans_eq (by ring)
    have hconst := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (u 1)
    refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N _ ↦ ?_⟩)
      (by simpa [div_eq_mul_inv] using (ih.add hterm).sub hconst)
    have hsh : ∑ i ∈ Finset.Icc 1 N, u (i + 1) - ∑ i ∈ Finset.Icc 1 N, u i = u (N + 1) - u 1 := by
      rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun i ↦ u (i + 1)) N]
    simp_rw [show ∀ i, φ (i + (b + 1) + j) * φ (i + (b + 1)) = u (i + 1) from
      fun i ↦ by dsimp [u]; congr 2 <;> omega]
    field_simp [(by positivity : (N : ℝ) ≠ 0)]; linarith [hsh]

/-- **Exact MSD-autocorrelation expansion**: if the empirical autocorrelations up to lag
`max n 1 - 1` converge, then
$M(n) = n C_{\phi,\phi}(0) + 2 \sum_{j=1}^{n-1} (n - j) C_{\phi,\phi}(j) \cos(c j)$. -/
theorem zeroOneMSD_eq_sum_autocorr {φ C : ℕ → ℝ} (c : ℝ) (n : ℕ)
    (hC : ∀ j < max n 1,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ (i + j) * φ i)
        atTop (𝓝 (C j))) :
    zeroOneMSD φ c n = (n : ℝ) * zeroOneAutocorrelation φ 0 +
      2 * ∑ j ∈ Finset.Icc 1 (n - 1),
        ((n : ℝ) - (j : ℝ)) * zeroOneAutocorrelation φ j * Real.cos (c * (j : ℝ)) := by
  have hshift (j) (hj : j < max n 1) (b) :=
    tendsto_shifted_autocorr (by simpa using hC 0 (by positivity)) (hC j hj) b
  have hexpand (N : ℕ) : (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
        ((zeroOneStepP φ c (i + n) - zeroOneStepP φ c i) ^ 2 +
          (zeroOneStepQ φ c (i + n) - zeroOneStepQ φ c i) ^ 2) =
      (∑ a ∈ Finset.range n, (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ (i + a) * φ (i + a)) +
        2 * ∑ j ∈ Finset.Icc 1 (n - 1), Real.cos (c * (j : ℝ)) * ∑ b ∈ Finset.range (n - j),
          (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ (i + b + j) * φ (i + b) := by
    simp_rw [zeroOneStep_sq_diff_eq, double_sum_cos_eq _ c n, sq, Finset.sum_add_distrib, mul_add,
      add_assoc]
    congr 1; · rw [Finset.sum_comm, Finset.mul_sum]
    rw [← Finset.mul_sum, mul_left_comm]; congr 1; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.mul_sum, mul_left_comm]; congr 1; rw [Finset.sum_comm, Finset.mul_sum]
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
      ((zeroOneStepP φ c (i + n) - zeroOneStepP φ c i) ^ 2 +
        (zeroOneStepQ φ c (i + n) - zeroOneStepQ φ c i) ^ 2)) atTop
      (𝓝 ((n : ℝ) * C 0 + 2 * ∑ j ∈ Finset.Icc 1 (n - 1),
        ((n : ℝ) - (j : ℝ)) * C j * Real.cos (c * (j : ℝ)))) := by
    refine Tendsto.congr (fun N ↦ (hexpand N).symm) (.add ?_ ?_)
    · rw [show (n : ℝ) * C 0 = ∑ _a ∈ Finset.range n, C 0 by simp]
      exact tendsto_finsetSum _ fun a _ ↦ by simpa using hshift 0 (by positivity) a
    · exact Tendsto.const_mul 2 <| tendsto_finsetSum _ fun j hj ↦ by
        have hj' := Finset.mem_Icc.mp hj
        simpa [Nat.cast_sub (by omega : j ≤ n), mul_assoc, mul_comm, mul_left_comm] using
          (tendsto_finsetSum (Finset.range (n - j)) fun b _ ↦
            hshift j (by omega) b).const_mul (Real.cos (c * (j : ℝ)))
  rw [zeroOneMSD_def, hlim.limUnder_eq,
    zeroOneAutocorrelation_eq_of_tendsto (hC 0 (by positivity))]
  congr 2; exact Finset.sum_congr rfl fun j hj ↦ by
    rw [zeroOneAutocorrelation_eq_of_tendsto (hC j (by have := Finset.mem_Icc.mp hj; omega))]

/-- Signed-lag form of the exact MSD-autocorrelation expansion:
$M(n) = \sum_{j = -(n-1)}^{n-1} (n - |j|) C_{\phi,\phi}(|j|) \cos(c j)$ for $n \ge 1$. -/
theorem zeroOneMSD_eq_signed_sum_autocorr {φ C : ℕ → ℝ} (c : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hC : ∀ j < n,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ (i + j) * φ i)
        atTop (𝓝 (C j))) :
    zeroOneMSD φ c n = ∑ j ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ),
      ((n : ℝ) - |(j : ℝ)|) * zeroOneAutocorrelation φ j.natAbs * Real.cos (c * (j : ℝ)) := by
  rw [zeroOneMSD_eq_sum_autocorr c n fun j hj ↦ hC j (by omega), sum_Icc_int_even _
    (fun j ↦ by simp [abs_neg, Int.natAbs_neg, mul_neg, Real.cos_neg]) (n - 1)]
  simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]

/-! ### Quasi-Periodic Autocorrelations (`main.tex:896`) -/

private lemma sum_Icc_cos_mul_sin_half (c : ℝ) (K : ℕ) :
    (1 + 2 * ∑ k ∈ Finset.Icc 1 K, Real.cos (c * (k : ℝ))) * Real.sin (c / 2) =
      Real.sin (((K : ℝ) + 1 / 2) * c) := by
  induction K with | zero => simp; ring_nf | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add 2, ← add_assoc, add_mul, ih,
      show (((K + 1 : ℕ) : ℝ) + 1 / 2) * c = c * ((K + 1 : ℕ) : ℝ) + c / 2 by ring,
      show ((K : ℝ) + 1 / 2) * c = c * ((K + 1 : ℕ) : ℝ) - c / 2 by push_cast; ring,
      Real.sin_add, Real.sin_sub]; ring

private lemma sum_Icc_fejer_cos (θ : ℝ) (hθ : 1 - Real.cos θ ≠ 0) (n : ℕ) :
    ∑ j ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ),
        ((n : ℝ) - |(j : ℝ)|) * Real.cos (θ * (j : ℝ)) =
      (1 - Real.cos ((n : ℝ) * θ)) / (1 - Real.cos θ) := by
  have h1c : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = θ / 2 + θ / 2 by ring, Real.cos_add]
    linear_combination -(Real.sin_sq_add_cos_sq (θ / 2))
  have hsum : ∑ j ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ),
        ((n : ℝ) - |(j : ℝ)|) * Real.cos (θ * (j : ℝ)) =
      ∑ k ∈ Finset.range n, (1 + 2 * ∑ j ∈ Finset.Icc 1 k, Real.cos (θ * (j : ℝ))) := by
    rw [sum_Icc_int_even _ (fun r ↦ by simp [abs_neg, mul_neg, Real.cos_neg]) (n - 1),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, sum_range_sum_Icc_eq]
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  have hterm (k : ℕ) : (1 + 2 * ∑ j ∈ Finset.Icc 1 k, Real.cos (θ * (j : ℝ))) *
        (1 - Real.cos θ) = Real.cos ((k : ℝ) * θ) - Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
    rw [h1c, mul_left_comm _ 2, sq, ← mul_assoc (1 + _), sum_Icc_cos_mul_sin_half,
      show (k : ℝ) * θ = ((k : ℝ) + 1 / 2) * θ - θ / 2 by ring,
      show ((k + 1 : ℕ) : ℝ) * θ = ((k : ℝ) + 1 / 2) * θ + θ / 2 by push_cast; ring,
      Real.cos_sub, Real.cos_add]; ring
  rw [hsum, eq_div_iff hθ, Finset.sum_mul]
  simp_rw [hterm, Finset.sum_range_sub' (fun k ↦ Real.cos ((k : ℝ) * θ)) n, Nat.cast_zero,
    zero_mul, Real.cos_zero]

/-- **Quasi-periodic 0-1 test MSD**: when the time-series autocorrelation is a finite cosine sum
$C_{\phi,\phi}(j) = \sum_{\omega \in \Omega} A_\omega \cos(\omega j)$ with non-resonant driving
frequency $\cos c \ne \cos \omega$, $M(n)$ has the exact Fejér closed form. -/
theorem zeroOneMSD_quasiPeriodic_exact {φ : ℕ → ℝ} {Ω : Finset ℝ} (A : ℝ → ℝ) {c : ℝ}
    (hΩ : ∀ ω ∈ Ω, Real.cos c ≠ Real.cos ω) {n : ℕ} (hn : 1 ≤ n)
    (hC : ∀ j < n,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ (i + j) * φ i)
        atTop (𝓝 (∑ ω ∈ Ω, A ω * Real.cos (ω * (j : ℝ))))) :
    zeroOneMSD φ c n =
      ∑ ω ∈ Ω, A ω *
        (((1 - Real.cos c * Real.cos ω) * (1 - Real.cos (c * n) * Real.cos (ω * n)) -
            Real.sin c * Real.sin ω * Real.sin (c * n) * Real.sin (ω * n)) /
          (Real.cos c - Real.cos ω) ^ 2) := by
  rw [zeroOneMSD_eq_signed_sum_autocorr c hn hC]
  trans ∑ ω ∈ Ω, A ω * ∑ j ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ),
      ((n : ℝ) - |(j : ℝ)|) * Real.cos (ω * (j : ℝ)) * Real.cos (c * (j : ℝ))
  · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.mp hj
    rw [zeroOneAutocorrelation_eq_of_tendsto (hC j.natAbs (by omega)), Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [show Real.cos (ω * (j.natAbs : ℝ)) = Real.cos (ω * (j : ℝ)) by
      rw [Nat.cast_natAbs, Int.cast_abs]
      rcases abs_cases (j : ℝ) with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]]; ring
  refine Finset.sum_congr rfl fun ω hω ↦ ?_; congr 1
  have hprod : (1 - Real.cos (ω + c)) * (1 - Real.cos (ω - c)) =
      (Real.cos c - Real.cos ω) ^ 2 := by
    rw [Real.cos_add, Real.cos_sub]
    linear_combination -(1 - Real.cos c ^ 2) * Real.sin_sq_add_cos_sq ω -
      Real.sin ω ^ 2 * Real.sin_sq_add_cos_sq c
  have hne2 : (1 - Real.cos (ω + c)) * (1 - Real.cos (ω - c)) ≠ 0 :=
    hprod.symm ▸ pow_ne_zero 2 (sub_ne_zero.mpr (hΩ ω hω))
  have hsplit : ∑ j ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ),
        ((n : ℝ) - |(j : ℝ)|) * Real.cos (ω * (j : ℝ)) * Real.cos (c * (j : ℝ)) =
      ((∑ j ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ),
          ((n : ℝ) - |(j : ℝ)|) * Real.cos ((ω + c) * (j : ℝ))) +
        ∑ j ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ),
          ((n : ℝ) - |(j : ℝ)|) * Real.cos ((ω - c) * (j : ℝ))) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_mul ω c, sub_mul ω c, Real.cos_add, Real.cos_sub]; ring
  rw [hsplit, sum_Icc_fejer_cos (ω + c) (left_ne_zero_of_mul hne2) n,
    sum_Icc_fejer_cos (ω - c) (right_ne_zero_of_mul hne2) n, ← hprod,
    show (n : ℝ) * (ω + c) = c * (n : ℝ) + ω * (n : ℝ) by ring,
    show (n : ℝ) * (ω - c) = ω * (n : ℝ) - c * (n : ℝ) by ring,
    Real.cos_add (c * n), Real.cos_sub (ω * n)]
  field_simp [left_ne_zero_of_mul hne2, right_ne_zero_of_mul hne2]
  rw [Real.cos_add, Real.cos_sub]; ring

/-- **Uniform boundedness of the quasi-periodic 0-1 test MSD**: under a non-resonant finite
quasi-periodic autocorrelation, $|M(n)|$ remains bounded for all $n \ge 1$. -/
theorem zeroOneMSD_quasiPeriodic_bounded {φ : ℕ → ℝ} {Ω : Finset ℝ} (A : ℝ → ℝ) {c : ℝ}
    (hΩ : ∀ ω ∈ Ω, Real.cos c ≠ Real.cos ω)
    (hC : ∀ j : ℕ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ (i + j) * φ i)
        atTop (𝓝 (∑ ω ∈ Ω, A ω * Real.cos (ω * (j : ℝ))))) :
    ∃ B ≥ 0, ∀ n : ℕ, 1 ≤ n → |zeroOneMSD φ c n| ≤ B := by
  refine ⟨∑ ω ∈ Ω, |A ω| * (5 / (Real.cos c - Real.cos ω) ^ 2),
    Finset.sum_nonneg fun _ _ ↦ by positivity, fun n hn ↦ ?_⟩
  rw [zeroOneMSD_quasiPeriodic_exact A hΩ hn fun j _ ↦ hC j]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ ↦ ?_)
  rw [abs_mul, abs_div, abs_sq]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) (abs_nonneg _)
  have h1 (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg y]
  have hc2 (x y : ℝ) : |1 - Real.cos x * Real.cos y| ≤ 2 := (abs_sub 1 _).trans
    (by rw [abs_one]; linarith [h1 _ _ (Real.abs_cos_le_one x) (Real.abs_cos_le_one y)])
  have hp := mul_le_mul (hc2 c ω) (hc2 (c * n) (ω * n)) (abs_nonneg _) (by positivity)
  have hs := h1 _ _ (h1 _ _ (h1 _ _ (Real.abs_sin_le_one c) (Real.abs_sin_le_one ω))
    (Real.abs_sin_le_one (c * n))) (Real.abs_sin_le_one (ω * n))
  rw [← abs_mul] at hp; exact (abs_sub _ _).trans (by linarith)

/-! ### Exponential and Polynomial Autocorrelation Decay (`main.tex:902, 907`) -/

private lemma zeroOneMSD_div_eq {φ C : ℕ → ℝ} (c : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hC : ∀ j : ℕ, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ (i + j) * φ i)
      atTop (𝓝 (C j))) :
    zeroOneMSD φ c n / (n : ℝ) = C 0 + ∑ j ∈ Finset.Icc 1 (n - 1),
      (1 - (j : ℝ) / (n : ℝ)) * (2 * C j * Real.cos (c * (j : ℝ))) := by
  rw [zeroOneMSD_eq_sum_autocorr c n fun j _ ↦ hC j, zeroOneAutocorrelation_eq_of_tendsto (hC 0),
    add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)), mul_div_assoc,
    Finset.sum_div, Finset.mul_sum]
  exact congrArg (C 0 + ·) (Finset.sum_congr rfl fun j _ ↦ by
    rw [zeroOneAutocorrelation_eq_of_tendsto (hC j)]; field_simp)

private lemma tendsto_sum_Icc_weight_of_tendsto {f : ℕ → ℝ} {L : ℝ}
    (hL : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.Icc 1 K, f k) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 (n - 1), (1 - (j : ℝ) / (n : ℝ)) * f j)
      atTop (𝓝 L) := by
  refine hL.cesaro.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  rw [sum_range_sum_Icc_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]

/-- **Exponential autocorrelation decay in the 0-1 test**: if
$C_{\phi,\phi}(j) = A e^{-\lambda j}$ with $\lambda > 0$, then
$\lim_{n \to \infty} \frac{M(n)}{n} = A \frac{\sinh \lambda}{\cosh \lambda - \cos c}$. -/
theorem zeroOneMSD_exp_decay_tendsto {φ : ℕ → ℝ} {A lam : ℝ} (hlam : 0 < lam) (c : ℝ)
    (hC : ∀ j : ℕ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ (i + j) * φ i)
        atTop (𝓝 (A * Real.exp (-lam * (j : ℝ))))) :
    Tendsto (fun n : ℕ ↦ zeroOneMSD φ c n / (n : ℝ)) atTop
      (𝓝 (A * Real.sinh lam / (Real.cosh lam - Real.cos c))) := by
  let f : ℕ → ℝ := fun j ↦ Real.exp (-lam * (j : ℝ)) * Real.cos (c * (j : ℝ))
  let u : ℝ := Real.exp (-lam)
  let z : ℂ := (u : ℂ) * Complex.exp ((c : ℂ) * Complex.I)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_lt1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz_norm : ‖z‖ < 1 := by
    rwa [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hu_pos.le]
  have hz_pow (j : ℕ) : (z ^ j).re = f j := by
    dsimp [z, f]; rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul,
      show (j : ℂ) * ((c : ℂ) * Complex.I) = ((c * (j : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, ← Real.exp_nat_mul]; ring_nf
  have hgeom : HasSum (fun j : ℕ ↦ f j) ((1 - z)⁻¹).re := by
    simpa [Complex.reCLM_apply, hz_pow] using
      Complex.reCLM.hasSum (hasSum_geometric_of_norm_lt_one hz_norm)
  have hshift_sum : ∑' j : ℕ, f (j + 1) = ((1 - z)⁻¹).re - 1 := by
    rw [eq_sub_iff_add_eq, add_comm, ← show f 0 = 1 by simp [f],
      ← hgeom.summable.tsum_eq_zero_add, hgeom.tsum_eq]
  have hlim_sum := hshift_sum ▸ tendsto_sum_Icc_weight_of_tendsto
    (((hgeom.summable.comp_injective Nat.succ_injective).hasSum.tendsto_sum_nat).congr fun K ↦
      (sum_Icc_one_eq_sum_range f K).symm)
  have hre_val : 1 + 2 * (((1 - z)⁻¹).re - 1) = Real.sinh lam / (Real.cosh lam - Real.cos c) := by
    have hnsq : Complex.normSq (1 - z) = 1 - 2 * u * Real.cos c + u ^ 2 := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im, zero_sub]
      linear_combination u ^ 2 * Real.sin_sq_add_cos_sq c
    have h1_pos : 1 - 2 * u * Real.cos c + u ^ 2 ≠ 0 := by
      nlinarith [Real.cos_le_one c, sq_pos_of_pos (sub_pos.mpr hu_lt1)]
    have hexp : Real.exp lam = u⁻¹ := by dsimp [u]; rw [Real.exp_neg, inv_inv]
    have hden : Real.cosh lam - Real.cos c = (1 - 2 * u * Real.cos c + u ^ 2) / (2 * u) := by
      rw [Real.cosh_eq, show Real.exp (-lam) = u from rfl, hexp]; field_simp; ring
    rw [Real.sinh_eq, hden, show Real.exp (-lam) = u from rfl, hexp, Complex.inv_re,
      Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hnsq]
    field_simp [h1_pos, div_ne_zero h1_pos (by positivity : (2 : ℝ) * u ≠ 0)]; ring
  rw [mul_div_assoc, ← hre_val]
  refine (((tendsto_const_nhds (x := (1 : ℝ))).add (hlim_sum.const_mul 2)).const_mul A).congr'
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only; rw [zeroOneMSD_div_eq c hn hC, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one,
    mul_add, mul_one]; congr 1; rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp [f]; ring

private lemma zeroOneMSD_div_poly_eq {φ : ℕ → ℝ} {A α C₀ : ℝ} (c : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hC0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ i * φ i) atTop (𝓝 C₀))
    (hCj : ∀ j : ℕ, 1 ≤ j →
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ (i + j) * φ i)
        atTop (𝓝 (A / (j : ℝ) ^ α))) :
    zeroOneMSD φ c n / (n : ℝ) = C₀ + A * ∑ j ∈ Finset.Icc 1 (n - 1),
      (1 - (j : ℝ) / (n : ℝ)) * (2 * Real.cos (c * (j : ℝ)) / (j : ℝ) ^ α) := by
  rw [zeroOneMSD_div_eq (φ := φ) c hn (C := fun j ↦ if j = 0 then C₀ else A / (j : ℝ) ^ α)
    fun j ↦ if h : j = 0 then by simpa [h] using hC0 else
      by simpa [h] using hCj j (Nat.pos_of_ne_zero h)]
  simp only [↓reduceIte]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hjm ↦ ?_
  have := Finset.mem_Icc.mp hjm; rw [ite_eq_right_iff.mpr fun h ↦ by omega]; ring

/-- **Polynomial decay in the 0-1 test ($\alpha > 1$)**: if
$C_{\phi,\phi}(0) = C_0$ and $C_{\phi,\phi}(j) = A / j^\alpha$ for $j \ge 1$ with $\alpha > 1$,
then $M(n)/n \to C_0 + A \, \mathrm{Re}(\mathrm{Li}_\alpha(e^{ic}) +
\mathrm{Li}_\alpha(e^{-ic}))$. -/
theorem zeroOneMSD_poly_decay_tendsto_of_one_lt {φ : ℕ → ℝ} {A α C₀ : ℝ} (hα : 1 < α) (c : ℝ)
    (hC0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ i * φ i) atTop (𝓝 C₀))
    (hCj : ∀ j : ℕ, 1 ≤ j →
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ (i + j) * φ i)
        atTop (𝓝 (A / (j : ℝ) ^ α))) :
    Tendsto (fun n : ℕ ↦ zeroOneMSD φ c n / (n : ℝ)) atTop
      (𝓝 (C₀ + A *
        (Complex.polylog (α : ℂ) (Complex.exp (Complex.I * (c : ℂ))) +
          Complex.polylog (α : ℂ) (Complex.exp (-Complex.I * (c : ℂ)))).re)) := by
  let f : ℕ → ℝ := fun j ↦ 2 * Real.cos (c * (j : ℝ)) / (j : ℝ) ^ α
  have hsum_inv : Summable fun j : ℕ ↦ ((j + 1 : ℝ) ^ α)⁻¹ := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.mpr hα)
  have hf_sum : Summable fun j : ℕ ↦ f (j + 1) := (hsum_inv.mul_left 2).of_norm_bounded fun j ↦ by
    dsimp [f]; rw [Nat.cast_add, Nat.cast_one, abs_div, abs_mul, abs_two,
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)) (by norm_num)
  have hlim_sum := tendsto_sum_Icc_weight_of_tendsto
    (hf_sum.hasSum.tendsto_sum_nat.congr fun K ↦ (sum_Icc_one_eq_sum_range f K).symm)
  let w : ℝ → ℂ := fun r ↦ Complex.exp ((r : ℂ) * Complex.I)
  have hsumm (r : ℝ) : Summable fun j : ℕ ↦ w r ^ (j + 1) / ((j + 1 : ℂ) ^ (α : ℂ)) :=
    hsum_inv.of_norm_bounded fun j ↦ by
      rw [norm_div, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow,
        show ((j + 1 : ℂ)) = ((j + 1 : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.ofReal_re, one_div]
  have hw_re (r : ℝ) (j : ℕ) : (w r ^ (j + 1)).re = Real.cos (r * ((j + 1 : ℕ) : ℝ)) := by
    dsimp [w]; rw [← Complex.exp_nat_mul, show ((j + 1 : ℕ) : ℂ) * ((r : ℂ) * Complex.I) =
      ((r * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [show (Complex.polylog (α : ℂ) (Complex.exp (Complex.I * (c : ℂ))) +
      Complex.polylog (α : ℂ) (Complex.exp (-Complex.I * (c : ℂ)))).re =
      ∑' j : ℕ, f (j + 1) by
    rw [show Complex.exp (Complex.I * (c : ℂ)) = w c by dsimp [w]; rw [mul_comm],
      show Complex.exp (-Complex.I * (c : ℂ)) = w (-c) by dsimp [w]; congr 1; push_cast; ring,
      Complex.polylog_def, Complex.polylog_def, ← (hsumm c).tsum_add (hsumm (-c)),
      Complex.re_tsum ((hsumm c).add (hsumm (-c)))]
    refine tsum_congr fun j ↦ ?_
    rw [show ((j + 1 : ℂ) ^ (α : ℂ)) = (((j + 1 : ℝ) ^ α : ℝ) : ℂ) by
        rw [show ((j + 1 : ℂ)) = ((j + 1 : ℝ) : ℂ) by norm_cast,
          ← Complex.ofReal_cpow (by positivity)],
      Complex.add_re, Complex.div_ofReal_re, Complex.div_ofReal_re, hw_re c j, hw_re (-c) j,
      neg_mul, Real.cos_neg]; dsimp [f]; push_cast; ring]
  exact ((tendsto_const_nhds (x := C₀)).add (hlim_sum.const_mul A)).congr'
    (eventually_atTop.mpr ⟨1, fun _ hn ↦ (zeroOneMSD_div_poly_eq c hn hC0 hCj).symm⟩)

private lemma sum_Icc_cos_bound {c : ℝ} (hc : Real.sin (c / 2) ≠ 0) (K : ℕ) :
    |∑ k ∈ Finset.Icc 1 K, Real.cos (c * (k : ℝ))| ≤ |Real.sin (c / 2)|⁻¹ := by
  have h2 : |2 * (∑ k ∈ Finset.Icc 1 K, Real.cos (c * (k : ℝ))) * Real.sin (c / 2)| ≤ 2 := by
    rw [show 2 * (∑ k ∈ Finset.Icc 1 K, Real.cos (c * (k : ℝ))) * Real.sin (c / 2) =
        Real.sin (((K : ℝ) + 1 / 2) * c) - Real.sin (c / 2) by
      linarith [sum_Icc_cos_mul_sin_half c K]]
    exact (abs_sub _ _).trans (by
      linarith [Real.abs_sin_le_one (((K : ℝ) + 1 / 2) * c), Real.abs_sin_le_one (c / 2)])
  rw [abs_mul, abs_mul, abs_two] at h2
  rw [inv_eq_one_div, le_div_iff₀ (abs_pos.mpr hc)]; linarith

private lemma exists_tendsto_sum_cos_div_rpow {α c : ℝ} (hα : 0 < α)
    (hc : Real.sin (c / 2) ≠ 0) :
    ∃ L : ℝ, Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.Icc 1 K, Real.cos (c * (k : ℝ)) / (k : ℝ) ^ α)
      atTop (𝓝 L) := by
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else Real.cos (c * (k : ℝ))
  let b : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-α)
  let A : ℕ → ℝ := fun K ↦ ∑ i ∈ Finset.range K, a i
  let S : ℕ → ℝ := fun K ↦ ∑ k ∈ Finset.range (K + 1), b k * a k
  let B : ℝ := |Real.sin (c / 2)|⁻¹
  have hb_nonneg (k : ℕ) : 0 ≤ b k := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA_bd (K : ℕ) : |A (K + 1)| ≤ B := by
    simpa [A, a, Finset.sum_range_succ', sum_Icc_one_eq_sum_range] using sum_Icc_cos_bound hc K
  have hdiff {m n : ℕ} (hmn : m ≤ n) : |S n - S m| ≤ 2 * B * b (m + 1) := by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simpa using mul_nonneg (by positivity) (hb_nonneg (m + 1))
    · have hparts : S n - S m = b n * A (n + 1) - b (m + 1) * A (m + 1) -
          ∑ k ∈ Finset.Ico (m + 1) n, (b (k + 1) - b k) * A (k + 1) := by
        dsimp [S, A]; rw [← Finset.sum_Ico_eq_sub _ (by omega : m + 1 ≤ n + 1)]
        simpa [smul_eq_mul] using Finset.sum_Ico_by_parts b a (by omega : m + 1 < n + 1)
      have hsum_le : |∑ k ∈ Finset.Ico (m + 1) n, (b (k + 1) - b k) * A (k + 1)| ≤
          B * (b (m + 1) - b n) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum (g := fun k ↦ B * (b k - b (k + 1))) fun k hk ↦ ?_).trans_eq ?_
        · have hnp : b (k + 1) - b k ≤ 0 := sub_nonpos.mpr <| Real.rpow_le_rpow_of_nonpos
            (by exact_mod_cast Nat.le_trans (Nat.le_add_left 1 m) (Finset.mem_Ico.mp hk).1)
            (by exact_mod_cast Nat.le_succ k) (by linarith)
          rw [abs_mul, abs_of_nonpos hnp, neg_sub, mul_comm]
          exact mul_le_mul_of_nonneg_right (hA_bd k) (by linarith)
        · rw [← Finset.mul_sum, show ∑ k ∈ Finset.Ico (m + 1) n, (b k - b (k + 1)) =
              b (m + 1) - b n by
            simpa [Pi.neg_apply, sub_neg_eq_add, add_comm, sub_eq_add_neg] using
              Finset.sum_Ico_sub (fun k ↦ -b k) (by omega : m + 1 ≤ n)]
      have hle (p q : ℕ) : |b q * A (p + 1)| ≤ B * b q := by
        rw [abs_mul, abs_of_nonneg (hb_nonneg q), mul_comm]
        exact mul_le_mul_of_nonneg_right (hA_bd p) (hb_nonneg q)
      rw [hparts]; linarith [(abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add (hle n n) (hle m (m + 1)))) hsum_le)]
  have hS_cauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff']; intro ε hε
    have hlim_b : Tendsto (fun m : ℕ ↦ 2 * B * b (m + 1)) atTop (𝓝 0) := by
      simpa [b] using ((tendsto_rpow_neg_atTop hα).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (2 * B)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 hlim_b).2 ε hε)
    exact ⟨N, fun n hn ↦ (Real.dist_eq _ _ ▸ hdiff hn).trans_lt (hN N le_rfl)⟩
  refine ⟨_, hS_cauchy.tendsto_limUnder.congr fun K ↦ ?_⟩
  simp only [S, Finset.sum_range_succ', a, b, ↓reduceIte, mul_zero, add_zero,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, sum_Icc_one_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [div_eq_mul_inv, mul_comm, Real.rpow_neg (Nat.cast_nonneg _)]

/-- Positivity of $\sin(c/2)$ for $c \in (0, 2\pi)$, ensuring the non-resonance hypothesis
`Real.sin (c / 2) ≠ 0` holds for the driving parameter. -/
theorem sin_half_ne_zero_of_mem_Ioo {c : ℝ} (hc : c ∈ Set.Ioo 0 (2 * Real.pi)) :
    Real.sin (c / 2) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (by linarith [hc.1]) (by linarith [hc.2])).ne'

/-- **Polynomial decay in the 0-1 test ($\alpha > 0$)**: when $C_{\phi,\phi}(0) = C_0$,
$C_{\phi,\phi}(j) = A / j^\alpha$ ($j \ge 1$) with $\alpha > 0$, and $\sin(c/2) \ne 0$, the
series $\sum_{k=1}^K \cos(ck)/k^\alpha$ converges conditionally (covering $0 < \alpha \le 1$ as
well as $\alpha > 1$) to a limit $L$ and $M(n)/n \to C_0 + 2 A L$. -/
theorem zeroOneMSD_poly_decay_tendsto_of_pos {φ : ℕ → ℝ} {A α C₀ c : ℝ}
    (hα0 : 0 < α) (hc : Real.sin (c / 2) ≠ 0)
    (hC0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ i * φ i) atTop (𝓝 C₀))
    (hCj : ∀ j : ℕ, 1 ≤ j →
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, φ (i + j) * φ i)
        atTop (𝓝 (A / (j : ℝ) ^ α))) :
    ∃ L : ℝ,
      Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.Icc 1 K, Real.cos (c * (k : ℝ)) / (k : ℝ) ^ α)
        atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ ↦ zeroOneMSD φ c n / (n : ℝ)) atTop (𝓝 (C₀ + 2 * A * L)) := by
  obtain ⟨L, hL⟩ := exists_tendsto_sum_cos_div_rpow hα0 hc
  refine ⟨L, hL, ((tendsto_const_nhds (x := C₀)).add
    ((tendsto_sum_Icc_weight_of_tendsto hL).const_mul (2 * A))).congr'
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)⟩
  dsimp only; rw [zeroOneMSD_div_poly_eq c hn hC0 hCj]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

end

end Papers.arxiv_2507_18617
