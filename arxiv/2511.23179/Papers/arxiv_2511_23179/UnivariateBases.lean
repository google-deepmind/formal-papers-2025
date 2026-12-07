module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Kulbatov, Jan Lang, Cornelia
   Schneider, Jan Vybíral, "Bases of Lebesgue spaces formed by neural networks",
   arXiv:2511.23179v1, https://arxiv.org/abs/2511.23179v1, DOI:
   https://doi.org/10.1007/s00041-026-10308-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23179.Defs
public import Papers.arxiv_2511_23179.SchauderDefs
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.HarmonicAnalysis.CarlesonHuntCorollaries
import TauCeti.Analysis.Fourier.SineSeries
import Mathlib.Data.PNat.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Univariate Schauder and Riesz Bases Formed by Hat Dilates

Formalization of the univariate Lebesgue and Hilbert space basis results for Kulbatov, Lang,
Schneider, and Vybíral, *"Bases of Lebesgue spaces formed by neural networks"*, establishing:

- Explicit Fourier sine coefficients $\tau_k$ of the hat function $S$, odd-square zeta series
  identities, and uniform/pointwise Fourier expansions of $S$, $\mathcal{S}$, and $\mathcal{C}$.
- The $L^q(0, 1)$ Schauder basis formed by the normalized sine system $(e_j)_{j \in \mathbb{N}}$
  for $1 < q < \infty$ via odd reflection to $\mathbb{R} / 2\mathbb{Z}$.
- The odd-reflected integer dilation isometries on $L^q(0, 1)$ and boundedness, mode transfer,
  and Neumann-series invertibility of the synthesis operator $T$.
- The $L^q(0, 1)$ Schauder basis $(S_j)_{j \in \mathbb{N}}$ for $1 < q < \infty$ and the
  improved Riesz basis $(\sqrt{3}\, S_j)_{j \in \mathbb{N}}$ of $L^2(0, 1)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2511_23179

/-! ### 1. Fourier Sine Coefficients of $S$, Zeta Identities, and Pointwise Expansions -/

section FourierCoefficientsAndSeries

private lemma sin_add_nat_mul_pi (x : ℝ) (m : ℕ) :
    Real.sin (x + (m : ℝ) * Real.pi) = (-1 : ℝ) ^ m * Real.sin x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Real.sin_add_pi, ih, pow_succ]
    ring

private lemma cos_add_nat_mul_pi (x : ℝ) (m : ℕ) :
    Real.cos (x + (m : ℝ) * Real.pi) = (-1 : ℝ) ^ m * Real.cos x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Real.cos_add_pi, ih, pow_succ]
    ring

private lemma integral_mul_sin_half (c : ℝ) (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..(1 / 2), t * Real.sin (c * t) =
      Real.sin (c / 2) / c ^ 2 - Real.cos (c / 2) / (2 * c) := by
  let F : ℝ → ℝ := fun t ↦ Real.sin (c * t) / c ^ 2 - t * Real.cos (c * t) / c
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt F (t * Real.sin (c * t)) t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.sin (c * x) / c ^ 2)
        (c * Real.cos (c * t) / c ^ 2) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul c).sin.div_const (c ^ 2)
    have hd2 := (((hasDerivAt_id' t).mul (((hasDerivAt_id' t).const_mul c).cos)).div_const c)
    exact (hd1.sub hd2).congr_deriv (by field_simp [hc]; ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ t * Real.sin (c * t)) volume 0 (1 / 2) :=
    (continuous_id.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
      |>.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_zero, Real.sin_zero, zero_mul, zero_div, sub_zero,
    show c * (1 / 2 : ℝ) = c / 2 by ring]
  field_simp [hc]

/-- Explicit value of the odd-indexed Fourier sine coefficients $\tau_{2m+1}$ for
$m \in \mathbb{N}$. -/
theorem tau_two_mul_add_one (m : ℕ) :
    tau ⟨2 * m + 1, by omega⟩ =
      (-1 : ℝ) ^ m * (4 * Real.sqrt 2 / Real.pi ^ 2) / (2 * m + 1 : ℝ) ^ 2 := by
  set k : ℕ+ := ⟨2 * m + 1, by omega⟩
  have hk_nat : (k : ℕ) = 2 * m + 1 := rfl
  have hk_coe : (k : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hk_nat
  have hcont : Continuous (fun t : ℝ ↦ hatFun t * sineMode k t) :=
    continuous_hatFun.mul (continuous_sineMode k)
  rw [tau_apply, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (1 / 2))
    (hcont.intervalIntegrable (μ := volume) (1 / 2 : ℝ) 1)]
  have hsym (t : ℝ) : sineMode k (1 - t) = sineMode k t := by
    rw [sineMode_apply, sineMode_apply, hk_coe]; congr 1
    rw [show (2 * (m : ℝ) + 1) * Real.pi * (1 - t) =
        Real.pi - (2 * (m : ℝ) + 1) * Real.pi * t + ((m : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]
  have hright : ∫ t in (1 / 2 : ℝ)..1, hatFun t * sineMode k t =
      ∫ t in (0 : ℝ)..(1 / 2), hatFun t * sineMode k t := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ hatFun t * sineMode k t) (a := (1 / 2 : ℝ)) (b := 1) 1
    norm_num at hcomp
    exact (intervalIntegral.integral_congr fun t _ ↦ by
      rw [hatFun_one_sub, hsym]).symm.trans hcomp
  have hleft : ∫ t in (0 : ℝ)..(1 / 2), hatFun t * sineMode k t =
      2 * Real.sqrt 2 * ∫ t in (0 : ℝ)..(1 / 2), t * Real.sin (((k : ℝ) * Real.pi) * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num)] at ht
    rw [hatFun_eq_piecewise_zero_one ⟨ht.1, by linarith [ht.2]⟩,
      ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim, sineMode_apply]; ring
  have hc_pos : 0 < (k : ℝ) * Real.pi := by rw [hk_coe]; positivity
  rw [hright, ← two_mul, hleft, integral_mul_sin_half ((k : ℝ) * Real.pi) hc_pos.ne',
    show ((k : ℝ) * Real.pi) / 2 = Real.pi / 2 + (m : ℝ) * Real.pi by rw [hk_coe]; ring,
    sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one, cos_add_nat_mul_pi,
    Real.cos_pi_div_two, mul_zero, zero_div, sub_zero, hk_coe]
  field_simp [Real.pi_ne_zero, (by positivity : (2 * (m : ℝ) + 1) ≠ 0)]; ring

/-- Explicit value of the first Fourier sine coefficient $\tau_1 = 4\sqrt{2}/\pi^2$. -/
theorem tau_one : tau 1 = 4 * Real.sqrt 2 / Real.pi ^ 2 := by simpa using tau_two_mul_add_one 0

/-- Positivity of $\tau_1$. -/
theorem tau_one_pos : 0 < tau 1 := by rw [tau_one]; positivity

/-- Explicit value of the odd-indexed Fourier sine coefficients $\tau_{2k-1}$ for
$k \in \mathbb{N}^+$. -/
theorem tau_odd (k : ℕ+) :
    tau ⟨2 * (k : ℕ) - 1, by have := k.pos; omega⟩ =
      (-1 : ℝ) ^ ((k : ℕ) - 1) * (4 * Real.sqrt 2 / Real.pi ^ 2) *
        (1 / (2 * (k : ℕ) - 1 : ℝ) ^ 2) := by
  have hp : (⟨2 * (k : ℕ) - 1, by have := k.pos; omega⟩ : ℕ+) =
      ⟨2 * ((k : ℕ) - 1) + 1, by omega⟩ :=
    Subtype.ext (by change 2 * (k : ℕ) - 1 = 2 * ((k : ℕ) - 1) + 1; have := k.pos; omega)
  have hr : (2 * (((k : ℕ) - 1 : ℕ) : ℝ) + 1) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub k.pos]; push_cast; ring
  rw [hp, tau_two_mul_add_one ((k : ℕ) - 1), hr]; ring

/-- Even-indexed Fourier sine coefficients of $S$ vanish by symmetry around $t = 1/2$. -/
theorem tau_even (k : ℕ+) : tau (2 * k) = 0 := by
  rw [tau_apply]
  have hanti (t : ℝ) : hatFun (1 - t) * sineMode (2 * k) (1 - t) =
      -(hatFun t * sineMode (2 * k) t) := by
    rw [hatFun_one_sub, sineMode_apply, sineMode_apply, PNat.mul_coe]; push_cast
    rw [show 2 * (k : ℝ) * Real.pi * (1 - t) =
        -(2 * (k : ℝ) * Real.pi * t) + ((k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_neg]; ring
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ hatFun t * sineMode (2 * k) t) (a := (0 : ℝ)) (b := 1) 1
  simp only [sub_zero, sub_self] at hcomp
  have hneg : ∫ t in (0 : ℝ)..1, hatFun (1 - t) * sineMode (2 * k) (1 - t) =
      -(∫ t in (0 : ℝ)..1, hatFun t * sineMode (2 * k) t) := by
    simp_rw [hanti]; exact intervalIntegral.integral_neg
  linarith

/-- Complete formula for the odd and even Fourier sine coefficients $\tau_k$ of $S$. -/
theorem prop_1_5 (k : ℕ+) :
    tau ⟨2 * (k : ℕ) - 1, by have := k.pos; omega⟩ =
      (-1 : ℝ) ^ ((k : ℕ) - 1) * (4 * Real.sqrt 2 / Real.pi ^ 2) *
        (1 / (2 * (k : ℕ) - 1 : ℝ) ^ 2) ∧
    tau (2 * k) = 0 := ⟨tau_odd k, tau_even k⟩

/-- Sum of reciprocal odd squares $\sum_{m=0}^\infty (2m+1)^{-2} = \pi^2 / 8$. -/
theorem hasSum_inv_odd_sq :
    HasSum (fun m : ℕ ↦ (1 : ℝ) / (2 * (m : ℕ) + 1 : ℝ) ^ 2) (Real.pi ^ 2 / 8) := by
  let zf : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n : ℝ) ^ 2
  have heven : HasSum (fun m : ℕ ↦ zf (2 * m)) ((1 / 4 : ℝ) * (Real.pi ^ 2 / 6)) :=
    (hasSum_zeta_two.mul_left (1 / 4 : ℝ)).congr_fun fun m ↦ by
      simp only [zf, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hodd_zf : Summable (fun m : ℕ ↦ zf (2 * m + 1)) :=
    hasSum_zeta_two.summable.comp_injective fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
  have heq := hasSum_zeta_two.unique (HasSum.even_add_odd heven hodd_zf.hasSum)
  have hval : ∑' m : ℕ, zf (2 * m + 1) = Real.pi ^ 2 / 8 := by linarith
  exact (hval ▸ hodd_zf.hasSum).congr_fun fun m ↦ by simp [zf]

/-- Topological sum formula $\sum_{m=0}^\infty (2m+1)^{-2} = \pi^2 / 8$. -/
theorem tsum_inv_odd_sq :
    (∑' m : ℕ, (1 : ℝ) / (2 * (m : ℕ) + 1 : ℝ) ^ 2) = Real.pi ^ 2 / 8 :=
  hasSum_inv_odd_sq.tsum_eq

private def oddPNat (m : ℕ) : ℕ+ := ⟨2 * m + 1, by omega⟩

private lemma oddPNat_injective : Function.Injective oddPNat := fun a b h ↦ by
  have h' : 2 * a + 1 = 2 * b + 1 := congrArg PNat.val h; omega

private lemma tau_eq_zero_of_notMem_range_oddPNat {k : ℕ+} (hk : k ∉ Set.range oddPNat) :
    tau k = 0 := by
  rcases Nat.even_or_odd (k : ℕ) with ⟨m, hm⟩ | ⟨m, hm⟩
  · let mp : ℕ+ := ⟨m, by have := k.pos; omega⟩
    rw [show k = 2 * mp from Subtype.ext (by change (k : ℕ) = 2 * m; omega), tau_even]
  · exact (hk ⟨m, Subtype.ext hm.symm⟩).elim

private lemma abs_tau_two_mul_add_one (m : ℕ) :
    |tau ⟨2 * m + 1, by omega⟩| =
      (4 * Real.sqrt 2 / Real.pi ^ 2) * ((1 : ℝ) / (2 * (m : ℕ) + 1 : ℝ) ^ 2) := by
  rw [tau_two_mul_add_one, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity : 0 ≤ 4 * Real.sqrt 2 / Real.pi ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ (2 * (m : ℝ) + 1) ^ 2)]; ring

private lemma hasSum_abs_tau : HasSum (fun m : ℕ+ ↦ |tau m|) (1 / Real.sqrt 2) := by
  have hval : (4 * Real.sqrt 2 / Real.pi ^ 2) * (Real.pi ^ 2 / 8) = 1 / Real.sqrt 2 := by
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [Real.pi_ne_zero]; linarith
  have hodd : HasSum (fun m : ℕ ↦ |tau (oddPNat m)|) (1 / Real.sqrt 2) :=
    hval ▸ (hasSum_inv_odd_sq.mul_left (4 * Real.sqrt 2 / Real.pi ^ 2)).congr_fun
      abs_tau_two_mul_add_one
  exact (oddPNat_injective.hasSum_iff fun k hk ↦ by
    simp [tau_eq_zero_of_notMem_range_oddPNat hk]).mp hodd

/-- Absolute summability of the Fourier sine coefficients $(\tau_m)_{m \in \mathbb{N}^+}$. -/
theorem summable_abs_tau : Summable (fun m : ℕ+ ↦ |tau m|) := hasSum_abs_tau.summable

/-- Exact $\ell^1$ norm $\sum_{m=1}^\infty |\tau_m| = 1 / \sqrt{2}$. -/
theorem tsum_abs_tau : (∑' m : ℕ+, |tau m|) = 1 / Real.sqrt 2 := hasSum_abs_tau.tsum_eq

/-- Exact tail sum
$\sum_{m=0}^\infty |\tau_{2(m+1)+1}| = \frac{4\sqrt{2}}{\pi^2}(\frac{\pi^2}{8} - 1)$. -/
theorem tsum_abs_tau_tail :
    (∑' m : ℕ, |tau ⟨2 * (m + 1) + 1, by omega⟩|) =
      (4 * Real.sqrt 2 / Real.pi ^ 2) * (Real.pi ^ 2 / 8 - 1) := by
  have hfull := (hasSum_inv_odd_sq.mul_left (4 * Real.sqrt 2 / Real.pi ^ 2)).congr_fun
    abs_tau_two_mul_add_one
  have hsplit := hfull.summable.tsum_eq_zero_add
  have h0 : |tau (⟨2 * 0 + 1, by omega⟩ : ℕ+)| = 4 * Real.sqrt 2 / Real.pi ^ 2 := by
    rw [show (⟨2 * 0 + 1, by omega⟩ : ℕ+) = (1 : ℕ+) from rfl, tau_one,
      abs_of_nonneg (by positivity)]
  rw [hfull.tsum_eq, h0] at hsplit; linarith

/-- Strict dominance of the leading Fourier coefficient:
$\sum_{j=1}^\infty |\tau_{2j+1}| < \tau_1$. -/
theorem tsum_abs_tau_tail_lt_tau_one :
    (∑' m : ℕ, |tau ⟨2 * (m + 1) + 1, by omega⟩|) < tau 1 := by
  rw [tsum_abs_tau_tail, tau_one]
  have hfac : Real.pi ^ 2 / 8 - 1 < 1 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  nlinarith [show 0 < 4 * Real.sqrt 2 / Real.pi ^ 2 by positivity]

private lemma integral_cos_int_mul_pi (m : ℤ) (hm : m ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * t) = 0 := by
  have hc : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
  let F : ℝ → ℝ := fun t ↦ Real.sin ((m : ℝ) * Real.pi * t) / ((m : ℝ) * Real.pi)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (Real.cos ((m : ℝ) * Real.pi * t)) t :=
    fun t _ ↦ (((hasDerivAt_id' t).const_mul ((m : ℝ) * Real.pi)).sin.div_const
      ((m : ℝ) * Real.pi)).congr_deriv (by field_simp [hc])
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos ((m : ℝ) * Real.pi * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, Real.sin_int_mul_pi]

/-- Integral orthogonality relation $\int_0^1 e_j(t) e_k(t)\,dt = \delta_{jk}$. -/
theorem integral_sineMode_mul_sineMode (j k : ℕ+) :
    ∫ t, sineMode j t * sineMode k t ∂unitIooMeasure = if j = k then 1 else 0 := by
  rw [← intervalIntegral_eq_integral_unitIoo]
  have hprod (t : ℝ) : sineMode j t * sineMode k t =
      Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * t) -
        Real.cos ((((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * Real.pi * t) := by
    rw [sineMode_apply, sineMode_apply,
      show (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * t =
        (j : ℝ) * Real.pi * t - (k : ℝ) * Real.pi * t by push_cast; ring,
      show (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * Real.pi * t =
        (j : ℝ) * Real.pi * t + (k : ℝ) * Real.pi * t by push_cast; ring,
      Real.cos_sub, Real.cos_add]
    linear_combination Real.sin ((j : ℝ) * Real.pi * t) * Real.sin ((k : ℝ) * Real.pi * t) *
      (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  simp_rw [hprod]
  have hc_int (m : ℤ) :
      IntervalIntegrable (fun t : ℝ ↦ Real.cos ((m : ℝ) * Real.pi * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub (hc_int _) (hc_int _),
    integral_cos_int_mul_pi ((j : ℤ) + (k : ℤ)) (by have := j.pos; have := k.pos; omega),
    sub_zero]
  split_ifs with hjk
  · subst hjk; simp
  · exact integral_cos_int_mul_pi _ fun h0 ↦ hjk (by exact_mod_cast sub_eq_zero.mp h0)

/-- Orthonormality of the normalized sine system $(e_j)_{j \in \mathbb{N}^+}$ in $L^2(0, 1)$. -/
theorem orthonormal_sineModeLp : Orthonormal ℝ (sineModeLp 2) := by
  rw [orthonormal_iff_ite]; intro j k
  rw [L2.inner_def, ← integral_sineMode_mul_sineMode j k]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sineModeLp 2 j, coeFn_sineModeLp 2 k] with t htj htk
  rw [htj, htk, Real.inner_apply, mul_comm]

/-- Complete orthonormal Hilbert basis $(e_j)_{j \in \mathbb{N}^+}$ of $L^2(0, 1)$. -/
def sineHilbertBasis : HilbertBasis ℕ+ ℝ (Lp ℝ 2 unitIooMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_sineModeLp <| by
    rw [Submodule.eq_bot_iff]; intro g hg
    have horth (k : ℕ) (hk : 0 < k) :
        ∫ t in (0 : ℝ)..1, g t * Real.sin ((k : ℝ) * Real.pi * (t - 0) / (1 - 0)) = 0 := by
      let kp : ℕ+ := ⟨k, hk⟩
      have hin : inner ℝ (sineModeLp 2 kp) g = 0 :=
        (Submodule.mem_orthogonal _ g).mp hg _ (Submodule.subset_span ⟨kp, rfl⟩)
      rw [L2.inner_def] at hin
      have hint_eq : ∫ t, inner ℝ (sineModeLp 2 kp t) (g t) ∂unitIooMeasure =
          Real.sqrt 2 * ∫ t in (0 : ℝ)..1, g t * Real.sin ((k : ℝ) * Real.pi * t) := by
        rw [intervalIntegral_eq_integral_unitIoo, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_sineModeLp 2 kp] with t ht
        rw [ht, Real.inner_apply, sineMode_apply]; simp only [kp, PNat.mk_coe]; ring
      rw [hint_eq, mul_eq_zero] at hin
      simpa [sub_zero, div_one] using hin.resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hg_int : Integrable (⇑g) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [← unitIooMeasure_eq_Ioc]
      exact (Lp.memLp g).integrable (by norm_num)
    have hae := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hg_int horth
    rw [← unitIooMeasure_eq_Ioc] at hae
    exact Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 unitIooMeasure).symm)

/-- Underlying sequence of `sineHilbertBasis`. -/
theorem coe_sineHilbertBasis : ⇑sineHilbertBasis = sineModeLp 2 := by simp [sineHilbertBasis]

/-- Basis elements of `sineHilbertBasis` are `sineModeLp 2 j`. -/
@[simp]
theorem sineHilbertBasis_apply (j : ℕ+) : sineHilbertBasis j = sineModeLp 2 j := by
  simp [sineHilbertBasis]

private lemma eq_on_Ioo_of_continuous_ae_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hae : f =ᵐ[unitIooMeasure] g) : ∀ t ∈ Ioo (0 : ℝ) 1, f t = g t := by
  intro t₀ ht₀; by_contra hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hf hg) t₀ hne
  let a := max (0 : ℝ) (t₀ - ε / 2); let b := min (1 : ℝ) (t₀ + ε / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
  have hsub_Ioo : Ioo a b ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨(le_max_left _ _).trans_lt hx.1, hx.2.trans_le (min_le_left _ _)⟩
  have hsub_ne : Ioo a b ⊆ {t : ℝ | f t ≠ g t} := fun x hx ↦
    hball <| Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) (t₀ - ε / 2), hx.1],
        by linarith [min_le_right (1 : ℝ) (t₀ + ε / 2), hx.2]⟩
  have hpos : 0 < unitIooMeasure (Ioo a b) := by
    rw [unitIooMeasure_def, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left hsub_Ioo, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact (hpos.trans_le (measure_mono hsub_ne)).ne' hae

private lemma eq_forall_of_odd_periodic_two {f g : ℝ → ℝ}
    (hf_odd : ∀ t, f (-t) = -f t) (hg_odd : ∀ t, g (-t) = -g t)
    (hf_per : ∀ (k : ℤ) (t : ℝ), f (t + 2 * k) = f t)
    (hg_per : ∀ (k : ℤ) (t : ℝ), g (t + 2 * k) = g t)
    (hIoo : ∀ t ∈ Ioo (0 : ℝ) 1, f t = g t) (t : ℝ) : f t = g t := by
  have hf0 : f 0 = 0 := by have := hf_odd 0; simp only [neg_zero] at this; linarith
  have hg0 : g 0 = 0 := by have := hg_odd 0; simp only [neg_zero] at this; linarith
  have hf1 : f 1 = 0 := by have h1 := hf_per 1 (-1); norm_num at h1; linarith [hf_odd 1]
  have hg1 : g 1 = 0 := by have h1 := hg_per 1 (-1); norm_num at h1; linarith [hg_odd 1]
  have hIcc (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : f x = g x := by
    rcases hx.1.eq_or_lt with rfl | hgt
    · rw [hf0, hg0]
    · rcases hx.2.eq_or_lt with rfl | hlt
      · rw [hf1, hg1]
      · exact hIoo x ⟨hgt, hlt⟩
  let k : ℤ := ⌊t / 2⌋; let u : ℝ := 2 * Int.fract (t / 2)
  rw [show t = u + 2 * (k : ℝ) by simp only [u, k]; linarith [Int.floor_add_fract (t / 2)],
    hf_per k u, hg_per k u]
  have hu0 : 0 ≤ u := by simp only [u]; linarith [Int.fract_nonneg (t / 2)]
  have hu2 : u < 2 := by simp only [u]; linarith [Int.fract_lt_one (t / 2)]
  by_cases hu1 : u ≤ 1
  · exact hIcc u ⟨hu0, hu1⟩
  · rw [show u = -(2 - u) + 2 * ((1 : ℤ) : ℝ) by push_cast; ring,
      hf_per 1, hg_per 1, hf_odd, hg_odd, hIcc (2 - u) ⟨by linarith, by linarith⟩]

private lemma coeFn_finset_sum_smul_sineModeLp {ι : Type*} (q : ℝ≥0∞) (c : ι → ℝ) (σ : ι → ℕ+)
    (s : Finset ι) :
    ⇑(∑ k ∈ s, c k • sineModeLp q (σ k)) =ᵐ[unitIooMeasure]
      fun t : ℝ ↦ ∑ k ∈ s, c k * sineMode (σ k) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ q unitIooMeasure).trans (Eventually.of_forall fun _ ↦ by simp)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • sineModeLp q (σ a)) (∑ k ∈ s, c k • sineModeLp q (σ k)),
      Lp.coeFn_smul (c a) (sineModeLp q (σ a)), coeFn_sineModeLp q (σ a), ih] with t h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Finset.sum_insert ha]

private lemma hasSum_sineModeLp_of_pointwise (q : ℝ≥0∞) [Fact (1 ≤ q)] (σ : ℕ+ → ℕ+) {F : ℝ → ℝ}
    (hF : Continuous F)
    (hpt : ∀ t : ℝ, HasSum (fun k : ℕ+ ↦ tau k * sineMode (σ k) t) (F t)) :
    HasSum (fun k : ℕ+ ↦ tau k • sineModeLp q (σ k)) (memLp_toLp_unitIoo q F hF) := by
  have hMaj := summable_abs_tau.mul_right (Real.sqrt 2)
  rw [HasSum, SummationFilter.unconditional_filter, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
    (tendsto_tsum_compl_atTop_zero (fun k : ℕ+ ↦ |tau k| * Real.sqrt 2))
  have hsub_Maj : Summable (fun k : {x : ℕ+ // x ∉ s} ↦ |tau k.1| * Real.sqrt 2) :=
    hMaj.subtype _
  have hC_nn : 0 ≤ ∑' k : {x : ℕ+ // x ∉ s}, |tau k.1| * Real.sqrt 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg 2)
  have hae : ∀ᵐ t ∂unitIooMeasure,
      ‖((∑ k ∈ s, tau k • sineModeLp q (σ k)) - memLp_toLp_unitIoo q F hF) t‖ ≤
        ∑' k : {x : ℕ+ // x ∉ s}, |tau k.1| * Real.sqrt 2 := by
    filter_upwards [Lp.coeFn_sub (∑ k ∈ s, tau k • sineModeLp q (σ k))
        (memLp_toLp_unitIoo q F hF),
      coeFn_finset_sum_smul_sineModeLp q tau σ s,
      coeFn_memLp_toLp_unitIoo q F hF] with t hsub hsum hFt
    rw [hsub, Pi.sub_apply, hsum, hFt]
    let e : (↑((s : Set ℕ+)ᶜ) : Type) ≃ {x : ℕ+ // x ∉ s} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp
    have hts : (∑ k ∈ s, tau k * sineMode (σ k) t) +
        ∑' k : {x : ℕ+ // x ∉ s}, tau k.1 * sineMode (σ k.1) t = F t := by
      rw [← e.tsum_eq (fun k : {x : ℕ+ // x ∉ s} ↦ tau k.1 * sineMode (σ k.1) t)]
      exact ((hpt t).summable.sum_add_tsum_compl (s := s)).trans (hpt t).tsum_eq
    rw [show (∑ k ∈ s, tau k * sineMode (σ k) t) - F t =
        -(∑' k : {x : ℕ+ // x ∉ s}, tau k.1 * sineMode (σ k.1) t) by linarith, norm_neg]
    have hbd (k : {x : ℕ+ // x ∉ s}) :
        ‖tau k.1 * sineMode (σ k.1) t‖ ≤ |tau k.1| * Real.sqrt 2 := by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sineMode_le_sqrt_two _ _) (abs_nonneg _)
    have hns := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hsub_Maj
    exact (norm_tsum_le_tsum_norm hns).trans (Summable.tsum_le_tsum hbd hns hsub_Maj)
  have hmu : (measureUnivNNReal unitIooMeasure : ℝ) = 1 := by simp [measureUnivNNReal]
  simpa [hmu] using Lp.norm_le_of_ae_bound hC_nn hae

/-- Uniformly convergent pointwise Fourier sine expansion $S(t) = \sum_{k=1}^\infty \tau_k e_k(t)$
valid for all $t \in \mathbb{R}$. -/
theorem hasSum_hatFun_sineMode (t : ℝ) :
    HasSum (fun k : ℕ+ ↦ tau k * sineMode k t) (hatFun t) := by
  have hMaj := summable_abs_tau.mul_right (Real.sqrt 2)
  have hbound (k : ℕ+) (x : ℝ) : ‖tau k * sineMode k x‖ ≤ |tau k| * Real.sqrt 2 := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sineMode_le_sqrt_two k x) (abs_nonneg _)
  let g : ℝ → ℝ := fun x ↦ ∑' k : ℕ+, tau k * sineMode k x
  have hg_hasSum (x : ℝ) : HasSum (fun k : ℕ+ ↦ tau k * sineMode k x) (g x) :=
    (Summable.of_norm_bounded hMaj fun k ↦ hbound k x).hasSum
  have hg_cont : Continuous g :=
    continuous_tsum (fun k ↦ continuous_const.mul (continuous_sineMode k)) hMaj hbound
  have hS_Lp : HasSum (fun k : ℕ+ ↦ tau k • sineModeLp 2 k) (hatDilateLp 2 1) := by
    refine (sineHilbertBasis.hasSum_repr (hatDilateLp 2 1)).congr_fun fun k ↦ ?_
    rw [sineHilbertBasis.repr_apply_apply, sineHilbertBasis_apply]; congr 1
    rw [L2.inner_def, tau_eq_integral_unitIoo]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_sineModeLp 2 k, coeFn_hatDilateLp 2 1] with x hxk hxS
    rw [hxk, hxS, Real.inner_apply, hatDilate_apply, PNat.one_coe, Nat.cast_one, one_mul,
      mul_comm]
  have hLp_eq := (hasSum_sineModeLp_of_pointwise 2 id hg_cont hg_hasSum).unique hS_Lp
  have hae : g =ᵐ[unitIooMeasure] hatFun := by
    filter_upwards [coeFn_memLp_toLp_unitIoo 2 g hg_cont,
      hLp_eq ▸ coeFn_hatDilateLp 2 1] with x hxg hxS
    rw [← hxg, hxS, hatDilate_apply, PNat.one_coe, Nat.cast_one, one_mul]
  exact eq_forall_of_odd_periodic_two (fun x ↦ by simp only [g, sineMode_neg, mul_neg, tsum_neg])
    hatFun_neg (fun m x ↦ by simp only [g, sineMode_periodic_two]) hatFun_periodic_two
    (eq_on_Ioo_of_continuous_ae_eq hg_cont continuous_hatFun hae) t ▸ hg_hasSum t

/-- Pointwise Fourier sine series of the $1$-periodic sawtooth $\mathcal{S}$:
$\mathcal{S}(x) = \frac{8}{\pi^2} \sum_{m=0}^\infty \frac{(-1)^m}{(2m+1)^2} \sin(2\pi(2m+1)x)$. -/
theorem hasSum_calS_sin2Pi (x : ℝ) :
    HasSum
      (fun m : ℕ ↦ (8 / Real.pi ^ 2) * ((-1 : ℝ) ^ m / (2 * (m : ℕ) + 1 : ℝ) ^ 2) *
        Real.sin (2 * Real.pi * (2 * (m : ℕ) + 1 : ℝ) * x))
      (calS x) := by
  have hS : hatFun (2 * x) = calS x := by rw [hatFun_apply, mul_div_cancel_left₀ x two_ne_zero]
  have hodd := (oddPNat_injective.hasSum_iff fun k hk ↦ by
    simp [tau_eq_zero_of_notMem_range_oddPNat hk]).mpr (hS ▸ hasSum_hatFun_sineMode (2 * x))
  refine hodd.congr_fun fun m ↦ ?_
  dsimp only [Function.comp_apply]
  have hoddm_nat : (oddPNat m : ℕ) = 2 * m + 1 := rfl
  have hoddm : (oddPNat m : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hoddm_nat
  rw [sineMode_apply, hoddm, oddPNat, tau_two_mul_add_one,
    show (2 * (m : ℝ) + 1) * Real.pi * (2 * x) = 2 * Real.pi * (2 * (m : ℝ) + 1) * x by ring]
  linear_combination -(4 / Real.pi ^ 2 * ((-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ 2) *
    Real.sin (2 * Real.pi * (2 * (m : ℝ) + 1) * x)) *
    (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2))

/-- Pointwise Fourier cosine series of the $1$-periodic sawtooth $\mathcal{C}$:
$\mathcal{C}(x) = \frac{8}{\pi^2} \sum_{m=0}^\infty \frac{1}{(2m+1)^2} \cos(2\pi(2m+1)x)$. -/
theorem hasSum_calC_cos2Pi (x : ℝ) :
    HasSum
      (fun m : ℕ ↦ (8 / Real.pi ^ 2) * (1 / (2 * (m : ℕ) + 1 : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * (2 * (m : ℕ) + 1 : ℝ) * x))
      (calC x) := by
  have hCS : calS (x + 1 / 4) = calC x := by rw [calS_eq_calC_sub_quarter, add_sub_cancel_right]
  refine (hCS ▸ hasSum_calS_sin2Pi (x + 1 / 4)).congr_fun fun m ↦ ?_
  have hpm : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow, show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow]
  rw [show 2 * Real.pi * (2 * (m : ℝ) + 1) * (x + 1 / 4) =
      (2 * Real.pi * (2 * (m : ℝ) + 1) * x + Real.pi / 2) + (m : ℝ) * Real.pi by ring,
    sin_add_nat_mul_pi, Real.sin_add_pi_div_two]
  linear_combination -(8 / Real.pi ^ 2 / (2 * (m : ℝ) + 1) ^ 2 *
    Real.cos (2 * Real.pi * (2 * (m : ℝ) + 1) * x)) * hpm

end FourierCoefficientsAndSeries

/-! ### 2. Sine $L^q(0, 1)$ Schauder Basis via Odd Reflection -/

section SineSchauderBasis

private local instance instFactZeroLtTwo : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩

private lemma integrable_mul_sineMode {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp ℝ q unitIooMeasure) (j : ℕ+) :
    Integrable (fun t : ℝ ↦ f t * sineMode j t) unitIooMeasure := by
  simpa [mul_comm] using ((Lp.memLp f).integrable Fact.out).bdd_mul
    (continuous_sineMode j).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact abs_sineMode_le_sqrt_two j t)

private def sineCoordCLM (q : ℝ≥0∞) [Fact (1 ≤ q)] (j : ℕ+) :
    Lp ℝ q unitIooMeasure →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ t, f t * sineMode j t ∂unitIooMeasure
      map_add' := fun f g ↦ by
        rw [show ∫ t, (f + g) t * sineMode j t ∂unitIooMeasure =
            ∫ t, (f t * sineMode j t + g t * sineMode j t) ∂unitIooMeasure from by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add f g] with t ht; rw [ht, Pi.add_apply, add_mul],
          integral_add (integrable_mul_sineMode f j) (integrable_mul_sineMode g j)]
      map_smul' := fun c f ↦ by
        rw [show ∫ t, (c • f) t * sineMode j t ∂unitIooMeasure =
            ∫ t, c * (f t * sineMode j t) ∂unitIooMeasure from by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c f] with t ht
          rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc],
          integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    (Real.sqrt 2) fun f ↦ by
      have h1 : ‖∫ t, f t * sineMode j t ∂unitIooMeasure‖ ≤
          Real.sqrt 2 * ∫ t, ‖f t‖ ∂unitIooMeasure := by
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_const_mul]
        refine integral_mono_ae (integrable_mul_sineMode f j).norm
          (((Lp.memLp f).integrable Fact.out).norm.const_mul (Real.sqrt 2))
          (Eventually.of_forall fun t ↦ ?_)
        dsimp only; rw [norm_mul, mul_comm, Real.norm_eq_abs (sineMode j t)]
        exact mul_le_mul_of_nonneg_right (abs_sineMode_le_sqrt_two j t) (norm_nonneg _)
      have h2 : ∫ t, ‖f t‖ ∂unitIooMeasure ≤ ‖f‖ := by
        rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
          ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
          (eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : 1 ≤ q))
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 2))

private lemma sineCoordCLM_sineModeLp (q : ℝ≥0∞) [Fact (1 ≤ q)] (j k : ℕ+) :
    sineCoordCLM q j (sineModeLp q k) = if j = k then 1 else 0 := by
  change ∫ t, sineModeLp q k t * sineMode j t ∂unitIooMeasure = if j = k then 1 else 0
  rw [show ∫ t, sineModeLp q k t * sineMode j t ∂unitIooMeasure =
      ∫ t, sineMode j t * sineMode k t ∂unitIooMeasure from by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_sineModeLp q k] with t ht; rw [ht, mul_comm],
    integral_sineMode_mul_sineMode]

private def oddExtFun (g : ℝ → ℝ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).piecewise (fun t ↦ (g t : ℂ)) (fun t ↦ -(g (-t) : ℂ))

private lemma oddExtFun_of_pos {g : ℝ → ℝ} {t : ℝ} (ht : 0 < t) : oddExtFun g t = (g t : ℂ) :=
  Set.piecewise_eq_of_mem _ _ _ ht

private lemma oddExtFun_of_nonpos {g : ℝ → ℝ} {t : ℝ} (ht : t ≤ 0) :
    oddExtFun g t = -(g (-t) : ℂ) :=
  Set.piecewise_eq_of_notMem _ _ _ (not_lt.mpr ht)

private lemma stronglyMeasurable_oddExtFun {g : ℝ → ℝ} (hg : StronglyMeasurable g) :
    StronglyMeasurable (oddExtFun g) :=
  StronglyMeasurable.piecewise measurableSet_Ioi
    (Complex.continuous_ofReal.comp_stronglyMeasurable hg)
    (Complex.continuous_ofReal.comp_stronglyMeasurable (hg.comp_measurable measurable_neg)).neg

private lemma memLp_oddExtFun {q : ℝ≥0∞} {g : ℝ → ℝ} (hg : MemLp g q unitIooMeasure) :
    MemLp (oddExtFun g) q (volume.restrict (Ioc (-1 : ℝ) 1)) := by
  refine MemLp.piecewise measurableSet_Ioi.nullMeasurableSet ?_ ?_
  · rw [Measure.restrict_restrict measurableSet_Ioi,
      show Ioi (0 : ℝ) ∩ Ioc (-1 : ℝ) 1 = Ioc (0 : ℝ) 1 by
        ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; constructor <;> intro h
        · exact ⟨h.1, h.2.2⟩
        · exact ⟨h.1, by linarith [h.1], h.2⟩,
      ← unitIooMeasure_eq_Ioc]
    exact hg.ofReal
  · rw [Measure.restrict_restrict measurableSet_Ioi.compl,
      show (Ioi (0 : ℝ))ᶜ ∩ Ioc (-1 : ℝ) 1 = Ioc (-1 : ℝ) 0 by
        ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Ioi, not_lt, mem_Ioc]
        exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, by linarith [h.2]⟩⟩]
    have hpre : Neg.neg ⁻¹' Ico (0 : ℝ) 1 = Ioc (-1 : ℝ) 0 := by
      ext x; simp only [mem_preimage, mem_Ico, mem_Ioc]
      exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    have hmp : MeasurePreserving Neg.neg
        (volume.restrict (Ioc (-1 : ℝ) 0)) (volume.restrict (Ico (0 : ℝ) 1)) :=
      hpre ▸ ((volume : Measure ℝ).measurePreserving_neg).restrict_preimage
        (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
    exact ((unitIooMeasure_eq_Ico ▸ hg : MemLp g q _).ofReal.comp_measurePreserving hmp).neg

private def oddCircleLift (g : ℝ → ℝ) : AddCircle (2 : ℝ) → ℂ :=
  AddCircle.liftIoc (2 : ℝ) (-1 : ℝ) (oddExtFun g)

private lemma stronglyMeasurable_oddCircleLift {g : ℝ → ℝ} (hg : StronglyMeasurable g) :
    StronglyMeasurable (oddCircleLift g) :=
  (stronglyMeasurable_oddExtFun hg).comp_measurable
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (2 : ℝ) (-1 : ℝ)).measurable)

private lemma memLp_oddCircleLift {q : ℝ≥0∞} (f : Lp ℝ q unitIooMeasure) :
    MemLp (oddCircleLift f) q (AddCircle.haarAddCircle (T := (2 : ℝ))) := by
  rw [MemLp]
  have hsm := stronglyMeasurable_oddCircleLift (Lp.stronglyMeasurable f)
  have hae_ext :
      (oddCircleLift f ∘ QuotientAddGroup.mk) =ᵐ[volume.restrict (Ioc (-1 : ℝ) (-1 + 2))]
        oddExtFun f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact AddCircle.liftIoc_coe_apply hx
  have hvol_lt : eLpNorm (oddCircleLift f) q (volume : Measure (AddCircle (2 : ℝ))) < ⊤ := by
    rw [← eLpNorm_comp_measurePreserving hsm.aestronglyMeasurable
        (AddCircle.measurePreserving_mk (2 : ℝ) (-1 : ℝ)),
      eLpNorm_congr_ae hae_ext, show (-1 : ℝ) + 2 = 1 by norm_num]
    exact (memLp_oddExtFun (Lp.memLp f)).eLpNorm_lt_top
  rw [AddCircle.volume_eq_smul_haarAddCircle (T := (2 : ℝ)),
    eLpNorm_smul_measure_of_ne_zero (by norm_num : ENNReal.ofReal 2 ≠ 0), smul_eq_mul] at hvol_lt
  rcases ENNReal.mul_lt_top_iff.mp hvol_lt with ⟨_, hb⟩ | ha0 | hb0
  · exact hb
  · exact ((ENNReal.rpow_pos (by norm_num) ENNReal.ofReal_ne_top).ne' ha0).elim
  · rw [hb0]; exact ENNReal.zero_lt_top

private lemma fourier_sub_neg_two (n : ℤ) (y : ℝ) :
    (fourier (-n) (y : AddCircle (2 : ℝ)) : ℂ) -
        fourier (-n) ((-y : ℝ) : AddCircle (2 : ℝ)) =
      -2 * Complex.I * (Real.sin ((n : ℝ) * Real.pi * y) : ℂ) := by
  rw [fourier_coe_apply, fourier_coe_apply, Complex.ofReal_sin, Complex.sin]
  set z : ℂ := (((n : ℝ) * Real.pi * y : ℝ) : ℂ)
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (y : ℂ) / ((2 : ℝ) : ℂ) =
      -z * Complex.I by simp only [z]; push_cast; ring,
    show 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * ((-y : ℝ) : ℂ) / ((2 : ℝ) : ℂ) =
      z * Complex.I by simp only [z]; push_cast; ring]
  ring_nf; rw [Complex.I_sq]; ring

private lemma oddCircleLift_coe {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioc (-1 : ℝ) 1) :
    oddCircleLift g (x : AddCircle (2 : ℝ)) = oddExtFun g x :=
  AddCircle.liftIoc_coe_apply ⟨hx.1, by linarith [hx.2]⟩

private lemma fourierCoeff_oddCircleLift {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp ℝ q unitIooMeasure) (n : ℤ) :
    fourierCoeff (oddCircleLift f) n =
      -Complex.I * (∫ y in (0 : ℝ)..1, f y * Real.sin ((n : ℝ) * Real.pi * y) : ℝ) := by
  rw [fourierCoeff_eq_intervalIntegral (oddCircleLift f) n (-1 : ℝ),
    show (-1 : ℝ) + 2 = 1 by norm_num]
  have hf_int : IntervalIntegrable (fun x : ℝ ↦ (f x : ℂ)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    change Integrable (fun x : ℝ ↦ (f x : ℂ)) (volume.restrict (Ioc 0 1))
    exact (unitIooMeasure_eq_Ioc ▸ ((Lp.memLp f).integrable Fact.out).ofReal)
  have hf_int_neg : IntervalIntegrable (fun x : ℝ ↦ (f (-x) : ℂ)) volume (-1) 0 := by
    simpa [zero_sub] using (hf_int.comp_sub_left 0).symm
  let F : ℝ → ℂ := fun x ↦ fourier (-n) (x : AddCircle (2 : ℝ))
  have hFc : Continuous F := (fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)
  have hintL : IntervalIntegrable
      (fun x : ℝ ↦ F x • oddCircleLift f (x : AddCircle (2 : ℝ))) volume (-1) 0 := by
    refine (hf_int_neg.neg.continuousOn_mul hFc.continuousOn).congr_ae ?_
    rw [uIoc_of_le (by norm_num)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [smul_eq_mul, oddCircleLift_coe ⟨hx.1, by linarith [hx.2]⟩, oddExtFun_of_nonpos hx.2,
      Pi.neg_apply]
  have hintR : IntervalIntegrable
      (fun x : ℝ ↦ F x • oddCircleLift f (x : AddCircle (2 : ℝ))) volume 0 1 := by
    refine (hf_int.continuousOn_mul hFc.continuousOn).congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [smul_eq_mul, oddCircleLift_coe ⟨by linarith [hx.1], hx.2⟩, oddExtFun_of_pos hx.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR]
  have hleft : ∫ x in (-1 : ℝ)..0, F x • oddCircleLift f (x : AddCircle (2 : ℝ)) =
      ∫ y in (0 : ℝ)..1, -(F (-y) * (f y : ℂ)) := by
    have haeL : ∫ x in (-1 : ℝ)..0, F x • oddCircleLift f (x : AddCircle (2 : ℝ)) =
        ∫ x in (-1 : ℝ)..0, -(F x * (f (-x) : ℂ)) :=
      intervalIntegral.integral_congr_ae <| Eventually.of_forall fun x hx ↦ by
        rw [uIoc_of_le (by norm_num)] at hx
        rw [smul_eq_mul, oddCircleLift_coe ⟨hx.1, by linarith [hx.2]⟩, oddExtFun_of_nonpos hx.2,
          mul_neg]
    have hsub := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ -(F x * (f (-x) : ℂ))) (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero, neg_neg] at hsub
    exact haeL.trans hsub.symm
  have hright : ∫ x in (0 : ℝ)..1, F x • oddCircleLift f (x : AddCircle (2 : ℝ)) =
      ∫ y in (0 : ℝ)..1, F y * (f y : ℂ) :=
    intervalIntegral.integral_congr_ae <| Eventually.of_forall fun x hx ↦ by
      rw [uIoc_of_le zero_le_one] at hx
      rw [smul_eq_mul, oddCircleLift_coe ⟨by linarith [hx.1], hx.2⟩, oddExtFun_of_pos hx.1]
  have hint1 : IntervalIntegrable (fun y : ℝ ↦ -(F (-y) * (f y : ℂ))) volume 0 1 :=
    (hf_int.continuousOn_mul (hFc.comp continuous_neg).continuousOn).neg
  have hint2 : IntervalIntegrable (fun y : ℝ ↦ F y * (f y : ℂ)) volume 0 1 :=
    hf_int.continuousOn_mul hFc.continuousOn
  rw [hleft, hright, ← intervalIntegral.integral_add hint1 hint2]
  have hcomb (y : ℝ) : -(F (-y) * (f y : ℂ)) + F y * (f y : ℂ) =
      -2 * Complex.I * ((f y * Real.sin ((n : ℝ) * Real.pi * y) : ℝ) : ℂ) := by
    rw [show -(F (-y) * (f y : ℂ)) + F y * (f y : ℂ) = (F y - F (-y)) * (f y : ℂ) by ring,
      fourier_sub_neg_two n y, Complex.ofReal_mul]; ring
  simp_rw [hcomb]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, Complex.real_smul]
  push_cast; ring

private lemma sum_Icc_neg_eq_zero_add_range {M : Type*} [AddCommMonoid M] (H : ℤ → M) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), H k =
      H 0 + ∑ m ∈ Finset.range N, (H ((m : ℤ) + 1) + H (-((m : ℤ) + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hset : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) :=
      by ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Finset.sum_range_succ]
    push_cast; abel

private lemma circlePartialSum_oddCircleLift_coe {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp ℝ q unitIooMeasure) (N : ℕ) (t : ℝ) :
    AddCircle.circlePartialSum N (oddCircleLift f) (t : AddCircle (2 : ℝ)) =
      ((∑ m ∈ Finset.range N, sineCoordCLM q m.succPNat f * sineMode m.succPNat t : ℝ) : ℂ) := by
  rw [AddCircle.circlePartialSum_apply, sum_Icc_neg_eq_zero_add_range,
    show fourier (0 : ℤ) (t : AddCircle (2 : ℝ)) • fourierCoeff (oddCircleLift f) 0 = 0 by
      rw [fourierCoeff_oddCircleLift]; simp,
    zero_add, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  set j : ℕ+ := m.succPNat
  have hj_real : ((j : ℤ) : ℝ) = (j : ℝ) := Int.cast_natCast (j : ℕ)
  rw [show ((m : ℤ) + 1) = (j : ℤ) by simp [j, Nat.succPNat_coe],
    smul_eq_mul, smul_eq_mul, fourierCoeff_oddCircleLift, fourierCoeff_oddCircleLift]
  have hc_pos : ∫ y in (0 : ℝ)..1, f y * Real.sin (((j : ℤ) : ℝ) * Real.pi * y) =
      sineCoordCLM q j f / Real.sqrt 2 := by
    rw [hj_real]
    have h1 : sineCoordCLM q j f =
        Real.sqrt 2 * ∫ y in (0 : ℝ)..1, f y * Real.sin ((j : ℝ) * Real.pi * y) := by
      change ∫ y, f y * sineMode j y ∂unitIooMeasure = _
      rw [intervalIntegral_eq_integral_unitIoo, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only; rw [sineMode_apply]; ring)
    rw [h1, mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hc_neg : ∫ y in (0 : ℝ)..1, f y * Real.sin (((-(j : ℤ) : ℤ) : ℝ) * Real.pi * y) =
      -(sineCoordCLM q j f / Real.sqrt 2) := by
    have hns (y : ℝ) : f y * Real.sin (((-(j : ℤ) : ℤ) : ℝ) * Real.pi * y) =
        -(f y * Real.sin (((j : ℤ) : ℝ) * Real.pi * y)) := by
      rw [Int.cast_neg, neg_mul, neg_mul, Real.sin_neg, mul_neg]
    simp_rw [hns]; rw [intervalIntegral.integral_neg, hc_pos]
  have hf_diff : (fourier (j : ℤ) (t : AddCircle (2 : ℝ)) : ℂ) -
      fourier (-(j : ℤ)) (t : AddCircle (2 : ℝ)) =
      2 * Complex.I * (Real.sin ((j : ℝ) * Real.pi * t) : ℂ) := by
    have h := fourier_sub_neg_two (-(j : ℤ)) t
    have hf_neg_t : fourier (-(j : ℤ)) (t : AddCircle (2 : ℝ)) =
        fourier (j : ℤ) ((-t : ℝ) : AddCircle (2 : ℝ)) := by
      rw [fourier_coe_apply, fourier_coe_apply]; congr 1; push_cast; ring
    have hsn : Real.sin (((-(j : ℤ) : ℤ) : ℝ) * Real.pi * t) =
        -Real.sin ((j : ℝ) * Real.pi * t) := by
      rw [Int.cast_neg, hj_real, neg_mul, neg_mul, Real.sin_neg]
    rw [neg_neg, ← hf_neg_t, hsn, Complex.ofReal_neg] at h
    linear_combination h
  rw [hc_pos, hc_neg, show
      (fourier (j : ℤ) (t : AddCircle (2 : ℝ)) *
          (-Complex.I * ((sineCoordCLM q j f / Real.sqrt 2 : ℝ) : ℂ)) +
        fourier (-(j : ℤ)) (t : AddCircle (2 : ℝ)) *
          (-Complex.I * ((-(sineCoordCLM q j f / Real.sqrt 2) : ℝ) : ℂ))) =
      (-Complex.I * ((sineCoordCLM q j f / Real.sqrt 2 : ℝ) : ℂ)) *
        (fourier (j : ℤ) (t : AddCircle (2 : ℝ)) -
          fourier (-(j : ℤ)) (t : AddCircle (2 : ℝ))) by push_cast; ring,
    hf_diff, sineMode_apply, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul]
  have hs2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  field_simp [hs2_ne]
  linear_combination (-(sineCoordCLM q j f : ℂ) * (Real.sin ((j : ℝ) * Real.pi * t) : ℂ) * 2) *
      Complex.I_sq -
    (sineCoordCLM q j f : ℂ) * (Real.sin ((j : ℝ) * Real.pi * t) : ℂ) * hs2

/-- Schauder basis $(e_j)_{j \in \mathbb{N}^+}$ of $L^q(0, 1)$ for $1 < q < \infty$. -/
def sineSchauderBasis (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    SchauderBasis ℝ (Lp ℝ q unitIooMeasure) where
  basis n := sineModeLp q n.succPNat
  coord n := sineCoordCLM q n.succPNat
  ortho i j := by
    rw [sineCoordCLM_sineModeLp]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  expansion f := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff,
      Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hch := AddCircle.carleson_hunt_tendsto_eLpNorm_circlePartialSum
      (T := (2 : ℝ)) hq hq_top (memLp_oddCircleLift f)
    let c : ℝ≥0∞ := (ENNReal.ofReal 2) ^ (1 / q).toReal
    have hc_ne_top : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    have hlim : Tendsto (fun N : ℕ ↦
        c * eLpNorm (fun z ↦ AddCircle.circlePartialSum N (oddCircleLift f) z -
          oddCircleLift f z) q (AddCircle.haarAddCircle (T := (2 : ℝ)))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hch (Or.inr hc_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ bot_le) fun N ↦ ?_
    dsimp only [Function.comp_apply]
    let G : AddCircle (2 : ℝ) → ℂ := fun z ↦
      AddCircle.circlePartialSum N (oddCircleLift f) z - oddCircleLift f z
    have hG_sm : StronglyMeasurable G :=
      (AddCircle.continuous_circlePartialSum N (oddCircleLift f)).stronglyMeasurable.sub
        (stronglyMeasurable_oddCircleLift (Lp.stronglyMeasurable f))
    have hae_norm :
        eLpNorm (⇑(∑ m ∈ Finset.range N,
            sineCoordCLM q m.succPNat f • sineModeLp q m.succPNat) - ⇑f) q unitIooMeasure =
        eLpNorm (G ∘ QuotientAddGroup.mk) q unitIooMeasure := by
      refine eLpNorm_congr_norm_ae
        ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable f))
        (hG_sm.comp_measurable (AddCircle.continuous_mk' _).measurable).aestronglyMeasurable ?_
      filter_upwards [coeFn_finset_sum_smul_sineModeLp q
          (fun m : ℕ ↦ sineCoordCLM q m.succPNat f) Nat.succPNat (Finset.range N),
        ae_restrict_mem measurableSet_Ioo] with t hproj ht
      rw [Pi.sub_apply, hproj, Function.comp_apply]
      have hlift : oddCircleLift f (t : AddCircle (2 : ℝ)) = (f t : ℂ) := by
        rw [oddCircleLift_coe ⟨by linarith [ht.1], ht.2.le⟩, oddExtFun_of_pos ht.1]
      simp only [G, circlePartialSum_oddCircleLift_coe, hlift, ← Complex.ofReal_sub,
        Complex.norm_real]
    rw [hae_norm, ← show eLpNorm (G ∘ QuotientAddGroup.mk) q
          (volume.restrict (Ioc (-1 : ℝ) (-1 + 2))) =
        c * eLpNorm G q (AddCircle.haarAddCircle (T := (2 : ℝ))) by
      rw [eLpNorm_comp_measurePreserving hG_sm.aestronglyMeasurable
          (AddCircle.measurePreserving_mk (2 : ℝ) (-1 : ℝ)),
        AddCircle.volume_eq_smul_haarAddCircle (T := (2 : ℝ)),
        eLpNorm_smul_measure_of_ne_zero (by norm_num : ENNReal.ofReal 2 ≠ 0), smul_eq_mul],
      unitIooMeasure_def]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono
      (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc (by norm_num) (by norm_num))) le_rfl)

/-- Underlying sequence of `sineSchauderBasis`. -/
theorem coe_sineSchauderBasis (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    ⇑(sineSchauderBasis q hq hq_top) = fun n : ℕ ↦ sineModeLp q n.succPNat := by rfl

/-- Basis vectors of `sineSchauderBasis` are `sineModeLp q n.succPNat`. -/
@[simp]
theorem sineSchauderBasis_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞)
    (n : ℕ) : sineSchauderBasis q hq hq_top n = sineModeLp q n.succPNat := by rfl

/-- The normalized sine family $(e_j)_{j \in \mathbb{N}^+}$ forms a Schauder sequence in
$L^q(0, 1)$ for every $1 < q < \infty$. -/
theorem isSchauderSeqPNat_sineModeLp {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    IsSchauderSeqPNat ℝ (sineModeLp q) :=
  isSchauderSeqPNat_iff.mpr (SchauderBasis.isSchauderSeq (sineSchauderBasis q hq hq_top))

end SineSchauderBasis

/-! ### 3. Odd-Periodic Dilation Isometries and the Synthesis Operator $T$ -/

section OddDilationAndSynthesis

/-- The $1$-dimensional triangle folding map $\sigma(s) = 1 - |1 - 2\{s/2\}|$ mapping
$\mathbb{R}$ onto $[0, 1]$. -/
def fold1D (s : ℝ) : ℝ := 1 - |1 - 2 * Int.fract (s / 2)|

/-- Definitional equation for `fold1D`. -/
theorem fold1D_def : fold1D = fun s : ℝ ↦ 1 - |1 - 2 * Int.fract (s / 2)| := by rfl

/-- Pointwise evaluation of `fold1D`. -/
@[simp, grind =]
theorem fold1D_apply (s : ℝ) : fold1D s = 1 - |1 - 2 * Int.fract (s / 2)| := by rfl

private lemma fold1D_eq_sub_calC (s : ℝ) : fold1D s = (1 - calC (s / 2)) / 2 := by
  rw [fold1D_apply, calC_apply,
    show 1 - 2 * Int.fract (s / 2) = (2 : ℝ) * (1 / 2 - Int.fract (s / 2)) by ring,
    abs_mul, abs_of_pos two_pos, abs_sub_comm]; ring

/-- `fold1D s` takes values in $[0, 1]$ for all $s \in \mathbb{R}$. -/
theorem fold1D_mem_Icc (s : ℝ) : fold1D s ∈ Set.Icc (0 : ℝ) 1 := by
  rw [fold1D_eq_sub_calC]
  have hc := abs_le.mp (abs_calC_le_one (s / 2)); exact ⟨by linarith, by linarith⟩

/-- Continuity of `fold1D` on $\mathbb{R}$. -/
theorem continuous_fold1D : Continuous fold1D := by
  rw [show fold1D = fun s : ℝ ↦ (1 - calC (s / 2)) / 2 from funext fold1D_eq_sub_calC]
  exact (continuous_const.sub (continuous_calC.comp (continuous_id.div_const 2))).div_const 2

private lemma fold1D_eq_on_nat_Icc {k : ℕ} {s : ℝ} (hs : s ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    fold1D s = if Even k then s - (k : ℝ) else ((k : ℝ) + 1) - s := by
  rw [fold1D_eq_sub_calC]
  have hc (n : ℕ) : calC (s / 2) = calC (s / 2 - (n : ℝ)) := by
    conv_lhs => rw [show s / 2 = (s / 2 - (n : ℝ)) + ((n : ℤ) : ℝ) by push_cast; ring,
      calC_periodic (n : ℤ)]
  split_ifs with hk
  · obtain ⟨n, rfl⟩ := hk
    rw [hc n, calC_eq_Icc ⟨by push_cast at hs; linarith [hs.1],
      by push_cast at hs; linarith [hs.2]⟩, abs_of_nonpos (by push_cast at hs; linarith [hs.2])]
    push_cast; ring
  · obtain ⟨n, rfl⟩ := Nat.not_even_iff_odd.mp hk
    rw [hc n, calC_eq_Icc ⟨by push_cast at hs; linarith [hs.1],
      by push_cast at hs; linarith [hs.2]⟩, abs_of_nonneg (by push_cast at hs; linarith [hs.1])]
    push_cast; ring

/-- Any odd $2$-periodic function $F : \mathbb{R} \to \mathbb{R}$ is recovered from its values
on $[0, 1]$ via $(-1)^{\lfloor s \rfloor} F(\sigma(s)) = F(s)$. -/
theorem odd_periodic_two_fold1D {F : ℝ → ℝ}
    (hodd : ∀ s : ℝ, F (-s) = -F s)
    (hper : ∀ (k : ℤ) (s : ℝ), F (s + 2 * k) = F s) (s : ℝ) :
    (-1 : ℝ) ^ ⌊s⌋ * F (fold1D s) = F s := by
  let k : ℤ := ⌊s⌋
  have hfr0 := Int.fract_nonneg s; have hfr1 := Int.fract_lt_one s
  rcases Int.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
  · have hk_real : (k : ℝ) = 2 * (n : ℝ) := by exact_mod_cast (by omega : k = 2 * n)
    have hs_eq : s / 2 = Int.fract s / 2 + (n : ℝ) := by linarith [Int.floor_add_fract s]
    rw [show (-1 : ℝ) ^ k = 1 by
        rw [show k = 2 * n by omega, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow],
      one_mul, show fold1D s = Int.fract s by
        rw [fold1D_apply, hs_eq, Int.fract_add_intCast,
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, abs_of_nonneg (by linarith)]; ring]
    conv_rhs => rw [show s = Int.fract s + 2 * (n : ℝ) by linarith, hper n]
  · have hk_real : (k : ℝ) = 2 * (n : ℝ) + 1 := by exact_mod_cast (by omega : k = 2 * n + 1)
    have hs_eq : s / 2 = (Int.fract s + 1) / 2 + (n : ℝ) := by linarith [Int.floor_add_fract s]
    rw [show (-1 : ℝ) ^ k = -1 by
        rw [show k = 2 * n + 1 by omega, zpow_add₀ (by norm_num), zpow_mul,
          show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one, one_mul],
      neg_one_mul, show fold1D s = 1 - Int.fract s by
        rw [fold1D_apply, hs_eq, Int.fract_add_intCast,
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, abs_of_nonpos (by linarith)]; ring,
      ← hodd]
    conv_rhs =>
      rw [show s = -(1 - Int.fract s) + 2 * ((n + 1 : ℤ) : ℝ) by push_cast; linarith,
        hper (n + 1)]

private lemma volume_preimage_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    volume ((fun t : ℝ ↦ a * t + b) ⁻¹' E) = ENNReal.ofReal |a⁻¹| * volume E := by
  have hm_shift : MeasurableSet ((fun y : ℝ ↦ y + b) ⁻¹' E) := (measurable_id.add_const b) hE
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ ((fun y : ℝ ↦ y + b) ⁻¹' E))
    (Real.map_volume_mul_left ha)
  rw [Measure.map_apply (by fun_prop) hm_shift] at hmap
  simp only [smul_apply, smul_eq_mul] at hmap
  exact hmap.trans (by rw [measure_preimage_add_right])

/-- The dilated triangle fold $t \mapsto \sigma(m t)$ preserves Lebesgue measure on $(0, 1)$
for every $m \in \mathbb{N}^+$. -/
theorem measurePreserving_fold1D_mul (m : ℕ+) :
    MeasurePreserving (fun t : ℝ ↦ fold1D ((m : ℝ) * t)) unitIooMeasure unitIooMeasure := by
  let φ : ℝ → ℝ := fun t ↦ fold1D ((m : ℝ) * t)
  have hφ_meas : Measurable φ :=
    (continuous_fold1D.comp (continuous_const.mul continuous_id)).measurable
  refine ⟨hφ_meas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hφ_meas hs, unitIooMeasure_def,
    Measure.restrict_apply (hφ_meas hs), Measure.restrict_apply hs]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  let J : ℕ → Set ℝ := fun k ↦ Ioo ((k : ℝ) / (m : ℝ)) (((k : ℝ) + 1) / (m : ℝ))
  let U : Set ℝ := ⋃ k ∈ Finset.range (m : ℕ), J k
  have hU_sub : U ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ by
    simp only [U, mem_iUnion, Finset.mem_range] at ht
    obtain ⟨k, hk, htJ⟩ := ht
    exact ⟨(div_nonneg (Nat.cast_nonneg k) hm_pos.le).trans_lt htJ.1,
      htJ.2.trans_le ((div_le_one hm_pos).mpr (by exact_mod_cast hk))⟩
  have hdiff_sub : Ioo (0 : ℝ) 1 \ U ⊆
      ((Finset.range ((m : ℕ) + 1)).image fun k : ℕ ↦ (k : ℝ) / (m : ℝ)) := by
    intro t ⟨htI, htU⟩
    simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_range]
    let k : ℕ := ⌊(m : ℝ) * t⌋.toNat
    have hfl_nn : 0 ≤ ⌊(m : ℝ) * t⌋ := Int.floor_nonneg.mpr (mul_pos hm_pos htI.1).le
    have hfl_lt : ⌊(m : ℝ) * t⌋ < (m : ℤ) :=
      Int.floor_lt.mpr (by exact_mod_cast (by simpa using mul_lt_mul_of_pos_left htI.2 hm_pos))
    have hk_lt_m : k < (m : ℕ) := by simp only [k]; omega
    have hk_cast : (k : ℝ) = (⌊(m : ℝ) * t⌋ : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hfl_nn : (k : ℤ) = ⌊(m : ℝ) * t⌋)
    have hk_le_mt : (k : ℝ) ≤ (m : ℝ) * t := hk_cast ▸ Int.floor_le _
    have hmt_lt_succ : (m : ℝ) * t < (k : ℝ) + 1 := hk_cast ▸ Int.lt_floor_add_one _
    rcases hk_le_mt.eq_or_lt with heq | hgt
    · exact ⟨k, by omega, by rw [heq, mul_div_cancel_left₀ _ hm_ne]⟩
    · exact (htU <| by simp only [U, mem_iUnion, Finset.mem_range]; exact ⟨k, hk_lt_m,
        (div_lt_iff₀ hm_pos).mpr (by linarith), (lt_div_iff₀ hm_pos).mpr (by linarith)⟩).elim
  have hsub_diff : (φ ⁻¹' s ∩ Ioo (0 : ℝ) 1) \ (φ ⁻¹' s ∩ U) ⊆ Ioo (0 : ℝ) 1 \ U :=
    fun t ⟨ht1, ht2⟩ ↦ ⟨ht1.2, fun h ↦ ht2 ⟨ht1.1, h⟩⟩
  have hdiff_zero : volume ((φ ⁻¹' s ∩ Ioo (0 : ℝ) 1) \ (φ ⁻¹' s ∩ U)) = 0 :=
    measure_mono_null (hsub_diff.trans hdiff_sub) ((Finset.finite_toSet _).measure_zero volume)
  have hunion_eq : volume (φ ⁻¹' s ∩ Ioo (0 : ℝ) 1) = volume (φ ⁻¹' s ∩ U) :=
    (measure_eq_measure_of_null_sdiff (inter_subset_inter_right _ hU_sub) hdiff_zero).symm
  have hdisj : (Finset.range (m : ℕ) : Set ℕ).PairwiseDisjoint (fun k ↦ φ ⁻¹' s ∩ J k) :=
    fun i _ j _ hij ↦ Disjoint.mono inter_subset_right inter_subset_right <|
      Set.disjoint_left.mpr fun t hti htj ↦ by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · linarith [hti.2, htj.1, div_le_div_of_nonneg_right
            (show (i : ℝ) + 1 ≤ (j : ℝ) by exact_mod_cast hlt) hm_pos.le]
        · exact hij rfl
        · linarith [htj.2, hti.1, div_le_div_of_nonneg_right
            (show (j : ℝ) + 1 ≤ (i : ℝ) by exact_mod_cast hgt) hm_pos.le]
  rw [hunion_eq, show φ ⁻¹' s ∩ U = ⋃ k ∈ Finset.range (m : ℕ), (φ ⁻¹' s ∩ J k) by
      simp only [U, inter_iUnion],
    measure_biUnion_finset hdisj fun k _ ↦ (hφ_meas hs).inter measurableSet_Ioo]
  have hpiece : ∀ k ∈ Finset.range (m : ℕ),
      volume (φ ⁻¹' s ∩ J k) = ENNReal.ofReal (m : ℝ)⁻¹ * volume (s ∩ Ioo (0 : ℝ) 1) := by
    intro k _
    have hE_meas : MeasurableSet (s ∩ Ioo (0 : ℝ) 1) := hs.inter measurableSet_Ioo
    have hJ_Icc {t : ℝ} (ht : t ∈ J k) : (m : ℝ) * t ∈ Icc (k : ℝ) ((k : ℝ) + 1) := by
      simp only [J, mem_Ioo, div_lt_iff₀ hm_pos, lt_div_iff₀ hm_pos] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    by_cases hk : Even k
    · have hb (t : ℝ) : t ∈ J k ↔ (m : ℝ) * t + -(k : ℝ) ∈ Ioo (0 : ℝ) 1 := by
        simp only [J, mem_Ioo, div_lt_iff₀ hm_pos, lt_div_iff₀ hm_pos]
        exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
          fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
      have hset_eq : φ ⁻¹' s ∩ J k =
          (fun t : ℝ ↦ (m : ℝ) * t + -(k : ℝ)) ⁻¹' (s ∩ Ioo (0 : ℝ) 1) := by
        ext t; simp only [mem_inter_iff, mem_preimage]
        refine ⟨fun ⟨hts, htJ⟩ ↦ ?_, fun ⟨hts, htB⟩ ↦ ?_⟩
        · have hφt : φ t = (m : ℝ) * t + -(k : ℝ) := by
            simp only [φ, fold1D_eq_on_nat_Icc (hJ_Icc htJ),
              ite_eq_left_iff.mpr fun h ↦ (h hk).elim]; ring
          exact ⟨hφt ▸ hts, (hb t).mp htJ⟩
        · have htJ := (hb t).mpr htB
          have hφt : φ t = (m : ℝ) * t + -(k : ℝ) := by
            simp only [φ, fold1D_eq_on_nat_Icc (hJ_Icc htJ),
              ite_eq_left_iff.mpr fun h ↦ (h hk).elim]; ring
          exact ⟨hφt.symm ▸ hts, htJ⟩
      rw [hset_eq, volume_preimage_affine hm_ne (-(k : ℝ)) hE_meas,
        abs_of_pos (inv_pos.mpr hm_pos)]
    · have hb (t : ℝ) : t ∈ J k ↔ -(m : ℝ) * t + ((k : ℝ) + 1) ∈ Ioo (0 : ℝ) 1 := by
        simp only [J, mem_Ioo, div_lt_iff₀ hm_pos, lt_div_iff₀ hm_pos]
        exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
          fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
      have hset_eq : φ ⁻¹' s ∩ J k =
          (fun t : ℝ ↦ -(m : ℝ) * t + ((k : ℝ) + 1)) ⁻¹' (s ∩ Ioo (0 : ℝ) 1) := by
        ext t; simp only [mem_inter_iff, mem_preimage]
        refine ⟨fun ⟨hts, htJ⟩ ↦ ?_, fun ⟨hts, htB⟩ ↦ ?_⟩
        · have hφt : φ t = -(m : ℝ) * t + ((k : ℝ) + 1) := by
            simp only [φ, fold1D_eq_on_nat_Icc (hJ_Icc htJ),
              ite_eq_right_iff.mpr fun h ↦ (hk h).elim]; ring
          exact ⟨hφt ▸ hts, (hb t).mp htJ⟩
        · have htJ := (hb t).mpr htB
          have hφt : φ t = -(m : ℝ) * t + ((k : ℝ) + 1) := by
            simp only [φ, fold1D_eq_on_nat_Icc (hJ_Icc htJ),
              ite_eq_right_iff.mpr fun h ↦ (hk h).elim]; ring
          exact ⟨hφt.symm ▸ hts, htJ⟩
      rw [hset_eq, volume_preimage_affine (neg_ne_zero.mpr hm_ne) ((k : ℝ) + 1) hE_meas,
        inv_neg, abs_neg, abs_of_pos (inv_pos.mpr hm_pos)]
  rw [Finset.sum_congr rfl hpiece, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hm_ne,
    ENNReal.ofReal_one, one_mul]

private lemma measurable_floor_real : Measurable (Int.floor : ℝ → ℤ) :=
  measurable_to_countable' fun k ↦ by
    rw [show (Int.floor : ℝ → ℤ) ⁻¹' {k} = Ico (k : ℝ) ((k : ℝ) + 1) by ext x; simp]
    exact measurableSet_Ico

private def dilateSign (m : ℕ+) (t : ℝ) : ℝ := (-1 : ℝ) ^ ⌊(m : ℝ) * t⌋

private lemma measurable_dilateSign (m : ℕ+) : Measurable (dilateSign m) :=
  (measurable_of_countable _).comp
    (measurable_floor_real.comp (measurable_const.mul measurable_id))

private lemma abs_dilateSign (m : ℕ+) (t : ℝ) : |dilateSign m t| = 1 := by
  simp [dilateSign, abs_zpow]

private lemma memLp_dilateSign_mul {q : ℝ≥0∞} (m : ℕ+) (g : Lp ℝ q unitIooMeasure) :
    MemLp (fun t : ℝ ↦ dilateSign m t * g t) q unitIooMeasure := by
  rw [MemLp]
  have hsm : AEStronglyMeasurable (fun t : ℝ ↦ dilateSign m t * g t) unitIooMeasure :=
    (measurable_dilateSign m).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  rw [eLpNorm_congr_norm_ae hsm (Lp.aestronglyMeasurable g)
    (Eventually.of_forall fun t ↦ by simp [abs_dilateSign])]
  exact Lp.eLpNorm_lt_top g

private def mulDilateSignLI (q : ℝ≥0∞) [Fact (1 ≤ q)] (m : ℕ+) :
    Lp ℝ q unitIooMeasure →ₗᵢ[ℝ] Lp ℝ q unitIooMeasure where
  toFun g := (memLp_dilateSign_mul m g).toLp (fun t ↦ dilateSign m t * g t)
  map_add' f g := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_dilateSign_mul m (f + g)),
      Lp.coeFn_add ((memLp_dilateSign_mul m f).toLp _) ((memLp_dilateSign_mul m g).toLp _),
      MemLp.coeFn_toLp (memLp_dilateSign_mul m f), MemLp.coeFn_toLp (memLp_dilateSign_mul m g),
      Lp.coeFn_add f g] with t hfg hadd hf hg hfg0
    rw [hfg, hadd, Pi.add_apply, hf, hg, hfg0, Pi.add_apply, mul_add]
  map_smul' c f := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_dilateSign_mul m (c • f)),
      Lp.coeFn_smul c ((memLp_dilateSign_mul m f).toLp _),
      MemLp.coeFn_toLp (memLp_dilateSign_mul m f), Lp.coeFn_smul c f] with t hcf hsmul hf hcf0
    rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, smul_eq_mul, hf, hcf0, Pi.smul_apply,
      smul_eq_mul]; ring
  norm_map' g := by
    change ‖(memLp_dilateSign_mul m g).toLp (fun t ↦ dilateSign m t * g t)‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
    exact eLpNorm_congr_norm_ae
      ((measurable_dilateSign m).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
      (Lp.aestronglyMeasurable g) (Eventually.of_forall fun t ↦ by simp [abs_dilateSign])

/-- Linear isometry on $L^q(0, 1)$ sending $g$ to the dilated odd-periodic extension
$t \mapsto (-1)^{\lfloor m t \rfloor} g(\sigma(m t))$. -/
def oddDilate1D (q : ℝ≥0∞) [Fact (1 ≤ q)] (m : ℕ+) :
    Lp ℝ q unitIooMeasure →ₗᵢ[ℝ] Lp ℝ q unitIooMeasure :=
  (mulDilateSignLI q m).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (fun t : ℝ ↦ fold1D ((m : ℝ) * t))
      (measurePreserving_fold1D_mul m))

/-- Almost-everywhere pointwise formula for `oddDilate1D q m g`. -/
theorem coeFn_oddDilate1D (q : ℝ≥0∞) [Fact (1 ≤ q)] (m : ℕ+) (g : Lp ℝ q unitIooMeasure) :
    ⇑(oddDilate1D q m g) =ᵐ[unitIooMeasure]
      fun t : ℝ ↦ (-1 : ℝ) ^ ⌊(m : ℝ) * t⌋ * g (fold1D ((m : ℝ) * t)) := by
  let h := Lp.compMeasurePreserving (fun t : ℝ ↦ fold1D ((m : ℝ) * t))
    (measurePreserving_fold1D_mul m) g
  rw [show oddDilate1D q m g = mulDilateSignLI q m h from rfl]
  filter_upwards [MemLp.coeFn_toLp (memLp_dilateSign_mul m h),
    Lp.coeFn_compMeasurePreserving g (measurePreserving_fold1D_mul m)] with t ht1 ht2
  change ⇑((memLp_dilateSign_mul m h).toLp _) t = _
  rw [ht1, dilateSign, ht2, Function.comp_apply]

/-- At $m = 1$, `oddDilate1D q 1` is the identity linear isometry on $L^q(0, 1)$. -/
theorem oddDilate1D_one (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    oddDilate1D q 1 = LinearIsometry.id := by
  ext g : 1; refine Lp.ext ?_
  filter_upwards [coeFn_oddDilate1D q 1 g, ae_restrict_mem measurableSet_Ioo] with t ht htI
  have hfl : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using htI.1.le, by simpa using htI.2⟩
  rw [ht, PNat.one_coe, Nat.cast_one, one_mul, hfl, zpow_zero, one_mul,
    show fold1D t = t by
      simpa using fold1D_eq_on_nat_Icc (k := 0)
        ⟨by simpa using htI.1.le, by simpa using htI.2.le⟩,
    LinearIsometry.id_apply]

/-- Simp lemma for `oddDilate1D q 1` applied to a function. -/
@[simp]
theorem oddDilate1D_one_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] (g : Lp ℝ q unitIooMeasure) :
    oddDilate1D q 1 g = g := by rw [oddDilate1D_one, LinearIsometry.id_apply]

/-- Action of `oddDilate1D` on normalized sine modes: $e_j(m \cdot) = e_{j m}$. -/
theorem oddDilate1D_sineModeLp (q : ℝ≥0∞) [Fact (1 ≤ q)] (m j : ℕ+) :
    oddDilate1D q m (sineModeLp q j) = sineModeLp q (j * m) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_oddDilate1D q m (sineModeLp q j),
    (measurePreserving_fold1D_mul m).quasiMeasurePreserving.ae_eq_comp (coeFn_sineModeLp q j),
    coeFn_sineModeLp q (j * m)] with t hodd hsin hjm
  dsimp only [Function.comp_apply] at hsin
  rw [hodd, hsin, odd_periodic_two_fold1D (sineMode_neg j) (sineMode_periodic_two j),
    sineMode_dilate, hjm]

private lemma summable_norm_hatTransferOp_term (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Summable (fun m : ℕ+ ↦ ‖tau m • (oddDilate1D q m).toContinuousLinearMap‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (oddDilate1D q m).norm_toContinuousLinearMap_le)
    summable_abs_tau

private lemma summable_hatTransferOp_term (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Summable (fun m : ℕ+ ↦ tau m • (oddDilate1D q m).toContinuousLinearMap) :=
  .of_norm (summable_norm_hatTransferOp_term q)

/-- Bounded synthesis operator $T g = \sum_{m=1}^\infty \tau_m g(m \cdot)$ on $L^q(0, 1)$. -/
def hatTransferOp (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q unitIooMeasure →L[ℝ] Lp ℝ q unitIooMeasure :=
  ∑' m : ℕ+, tau m • (oddDilate1D q m).toContinuousLinearMap

/-- Definitional equation for `hatTransferOp`. -/
theorem hatTransferOp_def (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    hatTransferOp q = ∑' m : ℕ+, tau m • (oddDilate1D q m).toContinuousLinearMap := by rfl

/-- Operator norm bound $\|T\|_{L^q \to L^q} \le 1 / \sqrt{2}$. -/
theorem norm_hatTransferOp_le (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ‖hatTransferOp q‖ ≤ 1 / Real.sqrt 2 := by
  rw [hatTransferOp_def]
  have hns := summable_norm_hatTransferOp_term q
  refine (norm_tsum_le_tsum_norm hns).trans ((Summable.tsum_le_tsum (fun m ↦ ?_) hns
    summable_abs_tau).trans_eq tsum_abs_tau)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (oddDilate1D q m).norm_toContinuousLinearMap_le

/-- The synthesis operator $T$ maps every sine basis mode $e_j$ to the hat dilate $S_j$. -/
theorem hatTransferOp_sineModeLp (q : ℝ≥0∞) [Fact (1 ≤ q)] (j : ℕ+) :
    hatTransferOp q (sineModeLp q j) = hatDilateLp q j := by
  have hclm := (ContinuousLinearMap.apply ℝ (Lp ℝ q unitIooMeasure) (sineModeLp q j)).hasSum
    (summable_hatTransferOp_term q).hasSum
  have heval : HasSum (fun m : ℕ+ ↦ tau m • sineModeLp q (j * m))
      (hatTransferOp q (sineModeLp q j)) :=
    (hatTransferOp_def q ▸ hclm).congr_fun fun m ↦ by simp [oddDilate1D_sineModeLp]
  have hpt (t : ℝ) : HasSum (fun m : ℕ+ ↦ tau m * sineMode (j * m) t) (hatDilate j t) :=
    (hatDilate_apply j t ▸ hasSum_hatFun_sineMode ((j : ℝ) * t)).congr_fun fun m ↦ by
      rw [sineMode_dilate m j t, mul_comm m j]
  exact heval.unique (hatDilateLp_def q j ▸ hasSum_sineModeLp_of_pointwise q (fun m ↦ j * m)
    (continuous_hatDilate j) hpt)

private def hatTransferTailOp (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q unitIooMeasure →L[ℝ] Lp ℝ q unitIooMeasure :=
  -(∑' m : ℕ, tau (oddPNat (m + 1)) • (oddDilate1D q (oddPNat (m + 1))).toContinuousLinearMap)

private lemma hatTransferOp_eq_sub_tail (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    hatTransferOp q =
      tau 1 • (1 : Lp ℝ q unitIooMeasure →L[ℝ] Lp ℝ q unitIooMeasure) -
        hatTransferTailOp q := by
  have hodd : HasSum
      (fun m : ℕ ↦ tau (oddPNat m) • (oddDilate1D q (oddPNat m)).toContinuousLinearMap)
      (hatTransferOp q) :=
    (oddPNat_injective.hasSum_iff fun k hk ↦ by
      simp [tau_eq_zero_of_notMem_range_oddPNat hk]).mpr
      (hatTransferOp_def q ▸ (summable_hatTransferOp_term q).hasSum)
  have hsplit := hodd.summable.tsum_eq_zero_add
  have h0 : tau (oddPNat 0) • (oddDilate1D q (oddPNat 0)).toContinuousLinearMap =
      tau 1 • (1 : Lp ℝ q unitIooMeasure →L[ℝ] Lp ℝ q unitIooMeasure) := by
    rw [show oddPNat 0 = 1 from rfl, oddDilate1D_one]; rfl
  rw [hodd.tsum_eq, h0] at hsplit
  rw [hsplit, hatTransferTailOp, sub_neg_eq_add]

private lemma norm_hatTransferTailOp_le (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ‖hatTransferTailOp q‖ ≤
      (4 * Real.sqrt 2 / Real.pi ^ 2) * (Real.pi ^ 2 / 8 - 1) := by
  rw [hatTransferTailOp, norm_neg]
  have hinj : Function.Injective (fun m : ℕ ↦ oddPNat (m + 1)) :=
    fun a b h ↦ Nat.succ_injective (oddPNat_injective h)
  have hns := (summable_norm_hatTransferOp_term q).comp_injective hinj
  refine (norm_tsum_le_tsum_norm hns).trans ((Summable.tsum_le_tsum (fun m ↦ ?_) hns
    (summable_abs_tau.comp_injective hinj)).trans_eq tsum_abs_tau_tail)
  dsimp only [Function.comp_apply]
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (oddDilate1D q _).norm_toContinuousLinearMap_le

private lemma norm_hatTransferTailOp_lt_tau_one (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ‖hatTransferTailOp q‖ < tau 1 :=
  (norm_hatTransferTailOp_le q).trans_lt (tsum_abs_tau_tail ▸ tsum_abs_tau_tail_lt_tau_one)

/-- Continuous linear equivalence $T : L^q(0, 1) \simeq_L L^q(0, 1)$ constructed via
Neumann series perturbation around $\tau_1 \mathrm{Id}$. -/
def hatTransferCLE (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q unitIooMeasure ≃L[ℝ] Lp ℝ q unitIooMeasure :=
  neumannSubCLE (tau 1) tau_one_pos (hatTransferTailOp q) (norm_hatTransferTailOp_lt_tau_one q)

/-- Underlying continuous linear map of `hatTransferCLE q` equals `hatTransferOp q`. -/
theorem coe_hatTransferCLE (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    (hatTransferCLE q : Lp ℝ q unitIooMeasure →L[ℝ] Lp ℝ q unitIooMeasure) = hatTransferOp q :=
  (coe_neumannSubCLE (tau 1) tau_one_pos (hatTransferTailOp q)
    (norm_hatTransferTailOp_lt_tau_one q)).trans (hatTransferOp_eq_sub_tail q).symm

/-- Pointwise evaluation of `hatTransferCLE q` agrees with `hatTransferOp q`. -/
@[simp]
theorem hatTransferCLE_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] (g : Lp ℝ q unitIooMeasure) :
    hatTransferCLE q g = hatTransferOp q g :=
  congrArg (fun L : Lp ℝ q unitIooMeasure →L[ℝ] Lp ℝ q unitIooMeasure ↦ L g)
    (coe_hatTransferCLE q)

/-- Combined boundedness, mode-transfer, and invertibility properties of the synthesis operator
$T$ on $L^q(0, 1)$. -/
theorem lemma_2_2_6 (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ‖hatTransferOp q‖ ≤ 1 / Real.sqrt 2 ∧
    (∀ j : ℕ+, hatTransferOp q (sineModeLp q j) = hatDilateLp q j) ∧
    ∃ S : Lp ℝ q unitIooMeasure ≃L[ℝ] Lp ℝ q unitIooMeasure,
      (S : Lp ℝ q unitIooMeasure →L[ℝ] Lp ℝ q unitIooMeasure) = hatTransferOp q :=
  ⟨norm_hatTransferOp_le q, hatTransferOp_sineModeLp q, hatTransferCLE q, coe_hatTransferCLE q⟩

end OddDilationAndSynthesis

/-! ### 4. Univariate Hat Schauder Basis in $L^q(0, 1)$ -/

section HatSchauderBasis

/-- Schauder basis $(S_j)_{j \in \mathbb{N}^+}$ of $L^q(0, 1)$ for $1 < q < \infty$, obtained by
transporting `sineSchauderBasis` through `hatTransferCLE`. -/
def hatSchauderBasis (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    SchauderBasis ℝ (Lp ℝ q unitIooMeasure) :=
  schauderBasisMapCLE (sineSchauderBasis q hq hq_top) (hatTransferCLE q)

/-- Definitional equation for `hatSchauderBasis`. -/
theorem hatSchauderBasis_def (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    hatSchauderBasis q hq hq_top =
      schauderBasisMapCLE (sineSchauderBasis q hq hq_top) (hatTransferCLE q) := by rfl

/-- Basis vectors of `hatSchauderBasis` are `hatDilateLp q n.succPNat`. -/
@[simp]
theorem hatSchauderBasis_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞)
    (n : ℕ) : hatSchauderBasis q hq hq_top n = hatDilateLp q n.succPNat := by
  rw [hatSchauderBasis_def, schauderBasisMapCLE_apply, sineSchauderBasis_apply,
    hatTransferCLE_apply, hatTransferOp_sineModeLp]

/-- Underlying sequence of `hatSchauderBasis`. -/
theorem coe_hatSchauderBasis (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    ⇑(hatSchauderBasis q hq hq_top) = fun n : ℕ ↦ hatDilateLp q n.succPNat :=
  funext (hatSchauderBasis_apply q hq hq_top)

/-- $0$-based Schauder sequence property of $(S_{n+1})_{n \in \mathbb{N}}$ in $L^q(0, 1)$ for
$1 < q < \infty$. -/
theorem isSchauderSeq_hatDilateLp {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    IsSchauderSeq ℝ (fun n : ℕ ↦ hatDilateLp q n.succPNat) :=
  coe_hatSchauderBasis q hq hq_top ▸ SchauderBasis.isSchauderSeq (hatSchauderBasis q hq hq_top)

/-- For every $1 < q < \infty$, the hat dilate system $(S_j)_{j \in \mathbb{N}^+}$ forms a
Schauder basis of $L^q(0, 1)$. -/
theorem thm_8_0_7_6 {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    IsSchauderSeqPNat ℝ (hatDilateLp q) :=
  isSchauderSeqPNat_iff.mpr (isSchauderSeq_hatDilateLp hq hq_top)

end HatSchauderBasis

/-! ### 5. Univariate Hat Riesz Basis in $L^2(0, 1)$ -/

section HatRieszBasis

/-- Lower Riesz constant
$A = \left(\frac{4\sqrt{6}}{\pi^2}\left(2 - \frac{\pi^2}{8}\right)\right)^2$
for the normalized hat system $(\sqrt{3}\, S_j)_{j \in \mathbb{N}^+}$ in $L^2(0, 1)$. -/
def rieszLowerConst : ℝ := ((4 * Real.sqrt 6 / Real.pi ^ 2) * (2 - Real.pi ^ 2 / 8)) ^ 2

/-- Definitional equation for `rieszLowerConst`. -/
theorem rieszLowerConst_def :
    rieszLowerConst = ((4 * Real.sqrt 6 / Real.pi ^ 2) * (2 - Real.pi ^ 2 / 8)) ^ 2 := by rfl

private lemma rieszLowerConst_eq_rat_pi :
    rieszLowerConst = 96 * (2 / Real.pi ^ 2 - 1 / 8) ^ 2 := by
  rw [rieszLowerConst_def]
  calc ((4 * Real.sqrt 6 / Real.pi ^ 2) * (2 - Real.pi ^ 2 / 8)) ^ 2
      = 16 * (Real.sqrt 6 ^ 2) * ((2 - Real.pi ^ 2 / 8) / Real.pi ^ 2) ^ 2 := by ring
    _ = 96 * ((2 - Real.pi ^ 2 / 8) / Real.pi ^ 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; ring
    _ = 96 * (2 / Real.pi ^ 2 - 1 / 8) ^ 2 := by congr 2; field_simp [Real.pi_ne_zero]

/-- Sharp four-decimal enclosure $0.5787 < A < 0.5788$ for `rieszLowerConst`. -/
theorem rieszLowerConst_decimal_bounds :
    (5787 : ℝ) / 10000 < rieszLowerConst ∧ rieszLowerConst < (5788 : ℝ) / 10000 := by
  rw [rieszLowerConst_eq_rat_pi]
  have hgt := Real.pi_gt_d6; have hlt := Real.pi_lt_d6; have hpi_pos := Real.pi_pos
  have hdiv_gt : 2 / (3.141593 : ℝ) ^ 2 < 2 / Real.pi ^ 2 :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (sq_lt_sq' (by linarith) hlt)
  have hdiv_lt : 2 / Real.pi ^ 2 < 2 / (3.141592 : ℝ) ^ 2 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (sq_lt_sq' (by linarith) hgt)
  have hsub_lo : 0 < 2 / (3.141593 : ℝ) ^ 2 - 1 / 8 := by norm_num
  refine ⟨?_, ?_⟩
  · have hsq := sq_lt_sq' (a := 2 / (3.141593 : ℝ) ^ 2 - 1 / 8)
      (b := 2 / Real.pi ^ 2 - 1 / 8) (by linarith) (by linarith)
    linarith [show (5787 : ℝ) / 10000 < 96 * (2 / (3.141593 : ℝ) ^ 2 - 1 / 8) ^ 2 by norm_num]
  · have hsq := sq_lt_sq' (a := 2 / Real.pi ^ 2 - 1 / 8)
      (b := 2 / (3.141592 : ℝ) ^ 2 - 1 / 8) (by linarith) (by linarith)
    linarith [show 96 * (2 / (3.141592 : ℝ) ^ 2 - 1 / 8) ^ 2 < (5788 : ℝ) / 10000 by norm_num]

/-- Strict improvement $1/2 < A$ over the classical lower Riesz bound $1/2$. -/
theorem half_lt_rieszLowerConst : (1 / 2 : ℝ) < rieszLowerConst :=
  lt_trans (by norm_num) rieszLowerConst_decimal_bounds.1

/-- The normalized hat family $(\sqrt{3}\, S_j)_{j \in \mathbb{N}^+}$ forms a Riesz basis of
$L^2(0, 1)$ with Riesz constants `rieszLowerConst` and $3/2$. -/
theorem thm_Riesz_1 :
    InnerProductSpace.IsRieszBasis ℝ
      (fun j : ℕ+ ↦ Real.sqrt 3 • hatDilateLp 2 j) rieszLowerConst (3 / 2) := by
  let a : ℝ := Real.sqrt 3 * tau 1
  have ha : 0 < a := mul_pos (Real.sqrt_pos.mpr (by norm_num)) tau_one_pos
  let M : Lp ℝ 2 unitIooMeasure →L[ℝ] Lp ℝ 2 unitIooMeasure := Real.sqrt 3 • hatTransferTailOp 2
  have hM_norm : ‖M‖ = Real.sqrt 3 * ‖hatTransferTailOp 2‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3)]
  have hM : ‖M‖ < a := hM_norm ▸ mul_lt_mul_of_pos_left (norm_hatTransferTailOp_lt_tau_one 2)
    (Real.sqrt_pos.mpr (by norm_num))
  have hR_eq : (neumannSubCLE a ha M hM :
      Lp ℝ 2 unitIooMeasure →L[ℝ] Lp ℝ 2 unitIooMeasure) = Real.sqrt 3 • hatTransferOp 2 := by
    rw [coe_neumannSubCLE, hatTransferOp_eq_sub_tail 2, smul_sub]; simp [a, M, smul_smul]
  have hB : ‖(neumannSubCLE a ha M hM :
      Lp ℝ 2 unitIooMeasure →L[ℝ] Lp ℝ 2 unitIooMeasure)‖ ^ 2 ≤ 3 / 2 := by
    rw [hR_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3), mul_pow,
      Real.sq_sqrt (by norm_num)]
    have hT := (pow_le_pow_left₀ (norm_nonneg _) (norm_hatTransferOp_le 2) 2).trans_eq
      (by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)])
    linarith
  have hAB : (a - ‖M‖) ^ 2 ≤ 3 / 2 := by
    have he1 : ‖sineHilbertBasis 1‖ = 1 := by
      rw [sineHilbertBasis_apply]; exact orthonormal_sineModeLp.1 1
    have hlow := mul_norm_sq_le_neumannSubCLE a ha M hM (sineHilbertBasis 1)
    have hup : ‖neumannSubCLE a ha M hM (sineHilbertBasis 1)‖ ^ 2 ≤
        ‖(neumannSubCLE a ha M hM :
          Lp ℝ 2 unitIooMeasure →L[ℝ] Lp ℝ 2 unitIooMeasure)‖ ^ 2 * ‖sineHilbertBasis 1‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((neumannSubCLE a ha M hM :
          Lp ℝ 2 unitIooMeasure →L[ℝ] Lp ℝ 2 unitIooMeasure).le_opNorm _) 2
    rw [he1, one_pow, mul_one] at hlow hup
    exact hlow.trans (hup.trans hB)
  have hrb0 := isRieszBasis_of_hilbertBasis_neumannSub sineHilbertBasis a ha M hM hAB hB
  rw [show (fun j : ℕ+ ↦ neumannSubCLE a ha M hM (sineHilbertBasis j)) =
      fun j : ℕ+ ↦ Real.sqrt 3 • hatDilateLp 2 j by
    funext j
    simpa [sineHilbertBasis_apply, smul_apply, hatTransferOp_sineModeLp] using
      congrArg (fun L : Lp ℝ 2 unitIooMeasure →L[ℝ] Lp ℝ 2 unitIooMeasure ↦
        L (sineHilbertBasis j)) hR_eq] at hrb0
  have hs32 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have ha_sub : (4 * Real.sqrt 6 / Real.pi ^ 2) * (2 - Real.pi ^ 2 / 8) ≤ a - ‖M‖ := by
    have ha_val : a = 4 * Real.sqrt 6 / Real.pi ^ 2 := by
      simp only [a, tau_one]; rw [← hs32]; ring
    have hM_le : ‖M‖ ≤ (4 * Real.sqrt 6 / Real.pi ^ 2) * (Real.pi ^ 2 / 8 - 1) := by
      rw [hM_norm, ← hs32]
      calc Real.sqrt 3 * ‖hatTransferTailOp 2‖
          ≤ Real.sqrt 3 * ((4 * Real.sqrt 2 / Real.pi ^ 2) * (Real.pi ^ 2 / 8 - 1)) :=
            mul_le_mul_of_nonneg_left (norm_hatTransferTailOp_le 2) (Real.sqrt_nonneg 3)
        _ = (4 * (Real.sqrt 3 * Real.sqrt 2) / Real.pi ^ 2) * (Real.pi ^ 2 / 8 - 1) := by ring
    linarith
  have hA_le : rieszLowerConst ≤ (a - ‖M‖) ^ 2 := by
    rw [rieszLowerConst_def]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity)
      (by nlinarith [Real.pi_lt_four, Real.pi_pos])) ha_sub 2
  exact isRieszBasis_mono hrb0 (lt_trans (by norm_num) half_lt_rieszLowerConst) hA_le le_rfl

end HatRieszBasis

end Papers.arxiv_2511_23179
