module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Lebowitz-Lockard, "On a theorem of
   Erdős and Loxton", arXiv:2504.03446v1, https://arxiv.org/abs/2504.03446v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.Kalmar.Constant

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Convex Tail Quadrature and Rational Power Splitting Helpers

Provides convex trapezoid and midpoint tail bounds for $\zeta(s)$ and $-\zeta'(s)$ ($s > 1$),
antitonicity of $-\zeta'(s)$ on $(1, \infty)$, rational power-bound checks, exponential-linear
splitting estimates for $x^{-(p + \delta)}$, and rational upper bounds on $\log 7$ and $\log 11$,
supporting the certified Section 1 bounds for *On a theorem of Erdős and Loxton*
(`arXiv:2504.03446v1`).
-/

public section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2504_03446

/-! ### 1. Rational power helpers and exponential-linear splitting -/

/-- Rational lower-bound check for `x ^ (-p / q)`. -/
theorem le_rpow_neg_div {x r : ℝ} (p q : ℕ) (h : r ^ q * x ^ p ≤ 1)
    (hx : 0 < x := by norm_num) (hr : 0 ≤ r := by norm_num) (hq : q ≠ 0 := by decide) :
    r ≤ x ^ (-((p : ℝ) / q)) := by
  rw [← pow_le_pow_iff_left₀ hr (Real.rpow_nonneg hx.le _) hq, ← Real.rpow_mul_natCast hx.le,
    neg_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq), Real.rpow_neg hx.le, Real.rpow_natCast,
    ← one_div, le_div_iff₀ (pow_pos hx p)]
  exact h

/-- Rational upper-bound check for `x ^ (-p / q)`. -/
theorem rpow_neg_div_le {x r : ℝ} (p q : ℕ) (h : 1 ≤ r ^ q * x ^ p)
    (hx : 0 < x := by norm_num) (hr : 0 ≤ r := by norm_num) (hq : q ≠ 0 := by decide) :
    x ^ (-((p : ℝ) / q)) ≤ r := by
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hx.le _) hr hq, ← Real.rpow_mul_natCast hx.le,
    neg_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq), Real.rpow_neg hx.le, Real.rpow_natCast,
    ← one_div, div_le_iff₀ (pow_pos hx p)]
  exact h

/-- Multiplicative combination of rational lower bounds for `(-s)` powers. -/
theorem le_rpow_neg_mul {s : ℝ} {a b : ℕ} {ra rb : ℝ}
    (hra : ra ≤ (a : ℝ) ^ (-s)) (hrb : rb ≤ (b : ℝ) ^ (-s)) (hrb0 : 0 ≤ rb := by norm_num) :
    ra * rb ≤ ((a * b : ℕ) : ℝ) ^ (-s) := by
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact mul_le_mul hra hrb hrb0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Multiplicative combination of rational upper bounds for `(-s)` powers. -/
theorem rpow_neg_mul_le {s : ℝ} {a b : ℕ} {ra rb : ℝ}
    (hra : (a : ℝ) ^ (-s) ≤ ra) (hrb : (b : ℝ) ^ (-s) ≤ rb) (hra0 : 0 ≤ ra := by norm_num) :
    ((a * b : ℕ) : ℝ) ^ (-s) ≤ ra * rb := by
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact mul_le_mul hra hrb (Real.rpow_nonneg (Nat.cast_nonneg _) _) hra0

/-- Linear lower bound for `x ^ (-(121 / 70 + δ))` via `exp (-u) ≥ 1 - u`. -/
theorem rpow_neg_split_lower {x δ : ℝ} (hx : 0 < x) :
    x ^ (-(121 / 70 : ℝ)) * (1 - δ * Real.log x) ≤ x ^ (-((121 / 70 : ℝ) + δ)) := by
  have heq : x ^ (-((121 / 70 : ℝ) + δ)) =
      x ^ (-(121 / 70 : ℝ)) * Real.exp (-(δ * Real.log x)) := by
    rw [neg_add, Real.rpow_add hx]
    nth_rw 2 [Real.rpow_def_of_pos hx]
    congr 2; ring
  have hexp : 1 - δ * Real.log x ≤ Real.exp (-(δ * Real.log x)) := by
    linarith [Real.add_one_le_exp (-(δ * Real.log x))]
  rw [heq]
  exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hx.le _)

/-- Rational upper bound for `x ^ (-(p + δ))` via `exp (-u) ≤ 1 / (1 + u)`. -/
theorem rpow_neg_split_upper {x p δ : ℝ} (hx : 1 ≤ x) (hδ : 0 ≤ δ) :
    x ^ (-(p + δ)) ≤ x ^ (-p) / (1 + δ * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : 0 < 1 + δ * Real.log x := by positivity
  have heq : x ^ (-(p + δ)) = x ^ (-p) * Real.exp (-(δ * Real.log x)) := by
    rw [neg_add, Real.rpow_add hx0]
    nth_rw 2 [Real.rpow_def_of_pos hx0]
    congr 2; ring
  have hexp : Real.exp (-(δ * Real.log x)) ≤ 1 / (1 + δ * Real.log x) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ h1 (by linarith [Real.add_one_le_exp (δ * Real.log x)])
  rw [heq, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hx0.le _)

/-- Rational upper bound `Real.log 7 ≤ 1.94596`. -/
theorem log_seven_le : Real.log 7 ≤ (1.94596 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 8 : ℝ)) (by norm_num) 4
  rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
    abs_le, show ∑ i ∈ Finset.range 4, ((1 / 8 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) =
      (6563 : ℝ) / 49152 by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num,
    show (1 / 8 : ℝ) ^ (4 + 1) / (1 - 1 / 8) = (1 : ℝ) / 28672 by norm_num] at h
  rw [show Real.log 7 = 3 * Real.log 2 + Real.log (7 / 8) by
    rw [show (7 : ℝ) = 2 ^ 3 * (7 / 8) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num]
  linarith [Real.log_two_lt_d9]

/-- Rational upper bound `Real.log 11 ≤ 2.39791`. -/
theorem log_eleven_le : Real.log 11 ≤ (2.39791 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 12 : ℝ)) (by norm_num) 4
  rw [show (1 : ℝ) - 1 / 12 = 11 / 12 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12),
    abs_le, show ∑ i ∈ Finset.range 4, ((1 / 12 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) =
      (7217 : ℝ) / 82944 by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num,
    show (1 / 12 : ℝ) ^ (4 + 1) / (1 - 1 / 12) = (1 : ℝ) / 228096 by norm_num] at h
  rw [show Real.log 11 = 2 * Real.log 2 + Real.log 3 + Real.log (11 / 12) by
    rw [show (11 : ℝ) = 2 ^ 2 * 3 * (11 / 12) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num]
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

/-! ### 2. Convex tail quadrature for `ζ(s)` and `-ζ'(s)` -/

/-- Antitonicity of `s ↦ -(deriv riemannZeta (s : ℂ)).re` on `(1, ∞)`. -/
theorem antitoneOn_neg_deriv_riemannZeta_re :
    AntitoneOn (fun s : ℝ ↦ -(deriv riemannZeta (s : ℂ)).re) (Ioi 1) := fun _ hs _ ht hst ↦
  hasSum_le (fun n : ℕ ↦ mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by linarith))
    (Real.log_nonneg (by linarith)))
    (Real.hasSum_nat_log_mul_rpow_neg_deriv_riemannZeta ht)
    (Real.hasSum_nat_log_mul_rpow_neg_deriv_riemannZeta hs)

private lemma sum_sub_telescope (g : ℕ → ℝ) (K : ℕ) :
    g 0 - g K = ∑ k ∈ Finset.range K, (g k - g (k + 1)) := by
  induction K with | zero => simp | succ K ih => rw [Finset.sum_range_succ, ← ih]; ring

private lemma integral_eq_sub_of_neg_deriv {a u v : ℝ} {f F : ℝ → ℝ}
    (hsub : Set.uIcc u v ⊆ Ici a) (hcont : ContinuousOn f (Ici a))
    (hderiv : ∀ x ∈ Ici a, HasDerivAt F (-f x) x) :
    ∫ x in u..v, f x = F u - F v := by
  have hG : ∀ x ∈ Set.uIcc u v, HasDerivAt (fun t ↦ -F t) (f x) x := fun x hx ↦
    ((hasDerivAt_neg (F x)).comp x (hderiv x (hsub hx))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.mono hsub).intervalIntegrable]
  ring

private lemma convex_tail_lower {a : ℝ} {f F : ℝ → ℝ} {N : ℕ} {S : ℝ} (haN : a ≤ N)
    (hconv : ConvexOn ℝ (Ici a) f) (hcont : ContinuousOn f (Ici a))
    (hderiv : ∀ x ∈ Ici a, HasDerivAt F (-f x) x)
    (hF_lim : Tendsto F atTop (𝓝 0)) (hf_lim : Tendsto f atTop (𝓝 0))
    (hsum : HasSum (fun k : ℕ ↦ f ((N + k : ℕ) : ℝ)) S) : f N / 2 + F N ≤ S := by
  have htrap {u : ℝ} (hu : a ≤ u) : F u - F (u + 1) ≤ (f u + f (u + 1)) / 2 := by
    have hsub : Set.uIcc u (u + 1) ⊆ Ici a := by
      rw [Set.uIcc_of_le (by linarith)]; exact fun _ hx ↦ hu.trans hx.1
    let G : ℝ → ℝ := fun x ↦ -((u + 1 - x) ^ 2 / 2) * f u + ((x - u) ^ 2 / 2) * f (u + 1)
    have hG : ∀ x ∈ Set.uIcc u (u + 1),
        HasDerivAt G ((u + 1 - x) * f u + (x - u) * f (u + 1)) x := fun x _ ↦ by
      have hs1 : HasDerivAt (fun t : ℝ ↦ u + 1 - t) (-1) x :=
        ((hasDerivAt_id x).const_sub (u + 1)).congr_deriv (by norm_num)
      have h1 : HasDerivAt (fun t : ℝ ↦ -((u + 1 - t) ^ 2 / 2) * f u) ((u + 1 - x) * f u) x :=
        (((hs1.pow 2).div_const 2).neg.mul_const (f u)).congr_deriv (by simp; ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ ((t - u) ^ 2 / 2) * f (u + 1))
          ((x - u) * f (u + 1)) x :=
        ((((hasDerivAt_id x).sub_const u).pow 2).div_const 2 |>.mul_const
          (f (u + 1))).congr_deriv (by simp)
      exact h1.add h2
    have hint_lin : IntervalIntegrable (fun x ↦ (u + 1 - x) * f u + (x - u) * f (u + 1))
        MeasureTheory.volume u (u + 1) :=
      ((continuous_const.sub continuous_id).mul continuous_const |>.add
        ((continuous_id.sub continuous_const).mul continuous_const)).intervalIntegrable u (u + 1)
    have hlin_int : ∫ x in u..(u + 1), ((u + 1 - x) * f u + (x - u) * f (u + 1)) =
        (f u + f (u + 1)) / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint_lin]
      simp only [G, add_sub_cancel_left]; ring
    rw [← integral_eq_sub_of_neg_deriv hsub hcont hderiv, ← hlin_int]
    refine intervalIntegral.integral_mono_on (by linarith) (hcont.mono hsub).intervalIntegrable
      hint_lin fun x hx ↦ ?_
    obtain ⟨hx1, hx2⟩ := Set.mem_Icc.mp hx
    simpa [smul_eq_mul, show (u + 1 - x) * u + (x - u) * (u + 1) = x by ring] using
      hconv.2 (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr (by linarith : a ≤ u + 1))
        (by linarith : 0 ≤ u + 1 - x) (by linarith : 0 ≤ x - u) (by ring)
  have hsum_id (g : ℕ → ℝ) (K : ℕ) : ∑ k ∈ Finset.range K, (g k + g (k + 1)) / 2 =
      (∑ k ∈ Finset.range (K + 1), g k) - g 0 / 2 - g K / 2 := by
    induction K with
    | zero => simp; ring
    | succ K ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := K + 1)]; ring
  have hstep (K : ℕ) : F N - F ((N + K : ℕ) : ℝ) ≤
      (∑ k ∈ Finset.range (K + 1), f ((N + k : ℕ) : ℝ)) -
        f N / 2 - f ((N + K : ℕ) : ℝ) / 2 := by
    rw [show F N = F ((N + 0 : ℕ) : ℝ) by simp,
      sum_sub_telescope (fun k ↦ F ((N + k : ℕ) : ℝ)) K]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (hsum_id (fun k ↦ f ((N + k : ℕ) : ℝ)) K)
    rw [show ((N + (k + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 by push_cast; ring]
    exact htrap (haN.trans (by exact_mod_cast Nat.le_add_right N k))
  have ht_shift : Tendsto (fun K : ℕ ↦ ((N + K : ℕ) : ℝ)) atTop atTop := by
    simp_rw [Nat.cast_add]; exact tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  linarith [le_of_tendsto_of_tendsto
    (by simpa using tendsto_const_nhds.sub (hF_lim.comp ht_shift))
    (by simpa using ((hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub
      tendsto_const_nhds).sub ((hf_lim.comp ht_shift).div_const 2))
    (Filter.Eventually.of_forall hstep)]

private lemma convex_tail_upper {a : ℝ} {f F : ℝ → ℝ} {N : ℕ} {S : ℝ} (haN : a ≤ N - 1 / 2)
    (hconv : ConvexOn ℝ (Ici a) f) (hcont : ContinuousOn f (Ici a))
    (hderiv : ∀ x ∈ Ici a, HasDerivAt F (-f x) x) (hF_nonneg : ∀ x ∈ Ici a, 0 ≤ F x)
    (hsum : HasSum (fun k : ℕ ↦ f ((N + k : ℕ) : ℝ)) S) : S ≤ F (N - 1 / 2) := by
  have hmid {u : ℝ} (hu : a ≤ u - 1 / 2) : f u ≤ F (u - 1 / 2) - F (u + 1 / 2) := by
    have hsub : Set.uIcc (u - 1 / 2) (u + 1 / 2) ⊆ Ici a := by
      rw [Set.uIcc_of_le (by linarith)]; exact fun _ hx ↦ hu.trans hx.1
    have hint_sub : IntervalIntegrable (fun t : ℝ ↦ f (u - t)) MeasureTheory.volume 0 (1 / 2) :=
      ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (by norm_num)]
        exact hcont.comp (continuous_const.sub continuous_id).continuousOn fun _ ht ↦
          hu.trans (by linarith [ht.2]))
    have hint_add : IntervalIntegrable (fun t : ℝ ↦ f (u + t)) MeasureTheory.volume 0 (1 / 2) :=
      ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (by norm_num)]
        exact hcont.comp (continuous_const.add continuous_id).continuousOn fun _ ht ↦
          hu.trans (by linarith [ht.1]))
    have hle1 : f u ≤ ∫ t in (0 : ℝ)..(1 / 2), (f (u - t) + f (u + t)) := by
      rw [show f u = ∫ _ in (0 : ℝ)..(1 / 2), (2 * f u) by simp [intervalIntegral.integral_const]]
      refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (hint_sub.add hint_add) fun t ht ↦ ?_
      obtain ⟨ht0, ht1⟩ := Set.mem_Icc.mp ht
      have hle := hconv.2 (Set.mem_Ici.mpr (hu.trans (by linarith : u - 1 / 2 ≤ u - t)))
        (Set.mem_Ici.mpr (hu.trans (by linarith : u - 1 / 2 ≤ u + t)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [show (1 / 2 : ℝ) • (u - t) + (1 / 2 : ℝ) • (u + t) = u by simp [smul_eq_mul]; ring,
        smul_eq_mul, smul_eq_mul] at hle; linarith
    have hsplit : ∫ t in (0 : ℝ)..(1 / 2), (f (u - t) + f (u + t)) =
        ∫ x in (u - 1 / 2)..(u + 1 / 2), f x := by
      have hsub1 : Set.uIcc (u - 1 / 2) u ⊆ Ici a := by
        rw [Set.uIcc_of_le (by linarith)]; exact fun _ hx ↦ hu.trans hx.1
      have hsub2 : Set.uIcc u (u + 1 / 2) ⊆ Ici a := by
        rw [Set.uIcc_of_le (by linarith)]; exact fun _ hx ↦ hu.trans (by linarith [hx.1])
      rw [intervalIntegral.integral_add hint_sub hint_add,
        intervalIntegral.integral_comp_sub_left (f := f) u,
        intervalIntegral.integral_comp_add_left (f := f) u, sub_zero, add_zero,
        intervalIntegral.integral_add_adjacent_intervals
          (hcont.mono hsub1).intervalIntegrable (hcont.mono hsub2).intervalIntegrable]
    rw [integral_eq_sub_of_neg_deriv hsub hcont hderiv] at hsplit; linarith
  refine le_of_tendsto hsum.tendsto_sum_nat (Filter.Eventually.of_forall fun K ↦ ?_)
  have hsum_le : ∑ k ∈ Finset.range K, f ((N + k : ℕ) : ℝ) ≤
      F (N - 1 / 2) - F (((N + K : ℕ) : ℝ) - 1 / 2) := by
    rw [show (N : ℝ) - 1 / 2 = ((N + 0 : ℕ) : ℝ) - 1 / 2 by simp,
      sum_sub_telescope (fun k ↦ F (((N + k : ℕ) : ℝ) - 1 / 2)) K]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [show ((N + (k + 1) : ℕ) : ℝ) - 1 / 2 = ((N + k : ℕ) : ℝ) + 1 / 2 by push_cast; ring]
    exact hmid (haN.trans (by have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; push_cast; linarith))
  have hnonneg : 0 ≤ F (((N + K : ℕ) : ℝ) - 1 / 2) := hF_nonneg _ (haN.trans
    (by have hk : (0 : ℝ) ≤ K := Nat.cast_nonneg K; push_cast; linarith :
      (N : ℝ) - 1 / 2 ≤ ((N + K : ℕ) : ℝ) - 1 / 2))
  linarith

private lemma rpow_neg_continuousOn {s : ℝ} :
    ContinuousOn (fun x : ℝ ↦ x ^ (-s)) (Ici (1 : ℝ)) :=
  continuousOn_of_forall_continuousAt fun x hx ↦ continuousAt_id.rpow_const
    (Or.inl (show (id x : ℝ) ≠ 0 from by dsimp; linarith [Set.mem_Ici.mp hx]))

private lemma rpow_neg_convexOn {s : ℝ} (hs : 1 < s) :
    ConvexOn ℝ (Ici (1 : ℝ)) (fun x : ℝ ↦ x ^ (-s)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x ↦ -s * x ^ (-s - 1))
    (f'' := fun x ↦ (-s) * (-s - 1) * x ^ (-s - 2)) (convex_Ici 1)
    rpow_neg_continuousOn ?_ ?_ ?_
  · intro x hx; have hx1 : 1 < x := by simpa [interior_Ici] using hx
    simpa [mul_comm] using
      (Real.hasDerivAt_rpow_const (p := -s) (Or.inl (by linarith : x ≠ 0))).hasDerivWithinAt
  · intro x hx; have hx1 : 1 < x := by simpa [interior_Ici] using hx
    refine (((Real.hasDerivAt_rpow_const (p := -s - 1) (Or.inl (by linarith : x ≠ 0))).const_mul
      (-s)).congr_deriv ?_).hasDerivWithinAt
    rw [show (-s - 1 - 1 : ℝ) = -s - 2 by ring]; ring
  · intro x hx; have hx1 : 1 < x := by simpa [interior_Ici] using hx
    exact mul_nonneg (by nlinarith) (Real.rpow_nonneg (by linarith) _)

private lemma log_mul_rpow_neg_continuousOn {s : ℝ} :
    ContinuousOn (fun x : ℝ ↦ Real.log x * x ^ (-s)) (Ici (3 : ℝ)) :=
  continuousOn_of_forall_continuousAt fun x hx ↦
    (Real.continuousAt_log (show (x : ℝ) ≠ 0 by linarith [Set.mem_Ici.mp hx])).mul
      (continuousAt_id.rpow_const
        (Or.inl (show (id x : ℝ) ≠ 0 from by dsimp; linarith [Set.mem_Ici.mp hx])))

private lemma log_mul_rpow_neg_convexOn {s : ℝ} (hs : 121 / 70 ≤ s) :
    ConvexOn ℝ (Ici (3 : ℝ)) (fun x : ℝ ↦ Real.log x * x ^ (-s)) := by
  have hs0 : 0 < s := by linarith
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun x ↦ x ^ (-s - 1) * (1 - s * Real.log x))
    (f'' := fun x ↦ x ^ (-s - 2) * (s * (s + 1) * Real.log x - (2 * s + 1)))
    (convex_Ici 3) log_mul_rpow_neg_continuousOn ?_ ?_ ?_
  · intro x hx; have hx3 : 3 < x := by simpa [interior_Ici] using hx
    refine (((Real.hasDerivAt_log (by linarith)).mul (Real.hasDerivAt_rpow_const (p := -s)
      (Or.inl (by linarith)))).congr_deriv ?_).hasDerivWithinAt
    rw [Real.rpow_sub_one (by linarith)]; ring
  · intro x hx; have hx3 : 3 < x := by simpa [interior_Ici] using hx
    have hx0 : x ≠ 0 := by linarith
    refine (((Real.hasDerivAt_rpow_const (p := -s - 1) (Or.inl hx0)).mul
      (((Real.hasDerivAt_log hx0).const_mul s).const_sub 1)).congr_deriv ?_).hasDerivWithinAt
    rw [show -s - 1 - 1 = -s - 2 by ring, Real.rpow_sub (by linarith), Real.rpow_sub_one hx0,
      Real.rpow_two]
    field_simp [hx0]; ring
  · intro x hx; have hx3 : 3 < x := by simpa [interior_Ici] using hx
    have hlogx : 1 < Real.log x := hlog3.trans (Real.log_lt_log (by norm_num) hx3)
    have hsq : 0 ≤ s * (s + 1) - (2 * s + 1) := by nlinarith
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (by nlinarith [mul_pos hs0 (by linarith : 0 < s + 1)])

private lemma hasDerivAt_rpow_tail {s : ℝ} (hs : 1 < s) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ (1 - s) / (s - 1)) (-(x ^ (-s))) x := by
  have hs1 : s - 1 ≠ 0 := by linarith
  refine ((Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl hx.ne')).div_const
    (s - 1)).congr_deriv ?_
  rw [show (1 - s - 1 : ℝ) = -s by ring]; field_simp [hs1]; ring

private lemma hasSum_shift_sub_range {f : ℕ → ℝ} {S : ℝ}
    (h : HasSum (fun n : ℕ ↦ f (n + 1)) S) (N : ℕ) (hN : 1 ≤ N) :
    HasSum (fun k : ℕ ↦ f (N + k)) (S - ∑ n ∈ Finset.range (N - 1), f (n + 1)) := by
  rw [← hasSum_nat_add_iff' (N - 1)] at h
  exact h.congr_fun fun k ↦ by rw [show k + (N - 1) + 1 = N + k by omega]

/-- Trapezoid lower bound on `(riemannZeta (s : ℂ)).re` for real `s > 1`. -/
theorem zeta_tail_lower {s : ℝ} (hs : 1 < s) (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.range (N - 1), ((n : ℝ) + 1) ^ (-s)) +
        (N : ℝ) ^ (-s) / 2 + (N : ℝ) ^ (1 - s) / (s - 1) ≤ (riemannZeta (s : ℂ)).re := by
  have htail := convex_tail_lower (a := 1) (f := fun x ↦ x ^ (-s))
    (F := fun x ↦ x ^ (1 - s) / (s - 1)) (N := N) (by exact_mod_cast hN) (rpow_neg_convexOn hs)
    rpow_neg_continuousOn
    (fun x hx ↦ hasDerivAt_rpow_tail hs (by have := Set.mem_Ici.mp hx; linarith))
    (by simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).div_const (s - 1))
    (by simpa using tendsto_rpow_neg_atTop (zero_lt_one.trans hs))
    ((hasSum_shift_sub_range (f := fun n : ℕ ↦ (n : ℝ) ^ (-s))
      ((TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs).congr_fun
        fun _ ↦ by push_cast; rfl) N hN).congr_fun fun _ ↦ by push_cast; rfl)
  simp only [Nat.cast_add, Nat.cast_one] at htail; linarith

/-- Midpoint upper bound on `(riemannZeta (s : ℂ)).re` for real `s > 1`. -/
theorem zeta_tail_upper {s : ℝ} (hs : 1 < s) (N : ℕ) (hN : 2 ≤ N) :
    (riemannZeta (s : ℂ)).re ≤
      (∑ n ∈ Finset.range (N - 1), ((n : ℝ) + 1) ^ (-s)) +
        ((N : ℝ) - 1 / 2) ^ (1 - s) / (s - 1) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have htail := convex_tail_upper (a := 1) (f := fun x ↦ x ^ (-s))
    (F := fun x ↦ x ^ (1 - s) / (s - 1)) (N := N) (by linarith) (rpow_neg_convexOn hs)
    rpow_neg_continuousOn
    (fun x hx ↦ hasDerivAt_rpow_tail hs (by have := Set.mem_Ici.mp hx; linarith))
    (fun x hx ↦ div_nonneg (Real.rpow_nonneg (by have := Set.mem_Ici.mp hx; linarith) _)
      (by linarith))
    ((hasSum_shift_sub_range (f := fun n : ℕ ↦ (n : ℝ) ^ (-s))
      ((TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs).congr_fun
        fun _ ↦ by push_cast; rfl) N (by omega)).congr_fun fun _ ↦ by push_cast; rfl)
  simp only [Nat.cast_add, Nat.cast_one] at htail; linarith

/-- Midpoint upper bound on `-(deriv riemannZeta (s : ℂ)).re` for `s ≥ 121 / 70`. -/
theorem neg_deriv_zeta_tail_upper {s : ℝ} (hs : 121 / 70 ≤ s) (N : ℕ) (hN : 4 ≤ N) :
    -(deriv riemannZeta (s : ℂ)).re ≤
      (∑ n ∈ Finset.range (N - 1), Real.log ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-s)) +
        (((N : ℝ) - 1 / 2) ^ (1 - s) / (s - 1)) *
          (Real.log ((N : ℝ) - 1 / 2) + 1 / (s - 1)) := by
  have hs1 : 1 < s := by linarith
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hder : ∀ x ∈ Ici (3 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (t ^ (1 - s) / (s - 1)) * (Real.log t + 1 / (s - 1)))
        (-(Real.log x * x ^ (-s))) x := fun x hx ↦ by
    have hx0 : 0 < x := by have := Set.mem_Ici.mp hx; linarith
    refine ((hasDerivAt_rpow_tail hs1 hx0).mul
      ((Real.hasDerivAt_log hx0.ne').add_const (1 / (s - 1)))).congr_deriv ?_
    rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hx0, Real.rpow_one]
    field_simp [show s - 1 ≠ 0 by linarith, hx0.ne']; ring
  have htail := convex_tail_upper (a := 3) (f := fun x ↦ Real.log x * x ^ (-s))
    (F := fun x ↦ (x ^ (1 - s) / (s - 1)) * (Real.log x + 1 / (s - 1))) (N := N) (by linarith)
    (log_mul_rpow_neg_convexOn hs) log_mul_rpow_neg_continuousOn hder
    (fun x hx ↦ mul_nonneg
      (div_nonneg (Real.rpow_nonneg (by have := Set.mem_Ici.mp hx; linarith) _) (by linarith))
      (add_nonneg (Real.log_nonneg (by have := Set.mem_Ici.mp hx; linarith))
        (div_nonneg zero_le_one (by linarith))))
    ((hasSum_shift_sub_range (f := fun n : ℕ ↦ Real.log n * (n : ℝ) ^ (-s))
      ((Real.hasSum_nat_log_mul_rpow_neg_deriv_riemannZeta hs1).congr_fun
        fun _ ↦ by push_cast; rfl) N (by omega)).congr_fun fun _ ↦ by push_cast; rfl)
  simp only [Nat.cast_add, Nat.cast_one] at htail; linarith

end Papers.arxiv_2504_03446
