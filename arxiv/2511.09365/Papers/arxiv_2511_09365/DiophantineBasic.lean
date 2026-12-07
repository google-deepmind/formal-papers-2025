module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Mehtaab Sawhney, "Bounds for
   monochromatic solutions to $\{x+y,xy\}$", arXiv:2511.09365, https://arxiv.org/abs/2511.09365v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09365.Averages
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Diophantine Sets, Rational Progression Approximation, and Circle Fourier Tools

This module formalizes the $(L, L', D)$-diophantine property for finite subsets of $\mathbb{Z}$,
its translation invariance, the quantitative Diophantine approximation lemma along `[T]`, and
one-dimensional circle Fourier, Parseval, Fejér-kernel, and sublevel-measure estimates under
standard Lean axioms.

## Main declarations

* `IsDiophantine`: $(L, L', D)$-diophantine property for finite sets of integers, together with
  `IsDiophantine.image_add_const` and `IsDiophantine.image_sub_const`.
* `vino_lemma`: quantitative Diophantine approximation from dense small-fractional-part multiples
  in `[T]`.
* `intFourier`, `integral_intFourier_mul_stdExp_of_mem`, `integral_norm_intFourier_sq`:
  finite-support circle Fourier transform, Fourier inversion, and Parseval's identity.
* `norm_unifAvg_diff_stdExp_le`, `volume_Ico_distInt_mul_le`: difference-set exponential average
  bound and measure bound for `{θ ∈ [0, 1) | ‖q θ‖_{ℝ/ℤ} ≤ Δ}`.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 2:
* `\label{dioph-def}` (and translation-invariance remark): `IsDiophantine`,
  `IsDiophantine.image_add_const`, `IsDiophantine.image_sub_const`.
* `\label{vino-lemma}`: `vino_lemma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset MeasureTheory

/-! ### 1. Diophantine Sets and Translation Invariance -/

/-- A finite set $S \subseteq \mathbb{Z}$ is $(L, L', D)$-diophantine if every large exponential
average $|\mathbb{E}_{s \in S} e(\theta s)| \ge \delta$ with $\delta \in (0, 1/2)$ yields an
integer $1 \le q \le (L'/\delta)^L$ with $\|q \theta\|_{\mathbb{R}/\mathbb{Z}} \le
(L'/\delta)^L / D$. -/
def IsDiophantine (L L' D : ℝ) (S : Finset ℤ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ θ : ℝ,
    δ ≤ ‖unifAvg S (fun s ↦ CircleMethod.stdExp (θ * (s : ℝ)))‖ →
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (L' / δ) ^ L ∧
      Real.distInt ((q : ℝ) * θ) ≤ (L' / δ) ^ L / D

@[simp, grind =]
theorem isDiophantine_iff {L L' D : ℝ} {S : Finset ℤ} :
    IsDiophantine L L' D S ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ θ : ℝ,
        δ ≤ ‖unifAvg S (fun s ↦ CircleMethod.stdExp (θ * (s : ℝ)))‖ →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (L' / δ) ^ L ∧
          Real.distInt ((q : ℝ) * θ) ≤ (L' / δ) ^ L / D := by
  rfl

/-- Translation invariance of `IsDiophantine` under `s ↦ s + c`. -/
theorem IsDiophantine.image_add_const {L L' D : ℝ} {S : Finset ℤ}
    (hS : IsDiophantine L L' D S) (c : ℤ) :
    IsDiophantine L L' D (S.image (· + c)) := by
  rw [isDiophantine_iff] at hS ⊢
  intro δ hδ0 hδhalf θ havg
  have hinj : Function.Injective (fun s : ℤ ↦ s + c) := add_left_injective c
  have hnorm :
      ‖unifAvg (S.image (· + c)) (fun s ↦ CircleMethod.stdExp (θ * (s : ℝ)))‖ =
        ‖unifAvg S (fun s ↦ CircleMethod.stdExp (θ * (s : ℝ)))‖ := by
    rw [unifAvg_def, unifAvg_def, Finset.card_image_of_injective S hinj,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    have hsum :
        (∑ s ∈ S, CircleMethod.stdExp (θ * (((s + c : ℤ) : ℝ)))) =
          (∑ s ∈ S, CircleMethod.stdExp (θ * (s : ℝ))) * CircleMethod.stdExp (θ * (c : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Int.cast_add, mul_add, CircleMethod.stdExp_add]
    rw [hsum, ← mul_assoc, norm_mul, CircleMethod.norm_stdExp, mul_one]
  exact hS δ hδ0 hδhalf θ (hnorm ▸ havg)

/-- Translation invariance of `IsDiophantine` under `s ↦ s - c`. -/
theorem IsDiophantine.image_sub_const {L L' D : ℝ} {S : Finset ℤ}
    (hS : IsDiophantine L L' D S) (c : ℤ) :
    IsDiophantine L L' D (S.image (· - c)) := by
  have heq : (fun s : ℤ ↦ s - c) = (fun s : ℤ ↦ s + (-c)) :=
    funext fun s ↦ sub_eq_add_neg s c
  rw [heq]
  exact hS.image_add_const (-c)

/-! ### 2. Quantitative Diophantine Approximation along `[T]` -/

/-- On `[-1/2, 1/2]`, distance to the nearest integer agrees with absolute value. -/
theorem distInt_eq_abs_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.distInt x = |x| := by
  refine le_antisymm (by simpa using Real.distInt_le_abs_sub_int x 0) ?_
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
  rw [hm]
  by_cases hm0 : m = 0
  · simp [hm0]
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have hpos : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm0
      have hcast : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast hpos
      rwa [Nat.cast_natAbs, Int.cast_abs] at hcast
    have htri : |(m : ℝ)| ≤ |x - (m : ℝ)| + |x| := by
      calc |(m : ℝ)| = |-(x - (m : ℝ)) + x| := congrArg abs (by ring)
        _ ≤ |-(x - (m : ℝ))| + |x| := abs_add_le _ _
        _ = |x - (m : ℝ)| + |x| := by rw [abs_neg]
    linarith

private lemma min_rem_le_mul_distInt_div {q r : ℕ} (hq : 1 ≤ q) (hr : r < q) :
    min (r : ℝ) ((q : ℝ) - r) ≤ (q : ℝ) * Real.distInt ((r : ℝ) / q) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((r : ℝ) / q)
  have hmul : (q : ℝ) * Real.distInt ((r : ℝ) / q) = |(r : ℝ) - (m : ℝ) * q| := by
    have hinner : (q : ℝ) * ((r : ℝ) / q - m) = (r : ℝ) - (m : ℝ) * q := by
      field_simp [hq0.ne']
    rw [hm]
    conv_lhs =>
      arg 1
      rw [← abs_of_pos hq0]
    rw [← abs_mul, hinner]
  rw [hmul]
  by_cases hm_le : m ≤ 0
  · have hmq : (m : ℝ) * q ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm_le) hq0.le
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    rw [abs_of_nonneg (by linarith)]
    exact (min_le_left _ _).trans (by linarith)
  · push Not at hm_le
    have hmq : (q : ℝ) ≤ (m : ℝ) * q := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_le
      nlinarith
    have hrq : (r : ℝ) < q := by exact_mod_cast hr
    rw [abs_of_nonpos (by linarith)]
    exact (min_le_right _ _).trans (by linarith)

private lemma distInt_int_div_lt_inv_imp_dvd {a : ℤ} {q t : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime a.natAbs q)
    (hdist : Real.distInt (((a * (t : ℤ) : ℤ) : ℝ) / q) < 1 / (q : ℝ)) :
    q ∣ t := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (((a * (t : ℤ) : ℤ) : ℝ) / q)
  have hlt1 : |((a * (t : ℤ) - m * (q : ℤ) : ℤ) : ℝ)| < 1 := by
    have hrew : ((a * (t : ℤ) - m * (q : ℤ) : ℤ) : ℝ) =
        (q : ℝ) * ((((a * (t : ℤ) : ℤ) : ℝ) / q) - m) := by
      push_cast
      field_simp [hq0.ne']
    rw [hrew, abs_mul, abs_of_pos hq0, ← hm]
    calc (q : ℝ) * Real.distInt (((a * (t : ℤ) : ℤ) : ℝ) / q)
        < (q : ℝ) * (1 / (q : ℝ)) := mul_lt_mul_of_pos_left hdist hq0
      _ = 1 := mul_one_div_cancel hq0.ne'
  have hltZ : |a * (t : ℤ) - m * (q : ℤ)| < 1 := by exact_mod_cast hlt1
  rw [abs_lt] at hltZ
  have hdvdZ : (q : ℤ) ∣ a * (t : ℤ) := ⟨m, by linarith⟩
  have hcopZ : IsCoprime (q : ℤ) a := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact hcop
  exact Int.ofNat_dvd.mp (hcopZ.dvd_of_dvd_mul_left hdvdZ)

private lemma vino_large_den_false {δ₁ δ₂ : ℝ} {T q : ℕ} {a : ℤ} {U : Finset ℕ}
    (hT : 1 ≤ T) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (h32 : 32 * δ₁ ≤ δ₂)
    (hT16 : 16 / δ₂ ≤ (T : ℝ)) (hq1 : 1 ≤ q) (hq_le : q ≤ 2 * T)
    (hcop : Nat.Coprime a.natAbs q) (hcase : 1 / (2 * δ₁) < (q : ℝ))
    (hU_sub : ∀ t ∈ U, t ≤ T) (hcard : δ₂ * (T : ℝ) ≤ (U.card : ℝ))
    (hU_dist : ∀ t ∈ U,
      Real.distInt (((a * (t : ℤ) : ℤ) : ℝ) / q) < δ₁ + 1 / (2 * (q : ℝ))) :
    False := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  let K : ℕ := ⌊(q : ℝ) * δ₁ + 1 / 2⌋₊
  let R : Finset ℕ := Finset.range (K + 1) ∪ Finset.Ico (q - K) q
  let φ : ℕ → ℕ × ℕ := fun t ↦ (t / q, ((a * (t : ℤ)) % (q : ℤ)).toNat)
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq1
  have hmaps : ∀ t ∈ U, φ t ∈ Finset.range (T / q + 1) ×ˢ R := by
    intro t ht
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (hU_sub t ht))), ?_⟩
    let r0 : ℕ := ((a * (t : ℤ)) % (q : ℤ)).toNat
    have hr0_nonneg : 0 ≤ (a * (t : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
    have hr0_cast : (r0 : ℤ) = (a * (t : ℤ)) % (q : ℤ) := Int.toNat_of_nonneg hr0_nonneg
    have hr0_lt : r0 < q := by
      have hltZ : (a * (t : ℤ)) % (q : ℤ) < q := Int.emod_lt_of_pos _ hqZ
      omega
    have hdist_eq :
        Real.distInt (((a * (t : ℤ) : ℤ) : ℝ) / q) = Real.distInt ((r0 : ℝ) / q) := by
      have hdiv : a * (t : ℤ) = (r0 : ℤ) + (q : ℤ) * ((a * (t : ℤ)) / (q : ℤ)) := by
        rw [hr0_cast]; linarith [Int.emod_add_mul_ediv (a * (t : ℤ)) (q : ℤ)]
      have hreal : (((a * (t : ℤ) : ℤ) : ℝ) / q) =
          (r0 : ℝ) / q + (((a * (t : ℤ)) / (q : ℤ) : ℤ) : ℝ) := by
        conv_lhs => rw [hdiv]
        push_cast; field_simp [hq0.ne']
      rw [hreal, Real.distInt_add_intCast]
    have hmin_lt : (((min r0 (q - r0) : ℕ) : ℝ)) < (q : ℝ) * δ₁ + 1 / 2 := by
      have hcast_min : (((min r0 (q - r0) : ℕ) : ℝ)) = min (r0 : ℝ) ((q : ℝ) - r0) := by
        rw [Nat.cast_min, Nat.cast_sub hr0_lt.le]
      rw [hcast_min]
      calc min (r0 : ℝ) ((q : ℝ) - r0)
          ≤ (q : ℝ) * Real.distInt ((r0 : ℝ) / q) := min_rem_le_mul_distInt_div hq1 hr0_lt
        _ = (q : ℝ) * Real.distInt (((a * (t : ℤ) : ℤ) : ℝ) / q) := by rw [hdist_eq]
        _ < (q : ℝ) * (δ₁ + 1 / (2 * (q : ℝ))) := mul_lt_mul_of_pos_left (hU_dist t ht) hq0
        _ = (q : ℝ) * δ₁ + 1 / 2 := by field_simp [hq0.ne']
    have hmin_le : min r0 (q - r0) ≤ K := Nat.le_floor hmin_lt.le
    simp only [R, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    change r0 < K + 1 ∨ (q - K ≤ r0 ∧ r0 < q)
    omega
  have hinj : Set.InjOn φ (U : Set ℕ) := by
    intro t₁ _ t₂ _ hφ
    have hdiv : t₁ / q = t₂ / q := congrArg Prod.fst hφ
    have htoNat : ((a * (t₁ : ℤ)) % (q : ℤ)).toNat = ((a * (t₂ : ℤ)) % (q : ℤ)).toNat :=
      congrArg Prod.snd hφ
    have hmod : (a * (t₁ : ℤ)) % (q : ℤ) = (a * (t₂ : ℤ)) % (q : ℤ) := by
      have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (a * (t₁ : ℤ)) hqZ.ne')
      have h2 := Int.toNat_of_nonneg (Int.emod_nonneg (a * (t₂ : ℤ)) hqZ.ne')
      omega
    have hdvd_mul : (q : ℤ) ∣ a * ((t₁ : ℤ) - (t₂ : ℤ)) := by
      rw [mul_sub]
      exact Int.ModEq.dvd hmod.symm
    have hcopZ : IsCoprime (q : ℤ) a := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm, Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact hcop
    obtain ⟨k, hk⟩ := hcopZ.dvd_of_dvd_mul_left hdvd_mul
    have hrem_diff : (t₁ : ℤ) - (t₂ : ℤ) = ((t₁ % q : ℕ) : ℤ) - ((t₂ % q : ℕ) : ℤ) := by
      have hd1 := Nat.div_add_mod t₁ q
      have hd2 := Nat.div_add_mod t₂ q
      rw [hdiv] at hd1
      omega
    have hr1 : t₁ % q < q := Nat.mod_lt t₁ hq1
    have hr2 : t₂ % q < q := Nat.mod_lt t₂ hq1
    have hk0 : k = 0 := by
      by_contra hk_ne
      have hk_abs : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk_ne
      have h1 : q ≤ q * k.natAbs := Nat.le_mul_of_pos_right q hk_abs
      have h2 : ((q * k.natAbs : ℕ) : ℤ) = |(q : ℤ) * k| := by
        rw [abs_mul, abs_of_pos hqZ, ← Int.natCast_natAbs]; push_cast; rfl
      rw [← hk, hrem_diff] at h2
      rcases le_total ((t₁ % q : ℕ) : ℤ) ((t₂ % q : ℕ) : ℤ) with hle | hle
      · rw [abs_of_nonpos (by omega)] at h2; omega
      · rw [abs_of_nonneg (by omega)] at h2; omega
    have : (t₁ : ℤ) - (t₂ : ℤ) = 0 := by rw [hk, hk0, mul_zero]
    omega
  have hR_card : R.card ≤ 2 * K + 1 := by
    calc R.card ≤ (Finset.range (K + 1)).card + (Finset.Ico (q - K) q).card :=
          Finset.card_union_le _ _
      _ = (K + 1) + (q - (q - K)) := by rw [Finset.card_range, Nat.card_Ico]
      _ ≤ 2 * K + 1 := by omega
  have hU_nat : U.card ≤ (T / q + 1) * (2 * K + 1) := by
    calc U.card ≤ (Finset.range (T / q + 1) ×ˢ R).card :=
          Finset.card_le_card_of_injOn φ hmaps hinj
      _ = (T / q + 1) * R.card := by rw [Finset.card_product, Finset.card_range]
      _ ≤ (T / q + 1) * (2 * K + 1) := Nat.mul_le_mul_left _ hR_card
  have hK_le : (K : ℝ) ≤ (q : ℝ) * δ₁ + 1 / 2 := Nat.floor_le (by positivity)
  have hU_real :
      (U.card : ℝ) ≤ 2 * (T : ℝ) * δ₁ + 2 * (T : ℝ) / q + 2 * (q : ℝ) * δ₁ + 2 := by
    have h1 : (U.card : ℝ) ≤ (((T / q : ℕ) : ℝ) + 1) * (2 * (K : ℝ) + 1) := by
      exact_mod_cast hU_nat
    have h2 : ((T / q : ℕ) : ℝ) ≤ (T : ℝ) / q := Nat.cast_div_le
    have h3 : 2 * (K : ℝ) + 1 ≤ 2 * (q : ℝ) * δ₁ + 2 := by linarith
    calc (U.card : ℝ)
        ≤ ((T : ℝ) / q + 1) * (2 * (q : ℝ) * δ₁ + 2) :=
          h1.trans (mul_le_mul (by linarith) h3 (by positivity) (by positivity))
      _ = 2 * (T : ℝ) * δ₁ + 2 * (T : ℝ) / q + 2 * (q : ℝ) * δ₁ + 2 := by
          field_simp [hq0.ne']; ring
  have hb1 : 2 * (T : ℝ) * δ₁ ≤ (1 / 16) * (δ₂ * T) := by nlinarith
  have hb2 : 2 * (T : ℝ) / q < (2 / 16) * (δ₂ * T) := by
    have hinv : 1 / (q : ℝ) < 2 * δ₁ := by
      rw [div_lt_iff₀ hq0]
      rw [div_lt_iff₀ (by positivity)] at hcase
      linarith
    calc 2 * (T : ℝ) / q = 2 * (T : ℝ) * (1 / (q : ℝ)) := by ring
      _ < 2 * (T : ℝ) * (2 * δ₁) := mul_lt_mul_of_pos_left hinv (by positivity)
      _ ≤ (2 / 16) * (δ₂ * T) := by nlinarith
  have hb3 : 2 * (q : ℝ) * δ₁ ≤ (2 / 16) * (δ₂ * T) := by
    have hqT : (q : ℝ) ≤ 2 * T := by exact_mod_cast hq_le
    nlinarith
  have hb4 : (2 : ℝ) ≤ (2 / 16) * (δ₂ * T) := by
    have h16 : 16 ≤ δ₂ * T := by rwa [div_le_iff₀ hδ₂, mul_comm] at hT16
    linarith
  linarith [hcard, hU_real, hb1, hb2, hb3, hb4, mul_pos hδ₂ hT_pos]

/-- Quantitative Diophantine progression lemma: if at least $\delta_2 T$ elements $t \in [T]$
satisfy $\|\alpha t\|_{\mathbb{R}/\mathbb{Z}} \le \delta_1$ with $\delta_2 \ge 32 \delta_1 > 0$
and $T \ge 16 / \delta_2$, then some integer $1 \le q \le 16 / \delta_2$ satisfies
$\|\alpha q\|_{\mathbb{R}/\mathbb{Z}} \le \delta_1 \delta_2^{-1} T^{-1}$. -/
theorem vino_lemma {α δ₁ δ₂ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (h32 : 32 * δ₁ ≤ δ₂) (hT16 : 16 / δ₂ ≤ (T : ℝ))
    (hcard : δ₂ * (T : ℝ) ≤
      (((intervalIcc T).filter (fun t : ℕ ↦ Real.distInt (α * (t : ℝ)) ≤ δ₁)).card : ℝ)) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 16 / δ₂ ∧
      Real.distInt (α * (q : ℝ)) ≤ δ₁ * δ₂⁻¹ * (T : ℝ)⁻¹ := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let U := (intervalIcc T).filter (fun t : ℕ ↦ Real.distInt (α * (t : ℝ)) ≤ δ₁)
  have hU_pos : 0 < (U.card : ℝ) := lt_of_lt_of_le (mul_pos hδ₂ hT_pos) hcard
  have hUne : U.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hU_pos)
  obtain ⟨r, hr_approx, hr_den⟩ :=
    Real.exists_rat_abs_sub_le_and_den_le α (n := 2 * T) (by omega)
  let q : ℕ := r.den
  let a : ℤ := r.num
  have hq1 : 1 ≤ q := r.pos
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hq_le : q ≤ 2 * T := hr_den
  have hcop : Nat.Coprime a.natAbs q := r.reduced
  let β : ℝ := α - (a : ℝ) / q
  have hβ_lt : |β| < 1 / (2 * (q : ℝ) * T) := by
    have hr_eq : (r : ℝ) = (a : ℝ) / q := Rat.cast_def r
    have h1 : |β| ≤ 1 / ((((2 * T : ℕ) : ℝ) + 1) * q) := by
      dsimp [β]; rw [← hr_eq]; exact hr_approx
    have h2 : 2 * (q : ℝ) * T < (((2 * T : ℕ) : ℝ) + 1) * q := by
      push_cast; nlinarith
    exact h1.trans_lt (one_div_lt_one_div_of_lt (by positivity) h2)
  have hU_dist : ∀ t ∈ U,
      Real.distInt (((a * (t : ℤ) : ℤ) : ℝ) / q) < δ₁ + 1 / (2 * (q : ℝ)) := by
    intro t ht
    obtain ⟨htI, ht_d⟩ := Finset.mem_filter.mp ht
    have ht_le : (t : ℝ) ≤ T := by exact_mod_cast (mem_intervalIcc.mp htI).2
    have hβt : |β * (t : ℝ)| < 1 / (2 * (q : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (a := (t : ℝ)) (Nat.cast_nonneg t)]
      calc |β| * (t : ℝ) ≤ |β| * T := mul_le_mul_of_nonneg_left ht_le (abs_nonneg β)
        _ < (1 / (2 * (q : ℝ) * T)) * T := mul_lt_mul_of_pos_right hβ_lt hT_pos
        _ = 1 / (2 * (q : ℝ)) := by field_simp [hq0.ne', hT_pos.ne']
    have hsplit : (((a * (t : ℤ) : ℤ) : ℝ) / q) = α * (t : ℝ) + (-(β * (t : ℝ))) := by
      dsimp [β]; push_cast; field_simp [hq0.ne']; ring
    rw [hsplit]
    calc Real.distInt (α * (t : ℝ) + -(β * (t : ℝ)))
        ≤ Real.distInt (α * (t : ℝ)) + Real.distInt (-(β * (t : ℝ))) :=
          Real.distInt_add_le _ _
      _ = Real.distInt (α * (t : ℝ)) + Real.distInt (β * (t : ℝ)) := by
          rw [Real.distInt_neg]
      _ ≤ δ₁ + |β * (t : ℝ)| :=
          add_le_add ht_d (by simpa using Real.distInt_le_abs_sub_int (β * (t : ℝ)) 0)
      _ < δ₁ + 1 / (2 * (q : ℝ)) := by linarith
  by_cases hcase : (q : ℝ) ≤ 1 / (2 * δ₁)
  · have hδ1_le : δ₁ ≤ 1 / (2 * (q : ℝ)) := by
      rw [le_div_iff₀ (by positivity)] at hcase ⊢
      linarith
    have htwo_half : 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) = 1 / (q : ℝ) := by ring
    have hdvd_all : ∀ t ∈ U, q ∣ t := fun t ht ↦
      distInt_int_div_lt_inv_imp_dvd hq1 hcop
        ((hU_dist t ht).trans_le (by linarith))
    let tmax : ℕ := U.max' hUne
    have htmax_mem : tmax ∈ U := Finset.max'_mem U hUne
    have htmax_Icc : 1 ≤ tmax ∧ tmax ≤ T :=
      mem_intervalIcc.mp (Finset.mem_filter.mp htmax_mem).1
    have htmax_dist : Real.distInt (α * (tmax : ℝ)) ≤ δ₁ :=
      (Finset.mem_filter.mp htmax_mem).2
    have hU_img : U ⊆ (intervalIcc (tmax / q)).image (q * ·) := by
      intro t ht
      have hqt : q ∣ t := hdvd_all t ht
      have ht1 : 1 ≤ t := (mem_intervalIcc.mp (Finset.mem_filter.mp ht).1).1
      have ht_le : t ≤ tmax := Finset.le_max' U t ht
      refine Finset.mem_image.mpr ⟨t / q, mem_intervalIcc.mpr ⟨?_, Nat.div_le_div_right ht_le⟩,
        Nat.mul_div_cancel' hqt⟩
      exact Nat.div_pos (Nat.le_of_dvd ht1 hqt) hq1
    have hcard_le : (U.card : ℝ) ≤ (tmax : ℝ) / q := by
      have hnat : U.card ≤ tmax / q :=
        (Finset.card_le_card hU_img).trans
          ((Finset.card_image_le).trans (by rw [card_intervalIcc]))
      have h1 : (U.card : ℝ) ≤ ((tmax / q : ℕ) : ℝ) := by exact_mod_cast hnat
      exact h1.trans Nat.cast_div_le
    have hq_tmax : δ₂ * (T : ℝ) * q ≤ tmax := by
      have h1 : δ₂ * (T : ℝ) ≤ (tmax : ℝ) / q := hcard.trans hcard_le
      rwa [le_div_iff₀ hq0] at h1
    have hq_bd : (q : ℝ) ≤ 16 / δ₂ := by
      have h1 : δ₂ * (T : ℝ) * q ≤ T :=
        hq_tmax.trans (by exact_mod_cast htmax_Icc.2)
      have h2 : (q : ℝ) ≤ 1 / δ₂ := by
        rw [le_div_iff₀ hδ₂]
        nlinarith
      exact h2.trans (div_le_div_of_nonneg_right (by norm_num) hδ₂.le)
    obtain ⟨k, hk⟩ := hdvd_all tmax htmax_mem
    have hβ_tmax_lt : |β * (tmax : ℝ)| < 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (a := (tmax : ℝ)) (Nat.cast_nonneg tmax)]
      have ht_le : (tmax : ℝ) ≤ T := by exact_mod_cast htmax_Icc.2
      have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      calc |β| * (tmax : ℝ) ≤ |β| * T := mul_le_mul_of_nonneg_left ht_le (abs_nonneg β)
        _ < (1 / (2 * (q : ℝ) * T)) * T := mul_lt_mul_of_pos_right hβ_lt hT_pos
        _ = 1 / (2 * (q : ℝ)) := by field_simp [hq0.ne', hT_pos.ne']
        _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hdist_tmax : Real.distInt (α * (tmax : ℝ)) = |β| * tmax := by
      have hrew : α * (tmax : ℝ) = β * (tmax : ℝ) + ((a * (k : ℤ) : ℤ) : ℝ) := by
        dsimp [β]; rw [hk]; push_cast; field_simp [hq0.ne']; ring
      rw [hrew, Real.distInt_add_intCast, distInt_eq_abs_of_abs_le_half hβ_tmax_lt.le,
        abs_mul, abs_of_nonneg (a := (tmax : ℝ)) (Nat.cast_nonneg tmax)]
    have hβq : |β| * q ≤ δ₁ * δ₂⁻¹ * (T : ℝ)⁻¹ := by
      have hprod : |β| * (δ₂ * (T : ℝ) * q) ≤ δ₁ := by
        calc |β| * (δ₂ * (T : ℝ) * q)
            ≤ |β| * tmax := mul_le_mul_of_nonneg_left hq_tmax (abs_nonneg β)
          _ = Real.distInt (α * (tmax : ℝ)) := hdist_tmax.symm
          _ ≤ δ₁ := htmax_dist
      have hpos : 0 < δ₂ * (T : ℝ) := mul_pos hδ₂ hT_pos
      calc |β| * q = (|β| * (δ₂ * (T : ℝ) * q)) / (δ₂ * (T : ℝ)) := by
            field_simp [hpos.ne']
        _ ≤ δ₁ / (δ₂ * (T : ℝ)) := div_le_div_of_nonneg_right hprod hpos.le
        _ = δ₁ * δ₂⁻¹ * (T : ℝ)⁻¹ := by rw [div_eq_mul_inv, mul_inv]; ring
    refine ⟨q, hq1, hq_bd, ?_⟩
    have hαq : α * (q : ℝ) = β * (q : ℝ) + (a : ℝ) := by
      dsimp [β]; field_simp [hq0.ne']; ring
    rw [hαq, Real.distInt_add_intCast]
    calc Real.distInt (β * (q : ℝ))
        ≤ |β * (q : ℝ)| := by simpa using Real.distInt_le_abs_sub_int (β * (q : ℝ)) 0
      _ = |β| * q := by rw [abs_mul, abs_of_pos hq0]
      _ ≤ δ₁ * δ₂⁻¹ * (T : ℝ)⁻¹ := hβq
  · push Not at hcase
    exact False.elim (vino_large_den_false hT hδ₁ hδ₂ h32 hT16 hq1 hq_le hcop hcase
      (fun t ht ↦ (mem_intervalIcc.mp (Finset.mem_filter.mp ht).1).2) hcard hU_dist)

/-! ### 3. Discrete 1D Circle Fourier Transform, Parseval, and Sublevel Measure -/

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t hat ih =>
      simp_rw [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma intervalIntegrable_sum_finset {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i t hit ih =>
      simp_rw [Finset.sum_cons]
      exact (hf i (Finset.mem_cons_self i t)).add
        (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- Linearity of `intervalIntegral` over a finite sum. -/
theorem intervalIntegral_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i t hit ih =>
      have hi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_cons_self i t)
      have ht_each : ∀ j ∈ t, IntervalIntegrable (f j) volume a b :=
        fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
      have ht : IntervalIntegrable (fun x ↦ ∑ j ∈ t, f j x) volume a b :=
        intervalIntegrable_sum_finset t ht_each
      simp_rw [Finset.sum_cons]
      rw [intervalIntegral.integral_add hi ht, ih ht_each]

/-- Finite-support circle Fourier series
$\widehat{g}(\theta) = \sum_{m \in I} g(m) e(-\theta m)$. -/
noncomputable def intFourier (I : Finset ℤ) (g : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ m ∈ I, g m * CircleMethod.stdExp (-(θ * (m : ℝ)))

theorem intFourier_def (I : Finset ℤ) (g : ℤ → ℂ) :
    intFourier I g = fun θ ↦ ∑ m ∈ I, g m * CircleMethod.stdExp (-(θ * (m : ℝ))) := by
  rfl

@[simp]
theorem intFourier_apply (I : Finset ℤ) (g : ℤ → ℂ) (θ : ℝ) :
    intFourier I g θ = ∑ m ∈ I, g m * CircleMethod.stdExp (-(θ * (m : ℝ))) := by
  rfl

/-- `intFourier I g` is continuous on `ℝ`. -/
theorem continuous_intFourier (I : Finset ℤ) (g : ℤ → ℂ) :
    Continuous (intFourier I g) := by
  rw [intFourier_def]
  refine continuous_sum_finset I fun m _ ↦ continuous_const.mul ?_
  exact CircleMethod.continuous_stdExp.comp (continuous_id.mul continuous_const).neg

/-- `intFourier I g` has period `1`. -/
theorem intFourier_periodic (I : Finset ℤ) (g : ℤ → ℂ) :
    Function.Periodic (intFourier I g) 1 := by
  intro θ
  simp only [intFourier_apply]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg (g m * ·) ?_
  have harg : -((θ + 1) * (m : ℝ)) = -(θ * (m : ℝ)) - (m : ℝ) := by ring
  rw [harg, CircleMethod.stdExp_sub_intCast]

private lemma integral_stdExp_int_mul (n : ℤ) :
    (∫ x in (0 : ℝ)..1, CircleMethod.stdExp ((n : ℝ) * x)) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn, CircleMethod.stdExp_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
    let c : ℂ := 2 * Real.pi * Complex.I * (n : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hn)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ CircleMethod.stdExp ((n : ℝ) * t) / c)
          (CircleMethod.stdExp ((n : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t) (n : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (n : ℝ)
      have h2 := ((CircleMethod.hasDerivAt_stdExp ((n : ℝ) * x)).scomp x h1).div_const c
      refine h2.congr_deriv ?_
      rw [Complex.real_smul]
      push_cast
      dsimp [c]
      field_simp [hc]
    have hint : IntervalIntegrable (fun x : ℝ ↦ CircleMethod.stdExp ((n : ℝ) * x)) volume 0 1 :=
      (CircleMethod.continuous_stdExp.comp
        (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [CircleMethod.stdExp_intCast, CircleMethod.stdExp_zero]

/-- Fourier inversion for `intFourier` over `[0, 1]`. -/
theorem integral_intFourier_mul_stdExp (I : Finset ℤ) (g : ℤ → ℂ) (m : ℤ) :
    (∫ θ in (0 : ℝ)..1, intFourier I g θ * CircleMethod.stdExp (θ * (m : ℝ))) =
      if m ∈ I then g m else 0 := by
  have hrew : (fun θ : ℝ ↦ intFourier I g θ * CircleMethod.stdExp (θ * (m : ℝ))) =
      fun θ : ℝ ↦ ∑ k ∈ I, g k * CircleMethod.stdExp (((m - k : ℤ) : ℝ) * θ) := by
    ext θ
    rw [intFourier_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, ← CircleMethod.stdExp_add]
    exact congrArg (g k * ·) (congrArg CircleMethod.stdExp (by push_cast; ring))
  rw [hrew, intervalIntegral_sum_finset I]
  · have hterm : ∀ k ∈ I,
        (∫ θ in (0 : ℝ)..1, g k * CircleMethod.stdExp (((m - k : ℤ) : ℝ) * θ)) =
          if k = m then g k else 0 := by
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_stdExp_int_mul]
      by_cases hkm : k = m
      · subst hkm; simp
      · have hsub : m - k ≠ 0 := fun h ↦ hkm (sub_eq_zero.mp h).symm
        simp [hkm, hsub]
    rw [Finset.sum_congr rfl hterm]
    simp
  · intro k _
    exact (continuous_const.mul
      (CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id))).intervalIntegrable
      0 1

/-- Fourier inversion at an element `m ∈ I`. -/
theorem integral_intFourier_mul_stdExp_of_mem {I : Finset ℤ} {g : ℤ → ℂ} {m : ℤ} (hm : m ∈ I) :
    (∫ θ in (0 : ℝ)..1, intFourier I g θ * CircleMethod.stdExp (θ * (m : ℝ))) = g m := by
  rw [integral_intFourier_mul_stdExp, ite_eq_left_iff.mpr fun h ↦ (h hm).elim]

/-- Parseval's identity for `intFourier` on `[0, 1]`. -/
theorem integral_norm_intFourier_sq (I : Finset ℤ) (g : ℤ → ℂ) :
    (∫ θ in (0 : ℝ)..1, ‖intFourier I g θ‖ ^ 2) = ∑ m ∈ I, ‖g m‖ ^ 2 := by
  have hC : (∫ θ in (0 : ℝ)..1, ((‖intFourier I g θ‖ ^ 2 : ℝ) : ℂ)) =
      ∑ m ∈ I, ((‖g m‖ ^ 2 : ℝ) : ℂ) := by
    have hpt : (fun θ : ℝ ↦ ((‖intFourier I g θ‖ ^ 2 : ℝ) : ℂ)) =
        fun θ : ℝ ↦ ∑ m ∈ I,
          starRingEnd ℂ (g m) * (intFourier I g θ * CircleMethod.stdExp (θ * (m : ℝ))) := by
      ext θ
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      conv_lhs =>
        arg 2
        rw [intFourier_apply]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, ← Complex.star_def, CircleMethod.star_stdExp, neg_neg]
      ring
    rw [hpt, intervalIntegral_sum_finset I]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_intFourier_mul_stdExp_of_mem hm,
        mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro m _
      have hcont : Continuous (fun θ : ℝ ↦ starRingEnd ℂ (g m) *
          (intFourier I g θ * CircleMethod.stdExp (θ * (m : ℝ)))) :=
        continuous_const.mul ((continuous_intFourier I g).mul
          (CircleMethod.continuous_stdExp.comp (continuous_id.mul continuous_const)))
      exact hcont.intervalIntegrable 0 1
  rw [intervalIntegral.integral_ofReal] at hC
  exact Complex.ofReal_injective (hC.trans (by push_cast; rfl))

/-- Fejér-type bound for difference-set exponential averages on `[M] - [M]`. -/
theorem norm_unifAvg_diff_stdExp_le {M : ℕ} (hM : 1 ≤ M) (β : ℝ) :
    ‖unifAvg (intervalIcc M ×ˢ intervalIcc M)
        (fun p ↦ CircleMethod.stdExp (β * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ)))‖ ≤
      (Real.expSumCap (M : ℝ) β / (M : ℝ)) ^ 2 := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hfac : unifAvg (intervalIcc M ×ˢ intervalIcc M)
        (fun p ↦ CircleMethod.stdExp (β * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ))) =
      unifAvg (intervalIcc M) (fun h ↦ CircleMethod.stdExp (β * (h : ℝ))) *
        star (unifAvg (intervalIcc M) (fun h ↦ CircleMethod.stdExp (β * (h : ℝ)))) := by
    simp only [unifAvg_def, Finset.card_product, card_intervalIcc, Nat.cast_mul, mul_inv,
      star_mul', star_inv₀, Complex.star_def, Complex.conj_natCast, map_sum]
    rw [mul_mul_mul_comm, Finset.sum_mul_sum, Finset.sum_product]
    congr 1
    refine Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_congr rfl fun h₂ _ ↦ ?_
    rw [Complex.star_def.symm, CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]
    congr 1; push_cast; ring
  rw [hfac, norm_mul, norm_star, ← sq]
  have h1 : ‖unifAvg (intervalIcc M) (fun h ↦ CircleMethod.stdExp (β * (h : ℝ)))‖ ≤
      Real.expSumCap (M : ℝ) β / (M : ℝ) := by
    rw [unifAvg_def, card_intervalIcc, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
    refine div_le_div_of_nonneg_right ?_ hM0.le
    have hsum : (∑ h ∈ intervalIcc M, CircleMethod.stdExp (β * (h : ℝ))) =
        ∑ k ∈ Finset.Ioc (0 : ℤ) (M : ℤ), CircleMethod.stdExp ((k : ℝ) * β) := by
      refine Finset.sum_bij (fun h _ ↦ (h : ℤ))
        (fun h hh ↦ by rw [mem_intervalIcc] at hh; rw [Finset.mem_Ioc]; omega)
        (fun _ _ _ _ h12 ↦ Int.ofNat.inj h12)
        (fun k hk ↦ ⟨k.toNat, by rw [Finset.mem_Ioc] at hk; rw [mem_intervalIcc]; omega,
          by rw [Finset.mem_Ioc] at hk; omega⟩)
        (fun h _ ↦ by rw [Int.cast_natCast, mul_comm])
    rw [hsum]
    simpa using CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (A := 0) (B := (M : ℤ)) (by omega) β
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Fubini interchange for two `intervalIntegral`s of a jointly continuous real function. -/
theorem intervalIntegral_swap_of_continuous {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine MeasureTheory.integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- Measurability of `{θ ∈ [0, 1) | ‖q θ‖_{ℝ/ℤ} ≤ Δ}`. -/
theorem measurableSet_Ico_distInt_mul_le (q : ℕ) (Δ : ℝ) :
    MeasurableSet {θ ∈ Set.Ico (0 : ℝ) 1 | Real.distInt ((q : ℝ) * θ) ≤ Δ} :=
  measurableSet_Ico.inter
    ((Real.continuous_distInt.comp (continuous_const.mul continuous_id)).measurable
      measurableSet_Iic)

/-- Measure bound `volume {θ ∈ [0, 1) | ‖q θ‖_{ℝ/ℤ} ≤ Δ} ≤ 2 Δ` for `q ≥ 1` and `Δ ≥ 0`. -/
theorem volume_Ico_distInt_mul_le {q : ℕ} (hq : 1 ≤ q) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (MeasureTheory.volume {θ ∈ Set.Ico (0 : ℝ) 1 | Real.distInt ((q : ℝ) * θ) ≤ Δ}).toReal ≤
      2 * Δ := by
  let S : Set ℝ := {θ ∈ Set.Ico (0 : ℝ) 1 | Real.distInt ((q : ℝ) * θ) ≤ Δ}
  by_cases hhalf : 1 / 2 ≤ Δ
  · have hsub : S ⊆ Set.Ico (0 : ℝ) 1 := fun _ h ↦ h.1
    have hvol : volume S ≤ ENNReal.ofReal 1 := by
      simpa [Real.volume_Ico] using measure_mono (μ := volume) hsub
    have h1 : (volume S).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq
        (ENNReal.toReal_ofReal zero_le_one)
    linarith
  · push Not at hhalf
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    let J0 : Set ℝ := Set.Icc 0 (Δ / q)
    let Jq : Set ℝ := Set.Icc (1 - Δ / q) 1
    let J : ℕ → Set ℝ := fun k ↦ Set.Icc (((k : ℝ) - Δ) / q) (((k : ℝ) + Δ) / q)
    have hsub : S ⊆ J0 ∪ Jq ∪ ⋃ k ∈ Finset.Ico 1 q, J k := by
      rintro θ ⟨⟨hθ0, hθ1⟩, hdist⟩
      obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((q : ℝ) * θ)
      rw [hm] at hdist
      have hlo_diff : -Δ ≤ (q : ℝ) * θ - m := (abs_le.mp hdist).1
      have hhi_diff : (q : ℝ) * θ - m ≤ Δ := (abs_le.mp hdist).2
      have hm_ge0 : 0 ≤ m := by
        have : -(1 / 2 : ℝ) < (m : ℝ) := by nlinarith
        have hlt : (-1 : ℤ) < m := by
          by_contra! hle
          have : (m : ℝ) ≤ -1 := by exact_mod_cast hle
          linarith
        omega
      have hm_le_q : m ≤ q := by
        have : (m : ℝ) < (q : ℝ) + 1 / 2 := by nlinarith
        have hlt : m < (q : ℤ) + 1 := by
          by_contra! hge
          have : (q : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hge
          linarith
        omega
      by_cases hm0 : m = 0
      · refine Or.inl (Or.inl ⟨hθ0, ?_⟩)
        rw [le_div_iff₀ hq0]
        rw [hm0, Int.cast_zero, sub_zero] at hhi_diff
        linarith
      · by_cases hmq : m = q
        · refine Or.inl (Or.inr ⟨?_, hθ1.le⟩)
          rw [hmq, Int.cast_natCast] at hlo_diff
          have hqθ : (q : ℝ) - Δ ≤ (q : ℝ) * θ := by linarith
          calc 1 - Δ / (q : ℝ) = ((q : ℝ) - Δ) / q := by field_simp [hq0.ne']
            _ ≤ ((q : ℝ) * θ) / q := div_le_div_of_nonneg_right hqθ hq0.le
            _ = θ := mul_div_cancel_left₀ θ hq0.ne'
        · refine Or.inr (Set.mem_biUnion (x := m.toNat) ?_ ?_)
          · exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          · have hm_cast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg hm_ge0
            refine ⟨?_, ?_⟩
            · rw [div_le_iff₀ hq0, hm_cast]; linarith
            · rw [le_div_iff₀ hq0, hm_cast]; linarith
    have hvol : volume S ≤ ENNReal.ofReal (2 * Δ) := by
      have hv0 : volume J0 = ENNReal.ofReal (Δ / q) := by simp [J0, Real.volume_Icc]
      have hvq : volume Jq = ENNReal.ofReal (Δ / q) := by
        simp [Jq, Real.volume_Icc]
      have hvk : ∀ k ∈ Finset.Ico 1 q, volume (J k) = ENNReal.ofReal (2 * Δ / q) := by
        intro k _
        simp only [J, Real.volume_Icc]
        congr 1; field_simp [hq0.ne']; ring
      have hd0 : 0 ≤ Δ / q := div_nonneg hΔ hq0.le
      have hd2 : 0 ≤ 2 * Δ / q := by positivity
      calc volume S
          ≤ volume (J0 ∪ Jq ∪ ⋃ k ∈ Finset.Ico 1 q, J k) := measure_mono hsub
        _ ≤ volume (J0 ∪ Jq) + volume (⋃ k ∈ Finset.Ico 1 q, J k) := measure_union_le _ _
        _ ≤ (volume J0 + volume Jq) + ∑ k ∈ Finset.Ico 1 q, volume (J k) :=
            add_le_add (measure_union_le _ _) (measure_biUnion_finset_le _ _)
        _ = (ENNReal.ofReal (Δ / q) + ENNReal.ofReal (Δ / q)) +
              ∑ _k ∈ Finset.Ico 1 q, ENNReal.ofReal (2 * Δ / q) := by
            rw [hv0, hvq, Finset.sum_congr rfl hvk]
        _ = ENNReal.ofReal (2 * Δ) := by
            rw [Finset.sum_const, Nat.card_Ico, ← ENNReal.ofReal_add hd0 hd0,
              ← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_add (add_nonneg hd0 hd0)
                (nsmul_nonneg hd2 _)]
            congr 1
            rw [nsmul_eq_mul, Nat.cast_sub hq, Nat.cast_one]
            field_simp [hq0.ne']; ring
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

end Papers.arxiv_2511_09365
